/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KaibelKukharenko24RockGeometryCore

/-!
# Algorithm 5.0, Bit-Size Complexity, Perturbation Lemma 5.4, and LP Reductions

This module formalizes Sections 4 and 5 of Kaibel and Kukharenko (2024, *Rock Extensions with
Linear Diameters*, *SIAM J. Discrete Math.* 38(4)):

1. **Bit-Size Arithmetic and Hadamard/Cramer Bounds (`Section 1`):** Rational encoding sizes
   `sysBitSize`, `RatPowBound` closure over arithmetic/linear-algebra operations,
   denominator clearing, and Hadamard/Cramer bounds for basic solutions and strict facet gaps.
2. **Cauchy Root Bound (`Lemma 5.6`) and Perturbation (`Lemma 5.4`, all 5 parts):**
   Rational polynomial evaluation `polyEval`, Cauchy upper/lower nonzero root bounds
   `lemma5_6_cauchy_upper` and `lemma5_6_cauchy_lower`, constructive vertex/optimal-basis
   existence on pointed rational polyhedra, Property `(P)` (`claim5_5_property_P`),
   objective proximity (`claim5_7_obj_gap`), and all five parts of `lemma5_4`.
3. **Algorithm 5.0, Witness Refutations, and Strongly Polynomial Reductions (`Sections 4–5`):**
   Explicit refutation `eq6_4d_counterexample` (tightened Eq. 6 condition),
   interior-direction sign witness `alg50_interior_sign_witness` (`-(A_U⁻¹ *ᵥ 1)`),
   simplex closing-inequality counterexample and repair `alg50_simplex_ineq_counterexample`
   (`-(A_Uᵀ *ᵥ 1)`), computable `alg50` with `O(⟨A, b⟩^2)` bit-size and polynomial
   op-count bounds (`theorem4_1`), and `IsStrongInput` (`Definition 5.2`), preparing for the
   LP reductions and monotone-simplex theorems in `KaibelKukharenko24MonotoneSimplexTheorem`.

Strictly over `ℚ` with zero `Real` imports and zero axioms beyond
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace PNP.KaibelKukharenko24Alg50Core

open Matrix PNP.KaibelKukharenko24RockBaseCore PNP.KaibelKukharenko24RockGeometryCore
  PNP.RationalPolyhedronBitSizeCore
open scoped Matrix BigOperators

-- ================================================================================================
-- Section 1: Encoding Length and RatPowBound Bit-Size Arithmetic
-- ================================================================================================

/-- Total bit-encoding length `⟨A, b⟩` of a rational inequality system `A x ≤ b`. -/
def sysBitSize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : ℕ :=
  m + d + ∑ i : Fin m, ineqBitSize (A i) (b i)

/-- Total bit-encoding length `⟨A, a, b⟩` of a rock extension system `Ax + az ≤ b, z ≥ 0`. -/
def rockBitSize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ) : ℕ :=
  sysBitSize (rockMatrix A a) (rockRhs b)

/-- Power-of-two bit bound predicate: both numerator magnitude and denominator of `r : ℚ` are at
most `2 ^ k`. -/
def RatPowBound (r : ℚ) (k : ℕ) : Prop :=
  r.num.natAbs ≤ 2 ^ k ∧ r.den ≤ 2 ^ k

/-- Polynomial evaluation `∑ i ∈ range (n + 1), c i * x ^ i` over `ℚ`. -/
def polyEval (c : ℕ → ℚ) (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), c i * x ^ i

-- Internal helper: rational cast of integer magnitude `|(z : ℚ)| = (z.natAbs : ℚ)`.
private theorem abs_intCast_rat (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

-- Internal helper: distribute division across finite sums over `ℚ`.
private theorem sum_div_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (a : ℚ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Rational bit-size of any coordinate is bounded by the vector bit-size. -/
theorem ratBitSize_le_vecBitSize {d : ℕ} (v : Fin d → ℚ) (j : Fin d) :
    ratBitSize (v j) ≤ vecBitSize v := by
  dsimp only [vecBitSize]
  have hmem : ratBitSize (v j) ≤ ∑ i : Fin d, ratBitSize (v i) :=
    Finset.single_le_sum (f := fun i => ratBitSize (v i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Each inequality bit-size is bounded by the system bit-size. -/
theorem ineqBitSize_le_sysBitSize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (i : Fin m) : ineqBitSize (A i) (b i) ≤ sysBitSize A b := by
  dsimp only [sysBitSize]
  have hmem : ineqBitSize (A i) (b i) ≤ ∑ k : Fin m, ineqBitSize (A k) (b k) :=
    Finset.single_le_sum (f := fun k => ineqBitSize (A k) (b k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- Each right-hand-side bit-size is bounded by the system bit-size. -/
theorem ratBitSize_rhs_le_sysBitSize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (i : Fin m) : ratBitSize (b i) ≤ sysBitSize A b := by
  have h1 := ineqBitSize_le_sysBitSize A b i
  dsimp only [ineqBitSize] at h1; omega

/-- Each matrix entry bit-size is bounded by the system bit-size. -/
theorem ratBitSize_entry_le_sysBitSize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (i : Fin m) (j : Fin d) : ratBitSize (A i j) ≤ sysBitSize A b := by
  have h1 := ineqBitSize_le_sysBitSize A b i
  have h2 := ratBitSize_le_vecBitSize (A i) j
  dsimp only [ineqBitSize] at h1; omega

/-- Row and column dimensions are bounded by the system bit-size. -/
theorem dim_le_sysBitSize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    m ≤ sysBitSize A b ∧ d ≤ sysBitSize A b := by
  dsimp only [sysBitSize]; exact ⟨by omega, by omega⟩

/-- Monotonicity of power-of-two rational numerator and denominator bounds. -/
theorem ratPowBound_mono {r : ℚ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hr : RatPowBound r k₁) :
    RatPowBound r k₂ :=
  ⟨le_trans hr.1 (Nat.pow_le_pow_right (by decide) h),
   le_trans hr.2 (Nat.pow_le_pow_right (by decide) h)⟩

/-- Power-of-two bound for a quotient of bounded integer and positive natural. -/
theorem ratPowBound_of_natAbs_den {p : ℤ} {q k : ℕ} (hq : 0 < q)
    (hp : p.natAbs ≤ 2 ^ k) (hq2 : q ≤ 2 ^ k) : RatPowBound ((p : ℚ) / (q : ℚ)) k := by
  have hnd := rat_num_den_le_of_div (p := p) (q := q) hq
  exact ⟨le_trans hnd.1 hp, le_trans hnd.2 hq2⟩

/-- Any rational number satisfies a power-of-two bound at its bit-size. -/
theorem ratPowBound_of_ratBitSize (r : ℚ) {k : ℕ} (hk : ratBitSize r ≤ k) : RatPowBound r k := by
  have hmul := natAbs_add_one_mul_den_le r
  have h1 : r.num.natAbs ≤ 2 ^ (ratBitSize r - 1) := by
    have hle : r.num.natAbs ≤ (r.num.natAbs + 1) * r.den :=
      le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_right _ r.den_pos)
    exact le_trans hle hmul
  have h2 : r.den ≤ 2 ^ (ratBitSize r - 1) := by
    have hle : r.den ≤ (r.num.natAbs + 1) * r.den := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact le_trans hle hmul
  have hpow : ratBitSize r - 1 ≤ k := by omega
  exact ratPowBound_mono hpow ⟨h1, h2⟩

/-- Rational bit-size bound derived from a power-of-two bound. -/
theorem ratBitSize_le_of_ratPowBound {r : ℚ} {k : ℕ} (hr : RatPowBound r k) :
    ratBitSize r ≤ 2 * k + 3 := by
  have h := ratBitSize_div_le_of_le_pow r.den_pos hr.1 hr.2
  rwa [Rat.num_div_den] at h

/-- Zero satisfies every power-of-two bound. -/
theorem ratPowBound_zero (k : ℕ) : RatPowBound 0 k :=
  ⟨Nat.zero_le _, Nat.one_le_pow _ _ (by decide)⟩

/-- One satisfies every power-of-two bound. -/
theorem ratPowBound_one (k : ℕ) : RatPowBound 1 k :=
  ⟨Nat.one_le_pow _ _ (by decide), Nat.one_le_pow _ _ (by decide)⟩

/-- Power-of-two bound for natural numbers cast to rationals. -/
theorem ratPowBound_natCast {n k : ℕ} (hn : n ≤ 2 ^ k) : RatPowBound (n : ℚ) k := by
  simpa using ratPowBound_of_natAbs_den (p := (n : ℤ)) (q := 1) one_pos (by simpa using hn)
    (Nat.one_le_pow _ _ (by decide))

/-- Power-of-two bound for integers cast to rationals. -/
theorem ratPowBound_intCast {z : ℤ} {k : ℕ} (hz : z.natAbs ≤ 2 ^ k) : RatPowBound (z : ℚ) k := by
  simpa using ratPowBound_of_natAbs_den (p := z) (q := 1) one_pos hz
    (Nat.one_le_pow _ _ (by decide))

/-- Negation preserves power-of-two rational bounds. -/
theorem ratPowBound_neg {r : ℚ} {k : ℕ} (hr : RatPowBound r k) : RatPowBound (-r) k := by
  refine ⟨?_, ?_⟩
  · simpa [Rat.neg_num] using hr.1
  · simpa [Rat.neg_den] using hr.2

/-- Absolute value preserves power-of-two rational bounds. -/
theorem ratPowBound_abs {r : ℚ} {k : ℕ} (hr : RatPowBound r k) : RatPowBound |r| k := by
  rcases le_total 0 r with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact ratPowBound_neg hr

/-- Power-of-two bound for nonnegative powers of two. -/
theorem ratPowBound_two_pow (k : ℕ) : RatPowBound ((2 : ℚ) ^ k) k := by
  rw [show (2 : ℚ) ^ k = ((2 ^ k : ℕ) : ℚ) by push_cast; rfl]
  exact ratPowBound_natCast le_rfl

/-- Power-of-two bound for negative powers of two. -/
theorem ratPowBound_inv_two_pow (k : ℕ) : RatPowBound ((2 : ℚ) ^ (-(k : ℤ))) k := by
  rw [zpow_neg, zpow_natCast]
  have heq : ((2 : ℚ) ^ k)⁻¹ = ((1 : ℤ) : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
    push_cast; rw [inv_eq_one_div]
  rw [heq]
  exact ratPowBound_of_natAbs_den (Nat.pow_pos (by decide)) (Nat.one_le_pow _ _ (by decide)) le_rfl

/-- Power-of-two bound for rational multiplication. -/
theorem ratPowBound_mul {x y : ℚ} {k₁ k₂ : ℕ}
    (hx : RatPowBound x k₁) (hy : RatPowBound y k₂) : RatPowBound (x * y) (k₁ + k₂) := by
  have heq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [heq]
  refine ratPowBound_of_natAbs_den (Nat.mul_pos x.den_pos y.den_pos) ?_ ?_
  · rw [Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul hx.1 hy.1
  · rw [pow_add]; exact Nat.mul_le_mul hx.2 hy.2

/-- Power-of-two bound for nonzero rational multiplicative inverses. -/
theorem ratPowBound_inv {x : ℚ} {k : ℕ} (hx0 : x ≠ 0) (hx : RatPowBound x k) :
    RatPowBound x⁻¹ k := by
  have hnum0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx0
  have hqpos : 0 < x.num.natAbs := Int.natAbs_pos.mpr hnum0
  have heq : x⁻¹ = ((x.num.sign * (x.den : ℤ) : ℤ) : ℚ) / ((x.num.natAbs : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [inv_div]
    have hxn : (x.num : ℚ) = ((x.num.sign : ℚ) * (x.num.natAbs : ℚ)) := by
      rw [← Int.cast_natCast x.num.natAbs, ← Int.cast_mul, Int.sign_mul_natAbs]
    have hsign : (x.num.sign : ℚ) * (x.num.sign : ℚ) = 1 := by
      rcases lt_trichotomy x.num 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
      · exact absurd h hnum0
      · rw [Int.sign_eq_one_of_pos h]; norm_num
    have hna0 : (x.num.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
    push_cast; rw [hxn]
    calc (x.den : ℚ) / ((x.num.sign : ℚ) * (x.num.natAbs : ℚ))
        = (x.den : ℚ) * ((x.num.sign : ℚ) * (x.num.sign : ℚ)) /
            ((x.num.sign : ℚ) * (x.num.natAbs : ℚ)) := by rw [hsign, mul_one]
      _ = (x.num.sign : ℚ) * (x.den : ℚ) / (x.num.natAbs : ℚ) := by
          have hs0 : (x.num.sign : ℚ) ≠ 0 := fun hs => by rw [hs, zero_mul] at hsign; norm_num at hsign
          field_simp [hs0, hna0]
  rw [heq]
  refine ratPowBound_of_natAbs_den hqpos ?_ hx.1
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc x.num.sign.natAbs * x.den ≤ 1 * x.den := by
        exact Nat.mul_le_mul_right _ (by
          rcases lt_trichotomy x.num 0 with h | h | h
          · rw [Int.sign_eq_neg_one_of_neg h]; decide
          · exact absurd h hnum0
          · rw [Int.sign_eq_one_of_pos h]; decide)
    _ = x.den := one_mul _
    _ ≤ 2 ^ k := hx.2

/-- Power-of-two bound for rational division by a nonzero divisor. -/
theorem ratPowBound_div {x y : ℚ} {k₁ k₂ : ℕ} (hy0 : y ≠ 0)
    (hx : RatPowBound x k₁) (hy : RatPowBound y k₂) : RatPowBound (x / y) (k₁ + k₂) := by
  rw [div_eq_mul_inv]; exact ratPowBound_mul hx (ratPowBound_inv hy0 hy)

/-- Power-of-two bound for rational addition. -/
theorem ratPowBound_add {x y : ℚ} {k₁ k₂ : ℕ}
    (hx : RatPowBound x k₁) (hy : RatPowBound y k₂) : RatPowBound (x + y) (k₁ + k₂ + 1) := by
  have heq : x + y =
      (((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ)) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
    push_cast; field_simp [hx0, hy0]
  rw [heq]
  refine ratPowBound_of_natAbs_den (Nat.mul_pos x.den_pos y.den_pos) ?_ ?_
  · have htri := Int.natAbs_add_le (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    have hm1 : (x.num * (y.den : ℤ)).natAbs ≤ 2 ^ k₁ * 2 ^ k₂ := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hx.1 hy.2
    have hm2 : (y.num * (x.den : ℤ)).natAbs ≤ 2 ^ k₂ * 2 ^ k₁ := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hy.1 hx.2
    rw [pow_succ, pow_add]
    have hsum_le : (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs ≤
        2 ^ k₁ * 2 ^ k₂ + 2 ^ k₂ * 2 ^ k₁ :=
      le_trans htri (Nat.add_le_add hm1 hm2)
    have hcomm : 2 ^ k₂ * 2 ^ k₁ = 2 ^ k₁ * 2 ^ k₂ := Nat.mul_comm _ _
    omega
  · rw [pow_succ, pow_add]
    exact le_trans (Nat.mul_le_mul hx.2 hy.2) (Nat.le_mul_of_pos_right _ (by decide))

/-- Power-of-two bound for rational subtraction. -/
theorem ratPowBound_sub {x y : ℚ} {k₁ k₂ : ℕ}
    (hx : RatPowBound x k₁) (hy : RatPowBound y k₂) : RatPowBound (x - y) (k₁ + k₂ + 1) := by
  rw [sub_eq_add_neg]; exact ratPowBound_add hx (ratPowBound_neg hy)

/-- Power-of-two bound for integer-exponent rational powers. -/
theorem ratPowBound_pow {x : ℚ} {k : ℕ} (hx : RatPowBound x k) :
    ∀ n : ℕ, RatPowBound (x ^ n) (k * n)
  | 0 => by simpa using ratPowBound_one 0
  | n + 1 => by
    rw [pow_succ, Nat.mul_succ]; exact ratPowBound_mul (ratPowBound_pow hx n) hx

/-- Upper magnitude bound implied by a power-of-two rational bound. -/
theorem abs_le_pow_of_ratPowBound {x : ℚ} {k : ℕ} (hx : RatPowBound x k) :
    |x| ≤ (2 : ℚ) ^ k := by
  have heq : |x| = ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, abs_div]
    have hd : |(x.den : ℚ)| = (x.den : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hn : |(x.num : ℚ)| = (x.num.natAbs : ℚ) := abs_intCast_rat x.num
    rw [hd, hn]
  rw [heq]
  have h1 : ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) ≤ (x.num.natAbs : ℚ) :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast x.den_pos)
  have h2 : ((x.num.natAbs : ℕ) : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast hx.1
  exact le_trans h1 h2

/-- Lower magnitude bound for nonzero rationals with a power-of-two bound. -/
theorem inv_pow_le_abs_of_ratPowBound {x : ℚ} {k : ℕ} (hx0 : x ≠ 0) (hx : RatPowBound x k) :
    (2 : ℚ) ^ (-(k : ℤ)) ≤ |x| := by
  have hinv := abs_le_pow_of_ratPowBound (ratPowBound_inv hx0 hx)
  rw [abs_inv] at hinv
  have hpos : 0 < |x| := abs_pos.mpr hx0
  have h := inv_le_of_inv_le₀ hpos hinv
  simpa [zpow_neg, zpow_natCast] using h

/-- Power-of-two bound for finite rational sums. -/
theorem ratPowBound_sum {s : ℕ} (f : Fin s → ℚ) {k : ℕ} (hf : ∀ i, RatPowBound (f i) k) :
    RatPowBound (∑ i : Fin s, f i) (s * (k + 1)) := by
  induction s with
  | zero => simpa using ratPowBound_zero 0
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hadd := ratPowBound_add (hf 0) htail
    refine ratPowBound_mono ?_ hadd
    rw [Nat.succ_mul]; omega

/-- Power-of-two bound for rational vector dot products. -/
theorem ratPowBound_dotProduct {s : ℕ} (u v : Fin s → ℚ) {k₁ k₂ : ℕ}
    (hu : ∀ i, RatPowBound (u i) k₁) (hv : ∀ i, RatPowBound (v i) k₂) :
    RatPowBound (u ⬝ᵥ v) (s * (k₁ + k₂ + 1)) :=
  ratPowBound_sum (fun i => u i * v i) fun i => ratPowBound_mul (hu i) (hv i)

/-- Power-of-two bound for vector l1 norms. -/
theorem ratPowBound_l1Norm {s : ℕ} (u : Fin s → ℚ) {k : ℕ} (hu : ∀ i, RatPowBound (u i) k) :
    RatPowBound (l1Norm u) (s * (k + 1)) :=
  ratPowBound_sum (fun i => |u i|) fun i => ratPowBound_abs (hu i)

/-- Power-of-two bound for squared Euclidean norms over rationals. -/
theorem ratPowBound_sqNorm {s : ℕ} (u : Fin s → ℚ) {k : ℕ} (hu : ∀ i, RatPowBound (u i) k) :
    RatPowBound (sqNorm u) (s * (2 * k + 1)) := by
  dsimp only [sqNorm, dotProduct]
  refine ratPowBound_sum (fun i => u i * u i) fun i => ?_
  have h := ratPowBound_mul (hu i) (hu i)
  rwa [show k + k = 2 * k by omega] at h

/-- Power-of-two bound for pairwise rational minima. -/
theorem ratPowBound_min {x y : ℚ} {k : ℕ} (hx : RatPowBound x k) (hy : RatPowBound y k) :
    RatPowBound (min x y) k := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Power-of-two bound for pairwise rational maxima. -/
theorem ratPowBound_max {x y : ℚ} {k : ℕ} (hx : RatPowBound x k) (hy : RatPowBound y k) :
    RatPowBound (max x y) k := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Power-of-two bound for finite-set infima. -/
theorem ratPowBound_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℚ) {k : ℕ}
    (hf : ∀ i ∈ s, RatPowBound (f i) k) : RatPowBound (s.inf' hs f) k := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs f
  rw [heq]; exact hf i hi

/-- Power-of-two bound for finite-set suprema. -/
theorem ratPowBound_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℚ) {k : ℕ}
    (hf : ∀ i ∈ s, RatPowBound (f i) k) : RatPowBound (s.sup' hs f) k := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]; exact hf i hi

-- ================================================================================================
-- Section 2: Denominator Clearing, Hadamard Determinant Bound, and Cramer Basic Solution Bounds
-- ================================================================================================

-- Clear denominators across a rational vector `(A i, b i)` using `clear_den_l1_bound`.
private theorem clear_row_den_bound {d : ℕ} (row : Fin d → ℚ) (rhs : ℚ) :
    ∃ (D : ℕ) (w : Fin d → ℤ) (z : ℤ),
      0 < D ∧
      (∀ j : Fin d, (D : ℚ) * row j = (w j : ℚ)) ∧
      (D : ℚ) * rhs = (z : ℚ) ∧
      D + (∑ j : Fin d, (w j).natAbs) + z.natAbs ≤ 2 ^ (ineqBitSize row rhs) := by
  let v : Fin (d + 1) → ℚ := Fin.snoc row rhs
  have hcl := clear_den_l1_bound v
  obtain ⟨hDpos, hvec, hsum⟩ := hcl
  let D : ℕ := ∏ k : Fin (d + 1), (v k).den
  have hchoose : ∀ k : Fin (d + 1), ∃ z : ℤ, (D : ℚ) * v k = (z : ℚ) ∧
      z.natAbs = (v k).num.natAbs * (∏ k' ∈ Finset.univ.erase k, (v k').den) := hvec
  choose wk hwk_eq hwk_abs using hchoose
  refine ⟨D, fun j => wk j.castSucc, wk (Fin.last d), hDpos, ?_, ?_, ?_⟩
  · intro j; simpa [v] using hwk_eq j.castSucc
  · simpa [v] using hwk_eq (Fin.last d)
  · have hsum_split : ∑ k : Fin (d + 1), (wk k).natAbs =
        (∑ j : Fin d, (wk j.castSucc).natAbs) + (wk (Fin.last d)).natAbs :=
      Fin.sum_univ_castSucc (fun k => (wk k).natAbs)
    have hbit_left : ∑ j : Fin d, (ratBitSize (v j.castSucc) - 1) ≤
        ∑ j : Fin d, ratBitSize (row j) := Finset.sum_le_sum fun j _ => by
      simp only [v, Fin.snoc_castSucc]; omega
    have hbit_last : ratBitSize (v (Fin.last d)) - 1 ≤ ratBitSize rhs := by
      simp only [v, Fin.snoc_last]; omega
    have hbit : ∑ k : Fin (d + 1), (ratBitSize (v k) - 1) ≤ ineqBitSize row rhs := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [ineqBitSize, vecBitSize]; omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hbit
    have hsum' : D + ∑ k : Fin (d + 1), (wk k).natAbs ≤
        2 ^ (∑ k : Fin (d + 1), (ratBitSize (v k) - 1)) := by
      have heq_w : ∑ k : Fin (d + 1), (wk k).natAbs =
          ∑ k : Fin (d + 1), (v k).num.natAbs * (∏ k' ∈ Finset.univ.erase k, (v k').den) :=
        Finset.sum_congr rfl fun k _ => hwk_abs k
      rw [heq_w]; exact hsum
    have hsum_eq : D + (∑ j : Fin d, (wk j.castSucc).natAbs) + (wk (Fin.last d)).natAbs =
        D + ∑ k : Fin (d + 1), (wk k).natAbs := by rw [hsum_split, add_assoc]
    exact hsum_eq.le.trans (le_trans hsum' hpow)

-- Row-scaling determinant identity over `ℚ`: multiplying each row `r` of `M` by `D r` scales
-- `det M` by `∏ r, D r`.
private theorem det_mul_row_diag {d : ℕ} (D : Fin d → ℕ) (M : Matrix (Fin d) (Fin d) ℚ) :
    (Matrix.of fun r c => (D r : ℚ) * M r c).det = (∏ r : Fin d, (D r : ℚ)) * M.det := by
  have heq : (Matrix.of fun r c => (D r : ℚ) * M r c) = Matrix.diagonal (fun r => (D r : ℚ)) * M := by
    ext r c; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [heq, Matrix.det_mul, Matrix.det_diagonal]

-- Cramer integer representation and Hadamard bound for `M⁻¹ *ᵥ rhs` over `ℚ`.
private theorem cramer_solve_bit_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (rhs : Fin d → ℚ)
    (hdet : M.det ≠ 0) (Φ : ℕ)
    (_hrows : ∀ r : Fin d, ineqBitSize (M r) (rhs r) ≤ Φ)
    (hsumΦ : ∑ r : Fin d, ineqBitSize (M r) (rhs r) ≤ Φ) :
    ∃ (denom : ℤ) (num : Fin d → ℤ),
      denom ≠ 0 ∧
      denom.natAbs ≤ 2 ^ Φ ∧
      (∀ j : Fin d, (num j).natAbs ≤ 2 ^ Φ) ∧
      (∀ j : Fin d, (M⁻¹ *ᵥ rhs) j = (num j : ℚ) / (denom : ℚ)) := by
  classical
  have hcl : ∀ r : Fin d, ∃ (D : ℕ) (w : Fin d → ℤ) (z : ℤ),
      0 < D ∧ (∀ j, (D : ℚ) * M r j = (w j : ℚ)) ∧ (D : ℚ) * rhs r = (z : ℚ) ∧
      D + (∑ j, (w j).natAbs) + z.natAbs ≤ 2 ^ (ineqBitSize (M r) (rhs r)) :=
    fun r => clear_row_den_bound (M r) (rhs r)
  choose D W Z hDpos hW_eq hZ_eq hrow_bnd using hcl
  let M_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun r c => W r c
  let rhs_int : Fin d → ℤ := Z
  let denom : ℤ := M_int.det
  let num : Fin d → ℤ := fun j => (M_int.updateCol j rhs_int).det
  have hD_prod_pos : (0 : ℚ) < ∏ r : Fin d, (D r : ℚ) :=
    Finset.prod_pos fun r _ => Nat.cast_pos.mpr (hDpos r)
  have hM_eq : (Matrix.of fun r c => (D r : ℚ) * M r c) = intMatrixToRat M_int := by
    ext r c; exact hW_eq r c
  have hdet_eq : (denom : ℚ) = (∏ r : Fin d, (D r : ℚ)) * M.det := by
    rw [← det_intMatrixToRat M_int, ← hM_eq, det_mul_row_diag]
  have hdenom_ne : denom ≠ 0 := fun hd0 => by
    have hq0 : (denom : ℚ) = 0 := by exact_mod_cast hd0
    rw [hdet_eq] at hq0
    rcases mul_eq_zero.mp hq0 with h1 | h2
    · exact absurd h1 hD_prod_pos.ne'
    · exact hdet h2
  have hdenom_bnd : denom.natAbs ≤ 2 ^ Φ := by
    have hdet_l1 := det_natAbs_le_prod_row_l1 M_int
    have hrow_l1 : ∀ r : Fin d, (∑ j : Fin d, (M_int r j).natAbs) ≤
        2 ^ (ineqBitSize (M r) (rhs r)) := fun r => by
      have h1 := hrow_bnd r
      have h2 : (∑ j : Fin d, (M_int r j).natAbs) = ∑ j : Fin d, (W r j).natAbs := rfl
      omega
    have hprod : (∏ r : Fin d, ∑ j : Fin d, (M_int r j).natAbs) ≤
        ∏ r : Fin d, 2 ^ (ineqBitSize (M r) (rhs r)) :=
      Finset.prod_le_prod fun r _ => hrow_l1 r
    rw [Finset.prod_pow_eq_pow_sum] at hprod
    exact le_trans hdet_l1 (le_trans hprod (Nat.pow_le_pow_right (by decide) hsumΦ))
  have hnum_bnd : ∀ j : Fin d, (num j).natAbs ≤ 2 ^ Φ := fun j => by
    have hdet_l1 := det_natAbs_le_prod_row_l1 (M_int.updateCol j rhs_int)
    have hrow_l1 : ∀ r : Fin d, (∑ c : Fin d, ((M_int.updateCol j rhs_int) r c).natAbs) ≤
        2 ^ (ineqBitSize (M r) (rhs r)) := fun r => by
      have heq_sum : (∑ c : Fin d, ((M_int.updateCol j rhs_int) r c).natAbs) ≤
          (∑ c : Fin d, (W r c).natAbs) + (Z r).natAbs := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ (fun c => (W r c).natAbs) (Finset.mem_univ j)]
        have hupd_j : (M_int.updateCol j rhs_int) r j = Z r := Matrix.updateCol_self
        have hsum_er : ∑ c ∈ Finset.univ.erase j, ((M_int.updateCol j rhs_int) r c).natAbs =
            ∑ c ∈ Finset.univ.erase j, (W r c).natAbs := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hc)]
          rfl
        rw [hupd_j, hsum_er]; omega
      have h1 := hrow_bnd r
      omega
    have hprod : (∏ r : Fin d, ∑ c : Fin d, ((M_int.updateCol j rhs_int) r c).natAbs) ≤
        ∏ r : Fin d, 2 ^ (ineqBitSize (M r) (rhs r)) :=
      Finset.prod_le_prod fun r _ => hrow_l1 r
    rw [Finset.prod_pow_eq_pow_sum] at hprod
    exact le_trans hdet_l1 (le_trans hprod (Nat.pow_le_pow_right (by decide) hsumΦ))
  have hsol : ∀ j : Fin d, (M⁻¹ *ᵥ rhs) j = (num j : ℚ) / (denom : ℚ) := fun j => by
    have hupd_eq : Matrix.of (fun r c => (D r : ℚ) * (M.updateCol j rhs) r c) =
        intMatrixToRat (M_int.updateCol j rhs_int) := by
      ext r c; by_cases hcj : c = j
      · subst hcj; simp [Matrix.updateCol_self, intMatrixToRat, rhs_int, hZ_eq r]
      · simp [Matrix.updateCol_ne hcj, intMatrixToRat, M_int, hW_eq r c]
    have hnum_eq : (num j : ℚ) = (∏ r : Fin d, (D r : ℚ)) * (M.updateCol j rhs).det := by
      rw [← det_intMatrixToRat (M_int.updateCol j rhs_int), ← hupd_eq, det_mul_row_diag]
    have hcram : M.det • (M⁻¹ *ᵥ rhs) = M.cramer rhs := by
      have hmul : M *ᵥ (M.det • (M⁻¹ *ᵥ rhs)) = M *ᵥ M.cramer rhs := by
        rw [mulVec_smul, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec,
          Matrix.mulVec_cramer]
      have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
      rwa [mulVec_mulVec, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, one_mulVec] at hinv
    have hcram_j := congrFun hcram j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram_j
    rw [hnum_eq, hdet_eq]
    have hDq0 : (∏ r : Fin d, (D r : ℚ)) ≠ 0 := hD_prod_pos.ne'
    have hdetq0 : M.det ≠ 0 := hdet
    field_simp [hDq0, hdetq0]
    linarith [hcram_j]
  exact ⟨denom, num, hdenom_ne, hdenom_bnd, hnum_bnd, hsol⟩

/-- **Lemma 5.4 Vertex / Basic Solution Bit-Size & Hadamard Bound:** Every basic solution
`u = basicSol A b U hU` satisfies `RatPowBound (u j) (sysBitSize A b)`, integer common
denominator at most `2 ^ sysBitSize A b`, coordinate bound `|u j| ≤ 2 ^ sysBitSize A b`,
and squared norm `sqNorm u ≤ d * 2 ^ (2 * sysBitSize A b)`. -/
theorem basicSol_bitSize_bound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) :
    ∃ (denom : ℤ) (num : Fin d → ℤ),
      denom ≠ 0 ∧ denom.natAbs ≤ 2 ^ sysBitSize A b ∧
      (∀ j : Fin d, (num j).natAbs ≤ 2 ^ sysBitSize A b) ∧
      (∀ j : Fin d, basicSol A b U hU j = (num j : ℚ) / (denom : ℚ)) ∧
      (∀ j : Fin d, RatPowBound (basicSol A b U hU j) (sysBitSize A b)) ∧
      (∀ j : Fin d, |basicSol A b U hU j| ≤ (2 : ℚ) ^ sysBitSize A b) ∧
      sqNorm (basicSol A b U hU) ≤ (d : ℚ) * (2 : ℚ) ^ (2 * sysBitSize A b) := by
  let φ := sysBitSize A b
  let eU : Fin d ≃ U := (U.orderIsoOfFin hU.1).toEquiv
  let M : Matrix (Fin d) (Fin d) ℚ := basisMatrix A U hU.1
  let rhs : Fin d → ℚ := fun r => b (eU r).1
  have hdet : M.det ≠ 0 := (basisMatrix_det_ne_zero_iff A U hU.1).mpr hU
  have hMrow : ∀ r : Fin d, M r = A (eU r).1 := fun r => basisMatrix_row A U hU.1 r
  have hrows : ∀ r : Fin d, ineqBitSize (M r) (rhs r) ≤ φ := fun r => by
    rw [hMrow r]
    exact ineqBitSize_le_sysBitSize A b (eU r).1
  have hsumΦ : ∑ r : Fin d, ineqBitSize (M r) (rhs r) ≤ φ := by
    have hinj : Function.Injective (fun r : Fin d => (eU r).1) := fun x y hxy =>
      eU.injective (Subtype.ext hxy)
    have hsum_sub : (∑ r : Fin d, ineqBitSize (M r) (rhs r)) ≤
        ∑ i : Fin m, ineqBitSize (A i) (b i) := by
      have hMeq_sum : (∑ r : Fin d, ineqBitSize (M r) (rhs r)) =
          ∑ r : Fin d, ineqBitSize (A (eU r).1) (b (eU r).1) :=
        Finset.sum_congr rfl fun r _ => by rw [hMrow r]
      have heq : (∑ r : Fin d, ineqBitSize (M r) (rhs r)) =
          ∑ i ∈ Finset.univ.image (fun r : Fin d => (eU r).1), ineqBitSize (A i) (b i) := by
        rw [hMeq_sum, Finset.sum_image (fun x _ y _ h => hinj h)]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    dsimp only [φ, sysBitSize]; omega
  obtain ⟨denom, num, hdn0, hd_bnd, hnum_bnd, hsol_inv⟩ := cramer_solve_bit_bound M rhs hdet φ hrows hsumΦ
  have hsol : ∀ j : Fin d, basicSol A b U hU j = (num j : ℚ) / (denom : ℚ) := fun j => hsol_inv j
  have hrat : ∀ j : Fin d, RatPowBound (basicSol A b U hU j) φ := fun j => by
    rcases lt_or_gt_of_ne hdn0 with hn | hp
    · have hnd : denom < 0 := hn
      have hp0 : 0 < denom.natAbs := Int.natAbs_pos.mpr hdn0
      rw [hsol j, show (num j : ℚ) / (denom : ℚ) = ((-num j : ℤ) : ℚ) / ((denom.natAbs : ℕ) : ℚ) by
        have hneg_dn : -(denom : ℚ) = ((denom.natAbs : ℕ) : ℚ) := by
          have h1 : (-denom : ℤ) = (denom.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hnd.le).symm
          have h2 : ((-denom : ℤ) : ℚ) = ((denom.natAbs : ℤ) : ℚ) := congrArg Int.cast h1
          simpa using h2
        have hdn : (denom : ℚ) = -((denom.natAbs : ℕ) : ℚ) := by linarith
        push_cast; rw [hdn, div_neg, neg_div]]
      exact ratPowBound_of_natAbs_den hp0 (by simpa using hnum_bnd j) hd_bnd
    · have hp0 : 0 < denom.natAbs := Int.natAbs_pos.mpr hdn0
      rw [hsol j, show (denom : ℚ) = ((denom.natAbs : ℕ) : ℚ) by
        have h1 : (denom : ℚ) = ((denom.natAbs : ℤ) : ℚ) :=
          congrArg Int.cast (Int.natAbs_of_nonneg hp.le).symm
        simpa using h1]
      exact ratPowBound_of_natAbs_den hp0 (hnum_bnd j) hd_bnd
  have habs : ∀ j : Fin d, |basicSol A b U hU j| ≤ (2 : ℚ) ^ φ :=
    fun j => abs_le_pow_of_ratPowBound (hrat j)
  have hsq : sqNorm (basicSol A b U hU) ≤ (d : ℚ) * (2 : ℚ) ^ (2 * φ) := by
    have hterm : ∀ j : Fin d, basicSol A b U hU j * basicSol A b U hU j ≤ (2 : ℚ) ^ (2 * φ) := fun j => by
      have h1 := habs j
      rw [← sq, ← sq_abs (basicSol A b U hU j)]
      rw [show (2 : ℚ) ^ (2 * φ) = ((2 : ℚ) ^ φ) ^ 2 by rw [mul_comm, pow_mul]]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc sqNorm (basicSol A b U hU) = ∑ j : Fin d, basicSol A b U hU j * basicSol A b U hU j := rfl
      _ ≤ ∑ _j : Fin d, (2 : ℚ) ^ (2 * φ) := Finset.sum_le_sum fun j _ => hterm j
      _ = (d : ℚ) * (2 : ℚ) ^ (2 * φ) := by simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨denom, num, hdn0, hd_bnd, hnum_bnd, hsol, hrat, habs, hsq⟩

/-- Explicit bit-size strict violation gap for any basic solution `u` and non-tight inequality
`b i < A i ⬝ᵥ u`: `b i + 2 ^ (-(2 * sysBitSize A b : ℤ)) ≤ A i ⬝ᵥ u`. -/
theorem basicSol_deltaGap_bitSize_bound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) (i : Fin m)
    (hgt : b i < A i ⬝ᵥ basicSol A b U hU) :
    b i + (2 : ℚ) ^ (-(2 * (sysBitSize A b : ℤ))) ≤ A i ⬝ᵥ basicSol A b U hU := by
  let φ := sysBitSize A b
  obtain ⟨denom, num, hdn0, hd_bnd, _, hsol, _, _, _⟩ := basicSol_bitSize_bound A b U hU
  obtain ⟨Di, wi, zi, hDi_pos, hwi_eq, hzi_eq, hrow_bnd⟩ := clear_row_den_bound (A i) (b i)
  let N_int : ℤ := (∑ j : Fin d, wi j * num j) - zi * denom
  have hDiff_eq : A i ⬝ᵥ basicSol A b U hU - b i =
      ((N_int : ℤ) : ℚ) / (((Di : ℤ) * denom : ℤ) : ℚ) := by
    have hDi0 : (Di : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDi_pos.ne'
    have hdq0 : (denom : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdn0
    have hdot : A i ⬝ᵥ basicSol A b U hU = (∑ j : Fin d, (wi j : ℚ) * (num j : ℚ)) /
        ((Di : ℚ) * (denom : ℚ)) := by
      dsimp only [dotProduct]
      rw [sum_div_rat]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsol j]
      have hAi : A i j = (wi j : ℚ) / (Di : ℚ) := by
        rw [← hwi_eq j]; field_simp [hDi0]
      rw [hAi]; field_simp [hDi0, hdq0]
    have hbi : b i = (zi : ℚ) / (Di : ℚ) := by rw [← hzi_eq]; field_simp [hDi0]
    rw [hdot, hbi]
    push_cast [N_int]
    field_simp [hDi0, hdq0]
  have hDiff_pos : 0 < A i ⬝ᵥ basicSol A b U hU - b i := sub_pos.mpr hgt
  rw [hDiff_eq] at hDiff_pos
  have hDen_abs : ((Di : ℤ) * denom).natAbs ≤ 2 ^ (2 * φ) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hDi_bnd : Di ≤ 2 ^ φ := by
      have h1 := hrow_bnd
      have h2 : ineqBitSize (A i) (b i) ≤ φ := ineqBitSize_le_sysBitSize A b i
      exact le_trans (by omega : Di ≤ 2 ^ ineqBitSize (A i) (b i)) (Nat.pow_le_pow_right (by decide) h2)
    rw [show 2 * φ = φ + φ by omega, pow_add]
    exact Nat.mul_le_mul hDi_bnd hd_bnd
  have hinv_ge : (2 : ℚ) ^ (-(2 * (φ : ℤ))) ≤ |((N_int : ℚ) / (((Di : ℤ) * denom : ℤ) : ℚ))| := by
    have hpos_num : 1 ≤ N_int.natAbs := by
      by_contra hlt
      have h0 : N_int = 0 := Int.natAbs_eq_zero.mp (by omega)
      rw [h0] at hDiff_pos; norm_num at hDiff_pos
    have hq_pos : (0 : ℚ) < (((Di : ℤ) * denom).natAbs : ℚ) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact_mod_cast (Nat.mul_pos hDi_pos (Int.natAbs_pos.mpr hdn0))
    rw [abs_div, abs_intCast_rat N_int, abs_intCast_rat ((Di : ℤ) * denom)]
    have h1 : (1 : ℚ) / (2 : ℚ) ^ (2 * φ) ≤ (N_int.natAbs : ℚ) / (((Di : ℤ) * denom).natAbs : ℚ) :=
      div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hpos_num) hq_pos (by exact_mod_cast hDen_abs)
    have hlhs : (2 : ℚ) ^ (-(2 * (φ : ℤ))) = (1 : ℚ) / (2 : ℚ) ^ (2 * φ) := by
      rw [zpow_neg, one_div, show (2 : ℤ) * (φ : ℤ) = ((2 * φ : ℕ) : ℤ) from by push_cast; rfl,
        zpow_natCast]
    rwa [hlhs]
  rw [abs_of_pos hDiff_pos, ← hDiff_eq] at hinv_ge
  linarith

-- ================================================================================================
-- Section 3: Lemma 5.6 (Cauchy Polynomial Root Bounds over ℚ)
-- ================================================================================================

-- Algebraic telescoping helper: `(x - 1) * ∑ i ∈ range n, x ^ i = x ^ n - 1` over `ℚ`.
private theorem sub_one_mul_geom_sum_rat (x : ℚ) :
    ∀ n : ℕ, (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, sub_one_mul_geom_sum_rat x n, pow_succ]
    ring

/-- **Lemma 5.6 (Cauchy Upper Root Bound over `ℚ`):** If `c n ≠ 0`,
`|c i| ≤ M` for all `i < n`, and `polyEval c n ξ = 0`, then
`|ξ| ≤ 1 + M / |c n|`. -/
theorem lemma5_6_cauchy_upper (c : ℕ → ℚ) (n : ℕ) (M ξ : ℚ)
    (hcn : c n ≠ 0) (hM : ∀ i < n, |c i| ≤ M) (hroot : polyEval c n ξ = 0) :
    |ξ| ≤ 1 + M / |c n| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polyEval] at hroot; exact absurd hroot hcn
  · have hM_nn : 0 ≤ M := le_trans (abs_nonneg (c 0)) (hM 0 hn)
    by_cases hle1 : |ξ| ≤ 1
    · exact le_trans hle1 (le_add_of_nonneg_right (div_nonneg hM_nn (abs_nonneg _)))
    · have h1_lt : 1 < |ξ| := lt_of_not_ge hle1
      have hξ_pos : 0 < |ξ| := lt_trans zero_lt_one h1_lt
      have hcn_pos : 0 < |c n| := abs_pos.mpr hcn
      have hsplit : c n * ξ ^ n = - ∑ i ∈ Finset.range n, c i * ξ ^ i := by
        dsimp only [polyEval] at hroot
        rw [Finset.sum_range_succ] at hroot
        linarith
      have habs_eq : |c n| * |ξ| ^ n = |∑ i ∈ Finset.range n, c i * ξ ^ i| := by
        rw [← abs_pow, ← abs_mul, hsplit, abs_neg]
      have hsum_le : |∑ i ∈ Finset.range n, c i * ξ ^ i| ≤ M * ∑ i ∈ Finset.range n, |ξ| ^ i := by
        calc |∑ i ∈ Finset.range n, c i * ξ ^ i|
            ≤ ∑ i ∈ Finset.range n, |c i * ξ ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range n, |c i| * |ξ| ^ i := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [abs_mul, abs_pow]
          _ ≤ ∑ i ∈ Finset.range n, M * |ξ| ^ i := Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (hM i (Finset.mem_range.mp hi)) (pow_nonneg hξ_pos.le _)
          _ = M * ∑ i ∈ Finset.range n, |ξ| ^ i := (Finset.mul_sum _ _ _).symm
      have hgeom : (|ξ| - 1) * ∑ i ∈ Finset.range n, |ξ| ^ i = |ξ| ^ n - 1 :=
        sub_one_mul_geom_sum_rat |ξ| n
      have hgeom_lt : (|ξ| - 1) * ∑ i ∈ Finset.range n, |ξ| ^ i < |ξ| ^ n := by
        rw [hgeom]; linarith
      have h1 : |c n| * |ξ| ^ n ≤ M * ∑ i ∈ Finset.range n, |ξ| ^ i := habs_eq ▸ hsum_le
      have hmul_sub : (|ξ| - 1) * |c n| * |ξ| ^ n ≤ M * |ξ| ^ n := by
        calc (|ξ| - 1) * |c n| * |ξ| ^ n
            = (|ξ| - 1) * (|c n| * |ξ| ^ n) := by ring
          _ ≤ (|ξ| - 1) * (M * ∑ i ∈ Finset.range n, |ξ| ^ i) :=
              mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h1_lt.le)
          _ = M * ((|ξ| - 1) * ∑ i ∈ Finset.range n, |ξ| ^ i) := by ring
          _ ≤ M * |ξ| ^ n := mul_le_mul_of_nonneg_left hgeom_lt.le hM_nn
      have hpow_pos : (0 : ℚ) < |ξ| ^ n := pow_pos hξ_pos n
      have hdiff_le : (|ξ| - 1) * |c n| ≤ M := by nlinarith
      have hdiv : |ξ| - 1 ≤ M / |c n| := (le_div_iff₀ hcn_pos).mpr hdiff_le
      linarith

/-- **Lemma 5.6 (Cauchy Lower Root Bound over `ℚ`):** If `c 0 ≠ 0`,
`|c i| ≤ M` for all `1 ≤ i ≤ n`, and `ξ ≠ 0` satisfies `polyEval c n ξ = 0`, then
`1 / (1 + M / |c 0|) ≤ |ξ|`. -/
theorem lemma5_6_cauchy_lower (c : ℕ → ℚ) (n : ℕ) (M ξ : ℚ)
    (hc0 : c 0 ≠ 0) (hM : ∀ i ∈ Finset.Icc 1 n, |c i| ≤ M)
    (hξ0 : ξ ≠ 0) (hroot : polyEval c n ξ = 0) :
    1 / (1 + M / |c 0|) ≤ |ξ| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polyEval] at hroot; exact absurd hroot hc0
  · let cRev : ℕ → ℚ := fun i => if i ≤ n then c (n - i) else 0
    have hrev_root : polyEval cRev n ξ⁻¹ = 0 := by
      have hsum_eq : polyEval cRev n ξ⁻¹ = ξ⁻¹ ^ n * polyEval c n ξ := by
        dsimp only [polyEval]
        rw [Finset.mul_sum]
        have hl : ∑ i ∈ Finset.range (n + 1), cRev i * (ξ⁻¹) ^ i =
            ∑ i ∈ Finset.range (n + 1), c (n - i) * ((ξ⁻¹) ^ n * ξ ^ (n - i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hr : (ξ⁻¹) ^ i = (ξ⁻¹) ^ n * ξ ^ (n - i) := by
            have hinv_split : (ξ⁻¹) ^ n = (ξ⁻¹) ^ i * (ξ⁻¹) ^ (n - i) := by
              rw [← pow_add, Nat.add_sub_of_le hin]
            rw [hinv_split, mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ0, one_pow, mul_one]
          simp only [cRev, hin, ↓reduceIte, hr]
        rw [hl]
        have hr_refl : ∑ i ∈ Finset.range (n + 1), ξ⁻¹ ^ n * (c i * ξ ^ i) =
            ∑ i ∈ Finset.range (n + 1), ξ⁻¹ ^ n * (c (n - i) * ξ ^ (n - i)) := by
          rw [← Finset.sum_range_reflect (fun k => ξ⁻¹ ^ n * (c k * ξ ^ k)) (n + 1)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Nat.add_sub_cancel]
        rw [hr_refl]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq, hroot, mul_zero]
    have hcRev_n : cRev n ≠ 0 := by simp [cRev, hc0]
    have hM_rev : ∀ i < n, |cRev i| ≤ M := fun i hi => by
      have hin : i ≤ n := hi.le
      simp only [cRev, hin, ↓reduceIte]
      exact hM (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hup := lemma5_6_cauchy_upper cRev n M ξ⁻¹ hcRev_n hM_rev hrev_root
    simp only [cRev, le_refl, ↓reduceIte, Nat.sub_self] at hup
    rw [abs_inv] at hup
    have hpos_inv : 0 < |ξ|⁻¹ := inv_pos.mpr (abs_pos.mpr hξ0)
    have hdiv := one_div_le_one_div_of_le hpos_inv hup
    simpa [one_div] using hdiv

-- Purely rational tail estimate replacing IVT for small `x`: `(1 - |x|) * |P(x) - c 0| ≤ M * |x|`.
private theorem polyEval_tail_abs_le (c : ℕ → ℚ) (n : ℕ) (M x : ℚ)
    (hM_nn : 0 ≤ M) (hM : ∀ i ∈ Finset.Icc 1 n, |c i| ≤ M) (hx1 : |x| < 1) :
    (1 - |x|) * |polyEval c n x - c 0| ≤ M * |x| := by
  have h1x_nn : 0 ≤ 1 - |x| := sub_nonneg.mpr hx1.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [polyEval, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      sub_self, abs_zero, mul_zero]
    exact mul_nonneg hM_nn (abs_nonneg x)
  · have hdiff : polyEval c n x - c 0 = ∑ i ∈ Finset.range n, c (i + 1) * x ^ (i + 1) := by
      dsimp only [polyEval]
      rw [Finset.sum_range_succ']
      ring
    have habs_le : |polyEval c n x - c 0| ≤ M * |x| * ∑ i ∈ Finset.range n, |x| ^ i := by
      rw [hdiff]
      calc |∑ i ∈ Finset.range n, c (i + 1) * x ^ (i + 1)|
          ≤ ∑ i ∈ Finset.range n, |c (i + 1) * x ^ (i + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range n, |c (i + 1)| * |x| ^ (i + 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range n, M * |x| ^ (i + 1) := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right
              (hM (i + 1) (Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩))
              (pow_nonneg (abs_nonneg x) _)
        _ = M * |x| * ∑ i ∈ Finset.range n, |x| ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_succ']; ring
    have hgeom : (1 - |x|) * ∑ i ∈ Finset.range n, |x| ^ i = 1 - |x| ^ n := by
      have hg := sub_one_mul_geom_sum_rat |x| n
      linarith
    have hgeom_le : (1 - |x|) * ∑ i ∈ Finset.range n, |x| ^ i ≤ 1 := by
      rw [hgeom]; linarith [pow_nonneg (abs_nonneg x) n]
    calc (1 - |x|) * |polyEval c n x - c 0|
        ≤ (1 - |x|) * (M * |x| * ∑ i ∈ Finset.range n, |x| ^ i) :=
          mul_le_mul_of_nonneg_left habs_le h1x_nn
      _ = M * |x| * ((1 - |x|) * ∑ i ∈ Finset.range n, |x| ^ i) := by ring
      _ ≤ M * |x| * 1 := mul_le_mul_of_nonneg_left hgeom_le (mul_nonneg hM_nn (abs_nonneg x))
      _ = M * |x| := mul_one _

-- Rational Cauchy-radius stability bound: if `|x| < 1 / (1 + M / B)`, `|P(x) - c 0| < B`.
private theorem polyEval_diff_lt_of_bound (c : ℕ → ℚ) (n : ℕ) (M B x : ℚ)
    (hB : 0 < B) (hM_nn : 0 ≤ M) (hM : ∀ i ∈ Finset.Icc 1 n, |c i| ≤ M)
    (hx : |x| < 1 / (1 + M / B)) :
    |polyEval c n x - c 0| < B := by
  have hden_pos : 0 < 1 + M / B := by
    have : 0 ≤ M / B := div_nonneg hM_nn hB.le
    linarith
  have h1_le : 1 ≤ 1 + M / B := by
    have : 0 ≤ M / B := div_nonneg hM_nn hB.le
    linarith
  have hx1 : |x| < 1 := lt_of_lt_of_le hx (div_le_self zero_le_one h1_le)
  have h1x_pos : 0 < 1 - |x| := sub_pos.mpr hx1
  have htail := polyEval_tail_abs_le c n M x hM_nn hM hx1
  have hmul_den : |x| * (1 + M / B) < 1 := (lt_div_iff₀ hden_pos).mp hx
  have hB_mul : |x| * (B + M) < B := by
    have heq : |x| * (B + M) = B * (|x| * (1 + M / B)) := by field_simp [hB.ne']
    rw [heq]; nlinarith
  have hMx : M * |x| < (1 - |x|) * B := by linarith
  have hlt : (1 - |x|) * |polyEval c n x - c 0| < (1 - |x|) * B := lt_of_le_of_lt htail hMx
  exact (mul_lt_mul_iff_right₀ h1x_pos).mp hlt

-- Sign preservation of a rational polynomial inside the Cauchy radius around zero.
private theorem polyEval_sign_of_cauchy_bound (c : ℕ → ℚ) (n : ℕ) (M x : ℚ)
    (hc0 : c 0 ≠ 0) (hM_nn : 0 ≤ M) (hM : ∀ i ∈ Finset.Icc 1 n, |c i| ≤ M)
    (hx : |x| < 1 / (1 + M / |c 0|)) :
    (0 < c 0 → 0 < polyEval c n x) ∧ (c 0 < 0 → polyEval c n x < 0) := by
  have hd := polyEval_diff_lt_of_bound c n M |c 0| x (abs_pos.mpr hc0) hM_nn hM hx
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · rw [abs_of_pos hpos] at hd
    have h := (abs_lt.mp hd).1
    linarith
  · rw [abs_of_neg hneg] at hd
    have h := (abs_lt.mp hd).2
    linarith

-- ================================================================================================
-- Section 4: Pointed Rational Polyhedron Optimal Basis Existence
-- ================================================================================================

-- Extract a basis `U ⊆ S` whenever the rows of `A` in `S` span `ℚ^d`.
private theorem extract_basis_of_span_top_subset {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (S : Finset (Fin m))
    (hspan : Submodule.span ℚ (Set.range fun i : S => A i.1) = ⊤) :
    ∃ U ⊆ S, IsBasis A U := by
  classical
  obtain ⟨bset, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent ℚ (Set.range fun i : S => A i.1)
  have hb_fin : bset.Finite := Set.Finite.subset (Set.finite_range _) hb_sub
  have hpre : ∀ w : bset, ∃ i ∈ S, A i = w.1 := fun w => by
    rcases hb_sub w.2 with ⟨⟨i, hi⟩, hAi⟩; exact ⟨i, hi, hAi⟩
  choose f hf_mem hf_eq using hpre
  let U : Finset (Fin m) :=
    hb_fin.toFinset.attach.image fun w => f ⟨w.1, hb_fin.mem_toFinset.mp w.2⟩
  have hU_sub : U ⊆ S := fun i hi => by
    rcases Finset.mem_image.mp hi with ⟨⟨w, hw⟩, _, rfl⟩
    exact hf_mem ⟨w, hb_fin.mem_toFinset.mp hw⟩
  have hU_range : Set.range (fun u : U => A u.1) = bset := by
    ext y; constructor
    · rintro ⟨⟨i, hi⟩, hAi⟩; rcases Finset.mem_image.mp hi with ⟨⟨w, hw⟩, _, rfl⟩
      change A (f ⟨w, hb_fin.mem_toFinset.mp hw⟩) = y at hAi
      rw [hf_eq ⟨w, hb_fin.mem_toFinset.mp hw⟩] at hAi
      exact hAi ▸ hb_fin.mem_toFinset.mp hw
    · intro hy; exact ⟨⟨f ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hb_fin.mem_toFinset.mpr hy⟩,
        Finset.mem_attach _ _, rfl⟩⟩, hf_eq ⟨y, hy⟩⟩
  have hU_li : LinearIndependent ℚ (fun u : U => A u.1) := by
    have hinj : Function.Injective (fun u : U => A u.1) := fun ⟨i1, hi1⟩ ⟨i2, hi2⟩ heq => by
      rcases Finset.mem_image.mp hi1 with ⟨⟨w1, hw1⟩, _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨⟨w2, hw2⟩, _, rfl⟩
      dsimp only at heq
      rw [hf_eq ⟨w1, hb_fin.mem_toFinset.mp hw1⟩, hf_eq ⟨w2, hb_fin.mem_toFinset.mp hw2⟩] at heq
      subst heq; rfl
    exact hb_li.comp (fun u : U => ⟨A u.1, hU_range ▸ ⟨u, rfl⟩⟩)
      fun _ _ hab => hinj (congrArg Subtype.val hab)
  have hU_card : U.card = d := by
    have hfin := Module.finrank_eq_card_basis
      (Module.Basis.mk hU_li (by rw [hU_range, hb_span, hspan]))
    rw [Module.finrank_fin_fun, Fintype.card_coe] at hfin; exact hfin.symm
  exact ⟨U, hU_sub, hU_card, hU_li⟩

-- Pointed polyhedron restricted to row subset `S`: if bounded below along `c`, achieves a vertex
-- / feasible basis with objective `≤ c ⬝ᵥ x0`.
private theorem pointed_exists_feasible_basis_le_obj_on {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (S : Finset (Fin m)) (rhs : Fin m → ℚ)
    (hU0 : ∃ U0 ⊆ S, IsBasis A U0) {x0 : Fin d → ℚ}
    (hx0 : ∀ i ∈ S, A i ⬝ᵥ x0 ≤ rhs i) (c : Fin d → ℚ) (lb : ℚ)
    (hlb : ∀ y, (∀ i ∈ S, A i ⬝ᵥ y ≤ rhs i) → lb ≤ c ⬝ᵥ y) :
    ∃ U ⊆ S, ∃ hU : IsBasis A U,
      (∀ i ∈ S, A i ⬝ᵥ basicSol A rhs U hU ≤ rhs i) ∧
      c ⬝ᵥ basicSol A rhs U hU ≤ c ⬝ᵥ x0 := by
  classical
  have hker0 : ∀ dir : Fin d → ℚ, (∀ i ∈ S, A i ⬝ᵥ dir = 0) → dir = 0 := by
    intro dir hdir
    obtain ⟨U0, hU0S, hU0B⟩ := hU0
    let M0 := basisMatrix A U0 hU0B.1
    have hdet0 : IsUnit M0.det :=
      isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U0 hU0B.1).mpr hU0B)
    have hMul : M0 *ᵥ dir = 0 := by
      ext r
      change basisMatrix A U0 hU0B.1 r ⬝ᵥ dir = 0
      rw [basisMatrix_row]
      exact hdir _ (hU0S (U0.orderIsoOfFin hU0B.1 r).2)
    have hinv := congrArg (M0⁻¹ *ᵥ ·) hMul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0,
      Matrix.one_mulVec, mulVec_zero] at hinv
  let act (x : Fin d → ℚ) : Finset (Fin m) := S.filter fun i => A i ⬝ᵥ x = rhs i
  let rankAct (x : Fin d → ℚ) : ℕ :=
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : act x => A i.1))
  have hmain : ∀ (k : ℕ) (x : Fin d → ℚ),
      (∀ i ∈ S, A i ⬝ᵥ x ≤ rhs i) → c ⬝ᵥ x ≤ c ⬝ᵥ x0 → d - rankAct x ≤ k →
      ∃ U ⊆ S, ∃ hU : IsBasis A U,
        (∀ i ∈ S, A i ⬝ᵥ basicSol A rhs U hU ≤ rhs i) ∧
        c ⬝ᵥ basicSol A rhs U hU ≤ c ⬝ᵥ x0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hxS hcx hdiff
      by_cases hfull : rankAct x = d
      · have hRtop : Submodule.span ℚ (Set.range fun i : act x => A i.1) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [show Module.finrank ℚ _ = rankAct x from rfl, hfull, Module.finrank_fin_fun])
        obtain ⟨U, hU_sub, hU⟩ := extract_basis_of_span_top_subset A (act x) hRtop
        have hUS : U ⊆ S := fun i hi => (Finset.mem_filter.mp (hU_sub hi)).1
        have hx_eq : x = basicSol A rhs U hU :=
          eq_basicSol_of_forall_eq A rhs U hU fun i hi => (Finset.mem_filter.mp (hU_sub hi)).2
        exact ⟨U, hUS, hU, hx_eq ▸ hxS, hx_eq ▸ hcx⟩
      · have hRne : Submodule.span ℚ (Set.range fun i : act x => A i.1) ≠ ⊤ := fun htop =>
          hfull (by change Module.finrank ℚ _ = d; rw [htop, finrank_top, Module.finrank_fin_fun])
        obtain ⟨dir0, hdir0, hact0⟩ := exists_perp_of_span_ne_top A (act x) hRne
        let dir1 : Fin d → ℚ := if c ⬝ᵥ dir0 ≤ 0 then dir0 else -dir0
        have hdir1_ne : dir1 ≠ 0 := by
          dsimp only [dir1]; split_ifs; exact hdir0; exact neg_ne_zero.mpr hdir0
        have hdir1_c : c ⬝ᵥ dir1 ≤ 0 := by
          dsimp only [dir1]; split_ifs with h; exact h; rw [dotProduct_neg]; linarith
        have hdir1_act : ∀ i ∈ act x, A i ⬝ᵥ dir1 = 0 := fun i hi => by
          dsimp only [dir1]; split_ifs; exact hact0 i hi; rw [dotProduct_neg, hact0 i hi, neg_zero]
        have hdir_choice : ∃ dir : Fin d → ℚ, dir ≠ 0 ∧ c ⬝ᵥ dir ≤ 0 ∧
            (∀ i ∈ act x, A i ⬝ᵥ dir = 0) ∧ (∃ i ∈ S, 0 < A i ⬝ᵥ dir) := by
          by_cases hc_lt : c ⬝ᵥ dir1 < 0
          · have hex : ∃ i ∈ S, 0 < A i ⬝ᵥ dir1 := by
              by_contra hno
              have hle : ∀ i ∈ S, A i ⬝ᵥ dir1 ≤ 0 := fun i hi => by
                by_contra hpos; exact hno ⟨i, hi, not_le.mp hpos⟩
              let t : ℚ := max 1 ((lb - c ⬝ᵥ x - 1) / (c ⬝ᵥ dir1))
              have ht_nn : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
              have hyS : ∀ i ∈ S, A i ⬝ᵥ (x + t • dir1) ≤ rhs i := fun i hi => by
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
                linarith [hxS i hi, mul_nonpos_of_nonneg_of_nonpos ht_nn (hle i hi)]
              have hcy : c ⬝ᵥ (x + t • dir1) < lb := by
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
                have ht_ge : (lb - c ⬝ᵥ x - 1) / (c ⬝ᵥ dir1) ≤ t := le_max_right _ _
                have hmul := mul_le_mul_of_nonpos_right ht_ge hc_lt.le
                rw [div_mul_cancel₀ _ hc_lt.ne] at hmul
                linarith
              linarith [hlb _ hyS]
            exact ⟨dir1, hdir1_ne, hdir1_c, hdir1_act, hex⟩
          · have hc0 : c ⬝ᵥ dir1 = 0 := le_antisymm hdir1_c (not_lt.mp hc_lt)
            have hex_ne : ∃ i ∈ S, A i ⬝ᵥ dir1 ≠ 0 := by
              by_contra hno
              exact hdir1_ne (hker0 dir1 fun i hi => by
                by_contra hnz; exact hno ⟨i, hi, hnz⟩)
            rcases hex_ne with ⟨i0, hi0S, hi0_ne⟩
            rcases lt_or_gt_of_ne hi0_ne with hneg | hpos
            · refine ⟨-dir1, neg_ne_zero.mpr hdir1_ne, by rw [dotProduct_neg, hc0, neg_zero],
                fun i hi => by rw [dotProduct_neg, hdir1_act i hi, neg_zero],
                ⟨i0, hi0S, by rw [dotProduct_neg]; linarith⟩⟩
            · exact ⟨dir1, hdir1_ne, hdir1_c, hdir1_act, ⟨i0, hi0S, hpos⟩⟩
        rcases hdir_choice with ⟨dir, _, hdir_c, hdir_act, i0, hi0S, hi0_pos⟩
        let posRows : Finset (Fin m) := S.filter fun i => 0 < A i ⬝ᵥ dir
        let ratio (i : Fin m) : ℚ := (rhs i - A i ⬝ᵥ x) / (A i ⬝ᵥ dir)
        obtain ⟨i1, hi1_mem, hi1_min⟩ := Finset.exists_min_image posRows ratio
          ⟨i0, Finset.mem_filter.mpr ⟨hi0S, hi0_pos⟩⟩
        have hi1S : i1 ∈ S := (Finset.mem_filter.mp hi1_mem).1
        have hi1_pos : 0 < A i1 ⬝ᵥ dir := (Finset.mem_filter.mp hi1_mem).2
        have hi1_not : i1 ∉ act x := fun hm => by linarith [hdir_act i1 hm]
        have hstrict : A i1 ⬝ᵥ x < rhs i1 := lt_of_le_of_ne (hxS i1 hi1S) fun heq =>
          hi1_not (Finset.mem_filter.mpr ⟨hi1S, heq⟩)
        let t := ratio i1
        have ht_nn : 0 ≤ t := (div_pos (sub_pos.mpr hstrict) hi1_pos).le
        let x' := x + t • dir
        have hx'S : ∀ i ∈ S, A i ⬝ᵥ x' ≤ rhs i := fun i hi => by
          change A i ⬝ᵥ (x + t • dir) ≤ rhs i
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          by_cases hdi : 0 < A i ⬝ᵥ dir
          · have hmul := mul_le_mul_of_nonneg_right
              (hi1_min i (Finset.mem_filter.mpr ⟨hi, hdi⟩)) hdi.le
            rw [div_mul_cancel₀ _ hdi.ne'] at hmul; linarith
          · linarith [hxS i hi, mul_nonpos_of_nonneg_of_nonpos ht_nn (not_lt.mp hdi)]
        have hcx' : c ⬝ᵥ x' ≤ c ⬝ᵥ x0 := by
          change c ⬝ᵥ (x + t • dir) ≤ c ⬝ᵥ x0
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith [mul_nonpos_of_nonneg_of_nonpos ht_nn hdir_c]
        have hact_sub : act x ⊆ act x' := fun i hi => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_act i hi, mul_zero, add_zero]
            exact (Finset.mem_filter.mp hi).2⟩
        have hi1_act' : i1 ∈ act x' := Finset.mem_filter.mpr ⟨hi1S, by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
            show t * (A i1 ⬝ᵥ dir) = rhs i1 - A i1 ⬝ᵥ x from div_mul_cancel₀ _ hi1_pos.ne']
          ring⟩
        have hAi1_not : A i1 ∉ Submodule.span ℚ (Set.range fun i : act x => A i.1) := fun hm => by
          rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hm with ⟨coeff, hc⟩
          have hsum : coeff.sum (fun i a => a • A i.1) ⬝ᵥ dir = 0 := by
            rw [Finsupp.sum, sum_dotProduct]
            exact Finset.sum_eq_zero fun i _ => by
              rw [smul_dotProduct, smul_eq_mul, hdir_act i.1 i.2, mul_zero]
          rw [hc] at hsum; linarith
        let R0 := Submodule.span ℚ (Set.range fun i : act x => A i.1)
        let R1 := Submodule.span ℚ (Set.range fun i : act x' => A i.1)
        have hrank_lt : rankAct x < rankAct x' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
          (Submodule.span_le.mpr fun _ ⟨⟨i, hi⟩, h⟩ => h ▸ Submodule.subset_span ⟨⟨i, hact_sub hi⟩, rfl⟩)
          fun heq => hAi1_not (by
            have hi : A i1 ∈ R1 := Submodule.subset_span ⟨⟨i1, hi1_act'⟩, rfl⟩
            dsimp only [R0, R1] at heq hi ⊢; rwa [heq]))
        have hrank_le : rankAct x ≤ d := by
          simpa [rankAct] using
            Submodule.finrank_le (Submodule.span ℚ (Set.range fun i : act x => A i.1))
        exact ih (k - 1) (by omega) x' hx'S hcx' (by omega)
  exact hmain d x0 hx0 (le_refl _) (Nat.sub_le d _)

-- ================================================================================================
-- Section 5: Perturbation Polynomial Expansion, Claim 5.5, Claim 5.7, and Lemma 5.4
-- ================================================================================================

/-- Perturbed right-hand side `(b + b^ϵ)_i = b_i + ϵ^{i+1}` (1-indexed power matches `b^ϵ_1, …, b^ϵ_m`). -/
def bEps {m : ℕ} (b : Fin m → ℚ) (ϵ : ℚ) : Fin m → ℚ :=
  fun i => b i + ϵ ^ (i.1 + 1)

-- Combinatorial inequality: `1 + ∑ j, f j ≤ ∏ j, (1 + f j)` over `Fin d → ℕ`.
private theorem sum_add_one_le_prod_add_one :
    ∀ {d : ℕ} (f : Fin d → ℕ), 1 + ∑ j : Fin d, f j ≤ ∏ j : Fin d, (1 + f j)
  | 0, _ => by simp
  | d + 1, f => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have ih := sum_add_one_le_prod_add_one (fun j : Fin d => f j.castSucc)
    have hprod_pos : 1 ≤ ∏ j : Fin d, (1 + f j.castSucc) :=
      Finset.one_le_prod fun _ _ => by omega
    nlinarith

-- Product of `(1 + |entry|)` across a rationalized integer row `(A_int i, b_int i)` is `≤ 2 ^ ineqBitSize`.
private theorem prod_add_one_int_row_le_pow {d : ℕ} (w : Fin d → ℤ) (z : ℤ) :
    (1 + z.natAbs) * (∏ j : Fin d, (1 + (w j).natAbs)) ≤
      2 ^ ineqBitSize (intVecToRat w) (z : ℚ) := by
  have hz : 1 + z.natAbs ≤ 2 ^ ratBitSize (z : ℚ) := by
    have h := natAbs_add_one_mul_den_le (z : ℚ)
    simp only [Rat.den_intCast, mul_one, Rat.num_intCast] at h
    exact le_trans (by omega) (le_trans h (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hw : ∀ j : Fin d, 1 + (w j).natAbs ≤ 2 ^ ratBitSize (intVecToRat w j) := fun j => by
    have h := natAbs_add_one_mul_den_le ((w j : ℤ) : ℚ)
    simp only [Rat.den_intCast, mul_one, Rat.num_intCast] at h
    change 1 + (w j).natAbs ≤ 2 ^ ratBitSize ((w j : ℤ) : ℚ)
    exact le_trans (by omega) (le_trans h (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hprod : ∏ j : Fin d, (1 + (w j).natAbs) ≤
      2 ^ (∑ j : Fin d, ratBitSize (intVecToRat w j)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j _ => hw j
  have hmul := Nat.mul_le_mul hz hprod
  rw [← pow_add] at hmul
  exact le_trans hmul (Nat.pow_le_pow_right (by decide) (by dsimp only [ineqBitSize, vecBitSize]; omega))

-- `1 + ∑ j, |(w j).natAbs| ≤ 2 ^ ineqBitSize (intVecToRat w) (z : ℚ)`.
private theorem row_l1_add_one_le_pow {d : ℕ} (w : Fin d → ℤ) (z : ℤ) :
    1 + ∑ j : Fin d, (w j).natAbs ≤ 2 ^ ineqBitSize (intVecToRat w) (z : ℚ) := by
  have h1 := sum_add_one_le_prod_add_one (fun j => (w j).natAbs)
  have h2 := prod_add_one_int_row_le_pow w z
  have hz1 : 1 ≤ 1 + z.natAbs := by omega
  exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) h2)

-- Integer submatrix indexed by a basis `U` of `A_int`.
private def intBasisMatrix {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (U : Finset (Fin m))
    (hcard : U.card = d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c => A_int (U.orderIsoOfFin hcard r).1 c

-- Integer determinant cofactor of column `j` replaced by unit vector `Pi.single r 1`.
private def cofDet {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (U : Finset (Fin m))
    (hU : IsBasis (intMatrixToRat A_int) U) (j r : Fin d) : ℤ :=
  let M_int := intBasisMatrix A_int U hU.1
  (M_int.updateCol j (Pi.single r 1)).det

-- Integer basis determinant bound `1 ≤ |denom| ≤ 2 ^ sysBitSize A b`.
private theorem intBasis_det_bounds {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) :
    let M_int := intBasisMatrix A_int U hU.1
    M_int.det ≠ 0 ∧ M_int.det.natAbs ≤ 2 ^ sysBitSize (intMatrixToRat A_int) (intVecToRat b_int) := by
  classical
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let eU := U.orderIsoOfFin hU.1
  let M_int := intBasisMatrix A_int U hU.1
  have hMeq : basisMatrix A U hU.1 = intMatrixToRat M_int := by
    ext r c; rfl
  have hMdet_q : (M_int.det : ℚ) ≠ 0 := by
    rw [← det_intMatrixToRat M_int, ← hMeq]
    exact (basisMatrix_det_ne_zero_iff A U hU.1).mpr hU
  have hne : M_int.det ≠ 0 := fun h0 => hMdet_q (by exact_mod_cast h0)
  have hrow : ∀ r : Fin d, (∑ c : Fin d, (M_int r c).natAbs) ≤
      2 ^ ineqBitSize (A (eU r).1) (b (eU r).1) := fun r => by
    change (∑ c : Fin d, (A_int (eU r).1 c).natAbs) ≤ _
    have h : 1 + ∑ c : Fin d, (A_int (eU r).1 c).natAbs ≤
        2 ^ ineqBitSize (A (eU r).1) (b (eU r).1) :=
      row_l1_add_one_le_pow (A_int (eU r).1) (b_int (eU r).1)
    omega
  have hdet := det_natAbs_le_prod_row_l1 M_int
  have hprod : (∏ r : Fin d, ∑ c : Fin d, (M_int r c).natAbs) ≤
      ∏ r : Fin d, 2 ^ ineqBitSize (A (eU r).1) (b (eU r).1) :=
    Finset.prod_le_prod fun r _ => hrow r
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hinj : Function.Injective (fun r : Fin d => (eU r).1) := fun x y hxy =>
    eU.injective (Subtype.ext hxy)
  have hsum_le : (∑ r : Fin d, ineqBitSize (A (eU r).1) (b (eU r).1)) ≤ sysBitSize A b := by
    have heq : (∑ r : Fin d, ineqBitSize (A (eU r).1) (b (eU r).1)) =
        ∑ i ∈ Finset.univ.image (fun r : Fin d => (eU r).1), ineqBitSize (A i) (b i) := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    have hs1 : (∑ i ∈ Finset.univ.image (fun r : Fin d => (eU r).1), ineqBitSize (A i) (b i)) ≤
        ∑ i : Fin m, ineqBitSize (A i) (b i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [← heq] at hs1
    dsimp only [sysBitSize]; omega
  exact ⟨hne, le_trans hdet (le_trans hprod (Nat.pow_le_pow_right (by decide) hsum_le))⟩

-- Cofactor determinant bound `|(cofDet A_int U hU j r).natAbs| ≤ 2 ^ sysBitSize A b`.
private theorem cofDet_natAbs_le_pow {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) (j r : Fin d) :
    (cofDet A_int U hU j r).natAbs ≤
      2 ^ sysBitSize (intMatrixToRat A_int) (intVecToRat b_int) := by
  classical
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let eU := U.orderIsoOfFin hU.1
  let M_int := intBasisMatrix A_int U hU.1
  let C_int := M_int.updateCol j (Pi.single r (1 : ℤ))
  have hdet := det_natAbs_le_prod_row_l1 C_int
  have hrow : ∀ r' : Fin d, (∑ c : Fin d, (C_int r' c).natAbs) ≤
      2 ^ ineqBitSize (A (eU r').1) (b (eU r').1) := fun r' => by
    have heq_sum : (∑ c : Fin d, (C_int r' c).natAbs) ≤
        (∑ c : Fin d, (M_int r' c).natAbs) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun c => (M_int r' c).natAbs) (Finset.mem_univ j)]
      have hcj : (C_int r' j).natAbs ≤ 1 := by
        change ((M_int.updateCol j (Pi.single r 1)) r' j).natAbs ≤ 1
        rw [Matrix.updateCol_self]
        by_cases hrr : r' = r <;> simp [hrr]
      have hsum_er : ∑ c ∈ Finset.univ.erase j, (C_int r' c).natAbs =
          ∑ c ∈ Finset.univ.erase j, (M_int r' c).natAbs := by
        refine Finset.sum_congr rfl fun c hc => ?_
        change ((M_int.updateCol j (Pi.single r 1)) r' c).natAbs = _
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hc)]
      rw [hsum_er]; omega
    have h1 : 1 + ∑ c : Fin d, (M_int r' c).natAbs ≤
        2 ^ ineqBitSize (A (eU r').1) (b (eU r').1) := by
      change 1 + ∑ c : Fin d, (A_int (eU r').1 c).natAbs ≤ _
      exact row_l1_add_one_le_pow (A_int (eU r').1) (b_int (eU r').1)
    omega
  have hprod : (∏ r' : Fin d, ∑ c : Fin d, (C_int r' c).natAbs) ≤
      ∏ r' : Fin d, 2 ^ ineqBitSize (A (eU r').1) (b (eU r').1) :=
    Finset.prod_le_prod fun r' _ => hrow r'
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hinj : Function.Injective (fun r' : Fin d => (eU r').1) := fun x y hxy =>
    eU.injective (Subtype.ext hxy)
  have hsum_le : (∑ r' : Fin d, ineqBitSize (A (eU r').1) (b (eU r').1)) ≤ sysBitSize A b := by
    have heq : (∑ r' : Fin d, ineqBitSize (A (eU r').1) (b (eU r').1)) =
        ∑ i ∈ Finset.univ.image (fun r' : Fin d => (eU r').1), ineqBitSize (A i) (b i) := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    have hs1 : (∑ i ∈ Finset.univ.image (fun r' : Fin d => (eU r').1), ineqBitSize (A i) (b i)) ≤
        ∑ i : Fin m, ineqBitSize (A i) (b i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [← heq] at hs1
    dsimp only [sysBitSize]; omega
  exact le_trans hdet (le_trans hprod (Nat.pow_le_pow_right (by decide) hsum_le))

-- Exact linear decomposition of `basicSol A (bEps b ϵ) U hU j` around `basicSol A b U hU j`.
private theorem basicSol_bEps_apply {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) (ϵ : ℚ) (j : Fin d) :
    let eU := U.orderIsoOfFin hU.1
    let denom := (intBasisMatrix A_int U hU.1).det
    basicSol (intMatrixToRat A_int) (bEps b ϵ) U hU j =
      basicSol (intMatrixToRat A_int) b U hU j +
        ∑ r : Fin d, ((cofDet A_int U hU j r : ℚ) / (denom : ℚ)) * ϵ ^ ((eU r).1.1 + 1) := by
  classical
  let A := intMatrixToRat A_int
  let eU := U.orderIsoOfFin hU.1
  let M_int := intBasisMatrix A_int U hU.1
  let M := basisMatrix A U hU.1
  have hMeq : M = intMatrixToRat M_int := by ext r c; rfl
  have hMdet_ne : M.det ≠ 0 := (basisMatrix_det_ne_zero_iff A U hU.1).mpr hU
  have hMdet_eq : M.det = (M_int.det : ℚ) := by rw [hMeq, det_intMatrixToRat]
  let rhs0 : Fin d → ℚ := fun r => b (eU r).1
  let rhsEps : Fin d → ℚ := fun r => b (eU r).1 + ϵ ^ ((eU r).1.1 + 1)
  have hrhs_eq : rhsEps = rhs0 + ∑ r : Fin d, ϵ ^ ((eU r).1.1 + 1) • Pi.single r (1 : ℚ) := by
    ext k
    simp only [rhsEps, rhs0, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk; have hne : k ≠ r := hrk.symm; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  change (M⁻¹ *ᵥ rhsEps) j = (M⁻¹ *ᵥ rhs0) j + _
  rw [hrhs_eq, mulVec_add, mulVec_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hcram : M.det • (M⁻¹ *ᵥ Pi.single r (1 : ℚ)) = M.cramer (Pi.single r (1 : ℚ)) := by
    have hmul : M *ᵥ (M.det • (M⁻¹ *ᵥ Pi.single r (1 : ℚ))) = M *ᵥ M.cramer (Pi.single r (1 : ℚ)) := by
      rw [mulVec_smul, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec,
        Matrix.mulVec_cramer]
    have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
    rwa [mulVec_mulVec, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec, one_mulVec] at hinv
  have hcram_j := congrFun hcram j
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram_j
  have hupd_eq : M.updateCol j (Pi.single r (1 : ℚ)) =
      intMatrixToRat (M_int.updateCol j (Pi.single r (1 : ℤ))) := by
    ext r' c'; by_cases hcj : c' = j
    · subst hcj; simp only [Matrix.updateCol_self, intMatrixToRat, Matrix.map_apply]
      by_cases hrr : r' = r <;> simp [hrr]
    · simp only [Matrix.updateCol_ne hcj, intMatrixToRat, Matrix.map_apply]; rfl
  have hdet_num : (M.updateCol j (Pi.single r (1 : ℚ))).det = (cofDet A_int U hU j r : ℚ) := by
    rw [hupd_eq, det_intMatrixToRat]; rfl
  have hsol_j : (M⁻¹ *ᵥ Pi.single r (1 : ℚ)) j = (cofDet A_int U hU j r : ℚ) / (M_int.det : ℚ) := by
    rw [← hMdet_eq]; field_simp [hMdet_ne]; linarith [hcram_j, hdet_num]
  rw [hsol_j]; ring

-- Rewrites a decidable 'if' branch to its true branch without deprecation warnings.
private theorem my_if_pos {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := by
  split_ifs
  all_goals (first | contradiction | rfl)

-- Rewrites a decidable 'if' branch to its false branch without deprecation warnings.
private theorem my_if_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬P) {a b : α} :
    (if P then a else b) = b := by
  split_ifs
  all_goals (first | contradiction | rfl)

-- Polynomial coefficients of `h_{U, i}(ϵ) = A_i ⬝ᵥ x^{U,ϵ} - (b + b^ϵ)_i`.
private noncomputable def hPolyCoeff {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) (i : Fin m) (k : ℕ) : ℚ :=
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let eU := U.orderIsoOfFin hU.1
  let denom := (intBasisMatrix A_int U hU.1).det
  if k = 0 then A i ⬝ᵥ basicSol A b U hU - b i
  else
    (if k = i.1 + 1 then (-1 : ℚ) else 0) +
      ∑ r : Fin d,
        if k = (eU r).1.1 + 1 then
          (∑ j : Fin d, A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ)))
        else 0

-- Exact evaluation identity: `polyEval (hPolyCoeff A_int b_int U hU i) m ϵ = A i ⬝ᵥ x^{U,ϵ} - bEps b ϵ i`.
private theorem polyEval_hPolyCoeff_eq {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ)
    (b_int : Fin m → ℤ) (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U)
    (i : Fin m) (ϵ : ℚ) :
    polyEval (hPolyCoeff A_int b_int U hU i) m ϵ =
      intMatrixToRat A_int i ⬝ᵥ basicSol (intMatrixToRat A_int) (bEps (intVecToRat b_int) ϵ) U hU -
        bEps (intVecToRat b_int) ϵ i := by
  classical
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let eU := U.orderIsoOfFin hU.1
  let denom := (intBasisMatrix A_int U hU.1).det
  let fR (r : Fin d) : ℚ := ∑ j : Fin d, A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ))
  dsimp only [polyEval]
  rw [Finset.sum_range_succ']
  have hk0 : hPolyCoeff A_int b_int U hU i 0 * ϵ ^ 0 = A i ⬝ᵥ basicSol A b U hU - b i := by
    simp only [hPolyCoeff, ↓reduceIte, pow_zero, mul_one]; rfl
  have htail : ∑ k ∈ Finset.range m, hPolyCoeff A_int b_int U hU i (k + 1) * ϵ ^ (k + 1) =
      (∑ r : Fin d, fR r * ϵ ^ ((eU r).1.1 + 1)) - ϵ ^ (i.1 + 1) := by
    have hsplit : ∑ k ∈ Finset.range m, hPolyCoeff A_int b_int U hU i (k + 1) * ϵ ^ (k + 1) =
        (∑ k ∈ Finset.range m, (if k + 1 = i.1 + 1 then -ϵ ^ (k + 1) else 0)) +
          ∑ k ∈ Finset.range m,
            ∑ r : Fin d, (if k + 1 = (eU r).1.1 + 1 then fR r * ϵ ^ (k + 1) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      dsimp only [hPolyCoeff]
      simp only [hne, ↓reduceIte]
      rw [add_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [fR, A, denom, eU]
        by_cases hkr : k + 1 = (U.orderIsoOfFin hU.1 r).1.1 + 1
        · rw [my_if_pos hkr, my_if_pos hkr]
        · rw [my_if_neg hkr, my_if_neg hkr]; ring
    rw [hsplit]
    have hi_term : ∑ k ∈ Finset.range m, (if k + 1 = i.1 + 1 then -ϵ ^ (k + 1) else 0) =
        -ϵ ^ (i.1 + 1) := by
      rw [Finset.sum_eq_single i.1]
      · simp only [↓reduceIte]
      · intro k _ hki; have hne : k + 1 ≠ i.1 + 1 := by omega
        simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr i.2) hnot
    have hr_term : (∑ k ∈ Finset.range m,
        ∑ r : Fin d, (if k + 1 = (eU r).1.1 + 1 then fR r * ϵ ^ (k + 1) else 0)) =
        ∑ r : Fin d, fR r * ϵ ^ ((eU r).1.1 + 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (eU r).1.1]
      · simp only [↓reduceIte]
      · intro k _ hkr; have hne : k + 1 ≠ (eU r).1.1 + 1 := by omega
        simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr (eU r).1.2) hnot
    rw [hi_term, hr_term]; ring
  rw [hk0, htail]
  have hdot : A i ⬝ᵥ basicSol A (bEps b ϵ) U hU =
      A i ⬝ᵥ basicSol A b U hU + ∑ r : Fin d, fR r * ϵ ^ ((eU r).1.1 + 1) := by
    calc A i ⬝ᵥ basicSol A (bEps b ϵ) U hU
        = ∑ j : Fin d, A i j * (basicSol A b U hU j +
            ∑ r : Fin d, ((cofDet A_int U hU j r : ℚ) / (denom : ℚ)) * ϵ ^ ((eU r).1.1 + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [basicSol_bEps_apply A_int b U hU ϵ j]
      _ = (∑ j : Fin d, A i j * basicSol A b U hU j) +
            ∑ j : Fin d, ∑ r : Fin d,
              A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ)) * ϵ ^ ((eU r).1.1 + 1) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = A i ⬝ᵥ basicSol A b U hU + ∑ r : Fin d, fR r * ϵ ^ ((eU r).1.1 + 1) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [fR, Finset.sum_mul]
  change _ = A i ⬝ᵥ basicSol A (bEps b ϵ) U hU - bEps b ϵ i
  rw [hdot]; dsimp only [bEps]; ring

-- Coefficient bounds for `hPolyCoeff`: magnitude `≤ 2 ^ (2 * φ)` for `k ≥ 1`, and any nonzero
-- coefficient has magnitude `≥ 2 ^ (-(φ : ℤ))` when `i ∉ U`.
private theorem hPolyCoeff_bounds {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) {i : Fin m} (hiU : i ∉ U) :
    let φ := sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)
    (∀ k, 1 ≤ k → |hPolyCoeff A_int b_int U hU i k| ≤ (2 : ℚ) ^ (2 * φ)) ∧
    (∀ k ≤ m, hPolyCoeff A_int b_int U hU i k ≠ 0 →
      (2 : ℚ) ^ (-(φ : ℤ)) ≤ |hPolyCoeff A_int b_int U hU i k|) := by
  classical
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let φ := sysBitSize A b
  let eU := U.orderIsoOfFin hU.1
  let denom := (intBasisMatrix A_int U hU.1).det
  obtain ⟨hdn0, hd_bnd⟩ := intBasis_det_bounds A_int b_int U hU
  have hd1 : (1 : ℚ) ≤ |(denom : ℚ)| := by
    rw [abs_intCast_rat denom]
    exact_mod_cast (Int.natAbs_pos.mpr hdn0 : 1 ≤ denom.natAbs)
  have hd_q : (0 : ℚ) < |(denom : ℚ)| := lt_of_lt_of_le zero_lt_one hd1
  have hAi_l1 : (∑ j : Fin d, (A_int i j).natAbs) ≤ 2 ^ φ := by
    have h1 : 1 + ∑ j : Fin d, (A_int i j).natAbs ≤ 2 ^ ineqBitSize (A i) (b i) :=
      row_l1_add_one_le_pow (A_int i) (b_int i)
    have h2 : ineqBitSize (A i) (b i) ≤ φ := ineqBitSize_le_sysBitSize A b i
    exact le_trans (by omega) (Nat.pow_le_pow_right (by decide) h2)
  have hfR_bnd : ∀ r : Fin d,
      |∑ j : Fin d, A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ))| ≤ (2 : ℚ) ^ (2 * φ) ∧
      ∃ Z : ℤ, (∑ j : Fin d, A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ))) =
        (Z : ℚ) / (denom : ℚ) := fun r => by
    let Z : ℤ := ∑ j : Fin d, A_int i j * cofDet A_int U hU j r
    have heq : (∑ j : Fin d, A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ))) =
        (Z : ℚ) / (denom : ℚ) := by
      have hdq0 : (denom : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdn0
      simp_rw [← mul_div_assoc]
      rw [← sum_div_rat]
      congr 1
      dsimp only [A, intMatrixToRat, Matrix.map_apply]
      push_cast [Z]
      rfl
    have hZ_nat : Z.natAbs ≤ 2 ^ φ * 2 ^ φ := by
      have htri : (Z.natAbs : ℤ) ≤ ∑ j : Fin d, ((A_int i j).natAbs * (cofDet A_int U hU j r).natAbs : ℤ) := by
        calc (Z.natAbs : ℤ) = |∑ j : Fin d, A_int i j * cofDet A_int U hU j r| := by
                exact (Int.abs_eq_natAbs Z).symm
          _ ≤ ∑ j : Fin d, |A_int i j * cofDet A_int U hU j r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, ((A_int i j).natAbs * (cofDet A_int U hU j r).natAbs : ℤ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      have hnat : Z.natAbs ≤ ∑ j : Fin d, (A_int i j).natAbs * (cofDet A_int U hU j r).natAbs := by
        exact_mod_cast htri
      have hterm : ∑ j : Fin d, (A_int i j).natAbs * (cofDet A_int U hU j r).natAbs ≤
          ∑ j : Fin d, (A_int i j).natAbs * 2 ^ φ := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul_left _ (cofDet_natAbs_le_pow A_int b_int U hU j r)
      rw [← Finset.sum_mul] at hterm
      exact le_trans hnat (le_trans hterm (Nat.mul_le_mul_right _ hAi_l1))
    have hZ_q : |(Z : ℚ)| ≤ (2 : ℚ) ^ (2 * φ) := by
      have h1 : (Z.natAbs : ℕ) ≤ 2 ^ (2 * φ) := by rw [show 2 * φ = φ + φ by omega, pow_add]; exact hZ_nat
      rw [abs_intCast_rat Z]
      exact_mod_cast h1
    refine ⟨?_, Z, heq⟩
    rw [heq, abs_div]
    exact le_trans (div_le_self (abs_nonneg _) hd1) hZ_q
  have hval : ∀ k, 1 ≤ k →
      (hPolyCoeff A_int b_int U hU i k = -1) ∨
      (hPolyCoeff A_int b_int U hU i k = 0) ∨
      (∃ r : Fin d, hPolyCoeff A_int b_int U hU i k =
        ∑ j : Fin d, A i j * ((cofDet A_int U hU j r : ℚ) / (denom : ℚ))) := fun k hk1 => by
    have hk0 : k ≠ 0 := by omega
    by_cases hki : k = i.1 + 1
    · left
      have hno_r : ∀ r : Fin d, k ≠ (eU r).1.1 + 1 := fun r heq =>
        hiU (by rw [show i = (eU r).1 from Fin.ext (by omega)]; exact (eU r).2)
      dsimp only [hPolyCoeff]
      rw [my_if_neg hk0, my_if_pos hki]
      have hsz : (∑ r : Fin d, if k = (U.orderIsoOfFin hU.1 r).1.1 + 1 then
            ∑ j : Fin d, intMatrixToRat A_int i j *
              ((cofDet A_int U hU j r : ℚ) / ((intBasisMatrix A_int U hU.1).det : ℚ))
            else 0) = 0 := Finset.sum_eq_zero fun r _ => by
        dsimp only [eU] at hno_r
        exact my_if_neg (hno_r r)
      rw [hsz, add_zero]
    · by_cases hex : ∃ r : Fin d, k = (eU r).1.1 + 1
      · right; right
        rcases hex with ⟨r0, hr0⟩
        refine ⟨r0, ?_⟩
        dsimp only [hPolyCoeff]
        rw [my_if_neg hk0, my_if_neg hki, zero_add, Finset.sum_eq_single r0]
        · dsimp only [eU, A, denom] at hr0 ⊢
          exact my_if_pos hr0
        · intro r _ hr_ne
          have hk_ne : k ≠ (eU r).1.1 + 1 := fun heq =>
            hr_ne (eU.injective (Subtype.ext (Fin.ext (by omega))))
          dsimp only [eU] at hk_ne
          exact my_if_neg hk_ne
        · intro hnot; exact absurd (Finset.mem_univ r0) hnot
      · right; left
        push Not at hex
        dsimp only [hPolyCoeff]
        rw [my_if_neg hk0, my_if_neg hki, zero_add]
        exact Finset.sum_eq_zero fun r _ => by
          dsimp only [eU] at hex
          exact my_if_neg (hex r)
  refine ⟨fun k hk1 => ?_, fun k _ hknz => ?_⟩
  · rcases hval k hk1 with h | h | ⟨r, h⟩
    · rw [h]; norm_num; exact one_le_pow₀ (by norm_num)
    · rw [h, abs_zero]; positivity
    · rw [h]; exact (hfR_bnd r).1
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [hPolyCoeff, ↓reduceIte] at hknz ⊢
      let M := basisMatrix A U hU.1
      let M_int' := intBasisMatrix A_int U hU.1
      let rhs_int' : Fin d → ℤ := fun r => b_int (eU r).1
      have hMdet_ne : M.det ≠ 0 := (basisMatrix_det_ne_zero_iff A U hU.1).mpr hU
      have hM_eq' : M = intMatrixToRat M_int' := by ext r c; rfl
      have hcram : M.det • basicSol A b U hU = M.cramer (fun r => b (eU r).1) := by
        have hmul : M *ᵥ (M.det • basicSol A b U hU) = M *ᵥ M.cramer (fun r => b (eU r).1) := by
          unfold basicSol
          rw [mulVec_smul, mulVec_mulVec,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec,
            Matrix.mulVec_cramer]
        have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
        rwa [mulVec_mulVec, mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec, one_mulVec] at hinv
      let nm' : Fin d → ℤ := fun j => (M_int'.updateCol j rhs_int').det
      have hsol' : ∀ j : Fin d, basicSol A b U hU j = (nm' j : ℚ) / (denom : ℚ) := fun j => by
        have hcram_j := congrFun hcram j
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram_j
        have hupd : M.updateCol j (fun r => b (eU r).1) =
            intMatrixToRat (M_int'.updateCol j rhs_int') := by
          ext r c; by_cases hcj : c = j
          · subst hcj; simp [Matrix.updateCol_self, intMatrixToRat, rhs_int', b, intVecToRat]
          · simp [Matrix.updateCol_ne hcj, intMatrixToRat, M_int']; rfl
        have hnum_eq : (M.updateCol j (fun r => b (eU r).1)).det = (nm' j : ℚ) := by
          rw [hupd, det_intMatrixToRat]
        have hdet_eq' : M.det = (denom : ℚ) := by rw [hM_eq', det_intMatrixToRat]
        have hdq0' : (denom : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdn0
        rw [hnum_eq, hdet_eq'] at hcram_j
        field_simp [hdq0']; linarith [hcram_j]
      let N' : ℤ := (∑ j : Fin d, A_int i j * nm' j) - b_int i * denom
      have hDiff' : A i ⬝ᵥ basicSol A b U hU - b i = (N' : ℚ) / (denom : ℚ) := by
        have hdq0' : (denom : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdn0
        have hdot : A i ⬝ᵥ basicSol A b U hU =
            (∑ j : Fin d, (A_int i j : ℚ) * (nm' j : ℚ)) / (denom : ℚ) := by
          dsimp only [dotProduct]; rw [sum_div_rat]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsol' j]; change (A_int i j : ℚ) * _ = _; ring
        have hbi : b i = ((b_int i : ℚ) * (denom : ℚ)) / (denom : ℚ) := by
          change (b_int i : ℚ) = _; field_simp [hdq0']
        rw [hdot, hbi]; push_cast [N']; ring
      have hN'0 : N' ≠ 0 := fun h0 => by
        rw [hDiff', h0, Int.cast_zero, zero_div] at hknz; exact hknz rfl
      have hN'_ge1 : (1 : ℚ) ≤ |(N' : ℚ)| := by
        rw [abs_intCast_rat N']
        exact_mod_cast (Int.natAbs_pos.mpr hN'0 : 1 ≤ N'.natAbs)
      have hd_le_q : |(denom : ℚ)| ≤ (2 : ℚ) ^ φ := by
        rw [abs_intCast_rat denom]
        exact_mod_cast hd_bnd
      have hgood : (1 : ℚ) / (2 : ℚ) ^ φ ≤ |A i ⬝ᵥ basicSol A b U hU - b i| := by
        rw [hDiff', abs_div]
        exact div_le_div₀ (abs_nonneg _) hN'_ge1 hd_q hd_le_q
      simpa [one_div, zpow_neg, zpow_natCast] using hgood
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rcases hval k hk1 with h | h | ⟨r, h⟩
      · rw [h, abs_neg, abs_one]
        have hpow_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ φ := one_le_pow₀ (by norm_num)
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ hpow_ge1
      · exact absurd h hknz
      · obtain ⟨Z, hZ_eq⟩ := (hfR_bnd r).2
        rw [h, hZ_eq] at hknz ⊢
        have hZ0 : Z ≠ 0 := fun h0 => hknz (by rw [h0, Int.cast_zero, zero_div])
        have hZ1 : (1 : ℚ) ≤ |(Z : ℚ)| := by
          rw [abs_intCast_rat Z]
          exact_mod_cast (Int.natAbs_pos.mpr hZ0 : 1 ≤ Z.natAbs)
        have hd_le_q : |(denom : ℚ)| ≤ (2 : ℚ) ^ φ := by
          rw [abs_intCast_rat denom]
          exact_mod_cast hd_bnd
        rw [abs_div, zpow_neg, zpow_natCast, inv_eq_one_div]
        exact div_le_div₀ (abs_nonneg _) hZ1 hd_q hd_le_q

-- Unified threshold `epsBound` for Claim 5.5 and Lemma 5.4:
-- `0 < ϵ ≤ (3 * max (d : ℚ) 1 * max (l1Norm c) 1 * 2 ^ (5 * φ))⁻¹`.
private theorem epsBound_lt_cauchy {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ)
    (b_int : Fin m → ℤ) (c : Fin d → ℚ) {ϵ : ℚ} (hϵ_pos : 0 < ϵ)
    (hϵ_le : ϵ ≤ (3 * max (d : ℚ) 1 * max (l1Norm c) 1 *
      (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹) :
    let φ := sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)
    |ϵ| < 1 / (1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ))) := by
  let φ := sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)
  have hd_ge1 : (1 : ℚ) ≤ max (d : ℚ) 1 := le_max_right _ _
  have hc_ge1 : (1 : ℚ) ≤ max (l1Norm c) 1 := le_max_right _ _
  have hp5_pos : (0 : ℚ) < (2 : ℚ) ^ (5 * φ) := by positivity
  have hp3_le_p5 : (2 : ℚ) ^ (3 * φ) ≤ (2 : ℚ) ^ (5 * φ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp3_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ (3 * φ) := one_le_pow₀ (by norm_num)
  have hden_lt : 1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) <
      3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ) := by
    have hpow_eq : (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) = (2 : ℚ) ^ (3 * φ) := by
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, ← pow_add, show 2 * φ + φ = 3 * φ by omega]
    rw [hpow_eq]
    have hmul : (2 : ℚ) ^ (3 * φ) ≤ max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ) := by
      have h1 : (1 : ℚ) ≤ max (d : ℚ) 1 * max (l1Norm c) 1 := by nlinarith
      nlinarith
    linarith
  have hp_neg_pos : (0 : ℚ) < (2 : ℚ) ^ (-(φ : ℤ)) := by
    rw [zpow_neg, zpow_natCast]; positivity
  have hden1_pos : (0 : ℚ) < 1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) := by
    have : 0 ≤ (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) := div_nonneg (by positivity) hp_neg_pos.le
    linarith
  have hinv_lt : (3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ))⁻¹ <
      1 / (1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ))) := by
    rw [one_div]; exact inv_strictAnti₀ hden1_pos hden_lt
  rw [abs_of_pos hϵ_pos]
  exact lt_of_le_of_lt hϵ_le hinv_lt

/-- **Claim 5.5 (Property `(P)`):** For `0 < ϵ ≤ (3 * max d 1 * max ‖c‖₁ 1 * 2^(5⟨A,b⟩))⁻¹`,
every basic solution `x^U` and row `i` with `A_i x^U < b_i` (resp. `>`) preserves that strict
inequality at `x^{U,ϵ}` in `Ax ≤ b + b^ϵ`. -/
theorem claim5_5_property_P {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (c : Fin d → ℚ) {ϵ : ℚ} (hϵ_pos : 0 < ϵ)
    (hϵ_le : ϵ ≤ (3 * max (d : ℚ) 1 * max (l1Norm c) 1 *
      (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) (i : Fin m) :
    let A := intMatrixToRat A_int
    let b := intVecToRat b_int
    (A i ⬝ᵥ basicSol A b U hU < b i →
      A i ⬝ᵥ basicSol A (bEps b ϵ) U hU < bEps b ϵ i) ∧
    (b i < A i ⬝ᵥ basicSol A b U hU →
      bEps b ϵ i < A i ⬝ᵥ basicSol A (bEps b ϵ) U hU) := by
  dsimp only
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let φ := sysBitSize A b
  by_cases hiU : i ∈ U
  · have heq : A i ⬝ᵥ basicSol A b U hU = b i := basicSol_eq_on A b U hU i hiU
    refine ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
  · obtain ⟨hcoeff_ub, hcoeff_lb⟩ := hPolyCoeff_bounds A_int b_int U hU hiU
    have heval := polyEval_hPolyCoeff_eq A_int b_int U hU i ϵ
    have hϵ_cauchy := epsBound_lt_cauchy A_int b_int c hϵ_pos hϵ_le
    have hp_neg_pos : (0 : ℚ) < (2 : ℚ) ^ (-(φ : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; positivity
    refine ⟨fun hlt => ?_, fun hgt => ?_⟩
    · have h0_neg : hPolyCoeff A_int b_int U hU i 0 < 0 := by
        simp only [hPolyCoeff, ↓reduceIte]; linarith
      have h0_ne : hPolyCoeff A_int b_int U hU i 0 ≠ 0 := h0_neg.ne
      have h0_lb : (2 : ℚ) ^ (-(φ : ℤ)) ≤ |hPolyCoeff A_int b_int U hU i 0| :=
        hcoeff_lb 0 (Nat.zero_le m) h0_ne
      have hlt_eps : |ϵ| < 1 / (1 + (2 : ℚ) ^ (2 * φ) / |hPolyCoeff A_int b_int U hU i 0|) := by
        refine lt_of_lt_of_le hϵ_cauchy ?_
        have hden_le : 1 + (2 : ℚ) ^ (2 * φ) / |hPolyCoeff A_int b_int U hU i 0| ≤
            1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) := by
          gcongr
        have hpos_den : 0 < 1 + (2 : ℚ) ^ (2 * φ) / |hPolyCoeff A_int b_int U hU i 0| :=
          add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) (abs_nonneg _))
        exact one_div_le_one_div_of_le hpos_den hden_le
      have hneg := (polyEval_sign_of_cauchy_bound (hPolyCoeff A_int b_int U hU i) m
        ((2 : ℚ) ^ (2 * φ)) ϵ h0_ne (by positivity)
        (fun k hk => hcoeff_ub k (Finset.mem_Icc.mp hk).1) hlt_eps).2 h0_neg
      rw [heval] at hneg; linarith
    · have h0_pos : 0 < hPolyCoeff A_int b_int U hU i 0 := by
        simp only [hPolyCoeff, ↓reduceIte]; linarith
      have h0_ne : hPolyCoeff A_int b_int U hU i 0 ≠ 0 := h0_pos.ne'
      have h0_lb : (2 : ℚ) ^ (-(φ : ℤ)) ≤ |hPolyCoeff A_int b_int U hU i 0| :=
        hcoeff_lb 0 (Nat.zero_le m) h0_ne
      have hlt_eps : |ϵ| < 1 / (1 + (2 : ℚ) ^ (2 * φ) / |hPolyCoeff A_int b_int U hU i 0|) := by
        refine lt_of_lt_of_le hϵ_cauchy ?_
        have hden_le : 1 + (2 : ℚ) ^ (2 * φ) / |hPolyCoeff A_int b_int U hU i 0| ≤
            1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) := by
          gcongr
        have hpos_den : 0 < 1 + (2 : ℚ) ^ (2 * φ) / |hPolyCoeff A_int b_int U hU i 0| :=
          add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) (abs_nonneg _))
        exact one_div_le_one_div_of_le hpos_den hden_le
      have hpos := (polyEval_sign_of_cauchy_bound (hPolyCoeff A_int b_int U hU i) m
        ((2 : ℚ) ^ (2 * φ)) ϵ h0_ne (by positivity)
        (fun k hk => hcoeff_ub k (Finset.mem_Icc.mp hk).1) hlt_eps).1 h0_pos
      rw [heval] at hpos; linarith

-- Perturbed non-degeneracy for every basis `U` and non-basic index `i ∉ U`.
private theorem lemma5_4_part5_eq_ne_core {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ)
    (b_int : Fin m → ℤ) (c : Fin d → ℚ) {ϵ : ℚ} (hϵ_pos : 0 < ϵ)
    (hϵ_le : ϵ ≤ (3 * max (d : ℚ) 1 * max (l1Norm c) 1 *
      (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) {i : Fin m} (hiU : i ∉ U) :
    let A := intMatrixToRat A_int
    let b := intVecToRat b_int
    A i ⬝ᵥ basicSol A (bEps b ϵ) U hU ≠ bEps b ϵ i := by
  classical
  dsimp only
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let φ := sysBitSize A b
  by_cases h0 : hPolyCoeff A_int b_int U hU i 0 = 0
  · obtain ⟨hcoeff_ub, hcoeff_lb⟩ := hPolyCoeff_bounds A_int b_int U hU hiU
    have heval := polyEval_hPolyCoeff_eq A_int b_int U hU i ϵ
    have hi_mem : i.1 + 1 ∈ (Finset.Icc 1 m).filter (fun k => hPolyCoeff A_int b_int U hU i k ≠ 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, i.2⟩, ?_⟩
      let eU := U.orderIsoOfFin hU.1
      have hno_r : ∀ r : Fin d, i.1 + 1 ≠ (eU r).1.1 + 1 := fun r heq =>
        hiU (by rw [show i = (eU r).1 from Fin.ext (by omega)]; exact (eU r).2)
      dsimp only [hPolyCoeff]
      rw [my_if_neg (Nat.succ_ne_zero i.1), my_if_pos rfl]
      have hsz : (∑ r : Fin d, if i.1 + 1 = (U.orderIsoOfFin hU.1 r).1.1 + 1 then
            ∑ j : Fin d, intMatrixToRat A_int i j *
              ((cofDet A_int U hU j r : ℚ) / ((intBasisMatrix A_int U hU.1).det : ℚ))
            else 0) = 0 := Finset.sum_eq_zero fun r _ => by
        dsimp only [eU] at hno_r
        exact my_if_neg (hno_r r)
      rw [hsz, add_zero]; norm_num
    let S_nz := (Finset.Icc 1 m).filter (fun k => hPolyCoeff A_int b_int U hU i k ≠ 0)
    let r0 := S_nz.min' ⟨i.1 + 1, hi_mem⟩
    have hr0_mem := S_nz.min'_mem ⟨i.1 + 1, hi_mem⟩
    have hr0_icc := (Finset.mem_filter.mp hr0_mem).1
    have hr0_ge1 : 1 ≤ r0 := (Finset.mem_Icc.mp hr0_icc).1
    have hr0_le : r0 ≤ m := (Finset.mem_Icc.mp hr0_icc).2
    have hr0_ne : hPolyCoeff A_int b_int U hU i r0 ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
    have hlt_r0_zero : ∀ k < r0, hPolyCoeff A_int b_int U hU i k = 0 := fun k hkr => by
      by_cases hk0 : k = 0
      · exact hk0 ▸ h0
      · by_contra hknz
        have hkm : k ∈ S_nz := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hknz⟩
        exact absurd (S_nz.min'_le k hkm) (not_le.mpr hkr)
    let g : ℕ → ℚ := fun j => hPolyCoeff A_int b_int U hU i (r0 + j)
    have hfactor : polyEval (hPolyCoeff A_int b_int U hU i) m ϵ =
        ϵ ^ r0 * polyEval g (m - r0) ϵ := by
      dsimp only [polyEval, g]
      rw [Finset.mul_sum]
      have hsplit : ∑ k ∈ Finset.range (m + 1), hPolyCoeff A_int b_int U hU i k * ϵ ^ k =
          ∑ k ∈ Finset.Ico r0 (m + 1), hPolyCoeff A_int b_int U hU i k * ϵ ^ k := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : r0 ≤ m + 1),
          Finset.sum_eq_zero (fun k hk => by rw [hlt_r0_zero k (Finset.mem_range.mp hk), zero_mul]),
          zero_add]
      rw [hsplit]
      refine Finset.sum_bij (fun k _ => k - r0)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h => by have h1 := Finset.mem_Ico.mp hk₁; have h2 := Finset.mem_Ico.mp hk₂; omega)
        (fun j hj => ⟨r0 + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩)
        (fun k hk => by
          have hk_ge : r0 ≤ k := (Finset.mem_Ico.mp hk).1
          rw [Nat.add_sub_cancel' hk_ge, show ϵ ^ k = ϵ ^ r0 * ϵ ^ (k - r0) by
            rw [← pow_add, Nat.add_sub_cancel' hk_ge]]
          ring)
    have hg0_ne : g 0 ≠ 0 := by simpa [g] using hr0_ne
    have hg0_lb : (2 : ℚ) ^ (-(φ : ℤ)) ≤ |g 0| := hcoeff_lb r0 hr0_le (by simpa [g] using hg0_ne)
    have hg_ub : ∀ j ∈ Finset.Icc 1 (m - r0), |g j| ≤ (2 : ℚ) ^ (2 * φ) := fun j hj =>
      hcoeff_ub (r0 + j) (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hϵ_cauchy := epsBound_lt_cauchy A_int b_int c hϵ_pos hϵ_le
    have hp_neg_pos : (0 : ℚ) < (2 : ℚ) ^ (-(φ : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; positivity
    have hlt_eps : |ϵ| < 1 / (1 + (2 : ℚ) ^ (2 * φ) / |g 0|) := by
      refine lt_of_lt_of_le hϵ_cauchy ?_
      have hden_le : 1 + (2 : ℚ) ^ (2 * φ) / |g 0| ≤
          1 + (2 : ℚ) ^ (2 * φ) / (2 : ℚ) ^ (-(φ : ℤ)) := by
        gcongr
      have hpos_den : 0 < 1 + (2 : ℚ) ^ (2 * φ) / |g 0| :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) (abs_nonneg _))
      exact one_div_le_one_div_of_le hpos_den hden_le
    have hdiff_lt := polyEval_diff_lt_of_bound g (m - r0) ((2 : ℚ) ^ (2 * φ)) |g 0| ϵ
      (abs_pos.mpr hg0_ne) (by positivity) hg_ub hlt_eps
    have hg_ne : polyEval g (m - r0) ϵ ≠ 0 := fun hg0 => by
      rw [hg0, zero_sub, abs_neg] at hdiff_lt
      exact lt_irrefl |g 0| hdiff_lt
    have hprod_ne : polyEval (hPolyCoeff A_int b_int U hU i) m ϵ ≠ 0 := by
      rw [hfactor]; exact mul_ne_zero (pow_ne_zero r0 hϵ_pos.ne') hg_ne
    rw [heval] at hprod_ne
    exact sub_ne_zero.mp hprod_ne
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have h1 : A i ⬝ᵥ basicSol A b U hU < b i := by simp only [hPolyCoeff, ↓reduceIte] at hlt; linarith
      exact ne_of_lt ((claim5_5_property_P A_int b_int c hϵ_pos hϵ_le U hU i).1 h1)
    · have h1 : b i < A i ⬝ᵥ basicSol A b U hU := by simp only [hPolyCoeff, ↓reduceIte] at hgt; linarith
      exact ne_of_gt ((claim5_5_property_P A_int b_int c hϵ_pos hϵ_le U hU i).2 h1)

/-- **Claim 5.7 (Objective Proximity):** For `0 < ϵ ≤ (3 * max d 1 * max ‖c‖₁ 1 * 2^(5⟨A,b⟩))⁻¹`
and every basis `U` of `A`, `|c ⬝ᵥ x^U - c ⬝ᵥ x^{U,ϵ}| < 1 / (2 * 2 ^ (2 * ⟨A,b⟩))`. -/
theorem claim5_7_obj_gap {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (c : Fin d → ℚ) {ϵ : ℚ} (hϵ_pos : 0 < ϵ)
    (hϵ_le : ϵ ≤ (3 * max (d : ℚ) 1 * max (l1Norm c) 1 *
      (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹)
    (U : Finset (Fin m)) (hU : IsBasis (intMatrixToRat A_int) U) :
    let A := intMatrixToRat A_int
    let b := intVecToRat b_int
    let φ := sysBitSize A b
    |c ⬝ᵥ basicSol A b U hU - c ⬝ᵥ basicSol A (bEps b ϵ) U hU| < 1 / (2 * (2 : ℚ) ^ (2 * φ)) := by
  dsimp only
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let φ := sysBitSize A b
  let eU := U.orderIsoOfFin hU.1
  let denom := (intBasisMatrix A_int U hU.1).det
  obtain ⟨hdn0, _⟩ := intBasis_det_bounds A_int b_int U hU
  have hd1 : (1 : ℚ) ≤ |(denom : ℚ)| := by
    rw [abs_intCast_rat denom]
    exact_mod_cast (Int.natAbs_pos.mpr hdn0 : 1 ≤ denom.natAbs)
  have hϵ_le1 : ϵ ≤ 1 := by
    have hden_ge1 : (1 : ℚ) ≤ 3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ) := by
      have h1 : (1 : ℚ) ≤ max (d : ℚ) 1 := le_max_right _ _
      have h2 : (1 : ℚ) ≤ max (l1Norm c) 1 := le_max_right _ _
      have h3 : (1 : ℚ) ≤ (2 : ℚ) ^ (5 * φ) := one_le_pow₀ (by norm_num)
      have h12 : (1 : ℚ) ≤ max (d : ℚ) 1 * max (l1Norm c) 1 := by nlinarith
      have h123 : (1 : ℚ) ≤ max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ) := by nlinarith
      linarith
    exact le_trans hϵ_le (inv_le_one_of_one_le₀ hden_ge1)
  have hcoord : ∀ j : Fin d, |basicSol A b U hU j - basicSol A (bEps b ϵ) U hU j| ≤
      (d : ℚ) * (2 : ℚ) ^ φ * ϵ := fun j => by
    rw [basicSol_bEps_apply A_int b U hU ϵ j, sub_add_cancel_left, abs_neg]
    calc |∑ r : Fin d, ((cofDet A_int U hU j r : ℚ) / (denom : ℚ)) * ϵ ^ ((eU r).1.1 + 1)|
        ≤ ∑ r : Fin d, |((cofDet A_int U hU j r : ℚ) / (denom : ℚ)) * ϵ ^ ((eU r).1.1 + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin d, (2 : ℚ) ^ φ * ϵ := Finset.sum_le_sum fun r _ => by
          rw [abs_mul, abs_div, abs_pow, abs_of_pos hϵ_pos]
          have hcof : |(cofDet A_int U hU j r : ℚ)| ≤ (2 : ℚ) ^ φ := by
            rw [abs_intCast_rat]
            exact_mod_cast cofDet_natAbs_le_pow A_int b_int U hU j r
          have hrat_le : |(cofDet A_int U hU j r : ℚ)| / |(denom : ℚ)| ≤ (2 : ℚ) ^ φ :=
            le_trans (div_le_self (abs_nonneg _) hd1) hcof
          have hpow_le : ϵ ^ ((eU r).1.1 + 1) ≤ ϵ := by
            simpa using pow_le_pow_of_le_one hϵ_pos.le hϵ_le1 (Nat.succ_pos (eU r).1.1)
          exact mul_le_mul hrat_le hpow_le (pow_nonneg hϵ_pos.le _) (by positivity)
      _ = (d : ℚ) * (2 : ℚ) ^ φ * ϵ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hobj_le : |c ⬝ᵥ basicSol A b U hU - c ⬝ᵥ basicSol A (bEps b ϵ) U hU| ≤
      l1Norm c * ((d : ℚ) * (2 : ℚ) ^ φ * ϵ) := by
    have hdiff_eq : c ⬝ᵥ basicSol A b U hU - c ⬝ᵥ basicSol A (bEps b ϵ) U hU =
        ∑ j : Fin d, c j * (basicSol A b U hU j - basicSol A (bEps b ϵ) U hU j) := by
      dsimp only [dotProduct]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_eq]
    calc |∑ j : Fin d, c j * (basicSol A b U hU j - basicSol A (bEps b ϵ) U hU j)|
        ≤ ∑ j : Fin d, |c j * (basicSol A b U hU j - basicSol A (bEps b ϵ) U hU j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |c j| * |basicSol A b U hU j - basicSol A (bEps b ϵ) U hU j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin d, |c j| * ((d : ℚ) * (2 : ℚ) ^ φ * ϵ) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
      _ = l1Norm c * ((d : ℚ) * (2 : ℚ) ^ φ * ϵ) := by
          rw [← Finset.sum_mul]; rfl
  have hprod_den_pos : (0 : ℚ) < 3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ) := by
    have : (1 : ℚ) ≤ max (d : ℚ) 1 := le_max_right _ _
    have : (1 : ℚ) ≤ max (l1Norm c) 1 := le_max_right _ _
    positivity
  have hbound : l1Norm c * ((d : ℚ) * (2 : ℚ) ^ φ * ϵ) ≤
      (2 : ℚ) ^ φ / (3 * (2 : ℚ) ^ (5 * φ)) := by
    have hle_m : (d : ℚ) * l1Norm c ≤ max (d : ℚ) 1 * max (l1Norm c) 1 :=
      mul_le_mul (le_max_left _ _) (le_max_left _ _) (l1Norm_nonneg c)
        (le_trans zero_le_one (le_max_right _ _))
    have hp_nn : (0 : ℚ) ≤ (2 : ℚ) ^ φ := pow_nonneg (by norm_num) _
    have hmul1 : l1Norm c * ((d : ℚ) * (2 : ℚ) ^ φ * ϵ) ≤
        max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ φ *
          (3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ))⁻¹ := by
      calc l1Norm c * ((d : ℚ) * (2 : ℚ) ^ φ * ϵ)
          = ((d : ℚ) * l1Norm c * (2 : ℚ) ^ φ) * ϵ := by ring
        _ ≤ (max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ φ) *
              (3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ))⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hle_m hp_nn) hϵ_le hϵ_pos.le
              (by have : (1 : ℚ) ≤ max (d : ℚ) 1 := le_max_right _ _
                  have : (1 : ℚ) ≤ max (l1Norm c) 1 := le_max_right _ _
                  positivity)
        _ = _ := by ring
    have hd0 : max (d : ℚ) 1 ≠ 0 := by linarith [le_max_right (d : ℚ) 1]
    have hc0 : max (l1Norm c) 1 ≠ 0 := by linarith [le_max_right (l1Norm c) 1]
    have heq : max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ φ *
        (3 * max (d : ℚ) 1 * max (l1Norm c) 1 * (2 : ℚ) ^ (5 * φ))⁻¹ =
        (2 : ℚ) ^ φ / (3 * (2 : ℚ) ^ (5 * φ)) := by
      field_simp [hd0, hc0]
    exact hmul1.trans_eq heq
  have hlt_target : (2 : ℚ) ^ φ / (3 * (2 : ℚ) ^ (5 * φ)) < 1 / (2 * (2 : ℚ) ^ (2 * φ)) := by
    have hpow_eq : (2 : ℚ) ^ (5 * φ) = (2 : ℚ) ^ φ * (2 : ℚ) ^ (4 * φ) := by
      rw [← pow_add, show φ + 4 * φ = 5 * φ by omega]
    have h24 : (2 : ℚ) ^ (2 * φ) ≤ (2 : ℚ) ^ (4 * φ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp_pos : (0 : ℚ) < (2 : ℚ) ^ φ := by positivity
    rw [hpow_eq]
    have hred : (2 : ℚ) ^ φ / (3 * ((2 : ℚ) ^ φ * (2 : ℚ) ^ (4 * φ))) =
        1 / (3 * (2 : ℚ) ^ (4 * φ)) := by
      field_simp [hp_pos.ne']
    rw [hred]
    have h3_lt : 2 * (2 : ℚ) ^ (2 * φ) < 3 * (2 : ℚ) ^ (4 * φ) := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ (2 * φ) := one_le_pow₀ (by norm_num)
      linarith
    exact one_div_lt_one_div_of_lt (by positivity) h3_lt
  exact lt_of_le_of_lt hobj_le (lt_of_le_of_lt hbound hlt_target)

-- Lower bound `1 / 2^(2*φ) ≤ c ⬝ᵥ x^W - c ⬝ᵥ x^U` when integral `c` separates basic solutions.
private theorem basicSol_obj_gap_lower {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ)
    (b_int : Fin m → ℤ) (c_int : Fin d → ℤ)
    (W U : Finset (Fin m)) (hW : IsBasis (intMatrixToRat A_int) W)
    (hU : IsBasis (intMatrixToRat A_int) U)
    (hlt : intVecToRat c_int ⬝ᵥ basicSol (intMatrixToRat A_int) (intVecToRat b_int) U hU <
      intVecToRat c_int ⬝ᵥ basicSol (intMatrixToRat A_int) (intVecToRat b_int) W hW) :
    let A := intMatrixToRat A_int
    let b := intVecToRat b_int
    let c := intVecToRat c_int
    let φ := sysBitSize A b
    1 / (2 : ℚ) ^ (2 * φ) ≤ c ⬝ᵥ basicSol A b W hW - c ⬝ᵥ basicSol A b U hU := by
  classical
  dsimp only
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let c := intVecToRat c_int
  let φ := sysBitSize A b
  obtain ⟨hdW0, hdW_bnd⟩ := intBasis_det_bounds A_int b_int W hW
  obtain ⟨hdU0, hdU_bnd⟩ := intBasis_det_bounds A_int b_int U hU
  let dW := (intBasisMatrix A_int W hW.1).det
  let dU := (intBasisMatrix A_int U hU.1).det
  have hsolW : ∀ j : Fin d, ∃ z : ℤ, basicSol A b W hW j = (z : ℚ) / (dW : ℚ) := fun j => by
    let M := basisMatrix A W hW.1
    let eW := W.orderIsoOfFin hW.1
    let M_int := intBasisMatrix A_int W hW.1
    let rhs_int : Fin d → ℤ := fun r => b_int (eW r).1
    have hMdet_ne : M.det ≠ 0 := (basisMatrix_det_ne_zero_iff A W hW.1).mpr hW
    have hMeq : M = intMatrixToRat M_int := by ext r c; rfl
    have hdet_eq : M.det = (dW : ℚ) := by rw [hMeq, det_intMatrixToRat]
    have hcram : M.det • basicSol A b W hW = M.cramer (fun r => b (eW r).1) := by
      have hmul : M *ᵥ (M.det • basicSol A b W hW) = M *ᵥ M.cramer (fun r => b (eW r).1) := by
        unfold basicSol
        rw [mulVec_smul, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec,
          Matrix.mulVec_cramer]
      have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
      rwa [mulVec_mulVec, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec, one_mulVec] at hinv
    have hcram_j := congrFun hcram j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram_j
    refine ⟨(M_int.updateCol j rhs_int).det, ?_⟩
    have hupd : M.updateCol j (fun r => b (eW r).1) =
        intMatrixToRat (M_int.updateCol j rhs_int) := by
      ext r c'; by_cases hcj : c' = j
      · subst hcj; simp [Matrix.updateCol_self, intMatrixToRat, rhs_int, b, intVecToRat]
      · simp [Matrix.updateCol_ne hcj, intMatrixToRat, M_int]; rfl
    have hnum_eq' : (M.updateCol j (fun r => b (eW r).1)).det =
        ((M_int.updateCol j rhs_int).det : ℚ) := by
      rw [hupd, det_intMatrixToRat]
    rw [hnum_eq', hdet_eq] at hcram_j
    have hdWq0 : (dW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdW0
    field_simp [hdWq0]; linarith [hcram_j]
  have hsolU : ∀ j : Fin d, ∃ z : ℤ, basicSol A b U hU j = (z : ℚ) / (dU : ℚ) := fun j => by
    let M := basisMatrix A U hU.1
    let eU := U.orderIsoOfFin hU.1
    let M_int := intBasisMatrix A_int U hU.1
    let rhs_int : Fin d → ℤ := fun r => b_int (eU r).1
    have hMdet_ne : M.det ≠ 0 := (basisMatrix_det_ne_zero_iff A U hU.1).mpr hU
    have hMeq : M = intMatrixToRat M_int := by ext r c; rfl
    have hdet_eq : M.det = (dU : ℚ) := by rw [hMeq, det_intMatrixToRat]
    have hcram : M.det • basicSol A b U hU = M.cramer (fun r => b (eU r).1) := by
      have hmul : M *ᵥ (M.det • basicSol A b U hU) = M *ᵥ M.cramer (fun r => b (eU r).1) := by
        unfold basicSol
        rw [mulVec_smul, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec,
          Matrix.mulVec_cramer]
      have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
      rwa [mulVec_mulVec, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet_ne), one_mulVec, one_mulVec] at hinv
    have hcram_j := congrFun hcram j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram_j
    refine ⟨(M_int.updateCol j rhs_int).det, ?_⟩
    have hupd : M.updateCol j (fun r => b (eU r).1) =
        intMatrixToRat (M_int.updateCol j rhs_int) := by
      ext r c'; by_cases hcj : c' = j
      · subst hcj; simp [Matrix.updateCol_self, intMatrixToRat, rhs_int, b, intVecToRat]
      · simp [Matrix.updateCol_ne hcj, intMatrixToRat, M_int]; rfl
    have hnum_eq' : (M.updateCol j (fun r => b (eU r).1)).det =
        ((M_int.updateCol j rhs_int).det : ℚ) := by
      rw [hupd, det_intMatrixToRat]
    rw [hnum_eq', hdet_eq] at hcram_j
    have hdUq0 : (dU : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdU0
    field_simp [hdUq0]; linarith [hcram_j]
  choose zW hzW using hsolW
  choose zU hzU using hsolU
  let K_int : ℤ := (∑ j : Fin d, c_int j * zW j) * dU - (∑ j : Fin d, c_int j * zU j) * dW
  have hdiff_eq : c ⬝ᵥ basicSol A b W hW - c ⬝ᵥ basicSol A b U hU =
      (K_int : ℚ) / (((dW * dU : ℤ) : ℚ)) := by
    have hdWq0 : (dW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdW0
    have hdUq0 : (dU : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdU0
    have hWdot : c ⬝ᵥ basicSol A b W hW =
        (∑ j : Fin d, (c_int j : ℚ) * (zW j : ℚ)) / (dW : ℚ) := by
      dsimp only [dotProduct]; rw [sum_div_rat]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hzW j]; change (c_int j : ℚ) * _ = _; ring
    have hUdot : c ⬝ᵥ basicSol A b U hU =
        (∑ j : Fin d, (c_int j : ℚ) * (zU j : ℚ)) / (dU : ℚ) := by
      dsimp only [dotProduct]; rw [sum_div_rat]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hzU j]; change (c_int j : ℚ) * _ = _; ring
    rw [hWdot, hUdot]; push_cast [K_int]; field_simp [hdWq0, hdUq0]
  have hpos : 0 < c ⬝ᵥ basicSol A b W hW - c ⬝ᵥ basicSol A b U hU := sub_pos.mpr hlt
  have hK0 : K_int ≠ 0 := fun h0 => by
    rw [hdiff_eq, h0, Int.cast_zero, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hK1 : (1 : ℚ) ≤ |(K_int : ℚ)| := by
    rw [abs_intCast_rat K_int]
    exact_mod_cast (Int.natAbs_pos.mpr hK0 : 1 ≤ K_int.natAbs)
  have hden_pos : (0 : ℚ) < |((dW * dU : ℤ) : ℚ)| := by
    rw [abs_intCast_rat, Int.natAbs_mul]
    exact_mod_cast (Nat.mul_pos (Int.natAbs_pos.mpr hdW0) (Int.natAbs_pos.mpr hdU0))
  have hden_le : |((dW * dU : ℤ) : ℚ)| ≤ (2 : ℚ) ^ (2 * φ) := by
    have h1 : (dW * dU).natAbs ≤ 2 ^ (2 * φ) := by
      rw [Int.natAbs_mul, show 2 * φ = φ + φ by omega, pow_add]
      exact Nat.mul_le_mul hdW_bnd hdU_bnd
    rw [abs_intCast_rat]
    exact_mod_cast h1
  calc 1 / (2 : ℚ) ^ (2 * φ) ≤ |(K_int : ℚ)| / |((dW * dU : ℤ) : ℚ)| :=
        div_le_div₀ (abs_nonneg _) hK1 hden_pos hden_le
    _ = |c ⬝ᵥ basicSol A b W hW - c ⬝ᵥ basicSol A b U hU| := by
        rw [hdiff_eq, abs_div]
    _ = c ⬝ᵥ basicSol A b W hW - c ⬝ᵥ basicSol A b U hU := abs_of_pos hpos

/-- **Lemma 5.4 (Unified Perturbation Theorem, all 5 parts):** For integral `A_int`, `b_int`,
`c_int` such that `P = polyhedron A b` is pointed (`∃ U0, IsBasis A U0`) and every
`0 < ϵ ≤ (3 * max d 1 * max ‖c‖₁ 1 * 2 ^ (5 * ⟨A, b⟩))⁻¹`:
1. `P.Nonempty ↔ (P^ϵ).Nonempty`, and when nonempty `P^ϵ` is full-dimensional (contains an
   explicit `sqBall r o`);
2. Every feasible basis `U` of `P^ϵ` yields an extreme point `basicSol A b U hU` of `P`;
3. Every extreme point `v` of `P` admits a basis `U` with `v = basicSol A b U hU` whose
   perturbed basic solution `basicSol A (b + b^ϵ) U hU` is an extreme point of `P^ϵ`;
4. Every optimal feasible basis `W` for `min {c ⬝ᵥ x | x ∈ P^ϵ}` is also an optimal feasible
   basis for `min {c ⬝ᵥ x | x ∈ P}`;
5. For every basis `U` and `i ∉ U`, `A_i ⬝ᵥ x^{U,ϵ} ≠ (b + b^ϵ)_i`, so if `P.Nonempty` and
   `∀ i, A i ≠ 0`, `Ax ≤ b + b^ϵ` is non-degenerate (`IsNonDegenerateSystem`). -/
theorem lemma5_4_core {m d : ℕ} (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (c_int : Fin d → ℤ) (hpointed : ∃ U0 : Finset (Fin m), IsBasis (intMatrixToRat A_int) U0)
    {ϵ : ℚ} (hϵ_pos : 0 < ϵ)
    (hϵ_le : ϵ ≤ (3 * max (d : ℚ) 1 * max (l1Norm (intVecToRat c_int)) 1 *
      (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹) :
    let A := intMatrixToRat A_int
    let b := intVecToRat b_int
    let c := intVecToRat c_int
    let P := polyhedron A b
    let Peps := polyhedron A (bEps b ϵ)
    ((P.Nonempty ↔ Peps.Nonempty) ∧
      (P.Nonempty → ∃ o ∈ Peps, ∃ r > 0, sqBall r o ⊆ Peps)) ∧
    (∀ (U : Finset (Fin m)) (hU : IsBasis A U),
      basicSol A (bEps b ϵ) U hU ∈ Peps → basicSol A b U hU ∈ P.extremePoints ℚ) ∧
    (∀ v ∈ P.extremePoints ℚ,
      ∃ (U : Finset (Fin m)) (hU : IsBasis A U),
        v = basicSol A b U hU ∧ basicSol A (bEps b ϵ) U hU ∈ Peps.extremePoints ℚ) ∧
    (∀ (W : Finset (Fin m)) (hW : IsBasis A W),
      basicSol A (bEps b ϵ) W hW ∈ Peps →
      (∀ y ∈ Peps, c ⬝ᵥ basicSol A (bEps b ϵ) W hW ≤ c ⬝ᵥ y) →
      basicSol A b W hW ∈ P ∧ ∀ x ∈ P, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
    ((∀ (U : Finset (Fin m)) (hU : IsBasis A U) (i : Fin m), i ∉ U →
        A i ⬝ᵥ basicSol A (bEps b ϵ) U hU ≠ bEps b ϵ i) ∧
      (P.Nonempty → (∀ i : Fin m, A i ≠ 0) → IsNonDegenerateSystem A (bEps b ϵ))) := by
  dsimp only
  let A := intMatrixToRat A_int
  let b := intVecToRat b_int
  let c := intVecToRat c_int
  let P := polyhedron A b
  let Peps := polyhedron A (bEps b ϵ)
  have hP_sub : P ⊆ Peps := fun x hx i => by
    have hpow : 0 < ϵ ^ (i.1 + 1) := pow_pos hϵ_pos _
    dsimp only [Peps, bEps, polyhedron] at hx ⊢
    change A i ⬝ᵥ x ≤ b i + ϵ ^ (i.1 + 1)
    linarith [show A i ⬝ᵥ x ≤ b i from hx i]
  have hpart2 : ∀ (U : Finset (Fin m)) (hU : IsBasis A U),
      basicSol A (bEps b ϵ) U hU ∈ Peps → basicSol A b U hU ∈ P.extremePoints ℚ := by
    intro U hU hfeas_eps
    have hfeas_P : basicSol A b U hU ∈ P := fun i => by
      by_contra hlt
      have hgt : b i < A i ⬝ᵥ basicSol A b U hU := not_le.mp hlt
      have hgt_eps := (claim5_5_property_P A_int b_int c hϵ_pos hϵ_le U hU i).2 hgt
      have hle_eps : A i ⬝ᵥ basicSol A (bEps b ϵ) U hU ≤ bEps b ϵ i := hfeas_eps i
      dsimp only [A, b, bEps] at hle_eps hgt_eps
      linarith
    exact basicSol_mem_extremePoints hU hfeas_P
  have hpart1_iff : P.Nonempty ↔ Peps.Nonempty := by
    refine ⟨fun ⟨x, hx⟩ => ⟨x, hP_sub hx⟩, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨U0, hU0⟩ := hpointed
    obtain ⟨U, _, hU, hfeas_eps, _⟩ := pointed_exists_feasible_basis_le_obj_on A Finset.univ
      (bEps b ϵ) ⟨U0, Finset.subset_univ _, hU0⟩ (fun i _ => hx i) 0 0
      fun _ _ => by simp
    have hxU := hpart2 U hU fun i => hfeas_eps i (Finset.mem_univ i)
    exact ⟨basicSol A b U hU, hxU.1⟩
  have hpart1_full : P.Nonempty → ∃ o ∈ Peps, ∃ r > 0, sqBall r o ⊆ Peps := by
    intro ⟨o, ho⟩
    have ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < bEps b ϵ i := fun i => by
      have hpow : 0 < ϵ ^ (i.1 + 1) := pow_pos hϵ_pos _
      dsimp only [bEps]
      linarith [show A i ⬝ᵥ o ≤ b i from ho i]
    obtain ⟨r, hr_pos, hball⟩ := sqBall_subset_polyhedron_of_strict A (bEps b ϵ) o ho_strict
    exact ⟨o, hP_sub ho, r, hr_pos, hball⟩
  have hpart3 : ∀ v ∈ P.extremePoints ℚ,
      ∃ (U : Finset (Fin m)) (hU : IsBasis A U),
        v = basicSol A b U hU ∧ basicSol A (bEps b ϵ) U hU ∈ Peps.extremePoints ℚ := by
    intro v hv
    let E := activeSet A b v
    obtain ⟨U0, hU0E, hU0⟩ := exists_basis_subset_activeSet_of_extremePoint hv
    have hv_E : ∀ i ∈ E, A i ⬝ᵥ v ≤ bEps b ϵ i := fun i hi => by
      have heq : A i ⬝ᵥ v = b i := (Finset.mem_filter.mp hi).2
      have hpow : 0 < ϵ ^ (i.1 + 1) := pow_pos hϵ_pos _
      dsimp only [bEps]; linarith
    obtain ⟨U, hUE, hU, hfeas_E, _⟩ := pointed_exists_feasible_basis_le_obj_on A E
      (bEps b ϵ) ⟨U0, hU0E, hU0⟩ hv_E 0 0 fun _ _ => by simp
    have hv_eq : v = basicSol A b U hU :=
      eq_basicSol_of_forall_eq A b U hU fun i hi => (Finset.mem_filter.mp (hUE hi)).2
    have hfeas_eps : basicSol A (bEps b ϵ) U hU ∈ Peps := fun i => by
      by_cases hiE : i ∈ E
      · exact hfeas_E i hiE
      · have hstrict : A i ⬝ᵥ basicSol A b U hU < b i := by
          rw [← hv_eq]
          exact lt_of_le_of_ne (hv.1 i) fun heq => hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact ((claim5_5_property_P A_int b_int c hϵ_pos hϵ_le U hU i).1 hstrict).le
    exact ⟨U, hU, hv_eq, basicSol_mem_extremePoints hU hfeas_eps⟩
  have hpart4 : ∀ (W : Finset (Fin m)) (hW : IsBasis A W),
      basicSol A (bEps b ϵ) W hW ∈ Peps →
      (∀ y ∈ Peps, c ⬝ᵥ basicSol A (bEps b ϵ) W hW ≤ c ⬝ᵥ y) →
      basicSol A b W hW ∈ P ∧ ∀ x ∈ P, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x := by
    intro W hW hW_feas_eps hW_opt_eps
    have hW_P : basicSol A b W hW ∈ P := (hpart2 W hW hW_feas_eps).1
    refine ⟨hW_P, fun x hx => ?_⟩
    obtain ⟨U0, hU0⟩ := hpointed
    have hlb : ∀ y, (∀ i ∈ Finset.univ, A i ⬝ᵥ y ≤ b i) →
        c ⬝ᵥ basicSol A (bEps b ϵ) W hW ≤ c ⬝ᵥ y := fun y hy =>
      hW_opt_eps y (hP_sub fun i => hy i (Finset.mem_univ i))
    obtain ⟨U1, _, hU1, hU1_feas, hU1_le⟩ := pointed_exists_feasible_basis_le_obj_on A Finset.univ
      b ⟨U0, Finset.subset_univ _, hU0⟩ (fun i _ => hx i) c (c ⬝ᵥ basicSol A (bEps b ϵ) W hW) hlb
    have hv_ext := basicSol_mem_extremePoints hU1 fun i => hU1_feas i (Finset.mem_univ i)
    obtain ⟨U, hU, hv_eq, hU_ext_eps⟩ := hpart3 (basicSol A b U1 hU1) hv_ext
    have hW_le_U : c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ basicSol A b U hU := by
      by_contra hnot
      have hlt : c ⬝ᵥ basicSol A b U hU < c ⬝ᵥ basicSol A b W hW := not_le.mp hnot
      have hgap_lb := basicSol_obj_gap_lower A_int b_int c_int W U hW hU hlt
      have hgapW := claim5_7_obj_gap A_int b_int c hϵ_pos hϵ_le W hW
      have hgapU := claim5_7_obj_gap A_int b_int c hϵ_pos hϵ_le U hU
      have hopt : c ⬝ᵥ basicSol A (bEps b ϵ) W hW ≤ c ⬝ᵥ basicSol A (bEps b ϵ) U hU :=
        hW_opt_eps _ hU_ext_eps.1
      dsimp only [A, b, c] at hlt hopt
      dsimp only at hgap_lb hgapW hgapU
      have hW_lt := (abs_lt.mp hgapW).2
      have hU_lt := (abs_lt.mp hgapU).1
      dsimp only [c] at hW_lt hU_lt
      have hhalf : (1 : ℚ) / (2 * (2 : ℚ) ^ (2 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int))) +
          1 / (2 * (2 : ℚ) ^ (2 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int))) =
          1 / (2 : ℚ) ^ (2 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)) := by ring
      linarith [hhalf]
    linarith [hU1_le, show c ⬝ᵥ basicSol A b U1 hU1 = c ⬝ᵥ basicSol A b U hU by rw [hv_eq]]
  have hpart5_ne : ∀ (U : Finset (Fin m)) (hU : IsBasis A U) (i : Fin m), i ∉ U →
      A i ⬝ᵥ basicSol A (bEps b ϵ) U hU ≠ bEps b ϵ i :=
    fun U hU i hiU => lemma5_4_part5_eq_ne_core A_int b_int c hϵ_pos hϵ_le U hU hiU
  have hpart5_sys : P.Nonempty → (∀ i : Fin m, A i ≠ 0) → IsNonDegenerateSystem A (bEps b ϵ) :=
    fun hPne hAnz => ⟨hpart1_iff.mp hPne, hAnz, hpart5_ne⟩
  exact ⟨⟨hpart1_iff, hpart1_full⟩, hpart2, hpart3, hpart4, ⟨hpart5_ne, hpart5_sys⟩⟩

/-- **Lemma 5.4 (Standard Statement for Positive Dimension and Nonzero Integer Objective):**
Specialization of `lemma5_4_core` under `0 < d`, `c_int ≠ 0`, and
`0 < ϵ ≤ (3 * d * l1Norm (intVecToRat c_int) * 2 ^ (5 * sysBitSize A b))⁻¹`. -/
theorem lemma5_4 {m d : ℕ} (hd : 0 < d) (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ)
    (c_int : Fin d → ℤ) (hc : c_int ≠ 0)
    (hpointed : ∃ U0 : Finset (Fin m), IsBasis (intMatrixToRat A_int) U0)
    {ϵ : ℚ} (hϵ_pos : 0 < ϵ)
    (hϵ_le : ϵ ≤ ((3 : ℚ) * (d : ℚ) * l1Norm (intVecToRat c_int) *
      (2 : ℚ) ^ (5 * sysBitSize (intMatrixToRat A_int) (intVecToRat b_int)))⁻¹) :
    let A := intMatrixToRat A_int
    let b := intVecToRat b_int
    let c := intVecToRat c_int
    let P := polyhedron A b
    let Peps := polyhedron A (bEps b ϵ)
    ((P.Nonempty ↔ Peps.Nonempty) ∧
      (P.Nonempty → ∃ o ∈ Peps, ∃ r > 0, sqBall r o ⊆ Peps)) ∧
    (∀ (U : Finset (Fin m)) (hU : IsBasis A U),
      basicSol A (bEps b ϵ) U hU ∈ Peps → basicSol A b U hU ∈ P.extremePoints ℚ) ∧
    (∀ v ∈ P.extremePoints ℚ,
      ∃ (U : Finset (Fin m)) (hU : IsBasis A U),
        v = basicSol A b U hU ∧ basicSol A (bEps b ϵ) U hU ∈ Peps.extremePoints ℚ) ∧
    (∀ (W : Finset (Fin m)) (hW : IsBasis A W),
      basicSol A (bEps b ϵ) W hW ∈ Peps →
      (∀ y ∈ Peps, c ⬝ᵥ basicSol A (bEps b ϵ) W hW ≤ c ⬝ᵥ y) →
      basicSol A b W hW ∈ P ∧ ∀ x ∈ P, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
    ((∀ (U : Finset (Fin m)) (hU : IsBasis A U) (i : Fin m), i ∉ U →
        A i ⬝ᵥ basicSol A (bEps b ϵ) U hU ≠ bEps b ϵ i) ∧
      (P.Nonempty → (∀ i : Fin m, A i ≠ 0) → IsNonDegenerateSystem A (bEps b ϵ))) := by
  have hc_ge1 : 1 ≤ l1Norm (intVecToRat c_int) := by
    have hex : ∃ j : Fin d, c_int j ≠ 0 := Function.ne_iff.mp hc
    rcases hex with ⟨j, hj⟩
    have hj1 : (1 : ℚ) ≤ |intVecToRat c_int j| := by
      dsimp only [intVecToRat]
      rw [abs_intCast_rat]
      exact_mod_cast (Int.natAbs_pos.mpr hj : 1 ≤ (c_int j).natAbs)
    have hmem : |intVecToRat c_int j| ≤ l1Norm (intVecToRat c_int) := by
      dsimp only [l1Norm]
      exact Finset.single_le_sum (f := fun i => |intVecToRat c_int i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact le_trans hj1 hmem
  have hd_ge1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hmax_d : max (d : ℚ) 1 = (d : ℚ) := max_eq_left hd_ge1
  have hmax_c : max (l1Norm (intVecToRat c_int)) 1 = l1Norm (intVecToRat c_int) :=
    max_eq_left hc_ge1
  rw [← hmax_d, ← hmax_c] at hϵ_le
  exact lemma5_4_core A_int b_int c_int hpointed hϵ_pos hϵ_le


/-! ## Section 4 (Cont.): Eq. (6) Counterexample, Computable Algorithm 5.0, and Theorem 4.1 -/

section Alg50Section

-- Bounds `2 ^ ∑ (ratBitSize - 1)` by `2 ^ vecBitSize`.
private theorem clear_den_pow_le_vecBitSize {d : ℕ} (u : Fin d → ℚ) :
    (2 : ℕ) ^ (∑ j : Fin d, (ratBitSize (u j) - 1)) ≤ 2 ^ vecBitSize u :=
  Nat.pow_le_pow_right (by decide)
    (le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le _ _)
      (by dsimp only [vecBitSize]; exact Nat.le_add_left _ d))

private theorem clear_den_l1_ratPowBound_dot {d : ℕ} (u v : Fin d → ℚ) :
    RatPowBound (u ⬝ᵥ v) (vecBitSize u + vecBitSize v) := by
  classical
  let Du : ℕ := ∏ j : Fin d, (u j).den
  let Dv : ℕ := ∏ j : Fin d, (v j).den
  obtain ⟨hDu, hzu_ex, hsumu⟩ := clear_den_l1_bound u
  obtain ⟨hDv, hzv_ex, hsumv⟩ := clear_den_l1_bound v
  choose zu hzu using hzu_ex
  choose zv hzv using hzv_ex
  have hDu_le : Du ≤ 2 ^ vecBitSize u :=
    le_trans (le_trans (Nat.le_add_right _ _) hsumu) (clear_den_pow_le_vecBitSize u)
  have hDv_le : Dv ≤ 2 ^ vecBitSize v :=
    le_trans (le_trans (Nat.le_add_right _ _) hsumv) (clear_den_pow_le_vecBitSize v)
  have hzu_sum : ∑ j : Fin d, (zu j).natAbs ≤ 2 ^ vecBitSize u := by
    have h1 : ∑ j : Fin d, (zu j).natAbs =
        ∑ j : Fin d, (u j).num.natAbs * ∏ k ∈ Finset.univ.erase j, (u k).den :=
      Finset.sum_congr rfl fun j _ => (hzu j).2
    rw [h1]
    exact le_trans (le_trans (Nat.le_add_left _ _) hsumu) (clear_den_pow_le_vecBitSize u)
  have hzv_sum : ∑ j : Fin d, (zv j).natAbs ≤ 2 ^ vecBitSize v := by
    have h1 : ∑ j : Fin d, (zv j).natAbs =
        ∑ j : Fin d, (v j).num.natAbs * ∏ k ∈ Finset.univ.erase j, (v k).den :=
      Finset.sum_congr rfl fun j _ => (hzv j).2
    rw [h1]
    exact le_trans (le_trans (Nat.le_add_left _ _) hsumv) (clear_den_pow_le_vecBitSize v)
  let numZ : ℤ := ∑ j : Fin d, zu j * zv j
  have hdot : u ⬝ᵥ v = (numZ : ℚ) / ((Du * Dv : ℕ) : ℚ) := by
    have hDu0 : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDu.ne'
    have hDv0 : (Dv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDv.ne'
    have h1 : ((Du * Dv : ℕ) : ℚ) * (u ⬝ᵥ v) = (numZ : ℚ) := by
      calc ((Du * Dv : ℕ) : ℚ) * (u ⬝ᵥ v)
          = ∑ j : Fin d, ((Du : ℚ) * u j) * ((Dv : ℚ) * v j) := by
              dsimp only [dotProduct]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        _ = ∑ j : Fin d, (zu j : ℚ) * (zv j : ℚ) :=
              Finset.sum_congr rfl fun j _ => by rw [(hzu j).1, (hzv j).1]
        _ = (numZ : ℚ) := by push_cast [numZ]; rfl
    exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm, h1])
  have hnum_bnd : numZ.natAbs ≤ 2 ^ (vecBitSize u + vecBitSize v) := by
    have h1 : numZ.natAbs ≤ ∑ j : Fin d, (zu j).natAbs * (zv j).natAbs := by
      refine le_trans (natAbs_sum_le Finset.univ fun j => zu j * zv j) ?_
      exact Finset.sum_le_sum fun j _ => by rw [Int.natAbs_mul]
    have h2 : ∑ j : Fin d, (zu j).natAbs * (zv j).natAbs ≤
        (∑ j : Fin d, (zu j).natAbs) * (∑ j : Fin d, (zv j).natAbs) := by
      calc ∑ j : Fin d, (zu j).natAbs * (zv j).natAbs
          ≤ ∑ j : Fin d, (zu j).natAbs * (∑ k : Fin d, (zv k).natAbs) :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
              (Finset.single_le_sum (f := fun k => (zv k).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        _ = (∑ j : Fin d, (zu j).natAbs) * (∑ k : Fin d, (zv k).natAbs) := by
            rw [← Finset.sum_mul]
    exact le_trans (le_trans h1 h2) (by rw [pow_add]; exact Nat.mul_le_mul hzu_sum hzv_sum)
  have hden_bnd : Du * Dv ≤ 2 ^ (vecBitSize u + vecBitSize v) := by
    rw [pow_add]; exact Nat.mul_le_mul hDu_le hDv_le
  rw [hdot]
  exact ratPowBound_of_natAbs_den (Nat.mul_pos hDu hDv) hnum_bnd hden_bnd

/-- Vector-bit-size power bound for `l1Norm u`. -/
theorem ratPowBound_l1Norm_vecBit {d : ℕ} (u : Fin d → ℚ) :
    RatPowBound (l1Norm u) (vecBitSize u) := by
  classical
  let D : ℕ := ∏ j : Fin d, (u j).den
  obtain ⟨hD, hzs_ex, hsum⟩ := clear_den_l1_bound u
  choose z hz using hzs_ex
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let N : ℕ := ∑ j : Fin d, (z j).natAbs
  have hN_le : N ≤ 2 ^ vecBitSize u := by
    have h1 : N = ∑ j : Fin d, (u j).num.natAbs * ∏ k ∈ Finset.univ.erase j, (u k).den :=
      Finset.sum_congr rfl fun j _ => (hz j).2
    rw [h1]
    exact le_trans (le_trans (Nat.le_add_left _ _) hsum) (clear_den_pow_le_vecBitSize u)
  have hD_le : D ≤ 2 ^ vecBitSize u :=
    le_trans (le_trans (Nat.le_add_right _ _) hsum) (clear_den_pow_le_vecBitSize u)
  have heq : l1Norm u = ((N : ℤ) : ℚ) / (D : ℚ) := by
    have hmul : (D : ℚ) * l1Norm u = ((N : ℤ) : ℚ) := by
      dsimp only [l1Norm]
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin d, (D : ℚ) * |u j| = (((z j).natAbs : ℕ) : ℚ) := fun j => by
        have hDpos_q : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
        rw [← abs_of_pos hDpos_q, ← abs_mul, (hz j).1]
        exact abs_intCast_rat (z j)
      simp_rw [hterm]
      dsimp only [N]
      rw [Int.cast_natCast, Nat.cast_sum]
    exact eq_div_of_mul_eq hD0 (by rw [mul_comm, hmul])
  rw [heq]
  exact ratPowBound_of_natAbs_den hD (by simpa using hN_le) hD_le

/-- Vector-bit-size power bound for dot products `u ⬝ᵥ v`. -/
theorem ratPowBound_dotProduct_vecBit {d : ℕ} (u v : Fin d → ℚ) :
    RatPowBound (u ⬝ᵥ v) (vecBitSize u + vecBitSize v) :=
  clear_den_l1_ratPowBound_dot u v

/-- Vector-bit-size power bound for squared norms `sqNorm u`. -/
theorem ratPowBound_sqNorm_vecBit {d : ℕ} (u : Fin d → ℚ) :
    RatPowBound (sqNorm u) (2 * vecBitSize u) := by
  rw [two_mul]
  exact clear_den_l1_ratPowBound_dot u u

/-- **Eq. (6) Side-Condition Counterexample:** At `d = 1`, `row = ![11]`, `slack = 1`, and
`μ = 1 / 3`, both `0 < μ ≤ 1 / 2` and the literal bound `μ ≤ 4 * d * slack / (l1Norm row + slack)`
hold, yet `aHatRow row slack μ = -9 / 8 < 0` and `μ < 2 * d * slack / (l1Norm row + slack)` fails. -/
theorem eq6_4d_counterexample :
    let d : ℕ := 1
    let row : Fin d → ℚ := ![11]
    let slack : ℚ := 1
    let μ : ℚ := 1 / 3
    0 < μ ∧ μ ≤ 1 / 2 ∧
    μ ≤ 4 * (d : ℚ) * slack / (l1Norm row + slack) ∧
    aHatRow row slack μ = -9 / 8 ∧ ¬ (0 < aHatRow row slack μ) ∧
    ¬ (μ < 2 * (d : ℚ) * slack / (l1Norm row + slack)) := by
  norm_num [l1Norm, aHatRow, Fin.sum_univ_one]

-- Computable squared-radius bound `M_1` for Algorithm 5.0 via Cramer bit-size bounds.
private def alg50M1 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (o : Fin d → ℚ) : ℚ :=
  2 * (d : ℚ) * (2 : ℚ) ^ (2 * sysBitSize A b) + 2 * sqNorm o + 1

-- Computable strict hyperplane gap `δ_gap` for Algorithm 5.0 from Cramer denominator bounds.
private def alg50Delta {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : ℚ :=
  (2 : ℚ) ^ (-(2 * (sysBitSize A b : ℤ)))

-- Computable per-row schedule cost factor in Algorithm 5.0.
private def alg50RowCost {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) (i : Fin m) : ℚ :=
  7 * (1 + alg50M1 A b o) ^ 2 * sqNorm (A i) / (alg50Delta A b) ^ 2 + 1

-- Computable global scaling constant `K` exceeding the square root of every row cost.
private def alg50K {m d : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) : ℚ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (alg50RowCost A b o) + 2

-- Computable step multiplier `4 * d * K` between consecutive rock-insertion radii.
private def alg50StepFactor {m d : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) : ℚ :=
  4 * (d : ℚ) * alg50K hm A b o

-- Computable top radius `μ_top` respecting `ϵ`, `1 / (4 * d)`, and all row slack ratios.
private def alg50MuTop {m d : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) (ϵ : ℚ) : ℚ :=
  min ϵ (min (1 / (4 * (d : ℚ)))
    (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i =>
      (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o))))

-- Computable step-`s` concentration radius `μ_at s` over at most `m` steps.
private def alg50MuAt {m d : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) (ϵ : ℚ) (s : ℕ) : ℚ :=
  alg50StepFactor hm A b o ^ s * (alg50MuTop hm A b o ϵ / alg50StepFactor hm A b o ^ m)

/-- **Computable Algorithm 5.0 (`alg50`):** Given a dimension `1 ≤ d`, rational system
`(A, b)`, simplex index set `I`, interior point `o`, and ball radius `ϵ > 0`, computes rational
rock-extension slopes `a : Fin m → ℚ` using explicit Cramer bit-size bounds and `aHatRow`. -/
def alg50 {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (I : Finset (Fin m)) (o : Fin d → ℚ) (ϵ : ℚ) : Fin m → ℚ :=
  if hm : 0 < m then
    let rest : List (Fin m) := (Finset.univ \ I).sort (· ≤ ·)
    fun i =>
      if i ∈ I then b i - A i ⬝ᵥ o
      else aHatRow (A i) (b i - A i ⬝ᵥ o) (4 * (d : ℚ) * alg50MuAt hm A b o ϵ (rest.idxOf i))
  else fun _ => 0

/-- Strongly polynomial rational arithmetic operation-count bound for `alg50` on an
`m × d` system: `6 * m * d + 8 * m + 4 * d + 10` rational operations, independent of coordinate
bit-lengths. -/
def alg50OpCount (m d : ℕ) : ℕ :=
  6 * m * d + 8 * m + 4 * d + 10

/-- `alg50OpCount` is bounded quadratically in `sysBitSize A b`. -/
theorem alg50OpCount_poly {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    alg50OpCount m d ≤ 20 * (sysBitSize A b + 1) ^ 2 := by
  have hmd := dim_le_sysBitSize A b
  dsimp only [alg50OpCount]
  nlinarith [hmd.1, hmd.2]

-- Computes `idxOf` of `l[s]` in a duplicate-free list.
private theorem list_idxOf_getElem {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (s : ℕ) (hs : s < l.length), l.idxOf l[s] = s
  | [], _, s, hs => absurd hs (by simp)
  | a :: as, hnd, 0, _ => by simp
  | a :: as, hnd, s + 1, hs => by
    have hnd' := List.nodup_cons.mp hnd
    have hmem : as[s]'(by simpa using hs) ∈ as := List.getElem_mem _
    have hne : a ≠ as[s]'(by simpa using hs) := fun h => hnd'.1 (h ▸ hmem)
    rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne]
    exact congrArg Nat.succ (list_idxOf_getElem as hnd'.2 s (by simpa using hs))

-- Simplifies `alg50` when `0 < m` holds.
private theorem alg50_eq_of_pos {m d : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (I : Finset (Fin m)) (o : Fin d → ℚ) (ϵ : ℚ) :
    alg50 hd A b I o ϵ = fun i =>
      if i ∈ I then b i - A i ⬝ᵥ o
      else aHatRow (A i) (b i - A i ⬝ᵥ o)
        (4 * (d : ℚ) * alg50MuAt hm A b o ϵ (((Finset.univ \ I).sort (· ≤ ·)).idxOf i)) := by
  dsimp only [alg50]; split_ifs; rfl

-- Bit-size bound for `alg50M1`.
private theorem alg50M1_ratPowBound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) :
    RatPowBound (alg50M1 A b o) (3 * sysBitSize A b + 2 * vecBitSize o + 5) := by
  let φ := sysBitSize A b
  let ψo := vecBitSize o
  have hd_bnd : RatPowBound (d : ℚ) φ :=
    ratPowBound_natCast (le_trans (dim_le_sysBitSize A b).2 Nat.lt_two_pow_self.le)
  have ht1 : RatPowBound (2 * (d : ℚ) * (2 : ℚ) ^ (2 * φ)) (3 * φ + 1) := by
    have h2 : RatPowBound (2 : ℚ) 1 := ratPowBound_natCast (by decide)
    have h2d := ratPowBound_mul h2 hd_bnd
    have hpow := ratPowBound_two_pow (2 * φ)
    exact ratPowBound_mono (by omega) (ratPowBound_mul h2d hpow)
  have ht2 : RatPowBound (2 * sqNorm o) (2 * ψo + 1) := by
    have h2 : RatPowBound (2 : ℚ) 1 := ratPowBound_natCast (by decide)
    exact ratPowBound_mono (by omega) (ratPowBound_mul h2 (ratPowBound_sqNorm_vecBit o))
  have hadd1 := ratPowBound_add ht1 ht2
  have hadd2 := ratPowBound_add hadd1 (ratPowBound_one 0)
  exact ratPowBound_mono (by omega) hadd2

-- Bit-size bound for `alg50K` and `alg50StepFactor`.
private theorem alg50StepFactor_ratPowBound {m d : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (o : Fin d → ℚ) :
    RatPowBound (alg50K hm A b o) (14 * sysBitSize A b + 4 * vecBitSize o + 20) ∧
    RatPowBound (alg50StepFactor hm A b o) (15 * sysBitSize A b + 4 * vecBitSize o + 22) := by
  let φ := sysBitSize A b
  let ψo := vecBitSize o
  have hM1 := alg50M1_ratPowBound A b o
  have h1M1 : RatPowBound (1 + alg50M1 A b o) (3 * φ + 2 * ψo + 6) :=
    ratPowBound_mono (by omega) (ratPowBound_add (ratPowBound_one 0) hM1)
  have hsqM1 : RatPowBound ((1 + alg50M1 A b o) ^ 2) (6 * φ + 4 * ψo + 12) :=
    ratPowBound_mono (by omega) (ratPowBound_pow h1M1 2)
  have hdel2 : RatPowBound ((alg50Delta A b) ^ 2) (4 * φ) :=
    ratPowBound_mono (by omega) (ratPowBound_pow (ratPowBound_inv_two_pow (2 * φ)) 2)
  have hdel2_ne : (alg50Delta A b) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (zpow_ne_zero _ (by norm_num))
  have hcost : ∀ i : Fin m, RatPowBound (alg50RowCost A b o i) (14 * φ + 4 * ψo + 17) := fun i => by
    have h7 : RatPowBound (7 : ℚ) 3 := ratPowBound_natCast (by decide)
    have hAi : RatPowBound (sqNorm (A i)) (2 * φ) := by
      have hv : vecBitSize (A i) ≤ φ :=
        le_trans (by dsimp only [ineqBitSize]; omega) (ineqBitSize_le_sysBitSize A b i)
      exact ratPowBound_mono (by omega) (ratPowBound_sqNorm_vecBit (A i))
    have hnum := ratPowBound_mul (ratPowBound_mul h7 hsqM1) hAi
    have hdiv := ratPowBound_div hdel2_ne hnum hdel2
    exact ratPowBound_mono (by omega) (ratPowBound_add hdiv (ratPowBound_one 0))
  have hsup : RatPowBound (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (alg50RowCost A b o))
      (14 * φ + 4 * ψo + 17) :=
    ratPowBound_sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (alg50RowCost A b o) fun i _ => hcost i
  have hK : RatPowBound (alg50K hm A b o) (14 * φ + 4 * ψo + 20) :=
    ratPowBound_mono (by omega) (ratPowBound_add hsup (ratPowBound_natCast (n := 2) (k := 1) (by decide)))
  have hd_bnd : RatPowBound (d : ℚ) φ :=
    ratPowBound_natCast (le_trans (dim_le_sysBitSize A b).2 Nat.lt_two_pow_self.le)
  have h4d := ratPowBound_mul (ratPowBound_natCast (n := 4) (k := 2) (by decide)) hd_bnd
  have hsf := ratPowBound_mul h4d hK
  exact ⟨hK, ratPowBound_mono (by omega) hsf⟩

-- Bit-size bound for `alg50MuTop`.
private theorem alg50MuTop_ratPowBound {m d : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (o : Fin d → ℚ) (ϵ : ℚ)
    (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) :
    RatPowBound (alg50MuTop hm A b o ϵ) (7 * sysBitSize A b + 6 * vecBitSize o + ratBitSize ϵ + 6) := by
  let φ := sysBitSize A b
  let ψo := vecBitSize o
  let ψe := ratBitSize ϵ
  have hd_bnd : RatPowBound (d : ℚ) φ :=
    ratPowBound_natCast (le_trans (dim_le_sysBitSize A b).2 Nat.lt_two_pow_self.le)
  have h4d_ne : (4 * (d : ℚ)) ≠ 0 := by positivity
  have h14d : RatPowBound (1 / (4 * (d : ℚ))) (φ + 2) := by
    have h4d := ratPowBound_mul (ratPowBound_natCast (n := 4) (k := 2) (by decide)) hd_bnd
    exact ratPowBound_mono (by omega) (ratPowBound_div h4d_ne (ratPowBound_one 0) h4d)
  have hratio : ∀ i : Fin m,
      RatPowBound ((d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
        (7 * φ + 6 * ψo + 5) := fun i => by
    have hvi : vecBitSize (A i) ≤ φ :=
      le_trans (by dsimp only [ineqBitSize]; omega) (ineqBitSize_le_sysBitSize A b i)
    have hbi : RatPowBound (b i) (φ + ψo) :=
      ratPowBound_mono (by omega) (ratPowBound_of_ratBitSize (b i) (ratBitSize_rhs_le_sysBitSize A b i))
    have hAo : RatPowBound (A i ⬝ᵥ o) (φ + ψo) :=
      ratPowBound_mono (le_trans (Nat.add_le_add_right hvi ψo) (le_refl _))
        (ratPowBound_dotProduct_vecBit (A i) o)
    have hslack : RatPowBound (b i - A i ⬝ᵥ o) (2 * φ + 2 * ψo + 1) :=
      ratPowBound_mono (by omega) (ratPowBound_sub hbi hAo)
    have hl1 : RatPowBound (l1Norm (A i)) (2 * φ + 2 * ψo + 1) :=
      ratPowBound_mono (le_trans hvi (by omega)) (ratPowBound_l1Norm_vecBit (A i))
    have hden : RatPowBound (l1Norm (A i) + (b i - A i ⬝ᵥ o)) (4 * φ + 4 * ψo + 3) :=
      ratPowBound_mono (by omega) (ratPowBound_add hl1 hslack)
    have hden_pos : 0 < l1Norm (A i) + (b i - A i ⬝ᵥ o) :=
      add_pos_of_nonneg_of_pos (l1Norm_nonneg _) (sub_pos.mpr (ho i))
    have hnum := ratPowBound_mul hd_bnd hslack
    exact ratPowBound_mono (by omega) (ratPowBound_div hden_pos.ne' hnum hden)
  have hinf : RatPowBound
      (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i =>
        (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
      (7 * φ + 6 * ψo + 5) :=
    ratPowBound_inf' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _ fun i _ => hratio i
  have hmin1 := ratPowBound_min (ratPowBound_mono (by omega) h14d) hinf
  have heps : RatPowBound ϵ (7 * φ + 6 * ψo + ψe + 6) :=
    ratPowBound_mono (by omega) (ratPowBound_of_ratBitSize ϵ (le_refl _))
  exact ratPowBound_min heps (ratPowBound_mono (by omega) hmin1)

-- Ordering properties of the computable properties of `alg50StepFactor` and `alg50MuTop`.
private theorem alg50_pos_properties {m d : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (o : Fin d → ℚ) (ϵ : ℚ)
    (hϵ : 0 < ϵ) (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) :
    0 < alg50M1 A b o ∧ 0 < alg50Delta A b ∧
    1 ≤ alg50K hm A b o ∧ (∀ i : Fin m, alg50RowCost A b o i ≤ alg50K hm A b o ^ 2) ∧
    1 ≤ alg50StepFactor hm A b o ∧
    0 < alg50MuTop hm A b o ϵ ∧ alg50MuTop hm A b o ϵ ≤ ϵ ∧
    alg50MuTop hm A b o ϵ ≤ 1 / (4 * (d : ℚ)) ∧
    (∀ i : Fin m, alg50MuTop hm A b o ϵ <
      2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o))) ∧
    (∀ s, 0 < alg50MuAt hm A b o ϵ s) ∧ (∀ s, s ≤ m → alg50MuAt hm A b o ϵ s ≤ alg50MuTop hm A b o ϵ) ∧
    (∀ s (i : Fin m), alg50RowCost A b o i * (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s) ^ 2 ≤
      alg50MuAt hm A b o ϵ (s + 1) ^ 2) ∧
    (∀ s, 4 * (d : ℚ) * alg50MuAt hm A b o ϵ s ≤ alg50MuAt hm A b o ϵ (s + 1)) := by
  have hM1_pos : 0 < alg50M1 A b o := by
    dsimp only [alg50M1]
    have hd0 : (0 : ℚ) ≤ 2 * (d : ℚ) * (2 : ℚ) ^ (2 * sysBitSize A b) := by positivity
    linarith [sqNorm_nonneg o]
  have hdel_pos : 0 < alg50Delta A b := by
    dsimp only [alg50Delta]; exact zpow_pos (by norm_num) _
  have hrc_nn : ∀ i : Fin m, 0 ≤ alg50RowCost A b o i := fun i => by
    dsimp only [alg50RowCost]
    have h : 0 ≤ 7 * (1 + alg50M1 A b o) ^ 2 * sqNorm (A i) / (alg50Delta A b) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sqNorm_nonneg _)) (sq_nonneg _)
    linarith
  have hK_ge1 : 1 ≤ alg50K hm A b o := by
    have h0 := hrc_nn ⟨0, hm⟩
    have hs := Finset.le_sup' (alg50RowCost A b o) (Finset.mem_univ ⟨0, hm⟩)
    dsimp only [alg50K]; linarith
  have hrc_le_K2 : ∀ i : Fin m, alg50RowCost A b o i ≤ alg50K hm A b o ^ 2 := fun i => by
    have h1 : alg50RowCost A b o i ≤ alg50K hm A b o := by
      have hs := Finset.le_sup' (alg50RowCost A b o) (Finset.mem_univ i)
      dsimp only [alg50K]; linarith
    have h2 : alg50K hm A b o ≤ alg50K hm A b o ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by linarith) hK_ge1
    exact le_trans h1 h2
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hsf_ge1 : 1 ≤ alg50StepFactor hm A b o := by
    dsimp only [alg50StepFactor]
    exact le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hK_ge1)
  let rowRatio (i : Fin m) : ℚ :=
    (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o))
  have hrr_pos : ∀ i : Fin m, 0 < rowRatio i := fun i =>
    div_pos (mul_pos hd_pos (sub_pos.mpr (ho i)))
      (by linarith [sub_pos.mpr (ho i), l1Norm_nonneg (A i)])
  have hmu_pos : 0 < alg50MuTop hm A b o ϵ := by
    dsimp only [alg50MuTop]
    exact lt_min hϵ (lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun i _ => hrr_pos i))
  have hmu_eps : alg50MuTop hm A b o ϵ ≤ ϵ := min_le_left _ _
  have hmu_4d : alg50MuTop hm A b o ϵ ≤ 1 / (4 * (d : ℚ)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hmu_2d : ∀ i : Fin m, alg50MuTop hm A b o ϵ <
      2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)) := fun i => by
    have h1 : alg50MuTop hm A b o ϵ ≤ rowRatio i :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ _)))
    have h2 : rowRatio i < 2 * rowRatio i := by linarith [hrr_pos i]
    have h3 : 2 * rowRatio i = 2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)) := by
      dsimp only [rowRatio]; ring
    linarith
  have hmu0_pos : 0 < alg50MuTop hm A b o ϵ / alg50StepFactor hm A b o ^ m :=
    div_pos hmu_pos (pow_pos (by linarith) m)
  refine ⟨hM1_pos, hdel_pos, hK_ge1, hrc_le_K2, hsf_ge1, hmu_pos, hmu_eps, hmu_4d, hmu_2d,
    fun s => mul_pos (pow_pos (by linarith) s) hmu0_pos, fun s hsm => ?_, fun s i => ?_, fun s => ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hsf_ge1 hsm) hmu0_pos.le
    dsimp only [alg50MuAt]
    rwa [mul_div_cancel₀ _ (ne_of_gt (pow_pos (by linarith) m))] at hmul
  · have hmul := mul_le_mul_of_nonneg_right (hrc_le_K2 i)
      (sq_nonneg (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s))
    have heq : alg50K hm A b o ^ 2 * (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s) ^ 2 =
        alg50MuAt hm A b o ϵ (s + 1) ^ 2 := by
      dsimp only [alg50MuAt, alg50StepFactor]; rw [pow_succ]; ring
    rwa [heq] at hmul
  · have hpos_s : 0 < 4 * (d : ℚ) * alg50MuAt hm A b o ϵ s :=
      mul_pos (by positivity) (mul_pos (pow_pos (by linarith) s) hmu0_pos)
    have hmul := le_mul_of_one_le_right hpos_s.le hK_ge1
    have heq : 4 * (d : ℚ) * alg50MuAt hm A b o ϵ s * alg50K hm A b o =
        alg50MuAt hm A b o ϵ (s + 1) := by
      dsimp only [alg50MuAt, alg50StepFactor]; rw [pow_succ]; ring
    rwa [heq] at hmul

/-- **Quadratic Bit-Size Bound for Algorithm 5.0:** Every slope produced by `alg50` has
rational bit-size bounded by `280 * (sysBitSize A b + vecBitSize o + ratBitSize ϵ + 1) ^ 2`
(`O(⟨A, b⟩^2)` whenever `⟨o⟩, ⟨ϵ⟩ ≤ O(⟨A, b⟩)`). -/
theorem alg50_bitSize_bound {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (I : Finset (Fin m)) (o : Fin d → ℚ) (ϵ : ℚ)
    (hϵ : 0 < ϵ) (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) (i : Fin m) :
    ratBitSize (alg50 hd A b I o ϵ i) ≤
      900 * (sysBitSize A b + vecBitSize o + ratBitSize ϵ + 1) ^ 2 := by
  let φ := sysBitSize A b
  let ψo := vecBitSize o
  let ψe := ratBitSize ϵ
  let Φ := φ + ψo + ψe + 1
  let Φ2 := Φ ^ 2
  have hΦ_ge1 : 1 ≤ Φ := by omega
  have hlin_sq : Φ ≤ Φ2 := by
    change Φ ≤ Φ ^ 2
    rw [sq]; exact Nat.le_mul_of_pos_left Φ hΦ_ge1
  have hφ_sq : φ ≤ Φ2 := le_trans (by omega) hlin_sq
  have hψo_sq : ψo ≤ Φ2 := le_trans (by omega) hlin_sq
  have hψe_sq : ψe ≤ Φ2 := le_trans (by omega) hlin_sq
  have hm : 0 < m := Fin.pos i
  have hvi : vecBitSize (A i) ≤ φ :=
    le_trans (by dsimp only [ineqBitSize]; omega) (ineqBitSize_le_sysBitSize A b i)
  rw [alg50_eq_of_pos hd hm]
  dsimp only
  change ratBitSize _ ≤ 900 * Φ2
  by_cases hiI : i ∈ I
  · rw [my_if_pos hiI]
    have hbi : RatPowBound (b i) (φ + ψo) :=
      ratPowBound_mono (by omega) (ratPowBound_of_ratBitSize (b i) (ratBitSize_rhs_le_sysBitSize A b i))
    have hAo : RatPowBound (A i ⬝ᵥ o) (φ + ψo) :=
      ratPowBound_mono (le_trans (Nat.add_le_add_right hvi ψo) (le_refl _))
        (ratPowBound_dotProduct_vecBit (A i) o)
    have hslack : RatPowBound (b i - A i ⬝ᵥ o) (2 * φ + 2 * ψo + 1) :=
      ratPowBound_mono (by omega) (ratPowBound_sub hbi hAo)
    have hrb := ratBitSize_le_of_ratPowBound hslack
    omega
  · rw [my_if_neg hiI]
    obtain ⟨_, _, _, _, hsf_ge1, _, _, hmu_4d, _, _, hmu_le, _, hstep_le⟩ :=
      alg50_pos_properties hd hm A b o ϵ hϵ ho
    obtain ⟨_, hsf_bnd⟩ := alg50StepFactor_ratPowBound hm A b o
    have htop_bnd := alg50MuTop_ratPowBound hd hm A b o ϵ ho
    let rest : List (Fin m) := (Finset.univ \ I).sort (· ≤ ·)
    let s : ℕ := rest.idxOf i
    have hs_mem : i ∈ rest := (Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiI⟩)
    have hs_lt : s < rest.length := List.idxOf_lt_length_of_mem hs_mem
    have hrest_le : rest.length ≤ m := by
      rw [Finset.length_sort]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hs1_le_m : s + 1 ≤ m := le_trans hs_lt hrest_le
    have hsf_ne : alg50StepFactor hm A b o ≠ 0 := by linarith
    have hm_le_phi : m ≤ φ := (dim_le_sysBitSize A b).1
    have hsf_pows : RatPowBound (alg50StepFactor hm A b o ^ s) (s * (15 * φ + 4 * ψo + 22)) := by
      rw [Nat.mul_comm]; exact ratPowBound_pow hsf_bnd s
    have hsf_powm : RatPowBound (alg50StepFactor hm A b o ^ m) (m * (15 * φ + 4 * ψo + 22)) := by
      rw [Nat.mul_comm]; exact ratPowBound_pow hsf_bnd m
    have hmuAt_bnd : RatPowBound (alg50MuAt hm A b o ϵ s)
        (s * (15 * φ + 4 * ψo + 22) + m * (15 * φ + 4 * ψo + 22) + (7 * φ + 6 * ψo + ψe + 6)) := by
      dsimp only [alg50MuAt]
      exact ratPowBound_mono (by dsimp only [φ, ψo, ψe]; omega)
        (ratPowBound_mul hsf_pows (ratPowBound_div (pow_ne_zero m hsf_ne) htop_bnd hsf_powm))
    have hd_bnd : RatPowBound (d : ℚ) φ :=
      ratPowBound_natCast (le_trans (dim_le_sysBitSize A b).2 Nat.lt_two_pow_self.le)
    have h4d := ratPowBound_mul (ratPowBound_natCast (n := 4) (k := 2) (by decide)) hd_bnd
    have hmuStep_exp : 4 * (d : ℚ) * alg50MuAt hm A b o ϵ s ≤ 1 / (4 * (d : ℚ)) :=
      le_trans (hstep_le s) (le_trans (hmu_le (s + 1) hs1_le_m) hmu_4d)
    have hd_ge1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hmuStep_le_qtr : 4 * (d : ℚ) * alg50MuAt hm A b o ϵ s ≤ 1 / 4 :=
      le_trans hmuStep_exp (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    have hmuStep_pos : 0 < 4 * (d : ℚ) * alg50MuAt hm A b o ϵ s := by
      have hpos := (alg50_pos_properties hd hm A b o ϵ hϵ ho).2.2.2.2.2.2.2.2.2.1 s
      positivity
    have hden_ne : 1 - (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s) ^ 2 ≠ 0 := by nlinarith
    have hs_prod : s * (15 * φ + 4 * ψo + 22) ≤ 22 * Φ2 := by
      have h1 : s ≤ Φ := le_trans (by omega : s ≤ m) (le_trans hm_le_phi (by omega))
      have h2 : 15 * φ + 4 * ψo + 22 ≤ 22 * Φ := by omega
      calc s * (15 * φ + 4 * ψo + 22) ≤ Φ * (22 * Φ) := Nat.mul_le_mul h1 h2
        _ = 22 * Φ2 := by simp only [Φ2, sq]; ring
    have hm_prod : m * (15 * φ + 4 * ψo + 22) ≤ 22 * Φ2 := by
      have h1 : m ≤ Φ := le_trans hm_le_phi (by omega)
      have h2 : 15 * φ + 4 * ψo + 22 ≤ 22 * Φ := by omega
      calc m * (15 * φ + 4 * ψo + 22) ≤ Φ * (22 * Φ) := Nat.mul_le_mul h1 h2
        _ = 22 * Φ2 := by simp only [Φ2, sq]; ring
    have hmuStep_bnd : RatPowBound (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s) (70 * Φ2) :=
      ratPowBound_mono (by omega) (ratPowBound_mul h4d hmuAt_bnd)
    have hmuStep_div2d : RatPowBound (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s / (2 * (d : ℚ)))
        (72 * Φ2) := by
      have h2d := ratPowBound_mul (ratPowBound_natCast (n := 2) (k := 1) (by decide)) hd_bnd
      have h2d_ne : (2 * (d : ℚ)) ≠ 0 := by positivity
      exact ratPowBound_mono (by omega) (ratPowBound_div h2d_ne hmuStep_bnd h2d)
    have hbi : RatPowBound (b i) (φ + ψo) :=
      ratPowBound_mono (by omega) (ratPowBound_of_ratBitSize (b i) (ratBitSize_rhs_le_sysBitSize A b i))
    have hAo : RatPowBound (A i ⬝ᵥ o) (φ + ψo) :=
      ratPowBound_mono (le_trans (Nat.add_le_add_right hvi ψo) (le_refl _))
        (ratPowBound_dotProduct_vecBit (A i) o)
    have hslack : RatPowBound (b i - A i ⬝ᵥ o) (2 * φ + 2 * ψo + 1) :=
      ratPowBound_mono (by omega) (ratPowBound_sub hbi hAo)
    have hl1 : RatPowBound (l1Norm (A i)) (2 * φ + 2 * ψo + 1) :=
      ratPowBound_mono (le_trans hvi (by omega)) (ratPowBound_l1Norm_vecBit (A i))
    have hl1_slack : RatPowBound (l1Norm (A i) + (b i - A i ⬝ᵥ o)) (4 * φ + 4 * ψo + 3) :=
      ratPowBound_mono (by omega) (ratPowBound_add hl1 hslack)
    have hnum_bnd : RatPowBound ((b i - A i ⬝ᵥ o) -
        (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s / (2 * (d : ℚ))) * (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
        (161 * Φ2) := by
      have hp1 : RatPowBound
          ((4 * (d : ℚ) * alg50MuAt hm A b o ϵ s / (2 * (d : ℚ))) * (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
          (80 * Φ2) :=
        ratPowBound_mono (by omega) (ratPowBound_mul hmuStep_div2d hl1_slack)
      have hslack' : RatPowBound (b i - A i ⬝ᵥ o) (80 * Φ2) :=
        ratPowBound_mono (by omega) hslack
      exact ratPowBound_mono (by omega) (ratPowBound_sub hslack' hp1)
    have hden_bnd : RatPowBound (1 - (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s) ^ 2) (281 * Φ2) := by
      have hp1 : RatPowBound ((4 * (d : ℚ) * alg50MuAt hm A b o ϵ s) ^ 2) (140 * Φ2) := by
        have h := ratPowBound_pow hmuStep_bnd 2
        exact ratPowBound_mono (by omega) h
      have hone : RatPowBound (1 : ℚ) (140 * Φ2) := ratPowBound_mono (by omega) (ratPowBound_one 0)
      exact ratPowBound_mono (by omega) (ratPowBound_sub hone hp1)
    have ha_bnd : RatPowBound (aHatRow (A i) (b i - A i ⬝ᵥ o) (4 * (d : ℚ) * alg50MuAt hm A b o ϵ s))
        (442 * Φ2) := by
      dsimp only [aHatRow]
      exact ratPowBound_mono (by omega) (ratPowBound_div hden_ne hnum_bnd hden_bnd)
    have hrb := ratBitSize_le_of_ratPowBound ha_bnd
    dsimp only [s, rest] at hrb
    omega

-- Internal core proof for Theorem 4.1 and its structural witnesses.
private theorem theorem4_1_core {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (I : Finset (Fin m)) (hI_card : I.card = d + 1)
    (hbnd_I : IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i})
    (o : Fin d → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b) :
    let a := alg50 hd A b I o ϵ
    IsSimplePolytope (rockPolyhedron A a b) ∧
    IsEpsConcentratedSq A b a ϵ o 1 ∧
    PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) ∧
    (∀ i : Fin m, ratBitSize (a i) ≤
      900 * (sysBitSize A b + vecBitSize o + ratBitSize ϵ + 1) ^ 2) ∧
    alg50OpCount m d ≤ 20 * (sysBitSize A b + 1) ^ 2 ∧
    IsBoundedPoly (rockPolyhedron A a b) ∧
    IsSimpleHSystem (rockMatrix A a) (rockRhs b) ∧
    (∀ i : Fin m, 0 < a i) ∧
    (∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ m - (d + 1)) := by
  classical
  intro a
  have ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i := fun i =>
    (sqBall_subset_polyhedron_row_bounds hϵ hball i (hnd.2.1 i)).1
  have hbit_bnd := fun i => alg50_bitSize_bound hd A b I o ϵ hϵ ho_strict i
  have hop_bnd := alg50OpCount_poly A b
  have hm_ge : d + 1 ≤ m := by rw [← hI_card]; simpa using Finset.card_le_univ I
  have hm_pos : 0 < m := by omega
  let L0 : List (Fin m) := I.sort (· ≤ ·)
  let L1 : List (Fin m) := (Finset.univ \ I).sort (· ≤ ·)
  let L : List (Fin m) := L0 ++ L1
  have hL0_len : L0.length = d + 1 := by simp [L0, Finset.length_sort, hI_card]
  have hL1_len : L1.length = m - (d + 1) := by
    simp only [L1, Finset.length_sort]
    have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin, hI_card] at hcs
    omega
  have hL_len : L.length = m := by simp only [L, List.length_append, hL0_len, hL1_len]; omega
  have hL_nd : L.Nodup := by
    refine List.nodup_append.mpr ⟨I.sort_nodup _, (Finset.univ \ I).sort_nodup _, fun x hx0 y hy1 hxy => ?_⟩
    subst hxy
    have hxI : x ∈ I := (Finset.mem_sort _).mp hx0
    have hxNI : x ∉ I := (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hy1)).2
    exact hxNI hxI
  let eFun (k : Fin m) : Fin m := L[k.1]'(by omega)
  have he_inj : Function.Injective eFun := fun k₁ k₂ hk => by
    dsimp only [eFun] at hk
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hk)
  let e : Fin m ≃ Fin m := Equiv.ofBijective eFun
    ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨he_inj, rfl⟩)
  let A' : Matrix (Fin m) (Fin d) ℚ := Matrix.of fun r => A (e r)
  let b' : Fin m → ℚ := fun r => b (e r)
  let Apref (k : ℕ) (hk : k ≤ m) : Matrix (Fin k) (Fin d) ℚ := Matrix.of fun r : Fin k => A' ⟨r.1, by omega⟩
  let bpref (k : ℕ) (hk : k ≤ m) : Fin k → ℚ := fun r : Fin k => b' ⟨r.1, by omega⟩
  have hnd_pref : ∀ (k : ℕ) (hk : k ≤ m), IsNonDegenerateSystem (Apref k hk) (bpref k hk) := fun k hk =>
    isNonDegenerateSystem_comp hnd fun x y h => Fin.ext (by simpa using congrArg Fin.val (e.injective h))
  let M1 := alg50M1 A b o
  let δ_gap := alg50Delta A b
  let μ_top := alg50MuTop hm_pos A b o ϵ
  let μ_at := alg50MuAt hm_pos A b o ϵ
  obtain ⟨_, hdel_pos, _, _, _, hμ_top_pos, hμ_top_eps, hμ_top_4d, hμ_top_2d,
    hμ_at_pos, hμ_at_le_top, hC_sched, hstep_sched⟩ :=
    alg50_pos_properties hd hm_pos A b o ϵ hϵ ho_strict
  have hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin d → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u := by
    intro k f u hu i hfi hlt
    obtain ⟨Uk, hUk_sub, hUk⟩ := exists_basis_subset_activeSet_of_extremePoint hu
    let Um : Finset (Fin m) := Uk.map f
    have hUm_li : LinearIndependent ℚ (fun v : Um => A v.1) := by
      have h1 : LinearIndependent ℚ (fun v : Uk.map (Function.Embedding.refl (Fin k)) =>
          (Matrix.of fun r => A (f r)) v.1) := by
        have hcomp : (fun v : Uk.map (Function.Embedding.refl (Fin k)) =>
              (Matrix.of fun r => A (f r)) v.1) =
            (fun v : Uk => (Matrix.of fun r => A (f r)) v.1) ∘
            fun v => ⟨v.1, by simpa using v.2⟩ := rfl
        rw [hcomp]; exact hUk.2.comp _ fun x y h => Subtype.ext (congrArg (fun z : Uk => z.1) h)
      exact linearIndependent_map_of_eq (Function.Embedding.refl (Fin k)) f (fun _ => rfl) h1
    have hUm : IsBasis A Um := ⟨by rw [Finset.card_map, hUk.1], hUm_li⟩
    have hu_sol := eq_basicSol_of_forall_eq A b Um hUm fun j hj => by
      rcases Finset.mem_map.mp hj with ⟨r, hrU, rfl⟩
      exact (Finset.mem_filter.mp (hUk_sub hrU)).2
    have hgap := basicSol_deltaGap_bitSize_bound A b Um hUm i (by rwa [← hu_sol])
    rwa [← hu_sol] at hgap
  have hM1_I : ∀ x, (∀ i ∈ I, A i ⬝ᵥ x ≤ b i) → sqDist x o ≤ M1 := by
    intro x hx
    rcases hbnd_I with ⟨RI, hRI⟩
    let eI : Fin (d + 1) ≃ I := (I.orderIsoOfFin hI_card).toEquiv
    let AI : Matrix (Fin (d + 1)) (Fin d) ℚ := Matrix.of fun r => A (eI r).1
    let bI : Fin (d + 1) → ℚ := fun r => b (eI r).1
    have hPI_eq : ∀ y, y ∈ polyhedron AI bI ↔ ∀ i ∈ I, A i ⬝ᵥ y ≤ b i := fun y =>
      ⟨fun hy i hi => by
        have h1 : AI (eI.symm ⟨i, hi⟩) ⬝ᵥ y ≤ bI (eI.symm ⟨i, hi⟩) := hy (eI.symm ⟨i, hi⟩)
        change A (eI (eI.symm ⟨i, hi⟩)).1 ⬝ᵥ y ≤ b (eI (eI.symm ⟨i, hi⟩)).1 at h1
        simpa using h1,
       fun hy r => by
        change AI r ⬝ᵥ y ≤ bI r
        change A (eI r).1 ⬝ᵥ y ≤ b (eI r).1
        exact hy (eI r).1 (eI r).2⟩
    have hbnd_AI : IsBoundedPoly (polyhedron AI bI) := ⟨RI, fun y hy => hRI y ((hPI_eq y).mp hy)⟩
    have hcoord_bnd : ∀ j : Fin d, |x j| ≤ (2 : ℚ) ^ sysBitSize A b := fun j => by
      have hdir_bnd : ∀ (cdir : Fin d → ℚ), (cdir = Pi.single j 1 ∨ cdir = -Pi.single j 1) →
          -((2 : ℚ) ^ sysBitSize A b) ≤ cdir ⬝ᵥ x := fun cdir hcdir => by
        obtain ⟨u, hu_ext, hu_le⟩ :=
          exists_extremePoint_le_obj_of_bounded hbnd_AI ((hPI_eq x).mpr hx) cdir
        obtain ⟨UI, hUI_sub, hUI⟩ := exists_basis_subset_activeSet_of_extremePoint hu_ext
        let embI : Fin (d + 1) ↪ Fin m :=
          ⟨fun r => (eI r).1, fun a b h => eI.injective (Subtype.ext h)⟩
        let Um : Finset (Fin m) := UI.map embI
        have hUm_li : LinearIndependent ℚ (fun v : Um => A v.1) := by
          have h1 : LinearIndependent ℚ (fun v : UI.map (Function.Embedding.refl (Fin (d + 1))) =>
              AI v.1) := by
            have hcomp : (fun v : UI.map (Function.Embedding.refl (Fin (d + 1))) => AI v.1) =
                (fun v : UI => AI v.1) ∘ fun v => ⟨v.1, by simpa using v.2⟩ := rfl
            rw [hcomp]; exact hUI.2.comp _ fun a b h => Subtype.ext (congrArg (fun z : UI => z.1) h)
          exact linearIndependent_map_of_eq (Function.Embedding.refl (Fin (d + 1))) embI (fun _ => rfl) h1
        have hUm : IsBasis A Um := ⟨by rw [Finset.card_map, hUI.1], hUm_li⟩
        have hu_sol := eq_basicSol_of_forall_eq A b Um hUm fun i hi => by
          rcases Finset.mem_map.mp hi with ⟨r, hrU, rfl⟩
          exact (Finset.mem_filter.mp (hUI_sub hrU)).2
        obtain ⟨_, _, _, _, _, _, _, hbnd_u, _⟩ := basicSol_bitSize_bound A b Um hUm
        have hbnd_uj := hbnd_u j
        rw [← hu_sol] at hbnd_uj
        rcases hcdir with rfl | rfl
        · have h1 := (abs_le.mp hbnd_uj).1; have h2 : u j ≤ x j := by simpa using hu_le
          have h3 : -((2 : ℚ) ^ sysBitSize A b) ≤ x j := by linarith
          simpa using h3
        · have h1 := (abs_le.mp hbnd_uj).2; have h2 : -u j ≤ -x j := by simpa using hu_le
          have h3 : -((2 : ℚ) ^ sysBitSize A b) ≤ -x j := by linarith
          simpa using h3
      have hpos : -((2 : ℚ) ^ sysBitSize A b) ≤ x j := by
        simpa using hdir_bnd (Pi.single j 1) (Or.inl rfl)
      have hneg : x j ≤ (2 : ℚ) ^ sysBitSize A b := by
        have := hdir_bnd (-Pi.single j 1) (Or.inr rfl)
        simpa using this
      exact abs_le.mpr ⟨hpos, hneg⟩
    have hsq_x : sqNorm x ≤ (d : ℚ) * (2 : ℚ) ^ (2 * sysBitSize A b) := by
      have hterm : ∀ j : Fin d, x j * x j ≤ (2 : ℚ) ^ (2 * sysBitSize A b) := fun j => by
        rw [← sq, ← sq_abs (x j), show (2 : ℚ) ^ (2 * sysBitSize A b) =
          ((2 : ℚ) ^ sysBitSize A b) ^ 2 by rw [mul_comm, pow_mul]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_bnd j) 2
      calc sqNorm x = ∑ j : Fin d, x j * x j := rfl
        _ ≤ ∑ _j : Fin d, (2 : ℚ) ^ (2 * sysBitSize A b) := Finset.sum_le_sum fun j _ => hterm j
        _ = (d : ℚ) * (2 : ℚ) ^ (2 * sysBitSize A b) := by simp [Finset.sum_const, nsmul_eq_mul]
    have htri := sqNorm_add_le x (-o)
    rw [← sub_eq_add_neg, show sqNorm (-o) = sqNorm o by unfold sqNorm; simp] at htri
    change sqNorm (x - o) ≤ M1
    dsimp only [M1, alg50M1]; linarith
  have hM1_all : ∀ (k : ℕ) (hk : k ≤ m), d + 1 ≤ k →
      ∀ x ∈ polyhedron (Apref k hk) (bpref k hk), sqDist x o ≤ M1 := fun k hk hdk x hx =>
    hM1_I x fun i hi => by
      have hi_L0 : i ∈ L0 := (Finset.mem_sort _).mpr hi
      obtain ⟨r, hr_len, hr_eq⟩ := List.mem_iff_getElem.mp hi_L0
      have hr_lt_k : r < k := by rw [hL0_len] at hr_len; omega
      have hmem := hx ⟨r, hr_lt_k⟩
      have he_r : e ⟨r, by omega⟩ = i := by
        change L[r]'(by omega) = i
        rw [List.getElem_append_left hr_len]; exact hr_eq
      change A (e ⟨r, by omega⟩) ⬝ᵥ x ≤ b (e ⟨r, by omega⟩) at hmem
      rwa [he_r] at hmem
  have he_init_I : ∀ r : Fin (d + 1), e ⟨r.1, by omega⟩ ∈ I := fun r => by
    change L[r.1]'(by omega) ∈ I
    have hr0 : r.1 < L0.length := by rw [hL0_len]; exact r.2
    rw [List.getElem_append_left hr0]
    exact (Finset.mem_sort _).mp (List.getElem_mem hr0)
  have he_tail_notI : ∀ s (hs : d + 1 + s < m),
      e ⟨d + 1 + s, hs⟩ ∉ I ∧ L1.idxOf (e ⟨d + 1 + s, hs⟩) = s := fun s hs => by
    have hs1 : s < L1.length := by rw [hL1_len]; omega
    have hge : L0.length ≤ d + 1 + s := by rw [hL0_len]; omega
    have heq : e ⟨d + 1 + s, hs⟩ = L1[s]'hs1 := by
      change L[d + 1 + s]'(by omega) = L1[s]'hs1
      rw [List.getElem_append_right hge]
      simp [hL0_len]
    have hmem : L1[s]'hs1 ∈ Finset.univ \ I := (Finset.mem_sort _).mp (List.getElem_mem hs1)
    refine ⟨by rw [heq]; exact (Finset.mem_sdiff.mp hmem).2, ?_⟩
    rw [heq]
    have hL1_nd : L1.Nodup := (Finset.univ \ I).sort_nodup (fun a b : Fin m => a ≤ b)
    exact list_idxOf_getElem L1 hL1_nd s hs1
  have hstep_rec : ∀ (s : ℕ) (hs : d + 1 + s ≤ m),
      let a_s : Fin (d + 1 + s) → ℚ := fun r => a (e ⟨r.1, by omega⟩)
      let Q_s := rockPolyhedron (Apref (d + 1 + s) hs) a_s (bpref (d + 1 + s) hs)
      IsBoundedPoly Q_s ∧
      IsSimpleHSystem (rockMatrix (Apref (d + 1 + s) hs) a_s) (rockRhs (bpref (d + 1 + s) hs)) ∧
      Fin.snoc o 1 ∈ Q_s.extremePoints ℚ ∧
      (∀ v ∈ Q_s.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
      (∀ v ∈ Q_s.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1)) ∧
      (∀ v ∈ Q_s.extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_s v (Fin.snoc o 1) p ∧ p.length - 1 ≤ s) ∧
      (∀ r : Fin (d + 1 + s),
        0 < a_s r ∧ a_s r ≤ bpref (d + 1 + s) hs r - (Apref (d + 1 + s) hs r) ⬝ᵥ o) := by
    intro s
    induction s with
    | zero =>
      intro hs0
      have ha0_eq : (fun r : Fin (d + 1 + 0) => a (e ⟨r.1, by omega⟩)) =
          fun r => bpref (d + 1 + 0) hs0 r - Apref (d + 1 + 0) hs0 r ⬝ᵥ o := funext fun r => by
        dsimp only [a]
        rw [alg50_eq_of_pos hd hm_pos]
        dsimp only
        exact my_if_pos (he_init_I ⟨r.1, r.2⟩)
      rw [ha0_eq]
      have hbnd0 : IsBoundedPoly (polyhedron (Apref (d + 1 + 0) hs0) (bpref (d + 1 + 0) hs0)) := by
        rcases hbnd_I with ⟨RI, hRI⟩
        refine ⟨RI, fun x hx => hRI x fun i hi => ?_⟩
        obtain ⟨r, hr_len, hr_eq⟩ :=
          List.mem_iff_getElem.mp ((Finset.mem_sort (fun a b : Fin m => a ≤ b)).mpr hi)
        have hr_d : r < d + 1 := by rw [hL0_len] at hr_len; omega
        have hmem := hx ⟨r, hr_d⟩
        have he_r : e ⟨r, by omega⟩ = i := by
          change L[r]'(by omega) = i
          rw [List.getElem_append_left hr_len]; exact hr_eq
        change A (e ⟨r, by omega⟩) ⬝ᵥ x ≤ b (e ⟨r, by omega⟩) at hmem
        rwa [he_r] at hmem
      have ho0 : ∀ i : Fin (d + 1 + 0), Apref (d + 1 + 0) hs0 i ⬝ᵥ o < bpref (d + 1 + 0) hs0 i :=
        fun i => ho_strict (e ⟨i.1, by omega⟩)
      obtain ⟨hbnd_q0, hsimp_q0, htop_q0, hv_dich, hwalk_q0⟩ := simplex_base_rock hd _ _ o ho0 hbnd0
      refine ⟨hbnd_q0, hsimp_q0, htop_q0, fun v hv hne => by rw [hv_dich v hv hne]; exact one_pos,
        fun v hv hz_ne => by
          have : v = Fin.snoc o 1 := by by_contra hne; exact hz_ne (hv_dich v hv hne)
          rw [this]; exact mem_sqBall_self (hμ_at_pos 0) _,
        hwalk_q0, fun r => ⟨sub_pos.mpr (ho0 r), le_refl _⟩⟩
    | succ s ih =>
      intro hs1
      obtain ⟨hbnd_s, hsimp_s, htop_s, hz_s, hconc_s, hwalk_s, ha_bnd_s⟩ := ih (by omega)
      let k := d + 1 + s
      have hk_le : k ≤ m := by omega
      let a_s : Fin k → ℚ := fun r => a (e ⟨r.1, by omega⟩)
      let row := A' ⟨k, hs1⟩
      let rhs := b' ⟨k, hs1⟩
      let μ_step : ℚ := 4 * (d : ℚ) * μ_at s
      have hμ_step_pos : 0 < μ_step := mul_pos (by positivity) (hμ_at_pos s)
      have hμ_step_le_top : μ_step ≤ μ_top :=
        le_trans (hstep_sched s) (hμ_at_le_top (s + 1) (by omega))
      have hμ_4d : μ_step ≤ 1 / (4 * (d : ℚ)) := le_trans hμ_step_le_top hμ_top_4d
      have hslack : 0 < rhs - row ⬝ᵥ o := sub_pos.mpr (ho_strict (e ⟨k, hs1⟩))
      have hμ_2d : μ_step < 2 * (d : ℚ) * (rhs - row ⬝ᵥ o) / (l1Norm row + (rhs - row ⬝ᵥ o)) :=
        lt_of_le_of_lt hμ_step_le_top (hμ_top_2d (e ⟨k, hs1⟩))
      have hC_step : (7 * (1 + M1) ^ 2 * sqNorm row / δ_gap ^ 2 + 1) * μ_step ^ 2 ≤
          μ_at (s + 1) ^ 2 :=
        hC_sched s (e ⟨k, hs1⟩)
      have hApref_eq : Apref (d + 1 + (s + 1)) hs1 =
          Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (Apref k hk_le) row) :=
        Matrix.ext (Fin.lastCases
          (fun j => (congrFun (Fin.snoc_last (α := fun _ => Fin d → ℚ) row (Apref k hk_le)) j).symm)
          (fun r j => (congrFun (Fin.snoc_castSucc (α := fun _ => Fin d → ℚ) row (Apref k hk_le) r) j).symm))
      have hbpref_eq : bpref (d + 1 + (s + 1)) hs1 = Fin.snoc (bpref k hk_le) rhs :=
        funext (Fin.lastCases (by simp [bpref, rhs, k]) (fun r => by simp [bpref, k]))
      let fEmb : Fin k ↪ Fin m :=
        ⟨fun r => e ⟨r.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (e.injective h))⟩
      have hδ_k : ∀ u ∈ (polyhedron (Apref k hk_le) (bpref k hk_le)).extremePoints ℚ,
          rhs < row ⬝ᵥ u → rhs + δ_gap ≤ row ⬝ᵥ u := fun u hu hlt => hδ_gap fEmb u hu (e ⟨k, hs1⟩)
        (fun r hre => by have := congrArg Fin.val (e.injective hre); simp at this; omega) hlt
      have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      have hres := rockExtension_insert_row hd (Apref k hk_le) a_s (bpref k hk_le) row rhs o μ_step M1 δ_gap
        (μ_at (s + 1)) s hbnd_s hsimp_s htop_s hz_s (fun v hv hzn => by
          rw [show μ_step / (4 * (d : ℚ)) = μ_at s by dsimp only [μ_step]; field_simp [ne_of_gt hd_pos]]
          exact hconc_s v hv hzn)
        hwalk_s (by rw [← hApref_eq, ← hbpref_eq]; exact hnd_pref (d + 1 + (s + 1)) hs1)
        hslack hμ_step_pos hμ_4d hμ_2d (hM1_all k hk_le (by omega)) hdel_pos hδ_k
        (hμ_at_pos (s + 1)) hC_step
      have ha_next_eq : (fun r : Fin (d + 1 + (s + 1)) => a (e ⟨r.1, by omega⟩)) =
          Fin.snoc a_s (aHatRow row (rhs - row ⬝ᵥ o) μ_step) := funext (Fin.lastCases (by
        obtain ⟨hnotI, hidx⟩ := he_tail_notI s hs1
        have hlt_fin : (Fin.last ((d + 1).add s)).1 < m := by
          rw [Fin.val_last]
          exact Nat.lt_of_succ_le (le_trans (le_of_eq (Nat.add_assoc (d + 1) s 1)) hs1)
        have heq_fin : e ⟨(Fin.last ((d + 1).add s)).1, hlt_fin⟩ = e ⟨d + 1 + s, hs1⟩ :=
          congrArg e (Fin.ext (Fin.val_last ((d + 1).add s)))
        dsimp only [a]
        rw [Fin.snoc_last, alg50_eq_of_pos hd hm_pos]
        dsimp only
        rw [heq_fin, my_if_neg hnotI, hidx]
        rfl) (fun r => by
        rw [Fin.snoc_castSucc]; rfl))
      have ha_ball := rockRow_ball_lt hd o row (rhs - row ⬝ᵥ o) μ_step hslack hμ_step_pos hμ_4d hμ_2d
      rw [ha_next_eq]
      refine ⟨by simpa only [← hApref_eq, ← hbpref_eq] using hres.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.2.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.2.2.2,
        Fin.lastCases (by
          rw [Fin.snoc_last]
          change 0 < aHatRow row (rhs - row ⬝ᵥ o) μ_step ∧
            aHatRow row (rhs - row ⬝ᵥ o) μ_step ≤ rhs - row ⬝ᵥ o
          exact ⟨ha_ball.1, ha_ball.2.1.le⟩)
        (fun r => by
          rw [Fin.snoc_castSucc]
          change 0 < a_s r ∧ a_s r ≤ bpref (d + 1 + s) hk_le r - (Apref (d + 1 + s) hk_le r) ⬝ᵥ o
          exact ha_bnd_s r)⟩
  have hs_m : d + 1 + (m - (d + 1)) ≤ m := by omega
  obtain ⟨hbnd_m, hsimp_m, htop_m, hz_m, hconc_m, hwalk_m, ha_bnd_m⟩ := hstep_rec (m - (d + 1)) hs_m
  let ef : Fin (d + 1 + (m - (d + 1))) ≃ Fin m := (finCongr (by omega)).trans e
  have ha_ef : (fun r => a (ef r)) = fun r => a (e ⟨r.1, by omega⟩) := rfl
  have hA_ef : (Matrix.of fun r => A (ef r)) = Apref (d + 1 + (m - (d + 1))) hs_m := rfl
  have hb_ef : (fun r => b (ef r)) = bpref (d + 1 + (m - (d + 1))) hs_m := rfl
  have hQ_eq_raw : rockPolyhedron A a b =
      rockPolyhedron (Apref (d + 1 + (m - (d + 1))) hs_m)
        (fun r => a (e ⟨r.1, by omega⟩)) (bpref (d + 1 + (m - (d + 1))) hs_m) := by
    rw [← rockPolyhedron_reindex ef A a b, hA_ef, ha_ef, hb_ef]
  have hsimp_full : IsSimpleHSystem (rockMatrix A a) (rockRhs b) :=
    isSimpleHSystem_rock_reindex ef A a b (by rwa [hA_ef, ha_ef, hb_ef])
  have hstrict_rock : ∀ r : Fin (m + 1), rockMatrix A a r ⬝ᵥ Fin.snoc o (1 / 2) < rockRhs b r :=
    Fin.lastCases
      (by rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add]
          simp only [rockRhs, Fin.snoc_last]; norm_num)
      fun i => by
        rw [rockMatrix_castSucc, dotProduct_snoc]; simp only [rockRhs, Fin.snoc_castSucc]
        have ha_i := ha_bnd_m (ef.symm i)
        have hAi : Apref (d + 1 + (m - (d + 1))) hs_m (ef.symm i) = A i := by
          rw [← hA_ef]; change A (ef (ef.symm i)) = A i; rw [ef.apply_symm_apply]
        have hbi : bpref (d + 1 + (m - (d + 1))) hs_m (ef.symm i) = b i := by
          rw [← hb_ef]; change b (ef (ef.symm i)) = b i; rw [ef.apply_symm_apply]
        rw [hAi, hbi] at ha_i
        have haeq : a (e ⟨(ef.symm i).1, by omega⟩) = a i := by
          change a (ef (ef.symm i)) = a i; rw [ef.apply_symm_apply]
        rcases ha_i with ⟨ha1, ha2⟩
        dsimp only at ha1 ha2
        rw [haeq] at ha1 ha2
        linarith [ho_strict i, ha1, ha2]
  obtain ⟨r_rock, hr_rock_pos, hball_rock⟩ :=
    sqBall_subset_polyhedron_of_strict (rockMatrix A a) (rockRhs b) (Fin.snoc o (1 / 2)) hstrict_rock
  have hbnd_full : IsBoundedPoly (rockPolyhedron A a b) := by rw [hQ_eq_raw]; exact hbnd_m
  have hsimp_poly : IsSimplePolytope (rockPolyhedron A a b) :=
    @isSimplePolytope_of_simpleHSystem (m + 1) (d + 1) (by omega) (rockMatrix A a) (rockRhs b)
      ⟨_, r_rock, hr_rock_pos, hball_rock⟩ hbnd_full hsimp_full
  have hconc_full : IsEpsConcentratedSq A b a ϵ o 1 :=
    ⟨hϵ, one_pos, hball, hQ_eq_raw ▸ htop_m, fun v hv hne => hz_m v (hQ_eq_raw ▸ hv) hne,
      fun v hv hzn => lt_of_lt_of_le (hconc_m v (hQ_eq_raw ▸ hv) hzn) (show μ_at (m - (d + 1)) ^ 2 ≤ ϵ ^ 2 by
        rw [sq, sq]; exact mul_self_le_mul_self (hμ_at_pos _).le
          (le_trans (hμ_at_le_top _ (by omega)) hμ_top_eps))⟩
  have hdiam : PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) := by
    have h1 := polyDiamLe_z0_to_top hbnd_full hsimp_full (top := Fin.snoc o 1) (L := m - (d + 1))
      fun v hv hzn => by
        obtain ⟨p, hp, hlen⟩ := hwalk_m v (hQ_eq_raw ▸ hv) hzn; exact ⟨p, hQ_eq_raw.symm ▸ hp, hlen⟩
    rwa [show 2 * (m - (d + 1) + 1) = 2 * (m - d) by omega] at h1
  have hpos_a : ∀ i : Fin m, 0 < a i := fun i => by
    have ha_i := (ha_bnd_m (ef.symm i)).1
    have haeq : a (e ⟨(ef.symm i).1, by omega⟩) = a i := by
      change a (ef (ef.symm i)) = a i; rw [ef.apply_symm_apply]
    dsimp only at ha_i; rwa [haeq] at ha_i
  have hwalk_full : ∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ m - (d + 1) := fun v hv hzn => by
    obtain ⟨p, hp, hlen⟩ := hwalk_m v (hQ_eq_raw ▸ hv) hzn; exact ⟨p, hQ_eq_raw.symm ▸ hp, hlen⟩
  exact ⟨hsimp_poly, hconc_full, hdiam, hbit_bnd, hop_bnd, hbnd_full, hsimp_full, hpos_a, hwalk_full⟩

/-- **Theorem 4.1 (Computable Rational Rock Extension with `O(⟨A, b⟩^2)` Bit-Size):**
Given simplex-containing non-degenerate `(A, b)` (`1 ≤ d`, `I.card = d + 1`), interior
point `o`, and `0 < ϵ` (`sqBall ϵ o ⊆ P`), `alg50` produces a simple `ϵ`-concentrated rock
extension of diameter `≤ 2 * (m - d)` and slope bit-size
`≤ 900 * (sysBitSize A b + vecBitSize o + ratBitSize ϵ + 1) ^ 2` in `alg50OpCount m d` ops. -/
theorem theorem4_1 {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (I : Finset (Fin m)) (hI_card : I.card = d + 1)
    (hbnd_I : IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i})
    (o : Fin d → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b) :
    let a := alg50 hd A b I o ϵ
    IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
    PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) ∧
    (∀ i : Fin m, ratBitSize (a i) ≤ 900 * (sysBitSize A b + vecBitSize o + ratBitSize ϵ + 1) ^ 2) ∧
    alg50OpCount m d ≤ 20 * (sysBitSize A b + 1) ^ 2 := by
  have h := theorem4_1_core hd A b hnd I hI_card hbnd_I o ϵ hϵ hball
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Structural witnesses for `alg50`: boundedness, simple H-system, `0 < a i`, and
`z`-increasing walks of length `≤ m - (d + 1)` from non-base vertices to `Fin.snoc o 1`. -/
theorem theorem4_1_witness {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (I : Finset (Fin m)) (hI_card : I.card = d + 1)
    (hbnd_I : IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i})
    (o : Fin d → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b) :
    let a := alg50 hd A b I o ϵ
    IsBoundedPoly (rockPolyhedron A a b) ∧ IsSimpleHSystem (rockMatrix A a) (rockRhs b) ∧
    (∀ i : Fin m, 0 < a i) ∧
    (∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ m - (d + 1)) := by
  have h := theorem4_1_core hd A b hnd I hI_card hbnd_I o ϵ hϵ hball
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end Alg50Section


/-! ## Section 5A: Algorithm 5.0 Interior Sign Fix and Simplex Inequality Counterexample -/

section Sec5Part1

-- Extracts the ordered endpoints of a 2-element Finset.
private theorem orderIsoOfFin_pair {m : ℕ} (S : Finset (Fin m)) (x y : Fin m) (hS : S = {x, y})
    (hxy : x < y) (hcard : S.card = 2) :
    (S.orderIsoOfFin hcard 0).1 = x ∧ (S.orderIsoOfFin hcard 1).1 = y := by
  let e := S.orderIsoOfFin hcard
  have hlt : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hm0 : (e 0).1 = x ∨ (e 0).1 = y := by simpa [hS] using (e 0).2
  have hm1 : (e 1).1 = x ∨ (e 1).1 = y := by simpa [hS] using (e 1).2
  rcases hm0 with h0x | h0y <;> rcases hm1 with h1x | h1y
  · exact absurd (h0x.trans h1x.symm) (Fin.lt_def.mpr hlt |>.ne)
  · exact ⟨h0x, h1y⟩
  · exact absurd hlt (not_lt.mpr (by rw [h0y, h1x]; exact hxy.le))
  · exact absurd (h0y.trans h1y.symm) (Fin.lt_def.mpr hlt |>.ne)

-- Negation preserves rational bit-size.
private theorem ratBitSize_neg (r : ℚ) : ratBitSize (-r) = ratBitSize r := by
  simp only [ratBitSize, intBitSize]
  rw [show (-r).num = -r.num from rfl, show (-r).den = r.den from rfl, Int.natAbs_neg]

-- Negating both system matrix and RHS preserves `sysBitSize`.
private theorem sysBitSize_neg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    sysBitSize (-A) (-b) = sysBitSize A b := by
  dsimp only [sysBitSize, ineqBitSize, vecBitSize]
  simp only [Pi.neg_apply, Matrix.neg_apply, ratBitSize_neg]

-- Negating row normals preserves `IsBasis`.
private theorem isBasis_neg {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {U : Finset (Fin m)}
    (hU : IsBasis A U) : IsBasis (-A) U := by
  refine ⟨hU.1, Fintype.linearIndependent_iff.mpr fun g hg i => ?_⟩
  refine Fintype.linearIndependent_iff.mp hU.2 g ?_ i
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) hg
  change -(g u • A u.1) = g u • -(A u.1)
  exact (smul_neg (g u) (A u.1)).symm

/-- Symmetric strict slack bit-size bound for feasible basic solutions:
if `A i ⬝ᵥ basicSol A b U hU < b i`, then `A i ⬝ᵥ basicSol A b U hU + 2^(-(2 * sysBitSize A b)) ≤ b i`. -/
theorem basicSol_slack_bitSize_bound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) (i : Fin m)
    (hlt : A i ⬝ᵥ basicSol A b U hU < b i) :
    A i ⬝ᵥ basicSol A b U hU + (2 : ℚ) ^ (-(2 * (sysBitSize A b : ℤ))) ≤ b i := by
  have hUn := isBasis_neg hU
  have hneg_dot : ∀ (j : Fin m) (x : Fin d → ℚ), (-A) j ⬝ᵥ x = -(A j ⬝ᵥ x) := fun j x => by
    dsimp only [dotProduct, Matrix.neg_apply]; rw [← Finset.sum_neg_distrib]; simp [neg_mul]
  have hsol_neg : basicSol (-A) (-b) U hUn = basicSol A b U hU := by
    refine (eq_basicSol_of_forall_eq (-A) (-b) U hUn fun j hj => ?_).symm
    rw [hneg_dot, basicSol_eq_on A b U hU j hj]; rfl
  have hgt : (-b) i < (-A) i ⬝ᵥ basicSol (-A) (-b) U hUn := by
    rw [hsol_neg, hneg_dot]; change -b i < -(A i ⬝ᵥ basicSol A b U hU); linarith
  have hgap := basicSol_deltaGap_bitSize_bound (-A) (-b) U hUn i hgt
  rw [hsol_neg, sysBitSize_neg, hneg_dot] at hgap
  change -b i + (2 : ℚ) ^ (-(2 * (sysBitSize A b : ℤ))) ≤ -(A i ⬝ᵥ basicSol A b U hU) at hgap
  linarith

/-- **Algorithm 5.0 Interior-Point Sign Witness:** Given a basis `U` with feasible vertex
`v = basicSol A b U hU` of a non-degenerate system `(A, b)` (`1 ≤ d`), moving along
`w = -(basisMatrix A U hU.1)⁻¹ *ᵥ 1` by `t = 2 ^ (-(7 * sysBitSize A b + 4))` yields a
strictly interior point `o = v + t • w` with `sqBall ϵ o ⊆ polyhedron A b` and polynomial
bit-size. Conversely, for any `t > 0`, moving along the negated direction
`+(basisMatrix A U hU.1)⁻¹ *ᵥ 1` immediately exits `polyhedron A b` on every row of `U`. -/
theorem alg50_interior_sign_witness {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (hnd : IsNonDegenerateSystem A b) (U : Finset (Fin m)) (hU : IsBasis A U)
    (hv : basicSol A b U hU ∈ polyhedron A b) :
    let v := basicSol A b U hU
    let w : Fin d → ℚ := -((basisMatrix A U hU.1)⁻¹ *ᵥ fun _ => (1 : ℚ))
    let wBad : Fin d → ℚ := (basisMatrix A U hU.1)⁻¹ *ᵥ fun _ => (1 : ℚ)
    let φ := sysBitSize A b
    let t : ℚ := (2 : ℚ) ^ (-(7 * (φ : ℤ) + 4))
    let o : Fin d → ℚ := v + t • w
    let ϵ : ℚ := (2 : ℚ) ^ (-(10 * (φ : ℤ) + 6))
    0 < ϵ ∧ sqBall ϵ o ⊆ polyhedron A b ∧ (∀ i : Fin m, A i ⬝ᵥ o < b i) ∧
    vecBitSize o ≤ 22 * φ ^ 2 + 14 * φ ∧ ratBitSize ϵ ≤ 20 * φ + 15 ∧
    ∀ s : ℚ, 0 < s → v + s • wBad ∉ polyhedron A b := by
  intro v w wBad φ t o ϵ
  have hdet_u : IsUnit (basisMatrix A U hU.1).det :=
    isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  let eU := U.orderIsoOfFin hU.1
  have hw_dot : ∀ i ∈ U, A i ⬝ᵥ w = -1 := fun i hi => by
    let r := eU.symm ⟨i, hi⟩
    have hmul : basisMatrix A U hU.1 *ᵥ w = fun _ => (-1 : ℚ) := by
      dsimp only [w]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mulVec]
      rfl
    have hr := congrFun hmul r
    have hir : (eU r).1 = i := congrArg Subtype.val (eU.apply_symm_apply ⟨i, hi⟩)
    have hrow : basisMatrix A U hU.1 r = A i := by rw [basisMatrix_row, hir]
    change basisMatrix A U hU.1 r ⬝ᵥ w = -1 at hr
    rwa [hrow] at hr
  have hw_sol : w = basicSol A (fun _ => (-1 : ℚ)) U hU :=
    eq_basicSol_of_forall_eq A (fun _ => -1) U hU hw_dot
  have hsys_neg1 : sysBitSize A (fun _ => (-1 : ℚ)) ≤ 3 * φ := by
    have hr1 : ratBitSize (-1 : ℚ) = 2 := by
      have h1 : (-1 : ℚ) = ((-1 : ℤ) : ℚ) := rfl
      rw [h1, ratBitSize_intCast]; decide
    have hrow : ∀ i : Fin m, ineqBitSize (A i) (-1) ≤ ineqBitSize (A i) (b i) + 2 := fun i => by
      dsimp only [ineqBitSize]; have h1 := one_le_ratBitSize (b i); omega
    have hsum : ∑ i : Fin m, ineqBitSize (A i) (-1) ≤
        ∑ i : Fin m, (ineqBitSize (A i) (b i) + 2) :=
      Finset.sum_le_sum fun i _ => hrow i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hmf := (dim_le_sysBitSize A b).1
    dsimp only [φ, sysBitSize] at hmf ⊢; omega
  obtain ⟨_, _, _, _, _, _, hw_rat, hw_abs, _⟩ := basicSol_bitSize_bound A (fun _ => -1) U hU
  rw [← hw_sol] at hw_rat hw_abs
  have hw_abs' : ∀ j : Fin d, |w j| ≤ (2 : ℚ) ^ (3 * φ) := fun j =>
    le_trans (hw_abs j) (pow_le_pow_right₀ (by decide) hsys_neg1)
  have ht_pos : 0 < t := zpow_pos (by norm_num) _
  have hϵ_pos : 0 < ϵ := zpow_pos (by norm_num) _
  have hslack_o : ∀ i : Fin m, (2 : ℚ) ^ (-(7 * (φ : ℤ) + 5)) ≤ b i - A i ⬝ᵥ o := fun i => by
    by_cases hiU : i ∈ U
    · have hdot_o : A i ⬝ᵥ o = b i - t := by
        dsimp only [o]
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, basicSol_eq_on A b U hU i hiU, hw_dot i hiU]
        ring
      rw [hdot_o, show b i - (b i - t) = t by ring]
      dsimp only [t]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · have hvi_lt : A i ⬝ᵥ v < b i := lt_of_le_of_ne (hv i) (hnd.2.2 U hU i hiU)
      have hgap := basicSol_slack_bitSize_bound A b U hU i hvi_lt
      have hl1_le : l1Norm (A i) ≤ (2 : ℚ) ^ φ := by
        have hv_le : vecBitSize (A i) ≤ φ :=
          le_trans (by dsimp only [ineqBitSize]; omega) (ineqBitSize_le_sysBitSize A b i)
        exact le_trans (le_trans (le_abs_self _) (abs_le_pow_of_ratPowBound (ratPowBound_l1Norm_vecBit (A i))))
          (pow_le_pow_right₀ (by decide) hv_le)
      have hAw : |A i ⬝ᵥ w| ≤ (2 : ℚ) ^ (4 * φ) := by
        have h1 : |A i ⬝ᵥ w| ≤ ∑ j : Fin d, |A i j| * |w j| := by
          dsimp only [dotProduct]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
        have h2 : ∑ j : Fin d, |A i j| * |w j| ≤ ∑ j : Fin d, |A i j| * (2 : ℚ) ^ (3 * φ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw_abs' j) (abs_nonneg _)
        rw [← Finset.sum_mul] at h2
        have h3 : l1Norm (A i) * (2 : ℚ) ^ (3 * φ) ≤ (2 : ℚ) ^ φ * (2 : ℚ) ^ (3 * φ) :=
          mul_le_mul_of_nonneg_right hl1_le (by positivity)
        rw [← pow_add, show φ + 3 * φ = 4 * φ by omega] at h3
        exact le_trans h1 (le_trans h2 h3)
      have htAw : |t * (A i ⬝ᵥ w)| ≤ (2 : ℚ) ^ (-(3 * (φ : ℤ) + 4)) := by
        rw [abs_mul, abs_of_pos ht_pos]
        calc t * |A i ⬝ᵥ w|
            ≤ (2 : ℚ) ^ (-(7 * (φ : ℤ) + 4)) * (2 : ℚ) ^ (4 * φ) :=
              mul_le_mul_of_nonneg_left hAw ht_pos.le
          _ = (2 : ℚ) ^ (-(7 * (φ : ℤ) + 4) + ((4 * φ : ℕ) : ℤ)) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          _ = (2 : ℚ) ^ (-(3 * (φ : ℤ) + 4)) := by
              congr 1; push_cast; omega
      have hhalf_gap : (2 : ℚ) ^ (-(3 * (φ : ℤ) + 4)) ≤ (2 : ℚ) ^ (-(2 * (φ : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h75 : (2 : ℚ) ^ (-(7 * (φ : ℤ) + 5)) ≤ (2 : ℚ) ^ (-(2 * (φ : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2sum : (2 : ℚ) ^ (-(2 * (φ : ℤ) + 1)) + (2 : ℚ) ^ (-(2 * (φ : ℤ) + 1)) =
          (2 : ℚ) ^ (-(2 * (φ : ℤ))) := by
        rw [show -(2 * (φ : ℤ)) = -(2 * (φ : ℤ) + 1) + 1 by omega, zpow_add₀ (by norm_num)]; ring
      have hAw_le := (abs_le.mp htAw).2
      dsimp only [o]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [hgap, hhalf_gap, h75, h2sum]
  have ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i := fun i => by
    have h1 := hslack_o i
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(7 * (φ : ℤ) + 5)) := zpow_pos (by norm_num) _
    linarith
  have hball : sqBall ϵ o ⊆ polyhedron A b := fun x hx i => by
    have hcs := dotProduct_sq_le_sqNorm_mul (A i) (x - o)
    have hsqA : sqNorm (A i) ≤ (2 : ℚ) ^ (2 * φ) := by
      have hv_le : vecBitSize (A i) ≤ φ :=
        le_trans (by dsimp only [ineqBitSize]; omega) (ineqBitSize_le_sysBitSize A b i)
      have hrb := ratPowBound_mono (Nat.mul_le_mul_left 2 hv_le) (ratPowBound_sqNorm_vecBit (A i))
      exact le_trans (le_abs_self _) (abs_le_pow_of_ratPowBound hrb)
    have hsqd : sqNorm (x - o) < ϵ ^ 2 := hx
    have hprod_lt : sqNorm (A i) * sqNorm (x - o) ≤ ((2 : ℚ) ^ φ * ϵ) ^ 2 := by
      have hmul : sqNorm (A i) * sqNorm (x - o) ≤ (2 : ℚ) ^ (2 * φ) * ϵ ^ 2 :=
        mul_le_mul hsqA hsqd.le (sqDist_nonneg x o) (by positivity)
      simpa [mul_pow, show ((2 : ℚ) ^ φ) ^ 2 = (2 : ℚ) ^ (2 * φ) by rw [← pow_mul, mul_comm]] using hmul
    have hdot_abs : |A i ⬝ᵥ (x - o)| ≤ (2 : ℚ) ^ φ * ϵ := by
      by_contra hlt
      have hgt := not_le.mp hlt
      have h2 : ((2 : ℚ) ^ φ * ϵ) ^ 2 < (A i ⬝ᵥ (x - o)) ^ 2 := by
        have hlt_sq := mul_self_lt_mul_self (by positivity) hgt
        rw [← sq, ← sq, sq_abs] at hlt_sq
        exact hlt_sq
      linarith [hcs, hprod_lt, h2]
    have hpow_eps : (2 : ℚ) ^ φ * ϵ ≤ (2 : ℚ) ^ (-(7 * (φ : ℤ) + 5)) := by
      dsimp only [ϵ]
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hdot_lt : A i ⬝ᵥ (x - o) ≤ b i - A i ⬝ᵥ o :=
      le_trans (le_trans (le_abs_self _) (le_trans hdot_abs hpow_eps)) (hslack_o i)
    change A i ⬝ᵥ x ≤ b i
    rw [dotProduct_sub] at hdot_lt
    linarith
  have ho_bit : vecBitSize o ≤ 22 * φ ^ 2 + 14 * φ := by
    have hφ_sq : φ ≤ φ ^ 2 := by rw [sq]; exact Nat.le_mul_self φ
    obtain ⟨_, _, _, _, _, _, hv_rat, _, _⟩ := basicSol_bitSize_bound A b U hU
    have ht_rat : RatPowBound t (7 * φ + 4) := ratPowBound_inv_two_pow _
    have ho_rat : ∀ j : Fin d, RatPowBound (o j) (11 * φ + 5) := fun j => by
      have hwj := ratPowBound_mono hsys_neg1 (hw_rat j)
      have htw := ratPowBound_mul ht_rat hwj
      exact ratPowBound_mono (by omega) (ratPowBound_add (hv_rat j) htw)
    have hsum : ∑ j : Fin d, ratBitSize (o j) ≤ d * (22 * φ + 13) := by
      calc ∑ j : Fin d, ratBitSize (o j)
          ≤ ∑ _j : Fin d, (22 * φ + 13) := Finset.sum_le_sum fun j _ =>
            le_trans (ratBitSize_le_of_ratPowBound (ho_rat j)) (by omega)
        _ = d * (22 * φ + 13) := by simp [Finset.sum_const]
    have hd_le : d ≤ φ := (dim_le_sysBitSize A b).2
    have hdm : d * (22 * φ + 13) ≤ φ * (22 * φ + 13) := Nat.mul_le_mul_right _ hd_le
    have hprod : φ * (22 * φ + 13) = 22 * φ ^ 2 + 13 * φ := by ring
    dsimp only [vecBitSize]
    omega
  have hϵ_bit : ratBitSize ϵ ≤ 20 * φ + 15 := by
    have h1 := ratBitSize_le_of_ratPowBound (ratPowBound_inv_two_pow (10 * φ + 6))
    have hcast : -(10 * (φ : ℤ) + 6) = -((10 * φ + 6 : ℕ) : ℤ) := by push_cast; ring
    dsimp only [ϵ]
    rw [hcast]
    omega
  refine ⟨hϵ_pos, hball, ho_strict, ho_bit, hϵ_bit, fun s hs hmem => ?_⟩
  let i0 := (eU ⟨0, hd⟩).1
  have hwBad_eq : wBad = -w := by dsimp only [wBad, w]; simp
  have h1 : A i0 ⬝ᵥ (v + s • wBad) = b i0 + s := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, basicSol_eq_on A b U hU i0 (eU ⟨0, hd⟩).2,
      hwBad_eq, dotProduct_neg, hw_dot i0 (eU ⟨0, hd⟩).2]
    ring
  have h2 := hmem i0
  change A i0 ⬝ᵥ (v + s • wBad) ≤ b i0 at h2
  linarith [hs, h1, h2]

/-- **Algorithm 5.0 Simplex-Inequality Sign & Naive-Offset Counterexample:**
1. *Universal sign obstruction:* Using the positive basis-row sum `αBad = (A_U)ᵀ *ᵥ 1` never yields
   a bounded cone slice `{x | (∀ i ∈ U, A i ⬝ᵥ x ≤ b i) ∧ αBad ⬝ᵥ x ≤ β}` for any `β : ℚ` when
   `1 ≤ d`.
2. *Naive redundant-offset degeneracy:* Even with the negated normal `α = -(A_Uᵀ *ᵥ 1)`, adding
   `α ⬝ᵥ x ≤ β` with a naive offset `β = 4` strictly greater than `max_{x ∈ P} (α ⬝ᵥ x)`
   can break `IsNonDegenerateSystem`, as witnessed by the concrete `4 × 2` system below. -/
theorem alg50_simplex_ineq_counterexample :
    (∀ {m d : ℕ}, 1 ≤ d → ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
      (U : Finset (Fin m)) (hU : IsBasis A U) (β : ℚ),
      let αBad : Fin d → ℚ := (basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ)
      ¬ IsBoundedPoly {x : Fin d → ℚ | (∀ i ∈ U, A i ⬝ᵥ x ≤ b i) ∧ αBad ⬝ᵥ x ≤ β}) ∧
    (∃ (A_ex : Matrix (Fin 4) (Fin 2) ℚ) (b_ex : Fin 4 → ℚ) (U_ex : Finset (Fin 4))
      (hU_ex : IsBasis A_ex U_ex) (β_ex : ℚ),
      let α_ex : Fin 2 → ℚ := -((basisMatrix A_ex U_ex hU_ex.1)ᵀ *ᵥ fun _ => (1 : ℚ))
      IsBoundedPoly (polyhedron A_ex b_ex) ∧ IsNonDegenerateSystem A_ex b_ex ∧
      (∀ x ∈ polyhedron A_ex b_ex, α_ex ⬝ᵥ x < β_ex) ∧
      ¬ IsNonDegenerateSystem (Matrix.of (Fin.snoc (α := fun _ => Fin 2 → ℚ) A_ex α_ex))
        (Fin.snoc b_ex β_ex)) := by
  refine ⟨fun {m d} hd A b U hU β => ?_, ?_⟩
  · intro αBad ⟨R, hR⟩
    let v := basicSol A b U hU
    let w : Fin d → ℚ := -((basisMatrix A U hU.1)⁻¹ *ᵥ fun _ => (1 : ℚ))
    have hdet_u : IsUnit (basisMatrix A U hU.1).det :=
      isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
    have hAw : ∀ r : Fin d, basisMatrix A U hU.1 r ⬝ᵥ w = -1 := fun r => by
      have hm : basisMatrix A U hU.1 *ᵥ w = fun _ => (-1 : ℚ) := by
        dsimp only [w]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mulVec]
        rfl
      exact congrFun hm r
    have hαw : αBad ⬝ᵥ w = -(d : ℚ) := by
      dsimp only [αBad]
      calc ((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ)) ⬝ᵥ w
          = ∑ j : Fin d, (∑ r : Fin d, basisMatrix A U hU.1 r j * 1) * w j := by
              dsimp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        _ = ∑ r : Fin d, basisMatrix A U hU.1 r ⬝ᵥ w := by
              simp_rw [mul_one, Finset.sum_mul]
              rw [Finset.sum_comm]
              rfl
        _ = ∑ _r : Fin d, (-1 : ℚ) := Finset.sum_congr rfl fun r _ => hAw r
        _ = -(d : ℚ) := by simp [Finset.sum_const]
    have hw_ne : w ≠ 0 := fun hz => by
      rw [hz, dotProduct_zero] at hαw
      have hd0 : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      linarith
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
    have hneed : ∀ t : ℚ, (|αBad ⬝ᵥ v| + |β|) / (d : ℚ) ≤ t →
        (∀ i ∈ U, A i ⬝ᵥ (v + t • w) ≤ b i) ∧ αBad ⬝ᵥ (v + t • w) ≤ β := fun t ht => by
      have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      have ht0 : 0 ≤ t := le_trans (div_nonneg (by positivity) hd_pos.le) ht
      refine ⟨fun i hi => by
        let r := (U.orderIsoOfFin hU.1).symm ⟨i, hi⟩
        have hir : (U.orderIsoOfFin hU.1 r).1 = i :=
          congrArg Subtype.val ((U.orderIsoOfFin hU.1).apply_symm_apply ⟨i, hi⟩)
        have hAi : A i ⬝ᵥ w = -1 := by rw [← hir, ← basisMatrix_row A U hU.1 r]; exact hAw r
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, basicSol_eq_on A b U hU i hi, hAi]
        linarith, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hαw]
      have hmul := (div_le_iff₀ hd_pos).mp ht
      linarith [le_abs_self (αBad ⬝ᵥ v), neg_le_abs β]
    let t : ℚ := (|αBad ⬝ᵥ v| + |β|) / (d : ℚ) + (|v j| + R + 1) / |w j|
    have hj_pos : 0 < |w j| := abs_pos.mpr hj
    have ht_ge1 : (|αBad ⬝ᵥ v| + |β|) / (d : ℚ) ≤ t := by
      have h2 : 0 ≤ (|v j| + R + 1) / |w j| := by
        have h1 := hneed ((|αBad ⬝ᵥ v| + |β|) / (d : ℚ)) (le_refl _)
        have hv0 := le_trans (sqNorm_nonneg _) (hR _ h1)
        exact div_nonneg (by linarith [abs_nonneg (v j)]) hj_pos.le
      linarith
    have hmem := hR (v + t • w) (hneed t ht_ge1)
    have hcoord : ((v + t • w) j) ^ 2 ≤ R :=
      le_trans (by simpa [sqDist] using coord_sub_sq_le_sqDist (v + t • w) 0 j) hmem
    have hbig : R + 1 ≤ |(v + t • w) j| := by
      have htw : (|v j| + R + 1) / |w j| ≤ t := by
        have : 0 ≤ (|αBad ⬝ᵥ v| + |β|) / (d : ℚ) := div_nonneg (by positivity) (Nat.cast_nonneg d)
        linarith
      have hmul : |v j| + R + 1 ≤ t * |w j| := (div_le_iff₀ hj_pos).mp htw
      have ht0 : 0 ≤ t := le_trans (div_nonneg (by positivity) (Nat.cast_nonneg d)) ht_ge1
      have h1 : |t * w j| - |v j| ≤ |v j + t * w j| := by
        have htri := abs_sub_abs_le_abs_sub (t * w j) (-v j)
        simpa [sub_neg_eq_add, add_comm] using htri
      rw [abs_mul, abs_of_nonneg ht0] at h1
      change R + 1 ≤ |v j + t * w j|
      linarith
    have hsq_big : (R + 1) ^ 2 ≤ ((v + t • w) j) ^ 2 := by
      have hR0' : 0 ≤ R + 1 := by
        have h1 := hneed ((|αBad ⬝ᵥ v| + |β|) / (d : ℚ)) (le_refl _)
        linarith [le_trans (sqNorm_nonneg _) (hR _ h1)]
      calc (R + 1) ^ 2 ≤ |(v + t • w) j| ^ 2 := pow_le_pow_left₀ hR0' hbig 2
        _ = ((v + t • w) j) ^ 2 := sq_abs _
    have hR0'' : 0 ≤ R := by
      have h1 := hneed ((|αBad ⬝ᵥ v| + |β|) / (d : ℚ)) (le_refl _)
      exact le_trans (sqNorm_nonneg _) (hR _ h1)
    nlinarith
  · let A_ex : Matrix (Fin 4) (Fin 2) ℚ := ![![-1, 0], ![0, -1], ![1, 0], ![1, 2]]
    let b_ex : Fin 4 → ℚ := ![0, 0, 1, 4]
    let U_ex : Finset (Fin 4) := {0, 1}
    obtain ⟨h0u, h1u⟩ := orderIsoOfFin_pair U_ex 0 1 rfl (by decide) (by decide)
    have hU_ex : IsBasis A_ex U_ex := by
      rw [← basisMatrix_det_ne_zero_iff A_ex U_ex (by decide)]
      have hm : (basisMatrix A_ex U_ex (by decide)).det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [basisMatrix_row]
        rw [h0u, h1u]; norm_num [A_ex]
      rw [hm]; norm_num
    have hα_eq : -((basisMatrix A_ex U_ex hU_ex.1)ᵀ *ᵥ fun _ => (1 : ℚ)) = ![1, 1] := by
      ext j
      change -(((basisMatrix A_ex U_ex hU_ex.1)ᵀ *ᵥ fun _ => (1 : ℚ)) j) = (![1, 1] : Fin 2 → ℚ) j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, mul_one]
      change -(basisMatrix A_ex U_ex hU_ex.1 0 j + basisMatrix A_ex U_ex hU_ex.1 1 j) = _
      rw [basisMatrix_row, basisMatrix_row, h0u, h1u]
      fin_cases j <;> norm_num [A_ex]
    refine ⟨A_ex, b_ex, U_ex, hU_ex, 4, ?_, ?_, ?_, ?_⟩
    · refine ⟨5, fun x hx => ?_⟩
      have h0 : -x 0 ≤ 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex] using hx 0
      have h1 : -x 1 ≤ 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex] using hx 1
      have h2 : x 0 ≤ 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex] using hx 2
      have h3 : x 0 + 2 * x 1 ≤ 4 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex] using hx 3
      dsimp only [sqNorm, dotProduct]
      rw [Fin.sum_univ_two]
      nlinarith
    · refine ⟨⟨![0, 0], fun i => by fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex]⟩,
        fun i hzi => by
          fin_cases i
          · exact absurd (congrFun hzi 0) (by norm_num [A_ex])
          · exact absurd (congrFun hzi 1) (by norm_num [A_ex])
          · exact absurd (congrFun hzi 0) (by norm_num [A_ex])
          · exact absurd (congrFun hzi 0) (by norm_num [A_ex]),
        fun W hW i hiW => ?_⟩
      let eW := W.orderIsoOfFin hW.1
      have hdet : (basisMatrix A_ex W hW.1).det ≠ 0 := (basisMatrix_det_ne_zero_iff A_ex W hW.1).mpr hW
      have hlt : (eW 0).1 < (eW 1).1 := eW.strictMono (by decide : (0 : Fin 2) < 1)
      have hdet2 : A_ex (eW 0).1 0 * A_ex (eW 1).1 1 - A_ex (eW 0).1 1 * A_ex (eW 1).1 0 ≠ 0 := by
        have hdm := Matrix.det_fin_two (basisMatrix A_ex W hW.1)
        simp only [basisMatrix_row] at hdm
        rwa [hdm] at hdet
      have hcheck : ∀ (k a0 a1 : Fin 4) (u : Fin 2 → ℚ), k ≠ a0 → k ≠ a1 → a0 < a1 →
          A_ex a0 0 * A_ex a1 1 - A_ex a0 1 * A_ex a1 0 ≠ 0 →
          A_ex a0 ⬝ᵥ u = b_ex a0 → A_ex a1 ⬝ᵥ u = b_ex a1 → A_ex k ⬝ᵥ u = b_ex k → False :=
        fun k a0 a1 u hk0 hk1 ha01 hd h0 h1 hk => by
          fin_cases k <;> fin_cases a0 <;> fin_cases a1 <;>
            (try exact absurd rfl hk0) <;>
            (try exact absurd rfl hk1) <;>
            (try exact absurd (by decide : ¬(_ < _)) (not_not.mpr ha01)) <;>
            (try dsimp at *) <;>
            norm_num [A_ex, b_ex, dotProduct, Fin.sum_univ_two] at * <;>
            linarith
      exact fun heq => hcheck i (eW 0).1 (eW 1).1 (basicSol A_ex b_ex W hW)
        (fun h => hiW (h ▸ (eW 0).2)) (fun h => hiW (h ▸ (eW 1).2)) hlt hdet2
        (basicSol_eq_on A_ex b_ex W hW _ (eW 0).2)
        (basicSol_eq_on A_ex b_ex W hW _ (eW 1).2) heq
    · intro x hx
      have h2 : x 0 ≤ 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex] using hx 2
      have h3 : x 0 + 2 * x 1 ≤ 4 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_ex, b_ex] using hx 3
      rw [hα_eq, dotProduct, Fin.sum_univ_two]
      norm_num; linarith
    · intro hnd_aug
      let α_raw : Fin 2 → ℚ := -((basisMatrix A_ex U_ex hU_ex.1)ᵀ *ᵥ fun _ => (1 : ℚ))
      let A' := Matrix.of (Fin.snoc (α := fun _ => Fin 2 → ℚ) A_ex α_raw)
      let b' : Fin 5 → ℚ := Fin.snoc (α := fun _ => ℚ) b_ex (4 : ℚ)
      let W_bad : Finset (Fin 5) := {(1 : Fin 4).castSucc, Fin.last 4}
      have hW_card : W_bad.card = 2 := by decide
      have hlt_bad : (1 : Fin 4).castSucc < Fin.last 4 := by decide
      obtain ⟨h0w, h1w⟩ := orderIsoOfFin_pair W_bad (1 : Fin 4).castSucc (Fin.last 4) rfl hlt_bad hW_card
      have hA1 : A' (1 : Fin 4).castSucc = A_ex 1 := by
        change Fin.snoc (α := fun _ => Fin 2 → ℚ) A_ex α_raw (1 : Fin 4).castSucc = A_ex 1
        rw [Fin.snoc_castSucc]
      have hA3 : A' (3 : Fin 4).castSucc = A_ex 3 := by
        change Fin.snoc (α := fun _ => Fin 2 → ℚ) A_ex α_raw (3 : Fin 4).castSucc = A_ex 3
        rw [Fin.snoc_castSucc]
      have hAlast : A' (Fin.last 4) = ![1, 1] := by
        change Fin.snoc (α := fun _ => Fin 2 → ℚ) A_ex α_raw (Fin.last 4) = ![1, 1]
        rw [Fin.snoc_last]; dsimp only [α_raw]; exact hα_eq
      have hb1 : b' (1 : Fin 4).castSucc = b_ex 1 := by
        dsimp only [b']; rw [Fin.snoc_castSucc (α := fun _ => ℚ) 4 b_ex]
      have hb3 : b' (3 : Fin 4).castSucc = b_ex 3 := by
        dsimp only [b']; rw [Fin.snoc_castSucc (α := fun _ => ℚ) 4 b_ex]
      have hblast : b' (Fin.last 4) = 4 := by
        dsimp only [b']; rw [Fin.snoc_last (α := fun _ => ℚ) 4 b_ex]
      have hW_bad : IsBasis A' W_bad := by
        rw [← basisMatrix_det_ne_zero_iff A' W_bad hW_card]
        rw [Matrix.det_fin_two]; simp only [basisMatrix_row]; rw [h0w, h1w, hA1, hAlast]
        norm_num [A_ex]
      have hsol_bad : basicSol A' b' W_bad hW_bad = ![4, 0] := by
        refine (eq_basicSol_of_forall_eq A' b' W_bad hW_bad fun k hk => ?_).symm
        have hk1 : k = (1 : Fin 4).castSucc ∨ k = Fin.last 4 := by simpa [W_bad] using hk
        rcases hk1 with rfl | rfl
        · rw [hA1, hb1]; norm_num [b_ex, A_ex, dotProduct, Fin.sum_univ_two]
        · rw [hAlast, hblast]; norm_num [dotProduct, Fin.sum_univ_two]
      have hhit : A' (3 : Fin 4).castSucc ⬝ᵥ basicSol A' b' W_bad hW_bad = b' (3 : Fin 4).castSucc := by
        rw [hsol_bad, hA3, hb3]; norm_num [b_ex, A_ex, dotProduct, Fin.sum_univ_two]
      exact hnd_aug.2.2 W_bad hW_bad (3 : Fin 4).castSucc (by decide) hhit

/-- **Definition 5.2 (`Strong Linear Program Input`):** A rational LP `(A, b, c)` over
`Fin d → ℚ` with `m` inequalities is in strong form when `1 ≤ d`, every row of `A` is
nonzero, `A` has full column rank (`∃ U0, IsBasis A U0`), `polyhedron A b` is nonempty
and bounded, and `c ≠ 0`. -/
def IsStrongInput {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (c : Fin d → ℚ) : Prop :=
  1 ≤ d ∧ (∀ i : Fin m, A i ≠ 0) ∧ (∃ U0 : Finset (Fin m), IsBasis A U0) ∧
    (polyhedron A b).Nonempty ∧ IsBoundedPoly (polyhedron A b) ∧ c ≠ 0

end Sec5Part1

end PNP.KaibelKukharenko24Alg50Core
