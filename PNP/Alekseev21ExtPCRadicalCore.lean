/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Polynomial Calculus with Square Root (`Ext-PC_R^sqrt`) & Integer `BVP_n` Lower Bound

This module establishes the foundational syntax, bit-size complexity measures, soundness theory,
elementary Erdős–Chebyshev primorial lower bound, and integer-ring exponential lower bound from
Yaroslav Alekseev (*A Lower Bound for Polynomial Calculus with Extension Rule*, Proc. 36th
Computational Complexity Conference, *CCC 2021*, LIPIcs Vol. 200, Art. 21, pp. 21:1–21:18,
https://doi.org/10.4230/LIPIcs.CCC.2021.21 ):

1. **Bit-Size Measures (`Section 1`):**
   - Exact binary bit-length `natBitLen k = Nat.log 2 k + 1`, integer bit-size `intBitSize`,
     reduced rational bit-size `ratBitSize`, and sparse multivariate polynomial bit-sizes
     `intPolyBitSize` / `ratPolyBitSize` plus denominator products `ratPolyDenProd` (Alekseev
     Definition 3), satisfying multiplicative `2 ^ bitSize` upper bounds without real logarithms.

2. **Binary Value Principle `BVP_n` & Extended Polynomial Calculus (`Section 2`):**
   - Defines `bvpPoly R n = 1 + ∑_{i < n} 2^i x_i`, Boolean axioms `boolAxiomPoly R i = x_i^2 - x_i`,
     `bvpAxioms R n`, and squared axioms `bvpSqAxioms R n` (Alekseev Definition 8 and Theorem 22).
   - Formalizes `ExtPCStep`, acyclic extension definitions `ExtDefsAcyclic`, depth-3 affine
     `ΣΠΣ-PC_R` predicate `IsSigmaPiSigma` (Definition 18), general derivations `ExtPCDeriv`
     parameterized by `allowSqrt : Bool` (`Ext-PC_R^sqrt` vs. `Ext-PC_R`), refutations
     `ExtPCRefutation` (Definitions 5 and 7), and BOTH line-only (`intSizeLines`/`ratSizeLines`)
     and scalar-charged (`intSizeFull`/`ratSizeFull`) bit-size measures.
   - Proves constructive extension evaluation `evalExtVals` and unconditional soundness over any
     integral domain (`extPCDeriv_sound`, `extPCRefutation_sound`).

3. **Claim 10 Prime Divisibility, Squared Divisibility, & `n = 2` Negative Control (`Section 3`):**
   - Proves Claim 10 with uniform `p ≤ 2 ^ n` boundary (capturing `p = 2` at `n = 1`): every
     `Ext-PC_ℤ^sqrt` refutation of `BVP_n` ends in a nonzero integer `M` divisible by every prime
     `p ≤ 2 ^ n` (`extPCInt_bvp_prime_dvd_finalConst`).
   - Proves that without `√` (`allowSqrt = false`), EVERY integer `1 ≤ m ≤ 2 ^ n` divides `M`
     (`extPCInt_noSqrt_bvp_all_dvd_finalConst`), and every `Ext-PC_ℤ` derivation of `M · BVP_n`
     from `(BVP_n)^2` forces `m ∣ M` for all `1 ≤ m ≤ 2 ^ n` (`extPCInt_noSqrt_bvpSq_dvd_mult`,
     integer core of Theorem 22).
   - Constructs an explicit `Ext-PC_ℤ^sqrt` refutation of `BVP_2` with `finalConst = 6`
     (`bvp2_sqrt_refutation_six`, where `4 ∤ 6`), witnessing that the square-root rule strictly
     weakens divisibility from `lcm(1..2^n) ∣ M` to `primorial(2^n) ∣ M`.

4. **Elementary Erdős–Chebyshev Primorial & Theorem 9 (`Section 4`):**
   - Replaces the paper's PNT + Stirling estimate with a 100%-elementary central-binomial proof
     establishing `2 ^ (2 ^ (n - 1)) ≤ primorial (2 ^ n)` for EVERY `n ≥ 1`
     (`two_pow_half_pow_le_primorial`).
   - Concludes **Alekseev Theorem 9** (`alekseev21_thm9_extPCInt_sqrt_bvp_lb`): every
     `Ext-PC_ℤ^sqrt` refutation of `BVP_n` (`n ≥ 1`) has `primorial (2 ^ n) ∣ |M|`,
     `2 ^ (2 ^ (n - 1)) ≤ |M|`, and `2 ^ (n - 1) ≤ intBitSize M ≤ intSizeLines ≤ intSizeFull`.

## References

- Yaroslav Alekseev (2021), *A Lower Bound for Polynomial Calculus with Extension Rule*,
  Proc. 36th CCC, LIPIcs Vol. 200, Art. 21, pp. 21:1–21:18,
  https://doi.org/10.4230/LIPIcs.CCC.2021.21 .
-/

set_option autoImplicit false

namespace PNP.Alekseev21ExtPCRadicalCore

open scoped BigOperators

/-! ## Section 1: Exact Binary Bit-Size & Denominator-Product Measures -/

/-- Exact binary bit-length `⌊log₂ k⌋ + 1` of a natural number (`natBitLen 0 = 1`). -/
def natBitLen (k : Nat) : Nat :=
  Nat.log 2 k + 1

/-- Every natural number has positive bit-length (`1 ≤ natBitLen k`). -/
theorem natBitLen_pos (k : Nat) : 1 ≤ natBitLen k :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Strict power-of-two upper bound `k < 2 ^ natBitLen k` for every `k : Nat`. -/
theorem lt_two_pow_natBitLen (k : Nat) : k < 2 ^ natBitLen k := by
  unfold natBitLen
  exact Nat.lt_pow_succ_log_self (by norm_num) k

/-- Monotonicity of `natBitLen`. -/
theorem natBitLen_mono {a b : Nat} (h : a ≤ b) : natBitLen a ≤ natBitLen b :=
  Nat.succ_le_succ (Nat.log_mono_right h)

/-- Lower bound `2 ^ (natBitLen k - 1) ≤ k` for every positive `k`. -/
theorem two_pow_pred_natBitLen_le {k : Nat} (hk : 1 ≤ k) : 2 ^ (natBitLen k - 1) ≤ k := by
  simpa [natBitLen] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hk)

/-- If `k < 2 ^ e`, then `natBitLen k ≤ e` (provided `1 ≤ e`, or `e + 1` in general). -/
theorem natBitLen_le_of_lt_two_pow {k e : Nat} (he : 1 ≤ e) (hk : k < 2 ^ e) :
    natBitLen k ≤ e := by
  unfold natBitLen
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simpa using he
  · have hlog : Nat.log 2 k < e := (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.ne_of_gt hpos)).mpr hk
    omega

/-- Bit-length of a product is bounded by the sum of bit-lengths (`natBitLen (a * b) ≤ natBitLen a + natBitLen b`). -/
theorem natBitLen_mul_le (a b : Nat) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  apply natBitLen_le_of_lt_two_pow (by have := natBitLen_pos a; omega)
  calc
    a * b < 2 ^ natBitLen a * 2 ^ natBitLen b :=
      Nat.mul_lt_mul'' (lt_two_pow_natBitLen a) (lt_two_pow_natBitLen b)
    _ = 2 ^ (natBitLen a + natBitLen b) := (pow_add 2 _ _).symm

/-- Bit-length of a sum `a + b` is bounded by `max (natBitLen a) (natBitLen b) + 1`. -/
theorem natBitLen_add_le (a b : Nat) : natBitLen (a + b) ≤ max (natBitLen a) (natBitLen b) + 1 := by
  apply natBitLen_le_of_lt_two_pow (by omega)
  have ha : a < 2 ^ max (natBitLen a) (natBitLen b) :=
    lt_of_lt_of_le (lt_two_pow_natBitLen a) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max (natBitLen a) (natBitLen b) :=
    lt_of_lt_of_le (lt_two_pow_natBitLen b) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ, mul_two]
  omega

/-- Every `k : Nat` satisfies `natBitLen k ≤ k + 1`. -/
theorem natBitLen_le_succ (k : Nat) : natBitLen k ≤ k + 1 := by
  unfold natBitLen
  have h : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  omega

/-- Product of `f i` over a finite set is bounded by `2 ^ ∑ i ∈ s, natBitLen (f i)`. -/
theorem prod_le_two_pow_sum_natBitLen {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Nat) :
    ∏ i ∈ s, f i ≤ 2 ^ (∑ i ∈ s, natBitLen (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Nat.mul_le_mul (Nat.le_of_lt (lt_two_pow_natBitLen (f a))) ih

/-- Integer bit-size `natBitLen a.natAbs`. -/
def intBitSize (a : ℤ) : Nat :=
  natBitLen a.natAbs

/-- Every integer has `1 ≤ intBitSize a`. -/
theorem intBitSize_pos (a : ℤ) : 1 ≤ intBitSize a :=
  natBitLen_pos a.natAbs

/-- Strict bound `a.natAbs < 2 ^ intBitSize a`. -/
theorem natAbs_lt_two_pow_intBitSize (a : ℤ) : a.natAbs < 2 ^ intBitSize a :=
  lt_two_pow_natBitLen a.natAbs

/-- Negation preserves `intBitSize`. -/
@[simp] theorem intBitSize_neg (a : ℤ) : intBitSize (-a) = intBitSize a := by
  simp [intBitSize]

/-- `intBitSize 0 = 1`. -/
@[simp] theorem intBitSize_zero : intBitSize 0 = 1 := by
  simp [intBitSize, natBitLen]

/-- `intBitSize 1 = 1`. -/
@[simp] theorem intBitSize_one : intBitSize 1 = 1 := by
  simp [intBitSize, natBitLen]

/-- Bit-size of an integer product is at most the sum of bit-sizes. -/
theorem intBitSize_mul_le (a b : ℤ) : intBitSize (a * b) ≤ intBitSize a + intBitSize b := by
  simpa [intBitSize, Int.natAbs_mul] using natBitLen_mul_le a.natAbs b.natAbs

/-- Reduced rational bit-size `natBitLen q.num.natAbs + natBitLen q.den` (Alekseev Def. 3). -/
def ratBitSize (q : ℚ) : Nat :=
  natBitLen q.num.natAbs + natBitLen q.den

/-- Every rational number has `2 ≤ ratBitSize q`. -/
theorem ratBitSize_ge_two (q : ℚ) : 2 ≤ ratBitSize q := by
  unfold ratBitSize
  have h1 := natBitLen_pos q.num.natAbs
  have h2 := natBitLen_pos q.den
  omega

/-- Strict product bound `q.num.natAbs * q.den < 2 ^ ratBitSize q`. -/
theorem rat_num_mul_den_lt_two_pow_ratBitSize (q : ℚ) :
    q.num.natAbs * q.den < 2 ^ ratBitSize q := by
  unfold ratBitSize
  rw [pow_add]
  exact Nat.mul_lt_mul'' (lt_two_pow_natBitLen q.num.natAbs) (lt_two_pow_natBitLen q.den)

/-- Strict numerator bound `q.num.natAbs < 2 ^ ratBitSize q`. -/
theorem rat_num_lt_two_pow_ratBitSize (q : ℚ) : q.num.natAbs < 2 ^ ratBitSize q := by
  have hden : 1 ≤ q.den := q.den_pos
  calc
    q.num.natAbs = q.num.natAbs * 1 := (Nat.mul_one _).symm
    _ ≤ q.num.natAbs * q.den := Nat.mul_le_mul_left _ hden
    _ < 2 ^ ratBitSize q := rat_num_mul_den_lt_two_pow_ratBitSize q

/-- Strict denominator bound `q.den < 2 ^ ratBitSize q`. -/
theorem rat_den_lt_two_pow_ratBitSize (q : ℚ) : q.den < 2 ^ ratBitSize q := by
  unfold ratBitSize
  exact lt_of_lt_of_le (lt_two_pow_natBitLen q.den)
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))

/-- Negation preserves `ratBitSize`. -/
@[simp] theorem ratBitSize_neg (q : ℚ) : ratBitSize (-q) = ratBitSize q := by
  simp [ratBitSize]

/-- `ratBitSize 0 = 2`. -/
@[simp] theorem ratBitSize_zero : ratBitSize 0 = 2 := by
  simp [ratBitSize, natBitLen]

/-- `ratBitSize 1 = 2`. -/
@[simp] theorem ratBitSize_one : ratBitSize 1 = 2 := by
  simp [ratBitSize, natBitLen]

/-- Rational bit-size of an embedded integer `a : ℤ` is `intBitSize a + 1`. -/
@[simp] theorem ratBitSize_intCast (a : ℤ) : ratBitSize (a : ℚ) = intBitSize a + 1 := by
  simp [ratBitSize, intBitSize, natBitLen]

/-- Numerator and denominator of any rational `q = N / D` (`D ≠ 0`) are bounded by `|N|` and `|D|`. -/
theorem rat_div_bounds {q : ℚ} {N D : ℤ} (hD : D ≠ 0) (hq : q = (N : ℚ) / (D : ℚ)) :
    q.num.natAbs ≤ N.natAbs ∧ q.den ≤ D.natAbs := by
  have hmul : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
    have hden' : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := by
      rw [Rat.num_div_den]; exact hq
    exact (div_eq_div_iff hden' hD').mp h1
  have hmulZ : q.num * D = N * (q.den : ℤ) := by exact_mod_cast hmul
  have habs : q.num.natAbs * D.natAbs = N.natAbs * q.den := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ∣ D.natAbs := by
    have hd : q.den ∣ q.num.natAbs * D.natAbs := by rw [habs]; exact dvd_mul_left _ _
    exact hcop.symm.dvd_of_dvd_mul_left hd
  have hden_le : q.den ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hden_dvd
  have hnum_le : q.num.natAbs ≤ N.natAbs := by
    by_cases hN : N = 0
    · subst hN
      have hq0 : q = 0 := by simpa using hq
      simp [hq0]
    · have hd : q.num.natAbs ∣ N.natAbs * q.den := by rw [← habs]; exact dvd_mul_right _ _
      have hnum_dvd : q.num.natAbs ∣ N.natAbs := hcop.dvd_of_dvd_mul_right hd
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hnum_dvd
  exact ⟨hnum_le, hden_le⟩

/-- Inverting a nonzero rational preserves `ratBitSize`. -/
theorem ratBitSize_inv {q : ℚ} (hq : q ≠ 0) : ratBitSize q⁻¹ = ratBitSize q := by
  have hinv_eq : q⁻¹ = ((q.den : ℤ) : ℚ) / (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [inv_div]
    norm_cast
  have h1 := rat_div_bounds (Rat.num_ne_zero.mpr hq) hinv_eq
  have hq_eq : q = (((q⁻¹).den : ℤ) : ℚ) / ((q⁻¹).num : ℚ) := by
    conv_lhs => rw [← inv_inv q, ← Rat.num_div_den q⁻¹]
    rw [inv_div]
    norm_cast
  have h2 := rat_div_bounds (Rat.num_ne_zero.mpr (inv_ne_zero hq)) hq_eq
  have h1a : (q⁻¹).num.natAbs ≤ q.den := by
    simpa only [Int.natAbs_natCast] using h1.1
  have h2a : q.num.natAbs ≤ (q⁻¹).den := by
    simpa only [Int.natAbs_natCast] using h2.1
  have hnum_eq : (q⁻¹).num.natAbs = q.den := le_antisymm h1a h2.2
  have hden_eq : (q⁻¹).den = q.num.natAbs := le_antisymm h1.2 h2a
  unfold ratBitSize
  rw [hnum_eq, hden_eq, Nat.add_comm]

/-- Effective rational bit-size (`0` on `0`, `ratBitSize q` on nonzero `q`), useful for
sparse monomial coefficient bounds without double-counting zero entries. -/
def effRatBitSize (q : ℚ) : Nat :=
  if q = 0 then 0 else ratBitSize q

/-- Every rational satisfies `q.num.natAbs ≤ 2 ^ effRatBitSize q` and
`q.den ≤ 2 ^ effRatBitSize q`. -/
theorem rat_bounds_le_two_pow_effRatBitSize (q : ℚ) :
    q.num.natAbs ≤ 2 ^ effRatBitSize q ∧ q.den ≤ 2 ^ effRatBitSize q := by
  by_cases hq : q = 0
  · subst hq; simp [effRatBitSize]
  · simp only [effRatBitSize, hq, ↓reduceIte]
    exact ⟨Nat.le_of_lt (rat_num_lt_two_pow_ratBitSize q),
      Nat.le_of_lt (rat_den_lt_two_pow_ratBitSize q)⟩

/-- Bit-size bound for `q₁ * q₂`: `ratBitSize (q₁ * q₂) ≤ ratBitSize q₁ + ratBitSize q₂`. -/
theorem ratBitSize_mul_le (q₁ q₂ : ℚ) : ratBitSize (q₁ * q₂) ≤ ratBitSize q₁ + ratBitSize q₂ := by
  have hden_ne : ((q₁.den * q₂.den : Nat) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero q₁.den_nz q₂.den_nz
  have hprod : q₁ * q₂ = ((q₁.num * q₂.num : ℤ) : ℚ) / (((q₁.den * q₂.den : Nat) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    ring
  have hb := rat_div_bounds hden_ne hprod
  have hden_le : (q₁ * q₂).den ≤ q₁.den * q₂.den := by
    simpa only [Int.natAbs_natCast] using hb.2
  have h1 : natBitLen (q₁ * q₂).num.natAbs ≤ natBitLen q₁.num.natAbs + natBitLen q₂.num.natAbs :=
    le_trans (natBitLen_mono hb.1) (by simpa [Int.natAbs_mul] using natBitLen_mul_le _ _)
  have h2 : natBitLen (q₁ * q₂).den ≤ natBitLen q₁.den + natBitLen q₂.den :=
    le_trans (natBitLen_mono hden_le) (natBitLen_mul_le _ _)
  unfold ratBitSize
  omega

/-- Bit-size bound for `q₁ + q₂`: `ratBitSize (q₁ + q₂) ≤ 2 * (ratBitSize q₁ + ratBitSize q₂) + 1`. -/
theorem ratBitSize_add_le (q₁ q₂ : ℚ) :
    ratBitSize (q₁ + q₂) ≤ 2 * (ratBitSize q₁ + ratBitSize q₂) + 1 := by
  have hden_ne : ((q₁.den * q₂.den : Nat) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero q₁.den_nz q₂.den_nz
  have hsum : q₁ + q₂ =
      ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) /
        (((q₁.den * q₂.den : Nat) : ℤ) : ℚ) := by
    have h1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have h2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    field_simp [h1, h2]
  have hb := rat_div_bounds hden_ne hsum
  have hden_le : (q₁ + q₂).den ≤ q₁.den * q₂.den := by
    simpa only [Int.natAbs_natCast] using hb.2
  have htri : (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)).natAbs ≤
      q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den := by
    calc
      (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)).natAbs
        ≤ (q₁.num * (q₂.den : ℤ)).natAbs + (q₂.num * (q₁.den : ℤ)).natAbs :=
          Int.natAbs_add_le _ _
      _ = q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den := by
          simp [Int.natAbs_mul]
  have h1 : natBitLen (q₁ + q₂).num.natAbs ≤ ratBitSize q₁ + ratBitSize q₂ + 1 := by
    have hlt1 : q₁.num.natAbs * q₂.den < 2 ^ (ratBitSize q₁ + ratBitSize q₂) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (rat_num_lt_two_pow_ratBitSize q₁) (rat_den_lt_two_pow_ratBitSize q₂)
    have hlt2 : q₂.num.natAbs * q₁.den < 2 ^ (ratBitSize q₁ + ratBitSize q₂) := by
      rw [pow_add, Nat.mul_comm (2 ^ ratBitSize q₁)]
      exact Nat.mul_lt_mul'' (rat_num_lt_two_pow_ratBitSize q₂) (rat_den_lt_two_pow_ratBitSize q₁)
    apply natBitLen_le_of_lt_two_pow (by omega)
    rw [pow_succ, mul_two]
    exact lt_of_le_of_lt (le_trans hb.1 htri) (Nat.add_lt_add hlt1 hlt2)
  have h2 : natBitLen (q₁ + q₂).den ≤ ratBitSize q₁ + ratBitSize q₂ := by
    have hle := le_trans (natBitLen_mono hden_le) (natBitLen_mul_le q₁.den q₂.den)
    dsimp only [ratBitSize]
    omega
  change natBitLen (q₁ + q₂).num.natAbs + natBitLen (q₁ + q₂).den ≤
    2 * (ratBitSize q₁ + ratBitSize q₂) + 1
  omega

/-- Sparse bit-size of an integer multivariate polynomial (Alekseev Def. 3). -/
noncomputable def intPolyBitSize {σ : Type} (p : MvPolynomial σ ℤ) : Nat :=
  ∑ m ∈ p.support, intBitSize (p.coeff m)

/-- Sparse bit-size of a rational multivariate polynomial (Alekseev Def. 3). -/
noncomputable def ratPolyBitSize {σ : Type} (p : MvPolynomial σ ℚ) : Nat :=
  ∑ m ∈ p.support, ratBitSize (p.coeff m)

/-- Product of reduced denominators of all nonzero coefficients of a rational polynomial. -/
noncomputable def ratPolyDenProd {σ : Type} (p : MvPolynomial σ ℚ) : Nat :=
  ∏ m ∈ p.support, (p.coeff m).den

/-- Zero polynomial has `intPolyBitSize 0 = 0`. -/
@[simp] theorem intPolyBitSize_zero {σ : Type} : intPolyBitSize (0 : MvPolynomial σ ℤ) = 0 := by
  simp [intPolyBitSize]

/-- Zero polynomial has `ratPolyBitSize 0 = 0`. -/
@[simp] theorem ratPolyBitSize_zero {σ : Type} : ratPolyBitSize (0 : MvPolynomial σ ℚ) = 0 := by
  simp [ratPolyBitSize]

/-- Zero polynomial has `ratPolyDenProd 0 = 1`. -/
@[simp] theorem ratPolyDenProd_zero {σ : Type} : ratPolyDenProd (0 : MvPolynomial σ ℚ) = 1 := by
  simp [ratPolyDenProd]

/-- Nonzero constant integer polynomial `C a` has `intPolyBitSize (C a) = intBitSize a`. -/
theorem intPolyBitSize_C_of_ne_zero {σ : Type} {a : ℤ} (ha : a ≠ 0) :
    intPolyBitSize (MvPolynomial.C a : MvPolynomial σ ℤ) = intBitSize a := by
  classical
  unfold intPolyBitSize
  rw [MvPolynomial.C_apply]
  simp only [MvPolynomial.support_monomial, ha, ↓reduceIte, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]

/-- Nonzero constant rational polynomial `C q` has `ratPolyBitSize (C q) = ratBitSize q`. -/
theorem ratPolyBitSize_C_of_ne_zero {σ : Type} {q : ℚ} (hq : q ≠ 0) :
    ratPolyBitSize (MvPolynomial.C q : MvPolynomial σ ℚ) = ratBitSize q := by
  classical
  unfold ratPolyBitSize
  rw [MvPolynomial.C_apply]
  simp only [MvPolynomial.support_monomial, hq, ↓reduceIte, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]

/-- Any constant rational polynomial satisfies `ratPolyBitSize (C q) ≤ ratBitSize q`. -/
theorem ratPolyBitSize_C_le {σ : Type} (q : ℚ) :
    ratPolyBitSize (MvPolynomial.C q : MvPolynomial σ ℚ) ≤ ratBitSize q := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [ratPolyBitSize_C_of_ne_zero hq]

/-- Every nonzero rational polynomial has `2 ≤ ratPolyBitSize p`. -/
theorem ratPolyBitSize_ge_two_of_ne_zero {σ : Type} {p : MvPolynomial σ ℚ} (hp : p ≠ 0) :
    2 ≤ ratPolyBitSize p := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm⟩ := hne
  calc
    2 ≤ ratBitSize (p.coeff m) := ratBitSize_ge_two _
    _ ≤ ∑ m' ∈ p.support, ratBitSize (p.coeff m') :=
      Finset.single_le_sum (f := fun m' => ratBitSize (p.coeff m')) (fun _ _ => Nat.zero_le _) hm

/-- Support cardinality is bounded by `ratPolyBitSize p / 2` (hence `2 * p.support.card ≤ ratPolyBitSize p`). -/
theorem two_mul_support_card_le_ratPolyBitSize {σ : Type} (p : MvPolynomial σ ℚ) :
    2 * p.support.card ≤ ratPolyBitSize p := by
  unfold ratPolyBitSize
  calc
    2 * p.support.card = ∑ _ ∈ p.support, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ m ∈ p.support, ratBitSize (p.coeff m) :=
      Finset.sum_le_sum fun m _ => ratBitSize_ge_two (p.coeff m)

/-- Every single monomial satisfies `effRatBitSize (p.coeff m) ≤ ratPolyBitSize p`. -/
theorem effRatBitSize_coeff_le_ratPolyBitSize {σ : Type} (p : MvPolynomial σ ℚ)
    (m : σ →₀ Nat) : effRatBitSize (p.coeff m) ≤ ratPolyBitSize p := by
  by_cases h0 : p.coeff m = 0
  · simp [effRatBitSize, h0]
  · simp only [effRatBitSize, h0, ↓reduceIte]
    exact Finset.single_le_sum (f := fun m' => ratBitSize (p.coeff m'))
      (fun _ _ => Nat.zero_le _) (MvPolynomial.mem_support_iff.mpr h0)

/-- Two distinct monomials `m₁ ≠ m₂` satisfy
`effRatBitSize (p.coeff m₁) + effRatBitSize (p.coeff m₂) ≤ ratPolyBitSize p`. -/
theorem effRatBitSize_pair_le_ratPolyBitSize {σ : Type} (p : MvPolynomial σ ℚ)
    {m₁ m₂ : σ →₀ Nat} (hne : m₁ ≠ m₂) :
    effRatBitSize (p.coeff m₁) + effRatBitSize (p.coeff m₂) ≤ ratPolyBitSize p := by
  classical
  by_cases h1 : p.coeff m₁ = 0
  · simp only [effRatBitSize, h1, ↓reduceIte, zero_add]
    exact effRatBitSize_coeff_le_ratPolyBitSize p m₂
  · by_cases h2 : p.coeff m₂ = 0
    · simp only [effRatBitSize, h2, ↓reduceIte, add_zero]
      exact effRatBitSize_coeff_le_ratPolyBitSize p m₁
    · simp only [effRatBitSize, h1, h2, ↓reduceIte]
      have hm1 : m₁ ∈ p.support := MvPolynomial.mem_support_iff.mpr h1
      have hm2 : m₂ ∈ p.support := MvPolynomial.mem_support_iff.mpr h2
      have hsub : ({m₁, m₂} : Finset (σ →₀ Nat)) ⊆ p.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc
        ratBitSize (p.coeff m₁) + ratBitSize (p.coeff m₂)
          = ∑ m ∈ ({m₁, m₂} : Finset (σ →₀ Nat)), ratBitSize (p.coeff m) := by
              rw [Finset.sum_pair hne]
        _ ≤ ∑ m ∈ p.support, ratBitSize (p.coeff m) :=
              Finset.sum_le_sum_of_subset hsub

/-- Denominator product `ratPolyDenProd p` is strictly positive. -/
theorem ratPolyDenProd_pos {σ : Type} (p : MvPolynomial σ ℚ) : 0 < ratPolyDenProd p := by
  unfold ratPolyDenProd
  exact Finset.prod_pos fun m _ => (p.coeff m).den_pos

/-- Denominator product `ratPolyDenProd p` is bounded by `2 ^ ratPolyBitSize p`. -/
theorem ratPolyDenProd_le_two_pow {σ : Type} (p : MvPolynomial σ ℚ) :
    ratPolyDenProd p ≤ 2 ^ ratPolyBitSize p := by
  classical
  unfold ratPolyDenProd ratPolyBitSize
  calc
    ∏ m ∈ p.support, (p.coeff m).den
      ≤ 2 ^ (∑ m ∈ p.support, natBitLen (p.coeff m).den) :=
        prod_le_two_pow_sum_natBitLen p.support (fun m => (p.coeff m).den)
    _ ≤ 2 ^ (∑ m ∈ p.support, ratBitSize (p.coeff m)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Finset.sum_le_sum
        intro m _
        unfold ratBitSize
        omega

/-- Nonzero constant rational polynomial `C q` has `ratPolyDenProd (C q) = q.den`. -/
theorem ratPolyDenProd_C_of_ne_zero {σ : Type} {q : ℚ} (hq : q ≠ 0) :
    ratPolyDenProd (MvPolynomial.C q : MvPolynomial σ ℚ) = q.den := by
  classical
  unfold ratPolyDenProd
  rw [MvPolynomial.C_apply]
  simp only [MvPolynomial.support_monomial, hq, ↓reduceIte, Finset.prod_singleton,
    MvPolynomial.coeff_monomial]

/-- For nonzero `q : ℚ`, `q.num.natAbs * ratPolyDenProd (C q) < 2 ^ ratPolyBitSize (C q)`. -/
theorem rat_num_mul_denProd_C_lt_two_pow {σ : Type} {q : ℚ} (hq : q ≠ 0) :
    q.num.natAbs * ratPolyDenProd (MvPolynomial.C q : MvPolynomial σ ℚ) <
      2 ^ ratPolyBitSize (MvPolynomial.C q : MvPolynomial σ ℚ) := by
  rw [ratPolyDenProd_C_of_ne_zero hq, ratPolyBitSize_C_of_ne_zero hq]
  exact rat_num_mul_den_lt_two_pow_ratBitSize q

/-- Negation preserves `ratPolyBitSize` and `ratPolyDenProd`. -/
@[simp] theorem ratPolyBitSize_neg {σ : Type} (p : MvPolynomial σ ℚ) :
    ratPolyBitSize (-p) = ratPolyBitSize p := by
  unfold ratPolyBitSize
  rw [MvPolynomial.support_neg]
  apply Finset.sum_congr rfl
  intro m _
  simp

/-- Negation preserves `ratPolyDenProd`. -/
@[simp] theorem ratPolyDenProd_neg {σ : Type} (p : MvPolynomial σ ℚ) :
    ratPolyDenProd (-p) = ratPolyDenProd p := by
  unfold ratPolyDenProd
  rw [MvPolynomial.support_neg]
  apply Finset.prod_congr rfl
  intro m _
  simp

/-- Multiplying by a single variable `X v` preserves `ratPolyBitSize`. -/
theorem ratPolyBitSize_X_mul {σ : Type} (v : σ) (p : MvPolynomial σ ℚ) :
    ratPolyBitSize (MvPolynomial.X v * p) = ratPolyBitSize p := by
  classical
  have hmul_sum : MvPolynomial.X v * p =
      ∑ a ∈ p.support, MvPolynomial.monomial (Finsupp.single v 1 + a) (p.coeff a) := by
    conv_lhs => rw [p.as_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hcoeff : ∀ m : σ →₀ Nat,
      (MvPolynomial.X v * p).coeff m =
        ∑ a ∈ p.support, if Finsupp.single v 1 + a = m then p.coeff a else 0 := by
    intro m
    rw [hmul_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.coeff_monomial]
  have hcoeff_shift : ∀ a : σ →₀ Nat,
      (MvPolynomial.X v * p).coeff (Finsupp.single v 1 + a) = p.coeff a := by
    intro a
    rw [hcoeff]
    by_cases ha : a ∈ p.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : Finsupp.single v 1 + b ≠ Finsupp.single v 1 + a := fun h => hba (add_left_cancel h)
        simp [hne]
      · intro hnot; exact absurd ha hnot
    · have h0 : p.coeff a = 0 := by
        by_contra hne; exact ha (MvPolynomial.mem_support_iff.mpr hne)
      rw [h0]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : Finsupp.single v 1 + b ≠ Finsupp.single v 1 + a := fun h =>
        ha (add_left_cancel h ▸ hb)
      simp [hne]
  have hsupp : (MvPolynomial.X v * p).support =
      p.support.image (fun m => Finsupp.single v 1 + m) := by
    ext m
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hm
      rw [hcoeff] at hm
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      by_cases heq : Finsupp.single v 1 + a = m
      · exact ⟨a, MvPolynomial.mem_support_iff.mp ha, heq⟩
      · simp [heq] at hne
    · rintro ⟨m', hm', rfl⟩
      rw [hcoeff_shift]
      exact hm'
  unfold ratPolyBitSize
  rw [hsupp, Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)]
  apply Finset.sum_congr rfl
  intro m _
  rw [hcoeff_shift]

/-- Scalar multiplication `C a * p` obeys
`ratPolyBitSize (C a * p) ≤ ratPolyBitSize p + p.support.card * ratBitSize a`. -/
theorem ratPolyBitSize_C_mul_le {σ : Type} (a : ℚ) (p : MvPolynomial σ ℚ) :
    ratPolyBitSize (MvPolynomial.C a * p) ≤ ratPolyBitSize p + p.support.card * ratBitSize a := by
  classical
  unfold ratPolyBitSize
  have hsub : (MvPolynomial.C a * p).support ⊆ p.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have h1 :
      ∑ m ∈ (MvPolynomial.C a * p).support, ratBitSize ((MvPolynomial.C a * p).coeff m) ≤
        ∑ m ∈ p.support, ratBitSize ((MvPolynomial.C a * p).coeff m) :=
    Finset.sum_le_sum_of_subset hsub
  have h2 :
      ∑ m ∈ p.support, ratBitSize ((MvPolynomial.C a * p).coeff m) ≤
        ∑ m ∈ p.support, (ratBitSize (p.coeff m) + ratBitSize a) := by
    apply Finset.sum_le_sum
    intro m _
    rw [MvPolynomial.coeff_C_mul]
    have := ratBitSize_mul_le a (p.coeff m)
    omega
  have h3 :
      ∑ m ∈ p.support, (ratBitSize (p.coeff m) + ratBitSize a) =
        (∑ m ∈ p.support, ratBitSize (p.coeff m)) + p.support.card * ratBitSize a := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

private theorem coeff_add_apply {σ : Type} (p q : MvPolynomial σ ℚ) (m : σ →₀ Nat) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

/-- Polynomial addition bound `ratPolyBitSize (p + q) ≤ 3 * (ratPolyBitSize p + ratPolyBitSize q)`. -/
theorem ratPolyBitSize_add_le {σ : Type} (p q : MvPolynomial σ ℚ) :
    ratPolyBitSize (p + q) ≤ 3 * (ratPolyBitSize p + ratPolyBitSize q) := by
  classical
  unfold ratPolyBitSize
  have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  have hstep1 :
      ∑ m ∈ (p + q).support, ratBitSize ((p + q).coeff m) =
        ∑ m ∈ (p + q).support,
          if (p + q).coeff m = 0 then 0 else ratBitSize (p.coeff m + q.coeff m) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hne : (p + q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    simp only [hne, ↓reduceIte]
    rw [coeff_add_apply]
  have hstep2 :
      ∑ m ∈ (p + q).support,
          (if (p + q).coeff m = 0 then 0 else ratBitSize (p.coeff m + q.coeff m)) ≤
        ∑ m ∈ p.support ∪ q.support,
          (if (p + q).coeff m = 0 then 0 else ratBitSize (p.coeff m + q.coeff m)) :=
    Finset.sum_le_sum_of_subset hsub
  have hstep3 :
      ∑ m ∈ p.support ∪ q.support,
          (if (p + q).coeff m = 0 then 0 else ratBitSize (p.coeff m + q.coeff m)) ≤
        ∑ m ∈ p.support ∪ q.support,
          (3 * effRatBitSize (p.coeff m) + 3 * effRatBitSize (q.coeff m)) := by
    apply Finset.sum_le_sum
    intro m _
    by_cases hsum : (p + q).coeff m = 0
    · simp only [hsum, ↓reduceIte]; omega
    · simp only [hsum, ↓reduceIte]
      by_cases hp0 : p.coeff m = 0
      · have hq0 : q.coeff m ≠ 0 := by
          rw [coeff_add_apply, hp0, zero_add] at hsum; exact hsum
        rw [hp0, zero_add]
        simp only [effRatBitSize, hq0, ↓reduceIte]
        omega
      · by_cases hq0 : q.coeff m = 0
        · rw [hq0, add_zero]
          simp only [effRatBitSize, hp0, ↓reduceIte]
          omega
        · simp only [effRatBitSize, hp0, hq0, ↓reduceIte]
          have hadd := ratBitSize_add_le (p.coeff m) (q.coeff m)
          have hp2 := ratBitSize_ge_two (p.coeff m)
          omega
  have hp_eq : ∑ m ∈ p.support ∪ q.support, effRatBitSize (p.coeff m) =
      ∑ m ∈ p.support, ratBitSize (p.coeff m) := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · apply Finset.sum_congr rfl
      intro m hm
      simp [effRatBitSize, MvPolynomial.mem_support_iff.mp hm]
    · intro m _ hnot
      have h0 : p.coeff m = 0 := by
        by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
      simp [effRatBitSize, h0]
  have hq_eq : ∑ m ∈ p.support ∪ q.support, effRatBitSize (q.coeff m) =
      ∑ m ∈ q.support, ratBitSize (q.coeff m) := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · apply Finset.sum_congr rfl
      intro m hm
      simp [effRatBitSize, MvPolynomial.mem_support_iff.mp hm]
    · intro m _ hnot
      have h0 : q.coeff m = 0 := by
        by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
      simp [effRatBitSize, h0]
  calc
    ∑ m ∈ (p + q).support, ratBitSize ((p + q).coeff m)
      ≤ ∑ m ∈ p.support ∪ q.support,
          (3 * effRatBitSize (p.coeff m) + 3 * effRatBitSize (q.coeff m)) := by
          rw [hstep1]; exact le_trans hstep2 hstep3
    _ = 3 * (∑ m ∈ p.support ∪ q.support, effRatBitSize (p.coeff m)) +
        3 * (∑ m ∈ p.support ∪ q.support, effRatBitSize (q.coeff m)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 3 * ((∑ m ∈ p.support, ratBitSize (p.coeff m)) +
        ∑ m ∈ q.support, ratBitSize (q.coeff m)) := by
          rw [hp_eq, hq_eq]; ring

/-- Variable polynomial `X v` has `ratPolyBitSize (X v) = 2`. -/
theorem ratPolyBitSize_X {σ : Type} (v : σ) :
    ratPolyBitSize (MvPolynomial.X v : MvPolynomial σ ℚ) = 2 := by
  have h : (MvPolynomial.X v : MvPolynomial σ ℚ) = MvPolynomial.X v * MvPolynomial.C 1 := by simp
  rw [h, ratPolyBitSize_X_mul, ratPolyBitSize_C_of_ne_zero one_ne_zero, ratBitSize_one]

/-- Injective variable renaming preserves `ratPolyBitSize`. -/
theorem ratPolyBitSize_rename_eq {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℚ) :
    ratPolyBitSize (MvPolynomial.rename f p) = ratPolyBitSize p := by
  classical
  unfold ratPolyBitSize
  have hsupp : (MvPolynomial.rename f p).support =
      p.support.image (Finsupp.mapDomain f) := by
    ext m
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hm
      have hren : MvPolynomial.rename f p =
          ∑ a ∈ p.support, MvPolynomial.monomial (Finsupp.mapDomain f a) (p.coeff a) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        exact MvPolynomial.rename_monomial f a (p.coeff a)
      rw [hren, MvPolynomial.coeff_sum] at hm
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases heq : Finsupp.mapDomain f a = m
      · exact ⟨a, MvPolynomial.mem_support_iff.mp ha, heq⟩
      · simp [heq] at hne
    · rintro ⟨m', hm', rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain f hf]
      exact hm'
  rw [hsupp, Finset.sum_image (fun a _ b _ h => Finsupp.mapDomain_injective hf h)]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_rename_mapDomain f hf]

/-! ## Section 2: Binary Value Principle `BVP_n` & `Ext-PC_R^sqrt` Proof Systems -/

/-- Booleanity axiom `x_i^2 - x_i` over ring `R`. -/
noncomputable def boolAxiomPoly (R : Type) [CommRing R] {n : Nat} (i : Fin n) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.X i ^ 2 - MvPolynomial.X i

/-- Binary Value Principle polynomial `BVP_n = 1 + ∑_{i < n} 2^i x_i` (Alekseev Def. 8). -/
noncomputable def bvpPoly (R : Type) [CommRing R] (n : Nat) : MvPolynomial (Fin n) R :=
  1 + ∑ i : Fin n, MvPolynomial.C ((2 : R) ^ i.val) * MvPolynomial.X i

/-- Axiom list of `BVP_n`: `{1 + ∑ 2^i x_i} ∪ {x_i^2 - x_i : i < n}`. -/
noncomputable def bvpAxioms (R : Type) [CommRing R] (n : Nat) : List (MvPolynomial (Fin n) R) :=
  bvpPoly R n :: (List.finRange n).map (boolAxiomPoly R)

/-- Squared Binary Value Principle axioms `{(1 + ∑ 2^i x_i)^2} ∪ {x_i^2 - x_i}` (Alekseev Thm. 22). -/
noncomputable def bvpSqAxioms (R : Type) [CommRing R] (n : Nat) : List (MvPolynomial (Fin n) R) :=
  bvpPoly R n ^ 2 :: (List.finRange n).map (boolAxiomPoly R)

/-- Binary digit assignment `b_i ∈ {0, 1} ⊆ ℤ` representing `k : Nat` in `n` bits. -/
def natToBitVec (n k : Nat) (i : Fin n) : ℤ :=
  if Nat.testBit k i.val then 1 else 0

/-- Every Boolean axiom `x_i^2 - x_i` vanishes at `natToBitVec n k`. -/
theorem boolAxiomPoly_eval_natToBitVec (n k : Nat) (i : Fin n) :
    MvPolynomial.eval (natToBitVec n k) (boolAxiomPoly ℤ i) = 0 := by
  unfold boolAxiomPoly natToBitVec
  cases Nat.testBit k i.val <;> simp

/-- Binary reconstruction `∑_{i < n} 2^i · testBit(k, i) = k % 2^n` over `Nat`. -/
private theorem sum_two_pow_testBit (n k : Nat) :
    (∑ i : Fin n, 2 ^ i.val * (if Nat.testBit k i.val then 1 else 0)) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 : 2 ^ (0 : Fin (m + 1)).val * (if Nat.testBit k (0 : Fin (m + 1)).val then 1 else 0) =
          k % 2 := by
        simp only [Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
        by_cases h : k % 2 = 1
        · simp [h]
        · have h0 : k % 2 = 0 := by omega
          simp [h0]
      have hrest :
          (∑ x : Fin m, 2 ^ (x.succ.val) * (if Nat.testBit k x.succ.val then 1 else 0)) =
            2 * (∑ x : Fin m, 2 ^ x.val * (if Nat.testBit (k / 2) x.val then 1 else 0)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [Fin.val_succ, pow_succ', Nat.testBit_succ]
        ring
      rw [h0, hrest, ih (k / 2)]
      have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      have hmod : k % 2 ^ (m + 1) = k % 2 + 2 * ((k / 2) % 2 ^ m) := by
        rw [pow_succ', Nat.mod_mul]
      omega

/-- Evaluating `bvpPoly ℤ n` at `natToBitVec n k` (`k < 2 ^ n`) yields `k + 1`. -/
theorem bvpPoly_eval_natToBitVec {n k : Nat} (hk : k < 2 ^ n) :
    MvPolynomial.eval (natToBitVec n k) (bvpPoly ℤ n) = (k + 1 : ℤ) := by
  unfold bvpPoly
  simp only [map_add, map_one, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hsum : (∑ i : Fin n, (2 : ℤ) ^ i.val * natToBitVec n k i) =
      ((∑ i : Fin n, 2 ^ i.val * (if Nat.testBit k i.val then 1 else 0) : Nat) : ℤ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    unfold natToBitVec
    cases Nat.testBit k i.val <;> simp
  rw [hsum, sum_two_pow_testBit, Nat.mod_eq_of_lt hk]
  omega

/-- Evaluating `bvpPoly ℤ n ^ 2` at `natToBitVec n k` (`k < 2 ^ n`) yields `(k + 1) ^ 2`. -/
theorem bvpPoly_sq_eval_natToBitVec {n k : Nat} (hk : k < 2 ^ n) :
    MvPolynomial.eval (natToBitVec n k) (bvpPoly ℤ n ^ 2) = ((k + 1 : ℤ)) ^ 2 := by
  rw [map_pow, bvpPoly_eval_natToBitVec hk]

/-- Unsatisfiability of `bvpAxioms R n` over any linearly ordered commutative ring (e.g. `ℤ`, `ℚ`). -/
theorem bvpAxioms_unsat {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : Nat) (x : Fin n → R) :
    ¬ ∀ f ∈ bvpAxioms R n, MvPolynomial.eval x f = 0 := by
  intro hall
  have hbool : ∀ i : Fin n, 0 ≤ x i := by
    intro i
    have hi : boolAxiomPoly R i ∈ bvpAxioms R n :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have h0 := hall _ hi
    unfold boolAxiomPoly at h0
    simp only [map_sub, map_pow, MvPolynomial.eval_X] at h0
    have hsq : x i = x i ^ 2 := by linarith
    rw [hsq]
    exact sq_nonneg (x i)
  have hbvp : MvPolynomial.eval x (bvpPoly R n) = 0 := hall _ List.mem_cons_self
  unfold bvpPoly at hbvp
  simp only [map_add, map_one, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hbvp
  have hsum : 0 ≤ ∑ i : Fin n, (2 : R) ^ i.val * x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (hbool i)
  linarith

/-- Single derivation step in Extended Polynomial Calculus (`Ext-PC_R^sqrt` / `Ext-PC_R`). -/
inductive ExtPCStep (R : Type) [CommRing R] (n m : Nat) where
  -- Original axiom `axioms[j]` lifted into `R[x_0..x_{n-1}, y_0..y_{m-1}]`.
  | origAxiom (j : Nat)
  -- Extension axiom `y_k - Q_k(x, y_0..y_{k-1})`.
  | extAxiom (k : Fin m)
  -- Linear combination `α · R_j + β · R_k`.
  | linComb (j k : Nat) (α β : R)
  -- Variable multiplication `X v · R_k` (`v : Fin n ⊕ Fin m`).
  | mulVar (v : Fin n ⊕ Fin m) (k : Nat)
  -- Square-root derivation: produces `p` provided `p ^ 2 = R_k` (gated by `allowSqrt`).
  | sqrt (k : Nat) (p : MvPolynomial (Fin n ⊕ Fin m) R)

/-- Acyclicity of extension definitions: `Q_j` only mentions extension variables `y_k` with `k < j`. -/
def ExtDefsAcyclic {R : Type} [CommRing R] {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) : Prop :=
  ∀ (j k : Fin m), Sum.inr k ∈ (extDefs j).vars → k.val < j.val

/-- Depth-3 affine extension predicate for `ΣΠΣ-PC_R` (Alekseev Def. 18): every `Q_j` has total
degree `≤ 1` and depends exclusively on the original variables `x_0, ..., x_{n-1}`. -/
def IsSigmaPiSigma {R : Type} [CommRing R] {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) : Prop :=
  ∀ j : Fin m, (extDefs j).totalDegree ≤ 1 ∧ ∀ k : Fin m, Sum.inr k ∉ (extDefs j).vars

/-- Every `ΣΠΣ-PC_R` extension family is automatically acyclic. -/
theorem IsSigmaPiSigma.acyclic {R : Type} [CommRing R] {n m : Nat}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R} (h : IsSigmaPiSigma extDefs) :
    ExtDefsAcyclic extDefs :=
  fun j k hk => absurd hk ((h j).2 k)

/-- Extension axiom polynomial `y_k - Q_k`. -/
noncomputable def extAxiomPoly {R : Type} [CommRing R] {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) (k : Fin m) :
    MvPolynomial (Fin n ⊕ Fin m) R :=
  MvPolynomial.X (Sum.inr k) - extDefs k

/-- Evaluate a single `ExtPCStep` against `axioms`, `extDefs`, and previously derived lines `acc`. -/
noncomputable def extPCEvalStep {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) :
    ExtPCStep R n m → MvPolynomial (Fin n ⊕ Fin m) R
  | .origAxiom j => MvPolynomial.rename Sum.inl (axioms.getD j 0)
  | .extAxiom k => extAxiomPoly extDefs k
  | .linComb j k α β => MvPolynomial.C α * acc.getD j 0 + MvPolynomial.C β * acc.getD k 0
  | .mulVar v k => MvPolynomial.X v * acc.getD k 0
  | .sqrt _ p => p

/-- Validity predicate for a single `ExtPCStep` (gating `.sqrt` by `allowSqrt`). -/
def extPCStepValid {R : Type} [CommRing R] (allowSqrt : Bool) {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) : ExtPCStep R n m → Prop
  | .origAxiom j => j < axioms.length
  | .extAxiom _ => True
  | .linComb j k _ _ => j < acc.length ∧ k < acc.length
  | .mulVar _ k => k < acc.length
  | .sqrt k p => allowSqrt = true ∧ k < acc.length ∧ p ^ 2 = acc.getD k 0

/-- Execute a list of `ExtPCStep`s, appending each derived line to `acc`. -/
noncomputable def extPCRun {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) :
    List (MvPolynomial (Fin n ⊕ Fin m) R) → List (ExtPCStep R n m) →
      List (MvPolynomial (Fin n ⊕ Fin m) R)
  | acc, [] => acc
  | acc, s :: ss => extPCRun axioms extDefs (acc ++ [extPCEvalStep axioms extDefs acc s]) ss

/-- Sequential validity predicate for a list of `ExtPCStep`s. -/
def extPCStepsValid {R : Type} [CommRing R] (allowSqrt : Bool) {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) :
    List (MvPolynomial (Fin n ⊕ Fin m) R) → List (ExtPCStep R n m) → Prop
  | _, [] => True
  | acc, s :: ss =>
      extPCStepValid allowSqrt axioms acc s ∧
      extPCStepsValid allowSqrt axioms extDefs
        (acc ++ [extPCEvalStep axioms extDefs acc s]) ss

/-- Length of `extPCRun` equals `acc.length + steps.length`. -/
theorem extPCRun_length {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) (steps : List (ExtPCStep R n m)) :
    (extPCRun axioms extDefs acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [extPCRun]
  | cons s ss ih =>
      simp only [extPCRun, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prefix preservation of `extPCRun`: appending steps preserves all earlier lines. -/
theorem extPCRun_append {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) (s₁ s₂ : List (ExtPCStep R n m)) :
    extPCRun axioms extDefs acc (s₁ ++ s₂) =
      extPCRun axioms extDefs (extPCRun axioms extDefs acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih _

/-- Composition lemma for `extPCStepsValid` over `s₁ ++ s₂`. -/
theorem extPCStepsValid_append {R : Type} [CommRing R] {allowSqrt : Bool} {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) (s₁ s₂ : List (ExtPCStep R n m)) :
    extPCStepsValid allowSqrt axioms extDefs acc (s₁ ++ s₂) ↔
      extPCStepsValid allowSqrt axioms extDefs acc s₁ ∧
      extPCStepsValid allowSqrt axioms extDefs (extPCRun axioms extDefs acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => simp [extPCStepsValid, extPCRun]
  | cons s ss ih =>
      simp only [List.cons_append, extPCStepsValid, extPCRun, ih, and_assoc]

/-- Earlier lines in `acc` are preserved verbatim at their indices after `extPCRun`. -/
theorem extPCRun_getD_prefix {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) (steps : List (ExtPCStep R n m))
    {i : Nat} (hi : i < acc.length) :
    (extPCRun axioms extDefs acc steps).getD i 0 = acc.getD i 0 := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [extPCRun]
      rw [ih (acc ++ [extPCEvalStep axioms extDefs acc s]) (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- General derivation in `Ext-PC_R` (`allowSqrt = false`) or `Ext-PC_R^sqrt` (`allowSqrt = true`)
from `axioms` to `target ∈ R[x_0..x_{n-1}]`. -/
structure ExtPCDeriv (R : Type) [CommRing R] (allowSqrt : Bool) {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (target : MvPolynomial (Fin n) R) where
  -- Number of extension variables `y_0, ..., y_{m-1}`.
  numExt : Nat
  -- Acyclic extension definitions `Q_j ∈ R[x, y_0..y_{j-1}]`.
  extDefs : Fin numExt → MvPolynomial (Fin n ⊕ Fin numExt) R
  -- Acyclicity witness for `extDefs`.
  extAcyclic : ExtDefsAcyclic extDefs
  -- Sequence of derivation steps.
  steps : List (ExtPCStep R n numExt)
  -- Sequential validity of all steps.
  valid : extPCStepsValid allowSqrt axioms extDefs [] steps
  -- Final derived polynomial equals `target` embedded into `R[x, y]`.
  last_eq : (extPCRun axioms extDefs [] steps).getLast? =
    some (MvPolynomial.rename Sum.inl target)

/-- Refutation in `Ext-PC_R` or `Ext-PC_R^sqrt`: derivation of a nonzero constant `M ∈ R`. -/
structure ExtPCRefutation (R : Type) [CommRing R] (allowSqrt : Bool) {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  -- Nonzero constant derived on the last line.
  finalConst : R
  -- Nonzero witness `finalConst ≠ 0`.
  finalConst_ne_zero : finalConst ≠ 0
  -- Underlying derivation of `C finalConst`.
  deriv : ExtPCDeriv R allowSqrt axioms (MvPolynomial.C finalConst)

/-- Depth-3 `ΣΠΣ-PC_R` derivation (`allowSqrt = false` and affine original-variable extensions). -/
structure SigmaPiSigmaDeriv (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (target : MvPolynomial (Fin n) R) where
  -- Underlying square-root-free `Ext-PC_R` derivation.
  deriv : ExtPCDeriv R false axioms target
  -- Every extension definition is affine linear strictly in the original variables.
  isSigmaPiSigma : IsSigmaPiSigma deriv.extDefs

/-- Depth-3 `ΣΠΣ-PC_R` refutation. -/
structure SigmaPiSigmaRefutation (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  -- Underlying square-root-free `Ext-PC_R` refutation.
  ref : ExtPCRefutation R false axioms
  -- Every extension definition is affine linear strictly in the original variables.
  isSigmaPiSigma : IsSigmaPiSigma ref.deriv.extDefs

/-- Derived polynomial lines of an `ExtPCDeriv`. -/
noncomputable def ExtPCDeriv.lines {R : Type} [CommRing R] {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : ExtPCDeriv R allowSqrt axioms target) :
    List (MvPolynomial (Fin n ⊕ Fin π.numExt) R) :=
  extPCRun axioms π.extDefs [] π.steps

/-- Scalar bit-size charged to a single integer `ExtPCStep` (zero except for `linComb`). -/
def intStepScalarSize {n m : Nat} : ExtPCStep ℤ n m → Nat
  | .linComb _ _ α β => intBitSize α + intBitSize β
  | _ => 0

/-- Scalar bit-size charged to a single rational `ExtPCStep` (zero except for `linComb`). -/
def ratStepScalarSize {n m : Nat} : ExtPCStep ℚ n m → Nat
  | .linComb _ _ α β => ratBitSize α + ratBitSize β
  | _ => 0

/-- Line-only bit-size `Size_lines(π) = ∑_l Size(R_l)` of an integer `ExtPCDeriv` (Alekseev Def. 5). -/
noncomputable def ExtPCDeriv.intSizeLines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℤ)} {target : MvPolynomial (Fin n) ℤ}
    (π : ExtPCDeriv ℤ allowSqrt axioms target) : Nat :=
  (π.lines.map intPolyBitSize).sum

/-- Full bit-size `Size_full(π) = Size_lines(π) + ∑_{linComb} (Size(α) + Size(β))` over `ℤ`. -/
noncomputable def ExtPCDeriv.intSizeFull {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℤ)} {target : MvPolynomial (Fin n) ℤ}
    (π : ExtPCDeriv ℤ allowSqrt axioms target) : Nat :=
  π.intSizeLines + (π.steps.map intStepScalarSize).sum

/-- Line-only bit-size `Size_lines(π) = ∑_l Size(R_l)` of a rational `ExtPCDeriv` (Alekseev Def. 5). -/
noncomputable def ExtPCDeriv.ratSizeLines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : Nat :=
  (π.lines.map ratPolyBitSize).sum

/-- Full bit-size `Size_full(π) = Size_lines(π) + ∑_{linComb} (Size(α) + Size(β))` over `ℚ`. -/
noncomputable def ExtPCDeriv.ratSizeFull {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : Nat :=
  π.ratSizeLines + (π.steps.map ratStepScalarSize).sum

/-- Line-only bit-size of an integer `ExtPCRefutation`. -/
noncomputable def ExtPCRefutation.intSizeLines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℤ)} (π : ExtPCRefutation ℤ allowSqrt axioms) : Nat :=
  π.deriv.intSizeLines

/-- Full (scalar-charged) bit-size of an integer `ExtPCRefutation`. -/
noncomputable def ExtPCRefutation.intSizeFull {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℤ)} (π : ExtPCRefutation ℤ allowSqrt axioms) : Nat :=
  π.deriv.intSizeFull

/-- Line-only bit-size of a rational `ExtPCRefutation`. -/
noncomputable def ExtPCRefutation.ratSizeLines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} (π : ExtPCRefutation ℚ allowSqrt axioms) : Nat :=
  π.deriv.ratSizeLines

/-- Full (scalar-charged) bit-size of a rational `ExtPCRefutation`. -/
noncomputable def ExtPCRefutation.ratSizeFull {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} (π : ExtPCRefutation ℚ allowSqrt axioms) : Nat :=
  π.deriv.ratSizeFull

/-! ### Constructive Extension Evaluation & Unconditional Soundness -/

/-- Well-founded evaluation of acyclic extension definitions `extDefs` at base assignment `b`. -/
noncomputable def evalExtValsAux {R : Type} [CommRing R] {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) (b : Fin n → R) :
    (k : Nat) → k < m → R
  | k, hk =>
      MvPolynomial.eval
        (Sum.elim b fun j : Fin m =>
          if hlt : j.val < k then evalExtValsAux extDefs b j.val (Nat.lt_trans hlt hk) else 0)
        (extDefs ⟨k, hk⟩)
termination_by k => k

/-- Evaluate acyclic extension variables `y_0, ..., y_{m-1}` recursively from base assignment `b`. -/
noncomputable def evalExtVals {R : Type} [CommRing R] {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) (b : Fin n → R) (j : Fin m) : R :=
  evalExtValsAux extDefs b j.val j.isLt

/-- Two assignments agreeing on `p.vars` evaluate `p` to the same ring element. -/
private theorem mvPoly_eval_congr_vars {R σ : Type} [CommRing R] (p : MvPolynomial σ R)
    {f g : σ → R} (hfg : ∀ v ∈ p.vars, f v = g v) :
    MvPolynomial.eval f p = MvPolynomial.eval g p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have hv_vars : v ∈ p.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨d, hd, hv⟩
  rw [hfg v hv_vars]

/-- Exact fixed-point property: under `ExtDefsAcyclic extDefs`, `evalExtVals` satisfies
`c_j = Q_j(b, c)` for every `j : Fin m`. -/
theorem evalExtVals_spec {R : Type} [CommRing R] {n m : Nat}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R} (hacyc : ExtDefsAcyclic extDefs)
    (b : Fin n → R) (j : Fin m) :
    evalExtVals extDefs b j =
      MvPolynomial.eval (Sum.elim b (evalExtVals extDefs b)) (extDefs j) := by
  unfold evalExtVals
  conv_lhs => rw [evalExtValsAux]
  apply mvPoly_eval_congr_vars
  intro v hv
  cases v with
  | inl i => rfl
  | inr k =>
      have hlt : k.val < j.val := hacyc j k hv
      dsimp only [Sum.elim_inr]
      split_ifs
      rfl

/-- Every extension axiom `y_j - Q_j` evaluates to `0` at `Sum.elim b (evalExtVals extDefs b)`. -/
theorem extAxiomPoly_eval_evalExtVals {R : Type} [CommRing R] {n m : Nat}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R} (hacyc : ExtDefsAcyclic extDefs)
    (b : Fin n → R) (j : Fin m) :
    MvPolynomial.eval (Sum.elim b (evalExtVals extDefs b)) (extAxiomPoly extDefs j) = 0 := by
  unfold extAxiomPoly
  simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inr]
  rw [evalExtVals_spec hacyc b j, sub_self]

/-- Helper: every derived line in `extPCRun` inherits any ideal-closure invariant `P : R → Prop`
preserved by `0`, `R`-linear combinations, `R`-multiplication, and (if `allowSqrt`) square roots. -/
theorem extPCRun_preserves_invariant {R : Type} [CommRing R] {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R}
    (hacyc : ExtDefsAcyclic extDefs) (b : Fin n → R) (P : R → Prop)
    (hzero : P 0)
    (hadd : ∀ u v, P u → P v → P (u + v))
    (hmul : ∀ r u, P u → P (r * u))
    (hsqrt : allowSqrt = true → ∀ u, P (u ^ 2) → P u)
    (hax : ∀ f ∈ axioms, P (MvPolynomial.eval b f))
    {acc : List (MvPolynomial (Fin n ⊕ Fin m) R)} {steps : List (ExtPCStep R n m)}
    (hval : extPCStepsValid allowSqrt axioms extDefs acc steps)
    (hacc : ∀ g ∈ acc, P (MvPolynomial.eval (Sum.elim b (evalExtVals extDefs b)) g)) :
    ∀ g ∈ extPCRun axioms extDefs acc steps,
      P (MvPolynomial.eval (Sum.elim b (evalExtVals extDefs b)) g) := by
  let ev : MvPolynomial (Fin n ⊕ Fin m) R →+* R :=
    MvPolynomial.eval (Sum.elim b (evalExtVals extDefs b))
  induction steps generalizing acc with
  | nil => exact hacc
  | cons s ss ih =>
      rcases hval with ⟨hs, hss⟩
      refine ih hss ?_
      intro g hg
      rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hacc g hg
      · have hget : ∀ idx, idx < acc.length → P (ev (acc.getD idx 0)) := by
          intro idx hidx
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact hacc _ (List.getElem_mem hidx)
        cases s with
        | origAxiom j =>
            dsimp only [extPCStepValid] at hs
            dsimp only [extPCEvalStep]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
            have hren : MvPolynomial.eval (Sum.elim b (evalExtVals extDefs b))
                (MvPolynomial.rename Sum.inl (axioms[j]'hs)) =
                MvPolynomial.eval b (axioms[j]'hs) := by
              rw [MvPolynomial.eval_rename]
              rfl
            rw [hren]
            exact hax _ (List.getElem_mem hs)
        | extAxiom k =>
            dsimp only [extPCEvalStep]
            rw [extAxiomPoly_eval_evalExtVals hacyc b k]
            exact hzero
        | linComb j k α β =>
            rcases hs with ⟨hj, hk⟩
            dsimp only [extPCEvalStep]
            change P (ev (MvPolynomial.C α * acc.getD j 0 + MvPolynomial.C β * acc.getD k 0))
            rw [map_add, map_mul, map_mul]
            exact hadd _ _ (hmul _ _ (hget j hj)) (hmul _ _ (hget k hk))
        | mulVar v k =>
            dsimp only [extPCStepValid] at hs
            dsimp only [extPCEvalStep]
            change P (ev (MvPolynomial.X v * acc.getD k 0))
            rw [map_mul]
            exact hmul _ _ (hget k hs)
        | sqrt k p =>
            rcases hs with ⟨hallow, hk, hsq⟩
            dsimp only [extPCEvalStep]
            have hp2 : P (ev p ^ 2) := by
              rw [← map_pow, hsq]
              exact hget k hk
            exact hsqrt hallow _ hp2

/-- Unconditional soundness of `ExtPCDeriv` over any integral domain `R`. -/
theorem extPCDeriv_sound {R : Type} [CommRing R] [IsDomain R] {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : ExtPCDeriv R allowSqrt axioms target) (b : Fin n → R)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval b f = 0) :
    MvPolynomial.eval b target = 0 := by
  have hall := extPCRun_preserves_invariant π.extAcyclic b (fun r => r = 0)
    rfl (fun _ _ hu hv => by rw [hu, hv, add_zero]) (fun _ _ hu => by rw [hu, mul_zero])
    (fun _ _ hu => sq_eq_zero_iff.mp hu) hax π.valid (fun _ h => nomatch h)
  have hmem : MvPolynomial.rename Sum.inl target ∈ extPCRun axioms π.extDefs [] π.steps :=
    List.mem_of_getLast? π.last_eq
  have hev := hall _ hmem
  rwa [MvPolynomial.eval_rename] at hev

/-- Unconditional soundness of `ExtPCRefutation` over any integral domain `R`. -/
theorem extPCRefutation_sound {R : Type} [CommRing R] [IsDomain R] {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : ExtPCRefutation R allowSqrt axioms)
    (b : Fin n → R) (hax : ∀ f ∈ axioms, MvPolynomial.eval b f = 0) : False := by
  have h0 := extPCDeriv_sound π.deriv b hax
  rw [MvPolynomial.eval_C] at h0
  exact π.finalConst_ne_zero h0

/-! ## Section 3: Claim 10 Divisibility, Squared Divisibility, & `n = 2` Negative Control -/

/-- **Alekseev Claim 10 (Uniform `p ≤ 2 ^ n` Boundary):**
For EVERY prime `p ≤ 2 ^ n` and EVERY `Ext-PC_ℤ^sqrt` refutation of `BVP_n`, `p ∣ π.finalConst`. -/
theorem extPCInt_bvp_prime_dvd_finalConst {n : Nat}
    (π : ExtPCRefutation ℤ true (bvpAxioms ℤ n)) {p : Nat} (hp : p.Prime) (hple : p ≤ 2 ^ n) :
    (p : ℤ) ∣ π.finalConst := by
  have hk_lt : p - 1 < 2 ^ n := by
    have := hp.two_le; omega
  have hpk : ((p - 1 : Nat) + 1 : ℤ) = (p : ℤ) := by
    have := hp.two_le; omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hax : ∀ f ∈ bvpAxioms ℤ n, (p : ℤ) ∣ MvPolynomial.eval (natToBitVec n (p - 1)) f := by
    intro f hf
    rw [bvpAxioms, List.mem_cons] at hf
    rcases hf with rfl | hbool
    · rw [bvpPoly_eval_natToBitVec hk_lt, hpk]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbool
      rw [boolAxiomPoly_eval_natToBitVec]
      exact dvd_zero _
  have hall := extPCRun_preserves_invariant π.deriv.extAcyclic (natToBitVec n (p - 1))
    (fun z => (p : ℤ) ∣ z) (dvd_zero _) (fun _ _ => dvd_add) (fun r _ hu => dvd_mul_of_dvd_right hu r)
    (fun _ u hsq => by
      rw [sq] at hsq
      rcases hpZ.dvd_or_dvd hsq with h | h <;> exact h)
    hax π.deriv.valid (fun _ h => nomatch h)
  have hmem : MvPolynomial.rename Sum.inl (MvPolynomial.C π.finalConst) ∈
      extPCRun (bvpAxioms ℤ n) π.deriv.extDefs [] π.deriv.steps :=
    List.mem_of_getLast? π.deriv.last_eq
  have hd := hall _ hmem
  rwa [MvPolynomial.eval_rename, MvPolynomial.eval_C] at hd

/-- Natural-number divisibility form of Claim 10: `p ∣ π.finalConst.natAbs`. -/
theorem extPCInt_bvp_prime_dvd_natAbs {n : Nat}
    (π : ExtPCRefutation ℤ true (bvpAxioms ℤ n)) {p : Nat} (hp : p.Prime) (hple : p ≤ 2 ^ n) :
    p ∣ π.finalConst.natAbs :=
  Int.natCast_dvd.mp (extPCInt_bvp_prime_dvd_finalConst π hp hple)

/-- Without the square-root rule (`allowSqrt = false`), EVERY `1 ≤ m ≤ 2 ^ n` (including composite
prime powers such as `4` at `n = 2`) divides `π.finalConst`. -/
theorem extPCInt_noSqrt_bvp_all_dvd_finalConst {n : Nat}
    (π : ExtPCRefutation ℤ false (bvpAxioms ℤ n)) {m : Nat} (hm1 : 1 ≤ m) (hmle : m ≤ 2 ^ n) :
    (m : ℤ) ∣ π.finalConst := by
  have hk_lt : m - 1 < 2 ^ n := by omega
  have hmk : ((m - 1 : Nat) + 1 : ℤ) = (m : ℤ) := by omega
  have hax : ∀ f ∈ bvpAxioms ℤ n, (m : ℤ) ∣ MvPolynomial.eval (natToBitVec n (m - 1)) f := by
    intro f hf
    rw [bvpAxioms, List.mem_cons] at hf
    rcases hf with rfl | hbool
    · rw [bvpPoly_eval_natToBitVec hk_lt, hmk]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbool
      rw [boolAxiomPoly_eval_natToBitVec]
      exact dvd_zero _
  have hall := extPCRun_preserves_invariant π.deriv.extAcyclic (natToBitVec n (m - 1))
    (fun z => (m : ℤ) ∣ z) (dvd_zero _) (fun _ _ => dvd_add) (fun r _ hu => dvd_mul_of_dvd_right hu r)
    (fun h => by cases h) hax π.deriv.valid (fun _ h => nomatch h)
  have hmem : MvPolynomial.rename Sum.inl (MvPolynomial.C π.finalConst) ∈
      extPCRun (bvpAxioms ℤ n) π.deriv.extDefs [] π.deriv.steps :=
    List.mem_of_getLast? π.deriv.last_eq
  have hd := hall _ hmem
  rwa [MvPolynomial.eval_rename, MvPolynomial.eval_C] at hd

/-- **Alekseev Theorem 22 (Integer Claim, App. D):**
In any square-root-free `Ext-PC_ℤ` derivation of `M · BVP_n` from `(BVP_n)^2` and Boolean axioms,
EVERY integer `1 ≤ m ≤ 2 ^ n` divides `M`. -/
theorem extPCInt_noSqrt_bvpSq_dvd_mult {n : Nat} {M : ℤ}
    (π : ExtPCDeriv ℤ false (bvpSqAxioms ℤ n) (MvPolynomial.C M * bvpPoly ℤ n))
    {m : Nat} (hm1 : 1 ≤ m) (hmle : m ≤ 2 ^ n) :
    (m : ℤ) ∣ M := by
  have hk_lt : m - 1 < 2 ^ n := by omega
  have hmk : ((m - 1 : Nat) + 1 : ℤ) = (m : ℤ) := by omega
  have hax : ∀ f ∈ bvpSqAxioms ℤ n,
      ((m : ℤ) ^ 2) ∣ MvPolynomial.eval (natToBitVec n (m - 1)) f := by
    intro f hf
    rw [bvpSqAxioms, List.mem_cons] at hf
    rcases hf with rfl | hbool
    · rw [bvpPoly_sq_eval_natToBitVec hk_lt, hmk]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbool
      rw [boolAxiomPoly_eval_natToBitVec]
      exact dvd_zero _
  have hall := extPCRun_preserves_invariant π.extAcyclic (natToBitVec n (m - 1))
    (fun z => (m : ℤ) ^ 2 ∣ z) (dvd_zero _) (fun _ _ => dvd_add)
    (fun r _ hu => dvd_mul_of_dvd_right hu r) (fun h => by cases h)
    hax π.valid (fun _ h => nomatch h)
  have hmem : MvPolynomial.rename Sum.inl (MvPolynomial.C M * bvpPoly ℤ n) ∈
      extPCRun (bvpSqAxioms ℤ n) π.extDefs [] π.steps :=
    List.mem_of_getLast? π.last_eq
  have hd := hall _ hmem
  rw [MvPolynomial.eval_rename] at hd
  have hev : MvPolynomial.eval
      (Sum.elim (natToBitVec n (m - 1)) (evalExtVals π.extDefs (natToBitVec n (m - 1))) ∘ Sum.inl)
      (MvPolynomial.C M * bvpPoly ℤ n) = M * (m : ℤ) := by
    change MvPolynomial.eval (natToBitVec n (m - 1)) (MvPolynomial.C M * bvpPoly ℤ n) = M * (m : ℤ)
    rw [map_mul, MvPolynomial.eval_C, bvpPoly_eval_natToBitVec hk_lt, hmk]
  rw [hev] at hd
  rcases hd with ⟨q, hq⟩
  have hm0 : (m : ℤ) ≠ 0 := by omega
  refine ⟨q, ?_⟩
  have hq' : M * (m : ℤ) = ((m : ℤ) * q) * (m : ℤ) := by
    calc
      M * (m : ℤ) = (m : ℤ) ^ 2 * q := hq
      _ = ((m : ℤ) * q) * (m : ℤ) := by ring
  exact mul_right_cancel₀ hm0 hq'

/-! ### Explicit `n = 2`, `M = 6` (`4 ∤ 6`) Negative Control for Square-Root Prime-Power Failure -/

-- Explicit 14-step `Ext-PC_ℤ^sqrt` derivation of `6 = 0` from `BVP_2` (`1 + x_0 + 2 x_1 = 0`,
-- `x_0^2 - x_0 = 0`, `x_1^2 - x_1 = 0`), via the exact identity
-- `36 = (36 - 18 x_0 - 24 x_1 + 15 x_0 x_1) G + (18 - 15 x_1)(x_0^2 - x_0) + (48 - 30 x_0)(x_1^2 - x_1)`
-- followed by `√36 = 6`.
private noncomputable def bvp2SqrtSteps : List (ExtPCStep ℤ 2 0) :=
  let x0 : Fin 2 ⊕ Fin 0 := Sum.inl 0
  let x1 : Fin 2 ⊕ Fin 0 := Sum.inl 1
  [ .origAxiom 0,               -- 0: G = 1 + x_0 + 2 x_1
    .origAxiom 1,               -- 1: B0 = x_0^2 - x_0
    .origAxiom 2,               -- 2: B1 = x_1^2 - x_1
    .mulVar x0 0,               -- 3: x_0 * G
    .mulVar x1 0,               -- 4: x_1 * G
    .mulVar x1 3,               -- 5: x_1 * x_0 * G
    .mulVar x1 1,               -- 6: x_1 * B0
    .mulVar x0 2,               -- 7: x_0 * B1
    .linComb 0 3 36 (-18),      -- 8: (36 - 18 x_0) * G
    .linComb 4 5 (-24) 15,      -- 9: (-24 x_1 + 15 x_0 x_1) * G
    .linComb 8 9 1 1,           -- 10: H * G
    .linComb 1 6 18 (-15),      -- 11: (18 - 15 x_1) * B0
    .linComb 2 7 48 (-30),      -- 12: (48 - 30 x_0) * B1
    .linComb 10 11 1 1,         -- 13: H * G + (18 - 15 x_1) * B0
    .linComb 13 12 1 1,         -- 14: C 36
    .sqrt 14 (MvPolynomial.C 6) -- 15: C 6
  ]

private theorem bvp2_identity :
    let x0 : MvPolynomial (Fin 2 ⊕ Fin 0) ℤ := MvPolynomial.X (Sum.inl 0)
    let x1 : MvPolynomial (Fin 2 ⊕ Fin 0) ℤ := MvPolynomial.X (Sum.inl 1)
    let G : MvPolynomial (Fin 2 ⊕ Fin 0) ℤ := 1 + x0 + 2 * x1
    let B0 : MvPolynomial (Fin 2 ⊕ Fin 0) ℤ := x0 ^ 2 - x0
    let B1 : MvPolynomial (Fin 2 ⊕ Fin 0) ℤ := x1 ^ 2 - x1
    (MvPolynomial.C 36 * G + MvPolynomial.C (-18) * (x0 * G) +
      (MvPolynomial.C (-24) * (x1 * G) + MvPolynomial.C 15 * (x1 * (x0 * G)))) +
      (MvPolynomial.C 18 * B0 + MvPolynomial.C (-15) * (x1 * B0)) +
      (MvPolynomial.C 48 * B1 + MvPolynomial.C (-30) * (x0 * B1)) =
      MvPolynomial.C 36 := by
  intro x0 x1 G B0 B1
  dsimp only [G, B0, B1]
  have hc : ∀ k : ℤ, MvPolynomial.C k = (k : MvPolynomial (Fin 2 ⊕ Fin 0) ℤ) := fun _ => rfl
  simp only [map_ofNat, map_neg]
  ring

/-- **Negative Control (`bvp2_sqrt_refutation_six`):**
Constructs an explicit `Ext-PC_ℤ^sqrt` refutation of `BVP_2` ending in `finalConst = 6`, so
`4 ∤ finalConst` (proving prime-power divisibility fails once `√` is present, in contrast to
`extPCInt_noSqrt_bvp_all_dvd_finalConst` where `4 ∣ finalConst` holds for every square-root-free
refutation of `BVP_2`). -/
noncomputable def bvp2_sqrt_refutation_six : ExtPCRefutation ℤ true (bvpAxioms ℤ 2) where
  finalConst := 6
  finalConst_ne_zero := by norm_num
  deriv :=
    { numExt := 0
      extDefs := fun k => Fin.elim0 k
      extAcyclic := fun k => Fin.elim0 k
      steps := bvp2SqrtSteps
      valid := by
        have hlen : (bvpAxioms ℤ 2).length = 3 := by simp [bvpAxioms]
        have hg : MvPolynomial.rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0) (bvpPoly ℤ 2) =
            1 + MvPolynomial.X (Sum.inl 0) + 2 * MvPolynomial.X (Sum.inl 1) := by
          unfold bvpPoly
          rw [Fin.sum_univ_two]
          simp [map_add, map_mul, map_one, map_ofNat]
          ring
        have hb0 : MvPolynomial.rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0) (boolAxiomPoly ℤ 0) =
            MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inl 0) := by
          simp [boolAxiomPoly]
        have hb1 : MvPolynomial.rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0) (boolAxiomPoly ℤ 1) =
            MvPolynomial.X (Sum.inl 1) ^ 2 - MvPolynomial.X (Sum.inl 1) := by
          simp [boolAxiomPoly]
        have ha0 : (bvpAxioms ℤ 2).getD 0 0 = bvpPoly ℤ 2 := rfl
        have ha1 : (bvpAxioms ℤ 2).getD 1 0 = boolAxiomPoly ℤ 0 := by
          simp [bvpAxioms, List.finRange_succ]
        have ha2 : (bvpAxioms ℤ 2).getD 2 0 = boolAxiomPoly ℤ 1 := by
          simp [bvpAxioms, List.finRange_succ]
        unfold bvp2SqrtSteps
        simp only [extPCStepsValid, extPCStepValid, extPCEvalStep, List.nil_append, List.cons_append,
          List.length_cons, List.length_nil, hlen, ha0, ha1, ha2, hg, hb0, hb1,
          List.getD_cons_zero, List.getD_cons_succ, one_mul, map_one, true_and, and_true]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
        rw [bvp2_identity]
        rw [← map_pow]
        norm_num
      last_eq := by
        unfold bvp2SqrtSteps
        simp [extPCRun, extPCEvalStep]
        exact (map_ofNat (MvPolynomial.rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0)) 6).symm }

/-- Explicit prime-power separation witness on `BVP_2`: `Ext-PC_ℤ^sqrt` derives `6` (`4 ∤ 6`),
whereas EVERY square-root-free `Ext-PC_ℤ` refutation of `BVP_2` satisfies `4 ∣ finalConst`. -/
theorem bvp2_sqrt_vs_noSqrt_prime_power_contrast :
    (bvp2_sqrt_refutation_six.finalConst = 6 ∧ ¬ ((4 : ℤ) ∣ bvp2_sqrt_refutation_six.finalConst)) ∧
    (∀ π : ExtPCRefutation ℤ false (bvpAxioms ℤ 2), (4 : ℤ) ∣ π.finalConst) :=
  ⟨⟨rfl, by norm_num [bvp2_sqrt_refutation_six]⟩,
    fun π => extPCInt_noSqrt_bvp_all_dvd_finalConst π (by norm_num) (by norm_num)⟩

/-! ## Section 4: Elementary Erdős–Chebyshev Primorial & Alekseev Theorem 9 -/

/-- Primorial `P(N) = ∏_{p ≤ N, p prime} p`. -/
def primorial (N : Nat) : Nat :=
  ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p

/-- Every primorial is strictly positive. -/
theorem primorial_pos (N : Nat) : 0 < primorial N := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

/-- Product of a finset of distinct primes dividing `M` divides `M`. -/
private theorem prod_distinct_primes_dvd {s : Finset Nat} {M : Nat}
    (hpr : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ M) : (∏ p ∈ s, p) ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hp_prime : p.Prime := hpr p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        have haux : ∀ t : Finset Nat, (∀ q ∈ t, Nat.Coprime p q) → Nat.Coprime p (∏ q ∈ t, q) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert a t ha iht =>
              intro hall
              rw [Finset.prod_insert ha]
              exact (hall a (Finset.mem_insert_self a t)).mul_right
                (iht fun q hq => hall q (Finset.mem_insert_of_mem hq))
        apply haux s
        intro q hq
        have hq_prime : q.Prime := hpr q (Finset.mem_insert_of_mem hq)
        have hne : p ≠ q := fun heq => hp (heq ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
        (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- If every prime `p ≤ N` divides `M`, then `primorial N ∣ M`. -/
theorem primorial_dvd_of_forall_prime_dvd {N M : Nat}
    (h : ∀ p, p.Prime → p ≤ N → p ∣ M) : primorial N ∣ M := by
  unfold primorial
  apply prod_distinct_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    have ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
    exact h p hpr (Finset.mem_Icc.mp hmem).2

/-- Elementary Erdős–Chebyshev bound on the central binomial coefficient:
`centralBinom m ≤ (2 * m) ^ (#primes ≤ sqrt (2 * m)) * primorial (2 * m)` for every `m ≥ 1`. -/
theorem centralBinom_le_pow_smallPrimes_mul_primorial {m : Nat} (hm : 1 ≤ m) :
    Nat.centralBinom m ≤
      (2 * m) ^ (((Finset.Icc 1 (Nat.sqrt (2 * m))).filter Nat.Prime).card) * primorial (2 * m) := by
  classical
  have hcb_ne : Nat.centralBinom m ≠ 0 := Nat.centralBinom_ne_zero m
  have h2m_pos : 0 < 2 * m := by omega
  have hfact := Nat.prod_factorization_pow_eq_self hcb_ne
  set S := (Nat.centralBinom m).primeFactors
  let S_small := S.filter (fun p => p ≤ Nat.sqrt (2 * m))
  let S_large := S.filter (fun p => ¬ p ≤ Nat.sqrt (2 * m))
  have hsplit : ∏ p ∈ S, p ^ ((Nat.centralBinom m).factorization p) =
      (∏ p ∈ S_small, p ^ ((Nat.centralBinom m).factorization p)) *
      (∏ p ∈ S_large, p ^ ((Nat.centralBinom m).factorization p)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ Nat.sqrt (2 * m))]
  have hsmall_sub : S_small ⊆ (Finset.Icc 1 (Nat.sqrt (2 * m))).filter Nat.Prime := by
    intro p hp
    have ⟨hpS, hple⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hple⟩, hpr⟩
  have hsmall_bd : ∏ p ∈ S_small, p ^ ((Nat.centralBinom m).factorization p) ≤
      (2 * m) ^ (((Finset.Icc 1 (Nat.sqrt (2 * m))).filter Nat.Prime).card) := by
    calc
      ∏ p ∈ S_small, p ^ ((Nat.centralBinom m).factorization p)
        ≤ ∏ _ ∈ S_small, (2 * m) := by
            apply Finset.prod_le_prod
            intro p _
            exact Nat.pow_factorization_choose_le h2m_pos
      _ = (2 * m) ^ S_small.card := Finset.prod_const _
      _ ≤ (2 * m) ^ (((Finset.Icc 1 (Nat.sqrt (2 * m))).filter Nat.Prime).card) :=
            Nat.pow_le_pow_right h2m_pos (Finset.card_le_card hsmall_sub)
  have hlarge_sub : S_large ⊆ (Finset.Icc 1 (2 * m)).filter Nat.Prime := by
    intro p hp
    have ⟨hpS, _⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hple : p ≤ 2 * m := by
      by_contra hgt
      have h0 := Nat.factorization_centralBinom_eq_zero_of_two_mul_lt (Nat.lt_of_not_ge hgt)
      exact (Finsupp.mem_support_iff.mp hpS) h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hple⟩, hpr⟩
  have hlarge_bd : ∏ p ∈ S_large, p ^ ((Nat.centralBinom m).factorization p) ≤ primorial (2 * m) := by
    calc
      ∏ p ∈ S_large, p ^ ((Nat.centralBinom m).factorization p)
        ≤ ∏ p ∈ S_large, p := by
            apply Finset.prod_le_prod
            intro p hp
            have ⟨hpS, hgt⟩ := Finset.mem_filter.mp hp
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
            have hsq : 2 * m < p ^ 2 := by
              have hlt : Nat.sqrt (2 * m) < p := Nat.lt_of_not_ge hgt
              have h1 := Nat.lt_succ_sqrt (2 * m)
              calc
                2 * m < (Nat.sqrt (2 * m) + 1) * (Nat.sqrt (2 * m) + 1) := h1
                _ ≤ p * p := Nat.mul_le_mul hlt hlt
                _ = p ^ 2 := (sq p).symm
            have hle1 : (Nat.centralBinom m).factorization p ≤ 1 :=
              Nat.factorization_choose_le_one hsq
            calc
              p ^ ((Nat.centralBinom m).factorization p) ≤ p ^ 1 :=
                Nat.pow_le_pow_right hpr.pos hle1
              _ = p := pow_one p
      _ ≤ ∏ p ∈ (Finset.Icc 1 (2 * m)).filter Nat.Prime, p := by
            apply Finset.prod_le_prod_of_subset_of_one_le hlarge_sub
            intro p hp _
            exact (Finset.mem_filter.mp hp).2.one_le
  calc
    Nat.centralBinom m
      = ∏ p ∈ S, p ^ ((Nat.centralBinom m).factorization p) := by
          simpa [Finsupp.prod, S, Nat.support_factorization] using hfact.symm
    _ = (∏ p ∈ S_small, p ^ ((Nat.centralBinom m).factorization p)) *
        (∏ p ∈ S_large, p ^ ((Nat.centralBinom m).factorization p)) := hsplit
    _ ≤ (2 * m) ^ (((Finset.Icc 1 (Nat.sqrt (2 * m))).filter Nat.Prime).card) *
        primorial (2 * m) := Nat.mul_le_mul hsmall_bd hlarge_bd

/-- Combined Erdős–Chebyshev inequality at `2 * m = 2 ^ n`:
`2 ^ (2 ^ n) ≤ 2 ^ (n * (1 + #primes ≤ sqrt (2 ^ n))) * primorial (2 ^ n)`. -/
theorem two_pow_two_pow_le_primorial_factor {n : Nat} (hn : 1 ≤ n) :
    2 ^ (2 ^ n) ≤
      2 ^ (n * (1 + ((Finset.Icc 1 (Nat.sqrt (2 ^ n))).filter Nat.Prime).card)) *
        primorial (2 ^ n) := by
  set m := 2 ^ (n - 1)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have h2m : 2 * m = 2 ^ n := by
    dsimp only [m]
    rw [← pow_succ']
    congr 1
    omega
  have h4 : 4 ^ m = 2 ^ (2 ^ n) := by
    calc
      4 ^ m = (2 ^ 2) ^ m := by norm_num
      _ = 2 ^ (2 * m) := (pow_mul 2 2 m).symm
      _ = 2 ^ (2 ^ n) := by rw [h2m]
  have hcb := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm_pos
  have hbd := centralBinom_le_pow_smallPrimes_mul_primorial hm_pos
  rw [h4, h2m] at hcb
  rw [h2m] at hbd
  calc
    2 ^ (2 ^ n)
      ≤ 2 ^ n * Nat.centralBinom m := hcb
    _ ≤ 2 ^ n * ((2 ^ n) ^ (((Finset.Icc 1 (Nat.sqrt (2 ^ n))).filter Nat.Prime).card) *
        primorial (2 ^ n)) := Nat.mul_le_mul_left _ hbd
    _ = 2 ^ (n * (1 + ((Finset.Icc 1 (Nat.sqrt (2 ^ n))).filter Nat.Prime).card)) *
        primorial (2 ^ n) := by
        rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one]

/-- Helper: `a < (b + 1) * (b + 1)` implies `Nat.sqrt a ≤ b`. -/
private theorem sqrt_le_of_lt_succ_sq {a b : Nat} (h : a < (b + 1) * (b + 1)) :
    Nat.sqrt a ≤ b := by
  by_contra hgt
  have hge : b + 1 ≤ Nat.sqrt a := Nat.lt_of_not_ge hgt
  have hsq : (b + 1) * (b + 1) ≤ Nat.sqrt a * Nat.sqrt a := Nat.mul_le_mul hge hge
  have hle : Nat.sqrt a * Nat.sqrt a ≤ a := Nat.sqrt_le a
  omega

/-- Helper bound `Nat.sqrt (2 ^ n) ≤ 2 ^ ((n + 1) / 2)`. -/
private theorem sqrt_two_pow_le (n : Nat) : Nat.sqrt (2 ^ n) ≤ 2 ^ ((n + 1) / 2) := by
  apply sqrt_le_of_lt_succ_sq
  set P := 2 ^ ((n + 1) / 2)
  have h1 : 2 ^ n ≤ P * P := by
    dsimp only [P]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : P * P < (P + 1) * (P + 1) := by nlinarith
  exact lt_of_le_of_lt h1 h2

/-- Elementary exponent inequality `n * (1 + 2 ^ ((n + 1) / 2)) ≤ 2 ^ (n - 1)` for all `n ≥ 10`. -/
private theorem erdos_chebyshev_exp_le {n : Nat} (hn : 10 ≤ n) :
    n * (1 + 2 ^ ((n + 1) / 2)) ≤ 2 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases h10 : n = 10
      · subst h10; norm_num
      · by_cases h11 : n = 11
        · subst h11; norm_num
        · have hge12 : 12 ≤ n := by omega
          have hih := ih (n - 2) (by omega) (by omega)
          have hhalf : (n + 1) / 2 = (n - 2 + 1) / 2 + 1 := by omega
          have hsub : n - 1 = (n - 2 - 1) + 2 := by omega
          rw [hhalf, pow_succ, hsub, pow_add]
          set P := 2 ^ ((n - 2 + 1) / 2)
          have h1 : n * (1 + P * 2) ≤ 4 * ((n - 2) * (1 + P)) := by
            have hP : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
            have h2n : n ≤ 2 * (n - 2) := by omega
            nlinarith
          exact le_trans h1 (by linarith)

/-- Helper: `primorial N` is bounded below by the product of any finset of primes `≤ N`. -/
private theorem prod_primes_le_primorial {N : Nat} (s : Finset Nat)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) : (∏ p ∈ s, p) ≤ primorial N := by
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have ⟨hpr, hle⟩ := hs p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le

/-- Helper: finite-set prime count bound for `k ≤ 22` using explicit subset inclusion. -/
private theorem card_primes_le_22_bounds :
    ((Finset.Icc 1 8).filter Nat.Prime).card ≤ 4 ∧
    ((Finset.Icc 1 11).filter Nat.Prime).card ≤ 5 ∧
    ((Finset.Icc 1 16).filter Nat.Prime).card ≤ 6 ∧
    ((Finset.Icc 1 22).filter Nat.Prime).card ≤ 8 := by
  have h1 : ((Finset.Icc 1 8).filter Nat.Prime) ⊆ {2, 3, 5, 7} := by
    intro p hp
    have ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
    interval_cases p <;> (try exact absurd hpr (by decide)) <;> decide
  have h2 : ((Finset.Icc 1 11).filter Nat.Prime) ⊆ {2, 3, 5, 7, 11} := by
    intro p hp
    have ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
    interval_cases p <;> (try exact absurd hpr (by decide)) <;> decide
  have h3 : ((Finset.Icc 1 16).filter Nat.Prime) ⊆ {2, 3, 5, 7, 11, 13} := by
    intro p hp
    have ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
    interval_cases p <;> (try exact absurd hpr (by decide)) <;> decide
  have h4 : ((Finset.Icc 1 22).filter Nat.Prime) ⊆ {2, 3, 5, 7, 11, 13, 17, 19} := by
    intro p hp
    have ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
    interval_cases p <;> (try exact absurd hpr (by decide)) <;> decide
  refine ⟨le_trans (Finset.card_le_card h1) (by decide),
    le_trans (Finset.card_le_card h2) (by decide),
    le_trans (Finset.card_le_card h3) (by decide),
    le_trans (Finset.card_le_card h4) (by decide)⟩

/-- Helper cancelling a power-of-two factor from `2 ^ (2 ^ n) ≤ 2 ^ E * P` when `E ≤ 2 ^ (n - 1)`. -/
private theorem two_pow_half_le_of_mul_bound {n E P : Nat} (hn : 1 ≤ n)
    (hE : E ≤ 2 ^ (n - 1)) (h : 2 ^ (2 ^ n) ≤ 2 ^ E * P) : 2 ^ (2 ^ (n - 1)) ≤ P := by
  have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_two]
  have hle : 2 ^ E * 2 ^ (2 ^ (n - 1)) ≤ 2 ^ E * P := by
    calc
      2 ^ E * 2 ^ (2 ^ (n - 1))
        ≤ 2 ^ (2 ^ (n - 1)) * 2 ^ (2 ^ (n - 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hE)
      _ = 2 ^ (2 ^ (n - 1) + 2 ^ (n - 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (2 ^ n) := by rw [← h2n]
      _ ≤ 2 ^ E * P := h
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by norm_num))

/-- **Elementary Erdős–Chebyshev Primorial Lower Bound (`two_pow_half_pow_le_primorial`):**
For EVERY `n ≥ 1`, `2 ^ (2 ^ (n - 1)) ≤ primorial (2 ^ n)`. Proved completely elementarily via
central binomial coefficients without PNT or Stirling's approximation. -/
theorem two_pow_half_pow_le_primorial {n : Nat} (hn : 1 ≤ n) :
    2 ^ (2 ^ (n - 1)) ≤ primorial (2 ^ n) := by
  by_cases h10 : 10 ≤ n
  · apply two_pow_half_le_of_mul_bound hn _ (two_pow_two_pow_le_primorial_factor hn)
    have hcard : ((Finset.Icc 1 (Nat.sqrt (2 ^ n))).filter Nat.Prime).card ≤ 2 ^ ((n + 1) / 2) := by
      calc
        ((Finset.Icc 1 (Nat.sqrt (2 ^ n))).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (Nat.sqrt (2 ^ n))).card := Finset.card_filter_le _ _
        _ = Nat.sqrt (2 ^ n) := by simp
        _ ≤ 2 ^ ((n + 1) / 2) := sqrt_two_pow_le n
    exact le_trans (Nat.mul_le_mul_left n (Nat.add_le_add_left hcard 1))
      (erdos_chebyshev_exp_le h10)
  · have hlt : n < 10 := Nat.lt_of_not_ge h10
    have hcards := card_primes_le_22_bounds
    have hcard_mono : ∀ {a b : Nat}, a ≤ b →
        ((Finset.Icc 1 a).filter Nat.Prime).card ≤ ((Finset.Icc 1 b).filter Nat.Prime).card := by
      intro a b hab
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))
    interval_cases n
    · -- n = 1: P(2) ≥ 2 = 2^1
      change 2 ≤ primorial 2
      have h := prod_primes_le_primorial (N := 2) {2}
        (by intro p hp; simp at hp; subst hp; decide)
      have hprod : ∏ p ∈ ({2} : Finset Nat), p = 2 := by decide
      omega
    · -- n = 2: P(4) ≥ 2 * 3 = 6 ≥ 4 = 2^2
      change 4 ≤ primorial 4
      have h := prod_primes_le_primorial (N := 4) {2, 3}
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
      have hprod : ∏ p ∈ ({2, 3} : Finset Nat), p = 6 := by decide
      omega
    · -- n = 3: P(8) ≥ 2 * 3 * 5 * 7 = 210 ≥ 16 = 2^4
      change 16 ≤ primorial 8
      have h := prod_primes_le_primorial (N := 8) {2, 3, 5, 7}
        (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      have hprod : ∏ p ∈ ({2, 3, 5, 7} : Finset Nat), p = 210 := by decide
      omega
    · -- n = 4: P(16) ≥ 2 * 3 * 5 * 7 * 11 * 13 = 30030 ≥ 256 = 2^8
      change 256 ≤ primorial 16
      have h := prod_primes_le_primorial (N := 16) {2, 3, 5, 7, 11, 13}
        (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hprod : ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset Nat), p = 30030 := by decide
      omega
    · -- n = 5: P(32) ≥ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 ≥ 65536 = 2^16
      change 65536 ≤ primorial 32
      have h := prod_primes_le_primorial (N := 32) {2, 3, 5, 7, 11, 13, 17, 19}
        (by
          intro p hp; simp at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hprod : ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset Nat), p = 9699690 := by decide
      omega
    · -- n = 6: sqrt(64) ≤ 8, #primes ≤ 4, 6 * 5 = 30 ≤ 32
      apply two_pow_half_le_of_mul_bound (by norm_num) _
        (two_pow_two_pow_le_primorial_factor (n := 6) (by norm_num))
      have hsq : Nat.sqrt (2 ^ 6) ≤ 8 := sqrt_le_of_lt_succ_sq (by norm_num)
      have hc := le_trans (hcard_mono hsq) hcards.1
      omega
    · -- n = 7: sqrt(128) ≤ 11, #primes ≤ 5, 7 * 6 = 42 ≤ 64
      apply two_pow_half_le_of_mul_bound (by norm_num) _
        (two_pow_two_pow_le_primorial_factor (n := 7) (by norm_num))
      have hsq : Nat.sqrt (2 ^ 7) ≤ 11 := sqrt_le_of_lt_succ_sq (by norm_num)
      have hc := le_trans (hcard_mono hsq) hcards.2.1
      omega
    · -- n = 8: sqrt(256) ≤ 16, #primes ≤ 6, 8 * 7 = 56 ≤ 128
      apply two_pow_half_le_of_mul_bound (by norm_num) _
        (two_pow_two_pow_le_primorial_factor (n := 8) (by norm_num))
      have hsq : Nat.sqrt (2 ^ 8) ≤ 16 := sqrt_le_of_lt_succ_sq (by norm_num)
      have hc := le_trans (hcard_mono hsq) hcards.2.2.1
      omega
    · -- n = 9: sqrt(512) ≤ 22, #primes ≤ 8, 9 * 9 = 81 ≤ 256
      apply two_pow_half_le_of_mul_bound (by norm_num) _
        (two_pow_two_pow_le_primorial_factor (n := 9) (by norm_num))
      have hsq : Nat.sqrt (2 ^ 9) ≤ 22 := sqrt_le_of_lt_succ_sq (by norm_num)
      have hc := le_trans (hcard_mono hsq) hcards.2.2.2
      omega

/-- **Alekseev Theorem 9 (`Ext-PC_ℤ^sqrt` Exponential Bit-Size Lower Bound on `BVP_n`):**
For EVERY `n ≥ 1` and EVERY `Ext-PC_ℤ^sqrt` refutation `π` of `BVP_n`:
1. Every prime `p ≤ 2 ^ n` divides `π.finalConst`,
2. `primorial (2 ^ n) ∣ π.finalConst.natAbs`,
3. `2 ^ (2 ^ (n - 1)) ≤ π.finalConst.natAbs`,
4. `2 ^ (n - 1) ≤ intBitSize π.finalConst`,
5. `2 ^ (n - 1) ≤ π.intSizeLines` and `2 ^ (n - 1) ≤ π.intSizeFull`. -/
theorem alekseev21_thm9_extPCInt_sqrt_bvp_lb {n : Nat} (hn : 1 ≤ n)
    (π : ExtPCRefutation ℤ true (bvpAxioms ℤ n)) :
    (∀ p : Nat, p.Prime → p ≤ 2 ^ n → (p : ℤ) ∣ π.finalConst) ∧
    primorial (2 ^ n) ∣ π.finalConst.natAbs ∧
    2 ^ (2 ^ (n - 1)) ≤ π.finalConst.natAbs ∧
    2 ^ (n - 1) ≤ intBitSize π.finalConst ∧
    2 ^ (n - 1) ≤ π.intSizeLines ∧
    2 ^ (n - 1) ≤ π.intSizeFull := by
  have hpr : ∀ p : Nat, p.Prime → p ≤ 2 ^ n → (p : ℤ) ∣ π.finalConst :=
    fun _ hp hple => extPCInt_bvp_prime_dvd_finalConst π hp hple
  have hdvd : primorial (2 ^ n) ∣ π.finalConst.natAbs :=
    primorial_dvd_of_forall_prime_dvd fun _ hp hple => extPCInt_bvp_prime_dvd_natAbs π hp hple
  have hpos : 0 < π.finalConst.natAbs := Int.natAbs_pos.mpr π.finalConst_ne_zero
  have habs : 2 ^ (2 ^ (n - 1)) ≤ π.finalConst.natAbs :=
    le_trans (two_pow_half_pow_le_primorial hn) (Nat.le_of_dvd hpos hdvd)
  have hbit : 2 ^ (n - 1) ≤ intBitSize π.finalConst := by
    have hlt : 2 ^ (2 ^ (n - 1)) < 2 ^ intBitSize π.finalConst :=
      lt_of_le_of_lt habs (natAbs_lt_two_pow_intBitSize π.finalConst)
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt)
  have hlast_mem : MvPolynomial.C π.finalConst ∈ π.deriv.lines := by
    have h := List.mem_of_getLast? π.deriv.last_eq
    simpa [ExtPCDeriv.lines] using h
  have hlines : intBitSize π.finalConst ≤ π.intSizeLines := by
    calc
      intBitSize π.finalConst
        = intPolyBitSize (MvPolynomial.C π.finalConst : MvPolynomial (Fin n ⊕ Fin π.deriv.numExt) ℤ) :=
          (intPolyBitSize_C_of_ne_zero π.finalConst_ne_zero).symm
      _ ≤ (π.deriv.lines.map intPolyBitSize).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hlast_mem)
      _ = π.intSizeLines := rfl
  have hfull : π.intSizeLines ≤ π.intSizeFull := Nat.le_add_right _ _
  exact ⟨hpr, hdvd, habs, hbit, le_trans hbit hlines, le_trans (le_trans hbit hlines) hfull⟩

end PNP.Alekseev21ExtPCRadicalCore
