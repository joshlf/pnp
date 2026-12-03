/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fintype

/-!
# Boolean Fourier Analysis, Bonami–Beckner Hypercontractivity, and the KKL Level-`k` Bound

This module supplies the analytic engine behind the classical lower bound of Gavinsky, Kempe,
Kerenidis, Raz, and de Wolf, *Exponential Separation for One-Way Quantum Communication
Complexity, with Applications to Cryptography*, SIAM J. Comput. 38(5):1695–1708 (2008),
`doi:10.1137/070706550`.

## Contents

1. **Characters and orthogonality.** For a finite index type `ι`, the character
   `chi s x = ∏ i, (-1)^{s i ∧ x i}` on `ι → Bool`, the orthogonality relation
   `∑ x, chi s x * chi t x = 2^{|ι|} [s = t]` (`chi_orthogonal`), and Plancherel's identity
   `∑ v, (∑ w, D w * chi v w)^2 = 2^{|ι|} ∑ w, D w^2` (`plancherel`).
2. **The two-point inequality.** For `0 ≤ ρ` with `ρ^2 (2m - 1) ≤ 1`,
   `(a + ρ b)^{2m} + (a - ρ b)^{2m} ≤ 2 (a^2 + b^2)^m` (`two_point_inequality`), proved by an
   exact binomial comparison `C(2m, 2l) ≤ C(m, l) (2m - 1)^l` (`choose_two_mul_le`).
3. **Hypercontractivity.** The Bonami–Beckner `(2 → 2m)` inequality for the noise operator
   `T_ρ` on `{0,1}^n`: `𝔼[(T_ρ f)^{2m}] ≤ (𝔼[f^2])^m` whenever `ρ^2 (2m - 1) ≤ 1`
   (`hypercontractive_bonami_beckner`), by induction on `n` using the two-point inequality and
   Minkowski's inequality in `L^m`.
4. **KKL level-`k` inequality.** For every set `A ⊆ {0,1}^n` and every level `k`, the
   unnormalized level-`k` Fourier weight `L_k(A) = ∑_{|s| = k} (∑_{x ∈ A} chi s x)^2` satisfies
   `L_k(A)^m ≤ 2^n |A|^{2m-1} (2m-1)^{km}` (`kkl_level_moment`), hence, for a set of density at
   least `2^{-C}` and `C ≤ k m`, `L_k(A) ≤ |A|^2 (2 (2m - 1))^k` (`kkl_level_k_fourier_bound`);
   choosing `m = ⌊C / k⌋ + 1` gives `L_k(A) ≤ |A|^2 (2 (2C / k + 1))^k` (`kkl_level_k_bound`).

## Scope

The hypercontractive inequality is proved in its `(2 → 2m)` form for even integer exponents
`2m`; this is the dual of the `(1 + ρ^2 → 2)` form and yields the KKL level-`k` bound with
explicit constants. All statements are unconditional.
-/

set_option autoImplicit false

namespace PNP.GKKRWHypercontractivityKKLCore

open Finset

/-! ## Section 1: Signs, weights, and characters -/

/-- The sign `(-1)^b` of a Boolean value, as a real number. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The Hamming weight of a Boolean vector. -/
def wt {ι : Type*} [Fintype ι] (s : ι → Bool) : ℕ := ∑ i, if s i then 1 else 0

/-- The Fourier character `chi s x = (-1)^{⟨s, x⟩}` on Boolean vectors. -/
def chi {ι : Type*} [Fintype ι] (s x : ι → Bool) : ℝ := ∏ i, sgn (s i && x i)

/-- The sign of `false` is `1`. -/
@[simp] theorem sgn_false : sgn false = 1 := rfl

/-- The sign of `true` is `-1`. -/
@[simp] theorem sgn_true : sgn true = -1 := rfl

/-- Squares of signs are `1`. -/
theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp

/-- The sign of a negated bit is the negated sign. -/
theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp

/-- Summing the product of two one-bit characters over the bit. -/
theorem sum_sgn_and_mul (s t : Bool) :
    ∑ b : Bool, sgn (s && b) * sgn (t && b) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [Fintype.sum_bool]

/-- Characters are symmetric in their two arguments. -/
theorem chi_symm {ι : Type*} [Fintype ι] (s x : ι → Bool) : chi s x = chi x s := by
  unfold chi
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Bool.and_comm]

/-- The character at the all-`false` vector is constantly `1`. -/
theorem chi_zero_left {ι : Type*} [Fintype ι] (x : ι → Bool) : chi (fun _ => false) x = 1 := by
  simp [chi]

/-- Characters take the values `±1`; in particular their squares are `1`. -/
theorem chi_mul_self {ι : Type*} [Fintype ι] (s x : ι → Bool) : chi s x * chi s x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => sgn_mul_self _)

/-- Characters are bounded by `1` in absolute value. -/
theorem abs_chi_le_one {ι : Type*} [Fintype ι] (s x : ι → Bool) : |chi s x| ≤ 1 := by
  have h := chi_mul_self s x
  have : |chi s x| * |chi s x| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (chi s x)]

/-- Flipping every input bit multiplies the character by `(-1)^{|s|}`. -/
theorem chi_not_right {ι : Type*} [Fintype ι] (s x : ι → Bool) :
    chi s (fun i => !x i) = (-1) ^ wt s * chi s x := by
  unfold chi wt
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases hs : s i <;> cases hx : x i <;> simp [hx]

/-- The character is multiplicative in the input under pointwise exclusive-or. -/
theorem chi_xor_right {ι : Type*} [Fintype ι] (s x y : ι → Bool) :
    chi s (fun i => xor (x i) (y i)) = chi s x * chi s y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases hs : s i <;> cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Orthogonality of characters on `ι → Bool`. -/
theorem chi_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : ι → Bool) :
    ∑ x : ι → Bool, chi s x * chi t x = if s = t then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ x : ι → Bool, chi s x * chi t x = ∏ i, sgn (s i && x i) * sgn (t i && x i) := by
    intro x
    unfold chi
    rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (b : Bool) => sgn (s i && b) * sgn (t i && b))]
  simp_rw [sum_sgn_and_mul]
  by_cases hst : s = t
  · subst hst
    simp
  · simp only [hst, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
      by_contra hcon
      push Not at hcon
      exact hst (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Plancherel's identity for the unnormalized Fourier transform on `ι → Bool`. -/
theorem plancherel {ι : Type*} [Fintype ι] [DecidableEq ι] (D : (ι → Bool) → ℝ) :
    ∑ v : ι → Bool, (∑ w, D w * chi v w) ^ 2 = (2 : ℝ) ^ Fintype.card ι * ∑ w, D w ^ 2 := by
  have h1 : ∀ v : ι → Bool, (∑ w, D w * chi v w) ^ 2 =
      ∑ w, ∑ w', D w * D w' * (chi w v * chi w' v) := by
    intro v
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
    rw [chi_symm v w, chi_symm v w']
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ w : ι → Bool, ∑ v : ι → Bool, ∑ w', D w * D w' * (chi w v * chi w' v) =
      (2 : ℝ) ^ Fintype.card ι * D w ^ 2 := by
    intro w
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, chi_orthogonal]
    simp [sq]
    ring
  simp_rw [h2, ← Finset.mul_sum]

/-- Parseval's identity for indicators: `∑_s (∑_{x ∈ A} chi s x)^2 = 2^{|ι|} |A|`. -/
theorem parseval_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ι → Bool)) :
    ∑ s : ι → Bool, (∑ x ∈ A, chi s x) ^ 2 = (2 : ℝ) ^ Fintype.card ι * A.card := by
  have h := plancherel (fun x => if x ∈ A then (1 : ℝ) else 0)
  have h1 : ∀ s : ι → Bool, ∑ w, (if w ∈ A then (1 : ℝ) else 0) * chi s w = ∑ x ∈ A, chi s x := by
    intro s
    simp [ite_mul, Finset.sum_ite_mem]
  simp_rw [h1] at h
  rw [h]
  congr 1
  simp [Finset.sum_ite_mem]

/-! ## Section 2: Splitting off the first coordinate -/

/-- Sums over `Fin (n+1) → Bool` split according to the first coordinate. -/
theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ y : Fin n → Bool, F (Fin.cons false y) + ∑ y : Fin n → Bool, F (Fin.cons true y) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- The character of a `cons` vector factors through the first coordinate. -/
theorem chi_cons {n : ℕ} (a b : Bool) (s y : Fin n → Bool) :
    chi (Fin.cons a s : Fin (n + 1) → Bool) (Fin.cons b y) = sgn (a && b) * chi s y := by
  simp [chi, Fin.prod_univ_succ]

/-- The Hamming weight of a `cons` vector. -/
theorem wt_cons {n : ℕ} (a : Bool) (s : Fin n → Bool) :
    wt (Fin.cons a s : Fin (n + 1) → Bool) = (if a then 1 else 0) + wt s := by
  simp only [wt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-! ## Section 3: The two-point inequality -/

/-- A sum over `range (2m+1)` splits into its even and odd terms. -/
theorem sum_range_even_odd (F : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), F i =
      ∑ l ∈ range (m + 1), F (2 * l) + ∑ l ∈ range m, F (2 * l + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih, sum_range_succ (fun l => F (2 * l)) (m + 1),
      sum_range_succ (fun l => F (2 * l + 1)) m]
    have e2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    simp only [e2]
    ring

/-- The even binomial expansion `(a + y)^{2m} + (a - y)^{2m} = 2 ∑_l C(2m, 2l) a^{2m-2l} y^{2l}`. -/
theorem binom_even_expand (a y : ℝ) (m : ℕ) :
    (a + y) ^ (2 * m) + (a - y) ^ (2 * m) =
      2 * ∑ l ∈ range (m + 1), ((2 * m).choose (2 * l) : ℝ) * a ^ (2 * m - 2 * l) * y ^ (2 * l) := by
  have h1 : a + y = y + a := add_comm a y
  have h2 : a - y = -y + a := by ring
  rw [h1, h2, add_pow, add_pow, ← Finset.sum_add_distrib, sum_range_even_odd
    (fun i => y ^ i * a ^ (2 * m - i) * ((2 * m).choose i : ℝ) +
      (-y) ^ i * a ^ (2 * m - i) * ((2 * m).choose i : ℝ)) m]
  have hodd : ∀ l ∈ range m, y ^ (2 * l + 1) * a ^ (2 * m - (2 * l + 1)) *
      ((2 * m).choose (2 * l + 1) : ℝ) + (-y) ^ (2 * l + 1) * a ^ (2 * m - (2 * l + 1)) *
      ((2 * m).choose (2 * l + 1) : ℝ) = 0 := by
    intro l _
    rw [Odd.neg_pow ⟨l, rfl⟩]
    ring
  rw [Finset.sum_eq_zero hodd, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Even.neg_pow ⟨l, by ring⟩]
  ring

/-- The binomial comparison `C(2m, 2l) ≤ C(m, l) (2m - 1)^l`. -/
theorem choose_two_mul_le (m : ℕ) : ∀ l : ℕ, (2 * m).choose (2 * l) ≤ m.choose l * (2 * m - 1) ^ l := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    rcases Nat.lt_or_ge l m with hlm | hlm
    · obtain ⟨d, rfl⟩ : ∃ d, m = l + 1 + d := ⟨m - (l + 1), by omega⟩
      have e1 := Nat.choose_succ_right_eq (2 * (l + 1 + d)) (2 * l)
      have e2 := Nat.choose_succ_right_eq (2 * (l + 1 + d)) (2 * l + 1)
      have e3 := Nat.choose_succ_right_eq (l + 1 + d) l
      have s1 : 2 * (l + 1 + d) - 2 * l = 2 * d + 2 := by omega
      have s2 : 2 * (l + 1 + d) - (2 * l + 1) = 2 * d + 1 := by omega
      have s3 : l + 1 + d - l = d + 1 := by omega
      have s4 : 2 * (l + 1 + d) - 1 = 2 * l + 2 * d + 1 := by omega
      rw [s1] at e1
      rw [s2] at e2
      rw [s3] at e3
      rw [s4] at ih ⊢
      have h22 : 2 * (l + 1) = 2 * l + 1 + 1 := by ring
      rw [h22]
      set N := 2 * (l + 1 + d)
      set M := l + 1 + d
      set X := 2 * l + 2 * d + 1
      apply Nat.le_of_mul_le_mul_right (c := (2 * l + 2) * (2 * l + 1)) _ (by positivity)
      calc N.choose (2 * l + 1 + 1) * ((2 * l + 2) * (2 * l + 1))
          = (N.choose (2 * l + 1 + 1) * (2 * l + 1 + 1)) * (2 * l + 1) := by ring
        _ = (N.choose (2 * l + 1) * (2 * d + 1)) * (2 * l + 1) := by rw [e2]
        _ = (N.choose (2 * l + 1) * (2 * l + 1)) * (2 * d + 1) := by ring
        _ = N.choose (2 * l) * (2 * d + 2) * (2 * d + 1) := by rw [e1]
        _ ≤ M.choose l * X ^ l * (2 * d + 2) * (2 * d + 1) := by gcongr
        _ ≤ M.choose l * X ^ l * (2 * d + 2) * ((2 * l + 1) * X) := by
            gcongr
            exact le_trans (by omega : 2 * d + 1 ≤ X) (Nat.le_mul_of_pos_left X (by omega))
        _ = (M.choose l * (d + 1)) * 2 * (2 * l + 1) * X ^ (l + 1) := by ring
        _ = (M.choose (l + 1) * (l + 1)) * 2 * (2 * l + 1) * X ^ (l + 1) := by rw [e3]
        _ = M.choose (l + 1) * X ^ (l + 1) * ((2 * l + 2) * (2 * l + 1)) := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

/-- **Two-point inequality.** If `0 ≤ ρ` and `ρ^2 (2m - 1) ≤ 1`, then
`(a + ρ b)^{2m} + (a - ρ b)^{2m} ≤ 2 (a^2 + b^2)^m`. -/
theorem two_point_inequality (a b ρ : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hρm : ρ ^ 2 * (2 * m - 1) ≤ 1) :
    (a + ρ * b) ^ (2 * m) + (a - ρ * b) ^ (2 * m) ≤ 2 * (a ^ 2 + b ^ 2) ^ m := by
  rw [binom_even_expand, add_comm (a ^ 2) (b ^ 2), add_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum (fun l hl => ?_)
  have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hnat : ((2 * m).choose (2 * l) : ℝ) ≤ (m.choose l : ℝ) * (2 * m - 1) ^ l := by
    rw [← hcast]
    exact_mod_cast choose_two_mul_le m l
  have hρl : (ρ ^ 2) ^ l * (2 * m - 1) ^ l ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by
      have : (1 : ℝ) ≤ 2 * m - 1 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      positivity) hρm
  have hcoef : ((2 * m).choose (2 * l) : ℝ) * (ρ ^ 2) ^ l ≤ m.choose l := by
    have hmpos : (0 : ℝ) ≤ 2 * m - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc ((2 * m).choose (2 * l) : ℝ) * (ρ ^ 2) ^ l
        ≤ (m.choose l : ℝ) * (2 * m - 1) ^ l * (ρ ^ 2) ^ l := by gcongr
      _ = (m.choose l : ℝ) * ((ρ ^ 2) ^ l * (2 * m - 1) ^ l) := by ring
      _ ≤ (m.choose l : ℝ) * 1 := by gcongr
      _ = m.choose l := mul_one _
  have ha : a ^ (2 * m - 2 * l) = (a ^ 2) ^ (m - l) := by
    rw [← pow_mul]
    congr 1
    omega
  have hy : (ρ * b) ^ (2 * l) = (ρ ^ 2) ^ l * (b ^ 2) ^ l := by
    rw [mul_pow, pow_mul, pow_mul]
  rw [ha, hy]
  have hA : 0 ≤ (a ^ 2) ^ (m - l) := by positivity
  have hB : 0 ≤ (b ^ 2) ^ l := by positivity
  calc ((2 * m).choose (2 * l) : ℝ) * (a ^ 2) ^ (m - l) * ((ρ ^ 2) ^ l * (b ^ 2) ^ l)
      = (((2 * m).choose (2 * l) : ℝ) * (ρ ^ 2) ^ l) * ((b ^ 2) ^ l * (a ^ 2) ^ (m - l)) := by ring
    _ ≤ (m.choose l : ℝ) * ((b ^ 2) ^ l * (a ^ 2) ^ (m - l)) := by gcongr
    _ = (b ^ 2) ^ l * (a ^ 2) ^ (m - l) * (m.choose l : ℝ) := by ring

/-! ## Section 4: Minkowski's inequality in `L^m` -/

/-- Minkowski's inequality in `L^m`, in the scaled form used for tensorization: if
`∑ u^m ≤ K A^m` and `∑ v^m ≤ K B^m` then `∑ (u + v)^m ≤ K (A + B)^m`. -/
theorem minkowski_scaled {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (m : ℕ) (hm : 1 ≤ m) (K A B : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (huA : ∑ i ∈ s, u i ^ m ≤ K * A ^ m) (hvB : ∑ i ∈ s, v i ^ m ≤ K * B ^ m) :
    ∑ i ∈ s, (u i + v i) ^ m ≤ K * (A + B) ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have key := Real.Lp_add_le_of_nonneg s hmR (fun i _ => hu i) (fun i _ => hv i)
  simp only [Real.rpow_natCast] at key
  have hsu : 0 ≤ ∑ i ∈ s, u i ^ m := Finset.sum_nonneg (fun i _ => pow_nonneg (hu i) m)
  have hsv : 0 ≤ ∑ i ∈ s, v i ^ m := Finset.sum_nonneg (fun i _ => pow_nonneg (hv i) m)
  have hsuv : 0 ≤ ∑ i ∈ s, (u i + v i) ^ m :=
    Finset.sum_nonneg (fun i _ => pow_nonneg (add_nonneg (hu i) (hv i)) m)
  have h1 : (∑ i ∈ s, u i ^ m) ^ (1 / (m : ℝ)) ≤ K ^ (1 / (m : ℝ)) * A := by
    calc (∑ i ∈ s, u i ^ m) ^ (1 / (m : ℝ)) ≤ (K * A ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow hsu huA (by positivity)
      _ = K ^ (1 / (m : ℝ)) * A := by
          rw [Real.mul_rpow hK (pow_nonneg hA m), one_div, Real.pow_rpow_inv_natCast hA hm0]
  have h2 : (∑ i ∈ s, v i ^ m) ^ (1 / (m : ℝ)) ≤ K ^ (1 / (m : ℝ)) * B := by
    calc (∑ i ∈ s, v i ^ m) ^ (1 / (m : ℝ)) ≤ (K * B ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow hsv hvB (by positivity)
      _ = K ^ (1 / (m : ℝ)) * B := by
          rw [Real.mul_rpow hK (pow_nonneg hB m), one_div, Real.pow_rpow_inv_natCast hB hm0]
  calc ∑ i ∈ s, (u i + v i) ^ m = ((∑ i ∈ s, (u i + v i) ^ m) ^ (1 / (m : ℝ))) ^ m := by
        rw [one_div, Real.rpow_inv_natCast_pow hsuv hm0]
    _ ≤ (K ^ (1 / (m : ℝ)) * A + K ^ (1 / (m : ℝ)) * B) ^ m :=
        pow_le_pow_left₀ (Real.rpow_nonneg hsuv _) (key.trans (add_le_add h1 h2)) m
    _ = (K ^ (1 / (m : ℝ))) ^ m * (A + B) ^ m := by rw [← mul_add, mul_pow]
    _ = K * (A + B) ^ m := by rw [one_div, Real.rpow_inv_natCast_pow hK hm0]

/-! ## Section 5: The noise operator and Bonami–Beckner hypercontractivity -/

/-- The noise operator `T_ρ` applied to the function with Fourier coefficients `c`:
`T_ρ f (x) = ∑_s ρ^{|s|} c(s) chi s x`. -/
def noiseEval {n : ℕ} (ρ : ℝ) (c : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ s, ρ ^ wt s * c s * chi s x

/-- The noise operator splits off the first coordinate:
`T_ρ f (b, y) = T_ρ f₀ (y) + (-1)^b ρ T_ρ f₁ (y)`. -/
theorem noiseEval_cons {n : ℕ} (ρ : ℝ) (c : (Fin (n + 1) → Bool) → ℝ) (b : Bool)
    (y : Fin n → Bool) :
    noiseEval ρ c (Fin.cons b y) = noiseEval ρ (fun s => c (Fin.cons false s)) y +
      sgn b * ρ * noiseEval ρ (fun s => c (Fin.cons true s)) y := by
  unfold noiseEval
  rw [sum_cons (fun s => ρ ^ wt s * c s * chi s (Fin.cons b y))]
  simp only [chi_cons, wt_cons]
  congr 1
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [ite_true, Bool.true_and]
    ring

/-- **Bonami–Beckner hypercontractivity (`2 → 2m` form).** For `0 ≤ ρ` with
`ρ^2 (2m - 1) ≤ 1`, the noise operator satisfies
`∑_x (T_ρ f (x))^{2m} ≤ 2^n (∑_s c(s)^2)^m`, i.e. `𝔼[(T_ρ f)^{2m}] ≤ (𝔼[f^2])^m` by Parseval. -/
theorem hypercontractive_bonami_beckner (m : ℕ) (hm : 1 ≤ m) (ρ : ℝ)
    (hρm : ρ ^ 2 * (2 * m - 1) ≤ 1) :
    ∀ (n : ℕ) (c : (Fin n → Bool) → ℝ),
      ∑ x, (noiseEval ρ c x) ^ (2 * m) ≤ (2 : ℝ) ^ n * (∑ s, c s ^ 2) ^ m := by
  intro n
  induction n with
  | zero =>
    intro c
    have hx : ∀ x : Fin 0 → Bool, noiseEval ρ c x = c x := by
      intro x
      unfold noiseEval
      rw [Fintype.sum_unique]
      simp [wt, chi]
      exact congrArg c (Subsingleton.elim _ _)
    simp only [hx, Fintype.sum_unique, pow_zero, one_mul]
    rw [pow_mul]
  | succ n ih =>
    intro c
    set c0 : (Fin n → Bool) → ℝ := fun s => c (Fin.cons false s) with hc0
    set c1 : (Fin n → Bool) → ℝ := fun s => c (Fin.cons true s) with hc1
    have hG := ih c0
    have hH := ih c1
    rw [sum_cons (fun x => noiseEval ρ c x ^ (2 * m))]
    simp only [noiseEval_cons, sgn_false, sgn_true]
    rw [← Finset.sum_add_distrib]
    have hA : 0 ≤ ∑ s, c0 s ^ 2 := Finset.sum_nonneg (fun s _ => sq_nonneg _)
    have hB : 0 ≤ ∑ s, c1 s ^ 2 := Finset.sum_nonneg (fun s _ => sq_nonneg _)
    calc ∑ y, ((noiseEval ρ c0 y + 1 * ρ * noiseEval ρ c1 y) ^ (2 * m) +
            (noiseEval ρ c0 y + -1 * ρ * noiseEval ρ c1 y) ^ (2 * m))
        ≤ ∑ y, 2 * ((noiseEval ρ c0 y) ^ 2 + (noiseEval ρ c1 y) ^ 2) ^ m := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          have := two_point_inequality (noiseEval ρ c0 y) (noiseEval ρ c1 y) ρ m hm hρm
          have e1 : noiseEval ρ c0 y + 1 * ρ * noiseEval ρ c1 y =
              noiseEval ρ c0 y + ρ * noiseEval ρ c1 y := by ring
          have e2 : noiseEval ρ c0 y + -1 * ρ * noiseEval ρ c1 y =
              noiseEval ρ c0 y - ρ * noiseEval ρ c1 y := by ring
          rw [e1, e2]
          exact this
      _ = 2 * ∑ y, ((noiseEval ρ c0 y) ^ 2 + (noiseEval ρ c1 y) ^ 2) ^ m := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ((2 : ℝ) ^ n * ((∑ s, c0 s ^ 2) + (∑ s, c1 s ^ 2)) ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine minkowski_scaled _ _ _ (fun y => sq_nonneg _) (fun y => sq_nonneg _) m hm _ _ _
            (by positivity) hA hB ?_ ?_
          · simp_rw [← pow_mul]
            exact hG
          · simp_rw [← pow_mul]
            exact hH
      _ = (2 : ℝ) ^ (n + 1) * (∑ s, c s ^ 2) ^ m := by
          rw [sum_cons (fun s => c s ^ 2), pow_succ]
          ring

/-! ## Section 6: The KKL level-`k` inequality -/

/-- The unnormalized Fourier coefficient `∑_{x ∈ A} chi s x = 2^n · (1_A)^(s)` of a set `A`. -/
def fourierCount {n : ℕ} (A : Finset (Fin n → Bool)) (s : Fin n → Bool) : ℝ :=
  ∑ x ∈ A, chi s x

/-- The unnormalized level-`k` Fourier weight `L_k(A) = ∑_{|s| = k} (∑_{x ∈ A} chi s x)^2`
of a set `A ⊆ {0,1}^n`; it equals `4^n ∑_{|s| = k} (1_A)^(s)^2`. -/
def levelWeight {n : ℕ} (A : Finset (Fin n → Bool)) (k : ℕ) : ℝ :=
  ∑ s, if wt s = k then fourierCount A s ^ 2 else 0

/-- Level weights are nonnegative. -/
theorem levelWeight_nonneg {n : ℕ} (A : Finset (Fin n → Bool)) (k : ℕ) : 0 ≤ levelWeight A k := by
  unfold levelWeight
  refine Finset.sum_nonneg (fun s _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_refl _

/-- Hölder's inequality for natural exponents on a finite set:
`(∑_{x ∈ A} g x)^q ≤ |A|^{q-1} ∑_{x ∈ A} |g x|^q` for `q ≥ 1`. -/
theorem holder_card_pow {α : Type*} (A : Finset α) (g : α → ℝ) (q : ℕ) (hq : 1 ≤ q) :
    (∑ x ∈ A, g x) ^ q ≤ (A.card : ℝ) ^ (q - 1) * ∑ x ∈ A, |g x| ^ q := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    simp [zero_pow (by omega : q ≠ 0)]
  · have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hw : ∑ _x ∈ A, (1 / (A.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hj := Real.pow_arith_mean_le_arith_mean_pow A (fun _ => 1 / (A.card : ℝ))
      (fun x => |g x|) (fun _ _ => by positivity) hw (fun _ _ => abs_nonneg _) q
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hj
    have h1 : |∑ x ∈ A, g x| ≤ ∑ x ∈ A, |g x| := Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ x ∈ A, g x) ^ q ≤ (∑ x ∈ A, |g x|) ^ q := by
      calc (∑ x ∈ A, g x) ^ q ≤ |(∑ x ∈ A, g x) ^ q| := le_abs_self _
        _ = |∑ x ∈ A, g x| ^ q := abs_pow _ _
        _ ≤ (∑ x ∈ A, |g x|) ^ q := pow_le_pow_left₀ (abs_nonneg _) h1 q
    have hcq : (A.card : ℝ) ^ q = (A.card : ℝ) ^ (q - 1) * A.card := by
      rw [← pow_succ]
      congr 1
      omega
    have h3 : (∑ x ∈ A, |g x|) ^ q ≤ (A.card : ℝ) ^ (q - 1) * ∑ x ∈ A, |g x| ^ q := by
      have hpos : (0 : ℝ) < (1 / (A.card : ℝ)) ^ q := by positivity
      have hmul : (1 / (A.card : ℝ)) ^ q * (A.card : ℝ) ^ q = 1 := by
        rw [← mul_pow]
        field_simp
        simp
      calc (∑ x ∈ A, |g x|) ^ q
          = (A.card : ℝ) ^ q * ((1 / (A.card : ℝ)) ^ q * (∑ x ∈ A, |g x|) ^ q) := by
            rw [← mul_assoc, mul_comm ((A.card : ℝ) ^ q), hmul, one_mul]
        _ ≤ (A.card : ℝ) ^ q * (1 / (A.card : ℝ) * ∑ x ∈ A, |g x| ^ q) := by gcongr
        _ = (A.card : ℝ) ^ (q - 1) * ∑ x ∈ A, |g x| ^ q := by
            rw [hcq]
            field_simp
    exact h2.trans h3

/-- **KKL level-`k` moment inequality.** For every `A ⊆ {0,1}^n`, level `k`, and `m ≥ 1`,
`L_k(A)^m ≤ 2^n |A|^{2m-1} (2m-1)^{km}`. -/
theorem kkl_level_moment {n : ℕ} (A : Finset (Fin n → Bool)) (k m : ℕ) (hm : 1 ≤ m) :
    levelWeight A k ^ m ≤ (2 : ℝ) ^ n * (A.card : ℝ) ^ (2 * m - 1) * (2 * m - 1 : ℝ) ^ (k * m) := by
  set L := levelWeight A k with hL
  have hL0 : 0 ≤ L := levelWeight_nonneg A k
  have hm1 : (1 : ℝ) ≤ 2 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set ρ : ℝ := Real.sqrt (1 / (2 * m - 1)) with hρdef
  have hρsq : ρ ^ 2 = 1 / (2 * m - 1) := Real.sq_sqrt (by positivity)
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρm : ρ ^ 2 * (2 * m - 1) ≤ 1 := by
    rw [hρsq]
    field_simp
    exact le_refl _
  -- The level-`k` projection `g`.
  set g : (Fin n → Bool) → ℝ := fun x =>
    ∑ s, (if wt s = k then fourierCount A s else 0) * chi s x with hg
  -- Step 1: `∑_{x ∈ A} g x = L`.
  have hsumA : ∑ x ∈ A, g x = L := by
    simp only [hg, hL, levelWeight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum]
    split_ifs
    · rw [sq]
      rfl
    · simp
  -- Step 2: Hölder.
  have hhold : L ^ (2 * m) ≤ (A.card : ℝ) ^ (2 * m - 1) * ∑ x, g x ^ (2 * m) := by
    rw [← hsumA]
    refine (holder_card_pow A g (2 * m) (by omega)).trans ?_
    gcongr
    calc ∑ x ∈ A, |g x| ^ (2 * m) = ∑ x ∈ A, g x ^ (2 * m) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [pow_mul, pow_mul, sq_abs]
      _ ≤ ∑ x, g x ^ (2 * m) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => by rw [pow_mul]; positivity)
  -- Step 3: hypercontractivity.
  set c : (Fin n → Bool) → ℝ := fun s => if wt s = k then fourierCount A s / ρ ^ k else 0 with hc
  have hgc : ∀ x, noiseEval ρ c x = g x := by
    intro x
    simp only [noiseEval, hc, hg]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with hs
    · rw [hs]
      field_simp
    · simp
  have hcsq : ∑ s, c s ^ 2 = L * (2 * m - 1 : ℝ) ^ k := by
    simp only [hc, hL, levelWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs
    · rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, hρsq, one_div, inv_pow, div_inv_eq_mul]
    · simp
  have hhyp := hypercontractive_bonami_beckner m hm ρ hρm n c
  simp only [hgc, hcsq] at hhyp
  -- Step 4: combine.
  have hcomb : L ^ m * L ^ m ≤ L ^ m * ((2 : ℝ) ^ n * (A.card : ℝ) ^ (2 * m - 1) *
      (2 * m - 1 : ℝ) ^ (k * m)) := by
    have e : L ^ m * L ^ m = L ^ (2 * m) := by rw [← pow_add]; congr 1; ring
    rw [e]
    calc L ^ (2 * m) ≤ (A.card : ℝ) ^ (2 * m - 1) * ∑ x, g x ^ (2 * m) := hhold
      _ ≤ (A.card : ℝ) ^ (2 * m - 1) * ((2 : ℝ) ^ n * (L * (2 * m - 1 : ℝ) ^ k) ^ m) := by
          gcongr
      _ = L ^ m * ((2 : ℝ) ^ n * (A.card : ℝ) ^ (2 * m - 1) * (2 * m - 1 : ℝ) ^ (k * m)) := by
          rw [mul_pow, ← pow_mul]
          ring
  rcases hL0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left hcomb (pow_pos hpos m)
  · rw [← hzero, zero_pow (by omega)]
    positivity

/-- **KKL level-`k` Fourier bound.** If `A ⊆ {0,1}^n` has density at least `2^{-C}`
(`2^n ≤ 2^C |A|`) and `C ≤ k m` with `m ≥ 1`, then `L_k(A) ≤ |A|^2 (2 (2m - 1))^k`, i.e.
`∑_{|s| = k} ((1_A)^(s) / α)^2 ≤ (2 (2m - 1))^k` where `α = |A| / 2^n`. -/
theorem kkl_level_k_fourier_bound {n : ℕ} (A : Finset (Fin n → Bool)) (k m C : ℕ) (hm : 1 ≤ m)
    (hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card) (hC : C ≤ k * m) :
    levelWeight A k ≤ (A.card : ℝ) ^ 2 * (2 * (2 * m - 1 : ℝ)) ^ k := by
  have hmom := kkl_level_moment A k m hm
  have hm1 : (1 : ℝ) ≤ 2 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcard0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hstep : (2 : ℝ) ^ n * (A.card : ℝ) ^ (2 * m - 1) ≤ (2 : ℝ) ^ (k * m) * (A.card : ℝ) ^ (2 * m) := by
    have e : (A.card : ℝ) ^ (2 * m) = (A.card : ℝ) * (A.card : ℝ) ^ (2 * m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e]
    calc (2 : ℝ) ^ n * (A.card : ℝ) ^ (2 * m - 1)
        ≤ ((2 : ℝ) ^ C * A.card) * (A.card : ℝ) ^ (2 * m - 1) := by gcongr
      _ ≤ ((2 : ℝ) ^ (k * m) * A.card) * (A.card : ℝ) ^ (2 * m - 1) := by
          gcongr
          · norm_num
      _ = (2 : ℝ) ^ (k * m) * ((A.card : ℝ) * (A.card : ℝ) ^ (2 * m - 1)) := by ring
  have hbound : levelWeight A k ^ m ≤ ((A.card : ℝ) ^ 2 * (2 * (2 * m - 1 : ℝ)) ^ k) ^ m := by
    calc levelWeight A k ^ m
        ≤ (2 : ℝ) ^ n * (A.card : ℝ) ^ (2 * m - 1) * (2 * m - 1 : ℝ) ^ (k * m) := hmom
      _ ≤ (2 : ℝ) ^ (k * m) * (A.card : ℝ) ^ (2 * m) * (2 * m - 1 : ℝ) ^ (k * m) := by
          gcongr
      _ = ((A.card : ℝ) ^ 2 * (2 * (2 * m - 1 : ℝ)) ^ k) ^ m := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
          ring
  exact (pow_le_pow_iff_left₀ (levelWeight_nonneg A k) (by positivity) (by omega)).mp hbound

/-- **KKL level-`k` bound with the optimized exponent.** If `A ⊆ {0,1}^n` has density at
least `2^{-C}` and `1 ≤ k`, then `L_k(A) ≤ |A|^2 (2 (2C / k + 1))^k`. -/
theorem kkl_level_k_bound {n : ℕ} (A : Finset (Fin n → Bool)) (k C : ℕ) (hk : 1 ≤ k)
    (hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card) :
    levelWeight A k ≤ (A.card : ℝ) ^ 2 * (2 * (2 * (C : ℝ) / k + 1)) ^ k := by
  have hC : C ≤ k * (C / k + 1) := (Nat.lt_mul_div_succ C (by omega : 0 < k)).le
  refine (kkl_level_k_fourier_bound A k (C / k + 1) C (Nat.le_add_left 1 _) hdens hC).trans ?_
  have hdiv : ((C / k : ℕ) : ℝ) ≤ (C : ℝ) / k := Nat.cast_div_le
  have key : 2 * (((C / k + 1 : ℕ) : ℝ)) - 1 ≤ 2 * (C : ℝ) / k + 1 := by
    push_cast
    have : (2 : ℝ) * ((C / k : ℕ) : ℝ) ≤ 2 * (C : ℝ) / k := by
      rw [mul_div_assoc]
      linarith
    linarith
  have hpos : (0 : ℝ) ≤ 2 * (2 * (((C / k + 1 : ℕ) : ℝ)) - 1) := by
    push_cast
    have : (0 : ℝ) ≤ ((C / k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hfin := pow_le_pow_left₀ hpos (by linarith : 2 * (2 * (((C / k + 1 : ℕ) : ℝ)) - 1) ≤
    2 * (2 * (C : ℝ) / k + 1)) k
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

end PNP.GKKRWHypercontractivityKKLCore
