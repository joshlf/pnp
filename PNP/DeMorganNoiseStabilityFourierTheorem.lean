/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DeMorganGeneralizedKhrapchenkoCore

/-!
# Noise Stability Fourier Formula, Weighted Concentration, and Repaired `O(√s)` Spectrum

This module formalizes Section 4.2, Corollary 1.3, and Appendix A of Anat Ganor, Ilan Komargodski,
Troy Lee, and Ran Raz, *On the Noise Stability of Small De Morgan Formulas*, ECCC Report No. 174,
Revision #1 (2013), `https://eccc.weizmann.ac.il/report/2012/174/`, together with Sections 2.2, 6,
7, and 8 (`Theorem 3.3`, `Lemmas 6.1–6.4`, `Corollaries 8.1, 8.4`) of the original December 2012
report by Ganor, Komargodski, and Raz. All supporting Fourier identities—including the noise
stability expansion (`[O'D02]`), Kahn–Kalai–Linial average sensitivity (`[KKL88]`), and rational
exponential lowering—are proved completely inline without external black-boxes.

## Main Components

1. **Walsh–Hadamard Basis, Parseval, Convolution, and Product Functions (`Section 1`):**
   - Defines `chi S x = ∏_{i ∈ S} (-1)^{x_i}`, `boolInnerProd`, `fourierCoeff` (and rational
     `fourierCoeffRat`), `boolConv`, and `boolToReal`.
   - Proves character orthonormality (`chi_orthogonality`), dual point-sum identity
     (`sum_chi_mul_chi_eq`), `fourier_expansion`, `plancherel`, `parseval`, `fourierCoeff_boolConv`,
     and `fourierCoeff_prod`.
2. **Inline Noise-Stability Fourier Formula (`Lemmas 6.1–6.4`, `Prop 4.2`, `Cor 1.3`, `Section 2`):**
   - Computes the Fourier coefficients of the noise kernel `noiseVec p` (`lemma64_bit_fourier`,
     `lemma63_noiseVec_fourier`) and expresses `H_p(A, B)` in Fourier space (`lemma62_Hp_eq_fourier`),
     yielding `prop42_ns_p_eq_fourier`:
     `NS_p(f) = 1 - 2 f̂(∅) + 2 ∑_{S} (1 - 2p)^{|S|} f̂(S)²`.
   - Derives `cor13_weighted_fourier_sum_ge`:
     `∑_{S} δ^{|S|} f̂(S)² ≥ α - ((1 - δ) / 2) √(L(φ) α (1 - α))` for `0 ≤ δ ≤ 1`.
3. **Inline `[KKL88]`, `Corollary 8.4`, Repaired `Theorem 1.4` (`K ≥ 2`), and `Corollary 8.1` (`Section 3`):**
   - Proves `avgSensitivity_eq_fourier` (`AS(f) = 4 ∑_S |S| f̂(S)²`), `avgSensitivity_eq_khrapchenko`,
     and `cor84_avgSensitivity_le` (`AS(f) ≤ 2 √(L(φ) α (1 - α))`).
   - Proves the repaired integer-threshold `Theorem 1.4` (`thm14_fourier_concentration_repaired`):
     for `K ≥ 2`, `ε > 0`, and `s α (1 - α) ≤ 4 α² ((K - 1) ε + (1 - α))²`,
     `∑_{|S| < K} f̂(S)² ≥ α (1 - ε)` (plus constant guard `α ∈ {0, 1}` at `K = 1` and pure `ℚ`
     forms).
   - Exhibits explicit counterexamples showing why Revision #1's literal `k = (1/(2ε)) √(s(1-α)/α)
     - (1-α)/ε - ε` fails on `PARITY_2` at `ε = 1/4` (`rev1_literal_thm14_parity2_counterexample`)
     and why `K = 1` fails on non-constant dictators (`thm14_k_eq_one_dictator_counterexample`).
   - Lowers original `Theorem 3.3` to pure `ℚ` via `(1 - 1/k)^k < 1/2` (`one_sub_inv_pow_lt_half`,
     `v0_thm33_fourier_concentration_rat`), and constructs explicit multilinear `MvPolynomial`
     `L₂`-approximators of degree `< K` (`cor81_l2_approx_poly`).
-/

namespace PNP.DeMorganNoiseStabilityFourierTheorem

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core
open PNP.DeMorganGeneralizedKhrapchenkoCore

/-! ## Section 1: Walsh–Hadamard Basis, Parseval, Convolution, and Product Functions -/

section FourierAnalysis

/-- `{±1}`-valued Walsh–Hadamard character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` over `ℝ`. -/
def chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, (if x i then -1 else 1)

/-- Rational Walsh–Hadamard character `χ_S(x)` over `ℚ`. -/
def chiRat {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ S, (if x i then -1 else 1)

/-- Casting `chiRat` to `ℝ` equals `chi`. -/
@[simp] theorem chiRat_cast {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (chiRat S x : ℝ) = chi S x := by
  simp only [chiRat, chi, Rat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- `χ_∅(x) = 1`. -/
@[simp] theorem chi_empty {n : Nat} (x : Fin n → Bool) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

/-- `χ_{ {i} }(x) = (-1)^{x_i}`. -/
@[simp] theorem chi_singleton {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    chi ({i} : Finset (Fin n)) x = if x i then -1 else 1 := by
  simp [chi]

/-- `χ_S(x)² = 1`. -/
@[simp] theorem chi_sq {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  trans (∏ _i ∈ S, (1 : ℝ))
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> norm_num
  · simp

/-- `χ_S(x) * χ_S(x) = 1`. -/
@[simp] theorem chi_mul_self {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi S x = 1 := by
  rw [← sq, chi_sq]

/-- `χ_S` is multiplicative over bitwise XOR `x ⊕ y`. -/
theorem chi_xor {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (fun i => xor (x i) (y i)) = chi S x * chi S y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Flipping coordinate `i` multiplies `χ_S` by `-1` iff `i ∈ S`. -/
theorem chi_flipBit {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    chi S (flipBit x i) = if i ∈ S then -chi S x else chi S x := by
  unfold chi
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest :
        (∏ j ∈ S.erase i, (if flipBit x i j then (-1 : ℝ) else 1)) =
        ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [flipBit_of_ne x (Finset.mem_erase.mp hj).1]
    rw [hrest, flipBit_self]
    cases x i <;> norm_num
  · simp only [hi, ↓reduceIte]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [flipBit_of_ne x hne]

/-- Product of `χ_S x * χ_T x` written as a full product over `Fin n`. -/
private theorem chi_mul_chi_eq_full_prod {n : Nat} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x =
      ∏ i : Fin n, (if (i ∈ S) ≠ (i ∈ T) then (if x i then -1 else 1) else 1) := by
  have hS : chi S x = ∏ i : Fin n, (if i ∈ S then (if x i then -1 else 1) else 1) := by
    symm; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    unfold chi; congr 1; ext i; simp
  have hT : chi T x = ∏ i : Fin n, (if i ∈ T then (if x i then -1 else 1) else 1) := by
    symm; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    unfold chi; congr 1; ext i; simp
  rw [hS, hT, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> cases hx : x i <;> simp [hs, ht]

/-- Character orthogonality sum: `∑ x, χ_S(x) χ_T(x) = 2ⁿ` if `S = T` and `0` otherwise. -/
theorem sum_chi_mul_chi {n : Nat} (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, chi S x * chi T x) = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_mul_chi_eq_full_prod]
  rw [sum_pi_bool_prod (fun i b => if (i ∈ S) ≠ (i ∈ T) then (if b then -1 else 1) else 1)]
  by_cases hST : S = T
  · subst hST
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    trans (∏ _i : Fin n, (2 : ℝ))
    · refine Finset.prod_congr rfl fun _ _ => by norm_num
    · simp
  · simp only [hST, ↓reduceIte]
    have hdiff : ∃ i : Fin n, (i ∈ S) ≠ (i ∈ T) := by
      by_contra hall; push Not at hall
      exact hST (Finset.ext fun i => by simp [hall i])
    rcases hdiff with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Dual orthogonality sum over subsets `S : Finset (Fin n)`:
`∑ S, χ_S(x) χ_S(y) = 2ⁿ` if `x = y` and `0` otherwise. -/
theorem sum_subsets_chi_mul_chi {n : Nat} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), chi S x * chi S y) = if x = y then (2 : ℝ) ^ n else 0 := by
  have hterm : ∀ S : Finset (Fin n),
      chi S x * chi S y = ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S
    unfold chi
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> simp
  simp_rw [hterm]
  have huniv : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [huniv, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    trans (∏ _i : Fin n, (2 : ℝ))
    · refine Finset.prod_congr rfl fun _ _ => by norm_num
    · simp
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hne with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Normalized Boolean inner product `⟨f, g⟩ = 2⁻ⁿ ∑_{x ∈ {0,1}ⁿ} f(x) g(x)`. -/
noncomputable def boolInnerProd {n : Nat} (f g : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * g x

/-- Symmetry of `boolInnerProd`. -/
theorem boolInnerProd_symm {n : Nat} (f g : (Fin n → Bool) → ℝ) :
    boolInnerProd f g = boolInnerProd g f := by
  unfold boolInnerProd; congr 1
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Linearity in the left argument of `boolInnerProd`. -/
theorem boolInnerProd_add_left {n : Nat} (f₁ f₂ g : (Fin n → Bool) → ℝ) :
    boolInnerProd (fun x => f₁ x + f₂ x) g = boolInnerProd f₁ g + boolInnerProd f₂ g := by
  unfold boolInnerProd
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]

/-- Negation in the left argument of `boolInnerProd`. -/
theorem boolInnerProd_neg_left {n : Nat} (f g : (Fin n → Bool) → ℝ) :
    boolInnerProd (fun x => -f x) g = -boolInnerProd f g := by
  unfold boolInnerProd
  simp_rw [neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Nonnegativity of self-inner-product `⟨f, f⟩`. -/
theorem boolInnerProd_self_nonneg {n : Nat} (f : (Fin n → Bool) → ℝ) :
    0 ≤ boolInnerProd f f := by
  unfold boolInnerProd
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => mul_self_nonneg (f x))

/-- Character orthonormality under `boolInnerProd`: `⟨χ_S, χ_T⟩ = δ_{S, T}`. -/
theorem chi_orthogonality {n : Nat} (S T : Finset (Fin n)) :
    boolInnerProd (chi S) (chi T) = if S = T then 1 else 0 := by
  unfold boolInnerProd
  rw [sum_chi_mul_chi]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  by_cases h : S = T
  · simp [h, h2ne]
  · simp [h]

/-- Fourier coefficient `f̂(S) = ⟨f, χ_S⟩ = 2⁻ⁿ ∑_x f(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : Nat} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  boolInnerProd f (chi S)

/-- Rational Fourier coefficient `f̂(S)` of a Boolean function `f : (Fin n → Bool) → Bool`. -/
def fourierCoeffRat {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℚ :=
  ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (if f x then (1 : ℚ) else 0) * chiRat S x

/-- `{0, 1}`-valued real embedding of a Boolean function `f : (Fin n → Bool) → Bool`. -/
def boolToReal {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  if f x then 1 else 0

/-- Casting `fourierCoeffRat` to `ℝ` equals `fourierCoeff (boolToReal f)`. -/
@[simp] theorem fourierCoeffRat_cast {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    (fourierCoeffRat f S : ℝ) = fourierCoeff (boolToReal f) S := by
  unfold fourierCoeffRat fourierCoeff boolInnerProd boolToReal
  simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> simp

/-- Fourier expansion (`Proposition 2.4`): `f(x) = ∑_{S ⊆ [n]} f̂(S) χ_S(x)`. -/
theorem fourier_expansion {n : Nat} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  unfold fourierCoeff boolInnerProd
  have hS : ∀ S : Finset (Fin n),
      (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool, f y * chi S y) * chi S x =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool, f y * (chi S y * chi S x) := fun S => by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hS]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ S : Finset (Fin n), f y * (chi S y * chi S x)) =
      if y = x then (2 : ℝ) ^ n * f x else 0 := by
    intro y
    rw [← Finset.mul_sum, sum_subsets_chi_mul_chi y x]
    by_cases h : y = x
    · subst h; simp [mul_comm]
    · simp [h]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]

/-- Plancherel's theorem (`Proposition 2.5`): `⟨f, g⟩ = ∑_S f̂(S) ĝ(S)`. -/
theorem plancherel {n : Nat} (f g : (Fin n → Bool) → ℝ) :
    boolInnerProd f g = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  have hexp : ∀ x : Fin n → Bool,
      f x * g x = ∑ S : Finset (Fin n), fourierCoeff f S * (chi S x * g x) := by
    intro x
    conv_lhs => rw [fourier_expansion f x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  unfold boolInnerProd
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]
  have hcomm : (∑ x : Fin n → Bool, chi S x * g x) = ∑ x : Fin n → Bool, g x * chi S x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  unfold fourierCoeff boolInnerProd
  rw [hcomm]
  ring

/-- Parseval's theorem (`Proposition 2.5`): `⟨f, f⟩ = ∑_S f̂(S)²`. -/
theorem parseval {n : Nat} (f : (Fin n → Bool) → ℝ) :
    boolInnerProd f f = ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
  simpa [sq] using plancherel f f

/-- For `{0, 1}`-valued Boolean `f`, `f̂(∅) = α(f)`. -/
@[simp] theorem fourierCoeff_boolToReal_empty {n : Nat} (f : (Fin n → Bool) → Bool) :
    fourierCoeff (boolToReal f) ∅ = acceptProb f := by
  unfold fourierCoeff boolInnerProd boolToReal acceptProb trueSet
  simp only [chi_empty, mul_one]
  rw [Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> simp

/-- For `{0, 1}`-valued Boolean `f`, `⟨f, f⟩ = ‖f‖₂² = α(f)`. -/
@[simp] theorem l2NormSq_boolToReal {n : Nat} (f : (Fin n → Bool) → Bool) :
    boolInnerProd (boolToReal f) (boolToReal f) = acceptProb f := by
  have h := fourierCoeff_boolToReal_empty f
  unfold fourierCoeff at h
  unfold boolInnerProd at h ⊢
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> simp [boolToReal]

/-- Parseval for Boolean `f`: `∑_S f̂(S)² = α(f)`. -/
theorem parseval_boolToReal {n : Nat} (f : (Fin n → Bool) → Bool) :
    (∑ S : Finset (Fin n), fourierCoeff (boolToReal f) S ^ 2) = acceptProb f := by
  rw [← parseval, l2NormSq_boolToReal]

/-- Rational Parseval identity for Boolean `f` over `ℚ`. -/
theorem parseval_boolToReal_rat {n : Nat} (f : (Fin n → Bool) → Bool) :
    (∑ S : Finset (Fin n), fourierCoeffRat f S ^ 2) = acceptProbRat f := by
  have hr := parseval_boolToReal f
  have hcast :
      ((∑ S : Finset (Fin n), fourierCoeffRat f S ^ 2 : ℚ) : ℝ) = (acceptProbRat f : ℝ) := by
    simp only [Rat.cast_sum, Rat.cast_pow, fourierCoeffRat_cast, acceptProbRat_cast]
    exact hr
  exact_mod_cast hcast

/-- Boolean cube convolution (`Definition 2.6`): `(f * g)(x) = 2⁻ⁿ ∑_y f(x ⊕ y) g(y)`. -/
noncomputable def boolConv {n : Nat} (f g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool, f (fun i => xor (x i) (y i)) * g y

/-- Convolution theorem (`Proposition 2.7`): `(f * g)^ (S) = f̂(S) ĝ(S)`. -/
theorem fourierCoeff_boolConv {n : Nat} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (boolConv f g) S = fourierCoeff f S * fourierCoeff g S := by
  unfold fourierCoeff boolInnerProd boolConv
  have hLHS :
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool,
          (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool, f (fun i => xor (x i) (y i)) * g y) * chi S x =
      ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
        ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * (f (fun i => xor (x i) (y i)) * g y) * chi S x) := by
    rw [Finset.mul_sum]
    have hinner1 : ∀ x : Fin n → Bool,
        ((2 : ℝ) ^ n)⁻¹ *
          ((((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool, f (fun i => xor (x i) (y i)) * g y) * chi S x) =
        ∑ y : Fin n → Bool,
          ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * (f (fun i => xor (x i) (y i)) * g y) * chi S x) :=
      fun x => by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hinner1]
    exact Finset.sum_comm
  rw [hLHS]
  have hre : ∀ y : Fin n → Bool,
      (∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        (f (fun i => xor (x i) (y i)) * g y) * chi S x)) =
      (g y * chi S y) *
        (((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → Bool, f z * chi S z)) := by
    intro y
    have hbij :
        (∑ x : Fin n → Bool, f (fun i => xor (x i) (y i)) * chi S x) =
        ∑ z : Fin n → Bool, f z * (chi S z * chi S y) := by
      refine Fintype.sum_equiv
        (Equiv.mk (fun x i => xor (x i) (y i)) (fun z i => xor (z i) (y i))
          (fun x => funext fun i => by dsimp only; cases x i <;> cases y i <;> rfl)
          (fun z => funext fun i => by dsimp only; cases z i <;> cases y i <;> rfl))
        _ _ fun x => ?_
      dsimp only [Equiv.coe_fn_mk]
      have hback : x = fun i => xor (xor (x i) (y i)) (y i) :=
        funext fun i => by cases x i <;> cases y i <;> rfl
      conv_lhs => rhs; rw [hback]
      rw [chi_xor]
    trans (((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * g y)) *
        ∑ x : Fin n → Bool, f (fun i => xor (x i) (y i)) * chi S x
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · rw [hbij]
      simp_rw [← mul_assoc (f _)]
      rw [← Finset.sum_mul]
      ring
  rw [Finset.sum_congr rfl fun y _ => hre y, ← Finset.sum_mul]
  ring

/-- Product function Fourier formula (`Proposition 2.8`):
if `f(x) = ∏ i, g i (x i)`, then `f̂(S) = ∏ i, ((g i false + (if i ∈ S then -g i true else g i true)) / 2)`. -/
theorem fourierCoeff_prod {n : Nat} (g : Fin n → Bool → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => ∏ i : Fin n, g i (x i)) S =
      ∏ i : Fin n, (g i false + (if i ∈ S then -g i true else g i true)) / 2 := by
  unfold fourierCoeff boolInnerProd
  have hprod : ∀ x : Fin n → Bool,
      (∏ i : Fin n, g i (x i)) * chi S x =
      ∏ i : Fin n, (g i (x i) * (if i ∈ S then (if x i then -1 else 1) else 1)) := by
    intro x
    have hchi : chi S x = ∏ i : Fin n, (if i ∈ S then (if x i then -1 else 1) else 1) := by
      symm; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      unfold chi; congr 1; ext i; simp
    rw [hchi, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [sum_pi_bool_prod (fun i b => g i b * (if i ∈ S then (if b then -1 else 1) else 1))]
  have h2pow : ((2 : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (2 : ℝ)⁻¹ := by simp
  rw [h2pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi] <;> ring

end FourierAnalysis

/-! ## Section 2: Inline Original `Lemmas 6.1–6.4`, `Proposition 4.2`, and `Corollary 1.3` -/

section FourierNoiseStability

/-- Indicator function `1_A(x)` over `ℝ`. -/
def indFinset {n : Nat} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) : ℝ :=
  if x ∈ A then 1 else 0

/-- Noise distribution weight `I_p(x) = p^{wt(x)} (1 - p)^{n - wt(x)} = ∏ i, (if x i then p else 1 - p)`. -/
def noiseVec {n : Nat} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (if x i then p else 1 - p)

/-- Relating `noiseVec p (x ⊕ y)` directly to `noiseKernel p x y`. -/
theorem noiseVec_xor_eq_noiseKernel {n : Nat} (p : ℝ) (x y : Fin n → Bool) :
    noiseVec p (fun i => xor (x i) (y i)) = noiseKernel p x y := by
  rw [noiseKernel_eq_prod]
  unfold noiseVec
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- **Original Report `Lemma 6.4`:**
Single-coordinate Fourier coefficients of `I_p` are `1/2` (`∅`) and `(1 - 2p)/2` (`{0}`). -/
theorem lemma64_bit_fourier (p : ℝ) :
    fourierCoeff (noiseVec (n := 1) p) ∅ = 1 / 2 ∧
    fourierCoeff (noiseVec (n := 1) p) {0} = (1 - 2 * p) / 2 := by
  have h0 := fourierCoeff_prod (fun (_ : Fin 1) (b : Bool) => if b then p else 1 - p) ∅
  have h1 := fourierCoeff_prod (fun (_ : Fin 1) (b : Bool) => if b then p else 1 - p) {0}
  have hnv : noiseVec (n := 1) p = fun x => ∏ _i : Fin 1, (if x _i then p else 1 - p) := rfl
  rw [hnv, h0, h1]
  simp only [Finset.notMem_empty, Finset.mem_singleton, Fin.prod_univ_one]
  refine ⟨by simp, by simp; ring⟩

/-- **Original Report `Lemma 6.3`:**
For every `S ⊆ [n]` and `p : ℝ`, `I_p^(S) = (1 - 2p)^{|S|} / 2ⁿ`. -/
theorem lemma63_noiseVec_fourier {n : Nat} (p : ℝ) (S : Finset (Fin n)) :
    fourierCoeff (noiseVec p) S = (1 - 2 * p) ^ S.card / (2 : ℝ) ^ n := by
  have hp := fourierCoeff_prod (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p) S
  have hnv : noiseVec p = fun x => ∏ i : Fin n, (if x i then p else 1 - p) := rfl
  rw [hnv, hp]
  have hprod_ite :
      (∏ i : Fin n, ((if (false : Bool) then p else 1 - p) +
        (if i ∈ S then -(if (true : Bool) then p else 1 - p)
          else (if (true : Bool) then p else 1 - p))) / 2) =
      ∏ i : Fin n, if i ∈ S then (1 - 2 * p) / 2 else 1 / 2 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]; ring
    · simp [hi]
  rw [hprod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hfilt1 : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
  have hfilt2 : (Finset.univ.filter fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
  rw [hfilt1, hfilt2, div_pow, div_pow, one_pow]
  have hcard : S.card + Sᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.add_sub_cancel' (by have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this)
  rw [div_mul_div_comm, mul_one, ← pow_add, hcard]

/-- **Original Report `Lemma 6.2`:**
For any `A, B ⊆ {0,1}ⁿ` and `p : ℝ`,
`H_p(A, B) = 2^{2n} ∑_S 1_A^(S) 1_B^(S) I_p^(S)`. -/
theorem lemma62_Hp_eq_fourier {n : Nat} (p : ℝ) (A B : Finset (Fin n → Bool)) :
    Hp p A B = (2 : ℝ) ^ (2 * n) *
      ∑ S : Finset (Fin n),
        fourierCoeff (indFinset A) S * fourierCoeff (indFinset B) S *
          fourierCoeff (noiseVec p) S := by
  have hHp : Hp p A B = (2 : ℝ) ^ (2 * n) *
      boolInnerProd (boolConv (indFinset A) (noiseVec p)) (indFinset B) := by
    unfold boolInnerProd boolConv Hp
    have hsum :
        (∑ x : Fin n → Bool,
          (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool,
            indFinset A (fun i => xor (x i) (y i)) * noiseVec p y) * indFinset B x) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ a ∈ A, ∑ b ∈ B, noiseKernel p a b := by
      have hcomm :
          (∑ x : Fin n → Bool,
            (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool,
              indFinset A (fun i => xor (x i) (y i)) * noiseVec p y) * indFinset B x) =
          ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            indFinset B x * indFinset A (fun i => xor (x i) (y i)) * noiseVec p y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hcomm]
      congr 1
      have hinner : ∀ x : Fin n → Bool,
          (∑ y : Fin n → Bool,
            indFinset B x * indFinset A (fun i => xor (x i) (y i)) * noiseVec p y) =
          ∑ a : Fin n → Bool, indFinset B x * indFinset A a * noiseKernel p a x := by
        intro x
        refine Fintype.sum_equiv
          (Equiv.mk (fun y i => xor (x i) (y i)) (fun a i => xor (x i) (a i))
            (fun y => funext fun i => by cases hx : x i <;> cases hy : y i <;> simp [hx, hy])
            (fun a => funext fun i => by cases hx : x i <;> cases ha : a i <;> simp [hx, ha]))
          _ _ fun y => ?_
        dsimp only [Equiv.coe_fn_mk]
        have hy' : y = fun i => xor ((fun j => xor (x j) (y j)) i) (x i) :=
          funext fun i => by cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
        conv_lhs => rhs; rw [hy']
        rw [noiseVec_xor_eq_noiseKernel]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hfiltA :
          (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
            indFinset B b * indFinset A a * noiseKernel p a b) =
          ∑ a ∈ A, ∑ b ∈ B, noiseKernel p a b := by
        have hrow : ∀ a : Fin n → Bool,
            (∑ b : Fin n → Bool, indFinset B b * indFinset A a * noiseKernel p a b) =
            if a ∈ A then ∑ b ∈ B, noiseKernel p a b else 0 := by
          intro a
          by_cases ha : a ∈ A
          · simp only [ha, ↓reduceIte, indFinset]
            trans (∑ b : Fin n → Bool, if b ∈ B then noiseKernel p a b else 0)
            · refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ B <;> simp [hb]
            · rw [← Finset.sum_filter]; congr 1; ext b; simp
          · simp only [ha, ↓reduceIte, indFinset]
            apply Finset.sum_eq_zero; intro b _; simp
        simp_rw [hrow, ← Finset.sum_filter]
        congr 1; ext a; simp
      exact hfiltA
    rw [hsum]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2eq : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← pow_add, two_mul]
    rw [h2eq]
    field_simp [h2ne]
  rw [hHp, plancherel]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_boolConv]
  ring

/-- Specializing `Lemma 6.2` to `A = B` with `Lemma 6.3` gives
`H_p(A, A) = 2ⁿ ∑_S (1 - 2p)^{|S|} 1_A^(S)²`. -/
theorem Hp_self_eq_fourier {n : Nat} (p : ℝ) (A : Finset (Fin n → Bool)) :
    Hp p A A = (2 : ℝ) ^ n *
      ∑ S : Finset (Fin n), (1 - 2 * p) ^ S.card * fourierCoeff (indFinset A) S ^ 2 := by
  rw [lemma62_Hp_eq_fourier]
  simp_rw [lemma63_noiseVec_fourier]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2eq : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← pow_add, two_mul]
  rw [h2eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  field_simp [h2ne]

/-- **Proposition 4.2 / Original `Lemma 6.1` (`NS_p` Fourier Formula):**
For every `f : (Fin n → Bool) → Bool` and every `p : ℝ`,
`NS_p(f) = 1 - 2 f̂(∅) + 2 ∑_{S ⊆ [n]} (1 - 2p)^{|S|} f̂(S)²`. -/
theorem prop42_ns_p_eq_fourier {n : Nat} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    ns_p p f = 1 - 2 * fourierCoeff (boolToReal f) ∅ +
      2 * ∑ S : Finset (Fin n), (1 - 2 * p) ^ S.card * fourierCoeff (boolToReal f) S ^ 2 := by
  have hind : indFinset (trueSet f) = boolToReal f := by
    ext x
    simp only [indFinset, trueSet, Finset.mem_filter, Finset.mem_univ, true_and, boolToReal]
  rw [ns_p_eq_of_full_partition]
  have hself := Hp_self_eq (n := n) p (trueSet_disjoint_falseSet f)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (by simp only [Finset.union_empty]; exact trueSet_union_falseSet f)
  rw [Hp_empty_right, sub_zero] at hself
  have hAB : Hp p (trueSet f) (falseSet f) = ((trueSet f).card : ℝ) - Hp p (trueSet f) (trueSet f) := by
    linarith
  rw [hAB, Hp_self_eq_fourier, hind, fourierCoeff_boolToReal_empty]
  unfold acceptProb
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]
  ring

/-- **Corollary 1.3 (Weighted Fourier Sum Lower Bound):**
For every De Morgan formula `φ` computing `f` and every `δ ∈ [0, 1]`,
`∑_{S ⊆ [n]} δ^{|S|} f̂(S)² ≥ α(f) - ((1 - δ) / 2) √(L(φ) · α(f) · (1 - α(f)))`. -/
theorem cor13_weighted_fourier_sum_ge {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    acceptProb f - ((1 - δ) / 2) * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
      ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff (boolToReal f) S ^ 2 := by
  let p : ℝ := (1 - δ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have h12p : 1 - 2 * p = δ := by dsimp only [p]; ring
  have hns := ns_p_ge_of_dmFormula φ f hf hp0 hp1
  rw [prop42_ns_p_eq_fourier, h12p, fourierCoeff_boolToReal_empty] at hns
  dsimp only [p] at hns
  linarith

/-- Minimal-leaf-size `L*(f)` form of `Corollary 1.3`. -/
theorem cor13_weighted_fourier_sum_ge_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    acceptProb f -
        ((1 - δ) / 2) * Real.sqrt ((minLeafSize f : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
      ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff (boolToReal f) S ^ 2 := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  rw [← hsz]
  exact cor13_weighted_fourier_sum_ge φ f hφ hδ0 hδ1

end FourierNoiseStability

/-! ## Section 3: Average Sensitivity, Repaired `Theorem 1.4` (`K ≥ 2`), Falsifiers, and `Corollary 8.1` -/

section ConcentrationAndSensitivity

/-- Average sensitivity (total influence) `AS(f) = ∑_{i ∈ [n]} Pr_x[f(x) ≠ f(x^{(i)})]`. -/
noncomputable def avgSensitivity {n : Nat} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then 1 else 0

/-- **Inline `[KKL88]` Identity (`Fact 8.3`):**
For every Boolean function `f : (Fin n → Bool) → Bool`,
`AS(f) = 4 ∑_{S ⊆ [n]} |S| f̂(S)²`. -/
theorem avgSensitivity_eq_fourier {n : Nat} (f : (Fin n → Bool) → Bool) :
    avgSensitivity f =
      4 * ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2 := by
  have hcoord : ∀ i : Fin n,
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then (1 : ℝ) else 0) =
      4 * ∑ S : Finset (Fin n), (if i ∈ S then (1 : ℝ) else 0) *
        fourierCoeff (boolToReal f) S ^ 2 := by
    intro i
    let g : (Fin n → Bool) → ℝ := fun x => boolToReal f x - boolToReal f (flipBit x i)
    have hsq : ∀ x : Fin n → Bool,
        g x * g x = if f x ≠ f (flipBit x i) then (1 : ℝ) else 0 := by
      intro x
      dsimp only [g, boolToReal]
      cases hfx : f x <;> cases hfl : f (flipBit x i) <;> simp
    have hinner : boolInnerProd g g =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then 1 else 0 := by
      unfold boolInnerProd; simp_rw [hsq]
    have hflip_coeff : ∀ S : Finset (Fin n),
        fourierCoeff (fun x => boolToReal f (flipBit x i)) S =
        if i ∈ S then -fourierCoeff (boolToReal f) S else fourierCoeff (boolToReal f) S := by
      intro S
      unfold fourierCoeff boolInnerProd
      have heq :
          (∑ x : Fin n → Bool, boolToReal f (flipBit x i) * chi S x) =
          ∑ y : Fin n → Bool, boolToReal f y * chi S (flipBit y i) := by
        refine Fintype.sum_equiv
          (Equiv.mk (fun x => flipBit x i) (fun y => flipBit y i)
            (fun x => flipBit_flipBit x i) (fun y => flipBit_flipBit y i))
          _ _ fun x => ?_
        simp only [Equiv.coe_fn_mk, flipBit_flipBit]
      rw [heq]
      simp_rw [chi_flipBit]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
      · simp only [hi, ↓reduceIte]
    have hg_coeff : ∀ S : Finset (Fin n),
        fourierCoeff g S = if i ∈ S then 2 * fourierCoeff (boolToReal f) S else 0 := by
      intro S
      have hlin : fourierCoeff g S =
          fourierCoeff (boolToReal f) S - fourierCoeff (fun x => boolToReal f (flipBit x i)) S := by
        unfold fourierCoeff boolInnerProd g
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [hlin, hflip_coeff]
      by_cases hi : i ∈ S
      · simp [hi]; ring
      · simp [hi]
    rw [← hinner, parseval]
    simp_rw [hg_coeff]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]; ring
    · simp [hi]
  unfold avgSensitivity
  simp_rw [hcoord, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [← Finset.sum_mul, Finset.sum_boole]
  rw [show (Finset.univ.filter fun i : Fin n => i ∈ S) = S from by ext i; simp]

/-- Average sensitivity expressed directly via Khrapchenko boundary edges `|H(f⁻¹(1), f⁻¹(0))|`:
`AS(f) = 2 · |H(f⁻¹(1), f⁻¹(0))| / 2ⁿ`. -/
theorem avgSensitivity_eq_khrapchenko {n : Nat} (f : (Fin n → Bool) → Bool) :
    avgSensitivity f =
      2 * ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) / (2 : ℝ) ^ n := by
  have hsum :
      (∑ i : Fin n, ∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then (1 : ℝ) else 0) =
      2 * ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) := by
    have hsplit : ∀ i : Fin n,
        (∑ x : Fin n → Bool, if f x ≠ f (flipBit x i) then (1 : ℝ) else 0) =
        (∑ x ∈ trueSet f, if f (flipBit x i) = false then (1 : ℝ) else 0) +
        (∑ x ∈ falseSet f, if f (flipBit x i) = true then (1 : ℝ) else 0) := by
      intro i
      have hdisj := trueSet_disjoint_falseSet f
      have huniv := trueSet_union_falseSet f
      rw [← huniv, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hfx := (Finset.mem_filter.mp hx).2
        simp only [hfx]
        cases hfl : f (flipBit x i) <;> simp
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hfx := (Finset.mem_filter.mp hx).2
        simp only [hfx]
        cases hfl : f (flipBit x i) <;> simp
    have hsym : ∀ i : Fin n,
        (∑ x ∈ falseSet f, if f (flipBit x i) = true then (1 : ℝ) else 0) =
        (∑ x ∈ trueSet f, if f (flipBit x i) = false then (1 : ℝ) else 0) := by
      intro i
      have heq_f : ∀ S : Finset (Fin n → Bool),
          (∑ x ∈ S, if f (flipBit x i) = true then (1 : ℝ) else 0) =
          ((S.filter fun x => f (flipBit x i) = true).card : ℝ) := by
        intro S; simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have heq_t : ∀ S : Finset (Fin n → Bool),
          (∑ x ∈ S, if f (flipBit x i) = false then (1 : ℝ) else 0) =
          ((S.filter fun x => f (flipBit x i) = false).card : ℝ) := by
        intro S; simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [heq_f, heq_t]
      congr 1
      refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        simp only [Finset.mem_filter, trueSet, Finset.mem_univ, true_and, flipBit_flipBit]
        exact ⟨hx'.2, (Finset.mem_filter.mp hx'.1).2⟩
      · intro x₁ _ x₂ _ heq
        have := congrArg (fun z => flipBit z i) heq
        simpa using this
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine ⟨flipBit y i, ?_, flipBit_flipBit y i⟩
        simp only [Finset.mem_filter, falseSet, Finset.mem_univ, true_and, flipBit_flipBit]
        exact ⟨hy'.2, (Finset.mem_filter.mp hy'.1).2⟩
    have hcount :
        (∑ i : Fin n, ∑ x ∈ trueSet f, if f (flipBit x i) = false then (1 : ℝ) else 0) =
        ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) := by
      rw [Finset.sum_comm]
      have hrow : ∀ a ∈ trueSet f,
          (∑ i : Fin n, if f (flipBit a i) = false then (1 : ℝ) else 0) =
          (((falseSet f).filter fun b => hammingDist a b = 1).card : ℝ) := by
        intro a _
        have h1 :
            (∑ i : Fin n, if f (flipBit a i) = false then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin n => f (flipBit a i) = false).card : ℝ) := by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [h1]
        congr 1
        refine Finset.card_bij (fun i _ => flipBit a i) ?_ ?_ ?_
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, falseSet, Finset.mem_univ, true_and]
          exact ⟨hi', (hammingDist_eq_one_iff a (flipBit a i)).mpr ⟨i, rfl⟩⟩
        · intro i₁ _ i₂ _ heq
          by_contra hne
          have hbit := congrFun heq i₁
          rw [flipBit_self, flipBit_of_ne a hne] at hbit
          cases h : a i₁ <;> rw [h] at hbit <;> cases hbit
        · intro b hb
          have hb' := Finset.mem_filter.mp hb
          obtain ⟨i, hi_eq⟩ := (hammingDist_eq_one_iff a b).mp hb'.2
          refine ⟨i, ?_, hi_eq.symm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hi_eq]
          exact (Finset.mem_filter.mp hb'.1).2
      rw [Finset.sum_congr rfl hrow]
      unfold khrapchenkoPairs
      have hcard_eq :
          ((trueSet f ×ˢ falseSet f).filter fun ab => hammingDist ab.1 ab.2 = 1).card =
          ∑ a ∈ trueSet f, ((falseSet f).filter fun b => hammingDist a b = 1).card := by
        have hfp :
            ((trueSet f ×ˢ falseSet f).filter fun ab => hammingDist ab.1 ab.2 = 1) =
            (trueSet f).biUnion fun a =>
              ((falseSet f).filter fun b => hammingDist a b = 1).map
                ⟨fun b => (a, b), fun _ _ h => by cases h; rfl⟩ := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
          constructor
          · rintro ⟨⟨ha, hb⟩, hdist⟩; exact ⟨a, ha, b, ⟨hb, hdist⟩, rfl⟩
          · rintro ⟨a', ha', b', ⟨hb', hdist⟩, heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact ⟨⟨ha', hb'⟩, hdist⟩
        rw [hfp, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
        · intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_map] at hp1 hp2
          rcases hp1 with ⟨b₁, _, heq1⟩
          rcases hp2 with ⟨b₂, _, heq2⟩
          change (a₁, b₁) = p at heq1
          change (a₂, b₂) = p at heq2
          exact hne (congrArg Prod.fst (heq1.trans heq2.symm))
      rw [hcard_eq, Nat.cast_sum]
    simp_rw [hsplit, hsym, Finset.sum_add_distrib, hcount]
    ring
  unfold avgSensitivity
  rw [← Finset.mul_sum, hsum, mul_comm ((2 : ℝ) ^ n)⁻¹ _, div_eq_mul_inv]

/-- **Original Report `Corollary 8.4` (`AS(f)` Upper Bound):**
For every De Morgan formula `φ` computing `f`,
`AS(f)² ≤ 4 · L(φ) · α(f) · (1 - α(f))` and `AS(f) ≤ 2 · √(L(φ) · α(f) · (1 - α(f)))`. -/
theorem cor84_avgSensitivity_le {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) :
    avgSensitivity f ^ 2 ≤ 4 * (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) ∧
    avgSensitivity f ≤ 2 * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) := by
  have hle_min : ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) ^ 2 ≤
      (φ.leafSize : ℝ) * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ) := by
    have hc := classicalKhrapchenko_le_minLeafSize f (trueSet f) (falseSet f)
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have hm : (minLeafSize f : ℝ) ≤ (φ.leafSize : ℝ) := by
      exact_mod_cast minLeafSize_le_leafSize hf
    have hprod_nn : 0 ≤ ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ) := by positivity
    nlinarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
  have hsq : avgSensitivity f ^ 2 ≤
      4 * (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) := by
    rw [avgSensitivity_eq_khrapchenko, one_sub_acceptProb_eq]
    unfold acceptProb
    have hlhs : (2 * ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) / (2 : ℝ) ^ n) ^ 2 =
        4 * ((khrapchenkoPairs (trueSet f) (falseSet f)).card : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
      field_simp [h2ne]; ring
    have hrhs : 4 * (φ.leafSize : ℝ) * (((trueSet f).card : ℝ) / (2 : ℝ) ^ n) *
        (((falseSet f).card : ℝ) / (2 : ℝ) ^ n) =
        4 * ((φ.leafSize : ℝ) * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ)) /
          ((2 : ℝ) ^ n) ^ 2 := by
      field_simp [h2ne]
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hsq, ?_⟩
  have hα := acceptProb_bounds f
  have hrad_nn : 0 ≤ (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hα.1) (sub_nonneg.mpr hα.2)
  have hAS_nn : 0 ≤ avgSensitivity f := by
    unfold avgSensitivity
    refine Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hbound_nn :
      0 ≤ 2 * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) := by
    positivity
  have hsq2 : avgSensitivity f ^ 2 ≤
      (2 * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]
    linarith
  nlinarith

/-- Minimal-leaf-size `L*(f)` form of `Corollary 8.4`. -/
theorem cor84_avgSensitivity_le_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) :
    avgSensitivity f ≤ 2 * Real.sqrt ((minLeafSize f : ℝ) * acceptProb f * (1 - acceptProb f)) := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  rw [← hsz]
  exact (cor84_avgSensitivity_le φ f hφ).2

/-- Light Fourier mass sum `∑_{|S| < K} f̂(S)²` over `ℝ`. -/
noncomputable def fourierWeightBelow {n : Nat} (f : (Fin n → Bool) → Bool) (K : Nat) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < K),
    fourierCoeff (boolToReal f) S ^ 2

/-- Rational light Fourier mass sum `∑_{|S| < K} f̂(S)²` over `ℚ`. -/
def fourierWeightBelowRat {n : Nat} (f : (Fin n → Bool) → Bool) (K : Nat) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < K),
    fourierCoeffRat f S ^ 2

/-- Casting `fourierWeightBelowRat` to `ℝ` equals `fourierWeightBelow`. -/
@[simp] theorem fourierWeightBelowRat_cast {n : Nat} (f : (Fin n → Bool) → Bool) (K : Nat) :
    (fourierWeightBelowRat f K : ℝ) = fourierWeightBelow f K := by
  unfold fourierWeightBelowRat fourierWeightBelow
  simp only [Rat.cast_sum, Rat.cast_pow, fourierCoeffRat_cast]

/-- Key `AS(f)`-to-`fourierWeightBelow` inequality for any integer threshold `K ≥ 2`:
`(K - 1) · W_{< K} ≥ (K - 1) · α + α · (1 - α) - AS(f) / 4`. -/
theorem fourierWeightBelow_kkl_step {n : Nat} (f : (Fin n → Bool) → Bool) {K : Nat}
    (hK : 2 ≤ K) :
    ((K - 1 : Nat) : ℝ) * acceptProb f + acceptProb f * (1 - acceptProb f) -
        avgSensitivity f / 4 ≤
      ((K - 1 : Nat) : ℝ) * fourierWeightBelow f K := by
  let light : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card < K
  let heavy : Finset (Finset (Fin n)) := Finset.univ.filter fun S => K ≤ S.card
  have hdisj : Disjoint light heavy := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have huniv : light ∪ heavy = Finset.univ := by
    ext S; simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge S.card K
  have hlight_pos :
      (∑ S ∈ light.erase ∅, (1 : ℝ) * fourierCoeff (boolToReal f) S ^ 2) ≤
      ∑ S ∈ light, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2 := by
    have h1 :
        (∑ S ∈ light.erase ∅, (1 : ℝ) * fourierCoeff (boolToReal f) S ^ 2) ≤
        ∑ S ∈ light.erase ∅, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2 := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have h2 :
        (∑ S ∈ light.erase ∅, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2) ≤
        ∑ S ∈ light, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun S _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    exact le_trans h1 h2
  have hmem_empty : (∅ : Finset (Fin n)) ∈ light := by
    simp only [light, Finset.mem_filter, Finset.mem_univ, Finset.card_empty, true_and]
    omega
  have hlight_eq :
      (∑ S ∈ light.erase ∅, (1 : ℝ) * fourierCoeff (boolToReal f) S ^ 2) =
      fourierWeightBelow f K - acceptProb f ^ 2 := by
    simp only [one_mul]
    have hsum_split :
        fourierCoeff (boolToReal f) ∅ ^ 2 +
          ∑ S ∈ light.erase ∅, fourierCoeff (boolToReal f) S ^ 2 =
        fourierWeightBelow f K := by
      unfold fourierWeightBelow
      exact Finset.add_sum_erase light (fun S => fourierCoeff (boolToReal f) S ^ 2) hmem_empty
    rw [fourierCoeff_boolToReal_empty] at hsum_split
    linarith
  have hheavy_ge :
      (K : ℝ) * (acceptProb f - fourierWeightBelow f K) ≤
      ∑ S ∈ heavy, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2 := by
    have hparseval : (∑ S ∈ light, fourierCoeff (boolToReal f) S ^ 2) +
        (∑ S ∈ heavy, fourierCoeff (boolToReal f) S ^ 2) = acceptProb f := by
      rw [← Finset.sum_union hdisj, huniv, parseval_boolToReal]
    have hsub_eq : acceptProb f - fourierWeightBelow f K =
        ∑ S ∈ heavy, fourierCoeff (boolToReal f) S ^ 2 := by
      dsimp only [fourierWeightBelow]
      linarith [hparseval]
    rw [hsub_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : (K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hAS : avgSensitivity f / 4 =
      (∑ S ∈ light, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2) +
      (∑ S ∈ heavy, (S.card : ℝ) * fourierCoeff (boolToReal f) S ^ 2) := by
    rw [avgSensitivity_eq_fourier, ← Finset.sum_union hdisj, huniv]
    ring
  have hKcast : ((K - 1 : Nat) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  rw [hKcast]
  have hcomb :
      (fourierWeightBelow f K - acceptProb f ^ 2) +
        (K : ℝ) * (acceptProb f - fourierWeightBelow f K) ≤ avgSensitivity f / 4 := by
    rw [hAS, ← hlight_eq]
    exact add_le_add hlight_pos hheavy_ge
  linarith

/-- **Repaired `Theorem 1.4` (`O(√s)` Fourier Concentration, Integer Threshold `K ≥ 2`):**
For any De Morgan formula `φ` of leaf size `s = φ.leafSize` computing `f : (Fin n → Bool) → Bool`,
any `ε > 0`, and any integer threshold `K ≥ 2` satisfying the division-free condition
`s · α · (1 - α) ≤ 4 · α² · ((K - 1) · ε + (1 - α))²`, it holds that
`∑_{|S| < K} f̂(S)² ≥ α · (1 - ε)`.
This fixes Revision #1's erroneous literal `k = (1/(2ε)) √(s(1-α)/α) - (1-α)/ε - ε` and eliminates
division by `k - 1 = 0` or `α = 0`. -/
theorem thm14_fourier_concentration_repaired {n : Nat} (φ : DMFormula n)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, φ.eval x = f x) {K : Nat} (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε)
    (hcond : (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) ≤
      4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2) :
    acceptProb f * (1 - ε) ≤ fourierWeightBelow f K := by
  have hα := acceptProb_bounds f
  have hAS := (cor84_avgSensitivity_le φ f hf).1
  have h1α : 0 ≤ 1 - acceptProb f := sub_nonneg.mpr hα.2
  have hrhs_nn : 0 ≤ 2 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
    have hK_nn : (0 : ℝ) ≤ ((K - 1 : Nat) : ℝ) := Nat.cast_nonneg _
    have hα0 : 0 ≤ acceptProb f := hα.1
    positivity
  have hAS_nn : 0 ≤ avgSensitivity f := by
    unfold avgSensitivity
    refine Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsq4 : avgSensitivity f ^ 2 ≤
      (4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f))) ^ 2 := by
    calc avgSensitivity f ^ 2
        ≤ 4 * (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) := hAS
      _ ≤ 4 * (4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2) := by
          linarith
      _ = (4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f))) ^ 2 := by ring
  have hAS_le : avgSensitivity f / 4 ≤
      acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
    have h4 : avgSensitivity f ≤
        4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
      have h4nn : 0 ≤ 4 * acceptProb f * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) := by
        linarith [hrhs_nn]
      nlinarith [hsq4, hAS_nn]
    linarith
  have hkkl := fourierWeightBelow_kkl_step f hK
  have hKpos : (0 : ℝ) < ((K - 1 : Nat) : ℝ) := by
    exact_mod_cast (by omega : 0 < K - 1)
  have hmul : ((K - 1 : Nat) : ℝ) * (acceptProb f * (1 - ε)) ≤
      ((K - 1 : Nat) : ℝ) * fourierWeightBelow f K := by
    linarith
  exact le_of_mul_le_mul_left hmul hKpos

/-- Pure `ℚ` form of repaired `Theorem 1.4` (`K ≥ 2`). -/
theorem thm14_fourier_concentration_rat {n : Nat} (φ : DMFormula n)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, φ.eval x = f x) {K : Nat} (hK : 2 ≤ K)
    {ε : ℚ} (hε : 0 < ε)
    (hcond : (φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) ≤
      4 * acceptProbRat f ^ 2 * (((K - 1 : Nat) : ℚ) * ε + (1 - acceptProbRat f)) ^ 2) :
    acceptProbRat f * (1 - ε) ≤ fourierWeightBelowRat f K := by
  have hcondR : (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) ≤
      4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * (ε : ℝ) + (1 - acceptProb f)) ^ 2 := by
    have hc : (((φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) : ℚ) : ℝ) ≤
        ((4 * acceptProbRat f ^ 2 * (((K - 1 : Nat) : ℚ) * ε + (1 - acceptProbRat f)) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hcond
    simpa [acceptProbRat_cast] using hc
  have hr := thm14_fourier_concentration_repaired φ f hf hK (by exact_mod_cast hε) hcondR
  have hcast : ((acceptProbRat f * (1 - ε) : ℚ) : ℝ) ≤ ((fourierWeightBelowRat f K : ℚ) : ℝ) := by
    simpa [acceptProbRat_cast, fourierWeightBelowRat_cast] using hr
  exact_mod_cast hcast

/-- Constant-function guard for `Theorem 1.4`: when `α ∈ {0, 1}`, threshold `K = 1` suffices
for every `ε ≥ 0`. -/
theorem thm14_const_guard {n : Nat} (f : (Fin n → Bool) → Bool)
    (hconst : acceptProb f = 0 ∨ acceptProb f = 1) {K : Nat} (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    acceptProb f * (1 - ε) ≤ fourierWeightBelow f K := by
  have hmem : (∅ : Finset (Fin n)) ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < K) := by
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.card_empty, true_and]
    omega
  have hge_empty : fourierCoeff (boolToReal f) ∅ ^ 2 ≤ fourierWeightBelow f K := by
    unfold fourierWeightBelow
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
  rw [fourierCoeff_boolToReal_empty] at hge_empty
  rcases hconst with h0 | h1
  · rw [h0] at hge_empty ⊢
    linarith
  · rw [h1] at hge_empty ⊢
    linarith

/-- Explicit `PARITY_2` counterexample falsifying Revision #1's literal `Theorem 1.4` formula
`k_paper = (1/(2ε)) √(s(1-α)/α) - (1-α)/ε - ε`:
on `parityPow2Formula 1` (`n = 2`, `s = 4`, `α = 1/2`) at `ε = 1/4`,
1. the literal paper threshold evaluates to `k_paper = 7/4 > 1`;
2. the actual Fourier weight on `{|S| < 7/4}` equals `1/4 < 3/8 = α (1 - ε)`;
3. repaired `K = 3 ≥ 2` satisfies the repaired condition and achieves weight `1/2 ≥ 3/8`. -/
theorem rev1_literal_thm14_parity2_counterexample :
    let φ : DMFormula 2 := parityPow2Formula 1
    let f : (Fin 2 → Bool) → Bool := parityFn 2
    let ε : ℝ := 1 / 4
    let α : ℝ := acceptProb f
    let k_paper : ℝ :=
      (1 / (2 * ε)) * Real.sqrt ((φ.leafSize : ℝ) * (1 - α) / α) - (1 - α) / ε - ε
    φ.leafSize = 4 ∧
    (∀ x, φ.eval x = f x) ∧
    α = 1 / 2 ∧
    k_paper = 7 / 4 ∧
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) => (S.card : ℝ) < k_paper),
      fourierCoeff (boolToReal f) S ^ 2) = 1 / 4 ∧
    (1 / 4 : ℝ) < α * (1 - ε) ∧
    (φ.leafSize : ℝ) * α * (1 - α) ≤ 4 * α ^ 2 * (((3 - 1 : Nat) : ℝ) * ε + (1 - α)) ^ 2 ∧
    α * (1 - ε) ≤ fourierWeightBelow f 3 := by
  intro φ f ε α k_paper
  have hleaf : φ.leafSize = 4 := by
    simpa [φ] using leafSize_parityPow2Formula 1
  have heval : ∀ x, φ.eval x = f x := by
    intro x; simpa [φ, f] using eval_parityPow2Formula 1 x
  have hsum2 : ∀ g : (Fin 2 → Bool) → ℝ,
      (∑ x : Fin 2 → Bool, g x) =
        g (fun i => if i = 0 then false else false) +
        g (fun i => if i = 0 then false else true) +
        g (fun i => if i = 0 then true else false) +
        g (fun i => if i = 0 then true else true) := by
    intro g
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      Equiv.mk (fun x => (x 0, x 1)) (fun p i => if i = 0 then p.1 else p.2)
        (fun x => funext fun i => by fin_cases i <;> rfl)
        (fun p => by ext <;> rfl)
    rw [Fintype.sum_equiv e _ (fun p => g (fun i => if i = 0 then p.1 else p.2))
      (fun x => by
        congr 1; funext i; fin_cases i <;> rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    ring
  have hf00 : f (fun i => if i = 0 then false else false) = false := by decide
  have hf01 : f (fun i => if i = 0 then false else true) = true := by decide
  have hf10 : f (fun i => if i = 0 then true else false) = true := by decide
  have hf11 : f (fun i => if i = 0 then true else true) = false := by decide
  have hα : α = 1 / 2 := by
    dsimp only [α, acceptProb, trueSet]
    rw [Finset.card_filter, Nat.cast_sum, hsum2]
    simp only [hf00, hf01, hf10, hf11]
    norm_num
  have hk : k_paper = 7 / 4 := by
    dsimp only [k_paper, ε]
    rw [hleaf, hα]
    norm_num
    have hsqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hfilt : (Finset.univ.filter fun S : Finset (Fin 2) => (S.card : ℝ) < k_paper) =
      Finset.univ.filter fun S : Finset (Fin 2) => S.card < 2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
    constructor
    · intro h
      by_contra h2; push Not at h2
      have h2R : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      linarith
    · intro h
      have h1 : S.card ≤ 1 := by omega
      have h1R : (S.card : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
  have hsum_subsets : ∀ h : Finset (Fin 2) → ℝ,
      (∑ S : Finset (Fin 2), h S) =
        h ∅ + h {1} + h {0} + h {0, 1} := by
    intro h
    let es : Finset (Fin 2) ≃ Bool × Bool :=
      Equiv.mk (fun S => (0 ∈ S, 1 ∈ S))
        (fun p => (if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅))
        (fun S => by
          ext i; fin_cases i
          · by_cases h0 : (0 : Fin 2) ∈ S
            · simp [h0]
            · have hne : (0 : Fin 2) ≠ 1 := by decide
              by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1, hne]
          · by_cases h1 : (1 : Fin 2) ∈ S
            · simp [h1]
            · have hne : (1 : Fin 2) ≠ 0 := by decide
              by_cases h0 : (0 : Fin 2) ∈ S <;> simp [h0, h1, hne])
        (fun p => by
          rcases p with ⟨b0, b1⟩
          cases b0 <;> cases b1 <;> simp)
    rw [Fintype.sum_equiv es _
      (fun p => h ((if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅)))
      (fun S => congrArg h (es.left_inv S).symm)]
    have h01 : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by ext i; fin_cases i <;> simp
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Finset.empty_union, Finset.union_empty, h01]
    ring
  have hfc0 : fourierCoeff (boolToReal f) {0} = 0 := by
    unfold fourierCoeff boolInnerProd boolToReal
    rw [hsum2]
    simp only [hf00, hf01, hf10, hf11, chi_singleton]
    norm_num
  have hfc1 : fourierCoeff (boolToReal f) {1} = 0 := by
    unfold fourierCoeff boolInnerProd boolToReal
    rw [hsum2]
    simp only [hf00, hf01, hf10, hf11, chi_singleton]
    norm_num
  have hsum :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) => (S.card : ℝ) < k_paper),
        fourierCoeff (boolToReal f) S ^ 2) = 1 / 4 := by
    rw [hfilt, Finset.sum_filter, hsum_subsets]
    have hc0 : (∅ : Finset (Fin 2)).card < 2 := by decide
    have hc1 : ({1} : Finset (Fin 2)).card < 2 := by decide
    have hc2 : ({0} : Finset (Fin 2)).card < 2 := by decide
    have hc3 : ¬(({0, 1} : Finset (Fin 2)).card < 2) := by decide
    simp only [hc0, hc1, hc2, hc3, ↓reduceIte, fourierCoeff_boolToReal_empty, hfc0, hfc1]
    dsimp only [α] at hα
    rw [hα]
    norm_num
  have hlt : (1 / 4 : ℝ) < α * (1 - ε) := by
    rw [hα]; dsimp only [ε]; norm_num
  have hcond3 : (φ.leafSize : ℝ) * α * (1 - α) ≤
      4 * α ^ 2 * (((3 - 1 : Nat) : ℝ) * ε + (1 - α)) ^ 2 := by
    rw [hleaf, hα]; dsimp only [ε]; norm_num
  have hconc3 := thm14_fourier_concentration_repaired φ f heval (K := 3) (by decide)
    (by dsimp only [ε]; norm_num) hcond3
  exact ⟨hleaf, heval, hα, hk, hsum, hlt, hcond3, hconc3⟩

/-- Dictator (`s = 1`, `α = 1/2`, `ε = 1/4`) counterexample showing why `K ≥ 2` is necessary
for non-constant functions: `K = 1` satisfies the algebraic hypothesis `1/4 ≤ 1/4` while
`fourierWeightBelow (fun x => x 0) 1 = 1/4 < 3/8 = α (1 - ε)`. -/
theorem thm14_k_eq_one_dictator_counterexample :
    let φ : DMFormula 1 := .lit 0 true
    let f : (Fin 1 → Bool) → Bool := fun x => x 0
    let ε : ℝ := 1 / 4
    let α : ℝ := acceptProb f
    φ.leafSize = 1 ∧
    (∀ x, φ.eval x = f x) ∧
    α = 1 / 2 ∧
    (φ.leafSize : ℝ) * α * (1 - α) ≤ 4 * α ^ 2 * (((1 - 1 : Nat) : ℝ) * ε + (1 - α)) ^ 2 ∧
    fourierWeightBelow f 1 < α * (1 - ε) := by
  intro φ f ε α
  have hleaf : φ.leafSize = 1 := rfl
  have heval : ∀ x, φ.eval x = f x := fun _ => rfl
  have hsum1 : ∀ g : (Fin 1 → Bool) → ℝ,
      (∑ x : Fin 1 → Bool, g x) = g (fun _ => false) + g (fun _ => true) := by
    intro g
    let e : (Fin 1 → Bool) ≃ Bool :=
      Equiv.mk (fun x => x 0) (fun b _ => b)
        (fun x => funext fun i => by fin_cases i; rfl)
        (fun _ => rfl)
    rw [Fintype.sum_equiv e _ (fun b => g (fun _ => b))
      (fun x => by congr 1; funext i; fin_cases i; rfl)]
    rw [Fintype.sum_bool]
    ring
  have hα : α = 1 / 2 := by
    dsimp only [α, acceptProb, trueSet]
    rw [Finset.card_filter, Nat.cast_sum, hsum1]
    simp [f]
  have hcond : (φ.leafSize : ℝ) * α * (1 - α) ≤
      4 * α ^ 2 * (((1 - 1 : Nat) : ℝ) * ε + (1 - α)) ^ 2 := by
    rw [hleaf, hα]; dsimp only [ε]; norm_num
  have hsub1 : ∀ h : Finset (Fin 1) → ℝ, (∑ S : Finset (Fin 1), h S) = h ∅ + h {0} := by
    intro h
    let es : Finset (Fin 1) ≃ Bool :=
      Equiv.mk (fun S => 0 ∈ S) (fun b => if b then {0} else ∅)
        (fun S => by ext i; fin_cases i; by_cases h0 : (0 : Fin 1) ∈ S <;> simp [h0])
        (fun b => by cases b <;> simp)
    rw [Fintype.sum_equiv es _ (fun b => h (if b then {0} else ∅))
      (fun S => by
        dsimp only [es]; congr 1; ext i; fin_cases i
        by_cases h0 : (0 : Fin 1) ∈ S <;> simp [h0])]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, add_comm]
  have hw : fourierWeightBelow f 1 = 1 / 4 := by
    unfold fourierWeightBelow
    rw [Finset.sum_filter, hsub1]
    have hc0 : (∅ : Finset (Fin 1)).card < 1 := by decide
    have hc1 : ¬(({0} : Finset (Fin 1)).card < 1) := by decide
    simp only [hc0, hc1, ↓reduceIte, fourierCoeff_boolToReal_empty]
    dsimp only [α] at hα
    rw [hα]
    norm_num
  have hlt : fourierWeightBelow f 1 < α * (1 - ε) := by
    rw [hw, hα]; dsimp only [ε]; norm_num
  exact ⟨hleaf, heval, hα, hcond, hlt⟩

/-- Pure `ℚ` inequality replacing `1 - e⁻¹ > 1/2` in original report `Theorem 3.3`:
for every `k ≥ 1`, `(1 - 1 / k : ℚ) ^ k < 1 / 2`. -/
theorem one_sub_inv_pow_lt_half {k : Nat} (hk : 1 ≤ k) :
    (1 - 1 / (k : ℚ)) ^ k < 1 / 2 := by
  by_cases hk1 : k = 1
  · subst hk1; norm_num
  · have hk2 : 2 ≤ k := by omega
    have hkm1_pos : (0 : ℚ) < ((k - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
    have hbase : 1 - 1 / (k : ℚ) = ((k - 1 : Nat) : ℚ) / (k : ℚ) := by
      have hk_sub : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
      rw [hk_sub]; field_simp [ne_of_gt hk_pos]
    have hinv : (k : ℚ) / ((k - 1 : Nat) : ℚ) = 1 + 1 / ((k - 1 : Nat) : ℚ) := by
      have hk_sub : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
      have hk1_pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith [show (2 : ℚ) ≤ (k : ℚ) by exact_mod_cast hk2]
      rw [hk_sub]; field_simp [ne_of_gt hk1_pos]; ring
    have hbern : 1 + (k : ℚ) * (1 / ((k - 1 : Nat) : ℚ)) ≤
        (1 + 1 / ((k - 1 : Nat) : ℚ)) ^ k :=
      one_add_mul_le_pow (by linarith [show (0 : ℚ) ≤ 1 / ((k - 1 : Nat) : ℚ) by positivity]) k
    have hgt2 : (2 : ℚ) < 1 + (k : ℚ) * (1 / ((k - 1 : Nat) : ℚ)) := by
      have hk_sub : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
      rw [hk_sub]
      have h1 : (1 : ℚ) < (k : ℚ) / ((k : ℚ) - 1) := by
        rw [one_lt_div (by linarith)]; linarith
      linarith [show (k : ℚ) * (1 / ((k : ℚ) - 1)) = (k : ℚ) / ((k : ℚ) - 1) by ring]
    have hpow_gt2 : (2 : ℚ) < ((k : ℚ) / ((k - 1 : Nat) : ℚ)) ^ k := by
      rw [hinv]; exact lt_of_lt_of_le hgt2 hbern
    have hprod : ((k - 1 : Nat) : ℚ) / (k : ℚ) * ((k : ℚ) / ((k - 1 : Nat) : ℚ)) = 1 := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hkm1_pos]
    have hpow_prod :
        (((k - 1 : Nat) : ℚ) / (k : ℚ)) ^ k * ((k : ℚ) / ((k - 1 : Nat) : ℚ)) ^ k = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hinv_pos : 0 < ((k : ℚ) / ((k - 1 : Nat) : ℚ)) ^ k := by positivity
    rw [hbase]
    have hlt_inv : (((k - 1 : Nat) : ℚ) / (k : ℚ)) ^ k * 2 < 1 := by
      have hnn : 0 ≤ (((k - 1 : Nat) : ℚ) / (k : ℚ)) ^ k := by positivity
      nlinarith
    linarith

/-- **Original Report `Theorem 3.3` (Pure `ℚ` Noise-Stability Concentration Proof):**
Proved directly from `Corollary 1.3` (`δ = 1 - 1 / K`) and `(1 - 1 / K)^K < 1 / 2` in pure `ℚ`:
for `K ≥ 1`, `ε > 0`, and `s · α · (1 - α) ≤ (K · α · ε)²`,
`∑_{|S| < K} f̂(S)² ≥ α · (1 - ε)`. -/
theorem v0_thm33_fourier_concentration_rat {n : Nat} (φ : DMFormula n)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, φ.eval x = f x) {K : Nat} (hK : 1 ≤ K)
    {ε : ℚ} (hε : 0 < ε)
    (hcond : (φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) ≤
      ((K : ℚ) * acceptProbRat f * ε) ^ 2) :
    acceptProbRat f * (1 - ε) ≤ fourierWeightBelowRat f K := by
  let δ : ℚ := 1 - 1 / (K : ℚ)
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]
    have : 1 / (K : ℚ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK) (le_of_lt hKpos)
    linarith
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith [show (0 : ℚ) ≤ 1 / (K : ℚ) by positivity]
  have hcor := cor13_weighted_fourier_sum_ge φ f hf (δ := (δ : ℝ))
    (by exact_mod_cast hδ0) (by exact_mod_cast hδ1)
  have hcorQ :
      acceptProbRat f - ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε) ≤
        ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeffRat f S ^ 2 := by
    have hsqrt_le :
        Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
          ((K : ℚ) * acceptProbRat f * ε : ℚ) := by
      have hr : ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
          (((K : ℚ) * acceptProbRat f * ε : ℚ) : ℝ) ^ 2 := by
        have hcast :
            (((φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) : ℚ) : ℝ) ≤
              ((((K : ℚ) * acceptProbRat f * ε) ^ 2 : ℚ) : ℝ) := by
          exact_mod_cast hcond
        simpa [acceptProbRat_cast] using hcast
      have hnn : 0 ≤ (((K : ℚ) * acceptProbRat f * ε : ℚ) : ℝ) := by
        have : 0 ≤ acceptProbRat f := by
          unfold acceptProbRat; positivity
        exact_mod_cast (show 0 ≤ (K : ℚ) * acceptProbRat f * ε by positivity)
      exact (Real.sqrt_le_iff).mpr ⟨hnn, hr⟩
    have h1δ_nn : 0 ≤ (1 - (δ : ℝ)) / 2 := by
      have : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
      linarith
    have hreal :
        (acceptProbRat f : ℝ) - ((1 - (δ : ℝ)) / 2) * (((K : ℚ) * acceptProbRat f * ε : ℚ) : ℝ) ≤
          ∑ S : Finset (Fin n), (δ : ℝ) ^ S.card * (fourierCoeffRat f S : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le h1δ_nn
      have hcor' : (acceptProbRat f : ℝ) -
          ((1 - (δ : ℝ)) / 2) * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
          ∑ S : Finset (Fin n), (δ : ℝ) ^ S.card * (fourierCoeffRat f S : ℝ) ^ 2 := by
        simpa [acceptProbRat_cast, fourierCoeffRat_cast] using hcor
      linarith
    have hcast2 :
        ((acceptProbRat f - ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε) : ℚ) : ℝ) ≤
          ((∑ S : Finset (Fin n), δ ^ S.card * fourierCoeffRat f S ^ 2 : ℚ) : ℝ) := by
      push_cast at hreal ⊢
      exact hreal
    exact_mod_cast hcast2
  -- Split the weighted sum into `< K` and `≥ K`
  let light : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card < K
  let heavy : Finset (Finset (Fin n)) := Finset.univ.filter fun S => K ≤ S.card
  have hdisj : Disjoint light heavy := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have huniv : light ∪ heavy = Finset.univ := by
    ext S; simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge S.card K
  have hlight_ub :
      (∑ S ∈ light, δ ^ S.card * fourierCoeffRat f S ^ 2) ≤ fourierWeightBelowRat f K := by
    unfold fourierWeightBelowRat
    refine Finset.sum_le_sum fun S _ => ?_
    have hpow1 : δ ^ S.card ≤ 1 := pow_le_one₀ hδ0 hδ1
    exact mul_le_of_le_one_left (sq_nonneg _) hpow1
  have hheavy_ub :
      (∑ S ∈ heavy, δ ^ S.card * fourierCoeffRat f S ^ 2) ≤
      δ ^ K * (acceptProbRat f - fourierWeightBelowRat f K) := by
    have hparseval : (∑ S ∈ light, fourierCoeffRat f S ^ 2) +
        (∑ S ∈ heavy, fourierCoeffRat f S ^ 2) = acceptProbRat f := by
      rw [← Finset.sum_union hdisj, huniv, parseval_boolToReal_rat]
    have hsub : acceptProbRat f - fourierWeightBelowRat f K =
        ∑ S ∈ heavy, fourierCoeffRat f S ^ 2 := by
      dsimp only [fourierWeightBelowRat]; linarith [hparseval]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : K ≤ S.card := (Finset.mem_filter.mp hS).2
    have hpow : δ ^ S.card ≤ δ ^ K := pow_le_pow_of_le_one hδ0 hδ1 hcard
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hsum_split :
      (∑ S : Finset (Fin n), δ ^ S.card * fourierCoeffRat f S ^ 2) =
      (∑ S ∈ light, δ ^ S.card * fourierCoeffRat f S ^ 2) +
      (∑ S ∈ heavy, δ ^ S.card * fourierCoeffRat f S ^ 2) := by
    rw [← Finset.sum_union hdisj, huniv]
  have hcomb :
      acceptProbRat f - ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε) ≤
        fourierWeightBelowRat f K + δ ^ K * (acceptProbRat f - fourierWeightBelowRat f K) := by
    linarith [hcorQ, hsum_split, hlight_ub, hheavy_ub]
  have h1mδK_pos : 0 < 1 - δ ^ K := by
    have hlt := one_sub_inv_pow_lt_half hK
    dsimp only [δ]; linarith
  have hfactor :
      (1 - δ ^ K) * acceptProbRat f - ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε) ≤
      (1 - δ ^ K) * fourierWeightBelowRat f K := by
    linarith [hcomb]
  have h1δ_eq : (1 - δ) / 2 * (K : ℚ) = 1 / 2 := by
    dsimp only [δ]; field_simp [ne_of_gt hKpos]; ring
  have hrate : 1 / 2 < 1 - δ ^ K := by
    have hlt := one_sub_inv_pow_lt_half hK
    dsimp only [δ]; linarith
  have hα_nn : 0 ≤ acceptProbRat f := by
    unfold acceptProbRat; positivity
  have hge_rhs :
      (1 - δ ^ K) * (acceptProbRat f * (1 - ε)) ≤
      (1 - δ ^ K) * acceptProbRat f - ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε) := by
    have hcoeff : ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε) =
        (1 / 2) * (acceptProbRat f * ε) := by
      calc ((1 - δ) / 2) * ((K : ℚ) * acceptProbRat f * ε)
          = ((1 - δ) / 2 * (K : ℚ)) * (acceptProbRat f * ε) := by ring
        _ = (1 / 2) * (acceptProbRat f * ε) := by rw [h1δ_eq]
    rw [hcoeff]
    have hε_nn : 0 ≤ acceptProbRat f * ε := mul_nonneg hα_nn (le_of_lt hε)
    nlinarith [hrate]
  exact le_of_mul_le_mul_left (le_trans hge_rhs hfactor) h1mδK_pos

/-- Multilinear Walsh-basis truncation polynomial `p(x) = ∑_{|S| < K} f̂(S) ∏_{i ∈ S} (1 - 2 X_i)`
over `MvPolynomial (Fin n) ℝ`. -/
noncomputable def walshPoly {n : Nat} (f : (Fin n → Bool) → ℝ) (K : Nat) :
    MvPolynomial (Fin n) ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < K),
    MvPolynomial.C (fourierCoeff f S) * ∏ i ∈ S, (1 - 2 * MvPolynomial.X i)

/-- Every `walshPoly f K` (`K ≥ 1`) has total degree strictly less than `K`. -/
theorem walshPoly_totalDegree_lt {n : Nat} (f : (Fin n → Bool) → ℝ) {K : Nat} (hK : 1 ≤ K) :
    (walshPoly f K).totalDegree < K := by
  unfold walshPoly
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_lt_iff (by omega : 0 < K)]
  intro S hS
  have hSK : S.card < K := (Finset.mem_filter.mp hS).2
  have hdegC : (MvPolynomial.C (fourierCoeff f S) : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hdegP : (∏ i ∈ S, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ S.card := by
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    trans (∑ _i ∈ S, 1)
    · refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
      rw [MvPolynomial.totalDegree_one]
      have h2X : (2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h2 : ((2 : MvPolynomial (Fin n) ℝ)).totalDegree = 0 := by
          rw [show (2 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (2 : ℝ) by simp only [map_ofNat],
            MvPolynomial.totalDegree_C]
        rw [h2, MvPolynomial.totalDegree_X]
      omega
    · simp
  have hdegM := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (fourierCoeff f S))
    (∏ i ∈ S, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
  omega

/-- Evaluating `walshPoly f K` on `{0, 1}` Boolean points reproduces `∑_{|S| < K} f̂(S) χ_S(x)`. -/
theorem walshPoly_eval {n : Nat} (f : (Fin n → Bool) → ℝ) (K : Nat) (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) (walshPoly f K) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < K),
        fourierCoeff f S * chi S x := by
  unfold walshPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  unfold chi
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_ofNat, MvPolynomial.eval_X]
  cases x i <;> norm_num

/-- **Original Report `Corollary 8.1` (`L₂`-Approximation by Degree-`< K` Polynomial):**
For every `φ : DMFormula n` computing `f`, `K ≥ 2`, and `ε > 0` satisfying the repaired
`Theorem 1.4` hypothesis, `p := walshPoly (boolToReal f) K` has total degree `< K` and satisfies
`‖f - p‖₂² ≤ ε · α(f)`. -/
theorem cor81_l2_approx_poly {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) {K : Nat} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hcond : (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) ≤
      4 * acceptProb f ^ 2 * (((K - 1 : Nat) : ℝ) * ε + (1 - acceptProb f)) ^ 2) :
    let p : MvPolynomial (Fin n) ℝ := walshPoly (boolToReal f) K
    let evalP : (Fin n → Bool) → ℝ := fun x =>
      MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) p
    p.totalDegree < K ∧
    boolInnerProd (fun x => boolToReal f x - evalP x) (fun x => boolToReal f x - evalP x) ≤
      ε * acceptProb f := by
  intro p evalP
  refine ⟨walshPoly_totalDegree_lt (boolToReal f) (by omega), ?_⟩
  let light : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card < K
  let heavy : Finset (Finset (Fin n)) := Finset.univ.filter fun S => K ≤ S.card
  have hdisj : Disjoint light heavy := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have huniv : light ∪ heavy = Finset.univ := by
    ext S; simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge S.card K
  have hdiff : ∀ x : Fin n → Bool,
      boolToReal f x - evalP x =
      ∑ S ∈ heavy, fourierCoeff (boolToReal f) S * chi S x := by
    intro x
    have hev : evalP x = ∑ S ∈ light, fourierCoeff (boolToReal f) S * chi S x :=
      walshPoly_eval (boolToReal f) K x
    have hexp := fourier_expansion (boolToReal f) x
    rw [← huniv, Finset.sum_union hdisj] at hexp
    linarith
  have hdiff_coeff : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => boolToReal f x - evalP x) S =
      if S ∈ heavy then fourierCoeff (boolToReal f) S else 0 := by
    intro S
    have hfun : (fun x => boolToReal f x - evalP x) =
        fun x => ∑ T ∈ heavy, fourierCoeff (boolToReal f) T * chi T x := funext hdiff
    conv_lhs => rw [fourierCoeff, hfun, boolInnerProd]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ T : Finset (Fin n),
        (∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (fourierCoeff (boolToReal f) T * chi T x * chi S x)) =
        if T = S then fourierCoeff (boolToReal f) T else 0 := by
      intro T
      have hl :
          (∑ x : Fin n → Bool,
            ((2 : ℝ) ^ n)⁻¹ * (fourierCoeff (boolToReal f) T * chi T x * chi S x)) =
          fourierCoeff (boolToReal f) T * boolInnerProd (chi T) (chi S) := by
        unfold boolInnerProd
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hl, chi_orthogonality]
      by_cases hTS : T = S <;> simp only [hTS, ↓reduceIte, mul_one, mul_zero]
    simp_rw [hterm]
    by_cases hS : S ∈ heavy
    · simp only [hS, ↓reduceIte]
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne; simp [hne]
      · intro hnot; exact absurd hS hnot
    · simp only [hS, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro T hT
      have hne : T ≠ S := fun h => hS (h ▸ hT)
      simp [hne]
  rw [parseval]
  simp_rw [hdiff_coeff]
  have hsum_heavy :
      (∑ S : Finset (Fin n), (if S ∈ heavy then fourierCoeff (boolToReal f) S else 0) ^ 2) =
      ∑ S ∈ heavy, fourierCoeff (boolToReal f) S ^ 2 := by
    trans (∑ S : Finset (Fin n), if S ∈ heavy then fourierCoeff (boolToReal f) S ^ 2 else 0)
    · refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    · rw [← Finset.sum_filter]; congr 1; ext S; simp
  rw [hsum_heavy]
  have hparseval : (∑ S ∈ light, fourierCoeff (boolToReal f) S ^ 2) +
      (∑ S ∈ heavy, fourierCoeff (boolToReal f) S ^ 2) = acceptProb f := by
    rw [← Finset.sum_union hdisj, huniv, parseval_boolToReal]
  have hconc := thm14_fourier_concentration_repaired φ f hf hK hε hcond
  change acceptProb f * (1 - ε) ≤ ∑ S ∈ light, fourierCoeff (boolToReal f) S ^ 2 at hconc
  linarith [hparseval, hconc]

end ConcentrationAndSensitivity

end PNP.DeMorganNoiseStabilityFourierTheorem
