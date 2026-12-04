/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GKKRWHypercontractivityKKLCore

/-!
# Bounded-Function Fourier Analysis, Hypercontractivity, & Conditional-Expectation Juntas

This module establishes the discrete Fourier-analytic foundation for the bounded-function
Fourier-tail theorem of Dinur, Friedgut, Kindler, and O'Donnell, *On the Fourier tails of bounded
functions over the discrete cube*, Israel J. Math. 160(1):389–412 (2007),
`doi:10.1007/s11856-007-0068-9`.

## Contents

1. **Expectation, probability, `L²` geometry, and variance on `{±1}^n`:**
   Uniform expectation `unifExpect`, event probability `prob`, squared `L²` norm `l2NormSq`,
   squared `L²` distance `l2DistSq`, variance `variance`, Cauchy–Schwarz (`unifExpect_mul_sq_le`),
   Markov's inequality (`markov_nonneg`), and Paley–Zygmund (`paley_zygmund_half`).
2. **Walsh–Fourier expansion, Parseval, Plancherel, and degree truncation:**
   Reuses the multiplicative characters `chi s x = ∏ i, sgn (s i && x i)` and Hamming weight `wt s`
   from `PNP.GKKRWHypercontractivityKKLCore`. Defines `fourierHat`, `HasDegreeLe`, `lowDeg`, and
   the degree-`> k` Fourier tail `fourierTail k f = W^{>k}[f] = ∑_{|s| > k} f̂(s)²`, proving exact
   Fourier inversion (`fourier_inversion`), Plancherel (`plancherel_expect`), Parseval (`parseval`),
   and `l2DistSq f (lowDeg k f) = fourierTail k f`.
3. **Coordinate derivatives, influences, and the truncated influence budget:**
   Defines `coordDeriv i f`, `coordInf i f = ‖D_i f‖₂²`, and `totalInf f = ∑_i Inf_i(f)`, proving
   `coordInf_eq_sum_fourierHat_sq`, `totalInf_eq_sum_wt`, and the degree-`k` budget
   `totalInf f ≤ k * variance f` (`totalInf_le_deg_mul_variance`).
4. **Hypercontractivity, anti-concentration, and excess-from-boundedness:**
   Derives the `(2 → 2m)` and `(2 → 4)` degree-`≤ k` hypercontractive bounds
   (`hypercontractive_degree_le_even`, `hypercontractive_two_to_four`) from Bonami–Beckner
   (`PNP.GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner`), proves positive/negative
   tail anti-concentration for mean-zero degree-`≤ k` polynomials
   (`pos_prob_lower_of_mean_zero_deg_le`, `neg_prob_lower_of_mean_zero_deg_le`), and establishes the
   bounded-function excess inequality `𝔼[(|f^{≤k}| - 1)_+²] ≤ W^{>k}[f]`
   (`expect_excessSq_lowDeg_le_fourierTail`) alongside the large-`L²` excess lower bound.
5. **Conditional-expectation juntas:**
   Defines `IsJunta J g` and `condExpect J f`, proving Fourier support characterization,
   boundedness preservation (`|condExpect J f| ≤ 1`), Pythagorean optimality
   (`l2DistSq_junta_pythagoras`, `condExpect_best_junta`), and tail monotonicity
   (`fourierTail_condExpect_le`).
-/

set_option autoImplicit false

namespace PNP.DFKO07BoundedFourierTailCore

open Finset
open PNP.GKKRWHypercontractivityKKLCore

/-! ## Section 1: Uniform expectation, probability, `L²` norm, and variance -/

/-- The uniform expectation `𝔼_{x ∈ {0,1}^n}[f(x)] = 2^{-n} ∑_x f(x)` on the Boolean cube. -/
noncomputable def unifExpect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n

/-- The uniform probability `Pr_{x ∈ {0,1}^n}[P(x)]` of a predicate on the cube. -/
noncomputable def prob {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ :=
  letI : DecidablePred P := Classical.decPred P
  unifExpect (fun x => if P x then (1 : ℝ) else 0)

/-- The squared `L²` norm `‖f‖₂² = 𝔼[f²]` on the Boolean cube. -/
noncomputable def l2NormSq {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  unifExpect (fun x => f x ^ 2)

/-- The squared `L²` distance `‖f - g‖₂² = 𝔼[(f - g)²]` on the Boolean cube. -/
noncomputable def l2DistSq {n : ℕ} (f g : (Fin n → Bool) → ℝ) : ℝ :=
  l2NormSq (fun x => f x - g x)

/-- The variance `Var(f) = 𝔼[(f - 𝔼[f])²]` of a real-valued function on the Boolean cube. -/
noncomputable def variance {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  l2NormSq (fun x => f x - unifExpect f)

/-- The denominator `2^n` is strictly positive. -/
theorem two_pow_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity

/-- The cardinality of `Fin n → Bool` as a real number is `2^n`. -/
theorem card_cube_real (n : ℕ) : ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
  simp

/-- Uniform expectation of a constant equals that constant. -/
theorem unifExpect_const {n : ℕ} (c : ℝ) : unifExpect (n := n) (fun _ => c) = c := by
  unfold unifExpect
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube_real]
  have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  field_simp

/-- Uniform expectation is additive. -/
theorem unifExpect_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    unifExpect (fun x => f x + g x) = unifExpect f + unifExpect g := by
  unfold unifExpect
  rw [Finset.sum_add_distrib, add_div]

/-- Uniform expectation preserves subtraction. -/
theorem unifExpect_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    unifExpect (fun x => f x - g x) = unifExpect f - unifExpect g := by
  unfold unifExpect
  rw [Finset.sum_sub_distrib, sub_div]

/-- Uniform expectation commutes with negation. -/
theorem unifExpect_neg {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    unifExpect (fun x => -f x) = -unifExpect f := by
  unfold unifExpect
  rw [Finset.sum_neg_distrib, neg_div]

/-- Uniform expectation pulls out scalar factors. -/
theorem unifExpect_mul_const {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    unifExpect (fun x => c * f x) = c * unifExpect f := by
  unfold unifExpect
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Uniform expectation commutes with finite sums. -/
theorem unifExpect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ) :
    unifExpect (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, unifExpect (F i) := by
  unfold unifExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Uniform expectation of a nonnegative function is nonnegative. -/
theorem unifExpect_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ unifExpect f := by
  unfold unifExpect
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (le_of_lt (two_pow_pos n))

/-- Uniform expectation is monotone. -/
theorem unifExpect_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    unifExpect f ≤ unifExpect g := by
  unfold unifExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (le_of_lt (two_pow_pos n))

/-- Triangle inequality for uniform expectation: `|𝔼[f]| ≤ 𝔼[|f|]`. -/
theorem abs_unifExpect_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    |unifExpect f| ≤ unifExpect (fun x => |f x|) := by
  unfold unifExpect
  rw [abs_div, abs_of_pos (two_pow_pos n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt (two_pow_pos n))

/-- Pointwise upper bound implies expectation upper bound. -/
theorem unifExpect_le_const {n : ℕ} {f : (Fin n → Bool) → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    unifExpect f ≤ c := by
  calc unifExpect f ≤ unifExpect (fun _ => c) := unifExpect_mono h
    _ = c := unifExpect_const c

/-- Uniform expectation is invariant under any bijection on the Boolean cube. -/
theorem unifExpect_comp_equiv {n : ℕ} (e : (Fin n → Bool) ≃ (Fin n → Bool))
    (f : (Fin n → Bool) → ℝ) :
    unifExpect (fun x => f (e x)) = unifExpect f := by
  unfold unifExpect
  rw [Equiv.sum_comp e f]

/-- Cauchy–Schwarz inequality for uniform expectation: `𝔼[f g]² ≤ 𝔼[f²] 𝔼[g²]`. -/
theorem unifExpect_mul_sq_le {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    (unifExpect (fun x => f x * g x)) ^ 2 ≤
      unifExpect (fun x => f x ^ 2) * unifExpect (fun x => g x ^ 2) := by
  unfold unifExpect
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (by positivity)

/-- Jensen's inequality for squares: `𝔼[f]² ≤ 𝔼[f²]`. -/
theorem sq_unifExpect_le_unifExpect_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (unifExpect f) ^ 2 ≤ unifExpect (fun x => f x ^ 2) := by
  have h := unifExpect_mul_sq_le f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, unifExpect_const] at h
  exact h

/-- Event probability equals filtered cardinality divided by `2^n`. -/
theorem prob_eq_card_div {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  unfold prob unifExpect
  have h : (fun x : Fin n → Bool =>
      @ite ℝ (P x) (Classical.decPred P x) 1 0) = fun x => if P x then (1 : ℝ) else 0 := by
    funext x
    by_cases hx : P x <;> simp [hx]
  rw [h]
  simp [Finset.sum_boole]

/-- Event probability is nonnegative. -/
theorem prob_nonneg {n : ℕ} (P : (Fin n → Bool) → Prop) : 0 ≤ prob P :=
  unifExpect_nonneg (fun _ => by split_ifs <;> norm_num)

/-- Event probability is at most `1`. -/
theorem prob_le_one {n : ℕ} (P : (Fin n → Bool) → Prop) : prob P ≤ 1 :=
  unifExpect_le_const (fun _ => by split_ifs <;> norm_num)

/-- Event probability is monotone under implication. -/
theorem prob_mono {n : ℕ} {P Q : (Fin n → Bool) → Prop}
    (h : ∀ x, P x → Q x) : prob P ≤ prob Q :=
  unifExpect_mono (fun x => by
    by_cases hp : P x
    · simp [hp, h x hp]
    · by_cases hq : Q x <;> simp [hp, hq])

/-- Finite union bound for two events. -/
theorem prob_or_le {n : ℕ} (P Q : (Fin n → Bool) → Prop) :
    prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  unfold prob
  rw [← unifExpect_add]
  refine unifExpect_mono (fun x => ?_)
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

/-- Complement rule: `Pr[P] + Pr[¬ P] = 1`. -/
theorem prob_add_prob_not {n : ℕ} (P : (Fin n → Bool) → Prop) :
    prob P + prob (fun x => ¬ P x) = 1 := by
  unfold prob
  rw [← unifExpect_add]
  have h : (fun x => (@ite ℝ (P x) (Classical.decPred P x) 1 0) +
      (@ite ℝ (¬ P x) (Classical.decPred (fun x => ¬ P x) x) 1 0)) =
      fun _ => (1 : ℝ) := by
    funext x
    by_cases hp : P x <;> simp [hp]
  rw [h, unifExpect_const]

/-- Intersection lower bound: `Pr[P] - Pr[¬ Q] ≤ Pr[P ∧ Q]`. -/
theorem prob_and_ge {n : ℕ} (P Q : (Fin n → Bool) → Prop) :
    prob P - prob (fun x => ¬ Q x) ≤ prob (fun x => P x ∧ Q x) := by
  have h : prob P ≤ prob (fun x => P x ∧ Q x) + prob (fun x => ¬ Q x) := by
    calc prob P ≤ prob (fun x => (P x ∧ Q x) ∨ ¬ Q x) :=
          prob_mono (fun x hp => by by_cases hq : Q x; exact Or.inl ⟨hp, hq⟩; exact Or.inr hq)
      _ ≤ prob (fun x => P x ∧ Q x) + prob (fun x => ¬ Q x) := prob_or_le _ _
  linarith

/-- Probability is invariant under any bijection on the cube. -/
theorem prob_comp_equiv {n : ℕ} (e : (Fin n → Bool) ≃ (Fin n → Bool))
    (P : (Fin n → Bool) → Prop) :
    prob (fun x => P (e x)) = prob P := by
  unfold prob
  have h : (fun x => @ite ℝ (P (e x)) (Classical.decPred (fun x => P (e x)) x) 1 0) =
      fun x => @ite ℝ (P (e x)) (Classical.decPred P (e x)) 1 0 := by
    funext x
    by_cases hx : P (e x) <;> simp [hx]
  rw [h]
  exact unifExpect_comp_equiv e (fun x => @ite ℝ (P x) (Classical.decPred P x) 1 0)

/-- Squared `L²` norm is nonnegative. -/
theorem l2NormSq_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ l2NormSq f :=
  unifExpect_nonneg (fun _ => sq_nonneg _)

/-- Boundedness `|f| ≤ 1` implies `‖f‖₂² ≤ 1`. -/
theorem l2NormSq_le_one_of_abs_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : l2NormSq f ≤ 1 := by
  refine unifExpect_le_const (fun x => ?_)
  have hx := hf x
  have hsq : |f x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  simpa [sq_abs] using hsq

/-- Scaling law for `l2NormSq`. -/
theorem l2NormSq_mul_const {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    l2NormSq (fun x => c * f x) = c ^ 2 * l2NormSq f := by
  unfold l2NormSq
  simp_rw [mul_pow]
  exact unifExpect_mul_const (c ^ 2) (fun x => f x ^ 2)

/-- Squared `L²` distance is nonnegative. -/
theorem l2DistSq_nonneg {n : ℕ} (f g : (Fin n → Bool) → ℝ) : 0 ≤ l2DistSq f g :=
  l2NormSq_nonneg _

/-- Squared `L²` distance is symmetric. -/
theorem l2DistSq_symm {n : ℕ} (f g : (Fin n → Bool) → ℝ) : l2DistSq f g = l2DistSq g f := by
  unfold l2DistSq l2NormSq
  congr 1
  funext x
  ring

/-- Squared `L²` distance vanishes iff the functions are equal everywhere. -/
theorem l2DistSq_eq_zero_iff {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    l2DistSq f g = 0 ↔ f = g := by
  constructor
  · intro h
    unfold l2DistSq l2NormSq unifExpect at h
    have hsum : ∑ x : Fin n → Bool, (f x - g x) ^ 2 = 0 := by
      have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
      exact (div_eq_zero_iff.mp h).resolve_right hpos
    funext x
    have hx := Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f y - g y)) |>.mp hsum
      x (Finset.mem_univ x)
    linarith [sq_eq_zero_iff.mp hx]
  · rintro rfl
    unfold l2DistSq l2NormSq unifExpect
    simp

/-- Variance is nonnegative. -/
theorem variance_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ variance f :=
  l2NormSq_nonneg _

/-- Standard variance identity: `Var(f) = 𝔼[f²] - (𝔼[f])²`. -/
theorem variance_eq_l2NormSq_sub_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f = l2NormSq f - (unifExpect f) ^ 2 := by
  unfold variance l2NormSq
  have hexp : (fun x => (f x - unifExpect f) ^ 2) =
      fun x => f x ^ 2 - (2 * unifExpect f) * f x + (unifExpect f) ^ 2 := by
    funext x
    ring
  rw [hexp, unifExpect_add, unifExpect_sub, unifExpect_mul_const, unifExpect_const]
  ring

/-- Variance is bounded above by the squared `L²` norm. -/
theorem variance_le_l2NormSq {n : ℕ} (f : (Fin n → Bool) → ℝ) : variance f ≤ l2NormSq f := by
  rw [variance_eq_l2NormSq_sub_sq]
  linarith [sq_nonneg (unifExpect f)]

/-- Variance is invariant under additive constants. -/
theorem variance_add_const {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    variance (fun x => f x + c) = variance f := by
  unfold variance
  rw [unifExpect_add, unifExpect_const]
  congr 1
  funext x
  ring

/-- Variance scales quadratically under scalar multiplication. -/
theorem variance_mul_const {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    variance (fun x => c * f x) = c ^ 2 * variance f := by
  rw [variance_eq_l2NormSq_sub_sq, l2NormSq_mul_const, unifExpect_mul_const,
    variance_eq_l2NormSq_sub_sq]
  ring

/-- For a mean-zero function, variance equals squared `L²` norm. -/
theorem variance_eq_l2NormSq_of_mean_zero {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : unifExpect f = 0) : variance f = l2NormSq f := by
  rw [variance_eq_l2NormSq_sub_sq, hf]
  ring

/-- Markov's inequality on the Boolean cube for nonnegative functions. -/
theorem markov_nonneg {n : ℕ} {Z : (Fin n → Bool) → ℝ} (hZ : ∀ x, 0 ≤ Z x)
    {t : ℝ} (ht : 0 < t) :
    prob (fun x => t ≤ Z x) ≤ unifExpect Z / t := by
  have h1 : t * prob (fun x => t ≤ Z x) ≤ unifExpect Z := by
    unfold prob
    rw [← unifExpect_mul_const]
    refine unifExpect_mono (fun x => ?_)
    by_cases hx : t ≤ Z x
    · simp [hx]
    · simp [hx, hZ x]
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- Paley–Zygmund inequality at half the mean:
`Pr[Z ≥ 𝔼[Z] / 2] ≥ (𝔼[Z])² / (4 𝔼[Z²])` for any `Z` with `𝔼[Z] > 0`. -/
theorem paley_zygmund_half {n : ℕ} {Z : (Fin n → Bool) → ℝ}
    (hpos : 0 < unifExpect Z) :
    (unifExpect Z) ^ 2 / (4 * unifExpect (fun x => Z x ^ 2)) ≤
      prob (fun x => unifExpect Z / 2 ≤ Z x) := by
  set E := unifExpect Z with hE
  set I : (Fin n → Bool) → ℝ := fun x => if E / 2 ≤ Z x then (1 : ℝ) else 0
  have hsplit : ∀ x, Z x ≤ Z x * I x + E / 2 := by
    intro x
    simp only [I]
    by_cases hx : E / 2 ≤ Z x
    · simp only [hx, ↓reduceIte, mul_one]
      linarith
    · simp only [hx, ↓reduceIte, mul_zero, zero_add]
      linarith
  have hmid : E / 2 ≤ unifExpect (fun x => Z x * I x) := by
    have hle : E ≤ unifExpect (fun x => Z x * I x) + E / 2 := by
      calc E = unifExpect Z := rfl
        _ ≤ unifExpect (fun x => Z x * I x + E / 2) := unifExpect_mono hsplit
        _ = unifExpect (fun x => Z x * I x) + E / 2 := by
            rw [unifExpect_add, unifExpect_const]
    linarith
  have hcs := unifExpect_mul_sq_le Z I
  have hIsq : unifExpect (fun x => I x ^ 2) = prob (fun x => E / 2 ≤ Z x) := by
    unfold prob
    congr 1
    funext x
    simp only [I]
    split_ifs <;> norm_num
  rw [hIsq] at hcs
  have hZsq_pos : 0 < unifExpect (fun x => Z x ^ 2) := by
    have hsq := sq_unifExpect_le_unifExpect_sq Z
    nlinarith
  have hsq : (E / 2) ^ 2 ≤ unifExpect (fun x => Z x ^ 2) * prob (fun x => E / 2 ≤ Z x) :=
    (pow_le_pow_left₀ (by positivity) hmid 2).trans hcs
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Section 2: Fourier transform, inversion, Plancherel, and Parseval -/

/-- The Walsh–Fourier coefficient `f̂(s) = 𝔼_x[f(x) χ_s(x)]`. -/
noncomputable def fourierHat {n : ℕ} (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool) : ℝ :=
  unifExpect (fun x => f x * chi s x)

/-- The Hamming weight of `s` vanishes iff `s` is the all-`false` vector. -/
theorem wt_eq_zero_iff {n : ℕ} (s : Fin n → Bool) : wt s = 0 ↔ s = (fun _ => false) := by
  unfold wt
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    cases hsi : s i
    · rfl
    · simp [hsi] at hi
  · rintro rfl i _
    simp

/-- Positive Hamming weight is equivalent to being nonzero. -/
theorem zero_lt_wt_iff {n : ℕ} (s : Fin n → Bool) : 0 < wt s ↔ s ≠ (fun _ => false) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wt_eq_zero_iff]

/-- The empty-set Fourier coefficient equals the uniform expectation. -/
theorem fourierHat_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierHat f (fun _ => false) = unifExpect f := by
  unfold fourierHat
  simp_rw [chi_zero_left, mul_one]

/-- Fourier coefficients are additive in the function. -/
theorem fourierHat_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    fourierHat (fun x => f x + g x) s = fourierHat f s + fourierHat g s := by
  unfold fourierHat
  simp_rw [add_mul]
  exact unifExpect_add _ _

/-- Fourier coefficients preserve subtraction. -/
theorem fourierHat_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    fourierHat (fun x => f x - g x) s = fourierHat f s - fourierHat g s := by
  unfold fourierHat
  simp_rw [sub_mul]
  exact unifExpect_sub _ _

/-- Fourier coefficients are linear under scalar multiplication. -/
theorem fourierHat_mul_const {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    fourierHat (fun x => c * f x) s = c * fourierHat f s := by
  unfold fourierHat
  simp_rw [mul_assoc]
  exact unifExpect_mul_const c _

/-- Normalized character orthogonality: `𝔼_x[χ_s(x) χ_t(x)] = [s = t]`. -/
theorem unifExpect_chi_mul {n : ℕ} (s t : Fin n → Bool) :
    unifExpect (fun x => chi s x * chi t x) = if s = t then 1 else 0 := by
  unfold unifExpect
  rw [chi_orthogonal]
  simp only [Fintype.card_fin]
  split_ifs
  · exact div_self (ne_of_gt (two_pow_pos n))
  · exact zero_div _

/-- Fourier coefficient of a Walsh character is the Kronecker delta. -/
theorem fourierHat_chi {n : ℕ} (t s : Fin n → Bool) :
    fourierHat (chi t) s = if t = s then 1 else 0 := by
  unfold fourierHat
  exact unifExpect_chi_mul t s

/-- Fourier coefficient of a constant function vanishes on all nonzero characters. -/
theorem fourierHat_const {n : ℕ} (c : ℝ) (s : Fin n → Bool) :
    fourierHat (fun _ => c) s = if s = (fun _ => false) then c else 0 := by
  have h : (fun x : Fin n → Bool => c) = fun x => c * chi (fun _ => false) x := by
    funext x
    rw [chi_zero_left, mul_one]
  rw [h, fourierHat_mul_const, fourierHat_chi]
  by_cases hs : s = (fun _ => false)
  · simp [hs]
  · have hs' : (fun _ : Fin n => false) ≠ s := Ne.symm hs
    simp [hs, hs']

/-- Fourier coefficients of any linear combination of Walsh characters recover the coefficients. -/
theorem fourierHat_sum_chi {n : ℕ} (c : (Fin n → Bool) → ℝ) (t : Fin n → Bool) :
    fourierHat (fun x => ∑ s, c s * chi s x) t = c t := by
  unfold fourierHat
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [unifExpect_sum]
  have hterm : ∀ s : Fin n → Bool,
      unifExpect (fun x => c s * (chi s x * chi t x)) = if s = t then c s else 0 := by
    intro s
    rw [unifExpect_mul_const, unifExpect_chi_mul]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- **Fourier inversion** on `{0,1}^n`: `f(x) = ∑_s f̂(s) χ_s(x)`. -/
theorem fourier_inversion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ s, fourierHat f s * chi s x := by
  unfold fourierHat unifExpect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      ∑ s : Fin n → Bool, f y * chi s y * chi s x =
        if y = x then f y * (2 : ℝ) ^ n else 0 := by
    intro y
    have hrew : ∀ s : Fin n → Bool, f y * chi s y * chi s x = f y * (chi y s * chi x s) := by
      intro s
      rw [chi_symm s y, chi_symm s x, mul_assoc]
    simp_rw [hrew, ← Finset.mul_sum, chi_orthogonal]
    simp only [Fintype.card_fin]
    split_ifs <;> ring
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  field_simp

/-- Two functions on `{0,1}^n` are equal iff all their Fourier coefficients agree. -/
theorem fourierHat_eq_iff {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    (∀ s, fourierHat f s = fourierHat g s) ↔ f = g := by
  constructor
  · intro h
    funext x
    rw [fourier_inversion f x, fourier_inversion g x]
    exact Finset.sum_congr rfl (fun s _ => by rw [h s])
  · rintro rfl _
    rfl

/-- **Plancherel's identity** for uniform expectation: `𝔼[f g] = ∑_s f̂(s) ĝ(s)`. -/
theorem plancherel_expect {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    unifExpect (fun x => f x * g x) = ∑ s, fourierHat f s * fourierHat g s := by
  have h : (fun x => f x * g x) = fun x => ∑ s, (fourierHat f s * (g x * chi s x)) := by
    funext x
    conv_lhs => rw [fourier_inversion f x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [h, unifExpect_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [unifExpect_mul_const]
  rfl

/-- **Parseval's identity**: `‖f‖₂² = ∑_s f̂(s)²`. -/
theorem parseval {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    l2NormSq f = ∑ s, fourierHat f s ^ 2 := by
  unfold l2NormSq
  simp_rw [sq]
  exact plancherel_expect f f

/-- Squared `L²` distance in Fourier coordinates: `‖f - g‖₂² = ∑_s (f̂(s) - ĝ(s))²`. -/
theorem l2DistSq_eq_sum_fourierHat_sub_sq {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    l2DistSq f g = ∑ s, (fourierHat f s - fourierHat g s) ^ 2 := by
  unfold l2DistSq
  rw [parseval]
  exact Finset.sum_congr rfl (fun s _ => by rw [fourierHat_sub])

/-- Variance in Fourier coordinates: `Var(f) = ∑_{|s| > 0} f̂(s)²`. -/
theorem variance_eq_sum_pos_wt {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f = ∑ s, if 0 < wt s then fourierHat f s ^ 2 else 0 := by
  rw [variance_eq_l2NormSq_sub_sq, parseval, ← fourierHat_zero]
  have hsplit : ∑ s : Fin n → Bool, fourierHat f s ^ 2 =
      fourierHat f (fun _ => false) ^ 2 +
        ∑ s : Fin n → Bool, if 0 < wt s then fourierHat f s ^ 2 else 0 := by
    have h0 : fourierHat f (fun _ => false) ^ 2 =
        ∑ s : Fin n → Bool, if s = (fun _ => false) then fourierHat f s ^ 2 else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with h1 h2 h3
    · exfalso
      have := (wt_eq_zero_iff s).mpr h1
      omega
    · ring
    · ring
    · exfalso
      exact h3 ((zero_lt_wt_iff s).mpr h1)
  linarith

/-- Bounded functions have Fourier coefficients bounded in absolute value by `1`. -/
theorem abs_fourierHat_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (s : Fin n → Bool) : |fourierHat f s| ≤ 1 := by
  unfold fourierHat
  calc |unifExpect (fun x => f x * chi s x)|
      ≤ unifExpect (fun x => |f x * chi s x|) := abs_unifExpect_le _
    _ ≤ 1 := unifExpect_le_const (fun x => by
        rw [abs_mul]
        calc |f x| * |chi s x| ≤ 1 * 1 :=
              mul_le_mul (hf x) (abs_chi_le_one s x) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1)

/-! ## Section 3: Degree truncation, Fourier tails, derivatives, and influences -/

/-- A function has Fourier degree at most `k` iff all coefficients of weight `> k` vanish. -/
def HasDegreeLe {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ s, k < wt s → fourierHat f s = 0

/-- The degree-`≤ k` Fourier truncation `f^{≤k}(x) = ∑_{|s| ≤ k} f̂(s) χ_s(x)`. -/
noncomputable def lowDeg {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ s, (if wt s ≤ k then fourierHat f s else 0) * chi s x

/-- The degree-`> k` Fourier tail weight `W^{>k}[f] = ∑_{|s| > k} f̂(s)²`. -/
noncomputable def fourierTail {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ s, if k < wt s then fourierHat f s ^ 2 else 0

/-- Fourier coefficients of the degree-`≤ k` truncation. -/
theorem fourierHat_lowDeg {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    fourierHat (lowDeg k f) s = if wt s ≤ k then fourierHat f s else 0 :=
  fourierHat_sum_chi (fun t => if wt t ≤ k then fourierHat f t else 0) s

/-- The degree-`≤ k` truncation always has Fourier degree at most `k`. -/
theorem lowDeg_hasDegreeLe {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    HasDegreeLe k (lowDeg k f) := by
  intro s hs
  rw [fourierHat_lowDeg]
  have hnot : ¬ wt s ≤ k := not_le.mpr hs
  simp [hnot]

/-- Degree bounds are monotone in `k`. -/
theorem hasDegreeLe_mono {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k₁ f) : HasDegreeLe k₂ f :=
  fun s hs => hf s (lt_of_le_of_lt hk hs)

/-- Sum of two degree-`≤ k` functions has degree `≤ k`. -/
theorem hasDegreeLe_add {n : ℕ} {k : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k f) (hg : HasDegreeLe k g) : HasDegreeLe k (fun x => f x + g x) := by
  intro s hs
  rw [fourierHat_add, hf s hs, hg s hs, add_zero]

/-- Difference of two degree-`≤ k` functions has degree `≤ k`. -/
theorem hasDegreeLe_sub {n : ℕ} {k : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k f) (hg : HasDegreeLe k g) : HasDegreeLe k (fun x => f x - g x) := by
  intro s hs
  rw [fourierHat_sub, hf s hs, hg s hs, sub_zero]

/-- Scalar multiples preserve degree bounds. -/
theorem hasDegreeLe_mul_const {n : ℕ} {k : ℕ} (c : ℝ) {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k f) : HasDegreeLe k (fun x => c * f x) := by
  intro s hs
  rw [fourierHat_mul_const, hf s hs, mul_zero]

/-- Constant functions have degree `≤ k` for every `k`. -/
theorem hasDegreeLe_const {n : ℕ} (k : ℕ) (c : ℝ) : HasDegreeLe k (fun _ : Fin n → Bool => c) := by
  intro s hs
  rw [fourierHat_const]
  have hne : s ≠ (fun _ => false) := (zero_lt_wt_iff s).mp (Nat.zero_lt_of_lt hs)
  simp [hne]

/-- Subtracting a constant preserves degree bounds. -/
theorem hasDegreeLe_sub_const {n : ℕ} {k : ℕ} {f : (Fin n → Bool) → ℝ} (c : ℝ)
    (hf : HasDegreeLe k f) : HasDegreeLe k (fun x => f x - c) :=
  hasDegreeLe_sub hf (hasDegreeLe_const k c)

/-- Fourier tails are nonnegative. -/
theorem fourierTail_nonneg {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) : 0 ≤ fourierTail k f := by
  unfold fourierTail
  refine Finset.sum_nonneg (fun s _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_refl _

/-- Fourier tails are bounded above by `‖f‖₂²`. -/
theorem fourierTail_le_l2NormSq {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    fourierTail k f ≤ l2NormSq f := by
  rw [parseval]
  unfold fourierTail
  refine Finset.sum_le_sum (fun s _ => ?_)
  split_ifs
  · exact le_refl _
  · exact sq_nonneg _

/-- Fourier tails are antitone in the degree cutoff `k`. -/
theorem fourierTail_anti {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f : (Fin n → Bool) → ℝ) :
    fourierTail k₂ f ≤ fourierTail k₁ f := by
  unfold fourierTail
  refine Finset.sum_le_sum (fun s _ => ?_)
  by_cases h2 : k₂ < wt s
  · have h1 : k₁ < wt s := lt_of_le_of_lt hk h2
    simp [h1, h2]
  · simp only [h2, ↓reduceIte]
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _

/-- Exact `L²` approximation error of degree-`≤ k` truncation equals `W^{>k}[f]`. -/
theorem l2DistSq_lowDeg_eq_fourierTail {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    l2DistSq f (lowDeg k f) = fourierTail k f := by
  rw [l2DistSq_eq_sum_fourierHat_sub_sq]
  unfold fourierTail
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [fourierHat_lowDeg]
  by_cases hs : wt s ≤ k
  · have hnot : ¬ k < wt s := not_lt.mpr hs
    simp [hs, hnot]
  · have hlt : k < wt s := lt_of_not_ge hs
    simp [hs, hlt]

/-- Orthogonal decomposition: `‖f‖₂² = ‖f^{≤k}‖₂² + W^{>k}[f]`. -/
theorem l2NormSq_lowDeg_add_fourierTail {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    l2NormSq (lowDeg k f) + fourierTail k f = l2NormSq f := by
  rw [parseval, parseval]
  unfold fourierTail
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [fourierHat_lowDeg]
  by_cases hs : wt s ≤ k
  · have hnot : ¬ k < wt s := not_lt.mpr hs
    simp [hs, hnot]
  · have hlt : k < wt s := lt_of_not_ge hs
    simp [hs, hlt]

/-- Truncation does not increase the `L²` norm. -/
theorem l2NormSq_lowDeg_le {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    l2NormSq (lowDeg k f) ≤ l2NormSq f := by
  linarith [l2NormSq_lowDeg_add_fourierTail k f, fourierTail_nonneg k f]

/-- Vanishing degree-`> k` tail is equivalent to having Fourier degree `≤ k`. -/
theorem fourierTail_eq_zero_iff_hasDegreeLe {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    fourierTail k f = 0 ↔ HasDegreeLe k f := by
  unfold fourierTail HasDegreeLe
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h s hs
      have hsq := h s (Finset.mem_univ s)
      simp only [hs, ↓reduceIte] at hsq
      exact sq_eq_zero_iff.mp hsq
    · intro h s _
      split_ifs with hs
      · rw [h s hs, zero_pow (by norm_num)]
      · rfl
  · intro s _
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _

/-- The `i`-th discrete partial derivative
`D_i f(x) = (f(x^{i ← false}) - f(x^{i ← true})) / 2`. -/
noncomputable def coordDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

/-- The influence of coordinate `i` on `f`: `Inf_i(f) = ‖D_i f‖₂²`. -/
noncomputable def coordInf {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  l2NormSq (coordDeriv i f)

/-- The total influence of `f`: `I(f) = ∑_i Inf_i(f)`. -/
noncomputable def totalInf {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, coordInf i f

/-- Updating coordinate `i` of `x` factors `chi s x` cleanly. -/
theorem chi_update {n : ℕ} (s x : Fin n → Bool) (i : Fin n) (b : Bool) :
    chi s (Function.update x i b) =
      sgn (s i && b) * chi (Function.update s i false) x := by
  unfold chi
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, Bool.false_and, sgn_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hji]

/-- Discrete derivative of a single Walsh character `chi s`. -/
theorem coordDeriv_chi {n : ℕ} (i : Fin n) (s x : Fin n → Bool) :
    coordDeriv i (chi s) x =
      if s i = true then chi (Function.update s i false) x else 0 := by
  unfold coordDeriv
  rw [chi_update s x i false, chi_update s x i true]
  cases hsi : s i <;> simp

/-- Discrete derivative acts linearly on Fourier expansions. -/
theorem coordDeriv_eq_sum {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    coordDeriv i f x =
      ∑ s, (if s i = false then fourierHat f (Function.update s i true) else 0) * chi s x := by
  unfold coordDeriv
  conv_lhs => rw [fourier_inversion f (Function.update x i false),
    fourier_inversion f (Function.update x i true)]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  have h1 : ∑ t : Fin n → Bool,
      (fourierHat f t * chi t (Function.update x i false) -
        fourierHat f t * chi t (Function.update x i true)) / 2 =
      ∑ t : Fin n → Bool,
        if t i = true then fourierHat f t * chi (Function.update t i false) x else 0 := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hmul : (fourierHat f t * chi t (Function.update x i false) -
        fourierHat f t * chi t (Function.update x i true)) / 2 =
        fourierHat f t * coordDeriv i (chi t) x := by
      unfold coordDeriv
      ring
    rw [hmul, coordDeriv_chi]
    split_ifs <;> ring
  rw [h1]
  -- Pair each `t` with `t' = Function.update t i (!t i)` via bijection.
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun s => Function.update s i (!s i)
      invFun := fun s => Function.update s i (!s i)
      left_inv := fun s => by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      right_inv := fun s => by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji] }
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [flip, Equiv.coe_fn_mk, Function.update_self, Bool.not_eq_true']
  by_cases hs : s i = false
  · have h2 : Function.update (Function.update s i true) i false = s := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hs]
      · simp [Function.update_of_ne hji]
    simp only [hs, ↓reduceIte, Bool.not_false, h2]
  · simp [hs]

/-- Fourier coefficients of the `i`-th coordinate derivative. -/
theorem fourierHat_coordDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    fourierHat (coordDeriv i f) s =
      if s i = false then fourierHat f (Function.update s i true) else 0 := by
  have heq : coordDeriv i f =
      fun x => ∑ t, (if t i = false then fourierHat f (Function.update t i true) else 0) * chi t x :=
    funext (coordDeriv_eq_sum i f)
  rw [heq]
  exact fourierHat_sum_chi _ s

/-- Hamming weight increases by `1` when setting a `false` coordinate to `true`. -/
theorem wt_update_true_of_false {n : ℕ} {s : Fin n → Bool} {i : Fin n} (hs : s i = false) :
    wt (Function.update s i true) = wt s + 1 := by
  unfold wt
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, ↓reduceIte, hs, Bool.false_eq_true]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if Function.update s i true j then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if s j then 1 else 0) :=
    Finset.sum_congr rfl (fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [hrest]
  omega

/-- Taking a coordinate derivative reduces Fourier degree by `1`. -/
theorem coordDeriv_hasDegreeLe {n : ℕ} {k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe (k + 1) f) (i : Fin n) : HasDegreeLe k (coordDeriv i f) := by
  intro s hs
  rw [fourierHat_coordDeriv]
  split_ifs with hsi
  · apply hf
    rw [wt_update_true_of_false hsi]
    omega
  · rfl

/-- Coordinate derivative of a degree-`0` function vanishes identically. -/
theorem coordDeriv_eq_zero_of_deg_zero {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe 0 f) (i : Fin n) : coordDeriv i f = fun _ => 0 := by
  rw [← fourierHat_eq_iff]
  intro s
  rw [fourierHat_coordDeriv, fourierHat_const]
  have hzero : (if s = (fun _ => false) then (0 : ℝ) else 0) = 0 := by simp
  rw [hzero]
  split_ifs with hsi
  · apply hf
    rw [wt_update_true_of_false hsi]
    omega
  · rfl

/-- Exact Fourier formula for coordinate influence: `Inf_i(f) = ∑_{s i = true} f̂(s)²`. -/
theorem coordInf_eq_sum_fourierHat_sq {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    coordInf i f = ∑ s, if s i = true then fourierHat f s ^ 2 else 0 := by
  unfold coordInf
  rw [parseval]
  simp_rw [fourierHat_coordDeriv]
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun s => Function.update s i (!s i)
      invFun := fun s => Function.update s i (!s i)
      left_inv := fun s => by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      right_inv := fun s => by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji] }
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [flip, Equiv.coe_fn_mk, Function.update_self, Bool.not_eq_false']
  by_cases hs : s i = true
  · have hupd : Function.update s i true = s := Function.update_eq_self_iff.mpr hs.symm
    simp [hs, hupd]
  · simp [hs]

/-- Coordinate influences are nonnegative. -/
theorem coordInf_nonneg {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) : 0 ≤ coordInf i f :=
  l2NormSq_nonneg _

/-- Every coordinate influence is bounded above by the variance. -/
theorem coordInf_le_variance {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    coordInf i f ≤ variance f := by
  rw [coordInf_eq_sum_fourierHat_sq, variance_eq_sum_pos_wt]
  refine Finset.sum_le_sum (fun s _ => ?_)
  split_ifs with hsi hpos
  · exact le_refl _
  · exfalso
    apply hpos
    rw [zero_lt_wt_iff]
    intro h0
    have := congrFun h0 i
    simp [hsi] at this
  · exact sq_nonneg _
  · exact le_refl _

/-- Coordinate influence scales quadratically under scalar multiplication. -/
theorem coordInf_mul_const {n : ℕ} (i : Fin n) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    coordInf i (fun x => c * f x) = c ^ 2 * coordInf i f := by
  rw [coordInf_eq_sum_fourierHat_sq, coordInf_eq_sum_fourierHat_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [fourierHat_mul_const, mul_pow]
  split_ifs <;> ring

/-- Adding a constant does not change coordinate influences. -/
theorem coordInf_add_const {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    coordInf i (fun x => f x + c) = coordInf i f := by
  unfold coordInf coordDeriv
  congr 1
  funext x
  ring

/-- Degree truncation does not increase any coordinate influence. -/
theorem coordInf_lowDeg_le {n : ℕ} (i : Fin n) (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    coordInf i (lowDeg k f) ≤ coordInf i f := by
  rw [coordInf_eq_sum_fourierHat_sq, coordInf_eq_sum_fourierHat_sq]
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [fourierHat_lowDeg]
  split_ifs <;> simp [sq_nonneg]

/-- Total influence equals the degree-weighted Fourier energy `∑_s |s| f̂(s)²`. -/
theorem totalInf_eq_sum_wt {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    totalInf f = ∑ s, (wt s : ℝ) * fourierHat f s ^ 2 := by
  unfold totalInf
  simp_rw [coordInf_eq_sum_fourierHat_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  unfold wt
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hsi : s i <;> simp

/-- **Degree-`k` influence budget:** `I(f) ≤ k · Var(f)` for every degree-`≤ k` function. -/
theorem totalInf_le_deg_mul_variance {n : ℕ} {k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k f) : totalInf f ≤ (k : ℝ) * variance f := by
  rw [totalInf_eq_sum_wt, variance_eq_sum_pos_wt, Finset.mul_sum]
  refine Finset.sum_le_sum (fun s _ => ?_)
  by_cases h0 : wt s = 0
  · simp [h0]
  · have hpos : 0 < wt s := Nat.pos_of_ne_zero h0
    simp only [hpos, ↓reduceIte]
    by_cases hle : wt s ≤ k
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
    · rw [hf s (lt_of_not_ge hle)]
      simp

/-- **Degree-`k` `L²` influence budget:** `I(f) ≤ k · ‖f‖₂²` for every degree-`≤ k` function. -/
theorem totalInf_le_deg_mul_l2NormSq {n : ℕ} {k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k f) : totalInf f ≤ (k : ℝ) * l2NormSq f :=
  (totalInf_le_deg_mul_variance hf).trans
    (mul_le_mul_of_nonneg_left (variance_le_l2NormSq f) (Nat.cast_nonneg k))

/-- Truncated influence budget: `I(f^{≤k}) ≤ k · ‖f^{≤k}‖₂²`. -/
theorem totalInf_lowDeg_le {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    totalInf (lowDeg k f) ≤ (k : ℝ) * l2NormSq (lowDeg k f) :=
  totalInf_le_deg_mul_l2NormSq (lowDeg_hasDegreeLe k f)

/-! ## Section 4: Hypercontractivity, anti-concentration, & excess-from-boundedness -/

/-- **Degree-`≤ k` Bonami–Beckner `(2 → 2m)` hypercontractivity:**
for every `m ≥ 1` and every degree-`≤ k` polynomial `p`,
`𝔼[p^{2m}] ≤ (2m - 1)^{k m} (𝔼[p²])^m`. -/
theorem hypercontractive_degree_le_even {n k m : ℕ} (hm : 1 ≤ m)
    {p : (Fin n → Bool) → ℝ} (hp : HasDegreeLe k p) :
    unifExpect (fun x => p x ^ (2 * m)) ≤ (2 * (m : ℝ) - 1) ^ (k * m) * (l2NormSq p) ^ m := by
  have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set ρ : ℝ := Real.sqrt (1 / (2 * (m : ℝ) - 1)) with hρdef
  have hρsq : ρ ^ 2 = 1 / (2 * (m : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρm : ρ ^ 2 * (2 * (m : ℝ) - 1) ≤ 1 := by
    rw [hρsq]
    field_simp
    exact le_refl _
  set c : (Fin n → Bool) → ℝ := fun s =>
    if wt s ≤ k then fourierHat p s / ρ ^ wt s else 0 with hc
  have hpc : ∀ x, noiseEval ρ c x = p x := by
    intro x
    rw [fourier_inversion p x]
    unfold noiseEval
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [hc]
    split_ifs with hs
    · have hne : ρ ^ wt s ≠ 0 := pow_ne_zero _ (ne_of_gt hρpos)
      field_simp
    · rw [hp s (lt_of_not_ge hs)]
      ring
  have hcsq : ∑ s, c s ^ 2 ≤ (2 * (m : ℝ) - 1) ^ k * l2NormSq p := by
    rw [parseval, Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    simp only [hc]
    split_ifs with hs
    · rw [div_pow, ← pow_mul, mul_comm (wt s) 2, pow_mul, hρsq, one_div, inv_pow, div_inv_eq_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm1 hs) (sq_nonneg _)
    · rw [zero_pow (by norm_num)]
      positivity
  have hbb := hypercontractive_bonami_beckner m hm ρ hρm n c
  simp_rw [hpc] at hbb
  unfold unifExpect
  rw [div_le_iff₀ (two_pow_pos n)]
  calc ∑ x, p x ^ (2 * m)
      ≤ (2 : ℝ) ^ n * (∑ s, c s ^ 2) ^ m := hbb
    _ ≤ (2 : ℝ) ^ n * ((2 * (m : ℝ) - 1) ^ k * l2NormSq p) ^ m := by
        gcongr
    _ = (2 * (m : ℝ) - 1) ^ (k * m) * (l2NormSq p) ^ m * (2 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul]
        ring

/-- **Bonami–Beckner `(2 → 4)` hypercontractivity** for degree-`≤ k` polynomials:
`𝔼[p⁴] ≤ 9^k (𝔼[p²])²`, i.e., `‖p‖₄ ≤ 3^{k/2} ‖p‖₂`. -/
theorem hypercontractive_two_to_four {n k : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : HasDegreeLe k p) :
    unifExpect (fun x => p x ^ 4) ≤ (9 : ℝ) ^ k * (l2NormSq p) ^ 2 := by
  have h := hypercontractive_degree_le_even (m := 2) (by norm_num) hp
  have h9 : (2 * (2 : ℝ) - 1) ^ (k * 2) = (9 : ℝ) ^ k := by
    have : (2 * (2 : ℝ) - 1) = 3 := by norm_num
    rw [this, mul_comm k 2, pow_mul]
    norm_num
  simpa [h9] using h

/-- Elementary Cauchy–Schwarz moment interpolation: `‖p‖₂⁶ ≤ (𝔼[|p|])² · 𝔼[p⁴]`. -/
theorem l2NormSq_cube_le_l1_sq_mul_l4 {n : ℕ} (p : (Fin n → Bool) → ℝ) :
    (l2NormSq p) ^ 3 ≤ (unifExpect (fun x => |p x|)) ^ 2 * unifExpect (fun x => p x ^ 4) := by
  have h1 : (l2NormSq p) ^ 2 ≤
      unifExpect (fun x => |p x|) * unifExpect (fun x => |p x| ^ 3) := by
    have hcs := unifExpect_mul_sq_le (fun x => Real.sqrt |p x|)
      (fun x => |p x| * Real.sqrt |p x|)
    have hlhs : unifExpect (fun x => Real.sqrt |p x| * (|p x| * Real.sqrt |p x|)) = l2NormSq p := by
      unfold l2NormSq
      congr 1
      funext x
      have hsq : Real.sqrt |p x| * Real.sqrt |p x| = |p x| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |p x| * (|p x| * Real.sqrt |p x|)
          = |p x| * (Real.sqrt |p x| * Real.sqrt |p x|) := by ring
        _ = |p x| * |p x| := by rw [hsq]
        _ = p x ^ 2 := by rw [← sq, sq_abs]
    have hrhs1 : unifExpect (fun x => Real.sqrt |p x| ^ 2) = unifExpect (fun x => |p x|) := by
      congr 1
      funext x
      exact Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : unifExpect (fun x => (|p x| * Real.sqrt |p x|) ^ 2) =
        unifExpect (fun x => |p x| ^ 3) := by
      congr 1
      funext x
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have h2 : (unifExpect (fun x => |p x| ^ 3)) ^ 2 ≤
      l2NormSq p * unifExpect (fun x => p x ^ 4) := by
    have hcs := unifExpect_mul_sq_le (fun x => |p x|) (fun x => p x ^ 2)
    have hlhs : unifExpect (fun x => |p x| * p x ^ 2) = unifExpect (fun x => |p x| ^ 3) := by
      congr 1
      funext x
      rw [← sq_abs (p x)]
      ring
    have hrhs1 : unifExpect (fun x => |p x| ^ 2) = l2NormSq p := by
      unfold l2NormSq
      congr 1
      funext x
      exact sq_abs (p x)
    have hrhs2 : unifExpect (fun x => (p x ^ 2) ^ 2) = unifExpect (fun x => p x ^ 4) := by
      congr 1
      funext x
      ring
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  rcases eq_or_lt_of_le (l2NormSq_nonneg p) with hzero | hpos
  · rw [← hzero]
    simp only [zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (unifExpect_nonneg (fun x => by positivity))
  · have h4 : (l2NormSq p) ^ 4 ≤
        (unifExpect (fun x => |p x|)) ^ 2 * (l2NormSq p * unifExpect (fun x => p x ^ 4)) := by
      calc (l2NormSq p) ^ 4 = ((l2NormSq p) ^ 2) ^ 2 := by ring
        _ ≤ (unifExpect (fun x => |p x|) * unifExpect (fun x => |p x| ^ 3)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (unifExpect (fun x => |p x|)) ^ 2 * (unifExpect (fun x => |p x| ^ 3)) ^ 2 :=
            mul_pow _ _ 2
        _ ≤ (unifExpect (fun x => |p x|)) ^ 2 * (l2NormSq p * unifExpect (fun x => p x ^ 4)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h4' : l2NormSq p * (l2NormSq p) ^ 3 ≤
        l2NormSq p * ((unifExpect (fun x => |p x|)) ^ 2 * unifExpect (fun x => p x ^ 4)) := by
      linarith
    exact le_of_mul_le_mul_left h4' hpos

/-- **Positive-side anti-concentration for mean-zero degree-`≤ k` polynomials:**
if `𝔼[p] = 0` and `‖p‖₂² > 0`, then `Pr[p > 0] ≥ 1 / (4 · 9^k)`. -/
theorem pos_prob_lower_of_mean_zero_deg_le {n k : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : HasDegreeLe k p) (hmean : unifExpect p = 0) (hpos : 0 < l2NormSq p) :
    1 / (4 * (9 : ℝ) ^ k) ≤ prob (fun x => 0 < p x) := by
  have hl1 : l2NormSq p / (9 : ℝ) ^ k ≤ (unifExpect (fun x => |p x|)) ^ 2 := by
    have hcube := l2NormSq_cube_le_l1_sq_mul_l4 p
    have hhyp := hypercontractive_two_to_four hp
    have hcomb : (l2NormSq p) ^ 3 ≤
        (unifExpect (fun x => |p x|)) ^ 2 * ((9 : ℝ) ^ k * (l2NormSq p) ^ 2) :=
      hcube.trans (mul_le_mul_of_nonneg_left hhyp (sq_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    have hsq_pos : 0 < (l2NormSq p) ^ 2 := pow_pos hpos 2
    nlinarith
  set posPart : (Fin n → Bool) → ℝ := fun x => max (p x) 0
  have hpos_eq : unifExpect posPart = unifExpect (fun x => |p x|) / 2 := by
    have hpt : ∀ x, 2 * posPart x = |p x| + p x := by
      intro x
      simp only [posPart]
      rcases le_or_gt 0 (p x) with hx | hx
      · rw [max_eq_left hx, abs_of_nonneg hx]; ring
      · rw [max_eq_right (le_of_lt hx), abs_of_neg hx]; ring
    have hexp : 2 * unifExpect posPart = unifExpect (fun x => |p x|) + unifExpect p := by
      rw [← unifExpect_mul_const, ← unifExpect_add]
      congr 1
      funext x
      exact hpt x
    rw [hmean, add_zero] at hexp
    linarith
  set ind : (Fin n → Bool) → ℝ := fun x => if 0 < p x then 1 else 0
  have hcs := unifExpect_mul_sq_le posPart ind
  have hprod : (fun x => posPart x * ind x) = posPart := by
    funext x
    simp only [posPart, ind]
    by_cases hx : 0 < p x
    · simp [hx]
    · have hle : p x ≤ 0 := not_lt.mp hx
      simp [hx, max_eq_right hle]
  have hpsq : unifExpect (fun x => posPart x ^ 2) ≤ l2NormSq p := by
    unfold l2NormSq
    refine unifExpect_mono (fun x => ?_)
    simp only [posPart]
    rcases le_or_gt 0 (p x) with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_lt hx)]
      simp [sq_nonneg]
  have hindsq : unifExpect (fun x => ind x ^ 2) = prob (fun x => 0 < p x) := by
    unfold prob
    congr 1
    funext x
    simp only [ind]
    split_ifs <;> norm_num
  rw [hprod, hpos_eq, hindsq] at hcs
  have hstep : (unifExpect (fun x => |p x|)) ^ 2 / 4 ≤ l2NormSq p * prob (fun x => 0 < p x) := by
    have h1 : (unifExpect (fun x => |p x|) / 2) ^ 2 = (unifExpect (fun x => |p x|)) ^ 2 / 4 := by
      ring
    rw [← h1]
    exact hcs.trans (mul_le_mul_of_nonneg_right hpsq (prob_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have hl1' : l2NormSq p ≤ (unifExpect (fun x => |p x|)) ^ 2 * (9 : ℝ) ^ k :=
    (div_le_iff₀ h9pos).mp hl1
  nlinarith

/-- **Negative-side anti-concentration for mean-zero degree-`≤ k` polynomials:**
if `𝔼[p] = 0` and `‖p‖₂² > 0`, then `Pr[p < 0] ≥ 1 / (4 · 9^k)`. -/
theorem neg_prob_lower_of_mean_zero_deg_le {n k : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : HasDegreeLe k p) (hmean : unifExpect p = 0) (hpos : 0 < l2NormSq p) :
    1 / (4 * (9 : ℝ) ^ k) ≤ prob (fun x => p x < 0) := by
  have hneg_deg : HasDegreeLe k (fun x => (-1 : ℝ) * p x) := hasDegreeLe_mul_const (-1) hp
  have hneg_mean : unifExpect (fun x => (-1 : ℝ) * p x) = 0 := by
    rw [unifExpect_mul_const, hmean, mul_zero]
  have hneg_l2 : 0 < l2NormSq (fun x => (-1 : ℝ) * p x) := by
    rw [l2NormSq_mul_const]
    simpa using hpos
  have h := pos_prob_lower_of_mean_zero_deg_le hneg_deg hneg_mean hneg_l2
  refine h.trans (prob_mono (fun x hx => ?_))
  linarith

/-- The quadratic excess beyond `[-1, 1]`: `excessSq(t) = ((|t| - 1)_+)²`. -/
def excessSq (t : ℝ) : ℝ :=
  (max (|t| - 1) 0) ^ 2

/-- Quadratic excess is always nonnegative. -/
theorem excessSq_nonneg (t : ℝ) : 0 ≤ excessSq t :=
  sq_nonneg _

/-- Pointwise excess-from-boundedness inequality: if `|u| ≤ 1`, then `((|t| - 1)_+)² ≤ (t - u)²`. -/
theorem excessSq_le_sq_sub {t u : ℝ} (hu : |u| ≤ 1) : excessSq t ≤ (t - u) ^ 2 := by
  unfold excessSq
  rcases le_or_gt (|t| - 1) 0 with hle | hgt
  · rw [max_eq_right hle, zero_pow (by norm_num)]
    exact sq_nonneg _
  · rw [max_eq_left (le_of_lt hgt)]
    have habs : |t| - 1 ≤ |t - u| := by
      have htri : |t| ≤ |t - u| + |u| := by
        simpa [sub_add_cancel] using abs_add_le (t - u) u
      linarith
    have hsq := pow_le_pow_left₀ (le_of_lt hgt) habs 2
    simpa [sq_abs] using hsq

/-- Whenever `|t| ≥ 2`, the quadratic excess `((|t| - 1)_+)²` is at least `1`. -/
theorem one_le_excessSq_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : 1 ≤ excessSq t := by
  unfold excessSq
  have h1 : 1 ≤ |t| - 1 := by linarith
  rw [max_eq_left (by linarith)]
  nlinarith

/-- Probability of `|p| ≥ 2` is bounded above by the expected quadratic excess `𝔼[(|p| - 1)_+²]`. -/
theorem prob_two_le_abs_le_unifExpect_excessSq {n : ℕ} (p : (Fin n → Bool) → ℝ) :
    prob (fun x => 2 ≤ |p x|) ≤ unifExpect (fun x => excessSq (p x)) := by
  unfold prob
  refine unifExpect_mono (fun x => ?_)
  by_cases hx : 2 ≤ |p x|
  · simp only [hx, ↓reduceIte]
    exact one_le_excessSq_of_two_le_abs hx
  · simp only [hx, ↓reduceIte]
    exact excessSq_nonneg _

/-- **Excess-from-boundedness identity:** if `|f(x)| ≤ 1` everywhere, then
`𝔼[(|f^{≤k}| - 1)_+²] ≤ 𝔼[(f^{≤k} - f)²] = W^{>k}[f]`. -/
theorem expect_excessSq_lowDeg_le_fourierTail {n : ℕ} (k : ℕ) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) :
    unifExpect (fun x => excessSq (lowDeg k f x)) ≤ fourierTail k f := by
  rw [← l2DistSq_lowDeg_eq_fourierTail, l2DistSq_symm]
  unfold l2DistSq l2NormSq
  exact unifExpect_mono (fun x => excessSq_le_sq_sub (hf x))

/-- **Large-`L²` excess lower bound:** for any function `p`,
`‖p‖₂² - 1 ≤ 2 √𝔼[(|p| - 1)_+²] + 𝔼[(|p| - 1)_+²]`; in particular, whenever `‖p‖₂² > 1`,
`𝔼[(|p| - 1)_+²]` is strictly positive and satisfies `(‖p‖₂² - 1)² ≤ 9 · max(𝔼[excessSq(p)], 𝔼[excessSq(p)]²)`. -/
theorem l2NormSq_sub_one_le_excessSq {n : ℕ} (p : (Fin n → Bool) → ℝ) :
    l2NormSq p - 1 ≤
      2 * Real.sqrt (unifExpect (fun x => excessSq (p x))) +
        unifExpect (fun x => excessSq (p x)) := by
  set e : (Fin n → Bool) → ℝ := fun x => max (|p x| - 1) 0
  have hpt : ∀ x, p x ^ 2 ≤ 1 + 2 * e x + excessSq (p x) := by
    intro x
    have habs : |p x| ≤ 1 + e x := by
      simp only [e]
      linarith [le_max_left (|p x| - 1) 0]
    have hsq : |p x| ^ 2 ≤ (1 + e x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    unfold excessSq
    linarith [hsq]
  have hexp : l2NormSq p ≤ 1 + 2 * unifExpect e + unifExpect (fun x => excessSq (p x)) := by
    calc l2NormSq p
        ≤ unifExpect (fun x => 1 + 2 * e x + excessSq (p x)) := unifExpect_mono hpt
      _ = 1 + 2 * unifExpect e + unifExpect (fun x => excessSq (p x)) := by
          rw [unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_mul_const]
  have hcs : unifExpect e ≤ Real.sqrt (unifExpect (fun x => excessSq (p x))) := by
    have hsq := sq_unifExpect_le_unifExpect_sq e
    have hnonneg : 0 ≤ unifExpect e := unifExpect_nonneg (fun x => le_max_right _ _)
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-! ## Section 5: Coordinate-restriction / conditional-expectation juntas -/

/-- A function `g` is a `J`-junta if its value depends only on coordinates in `J`. -/
def IsJunta {n : ℕ} (J : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y

/-- The `J`-junta conditional expectation `g_J(x) = 𝔼_y[f(x_J, y_{J^c})]`. -/
noncomputable def condExpect {n : ℕ} (J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  unifExpect (fun y => f (fun i => if i ∈ J then x i else y i))

/-- Conditional expectation of a single Walsh character `chi s` keeps `chi s` iff `supp(s) ⊆ J`. -/
theorem condExpect_chi {n : ℕ} (J : Finset (Fin n)) (s x : Fin n → Bool) :
    condExpect J (chi s) x = if (∀ i, s i = true → i ∈ J) then chi s x else 0 := by
  unfold condExpect
  split_ifs with hsub
  · have hconst : ∀ y : Fin n → Bool, chi s (fun i => if i ∈ J then x i else y i) = chi s x := by
      intro y
      unfold chi
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ J
      · simp [hi]
      · have hsf : s i = false := by
          cases hsi : s i
          · rfl
          · exact False.elim (hi (hsub i hsi))
        simp [hsf]
    simp_rw [hconst]
    exact unifExpect_const _
  · push Not at hsub
    obtain ⟨i₀, hsi₀, hi₀⟩ := hsub
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun y => Function.update y i₀ (!y i₀)
        invFun := fun y => Function.update y i₀ (!y i₀)
        left_inv := fun y => by
          funext j
          by_cases hji : j = i₀
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        right_inv := fun y => by
          funext j
          by_cases hji : j = i₀
          · subst hji; simp
          · simp [Function.update_of_ne hji] }
    have hneg : ∀ y : Fin n → Bool,
        chi s (fun i => if i ∈ J then x i else flip y i) =
          - chi s (fun i => if i ∈ J then x i else y i) := by
      intro y
      unfold chi
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest :
          ∏ j ∈ Finset.univ.erase i₀, sgn (s j && if j ∈ J then x j else flip y j) =
            ∏ j ∈ Finset.univ.erase i₀, sgn (s j && if j ∈ J then x j else y j) := by
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [flip, Function.update_of_ne hji]
      rw [hrest]
      simp only [hi₀, ↓reduceIte, hsi₀, Bool.true_and, flip, Equiv.coe_fn_mk,
        Function.update_self, sgn_not, neg_mul]
    have hinv := unifExpect_comp_equiv flip (fun y => chi s (fun i => if i ∈ J then x i else y i))
    simp_rw [hneg] at hinv
    rw [unifExpect_neg] at hinv
    linarith

/-- Explicit Fourier expansion of `condExpect J f`. -/
theorem condExpect_eq_sum {n : ℕ} (J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    condExpect J f x =
      ∑ s, (if (∀ i, s i = true → i ∈ J) then fourierHat f s else 0) * chi s x := by
  unfold condExpect
  have h : (fun y : Fin n → Bool => f (fun i => if i ∈ J then x i else y i)) =
      fun y => ∑ s, fourierHat f s * chi s (fun i => if i ∈ J then x i else y i) := by
    funext y
    exact fourier_inversion f _
  rw [h, unifExpect_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [unifExpect_mul_const]
  change fourierHat f s * condExpect J (chi s) x = _
  rw [condExpect_chi]
  split_ifs <;> ring

/-- Fourier coefficients of `condExpect J f` restrict `f̂` to characters supported inside `J`. -/
theorem fourierHat_condExpect {n : ℕ} (J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (s : Fin n → Bool) :
    fourierHat (condExpect J f) s =
      if (∀ i, s i = true → i ∈ J) then fourierHat f s else 0 := by
  have heq : condExpect J f =
      fun x => ∑ t, (if (∀ i, t i = true → i ∈ J) then fourierHat f t else 0) * chi t x :=
    funext (condExpect_eq_sum J f)
  rw [heq]
  exact fourierHat_sum_chi _ s

/-- `condExpect J f` is always a `J`-junta. -/
theorem isJunta_condExpect {n : ℕ} (J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    IsJunta J (condExpect J f) := by
  intro x y hxy
  unfold condExpect
  congr 1
  funext z
  congr 1
  funext i
  by_cases hi : i ∈ J
  · simp [hi, hxy i hi]
  · simp [hi]

/-- A function is a `J`-junta iff `condExpect J g = g`. -/
theorem condExpect_eq_self_of_isJunta {n : ℕ} {J : Finset (Fin n)} {g : (Fin n → Bool) → ℝ}
    (hg : IsJunta J g) : condExpect J g = g := by
  funext x
  unfold condExpect
  have hconst : ∀ y : Fin n → Bool, g (fun i => if i ∈ J then x i else y i) = g x := by
    intro y
    exact hg _ x (fun i hi => by simp [hi])
  simp_rw [hconst]
  exact unifExpect_const _

/-- Fourier characterization of `J`-juntas: `g` is a `J`-junta iff `ĝ(s) = 0` for all `s ⊄ J`. -/
theorem isJunta_iff_fourierHat_supported {n : ℕ} (J : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    IsJunta J g ↔ ∀ s, ¬ (∀ i, s i = true → i ∈ J) → fourierHat g s = 0 := by
  constructor
  · intro hg s hs
    have heq := condExpect_eq_self_of_isJunta hg
    rw [← heq, fourierHat_condExpect]
    simp [hs]
  · intro h
    have heq : condExpect J g = g := by
      rw [← fourierHat_eq_iff]
      intro s
      rw [fourierHat_condExpect]
      split_ifs with hs
      · rfl
      · exact (h s hs).symm
    rw [← heq]
    exact isJunta_condExpect J g

/-- Conditional expectation preserves boundedness `|f(x)| ≤ 1`. -/
theorem abs_condExpect_le_one {n : ℕ} (J : Finset (Fin n)) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : Fin n → Bool) : |condExpect J f x| ≤ 1 := by
  unfold condExpect
  exact (abs_unifExpect_le _).trans (unifExpect_le_const (fun y => hf _))

/-- Exact orthogonality for `J`-junta approximation:
`‖f - g_J‖₂² = ∑_{s ⊄ J} f̂(s)²`. -/
theorem l2DistSq_condExpect {n : ℕ} (J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    l2DistSq f (condExpect J f) =
      ∑ s, if (∀ i, s i = true → i ∈ J) then 0 else fourierHat f s ^ 2 := by
  rw [l2DistSq_eq_sum_fourierHat_sub_sq]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [fourierHat_condExpect]
  split_ifs <;> simp

/-- Pythagorean theorem for any `J`-junta `g`:
`‖f - g‖₂² = ‖f - condExpect J f‖₂² + ‖condExpect J f - g‖₂²`. -/
theorem l2DistSq_junta_pythagoras {n : ℕ} {J : Finset (Fin n)} {g : (Fin n → Bool) → ℝ}
    (hg : IsJunta J g) (f : (Fin n → Bool) → ℝ) :
    l2DistSq f g = l2DistSq f (condExpect J f) + l2DistSq (condExpect J f) g := by
  rw [l2DistSq_eq_sum_fourierHat_sub_sq, l2DistSq_eq_sum_fourierHat_sub_sq,
    l2DistSq_eq_sum_fourierHat_sub_sq, ← Finset.sum_add_distrib]
  have hgsupp := (isJunta_iff_fourierHat_supported J g).mp hg
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [fourierHat_condExpect]
  split_ifs with hs
  · ring
  · rw [hgsupp s hs]
    ring

/-- `condExpect J f` is the unique `L²`-optimal `J`-junta approximation to `f`. -/
theorem condExpect_best_junta {n : ℕ} {J : Finset (Fin n)} {g : (Fin n → Bool) → ℝ}
    (hg : IsJunta J g) (f : (Fin n → Bool) → ℝ) :
    l2DistSq f (condExpect J f) ≤ l2DistSq f g := by
  rw [l2DistSq_junta_pythagoras hg f]
  linarith [l2DistSq_nonneg (condExpect J f) g]

/-- Conditional expectation does not increase the degree-`> k` Fourier tail. -/
theorem fourierTail_condExpect_le {n : ℕ} (J : Finset (Fin n)) (k : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    fourierTail k (condExpect J f) ≤ fourierTail k f := by
  unfold fourierTail
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [fourierHat_condExpect]
  split_ifs <;> simp [sq_nonneg]

/-- Conditional expectation commutes with degree-`≤ k` truncation. -/
theorem condExpect_lowDeg_comm {n : ℕ} (J : Finset (Fin n)) (k : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    condExpect J (lowDeg k f) = lowDeg k (condExpect J f) := by
  rw [← fourierHat_eq_iff]
  intro s
  rw [fourierHat_condExpect, fourierHat_lowDeg, fourierHat_lowDeg, fourierHat_condExpect]
  split_ifs <;> rfl

/-- Conditional expectation preserves degree bounds. -/
theorem condExpect_hasDegreeLe {n : ℕ} (J : Finset (Fin n)) {k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe k f) : HasDegreeLe k (condExpect J f) := by
  intro s hs
  rw [fourierHat_condExpect]
  split_ifs
  · exact hf s hs
  · rfl

/-- Decomposition of non-junta energy into degree-`≤ k` non-junta energy and high-degree tail:
`‖f - condExpect J f‖₂² ≤ ‖f^{≤k} - condExpect J f^{≤k}‖₂² + W^{>k}[f]`. -/
theorem l2DistSq_condExpect_le_lowDeg_add_tail {n : ℕ} (J : Finset (Fin n)) (k : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    l2DistSq f (condExpect J f) ≤
      l2DistSq (lowDeg k f) (condExpect J (lowDeg k f)) + fourierTail k f := by
  rw [l2DistSq_condExpect, l2DistSq_condExpect]
  unfold fourierTail
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [fourierHat_lowDeg]
  split_ifs <;> first | exact le_refl _ | (exfalso; omega) | simp [sq_nonneg]

end PNP.DFKO07BoundedFourierTailCore
