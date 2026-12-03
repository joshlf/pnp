/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS04IntersectionSpectralTailCore
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination

/-!
# The Low-Degree Algorithm and Polynomial Threshold Degree for Functions of Halfspaces

This module formalizes the two algorithmic consequences drawn by Klivans, O'Donnell, and Servedio,
*Learning intersections and thresholds of halfspaces* (J. Comput. System Sci. 68(4):808–840, 2004)
from the structure theory of functions of `k` halfspaces.

## Part A: the low-degree algorithm (Linial–Mansour–Nisan)

* `errorRate f g` is the fraction of the cube on which two Boolean functions differ, and
  `signHyp p` is the Boolean hypothesis `x ↦ 1[p x < 0]` of a real polynomial `p` (recall
  `sgn true = -1`). `errorRate_signHyp_le` bounds the error of `signHyp p` by the squared `L_2`
  distance `𝔼[(sgn ∘ f - p)²]`.
* `lowDegPoly d α = ∑_{|S| ≤ d} α_S χ_S` and `l2_error_lowDegPoly` gives the exact identity
  `𝔼[(sgn ∘ f - lowDegPoly d α)²] = ∑_{|S| ≤ d} (f̂(S) - α_S)² + ∑_{|S| > d} f̂(S)²`.
* For a sample sequence `ω : Fin M → Cube n`, `empCoeff f ω S` is the empirical average of
  `sgn (f x) · χ_S(x)`. Averaging over all `(2^n)^M` sample sequences (`sampleAvg`, the uniform
  i.i.d. distribution written as a finite sum), `sampleAvg_sq_error` proves the exact variance
  identity `𝔼_ω[(α_S - f̂(S))²] = (1 - f̂(S)²)/M`.
* `lmn_expected_error`: the expected error of the low-degree hypothesis is at most
  `N_d/M + ∑_{|S| > d} f̂(S)²`, where `N_d = numLowDegree n d = ∑_{j ≤ d} C(n, j) ≤ (n+1)^d`.
* `kos04_low_degree_learning`: for a function of `k` halfspaces the expected error is at most
  `(n+1)^d/M + 4k/√(d+1)`; `kos04_low_degree_learning_eps` makes it at most `ε` once
  `d + 1 ≥ 64k²/ε²` and `M ≥ 2(n+1)^d/ε`, and `kos04_low_degree_learning_pac` is the
  Markov-inequality confidence version.

## Part B: polynomial threshold degree

* `polyDegLE n d` is the space of real polynomials of degree at most `d` on the cube (the span
  of the characters `χ_T`, `|T| ≤ d`), closed under products with additive degree
  (`mul_mem_polyDegLE`), and `HasPTFDegree f d` says `f` is the sign of such a polynomial.
* `parity_ptf_degree_iff`: `PARITY_n` has a polynomial threshold function of degree `d` iff
  `n ≤ d`.
* Newman's rational approximation of the sign function, in the Beigel–Reingold–Spielman form:
  with `P(t) = ∏_{j ≤ L} (t + 2^j)^ℓ`, the pair `A = P(t) - P(-t)`, `B = P(t) + P(-t)` satisfies
  `B > 0` and `|A - sign(t) · B| ≤ 3^{1-ℓ} · B` whenever `1 ≤ |t| ≤ 2^{L+1}` is in a dyadic
  bracket (`newman_sign_approx`).
* `kos04_threshold_of_halfspaces_ptf`: a threshold gate with integer top weights `u` over `k`
  integer-weight halfspaces with margins at most `N` has a polynomial threshold function of degree
  `k · (⌊log₂ N⌋ + 1) · ℓ` whenever `6 ∑|u_i| < 3^ℓ`. Specializing the top gate to `AND`,
  `kos04_intersection_ptf_degree` gives degree
  `k · (⌊log₂ N⌋ + 1) · (⌊log₃ (6k)⌋ + 1) = O(k log k log N)` for intersections.
* `parity_not_intersection_of_few_halfspaces`: if `PARITY_n` is an intersection of `k`
  integer-weight halfspaces with margins at most `N`, then
  `n ≤ k · (⌊log₂ N⌋ + 1) · (⌊log₃ (6k)⌋ + 1)`.

## Scope

Running time is not modelled: the statements count Fourier coefficients (`numLowDegree`) and
samples (`M`), and bound the classification error in expectation and with a Markov confidence
parameter. The degree `d + 1 ≥ 64k²/ε²` gives the `n^{O(k²/ε²)}` sample bound of the paper, which
in particular is within `n^{O(k²/ε⁴)}` for `ε ≤ 1`.

## References

- Adam R. Klivans, Ryan O'Donnell, and Rocco A. Servedio, *Learning intersections and thresholds of
  halfspaces*, J. Comput. System Sci. 68(4):808–840, 2004, `doi:10.1016/j.jcss.2003.11.002`.
- Nathan Linial, Yishay Mansour, and Noam Nisan, *Constant depth circuits, Fourier transform, and
  learnability*, J. ACM 40(3):607–620, 1993.
- Richard Beigel, Nick Reingold, and Daniel Spielman, *PP is closed under intersection*,
  J. Comput. System Sci. 50(2):191–202, 1995.
- Donald J. Newman, *Rational approximation to `|x|`*, Michigan Math. J. 11(1):11–14, 1964.
-/

namespace PNP.KOS04HalfspaceLearningAndPTFTheorem

open scoped BigOperators
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.KOS04IntersectionSpectralTailCore

/-! ## Section 1: Sign hypotheses and `L_2` approximation -/

/-- The fraction of the cube on which two Boolean functions differ. -/
noncomputable def errorRate {n : ℕ} (f g : Cube n → Bool) : ℝ :=
  (∑ x : Cube n, if f x = g x then (0 : ℝ) else 1) / 2 ^ n

/-- The Boolean hypothesis of a real-valued function: `true` exactly where `p x < 0`
(matching `sgn true = -1`). -/
noncomputable def signHyp {n : ℕ} (p : Cube n → ℝ) : Cube n → Bool := fun x => decide (p x < 0)

/-- Error rates are nonnegative. -/
theorem errorRate_nonneg {n : ℕ} (f g : Cube n → Bool) : 0 ≤ errorRate f g :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => disagree_nonneg _ _)) (by positivity)

/-- A sign disagreement costs at least one in squared distance. -/
theorem disagree_le_sq (b : Bool) (t : ℝ) :
    (if b = decide (t < 0) then (0 : ℝ) else 1) ≤ (sgn b - t) ^ 2 := by
  by_cases h : t < 0
  · rw [decide_eq_true h]
    cases b
    · rw [ite_eq_right (by decide : ¬ (false = true)), sgn_false]
      nlinarith
    · rw [ite_eq_left (rfl : true = true)]
      positivity
  · rw [decide_eq_false h]
    have ht : 0 ≤ t := not_lt.mp h
    cases b
    · rw [ite_eq_left (rfl : false = false)]
      positivity
    · rw [ite_eq_right (by decide : ¬ (true = false)), sgn_true]
      nlinarith

/-- **Sign error is at most `L_2` error:** `Pr[f ≠ signHyp p] ≤ 𝔼[(sgn ∘ f - p)²]`. -/
theorem errorRate_signHyp_le {n : ℕ} (f : Cube n → Bool) (p : Cube n → ℝ) :
    errorRate f (signHyp p) ≤ (∑ x : Cube n, (sgn (f x) - p x) ^ 2) / 2 ^ n := by
  rw [errorRate]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum (fun x _ => disagree_le_sq (f x) (p x))

/-- Fourier coefficients are linear: subtraction. -/
theorem fourierCoeff_sub {n : ℕ} (f g : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  simp only [fourierCoeff, sub_mul, Finset.sum_sub_distrib, sub_div]

/-- **Uniqueness of the Fourier expansion:** the `T`-th coefficient of `∑_S c_S χ_S` is `c_T`. -/
theorem fourierCoeff_sum_chi {n : ℕ} (c : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ S : Finset (Fin n), c S * chi S x) T = c T := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsum : ∑ x : Cube n, (∑ S : Finset (Fin n), c S * chi S x) * chi T x =
      ∑ S : Finset (Fin n), c S * (if S = T then (2 : ℝ) ^ n else 0) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← sum_chi_mul_chi S T, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [fourierCoeff, hsum]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-- The polynomial `∑_{|S| ≤ d} α_S χ_S` of degree at most `d` with coefficients `α`. -/
noncomputable def lowDegPoly {n : ℕ} (d : ℕ) (α : Finset (Fin n) → ℝ) : Cube n → ℝ :=
  fun x => ∑ S : Finset (Fin n), (if S.card ≤ d then α S else 0) * chi S x

/-- The Fourier coefficients of `lowDegPoly d α`. -/
theorem fourierCoeff_lowDegPoly {n : ℕ} (d : ℕ) (α : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (lowDegPoly d α) T = if T.card ≤ d then α T else 0 :=
  fourierCoeff_sum_chi _ T

/-- **Exact `L_2` error of a low-degree approximant:**
`𝔼[(sgn ∘ f - ∑_{|S| ≤ d} α_S χ_S)²] = ∑_{|S| ≤ d} (f̂(S) - α_S)² + ∑_{|S| ≥ d+1} f̂(S)²`. -/
theorem l2_error_lowDegPoly {n : ℕ} (f : Cube n → Bool) (d : ℕ) (α : Finset (Fin n) → ℝ) :
    (∑ x : Cube n, (sgn (f x) - lowDegPoly d α x) ^ 2) / 2 ^ n =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
        (fourierCoeff (signFn f) S - α S) ^ 2 + fourierTail f (d + 1) := by
  have hp := parseval (fun x => signFn f x - lowDegPoly d α x)
  simp only [fourierCoeff_sub, fourierCoeff_lowDegPoly] at hp
  have hL : (∑ x : Cube n, (sgn (f x) - lowDegPoly d α x) ^ 2) / 2 ^ n =
      ∑ S : Finset (Fin n),
        (fourierCoeff (signFn f) S - if S.card ≤ d then α S else 0) ^ 2 := hp.symm
  rw [hL, fourierTail, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h : S.card ≤ d
  · have h' : ¬ d + 1 ≤ S.card := by omega
    simp [h, h']
  · have h' : d + 1 ≤ S.card := by omega
    simp [h, h']

/-! ## Section 2: Averaging over sample sequences -/

/-- The average of `Φ` over all sample sequences `ω : Fin M → Cube n`, i.e. the expectation over
`M` independent uniform samples from the cube. -/
noncomputable def sampleAvg {n M : ℕ} (Φ : (Fin M → Cube n) → ℝ) : ℝ :=
  (∑ ω : Fin M → Cube n, Φ ω) / ((2 : ℝ) ^ n) ^ M

/-- The sample average of a constant is that constant. -/
theorem sampleAvg_const {n M : ℕ} (c : ℝ) : sampleAvg (fun _ : Fin M → Cube n => c) = c := by
  have hN : (((2 : ℝ) ^ n) ^ M) ≠ 0 := by positivity
  have hcard : ((Fintype.card (Fin M → Cube n) : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_cube]
  rw [sampleAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp

/-- Sample averages are additive. -/
theorem sampleAvg_add {n M : ℕ} (Φ Ψ : (Fin M → Cube n) → ℝ) :
    sampleAvg (fun ω => Φ ω + Ψ ω) = sampleAvg Φ + sampleAvg Ψ := by
  simp only [sampleAvg, Finset.sum_add_distrib, add_div]

/-- Sample averages commute with finite sums. -/
theorem sampleAvg_finset_sum {n M : ℕ} {ι : Type} (s : Finset ι)
    (Φ : ι → (Fin M → Cube n) → ℝ) :
    sampleAvg (fun ω => ∑ i ∈ s, Φ i ω) = ∑ i ∈ s, sampleAvg (Φ i) := by
  simp only [sampleAvg]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Sample averages commute with division by a constant. -/
theorem sampleAvg_div_const {n M : ℕ} (Φ : (Fin M → Cube n) → ℝ) (c : ℝ) :
    sampleAvg (fun ω => Φ ω / c) = sampleAvg Φ / c := by
  simp only [sampleAvg]
  rw [← Finset.sum_div, div_right_comm]

/-- Sample averages are monotone. -/
theorem sampleAvg_mono {n M : ℕ} {Φ Ψ : (Fin M → Cube n) → ℝ} (h : ∀ ω, Φ ω ≤ Ψ ω) :
    sampleAvg Φ ≤ sampleAvg Ψ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ => h ω)) (by positivity)

/-- **One-sample marginal:** the average of a function of the `t`-th sample is its average over
the cube. -/
theorem sampleAvg_single {n M : ℕ} (t : Fin M) (G : Cube n → ℝ) :
    sampleAvg (fun ω : Fin M → Cube n => G (ω t)) = (∑ x : Cube n, G x) / 2 ^ n := by
  have hN : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have h1 : ∀ ω : Fin M → Cube n, G (ω t) / ((2 : ℝ) ^ n) ^ M =
      ∏ s : Fin M, (if s = t then G (ω s) else 1) / 2 ^ n := by
    intro ω
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.prod_eq_single t]
    · simp
    · intro s hs
      simp [hs]
  rw [sampleAvg, Finset.sum_div]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (s : Fin M) (x : Cube n) => (if s = t then G x else 1) / 2 ^ n)]
  rw [Fintype.prod_eq_single t]
  · simp [Finset.sum_div]
  · intro s hs
    have hx : ∀ x : Cube n, (if s = t then G x else 1) / (2 : ℝ) ^ n = 1 / 2 ^ n :=
      fun x => by rw [ite_eq_right hs]
    simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_cube]
    field_simp

/-- **Two-sample independence:** for distinct sample indices `t ≠ t'`, the average of
`G (ω t) · H (ω t')` factors into the product of the two cube averages. -/
theorem sampleAvg_pair {n M : ℕ} {t t' : Fin M} (htt : t ≠ t') (G H : Cube n → ℝ) :
    sampleAvg (fun ω : Fin M → Cube n => G (ω t) * H (ω t')) =
      ((∑ x : Cube n, G x) / 2 ^ n) * ((∑ x : Cube n, H x) / 2 ^ n) := by
  have hN : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have h1 : ∀ ω : Fin M → Cube n, G (ω t) * H (ω t') / ((2 : ℝ) ^ n) ^ M =
      ∏ s : Fin M, (if s = t then G (ω s) else if s = t' then H (ω s) else 1) / 2 ^ n := by
    intro ω
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.prod_eq_mul t t' htt]
    · simp [htt.symm]
    · intro s hs
      simp [hs.1, hs.2]
  rw [sampleAvg, Finset.sum_div]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (s : Fin M) (x : Cube n) =>
    (if s = t then G x else if s = t' then H x else 1) / 2 ^ n)]
  rw [Fintype.prod_eq_mul t t' htt]
  · simp [htt.symm, Finset.sum_div]
  · intro s hs
    have hx : ∀ x : Cube n,
        (if s = t then G x else if s = t' then H x else 1) / (2 : ℝ) ^ n = 1 / 2 ^ n :=
      fun x => by rw [ite_eq_right hs.1, ite_eq_right hs.2]
    simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_cube]
    field_simp

/-- **Markov's inequality for sample averages:** the fraction of sample sequences on which a
nonnegative quantity exceeds `a > 0` is at most its average divided by `a`. -/
theorem sampleAvg_markov {n M : ℕ} (Φ : (Fin M → Cube n) → ℝ) (hΦ : ∀ ω, 0 ≤ Φ ω) {a : ℝ}
    (ha : 0 < a) :
    sampleAvg (fun ω => if a < Φ ω then (1 : ℝ) else 0) ≤ sampleAvg Φ / a := by
  rw [le_div_iff₀ ha, sampleAvg, sampleAvg, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  have hω := hΦ ω
  split_ifs with h
  · linarith
  · linarith

/-! ## Section 3: Empirical Fourier coefficients and their variance -/

/-- The empirical estimate of `f̂(S)` from the sample sequence `ω`:
`(1/M) ∑_t sgn (f (ω t)) · χ_S(ω t)`. -/
noncomputable def empCoeff {n M : ℕ} (f : Cube n → Bool) (ω : Fin M → Cube n)
    (S : Finset (Fin n)) : ℝ :=
  (∑ t : Fin M, sgn (f (ω t)) * chi S (ω t)) / M

/-- The centred single-sample term `sgn (f x) · χ_S(x) - f̂(S)`. -/
noncomputable def centeredTerm {n : ℕ} (f : Cube n → Bool) (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  sgn (f x) * chi S x - fourierCoeff (signFn f) S

/-- The cube sum of `sgn (f x) · χ_S(x)` is `2^n · f̂(S)`. -/
theorem sum_sgn_mul_chi {n : ℕ} (f : Cube n → Bool) (S : Finset (Fin n)) :
    ∑ x : Cube n, sgn (f x) * chi S x = 2 ^ n * fourierCoeff (signFn f) S := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h : fourierCoeff (signFn f) S = (∑ x : Cube n, sgn (f x) * chi S x) / 2 ^ n := rfl
  rw [h]
  field_simp

/-- The centred term has mean zero. -/
theorem sum_centeredTerm {n : ℕ} (f : Cube n → Bool) (S : Finset (Fin n)) :
    (∑ x : Cube n, centeredTerm f S x) / 2 ^ n = 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [centeredTerm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [card_cube, sum_sgn_mul_chi, sub_self, zero_div]

/-- The centred term has variance `1 - f̂(S)²`. -/
theorem sum_centeredTerm_sq {n : ℕ} (f : Cube n → Bool) (S : Finset (Fin n)) :
    (∑ x : Cube n, centeredTerm f S x * centeredTerm f S x) / 2 ^ n =
      1 - fourierCoeff (signFn f) S ^ 2 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpt : ∀ x : Cube n, centeredTerm f S x * centeredTerm f S x =
      1 - 2 * fourierCoeff (signFn f) S * (sgn (f x) * chi S x) +
        fourierCoeff (signFn f) S ^ 2 := by
    intro x
    have h1 : (sgn (f x) * chi S x) * (sgn (f x) * chi S x) = 1 := by
      rw [mul_mul_mul_comm, sgn_mul_self, chi_mul_self, one_mul]
    simp only [centeredTerm]
    linear_combination h1
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_cube, sum_sgn_mul_chi]
  field_simp
  ring

/-- **Variance of an empirical Fourier coefficient (`sampleAvg_sq_error`):** over `M ≥ 1`
independent uniform samples, `𝔼_ω[(α_S(ω) - f̂(S))²] = (1 - f̂(S)²)/M`. -/
theorem sampleAvg_sq_error {n M : ℕ} (hM : 0 < M) (f : Cube n → Bool) (S : Finset (Fin n)) :
    sampleAvg (fun ω : Fin M → Cube n => (empCoeff f ω S - fourierCoeff (signFn f) S) ^ 2) =
      (1 - fourierCoeff (signFn f) S ^ 2) / M := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hemp : ∀ ω : Fin M → Cube n, (empCoeff f ω S - fourierCoeff (signFn f) S) ^ 2 =
      (∑ t : Fin M, ∑ t' : Fin M, centeredTerm f S (ω t) * centeredTerm f S (ω t')) /
        (M : ℝ) ^ 2 := by
    intro ω
    have h1 : empCoeff f ω S - fourierCoeff (signFn f) S =
        (∑ t : Fin M, centeredTerm f S (ω t)) / M := by
      simp only [empCoeff, centeredTerm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h1, div_pow, sq, Finset.sum_mul_sum]
  have hpair : ∀ t t' : Fin M,
      sampleAvg (fun ω : Fin M → Cube n => centeredTerm f S (ω t) * centeredTerm f S (ω t')) =
        if t = t' then 1 - fourierCoeff (signFn f) S ^ 2 else 0 := by
    intro t t'
    by_cases htt : t = t'
    · subst htt
      rw [ite_eq_left rfl]
      exact (sampleAvg_single t (fun x => centeredTerm f S x * centeredTerm f S x)).trans
        (sum_centeredTerm_sq f S)
    · rw [ite_eq_right htt, sampleAvg_pair htt, sum_centeredTerm, zero_mul]
  simp only [hemp]
  rw [sampleAvg_div_const, sampleAvg_finset_sum]
  simp only [sampleAvg_finset_sum, hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ## Section 4: The low-degree algorithm -/

/-- The number `N_d` of subsets of `Fin n` of size at most `d`: the number of Fourier
coefficients estimated by the degree-`d` low-degree algorithm. -/
def numLowDegree (n d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d)).card

/-- `N_d = ∑_{j ≤ d} C(n, j)`. -/
theorem numLowDegree_eq_sum_choose (n d : ℕ) :
    numLowDegree n d = ∑ j ∈ Finset.range (d + 1), n.choose j := by
  rw [numLowDegree,
    Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hset : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d)).filter
        (fun S => S.card = j) = Finset.powersetCard j Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨by omega, h⟩
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    have hS' : S.card ≤ d := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))

/-- `∑_{j ≤ d} C(n, j) ≤ (n + 1)^d`. -/
theorem sum_range_choose_le_pow (n d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), n.choose j ≤ (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 : n.choose (d + 1) ≤ n ^ (d + 1) := Nat.choose_le_pow n (d + 1)
    have h2 : n ^ (d + 1) ≤ n * (n + 1) ^ d := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) d)
    calc ∑ j ∈ Finset.range (d + 1), n.choose j + n.choose (d + 1)
        ≤ (n + 1) ^ d + n * (n + 1) ^ d := Nat.add_le_add ih (h1.trans h2)
      _ = (n + 1) ^ (d + 1) := by ring

/-- `N_d ≤ (n + 1)^d`. -/
theorem numLowDegree_le_pow (n d : ℕ) : numLowDegree n d ≤ (n + 1) ^ d :=
  (numLowDegree_eq_sum_choose n d).le.trans (sum_range_choose_le_pow n d)

/-- **Low-degree algorithm, expected error (`lmn_expected_error`).** Estimating the `N_d` Fourier
coefficients of degree at most `d` of any Boolean function `f` from `M ≥ 1` uniform samples and
outputting the sign of the resulting polynomial has expected error at most
`N_d/M + ∑_{|S| ≥ d+1} f̂(S)²`. -/
theorem lmn_expected_error {n M : ℕ} (hM : 0 < M) (f : Cube n → Bool) (d : ℕ) :
    sampleAvg (fun ω : Fin M → Cube n =>
        errorRate f (signHyp (lowDegPoly d (empCoeff f ω)))) ≤
      (numLowDegree n d : ℝ) / M + fourierTail f (d + 1) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpt : ∀ ω : Fin M → Cube n, errorRate f (signHyp (lowDegPoly d (empCoeff f ω))) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
        (empCoeff f ω S - fourierCoeff (signFn f) S) ^ 2 + fourierTail f (d + 1) := by
    intro ω
    refine (errorRate_signHyp_le f _).trans (le_of_eq ?_)
    rw [l2_error_lowDegPoly]
    congr 1
    exact Finset.sum_congr rfl (fun S _ => by ring)
  refine (sampleAvg_mono hpt).trans ?_
  rw [sampleAvg_add, sampleAvg_finset_sum, sampleAvg_const]
  simp only [sampleAvg_sq_error hM]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
      (1 - fourierCoeff (signFn f) S ^ 2) / (M : ℝ) ≤ 1 / M := by
    intro S _
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    have := sq_nonneg (fourierCoeff (signFn f) S)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcount : ((((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d)).card : ℕ) : ℝ) *
      (1 / (M : ℝ)) = (numLowDegree n d : ℝ) / M := by
    rw [numLowDegree]
    ring
  rw [hcount] at hsum
  linarith

/-- **Low-degree learning of functions of `k` halfspaces (`kos04_low_degree_learning`).** For a
function `f` of `k` halfspaces on `n` variables, the degree-`d` low-degree algorithm with `M ≥ 1`
uniform samples has expected error at most `(n+1)^d/M + 4k/√(d+1)`. -/
theorem kos04_low_degree_learning {n k M : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) (hM : 0 < M) (d : ℕ) :
    sampleAvg (fun ω : Fin M → Cube n =>
        errorRate f (signHyp (lowDegPoly d (empCoeff f ω)))) ≤
      ((n : ℝ) + 1) ^ d / M + 4 * k / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  refine (lmn_expected_error hM f d).trans ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (numLowDegree n d : ℝ) ≤ ((n : ℝ) + 1) ^ d := by
    exact_mod_cast numLowDegree_le_pow n d
  have h2 := kos04_fourier_tail_concentration hf (Nat.succ_pos d)
  have h3 := div_le_div_of_nonneg_right h1 hMpos.le
  linarith

/-- **Accuracy `ε` (`kos04_low_degree_learning_eps`).** For a function of `k` halfspaces, degree
`d` with `d + 1 ≥ 64k²/ε²` and `M ≥ 2(n+1)^d/ε` samples give expected error at most `ε`. -/
theorem kos04_low_degree_learning_eps {n k M d : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) {ε : ℝ} (hε : 0 < ε)
    (hd : 64 * (k : ℝ) ^ 2 / ε ^ 2 ≤ ((d + 1 : ℕ) : ℝ))
    (hM : 2 * ((n : ℝ) + 1) ^ d / ε ≤ M) :
    sampleAvg (fun ω : Fin M → Cube n =>
        errorRate f (signHyp (lowDegPoly d (empCoeff f ω)))) ≤ ε := by
  have hpow : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hM' : 0 < M := by exact_mod_cast hMpos
  refine (lmn_expected_error hM' f d).trans ?_
  have h1 : (numLowDegree n d : ℝ) ≤ ((n : ℝ) + 1) ^ d := by
    exact_mod_cast numLowDegree_le_pow n d
  have htail : fourierTail f (d + 1) ≤ ε / 2 := by
    refine kos04_fourier_tail_le hf (Nat.succ_pos d) (by positivity) ?_
    have h4 : 16 * (k : ℝ) ^ 2 / (ε / 2) ^ 2 = 64 * (k : ℝ) ^ 2 / ε ^ 2 := by
      field_simp
      ring
    rw [h4]
    exact hd
  have hfirst : (numLowDegree n d : ℝ) / M ≤ ε / 2 := by
    rw [div_le_iff₀ hMpos]
    have h5 : 2 * ((n : ℝ) + 1) ^ d ≤ M * ε := by
      rwa [div_le_iff₀ hε] at hM
    linarith
  linarith

/-- **Confidence version (`kos04_low_degree_learning_pac`).** For a function of `k` halfspaces,
accuracy `ε` and confidence `δ`, degree `d` with `d + 1 ≥ 64k²/(εδ)²` and `M ≥ 2(n+1)^d/(εδ)`
samples suffice: the fraction of sample sequences on which the low-degree hypothesis has error
more than `ε` is at most `δ`. -/
theorem kos04_low_degree_learning_pac {n k M d : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hd : 64 * (k : ℝ) ^ 2 / (ε * δ) ^ 2 ≤ ((d + 1 : ℕ) : ℝ))
    (hM : 2 * ((n : ℝ) + 1) ^ d / (ε * δ) ≤ M) :
    sampleAvg (fun ω : Fin M → Cube n =>
        if ε < errorRate f (signHyp (lowDegPoly d (empCoeff f ω))) then (1 : ℝ) else 0) ≤ δ := by
  have hexp := kos04_low_degree_learning_eps hf (mul_pos hε hδ) hd hM
  have hmark := sampleAvg_markov
    (fun ω : Fin M → Cube n => errorRate f (signHyp (lowDegPoly d (empCoeff f ω))))
    (fun ω => errorRate_nonneg _ _) hε
  refine hmark.trans ?_
  rw [div_le_iff₀ hε]
  linarith

/-! ## Section 5: Polynomials of bounded degree on the cube -/

/-- The space of real polynomials of degree at most `d` on the cube: the span of the characters
`χ_T` with `|T| ≤ d`. -/
def polyDegLE (n d : ℕ) : Submodule ℝ (Cube n → ℝ) :=
  Submodule.span ℝ {q | ∃ T : Finset (Fin n), T.card ≤ d ∧ q = chi T}

/-- A character on a set of size at most `d` has degree at most `d`. -/
theorem chi_mem_polyDegLE {n d : ℕ} {T : Finset (Fin n)} (hT : T.card ≤ d) :
    chi T ∈ polyDegLE n d :=
  Submodule.subset_span ⟨T, hT, rfl⟩

/-- The degree filtration is monotone. -/
theorem polyDegLE_mono {n d e : ℕ} (h : d ≤ e) : polyDegLE n d ≤ polyDegLE n e :=
  Submodule.span_mono (fun _ ⟨T, hT, hq⟩ => ⟨T, hT.trans h, hq⟩)

/-- Constants have degree zero, hence degree at most any `d`. -/
theorem const_mem_polyDegLE {n : ℕ} (c : ℝ) (d : ℕ) : (fun _ : Cube n => c) ∈ polyDegLE n d := by
  have h : (fun _ : Cube n => c) = c • chi (∅ : Finset (Fin n)) := by
    funext x
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (chi_mem_polyDegLE (by simp))

/-- A coordinate sign has degree one. -/
theorem coord_mem_polyDegLE {n : ℕ} (i : Fin n) :
    (fun x : Cube n => sgn (x i)) ∈ polyDegLE n 1 := by
  have h : (fun x : Cube n => sgn (x i)) = chi {i} := by
    funext x
    simp
  rw [h]
  exact chi_mem_polyDegLE (by simp)

/-- The product of two characters is the character of the symmetric difference. -/
theorem chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) : chi S * chi T = chi (symmDiff S T) := by
  funext x
  rw [Pi.mul_apply, chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]

/-- The symmetric difference has at most the sum of the two cardinalities. -/
theorem card_symmDiff_le_add {n : ℕ} (S T : Finset (Fin n)) :
    (symmDiff S T).card ≤ S.card + T.card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le S T)
  intro i hi
  rw [Finset.mem_symmDiff] at hi
  rw [Finset.mem_union]
  rcases hi with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- **Degrees add under multiplication.** -/
theorem mul_mem_polyDegLE {n d e : ℕ} {p q : Cube n → ℝ} (hp : p ∈ polyDegLE n d)
    (hq : q ∈ polyDegLE n e) : p * q ∈ polyDegLE n (d + e) := by
  unfold polyDegLE at hp hq ⊢
  refine Submodule.span_induction₂
    (p := fun x y _ _ =>
      x * y ∈ Submodule.span ℝ {q | ∃ T : Finset (Fin n), T.card ≤ d + e ∧ q = chi T})
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    exact Submodule.subset_span
      ⟨symmDiff S T, (card_symmDiff_le_add S T).trans (Nat.add_le_add hS hT), chi_mul_chi S T⟩
  · intro y _
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ h1 h2
    rw [add_mul]
    exact Submodule.add_mem _ h1 h2
  · intro x y z _ _ _ h1 h2
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro r x y _ _ h1
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r h1
  · intro r x y _ _ h1
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r h1

/-- The `m`-th power of a polynomial of degree at most `d` has degree at most `m · d`. -/
theorem pow_mem_polyDegLE {n d : ℕ} {q : Cube n → ℝ} (hq : q ∈ polyDegLE n d) (m : ℕ) :
    q ^ m ∈ polyDegLE n (m * d) := by
  induction m with
  | zero =>
    have h : (q ^ 0 : Cube n → ℝ) = fun _ => 1 := by
      rw [pow_zero]
      rfl
    rw [h]
    exact const_mem_polyDegLE 1 _
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_polyDegLE ih hq

/-- A product of `|s|` polynomials of degree at most `d` has degree at most `|s| · d`. -/
theorem prod_mem_polyDegLE {n d : ℕ} {ι : Type} (s : Finset ι) (q : ι → Cube n → ℝ)
    (hq : ∀ i ∈ s, q i ∈ polyDegLE n d) : ∏ i ∈ s, q i ∈ polyDegLE n (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (∏ i ∈ (∅ : Finset ι), q i) = fun _ => 1 := by
      rw [Finset.prod_empty]
      rfl
    rw [h]
    exact const_mem_polyDegLE 1 _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact mul_mem_polyDegLE (hq a (Finset.mem_insert_self a s))
      (ih (fun i hi => hq i (Finset.mem_insert_of_mem hi)))

/-- **Orthogonality to high-degree characters:** a polynomial of degree at most `d` has vanishing
Fourier coefficients on all sets of size more than `d`. -/
theorem fourierCoeff_eq_zero_of_mem_polyDegLE {n d : ℕ} {p : Cube n → ℝ}
    (hp : p ∈ polyDegLE n d) {S : Finset (Fin n)} (hS : d < S.card) : fourierCoeff p S = 0 := by
  unfold polyDegLE at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨T, hT, rfl⟩ := hq
    rw [fourierCoeff_chi]
    have hne : S ≠ T := by
      rintro rfl
      omega
    simp [hne]
  | zero => simp [fourierCoeff]
  | add x y _ _ hx hy =>
    show fourierCoeff (fun z => x z + y z) S = 0
    rw [fourierCoeff_add, hx, hy, add_zero]
  | smul a x _ hx =>
    show fourierCoeff (fun z => a * x z) S = 0
    rw [fourierCoeff_smul, hx, mul_zero]

/-! ## Section 6: Polynomial threshold functions and parity -/

/-- `f` has a **polynomial threshold function of degree at most `d`**: there is a real polynomial
`q` of degree at most `d` with `q x > 0` where `f x = true` and `q x < 0` where `f x = false`. -/
def HasPTFDegree {n : ℕ} (f : Cube n → Bool) (d : ℕ) : Prop :=
  ∃ q ∈ polyDegLE n d, ∀ x, (f x = true → 0 < q x) ∧ (f x = false → q x < 0)

/-- A polynomial threshold function of degree `d` is also one of any larger degree. -/
theorem HasPTFDegree.mono {n d e : ℕ} {f : Cube n → Bool} (h : HasPTFDegree f d) (hde : d ≤ e) :
    HasPTFDegree f e := by
  obtain ⟨q, hq, hs⟩ := h
  exact ⟨q, polyDegLE_mono hde hq, hs⟩

/-- Parity is the sign of the degree-`n` polynomial `-χ_{[n]}`. -/
theorem parity_hasPTFDegree (n : ℕ) : HasPTFDegree (parityFn n) n := by
  refine ⟨-chi Finset.univ, Submodule.neg_mem _ (chi_mem_polyDegLE (by simp)), fun x => ?_⟩
  have h := congrFun (signFn_parityFn n) x
  rw [signFn_apply] at h
  constructor
  · intro hx
    rw [hx] at h
    rw [Pi.neg_apply, ← h, sgn_true]
    norm_num
  · intro hx
    rw [hx] at h
    rw [Pi.neg_apply, ← h, sgn_false]
    norm_num

/-- **Parity has no polynomial threshold function of degree below `n`.** -/
theorem parity_ptf_degree_lower {n d : ℕ} (h : HasPTFDegree (parityFn n) d) : n ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq, hsign⟩ := h
  have hcard : d < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hlt
  have h0 := fourierCoeff_eq_zero_of_mem_polyDegLE hq hcard
  have hpos : 0 < ∑ x : Cube n, -(q x * chi Finset.univ x) := by
    refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
    have hx := congrFun (signFn_parityFn n) x
    rw [signFn_apply] at hx
    rw [← hx]
    cases hp : parityFn n x
    · have h1 := (hsign x).2 hp
      rw [sgn_false]
      linarith
    · have h1 := (hsign x).1 hp
      rw [sgn_true]
      linarith
  rw [Finset.sum_neg_distrib] at hpos
  rw [fourierCoeff, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linarith
  · exact absurd h0 (by positivity)

/-- **The threshold degree of parity is exactly `n` (`parity_ptf_degree_iff`).** -/
theorem parity_ptf_degree_iff (n d : ℕ) : HasPTFDegree (parityFn n) d ↔ n ≤ d :=
  ⟨parity_ptf_degree_lower, fun h => (parity_hasPTFDegree n).mono h⟩

/-! ## Section 7: Newman's rational approximation of the sign function -/

/-- Newman's polynomial `P(t) = ∏_{j=0}^{L} (t + 2^j)^ℓ`. -/
noncomputable def newmanP (L ℓ : ℕ) (t : ℝ) : ℝ := ∏ j ∈ Finset.range (L + 1), (t + 2 ^ j) ^ ℓ

/-- The numerator `P(t) - P(-t)` of the rational sign approximant. -/
noncomputable def newmanNum (L ℓ : ℕ) (t : ℝ) : ℝ := newmanP L ℓ t - newmanP L ℓ (-t)

/-- The denominator `P(t) + P(-t)` of the rational sign approximant. -/
noncomputable def newmanDen (L ℓ : ℕ) (t : ℝ) : ℝ := newmanP L ℓ t + newmanP L ℓ (-t)

/-- The `±1`-valued sign of a real number (`1` on positives, `-1` otherwise). -/
noncomputable def pmSign (t : ℝ) : ℝ := if 0 < t then 1 else -1

/-- Newman's polynomial is positive on positive reals. -/
theorem newmanP_pos (L ℓ : ℕ) {t : ℝ} (ht : 0 < t) : 0 < newmanP L ℓ t :=
  Finset.prod_pos (fun j _ => pow_pos (by positivity) ℓ)

/-- **Geometric decay at the reflected point:** if `2^j ≤ t ≤ 2^{j+1}` with `j ≤ L`, then
`|P(-t)| ≤ 3^{-ℓ} · P(t)`. -/
theorem abs_newmanP_neg_le {L ℓ j : ℕ} (hj : j ≤ L) {t : ℝ} (h1 : (2 : ℝ) ^ j ≤ t)
    (h2 : t ≤ 2 ^ (j + 1)) : |newmanP L ℓ (-t)| ≤ (1 / 3) ^ ℓ * newmanP L ℓ t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
  have hjm : j ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have hfac : (1 / 3 : ℝ) ^ ℓ * newmanP L ℓ t = ∏ i ∈ Finset.range (L + 1),
      ((if i = j then (1 / 3 : ℝ) ^ ℓ else 1) * (t + 2 ^ i) ^ ℓ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left hjm, newmanP]
  rw [hfac, newmanP, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow]
  have hi : (0 : ℝ) < 2 ^ i := by positivity
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ ℓ
    rw [abs_le]
    rw [pow_succ] at h2
    constructor <;> linarith
  · rw [ite_eq_right hij, one_mul]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ ℓ
    rw [abs_le]
    constructor <;> linarith

/-- **Newman's sign approximation (`newman_sign_approx`).** If `2^j ≤ |t| ≤ 2^{j+1}` with
`j ≤ L` and `ℓ ≥ 1`, then the denominator `B = P(t) + P(-t)` is positive and the numerator
`A = P(t) - P(-t)` satisfies `|A - sign(t) · B| ≤ 3 · 3^{-ℓ} · B`; that is, the rational function
`A/B` is within `3^{1-ℓ}` of `sign(t)`. -/
theorem newman_sign_approx {L ℓ j : ℕ} (hj : j ≤ L) (hℓ : 1 ≤ ℓ) {t : ℝ}
    (h1 : (2 : ℝ) ^ j ≤ |t|) (h2 : |t| ≤ 2 ^ (j + 1)) :
    0 < newmanDen L ℓ t ∧
      |newmanNum L ℓ t - pmSign t * newmanDen L ℓ t| ≤ 3 * (1 / 3) ^ ℓ * newmanDen L ℓ t := by
  have hδ : (1 / 3 : ℝ) ^ ℓ ≤ 1 / 3 := by
    calc (1 / 3 : ℝ) ^ ℓ ≤ (1 / 3) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ
      _ = 1 / 3 := pow_one _
  have hδ0 : (0 : ℝ) < (1 / 3) ^ ℓ := by positivity
  have habs_pos : 0 < |t| := lt_of_lt_of_le (by positivity) h1
  have core : ∀ s : ℝ, (2 : ℝ) ^ j ≤ s → s ≤ 2 ^ (j + 1) →
      0 < newmanP L ℓ s + newmanP L ℓ (-s) ∧
        2 * |newmanP L ℓ (-s)| ≤ 3 * (1 / 3) ^ ℓ * (newmanP L ℓ s + newmanP L ℓ (-s)) := by
    intro s hs1 hs2
    have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs1
    have hP := newmanP_pos L ℓ hspos
    have hQ : |newmanP L ℓ (-s)| ≤ (1 / 3) ^ ℓ * newmanP L ℓ s := abs_newmanP_neg_le hj hs1 hs2
    have hQle : |newmanP L ℓ (-s)| ≤ (1 / 3) * newmanP L ℓ s :=
      hQ.trans (mul_le_mul_of_nonneg_right hδ hP.le)
    have hQ2 := abs_le.mp hQle
    have hlow : (2 / 3) * newmanP L ℓ s ≤ newmanP L ℓ s + newmanP L ℓ (-s) := by
      linarith [hQ2.1]
    refine ⟨by linarith, ?_⟩
    calc 2 * |newmanP L ℓ (-s)| ≤ 2 * ((1 / 3) ^ ℓ * newmanP L ℓ s) := by linarith
      _ = 3 * (1 / 3) ^ ℓ * ((2 / 3) * newmanP L ℓ s) := by ring
      _ ≤ 3 * (1 / 3) ^ ℓ * (newmanP L ℓ s + newmanP L ℓ (-s)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  rcases lt_or_gt_of_ne (abs_pos.mp habs_pos) with hneg | hpos
  · have habs : |t| = -t := abs_of_neg hneg
    rw [habs] at h1 h2
    obtain ⟨hB, hQ⟩ := core (-t) h1 h2
    rw [neg_neg] at hB hQ
    have hsg : pmSign t = -1 := by rw [pmSign, ite_eq_right (not_lt.mpr hneg.le)]
    rw [newmanDen, newmanNum, hsg]
    refine ⟨by linarith, ?_⟩
    have hre : newmanP L ℓ t - newmanP L ℓ (-t) - -1 * (newmanP L ℓ t + newmanP L ℓ (-t)) =
        2 * newmanP L ℓ t := by ring
    rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have habs : |t| = t := abs_of_pos hpos
    rw [habs] at h1 h2
    obtain ⟨hB, hQ⟩ := core t h1 h2
    have hsg : pmSign t = 1 := by rw [pmSign, ite_eq_left hpos]
    rw [newmanDen, newmanNum, hsg]
    refine ⟨hB, ?_⟩
    have hre : newmanP L ℓ t - newmanP L ℓ (-t) - 1 * (newmanP L ℓ t + newmanP L ℓ (-t)) =
        -(2 * newmanP L ℓ (-t)) := by ring
    rw [hre, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hQ

/-- **Threshold of approximate signs.** Let `σ_i ∈ ℝ` be signs approximated by fractions `A_i/B_i`
with `B_i > 0` and `|A_i - σ_i B_i| ≤ η B_i`, and let `η · ∑_i |u_i| < 1`. Then the polynomial
`∑_i u_i A_i ∏_{l ≠ i} B_l + c ∏_l B_l` has the sign of `∑_i u_i σ_i + c` whenever the latter has
absolute value at least one. -/
theorem ptf_core {k : ℕ} (u : Fin k → ℝ) (c : ℝ) (σ A B : Fin k → ℝ) {η : ℝ}
    (hB : ∀ i, 0 < B i) (hA : ∀ i, |A i - σ i * B i| ≤ η * B i) (hW : η * ∑ i, |u i| < 1) :
    (1 ≤ ∑ i, u i * σ i + c →
        0 < ∑ i, u i * A i * ∏ l ∈ Finset.univ.erase i, B l + c * ∏ l, B l) ∧
      (∑ i, u i * σ i + c ≤ -1 →
        ∑ i, u i * A i * ∏ l ∈ Finset.univ.erase i, B l + c * ∏ l, B l < 0) := by
  have hprodpos : 0 < ∏ l, B l := Finset.prod_pos (fun l _ => hB l)
  have herase : ∀ i, B i * ∏ l ∈ Finset.univ.erase i, B l = ∏ l, B l :=
    fun i => Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)
  have herase_pos : ∀ i, 0 < ∏ l ∈ Finset.univ.erase i, B l :=
    fun i => Finset.prod_pos (fun l _ => hB l)
  have hQE : (∑ i, u i * A i * ∏ l ∈ Finset.univ.erase i, B l + c * ∏ l, B l) -
      (∏ l, B l) * (∑ i, u i * σ i + c) =
        ∑ i, u i * (A i - σ i * B i) * ∏ l ∈ Finset.univ.erase i, B l := by
    have hexp : (∏ l, B l) * (∑ i, u i * σ i + c) =
        ∑ i, u i * (σ i * B i) * ∏ l ∈ Finset.univ.erase i, B l + c * ∏ l, B l := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← herase i]
        ring
      · ring
    rw [hexp, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hbound : |(∑ i, u i * A i * ∏ l ∈ Finset.univ.erase i, B l + c * ∏ l, B l) -
      (∏ l, B l) * (∑ i, u i * σ i + c)| ≤ (η * ∑ i, |u i|) * ∏ l, B l := by
    rw [hQE]
    calc |∑ i, u i * (A i - σ i * B i) * ∏ l ∈ Finset.univ.erase i, B l|
        ≤ ∑ i, |u i * (A i - σ i * B i) * ∏ l ∈ Finset.univ.erase i, B l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |u i| * η * ∏ l, B l := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul, abs_mul, abs_of_pos (herase_pos i)]
          calc |u i| * |A i - σ i * B i| * ∏ l ∈ Finset.univ.erase i, B l
              ≤ |u i| * (η * B i) * ∏ l ∈ Finset.univ.erase i, B l :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hA i) (abs_nonneg _)) (herase_pos i).le
            _ = |u i| * η * (B i * ∏ l ∈ Finset.univ.erase i, B l) := by ring
            _ = |u i| * η * ∏ l, B l := by rw [herase i]
      _ = (η * ∑ i, |u i|) * ∏ l, B l := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
  have hb := abs_le.mp hbound
  have hgap := mul_pos hprodpos (sub_pos.mpr hW)
  constructor
  · intro hI
    have h3 : (∏ l, B l) * 1 ≤ (∏ l, B l) * (∑ i, u i * σ i + c) :=
      mul_le_mul_of_nonneg_left hI hprodpos.le
    nlinarith [hb.1]
  · intro hI
    have h3 : (∏ l, B l) * (∑ i, u i * σ i + c) ≤ (∏ l, B l) * (-1) :=
      mul_le_mul_of_nonneg_left hI hprodpos.le
    nlinarith [hb.2]

/-! ## Section 8: Integer-weight halfspaces and thresholds of halfspaces -/

/-- The integer sign encoding of a bit: `true ↦ -1`, `false ↦ 1`. -/
def sgnZ (b : Bool) : ℤ := if b then -1 else 1

/-- The integer sign casts to the real sign. -/
@[simp] theorem sgnZ_cast (b : Bool) : ((sgnZ b : ℤ) : ℝ) = sgn b := by
  cases b <;> simp [sgnZ]

/-- An integer sign has absolute value one. -/
theorem abs_sgnZ (b : Bool) : |sgnZ b| = 1 := by
  cases b <;> simp [sgnZ]

/-- A halfspace with integer weights `w` and integer threshold `θ`. -/
structure IntHalfspace (n : ℕ) where
  -- The integer weights.
  w : Fin n → ℤ
  -- The integer threshold.
  θ : ℤ

/-- The integer linear form `∑_j w_j · sgnZ (x j)`. -/
def IntHalfspace.form {n : ℕ} (H : IntHalfspace n) (x : Cube n) : ℤ := ∑ j, H.w j * sgnZ (x j)

/-- The Boolean function `x ↦ 1[θ ≤ ∑_j w_j x_j]` of an integer-weight halfspace. -/
def IntHalfspace.eval {n : ℕ} (H : IntHalfspace n) (x : Cube n) : Bool :=
  decide (H.θ ≤ H.form x)

/-- The total weight `∑_j |w_j| + |θ|` of an integer-weight halfspace. -/
def IntHalfspace.weight {n : ℕ} (H : IntHalfspace n) : ℤ := ∑ j, |H.w j| + |H.θ|

/-- The odd integer margin `2 (∑_j w_j x_j - θ) + 1`, positive exactly where the halfspace is
`true`. -/
def IntHalfspace.margin {n : ℕ} (H : IntHalfspace n) (x : Cube n) : ℤ :=
  2 * (H.form x - H.θ) + 1

/-- The margin never vanishes. -/
theorem IntHalfspace.margin_ne_zero {n : ℕ} (H : IntHalfspace n) (x : Cube n) :
    H.margin x ≠ 0 := by
  unfold IntHalfspace.margin
  omega

/-- The halfspace is `true` exactly where the margin is positive. -/
theorem IntHalfspace.eval_eq_true_iff {n : ℕ} (H : IntHalfspace n) (x : Cube n) :
    H.eval x = true ↔ 0 < H.margin x := by
  unfold IntHalfspace.eval IntHalfspace.margin
  rw [decide_eq_true_eq]
  omega

/-- The margin is at most `2 · weight + 1` in absolute value. -/
theorem IntHalfspace.abs_margin_le {n : ℕ} (H : IntHalfspace n) (x : Cube n) :
    |H.margin x| ≤ 2 * H.weight + 1 := by
  have h1 : |H.form x| ≤ ∑ j, |H.w j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
    rw [abs_mul, abs_sgnZ, mul_one]
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp (le_refl |H.θ|)
  rw [IntHalfspace.margin, IntHalfspace.weight, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The real linear form of the cast weights is the cast of the integer form. -/
theorem IntHalfspace.linForm_cast {n : ℕ} (H : IntHalfspace n) (x : Cube n) :
    linForm (fun j => (H.w j : ℝ)) x = ((H.form x : ℤ) : ℝ) := by
  simp only [linForm, IntHalfspace.form]
  push_cast
  simp only [sgnZ_cast]

/-- An integer-weight halfspace is the linear threshold function of its cast weights. -/
theorem IntHalfspace.eval_eq_ltf {n : ℕ} (H : IntHalfspace n) :
    H.eval = ltf (fun j => (H.w j : ℝ)) (H.θ : ℝ) := by
  funext x
  simp only [IntHalfspace.eval, ltf]
  rw [decide_eq_decide, H.linForm_cast]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Integer-weight halfspaces are halfspaces. -/
theorem IntHalfspace.isHalfspace {n : ℕ} (H : IntHalfspace n) : IsHalfspace H.eval := by
  rw [H.eval_eq_ltf]
  exact isHalfspace_ltf _ _

/-- The margin as a real-valued function on the cube. -/
noncomputable def marginR {n : ℕ} (H : IntHalfspace n) : Cube n → ℝ :=
  fun x => ((H.margin x : ℤ) : ℝ)

/-- The real margin is an affine function of the coordinate signs. -/
theorem marginR_eq {n : ℕ} (H : IntHalfspace n) (x : Cube n) :
    marginR H x = 2 * (∑ j, (H.w j : ℝ) * sgn (x j) - (H.θ : ℝ)) + 1 := by
  simp only [marginR, IntHalfspace.margin, IntHalfspace.form]
  push_cast
  simp only [sgnZ_cast]

/-- The real margin has degree at most one. -/
theorem marginR_mem_polyDegLE {n : ℕ} (H : IntHalfspace n) : marginR H ∈ polyDegLE n 1 := by
  have h : marginR H = (∑ j, (2 * (H.w j : ℝ)) • (fun x : Cube n => sgn (x j))) +
      (fun _ => 1 - 2 * (H.θ : ℝ)) := by
    funext x
    rw [marginR_eq]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    have hs : ∑ j, 2 * ((H.w j : ℝ) * sgn (x j)) = ∑ j, 2 * (H.w j : ℝ) * sgn (x j) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]
    ring
  rw [h]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (coord_mem_polyDegLE j)))
    (const_mem_polyDegLE _ 1)

/-- A nonzero integer of absolute value at most `N` lies in a dyadic bracket
`[2^j, 2^{j+1}]` with `j ≤ ⌊log₂ N⌋`. -/
theorem int_dyadic_bracket {z : ℤ} (hz : z ≠ 0) {N : ℕ} (hN : |z| ≤ (N : ℤ)) :
    ∃ j, j ≤ Nat.log 2 N ∧ (2 : ℝ) ^ j ≤ |(z : ℝ)| ∧ |(z : ℝ)| ≤ 2 ^ (j + 1) := by
  have hpos : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hNat : z.natAbs ≤ N := by
    rw [Int.abs_eq_natAbs] at hN
    exact_mod_cast hN
  have hc : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨Nat.log 2 z.natAbs, Nat.log_mono_right hNat, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 hpos
    rw [hc]
    exact_mod_cast h
  · have h := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z.natAbs).le
    rw [hc]
    exact_mod_cast h

/-- Composing Newman's polynomial with a degree-one polynomial gives degree at most
`(L + 1) · ℓ`. -/
theorem newmanP_comp_mem {n : ℕ} (L ℓ : ℕ) {p : Cube n → ℝ} (hp : p ∈ polyDegLE n 1) :
    (fun x => newmanP L ℓ (p x)) ∈ polyDegLE n ((L + 1) * ℓ) := by
  have h : (fun x => newmanP L ℓ (p x)) =
      ∏ j ∈ Finset.range (L + 1), (p + fun _ => (2 : ℝ) ^ j) ^ ℓ := by
    funext x
    simp [newmanP, Finset.prod_apply]
  rw [h]
  have hfac : ∀ j ∈ Finset.range (L + 1), (p + fun _ => (2 : ℝ) ^ j) ^ ℓ ∈ polyDegLE n ℓ := by
    intro j _
    have h1 := pow_mem_polyDegLE
      (Submodule.add_mem _ hp (const_mem_polyDegLE ((2 : ℝ) ^ j) 1)) ℓ
    rwa [Nat.mul_one] at h1
  have h2 := prod_mem_polyDegLE (Finset.range (L + 1))
    (fun j => (p + fun _ => (2 : ℝ) ^ j) ^ ℓ) hfac
  rwa [Finset.card_range] at h2

/-- The numerator `A(p(x))` of the sign approximant of a margin, as a function on the cube. -/
noncomputable def numFn {n : ℕ} (L ℓ : ℕ) (H : IntHalfspace n) : Cube n → ℝ :=
  fun x => newmanNum L ℓ (marginR H x)

/-- The denominator `B(p(x))` of the sign approximant of a margin, as a function on the cube. -/
noncomputable def denFn {n : ℕ} (L ℓ : ℕ) (H : IntHalfspace n) : Cube n → ℝ :=
  fun x => newmanDen L ℓ (marginR H x)

/-- The numerator function has degree at most `(L + 1) · ℓ`. -/
theorem numFn_mem_polyDegLE {n : ℕ} (L ℓ : ℕ) (H : IntHalfspace n) :
    numFn L ℓ H ∈ polyDegLE n ((L + 1) * ℓ) := by
  have h : numFn L ℓ H = (fun x => newmanP L ℓ (marginR H x)) -
      (fun x => newmanP L ℓ ((-marginR H) x)) := by
    funext x
    rfl
  rw [h]
  exact Submodule.sub_mem _ (newmanP_comp_mem L ℓ (marginR_mem_polyDegLE H))
    (newmanP_comp_mem L ℓ (Submodule.neg_mem _ (marginR_mem_polyDegLE H)))

/-- The denominator function has degree at most `(L + 1) · ℓ`. -/
theorem denFn_mem_polyDegLE {n : ℕ} (L ℓ : ℕ) (H : IntHalfspace n) :
    denFn L ℓ H ∈ polyDegLE n ((L + 1) * ℓ) := by
  have h : denFn L ℓ H = (fun x => newmanP L ℓ (marginR H x)) +
      (fun x => newmanP L ℓ ((-marginR H) x)) := by
    funext x
    rfl
  rw [h]
  exact Submodule.add_mem _ (newmanP_comp_mem L ℓ (marginR_mem_polyDegLE H))
    (newmanP_comp_mem L ℓ (Submodule.neg_mem _ (marginR_mem_polyDegLE H)))

/-- A threshold gate with integer top weights `u` and threshold `t` over `k` integer-weight
halfspaces: `x ↦ 1[t ≤ ∑_i u_i · sgnZ (h_i x)]`. With `u_i = -1` and `t = k` this is the
intersection of the `h_i`. -/
def intThresholdOfHalfspaces {n k : ℕ} (u : Fin k → ℤ) (t : ℤ) (H : Fin k → IntHalfspace n) :
    Cube n → Bool :=
  fun x => decide (t ≤ ∑ i, u i * sgnZ ((H i).eval x))

/-- A threshold of `k` integer-weight halfspaces is a function of `k` halfspaces. -/
theorem isFunctionOfHalfspaces_intThreshold {n k : ℕ} (u : Fin k → ℤ) (t : ℤ)
    (H : Fin k → IntHalfspace n) : IsFunctionOfHalfspaces k (intThresholdOfHalfspaces u t H) :=
  ⟨fun y => decide (t ≤ ∑ i, u i * sgnZ (y i)), fun i => (H i).eval,
    fun i => (H i).isHalfspace, fun _ => rfl⟩

/-- The polynomial threshold function for a threshold of halfspaces:
`∑_i (-2 u_i) A_i ∏_{l ≠ i} B_l + (1 - 2t) ∏_l B_l`. -/
noncomputable def thresholdPTF {n k : ℕ} (L ℓ : ℕ) (u : Fin k → ℤ) (t : ℤ)
    (H : Fin k → IntHalfspace n) : Cube n → ℝ :=
  fun x => ∑ i, (-2 * (u i : ℝ)) * numFn L ℓ (H i) x *
      ∏ l ∈ Finset.univ.erase i, denFn L ℓ (H l) x +
    (1 - 2 * (t : ℝ)) * ∏ l, denFn L ℓ (H l) x

/-- The threshold polynomial has degree at most `k · (L + 1) · ℓ`. -/
theorem thresholdPTF_mem_polyDegLE {n k : ℕ} (L ℓ : ℕ) (u : Fin k → ℤ) (t : ℤ)
    (H : Fin k → IntHalfspace n) :
    thresholdPTF L ℓ u t H ∈ polyDegLE n (k * ((L + 1) * ℓ)) := by
  have h : thresholdPTF L ℓ u t H =
      (∑ i, (-2 * (u i : ℝ)) •
        (numFn L ℓ (H i) * ∏ l ∈ Finset.univ.erase i, denFn L ℓ (H l))) +
      (1 - 2 * (t : ℝ)) • ∏ l, denFn L ℓ (H l) := by
    funext x
    simp only [thresholdPTF, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      Finset.prod_apply, smul_eq_mul, mul_assoc]
  rw [h]
  have hall : (∏ l, denFn L ℓ (H l)) ∈ polyDegLE n (k * ((L + 1) * ℓ)) := by
    have h1 := prod_mem_polyDegLE (Finset.univ : Finset (Fin k)) (fun l => denFn L ℓ (H l))
      (fun l _ => denFn_mem_polyDegLE L ℓ (H l))
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  refine Submodule.add_mem _ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ hall)
  have hk : 1 ≤ k := i.pos
  have h1 := prod_mem_polyDegLE (Finset.univ.erase i) (fun l => denFn L ℓ (H l))
    (fun l _ => denFn_mem_polyDegLE L ℓ (H l))
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
  have h2 := mul_mem_polyDegLE (numFn_mem_polyDegLE L ℓ (H i)) h1
  refine polyDegLE_mono (le_of_eq ?_) h2
  have h3 : (L + 1) * ℓ + (k - 1) * ((L + 1) * ℓ) = (k - 1 + 1) * ((L + 1) * ℓ) := by ring
  rw [h3, Nat.sub_add_cancel hk]

/-- The real sign of a halfspace value is the negated `±1` sign of its margin. -/
theorem sgn_eval_eq {n : ℕ} (H : IntHalfspace n) (x : Cube n) :
    sgn (H.eval x) = -pmSign (marginR H x) := by
  have hiff := H.eval_eq_true_iff x
  by_cases hpos : 0 < H.margin x
  · have hR : (0 : ℝ) < marginR H x := by
      unfold marginR
      exact_mod_cast hpos
    rw [hiff.mpr hpos, sgn_true, pmSign, ite_eq_left hR]
  · have hR : ¬ (0 : ℝ) < marginR H x := by
      unfold marginR
      exact_mod_cast hpos
    have hfalse : H.eval x = false := by
      cases he : H.eval x
      · rfl
      · exact absurd (hiff.mp he) hpos
    rw [hfalse, sgn_false, pmSign, ite_eq_right hR, neg_neg]

/-- **Polynomial threshold functions for thresholds of halfspaces
(`kos04_threshold_of_halfspaces_ptf`).** Let `h_1, …, h_k` be integer-weight halfspaces on `n`
variables whose margins satisfy `2 · weight(h_i) + 1 ≤ N`, and let the top gate have integer
weights `u` and threshold `t`. If `ℓ ≥ 1` and `6 ∑_i |u_i| < 3^ℓ`, then
`x ↦ 1[t ≤ ∑_i u_i · sgnZ (h_i x)]` has a polynomial threshold function of degree at most
`k · (⌊log₂ N⌋ + 1) · ℓ`. -/
theorem kos04_threshold_of_halfspaces_ptf {n k : ℕ} (u : Fin k → ℤ) (t : ℤ)
    (H : Fin k → IntHalfspace n) {N ℓ : ℕ} (hN : ∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ))
    (hℓ : 1 ≤ ℓ) (hW : 6 * ∑ i, |u i| < (3 : ℤ) ^ ℓ) :
    HasPTFDegree (intThresholdOfHalfspaces u t H) (k * ((Nat.log 2 N + 1) * ℓ)) := by
  refine ⟨thresholdPTF (Nat.log 2 N) ℓ u t H, thresholdPTF_mem_polyDegLE _ _ _ _ _, fun x => ?_⟩
  have hpoint : ∀ i, 0 < denFn (Nat.log 2 N) ℓ (H i) x ∧
      |numFn (Nat.log 2 N) ℓ (H i) x -
        pmSign (marginR (H i) x) * denFn (Nat.log 2 N) ℓ (H i) x| ≤
          3 * (1 / 3) ^ ℓ * denFn (Nat.log 2 N) ℓ (H i) x := by
    intro i
    obtain ⟨j, hj, hj1, hj2⟩ := int_dyadic_bracket ((H i).margin_ne_zero x)
      (((H i).abs_margin_le x).trans (hN i))
    exact newman_sign_approx hj hℓ hj1 hj2
  have hW' : 3 * (1 / 3 : ℝ) ^ ℓ * ∑ i, |(-2 * (u i : ℝ))| < 1 := by
    have hcast : (6 : ℝ) * ∑ i, |(u i : ℝ)| < (3 : ℝ) ^ ℓ := by exact_mod_cast hW
    have habs : ∑ i, |(-2 * (u i : ℝ))| = 2 * ∑ i, |(u i : ℝ)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : (0 : ℝ) < 3 ^ ℓ := by positivity
    rw [habs, one_div_pow]
    have hre : 3 * (1 / (3 : ℝ) ^ ℓ) * (2 * ∑ i, |(u i : ℝ)|) =
        (6 * ∑ i, |(u i : ℝ)|) / 3 ^ ℓ := by
      field_simp
      ring
    rw [hre, div_lt_one h3]
    exact hcast
  have hcore := ptf_core (fun i => -2 * (u i : ℝ)) (1 - 2 * (t : ℝ))
    (fun i => pmSign (marginR (H i) x)) (fun i => numFn (Nat.log 2 N) ℓ (H i) x)
    (fun i => denFn (Nat.log 2 N) ℓ (H i) x) (fun i => (hpoint i).1) (fun i => (hpoint i).2) hW'
  have hI : ∑ i, -2 * (u i : ℝ) * pmSign (marginR (H i) x) + (1 - 2 * (t : ℝ)) =
      ((2 * (∑ i, u i * sgnZ ((H i).eval x) - t) + 1 : ℤ) : ℝ) := by
    push_cast
    have hs : ∑ i, (u i : ℝ) * sgn ((H i).eval x) =
        ∑ i, (u i : ℝ) * -pmSign (marginR (H i) x) :=
      Finset.sum_congr rfl (fun i _ => by rw [sgn_eval_eq])
    have hs2 : ∑ i, -2 * (u i : ℝ) * pmSign (marginR (H i) x) =
        2 * ∑ i, (u i : ℝ) * -pmSign (marginR (H i) x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp only [sgnZ_cast]
    rw [hs, hs2]
    ring
  rw [hI] at hcore
  constructor
  · intro hx
    have ht : t ≤ ∑ i, u i * sgnZ ((H i).eval x) := by
      simpa [intThresholdOfHalfspaces] using hx
    have h1 : (1 : ℤ) ≤ 2 * (∑ i, u i * sgnZ ((H i).eval x) - t) + 1 := by omega
    exact hcore.1 (by exact_mod_cast h1)
  · intro hx
    have ht : ¬ t ≤ ∑ i, u i * sgnZ ((H i).eval x) := by
      simpa [intThresholdOfHalfspaces] using hx
    have h1 : 2 * (∑ i, u i * sgnZ ((H i).eval x) - t) + 1 ≤ (-1 : ℤ) := by omega
    exact hcore.2 (by exact_mod_cast h1)

/-- The intersection of integer-weight halfspaces is the threshold gate with top weights `-1`
and threshold `k`. -/
theorem halfspaceIntersection_eq_intThreshold {n k : ℕ} (H : Fin k → IntHalfspace n) :
    halfspaceIntersection (fun i => (H i).eval) =
      intThresholdOfHalfspaces (fun _ => -1) (k : ℤ) H := by
  funext x
  simp only [halfspaceIntersection, intThresholdOfHalfspaces]
  rw [decide_eq_decide]
  have hk : ∑ _i : Fin k, (1 : ℤ) = k := by simp
  have hle : ∀ i, (-1 : ℤ) * sgnZ ((H i).eval x) ≤ 1 := by
    intro i
    cases (H i).eval x <;> simp [sgnZ]
  constructor
  · intro h
    have hall : ∀ i, (-1 : ℤ) * sgnZ ((H i).eval x) = 1 := by
      intro i
      rw [h i]
      simp [sgnZ]
    rw [Finset.sum_congr rfl (fun i _ => hall i), hk]
  · intro h i
    by_contra hi
    have hfalse : (H i).eval x = false := by
      cases he : (H i).eval x
      · rfl
      · exact absurd he hi
    have hi' : (-1 : ℤ) * sgnZ ((H i).eval x) < 1 := by
      rw [hfalse]
      simp [sgnZ]
    have hlt : ∑ i, (-1 : ℤ) * sgnZ ((H i).eval x) < ∑ _i : Fin k, (1 : ℤ) :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, hi'⟩
    rw [hk] at hlt
    exact absurd h (not_le.mpr hlt)

/-- **Polynomial threshold degree of intersections of halfspaces
(`kos04_intersection_ptf_degree`).** The intersection of `k` integer-weight halfspaces whose
margins satisfy `2 · weight(h_i) + 1 ≤ N` has a polynomial threshold function of degree at most
`k · (⌊log₂ N⌋ + 1) · (⌊log₃ (6k)⌋ + 1) = O(k · log k · log N)`. -/
theorem kos04_intersection_ptf_degree {n k : ℕ} (H : Fin k → IntHalfspace n) {N : ℕ}
    (hN : ∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ)) :
    HasPTFDegree (halfspaceIntersection (fun i => (H i).eval))
      (k * ((Nat.log 2 N + 1) * (Nat.log 3 (6 * k) + 1))) := by
  rw [halfspaceIntersection_eq_intThreshold]
  refine kos04_threshold_of_halfspaces_ptf (fun _ => -1) (k : ℤ) H hN (Nat.succ_pos _) ?_
  have h1 : 6 * k < 3 ^ (Nat.log 3 (6 * k) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (6 * k)
  have hsum : ∑ _i : Fin k, |(-1 : ℤ)| = k := by simp
  rw [hsum]
  exact_mod_cast h1

/-- The weight of an integer halfspace with all weights and the threshold bounded by `W` is at
most `(n + 1) · W`. -/
theorem IntHalfspace.weight_le {n : ℕ} (H : IntHalfspace n) {W : ℤ} (hw : ∀ j, |H.w j| ≤ W)
    (hθ : |H.θ| ≤ W) : H.weight ≤ ((n : ℤ) + 1) * W := by
  have hsum : ∑ j, |H.w j| ≤ ∑ _j : Fin n, W := Finset.sum_le_sum (fun j _ => hw j)
  have hconst : ∑ _j : Fin n, W = (n : ℤ) * W := by simp
  rw [hconst] at hsum
  rw [IntHalfspace.weight]
  linarith

/-- **Intersections of halfspaces with weights bounded by `W`
(`kos04_intersection_ptf_degree_of_weight_le`).** If all weights and thresholds of the `k`
integer-weight halfspaces on `n` variables are at most `W` in absolute value, their intersection
has polynomial threshold degree at most
`k · (⌊log₂ (2(n+1)W + 1)⌋ + 1) · (⌊log₃ (6k)⌋ + 1)`, which is `O(k · log k · log n)` for
polynomially bounded `W`. -/
theorem kos04_intersection_ptf_degree_of_weight_le {n k : ℕ} (H : Fin k → IntHalfspace n)
    {W : ℕ} (hw : ∀ i j, |(H i).w j| ≤ (W : ℤ)) (hθ : ∀ i, |(H i).θ| ≤ (W : ℤ)) :
    HasPTFDegree (halfspaceIntersection (fun i => (H i).eval))
      (k * ((Nat.log 2 (2 * ((n + 1) * W) + 1) + 1) * (Nat.log 3 (6 * k) + 1))) := by
  refine kos04_intersection_ptf_degree H (fun i => ?_)
  have h := (H i).weight_le (hw i) (hθ i)
  push_cast
  linarith

/-- **Parity is not a small threshold of halfspaces
(`parity_not_threshold_of_few_halfspaces`).** If `PARITY_n` equals a threshold gate with integer
top weights `u` (with `6 ∑|u_i| < 3^ℓ`, `ℓ ≥ 1`) over `k` integer-weight halfspaces with margins
at most `N`, then `n ≤ k · (⌊log₂ N⌋ + 1) · ℓ`. -/
theorem parity_not_threshold_of_few_halfspaces {n k : ℕ} (u : Fin k → ℤ) (t : ℤ)
    (H : Fin k → IntHalfspace n) {N ℓ : ℕ} (hN : ∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ))
    (hℓ : 1 ≤ ℓ) (hW : 6 * ∑ i, |u i| < (3 : ℤ) ^ ℓ)
    (hpar : parityFn n = intThresholdOfHalfspaces u t H) :
    n ≤ k * ((Nat.log 2 N + 1) * ℓ) := by
  refine parity_ptf_degree_lower ?_
  rw [hpar]
  exact kos04_threshold_of_halfspaces_ptf u t H hN hℓ hW

/-- **Parity is not an intersection of few halfspaces
(`parity_not_intersection_of_few_halfspaces`).** If `PARITY_n` is the intersection of `k`
integer-weight halfspaces with margins at most `N`, then
`n ≤ k · (⌊log₂ N⌋ + 1) · (⌊log₃ (6k)⌋ + 1)`. -/
theorem parity_not_intersection_of_few_halfspaces {n k : ℕ} (H : Fin k → IntHalfspace n)
    {N : ℕ} (hN : ∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ))
    (hpar : parityFn n = halfspaceIntersection (fun i => (H i).eval)) :
    n ≤ k * ((Nat.log 2 N + 1) * (Nat.log 3 (6 * k) + 1)) := by
  refine parity_ptf_degree_lower ?_
  rw [hpar]
  exact kos04_intersection_ptf_degree H hN

end PNP.KOS04HalfspaceLearningAndPTFTheorem
