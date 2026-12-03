/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Fourier Analysis, Noise Sensitivity, and Peres's Theorem for Halfspaces

This module develops the analytic core of Klivans, O'Donnell, and Servedio, *Learning
intersections and thresholds of halfspaces* (J. Comput. System Sci. 68(4):808–840, 2004): the
Fourier expansion on the Boolean cube, noise sensitivity, and the `O(√ε)` noise-sensitivity bound
for linear threshold functions due to Peres.

1. **Fourier expansion on the cube (`Section 1`–`Section 2`):** the cube is `Cube n = Fin n → Bool`
   with the sign encoding `sgn true = -1`, `sgn false = 1`. The characters are
   `chi S x = ∏_{i ∈ S} sgn (x i)` for `S : Finset (Fin n)`, and `fourierCoeff f S = 𝔼_x[f x · χ_S x]`.
   The module proves both orthogonality relations (`sum_chi_mul_chi`, `sum_chi_mul_chi_dual`),
   Fourier inversion (`fourier_inversion`), Plancherel with a shift (`shift_correlation`,
   `plancherel`), and Parseval (`parseval`, `parseval_signFn`: `∑_S f̂(S)² = 1` for Boolean `f`).
2. **Noise sensitivity (`Section 3`):** `noiseSens ε f` is the probability that `f x ≠ f y` when
   `x` is uniform and `y` flips every coordinate of `x` independently with probability `ε`, written
   as an explicit finite sum against the product weights `noiseWeight ε`. The module proves the
   exact spectral formula `noiseSens_eq_fourier_sum`:
   `NS_ε(f) = (1/2) ∑_S (1 - (1 - 2ε)^{|S|}) f̂(S)²`, monotonicity in `ε ∈ [0, 1/2]`
   (`noiseSens_mono`), and subadditivity under arbitrary Boolean combining functions
   (`noiseSens_comp_le_sum`): `NS_ε(g(h_1, …, h_k)) ≤ ∑_i NS_ε(h_i)`.
3. **Peres's theorem (`Section 4`–`Section 6`):** for every halfspace `h` (a monotone Boolean
   function of a real linear form `∑_i w_i · sgn (x i)`, covering strict and non-strict thresholds
   with arbitrary real weights and threshold) and every `0 ≤ ε ≤ 1/2`,
   `peres_halfspace_noise_sensitivity` proves `NS_ε(h) ≤ √(2ε)`, hence `NS_ε(h) ≤ 2 √ε`.

## Proof outline of Peres's theorem

The proof is the block-symmetrization argument, carried out with finite sums only.

* At noise rate `1/m`, the noise vector is distributed as the indicator of one block of a uniformly
  random map `b : Fin n → Fin m` of the coordinates into `m` blocks
  (`sum_noiseWeight_inv_mul`).
* For a fixed block map, flipping block `j` negates the block sum `a_j(x) = ∑_{b i = j} w_i x_i`
  and fixes the other block sums. Monotonicity of the threshold gives the pointwise identity
  `1[h x ≠ h x^{⊕j}] = (1/2) · sign(a_j(x)) · (sgn(h x^{⊕j}) - sgn(h x))`
  (`disagree_blockFlip_eq`), and after re-indexing, the total number of disagreements over all
  blocks equals `-∑_x sgn(h x) · ∑_j sign(a_j(x))` (`sum_disagree_blockFlip`).
* The signs `sign(a_j)` of distinct blocks are orthogonal over the cube
  (`sum_blockSign_mul_blockSign`), so Cauchy–Schwarz bounds the total by `2^n √m`
  (`sum_sum_disagree_blockFlip_le`). Averaging over block maps yields `NS_{1/m}(h) ≤ 1/√m`
  (`noiseSens_inv_le`).
* For general `ε ∈ (0, 1/2]` take `m = ⌊1/ε⌋` and use monotonicity of `NS_ε` in `ε`.

The Cauchy–Schwarz step replaces the central-binomial estimate of the classical presentation and
gives the explicit constant `√2`; no Gaussian approximation is used.

## References

- Adam R. Klivans, Ryan O'Donnell, and Rocco A. Servedio, *Learning intersections and thresholds of
  halfspaces*, J. Comput. System Sci. 68(4):808–840, 2004, `doi:10.1016/j.jcss.2003.11.002`.
- Yuval Peres, *Noise stability of weighted majority*, 2004 (`arXiv:math/0412377`).
- Itai Benjamini, Gil Kalai, and Oded Schramm, *Noise sensitivity of Boolean functions and
  applications to percolation*, Publ. Math. IHÉS 90:5–43, 1999.
-/

namespace PNP.KOS04PeresHalfspaceNoiseCore

open scoped BigOperators
open Finset

/-! ## Section 1: The Boolean cube, signs, flips, and characters -/

/-- The Boolean cube `{false, true}^n`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- The sign encoding of a bit: `true ↦ -1`, `false ↦ 1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- `sgn true = -1`. -/
@[simp] theorem sgn_true : sgn true = -1 := rfl

/-- `sgn false = 1`. -/
@[simp] theorem sgn_false : sgn false = 1 := rfl

/-- A sign squares to one. -/
@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp

/-- A sign squares to one (power form). -/
@[simp] theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp

/-- The sign encoding turns exclusive-or into multiplication. -/
theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp

/-- The sign encoding turns Boolean negation into numeric negation. -/
theorem sgn_not (a : Bool) : sgn (!a) = -sgn a := by
  cases a <;> simp

/-- A sign has absolute value one. -/
theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp

/-- The disagreement indicator of two bits in terms of their signs. -/
theorem ite_eq_zero_one (a b : Bool) :
    (if a = b then (0 : ℝ) else 1) = (1 - sgn a * sgn b) / 2 := by
  cases a <;> cases b <;> norm_num

/-- Flip the coordinates of `x` marked by `e` (coordinatewise exclusive-or). -/
def flip {n : ℕ} (x e : Cube n) : Cube n := fun i => xor (x i) (e i)

/-- Coordinates of a flipped point. -/
@[simp] theorem flip_apply {n : ℕ} (x e : Cube n) (i : Fin n) : flip x e i = xor (x i) (e i) := rfl

/-- Flipping twice by the same pattern is the identity. -/
@[simp] theorem flip_flip {n : ℕ} (x e : Cube n) : flip (flip x e) e = x := by
  funext i
  simp [flip]

/-- Flipping by a fixed pattern is an involution of the cube. -/
theorem flip_involutive {n : ℕ} (e : Cube n) : Function.Involutive (fun x : Cube n => flip x e) :=
  fun x => flip_flip x e

/-- Re-indexing a sum over the cube along a flip. -/
theorem sum_flip {n : ℕ} (e : Cube n) (G : Cube n → ℝ) :
    ∑ x : Cube n, G (flip x e) = ∑ x : Cube n, G x :=
  Fintype.sum_bijective _ (flip_involutive e).bijective _ _ (fun _ => rfl)

/-- The cube has `2^n` points (as a real number). -/
theorem card_cube (n : ℕ) : ((Fintype.card (Cube n) : ℕ) : ℝ) = 2 ^ n := by
  simp [Cube]

/-- A sum over the cube of a product of coordinate factors is the product of the coordinate
sums. -/
theorem sum_cube_prod {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ x : Cube n, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

/-- The character `χ_S(x) = ∏_{i ∈ S} sgn (x i)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ S, sgn (x i)

/-- The empty character is constantly one. -/
@[simp] theorem chi_empty {n : ℕ} (x : Cube n) : chi ∅ x = 1 := by
  simp [chi]

/-- A character as a product over all coordinates. -/
theorem chi_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x = ∏ i, if i ∈ S then sgn (x i) else 1 := by
  rw [chi, Finset.prod_ite_mem, Finset.univ_inter]

/-- Characters are multiplicative along flips. -/
theorem chi_flip {n : ℕ} (S : Finset (Fin n)) (x e : Cube n) :
    chi S (flip x e) = chi S x * chi S e := by
  simp only [chi, flip_apply, sgn_xor, Finset.prod_mul_distrib]

/-- A character squares to one. -/
@[simp] theorem chi_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x * chi S x = 1 := by
  rw [chi, ← Finset.prod_mul_distrib]
  simp

/-- A character squares to one (power form). -/
@[simp] theorem chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x ^ 2 = 1 := by
  rw [sq, chi_mul_self]

/-- The singleton character is the coordinate sign. -/
@[simp] theorem chi_singleton {n : ℕ} (i : Fin n) (x : Cube n) : chi {i} x = sgn (x i) := by
  simp [chi]

/-- **Orthogonality of characters over the cube:** `∑_x χ_S(x) χ_T(x) = 2^n · 1[S = T]`. -/
theorem sum_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ x : Cube n, chi S x * chi T x =
      ∏ i, ((if i ∈ S then sgn (x i) else 1) * (if i ∈ T then sgn (x i) else 1)) := by
    intro x
    rw [chi_eq_prod_univ, chi_eq_prod_univ, Finset.prod_mul_distrib]
  simp only [h1]
  rw [sum_cube_prod (fun i b => (if i ∈ S then sgn b else 1) * (if i ∈ T then sgn b else 1))]
  split_ifs with hST
  · subst hST
    have : ∀ i : Fin n, ((if i ∈ S then sgn true else 1) * (if i ∈ S then sgn true else 1) +
        (if i ∈ S then sgn false else 1) * (if i ∈ S then sgn false else 1) : ℝ) = 2 := by
      intro i
      split_ifs <;> norm_num
    have hprod : ∏ i : Fin n, ((if i ∈ S then sgn true else 1) * (if i ∈ S then sgn true else 1) +
        (if i ∈ S then sgn false else 1) * (if i ∈ S then sgn false else 1) : ℝ) = 2 ^ n := by
      rw [Finset.prod_congr rfl (fun i _ => this i)]
      simp
    exact hprod
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hcon
      push Not at hcon
      exact hST (Finset.ext hcon)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all

/-- **Dual orthogonality:** `∑_S χ_S(x) χ_S(y) = 2^n · 1[x = y]`. -/
theorem sum_chi_mul_chi_dual {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, sgn (x i) * sgn (y i) := by
    intro S
    rw [chi, chi, Finset.prod_mul_distrib]
  simp only [h1]
  have h2 := Finset.prod_one_add (f := fun i : Fin n => sgn (x i) * sgn (y i)) Finset.univ
  rw [Finset.powerset_univ] at h2
  rw [← h2]
  split_ifs with hxy
  · subst hxy
    simp only [sgn_mul_self]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon
      push Not at hcon
      exact hxy (funext hcon)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    revert hi
    cases x i <;> cases y i <;> simp

/-! ## Section 2: Fourier coefficients, inversion, Plancherel, and Parseval -/

/-- The Fourier coefficient `f̂(S) = 𝔼_x[f(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, f x * chi S x) / 2 ^ n

/-- **Fourier inversion:** `f(x) = ∑_S f̂(S) χ_S(x)`. -/
theorem fourier_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have key : ∑ S : Finset (Fin n), (∑ y : Cube n, f y * chi S y) * chi S x = 2 ^ n * f x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y : Cube n, ∑ S : Finset (Fin n), f y * chi S y * chi S x =
        f y * (if y = x then (2 : ℝ) ^ n else 0) := by
      intro y
      rw [← sum_chi_mul_chi_dual y x, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun S _ => by ring)
    simp only [this, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp [mul_comm]
  have : ∑ S : Finset (Fin n), fourierCoeff f S * chi S x =
      (∑ S : Finset (Fin n), (∑ y : Cube n, f y * chi S y) * chi S x) / 2 ^ n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun S _ => by rw [fourierCoeff]; ring)
  rw [this, key]
  field_simp

/-- **Plancherel with a shift:** `𝔼_x[f(x) g(x ⊕ e)] = ∑_S f̂(S) ĝ(S) χ_S(e)`. -/
theorem shift_correlation {n : ℕ} (f g : Cube n → ℝ) (e : Cube n) :
    (∑ x : Cube n, f x * g (flip x e)) / 2 ^ n =
      ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S * chi S e := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h1 : ∀ x : Cube n, f x * g (flip x e) =
      ∑ S : Finset (Fin n), fourierCoeff g S * chi S e * (f x * chi S x) := by
    intro x
    rw [fourier_inversion g (flip x e), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [chi_flip]
    ring
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [← Finset.mul_sum]
  simp only [fourierCoeff]
  field_simp

/-- **Plancherel:** `𝔼_x[f(x) g(x)] = ∑_S f̂(S) ĝ(S)`. -/
theorem plancherel {n : ℕ} (f g : Cube n → ℝ) :
    (∑ x : Cube n, f x * g x) / 2 ^ n =
      ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  have h := shift_correlation f g (fun _ => false)
  have hflip : ∀ x : Cube n, flip x (fun _ => false) = x := by
    intro x
    funext i
    simp [flip]
  have hchi : ∀ S : Finset (Fin n), chi S (fun _ => false : Cube n) = 1 := by
    intro S
    simp [chi]
  simpa [hflip, hchi] using h

/-- **Parseval:** `∑_S f̂(S)² = 𝔼_x[f(x)²]`. -/
theorem parseval {n : ℕ} (f : Cube n → ℝ) :
    ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = (∑ x : Cube n, f x ^ 2) / 2 ^ n := by
  have h := plancherel f f
  simp only [← sq] at h
  exact h.symm

/-- The `±1`-valued version of a Boolean function. -/
def signFn {n : ℕ} (f : Cube n → Bool) : Cube n → ℝ := fun x => sgn (f x)

/-- Unfolding `signFn`. -/
@[simp] theorem signFn_apply {n : ℕ} (f : Cube n → Bool) (x : Cube n) : signFn f x = sgn (f x) := rfl

/-- **Boolean Parseval:** `∑_S f̂(S)² = 1` for every Boolean function `f`. -/
theorem parseval_signFn {n : ℕ} (f : Cube n → Bool) :
    ∑ S : Finset (Fin n), fourierCoeff (signFn f) S ^ 2 = 1 := by
  rw [parseval]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [signFn_apply, sgn_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [card_cube]
  field_simp

/-- Fourier coefficients are linear: addition. -/
theorem fourierCoeff_add {n : ℕ} (f g : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  simp only [fourierCoeff, add_mul, Finset.sum_add_distrib, add_div]

/-- Fourier coefficients are linear: scalar multiplication. -/
theorem fourierCoeff_smul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  simp only [fourierCoeff, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- The Fourier coefficients of a character: `χ̂_T(S) = 1[S = T]`. -/
theorem fourierCoeff_chi {n : ℕ} (T S : Finset (Fin n)) :
    fourierCoeff (chi T) S = if S = T then 1 else 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [fourierCoeff, sum_chi_mul_chi]
  by_cases h : S = T
  · subst h
    simp
  · have h' : ¬ T = S := fun hTS => h hTS.symm
    simp [h, h']

/-- A Fourier coefficient of a Boolean function has absolute value at most one. -/
theorem fourierCoeff_signFn_sq_le_one {n : ℕ} (f : Cube n → Bool) (S : Finset (Fin n)) :
    fourierCoeff (signFn f) S ^ 2 ≤ 1 := by
  rw [← parseval_signFn f]
  exact Finset.single_le_sum (f := fun T => fourierCoeff (signFn f) T ^ 2)
    (fun T _ => sq_nonneg _) (Finset.mem_univ S)

/-! ## Section 3: Noise weights, noise stability, and noise sensitivity -/

/-- The probability of the flip pattern `e` when every coordinate flips independently with
probability `ε`. -/
def noiseWeight {n : ℕ} (ε : ℝ) (e : Cube n) : ℝ := ∏ i, if e i then ε else 1 - ε

/-- Noise weights are nonnegative for `ε ∈ [0, 1]`. -/
theorem noiseWeight_nonneg {n : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (e : Cube n) :
    0 ≤ noiseWeight ε e := by
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs
  · exact h0
  · linarith

/-- The noise operator scales the character `χ_S` by `(1 - 2ε)^{|S|}`. -/
theorem sum_noiseWeight_mul_chi {n : ℕ} (ε : ℝ) (S : Finset (Fin n)) :
    ∑ e : Cube n, noiseWeight ε e * chi S e = (1 - 2 * ε) ^ S.card := by
  have h1 : ∀ e : Cube n, noiseWeight ε e * chi S e =
      ∏ i, ((if e i then ε else 1 - ε) * (if i ∈ S then sgn (e i) else 1)) := by
    intro e
    rw [noiseWeight, chi_eq_prod_univ, Finset.prod_mul_distrib]
  simp only [h1]
  rw [sum_cube_prod (fun i b => (if b then ε else 1 - ε) * (if i ∈ S then sgn b else 1))]
  have h2 : ∀ i : Fin n, ((if true then ε else 1 - ε) * (if i ∈ S then sgn true else 1) +
      (if false then ε else 1 - ε) * (if i ∈ S then sgn false else 1) : ℝ) =
      if i ∈ S then 1 - 2 * ε else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, sgn_true, sgn_false, Bool.false_eq_true, ite_false]
      ring
    · simp only [hi, ite_true, Bool.false_eq_true, ite_false]
      ring
  have h3 : ∏ i : Fin n, ((if true then ε else 1 - ε) * (if i ∈ S then sgn true else 1) +
      (if false then ε else 1 - ε) * (if i ∈ S then sgn false else 1) : ℝ) =
      (1 - 2 * ε) ^ S.card := by
    rw [Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  exact h3

/-- The noise weights form a probability distribution. -/
theorem sum_noiseWeight {n : ℕ} (ε : ℝ) : ∑ e : Cube n, noiseWeight ε e = 1 := by
  have h := sum_noiseWeight_mul_chi (n := n) ε ∅
  simpa using h

/-- Noise stability: the expectation of `sgn (f x) · sgn (f y)` for a uniform `x` and an
`ε`-noisy copy `y` of `x`. -/
noncomputable def noiseStab {n : ℕ} (ε : ℝ) (f : Cube n → Bool) : ℝ :=
  (∑ x : Cube n, ∑ e : Cube n, noiseWeight ε e * (sgn (f x) * sgn (f (flip x e)))) / 2 ^ n

/-- Noise sensitivity `NS_ε(f)`: the probability that `f x ≠ f y` for a uniform `x` and an
`ε`-noisy copy `y` of `x` (every coordinate flipped independently with probability `ε`). -/
noncomputable def noiseSens {n : ℕ} (ε : ℝ) (f : Cube n → Bool) : ℝ :=
  (∑ x : Cube n, ∑ e : Cube n, noiseWeight ε e * (if f x = f (flip x e) then 0 else 1)) / 2 ^ n

/-- Noise sensitivity is nonnegative for `ε ∈ [0, 1]`. -/
theorem noiseSens_nonneg {n : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (f : Cube n → Bool) :
    0 ≤ noiseSens ε f := by
  refine div_nonneg (Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun e _ => ?_))) (by positivity)
  refine mul_nonneg (noiseWeight_nonneg h0 h1 e) ?_
  split_ifs <;> norm_num

/-- `NS_ε(f) = (1 - Stab_{1-2ε}(f)) / 2`. -/
theorem noiseSens_eq_one_sub_noiseStab {n : ℕ} (ε : ℝ) (f : Cube n → Bool) :
    noiseSens ε f = (1 - noiseStab ε f) / 2 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hs := sum_noiseWeight (n := n) ε
  have h1 : ∀ x : Cube n,
      ∑ e : Cube n, noiseWeight ε e * (if f x = f (flip x e) then (0 : ℝ) else 1) =
        (1 - ∑ e : Cube n, noiseWeight ε e * (sgn (f x) * sgn (f (flip x e)))) / 2 := by
    intro x
    have h3 : ∑ e : Cube n, noiseWeight ε e * (if f x = f (flip x e) then (0 : ℝ) else 1) =
        ∑ e : Cube n,
          (noiseWeight ε e - noiseWeight ε e * (sgn (f x) * sgn (f (flip x e)))) / 2 :=
      Finset.sum_congr rfl (fun e _ => by rw [ite_eq_zero_one]; ring)
    rw [h3, ← Finset.sum_div, Finset.sum_sub_distrib, hs]
  rw [noiseSens, noiseStab]
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [card_cube]
  field_simp

/-- **Spectral formula for noise stability:** `Stab(f) = ∑_S (1 - 2ε)^{|S|} f̂(S)²`. -/
theorem noiseStab_eq_fourier_sum {n : ℕ} (ε : ℝ) (f : Cube n → Bool) :
    noiseStab ε f =
      ∑ S : Finset (Fin n), (1 - 2 * ε) ^ S.card * fourierCoeff (signFn f) S ^ 2 := by
  have h1 : (∑ x : Cube n, ∑ e : Cube n, noiseWeight ε e * (sgn (f x) * sgn (f (flip x e)))) /
      2 ^ n = ∑ e : Cube n,
        noiseWeight ε e * ((∑ x : Cube n, signFn f x * signFn f (flip x e)) / 2 ^ n) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc]
    rfl
  rw [noiseStab, h1]
  simp only [shift_correlation, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [← sum_noiseWeight_mul_chi ε S, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

/-- **Spectral formula for noise sensitivity (`noiseSens_eq_fourier_sum`):**
`NS_ε(f) = (1/2) ∑_S (1 - (1 - 2ε)^{|S|}) f̂(S)²`. -/
theorem noiseSens_eq_fourier_sum {n : ℕ} (ε : ℝ) (f : Cube n → Bool) :
    noiseSens ε f = (1 / 2) *
      ∑ S : Finset (Fin n), (1 - (1 - 2 * ε) ^ S.card) * fourierCoeff (signFn f) S ^ 2 := by
  rw [noiseSens_eq_one_sub_noiseStab, noiseStab_eq_fourier_sum]
  have hp := parseval_signFn f
  have h1 : ∑ S : Finset (Fin n), (1 - (1 - 2 * ε) ^ S.card) * fourierCoeff (signFn f) S ^ 2 =
      ∑ S : Finset (Fin n), fourierCoeff (signFn f) S ^ 2 -
        ∑ S : Finset (Fin n), (1 - 2 * ε) ^ S.card * fourierCoeff (signFn f) S ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  rw [h1, hp]
  ring

/-- Noise sensitivity vanishes at noise rate zero. -/
theorem noiseSens_zero {n : ℕ} (f : Cube n → Bool) : noiseSens 0 f = 0 := by
  rw [noiseSens_eq_fourier_sum]
  simp

/-- **Monotonicity of noise sensitivity:** `NS_ε(f) ≤ NS_{ε'}(f)` for `ε ≤ ε' ≤ 1/2`. -/
theorem noiseSens_mono {n : ℕ} {ε ε' : ℝ} (h : ε ≤ ε') (h' : ε' ≤ 1 / 2)
    (f : Cube n → Bool) : noiseSens ε f ≤ noiseSens ε' f := by
  rw [noiseSens_eq_fourier_sum, noiseSens_eq_fourier_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun S _ => ?_)) (by norm_num)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h3 : (1 - 2 * ε') ^ S.card ≤ (1 - 2 * ε) ^ S.card :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith

/-- The disagreement indicator is a real number in `[0, 1]`: nonnegativity. -/
theorem disagree_nonneg (a b : Bool) : (0 : ℝ) ≤ if a = b then 0 else 1 := by
  split_ifs <;> norm_num

/-- If a combined function disagrees on two points, one of its components disagrees. -/
theorem disagree_comp_le_sum {α : Type} {k : ℕ} (g : (Fin k → Bool) → Bool) (h : Fin k → α → Bool)
    (x y : α) :
    (if g (fun i => h i x) = g (fun i => h i y) then (0 : ℝ) else 1) ≤
      ∑ i, if h i x = h i y then (0 : ℝ) else 1 := by
  by_cases hg : g (fun i => h i x) = g (fun i => h i y)
  · rw [ite_eq_left hg]
    exact Finset.sum_nonneg (fun i _ => disagree_nonneg _ _)
  · rw [ite_eq_right hg]
    obtain ⟨i, hi⟩ : ∃ i, h i x ≠ h i y := by
      by_contra hcon
      push Not at hcon
      exact hg (congrArg g (funext hcon))
    calc (1 : ℝ) = if h i x = h i y then (0 : ℝ) else 1 := by rw [ite_eq_right hi]
      _ ≤ ∑ i, if h i x = h i y then (0 : ℝ) else 1 :=
        Finset.single_le_sum (f := fun i => if h i x = h i y then (0 : ℝ) else 1)
          (fun i _ => disagree_nonneg _ _) (Finset.mem_univ i)

/-- **Subadditivity of noise sensitivity (`noiseSens_comp_le_sum`):** for every combining function
`g : {0,1}^k → {0,1}` and Boolean functions `h_1, …, h_k`,
`NS_ε(g(h_1, …, h_k)) ≤ ∑_i NS_ε(h_i)`. -/
theorem noiseSens_comp_le_sum {n k : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (g : (Fin k → Bool) → Bool) (h : Fin k → Cube n → Bool) :
    noiseSens ε (fun x => g (fun i => h i x)) ≤ ∑ i, noiseSens ε (h i) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  simp only [noiseSens]
  rw [← Finset.sum_div]
  rw [div_le_div_iff_of_pos_right h2]
  have hR : ∑ i, ∑ x : Cube n, ∑ e : Cube n,
      noiseWeight ε e * (if h i x = h i (flip x e) then (0 : ℝ) else 1) =
        ∑ x : Cube n, ∑ e : Cube n,
          noiseWeight ε e * ∑ i, (if h i x = h i (flip x e) then (0 : ℝ) else 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.mul_sum]
  rw [hR]
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun e _ => ?_))
  exact mul_le_mul_of_nonneg_left (disagree_comp_le_sum g h x (flip x e))
    (noiseWeight_nonneg h0 h1 e)

/-! ## Section 4: Halfspaces, block maps, and block sums -/

/-- The real linear form `∑_i w_i · sgn (x i)` on the cube. -/
def linForm {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, w i * sgn (x i)

/-- A **halfspace** (linear threshold function): a monotone Boolean function of a real linear
form. Non-strict thresholds `θ ≤ ∑ w_i x_i`, strict thresholds `θ < ∑ w_i x_i`, and their negations
are all of this shape, with arbitrary real weights and threshold. -/
def IsHalfspace {n : ℕ} (h : Cube n → Bool) : Prop :=
  ∃ (w : Fin n → ℝ) (τ : ℝ → Bool), Monotone τ ∧ ∀ x, h x = τ (linForm w x)

/-- The non-strict linear threshold function `x ↦ 1[θ ≤ ∑_i w_i · sgn (x i)]`. -/
noncomputable def ltf {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) : Cube n → Bool :=
  fun x => decide (θ ≤ linForm w x)

/-- The strict linear threshold function `x ↦ 1[θ < ∑_i w_i · sgn (x i)]`. -/
noncomputable def ltfStrict {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) : Cube n → Bool :=
  fun x => decide (θ < linForm w x)

/-- Non-strict linear threshold functions are halfspaces. -/
theorem isHalfspace_ltf {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) : IsHalfspace (ltf w θ) := by
  refine ⟨w, fun t => decide (θ ≤ t), ?_, fun x => rfl⟩
  intro a b hab
  by_cases ha : θ ≤ a
  · have hb : θ ≤ b := ha.trans hab
    simp [ha, hb]
  · simp [ha]

/-- Strict linear threshold functions are halfspaces. -/
theorem isHalfspace_ltfStrict {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) : IsHalfspace (ltfStrict w θ) := by
  refine ⟨w, fun t => decide (θ < t), ?_, fun x => rfl⟩
  intro a b hab
  by_cases ha : θ < a
  · have hb : θ < b := lt_of_lt_of_le ha hab
    simp [ha, hb]
  · simp [ha]

/-- The linear form of the negated weights. -/
theorem linForm_neg {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    linForm (fun i => -w i) x = -linForm w x := by
  simp [linForm, Finset.sum_neg_distrib]

/-- Halfspaces are closed under Boolean negation. -/
theorem IsHalfspace.not {n : ℕ} {h : Cube n → Bool} (hh : IsHalfspace h) :
    IsHalfspace (fun x => !h x) := by
  obtain ⟨w, τ, hτ, hw⟩ := hh
  refine ⟨fun i => -w i, fun t => !τ (-t), ?_, fun x => ?_⟩
  · intro a b hab
    have hle : τ (-b) ≤ τ (-a) := hτ (neg_le_neg hab)
    show (!τ (-a)) ≤ (!τ (-b))
    generalize τ (-a) = p at hle ⊢
    generalize τ (-b) = q at hle ⊢
    cases p <;> cases q <;> simp_all
  · simp only [linForm_neg, neg_neg, hw]

/-- Constant functions are halfspaces. -/
theorem isHalfspace_const {n : ℕ} (c : Bool) : IsHalfspace (fun _ : Cube n => c) :=
  ⟨fun _ => 0, fun _ => c, fun _ _ _ => le_refl _, fun _ => rfl⟩

/-- The indicator pattern of block `j` under the block map `b : Fin n → Fin m`. -/
def blockInd {n m : ℕ} (b : Fin n → Fin m) (j : Fin m) : Cube n := fun i => decide (b i = j)

/-- The part of the linear form supported on block `j`. -/
def blockSum {n m : ℕ} (w : Fin n → ℝ) (b : Fin n → Fin m) (j : Fin m) (x : Cube n) : ℝ :=
  ∑ i, if b i = j then w i * sgn (x i) else 0

/-- Flipping block `j` subtracts twice the block sum from the linear form. -/
theorem linForm_blockFlip {n m : ℕ} (w : Fin n → ℝ) (b : Fin n → Fin m) (j : Fin m)
    (x : Cube n) :
    linForm w (flip x (blockInd b j)) = linForm w x - 2 * blockSum w b j x := by
  simp only [linForm, blockSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : b i = j
  · simp only [flip_apply, blockInd, hi, decide_true, Bool.xor_true, sgn_not, ite_true]
    ring
  · simp [flip, blockInd, hi]

/-- Flipping block `j` negates the sum of block `j`. -/
theorem blockSum_blockFlip_self {n m : ℕ} (w : Fin n → ℝ) (b : Fin n → Fin m) (j : Fin m)
    (x : Cube n) :
    blockSum w b j (flip x (blockInd b j)) = -blockSum w b j x := by
  simp only [blockSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : b i = j
  · simp [flip, blockInd, hi, sgn_not]
  · simp [hi]

/-- Flipping block `j` does not change the sum of a different block `j'`. -/
theorem blockSum_blockFlip_ne {n m : ℕ} (w : Fin n → ℝ) (b : Fin n → Fin m) {j j' : Fin m}
    (hne : j' ≠ j) (x : Cube n) :
    blockSum w b j' (flip x (blockInd b j)) = blockSum w b j' x := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : b i = j'
  · simp [flip, blockInd, hi, hne]
  · simp [hi]

/-- The square of a real sign is at most one. -/
theorem sign_sq_le_one (r : ℝ) : Real.sign r ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- **Pointwise disagreement identity.** For a monotone threshold `τ` of a linear form, flipping
block `j` changes the value exactly when
`(1/2) · sign(a_j(x)) · (sgn(h x^{⊕j}) - sgn(h x)) = 1`, where `a_j` is the block sum. -/
theorem disagree_blockFlip_eq {n m : ℕ} {w : Fin n → ℝ} {τ : ℝ → Bool} (hτ : Monotone τ)
    (b : Fin n → Fin m) (j : Fin m) (x : Cube n) :
    (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1) =
      (1 / 2) * (Real.sign (blockSum w b j x) *
        sgn (τ (linForm w (flip x (blockInd b j))))) -
      (1 / 2) * (Real.sign (blockSum w b j x) * sgn (τ (linForm w x))) := by
  rw [linForm_blockFlip]
  generalize blockSum w b j x = a
  generalize linForm w x = L
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg]
    have hle : τ L ≤ τ (L - 2 * a) := hτ (by linarith)
    generalize τ L = p at hle ⊢
    generalize τ (L - 2 * a) = q at hle ⊢
    cases p <;> cases q <;> first | exact absurd hle (by decide) | norm_num
  · subst hzero
    simp
  · rw [Real.sign_of_pos hpos]
    have hle : τ (L - 2 * a) ≤ τ L := hτ (by linarith)
    generalize τ L = p at hle ⊢
    generalize τ (L - 2 * a) = q at hle ⊢
    cases p <;> cases q <;> first | exact absurd hle (by decide) | norm_num

/-- **Disagreement count for one block.** Summing the pointwise identity over the cube and
re-indexing along the block flip gives
`∑_x 1[h x ≠ h x^{⊕j}] = -∑_x sign(a_j(x)) · sgn(h x)`. -/
theorem sum_disagree_blockFlip {n m : ℕ} {w : Fin n → ℝ} {τ : ℝ → Bool} (hτ : Monotone τ)
    (b : Fin n → Fin m) (j : Fin m) :
    ∑ x : Cube n,
        (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1) =
      -∑ x : Cube n, Real.sign (blockSum w b j x) * sgn (τ (linForm w x)) := by
  simp only [disagree_blockFlip_eq hτ]
  have h1 : ∑ x : Cube n,
      Real.sign (blockSum w b j x) * sgn (τ (linForm w (flip x (blockInd b j)))) =
        -∑ x : Cube n, Real.sign (blockSum w b j x) * sgn (τ (linForm w x)) := by
    rw [← sum_flip (blockInd b j) (fun x =>
      Real.sign (blockSum w b j x) * sgn (τ (linForm w (flip x (blockInd b j)))))]
    simp only [flip_flip, blockSum_blockFlip_self, Real.sign_neg, neg_mul,
      Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  ring

/-- **Orthogonality of block signs:** the signs of two distinct block sums are uncorrelated over
the cube. -/
theorem sum_blockSign_mul_blockSign {n m : ℕ} (w : Fin n → ℝ) (b : Fin n → Fin m) {j j' : Fin m}
    (hne : j ≠ j') :
    ∑ x : Cube n, Real.sign (blockSum w b j x) * Real.sign (blockSum w b j' x) = 0 := by
  have h := sum_flip (blockInd b j)
    (fun x => Real.sign (blockSum w b j x) * Real.sign (blockSum w b j' x))
  simp only [blockSum_blockFlip_self, blockSum_blockFlip_ne w b hne.symm, Real.sign_neg, neg_mul,
    Finset.sum_neg_distrib] at h
  linarith

/-- **Block-flip disagreement bound.** For a fixed block map into `m` blocks, the total number of
pairs (point, block) at which a halfspace changes value under the block flip is at most
`2^n · √m`. -/
theorem sum_sum_disagree_blockFlip_le {n m : ℕ} {w : Fin n → ℝ} {τ : ℝ → Bool} (hτ : Monotone τ)
    (b : Fin n → Fin m) :
    ∑ j : Fin m, ∑ x : Cube n,
        (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1) ≤
      2 ^ n * Real.sqrt m := by
  have h1 : ∑ j : Fin m, ∑ x : Cube n,
      (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1) =
        -∑ x : Cube n, sgn (τ (linForm w x)) * ∑ j : Fin m, Real.sign (blockSum w b j x) := by
    simp only [sum_disagree_blockFlip hτ, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl (fun x _ => ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hCS : (∑ x : Cube n, sgn (τ (linForm w x)) * ∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2 ≤
      (∑ x : Cube n, sgn (τ (linForm w x)) ^ 2) *
        ∑ x : Cube n, (∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsq : ∑ x : Cube n, sgn (τ (linForm w x)) ^ 2 = 2 ^ n := by
    simp only [sgn_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_cube n
  have hT2 : ∑ x : Cube n, (∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2 ≤ (m : ℝ) * 2 ^ n := by
    have hexp : ∀ x : Cube n, (∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2 =
        ∑ j : Fin m, ∑ j' : Fin m,
          Real.sign (blockSum w b j x) * Real.sign (blockSum w b j' x) := by
      intro x
      rw [sq, Finset.sum_mul_sum]
    simp only [hexp]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ x : Cube n, ∑ j' : Fin m,
            Real.sign (blockSum w b j x) * Real.sign (blockSum w b j' x)
        = ∑ j : Fin m, ∑ j' : Fin m, ∑ x : Cube n,
            Real.sign (blockSum w b j x) * Real.sign (blockSum w b j' x) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ j : Fin m, ∑ x : Cube n,
            Real.sign (blockSum w b j x) * Real.sign (blockSum w b j x) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_eq_single j]
          · intro j' _ hj'
            exact sum_blockSign_mul_blockSign w b (Ne.symm hj')
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ ≤ ∑ _j : Fin m, (2 : ℝ) ^ n := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          calc ∑ x : Cube n, Real.sign (blockSum w b j x) * Real.sign (blockSum w b j x)
              ≤ ∑ _x : Cube n, (1 : ℝ) :=
                Finset.sum_le_sum (fun x _ => by rw [← sq]; exact sign_sq_le_one _)
            _ = 2 ^ n := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                exact card_cube n
      _ = (m : ℝ) * 2 ^ n := by simp
  have hfin : (∑ x : Cube n, sgn (τ (linForm w x)) * ∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2 ≤
      (2 ^ n * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [hsq] at hCS
    calc (∑ x : Cube n, sgn (τ (linForm w x)) * ∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2
        ≤ 2 ^ n * ∑ x : Cube n, (∑ j : Fin m, Real.sign (blockSum w b j x)) ^ 2 := hCS
      _ ≤ 2 ^ n * ((m : ℝ) * 2 ^ n) := mul_le_mul_of_nonneg_left hT2 (by positivity)
      _ = (2 ^ n) ^ 2 * (m : ℝ) := by ring
  rw [h1]
  have habs := abs_le_of_sq_le_sq' hfin (by positivity)
  linarith [habs.1]

/-! ## Section 5: The noise distribution at rate `1/m` as a random block -/

/-- The number of block maps whose block `j` has indicator pattern `e` is
`∏_i (if e i then 1 else m - 1)`. -/
theorem sum_blockInd_eq {n m : ℕ} (j : Fin m) (e : Cube n) :
    ∑ b : Fin n → Fin m, (if blockInd b j = e then (1 : ℝ) else 0) =
      ∏ i : Fin n, if e i then (1 : ℝ) else (m : ℝ) - 1 := by
  have h1 : ∀ b : Fin n → Fin m, (if blockInd b j = e then (1 : ℝ) else 0) =
      ∏ i : Fin n, if decide (b i = j) = e i then (1 : ℝ) else 0 := by
    intro b
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, true_imp_iff]
    exact if_congr funext_iff rfl rfl
  simp only [h1]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : Fin m) => if decide (c = j) = e i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases e i
  · have h2 : ∀ c : Fin m, (if decide (c = j) = false then (1 : ℝ) else 0) =
        1 - (if c = j then 1 else 0) := by
      intro c
      by_cases hc : c = j <;> simp [hc]
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
  · simp

/-- **Random-block representation of the noise distribution.** At noise rate `1/m`, averaging any
function of the flip pattern against the noise weights equals averaging it over the indicator of
block `j` of a uniformly random block map `b : Fin n → Fin m`. -/
theorem sum_noiseWeight_inv_mul {n m : ℕ} (hm : 0 < m) (j : Fin m) (G : Cube n → ℝ) :
    ∑ e : Cube n, noiseWeight (1 / (m : ℝ)) e * G e =
      (∑ b : Fin n → Fin m, G (blockInd b j)) / (m : ℝ) ^ n := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : ∀ e : Cube n, noiseWeight (1 / (m : ℝ)) e =
      (∑ b : Fin n → Fin m, (if blockInd b j = e then (1 : ℝ) else 0)) / (m : ℝ) ^ n := by
    intro e
    rw [sum_blockInd_eq, noiseWeight, eq_div_iff (pow_ne_zero n hm')]
    have hpow : (m : ℝ) ^ n = ∏ _i : Fin n, (m : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs
    · field_simp
    · field_simp
  have h2 : ∑ b : Fin n → Fin m, G (blockInd b j) =
      ∑ e : Cube n, (∑ b : Fin n → Fin m, (if blockInd b j = e then (1 : ℝ) else 0)) * G e := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (blockInd b j)]
    simp
  rw [h2, Finset.sum_div]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [h1]
  ring

/-! ## Section 6: Peres's theorem -/

/-- **Peres's bound at noise rate `1/m`:** every halfspace `h` satisfies
`NS_{1/m}(h) ≤ 1/√m`. -/
theorem noiseSens_inv_le {n m : ℕ} (hm : 0 < m) {h : Cube n → Bool} (hh : IsHalfspace h) :
    noiseSens (1 / (m : ℝ)) h ≤ 1 / Real.sqrt m := by
  obtain ⟨w, τ, hτ, hw⟩ := hh
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hj : ∀ j : Fin m, noiseSens (1 / (m : ℝ)) h =
      (∑ b : Fin n → Fin m, ∑ x : Cube n,
        (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1)) /
          (m : ℝ) ^ n / 2 ^ n := by
    intro j
    rw [noiseSens]
    congr 1
    simp only [hw]
    have hx : ∀ x : Cube n, ∑ e : Cube n, noiseWeight (1 / (m : ℝ)) e *
        (if τ (linForm w x) = τ (linForm w (flip x e)) then (0 : ℝ) else 1) =
          (∑ b : Fin n → Fin m,
            (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1)) /
              (m : ℝ) ^ n :=
      fun x => sum_noiseWeight_inv_mul hm j
        (fun e => if τ (linForm w x) = τ (linForm w (flip x e)) then (0 : ℝ) else 1)
    simp only [hx]
    rw [← Finset.sum_div, Finset.sum_comm]
  have hsum : (m : ℝ) * noiseSens (1 / (m : ℝ)) h =
      (∑ b : Fin n → Fin m, ∑ j : Fin m, ∑ x : Cube n,
        (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1)) /
          (m : ℝ) ^ n / 2 ^ n := by
    have hconst : (m : ℝ) * noiseSens (1 / (m : ℝ)) h =
        ∑ _j : Fin m, noiseSens (1 / (m : ℝ)) h := by simp
    rw [hconst, Finset.sum_congr rfl (fun j _ => hj j), ← Finset.sum_div, ← Finset.sum_div,
      Finset.sum_comm]
  have hbound : ∑ b : Fin n → Fin m, ∑ j : Fin m, ∑ x : Cube n,
      (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1) ≤
        (m : ℝ) ^ n * (2 ^ n * Real.sqrt m) := by
    calc ∑ b : Fin n → Fin m, ∑ j : Fin m, ∑ x : Cube n,
          (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1)
        ≤ ∑ _b : Fin n → Fin m, (2 ^ n * Real.sqrt m) :=
          Finset.sum_le_sum (fun b _ => sum_sum_disagree_blockFlip_le hτ b)
      _ = (m : ℝ) ^ n * (2 ^ n * Real.sqrt m) := by simp
  have hle : (m : ℝ) * noiseSens (1 / (m : ℝ)) h ≤ Real.sqrt m := by
    rw [hsum, div_div, div_le_iff₀ (by positivity)]
    calc ∑ b : Fin n → Fin m, ∑ j : Fin m, ∑ x : Cube n,
          (if τ (linForm w x) = τ (linForm w (flip x (blockInd b j))) then (0 : ℝ) else 1)
        ≤ (m : ℝ) ^ n * (2 ^ n * Real.sqrt m) := hbound
      _ = Real.sqrt m * ((m : ℝ) ^ n * 2 ^ n) := by ring
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm'.le
  rw [le_div_iff₀ hspos]
  refine le_of_mul_le_mul_left ?_ hspos
  have hre : Real.sqrt m * (noiseSens (1 / (m : ℝ)) h * Real.sqrt m) =
      (Real.sqrt m * Real.sqrt m) * noiseSens (1 / (m : ℝ)) h := by ring
  rw [hre, hs]
  linarith

/-- **Peres's theorem (`peres_halfspace_noise_sensitivity`).** For every halfspace `h` on `n`
variables (arbitrary real weights and threshold) and every noise rate `0 ≤ ε ≤ 1/2`,
`NS_ε(h) ≤ √(2ε)`. The bound does not depend on `n`. -/
theorem peres_halfspace_noise_sensitivity {n : ℕ} {h : Cube n → Bool} (hh : IsHalfspace h)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : noiseSens ε h ≤ Real.sqrt (2 * ε) := by
  rcases h0.eq_or_lt with h0' | hpos
  · rw [← h0', noiseSens_zero]
    exact Real.sqrt_nonneg _
  · have hinv : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hpos]
      linarith
    have hm2 : 2 ≤ ⌊1 / ε⌋₊ := Nat.le_floor (by exact_mod_cast hinv)
    have hmle : ((⌊1 / ε⌋₊ : ℕ) : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    have hmlt : 1 / ε < ((⌊1 / ε⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    generalize ⌊1 / ε⌋₊ = m at hm2 hmle hmlt
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hmpos : (0 : ℝ) < m := by linarith
    have hεm : ε ≤ 1 / (m : ℝ) := by
      rw [le_div_iff₀ hmpos]
      have h3 := mul_le_mul_of_nonneg_left hmle hpos.le
      rw [mul_one_div_cancel hpos.ne'] at h3
      exact h3
    have hm_half : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2'
    have hm_ge : (2 * ε)⁻¹ ≤ (m : ℝ) := by
      have h4 : (2 * ε)⁻¹ = (1 / ε) / 2 := by
        field_simp
      rw [h4]
      linarith
    calc noiseSens ε h ≤ noiseSens (1 / (m : ℝ)) h := noiseSens_mono hεm hm_half h
      _ ≤ 1 / Real.sqrt m := noiseSens_inv_le (by omega) hh
      _ ≤ Real.sqrt (2 * ε) := by
        rw [one_div, ← Real.sqrt_inv]
        apply Real.sqrt_le_sqrt
        rw [inv_le_comm₀ hmpos (by positivity)]
        exact hm_ge

/-- **Peres's theorem, `2√ε` form:** `NS_ε(h) ≤ 2 √ε` for every halfspace `h` and
`0 ≤ ε ≤ 1/2`. -/
theorem peres_halfspace_noise_sensitivity_two_sqrt {n : ℕ} {h : Cube n → Bool}
    (hh : IsHalfspace h) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    noiseSens ε h ≤ 2 * Real.sqrt ε := by
  refine (peres_halfspace_noise_sensitivity hh h0 h1).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]
  linarith

/-- **Peres's theorem for explicit linear threshold functions:** for all real weights `w`, every
real threshold `θ`, and `0 ≤ ε ≤ 1/2`, `NS_ε(x ↦ 1[θ ≤ ∑ w_i x_i]) ≤ √(2ε)`. -/
theorem peres_ltf_noise_sensitivity {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 2) : noiseSens ε (ltf w θ) ≤ Real.sqrt (2 * ε) :=
  peres_halfspace_noise_sensitivity (isHalfspace_ltf w θ) h0 h1

end PNP.KOS04PeresHalfspaceNoiseCore
