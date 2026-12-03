/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS04PeresHalfspaceNoiseCore
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Central

/-!
# Noise Sensitivity, Fourier Tails, and Influence for Functions of `k` Halfspaces

This module derives the structural consequences of Peres's theorem used by Klivans, O'Donnell,
and Servedio, *Learning intersections and thresholds of halfspaces* (J. Comput. System Sci.
68(4):808–840, 2004) for arbitrary Boolean functions of `k` halfspaces, together with the matching
sharpness witnesses.

1. **Functions of `k` halfspaces (`Section 1`):** `IsFunctionOfHalfspaces k f` says
   `f = g(h_1, …, h_k)` for an arbitrary combining function `g` and halfspaces `h_i`; intersections
   (`halfspaceIntersection`), unions (`halfspaceUnion`), and depth-2 threshold circuits
   (`thresholdOfHalfspaces`) are instances. `kos04_k_halfspaces_noise_sensitivity` proves
   `NS_ε(f) ≤ k · √(2ε)` for `0 ≤ ε ≤ 1/2`.
2. **Fourier tail concentration (`Section 2`):** `fourierTail f d = ∑_{|S| ≥ d} f̂(S)²` satisfies
   `fourierTail f d ≤ 4 · NS_{1/(2d)}(f)` for every Boolean `f`
   (`fourierTail_le_four_mul_noiseSens`), hence `fourierTail f d ≤ 4k/√d` for functions of `k`
   halfspaces (`kos04_fourier_tail_concentration`). Consequently the Fourier weight below degree
   `d` is at least `1 - γ` once `d ≥ 16k²/γ²` (`kos04_low_degree_weight`).
3. **Influence (`Section 3`):** `totalInfluence f = ∑_S |S| f̂(S)²`
   (`totalInfluence_eq_fourier_sum`). Every halfspace has total influence at most `√n`
   (`halfspace_totalInfluence_le_sqrt`, the one-coordinate-per-block case of the block argument),
   and every function of `k` halfspaces has total influence at most `k√n`
   (`kos04_k_halfspaces_influence_bound`). The two-sided comparison between noise sensitivity and
   influence is `noiseSens_le_mul_totalInfluence` and `totalInfluence_le_four_mul_noiseSens`.
4. **Parity (`Section 4`):** `NS_ε(PARITY_n) = (1 - (1 - 2ε)^n)/2` (`noiseSens_parity`) and
   `Inf(PARITY_n) = n` (`totalInfluence_parity`). Hence expressing `PARITY_n` as any function of
   `k` halfspaces requires `k ≥ √n` (`parity_halfspaces_lower_bound`, via influence) and, by the
   noise-sensitivity route at `ε = 1/n`, `n ≤ 18k²` (`parity_halfspaces_lower_bound_noise`).
5. **Majority (`Section 5`):** the central binomial estimates
   `4^m/√(4m+1) ≤ C(2m, m) ≤ 4^m/√(2m+1)` (`centralBinom_sq_lower`, `centralBinom_sq_upper`), the
   lower bound `Inf(MAJ_n) ≥ √n/4` for odd `n` (`majority_totalInfluence_ge_sqrt`), and the
   two-sided estimate `√ε/12 ≤ NS_ε(MAJ_n) ≤ √(2ε)` at `ε = 1/(2n)` (`majority_noiseSens_tight`),
   showing that the `√ε` rate in Peres's theorem and the `√n` influence bound are optimal up to
   constants.

## References

- Adam R. Klivans, Ryan O'Donnell, and Rocco A. Servedio, *Learning intersections and thresholds of
  halfspaces*, J. Comput. System Sci. 68(4):808–840, 2004, `doi:10.1016/j.jcss.2003.11.002`.
- Yuval Peres, *Noise stability of weighted majority*, 2004 (`arXiv:math/0412377`).
- Nathan Linial, Yishay Mansour, and Noam Nisan, *Constant depth circuits, Fourier transform, and
  learnability*, J. ACM 40(3):607–620, 1993.
-/

namespace PNP.KOS04IntersectionSpectralTailCore

open scoped BigOperators
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore

/-! ## Section 1: Functions of `k` halfspaces and their noise sensitivity -/

/-- `f` is an arbitrary Boolean function `g(h_1, …, h_k)` of `k` halfspaces. -/
def IsFunctionOfHalfspaces {n : ℕ} (k : ℕ) (f : Cube n → Bool) : Prop :=
  ∃ (g : (Fin k → Bool) → Bool) (h : Fin k → Cube n → Bool),
    (∀ i, IsHalfspace (h i)) ∧ ∀ x, f x = g (fun i => h i x)

/-- The intersection (`AND`) of `k` Boolean functions. -/
def halfspaceIntersection {n k : ℕ} (h : Fin k → Cube n → Bool) : Cube n → Bool :=
  fun x => decide (∀ i, h i x = true)

/-- The union (`OR`) of `k` Boolean functions. -/
def halfspaceUnion {n k : ℕ} (h : Fin k → Cube n → Bool) : Cube n → Bool :=
  fun x => decide (∃ i, h i x = true)

/-- A threshold gate with real top weights `u` and threshold `t` applied to `k` Boolean functions
(a depth-2 threshold circuit when the inputs are halfspaces). -/
noncomputable def thresholdOfHalfspaces {n k : ℕ} (u : Fin k → ℝ) (t : ℝ)
    (h : Fin k → Cube n → Bool) : Cube n → Bool :=
  fun x => decide (t ≤ ∑ i, u i * sgn (h i x))

/-- An intersection of `k` halfspaces is a function of `k` halfspaces. -/
theorem isFunctionOfHalfspaces_intersection {n k : ℕ} {h : Fin k → Cube n → Bool}
    (hh : ∀ i, IsHalfspace (h i)) : IsFunctionOfHalfspaces k (halfspaceIntersection h) :=
  ⟨fun y => decide (∀ i, y i = true), h, hh, fun _ => rfl⟩

/-- A union of `k` halfspaces is a function of `k` halfspaces. -/
theorem isFunctionOfHalfspaces_union {n k : ℕ} {h : Fin k → Cube n → Bool}
    (hh : ∀ i, IsHalfspace (h i)) : IsFunctionOfHalfspaces k (halfspaceUnion h) :=
  ⟨fun y => decide (∃ i, y i = true), h, hh, fun _ => rfl⟩

/-- A threshold of `k` halfspaces is a function of `k` halfspaces. -/
theorem isFunctionOfHalfspaces_threshold {n k : ℕ} (u : Fin k → ℝ) (t : ℝ)
    {h : Fin k → Cube n → Bool} (hh : ∀ i, IsHalfspace (h i)) :
    IsFunctionOfHalfspaces k (thresholdOfHalfspaces u t h) :=
  ⟨fun y => decide (t ≤ ∑ i, u i * sgn (y i)), h, hh, fun _ => rfl⟩

/-- A single halfspace is a function of one halfspace. -/
theorem isFunctionOfHalfspaces_one {n : ℕ} {h : Cube n → Bool} (hh : IsHalfspace h) :
    IsFunctionOfHalfspaces 1 h :=
  ⟨fun y => y 0, fun _ => h, fun _ => hh, fun _ => rfl⟩

/-- **Noise sensitivity of functions of `k` halfspaces
(`kos04_k_halfspaces_noise_sensitivity`).** If `f = g(h_1, …, h_k)` for an arbitrary combining
function `g` and halfspaces `h_i`, then `NS_ε(f) ≤ k · √(2ε)` for all `0 ≤ ε ≤ 1/2`. -/
theorem kos04_k_halfspaces_noise_sensitivity {n k : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    noiseSens ε f ≤ k * Real.sqrt (2 * ε) := by
  obtain ⟨g, h, hh, hfg⟩ := hf
  have hfe : f = fun x => g (fun i => h i x) := funext hfg
  subst hfe
  calc noiseSens ε (fun x => g (fun i => h i x)) ≤ ∑ i, noiseSens ε (h i) :=
        noiseSens_comp_le_sum h0 (by linarith) g h
    _ ≤ ∑ _i : Fin k, Real.sqrt (2 * ε) :=
        Finset.sum_le_sum (fun i _ => peres_halfspace_noise_sensitivity (hh i) h0 h1)
    _ = k * Real.sqrt (2 * ε) := by simp

/-- **Intersections of `k` halfspaces:** `NS_ε(h_1 ∧ ⋯ ∧ h_k) ≤ k · √(2ε)`. -/
theorem kos04_intersection_noise_sensitivity {n k : ℕ} {h : Fin k → Cube n → Bool}
    (hh : ∀ i, IsHalfspace (h i)) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    noiseSens ε (halfspaceIntersection h) ≤ k * Real.sqrt (2 * ε) :=
  kos04_k_halfspaces_noise_sensitivity (isFunctionOfHalfspaces_intersection hh) h0 h1

/-- **Depth-2 threshold circuits:** a threshold of `k` halfspaces has
`NS_ε ≤ k · √(2ε)`. -/
theorem kos04_threshold_of_halfspaces_noise_sensitivity {n k : ℕ} (u : Fin k → ℝ) (t : ℝ)
    {h : Fin k → Cube n → Bool} (hh : ∀ i, IsHalfspace (h i)) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 2) : noiseSens ε (thresholdOfHalfspaces u t h) ≤ k * Real.sqrt (2 * ε) :=
  kos04_k_halfspaces_noise_sensitivity (isFunctionOfHalfspaces_threshold u t hh) h0 h1

/-! ## Section 2: Fourier tail concentration -/

/-- The Fourier weight of `f` on sets of size at least `d`: `∑_{|S| ≥ d} f̂(S)²`. -/
noncomputable def fourierTail {n : ℕ} (f : Cube n → Bool) (d : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => d ≤ S.card),
    fourierCoeff (signFn f) S ^ 2

/-- The Fourier weight of `f` on sets of size less than `d`: `∑_{|S| < d} f̂(S)²`. -/
noncomputable def fourierLow {n : ℕ} (f : Cube n → Bool) (d : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card < d),
    fourierCoeff (signFn f) S ^ 2

/-- The Fourier tail is nonnegative. -/
theorem fourierTail_nonneg {n : ℕ} (f : Cube n → Bool) (d : ℕ) : 0 ≤ fourierTail f d :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- The low-degree and high-degree Fourier weights of a Boolean function add up to one. -/
theorem fourierLow_add_fourierTail {n : ℕ} (f : Cube n → Bool) (d : ℕ) :
    fourierLow f d + fourierTail f d = 1 := by
  refine Eq.trans ?_ (parseval_signFn f)
  simp only [fourierLow, fourierTail, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h : S.card < d
  · have h' : ¬ d ≤ S.card := not_le.mpr h
    simp [h, h']
  · have h' : d ≤ S.card := not_lt.mp h
    simp [h, h']

/-- For `x ∈ [0, 1]`, `(1 - x)^k (1 + k x) ≤ 1`. -/
theorem one_sub_pow_mul_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k * (1 + k * x) ≤ 1 := by
  have h1 : (1 : ℝ) + k * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have h2 : (0 : ℝ) ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
  calc (1 - x) ^ k * (1 + k * x) ≤ (1 - x) ^ k * (1 + x) ^ k := mul_le_mul_of_nonneg_left h1 h2
    _ = ((1 - x) * (1 + x)) ^ k := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- For `1 ≤ d ≤ k`, `(1 - 1/d)^k ≤ 1/2`. -/
theorem one_sub_inv_pow_le_half {d k : ℕ} (hd : 0 < d) (hk : d ≤ k) :
    (1 - 1 / (d : ℝ)) ^ k ≤ 1 / 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hx1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd']
    exact_mod_cast hd
  have h1 := one_sub_pow_mul_le_one hx0 hx1 d
  have h2 : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp
  rw [h2] at h1
  have h3 : (1 - 1 / (d : ℝ)) ^ k ≤ (1 - 1 / (d : ℝ)) ^ d :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hk
  linarith

/-- **Fourier tail versus noise sensitivity.** For every Boolean function `f` and `d ≥ 1`,
`∑_{|S| ≥ d} f̂(S)² ≤ 4 · NS_{1/(2d)}(f)`. -/
theorem fourierTail_le_four_mul_noiseSens {n : ℕ} (f : Cube n → Bool) {d : ℕ} (hd : 0 < d) :
    fourierTail f d ≤ 4 * noiseSens (1 / (2 * (d : ℝ))) f := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [noiseSens_eq_fourier_sum]
  have hbase : (1 - 2 * (1 / (2 * (d : ℝ)))) = 1 - 1 / (d : ℝ) := by field_simp
  rw [hbase]
  have hinv : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd']
    exact_mod_cast hd
  have hx0 : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := by linarith
  have hx1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hterm : ∀ S : Finset (Fin n),
      (if d ≤ S.card then fourierCoeff (signFn f) S ^ 2 else 0) ≤
        2 * ((1 - (1 - 1 / (d : ℝ)) ^ S.card) * fourierCoeff (signFn f) S ^ 2) := by
    intro S
    have hsq := sq_nonneg (fourierCoeff (signFn f) S)
    have hle1 : (1 - 1 / (d : ℝ)) ^ S.card ≤ 1 := pow_le_one₀ hx0 hx1
    split_ifs with h
    · have hhalf := one_sub_inv_pow_le_half hd h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - (1 - 1 / (d : ℝ)) ^ S.card) hsq]
    · have hnn : 0 ≤ (1 - (1 - 1 / (d : ℝ)) ^ S.card) * fourierCoeff (signFn f) S ^ 2 :=
        mul_nonneg (by linarith) hsq
      linarith
  rw [fourierTail, Finset.sum_filter]
  calc ∑ S : Finset (Fin n), (if d ≤ S.card then fourierCoeff (signFn f) S ^ 2 else 0)
      ≤ ∑ S : Finset (Fin n),
          2 * ((1 - (1 - 1 / (d : ℝ)) ^ S.card) * fourierCoeff (signFn f) S ^ 2) :=
        Finset.sum_le_sum (fun S _ => hterm S)
    _ = 4 * (1 / 2 * ∑ S : Finset (Fin n),
          (1 - (1 - 1 / (d : ℝ)) ^ S.card) * fourierCoeff (signFn f) S ^ 2) := by
        rw [← Finset.mul_sum]
        ring

/-- **Fourier tail concentration (`kos04_fourier_tail_concentration`).** If `f` is a function of
`k` halfspaces, then for every `d ≥ 1`, `∑_{|S| ≥ d} f̂(S)² ≤ 4k/√d`. -/
theorem kos04_fourier_tail_concentration {n k : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) {d : ℕ} (hd : 0 < d) :
    fourierTail f d ≤ 4 * k / Real.sqrt d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
  have hε1 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hNS := kos04_k_halfspaces_noise_sensitivity hf hε0 hε1
  have hsqrt : Real.sqrt (2 * (1 / (2 * (d : ℝ)))) = 1 / Real.sqrt d := by
    have h2 : 2 * (1 / (2 * (d : ℝ))) = (d : ℝ)⁻¹ := by field_simp
    rw [h2, Real.sqrt_inv, one_div]
  rw [hsqrt] at hNS
  calc fourierTail f d ≤ 4 * noiseSens (1 / (2 * (d : ℝ))) f :=
        fourierTail_le_four_mul_noiseSens f hd
    _ ≤ 4 * (k * (1 / Real.sqrt d)) := by linarith
    _ = 4 * k / Real.sqrt d := by ring

/-- **Tail threshold.** If `f` is a function of `k` halfspaces and `d ≥ 16k²/γ²` (with `d ≥ 1`),
then `∑_{|S| ≥ d} f̂(S)² ≤ γ`. -/
theorem kos04_fourier_tail_le {n k : ℕ} {f : Cube n → Bool} (hf : IsFunctionOfHalfspaces k f)
    {d : ℕ} (hd0 : 0 < d) {γ : ℝ} (hγ : 0 < γ) (hd : 16 * (k : ℝ) ^ 2 / γ ^ 2 ≤ d) :
    fourierTail f d ≤ γ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  refine (kos04_fourier_tail_concentration hf hd0).trans ?_
  rw [div_le_iff₀ hs]
  have h1 : 16 * (k : ℝ) ^ 2 ≤ (d : ℝ) * γ ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hd
  have h2 : (4 * (k : ℝ)) ^ 2 ≤ (γ * Real.sqrt d) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd'.le]
    linarith
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- **Low-degree concentration (`kos04_low_degree_weight`).** If `f` is a function of `k`
halfspaces and `d ≥ 16k²/γ²` (with `d ≥ 1`), then at least a `1 - γ` fraction of the Fourier
weight of `f` lies on sets of size less than `d`. -/
theorem kos04_low_degree_weight {n k : ℕ} {f : Cube n → Bool} (hf : IsFunctionOfHalfspaces k f)
    {d : ℕ} (hd0 : 0 < d) {γ : ℝ} (hγ : 0 < γ) (hd : 16 * (k : ℝ) ^ 2 / γ ^ 2 ≤ d) :
    1 - γ ≤ fourierLow f d := by
  have h1 := kos04_fourier_tail_le hf hd0 hγ hd
  have h2 := fourierLow_add_fourierTail f d
  linarith

/-! ## Section 3: Influence -/

/-- The `i`-th standard basis vector of the cube. -/
def unitVec {n : ℕ} (i : Fin n) : Cube n := fun j => decide (j = i)

/-- With one coordinate per block, the block indicator is a unit vector. -/
theorem blockInd_id {n : ℕ} (j : Fin n) : blockInd (id : Fin n → Fin n) j = unitVec j := rfl

/-- The value of a character on a unit vector. -/
theorem chi_unitVec {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    chi S (unitVec i) = if i ∈ S then -1 else 1 := by
  rw [chi_eq_prod_univ]
  split_ifs with h
  · rw [Finset.prod_eq_single i]
    · simp [h, unitVec]
    · intro j _ hj
      simp [unitVec, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · refine Finset.prod_eq_one (fun j _ => ?_)
    by_cases hj : j ∈ S
    · have hji : j ≠ i := fun hji => h (hji ▸ hj)
      simp [hj, unitVec, hji]
    · simp [hj]

/-- The influence of coordinate `i` on `f`: the probability that flipping `x_i` changes `f x`. -/
noncomputable def influence {n : ℕ} (f : Cube n → Bool) (i : Fin n) : ℝ :=
  (∑ x : Cube n, if f x = f (flip x (unitVec i)) then (0 : ℝ) else 1) / 2 ^ n

/-- The total influence (average sensitivity) of `f`. -/
noncomputable def totalInfluence {n : ℕ} (f : Cube n → Bool) : ℝ := ∑ i, influence f i

/-- Influences are nonnegative. -/
theorem influence_nonneg {n : ℕ} (f : Cube n → Bool) (i : Fin n) : 0 ≤ influence f i :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => disagree_nonneg _ _)) (by positivity)

/-- **Spectral formula for influence:** `Inf_i(f) = ∑_{S ∋ i} f̂(S)²`. -/
theorem influence_eq_fourier_sum {n : ℕ} (f : Cube n → Bool) (i : Fin n) :
    influence f i =
      ∑ S : Finset (Fin n), if i ∈ S then fourierCoeff (signFn f) S ^ 2 else 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h1 : ∑ x : Cube n, (if f x = f (flip x (unitVec i)) then (0 : ℝ) else 1) =
      (2 ^ n - ∑ x : Cube n, signFn f x * signFn f (flip x (unitVec i))) / 2 := by
    have hpt : ∀ x : Cube n, (if f x = f (flip x (unitVec i)) then (0 : ℝ) else 1) =
        (1 - signFn f x * signFn f (flip x (unitVec i))) / 2 := fun x => ite_eq_zero_one _ _
    simp only [hpt]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_cube]
  have h3 := shift_correlation (signFn f) (signFn f) (unitVec i)
  have h4 : ∑ x : Cube n, signFn f x * signFn f (flip x (unitVec i)) =
      2 ^ n * ∑ S : Finset (Fin n),
        fourierCoeff (signFn f) S * fourierCoeff (signFn f) S * chi S (unitVec i) := by
    rw [← h3]
    field_simp
  have hp := parseval_signFn f
  have h5 : (2 ^ n - 2 ^ n * ∑ S : Finset (Fin n),
      fourierCoeff (signFn f) S * fourierCoeff (signFn f) S * chi S (unitVec i)) / 2 / 2 ^ n =
        (∑ S : Finset (Fin n), fourierCoeff (signFn f) S ^ 2 - ∑ S : Finset (Fin n),
          fourierCoeff (signFn f) S * fourierCoeff (signFn f) S * chi S (unitVec i)) / 2 := by
    rw [hp]
    field_simp
  rw [influence, h1, h4, h5, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [chi_unitVec]
  split_ifs <;> ring

/-- **Spectral formula for total influence:** `Inf(f) = ∑_S |S| · f̂(S)²`. -/
theorem totalInfluence_eq_fourier_sum {n : ℕ} (f : Cube n → Bool) :
    totalInfluence f = ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff (signFn f) S ^ 2 := by
  simp only [totalInfluence, influence_eq_fourier_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **Total influence of a halfspace:** `Inf(h) ≤ √n` for every halfspace `h` on `n` variables. -/
theorem halfspace_totalInfluence_le_sqrt {n : ℕ} {h : Cube n → Bool} (hh : IsHalfspace h) :
    totalInfluence h ≤ Real.sqrt n := by
  obtain ⟨w, τ, hτ, hw⟩ := hh
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hb : ∑ j : Fin n, ∑ x : Cube n,
      (if τ (linForm w x) = τ (linForm w (flip x (unitVec j))) then (0 : ℝ) else 1) ≤
        2 ^ n * Real.sqrt n :=
    sum_sum_disagree_blockFlip_le (w := w) hτ (id : Fin n → Fin n)
  rw [totalInfluence]
  simp only [influence, hw]
  rw [← Finset.sum_div, div_le_iff₀ h2]
  linarith

/-- Subadditivity of total influence under arbitrary Boolean combining functions. -/
theorem totalInfluence_comp_le_sum {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (h : Fin k → Cube n → Bool) :
    totalInfluence (fun x => g (fun i => h i x)) ≤ ∑ i, totalInfluence (h i) := by
  simp only [totalInfluence]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  simp only [influence]
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity), Finset.sum_comm]
  exact Finset.sum_le_sum (fun x _ => disagree_comp_le_sum g h x (flip x (unitVec j)))

/-- **Total influence of functions of `k` halfspaces (`kos04_k_halfspaces_influence_bound`).**
If `f = g(h_1, …, h_k)` for halfspaces `h_i` on `n` variables, then `Inf(f) ≤ k√n`. -/
theorem kos04_k_halfspaces_influence_bound {n k : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) : totalInfluence f ≤ k * Real.sqrt n := by
  obtain ⟨g, h, hh, hfg⟩ := hf
  have hfe : f = fun x => g (fun i => h i x) := funext hfg
  subst hfe
  calc totalInfluence (fun x => g (fun i => h i x)) ≤ ∑ i, totalInfluence (h i) :=
        totalInfluence_comp_le_sum g h
    _ ≤ ∑ _i : Fin k, Real.sqrt n :=
        Finset.sum_le_sum (fun i _ => halfspace_totalInfluence_le_sqrt (hh i))
    _ = k * Real.sqrt n := by simp

/-- **Noise sensitivity is at most `ε` times total influence** for `ε ≤ 1`. -/
theorem noiseSens_le_mul_totalInfluence {n : ℕ} (f : Cube n → Bool) {ε : ℝ} (h1 : ε ≤ 1) :
    noiseSens ε f ≤ ε * totalInfluence f := by
  rw [noiseSens_eq_fourier_sum, totalInfluence_eq_fourier_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun S _ => ?_)
  have hB : 1 + (S.card : ℝ) * (-(2 * ε)) ≤ (1 + -(2 * ε)) ^ S.card :=
    one_add_mul_le_pow (by linarith) S.card
  have hsq := sq_nonneg (fourierCoeff (signFn f) S)
  have hre : (1 + -(2 * ε)) = 1 - 2 * ε := by ring
  rw [hre] at hB
  have hkey : 1 - (1 - 2 * ε) ^ S.card ≤ 2 * ε * S.card := by linarith
  have h3 := mul_le_mul_of_nonneg_right hkey hsq
  linarith

/-- **Total influence is at most `4n · NS_{1/(2n)}`** for every Boolean function on `n ≥ 1`
variables. -/
theorem totalInfluence_le_four_mul_noiseSens {n : ℕ} (hn : 0 < n) (f : Cube n → Bool) :
    totalInfluence f ≤ 4 * n * noiseSens (1 / (2 * (n : ℝ))) f := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [noiseSens_eq_fourier_sum, totalInfluence_eq_fourier_sum]
  have hbase : (1 - 2 * (1 / (2 * (n : ℝ)))) = 1 - 1 / (n : ℝ) := by field_simp
  rw [hbase, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun S _ => ?_)
  have hsq := sq_nonneg (fourierCoeff (signFn f) S)
  have hcard : (S.card : ℝ) ≤ n := by
    have hc := Finset.card_le_univ S
    rw [Fintype.card_fin] at hc
    exact_mod_cast hc
  have hx0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn']
    exact_mod_cast hn
  have hpow := one_sub_pow_mul_le_one hx0 hx1 S.card
  have hp0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ S.card := pow_nonneg (by linarith) _
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have key : (S.card : ℝ) ≤ 2 * n * (1 - (1 - 1 / (n : ℝ)) ^ S.card) := by
    generalize (1 - 1 / (n : ℝ)) ^ S.card = p at hpow hp0 ⊢
    generalize (S.card : ℝ) = c at hpow hcard hc0 ⊢
    have h1 : p * ((n : ℝ) + c) ≤ n := by
      have h6 : p * (1 + c * (1 / (n : ℝ))) * n = p * ((n : ℝ) + c) := by field_simp
      have h7 := mul_le_mul_of_nonneg_right hpow hn'.le
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + c := by linarith
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ)),
      mul_nonneg hc0 (sub_nonneg.mpr hcard)]
  have h3 := mul_le_mul_of_nonneg_right key hsq
  linarith

/-! ## Section 4: Parity -/

/-- The Hamming weight of a point of the cube: its number of `true` coordinates. -/
def weight {n : ℕ} (x : Cube n) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

/-- The parity function `PARITY_n`: `true` exactly when the Hamming weight is odd. -/
def parityFn (n : ℕ) : Cube n → Bool := fun x => decide (Odd (weight x))

/-- The full character is `(-1)^{weight}`. -/
theorem chi_univ_eq {n : ℕ} (x : Cube n) : chi Finset.univ x = (-1) ^ weight x := by
  simp only [chi, sgn, weight]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The sign encoding of parity is the full character `χ_{[n]}`. -/
theorem signFn_parityFn (n : ℕ) : signFn (parityFn n) = chi Finset.univ := by
  funext x
  simp only [signFn_apply, parityFn, chi_univ_eq]
  rcases Nat.even_or_odd (weight x) with he | ho
  · have hno : ¬ Odd (weight x) := Nat.not_odd_iff_even.mpr he
    simp [hno, he.neg_one_pow]
  · simp [ho, ho.neg_one_pow]

/-- The Fourier coefficients of parity: all weight sits on the full set. -/
theorem fourierCoeff_parity (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (signFn (parityFn n)) S = if S = Finset.univ then 1 else 0 := by
  rw [signFn_parityFn, fourierCoeff_chi]

/-- **Noise sensitivity of parity:** `NS_ε(PARITY_n) = (1 - (1 - 2ε)^n)/2`. -/
theorem noiseSens_parity (n : ℕ) (ε : ℝ) :
    noiseSens ε (parityFn n) = (1 - (1 - 2 * ε) ^ n) / 2 := by
  rw [noiseSens_eq_fourier_sum]
  simp only [fourierCoeff_parity]
  have hterm : ∀ S : Finset (Fin n),
      (1 - (1 - 2 * ε) ^ S.card) * (if S = Finset.univ then (1 : ℝ) else 0) ^ 2 =
        if S = Finset.univ then (1 - (1 - 2 * ε) ^ n) else 0 := by
    intro S
    split_ifs with h
    · subst h
      simp
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Total influence of parity:** `Inf(PARITY_n) = n`. -/
theorem totalInfluence_parity (n : ℕ) : totalInfluence (parityFn n) = n := by
  rw [totalInfluence_eq_fourier_sum]
  simp only [fourierCoeff_parity]
  have hterm : ∀ S : Finset (Fin n),
      (S.card : ℝ) * (if S = Finset.univ then (1 : ℝ) else 0) ^ 2 =
        if S = Finset.univ then (n : ℝ) else 0 := by
    intro S
    split_ifs with h
    · subst h
      simp
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Parity needs `√n` halfspaces (`parity_halfspaces_lower_bound`).** If `PARITY_n` is an
arbitrary function of `k` halfspaces, then `n ≤ k²`. -/
theorem parity_halfspaces_lower_bound {n k : ℕ}
    (hf : IsFunctionOfHalfspaces k (parityFn n)) : n ≤ k ^ 2 := by
  have h := kos04_k_halfspaces_influence_bound hf
  rw [totalInfluence_parity] at h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
    have h1 : Real.sqrt n ≤ k := by
      refine le_of_mul_le_mul_right ?_ hs
      rw [hss]
      exact h
    have h2 : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc (n : ℝ) = Real.sqrt n * Real.sqrt n := hss.symm
        _ ≤ k * k := mul_le_mul h1 h1 hs.le (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 := by ring
    exact_mod_cast h2

/-- Parity is highly noise sensitive: `NS_{1/n}(PARITY_n) ≥ 1/3` for `n ≥ 2`. -/
theorem parity_noiseSens_lower {n : ℕ} (hn : 2 ≤ n) :
    1 / 3 ≤ noiseSens (1 / (n : ℝ)) (parityFn n) := by
  rw [noiseSens_parity]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx0 : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  have hx1 : 2 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn']
    exact_mod_cast hn
  have h := one_sub_pow_mul_le_one hx0 hx1 n
  have h3 : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp
  rw [h3] at h
  have hb : (1 - 2 * (1 / (n : ℝ))) = 1 - 2 / (n : ℝ) := by ring
  rw [hb]
  linarith

/-- **Parity versus halfspaces, noise-sensitivity route
(`parity_halfspaces_lower_bound_noise`).** Comparing `NS_{1/n}(PARITY_n) ≥ 1/3` with the upper
bound `k√(2/n)` for functions of `k` halfspaces gives `n ≤ 18k²`. -/
theorem parity_halfspaces_lower_bound_noise {n k : ℕ} (hn : 2 ≤ n)
    (hf : IsFunctionOfHalfspaces k (parityFn n)) : n ≤ 18 * k ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hε1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  have hU := kos04_k_halfspaces_noise_sensitivity hf hε0 hε1
  have hL := parity_noiseSens_lower hn
  have h1 : (1 : ℝ) / 3 ≤ k * Real.sqrt (2 * (1 / (n : ℝ))) := hL.trans hU
  have h2 : ((1 : ℝ) / 3) ^ 2 ≤ (k * Real.sqrt (2 * (1 / (n : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  have h3 : (n : ℝ) ≤ 18 * (k : ℝ) ^ 2 := by
    have h5 : (k : ℝ) ^ 2 * (2 * (1 / (n : ℝ))) * n = 2 * (k : ℝ) ^ 2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_right h2 hn'.le
    rw [h5] at h4
    norm_num at h4
    linarith
  exact_mod_cast h3

/-! ## Section 5: Majority and the optimality of the `√ε` rate -/

/-- **Central binomial lower bound:** `16^m ≤ (4m + 1) · C(2m, m)²`, i.e.
`C(2m, m) ≥ 4^m/√(4m+1)`. -/
theorem centralBinom_sq_lower (m : ℕ) :
    (16 : ℝ) ^ m ≤ (4 * m + 1) * (Nat.centralBinom m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hE : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm0 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    have hC : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) ^ 2 := sq_nonneg _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    refine le_of_mul_le_mul_left ?_ hm0
    have h1 : ((m : ℝ) + 1) ^ 2 * ((4 * ((m : ℝ) + 1) + 1) * (Nat.centralBinom (m + 1) : ℝ) ^ 2) =
        (4 * ((m : ℝ) + 1) + 1) * (((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)) ^ 2 := by ring
    rw [h1, hE, pow_succ (16 : ℝ) m]
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2),
      hC]

/-- **Central binomial upper bound:** `(2m + 1) · C(2m, m)² ≤ 16^m`, i.e.
`C(2m, m) ≤ 4^m/√(2m+1)`. -/
theorem centralBinom_sq_upper (m : ℕ) :
    (2 * m + 1) * (Nat.centralBinom m : ℝ) ^ 2 ≤ (16 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hE : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm0 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h16 : (0 : ℝ) ≤ 16 ^ m := by positivity
    push_cast
    refine le_of_mul_le_mul_left ?_ hm0
    have h1 : ((m : ℝ) + 1) ^ 2 * ((2 * ((m : ℝ) + 1) + 1) * (Nat.centralBinom (m + 1) : ℝ) ^ 2) =
        (2 * ((m : ℝ) + 1) + 1) * (((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)) ^ 2 := by ring
    rw [h1, hE, pow_succ (16 : ℝ) m]
    nlinarith [mul_le_mul_of_nonneg_left ih
      (by positivity : (0 : ℝ) ≤ 4 * (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 1)), h16,
      mul_nonneg hm h16]

/-- The majority function `MAJ_n`: `true` exactly when more than half the coordinates are
`true`. -/
def majority (n : ℕ) : Cube n → Bool := fun x => decide (n < 2 * weight x)

/-- The all-`(-1)` linear form counts `#true - #false = 2 · weight - n`. -/
theorem linForm_neg_one {n : ℕ} (x : Cube n) :
    linForm (fun _ => (-1 : ℝ)) x = 2 * (weight x : ℝ) - n := by
  have h : ∀ i : Fin n, (-1 : ℝ) * sgn (x i) = 2 * (if x i = true then (1 : ℝ) else 0) - 1 := by
    intro i
    cases x i <;> norm_num
  simp only [linForm, h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, weight]
  simp

/-- Majority is the strict threshold `0 < ∑_i (-1) · sgn (x i)`. -/
theorem majority_eq_ltfStrict (n : ℕ) : majority n = ltfStrict (fun _ => (-1 : ℝ)) 0 := by
  funext x
  simp only [majority, ltfStrict, linForm_neg_one]
  rw [decide_eq_decide, sub_pos]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Majority is a halfspace. -/
theorem isHalfspace_majority (n : ℕ) : IsHalfspace (majority n) := by
  rw [majority_eq_ltfStrict]
  exact isHalfspace_ltfStrict _ _

/-- Flipping a `true` coordinate lowers the Hamming weight by one. -/
theorem weight_flip_unitVec_of_true {n : ℕ} (x : Cube n) (j : Fin n) (hj : x j = true) :
    weight (flip x (unitVec j)) + 1 = weight x := by
  have hset : Finset.univ.filter (fun i => flip x (unitVec j) i = true) =
      (Finset.univ.filter (fun i => x i = true)).erase j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flip_apply, unitVec]
    by_cases hi : i = j
    · subst hi
      simp [hj]
    · simp [hi]
  have hmem : j ∈ Finset.univ.filter (fun i => x i = true) := by simp [hj]
  have hpos : 0 < (Finset.univ.filter (fun i => x i = true)).card := Finset.card_pos.mpr ⟨j, hmem⟩
  rw [weight, hset, Finset.card_erase_of_mem hmem, weight]
  omega

/-- The support map identifies the cube with the subsets of `Fin n`. -/
def suppEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun S := fun i => decide (i ∈ S)
  left_inv x := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

/-- The number of points of the cube with Hamming weight `k` is `C(n, k)`. -/
theorem sum_weight_eq (n k : ℕ) :
    ∑ x : Cube n, (if weight x = k then (1 : ℝ) else 0) = (n.choose k : ℝ) := by
  have h := Fintype.sum_equiv (suppEquiv n) (fun x => if weight x = k then (1 : ℝ) else 0)
    (fun S => if S.card = k then (1 : ℝ) else 0) (fun x => rfl)
  rw [h, Finset.sum_boole, Finset.univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- **Total influence of majority, exact-count lower bound:**
`Inf(MAJ_{2m+1}) ≥ (2m+1) · C(2m, m) / 2^{2m+1}`. -/
theorem majority_totalInfluence_ge (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) * (Nat.centralBinom m : ℝ) / 2 ^ (2 * m + 1) ≤
      totalInfluence (majority (2 * m + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ (2 * m + 1) := by positivity
  have hpt : ∀ (j : Fin (2 * m + 1)) (x : Cube (2 * m + 1)),
      (if weight x = m + 1 ∧ x j = true then (1 : ℝ) else 0) ≤
        (if majority (2 * m + 1) x = majority (2 * m + 1) (flip x (unitVec j))
          then (0 : ℝ) else 1) := by
    intro j x
    by_cases hc : weight x = m + 1 ∧ x j = true
    · obtain ⟨hw, hj⟩ := hc
      have hw' := weight_flip_unitVec_of_true x j hj
      have h1 : majority (2 * m + 1) x = true := by
        simp only [majority, decide_eq_true_eq]
        omega
      have h3 : majority (2 * m + 1) (flip x (unitVec j)) = false := by
        simp only [majority, decide_eq_false_iff_not]
        omega
      simp [hw, hj, h1, h3]
    · rw [ite_eq_right hc]
      exact disagree_nonneg _ _
  have hsum : ∑ j : Fin (2 * m + 1), ∑ x : Cube (2 * m + 1),
      (if weight x = m + 1 ∧ x j = true then (1 : ℝ) else 0) =
        ((m : ℝ) + 1) * ((2 * m + 1).choose (m + 1) : ℝ) := by
    rw [Finset.sum_comm]
    have hx : ∀ x : Cube (2 * m + 1),
        ∑ j : Fin (2 * m + 1), (if weight x = m + 1 ∧ x j = true then (1 : ℝ) else 0) =
          ((m : ℝ) + 1) * (if weight x = m + 1 then (1 : ℝ) else 0) := by
      intro x
      by_cases hw : weight x = m + 1
      · simp only [hw, true_and, ite_true, mul_one]
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter (fun j => x j = true)).card = m + 1 := hw
        rw [hcard]
        push_cast
        ring
      · simp [hw]
    simp only [hx]
    rw [← Finset.mul_sum, sum_weight_eq]
  have hch : ((m : ℝ) + 1) * ((2 * m + 1).choose (m + 1) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * (Nat.centralBinom m : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (2 * m) m
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hreal : ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) =
        ((2 * m + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  rw [totalInfluence]
  simp only [influence]
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right h2, ← hch, ← hsum]
  exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun x _ => hpt j x))

/-- **Total influence of majority is `Ω(√n)`:** `Inf(MAJ_n) ≥ √n/4` for odd `n = 2m+1`, matching
the `√n` upper bound for halfspaces up to a constant. -/
theorem majority_totalInfluence_ge_sqrt (m : ℕ) :
    Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 4 ≤ totalInfluence (majority (2 * m + 1)) := by
  refine le_trans ?_ (majority_totalInfluence_ge m)
  have hnpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hs : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnpos
  have hss : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hnpos.le
  have hC := centralBinom_sq_lower m
  have hCnn : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) := Nat.cast_nonneg _
  have h16 : ((4 : ℝ) ^ m) ^ 2 = 16 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4 : (4 : ℝ) ^ m ≤ 2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * (Nat.centralBinom m : ℝ) := by
    have hsq : ((4 : ℝ) ^ m) ^ 2 ≤
        (2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * (Nat.centralBinom m : ℝ)) ^ 2 := by
      rw [h16, mul_pow, mul_pow, Real.sq_sqrt hnpos.le]
      push_cast
      nlinarith [sq_nonneg (Nat.centralBinom m : ℝ),
        mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg (Nat.centralBinom m : ℝ))]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [hpow, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h4 hs.le, hss]

/-- **Noise sensitivity of majority is `Ω(1/√n)` at rate `1/(2n)`:**
`NS_{1/(2n)}(MAJ_n) ≥ 1/(16√n)` for odd `n = 2m+1`. -/
theorem majority_noiseSens_ge (m : ℕ) :
    1 / (16 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ≤
      noiseSens (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (majority (2 * m + 1)) := by
  have hnpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hs : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnpos
  have hss : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hnpos.le
  have h1 := majority_totalInfluence_ge_sqrt m
  have h2 := totalInfluence_le_four_mul_noiseSens (by omega : 0 < 2 * m + 1) (majority (2 * m + 1))
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h1, h2, hss, hs]

/-- **Majority shows that Peres's theorem is tight (`majority_noiseSens_tight`).** At noise rate
`ε = 1/(2n)` with `n = 2m+1` odd, `√ε/12 ≤ NS_ε(MAJ_n) ≤ √(2ε)`. -/
theorem majority_noiseSens_tight (m : ℕ) :
    Real.sqrt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) / 12 ≤
        noiseSens (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (majority (2 * m + 1)) ∧
      noiseSens (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (majority (2 * m + 1)) ≤
        Real.sqrt (2 * (1 / (2 * ((2 * m + 1 : ℕ) : ℝ)))) := by
  have hnpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hs : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnpos
  have hss : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ^ 2 = ((2 * m + 1 : ℕ) : ℝ) := Real.sq_sqrt hnpos.le
  constructor
  · refine le_trans ?_ (majority_noiseSens_ge m)
    have hle : Real.sqrt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) ≤
        (3 / 4) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, hss, div_le_div_iff₀ (by positivity) hnpos]
      nlinarith
    have hrhs : 1 / (16 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) =
        ((3 / 4) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) / 12 := by
      field_simp
      norm_num
    rw [hrhs]
    exact div_le_div_of_nonneg_right hle (by norm_num)
  · refine peres_halfspace_noise_sensitivity (isHalfspace_majority _) (by positivity) ?_
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end PNP.KOS04IntersectionSpectralTailCore
