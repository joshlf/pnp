/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Fourier Analysis, Noise Stability, and Random-Restriction Bias (O'Donnell 2004)

This module establishes the discrete Fourier-analytic and noise-stability engine for
Ryan O'Donnell, *"Hardness amplification within NP"*, *Journal of Computer and System Sciences*
69(1):68–94, 2004 (`doi:10.1016/j.jcss.2004.01.001`; preliminary *STOC 2002*, pp. 751–760,
`doi:10.1145/510014.510015`):

1. **Boolean Fourier Expansion, Parseval, and Influence (Section 1):**
   - Represents Boolean functions via `{±1}`-valued sign encoding (`bitToSign true = 1`,
     `bitToSign false = -1`) and uniform expectation `uniformExpect` over `Fin k → Bool`.
   - Proves character orthonormality (`chi_orthogonality`), Fourier inversion
     (`fourier_expansion`), Plancherel and Parseval identities (`plancherel_identity`,
     `parseval_identity`), coordinate/total influence spectral formulas (`influence_eq_fourier`,
     `totalInfluence_eq_fourier`), Poincaré's inequality (`poincare_inequality`), monotone
     singleton-coefficient equality (`monotone_fourierCoeff_singleton_eq_influence`), and the
     Harris–Kleitman / FKG positive-correlation inequality (`harris_fkg_monotone`).

2. **Noise Stability and `δ`-Random Restriction Bias (Section 2):**
   - Defines the Bonami–Beckner noise kernel `noiseKernel ρ x y`, noise operator `noiseOp ρ f`,
     and noise stability `noiseStab ρ f = 𝔼_{x, y ~_ρ x}[f(x) f(y)]`.
   - Proves the character eigenfunction identity `noiseOp_chi` and the spectral formula
     `noiseStab_eq_fourier`: `noiseStab ρ f = ∑_S ρ^{|S|} f̂(S)^2`.
   - Defines the expected bias `expBias δ f = 𝔼_{ρ ~ R_δ}[|𝔼_x[f|_ρ(x)]|]` and second moment
     `expBiasSq δ f = 𝔼_{ρ ~ R_δ}[(𝔼_x[f|_ρ(x)])^2]` under `δ`-random restrictions.
   - Proves the exact second-moment identity `expBiasSq_eq_noiseStab`
     (`expBiasSq δ f = noiseStab (1 - δ) f`), the Cauchy–Schwarz upper bound
     `expBias_le_sqrt_noiseStab` (`expBias δ f ≤ √(noiseStab (1 - δ) f)`), and the lower
     sandwich `noiseStab_le_expBias` (`noiseStab (1 - δ) f ≤ expBias δ f` for `{±1}`-valued `f`).

3. **Canonical Combiners and Block Composition (Section 3):**
   - **Parity (`parityBool`):** exact `noiseStab ρ = ρ^k` and `expBias δ = (1 - δ)^k`.
   - **Disjunction/Conjunction and `Tribes_{r, s}` (`orBool`, `andBool`, `tribesBool`,
     `andOrTribesBool`):** exact acceptance probability `1 - (1 - 2^{-s})^r`, exact closed-form
     noise stability `1 - 4 (1 - 2^{-s})^r + 4 (1 - 2·2^{-s} + ((1 + ρ)/4)^s)^r`, and explicit
     balanced-tribes width/size bounds (`balancedTribes_noiseStab_le_small_rho`).
   - **Recursive 3-Bit Majority (`recMaj3Bool`):** monotonicity, oddness, exact balance, exact
     noise-stability recurrence `q_{h+1} = (3/4) q_h + (1/4) q_h^3`, and two-regime decay
     from arbitrary `δ ∈ (0, 1]` to `≤ 1/2` in `O(log(1/δ))` levels and then geometrically
     at rate `≤ 13/16` per level.
   - **Block Composition (`blockComp`, `tribesRecMaj3`):** proves the exact noise-stability
     composition theorem `noiseStab_blockComp_of_odd` for any odd inner combiner `H`, yielding
     `noiseStab (1 - δ) (tribesRecMaj3 (balancedTribesR s) s (h₁ + h₂)) ≤ 5 · 2^{-s}` and
     `expBias δ ≤ 3 · 2^{-s/2}` with explicit finite parameters.

**Scope boundary.** All expectations and sums are exact finite sums over `Fin k → Bool` in `ℝ`
with zero measure-theoretic dependencies.
-/

namespace PNP.OD04NoiseStabilityCore

open scoped BigOperators

/-! ## Section 1: Boolean Cubes, Fourier Expansion, Parseval, and Influence -/

section BooleanFourier

/-- Sign encoding of a Boolean bit into `{±1} ⊆ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def bitToSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Square of `bitToSign b` is always `1`. -/
@[simp] theorem bitToSign_sq (b : Bool) : (bitToSign b) ^ 2 = 1 := by
  cases b <;> norm_num [bitToSign]

/-- Product `bitToSign b * bitToSign b` is always `1`. -/
@[simp] theorem bitToSign_mul_self (b : Bool) : bitToSign b * bitToSign b = 1 := by
  cases b <;> norm_num [bitToSign]

/-- Absolute value of `bitToSign b` is `1`. -/
@[simp] theorem abs_bitToSign (b : Bool) : |bitToSign b| = 1 := by
  cases b <;> norm_num [bitToSign]

/-- Negating a Boolean bit negates its sign encoding. -/
@[simp] theorem bitToSign_not (b : Bool) : bitToSign (!b) = -bitToSign b := by
  cases b <;> norm_num [bitToSign]

/-- Sign encoding of `a ^^ b` equals `- (bitToSign a * bitToSign b)`. -/
theorem bitToSign_xor (a b : Bool) : bitToSign (xor a b) = -(bitToSign a * bitToSign b) := by
  cases a <;> cases b <;> norm_num [bitToSign]

/-- Lift a Boolean function `g : (Fin k → Bool) → Bool` to its `{±1}`-valued sign function. -/
def boolToSignFun {k : Nat} (g : (Fin k → Bool) → Bool) (x : Fin k → Bool) : ℝ :=
  bitToSign (g x)

/-- Predicate asserting that `f : (Fin k → Bool) → ℝ` takes values solely in `{1, -1}`. -/
def IsSignValued {k : Nat} (f : (Fin k → Bool) → ℝ) : Prop :=
  ∀ x : Fin k → Bool, f x = 1 ∨ f x = -1

/-- Every lifted Boolean function `boolToSignFun g` is `{±1}`-valued. -/
theorem boolToSignFun_isSignValued {k : Nat} (g : (Fin k → Bool) → Bool) :
    IsSignValued (boolToSignFun g) := by
  intro x
  cases h : g x <;> simp [boolToSignFun, bitToSign, h]

/-- Pointwise square of any `{±1}`-valued function equals `1`. -/
theorem IsSignValued.sq_eq_one {k : Nat} {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f)
    (x : Fin k → Bool) : (f x) ^ 2 = 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Pointwise absolute value of any `{±1}`-valued function equals `1`. -/
theorem IsSignValued.abs_eq_one {k : Nat} {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f)
    (x : Fin k → Bool) : |f x| = 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Pointwise lower and upper bounds `-1 ≤ f x ≤ 1` for `{±1}`-valued functions. -/
theorem IsSignValued.bounds {k : Nat} {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f)
    (x : Fin k → Bool) : -1 ≤ f x ∧ f x ≤ 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Uniform expectation of `f : (Fin k → Bool) → ℝ` over the Boolean cube `{0, 1}^k`. -/
noncomputable def uniformExpect {k : Nat} (f : (Fin k → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Bool, f x

/-- Uniform expectation of a constant function `c` is `c`. -/
@[simp] theorem uniformExpect_const {k : Nat} (c : ℝ) :
    uniformExpect (k := k) (fun _ => c) = c := by
  unfold uniformExpect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp [h2]

/-- Linearity of `uniformExpect` with respect to addition. -/
theorem uniformExpect_add {k : Nat} (f g : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => f x + g x) = uniformExpect f + uniformExpect g := by
  unfold uniformExpect
  rw [Finset.sum_add_distrib, mul_add]

/-- Linearity of `uniformExpect` with respect to subtraction. -/
theorem uniformExpect_sub {k : Nat} (f g : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => f x - g x) = uniformExpect f - uniformExpect g := by
  unfold uniformExpect
  rw [Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `uniformExpect` with respect to left scalar multiplication. -/
theorem uniformExpect_mul_left {k : Nat} (c : ℝ) (f : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => c * f x) = c * uniformExpect f := by
  unfold uniformExpect
  rw [← Finset.mul_sum]
  ring

/-- Linearity of `uniformExpect` with respect to right scalar multiplication. -/
theorem uniformExpect_mul_right {k : Nat} (f : (Fin k → Bool) → ℝ) (c : ℝ) :
    uniformExpect (fun x => f x * c) = uniformExpect f * c := by
  unfold uniformExpect
  rw [← Finset.sum_mul]
  ring

/-- `uniformExpect` commutes with finite sums over an index set `s`. -/
theorem uniformExpect_finset_sum {k : Nat} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, uniformExpect (F a) := by
  unfold uniformExpect
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Monotonicity of `uniformExpect`. -/
theorem uniformExpect_mono {k : Nat} {f g : (Fin k → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformExpect f ≤ uniformExpect g := by
  unfold uniformExpect
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun x _ => h x
  · positivity

/-- Nonnegativity of `uniformExpect` for pointwise nonnegative functions. -/
theorem uniformExpect_nonneg {k : Nat} {f : (Fin k → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ uniformExpect f := by
  simpa using uniformExpect_mono (f := fun _ => (0 : ℝ)) h

/-- Triangle inequality for `uniformExpect`. -/
theorem abs_uniformExpect_le {k : Nat} (f : (Fin k → Bool) → ℝ) :
    |uniformExpect f| ≤ uniformExpect (fun x => |f x|) := by
  unfold uniformExpect
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Uniform expectation of a coordinate-factorized function equals the product of single-bit
expectations `(h i false + h i true) / 2`. -/
theorem uniformExpect_prod {k : Nat} (h : Fin k → Bool → ℝ) :
    uniformExpect (fun x => ∏ i : Fin k, h i (x i)) =
      ∏ i : Fin k, (h i false + h i true) / 2 := by
  unfold uniformExpect
  have hsum : (∑ x : Fin k → Bool, ∏ i : Fin k, h i (x i)) =
      ∏ i : Fin k, (h i false + h i true) := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [add_comm]
  rw [hsum]
  have hprod : (∏ i : Fin k, (h i false + h i true) / 2) =
      ((2 : ℝ) ^ k)⁻¹ * ∏ i : Fin k, (h i false + h i true) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hprod]

/-- Cauchy–Schwarz for `uniformExpect`: `(𝔼[f · g])^2 ≤ 𝔼[f^2] · 𝔼[g^2]`. -/
theorem uniformExpect_cauchy_schwarz {k : Nat} (f g : (Fin k → Bool) → ℝ) :
    (uniformExpect (fun x => f x * g x)) ^ 2 ≤
      uniformExpect (fun x => (f x) ^ 2) * uniformExpect (fun x => (g x) ^ 2) := by
  unfold uniformExpect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k → Bool))) f g
  have hpow : 0 ≤ (((2 : ℝ) ^ k)⁻¹) ^ 2 := by positivity
  calc
    (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Bool, f x * g x) ^ 2
        = (((2 : ℝ) ^ k)⁻¹) ^ 2 * (∑ x : Fin k → Bool, f x * g x) ^ 2 := by ring
    _ ≤ (((2 : ℝ) ^ k)⁻¹) ^ 2 *
          ((∑ x : Fin k → Bool, (f x) ^ 2) * (∑ x : Fin k → Bool, (g x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hpow
    _ = (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Bool, (f x) ^ 2) *
          (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Bool, (g x) ^ 2) := by ring

/-- Special case of Cauchy–Schwarz: `(𝔼[f])^2 ≤ 𝔼[f^2]`. -/
theorem uniformExpect_sq_le {k : Nat} (f : (Fin k → Bool) → ℝ) :
    (uniformExpect f) ^ 2 ≤ uniformExpect (fun x => (f x) ^ 2) := by
  have h := uniformExpect_cauchy_schwarz f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, uniformExpect_const] at h
  exact h

/-- Reindexing `uniformExpect` along any equivalence `e : (Fin m → Bool) ≃ (Fin k → Bool)`. -/
theorem uniformExpect_equiv {m k : Nat} (e : (Fin m → Bool) ≃ (Fin k → Bool))
    (f : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => f (e x)) = uniformExpect f := by
  have hcard : 2 ^ m = 2 ^ k := by
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h1
    exact h1
  unfold uniformExpect
  rw [Equiv.sum_comp e f]
  have hcast : ((2 : ℝ) ^ m) = ((2 : ℝ) ^ k) := by exact_mod_cast hcard
  rw [hcast]

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} bitToSign (x i)`. -/
def chi {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) : ℝ :=
  ∏ i ∈ S, bitToSign (x i)

/-- Every character `χ_S` is `{±1}`-valued. -/
theorem chi_isSignValued {k : Nat} (S : Finset (Fin k)) : IsSignValued (chi S) := by
  intro x
  unfold chi
  induction S using Finset.induction_on with
  | empty => left; simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with hs | hs <;> cases x a
      · right; rw [hs]; norm_num [bitToSign]
      · left; rw [hs]; norm_num [bitToSign]
      · left; rw [hs]; norm_num [bitToSign]
      · right; rw [hs]; norm_num [bitToSign]

/-- Empty-set character `χ_∅` is identically `1`. -/
@[simp] theorem chi_empty {k : Nat} (x : Fin k → Bool) : chi (∅ : Finset (Fin k)) x = 1 := by
  simp [chi]

/-- Singleton character `χ_{i}` equals `bitToSign (x i)`. -/
@[simp] theorem chi_singleton {k : Nat} (i : Fin k) (x : Fin k → Bool) :
    chi ({i} : Finset (Fin k)) x = bitToSign (x i) := by
  simp [chi]

/-- Product of two characters `χ_S(x) · χ_T(x)` equals `χ_{S ∆ T}(x)` (expressed via
indicator factors). -/
theorem chi_mul_eq_prod {k : Nat} (S T : Finset (Fin k)) (x : Fin k → Bool) :
    chi S x * chi T x =
      ∏ i : Fin k, if (i ∈ S) ≠ (i ∈ T) then bitToSign (x i) else 1 := by
  have hS : chi S x = ∏ i : Fin k, if i ∈ S then bitToSign (x i) else 1 := by
    unfold chi
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  have hT : chi T x = ∏ i : Fin k, if i ∈ T then bitToSign (x i) else 1 := by
    unfold chi
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [hS, hT, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]

/-- Orthonormality of Walsh–Fourier characters under `uniformExpect`. -/
theorem chi_orthogonality {k : Nat} (S T : Finset (Fin k)) :
    uniformExpect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h1 : (fun x => chi S x * chi T x) =
      fun x => ∏ i : Fin k, if (i ∈ S) ≠ (i ∈ T) then bitToSign (x i) else 1 := by
    funext x; exact chi_mul_eq_prod S T x
  rw [h1, uniformExpect_prod (fun i b => if (i ∈ S) ≠ (i ∈ T) then bitToSign b else 1)]
  by_cases hST : S = T
  · subst hST
    simp
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i : Fin k, (i ∈ S) ≠ (i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact iff_of_eq (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀, bitToSign]

/-- Fourier coefficient `f̂(S) = 𝔼_x[f(x) · χ_S(x)]`. -/
noncomputable def fourierCoeff {k : Nat} (f : (Fin k → Bool) → ℝ) (S : Finset (Fin k)) : ℝ :=
  uniformExpect (fun x => f x * chi S x)

/-- The degree-0 Fourier coefficient `f̂(∅)` equals `uniformExpect f`. -/
@[simp] theorem fourierCoeff_empty {k : Nat} (f : (Fin k → Bool) → ℝ) :
    fourierCoeff f ∅ = uniformExpect f := by
  simp [fourierCoeff]

/-- Sum of all characters `∑_S χ_S(x) · χ_S(y)` equals `2^k` if `x = y` and `0` otherwise. -/
theorem sum_chi_mul_chi {k : Nat} (x y : Fin k → Bool) :
    ∑ S : Finset (Fin k), chi S x * chi S y = if x = y then (2 : ℝ) ^ k else 0 := by
  have hfactor :
      ∑ S : Finset (Fin k), chi S x * chi S y =
        ∏ i : Fin k, (bitToSign (x i) * bitToSign (y i) + 1) := by
    have hprod := Fintype.prod_add
      (fun i : Fin k => bitToSign (x i) * bitToSign (y i)) (fun _ : Fin k => (1 : ℝ))
    rw [hprod]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one, chi, ← Finset.prod_mul_distrib]
  rw [hfactor]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, bitToSign_mul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp [hx, hy, bitToSign] at hi₀ ⊢

/-- **Boolean Fourier Expansion (`fourier_expansion`):**
Every real-valued function `f : (Fin k → Bool) → ℝ` equals `∑_S f̂(S) · χ_S(x)`. -/
theorem fourier_expansion {k : Nat} (f : (Fin k → Bool) → ℝ) (x : Fin k → Bool) :
    f x = ∑ S : Finset (Fin k), fourierCoeff f S * chi S x := by
  have h : ∑ S : Finset (Fin k), fourierCoeff f S * chi S x =
      uniformExpect (fun y => f y * ∑ S : Finset (Fin k), chi S y * chi S x) := by
    calc
      ∑ S : Finset (Fin k), fourierCoeff f S * chi S x
          = ∑ S : Finset (Fin k), uniformExpect (fun y => f y * (chi S y * chi S x)) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              unfold fourierCoeff
              rw [← uniformExpect_mul_right]
              congr 1; funext y; ring
      _ = uniformExpect (fun y => ∑ S : Finset (Fin k), f y * (chi S y * chi S x)) :=
            (uniformExpect_finset_sum Finset.univ _).symm
      _ = uniformExpect (fun y => f y * ∑ S : Finset (Fin k), chi S y * chi S x) := by
            congr 1; funext y; rw [← Finset.mul_sum]
  rw [h]
  unfold uniformExpect
  have hsum :
      (∑ y : Fin k → Bool, f y * ∑ S : Finset (Fin k), chi S y * chi S x) =
        f x * (2 : ℝ) ^ k := by
    calc
      (∑ y : Fin k → Bool, f y * ∑ S : Finset (Fin k), chi S y * chi S x)
          = ∑ y : Fin k → Bool, if y = x then f y * (2 : ℝ) ^ k else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [sum_chi_mul_chi y x]
              split_ifs <;> ring
      _ = f x * (2 : ℝ) ^ k := by simp
  rw [hsum]
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp [h2]

/-- **Plancherel's Identity (`plancherel_identity`):**
`𝔼_x[f(x) g(x)] = ∑_S f̂(S) ĝ(S)`. -/
theorem plancherel_identity {k : Nat} (f g : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => f x * g x) =
      ∑ S : Finset (Fin k), fourierCoeff f S * fourierCoeff g S := by
  calc
    uniformExpect (fun x => f x * g x)
        = uniformExpect (fun x =>
            ∑ S : Finset (Fin k), (fourierCoeff f S * chi S x) * g x) := by
            congr 1; funext x
            rw [fourier_expansion f x, Finset.sum_mul]
    _ = ∑ S : Finset (Fin k),
          uniformExpect (fun x => fourierCoeff f S * (g x * chi S x)) := by
            rw [uniformExpect_finset_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            congr 1; funext x; ring
    _ = ∑ S : Finset (Fin k), fourierCoeff f S * fourierCoeff g S := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [uniformExpect_mul_left]; rfl

/-- **Parseval's Identity (`parseval_identity`):**
`𝔼_x[f(x)^2] = ∑_S f̂(S)^2`. -/
theorem parseval_identity {k : Nat} (f : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => (f x) ^ 2) = ∑ S : Finset (Fin k), (fourierCoeff f S) ^ 2 := by
  have h := plancherel_identity f f
  simpa only [sq] using h

/-- For every `{±1}`-valued function `f`, the squared Fourier coefficients sum to `1`. -/
theorem parseval_signValued {k : Nat} {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f) :
    ∑ S : Finset (Fin k), (fourierCoeff f S) ^ 2 = 1 := by
  rw [← parseval_identity f]
  have h1 : (fun x => (f x) ^ 2) = fun _ => (1 : ℝ) := funext fun x => hf.sq_eq_one x
  rw [h1, uniformExpect_const]

/-- Flip coordinate `i` of bit vector `x : Fin k → Bool`. -/
def flipBit {k : Nat} (x : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` twice is the identity. -/
@[simp] theorem flipBit_flipBit {k : Nat} (x : Fin k → Bool) (i : Fin k) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipBit]
  · simp [flipBit, hj]

/-- Equivalence on `Fin k → Bool` given by flipping coordinate `i`. -/
def flipBitEquiv {k : Nat} (i : Fin k) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun x := flipBit x i
  invFun x := flipBit x i
  left_inv x := flipBit_flipBit x i
  right_inv x := flipBit_flipBit x i

/-- Action of `flipBit x i` on character `χ_S`: multiplies by `-1` if `i ∈ S`, else leaves
unchanged. -/
theorem chi_flipBit {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) (i : Fin k) :
    chi S (flipBit x i) = if i ∈ S then -chi S x else chi S x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    unfold chi
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest : ∏ j ∈ S.erase i, bitToSign (flipBit x i j) =
        ∏ j ∈ S.erase i, bitToSign (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipBit, hne]
    rw [hrest]
    simp [flipBit]
  · simp only [hi, ↓reduceIte]
    unfold chi
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [flipBit, hne]

/-- Coordinate influence `Inf_i(f) = (1/4) · 𝔼_x[(f(x) - f(x^{⊕ i}))^2]`. For `{±1}`-valued `f`,
this equals `Pr_x[f(x) ≠ f(x^{⊕ i})]`. -/
noncomputable def influence {k : Nat} (f : (Fin k → Bool) → ℝ) (i : Fin k) : ℝ :=
  (1 / 4) * uniformExpect (fun x => (f x - f (flipBit x i)) ^ 2)

/-- Total influence `I(f) = ∑_{i : Fin k} Inf_i(f)`. -/
noncomputable def totalInfluence {k : Nat} (f : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ i : Fin k, influence f i

/-- Fourier coefficient of `x ↦ f (flipBit x i)` at `S`. -/
theorem fourierCoeff_flipBit {k : Nat} (f : (Fin k → Bool) → ℝ) (i : Fin k)
    (S : Finset (Fin k)) :
    fourierCoeff (fun x => f (flipBit x i)) S =
      if i ∈ S then -fourierCoeff f S else fourierCoeff f S := by
  unfold fourierCoeff
  have h1 := uniformExpect_equiv (flipBitEquiv i) (fun x => f (flipBit x i) * chi S x)
  rw [← h1]
  have h2 : (fun x => f (flipBit (flipBitEquiv i x) i) * chi S (flipBitEquiv i x)) =
      fun x => if i ∈ S then -(f x * chi S x) else f x * chi S x := by
    funext x
    dsimp [flipBitEquiv]
    rw [flipBit_flipBit, chi_flipBit]
    split_ifs <;> ring
  rw [h2]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hneg : (fun x => -(f x * chi S x)) = fun x => (-1 : ℝ) * (f x * chi S x) := by
      funext x; ring
    rw [hneg, uniformExpect_mul_left]; ring
  · simp [hi]

/-- **Spectral Formula for Coordinate Influence (`influence_eq_fourier`):**
`Inf_i(f) = ∑_{S : i ∈ S} f̂(S)^2`. -/
theorem influence_eq_fourier {k : Nat} (f : (Fin k → Bool) → ℝ) (i : Fin k) :
    influence f i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S),
      (fourierCoeff f S) ^ 2 := by
  unfold influence
  rw [parseval_identity (fun x => f x - f (flipBit x i))]
  have hcoeff : ∀ S : Finset (Fin k),
      fourierCoeff (fun x => f x - f (flipBit x i)) S =
        if i ∈ S then 2 * fourierCoeff f S else 0 := by
    intro S
    have hlin : fourierCoeff (fun x => f x - f (flipBit x i)) S =
        fourierCoeff f S - fourierCoeff (fun x => f (flipBit x i)) S := by
      unfold fourierCoeff
      rw [← uniformExpect_sub]
      congr 1; funext x; ring
    rw [hlin, fourierCoeff_flipBit]
    split_ifs <;> ring
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hcoeff S]
  split_ifs <;> ring

/-- **Spectral Formula for Total Influence (`totalInfluence_eq_fourier`):**
`I(f) = ∑_S |S| · f̂(S)^2`. -/
theorem totalInfluence_eq_fourier {k : Nat} (f : (Fin k → Bool) → ℝ) :
    totalInfluence f = ∑ S : Finset (Fin k), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
  unfold totalInfluence
  calc
    ∑ i : Fin k, influence f i
        = ∑ i : Fin k, ∑ S : Finset (Fin k),
            if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [influence_eq_fourier, Finset.sum_filter]
    _ = ∑ S : Finset (Fin k), ∑ i : Fin k,
            if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin k), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ S) = S := by
              ext i; simp
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- **Poincaré's Inequality on the Boolean Cube (`poincare_inequality`):**
For every `f : (Fin k → Bool) → ℝ`, `Var(f) = 𝔼[f^2] - f̂(∅)^2 ≤ I(f)`. -/
theorem poincare_inequality {k : Nat} (f : (Fin k → Bool) → ℝ) :
    uniformExpect (fun x => (f x) ^ 2) - (fourierCoeff f ∅) ^ 2 ≤ totalInfluence f := by
  rw [parseval_identity f, totalInfluence_eq_fourier f]
  have hsplit :
      (∑ S : Finset (Fin k), (fourierCoeff f S) ^ 2) - (fourierCoeff f ∅) ^ 2 =
        ∑ S : Finset (Fin k), if S = ∅ then 0 else (fourierCoeff f S) ^ 2 := by
    have hmem : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Finset (Fin k))) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem]
    have h2 : ∑ S : Finset (Fin k), (if S = ∅ then 0 else (fourierCoeff f S) ^ 2) =
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), (fourierCoeff f S) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      simp only [hne, ↓reduceIte]
    rw [h2]; ring
  rw [hsplit]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte]
    have hpos : (1 : ℝ) ≤ (S.card : ℝ) := by
      have hc : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact_mod_cast hc
    nlinarith [sq_nonneg (fourierCoeff f S)]

/-- Poincaré's inequality specialized to `{±1}`-valued functions: `1 - f̂(∅)^2 ≤ I(f)`. -/
theorem poincare_signValued {k : Nat} {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f) :
    1 - (fourierCoeff f ∅) ^ 2 ≤ totalInfluence f := by
  have h := poincare_inequality f
  have h1 : uniformExpect (fun x => (f x) ^ 2) = 1 := by
    have hsq : (fun x => (f x) ^ 2) = fun _ => (1 : ℝ) := funext fun x => hf.sq_eq_one x
    rw [hsq, uniformExpect_const]
  linarith

/-- Pointwise order monotonicity for Boolean functions `g : (Fin k → Bool) → Bool`. -/
def IsMonotoneBool {k : Nat} (g : (Fin k → Bool) → Bool) : Prop :=
  ∀ x y : Fin k → Bool, (∀ i : Fin k, x i = true → y i = true) → g x = true → g y = true

/-- Pointwise order monotonicity for real-valued functions `f : (Fin k → Bool) → ℝ`. -/
def IsMonotoneReal {k : Nat} (f : (Fin k → Bool) → ℝ) : Prop :=
  ∀ x y : Fin k → Bool, (∀ i : Fin k, x i = true → y i = true) → f x ≤ f y

/-- Lifting a monotone Boolean function yields a monotone `{±1}`-valued real function. -/
theorem IsMonotoneBool.toReal {k : Nat} {g : (Fin k → Bool) → Bool} (hg : IsMonotoneBool g) :
    IsMonotoneReal (boolToSignFun g) := by
  intro x y hxy
  unfold boolToSignFun bitToSign
  cases hx : g x
  · cases hy : g y <;> norm_num
  · have hy : g y = true := hg x y hxy hx
    rw [hy]

/-- For every monotone Boolean function `g`, the degree-1 Fourier coefficient `ĝ({i})` equals
the coordinate influence `Inf_i(g)` (and is therefore nonnegative). -/
theorem monotone_fourierCoeff_singleton_eq_influence {k : Nat} {g : (Fin k → Bool) → Bool}
    (hg : IsMonotoneBool g) (i : Fin k) :
    fourierCoeff (boolToSignFun g) {i} = influence (boolToSignFun g) i := by
  have hmono : IsMonotoneReal (boolToSignFun g) := hg.toReal
  have hdiff : ∀ x : Fin k → Bool,
      bitToSign (x i) * (boolToSignFun g x - boolToSignFun g (flipBit x i)) =
        (1 / 2) * (boolToSignFun g x - boolToSignFun g (flipBit x i)) ^ 2 := by
    intro x
    cases hxi : x i
    · have hle : boolToSignFun g x ≤ boolToSignFun g (flipBit x i) := by
        apply hmono
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hxi] at hj; cases hj
        · simp [flipBit, hji, hj]
      rcases boolToSignFun_isSignValued g x with hx1 | hx1 <;>
        rcases boolToSignFun_isSignValued g (flipBit x i) with hx2 | hx2 <;>
        simp [bitToSign, hx1, hx2] at hle ⊢ <;> linarith
    · have hle : boolToSignFun g (flipBit x i) ≤ boolToSignFun g x := by
        apply hmono
        intro j hj
        by_cases hji : j = i
        · subst hji; exact hxi
        · simpa [flipBit, hji] using hj
      rcases boolToSignFun_isSignValued g x with hx1 | hx1 <;>
        rcases boolToSignFun_isSignValued g (flipBit x i) with hx2 | hx2 <;>
        simp [bitToSign, hx1, hx2] at hle ⊢ <;> linarith
  have hsym :
      uniformExpect (fun x => boolToSignFun g x * bitToSign (x i)) =
        (1 / 2) * uniformExpect (fun x =>
          bitToSign (x i) * (boolToSignFun g x - boolToSignFun g (flipBit x i))) := by
    have hflip :
        uniformExpect (fun x => boolToSignFun g (flipBit x i) * bitToSign (x i)) =
          -uniformExpect (fun x => boolToSignFun g x * bitToSign (x i)) := by
      have h1 := uniformExpect_equiv (flipBitEquiv i)
        (fun x => boolToSignFun g (flipBit x i) * bitToSign (x i))
      rw [← h1]
      have h2 : (fun x => boolToSignFun g (flipBit (flipBitEquiv i x) i) *
            bitToSign (flipBitEquiv i x i)) =
          fun x => (-1 : ℝ) * (boolToSignFun g x * bitToSign (x i)) := by
        funext x
        dsimp [flipBitEquiv]
        rw [flipBit_flipBit]
        simp [flipBit]
      rw [h2, uniformExpect_mul_left]; ring
    have hexp :
        uniformExpect (fun x =>
          bitToSign (x i) * (boolToSignFun g x - boolToSignFun g (flipBit x i))) =
        uniformExpect (fun x => boolToSignFun g x * bitToSign (x i)) -
          uniformExpect (fun x => boolToSignFun g (flipBit x i) * bitToSign (x i)) := by
      rw [← uniformExpect_sub]
      congr 1; funext x; ring
    rw [hexp, hflip]; ring
  unfold fourierCoeff influence
  simp only [chi_singleton]
  rw [hsym]
  have heq : (fun x => bitToSign (x i) * (boolToSignFun g x - boolToSignFun g (flipBit x i))) =
      fun x => (1 / 2) * (boolToSignFun g x - boolToSignFun g (flipBit x i)) ^ 2 :=
    funext hdiff
  rw [heq, uniformExpect_mul_left]; ring

/-- Splitting `uniformExpect` on `Fin (k + 1) → Bool` by the head bit `x 0`. -/
theorem uniformExpect_succ {k : Nat} (f : (Fin (k + 1) → Bool) → ℝ) :
    uniformExpect f =
      (1 / 2) * (uniformExpect (fun y : Fin k → Bool => f (Fin.cases false y)) +
        uniformExpect (fun y : Fin k → Bool => f (Fin.cases true y))) := by
  let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun p => Fin.cases p.1 p.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨b, y⟩ => by ext <;> rfl
      right_inv := fun x => by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i }
  unfold uniformExpect
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [pow_succ, mul_inv]
  ring

/-- **Harris–Kleitman / FKG Positive Correlation Inequality (`harris_fkg_monotone`):**
Any two monotone functions `f, g : (Fin k → Bool) → ℝ` are nonnegatively correlated under the
uniform measure: `𝔼[f · g] ≥ 𝔼[f] · 𝔼[g]`. -/
theorem harris_fkg_monotone {k : Nat} {f g : (Fin k → Bool) → ℝ}
    (hf : IsMonotoneReal f) (hg : IsMonotoneReal g) :
    uniformExpect f * uniformExpect g ≤ uniformExpect (fun x => f x * g x) := by
  induction k with
  | zero =>
      unfold uniformExpect
      have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => i.elim0
      simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
      exact le_refl _
  | succ k ih =>
      let f0 : (Fin k → Bool) → ℝ := fun y => f (Fin.cases false y)
      let f1 : (Fin k → Bool) → ℝ := fun y => f (Fin.cases true y)
      let g0 : (Fin k → Bool) → ℝ := fun y => g (Fin.cases false y)
      let g1 : (Fin k → Bool) → ℝ := fun y => g (Fin.cases true y)
      have hf0 : IsMonotoneReal f0 := fun x y hxy => hf _ _ (fun i =>
        Fin.cases (fun h => by cases h) (fun j hj => hxy j hj) i)
      have hf1 : IsMonotoneReal f1 := fun x y hxy => hf _ _ (fun i =>
        Fin.cases (fun _ => rfl) (fun j hj => hxy j hj) i)
      have hg0 : IsMonotoneReal g0 := fun x y hxy => hg _ _ (fun i =>
        Fin.cases (fun h => by cases h) (fun j hj => hxy j hj) i)
      have hg1 : IsMonotoneReal g1 := fun x y hxy => hg _ _ (fun i =>
        Fin.cases (fun _ => rfl) (fun j hj => hxy j hj) i)
      have hf_le : uniformExpect f0 ≤ uniformExpect f1 :=
        uniformExpect_mono fun y => hf _ _ (fun i => Fin.cases (fun h => by cases h) (fun _ h => h) i)
      have hg_le : uniformExpect g0 ≤ uniformExpect g1 :=
        uniformExpect_mono fun y => hg _ _ (fun i => Fin.cases (fun h => by cases h) (fun _ h => h) i)
      have h0 := ih hf0 hg0
      have h1 := ih hf1 hg1
      rw [uniformExpect_succ f, uniformExpect_succ g, uniformExpect_succ (fun x => f x * g x)]
      change (1 / 2) * (uniformExpect f0 + uniformExpect f1) *
          ((1 / 2) * (uniformExpect g0 + uniformExpect g1)) ≤
        (1 / 2) * (uniformExpect (fun y => f0 y * g0 y) + uniformExpect (fun y => f1 y * g1 y))
      nlinarith

end BooleanFourier

/-! ## Section 2: Noise Stability and `δ`-Random Restriction Expected Bias -/

section NoiseStabilityAndExpBias

/-- Bonami–Beckner `ρ`-correlated transition kernel on `{0, 1}^k`:
each coordinate independently stays equal with probability `(1 + ρ)/2` and flips with
probability `(1 - ρ)/2`. -/
noncomputable def noiseKernel {k : Nat} (ρ : ℝ) (x y : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- Bonami–Beckner noise operator `(T_ρ f)(x) = 𝔼_{y ~_ρ x}[f(y)]`. -/
noncomputable def noiseOp {k : Nat} (ρ : ℝ) (f : (Fin k → Bool) → ℝ) (x : Fin k → Bool) : ℝ :=
  ∑ y : Fin k → Bool, noiseKernel ρ x y * f y

/-- Noise stability `NoiseStab_ρ(f) = 𝔼_{x, y ~_ρ x}[f(x) · f(y)]`. -/
noncomputable def noiseStab {k : Nat} (ρ : ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  uniformExpect (fun x => f x * noiseOp ρ f x)

/-- `noiseKernel ρ x y ≥ 0` whenever `-1 ≤ ρ ≤ 1`. -/
theorem noiseKernel_nonneg {k : Nat} {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    (x y : Fin k → Bool) : 0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

/-- `noiseOp ρ` is linear in `f` (sum over a finite set). -/
theorem noiseOp_finset_sum {k : Nat} {ι : Type*} (s : Finset ι) (ρ : ℝ)
    (F : ι → (Fin k → Bool) → ℝ) (x : Fin k → Bool) :
    noiseOp ρ (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, noiseOp ρ (F a) x := by
  unfold noiseOp
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- `noiseOp ρ` commutes with left scalar multiplication. -/
theorem noiseOp_mul_left {k : Nat} (ρ c : ℝ) (f : (Fin k → Bool) → ℝ) (x : Fin k → Bool) :
    noiseOp ρ (fun y => c * f y) x = c * noiseOp ρ f x := by
  unfold noiseOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Character Eigenfunction Theorem (`noiseOp_chi`):**
`(T_ρ χ_S)(x) = ρ^{|S|} · χ_S(x)`. -/
theorem noiseOp_chi {k : Nat} (ρ : ℝ) (S : Finset (Fin k)) (x : Fin k → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel
  have hprod :
      ∑ y : Fin k → Bool,
        (∏ i : Fin k, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * chi S y =
      ∏ i : Fin k, ∑ b : Bool,
        (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
          (if i ∈ S then bitToSign b else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold chi
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [hprod]
  have hcoord : ∀ i : Fin k,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then bitToSign b else 1)) =
      if i ∈ S then ρ * bitToSign (x i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      cases x i <;> simp [bitToSign] <;> ring
    · simp only [hi, ↓reduceIte]
      cases x i <;> simp <;> ring
  calc
    ∏ i : Fin k, ∑ b : Bool,
        (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if i ∈ S then bitToSign b else 1)
        = ∏ i : Fin k, if i ∈ S then ρ * bitToSign (x i) else 1 :=
            Finset.prod_congr rfl fun i _ => hcoord i
    _ = ∏ i ∈ S, (ρ * bitToSign (x i)) := by
            rw [← Finset.prod_filter]
            refine Finset.prod_congr ?_ fun _ _ => rfl
            ext i; simp
    _ = ρ ^ S.card * chi S x := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
            rfl

/-- `noiseKernel ρ` is symmetric in `x` and `y`. -/
theorem noiseKernel_symm {k : Nat} (ρ : ℝ) (x y : Fin k → Bool) :
    noiseKernel ρ x y = noiseKernel ρ y x := by
  unfold noiseKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = y i <;> simp [h, eq_comm]

/-- `noiseOp ρ` fixes constant functions. -/
theorem noiseOp_const {k : Nat} (ρ c : ℝ) (x : Fin k → Bool) :
    noiseOp ρ (fun _ => c) x = c := by
  have h1 : noiseOp ρ (fun _ => (1 : ℝ)) x = 1 := by
    have hchi : (fun _ : Fin k → Bool => (1 : ℝ)) = chi (∅ : Finset (Fin k)) :=
      funext fun _ => (chi_empty _).symm
    rw [hchi, noiseOp_chi]
    simp
  calc
    noiseOp ρ (fun _ => c) x = noiseOp ρ (fun _ => c * (1 : ℝ)) x := by simp
    _ = c * noiseOp ρ (fun _ => (1 : ℝ)) x := noiseOp_mul_left ρ c _ x
    _ = c := by rw [h1, mul_one]

/-- `noiseOp ρ` preserves uniform expectation (`𝔼[T_ρ f] = 𝔼[f]`). -/
theorem uniformExpect_noiseOp {k : Nat} (ρ : ℝ) (f : (Fin k → Bool) → ℝ) :
    uniformExpect (noiseOp ρ f) = uniformExpect f := by
  unfold uniformExpect noiseOp
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have hsym : ∑ x : Fin k → Bool, noiseKernel ρ x y = 1 := by
    have h1 := noiseOp_const (k := k) ρ 1 y
    unfold noiseOp at h1
    simp only [mul_one] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => noiseKernel_symm ρ x y
  rw [hsym, one_mul]

/-- **Spectral Formula for Noise Stability (`noiseStab_eq_fourier`):**
`NoiseStab_ρ(f) = ∑_S ρ^{|S|} · f̂(S)^2`. -/
theorem noiseStab_eq_fourier {k : Nat} (ρ : ℝ) (f : (Fin k → Bool) → ℝ) :
    noiseStab ρ f = ∑ S : Finset (Fin k), ρ ^ S.card * (fourierCoeff f S) ^ 2 := by
  have hT : ∀ x : Fin k → Bool,
      noiseOp ρ f x = ∑ S : Finset (Fin k), (ρ ^ S.card * fourierCoeff f S) * chi S x := by
    intro x
    have hexp : f = fun y => ∑ S : Finset (Fin k), fourierCoeff f S * chi S y :=
      funext (fourier_expansion f)
    conv_lhs => rw [hexp]
    rw [noiseOp_finset_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [noiseOp_mul_left, noiseOp_chi]; ring
  have hTf_coeff : ∀ S : Finset (Fin k),
      fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
    intro S
    unfold fourierCoeff
    simp_rw [hT]
    calc
      uniformExpect (fun x => (∑ T : Finset (Fin k),
          (ρ ^ T.card * fourierCoeff f T) * chi T x) * chi S x)
          = uniformExpect (fun x => ∑ T : Finset (Fin k),
              (ρ ^ T.card * fourierCoeff f T) * (chi T x * chi S x)) := by
              congr 1; funext x; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin k),
            (ρ ^ T.card * fourierCoeff f T) * uniformExpect (fun x => chi T x * chi S x) := by
              rw [uniformExpect_finset_sum]
              refine Finset.sum_congr rfl fun T _ => uniformExpect_mul_left _ _
      _ = ρ ^ S.card * fourierCoeff f S := by
              simp only [chi_orthogonality]
              simp
  unfold noiseStab
  rw [plancherel_identity f (noiseOp ρ f)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hTf_coeff S]; ring

/-- Noise stability is nonnegative for every `ρ ≥ 0`. -/
theorem noiseStab_nonneg {k : Nat} {ρ : ℝ} (hρ : 0 ≤ ρ) (f : (Fin k → Bool) → ℝ) :
    0 ≤ noiseStab ρ f := by
  rw [noiseStab_eq_fourier]
  refine Finset.sum_nonneg fun S _ => by positivity

/-- Noise stability of any `{±1}`-valued function is at most `1` whenever `0 ≤ ρ ≤ 1`. -/
theorem noiseStab_le_one {k : Nat} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f) :
    noiseStab ρ f ≤ 1 := by
  rw [noiseStab_eq_fourier, ← parseval_signValued hf]
  refine Finset.sum_le_sum fun S _ => ?_
  have hp : ρ ^ S.card ≤ 1 := pow_le_one₀ hρ0 hρ1
  nlinarith [sq_nonneg (fourierCoeff f S)]

/-- Noise stability is monotone nondecreasing in `ρ` for `0 ≤ ρ₁ ≤ ρ₂`. -/
theorem noiseStab_mono {k : Nat} {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂)
    (f : (Fin k → Bool) → ℝ) :
    noiseStab ρ₁ f ≤ noiseStab ρ₂ f := by
  rw [noiseStab_eq_fourier, noiseStab_eq_fourier]
  refine Finset.sum_le_sum fun S _ => ?_
  have hp : ρ₁ ^ S.card ≤ ρ₂ ^ S.card := pow_le_pow_left₀ h0 hle S.card
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-- Reindexing `noiseStab` along any coordinate permutation `σ : Fin m ≃ Fin k`. -/
theorem noiseStab_reindex {m k : Nat} (σ : Fin m ≃ Fin k) (ρ : ℝ)
    (f : (Fin k → Bool) → ℝ) :
    noiseStab ρ (fun x : Fin m → Bool => f (x ∘ σ.symm)) = noiseStab ρ f := by
  let e : (Fin m → Bool) ≃ (Fin k → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  have he : ∀ x, x ∘ σ.symm = e x := fun _ => rfl
  unfold noiseStab
  simp_rw [he]
  rw [← uniformExpect_equiv e (fun x => f x * noiseOp ρ f x)]
  congr 1; funext x; congr 1
  unfold noiseOp
  rw [← Equiv.sum_comp e (fun y => noiseKernel ρ (e x) y * f y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold noiseKernel
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [e]

/-- Probability weight of a free-coordinate mask `A : Fin k → Bool` under `δ`-random
restrictions: each coordinate `i` is independently free (`A i = true`) with probability `δ`
and fixed (`A i = false`) with probability `1 - δ`. -/
def restrictProb {k : Nat} (δ : ℝ) (A : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if A i then δ else 1 - δ

/-- `restrictProb δ A ≥ 0` whenever `0 ≤ δ ≤ 1`. -/
theorem restrictProb_nonneg {k : Nat} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (A : Fin k → Bool) :
    0 ≤ restrictProb δ A := by
  unfold restrictProb
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

/-- The `δ`-random restriction mask weights sum to `1`. -/
theorem sum_restrictProb {k : Nat} (δ : ℝ) :
    ∑ A : Fin k → Bool, restrictProb δ A = 1 := by
  unfold restrictProb
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then δ else 1 - δ)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

/-- Blend a fixed assignment `z` with a free-coordinate assignment `u` according to mask `A`:
returns `u i` where `A i = true` and `z i` where `A i = false`. -/
def blend {k : Nat} (A z u : Fin k → Bool) : Fin k → Bool :=
  fun i => if A i then u i else z i

/-- Conditional expectation `𝔼_u[f(blend A z u)]` of `f` under restriction `(A, z)`. -/
noncomputable def restrictedMean {k : Nat} (f : (Fin k → Bool) → ℝ) (A z : Fin k → Bool) : ℝ :=
  uniformExpect (fun u => f (blend A z u))

/-- **Expected Bias under `δ`-Random Restrictions (`expBias`):**
`ExpBias_δ(f) = 𝔼_{ρ ~ R_δ}[|𝔼_u[f|_ρ(u)]|]`. -/
noncomputable def expBias {k : Nat} (δ : ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ A : Fin k → Bool, restrictProb δ A * uniformExpect (fun z => |restrictedMean f A z|)

/-- Second moment of the restricted bias:
`𝔼_{ρ ~ R_δ}[(𝔼_u[f|_ρ(u)])^2]`. -/
noncomputable def expBiasSq {k : Nat} (δ : ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ A : Fin k → Bool, restrictProb δ A * uniformExpect (fun z => (restrictedMean f A z) ^ 2)

/-- For any `{±1}`-valued function `f`, `|restrictedMean f A z| ≤ 1`. -/
theorem abs_restrictedMean_le_one {k : Nat} {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f)
    (A z : Fin k → Bool) : |restrictedMean f A z| ≤ 1 := by
  calc
    |restrictedMean f A z|
        ≤ uniformExpect (fun u => |f (blend A z u)|) := abs_uniformExpect_le _
    _ = uniformExpect (fun _ => (1 : ℝ)) := by
          congr 1; funext u; exact hf.abs_eq_one _
    _ = 1 := uniformExpect_const 1

/-- Restricted expectation of a Walsh–Fourier character `χ_S`: equals `χ_S(z)` if no coordinate
of `S` is left free (`∀ i ∈ S, A i = false`), and `0` otherwise. -/
theorem restrictedMean_chi {k : Nat} (S : Finset (Fin k)) (A z : Fin k → Bool) :
    restrictedMean (chi S) A z = if ∀ i ∈ S, A i = false then chi S z else 0 := by
  unfold restrictedMean
  have hchi : (fun u => chi S (blend A z u)) =
      fun u => ∏ i : Fin k, if i ∈ S then bitToSign (if A i then u i else z i) else 1 := by
    funext u
    unfold chi blend
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [hchi, uniformExpect_prod
    (fun i b => if i ∈ S then bitToSign (if A i then b else z i) else 1)]
  split_ifs with hA
  · have hprod : (∏ i : Fin k,
        ((if i ∈ S then bitToSign (if A i then false else z i) else 1) +
         (if i ∈ S then bitToSign (if A i then true else z i) else 1)) / 2) =
        ∏ i : Fin k, if i ∈ S then bitToSign (z i) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · have hAi : A i = false := hA i hi
        simp [hi, hAi]
      · simp [hi]
    rw [hprod]
    unfold chi
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  · push Not at hA
    rcases hA with ⟨i₀, hi₀, hAi₀⟩
    have hAi₀' : A i₀ = true := by cases h : A i₀ <;> simp_all
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀, hAi₀', bitToSign]

/-- Fourier expansion of `z ↦ restrictedMean f A z`: kills every subset `S` hitting `A`. -/
theorem restrictedMean_fourier {k : Nat} (f : (Fin k → Bool) → ℝ) (A z : Fin k → Bool) :
    restrictedMean f A z =
      ∑ S : Finset (Fin k),
        (if ∀ i ∈ S, A i = false then fourierCoeff f S else 0) * chi S z := by
  have h1 : f = fun x => ∑ S : Finset (Fin k), fourierCoeff f S * chi S x :=
    funext (fourier_expansion f)
  unfold restrictedMean
  conv_lhs => rw [h1]
  rw [uniformExpect_finset_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [uniformExpect_mul_left]
  change fourierCoeff f S * restrictedMean (chi S) A z = _
  rw [restrictedMean_chi]
  split_ifs <;> ring

/-- Second moment of `restrictedMean f A z` over uniform `z` equals the surviving Fourier weight. -/
theorem uniformExpect_restrictedMean_sq {k : Nat} (f : (Fin k → Bool) → ℝ) (A : Fin k → Bool) :
    uniformExpect (fun z => (restrictedMean f A z) ^ 2) =
      ∑ S : Finset (Fin k), if ∀ i ∈ S, A i = false then (fourierCoeff f S) ^ 2 else 0 := by
  rw [parseval_identity (fun z => restrictedMean f A z)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcoeff : fourierCoeff (fun z => restrictedMean f A z) S =
      if ∀ i ∈ S, A i = false then fourierCoeff f S else 0 := by
    unfold fourierCoeff
    simp_rw [restrictedMean_fourier]
    calc
      uniformExpect (fun z => (∑ T : Finset (Fin k),
          (if ∀ i ∈ T, A i = false then fourierCoeff f T else 0) * chi T z) * chi S z)
          = uniformExpect (fun z => ∑ T : Finset (Fin k),
              (if ∀ i ∈ T, A i = false then fourierCoeff f T else 0) * (chi T z * chi S z)) := by
              congr 1; funext z; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin k),
            (if ∀ i ∈ T, A i = false then fourierCoeff f T else 0) *
              uniformExpect (fun z => chi T z * chi S z) := by
              rw [uniformExpect_finset_sum]
              refine Finset.sum_congr rfl fun T _ => uniformExpect_mul_left _ _
      _ = if ∀ i ∈ S, A i = false then fourierCoeff f S else 0 := by
              simp only [chi_orthogonality]; simp
  rw [hcoeff]
  split_ifs <;> ring

/-- Probability under `restrictProb δ` that every coordinate in `S` is fixed (`A i = false`). -/
theorem sum_restrictProb_fixed {k : Nat} (δ : ℝ) (S : Finset (Fin k)) :
    ∑ A : Fin k → Bool,
      restrictProb δ A * (if ∀ i ∈ S, A i = false then (1 : ℝ) else 0) =
      (1 - δ) ^ S.card := by
  have hfactor : ∀ A : Fin k → Bool,
      restrictProb δ A * (if ∀ i ∈ S, A i = false then (1 : ℝ) else 0) =
        ∏ i : Fin k, if A i then (if i ∈ S then 0 else δ) else 1 - δ := by
    intro A
    unfold restrictProb
    split_ifs with hA
    · rw [mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hAi : A i = true
      · have hiS : i ∉ S := fun hi => by have := hA i hi; simp_all
        simp [hAi, hiS]
      · simp [hAi]
    · rw [mul_zero]
      push Not at hA
      rcases hA with ⟨i₀, hi₀, hAi₀⟩
      have hAi₀' : A i₀ = true := by cases h : A i₀ <;> simp_all
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hAi₀', hi₀]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum
    (fun (i : Fin k) (b : Bool) => if b then (if i ∈ S then (0 : ℝ) else δ) else 1 - δ)]
  have hcoord : ∀ i : Fin k,
      (∑ b : Bool, if b then (if i ∈ S then (0 : ℝ) else δ) else 1 - δ) =
        if i ∈ S then 1 - δ else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  calc
    ∏ i : Fin k, ∑ b : Bool, (if b then (if i ∈ S then (0 : ℝ) else δ) else 1 - δ)
        = ∏ i : Fin k, if i ∈ S then 1 - δ else 1 :=
            Finset.prod_congr rfl fun i _ => hcoord i
    _ = ∏ _i ∈ S, (1 - δ) := by
            rw [← Finset.prod_filter]
            refine Finset.prod_congr ?_ fun _ _ => rfl
            ext i; simp
    _ = (1 - δ) ^ S.card := by rw [Finset.prod_const]

/-- **Exact Spectral Identity for Second-Moment Restriction Bias (`expBiasSq_eq_fourier`):**
`𝔼_{ρ ~ R_δ}[(𝔼 f|_ρ)^2] = ∑_S (1 - δ)^{|S|} · f̂(S)^2`. -/
theorem expBiasSq_eq_fourier {k : Nat} (δ : ℝ) (f : (Fin k → Bool) → ℝ) :
    expBiasSq δ f = ∑ S : Finset (Fin k), (1 - δ) ^ S.card * (fourierCoeff f S) ^ 2 := by
  unfold expBiasSq
  simp_rw [uniformExpect_restrictedMean_sq]
  calc
    ∑ A : Fin k → Bool, restrictProb δ A *
        ∑ S : Finset (Fin k), (if ∀ i ∈ S, A i = false then (fourierCoeff f S) ^ 2 else 0)
        = ∑ A : Fin k → Bool, ∑ S : Finset (Fin k),
            (restrictProb δ A * (if ∀ i ∈ S, A i = false then (1 : ℝ) else 0)) *
              (fourierCoeff f S) ^ 2 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            split_ifs <;> ring
    _ = ∑ S : Finset (Fin k),
          (∑ A : Fin k → Bool, restrictProb δ A *
            (if ∀ i ∈ S, A i = false then (1 : ℝ) else 0)) * (fourierCoeff f S) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => by rw [← Finset.sum_mul]
    _ = ∑ S : Finset (Fin k), (1 - δ) ^ S.card * (fourierCoeff f S) ^ 2 := by
            refine Finset.sum_congr rfl fun S _ => by rw [sum_restrictProb_fixed]

/-- **Exact Second-Moment Noise Stability Identity (`expBiasSq_eq_noiseStab`):**
`𝔼_{ρ ~ R_δ}[(𝔼 f|_ρ)^2] = NoiseStab_{1 - δ}(f)`. -/
theorem expBiasSq_eq_noiseStab {k : Nat} (δ : ℝ) (f : (Fin k → Bool) → ℝ) :
    expBiasSq δ f = noiseStab (1 - δ) f := by
  rw [expBiasSq_eq_fourier, noiseStab_eq_fourier]

/-- `expBias δ f` is nonnegative whenever `0 ≤ δ ≤ 1`. -/
theorem expBias_nonneg {k : Nat} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (Fin k → Bool) → ℝ) : 0 ≤ expBias δ f := by
  unfold expBias
  refine Finset.sum_nonneg fun A _ => mul_nonneg (restrictProb_nonneg hδ0 hδ1 A) ?_
  exact uniformExpect_nonneg fun z => abs_nonneg _

/-- **Cauchy–Schwarz Noise Stability Bound (`expBias_sq_le_noiseStab`):**
For every `δ ∈ [0, 1]` and every `f : (Fin k → Bool) → ℝ`,
`ExpBias_δ(f)^2 ≤ ExpBiasSq_δ(f) = NoiseStab_{1 - δ}(f)`. -/
theorem expBias_sq_le_noiseStab {k : Nat} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (Fin k → Bool) → ℝ) :
    (expBias δ f) ^ 2 ≤ noiseStab (1 - δ) f := by
  rw [← expBiasSq_eq_noiseStab]
  unfold expBias expBiasSq
  let w : (Fin k → Bool) → ℝ := fun A => Real.sqrt (restrictProb δ A)
  let v : (Fin k → Bool) → ℝ := fun A =>
    Real.sqrt (restrictProb δ A) * uniformExpect (fun z => |restrictedMean f A z|)
  have hsum :
      (∑ A : Fin k → Bool, restrictProb δ A * uniformExpect (fun z => |restrictedMean f A z|)) =
        ∑ A : Fin k → Bool, w A * v A := by
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only [w, v]
    rw [← mul_assoc, Real.mul_self_sqrt (restrictProb_nonneg hδ0 hδ1 A)]
  rw [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k → Bool))) w v
  have hw2 : ∑ A : Fin k → Bool, (w A) ^ 2 = 1 := by
    have : ∀ A, (w A) ^ 2 = restrictProb δ A := fun A =>
      Real.sq_sqrt (restrictProb_nonneg hδ0 hδ1 A)
    simp_rw [this]
    exact sum_restrictProb δ
  have hv2 : ∑ A : Fin k → Bool, (v A) ^ 2 ≤
      ∑ A : Fin k → Bool, restrictProb δ A * uniformExpect (fun z => (restrictedMean f A z) ^ 2) := by
    refine Finset.sum_le_sum fun A _ => ?_
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (restrictProb_nonneg hδ0 hδ1 A)]
    refine mul_le_mul_of_nonneg_left ?_ (restrictProb_nonneg hδ0 hδ1 A)
    have hsq := uniformExpect_sq_le (fun z => |restrictedMean f A z|)
    simpa only [sq_abs] using hsq
  calc
    (∑ A : Fin k → Bool, w A * v A) ^ 2
        ≤ (∑ A : Fin k → Bool, (w A) ^ 2) * (∑ A : Fin k → Bool, (v A) ^ 2) := hcs
    _ = ∑ A : Fin k → Bool, (v A) ^ 2 := by rw [hw2, one_mul]
    _ ≤ ∑ A : Fin k → Bool,
          restrictProb δ A * uniformExpect (fun z => (restrictedMean f A z) ^ 2) := hv2

/-- **Square-Root Noise Stability Bound (`expBias_le_sqrt_noiseStab`):**
For every `δ ∈ [0, 1]` and `f : (Fin k → Bool) → ℝ`,
`ExpBias_δ(f) ≤ √(NoiseStab_{1 - δ}(f))`. -/
theorem expBias_le_sqrt_noiseStab {k : Nat} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (Fin k → Bool) → ℝ) :
    expBias δ f ≤ Real.sqrt (noiseStab (1 - δ) f) := by
  have hnn := expBias_nonneg hδ0 hδ1 f
  have hsq := expBias_sq_le_noiseStab hδ0 hδ1 f
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- **Lower Sandwich (`noiseStab_le_expBias`):**
For every `{±1}`-valued function `f` and `δ ∈ [0, 1]`,
`NoiseStab_{1 - δ}(f) ≤ ExpBias_δ(f)`. -/
theorem noiseStab_le_expBias {k : Nat} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : (Fin k → Bool) → ℝ} (hf : IsSignValued f) :
    noiseStab (1 - δ) f ≤ expBias δ f := by
  rw [← expBiasSq_eq_noiseStab]
  unfold expBiasSq expBias
  refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (restrictProb_nonneg hδ0 hδ1 A)
  refine uniformExpect_mono fun z => ?_
  have hle1 := abs_restrictedMean_le_one hf A z
  have hnn : 0 ≤ |restrictedMean f A z| := abs_nonneg _
  rw [← sq_abs]
  nlinarith

end NoiseStabilityAndExpBias

/-! ## Section 3: Canonical Combiners (`PARITY`, `OR`/`AND`, `Tribes`, `RecMaj3`, Composition) -/

section CanonicalCombiners

/-- `k`-bit parity function (`xor` fold across all coordinates). -/
def parityBool (k : Nat) (x : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (x i)) false

private theorem bitToSign_foldl_xor {α : Type*} (L : List α) (h : α → Bool) (init : Bool) :
    bitToSign (L.foldl (fun acc a => xor acc (h a)) init) =
      (-1 : ℝ) ^ L.length * bitToSign init * (L.map fun a => bitToSign (h a)).prod := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.length_cons, List.map_cons, List.prod_cons]
      rw [ih (xor init (h a)), bitToSign_xor, pow_succ]
      ring

/-- Sign encoding of `parityBool k` equals `-(-1)^k · χ_univ(x)`. -/
theorem boolToSignFun_parityBool (k : Nat) (x : Fin k → Bool) :
    boolToSignFun (parityBool k) x = -((-1 : ℝ) ^ k) * chi Finset.univ x := by
  unfold boolToSignFun parityBool
  rw [bitToSign_foldl_xor]
  have hlen : (List.finRange k).length = k := List.length_finRange
  have hprod : ((List.finRange k).map fun i => bitToSign (x i)).prod = chi Finset.univ x := by
    unfold chi
    rw [Fin.prod_univ_def]
  rw [hlen, hprod]
  simp [bitToSign]

/-- Every Fourier coefficient of `parityBool k` vanishes except at `S = Finset.univ`, where
`f̂(univ)^2 = 1`. -/
theorem parity_fourierCoeff (k : Nat) (S : Finset (Fin k)) :
    fourierCoeff (boolToSignFun (parityBool k)) S =
      if S = Finset.univ then -((-1 : ℝ) ^ k) else 0 := by
  unfold fourierCoeff
  have hfn : (fun x => boolToSignFun (parityBool k) x * chi S x) =
      fun x => -((-1 : ℝ) ^ k) * (chi Finset.univ x * chi S x) := by
    funext x; rw [boolToSignFun_parityBool]; ring
  rw [hfn, uniformExpect_mul_left, chi_orthogonality]
  by_cases hS : S = Finset.univ
  · subst hS; simp
  · have hne : (Finset.univ : Finset (Fin k)) ≠ S := Ne.symm hS
    simp [hS, hne]

/-- **Exact Noise Stability of `PARITY_k` (`parity_noiseStab`):**
`NoiseStab_ρ(PARITY_k) = ρ^k`. -/
theorem parity_noiseStab (k : Nat) (ρ : ℝ) :
    noiseStab ρ (boolToSignFun (parityBool k)) = ρ ^ k := by
  rw [noiseStab_eq_fourier]
  have hsum :
      ∑ S : Finset (Fin k), ρ ^ S.card * (fourierCoeff (boolToSignFun (parityBool k)) S) ^ 2 =
        ∑ S : Finset (Fin k), if S = Finset.univ then ρ ^ S.card else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [parity_fourierCoeff]
    split_ifs with hS
    · have hsq : (-((-1 : ℝ) ^ k)) ^ 2 = 1 := by
        rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq, mul_one]
    · simp
  rw [hsum]
  simp

/-- **Exact Expected Bias of `PARITY_k` (`parity_expBias`):**
For every `δ : ℝ`, `ExpBias_δ(PARITY_k) = (1 - δ)^k` (exponential decay in `k` for `δ ∈ (0, 1]`). -/
theorem parity_expBias (k : Nat) (δ : ℝ) :
    expBias δ (boolToSignFun (parityBool k)) = (1 - δ) ^ k := by
  have heq : expBias δ (boolToSignFun (parityBool k)) = (1 - δ) ^ k := by
    unfold expBias
    have hmean : ∀ A z, |restrictedMean (boolToSignFun (parityBool k)) A z| =
        if ∀ i ∈ (Finset.univ : Finset (Fin k)), A i = false then 1 else 0 := by
      intro A z
      have hfn : boolToSignFun (parityBool k) =
          fun x => -((-1 : ℝ) ^ k) * chi Finset.univ x := funext (boolToSignFun_parityBool k)
      unfold restrictedMean
      rw [hfn, uniformExpect_mul_left]
      change |(-((-1 : ℝ) ^ k)) * restrictedMean (chi Finset.univ) A z| = _
      rw [restrictedMean_chi]
      split_ifs with hA
      · rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact (chi_isSignValued Finset.univ).abs_eq_one z
      · simp
    simp_rw [hmean, uniformExpect_const]
    simpa using sum_restrictProb_fixed δ (Finset.univ : Finset (Fin k))
  exact heq

/-- `s`-bit logical `AND`. -/
def andBool (s : Nat) (x : Fin s → Bool) : Bool :=
  (List.finRange s).all x

/-- `s`-bit logical `OR`. -/
def orBool (s : Nat) (x : Fin s → Bool) : Bool :=
  (List.finRange s).any x

/-- `andBool s x = true` iff every bit `x i` is `true`. -/
theorem andBool_eq_true_iff {s : Nat} (x : Fin s → Bool) :
    andBool s x = true ↔ ∀ i : Fin s, x i = true := by
  unfold andBool
  simp [List.all_eq_true]

/-- `orBool s x = true` iff some bit `x i` is `true`. -/
theorem orBool_eq_true_iff {s : Nat} (x : Fin s → Bool) :
    orBool s x = true ↔ ∃ i : Fin s, x i = true := by
  unfold orBool
  simp [List.any_eq_true]

/-- Exact acceptance probability of `AND_s`: `2^{-s}`. -/
theorem andBool_acceptProb (s : Nat) :
    uniformExpect (fun x : Fin s → Bool => if andBool s x then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ s := by
  have hfn : (fun x : Fin s → Bool => if andBool s x then (1 : ℝ) else 0) =
      fun x => ∏ i : Fin s, if x i then (1 : ℝ) else 0 := by
    funext x
    by_cases hall : ∀ i : Fin s, x i = true
    · have ha : andBool s x = true := (andBool_eq_true_iff x).mpr hall
      simp only [ha, ↓reduceIte]
      symm; refine Finset.prod_eq_one fun i _ => by simp [hall i]
    · have ha : andBool s x = false := by
        cases h : andBool s x
        · rfl
        · exfalso; exact hall ((andBool_eq_true_iff x).mp h)
      rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hi₀' : x i₀ = false := by cases h : x i₀ <;> simp_all
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀'])
  rw [hfn, uniformExpect_prod (fun (_ : Fin s) (b : Bool) => if b then (1 : ℝ) else 0)]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- Exact acceptance probability of `OR_s`: `1 - 2^{-s}`. -/
theorem orBool_acceptProb (s : Nat) :
    uniformExpect (fun x : Fin s → Bool => if orBool s x then (1 : ℝ) else 0) =
      1 - (2 : ℝ)⁻¹ ^ s := by
  have hcompl : (fun x : Fin s → Bool => if orBool s x then (1 : ℝ) else 0) =
      fun x => 1 - if andBool s (fun i => !x i) then (1 : ℝ) else 0 := by
    funext x
    by_cases hex : ∃ i : Fin s, x i = true
    · have ho : orBool s x = true := (orBool_eq_true_iff x).mpr hex
      rcases hex with ⟨i₀, hi₀⟩
      have ha : andBool s (fun i => !x i) = false := by
        cases h : andBool s (fun i => !x i)
        · rfl
        · have := (andBool_eq_true_iff _).mp h i₀; simp [hi₀] at this
      simp [ho, ha]
    · have ho : orBool s x = false := by
        cases h : orBool s x
        · rfl
        · exfalso; exact hex ((orBool_eq_true_iff x).mp h)
      have ha : andBool s (fun i => !x i) = true := by
        rw [andBool_eq_true_iff]
        intro i
        cases hx : x i
        · rfl
        · exfalso; exact hex ⟨i, hx⟩
      simp [ho, ha]
  rw [hcompl, uniformExpect_sub, uniformExpect_const]
  let e : (Fin s → Bool) ≃ (Fin s → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  have heq : uniformExpect (fun x : Fin s → Bool => if andBool s (fun i => !x i) then (1 : ℝ) else 0) =
      uniformExpect (fun x : Fin s → Bool => if andBool s x then (1 : ℝ) else 0) :=
    uniformExpect_equiv e (fun x => if andBool s x then (1 : ℝ) else 0)
  rw [heq, andBool_acceptProb]

/-- Joint acceptance probability of `AND_s(x) ∧ AND_s(y)` under `ρ`-correlated inputs:
`((1 + ρ) / 4)^s`. -/
theorem andBool_joint_noise_prob (s : Nat) (ρ : ℝ) :
    uniformExpect (fun x : Fin s → Bool =>
      (if andBool s x then (1 : ℝ) else 0) *
        noiseOp ρ (fun y => if andBool s y then (1 : ℝ) else 0) x) =
      ((1 + ρ) / 4) ^ s := by
  have hstep : ∀ x : Fin s → Bool,
      noiseOp ρ (fun y => if andBool s y then (1 : ℝ) else 0) x =
        noiseKernel ρ x (fun _ => true) := by
    intro x
    unfold noiseOp
    have honly : ∀ y : Fin s → Bool,
        noiseKernel ρ x y * (if andBool s y then (1 : ℝ) else 0) =
          if y = (fun _ => true) then noiseKernel ρ x y else 0 := by
      intro y
      by_cases hy : y = fun _ => true
      · subst hy
        have ha : andBool s (fun _ => true) = true := (andBool_eq_true_iff _).mpr fun _ => rfl
        simp [ha]
      · have ha : andBool s y = false := by
          cases h : andBool s y
          · rfl
          · exfalso; exact hy (funext ((andBool_eq_true_iff y).mp h))
        simp [hy, ha]
    simp_rw [honly]
    simp
  simp_rw [hstep]
  have hprod : (fun x : Fin s → Bool =>
      (if andBool s x then (1 : ℝ) else 0) * noiseKernel ρ x (fun _ => true)) =
      fun x => ∏ i : Fin s, if x i then (1 + ρ) / 2 else 0 := by
    funext x
    by_cases hx : ∀ i : Fin s, x i = true
    · have ha : andBool s x = true := (andBool_eq_true_iff x).mpr hx
      simp only [ha, ↓reduceIte, one_mul]
      unfold noiseKernel
      refine Finset.prod_congr rfl fun i _ => by simp [hx i]
    · have ha : andBool s x = false := by
        cases h : andBool s x
        · rfl
        · exfalso; exact hx ((andBool_eq_true_iff x).mp h)
      rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
      push Not at hx
      rcases hx with ⟨i₀, hi₀⟩
      have hi₀' : x i₀ = false := by cases h : x i₀ <;> simp_all
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀'])
  rw [hprod, uniformExpect_prod (fun (_ : Fin s) (b : Bool) => if b then (1 + ρ) / 2 else 0)]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; ring

/-- Generic block composition `blockComp G H : (Fin (m * t) → Bool) → Bool` feeding `m`
disjoint `t`-bit blocks through `H` into `G`. -/
def blockComp {m t : Nat} (G : (Fin m → Bool) → Bool) (H : (Fin t → Bool) → Bool)
    (x : Fin (m * t) → Bool) : Bool :=
  G (fun i : Fin m => H (fun j : Fin t => x (finProdFinEquiv (i, j))))

/-- Block composition of two monotone Boolean functions is monotone. -/
theorem blockComp_monotone {m t : Nat} {G : (Fin m → Bool) → Bool} {H : (Fin t → Bool) → Bool}
    (hG : IsMonotoneBool G) (hH : IsMonotoneBool H) :
    IsMonotoneBool (blockComp G H) := by
  intro x y hxy hx
  exact hG _ _ (fun i hi => hH _ _ (fun j hj => hxy _ hj) hi) hx

/-- **Block Product Expectation Factorization (`uniformExpect_blockProd`):**
For `m` disjoint blocks of `t` bits, `𝔼_x[∏_i F_i(block_i(x))] = ∏_i 𝔼_{u}[F_i(u)]`. -/
theorem uniformExpect_blockProd {m t : Nat} (F : Fin m → (Fin t → Bool) → ℝ) :
    uniformExpect (fun x : Fin (m * t) → Bool =>
      ∏ i : Fin m, F i (fun j : Fin t => x (finProdFinEquiv (i, j)))) =
      ∏ i : Fin m, uniformExpect (F i) := by
  let e : (Fin m → Fin t → Bool) ≃ (Fin (m * t) → Bool) :=
    (Equiv.curry (Fin m) (Fin t) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  unfold uniformExpect
  rw [← Equiv.sum_comp e]
  have hcur : ∀ xs : Fin m → Fin t → Bool,
      (∏ i : Fin m, F i (fun j : Fin t => e xs (finProdFinEquiv (i, j)))) =
        ∏ i : Fin m, F i (xs i) := by
    intro xs
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; funext j
    simp [e]
  simp_rw [hcur, ← Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← inv_pow, ← pow_mul, mul_comm m t]

/-- **Noise-Operator Block Factorization (`noiseOp_blockProd`):**
For `m` disjoint blocks of `t` bits,
`T_ρ(∏_i F_i(block_i))(x) = ∏_i (T_ρ F_i)(block_i(x))`. -/
theorem noiseOp_blockProd {m t : Nat} (ρ : ℝ) (F : Fin m → (Fin t → Bool) → ℝ)
    (x : Fin (m * t) → Bool) :
    noiseOp ρ (fun y : Fin (m * t) → Bool =>
      ∏ i : Fin m, F i (fun j : Fin t => y (finProdFinEquiv (i, j)))) x =
      ∏ i : Fin m, noiseOp ρ (F i) (fun j : Fin t => x (finProdFinEquiv (i, j))) := by
  let e : (Fin m → Fin t → Bool) ≃ (Fin (m * t) → Bool) :=
    (Equiv.curry (Fin m) (Fin t) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  unfold noiseOp
  rw [← Equiv.sum_comp e]
  have hker : ∀ ys : Fin m → Fin t → Bool,
      noiseKernel ρ x (e ys) =
        ∏ i : Fin m, noiseKernel ρ (fun j : Fin t => x (finProdFinEquiv (i, j))) (ys i) := by
    intro ys
    unfold noiseKernel
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp [e]
  have hcur : ∀ ys : Fin m → Fin t → Bool,
      (∏ i : Fin m, F i (fun j : Fin t => e ys (finProdFinEquiv (i, j)))) =
        ∏ i : Fin m, F i (ys i) := by
    intro ys
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; funext j; simp [e]
  simp_rw [hker, hcur, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun (i : Fin m) (y : Fin t → Bool) =>
      noiseKernel ρ (fun j => x (finProdFinEquiv (i, j))) y * F i y)]

/-- Oddness predicate for Boolean functions: `H(¬x) = ¬H(x)`. -/
def IsOddBool {t : Nat} (H : (Fin t → Bool) → Bool) : Prop :=
  ∀ x : Fin t → Bool, H (fun i => !x i) = !H x

/-- Every odd Boolean function is exactly balanced (`𝔼[boolToSignFun H] = 0`). -/
theorem IsOddBool.balanced {t : Nat} {H : (Fin t → Bool) → Bool} (hH : IsOddBool H) :
    uniformExpect (boolToSignFun H) = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  have h1 := uniformExpect_equiv e (boolToSignFun H)
  have h2 : (fun x => boolToSignFun H (e x)) = fun x => (-1 : ℝ) * boolToSignFun H x := by
    funext x
    dsimp [e, boolToSignFun]
    rw [hH x, bitToSign_not]; ring
  rw [h2, uniformExpect_mul_left] at h1
  linarith

/-- For an odd Boolean function `H`, the joint indicator distribution of `(H(x), H(y))` under
`y ~_ρ x` matches the single-bit `ρ'`-correlated distribution with `ρ' = NoiseStab_ρ(H)`. -/
theorem IsOddBool.joint_bit_expect {t : Nat} {H : (Fin t → Bool) → Bool} (hH : IsOddBool H)
    (ρ : ℝ) (a b : Bool) :
    uniformExpect (fun x : Fin t → Bool =>
      (if H x = a then (1 : ℝ) else 0) *
        noiseOp ρ (fun y => if H y = b then (1 : ℝ) else 0) x) =
      (1 / 2) * (if a = b then (1 + noiseStab ρ (boolToSignFun H)) / 2
        else (1 - noiseStab ρ (boolToSignFun H)) / 2) := by
  have hind : ∀ (c : Bool) (x : Fin t → Bool),
      (if H x = c then (1 : ℝ) else 0) = (1 / 2) * (1 + bitToSign c * boolToSignFun H x) := by
    intro c x
    unfold boolToSignFun bitToSign
    cases H x <;> cases c <;> norm_num
  have hTlin : ∀ x : Fin t → Bool,
      noiseOp ρ (fun y => if H y = b then (1 : ℝ) else 0) x =
        (1 / 2) * (1 + bitToSign b * noiseOp ρ (boolToSignFun H) x) := by
    intro x
    have hfn : (fun y : Fin t → Bool => if H y = b then (1 : ℝ) else 0) =
        fun y => (1 / 2) * (1 + bitToSign b * boolToSignFun H y) := funext (hind b)
    rw [hfn, noiseOp_mul_left]
    congr 1
    have hadd : noiseOp ρ (fun y => (1 : ℝ) + bitToSign b * boolToSignFun H y) x =
        noiseOp ρ (fun _ => (1 : ℝ)) x + noiseOp ρ (fun y => bitToSign b * boolToSignFun H y) x := by
      unfold noiseOp
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, noiseOp_const, noiseOp_mul_left]
  have hTH_zero : uniformExpect (noiseOp ρ (boolToSignFun H)) = 0 := by
    rw [uniformExpect_noiseOp, hH.balanced]
  have hexpand :
      (fun x : Fin t → Bool =>
        (if H x = a then (1 : ℝ) else 0) *
          noiseOp ρ (fun y => if H y = b then (1 : ℝ) else 0) x) =
      fun x => (1 / 4) * (1 : ℝ) +
        ((1 / 4) * bitToSign a) * boolToSignFun H x +
        ((1 / 4) * bitToSign b) * noiseOp ρ (boolToSignFun H) x +
        ((1 / 4) * (bitToSign a * bitToSign b)) *
          (boolToSignFun H x * noiseOp ρ (boolToSignFun H) x) := by
    funext x
    rw [hind a x, hTlin x]; ring
  rw [hexpand, uniformExpect_add, uniformExpect_add, uniformExpect_add,
    uniformExpect_mul_left, uniformExpect_mul_left, uniformExpect_mul_left,
    uniformExpect_mul_left, uniformExpect_const, hH.balanced, hTH_zero]
  change (1 / 4) * 1 + (1 / 4) * bitToSign a * 0 + (1 / 4) * bitToSign b * 0 +
      (1 / 4) * (bitToSign a * bitToSign b) * noiseStab ρ (boolToSignFun H) = _
  cases a <;> cases b <;> simp [bitToSign] <;> ring

/-- **Exact Noise-Stability Composition Theorem (`noiseStab_blockComp_of_odd`):**
For ANY outer combiner `G : (Fin m → Bool) → Bool` and ANY odd inner combiner
`H : (Fin t → Bool) → Bool`,
`NoiseStab_ρ(G ∘ H^m) = NoiseStab_{NoiseStab_ρ(H)}(G)`. -/
theorem noiseStab_blockComp_of_odd {m t : Nat} (G : (Fin m → Bool) → Bool)
    {H : (Fin t → Bool) → Bool} (hH : IsOddBool H) (ρ : ℝ) :
    noiseStab ρ (boolToSignFun (blockComp G H)) =
      noiseStab (noiseStab ρ (boolToSignFun H)) (boolToSignFun G) := by
  have hdecomp : ∀ u : Fin m → Bool,
      boolToSignFun G u = ∑ a : Fin m → Bool,
        boolToSignFun G a * ∏ i : Fin m, if u i = a i then (1 : ℝ) else 0 := by
    intro u
    have hterm : ∀ a : Fin m → Bool,
        (∏ i : Fin m, if u i = a i then (1 : ℝ) else 0) = if a = u then 1 else 0 := by
      intro a
      by_cases hau : a = u
      · subst hau; simp
      · simp only [hau, ↓reduceIte]
        have hex : ∃ i, u i ≠ a i := by
          by_contra hall; push Not at hall; exact hau (funext fun i => (hall i).symm)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hterm]
    simp
  have hcomp_decomp : ∀ x : Fin (m * t) → Bool,
      boolToSignFun (blockComp G H) x =
        ∑ a : Fin m → Bool, boolToSignFun G a *
          ∏ i : Fin m, if H (fun j => x (finProdFinEquiv (i, j))) = a i then (1 : ℝ) else 0 :=
    fun x => hdecomp (fun i => H (fun j => x (finProdFinEquiv (i, j))))
  unfold noiseStab
  have hTcomp : ∀ x : Fin (m * t) → Bool,
      noiseOp ρ (boolToSignFun (blockComp G H)) x =
        ∑ b : Fin m → Bool, boolToSignFun G b *
          ∏ i : Fin m, noiseOp ρ (fun v => if H v = b i then (1 : ℝ) else 0)
            (fun j => x (finProdFinEquiv (i, j))) := by
    intro x
    conv_lhs => rw [show boolToSignFun (blockComp G H) =
      fun y => ∑ b : Fin m → Bool, boolToSignFun G b *
        ∏ i : Fin m, if H (fun j => y (finProdFinEquiv (i, j))) = b i then (1 : ℝ) else 0 from
      funext hcomp_decomp]
    rw [noiseOp_finset_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [noiseOp_mul_left]
    congr 1
    exact noiseOp_blockProd ρ (fun i v => if H v = b i then (1 : ℝ) else 0) x
  calc
    uniformExpect (fun x => boolToSignFun (blockComp G H) x *
        noiseOp ρ (boolToSignFun (blockComp G H)) x)
        = uniformExpect (fun x => ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
            (boolToSignFun G a * boolToSignFun G b) *
              ∏ i : Fin m,
                ((if H (fun j => x (finProdFinEquiv (i, j))) = a i then (1 : ℝ) else 0) *
                  noiseOp ρ (fun v => if H v = b i then (1 : ℝ) else 0)
                    (fun j => x (finProdFinEquiv (i, j))))) := by
            congr 1; funext x
            rw [hcomp_decomp x, hTcomp x, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    _ = ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
          (boolToSignFun G a * boolToSignFun G b) *
            ∏ i : Fin m, uniformExpect (fun u : Fin t → Bool =>
              (if H u = a i then (1 : ℝ) else 0) *
                noiseOp ρ (fun v => if H v = b i then (1 : ℝ) else 0) u) := by
            rw [uniformExpect_finset_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [uniformExpect_finset_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [uniformExpect_mul_left]
            congr 1
            exact uniformExpect_blockProd (fun i u =>
              (if H u = a i then (1 : ℝ) else 0) *
                noiseOp ρ (fun v => if H v = b i then (1 : ℝ) else 0) u)
    _ = ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
          (boolToSignFun G a * boolToSignFun G b) *
            (((2 : ℝ) ^ m)⁻¹ * noiseKernel (noiseStab ρ (boolToSignFun H)) a b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            congr 1
            simp_rw [hH.joint_bit_expect ρ]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            unfold noiseKernel
            rw [one_div, inv_pow]
    _ = uniformExpect (fun a => boolToSignFun G a *
          noiseOp (noiseStab ρ (boolToSignFun H)) (boolToSignFun G) a) := by
            unfold uniformExpect noiseOp
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring

/-- **Ben-Or–Linial `Tribes_{r, s}` (`OR_r ∘ AND_s`):**
disjunction of `r` disjoint tribes each of width `s` (`r * s` total variables). -/
def tribesBool (r s : Nat) : (Fin (r * s) → Bool) → Bool :=
  blockComp (orBool r) (andBool s)

/-- Dual `Tribes_{r, s}` (`AND_r ∘ OR_s`), obtained by De Morgan duality from `tribesBool r s`. -/
def andOrTribesBool (r s : Nat) : (Fin (r * s) → Bool) → Bool :=
  blockComp (andBool r) (orBool s)

/-- `tribesBool r s` is monotone. -/
theorem tribesBool_monotone (r s : Nat) : IsMonotoneBool (tribesBool r s) := by
  refine blockComp_monotone ?_ ?_
  · intro x y hxy hx
    rw [orBool_eq_true_iff] at hx ⊢
    rcases hx with ⟨i, hi⟩
    exact ⟨i, hxy i hi⟩
  · intro x y hxy hx
    rw [andBool_eq_true_iff] at hx ⊢
    exact fun i => hxy i (hx i)

/-- `andOrTribesBool r s` is monotone. -/
theorem andOrTribesBool_monotone (r s : Nat) : IsMonotoneBool (andOrTribesBool r s) := by
  refine blockComp_monotone ?_ ?_
  · intro x y hxy hx
    rw [andBool_eq_true_iff] at hx ⊢
    exact fun i => hxy i (hx i)
  · intro x y hxy hx
    rw [orBool_eq_true_iff] at hx ⊢
    rcases hx with ⟨i, hi⟩
    exact ⟨i, hxy i hi⟩

/-- Exact acceptance probability of `tribesBool r s`: `1 - (1 - 2^{-s})^r`. -/
theorem tribesBool_acceptProb (r s : Nat) :
    uniformExpect (fun x : Fin (r * s) → Bool => if tribesBool r s x then (1 : ℝ) else 0) =
      1 - (1 - (2 : ℝ)⁻¹ ^ s) ^ r := by
  have hcompl : (fun x : Fin (r * s) → Bool => if tribesBool r s x then (1 : ℝ) else 0) =
      fun x => 1 - ∏ i : Fin r,
        if andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) then (0 : ℝ) else 1 := by
    funext x
    by_cases hex : ∃ i : Fin r, andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) = true
    · have ho : tribesBool r s x = true := (orBool_eq_true_iff _).mpr hex
      simp only [ho, ↓reduceIte]
      rcases hex with ⟨i₀, hi₀⟩
      have h0 : (∏ i : Fin r,
          if andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      linarith
    · have ho : tribesBool r s x = false := by
        cases h : tribesBool r s x
        · rfl
        · exfalso; exact hex ((orBool_eq_true_iff _).mp h)
      simp only [ho, Bool.false_eq_true, ↓reduceIte]
      have h1 : (∏ i : Fin r,
          if andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        have hf : andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) = false := by
          cases h : andBool s (fun j : Fin s => x (finProdFinEquiv (i, j)))
          · rfl
          · exfalso; exact hex ⟨i, h⟩
        simp [hf]
      linarith
  rw [hcompl, uniformExpect_sub, uniformExpect_const,
    uniformExpect_blockProd (fun (_ : Fin r) (u : Fin s → Bool) =>
      if andBool s u then (0 : ℝ) else 1)]
  congr 1
  have hsingle : uniformExpect (fun u : Fin s → Bool => if andBool s u then (0 : ℝ) else 1) =
      1 - (2 : ℝ)⁻¹ ^ s := by
    have hsub : (fun u : Fin s → Bool => if andBool s u then (0 : ℝ) else 1) =
        fun u => 1 - if andBool s u then (1 : ℝ) else 0 := by
      funext u; cases andBool s u <;> norm_num
    rw [hsub, uniformExpect_sub, uniformExpect_const, andBool_acceptProb]
  simp [hsingle]

/-- **Exact Closed-Form Noise Stability of `Tribes_{r, s}` (`tribes_noiseStab_eq`):**
`NoiseStab_ρ(Tribes_{r, s}) = 1 - 4 (1 - 2^{-s})^r + 4 (1 - 2 · 2^{-s} + ((1 + ρ)/4)^s)^r`. -/
theorem tribes_noiseStab_eq (r s : Nat) (ρ : ℝ) :
    noiseStab ρ (boolToSignFun (tribesBool r s)) =
      1 - 4 * (1 - (2 : ℝ)⁻¹ ^ s) ^ r +
        4 * (1 - 2 * (2 : ℝ)⁻¹ ^ s + ((1 + ρ) / 4) ^ s) ^ r := by
  let h : (Fin (r * s) → Bool) → ℝ := fun x => if tribesBool r s x then 0 else 1
  have hsign : boolToSignFun (tribesBool r s) = fun x => 1 - 2 * h x := by
    funext x; dsimp [h, boolToSignFun, bitToSign]
    cases tribesBool r s x <;> norm_num
  have hh_prod : h = fun x => ∏ i : Fin r,
      (if andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) := by
    funext x
    change (if tribesBool r s x then (0 : ℝ) else 1) = _
    by_cases hex : ∃ i : Fin r, andBool s (fun j => x (finProdFinEquiv (i, j))) = true
    · have ht : tribesBool r s x = true := (orBool_eq_true_iff _).mpr hex
      simp only [ht, ↓reduceIte]
      rcases hex with ⟨i₀, hi₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    · have hf : tribesBool r s x = false := by
        cases hc : tribesBool r s x
        · rfl
        · exfalso; exact hex ((orBool_eq_true_iff _).mp hc)
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      symm; refine Finset.prod_eq_one fun i _ => ?_
      have hi : andBool s (fun j => x (finProdFinEquiv (i, j))) = false := by
        cases hc : andBool s (fun j => x (finProdFinEquiv (i, j)))
        · rfl
        · exfalso; exact hex ⟨i, hc⟩
      simp [hi]
  have hEh : uniformExpect h = (1 - (2 : ℝ)⁻¹ ^ s) ^ r := by
    have hsub : h = fun x => 1 - if tribesBool r s x then (1 : ℝ) else 0 := by
      funext x; dsimp [h]; cases tribesBool r s x <;> norm_num
    rw [hsub, uniformExpect_sub, uniformExpect_const, tribesBool_acceptProb]; ring
  have hTsingle : ∀ u : Fin s → Bool,
      noiseOp ρ (fun v => if andBool s v then (0 : ℝ) else 1) u =
        1 - noiseOp ρ (fun v => if andBool s v then (1 : ℝ) else 0) u := by
    intro u
    have hsub : (fun v : Fin s → Bool => if andBool s v then (0 : ℝ) else 1) =
        fun v => (1 : ℝ) + (-1 : ℝ) * (if andBool s v then (1 : ℝ) else 0) := by
      funext v; cases andBool s v <;> norm_num
    rw [hsub]
    have hadd : noiseOp ρ (fun v : Fin s → Bool =>
          (1 : ℝ) + (-1 : ℝ) * (if andBool s v then (1 : ℝ) else 0)) u =
        noiseOp ρ (fun _ => (1 : ℝ)) u +
          noiseOp ρ (fun v => (-1 : ℝ) * (if andBool s v then (1 : ℝ) else 0)) u := by
      unfold noiseOp; simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, noiseOp_const, noiseOp_mul_left]; ring
  have hEhh : uniformExpect (fun x => h x * noiseOp ρ h x) =
      (1 - 2 * (2 : ℝ)⁻¹ ^ s + ((1 + ρ) / 4) ^ s) ^ r := by
    rw [hh_prod]
    have hfn : (fun x : Fin (r * s) → Bool =>
        (∏ i : Fin r,
          if andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) *
          noiseOp ρ (fun y => ∏ i : Fin r,
            if andBool s (fun j : Fin s => y (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) x) =
        fun x => ∏ i : Fin r,
          ((if andBool s (fun j : Fin s => x (finProdFinEquiv (i, j))) then (0 : ℝ) else 1) *
            noiseOp ρ (fun v => if andBool s v then (0 : ℝ) else 1)
              (fun j : Fin s => x (finProdFinEquiv (i, j)))) := by
      funext x
      rw [noiseOp_blockProd ρ
        (fun (_ : Fin r) (v : Fin s → Bool) => if andBool s v then (0 : ℝ) else 1) x,
        ← Finset.prod_mul_distrib]
    rw [hfn, uniformExpect_blockProd (fun (_ : Fin r) (u : Fin s → Bool) =>
      (if andBool s u then (0 : ℝ) else 1) *
        noiseOp ρ (fun v => if andBool s v then (0 : ℝ) else 1) u)]
    have h1block :
        uniformExpect (fun u : Fin s → Bool =>
          (if andBool s u then (0 : ℝ) else 1) *
            noiseOp ρ (fun v => if andBool s v then (0 : ℝ) else 1) u) =
          1 - 2 * (2 : ℝ)⁻¹ ^ s + ((1 + ρ) / 4) ^ s := by
      simp_rw [hTsingle]
      have hexp : (fun u : Fin s → Bool =>
          (if andBool s u then (0 : ℝ) else 1) *
            (1 - noiseOp ρ (fun v => if andBool s v then (1 : ℝ) else 0) u)) =
          fun u => (1 : ℝ) - (if andBool s u then (1 : ℝ) else 0) -
            noiseOp ρ (fun v => if andBool s v then (1 : ℝ) else 0) u +
            (if andBool s u then (1 : ℝ) else 0) *
              noiseOp ρ (fun v => if andBool s v then (1 : ℝ) else 0) u := by
        funext u; cases andBool s u <;> simp
      rw [hexp, uniformExpect_add, uniformExpect_sub, uniformExpect_sub, uniformExpect_const,
        andBool_acceptProb, andBool_joint_noise_prob, uniformExpect_noiseOp, andBool_acceptProb]
      ring
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1block]
  have hETh : uniformExpect (noiseOp ρ h) = uniformExpect h := uniformExpect_noiseOp ρ h
  have hTsign : ∀ x, noiseOp ρ (boolToSignFun (tribesBool r s)) x = 1 - 2 * noiseOp ρ h x := by
    intro x
    rw [hsign]
    have hsub : noiseOp ρ (fun y => (1 : ℝ) - 2 * h y) x =
        noiseOp ρ (fun _ => (1 : ℝ)) x - noiseOp ρ (fun y => 2 * h y) x := by
      unfold noiseOp; simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, noiseOp_const, noiseOp_mul_left]
  unfold noiseStab
  simp_rw [hTsign]
  rw [hsign]
  have hexpand : (fun x => (1 - 2 * h x) * (1 - 2 * noiseOp ρ h x)) =
      fun x => (1 : ℝ) - 2 * h x - 2 * noiseOp ρ h x + 4 * (h x * noiseOp ρ h x) := by
    funext x; ring
  rw [hexpand, uniformExpect_add, uniformExpect_sub, uniformExpect_sub, uniformExpect_const,
    uniformExpect_mul_left, uniformExpect_mul_left, uniformExpect_mul_left,
    hETh, hEh, hEhh]
  ring

/-- De Morgan duality between `andOrTribesBool r s` (`AND_r ∘ OR_s`) and `tribesBool r s`
(`OR_r ∘ AND_s`): `AND_r(OR_s(x)) = ¬ OR_r(AND_s(¬x))`. -/
theorem andOrTribesBool_eq_not_tribes (r s : Nat) (x : Fin (r * s) → Bool) :
    andOrTribesBool r s x = !tribesBool r s (fun i => !x i) := by
  cases h : andOrTribesBool r s x
  · symm; rw [Bool.not_eq_false']
    by_contra hne
    have hfalse : tribesBool r s (fun i => !x i) = false := by
      cases hc : tribesBool r s (fun i => !x i) <;> simp_all
    have htrue : andOrTribesBool r s x = true := by
      rw [andOrTribesBool, blockComp, andBool_eq_true_iff]
      intro i
      rw [orBool_eq_true_iff]
      by_contra hno
      push Not at hno
      have hi : andBool s (fun j : Fin s => !x (finProdFinEquiv (i, j))) = true := by
        rw [andBool_eq_true_iff]
        intro j
        have hj : x (finProdFinEquiv (i, j)) = false := by
          cases hc : x (finProdFinEquiv (i, j)) <;> simp_all
        simp [hj]
      have ht : tribesBool r s (fun i => !x i) = true :=
        (orBool_eq_true_iff _).mpr ⟨i, hi⟩
      rw [ht] at hfalse; cases hfalse
    rw [htrue] at h; cases h
  · symm; rw [Bool.not_eq_true']
    cases ht : tribesBool r s (fun i => !x i)
    · rfl
    · exfalso
      rcases (orBool_eq_true_iff _).mp ht with ⟨i, hi⟩
      have hall := (andBool_eq_true_iff _).mp hi
      have ha := (andBool_eq_true_iff _).mp h i
      rcases (orBool_eq_true_iff _).mp ha with ⟨j, hj⟩
      have := hall j
      simp [hj] at this

/-- Exact acceptance probability of `andOrTribesBool r s` (`AND_r ∘ OR_s`): `(1 - 2^{-s})^r`. -/
theorem andOrTribesBool_acceptProb (r s : Nat) :
    uniformExpect (fun x : Fin (r * s) → Bool => if andOrTribesBool r s x then (1 : ℝ) else 0) =
      (1 - (2 : ℝ)⁻¹ ^ s) ^ r := by
  let e : (Fin (r * s) → Bool) ≃ (Fin (r * s) → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  have hrew : (fun x : Fin (r * s) → Bool => if andOrTribesBool r s x then (1 : ℝ) else 0) =
      fun x => 1 - if tribesBool r s (e x) then (1 : ℝ) else 0 := by
    funext x
    rw [andOrTribesBool_eq_not_tribes]
    dsimp [e]
    cases tribesBool r s (fun i => !x i) <;> norm_num
  rw [hrew, uniformExpect_sub, uniformExpect_const,
    uniformExpect_equiv e (fun x => if tribesBool r s x then (1 : ℝ) else 0),
    tribesBool_acceptProb]
  ring

/-- Dual `Tribes` (`AND_r ∘ OR_s`) has the exact same noise stability as `OR_r ∘ AND_s`. -/
theorem andOrTribes_noiseStab_eq (r s : Nat) (ρ : ℝ) :
    noiseStab ρ (boolToSignFun (andOrTribesBool r s)) =
      noiseStab ρ (boolToSignFun (tribesBool r s)) := by
  let e : (Fin (r * s) → Bool) ≃ (Fin (r * s) → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  have hsign : ∀ x, boolToSignFun (andOrTribesBool r s) x =
      -boolToSignFun (tribesBool r s) (e x) := by
    intro x
    unfold boolToSignFun
    rw [andOrTribesBool_eq_not_tribes, bitToSign_not]
    rfl
  have hker : ∀ x y, noiseKernel ρ x (e y) = noiseKernel ρ (e x) y := by
    intro x y
    unfold noiseKernel
    refine Finset.prod_congr rfl fun i _ => ?_
    change (if x i = !y i then (1 + ρ) / 2 else (1 - ρ) / 2) =
      if (!x i) = y i then (1 + ρ) / 2 else (1 - ρ) / 2
    have hiff : (x i = !y i) ↔ ((!x i) = y i) := by cases x i <;> cases y i <;> decide
    simp only [hiff]
  unfold noiseStab
  rw [← uniformExpect_equiv e (fun x => boolToSignFun (tribesBool r s) x *
    noiseOp ρ (boolToSignFun (tribesBool r s)) x)]
  congr 1; funext x
  rw [hsign x]
  have hT : noiseOp ρ (boolToSignFun (andOrTribesBool r s)) x =
      -noiseOp ρ (boolToSignFun (tribesBool r s)) (e x) := by
    unfold noiseOp
    rw [← Equiv.sum_comp e (fun y => noiseKernel ρ x y * boolToSignFun (andOrTribesBool r s) y)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hee : e (e y) = y := e.left_inv y
    rw [hsign (e y), hee, hker x y]
    ring
  rw [hT]; ring

/-- Elementary Bernoulli lower bound: `(1 + x)^n ≥ 1 + n * x` for `x ≥ -1`. -/
theorem bernoulli_ge {x : ℝ} (hx : -1 ≤ x) (n : Nat) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      push_cast
      have h1 : 0 ≤ 1 + x := by linarith
      have h2 : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1
      have h3 : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
      nlinarith

/-- Elementary telescoping power difference bound: for `0 ≤ c ≤ b ≤ 1`,
`b^r - c^r ≤ r * (b - c)`. -/
theorem pow_sub_pow_le_mul {c b : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hb1 : b ≤ 1) (r : Nat) :
    b ^ r - c ^ r ≤ (r : ℝ) * (b - c) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, pow_succ]
      push_cast
      have hbr : b ^ r ≤ 1 := pow_le_one₀ (le_trans hc0 hcb) hb1
      have hcr : 0 ≤ c ^ r := pow_nonneg hc0 r
      have hbc : 0 ≤ b - c := by linarith
      have h1 : (b ^ r - c ^ r) * b ≤ (r : ℝ) * (b - c) * 1 := by
        have hnn : 0 ≤ b ^ r - c ^ r := sub_nonneg.mpr (pow_le_pow_left₀ hc0 hcb r)
        calc
          (b ^ r - c ^ r) * b ≤ (r : ℝ) * (b - c) * b :=
            mul_le_mul_of_nonneg_right ih (le_trans hc0 hcb)
          _ ≤ (r : ℝ) * (b - c) * 1 :=
            mul_le_mul_of_nonneg_left hb1 (mul_nonneg (Nat.cast_nonneg r) hbc)
      have h2 : c ^ r * (b - c) ≤ 1 * (b - c) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 (le_trans hcb hb1)) hbc
      nlinarith

/-- For every `s ≥ 1`, `(1 - 2^{-s})^{2^s} ≤ 1/2`. -/
theorem one_sub_inv_pow_two_pow_le_half {s : Nat} (hs : 1 ≤ s) :
    (1 - (2 : ℝ)⁻¹ ^ s) ^ (2 ^ s) ≤ 1 / 2 := by
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ s := by positivity
  have hinv_le : (2 : ℝ)⁻¹ ^ s ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
      exact_mod_cast this
    rw [inv_pow]
    exact (inv_le_comm₀ h2s_pos (by norm_num)).mpr (by linarith)
  have hbern : (2 : ℝ) ≤ (1 + (2 : ℝ)⁻¹ ^ s) ^ (2 ^ s) := by
    have h := bernoulli_ge (x := (2 : ℝ)⁻¹ ^ s) (by linarith) (2 ^ s)
    have hmul : ((2 ^ s : Nat) : ℝ) * (2 : ℝ)⁻¹ ^ s = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow]
      field_simp [h2s_pos.ne']
    linarith
  have hprod : (1 - (2 : ℝ)⁻¹ ^ s) ^ (2 ^ s) * (1 + (2 : ℝ)⁻¹ ^ s) ^ (2 ^ s) ≤ 1 := by
    rw [← mul_pow]
    have hbase : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ s) * (1 + (2 : ℝ)⁻¹ ^ s) := by nlinarith
    have hle1 : (1 - (2 : ℝ)⁻¹ ^ s) * (1 + (2 : ℝ)⁻¹ ^ s) ≤ 1 := by nlinarith
    exact pow_le_one₀ hbase hle1
  have hnn : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ s) ^ (2 ^ s) := pow_nonneg (by linarith) _
  nlinarith

/-- Explicit tribe count `balancedTribesR s`: the smallest `r : Nat` such that
`(1 - 2^{-s})^r ≤ 1/2` (computed constructively over `ℚ`). -/
def balancedTribesR (s : Nat) : Nat :=
  let rec go (fuel r : Nat) : Nat :=
    match fuel with
    | 0 => r
    | fuel' + 1 =>
        if (1 - ((2 : ℚ) ^ s)⁻¹) ^ r ≤ (1 / 2 : ℚ) then r else go fuel' (r + 1)
  go (2 ^ s) 1

private theorem balancedTribesR_go_spec (s : Nat) (fuel r : Nat)
    (hdone : (1 - ((2 : ℚ) ^ s)⁻¹) ^ (r + fuel) ≤ (1 / 2 : ℚ))
    (hprev : ∀ t, 1 ≤ t → t < r → (1 / 2 : ℚ) < (1 - ((2 : ℚ) ^ s)⁻¹) ^ t) :
    let res := balancedTribesR.go s fuel r
    r ≤ res ∧ res ≤ r + fuel ∧
      (1 - ((2 : ℚ) ^ s)⁻¹) ^ res ≤ (1 / 2 : ℚ) ∧
      (∀ t, 1 ≤ t → t < res → (1 / 2 : ℚ) < (1 - ((2 : ℚ) ^ s)⁻¹) ^ t) := by
  induction fuel generalizing r with
  | zero =>
      dsimp only [balancedTribesR.go]
      exact ⟨le_refl r, by omega, by simpa using hdone, hprev⟩
  | succ fuel' ih =>
      dsimp only [balancedTribesR.go]
      split_ifs with hle
      · exact ⟨le_refl r, by omega, hle, hprev⟩
      · have hgt : (1 / 2 : ℚ) < (1 - ((2 : ℚ) ^ s)⁻¹) ^ r := lt_of_not_ge hle
        have hdone' : (1 - ((2 : ℚ) ^ s)⁻¹) ^ ((r + 1) + fuel') ≤ (1 / 2 : ℚ) := by
          have : (r + 1) + fuel' = r + (fuel' + 1) := by omega
          rwa [this]
        have hprev' : ∀ t, 1 ≤ t → t < r + 1 → (1 / 2 : ℚ) < (1 - ((2 : ℚ) ^ s)⁻¹) ^ t := by
          intro t ht1 htr
          by_cases heq : t = r
          · subst heq; exact hgt
          · exact hprev t ht1 (by omega)
        have hrec := ih (r + 1) hdone' hprev'
        exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2⟩

/-- Exact bounds on `balancedTribesR s` for `s ≥ 1`: `1 ≤ r ≤ 2^s` and
`0 ≤ 1 - 2 * (1 - 2^{-s})^r ≤ 2^{-s}`. -/
theorem balancedTribesR_spec {s : Nat} (hs : 1 ≤ s) :
    let r := balancedTribesR s
    1 ≤ r ∧ r ≤ 2 ^ s ∧
      0 ≤ 1 - 2 * (1 - (2 : ℝ)⁻¹ ^ s) ^ r ∧
      1 - 2 * (1 - (2 : ℝ)⁻¹ ^ s) ^ r ≤ (2 : ℝ)⁻¹ ^ s := by
  have hbase_real : (1 - (2 : ℝ)⁻¹ ^ s) ^ (2 ^ s) ≤ 1 / 2 := one_sub_inv_pow_two_pow_le_half hs
  have hbase_q : (1 - ((2 : ℚ) ^ s)⁻¹) ^ (2 ^ s) ≤ (1 / 2 : ℚ) := by
    have hcast : (((1 - ((2 : ℚ) ^ s)⁻¹) ^ (2 ^ s) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
      push_cast
      simpa [inv_pow] using hbase_real
    exact_mod_cast hcast
  have h1m_le : (1 - ((2 : ℚ) ^ s)⁻¹) ≤ 1 := by
    have : (0 : ℚ) ≤ ((2 : ℚ) ^ s)⁻¹ := by positivity
    linarith
  have h1m_nn : (0 : ℚ) ≤ 1 - ((2 : ℚ) ^ s)⁻¹ := by
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ s := by exact_mod_cast Nat.one_le_pow s 2 (by decide)
    have h2 : ((2 : ℚ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hdone : (1 - ((2 : ℚ) ^ s)⁻¹) ^ (1 + 2 ^ s) ≤ (1 / 2 : ℚ) := by
    rw [pow_add, pow_one]
    have hpow_nn : (0 : ℚ) ≤ (1 - ((2 : ℚ) ^ s)⁻¹) ^ (2 ^ s) := pow_nonneg h1m_nn _
    calc
      (1 - ((2 : ℚ) ^ s)⁻¹) * (1 - ((2 : ℚ) ^ s)⁻¹) ^ (2 ^ s)
          ≤ 1 * (1 - ((2 : ℚ) ^ s)⁻¹) ^ (2 ^ s) := mul_le_mul_of_nonneg_right h1m_le hpow_nn
      _ ≤ 1 / 2 := by linarith
  have hspec := balancedTribesR_go_spec s (2 ^ s) 1 hdone (fun t ht1 ht2 => by omega)
  dsimp only [balancedTribesR]
  set r := balancedTribesR.go s (2 ^ s) 1
  have hr1 : 1 ≤ r := hspec.1
  have hr_le : r ≤ 2 ^ s := by
    by_contra hgt
    have hlt : 2 ^ s < r := by omega
    have hge1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hcontra := hspec.2.2.2 (2 ^ s) hge1 hlt
    linarith
  have hle_real : (1 - (2 : ℝ)⁻¹ ^ s) ^ r ≤ 1 / 2 := by
    have hq := hspec.2.2.1
    have hcast : (((1 - ((2 : ℚ) ^ s)⁻¹) ^ r : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hcast
    simpa [inv_pow] using hcast
  have hge_real : 1 / 2 - (2 : ℝ)⁻¹ ^ s / 2 ≤ (1 - (2 : ℝ)⁻¹ ^ s) ^ r := by
    by_cases hr_eq : r = 1
    · rw [hr_eq, pow_one]
      have h1 : (2 : ℝ)⁻¹ ^ s ≤ 1 / 2 := by
        have hpow_nat : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
        have : (2 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hpow_nat
        rw [inv_pow]
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith
    · have hr2 : 2 ≤ r := by omega
      have hprev_q := hspec.2.2.2 (r - 1) (by omega) (by omega)
      have hprev_r : (1 / 2 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ s) ^ (r - 1) := by
        have hcast : ((1 / 2 : ℚ) : ℝ) < (((1 - ((2 : ℚ) ^ s)⁻¹) ^ (r - 1) : ℚ) : ℝ) := by
          exact_mod_cast hprev_q
        push_cast at hcast
        simpa [inv_pow] using hcast
      have hpow : (1 - (2 : ℝ)⁻¹ ^ s) ^ r =
          (1 - (2 : ℝ)⁻¹ ^ s) * (1 - (2 : ℝ)⁻¹ ^ s) ^ (r - 1) := by
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [hpow]
      have h1m_nn_r : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ s := by
        have : (2 : ℝ)⁻¹ ^ s ≤ 1 := by
          rw [inv_pow]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow s 2 (by decide))
        linarith
      nlinarith
  exact ⟨hr1, hr_le, by linarith, by linarith⟩

/-- **Balanced `Tribes` Noise-Stability Upper Bound (`balancedTribes_noiseStab_le`):**
For every `s ≥ 1` and `ρ ∈ [0, 1]`,
`NoiseStab_ρ(Tribes_{r, s}) ≤ 2^{-2s} + 4 · 2^{-s} · ((1 + ρ)^s - 1)` where `r = balancedTribesR s`. -/
theorem balancedTribes_noiseStab_le {s : Nat} (hs : 1 ≤ s) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    noiseStab ρ (boolToSignFun (tribesBool (balancedTribesR s) s)) ≤
      (2 : ℝ)⁻¹ ^ (2 * s) + 4 * (2 : ℝ)⁻¹ ^ s * ((1 + ρ) ^ s - 1) := by
  have hr := balancedTribesR_spec hs
  set r := balancedTribesR s
  rw [tribes_noiseStab_eq]
  set a : ℝ := 1 - (2 : ℝ)⁻¹ ^ s
  set b : ℝ := 1 - 2 * (2 : ℝ)⁻¹ ^ s + ((1 + ρ) / 4) ^ s
  have hrewrite :
      1 - 4 * a ^ r + 4 * b ^ r = (1 - 2 * a ^ r) ^ 2 + 4 * (b ^ r - (a ^ 2) ^ r) := by
    have ha2 : (a ^ 2) ^ r = (a ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [ha2]; ring
  rw [hrewrite]
  have hbias_sq : (1 - 2 * a ^ r) ^ 2 ≤ (2 : ℝ)⁻¹ ^ (2 * s) := by
    have h1 : (1 - 2 * a ^ r) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ s) ^ 2 :=
      pow_le_pow_left₀ hr.2.2.1 hr.2.2.2 2
    rw [← pow_mul, mul_comm s 2] at h1
    exact h1
  have hba_diff : b - a ^ 2 = (2 : ℝ)⁻¹ ^ (2 * s) * ((1 + ρ) ^ s - 1) := by
    dsimp only [a, b]
    have h4 : ((1 + ρ) / 4) ^ s = (2 : ℝ)⁻¹ ^ (2 * s) * (1 + ρ) ^ s := by
      rw [div_pow, inv_pow, pow_mul]
      have h22 : ((2 : ℝ) ^ 2) ^ s = (4 : ℝ) ^ s := by norm_num
      rw [h22]; ring
    have hsq : ((2 : ℝ)⁻¹ ^ s) ^ 2 = (2 : ℝ)⁻¹ ^ (2 * s) := by
      rw [← pow_mul, mul_comm]
    rw [h4]
    calc
      1 - 2 * (2 : ℝ)⁻¹ ^ s + (2 : ℝ)⁻¹ ^ (2 * s) * (1 + ρ) ^ s - (1 - (2 : ℝ)⁻¹ ^ s) ^ 2
          = (2 : ℝ)⁻¹ ^ (2 * s) * (1 + ρ) ^ s - ((2 : ℝ)⁻¹ ^ s) ^ 2 := by ring
      _ = (2 : ℝ)⁻¹ ^ (2 * s) * ((1 + ρ) ^ s - 1) := by rw [hsq]; ring
  have h1p_ge : 1 ≤ (1 + ρ) ^ s := one_le_pow₀ (by linarith)
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  have ha2_le_b : a ^ 2 ≤ b := by
    have hdiff_nn : 0 ≤ b - a ^ 2 := by rw [hba_diff]; positivity
    linarith
  have hb_le1 : b ≤ 1 := by
    dsimp only [b]
    have h1 : ((1 + ρ) / 4) ^ s ≤ (2 : ℝ)⁻¹ ^ s := by
      refine pow_le_pow_left₀ (by linarith) ?_ s
      linarith
    have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ s := by positivity
    linarith
  have hdiff_r : b ^ r - (a ^ 2) ^ r ≤ (r : ℝ) * (b - a ^ 2) :=
    pow_sub_pow_le_mul ha2_nn ha2_le_b hb_le1 r
  have hr_cast : (r : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hr.2.1
  have hr_mul : (r : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * s) * ((1 + ρ) ^ s - 1)) ≤
      (2 : ℝ)⁻¹ ^ s * ((1 + ρ) ^ s - 1) := by
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ (2 * s) * ((1 + ρ) ^ s - 1) := by
      have : 0 ≤ (1 + ρ) ^ s - 1 := by linarith
      positivity
    calc
      (r : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * s) * ((1 + ρ) ^ s - 1))
          ≤ (2 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ (2 * s) * ((1 + ρ) ^ s - 1)) :=
            mul_le_mul_of_nonneg_right hr_cast hnn
      _ = (2 : ℝ)⁻¹ ^ s * ((1 + ρ) ^ s - 1) := by
            rw [two_mul, pow_add, inv_pow]
            have h2ne : ((2 : ℝ) ^ s) ≠ 0 := by positivity
            field_simp [h2ne]
  rw [hba_diff] at hdiff_r
  linarith

/-- Elementary upper bound `(1 + ρ)^s ≤ 2` whenever `s ≥ 1` and `0 ≤ ρ ≤ 1 / (2 * s)`. -/
theorem one_add_pow_le_two {s : Nat} (hs : 1 ≤ s) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ_le : ρ ≤ 1 / (2 * (s : ℝ))) :
    (1 + ρ) ^ s ≤ 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hρ_half : ρ ≤ 1 / 2 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have : 1 / (2 * (s : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - ρ) ^ s := by
    have h := bernoulli_ge (x := -ρ) (by linarith) s
    have hmul : (s : ℝ) * ρ ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hρ_le (le_of_lt hs_pos)
      have h2 : (s : ℝ) * (1 / (2 * (s : ℝ))) = 1 / 2 := by field_simp [hs_pos.ne']
      linarith
    have hsub : 1 - ρ = 1 + (-ρ) := by ring
    rw [hsub]
    linarith
  have hprod : (1 + ρ) ^ s * (1 - ρ) ^ s ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hnn : 0 ≤ (1 + ρ) ^ s := by positivity
  nlinarith

/-- **Small-Correlation Bound for Balanced `Tribes` (`balancedTribes_noiseStab_le_small_rho`):**
For every `s ≥ 1` and `0 ≤ ρ ≤ 1 / (2 * s)`,
`NoiseStab_ρ(Tribes_{balancedTribesR s, s}) ≤ 5 · 2^{-s}`. -/
theorem balancedTribes_noiseStab_le_small_rho {s : Nat} (hs : 1 ≤ s) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ 1 / (2 * (s : ℝ))) :
    noiseStab ρ (boolToSignFun (tribesBool (balancedTribesR s) s)) ≤ 5 * (2 : ℝ)⁻¹ ^ s := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hρ1 : ρ ≤ 1 := by
    have : 1 / (2 * (s : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hmain := balancedTribes_noiseStab_le hs hρ0 hρ1
  have hpow2 : (1 + ρ) ^ s ≤ 2 := one_add_pow_le_two hs hρ0 hρ_le
  have h2s_le : (2 : ℝ)⁻¹ ^ (2 * s) ≤ (2 : ℝ)⁻¹ ^ s := by
    rw [two_mul, pow_add]
    have hle1 : (2 : ℝ)⁻¹ ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ s := by positivity
    nlinarith
  have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ s := by positivity
  nlinarith

/-- 3-bit majority function on `Fin 3 → Bool`. -/
def maj3Bool (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- `maj3Bool` is monotone. -/
theorem maj3Bool_monotone : IsMonotoneBool maj3Bool := by
  intro x y hxy hx
  have h0 := hxy 0
  have h1 := hxy 1
  have h2 := hxy 2
  unfold maj3Bool at hx ⊢
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp_all

/-- `maj3Bool` is odd: `maj3Bool (¬x) = ¬ maj3Bool x`. -/
theorem maj3Bool_odd : IsOddBool maj3Bool := by
  intro x
  dsimp only [maj3Bool]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Exact multilinear Fourier formula for 3-bit majority in `{±1}`:
`Maj3(a, b, c) = (1/2) · (a + b + c - a · b · c)`. -/
theorem maj3_sign_formula (x : Fin 3 → Bool) :
    boolToSignFun maj3Bool x =
      (1 / 2) * (bitToSign (x 0) + bitToSign (x 1) + bitToSign (x 2) -
        bitToSign (x 0) * bitToSign (x 1) * bitToSign (x 2)) := by
  unfold boolToSignFun maj3Bool bitToSign
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- **Exact Noise Stability of `Maj_3` (`maj3_noiseStab`):**
`NoiseStab_ρ(Maj_3) = (3 / 4) · ρ + (1 / 4) · ρ^3`. -/
theorem maj3_noiseStab (ρ : ℝ) :
    noiseStab ρ (boolToSignFun maj3Bool) = (3 / 4) * ρ + (1 / 4) * ρ ^ 3 := by
  let S0 : Finset (Fin 3) := {0}
  let S1 : Finset (Fin 3) := {1}
  let S2 : Finset (Fin 3) := {2}
  let S3 : Finset (Fin 3) := Finset.univ
  have hfun : boolToSignFun maj3Bool = fun x =>
      (1 / 2 : ℝ) * chi S0 x + (1 / 2 : ℝ) * chi S1 x +
      (1 / 2 : ℝ) * chi S2 x + (-(1 / 2 : ℝ)) * chi S3 x := by
    funext x
    rw [maj3_sign_formula]
    simp only [S0, S1, S2, S3, chi, Finset.prod_singleton, Fin.prod_univ_three]
    ring
  have hT : ∀ x : Fin 3 → Bool,
      noiseOp ρ (boolToSignFun maj3Bool) x =
        ((1 / 2 : ℝ) * ρ) * chi S0 x + ((1 / 2 : ℝ) * ρ) * chi S1 x +
        ((1 / 2 : ℝ) * ρ) * chi S2 x + (-(1 / 2 : ℝ) * ρ ^ 3) * chi S3 x := by
    intro x
    rw [hfun]
    have hadd : ∀ (a b : (Fin 3 → Bool) → ℝ),
        noiseOp ρ (fun y => a y + b y) x = noiseOp ρ a x + noiseOp ρ b x := by
      intro a b; unfold noiseOp; simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, hadd, hadd, noiseOp_mul_left, noiseOp_mul_left, noiseOp_mul_left, noiseOp_mul_left,
      noiseOp_chi, noiseOp_chi, noiseOp_chi, noiseOp_chi]
    have hc0 : S0.card = 1 := rfl
    have hc1 : S1.card = 1 := rfl
    have hc2 : S2.card = 1 := rfl
    have hc3 : S3.card = 3 := by decide
    rw [hc0, hc1, hc2, hc3, pow_one]; ring
  have hne01 : S0 ≠ S1 := by decide
  have hne02 : S0 ≠ S2 := by decide
  have hne03 : S0 ≠ S3 := by decide
  have hne10 : S1 ≠ S0 := by decide
  have hne12 : S1 ≠ S2 := by decide
  have hne13 : S1 ≠ S3 := by decide
  have hne20 : S2 ≠ S0 := by decide
  have hne21 : S2 ≠ S1 := by decide
  have hne23 : S2 ≠ S3 := by decide
  have hne30 : S3 ≠ S0 := by decide
  have hne31 : S3 ≠ S1 := by decide
  have hne32 : S3 ≠ S2 := by decide
  unfold noiseStab
  simp_rw [hT]
  rw [hfun]
  have hexp : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 : ℝ),
      uniformExpect (fun x =>
        (c0 * chi S0 x + c1 * chi S1 x + c2 * chi S2 x + c3 * chi S3 x) *
        (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x)) =
      c0 * d0 + c1 * d1 + c2 * d2 + c3 * d3 := by
    intro c0 c1 c2 c3 d0 d1 d2 d3
    have hlin : ∀ (a : ℝ) (A : Finset (Fin 3)),
        uniformExpect (fun x => (a * chi A x) *
          (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x)) =
        a * d0 * (if A = S0 then 1 else 0) + a * d1 * (if A = S1 then 1 else 0) +
        a * d2 * (if A = S2 then 1 else 0) + a * d3 * (if A = S3 then 1 else 0) := by
      intro a A
      have hrew : (fun x => (a * chi A x) *
          (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x)) =
          fun x => (a * d0) * (chi A x * chi S0 x) + (a * d1) * (chi A x * chi S1 x) +
            (a * d2) * (chi A x * chi S2 x) + (a * d3) * (chi A x * chi S3 x) := by
        funext x; ring
      rw [hrew, uniformExpect_add, uniformExpect_add, uniformExpect_add,
        uniformExpect_mul_left, uniformExpect_mul_left, uniformExpect_mul_left,
        uniformExpect_mul_left, chi_orthogonality, chi_orthogonality, chi_orthogonality,
        chi_orthogonality]
    have hsplit : (fun x =>
        (c0 * chi S0 x + c1 * chi S1 x + c2 * chi S2 x + c3 * chi S3 x) *
        (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x)) =
        fun x =>
          (c0 * chi S0 x) * (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x) +
          (c1 * chi S1 x) * (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x) +
          (c2 * chi S2 x) * (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x) +
          (c3 * chi S3 x) * (d0 * chi S0 x + d1 * chi S1 x + d2 * chi S2 x + d3 * chi S3 x) := by
      funext x; ring
    rw [hsplit, uniformExpect_add, uniformExpect_add, uniformExpect_add,
      hlin, hlin, hlin, hlin]
    simp only [hne01, hne02, hne03, hne10, hne12, hne13, hne20, hne21, hne23,
      hne30, hne31, hne32, ↓reduceIte]
    ring
  rw [hexp]
  ring

/-- Recursive 3-bit majority `RecMaj3_h` on `3^h` Boolean inputs. -/
def recMaj3Bool : (h : Nat) → (Fin (3 ^ h) → Bool) → Bool
  | 0, x => x 0
  | h + 1, x =>
      blockComp maj3Bool (recMaj3Bool h)
        (x ∘ (finCongr (show 3 ^ (h + 1) = 3 * 3 ^ h by rw [pow_succ, mul_comm])).symm)

/-- `recMaj3Bool h` is monotone for every height `h`. -/
theorem recMaj3Bool_monotone (h : Nat) : IsMonotoneBool (recMaj3Bool h) := by
  induction h with
  | zero =>
      intro x y hxy hx; exact hxy 0 hx
  | succ h ih =>
      intro x y hxy hx
      exact blockComp_monotone maj3Bool_monotone ih _ _ (fun i hi => hxy _ hi) hx

/-- `recMaj3Bool h` is odd (`RecMaj3_h(¬x) = ¬RecMaj3_h(x)`) for every height `h`. -/
theorem recMaj3Bool_odd (h : Nat) : IsOddBool (recMaj3Bool h) := by
  induction h with
  | zero => intro x; rfl
  | succ h ih =>
      intro x
      dsimp only [recMaj3Bool, blockComp, Function.comp_apply]
      have hinner : (fun i : Fin 3 => recMaj3Bool h (fun j : Fin (3 ^ h) =>
            !x ((finCongr (show 3 ^ (h + 1) = 3 * 3 ^ h by rw [pow_succ, mul_comm])).symm
              (finProdFinEquiv (i, j))))) =
          fun i : Fin 3 => !recMaj3Bool h (fun j : Fin (3 ^ h) =>
            x ((finCongr (show 3 ^ (h + 1) = 3 * 3 ^ h by rw [pow_succ, mul_comm])).symm
              (finProdFinEquiv (i, j)))) := by
        funext i; exact ih _
      rw [hinner]
      exact maj3Bool_odd _

/-- `recMaj3Bool h` is exactly balanced (`𝔼[RecMaj3_h] = 0`) for every height `h`. -/
theorem recMaj3Bool_balanced (h : Nat) :
    uniformExpect (boolToSignFun (recMaj3Bool h)) = 0 :=
  (recMaj3Bool_odd h).balanced

/-- Base case: `NoiseStab_ρ(RecMaj3_0) = ρ`. -/
theorem recMaj3_noiseStab_zero (ρ : ℝ) :
    noiseStab ρ (boolToSignFun (recMaj3Bool 0)) = ρ := by
  have h : boolToSignFun (recMaj3Bool 0) = chi ({0} : Finset (Fin (3 ^ 0))) := by
    funext x; simp [recMaj3Bool, boolToSignFun]
  rw [h, noiseStab_eq_fourier]
  have hc : ∀ S : Finset (Fin (3 ^ 0)),
      fourierCoeff (chi ({0} : Finset (Fin (3 ^ 0)))) S =
        if S = {0} then 1 else 0 := by
    intro S
    unfold fourierCoeff
    rw [chi_orthogonality]
    by_cases hS : S = {0}
    · subst hS; simp
    · have hne : ({0} : Finset (Fin (3 ^ 0))) ≠ S := Ne.symm hS
      simp [hS, hne]
  simp_rw [hc]
  simp

/-- **Exact Noise-Stability Recurrence for `RecMaj3_h` (`recMaj3_noiseStab_succ`):**
`NoiseStab_ρ(RecMaj3_{h+1}) = (3/4) · q + (1/4) · q^3` where `q = NoiseStab_ρ(RecMaj3_h)`. -/
theorem recMaj3_noiseStab_succ (h : Nat) (ρ : ℝ) :
    noiseStab ρ (boolToSignFun (recMaj3Bool (h + 1))) =
      (3 / 4) * noiseStab ρ (boolToSignFun (recMaj3Bool h)) +
        (1 / 4) * (noiseStab ρ (boolToSignFun (recMaj3Bool h))) ^ 3 := by
  let σ : Fin (3 ^ (h + 1)) ≃ Fin (3 * 3 ^ h) :=
    finCongr (by rw [pow_succ, mul_comm])
  have hfn : boolToSignFun (recMaj3Bool (h + 1)) =
      fun x => boolToSignFun (blockComp maj3Bool (recMaj3Bool h)) (x ∘ σ.symm) := by
    funext x
    simp [recMaj3Bool, boolToSignFun, blockComp, σ]
  rw [hfn, noiseStab_reindex σ ρ, noiseStab_blockComp_of_odd maj3Bool (recMaj3Bool_odd h) ρ,
    maj3_noiseStab]

/-- One-step amplification of `1 - q` in Phase 1: for `1/2 ≤ q ≤ 1`,
`1 - ((3/4) q + (1/4) q^3) ≥ (9/8) * (1 - q)`. -/
theorem recMaj3_phase1_step {q : ℝ} (hq_lo : 1 / 2 ≤ q) (hq_hi : q ≤ 1) :
    (9 / 8 : ℝ) * (1 - q) ≤ 1 - ((3 / 4) * q + (1 / 4) * q ^ 3) := by
  set u : ℝ := 1 - q
  have hu0 : 0 ≤ u := by linarith
  have hu_half : u ≤ 1 / 2 := by linarith
  have hid : 1 - ((3 / 4) * q + (1 / 4) * q ^ 3) - (9 / 8) * u =
      u * ((3 / 8) - (3 / 4) * u + (1 / 4) * u ^ 2) := by
    dsimp only [u]; ring
  have hfac : 0 ≤ (3 / 8) - (3 / 4) * u + (1 / 4) * u ^ 2 := by nlinarith
  have hmul : 0 ≤ u * ((3 / 8) - (3 / 4) * u + (1 / 4) * u ^ 2) := mul_nonneg hu0 hfac
  linarith

/-- Monotone-decreasing invariance of `RecMaj3` noise stability: for `0 ≤ q ≤ 1`,
`0 ≤ (3/4) q + (1/4) q^3 ≤ q`. -/
theorem recMaj3_step_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (3 / 4) * q + (1 / 4) * q ^ 3 ∧ (3 / 4) * q + (1 / 4) * q ^ 3 ≤ q := by
  constructor
  · positivity
  · have hq3 : q ^ 3 ≤ q := by nlinarith [sq_nonneg q]
    linarith

/-- **Phase 1 Decay of `RecMaj3` (`recMaj3_noiseStab_phase1`):**
For any `δ ∈ (0, 1]` and any `h₁` with `(9/8)^{h₁} * δ ≥ 1/2`,
`NoiseStab_{1 - δ}(RecMaj3_{h₁}) ≤ 1/2`. -/
theorem recMaj3_noiseStab_phase1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {h₁ : Nat}
    (hh₁ : 1 / 2 ≤ (9 / 8 : ℝ) ^ h₁ * δ) :
    noiseStab (1 - δ) (boolToSignFun (recMaj3Bool h₁)) ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  have hmon : ∀ t : Nat,
      noiseStab (1 - δ) (boolToSignFun (recMaj3Bool (t + 1))) ≤
        noiseStab (1 - δ) (boolToSignFun (recMaj3Bool t)) := by
    intro t
    rw [recMaj3_noiseStab_succ]
    have h0 : 0 ≤ noiseStab (1 - δ) (boolToSignFun (recMaj3Bool t)) :=
      noiseStab_nonneg (by linarith) _
    have h1 : noiseStab (1 - δ) (boolToSignFun (recMaj3Bool t)) ≤ 1 :=
      noiseStab_le_one (by linarith) (by linarith) (boolToSignFun_isSignValued _)
    exact (recMaj3_step_bounds h0 h1).2
  have hanti : ∀ a b : Nat, a ≤ b →
      noiseStab (1 - δ) (boolToSignFun (recMaj3Bool b)) ≤
        noiseStab (1 - δ) (boolToSignFun (recMaj3Bool a)) := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | step _ ih => exact le_trans (hmon _) ih
  have hgrow : ∀ t : Nat, t ≤ h₁ →
      (9 / 8 : ℝ) ^ t * δ ≤ 1 - noiseStab (1 - δ) (boolToSignFun (recMaj3Bool t)) := by
    intro t ht
    induction t with
    | zero =>
        rw [pow_zero, one_mul, recMaj3_noiseStab_zero]; linarith
    | succ t ih =>
        have hqt_gt : 1 / 2 < noiseStab (1 - δ) (boolToSignFun (recMaj3Bool t)) :=
          lt_of_lt_of_le hgt (hanti t h₁ (by omega))
        have hqt_le1 : noiseStab (1 - δ) (boolToSignFun (recMaj3Bool t)) ≤ 1 :=
          noiseStab_le_one (by linarith) (by linarith) (boolToSignFun_isSignValued _)
        have hstep := recMaj3_phase1_step (le_of_lt hqt_gt) hqt_le1
        rw [recMaj3_noiseStab_succ, pow_succ]
        have iht := ih (by omega)
        nlinarith
  have hfinal := hgrow h₁ (le_refl h₁)
  linarith

/-- **Phase 2 Geometric Decay of `RecMaj3` (`recMaj3_noiseStab_phase2`):**
Once `NoiseStab_ρ(RecMaj3_{h₁}) ≤ 1/2` (with `0 ≤ ρ`), each additional level shrinks noise
stability by a factor `≤ 13/16`, so
`NoiseStab_ρ(RecMaj3_{h₁ + h₂}) ≤ (13/16)^{h₂} * (1/2)`. -/
theorem recMaj3_noiseStab_phase2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) {h₁ : Nat}
    (hh₁ : noiseStab ρ (boolToSignFun (recMaj3Bool h₁)) ≤ 1 / 2) (h₂ : Nat) :
    noiseStab ρ (boolToSignFun (recMaj3Bool (h₁ + h₂))) ≤ (13 / 16 : ℝ) ^ h₂ * (1 / 2) := by
  induction h₂ with
  | zero => simpa using hh₁
  | succ h₂ ih =>
      rw [← Nat.add_assoc, recMaj3_noiseStab_succ]
      set q := noiseStab ρ (boolToSignFun (recMaj3Bool (h₁ + h₂)))
      have hq0 : 0 ≤ q := noiseStab_nonneg hρ0 _
      have hq_half : q ≤ 1 / 2 := by
        have hpow : (13 / 16 : ℝ) ^ h₂ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hstep : (3 / 4) * q + (1 / 4) * q ^ 3 ≤ (13 / 16) * q := by
        have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      have hpow_succ : (13 / 16 : ℝ) ^ (h₂ + 1) * (1 / 2) =
          (13 / 16) * ((13 / 16 : ℝ) ^ h₂ * (1 / 2)) := by
        rw [pow_succ]; ring
      rw [hpow_succ]
      nlinarith

/-- **O'Donnell's Composed Monotone Combiner `Tribes_{r, s} ∘ RecMaj3_h`:**
Composes `tribesBool r s` on top of `recMaj3Bool h`, acting on `(r * s) * 3^h` Boolean inputs. -/
def tribesRecMaj3 (r s h : Nat) : (Fin ((r * s) * 3 ^ h) → Bool) → Bool :=
  blockComp (tribesBool r s) (recMaj3Bool h)

/-- `tribesRecMaj3 r s h` is monotone for all `r, s, h`. -/
theorem tribesRecMaj3_monotone (r s h : Nat) : IsMonotoneBool (tribesRecMaj3 r s h) :=
  blockComp_monotone (tribesBool_monotone r s) (recMaj3Bool_monotone h)

/-- **Master Noise-Stability and Expected-Bias Decay for `Tribes ∘ RecMaj3`
(`tribesRecMaj3_noiseStab_and_expBias_le`):**
For any `δ ∈ (0, 1]`, `s ≥ 1`, `h₁` satisfying `(9/8)^{h₁} * δ ≥ 1/2`, and `h₂` satisfying
`(13/16)^{h₂} ≤ 1 / s`, letting `r = balancedTribesR s` and `g = tribesRecMaj3 r s (h₁ + h₂)`:
1. `NoiseStab_{1 - δ}(g) ≤ 5 · 2^{-s}`,
2. `ExpBias_δ(g) ≤ √(5 · 2^{-s}) ≤ 3 · (2^{-1/2})^s`. -/
theorem tribesRecMaj3_noiseStab_and_expBias_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {s h₁ h₂ : Nat} (hs : 1 ≤ s)
    (hh₁ : 1 / 2 ≤ (9 / 8 : ℝ) ^ h₁ * δ)
    (hh₂ : (13 / 16 : ℝ) ^ h₂ ≤ 1 / (s : ℝ)) :
    let g := tribesRecMaj3 (balancedTribesR s) s (h₁ + h₂)
    noiseStab (1 - δ) (boolToSignFun g) ≤ 5 * (2 : ℝ)⁻¹ ^ s ∧
    expBias δ (boolToSignFun g) ≤ Real.sqrt (5 * (2 : ℝ)⁻¹ ^ s) := by
  intro g
  have hphase1 := recMaj3_noiseStab_phase1 hδ0 hδ1 hh₁
  have hphase2 := recMaj3_noiseStab_phase2 (by linarith) hphase1 h₂
  set ρ' : ℝ := noiseStab (1 - δ) (boolToSignFun (recMaj3Bool (h₁ + h₂)))
  have hρ'_nn : 0 ≤ ρ' := noiseStab_nonneg (by linarith) _
  have hρ'_le : ρ' ≤ 1 / (2 * (s : ℝ)) := by
    calc
      ρ' ≤ (13 / 16 : ℝ) ^ h₂ * (1 / 2) := hphase2
      _ ≤ (1 / (s : ℝ)) * (1 / 2) := by linarith
      _ = 1 / (2 * (s : ℝ)) := by ring
  have hns : noiseStab (1 - δ) (boolToSignFun g) ≤ 5 * (2 : ℝ)⁻¹ ^ s := by
    dsimp only [g, tribesRecMaj3]
    rw [noiseStab_blockComp_of_odd (tribesBool (balancedTribesR s) s)
      (recMaj3Bool_odd (h₁ + h₂)) (1 - δ)]
    exact balancedTribes_noiseStab_le_small_rho hs hρ'_nn hρ'_le
  refine ⟨hns, ?_⟩
  exact le_trans (expBias_le_sqrt_noiseStab (le_of_lt hδ0) hδ1 _) (Real.sqrt_le_sqrt hns)

end CanonicalCombiners

end PNP.OD04NoiseStabilityCore
