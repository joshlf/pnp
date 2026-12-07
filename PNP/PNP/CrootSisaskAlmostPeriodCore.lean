/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Croot–Sisask `L^p` Almost-Periodicity in `𝔽₂^n`

This module formalizes the probabilistic `L^p` almost-periodicity theorem of Croot and Sisask
(*Geom. Funct. Anal.* 20(6):1367–1396, 2010, `doi:10.1007/s00039-010-0101-8`) over `𝔽₂^n`,
together with the even-moment Khintchine and Marcinkiewicz–Zygmund symmetrization machinery and
iterated convolution stability needed for Sanders' quasi-polynomial Bogolyubov–Ruzsa theorem
(*Anal. PDE* 5(3):627–655, 2012, `doi:10.2140/apde.2012.5.627`) and the unconditional
Hatami–Hosseini–Lovett XOR-protocol-to-PDT discharge (*SIAM J. Comput.* 47(1):208–217, 2018,
`doi:10.1137/17m1136869`):

1. **Even-Moment Convexity & Khintchine Inequality (`khintchine_even_moment`):**
   - Proves uniform-average even-power convexity (`avg_pow_two_mul_le`) and the exact sharp
     even-moment Khintchine bound over `{-1, +1}^k` by induction on `k` using the binomial
     theorem and `2^j * j! ≤ (2 * j)!`:
     `2^{-k} ∑_ε (∑_i ε_i a_i)^{2m} ≤ ((2m)! / (2^m m!)) (∑_i a_i^2)^m ≤ (2m)^m (∑_i a_i^2)^m`.
2. **Marcinkiewicz–Zygmund Empirical Convolution Concentration (`croot_sisask_empirical_moment_bound`):**
   - Symmetrizes i.i.d. uniform samples `b₁, …, b_k ∈ B` against independent ghost copies and
     Rademacher signs, proving for every `f : Assignment n → ℝ`, nonempty `B`, `k ≥ 1`, `m ≥ 1`:
     `𝔼_{b ∈ B^k} ‖k^{-1} ∑_i T_{b_i} f - f * μ_B‖_{2m}^{2m} ≤ (8m / k)^m ‖f‖_{2m}^{2m}`.
3. **Croot–Sisask `L^{2m}` Almost-Period Extraction (`croot_sisask_almost_periods`):**
   - Applies Markov's inequality and a pigeonhole shift fiber over `S` to construct a nonempty
     almost-period set `T ⊆ S + S` with `2 * |T| * |B + S|^k ≥ |S| * |B|^k` (and density
     `τ ≥ (1/2) * |S|/2^n * (|B|/2^n)^k`) such that every `t ∈ T` satisfies
     `‖T_t (f * μ_B) - f * μ_B‖_{2m}^{2m} ≤ 2 * (32 m / k)^m * ‖f‖_{2m}^{2m}`.
   - Proves iterated `r`-fold convolution stability (`avgMoment2m_iterConvUniform_sub_le`):
     `‖g * μ_T^{(r)} - g‖_{2m}^{2m} ≤ r^{2m} * C`.
4. **Exact Exhaustive Finite Witnesses (`𝔽₂^5` and `𝔽₂^6`):**
   - On `𝔽₂^5`: constructs the perturbed coset `A₅` (`|A₅| = 8`, `α = 1/4`) and proves
     `|2 A₅| = 15`, `|2 A₅ + 2 A₅| = 16`, containing a 4-dimensional linear subspace (`codim = 1`)
     and no 5-dimensional subspace.
   - On `𝔽₂^6`: constructs the perturbed coset `A₆` (`|A₆| = 16`, `α = 1/4`) and proves the exact
     `L²` convolution energy `‖1_{A₆} * 1_{A₆}‖₂² = 407 / 32768` (`≈ 0.1114²`) and exact
     almost-period set cardinality `|T(1/4)| = 16`.

## References & Prior Formalization Credit

- Ernie Croot and Olof Sisask (2010), *A Probabilistic Technique for Finding Almost-Periods of
  Convolutions*, *Geom. Funct. Anal.* 20(6):1367–1396, `doi:10.1007/s00039-010-0101-8`.
- Tom Sanders (2012), *On the Bogolyubov–Ruzsa lemma*, *Anal. PDE* 5(3):627–655,
  `doi:10.2140/apde.2012.5.627`.
- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2018), *Structure of Protocols for XOR
  Functions*, *SIAM J. Comput.* 47(1):208–217, `doi:10.1137/17m1136869`.
- Prior Lean 4 work credited: https://github.com/google-deepmind/formal-papers
  (`CrootSisask.lean` and `FreimanRuzsa.lean`) and https://github.com/facebookresearch/atlas-lean
  (`Freiman.lean` over `ZMod N`). Our development targets `PNP`'s `Assignment n` Fourier/subspace
  interface directly to discharge `PNP.HHLXORProtocolToPDTReduction.SandersBogolyubovSpec`,
  `PNP.HHLXORProtocolToPDTReduction.HHLMonoSubspaceSpec`, and
  `PNP.HHLXORProtocolToPDTReduction.hhl_pdt_le_pow6_of_monoSubspace`.
-/

namespace PNP.CrootSisaskAlmostPeriodCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod vecZMod_xor vecXor_comm vecXor_assoc vecXor_self
    vecXor_zero_left vecXor_zero_right sum_xor_shift card_assignment
    walshSignF walshSignF_mul_self fourierCoeff boolZeroOne conv)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim subspaceCodim)

/-! ## Section 1: Basic `L^{2m}` Moments, Translation, and Uniform Convolution -/

/-- Even-order `L^{2m}` power moment `𝔼_{x ∈ 𝔽₂^n}[f(x)^{2m}]` on `Assignment n`. -/
noncomputable def avgMoment2m {n : Nat} (m : Nat) (f : Assignment n → ℝ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, f x ^ (2 * m)

/-- Translation operator `(T_t f)(x) = f(x ⊕ t)` on `Assignment n`. -/
def translateFn {n : Nat} {α : Type} (t : Assignment n) (f : Assignment n → α) :
    Assignment n → α :=
  fun x => f (vecXor x t)

/-- Finite support set `{x : Assignment n | B x = true}` of a Boolean indicator `B`. -/
def supportFinset {n : Nat} (B : Assignment n → Bool) : Finset (Assignment n) :=
  Finset.univ.filter fun x => B x = true

/-- Normalized probability density `μ_B(x) = (2^n / |B|) · 1_B(x)` (zero when `B` is empty). -/
noncomputable def normInd {n : Nat} (B : Assignment n → Bool) (x : Assignment n) : ℝ :=
  if B x = true then (2 ^ n : ℝ) / ((supportFinset B).card : ℝ) else 0

/-- Uniform convolution `(f * μ_B)(x) = |B|⁻¹ ∑_{b ∈ B} f(x ⊕ b)` over `𝔽₂^n`. -/
noncomputable def convUniform {n : Nat} (f : Assignment n → ℝ) (B : Assignment n → Bool)
    (x : Assignment n) : ℝ :=
  ((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B, f (vecXor x b)

/-- Iterated `r`-fold convolution `g * μ_T^{(r)}` with uniform distribution `μ_T`. -/
noncomputable def iterConvUniform {n : Nat} (g : Assignment n → ℝ) (T : Assignment n → Bool) :
    Nat → Assignment n → ℝ
  | 0 => g
  | r + 1 => convUniform (iterConvUniform g T r) T

/-- Boolean indicator of the sumset `A + B = {a ⊕ b | a ∈ A, b ∈ B}` over `𝔽₂^n`. -/
def sumsetBool {n : Nat} (A B : Assignment n → Bool) (z : Assignment n) : Bool :=
  decide (∃ a : Assignment n, A a = true ∧ B (vecXor a z) = true)

/-- Exact characterization of membership in `sumsetBool A B`. -/
theorem sumsetBool_eq_true {n : Nat} (A B : Assignment n → Bool) (z : Assignment n) :
    sumsetBool A B z = true ↔ ∃ a b : Assignment n, A a = true ∧ B b = true ∧ vecXor a b = z := by
  dsimp only [sumsetBool]
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨a, ha, hb⟩
    refine ⟨a, vecXor a z, ha, hb, ?_⟩
    rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨a, ha, ?_⟩
    have hbz : vecXor a z = b := by
      rw [← hab, ← vecXor_assoc, vecXor_self, vecXor_zero_left]
    rwa [hbz]

/-- Density `1_B̂(0)` equals `|B| / 2^n`. -/
theorem fourierCoeff_boolZeroOne_zero_eq_card {n : Nat} (B : Assignment n → Bool) :
    fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n) =
      ((supportFinset B).card : ℝ) / (2 ^ n : ℝ) := by
  dsimp only [fourierCoeff, boolZeroOne, supportFinset]
  simp only [PNP.XORCommFourierSparsityCore.walshCharF_zero_left, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]

/-- Positive density `0 < 1_B̂(0)` is equivalent to `(supportFinset B).Nonempty`. -/
theorem supportFinset_nonempty_iff {n : Nat} (B : Assignment n → Bool) :
    (supportFinset B).Nonempty ↔ 0 < fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n) := by
  rw [fourierCoeff_boolZeroOne_zero_eq_card, div_pos_iff_of_pos_right (by positivity)]
  rw [Nat.cast_pos, Finset.card_pos]

/-- `avgMoment2m m f` is always nonnegative. -/
theorem avgMoment2m_nonneg {n : Nat} (m : Nat) (f : Assignment n → ℝ) :
    0 ≤ avgMoment2m m f := by
  dsimp only [avgMoment2m]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) m

/-- Translation preserves `avgMoment2m`. -/
theorem avgMoment2m_translate {n : Nat} (m : Nat) (t : Assignment n) (f : Assignment n → ℝ) :
    avgMoment2m m (translateFn t f) = avgMoment2m m f := by
  dsimp only [avgMoment2m, translateFn]
  congr 1
  exact sum_xor_shift t (fun x => f x ^ (2 * m))

/-- `convUniform f B` agrees with normalized Fourier convolution `conv ℝ f (normInd B)`. -/
theorem convUniform_eq_conv_normInd {n : Nat} (f : Assignment n → ℝ) (B : Assignment n → Bool)
    (hB : (supportFinset B).Nonempty) (x : Assignment n) :
    convUniform f B x = conv ℝ f (normInd B) x := by
  dsimp only [convUniform, conv, normInd]
  have hcard : ((supportFinset B).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hsum : ∑ y : Assignment n, f y *
      (if B (vecXor y x) = true then (2 ^ n : ℝ) / ((supportFinset B).card : ℝ) else 0) =
      ((2 ^ n : ℝ) / ((supportFinset B).card : ℝ)) *
        ∑ b ∈ supportFinset B, f (vecXor x b) := by
    rw [← sum_xor_shift x (fun y => f y *
        (if B (vecXor y x) = true then (2 ^ n : ℝ) / ((supportFinset B).card : ℝ) else 0))]
    have hsimp : ∀ b : Assignment n,
        f (vecXor b x) *
          (if B (vecXor (vecXor b x) x) = true then (2 ^ n : ℝ) / ((supportFinset B).card : ℝ) else 0) =
        if B b = true then ((2 ^ n : ℝ) / ((supportFinset B).card : ℝ)) * f (vecXor x b) else 0 := by
      intro b
      rw [vecXor_assoc, vecXor_self, vecXor_zero_right, vecXor_comm b x]
      by_cases hb : B b = true <;> simp [hb, mul_comm]
    simp_rw [hsimp]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    rfl
  rw [hsum]
  field_simp [hcard, h2n]

/-! ## Section 2: Even-Power Convexity & Sharp Even-Moment Khintchine Inequality -/

/-- Even-power Jensen inequality over any nonempty finite set `s`:
`(|s|⁻¹ ∑_{i ∈ s} u_i)^{2m} ≤ |s|⁻¹ ∑_{i ∈ s} u_i^{2m}`. -/
theorem avg_pow_two_mul_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (m : Nat) (u : ι → ℝ) :
    (((s.card : ℝ)⁻¹ * ∑ i ∈ s, u i) ^ (2 * m)) ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, u i ^ (2 * m) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (2 * m)) := convexOn_pow (2 * m)
  have hw0 : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hmem : ∀ i ∈ s, |u i| ∈ Set.Ici (0 : ℝ) := fun i _ => abs_nonneg (u i)
  have hj := hconv.map_sum_le hw0 hw1 hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have habs_le : |(s.card : ℝ)⁻¹ * ∑ i ∈ s, u i| ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, |u i| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs u s) (inv_nonneg.mpr hcard_pos.le)
  have hpow_abs : ((s.card : ℝ)⁻¹ * ∑ i ∈ s, u i) ^ (2 * m) =
      |(s.card : ℝ)⁻¹ * ∑ i ∈ s, u i| ^ (2 * m) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hpow_each : ∀ i ∈ s, |u i| ^ (2 * m) = u i ^ (2 * m) := by
    intro i _; rw [pow_mul, pow_mul, sq_abs]
  rw [hpow_abs]
  calc
    |(s.card : ℝ)⁻¹ * ∑ i ∈ s, u i| ^ (2 * m)
        ≤ ((s.card : ℝ)⁻¹ * ∑ i ∈ s, |u i|) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le (2 * m)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, |u i| ^ (2 * m) := hj
    _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, u i ^ (2 * m) := by
          congr 1; exact Finset.sum_congr rfl hpow_each

/-- Power-mean convexity for nonnegative values: `(|s|⁻¹ ∑_{i ∈ s} v_i)^m ≤ |s|⁻¹ ∑_{i ∈ s} v_i^m`. -/
theorem avg_pow_le_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (m : Nat) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    (((s.card : ℝ)⁻¹ * ∑ i ∈ s, v i) ^ m) ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, v i ^ m := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ m) := convexOn_pow m
  have hw0 : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hj := hconv.map_sum_le hw0 hw1 hv
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hj

/-- Two-term even-power convexity: `(a + b)^{2m} ≤ 2^{2m - 1} (a^{2m} + b^{2m})` for `m ≥ 1`. -/
theorem add_pow_two_mul_le (a b : ℝ) {m : Nat} (hm : 1 ≤ m) :
    (a + b) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m - 1) * (a ^ (2 * m) + b ^ (2 * m)) := by
  have hj := avg_pow_two_mul_le (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty m
    (fun i => if i.1 = 0 then a else b)
  simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, Nat.cast_ofNat] at hj
  have h1 : ((2 : ℝ)⁻¹ * (a + b)) ^ (2 * m) = (2 : ℝ)⁻¹ ^ (2 * m) * (a + b) ^ (2 * m) :=
    mul_pow _ _ _
  rw [h1] at hj
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hj h2pos.le
  have hcancel : (2 : ℝ) ^ (2 * m) * ((2 : ℝ)⁻¹ ^ (2 * m) * (a + b) ^ (2 * m)) =
      (a + b) ^ (2 * m) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  have hrhs : (2 : ℝ) ^ (2 * m) * ((2 : ℝ)⁻¹ * (a ^ (2 * m) + b ^ (2 * m))) =
      (2 : ℝ) ^ (2 * m - 1) * (a ^ (2 * m) + b ^ (2 * m)) := by
    have hexp : 2 * m = (2 * m - 1) + 1 := by omega
    have h2eq : (2 : ℝ) ^ (2 * m) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [hexp, pow_succ]
      ring
    rw [← mul_assoc, h2eq]
  linarith [hmul, hcancel, hrhs]

private theorem two_pow_mul_factorial_le_double_factorial :
    ∀ j : Nat, 2 ^ j * Nat.factorial j ≤ Nat.factorial (2 * j)
  | 0 => by simp
  | j + 1 => by
      have ih := two_pow_mul_factorial_le_double_factorial j
      have hfac : Nat.factorial (2 * (j + 1)) = (2 * j + 2) * ((2 * j + 1) * Nat.factorial (2 * j)) := by
        have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ]
      have hlhs : 2 ^ (j + 1) * Nat.factorial (j + 1) = (2 * j + 2) * (2 ^ j * Nat.factorial j) := by
        rw [pow_succ, Nat.factorial_succ]
        ring
      rw [hlhs, hfac]
      refine Nat.mul_le_mul_left (2 * j + 2) ?_
      calc
        2 ^ j * Nat.factorial j ≤ 1 * Nat.factorial (2 * j) := by simpa using ih
        _ ≤ (2 * j + 1) * Nat.factorial (2 * j) := Nat.mul_le_mul_right _ (by omega)

/-- Double factorial ratio `(2m)! / (2^m m!)` (equal to `(2m - 1)!!`). -/
noncomputable def doubleFactRatio (m : Nat) : ℝ :=
  (Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))

private theorem doubleFactRatio_pos (m : Nat) : 0 < doubleFactRatio m := by
  dsimp only [doubleFactRatio]
  positivity [Nat.factorial_pos (2 * m), Nat.factorial_pos m]

/-- Elementary upper bound `(2m)! / (2^m m!) ≤ (2m)^m`. -/
theorem doubleFactRatio_le_pow (m : Nat) :
    doubleFactRatio m ≤ (2 * (m : ℝ)) ^ m := by
  induction m with
  | zero => simp [doubleFactRatio]
  | succ m ih =>
      have hstep : doubleFactRatio (m + 1) = (2 * (m : ℝ) + 1) * doubleFactRatio m := by
        dsimp only [doubleFactRatio]
        have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
        push_cast
        have hm2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity [Nat.factorial_pos m]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm2, hfm, hm1]
        ring
      rw [hstep]
      have hmono : (2 * (m : ℝ)) ^ m ≤ (2 * ((m + 1 : Nat) : ℝ)) ^ m := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast; linarith
      have hcoef : (2 * (m : ℝ) + 1) ≤ 2 * ((m + 1 : Nat) : ℝ) := by
        push_cast; linarith
      have h1 : (2 * (m : ℝ) + 1) * doubleFactRatio m ≤
          (2 * ((m + 1 : Nat) : ℝ)) * (2 * ((m + 1 : Nat) : ℝ)) ^ m :=
        mul_le_mul hcoef (ih.trans hmono) (doubleFactRatio_pos m).le (by positivity)
      simpa [pow_succ'] using h1

private theorem rademacher_even_step (S a : ℝ) (m : Nat) :
    ((S + a) ^ (2 * m) + (S - a) ^ (2 * m)) / 2 =
      ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose (2 * m) (2 * j) : ℝ) * S ^ (2 * (m - j)) * a ^ (2 * j)) := by
  have h1 : (S + a) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) r : ℝ) * S ^ (2 * m - r) * a ^ r := by
    rw [add_comm S a, add_pow]
    refine Finset.sum_congr rfl fun r _ => by ring
  have h2 : (S - a) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) r : ℝ) * S ^ (2 * m - r) * ((-1 : ℝ) ^ r * a ^ r) := by
    rw [sub_eq_add_neg, add_comm S (-a), add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hneg : (-a) ^ r = (-1 : ℝ) ^ r * a ^ r := by rw [← mul_pow]; ring_nf
    rw [hneg]; ring
  rw [h1, h2, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  have hcomb : ∀ r ∈ Finset.range (2 * m + 1),
      ((Nat.choose (2 * m) r : ℝ) * S ^ (2 * m - r) * a ^ r +
        (Nat.choose (2 * m) r : ℝ) * S ^ (2 * m - r) * ((-1 : ℝ) ^ r * a ^ r)) * (2 : ℝ)⁻¹ =
      if Even r then (Nat.choose (2 * m) r : ℝ) * S ^ (2 * m - r) * a ^ r else 0 := by
    intro r _
    by_cases he : Even r
    · obtain ⟨j, rfl⟩ := he
      have hpow : (-1 : ℝ) ^ (j + j) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      simp only [show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte, hpow, one_mul]
      ring
    · have ho : Odd r := Nat.not_even_iff_odd.mp he
      obtain ⟨j, rfl⟩ := ho
      have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      simp only [he, ↓reduceIte, hpow]
      ring
  rw [Finset.sum_congr rfl hcomb, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨j, by omega⟩⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨j, rfl⟩ := hr.2
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
    rw [hsub]

private theorem khintchine_coeff_le (m j : Nat) (hj : j ≤ m) :
    (Nat.choose (2 * m) (2 * j) : ℝ) * doubleFactRatio (m - j) ≤
      doubleFactRatio m * (Nat.choose m j : ℝ) := by
  dsimp only [doubleFactRatio]
  have h2m : (2 * j) ≤ 2 * m := by omega
  have hch1 : (Nat.choose (2 * m) (2 * j) : ℝ) *
      ((Nat.factorial (2 * j) : ℝ) * (Nat.factorial (2 * (m - j)) : ℝ)) =
      (Nat.factorial (2 * m) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial h2m
    have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
    rw [hsub, mul_assoc] at hnat
    exact_mod_cast hnat
  have hch2 : (Nat.choose m j : ℝ) *
      ((Nat.factorial j : ℝ) * (Nat.factorial (m - j) : ℝ)) =
      (Nat.factorial m : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hj
    rw [mul_assoc] at hnat
    exact_mod_cast hnat
  have hfac_bound : (2 : ℝ) ^ j * (Nat.factorial j : ℝ) ≤ (Nat.factorial (2 * j) : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le_double_factorial j
  have hpos1 : (0 : ℝ) < (Nat.factorial (2 * j) : ℝ) := by positivity [Nat.factorial_pos (2 * j)]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (m - j) * (Nat.factorial (m - j) : ℝ) := by
    positivity [Nat.factorial_pos (m - j)]
  have hpos3 : (0 : ℝ) < (2 : ℝ) ^ m * (Nat.factorial m : ℝ) := by
    positivity [Nat.factorial_pos m]
  have hpos4 : (0 : ℝ) < (Nat.factorial j : ℝ) * (Nat.factorial (m - j) : ℝ) := by
    positivity [Nat.factorial_pos j, Nat.factorial_pos (m - j)]
  have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ j * (2 : ℝ) ^ (m - j) := by
    rw [← pow_add]; congr 1; omega
  have hlhs_eq : (Nat.choose (2 * m) (2 * j) : ℝ) *
      ((Nat.factorial (2 * (m - j)) : ℝ) / ((2 : ℝ) ^ (m - j) * (Nat.factorial (m - j) : ℝ))) =
      (Nat.factorial (2 * m) : ℝ) /
        ((Nat.factorial (2 * j) : ℝ) * ((2 : ℝ) ^ (m - j) * (Nat.factorial (m - j) : ℝ))) := by
    have hneq1 : (Nat.factorial (2 * j) : ℝ) ≠ 0 := hpos1.ne'
    have hneq2 : (2 : ℝ) ^ (m - j) * (Nat.factorial (m - j) : ℝ) ≠ 0 := hpos2.ne'
    rw [← hch1]
    field_simp [hneq1, hneq2]
  have hrhs_eq : (Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) *
      (Nat.choose m j : ℝ) =
      (Nat.factorial (2 * m) : ℝ) /
        (((2 : ℝ) ^ j * (Nat.factorial j : ℝ)) * ((2 : ℝ) ^ (m - j) * (Nat.factorial (m - j) : ℝ))) := by
    have hneq3 : (2 : ℝ) ^ m * (Nat.factorial m : ℝ) ≠ 0 := hpos3.ne'
    have hneq4 : (Nat.factorial j : ℝ) * (Nat.factorial (m - j) : ℝ) ≠ 0 := hpos4.ne'
    have hch2' : (Nat.choose m j : ℝ) =
        (Nat.factorial m : ℝ) / ((Nat.factorial j : ℝ) * (Nat.factorial (m - j) : ℝ)) :=
      eq_div_of_mul_eq hneq4 hch2
    rw [hch2', hpow_split]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have h2mj : (2 : ℝ) ^ (m - j) ≠ 0 := by positivity
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity [Nat.factorial_pos j]
    have hfmj : (Nat.factorial (m - j) : ℝ) ≠ 0 := by positivity [Nat.factorial_pos (m - j)]
    have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity [Nat.factorial_pos m]
    field_simp [h2j, h2mj, hfj, hfmj, hfm]
  rw [hlhs_eq, hrhs_eq]
  refine div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by positivity [Nat.factorial_pos j]) hpos2)
    (mul_le_mul_of_nonneg_right hfac_bound hpos2.le)

/-- **Sharp Even-Moment Khintchine Inequality (`khintchine_even_moment_sharp`):**
For every `k m : Nat` and `a : Fin k → ℝ`,
`2^{-k} ∑_{ε : Fin k → Bool} (∑_i walshSignF ℝ (ε i) * a i)^{2m} ≤ doubleFactRatio m * (∑_i a_i^2)^m`. -/
theorem khintchine_even_moment_sharp :
    ∀ (k : Nat) (m : Nat) (a : Fin k → ℝ),
      (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool, (∑ i : Fin k, walshSignF ℝ (ε i) * a i) ^ (2 * m) ≤
        doubleFactRatio m * (∑ i : Fin k, a i ^ 2) ^ m
  | 0, m, a => by
      simp only [pow_zero, inv_one, one_mul]
      have hsum0 : (∑ ε : Fin 0 → Bool, (∑ i : Fin 0, walshSignF ℝ (ε i) * a i) ^ (2 * m)) =
          (0 : ℝ) ^ (2 * m) := by simp
      have ha0 : (∑ i : Fin 0, a i ^ 2) = 0 := by simp
      rw [hsum0, ha0]
      cases m with
      | zero => simp [doubleFactRatio]
      | succ m =>
          have h1 : 2 * (m + 1) ≠ 0 := by omega
          rw [zero_pow h1, zero_pow (Nat.succ_ne_zero m), mul_zero]
  | k + 1, m, a => by
      let a' : Fin k → ℝ := fun i => a i.succ
      have hsplit : ∑ ε : Fin (k + 1) → Bool, (∑ i : Fin (k + 1), walshSignF ℝ (ε i) * a i) ^ (2 * m) =
          ∑ ε' : Fin k → Bool,
            (((∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) + a 0) ^ (2 * m) +
             ((∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) - a 0) ^ (2 * m)) := by
        let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun ε => (ε 0, fun i => ε i.succ)
            left_inv := fun ⟨b, ε'⟩ => by ext <;> simp
            right_inv := fun ε => by
              funext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε' _ => ?_
        rw [Fintype.sum_bool]
        have hfalse : ∑ i : Fin (k + 1), walshSignF ℝ (e (false, ε') i) * a i =
            (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) + a 0 := by
          rw [Fin.sum_univ_succ]
          simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, walshSignF,
            Bool.false_eq_true, ↓reduceIte, one_mul, a']
          ring
        have htrue : ∑ i : Fin (k + 1), walshSignF ℝ (e (true, ε') i) * a i =
            (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) - a 0 := by
          rw [Fin.sum_univ_succ]
          simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, walshSignF, ↓reduceIte, a']
          ring
        rw [hfalse, htrue, add_comm]
      have hpow_inv : (2 ^ (k + 1) : ℝ)⁻¹ = (2 ^ k : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
        rw [pow_succ, mul_inv]
      rw [hsplit, hpow_inv]
      have hpull : (2 ^ k : ℝ)⁻¹ * (2 : ℝ)⁻¹ *
          ∑ ε' : Fin k → Bool,
            (((∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) + a 0) ^ (2 * m) +
             ((∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) - a 0) ^ (2 * m)) =
          (2 ^ k : ℝ)⁻¹ * ∑ ε' : Fin k → Bool,
            ∑ j ∈ Finset.range (m + 1),
              (Nat.choose (2 * m) (2 * j) : ℝ) *
                (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) ^ (2 * (m - j)) * a 0 ^ (2 * j) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ε' _ => ?_
        rw [← div_eq_inv_mul, rademacher_even_step]
      rw [hpull, Finset.sum_comm, Finset.mul_sum]
      have hterm_le : ∀ j ∈ Finset.range (m + 1),
          (2 ^ k : ℝ)⁻¹ * ∑ ε' : Fin k → Bool,
            (Nat.choose (2 * m) (2 * j) : ℝ) *
              (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) ^ (2 * (m - j)) * a 0 ^ (2 * j) ≤
          doubleFactRatio m * (Nat.choose m j : ℝ) *
            (∑ i : Fin k, a' i ^ 2) ^ (m - j) * (a 0 ^ 2) ^ j := by
        intro j hj
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hfactor : (2 ^ k : ℝ)⁻¹ * ∑ ε' : Fin k → Bool,
            (Nat.choose (2 * m) (2 * j) : ℝ) *
              (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) ^ (2 * (m - j)) * a 0 ^ (2 * j) =
            (Nat.choose (2 * m) (2 * j) : ℝ) *
              ((2 ^ k : ℝ)⁻¹ * ∑ ε' : Fin k → Bool,
                (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) ^ (2 * (m - j))) * (a 0 ^ 2) ^ j := by
          have h2j : a 0 ^ (2 * j) = (a 0 ^ 2) ^ j := pow_mul (a 0) 2 j
          rw [h2j, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hfactor]
        have hih := khintchine_even_moment_sharp k (m - j) a'
        have h1 : (Nat.choose (2 * m) (2 * j) : ℝ) *
            ((2 ^ k : ℝ)⁻¹ * ∑ ε' : Fin k → Bool,
              (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) ^ (2 * (m - j))) ≤
            (Nat.choose (2 * m) (2 * j) : ℝ) *
              (doubleFactRatio (m - j) * (∑ i : Fin k, a' i ^ 2) ^ (m - j)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        have h2 : (Nat.choose (2 * m) (2 * j) : ℝ) * doubleFactRatio (m - j) *
            (∑ i : Fin k, a' i ^ 2) ^ (m - j) ≤
            doubleFactRatio m * (Nat.choose m j : ℝ) * (∑ i : Fin k, a' i ^ 2) ^ (m - j) := by
          refine mul_le_mul_of_nonneg_right (khintchine_coeff_le m j hj_le) ?_
          exact pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
        have h3 : (Nat.choose (2 * m) (2 * j) : ℝ) *
            ((2 ^ k : ℝ)⁻¹ * ∑ ε' : Fin k → Bool,
              (∑ i : Fin k, walshSignF ℝ (ε' i) * a' i) ^ (2 * (m - j))) ≤
            doubleFactRatio m * (Nat.choose m j : ℝ) * (∑ i : Fin k, a' i ^ 2) ^ (m - j) := by
          linarith [h1, h2]
        exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (sq_nonneg _) j)
      have hsum_le := Finset.sum_le_sum hterm_le
      have hbinom : ∑ j ∈ Finset.range (m + 1),
          doubleFactRatio m * (Nat.choose m j : ℝ) *
            (∑ i : Fin k, a' i ^ 2) ^ (m - j) * (a 0 ^ 2) ^ j =
          doubleFactRatio m * (∑ i : Fin (k + 1), a i ^ 2) ^ m := by
        rw [Fin.sum_univ_succ, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [a']
        ring
      exact hsum_le.trans_eq hbinom

/-- **Even-Moment Khintchine Inequality (`khintchine_even_moment`):**
`2^{-k} ∑_{ε : Fin k → Bool} (∑_i walshSignF ℝ (ε i) * a i)^{2m} ≤ (2m)^m (∑_i a_i^2)^m`. -/
theorem khintchine_even_moment (k m : Nat) (a : Fin k → ℝ) :
    (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool, (∑ i : Fin k, walshSignF ℝ (ε i) * a i) ^ (2 * m) ≤
      (2 * (m : ℝ)) ^ m * (∑ i : Fin k, a i ^ 2) ^ m :=
  (khintchine_even_moment_sharp k m a).trans
    (mul_le_mul_of_nonneg_right (doubleFactRatio_le_pow m)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m))

/-! ## Section 3: Marcinkiewicz–Zygmund Symmetrization & Empirical Convolution Bound -/

/-- **Marcinkiewicz–Zygmund Symmetrization Bound (`mz_iid_even_moment_bound`):**
For any nonempty finite index type `α`, function `φ : α → ℝ`, `k ≥ 1`, `m ≥ 1`, let
`μ = |α|⁻¹ ∑_b φ b`. Then the `2m`-th moment of the empirical average deviation over `k` i.i.d.
samples satisfies
`|α|^{-k} ∑_{b : Fin k → α} (k⁻¹ ∑_i φ(b i) - μ)^{2m} ≤ (8m / k)^m · (|α|⁻¹ ∑_b φ(b)^{2m})`. -/
theorem mz_iid_even_moment_bound {α : Type*} [Fintype α] [Nonempty α]
    (φ : α → ℝ) {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let μ : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ b : α, φ b
    ((Fintype.card α : ℝ) ^ k)⁻¹ *
        ∑ b : Fin k → α, ((k : ℝ)⁻¹ * (∑ i : Fin k, φ (b i)) - μ) ^ (2 * m) ≤
      (8 * (m : ℝ) / (k : ℝ)) ^ m * ((Fintype.card α : ℝ)⁻¹ * ∑ b : α, φ b ^ (2 * m)) := by
  intro μ
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcard_fn : (Fintype.card (Fin k → α) : ℝ) = (Fintype.card α : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  -- Step 1: Jensen symmetrization over independent ghost tuple `b' : Fin k → α`
  have hjensen : ∀ b : Fin k → α,
      ((k : ℝ)⁻¹ * (∑ i : Fin k, φ (b i)) - μ) ^ (2 * m) ≤
        ((Fintype.card α : ℝ) ^ k)⁻¹ *
          ∑ b' : Fin k → α, ((k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i))) ^ (2 * m) := by
    intro b
    have hmean_b' : ((Fintype.card α : ℝ) ^ k)⁻¹ *
        ∑ b' : Fin k → α, ((k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i))) =
        (k : ℝ)⁻¹ * (∑ i : Fin k, φ (b i)) - μ := by
      have hcoord : ∀ i : Fin k,
          ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ b' : Fin k → α, φ (b' i) = μ := by
        intro i
        let e : (α × (Fin k → α)) ≃ (α × (Fin k → α)) := Equiv.refl _
        have hsum_i : ∑ b' : Fin k → α, φ (b' i) =
            (Fintype.card α : ℝ) ^ (k - 1) * ∑ x : α, φ x := by
          let e' : (α × ({j : Fin k // j ≠ i} → α)) ≃ (Fin k → α) :=
            { toFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
              invFun := fun f => (f i, fun j => f j.1)
              left_inv := fun ⟨x, g⟩ => by
                ext
                · simp
                · rename_i j; simp [j.2]
              right_inv := fun f => by
                funext j; by_cases h : j = i <;> simp [h] }
          rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
          have hconst : ∀ x : α, ∑ _g : {j : Fin k // j ≠ i} → α, φ x =
              ((Fintype.card α : ℝ) ^ (k - 1)) * φ x := by
            intro x
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
            have hsubcard : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
              have h1 : Fintype.card {j : Fin k // j = i} = 1 := Fintype.card_unique
              rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
            rw [hsubcard]; push_cast; rfl
          have hsimp : ∀ x : α,
              ∑ g : {j : Fin k // j ≠ i} → α, φ (e' (x, g) i) =
              ((Fintype.card α : ℝ) ^ (k - 1)) * φ x := by
            intro x
            simp only [e', Equiv.coe_fn_mk, ↓reduceDIte]
            exact hconst x
          simp_rw [hsimp, ← Finset.mul_sum]
        rw [hsum_i]
        dsimp only [μ]
        have hk1 : k = (k - 1) + 1 := by omega
        have hpow_k : (Fintype.card α : ℝ) ^ k = (Fintype.card α : ℝ) ^ (k - 1) * (Fintype.card α : ℝ) := by
          conv_lhs => rw [hk1, pow_succ]
        rw [hpow_k]
        field_simp [hα_pos.ne']
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fn]
      have hsplit : ((Fintype.card α : ℝ) ^ k)⁻¹ *
          ((k : ℝ)⁻¹ * ∑ i : Fin k, ((Fintype.card α : ℝ) ^ k * φ (b i) -
            ∑ b' : Fin k → α, φ (b' i))) =
          (k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) -
            ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ b' : Fin k → α, φ (b' i)) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (Fintype.card α : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hne]
      rw [← Finset.sum_sub_distrib, hsplit]
      simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    rw [← hmean_b']
    have hcard_eq : ((Finset.univ : Finset (Fin k → α)).card : ℝ) = (Fintype.card α : ℝ) ^ k := by
      rw [Finset.card_univ, hcard_fn]
    rw [← hcard_eq]
    exact avg_pow_two_mul_le Finset.univ Finset.univ_nonempty m _
  -- Step 2: Average over `b` and insert Rademacher signs `ε : Fin k → Bool` by symmetry
  have hsymm : ∀ ε : Fin k → Bool,
      ∑ b : Fin k → α, ∑ b' : Fin k → α,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i))) ^ (2 * m) =
      ∑ b : Fin k → α, ∑ b' : Fin k → α,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m) := by
    intro ε
    let swapE : ((Fin k → α) × (Fin k → α)) ≃ ((Fin k → α) × (Fin k → α)) :=
      { toFun := fun p => (fun i => if ε i then p.2 i else p.1 i,
                           fun i => if ε i then p.1 i else p.2 i)
        invFun := fun p => (fun i => if ε i then p.2 i else p.1 i,
                            fun i => if ε i then p.1 i else p.2 i)
        left_inv := fun ⟨b, b'⟩ => by
          ext i <;> cases h : ε i <;> simp [h]
        right_inv := fun ⟨b, b'⟩ => by
          ext i <;> cases h : ε i <;> simp [h] }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp swapE]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [swapE, Equiv.coe_fn_mk, walshSignF]
    cases ε i <;> simp
  have hstep1 : ((Fintype.card α : ℝ) ^ k)⁻¹ *
      ∑ b : Fin k → α, ((k : ℝ)⁻¹ * (∑ i : Fin k, φ (b i)) - μ) ^ (2 * m) ≤
      ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
        ((2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool, ∑ b : Fin k → α, ∑ b' : Fin k → α,
          ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m))) := by
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun b _ => hjensen b)
      (by positivity : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ k)⁻¹)
    rw [← Finset.mul_sum] at h1
    have havg_ε : ∑ b : Fin k → α, ∑ b' : Fin k → α,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i))) ^ (2 * m) =
        (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool, ∑ b : Fin k → α, ∑ b' : Fin k → α,
          ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m) := by
      simp_rw [← hsymm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rwa [havg_ε] at h1
  -- Step 3: Apply Khintchine + power-mean convexity on each pair `(b, b')`
  have hkhint_pair : ∀ b b' : Fin k → α,
      (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m) ≤
      (2 * (m : ℝ) / (k : ℝ)) ^ m *
        ((k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i)) ^ (2 * m)) := by
    intro b b'
    have hpull_k : (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m) =
        ((k : ℝ)⁻¹) ^ (2 * m) * ((2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool,
          (∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m)) := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      ring
    rw [hpull_k]
    have hkh := khintchine_even_moment k m (fun i => φ (b i) - φ (b' i))
    have h1 := mul_le_mul_of_nonneg_left hkh (by positivity : (0 : ℝ) ≤ ((k : ℝ)⁻¹) ^ (2 * m))
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    have hpm := avg_pow_le_of_nonneg (Finset.univ : Finset (Fin k)) hne m
      (fun i => (φ (b i) - φ (b' i)) ^ 2) (fun i _ => sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at hpm
    have hpow2m : ∀ i : Fin k, ((φ (b i) - φ (b' i)) ^ 2) ^ m = (φ (b i) - φ (b' i)) ^ (2 * m) :=
      fun i => (pow_mul _ 2 m).symm
    simp_rw [hpow2m] at hpm
    have h2 : ((k : ℝ)⁻¹) ^ (2 * m) * ((2 * (m : ℝ)) ^ m *
        (∑ i : Fin k, (φ (b i) - φ (b' i)) ^ 2) ^ m) =
        (2 * (m : ℝ) / (k : ℝ)) ^ m *
          (((k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i)) ^ 2) ^ m) := by
      rw [mul_pow, div_eq_mul_inv, mul_pow, pow_mul, pow_two]
      ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpm (by positivity))
  -- Step 4: Bound `(φ(b i) - φ(b' i))^{2m} ≤ 2^{2m-1} (φ(b i)^{2m} + φ(b' i)^{2m})` and average
  have hswap_sum : (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool, ∑ b : Fin k → α, ∑ b' : Fin k → α,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m) =
      ∑ b : Fin k → α, ∑ b' : Fin k → α, (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Bool)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hswap_sum] at hstep1
  have hstep2 : ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
      ∑ b : Fin k → α, ∑ b' : Fin k → α, (2 ^ k : ℝ)⁻¹ * ∑ ε : Fin k → Bool,
        ((k : ℝ)⁻¹ * ∑ i : Fin k, walshSignF ℝ (ε i) * (φ (b i) - φ (b' i))) ^ (2 * m)) ≤
      (2 * (m : ℝ) / (k : ℝ)) ^ m *
        (((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
          ∑ b : Fin k → α, ∑ b' : Fin k → α,
            (k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i)) ^ (2 * m))) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      Finset.sum_le_sum (s := Finset.univ) fun b' _ => hkhint_pair b b'
    simp_rw [← Finset.mul_sum] at hsum ⊢
    have hm1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ k)⁻¹)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ k)⁻¹)
    linarith
  have hdiff_le : ∀ b b' : Fin k → α, ∀ i : Fin k,
      (φ (b i) - φ (b' i)) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m - 1) * (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)) := by
    intro b b' i
    have hneg : (-φ (b' i)) ^ (2 * m) = φ (b' i) ^ (2 * m) := by
      rw [pow_mul, pow_mul, neg_sq]
    simpa [sub_eq_add_neg, hneg] using add_pow_two_mul_le (φ (b i)) (-φ (b' i)) hm
  have hcoord_2m : ∀ i : Fin k,
      ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ b : Fin k → α, φ (b i) ^ (2 * m) =
        (Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x ^ (2 * m) := by
    intro i
    let e' : (α × ({j : Fin k // j ≠ i} → α)) ≃ (Fin k → α) :=
      { toFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
        invFun := fun f => (f i, fun j => f j.1)
        left_inv := fun ⟨x, g⟩ => by
          ext
          · simp
          · rename_i j; simp [j.2]
        right_inv := fun f => by
          funext j; by_cases h : j = i <;> simp [h] }
    rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
    have hsimp : ∀ x : α,
        ∑ g : {j : Fin k // j ≠ i} → α, φ (e' (x, g) i) ^ (2 * m) =
        ((Fintype.card α : ℝ) ^ (k - 1)) * φ x ^ (2 * m) := by
      intro x
      simp only [e', Equiv.coe_fn_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, nsmul_eq_mul]
      have hsubcard : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
        have h1 : Fintype.card {j : Fin k // j = i} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
      rw [hsubcard]; push_cast; rfl
    simp_rw [hsimp, ← Finset.mul_sum]
    have hk1 : k = (k - 1) + 1 := by omega
    have hpow_k : (Fintype.card α : ℝ) ^ k = (Fintype.card α : ℝ) ^ (k - 1) * (Fintype.card α : ℝ) := by
      conv_lhs => rw [hk1, pow_succ]
    rw [hpow_k]
    field_simp [hα_pos.ne']
  have hstep3 : ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
      ∑ b : Fin k → α, ∑ b' : Fin k → α,
        (k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i)) ^ (2 * m)) ≤
      (2 : ℝ) ^ (2 * m) * ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x ^ (2 * m)) := by
    have hsum1 : ∑ b : Fin k → α, ∑ b' : Fin k → α,
        (k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i)) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m - 1) * ((k : ℝ)⁻¹ * ∑ i : Fin k,
          ∑ b : Fin k → α, ∑ b' : Fin k → α, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m))) := by
      have h1 : ∑ b : Fin k → α, ∑ b' : Fin k → α,
          (k : ℝ)⁻¹ * ∑ i : Fin k, (φ (b i) - φ (b' i)) ^ (2 * m) ≤
          ∑ b : Fin k → α, ∑ b' : Fin k → α,
            (k : ℝ)⁻¹ * ∑ i : Fin k,
              (2 : ℝ) ^ (2 * m - 1) * (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdiff_le b b' i) (by positivity)
      refine h1.trans_eq ?_
      simp_rw [← Finset.mul_sum]
      have hsw : ∑ b : Fin k → α, ∑ b' : Fin k → α, ∑ i : Fin k,
          (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)) =
          ∑ i : Fin k, ∑ b : Fin k → α, ∑ b' : Fin k → α,
            (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)) := by
        have hinner : ∀ b : Fin k → α,
            ∑ b' : Fin k → α, ∑ i : Fin k, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)) =
            ∑ i : Fin k, ∑ b' : Fin k → α, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)) :=
          fun _ => Finset.sum_comm
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [hsw]
      ring
    have heval : ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
        ((2 : ℝ) ^ (2 * m - 1) * ((k : ℝ)⁻¹ * ∑ i : Fin k,
          ∑ b : Fin k → α, ∑ b' : Fin k → α, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m))))) =
        (2 : ℝ) ^ (2 * m) * ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x ^ (2 * m)) := by
      have hinner : ∀ i : Fin k,
          ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
            ∑ b : Fin k → α, ∑ b' : Fin k → α, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m))) =
          2 * ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x ^ (2 * m)) := by
        intro i
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fn]
        rw [← Finset.mul_sum]
        have hne : (Fintype.card α : ℝ) ^ k ≠ 0 := by positivity
        have hsimp : ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
            ((Fintype.card α : ℝ) ^ k * ∑ b : Fin k → α, φ (b i) ^ (2 * m) +
             (Fintype.card α : ℝ) ^ k * ∑ b' : Fin k → α, φ (b' i) ^ (2 * m))) =
            ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ b : Fin k → α, φ (b i) ^ (2 * m) +
            ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ b' : Fin k → α, φ (b' i) ^ (2 * m) := by
          field_simp [hne]
        rw [hsimp, hcoord_2m i]
        ring
      have hrearr : ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
          ((2 : ℝ) ^ (2 * m - 1) * ((k : ℝ)⁻¹ * ∑ i : Fin k,
            ∑ b : Fin k → α, ∑ b' : Fin k → α, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m))))) =
          (2 : ℝ) ^ (2 * m - 1) * ((k : ℝ)⁻¹ * ∑ i : Fin k,
            ((Fintype.card α : ℝ) ^ k)⁻¹ * (((Fintype.card α : ℝ) ^ k)⁻¹ *
              ∑ b : Fin k → α, ∑ b' : Fin k → α, (φ (b i) ^ (2 * m) + φ (b' i) ^ (2 * m)))) := by
        simp_rw [← Finset.mul_sum]
        ring
      rw [hrearr]
      simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hexp : 2 * m = (2 * m - 1) + 1 := by omega
      have h2eq : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m) := by
        conv_rhs => rw [hexp, pow_succ]
      rw [← mul_assoc (k : ℝ)⁻¹, inv_mul_cancel₀ hk_pos.ne', one_mul, ← mul_assoc, h2eq]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ k)⁻¹))
      (by positivity : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ k)⁻¹)
    exact hmul.trans_eq heval
  have hconst_eq : (2 * (m : ℝ) / (k : ℝ)) ^ m * (2 : ℝ) ^ (2 * m) =
      (8 * (m : ℝ) / (k : ℝ)) ^ m := by
    rw [pow_mul, ← mul_pow]
    congr 1; ring
  have hcomb := hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity)))
  rwa [← mul_assoc, hconst_eq] at hcomb

/-- **Croot–Sisask Empirical Convolution Concentration (`croot_sisask_empirical_moment_bound`):**
For every `f : Assignment n → ℝ`, nonempty `B : Assignment n → Bool`, `k ≥ 1`, and `m ≥ 1`,
`𝔼_{b ∈ B^k}[‖k⁻¹ ∑_i T_{b_i} f - f * μ_B‖_{2m}^{2m}] ≤ (8m / k)^m ‖f‖_{2m}^{2m}`. -/
theorem croot_sisask_empirical_moment_bound {n : Nat} (f : Assignment n → ℝ)
    (B : Assignment n → Bool) (hB : (supportFinset B).Nonempty)
    {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let Bsub := {b : Assignment n // b ∈ supportFinset B}
    (((supportFinset B).card : ℝ) ^ k)⁻¹ *
      ∑ b : Fin k → Bsub,
        avgMoment2m m (fun x => (k : ℝ)⁻¹ * (∑ i : Fin k, f (vecXor x (b i).1)) -
          convUniform f B x) ≤
      (8 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f := by
  intro Bsub
  have : Nonempty Bsub := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  have hcardB : Fintype.card Bsub = (supportFinset B).card := Fintype.card_coe (supportFinset B)
  have hswap : (((supportFinset B).card : ℝ) ^ k)⁻¹ *
      ∑ b : Fin k → Bsub, avgMoment2m m (fun x =>
        (k : ℝ)⁻¹ * (∑ i : Fin k, f (vecXor x (b i).1)) - convUniform f B x) =
      (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
        ((Fintype.card Bsub : ℝ) ^ k)⁻¹ *
          ∑ b : Fin k → Bsub,
            ((k : ℝ)⁻¹ * (∑ i : Fin k, f (vecXor x (b i).1)) -
              (Fintype.card Bsub : ℝ)⁻¹ * ∑ y : Bsub, f (vecXor x y.1)) ^ (2 * m) := by
    dsimp only [avgMoment2m, convUniform]
    rw [← hcardB]
    have h1 : ∀ x : Assignment n,
        (Fintype.card Bsub : ℝ)⁻¹ * ∑ y ∈ supportFinset B, f (vecXor x y) =
        (Fintype.card Bsub : ℝ)⁻¹ * ∑ y : Bsub, f (vecXor x y.1) := fun x => by
      rw [Finset.sum_coe_sort (supportFinset B) (fun y => f (vecXor x y))]
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  rw [hswap]
  have hpt : ∀ x : Assignment n,
      ((Fintype.card Bsub : ℝ) ^ k)⁻¹ *
        ∑ b : Fin k → Bsub,
          ((k : ℝ)⁻¹ * (∑ i : Fin k, f (vecXor x (b i).1)) -
            (Fintype.card Bsub : ℝ)⁻¹ * ∑ y : Bsub, f (vecXor x y.1)) ^ (2 * m) ≤
      (8 * (m : ℝ) / (k : ℝ)) ^ m *
        ((Fintype.card Bsub : ℝ)⁻¹ * ∑ y : Bsub, f (vecXor x y.1) ^ (2 * m)) :=
    fun x => mz_iid_even_moment_bound (fun y : Bsub => f (vecXor x y.1)) hk hm
  have h1 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x)
    (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)
  have heval : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
      (8 * (m : ℝ) / (k : ℝ)) ^ m *
        ((Fintype.card Bsub : ℝ)⁻¹ * ∑ y : Bsub, f (vecXor x y.1) ^ (2 * m)) =
      (8 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hshift : ∀ y : Bsub,
        ∑ x : Assignment n, f (vecXor x y.1) ^ (2 * m) = ∑ x : Assignment n, f x ^ (2 * m) :=
      fun y => sum_xor_shift y.1 (fun x => f x ^ (2 * m))
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card Bsub : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := Bsub) |>.ne'
    dsimp only [avgMoment2m]
    field_simp [hne]
  exact h1.trans_eq heval

/-! ## Section 4: Croot–Sisask `L^{2m}` Almost-Period Extraction & Iterated Stability -/

/-- **Croot–Sisask (2010) `L^{2m}` Almost-Periodicity Theorem (`croot_sisask_almost_periods`):**
Given `f : Assignment n → ℝ`, nonempty `B S : Assignment n → Bool`, `k ≥ 1`, and `m ≥ 1`,
there exists a nonempty set `T : Assignment n → Bool` such that:
1. `T ⊆ S + S`;
2. `|S| · |B|^k ≤ 2 · |T| · |B + S|^k` (and in particular `|S| · |B|^k ≤ 2 · |T| · (2^n)^k`);
3. For every `t ∈ T`,
   `‖T_t (f * μ_B) - (f * μ_B)‖_{2m}^{2m} ≤ 2 · (32 m / k)^m · ‖f‖_{2m}^{2m}`. -/
theorem croot_sisask_almost_periods {n : Nat} (f : Assignment n → ℝ)
    (B S : Assignment n → Bool) (hB : (supportFinset B).Nonempty) (hS : (supportFinset S).Nonempty)
    {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ T : Assignment n → Bool,
      (supportFinset T).Nonempty ∧
      (∀ t : Assignment n, T t = true → ∃ s₁ s₂ : Assignment n,
        S s₁ = true ∧ S s₂ = true ∧ vecXor s₁ s₂ = t) ∧
      ((supportFinset S).card * (supportFinset B).card ^ k ≤
        2 * (supportFinset T).card * (supportFinset (sumsetBool B S)).card ^ k) ∧
      (∀ t : Assignment n, T t = true →
        avgMoment2m m (fun x => translateFn t (convUniform f B) x - convUniform f B x) ≤
          2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f) := by
  classical
  let Bsub := {b : Assignment n // b ∈ supportFinset B}
  let BSfin := supportFinset (sumsetBool B S)
  let BSsub := {z : Assignment n // z ∈ BSfin}
  let thresh : ℝ := 2 * (8 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f
  let errFn : (Fin k → Bsub) → ℝ := fun b =>
    avgMoment2m m (fun x => (k : ℝ)⁻¹ * (∑ i : Fin k, f (vecXor x (b i).1)) - convUniform f B x)
  let good : Finset (Fin k → Bsub) := Finset.univ.filter fun b => errFn b ≤ thresh
  have hBcard : Fintype.card Bsub = (supportFinset B).card := Fintype.card_coe (supportFinset B)
  have hBpos : 0 < (supportFinset B).card := Finset.card_pos.mpr hB
  have hSpos : 0 < (supportFinset S).card := Finset.card_pos.mpr hS
  -- Step 1: Markov's inequality yields `2 * good.card ≥ |B|^k`
  have hgood_card : (supportFinset B).card ^ k ≤ 2 * good.card := by
    by_cases hf0 : avgMoment2m m f = 0
    · have hall : good = Finset.univ := by
        ext b
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hmean := croot_sisask_empirical_moment_bound f B hB hk hm
        rw [hf0, mul_zero] at hmean
        have hsum0 : ∑ b' : Fin k → Bsub, errFn b' ≤ 0 := by
          have hpos : (0 : ℝ) < (((supportFinset B).card : ℝ) ^ k)⁻¹ := by positivity
          exact nonpos_of_mul_nonpos_right hmean hpos
        have hle := Finset.single_le_sum (f := errFn) (fun b' _ => avgMoment2m_nonneg m _)
          (Finset.mem_univ b)
        have herr0 : errFn b = 0 := le_antisymm (hle.trans hsum0) (avgMoment2m_nonneg m _)
        dsimp only [thresh]; rw [hf0, mul_zero, herr0]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hBcard]
      omega
    · have hfpos : 0 < avgMoment2m m f :=
        lt_of_le_of_ne (avgMoment2m_nonneg m f) (Ne.symm hf0)
      have hth_pos : 0 < thresh := by
        dsimp only [thresh]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      let bad : Finset (Fin k → Bsub) := Finset.univ \ good
      have hbad_sum : (bad.card : ℝ) * thresh ≤ ∑ b : Fin k → Bsub, errFn b := by
        calc
          (bad.card : ℝ) * thresh = ∑ _b ∈ bad, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ b ∈ bad, errFn b := Finset.sum_le_sum fun b hb => by
                have hnot : ¬ (errFn b ≤ thresh) := by
                  have h1 := (Finset.mem_sdiff.mp hb).2
                  simpa [good] using h1
                linarith
          _ ≤ ∑ b : Fin k → Bsub, errFn b :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
                  (fun b _ _ => avgMoment2m_nonneg m _)
      have hmean := croot_sisask_empirical_moment_bound f B hB hk hm
      have hsum_le : ∑ b : Fin k → Bsub, errFn b ≤
          ((supportFinset B).card : ℝ) ^ k * ((8 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f) := by
        have hpos : (0 : ℝ) < ((supportFinset B).card : ℝ) ^ k := by positivity
        have hm' := mul_le_mul_of_nonneg_left hmean hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hm'
      have hbad_le : (bad.card : ℝ) * thresh ≤ ((supportFinset B).card : ℝ) ^ k * (thresh / 2) := by
        have hth2 : thresh / 2 = (8 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f := by
          dsimp only [thresh]; ring
        rw [hth2]
        exact hbad_sum.trans hsum_le
      have hbad_half : 2 * bad.card ≤ (supportFinset B).card ^ k := by
        have hr : (2 * (bad.card : ℝ)) ≤ ((supportFinset B).card : ℝ) ^ k := by
          nlinarith [hbad_le, hth_pos]
        exact_mod_cast hr
      have htot : good.card + bad.card = (supportFinset B).card ^ k := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hBcard] at h
        change bad.card + good.card = (supportFinset B).card ^ k at h
        omega
      omega
  -- Step 2: Pigeonhole over `z : Fin k → BSsub` counting fibers `S_z`
  have hBS_nonempty : BSfin.Nonempty := by
    obtain ⟨b0, hb0⟩ := hB
    obtain ⟨s0, hs0⟩ := hS
    refine ⟨vecXor b0 s0, ?_⟩
    dsimp only [BSfin, supportFinset]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (sumsetBool_eq_true B S _).mpr ⟨b0, s0, ?_, ?_, rfl⟩⟩
    · exact (Finset.mem_filter.mp hb0).2
    · exact (Finset.mem_filter.mp hs0).2
  have : Nonempty BSsub := ⟨⟨hBS_nonempty.choose, hBS_nonempty.choose_spec⟩⟩
  let fiber : (Fin k → BSsub) → Finset (Assignment n) := fun z =>
    (supportFinset S).filter fun s =>
      ∃ b ∈ good, ∀ i : Fin k, vecXor (b i).1 s = (z i).1
  have hsum_fibers : ∑ z : Fin k → BSsub, (fiber z).card = good.card * (supportFinset S).card := by
    have hmap : ∀ (b : Fin k → Bsub) (s : Assignment n),
        s ∈ supportFinset S → ∀ i : Fin k, vecXor (b i).1 s ∈ BSfin := by
      intro b s hs i
      dsimp only [BSfin, supportFinset]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (sumsetBool_eq_true B S _).mpr ⟨(b i).1, s, ?_, ?_, rfl⟩⟩
      · exact (Finset.mem_filter.mp (b i).2).2
      · exact (Finset.mem_filter.mp hs).2
    have hbij : (Finset.univ.sigma fiber).card = (good ×ˢ supportFinset S).card := by
      refine Finset.card_bij
        (fun p hp =>
          let b : Fin k → Bsub := fun i =>
            ⟨vecXor (p.1 i).1 p.2, by
              have hp2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
              obtain ⟨b0, _, hb0⟩ := hp2
              have heq : vecXor (p.1 i).1 p.2 = (b0 i).1 := by
                rw [← hb0 i, vecXor_assoc, vecXor_self, vecXor_zero_right]
              rw [heq]; exact (b0 i).2⟩
          (b, p.2)) ?_ ?_ ?_
      · intro p hp
        have hp2 := Finset.mem_sigma.mp hp |>.2
        have hs : p.2 ∈ supportFinset S := (Finset.mem_filter.mp hp2).1
        obtain ⟨b0, hb0_good, hb0_eq⟩ := (Finset.mem_filter.mp hp2).2
        rw [Finset.mem_product]
        refine ⟨?_, hs⟩
        have hbeq : ∀ i : Fin k, vecXor (p.1 i).1 p.2 = (b0 i).1 := fun i => by
          rw [← hb0_eq i, vecXor_assoc, vecXor_self, vecXor_zero_right]
        have hfun : (fun i : Fin k => (⟨vecXor (p.1 i).1 p.2, by
            rw [hbeq i]; exact (b0 i).2⟩ : Bsub)) = b0 := by
          funext i; apply Subtype.ext; exact hbeq i
        convert hb0_good using 1
      · intro p₁ hp₁ p₂ hp₂ heq
        have hs_eq : p₁.2 = p₂.2 := congrArg Prod.snd heq
        have hb_eq : ∀ i : Fin k, vecXor (p₁.1 i).1 p₁.2 = vecXor (p₂.1 i).1 p₂.2 := by
          intro i
          have h1 := congrArg (fun q : (Fin k → Bsub) × Assignment n => (q.1 i).1) heq
          exact h1
        apply Sigma.ext
        · funext i
          apply Subtype.ext
          have h1 := hb_eq i
          rw [hs_eq] at h1
          have h2 := congrArg (fun w => vecXor w p₂.2) h1
          simpa [vecXor_assoc, vecXor_self, vecXor_zero_right] using h2
        · simp [hs_eq]
      · intro q hq
        rw [Finset.mem_product] at hq
        let z : Fin k → BSsub := fun i => ⟨vecXor (q.1 i).1 q.2, hmap q.1 q.2 hq.2 i⟩
        refine ⟨⟨z, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨hq.2, q.1, hq.1, fun i => rfl⟩
        · apply Prod.ext
          · funext i
            apply Subtype.ext
            dsimp only [z]
            rw [vecXor_assoc, vecXor_self, vecXor_zero_right]
          · rfl
    rw [Finset.card_sigma, Finset.card_product] at hbij
    exact hbij
  have hmax_ex : ∃ z : Fin k → BSsub,
      good.card * (supportFinset S).card ≤ (BSfin.card ^ k) * (fiber z).card := by
    have hne : (Finset.univ : Finset (Fin k → BSsub)).Nonempty := Finset.univ_nonempty
    obtain ⟨z, _, hz_max⟩ := Finset.exists_max_image Finset.univ (fun z => (fiber z).card) hne
    refine ⟨z, ?_⟩
    calc
      good.card * (supportFinset S).card = ∑ z' : Fin k → BSsub, (fiber z').card := hsum_fibers.symm
      _ ≤ ∑ _z' : Fin k → BSsub, (fiber z).card := Finset.sum_le_sum fun z' _ => hz_max z' (Finset.mem_univ _)
      _ = (Fintype.card (Fin k → BSsub)) * (fiber z).card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (BSfin.card ^ k) * (fiber z).card := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨z, hz_card⟩ := hmax_ex
  have hgood_pos : 0 < good.card := by
    have hpow_pos : 0 < (supportFinset B).card ^ k := Nat.pow_pos hBpos
    omega
  have hfiber_pos : 0 < (fiber z).card := by
    have hprod_pos : 0 < good.card * (supportFinset S).card := Nat.mul_pos hgood_pos hSpos
    by_contra h0
    have hz0 : (fiber z).card = 0 := by omega
    rw [hz0, Nat.mul_zero] at hz_card
    omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hfiber_pos
  -- Step 3: Define `T := s₀ ⊕ fiber z`
  let T : Assignment n → Bool := fun t => decide (vecXor s₀ t ∈ fiber z)
  have hT_supp : supportFinset T = (fiber z).image (fun s => vecXor s₀ s) := by
    ext t
    simp only [supportFinset, T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff,
      Finset.mem_image]
    constructor
    · intro ht
      exact ⟨vecXor s₀ t, ht, by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]⟩
    · rintro ⟨s, hs, rfl⟩
      rwa [← vecXor_assoc, vecXor_self, vecXor_zero_left]
  have hT_card : (supportFinset T).card = (fiber z).card := by
    rw [hT_supp]
    refine Finset.card_image_of_injective _ fun s₁ s₂ h => ?_
    have h' := congrArg (fun w => vecXor s₀ w) h
    simpa [← vecXor_assoc, vecXor_self, vecXor_zero_left] using h'
  refine ⟨T, Finset.card_pos.mp (hT_card ▸ hfiber_pos), ?_, ?_, ?_⟩
  · intro t ht
    have hmem : vecXor s₀ t ∈ fiber z := by simpa [T] using ht
    have hs0S : S s₀ = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₀).1).2
    have hstS : S (vecXor s₀ t) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    exact ⟨s₀, vecXor s₀ t, hs0S, hstS, by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]⟩
  · rw [hT_card]
    calc
      (supportFinset S).card * (supportFinset B).card ^ k
          ≤ (supportFinset S).card * (2 * good.card) := Nat.mul_le_mul_left _ hgood_card
      _ = 2 * (good.card * (supportFinset S).card) := by ring
      _ ≤ 2 * (BSfin.card ^ k * (fiber z).card) := Nat.mul_le_mul_left 2 hz_card
      _ = 2 * (fiber z).card * BSfin.card ^ k := by ring
  · intro t ht
    have hmem : vecXor s₀ t ∈ fiber z := by simpa [T] using ht
    let s₁ := vecXor s₀ t
    have hts : vecXor s₀ s₁ = t := by
      dsimp only [s₁]; rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
    let h : Assignment n → ℝ := fun x => (k : ℝ)⁻¹ * ∑ i : Fin k, f (vecXor x (z i).1)
    have herr_of_fiber : ∀ s ∈ fiber z,
        avgMoment2m m (fun x => h x - translateFn s (convUniform f B) x) ≤ thresh := by
      intro s hs
      obtain ⟨b, hb_good, hb_eq⟩ := (Finset.mem_filter.mp hs).2
      have hgb : errFn b ≤ thresh := (Finset.mem_filter.mp hb_good).2
      have hshift : avgMoment2m m (fun x => h x - translateFn s (convUniform f B) x) = errFn b := by
        rw [← avgMoment2m_translate m s]
        dsimp only [avgMoment2m, errFn, translateFn, h]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have harg : vecXor (vecXor x s) s = x := by
          rw [vecXor_assoc, vecXor_self, vecXor_zero_right]
        rw [harg]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hb_eq i, vecXor_comm (b i).1 s, ← vecXor_assoc, vecXor_assoc x s s, vecXor_self,
          vecXor_zero_right]
      rwa [hshift]
    have h0 := herr_of_fiber s₀ hs₀
    have h1 := herr_of_fiber s₁ hmem
    have hshift_t : avgMoment2m m (fun x => translateFn t (convUniform f B) x - convUniform f B x) =
        avgMoment2m m (fun x => translateFn s₁ (convUniform f B) x - translateFn s₀ (convUniform f B) x) := by
      rw [← avgMoment2m_translate m s₀]
      dsimp only [avgMoment2m, translateFn]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vecXor_assoc x s₀ t]
    rw [hshift_t]
    have htri : avgMoment2m m (fun x => translateFn s₁ (convUniform f B) x -
        translateFn s₀ (convUniform f B) x) ≤
        (2 : ℝ) ^ (2 * m - 1) *
          (avgMoment2m m (fun x => h x - translateFn s₁ (convUniform f B) x) +
           avgMoment2m m (fun x => h x - translateFn s₀ (convUniform f B) x)) := by
      dsimp only [avgMoment2m]
      conv_rhs => rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
        (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)
      have hdecomp : translateFn s₁ (convUniform f B) x - translateFn s₀ (convUniform f B) x =
          (-(h x - translateFn s₁ (convUniform f B) x)) + (h x - translateFn s₀ (convUniform f B) x) := by
        ring
      rw [hdecomp]
      have hneg : (-(h x - translateFn s₁ (convUniform f B) x)) ^ (2 * m) =
          (h x - translateFn s₁ (convUniform f B) x) ^ (2 * m) := by
        rw [pow_mul, pow_mul, neg_sq]
      have hbase := add_pow_two_mul_le
        (-(h x - translateFn s₁ (convUniform f B) x))
        (h x - translateFn s₀ (convUniform f B) x) hm
      rw [hneg] at hbase
      exact hbase
    have hbound : (2 : ℝ) ^ (2 * m - 1) *
        (avgMoment2m m (fun x => h x - translateFn s₁ (convUniform f B) x) +
         avgMoment2m m (fun x => h x - translateFn s₀ (convUniform f B) x)) ≤
        2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f := by
      have hsum2 : avgMoment2m m (fun x => h x - translateFn s₁ (convUniform f B) x) +
          avgMoment2m m (fun x => h x - translateFn s₀ (convUniform f B) x) ≤ 2 * thresh := by
        linarith
      have h2m : (2 : ℝ) ^ (2 * m - 1) * (2 * thresh) =
          2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f := by
        dsimp only [thresh]
        have hexp : 2 * m = (2 * m - 1) + 1 := by omega
        have h2pow : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m) := by
          conv_rhs => rw [hexp, pow_succ]
        have h4m : (2 : ℝ) ^ (2 * m) * (8 * (m : ℝ) / (k : ℝ)) ^ m =
            (32 * (m : ℝ) / (k : ℝ)) ^ m := by
          rw [pow_mul, ← mul_pow]
          congr 1; ring
        calc
          (2 : ℝ) ^ (2 * m - 1) * (2 * (2 * (8 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f))
              = 2 * (((2 : ℝ) ^ (2 * m - 1) * 2) * (8 * (m : ℝ) / (k : ℝ)) ^ m) * avgMoment2m m f := by
                ring
          _ = 2 * ((2 : ℝ) ^ (2 * m) * (8 * (m : ℝ) / (k : ℝ)) ^ m) * avgMoment2m m f := by
                rw [h2pow]
          _ = 2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m f := by rw [h4m]
      exact (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq h2m
    exact htri.trans hbound

private def tupleXor {n : Nat} {S : Finset (Assignment n)} :
    ∀ j : Nat, (Fin j → {t : Assignment n // t ∈ S}) → Assignment n
  | 0, _ => vecZero n
  | j + 1, t => vecXor (tupleXor j (fun i => t i.castSucc)) (t (Fin.last j)).1

private def prefixXor {n r : Nat} {S : Finset (Assignment n)}
    (t : Fin r → {t : Assignment n // t ∈ S}) : (j : Nat) → j ≤ r → Assignment n
  | 0, _ => vecZero n
  | j + 1, hj => vecXor (prefixXor t j (by omega)) (t ⟨j, hj⟩).1

/-- **Iterated `r`-Fold Convolution Stability (`avgMoment2m_iterConvUniform_sub_le`):**
If every `t ∈ T` satisfies `‖T_t g - g‖_{2m}^{2m} ≤ C`, then the `r`-fold uniform convolution
`g * μ_T^{(r)}` satisfies `‖g * μ_T^{(r)} - g‖_{2m}^{2m} ≤ r^{2m} * C` for all `r ≥ 1`. -/
theorem avgMoment2m_iterConvUniform_sub_le {n : Nat} (g : Assignment n → ℝ)
    (T : Assignment n → Bool) (hT : (supportFinset T).Nonempty)
    {m : Nat} (C : ℝ) (_hC : 0 ≤ C)
    (hstep : ∀ t : Assignment n, T t = true →
      avgMoment2m m (fun x => translateFn t g x - g x) ≤ C) :
    ∀ r : Nat, 1 ≤ r →
      avgMoment2m m (fun x => iterConvUniform g T r x - g x) ≤ (r : ℝ) ^ (2 * m) * C := by
  intro r hr
  let Tsub := {t : Assignment n // t ∈ supportFinset T}
  have : Nonempty Tsub := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hcardT : Fintype.card Tsub = (supportFinset T).card := Fintype.card_coe (supportFinset T)
  have hTpos : (0 : ℝ) < (Fintype.card Tsub : ℝ) := by exact_mod_cast Fintype.card_pos (α := Tsub)
  have hiter_eq : ∀ (j : Nat) (x : Assignment n),
      iterConvUniform g T j x =
        ((Fintype.card Tsub : ℝ) ^ j)⁻¹ * ∑ t : Fin j → Tsub, g (vecXor x (tupleXor j t)) := by
    intro j
    induction j with
    | zero =>
        intro x
        simp only [iterConvUniform, pow_zero, inv_one, one_mul, tupleXor, vecXor_zero_right]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
          one_nsmul]
    | succ j ih =>
        intro x
        dsimp only [iterConvUniform, convUniform]
        rw [← hcardT, ← Finset.sum_coe_sort (supportFinset T) (fun y => iterConvUniform g T j (vecXor x y))]
        simp_rw [ih]
        let e : ((Fin j → Tsub) × Tsub) ≃ (Fin (j + 1) → Tsub) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun t => (fun i => t i.castSucc, t (Fin.last j))
            left_inv := fun ⟨t', s⟩ => by ext <;> simp
            right_inv := fun t => by
              funext i
              refine Fin.lastCases ?_ ?_ i <;> simp }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        rw [pow_succ, mul_inv, mul_comm ((Fintype.card Tsub : ℝ) ^ j)⁻¹, ← Finset.mul_sum,
          mul_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun t' _ => ?_
        dsimp only [e, Equiv.coe_fn_mk, tupleXor]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [vecXor_assoc, vecXor_comm s.1 (tupleXor j t')]
  have hsub_eq : ∀ x : Assignment n,
      iterConvUniform g T r x - g x =
        ((Fintype.card Tsub : ℝ) ^ r)⁻¹ *
          ∑ t : Fin r → Tsub, (g (vecXor x (tupleXor r t)) - g x) := by
    intro x
    rw [hiter_eq r x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- Telescope `g(x ⊕ t₁ ⊕ … ⊕ t_r) - g(x)` into `r` single-step shifts
  have hprefix_eq : ∀ (t : Fin r → Tsub) (j : Nat) (hj : j ≤ r),
      prefixXor t j hj = tupleXor j (fun i => t ⟨i.1, by omega⟩) := by
    intro t j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        dsimp only [prefixXor, tupleXor]
        rw [ih (by omega)]
        rfl
  have htelescope : ∀ (x : Assignment n) (t : Fin r → Tsub),
      g (vecXor x (tupleXor r t)) - g x =
        ∑ i : Fin r,
          (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
           g (vecXor x (prefixXor t i.1 (by omega)))) := by
    intro x t
    have haux : ∀ (j : Nat) (hj : j ≤ r),
        g (vecXor x (prefixXor t j hj)) - g x =
          ∑ i ∈ Finset.range j,
            if hi : i < r then
              g (vecXor (vecXor x (prefixXor t i (by omega))) (t ⟨i, hi⟩).1) -
              g (vecXor x (prefixXor t i (by omega)))
            else 0 := by
      intro j
      induction j with
      | zero => intro _; simp [prefixXor, vecXor_zero_right]
      | succ j ih =>
          intro hj
          have hlt : j < r := by omega
          rw [Finset.sum_range_succ, ← ih (by omega)]
          simp only [hlt, ↓reduceDIte, prefixXor]
          rw [vecXor_assoc]
          ring
    have hfull := haux r (le_refl r)
    rw [hprefix_eq t r (le_refl r)] at hfull
    have hfin : (fun i : Fin r => t ⟨i.1, by omega⟩) = t := by funext i; rfl
    rw [hfin] at hfull
    rw [hfull]
    symm
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
    · intro i _; simp [i.2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hpt_bound : ∀ x : Assignment n,
      (iterConvUniform g T r x - g x) ^ (2 * m) ≤
        ((Fintype.card Tsub : ℝ) ^ r)⁻¹ *
          ∑ t : Fin r → Tsub,
            (r : ℝ) ^ (2 * m) * ((r : ℝ)⁻¹ * ∑ i : Fin r,
              (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
               g (vecXor x (prefixXor t i.1 (by omega)))) ^ (2 * m)) := by
    intro x
    rw [hsub_eq x]
    have hcard_eq : ((Finset.univ : Finset (Fin r → Tsub)).card : ℝ) = (Fintype.card Tsub : ℝ) ^ r := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [← hcard_eq]
    refine (avg_pow_two_mul_le Finset.univ Finset.univ_nonempty m _).trans ?_
    rw [hcard_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
    rw [htelescope x t]
    have hscale : (∑ i : Fin r,
        (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
         g (vecXor x (prefixXor t i.1 (by omega))))) ^ (2 * m) =
        (r : ℝ) ^ (2 * m) * ((r : ℝ)⁻¹ * ∑ i : Fin r,
          (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
           g (vecXor x (prefixXor t i.1 (by omega))))) ^ (2 * m) := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    rw [hscale]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hj := avg_pow_two_mul_le (Finset.univ : Finset (Fin r)) hr_ne m
      (fun i => g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
                g (vecXor x (prefixXor t i.1 (by omega))))
    simpa only [Finset.card_univ, Fintype.card_fin] using hj
  -- Average over `x` and pull out each step `i`
  dsimp only [avgMoment2m]
  have h1 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt_bound x)
    (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)
  have h2 : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
      ((Fintype.card Tsub : ℝ) ^ r)⁻¹ *
        ∑ t : Fin r → Tsub,
          (r : ℝ) ^ (2 * m) * ((r : ℝ)⁻¹ * ∑ i : Fin r,
            (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
             g (vecXor x (prefixXor t i.1 (by omega)))) ^ (2 * m)) ≤
      (r : ℝ) ^ (2 * m) * C := by
    have hrearr : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
        ((Fintype.card Tsub : ℝ) ^ r)⁻¹ *
          ∑ t : Fin r → Tsub,
            (r : ℝ) ^ (2 * m) * ((r : ℝ)⁻¹ * ∑ i : Fin r,
              (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
               g (vecXor x (prefixXor t i.1 (by omega)))) ^ (2 * m)) =
        (r : ℝ) ^ (2 * m) * (((Fintype.card Tsub : ℝ) ^ r)⁻¹ *
          ∑ t : Fin r → Tsub, (r : ℝ)⁻¹ * ∑ i : Fin r,
            avgMoment2m m (fun x => translateFn (t i).1 g x - g x)) := by
      have hstep_shift : ∀ (t : Fin r → Tsub) (i : Fin r),
          (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
            (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
             g (vecXor x (prefixXor t i.1 (by omega)))) ^ (2 * m) =
          avgMoment2m m (fun x => translateFn (t i).1 g x - g x) := by
        intro t i
        dsimp only [avgMoment2m, translateFn]
        congr 1
        exact sum_xor_shift (prefixXor t i.1 (by omega))
          (fun y => (g (vecXor y (t i).1) - g y) ^ (2 * m))
      simp_rw [← hstep_shift]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ t : Fin r → Tsub,
          ∑ x : Assignment n, ∑ i : Fin r,
            (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
             g (vecXor x (prefixXor t i.1 (by omega)))) ^ (2 * m) =
          ∑ i : Fin r, ∑ x : Assignment n,
            (g (vecXor (vecXor x (prefixXor t i.1 (by omega))) (t i).1) -
             g (vecXor x (prefixXor t i.1 (by omega)))) ^ (2 * m) :=
        fun _ => Finset.sum_comm
      simp_rw [hinner]
      ring
    rw [hrearr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hterm : ∀ (t : Fin r → Tsub),
        (r : ℝ)⁻¹ * ∑ i : Fin r, avgMoment2m m (fun x => translateFn (t i).1 g x - g x) ≤ C := by
      intro t
      have hs : ∑ i : Fin r, avgMoment2m m (fun x => translateFn (t i).1 g x - g x) ≤
          ∑ _i : Fin r, C :=
        Finset.sum_le_sum fun i _ => hstep (t i).1 (Finset.mem_filter.mp (t i).2).2
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
      calc
        (r : ℝ)⁻¹ * ∑ i : Fin r, avgMoment2m m (fun x => translateFn (t i).1 g x - g x)
            ≤ (r : ℝ)⁻¹ * ((r : ℝ) * C) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    have hsumC : ∑ t : Fin r → Tsub,
        ((r : ℝ)⁻¹ * ∑ i : Fin r, avgMoment2m m (fun x => translateFn (t i).1 g x - g x)) ≤
        ((Fintype.card Tsub : ℝ) ^ r) * C := by
      calc
        _ ≤ ∑ _t : Fin r → Tsub, C := Finset.sum_le_sum fun t _ => hterm t
        _ = ((Fintype.card Tsub : ℝ) ^ r) * C := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]; push_cast; rfl
    calc
      ((Fintype.card Tsub : ℝ) ^ r)⁻¹ * _
          ≤ ((Fintype.card Tsub : ℝ) ^ r)⁻¹ * (((Fintype.card Tsub : ℝ) ^ r) * C) :=
            mul_le_mul_of_nonneg_left hsumC (by positivity)
      _ = C := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact h1.trans h2

/-! ## Section 5: Exact Exhaustive Finite Witnesses on `𝔽₂^5` and `𝔽₂^6` -/

/-- Perturbed 3-dimensional coset witness `A₅ ⊆ 𝔽₂^5` (`|A₅| = 8`, `α = 1/4`):
`(W₃ \ {0}) ∪ {e₃}` where `W₃ = {x : x₃ = x₄ = false}`. -/
def witnessA5 (x : Assignment 5) : Bool :=
  (!x 3 && !x 4 && (x 0 || x 1 || x 2)) ||
  (!x 0 && !x 1 && !x 2 && x 3 && !x 4)

/-- 4-dimensional linear subspace `{v ∈ 𝔽₂^5 : v₄ = false}` contained in `2 A₅ + 2 A₅`. -/
def witnessV4 : LinearSubspace 5 :=
  { carrier := {v : Fin 5 → ZMod 2 | v 4 = 0}
    add_mem' := fun ha hb => by
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb]; simp
    zero_mem' := by simp
    smul_mem' := fun c _ ha => by
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }

/-- Exact finite witness verification on `𝔽₂^5` (`witnessA5_exact_parameters`):
`|A₅| = 8`, `|2 A₅| = 15`, `|2 A₅ + 2 A₅| = 16`, `witnessV4 ⊆ 2 A₅ + 2 A₅` has `dim = 4`
(`codim = 1`), and no 5-dimensional linear subspace lies in `2 A₅ + 2 A₅`. -/
theorem witnessA5_exact_parameters :
    (supportFinset witnessA5).card = 8 ∧
    (supportFinset (sumsetBool witnessA5 witnessA5)).card = 15 ∧
    (supportFinset (sumsetBool (sumsetBool witnessA5 witnessA5)
      (sumsetBool witnessA5 witnessA5))).card = 16 ∧
    (∀ v : Assignment 5, vecZMod v ∈ witnessV4 →
      ∃ a₁ a₂ a₃ a₄ : Assignment 5,
        witnessA5 a₁ = true ∧ witnessA5 a₂ = true ∧ witnessA5 a₃ = true ∧ witnessA5 a₄ = true ∧
        vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
    subspaceDim witnessV4 = 4 ∧
    subspaceCodim witnessV4 = 1 := by
  have h2A : ∀ z : Assignment 5,
      sumsetBool witnessA5 witnessA5 z = true ↔
        z 4 = false ∧ ¬ (z 0 = false ∧ z 1 = false ∧ z 2 = false ∧ z 3 = true) := by
    intro z
    rw [sumsetBool_eq_true]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      have ha4 : a 4 = false := by
        dsimp only [witnessA5] at ha; cases h4 : a 4 <;> simp_all
      have hb4 : b 4 = false := by
        dsimp only [witnessA5] at hb; cases h4 : b 4 <;> simp_all
      refine ⟨by simp [vecXor, ha4, hb4], ?_⟩
      rintro ⟨h0, h1, h2, h3⟩
      have hx0 : a 0 = b 0 := by cases h0a : a 0 <;> cases h0b : b 0 <;> simp [vecXor, h0a, h0b] at h0 ⊢
      have hx1 : a 1 = b 1 := by cases h1a : a 1 <;> cases h1b : b 1 <;> simp [vecXor, h1a, h1b] at h1 ⊢
      have hx2 : a 2 = b 2 := by cases h2a : a 2 <;> cases h2b : b 2 <;> simp [vecXor, h2a, h2b] at h2 ⊢
      have hx3 : a 3 ≠ b 3 := by cases h3a : a 3 <;> cases h3b : b 3 <;> simp [vecXor, h3a, h3b] at h3 ⊢
      dsimp only [witnessA5] at ha hb
      cases h0a : a 0 <;> cases h1a : a 1 <;> cases h2a : a 2 <;> cases h3a : a 3 <;>
        cases h3b : b 3 <;> simp_all
    · rintro ⟨hz4, hnot⟩
      by_cases hz3 : z 3 = false
      · by_cases hzero : z 0 = false ∧ z 1 = false ∧ z 2 = false
        · let e3 : Assignment 5 := fun i => decide (i = 3)
          refine ⟨e3, e3, by decide, by decide, ?_⟩
          funext i; fin_cases i <;> simp [e3, vecXor, hz3, hz4, hzero.1, hzero.2.1, hzero.2.2]
        · push Not at hzero
          let a : Assignment 5 := fun i =>
            if i = 0 then !z 0 else if i = 1 then !z 1 else if i = 2 then !z 2 else false
          by_cases ha_nz : a 0 = true ∨ a 1 = true ∨ a 2 = true
          · let b := vecXor a z
            have ha_t : witnessA5 a = true := by
              dsimp only [witnessA5, a] at ha_nz ⊢
              cases h0z : z 0 <;> cases h1z : z 1 <;> cases h2z : z 2 <;> simp_all
            have hb_t : witnessA5 b = true := by
              dsimp only [witnessA5, b, a, vecXor]
              have hb3 : xor false (z 3) = false := by simp [hz3]
              have hb4 : xor false (z 4) = false := by simp [hz4]
              simp only [Fin.isValue, show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
                show (3 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 0 by decide,
                show (4 : Fin 5) ≠ 1 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte,
                hb3, hb4, Bool.not_false, Bool.and_true]
              cases z 0 <;> cases z 1 <;> cases z 2 <;> decide
            exact ⟨a, b, ha_t, hb_t, by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]⟩
          · -- Here `z 0 = z 1 = z 2 = true`, pick `a = e_0`
            let a1 : Assignment 5 := fun i => decide (i = 0)
            let b1 := vecXor a1 z
            have hz012 : z 0 = true ∧ z 1 = true ∧ z 2 = true := by
              dsimp only [a] at ha_nz
              push Not at ha_nz
              cases h0z : z 0 <;> cases h1z : z 1 <;> cases h2z : z 2 <;> simp_all
            have hb1_t : witnessA5 b1 = true := by
              dsimp only [witnessA5, b1, a1, vecXor]
              simp [hz012.1, hz012.2.1, hz012.2.2, hz3, hz4]
            exact ⟨a1, b1, by decide, hb1_t, by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]⟩
      · have hz3t : z 3 = true := Bool.eq_true_of_not_eq_false hz3
        let e3 : Assignment 5 := fun i => decide (i = 3)
        let b := vecXor e3 z
        have hbnz : b 0 = true ∨ b 1 = true ∨ b 2 = true := by
          dsimp only [b, e3, vecXor]
          by_contra hnone
          push Not at hnone
          apply hnot
          refine ⟨?_, ?_, ?_, hz3t⟩
          · cases h0z : z 0 <;> simp_all
          · cases h1z : z 1 <;> simp_all
          · cases h2z : z 2 <;> simp_all
        have hb_t : witnessA5 b = true := by
          dsimp only [witnessA5, b, e3, vecXor] at hbnz ⊢
          simp only [Fin.isValue, decide_true, hz3t, Bool.xor_self,
            Bool.not_false, show (4 : Fin 5) ≠ 3 by decide, decide_false, hz4, Bool.and_true]
          rcases hbnz with h | h | h <;> simp_all
        exact ⟨e3, b, by decide, hb_t, by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]⟩
  have h4A : ∀ v : Assignment 5,
      sumsetBool (sumsetBool witnessA5 witnessA5) (sumsetBool witnessA5 witnessA5) v = true ↔
        v 4 = false := by
    intro v
    rw [sumsetBool_eq_true]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      have hx4 := ((h2A x).mp hx).1
      have hy4 := ((h2A y).mp hy).1
      simp [vecXor, hx4, hy4]
    · intro hv4
      by_cases hbad : v 0 = false ∧ v 1 = false ∧ v 2 = false ∧ v 3 = true
      · let e0 : Assignment 5 := fun i => decide (i = 0)
        let y := vecXor e0 v
        have hx : sumsetBool witnessA5 witnessA5 e0 = true :=
          (h2A e0).mpr ⟨rfl, by simp [e0]⟩
        have hy : sumsetBool witnessA5 witnessA5 y = true := by
          refine (h2A y).mpr ⟨by simp [y, e0, vecXor, hv4], ?_⟩
          simp [y, e0, vecXor, hbad.1]
        exact ⟨e0, y, hx, hy, by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]⟩
      · exact ⟨vecZero 5, v, (h2A (vecZero 5)).mpr ⟨rfl, by simp [vecZero]⟩,
          (h2A v).mpr ⟨hv4, hbad⟩, vecXor_zero_left v⟩
  have hcardA : (supportFinset witnessA5).card = 8 := by
    let e : Assignment 3 ≃ {x : Assignment 5 // witnessA5 x = true} :=
      { toFun := fun u =>
          if h0 : u 0 = false ∧ u 1 = false ∧ u 2 = false then
            ⟨fun i => decide (i = 3), by decide⟩
          else
            ⟨fun i => if h : i.1 < 3 then u ⟨i.1, h⟩ else false, by
              dsimp only [witnessA5]
              have hne : u 0 = true ∨ u 1 = true ∨ u 2 = true := by
                cases h0u : u 0 <;> cases h1u : u 1 <;> cases h2u : u 2 <;> simp_all
              rcases hne with h | h | h <;> simp_all⟩
        invFun := fun x i => x.1 ⟨i.1, by omega⟩
        left_inv := fun u => by
          funext i
          by_cases h0 : u 0 = false ∧ u 1 = false ∧ u 2 = false
          · simp only [h0]
            fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]
          · simp only [h0, ↓reduceDIte]
            simp [i.2]
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have hx4 : x 4 = false := by dsimp only [witnessA5] at hx; cases h4 : x 4 <;> simp_all
          by_cases h0 : x 0 = false ∧ x 1 = false ∧ x 2 = false
          · have hx3 : x 3 = true := by
              dsimp only [witnessA5] at hx
              simp only [h0.1, h0.2.1, h0.2.2, hx4] at hx
              cases h3 : x 3 <;> simp_all
            have hcond : (fun i : Fin 3 => x ⟨i.1, by omega⟩) 0 = false ∧
                (fun i : Fin 3 => x ⟨i.1, by omega⟩) 1 = false ∧
                (fun i : Fin 3 => x ⟨i.1, by omega⟩) 2 = false := h0
            simp only [hcond]
            funext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2, hx3, hx4]
          · have hx3 : x 3 = false := by
              dsimp only [witnessA5] at hx
              cases h0x : x 0 <;> cases h1x : x 1 <;> cases h2x : x 2 <;>
                cases h3x : x 3 <;> simp_all
            have hcond : ¬ ((fun i : Fin 3 => x ⟨i.1, by omega⟩) 0 = false ∧
                (fun i : Fin 3 => x ⟨i.1, by omega⟩) 1 = false ∧
                (fun i : Fin 3 => x ⟨i.1, by omega⟩) 2 = false) := h0
            simp only [hcond, ↓reduceDIte]
            funext i; fin_cases i <;> simp [hx3, hx4] }
    have h1 : (supportFinset witnessA5).card = Fintype.card {x : Assignment 5 // witnessA5 x = true} := by
      rw [Fintype.card_subtype]; rfl
    rw [h1, ← Fintype.card_congr e, card_assignment]; norm_num
  have hcard4 : (supportFinset (sumsetBool (sumsetBool witnessA5 witnessA5)
      (sumsetBool witnessA5 witnessA5))).card = 16 := by
    have heq : supportFinset (sumsetBool (sumsetBool witnessA5 witnessA5)
        (sumsetBool witnessA5 witnessA5)) = Finset.univ.filter fun v : Assignment 5 => v 4 = false := by
      ext v; simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, h4A]
    rw [heq]
    let e : Assignment 4 ≃ {v : Assignment 5 // v 4 = false} :=
      { toFun := fun u => ⟨fun i => if h : i.1 < 4 then u ⟨i.1, h⟩ else false, by simp⟩
        invFun := fun v i => v.1 ⟨i.1, by omega⟩
        left_inv := fun u => by funext i; simp [i.2]
        right_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext; funext i; fin_cases i <;> simp [hv] }
    have h1 : (Finset.univ.filter fun v : Assignment 5 => v 4 = false).card =
        Fintype.card {v : Assignment 5 // v 4 = false} := by
      rw [Fintype.card_subtype]
    rw [h1, ← Fintype.card_congr e, card_assignment]; norm_num
  have hcard2 : (supportFinset (sumsetBool witnessA5 witnessA5)).card = 15 := by
    let e3 : Assignment 5 := fun i => decide (i = 3)
    have h4set : supportFinset (sumsetBool (sumsetBool witnessA5 witnessA5)
        (sumsetBool witnessA5 witnessA5)) =
        insert e3 (supportFinset (sumsetBool witnessA5 witnessA5)) := by
      ext z
      simp only [supportFinset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        h4A, h2A]
      constructor
      · intro hz4
        by_cases he : z = e3
        · exact Or.inl he
        · refine Or.inr ⟨hz4, fun h => he ?_⟩
          funext i; fin_cases i <;> simp [e3, h.1, h.2.1, h.2.2.1, h.2.2.2, hz4]
      · rintro (rfl | ⟨hz4, _⟩)
        · rfl
        · exact hz4
    have hnot : e3 ∉ supportFinset (sumsetBool witnessA5 witnessA5) := by
      simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, h2A, e3]
      decide
    rw [h4set, Finset.card_insert_of_notMem hnot] at hcard4
    omega
  have hdim4 : subspaceDim witnessV4 = 4 := by
    let e : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] witnessV4 :=
      { toFun := fun u => ⟨fun i => if h : i.1 < 4 then u ⟨i.1, h⟩ else 0, by simp [witnessV4]⟩
        map_add' := fun u v => by
          apply Subtype.ext; funext i; by_cases h : i.1 < 4 <;> simp [h]
        map_smul' := fun c u => by
          apply Subtype.ext; funext i; by_cases h : i.1 < 4 <;> simp [h]
        invFun := fun v i => v.1 ⟨i.1, by omega⟩
        left_inv := fun u => by funext i; simp [i.2]
        right_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext; funext i; fin_cases i <;> (simp [witnessV4] at hv ⊢; try exact hv.symm) }
    dsimp only [subspaceDim]
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hcodim1 : subspaceCodim witnessV4 = 1 := by
    have hsum := PNP.HHLAffineSubspaceFourierCore.subspaceDim_add_subspaceCodim witnessV4
    omega
  refine ⟨hcardA, hcard2, hcard4, ?_, hdim4, hcodim1⟩
  intro v hv
  have hv4 : v 4 = false := by
    have h0 : vecZMod v 4 = 0 := hv
    dsimp only [vecZMod] at h0
    cases h : v 4 <;> simp [h] at h0 ⊢
  have h4v := (h4A v).mpr hv4
  obtain ⟨x, y, hx, hy, hxy⟩ := (sumsetBool_eq_true _ _ v).mp h4v
  obtain ⟨a₁, a₂, ha₁, ha₂, ha₁₂⟩ := (sumsetBool_eq_true _ _ x).mp hx
  obtain ⟨a₃, a₄, ha₃, ha₄, ha₃₄⟩ := (sumsetBool_eq_true _ _ y).mp hy
  exact ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, by rw [ha₁₂, ha₃₄, hxy]⟩

/-- Perturbed 4-dimensional coset witness `A₆ ⊆ 𝔽₂^6` (`|A₆| = 16`, `α = 1/4`):
`(W₄ \ {0}) ∪ {e₄}` where `W₄ = {x : x₄ = x₅ = false}`. -/
def witnessA6 (x : Assignment 6) : Bool :=
  (!x 4 && !x 5 && (x 0 || x 1 || x 2 || x 3)) ||
  (!x 0 && !x 1 && !x 2 && !x 3 && x 4 && !x 5)

/-- Exact finite witness verification on `𝔽₂^6` (`witnessA6_exact_parameters`):
`|A₆| = 16`, `‖1_{A₆} * 1_{A₆}‖₂² = 407 / 32768` (`≈ 0.1114²`), and the set `T(1/4)` of
`0.25`-almost-periods of `1_{A₆} * 1_{A₆}` in `L²` has exact cardinality `16`. -/
theorem witnessA6_exact_parameters :
    let g := conv ℝ (boolZeroOne ℝ witnessA6) (boolZeroOne ℝ witnessA6)
    (supportFinset witnessA6).card = 16 ∧
    avgMoment2m 1 g = 407 / 32768 ∧
    (Finset.univ.filter fun t : Assignment 6 =>
      avgMoment2m 1 (fun x => translateFn t g x - g x) ≤ (1 / 4 : ℝ) ^ 2 * avgMoment2m 1 g).card = 16 := by
  classical
  let g := conv ℝ (boolZeroOne ℝ witnessA6) (boolZeroOne ℝ witnessA6)
  let e4 : Assignment 6 := fun i => decide (i = 4)
  -- Exact closed-form evaluation of `g(z) = (1_{A₆} * 1_{A₆})(z)`
  have hg_val : ∀ z : Assignment 6,
      g z =
        if z 5 = true then 0
        else if z 4 = false then
          if z = vecZero 6 then (16 / 64 : ℝ) else (14 / 64 : ℝ)
        else
          if z = e4 then 0 else (2 / 64 : ℝ) := by
    intro z
    have hcount : g z = ((Finset.univ.filter fun x : Assignment 6 =>
        witnessA6 x = true ∧ witnessA6 (vecXor x z) = true).card : ℝ) / 64 := by
      dsimp only [g, conv, boolZeroOne]
      have hterm : ∀ x : Assignment 6,
          (if witnessA6 x = true then (1 : ℝ) else 0) *
          (if witnessA6 (vecXor x z) = true then (1 : ℝ) else 0) =
          if witnessA6 x = true ∧ witnessA6 (vecXor x z) = true then 1 else 0 := by
        intro x; by_cases h1 : witnessA6 x = true <;> by_cases h2 : witnessA6 (vecXor x z) = true <;> simp [h1, h2]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
      norm_num
    rw [hcount]
    have hA6_iff : ∀ x : Assignment 6,
        witnessA6 x = true ↔ x 5 = false ∧ ((x 4 = false ∧ x ≠ vecZero 6) ∨ x = e4) := by
      intro x
      dsimp only [witnessA6]
      constructor
      · intro hx
        have hx5 : x 5 = false := by cases h5 : x 5 <;> simp_all
        refine ⟨hx5, ?_⟩
        by_cases hx4 : x 4 = false
        · left
          refine ⟨hx4, fun hz => ?_⟩
          rw [hz] at hx; simp [vecZero] at hx
        · right
          have hx4t : x 4 = true := Bool.eq_true_of_not_eq_false hx4
          have h0123 : x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = false := by
            cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp_all
          funext i; fin_cases i <;> simp [e4, h0123.1, h0123.2.1, h0123.2.2.1, h0123.2.2.2, hx4t, hx5]
      · rintro ⟨hx5, ⟨hx4, hne⟩ | rfl⟩
        · have hsome : x 0 = true ∨ x 1 = true ∨ x 2 = true ∨ x 3 = true := by
            by_contra hnone; push Not at hnone; apply hne
            funext i; fin_cases i <;> simp_all [vecZero]
          rcases hsome with h | h | h | h <;> simp_all
        · decide
    have hW4_card : (Finset.univ.filter fun x : Assignment 6 => x 4 = false ∧ x 5 = false).card = 16 := by
      let e : Assignment 4 ≃ {x : Assignment 6 // x 4 = false ∧ x 5 = false} :=
        { toFun := fun u => ⟨fun i => if h : i.1 < 4 then u ⟨i.1, h⟩ else false, by simp⟩
          invFun := fun x i => x.1 ⟨i.1, by omega⟩
          left_inv := fun u => by funext i; simp [i.2]
          right_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; funext i; fin_cases i <;> simp [hx.1, hx.2] }
      have h1 : (Finset.univ.filter fun x : Assignment 6 => x 4 = false ∧ x 5 = false).card =
          Fintype.card {x : Assignment 6 // x 4 = false ∧ x 5 = false} := by rw [Fintype.card_subtype]
      rw [h1, ← Fintype.card_congr e, card_assignment]; norm_num
    by_cases hz5 : z 5 = true
    · simp only [hz5, ↓reduceIte]
      have hemp : (Finset.univ.filter fun x : Assignment 6 =>
          witnessA6 x = true ∧ witnessA6 (vecXor x z) = true) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hx hxz
        have hx5 := ((hA6_iff x).mp hx).1
        have hxz5 := ((hA6_iff (vecXor x z)).mp hxz).1
        simp [vecXor, hx5, hz5] at hxz5
      rw [hemp]; simp
    · have hz5f : z 5 = false := Bool.eq_false_iff.mpr hz5
      simp only [hz5]
      by_cases hz4 : z 4 = false
      · simp only [hz4, ↓reduceIte]
        by_cases hz0 : z = vecZero 6
        · subst hz0; simp only [↓reduceIte, vecXor_zero_right, and_self]
          have hcardA6 : (Finset.univ.filter fun x : Assignment 6 => witnessA6 x = true).card = 16 := by
            let W4 := Finset.univ.filter fun x : Assignment 6 => x 4 = false ∧ x 5 = false
            have heq : (Finset.univ.filter fun x : Assignment 6 => witnessA6 x = true) =
                insert e4 (W4.erase (vecZero 6)) := by
              ext x
              simp only [W4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_erase, hA6_iff]
              constructor
              · rintro ⟨hx5, ⟨hx4, hne⟩ | rfl⟩
                · exact Or.inr ⟨hne, hx4, hx5⟩
                · exact Or.inl rfl
              · rintro (rfl | ⟨hne, hx4, hx5⟩)
                · exact ⟨rfl, Or.inr rfl⟩
                · exact ⟨hx5, Or.inl ⟨hx4, hne⟩⟩
            have h0mem : vecZero 6 ∈ W4 := by simp [W4, vecZero]
            have he4not : e4 ∉ W4.erase (vecZero 6) := by simp [W4, e4]
            rw [heq, Finset.card_insert_of_notMem he4not, Finset.card_erase_of_mem h0mem, hW4_card]
          rw [hcardA6]; simp
        · simp only [hz0, ↓reduceIte]
          let W4 := Finset.univ.filter fun x : Assignment 6 => x 4 = false ∧ x 5 = false
          have heq : (Finset.univ.filter fun x : Assignment 6 =>
              witnessA6 x = true ∧ witnessA6 (vecXor x z) = true) =
              (W4.erase (vecZero 6)).erase z := by
            ext x
            simp only [W4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hA6_iff]
            constructor
            · rintro ⟨⟨hx5, ⟨hx4, hx0⟩ | rfl⟩, ⟨_, ⟨hxz4, hxz0⟩ | hxze4⟩⟩
              · refine ⟨fun h => hxz0 (by rw [h, vecXor_self]), hx0, hx4, hx5⟩
              · exfalso
                have h4 := congrArg (fun f : Assignment 6 => f 4) hxze4
                simp [vecXor, hx4, hz4, e4] at h4
              · exfalso
                simp [vecXor, e4, hz4] at hxz4
              · exfalso
                have hz' := congrArg (fun w => vecXor e4 w) hxze4
                simp [vecXor_self] at hz'
                exact hz0 hz'
            · rintro ⟨hxz, hx0, hx4, hx5⟩
              refine ⟨⟨hx5, Or.inl ⟨hx4, hx0⟩⟩,
                ⟨by simp [vecXor, hx5, hz5f], Or.inl ⟨by simp [vecXor, hx4, hz4], fun h => hxz ?_⟩⟩⟩
              have h' := congrArg (fun w => vecXor w z) h
              simpa [vecXor_self, vecXor_zero_right, vecXor_zero_left] using h'
          have h0mem : vecZero 6 ∈ W4 := by simp [W4, vecZero]
          have hzmem : z ∈ W4.erase (vecZero 6) := by
            simp [W4, Finset.mem_erase, hz0, hz4, hz5f]
          rw [heq, Finset.card_erase_of_mem hzmem, Finset.card_erase_of_mem h0mem, hW4_card]
          norm_num
      · have hz4t : z 4 = true := Bool.eq_true_of_not_eq_false hz4
        simp only [hz4]
        by_cases hze4 : z = e4
        · subst hze4; simp only [↓reduceIte]
          have hemp : (Finset.univ.filter fun x : Assignment 6 =>
              witnessA6 x = true ∧ witnessA6 (vecXor x e4) = true) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro hx hxe4
            rw [hA6_iff] at hx hxe4
            rcases hx with ⟨hx5, ⟨hx4, hx0⟩ | hx_e4⟩
            · rcases hxe4 with ⟨_, ⟨hxz4, _⟩ | hxze4⟩
              · simp [vecXor, hx4, e4] at hxz4
              · have h0 := congrArg (fun w => vecXor w e4) hxze4
                simp [vecXor_self] at h0
                exact hx0 h0
            · rcases hxe4 with ⟨_, ⟨_, hxz0⟩ | hxze4⟩
              · rw [hx_e4] at hxz0; exact hxz0 (vecXor_self e4)
              · rw [hx_e4] at hxze4
                have h4 := congrArg (fun f : Assignment 6 => f 4) hxze4
                simp [vecXor, e4] at h4
          rw [hemp]; simp
        · simp only [hze4, ↓reduceIte]
          have hpair : (Finset.univ.filter fun x : Assignment 6 =>
              witnessA6 x = true ∧ witnessA6 (vecXor x z) = true) = {e4, vecXor e4 z} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, hA6_iff]
            constructor
            · rintro ⟨⟨hx5, ⟨hx4, _⟩ | rfl⟩, ⟨_, ⟨hxz4, _⟩ | hxze4⟩⟩
              · exfalso; simp [vecXor, hx4, hz4t] at hxz4
              · right
                have h' := congrArg (fun w => vecXor w z) hxze4
                simpa [vecXor_self, vecXor_zero_right, vecXor_comm] using h'
              · left; rfl
              · exfalso
                have h' := congrArg (fun w => vecXor e4 w) hxze4
                simp [vecXor_self] at h'
                have h4 := congrArg (fun f : Assignment 6 => f 4) h'
                simp [hz4t, vecZero] at h4
            · rintro (rfl | rfl)
              · refine ⟨⟨rfl, Or.inr rfl⟩, ⟨by simp [vecXor, e4, hz5f],
                  Or.inl ⟨by simp [vecXor, e4, hz4t], fun h => hze4 ?_⟩⟩⟩
                have h' := congrArg (fun w => vecXor e4 w) h
                simpa [vecXor_self, vecXor_zero_left, vecXor_zero_right] using h'
              · refine ⟨⟨by simp [vecXor, e4, hz5f], Or.inl ⟨by simp [vecXor, e4, hz4t],
                  fun h => hze4 ?_⟩⟩, ⟨by simp [vecXor, e4, hz5f], Or.inr ?_⟩⟩
                · have h' := congrArg (fun w => vecXor e4 w) h
                  simpa [vecXor_self, vecXor_zero_left, vecXor_zero_right] using h'
                · rw [vecXor_assoc, vecXor_self, vecXor_zero_right]
          have hne_pair : e4 ≠ vecXor e4 z := by
            intro h
            have h' := congrArg (fun w => vecXor e4 w) h
            simp [vecXor_self] at h'
            have h4 := congrArg (fun f : Assignment 6 => f 4) h'
            simp [vecZero, hz4t] at h4
          rw [hpair, Finset.card_pair hne_pair]
          norm_num
  -- Card of `A₆`
  have hcardA6 : (supportFinset witnessA6).card = 16 := by
    have h0 := hg_val (vecZero 6)
    simp only [vecZero, Bool.false_eq_true, ↓reduceIte] at h0
    have hg0 : g (vecZero 6) = ((supportFinset witnessA6).card : ℝ) / 64 := by
      dsimp only [g, conv, boolZeroOne, supportFinset]
      simp_rw [vecXor_zero_right]
      have hsq : ∀ x : Assignment 6,
          (if witnessA6 x = true then (1 : ℝ) else 0) *
          (if witnessA6 x = true then (1 : ℝ) else 0) =
          if witnessA6 x = true then 1 else 0 := fun x => by cases witnessA6 x <;> simp
      simp_rw [hsq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
      norm_num
    rw [hg0] at h0
    have hreal : ((supportFinset witnessA6).card : ℝ) = 16 := by linarith
    exact_mod_cast hreal
  -- Exact `L²` moment `avgMoment2m 1 g = 407 / 32768`
  let W4 : Finset (Assignment 6) := Finset.univ.filter fun x => x 4 = false ∧ x 5 = false
  have hW4_card : W4.card = 16 := by
    let e : Assignment 4 ≃ {x : Assignment 6 // x 4 = false ∧ x 5 = false} :=
      { toFun := fun u => ⟨fun i => if h : i.1 < 4 then u ⟨i.1, h⟩ else false, by simp⟩
        invFun := fun x i => x.1 ⟨i.1, by omega⟩
        left_inv := fun u => by funext i; simp [i.2]
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext i; fin_cases i <;> simp [hx.1, hx.2] }
    have h1 : W4.card = Fintype.card {x : Assignment 6 // x 4 = false ∧ x 5 = false} := by
      rw [Fintype.card_subtype]
    rw [h1, ← Fintype.card_congr e, card_assignment]; norm_num
  let W4s : Finset (Assignment 6) := Finset.univ.filter fun x => x 4 = true ∧ x 5 = false
  have hW4s_card : W4s.card = 16 := by
    have heq : W4s = W4.image (fun x => vecXor x e4) := by
      ext z
      simp only [W4s, W4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hz4, hz5⟩
        exact ⟨vecXor z e4, ⟨by simp [vecXor, hz4, e4], by simp [vecXor, hz5, e4]⟩,
          by rw [vecXor_assoc, vecXor_self, vecXor_zero_right]⟩
      · rintro ⟨x, ⟨hx4, hx5⟩, rfl⟩
        exact ⟨by simp [vecXor, hx4, e4], by simp [vecXor, hx5, e4]⟩
    rw [heq, Finset.card_image_of_injective _ (fun x₁ x₂ h => by
      have h' := congrArg (fun w => vecXor w e4) h
      simpa [vecXor_assoc, vecXor_self, vecXor_zero_right] using h'), hW4_card]
  have hmom : avgMoment2m 1 g = 407 / 32768 := by
    dsimp only [avgMoment2m]
    have hsplit : ∑ z : Assignment 6, g z ^ (2 * 1) =
        (∑ z ∈ W4, g z ^ 2) + (∑ z ∈ W4s, g z ^ 2) := by
      have hdisj : Disjoint W4 W4s := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have h1 := (Finset.mem_filter.mp hz1).2.1
        have h2 := (Finset.mem_filter.mp hz2).2.1
        simp [h1] at h2
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hz5 : z 5 = true := by
        by_contra h
        have hz5f : z 5 = false := Bool.eq_false_iff.mpr h
        cases hz4 : z 4
        · exact hz (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz4, hz5f⟩))
        · exact hz (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz4, hz5f⟩))
      rw [hg_val z]; simp [hz5]
    have hsum1 : ∑ z ∈ W4, g z ^ 2 = (16 / 64 : ℝ) ^ 2 + 15 * (14 / 64 : ℝ) ^ 2 := by
      have h0 : vecZero 6 ∈ W4 := by simp [W4, vecZero]
      rw [← Finset.add_sum_erase _ _ h0]
      have hg0 : g (vecZero 6) = 16 / 64 := by rw [hg_val]; simp [vecZero]
      have hrest : ∀ z ∈ W4.erase (vecZero 6), g z ^ 2 = (14 / 64 : ℝ) ^ 2 := by
        intro z hz
        obtain ⟨hne, hzmem⟩ := Finset.mem_erase.mp hz
        obtain ⟨hz4, hz5⟩ := (Finset.mem_filter.mp hzmem).2
        rw [hg_val z]; simp [hz5, hz4, hne]
      rw [hg0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem h0,
        hW4_card, nsmul_eq_mul]
      norm_num
    have hsum2 : ∑ z ∈ W4s, g z ^ 2 = 15 * (2 / 64 : ℝ) ^ 2 := by
      have he4m : e4 ∈ W4s := by simp [W4s, e4]
      rw [← Finset.add_sum_erase _ _ he4m]
      have hge4 : g e4 = 0 := by rw [hg_val]; simp [e4]
      have hrest : ∀ z ∈ W4s.erase e4, g z ^ 2 = (2 / 64 : ℝ) ^ 2 := by
        intro z hz
        obtain ⟨hne, hzmem⟩ := Finset.mem_erase.mp hz
        obtain ⟨hz4, hz5⟩ := (Finset.mem_filter.mp hzmem).2
        rw [hg_val z]; simp [hz5, hz4, hne]
      rw [hge4, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem he4m,
        hW4s_card, nsmul_eq_mul]
      norm_num
    rw [hsplit, hsum1, hsum2]
    norm_num
  -- Exact almost-period set `{t | ‖T_t g - g‖₂² ≤ (1/4)² ‖g‖₂²} = W4` of card 16
  have hT_eq : (Finset.univ.filter fun t : Assignment 6 =>
      avgMoment2m 1 (fun x => translateFn t g x - g x) ≤ (1 / 4 : ℝ) ^ 2 * avgMoment2m 1 g) = W4 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmom]
    constructor
    · intro hle
      by_contra hnot
      by_cases ht5 : t 5 = true
      · -- `t 5 = true`: `g(x ⊕ t) = 0` whenever `x 5 = false`, so `‖T_t g - g‖₂² ≥ ‖g‖₂²`
        have hge : 407 / 32768 ≤ avgMoment2m 1 (fun x => translateFn t g x - g x) := by
          rw [← hmom]
          dsimp only [avgMoment2m, translateFn]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          by_cases hx5 : x 5 = true
          · rw [hg_val x]; simp [hx5]; exact sq_nonneg _
          · have hxt5 : vecXor x t 5 = true := by
              have hx5f : x 5 = false := Bool.eq_false_iff.mpr hx5
              simp [vecXor, hx5f, ht5]
            rw [hg_val (vecXor x t)]; simp [hxt5]
        linarith
      · have ht5f : t 5 = false := Bool.eq_false_iff.mpr ht5
        have ht4 : t 4 = true := by
          by_contra h
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr h, ht5f⟩)
        -- `t ∈ W4s`: for every `x ∈ W4 \ {0, t ⊕ e4}` (at least 14 points), `|g(x ⊕ t) - g(x)| = 12/64`
        let goodX : Finset (Assignment 6) := (W4.erase (vecZero 6)).erase (vecXor t e4)
        have hgood_card : 14 ≤ goodX.card := by
          have h1 : (W4.erase (vecZero 6)).card = 15 := by
            rw [Finset.card_erase_of_mem (by simp [W4, vecZero]), hW4_card]
          have h2 : (W4.erase (vecZero 6)).card - 1 ≤ goodX.card := Finset.pred_card_le_card_erase
          omega
        have hge : (14 : ℝ) * (12 / 64 : ℝ) ^ 2 / 64 ≤
            avgMoment2m 1 (fun x => translateFn t g x - g x) := by
          dsimp only [avgMoment2m, translateFn]
          rw [div_eq_inv_mul]
          have h64 : (2 ^ 6 : ℝ)⁻¹ = (64 : ℝ)⁻¹ := by norm_num
          rw [h64]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc
            (14 : ℝ) * (12 / 64 : ℝ) ^ 2 ≤ (goodX.card : ℝ) * (12 / 64 : ℝ) ^ 2 := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgood_card) (by positivity)
            _ = ∑ _x ∈ goodX, (12 / 64 : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ goodX, (g (vecXor x t) - g x) ^ (2 * 1) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hxne1 : x ≠ vecXor t e4 := (Finset.mem_erase.mp hx).1
                have hx2 := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
                have hxne0 : x ≠ vecZero 6 := hx2.1
                obtain ⟨hx4, hx5⟩ := (Finset.mem_filter.mp hx2.2).2
                have hgx : g x = 14 / 64 := by
                  rw [hg_val x]; simp [hx5, hx4, hxne0]
                have hxt_ne : vecXor x t ≠ e4 := by
                  intro h
                  apply hxne1
                  have h' := congrArg (fun w => vecXor w t) h
                  simpa [vecXor_assoc, vecXor_self, vecXor_zero_right, vecXor_comm] using h'
                have hgxt : g (vecXor x t) = 2 / 64 := by
                  rw [hg_val (vecXor x t)]; simp [vecXor, hx5, ht5f, hx4, ht4, hxt_ne]
                rw [hgx, hgxt]; norm_num
            _ ≤ ∑ x : Assignment 6, (g (vecXor x t) - g x) ^ (2 * 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodX)
                  (fun _ _ _ => by simp only [mul_one]; exact sq_nonneg _)
        linarith
    · intro ht
      obtain ⟨ht4, ht5⟩ := (Finset.mem_filter.mp ht).2
      by_cases ht0 : t = vecZero 6
      · subst ht0
        have hz : avgMoment2m 1 (fun x => translateFn (vecZero 6) g x - g x) = 0 := by
          dsimp only [avgMoment2m, translateFn]
          simp [vecXor_zero_right]
        rw [hz]; norm_num
      · -- `t ∈ W4 \ {0}`: difference nonzero only on `{0, t, e4, t ⊕ e4}` with `|diff| = 2/64`
        let diffSet : Finset (Assignment 6) := {vecZero 6, t, e4, vecXor t e4}
        have hbound : avgMoment2m 1 (fun x => translateFn t g x - g x) ≤
            (diffSet.card : ℝ) * (2 / 64 : ℝ) ^ 2 / 64 := by
          dsimp only [avgMoment2m, translateFn]
          rw [div_eq_inv_mul]
          have h64 : (2 ^ 6 : ℝ)⁻¹ = (64 : ℝ)⁻¹ := by norm_num
          rw [h64]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ x : Assignment 6, (g (vecXor x t) - g x) ^ (2 * 1) =
              ∑ x ∈ diffSet, (g (vecXor x t) - g x) ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ diffSet) fun x _ hx => ?_
            simp only [diffSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            obtain ⟨hx0, hxt, hxe4, hxte4⟩ := hx
            have hxt0 : vecXor x t ≠ vecZero 6 := fun h => hxt (by
              have h' := congrArg (fun w => vecXor w t) h
              simpa [vecXor_assoc, vecXor_self, vecXor_zero_right, vecXor_zero_left] using h')
            have hxte4' : vecXor x t ≠ e4 := fun h => hxte4 (by
              have h' := congrArg (fun w => vecXor w t) h
              simpa [vecXor_assoc, vecXor_self, vecXor_zero_right, vecXor_comm] using h')
            have hgx_eq : g (vecXor x t) = g x := by
              rw [hg_val (vecXor x t), hg_val x]
              by_cases hx5 : x 5 = true
              · simp [vecXor, hx5, ht5]
              · have hx5f : x 5 = false := Bool.eq_false_iff.mpr hx5
                have hxt5 : vecXor x t 5 = false := by simp [vecXor, hx5f, ht5]
                simp only [hx5, show vecXor x t 5 ≠ true by simp [hxt5]]
                by_cases hx4 : x 4 = false
                · have hxt4 : vecXor x t 4 = false := by simp [vecXor, hx4, ht4]
                  simp [hx4, hxt4, hx0, hxt0]
                · have hx4t : x 4 = true := Bool.eq_true_of_not_eq_false hx4
                  have hxt4 : vecXor x t 4 = true := by simp [vecXor, hx4t, ht4]
                  simp [hx4, show vecXor x t 4 ≠ false by simp [hxt4], hxe4, hxte4']
            rw [hgx_eq]; norm_num
          rw [hsub]
          calc
            ∑ x ∈ diffSet, (g (vecXor x t) - g x) ^ 2
                ≤ ∑ _x ∈ diffSet, (2 / 64 : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  simp only [diffSet, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with h | h | h | h
                  · rw [h, vecXor_zero_left, hg_val t, hg_val (vecZero 6)]
                    simp [ht4, ht5, ht0, vecZero]; norm_num
                  · rw [h, vecXor_self, hg_val (vecZero 6), hg_val t]
                    simp [ht4, ht5, ht0, vecZero]; norm_num
                  · have he4t_ne : vecXor e4 t ≠ e4 := fun h1 => ht0 (by
                      have h' := congrArg (fun w => vecXor e4 w) h1
                      simpa [vecXor_self, vecXor_zero_left] using h')
                    rw [h, hg_val (vecXor e4 t), hg_val e4]
                    simp [vecXor, e4, ht4, ht5, he4t_ne]
                  · have hte4_ne : vecXor t e4 ≠ e4 := fun h1 => ht0 (by
                      have h' := congrArg (fun w => vecXor w e4) h1
                      simpa [vecXor_self, vecXor_zero_right] using h')
                    have harg : vecXor (vecXor t e4) t = e4 := by
                      rw [vecXor_comm t e4, vecXor_assoc, vecXor_self, vecXor_zero_right]
                    rw [h, harg, hg_val e4, hg_val (vecXor t e4)]
                    simp [vecXor, e4, ht4, ht5, hte4_ne]
            _ = (diffSet.card : ℝ) * (2 / 64 : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le4 : diffSet.card ≤ 4 := by
          dsimp only [diffSet]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))
        have h4r : (diffSet.card : ℝ) ≤ 4 := by exact_mod_cast hcard_le4
        linarith [hbound, mul_le_mul_of_nonneg_right h4r (by positivity : (0 : ℝ) ≤ (2 / 64 : ℝ) ^ 2 / 64)]
  exact ⟨hcardA6, hmom, by rw [hT_eq, hW4_card]⟩

end PNP.CrootSisaskAlmostPeriodCore
