/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.Vadhan04AveragingSamplerCore

/-!
# Min-Entropy Sampling Lemma & Sample-Then-Extract Core (`Vadhan04SampleThenExtractCore`)

This module formalizes the central technical engine of Salil P. Vadhan (*Constructing Locally
Computable Extractors and Cryptosystems in the Bounded-Storage Model*, *J. Cryptology*
17(1):43–77, 2004, `doi:10.1007/s00145-003-0237-x`; preliminary version: *CRYPTO 2003*,
pp. 61–77, `doi:10.1007/978-3-540-45146-4_4`): **min-entropy preservation under arbitrary
distinct-coordinate averaging samplers** (Theorem 3.5 / Lemma 6.2) and its composition with any
strong extractor:

1. **General Rational Log-Bucket Discretization (`Section 1`):**
   - `ratBucket ρ L q` discretizes conditional bit probabilities `prefixCondProb D i x` relative
     to any rational base `0 < ρ < 1` with `ρ ^ b ≤ 1 / 2 ≤ ρ ^ a`, avoiding real logarithms.
   - `sum_ratBucket_gt_of_minEntropy` and `avgVal_normBucketFn_gt` prove that every source string
     `x` with `0 < D.p x` and no rare conditional bit `< ρ ^ L` has average normalized conditional
     bit-entropy strictly exceeding `(a * kMin - n) / (n * L)`.
   - Concrete calibrated bases `rho15_16_bounds` (`15/16`, `a = 10, b = 11`), `rho31_32_bounds`
     (`31/32`, `a = 21, b = 22`), and `rho63_64_bounds` (`63/64`, `a = 44, b = 45`) allow
     arbitrarily small positive min-entropy rates `δ`.
2. **Vadhan's Min-Entropy Sampling Lemma (`Section 2`):**
   - `vadhan04_min_entropy_sampling_expected`: for ANY distinct-coordinate `(μ, θ, γ)`-averaging
     sampler `Samp : σ → Fin t → Fin n` and ANY `kMin`-min-entropy source `D`, the bad-pair mass
     has expectation `≤ n * ρ ^ L + γ` over `z ~ U_σ`, and conditioning out the bad set yields a
     projected distribution with `HasMaxProb ... ((1 / 2) ^ kOut / (1 - pBad))`.
   - `vadhan04_min_entropy_sampling` and `vadhan04_min_entropy_sampling_dyadic`: high-probability
     per-seed forms showing that with probability `≥ 1 - (n * ρ ^ L + γ) / ε₁` over `z`,
     `projDist (Samp z) D` is `ε₁`-close to a `(kOut - 1)`-min-entropy source.
3. **Sample-Then-Extract Composition (`Section 3`):**
   - `composeLocalExt_tvDist_eq_expect`: exact seed-averaging identity for `composeLocalExt`.
   - `vadhan04_compose_sampler_strong_ext`: composing any distinct-coordinate averaging sampler
     `Samp` with any strong `(kOut - 1, ε₂)`-extractor `Ext₀` yields a `t`-locally computable
     strong `(kMin, 2 * (n * ρ ^ L + γ) + ε₂)`-extractor (with linear error dependence in `γ`).
   - `vadhan04_compose_sampler_strong_ext_markov`: the classic Markov-threshold composition bound
     `ε₁ + ε₂ + (n * ρ ^ L + γ) / ε₁`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Vadhan04SampleThenExtractCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.Vadhan04AveragingSamplerCore

/-! ## Section 1: General Rational Log-Bucket Discretization -/

section RatBucket

/-- Computable rational log-bucket index `≤ L`: largest `c ≤ L` satisfying `q ≤ ρ ^ c`. -/
def ratBucket (ρ : ℚ) : Nat → ℚ → Nat
  | 0, _ => 0
  | c + 1, q => if q ≤ ρ ^ (c + 1) then c + 1 else ratBucket ρ c q

/-- `ratBucket ρ L q ≤ L`. -/
theorem ratBucket_le (ρ : ℚ) (L : Nat) (q : ℚ) : ratBucket ρ L q ≤ L := by
  induction L with
  | zero => simp [ratBucket]
  | succ c ih =>
      unfold ratBucket
      split_ifs
      · exact le_rfl
      · exact Nat.le_succ_of_le ih

/-- Upper comparison `q ≤ ρ ^ ratBucket ρ L q` whenever `q ≤ 1`. -/
theorem le_rat_pow_bucket (ρ : ℚ) (L : Nat) {q : ℚ} (hq : q ≤ 1) :
    q ≤ ρ ^ ratBucket ρ L q := by
  induction L with
  | zero => simpa [ratBucket] using hq
  | succ c ih =>
      unfold ratBucket
      split_ifs with h
      · exact h
      · exact ih

private theorem rat_pow_bucket_lt_of_lt (ρ : ℚ) : ∀ (c : Nat) (q : ℚ),
    ratBucket ρ c q < c → ρ ^ (ratBucket ρ c q + 1) < q
  | 0, _, h => by simp [ratBucket] at h
  | c + 1, q, h => by
      unfold ratBucket at h ⊢
      split_ifs with hle
      · simp only [hle, ↓reduceIte] at h
        exact absurd h (Nat.lt_irrefl _)
      · have hgt : ρ ^ (c + 1) < q := lt_of_not_ge hle
        simp only [hle, ↓reduceIte] at h
        by_cases heq : ratBucket ρ c q = c
        · rw [heq]; exact hgt
        · have hlt : ratBucket ρ c q < c := Nat.lt_of_le_of_ne (ratBucket_le ρ c q) heq
          exact rat_pow_bucket_lt_of_lt ρ c q hlt

/-- Strict lower comparison `ρ ^ (ratBucket ρ L q + 1) < q` whenever `0 < ρ < 1` and `ρ ^ L ≤ q`. -/
theorem rat_pow_bucket_succ_lt {ρ : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (L : Nat) {q : ℚ}
    (hq : ρ ^ L ≤ q) :
    ρ ^ (ratBucket ρ L q + 1) < q := by
  by_cases heq : ratBucket ρ L q = L
  · rw [heq, pow_succ]
    have hpos : (0 : ℚ) < ρ ^ L := pow_pos hρ0 L
    nlinarith
  · have hlt : ratBucket ρ L q < L := Nat.lt_of_le_of_ne (ratBucket_le ρ L q) heq
    exact rat_pow_bucket_lt_of_lt ρ L q hlt

private theorem prod_nonneg_finset_v {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (hf a (Finset.mem_insert_self a s'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem prod_le_prod_finset_v {ι : Type} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
      have hs0 : 0 ≤ ∏ i ∈ s', f i :=
        prod_nonneg_finset_v s' f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hle a (Finset.mem_insert_self a s'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        hs0 (le_trans ha0 (hle a (Finset.mem_insert_self a s')))

private theorem prod_lt_prod_finset_v {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp only [Finset.prod_singleton]
      exact hlt a (Finset.mem_singleton_self a)
  | cons a s' hmem _ ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s')
      have halt : f a < g a := hlt a (Finset.mem_cons_self a s')
      have hs0 : 0 ≤ ∏ i ∈ s', f i :=
        prod_nonneg_finset_v s' f (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have hslt : ∏ i ∈ s', f i < ∏ i ∈ s', g i :=
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
           (fun i hi => hlt i (Finset.mem_cons_of_mem hi))
      have hgpos : 0 < ∏ i ∈ s', g i := lt_of_le_of_lt hs0 hslt
      have h1 : f a * ∏ i ∈ s', f i ≤ f a * ∏ i ∈ s', g i :=
        mul_le_mul_of_nonneg_left (le_of_lt hslt) ha0
      have h2 : f a * ∏ i ∈ s', g i < g a * ∏ i ∈ s', g i :=
        mul_lt_mul_of_pos_right halt hgpos
      exact lt_of_le_of_lt h1 h2

/-- Calibration for base `ρ = 15/16`: `(15/16)^11 ≤ 1/2 ≤ (15/16)^10`. -/
theorem rho15_16_bounds :
    ((15 : ℚ) / 16) ^ 11 ≤ 1 / 2 ∧ (1 : ℚ) / 2 ≤ ((15 : ℚ) / 16) ^ 10 := by
  norm_num

/-- Calibration for base `ρ = 31/32`: `(31/32)^22 ≤ 1/2 ≤ (31/32)^21`. -/
theorem rho31_32_bounds :
    ((31 : ℚ) / 32) ^ 22 ≤ 1 / 2 ∧ (1 : ℚ) / 2 ≤ ((31 : ℚ) / 32) ^ 21 := by
  norm_num

/-- Calibration for base `ρ = 63/64`: `(63/64)^45 ≤ 1/2 ≤ (63/64)^44`. -/
theorem rho63_64_bounds :
    ((63 : ℚ) / 64) ^ 45 ≤ 1 / 2 ∧ (1 : ℚ) / 2 ≤ ((63 : ℚ) / 64) ^ 44 := by
  norm_num

/-- **General Min-Entropy Bucket-Sum Lower Bound:**
for any `1 ≤ n`, base `0 < ρ < 1` with `1 / 2 ≤ ρ ^ a`, distribution `D : Dist (Fin n → Bool)`
with `HasMinEntropy D kMin`, and string `x` with `0 < D.p x` and no rare conditional bit
(`< ρ ^ L`), the sum of conditional log-bucket indices satisfies
`a * kMin < (∑ i : Fin n, ratBucket ρ L (prefixCondProb D i x)) + n`. -/
theorem sum_ratBucket_gt_of_minEntropy {n kMin a L : Nat} {ρ : ℚ}
    (hn : 1 ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a)
    (D : Dist (Fin n → Bool)) (hmin : HasMinEntropy D kMin)
    (x : Fin n → Bool) (hxpos : 0 < D.p x)
    (hnorare : ∀ i : Fin n, ρ ^ L ≤ prefixCondProb D i x) :
    a * kMin < (∑ i : Fin n, ratBucket ρ L (prefixCondProb D i x)) + n := by
  let bk : Fin n → Nat := fun i => ratBucket ρ L (prefixCondProb D i x)
  let S : Nat := ∑ i : Fin n, (bk i + 1)
  have hprod_lt : ρ ^ S < D.p x := by
    have hpow : ρ ^ S = ∏ i : Fin n, ρ ^ (bk i + 1) := by
      dsimp only [S]
      exact (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin n)) (fun i => bk i + 1) ρ).symm
    rw [hpow, ← (prefixCondProb_pos_chain D x hxpos).2]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine prod_lt_prod_finset_v Finset.univ hne _ _ (fun i _ => pow_nonneg (le_of_lt hρ0) _)
      (fun i _ => rat_pow_bucket_succ_lt hρ0 hρ1 L (hnorare i))
  have hD_le : D.p x ≤ ρ ^ (a * kMin) := by
    have hmx : D.p x ≤ ((1 : ℚ) / 2) ^ kMin := by
      simpa [one_div, inv_pow] using hmin x
    have hpow : ((1 : ℚ) / 2) ^ kMin ≤ (ρ ^ a) ^ kMin :=
      pow_le_pow_left₀ (by norm_num) ha kMin
    rw [← pow_mul] at hpow
    exact le_trans hmx hpow
  have hS_lt : ρ ^ S < ρ ^ (a * kMin) := lt_of_lt_of_le hprod_lt hD_le
  have hlt_exp : a * kMin < S := by
    by_contra hle
    have hge : S ≤ a * kMin := Nat.le_of_not_lt hle
    have hcmp : ρ ^ (a * kMin) ≤ ρ ^ S :=
      pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) hge
    linarith
  have hS_eq : S = (∑ i : Fin n, bk i) + n := by
    dsimp only [S]
    rw [Finset.sum_add_distrib]
    simp
  dsimp only [bk] at hS_eq
  omega

/-- Normalized `[0, 1]`-valued conditional-entropy weight at coordinate `i : Fin n` for string `x`. -/
def normBucketFn {n : Nat} (ρ : ℚ) (L : Nat) (D : Dist (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) : ℚ :=
  (ratBucket ρ L (prefixCondProb D i x) : ℚ) / (L : ℚ)

/-- `normBucketFn ρ L D x` takes values in `[0, 1]` for every `1 ≤ L`. -/
theorem normBucketFn_bounds {n L : Nat} (hL : 1 ≤ L) (ρ : ℚ)
    (D : Dist (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) :
    0 ≤ normBucketFn ρ L D x i ∧ normBucketFn ρ L D x i ≤ 1 := by
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  unfold normBucketFn
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hLpos), ?_⟩
  rw [div_le_one hLpos]
  exact_mod_cast ratBucket_le ρ L (prefixCondProb D i x)

/-- Mean lower bound for `normBucketFn ρ L D x`: every non-rare positive-mass string `x` satisfies
`((a * kMin : ℚ) - n) / (n * L) < avgVal (normBucketFn ρ L D x)`. -/
theorem avgVal_normBucketFn_gt {n kMin a L : Nat} {ρ : ℚ}
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a)
    (D : Dist (Fin n → Bool)) (hmin : HasMinEntropy D kMin)
    (x : Fin n → Bool) (hxpos : 0 < D.p x)
    (hnorare : ∀ i : Fin n, ρ ^ L ≤ prefixCondProb D i x) :
    ((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ)) < avgVal (normBucketFn ρ L D x) := by
  have hsum_nat := sum_ratBucket_gt_of_minEntropy hn hρ0 hρ1 ha D hmin x hxpos hnorare
  have hsum_q : ((a * kMin : ℚ) - (n : ℚ)) <
      ∑ i : Fin n, (ratBucket ρ L (prefixCondProb D i x) : ℚ) := by
    have hq : (a * kMin : ℚ) <
        (∑ i : Fin n, (ratBucket ρ L (prefixCondProb D i x) : ℚ)) + (n : ℚ) := by
      exact_mod_cast hsum_nat
    linarith
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hL_ne : (L : ℚ) ≠ 0 := ne_of_gt hL_pos
  unfold avgVal normBucketFn
  rw [Fintype.card_fin, ← Finset.sum_div]
  have hrew : (n : ℚ)⁻¹ * ((∑ i : Fin n, (ratBucket ρ L (prefixCondProb D i x) : ℚ)) / (L : ℚ)) =
      (∑ i : Fin n, (ratBucket ρ L (prefixCondProb D i x) : ℚ)) / ((n : ℚ) * (L : ℚ)) := by
    field_simp [hn_ne, hL_ne]
  rw [hrew]
  exact div_lt_div_of_pos_right hsum_q (mul_pos hn_pos hL_pos)

end RatBucket

/-! ## Section 2: Vadhan's Min-Entropy Sampling Lemma -/

section MinEntropySampling

/-- Rare-prefix-bit indicator: `true` iff some coordinate `i` has `prefixCondProb D i x < ρ ^ L`. -/
def rareBitEvent {n : Nat} (ρ : ℚ) (L : Nat) (D : Dist (Fin n → Bool)) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, prefixCondProb D i x < ρ ^ L)

/-- Low-sampled-entropy indicator: `true` iff the empirical average of `normBucketFn ρ L D x`
under `Samp z` falls below threshold `τ`. -/
def lowBucketEvent {n t : Nat} {σ : Type} (ρ : ℚ) (L : Nat) (D : Dist (Fin n → Bool))
    (Samp : σ → Fin t → Fin n) (τ : ℚ) (z : σ) (x : Fin n → Bool) : Bool :=
  decide (sampleAvg Samp (normBucketFn ρ L D x) z < τ)

/-- Combined bad-pair event `(z, x)`: either `x` has a rare conditional bit or `Samp z` misses the
average conditional entropy of `x`. -/
def samplingBadPair {n t : Nat} {σ : Type} (ρ : ℚ) (L : Nat) (D : Dist (Fin n → Bool))
    (Samp : σ → Fin t → Fin n) (τ : ℚ) (z : σ) (x : Fin n → Bool) : Bool :=
  rareBitEvent ρ L D x || lowBucketEvent ρ L D Samp τ z x

/-- **Vadhan's Min-Entropy Sampling Lemma (Expected Bad-Mass Form, Theorem 3.5 / Lemma 6.2):**
Let `Samp : σ → Fin t → Fin n` be a distinct-coordinate `(μ, θ, γ)`-averaging sampler (where
`μ = (a * kMin - n) / (n * L)` and `0 ≤ γ`), `0 < ρ < 1` with `ρ ^ b ≤ 1 / 2 ≤ ρ ^ a` and
`ρ ^ L ≤ 1 / 2`, and `D : Dist (Fin n → Bool)` with `HasMinEntropy D kMin`. For any `kOut : Nat`
satisfying `b * kOut ≤ (((a * kMin - n) / n) - θ * L) * t`:
1. The expected bad-pair mass `𝔼_{z ~ U_σ}[Pr_{x ~ D}[badPair z x]]` is at most `n * ρ ^ L + γ`.
2. For every seed `z : σ` with `probEvent D (badPair z) < 1`, conditioning `D` on `!badPair z`
   produces a projected distribution `D'` with `tvDist (projDist (Samp z) D) D' ≤ pBad` and
   `HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - pBad))`. -/
theorem vadhan04_min_entropy_sampling_expected {n t kMin kOut a b L : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    {ρ θ γ : ℚ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hL : 1 ≤ L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ)
    (Samp : σ → Fin t → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (D : Dist (Fin n → Bool)) (hmin : HasMinEntropy D kMin)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (t : ℚ)) :
    let τ : ℚ := ((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ)) - θ
    let badPair := samplingBadPair ρ L D Samp τ
    expect (unifDist σ) (fun z => probEvent D (badPair z)) ≤ (n : ℚ) * ρ ^ L + γ ∧
    ∀ (z : σ), probEvent D (badPair z) < 1 →
      ∃ D' : Dist (Fin t → Bool),
        tvDist (projDist (Samp z) D) D' ≤ probEvent D (badPair z) ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - probEvent D (badPair z))) := by
  classical
  intro τ badPair
  let U := unifDist σ
  have hη0 : 0 ≤ ρ ^ L := pow_nonneg (le_of_lt hρ0) L
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
  have hL_ne : (L : ℚ) ≠ 0 := ne_of_gt hL_pos
  have hrare_prob : probEvent D (rareBitEvent ρ L D) ≤ (n : ℚ) * ρ ^ L :=
    probEvent_rarePrefixBit_le D hη0 hηhalf
  have hlow_prob : ∀ x : Fin n → Bool, 0 < D.p x → rareBitEvent ρ L D x = false →
      probEvent U (fun z => lowBucketEvent ρ L D Samp τ z x) ≤ γ := by
    intro x hxpos hnorare
    have hnorare' : ∀ i : Fin n, ρ ^ L ≤ prefixCondProb D i x := by
      intro i
      by_contra hlt
      have hrt : rareBitEvent ρ L D x = true := decide_eq_true ⟨i, lt_of_not_ge hlt⟩
      rw [hnorare] at hrt
      cases hrt
    have havg := avgVal_normBucketFn_gt hn hL hρ0 hρ1 ha D hmin x hxpos hnorare'
    have hs := hSamp (normBucketFn ρ L D x) (normBucketFn_bounds hL ρ D x) (le_of_lt havg)
    refine le_trans (probEvent_mono U fun z hz => ?_) hs
    have hlt : sampleAvg Samp (normBucketFn ρ L D x) z < τ := of_decide_eq_true hz
    exact decide_eq_true (by dsimp only [τ] at hlt; linarith)
  refine ⟨?_, ?_⟩
  · have hsplit : ∀ z x, (if badPair z x = true then D.p x else 0) ≤
        (if rareBitEvent ρ L D x = true then D.p x else 0) +
        (if rareBitEvent ρ L D x = false ∧ lowBucketEvent ρ L D Samp τ z x = true
          then D.p x else 0) := by
      intro z x
      dsimp only [badPair, samplingBadPair]
      by_cases hr_x : rareBitEvent ρ L D x = true <;>
        by_cases hl_zx : lowBucketEvent ρ L D Samp τ z x = true <;>
        simp [hr_x, hl_zx, D.nonneg x]
    calc
      expect U (fun z => probEvent D (badPair z))
          = ∑ z : σ, U.p z * ∑ x : Fin n → Bool, (if badPair z x = true then D.p x else 0) := rfl
      _ ≤ ∑ z : σ, U.p z * ∑ x : Fin n → Bool,
            ((if rareBitEvent ρ L D x = true then D.p x else 0) +
              (if rareBitEvent ρ L D x = false ∧ lowBucketEvent ρ L D Samp τ z x = true
                then D.p x else 0)) := by
            refine Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsplit z x) (U.nonneg z)
      _ = (∑ z : σ, U.p z * probEvent D (rareBitEvent ρ L D)) +
            ∑ x : Fin n → Bool, D.p x * (if rareBitEvent ρ L D x = false then
              probEvent U (fun z => lowBucketEvent ρ L D Samp τ z x) else 0) := by
            have h1 : ∀ z : σ, U.p z * ∑ x : Fin n → Bool,
                ((if rareBitEvent ρ L D x = true then D.p x else 0) +
                  (if rareBitEvent ρ L D x = false ∧ lowBucketEvent ρ L D Samp τ z x = true
                    then D.p x else 0)) =
                U.p z * probEvent D (rareBitEvent ρ L D) +
                  ∑ x : Fin n → Bool,
                    (if rareBitEvent ρ L D x = false ∧ lowBucketEvent ρ L D Samp τ z x = true
                      then U.p z * D.p x else 0) := by
              intro z
              dsimp only [probEvent]
              rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hrx : rareBitEvent ρ L D x = false <;>
                by_cases hlx : lowBucketEvent ρ L D Samp τ z x = true <;>
                simp [hrx, hlx, mul_zero]
            simp_rw [h1, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hrx : rareBitEvent ρ L D x = false
            · simp only [hrx, ↓reduceIte, true_and]
              unfold probEvent
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by
                by_cases hl : lowBucketEvent ρ L D Samp τ z x = true <;> simp [hl, mul_comm]
            · simp [hrx]
      _ ≤ (n : ℚ) * ρ ^ L + γ := by
            refine add_le_add ?_ ?_
            · rw [← Finset.sum_mul, U.sum_one, one_mul]
              exact hrare_prob
            · calc
                ∑ x : Fin n → Bool, D.p x * (if rareBitEvent ρ L D x = false then
                    probEvent U (fun z => lowBucketEvent ρ L D Samp τ z x) else 0)
                    ≤ ∑ x : Fin n → Bool, D.p x * γ := by
                      refine Finset.sum_le_sum fun x _ => ?_
                      by_cases hx0 : D.p x = 0
                      · simp [hx0]
                      · have hxpos : 0 < D.p x := lt_of_le_of_ne (D.nonneg x) (Ne.symm hx0)
                        by_cases hrx : rareBitEvent ρ L D x = false
                        · simp only [hrx, ↓reduceIte]
                          exact mul_le_mul_of_nonneg_left (hlow_prob x hxpos hrx) (D.nonneg x)
                        · simp only [Bool.eq_true_of_not_eq_false hrx, Bool.true_eq_false,
                            ↓reduceIte, mul_zero]
                          exact mul_nonneg (D.nonneg x) hγ0
                _ = γ := by rw [← Finset.sum_mul, D.sum_one, one_mul]
  · intro z hlt
    let G : (Fin n → Bool) → Bool := fun x => !badPair z x
    have hprobG_comp : probEvent D (fun x => !G x) = probEvent D (badPair z) := by
      dsimp only [G, probEvent]
      refine Finset.sum_congr rfl fun x _ => by simp
    have hprobG_eq : probEvent D G = 1 - probEvent D (badPair z) := by
      simpa [G] using probEvent_compl D (badPair z)
    have hposG : 0 < probEvent D G := by linarith
    let Xgood := condDist D G hposG
    let D' := projDist (Samp z) Xgood
    refine ⟨D', ?_, ?_⟩
    · calc
        tvDist (projDist (Samp z) D) D'
            ≤ tvDist D Xgood := tvDist_mapDist_le (projBits (Samp z)) D Xgood
        _ = probEvent D (fun x => !G x) := tvDist_self_condDist D G hposG
        _ = probEvent D (badPair z) := hprobG_comp
    · intro y
      let S : Finset (Fin n) := Finset.univ.image (Samp z)
      let yFull : Fin n → Bool := fun i =>
        if h : ∃ j : Fin t, Samp z j = i then y (Classical.choose h) else false
      have hyFull : ∀ j : Fin t, yFull (Samp z j) = y j := fun j => by
        have hex : ∃ j' : Fin t, Samp z j' = Samp z j := ⟨j, rfl⟩
        simp only [yFull, hex, ↓reduceDIte]
        rw [hDist z (Classical.choose_spec hex)]
      have hprod_le : ∀ x : Fin n → Bool, G x = true →
          ∏ i ∈ S, prefixCondProb D i x ≤ ((1 : ℚ) / 2) ^ kOut := by
        intro x hGx
        have hnotbad : badPair z x = false := by simpa [G] using hGx
        have hnotlow : lowBucketEvent ρ L D Samp τ z x = false := by
          dsimp only [badPair, samplingBadPair] at hnotbad
          cases hr_x : rareBitEvent ρ L D x <;>
            cases hl_x : lowBucketEvent ρ L D Samp τ z x <;>
            simp [hr_x, hl_x] at hnotbad ⊢
        have hge_avg : τ ≤ sampleAvg Samp (normBucketFn ρ L D x) z := by
          by_contra hlt_avg
          have ht_ev : lowBucketEvent ρ L D Samp τ z x = true :=
            decide_eq_true (lt_of_not_ge hlt_avg)
          rw [hnotlow] at ht_ev
          cases ht_ev
        have hmul_avg : τ * ((t : ℚ) * (L : ℚ)) ≤
            ∑ j : Fin t, (ratBucket ρ L (prefixCondProb D (Samp z j) x) : ℚ) := by
          have h1 := mul_le_mul_of_nonneg_right hge_avg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hL_pos))
          have hrhs : sampleAvg Samp (normBucketFn ρ L D x) z * ((t : ℚ) * (L : ℚ)) =
              ∑ j : Fin t, (ratBucket ρ L (prefixCondProb D (Samp z j) x) : ℚ) := by
            unfold sampleAvg normBucketFn
            rw [← Finset.sum_div]
            field_simp [ht_ne, hL_ne]
          rwa [hrhs] at h1
        have hτ_eq : τ * ((t : ℚ) * (L : ℚ)) =
            (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (t : ℚ) := by
          dsimp only [τ]
          field_simp [hn_ne, hL_ne]
        have hsum_q : (b * kOut : ℚ) ≤
            ∑ j : Fin t, (ratBucket ρ L (prefixCondProb D (Samp z j) x) : ℚ) := by
          linarith [hkOut, hmul_avg, hτ_eq]
        have hsum_nat : b * kOut ≤ ∑ j : Fin t, ratBucket ρ L (prefixCondProb D (Samp z j) x) := by
          exact_mod_cast hsum_q
        have hprod_S : (∏ i ∈ S, prefixCondProb D i x) =
            ∏ j : Fin t, prefixCondProb D (Samp z j) x :=
          Finset.prod_image (fun j₁ _ j₂ _ h => hDist z h)
        rw [hprod_S]
        calc
          ∏ j : Fin t, prefixCondProb D (Samp z j) x
              ≤ ∏ j : Fin t, ρ ^ ratBucket ρ L (prefixCondProb D (Samp z j) x) :=
                prod_le_prod_finset_v Finset.univ _ _ (fun j _ => prefixCondProb_nonneg D _ x)
                  (fun j _ => le_rat_pow_bucket ρ L (prefixCondProb_le_one D _ x))
          _ = ρ ^ (∑ j : Fin t, ratBucket ρ L (prefixCondProb D (Samp z j) x)) :=
                Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ ρ ^ (b * kOut) :=
                pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) hsum_nat
          _ = (ρ ^ b) ^ kOut := by rw [pow_mul]
          _ ≤ ((1 : ℚ) / 2) ^ kOut := pow_le_pow_left₀ (pow_nonneg (le_of_lt hρ0) b) hb kOut
      have hsum_num : (∑ x : Fin n → Bool,
            if projBits (Samp z) x = y ∧ G x = true then D.p x else 0) ≤
          ((1 : ℚ) / 2) ^ kOut := by
        calc
          (∑ x : Fin n → Bool, if projBits (Samp z) x = y ∧ G x = true then D.p x else 0)
              ≤ ∑ x : Fin n → Bool,
                  if (∀ i ∈ S, x i = yFull i) ∧
                      ∏ i ∈ S, prefixCondProb D i x ≤ ((1 : ℚ) / 2) ^ kOut
                  then D.p x else 0 := by
                refine Finset.sum_le_sum fun x _ => ?_
                by_cases hcond : projBits (Samp z) x = y ∧ G x = true
                · have hmatch : ∀ i ∈ S, x i = yFull i := fun i hi => by
                    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
                    rw [hyFull j]
                    exact congrFun hcond.1 j
                  have hpr := hprod_le x hcond.2
                  simp only [hcond.1, hcond.2, eq_true hmatch, eq_true hpr, and_self,
                    ↓reduceIte, le_rfl]
                · simp only [eq_false hcond, ↓reduceIte]
                  split_ifs
                  · exact D.nonneg x
                  · exact le_rfl
          _ ≤ ((1 : ℚ) / 2) ^ kOut :=
                prefix_product_restrict_prob_le D S yFull (by positivity)
      dsimp only [D', projDist, mapDist, Xgood, condDist]
      have hrewrite :
          (∑ x : Fin n → Bool,
            if projBits (Samp z) x = y then (if G x = true then D.p x / probEvent D G else 0) else 0) =
          (∑ x : Fin n → Bool,
            if projBits (Samp z) x = y ∧ G x = true then D.p x else 0) / probEvent D G := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : projBits (Samp z) x = y <;> by_cases h2 : G x = true <;> simp [h1, h2]
      rw [hrewrite, hprobG_eq]
      exact div_le_div_of_nonneg_right hsum_num (le_of_lt (by linarith))

/-- **Vadhan's Min-Entropy Sampling Lemma (High-Probability Per-Seed Form, Theorem 3.5 / Lemma 6.2):**
for any threshold `0 < ε₁ < 1`, with probability at least `1 - (n * ρ ^ L + γ) / ε₁` over
`z ~ unifDist σ`, the projected source `projDist (Samp z) D` is `ε₁`-close in total variation
distance to a distribution `D'` with `HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - ε₁))`. -/
theorem vadhan04_min_entropy_sampling {n t kMin kOut a b L : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    {ρ θ γ ε₁ : ℚ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hL : 1 ≤ L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (Samp : σ → Fin t → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (D : Dist (Fin n → Bool)) (hmin : HasMinEntropy D kMin)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (t : ℚ)) :
    probEvent (unifDist σ)
      (fun z => by classical exact decide (¬ ∃ D' : Dist (Fin t → Bool),
        tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - ε₁)))) ≤
      ((n : ℚ) * ρ ^ L + γ) / ε₁ := by
  classical
  let τ : ℚ := ((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ)) - θ
  let badPair := samplingBadPair ρ L D Samp τ
  have hmain := vadhan04_min_entropy_sampling_expected hn ht hL hρ0 hρ1 ha hb hηhalf hγ0
    Samp hDist hSamp D hmin hkOut
  have hexp : expect (unifDist σ) (fun z => probEvent D (badPair z)) ≤ (n : ℚ) * ρ ^ L + γ :=
    hmain.1
  have hmk := markov_probEvent (unifDist σ) (fun z => probEvent D (badPair z))
    (fun z => probEvent_nonneg D (badPair z)) (c := ε₁)
  have hmono :
      probEvent (unifDist σ)
        (fun z => decide (¬ ∃ D' : Dist (Fin t → Bool),
          tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧
          HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - ε₁)))) ≤
      probEvent (unifDist σ) (fun z => decide (ε₁ ≤ probEvent D (badPair z))) := by
    refine probEvent_mono (unifDist σ) fun z hz => ?_
    have hno : ¬ ∃ D' : Dist (Fin t → Bool),
        tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - ε₁)) := of_decide_eq_true hz
    refine decide_eq_true ?_
    by_contra hlt_not
    have hlt_eps : probEvent D (badPair z) < ε₁ := lt_of_not_ge hlt_not
    have hlt1 : probEvent D (badPair z) < 1 := lt_trans hlt_eps hε₁1
    obtain ⟨D', htv, hmax⟩ := hmain.2 z hlt1
    apply hno
    refine ⟨D', le_trans htv (le_of_lt hlt_eps), ?_⟩
    refine hmax.mono ?_
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hε₁1) (by linarith)
  have hmul : ε₁ * probEvent (unifDist σ)
      (fun z => decide (¬ ∃ D' : Dist (Fin t → Bool),
        tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ kOut / (1 - ε₁)))) ≤ (n : ℚ) * ρ ^ L + γ :=
    le_trans (mul_le_mul_of_nonneg_left hmono (le_of_lt hε₁0)) (le_trans hmk hexp)
  exact (le_div_iff₀' hε₁0).mpr hmul

/-- Dyadic min-entropy corollary of `vadhan04_min_entropy_sampling`: when `0 < ε₁ ≤ 1 / 2` and
`1 ≤ kOut`, with probability at least `1 - (n * ρ ^ L + γ) / ε₁` over `z ~ unifDist σ`,
`projDist (Samp z) D` is `ε₁`-close to a distribution with `HasMinEntropy D' (kOut - 1)`. -/
theorem vadhan04_min_entropy_sampling_dyadic {n t kMin kOut a b L : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    {ρ θ γ ε₁ : ℚ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ) (hε₁0 : 0 < ε₁) (hε₁half : ε₁ ≤ 1 / 2)
    (Samp : σ → Fin t → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (D : Dist (Fin n → Bool)) (hmin : HasMinEntropy D kMin)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (t : ℚ)) :
    probEvent (unifDist σ)
      (fun z => by classical exact decide (¬ ∃ D' : Dist (Fin t → Bool),
        tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧ HasMinEntropy D' (kOut - 1))) ≤
      ((n : ℚ) * ρ ^ L + γ) / ε₁ := by
  classical
  have hbase := vadhan04_min_entropy_sampling hn ht hL hρ0 hρ1 ha hb hηhalf hγ0 hε₁0
    (by linarith) Samp hDist hSamp D hmin hkOut
  refine le_trans (probEvent_mono (unifDist σ) fun z hz => ?_) hbase
  have hno : ¬ ∃ D' : Dist (Fin t → Bool),
      tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧ HasMinEntropy D' (kOut - 1) := of_decide_eq_true hz
  refine decide_eq_true ?_
  rintro ⟨D', htv, hmax⟩
  apply hno
  refine ⟨D', htv, hmax.mono ?_⟩
  have hk_eq : kOut = (kOut - 1) + 1 := by omega
  have hden_ge : (1 : ℚ) / 2 ≤ 1 - ε₁ := by linarith
  have hpow : ((1 : ℚ) / 2) ^ kOut = ((1 : ℚ) / 2) ^ (kOut - 1) * ((1 : ℚ) / 2) := by
    nth_rw 1 [hk_eq]
    rw [pow_succ]
  calc
    ((1 : ℚ) / 2) ^ kOut / (1 - ε₁)
        ≤ ((1 : ℚ) / 2) ^ kOut / ((1 : ℚ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    _ = ((1 : ℚ) / 2) ^ (kOut - 1) := by rw [hpow]; ring
    _ = (1 : ℚ) / (2 : ℚ) ^ (kOut - 1) := by rw [one_div, inv_pow, one_div]

end MinEntropySampling

/-! ## Section 3: Sample-Then-Extract Composition -/

section SampleThenExtract

/-- Exact seed-averaging decomposition for `composeLocalExt Samp Ext₀`:
the joint distance to uniform equals the average over sampler seed `z ~ U_{σ₁}` of the local
extractor's joint distance on the projected source `projDist (Samp z) D`. -/
theorem composeLocalExt_tvDist_eq_expect {n q m : Nat} {σ₁ σ₂ : Type}
    [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    (Samp : σ₁ → Fin q → Fin n)
    (Ext₀ : σ₂ → (Fin q → Bool) → (Fin m → Bool))
    (D : Dist (Fin n → Bool)) :
    tvDist (lhlJointDist (composeLocalExt Samp Ext₀).eval D)
      (unifDist ((σ₁ × σ₂) × (Fin m → Bool))) =
      expect (unifDist σ₁) (fun z =>
        tvDist (lhlJointDist Ext₀ (projDist (Samp z) D)) (unifDist (σ₂ × (Fin m → Bool)))) := by
  rw [lhlJointDist_tvDist_unif_eq_expect]
  have hrhs : ∀ z : σ₁,
      tvDist (lhlJointDist Ext₀ (projDist (Samp z) D)) (unifDist (σ₂ × (Fin m → Bool))) =
      expect (unifDist σ₂) (fun s =>
        tvDist (mapDist (Ext₀ s) (projDist (Samp z) D)) (unifDist (Fin m → Bool))) :=
    fun z => lhlJointDist_tvDist_unif_eq_expect Ext₀ (projDist (Samp z) D)
  simp_rw [hrhs]
  unfold expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcomp : mapDist ((composeLocalExt Samp Ext₀).eval (z, s)) D =
      mapDist (Ext₀ s) (projDist (Samp z) D) := by
    unfold projDist
    rw [mapDist_comp]
    rfl
  dsimp only
  rw [hcomp]
  simp only [unifDist_apply, Fintype.card_prod, Nat.cast_mul, mul_inv]
  ring

/-- **Vadhan's Sample-Then-Extract Composition Theorem (Sharp Linear-in-`γ` Form):**
composing any distinct-coordinate `(μ, θ, γ)`-averaging sampler `Samp : σ₁ → Fin t → Fin n` with
any strong `(kOut - 1, ε₂)`-extractor `Ext₀ : σ₂ → (Fin t → Bool) → (Fin m → Bool)` yields a
`t`-locally computable strong `(kMin, 2 * (n * ρ ^ L + γ) + ε₂)`-extractor. -/
theorem vadhan04_compose_sampler_strong_ext {n t m kMin kOut a b L : Nat} {σ₁ σ₂ : Type}
    [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    {ρ θ γ ε₂ : ℚ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ) (hε₂0 : 0 ≤ ε₂)
    (Samp : σ₁ → Fin t → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (Ext₀ : σ₂ → (Fin t → Bool) → (Fin m → Bool))
    (hExt₀ : IsStrongExtractor Ext₀ (kOut - 1) ε₂)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (t : ℚ)) :
    IsStrongExtractor (composeLocalExt Samp Ext₀).eval kMin (2 * ((n : ℚ) * ρ ^ L + γ) + ε₂) := by
  intro D hmin
  let τ : ℚ := ((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ)) - θ
  let badPair := samplingBadPair ρ L D Samp τ
  have hmain := vadhan04_min_entropy_sampling_expected hn ht hL hρ0 hρ1 ha hb hηhalf hγ0
    Samp hDist hSamp D hmin hkOut
  rw [composeLocalExt_tvDist_eq_expect]
  have hpointwise : ∀ z : σ₁,
      tvDist (lhlJointDist Ext₀ (projDist (Samp z) D)) (unifDist (σ₂ × (Fin m → Bool))) ≤
        2 * probEvent D (badPair z) + ε₂ := by
    intro z
    by_cases hhalf : probEvent D (badPair z) ≤ 1 / 2
    · have hlt1 : probEvent D (badPair z) < 1 := by linarith
      obtain ⟨D', htvD', hmaxD'⟩ := hmain.2 z hlt1
      have hminD' : HasMinEntropy D' (kOut - 1) := by
        refine hmaxD'.mono ?_
        have hk_eq : kOut = (kOut - 1) + 1 := by omega
        have hden_ge : (1 : ℚ) / 2 ≤ 1 - probEvent D (badPair z) := by linarith
        have hpow : ((1 : ℚ) / 2) ^ kOut = ((1 : ℚ) / 2) ^ (kOut - 1) * ((1 : ℚ) / 2) := by
          nth_rw 1 [hk_eq]
          rw [pow_succ]
        calc
          ((1 : ℚ) / 2) ^ kOut / (1 - probEvent D (badPair z))
              ≤ ((1 : ℚ) / 2) ^ kOut / ((1 : ℚ) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
          _ = ((1 : ℚ) / 2) ^ (kOut - 1) := by rw [hpow]; ring
          _ = (1 : ℚ) / (2 : ℚ) ^ (kOut - 1) := by rw [one_div, inv_pow, one_div]
      have htri := tvDist_triangle
        (lhlJointDist Ext₀ (projDist (Samp z) D))
        (lhlJointDist Ext₀ D')
        (unifDist (σ₂ × (Fin m → Bool)))
      have hdp := tvDist_lhlJointDist_le Ext₀ (projDist (Samp z) D) D'
      have hext := hExt₀ D' hminD'
      have hnn := probEvent_nonneg D (badPair z)
      linarith [htvD']
    · have hgt : 1 / 2 < probEvent D (badPair z) := lt_of_not_ge hhalf
      have hle1 : tvDist (lhlJointDist Ext₀ (projDist (Samp z) D))
          (unifDist (σ₂ × (Fin m → Bool))) ≤ 1 := tvDist_le_one _ _
      linarith
  calc
    expect (unifDist σ₁) (fun z =>
        tvDist (lhlJointDist Ext₀ (projDist (Samp z) D)) (unifDist (σ₂ × (Fin m → Bool))))
        ≤ expect (unifDist σ₁) (fun z => 2 * probEvent D (badPair z) + ε₂) := by
          unfold expect
          refine Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hpointwise z) ((unifDist σ₁).nonneg z)
    _ = 2 * expect (unifDist σ₁) (fun z => probEvent D (badPair z)) + ε₂ := by
          unfold expect
          have h1 : ∀ z : σ₁,
              (unifDist σ₁).p z * (2 * probEvent D (badPair z) + ε₂) =
                2 * ((unifDist σ₁).p z * probEvent D (badPair z)) + (unifDist σ₁).p z * ε₂ :=
            fun z => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            (unifDist σ₁).sum_one, one_mul]
    _ ≤ 2 * ((n : ℚ) * ρ ^ L + γ) + ε₂ := by linarith [hmain.1]

/-- **Vadhan's Sample-Then-Extract Composition (Classic Markov-Threshold Form):**
for any intermediate closeness threshold `0 < ε₁ ≤ 1 / 2`, composing `Samp` with a strong
`(kOut - 1, ε₂)`-extractor `Ext₀` yields error at most `ε₁ + ε₂ + (n * ρ ^ L + γ) / ε₁`. -/
theorem vadhan04_compose_sampler_strong_ext_markov {n t m kMin kOut a b L : Nat} {σ₁ σ₂ : Type}
    [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    {ρ θ γ ε₁ ε₂ : ℚ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hL : 1 ≤ L) (hkOutPos : 1 ≤ kOut)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : (1 : ℚ) / 2 ≤ ρ ^ a) (hb : ρ ^ b ≤ 1 / 2)
    (hηhalf : ρ ^ L ≤ 1 / 2) (hγ0 : 0 ≤ γ) (hε₁0 : 0 < ε₁) (hε₁half : ε₁ ≤ 1 / 2)
    (hε₂0 : 0 ≤ ε₂)
    (Samp : σ₁ → Fin t → Fin n)
    (hDist : IsDistinctSampler Samp)
    (hSamp : IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ)
    (Ext₀ : σ₂ → (Fin t → Bool) → (Fin m → Bool))
    (hExt₀ : IsStrongExtractor Ext₀ (kOut - 1) ε₂)
    (hkOut : (b * kOut : ℚ) ≤
      (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (t : ℚ)) :
    IsStrongExtractor (composeLocalExt Samp Ext₀).eval kMin
      (ε₁ + ε₂ + ((n : ℚ) * ρ ^ L + γ) / ε₁) := by
  classical
  intro D hmin
  have hbad := vadhan04_min_entropy_sampling_dyadic hn ht hL hkOutPos hρ0 hρ1 ha hb hηhalf hγ0
    hε₁0 hε₁half Samp hDist hSamp D hmin hkOut
  let badZ : σ₁ → Bool := fun z => decide (¬ ∃ D' : Dist (Fin t → Bool),
    tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧ HasMinEntropy D' (kOut - 1))
  rw [composeLocalExt_tvDist_eq_expect]
  calc
    expect (unifDist σ₁) (fun z =>
        tvDist (lhlJointDist Ext₀ (projDist (Samp z) D)) (unifDist (σ₂ × (Fin m → Bool))))
        ≤ expect (unifDist σ₁) (fun z => (ε₁ + ε₂) + (if badZ z = true then 1 else 0)) := by
          unfold expect
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((unifDist σ₁).nonneg z)
          by_cases hbz : badZ z = true
          · simp only [hbz, ↓reduceIte]
            have hle1 : tvDist (lhlJointDist Ext₀ (projDist (Samp z) D))
                (unifDist (σ₂ × (Fin m → Bool))) ≤ 1 := tvDist_le_one _ _
            linarith
          · have hbf : badZ z = false := Bool.eq_false_iff.mpr hbz
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hex : ∃ D' : Dist (Fin t → Bool),
                tvDist (projDist (Samp z) D) D' ≤ ε₁ ∧ HasMinEntropy D' (kOut - 1) := by
              by_contra hno
              exact hbz (decide_eq_true hno)
            obtain ⟨D', htv, hminD'⟩ := hex
            have htri := tvDist_triangle
              (lhlJointDist Ext₀ (projDist (Samp z) D))
              (lhlJointDist Ext₀ D')
              (unifDist (σ₂ × (Fin m → Bool)))
            have hdp := tvDist_lhlJointDist_le Ext₀ (projDist (Samp z) D) D'
            have hext := hExt₀ D' hminD'
            linarith
    _ = (ε₁ + ε₂) + probEvent (unifDist σ₁) badZ := by
          unfold expect probEvent
          have h1 : ∀ z : σ₁,
              (unifDist σ₁).p z * ((ε₁ + ε₂) + (if badZ z = true then 1 else 0)) =
                (unifDist σ₁).p z * (ε₁ + ε₂) + (if badZ z = true then (unifDist σ₁).p z else 0) :=
            fun z => by split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, (unifDist σ₁).sum_one, one_mul]
    _ ≤ ε₁ + ε₂ + ((n : ℚ) * ρ ^ L + γ) / ε₁ := add_le_add le_rfl hbad

end SampleThenExtract

end PNP.Vadhan04SampleThenExtractCore
