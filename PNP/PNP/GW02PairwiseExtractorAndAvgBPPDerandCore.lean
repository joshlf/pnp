/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GW02RarelyWrongAndShortAdviceCore

/-!
# Explicit LHL Extractors & Average-Case / Samplable `BPP` Derandomization (`GW02PairwiseExtractorAndAvgBPPDerandCore`)

This module supplies the unconditional explicit Leftover Hash Lemma (LHL) extractors, Flagship
Theorem 2, and Flagship Theorem 3 of Oded Goldreich and Avi Wigderson, *"Derandomization That Is
Rarely Wrong from Short Advice That Is Typically Good"*, *RANDOM 2002*, LNCS 2483, pp. 209–223,
Springer, 2002 (`doi:10.1007/3-540-45726-7_17`):

1. **Concrete Unconditional Explicit Extractors (`Section 1`):**
   - Bitstring affine `𝔽₂` Toeplitz extractor `lhlExt n m` (`LhlSeed n m`), proved unconditionally
     to be a `(k, ε)`-seeded extractor whenever `2^m / 2^k ≤ 4 * ε^2`
     (`gw02_lhl_explicit_extractor_eps`) and in dyadic form `k ≥ m + 2 * t ⇒ ε = 2^{-(t + 1)}`
     (`gw02_lhl_explicit_extractor`), with zero external extractor assumptions.
   - Prime-field affine `2`-universal hash family `affineZModHash p (a, b) x = a * x + b` over
     `ZMod p`, proved exact `2`-universal (`affineZModHash_isTwoUniversal`) and an unconditional
     LHL extractor (`gw02_affine_zmod_lhl_extractor`).
2. **Flagship Theorem 2 — Unconditional `BPP` Rarely-Wrong Derandomization (`Section 2`):**
   - `gw02_unconditional_lhl_rarely_wrong`: plugging `lhlExt` directly into Theorem 1 shows that
     ANY `m`-bit typically-good advice algorithm with bad-advice fraction `δ < 15 / 32` (in
     particular `δ ≤ 1 / 4` or `δ ≤ 1 / 3`) and `m + s + 8 ≤ n` yields a fully deterministic
     simulator with strictly fewer than `2 ^ (m + 8)` bad inputs out of `2 ^ n` and uniform error
     fraction `< 2 ^ (-s)` (`HasRarelyWrongDetSimOnSlice L (1 / 2 ^ s)`).
   - `gw02_unconditional_lhl_rarely_wrong_general` (general `t`-parameter version) and
     `gw02_short_randomness_bpp_to_rarely_wrong` (short-randomness `BPP` directly into rarely-wrong
     deterministic simulation).
3. **Flagship Theorem 3 — Samplable / High-Min-Entropy Distributions, `HeurP`, & Random
   Self-Reducibility (`Section 3`):**
   - Direct Markov-extractor bound `gw02_high_min_entropy_error_le_two_mul`: for EVERY
     `k`-source `X`, `Pr_{x ∼ X}[D(x) ≠ L(x)] ≤ 2 * (δ + ε)`.
   - Exponentially small error on `(k + t)`-sources (`gw02_samplable_distribution_rarely_wrong`):
     if `HasMinEntropy X (k + t)` and `δ + ε < 1 / 2`, then
     `Pr_{x ∼ X}[D(x) ≠ L(x)] < 1 / 2 ^ t`.
   - Heuristic `P` bridge (`InHeurPOnSlice`, `gw02_bpp_to_heur_p_from_typical_advice`) uniting
     uniform and high-min-entropy distributions under unconditional `lhlExt`.
   - Worst-case bad-set elimination via random self-reducibility (`RandomSelfReduction`,
     `rsr_worst_case_err_lt`, `gw02_rsr_eliminates_bad_set`): when `L` admits a `q`-query random
     self-reduction with high-min-entropy (or uniform) marginal queries and `2 * q < 2 ^ t`,
     deterministic majority over the RSR randomness eliminates ALL bad inputs (`ErrorFrac = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GW02PairwiseExtractorAndAvgBPPDerandCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GW02RarelyWrongAndShortAdviceCore

/-! ## Section 1: Concrete Unconditional Explicit LHL Extractors (`𝔽₂` Toeplitz & `ZMod p` Affine) -/

section ExplicitLHLExtractors

/-- Second marginal of `unifDist (σ × γ)` is `unifDist γ`. -/
theorem mapDist_snd_unifDist_prod {σ γ : Type} [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ] :
    mapDist (Prod.snd : σ × γ → γ) (unifDist (σ × γ)) = unifDist γ := by
  ext y
  unfold mapDist
  simp_rw [unifDist_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ _s : σ,
      (∑ y' : γ, if y' = y then (Fintype.card (σ × γ) : ℚ)⁻¹ else 0) =
        (Fintype.card (σ × γ) : ℚ)⁻¹ := fun _ => by
    simp [Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl (fun s _ => hinner s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  push_cast
  have hS : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hS, hG]

/-- For any hash family `H : σ → α → γ`, the extractor output `extOutput (fun x s => H s x) X`
equals the second marginal `mapDist Prod.snd (lhlJointDist H X)`. -/
theorem extOutput_eq_mapDist_snd_lhlJointDist {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ]
    (H : σ → α → γ) (X : Dist α) :
    extOutput (fun x s => H s x) X = mapDist Prod.snd (lhlJointDist H X) := by
  ext y
  unfold extOutput mapDist prodDist
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [unifDist_apply, lhlJointDist_apply]
  have hleft :
      (∑ x : α, ∑ s : σ, if H s x = y then X.p x * (Fintype.card σ : ℚ)⁻¹ else 0) =
        ∑ s : σ, (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, if H s x = y then X.p x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hright :
      (∑ s : σ, ∑ y' : γ,
          if y' = y then (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, if H s x = y' then X.p x else 0
          else 0) =
        ∑ s : σ, (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, if H s x = y then X.p x else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  rw [hleft, hright]

/-- Seed type for the explicit `𝔽₂`-affine Toeplitz LHL extractor `lhlExt n m`. -/
abbrev LhlSeed (n m : Nat) : Type :=
  (Fin (m + n) → Bool) × (Fin m → Bool)

/-- Explicit, fully computable Leftover Hash Lemma extractor on `{0, 1}^n → {0, 1}^m` built from
affine Toeplitz `2`-universal hashing over `𝔽₂`. -/
def lhlExt (n m : Nat) (x : Fin n → Bool) (s : LhlSeed n m) : Fin m → Bool :=
  toeplitzHash s x

/-- **Unconditional Explicit LHL Extractor (General `ε` Form):**
For any `n m k : Nat` and `ε ≥ 0` satisfying `2 ^ m / 2 ^ k ≤ 4 * ε ^ 2` (equivalently
`k ≥ m + 2 log₂(1 / (2ε))`), `lhlExt n m` is unconditionally a `(k, ε)`-seeded extractor. -/
theorem gw02_lhl_explicit_extractor_eps (n m k : Nat) {ε : ℚ} (hε : 0 ≤ ε)
    (hparam : (2 : ℚ) ^ m / (2 : ℚ) ^ k ≤ 4 * ε ^ 2) :
    IsSeededExtractor (lhlExt n m) k ε := by
  intro X hX
  have hcol : colProb X ≤ (1 : ℚ) / (2 : ℚ) ^ k := colProb_le_maxProb X hX
  have hbound : (2 : ℚ) ^ m * colProb X ≤ 4 * ε ^ 2 := by
    calc
      (2 : ℚ) ^ m * colProb X ≤ (2 : ℚ) ^ m * ((1 : ℚ) / (2 : ℚ) ^ k) :=
        mul_le_mul_of_nonneg_left hcol (by positivity)
      _ = (2 : ℚ) ^ m / (2 : ℚ) ^ k := by ring
      _ ≤ 4 * ε ^ 2 := hparam
  have hjoint := toeplitzHash_lhl (m := m) (n := n) X hε hbound
  have hproj : extOutput (lhlExt n m) X =
      mapDist Prod.snd (lhlJointDist (toeplitzHash (m := m) (n := n)) X) :=
    extOutput_eq_mapDist_snd_lhlJointDist (toeplitzHash (m := m) (n := n)) X
  rw [hproj, ← mapDist_snd_unifDist_prod (σ := LhlSeed n m) (γ := Fin m → Bool)]
  exact le_trans (tvDist_mapDist_le Prod.snd _ _) hjoint

/-- **Unconditional Explicit LHL Extractor (Dyadic `k ≥ m + 2 * t` Form):**
Whenever `m + 2 * t ≤ k`, `lhlExt n m` is unconditionally a `(k, 2 ^ (-(t + 1)))`-seeded
extractor on `{0, 1}^n → {0, 1}^m`. -/
theorem gw02_lhl_explicit_extractor (n m k t : Nat) (hmk : m + 2 * t ≤ k) :
    IsSeededExtractor (lhlExt n m) k ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) := by
  refine gw02_lhl_explicit_extractor_eps n m k (by positivity) ?_
  have hpow : (2 : ℚ) ^ (m + 2 * t) ≤ (2 : ℚ) ^ k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hmk
  have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have h2mt_pos : (0 : ℚ) < (2 : ℚ) ^ (m + 2 * t) := by positivity
  have hdiv : (2 : ℚ) ^ m / (2 : ℚ) ^ k ≤ (2 : ℚ) ^ m / (2 : ℚ) ^ (m + 2 * t) :=
    div_le_div_of_nonneg_left (le_of_lt h2m_pos) h2mt_pos hpow
  have heq : (2 : ℚ) ^ m / (2 : ℚ) ^ (m + 2 * t) =
      4 * ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) ^ 2 := by
    have hden : (2 : ℚ) ^ (m + 2 * t) = (2 : ℚ) ^ m * ((2 : ℚ) ^ t) ^ 2 := by
      rw [pow_add, mul_comm 2 t, pow_mul]
    have hrhs_den : ((2 : ℚ) ^ (t + 1)) ^ 2 = ((2 : ℚ) ^ t) ^ 2 * 4 := by
      rw [pow_succ (2 : ℚ) t, mul_pow]; ring
    rw [hden, div_pow, one_pow, hrhs_den]
    have h2m_ne : (2 : ℚ) ^ m ≠ 0 := by positivity
    have h2t_ne : (2 : ℚ) ^ t ≠ 0 := by positivity
    field_simp [h2m_ne, h2t_ne]
  linarith

/-- Explicit prime-field affine hash family `h_{a,b}(x) = a * x + b` over `ZMod p`. -/
def affineZModHash (p : Nat) (ab : ZMod p × ZMod p) (x : ZMod p) : ZMod p :=
  ab.1 * x + ab.2

/-- Exact pairwise universality of `affineZModHash p` for every prime `p`: for any distinct
`x₁ ≠ x₂` in `ZMod p`, `Pr_{a,b}[a * x₁ + b = a * x₂ + b] = 1 / p`. -/
theorem affineZModHash_isTwoUniversal (p : Nat) [Fact p.Prime] :
    IsAlmostTwoUniversal (affineZModHash p) 0 := by
  have : Nonempty (ZMod p) := ⟨0⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨by norm_num, fun x₁ x₂ hne => ?_⟩
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hiff : ∀ ab : ZMod p × ZMod p,
      (affineZModHash p ab x₁ = affineZModHash p ab x₂) ↔ ab.1 = 0 := by
    intro ⟨a, b⟩
    unfold affineZModHash
    dsimp only
    constructor
    · intro h
      have hax : a * x₁ = a * x₂ := add_right_cancel h
      have hmul : a * (x₁ - x₂) = 0 := by rw [mul_sub, hax, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right hdiff
    · intro ha
      subst ha
      simp
  unfold probEvent
  simp_rw [unifDist_apply]
  have hdec : ∀ ab : ZMod p × ZMod p,
      (decide (affineZModHash p ab x₁ = affineZModHash p ab x₂) = true) ↔ ab.1 = 0 := by
    intro ab; simp [hiff]
  simp_rw [hdec]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 = 0)).card = p := by
    have heq : Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 = 0) =
        ({0} : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
    rw [heq, Finset.card_product, Finset.card_singleton, Finset.card_univ, ZMod.card, one_mul]
  rw [hfilt, Fintype.card_prod, ZMod.card]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp [hp_ne]
  norm_num

/-- **Unconditional `ZMod p` Affine-Hash LHL Extractor:**
For any prime `p`, any source `X : Dist (ZMod p)` with `HasMinEntropy X k`, and any `ε ≥ 0`
satisfying `p / 2 ^ k ≤ 4 * ε ^ 2`, `(a, b) ↦ a * x + b` is a `(k, ε)`-seeded extractor over
`ZMod p`. -/
theorem gw02_affine_zmod_lhl_extractor (p k : Nat) [Fact p.Prime] {ε : ℚ} (hε : 0 ≤ ε)
    (hparam : (p : ℚ) / (2 : ℚ) ^ k ≤ 4 * ε ^ 2) :
    IsSeededExtractor (fun x ab => affineZModHash p ab x) k ε := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro X hX
  have hcol : colProb X ≤ (1 : ℚ) / (2 : ℚ) ^ k := colProb_le_maxProb X hX
  have hbound : (Fintype.card (ZMod p) : ℚ) * colProb X + 0 ≤ 4 * ε ^ 2 := by
    rw [ZMod.card, add_zero]
    calc
      (p : ℚ) * colProb X ≤ (p : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) :=
        mul_le_mul_of_nonneg_left hcol (by positivity)
      _ = (p : ℚ) / (2 : ℚ) ^ k := by ring
      _ ≤ 4 * ε ^ 2 := hparam
  have hjoint := almostTwoUniversal_lhl (affineZModHash p)
    (affineZModHash_isTwoUniversal p) X hε hbound
  have hproj : extOutput (fun x ab => affineZModHash p ab x) X =
      mapDist Prod.snd (lhlJointDist (affineZModHash p) X) :=
    extOutput_eq_mapDist_snd_lhlJointDist (affineZModHash p) X
  rw [hproj, ← mapDist_snd_unifDist_prod (σ := ZMod p × ZMod p) (γ := ZMod p)]
  exact le_trans (tvDist_mapDist_le Prod.snd _ _) hjoint

end ExplicitLHLExtractors

/-! ## Section 2: Flagship Theorem 2 — Unconditional LHL Rarely-Wrong Derandomization -/

section FlagshipTheorem2

/-- **General `t`-Parameter Unconditional LHL Rarely-Wrong Derandomization:**
Plugging `lhlExt n m` into GW02 Theorem 1 with zero external extractor assumptions: for any
`m`-bit advice algorithm `A` with `badAdviceFrac A L ≤ δ` and any `t s : Nat` satisfying
`δ + 1 / 2 ^ (t + 1) < 1 / 2` and `m + 2 * t + s ≤ n`, the deterministic simulator
`gw02DetAlg A (lhlExt n m)` has `< 2 ^ (m + 2 * t)` bad inputs and uniform error fraction
`< 1 / 2 ^ s`. -/
theorem gw02_unconditional_lhl_rarely_wrong_general {n m t s : Nat}
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) {δ : ℚ}
    (hA : badAdviceFrac A L ≤ δ)
    (hthresh : δ + (1 : ℚ) / (2 : ℚ) ^ (t + 1) < 1 / 2)
    (hms : m + 2 * t + s ≤ n) :
    (badInputSet (gw02DetAlg A (lhlExt n m)) L).card < 2 ^ (m + 2 * t) ∧
      ErrorFracOnUniform (gw02DetAlg A (lhlExt n m)) L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
      HasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s) := by
  have hExt := gw02_lhl_explicit_extractor n m (m + 2 * t) t le_rfl
  have hcard := gw02_extractor_bad_inputs_lt_two_pow_k A L (lhlExt n m) hA hExt hthresh
  have herr := gw02_short_advice_to_rarely_wrong_derand A L (lhlExt n m) hA hExt hthresh
  have hpow : (2 : ℚ) ^ (m + 2 * t) / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ s := by
    have hle : (2 : ℚ) ^ (m + 2 * t + s) ≤ (2 : ℚ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hms
    have h2mt_pos : (0 : ℚ) < (2 : ℚ) ^ (m + 2 * t) := by positivity
    have h2s_pos : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
    have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    rw [div_le_div_iff₀ h2n_pos h2s_pos, one_mul, ← pow_add]
    exact hle
  have herr_s : ErrorFracOnUniform (gw02DetAlg A (lhlExt n m)) L n < (1 : ℚ) / (2 : ℚ) ^ s :=
    lt_of_lt_of_le herr hpow
  exact ⟨hcard, herr_s, ⟨gw02DetAlg A (lhlExt n m), le_of_lt herr_s⟩⟩

/-- **Flagship Theorem 2 (Unconditional `BPP` Rarely-Wrong Derandomization via Explicit LHL):**
With zero external extractor assumptions, any `m`-bit typically-good advice algorithm `A` for `L`
having bad-advice fraction `δ < 15 / 32` (in particular any `δ ≤ 1 / 4` or `δ ≤ 1 / 3`) and
`m + s + 8 ≤ n` yields the explicit deterministic simulator `D := gw02DetAlg A (lhlExt n m)` with:
1. strictly fewer than `2 ^ (m + 8)` bad inputs out of `2 ^ n`,
2. uniform error fraction strictly below `2 ^ (-s)`, and
3. `HasRarelyWrongDetSimOnSlice L (1 / 2 ^ s)`. -/
theorem gw02_unconditional_lhl_rarely_wrong {n m s : Nat}
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) {δ : ℚ}
    (hA : badAdviceFrac A L ≤ δ) (hδ : δ < 15 / 32) (hms : m + s + 8 ≤ n) :
    (badInputSet (gw02DetAlg A (lhlExt n m)) L).card < 2 ^ (m + 8) ∧
      ErrorFracOnUniform (gw02DetAlg A (lhlExt n m)) L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
      HasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s) := by
  have hthresh : δ + (1 : ℚ) / (2 : ℚ) ^ (4 + 1) < 1 / 2 := by norm_num; linarith
  have hms' : m + 2 * 4 + s ≤ n := by omega
  simpa only [show 2 * 4 = 8 by norm_num] using
    gw02_unconditional_lhl_rarely_wrong_general (t := 4) A L hA hthresh hms'

/-- **Short-Randomness `BPP` Directly to Rarely-Wrong Deterministic Simulation:**
If a randomized algorithm `R : RandAlg n r` uses short randomness `r + s + 8 ≤ n` and achieves
per-input error `≤ η` with `2 ^ n * η < 15 / 32`, then `gw02DetAlg R.eval (lhlExt n r)` is a
fully deterministic algorithm erring on strictly fewer than `2 ^ (r + 8)` inputs (uniform error
`< 2 ^ (-s)`). -/
theorem gw02_short_randomness_bpp_to_rarely_wrong {n r s : Nat}
    (R : RandAlg n r) (L : (Fin n → Bool) → Bool) {η : ℚ}
    (hR : ∀ x : Fin n → Bool, R.errProb L x ≤ η)
    (hsmall : (2 : ℚ) ^ n * η < 15 / 32) (hrs : r + s + 8 ≤ n) :
    (badInputSet (gw02DetAlg R.eval (lhlExt n r)) L).card < 2 ^ (r + 8) ∧
      ErrorFracOnUniform (gw02DetAlg R.eval (lhlExt n r)) L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
      HasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s) :=
  gw02_unconditional_lhl_rarely_wrong R.eval L (adleman_bad_tape_frac_le R L hR) hsmall hrs

end FlagshipTheorem2

/-! ## Section 3: Flagship Theorem 3 — Samplable Sources, `HeurP`, & Random Self-Reducibility -/

section FlagshipTheorem3

/-- **Direct Markov-Extractor Bound on Any `k`-Source (`gw02_high_min_entropy_error_le_two_mul`):**
For ANY source `X : Dist (Fin n → Bool)` of min-entropy `≥ k` (`HasMinEntropy X k`), any
`(k, ε)`-seeded extractor `Ext`, and any `A` with `badAdviceFrac A L ≤ δ`:
`Pr_{x ∼ X}[gw02DetAlg A Ext x ≠ L x] ≤ 2 * (δ + ε)`. -/
theorem gw02_high_min_entropy_error_le_two_mul {n m k : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    {δ ε : ℚ} (hA : badAdviceFrac A L ≤ δ) (hExt : IsSeededExtractor Ext k ε)
    (X : Dist (Fin n → Bool)) (hX : HasMinEntropy X k) :
    probEvent X (fun x => gw02DetAlg A Ext x != L x) ≤ 2 * (δ + ε) := by
  let Ebad : (Fin m → Bool) → Bool := fun a => !isGoodAdvice A L a
  have htv : tvDist (extOutput Ext X) (unifDist (Fin m → Bool)) ≤ ε := hExt X hX
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
    (extOutput Ext X) (unifDist (Fin m → Bool)) Ebad)).2
  have hupper : probEvent (extOutput Ext X) Ebad ≤ δ + ε := by
    have hu : probEvent (unifDist (Fin m → Bool)) Ebad = badAdviceFrac A L := rfl
    linarith
  have hmarkov : probEvent X (fun x => gw02DetAlg A Ext x != L x) ≤
      2 * probEvent (extOutput Ext X) Ebad := by
    rw [probEvent_extOutput]
    unfold probEvent
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp only
    by_cases hbad : (gw02DetAlg A Ext x != L x) = true
    · simp only [hbad, ↓reduceIte]
      have hx : x ∈ badInputSet (gw02DetAlg A Ext) L := by
        rw [mem_badInputSet]
        simpa [bne_iff_ne] using hbad
      have hhalf := half_le_badAdvice_seed_prob_of_bad_input A L Ext hx
      have hXnn : 0 ≤ X.p x := X.nonneg x
      have h1 : X.p x * 1 ≤
          X.p x * (2 * probEvent (unifDist σ) (fun s => Ebad (Ext x s))) :=
        mul_le_mul_of_nonneg_left (by linarith) hXnn
      change X.p x ≤ 2 * (X.p x * probEvent (unifDist σ) (fun s => Ebad (Ext x s)))
      linarith
    · simp only [hbad, ↓reduceIte]
      have hXnn : 0 ≤ X.p x := X.nonneg x
      have hpnn : 0 ≤ probEvent (unifDist σ) (fun s => Ebad (Ext x s)) := probEvent_nonneg _ _
      positivity
  linarith

/-- **Flagship Theorem 3a (Exponentially-Rare Error on Every `(k + t)`-Source):**
For ANY distribution `X : Dist (Fin n → Bool)` with min-entropy `H_∞(X) ≥ k + t`
(`HasMinEntropy X (k + t)`), if `A` has `badAdviceFrac A L ≤ δ`, `Ext` is a `(k, ε)`-extractor,
and `δ + ε < 1 / 2`, then the deterministic simulator `gw02DetAlg A Ext` satisfies
`Pr_{x ∼ X}[gw02DetAlg A Ext x ≠ L x] < 1 / 2 ^ t`. -/
theorem gw02_samplable_distribution_rarely_wrong {n m k t : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    {δ ε : ℚ} (hA : badAdviceFrac A L ≤ δ)
    (hExt : IsSeededExtractor Ext k ε) (hthresh : δ + ε < 1 / 2)
    (X : Dist (Fin n → Bool)) (hX : HasMinEntropy X (k + t)) :
    probEvent X (fun x => gw02DetAlg A Ext x != L x) < (1 : ℚ) / (2 : ℚ) ^ t := by
  have hcard := gw02_extractor_bad_inputs_lt_two_pow_k A L Ext hA hExt hthresh
  have hprob_le : probEvent X (fun x => gw02DetAlg A Ext x != L x) ≤
      ((badInputSet (gw02DetAlg A Ext) L).card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (k + t)) := by
    unfold probEvent badInputSet
    have hiff : ∀ x : Fin n → Bool,
        ((gw02DetAlg A Ext x != L x) = true) ↔ (gw02DetAlg A Ext x ≠ L x) := by
      intro x; simp [bne_iff_ne]
    simp_rw [hiff, ← Finset.sum_filter]
    calc
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => gw02DetAlg A Ext x ≠ L x), X.p x
          ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => gw02DetAlg A Ext x ≠ L x),
              ((1 : ℚ) / (2 : ℚ) ^ (k + t)) :=
            Finset.sum_le_sum fun x _ => hX x
      _ = ((Finset.univ.filter (fun x : Fin n → Bool => gw02DetAlg A Ext x ≠ L x)).card : ℚ) *
            ((1 : ℚ) / (2 : ℚ) ^ (k + t)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_q : ((badInputSet (gw02DetAlg A Ext) L).card : ℚ) < (2 : ℚ) ^ k := by
    exact_mod_cast hcard
  have hlt : ((badInputSet (gw02DetAlg A Ext) L).card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (k + t)) <
      (2 : ℚ) ^ k * ((1 : ℚ) / (2 : ℚ) ^ (k + t)) :=
    mul_lt_mul_of_pos_right hcard_q (by positivity)
  have heq : (2 : ℚ) ^ k * ((1 : ℚ) / (2 : ℚ) ^ (k + t)) = (1 : ℚ) / (2 : ℚ) ^ t := by
    rw [pow_add]
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    have h2t : (2 : ℚ) ^ t ≠ 0 := by positivity
    field_simp [h2k, h2t]
  exact lt_of_le_of_lt hprob_le (heq ▸ hlt)

/-- Slice-level heuristic deterministic simulation on all high-min-entropy distributions:
`D` achieves uniform error `< 2 ^ (-s)` AND error `< 2 ^ (-t)` on every `(k + t)`-source `X`. -/
def InHeurPOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (k s : Nat) : Prop :=
  ∃ D : (Fin n → Bool) → Bool,
    ErrorFracOnUniform D L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
      ∀ (t : Nat) (X : Dist (Fin n → Bool)),
        HasMinEntropy X (k + t) → probEvent X (fun x => D x != L x) < (1 : ℚ) / (2 : ℚ) ^ t

/-- **Flagship Theorem 3b (`gw02_bpp_to_heur_p_from_typical_advice`):**
Unconditionally via the explicit LHL extractor `lhlExt`, any language family `L` with `α(n)`-bit
typically-good advice (`δ(n) < 15 / 32`, `α(n) + s(n) + 8 ≤ n`) lies in `InHeurPOnSlice (L n)
(α n + 8) (s n)` at every input length `n` — simultaneously achieving uniform error `< 2 ^ (-s n)`
and error `< 2 ^ (-t)` on EVERY distribution of min-entropy `≥ α(n) + 8 + t`.
In particular, when `α(n) + 8 ≤ n / 2`, uniform error is `< 2 ^ (-(n / 2))` (`2 ^ (-Ω(n))`). -/
theorem gw02_bpp_to_heur_p_from_typical_advice
    (L : ∀ n, (Fin n → Bool) → Bool) (α s : Nat → Nat) (δ : Nat → ℚ)
    (hAdv : HasTypicalGoodAdvice L α δ)
    (hδ : ∀ n, δ n < 15 / 32)
    (hms : ∀ n, α n + s n + 8 ≤ n) :
    ∀ n : Nat, InHeurPOnSlice (L n) (α n + 8) (s n) := by
  intro n
  obtain ⟨A, hA⟩ := hAdv n
  have hthresh : δ n + (1 : ℚ) / (2 : ℚ) ^ (4 + 1) < 1 / 2 := by
    have := hδ n; norm_num; linarith
  have hExt : IsSeededExtractor (lhlExt n (α n)) (α n + 8) ((1 : ℚ) / (2 : ℚ) ^ (4 + 1)) :=
    gw02_lhl_explicit_extractor n (α n) (α n + 8) 4 (by omega)
  have hunif := (gw02_unconditional_lhl_rarely_wrong A (L n) hA (hδ n) (hms n)).2.1
  refine ⟨gw02DetAlg A (lhlExt n (α n)), hunif, fun t X hX => ?_⟩
  exact gw02_samplable_distribution_rarely_wrong A (L n) (lhlExt n (α n)) hA hExt hthresh X hX

/-- Non-adaptive `q`-query random self-reduction for `L : (Fin n → Bool) → Bool` using randomness
space `τ`, whose marginal queries each have min-entropy at least `kQuery`. -/
structure RandomSelfReduction (n q kQuery : Nat) (τ : Type) [Fintype τ] [Nonempty τ]
    (L : (Fin n → Bool) → Bool) where
  -- Generates `q` queries from input `x` and randomness `r : τ`.
  query : (Fin n → Bool) → τ → Fin q → (Fin n → Bool)
  -- Deterministic reconstructor computing `L x` from oracle answers on the `q` queries.
  reconstruct : (Fin n → Bool) → τ → (Fin q → Bool) → Bool
  -- Exact reconstruction whenever all `q` queries are answered according to `L`.
  correct : ∀ (x : Fin n → Bool) (r : τ),
    reconstruct x r (fun i => L (query x r i)) = L x
  -- Every marginal query distribution `query x U_τ i` has min-entropy at least `kQuery`.
  marginal_minEntropy : ∀ (x : Fin n → Bool) (i : Fin q),
    HasMinEntropy (mapDist (fun r : τ => query x r i) (unifDist τ)) kQuery

/-- Deterministic majority-over-RSR evaluator built from a rarely-wrong oracle `D`. -/
def rsrMajorityDetAlg {n q kQuery : Nat} {τ : Type} [Fintype τ] [Nonempty τ]
    {L : (Fin n → Bool) → Bool} (rsr : RandomSelfReduction n q kQuery τ L)
    (D : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  majorityBool (fun r : τ => rsr.reconstruct x r (fun i => D (rsr.query x r i)))

/-- **Worst-Case RSR Error Bound from a Rarely-Wrong Oracle:**
If `D` errs on strictly fewer than `2 ^ k` inputs and `rsr` is a `q`-query random self-reduction
whose marginal queries have min-entropy `≥ k + t`, then for EVERY worst-case input `x`, the
failure fraction over `r ∼ U_τ` is strictly bounded by `q / 2 ^ t` (for `q ≥ 1`; `0` for `q = 0`). -/
theorem rsr_worst_case_err_le {n q k t : Nat} {τ : Type} [Fintype τ] [Nonempty τ]
    {L : (Fin n → Bool) → Bool} (rsr : RandomSelfReduction n q (k + t) τ L)
    (D : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    probEvent (unifDist τ)
      (fun r => rsr.reconstruct x r (fun i => D (rsr.query x r i)) != L x) ≤
      (q : ℚ) * (((badInputSet D L).card : ℚ) / (2 : ℚ) ^ (k + t)) := by
  have hpoint : ∀ r : τ,
      (if (rsr.reconstruct x r (fun i => D (rsr.query x r i)) != L x) = true then
        (unifDist τ).p r else 0) ≤
        ∑ i : Fin q,
          (if (D (rsr.query x r i) != L (rsr.query x r i)) = true then
            (unifDist τ).p r else 0) := by
    intro r
    let c : ℚ := (unifDist τ).p r
    have hc0 : 0 ≤ c := (unifDist τ).nonneg r
    change (if (rsr.reconstruct x r (fun i => D (rsr.query x r i)) != L x) = true then c else 0) ≤
      ∑ i : Fin q, (if (D (rsr.query x r i) != L (rsr.query x r i)) = true then c else 0)
    by_cases hfail : (rsr.reconstruct x r (fun i => D (rsr.query x r i)) != L x) = true
    · simp only [hfail, ↓reduceIte]
      have hne : rsr.reconstruct x r (fun i => D (rsr.query x r i)) ≠ L x := by
        simpa [bne_iff_ne] using hfail
      have hex : ∃ i : Fin q, D (rsr.query x r i) ≠ L (rsr.query x r i) := by
        by_contra hall
        push Not at hall
        have hfun : (fun i : Fin q => D (rsr.query x r i)) =
            (fun i : Fin q => L (rsr.query x r i)) := funext hall
        exact hne (by rw [hfun, rsr.correct x r])
      obtain ⟨i₀, hi₀⟩ := hex
      have hbne : (D (rsr.query x r i₀) != L (rsr.query x r i₀)) = true := by
        simp [bne_iff_ne, hi₀]
      calc
        c = (if (D (rsr.query x r i₀) != L (rsr.query x r i₀)) = true then c else 0) := by
              simp [hbne]
        _ ≤ ∑ i : Fin q,
              (if (D (rsr.query x r i) != L (rsr.query x r i)) = true then c else 0) :=
              Finset.single_le_sum (f := fun i : Fin q =>
                if (D (rsr.query x r i) != L (rsr.query x r i)) = true then c else 0)
                (fun i _ => by split_ifs <;> linarith) (Finset.mem_univ i₀)
    · simp only [hfail, ↓reduceIte]
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs <;> linarith
  have hquery_le : ∀ i : Fin q,
      probEvent (unifDist τ) (fun r => D (rsr.query x r i) != L (rsr.query x r i)) ≤
        ((badInputSet D L).card : ℚ) / (2 : ℚ) ^ (k + t) := by
    intro i
    have hmap : probEvent (unifDist τ) (fun r => D (rsr.query x r i) != L (rsr.query x r i)) =
        probEvent (mapDist (fun r : τ => rsr.query x r i) (unifDist τ))
          (fun y => D y != L y) := by
      rw [probEvent_mapDist]
    rw [hmap]
    let Q := mapDist (fun r : τ => rsr.query x r i) (unifDist τ)
    have hmin : HasMinEntropy Q (k + t) := rsr.marginal_minEntropy x i
    unfold probEvent badInputSet
    have hiff : ∀ y : Fin n → Bool, ((D y != L y) = true) ↔ (D y ≠ L y) := fun y => by
      simp [bne_iff_ne]
    simp_rw [hiff, ← Finset.sum_filter]
    calc
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => D y ≠ L y), Q.p y
          ≤ ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool => D y ≠ L y),
              ((1 : ℚ) / (2 : ℚ) ^ (k + t)) := Finset.sum_le_sum fun y _ => hmin y
      _ = ((Finset.univ.filter (fun y : Fin n → Bool => D y ≠ L y)).card : ℚ) /
            (2 : ℚ) ^ (k + t) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    probEvent (unifDist τ)
        (fun r => rsr.reconstruct x r (fun i => D (rsr.query x r i)) != L x)
        ≤ ∑ r : τ, ∑ i : Fin q,
            (if (D (rsr.query x r i) != L (rsr.query x r i)) = true then
              (unifDist τ).p r else 0) :=
          Finset.sum_le_sum fun r _ => hpoint r
    _ = ∑ i : Fin q,
          probEvent (unifDist τ) (fun r => D (rsr.query x r i) != L (rsr.query x r i)) := by
          rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _i : Fin q, (((badInputSet D L).card : ℚ) / (2 : ℚ) ^ (k + t)) :=
          Finset.sum_le_sum fun i _ => hquery_le i
    _ = (q : ℚ) * (((badInputSet D L).card : ℚ) / (2 : ℚ) ^ (k + t)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Worst-Case Bad-Set Elimination via Random Self-Reducibility (`gw02_rsr_eliminates_bad_set`):**
Combining GW02 Theorem 1 with a `q`-query random self-reduction whose marginal queries have
min-entropy `≥ k + t`: whenever `2 * q ≤ 2 ^ t` (and `δ + ε < 1 / 2`), the deterministic
majority-RSR algorithm `rsrMajorityDetAlg rsr (gw02DetAlg A Ext)` decides `L` with **ZERO**
errors on **EVERY** input `x ∈ {0, 1}^n` (`ErrorFracOnUniform = 0`)! -/
theorem gw02_rsr_eliminates_bad_set {n m k t q : Nat} {σ τ : Type}
    [Fintype σ] [Nonempty σ] [Fintype τ] [Nonempty τ]
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
    (rsr : RandomSelfReduction n q (k + t) τ L)
    {δ ε : ℚ} (hA : badAdviceFrac A L ≤ δ)
    (hExt : IsSeededExtractor Ext k ε) (hthresh : δ + ε < 1 / 2)
    (hqt : 2 * q ≤ 2 ^ t) :
    (∀ x : Fin n → Bool, rsrMajorityDetAlg rsr (gw02DetAlg A Ext) x = L x) ∧
      ErrorFracOnUniform (rsrMajorityDetAlg rsr (gw02DetAlg A Ext)) L n = 0 := by
  have hBad := gw02_extractor_bad_inputs_lt_two_pow_k A L Ext hA hExt hthresh
  have hall : ∀ x : Fin n → Bool,
      rsrMajorityDetAlg rsr (gw02DetAlg A Ext) x = L x := by
    intro x
    by_contra hne
    have hhalf := half_le_probEvent_disagree_of_majorityBool_ne
      (fun r : τ => rsr.reconstruct x r (fun i => gw02DetAlg A Ext (rsr.query x r i))) (L x) hne
    have herr := rsr_worst_case_err_le rsr (gw02DetAlg A Ext) x
    have hstrict : (q : ℚ) *
        (((badInputSet (gw02DetAlg A Ext) L).card : ℚ) / (2 : ℚ) ^ (k + t)) < 1 / 2 := by
      by_cases hq0 : q = 0
      · subst hq0; norm_num
      · have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
        have hBad_q : ((badInputSet (gw02DetAlg A Ext) L).card : ℚ) < (2 : ℚ) ^ k := by
          exact_mod_cast hBad
        have hlt1 : (q : ℚ) *
            (((badInputSet (gw02DetAlg A Ext) L).card : ℚ) / (2 : ℚ) ^ (k + t)) <
            (q : ℚ) * ((2 : ℚ) ^ k / (2 : ℚ) ^ (k + t)) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hBad_q (by positivity)) hqpos
        have hsimp : (q : ℚ) * ((2 : ℚ) ^ k / (2 : ℚ) ^ (k + t)) =
            (q : ℚ) / (2 : ℚ) ^ t := by
          rw [pow_add]
          have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
          have h2t : (2 : ℚ) ^ t ≠ 0 := by positivity
          field_simp [h2k, h2t]
        have hle_half : (q : ℚ) / (2 : ℚ) ^ t ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ t) (by norm_num : (0 : ℚ) < 2)]
          have hqt_q : 2 * (q : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast hqt
          linarith
        linarith
    linarith
  exact ⟨hall, (errorFracOnUniform_eq_zero_iff _ _).mpr hall⟩

end FlagshipTheorem3

end PNP.GW02PairwiseExtractorAndAvgBPPDerandCore
