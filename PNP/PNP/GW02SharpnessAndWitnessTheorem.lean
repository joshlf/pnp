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
import PNP.GW02PairwiseExtractorAndAvgBPPDerandCore

/-!
# Sharpness Contrasts & Executable Witnesses (`GW02SharpnessAndWitnessTheorem`)

This module proves the exact sharpness boundaries of Goldreich–Wigderson (2002)
(*"Derandomization That Is Rarely Wrong from Short Advice That Is Typically Good"*, *RANDOM 2002*,
LNCS 2483, pp. 209–223, `doi:10.1007/3-540-45726-7_17`) together with four kernel-checked
executable `decide` witnesses:

1. **Sharpness Contrast 1 — Single Good Advice Is Insufficient
   (`gw02_single_good_advice_insufficient`):**
   If only a single advice string `aStar ∈ {0, 1}^m` (`m ≥ 2`) is good, then
   `badAdviceFrac = 1 - 2^{-m} ≥ 3/4` violates `δ + ε < 1/2` for every `ε ≥ 0`, and even a
   perfect `(0, 0)`-extractor causes `gw02DetAlg` to err on ALL `2^n` inputs
   (`ErrorFracOnUniform = 1`).
2. **Sharpness Contrast 2 — Min-Entropy Floor `k > m` Is Necessary
   (`gw02_entropy_below_m_counterexample`, `gw02_seeded_entropy_floor`):**
   No deterministic (seedless) extractor can extract `m` nearly-uniform bits from a flat
   `2^k`-source with `k < m`: its statistical distance to `unifDist (Fin m → Bool)` is at least
   `1 - 2^k / 2^m ≥ 1/2`. The seeded generalization proves
   `1 - (2^k * |σ|) / 2^m ≤ tvDist (extOutput Ext (unifOnSet S hS)) (unifDist (Fin m → Bool))`.
3. **Sharpness Contrast 3 — Exact Tightness of the Majority Threshold `δ + ε < 1 / 2`
   (`gw02_majority_threshold_half_tight`):**
   At the exact boundary `δ = 1 / 2`, `ε = 0` (`δ + ε = 1 / 2`), an explicit `(0, 0)`-extractor
   and `m`-bit (`m ≥ 1`) advice algorithm satisfy `badAdviceFrac = 1 / 2` yet `gw02DetAlg` errs
   on ALL `2^n` inputs (`ErrorFracOnUniform = 1`).
4. **Executable `decide`-Verified Witnesses (`Section 2`):**
   - `gw02_witness_extractor_bad_set_fin4`: concrete `{0, 1}^4` (`Fin 16`) extractor with `k = 2`,
     `δ = 1 / 4`, and exact bad-input count `|Bad| = 3 < 2^2 = 4` (`decide`).
   - `gw02_witness_lhl_zmod5_collision`: exact `ZMod 5` affine-hash pairwise universality (`5`
     collisions per distinct pair) and integer-scaled `L₂` collision sum `= 1500` on `S = {0,1,2}`
     (`decide`).
   - `gw02_witness_single_good_advice_majority_fail`: concrete single-good-advice (`δ = 3 / 4`)
     instance on `{0, 1}^3` (`Fin 8`) with `|Bad| = 8` (`decide`).
   - `gw02_witness_entropy_below_m_stat_dist`: exhaustive `decide` verification over ALL `16`
     functions `Fin 2 → Fin 4` (`k = 1 < m = 2`) that the doubled `L₁` distance to uniform is
     `≥ 4` (`tvDist ≥ 1 / 2`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GW02SharpnessAndWitnessTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GW02RarelyWrongAndShortAdviceCore
open PNP.GW02PairwiseExtractorAndAvgBPPDerandCore

/-! ## Section 1: Exact Sharpness Contrasts -/

section SharpnessContrasts

/-- Trivial perfect `(0, 0)`-seeded extractor `Ext x s := s` that outputs the uniform seed
directly (`σ = Fin m → Bool`). -/
def seedCopyExt (n m : Nat) (_x : Fin n → Bool) (s : Fin m → Bool) : Fin m → Bool := s

/-- `seedCopyExt n m` is a `(0, 0)`-seeded extractor (and hence a `(k, 0)`-extractor for all `k`). -/
theorem seedCopyExt_isSeededExtractor (n m k : Nat) :
    IsSeededExtractor (seedCopyExt n m) k 0 := by
  intro X _
  have heq : extOutput (seedCopyExt n m) X = unifDist (Fin m → Bool) := by
    ext y
    unfold extOutput mapDist prodDist seedCopyExt
    simp_rw [unifDist_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → Bool,
        (∑ s : Fin m → Bool,
          if s = y then X.p x * (Fintype.card (Fin m → Bool) : ℚ)⁻¹ else 0) =
          X.p x * (Fintype.card (Fin m → Bool) : ℚ)⁻¹ := fun x => by
      simp [Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.sum_mul, X.sum_one, one_mul]
  rw [heq, (tvDist_eq_zero_iff _ _).mpr rfl]

/-- Advice algorithm on `{0, 1}^n` with `m`-bit advice that is correct on `aStar` and wrong on
every other advice string `a ≠ aStar`. -/
def singleGoodAdviceAlg {n m : Nat} (L : (Fin n → Bool) → Bool)
    (aStar : Fin m → Bool) : AdviceAlg n m :=
  fun x a => if a = aStar then L x else !L x

/-- Exact bad-advice fraction of `singleGoodAdviceAlg L aStar`: `1 - 1 / 2^m`. -/
theorem badAdviceFrac_singleGoodAdviceAlg {n m : Nat} (L : (Fin n → Bool) → Bool)
    (aStar : Fin m → Bool) :
    badAdviceFrac (singleGoodAdviceAlg L aStar) L = 1 - (1 : ℚ) / (2 : ℚ) ^ m := by
  have hgood_iff : ∀ a : Fin m → Bool,
      isGoodAdvice (singleGoodAdviceAlg L aStar) L a = true ↔ a = aStar := by
    intro a
    rw [isGoodAdvice_eq_true_iff]
    constructor
    · intro hall
      by_contra hne
      have h0 := hall (fun _ => false)
      simp only [singleGoodAdviceAlg, hne, ↓reduceIte] at h0
      cases hL : L (fun _ => false) <;> simp [hL] at h0
    · intro heq x
      subst heq
      simp [singleGoodAdviceAlg]
  unfold badAdviceFrac probEvent
  simp_rw [unifDist_apply]
  have hbad_iff : ∀ a : Fin m → Bool,
      ((!isGoodAdvice (singleGoodAdviceAlg L aStar) L a) = true) ↔ a ≠ aStar := by
    intro a
    cases hg : isGoodAdvice (singleGoodAdviceAlg L aStar) L a with
    | true =>
        have ha : a = aStar := (hgood_iff a).mp hg
        simp [ha]
    | false =>
        have hne : a ≠ aStar := fun ha => by
          have ht := (hgood_iff a).mpr ha
          rw [hg] at ht; cases ht
        simp [hne]
  simp_rw [hbad_iff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter (fun a : Fin m → Bool => a ≠ aStar)).card = 2 ^ m - 1 := by
    have heq : Finset.univ.filter (fun a : Fin m → Bool => a ≠ aStar) =
        Finset.univ.erase aStar := by
      ext a; simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ,
      Fintype.card_pi]
    simp [Fintype.card_bool]
  have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hpos1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [hfilt, hcard, Nat.cast_sub hpos1]
  push_cast
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp [h2m]

/-- **Sharpness Contrast 1 (`gw02_single_good_advice_insufficient`):**
Why "typically good" advice cannot be weakened to worst-case single advice:
for any `L : (Fin n → Bool) → Bool`, `m ≥ 2`, and `aStar : Fin m → Bool`, `singleGoodAdviceAlg`
has an exact universally-good advice string `aStar`, yet:
1. `badAdviceFrac = 1 - 1 / 2^m ≥ 3 / 4` (so `δ + ε ≥ 3 / 4 ≥ 1 / 2` for every `ε ≥ 0`);
2. for ANY map `Ext : (Fin n → Bool) → σ → (Fin m → Bool)` hitting `aStar` on strictly fewer than
   half of seeds `s : σ` for every `x`, `gw02DetAlg` errs on ALL `2^n` inputs (`ErrorFrac = 1`);
3. in particular, even with the perfect `(0, 0)`-extractor `seedCopyExt n m`, `gw02DetAlg` errs
   on EVERY `x ∈ {0, 1}^n` (`ErrorFracOnUniform = 1`). -/
theorem gw02_single_good_advice_insufficient {n m : Nat} (hm : 2 ≤ m)
    (L : (Fin n → Bool) → Bool) (aStar : Fin m → Bool) :
    (∀ x : Fin n → Bool, singleGoodAdviceAlg L aStar x aStar = L x) ∧
    badAdviceFrac (singleGoodAdviceAlg L aStar) L = 1 - (1 : ℚ) / (2 : ℚ) ^ m ∧
    (3 : ℚ) / 4 ≤ badAdviceFrac (singleGoodAdviceAlg L aStar) L ∧
    (∀ {σ : Type} [Fintype σ] (Ext : (Fin n → Bool) → σ → (Fin m → Bool)),
      (∀ x : Fin n → Bool,
        2 * (Finset.univ.filter (fun s : σ => Ext x s = aStar)).card < Fintype.card σ) →
      (∀ x : Fin n → Bool, gw02DetAlg (singleGoodAdviceAlg L aStar) Ext x ≠ L x) ∧
      ErrorFracOnUniform (gw02DetAlg (singleGoodAdviceAlg L aStar) Ext) L n = 1) ∧
    ((∀ x : Fin n → Bool,
        gw02DetAlg (singleGoodAdviceAlg L aStar) (seedCopyExt n m) x ≠ L x) ∧
      ErrorFracOnUniform (gw02DetAlg (singleGoodAdviceAlg L aStar) (seedCopyExt n m)) L n = 1) := by
  have hbad_eq := badAdviceFrac_singleGoodAdviceAlg L aStar
  have hge34 : (3 : ℚ) / 4 ≤ badAdviceFrac (singleGoodAdviceAlg L aStar) L := by
    rw [hbad_eq]
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ m := by
      have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      linarith [show (2 : ℚ) ^ 2 = 4 by norm_num]
    have hinv : (1 : ℚ) / (2 : ℚ) ^ m ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have hgen : ∀ {σ : Type} [Fintype σ] (Ext : (Fin n → Bool) → σ → (Fin m → Bool)),
      (∀ x : Fin n → Bool,
        2 * (Finset.univ.filter (fun s : σ => Ext x s = aStar)).card < Fintype.card σ) →
      (∀ x : Fin n → Bool, gw02DetAlg (singleGoodAdviceAlg L aStar) Ext x ≠ L x) ∧
      ErrorFracOnUniform (gw02DetAlg (singleGoodAdviceAlg L aStar) Ext) L n = 1 := by
    intro σ _ Ext hlt
    have hall_ne : ∀ x : Fin n → Bool,
        gw02DetAlg (singleGoodAdviceAlg L aStar) Ext x ≠ L x := by
      intro x
      have hx := hlt x
      unfold gw02DetAlg majorityBool singleGoodAdviceAlg
      cases hLx : L x with
      | true =>
          have hfilt : Finset.univ.filter
              (fun s : σ => (if Ext x s = aStar then true else !true) = true) =
              Finset.univ.filter (fun s : σ => Ext x s = aStar) := by
            ext s; by_cases hs : Ext x s = aStar <;> simp [hs]
          rw [hfilt]
          have hnot : ¬ (Fintype.card σ <
              2 * (Finset.univ.filter (fun s : σ => Ext x s = aStar)).card) := by omega
          simp [hnot]
      | false =>
          have hfilt : Finset.univ.filter
              (fun s : σ => (if Ext x s = aStar then false else !false) = true) =
              Finset.univ.filter (fun s : σ => Ext x s ≠ aStar) := by
            ext s; by_cases hs : Ext x s = aStar <;> simp [hs]
          rw [hfilt]
          have hcomp :
              (Finset.univ.filter (fun s : σ => Ext x s = aStar)).card +
                (Finset.univ.filter (fun s : σ => Ext x s ≠ aStar)).card = Fintype.card σ := by
            rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
            have h1 : ∀ s : σ,
                (if Ext x s = aStar then 1 else 0) + (if Ext x s ≠ aStar then 1 else 0) = 1 := by
              intro s; by_cases hs : Ext x s = aStar <;> simp [hs]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          have hgt : Fintype.card σ <
              2 * (Finset.univ.filter (fun s : σ => Ext x s ≠ aStar)).card := by omega
          simp [hgt]
    refine ⟨hall_ne, ?_⟩
    unfold ErrorFracOnUniform badInputSet
    have huniv : Finset.univ.filter
        (fun x : Fin n → Bool => gw02DetAlg (singleGoodAdviceAlg L aStar) Ext x ≠ L x) =
        Finset.univ := by
      ext x; simp [hall_ne x]
    rw [huniv, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    exact div_self (by positivity)
  have hcopy : ∀ x : Fin n → Bool,
      2 * (Finset.univ.filter (fun s : Fin m → Bool => seedCopyExt n m x s = aStar)).card <
        Fintype.card (Fin m → Bool) := by
    intro _
    have hsing : Finset.univ.filter (fun s : Fin m → Bool => s = aStar) = {aStar} := by
      ext s; simp
    change 2 * (Finset.univ.filter (fun s : Fin m → Bool => s = aStar)).card < _
    rw [hsing, Finset.card_singleton, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  exact ⟨fun x => by simp [singleGoodAdviceAlg], hbad_eq, hge34, hgen, hgen (seedCopyExt n m) hcopy⟩

/-- **Sharpness Contrast 2 (`gw02_entropy_below_m_counterexample`):**
Why the min-entropy floor `k ≥ m` is sharp for deterministic (seedless) extractors:
for ANY deterministic function `f : α → (Fin m → Bool)` and ANY flat source `unifOnSet S hS` of
support size `S.card = 2 ^ k` with `k < m`, the total-variation distance to `unifDist (Fin m → Bool)`
satisfies `1 - 2 ^ k / 2 ^ m ≤ tvDist`, and hence `1 / 2 ≤ tvDist`! -/
theorem gw02_entropy_below_m_counterexample {α : Type} [Fintype α] [DecidableEq α]
    {k m : Nat} (hkm : k < m) (S : Finset α) (hScard : S.card = 2 ^ k)
    (f : α → (Fin m → Bool)) :
    let hS : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
    1 - (2 : ℚ) ^ k / (2 : ℚ) ^ m ≤
        tvDist (mapDist f (unifOnSet S hS)) (unifDist (Fin m → Bool)) ∧
      (1 : ℚ) / 2 ≤
        tvDist (mapDist f (unifOnSet S hS)) (unifDist (Fin m → Bool)) := by
  intro hS
  let img : Finset (Fin m → Bool) := S.image f
  let E : (Fin m → Bool) → Bool := fun y => decide (y ∈ img)
  have hprob_f : probEvent (mapDist f (unifOnSet S hS)) E = 1 := by
    rw [probEvent_mapDist]
    unfold probEvent
    rw [← (unifOnSet S hS).sum_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [unifOnSet_apply]
    by_cases hx : x ∈ S
    · have himg : f x ∈ img := Finset.mem_image_of_mem f hx
      simp [E, hx, himg]
    · simp [hx]
  have hprob_u : probEvent (unifDist (Fin m → Bool)) E ≤ (2 : ℚ) ^ k / (2 : ℚ) ^ m := by
    unfold probEvent
    simp_rw [unifDist_apply]
    have hdec : ∀ y : Fin m → Bool, (E y = true) ↔ y ∈ img := fun y => by simp [E]
    simp_rw [hdec, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun y : Fin m → Bool => y ∈ img) = img := by ext y; simp
    rw [hfilt]
    have hcard_img : img.card ≤ 2 ^ k := by
      calc img.card ≤ S.card := Finset.card_image_le
        _ = 2 ^ k := hScard
    have hcard_u : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard_u, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_img) (by positivity)
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
    (mapDist f (unifOnSet S hS)) (unifDist (Fin m → Bool)) E)).2
  rw [hprob_f] at hdiff
  have hlb : 1 - (2 : ℚ) ^ k / (2 : ℚ) ^ m ≤
      tvDist (mapDist f (unifOnSet S hS)) (unifDist (Fin m → Bool)) := by linarith
  have hhalf : (2 : ℚ) ^ k / (2 : ℚ) ^ m ≤ 1 / 2 := by
    have hle : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
    have hle_q : (2 : ℚ) ^ k * 2 ≤ (2 : ℚ) ^ m := by
      have : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ m := by exact_mod_cast hle
      rw [pow_succ] at this
      exact this
    rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ m) (by norm_num : (0 : ℚ) < 2)]
    linarith
  exact ⟨hlb, by linarith⟩

/-- **Seeded Min-Entropy + Seed Conservation Floor (`gw02_seeded_entropy_floor`):**
For ANY seeded extractor `Ext : α → σ → (Fin m → Bool)` and flat `2^k`-source `S`,
`1 - (2 ^ k * |σ|) / 2 ^ m ≤ tvDist (extOutput Ext (unifOnSet S hS)) (unifDist (Fin m → Bool))`.
In particular, if `ε < 1 / 2`, then `2 ^ m < 2 * 2 ^ k * |σ|` (so `m ≤ k + log₂ |σ|`). -/
theorem gw02_seeded_entropy_floor {α σ : Type} [Fintype α] [DecidableEq α]
    [Fintype σ] [Nonempty σ] {k m : Nat} (S : Finset α) (hScard : S.card = 2 ^ k)
    (Ext : α → σ → (Fin m → Bool)) :
    let hS : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
    1 - ((2 : ℚ) ^ k * (Fintype.card σ : ℚ)) / (2 : ℚ) ^ m ≤
      tvDist (extOutput Ext (unifOnSet S hS)) (unifDist (Fin m → Bool)) := by
  intro hS
  let img : Finset (Fin m → Bool) := (S ×ˢ (Finset.univ : Finset σ)).image (fun p => Ext p.1 p.2)
  let E : (Fin m → Bool) → Bool := fun y => decide (y ∈ img)
  have hprob_ext : probEvent (extOutput Ext (unifOnSet S hS)) E = 1 := by
    rw [probEvent_extOutput]
    rw [← (unifOnSet S hS).sum_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [unifOnSet_apply]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      have h1 : probEvent (unifDist σ) (fun s => E (Ext x s)) = 1 := by
        unfold probEvent
        rw [← (unifDist σ).sum_one]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hmem : Ext x s ∈ img :=
          Finset.mem_image.mpr ⟨(x, s), Finset.mem_product.mpr ⟨hx, Finset.mem_univ s⟩, rfl⟩
        simp [E, hmem]
      rw [h1, mul_one]
    · simp [hx]
  have hprob_u : probEvent (unifDist (Fin m → Bool)) E ≤
      ((2 : ℚ) ^ k * (Fintype.card σ : ℚ)) / (2 : ℚ) ^ m := by
    unfold probEvent
    simp_rw [unifDist_apply]
    have hdec : ∀ y : Fin m → Bool, (E y = true) ↔ y ∈ img := fun y => by simp [E]
    simp_rw [hdec, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun y : Fin m → Bool => y ∈ img) = img := by ext y; simp
    rw [hfilt]
    have hcard_img : img.card ≤ 2 ^ k * Fintype.card σ := by
      calc img.card ≤ (S ×ˢ (Finset.univ : Finset σ)).card := Finset.card_image_le
        _ = S.card * Fintype.card σ := by rw [Finset.card_product, Finset.card_univ]
        _ = 2 ^ k * Fintype.card σ := by rw [hScard]
    have hcard_u : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard_u, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_img) (by positivity)
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
    (extOutput Ext (unifOnSet S hS)) (unifDist (Fin m → Bool)) E)).2
  rw [hprob_ext] at hdiff
  linarith

/-- Half-good advice algorithm at the exact `δ = 1 / 2` boundary (`m ≥ 1`): returns `true` iff
the first advice bit `a 0 = false`. -/
def halfGoodAdviceAlg (n m : Nat) (hm : 1 ≤ m) : AdviceAlg n m :=
  fun _x a => !a ⟨0, by omega⟩

/-- **Sharpness Contrast 3 (`gw02_majority_threshold_half_tight`):**
Exact boundary tightness of `δ + ε < 1 / 2` in Goldreich–Wigderson Theorem 1:
for `L := fun _ => true` and `m ≥ 1`, `halfGoodAdviceAlg n m hm` with the perfect `(0, 0)`-extractor
`seedCopyExt n m` satisfies `badAdviceFrac = 1 / 2`, `ε = 0`, `δ + ε = 1 / 2`, yet `gw02DetAlg`
errs on ALL `2 ^ n` inputs (`ErrorFracOnUniform = 1`). -/
theorem gw02_majority_threshold_half_tight {n m : Nat} (hm : 1 ≤ m) :
    let L : (Fin n → Bool) → Bool := fun _ => true
    let A := halfGoodAdviceAlg n m hm
    let Ext := seedCopyExt n m
    IsSeededExtractor Ext 0 0 ∧
    badAdviceFrac A L = 1 / 2 ∧
    (∀ x : Fin n → Bool, gw02DetAlg A Ext x ≠ L x) ∧
    ErrorFracOnUniform (gw02DetAlg A Ext) L n = 1 := by
  intro L A Ext
  have hzero_count :
      (Finset.univ.filter (fun a : Fin m → Bool => a ⟨0, by omega⟩ = false)).card =
        2 ^ (m - 1) ∧
      (Finset.univ.filter (fun a : Fin m → Bool => a ⟨0, by omega⟩ = true)).card =
        2 ^ (m - 1) := by
    let F0 := Finset.univ.filter (fun a : Fin m → Bool => a ⟨0, by omega⟩ = false)
    let F1 := Finset.univ.filter (fun a : Fin m → Bool => a ⟨0, by omega⟩ = true)
    let flip0 : (Fin m → Bool) → (Fin m → Bool) :=
      fun a i => if i = ⟨0, by omega⟩ then !a i else a i
    have hinv : ∀ a, flip0 (flip0 a) = a := by
      intro a; funext i; by_cases hi : i = ⟨0, by omega⟩ <;> simp [flip0, hi]
    have hbij : F0.card = F1.card := by
      refine Finset.card_bij (fun a _ => flip0 a) ?_ ?_ ?_
      · intro a ha
        have h0 : a ⟨0, by omega⟩ = false := (Finset.mem_filter.mp ha).2
        simp [F1, flip0, h0]
      · intro a₁ _ a₂ _ h
        have := congrArg flip0 h; rwa [hinv, hinv] at this
      · intro b hb
        have h1 : b ⟨0, by omega⟩ = true := (Finset.mem_filter.mp hb).2
        exact ⟨flip0 b, by simp [F0, flip0, h1], hinv b⟩
    have htot : F0.card + F1.card = 2 ^ m := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ a : Fin m → Bool,
          (if a ⟨0, by omega⟩ = false then 1 else 0) +
            (if a ⟨0, by omega⟩ = true then 1 else 0) = 1 := by
        intro a; cases a ⟨0, by omega⟩ <;> rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_pi]
      simp [Fintype.card_bool]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, mul_comm]
    change F0.card = 2 ^ (m - 1) ∧ F1.card = 2 ^ (m - 1)
    omega
  have hbad_eq : badAdviceFrac A L = 1 / 2 := by
    have hiff : ∀ a : Fin m → Bool,
        ((!isGoodAdvice A L a) = true) ↔ a ⟨0, by omega⟩ = true := by
      intro a
      cases ha0 : a ⟨0, by omega⟩ with
      | false =>
          have hg : isGoodAdvice A L a = true := by
            rw [isGoodAdvice_eq_true_iff]
            intro x; simp [A, L, halfGoodAdviceAlg, ha0]
          simp [hg]
      | true =>
          have hng : isGoodAdvice A L a = false := by
            cases h : isGoodAdvice A L a with
            | false => rfl
            | true =>
                have h0 := (isGoodAdvice_eq_true_iff A L a).mp h (fun _ => false)
                simp [A, L, halfGoodAdviceAlg, ha0] at h0
          simp [hng]
    unfold badAdviceFrac probEvent
    simp_rw [unifDist_apply, hiff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hzero_count.2]
    have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hpow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, mul_comm]
    rw [hcard, hpow]
    push_cast
    have h2 : (2 : ℚ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [h2]
  have hall_ne : ∀ x : Fin n → Bool, gw02DetAlg A Ext x ≠ L x := by
    intro x
    unfold gw02DetAlg majorityBool A Ext halfGoodAdviceAlg seedCopyExt L
    have hfilt : Finset.univ.filter (fun s : Fin m → Bool => (!s ⟨0, by omega⟩) = true) =
        Finset.univ.filter (fun s : Fin m → Bool => s ⟨0, by omega⟩ = false) := by
      ext s; cases s ⟨0, by omega⟩ <;> simp
    rw [hfilt, hzero_count.1, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, mul_comm]
    have hnot : ¬ (2 ^ m < 2 * 2 ^ (m - 1)) := by omega
    simp [hnot]
  have herr1 : ErrorFracOnUniform (gw02DetAlg A Ext) L n = 1 := by
    unfold ErrorFracOnUniform badInputSet
    have huniv : Finset.univ.filter (fun x : Fin n → Bool => gw02DetAlg A Ext x ≠ L x) =
        Finset.univ := by
      ext x; simp [hall_ne x]
    rw [huniv, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    exact div_self (by positivity)
  exact ⟨seedCopyExt_isSeededExtractor n m 0, hbad_eq, hall_ne, herr1⟩

end SharpnessContrasts

/-! ## Section 2: Executable `decide`-Verified Witnesses -/

section DecideWitnesses

/-- Concrete extractor on `{0, 1}^4` (indexed by `Fin 16`) with 2-bit seed (`Fin 4`) and 2-bit
advice (`Fin 4`): `Ext4 x s = ((x / 4) * s + (x % 4)) mod 4`. -/
def concreteFin4Ext (x : Fin 16) (s : Fin 4) : Fin 4 :=
  ⟨((x.val / 4) * s.val + x.val % 4) % 4, Nat.mod_lt _ (by omega)⟩

/-- Concrete 2-bit advice algorithm on `Fin 16` for the constant-`true` language where 3 out of 4
advice strings (`{0, 1, 2}`) are universally good and `a = 3` is bad (`δ = 1 / 4`). -/
def concreteFin4Advice (_x : Fin 16) (a : Fin 4) : Bool :=
  decide (a.val ≠ 3)

/-- Concrete deterministic majority simulator on `Fin 16` built from `concreteFin4Advice` and
`concreteFin4Ext`. -/
def concreteFin4Det (x : Fin 16) : Bool :=
  decide (4 < 2 * (Finset.univ.filter (fun s : Fin 4 =>
    concreteFin4Advice x (concreteFin4Ext x s) = true)).card)

/-- **Witness 1 (`gw02_witness_extractor_bad_set_fin4`, `decide`):**
Exhaustive verification on `{0, 1}^4` (`Fin 16`) that with `1` bad advice out of `4` (`δ = 1 / 4`)
and `k = 2` (`2^k = 4`), `concreteFin4Det` errs on exact cardinality `|Bad| = 3 < 2 ^ 2 = 4`
(specifically `x ∈ {3, 9, 11}`, demonstrating sharpness within `1` of `2^k`). -/
theorem gw02_witness_extractor_bad_set_fin4 :
    (Finset.univ.filter (fun a : Fin 4 => concreteFin4Advice ⟨0, by omega⟩ a = false)).card = 1 ∧
    (Finset.univ.filter (fun x : Fin 16 => concreteFin4Det x ≠ true)).card = 3 ∧
    (Finset.univ.filter (fun x : Fin 16 => concreteFin4Det x ≠ true)).card < 2 ^ 2 := by
  decide

/-- Concrete 3-element flat source `S = {0, 1, 2} ⊆ ZMod 5` for the `ZMod 5` LHL collision witness. -/
def zmod5FlatSource : Finset (ZMod 5) := {0, 1, 2}

/-- **Witness 2 (`gw02_witness_lhl_zmod5_collision`, `decide`):**
Exhaustive verification on `ZMod 5` affine hashes `h_{a,b}(x) = a * x + b`:
1. Exact `2`-universality: for every distinct pair `x₁ ≠ x₂` in `ZMod 5`, exactly `5` out of `25`
   hashes collide (`1 / 5` collision probability).
2. Exact integer-scaled `L₂` collision deviation over `S = {0, 1, 2}`:
   `∑_{a,b} ∑_y (5 * c_{a,b,y} - 3)^2 = 1500` (matching the LHL Cauchy–Schwarz bound
   `4/3 ≤ 5 * colProb(U_S) = 5/3`). -/
theorem gw02_witness_lhl_zmod5_collision :
    (∀ x₁ x₂ : ZMod 5, x₁ ≠ x₂ →
      (Finset.univ.filter (fun ab : ZMod 5 × ZMod 5 =>
        ab.1 * x₁ + ab.2 = ab.1 * x₂ + ab.2)).card = 5) ∧
    (∑ ab : ZMod 5 × ZMod 5, ∑ y : ZMod 5,
      ((5 * (zmod5FlatSource.filter (fun x => ab.1 * x + ab.2 = y)).card : Int) - 3) ^ 2) =
      1500 := by
  decide

/-- Concrete single-good-advice (`a* = 0`, `δ = 3 / 4`) deterministic majority simulator on
`{0, 1}^3` (`Fin 8`) using seed space `Fin 4` (`Ext x s = s`). -/
def concreteSingleGoodDet (x : Fin 8) : Bool :=
  decide (4 < 2 * (Finset.univ.filter (fun s : Fin 4 =>
    (if s.val = 0 then decide (x.val % 2 = 0) else !decide (x.val % 2 = 0)) = true)).card)

/-- **Witness 3 (`gw02_witness_single_good_advice_majority_fail`, `decide`):**
Exhaustive verification on `{0, 1}^3` (`Fin 8`) that when only `1` of `4` advice strings is good
(`δ = 3 / 4`), majority voting over uniform seeds fails on ALL `8` inputs (`|Bad| = 8`). -/
theorem gw02_witness_single_good_advice_majority_fail :
    (Finset.univ.filter (fun a : Fin 4 => a.val ≠ 0)).card = 3 ∧
    (Finset.univ.filter (fun x : Fin 8 =>
      concreteSingleGoodDet x ≠ decide (x.val % 2 = 0))).card = 8 := by
  decide

/-- Integer-scaled `L₁` distance `8 * tvDist(f(U_2), U_4)` for a function `f : Fin 2 → Fin 4`
represented by its image pair `(y₀, y₁) : Fin 4 × Fin 4`. -/
def scaledL1Fin2ToFin4 (p : Fin 4 × Fin 4) : Nat :=
  ∑ y : Fin 4,
    Int.natAbs ((2 * ((if p.1 = y then 1 else 0) + (if p.2 = y then 1 else 0)) : Int) - 1)

/-- **Witness 4 (`gw02_witness_entropy_below_m_stat_dist`, `decide`):**
Exhaustive verification over ALL `16` deterministic functions `f : Fin 2 → Fin 4` (`k = 1 < m = 2`,
`2^1 < 2^2`) that `8 * tvDist(f(U_2), U_4) ≥ 4` (so `tvDist ≥ 1 / 2` for every seedless map). -/
theorem gw02_witness_entropy_below_m_stat_dist :
    ∀ p : Fin 4 × Fin 4, 4 ≤ scaledL1Fin2ToFin4 p := by
  decide

end DecideWitnesses

end PNP.GW02SharpnessAndWitnessTheorem
