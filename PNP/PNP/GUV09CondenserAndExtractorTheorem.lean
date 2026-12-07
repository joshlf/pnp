/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GUV09ParvareshVardyCodeCore
import PNP.GUV09UnbalancedExpanderCore
import PNP.NisanZuckermanExtractorCore

/-!
# Lossless Condenser & Seed-Efficient Extractor Composition (`GUV09CondenserAndExtractorTheorem`)

This module formalizes the condenser-to-extractor composition, Leftover Hash Lemma instantiations,
headline Parvaresh–Vardy condenser/extractor theorem, and matching lower bounds from Venkatesan
Guruswami, Christopher Umans, and Salil Vadhan, *"Unbalanced Expanders and Randomness Extractors
from Parvaresh–Vardy Codes"*, *J. ACM* 56(4):Article 20 (2009), `doi:10.1145/1538902.1538904`
(preliminary *CCC 2007*, `doi:10.1109/ccc.2007.38`):

1. **Condensers, Extractors, & Bijection Transport (`Section 1`):**
   - `IsCondenser C k k' ε`, `IsStrongExtractor Ext k ε`, `IsExtractor Ext k ε`, strong-to-weak
     implication (`IsStrongExtractor.toExtractor`), and exact parameter-preserving transport across
     finite-type equivalences (`IsCondenser.transport`, `IsExtractor.transport`).
2. **Leftover Hash Lemma (`LHL`) & `2`-Universal Families (`Section 2`):**
   - General `2`-universal LHL strong extractor (`twoUniversal_isStrongExtractor`).
   - Explicit finite-field affine `2`-universal hash family `affineFieldHash (a, b) x = a * x + b`
     (`affineFieldHash_isTwoUniversal`, `affineFieldLHL_isStrongExtractor`).
   - Concrete bitstring Toeplitz LHL strong extractor (`toeplitzLHL_isStrongExtractor`) extracting
     `k - 2 * t` bits with error `2 ^ (-(t + 1))`.
3. **Condenser + Extractor Composition (`Section 3`):**
   - `condenser_comp_extractor` and `condenser_comp_strongExtractor_snd`: composing a
     `(k, k', ε₁)`-condenser with a `(k', ε₂)`-extractor yields a `(k, ε₁ + ε₂)`-extractor with
     combined seed `σ₁ × σ₂`.
4. **Headline Theorem (`guv09_pv_condenser_and_extractor`, `Section 4`):**
   - Instantiates the GUV Parvaresh–Vardy lossless condenser over `GaloisField 2 r` (`|F| = 2 ^ r`),
     mapping `N = n * r`-bit sources of min-entropy `k = b * m` with condenser seed `d₁ = r` bits
     losslessly into `(m + 1) * r`-bit distributions of min-entropy `k' = b * m + r` (zero entropy
     loss, error `ε₁` whenever `(n - 1) * (2 ^ b - 1) * m ≤ ε₁ * 2 ^ r`), then composes with
     Toeplitz LHL to extract any `outLen` bits with `outLen + 2 * t ≤ b * m + r` and total error
     `ε₁ + 2 ^ (-(t + 1))`.
   - **Honest scope note:** This headline theorem formalizes the **single-step** PV lossless
     condenser (seed `d₁ = r = O(log(n * 2^b * m / ε₁))`) composed with Toeplitz LHL on the
     condensed `(m + 1) * r`-bit output (LHL seed `(m + 1) * r + 2 * outLen`, reduced from
     `O(n * r)`). The full multi-round recursive `O(log(n / ε))`-seed extractor bootstrap of
     GUV Section 4.3 / Theorem 1.5 is noted as a separate recursive layer beyond single-step PV+LHL.
5. **Matching Lower Bounds & Impossibility Contrasts (`Section 5`):**
   - `no_deterministic_extractor`: no deterministic function (`d = 0`) extracts even 1 bit from
     `(N - 1)`-sources with error `< 1 / 2`.
   - `rtz_strong_extractor_seed_lower_bound`: every strong `(k, ε)`-extractor with `r ≥ 1` output
     bits and `ε < 1 - 1 / 2 ^ r` satisfies `N - k < r * 2 ^ d` (matching the `log₂(N - k)` term
     of Radhakrishnan–Ta-Shma 2000).
   - `extractor_minEntropy_conservation`: every `(k, ε)`-extractor with `k ≤ N` satisfies
     `1 - 2 ^ (k + d) / 2 ^ r ≤ ε` (so `r ≤ k + d` whenever `ε < 1 / 2`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GUV09CondenserAndExtractorTheorem

open scoped BigOperators
open PNP.GUV09ParvareshVardyCodeCore
open PNP.GUV09UnbalancedExpanderCore
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Condensers, Strong Extractors, Extractors, & Equivalence Transport -/

section CondenserAndExtractorDefs

/-- Dyadic `(k, k', ε)`-condenser predicate: every source `X : Dist α` with `HasMinEntropy X k`
maps under `C(X, U_σ)` to within `tvDist ≤ ε` of some distribution `Z : Dist β` with
`HasMinEntropy Z k'`. -/
def IsCondenser {α σ β : Type} [Fintype α] [Fintype σ] [Fintype β]
    [Nonempty σ] [DecidableEq β]
    (C : α → σ → β) (k k' : Nat) (ε : ℚ) : Prop :=
  ∀ X : Dist α, HasMinEntropy X k →
    ∃ Z : Dist β, HasMinEntropy Z k' ∧ tvDist (condenseOutput C X) Z ≤ ε

/-- Joint `(seed, Ext x seed)` output distribution for a strong extractor `Ext : α → σ → γ`. -/
def strongExtOutput {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X : Dist α) : Dist (σ × γ) :=
  mapDist (fun p : α × σ => (p.2, Ext p.1 p.2)) (prodDist X (unifDist σ))

/-- Equivalence between `strongExtOutput Ext X` and `lhlJointDist (fun s x => Ext x s) X`. -/
theorem strongExtOutput_eq_lhlJointDist {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X : Dist α) :
    strongExtOutput Ext X = lhlJointDist (fun s x => Ext x s) X := by
  ext ⟨s, y⟩
  unfold strongExtOutput mapDist prodDist unifDist
  rw [lhlJointDist_apply]
  dsimp only
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : α,
      (∑ s' : σ, if (s', Ext x s') = (s, y) then X.p x * (Fintype.card σ : ℚ)⁻¹ else 0) =
        if Ext x s = y then X.p x * (Fintype.card σ : ℚ)⁻¹ else 0 := by
    intro x
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne
      have : (s', Ext x s') ≠ (s, y) := fun h => hne (congrArg Prod.fst h)
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ s) hmem
  simp_rw [hinner]
  have hswap : (∑ x : α, if Ext x s = y then X.p x else 0) * (Fintype.card σ : ℚ)⁻¹ =
      (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, if Ext x s = y then X.p x else 0 := mul_comm _ _
  rw [← hswap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- Dyadic strong `(k, ε)`-extractor predicate: for every source `X : Dist α` with
`HasMinEntropy X k`, `(U_σ, Ext(X, U_σ))` is `ε`-close to `unifDist (σ × γ)`. -/
def IsStrongExtractor {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (k : Nat) (ε : ℚ) : Prop :=
  ∀ X : Dist α, HasMinEntropy X k →
    tvDist (strongExtOutput Ext X) (unifDist (σ × γ)) ≤ ε

/-- Dyadic `(k, ε)`-extractor predicate: for every source `X : Dist α` with `HasMinEntropy X k`,
`Ext(X, U_σ)` is `ε`-close to `unifDist γ`. -/
def IsExtractor {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    (Ext : α → σ → γ) (k : Nat) (ε : ℚ) : Prop :=
  ∀ X : Dist α, HasMinEntropy X k →
    tvDist (condenseOutput Ext X) (unifDist γ) ≤ ε

/-- Second marginal of `unifDist (σ × γ)` is `unifDist γ`. -/
theorem mapDist_snd_unifDist {σ γ : Type} [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ] :
    mapDist (Prod.snd : σ × γ → γ) (unifDist (σ × γ)) = unifDist γ := by
  ext y
  unfold mapDist unifDist
  dsimp only
  rw [Fintype.sum_prod_type]
  have hinner : ∀ _s : σ,
      (∑ y' : γ, if y' = y then (Fintype.card (σ × γ) : ℚ)⁻¹ else 0) =
        (Fintype.card (σ × γ) : ℚ)⁻¹ := fun _ => by simp [Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl (fun s _ => hinner s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  push_cast
  have hS : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hS, hG]

/-- Every strong `(k, ε)`-extractor is a `(k, ε)`-extractor. -/
theorem IsStrongExtractor.toExtractor {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    {Ext : α → σ → γ} {k : Nat} {ε : ℚ}
    (h : IsStrongExtractor Ext k ε) :
    IsExtractor Ext k ε := by
  intro X hX
  have hproj : condenseOutput Ext X = mapDist Prod.snd (strongExtOutput Ext X) := by
    unfold condenseOutput strongExtOutput
    rw [mapDist_comp]
  rw [hproj, ← mapDist_snd_unifDist (σ := σ) (γ := γ)]
  exact le_trans (tvDist_mapDist_le Prod.snd _ _) (h X hX)

/-- Pushing forward a distribution along an equivalence preserves point masses up to `e.symm`. -/
theorem mapDist_equiv_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (D : Dist α) (b : β) :
    (mapDist e D).p b = D.p (e.symm b) := by
  unfold mapDist
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have : e a ≠ b := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro hmem
    exact absurd (Finset.mem_univ (e.symm b)) hmem

/-- Pushing forward along an equivalence preserves `HasMaxProb`. -/
theorem hasMaxProb_mapDist_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {D : Dist α} {pMax : ℚ} (h : HasMaxProb D pMax) :
    HasMaxProb (mapDist e D) pMax := by
  intro b
  rw [mapDist_equiv_apply]
  exact h (e.symm b)

/-- Pushing forward along an equivalence preserves `HasMinEntropy`. -/
theorem hasMinEntropy_mapDist_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {D : Dist α} {k : Nat} (h : HasMinEntropy D k) :
    HasMinEntropy (mapDist e D) k :=
  hasMaxProb_mapDist_equiv e h

/-- Pushing forward `unifDist α` along an equivalence `e : α ≃ β` yields `unifDist β`. -/
theorem mapDist_equiv_unifDist {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq β] (e : α ≃ β) :
    mapDist e (unifDist α) = unifDist β := by
  ext b
  rw [mapDist_equiv_apply, unifDist_apply, unifDist_apply, Fintype.card_congr e]

/-- Transporting a `(k, k', ε)`-condenser across bijections on input, seed, and output preserves
`IsCondenser` with identical parameters `(k, k', ε)`. -/
theorem IsCondenser.transport {α σ β α' σ' β' : Type}
    [Fintype α] [Fintype σ] [Fintype β] [Fintype α'] [Fintype σ'] [Fintype β']
    [Nonempty σ] [Nonempty σ'] [DecidableEq α] [DecidableEq σ] [DecidableEq β] [DecidableEq β']
    {C : α → σ → β} {k k' : Nat} {ε : ℚ} (hC : IsCondenser C k k' ε)
    (eα : α' ≃ α) (eσ : σ' ≃ σ) (eβ : β ≃ β') :
    IsCondenser (fun x s => eβ (C (eα x) (eσ s))) k k' ε := by
  intro X' hX'
  have hX : HasMinEntropy (mapDist eα X') k := hasMinEntropy_mapDist_equiv eα hX'
  obtain ⟨Z, hZk', hZtv⟩ := hC (mapDist eα X') hX
  refine ⟨mapDist eβ Z, hasMinEntropy_mapDist_equiv eβ hZk', ?_⟩
  have hcomm : condenseOutput (fun x s => eβ (C (eα x) (eσ s))) X' =
      mapDist eβ (condenseOutput C (mapDist eα X')) := by
    ext b'
    rw [mapDist_equiv_apply, condenseOutput_apply, condenseOutput_apply]
    have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr eσ
    rw [hcard]
    refine (Equiv.sum_comp eα.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (Equiv.sum_comp eσ.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.apply_symm_apply, mapDist_equiv_apply]
    have hiff : (eβ (C a s) = b') ↔ (C a s = eβ.symm b') :=
      ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp [hiff]
  rw [hcomm]
  exact le_trans (tvDist_mapDist_le eβ _ _) hZtv

/-- Transporting a `(k, ε)`-extractor across bijections on input, seed, and output preserves
`IsExtractor` with identical parameters `(k, ε)`. -/
theorem IsExtractor.transport {α σ γ α' σ' γ' : Type}
    [Fintype α] [Fintype σ] [Fintype γ] [Fintype α'] [Fintype σ'] [Fintype γ']
    [Nonempty σ] [Nonempty σ'] [Nonempty γ] [Nonempty γ']
    [DecidableEq α] [DecidableEq σ] [DecidableEq γ] [DecidableEq γ']
    {Ext : α → σ → γ} {k : Nat} {ε : ℚ} (hExt : IsExtractor Ext k ε)
    (eα : α' ≃ α) (eσ : σ' ≃ σ) (eγ : γ ≃ γ') :
    IsExtractor (fun x s => eγ (Ext (eα x) (eσ s))) k ε := by
  intro X' hX'
  have hX : HasMinEntropy (mapDist eα X') k := hasMinEntropy_mapDist_equiv eα hX'
  have hcomm : condenseOutput (fun x s => eγ (Ext (eα x) (eσ s))) X' =
      mapDist eγ (condenseOutput Ext (mapDist eα X')) := by
    ext g'
    rw [mapDist_equiv_apply, condenseOutput_apply, condenseOutput_apply]
    have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr eσ
    rw [hcard]
    refine (Equiv.sum_comp eα.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (Equiv.sum_comp eσ.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.apply_symm_apply, mapDist_equiv_apply]
    have hiff : (eγ (Ext a s) = g') ↔ (Ext a s = eγ.symm g') :=
      ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp [hiff]
  rw [hcomm, ← mapDist_equiv_unifDist eγ]
  exact le_trans (tvDist_mapDist_le eγ _ _) (hExt (mapDist eα X') hX)

end CondenserAndExtractorDefs

/-! ## Section 2: Leftover Hash Lemma (`LHL`) & `2`-Universal Hash Families -/

section LeftoverHashLemma

/-- **Leftover Hash Lemma (`IsStrongExtractor` Form):**
Every exact `2`-universal hash family `H : σ → α → γ` (`IsAlmostTwoUniversal H 0`) with
`|γ| ≤ 2 ^ outLen` and `outLen + 2 * t ≤ k` defines a strong `(k, 2 ^ (-(t + 1)))`-extractor. -/
theorem twoUniversal_isStrongExtractor {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : IsAlmostTwoUniversal H 0) {outLen k t : Nat}
    (hG : Fintype.card γ ≤ 2 ^ outLen) (hmk : outLen + 2 * t ≤ k) :
    IsStrongExtractor (fun x s => H s x) k ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) := by
  intro X hX
  rw [strongExtOutput_eq_lhlJointDist]
  exact twoUniversal_lhl_minEntropy H hU X hX hG hmk

/-- Explicit affine hash family over a finite field `F`: `affineFieldHash (a, b) x = a * x + b`. -/
def affineFieldHash {F : Type} [Field F] (seed : F × F) (x : F) : F :=
  seed.1 * x + seed.2

/-- A finite-field affine hash composed with a regular projection `proj : F → γ` (each fiber has
cardinality `|F| / |γ|`). -/
def affineFieldProjHash {F γ : Type} [Field F] (proj : F → γ) (seed : F × F) (x : F) : γ :=
  proj (affineFieldHash seed x)

/-- Exact `2`-universality of `affineFieldHash` over any finite field `F`: for `x₁ ≠ x₂`, the
collision count `#{ (a, b) | a * x₁ + b = a * x₂ + b }` equals `|F| = |F × F| / |F|`. -/
theorem affineFieldHash_isTwoUniversal (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    IsAlmostTwoUniversal (affineFieldHash (F := F)) 0 := by
  refine ⟨by norm_num, fun x₁ x₂ hne => ?_⟩
  unfold probEvent unifDist
  dsimp only
  have hpull :
      (∑ s : F × F, if decide (affineFieldHash s x₁ = affineFieldHash s x₂) = true then
        (Fintype.card (F × F) : ℚ)⁻¹ else 0) =
      (∑ s : F × F, if affineFieldHash s x₁ = affineFieldHash s x₂ then (1 : ℚ) else 0) *
        (Fintype.card (F × F) : ℚ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by
      by_cases h : affineFieldHash s x₁ = affineFieldHash s x₂ <;> simp [h]
  rw [hpull]
  have hcol :
      (∑ s : F × F, if affineFieldHash s x₁ = affineFieldHash s x₂ then (1 : ℚ) else 0) =
        (Fintype.card F : ℚ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : F,
        (∑ b : F, if affineFieldHash (a, b) x₁ = affineFieldHash (a, b) x₂ then (1 : ℚ) else 0) =
          if a = 0 then (Fintype.card F : ℚ) else 0 := by
      intro a
      have hiff : ∀ b : F, (affineFieldHash (a, b) x₁ = affineFieldHash (a, b) x₂) ↔ a = 0 := by
        intro b
        dsimp only [affineFieldHash]
        constructor
        · intro heq
          have hmul : a * (x₁ - x₂) = 0 := by
            have : a * x₁ = a * x₂ := add_right_cancel heq
            rw [mul_sub, this, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
        · intro ha
          rw [ha, zero_mul, zero_mul]
      have hcongr :
          (∑ b : F, if affineFieldHash (a, b) x₁ = affineFieldHash (a, b) x₂ then (1 : ℚ) else 0) =
            ∑ _b : F, if a = 0 then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun b _ => by simp [hiff b]
      rw [hcongr]
      by_cases ha : a = 0
      · simp [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · simp [ha]
    rw [Finset.sum_congr rfl fun a _ => hinner a]
    simp [Finset.sum_ite_eq']
  rw [hcol, add_zero, Fintype.card_prod]
  push_cast
  have hq : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hq]
  exact le_rfl

/-- Exact `2`-universality of `affineFieldProjHash proj` for any regular map `proj : F → γ`
whose fibers all have size `c` with `c * |γ| = |F|`. -/
theorem affineFieldProjHash_isTwoUniversal {F γ : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (proj : F → γ) {c : Nat}
    (hreg : ∀ y : γ, (Finset.univ.filter fun z : F => proj z = y).card = c)
    (hcard : c * Fintype.card γ = Fintype.card F) :
    IsAlmostTwoUniversal (affineFieldProjHash (F := F) proj) 0 := by
  refine ⟨by norm_num, fun x₁ x₂ hne => ?_⟩
  unfold probEvent unifDist
  dsimp only
  have hpull :
      (∑ s : F × F, if decide (affineFieldProjHash proj s x₁ = affineFieldProjHash proj s x₂) = true then
        (Fintype.card (F × F) : ℚ)⁻¹ else 0) =
      (∑ s : F × F, if affineFieldProjHash proj s x₁ = affineFieldProjHash proj s x₂ then (1 : ℚ) else 0) *
        (Fintype.card (F × F) : ℚ)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by
      by_cases h : affineFieldProjHash proj s x₁ = affineFieldProjHash proj s x₂ <;> simp [h]
  rw [hpull]
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  let φ : F × F ≃ F × F :=
    { toFun := fun s => (s.1 * x₁ + s.2, s.1 * x₂ + s.2)
      invFun := fun p => ((p.1 - p.2) * (x₁ - x₂)⁻¹, p.1 - (p.1 - p.2) * (x₁ - x₂)⁻¹ * x₁)
      left_inv := fun ⟨a, b⟩ => by
        ext
        · dsimp only
          have h1 : (a * x₁ + b) - (a * x₂ + b) = a * (x₁ - x₂) := by ring
          rw [h1, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
        · dsimp only
          have h1 : (a * x₁ + b) - (a * x₂ + b) = a * (x₁ - x₂) := by ring
          have h2 : a * (x₁ - x₂) * (x₁ - x₂)⁻¹ = a := by
            rw [mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
          rw [h1, h2]
          ring
      right_inv := fun ⟨y₁, y₂⟩ => by
        ext
        · dsimp only; ring
        · dsimp only
          have h2 : (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₂ + (y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₁) =
              y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) := by ring
          rw [h2, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
          ring }
  have hsum_eq :
      (∑ s : F × F, if affineFieldProjHash proj s x₁ = affineFieldProjHash proj s x₂ then (1 : ℚ) else 0) =
        ∑ p : F × F, if proj p.1 = proj p.2 then (1 : ℚ) else 0 :=
    Equiv.sum_comp φ (fun p : F × F => if proj p.1 = proj p.2 then (1 : ℚ) else 0)
  rw [hsum_eq, Fintype.sum_prod_type]
  have hinner : ∀ z₁ : F,
      (∑ z₂ : F, if proj z₁ = proj z₂ then (1 : ℚ) else 0) = (c : ℚ) := by
    intro z₁
    have hfilt : (∑ z₂ : F, if proj z₁ = proj z₂ then (1 : ℚ) else 0) =
        ((Finset.univ.filter fun z₂ : F => proj z₂ = proj z₁).card : ℚ) := by
      have hiff : ∀ z₂ : F, (proj z₁ = proj z₂) ↔ (proj z₂ = proj z₁) := fun _ => eq_comm
      simp_rw [hiff]
      simp [Finset.sum_boole]
    rw [hfilt, hreg (proj z₁)]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_zero, Fintype.card_prod]
  have hcard_q : (c : ℚ) * (Fintype.card γ : ℚ) = (Fintype.card F : ℚ) := by exact_mod_cast hcard
  have hG : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  have heq : (Fintype.card F : ℚ) * (c : ℚ) * ((Fintype.card F : ℚ) * (Fintype.card F : ℚ))⁻¹ =
      (1 : ℚ) / (Fintype.card γ : ℚ) := by
    field_simp [hF, hG]
    linarith
  rw [heq]

/-- **Finite-Field LHL Strong Extractor:**
For any finite field `F` and regular projection `proj : F → γ` with `|γ| ≤ 2 ^ outLen`,
`affineFieldProjHash proj` extracts `outLen` bits from any `k`-source (`outLen + 2 * t ≤ k`)
with error `2 ^ (-(t + 1))`. -/
theorem affineFieldLHL_isStrongExtractor {F γ : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (proj : F → γ) {c outLen k t : Nat}
    (hreg : ∀ y : γ, (Finset.univ.filter fun z : F => proj z = y).card = c)
    (hcard : c * Fintype.card γ = Fintype.card F)
    (hG : Fintype.card γ ≤ 2 ^ outLen) (hmk : outLen + 2 * t ≤ k) :
    IsStrongExtractor (fun x s => affineFieldProjHash proj s x) k ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
  twoUniversal_isStrongExtractor (affineFieldProjHash proj)
    (affineFieldProjHash_isTwoUniversal proj hreg hcard) hG hmk

/-- **Concrete Bitstring Toeplitz LHL Strong Extractor:**
Using `NisanZuckermanExtractorCore.toeplitzHash`, extracts `outLen` bits from any `inLen`-bit
`k`-source (`outLen + 2 * t ≤ k`) with seed `(Fin (outLen + inLen) → Bool) × (Fin outLen → Bool)`
(`inLen + 2 * outLen` bits) and error `2 ^ (-(t + 1))`. -/
theorem toeplitzLHL_isStrongExtractor {inLen outLen k t : Nat} (hmk : outLen + 2 * t ≤ k) :
    IsStrongExtractor
      (fun (x : Fin inLen → Bool)
           (s : (Fin (outLen + inLen) → Bool) × (Fin outLen → Bool)) =>
        toeplitzHash (m := outLen) (n := inLen) s x)
      k ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
  twoUniversal_isStrongExtractor (toeplitzHash (m := outLen) (n := inLen))
    (toeplitzHash_isTwoUniversal outLen inLen)
    (by simp) hmk

end LeftoverHashLemma

/-! ## Section 3: Condenser + Extractor Composition Lemma -/

section CondenserExtractorComposition

/-- Composition of a condenser `C : α → σ₁ → β` with an extractor `Ext : β → σ₂ → γ` using
independent seeds `(s₁, s₂) : σ₁ × σ₂`. -/
def compExt {α σ₁ β σ₂ γ : Type} (C : α → σ₁ → β) (Ext : β → σ₂ → γ) :
    α → (σ₁ × σ₂) → γ :=
  fun x s => Ext (C x s.1) s.2

/-- Product-distribution pushforward factoring for `compExt`:
`(C(X, U_{σ₁}), U_{σ₂})` is the pushforward of `X × U_{σ₁ × σ₂}` under `(x, (s₁, s₂)) ↦ (C x s₁, s₂)`. -/
theorem mapDist_condense_prod {α σ₁ β σ₂ : Type}
    [Fintype α] [Fintype σ₁] [Fintype β] [Fintype σ₂]
    [Nonempty σ₁] [Nonempty σ₂] [DecidableEq β] [DecidableEq σ₂]
    (C : α → σ₁ → β) (X : Dist α) :
    mapDist (fun p : α × (σ₁ × σ₂) => (C p.1 p.2.1, p.2.2)) (prodDist X (unifDist (σ₁ × σ₂))) =
      prodDist (condenseOutput C X) (unifDist σ₂) := by
  ext ⟨b, s₂⟩
  unfold mapDist prodDist unifDist
  dsimp only
  rw [condenseOutput_apply, Fintype.sum_prod_type]
  have hcard : (Fintype.card (σ₁ × σ₂) : ℚ)⁻¹ =
      (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹ := by
    rw [Fintype.card_prod]
    push_cast
    rw [mul_inv]
  have hinner : ∀ a : α,
      (∑ s : σ₁ × σ₂, if (C a s.1, s.2) = (b, s₂) then X.p a * (Fintype.card (σ₁ × σ₂) : ℚ)⁻¹ else 0) =
        (∑ s₁ : σ₁, if C a s₁ = b then X.p a * (Fintype.card σ₁ : ℚ)⁻¹ else 0) *
          (Fintype.card σ₂ : ℚ)⁻¹ := by
    intro a
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_eq_single s₂]
    · by_cases hC : C a s₁ = b
      · simp only [hC, ↓reduceIte, hcard]
        ring
      · simp [hC]
    · intro s₂' _ hne
      have : (C a s₁, s₂') ≠ (b, s₂) := fun h => hne (congrArg Prod.snd h)
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ s₂) hmem
  simp_rw [hinner]
  rw [← Finset.sum_mul]

/-- **Condenser + Extractor Composition Lemma (`condenser_comp_extractor`):**
Composing a `(k, k', ε₁)`-condenser `C : α → σ₁ → β` with a `(k', ε₂)`-extractor
`Ext : β → σ₂ → γ` yields a `(k, ε₁ + ε₂)`-extractor `compExt C Ext : α → (σ₁ × σ₂) → γ`. -/
theorem condenser_comp_extractor {α σ₁ β σ₂ γ : Type}
    [Fintype α] [Fintype σ₁] [Fintype β] [Fintype σ₂] [Fintype γ]
    [Nonempty σ₁] [Nonempty σ₂] [Nonempty γ] [DecidableEq β] [DecidableEq σ₂] [DecidableEq γ]
    {C : α → σ₁ → β} {Ext : β → σ₂ → γ} {k k' : Nat} {ε₁ ε₂ : ℚ}
    (hC : IsCondenser C k k' ε₁) (hExt : IsExtractor Ext k' ε₂) :
    IsExtractor (compExt C Ext) k (ε₁ + ε₂) := by
  intro X hX
  obtain ⟨Z, hZk', hZtv⟩ := hC X hX
  have hcomp : condenseOutput (compExt C Ext) X =
      condenseOutput Ext (condenseOutput C X) := by
    change mapDist (fun p : α × (σ₁ × σ₂) => Ext (C p.1 p.2.1) p.2.2) (prodDist X (unifDist (σ₁ × σ₂))) =
      mapDist (fun p : β × σ₂ => Ext p.1 p.2) (prodDist (condenseOutput C X) (unifDist σ₂))
    rw [← mapDist_condense_prod C X, mapDist_comp]
  rw [hcomp]
  have hstep1 :
      tvDist (condenseOutput Ext (condenseOutput C X)) (condenseOutput Ext Z) ≤ ε₁ := by
    unfold condenseOutput
    calc
      tvDist (mapDist (fun p : β × σ₂ => Ext p.1 p.2) (prodDist (condenseOutput C X) (unifDist σ₂)))
          (mapDist (fun p : β × σ₂ => Ext p.1 p.2) (prodDist Z (unifDist σ₂)))
          ≤ tvDist (prodDist (condenseOutput C X) (unifDist σ₂)) (prodDist Z (unifDist σ₂)) :=
            tvDist_mapDist_le _ _ _
      _ ≤ tvDist (condenseOutput C X) Z + tvDist (unifDist σ₂) (unifDist σ₂) :=
            tvDist_prodDist_le _ _ _ _
      _ = tvDist (condenseOutput C X) Z := by
            rw [(tvDist_eq_zero_iff _ _).mpr rfl, add_zero]
      _ ≤ ε₁ := hZtv
  have hstep2 : tvDist (condenseOutput Ext Z) (unifDist γ) ≤ ε₂ := hExt Z hZk'
  exact le_trans (tvDist_triangle _ _ _) (add_le_add hstep1 hstep2)

/-- **Condenser + Strong Extractor Composition Lemma (`condenser_comp_strongExtractor_snd`):**
Composing a `(k, k', ε₁)`-condenser `C` with a strong `(k', ε₂)`-extractor `Ext` guarantees that
`(U_{σ₂}, Ext(C(X, U_{σ₁}), U_{σ₂}))` is `(ε₁ + ε₂)`-close to `unifDist (σ₂ × γ)`. -/
theorem condenser_comp_strongExtractor_snd {α σ₁ β σ₂ γ : Type}
    [Fintype α] [Fintype σ₁] [Fintype β] [Fintype σ₂] [Fintype γ]
    [Nonempty σ₁] [Nonempty σ₂] [Nonempty γ] [DecidableEq β] [DecidableEq σ₂] [DecidableEq γ]
    {C : α → σ₁ → β} {Ext : β → σ₂ → γ} {k k' : Nat} {ε₁ ε₂ : ℚ}
    (hC : IsCondenser C k k' ε₁) (hExt : IsStrongExtractor Ext k' ε₂)
    (X : Dist α) (hX : HasMinEntropy X k) :
    tvDist
      (mapDist (fun p : α × (σ₁ × σ₂) => (p.2.2, compExt C Ext p.1 p.2))
        (prodDist X (unifDist (σ₁ × σ₂))))
      (unifDist (σ₂ × γ)) ≤ ε₁ + ε₂ := by
  obtain ⟨Z, hZk', hZtv⟩ := hC X hX
  have hcomp :
      mapDist (fun p : α × (σ₁ × σ₂) => (p.2.2, compExt C Ext p.1 p.2))
        (prodDist X (unifDist (σ₁ × σ₂))) =
      strongExtOutput Ext (condenseOutput C X) := by
    unfold strongExtOutput compExt
    rw [← mapDist_condense_prod C X, mapDist_comp]
  rw [hcomp]
  have hstep1 :
      tvDist (strongExtOutput Ext (condenseOutput C X)) (strongExtOutput Ext Z) ≤ ε₁ := by
    unfold strongExtOutput
    calc
      tvDist (mapDist (fun p : β × σ₂ => (p.2, Ext p.1 p.2)) (prodDist (condenseOutput C X) (unifDist σ₂)))
          (mapDist (fun p : β × σ₂ => (p.2, Ext p.1 p.2)) (prodDist Z (unifDist σ₂)))
          ≤ tvDist (prodDist (condenseOutput C X) (unifDist σ₂)) (prodDist Z (unifDist σ₂)) :=
            tvDist_mapDist_le _ _ _
      _ ≤ tvDist (condenseOutput C X) Z + tvDist (unifDist σ₂) (unifDist σ₂) :=
            tvDist_prodDist_le _ _ _ _
      _ = tvDist (condenseOutput C X) Z := by
            rw [(tvDist_eq_zero_iff _ _).mpr rfl, add_zero]
      _ ≤ ε₁ := hZtv
  have hstep2 : tvDist (strongExtOutput Ext Z) (unifDist (σ₂ × γ)) ≤ ε₂ := hExt Z hZk'
  exact le_trans (tvDist_triangle _ _ _) (add_le_add hstep1 hstep2)

end CondenserExtractorComposition

/-! ## Section 4: Headline Theorem — Explicit GUV Parvaresh–Vardy Condenser & Extractor -/

section GUVHeadlineTheorem

/-- Binary-alphabet lossless condenser derived from any irreducible polynomial `E` of degree `n`
over a finite field `F` of cardinality `2 ^ r` (`q = 2 ^ r`), via explicit cardinality equivalences
between `Fin (n * r) → Bool ≃ MsgPoly F n`, `Fin r → Bool ≃ F`, and
`F × (Fin m → F) ≃ Fin ((m + 1) * r) → Bool`. -/
noncomputable def pvBinaryCondenserOfField {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r m : Nat} (hcard : Fintype.card F = 2 ^ r)
    (E : Polynomial F) (b : Nat) :
    (Fin (E.natDegree * r) → Bool) → (Fin r → Bool) → (Fin ((m + 1) * r) → Bool) :=
  let eL : (Fin (E.natDegree * r) → Bool) ≃ MsgPoly F E.natDegree :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, MsgPoly, hcard]
      rw [← pow_mul, mul_comm])
  let eD : (Fin r → Bool) ≃ F :=
    Fintype.equivOfCardEq (by simp [hcard])
  let eR : (F × (Fin m → F)) ≃ (Fin ((m + 1) * r) → Bool) :=
    Fintype.equivOfCardEq (by
      rw [card_pvRight, hcard]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul, mul_comm])
  fun x s => eR (pvNeighbor E (2 ^ b) m (eL x) (eD s))

/-- **Binary-Alphabet GUV Parvaresh–Vardy Lossless Condenser:**
Over any finite field `F` of size `2 ^ r` and irreducible `E : Polynomial F` of degree `n`, for any
`1 ≤ b ≤ r` and `m : Nat` satisfying `((n - 1) * (2 ^ b - 1) * m : ℚ) ≤ ε₁ * 2 ^ r`,
`pvBinaryCondenserOfField` is an exact lossless `(b * m, b * m + r, ε₁)`-condenser mapping
`n * r`-bit sources with seed `r` bits into `(m + 1) * r`-bit outputs (zero entropy loss). -/
theorem guv09_pv_binary_lossless_condenser {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r m b : Nat} (hcard : Fintype.card F = 2 ^ r)
    {E : Polynomial F} (hE : Irreducible E)
    (hbr : b ≤ r) {ε₁ : ℚ}
    (hε₁ : (((E.natDegree - 1) * (2 ^ b - 1) * m : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ r) :
    IsCondenser (pvBinaryCondenserOfField hcard E b (m := m)) (b * m) (b * m + r) ε₁ := by
  have hcond_field : IsCondenser (pvNeighbor (n := E.natDegree) E (2 ^ b) m) (b * m) (b * m + r) ε₁ := by
    intro X hX
    have hh1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hhq : 2 ^ b ≤ Fintype.card F := by
      rw [hcard]
      exact Nat.pow_le_pow_right (by omega) hbr
    have hK1 : 1 ≤ 2 ^ (b * m) := Nat.one_le_pow _ 2 (by omega)
    have hKeq : 2 ^ (b * m) = (2 ^ b) ^ m := by rw [← pow_mul]
    have hcard_q : (Fintype.card F : ℚ) = (2 : ℚ) ^ r := by rw [hcard]; push_cast; rfl
    have hε' : (((E.natDegree - 1) * (2 ^ b - 1) * m : Nat) : ℚ) ≤ ε₁ * (Fintype.card F : ℚ) := by
      rw [hcard_q]; exact hε₁
    have hX' : HasMaxProb X ((1 : ℚ) / ((2 ^ (b * m) : Nat) : ℚ)) := by
      simpa [HasMinEntropy] using hX
    obtain ⟨Z, hZmax, hZtv⟩ :=
      guv09_pv_lossless_condenser hE hh1 hhq hK1 (le_of_eq hKeq) hε' X hX'
    refine ⟨Z, ?_, hZtv⟩
    have hpow : ((2 ^ (b * m) : Nat) : ℚ) * (Fintype.card F : ℚ) = (2 : ℚ) ^ (b * m + r) := by
      rw [hcard_q]
      push_cast
      rw [pow_add]
    rw [hpow] at hZmax
    exact hZmax
  have h1 := hcond_field.transport
    (Fintype.equivOfCardEq (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, MsgPoly, hcard]
      rw [← pow_mul, mul_comm]) : (Fin (E.natDegree * r) → Bool) ≃ MsgPoly F E.natDegree)
    (Fintype.equivOfCardEq (by simp [hcard]) : (Fin r → Bool) ≃ F)
    (Fintype.equivOfCardEq (by
      rw [card_pvRight, hcard]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul, mul_comm]) : (F × (Fin m → F)) ≃ (Fin ((m + 1) * r) → Bool))
  exact h1

/-- **Headline Theorem (`guv09_pv_condenser_and_extractor` — GUV 2009 Single-Step PV + LHL):**
For every `r ≥ 1`, `n ≥ 1`, `1 ≤ b ≤ r`, `m : Nat`, `ε₁ : ℚ`, `outLen : Nat`, and `t : Nat`
satisfying:
- `((n - 1) * (2 ^ b - 1) * m : ℚ) ≤ ε₁ * 2 ^ r` (field size `q = 2 ^ r ≥ (n - 1)(h - 1)m / ε₁`),
- `outLen + 2 * t ≤ b * m + r` (extracting up to the full condensed min-entropy `k + r - 2t`),

there unconditionally exist:
1. a finite field `F = GaloisField 2 r` (`|F| = 2 ^ r`) and an irreducible polynomial `E : Polynomial F`
   of degree `n`;
2. an explicit lossless `(b * m, b * m + r, ε₁)`-condenser
   `C_PV : (Fin (n * r) → Bool) → (Fin r → Bool) → (Fin ((m + 1) * r) → Bool)` with condenser seed
   length `d₁ = r` bits;
3. an explicit `(b * m, ε₁ + 1 / 2 ^ (t + 1))`-extractor
   `Ext_GUV : (Fin (n * r) → Bool) → (Fin (r + ((m + 1) * r + 2 * outLen)) → Bool) → (Fin outLen → Bool)`
   obtained by composing `C_PV` with the Toeplitz Leftover Hash Lemma on the condensed output.

**Scope note:** This formalizes the single-step Parvaresh–Vardy lossless condenser (`d₁ = r` bits)
composed with Toeplitz LHL on the condensed `(m + 1) * r`-bit output (reducing LHL seed from
`n * r + 2 * outLen` to `(m + 1) * r + 2 * outLen`). The multi-round recursive `O(log(n / ε))`
extractor bootstrap (GUV Section 4.3 / Theorem 1.5) is a separate recursive layer beyond this
single-step composition. -/
theorem guv09_pv_condenser_and_extractor {r n b m outLen t : Nat} {ε₁ : ℚ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hbr : b ≤ r)
    (hε₁ : (((n - 1) * (2 ^ b - 1) * m : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ r)
    (hout : outLen + 2 * t ≤ b * m + r) :
    (∃ E : Polynomial (GaloisField 2 r), Irreducible E ∧ E.natDegree = n) ∧
    ∃ (C_PV : (Fin (n * r) → Bool) → (Fin r → Bool) → (Fin ((m + 1) * r) → Bool))
      (Ext_GUV : (Fin (n * r) → Bool) →
        (Fin (r + ((m + 1) * r + 2 * outLen)) → Bool) → (Fin outLen → Bool)),
      IsCondenser C_PV (b * m) (b * m + r) ε₁ ∧
      IsExtractor Ext_GUV (b * m) (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  obtain ⟨E, hE, hdeg⟩ := exists_irreducible_galoisField 2 r n hr hn
  refine ⟨⟨E, hE, hdeg⟩, ?_⟩
  have hcard : Fintype.card (GaloisField 2 r) = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 r (by omega)
  have hεE : (((E.natDegree - 1) * (2 ^ b - 1) * m : Nat) : ℚ) ≤ ε₁ * (2 : ℚ) ^ r := by
    rw [hdeg]; exact hε₁
  have hC0 := guv09_pv_binary_lossless_condenser hcard hE hbr hεE
  let eIn : (Fin (n * r) → Bool) ≃ (Fin (E.natDegree * r) → Bool) :=
    Fintype.equivOfCardEq (by rw [hdeg])
  let C_PV : (Fin (n * r) → Bool) → (Fin r → Bool) → (Fin ((m + 1) * r) → Bool) :=
    fun x s => pvBinaryCondenserOfField hcard E b (m := m) (eIn x) s
  have hC : IsCondenser C_PV (b * m) (b * m + r) ε₁ :=
    hC0.transport eIn (Equiv.refl _) (Equiv.refl _)
  have hLHL : IsExtractor
      (fun (z : Fin ((m + 1) * r) → Bool)
           (s : (Fin (outLen + (m + 1) * r) → Bool) × (Fin outLen → Bool)) =>
        toeplitzHash (m := outLen) (n := (m + 1) * r) s z)
      (b * m + r) ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
    (toeplitzLHL_isStrongExtractor (inLen := (m + 1) * r) (outLen := outLen) hout).toExtractor
  have hComp := condenser_comp_extractor hC hLHL
  let eSeed : (Fin (r + ((m + 1) * r + 2 * outLen)) → Bool) ≃
      ((Fin r → Bool) × ((Fin (outLen + (m + 1) * r) → Bool) × (Fin outLen → Bool))) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_add, ← pow_add]
      congr 1
      omega)
  let Ext_GUV : (Fin (n * r) → Bool) →
      (Fin (r + ((m + 1) * r + 2 * outLen)) → Bool) → (Fin outLen → Bool) :=
    fun x s => compExt C_PV (fun z s₂ => toeplitzHash (m := outLen) (n := (m + 1) * r) s₂ z) x (eSeed s)
  have hExt : IsExtractor Ext_GUV (b * m) (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
    hComp.transport (Equiv.refl _) eSeed (Equiv.refl _)
  exact ⟨C_PV, Ext_GUV, hC, hExt⟩

/-- Concrete non-vacuous binary witness of `guv09_pv_condenser_and_extractor`:
with `r = 10`, `n = 8`, `b = 2`, `m = 4`, `ε₁ = 1 / 8`, `outLen = 10`, `t = 4`,
the input length is `N = 80` bits, source min-entropy `k = 8` bits, condenser seed `d₁ = 10` bits,
condensed output length `50` bits with lossless min-entropy `k' = 18` bits, extracting `10` bits
with total error `1 / 8 + 1 / 32 = 5 / 32`. -/
theorem guv09_pv_concrete_binary_witness :
    ∃ (C_PV : (Fin 80 → Bool) → (Fin 10 → Bool) → (Fin 50 → Bool))
      (Ext_GUV : (Fin 80 → Bool) → (Fin 80 → Bool) → (Fin 10 → Bool)),
      IsCondenser C_PV 8 18 ((1 : ℚ) / 8) ∧
      IsExtractor Ext_GUV 8 ((5 : ℚ) / 32) := by
  have h := guv09_pv_condenser_and_extractor
    (r := 10) (n := 8) (b := 2) (m := 4) (outLen := 10) (t := 4) (ε₁ := (1 : ℚ) / 8)
    (by omega) (by omega) (by omega) (by norm_num) (by omega)
  obtain ⟨_, C_PV, Ext_GUV, hC, hExt⟩ := h
  have h532 : (1 : ℚ) / 8 + (1 : ℚ) / (2 : ℚ) ^ (4 + 1) = (5 : ℚ) / 32 := by norm_num
  rw [h532] at hExt
  exact ⟨C_PV, Ext_GUV, hC, hExt⟩

end GUVHeadlineTheorem

/-! ## Section 5: Impossibility & Seed-Length Lower Bounds (RTZ Contrast) -/

section LowerBounds

/-- **Impossibility of Deterministic Extractors (`d = 0`):**
For any `N ≥ 1`, `outLen ≥ 1`, and ANY deterministic function
`f : (Fin N → Bool) → (Fin outLen → Bool)`, there exists a flat `(N - 1)`-source
`X : Dist (Fin N → Bool)` (`HasMinEntropy X (N - 1)`, missing only 1 bit of entropy) such that
`1 / 2 ≤ tvDist (mapDist f X) (unifDist (Fin outLen → Bool))`. -/
theorem no_deterministic_extractor {N outLen : Nat} (hN : 1 ≤ N) (hOut : 1 ≤ outLen)
    (f : (Fin N → Bool) → (Fin outLen → Bool)) :
    ∃ X : Dist (Fin N → Bool),
      HasMinEntropy X (N - 1) ∧
      (1 : ℚ) / 2 ≤ tvDist (mapDist f X) (unifDist (Fin outLen → Bool)) := by
  let idx0 : Fin outLen := ⟨0, by omega⟩
  let S0 : Finset (Fin N → Bool) := Finset.univ.filter fun x => f x idx0 = false
  let S1 : Finset (Fin N → Bool) := Finset.univ.filter fun x => f x idx0 = true
  have hpart : S0.card + S1.card = 2 ^ N := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S0, S1]
      cases f x idx0 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp
  have hpow : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ k => simp [pow_succ]; ring
  have hmaj : ∃ (b : Bool) (S : Finset (Fin N → Bool)),
      S.card = 2 ^ (N - 1) ∧ ∀ x ∈ S, f x idx0 = b := by
    by_cases h0 : 2 ^ (N - 1) ≤ S0.card
    · obtain ⟨S, hSS0, hScard⟩ := Finset.exists_subset_card_eq h0
      exact ⟨false, S, hScard, fun x hx => (Finset.mem_filter.mp (hSS0 hx)).2⟩
    · have h1 : 2 ^ (N - 1) ≤ S1.card := by omega
      obtain ⟨S, hSS1, hScard⟩ := Finset.exists_subset_card_eq h1
      exact ⟨true, S, hScard, fun x hx => (Finset.mem_filter.mp (hSS1 hx)).2⟩
  obtain ⟨b, S, hScard, hSb⟩ := hmaj
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact Nat.pos_of_ne_zero (by positivity))
  refine ⟨unifOn S hSne, ?_, ?_⟩
  · have hmax := unifOn_hasMaxProb S hSne
    rw [hScard] at hmax
    simpa [HasMinEntropy] using hmax
  · let E : (Fin outLen → Bool) → Bool := fun y => y idx0 == b
    have hprob_f : probEvent (mapDist f (unifOn S hSne)) E = 1 := by
      rw [probEvent_mapDist]
      unfold probEvent
      rw [← (unifOn S hSne).sum_one]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · simp [E, hSb x hx]
      · simp [hx]
    have hprob_u : probEvent (unifDist (Fin outLen → Bool)) E = (1 : ℚ) / 2 := by
      unfold probEvent unifDist
      dsimp only
      let flip : (Fin outLen → Bool) ≃ (Fin outLen → Bool) :=
        { toFun := fun y i => if i = idx0 then !y i else y i
          invFun := fun y i => if i = idx0 then !y i else y i
          left_inv := fun y => by funext i; dsimp only; split_ifs <;> simp
          right_inv := fun y => by funext i; dsimp only; split_ifs <;> simp }
      have hcomp :
          (∑ y : Fin outLen → Bool, if E y = true then (Fintype.card (Fin outLen → Bool) : ℚ)⁻¹ else 0) =
            ∑ y : Fin outLen → Bool, if (!E y) = true then (Fintype.card (Fin outLen → Bool) : ℚ)⁻¹ else 0 := by
        refine (Equiv.sum_comp flip _).symm.trans ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        have hflipE : E (flip y) = !E y := by
          simp only [E, flip, Equiv.coe_fn_mk, ↓reduceIte]
          cases y idx0 <;> cases b <;> rfl
        rw [hflipE]
      have hcompl := probEvent_compl (unifDist (Fin outLen → Bool)) E
      unfold probEvent unifDist at hcompl
      dsimp only at hcompl
      linarith
    have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
      (mapDist f (unifOn S hSne)) (unifDist (Fin outLen → Bool)) E)).2
    rw [hprob_f, hprob_u] at hdiff
    linarith

/-- **Radhakrishnan–Ta-Shma (`log₂(N - k)`) Seed-Length Lower Bound for Strong Extractors:**
For every strong `(k, ε)`-extractor
`Ext : (Fin N → Bool) → (Fin d → Bool) → (Fin r → Bool)` with `1 ≤ r` output bits and error
`ε < 1 - 1 / 2 ^ r` (in particular any `ε < 1 / 2`), the seed length `d` MUST satisfy
`N - k < r * 2 ^ d` (so for `r = 1`, `2 ^ d > N - k`, i.e., `d ≥ log₂(N - k + 1)`). -/
theorem rtz_strong_extractor_seed_lower_bound {N d r k : Nat} {ε : ℚ}
    (hr : 1 ≤ r) (hε : ε < 1 - (1 : ℚ) / (2 : ℚ) ^ r)
    (Ext : (Fin N → Bool) → (Fin d → Bool) → (Fin r → Bool))
    (hExt : IsStrongExtractor Ext k ε) :
    N - k < r * 2 ^ d := by
  by_contra hge
  push Not at hge
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
  have hmul : 1 ≤ r * 2 ^ d := Nat.mul_pos hr h2pos
  have hkN : k + r * 2 ^ d ≤ N := by omega
  let Fset := (Fin d → Bool) → (Fin r → Bool)
  let fiber : Fset → Finset (Fin N → Bool) := fun g =>
    Finset.univ.filter fun x : Fin N → Bool => (fun s => Ext x s) = g
  have hsum_fibers : ∑ g : Fset, (fiber g).card = 2 ^ N := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin N → Bool => (fun s => Ext x s))
      (s := (Finset.univ : Finset (Fin N → Bool)))
      (t := (Finset.univ : Finset Fset))
      (fun x _ => Finset.mem_univ _)
    have h2 : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by simp
    rw [← h2]
    exact h1.symm
  have hcard_Fset : Fintype.card Fset = 2 ^ (r * 2 ^ d) := by
    simp only [Fset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul]
  have hexists_big : ∃ g : Fset, 2 ^ k ≤ (fiber g).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ g : Fset, (fiber g).card < ∑ _g : Fset, 2 ^ k := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hall g
    rw [hsum_fibers, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_Fset] at hlt
    have hpow : 2 ^ (r * 2 ^ d) * 2 ^ k ≤ 2 ^ N := by
      rw [← pow_add, add_comm]
      exact Nat.pow_le_pow_right (by omega) hkN
    omega
  obtain ⟨g, hg⟩ := hexists_big
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hg
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact Nat.pos_of_ne_zero (by positivity))
  have hXmin : HasMinEntropy (unifOn S hSne) k := by
    have hmax := unifOn_hasMaxProb S hSne
    rw [hScard] at hmax
    simpa [HasMinEntropy] using hmax
  let E : (Fin d → Bool) × (Fin r → Bool) → Bool := fun p => decide (p.2 = g p.1)
  have hprob_ext : probEvent (strongExtOutput Ext (unifOn S hSne)) E = 1 := by
    unfold strongExtOutput
    rw [probEvent_mapDist]
    unfold probEvent prodDist unifDist
    dsimp only
    rw [← (prodDist (unifOn S hSne) (unifDist (Fin d → Bool))).sum_one]
    unfold prodDist unifDist
    dsimp only
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hx : p.1 ∈ S
    · have hgx : (fun s => Ext p.1 s) = g := (Finset.mem_filter.mp (hSsub hx)).2
      have hEq : Ext p.1 p.2 = g p.2 := congrFun hgx p.2
      simp [E, hEq]
    · simp [hx]
  have hprob_unif : probEvent (unifDist ((Fin d → Bool) × (Fin r → Bool))) E =
      (1 : ℚ) / (2 : ℚ) ^ r := by
    unfold probEvent unifDist
    dsimp only
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : Fin d → Bool,
        (∑ y : Fin r → Bool, if E (s, y) = true then
          (Fintype.card ((Fin d → Bool) × (Fin r → Bool)) : ℚ)⁻¹ else 0) =
        (Fintype.card ((Fin d → Bool) × (Fin r → Bool)) : ℚ)⁻¹ := by
      intro s
      have hiff : ∀ y : Fin r → Bool, (E (s, y) = true) ↔ y = g s := fun y => by simp [E]
      simp_rw [hiff]
      simp [Finset.sum_ite_eq']
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    have hd_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
    have hr_ne : (2 : ℚ) ^ r ≠ 0 := by positivity
    field_simp [hd_ne, hr_ne]
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
    (strongExtOutput Ext (unifOn S hSne)) (unifDist ((Fin d → Bool) × (Fin r → Bool))) E)).2
  rw [hprob_ext, hprob_unif] at hdiff
  have hle := hExt (unifOn S hSne) hXmin
  linarith

/-- **Min-Entropy Conservation Lower Bound:**
For every `(k, ε)`-extractor `Ext : (Fin N → Bool) → (Fin d → Bool) → (Fin r → Bool)` with `k ≤ N`,
`1 - (2 : ℚ) ^ (k + d) / (2 : ℚ) ^ r ≤ ε`. In particular, whenever `ε < 1 / 2`, an extractor can
output at most `r ≤ k + d` bits. -/
theorem extractor_minEntropy_conservation {N d r k : Nat} {ε : ℚ}
    (hkN : k ≤ N)
    (Ext : (Fin N → Bool) → (Fin d → Bool) → (Fin r → Bool))
    (hExt : IsExtractor Ext k ε) :
    1 - (2 : ℚ) ^ (k + d) / (2 : ℚ) ^ r ≤ ε := by
  have hle_univ : 2 ^ k ≤ (Finset.univ : Finset (Fin N → Bool)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) hkN
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hle_univ
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact Nat.pos_of_ne_zero (by positivity))
  have hXmin : HasMinEntropy (unifOn S hSne) k := by
    have hmax := unifOn_hasMaxProb S hSne
    rw [hScard] at hmax
    simpa [HasMinEntropy] using hmax
  let img : Finset (Fin r → Bool) := neighborSet Ext S
  have himg_card : img.card ≤ 2 ^ (k + d) := by
    unfold img neighborSet
    calc
      (S.biUnion fun x => Finset.univ.image (Ext x)).card
          ≤ ∑ x ∈ S, (Finset.univ.image (Ext x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (Finset.univ : Finset (Fin d → Bool)).card :=
            Finset.sum_le_sum fun x _ => Finset.card_image_le
      _ = S.card * 2 ^ d := by simp [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ (k + d) := by rw [hScard, pow_add]
  let E : (Fin r → Bool) → Bool := fun y => decide (y ∈ img)
  have hprob_ext : probEvent (condenseOutput Ext (unifOn S hSne)) E = 1 := by
    unfold probEvent
    rw [← (condenseOutput Ext (unifOn S hSne)).sum_one]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ img
    · simp [E, hy]
    · simp only [E, hy, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [condenseOutput_apply]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hx : x ∈ S
      · have hne : Ext x s ≠ y := fun heq => hy ((mem_neighborSet_iff Ext S y).mpr ⟨x, hx, s, heq⟩)
        simp [hne]
      · simp [hx]
  have hprob_unif : probEvent (unifDist (Fin r → Bool)) E ≤ (2 : ℚ) ^ (k + d) / (2 : ℚ) ^ r := by
    unfold probEvent unifDist
    dsimp only
    have hiff : ∀ y : Fin r → Bool, (E y = true) ↔ y ∈ img := fun y => by simp [E]
    simp_rw [hiff]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast himg_card) (by positivity)
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist
    (condenseOutput Ext (unifOn S hSne)) (unifDist (Fin r → Bool)) E)).2
  rw [hprob_ext] at hdiff
  have hle := hExt (unifOn S hSne) hXmin
  linarith

end LowerBounds

end PNP.GUV09CondenserAndExtractorTheorem
