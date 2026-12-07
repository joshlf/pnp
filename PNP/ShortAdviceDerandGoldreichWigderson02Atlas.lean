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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GW02RarelyWrongAndShortAdviceCore
import PNP.GW02PairwiseExtractorAndAvgBPPDerandCore
import PNP.GW02SharpnessAndWitnessTheorem
import PNP.GUV09UnbalancedExpanderCore
import PNP.Nisan91AC0DesignCore
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Goldreich–Wigderson (2002): Short-Advice Rarely-Wrong Derandomization Atlas

This module integrates the formalization of Oded Goldreich and Avi Wigderson, *"Derandomization
That Is Rarely Wrong from Short Advice That Is Typically Good"*, *RANDOM 2002*, LNCS 2483,
pp. 209–223, Springer, 2002 (`doi:10.1007/3-540-45726-7_17`), into the public `PNP` complexity
atlas via five structural bridges and a unified Atlas theorem:

1. **Bridge 1 — Explicit `GUV09` Unbalanced Expander & Lossless Condenser Extractors
   (`PNP.GUV09UnbalancedExpanderCore`):**
   Proves `condenser_comp_extractor_isSeededExtractor` (composing any lossless condenser with any
   seeded extractor yields a seeded extractor with additive error `ε₁ + ε₂`), plugs
   `GUV09UnbalancedExpanderCore.expander_to_lossless_condenser` directly into GW02 Theorem 1
   (`gw02_guv09_expander_rarely_wrong_derand`), and pairs this with the explicit Parvaresh–Vardy
   lossless condenser `GUV09UnbalancedExpanderCore.guv09_pv_lossless_condenser`.
2. **Bridge 2 — Nisan (1991) `AC⁰` PRGs vs. GW02 Extractor Derandomization
   (`PNP.Nisan91AC0DesignCore`):**
   Proves `prg_derandomizes_typical_good_advice_worst_case`: any PRG `G : {0,1}^t → {0,1}^m`
   fooling the bad-advice predicate with advantage `distAdv ≤ ε` (`δ + ε < 1 / 2`) yields a
   **worst-case `0`-error** deterministic majority simulator over seeds `z ∈ {0,1}^t`, contrasted
   with GW02's unconditional input-as-source rarely-wrong derandomization and paired with
   `Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor`.
3. **Bridge 3 — Typically-Good Short Advice vs. Arbitrary Non-Uniform `P/poly`
   (`PNP.ConstructiveKarpLipton`):**
   Shows exact `ComputesSlice` circuits yield `0`-advice, `0`-error deterministic deciders
   (`circuit_gives_zero_advice_exact_decider`), contrasts GW02's unconditional short-advice
   rarely-wrong collapse against single-advice failure (`gw02_single_good_advice_insufficient`),
   and pairs with constructive Shannon lower bounds (`shannon_hard_slice`,
   `diagonalHardLang_not_inPPoly`).
4. **Bridge 4 — Regular Finite-Automata Languages Inside `0`-Error, `0`-Advice Deterministic `P`
   (`PNP.FiniteAutomata`):**
   Places every finite-list DFA language `FiniteAutomata.decideWord ws` inside `0`-bit typically-good
   advice (`δ = 0`) and `0`-error deterministic simulation (`ε = 0`), paired with
   `FiniteAutomata.list_language_regular` and `FiniteAutomata.decideWord_iff`.
5. **Bridge 5 — Grand Barrier & Constructive Separation Atlas Synthesis
   (`PNP.GrandBarrierSynthesis`) & Unified Atlas (`gw02_short_advice_derand_atlas`):**
   Unites GW02 Flagship Theorems 1–3, all sharpness contrasts, all four `decide`-checked witnesses,
   the constructive active-variable SAT equivalence and Shannon non-uniform lower bound
   (`unconditional_constructive_separations_choice_free`), and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`), isolating `[FFL.Entailment.Consistent Peano]`
   strictly to Bridge 5 and the unified Atlas theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ShortAdviceDerandGoldreichWigderson02Atlas

open scoped BigOperators
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.NisanZuckermanExtractorCore
open PNP.GW02RarelyWrongAndShortAdviceCore
open PNP.GW02PairwiseExtractorAndAvgBPPDerandCore
open PNP.GW02SharpnessAndWitnessTheorem
open PNP.GUV09UnbalancedExpanderCore
open PNP.Nisan91AC0DesignCore
open PNP.ConstructiveKarpLipton
open PNP.FiniteAutomata

/-! ## Bridge 1: Explicit `GUV09` Unbalanced Expanders & Lossless Condensers -/

section BridgeGUV09

/-- Composed extractor `compCondExt C Ext₂ x (s₁, s₂) := Ext₂ (C x s₁) s₂` chaining a condenser
`C : α → σ₁ → β` into a seeded extractor `Ext₂ : β → σ₂ → γ`. -/
def compCondExt {α σ₁ β σ₂ γ : Type} (C : α → σ₁ → β) (Ext₂ : β → σ₂ → γ)
    (x : α) (s : σ₁ × σ₂) : γ :=
  Ext₂ (C x s.1) s.2

/-- Exact pushforward composition identity: `extOutput (compCondExt C Ext₂) X =
extOutput Ext₂ (condenseOutput C X)`. -/
theorem extOutput_compCondExt {α σ₁ β σ₂ γ : Type}
    [Fintype α] [Fintype σ₁] [Fintype β] [Fintype σ₂] [Fintype γ]
    [Nonempty σ₁] [Nonempty σ₂] [DecidableEq β] [DecidableEq γ]
    (C : α → σ₁ → β) (Ext₂ : β → σ₂ → γ) (X : Dist α) :
    extOutput (compCondExt C Ext₂) X = extOutput Ext₂ (condenseOutput C X) := by
  ext y
  unfold extOutput mapDist prodDist compCondExt
  simp_rw [unifDist_apply, condenseOutput_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hS : (Fintype.card (σ₁ × σ₂) : ℚ)⁻¹ =
      (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹ := by
    rw [Fintype.card_prod]
    push_cast
    rw [mul_inv]
  have hlhs :
      (∑ x : α, ∑ s : σ₁ × σ₂,
          if Ext₂ (C x s.1) s.2 = y then X.p x * (Fintype.card (σ₁ × σ₂) : ℚ)⁻¹ else 0) =
        ∑ x : α, ∑ s₁ : σ₁, ∑ s₂ : σ₂,
          if Ext₂ (C x s₁) s₂ = y then
            X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
          else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    rw [hS]; split_ifs <;> ring
  have hrhs :
      (∑ b : β, ∑ s₂ : σ₂,
          if Ext₂ b s₂ = y then
            (∑ x : α, ∑ s₁ : σ₁, if C x s₁ = b then X.p x * (Fintype.card σ₁ : ℚ)⁻¹ else 0) *
              (Fintype.card σ₂ : ℚ)⁻¹
          else 0) =
        ∑ x : α, ∑ s₁ : σ₁, ∑ s₂ : σ₂,
          if Ext₂ (C x s₁) s₂ = y then
            X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
          else 0 := by
    have hinner : ∀ b : β, ∀ s₂ : σ₂,
        (if Ext₂ b s₂ = y then
          (∑ x : α, ∑ s₁ : σ₁, if C x s₁ = b then X.p x * (Fintype.card σ₁ : ℚ)⁻¹ else 0) *
            (Fintype.card σ₂ : ℚ)⁻¹
        else 0) =
          ∑ x : α, ∑ s₁ : σ₁,
            if C x s₁ = b ∧ Ext₂ b s₂ = y then
              X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
            else 0 := fun b s₂ => by
      by_cases hy : Ext₂ b s₂ = y
      · simp only [hy, ↓reduceIte, and_true, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        split_ifs <;> ring
      · simp [hy]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hswap :
        (∑ s₂ : σ₂, ∑ b : β, ∑ x : α, ∑ s₁ : σ₁,
            if C x s₁ = b ∧ Ext₂ b s₂ = y then
              X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
            else 0) =
          ∑ x : α, ∑ s₁ : σ₁, ∑ s₂ : σ₂, ∑ b : β,
            if C x s₁ = b ∧ Ext₂ b s₂ = y then
              X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
            else 0 := by
      have h1 : ∀ s₂ : σ₂,
          (∑ b : β, ∑ x : α, ∑ s₁ : σ₁,
              if C x s₁ = b ∧ Ext₂ b s₂ = y then
                X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
              else 0) =
            ∑ x : α, ∑ s₁ : σ₁, ∑ b : β,
              if C x s₁ = b ∧ Ext₂ b s₂ = y then
                X.p x * (Fintype.card σ₁ : ℚ)⁻¹ * (Fintype.card σ₂ : ℚ)⁻¹
              else 0 := fun s₂ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s₁ _ =>
      Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.sum_eq_single (C x s₁)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ (C x s₁)) hmem
  rw [hlhs, hrhs]

/-- **Condenser-Extractor Composition (`condenser_comp_extractor_isSeededExtractor`):**
Chaining a lossless `(k, k', ε₁)`-condenser `C` into a `(k', ε₂)`-seeded extractor `Ext₂` yields
a `(k, ε₁ + ε₂)`-seeded extractor `compCondExt C Ext₂`. -/
theorem condenser_comp_extractor_isSeededExtractor {α σ₁ β σ₂ γ : Type}
    [Fintype α] [Fintype σ₁] [Fintype β] [Fintype σ₂] [Fintype γ]
    [Nonempty σ₁] [Nonempty σ₂] [Nonempty γ] [DecidableEq β] [DecidableEq γ]
    (C : α → σ₁ → β) (Ext₂ : β → σ₂ → γ) {k k' : Nat} {ε₁ ε₂ : ℚ}
    (hC : ∀ X : Dist α, HasMinEntropy X k →
      ∃ Z : Dist β, HasMinEntropy Z k' ∧ tvDist (condenseOutput C X) Z ≤ ε₁)
    (hExt₂ : IsSeededExtractor Ext₂ k' ε₂) :
    IsSeededExtractor (compCondExt C Ext₂) k (ε₁ + ε₂) := by
  intro X hX
  obtain ⟨Z, hZk', hZtv⟩ := hC X hX
  rw [extOutput_compCondExt]
  have htri := tvDist_triangle (extOutput Ext₂ (condenseOutput C X))
    (extOutput Ext₂ Z) (unifDist γ)
  have h1 : tvDist (extOutput Ext₂ (condenseOutput C X)) (extOutput Ext₂ Z) ≤ ε₁ := by
    have hdp := tvDist_mapDist_le (fun p : β × σ₂ => Ext₂ p.1 p.2)
      (prodDist (condenseOutput C X) (unifDist σ₂)) (prodDist Z (unifDist σ₂))
    have hprod := tvDist_prodDist_le (condenseOutput C X) Z (unifDist σ₂) (unifDist σ₂)
    rw [(tvDist_eq_zero_iff (unifDist σ₂) (unifDist σ₂)).mpr rfl, add_zero] at hprod
    exact le_trans hdp (le_trans hprod hZtv)
  have h2 : tvDist (extOutput Ext₂ Z) (unifDist γ) ≤ ε₂ := hExt₂ Z hZk'
  linarith

/-- **GW02 × `GUV09` Unbalanced Expander Rarely-Wrong Derandomization:**
Every `(2^k, (1 - ε₁) * |σ₁|)`-unbalanced vertex expander `Γ : {0,1}^n → σ₁ → {0,1}^r`
(with `2^k * |σ₁| ≤ 2^r` and `2^{k'} ≤ 2^k * |σ₁|`) composes via
`GUV09UnbalancedExpanderCore.expander_to_lossless_condenser` with the explicit LHL extractor
`lhlExt r m` (`m + 2 * t ≤ k'`) to produce a `(k, ε₁ + 2^{-(t+1)})`-seeded extractor that
derandomizes ANY `m`-bit typically-good advice algorithm `A` (`δ + ε₁ + 2^{-(t+1)} < 1/2`) to
strictly fewer than `2 ^ k` bad inputs (`ErrorFracOnUniform < 2^k / 2^n`). -/
theorem gw02_guv09_expander_rarely_wrong_derand {n r m k k' t : Nat} {σ₁ : Type}
    [Fintype σ₁] [Nonempty σ₁]
    (Γ : (Fin n → Bool) → σ₁ → (Fin r → Bool))
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    {δ ε₁ : ℚ}
    (hcap : 2 ^ k * Fintype.card σ₁ ≤ 2 ^ r)
    (hk' : 2 ^ k' ≤ 2 ^ k * Fintype.card σ₁)
    (hmk' : m + 2 * t ≤ k')
    (hexp : IsVertexExpander Γ (2 ^ k) ((1 - ε₁) * (Fintype.card σ₁ : ℚ)))
    (hA : badAdviceFrac A L ≤ δ)
    (hthresh : δ + (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) < 1 / 2) :
    IsSeededExtractor (compCondExt Γ (lhlExt r m)) k (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) ∧
    (badInputSet (gw02DetAlg A (compCondExt Γ (lhlExt r m))) L).card < 2 ^ k ∧
    ErrorFracOnUniform (gw02DetAlg A (compCondExt Γ (lhlExt r m))) L n <
      (2 : ℚ) ^ k / (2 : ℚ) ^ n := by
  have hcond : ∀ X : Dist (Fin n → Bool), HasMinEntropy X k →
      ∃ Z : Dist (Fin r → Bool), HasMinEntropy Z k' ∧ tvDist (condenseOutput Γ X) Z ≤ ε₁ := by
    intro X hX
    have hK1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcap' : 2 ^ k * Fintype.card σ₁ ≤ Fintype.card (Fin r → Bool) := by
      simpa [Fintype.card_pi, Fintype.card_bool] using hcap
    have hX' : HasMaxProb X ((1 : ℚ) / ((2 ^ k : Nat) : ℚ)) := by
      simpa only [HasMinEntropy, Nat.cast_pow, Nat.cast_ofNat] using hX
    obtain ⟨Z, hZmax, hZtv⟩ := expander_to_lossless_condenser hK1 hcap' hexp X hX'
    refine ⟨Z, ?_, hZtv⟩
    intro y
    refine le_trans (hZmax y) ?_
    have hk'_q : (2 : ℚ) ^ k' ≤ ((2 ^ k : Nat) : ℚ) * (Fintype.card σ₁ : ℚ) := by
      exact_mod_cast hk'
    exact one_div_le_one_div_of_le (by positivity) hk'_q
  have hExt : IsSeededExtractor (compCondExt Γ (lhlExt r m)) k
      (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
    condenser_comp_extractor_isSeededExtractor Γ (lhlExt r m) hcond
      (gw02_lhl_explicit_extractor r m k' t hmk')
  exact ⟨hExt,
    gw02_extractor_bad_inputs_lt_two_pow_k A L (compCondExt Γ (lhlExt r m)) hA hExt hthresh,
    gw02_short_advice_to_rarely_wrong_derand A L (compCondExt Γ (lhlExt r m)) hA hExt hthresh⟩

/-- **Bridge 1 — `GUV09` Unbalanced Expander & Parvaresh–Vardy Lossless Condenser Bridge:**
Unites GW02's expander-to-extractor rarely-wrong derandomization with the explicit `GUV09`
Parvaresh–Vardy lossless condenser (`guv09_pv_lossless_condenser`). -/
theorem gw02_guv09_unbalanced_expander_bridge :
    (∀ {n r m k k' t : Nat} {σ₁ : Type} [Fintype σ₁] [Nonempty σ₁]
      (Γ : (Fin n → Bool) → σ₁ → (Fin r → Bool))
      (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) {δ ε₁ : ℚ},
      2 ^ k * Fintype.card σ₁ ≤ 2 ^ r →
      2 ^ k' ≤ 2 ^ k * Fintype.card σ₁ →
      m + 2 * t ≤ k' →
      IsVertexExpander Γ (2 ^ k) ((1 - ε₁) * (Fintype.card σ₁ : ℚ)) →
      badAdviceFrac A L ≤ δ →
      δ + (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) < 1 / 2 →
      (badInputSet (gw02DetAlg A (compCondExt Γ (lhlExt r m))) L).card < 2 ^ k ∧
      ErrorFracOnUniform (gw02DetAlg A (compCondExt Γ (lhlExt r m))) L n <
        (2 : ℚ) ^ k / (2 : ℚ) ^ n) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      {E : Polynomial F} (_hE : Irreducible E) {h m K : Nat},
      1 ≤ h → h ≤ Fintype.card F → 1 ≤ K → K ≤ h ^ m →
      ∀ {ε : ℚ},
        (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) ≤ ε * (Fintype.card F : ℚ) →
        ∀ (X : Dist (PNP.GUV09ParvareshVardyCodeCore.MsgPoly F E.natDegree)),
          HasMaxProb X ((1 : ℚ) / (K : ℚ)) →
          ∃ Z : Dist (F × (Fin m → F)),
            HasMaxProb Z ((1 : ℚ) / ((K : ℚ) * (Fintype.card F : ℚ))) ∧
            tvDist (condenseOutput (PNP.GUV09ParvareshVardyCodeCore.pvNeighbor E h m) X) Z ≤ ε) :=
  ⟨fun Γ A L _ _ hcap hk' hmk' hexp hA hthresh =>
    let h := gw02_guv09_expander_rarely_wrong_derand Γ A L hcap hk' hmk' hexp hA hthresh
    ⟨h.2.1, h.2.2⟩,
   fun hE _ _ _ hh hhq hK1 hK _ hε X hX =>
    guv09_pv_lossless_condenser hE hh hhq hK1 hK hε X hX⟩

end BridgeGUV09

/-! ## Bridge 2: Nisan (1991) PRGs vs. GW02 Rarely-Wrong Derandomization -/

section BridgeNisan91

/-- `Nisan91AC0DesignCore.unifProb E` equals `probEvent (unifDist (Fin m → Bool)) E`. -/
theorem nisan91_unifProb_eq_probEvent {m : Nat} (E : (Fin m → Bool) → Bool) :
    unifProb E = probEvent (unifDist (Fin m → Bool)) E := by
  unfold unifProb probEvent
  simp_rw [unifDist_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 ^ m : ℚ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]

/-- `Nisan91AC0DesignCore.genProb G E` equals `probEvent (unifDist (Fin t → Bool)) (fun z => E (G z))`. -/
theorem nisan91_genProb_eq_probEvent {t m : Nat}
    (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool) :
    genProb G E = probEvent (unifDist (Fin t → Bool)) (fun z => E (G z)) := by
  unfold genProb probEvent
  simp_rw [unifDist_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard : (Fintype.card (Fin t → Bool) : ℚ) = (2 ^ t : ℚ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]

/-- **PRG Worst-Case `0`-Error Derandomization of Typically-Good Advice:**
If a PRG `G : (Fin t → Bool) → (Fin m → Bool)` fools the bad-advice predicate of `(A, L)` with
distinguishing advantage `distAdv G (fun a => !isGoodAdvice A L a) ≤ ε` where `δ + ε < 1 / 2`,
then seed-enumerating majority vote `D_prg(x) := majority_{z} A(x, G(z))` decides `L` with
**ZERO errors on EVERY `x ∈ {0, 1}^n`** (`ErrorFracOnUniform D_prg L n = 0`).
In contrast, GW02 needs NO PRG hardness hypothesis — using the input `x` itself as an extractor
source yields unconditional rarely-wrong simulation (`|Bad| < 2^k`). -/
theorem prg_derandomizes_typical_good_advice_worst_case {n m t : Nat}
    (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
    (G : (Fin t → Bool) → (Fin m → Bool)) {δ ε : ℚ}
    (hA : badAdviceFrac A L ≤ δ)
    (hPRG : distAdv G (fun a => !isGoodAdvice A L a) ≤ ε)
    (hthresh : δ + ε < 1 / 2) :
    let D_prg : (Fin n → Bool) → Bool := fun x => majorityBool (fun z => A x (G z))
    (∀ x : Fin n → Bool, D_prg x = L x) ∧ ErrorFracOnUniform D_prg L n = 0 := by
  intro D_prg
  let Ebad : (Fin m → Bool) → Bool := fun a => !isGoodAdvice A L a
  have hunif : unifProb Ebad = badAdviceFrac A L := nisan91_unifProb_eq_probEvent Ebad
  have hgen_le : genProb G Ebad ≤ δ + ε := by
    have hdiff := (abs_le.mp hPRG).2
    linarith
  have hall : ∀ x : Fin n → Bool, D_prg x = L x := by
    intro x
    by_contra hne
    have hhalf := half_le_probEvent_disagree_of_majorityBool_ne
      (fun z : Fin t → Bool => A x (G z)) (L x) hne
    have hle_bad : probEvent (unifDist (Fin t → Bool)) (fun z => A x (G z) != L x) ≤
        probEvent (unifDist (Fin t → Bool)) (fun z => Ebad (G z)) := by
      unfold probEvent
      refine Finset.sum_le_sum fun z _ => ?_
      dsimp only
      by_cases hdis : (A x (G z) != L x) = true
      · have hneq : A x (G z) ≠ L x := by simpa [bne_iff_ne] using hdis
        have hbad : Ebad (G z) = true := by
          dsimp only [Ebad]
          cases hg : isGoodAdvice A L (G z) with
          | false => rfl
          | true => exact absurd ((isGoodAdvice_eq_true_iff A L (G z)).mp hg x) hneq
        simp [hdis, hbad]
      · by_cases hbad : Ebad (G z) = true
        · simp only [hdis, hbad, ↓reduceIte]; exact (unifDist (Fin t → Bool)).nonneg z
        · simp only [hdis, hbad, ↓reduceIte]; exact le_rfl
    rw [← nisan91_genProb_eq_probEvent] at hle_bad
    linarith
  exact ⟨hall, (errorFracOnUniform_eq_zero_iff D_prg L).mpr hall⟩

/-- **Bridge 2 — Nisan (1991) `AC⁰` PRG & Yao Hybrid Bridge:**
Pairs PRG-driven worst-case `0`-error derandomization of typically-good advice with GW02's
unconditional LHL rarely-wrong derandomization and Nisan's Yao next-bit predictor extraction
(`yao_hybrid_next_bit_predictor`). -/
theorem gw02_nisan91_prg_bridge :
    (∀ {n m t : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
      (G : (Fin t → Bool) → (Fin m → Bool)) {δ ε : ℚ},
      badAdviceFrac A L ≤ δ →
      distAdv G (fun a => !isGoodAdvice A L a) ≤ ε →
      δ + ε < 1 / 2 →
      (∀ x : Fin n → Bool, majorityBool (fun z => A x (G z)) = L x) ∧
      ErrorFracOnUniform (fun x => majorityBool (fun z => A x (G z))) L n = 0) ∧
    (∀ {t m : Nat} (_hm : 0 < m) (G : (Fin t → Bool) → (Fin m → Bool))
      (E : (Fin m → Bool) → Bool),
      ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
        distAdv G E / (m : ℚ) ≤
          genProb G (fun y => nextBitPred E flip i r₀ y == y i) - (1 : ℚ) / 2) :=
  ⟨fun A L G _ _ hA hPRG hthresh =>
    prg_derandomizes_typical_good_advice_worst_case A L G hA hPRG hthresh,
   fun hm G E => yao_hybrid_next_bit_predictor hm G E⟩

end BridgeNisan91

/-! ## Bridge 3: Typically-Good Short Advice vs. Arbitrary Non-Uniform `P/poly` -/

section BridgeConstructiveKarpLipton

/-- Convert a fixed-length bitvector `x : Fin n → Bool` into a `ConstructiveKarpLipton.Word` of
exact length `n`. -/
def wordOfBitVec {n : Nat} (x : Fin n → Bool) : ConstructiveKarpLipton.Word :=
  List.ofFn x

/-- `wordOfBitVec x` has exact length `n`. -/
@[simp] theorem wordOfBitVec_length {n : Nat} (x : Fin n → Bool) :
    (wordOfBitVec x).length = n := by
  simp [wordOfBitVec]

/-- Any circuit `C` satisfying `ComputesSlice C L_word n` directly gives a `0`-bit advice
algorithm (`m = 0`, `δ = 0`) deciding `fun x => L_word (wordOfBitVec x)` with `ErrorFrac = 0`. -/
theorem circuit_gives_zero_advice_exact_decider {n : Nat}
    {C : PNP.OracleCircuit.Circuit} {L_word : ConstructiveKarpLipton.Word → Bool}
    (hC : ComputesSlice C L_word n) :
    let L : (Fin n → Bool) → Bool := fun x => L_word (wordOfBitVec x)
    let D : (Fin n → Bool) → Bool := fun x => evalPure C (wordOfBitVec x)
    badAdviceFrac (fun x (_ : Fin 0 → Bool) => D x) L = 0 ∧
    HasTypicalGoodAdviceOnSlice L 0 0 ∧
    ErrorFracOnUniform D L n = 0 ∧
    HasRarelyWrongDetSimOnSlice L 0 := by
  intro L D
  have hall : ∀ x : Fin n → Bool, D x = L x := fun x => hC.2.2 (wordOfBitVec x) (wordOfBitVec_length x)
  have hbad0 : badAdviceFrac (fun x (_ : Fin 0 → Bool) => D x) L = 0 := by
    unfold badAdviceFrac probEvent
    refine Finset.sum_eq_zero fun a _ => ?_
    have hg : isGoodAdvice (fun x (_ : Fin 0 → Bool) => D x) L a = true :=
      (isGoodAdvice_eq_true_iff _ _ _).mpr hall
    simp [hg]
  have herr0 : ErrorFracOnUniform D L n = 0 := (errorFracOnUniform_eq_zero_iff D L).mpr hall
  exact ⟨hbad0, ⟨fun x _ => D x, le_of_eq hbad0⟩, herr0, ⟨D, le_of_eq herr0⟩⟩

/-- **Bridge 3 — Typically-Good Short Advice vs. Non-Uniform `P/poly` (`PNP.ConstructiveKarpLipton`):**
Contrasts:
1. Exact non-uniform circuits (`ComputesSlice` / `HasCircuitOfBitSize`) vs. arbitrary single
   advice failure (`gw02_single_good_advice_insufficient`);
2. Unconditional GW02 rarely-wrong derandomization from typically-good short advice
   (`gw02_unconditional_lhl_rarely_wrong`);
3. Constructive Shannon counting lower bounds (`shannon_hard_slice`, `diagonalHardLang_not_inPPoly`). -/
theorem gw02_constructive_karp_lipton_bridge :
    (∀ {n : Nat} {C : PNP.OracleCircuit.Circuit} {L_word : ConstructiveKarpLipton.Word → Bool},
      ComputesSlice C L_word n →
      HasTypicalGoodAdviceOnSlice (fun x : Fin n → Bool => L_word (wordOfBitVec x)) 0 0 ∧
      HasRarelyWrongDetSimOnSlice (fun x : Fin n → Bool => L_word (wordOfBitVec x)) 0) ∧
    (∀ {n m : Nat}, 2 ≤ m → ∀ (L : (Fin n → Bool) → Bool) (aStar : Fin m → Bool),
      (∀ x : Fin n → Bool, singleGoodAdviceAlg L aStar x aStar = L x) ∧
      ErrorFracOnUniform (gw02DetAlg (singleGoodAdviceAlg L aStar) (seedCopyExt n m)) L n = 1) ∧
    (∀ {n S : Nat}, S + 1 ≤ 2 ^ n →
      ∀ C : PNP.OracleCircuit.Circuit, (PNP.OracleCircuit.encode C).length ≤ S →
        ¬ComputesSlice C (hardSliceLang S) n) ∧
    ¬InPPoly diagonalHardLang :=
  ⟨fun hC => let h := circuit_gives_zero_advice_exact_decider hC; ⟨h.2.1, h.2.2.2⟩,
   fun hm L aStar => let h := gw02_single_good_advice_insufficient hm L aStar; ⟨h.1, h.2.2.2.2.2⟩,
   fun hS C hlen => shannon_hard_slice hS C hlen,
   diagonalHardLang_not_inPPoly⟩

end BridgeConstructiveKarpLipton

/-! ## Bridge 4: Regular Languages Inside `0`-Error, `0`-Advice Deterministic `P` -/

section BridgeFiniteAutomata

/-- Fixed-length slice representation of the compiled DFA language `FiniteAutomata.decideWord ws`. -/
def dfaSliceLang (ws : List (List Bool)) (n : Nat) (x : Fin n → Bool) : Bool :=
  FiniteAutomata.decideWord ws (List.ofFn x)

/-- **Bridge 4 — Regular Languages Inside `0`-Error, `0`-Advice Deterministic `P`
(`PNP.FiniteAutomata`):**
Every finite word list `ws : List (List Bool)` yields a regular language whose compiled DFA
decider sits trivially inside `0`-bit typically-good advice (`δ = 0`) and `0`-error deterministic
simulation (`ε = 0`) at every input length `n`. -/
theorem gw02_finite_automata_bridge (ws : List (List Bool)) :
    Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
    HasTypicalGoodAdvice (dfaSliceLang ws) (fun _ => 0) (fun _ => 0) ∧
    HasRarelyWrongDetSim (dfaSliceLang ws) (fun _ => 0) ∧
    (∀ (n : Nat) (x : Fin n → Bool), dfaSliceLang ws n x = true ↔ List.ofFn x ∈ ws) := by
  refine ⟨FiniteAutomata.list_language_regular ws, ?_, ?_,
    fun n x => FiniteAutomata.decideWord_iff ws (List.ofFn x)⟩
  · intro n
    refine ⟨fun x _ => dfaSliceLang ws n x, ?_⟩
    have hbad0 : badAdviceFrac (fun x (_ : Fin 0 → Bool) => dfaSliceLang ws n x)
        (dfaSliceLang ws n) = 0 := by
      unfold badAdviceFrac probEvent
      refine Finset.sum_eq_zero fun a _ => ?_
      have hg : isGoodAdvice (fun x (_ : Fin 0 → Bool) => dfaSliceLang ws n x)
          (dfaSliceLang ws n) a = true :=
        (isGoodAdvice_eq_true_iff _ _ _).mpr fun _ => rfl
      simp [hg]
    exact le_of_eq hbad0
  · intro n
    refine ⟨dfaSliceLang ws n, ?_⟩
    have herr0 : ErrorFracOnUniform (dfaSliceLang ws n) (dfaSliceLang ws n) n = 0 :=
      (errorFracOnUniform_eq_zero_iff _ _).mpr fun _ => rfl
    exact le_of_eq herr0

end BridgeFiniteAutomata

/-! ## Bridge 5 & Unified Atlas Synthesis (`PNP.GrandBarrierSynthesis`) -/

section BridgeGrandBarrierAndAtlas

/-- **Bridge 5 — Goldreich–Wigderson (2002) × Grand Barrier & Constructive Separation Synthesis
(`PNP.GrandBarrierSynthesis`):**
Unites GW02 Flagship Theorems 1–3, all sharpness bounds, and all four `decide`-verified witnesses
with the choice-free active-variable SAT equivalence and Shannon non-uniform circuit lower bound
(`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`).
`[Entailment.Consistent Peano]` is strictly isolated to this bridge and the unified Atlas. -/
theorem gw02_grand_barrier_bridge [Entailment.Consistent Peano] :
    -- (1) GW02 Flagship Theorems 1, 2, & 3:
    ((∀ {n m k : Nat} {σ : Type} [Fintype σ] [Nonempty σ]
        (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
        (Ext : (Fin n → Bool) → σ → (Fin m → Bool)) {δ ε : ℚ},
        badAdviceFrac A L ≤ δ → IsSeededExtractor Ext k ε → δ + ε < 1 / 2 →
        (badInputSet (gw02DetAlg A Ext) L).card < 2 ^ k ∧
        ErrorFracOnUniform (gw02DetAlg A Ext) L n < (2 : ℚ) ^ k / (2 : ℚ) ^ n) ∧
      (∀ {n m s : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) {δ : ℚ},
        badAdviceFrac A L ≤ δ → δ < 15 / 32 → m + s + 8 ≤ n →
        (badInputSet (gw02DetAlg A (lhlExt n m)) L).card < 2 ^ (m + 8) ∧
        ErrorFracOnUniform (gw02DetAlg A (lhlExt n m)) L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
        HasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s)) ∧
      (∀ {n m k t : Nat} {σ : Type} [Fintype σ] [Nonempty σ]
        (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
        (Ext : (Fin n → Bool) → σ → (Fin m → Bool)) {δ ε : ℚ},
        badAdviceFrac A L ≤ δ → IsSeededExtractor Ext k ε → δ + ε < 1 / 2 →
        ∀ X : Dist (Fin n → Bool), HasMinEntropy X (k + t) →
          probEvent X (fun x => gw02DetAlg A Ext x != L x) < (1 : ℚ) / (2 : ℚ) ^ t)) ∧
    -- (2) Concrete `decide`-verified GW02 sharpness witnesses:
    (((Finset.univ.filter (fun a : Fin 4 => concreteFin4Advice ⟨0, by omega⟩ a = false)).card = 1 ∧
        (Finset.univ.filter (fun x : Fin 16 => concreteFin4Det x ≠ true)).card = 3 ∧
        (Finset.univ.filter (fun x : Fin 16 => concreteFin4Det x ≠ true)).card < 2 ^ 2) ∧
      ((∀ x₁ x₂ : ZMod 5, x₁ ≠ x₂ →
          (Finset.univ.filter (fun ab : ZMod 5 × ZMod 5 =>
            ab.1 * x₁ + ab.2 = ab.1 * x₂ + ab.2)).card = 5) ∧
        (∑ ab : ZMod 5 × ZMod 5, ∑ y : ZMod 5,
          ((5 * (zmod5FlatSource.filter (fun x => ab.1 * x + ab.2 = y)).card : Int) - 3) ^ 2) =
          1500) ∧
      ((Finset.univ.filter (fun a : Fin 4 => a.val ≠ 0)).card = 3 ∧
        (Finset.univ.filter (fun x : Fin 8 =>
          concreteSingleGoodDet x ≠ decide (x.val % 2 = 0))).card = 8) ∧
      (∀ p : Fin 4 × Fin 4, 4 ≤ scaledL1Fin2ToFin4 p)) ∧
    -- (3) Choice-free active-variable SAT equivalence & Shannon non-uniform lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬InPPoly diagonalHardLang) ∧
    -- (4) Four-barrier & escape-route synthesis:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : ConstructiveKarpLipton.Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : ConstructiveKarpLipton.Word) (m T : Nat) (w : ConstructiveKarpLipton.Word),
            w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : ConstructiveKarpLipton.Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : ConstructiveKarpLipton.Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨fun A L Ext _ _ hA hExt hthresh =>
      ⟨gw02_extractor_bad_inputs_lt_two_pow_k A L Ext hA hExt hthresh,
       gw02_short_advice_to_rarely_wrong_derand A L Ext hA hExt hthresh⟩,
    fun A L _ hA hδ hms => gw02_unconditional_lhl_rarely_wrong A L hA hδ hms,
    fun A L Ext _ _ hA hExt hthresh X hX =>
      gw02_samplable_distribution_rarely_wrong A L Ext hA hExt hthresh X hX⟩,
   ⟨gw02_witness_extractor_bad_set_fin4,
    gw02_witness_lhl_zmod5_collision,
    gw02_witness_single_good_advice_majority_fail,
    gw02_witness_entropy_below_m_stat_dist⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-- **Unified Goldreich–Wigderson (2002) Atlas Theorem (`gw02_short_advice_derand_atlas`):**
Master capstone combining:
1. Majority-vote `BPP` amplification & Adleman averaging;
2. GW02 Flagship Theorems 1, 2, & 3 (general extractor bad-input bound `< 2^k`, unconditional
   explicit LHL `< 2^(m+8)` bound, high-min-entropy `< 2^{-t}` bound, and RSR worst-case bad-set
   elimination);
3. Exact sharpness contrasts (single-good-advice insufficiency, `k < m` entropy floor, and
   `δ + ε = 1/2` boundary tightness);
4. All five public `PNP` bridges (`GUV09UnbalancedExpanderCore`, `Nisan91AC0DesignCore`,
   `ConstructiveKarpLipton`, `FiniteAutomata`, and `GrandBarrierSynthesis`). -/
theorem gw02_short_advice_derand_atlas [Entailment.Consistent Peano] :
    -- (1) Exact BPP majority amplification & Adleman averaging:
    ((∀ {n r : Nat} {L : (Fin n → Bool) → Bool} (R : RandAlg n r),
        (∀ x : Fin n → Bool, R.errProb L x ≤ 1 / 3) →
        ∀ (s : Nat) (x : Fin n → Bool),
          (majRepeatAlg R (2 * (6 * s) + 1)).errProb L x ≤ (1 : ℚ) / (2 : ℚ) ^ s) ∧
      (∀ {n r : Nat} (R : RandAlg n r) (L : (Fin n → Bool) → Bool) {η : ℚ},
        (∀ x : Fin n → Bool, R.errProb L x ≤ η) → (2 : ℚ) ^ n * η < 1 →
        ∃ rStar : Fin r → Bool, ∀ x : Fin n → Bool, R.eval x rStar = L x)) ∧
    -- (2) Worst-case RSR bad-set elimination:
    (∀ {n m k t q : Nat} {σ τ : Type} [Fintype σ] [Nonempty σ] [Fintype τ] [Nonempty τ]
      (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
      (Ext : (Fin n → Bool) → σ → (Fin m → Bool))
      (rsr : RandomSelfReduction n q (k + t) τ L) {δ ε : ℚ},
      badAdviceFrac A L ≤ δ → IsSeededExtractor Ext k ε → δ + ε < 1 / 2 → 2 * q ≤ 2 ^ t →
      (∀ x : Fin n → Bool, rsrMajorityDetAlg rsr (gw02DetAlg A Ext) x = L x) ∧
      ErrorFracOnUniform (rsrMajorityDetAlg rsr (gw02DetAlg A Ext)) L n = 0) ∧
    -- (3) Sharpness contrasts (`k < m` floor & exact `δ + ε = 1 / 2` boundary):
    ((∀ {α : Type} [Fintype α] [DecidableEq α] {k m : Nat} (_hkm : k < m)
        (S : Finset α) (hScard : S.card = 2 ^ k) (f : α → (Fin m → Bool)),
        (1 : ℚ) / 2 ≤ tvDist (mapDist f (unifOnSet S (Finset.card_pos.mp (by rw [hScard]; positivity))))
          (unifDist (Fin m → Bool))) ∧
      (∀ {n m : Nat} (hm : 1 ≤ m),
        badAdviceFrac (halfGoodAdviceAlg n m hm) (fun _ => true) = 1 / 2 ∧
        ErrorFracOnUniform (gw02DetAlg (halfGoodAdviceAlg n m hm) (seedCopyExt n m))
          (fun _ => true) n = 1)) ∧
    -- (4) Bridge 1 (`GUV09UnbalancedExpanderCore`) + Bridge 2 (`Nisan91AC0DesignCore`) +
    --     Bridge 3 (`ConstructiveKarpLipton`) + Bridge 4 (`FiniteAutomata`):
    ((∀ {n r m k k' t : Nat} {σ₁ : Type} [Fintype σ₁] [Nonempty σ₁]
        (Γ : (Fin n → Bool) → σ₁ → (Fin r → Bool))
        (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) {δ ε₁ : ℚ},
        2 ^ k * Fintype.card σ₁ ≤ 2 ^ r →
        2 ^ k' ≤ 2 ^ k * Fintype.card σ₁ →
        m + 2 * t ≤ k' →
        IsVertexExpander Γ (2 ^ k) ((1 - ε₁) * (Fintype.card σ₁ : ℚ)) →
        badAdviceFrac A L ≤ δ →
        δ + (ε₁ + (1 : ℚ) / (2 : ℚ) ^ (t + 1)) < 1 / 2 →
        (badInputSet (gw02DetAlg A (compCondExt Γ (lhlExt r m))) L).card < 2 ^ k ∧
        ErrorFracOnUniform (gw02DetAlg A (compCondExt Γ (lhlExt r m))) L n <
          (2 : ℚ) ^ k / (2 : ℚ) ^ n) ∧
      (∀ {n m t : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool)
        (G : (Fin t → Bool) → (Fin m → Bool)) {δ ε : ℚ},
        badAdviceFrac A L ≤ δ →
        distAdv G (fun a => !isGoodAdvice A L a) ≤ ε →
        δ + ε < 1 / 2 →
        (∀ x : Fin n → Bool, majorityBool (fun z => A x (G z)) = L x) ∧
        ErrorFracOnUniform (fun x => majorityBool (fun z => A x (G z))) L n = 0) ∧
      (¬InPPoly diagonalHardLang) ∧
      (∀ ws : List (List Bool),
        Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
        HasTypicalGoodAdvice (dfaSliceLang ws) (fun _ => 0) (fun _ => 0) ∧
        HasRarelyWrongDetSim (dfaSliceLang ws) (fun _ => 0))) ∧
    -- (5) Bridge 5 (`GrandBarrierSynthesis` + GW02 Flagships + 4 `decide` witnesses):
    ((∀ {n m s : Nat} (A : AdviceAlg n m) (L : (Fin n → Bool) → Bool) {δ : ℚ},
        badAdviceFrac A L ≤ δ → δ < 15 / 32 → m + s + 8 ≤ n →
        (badInputSet (gw02DetAlg A (lhlExt n m)) L).card < 2 ^ (m + 8) ∧
        ErrorFracOnUniform (gw02DetAlg A (lhlExt n m)) L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
        HasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s)) ∧
      (∀ p : Fin 4 × Fin 4, 4 ≤ scaledL1Fin2ToFin4 p) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hb1 := gw02_guv09_unbalanced_expander_bridge
  have hb2 := gw02_nisan91_prg_bridge
  have hb3 := gw02_constructive_karp_lipton_bridge
  have hb5 := gw02_grand_barrier_bridge
  exact ⟨⟨fun R hR s x => bpp_majority_amplification R hR s x,
      fun R L _ hR hsmall => adleman_exists_universal_random_tape R L hR hsmall⟩,
    fun A L Ext rsr _ _ hA hExt hthresh hqt =>
      gw02_rsr_eliminates_bad_set A L Ext rsr hA hExt hthresh hqt,
    ⟨fun hkm S hScard f => (gw02_entropy_below_m_counterexample hkm S hScard f).2,
      fun hm => let h := gw02_majority_threshold_half_tight (n := _) hm; ⟨h.2.1, h.2.2.2⟩⟩,
    ⟨hb1.1, hb2.1, hb3.2.2.2, fun ws => let h := gw02_finite_automata_bridge ws; ⟨h.1, h.2.1, h.2.2.1⟩⟩,
    ⟨hb5.1.2.1, hb5.2.1.2.2.2, hb5.2.2.1.1, hb5.2.2.2.1.1.2.2.2.2.2.2⟩⟩

end BridgeGrandBarrierAndAtlas

end PNP.ShortAdviceDerandGoldreichWigderson02Atlas
