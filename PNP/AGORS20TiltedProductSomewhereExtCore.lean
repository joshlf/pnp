/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.Trev01ReconstructionLemmaCore

/-!
# General Conditioning & Tilted-Product Somewhere/Probable Extractor Lower Bounds (`AGORS '20`)

This module formalizes the general conditioning framework, tilted product distribution `P^{z, γ}`,
repaired signed coordinate-bias analysis, somewhere-extractor and probable-extractor seed-length
lower bounds, and the mechanized disproof of the published unrounded probable-extractor bound from
Divesh Aggarwal, Siyao Guo, Maciej Obremski, João Ribeiro, and Noah Stephens-Davidowitz
(*"Extractor Lower Bounds, Revisited"*, **APPROX/RANDOM 2020**, LIPIcs Vol. 176, Art. 1,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.1`, and full-proof **ECCC TR19-173**,
`https://eccc.weizmann.ac.il/report/2019/173/`):

1. **Definitions & Exact Boolean Bias (`Section 1`):**
   - `IsSomewhereExtractor`, `IsProbableExtractor`, and `IsStrongExtractor` over
     `PNP.NisanZuckermanExtractorCore.Dist`, together with exact two-point bias identities
     `tvDist_bool_unif_eq_abs_expect_sgn` (`Δ(Y; U₁) = |𝔼[(-1)^Y]| / 2`), strong-to-probable
     Markov conversion (`IsStrongExtractor.toIsProbableExtractor`), probable-to-strong conversion
     (`IsProbableExtractor.toIsStrongExtractor`), and probable-to-somewhere seed restriction
     (`IsProbableExtractor.restrict_isSomewhereExtractor`).
2. **General Conditioning Framework (`Lemma 1`, `Section 2`):**
   - `agors20_conditioning_lemma` (`Lemma 1`): proves that for ANY `F : (Fin n → Bool) → β` and
     uniform pushforward `A = F(Uₙ)`, every `x` satisfies `A(F x) ≥ 2⁻ⁿ > 0` (preventing division
     by zero when conditioning), and every distribution `P` on `β` with `∀ a, P(a) ≤ 2^{n - k} A(a)`
     pulls back to a valid `(n, k)`-source `X` with `mapDist F X = P`.
3. **Tilted Product Distribution & Signed Coordinate Bias (`Lemmas 3 & 4`, `Section 3`):**
   - Defines `tiltedProdMass A γ z a = A(a) * ∏ j, (1 + (-1)^{a_j + z_j} γ)` and proves
     `∑ z, tiltedNorm A γ z = 2^D` (`sum_tiltedNorm_eq_two_pow`) and `tiltedProd_ratio_le`
     (`Lemma 3`: at maximizer `z*`, `P^{z*, γ}(a) ≤ (1 + γ)^D A(a)`).
   - **Repaired Signed `Lemma 4` / LIPIcs Appendix A (`tiltedProd_signed_bias_ge`):** proves the
     exact signed inequality `sgnBool (z* i) * 𝔼_{a ~ P}[sgnBool (a i)] ≥ γ` via the algebraic
     identity `(1 + γ) S₀ - (1 - γ) S₁ - γ((1 + γ) S₀ + (1 - γ) S₁) = (1 - γ²)(S₀ - S₁) ≥ 0`.
   - **Disproof of Unsigned ECCC Eq. (15) (`refute_unsigned_lemma4_eccc_eq15`):** exhibits an
     explicit `(1, 1/3)`-somewhere extractor (`n = 2, D = 3, γ = 1/4`) whose **unique** normalizing
     maximizer `z* = (true, true, true)` has `𝔼[χ_{i}] = -4/7 < 0 < γ` for ALL `i : Fin 3`.
4. **Somewhere & Probable Extractor Lower Bounds + Nuclear Disproof (`Theorems 1 & 5`, `Section 4`):**
   - `agors20_theorem1_somewhere_extractor_lb` (`Theorem 1`): every `(k, ε)`-somewhere extractor
     (`k ≤ n`, `ε < 1/2`) satisfies `D ≥ (ln 2 / 2) * (n - k) / ε`.
   - `agors20_theorem5_repaired_probable_extractor_lb` (`Theorem 5`, repaired): every
     `(k, ε, δ)`-probable extractor (`k ≤ n`, `0 < δ ≤ 1`, `ε < 1/2`) satisfies
     `⌈δ D⌉ ≥ (ln 2 / 2) * (n - k) / ε` (recovering `D ≥ (ln 2 / 2)(n - k)/(ε δ)` when `δ D ∈ ℕ`
     and `D ≥ (ln 2 / 4)(n - k)/(ε δ)` whenever `1 ≤ δ D`).
   - **Nuclear Disproof of Published Unrounded `Theorem 5` (`refute_published_theorem5_unrounded`):**
     exhibits `(n = 2, k = 1, D = 2, ε = 1/4, δ = 51/100)` with `Ext(x, 0) = x₀, Ext(x, 1) = x₀ ⊕ x₁`,
     formally proving `IsProbableExtractor Ext 1 (1/4) (51/100)` while `(2 : ℝ) < (ln 2 / 2) * 1 / (ε δ)`.
-/

set_option autoImplicit false

namespace PNP.AGORS20TiltedProductSomewhereExtCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore hiding Dist
open PNP.Trev01ReconstructionLemmaCore

local notation "NZDist" => NisanZuckermanExtractorCore.Dist

/-! ## Section 1: Boolean Bias Calculus & Extractor Definitions -/

section ExtractorDefsAndBias

/-- Signed Boolean character `sgnBool false = 1`, `sgnBool true = -1`. -/
def sgnBool (b : Bool) : ℚ :=
  if b then -1 else 1

/-- Multiplicative square `sgnBool b * sgnBool b = 1`. -/
@[simp] theorem sgnBool_mul_self (b : Bool) : sgnBool b * sgnBool b = 1 := by
  cases b <;> norm_num [sgnBool]

/-- Negation flips sign: `sgnBool (!b) = -sgnBool b`. -/
@[simp] theorem sgnBool_not (b : Bool) : sgnBool (!b) = -sgnBool b := by
  cases b <;> norm_num [sgnBool]

/-- Exact formula for `tvDist` between any Boolean distribution `Y` and `unifDist Bool`:
`tvDist Y (unifDist Bool) = |Y.p false - Y.p true| / 2 = |expect Y sgnBool| / 2`. -/
theorem tvDist_bool_unif_eq_abs_expect_sgn (Y : NZDist Bool) :
    tvDist Y (unifDist Bool) = |expect Y sgnBool| / 2 := by
  have hsum : Y.p false + Y.p true = 1 := by
    have h1 := Y.sum_one
    rw [Fintype.sum_bool] at h1
    linarith
  have hexp : expect Y sgnBool = Y.p false - Y.p true := by
    unfold expect sgnBool
    rw [Fintype.sum_bool]
    simp; ring
  have htv : tvDist Y (unifDist Bool) = |Y.p false - 1 / 2| := by
    unfold tvDist l1Dist unifDist
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
    have h1 : Y.p true - (2 : ℚ)⁻¹ = -(Y.p false - (2 : ℚ)⁻¹) := by linarith
    rw [h1, abs_neg, ← one_div]
    ring
  rw [hexp, htv]
  have heq : Y.p false - Y.p true = 2 * (Y.p false - 1 / 2) := by linarith
  rw [heq, abs_mul, show |(2 : ℚ)| = 2 by norm_num]
  ring

/-- Upper bound `tvDist Y (unifDist Bool) ≤ 1 / 2` for every Boolean distribution `Y`. -/
theorem tvDist_bool_unif_le_half (Y : NZDist Bool) :
    tvDist Y (unifDist Bool) ≤ 1 / 2 := by
  rw [tvDist_bool_unif_eq_abs_expect_sgn]
  have hsum : Y.p false + Y.p true = 1 := by
    have h1 := Y.sum_one
    rw [Fintype.sum_bool] at h1
    linarith
  have hexp : expect Y sgnBool = Y.p false - Y.p true := by
    unfold expect sgnBool
    rw [Fintype.sum_bool]
    simp; ring
  have h0 := Y.nonneg false
  have h1 := Y.nonneg true
  have hle : |Y.p false - Y.p true| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hexp]
  linarith

/-- Exact `tvDist (diracDist b) (unifDist Bool) = 1 / 2`. -/
theorem tvDist_dirac_bool_unif (b : Bool) :
    tvDist (diracDist b) (unifDist Bool) = 1 / 2 := by
  rw [tvDist_bool_unif_eq_abs_expect_sgn]
  unfold expect sgnBool diracDist
  cases b <;> norm_num [Fintype.sum_bool]

/-- Output distribution of a single seed `i : Fin D` on source `X`. -/
def seedOutDist {n D : Nat} (Ext : (Fin n → Bool) → Fin D → Bool)
    (X : NZDist (Fin n → Bool)) (i : Fin D) : NZDist Bool :=
  mapDist (fun x => Ext x i) X

/-- `expect (seedOutDist Ext X i) sgnBool` expands directly as `∑ x, X.p x * sgnBool (Ext x i)`. -/
theorem expect_seedOutDist_sgn {n D : Nat} (Ext : (Fin n → Bool) → Fin D → Bool)
    (X : NZDist (Fin n → Bool)) (i : Fin D) :
    expect (seedOutDist Ext X i) sgnBool = ∑ x : Fin n → Bool, X.p x * sgnBool (Ext x i) := by
  unfold seedOutDist
  rw [expect_mapDist]
  rfl

/-- **`(k, ε)`-Somewhere Extractor (`AGORS '20` Definition 2):**
Every `(n, k)`-source `X` admits at least one seed `i : Fin D` with `tvDist (Ext(X, i)) U₁ ≤ ε`. -/
def IsSomewhereExtractor {n D : Nat} (Ext : (Fin n → Bool) → Fin D → Bool)
    (k : Nat) (ε : ℚ) : Prop :=
  ∀ X : NZDist (Fin n → Bool), HasMinEntropy X k →
    ∃ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤ ε

/-- **`(k, ε, δ)`-Probable Extractor (`AGORS '20` Definition 3):**
For every `(n, k)`-source `X`, strictly fewer than a `δ`-fraction of seeds `i : Fin D` have bias
`> ε`, i.e., `#{i | ε < Δ(Ext(X, i); U₁)} < δ * D`. -/
def IsProbableExtractor {n D : Nat} (Ext : (Fin n → Bool) → Fin D → Bool)
    (k : Nat) (ε δ : ℚ) : Prop :=
  ∀ X : NZDist (Fin n → Bool), HasMinEntropy X k →
    ((Finset.univ.filter (fun i : Fin D =>
      ε < tvDist (seedOutDist Ext X i) (unifDist Bool))).card : ℚ) < δ * (D : ℚ)

/-- **`(k, ε)`-Strong Extractor (`AGORS '20` Definition 1):**
`D > 0` and for every `(n, k)`-source `X`, the average bias `(1 / D) ∑ i, Δ(Ext(X, i); U₁)` is at
most `ε`. -/
def IsStrongExtractor {n D : Nat} (Ext : (Fin n → Bool) → Fin D → Bool)
    (k : Nat) (ε : ℚ) : Prop :=
  0 < D ∧ ∀ X : NZDist (Fin n → Bool), HasMinEntropy X k →
    (∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool)) ≤ ε * (D : ℚ)

/-- When `0 < D`, `IsProbableExtractor` is equivalent to `probEvent (unifDist (Fin D)) (...) < δ`. -/
theorem isProbableExtractor_iff_probEvent {n D : Nat} [NeZero D]
    (Ext : (Fin n → Bool) → Fin D → Bool) (k : Nat) (ε δ : ℚ) :
    IsProbableExtractor Ext k ε δ ↔
      ∀ X : NZDist (Fin n → Bool), HasMinEntropy X k →
        probEvent (unifDist (Fin D))
          (fun i => decide (ε < tvDist (seedOutDist Ext X i) (unifDist Bool))) < δ := by
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDpos
  have hprob : ∀ X : NZDist (Fin n → Bool),
      probEvent (unifDist (Fin D))
        (fun i => decide (ε < tvDist (seedOutDist Ext X i) (unifDist Bool))) =
      ((Finset.univ.filter (fun i : Fin D =>
        ε < tvDist (seedOutDist Ext X i) (unifDist Bool))).card : ℚ) / (D : ℚ) := by
    intro X
    unfold probEvent unifDist
    simp only [Fintype.card_fin]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, decide_eq_true_eq]
    rw [div_eq_mul_inv]
  constructor
  · intro h X hX
    rw [hprob, div_lt_iff₀ hDpos]
    exact h X hX
  · intro h X hX
    have hlt := h X hX
    rwa [hprob, div_lt_iff₀ hDpos] at hlt

/-- Every `(k, ε)`-strong extractor is a `(k, ε / δ, δ)`-probable extractor for any `δ > 0`
(strict inequality via Markov's inequality, taking `ε / δ` or strict Slack; specifically if
`ε < δ * ε'`, then `IsStrongExtractor Ext k ε → IsProbableExtractor Ext k ε' δ`). -/
theorem IsStrongExtractor.toIsProbableExtractor {n D : Nat}
    {Ext : (Fin n → Bool) → Fin D → Bool} {k : Nat} {ε ε' δ : ℚ}
    (hstrong : IsStrongExtractor Ext k ε) (hδ : 0 < δ) (hslack : ε < δ * ε') :
    IsProbableExtractor Ext k ε' δ := by
  intro X hX
  have havg := hstrong.2 X hX
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hstrong.1
  let bad := Finset.univ.filter (fun i : Fin D =>
    ε' < tvDist (seedOutDist Ext X i) (unifDist Bool))
  by_cases hbad0 : bad.card = 0
  · rw [hbad0, Nat.cast_zero]
    exact mul_pos hδ hDpos
  · have hε'_pos : 0 ≤ ε' := by
      by_contra hneg
      have hnonneg : ∀ i ∈ bad, 0 ≤ tvDist (seedOutDist Ext X i) (unifDist Bool) :=
        fun i _ => tvDist_nonneg _ _
      have hbad_ne : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      rcases hbad_ne with ⟨i₀, hi₀⟩
      have hε'0 : ε' < 0 := not_le.mp hneg
      have hle_sum : ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤ ε * (D : ℚ) := havg
      have h0 : 0 ≤ ε := by
        have hs0 : 0 ≤ ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) :=
          Finset.sum_nonneg fun i _ => tvDist_nonneg _ _
        nlinarith
      nlinarith
    have hbad_sum : (bad.card : ℚ) * ε' <
        ∑ i ∈ bad, tvDist (seedOutDist Ext X i) (unifDist Bool) := by
      have hbad_ne : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      calc
        (bad.card : ℚ) * ε' = ∑ _i ∈ bad, ε' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ i ∈ bad, tvDist (seedOutDist Ext X i) (unifDist Bool) := by
              refine Finset.sum_lt_sum_of_nonempty hbad_ne fun i hi => ?_
              exact (Finset.mem_filter.mp hi).2
    have hsub_sum : ∑ i ∈ bad, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤
        ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) :=
      Finset.sum_le_univ_sum_of_nonneg fun i => tvDist_nonneg _ _
    have hlt_mul : (bad.card : ℚ) * ε' < (δ * ε') * (D : ℚ) := by
      have h1 : ε * (D : ℚ) < (δ * ε') * (D : ℚ) := mul_lt_mul_of_pos_right hslack hDpos
      linarith
    have hε'gt0 : 0 < ε' := by
      by_contra hle0
      have heq0 : ε' = 0 := le_antisymm (not_lt.mp hle0) hε'_pos
      rw [heq0, mul_zero] at hslack
      have hs0 : 0 ≤ ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) :=
        Finset.sum_nonneg fun i _ => tvDist_nonneg _ _
      have h0 : 0 ≤ ε := by nlinarith
      linarith
    have hlt_swap : (bad.card : ℚ) * ε' < (δ * (D : ℚ)) * ε' := by linarith
    exact lt_of_mul_lt_mul_right hlt_swap (le_of_lt hε'gt0)

/-- Every `(k, ε, δ)`-probable extractor with `D > 0` and `0 ≤ ε`, `0 ≤ δ` is a
`(k, ε + δ / 2)`-strong extractor (sharpening `ε + δ` via the `1/2` maximum Boolean bias). -/
theorem IsProbableExtractor.toIsStrongExtractor {n D : Nat} (hD : 0 < D)
    {Ext : (Fin n → Bool) → Fin D → Bool} {k : Nat} {ε δ : ℚ}
    (hprob : IsProbableExtractor Ext k ε δ) (hε : 0 ≤ ε) :
    IsStrongExtractor Ext k (ε + δ / 2) := by
  refine ⟨hD, fun X hX => ?_⟩
  let bad := Finset.univ.filter (fun i : Fin D =>
    ε < tvDist (seedOutDist Ext X i) (unifDist Bool))
  have hbad_lt : (bad.card : ℚ) < δ * (D : ℚ) := hprob X hX
  have hsplit : ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) =
      (∑ i ∈ bad, tvDist (seedOutDist Ext X i) (unifDist Bool)) +
      (∑ i ∈ Finset.univ \ bad, tvDist (seedOutDist Ext X i) (unifDist Bool)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ bad), add_comm]
  have h1 : ∑ i ∈ bad, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤ (bad.card : ℚ) * (1 / 2) := by
    calc
      ∑ i ∈ bad, tvDist (seedOutDist Ext X i) (unifDist Bool)
          ≤ ∑ _i ∈ bad, (1 / 2 : ℚ) := Finset.sum_le_sum fun i _ => tvDist_bool_unif_le_half _
      _ = (bad.card : ℚ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hgood_le : ∀ i ∈ Finset.univ \ bad, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤ ε := by
    intro i hi
    have hnot : i ∉ bad := (Finset.mem_sdiff.mp hi).2
    simpa [bad] using hnot
  have h2 : ∑ i ∈ Finset.univ \ bad, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤
      (D : ℚ) * ε := by
    calc
      ∑ i ∈ Finset.univ \ bad, tvDist (seedOutDist Ext X i) (unifDist Bool)
          ≤ ∑ _i ∈ Finset.univ \ bad, ε := Finset.sum_le_sum hgood_le
      _ = ((Finset.univ \ bad).card : ℚ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℚ) * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε
            have hle : (Finset.univ \ bad).card ≤ D := by
              simpa using (Finset.card_le_univ (Finset.univ \ bad))
            exact_mod_cast hle
  have h3 : (bad.card : ℚ) * (1 / 2) ≤ (δ / 2) * (D : ℚ) := by linarith
  linarith

/-- Restricting a `(k, ε, δ)`-probable extractor (`0 < δ ≤ 1`) to its first `M = ⌈δ * D⌉` seeds
produces a `(k, ε)`-somewhere extractor (`[AGORS20-E3]`). -/
theorem IsProbableExtractor.restrict_isSomewhereExtractor {n D : Nat}
    {Ext : (Fin n → Bool) → Fin D → Bool} {k : Nat} {ε δ : ℚ}
    (hprob : IsProbableExtractor Ext k ε δ) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hMD : Nat.ceil (δ * (D : ℚ)) ≤ D) :
    IsSomewhereExtractor
      (fun x (j : Fin (Nat.ceil (δ * (D : ℚ)))) => Ext x ⟨j.1, lt_of_lt_of_le j.2 hMD⟩) k ε := by
  intro X hX
  let M := Nat.ceil (δ * (D : ℚ))
  let badAll := Finset.univ.filter (fun i : Fin D =>
    ε < tvDist (seedOutDist Ext X i) (unifDist Bool))
  have hbad_lt : (badAll.card : ℚ) < δ * (D : ℚ) := hprob X hX
  have hM_ge : δ * (D : ℚ) ≤ (M : ℚ) := Nat.le_ceil _
  have hbad_ltM : badAll.card < M := by exact_mod_cast lt_of_lt_of_le hbad_lt hM_ge
  let emb : Fin M → Fin D := fun j => ⟨j.1, lt_of_lt_of_le j.2 hMD⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
  let badM := Finset.univ.filter (fun j : Fin M =>
    ε < tvDist (seedOutDist (fun x j => Ext x (emb j)) X j) (unifDist Bool))
  have hbadM_card : badM.card ≤ badAll.card := by
    have himg : (badM.image emb).card ≤ badAll.card := by
      refine Finset.card_le_card ?_
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    rwa [Finset.card_image_of_injective _ hemb_inj] at himg
  have hgood_nonempty : (Finset.univ \ badM).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : M ≤ badM.card := by
      simpa using Finset.card_le_card hemp
    omega
  rcases hgood_nonempty with ⟨j, hj⟩
  have hj_not : j ∉ badM := (Finset.mem_sdiff.mp hj).2
  refine ⟨j, ?_⟩
  simpa [badM] using hj_not

end ExtractorDefsAndBias

/-! ## Section 2: General Conditioning Framework (`Lemma 1`, `[AGORS20-E1]`) -/

section ConditioningLemma

/-- Uniform output pushforward `A = F(Uₙ)` over `Fin n → Bool`. -/
def unifPushforward {n : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (F : (Fin n → Bool) → β) : NZDist β :=
  mapDist F (unifDist (Fin n → Bool))

/-- **`[AGORS20-E1]` Support Guard:** for EVERY input `x : Fin n → Bool`, the uniform pushforward
probability `A(F x)` is at least `2⁻ⁿ > 0`, preventing division by zero in `Lemma 1`. -/
theorem unifPushforward_apply {n : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (F : (Fin n → Bool) → β) (a : β) :
    (unifPushforward F).p a =
      ((Finset.univ.filter (fun x : Fin n → Bool => F x = a)).card : ℚ) / (2 : ℚ) ^ n := by
  unfold unifPushforward mapDist unifDist
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **`[AGORS20-E1]` Support Guard:** for EVERY input `x : Fin n → Bool`, the uniform pushforward
probability `A(F x)` is at least `2⁻ⁿ > 0`, preventing division by zero in `Lemma 1`. -/
theorem unifPushforward_self_ge_inv_two_pow {n : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (F : (Fin n → Bool) → β) (x : Fin n → Bool) :
    (1 : ℚ) / (2 : ℚ) ^ n ≤ (unifPushforward F).p (F x) := by
  rw [unifPushforward_apply]
  have hcard : 1 ≤ (Finset.univ.filter (fun y : Fin n → Bool => F y = F x)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have hq : (1 : ℚ) ≤ ((Finset.univ.filter (fun y : Fin n → Bool => F y = F x)).card : ℚ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hq (by positivity)

/-- Strict positivity `0 < (unifPushforward F).p (F x)` for every `x`. -/
theorem unifPushforward_self_pos {n : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (F : (Fin n → Bool) → β) (x : Fin n → Bool) :
    0 < (unifPushforward F).p (F x) :=
  lt_of_lt_of_le (by positivity) (unifPushforward_self_ge_inv_two_pow F x)

/-- Explicit conditioned input source `X(x) = 2⁻ⁿ * P(F x) / A(F x)` from `Lemma 1`, verified
division-free via `[AGORS20-E1]` (`unifPushforward_self_pos`). -/
def conditionedInputDist {n : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (F : (Fin n → Bool) → β) (P : NZDist β)
    (hbound : ∃ C : ℚ, ∀ a : β, P.p a ≤ C * (unifPushforward F).p a) :
    NZDist (Fin n → Bool) where
  p x := ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x))
  nonneg x := by
    have hpos := unifPushforward_self_pos F x
    have h2 : (0 : ℚ) ≤ ((2 : ℚ) ^ n)⁻¹ := by positivity
    exact mul_nonneg h2 (div_nonneg (P.nonneg _) (le_of_lt hpos))
  sum_one := by
    rcases hbound with ⟨C, hC⟩
    have hfiber : ∀ a : β,
        (∑ x : Fin n → Bool, if F x = a then
          ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x)) else 0) = P.p a := by
      intro a
      let fib := Finset.univ.filter (fun x : Fin n → Bool => F x = a)
      have hrewrite : (∑ x : Fin n → Bool, if F x = a then
          ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x)) else 0) =
          ∑ _x ∈ fib, ((2 : ℚ) ^ n)⁻¹ * (P.p a / (unifPushforward F).p a) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hfx : F x = a := (Finset.mem_filter.mp hx).2
        rw [hfx]
      rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
      by_cases hcard0 : fib.card = 0
      · have hA0 : (unifPushforward F).p a = 0 := by
          rw [unifPushforward_apply]
          simp [fib, hcard0]
        have hPa_le : P.p a ≤ 0 := by simpa [hA0] using hC a
        have hPa0 : P.p a = 0 := le_antisymm hPa_le (P.nonneg a)
        rw [hcard0, Nat.cast_zero, zero_mul, hPa0]
      · have hcard_pos : (0 : ℚ) < (fib.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
        have hA : (unifPushforward F).p a = (fib.card : ℚ) / (2 : ℚ) ^ n :=
          unifPushforward_apply F a
        have h2ne : (2 : ℚ) ^ n ≠ 0 := by positivity
        have hAne : (unifPushforward F).p a ≠ 0 := by
          rw [hA]
          exact div_ne_zero (ne_of_gt hcard_pos) h2ne
        have hinv : ((2 : ℚ) ^ n)⁻¹ * (fib.card : ℚ) = (unifPushforward F).p a := by
          rw [hA]; field_simp [h2ne]
        calc
          (fib.card : ℚ) * (((2 : ℚ) ^ n)⁻¹ * (P.p a / (unifPushforward F).p a))
              = (((2 : ℚ) ^ n)⁻¹ * (fib.card : ℚ)) * (P.p a / (unifPushforward F).p a) := by ring
          _ = (unifPushforward F).p a * (P.p a / (unifPushforward F).p a) := by rw [hinv]
          _ = P.p a := by field_simp [hAne]
    calc
      ∑ x : Fin n → Bool, ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x))
          = ∑ x : Fin n → Bool, ∑ a : β,
              (if F x = a then ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x)) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp
      _ = ∑ a : β, ∑ x : Fin n → Bool,
              (if F x = a then ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x)) else 0) :=
            Finset.sum_comm
      _ = ∑ a : β, P.p a := Finset.sum_congr rfl fun a _ => hfiber a
      _ = 1 := P.sum_one

/-- **Pushforward & Min-Entropy Verification for `Lemma 1` (`agors20_conditioning_lemma`):**
If `P : Dist β` satisfies `∀ a, P.p a ≤ 2^{n - k} * (unifPushforward F).p a` (for `k ≤ n`), then
there exists an `(n, k)`-source `X : Dist (Fin n → Bool)` (`HasMinEntropy X k`) with
`mapDist F X = P`. -/
theorem agors20_conditioning_lemma {n k : Nat} (hk : k ≤ n) {β : Type} [Fintype β] [DecidableEq β]
    (F : (Fin n → Bool) → β) (P : NZDist β)
    (hbound : ∀ a : β, P.p a ≤ (2 : ℚ) ^ (n - k) * (unifPushforward F).p a) :
    ∃ X : NZDist (Fin n → Bool), HasMinEntropy X k ∧ mapDist F X = P := by
  let X := conditionedInputDist F P ⟨(2 : ℚ) ^ (n - k), hbound⟩
  refine ⟨X, ?_, ?_⟩
  · intro x
    dsimp only [X, conditionedInputDist]
    have hApos := unifPushforward_self_pos F x
    have hdiv : P.p (F x) / (unifPushforward F).p (F x) ≤ (2 : ℚ) ^ (n - k) :=
      (div_le_iff₀ hApos).mpr (hbound (F x))
    have hmul : ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x)) ≤
        ((2 : ℚ) ^ n)⁻¹ * (2 : ℚ) ^ (n - k) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hnk : k + (n - k) = n := by omega
    have hpow_eq : (2 : ℚ) ^ n = (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) := by
      rw [← pow_add, hnk]
    have hpow : ((2 : ℚ) ^ n)⁻¹ * (2 : ℚ) ^ (n - k) = (1 : ℚ) / (2 : ℚ) ^ k := by
      have h2nk : (2 : ℚ) ^ (n - k) ≠ 0 := by positivity
      rw [hpow_eq, mul_inv, mul_assoc, inv_mul_cancel₀ h2nk, mul_one, one_div]
    exact le_trans hmul (le_of_eq hpow)
  · ext a
    dsimp only [X, mapDist, conditionedInputDist]
    let fib := Finset.univ.filter (fun x : Fin n → Bool => F x = a)
    have hrewrite : (∑ x : Fin n → Bool, if F x = a then
        ((2 : ℚ) ^ n)⁻¹ * (P.p (F x) / (unifPushforward F).p (F x)) else 0) =
        ∑ _x ∈ fib, ((2 : ℚ) ^ n)⁻¹ * (P.p a / (unifPushforward F).p a) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hfx : F x = a := (Finset.mem_filter.mp hx).2
      rw [hfx]
    rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
    by_cases hcard0 : fib.card = 0
    · have hA0 : (unifPushforward F).p a = 0 := by
        rw [unifPushforward_apply]; simp [fib, hcard0]
      have hPa_le : P.p a ≤ 0 := by simpa [hA0] using hbound a
      rw [hcard0, Nat.cast_zero, zero_mul]
      exact (le_antisymm hPa_le (P.nonneg a)).symm
    · have hcard_pos : (0 : ℚ) < (fib.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
      have hA : (unifPushforward F).p a = (fib.card : ℚ) / (2 : ℚ) ^ n :=
        unifPushforward_apply F a
      have h2ne : (2 : ℚ) ^ n ≠ 0 := by positivity
      have hAne : (unifPushforward F).p a ≠ 0 := by
        rw [hA]; exact div_ne_zero (ne_of_gt hcard_pos) h2ne
      have hinv : ((2 : ℚ) ^ n)⁻¹ * (fib.card : ℚ) = (unifPushforward F).p a := by
        rw [hA]; field_simp [h2ne]
      calc
        (fib.card : ℚ) * (((2 : ℚ) ^ n)⁻¹ * (P.p a / (unifPushforward F).p a))
            = (((2 : ℚ) ^ n)⁻¹ * (fib.card : ℚ)) * (P.p a / (unifPushforward F).p a) := by ring
        _ = (unifPushforward F).p a * (P.p a / (unifPushforward F).p a) := by rw [hinv]
        _ = P.p a := by field_simp [hAne]

end ConditioningLemma

/-! ## Section 3: Tilted Product Distribution & Repaired Signed `Lemma 4` (`[AGORS20-E2]`) -/

section TiltedProduct

/-- Coordinate tilt factor `1 + γ` if `a_j = z_j`, else `1 - γ`. -/
def tiltFactor (γ : ℚ) (z a : Bool) : ℚ :=
  if a = z then 1 + γ else 1 - γ

/-- Unnormalized tilted product weight `Pz(a) = A(a) * ∏ j, (1 + (-1)^{a_j + z_j} γ)`. -/
def tiltedProdMass {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ)
    (z a : Fin D → Bool) : ℚ :=
  A.p a * ∏ j : Fin D, tiltFactor γ (z j) (a j)

/-- Normalizing constant `C_z = ∑ a, Pz(a)` of the tilted product distribution. -/
def tiltedNorm {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ) (z : Fin D → Bool) : ℚ :=
  ∑ a : Fin D → Bool, tiltedProdMass A γ z a

/-- Nonnegativity of `tiltedProdMass` when `γ ≤ 1` (`-1 ≤ γ ≤ 1`). -/
theorem tiltedProdMass_nonneg {D : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (z a : Fin D → Bool) :
    0 ≤ tiltedProdMass A γ z a := by
  unfold tiltedProdMass tiltFactor
  refine mul_nonneg (A.nonneg a) (Finset.prod_nonneg fun j _ => ?_)
  split_ifs <;> linarith

/-- Sum of `tiltedNorm A γ z` over all centers `z : Fin D → Bool` equals `2 ^ D`. -/
theorem sum_tiltedNorm_eq_two_pow {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ) :
    ∑ z : Fin D → Bool, tiltedNorm A γ z = (2 : ℚ) ^ D := by
  unfold tiltedNorm tiltedProdMass
  rw [Finset.sum_comm]
  have hperA : ∀ a : Fin D → Bool,
      (∑ z : Fin D → Bool, A.p a * ∏ j : Fin D, tiltFactor γ (z j) (a j)) =
      A.p a * (2 : ℚ) ^ D := by
    intro a
    rw [← Finset.mul_sum]
    congr 1
    have hprod := Fintype.prod_sum (fun j b => tiltFactor γ b (a j))
    rw [← hprod]
    have hcoord : ∀ j : Fin D, tiltFactor γ true (a j) + tiltFactor γ false (a j) = 2 := by
      intro j
      unfold tiltFactor
      cases a j <;> simp <;> ring
    simp [hcoord]
  simp_rw [hperA, ← Finset.sum_mul, A.sum_one, one_mul]

/-- Existence of a maximizing center `z*` with `1 ≤ tiltedNorm A γ z*` and
`∀ z, tiltedNorm A γ z ≤ tiltedNorm A γ z*`. -/
theorem exists_max_tiltedNorm {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ) :
    ∃ zStar : Fin D → Bool,
      1 ≤ tiltedNorm A γ zStar ∧ ∀ z : Fin D → Bool, tiltedNorm A γ z ≤ tiltedNorm A γ zStar := by
  obtain ⟨zStar, _, hzMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin D → Bool))
    (tiltedNorm A γ) Finset.univ_nonempty
  refine ⟨zStar, ?_, fun z => hzMax z (Finset.mem_univ z)⟩
  have hsum : ∑ z : Fin D → Bool, tiltedNorm A γ z ≤ (2 : ℚ) ^ D * tiltedNorm A γ zStar := by
    calc
      ∑ z : Fin D → Bool, tiltedNorm A γ z
          ≤ ∑ _z : Fin D → Bool, tiltedNorm A γ zStar :=
            Finset.sum_le_sum fun z _ => hzMax z (Finset.mem_univ z)
      _ = (2 : ℚ) ^ D * tiltedNorm A γ zStar := by
            simp [Finset.sum_const]
  rw [sum_tiltedNorm_eq_two_pow] at hsum
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
  exact le_of_mul_le_mul_left (by simpa [mul_one] using hsum) h2pos

/-- Normalized tilted product distribution `P^{z, γ}`. -/
def tiltedProdDist {D : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (z : Fin D → Bool) (hCpos : 0 < tiltedNorm A γ z) :
    NZDist (Fin D → Bool) where
  p a := tiltedProdMass A γ z a / tiltedNorm A γ z
  nonneg a := div_nonneg (tiltedProdMass_nonneg A hγ0 hγ1 z a) (le_of_lt hCpos)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hCpos)

/-- **`Lemma 3` (`tiltedProd_ratio_le`):** if `1 ≤ tiltedNorm A γ z*` and `(1 + γ)^D ≤ 2^g`, then
every output `a : Fin D → Bool` satisfies `P^{z*, γ}(a) ≤ 2^g * A(a)`. -/
theorem tiltedProd_ratio_le {D g : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (zStar : Fin D → Bool)
    (hCge : 1 ≤ tiltedNorm A γ zStar) (hpow : (1 + γ) ^ D ≤ (2 : ℚ) ^ g) :
    let hCpos : 0 < tiltedNorm A γ zStar := lt_of_lt_of_le (by norm_num) hCge
    ∀ a : Fin D → Bool, (tiltedProdDist A hγ0 hγ1 zStar hCpos).p a ≤ (2 : ℚ) ^ g * A.p a := by
  intro hCpos a
  dsimp only [tiltedProdDist, tiltedProdMass]
  have hprod_le : ∏ j : Fin D, tiltFactor γ (zStar j) (a j) ≤ (1 + γ) ^ D := by
    calc
      ∏ j : Fin D, tiltFactor γ (zStar j) (a j)
          ≤ ∏ _j : Fin D, (1 + γ) :=
            Finset.prod_le_prod₀ (fun j _ => by unfold tiltFactor; split_ifs <;> linarith)
              (fun j _ => by unfold tiltFactor; split_ifs <;> linarith)
      _ = (1 + γ) ^ D := by simp
  have hnum : A.p a * ∏ j : Fin D, tiltFactor γ (zStar j) (a j) ≤ (2 : ℚ) ^ g * A.p a := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hprod_le hpow) (A.nonneg a)
    linarith
  exact div_le_of_le_mul₀ (le_of_lt hCpos) (mul_nonneg (by positivity) (A.nonneg a))
    (le_trans hnum (le_mul_of_one_le_right (mul_nonneg (by positivity) (A.nonneg a)) hCge))

/-- Exact LIPIcs Appendix A algebraic identity (`[AGORS20-E2]` fixing omitted `γ` in L1538):
`(1 + γ) * S₀ - (1 - γ) * S₁ - γ * ((1 + γ) * S₀ + (1 - γ) * S₁) = (1 - γ^2) * (S₀ - S₁)`. -/
theorem tilted_lipics_appendixA_identity (γ S₀ S₁ : ℚ) :
    (1 + γ) * S₀ - (1 - γ) * S₁ - γ * ((1 + γ) * S₀ + (1 - γ) * S₁) =
      (1 - γ ^ 2) * (S₀ - S₁) := by
  ring

/-- Partial tilted sum over coordinates `j ≠ i` partitioned by `a_i = b`. -/
def tiltedSliceSum {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ)
    (z : Fin D → Bool) (i : Fin D) (b : Bool) : ℚ :=
  ∑ a : Fin D → Bool,
    if a i = b then A.p a * ∏ j ∈ Finset.univ.erase i, tiltFactor γ (z j) (a j) else 0

/-- `tiltedSliceSum` is nonnegative for `0 ≤ γ ≤ 1`. -/
theorem tiltedSliceSum_nonneg {D : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (z : Fin D → Bool) (i : Fin D) (b : Bool) :
    0 ≤ tiltedSliceSum A γ z i b := by
  unfold tiltedSliceSum
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · refine mul_nonneg (A.nonneg a) (Finset.prod_nonneg fun j _ => ?_)
    unfold tiltFactor; split_ifs <;> linarith
  · exact le_rfl

/-- Splitting `tiltedNorm A γ z` along coordinate `i`:
`tiltedNorm A γ z = (tiltFactor γ (z i) false) * S_false + (tiltFactor γ (z i) true) * S_true`. -/
theorem tiltedNorm_split_coord {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ)
    (z : Fin D → Bool) (i : Fin D) :
    tiltedNorm A γ z =
      tiltFactor γ (z i) false * tiltedSliceSum A γ z i false +
      tiltFactor γ (z i) true * tiltedSliceSum A γ z i true := by
  unfold tiltedNorm tiltedProdMass tiltedSliceSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hprod : (∏ j : Fin D, tiltFactor γ (z j) (a j)) =
      tiltFactor γ (z i) (a i) * ∏ j ∈ Finset.univ.erase i, tiltFactor γ (z j) (a j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => tiltFactor γ (z j) (a j)) (Finset.mem_univ i)).symm
  cases hai : a i
  · simp only [↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
    rw [hprod, hai]; ring
  · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add]
    rw [hprod, hai]; ring

/-- Splitting `∑ a, Pz(a) * sgnBool (a i)` along coordinate `i`. -/
theorem tiltedSgnSum_split_coord {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ)
    (z : Fin D → Bool) (i : Fin D) :
    (∑ a : Fin D → Bool, tiltedProdMass A γ z a * sgnBool (a i)) =
      tiltFactor γ (z i) false * tiltedSliceSum A γ z i false -
      tiltFactor γ (z i) true * tiltedSliceSum A γ z i true := by
  unfold tiltedProdMass tiltedSliceSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hprod : (∏ j : Fin D, tiltFactor γ (z j) (a j)) =
      tiltFactor γ (z i) (a i) * ∏ j ∈ Finset.univ.erase i, tiltFactor γ (z j) (a j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => tiltFactor γ (z j) (a j)) (Finset.mem_univ i)).symm
  cases hai : a i
  · simp only [↓reduceIte, Bool.false_eq_true, mul_zero, sub_zero, sgnBool]
    rw [hprod, hai]; ring
  · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, zero_sub, sgnBool]
    rw [hprod, hai]; ring

/-- Flipping coordinate `i` of `z` leaves `tiltedSliceSum A γ z i b` invariant. -/
theorem tiltedSliceSum_update_eq {D : Nat} (A : NZDist (Fin D → Bool)) (γ : ℚ)
    (z : Fin D → Bool) (i : Fin D) (b : Bool) :
    tiltedSliceSum A γ (Function.update z i (!z i)) i b = tiltedSliceSum A γ z i b := by
  unfold tiltedSliceSum
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hne]
  · rfl

private lemma tilted_bias_algebra_false {γ C S₀ S₁ : ℚ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hCpos : 0 < C)
    (hC_eq : C = (1 + γ) * S₀ + (1 - γ) * S₁)
    (hle : (1 - γ) * S₀ + (1 + γ) * S₁ ≤ (1 + γ) * S₀ + (1 - γ) * S₁) :
    γ ≤ ((1 + γ) * S₀ - (1 - γ) * S₁) / C := by
  have hS : S₁ ≤ S₀ := by nlinarith
  have h1g : 0 < 1 - γ ^ 2 := by nlinarith
  have hid := tilted_lipics_appendixA_identity γ S₀ S₁
  have hnum : C * γ ≤ (1 + γ) * S₀ - (1 - γ) * S₁ := by
    rw [hC_eq]
    nlinarith [mul_nonneg (le_of_lt h1g) (sub_nonneg.mpr hS)]
  exact (le_div_iff₀ hCpos).mpr (by linarith)

private lemma tilted_bias_algebra_true {γ C S₀ S₁ : ℚ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hCpos : 0 < C)
    (hC_eq : C = (1 - γ) * S₀ + (1 + γ) * S₁)
    (hle : (1 + γ) * S₀ + (1 - γ) * S₁ ≤ (1 - γ) * S₀ + (1 + γ) * S₁) :
    γ ≤ -(((1 - γ) * S₀ - (1 + γ) * S₁) / C) := by
  have hS : S₀ ≤ S₁ := by nlinarith
  have h1g : 0 < 1 - γ ^ 2 := by nlinarith
  have hid := tilted_lipics_appendixA_identity γ S₁ S₀
  have hnum : C * γ ≤ -((1 - γ) * S₀ - (1 + γ) * S₁) := by
    rw [hC_eq]
    nlinarith [mul_nonneg (le_of_lt h1g) (sub_nonneg.mpr hS)]
  rw [← neg_div]
  exact (le_div_iff₀ hCpos).mpr (by linarith)

private lemma tiltedProd_expect_sgn_eq {D : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (z : Fin D → Bool) (hCpos : 0 < tiltedNorm A γ z)
    (i : Fin D) :
    expect (tiltedProdDist A hγ0 hγ1 z hCpos) (fun a => sgnBool (a i)) =
      (tiltFactor γ (z i) false * tiltedSliceSum A γ z i false -
        tiltFactor γ (z i) true * tiltedSliceSum A γ z i true) /
        tiltedNorm A γ z := by
  unfold expect tiltedProdDist
  dsimp only
  have hsum : (∑ a : Fin D → Bool, (tiltedProdMass A γ z a / tiltedNorm A γ z) *
      sgnBool (a i)) =
      (∑ a : Fin D → Bool, tiltedProdMass A γ z a * sgnBool (a i)) /
        tiltedNorm A γ z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, tiltedSgnSum_split_coord]

private lemma tiltedProd_signed_bias_core {D : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (zStar : Fin D → Bool)
    (hzMax : ∀ z : Fin D → Bool, tiltedNorm A γ z ≤ tiltedNorm A γ zStar) (i : Fin D)
    (hCpos : 0 < tiltedNorm A γ zStar) :
    γ ≤ sgnBool (zStar i) *
      expect (tiltedProdDist A (le_of_lt hγ0) (le_of_lt hγ1) zStar hCpos) (fun a => sgnBool (a i)) := by
  let z' : Fin D → Bool := Function.update zStar i (!zStar i)
  have hle : tiltedNorm A γ z' ≤ tiltedNorm A γ zStar := hzMax z'
  rw [tiltedNorm_split_coord A γ z' i, tiltedNorm_split_coord A γ zStar i,
    tiltedSliceSum_update_eq, tiltedSliceSum_update_eq] at hle
  have hz'i : z' i = !zStar i := Function.update_self i (!zStar i) zStar
  rw [hz'i] at hle
  have hC_eq : tiltedNorm A γ zStar =
      tiltFactor γ (zStar i) false * tiltedSliceSum A γ zStar i false +
        tiltFactor γ (zStar i) true * tiltedSliceSum A γ zStar i true :=
    tiltedNorm_split_coord A γ zStar i
  rw [tiltedProd_expect_sgn_eq]
  generalize tiltedSliceSum A γ zStar i false = S₀ at hle hC_eq ⊢
  generalize tiltedSliceSum A γ zStar i true = S₁ at hle hC_eq ⊢
  generalize tiltedNorm A γ zStar = C at hCpos hle hC_eq ⊢
  cases hzi : zStar i <;>
    simp only [hzi, Bool.not_false, Bool.not_true, tiltFactor, sgnBool,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hle hC_eq ⊢
  · rw [one_mul]
    exact tilted_bias_algebra_false hγ0 hγ1 hCpos hC_eq hle
  · rw [neg_one_mul]
    exact tilted_bias_algebra_true hγ0 hγ1 hCpos hC_eq hle

private lemma signed_bias_imp_tvDist_ge {D : Nat} (P : NZDist (Fin D → Bool))
    (i : Fin D) (z : Bool) {γ : ℚ}
    (hsgn : γ ≤ sgnBool z * expect P (fun a => sgnBool (a i))) :
    γ / 2 ≤ tvDist (mapDist (fun a => a i) P) (unifDist Bool) := by
  rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_mapDist]
  have habs : γ ≤ |expect P (fun a => sgnBool (a i))| := by
    cases z
    · simp only [sgnBool, Bool.false_eq_true, ↓reduceIte, one_mul] at hsgn
      exact le_trans hsgn (le_abs_self _)
    · simp only [sgnBool, ↓reduceIte, neg_one_mul] at hsgn
      exact le_trans hsgn (neg_le_abs _)
  linarith

/-- **Repaired Signed `Lemma 4` / LIPIcs Appendix A (`tiltedProd_signed_bias_ge`, `[AGORS20-E2]`):**
At any maximizer `z*` of `tiltedNorm A γ`, EVERY coordinate `i : Fin D` satisfies the exact signed
bias inequality `sgnBool (z* i) * expect P (fun a => sgnBool (a i)) ≥ γ`, hence
`tvDist (mapDist (fun a => a i) P) (unifDist Bool) ≥ γ / 2`. -/
theorem tiltedProd_signed_bias_ge {D : Nat} (A : NZDist (Fin D → Bool)) {γ : ℚ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (zStar : Fin D → Bool)
    (hCge : 1 ≤ tiltedNorm A γ zStar)
    (hzMax : ∀ z : Fin D → Bool, tiltedNorm A γ z ≤ tiltedNorm A γ zStar) (i : Fin D) :
    let hCpos : 0 < tiltedNorm A γ zStar := lt_of_lt_of_le (by norm_num) hCge
    let P := tiltedProdDist A (le_of_lt hγ0) (le_of_lt hγ1) zStar hCpos
    γ ≤ sgnBool (zStar i) * expect P (fun a => sgnBool (a i)) ∧
      γ / 2 ≤ tvDist (mapDist (fun a => a i) P) (unifDist Bool) := by
  intro hCpos P
  have hsgn : γ ≤ sgnBool (zStar i) * expect P (fun a => sgnBool (a i)) :=
    tiltedProd_signed_bias_core A hγ0 hγ1 zStar hzMax i hCpos
  exact ⟨hsgn, signed_bias_imp_tvDist_ge P i (zStar i) hsgn⟩

/-! ### Disproof of Unsigned ECCC Eq. (15) (`[AGORS20-E2]`) -/

/-- Explicit `(1, 1/3)`-somewhere extractor on `n = 2, D = 3` whose output support is
`{(true,true,true), (false,true,true), (true,false,true), (true,true,false)}`:
for `x = (false, false)` outputs `(true, true, true)`; for `x = (false, true)`, `(true, false)`,
`(true, true)` flips coordinate `0`, `1`, `2` respectively to `false`. -/
def counterexLem4Ext (x : Fin 2 → Bool) (i : Fin 3) : Bool :=
  match x 0, x 1, i.1 with
  | false, false, _ => true
  | false, true, 0 => false
  | false, true, _ => true
  | true, false, 1 => false
  | true, false, _ => true
  | true, true, 2 => false
  | true, true, _ => true

/-- `counterexLem4Ext` is a genuine `(1, 1/3)`-somewhere extractor (`n = 2, k = 1, D = 3`). -/
theorem counterexLem4Ext_isSomewhereExtractor :
    IsSomewhereExtractor counterexLem4Ext 1 (1 / 3) := by
  intro X hX
  let p0 := X.p (fun j => if j = 0 then false else false)
  let p1 := X.p (fun j => if j = 0 then false else true)
  let p2 := X.p (fun j => if j = 0 then true else false)
  let p3 := X.p (fun j => if j = 0 then true else true)
  have hall_pts : ∀ x : Fin 2 → Bool,
      x = (fun j => if j = 0 then false else false) ∨
      x = (fun j => if j = 0 then false else true) ∨
      x = (fun j => if j = 0 then true else false) ∨
      x = (fun j => if j = 0 then true else true) := by
    intro x
    cases h0 : x 0 <;> cases h1 : x 1
    · left; funext j; fin_cases j <;> simp [h0, h1]
    · right; left; funext j; fin_cases j <;> simp [h0, h1]
    · right; right; left; funext j; fin_cases j <;> simp [h0, h1]
    · right; right; right; funext j; fin_cases j <;> simp [h0, h1]
  have hsum : p0 + p1 + p2 + p3 = 1 := by
    have h1 := X.sum_one
    rw [← h1]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {(fun j => if j = 0 then false else false),
         (fun j => if j = 0 then false else true),
         (fun j => if j = 0 then true else false),
         (fun j => if j = 0 then true else true)} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall_pts x
    rw [huniv]
    have hd1 : (fun j : Fin 2 => if j = 0 then false else false) ∉
        ({(fun j => if j = 0 then false else true),
          (fun j => if j = 0 then true else false),
          (fun j => if j = 0 then true else true)} : Finset (Fin 2 → Bool)) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact Bool.false_ne_true (congrFun h 1)
      · exact Bool.false_ne_true (congrFun h 0)
      · exact Bool.false_ne_true (congrFun h 0)
    have hd2 : (fun j : Fin 2 => if j = 0 then false else true) ∉
        ({(fun j => if j = 0 then true else false),
          (fun j => if j = 0 then true else true)} : Finset (Fin 2 → Bool)) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact Bool.false_ne_true (congrFun h 0)
      · exact Bool.false_ne_true (congrFun h 0)
    have hd3 : (fun j : Fin 2 => if j = 0 then true else false) ≠
        (fun j : Fin 2 => if j = 0 then true else true) := by
      intro h; exact Bool.false_ne_true (congrFun h 1)
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
    dsimp only [p0, p1, p2, p3]
    ring
  have hp0_le : p0 ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hp1_le : p1 ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hp2_le : p2 ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hp3_le : p3 ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hp123 : 1 / 2 ≤ p1 + p2 + p3 := by linarith
  have htv_eq : ∀ i : Fin 3,
      tvDist (seedOutDist counterexLem4Ext X i) (unifDist Bool) =
        1 / 2 - (if i = 0 then p1 else if i = 1 then p2 else p3) := by
    intro i
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
    have hsgnsum : (∑ x : Fin 2 → Bool, X.p x * sgnBool (counterexLem4Ext x i)) =
        p0 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else false) i) +
        p1 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else true) i) +
        p2 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else false) i) +
        p3 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else true) i) := by
      have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
          {(fun j => if j = 0 then false else false),
           (fun j => if j = 0 then false else true),
           (fun j => if j = 0 then true else false),
           (fun j => if j = 0 then true else true)} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hall_pts x
      rw [huniv]
      have hd1 : (fun j : Fin 2 => if j = 0 then false else false) ∉
          ({(fun j => if j = 0 then false else true),
            (fun j => if j = 0 then true else false),
            (fun j => if j = 0 then true else true)} : Finset (Fin 2 → Bool)) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Bool.false_ne_true (congrFun h 1)
        · exact Bool.false_ne_true (congrFun h 0)
        · exact Bool.false_ne_true (congrFun h 0)
      have hd2 : (fun j : Fin 2 => if j = 0 then false else true) ∉
          ({(fun j => if j = 0 then true else false),
            (fun j => if j = 0 then true else true)} : Finset (Fin 2 → Bool)) := by
        intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact Bool.false_ne_true (congrFun h 0)
        · exact Bool.false_ne_true (congrFun h 0)
      have hd3 : (fun j : Fin 2 => if j = 0 then true else false) ≠
          (fun j : Fin 2 => if j = 0 then true else true) := by
        intro h; exact Bool.false_ne_true (congrFun h 1)
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
      dsimp only [p0, p1, p2, p3]
      ring
    rw [hsgnsum]
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · have hex : p0 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else false) ⟨0, hiv⟩) +
          p1 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else true) ⟨0, hiv⟩) +
          p2 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else false) ⟨0, hiv⟩) +
          p3 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else true) ⟨0, hiv⟩) =
          -(1 - 2 * p1) := by
        simp [counterexLem4Ext, sgnBool]; linarith
      rw [hex, abs_neg, abs_of_nonneg (by linarith)]; simp; ring
    · have hex : p0 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else false) ⟨1, hiv⟩) +
          p1 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else true) ⟨1, hiv⟩) +
          p2 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else false) ⟨1, hiv⟩) +
          p3 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else true) ⟨1, hiv⟩) =
          -(1 - 2 * p2) := by
        simp [counterexLem4Ext, sgnBool]; linarith
      rw [hex, abs_neg, abs_of_nonneg (by linarith)]; simp; ring
    · have hex : p0 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else false) ⟨2, hiv⟩) +
          p1 * sgnBool (counterexLem4Ext (fun j => if j = 0 then false else true) ⟨2, hiv⟩) +
          p2 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else false) ⟨2, hiv⟩) +
          p3 * sgnBool (counterexLem4Ext (fun j => if j = 0 then true else true) ⟨2, hiv⟩) =
          -(1 - 2 * p3) := by
        simp [counterexLem4Ext, sgnBool]; linarith
      rw [hex, abs_neg, abs_of_nonneg (by linarith)]; simp; ring
  by_cases h1 : 1 / 6 ≤ p1
  · refine ⟨0, ?_⟩
    rw [htv_eq 0]; simp only [↓reduceIte]; linarith
  · by_cases h2 : 1 / 6 ≤ p2
    · refine ⟨1, ?_⟩
      rw [htv_eq 1]; simp only [Fin.reduceEq, ↓reduceIte]; linarith
    · refine ⟨2, ?_⟩
      rw [htv_eq 2]; simp only [Fin.reduceEq, ↓reduceIte]; linarith

private lemma counterexLem4Ext_card (b0 b1 b2 : Bool) :
    (Finset.univ.filter (fun x : Fin 2 → Bool =>
      counterexLem4Ext x = fun j : Fin 3 =>
        if j = 0 then b0 else if j = 1 then b1 else b2)).card =
      if b0 = false ∧ b1 = true ∧ b2 = true then 1
      else if b0 = true ∧ b1 = false ∧ b2 = true then 1
      else if b0 = true ∧ b1 = true ∧ b2 = false then 1
      else if b0 = true ∧ b1 = true ∧ b2 = true then 1
      else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℚ) :
    (∑ a : Fin 3 → Bool, f a) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        f (fun j : Fin 3 => if j = 0 then b0 else if j = 1 then b1 else b2) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun a => (a 0, a 1, a 2)
      invFun := fun t j => if j = 0 then t.1 else if j = 1 then t.2.1 else t.2.2
      left_inv := fun a => by funext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e _ (fun t => f (e.symm t)) (fun a => by
    simp only [e, Equiv.coe_fn_mk]
    congr 1; funext j; fin_cases j <;> rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- **Formal Mechanized Refutation of Unsigned ECCC Eq. (15) (`[AGORS20-E2]`):**
For `counterexLem4Ext` (`n = 2, k = 1, D = 3, γ = 1/4`, satisfying `IsSomewhereExtractor _ 1 (1/3)`
and `(1 + γ)^3 = 125/64 ≤ 2^{2 - 1}`), `z* = (true, true, true)` is the **unique** maximizer of
`tiltedNorm A (1/4)` (value `175/128`), and for EVERY `z*` maximizing `tiltedNorm A (1/4)` and EVERY
`i : Fin 3`, the unsigned ECCC eq. (15) expectation `𝔼_{a ~ P^{z*, 1/4}}[sgnBool (a i)]` equals
`-4/7 < 0 < 1/4 = γ`, strictly refuting `γ ≤ 𝔼[χ_{i}]`. -/
theorem refute_unsigned_lemma4_eccc_eq15 :
    let A := unifPushforward (fun x : Fin 2 → Bool => counterexLem4Ext x)
    let γ : ℚ := 1 / 4
    let zTop : Fin 3 → Bool := fun _ => true
    IsSomewhereExtractor counterexLem4Ext 1 (1 / 3) ∧
    (1 + γ) ^ 3 ≤ (2 : ℚ) ^ (2 - 1) ∧
    tiltedNorm A γ zTop = 175 / 128 ∧
    (∀ z : Fin 3 → Bool, z ≠ zTop → tiltedNorm A γ z < tiltedNorm A γ zTop) ∧
    (∀ (zStar : Fin 3 → Bool) (_hzMax : ∀ z, tiltedNorm A γ z ≤ tiltedNorm A γ zStar)
      (hCpos : 0 < tiltedNorm A γ zStar) (i : Fin 3),
      expect (tiltedProdDist A (by norm_num) (by norm_num) zStar hCpos) (fun a => sgnBool (a i)) =
        -4 / 7 ∧
      ¬ (γ ≤ expect (tiltedProdDist A (by norm_num) (by norm_num) zStar hCpos)
        (fun a => sgnBool (a i)))) := by
  intro A γ zTop
  have hA_vals : ∀ a : Fin 3 → Bool,
      A.p a = if a 0 = false ∧ a 1 = true ∧ a 2 = true then 1 / 4
        else if a 0 = true ∧ a 1 = false ∧ a 2 = true then 1 / 4
        else if a 0 = true ∧ a 1 = true ∧ a 2 = false then 1 / 4
        else if a 0 = true ∧ a 1 = true ∧ a 2 = true then 1 / 4
        else 0 := by
    intro a
    rw [show A = unifPushforward (fun x : Fin 2 → Bool => counterexLem4Ext x) from rfl,
      unifPushforward_apply]
    have ha_eq : a = fun j : Fin 3 => if j = 0 then a 0 else if j = 1 then a 1 else a 2 := by
      funext j; fin_cases j <;> rfl
    conv_lhs => rw [ha_eq]
    rw [counterexLem4Ext_card (a 0) (a 1) (a 2)]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> norm_num
  have hnorm_formula : ∀ z : Fin 3 → Bool,
      tiltedNorm A γ z =
        (1 / 4) * (tiltFactor γ (z 0) false * tiltFactor γ (z 1) true * tiltFactor γ (z 2) true +
          tiltFactor γ (z 0) true * tiltFactor γ (z 1) false * tiltFactor γ (z 2) true +
          tiltFactor γ (z 0) true * tiltFactor γ (z 1) true * tiltFactor γ (z 2) false +
          tiltFactor γ (z 0) true * tiltFactor γ (z 1) true * tiltFactor γ (z 2) true) := by
    intro z
    unfold tiltedNorm tiltedProdMass
    have hsplit : ∀ a : Fin 3 → Bool,
        (∏ j : Fin 3, tiltFactor γ (z j) (a j)) =
          tiltFactor γ (z 0) (a 0) * tiltFactor γ (z 1) (a 1) * tiltFactor γ (z 2) (a 2) := by
      intro a; simp [Fin.prod_univ_three, mul_assoc]
    simp_rw [hsplit, hA_vals]
    rw [sum_fin3_bool]
    simp only [Fintype.sum_bool]
    norm_num
    ring
  have hzTop_val : tiltedNorm A γ zTop = 175 / 128 := by
    rw [hnorm_formula]
    simp only [zTop, tiltFactor, γ]
    norm_num
  have hlt_other : ∀ z : Fin 3 → Bool, z ≠ zTop → tiltedNorm A γ z < tiltedNorm A γ zTop := by
    intro z hne
    rw [hzTop_val, hnorm_formula]
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz2 : z 2
    · simp only [tiltFactor, γ]; norm_num
    · simp only [tiltFactor, γ]; norm_num
    · simp only [tiltFactor, γ]; norm_num
    · simp only [tiltFactor, γ]; norm_num
    · simp only [tiltFactor, γ]; norm_num
    · simp only [tiltFactor, γ]; norm_num
    · simp only [tiltFactor, γ]; norm_num
    · exfalso; apply hne; funext j; fin_cases j <;> simp [zTop, hz0, hz1, hz2]
  refine ⟨counterexLem4Ext_isSomewhereExtractor, by norm_num [γ], hzTop_val, hlt_other, ?_⟩
  intro zStar hzMax hCpos i
  have hz_eq : zStar = zTop := by
    by_contra hne
    have hlt := hlt_other zStar hne
    linarith [hzMax zTop]
  subst hz_eq
  have hexp_eq : expect (tiltedProdDist A (by norm_num) (by norm_num) zTop hCpos)
      (fun a => sgnBool (a i)) = -4 / 7 := by
    unfold expect tiltedProdDist tiltedProdMass
    dsimp only
    have hrew : ∀ a : Fin 3 → Bool,
        (A.p a * ∏ j : Fin 3, tiltFactor γ (zTop j) (a j)) / tiltedNorm A γ zTop * sgnBool (a i) =
        (A.p a * (∏ j : Fin 3, tiltFactor γ (zTop j) (a j)) * sgnBool (a i)) /
          tiltedNorm A γ zTop := fun a => by ring
    simp_rw [hrew]
    rw [← Finset.sum_div, hzTop_val]
    have hsplit : ∀ a : Fin 3 → Bool,
        (∏ j : Fin 3, tiltFactor γ (zTop j) (a j)) =
          tiltFactor γ (zTop 0) (a 0) * tiltFactor γ (zTop 1) (a 1) * tiltFactor γ (zTop 2) (a 2) := by
      intro a; simp [Fin.prod_univ_three, mul_assoc]
    simp_rw [hsplit, hA_vals]
    rw [sum_fin3_bool]
    fin_cases i <;> simp [zTop, tiltFactor, sgnBool, γ] <;> norm_num
  rw [hexp_eq]
  exact ⟨rfl, by norm_num [γ]⟩

end TiltedProduct

/-! ## Section 4: Somewhere & Probable Extractor Lower Bounds + Nuclear Disproof (`Theorems 1 & 5`) -/

section SomewhereAndProbableLowerBounds

/-- **Pigeonhole Seed Lower Bound (`D > n - k`):**
Every `(k, ε)`-somewhere extractor `Ext : (Fin n → Bool) → Fin D → Bool` with `k ≤ n` and
`ε < 1 / 2` satisfies `n - k < D` (and in particular `0 < D`). -/
theorem somewhereExtractor_seed_gt_gap {n D k : Nat} {ε : ℚ}
    (hk : k ≤ n) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → Fin D → Bool)
    (hExt : IsSomewhereExtractor Ext k ε) :
    n - k < D := by
  by_contra hle
  push Not at hle
  have hkd : k + D ≤ n := by omega
  let F : (Fin n → Bool) → (Fin D → Bool) := fun x => Ext x
  let fiber : (Fin D → Bool) → Finset (Fin n → Bool) := fun a =>
    Finset.univ.filter fun x => F x = a
  have hsum : ∑ a : Fin D → Bool, (fiber a).card = 2 ^ n := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := F) (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (Fin D → Bool))) (fun _ _ => Finset.mem_univ _)
    have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    rw [← h2]
    exact h1.symm
  have hex : ∃ a : Fin D → Bool, 2 ^ k ≤ (fiber a).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a : Fin D → Bool, (fiber a).card < ∑ _a : Fin D → Bool, 2 ^ k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hall a
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul, ← pow_add] at hlt
    have hpow : 2 ^ (D + k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨a, ha⟩ := hex
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq ha
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
  let X := flatDist S hSne
  have hX : HasMinEntropy X k := flatDist_hasMinEntropy S hSne (le_of_eq hScard.symm)
  obtain ⟨i, hi⟩ := hExt X hX
  have hconst : seedOutDist Ext X i = diracDist (a i) := by
    ext b
    unfold seedOutDist mapDist diracDist X flatDist
    dsimp only
    by_cases hb : b = a i
    · subst hb
      simp only [↓reduceIte]
      have hterm : ∀ x : Fin n → Bool,
          (if Ext x i = a i then (if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0) else 0) =
          if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hFx : F x = a := (Finset.mem_filter.mp (hSsub hx)).2
          have hEx : Ext x i = a i := congrFun hFx i
          simp [hx, hEx]
        · simp [hx]
      simp_rw [hterm]
      exact (flatDist S hSne).sum_one
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ S
      · have hFx : F x = a := (Finset.mem_filter.mp (hSsub hx)).2
        have hEx : Ext x i = a i := congrFun hFx i
        have hne : Ext x i ≠ b := by rw [hEx]; exact Ne.symm hb
        simp [hne]
      · simp [hx]
  rw [hconst, tvDist_dirac_bool_unif] at hi
  linarith

/-- Rational tilted-product lower bound: for EVERY rational `γ ∈ (0, 1)` with `(1 + γ)^D ≤ 2^(n - k)`,
any `(k, ε)`-somewhere extractor (`k ≤ n`) must have `γ / 2 ≤ ε`. -/
theorem somewhereExtractor_rat_bias_ge {n D k : Nat} {ε γ : ℚ}
    (hk : k ≤ n) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hpow : (1 + γ) ^ D ≤ (2 : ℚ) ^ (n - k))
    (Ext : (Fin n → Bool) → Fin D → Bool)
    (hExt : IsSomewhereExtractor Ext k ε) :
    γ / 2 ≤ ε := by
  let A := unifPushforward (fun x : Fin n → Bool => Ext x)
  obtain ⟨zStar, hCge, hzMax⟩ := exists_max_tiltedNorm A γ
  have hCpos : 0 < tiltedNorm A γ zStar := lt_of_lt_of_le (by norm_num) hCge
  let P := tiltedProdDist A (le_of_lt hγ0) (le_of_lt hγ1) zStar hCpos
  have hratio : ∀ a : Fin D → Bool, P.p a ≤ (2 : ℚ) ^ (n - k) * A.p a :=
    tiltedProd_ratio_le A (le_of_lt hγ0) (le_of_lt hγ1) zStar hCge hpow
  obtain ⟨X, hX, hmap⟩ := agors20_conditioning_lemma hk (fun x => Ext x) P hratio
  obtain ⟨i, hi⟩ := hExt X hX
  have hbias := (tiltedProd_signed_bias_ge A hγ0 hγ1 zStar hCge hzMax i).2
  have hmap_i : seedOutDist Ext X i = mapDist (fun a => a i) P := by
    unfold seedOutDist
    rw [← hmap, mapDist_comp]
  rw [hmap_i] at hi
  exact le_trans hbias hi

/-- Elementary real bound `Real.log 2 < 1` (since `2 < exp 1`). -/
theorem real_log_two_lt_one : Real.log 2 < 1 := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (by norm_num) h2lt

/-- **`Theorem 1` (`agors20_theorem1_somewhere_extractor_lb`):**
Every `(k, ε)`-somewhere extractor `Ext : (Fin n → Bool) → Fin D → Bool` with `k ≤ n` and
`ε < 1 / 2` satisfies `0 < ε` (when `k < n`) and
`(D : ℝ) ≥ (Real.log 2 / 2) * ((n - k : ℕ) : ℝ) / (ε : ℝ)`. -/
theorem agors20_theorem1_somewhere_extractor_lb {n D k : Nat} {ε : ℚ}
    (hk : k ≤ n) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → Fin D → Bool)
    (hExt : IsSomewhereExtractor Ext k ε) :
    (Real.log 2 / 2) * ((n - k : ℕ) : ℝ) / (ε : ℝ) ≤ (D : ℝ) := by
  by_cases hkn : k = n
  · subst hkn
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_div]
    exact Nat.cast_nonneg D
  · have hlt : k < n := lt_of_le_of_ne hk hkn
    let g := n - k
    have hg_pos : 0 < g := Nat.sub_pos_of_lt hlt
    have hg_lt_D : g < D := somewhereExtractor_seed_gt_gap hk hε Ext hExt
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (lt_trans hg_pos hg_lt_D)
    let γ_real : ℝ := (g : ℝ) * Real.log 2 / (D : ℝ)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hγ_pos : 0 < γ_real := by positivity
    have hγ_lt1 : γ_real < 1 := by
      have h1 : (g : ℝ) < (D : ℝ) := by exact_mod_cast hg_lt_D
      have h2 : (g : ℝ) * Real.log 2 < (D : ℝ) * 1 :=
        mul_lt_mul' (le_of_lt h1) real_log_two_lt_one (le_of_lt hlog2_pos) hD_pos
      dsimp only [γ_real]
      rw [div_lt_one hD_pos]
      linarith
    have hrat_bound : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≤ γ_real → (q : ℝ) / 2 ≤ (ε : ℝ) := by
      intro q hq0 hqle
      have hq1 : q < 1 := by exact_mod_cast lt_of_le_of_lt hqle hγ_lt1
      have hq0' : 0 < q := by exact_mod_cast hq0
      have hpow_real : ((1 + (q : ℝ)) ^ D : ℝ) ≤ (2 : ℝ) ^ g := by
        have h1q : 0 ≤ 1 + (q : ℝ) := by linarith
        have hexp1 : 1 + (q : ℝ) ≤ Real.exp (q : ℝ) := by
          linarith [Real.add_one_le_exp (q : ℝ)]
        calc
          (1 + (q : ℝ)) ^ D ≤ (Real.exp (q : ℝ)) ^ D := pow_le_pow_left₀ h1q hexp1 D
          _ = Real.exp ((D : ℝ) * (q : ℝ)) := (Real.exp_nat_mul (q : ℝ) D).symm
          _ ≤ Real.exp ((g : ℝ) * Real.log 2) := by
                apply Real.exp_le_exp.mpr
                have hDq : (D : ℝ) * (q : ℝ) ≤ (D : ℝ) * γ_real :=
                  mul_le_mul_of_nonneg_left hqle (le_of_lt hD_pos)
                simpa [γ_real, mul_div_cancel₀ _ (ne_of_gt hD_pos)] using hDq
          _ = (2 : ℝ) ^ g := by
                rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hpow_q : (1 + q) ^ D ≤ (2 : ℚ) ^ g := by exact_mod_cast hpow_real
      have hε_q : q / 2 ≤ ε := somewhereExtractor_rat_bias_ge hk hq0' hq1 hpow_q Ext hExt
      exact_mod_cast hε_q
    obtain ⟨q₀, hq₀0, hq₀le⟩ := exists_rat_btwn hγ_pos
    have hε_pos : (0 : ℝ) < (ε : ℝ) := by
      have hq0' := hrat_bound q₀ hq₀0 (le_of_lt hq₀le)
      linarith
    by_contra hlt_contra
    push Not at hlt_contra
    have h2ε_lt : 2 * (ε : ℝ) < γ_real := by
      have h1 : (D : ℝ) * (ε : ℝ) < Real.log 2 / 2 * (g : ℝ) :=
        (lt_div_iff₀ hε_pos).mp hlt_contra
      dsimp only [γ_real]
      rw [lt_div_iff₀ hD_pos]
      linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn h2ε_lt
    have hq_pos : 0 < (q : ℝ) := lt_trans (by linarith) hq_lo
    have hq_le_ε : (q : ℝ) / 2 ≤ (ε : ℝ) := hrat_bound q hq_pos (le_of_lt hq_hi)
    linarith

/-- **`Theorem 5` (Repaired, `[AGORS20-E3]`):**
Every `(k, ε, δ)`-probable extractor `Ext : (Fin n → Bool) → Fin D → Bool` with `k ≤ n`,
`0 < δ ≤ 1`, and `ε < 1 / 2` satisfies
`⌈δ * D⌉ ≥ (ln 2 / 2) * (n - k) / ε` (`agors20_theorem5_repaired_probable_extractor_lb`).
When `δ * D ∈ ℕ` this recovers `D ≥ (ln 2 / 2)(n - k)/(ε δ)` verbatim, and whenever `1 ≤ δ * D`
it yields `D ≥ (ln 2 / 4)(n - k)/(ε δ)`. -/
theorem agors20_theorem5_repaired_probable_extractor_lb {n D k : Nat} {ε δ : ℚ}
    (hk : k ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → Fin D → Bool)
    (hExt : IsProbableExtractor Ext k ε δ) :
    (Real.log 2 / 2) * ((n - k : ℕ) : ℝ) / (ε : ℝ) ≤ ((Nat.ceil (δ * (D : ℚ)) : ℕ) : ℝ) := by
  have hMD : Nat.ceil (δ * (D : ℚ)) ≤ D := Nat.ceil_le.mpr (by
    have hDnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    nlinarith)
  have hsome := hExt.restrict_isSomewhereExtractor hδ0 hδ1 hMD
  exact agors20_theorem1_somewhere_extractor_lb hk hε _ hsome

/-- Corollary of repaired `Theorem 5`: whenever `1 ≤ δ * D`, `D ≥ (ln 2 / 4)(n - k)/(ε δ)`. -/
theorem agors20_theorem5_half_unrounded_of_ge_one {n D k : Nat} {ε δ : ℚ}
    (hk : k ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε < 1 / 2) (hε0 : 0 < ε)
    (hge1 : 1 ≤ δ * (D : ℚ))
    (Ext : (Fin n → Bool) → Fin D → Bool)
    (hExt : IsProbableExtractor Ext k ε δ) :
    (Real.log 2 / 4) * ((n - k : ℕ) : ℝ) / ((ε : ℝ) * (δ : ℝ)) ≤ (D : ℝ) := by
  have hceil := agors20_theorem5_repaired_probable_extractor_lb hk hδ0 hδ1 hε Ext hExt
  have hceil_le : ((Nat.ceil (δ * (D : ℚ)) : ℕ) : ℝ) ≤ 2 * (δ : ℝ) * (D : ℝ) := by
    have h1 : (Nat.ceil (δ * (D : ℚ)) : ℚ) < δ * (D : ℚ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (Nat.ceil (δ * (D : ℚ)) : ℚ) ≤ 2 * δ * (D : ℚ) := by linarith
    exact_mod_cast h2
  have hle : (Real.log 2 / 2) * ((n - k : ℕ) : ℝ) / (ε : ℝ) ≤ 2 * (δ : ℝ) * (D : ℝ) :=
    le_trans hceil hceil_le
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  rw [div_le_iff₀ (mul_pos hεR hδR)]
  have hle' := (div_le_iff₀ hεR).mp hle
  linarith

/-! ### Nuclear Disproof No. 1: Refutation of Published Unrounded `Theorem 5` (`[AGORS20-E3]`) -/

/-- Counterexample extractor `(x₀, x₀ ⊕ x₁)` on `n = 2, D = 2`. -/
def counterexThm5Ext (x : Fin 2 → Bool) (i : Fin 2) : Bool :=
  if i = 0 then x 0 else xor (x 0) (x 1)

/-- `counterexThm5Ext` is an unconditional `(1, 1/4, 51/100)`-probable extractor with `D = 2`. -/
theorem counterexThm5Ext_isProbableExtractor :
    IsProbableExtractor counterexThm5Ext 1 (1 / 4) (51 / 100) := by
  intro X hX
  let a := X.p (fun j => if j = 0 then false else false)
  let b := X.p (fun j => if j = 0 then false else true)
  let c := X.p (fun j => if j = 0 then true else false)
  let d := X.p (fun j => if j = 0 then true else true)
  have hall_pts : ∀ x : Fin 2 → Bool,
      x = (fun j => if j = 0 then false else false) ∨
      x = (fun j => if j = 0 then false else true) ∨
      x = (fun j => if j = 0 then true else false) ∨
      x = (fun j => if j = 0 then true else true) := by
    intro x
    cases h0 : x 0 <;> cases h1 : x 1
    · left; funext j; fin_cases j <;> simp [h0, h1]
    · right; left; funext j; fin_cases j <;> simp [h0, h1]
    · right; right; left; funext j; fin_cases j <;> simp [h0, h1]
    · right; right; right; funext j; fin_cases j <;> simp [h0, h1]
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {(fun j => if j = 0 then false else false),
       (fun j => if j = 0 then false else true),
       (fun j => if j = 0 then true else false),
       (fun j => if j = 0 then true else true)} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall_pts x
  have hd1 : (fun j : Fin 2 => if j = 0 then false else false) ∉
      ({(fun j => if j = 0 then false else true),
        (fun j => if j = 0 then true else false),
        (fun j => if j = 0 then true else true)} : Finset (Fin 2 → Bool)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact Bool.false_ne_true (congrFun h 1)
    · exact Bool.false_ne_true (congrFun h 0)
    · exact Bool.false_ne_true (congrFun h 0)
  have hd2 : (fun j : Fin 2 => if j = 0 then false else true) ∉
      ({(fun j => if j = 0 then true else false),
        (fun j => if j = 0 then true else true)} : Finset (Fin 2 → Bool)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact Bool.false_ne_true (congrFun h 0)
    · exact Bool.false_ne_true (congrFun h 0)
  have hd3 : (fun j : Fin 2 => if j = 0 then true else false) ≠
      (fun j : Fin 2 => if j = 0 then true else true) := by
    intro h; exact Bool.false_ne_true (congrFun h 1)
  have hsum : a + b + c + d = 1 := by
    have h1 := X.sum_one
    rw [← h1, huniv, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
    dsimp only [a, b, c, d]; ring
  have ha0 : 0 ≤ a := X.nonneg _
  have hb0 : 0 ≤ b := X.nonneg _
  have hc0 : 0 ≤ c := X.nonneg _
  have hd0 : 0 ≤ d := X.nonneg _
  have ha_le : a ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hb_le : b ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hc_le : c ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have hd_le : d ≤ 1 / 2 := by simpa [HasMinEntropy, HasMaxProb] using hX _
  have htv0 : tvDist (seedOutDist counterexThm5Ext X 0) (unifDist Bool) =
      |(a + b) - (c + d)| / 2 := by
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
    rw [huniv, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
    dsimp only [counterexThm5Ext, sgnBool, a, b, c, d]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring_nf
  have htv1 : tvDist (seedOutDist counterexThm5Ext X 1) (unifDist Bool) =
      |(a + d) - (b + c)| / 2 := by
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
    rw [huniv, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
    dsimp only [counterexThm5Ext, sgnBool, a, b, c, d]
    simp only [Fin.reduceEq, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
      Bool.not_false, Bool.not_true]
    ring_nf
  let u := (a + b) - (c + d)
  let v := (a + d) - (b + c)
  have huv_add : |u + v| ≤ 1 := by
    have heq : u + v = 2 * (a - c) := by dsimp only [u, v]; ring
    have h1 : |a - c| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [heq, abs_mul, show |(2 : ℚ)| = 2 by norm_num]
    linarith
  have huv_sub : |u - v| ≤ 1 := by
    have heq : u - v = 2 * (b - d) := by dsimp only [u, v]; ring
    have h1 : |b - d| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [heq, abs_mul, show |(2 : ℚ)| = 2 by norm_num]
    linarith
  have hsum_abs : |u| + |v| ≤ 1 := by
    rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
    · rw [abs_of_nonpos hu, abs_of_nonpos hv]
      have := (abs_le.mp huv_add).1; linarith
    · rw [abs_of_nonpos hu, abs_of_nonneg hv]
      have := (abs_le.mp huv_sub).1; linarith
    · rw [abs_of_nonneg hu, abs_of_nonpos hv]
      have := (abs_le.mp huv_sub).2; linarith
    · rw [abs_of_nonneg hu, abs_of_nonneg hv]
      have := (abs_le.mp huv_add).2; linarith
  have hmin_tv : tvDist (seedOutDist counterexThm5Ext X 0) (unifDist Bool) ≤ 1 / 4 ∨
      tvDist (seedOutDist counterexThm5Ext X 1) (unifDist Bool) ≤ 1 / 4 := by
    rw [htv0, htv1]
    change |u| / 2 ≤ 1 / 4 ∨ |v| / 2 ≤ 1 / 4
    by_cases h : |u| ≤ 1 / 2
    · left; linarith
    · right; linarith
  let bad := Finset.univ.filter (fun i : Fin 2 =>
    (1 / 4 : ℚ) < tvDist (seedOutDist counterexThm5Ext X i) (unifDist Bool))
  have hbad_le : bad.card ≤ 1 := by
    rcases hmin_tv with h0 | h1
    · have hsub : bad ⊆ {1} := by
        intro i hi
        fin_cases i
        · exfalso
          have hgt : (1 / 4 : ℚ) < tvDist (seedOutDist counterexThm5Ext X 0) (unifDist Bool) :=
            (Finset.mem_filter.mp hi).2
          linarith
        · simp
      exact le_trans (Finset.card_le_card hsub) (by norm_num)
    · have hsub : bad ⊆ {0} := by
        intro i hi
        fin_cases i
        · simp
        · exfalso
          have hgt : (1 / 4 : ℚ) < tvDist (seedOutDist counterexThm5Ext X 1) (unifDist Bool) :=
            (Finset.mem_filter.mp hi).2
          linarith
      exact le_trans (Finset.card_le_card hsub) (by norm_num)
  have hbad_q : (bad.card : ℚ) ≤ 1 := by exact_mod_cast hbad_le
  change (bad.card : ℚ) < (51 / 100 : ℚ) * (2 : ℕ)
  norm_num
  linarith

/-- **Nuclear Disproof No. 1 (`refute_published_theorem5_unrounded`, `[AGORS20-E3]`):**
Published unrounded `Theorem 5` (`D ≥ (ln 2 / 2)(n - k)/(ε δ)`) is FALSE as stated:
`counterexThm5Ext` is an unconditional `(1, 1/4, 51/100)`-probable extractor with `n = 2, D = 2`,
yet `(ln 2 / 2) * (2 - 1) / ((1/4) * (51/100)) = 200 ln 2 / 51 > 2 = D` (since `exp(51/100) < 2`),
whereas the repaired ceiling bound `⌈δ D⌉ = 2 ≥ 2 ln 2` holds cleanly. -/
theorem refute_published_theorem5_unrounded :
    IsProbableExtractor counterexThm5Ext 1 (1 / 4) (51 / 100) ∧
      (2 : ℝ) < (Real.log 2 / 2) * ((2 - 1 : ℕ) : ℝ) / ((1 / 4 : ℝ) * (51 / 100 : ℝ)) ∧
      (Real.log 2 / 2) * ((2 - 1 : ℕ) : ℝ) / (1 / 4 : ℝ) ≤
        ((Nat.ceil ((51 / 100 : ℚ) * (2 : ℕ)) : ℕ) : ℝ) := by
  have hprob := counterexThm5Ext_isProbableExtractor
  have hrep := agors20_theorem5_repaired_probable_extractor_lb
    (by omega) (by norm_num) (by norm_num) (by norm_num) counterexThm5Ext hprob
  have hlog_gt : (51 : ℝ) / 100 < Real.log 2 := by
    have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp51 : Real.exp (51 : ℝ) < (2 : ℝ) ^ 100 := by
      have hpow51 : Real.exp (51 : ℝ) = (Real.exp 1) ^ 51 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow51]
      have hlt : (Real.exp 1) ^ 51 < (3 : ℝ) ^ 51 :=
        pow_lt_pow_left₀ hexp1_lt3 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have h3lt2 : (3 : ℝ) ^ 51 < (2 : ℝ) ^ 100 := by norm_num
      exact lt_trans hlt h3lt2
    have hexp_frac : Real.exp ((51 : ℝ) / 100) < 2 := by
      by_contra hge
      push Not at hge
      have h100 : (2 : ℝ) ^ 100 ≤ (Real.exp ((51 : ℝ) / 100)) ^ 100 :=
        pow_le_pow_left₀ (by norm_num) hge 100
      have hpow_eq : (Real.exp ((51 : ℝ) / 100)) ^ 100 = Real.exp 51 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    rw [← Real.log_exp ((51 : ℝ) / 100)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_frac
  have hlt_pub : (2 : ℝ) < (Real.log 2 / 2) * ((2 - 1 : ℕ) : ℝ) / ((1 / 4 : ℝ) * (51 / 100 : ℝ)) := by
    norm_num
    linarith
  exact ⟨hprob, hlt_pub, by simpa using hrep⟩

end SomewhereAndProbableLowerBounds

end PNP.AGORS20TiltedProductSomewhereExtCore
