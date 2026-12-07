/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.Zuck07DisperserAndFGLSSCore

/-!
# Somewhere-Random Sources, Condenser Composition, and Linear-Degree Dispersers

This module formalizes the condenser and linear-degree disperser core for David Zuckerman's paper
*"Linear Degree Extractors and the Inapproximability of Max Clique and Chromatic Number"*
(*Theory of Computing* 3(6):103–128, 2007, `doi:10.4086/toc.2007.v003a006`; preliminary version in
*STOC 2006*, pp. 681–690, `doi:10.1145/1132516.1132612`).

## Main Contents

1. **Somewhere-Random Sources, Block Sources, and Condenser Composition (`Section 1`):**
   - `IsSomewhereRandomSource` and `IsJointSomewhereRandom`, together with uniform-mixture hitting
     and support-coverage bounds (`sr_source_mix_hits_event`, `sr_source_mix_support_ge`).
   - `IsCondenser C K K' ε` (min-entropy condensation up to total-variation error `ε`),
     `condenser_image_card_ge` / `condenser_to_disperser`, and exact pushforward composition
     (`composeBipartite`, `extractorOutDist_composeBipartite`, `condenser_compose`, and multi-step
     `condenser_compose_iter`).
2. **Probabilistic Existence of Optimal Linear-Degree Dispersers (`Section 2`):**
   - Master finite counting lemma (`exists_disperser_of_counting_bound`): whenever
     `Nat.choose N K * Nat.choose M R * R ^ (K * D) < M ^ (K * D)`, there exists a bipartite graph
     `Γ : Fin N → Fin D → Fin M` mapping every `K`-subset to at least `R + 1` right vertices.
   - `zuck07_exists_linear_degree_disperser`: for every `n ≥ 1`, `1 ≤ k ≤ n`, `1 ≤ M ≤ 2 ^ k * n`,
     and `0 < ε < 1`, there exists a `(2 ^ k, ε)`-disperser of degree `D = ⌈(2 * n + 1) / ε⌉`
     (`O((log N) / ε)`, linear in bit-length `n = log₂ N`).
   - `zuck07_exists_high_error_linear_degree_disperser`: pure integer-arithmetic existence of a
     `(2 ^ k, 1 - 1 / 2 ^ u)`-disperser of degree `D = O(n / u)` (`u * D > 2 * n`), which drives
     `|V| ^ (1 - γ)` Max-Clique and Chromatic-Number amplification without vertex-set blowup.
3. **Explicit Constructive High-Rate Algebraic Disperser over `ZMod p` (`Section 3`):**
   - Explicit point-line affine bipartite map `explicitAffineDisperser p D (x₁, x₂) y = x₁ + x₂ · y`
     on `ZMod p × ZMod p` (`N = p ^ 2`, `M = p`, degree `1 ≤ D ≤ p`), packaged on `Fin` indices as
     `explicitAffineDisperserFin p D`.
   - Exact algebraic point-line incidence variance identity (`affineDisperser_incidence_variance`):
     `∑ x, (degT x - D · |T| / p) ^ 2 = D · |T| · (p - |T|)`.
   - Unconditional explicit high-rate disperser theorem (`zuck07_explicit_high_rate_disperser`):
     `IsDisperser (explicitAffineDisperserFin p D) K ε` whenever `p ^ 2 ≤ ε · K · D`, yielding both
     constant-seed (`D = O(1 / ε)`) dispersers at constant deficiency and explicit rate `> 1 / 2`
     dispersers, plus explicit composition with any finite chain of rate-boosting condensers
     (`zuck07_condenser_chain_to_explicit_disperser`).

## Scope Note

The probabilistic optimal linear-degree disperser theorems (`Section 2`) and the explicit
high-rate finite-field algebraic disperser and condenser-composition framework (`Section 3`) are
proved unconditionally. The single-step explicit constant-factor rate-boosting condenser at
arbitrarily small constant entropy rate `δ > 0` (which in Zuckerman 2007 relies on the
Bourgain–Katz–Tao sum-product theorem over finite fields) is cleanly parameterized via
`CondenserStep` / `CondenserChain` rather than re-formalized here.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Zuck07LinearDegreeCondenserCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.Zuck07DisperserAndFGLSSCore

/-! ## Section 1: Somewhere-Random Sources, Block Sources, and Condenser Composition -/

section SomewhereRandomAndCondensers

/-- A tuple of `t` finite distributions `Y : Fin t → NisanZuckermanExtractorCore.Dist α` is an
`ε`-somewhere-random (`SR`) source if at least one coordinate `Y i` is within total-variation
distance `ε` of `unifDist α`. -/
def IsSomewhereRandomSource {t : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (Y : Fin t → NisanZuckermanExtractorCore.Dist α) (ε : ℚ) : Prop :=
  ∃ i : Fin t, tvDist (Y i) (unifDist α) ≤ ε

/-- A joint distribution `D : NisanZuckermanExtractorCore.Dist (Fin t → α)` is an
`ε`-somewhere-random source if at least one coordinate marginal `mapDist (fun f => f i) D` is
`ε`-close to `unifDist α`. -/
def IsJointSomewhereRandom {t : ℕ} {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (D : NisanZuckermanExtractorCore.Dist (Fin t → α)) (ε : ℚ) : Prop :=
  IsSomewhereRandomSource (fun i => mapDist (fun f : Fin t → α => f i) D) ε

/-- Uniform-index selection from an `ε`-somewhere-random source `Y` gives every Boolean event `E`
probability at least `(probEvent (unifDist α) E - ε) / t`. -/
theorem sr_source_mix_hits_event {t : ℕ} [NeZero t] {α : Type} [Fintype α] [Nonempty α]
    (Y : Fin t → NisanZuckermanExtractorCore.Dist α) {ε : ℚ} (hsr : IsSomewhereRandomSource Y ε)
    (E : α → Bool) :
    (probEvent (unifDist α) E - ε) / (t : ℚ) ≤
      probEvent (mixDist (unifDist (Fin t)) Y) E := by
  obtain ⟨i₀, hi₀⟩ := hsr
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have hadv := abs_probEvent_sub_le_tvDist (Y i₀) (unifDist α) E
  have hYi₀ : probEvent (unifDist α) E - ε ≤ probEvent (Y i₀) E := by
    have h1 : probEvent (unifDist α) E - probEvent (Y i₀) E ≤
        |probEvent (Y i₀) E - probEvent (unifDist α) E| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hmix : probEvent (mixDist (unifDist (Fin t)) Y) E =
      ∑ i : Fin t, (1 / (t : ℚ)) * probEvent (Y i) E := by
    unfold probEvent mixDist unifDist
    simp only [Fintype.card_fin, one_div]
    calc ∑ x : α, (if E x = true then ∑ i : Fin t, (t : ℚ)⁻¹ * (Y i).p x else 0)
        = ∑ x : α, ∑ i : Fin t, (t : ℚ)⁻¹ * (if E x = true then (Y i).p x else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs
            · rfl
            · simp
      _ = ∑ i : Fin t, ∑ x : α, (t : ℚ)⁻¹ * (if E x = true then (Y i).p x else 0) :=
            Finset.sum_comm
      _ = ∑ i : Fin t, (t : ℚ)⁻¹ * ∑ x : α, (if E x = true then (Y i).p x else 0) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hmix]
  have hsingle : (1 / (t : ℚ)) * probEvent (Y i₀) E ≤
      ∑ i : Fin t, (1 / (t : ℚ)) * probEvent (Y i) E := by
    refine Finset.single_le_sum
      (f := fun i : Fin t => (1 / (t : ℚ)) * probEvent (Y i) E)
      (fun i _ => mul_nonneg (by positivity) (probEvent_nonneg (Y i) E))
      (Finset.mem_univ i₀)
  have hstep : (probEvent (unifDist α) E - ε) / (t : ℚ) ≤ (1 / (t : ℚ)) * probEvent (Y i₀) E := by
    rw [div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hYi₀ (by positivity)
  exact le_trans hstep hsingle

/-- The support of the uniform mixture of an `ε`-somewhere-random source on `Fin M` covers at least
`(1 - ε) · M` elements. -/
theorem sr_source_mix_support_ge {t M : ℕ} [NeZero t] [NeZero M]
    (Y : Fin t → NisanZuckermanExtractorCore.Dist (Fin M)) {ε : ℚ}
    (hsr : IsSomewhereRandomSource Y ε) :
    (1 - ε) * (M : ℚ) ≤ ((distSupport (mixDist (unifDist (Fin t)) Y)).card : ℚ) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  let S := distSupport (mixDist (unifDist (Fin t)) Y)
  let E : Fin M → Bool := fun y => decide (y ∉ S)
  have hmix0 : probEvent (mixDist (unifDist (Fin t)) Y) E = 0 := by
    unfold probEvent
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · have hnot : y ∉ S := by simpa [E] using hy
      rw [mem_distSupport] at hnot
      exact le_antisymm (not_lt.mp hnot) ((mixDist (unifDist (Fin t)) Y).nonneg y)
    · rfl
  have hhit := sr_source_mix_hits_event Y hsr E
  rw [hmix0] at hhit
  have hprob_le : probEvent (unifDist (Fin M)) E ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_right hhit (le_of_lt htpos)
    have hsimp : (probEvent (unifDist (Fin M)) E - ε) / (t : ℚ) * (t : ℚ) =
        probEvent (unifDist (Fin M)) E - ε := by field_simp
    linarith
  have hprobUnif : probEvent (unifDist (Fin M)) E = ((M : ℚ) - (S.card : ℚ)) / (M : ℚ) := by
    unfold probEvent unifDist
    have hfilt : (Finset.univ.filter fun y : Fin M => E y = true) = Finset.univ \ S := by
      ext y; simp [E]
    have hcard : (Finset.univ \ S).card + S.card = M := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rwa [Finset.card_univ, Fintype.card_fin] at h1
    calc ∑ y : Fin M, (if E y = true then ((Fintype.card (Fin M) : ℚ))⁻¹ else 0)
        = ∑ _y ∈ Finset.univ.filter (fun y : Fin M => E y = true), (1 : ℚ) / (M : ℚ) := by
            rw [← Finset.sum_filter, Fintype.card_fin]; simp [one_div]
      _ = ((Finset.univ \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℚ) - (S.card : ℚ)) / (M : ℚ) := by
            have hq : ((Finset.univ \ S).card : ℚ) + (S.card : ℚ) = (M : ℚ) := by
              exact_mod_cast hcard
            have hsub : ((Finset.univ \ S).card : ℚ) = (M : ℚ) - (S.card : ℚ) := by linarith
            rw [hsub]; ring
  rw [hprobUnif] at hprob_le
  have hmul := mul_le_mul_of_nonneg_right hprob_le (le_of_lt hMpos)
  have hcancel : ((M : ℚ) - (S.card : ℚ)) / (M : ℚ) * (M : ℚ) = (M : ℚ) - (S.card : ℚ) := by
    field_simp
  linarith

/-- A bipartite map `C : Fin N → Fin D → Fin M` is a `(K, K', ε)`-condenser if every source
`X : Dist (Fin N)` with maximum point mass `≤ 1 / K` is mapped by `extractorOutDist C X` within
total-variation distance `ε` of some distribution `Z : Dist (Fin M)` with maximum point mass
`≤ 1 / K'`. -/
def IsCondenser {N D M : ℕ} [NeZero D] (C : Fin N → Fin D → Fin M)
    (K K' : ℕ) (ε : ℚ) : Prop :=
  ∀ X : NisanZuckermanExtractorCore.Dist (Fin N), HasMaxProb X (1 / (K : ℚ)) →
    ∃ Z : NisanZuckermanExtractorCore.Dist (Fin M),
      HasMaxProb Z (1 / (K' : ℚ)) ∧ tvDist (extractorOutDist C X) Z ≤ ε

/-- Any `(K, K', ε)`-condenser maps every left subset `S` of size `≥ K` to a right neighborhood of
cardinality at least `(1 - ε) · K'`. -/
theorem condenser_image_card_ge {N D M : ℕ} [NeZero D] {C : Fin N → Fin D → Fin M}
    {K K' : ℕ} {ε : ℚ} (hK : 1 ≤ K) (hK' : 1 ≤ K') (hcond : IsCondenser C K K' ε)
    (S : Finset (Fin N)) (hS : K ≤ S.card) :
    (1 - ε) * (K' : ℚ) ≤ ((disperserImage C S).card : ℚ) := by
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hS)
  have hK'pos : (0 : ℚ) < (K' : ℚ) := by exact_mod_cast hK'
  let X := unifOnFinset S hne
  obtain ⟨Z, hZmax, htv⟩ := hcond X (unifOnFinset_hasMaxProb S hne hK hS)
  let E : Fin M → Bool := fun y => decide (y ∈ disperserImage C S)
  have hprobOut : probEvent (extractorOutDist C X) E = 1 := by
    have hsupp : distSupport (extractorOutDist C X) = disperserImage C S := by
      rw [distSupport_extractorOutDist, distSupport_unifOnFinset]
    unfold probEvent
    calc ∑ y : Fin M, (if E y = true then (extractorOutDist C X).p y else 0)
        = ∑ y ∈ disperserImage C S, (extractorOutDist C X).p y := by
            rw [← Finset.sum_filter]
            congr 1; ext y; simp [E]
      _ = ∑ y ∈ distSupport (extractorOutDist C X), (extractorOutDist C X).p y := by rw [hsupp]
      _ = 1 := sum_distSupport _
  have hprobZ : probEvent Z E ≤ ((disperserImage C S).card : ℚ) * (1 / (K' : ℚ)) := by
    unfold probEvent
    calc ∑ y : Fin M, (if E y = true then Z.p y else 0)
        = ∑ y ∈ disperserImage C S, Z.p y := by
            rw [← Finset.sum_filter]
            congr 1; ext y; simp [E]
      _ ≤ ∑ _y ∈ disperserImage C S, (1 / (K' : ℚ)) := Finset.sum_le_sum fun y _ => hZmax y
      _ = ((disperserImage C S).card : ℚ) * (1 / (K' : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hadv := abs_probEvent_sub_le_tvDist (extractorOutDist C X) Z E
  rw [hprobOut] at hadv
  have hle : 1 - probEvent Z E ≤ ε := le_trans (le_abs_self _) (le_trans hadv htv)
  have hstep : 1 - ε ≤ ((disperserImage C S).card : ℚ) * (1 / (K' : ℚ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hK'pos)
  have hcancel : ((disperserImage C S).card : ℚ) * (1 / (K' : ℚ)) * (K' : ℚ) =
      ((disperserImage C S).card : ℚ) := by field_simp
  linarith

/-- Any lossless `(K, M, ε)`-condenser (outputting full min-entropy `M`) is automatically a
`(K, ε)`-disperser. -/
theorem condenser_to_disperser {N D M : ℕ} [NeZero D] {C : Fin N → Fin D → Fin M}
    {K : ℕ} {ε : ℚ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hcond : IsCondenser C K M ε) :
    IsDisperser C K ε :=
  fun S hS => condenser_image_card_ge hK hM hcond S hS

/-- Bipartite composition `C₂ ∘ C₁ : Fin N₀ → Fin (D₁ * D₂) → Fin N₂` using independent seeds
`(d₁, d₂) ∈ Fin D₁ × Fin D₂` encoded via `finProdFinEquiv`. -/
def composeBipartite {N₀ D₁ N₁ D₂ N₂ : ℕ}
    (C₁ : Fin N₀ → Fin D₁ → Fin N₁) (C₂ : Fin N₁ → Fin D₂ → Fin N₂) :
    Fin N₀ → Fin (D₁ * D₂) → Fin N₂ :=
  fun x d =>
    let p := finProdFinEquiv.symm d
    C₂ (C₁ x p.1) p.2

/-- Total-variation contraction of `extractorOutDist`: applying a bipartite map with a fresh
uniform seed never increases total-variation distance between input sources. -/
theorem tvDist_extractorOutDist_le {N D M : ℕ} [NeZero D] (C : Fin N → Fin D → Fin M)
    (X₁ X₂ : NisanZuckermanExtractorCore.Dist (Fin N)) :
    tvDist (extractorOutDist C X₁) (extractorOutDist C X₂) ≤ tvDist X₁ X₂ := by
  unfold extractorOutDist
  calc tvDist (mapDist (fun p : Fin N × Fin D => C p.1 p.2) (prodDist X₁ (unifDist (Fin D))))
          (mapDist (fun p : Fin N × Fin D => C p.1 p.2) (prodDist X₂ (unifDist (Fin D))))
      ≤ tvDist (prodDist X₁ (unifDist (Fin D))) (prodDist X₂ (unifDist (Fin D))) :=
          tvDist_mapDist_le _ _ _
    _ ≤ tvDist X₁ X₂ + tvDist (unifDist (Fin D)) (unifDist (Fin D)) :=
          tvDist_prodDist_le _ _ _ _
    _ = tvDist X₁ X₂ := by
          have h0 : tvDist (unifDist (Fin D)) (unifDist (Fin D)) = 0 :=
            (tvDist_eq_zero_iff _ _).mpr rfl
          linarith

/-- Exact pushforward identity for `composeBipartite`: running `composeBipartite C₁ C₂` on a source
`X` with a uniform seed in `Fin (D₁ * D₂)` produces the exact same distribution as running `C₂` on
`extractorOutDist C₁ X`. -/
theorem extractorOutDist_composeBipartite {N₀ D₁ N₁ D₂ N₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (C₁ : Fin N₀ → Fin D₁ → Fin N₁) (C₂ : Fin N₁ → Fin D₂ → Fin N₂)
    (X : NisanZuckermanExtractorCore.Dist (Fin N₀)) :
    extractorOutDist (composeBipartite C₁ C₂) X =
      extractorOutDist C₂ (extractorOutDist C₁ X) := by
  ext z
  have hD₁ : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D₁)
  have hD₂ : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D₂)
  rw [extractorOutDist_apply, extractorOutDist_apply]
  have hLHS :
      (∑ p : Fin N₀ × Fin (D₁ * D₂),
          if composeBipartite C₁ C₂ p.1 p.2 = z then X.p p.1 * (1 / ((D₁ * D₂ : ℕ) : ℚ)) else 0) =
      ∑ x : Fin N₀, ∑ d₁ : Fin D₁, ∑ d₂ : Fin D₂,
          if C₂ (C₁ x d₁) d₂ = z then X.p x * (1 / (D₁ : ℚ)) * (1 / (D₂ : ℚ)) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun d => ?_
    simp only [composeBipartite, Nat.cast_mul]
    split_ifs
    · field_simp
    · rfl
  have hRHS :
      (∑ q : Fin N₁ × Fin D₂,
          if C₂ q.1 q.2 = z then (extractorOutDist C₁ X).p q.1 * (1 / (D₂ : ℚ)) else 0) =
      ∑ x : Fin N₀, ∑ d₁ : Fin D₁, ∑ d₂ : Fin D₂,
          if C₂ (C₁ x d₁) d₂ = z then X.p x * (1 / (D₁ : ℚ)) * (1 / (D₂ : ℚ)) else 0 := by
    rw [Fintype.sum_prod_type]
    calc ∑ y : Fin N₁, ∑ d₂ : Fin D₂,
            (if C₂ y d₂ = z then (extractorOutDist C₁ X).p y * (1 / (D₂ : ℚ)) else 0)
        = ∑ y : Fin N₁, ∑ d₂ : Fin D₂,
            ∑ p : Fin N₀ × Fin D₁,
              (if C₂ y d₂ = z then
                (if C₁ p.1 p.2 = y then X.p p.1 * (1 / (D₁ : ℚ)) else 0) * (1 / (D₂ : ℚ))
              else 0) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [extractorOutDist_apply, Finset.sum_mul]
            split_ifs
            · rfl
            · simp
      _ = ∑ y : Fin N₁, ∑ p : Fin N₀ × Fin D₁, ∑ d₂ : Fin D₂,
            (if C₂ y d₂ = z then
              (if C₁ p.1 p.2 = y then X.p p.1 * (1 / (D₁ : ℚ)) else 0) * (1 / (D₂ : ℚ))
            else 0) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ p : Fin N₀ × Fin D₁, ∑ y : Fin N₁, ∑ d₂ : Fin D₂,
            (if C₂ y d₂ = z then
              (if C₁ p.1 p.2 = y then X.p p.1 * (1 / (D₁ : ℚ)) else 0) * (1 / (D₂ : ℚ))
            else 0) := Finset.sum_comm
      _ = ∑ p : Fin N₀ × Fin D₁, ∑ d₂ : Fin D₂,
            (if C₂ (C₁ p.1 p.2) d₂ = z then X.p p.1 * (1 / (D₁ : ℚ)) * (1 / (D₂ : ℚ)) else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (C₁ p.1 p.2)]
            · refine Finset.sum_congr rfl fun d₂ _ => by simp
            · intro y _ hy
              refine Finset.sum_eq_zero fun d₂ _ => ?_
              have hne : C₁ p.1 p.2 ≠ y := Ne.symm hy
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ x : Fin N₀, ∑ d₁ : Fin D₁, ∑ d₂ : Fin D₂,
            (if C₂ (C₁ x d₁) d₂ = z then X.p x * (1 / (D₁ : ℚ)) * (1 / (D₂ : ℚ)) else 0) :=
            Fintype.sum_prod_type _
  rw [hLHS, hRHS]

/-- **Elementary Condenser Composition (`condenser_compose`):** composing a `(K₀, K₁, ε₁)`-condenser
`C₁` of degree `D₁` with a `(K₁, K₂, ε₂)`-condenser `C₂` of degree `D₂` yields a
`(K₀, K₂, ε₁ + ε₂)`-condenser `composeBipartite C₁ C₂` of degree `D₁ * D₂`. -/
theorem condenser_compose {N₀ D₁ N₁ D₂ N₂ K₀ K₁ K₂ : ℕ} [NeZero D₁] [NeZero D₂]
    {C₁ : Fin N₀ → Fin D₁ → Fin N₁} {C₂ : Fin N₁ → Fin D₂ → Fin N₂} {ε₁ ε₂ : ℚ}
    (h₁ : IsCondenser C₁ K₀ K₁ ε₁) (h₂ : IsCondenser C₂ K₁ K₂ ε₂) :
    IsCondenser (composeBipartite C₁ C₂) K₀ K₂ (ε₁ + ε₂) := by
  intro X hX
  obtain ⟨Z₁, hZ₁, htv₁⟩ := h₁ X hX
  obtain ⟨Z₂, hZ₂, htv₂⟩ := h₂ Z₁ hZ₁
  refine ⟨Z₂, hZ₂, ?_⟩
  rw [extractorOutDist_composeBipartite]
  calc tvDist (extractorOutDist C₂ (extractorOutDist C₁ X)) Z₂
      ≤ tvDist (extractorOutDist C₂ (extractorOutDist C₁ X)) (extractorOutDist C₂ Z₁) +
          tvDist (extractorOutDist C₂ Z₁) Z₂ := tvDist_triangle _ _ _
    _ ≤ tvDist (extractorOutDist C₁ X) Z₁ + ε₂ :=
          add_le_add (tvDist_extractorOutDist_le C₂ _ _) htv₂
    _ ≤ ε₁ + ε₂ := by linarith

/-- Inductive sequence of composable bipartite condensers from domain size `N₀` to `N_out`,
tracking total degree `deg`, total error `err`, and min-entropy condensation `K₀ → K_out`. -/
inductive CondenserChain : (N₀ N_out K₀ K_out D : ℕ) → ℚ → Type where
  | nil (N K : ℕ) : CondenserChain N N K K 1 0
  | cons {N₀ D₁ N₁ K₀ K₁ : ℕ} {ε₁ : ℚ} (hD₁ : 1 ≤ D₁)
      (C₁ : Fin N₀ → Fin D₁ → Fin N₁)
      (hC₁ : @IsCondenser N₀ D₁ N₁ ⟨Nat.ne_of_gt hD₁⟩ C₁ K₀ K₁ ε₁)
      {N_out K_out D₂ : ℕ} {ε₂ : ℚ}
      (rest : CondenserChain N₁ N_out K₁ K_out D₂ ε₂) :
      CondenserChain N₀ N_out K₀ K_out (D₁ * D₂) (ε₁ + ε₂)

/-- Every `CondenserChain` has positive total degree (`1 ≤ D`). -/
theorem CondenserChain.deg_pos {N₀ N_out K₀ K_out D : ℕ} {ε : ℚ}
    (ch : CondenserChain N₀ N_out K₀ K_out D ε) : 1 ≤ D := by
  induction ch with
  | nil _ _ => exact le_rfl
  | cons hD₁ _ _ _ ih => exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- Evaluate a `CondenserChain` into a single bipartite map `Fin N₀ → Fin D → Fin N_out`. -/
def CondenserChain.eval {N₀ N_out K₀ K_out D : ℕ} {ε : ℚ} :
    CondenserChain N₀ N_out K₀ K_out D ε → (Fin N₀ → Fin D → Fin N_out)
  | .nil _ _ => fun x _ => x
  | .cons _ C₁ _ rest => composeBipartite C₁ rest.eval

/-- **Iterative Condenser Composition (`condenser_compose_iter`):** evaluating any
`CondenserChain N₀ N_out K₀ K_out D ε` yields a `(K₀, K_out, ε)`-condenser of degree `D`. -/
theorem condenser_compose_iter {N₀ N_out K₀ K_out D : ℕ} {ε : ℚ}
    (ch : CondenserChain N₀ N_out K₀ K_out D ε) :
    @IsCondenser N₀ D N_out ⟨Nat.ne_of_gt ch.deg_pos⟩ ch.eval K₀ K_out ε := by
  induction ch with
  | nil N K =>
      intro X hX
      refine ⟨X, hX, ?_⟩
      have heq : @extractorOutDist N 1 N ⟨by decide⟩ (fun x _ => x) X = X := by
        ext x
        rw [extractorOutDist_apply]
        rw [Fintype.sum_prod_type]
        simp
      change tvDist (@extractorOutDist N 1 N ⟨by decide⟩ (fun x _ => x) X) X ≤ 0
      rw [heq, (tvDist_eq_zero_iff X X).mpr rfl]
  | cons hD₁ C₁ hC₁ rest ih =>
      have : NeZero _ := ⟨Nat.ne_of_gt hD₁⟩
      have : NeZero _ := ⟨Nat.ne_of_gt rest.deg_pos⟩
      exact condenser_compose hC₁ ih

/-- Uniform-step `t`-round rate-boosting composition: composing `t` condensers each of degree
`D_step` and error `ε_step` produces a single condenser of degree `D_step ^ t` and error
`t * ε_step`. -/
theorem condenser_uniform_step_iter (t D_step : ℕ) (hD : 1 ≤ D_step) (ε_step : ℚ)
    (N K : ℕ → ℕ)
    (C : ∀ i : Fin t, Fin (N i.1) → Fin D_step → Fin (N (i.1 + 1)))
    (hC : ∀ i : Fin t,
      @IsCondenser (N i.1) D_step (N (i.1 + 1)) ⟨Nat.ne_of_gt hD⟩ (C i) (K i.1) (K (i.1 + 1))
        ε_step) :
    ∃ Γ : Fin (N 0) → Fin (D_step ^ t) → Fin (N t),
      @IsCondenser (N 0) (D_step ^ t) (N t) ⟨Nat.ne_of_gt (Nat.one_le_pow t D_step hD)⟩
        Γ (K 0) (K t) ((t : ℚ) * ε_step) := by
  induction t generalizing N K with
  | zero =>
      refine ⟨fun x _ => x, fun X hX => ⟨X, hX, ?_⟩⟩
      have heq : @extractorOutDist (N 0) (D_step ^ 0) (N 0)
          ⟨Nat.ne_of_gt (Nat.one_le_pow 0 D_step hD)⟩ (fun x _ => x) X = X := by
        ext x
        rw [extractorOutDist_apply, Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, pow_zero, one_smul, Nat.cast_one, div_one, mul_one]
      rw [heq, (tvDist_eq_zero_iff X X).mpr rfl]
      simp
  | succ t ih =>
      obtain ⟨Γrest, hΓrest⟩ := ih (fun j => N (j + 1)) (fun j => K (j + 1))
        (fun i => C i.succ) (fun i => hC i.succ)
      have : NeZero D_step := ⟨Nat.ne_of_gt hD⟩
      have : NeZero (D_step ^ t) := ⟨Nat.ne_of_gt (Nat.one_le_pow t D_step hD)⟩
      have hcomp := condenser_compose (hC ⟨0, Nat.succ_pos t⟩) hΓrest
      have hpow : D_step * D_step ^ t = D_step ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have herr : ε_step + (t : ℚ) * ε_step = ((t + 1 : ℕ) : ℚ) * ε_step := by
        push_cast; ring
      refine ⟨fun x d => composeBipartite (C ⟨0, Nat.succ_pos t⟩) Γrest x (finCongr hpow.symm d),
        ?_⟩
      intro X hX
      obtain ⟨Z, hZ, htv⟩ := hcomp X hX
      refine ⟨Z, hZ, ?_⟩
      have hdist :
          @extractorOutDist (N 0) (D_step ^ (t + 1)) (N (t + 1))
            ⟨Nat.ne_of_gt (Nat.one_le_pow (t + 1) D_step hD)⟩
            (fun x d => composeBipartite (C ⟨0, Nat.succ_pos t⟩) Γrest x (finCongr hpow.symm d)) X =
          @extractorOutDist (N 0) (D_step * D_step ^ t) (N (t + 1))
            ⟨Nat.ne_of_gt (Nat.mul_pos hD (Nat.one_le_pow t D_step hD))⟩
            (composeBipartite (C ⟨0, Nat.succ_pos t⟩) Γrest) X := by
        ext y
        rw [extractorOutDist_apply, extractorOutDist_apply, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Fintype.sum_equiv (finCongr hpow.symm) _ _ fun d => ?_
        simp [hpow]
      rw [hdist, ← herr]
      exact htv

end SomewhereRandomAndCondensers

/-! ## Section 2: Probabilistic Existence of Optimal Linear-Degree Dispersers -/

section ProbabilisticDispersers

private theorem nat_choose_le_pow (N K : ℕ) : Nat.choose N K ≤ N ^ K := by
  have h1 : Nat.choose N K * Nat.factorial K ≤ N ^ K := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N K
  have hf : 1 ≤ Nat.factorial K := Nat.factorial_pos K
  calc Nat.choose N K = Nat.choose N K * 1 := (Nat.mul_one _).symm
    _ ≤ Nat.choose N K * Nat.factorial K := Nat.mul_le_mul_left _ hf
    _ ≤ N ^ K := h1

private theorem nat_choose_le_two_pow (M R : ℕ) : Nat.choose M R ≤ 2 ^ M := by
  by_cases hRM : R ≤ M
  · have hmem : R ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hRM)
    calc Nat.choose M R
        ≤ ∑ i ∈ Finset.range (M + 1), Nat.choose M i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ M := Nat.sum_range_choose M
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hRM)]
    exact Nat.zero_le _

/-- **Master Finite Counting Lemma (`exists_disperser_of_counting_bound`):**
Whenever `Nat.choose N K * Nat.choose M R * R ^ (K * D) < M ^ (K * D)` (with `1 ≤ M`, `1 ≤ K ≤ N`,
`R < M`), there exists a bipartite graph `Γ : Fin N → Fin D → Fin M` such that every left subset
`S ⊆ Fin N` of size `|S| ≥ K` has right neighborhood cardinality at least `R + 1`. -/
theorem exists_disperser_of_counting_bound {N D M K R : ℕ} (hM : 1 ≤ M)
    (hKN : K ≤ N) (hRM : R < M)
    (hcount : Nat.choose N K * Nat.choose M R * R ^ (K * D) < M ^ (K * D)) :
    ∃ Γ : Fin N → Fin D → Fin M,
      ∀ S : Finset (Fin N), K ≤ S.card → R + 1 ≤ (disperserImage Γ S).card := by
  classical
  let badPair (S : Finset (Fin N)) (T : Finset (Fin M)) : Finset (Fin N → Fin D → Fin M) :=
    Finset.univ.filter fun Γ => ∀ x ∈ S, ∀ d : Fin D, Γ x d ∈ T
  let leftK : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard K
  let rightR : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard R
  let badAll : Finset (Fin N → Fin D → Fin M) :=
    (leftK ×ˢ rightR).biUnion fun p => badPair p.1 p.2
  have hbadPair_card : ∀ S ∈ leftK, ∀ T ∈ rightR,
      (badPair S T).card = R ^ (K * D) * M ^ ((N - K) * D) := by
    intro S hS T hT
    have hScard : S.card = K := (Finset.mem_powersetCard.mp hS).2
    have hTcard : T.card = R := (Finset.mem_powersetCard.mp hT).2
    let target (x : Fin N) : Finset (Fin D → Fin M) :=
      if x ∈ S then Fintype.piFinset (fun _ : Fin D => T) else Finset.univ
    have hbi : badPair S T = Fintype.piFinset target := by
      ext Γ
      simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        target]
      constructor
      · intro h x
        by_cases hx : x ∈ S
        · simp [hx, Fintype.mem_piFinset, h x hx]
        · simp [hx]
      · intro h x hx d
        have h1 := h x
        simp only [hx, ↓reduceIte, Fintype.mem_piFinset] at h1
        exact h1 d
    rw [hbi, Fintype.card_piFinset]
    have hsplit : (∏ x : Fin N, (target x).card) =
        (∏ x ∈ S, (target x).card) * (∏ x ∈ Finset.univ \ S, (target x).card) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1; ext x; simp [em (x ∈ S)]
    rw [hsplit]
    have h1 : (∏ x ∈ S, (target x).card) = R ^ (K * D) := by
      calc (∏ x ∈ S, (target x).card)
          = ∏ _x ∈ S, R ^ D := by
              refine Finset.prod_congr rfl fun x hx => ?_
              simp [target, hx, Fintype.card_piFinset, hTcard]
        _ = (R ^ D) ^ S.card := Finset.prod_const _
        _ = R ^ (K * D) := by rw [hScard, ← Nat.pow_mul, Nat.mul_comm]
    have h2 : (∏ x ∈ Finset.univ \ S, (target x).card) = M ^ ((N - K) * D) := by
      have hsc : (Finset.univ \ S).card = N - K := by
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, Fintype.card_fin, hScard] at hc
        omega
      calc (∏ x ∈ Finset.univ \ S, (target x).card)
          = ∏ _x ∈ Finset.univ \ S, M ^ D := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
              simp [target, hnot, Fintype.card_pi, Finset.prod_const]
        _ = (M ^ D) ^ (Finset.univ \ S).card := Finset.prod_const _
        _ = M ^ ((N - K) * D) := by rw [hsc, ← Nat.pow_mul, Nat.mul_comm]
    rw [h1, h2]
  have hbadAll_le : badAll.card ≤
      Nat.choose N K * Nat.choose M R * R ^ (K * D) * M ^ ((N - K) * D) := by
    calc badAll.card
        ≤ ∑ p ∈ leftK ×ˢ rightR, (badPair p.1 p.2).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ leftK ×ˢ rightR, R ^ (K * D) * M ^ ((N - K) * D) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            exact hbadPair_card p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      _ = (leftK ×ˢ rightR).card * (R ^ (K * D) * M ^ ((N - K) * D)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose N K * Nat.choose M R * R ^ (K * D) * M ^ ((N - K) * D) := by
            rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
            ring
  have hMpow_pos : 0 < M ^ ((N - K) * D) := Nat.pow_pos hM
  have hbadAll_lt : badAll.card < Fintype.card (Fin N → Fin D → Fin M) := by
    have hlt : badAll.card < M ^ (K * D) * M ^ ((N - K) * D) :=
      lt_of_le_of_lt hbadAll_le (Nat.mul_lt_mul_of_pos_right hcount hMpow_pos)
    have hpow : M ^ (K * D) * M ^ ((N - K) * D) = Fintype.card (Fin N → Fin D → Fin M) := by
      rw [← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le hKN]
      simp [Fintype.card_pi, Finset.prod_const, ← Nat.pow_mul, Nat.mul_comm]
    rwa [hpow] at hlt
  have hdiff_pos : 0 < (Finset.univ \ badAll).card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ badAll)
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨Γ, hΓ⟩ := Finset.card_pos.mp hdiff_pos
  have hnotbad : Γ ∉ badAll := (Finset.mem_sdiff.mp hΓ).2
  refine ⟨Γ, fun S hS => ?_⟩
  by_contra hlt
  have hle : (disperserImage Γ S).card ≤ R := by omega
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hS
  have himg_le : (disperserImage Γ S').card ≤ R :=
    le_trans (Finset.card_le_card (disperserImage_mono Γ hS'sub)) hle
  have hcomp_ge : R - (disperserImage Γ S').card ≤ (Finset.univ \ disperserImage Γ S').card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (disperserImage Γ S'))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcomp_ge
  let T : Finset (Fin M) := disperserImage Γ S' ∪ U
  have hTsub : disperserImage Γ S' ⊆ T := Finset.subset_union_left
  have hdisj : Disjoint (disperserImage Γ S') U :=
    Finset.disjoint_of_subset_right hUsub Finset.disjoint_sdiff
  have hTcardR : T.card = R := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  have hmem : Γ ∈ badAll := by
    refine Finset.mem_biUnion.mpr ⟨(S', T), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcardR⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx d => ?_⟩
      exact hTsub (mem_disperserImage.mpr ⟨x, hx, d, rfl⟩)
  exact hnotbad hmem

/-- **Probabilistic Existence of Optimal Linear-Degree Dispersers
(`zuck07_exists_linear_degree_disperser`):**
For every `n ≥ 1`, `1 ≤ k ≤ n`, `1 ≤ M ≤ 2 ^ k * n`, `0 < ε < 1`, and degree `D : ℕ` satisfying
`(2 * n + 1 : ℝ) ≤ (ε : ℝ) * (D : ℝ)` (i.e., `D = O((log N) / ε)` linear in bit-length `n`),
there exists a `(2 ^ k, ε)`-disperser `Γ : Fin (2 ^ n) → Fin D → Fin M`. -/
theorem zuck07_exists_linear_degree_disperser {n k M D : ℕ} {ε : ℚ}
    (hn : 1 ≤ n) (hkn : k ≤ n) (hM : 1 ≤ M) (hMle : M ≤ 2 ^ k * n)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hD : (2 * (n : ℝ) + 1) ≤ (ε : ℝ) * (D : ℝ)) :
    ∃ Γ : Fin (2 ^ n) → Fin D → Fin M, IsDisperser Γ (2 ^ k) ε := by
  set N := 2 ^ n
  set K := 2 ^ k
  have hK : 1 ≤ K := Nat.one_le_two_pow
  have hKN : K ≤ N := Nat.pow_le_pow_right (by decide) hkn
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hε0R : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  have hε1R : (ε : ℝ) < 1 := by exact_mod_cast hε1
  -- Set `R = ⌈(1 - ε) * M⌉ - 1` (computed directly in `ℕ` as the floor below `(1 - ε) * M`).
  set tR : ℝ := (1 - (ε : ℝ)) * (M : ℝ)
  have htR_pos : 0 < tR := mul_pos (by linarith) hMposR
  have htR_lt_M : tR < (M : ℝ) := by
    have : (1 - (ε : ℝ)) * (M : ℝ) < 1 * (M : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hMposR
    linarith
  set cM : ℕ := Nat.ceil tR
  have hcM_pos : 1 ≤ cM := by
    have hgt : 0 < cM := Nat.ceil_pos.mpr htR_pos
    omega
  set R : ℕ := cM - 1
  have hR_lt_tR : (R : ℝ) < tR := by
    have hlt : R < cM := by omega
    have := Nat.lt_ceil.mp hlt
    exact this
  have hR_le_tR : (R : ℝ) ≤ (1 - (ε : ℝ)) * (M : ℝ) := le_of_lt hR_lt_tR
  have hR_lt_M : R < M := by
    have hRltR : (R : ℝ) < (M : ℝ) := lt_trans hR_lt_tR htR_lt_M
    exact_mod_cast hRltR
  have hR1_ge : (1 - ε) * (M : ℚ) ≤ ((R + 1 : ℕ) : ℚ) := by
    have hc : tR ≤ (cM : ℝ) := Nat.le_ceil tR
    have hceq : cM = R + 1 := by omega
    rw [hceq] at hc
    have hq : (((1 - ε) * (M : ℚ) : ℚ) : ℝ) ≤ ((((R + 1 : ℕ) : ℚ)) : ℝ) := by
      simpa [tR] using hc
    exact_mod_cast hq
  -- Verify the strict counting inequality over `ℝ`, then cast back to `ℕ`.
  have hcount : Nat.choose N K * Nat.choose M R * R ^ (K * D) < M ^ (K * D) := by
    have h1 : (Nat.choose N K : ℝ) ≤ (2 : ℝ) ^ (K * n) := by
      have hc : Nat.choose N K ≤ N ^ K := nat_choose_le_pow N K
      have hpow : N ^ K = 2 ^ (K * n) := by
        dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm]
      rw [hpow] at hc
      exact_mod_cast hc
    have h2 : (Nat.choose M R : ℝ) ≤ (2 : ℝ) ^ (K * n) := by
      have hc : Nat.choose M R ≤ 2 ^ M := nat_choose_le_two_pow M R
      have hm : 2 ^ M ≤ 2 ^ (K * n) := Nat.pow_le_pow_right (by decide) hMle
      exact_mod_cast le_trans hc hm
    have htwo_lt_exp : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have htwo_pow_lt : (2 : ℝ) ^ (2 * (K * n)) < Real.exp ((2 * (K * n) : ℕ) : ℝ) := by
      have hpos : 0 < 2 * (K * n) := by
        have hKn : 0 < K * n := Nat.mul_pos hK hn
        omega
      calc (2 : ℝ) ^ (2 * (K * n))
          < (Real.exp 1) ^ (2 * (K * n)) :=
              pow_lt_pow_left₀ htwo_lt_exp (by positivity) (Nat.ne_of_gt hpos)
        _ = Real.exp ((2 * (K * n) : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((2 * (K * n) : ℕ) : ℝ) := by ring_nf
    have hRratio : ((R : ℝ) / (M : ℝ)) ≤ Real.exp (-(ε : ℝ)) := by
      calc (R : ℝ) / (M : ℝ)
          ≤ 1 - (ε : ℝ) := by
              rw [div_le_iff₀ hMposR]; exact hR_le_tR
        _ = -(ε : ℝ) + 1 := by ring
        _ ≤ Real.exp (-(ε : ℝ)) := Real.add_one_le_exp (-(ε : ℝ))
    have hRpow : ((R : ℝ) / (M : ℝ)) ^ (K * D) ≤ Real.exp (-((ε : ℝ) * ((K * D : ℕ) : ℝ))) := by
      calc ((R : ℝ) / (M : ℝ)) ^ (K * D)
          ≤ (Real.exp (-(ε : ℝ))) ^ (K * D) := pow_le_pow_left₀ (by positivity) hRratio _
        _ = Real.exp (((K * D : ℕ) : ℝ) * (-(ε : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((ε : ℝ) * ((K * D : ℕ) : ℝ))) := by ring_nf
    have hexp_le : (2 * (K * n) : ℕ) - (ε : ℝ) * ((K * D : ℕ) : ℝ) ≤ 0 := by
      have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hmul := mul_le_mul_of_nonneg_left hD hKnonneg
      push_cast
      linarith
    have hprod_lt_one :
        (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) * ((R : ℝ) / (M : ℝ)) ^ (K * D) < 1 := by
      have hprod12 : (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) ≤ (2 : ℝ) ^ (2 * (K * n)) := by
        calc (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ)
            ≤ (2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (K * n) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (K * n + K * n) := (pow_add _ _ _).symm
          _ = (2 : ℝ) ^ (2 * (K * n)) := by ring_nf
      have hprod_lt_exp :
          (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) < Real.exp ((2 * (K * n) : ℕ) : ℝ) :=
        lt_of_le_of_lt hprod12 htwo_pow_lt
      have hRpow_nonneg : 0 ≤ ((R : ℝ) / (M : ℝ)) ^ (K * D) := by positivity
      have hexp_pos : 0 < Real.exp (-((ε : ℝ) * ((K * D : ℕ) : ℝ))) := Real.exp_pos _
      calc (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) * ((R : ℝ) / (M : ℝ)) ^ (K * D)
          ≤ (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) *
              Real.exp (-((ε : ℝ) * ((K * D : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hRpow (by positivity)
        _ < Real.exp ((2 * (K * n) : ℕ) : ℝ) * Real.exp (-((ε : ℝ) * ((K * D : ℕ) : ℝ))) :=
              mul_lt_mul_of_pos_right hprod_lt_exp hexp_pos
        _ = Real.exp (((2 * (K * n) : ℕ) : ℝ) + -((ε : ℝ) * ((K * D : ℕ) : ℝ))) :=
              (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ (K * D) := pow_pos hMposR _
    have hmul := mul_lt_mul_of_pos_right hprod_lt_one hMpow_pos
    have hcancel :
        (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) * ((R : ℝ) / (M : ℝ)) ^ (K * D) *
          (M : ℝ) ^ (K * D) =
        (Nat.choose N K : ℝ) * (Nat.choose M R : ℝ) * (R : ℝ) ^ (K * D) := by
      rw [div_pow]
      have hne : (M : ℝ) ^ (K * D) ≠ 0 := ne_of_gt hMpow_pos
      field_simp
    rw [hcancel, one_mul] at hmul
    exact_mod_cast hmul
  obtain ⟨Γ, hΓ⟩ := exists_disperser_of_counting_bound hM hKN hR_lt_M hcount
  refine ⟨Γ, fun S hS => ?_⟩
  have h1 : ((R + 1 : ℕ) : ℚ) ≤ ((disperserImage Γ S).card : ℚ) := by
    exact_mod_cast hΓ S hS
  exact le_trans hR1_ge h1

/-- **Probabilistic Existence of High-Error Linear-Degree Dispersers
(`zuck07_exists_high_error_linear_degree_disperser`):**
Pure integer-arithmetic existence theorem: for every `n ≥ 1`, `1 ≤ k ≤ n`, `1 ≤ M ≤ 2 ^ k * n`,
`1 ≤ u`, and degree `D : ℕ` satisfying `2 * n < u * D` (so `D = (2 * n) / u + 1 = O((log N) / u)`),
there exists a `(2 ^ k, 1 - 1 / 2 ^ u)`-disperser `Γ : Fin (2 ^ n) → Fin D → Fin M` hitting at
least `M / 2 ^ u` right vertices from every `2 ^ k`-subset. -/
theorem zuck07_exists_high_error_linear_degree_disperser {n k M D u : ℕ}
    (hkn : k ≤ n) (hM : 1 ≤ M) (hMle : M ≤ 2 ^ k * n)
    (huD : 2 * n < u * D) :
    ∃ Γ : Fin (2 ^ n) → Fin D → Fin M,
      IsDisperser Γ (2 ^ k) (1 - (1 : ℚ) / (2 : ℚ) ^ u) := by
  set N := 2 ^ n
  set K := 2 ^ k
  have hK : 1 ≤ K := Nat.one_le_two_pow
  have hKN : K ≤ N := Nat.pow_le_pow_right (by decide) hkn
  have h2u_pos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  -- Choose `R = (M + 2 ^ u - 1) / 2 ^ u - 1 = (M - 1) / 2 ^ u`, so `R * 2 ^ u < M ≤ (R + 1) * 2 ^ u`.
  set R : ℕ := (M - 1) / 2 ^ u
  have hR_mul_lt : R * 2 ^ u < M := by
    have h1 : R * 2 ^ u ≤ M - 1 := by
      simpa [R, Nat.mul_comm] using Nat.mul_div_le (M - 1) (2 ^ u)
    omega
  have hM_le_R1 : M ≤ (R + 1) * 2 ^ u := by
    have h1 : M - 1 < (R + 1) * 2 ^ u := by
      have hdiv := Nat.lt_mul_div_succ (M - 1) (by omega : 0 < 2 ^ u)
      simpa [R, Nat.mul_comm] using hdiv
    omega
  have hR_lt_M : R < M := by
    have hle : R ≤ R * 2 ^ u := Nat.le_mul_of_pos_right R h2u_pos
    omega
  have hcount : Nat.choose N K * Nat.choose M R * R ^ (K * D) < M ^ (K * D) := by
    have h1 : Nat.choose N K ≤ 2 ^ (K * n) := by
      have hc := nat_choose_le_pow N K
      have hpow : N ^ K = 2 ^ (K * n) := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm]
      rwa [hpow] at hc
    have h2 : Nat.choose M R ≤ 2 ^ (K * n) :=
      le_trans (nat_choose_le_two_pow M R) (Nat.pow_le_pow_right (by decide) hMle)
    have h3 : (R * 2 ^ u) ^ (K * D) ≤ M ^ (K * D) :=
      Nat.pow_le_pow_left (le_of_lt hR_mul_lt) (K * D)
    have h4 : 2 ^ (K * n) * 2 ^ (K * n) < (2 ^ u) ^ (K * D) := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
      refine Nat.pow_lt_pow_right (by decide) ?_
      have hKn : K * n + K * n = K * (2 * n) := by ring
      have huKD : u * (K * D) = K * (u * D) := by ring
      rw [hKn, huKD]
      exact Nat.mul_lt_mul_of_pos_left huD hK
    rcases Nat.eq_zero_or_pos R with hR0 | hRpos
    · have hKD_pos : 1 ≤ K * D := by
        have hDpos : 1 ≤ D := by
          by_contra hD0
          have : D = 0 := by omega
          simp [this] at huD
        exact Nat.mul_pos hK hDpos
      rw [hR0, Nat.zero_pow (by omega : 0 < K * D), Nat.mul_zero]
      exact Nat.pow_pos hM
    · have hRpow_pos : 0 < R ^ (K * D) := Nat.pow_pos hRpos
      calc Nat.choose N K * Nat.choose M R * R ^ (K * D)
          ≤ 2 ^ (K * n) * 2 ^ (K * n) * R ^ (K * D) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ < (2 ^ u) ^ (K * D) * R ^ (K * D) := Nat.mul_lt_mul_of_pos_right h4 hRpow_pos
        _ = (R * 2 ^ u) ^ (K * D) := by rw [← Nat.mul_pow, Nat.mul_comm]
        _ ≤ M ^ (K * D) := h3
  obtain ⟨Γ, hΓ⟩ := exists_disperser_of_counting_bound hM hKN hR_lt_M hcount
  refine ⟨Γ, fun S hS => ?_⟩
  have h1 : R + 1 ≤ (disperserImage Γ S).card := hΓ S hS
  have h2u_posQ : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
  have hMleQ : (M : ℚ) ≤ ((R + 1 : ℕ) : ℚ) * (2 : ℚ) ^ u := by exact_mod_cast hM_le_R1
  have hR1Q : ((R + 1 : ℕ) : ℚ) ≤ ((disperserImage Γ S).card : ℚ) := by exact_mod_cast h1
  have hstep : (1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u)) * (M : ℚ) ≤ ((R + 1 : ℕ) : ℚ) := by
    have hsimp : (1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u)) * (M : ℚ) = (M : ℚ) / (2 : ℚ) ^ u := by
      ring
    rw [hsimp, div_le_iff₀ h2u_posQ]
    exact hMleQ
  exact le_trans hstep hR1Q

end ProbabilisticDispersers

/-! ## Section 3: Explicit Constructive High-Rate Algebraic Disperser over `ZMod p` -/

section ExplicitAlgebraicDisperser

/-- Explicit finite-field affine bipartite graph `Γ((x₁, x₂), y) = x₁ + x₂ · y` over `ZMod p`
with degree `D` (`1 ≤ D ≤ p`). -/
def explicitAffineDisperser (p D : ℕ) (x : ZMod p × ZMod p) (y : Fin D) : ZMod p :=
  x.1 + x.2 * (y.1 : ZMod p)

/-- Equivalence between `Fin p` and `ZMod p` for `p > 0`. -/
def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p :=
  ZMod.finEquiv p

/-- `Fin`-indexed version of `explicitAffineDisperser`: left vertex set `Fin (p * p)`, degree `D`,
right vertex set `Fin p`. -/
def explicitAffineDisperserFin (p D : ℕ) [NeZero p] : Fin (p * p) → Fin D → Fin p :=
  fun x d =>
    let pair := finProdFinEquiv.symm x
    (ZMod.finEquiv p).symm
      (explicitAffineDisperser p D (ZMod.finEquiv p pair.1, ZMod.finEquiv p pair.2) d)

private theorem natCast_zmod_inj_of_lt {p D : ℕ} [Fact p.Prime] (hDp : D ≤ p)
    {y₁ y₂ : Fin D} (h : (y₁.1 : ZMod p) = (y₂.1 : ZMod p)) : y₁ = y₂ := by
  have h1 : y₁.1 < p := lt_of_lt_of_le y₁.2 hDp
  have h2 : y₂.1 < p := lt_of_lt_of_le y₂.2 hDp
  have hv1 : ((y₁.1 : ZMod p)).val = y₁.1 := ZMod.val_natCast_of_lt h1
  have hv2 : ((y₂.1 : ZMod p)).val = y₂.1 := ZMod.val_natCast_of_lt h2
  apply Fin.ext
  rw [← hv1, ← hv2, h]

/-- Number of points `x ∈ ZMod p × ZMod p` lying on the affine line `x₁ + x₂ · y = z` is `p`. -/
theorem affineLine_card (p : ℕ) [Fact p.Prime] (y z : ZMod p) :
    (Finset.univ.filter fun x : ZMod p × ZMod p => x.1 + x.2 * y = z).card = p := by
  let f : ZMod p → ZMod p × ZMod p := fun b => (z - b * y, b)
  have hfinj : Function.Injective f := fun b₁ b₂ h => congrArg Prod.snd h
  have heq : (Finset.univ.filter fun x : ZMod p × ZMod p => x.1 + x.2 * y = z) =
      Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨b, ?_, rfl⟩
      rw [← h]; ring
    · rintro ⟨b', ha, rfl⟩
      rw [← ha]; ring
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, ZMod.card]

/-- Two affine lines `x₁ + x₂ · y₁ = z₁` and `x₁ + x₂ · y₂ = z₂` with distinct slopes `y₁ ≠ y₂`
over the prime field `ZMod p` intersect in a unique point. -/
theorem affineLine_inter_card_ne (p : ℕ) [Fact p.Prime] {y₁ y₂ : ZMod p} (hne : y₁ ≠ y₂)
    (z₁ z₂ : ZMod p) :
    (Finset.univ.filter fun x : ZMod p × ZMod p =>
      x.1 + x.2 * y₁ = z₁ ∧ x.1 + x.2 * y₂ = z₂).card = 1 := by
  have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  let b₀ : ZMod p := (z₁ - z₂) * (y₁ - y₂)⁻¹
  let a₀ : ZMod p := z₁ - b₀ * y₁
  have heq : (Finset.univ.filter fun x : ZMod p × ZMod p =>
      x.1 + x.2 * y₁ = z₁ ∧ x.1 + x.2 * y₂ = z₂) = {(a₀, b₀)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hb_mul : b * (y₁ - y₂) = z₁ - z₂ := by
        calc b * (y₁ - y₂) = (a + b * y₁) - (a + b * y₂) := by ring
          _ = z₁ - z₂ := by rw [h1, h2]
      have hb : b = b₀ := by
        dsimp only [b₀]
        rw [← hb_mul, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
      have ha : a = a₀ := by
        dsimp only [a₀]
        rw [← hb, ← h1]; ring
      exact ⟨ha, hb⟩
    · rintro ⟨rfl, rfl⟩
      constructor
      · dsimp only [a₀]; ring
      · dsimp only [a₀, b₀]
        have hcalc : z₁ - (z₁ - z₂) * (y₁ - y₂)⁻¹ * y₁ + (z₁ - z₂) * (y₁ - y₂)⁻¹ * y₂ =
            z₁ - (z₁ - z₂) * ((y₁ - y₂)⁻¹ * (y₁ - y₂)) := by ring
        rw [hcalc, inv_mul_cancel₀ hsub, mul_one]; ring
  rw [heq, Finset.card_singleton]

/-- Number of lines `(y, z) ∈ Fin D × T` incident to `x ∈ ZMod p × ZMod p`. -/
def affineIncDeg (p D : ℕ) (T : Finset (ZMod p)) (x : ZMod p × ZMod p) : ℚ :=
  ((Finset.univ.filter fun y : Fin D => explicitAffineDisperser p D x y ∈ T).card : ℚ)

/-- **Exact Point-Line Incidence Variance Identity (`affineDisperser_incidence_variance`):**
For any prime `p`, degree `D ≤ p`, and subset `T ⊆ ZMod p`,
`∑ x : ZMod p × ZMod p, (affineIncDeg p D T x - D · |T| / p) ^ 2 = D · |T| · (p - |T|)`. -/
theorem affineDisperser_incidence_variance (p D : ℕ) [Fact p.Prime] (hDp : D ≤ p)
    (T : Finset (ZMod p)) :
    ∑ x : ZMod p × ZMod p,
        (affineIncDeg p D T x - (D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 =
      (D : ℚ) * (T.card : ℚ) * ((p : ℚ) - (T.card : ℚ)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  -- Express `affineIncDeg` as a double indicator sum over `(y, z) ∈ Fin D × T`.
  have hdeg_sum : ∀ x : ZMod p × ZMod p,
      affineIncDeg p D T x =
        ∑ y : Fin D, ∑ z ∈ T, if explicitAffineDisperser p D x y = z then (1 : ℚ) else 0 := by
    intro x
    unfold affineIncDeg
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : explicitAffineDisperser p D x y ∈ T
    · simp only [hy, ↓reduceIte, Nat.cast_one]
      rw [Finset.sum_eq_single (explicitAffineDisperser p D x y)]
      · simp
      · intro z _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hy hnot
    · simp only [hy, ↓reduceIte, Nat.cast_zero]
      symm
      refine Finset.sum_eq_zero fun z hz => ?_
      have hne : explicitAffineDisperser p D x y ≠ z := fun h => hy (h ▸ hz)
      simp [hne]
  -- First moment: `∑ x, affineIncDeg x = D * |T| * p`.
  have hM1 : ∑ x : ZMod p × ZMod p, affineIncDeg p D T x = (D : ℚ) * (T.card : ℚ) * (p : ℚ) := by
    simp_rw [hdeg_sum]
    rw [Finset.sum_comm]
    calc ∑ y : Fin D, ∑ x : ZMod p × ZMod p, ∑ z ∈ T,
            (if explicitAffineDisperser p D x y = z then (1 : ℚ) else 0)
        = ∑ y : Fin D, ∑ z ∈ T, ∑ x : ZMod p × ZMod p,
            (if explicitAffineDisperser p D x y = z then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ _y : Fin D, ∑ _z ∈ T, (p : ℚ) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
            have hc := affineLine_card p (y.1 : ZMod p) z
            have h1 : (∑ x : ZMod p × ZMod p,
                if explicitAffineDisperser p D x y = z then (1 : ℚ) else 0) =
                ((Finset.univ.filter fun x : ZMod p × ZMod p =>
                  x.1 + x.2 * (y.1 : ZMod p) = z).card : ℚ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              unfold explicitAffineDisperser
              split_ifs <;> simp
            rw [h1, hc]
      _ = (D : ℚ) * (T.card : ℚ) * (p : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Second moment: `∑ x, (affineIncDeg x)^2 = D * |T| * p + D * (D - 1) * |T|^2`.
  have hM2 : ∑ x : ZMod p × ZMod p, (affineIncDeg p D T x) ^ 2 =
      (D : ℚ) * (T.card : ℚ) * (p : ℚ) + (D : ℚ) * ((D : ℚ) - 1) * (T.card : ℚ) ^ 2 := by
    have hexp : ∀ x : ZMod p × ZMod p,
        (affineIncDeg p D T x) ^ 2 =
          ∑ y₁ : Fin D, ∑ y₂ : Fin D, ∑ z₁ ∈ T, ∑ z₂ ∈ T,
            if explicitAffineDisperser p D x y₁ = z₁ ∧ explicitAffineDisperser p D x y₂ = z₂
            then (1 : ℚ) else 0 := by
      intro x
      rw [sq, hdeg_sum x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ y₁ : Fin D, ∑ x : ZMod p × ZMod p, ∑ y₂ : Fin D, ∑ z₁ ∈ T, ∑ z₂ ∈ T,
            (if explicitAffineDisperser p D x y₁ = z₁ ∧ explicitAffineDisperser p D x y₂ = z₂
             then (1 : ℚ) else 0)
        = ∑ y₁ : Fin D, ∑ y₂ : Fin D, ∑ z₁ ∈ T, ∑ z₂ ∈ T, ∑ x : ZMod p × ZMod p,
            (if explicitAffineDisperser p D x y₁ = z₁ ∧ explicitAffineDisperser p D x y₂ = z₂
             then (1 : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
      _ = ∑ y₁ : Fin D, ∑ y₂ : Fin D,
            if y₁ = y₂ then (T.card : ℚ) * (p : ℚ) else (T.card : ℚ) ^ 2 := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            by_cases hy : y₁ = y₂
            · subst hy
              simp only [↓reduceIte]
              calc ∑ z₁ ∈ T, ∑ z₂ ∈ T, ∑ x : ZMod p × ZMod p,
                      (if explicitAffineDisperser p D x y₁ = z₁ ∧
                          explicitAffineDisperser p D x y₁ = z₂ then (1 : ℚ) else 0)
                  = ∑ z₁ ∈ T, ∑ x : ZMod p × ZMod p,
                      (if explicitAffineDisperser p D x y₁ = z₁ then (1 : ℚ) else 0) := by
                      refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
                      rw [Finset.sum_eq_single z₁]
                      · refine Finset.sum_congr rfl fun x _ => by simp
                      · intro z₂ _ hne
                        refine Finset.sum_eq_zero fun x _ => ?_
                        split_ifs with h
                        · exact absurd (h.1.symm.trans h.2) (Ne.symm hne)
                        · rfl
                      · intro hnot; exact absurd hz₁ hnot
                _ = ∑ _z₁ ∈ T, (p : ℚ) := by
                      refine Finset.sum_congr rfl fun z₁ _ => ?_
                      have hc := affineLine_card p (y₁.1 : ZMod p) z₁
                      have h1 : (∑ x : ZMod p × ZMod p,
                          if explicitAffineDisperser p D x y₁ = z₁ then (1 : ℚ) else 0) =
                          ((Finset.univ.filter fun x : ZMod p × ZMod p =>
                            x.1 + x.2 * (y₁.1 : ZMod p) = z₁).card : ℚ) := by
                        rw [Finset.card_filter, Nat.cast_sum]
                        refine Finset.sum_congr rfl fun x _ => ?_
                        unfold explicitAffineDisperser
                        split_ifs <;> simp
                      rw [h1, hc]
                _ = (T.card : ℚ) * (p : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
            · simp only [hy, ↓reduceIte]
              have hcast_ne : (y₁.1 : ZMod p) ≠ (y₂.1 : ZMod p) :=
                fun h => hy (natCast_zmod_inj_of_lt hDp h)
              calc ∑ z₁ ∈ T, ∑ z₂ ∈ T, ∑ x : ZMod p × ZMod p,
                      (if explicitAffineDisperser p D x y₁ = z₁ ∧
                          explicitAffineDisperser p D x y₂ = z₂ then (1 : ℚ) else 0)
                  = ∑ _z₁ ∈ T, ∑ _z₂ ∈ T, (1 : ℚ) := by
                      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
                      have hc := affineLine_inter_card_ne p hcast_ne z₁ z₂
                      have h1 : (∑ x : ZMod p × ZMod p,
                          if explicitAffineDisperser p D x y₁ = z₁ ∧
                             explicitAffineDisperser p D x y₂ = z₂ then (1 : ℚ) else 0) =
                          ((Finset.univ.filter fun x : ZMod p × ZMod p =>
                            x.1 + x.2 * (y₁.1 : ZMod p) = z₁ ∧
                            x.1 + x.2 * (y₂.1 : ZMod p) = z₂).card : ℚ) := by
                        rw [Finset.card_filter, Nat.cast_sum]
                        refine Finset.sum_congr rfl fun x _ => ?_
                        unfold explicitAffineDisperser
                        split_ifs <;> simp
                      rw [h1, hc]; norm_num
                _ = (T.card : ℚ) ^ 2 := by
                      simp [Finset.sum_const, nsmul_eq_mul, sq]
      _ = (D : ℚ) * (T.card : ℚ) * (p : ℚ) + (D : ℚ) * ((D : ℚ) - 1) * (T.card : ℚ) ^ 2 := by
            have hinner : ∀ y₁ : Fin D,
                (∑ y₂ : Fin D, if y₁ = y₂ then (T.card : ℚ) * (p : ℚ) else (T.card : ℚ) ^ 2) =
                  (T.card : ℚ) * (p : ℚ) + ((D : ℚ) - 1) * (T.card : ℚ) ^ 2 := by
              intro y₁
              have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin D))
                (fun y₂ : Fin D => if y₁ = y₂ then (T.card : ℚ) * (p : ℚ) else (T.card : ℚ) ^ 2)
                (Finset.mem_univ y₁)
              rw [← hsplit]
              simp only [↓reduceIte]
              have herase :
                  (∑ y₂ ∈ Finset.univ.erase y₁,
                    if y₁ = y₂ then (T.card : ℚ) * (p : ℚ) else (T.card : ℚ) ^ 2) =
                  ((Finset.univ.erase y₁).card : ℚ) * (T.card : ℚ) ^ 2 := by
                calc (∑ y₂ ∈ Finset.univ.erase y₁,
                        if y₁ = y₂ then (T.card : ℚ) * (p : ℚ) else (T.card : ℚ) ^ 2)
                    = ∑ _y₂ ∈ Finset.univ.erase y₁, (T.card : ℚ) ^ 2 := by
                        refine Finset.sum_congr rfl fun y₂ hy₂ => ?_
                        have hne : y₁ ≠ y₂ := Ne.symm (Finset.ne_of_mem_erase hy₂)
                        simp [hne]
                  _ = ((Finset.univ.erase y₁).card : ℚ) * (T.card : ℚ) ^ 2 := by
                        rw [Finset.sum_const, nsmul_eq_mul]
              rw [herase, Finset.card_erase_of_mem (Finset.mem_univ y₁), Finset.card_univ,
                Fintype.card_fin]
              have hDpos : 1 ≤ D := Nat.pos_of_ne_zero (Fin.pos y₁).ne'
              rw [Nat.cast_sub hDpos, Nat.cast_one]
            simp_rw [hinner]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  -- Expand `∑ (deg - μ)^2 = ∑ deg^2 - 2 μ ∑ deg + p^2 μ^2`.
  set μ : ℚ := (D : ℚ) * (T.card : ℚ) / (p : ℚ)
  have hcardP : (Fintype.card (ZMod p × ZMod p) : ℚ) = (p : ℚ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  calc ∑ x : ZMod p × ZMod p, (affineIncDeg p D T x - μ) ^ 2
      = ∑ x : ZMod p × ZMod p, ((affineIncDeg p D T x) ^ 2 - 2 * μ * affineIncDeg p D T x + μ ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (∑ x : ZMod p × ZMod p, (affineIncDeg p D T x) ^ 2) -
          2 * μ * (∑ x : ZMod p × ZMod p, affineIncDeg p D T x) +
          (Fintype.card (ZMod p × ZMod p) : ℚ) * μ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (D : ℚ) * (T.card : ℚ) * ((p : ℚ) - (T.card : ℚ)) := by
          rw [hM2, hM1, hcardP]
          dsimp only [μ]
          field_simp
          ring

/-- **Explicit Constructive High-Rate Algebraic Disperser
(`zuck07_explicit_high_rate_disperser`):**
For every prime `p`, degree `1 ≤ D ≤ p`, min-entropy threshold `K ≥ 1`, and error `ε : ℚ` with
`p ^ 2 ≤ ε · K · D`, the explicit affine map `explicitAffineDisperserFin p D` is a
`(K, ε)`-disperser on `Fin (p * p) → Fin D → Fin p`. -/
theorem zuck07_explicit_high_rate_disperser (p D K : ℕ) [Fact p.Prime] {ε : ℚ}
    (hD : 1 ≤ D) (hDp : D ≤ p) (hK : 1 ≤ K)
    (hbound : (p : ℚ) ^ 2 ≤ ε * (K : ℚ) * (D : ℚ)) :
    IsDisperser (explicitAffineDisperserFin p D) K ε := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  intro S hS
  -- Map `S ⊆ Fin (p * p)` bijectively to `S_z ⊆ ZMod p × ZMod p` and `img` to `ZMod p`.
  let toZ : Fin (p * p) ≃ ZMod p × ZMod p :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (ZMod.finEquiv p) (ZMod.finEquiv p))
  let Sz : Finset (ZMod p × ZMod p) := S.map toZ.toEmbedding
  let imgZ : Finset (ZMod p) := (disperserImage (explicitAffineDisperserFin p D) S).map
    (ZMod.finEquiv p).toEmbedding
  let T : Finset (ZMod p) := Finset.univ \ imgZ
  have hSz_card : Sz.card = S.card := Finset.card_map _
  have himgZ_card : imgZ.card = (disperserImage (explicitAffineDisperserFin p D) S).card :=
    Finset.card_map _
  -- Every point `x ∈ Sz` has `affineIncDeg p D T x = 0` because `T` is disjoint from `imgZ`.
  have hzero : ∀ x ∈ Sz, affineIncDeg p D T x = 0 := by
    intro x hx
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hx
    unfold affineIncDeg
    suffices h : (Finset.univ.filter fun y : Fin D => explicitAffineDisperser p D (toZ u) y ∈ T) = ∅ by
      simp [h]
    rw [Finset.filter_eq_empty_iff]
    intro y _ hyT
    have hnot : explicitAffineDisperser p D (toZ u) y ∉ imgZ := (Finset.mem_sdiff.mp hyT).2
    apply hnot
    refine Finset.mem_map.mpr ⟨explicitAffineDisperserFin p D u y,
      mem_disperserImage.mpr ⟨u, huS, y, rfl⟩, ?_⟩
    simp [explicitAffineDisperserFin, toZ]
  -- Apply the exact variance identity restricted to `Sz`.
  have hvar := affineDisperser_incidence_variance p D hDp T
  have hlow : (Sz.card : ℚ) * ((D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 ≤
      (D : ℚ) * (T.card : ℚ) * ((p : ℚ) - (T.card : ℚ)) := by
    rw [← hvar]
    calc (Sz.card : ℚ) * ((D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2
        = ∑ _x ∈ Sz, (0 - (D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ x ∈ Sz, (affineIncDeg p D T x - (D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 := by
            refine Finset.sum_congr rfl fun x hx => by rw [hzero x hx]
      _ ≤ ∑ x : ZMod p × ZMod p,
            (affineIncDeg p D T x - (D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hT_le : (T.card : ℚ) ≤ ε * (p : ℚ) := by
    rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
    · rw [hT0, Nat.cast_zero]
      have hε_nonneg : 0 ≤ ε := by
        have hpos : (0 : ℚ) < (K : ℚ) * (D : ℚ) := mul_pos hK_pos hD_pos
        nlinarith [sq_nonneg (p : ℚ)]
      exact mul_nonneg hε_nonneg (le_of_lt hp_pos)
    · have hTposQ : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast hTpos
      have hK_le_Sz : (K : ℚ) ≤ (Sz.card : ℚ) := by
        rw [hSz_card]; exact_mod_cast hS
      have h1 : (K : ℚ) * ((D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 ≤
          (D : ℚ) * (T.card : ℚ) * (p : ℚ) := by
        have hsub : (D : ℚ) * (T.card : ℚ) * ((p : ℚ) - (T.card : ℚ)) ≤
            (D : ℚ) * (T.card : ℚ) * (p : ℚ) := by
          have : 0 ≤ (D : ℚ) * (T.card : ℚ) * (T.card : ℚ) := by positivity
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hK_le_Sz (sq_nonneg _)) (le_trans hlow hsub)
      -- Multiply by `p^2` and cancel `D * |T| > 0`.
      have h2 : (K : ℚ) * (D : ℚ) * (T.card : ℚ) ≤ (p : ℚ) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (p : ℚ))
        have hl : (K : ℚ) * ((D : ℚ) * (T.card : ℚ) / (p : ℚ)) ^ 2 * (p : ℚ) ^ 2 =
            ((D : ℚ) * (T.card : ℚ)) * ((K : ℚ) * (D : ℚ) * (T.card : ℚ)) := by
          field_simp
        have hr : (D : ℚ) * (T.card : ℚ) * (p : ℚ) * (p : ℚ) ^ 2 =
            ((D : ℚ) * (T.card : ℚ)) * (p : ℚ) ^ 3 := by ring
        rw [hl, hr] at hmul
        exact le_of_mul_le_mul_left hmul (mul_pos hD_pos hTposQ)
      have h3 : (K : ℚ) * (D : ℚ) * (T.card : ℚ) ≤ (K : ℚ) * (D : ℚ) * (ε * (p : ℚ)) := by
        have hp3 : (p : ℚ) ^ 3 ≤ ε * (K : ℚ) * (D : ℚ) * (p : ℚ) := by
          calc (p : ℚ) ^ 3 = (p : ℚ) ^ 2 * (p : ℚ) := by ring
            _ ≤ ε * (K : ℚ) * (D : ℚ) * (p : ℚ) :=
                mul_le_mul_of_nonneg_right hbound (le_of_lt hp_pos)
        linarith
      exact le_of_mul_le_mul_left h3 (mul_pos hK_pos hD_pos)
  have hT_add : T.card + imgZ.card = p := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ imgZ)
    rwa [Finset.card_univ, ZMod.card] at h1
  have hT_addQ : (T.card : ℚ) + ((disperserImage (explicitAffineDisperserFin p D) S).card : ℚ) =
      (p : ℚ) := by
    rw [← himgZ_card]; exact_mod_cast hT_add
  linarith

/-- **Explicit Constant-Seed Disperser at Constant Deficiency:** for any prime `p`, deficiency
`C ≥ 1`, and inverse error `q ≥ 1` with `C * q ≤ p`, `explicitAffineDisperserFin p (C * q)` is an
explicit `(p ^ 2 / C, 1 / q)`-disperser of constant degree `D = C * q = O(1 / ε)`. -/
theorem zuck07_explicit_const_seed_disperser (p C q : ℕ) [Fact p.Prime]
    (hC : 1 ≤ C) (hq : 1 ≤ q) (hCq : C * q ≤ p) (hdiv : C ∣ p * p) :
    IsDisperser (explicitAffineDisperserFin p (C * q)) (p * p / C) ((1 : ℚ) / (q : ℚ)) := by
  have hK : 1 ≤ p * p / C := by
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hle : C ≤ p * p := by
      have h1 : C ≤ C * q := Nat.le_mul_of_pos_right C hq
      have h2 : p ≤ p * p := Nat.le_mul_of_pos_right p hp
      exact le_trans (le_trans h1 hCq) h2
    exact Nat.div_pos hle hC
  refine zuck07_explicit_high_rate_disperser p (C * q) (p * p / C)
    (Nat.mul_pos hC hq) hCq hK ?_
  have hmul : (p * p / C) * C = p * p := Nat.div_mul_cancel hdiv
  have hmulQ : ((p * p / C : ℕ) : ℚ) * (C : ℚ) = (p : ℚ) ^ 2 := by
    have : (((p * p / C) * C : ℕ) : ℚ) = ((p * p : ℕ) : ℚ) := by exact_mod_cast hmul
    push_cast at this
    linarith [sq (p : ℚ)]
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  calc (p : ℚ) ^ 2 = ((p * p / C : ℕ) : ℚ) * (C : ℚ) := hmulQ.symm
    _ = (1 : ℚ) / (q : ℚ) * ((p * p / C : ℕ) : ℚ) * ((C * q : ℕ) : ℚ) := by
        push_cast; field_simp
    _ ≤ (1 : ℚ) / (q : ℚ) * ((p * p / C : ℕ) : ℚ) * ((C * q : ℕ) : ℚ) := le_rfl

/-- **Explicit High-Rate (`k > (1 / 2) n`) Disperser (`zuck07_explicit_half_plus_gamma_disperser`):**
taking full degree `D = p` on `ZMod p × ZMod p` (`N = p ^ 2`, `M = p`), any `K ≥ p * q`
(min-entropy strictly above `(1 / 2) log₂ N`) hits at least `(1 - 1 / q) · p` outputs. -/
theorem zuck07_explicit_half_plus_gamma_disperser (p q : ℕ) [Fact p.Prime] (hq : 1 ≤ q) :
    IsDisperser (explicitAffineDisperserFin p p) (p * q) ((1 : ℚ) / (q : ℚ)) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine zuck07_explicit_high_rate_disperser p p (p * q) hp le_rfl (Nat.mul_pos hp hq) ?_
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have heq : (p : ℚ) ^ 2 = (1 : ℚ) / (q : ℚ) * ((p * q : ℕ) : ℚ) * (p : ℚ) := by
    push_cast; field_simp
  exact le_of_eq heq

/-- **Condenser Chain + Explicit Algebraic Disperser Composition
(`zuck07_condenser_chain_to_explicit_disperser`):**
Composing any `CondenserChain` condensing `(N₀, K₀)` into `(p * p, K_high)` with error `ε_c < 1`
and degree `D_c` with the explicit high-rate algebraic disperser `explicitAffineDisperserFin p D_a`
(whenever `p ^ 2 ≤ ε_a · ((1 - ε_c) · K_high) · D_a`) produces a single `(K₀, ε_a)`-disperser of
degree `D_c * D_a`. -/
theorem zuck07_condenser_chain_to_explicit_disperser {N₀ K₀ K_high D_c p D_a : ℕ}
    [Fact p.Prime] {ε_c ε_a : ℚ}
    (hK₀ : 1 ≤ K₀) (hK_high : 1 ≤ K_high) (hDa : 1 ≤ D_a) (hDap : D_a ≤ p)
    (hεc : ε_c < 1)
    (hbound : (p : ℚ) ^ 2 ≤ ε_a * ((1 - ε_c) * (K_high : ℚ)) * (D_a : ℚ))
    (ch : CondenserChain N₀ (p * p) K₀ K_high D_c ε_c) :
    IsDisperser (composeBipartite ch.eval (explicitAffineDisperserFin p D_a)) K₀ ε_a := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero D_c := ⟨Nat.ne_of_gt ch.deg_pos⟩
  have : NeZero D_a := ⟨Nat.ne_of_gt hDa⟩
  have hcond := condenser_compose_iter ch
  intro S hS
  set U : Finset (Fin (p * p)) := disperserImage ch.eval S
  have hU_ge : (1 - ε_c) * (K_high : ℚ) ≤ (U.card : ℚ) :=
    condenser_image_card_ge hK₀ hK_high hcond S hS
  have hU_posQ : (0 : ℚ) < (U.card : ℚ) := by
    have h1 : (0 : ℚ) < (1 - ε_c) * (K_high : ℚ) := mul_pos (by linarith) (by exact_mod_cast hK_high)
    linarith
  have hU_pos : 1 ≤ U.card := by
    have hgt : 0 < U.card := by exact_mod_cast hU_posQ
    omega
  have hboundU : (p : ℚ) ^ 2 ≤ ε_a * (U.card : ℚ) * (D_a : ℚ) := by
    have hεa_nonneg : 0 ≤ ε_a := by
      have hpos : (0 : ℚ) < ((1 - ε_c) * (K_high : ℚ)) * (D_a : ℚ) :=
        mul_pos (mul_pos (by linarith) (by exact_mod_cast hK_high)) (by exact_mod_cast hDa)
      nlinarith [sq_nonneg (p : ℚ)]
    have hstep : ε_a * ((1 - ε_c) * (K_high : ℚ)) * (D_a : ℚ) ≤
        ε_a * (U.card : ℚ) * (D_a : ℚ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_ge hεa_nonneg)
        (by exact_mod_cast (Nat.zero_le D_a))
    exact le_trans hbound hstep
  have hdispU := zuck07_explicit_high_rate_disperser p D_a U.card hDa hDap hU_pos hboundU U le_rfl
  have hsub : disperserImage (explicitAffineDisperserFin p D_a) U ⊆
      disperserImage (composeBipartite ch.eval (explicitAffineDisperserFin p D_a)) S := by
    intro z hz
    rw [mem_disperserImage] at hz ⊢
    obtain ⟨y, hyU, d₂, rfl⟩ := hz
    rw [mem_disperserImage] at hyU
    obtain ⟨x, hxS, d₁, rfl⟩ := hyU
    refine ⟨x, hxS, finProdFinEquiv (d₁, d₂), ?_⟩
    simp [composeBipartite]
  have hcard_le : ((disperserImage (explicitAffineDisperserFin p D_a) U).card : ℚ) ≤
      ((disperserImage (composeBipartite ch.eval (explicitAffineDisperserFin p D_a)) S).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hdispU hcard_le

end ExplicitAlgebraicDisperser

end PNP.Zuck07LinearDegreeCondenserCore
