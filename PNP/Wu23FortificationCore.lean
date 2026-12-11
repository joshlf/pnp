/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommunicationComplexityClassesCore
import PNP.CopyLemmaAndZhangYeungCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Fortification Lemma, `δ`-Fooling Sets, and Cover Number Fortification (`Wu23`)

This module formalizes the finite fortification framework, general fortification lemma, and
cover-number `δ`-fooling duality from Sections 2–3, Section 5, and Appendix A of Hao Wu,
*"Direct Sum Theorems From Fortification"* (`arXiv:2208.07730v2`, `doi:10.48550/arXiv.2208.07730`;
proceedings version *LNCS*, `doi:10.1007/978-981-96-1090-7_33`), targeting strictly the revised
`v2` argument and explicitly refuting the deleted `v1` Section 5 `agree` claim.

## Main Components & Formalization Repairs

1. **Monotone Sub-Additive Set Measures & Weak/Inverse Fortification (`Section 1`):**
   - Defines `RealMonoSubMeasure` and `MonoSubMeasure`, enforcing monotonicity (`A ⊆ B → μ A ≤ μ B`)
     to repair the non-monotone gap in `Lemma 3.6`, alongside non-empty minimal subset selection
     (`Λ₀.Nonempty`) in `Proposition A.2`, nonempty/empty guard (`Λ_max = ∅ ∨ ...`) in
     `Proposition A.1`, and `2 ≤ |Σ|` (`c := Nat.clog 2 |Σ|` and `c := Real.logb 2 |Σ|`) in
     `Lemma 3.6`.
   - Proves exact rational/integer Bernoulli `(1 - 1 / (2c)) ^ c ≥ 1 / 2` (`bernoulli_exact_rat`)
     as well as real continuous Bernoulli (`bernoulli_real_rpow`) via `Real.log_le_sub_one_of_pos`.
   - Proves `weak_fortification_nat`, `weak_fortification_real`, `inverse_fortification_nat`,
     `inverse_fortification_real`, `general_fortification_clog`, and `general_fortification_real`.
   - Instantiates real fortification on joint Shannon entropy / polymatroids (`entropy_fortification`)
     via `PNP.CopyLemmaAndZhangYeungCore.IsPolymatroid`, reflecting Section 5 of `arXiv:2208.07730v2`.
   - Mechanizes explicit negative-control counterexamples for `Λ₀ = ∅`, `|Σ| = 1`, and non-monotone
     measures.
2. **Communication Relations, `Cov(Λ)`, Projections, & `δ`-Fooling Sets (`Section 2`):**
   - Defines `CommRel`, `RelIsMonochromatic` over `PNP.CommunicationComplexityClassesCore.BoolRect`,
     `covNum` (`Cov(Λ)`), `covProblem` (`Cov(S)`), product relations `prodRel`, coordinate
     projections `rectProjS` / `rectProjT` (`Fact 2.8`), and repaired coordinate intersections
     `rectSliceS` (`∩` rather than `∪`).
   - Defines `IsDeltaFoolingSet`, proves `deltaFoolingSet_cov_ge` (`Proposition 3.2`), proves
     `fortification_of_cover_number_clog` and `fortification_of_cover_number_real` (`Proposition 3.7`)
     along with `vacuous_deltaFoolingSet_of_one_le` (`δ ≥ 1` boundary), and constructs an explicit
     counterexample refuting the `v1` Section 5 `agree` projection claim (`tr22_114_v1_agree_refutation`).
-/

set_option autoImplicit false

namespace PNP.Wu23FortificationCore

open Finset
open scoped BigOperators
open PNP.CommunicationComplexityClassesCore (BoolRect)
open PNP.CopyLemmaAndZhangYeungCore (EntropyVec IsPolymatroid condEntropy
  FiniteRVSystem entVec entVec_isPolymatroid)

/-! ## Section 1: Monotone Sub-Additive Set Measures & General Fortification (`Prop A.1`–`Lem 3.6`) -/

section GeneralFortification

/-- A nonnegative, monotone, sub-additive real-valued set measure `μ` on subsets of a finite
universe `Σ` with `μ ∅ = 0` and strictly positive total measure `0 < μ Σ`. -/
structure RealMonoSubMeasure {α : Type} [DecidableEq α] (U : Finset α)
    (μ : Finset α → ℝ) : Prop where
  -- The empty set has measure `0`.
  empty_zero : μ ∅ = 0
  -- Monotonicity under subset inclusion inside `U`.
  mono : ∀ {A B : Finset α}, A ⊆ B → B ⊆ U → μ A ≤ μ B
  -- Sub-additivity over pairs of subsets of `U`.
  subadd : ∀ {A B : Finset α}, A ⊆ U → B ⊆ U → μ (A ∪ B) ≤ μ A + μ B
  -- Total measure on `U` is strictly positive.
  total_pos : 0 < μ U

/-- Every subset of `U` has nonnegative measure under a `RealMonoSubMeasure`. -/
theorem RealMonoSubMeasure.nonneg {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → ℝ} (hμ : RealMonoSubMeasure U μ) {A : Finset α} (hA : A ⊆ U) :
    0 ≤ μ A := by
  have h := hμ.mono (Finset.empty_subset A) hA
  rwa [hμ.empty_zero] at h

/-- Restricting a `RealMonoSubMeasure` on `U` to a subset `Λ₀ ⊆ U` with `0 < μ Λ₀` preserves all
axioms of `RealMonoSubMeasure`. -/
theorem RealMonoSubMeasure.restrict {α : Type} [DecidableEq α] {U Λ₀ : Finset α}
    {μ : Finset α → ℝ} (hμ : RealMonoSubMeasure U μ) (hΛ₀ : Λ₀ ⊆ U) (hpos : 0 < μ Λ₀) :
    RealMonoSubMeasure Λ₀ μ where
  empty_zero := hμ.empty_zero
  mono hAB hB := hμ.mono hAB (hB.trans hΛ₀)
  subadd hA hB := hμ.subadd (hA.trans hΛ₀) (hB.trans hΛ₀)
  total_pos := hpos

/-- A natural-number-valued monotone, semipositive, sub-additive set measure `μ` on subsets of `U`.
Monotonicity (`A ⊆ B → μ A ≤ μ B`) is explicitly included so `Lemma 3.6` holds without gap. -/
structure MonoSubMeasure {α : Type} [DecidableEq α] (U : Finset α)
    (μ : Finset α → Nat) : Prop where
  -- The empty set has measure `0`.
  empty_zero : μ ∅ = 0
  -- Every nonempty subset of `U` has measure at least `1`.
  pos : ∀ {Λ : Finset α}, Λ.Nonempty → Λ ⊆ U → 1 ≤ μ Λ
  -- Monotonicity under subset inclusion inside `U`.
  mono : ∀ {A B : Finset α}, A ⊆ B → B ⊆ U → μ A ≤ μ B
  -- Sub-additivity over pairs of subsets of `U`.
  subadd : ∀ {A B : Finset α}, A ⊆ U → B ⊆ U → μ (A ∪ B) ≤ μ A + μ B

/-- Restricting a `MonoSubMeasure` from `U` to any subset `Λ₀ ⊆ U`. -/
theorem MonoSubMeasure.restrict {α : Type} [DecidableEq α] {U Λ₀ : Finset α}
    {μ : Finset α → Nat} (hμ : MonoSubMeasure U μ) (hΛ₀ : Λ₀ ⊆ U) :
    MonoSubMeasure Λ₀ μ where
  empty_zero := hμ.empty_zero
  pos hne hsub := hμ.pos hne (hsub.trans hΛ₀)
  mono hAB hB := hμ.mono hAB (hB.trans hΛ₀)
  subadd hA hB := hμ.subadd (hA.trans hΛ₀) (hB.trans hΛ₀)

/-- Viewing a `MonoSubMeasure` on a nonempty universe `U` as a `RealMonoSubMeasure`. -/
theorem MonoSubMeasure.toReal {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → Nat} (hμ : MonoSubMeasure U μ) (hU : U.Nonempty) :
    RealMonoSubMeasure U (fun A => (μ A : ℝ)) where
  empty_zero := by simp [hμ.empty_zero]
  mono hAB hB := by exact_mod_cast hμ.mono hAB hB
  subadd hA hB := by exact_mod_cast hμ.subadd hA hB
  total_pos := by
    have h1 : 1 ≤ μ U := hμ.pos hU Subset.rfl
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1

/-- Definition 3.5 (real form): subset `Λ` is `ρ`-fortified with respect to `μ` if every
`Λ̃ ⊆ Λ` satisfies `μ Λ̃ ≥ ρ · (|Λ̃| / |Λ|) · μ Λ`. -/
def IsFortifiedReal {α : Type} (μ : Finset α → ℝ) (Λ : Finset α) (ρ : ℝ) : Prop :=
  ∀ Λ' ⊆ Λ, ρ * ((Λ'.card : ℝ) / (Λ.card : ℝ)) * μ Λ ≤ μ Λ'

/-- Integer-scaled fortification predicate: `|Λ'| · μ Λ ≤ denom · |Λ| · μ Λ'` for every
`Λ' ⊆ Λ`, avoiding real division in combinatorial proofs. -/
def IsFortifiedNat {α : Type} (μ : Finset α → Nat) (Λ : Finset α) (denom : Nat) : Prop :=
  ∀ Λ' ⊆ Λ, Λ'.card * μ Λ ≤ denom * Λ.card * μ Λ'

/-- Every `IsFortifiedNat` certificate with `0 < denom` and `Λ.Nonempty` yields an
`IsFortifiedReal` certificate at `ρ = 1 / denom`. -/
theorem isFortifiedReal_of_nat {α : Type} {μ : Finset α → Nat} {Λ : Finset α} {denom : Nat}
    (hΛ : Λ.Nonempty) (hd : 0 < denom) (hf : IsFortifiedNat μ Λ denom) :
    IsFortifiedReal (fun A => (μ A : ℝ)) Λ (1 / (denom : ℝ)) := by
  intro Λ' hsub
  have hdR : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hd
  have hcardR : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  have hnat : ((Λ'.card : ℝ) * (μ Λ : ℝ)) ≤ (denom : ℝ) * (Λ.card : ℝ) * (μ Λ' : ℝ) := by
    exact_mod_cast hf Λ' hsub
  rw [show (1 / (denom : ℝ)) * ((Λ'.card : ℝ) / (Λ.card : ℝ)) * (μ Λ : ℝ) =
      ((Λ'.card : ℝ) * (μ Λ : ℝ)) / ((denom : ℝ) * (Λ.card : ℝ)) by ring]
  rw [div_le_iff₀ (mul_pos hdR hcardR)]
  linarith

/-- **Proposition A.1 (Pure `ℕ` Weak Fortification):** Given a `MonoSubMeasure` on nonempty `U`
and integer denominator `d ≥ 2` (representing `ρ = 1 / d`), there exists a nonempty `Λ₁ ⊆ U` such
that `(d - 1) · μ U ≤ d · μ Λ₁` and every `Λ' ⊆ Λ₁` satisfies `|Λ'| · μ U ≤ d · |U| · μ Λ'`. -/
theorem weak_fortification_nat {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → Nat} (hμ : MonoSubMeasure U μ) (hU : U.Nonempty)
    {d : Nat} (hd : 2 ≤ d) :
    ∃ Λ₁ ⊆ U, Λ₁.Nonempty ∧ (d - 1) * μ U ≤ d * μ Λ₁ ∧
      ∀ Λ' ⊆ Λ₁, Λ'.card * μ U ≤ d * U.card * μ Λ' := by
  classical
  let P : Finset α → Prop := fun Λ => Λ = ∅ ∨ d * U.card * μ Λ < Λ.card * μ U
  let cand := U.powerset.filter P
  have hempty : ∅ ∈ cand := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, Or.inl rfl⟩
  obtain ⟨Λmax, hΛmax_mem, hΛmax_max⟩ := Finset.exists_max_image cand Finset.card ⟨∅, hempty⟩
  have hΛmax_sub : Λmax ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛmax_mem).1
  have hΛmax_prop : P Λmax := (Finset.mem_filter.mp hΛmax_mem).2
  let Λ₁ := U \ Λmax
  have hΛ₁_sub : Λ₁ ⊆ U := Finset.sdiff_subset
  have hunion_eq : Λ₁ ∪ Λmax = U := Finset.sdiff_union_of_subset hΛmax_sub
  have hsubadd : μ U ≤ μ Λ₁ + μ Λmax := by
    rw [← hunion_eq]
    exact hμ.subadd hΛ₁_sub hΛmax_sub
  have hΛmax_bound : d * U.card * μ Λmax ≤ Λmax.card * μ U := by
    rcases hΛmax_prop with rfl | hlt
    · simp [hμ.empty_zero]
    · exact Nat.le_of_lt hlt
  have hcard_le : Λmax.card ≤ U.card := Finset.card_le_card hΛmax_sub
  have hμΛmax_bound : d * U.card * μ Λmax ≤ U.card * μ U :=
    hΛmax_bound.trans (Nat.mul_le_mul_right _ hcard_le)
  have hscaled : d * U.card * μ U ≤ d * U.card * μ Λ₁ + U.card * μ U := by
    have h1 : d * U.card * μ U ≤ d * U.card * (μ Λ₁ + μ Λmax) :=
      Nat.mul_le_mul_left _ hsubadd
    rw [Nat.mul_add] at h1
    omega
  have hUpos : 0 < U.card := hU.card_pos
  have hmain_mu : (d - 1) * μ U ≤ d * μ Λ₁ := by
    have hmul : U.card * ((d - 1) * μ U) ≤ U.card * (d * μ Λ₁) := by
      have hd1 : d = (d - 1) + 1 := by omega
      calc U.card * ((d - 1) * μ U)
          = (d - 1) * U.card * μ U := by ring
        _ = d * U.card * μ U - U.card * μ U := by
            conv_rhs => rw [hd1, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
        _ ≤ d * U.card * μ Λ₁ := by omega
        _ = U.card * (d * μ Λ₁) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hUpos
  have hΛ₁_ne : Λ₁.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, hμ.empty_zero, Nat.mul_zero] at hmain_mu
    have hμU : 1 ≤ μ U := hμ.pos hU Subset.rfl
    have hprod : 1 ≤ (d - 1) * μ U := Nat.mul_pos (by omega) hμU
    omega
  refine ⟨Λ₁, hΛ₁_sub, hΛ₁_ne, hmain_mu, ?_⟩
  intro Λ' hΛ'_sub
  by_contra hbad
  have hlt : d * U.card * μ Λ' < Λ'.card * μ U := Nat.lt_of_not_le hbad
  have hΛ'_ne : Λ'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.zero_mul] at hlt
    omega
  have hdisj : Disjoint Λ' Λmax :=
    Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hΛ'_sub hx)).2
  have hunion_sub : Λ' ∪ Λmax ⊆ U := Finset.union_subset (hΛ'_sub.trans hΛ₁_sub) hΛmax_sub
  have hunion_lt : d * U.card * μ (Λ' ∪ Λmax) < (Λ' ∪ Λmax).card * μ U := by
    have hm1 : d * U.card * μ (Λ' ∪ Λmax) ≤ d * U.card * μ Λ' + d * U.card * μ Λmax := by
      have hs := hμ.subadd (hΛ'_sub.trans hΛ₁_sub) hΛmax_sub
      calc d * U.card * μ (Λ' ∪ Λmax)
          ≤ d * U.card * (μ Λ' + μ Λmax) := Nat.mul_le_mul_left _ hs
        _ = d * U.card * μ Λ' + d * U.card * μ Λmax := Nat.mul_add _ _ _
    have hc : (Λ' ∪ Λmax).card = Λ'.card + Λmax.card := Finset.card_union_of_disjoint hdisj
    rw [hc, Nat.add_mul]
    omega
  have hunion_cand : Λ' ∪ Λmax ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hunion_sub, Or.inr hunion_lt⟩
  have hle_max := hΛmax_max (Λ' ∪ Λmax) hunion_cand
  rw [Finset.card_union_of_disjoint hdisj] at hle_max
  have hpos_card := hΛ'_ne.card_pos
  omega

/-- **Proposition A.1 (Real Weak Fortification):** Given a `RealMonoSubMeasure` on nonempty `U`
and `0 < ρ < 1`, there exists nonempty `Λ₁ ⊆ U` with `μ Λ₁ ≥ (1 - ρ) · μ U` such that every
`Λ' ⊆ Λ₁` satisfies `μ Λ' ≥ ρ · (|Λ'| / |U|) · μ U`. -/
theorem weak_fortification_real {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → ℝ} (hμ : RealMonoSubMeasure U μ) (hU : U.Nonempty)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ Λ₁ ⊆ U, Λ₁.Nonempty ∧ (1 - ρ) * μ U ≤ μ Λ₁ ∧
      ∀ Λ' ⊆ Λ₁, ρ * ((Λ'.card : ℝ) / (U.card : ℝ)) * μ U ≤ μ Λ' := by
  classical
  let P : Finset α → Prop := fun Λ => Λ = ∅ ∨ μ Λ < ρ * ((Λ.card : ℝ) / (U.card : ℝ)) * μ U
  let cand := U.powerset.filter P
  have hempty : ∅ ∈ cand := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, Or.inl rfl⟩
  obtain ⟨Λmax, hΛmax_mem, hΛmax_max⟩ := Finset.exists_max_image cand Finset.card ⟨∅, hempty⟩
  have hΛmax_sub : Λmax ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛmax_mem).1
  have hΛmax_prop : P Λmax := (Finset.mem_filter.mp hΛmax_mem).2
  let Λ₁ := U \ Λmax
  have hΛ₁_sub : Λ₁ ⊆ U := Finset.sdiff_subset
  have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hμU : 0 < μ U := hμ.total_pos
  have hΛmax_le : μ Λmax ≤ ρ * ((Λmax.card : ℝ) / (U.card : ℝ)) * μ U := by
    rcases hΛmax_prop with rfl | hlt
    · simp [hμ.empty_zero]
    · exact le_of_lt hlt
  have hcard_ratio : (Λmax.card : ℝ) / (U.card : ℝ) ≤ 1 := by
    rw [div_le_one hUposR]
    exact_mod_cast Finset.card_le_card hΛmax_sub
  have hΛmax_le_rho : μ Λmax ≤ ρ * μ U := by
    have := mul_le_mul_of_nonneg_left hcard_ratio (le_of_lt hρ0)
    have h2 := mul_le_mul_of_nonneg_right this (le_of_lt hμU)
    linarith
  have hsubadd : μ U ≤ μ Λ₁ + μ Λmax := by
    rw [← Finset.sdiff_union_of_subset hΛmax_sub]
    exact hμ.subadd hΛ₁_sub hΛmax_sub
  have hmain_mu : (1 - ρ) * μ U ≤ μ Λ₁ := by linarith
  have hΛ₁_ne : Λ₁.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, hμ.empty_zero] at hmain_mu
    have hpos_prod : 0 < (1 - ρ) * μ U := mul_pos (sub_pos.mpr hρ1) hμU
    linarith
  refine ⟨Λ₁, hΛ₁_sub, hΛ₁_ne, hmain_mu, ?_⟩
  intro Λ' hΛ'_sub
  by_contra hbad
  have hlt : μ Λ' < ρ * ((Λ'.card : ℝ) / (U.card : ℝ)) * μ U := lt_of_not_ge hbad
  have hΛ'_ne : Λ'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, hμ.empty_zero, Finset.card_empty] at hlt
    simp at hlt
  have hdisj : Disjoint Λ' Λmax :=
    Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hΛ'_sub hx)).2
  have hunion_sub : Λ' ∪ Λmax ⊆ U := Finset.union_subset (hΛ'_sub.trans hΛ₁_sub) hΛmax_sub
  have hunion_lt : μ (Λ' ∪ Λmax) < ρ * (((Λ' ∪ Λmax).card : ℝ) / (U.card : ℝ)) * μ U := by
    have hs := hμ.subadd (hΛ'_sub.trans hΛ₁_sub) hΛmax_sub
    have hc : ((Λ' ∪ Λmax).card : ℝ) = (Λ'.card : ℝ) + (Λmax.card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hdisj
    rw [hc]
    have hsum_eq :
        ρ * (((Λ'.card : ℝ) + (Λmax.card : ℝ)) / (U.card : ℝ)) * μ U =
          ρ * ((Λ'.card : ℝ) / (U.card : ℝ)) * μ U +
          ρ * ((Λmax.card : ℝ) / (U.card : ℝ)) * μ U := by ring
    linarith
  have hunion_cand : Λ' ∪ Λmax ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hunion_sub, Or.inr hunion_lt⟩
  have hle_max := hΛmax_max (Λ' ∪ Λmax) hunion_cand
  rw [Finset.card_union_of_disjoint hdisj] at hle_max
  have hpos_card := hΛ'_ne.card_pos
  omega

/-- **Proposition A.2 (Pure `ℕ` Inverse Fortification, `[Wu23-E4]`):** Given a `MonoSubMeasure`
on nonempty `U` and `c ≥ 1`, choosing a **non-empty** minimal subset `Λ₀ ⊆ U` satisfying
`|Λ₀| · (μ U) ^ c ≤ |U| · (μ Λ₀) ^ c` ensures `(μ U) ^ c ≤ |U| · (μ Λ₀) ^ c` and
`|Λ₀| · (μ Λ') ^ c ≤ |Λ'| · (μ Λ₀) ^ c` for every `Λ' ⊆ Λ₀`. -/
theorem inverse_fortification_nat {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → Nat} (hμ : MonoSubMeasure U μ) (hU : U.Nonempty)
    {c : Nat} (hc : 1 ≤ c) :
    ∃ Λ₀ ⊆ U, Λ₀.Nonempty ∧ (μ U) ^ c ≤ U.card * (μ Λ₀) ^ c ∧
      ∀ Λ' ⊆ Λ₀, Λ₀.card * (μ Λ') ^ c ≤ Λ'.card * (μ Λ₀) ^ c := by
  classical
  let P : Finset α → Prop := fun Λ => Λ.Nonempty ∧ Λ.card * (μ U) ^ c ≤ U.card * (μ Λ) ^ c
  let cand := U.powerset.filter P
  have hUcand : U ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hU, le_rfl⟩
  obtain ⟨Λ₀, hΛ₀_mem, hΛ₀_min⟩ := Finset.exists_min_image cand Finset.card ⟨U, hUcand⟩
  have hΛ₀_sub : Λ₀ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛ₀_mem).1
  have hΛ₀_prop : P Λ₀ := (Finset.mem_filter.mp hΛ₀_mem).2
  have hΛ₀_ne : Λ₀.Nonempty := hΛ₀_prop.1
  have hΛ₀_ineq : Λ₀.card * (μ U) ^ c ≤ U.card * (μ Λ₀) ^ c := hΛ₀_prop.2
  have hfloor : (μ U) ^ c ≤ U.card * (μ Λ₀) ^ c :=
    le_trans (Nat.le_mul_of_pos_left _ hΛ₀_ne.card_pos) hΛ₀_ineq
  refine ⟨Λ₀, hΛ₀_sub, hΛ₀_ne, hfloor, ?_⟩
  intro Λ' hΛ'_sub
  by_cases hne : Λ'.Nonempty
  · by_contra hbad
    have hlt : Λ'.card * (μ Λ₀) ^ c < Λ₀.card * (μ Λ') ^ c := Nat.lt_of_not_le hbad
    have hne_eq : Λ' ≠ Λ₀ := by
      intro heq; subst heq; exact Nat.lt_irrefl _ hlt
    have hssub : Λ' ⊂ Λ₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hΛ'_sub, hne_eq⟩
    have hcard_lt : Λ'.card < Λ₀.card := Finset.card_lt_card hssub
    have hμΛ₀_pos : 0 < (μ Λ₀) ^ c := Nat.pow_pos (hμ.pos hΛ₀_ne hΛ₀_sub)
    have hchain : (μ Λ₀) ^ c * (Λ'.card * (μ U) ^ c) <
        (μ Λ₀) ^ c * (U.card * (μ Λ') ^ c) := by
      calc (μ Λ₀) ^ c * (Λ'.card * (μ U) ^ c)
          = (Λ'.card * (μ Λ₀) ^ c) * (μ U) ^ c := by ring
        _ < (Λ₀.card * (μ Λ') ^ c) * (μ U) ^ c :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (hμ.pos hU Subset.rfl))
        _ = (μ Λ') ^ c * (Λ₀.card * (μ U) ^ c) := by ring
        _ ≤ (μ Λ') ^ c * (U.card * (μ Λ₀) ^ c) := Nat.mul_le_mul_left _ hΛ₀_ineq
        _ = (μ Λ₀) ^ c * (U.card * (μ Λ') ^ c) := by ring
    have hΛ'_le : Λ'.card * (μ U) ^ c ≤ U.card * (μ Λ') ^ c :=
      Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hchain)
    have hΛ'_cand : Λ' ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hΛ'_sub.trans hΛ₀_sub), hne, hΛ'_le⟩
    have hle := hΛ₀_min Λ' hΛ'_cand
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, hμ.empty_zero, Nat.zero_pow (by omega)]
    simp

/-- **Proposition A.2 (Real Inverse Fortification, `[Wu23-E4]`):** Given a `RealMonoSubMeasure`
on nonempty `U` and real `c ≥ 1`, there exists nonempty `Λ₀ ⊆ U` with `0 < μ Λ₀`,
`1 / |U| ≤ (μ Λ₀ / μ U) ^ c`, and `(μ Λ' / μ Λ₀) ^ c ≤ |Λ'| / |Λ₀|` for every `Λ' ⊆ Λ₀`. -/
theorem inverse_fortification_real {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → ℝ} (hμ : RealMonoSubMeasure U μ) (hU : U.Nonempty)
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ Λ₀ ⊆ U, Λ₀.Nonempty ∧ 0 < μ Λ₀ ∧
      (1 : ℝ) / (U.card : ℝ) ≤ (μ Λ₀ / μ U) ^ c ∧
      ∀ Λ' ⊆ Λ₀, (μ Λ' / μ Λ₀) ^ c ≤ (Λ'.card : ℝ) / (Λ₀.card : ℝ) := by
  classical
  have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hc0 : c ≠ 0 := by linarith
  let P : Finset α → Prop := fun Λ =>
    Λ.Nonempty ∧ (Λ.card : ℝ) / (U.card : ℝ) ≤ (μ Λ / μ U) ^ c
  let cand := U.powerset.filter P
  have hUcand : U ∈ cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hU, ?_⟩
    rw [div_self (ne_of_gt hUposR), div_self (ne_of_gt hμ.total_pos), Real.one_rpow]
  obtain ⟨Λ₀, hΛ₀_mem, hΛ₀_min⟩ := Finset.exists_min_image cand Finset.card ⟨U, hUcand⟩
  have hΛ₀_sub : Λ₀ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛ₀_mem).1
  have hΛ₀_prop : P Λ₀ := (Finset.mem_filter.mp hΛ₀_mem).2
  have hΛ₀_ne : Λ₀.Nonempty := hΛ₀_prop.1
  have hΛ₀_ineq : (Λ₀.card : ℝ) / (U.card : ℝ) ≤ (μ Λ₀ / μ U) ^ c := hΛ₀_prop.2
  have hΛ₀_posR : (0 : ℝ) < (Λ₀.card : ℝ) := Nat.cast_pos.mpr hΛ₀_ne.card_pos
  have hμΛ₀_pos : 0 < μ Λ₀ := by
    by_contra hle
    have hnn := hμ.nonneg hΛ₀_sub
    have h0 : μ Λ₀ = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0, zero_div, Real.zero_rpow hc0] at hΛ₀_ineq
    have hpos_div : (0 : ℝ) < (Λ₀.card : ℝ) / (U.card : ℝ) := div_pos hΛ₀_posR hUposR
    linarith
  have hfloor : (1 : ℝ) / (U.card : ℝ) ≤ (μ Λ₀ / μ U) ^ c := by
    have h1 : (1 : ℝ) ≤ (Λ₀.card : ℝ) := by exact_mod_cast hΛ₀_ne.card_pos
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hUposR)) hΛ₀_ineq
  refine ⟨Λ₀, hΛ₀_sub, hΛ₀_ne, hμΛ₀_pos, hfloor, ?_⟩
  intro Λ' hΛ'_sub
  by_cases hne : Λ'.Nonempty
  · by_contra hbad
    have hlt : (Λ'.card : ℝ) / (Λ₀.card : ℝ) < (μ Λ' / μ Λ₀) ^ c := lt_of_not_ge hbad
    have hne_eq : Λ' ≠ Λ₀ := by
      intro heq
      subst heq
      rw [div_self (ne_of_gt hΛ₀_posR), div_self (ne_of_gt hμΛ₀_pos), Real.one_rpow] at hlt
      exact lt_irrefl 1 hlt
    have hcard_lt : Λ'.card < Λ₀.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hΛ'_sub, hne_eq⟩)
    have hprod_pos : 0 < (μ Λ₀ / μ U) ^ c :=
      Real.rpow_pos_of_pos (div_pos hμΛ₀_pos hμ.total_pos) c
    have hμΛ'_nn : 0 ≤ μ Λ' := hμ.nonneg (hΛ'_sub.trans hΛ₀_sub)
    have hrat_eq : (μ Λ' / μ Λ₀) ^ c * (μ Λ₀ / μ U) ^ c = (μ Λ' / μ U) ^ c := by
      rw [← Real.mul_rpow (div_nonneg hμΛ'_nn (le_of_lt hμΛ₀_pos))
        (div_nonneg (le_of_lt hμΛ₀_pos) (le_of_lt hμ.total_pos))]
      congr 1
      field_simp [ne_of_gt hμΛ₀_pos, ne_of_gt hμ.total_pos]
    have hΛ'_ineq : (Λ'.card : ℝ) / (U.card : ℝ) ≤ (μ Λ' / μ U) ^ c := by
      calc (Λ'.card : ℝ) / (U.card : ℝ)
          = ((Λ'.card : ℝ) / (Λ₀.card : ℝ)) * ((Λ₀.card : ℝ) / (U.card : ℝ)) := by
            field_simp [ne_of_gt hΛ₀_posR]
        _ ≤ ((Λ'.card : ℝ) / (Λ₀.card : ℝ)) * (μ Λ₀ / μ U) ^ c :=
            mul_le_mul_of_nonneg_left hΛ₀_ineq (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΛ₀_posR))
        _ ≤ (μ Λ' / μ Λ₀) ^ c * (μ Λ₀ / μ U) ^ c :=
            mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt hprod_pos)
        _ = (μ Λ' / μ U) ^ c := hrat_eq
    have hΛ'_cand : Λ' ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hΛ'_sub.trans hΛ₀_sub), hne, hΛ'_ineq⟩
    have hle := hΛ₀_min Λ' hΛ'_cand
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, hμ.empty_zero, zero_div, Real.zero_rpow hc0, Finset.card_empty]
    simp

/-- Exact rational Bernoulli inequality (`[Wu23-E5]`): for every integer `c ≥ 1`,
`(1 - 1 / (2c)) ^ c ≥ 1 / 2`. -/
theorem bernoulli_exact_rat {c : Nat} (hc : 1 ≤ c) :
    (1 / 2 : ℚ) ≤ (1 - 1 / (2 * (c : ℚ))) ^ c := by
  have hcQ : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
  have hx : (-2 : ℚ) ≤ -(1 / (2 * (c : ℚ))) := by
    have hpos : (0 : ℚ) < (c : ℚ) := by linarith
    have hle : 1 / (2 * (c : ℚ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hb := one_add_mul_le_pow hx c
  have hsimp : 1 + (c : ℚ) * (-(1 / (2 * (c : ℚ)))) = 1 / 2 := by
    have hcne : (c : ℚ) ≠ 0 := by linarith
    field_simp [hcne]
    ring
  rw [hsimp] at hb
  simpa [sub_eq_add_neg] using hb

/-- Cleared-denominator natural-number Bernoulli inequality: `(2c)^c ≤ 2 · (2c - 1)^c` for
all `c ≥ 1`. -/
theorem bernoulli_exact_nat {c : Nat} (hc : 1 ≤ c) :
    (2 * c) ^ c ≤ 2 * (2 * c - 1) ^ c := by
  have hrat := bernoulli_exact_rat hc
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hsub : ((2 * c - 1 : Nat) : ℚ) = 2 * (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hpow : (1 - 1 / (2 * (c : ℚ))) ^ c =
      (((2 * c - 1 : Nat) : ℚ) ^ c) / (((2 * c : Nat) : ℚ) ^ c) := by
    rw [hsub]
    have h1 : (1 - 1 / (2 * (c : ℚ))) = (2 * (c : ℚ) - 1) / (2 * (c : ℚ)) := by
      field_simp [ne_of_gt hc0]
    rw [h1, div_pow]
    push_cast
    rfl
  rw [hpow] at hrat
  have hden : (0 : ℚ) < ((2 * c : Nat) : ℚ) ^ c := by positivity
  rw [le_div_iff₀ hden] at hrat
  have h2 : (((2 * c : Nat) : ℚ) ^ c) ≤ 2 * (((2 * c - 1 : Nat) : ℚ) ^ c) := by linarith
  exact_mod_cast h2

/-- Real Bernoulli inequality for `c ≥ 1`: `(1 - 1 / (2c)) ^ c ≥ 1 / 2`, proved cleanly from
`Real.log_le_sub_one_of_pos`. -/
theorem bernoulli_real_rpow {c : ℝ} (hc : 1 ≤ c) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (2 * c)) ^ c := by
  have hc0 : 0 < c := by linarith
  set m : ℝ := 1 - 1 / (2 * c)
  have hm_eq : m = (2 * c - 1) / (2 * c) := by
    dsimp only [m]
    field_simp [ne_of_gt hc0]
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact div_pos (by linarith) (by linarith)
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hm_pos)
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hm_pos)
  rw [Real.log_div (by norm_num) (ne_of_gt hm_pos)] at hlog1
  rw [Real.log_div (by norm_num) (ne_of_gt hm_pos), Real.log_one] at hlog2
  have hw1 : 0 ≤ 1 / c := by positivity
  have hw2 : 0 ≤ 1 - 1 / c := by
    rw [sub_nonneg, div_le_one hc0]
    exact hc
  have hcomb : (1 / c) * (Real.log (1 / 2) - Real.log m) +
      (1 - 1 / c) * (0 - Real.log m) ≤
      (1 / c) * ((1 / 2) / m - 1) + (1 - 1 / c) * (1 / m - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hlog1 hw1) (mul_le_mul_of_nonneg_left hlog2 hw2)
  have hrhs : (1 / c) * ((1 / 2) / m - 1) + (1 - 1 / c) * (1 / m - 1) = 0 := by
    have hmc : m = (1 / c) * (1 / 2) + (1 - 1 / c) * 1 := by
      dsimp only [m]; ring
    calc (1 / c) * ((1 / 2) / m - 1) + (1 - 1 / c) * (1 / m - 1)
        = ((1 / c) * (1 / 2) + (1 - 1 / c) * 1) / m - 1 := by ring
      _ = m / m - 1 := by rw [← hmc]
      _ = 0 := by rw [div_self (ne_of_gt hm_pos), sub_self]
  have hlhs : (1 / c) * (Real.log (1 / 2) - Real.log m) + (1 - 1 / c) * (0 - Real.log m) =
      (1 / c) * Real.log (1 / 2) - Real.log m := by ring
  rw [hlhs, hrhs] at hcomb
  have hlog_le : Real.log (1 / 2) ≤ c * Real.log m := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hc0)
    have heq : c * ((1 / c) * Real.log (1 / 2) - Real.log m) =
        Real.log (1 / 2) - c * Real.log m := by
      field_simp [ne_of_gt hc0]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (by norm_num), mul_comm c (Real.log m), ← Real.rpow_def_of_pos hm_pos] at hexp
  exact hexp

/-- **Lemma 3.6 (Exact Integer / `Nat.clog 2` General Fortification Lemma, `[Wu23-E5, E7]`):**
For any `MonoSubMeasure` on a finite set `Σ` with `2 ≤ |Σ|`, setting `c := Nat.clog 2 |Σ| ≥ 1`
yields a nonempty `Λ ⊆ Σ` such that `μ Σ ≤ 4 · μ Λ`, `Λ` is `(1 / (4c))`-fortified
(`IsFortifiedNat μ Λ (4 * c)`), and `|Λ̃| · μ Σ ≤ 16 · c · |Λ| · μ Λ̃` for every `Λ̃ ⊆ Λ`. -/
theorem general_fortification_clog {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → Nat} (hμ : MonoSubMeasure U μ) (hU2 : 2 ≤ U.card) :
    let c := Nat.clog 2 U.card
    ∃ Λ ⊆ U, Λ.Nonempty ∧ μ U ≤ 4 * μ Λ ∧ IsFortifiedNat μ Λ (4 * c) ∧
      ∀ Λ' ⊆ Λ, Λ'.card * μ U ≤ 16 * c * Λ.card * μ Λ' := by
  intro c
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hcz : c = 0 := by omega
    have hle : U.card ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) U.card
    rw [hcz, Nat.pow_zero] at hle
    omega
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hpowU : U.card ≤ 2 ^ c := Nat.le_pow_clog (by decide) U.card
  obtain ⟨Λ₀, hΛ₀_sub, hΛ₀_ne, hΛ₀_floor, hΛ₀_inv⟩ :=
    inverse_fortification_nat hμ hUne hc1
  have hμU_le_2Λ₀ : μ U ≤ 2 * μ Λ₀ := by
    have hpow_le : (μ U) ^ c ≤ (2 * μ Λ₀) ^ c := by
      calc (μ U) ^ c
          ≤ U.card * (μ Λ₀) ^ c := hΛ₀_floor
        _ ≤ 2 ^ c * (μ Λ₀) ^ c := Nat.mul_le_mul_right _ hpowU
        _ = (2 * μ Λ₀) ^ c := (Nat.mul_pow 2 (μ Λ₀) c).symm
    exact (Nat.pow_le_pow_iff_left (by omega : c ≠ 0)).mp hpow_le
  have hμΛ₀ := hμ.restrict hΛ₀_sub
  obtain ⟨Λ, hΛ_sub, hΛ_ne, hΛ_mu, hΛ_weak⟩ :=
    weak_fortification_nat hμΛ₀ hΛ₀_ne (d := 2 * c) (by omega)
  have hΛ_sub_U : Λ ⊆ U := hΛ_sub.trans hΛ₀_sub
  have hμU_le_4Λ : μ U ≤ 4 * μ Λ := by
    have h1 : μ Λ₀ ≤ 2 * μ Λ := by
      have h2c : 1 ≤ 2 * c - 1 := by omega
      have hmul : (2 * c - 1) * μ Λ₀ ≤ (2 * c) * μ Λ := hΛ_mu
      have hhalf : c * μ Λ₀ ≤ (2 * c - 1) * μ Λ₀ := Nat.mul_le_mul_right _ (by omega)
      have hcm : c * μ Λ₀ ≤ c * (2 * μ Λ) := by
        calc c * μ Λ₀ ≤ (2 * c - 1) * μ Λ₀ := hhalf
          _ ≤ (2 * c) * μ Λ := hmul
          _ = c * (2 * μ Λ) := by ring
      exact Nat.le_of_mul_le_mul_left hcm (by omega)
    omega
  have hcard_Λ : Λ₀.card ≤ 2 * Λ.card := by
    have hA2 : Λ₀.card * (μ Λ) ^ c ≤ Λ.card * (μ Λ₀) ^ c := hΛ₀_inv Λ hΛ_sub
    have hbern : (2 * c) ^ c ≤ 2 * (2 * c - 1) ^ c := bernoulli_exact_nat hc1
    have hpow_mu : (2 * c - 1) ^ c * (μ Λ₀) ^ c ≤ (2 * c) ^ c * (μ Λ) ^ c := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hΛ_mu c
    have hμΛ₀_pos : 0 < (μ Λ₀) ^ c := Nat.pow_pos (hμ.pos hΛ₀_ne hΛ₀_sub)
    have h2c_pos : 0 < (2 * c) ^ c := Nat.pow_pos (by omega)
    have hchain : (2 * c) ^ c * (μ Λ₀) ^ c * Λ₀.card ≤
        (2 * c) ^ c * (μ Λ₀) ^ c * (2 * Λ.card) := by
      calc (2 * c) ^ c * (μ Λ₀) ^ c * Λ₀.card
          ≤ 2 * (2 * c - 1) ^ c * (μ Λ₀) ^ c * Λ₀.card := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbern)
        _ = 2 * ((2 * c - 1) ^ c * (μ Λ₀) ^ c) * Λ₀.card := by ring
        _ ≤ 2 * ((2 * c) ^ c * (μ Λ) ^ c) * Λ₀.card := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow_mu)
        _ = 2 * (2 * c) ^ c * (Λ₀.card * (μ Λ) ^ c) := by ring
        _ ≤ 2 * (2 * c) ^ c * (Λ.card * (μ Λ₀) ^ c) := by
            exact Nat.mul_le_mul_left _ hA2
        _ = (2 * c) ^ c * (μ Λ₀) ^ c * (2 * Λ.card) := by ring
    exact Nat.le_of_mul_le_mul_left hchain (Nat.mul_pos h2c_pos hμΛ₀_pos)
  have hfort : IsFortifiedNat μ Λ (4 * c) := by
    intro Λ' hΛ'_sub
    have hmono_Λ : μ Λ ≤ μ Λ₀ := hμ.mono hΛ_sub hΛ₀_sub
    have hw : Λ'.card * μ Λ₀ ≤ (2 * c) * Λ₀.card * μ Λ' := hΛ_weak Λ' hΛ'_sub
    calc Λ'.card * μ Λ
        ≤ Λ'.card * μ Λ₀ := Nat.mul_le_mul_left _ hmono_Λ
      _ ≤ (2 * c) * Λ₀.card * μ Λ' := hw
      _ ≤ (2 * c) * (2 * Λ.card) * μ Λ' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard_Λ)
      _ = (4 * c) * Λ.card * μ Λ' := by ring
  refine ⟨Λ, hΛ_sub_U, hΛ_ne, hμU_le_4Λ, hfort, ?_⟩
  intro Λ' hΛ'_sub
  have hf := hfort Λ' hΛ'_sub
  calc Λ'.card * μ U
      ≤ Λ'.card * (4 * μ Λ) := Nat.mul_le_mul_left _ hμU_le_4Λ
    _ = 4 * (Λ'.card * μ Λ) := by ring
    _ ≤ 4 * (4 * c * Λ.card * μ Λ') := Nat.mul_le_mul_left 4 hf
    _ = 16 * c * Λ.card * μ Λ' := by ring

/-- **Lemma 3.6 (Real `log₂ |U|` General Fortification Lemma, `[Wu23-E5, E7]`):** For any
`RealMonoSubMeasure` on a finite set `U` with `2 ≤ |U|`, there exists nonempty `Λ ⊆ U` with
`0 < μ Λ`, `μ Λ ≥ (1 / 4) · μ U`, `IsFortifiedReal μ Λ (1 / (4 · log₂ |U|))`, and
`μ Λ' ≥ (|Λ'| / |Λ|) · μ U / (16 · log₂ |U|)` for every `Λ' ⊆ Λ`. -/
theorem general_fortification_real {α : Type} [DecidableEq α] {U : Finset α}
    {μ : Finset α → ℝ} (hμ : RealMonoSubMeasure U μ) (hU2 : 2 ≤ U.card) :
    ∃ Λ ⊆ U, Λ.Nonempty ∧ 0 < μ Λ ∧ (1 / 4 : ℝ) * μ U ≤ μ Λ ∧
      IsFortifiedReal μ Λ (1 / (4 * Real.logb 2 (U.card : ℝ))) ∧
      ∀ Λ' ⊆ Λ, ((Λ'.card : ℝ) / (Λ.card : ℝ)) * μ U / (16 * Real.logb 2 (U.card : ℝ)) ≤ μ Λ' := by
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let c : ℝ := Real.logb 2 (U.card : ℝ)
  have hUR2 : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU2
  have hc1 : 1 ≤ c := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (U.card : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hUR2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hcpos : 0 < c := by linarith
  obtain ⟨Λ₀, hΛ₀_sub, hΛ₀_ne, hμΛ₀_pos, hΛ₀_floor, hΛ₀_inv⟩ :=
    inverse_fortification_real hμ hUne hc1
  have h2pow : (2 : ℝ) ^ c = (U.card : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hhalf_pow : ((1 / 2 : ℝ) ^ c) = (1 : ℝ) / (U.card : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), h2pow, one_div]
  have hhalf_le : (1 / 2 : ℝ) ≤ μ Λ₀ / μ U := by
    have hpow_le : (1 / 2 : ℝ) ^ c ≤ (μ Λ₀ / μ U) ^ c := by
      rw [hhalf_pow]; exact hΛ₀_floor
    have hnn1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hnn2 : 0 ≤ μ Λ₀ / μ U := div_nonneg (le_of_lt hμΛ₀_pos) (le_of_lt hμ.total_pos)
    exact (Real.rpow_le_rpow_iff hnn1 hnn2 hcpos).mp hpow_le
  have hμU_le_2Λ₀ : (1 / 2 : ℝ) * μ U ≤ μ Λ₀ :=
    (le_div_iff₀ hμ.total_pos).mp hhalf_le
  have hμΛ₀ := hμ.restrict hΛ₀_sub hμΛ₀_pos
  have hρpos : 0 < 1 / (2 * c) := by positivity
  have hρlt1 : 1 / (2 * c) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨Λ, hΛ_sub, hΛ_ne, hΛ_mu, hΛ_weak⟩ :=
    weak_fortification_real hμΛ₀ hΛ₀_ne hρpos hρlt1
  have hΛ_sub_U : Λ ⊆ U := hΛ_sub.trans hΛ₀_sub
  have hμΛ_ge_half : (1 / 2 : ℝ) * μ Λ₀ ≤ μ Λ := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * c) := by
      have : 1 / (2 * c) ≤ 1 / 2 := by
        rw [div_le_div_iff_of_pos_left (by norm_num) (by linarith) (by norm_num)]
        linarith
      linarith
    have h2 : (1 / 2 : ℝ) * μ Λ₀ ≤ (1 - 1 / (2 * c)) * μ Λ₀ :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hμΛ₀_pos)
    linarith
  have hμΛ_ge_quarter : (1 / 4 : ℝ) * μ U ≤ μ Λ := by linarith
  have hμΛ_pos : 0 < μ Λ := by linarith [hμ.total_pos]
  have hbern := bernoulli_real_rpow hc1
  have hcard_Λ : (1 / 2 : ℝ) ≤ (Λ.card : ℝ) / (Λ₀.card : ℝ) := by
    have h1 : (1 - 1 / (2 * c)) ≤ μ Λ / μ Λ₀ := (le_div_iff₀ hμΛ₀_pos).mpr hΛ_mu
    have h2 : (1 - 1 / (2 * c)) ^ c ≤ (μ Λ / μ Λ₀) ^ c :=
      Real.rpow_le_rpow (by linarith) h1 (le_of_lt hcpos)
    exact le_trans hbern (le_trans h2 (hΛ₀_inv Λ hΛ_sub))
  have hfort : IsFortifiedReal μ Λ (1 / (4 * c)) := by
    intro Λ' hΛ'_sub
    have hmono_Λ : μ Λ ≤ μ Λ₀ := hμ.mono hΛ_sub hΛ₀_sub
    have hw := hΛ_weak Λ' hΛ'_sub
    have hΛ₀posR : (0 : ℝ) < (Λ₀.card : ℝ) := Nat.cast_pos.mpr hΛ₀_ne.card_pos
    have hΛposR : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ_ne.card_pos
    have hΛ'nnR : (0 : ℝ) ≤ (Λ'.card : ℝ) := Nat.cast_nonneg _
    have hratio : (1 / 2 : ℝ) * ((Λ'.card : ℝ) / (Λ.card : ℝ)) ≤ (Λ'.card : ℝ) / (Λ₀.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hcard_Λ (div_nonneg hΛ'nnR hΛposR.le)
      have heq : ((Λ'.card : ℝ) / (Λ.card : ℝ)) * ((Λ.card : ℝ) / (Λ₀.card : ℝ)) =
          (Λ'.card : ℝ) / (Λ₀.card : ℝ) := by field_simp [ne_of_gt hΛposR]
      linarith
    have hr1 : (1 / (4 * c)) * ((Λ'.card : ℝ) / (Λ.card : ℝ)) * μ Λ ≤
        (1 / (2 * c)) * ((Λ'.card : ℝ) / (Λ₀.card : ℝ)) * μ Λ := by
      have heq1 : (1 / (4 * c)) * ((Λ'.card : ℝ) / (Λ.card : ℝ)) =
          (1 / (2 * c)) * ((1 / 2 : ℝ) * ((Λ'.card : ℝ) / (Λ.card : ℝ))) := by ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (le_of_lt hρpos)) (le_of_lt hμΛ_pos)
    have hr2 : (1 / (2 * c)) * ((Λ'.card : ℝ) / (Λ₀.card : ℝ)) * μ Λ ≤
        (1 / (2 * c)) * ((Λ'.card : ℝ) / (Λ₀.card : ℝ)) * μ Λ₀ := by
      exact mul_le_mul_of_nonneg_left hmono_Λ (by positivity)
    exact le_trans (le_trans hr1 hr2) hw
  refine ⟨Λ, hΛ_sub_U, hΛ_ne, hμΛ_pos, hμΛ_ge_quarter, hfort, ?_⟩
  intro Λ' hΛ'_sub
  have hf := hfort Λ' hΛ'_sub
  have hΛposR : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ_ne.card_pos
  have h1 : ((Λ'.card : ℝ) / (Λ.card : ℝ)) * μ U / (16 * c) ≤
      (1 / (4 * c)) * ((Λ'.card : ℝ) / (Λ.card : ℝ)) * μ Λ := by
    have heq : ((Λ'.card : ℝ) / (Λ.card : ℝ)) * μ U / (16 * c) =
        (1 / (4 * c)) * ((Λ'.card : ℝ) / (Λ.card : ℝ)) * ((1 / 4 : ℝ) * μ U) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hμΛ_ge_quarter (by positivity)
  exact le_trans h1 hf

/-- **Section 5 Joint-Entropy & Conditional-Entropy Fortification (`arXiv:2208.07730v2` §5):**
Every polymatroid entropy vector `h : Finset (Fin n) → ℝ` with `2 ≤ n` and `0 < h Finset.univ`
(including `entVec` of any non-degenerate `FiniteRVSystem n`) satisfies `RealMonoSubMeasure`, so
`Lemma 3.6` produces a nonempty variable subset `Λ` fortified with respect to joint entropy
`h`, and conditional entropy satisfies `condEntropy h A B ≤ h A`. -/
theorem entropy_fortification {n : Nat} (hn : 2 ≤ n) {h : EntropyVec n}
    (hh : IsPolymatroid h) (hpos : 0 < h Finset.univ) :
    (∀ A B : Finset (Fin n), condEntropy h A B ≤ h A) ∧
    (∃ Λ : Finset (Fin n), Λ.Nonempty ∧ 0 < h Λ ∧ (1 / 4 : ℝ) * h Finset.univ ≤ h Λ ∧
      IsFortifiedReal h Λ (1 / (4 * Real.logb 2 (n : ℝ)))) := by
  have hm : RealMonoSubMeasure (Finset.univ : Finset (Fin n)) h :=
    { empty_zero := hh.empty_eq
      mono := fun hAB _ => hh.mono hAB
      subadd := fun _ _ => hh.subadditive _ _
      total_pos := hpos }
  have hcard : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨Λ, _, hne, hΛpos, hq, hfort, _⟩ := general_fortification_real hm hcard
  have hcond : ∀ A B : Finset (Fin n), condEntropy h A B ≤ h A := fun A B => by
    unfold condEntropy
    linarith [hh.subadditive A B]
  refine ⟨hcond, Λ, hne, hΛpos, hq, ?_⟩
  simpa using hfort

/-- Specialization of `entropy_fortification` to any concrete `FiniteRVSystem n` with positive
total Shannon entropy. -/
theorem finiteRVSystem_entropy_fortification {n : Nat} (hn : 2 ≤ n) (S : FiniteRVSystem n)
    (hpos : 0 < entVec S Finset.univ) :
    ∃ Λ : Finset (Fin n), Λ.Nonempty ∧ 0 < entVec S Λ ∧
      (1 / 4 : ℝ) * entVec S Finset.univ ≤ entVec S Λ ∧
      IsFortifiedReal (entVec S) Λ (1 / (4 * Real.logb 2 (n : ℝ))) :=
  (entropy_fortification hn (entVec_isPolymatroid S) hpos).2

/-- Negative control (`[Wu23-E4]`): without `Λ₀.Nonempty`, `∅` vacuously satisfies
`0 ≤ (0 / μ U)^c` for every `c ≥ 1`, breaking the `1 ≤ |Λ₀|` step of `Proposition A.2`. -/
theorem propA2_empty_counterexample (c : Nat) (hc : 1 ≤ c) (μU : Nat) :
    (∅ : Finset Nat).card * μU ^ c ≤ 1 * 0 ^ c ∧ (∅ : Finset Nat).card = 0 := by
  simp [Nat.zero_pow hc]

/-- Negative control (`[Wu23-E5]`): at `|Σ| = 1`, `4 * Real.logb 2 |Σ| = 0`, confirming why
`2 ≤ |Σ|` is necessary in `Lemma 3.6`. -/
theorem lem36_singleton_counterexample :
    4 * Real.logb 2 ((({0} : Finset Nat).card : ℝ)) = 0 := by
  simp

/-- Negative control (`[Wu23-E7]`): an explicit non-monotone semipositive sub-additive measure
`μ` on `Fin 3` satisfies `μ ∅ = 0`, `1 ≤ μ Λ` for nonempty `Λ`, and subadditivity, yet fails
`μ {0, 1} ≥ μ {0}` (`1 < 2`). -/
def nonMonotoneWitnessMu (S : Finset (Fin 3)) : Nat :=
  if S = ∅ then 0 else if S.card = 2 then 1 else 2

/-- Proof that `nonMonotoneWitnessMu` satisfies semipositivity and subadditivity while failing
monotonicity (`{0} ⊆ {0, 1}` yet `μ {0, 1} = 1 < 2 = μ {0}`). -/
theorem lem36_nonmonotone_counterexample :
    nonMonotoneWitnessMu ∅ = 0 ∧
    (∀ Λ : Finset (Fin 3), Λ.Nonempty → 1 ≤ nonMonotoneWitnessMu Λ) ∧
    (∀ A B : Finset (Fin 3), nonMonotoneWitnessMu (A ∪ B) ≤
      nonMonotoneWitnessMu A + nonMonotoneWitnessMu B) ∧
    ({0} : Finset (Fin 3)) ⊆ {0, 1} ∧
    nonMonotoneWitnessMu {0, 1} < nonMonotoneWitnessMu {0} := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  · decide
  · decide

end GeneralFortification

/-! ## Section 2: Communication Relations, `Cov(Λ)`, Projections, & `δ`-Fooling Sets -/

section CommunicationCoverAndFooling

/-- A two-party communication search relation `S ⊆ (X × Y) × O` (`Definition 2.1`). -/
abbrev CommRel (X Y O : Type) := X → Y → O → Prop

/-- Totality of a communication relation: every `(x, y)` admits at least one valid output `o`. -/
def CommRel.IsTotal {X Y O : Type} (S : CommRel X Y O) : Prop :=
  ∀ x y, ∃ o, S x y o

/-- Canonical total communication relation induced by a two-party function `F : X → Y → O`. -/
def fnRel {X Y O : Type} (F : X → Y → O) : CommRel X Y O :=
  fun x y o => F x y = o

/-- Every functional relation `fnRel F` is total. -/
theorem fnRel_isTotal {X Y O : Type} (F : X → Y → O) : (fnRel F).IsTotal :=
  fun x y => ⟨F x y, rfl⟩

/-- A `BoolRect X Y` is `z`-monochromatic for relation `S` (`Definition 2.2`) if every `(x, y)` in
the rectangle admits `(x, y, z) ∈ S`. -/
def RelIsMonochromatic {X Y O : Type} (R : BoolRect X Y) (S : CommRel X Y O) (z : O) : Prop :=
  ∀ x y, R.mem x y = true → S x y z

/-- A list `χ` of colored rectangles `(R, z)` is a monochromatic cover of `Λ ⊆ X × Y` for `S`
if every rectangle in `χ` is monochromatic for `S` and every `(x, y) ∈ Λ` belongs to at least
one rectangle in `χ`. -/
def RelRectCovers {X Y O : Type} (χ : List (BoolRect X Y × O))
    (S : CommRel X Y O) (Λ : Finset (X × Y)) : Prop :=
  (∀ p ∈ χ, RelIsMonochromatic p.1 S p.2) ∧
  (∀ xy ∈ Λ, ∃ p ∈ χ, p.1.mem xy.1 xy.2 = true)

/-- Every subset `Λ` of a finite domain admits a trivial singleton-rectangle cover of length
`Λ.card` whenever `S` is total. -/
theorem exists_relRectCover_le_card {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    {S : CommRel X Y O} (hS : S.IsTotal) (Λ : Finset (X × Y)) :
    ∃ χ : List (BoolRect X Y × O), χ.length ≤ Λ.card ∧ RelRectCovers χ S Λ := by
  classical
  induction Λ using Finset.induction_on with
  | empty =>
      exact ⟨[], le_rfl, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩
  | @insert xy Λ' hxy ih =>
      obtain ⟨χ, hlen, hm, hcov⟩ := ih
      obtain ⟨z, hz⟩ := hS xy.1 xy.2
      let r : BoolRect X Y := ⟨fun x => decide (x = xy.1), fun y => decide (y = xy.2)⟩
      have hrm : RelIsMonochromatic r S z := by
        intro x y hmem
        simp only [r, BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact hz
      refine ⟨(r, z) :: χ, ?_, ?_, ?_⟩
      · rw [List.length_cons, Finset.card_insert_of_notMem hxy]
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hrm
        · exact hm p hp'
      · intro uv huv
        rcases Finset.mem_insert.mp huv with rfl | huv'
        · refine ⟨(r, z), List.mem_cons_self, ?_⟩
          simp [r, BoolRect.mem]
        · obtain ⟨p, hp, hmem⟩ := hcov uv huv'
          exact ⟨p, List.mem_cons_of_mem _ hp, hmem⟩

/-- Cover number `Cov(Λ)` of `Λ ⊆ X × Y` with respect to total relation `S` (`Definition 2.2`). -/
noncomputable def covNum {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) (Λ : Finset (X × Y)) : Nat := by
  classical
  exact Nat.find (⟨Λ.card, exists_relRectCover_le_card hS Λ⟩ :
    ∃ k, ∃ χ : List (BoolRect X Y × O), χ.length ≤ k ∧ RelRectCovers χ S Λ)

/-- An optimal monochromatic cover of `Λ` of exact size `covNum S hS Λ` always exists. -/
theorem covNum_spec {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) (Λ : Finset (X × Y)) :
    ∃ χ : List (BoolRect X Y × O), χ.length ≤ covNum S hS Λ ∧ RelRectCovers χ S Λ := by
  classical
  exact Nat.find_spec (⟨Λ.card, exists_relRectCover_le_card hS Λ⟩ :
    ∃ k, ∃ χ : List (BoolRect X Y × O), χ.length ≤ k ∧ RelRectCovers χ S Λ)

/-- Any valid monochromatic cover `χ` of `Λ` upper-bounds `covNum S hS Λ`. -/
theorem covNum_le {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    {S : CommRel X Y O} (hS : S.IsTotal) {Λ : Finset (X × Y)}
    {χ : List (BoolRect X Y × O)} (hcov : RelRectCovers χ S Λ) :
    covNum S hS Λ ≤ χ.length := by
  classical
  exact Nat.find_min' (⟨Λ.card, exists_relRectCover_le_card hS Λ⟩ :
    ∃ k, ∃ χ : List (BoolRect X Y × O), χ.length ≤ k ∧ RelRectCovers χ S Λ) ⟨χ, le_rfl, hcov⟩

/-- `Cov(∅) = 0`. -/
theorem covNum_empty {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) : covNum S hS ∅ = 0 :=
  Nat.eq_zero_of_le_zero (covNum_le hS (χ := [])
    ⟨fun _ h => by simp at h, fun _ h => absurd h (Finset.notMem_empty _)⟩)

/-- Every nonempty subset `Λ` requires at least `1` monochromatic rectangle (`1 ≤ Cov(Λ)`). -/
theorem covNum_pos {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) {Λ : Finset (X × Y)} (hΛ : Λ.Nonempty) :
    1 ≤ covNum S hS Λ := by
  obtain ⟨χ, hlen, _, hcov⟩ := covNum_spec S hS Λ
  obtain ⟨xy, hxy⟩ := hΛ
  obtain ⟨p, hp, _⟩ := hcov xy hxy
  have h1 : 1 ≤ χ.length := List.length_pos_of_ne_nil (fun hn => by rw [hn] at hp; cases hp)
  omega

/-- Monotonicity of `Cov` under subset inclusion (`A ⊆ B → Cov(A) ≤ Cov(B)`). -/
theorem covNum_mono {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) {A B : Finset (X × Y)} (hAB : A ⊆ B) :
    covNum S hS A ≤ covNum S hS B := by
  obtain ⟨χ, hlen, hm, hcov⟩ := covNum_spec S hS B
  have hcovA : RelRectCovers χ S A := ⟨hm, fun xy hxy => hcov xy (hAB hxy)⟩
  exact le_trans (covNum_le hS hcovA) hlen

/-- Subadditivity of `Cov`: `Cov(A ∪ B) ≤ Cov(A) + Cov(B)`. -/
theorem covNum_subadd {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) (A B : Finset (X × Y)) :
    covNum S hS (A ∪ B) ≤ covNum S hS A + covNum S hS B := by
  obtain ⟨χ₁, hlen₁, hm₁, hcov₁⟩ := covNum_spec S hS A
  obtain ⟨χ₂, hlen₂, hm₂, hcov₂⟩ := covNum_spec S hS B
  have hcovU : RelRectCovers (χ₁ ++ χ₂) S (A ∪ B) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hm₁ p h1
      · exact hm₂ p h2
    · intro xy hxy
      rcases Finset.mem_union.mp hxy with hA | hB
      · obtain ⟨p, hp, hmem⟩ := hcov₁ xy hA
        exact ⟨p, List.mem_append_left _ hp, hmem⟩
      · obtain ⟨p, hp, hmem⟩ := hcov₂ xy hB
        exact ⟨p, List.mem_append_right _ hp, hmem⟩
  have hlenU := covNum_le hS hcovU
  rw [List.length_append] at hlenU
  omega

/-- **Fact 3.4:** `Cov` is a `MonoSubMeasure` over any subset `Σ ⊆ X × Y`. -/
theorem covNum_monoSubMeasure {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal) (U : Finset (X × Y)) :
    MonoSubMeasure U (covNum S hS) where
  empty_zero := covNum_empty S hS
  pos hne _ := covNum_pos S hS hne
  mono hAB _ := covNum_mono S hS hAB
  subadd _ _ := covNum_subadd S hS _ _

/-- Cover number `Cov(S)` of the entire communication problem `S` over finite `X × Y`. -/
noncomputable def covProblem {X Y O : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (S : CommRel X Y O) (hS : S.IsTotal) : Nat :=
  covNum S hS Finset.univ

/-- Direct product `S × T` of two communication problems (`Section 4`). -/
def prodRel {A B O P Q Z : Type} (S : CommRel A B O) (T : CommRel P Q Z) :
    CommRel (A × P) (B × Q) (O × Z) :=
  fun ap bq oz => S ap.1 bq.1 oz.1 ∧ T ap.2 bq.2 oz.2

/-- Product of two total communication problems is total. -/
theorem prodRel_isTotal {A B O P Q Z : Type} {S : CommRel A B O} {T : CommRel P Q Z}
    (hS : S.IsTotal) (hT : T.IsTotal) : (prodRel S T).IsTotal := by
  intro ap bq
  obtain ⟨o, ho⟩ := hS ap.1 bq.1
  obtain ⟨z, hz⟩ := hT ap.2 bq.2
  exact ⟨(o, z), ho, hz⟩

/-- Projection `R|_S := {(a, b) | ∃ p q, ((a, p), (b, q)) ∈ R}` of a rectangle on `(A × P) × (B × Q)`. -/
def rectProjS {A B P Q : Type} [Fintype P] [Fintype Q]
    (R : BoolRect (A × P) (B × Q)) : BoolRect A B :=
  ⟨fun a => decide (∃ p : P, R.A (a, p) = true),
   fun b => decide (∃ q : Q, R.B (b, q) = true)⟩

/-- Projection `R|_T := {(p, q) | ∃ a b, ((a, p), (b, q)) ∈ R}` of a rectangle on `(A × P) × (B × Q)`. -/
def rectProjT {A B P Q : Type} [Fintype A] [Fintype B]
    (R : BoolRect (A × P) (B × Q)) : BoolRect P Q :=
  ⟨fun p => decide (∃ a : A, R.A (a, p) = true),
   fun q => decide (∃ b : B, R.B (b, q) = true)⟩

/-- Exact membership characterization of `rectProjS R`. -/
theorem rectProjS_mem_iff {A B P Q : Type} [Fintype P] [Fintype Q]
    (R : BoolRect (A × P) (B × Q)) (a : A) (b : B) :
    (rectProjS R).mem a b = true ↔ ∃ p : P, ∃ q : Q, R.mem (a, p) (b, q) = true := by
  simp only [rectProjS, BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩; exact ⟨p, q, hp, hq⟩
  · rintro ⟨p, q, hp, hq⟩; exact ⟨⟨p, hp⟩, ⟨q, hq⟩⟩

/-- Exact membership characterization of `rectProjT R`. -/
theorem rectProjT_mem_iff {A B P Q : Type} [Fintype A] [Fintype B]
    (R : BoolRect (A × P) (B × Q)) (p : P) (q : Q) :
    (rectProjT R).mem p q = true ↔ ∃ a : A, ∃ b : B, R.mem (a, p) (b, q) = true := by
  simp only [rectProjT, BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- **Fact 2.8 (Projection Preserves Monochromaticity):** Every `(o, z)`-monochromatic rectangle
`R` for `S × T` projects to an `o`-monochromatic rectangle `R|_S` for `S` and a `z`-monochromatic
rectangle `R|_T` for `T`. -/
theorem prodRel_proj_monochromatic {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    {S : CommRel A B O} {T : CommRel P Q Z}
    {R : BoolRect (A × P) (B × Q)} {o : O} {z : Z}
    (hmono : RelIsMonochromatic R (prodRel S T) (o, z)) :
    RelIsMonochromatic (rectProjS R) S o ∧ RelIsMonochromatic (rectProjT R) T z := by
  constructor
  · intro a b hm
    obtain ⟨p, q, hpq⟩ := (rectProjS_mem_iff R a b).mp hm
    exact (hmono (a, p) (b, q) hpq).1
  · intro p q hm
    obtain ⟨a, b, hab⟩ := (rectProjT_mem_iff R p q).mp hm
    exact (hmono (a, p) (b, q) hab).2

/-- Repaired slice intersection (`[Wu23-E3]`): `R_{(p,q)} := (R ∩ ((A × {p}) × (B × {q})))|_S`,
replacing the paper's `∪` typo and coordinate-projection swap. -/
def rectSliceS {A B P Q : Type} (R : BoolRect (A × P) (B × Q)) (p : P) (q : Q) : BoolRect A B :=
  ⟨fun a => R.A (a, p), fun b => R.B (b, q)⟩

/-- Exact membership in the repaired slice `rectSliceS R p q`. -/
theorem rectSliceS_mem_iff {A B P Q : Type} (R : BoolRect (A × P) (B × Q))
    (p : P) (q : Q) (a : A) (b : B) :
    (rectSliceS R p q).mem a b = true ↔ R.mem (a, p) (b, q) = true := by
  rfl

/-- Every slice `rectSliceS R p q` of an `(o, z)`-monochromatic rectangle `R` for `S × T` is
`o`-monochromatic for `S`. -/
theorem prodRel_sliceS_monochromatic {A B O P Q Z : Type}
    {S : CommRel A B O} {T : CommRel P Q Z}
    {R : BoolRect (A × P) (B × Q)} {o : O} {z : Z}
    (hmono : RelIsMonochromatic R (prodRel S T) (o, z)) (p : P) (q : Q) :
    RelIsMonochromatic (rectSliceS R p q) S o :=
  fun a b hm => (hmono (a, p) (b, q) hm).1

/-- A slice `rectSliceS R p q` is nonempty if and only if `(p, q) ∈ rectProjT R` (`[Wu23-E6]`). -/
theorem rectSliceS_nonempty_iff_mem_projT {A B P Q : Type} [Fintype A] [Fintype B]
    (R : BoolRect (A × P) (B × Q)) (p : P) (q : Q) :
    (∃ a : A, ∃ b : B, (rectSliceS R p q).mem a b = true) ↔
      (rectProjT R).mem p q = true := by
  rw [rectProjT_mem_iff]
  rfl

/-- Definition 3.1 (`δ`-fooling set): a nonempty subset `Λ ⊆ X × Y` such that no monochromatic
rectangle for `S` can cover any subset `Λ̃ ⊆ Λ` of density `|Λ̃| / |Λ| > δ`. -/
def IsDeltaFoolingSet {X Y O : Type} (S : CommRel X Y O)
    (Λ : Finset (X × Y)) (δ : ℝ) : Prop :=
  Λ.Nonempty ∧
  ∀ Λ' ⊆ Λ, δ < (Λ'.card : ℝ) / (Λ.card : ℝ) →
    ∀ (R : BoolRect X Y) (z : O), RelIsMonochromatic R S z →
      ¬ (∀ xy ∈ Λ', R.mem xy.1 xy.2 = true)

/-- **Proposition 3.2:** Every `δ`-fooling set `Λ` with `0 < δ` forces `Cov(Λ) ≥ 1 / δ`. -/
theorem deltaFoolingSet_cov_ge {X Y O : Type} [DecidableEq X] [DecidableEq Y]
    {S : CommRel X Y O} (hS : S.IsTotal) {Λ : Finset (X × Y)} {δ : ℝ}
    (hfool : IsDeltaFoolingSet S Λ δ) (hδ : 0 < δ) :
    (1 : ℝ) / δ ≤ (covNum S hS Λ : ℝ) := by
  classical
  obtain ⟨hΛne, hno_mono⟩ := hfool
  obtain ⟨χ, hlen, hm, hcov⟩ := covNum_spec S hS Λ
  have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛne.card_pos
  have hrect_bound : ∀ p ∈ χ,
      ((Λ.filter (fun xy => p.1.mem xy.1 xy.2)).card : ℝ) ≤ δ * (Λ.card : ℝ) := by
    intro p hp
    let Λ' := Λ.filter (fun xy => p.1.mem xy.1 xy.2)
    by_contra hgt
    have hgt' : δ < (Λ'.card : ℝ) / (Λ.card : ℝ) := (lt_div_iff₀ hΛpos).mpr (lt_of_not_ge hgt)
    exact hno_mono Λ' (Finset.filter_subset _ _) hgt' p.1 p.2 (hm p hp) fun xy hxy =>
      (Finset.mem_filter.mp hxy).2
  have hcover_sum : (Λ.card : ℝ) ≤
      ∑ i : Fin χ.length, ((Λ.filter (fun xy => (χ[i]).1.mem xy.1 xy.2)).card : ℝ) := by
    have hpt : (Λ.card : ℝ) = ∑ _xy ∈ Λ, (1 : ℝ) := by simp
    rw [hpt]
    have hle_pt : ∑ _xy ∈ Λ, (1 : ℝ) ≤
        ∑ xy ∈ Λ, ∑ i : Fin χ.length, if (χ[i]).1.mem xy.1 xy.2 = true then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun xy hxy => ?_
      obtain ⟨p, hp, hpm⟩ := hcov xy hxy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hterm : (1 : ℝ) ≤
          if (χ[i]).1.mem xy.1 xy.2 = true then (1 : ℝ) else 0 := by simp [hpm]
      have hsub := Finset.single_le_sum (f := fun j : Fin χ.length =>
          if (χ[j]).1.mem xy.1 xy.2 = true then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨i, hi⟩)
      exact le_trans hterm hsub
    refine le_trans hle_pt ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq : (∑ xy ∈ Λ, if (χ[i]).1.mem xy.1 xy.2 = true then (1 : ℝ) else 0) =
        ((Λ.filter (fun xy => (χ[i]).1.mem xy.1 xy.2)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [heq]
  have hsum_le : ∑ i : Fin χ.length,
      ((Λ.filter (fun xy => (χ[i]).1.mem xy.1 xy.2)).card : ℝ) ≤
      (χ.length : ℝ) * (δ * (Λ.card : ℝ)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin χ.length))) =>
      hrect_bound (χ[i]) (List.getElem_mem i.isLt)
    simpa using this
  have hcard_le : (Λ.card : ℝ) ≤ (χ.length : ℝ) * (δ * (Λ.card : ℝ)) :=
    le_trans hcover_sum hsum_le
  have h1 : (1 : ℝ) ≤ (χ.length : ℝ) * δ := by
    nlinarith
  have hdiv : (1 : ℝ) / δ ≤ (χ.length : ℝ) := (div_le_iff₀ hδ).mpr h1
  exact le_trans hdiv (by exact_mod_cast hlen)

/-- `[Wu23-E6]` Boundary lemma: whenever `1 ≤ δ`, every nonempty `Λ` is vacuously a
`δ`-fooling set for any communication relation `S` because no subset `Λ̃ ⊆ Λ` can have
`|Λ̃| / |Λ| > 1`. -/
theorem vacuous_deltaFoolingSet_of_one_le {X Y O : Type} (S : CommRel X Y O)
    {Λ : Finset (X × Y)} (hΛ : Λ.Nonempty) {δ : ℝ} (hδ : 1 ≤ δ) :
    IsDeltaFoolingSet S Λ δ := by
  refine ⟨hΛ, fun Λ' hsub hgt _ _ _ _ => ?_⟩
  have hle : (Λ'.card : ℝ) / (Λ.card : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hΛ.card_pos)]
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- **Proposition 3.7 (Exact `Nat.clog 2` Fortification of Cover Number, `[Wu23-E5]`):** For
any total communication problem `S` on finite `X × Y` with `2 ≤ |X| · |Y|`, setting
`c := Nat.clog 2 (|X| · |Y|)` produces a `δ`-fooling set `Λ` with `δ = 16 · c / Cov(S)`. -/
theorem fortification_of_cover_number_clog {X Y O : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal)
    (hXY : 2 ≤ Fintype.card X * Fintype.card Y) :
    let c := Nat.clog 2 (Fintype.card X * Fintype.card Y)
    ∃ Λ : Finset (X × Y), Λ.Nonempty ∧
      (∀ Λ' ⊆ Λ, Λ'.card * covProblem S hS ≤ 16 * c * Λ.card * covNum S hS Λ') ∧
      IsDeltaFoolingSet S Λ ((16 * (c : ℝ)) / (covProblem S hS : ℝ)) := by
  intro c
  have hcard_eq : (Finset.univ : Finset (X × Y)).card = Fintype.card X * Fintype.card Y := by
    simp [Finset.card_univ, Fintype.card_prod]
  have hcard : 2 ≤ (Finset.univ : Finset (X × Y)).card := by rw [hcard_eq]; exact hXY
  have hm := covNum_monoSubMeasure S hS Finset.univ
  obtain ⟨Λ, _, hΛ_ne, _, _, hfort⟩ := general_fortification_clog hm hcard
  have hfort' : ∀ Λ' ⊆ Λ, Λ'.card * covProblem S hS ≤ 16 * c * Λ.card * covNum S hS Λ' := by
    intro Λ' hsub
    have hf := hfort Λ' hsub
    rw [hcard_eq] at hf
    exact hf
  have hcov_pos : 0 < covProblem S hS := by
    apply covNum_pos S hS
    exact Finset.card_pos.mp (by omega)
  refine ⟨Λ, hΛ_ne, hfort', hΛ_ne, ?_⟩
  intro Λ' hΛ'_sub hgt R z hmono hcovers
  have hcov1 : covNum S hS Λ' ≤ 1 := by
    refine covNum_le hS (χ := [(R, z)]) ?_
    refine ⟨fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hmono, ?_⟩
    intro xy hxy
    exact ⟨(R, z), List.mem_singleton_self _, hcovers xy hxy⟩
  have hfortR : ((Λ'.card : ℝ) * (covProblem S hS : ℝ)) ≤
      (16 * (c : ℝ) * (Λ.card : ℝ)) * (covNum S hS Λ' : ℝ) := by
    exact_mod_cast hfort' Λ' hΛ'_sub
  have hcov1R : (covNum S hS Λ' : ℝ) ≤ 1 := by exact_mod_cast hcov1
  have h1 : (Λ'.card : ℝ) * (covProblem S hS : ℝ) ≤ 16 * (c : ℝ) * (Λ.card : ℝ) := by
    have hnn : 0 ≤ 16 * (c : ℝ) * (Λ.card : ℝ) := by positivity
    nlinarith
  have hΛposR : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ_ne.card_pos
  have hcovposR : (0 : ℝ) < (covProblem S hS : ℝ) := Nat.cast_pos.mpr hcov_pos
  have hgt' : 16 * (c : ℝ) * (Λ.card : ℝ) < (Λ'.card : ℝ) * (covProblem S hS : ℝ) := by
    rw [lt_div_iff₀ hΛposR] at hgt
    have hgt2 : (16 * (c : ℝ) / (covProblem S hS : ℝ)) * (Λ.card : ℝ) * (covProblem S hS : ℝ) <
        ((Λ'.card : ℝ)) * (covProblem S hS : ℝ) :=
      mul_lt_mul_of_pos_right hgt hcovposR
    have heq : (16 * (c : ℝ) / (covProblem S hS : ℝ)) * (Λ.card : ℝ) * (covProblem S hS : ℝ) =
        16 * (c : ℝ) * (Λ.card : ℝ) := by field_simp [ne_of_gt hcovposR]
    linarith
  linarith

/-- **Proposition 3.7 (Real `log₂(|X||Y|)` Fortification of Cover Number):** For any total
communication problem `S` on finite `X × Y` with `2 ≤ |X| · |Y|`, there exists a `δ`-fooling
set `Λ ⊆ X × Y` with `δ = 16 · log₂(|X| · |Y|) / Cov(S)` satisfying
`Cov(Λ') ≥ (|Λ'| / |Λ|) · Cov(S) / (16 · log₂(|X| · |Y|))` for all `Λ' ⊆ Λ`. -/
theorem fortification_of_cover_number_real {X Y O : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (S : CommRel X Y O) (hS : S.IsTotal)
    (hXY : 2 ≤ Fintype.card X * Fintype.card Y) :
    ∃ Λ : Finset (X × Y), Λ.Nonempty ∧
      (∀ Λ' ⊆ Λ,
        ((Λ'.card : ℝ) / (Λ.card : ℝ)) * (covProblem S hS : ℝ) /
          (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) ≤
            (covNum S hS Λ' : ℝ)) ∧
      IsDeltaFoolingSet S Λ
        ((16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) /
          (covProblem S hS : ℝ)) := by
  have hcard_nat : (Finset.univ : Finset (X × Y)).card = Fintype.card X * Fintype.card Y := by
    simp [Finset.card_univ, Fintype.card_prod]
  have hcard : 2 ≤ (Finset.univ : Finset (X × Y)).card := by rw [hcard_nat]; exact hXY
  have huniv_ne : (Finset.univ : Finset (X × Y)).Nonempty := Finset.card_pos.mp (by omega)
  have hm := (covNum_monoSubMeasure S hS Finset.univ).toReal huniv_ne
  obtain ⟨Λ, _, hΛ_ne, _, _, _, hfort⟩ := general_fortification_real hm hcard
  have hcard_eq : ((Finset.univ : Finset (X × Y)).card : ℝ) =
      ((Fintype.card X * Fintype.card Y : Nat) : ℝ) := by
    exact_mod_cast hcard_nat
  rw [hcard_eq] at hfort
  have hfort' : ∀ Λ' ⊆ Λ,
      ((Λ'.card : ℝ) / (Λ.card : ℝ)) * (covProblem S hS : ℝ) /
        (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) ≤
          (covNum S hS Λ' : ℝ) := fun Λ' hsub => hfort Λ' hsub
  refine ⟨Λ, hΛ_ne, hfort', hΛ_ne, ?_⟩
  intro Λ' hΛ'_sub hgt R z hmono hcovers
  have hcov1 : covNum S hS Λ' ≤ 1 := by
    refine covNum_le hS (χ := [(R, z)]) ?_
    refine ⟨fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hmono, ?_⟩
    intro xy hxy
    exact ⟨(R, z), List.mem_singleton_self _, hcovers xy hxy⟩
  have hcov1R : (covNum S hS Λ' : ℝ) ≤ 1 := by exact_mod_cast hcov1
  have hXYR2 : (2 : ℝ) ≤ ((Fintype.card X * Fintype.card Y : Nat) : ℝ) := by exact_mod_cast hXY
  have hlog_pos : 0 < Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hXYR2
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hcov_pos : (0 : ℝ) < (covProblem S hS : ℝ) :=
    Nat.cast_pos.mpr (covNum_pos S hS huniv_ne)
  have hf := hfort' Λ' hΛ'_sub
  have h1lt : 1 < (covNum S hS Λ' : ℝ) := by
    have hmul : (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) /
        (covProblem S hS : ℝ) * (covProblem S hS : ℝ) /
        (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) <
        ((Λ'.card : ℝ) / (Λ.card : ℝ)) * (covProblem S hS : ℝ) /
        (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) := by
      refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hgt hcov_pos) (by positivity)
    have hid : (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) /
        (covProblem S hS : ℝ) * (covProblem S hS : ℝ) /
        (16 * Real.logb 2 ((Fintype.card X * Fintype.card Y : Nat) : ℝ)) = 1 := by
      field_simp [ne_of_gt hcov_pos, ne_of_gt hlog_pos]
    linarith
  linarith

/-- Two-bit equality function `EQ₂ : Bool → Bool → Bool`. -/
def eq2Fn (a b : Bool) : Bool := a == b

/-- Two-bit inequality function `NEQ₂ : Bool → Bool → Bool`. -/
def neq2Fn (a b : Bool) : Bool := a != b

/-- The `agree(S₁, S₂)` disjunction relation from `TR22-114` `v1` Section 5 (deleted in
`arXiv:2208.07730v2`): a pair `((a₁, a₂), (b₁, b₂))` accepts color `z` iff `S₁ a₁ b₁ z` or
`S₂ a₂ b₂ z` holds. -/
def agreeRel {A₁ B₁ A₂ B₂ O : Type} (S₁ : CommRel A₁ B₁ O) (S₂ : CommRel A₂ B₂ O) :
    CommRel (A₁ × A₂) (B₁ × B₂) O :=
  fun ap bq z => S₁ ap.1 bq.1 z ∨ S₂ ap.2 bq.2 z

/-- Explicit diagonal rectangle `{(0,0), (1,1)} × {(0,0), (1,1)}` on `(Bool × Bool) × (Bool × Bool)`
serving as the `v1` Section 5 `agree` counterexample. -/
def agreeCounterexampleRect : BoolRect (Bool × Bool) (Bool × Bool) :=
  ⟨fun p => p.1 == p.2, fun q => q.1 == q.2⟩

/-- **Refutation of `TR22-114` `v1` Section 5 `agree` Claim (`[Wu23-E1]`):**
For `S₁ = EQ₂` and `S₂ = NEQ₂`, `agreeCounterexampleRect` is `true`-monochromatic for
`agreeRel (fnRel eq2Fn) (fnRel neq2Fn)` (and has `agree` violation `0` on the `EQ × NEQ`
anti-diagonal), YET neither coordinate projection `rectProjS agreeCounterexampleRect` nor
`rectProjT agreeCounterexampleRect` is monochromatic for `S₁` or `S₂` (indeed both cover pairs
with output `true` and output `false`), explaining why `arXiv:2208.07730v2` replaced `v1` §5 with
sub-rectangle product projections (`Fact 2.8`) and joint-entropy fortification. -/
theorem tr22_114_v1_agree_refutation :
    RelIsMonochromatic agreeCounterexampleRect (agreeRel (fnRel eq2Fn) (fnRel neq2Fn)) true ∧
    (∀ b : Bool, ¬ RelIsMonochromatic (rectProjS agreeCounterexampleRect) (fnRel eq2Fn) b) ∧
    (∀ b : Bool, ¬ RelIsMonochromatic (rectProjT agreeCounterexampleRect) (fnRel neq2Fn) b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hm
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp [agreeCounterexampleRect, BoolRect.mem, agreeRel, fnRel, eq2Fn, neq2Fn] at hm ⊢
  · intro b hb
    have h00 : (rectProjS agreeCounterexampleRect).mem false false = true := by decide
    have h01 : (rectProjS agreeCounterexampleRect).mem false true = true := by decide
    have h1 := hb false false h00
    have h2 := hb false true h01
    cases b <;> simp [fnRel, eq2Fn] at h1 h2
  · intro b hb
    have h00 : (rectProjT agreeCounterexampleRect).mem false false = true := by decide
    have h01 : (rectProjT agreeCounterexampleRect).mem false true = true := by decide
    have h1 := hb false false h00
    have h2 := hb false true h01
    cases b <;> simp [fnRel, neq2Fn] at h1 h2

end CommunicationCoverAndFooling

end PNP.Wu23FortificationCore
