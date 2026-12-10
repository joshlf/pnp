/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FMT21FormulaBalanceAndFixingCore
import PNP.Hastad98FormulaShrinkCore
import PNP.KRWBlockCompositionCore

/-!
# Hiding Projections and Disjoint-Block Joins (`FMT '21`, §§4–5)

This module formalizes finite product distributions on `FinDist`, `(q₀, q₁)`-hiding
random projections, the hiding-to-fixing conversion, and disjoint-block joins from
Yuval Filmus, Or Meir, and Avishay Tal, *Shrinkage under Random Projections, and Cubic
Formula Lower Bounds for `AC⁰`* (*ITCS 2021*,
https://doi.org/10.4230/LIPIcs.ITCS.2021.89 ; ECCC TR20-180,
https://eccc.weizmann.ac.il/report/2020/180/ ):

1. **Product Distributions & Hiding Projections (`Section 1`, `§4`):**
   - Equips `FinDist` with Dirac point masses (`FinDist.dirac`), independent binary
     products (`FinDist.prod`), finite indexed products (`FinDist.pi`), and uniform
     distributions (`FinDist.uniformOn`) together with `probOf_prod`, `probOf_uniformOn`,
     `probOf_congr_iff`, and `expect_mapDist`.
   - Defines `(q₀, q₁)`-hiding projections `IsHidingProj` (`Def 4.1`), proves
     `Claim 4.8` (`fmt21_claim4_8_hiding_event`), constructs `Example 4.2` (`m = 1`
     `(1/n)`-hiding), and constructs an explicit `n = 4, m = 2` counterexample
     `fmt21_ex43_not_hiding` refuting the uniform distinct-pair claim of `Example 4.3`
     (`1/3 > 1/4`).
   - Proves `Lemma 4.4` and `Remark 4.9` (`fmt21_lemma4_4_hiding_to_fixing`),
     `Theorem 4.5` (`fmt21_thm4_5_hiding_shrinkage`), and `Corollary 4.6`
     (`fmt21_cor4_6_hiding_shrinkage`, `fmt21_cor4_6_combined`) using
     `x + √x ≤ 2x + 1`.
2. **Disjoint-Block Projection Joins (`Section 2`, `§5`):**
   - Defines binary join `projJoin` (`Def 5.1`) and proves closure under both
     `IsFixingProj` (`Lemma 5.2`) and `IsHidingProj` (`Lemma 5.3`).
   - Defines `m`-fold block join `blockProjJoin` (`π^m`), proves exact parameter
     preservation (`blockProjJoin_isHiding`), single-variable-per-position support
     (`blockProjJoin_maxVars_one`, enabling the `Remark 4.9` factor `m`), and
     `minLeafSize f ≤ minLeafSize ((f ⋄ g)|_{π^m})` whenever every inner slice
     restriction stays non-constant.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PNP.FMT21FormulaBalanceAndFixingCore

/-- Point-mass (Dirac) distribution concentrated on `a₀ : α`. -/
def FinDist.dirac {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : FinDist α where
  prob a := if a = a₀ then 1 else 0
  nonneg a := by by_cases h : a = a₀ <;> simp [h]
  sum_eq_one := by simp

/-- Independent product distribution of `D₁ : FinDist α` and `D₂ : FinDist β`. -/
def FinDist.prod {α β : Type*} [Fintype α] [Fintype β]
    (D₁ : FinDist α) (D₂ : FinDist β) : FinDist (α × β) where
  prob p := D₁.prob p.1 * D₂.prob p.2
  nonneg p := mul_nonneg (D₁.nonneg p.1) (D₂.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h : ∑ a : α, ∑ b : β, D₁.prob a * D₂.prob b =
        (∑ a : α, D₁.prob a) * (∑ b : β, D₂.prob b) :=
      (Finset.sum_mul_sum Finset.univ Finset.univ D₁.prob D₂.prob).symm
    rw [h, D₁.sum_eq_one, D₂.sum_eq_one, mul_one]

/-- Independent finite-indexed product distribution on `∀ j : ι, α j`. -/
def FinDist.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (D : ∀ j : ι, FinDist (α j)) : FinDist (∀ j : ι, α j) where
  prob r := ∏ j : ι, (D j).prob (r j)
  nonneg r := Finset.prod_nonneg (fun j _ => (D j).nonneg (r j))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun j a => (D j).prob a)]
    apply Finset.prod_eq_one
    intro j _
    exact (D j).sum_eq_one

/-- Pointwise value equal to singleton `probOf`. -/
theorem FinDist.prob_eq_probOf {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist α) (a₀ : α) : D.prob a₀ = D.probOf (fun a => a = a₀) := by
  unfold FinDist.probOf
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ hne; simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- `probOf` is invariant under pointwise equivalence of decidable predicates. -/
theorem FinDist.probOf_congr_iff {α : Type*} [Fintype α] (D : FinDist α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    D.probOf P = D.probOf Q := by
  unfold FinDist.probOf
  apply Finset.sum_congr rfl
  intro a _
  by_cases hP : P a
  · have hQ := (h a).mp hP
    simp only [hP, hQ, ↓reduceIte]
  · have hQ := mt (h a).mpr hP
    simp only [hP, hQ, ↓reduceIte]

/-- `probOf` on an independent product expands as the iterated expectation over the first factor. -/
theorem FinDist.probOf_prod {α β : Type*} [Fintype α] [Fintype β]
    (D₁ : FinDist α) (D₂ : FinDist β) (P : α × β → Prop) [DecidablePred P] :
    (D₁.prod D₂).probOf P =
      ∑ a : α, D₁.prob a * D₂.probOf (fun b => P (a, b)) := by
  unfold FinDist.probOf FinDist.prod
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : P (a, b) <;> simp [h]

/-- `expect` on a mapped distribution equals the pre-composed expectation. -/
theorem FinDist.expect_mapDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FinDist α) (g : α → β) (F : β → ℚ) :
    (D.mapDist g).expect F = D.expect (fun a => F (g a)) := by
  unfold FinDist.expect FinDist.mapDist
  have h1 : ∑ b : β, (∑ a : α, if g a = b then D.prob a else 0) * F b =
      ∑ b : β, ∑ a : α, if g a = b then D.prob a * F (g a) else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : g a = b
    · subst h; simp
    · simp [h]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hne; simp [Ne.symm hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Uniform distribution over a nonempty `Finset α`. -/
def FinDist.uniformOn {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : FinDist α where
  prob a := if a ∈ S then (1 : ℚ) / (S.card : ℚ) else 0
  nonneg a := by
    by_cases h : a ∈ S
    · simp only [h, ↓reduceIte]; positivity
    · simp [h]
  sum_eq_one := by
    have hflt : (∑ a : α, if a ∈ S then (1 : ℚ) / (S.card : ℚ) else 0) =
        ∑ _a ∈ S, (1 : ℚ) / (S.card : ℚ) := by
      rw [← Finset.sum_filter (p := fun a => a ∈ S)]
      have hsub : Finset.univ.filter (fun a => a ∈ S) = S := by ext a; simp
      rw [hsub]
    rw [hflt, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℚ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    field_simp

/-- `probOf` under a uniform distribution equals the filtered cardinality ratio. -/
theorem FinDist.probOf_uniformOn {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (P : α → Prop) [DecidablePred P] :
    (FinDist.uniformOn S hS).probOf P = ((S.filter P).card : ℚ) / (S.card : ℚ) := by
  unfold FinDist.probOf FinDist.uniformOn
  have hconv : (∑ a : α, if P a then (if a ∈ S then (1 : ℚ) / (S.card : ℚ) else 0) else 0) =
      ∑ a : α, if a ∈ S ∧ P a then (1 : ℚ) / (S.card : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h1 : P a <;> by_cases h2 : a ∈ S <;> simp [h1, h2]
  have hs : Finset.univ.filter (fun a : α => a ∈ S ∧ P a) = S.filter P := by
    ext a; simp
  rw [hconv, ← Finset.sum_filter (p := fun a => a ∈ S ∧ P a), hs,
    Finset.sum_const, nsmul_eq_mul, mul_one_div]

end PNP.FMT21FormulaBalanceAndFixingCore

namespace PNP.FMT21HidingProjectionBase

open PNP.FiniteSearch (Assignment)
open PNP.Hastad98FormulaShrinkCore
  (DMFormula minLeafSize exists_minimal_dmFormula minLeafSize_le_leafSize
   minLeafSize_congr minLeafSize_const minLeafSize_eq_zero_iff minLeafSize_eq_one_iff)
open PNP.KRWBlockCompositionCore
  (NonConstant blockIdx blockOff blockCoord blockIdx_blockCoord blockOff_blockCoord
   blockCoord_blockIdx_blockOff blockSlice blockJoin blockSlice_blockJoin
   blockJoin_blockSlice blockComp)
open PNP.FMT21FormulaBalanceAndFixingCore
  (FinDist ProjAtom Projection IsFixingProj
   fmt21_thm3_6_fixing_shrinkage fmt21_cor3_7_fixing_shrinkage_general)

/-! ## Section 1: Hiding Projections, Examples, and Lemma 4.4 (`§4`) -/

section HidingProjections

/-- `(q₀, q₁)`-hiding random projection (`TR20-180 Def 4.1`): for every target projection `π₀`,
bit `σ`, input index `i`, and formal variable `j`,
`Pr[π(x_i) ∈ {y_j, ¬y_j} ∧ π_{y_j ← σ} = π₀] ≤ q_σ * Pr[π_{y_j ← σ} = π₀]`. -/
def IsHidingProj {n m : Nat} (π : FinDist (Projection n m)) (q0 q1 : ℚ) : Prop :=
  0 ≤ q0 ∧ 0 ≤ q1 ∧
  ∀ (π₀ : Projection n m) (σ : Bool) (i : Fin n) (j : Fin m),
    π.probOf (fun p => (p i).var? = some j ∧ p.substVar j σ = π₀) ≤
      (if σ then q1 else q0) * π.probOf (fun p => p.substVar j σ = π₀)

/-- Conditional-probability equivalence for `IsHidingProj` (`Pr[π(x_i) ∈ {y_j, ¬y_j} | ...] ≤ q_σ`
whenever `Pr[π_{y_j ← σ} = π₀] > 0`). -/
theorem isHidingProj_iff_condProb {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ} :
    IsHidingProj π q0 q1 ↔
      0 ≤ q0 ∧ 0 ≤ q1 ∧
      ∀ (π₀ : Projection n m) (σ : Bool) (i : Fin n) (j : Fin m),
        0 < π.probOf (fun p => p.substVar j σ = π₀) →
        π.condProb (fun p => (p i).var? = some j) (fun p => p.substVar j σ = π₀) ≤
          if σ then q1 else q0 := by
  constructor
  · rintro ⟨hq0, hq1, h⟩
    refine ⟨hq0, hq1, fun π₀ σ i j hpos => ?_⟩
    unfold FinDist.condProb
    exact (div_le_iff₀ hpos).mpr (h π₀ σ i j)
  · rintro ⟨hq0, hq1, h⟩
    refine ⟨hq0, hq1, fun π₀ σ i j => ?_⟩
    by_cases hpos : 0 < π.probOf (fun p => p.substVar j σ = π₀)
    · have hc := h π₀ σ i j hpos
      unfold FinDist.condProb at hc
      exact (div_le_iff₀ hpos).mp hc
    · have hz : π.probOf (fun p => p.substVar j σ = π₀) = 0 :=
        le_antisymm (le_of_not_gt hpos) (π.probOf_nonneg _)
      have hlhs : π.probOf (fun p => (p i).var? = some j ∧ p.substVar j σ = π₀) = 0 :=
        le_antisymm (le_trans (π.probOf_mono (fun _ hx => hx.2)) (le_of_eq hz))
          (π.probOf_nonneg _)
      rw [hlhs, hz, mul_zero]

/-- **Claim 4.8 (`TR20-180` Appendix A):** If `π` is `(q₀, q₁)`-hiding and `D` is any
independent distribution indexing projection families `E : α → Projection n m → Prop`, then
`Pr[π(x_i) ∈ {y_j, ¬y_j} ∧ π_{y_j ← σ} ∈ E(r)] ≤ q_σ * Pr[π_{y_j ← σ} ∈ E(r)]`. -/
theorem fmt21_claim4_8_hiding_event {α : Type*} [Fintype α] {n m : Nat}
    (D : FinDist α) (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hhide : IsHidingProj π q0 q1) (E : α → Projection n m → Prop) [∀ r q, Decidable (E r q)]
    (σ : Bool) (i : Fin n) (j : Fin m) :
    (D.prod π).probOf (fun rp => (rp.2 i).var? = some j ∧ E rp.1 (rp.2.substVar j σ)) ≤
      (if σ then q1 else q0) *
        (D.prod π).probOf (fun rp => E rp.1 (rp.2.substVar j σ)) := by
  rw [FinDist.probOf_prod, FinDist.probOf_prod, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have hsingle : π.probOf (fun p => (p i).var? = some j ∧ E r (p.substVar j σ)) ≤
      (if σ then q1 else q0) * π.probOf (fun p => E r (p.substVar j σ)) := by
    let gL : Projection n m → Option (Projection n m) :=
      fun p => if (p i).var? = some j then some (p.substVar j σ) else none
    let gR : Projection n m → Option (Projection n m) := fun p => some (p.substVar j σ)
    have hsplitL : π.probOf (fun p => (p i).var? = some j ∧ E r (p.substVar j σ)) =
        ∑ π₀ : Projection n m, if E r π₀
          then π.probOf (fun p => (p i).var? = some j ∧ p.substVar j σ = π₀) else 0 := by
      have hf := π.probOf_option_fiber gL (fun π₀ => E r π₀)
      have hl : π.probOf (fun p => (p i).var? = some j ∧ E r (p.substVar j σ)) =
          π.probOf (fun p => ∃ π₀, gL p = some π₀ ∧ E r π₀) := by
        apply π.probOf_congr_iff
        intro p
        by_cases h1 : (p i).var? = some j <;> simp [gL, h1]
      rw [hl, hf]
      apply Finset.sum_congr rfl
      intro π₀ _
      by_cases hE : E r π₀
      · simp only [hE, ↓reduceIte]
        apply π.probOf_congr_iff
        intro p
        by_cases h1 : (p i).var? = some j <;> simp [gL, h1]
      · simp [hE]
    have hsplitR : π.probOf (fun p => E r (p.substVar j σ)) =
        ∑ π₀ : Projection n m, if E r π₀
          then π.probOf (fun p => p.substVar j σ = π₀) else 0 := by
      have hf := π.probOf_option_fiber gR (fun π₀ => E r π₀)
      have hl : π.probOf (fun p => E r (p.substVar j σ)) =
          π.probOf (fun p => ∃ π₀, gR p = some π₀ ∧ E r π₀) := by
        apply π.probOf_congr_iff
        intro p; simp [gR]
      rw [hl, hf]
      apply Finset.sum_congr rfl
      intro π₀ _
      by_cases hE : E r π₀
      · simp only [hE, ↓reduceIte]
        apply π.probOf_congr_iff
        intro p; simp [gR]
      · simp [hE]
    rw [hsplitL, hsplitR, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro π₀ _
    by_cases hE : E r π₀
    · simp only [hE, ↓reduceIte]
      exact hhide.2.2 π₀ σ i j
    · simp [hE]
  calc D.prob r * π.probOf (fun p => (p i).var? = some j ∧ E r (p.substVar j σ))
      ≤ D.prob r * ((if σ then q1 else q0) * π.probOf (fun p => E r (p.substVar j σ))) :=
        mul_le_mul_of_nonneg_left hsingle (D.nonneg r)
    _ = (if σ then q1 else q0) * (D.prob r * π.probOf (fun p => E r (p.substVar j σ))) := by ring

/-- Seed type for `TR20-180 Example 4.2` (`m = 1`): uniform `(i₀, τ, bits)`. -/
abbrev Ex42Seed (n : Nat) := Fin n × Bool × Assignment n

/-- Projection determined by an `Example 4.2` seed. -/
def ex42Map {n : Nat} (s : Ex42Seed n) : Projection n 1 :=
  fun k => if k = s.1 then .pvar 0 s.2.1 else .const (s.2.2 k)

/-- Random projection of `TR20-180 Example 4.2` (`m = 1` hidden variable, uniform index
`i₀ ∈ [n]`, random polarity `τ`, random bits elsewhere). -/
def ex42Proj (n : Nat) (hn : 0 < n) : FinDist (Projection n 1) :=
  (FinDist.uniformOn (Finset.univ : Finset (Ex42Seed n))
    ⟨⟨⟨0, hn⟩, false, fun _ => false⟩, Finset.mem_univ _⟩).mapDist ex42Map

private lemma ite_const_eq {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = (if Q then a else b) := by
  split_ifs with hP hQ hQ'
  · rfl
  · exact absurd (h.mp hP) hQ
  · exact absurd (h.mpr hQ') hP
  · rfl

private theorem prod_bool_bit_match {n : Nat} (S : Finset (Fin n)) (b : Assignment n) :
    (∑ bits : Assignment n,
      (if ∀ k : Fin n, k ∉ S → bits k = b k then (1 : ℚ) else 0)) =
      (2 : ℚ) ^ S.card := by
  have hind : ∀ bits : Assignment n,
      (if ∀ k : Fin n, k ∉ S → bits k = b k then (1 : ℚ) else 0) =
      ∏ k : Fin n, (if k ∈ S ∨ bits k = b k then (1 : ℚ) else 0) := by
    intro bits
    by_cases h : ∀ k : Fin n, k ∉ S → bits k = b k
    · have h1 : (if ∀ k : Fin n, k ∉ S → bits k = b k then (1 : ℚ) else 0) = 1 := by
        split_ifs
        rfl
      rw [h1]
      symm
      apply Finset.prod_eq_one
      intro k _
      by_cases hk : k ∈ S
      · simp [hk]
      · simp [hk, h k hk]
    · have h0 : (if ∀ k : Fin n, k ∉ S → bits k = b k then (1 : ℚ) else 0) = 0 := by
        split_ifs
        rfl
      rw [h0]
      push Not at h
      obtain ⟨k₀, hk₀S, hk₀ne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀S, hk₀ne])
  simp_rw [hind, ← Fintype.prod_sum (fun k bit => if k ∈ S ∨ bit = b k then (1 : ℚ) else 0)]
  have hcol : ∀ k : Fin n,
      (∑ bit : Bool, if k ∈ S ∨ bit = b k then (1 : ℚ) else 0) = if k ∈ S then 2 else 1 := by
    intro k
    rw [Fintype.sum_bool]
    by_cases hk : k ∈ S
    · simp [hk]; norm_num
    · cases b k <;> simp [hk]
  have hf : Finset.univ.filter (fun k : Fin n => k ∈ S) = S := by ext k; simp
  simp_rw [hcol]
  rw [Finset.prod_ite, hf, Finset.prod_const, Finset.prod_const, one_pow, mul_one]

/-- **`Example 4.2` (`TR20-180`):** For `n ≥ 1`, `ex42Proj n hn` is `(1/n, 1/n)`-hiding. -/
theorem fmt21_ex42_hiding {n : Nat} (hn : 0 < n) :
    IsHidingProj (ex42Proj n hn) ((1 : ℚ) / (n : ℚ)) ((1 : ℚ) / (n : ℚ)) := by
  have hqnn : (0 : ℚ) ≤ (1 : ℚ) / (n : ℚ) := by positivity
  refine ⟨hqnn, hqnn, fun π₀ σ i j => ?_⟩
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hconst : ∀ k : Fin n, ∃ c : Bool, π₀ k = .const c
  · let b : Assignment n := fun k => match π₀ k with | .const c => c | .pvar _ _ => false
    have hπ₀_eq : π₀ = fun k => .const (b k) := by
      funext k
      obtain ⟨c, hc⟩ := hconst k
      simp [b, hc]
    let U := FinDist.uniformOn (Finset.univ : Finset (Ex42Seed n))
      ⟨⟨⟨0, hn⟩, false, fun _ => false⟩, Finset.mem_univ _⟩
    have hL : (ex42Proj n hn).probOf (fun p => (p i).var? = some 0 ∧ p.substVar 0 σ = π₀) =
        U.probOf (fun s => (ex42Map s i).var? = some 0 ∧ (ex42Map s).substVar 0 σ = π₀) := by
      unfold ex42Proj
      exact FinDist.probOf_mapDist U ex42Map _
    have hR : (ex42Proj n hn).probOf (fun p => p.substVar 0 σ = π₀) =
        U.probOf (fun s => (ex42Map s).substVar 0 σ = π₀) := by
      unfold ex42Proj
      exact FinDist.probOf_mapDist U ex42Map _
    have hcond_seed : ∀ (i₀ : Fin n) (τ : Bool) (bits : Assignment n),
        (ex42Map (i₀, τ, bits)).substVar 0 σ = π₀ ↔
          τ = (if σ then b i₀ else !b i₀) ∧ ∀ k : Fin n, k ∉ ({i₀} : Finset (Fin n)) →
            bits k = b k := by
      intro i₀ τ bits
      constructor
      · intro heq
        have hi0 := congrArg (fun p => p i₀) heq
        rw [hπ₀_eq] at hi0
        dsimp only [Projection.substVar, ex42Map] at hi0
        simp only [↓reduceIte, ProjAtom.substVar, ProjAtom.const.injEq] at hi0
        have hτ : τ = if σ then b i₀ else !b i₀ := by
          cases σ <;> cases τ <;> cases hbi : b i₀ <;> simp_all
        refine ⟨hτ, fun k hk => ?_⟩
        have hkne : k ≠ i₀ := by simpa using hk
        have hkk := congrArg (fun p => p k) heq
        rw [hπ₀_eq] at hkk
        dsimp only [Projection.substVar, ex42Map] at hkk
        simp only [hkne, ↓reduceIte, ProjAtom.substVar, ProjAtom.const.injEq] at hkk
        exact hkk
      · rintro ⟨hτ, hbits⟩
        rw [hπ₀_eq]
        funext k
        dsimp only [Projection.substVar, ex42Map]
        by_cases hk : k = i₀
        · subst hk
          simp only [↓reduceIte, ProjAtom.substVar, ProjAtom.const.injEq, hτ]
          cases σ <;> cases b k <;> simp
        · have hk' : k ∉ ({i₀} : Finset (Fin n)) := by simpa using hk
          simp only [hk, ↓reduceIte, ProjAtom.substVar, ProjAtom.const.injEq]
          exact hbits k hk'
    let w : ℚ := 1 / (Fintype.card (Ex42Seed n) : ℚ)
    have hcount_i0 : ∀ i₀ : Fin n,
        (∑ τ : Bool, ∑ bits : Assignment n,
          if (ex42Map (i₀, τ, bits)).substVar 0 σ = π₀ then w else 0) = 2 * w := by
      intro i₀
      have hsub : ∀ τ : Bool, ∀ bits : Assignment n,
          (if (ex42Map (i₀, τ, bits)).substVar 0 σ = π₀ then w else 0) =
            (if τ = (if σ then b i₀ else !b i₀) ∧
                ∀ k : Fin n, k ∉ ({i₀} : Finset (Fin n)) → bits k = b k then w else 0) :=
        fun τ bits => ite_const_eq (hcond_seed i₀ τ bits) w 0
      simp_rw [hsub, Fintype.sum_bool]
      have hcount_t : ∀ (b₀ t₀ : Bool),
          (∑ bits : Assignment n, if b₀ = t₀ ∧
            ∀ k : Fin n, k ∉ ({i₀} : Finset (Fin n)) → bits k = b k then w else 0) =
            if b₀ = t₀ then 2 * w else 0 := by
        intro b₀ t₀
        by_cases heq : b₀ = t₀
        · simp only [heq, true_and, ↓reduceIte]
          have hm : (∑ bits : Assignment n,
              if ∀ k : Fin n, k ∉ ({i₀} : Finset (Fin n)) → bits k = b k then w else 0) =
              (∑ bits : Assignment n,
                if ∀ k : Fin n, k ∉ ({i₀} : Finset (Fin n)) → bits k = b k then 1 else 0) * w := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro bits _
            split_ifs <;> ring
          rw [hm, prod_bool_bit_match {i₀} b, Finset.card_singleton, pow_one]
        · simp only [heq, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [hcount_t true _, hcount_t false _]
      cases (if σ then b i₀ else !b i₀) <;> simp
    have hU_R : U.probOf (fun s => (ex42Map s).substVar 0 σ = π₀) = (n : ℚ) * (2 * w) := by
      unfold FinDist.probOf U FinDist.uniformOn
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i₀ : Fin n,
          (∑ x : Bool × Assignment n,
            if (ex42Map (i₀, x)).substVar 0 σ = π₀ then w else 0) = 2 * w := by
        intro i₀
        rw [Fintype.sum_prod_type]
        exact hcount_i0 i₀
      rw [Finset.sum_congr rfl (fun i₀ _ => hrow i₀), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hU_L : U.probOf (fun s => (ex42Map s i).var? = some 0 ∧
        (ex42Map s).substVar 0 σ = π₀) = 2 * w := by
      unfold FinDist.probOf U FinDist.uniformOn
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type]
        have hsub : (∑ τ : Bool, ∑ bits : Assignment n,
            if (ex42Map (i, τ, bits) i).var? = some 0 ∧ (ex42Map (i, τ, bits)).substVar 0 σ = π₀
            then w else 0) =
            ∑ τ : Bool, ∑ bits : Assignment n,
              if (ex42Map (i, τ, bits)).substVar 0 σ = π₀ then w else 0 := by
          apply Finset.sum_congr rfl; intro τ _
          apply Finset.sum_congr rfl; intro bits _
          simp [ex42Map, ProjAtom.var?]
        rw [hsub, hcount_i0 i]
      · intro i₀ _ hne
        rw [Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro τ _
        apply Finset.sum_eq_zero; intro bits _
        simp [ex42Map, hne.symm, ProjAtom.var?]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hL, hR, hU_L, hU_R]
    cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact le_of_eq (by field_simp)
  · push Not at hconst
    obtain ⟨k, hk⟩ := hconst
    have hzeroL : (ex42Proj n hn).probOf
        (fun p => (p i).var? = some 0 ∧ p.substVar 0 σ = π₀) = 0 := by
      unfold ex42Proj
      rw [FinDist.probOf_mapDist]
      unfold FinDist.probOf
      apply Finset.sum_eq_zero
      intro s _
      have hbad : (ex42Map s).substVar 0 σ ≠ π₀ := by
        intro heq
        have hkk := congrArg (fun p => p k) heq
        dsimp only [Projection.substVar, ex42Map] at hkk
        by_cases hks : k = s.1
        · subst hks
          simp only [↓reduceIte, ProjAtom.substVar] at hkk
          exact hk (if s.2.1 then σ else !σ) hkk.symm
        · simp only [hks, ↓reduceIte, ProjAtom.substVar] at hkk
          exact hk (s.2.2 k) hkk.symm
      simp [hbad]
    rw [hzeroL]
    exact mul_nonneg (by cases σ <;> exact hqnn) ((ex42Proj n hn).probOf_nonneg _)

/-- Seed type for `TR20-180 Example 4.3` at `n = 4, m = 2`: uniform distinct ordered pair
`(i₀, i₁)` together with polarities `(τ₀, τ₁)` and assignment bits on remaining variables. -/
abbrev Ex43Seed := { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } × Bool × Bool × Assignment 4

/-- Projection determined by an `Example 4.3` seed (`n = 4, m = 2`). -/
def ex43Map (s : Ex43Seed) : Projection 4 2 := fun k =>
  if k = s.1.1.1 then .pvar 0 s.2.1
  else if k = s.1.1.2 then .pvar 1 s.2.2.1
  else .const (s.2.2.2 k)

/-- Uniform projection distribution of `TR20-180 Example 4.3` at `n = 4, m = 2`. -/
def ex43Proj : FinDist (Projection 4 2) :=
  (FinDist.uniformOn (Finset.univ : Finset Ex43Seed)
    ⟨⟨⟨(0, 1), by decide⟩, false, false, fun _ => false⟩, Finset.mem_univ _⟩).mapDist ex43Map

private lemma ex43_prod_bits_count (i₁ : Fin 4) (h1ne : (1 : Fin 4) ≠ i₁) :
    (∑ bits : Assignment 4,
      (if bits 0 = (if (0 : Fin 4) = 1 ∨ 0 = i₁ then bits 0 else false) ∧
          bits 1 = (if (1 : Fin 4) = 1 ∨ 1 = i₁ then bits 1 else false) ∧
          bits 2 = (if (2 : Fin 4) = 1 ∨ 2 = i₁ then bits 2 else true) ∧
          bits 3 = (if (3 : Fin 4) = 1 ∨ 3 = i₁ then bits 3 else false)
        then (1 : ℚ) else 0)) = 4 := by
  let target : Assignment 4 := fun k => if k = 2 then true else false
  let S : Finset (Fin 4) := {1, i₁}
  have heq : (∑ bits : Assignment 4,
      (if bits 0 = (if (0 : Fin 4) = 1 ∨ 0 = i₁ then bits 0 else false) ∧
          bits 1 = (if (1 : Fin 4) = 1 ∨ 1 = i₁ then bits 1 else false) ∧
          bits 2 = (if (2 : Fin 4) = 1 ∨ 2 = i₁ then bits 2 else true) ∧
          bits 3 = (if (3 : Fin 4) = 1 ∨ 3 = i₁ then bits 3 else false)
        then (1 : ℚ) else 0)) =
      (∑ bits : Assignment 4, if ∀ k : Fin 4, k ∉ S → bits k = target k then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro bits _
    have hiff : (bits 0 = (if (0 : Fin 4) = 1 ∨ 0 = i₁ then bits 0 else false) ∧
        bits 1 = (if (1 : Fin 4) = 1 ∨ 1 = i₁ then bits 1 else false) ∧
        bits 2 = (if (2 : Fin 4) = 1 ∨ 2 = i₁ then bits 2 else true) ∧
        bits 3 = (if (3 : Fin 4) = 1 ∨ 3 = i₁ then bits 3 else false)) ↔
        ∀ k : Fin 4, k ∉ S → bits k = target k := by
      constructor
      · intro h k hk
        fin_cases k <;> simp_all [S, target]
      · intro h
        have h0 := fun hh => h 0 (by simp [S]; exact hh)
        have h1 := fun hh => h 1 (by simp [S]; exact hh)
        have h2 := fun hh => h 2 (by simp [S]; exact hh)
        have h3 := fun hh => h 3 (by simp [S]; exact hh)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs with hc <;> simp_all [target]
    exact ite_const_eq hiff 1 0
  rw [heq, prod_bool_bit_match S target, Finset.card_pair h1ne]
  norm_num

/-- **`Example 4.3` Counterexample (`TR20-180`):** The uniform distinct-pair random
projection `ex43Proj` at `n = 4, m = 2` is NOT `(1/4, 1/4)`-hiding: conditioning on
`π_{y₁ ← false} = (0, y₀, 1, 0)` fixes `i₀ = 1` and concentrates `y₁` uniformly over
`{0, 2, 3}`, yielding conditional probability `1/3 > 1/4` at `x₂`. -/
theorem fmt21_ex43_not_hiding : ¬ IsHidingProj ex43Proj (1 / 4) (1 / 4) := by
  intro hhide
  let π₀ : Projection 4 2 := ![.const false, .pvar 0 true, .const true, .const false]
  have hspec := hhide.2.2 π₀ false 2 1
  simp only [Bool.false_eq_true, ↓reduceIte] at hspec
  let U := FinDist.uniformOn (Finset.univ : Finset Ex43Seed)
    ⟨⟨⟨(0, 1), by decide⟩, false, false, fun _ => false⟩, Finset.mem_univ _⟩
  let w : ℚ := 1 / (Fintype.card Ex43Seed : ℚ)
  have hcond_seed : ∀ (p : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 }) (τ₀ τ₁ : Bool) (bits : Assignment 4),
      (ex43Map (p, τ₀, τ₁, bits)).substVar 1 false = π₀ ↔
        p.1.1 = 1 ∧ τ₀ = true ∧
          (τ₁ = if p.1.2 = 2 then false else true) ∧
          bits 0 = (if (0 : Fin 4) = 1 ∨ 0 = p.1.2 then bits 0 else false) ∧
          bits 1 = (if (1 : Fin 4) = 1 ∨ 1 = p.1.2 then bits 1 else false) ∧
          bits 2 = (if (2 : Fin 4) = 1 ∨ 2 = p.1.2 then bits 2 else true) ∧
          bits 3 = (if (3 : Fin 4) = 1 ∨ 3 = p.1.2 then bits 3 else false) := by
    intro ⟨⟨i₀, i₁⟩, hne⟩ τ₀ τ₁ bits
    constructor
    · intro heq
      have h_at : ∀ k, ((ex43Map (⟨(i₀, i₁), hne⟩, τ₀, τ₁, bits)).substVar 1 false) k = π₀ k :=
        fun k => congrArg (fun q => q k) heq
      have hi0 : i₀ = 1 := by
        have h1 := h_at 1
        dsimp only [Projection.substVar, ex43Map, π₀, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        split_ifs at h1 with h10 h11
        · exact h10.symm
        · simp [ProjAtom.substVar] at h1
        · simp [ProjAtom.substVar] at h1
      subst hi0
      have hτ0 : τ₀ = true := by
        have h1 := h_at 1
        simpa [Projection.substVar, ex43Map, ProjAtom.substVar, π₀] using h1
      have hi1 := h_at i₁
      have hne' : i₁ ≠ 1 := hne.symm
      dsimp only [Projection.substVar, ex43Map] at hi1
      simp only [hne', ↓reduceIte, ProjAtom.substVar] at hi1
      have hτ1 : τ₁ = if i₁ = 2 then false else true := by
        fin_cases i₁
        · cases τ₁ <;> simp [π₀] at hi1 ⊢
        · exact absurd rfl hne'
        · cases τ₁ <;> simp [π₀] at hi1 ⊢
        · cases τ₁ <;> simp [π₀] at hi1 ⊢
      have hb0 := h_at 0
      have hb2 := h_at 2
      have hb3 := h_at 3
      dsimp only [Projection.substVar, ex43Map] at hb0 hb2 hb3
      refine ⟨rfl, hτ0, hτ1, ?_, ?_, ?_, ?_⟩
      · by_cases h01 : (0 : Fin 4) = 1
        · cases h01
        · by_cases h0i : (0 : Fin 4) = i₁
          · simp [h0i]
          · simp only [h01, h0i, ↓reduceIte, or_self, ProjAtom.substVar, π₀,
              Matrix.cons_val_zero, ProjAtom.const.injEq] at hb0 ⊢
            exact hb0
      · simp
      · by_cases h21 : (2 : Fin 4) = 1
        · cases h21
        · by_cases h2i : (2 : Fin 4) = i₁
          · simp [h2i]
          · simp only [h21, h2i, ↓reduceIte, or_self, ProjAtom.substVar, π₀,
              Matrix.cons_val, ProjAtom.const.injEq] at hb2 ⊢
            exact hb2
      · by_cases h31 : (3 : Fin 4) = 1
        · cases h31
        · by_cases h3i : (3 : Fin 4) = i₁
          · simp [h3i]
          · simp only [h31, h3i, ↓reduceIte, or_self, ProjAtom.substVar, π₀,
              Matrix.cons_val, ProjAtom.const.injEq] at hb3 ⊢
            exact hb3
    · rintro ⟨hi0, hτ0, hτ1, hb0, _, hb2, hb3⟩
      dsimp only at hi0 hτ1 hb0 hb2 hb3
      subst hi0 hτ0
      funext k
      fin_cases k
      · dsimp only [Projection.substVar, ex43Map, π₀, Matrix.cons_val_zero]
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        by_cases h0 : (0 : Fin 4) = i₁
        · have hne2 : i₁ ≠ 2 := fun h => by rw [h] at h0; exact absurd h0 (by decide)
          have hτ1' : τ₁ = true := by simp [hτ1, hne2]
          simp [h0.symm, hτ1', ProjAtom.substVar]
        · simp [h01, h0] at hb0
          simp [h0, hb0, ProjAtom.substVar]
      · simp [Projection.substVar, ex43Map, ProjAtom.substVar, π₀]
      · dsimp only [Projection.substVar, ex43Map, π₀]
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        by_cases h2 : (2 : Fin 4) = i₁
        · have hτ1' : τ₁ = false := by simp [hτ1, h2.symm]
          simp [h2.symm, hτ1', ProjAtom.substVar]
        · simp [h21, h2] at hb2
          simp [h2, hb2, ProjAtom.substVar]
      · dsimp only [Projection.substVar, ex43Map, π₀]
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        by_cases h3 : (3 : Fin 4) = i₁
        · have hne2 : i₁ ≠ 2 := fun h => by rw [h] at h3; exact absurd h3 (by decide)
          have hτ1' : τ₁ = true := by simp [hτ1, hne2]
          simp [h3.symm, hτ1', ProjAtom.substVar]
        · simp [h31, h3] at hb3
          simp [h3, hb3, ProjAtom.substVar]
  have hrow_i1 : ∀ (i₁ : Fin 4) (hne : (1 : Fin 4) ≠ i₁),
      (∑ τ₀ : Bool, ∑ τ₁ : Bool, ∑ bits : Assignment 4,
        if (ex43Map (⟨(1, i₁), hne⟩, τ₀, τ₁, bits)).substVar 1 false = π₀ then w else 0) =
      4 * w := by
    intro i₁ hne
    rw [Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    have hzero_f : ∀ τ₁ : Bool, (∑ bits : Assignment 4,
        if (ex43Map (⟨(1, i₁), hne⟩, false, τ₁, bits)).substVar 1 false = π₀ then w else 0) = 0 := by
      intro τ₁
      apply Finset.sum_eq_zero; intro bits _
      have hf : ¬ (ex43Map (⟨(1, i₁), hne⟩, false, τ₁, bits)).substVar 1 false = π₀ := by
        intro h; exact Bool.false_ne_true ((hcond_seed _ _ _ _).mp h).2.1
      simp [hf]
    rw [hzero_f true, hzero_f false, zero_add, add_zero]
    let targetτ : Bool := if i₁ = 2 then false else true
    have hsingle : ∀ τ₁ : Bool, τ₁ ≠ targetτ →
        (∑ bits : Assignment 4,
          if (ex43Map (⟨(1, i₁), hne⟩, true, τ₁, bits)).substVar 1 false = π₀ then w else 0) =
          0 := by
      intro τ₁ hneτ
      apply Finset.sum_eq_zero; intro bits _
      have hf : ¬ (ex43Map (⟨(1, i₁), hne⟩, true, τ₁, bits)).substVar 1 false = π₀ := by
        intro h; exact hneτ ((hcond_seed _ _ _ _).mp h).2.2.1
      simp [hf]
    have hmatch : (∑ bits : Assignment 4,
        if (ex43Map (⟨(1, i₁), hne⟩, true, targetτ, bits)).substVar 1 false = π₀ then w else 0) =
        4 * w := by
      have hconv : (∑ bits : Assignment 4,
          if (ex43Map (⟨(1, i₁), hne⟩, true, targetτ, bits)).substVar 1 false = π₀ then w else 0) =
          (∑ bits : Assignment 4,
            if bits 0 = (if (0 : Fin 4) = 1 ∨ 0 = i₁ then bits 0 else false) ∧
                bits 1 = (if (1 : Fin 4) = 1 ∨ 1 = i₁ then bits 1 else false) ∧
                bits 2 = (if (2 : Fin 4) = 1 ∨ 2 = i₁ then bits 2 else true) ∧
                bits 3 = (if (3 : Fin 4) = 1 ∨ 3 = i₁ then bits 3 else false)
              then (1 : ℚ) else 0) * w := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro bits _
        by_cases hc : (ex43Map (⟨(1, i₁), hne⟩, true, targetτ, bits)).substVar 1 false = π₀
        · have hb := ((hcond_seed _ _ _ _).mp hc).2.2.2
          (split_ifs; simp_all [one_mul])
        · have hnb : ¬ (bits 0 = (if (0 : Fin 4) = 1 ∨ 0 = i₁ then bits 0 else false) ∧
              bits 1 = (if (1 : Fin 4) = 1 ∨ 1 = i₁ then bits 1 else false) ∧
              bits 2 = (if (2 : Fin 4) = 1 ∨ 2 = i₁ then bits 2 else true) ∧
              bits 3 = (if (3 : Fin 4) = 1 ∨ 3 = i₁ then bits 3 else false)) :=
            fun hb => hc ((hcond_seed _ _ _ _).mpr ⟨rfl, rfl, rfl, hb⟩)
          (split_ifs; simp_all)
      rw [hconv, ex43_prod_bits_count i₁ hne]
    by_cases ht : targetτ = false
    · have h0 := hsingle true (by simp [ht])
      have hm' := hmatch
      rw [ht] at hm'
      rw [h0, hm', zero_add]
    · have htt : targetτ = true := Bool.eq_true_of_not_eq_false ht
      have h0 := hsingle false (by simp [htt])
      have hm' := hmatch
      rw [htt] at hm'
      rw [h0, hm', add_zero]
  have hR_val : ex43Proj.probOf (fun q => q.substVar 1 false = π₀) = 12 * w := by
    unfold ex43Proj
    rw [FinDist.probOf_mapDist]
    unfold FinDist.probOf FinDist.uniformOn
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ p : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 },
        ∑ x : Bool × Bool × Assignment 4,
          (if (ex43Map (p, x)).substVar 1 false = π₀ then w else 0) =
        ∑ p : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 },
          if p.1.1 = 1 then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      by_cases hp1 : p.1.1 = 1
      · rcases p with ⟨⟨i₀, i₁⟩, hne⟩
        dsimp only at hp1
        subst hp1
        simp only [↓reduceIte]
        exact hrow_i1 i₁ hne
      · simp only [hp1, ↓reduceIte]
        apply Finset.sum_eq_zero; intro τ₀ _
        apply Finset.sum_eq_zero; intro τ₁ _
        apply Finset.sum_eq_zero; intro bits _
        have hf : ¬ (ex43Map (p, τ₀, τ₁, bits)).substVar 1 false = π₀ := by
          intro h; exact hp1 ((hcond_seed _ _ _ _).mp h).1
        simp [hf]
    rw [hsplit]
    have hc : ((Finset.univ : Finset { p : Fin 4 × Fin 4 // p.1 ≠ p.2 }).filter
        (fun p : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } => p.1.1 = 1)).card = 3 := by decide
    rw [← Finset.sum_filter (p := fun p : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 } => p.1.1 = 1),
      Finset.sum_const, hc, nsmul_eq_mul]
    ring
  have hL_val : ex43Proj.probOf (fun q => (q 2).var? = some 1 ∧ q.substVar 1 false = π₀) =
      4 * w := by
    unfold ex43Proj
    rw [FinDist.probOf_mapDist]
    unfold FinDist.probOf FinDist.uniformOn
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
    rw [Fintype.sum_prod_type]
    have hp12 : (⟨(1, 2), by decide⟩ : { p : Fin 4 × Fin 4 // p.1 ≠ p.2 }) ∈ Finset.univ :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨(1, 2), by decide⟩]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have heq_in : ∀ τ₀ τ₁ bits,
          ((ex43Map (⟨(1, 2), by decide⟩, τ₀, τ₁, bits) 2).var? = some 1 ∧
            (ex43Map (⟨(1, 2), by decide⟩, τ₀, τ₁, bits)).substVar 1 false = π₀) ↔
            (ex43Map (⟨(1, 2), by decide⟩, τ₀, τ₁, bits)).substVar 1 false = π₀ := by
        intro τ₀ τ₁ bits; simp [ex43Map, ProjAtom.var?]
      have hs : (∑ τ₀ : Bool, ∑ τ₁ : Bool, ∑ bits : Assignment 4,
          if (ex43Map (⟨(1, 2), by decide⟩, τ₀, τ₁, bits) 2).var? = some 1 ∧
            (ex43Map (⟨(1, 2), by decide⟩, τ₀, τ₁, bits)).substVar 1 false = π₀
          then w else 0) =
          (∑ τ₀ : Bool, ∑ τ₁ : Bool, ∑ bits : Assignment 4,
            if (ex43Map (⟨(1, 2), by decide⟩, τ₀, τ₁, bits)).substVar 1 false = π₀
            then w else 0) := by
        apply Finset.sum_congr rfl; intro τ₀ _
        apply Finset.sum_congr rfl; intro τ₁ _
        apply Finset.sum_congr rfl; intro bits _
        exact ite_const_eq (heq_in τ₀ τ₁ bits) w 0
      rw [hs]
      exact hrow_i1 2 (by decide)
    · intro p _ hne
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro τ₀ _
      apply Finset.sum_eq_zero; intro τ₁ _
      apply Finset.sum_eq_zero; intro bits _
      have hf : ¬ ((ex43Map (p, τ₀, τ₁, bits) 2).var? = some 1 ∧
          (ex43Map (p, τ₀, τ₁, bits)).substVar 1 false = π₀) := by
        rintro ⟨hvar, heq⟩
        have h1 := ((hcond_seed p τ₀ τ₁ bits).mp heq).1
        have h2 : p.1.2 = 2 := by
          dsimp only [ex43Map] at hvar
          by_cases h2a : (2 : Fin 4) = p.1.1
          · rw [← h2a] at h1; exact absurd h1 (by decide)
          · by_cases h2b : (2 : Fin 4) = p.1.2
            · exact h2b.symm
            · simp [h2a, h2b, ProjAtom.var?] at hvar
        exact hne (Subtype.ext (Prod.ext h1 h2))
      simp [hf]
    · intro hm; exact False.elim (hm hp12)
  rw [hL_val, hR_val] at hspec
  have hw_pos : 0 < w := by
    have : 0 < Fintype.card Ex43Seed :=
      Fintype.card_pos_iff.mpr ⟨⟨⟨(0, 1), by decide⟩, false, false, fun _ => false⟩⟩
    dsimp only [w]; positivity
  linarith

/-- Apply random restriction `r : Fin m → Option Bool` to a `ProjAtom m`. -/
def atomApplyRestrict {m : Nat} (r : Fin m → Option Bool) : ProjAtom m → ProjAtom m
  | .const b => .const b
  | .pvar j pos => match r j with
      | none => .pvar j pos
      | some σ => .const (if pos then σ else !σ)

/-- Apply random restriction `r : Fin m → Option Bool` pointwise to `p : Projection n m`. -/
def projApplyRestrict {n m : Nat} (r : Fin m → Option Bool) (p : Projection n m) :
    Projection n m :=
  fun i => atomApplyRestrict r (p i)

private theorem projApplyRestrict_allKeep {n m : Nat} (p : Projection n m) :
    projApplyRestrict (fun _ : Fin m => (none : Option Bool)) p = p := by
  funext i
  cases h : p i <;> simp [projApplyRestrict, atomApplyRestrict, h]

private theorem projApplyRestrict_substVar_of_none {n m : Nat} (r : Fin m → Option Bool)
    {j : Fin m} (hr : r j = none) (σ : Bool) (p : Projection n m) :
    (projApplyRestrict r p).substVar j σ = projApplyRestrict r (p.substVar j σ) := by
  funext i
  cases hpi : p i with
  | const b => simp [projApplyRestrict, Projection.substVar, atomApplyRestrict, ProjAtom.substVar, hpi]
  | pvar j' pos =>
      dsimp only [projApplyRestrict, Projection.substVar, atomApplyRestrict, ProjAtom.substVar]
      rw [hpi]
      by_cases hjj' : j' = j
      · subst hjj'; simp [hr]
      · cases hrj : r j' with
        | none => simp [hrj, hjj']
        | some b => simp [hrj, hjj']

private theorem projApplyRestrict_update_some {n m : Nat} (r : Fin m → Option Bool)
    (j : Fin m) (σ : Bool) (p : Projection n m) :
    projApplyRestrict (Function.update r j (some σ)) p =
      projApplyRestrict (Function.update r j none) (p.substVar j σ) := by
  funext i
  cases hpi : p i with
  | const b => simp [projApplyRestrict, Projection.substVar, atomApplyRestrict, ProjAtom.substVar, hpi]
  | pvar j' pos =>
      dsimp only [projApplyRestrict, Projection.substVar, atomApplyRestrict, ProjAtom.substVar]
      rw [hpi]
      by_cases hjj' : j' = j
      · subst hjj'; simp
      · simp [hjj']

private theorem atomApplyRestrict_var?_eq_some {m : Nat} (r : Fin m → Option Bool)
    (a : ProjAtom m) (j : Fin m) :
    (atomApplyRestrict r a).var? = some j ↔ r j = none ∧ a.var? = some j := by
  cases a with
  | const b => simp [atomApplyRestrict, ProjAtom.var?]
  | pvar j' pos =>
      dsimp only [atomApplyRestrict]
      cases hr : r j' with
      | none =>
          simp only [ProjAtom.var?, Option.some.injEq]
          constructor
          · intro h; subst h; exact ⟨hr, rfl⟩
          · rintro ⟨_, h⟩; exact h
      | some b =>
          simp only [ProjAtom.var?, reduceCtorEq, false_iff, not_and]
          intro hrj hjj'
          have : j' = j := Option.some.inj hjj'
          subst this
          simp_all

private def coordRestrictDist (m : Nat) (hm : 0 < m) : FinDist (Option Bool) where
  prob
    | none => (2 * (m : ℚ) - 1) / (2 * (m : ℚ))
    | some _ => 1 / (4 * (m : ℚ))
  nonneg
    | none => by
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        have hnum : (0 : ℚ) ≤ 2 * (m : ℚ) - 1 := by linarith
        have hden : (0 : ℚ) < 2 * (m : ℚ) := by linarith
        exact div_nonneg hnum (le_of_lt hden)
    | some _ => by positivity
  sum_eq_one := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring

private def restrictDist (m : Nat) (hm : 0 < m) : FinDist (Fin m → Option Bool) :=
  FinDist.pi (fun _ => coordRestrictDist m hm)

private def restrictDistMinus (m : Nat) (hm : 0 < m) (j : Fin m) :
    FinDist (Fin m → Option Bool) :=
  FinDist.pi (fun j' => if j' = j then FinDist.dirac none else coordRestrictDist m hm)

private theorem restrictDist_prob_eq_none_mul {m : Nat} (hm : 0 < m) (j : Fin m)
    {r : Fin m → Option Bool} (hr : r j = none) :
    (restrictDist m hm).prob r =
      ((2 * (m : ℚ) - 1) / (2 * (m : ℚ))) * (restrictDistMinus m hm j).prob r := by
  unfold restrictDist restrictDistMinus FinDist.pi
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun j' => (coordRestrictDist m hm).prob (r j'))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun j' => (if j' = j then FinDist.dirac none else coordRestrictDist m hm).prob (r j'))
      (Finset.mem_univ j)]
  simp only [↓reduceIte, hr, FinDist.dirac, coordRestrictDist, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j' hj'
  have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
  simp [hne]

private theorem restrictDist_prob_eq_some_mul {m : Nat} (hm : 0 < m) (j : Fin m)
    (σ : Bool) (r : Fin m → Option Bool) (hr : r j = none) :
    (restrictDist m hm).prob (Function.update r j (some σ)) =
      (1 / (4 * (m : ℚ))) * (restrictDistMinus m hm j).prob r := by
  unfold restrictDist restrictDistMinus FinDist.pi
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j' => (coordRestrictDist m hm).prob (Function.update r j (some σ) j'))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun j' => (if j' = j then FinDist.dirac none else coordRestrictDist m hm).prob (r j'))
      (Finset.mem_univ j)]
  simp only [↓reduceIte, Function.update_self, hr, FinDist.dirac, coordRestrictDist, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j' hj'
  have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
  simp [hne]

private theorem bernoulli_one_sub_le {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : Nat, 1 - (m : ℚ) * p ≤ (1 - p) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_one_sub_le hp0 hp1 m
      have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hm : 0 ≤ (m : ℚ) * p ^ 2 := by positivity
      rw [pow_succ']
      calc 1 - ((m + 1 : Nat) : ℚ) * p
          ≤ (1 - p) * (1 - (m : ℚ) * p) := by push_cast; nlinarith
        _ ≤ (1 - p) * (1 - p) ^ m := mul_le_mul_of_nonneg_left ih h1

private theorem restrictDist_prob_allKeep {m : Nat} (hm : 0 < m) :
    (1 / 2 : ℚ) ≤ (restrictDist m hm).prob (fun _ => none) := by
  unfold restrictDist FinDist.pi
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, coordRestrictDist]
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hsub : (2 * (m : ℚ) - 1) / (2 * (m : ℚ)) = 1 - 1 / (2 * (m : ℚ)) := by
    field_simp
  rw [hsub]
  have hp0 : (0 : ℚ) ≤ 1 / (2 * (m : ℚ)) := by positivity
  have hp1 : 1 / (2 * (m : ℚ)) ≤ 1 := by
    have : (1 : ℚ) ≤ 2 * (m : ℚ) := by
      have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      linarith
    exact (div_le_one (by positivity)).mpr this
  have hbern := bernoulli_one_sub_le hp0 hp1 m
  have heq : 1 - (m : ℚ) * (1 / (2 * (m : ℚ))) = 1 / 2 := by field_simp; ring
  linarith

/-- Set of formal variables `y_j` that appear at position `i` with positive probability
under random projection `π`. -/
def posVarsAt {n m : Nat} (π : FinDist (Projection n m)) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j => ∃ p : Projection n m, 0 < π.prob p ∧ (p i).var? = some j)

/-- Bound on how many distinct formal variables can ever appear at any single coordinate `i`
(`Remark 4.9`, bounded above by `m` in general and `1` for block joins). -/
def MaxVarAppearances {n m : Nat} (π : FinDist (Projection n m)) (k : Nat) : Prop :=
  ∀ i : Fin n, (posVarsAt π i).card ≤ k

/-- Every projection `π` onto `m` variables trivially satisfies `MaxVarAppearances π m`. -/
theorem maxVarAppearances_le_m {n m : Nat} (π : FinDist (Projection n m)) :
    MaxVarAppearances π m := fun i =>
  le_trans (Finset.card_filter_le Finset.univ _) (by simp)

/-- **Lemma 4.4 & Remark 4.9 (`TR20-180`):**
Given a `(q₀, q₁)`-hiding projection `π` onto `m ≥ 1` variables with at most `k` formal
variables appearing at any input coordinate, there exists a `(4mk · q₀, 4mk · q₁)`-fixing
projection `π'` such that `(1 / 2) * π.expect F ≤ π'.expect F` for every nonnegative
function `F : Projection n m → ℚ`. Taking `k = m` gives Lemma 4.4 (`4m² · q_σ`), while
block-disjoint projections with `k = 1` give `Remark 4.9` (`4m · q_σ`). -/
theorem fmt21_lemma4_4_hiding_to_fixing {n m : Nat} (hm : 0 < m)
    (π : FinDist (Projection n m)) {q0 q1 : ℚ} (hhide : IsHidingProj π q0 q1)
    {k : Nat} (hk : MaxVarAppearances π k) :
    ∃ π' : FinDist (Projection n m),
      IsFixingProj π' (4 * (m : ℚ) * (k : ℚ) * q0) (4 * (m : ℚ) * (k : ℚ) * q1) ∧
      ∀ F : Projection n m → ℚ, (∀ p, 0 ≤ F p) → (1 / 2 : ℚ) * π.expect F ≤ π'.expect F := by
  let ρ := restrictDist m hm
  let π' : FinDist (Projection n m) := (ρ.prod π).mapDist (fun rp => projApplyRestrict rp.1 rp.2)
  refine ⟨π', ?_, ?_⟩
  · have hq0 : 0 ≤ 4 * (m : ℚ) * (k : ℚ) * q0 := mul_nonneg (by positivity) hhide.1
    have hq1 : 0 ≤ 4 * (m : ℚ) * (k : ℚ) * q1 := mul_nonneg (by positivity) hhide.2.1
    refine ⟨hq0, hq1, fun π₀ σ i => ?_⟩
    have hsplit : π'.probOf (fun p' => p'.substAtom i σ = some π₀) =
        ∑ j ∈ posVarsAt π i,
          π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀) := by
      have hall : π'.probOf (fun p' => p'.substAtom i σ = some π₀) =
          ∑ j : Fin m, π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀) := by
        unfold FinDist.probOf
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p' _
        cases hv : (p' i).var? with
        | none => simp [Projection.substAtom, hv]
        | some j₀ =>
            simp only [Projection.substAtom, hv, Option.some.injEq]
            by_cases hs : p'.substVar j₀ σ = π₀
            · simp only [hs, ↓reduceIte]
              symm
              rw [Finset.sum_eq_single j₀]
              · simp [hs]
              · intro j _ hne; simp [Ne.symm hne]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            · simp only [hs, ↓reduceIte]
              symm
              apply Finset.sum_eq_zero
              intro j _
              by_cases hj : j = j₀
              · subst hj; simp [hs]
              · split_ifs with hcand
                · exact absurd hcand.1.symm hj
                · rfl
      rw [hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ posVarsAt π i)]
      have hzero_rest : (∑ j ∈ Finset.univ.filter (fun j => j ∉ posVarsAt π i),
          π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hnot : j ∉ posVarsAt π i := (Finset.mem_filter.mp hj).2
        dsimp only [π']
        rw [FinDist.probOf_mapDist]
        unfold FinDist.probOf FinDist.prod
        apply Finset.sum_eq_zero
        intro rp _
        rcases rp with ⟨r, p⟩
        by_cases hvar : (projApplyRestrict r p i).var? = some j
        · have hpv := ((atomApplyRestrict_var?_eq_some r (p i) j).mp hvar).2
          have hp0 : π.prob p = 0 := by
            by_contra hne
            have hpos : 0 < π.prob p := lt_of_le_of_ne (π.nonneg p) (Ne.symm hne)
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hpos, hpv⟩)
          simp [hp0]
        · simp [hvar]
      rw [hzero_rest, add_zero]
      congr 1
      ext j; simp
    have h7 : ∀ j : Fin m,
        π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀) ≤
          4 * (m : ℚ) * (if σ then q1 else q0) * π'.prob π₀ := by
      intro j
      let ρm := restrictDistMinus m hm j
      have hL_le : π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀) ≤
          (ρm.prod π).probOf
            (fun rp => (rp.2 i).var? = some j ∧ projApplyRestrict rp.1 (rp.2.substVar j σ) = π₀) := by
        dsimp only [π']
        rw [FinDist.probOf_mapDist, FinDist.probOf_prod, FinDist.probOf_prod]
        have hcoef : (2 * (m : ℚ) - 1) / (2 * (m : ℚ)) ≤ 1 := by
          have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
          rw [div_le_one (by positivity)]
          linarith
        apply Finset.sum_le_sum
        intro r _
        by_cases hr : r j = none
        · rw [restrictDist_prob_eq_none_mul hm j hr]
          have heq_sub : π.probOf (fun p => (projApplyRestrict r p i).var? = some j ∧
              (projApplyRestrict r p).substVar j σ = π₀) =
              π.probOf (fun p => (p i).var? = some j ∧
                projApplyRestrict r (p.substVar j σ) = π₀) := by
            apply π.probOf_congr_iff
            intro p
            have h1 : (projApplyRestrict r p i).var? = some j ↔ (p i).var? = some j := by
              rw [projApplyRestrict, atomApplyRestrict_var?_eq_some, and_iff_right hr]
            have h2 : (projApplyRestrict r p).substVar j σ = π₀ ↔
                projApplyRestrict r (p.substVar j σ) = π₀ := by
              rw [projApplyRestrict_substVar_of_none r hr σ p]
            exact ⟨fun ⟨ha, hb⟩ => ⟨h1.mp ha, h2.mp hb⟩, fun ⟨ha, hb⟩ => ⟨h1.mpr ha, h2.mpr hb⟩⟩
          rw [heq_sub, mul_assoc]
          have hnn : 0 ≤ ρm.prob r * π.probOf
              (fun p => (p i).var? = some j ∧ projApplyRestrict r (p.substVar j σ) = π₀) :=
            mul_nonneg (ρm.nonneg r) (π.probOf_nonneg _)
          exact mul_le_of_le_one_left hnn hcoef
        · have hzero1 : π.probOf (fun p => (projApplyRestrict r p i).var? = some j ∧
              (projApplyRestrict r p).substVar j σ = π₀) = 0 := by
            unfold FinDist.probOf
            apply Finset.sum_eq_zero
            intro p _
            have hne : ¬ (projApplyRestrict r p i).var? = some j := fun hv =>
              hr ((atomApplyRestrict_var?_eq_some r (p i) j).mp hv).1
            simp [hne]
          rw [hzero1, mul_zero]
          exact mul_nonneg (ρm.nonneg r) (π.probOf_nonneg _)
      have hclaim := fmt21_claim4_8_hiding_event ρm π hhide
        (fun r q => projApplyRestrict r q = π₀) σ i j
      have hR_ge : (1 / (4 * (m : ℚ))) * (ρm.prod π).probOf
          (fun rp => projApplyRestrict rp.1 (rp.2.substVar j σ) = π₀) ≤ π'.prob π₀ := by
        have hprob_eq : π'.prob π₀ = (ρ.prod π).probOf (fun rp => projApplyRestrict rp.1 rp.2 = π₀) := by
          rw [FinDist.prob_eq_probOf]
          dsimp only [π']
          rw [FinDist.probOf_mapDist]
        rw [hprob_eq]
        have hmono : (ρ.prod π).probOf (fun rp => rp.1 j = some σ ∧ projApplyRestrict rp.1 rp.2 = π₀) ≤
            (ρ.prod π).probOf (fun rp => projApplyRestrict rp.1 rp.2 = π₀) :=
          (ρ.prod π).probOf_mono (fun _ h => h.2)
        refine le_trans ?_ hmono
        rw [FinDist.probOf_prod, FinDist.probOf_prod]
        have hsum_upd : ∑ r : Fin m → Option Bool,
            (1 / (4 * (m : ℚ))) * (ρm.prob r *
              π.probOf (fun p => projApplyRestrict r (p.substVar j σ) = π₀)) =
            ∑ r : Fin m → Option Bool,
              ρ.prob r * π.probOf (fun p => r j = some σ ∧ projApplyRestrict r p = π₀) := by
          have hfilterL : (∑ r : Fin m → Option Bool,
              (1 / (4 * (m : ℚ))) * (ρm.prob r *
                π.probOf (fun p => projApplyRestrict r (p.substVar j σ) = π₀))) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin m → Option Bool => r j = none),
                (1 / (4 * (m : ℚ))) * (ρm.prob r *
                  π.probOf (fun p => projApplyRestrict r (p.substVar j σ) = π₀)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => r j = none)]
            have hz : (∑ r ∈ Finset.univ.filter (fun r : Fin m → Option Bool => ¬ r j = none),
                (1 / (4 * (m : ℚ))) * (ρm.prob r *
                  π.probOf (fun p => projApplyRestrict r (p.substVar j σ) = π₀))) = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              have hrne : r j ≠ none := (Finset.mem_filter.mp hr).2
              have hρz : ρm.prob r = 0 := by
                unfold ρm restrictDistMinus FinDist.pi
                refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                simp [FinDist.dirac, hrne]
              simp [hρz]
            rw [hz, add_zero]
          have hfilterR : (∑ r : Fin m → Option Bool,
              ρ.prob r * π.probOf (fun p => r j = some σ ∧ projApplyRestrict r p = π₀)) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin m → Option Bool => r j = some σ),
                ρ.prob r * π.probOf (fun p => projApplyRestrict r p = π₀) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => r j = some σ)]
            have hz : (∑ r ∈ Finset.univ.filter (fun r : Fin m → Option Bool => ¬ r j = some σ),
                ρ.prob r * π.probOf (fun p => r j = some σ ∧ projApplyRestrict r p = π₀)) = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              have hrne : r j ≠ some σ := (Finset.mem_filter.mp hr).2
              have hpo : π.probOf (fun p => r j = some σ ∧ projApplyRestrict r p = π₀) = 0 := by
                unfold FinDist.probOf; apply Finset.sum_eq_zero; intro p _; simp [hrne]
              simp [hpo]
            rw [hz, add_zero]
            apply Finset.sum_congr rfl
            intro r hr
            have hreq : r j = some σ := (Finset.mem_filter.mp hr).2
            congr 1
            unfold FinDist.probOf; apply Finset.sum_congr rfl; intro p _; simp [hreq]
          rw [hfilterL, hfilterR]
          refine Finset.sum_bij (fun r _ => Function.update r j (some σ))
            (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun r₁ hr₁ r₂ hr₂ heq => by
              have hr₁' : r₁ j = none := (Finset.mem_filter.mp hr₁).2
              have hr₂' : r₂ j = none := (Finset.mem_filter.mp hr₂).2
              funext j'
              by_cases hj' : j' = j
              · subst hj'; rw [hr₁', hr₂']
              · have := congrFun heq j'
                simpa [Function.update_of_ne hj'] using this)
            (fun r hr => by
              have hrs : r j = some σ := (Finset.mem_filter.mp hr).2
              refine ⟨Function.update r j none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
                ?_⟩
              funext j'
              by_cases hj' : j' = j
              · subst hj'; simp [hrs]
              · simp [Function.update_of_ne hj'])
            (fun r hr => by
              have hrn : r j = none := (Finset.mem_filter.mp hr).2
              rw [restrictDist_prob_eq_some_mul hm j σ r hrn]
              have hupd_eq : Function.update r j none = r := by
                funext j'
                by_cases hj' : j' = j
                · subst hj'; simp [hrn]
                · simp [Function.update_of_ne hj']
              have hpeq : π.probOf (fun p => projApplyRestrict r (p.substVar j σ) = π₀) =
                  π.probOf (fun p => projApplyRestrict (Function.update r j (some σ)) p = π₀) := by
                apply π.probOf_congr_iff
                intro p
                have heq1 := projApplyRestrict_update_some r j σ p
                rw [hupd_eq] at heq1
                rw [heq1]
              rw [hpeq, mul_assoc])
        rw [Finset.mul_sum, hsum_upd]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      have hmul : (ρm.prod π).probOf (fun rp => projApplyRestrict rp.1 (rp.2.substVar j σ) = π₀) ≤
          4 * (m : ℚ) * π'.prob π₀ := by
        have h1 := mul_le_mul_of_nonneg_left hR_ge (show (0 : ℚ) ≤ 4 * (m : ℚ) by positivity)
        have hc : 4 * (m : ℚ) * (1 / (4 * (m : ℚ))) = 1 := by field_simp
        rw [← one_mul ((ρm.prod π).probOf (fun rp => projApplyRestrict rp.1 (rp.2.substVar j σ) = π₀)),
          ← hc, mul_assoc]
        exact h1
      calc π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀)
          ≤ (ρm.prod π).probOf (fun rp =>
              (rp.2 i).var? = some j ∧ projApplyRestrict rp.1 (rp.2.substVar j σ) = π₀) := hL_le
        _ ≤ (if σ then q1 else q0) *
              (ρm.prod π).probOf (fun rp => projApplyRestrict rp.1 (rp.2.substVar j σ) = π₀) := hclaim
        _ ≤ (if σ then q1 else q0) * (4 * (m : ℚ) * π'.prob π₀) :=
              mul_le_mul_of_nonneg_left hmul (by cases σ <;> [exact hhide.1; exact hhide.2.1])
        _ = 4 * (m : ℚ) * (if σ then q1 else q0) * π'.prob π₀ := by ring
    rw [hsplit]
    calc ∑ j ∈ posVarsAt π i, π'.probOf (fun p' => (p' i).var? = some j ∧ p'.substVar j σ = π₀)
        ≤ ∑ _j ∈ posVarsAt π i, 4 * (m : ℚ) * (if σ then q1 else q0) * π'.prob π₀ :=
          Finset.sum_le_sum (fun j _ => h7 j)
      _ = ((posVarsAt π i).card : ℚ) * (4 * (m : ℚ) * (if σ then q1 else q0) * π'.prob π₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℚ) * (4 * (m : ℚ) * (if σ then q1 else q0) * π'.prob π₀) := by
          have hk_rat : ((posVarsAt π i).card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk i
          have hnn : 0 ≤ 4 * (m : ℚ) * (if σ then q1 else q0) * π'.prob π₀ :=
            mul_nonneg (mul_nonneg (by positivity) (by cases σ <;> [exact hhide.1; exact hhide.2.1]))
              (π'.nonneg π₀)
          exact mul_le_mul_of_nonneg_right hk_rat hnn
      _ = (if σ then 4 * (m : ℚ) * (k : ℚ) * q1 else 4 * (m : ℚ) * (k : ℚ) * q0) * π'.prob π₀ := by
          cases σ <;> simp <;> ring
  · intro F hF
    dsimp only [π']
    rw [FinDist.expect_mapDist]
    unfold FinDist.expect FinDist.prod
    rw [Fintype.sum_prod_type]
    let allKeep : Fin m → Option Bool := fun _ => none
    have hsingle : (1 / 2 : ℚ) * ∑ p : Projection n m, π.prob p * F p ≤
        ∑ p : Projection n m, ρ.prob allKeep * π.prob p * F (projApplyRestrict allKeep p) := by
      have hsum_nn : 0 ≤ ∑ p : Projection n m, π.prob p * F p :=
        Finset.sum_nonneg (fun p _ => mul_nonneg (π.nonneg p) (hF p))
      have hk_all := mul_le_mul_of_nonneg_right (restrictDist_prob_allKeep hm) hsum_nn
      refine le_trans hk_all (le_of_eq ?_)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [projApplyRestrict_allKeep, mul_assoc]
    have hall : (∑ p : Projection n m, ρ.prob allKeep * π.prob p * F (projApplyRestrict allKeep p)) ≤
        ∑ r : Fin m → Option Bool, ∑ p : Projection n m,
          ρ.prob r * π.prob p * F (projApplyRestrict r p) := by
      refine Finset.single_le_sum (f := fun r =>
          ∑ p : Projection n m, ρ.prob r * π.prob p * F (projApplyRestrict r p))
        (fun r _ => Finset.sum_nonneg (fun p _ =>
          mul_nonneg (mul_nonneg (ρ.nonneg r) (π.nonneg p)) (hF _))) (Finset.mem_univ allKeep)
    exact le_trans hsingle hall

/-- Real-valued square-root bound `x + √x ≤ 2x + 1` for `0 ≤ x` (`[FMT21-E3]`). -/
theorem real_add_sqrt_le {x : ℝ} (hx : 0 ≤ x) : x + Real.sqrt x ≤ 2 * x + 1 := by
  have hsq : Real.sqrt x ≤ x + 1 := by
    have h1 : (Real.sqrt x) ^ 2 ≤ (x + 1) ^ 2 := by
      rw [Real.sq_sqrt hx]
      nlinarith
    exact le_of_sq_le_sq h1 (by linarith)
  linarith

/-- **Theorem 4.5 (`TR20-180`, parameterized by `MaxVarAppearances`):**
For any formula `φ` and `(q₀, q₁)`-hiding projection `π` onto `m ≥ 1` variables with
at most `k` formal variables appearing per position,
`𝔼[L(φ|_π)] ≤ 16 * m² * k² * q₀ * q₁ * (φ.depth + 2) * φ.depth * φ.leafSize + 8 * m * k * √(q₀ q₁) * √(φ.leafSize)`. -/
theorem fmt21_thm4_5_hiding_shrinkage {n m : Nat} (hm : 0 < m)
    (π : FinDist (Projection n m)) {q0 q1 : ℚ} (hhide : IsHidingProj π q0 q1)
    {k : Nat} (hk : MaxVarAppearances π k) (φ : DMFormula n) :
    (π.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) : ℝ) ≤
      16 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) *
          ((φ.depth : ℝ) + 2) * (φ.depth : ℝ) * (φ.leafSize : ℝ) +
        8 * (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
          Real.sqrt (φ.leafSize : ℝ) := by
  obtain ⟨π', hfix', hhalf⟩ := fmt21_lemma4_4_hiding_to_fixing hm π hhide hk
  have hexp_nn : ∀ p : Projection n m, 0 ≤ (minLeafSize (p.applyFn φ.eval) : ℚ) := fun _ =>
    Nat.cast_nonneg _
  have h1 : ((π.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) : ℚ) : ℝ) ≤
      2 * ((π'.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) : ℚ) : ℝ) := by
    have hq := hhalf (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) hexp_nn
    have hq2 : π.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) ≤
        2 * π'.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) := by linarith
    exact_mod_cast hq2
  have h36 := fmt21_thm3_6_fixing_shrinkage π' hfix' φ
  have hq01_nn : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg hhide.1 hhide.2.1
  have hmul : (((4 * (m : ℚ) * (k : ℚ) * q0) * (4 * (m : ℚ) * (k : ℚ) * q1) : ℚ) : ℝ) =
      (4 * (m : ℝ) * (k : ℝ)) ^ 2 * ((q0 * q1 : ℚ) : ℝ) := by push_cast; ring
  have hsqrt : Real.sqrt ((4 * (m : ℝ) * (k : ℝ)) ^ 2 * ((q0 * q1 : ℚ) : ℝ)) =
      (4 * (m : ℝ) * (k : ℝ)) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hmul, hsqrt] at h36
  linarith [mul_le_mul_of_nonneg_left h36 (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Corollary 4.6 (`TR20-180`, raw two-term form):**
Depth-free shrinkage under `(q₀, q₁)`-hiding projections via `[BB94]` balancing. -/
theorem fmt21_cor4_6_hiding_shrinkage {n m : Nat} (hm : 0 < m)
    (π : FinDist (Projection n m)) {q0 q1 : ℚ} (hhide : IsHidingProj π q0 q1)
    {k : Nat} (hk : MaxVarAppearances π k) (f : Assignment n → Bool)
    (hs2 : 2 ≤ minLeafSize f) :
    let s := minLeafSize f
    let r := Nat.sqrt (Nat.log2 s)
    (π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) : ℝ) ≤
      1440 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (r : ℝ)) +
        8 * (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
          (s : ℝ) ^ (1 / 2 + 1 / (2 * (r : ℝ))) := by
  intro s r
  obtain ⟨π', hfix', hhalf⟩ := fmt21_lemma4_4_hiding_to_fixing hm π hhide hk
  have hexp_nn : ∀ p : Projection n m, 0 ≤ (minLeafSize (p.applyFn f) : ℚ) := fun _ =>
    Nat.cast_nonneg _
  have h1 : ((π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) : ℚ) : ℝ) ≤
      2 * ((π'.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) : ℚ) : ℝ) := by
    have hq := hhalf (fun p => (minLeafSize (p.applyFn f) : ℚ)) hexp_nn
    have hq2 : π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) ≤
        2 * π'.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) := by linarith
    exact_mod_cast hq2
  have h37 := fmt21_cor3_7_fixing_shrinkage_general π' hfix' f hs2
  have hq01_nn : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg hhide.1 hhide.2.1
  have hmul : (((4 * (m : ℚ) * (k : ℚ) * q0) * (4 * (m : ℚ) * (k : ℚ) * q1) : ℚ) : ℝ) =
      (4 * (m : ℝ) * (k : ℝ)) ^ 2 * ((q0 * q1 : ℚ) : ℝ) := by push_cast; ring
  have hsqrt : Real.sqrt ((4 * (m : ℝ) * (k : ℝ)) ^ 2 * ((q0 * q1 : ℚ) : ℝ)) =
      (4 * (m : ℝ) * (k : ℝ)) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hmul, hsqrt] at h37
  linarith [mul_le_mul_of_nonneg_left h37 (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Corollary 4.6 (`TR20-180`, combined single-term form via `x + √x ≤ 2x + 1`):**
For any `(q₀, q₁)`-hiding projection onto `m ≥ 1` variables with `MaxVarAppearances π k` and
any function `f` with `s = minLeafSize f ≥ 2`, `r = Nat.sqrt (Nat.log2 s)`,
`𝔼[L(f|_π)] ≤ 1448 * m² * k² * q₀ * q₁ * s^{1 + 9 / r} + 8`. -/
theorem fmt21_cor4_6_combined {n m : Nat} (hm : 0 < m)
    (π : FinDist (Projection n m)) {q0 q1 : ℚ} (hhide : IsHidingProj π q0 q1)
    {k : Nat} (hk : MaxVarAppearances π k) (f : Assignment n → Bool)
    (hs2 : 2 ≤ minLeafSize f) :
    let s := minLeafSize f
    let r := Nat.sqrt (Nat.log2 s)
    (π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) : ℝ) ≤
      1448 * (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) *
          (s : ℝ) ^ (1 + 9 / (r : ℝ)) + 8 := by
  intro s r
  have hraw := fmt21_cor4_6_hiding_shrinkage hm π hhide hk f hs2
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hlog_pos : 1 ≤ Nat.log2 s := by
    by_contra h0
    have hz : Nat.log2 s = 0 := by omega
    have hlt : s < 2 ^ 1 := (Nat.log2_lt (by omega)).mp (by omega)
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hlog_pos
  have hexp_le : (1 / 2 : ℝ) + 1 / (2 * (r : ℝ)) ≤ (1 + 9 / (r : ℝ)) / 2 := by
    have h1 : 1 / (2 * (r : ℝ)) ≤ 9 / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (1 + 9 / (r : ℝ)) / 2 = 1 / 2 + 9 / (2 * (r : ℝ)) := by ring
    rw [h2]
    linarith
  have hrpow_le : (s : ℝ) ^ (1 / 2 + 1 / (2 * (r : ℝ))) ≤ (s : ℝ) ^ ((1 + 9 / (r : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_le
  have hsqrt_pow : (s : ℝ) ^ ((1 + 9 / (r : ℝ)) / 2) = Real.sqrt ((s : ℝ) ^ (1 + 9 / (r : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  let X : ℝ := (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (r : ℝ))
  have hq01 : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg hhide.1 hhide.2.1
  have hX_nn : 0 ≤ X := by positivity
  have hsqrtX : Real.sqrt X = (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
      Real.sqrt ((s : ℝ) ^ (1 + 9 / (r : ℝ))) := by
    dsimp only [X]
    rw [show (m : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (r : ℝ)) =
        (((m : ℝ) * (k : ℝ)) ^ 2 * ((q0 * q1 : ℚ) : ℝ)) * (s : ℝ) ^ (1 + 9 / (r : ℝ)) by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hterm2 : 8 * (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
      (s : ℝ) ^ (1 / 2 + 1 / (2 * (r : ℝ))) ≤ 8 * Real.sqrt X := by
    rw [hsqrtX, ← hsqrt_pow]
    have hcoeff : (0 : ℝ) ≤ 8 * (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) := by positivity
    calc 8 * (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
          (s : ℝ) ^ (1 / 2 + 1 / (2 * (r : ℝ)))
        ≤ 8 * (m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
            (s : ℝ) ^ ((1 + 9 / (r : ℝ)) / 2) := mul_le_mul_of_nonneg_left hrpow_le hcoeff
      _ = 8 * ((m : ℝ) * (k : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ) *
            (s : ℝ) ^ ((1 + 9 / (r : ℝ)) / 2)) := by ring
  have hcomb := real_add_sqrt_le hX_nn
  linarith

end HidingProjections

/-! ## Section 2: Projection Joins & Block-Disjoint Products (`§5`) -/

section ProjectionJoins

/-- Embed a `ProjAtom m₁` into `ProjAtom (m₁ + m₂)` on the left block (`0..m₁-1`). -/
def atomCastAdd {m₁ m₂ : Nat} : ProjAtom m₁ → ProjAtom (m₁ + m₂)
  | .const b => .const b
  | .pvar j pos => .pvar (Fin.castAdd m₂ j) pos

/-- Embed a `ProjAtom m₂` into `ProjAtom (m₁ + m₂)` on the right block (`m₁..m₁+m₂-1`). -/
def atomNatAdd {m₁ m₂ : Nat} : ProjAtom m₂ → ProjAtom (m₁ + m₂)
  | .const b => .const b
  | .pvar j pos => .pvar (Fin.natAdd m₁ j) pos

/-- Deterministic join of two projections `p₁ : Projection n₁ m₁` and `p₂ : Projection n₂ m₂`
onto disjoint variable blocks (`TR20-180 Def 5.1`). -/
def projPair {n₁ m₁ n₂ m₂ : Nat} (p₁ : Projection n₁ m₁) (p₂ : Projection n₂ m₂) :
    Projection (n₁ + n₂) (m₁ + m₂) :=
  Fin.addCases (fun i₁ => atomCastAdd (p₁ i₁)) (fun i₂ => atomNatAdd (p₂ i₂))

/-- Independent join `pi₁ ⊎ pi₂` of two random projections (`TR20-180 Def 5.1`). -/
def projJoin {n₁ m₁ n₂ m₂ : Nat}
    (pi₁ : FinDist (Projection n₁ m₁)) (pi₂ : FinDist (Projection n₂ m₂)) :
    FinDist (Projection (n₁ + n₂) (m₁ + m₂)) :=
  (pi₁.prod pi₂).mapDist (fun pp => projPair pp.1 pp.2)

private theorem projPair_eq_iff {n₁ m₁ n₂ m₂ : Nat}
    (p₁ p₁' : Projection n₁ m₁) (p₂ p₂' : Projection n₂ m₂) :
    projPair p₁ p₂ = projPair p₁' p₂' ↔ p₁ = p₁' ∧ p₂ = p₂' := by
  constructor
  · intro heq
    constructor
    · funext i₁
      have h := congrFun heq (Fin.castAdd n₂ i₁)
      dsimp only [projPair] at h
      rw [Fin.addCases_left, Fin.addCases_left] at h
      cases hp : p₁ i₁ <;> cases hp' : p₁' i₁ <;>
        simp_all [atomCastAdd, Fin.ext_iff]
    · funext i₂
      have h := congrFun heq (Fin.natAdd n₁ i₂)
      dsimp only [projPair] at h
      rw [Fin.addCases_right, Fin.addCases_right] at h
      cases hp : p₂ i₂ <;> cases hp' : p₂' i₂ <;>
        simp_all [atomNatAdd, Fin.ext_iff]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem atomCastAdd_substVar_left {m₁ m₂ : Nat} (a : ProjAtom m₁)
    (j₁ : Fin m₁) (σ : Bool) :
    (atomCastAdd (m₂ := m₂) a).substVar (Fin.castAdd m₂ j₁) σ =
      atomCastAdd (a.substVar j₁ σ) := by
  cases a with
  | const b => rfl
  | pvar j pos =>
      dsimp only [atomCastAdd, ProjAtom.substVar]
      by_cases h : j = j₁
      · subst h; simp
      · have hne : Fin.castAdd m₂ j ≠ Fin.castAdd m₂ j₁ := fun heq =>
          h (Fin.ext (by simpa [Fin.ext_iff] using heq))
        simp [h, hne]

private theorem atomCastAdd_substVar_right {m₁ m₂ : Nat} (a : ProjAtom m₁)
    (j₂ : Fin m₂) (σ : Bool) :
    (atomCastAdd (m₂ := m₂) a).substVar (Fin.natAdd m₁ j₂) σ = atomCastAdd a := by
  cases a with
  | const b => rfl
  | pvar j pos =>
      have hne : Fin.castAdd m₂ j ≠ Fin.natAdd m₁ j₂ := fun heq => by
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      simp [atomCastAdd, ProjAtom.substVar, hne]

private theorem atomNatAdd_substVar_left {m₁ m₂ : Nat} (a : ProjAtom m₂)
    (j₁ : Fin m₁) (σ : Bool) :
    (atomNatAdd (m₁ := m₁) a).substVar (Fin.castAdd m₂ j₁) σ = atomNatAdd a := by
  cases a with
  | const b => rfl
  | pvar j pos =>
      have hne : Fin.natAdd m₁ j ≠ Fin.castAdd m₂ j₁ := fun heq => by
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      simp [atomNatAdd, ProjAtom.substVar, hne]

private theorem atomNatAdd_substVar_right {m₁ m₂ : Nat} (a : ProjAtom m₂)
    (j₂ : Fin m₂) (σ : Bool) :
    (atomNatAdd (m₁ := m₁) a).substVar (Fin.natAdd m₁ j₂) σ =
      atomNatAdd (a.substVar j₂ σ) := by
  cases a with
  | const b => rfl
  | pvar j pos =>
      dsimp only [atomNatAdd, ProjAtom.substVar]
      by_cases h : j = j₂
      · subst h; simp
      · have hne : Fin.natAdd m₁ j ≠ Fin.natAdd m₁ j₂ := fun heq =>
          h (Fin.ext (by simpa [Fin.ext_iff] using heq))
        simp [h, hne]

private theorem projPair_substVar_left {n₁ m₁ n₂ m₂ : Nat}
    (p₁ : Projection n₁ m₁) (p₂ : Projection n₂ m₂) (j₁ : Fin m₁) (σ : Bool) :
    (projPair p₁ p₂).substVar (Fin.castAdd m₂ j₁) σ = projPair (p₁.substVar j₁ σ) p₂ := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp [Projection.substVar, projPair, atomCastAdd_substVar_left]
  · simp [Projection.substVar, projPair, atomNatAdd_substVar_left]

private theorem projPair_substVar_right {n₁ m₁ n₂ m₂ : Nat}
    (p₁ : Projection n₁ m₁) (p₂ : Projection n₂ m₂) (j₂ : Fin m₂) (σ : Bool) :
    (projPair p₁ p₂).substVar (Fin.natAdd m₁ j₂) σ = projPair p₁ (p₂.substVar j₂ σ) := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp [Projection.substVar, projPair, atomCastAdd_substVar_right]
  · simp [Projection.substVar, projPair, atomNatAdd_substVar_right]

/-- **Lemma 5.2 (`TR20-180`):** The disjoint join of two `(q₀, q₁)`-fixing projections is
`(q₀, q₁)`-fixing. -/
theorem fmt21_lemma5_2_join_fixing {n₁ m₁ n₂ m₂ : Nat}
    (pi₁ : FinDist (Projection n₁ m₁)) (pi₂ : FinDist (Projection n₂ m₂)) {q0 q1 : ℚ}
    (h1 : IsFixingProj pi₁ q0 q1) (h2 : IsFixingProj pi₂ q0 q1) :
    IsFixingProj (projJoin pi₁ pi₂) q0 q1 := by
  refine ⟨h1.1, h1.2.1, fun π₀ σ i => ?_⟩
  by_cases hπ₀ : ∃ p₁ p₂, projPair p₁ p₂ = π₀
  · obtain ⟨q₁₀, q₂₀, rfl⟩ := hπ₀
    have hprob_π₀ : (projJoin pi₁ pi₂).prob (projPair q₁₀ q₂₀) = pi₁.prob q₁₀ * pi₂.prob q₂₀ := by
      rw [FinDist.prob_eq_probOf]
      unfold projJoin
      rw [FinDist.probOf_mapDist, FinDist.probOf_prod]
      rw [Finset.sum_eq_single q₁₀]
      · rw [show pi₂.probOf (fun p₂ => projPair q₁₀ p₂ = projPair q₁₀ q₂₀) = pi₂.prob q₂₀ by
            unfold FinDist.probOf
            rw [Finset.sum_eq_single q₂₀]
            · simp
            · intro p₂ _ hne
              have hpne : projPair q₁₀ p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
                hne ((projPair_eq_iff q₁₀ q₁₀ p₂ q₂₀).mp heq).2
              simp [hpne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))]
      · intro p₁ _ hne
        have hz : pi₂.probOf (fun p₂ => projPair p₁ p₂ = projPair q₁₀ q₂₀) = 0 := by
          unfold FinDist.probOf
          apply Finset.sum_eq_zero
          intro p₂ _
          have hpne : projPair p₁ p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
            hne ((projPair_eq_iff p₁ q₁₀ p₂ q₂₀).mp heq).1
          simp [hpne]
        rw [hz, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hprob_π₀]
    unfold projJoin
    rw [FinDist.probOf_mapDist, FinDist.probOf_prod]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · have hrow : ∀ p₁ : Projection n₁ m₁,
          pi₂.probOf (fun p₂ => (projPair p₁ p₂).substAtom (Fin.castAdd n₂ i₁) σ =
            some (projPair q₁₀ q₂₀)) =
            if p₁.substAtom i₁ σ = some q₁₀ then pi₂.prob q₂₀ else 0 := by
        intro p₁
        cases hv : (p₁ i₁).var? with
        | none =>
            have hall : ∀ p₂ : Projection n₂ m₂,
                ((projPair p₁ p₂) (Fin.castAdd n₂ i₁)).var? = none := by
              intro p₂; simp [projPair]; cases hp : p₁ i₁ <;> simp_all [atomCastAdd, ProjAtom.var?]
            simp [Projection.substAtom, hv, hall]
            unfold FinDist.probOf; simp
        | some j₁ =>
            have hvar : ∀ p₂ : Projection n₂ m₂,
                ((projPair p₁ p₂) (Fin.castAdd n₂ i₁)).var? = some (Fin.castAdd m₂ j₁) := by
              intro p₂; simp [projPair]
              cases hp : p₁ i₁ <;> simp_all [atomCastAdd, ProjAtom.var?]
            by_cases hsub : p₁.substVar j₁ σ = q₁₀
            · simp only [Projection.substAtom, hv, hsub, ↓reduceIte]
              unfold FinDist.probOf
              rw [Finset.sum_eq_single q₂₀]
              · simp [hvar q₂₀, projPair_substVar_left, hsub]
              · intro p₂ _ hne
                simp only [hvar p₂, projPair_substVar_left]
                have hpne : projPair (p₁.substVar j₁ σ) p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
                  hne ((projPair_eq_iff _ _ _ _).mp heq).2
                simp [hpne]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · simp only [Projection.substAtom, hv, Option.some.injEq, hsub, ↓reduceIte]
              unfold FinDist.probOf
              apply Finset.sum_eq_zero
              intro p₂ _
              simp only [hvar p₂, Option.some.injEq, projPair_substVar_left]
              have hpne : projPair (p₁.substVar j₁ σ) p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
                hsub ((projPair_eq_iff _ _ _ _).mp heq).1
              simp [hpne]
      simp_rw [hrow]
      have hfac : ∑ p₁ : Projection n₁ m₁,
          pi₁.prob p₁ * (if p₁.substAtom i₁ σ = some q₁₀ then pi₂.prob q₂₀ else 0) =
          pi₁.probOf (fun p₁ => p₁.substAtom i₁ σ = some q₁₀) * pi₂.prob q₂₀ := by
        unfold FinDist.probOf
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p₁ _
        by_cases h : p₁.substAtom i₁ σ = some q₁₀ <;> simp [h, mul_comm]
      rw [hfac]
      calc pi₁.probOf (fun p₁ => p₁.substAtom i₁ σ = some q₁₀) * pi₂.prob q₂₀
          ≤ ((if σ then q1 else q0) * pi₁.prob q₁₀) * pi₂.prob q₂₀ :=
            mul_le_mul_of_nonneg_right (h1.2.2 q₁₀ σ i₁) (pi₂.nonneg q₂₀)
        _ = (if σ then q1 else q0) * (pi₁.prob q₁₀ * pi₂.prob q₂₀) := by ring
    · have hrow : ∀ p₁ : Projection n₁ m₁,
          pi₂.probOf (fun p₂ => (projPair p₁ p₂).substAtom (Fin.natAdd n₁ i₂) σ =
            some (projPair q₁₀ q₂₀)) =
            if p₁ = q₁₀ then pi₂.probOf (fun p₂ => p₂.substAtom i₂ σ = some q₂₀) else 0 := by
        intro p₁
        by_cases hp1 : p₁ = q₁₀
        · subst hp1
          simp only [↓reduceIte]
          unfold FinDist.probOf
          apply Finset.sum_congr rfl
          intro p₂ _
          cases hv : (p₂ i₂).var? with
          | none =>
              have hall : ((projPair p₁ p₂) (Fin.natAdd n₁ i₂)).var? = none := by
                simp [projPair]; cases hp : p₂ i₂ <;> simp_all [atomNatAdd, ProjAtom.var?]
              simp [Projection.substAtom, hv, hall]
          | some j₂ =>
              have hvar : ((projPair p₁ p₂) (Fin.natAdd n₁ i₂)).var? = some (Fin.natAdd m₁ j₂) := by
                simp [projPair]; cases hp : p₂ i₂ <;> simp_all [atomNatAdd, ProjAtom.var?]
              simp only [Projection.substAtom, hv, hvar, Option.some.injEq,
                projPair_substVar_right]
              by_cases hs : p₂.substVar j₂ σ = q₂₀
              · simp [hs]
              · have hpne : projPair p₁ (p₂.substVar j₂ σ) ≠ projPair p₁ q₂₀ := fun heq =>
                  hs ((projPair_eq_iff _ _ _ _).mp heq).2
                simp [hs, hpne]
        · simp only [hp1, ↓reduceIte]
          unfold FinDist.probOf
          apply Finset.sum_eq_zero
          intro p₂ _
          cases hv : (p₂ i₂).var? with
          | none =>
              have hall : ((projPair p₁ p₂) (Fin.natAdd n₁ i₂)).var? = none := by
                simp [projPair]; cases hp : p₂ i₂ <;> simp_all [atomNatAdd, ProjAtom.var?]
              simp [Projection.substAtom, hall]
          | some j₂ =>
              have hvar : ((projPair p₁ p₂) (Fin.natAdd n₁ i₂)).var? = some (Fin.natAdd m₁ j₂) := by
                simp [projPair]; cases hp : p₂ i₂ <;> simp_all [atomNatAdd, ProjAtom.var?]
              simp only [Projection.substAtom, hvar, Option.some.injEq, projPair_substVar_right]
              have hpne : projPair p₁ (p₂.substVar j₂ σ) ≠ projPair q₁₀ q₂₀ := fun heq =>
                hp1 ((projPair_eq_iff _ _ _ _).mp heq).1
              simp [hpne]
      simp_rw [hrow]
      rw [Finset.sum_eq_single q₁₀]
      · simp only [↓reduceIte]
        calc pi₁.prob q₁₀ * pi₂.probOf (fun p₂ => p₂.substAtom i₂ σ = some q₂₀)
            ≤ pi₁.prob q₁₀ * ((if σ then q1 else q0) * pi₂.prob q₂₀) :=
              mul_le_mul_of_nonneg_left (h2.2.2 q₂₀ σ i₂) (pi₁.nonneg q₁₀)
          _ = (if σ then q1 else q0) * (pi₁.prob q₁₀ * pi₂.prob q₂₀) := by ring
      · intro p₁ _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hz : (projJoin pi₁ pi₂).probOf (fun p => p.substAtom i σ = some π₀) = 0 := by
      unfold projJoin
      rw [FinDist.probOf_mapDist]
      unfold FinDist.probOf
      apply Finset.sum_eq_zero
      intro pp _
      rcases pp with ⟨p₁, p₂⟩
      cases hv : ((projPair p₁ p₂) i).var? with
      | none => simp [Projection.substAtom, hv]
      | some j =>
          have hne : (projPair p₁ p₂).substVar j σ ≠ π₀ := by
            refine Fin.addCases
              (motive := fun j => (projPair p₁ p₂).substVar j σ ≠ π₀)
              (fun j₁ heq => hπ₀ ⟨p₁.substVar j₁ σ, p₂, by rw [← projPair_substVar_left, heq]⟩)
              (fun j₂ heq => hπ₀ ⟨p₁, p₂.substVar j₂ σ, by rw [← projPair_substVar_right, heq]⟩) j
          simp [Projection.substAtom, hv, hne]
    rw [hz]
    exact mul_nonneg (by cases σ <;> [exact h1.1; exact h1.2.1]) ((projJoin pi₁ pi₂).nonneg π₀)

/-- **Lemma 5.3 (`TR20-180`):** The disjoint join of two `(q₀, q₁)`-hiding projections is
`(q₀, q₁)`-hiding. -/
theorem fmt21_lemma5_3_join_hiding {n₁ m₁ n₂ m₂ : Nat}
    (pi₁ : FinDist (Projection n₁ m₁)) (pi₂ : FinDist (Projection n₂ m₂)) {q0 q1 : ℚ}
    (h1 : IsHidingProj pi₁ q0 q1) (h2 : IsHidingProj pi₂ q0 q1) :
    IsHidingProj (projJoin pi₁ pi₂) q0 q1 := by
  refine ⟨h1.1, h1.2.1, fun π₀ σ i j => ?_⟩
  by_cases hπ₀ : ∃ q₁₀ q₂₀, projPair q₁₀ q₂₀ = π₀
  · obtain ⟨q₁₀, q₂₀, rfl⟩ := hπ₀
    unfold projJoin
    rw [FinDist.probOf_mapDist, FinDist.probOf_mapDist, FinDist.probOf_prod, FinDist.probOf_prod]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · have hL : ∀ p₁ : Projection n₁ m₁,
            pi₂.probOf (fun p₂ => (projPair p₁ p₂ (Fin.castAdd n₂ i₁)).var? =
                some (Fin.castAdd m₂ j₁) ∧
              (projPair p₁ p₂).substVar (Fin.castAdd m₂ j₁) σ = projPair q₁₀ q₂₀) =
            if (p₁ i₁).var? = some j₁ ∧ p₁.substVar j₁ σ = q₁₀ then pi₂.prob q₂₀ else 0 := by
          intro p₁
          have hvar : ∀ p₂, ((projPair p₁ p₂) (Fin.castAdd n₂ i₁)).var? = some (Fin.castAdd m₂ j₁) ↔
              (p₁ i₁).var? = some j₁ := by
            intro p₂; simp [projPair]
            cases p₁ i₁ <;> simp [atomCastAdd, ProjAtom.var?, Fin.ext_iff]
          by_cases hcond : (p₁ i₁).var? = some j₁ ∧ p₁.substVar j₁ σ = q₁₀
          · simp only [hcond, and_self, ↓reduceIte]
            unfold FinDist.probOf
            rw [Finset.sum_eq_single q₂₀]
            · simp [hvar q₂₀, hcond.1, projPair_substVar_left, hcond.2]
            · intro p₂ _ hne
              have hpne : projPair (p₁.substVar j₁ σ) p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
                hne ((projPair_eq_iff _ _ _ _).mp heq).2
              simp [hvar p₂, hcond.1, projPair_substVar_left, hpne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · simp only [hcond, ↓reduceIte]
            unfold FinDist.probOf
            apply Finset.sum_eq_zero
            intro p₂ _
            by_cases hv' : (p₁ i₁).var? = some j₁
            · have hsne : p₁.substVar j₁ σ ≠ q₁₀ := fun hs => hcond ⟨hv', hs⟩
              have hpne : projPair (p₁.substVar j₁ σ) p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
                hsne ((projPair_eq_iff _ _ _ _).mp heq).1
              simp [hvar p₂, hv', projPair_substVar_left, hpne]
            · simp [hvar p₂, hv']
        have hR : ∀ p₁ : Projection n₁ m₁,
            pi₂.probOf (fun p₂ => (projPair p₁ p₂).substVar (Fin.castAdd m₂ j₁) σ =
              projPair q₁₀ q₂₀) =
            if p₁.substVar j₁ σ = q₁₀ then pi₂.prob q₂₀ else 0 := by
          intro p₁
          simp_rw [projPair_substVar_left]
          by_cases hs : p₁.substVar j₁ σ = q₁₀
          · simp only [hs, ↓reduceIte]
            unfold FinDist.probOf
            rw [Finset.sum_eq_single q₂₀]
            · simp
            · intro p₂ _ hne
              have hpne : projPair q₁₀ p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
                hne ((projPair_eq_iff _ _ _ _).mp heq).2
              simp [hpne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · simp only [hs, ↓reduceIte]
            unfold FinDist.probOf
            apply Finset.sum_eq_zero
            intro p₂ _
            have hpne : projPair (p₁.substVar j₁ σ) p₂ ≠ projPair q₁₀ q₂₀ := fun heq =>
              hs ((projPair_eq_iff _ _ _ _).mp heq).1
            simp [hpne]
        simp_rw [hL, hR]
        have hfL : ∑ p₁ : Projection n₁ m₁, pi₁.prob p₁ *
            (if (p₁ i₁).var? = some j₁ ∧ p₁.substVar j₁ σ = q₁₀ then pi₂.prob q₂₀ else 0) =
            pi₁.probOf (fun p₁ => (p₁ i₁).var? = some j₁ ∧ p₁.substVar j₁ σ = q₁₀) *
              pi₂.prob q₂₀ := by
          unfold FinDist.probOf; rw [Finset.sum_mul]; apply Finset.sum_congr rfl
          intro p₁ _; by_cases h : (p₁ i₁).var? = some j₁ ∧ p₁.substVar j₁ σ = q₁₀ <;>
            simp [h, mul_comm]
        have hfR : ∑ p₁ : Projection n₁ m₁, pi₁.prob p₁ *
            (if p₁.substVar j₁ σ = q₁₀ then pi₂.prob q₂₀ else 0) =
            pi₁.probOf (fun p₁ => p₁.substVar j₁ σ = q₁₀) * pi₂.prob q₂₀ := by
          unfold FinDist.probOf; rw [Finset.sum_mul]; apply Finset.sum_congr rfl
          intro p₁ _; by_cases h : p₁.substVar j₁ σ = q₁₀ <;> simp [h, mul_comm]
        rw [hfL, hfR]
        calc pi₁.probOf (fun p₁ => (p₁ i₁).var? = some j₁ ∧ p₁.substVar j₁ σ = q₁₀) * pi₂.prob q₂₀
            ≤ ((if σ then q1 else q0) * pi₁.probOf (fun p₁ => p₁.substVar j₁ σ = q₁₀)) *
                pi₂.prob q₂₀ := mul_le_mul_of_nonneg_right (h1.2.2 q₁₀ σ i₁ j₁) (pi₂.nonneg q₂₀)
          _ = (if σ then q1 else q0) *
                (pi₁.probOf (fun p₁ => p₁.substVar j₁ σ = q₁₀) * pi₂.prob q₂₀) := by ring
      · have hzL : ∑ p₁ : Projection n₁ m₁, pi₁.prob p₁ *
            pi₂.probOf (fun p₂ => (projPair p₁ p₂ (Fin.castAdd n₂ i₁)).var? =
                some (Fin.natAdd m₁ j₂) ∧
              (projPair p₁ p₂).substVar (Fin.natAdd m₁ j₂) σ = projPair q₁₀ q₂₀) = 0 := by
          apply Finset.sum_eq_zero; intro p₁ _
          have hno : ∀ p₂ : Projection n₂ m₂,
              (projPair p₁ p₂ (Fin.castAdd n₂ i₁)).var? ≠ some (Fin.natAdd m₁ j₂) := by
            intro p₂; simp [projPair]
            cases p₁ i₁ with
            | const _ => simp [atomCastAdd, ProjAtom.var?]
            | pvar j _ =>
                simp only [atomCastAdd, ProjAtom.var?, Option.some.injEq]
                intro heq
                have hv := congrArg Fin.val heq
                simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
                omega
          have h0 : pi₂.probOf (fun p₂ => (projPair p₁ p₂ (Fin.castAdd n₂ i₁)).var? =
              some (Fin.natAdd m₁ j₂) ∧
              (projPair p₁ p₂).substVar (Fin.natAdd m₁ j₂) σ = projPair q₁₀ q₂₀) = 0 := by
            unfold FinDist.probOf; apply Finset.sum_eq_zero; intro p₂ _; simp [hno p₂]
          rw [h0, mul_zero]
        rw [hzL]
        refine mul_nonneg (by cases σ <;> [exact h1.1; exact h1.2.1]) ?_
        exact Finset.sum_nonneg (fun p₁ _ => mul_nonneg (pi₁.nonneg p₁) (pi₂.probOf_nonneg _))
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · have hzL : ∑ p₁ : Projection n₁ m₁, pi₁.prob p₁ *
            pi₂.probOf (fun p₂ => (projPair p₁ p₂ (Fin.natAdd n₁ i₂)).var? =
                some (Fin.castAdd m₂ j₁) ∧
              (projPair p₁ p₂).substVar (Fin.castAdd m₂ j₁) σ = projPair q₁₀ q₂₀) = 0 := by
          apply Finset.sum_eq_zero; intro p₁ _
          have hno : ∀ p₂ : Projection n₂ m₂,
              (projPair p₁ p₂ (Fin.natAdd n₁ i₂)).var? ≠ some (Fin.castAdd m₂ j₁) := by
            intro p₂; simp [projPair]
            cases p₂ i₂ with
            | const _ => simp [atomNatAdd, ProjAtom.var?]
            | pvar j _ =>
                simp only [atomNatAdd, ProjAtom.var?, Option.some.injEq]
                intro heq
                have hv := congrArg Fin.val heq
                simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
                omega
          have h0 : pi₂.probOf (fun p₂ => (projPair p₁ p₂ (Fin.natAdd n₁ i₂)).var? =
              some (Fin.castAdd m₂ j₁) ∧
              (projPair p₁ p₂).substVar (Fin.castAdd m₂ j₁) σ = projPair q₁₀ q₂₀) = 0 := by
            unfold FinDist.probOf; apply Finset.sum_eq_zero; intro p₂ _; simp [hno p₂]
          rw [h0, mul_zero]
        rw [hzL]
        refine mul_nonneg (by cases σ <;> [exact h1.1; exact h1.2.1]) ?_
        exact Finset.sum_nonneg (fun p₁ _ => mul_nonneg (pi₁.nonneg p₁) (pi₂.probOf_nonneg _))
      · have hL : ∀ p₁ : Projection n₁ m₁,
            pi₂.probOf (fun p₂ => (projPair p₁ p₂ (Fin.natAdd n₁ i₂)).var? =
                some (Fin.natAdd m₁ j₂) ∧
              (projPair p₁ p₂).substVar (Fin.natAdd m₁ j₂) σ = projPair q₁₀ q₂₀) =
            if p₁ = q₁₀ then
              pi₂.probOf (fun p₂ => (p₂ i₂).var? = some j₂ ∧ p₂.substVar j₂ σ = q₂₀)
            else 0 := by
          intro p₁
          have hvar : ∀ p₂, ((projPair p₁ p₂) (Fin.natAdd n₁ i₂)).var? = some (Fin.natAdd m₁ j₂) ↔
              (p₂ i₂).var? = some j₂ := by
            intro p₂; simp [projPair]
            cases p₂ i₂ <;> simp [atomNatAdd, ProjAtom.var?, Fin.ext_iff]
          by_cases hp1 : p₁ = q₁₀
          · subst hp1
            simp only [↓reduceIte]
            unfold FinDist.probOf; apply Finset.sum_congr rfl; intro p₂ _
            simp only [hvar p₂, projPair_substVar_right]
            by_cases h1v : (p₂ i₂).var? = some j₂ <;> by_cases h2s : p₂.substVar j₂ σ = q₂₀
            · simp [h1v, h2s]
            · have hpne : projPair p₁ (p₂.substVar j₂ σ) ≠ projPair p₁ q₂₀ := fun heq =>
                h2s ((projPair_eq_iff _ _ _ _).mp heq).2
              simp [h1v, h2s, hpne]
            · simp [h1v]
            · simp [h1v]
          · simp only [hp1, ↓reduceIte]
            unfold FinDist.probOf; apply Finset.sum_eq_zero; intro p₂ _
            simp only [projPair_substVar_right]
            have hpne : projPair p₁ (p₂.substVar j₂ σ) ≠ projPair q₁₀ q₂₀ := fun heq =>
              hp1 ((projPair_eq_iff _ _ _ _).mp heq).1
            simp [hpne]
        have hR : ∀ p₁ : Projection n₁ m₁,
            pi₂.probOf (fun p₂ => (projPair p₁ p₂).substVar (Fin.natAdd m₁ j₂) σ =
              projPair q₁₀ q₂₀) =
            if p₁ = q₁₀ then pi₂.probOf (fun p₂ => p₂.substVar j₂ σ = q₂₀) else 0 := by
          intro p₁
          simp_rw [projPair_substVar_right]
          by_cases hp1 : p₁ = q₁₀
          · subst hp1
            simp only [↓reduceIte]
            unfold FinDist.probOf; apply Finset.sum_congr rfl; intro p₂ _
            by_cases hs : p₂.substVar j₂ σ = q₂₀
            · simp [hs]
            · have hpne : projPair p₁ (p₂.substVar j₂ σ) ≠ projPair p₁ q₂₀ := fun heq =>
                hs ((projPair_eq_iff _ _ _ _).mp heq).2
              simp [hs, hpne]
          · simp only [hp1, ↓reduceIte]
            unfold FinDist.probOf; apply Finset.sum_eq_zero; intro p₂ _
            have hpne : projPair p₁ (p₂.substVar j₂ σ) ≠ projPair q₁₀ q₂₀ := fun heq =>
              hp1 ((projPair_eq_iff _ _ _ _).mp heq).1
            simp [hpne]
        simp_rw [hL, hR]
        rw [Finset.sum_eq_single q₁₀, Finset.sum_eq_single q₁₀]
        · simp only [↓reduceIte]
          calc pi₁.prob q₁₀ * pi₂.probOf (fun p₂ => (p₂ i₂).var? = some j₂ ∧ p₂.substVar j₂ σ = q₂₀)
              ≤ pi₁.prob q₁₀ * ((if σ then q1 else q0) * pi₂.probOf (fun p₂ => p₂.substVar j₂ σ = q₂₀)) :=
                mul_le_mul_of_nonneg_left (h2.2.2 q₂₀ σ i₂ j₂) (pi₁.nonneg q₁₀)
            _ = (if σ then q1 else q0) * (pi₁.prob q₁₀ * pi₂.probOf (fun p₂ => p₂.substVar j₂ σ = q₂₀)) := by
                ring
        · intro p₁ _ hne; simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro p₁ _ hne; simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hz : (projJoin pi₁ pi₂).probOf (fun p => (p i).var? = some j ∧ p.substVar j σ = π₀) = 0 := by
      unfold projJoin
      rw [FinDist.probOf_mapDist]
      unfold FinDist.probOf
      apply Finset.sum_eq_zero
      intro pp _
      rcases pp with ⟨p₁, p₂⟩
      have hne : (projPair p₁ p₂).substVar j σ ≠ π₀ := by
        refine Fin.addCases
          (motive := fun j => (projPair p₁ p₂).substVar j σ ≠ π₀)
          (fun j₁ heq => hπ₀ ⟨p₁.substVar j₁ σ, p₂, by rw [← projPair_substVar_left, heq]⟩)
          (fun j₂ heq => hπ₀ ⟨p₁, p₂.substVar j₂ σ, by rw [← projPair_substVar_right, heq]⟩) j
      simp [hne]
    rw [hz]
    exact mul_nonneg (by cases σ <;> [exact h1.1; exact h1.2.1])
      ((projJoin pi₁ pi₂).probOf_nonneg _)

/-- Pack `m` single-variable projections `ps : Fin m → Projection k 1` into one
block-disjoint projection `Projection (m * k) m` assigning block `i` only to `y_i`. -/
def blockProjPack {m k : Nat} (hk : 0 < k) (ps : Fin m → Projection k 1) :
    Projection (m * k) m := fun e =>
  match ps (blockIdx hk e) (blockOff hk e) with
  | .const b => .const b
  | .pvar _ pos => .pvar (blockIdx hk e) pos

/-- `m`-fold independent block join `π^m` of single-variable projections
`π : Fin m → FinDist (Projection k 1)`. -/
def blockProjJoin {m k : Nat} (hk : 0 < k) (π : Fin m → FinDist (Projection k 1)) :
    FinDist (Projection (m * k) m) :=
  (FinDist.pi π).mapDist (blockProjPack hk)

private theorem blockProjPack_inj {m k : Nat} (hk : 0 < k) :
    Function.Injective (blockProjPack (m := m) (k := k) hk) := by
  intro ps₁ ps₂ heq
  funext i j
  have h := congrFun heq (blockCoord i j)
  dsimp only [blockProjPack] at h
  rw [blockIdx_blockCoord hk i j, blockOff_blockCoord hk i j] at h
  cases h1 : ps₁ i j <;> cases h2 : ps₂ i j <;> simp_all

private theorem blockProjPack_substVar {m k : Nat} (hk : 0 < k)
    (ps : Fin m → Projection k 1) (j : Fin m) (σ : Bool) :
    (blockProjPack hk ps).substVar j σ =
      blockProjPack hk (Function.update ps j ((ps j).substVar 0 σ)) := by
  funext e
  dsimp only [Projection.substVar, blockProjPack]
  by_cases hbi : blockIdx hk e = j
  · subst hbi
    rw [Function.update_self]
    cases hpe : ps (blockIdx hk e) (blockOff hk e) with
    | const b => simp [Projection.substVar, ProjAtom.substVar, hpe]
    | pvar u pos =>
        rw [Fin.eq_zero u]
        simp [Projection.substVar, ProjAtom.substVar, hpe]
  · rw [Function.update_of_ne hbi]
    cases hpe : ps (blockIdx hk e) (blockOff hk e) with
    | const b => simp [ProjAtom.substVar]
    | pvar u pos => simp [ProjAtom.substVar, hbi]

private theorem blockProjPack_var? {m k : Nat} (hk : 0 < k)
    (ps : Fin m → Projection k 1) (e : Fin (m * k)) (j : Fin m) :
    (blockProjPack hk ps e).var? = some j ↔
      blockIdx hk e = j ∧ (ps j (blockOff hk e)).var? = some 0 := by
  dsimp only [blockProjPack]
  cases hpe : ps (blockIdx hk e) (blockOff hk e) with
  | const b =>
      simp only [ProjAtom.var?, reduceCtorEq, false_iff, not_and]
      intro hb
      subst hb
      simp [hpe]
  | pvar u pos =>
      rw [Fin.eq_zero u] at hpe
      simp only [ProjAtom.var?, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, by simp [hpe]⟩
      · rintro ⟨hb, _⟩; exact hb

/-- Every block-disjoint projection `blockProjJoin hk π` mentions at most `1` formal
variable at any input coordinate (`Remark 4.9`, so Lemma 4.4 incurs factor `m`, not `m²`). -/
theorem blockProjJoin_maxVars_one {m k : Nat} (hk : 0 < k)
    (π : Fin m → FinDist (Projection k 1)) :
    MaxVarAppearances (blockProjJoin hk π) 1 := by
  intro e
  have hsub : posVarsAt (blockProjJoin hk π) e ⊆ ({blockIdx hk e} : Finset (Fin m)) := by
    intro j hj
    obtain ⟨p, hp_pos, hp_var⟩ := (Finset.mem_filter.mp hj).2
    have hex : ∃ ps : Fin m → Projection k 1, blockProjPack hk ps = p := by
      by_contra hnone
      have hp0 : (blockProjJoin hk π).prob p = 0 := by
        dsimp only [blockProjJoin, FinDist.mapDist]
        apply Finset.sum_eq_zero
        intro ps _
        have hne : blockProjPack hk ps ≠ p := fun heq => hnone ⟨ps, heq⟩
        simp [hne]
      linarith
    obtain ⟨ps, rfl⟩ := hex
    have hb := ((blockProjPack_var? hk ps e j).mp hp_var).1
    exact Finset.mem_singleton.mpr hb.symm
  have hs := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hs
  exact hs

private theorem blockProjJoin_coord_factor {m' k : Nat} (hk : 0 < k)
    (π : Fin (m' + 1) → FinDist (Projection k 1))
    (j₀ : Fin (m' + 1)) (ps₀ : Fin (m' + 1) → Projection k 1)
    (P : Projection k 1 → Prop) [DecidablePred P]
    (E : Projection ((m' + 1) * k) (m' + 1) → Prop) [DecidablePred E]
    (hiff : ∀ ps : Fin (m' + 1) → Projection k 1,
      E (blockProjPack hk ps) ↔ P (ps j₀) ∧ ∀ i ∈ Finset.univ.erase j₀, ps i = ps₀ i) :
    (blockProjJoin hk π).probOf E =
      (∏ i ∈ Finset.univ.erase j₀, (π i).prob (ps₀ i)) * (π j₀).probOf P := by
  unfold blockProjJoin
  rw [FinDist.probOf_mapDist]
  unfold FinDist.probOf FinDist.pi
  let splitFn (i : Fin (m' + 1)) (q : Projection k 1) : ℚ :=
    if i = j₀ then (if P q then (π j₀).prob q else 0)
    else (if q = ps₀ i then (π i).prob q else 0)
  have hfact : ∀ ps : Fin (m' + 1) → Projection k 1,
      (if E (blockProjPack hk ps) then ∏ i : Fin (m' + 1), (π i).prob (ps i) else 0) =
      ∏ i : Fin (m' + 1), splitFn i (ps i) := by
    intro ps
    rw [← Finset.mul_prod_erase Finset.univ (fun i => splitFn i (ps i)) (Finset.mem_univ j₀)]
    by_cases hc : E (blockProjPack hk ps)
    · obtain ⟨hpj, hrest⟩ := (hiff ps).mp hc
      simp only [hc, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (π i).prob (ps i)) (Finset.mem_univ j₀)]
      congr 1
      · simp [splitFn, hpj]
      · apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        simp [splitFn, hne, hrest i hi]
    · simp only [hc, ↓reduceIte]
      by_cases hpj : P (ps j₀)
      · have hex : ∃ i ∈ Finset.univ.erase j₀, ps i ≠ ps₀ i := by
          by_contra hall; push Not at hall; exact hc ((hiff ps).mpr ⟨hpj, hall⟩)
        obtain ⟨i, hi_mem, hi_ne⟩ := hex
        have hzp : (∏ i' ∈ Finset.univ.erase j₀, splitFn i' (ps i')) = 0 :=
          Finset.prod_eq_zero hi_mem (by
            have hne : i ≠ j₀ := (Finset.mem_erase.mp hi_mem).1
            simp [splitFn, hne, hi_ne])
        rw [hzp, mul_zero]
      · simp [splitFn, hpj]
  simp_rw [hfact, ← Fintype.prod_sum splitFn]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ q : Projection k 1, splitFn i q)
    (Finset.mem_univ j₀), mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    simp [splitFn, hne]
  · simp [splitFn]

/-- **Block-Product Extension of `Lemma 5.3`:** If every slice projection `π i` is
`(q₀, q₁)`-hiding (with `0 ≤ q₀, q₁`), then `blockProjJoin hk π` is `(q₀, q₁)`-hiding. -/
theorem blockProjJoin_isHiding {m k : Nat} (hk : 0 < k)
    (π : Fin m → FinDist (Projection k 1)) {q0 q1 : ℚ}
    (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (hhide : ∀ i : Fin m, IsHidingProj (π i) q0 q1) :
    IsHidingProj (blockProjJoin hk π) q0 q1 := by
  cases m with
  | zero =>
      refine ⟨hq0, hq1, fun _ _ e j => Fin.elim0 j⟩
  | succ m' =>
      refine ⟨hq0, hq1, fun π₀ σ e j => ?_⟩
      by_cases hπ₀ : ∃ ps₀ : Fin (m' + 1) → Projection k 1, blockProjPack hk ps₀ = π₀
      · obtain ⟨ps₀, rfl⟩ := hπ₀
        by_cases hbi : blockIdx hk e = j
        · subst hbi
          let j₀ := blockIdx hk e
          let off := blockOff hk e
          have hprobL := blockProjJoin_coord_factor hk π j₀ ps₀
            (fun q => (q off).var? = some 0 ∧ q.substVar 0 σ = ps₀ j₀)
            (fun p => (p e).var? = some j₀ ∧ p.substVar j₀ σ = blockProjPack hk ps₀)
            (fun ps => by
              rw [blockProjPack_var? hk ps e j₀, blockProjPack_substVar hk ps j₀ σ]
              constructor
              · rintro ⟨⟨_, hv⟩, heq⟩
                have hinj := blockProjPack_inj hk heq
                refine ⟨⟨hv, by simpa using congrFun hinj j₀⟩, fun i hi => ?_⟩
                have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
                simpa [Function.update_of_ne hne] using congrFun hinj i
              · rintro ⟨⟨hv, hs0⟩, hrest⟩
                refine ⟨⟨rfl, hv⟩, ?_⟩
                congr 1; funext i
                by_cases hij : i = j₀
                · subst hij; simpa using hs0
                · simp [Function.update_of_ne hij,
                    hrest i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)])
          have hprobR := blockProjJoin_coord_factor hk π j₀ ps₀
            (fun q => q.substVar 0 σ = ps₀ j₀)
            (fun p => p.substVar j₀ σ = blockProjPack hk ps₀)
            (fun ps => by
              rw [blockProjPack_substVar hk ps j₀ σ]
              constructor
              · intro heq
                have hinj := blockProjPack_inj hk heq
                refine ⟨by simpa using congrFun hinj j₀, fun i hi => ?_⟩
                have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
                simpa [Function.update_of_ne hne] using congrFun hinj i
              · rintro ⟨hs0, hrest⟩
                congr 1; funext i
                by_cases hij : i = j₀
                · subst hij; simpa using hs0
                · simp [Function.update_of_ne hij,
                    hrest i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)])
          rw [hprobL, hprobR]
          have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j₀, (π i).prob (ps₀ i) :=
            Finset.prod_nonneg (fun i _ => (π i).nonneg _)
          calc (∏ i ∈ Finset.univ.erase j₀, (π i).prob (ps₀ i)) *
                (π j₀).probOf (fun q => (q off).var? = some 0 ∧ q.substVar 0 σ = ps₀ j₀)
              ≤ (∏ i ∈ Finset.univ.erase j₀, (π i).prob (ps₀ i)) *
                  ((if σ then q1 else q0) * (π j₀).probOf (fun q => q.substVar 0 σ = ps₀ j₀)) :=
                mul_le_mul_of_nonneg_left ((hhide j₀).2.2 (ps₀ j₀) σ off 0) hprod_nn
            _ = (if σ then q1 else q0) * ((∏ i ∈ Finset.univ.erase j₀, (π i).prob (ps₀ i)) *
                  (π j₀).probOf (fun q => q.substVar 0 σ = ps₀ j₀)) := by ring
        · have hz : (blockProjJoin hk π).probOf
              (fun p => (p e).var? = some j ∧ p.substVar j σ = blockProjPack hk ps₀) = 0 := by
            unfold blockProjJoin
            rw [FinDist.probOf_mapDist]
            unfold FinDist.probOf
            apply Finset.sum_eq_zero
            intro ps _
            have hne : (blockProjPack hk ps e).var? ≠ some j := fun hv =>
              hbi ((blockProjPack_var? hk ps e j).mp hv).1
            simp [hne]
          rw [hz]
          exact mul_nonneg (by cases σ <;> [exact hq0; exact hq1])
            ((blockProjJoin hk π).probOf_nonneg _)
      · have hz : (blockProjJoin hk π).probOf
            (fun p => (p e).var? = some j ∧ p.substVar j σ = π₀) = 0 := by
          unfold blockProjJoin
          rw [FinDist.probOf_mapDist]
          unfold FinDist.probOf
          apply Finset.sum_eq_zero
          intro ps _
          have hne : (blockProjPack hk ps).substVar j σ ≠ π₀ := by
            intro heq
            apply hπ₀
            refine ⟨Function.update ps j ((ps j).substVar 0 σ), ?_⟩
            rw [← blockProjPack_substVar hk ps j σ, heq]
          simp [hne]
        rw [hz]
        exact mul_nonneg (by cases σ <;> [exact hq0; exact hq1])
          ((blockProjJoin hk π).probOf_nonneg _)

private def flipLiterals {m : Nat} (posVec : Fin m → Bool) : DMFormula m → DMFormula m
  | .const b => .const b
  | .lit i pos => .lit i (if posVec i then pos else !pos)
  | .and a b => .and (flipLiterals posVec a) (flipLiterals posVec b)
  | .or a b => .or (flipLiterals posVec a) (flipLiterals posVec b)

private theorem flipLiterals_leafSize {m : Nat} (posVec : Fin m → Bool) :
    ∀ φ : DMFormula m, (flipLiterals posVec φ).leafSize = φ.leafSize
  | .const _ => rfl
  | .lit _ _ => rfl
  | .and a b => by
      simp [flipLiterals, DMFormula.leafSize, flipLiterals_leafSize posVec a,
        flipLiterals_leafSize posVec b]
  | .or a b => by
      simp [flipLiterals, DMFormula.leafSize, flipLiterals_leafSize posVec a,
        flipLiterals_leafSize posVec b]

private theorem flipLiterals_eval {m : Nat} (posVec : Fin m → Bool) :
    ∀ (φ : DMFormula m) (y : Assignment m),
      (flipLiterals posVec φ).eval y = φ.eval (fun i => if posVec i then y i else !y i)
  | .const _, _ => rfl
  | .lit i pos, y => by
      dsimp only [flipLiterals, DMFormula.eval]
      cases posVec i <;> cases pos <;> simp
  | .and a b, y => by
      simp [flipLiterals, DMFormula.eval, flipLiterals_eval posVec a y, flipLiterals_eval posVec b y]
  | .or a b, y => by
      simp [flipLiterals, DMFormula.eval, flipLiterals_eval posVec a y, flipLiterals_eval posVec b y]

private theorem minLeafSize_flip_eq {m : Nat} (f : Assignment m → Bool) (posVec : Fin m → Bool) :
    minLeafSize (fun y => f (fun i => if posVec i then y i else !y i)) = minLeafSize f := by
  apply le_antisymm
  · obtain ⟨φ, hev, hsz, _⟩ := exists_minimal_dmFormula f
    calc minLeafSize (fun y => f (fun i => if posVec i then y i else !y i))
        ≤ (flipLiterals posVec φ).leafSize := minLeafSize_le_leafSize (fun y => by
            rw [flipLiterals_eval, hev])
      _ = φ.leafSize := flipLiterals_leafSize posVec φ
      _ = minLeafSize f := hsz
  · let g : Assignment m → Bool := fun y => f (fun i => if posVec i then y i else !y i)
    obtain ⟨ψ, hev, hsz, _⟩ := exists_minimal_dmFormula g
    calc minLeafSize f
        ≤ (flipLiterals posVec ψ).leafSize := minLeafSize_le_leafSize (fun y => by
            rw [flipLiterals_eval, hev]
            dsimp only [g]
            congr 1; funext i
            cases posVec i <;> simp)
      _ = ψ.leafSize := flipLiterals_leafSize posVec ψ
      _ = minLeafSize g := hsz

/-- **Slice Lower Bound on Block Composition:** When every slice projection `ps i` preserves
non-constancy of `g`, `(f ⋄ g)|_{blockProjPack hk ps}` equals `f` up to literal flips and
hence `minLeafSize f ≤ minLeafSize ((blockProjPack hk ps).applyFn (blockComp f g))`. -/
theorem blockProjPack_blockComp_minLeafSize_ge {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (ps : Fin m → Projection k 1)
    (hnc : ∀ i : Fin m, NonConstant ((ps i).applyFn g)) :
    minLeafSize f ≤ minLeafSize ((blockProjPack hk ps).applyFn (blockComp f g)) := by
  let posVec : Fin m → Bool := fun i => (ps i).applyFn g (fun _ => true)
  have heq : (blockProjPack hk ps).applyFn (blockComp f g) =
      fun y => f (fun i => if posVec i then y i else !y i) := by
    funext y
    dsimp only [Projection.applyFn, blockComp]
    congr 1
    funext i
    have hslice : blockSlice (fun e => (blockProjPack hk ps e).eval y) i =
        fun j => (ps i j).eval (fun _ => y i) := by
      funext j
      dsimp only [blockSlice, blockProjPack]
      rw [blockIdx_blockCoord hk i j, blockOff_blockCoord hk i j]
      cases ps i j with
      | const b => rfl
      | pvar u pos => rw [Fin.eq_zero u]; rfl
    rw [hslice]
    change (ps i).applyFn g (fun _ => y i) = if posVec i then y i else !y i
    obtain ⟨u₁, u₀, hdiff⟩ := hnc i
    have hne : (ps i).applyFn g (fun _ => true) ≠ (ps i).applyFn g (fun _ => false) := by
      intro heqb
      have hu1 : u₁ = if u₁ 0 then (fun _ => true) else (fun _ => false) := by
        funext x; rw [Fin.eq_zero x]; cases u₁ 0 <;> rfl
      have hu0 : u₀ = if u₀ 0 then (fun _ => true) else (fun _ => false) := by
        funext x; rw [Fin.eq_zero x]; cases u₀ 0 <;> rfl
      have h1 : (ps i).applyFn g u₁ = (ps i).applyFn g (fun _ => false) := by
        rw [hu1]; cases u₁ 0 <;> simp [heqb]
      have h0 : (ps i).applyFn g u₀ = (ps i).applyFn g (fun _ => false) := by
        rw [hu0]; cases u₀ 0 <;> simp [heqb]
      rw [hdiff.1] at h1
      rw [hdiff.2] at h0
      rw [← h1] at h0
      cases h0
    have hfun : (fun _ : Fin 1 => y i) = if y i then (fun _ => true) else (fun _ => false) := by
      cases hy : y i <;> rfl
    rw [hfun]
    cases hy : y i
    · cases hpt : (ps i).applyFn g (fun _ => true) <;>
        cases hpf : (ps i).applyFn g (fun _ => false) <;> simp_all [posVec]
    · simp [posVec]
  rw [heq, minLeafSize_flip_eq]

end ProjectionJoins

end PNP.FMT21HidingProjectionBase
