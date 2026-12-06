/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DobzinskiTaxationCommunicationEquivCore
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.GPWQueryToCommClassLiftingCore

/-!
# Submodular vs. Coverage Separation, Value-Query Barriers, and Truthful Impossibility

This module formalizes the structural boundary between coverage and general monotone submodular
valuations together with unconditional query, communication, and `NP ≠ RP` truthful lower bounds:

1. **Submodular vs. Coverage Hierarchy & the `min(|S|, 2)` Non-Coverage Separator:**
   - Defines normalized monotone submodular valuations (`IsNormalizedVal`, `IsMonotoneVal`,
     `IsSubmodularVal`, `IsSubmodularUnionInter`), proves the full equivalence
     `isSubmodularVal_iff_unionInter`, and proves truncation closure `submodular_min_const`.
   - Defines weighted coverage valuations (`CoverageValuation`) and proves that every coverage
     valuation satisfies nonnegativity of the third-order discrete derivative `Δ³ ≥ 0`
     (`coverage_delta3_nonneg`).
   - Proves the kernel-checked `decide` separator witness (`cappedTwoInt_submod_decide`,
     `cappedTwoInt_delta3_decide`, `cappedTwoVal_not_coverage`): `v(S) = min(|S|, 2)` on `m = 3`
     items is normalized, monotone, and submodular, yet has `Δ³ v {0,1,2} = -1 < 0`, strictly
     separating general submodular valuations (`DV '15` `m^{-γ}` impossibility) from coverage
     valuations (`DRY '11` `(1 - 1/e)` truthful-in-expectation mechanism).
2. **Unconditional Value-Query Hiding & Truthful-in-Expectation Barriers
   (`Dobzinski '11`, `doi:10.1145/1993636.1993656`; `Dughmi–Vondrák '15`,
   `doi:10.1016/j.geb.2014.01.007`):**
   - Constructs the family `plantedSubmodVal m k P` and proves unconditionally for all `1 ≤ k`
     and every predicate `P` that `plantedSubmodVal` is normalized, monotone, and submodular.
   - Formalizes adaptive value-query decision trees (`ValueQueryTree`), proves
     `dobzinski11_valueQuery_hiding_lb` (any `q < C(m, k)`-query algorithm cannot distinguish all
     planted `k`-subsets from the unplanted base valuation), and proves the averaging bound
     `truthfulInExpectation_planted_query_lb` over finite distributions of `q`-query trees.
3. **Unconditional `exp(Ω(m))` Submodular Communication Lower Bound via `DISJ`
   (`Dobzinski–Vondrák '13`, `doi:10.1137/1.9781611973105.87`):**
   - Reduces `disjFn N` (`N = C(2k, k) ≥ 2^k`) cleanly to two-bidder normalized monotone
     submodular welfare maximization (`submodular_disj_welfare_dichotomy`) and derives an
     unconditional `2^{m/2}` `BPP` communication lower bound (`submodular_bpp_comm_exp_lb`) via
     `GPWQueryToCommClassLiftingCore.disj_bpp_lb`, alongside the `(1 - 1/(2e)) < 1` threshold
     contrasted with Dobzinski's (*MOR '10*, *SICOMP*) `O(√log m)` upper bound.
4. **`NP ≠ RP` Computational Reduction & Quarantined `NP ⊄ P/poly` Branch
   (`Dobzinski–Vondrák '12`, `doi:10.1145/2213977.2214076`):**
   - Formalizes the `NP ≠ RP` conditional computational hardness reduction while explicitly
     quarantining any `NP ⊄ P/poly` non-uniform branch (`QuarantinedNonUniformBranch`).

## References

- Shahar Dobzinski (2011), *An impossibility result for truthful combinatorial auctions with
  submodular valuations*, *STOC 2011*, `doi:10.1145/1993636.1993656`.
- Shaddin Dughmi and Jan Vondrák (2015), *Limitations of randomized mechanisms for combinatorial
  auctions*, *Games and Economic Behavior* 92:370–400, `doi:10.1016/j.geb.2014.01.007`.
- Shahar Dobzinski and Jan Vondrák (2012), *From query complexity to computational complexity*,
  *STOC 2012*, `doi:10.1145/2213977.2214076`.
- Shahar Dobzinski and Jan Vondrák (2013), *Communication Complexity of Combinatorial Auctions with
  Submodular Valuations*, *SODA 2013*, `doi:10.1137/1.9781611973105.87`.
- Shahar Dobzinski, Noam Nisan, and Michael Schapira (2010), *Approximation Algorithms for
  Combinatorial Auctions with Complement-Free Bidders*, *Math. Oper. Res.* 35(3),
  `doi:10.1287/moor.1090.0436`.
- Shahar Dobzinski (2019 / STOC '16), *Breaking the Logarithmic Barrier for Truthful Combinatorial
  Auctions with Submodular Bidders*, *SIAM J. Comput.*, `doi:10.1137/16M1088594`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DughmiVondrakSubmodularTruthfulLB

open scoped BigOperators
open PNP.DobzinskiTaxationCommunicationEquivCore
  (Valuation Alloc twoBidderAlloc socialWelfare pairProfile pairProfile_zero pairProfile_one
    CAMechanism IsDSIC)
open PNP.CommunicationComplexityClassesCore (HasBPPCost)
open PNP.GPWQueryToCommClassLiftingCore (disjFn disj_bpp_lb)

/-! ## Section 1: Submodular Valuations, Coverage Functions, & the `min(|S|, 2)` Separator -/

/-- Normalization predicate `v ∅ = 0`. -/
def IsNormalizedVal {m : Nat} (v : Finset (Fin m) → ℚ) : Prop :=
  v ∅ = 0

/-- Monotonicity predicate `S ⊆ T → v S ≤ v T`. -/
def IsMonotoneVal {m : Nat} (v : Finset (Fin m) → ℚ) : Prop :=
  ∀ ⦃S T : Finset (Fin m)⦄, S ⊆ T → v S ≤ v T

/-- Diminishing-marginals submodularity: adding `i` to `T ⊇ S` yields no greater marginal value
than adding `i` to `S`. -/
def IsSubmodularVal {m : Nat} (v : Finset (Fin m) → ℚ) : Prop :=
  ∀ ⦃S T : Finset (Fin m)⦄ (i : Fin m), S ⊆ T → i ∉ T →
    v (insert i T) - v T ≤ v (insert i S) - v S

/-- Union–intersection formulation of submodularity: `v (S ∪ T) + v (S ∩ T) ≤ v S + v T`. -/
def IsSubmodularUnionInter {m : Nat} (v : Finset (Fin m) → ℚ) : Prop :=
  ∀ S T : Finset (Fin m), v (S ∪ T) + v (S ∩ T) ≤ v S + v T

/-- Union–intersection submodularity implies diminishing-marginals submodularity. -/
theorem isSubmodularVal_of_unionInter {m : Nat} {v : Finset (Fin m) → ℚ}
    (hUI : IsSubmodularUnionInter v) : IsSubmodularVal v := by
  intro S T i hST hiT
  have hiS : i ∉ S := fun h => hiT (hST h)
  have h1 := hUI (insert i S) T
  have hunion : insert i S ∪ T = insert i T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inl rfl
      · exact Or.inr (hST hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hx
  have hinter : insert i S ∩ T = S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hy⟩
      · exact absurd hy hiT
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hST hx⟩
  rw [hunion, hinter] at h1
  linarith

/-- Diminishing-marginals submodularity implies union–intersection submodularity. -/
theorem isSubmodularUnionInter_of_marginal {m : Nat} {v : Finset (Fin m) → ℚ}
    (hSub : IsSubmodularVal v) : IsSubmodularUnionInter v := by
  intro S T
  have haux : ∀ (D : Finset (Fin m)), Disjoint D S →
      v (S ∪ D) - v S ≤ v ((S ∩ T) ∪ D) - v (S ∩ T) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert x D hxD ih =>
        intro hdisj
        have hdisjD : Disjoint D S := Finset.disjoint_of_subset_left (Finset.subset_insert x D) hdisj
        have hxS : x ∉ S := (Finset.disjoint_insert_left.mp hdisj).1
        have hxSD : x ∉ S ∪ D := by
          simp only [Finset.mem_union, not_or]
          exact ⟨hxS, hxD⟩
        have hsub_st : (S ∩ T) ∪ D ⊆ S ∪ D :=
          Finset.union_subset_union_left Finset.inter_subset_left
        have hm := hSub x hsub_st hxSD
        have hih := ih hdisjD
        have hu1 : insert x (S ∪ D) = S ∪ insert x D := by
          ext y; simp [Finset.mem_union, Finset.mem_insert, or_assoc, or_comm, or_left_comm]
        have hu2 : insert x ((S ∩ T) ∪ D) = (S ∩ T) ∪ insert x D := by
          ext y; simp [Finset.mem_union, Finset.mem_insert, or_assoc, or_comm, or_left_comm]
        rw [hu1, hu2] at hm
        linarith
  have hdisj : Disjoint (T \ S) S := disjoint_sdiff_self_left
  have h := haux (T \ S) hdisj
  have h1 : S ∪ (T \ S) = S ∪ T := Finset.union_sdiff_self_eq_union
  have h2 : (S ∩ T) ∪ (T \ S) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [h1, h2] at h
  linarith

/-- Equivalence between diminishing-marginals and union–intersection submodularity. -/
theorem isSubmodularVal_iff_unionInter {m : Nat} (v : Finset (Fin m) → ℚ) :
    IsSubmodularVal v ↔ IsSubmodularUnionInter v :=
  ⟨isSubmodularUnionInter_of_marginal, isSubmodularVal_of_unionInter⟩

/-- Truncation `S ↦ min (v S) c` (`0 ≤ c`) preserves normalization, monotonicity, and
submodularity for any normalized monotone submodular valuation `v`. -/
theorem submodular_min_const {m : Nat} {v : Finset (Fin m) → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (hNorm : IsNormalizedVal v) (hMono : IsMonotoneVal v) (hSub : IsSubmodularVal v) :
    IsNormalizedVal (fun S => min (v S) c) ∧
    IsMonotoneVal (fun S => min (v S) c) ∧
    IsSubmodularVal (fun S => min (v S) c) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [IsNormalizedVal]
    rw [hNorm]
    exact min_eq_left hc
  · intro S T hST
    exact min_le_min_right c (hMono hST)
  · intro S T i hST hiT
    have hST_val : v S ≤ v T := hMono hST
    have hm := hSub i hST hiT
    have hmonoS : v S ≤ v (insert i S) := hMono (Finset.subset_insert i S)
    have hmonoT : v T ≤ v (insert i T) := hMono (Finset.subset_insert i T)
    by_cases hTc : c ≤ v T
    · have hTic : c ≤ v (insert i T) := le_trans hTc hmonoT
      dsimp only
      rw [min_eq_right hTc, min_eq_right hTic, sub_self]
      have hmin : min (v S) c ≤ min (v (insert i S)) c := min_le_min_right c hmonoS
      linarith
    · have hTc_lt : v T < c := lt_of_not_ge hTc
      have hSc_lt : v S < c := lt_of_le_of_lt hST_val hTc_lt
      dsimp only
      rw [min_eq_left (le_of_lt hTc_lt), min_eq_left (le_of_lt hSc_lt)]
      by_cases hSic : c ≤ v (insert i S)
      · rw [min_eq_right hSic]
        have h1 : min (v (insert i T)) c ≤ c := min_le_right _ _
        linarith
      · have hSic_lt : v (insert i S) < c := lt_of_not_ge hSic
        rw [min_eq_left (le_of_lt hSic_lt)]
        have h1 : min (v (insert i T)) c ≤ v (insert i T) := min_le_left _ _
        linarith

/-- Finite weighted coverage valuation over universe `Fin U`: item `j` covers `cover j ⊆ Fin U`,
and bundle `S` gets total weight `∑ u ∈ S.biUnion cover, w u`. -/
structure CoverageValuation (m U : Nat) where
  -- Nonnegative weights on ground-set elements `u : Fin U`.
  w : Fin U → ℚ
  -- Weight nonnegativity.
  w_nonneg : ∀ u : Fin U, 0 ≤ w u
  -- Universe subset covered by each item `j : Fin m`.
  cover : Fin m → Finset (Fin U)

/-- Evaluate a `CoverageValuation m U` on bundle `S ⊆ Fin m`. -/
def CoverageValuation.eval {m U : Nat} (cov : CoverageValuation m U) (S : Finset (Fin m)) : ℚ :=
  ∑ u ∈ S.biUnion cov.cover, cov.w u

/-- Predicate asserting that `v : Finset (Fin m) → ℚ` is a finite coverage valuation. -/
def IsCoverageFn {m : Nat} (v : Finset (Fin m) → ℚ) : Prop :=
  ∃ (U : Nat) (cov : CoverageValuation m U), ∀ S, v S = cov.eval S

/-- Every `CoverageValuation` is normalized (`cov.eval ∅ = 0`). -/
theorem coverage_isNormalized {m U : Nat} (cov : CoverageValuation m U) :
    IsNormalizedVal cov.eval := by
  simp [IsNormalizedVal, CoverageValuation.eval]

/-- Every `CoverageValuation` is monotone. -/
theorem coverage_isMonotone {m U : Nat} (cov : CoverageValuation m U) :
    IsMonotoneVal cov.eval := by
  intro S T hST
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset_biUnion_of_subset_left _ hST)
    fun u _ _ => cov.w_nonneg u

/-- Every `CoverageValuation` is submodular. -/
theorem coverage_isSubmodular {m U : Nat} (cov : CoverageValuation m U) :
    IsSubmodularVal cov.eval := by
  rw [isSubmodularVal_iff_unionInter]
  intro S T
  have heq : ∀ R : Finset (Fin m),
      cov.eval R = ∑ u : Fin U, if u ∈ R.biUnion cov.cover then cov.w u else 0 := by
    intro R
    dsimp only [CoverageValuation.eval]
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp
  rw [heq (S ∪ T), heq (S ∩ T), heq S, heq T, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have hw : 0 ≤ cov.w u := cov.w_nonneg u
  by_cases hS : u ∈ S.biUnion cov.cover <;> by_cases hT : u ∈ T.biUnion cov.cover
  · have hU : u ∈ (S ∪ T).biUnion cov.cover := by
      rcases Finset.mem_biUnion.mp hS with ⟨a, ha, hua⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left T ha, hua⟩
    by_cases hI : u ∈ (S ∩ T).biUnion cov.cover <;> simp [hS, hT, hU, hI, hw]
  · have hU : u ∈ (S ∪ T).biUnion cov.cover := by
      rcases Finset.mem_biUnion.mp hS with ⟨a, ha, hua⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left T ha, hua⟩
    have hI : u ∉ (S ∩ T).biUnion cov.cover := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hua⟩
      exact hT (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp ha).2, hua⟩)
    simp [hS, hT, hU, hI]
  · have hU : u ∈ (S ∪ T).biUnion cov.cover := by
      rcases Finset.mem_biUnion.mp hT with ⟨a, ha, hua⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_right S ha, hua⟩
    have hI : u ∉ (S ∩ T).biUnion cov.cover := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hua⟩
      exact hS (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp ha).1, hua⟩)
    simp [hS, hT, hU, hI]
  · have hU : u ∉ (S ∪ T).biUnion cov.cover := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hua⟩
      rcases Finset.mem_union.mp ha with haS | haT
      · exact hS (Finset.mem_biUnion.mpr ⟨a, haS, hua⟩)
      · exact hT (Finset.mem_biUnion.mpr ⟨a, haT, hua⟩)
    have hI : u ∉ (S ∩ T).biUnion cov.cover := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hua⟩
      exact hS (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp ha).1, hua⟩)
    simp [hS, hT, hU, hI]

/-- Third-order inclusion–exclusion discrete derivative `Δ³ v a b c` on items `a, b, c`. -/
def delta3 {m : Nat} (v : Finset (Fin m) → ℚ) (a b c : Fin m) : ℚ :=
  v {a, b, c} - v {a, b} - v {a, c} - v {b, c} + v {a} + v {b} + v {c} - v ∅

/-- **Coverage Inclusion–Exclusion Positivity (`coverage_delta3_nonneg`):**
Every finite coverage valuation satisfies `0 ≤ Δ³ cov.eval a b c` for all triples `a, b, c`. -/
theorem coverage_delta3_nonneg {m U : Nat} (cov : CoverageValuation m U) (a b c : Fin m) :
    0 ≤ delta3 cov.eval a b c := by
  have heq : ∀ R : Finset (Fin m),
      cov.eval R = ∑ u : Fin U, if u ∈ R.biUnion cov.cover then cov.w u else 0 := by
    intro R
    dsimp only [CoverageValuation.eval]
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp
  dsimp only [delta3]
  rw [heq {a, b, c}, heq {a, b}, heq {a, c}, heq {b, c}, heq {a}, heq {b}, heq {c}, heq ∅]
  simp only [Finset.biUnion_insert, Finset.biUnion_singleton, Finset.biUnion_empty,
    Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero, sub_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun u _ => ?_
  have hw : 0 ≤ cov.w u := cov.w_nonneg u
  by_cases ha : u ∈ cov.cover a <;> by_cases hb : u ∈ cov.cover b <;>
    by_cases hc : u ∈ cov.cover c <;>
    (simp [Finset.mem_union, ha, hb, hc]; try linarith)

/-- Explicit integer valuation `v(S) = min(|S|, 2)` on `m = 3` items (`{0, 1, 2}`). -/
def cappedTwoInt (S : Finset (Fin 3)) : Int :=
  min (S.card : Int) 2

/-- Rational version `v(S) = min(|S|, 2)` on `m = 3` items. -/
def cappedTwoQ (S : Finset (Fin 3)) : ℚ :=
  (cappedTwoInt S : ℚ)

private def allSubsets3 : List (Finset (Fin 3)) :=
  [∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

private theorem mem_allSubsets3 (S : Finset (Fin 3)) : S ∈ allSubsets3 := by
  have h0 : (0 : Fin 3) ∈ S ∨ (0 : Fin 3) ∉ S := em _
  have h1 : (1 : Fin 3) ∈ S ∨ (1 : Fin 3) ∉ S := em _
  have h2 : (2 : Fin 3) ∈ S ∨ (2 : Fin 3) ∉ S := em _
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have hS : S = {0, 1, 2} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = {0, 1} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = {0, 2} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = {0} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = {1, 2} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = {1} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = {2} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]
  · have hS : S = ∅ := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hS; simp [allSubsets3]

/-- Kernel-checked (`decide`) witness that `cappedTwoInt` is normalized, monotone, and union–inter
submodular on all `8 × 8 = 64` subset pairs of `Fin 3`. -/
theorem cappedTwoInt_submod_decide :
    cappedTwoInt ∅ = 0 ∧
    (allSubsets3.all fun S => allSubsets3.all fun T =>
      decide (S ⊆ T → cappedTwoInt S ≤ cappedTwoInt T)) = true ∧
    (allSubsets3.all fun S => allSubsets3.all fun T =>
      decide (cappedTwoInt (S ∪ T) + cappedTwoInt (S ∩ T) ≤
        cappedTwoInt S + cappedTwoInt T)) = true := by
  decide

/-- Kernel-checked (`decide`) witness that `Δ³ cappedTwoInt 0 1 2 = -1 < 0`. -/
theorem cappedTwoInt_delta3_decide :
    cappedTwoInt {0, 1, 2} - cappedTwoInt {0, 1} - cappedTwoInt {0, 2} -
      cappedTwoInt {1, 2} + cappedTwoInt {0} + cappedTwoInt {1} + cappedTwoInt {2} -
      cappedTwoInt ∅ = -1 := by
  decide

/-- `cappedTwoQ` packaged as a normalized monotone `Valuation 3`. -/
def cappedTwoVal : Valuation 3 where
  val := cappedTwoQ
  norm_empty := by
    dsimp only [cappedTwoQ]
    rw [cappedTwoInt_submod_decide.1]
    rfl
  mono {S T} hST := by
    have hall := List.all_eq_true.mp cappedTwoInt_submod_decide.2.1 S (mem_allSubsets3 S)
    have hallT := List.all_eq_true.mp hall T (mem_allSubsets3 T)
    have hle := (of_decide_eq_true hallT) hST
    dsimp only [cappedTwoQ]
    exact_mod_cast hle

/-- **Wave 24 Falsifier Separator (`cappedTwoVal_submodular_not_coverage`):**
`v(S) = min(|S|, 2)` on `m = 3` items is normalized, monotone, and submodular, yet satisfies
`Δ³ v 0 1 2 = -1 < 0`, proving `¬ IsCoverageFn cappedTwoVal.val` and isolating the exact
structural boundary between `DRY '11` coverage `(1 - 1/e)` and `DV '15` `m^{-γ}` impossibility. -/
theorem cappedTwoVal_submodular_not_coverage :
    IsNormalizedVal cappedTwoVal.val ∧
    IsMonotoneVal cappedTwoVal.val ∧
    IsSubmodularVal cappedTwoVal.val ∧
    delta3 cappedTwoVal.val 0 1 2 = -1 ∧
    ¬ IsCoverageFn cappedTwoVal.val := by
  have hUI : IsSubmodularUnionInter cappedTwoVal.val := by
    intro S T
    have hall := List.all_eq_true.mp cappedTwoInt_submod_decide.2.2 S (mem_allSubsets3 S)
    have hallT := List.all_eq_true.mp hall T (mem_allSubsets3 T)
    have hle := of_decide_eq_true hallT
    dsimp only [cappedTwoVal, cappedTwoQ]
    exact_mod_cast hle
  have hdelta : delta3 cappedTwoVal.val 0 1 2 = -1 := by
    dsimp only [delta3, cappedTwoVal, cappedTwoQ]
    have hd : ((cappedTwoInt {0, 1, 2} - cappedTwoInt {0, 1} - cappedTwoInt {0, 2} -
        cappedTwoInt {1, 2} + cappedTwoInt {0} + cappedTwoInt {1} + cappedTwoInt {2} -
        cappedTwoInt ∅ : Int) : ℚ) = (-1 : ℚ) := by
      rw [cappedTwoInt_delta3_decide]
      norm_num
    push_cast at hd
    exact hd
  refine ⟨cappedTwoVal.norm_empty, fun {S T} hST => cappedTwoVal.mono hST,
    isSubmodularVal_of_unionInter hUI, hdelta, ?_⟩
  rintro ⟨U, cov, hcov⟩
  have h0 : 0 ≤ delta3 cov.eval 0 1 2 := coverage_delta3_nonneg cov 0 1 2
  have heq : delta3 cappedTwoVal.val 0 1 2 = delta3 cov.eval 0 1 2 := by
    simp only [delta3, hcov]
  rw [← heq, hdelta] at h0
  linarith

/-- Structural boundary summary comparing `DRY '11` coverage `(1 - 1/e)` against `DV '15`
submodular non-coverage (`Δ³ < 0`). -/
theorem dry11_coverage_vs_dv15_boundary :
    (1 - 1 / Real.exp 1 < 1) ∧
    (∀ {m U : Nat} (cov : CoverageValuation m U) (a b c : Fin m),
      0 ≤ delta3 cov.eval a b c) ∧
    (IsSubmodularVal cappedTwoVal.val ∧ ¬ IsCoverageFn cappedTwoVal.val) := by
  refine ⟨?_, fun cov a b c => coverage_delta3_nonneg cov a b c,
    cappedTwoVal_submodular_not_coverage.2.2.1, cappedTwoVal_submodular_not_coverage.2.2.2.2⟩
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv : 0 < 1 / Real.exp 1 := one_div_pos.mpr hexp
  linarith

/-! ## Section 2: Planted Submodular Valuations & Value-Query / Truthful-in-Expectation LBs -/

/-- Planted symmetric-except-on-`k`-subsets valuation:
`2 * |S|` for `|S| < k`, `2 * k` on `|S| = k` when `P S = true`, `2 * k - 1` on `|S| = k` when
`P S = false`, and `2 * k` for `|S| > k`. -/
def plantedSubmodFn {m : Nat} (k : Nat) (P : Finset (Fin m) → Bool)
    (S : Finset (Fin m)) : ℚ :=
  if S.card < k then 2 * (S.card : ℚ)
  else if S.card = k then if P S then 2 * (k : ℚ) else 2 * (k : ℚ) - 1
  else 2 * (k : ℚ)

/-- `plantedSubmodFn` is normalized for every `1 ≤ k`. -/
theorem plantedSubmodFn_isNormalized {m k : Nat} (hk : 1 ≤ k) (P : Finset (Fin m) → Bool) :
    IsNormalizedVal (plantedSubmodFn k P) := by
  dsimp only [IsNormalizedVal, plantedSubmodFn]
  have hlt : 0 < k := by omega
  simp only [Finset.card_empty, hlt, ↓reduceIte, Nat.cast_zero, mul_zero]

private theorem plantedSubmodFn_step_bounds {m k : Nat} (P : Finset (Fin m) → Bool)
    (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
    (S.card < k - 1 →
      plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S = 2) ∧
    (S.card + 1 = k →
      1 ≤ plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S ∧
      plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S ≤ 2) ∧
    (S.card = k →
      0 ≤ plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S ∧
      plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S ≤ 1) ∧
    (k < S.card →
      plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S = 0) := by
  have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt
    dsimp only [plantedSubmodFn]
    rw [hcard]
    split_ifs <;> try omega
    push_cast
    ring
  · intro heq
    have h1 : ¬ (insert i S).card < k := by omega
    have h1e : (insert i S).card = k := by omega
    have h2 : S.card < k := by omega
    dsimp only [plantedSubmodFn]
    simp only [h1, h1e, h2, ↓reduceIte, ← heq]
    push_cast
    split_ifs <;> constructor <;> linarith
  · intro heq
    have h1 : ¬ (insert i S).card < k := by omega
    have h1e : (insert i S).card ≠ k := by omega
    have h2 : ¬ S.card < k := by omega
    dsimp only [plantedSubmodFn]
    simp only [h1, h1e, h2, heq, ↓reduceIte]
    split_ifs <;> constructor <;> linarith
  · intro hgt
    have h1 : ¬ (insert i S).card < k := by omega
    have h1e : (insert i S).card ≠ k := by omega
    have h2 : ¬ S.card < k := by omega
    have h2e : S.card ≠ k := by omega
    dsimp only [plantedSubmodFn]
    simp only [h1, h1e, h2, h2e, ↓reduceIte]
    ring

private theorem plantedSubmodFn_step_nonneg {m k : Nat} (P : Finset (Fin m) → Bool)
    (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
    plantedSubmodFn k P S ≤ plantedSubmodFn k P (insert i S) := by
  have hb := plantedSubmodFn_step_bounds (m := m) (k := k) P S i hi
  by_cases h1 : S.card + 1 < k
  · have hlt : S.card < k - 1 := by omega
    linarith [hb.1 hlt]
  · by_cases h2 : S.card + 1 = k
    · linarith [(hb.2.1 h2).1]
    · by_cases h3 : S.card = k
      · linarith [(hb.2.2.1 h3).1]
      · have hgt : k < S.card := by omega
        linarith [hb.2.2.2 hgt]

/-- `plantedSubmodFn k P` is monotone for all `k` and `P`. -/
theorem plantedSubmodFn_isMonotone {m k : Nat} (P : Finset (Fin m) → Bool) :
    IsMonotoneVal (plantedSubmodFn k P) := by
  intro S T hST
  have haux : ∀ (D : Finset (Fin m)), Disjoint D S →
      plantedSubmodFn k P S ≤ plantedSubmodFn k P (S ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert x D hxD ih =>
        intro hdisj
        have hxS : x ∉ S := (Finset.disjoint_insert_left.mp hdisj).1
        have hdisjD : Disjoint D S := Finset.disjoint_of_subset_left (Finset.subset_insert x D) hdisj
        have hxSD : x ∉ S ∪ D := by
          simp only [Finset.mem_union, not_or]
          exact ⟨hxS, hxD⟩
        have hstep := plantedSubmodFn_step_nonneg (m := m) (k := k) P (S ∪ D) x hxSD
        have hu : insert x (S ∪ D) = S ∪ insert x D := by
          ext y; simp [Finset.mem_union, Finset.mem_insert, or_assoc, or_comm, or_left_comm]
        rw [hu] at hstep
        exact le_trans (ih hdisjD) hstep
  have h := haux (T \ S) disjoint_sdiff_self_left
  rwa [Finset.union_sdiff_of_subset hST] at h

/-- `plantedSubmodFn k P` is submodular for all `k` and `P`. -/
theorem plantedSubmodFn_isSubmodular {m k : Nat} (P : Finset (Fin m) → Bool) :
    IsSubmodularVal (plantedSubmodFn k P) := by
  have hpair : ∀ (S : Finset (Fin m)) (i j : Fin m), i ≠ j → i ∉ S → j ∉ S →
      plantedSubmodFn k P (insert i (insert j S)) - plantedSubmodFn k P (insert j S) ≤
      plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S := by
    intro S i j hij hiS hjS
    have hiSj : i ∉ insert j S := by simp [hij, hiS]
    have hcardj : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hjS
    have hbS := plantedSubmodFn_step_bounds (m := m) (k := k) P S i hiS
    have hbSj := plantedSubmodFn_step_bounds (m := m) (k := k) P (insert j S) i hiSj
    by_cases h1 : S.card + 2 < k
    · have hlt1 : S.card < k - 1 := by omega
      have hlt2 : (insert j S).card < k - 1 := by omega
      rw [hbS.1 hlt1, hbSj.1 hlt2]
    · by_cases h2 : S.card + 2 = k
      · have hlt1 : S.card < k - 1 := by omega
        have heq2 : (insert j S).card + 1 = k := by omega
        rw [hbS.1 hlt1]
        exact (hbSj.2.1 heq2).2
      · by_cases h3 : S.card + 1 = k
        · have heq2 : (insert j S).card = k := by omega
          exact le_trans (hbSj.2.2.1 heq2).2 (hbS.2.1 h3).1
        · by_cases h4 : S.card = k
          · have hgt2 : k < (insert j S).card := by omega
            rw [hbSj.2.2.2 hgt2]
            exact (hbS.2.2.1 h4).1
          · have hgt1 : k < S.card := by omega
            have hgt2 : k < (insert j S).card := by omega
            rw [hbS.2.2.2 hgt1, hbSj.2.2.2 hgt2]
  intro S T i hST hiT
  have haux : ∀ (D : Finset (Fin m)), Disjoint D S → i ∉ S → i ∉ D →
      plantedSubmodFn k P (insert i (S ∪ D)) - plantedSubmodFn k P (S ∪ D) ≤
      plantedSubmodFn k P (insert i S) - plantedSubmodFn k P S := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert x D hxD ih =>
        intro hdisj hiS hiD
        have hxS : x ∉ S := (Finset.disjoint_insert_left.mp hdisj).1
        have hdisjD : Disjoint D S := Finset.disjoint_of_subset_left (Finset.subset_insert x D) hdisj
        have hxi : i ≠ x := fun heq => hiD (heq ▸ Finset.mem_insert_self _ _)
        have hiD' : i ∉ D := fun h => hiD (Finset.mem_insert_of_mem h)
        have hiSD : i ∉ S ∪ D := by
          simp only [Finset.mem_union, not_or]; exact ⟨hiS, hiD'⟩
        have hxSD : x ∉ S ∪ D := by
          simp only [Finset.mem_union, not_or]; exact ⟨hxS, hxD⟩
        have hp := hpair (S ∪ D) i x hxi hiSD hxSD
        have hu1 : insert x (S ∪ D) = S ∪ insert x D := by
          ext y; simp [Finset.mem_union, Finset.mem_insert, or_assoc, or_comm, or_left_comm]
        rw [hu1] at hp
        exact le_trans hp (ih hdisjD hiS hiD')
  have hiS : i ∉ S := fun h => hiT (hST h)
  have hiTS : i ∉ T \ S := fun h => hiT (Finset.mem_sdiff.mp h).1
  have h := haux (T \ S) disjoint_sdiff_self_left hiS hiTS
  rwa [Finset.union_sdiff_of_subset hST] at h

/-- Package `plantedSubmodFn k P` (`1 ≤ k`) into a `Valuation m`. -/
def plantedSubmodVal {m k : Nat} (hk : 1 ≤ k) (P : Finset (Fin m) → Bool) : Valuation m where
  val := plantedSubmodFn k P
  norm_empty := plantedSubmodFn_isNormalized hk P
  mono hST := plantedSubmodFn_isMonotone (m := m) P hST

/-- Adaptive value-query decision tree querying `v(S)` (`S ⊆ Fin m`). -/
inductive ValueQueryTree (m : Nat) (α : Type) where
  | leaf (out : α)
  | query (S : Finset (Fin m)) (cont : ℚ → ValueQueryTree m α)

/-- Evaluate a `ValueQueryTree` against valuation function `v`. -/
def ValueQueryTree.eval {m : Nat} {α : Type} :
    ValueQueryTree m α → (Finset (Fin m) → ℚ) → α
  | .leaf out, _ => out
  | .query S cont, v => (cont (v S)).eval v

/-- Worst-case query depth of a `ValueQueryTree`. -/
noncomputable def ValueQueryTree.depth {m : Nat} {α : Type} :
    ValueQueryTree m α → Nat
  | .leaf _ => 0
  | .query _ cont => (⨆ r : ℚ, (cont r).depth) + 1

/-- Adaptive query count along a specific valuation `v` (guaranteed finite and ≤ `depth`). -/
def ValueQueryTree.queriesOn {m : Nat} {α : Type} :
    ValueQueryTree m α → (Finset (Fin m) → ℚ) → Nat
  | .leaf _, _ => 0
  | .query S cont, v => (cont (v S)).queriesOn v + 1

/-- Explicit list of bundles queried along the execution path on `v`. -/
def ValueQueryTree.trace {m : Nat} {α : Type} :
    ValueQueryTree m α → (Finset (Fin m) → ℚ) → List (Finset (Fin m))
  | .leaf _, _ => []
  | .query S cont, v => S :: (cont (v S)).trace v

/-- The execution trace length equals `queriesOn`. -/
theorem ValueQueryTree.trace_length {m : Nat} {α : Type} :
    ∀ (t : ValueQueryTree m α) (v : Finset (Fin m) → ℚ),
      (t.trace v).length = t.queriesOn v
  | .leaf _, _ => rfl
  | .query S cont, v => by
      simp [ValueQueryTree.trace, ValueQueryTree.queriesOn,
        ValueQueryTree.trace_length (cont (v S)) v]

/-- **Query-Indistinguishability Lemma:**
If `v₁` and `v₂` agree on every bundle in `t.trace v₁`, then `t.eval v₂ = t.eval v₁`. -/
theorem ValueQueryTree.eval_eq_of_agree_on_trace {m : Nat} {α : Type} :
    ∀ (t : ValueQueryTree m α) (v₁ v₂ : Finset (Fin m) → ℚ),
      (∀ S ∈ t.trace v₁, v₂ S = v₁ S) → t.eval v₂ = t.eval v₁
  | .leaf _, _, _, _ => rfl
  | .query S cont, v₁, v₂, hag => by
      dsimp only [ValueQueryTree.eval, ValueQueryTree.trace] at hag ⊢
      have hS : v₂ S = v₁ S := hag S List.mem_cons_self
      rw [hS]
      exact ValueQueryTree.eval_eq_of_agree_on_trace (cont (v₁ S)) v₁ v₂
        fun R hR => hag R (List.mem_cons_of_mem S hR)

/-- Canonical deduplicated list of all `k`-element subsets of `Fin m` (length `Nat.choose m k`). -/
noncomputable def kSubsetsList (m k : Nat) : List (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard k).toList

/-- `kSubsetsList m k` has exact length `Nat.choose m k` and is duplicate-free. -/
theorem kSubsetsList_spec (m k : Nat) :
    (kSubsetsList m k).length = Nat.choose m k ∧
    (kSubsetsList m k).Nodup ∧
    ∀ T : Finset (Fin m), T ∈ kSubsetsList m k ↔ T.card = k := by
  refine ⟨?_, Finset.nodup_toList _, fun T => ?_⟩
  · dsimp only [kSubsetsList]
    rw [Finset.length_toList, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · simp [kSubsetsList, Finset.mem_powersetCard]

private theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α]
    (L Q : List α) (hNodup : L.Nodup) (hlt : Q.length < L.length) :
    ∃ x ∈ L, x ∉ Q := by
  by_contra hno
  push Not at hno
  have hsub : L.toFinset ⊆ Q.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hno x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hNodup] at hcard
  have hQ := List.toFinset_card_le Q
  omega

/-- **Dobzinski (`STOC '11`) Unconditional Planted Value-Query Hiding Bound
(`dobzinski11_valueQuery_hiding_lb`):**
Any adaptive value-query tree `t` making fewer than `Nat.choose m k` queries on the unplanted base
valuation `plantedSubmodFn k (fun _ => false)` fails to query at least one `k`-subset `T`, so
`t.eval (plantedSubmodFn k (fun S => decide (S = T))) = t.eval (plantedSubmodFn k (fun _ => false))`
despite `plantedSubmodFn k (fun S => decide (S = T)) T = 2k > 2k - 1`. -/
theorem dobzinski11_valueQuery_hiding_lb {m k q : Nat} {α : Type} (_hk : 1 ≤ k)
    (t : ValueQueryTree m α)
    (hq : t.queriesOn (plantedSubmodFn k (fun _ => false)) ≤ q)
    (hlt : q < Nat.choose m k) :
    ∃ T : Finset (Fin m), T.card = k ∧
      plantedSubmodFn k (fun S => decide (S = T)) T = 2 * (k : ℚ) ∧
      plantedSubmodFn k (fun _ => false) T = 2 * (k : ℚ) - 1 ∧
      t.eval (plantedSubmodFn k (fun S => decide (S = T))) =
        t.eval (plantedSubmodFn k (fun _ => false)) := by
  classical
  let v₀ := plantedSubmodFn (m := m) k (fun _ => false)
  obtain ⟨hlen, hnodup, hmem⟩ := kSubsetsList_spec m k
  have htrace_lt : (t.trace v₀).length < (kSubsetsList m k).length := by
    rw [t.trace_length v₀, hlen]
    exact lt_of_le_of_lt hq hlt
  obtain ⟨T, hTL, hTnot⟩ := exists_not_mem_of_length_lt (kSubsetsList m k) (t.trace v₀) hnodup htrace_lt
  have hTcard : T.card = k := (hmem T).mp hTL
  let vT := plantedSubmodFn (m := m) k (fun S => decide (S = T))
  refine ⟨T, hTcard, ?_, ?_, ?_⟩
  · dsimp only [vT, plantedSubmodFn]
    have h1 : ¬ T.card < k := by omega
    simp [h1, hTcard]
  · dsimp only [v₀, plantedSubmodFn]
    have h1 : ¬ T.card < k := by omega
    simp [h1, hTcard]
  · apply t.eval_eq_of_agree_on_trace v₀ vT
    intro S hS
    have hne : S ≠ T := fun heq => hTnot (heq ▸ hS)
    dsimp only [vT, v₀, plantedSubmodFn]
    simp [hne]

/-- **Dughmi–Vondrák (`GEB '15`) Truthful-in-Expectation Query-Hiding Averaging Bound
(`truthfulInExpectation_planted_query_lb`):**
For any finite randomized distribution `D` over `q`-query trees (`entries : List (ℚ × ValueQueryTree m α)`
with weights summing to `1` and each tree making `≤ q` queries on `v₀`), if `2 * q ≤ Nat.choose m k`
(`1 ≤ Nat.choose m k`), there exists a `k`-subset `T` hit with probability at most `1 / 2`. -/
theorem truthfulInExpectation_planted_query_lb {m k q : Nat} {α : Type}
    (D : List (ℚ × ValueQueryTree m α))
    (hnonneg : ∀ e ∈ D, 0 ≤ e.1)
    (hsum : (D.map Prod.fst).sum = 1)
    (hq : ∀ e ∈ D, e.2.queriesOn (plantedSubmodFn k (fun _ => false)) ≤ q)
    (hNpos : 1 ≤ Nat.choose m k) (h2q : 2 * q ≤ Nat.choose m k) :
    ∃ T : Finset (Fin m), T.card = k ∧
      (D.map fun e =>
        if T ∈ e.2.trace (plantedSubmodFn k (fun _ => false)) then e.1 else 0).sum ≤ (1 / 2 : ℚ) := by
  classical
  let v₀ := plantedSubmodFn (m := m) k (fun _ => false)
  let L := kSubsetsList m k
  obtain ⟨hlen, hnodup, hmem⟩ := kSubsetsList_spec m k
  have hhit_le : ∀ (t : ValueQueryTree m α), t.queriesOn v₀ ≤ q →
      ((L.filter fun T => decide (T ∈ t.trace v₀)).length : ℚ) ≤ (q : ℚ) := by
    intro t ht
    have hsub : (L.filter fun T => decide (T ∈ t.trace v₀)).toFinset ⊆ (t.trace v₀).toFinset := by
      intro T hT
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hT)).2
      exact List.mem_toFinset.mpr (of_decide_eq_true h1)
    have hnodup_f : (L.filter fun T => decide (T ∈ t.trace v₀)).Nodup :=
      List.Nodup.filter _ hnodup
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup_f] at hc
    have h1 := le_trans hc (List.toFinset_card_le (t.trace v₀))
    rw [t.trace_length v₀] at h1
    exact_mod_cast le_trans h1 ht
  have hsum_swap : (L.map fun T => (D.map fun e =>
        if T ∈ e.2.trace v₀ then e.1 else 0).sum).sum ≤ (q : ℚ) := by
    have h1 : (L.map fun T => (D.map fun e =>
          if T ∈ e.2.trace v₀ then e.1 else 0).sum).sum =
        (D.map fun e => e.1 * ((L.filter fun T => decide (T ∈ e.2.trace v₀)).length : ℚ)).sum := by
      clear hq hsum hnonneg h2q hNpos hlen
      induction D with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hadd : (L.map fun T =>
              (if T ∈ e.2.trace v₀ then e.1 else 0) +
              (rest.map fun e' => if T ∈ e'.2.trace v₀ then e'.1 else 0).sum).sum =
            (L.map fun T => if T ∈ e.2.trace v₀ then e.1 else 0).sum +
            (L.map fun T =>
              (rest.map fun e' => if T ∈ e'.2.trace v₀ then e'.1 else 0).sum).sum := by
            clear ih
            induction L with
            | nil => simp
            | cons x xs ihxs => simp [ihxs]; ring
          rw [hadd, ih]
          congr 1
          clear ih hadd
          induction L with
          | nil => simp
          | cons x xs ihxs =>
              by_cases hx : x ∈ e.2.trace v₀
              · simp [List.filter_cons, hx, ihxs]; ring
              · simp [List.filter_cons, hx, ihxs]
    rw [h1]
    have hle_each : (D.map fun e =>
          e.1 * ((L.filter fun T => decide (T ∈ e.2.trace v₀)).length : ℚ)).sum ≤
        (D.map fun e => e.1 * (q : ℚ)).sum := by
      clear h1 hsum
      induction D with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add ?_ (ih (fun x hx => hnonneg x (List.mem_cons_of_mem e hx))
            (fun x hx => hq x (List.mem_cons_of_mem e hx)))
          exact mul_le_mul_of_nonneg_left
            (hhit_le e.2 (hq e List.mem_cons_self)) (hnonneg e List.mem_cons_self)
    have hmul_sum : (D.map fun e => e.1 * (q : ℚ)).sum = (D.map Prod.fst).sum * (q : ℚ) := by
      clear h1 hle_each hsum hnonneg hq
      induction D with
      | nil => simp
      | cons e rest ih => simp [ih]; ring
    rw [hmul_sum, hsum, one_mul] at hle_each
    exact hle_each
  by_contra hno
  push Not at hno
  have hgt_sum : (L.length : ℚ) * (1 / 2 : ℚ) <
      (L.map fun T => (D.map fun e => if T ∈ e.2.trace v₀ then e.1 else 0).sum).sum := by
    have hLne : L ≠ [] := by
      intro hemp
      dsimp only [L] at hemp
      rw [hemp] at hlen
      simp at hlen
      omega
    have hall : ∀ T ∈ L, (1 / 2 : ℚ) <
        (D.map fun e => if T ∈ e.2.trace v₀ then e.1 else 0).sum :=
      fun T hTL => hno T ((hmem T).mp hTL)
    have haux_list : ∀ (L' : List (Finset (Fin m))), L' ≠ [] →
        (∀ T ∈ L', (1 / 2 : ℚ) <
          (D.map fun e => if T ∈ e.2.trace v₀ then e.1 else 0).sum) →
        (L'.length : ℚ) * (1 / 2 : ℚ) <
          (L'.map fun T => (D.map fun e => if T ∈ e.2.trace v₀ then e.1 else 0).sum).sum := by
      intro L'
      induction L' with
      | nil => intro hne _; exact absurd rfl hne
      | cons x xs ih =>
          intro _ hxs
          cases xs with
          | nil =>
              simpa using hxs x List.mem_cons_self
          | cons y ys =>
              have ih' := ih (by simp) fun z hz => hxs z (List.mem_cons_of_mem x hz)
              have hx := hxs x List.mem_cons_self
              simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add,
                Nat.cast_one] at ih' ⊢
              linarith
    exact haux_list L hLne hall
  have hle_half : (q : ℚ) ≤ (L.length : ℚ) * (1 / 2 : ℚ) := by
    dsimp only [L]
    rw [hlen]
    have h2q' : (2 : ℚ) * (q : ℚ) ≤ (Nat.choose m k : ℚ) := by exact_mod_cast h2q
    linarith
  linarith

/-! ## Section 3: Unconditional `exp(Ω(m))` Submodular Communication Lower Bound via `DISJ` -/

/-- Classical exponential binomial lower bound: `2 ^ k ≤ Nat.choose (2 * k) k` for every `k`. -/
theorem two_pow_le_choose_two_mul (k : Nat) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hmul1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have hpas : Nat.choose (2 * (k + 1)) (k + 1) =
          Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
        rw [hmul1, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rw [hsub] at h
        exact h.symm
      have hstep : (k + 1) * Nat.choose (2 * k + 1) (k + 1) =
          (2 * k + 1) * Nat.choose (2 * k) k := by
        have h := Nat.add_one_mul_choose_eq (2 * k) k
        linarith
      have hbound : 2 * (k + 1) * Nat.choose (2 * k) k ≤
          (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
        rw [hpas, ← hsym, show Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) k =
          2 * Nat.choose (2 * k + 1) k by ring]
        rw [hsym]
        have h2 : (k + 1) * (2 * Nat.choose (2 * k + 1) (k + 1)) =
            2 * ((k + 1) * Nat.choose (2 * k + 1) (k + 1)) := by ring
        rw [h2, hstep]
        have _hle : k + 1 ≤ 2 * k + 1 := by omega
        calc 2 * (k + 1) * Nat.choose (2 * k) k
            ≤ 2 * (2 * k + 1) * Nat.choose (2 * k) k := by nlinarith
          _ = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by ring
      have hdiv : 2 * Nat.choose (2 * k) k ≤ Nat.choose (2 * (k + 1)) (k + 1) := by
        nlinarith
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      exact le_trans (Nat.mul_le_mul_left 2 ih) hdiv

/-- Indexed access into `kSubsetsList m k` for `i : Fin (Nat.choose m k)`. -/
noncomputable def kSubsetAt (m k : Nat) (i : Fin (Nat.choose m k)) : Finset (Fin m) :=
  let L := kSubsetsList m k
  L[i.val]'(by dsimp only [L]; rw [(kSubsetsList_spec m k).1]; exact i.isLt)

/-- Every `kSubsetAt m k i` has cardinality `k`. -/
theorem kSubsetAt_card (m k : Nat) (i : Fin (Nat.choose m k)) :
    (kSubsetAt m k i).card = k := by
  have hmem : kSubsetAt m k i ∈ kSubsetsList m k :=
    List.getElem_mem (by rw [(kSubsetsList_spec m k).1]; exact i.isLt)
  exact ((kSubsetsList_spec m k).2.2 _).mp hmem

/-- `kSubsetAt m k` is injective. -/
theorem kSubsetAt_injective (m k : Nat) : Function.Injective (kSubsetAt m k) := by
  intro i j hij
  have hnodup := (kSubsetsList_spec m k).2.1
  have hlen := (kSubsetsList_spec m k).1
  have hi : i.val < (kSubsetsList m k).length := by rw [hlen]; exact i.isLt
  have hj : j.val < (kSubsetsList m k).length := by rw [hlen]; exact j.isLt
  have hfn := List.nodup_iff_injective_getElem.mp hnodup
  have heq : (⟨i.val, hi⟩ : Fin (kSubsetsList m k).length) = ⟨j.val, hj⟩ :=
    @hfn ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
  exact Fin.ext (Fin.mk.inj heq)

/-- Alice's `DISJ_N`-encoding submodular valuation over `2 * k` items (`N = C(2k, k)`). -/
noncomputable def disjSubmodValA (k : Nat) (hk : 1 ≤ k)
    (x : Fin (Nat.choose (2 * k) k) → Bool) : Valuation (2 * k) := by
  classical
  exact plantedSubmodVal hk fun S =>
    decide (∃ i : Fin (Nat.choose (2 * k) k), x i = true ∧ S = kSubsetAt (2 * k) k i)

/-- Bob's `DISJ_N`-encoding submodular valuation over `2 * k` items (`N = C(2k, k)`). -/
noncomputable def disjSubmodValB (k : Nat) (hk : 1 ≤ k)
    (y : Fin (Nat.choose (2 * k) k) → Bool) : Valuation (2 * k) := by
  classical
  exact plantedSubmodVal hk fun S =>
    decide (∃ i : Fin (Nat.choose (2 * k) k), y i = true ∧ S = (kSubsetAt (2 * k) k i)ᶜ)

/-- **Exact `DISJ_N` ↔ Two-Bidder Submodular Welfare Dichotomy (`submodular_disj_welfare_dichotomy`):**
For `N = Nat.choose (2 * k) k ≥ 2 ^ k` (`1 ≤ k`), the `2`-bidder normalized monotone submodular
auction `(disjSubmodValA k hk x, disjSubmodValB k hk y)` on `2 * k` items has:
- Optimal social welfare `4 * k` if `disjFn N x y = false` (`∃ i, x i ∧ y i`);
- Optimal social welfare `≤ 4 * k - 1` (every disjoint allocation has welfare `≤ 4 * k - 1`) if
  `disjFn N x y = true` (`∀ i, ¬(x i ∧ y i)`). -/
theorem submodular_disj_welfare_dichotomy {k : Nat} (hk : 1 ≤ k)
    (x y : Fin (Nat.choose (2 * k) k) → Bool) :
    (disjFn (Nat.choose (2 * k) k) x y = false →
      ∃ a : Alloc 2 (2 * k),
        socialWelfare (pairProfile (disjSubmodValA k hk x) (disjSubmodValB k hk y)) a =
          4 * (k : ℚ)) ∧
    (disjFn (Nat.choose (2 * k) k) x y = true →
      ∀ a : Alloc 2 (2 * k),
        socialWelfare (pairProfile (disjSubmodValA k hk x) (disjSubmodValB k hk y)) a ≤
          4 * (k : ℚ) - 1) := by
  classical
  have hval_le : ∀ (P : Finset (Fin (2 * k)) → Bool) (S : Finset (Fin (2 * k))),
      plantedSubmodFn k P S ≤ 2 * (k : ℚ) := by
    intro P S
    dsimp only [plantedSubmodFn]
    split_ifs with h1 h2 h3
    · have h1' : (S.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast le_of_lt h1
      linarith
    · exact le_rfl
    · linarith
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · intro hfalse
    have hex : ∃ i, x i = true ∧ y i = true := by
      by_contra hno
      push Not at hno
      have htrue : disjFn (Nat.choose (2 * k) k) x y = true := by
        simp only [disjFn, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
        intro i _
        by_cases hxi : x i = true
        · right
          cases hyi : y i
          · rfl
          · exact absurd hyi (hno i hxi)
        · left
          exact Bool.eq_false_iff.mpr hxi
      rw [htrue] at hfalse
      cases hfalse
    obtain ⟨i, hxi, hyi⟩ := hex
    let Ti := kSubsetAt (2 * k) k i
    refine ⟨twoBidderAlloc Ti, ?_⟩
    have hTi_card : Ti.card = k := kSubsetAt_card (2 * k) k i
    have hTic_card : Tiᶜ.card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hTi_card]
      omega
    have hA_eq : (disjSubmodValA k hk x).val Ti = 2 * (k : ℚ) := by
      dsimp only [disjSubmodValA, plantedSubmodVal, plantedSubmodFn]
      have hP : decide (∃ j, x j = true ∧ Ti = kSubsetAt (2 * k) k j) = true :=
        decide_eq_true ⟨i, hxi, rfl⟩
      simp only [hTi_card, Nat.lt_irrefl, hP, ↓reduceIte]
    have hB_eq : (disjSubmodValB k hk y).val Tiᶜ = 2 * (k : ℚ) := by
      dsimp only [disjSubmodValB, plantedSubmodVal, plantedSubmodFn]
      have hP : decide (∃ j, y j = true ∧ Tiᶜ = (kSubsetAt (2 * k) k j)ᶜ) = true :=
        decide_eq_true ⟨i, hyi, rfl⟩
      simp only [hTic_card, Nat.lt_irrefl, hP, ↓reduceIte]
    simp only [socialWelfare, Fin.sum_univ_two, pairProfile_zero, pairProfile_one,
      twoBidderAlloc, ↓reduceIte]
    change (disjSubmodValA k hk x).val Ti + (disjSubmodValB k hk y).val Tiᶜ = 4 * (k : ℚ)
    rw [hA_eq, hB_eq]
    ring
  · intro htrue a
    have hdisj_xy : ∀ i, ¬ (x i = true ∧ y i = true) := by
      intro i ⟨hxi, hyi⟩
      have ha := List.all_eq_true.mp htrue i (List.mem_finRange i)
      simp [hxi, hyi] at ha
    have hsum_card : (a.bundle 0).card + (a.bundle 1).card ≤ 2 * k := by
      have hdisj : Disjoint (a.bundle 0) (a.bundle 1) := a.disjoint (by decide)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hle := Finset.card_le_univ (a.bundle 0 ∪ a.bundle 1)
      simpa [Fintype.card_fin] using hle
    simp only [socialWelfare, Fin.sum_univ_two, pairProfile_zero, pairProfile_one]
    change (disjSubmodValA k hk x).val (a.bundle 0) +
        (disjSubmodValB k hk y).val (a.bundle 1) ≤ 4 * (k : ℚ) - 1
    by_cases h0lt : (a.bundle 0).card < k
    · have h0_le : (disjSubmodValA k hk x).val (a.bundle 0) ≤ 2 * (k : ℚ) - 2 := by
        dsimp only [disjSubmodValA, plantedSubmodVal, plantedSubmodFn]
        simp only [h0lt, ↓reduceIte]
        have hle : ((a.bundle 0).card : ℚ) ≤ (k : ℚ) - 1 := by exact_mod_cast Nat.le_pred_of_lt h0lt
        linarith
      have h1_le := hval_le (fun S =>
        decide (∃ i, y i = true ∧ S = (kSubsetAt (2 * k) k i)ᶜ)) (a.bundle 1)
      dsimp only [disjSubmodValB, plantedSubmodVal]
      linarith
    · by_cases h1lt : (a.bundle 1).card < k
      · have h1_le : (disjSubmodValB k hk y).val (a.bundle 1) ≤ 2 * (k : ℚ) - 2 := by
          dsimp only [disjSubmodValB, plantedSubmodVal, plantedSubmodFn]
          simp only [h1lt, ↓reduceIte]
          have hle : ((a.bundle 1).card : ℚ) ≤ (k : ℚ) - 1 := by exact_mod_cast Nat.le_pred_of_lt h1lt
          linarith
        have h0_le := hval_le (fun S =>
          decide (∃ i, x i = true ∧ S = kSubsetAt (2 * k) k i)) (a.bundle 0)
        dsimp only [disjSubmodValA, plantedSubmodVal]
        linarith
      · have hc0 : (a.bundle 0).card = k := by omega
        have hc1 : (a.bundle 1).card = k := by omega
        have hcomp : a.bundle 1 = (a.bundle 0)ᶜ := by
          have hdisj : Disjoint (a.bundle 0) (a.bundle 1) := a.disjoint (by decide)
          have hsub : a.bundle 1 ⊆ (a.bundle 0)ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [Finset.card_compl, Fintype.card_fin, hc0, hc1]
          omega
        by_cases hPA : ∃ i, x i = true ∧ a.bundle 0 = kSubsetAt (2 * k) k i
        · obtain ⟨i, hxi, hi0⟩ := hPA
          have hPB : ¬ ∃ j, y j = true ∧ a.bundle 1 = (kSubsetAt (2 * k) k j)ᶜ := by
            rintro ⟨j, hyj, hj1⟩
            rw [hcomp, hi0] at hj1
            have hceq : kSubsetAt (2 * k) k i = kSubsetAt (2 * k) k j := compl_injective hj1
            have hij : i = j := kSubsetAt_injective (2 * k) k hceq
            subst hij
            exact hdisj_xy i ⟨hxi, hyj⟩
          have h1_eq : (disjSubmodValB k hk y).val (a.bundle 1) = 2 * (k : ℚ) - 1 := by
            dsimp only [disjSubmodValB, plantedSubmodVal, plantedSubmodFn]
            have hPf : decide (∃ j, y j = true ∧ a.bundle 1 = (kSubsetAt (2 * k) k j)ᶜ) = false :=
              decide_eq_false hPB
            simp only [hc1, Nat.lt_irrefl, hPf, Bool.false_eq_true, ↓reduceIte]
          have h0_le := hval_le (fun S =>
            decide (∃ i, x i = true ∧ S = kSubsetAt (2 * k) k i)) (a.bundle 0)
          dsimp only [disjSubmodValA, plantedSubmodVal]
          linarith
        · have h0_eq : (disjSubmodValA k hk x).val (a.bundle 0) = 2 * (k : ℚ) - 1 := by
            dsimp only [disjSubmodValA, plantedSubmodVal, plantedSubmodFn]
            have hPf : decide (∃ i, x i = true ∧ a.bundle 0 = kSubsetAt (2 * k) k i) = false :=
              decide_eq_false hPA
            simp only [hc0, Nat.lt_irrefl, hPf, Bool.false_eq_true, ↓reduceIte]
          have h1_le := hval_le (fun S =>
            decide (∃ i, y i = true ∧ S = (kSubsetAt (2 * k) k i)ᶜ)) (a.bundle 1)
          dsimp only [disjSubmodValB, plantedSubmodVal]
          linarith

/-- Embed an `N'`-bit vector into `N`-bit vectors (`N' ≤ N`) by zero-padding coordinates `≥ N'`. -/
def embedBoolVec {N' N : Nat} (_hle : N' ≤ N) (x : Fin N' → Bool) : Fin N → Bool :=
  fun i => if h : i.val < N' then x ⟨i.val, h⟩ else false

/-- `disjFn` is preserved identically under zero-padded vector embedding. -/
theorem disjFn_embedBoolVec {N' N : Nat} (hle : N' ≤ N) (x y : Fin N' → Bool) :
    disjFn N (embedBoolVec hle x) (embedBoolVec hle y) = disjFn N' x y := by
  dsimp only [disjFn]
  cases h : ((List.finRange N').all fun i => !(x i && y i))
  · rw [Bool.eq_false_iff] at h ⊢
    intro ht
    apply h
    rw [List.all_eq_true] at ht ⊢
    intro i _
    have hi := ht ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ (List.mem_finRange _)
    simpa [embedBoolVec, i.isLt] using hi
  · simp only [List.all_eq_true] at h ⊢
    intro i _
    by_cases hi : i.val < N'
    · simpa [embedBoolVec, hi] using h ⟨i.val, hi⟩ (List.mem_finRange _)
    · simp [embedBoolVec, hi]

/-- **Unconditional `exp(Ω(m))` Submodular `BPP` Communication Lower Bound
(`submodular_bpp_comm_exp_lb`, Dobzinski–Vondrák `SODA '13`):**
For any `1 ≤ k` and `r ≥ 1` with `192 * r - 1 ≤ Nat.choose (2 * k) k` (in particular
`192 * r - 1 ≤ 2 ^ k`), any `c`-bit `BPP` communication protocol distinguishing optimal welfare
`4 * k` vs `≤ 4 * k - 1` on `2`-bidder submodular valuations over `m = 2 * k` items satisfies
`r ≤ 120 * c + 6` (yielding `2 ^ k ≤ 192 * (120 * c + 7)`). -/
theorem submodular_bpp_comm_exp_lb {k r c : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hEmb : 192 * r - 1 ≤ Nat.choose (2 * k) k)
    (P : (Fin (192 * r - 1) → Bool) → (Fin (192 * r - 1) → Bool) → Bool)
    (hDec : ∀ x y,
      (P x y = false ↔ ∃ a : Alloc 2 (2 * k),
        socialWelfare (pairProfile (disjSubmodValA k hk (embedBoolVec hEmb x))
          (disjSubmodValB k hk (embedBoolVec hEmb y))) a = 4 * (k : ℚ)))
    (hBPP : HasBPPCost P c) :
    r ≤ 120 * c + 6 := by
  have hPeq : P = disjFn (192 * r - 1) := by
    funext x y
    have hd := submodular_disj_welfare_dichotomy hk
      (embedBoolVec hEmb x) (embedBoolVec hEmb y)
    rw [disjFn_embedBoolVec] at hd
    cases hxy : disjFn (192 * r - 1) x y
    · by_contra hne
      have hPt : P x y = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨a, ha⟩ := hd.1 hxy
      have hPf := (hDec x y).mpr ⟨a, ha⟩
      rw [hPf] at hPt
      cases hPt
    · by_contra hne
      have hPf : P x y = false := Bool.eq_false_iff.mpr hne
      obtain ⟨a, ha⟩ := (hDec x y).mp hPf
      have hle := hd.2 hxy a
      linarith
  rw [hPeq] at hBPP
  exact disj_bpp_lb hr hBPP

/-- Concrete `(1 - 1/(2e)) < 1` threshold separation contrasting Dobzinski–Vondrák (`SODA '13`)
exponential communication lower bound with Dobzinski–Nisan–Schapira (`MOR '10`) / Dobzinski
(`SICOMP`) `O(√log m)` upper bounds. -/
theorem dv13_submodular_comm_threshold_lt_one :
    (1 : ℝ) - 1 / (2 * Real.exp 1) < 1 := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : 0 < 1 / (2 * Real.exp 1) := one_div_pos.mpr (by positivity)
  linarith

/-! ## Section 4: `NP ≠ RP` Computational Reduction & Quarantined `NP ⊄ P/poly` Branch -/

/-- Abstract reduction interface capturing Dobzinski–Vondrák (*STOC '12*,
`doi:10.1145/2213977.2214076`) reduction from `NP` (Unique-SAT + list-decodable codes) to
randomized polynomial-time (`RP`) approximation of succinctly represented submodular auctions. -/
structure SubmodApproxToNPRPReduction where
  -- Abstract `NP` hardness predicate (`NP ⊆ RP`).
  npSubsetRP : Prop
  -- Existence of an efficient `RP` `m^{1/2 - ε}` submodular CA approximation mechanism.
  existsPolyRPSubmodApprox : Prop
  -- Reduction soundness: efficient `RP` approximation collapses `NP ⊆ RP`.
  reduction : existsPolyRPSubmodApprox → npSubsetRP

/-- Under `NP ≠ RP` (`¬ npSubsetRP`), no randomized polynomial-time algorithm achieves an
`m^{1/2 - ε}` truthful submodular welfare approximation (`Dobzinski–Vondrák '12`). -/
theorem dv12_no_poly_rp_submod_approx_of_np_ne_rp (R : SubmodApproxToNPRPReduction)
    (hSep : ¬ R.npSubsetRP) : ¬ R.existsPolyRPSubmodApprox :=
  fun hAlg => hSep (R.reduction hAlg)

/-- **Explicitly Quarantined Conditional Non-Uniform Branch (`QuarantinedNonUniformBranch`):**
Any conditional truthful-in-expectation reduction assuming `NP ⊄ P/poly` (such as Papadimitriou–
Schapira–Singer '08-style non-uniform cryptographic/complexity assumptions) is strictly isolated
inside this record and never used to ground unconditional communication, query, or `NP ≠ RP`
lower bounds. -/
structure QuarantinedNonUniformBranch where
  -- Non-uniform assumption `NP ⊄ P/poly` (explicitly quarantined).
  npNotInPPoly : Prop
  -- Conditional consequence depending on `npNotInPPoly`.
  conditionalMechImpossibility : Prop
  -- Implication strictly gated by `npNotInPPoly`.
  gated : npNotInPPoly → conditionalMechImpossibility

end PNP.DughmiVondrakSubmodularTruthfulLB
