/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wu23FortificationCore
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Sum Theorems for Cover Number and Protocol Size (`Wu23`)

This module formalizes Sections 2 and 4 of Hao Wu, *"Direct Sum Theorems From Fortification"*
(`arXiv:2208.07730v2`, `doi:10.48550/arXiv.2208.07730`; proceedings version *LNCS*,
`doi:10.1007/978-981-96-1090-7_33`), deriving the cover-number direct sum (`Theorem 4.1`),
deterministic protocol-size direct sum (`Theorem 4.2`), Spira balancing on `DetCommProtocol`
(`Fact 2.6`), the Aho–Ullman–Yannakakis communication-to-cover collapse (`Fact 2.7`), and the
two-copy protocol-size direct sum (`Theorem 1.3` / `Corollary 4.7`).

## Main Components & Formalization Repairs

1. **`MonoRectCover` Bridge & `Cov(S × T)` Direct Sum (`Section 1`):**
   - Bridges `covProblem (fnRel F)` directly to `MonoRectCover` (`HasN1Cost` and `HasN0Cost`)
     from `PNP.CommunicationComplexityClassesCore`.
   - Proves `Theorem 4.1` (`cov_direct_sum_of_deltaFoolingSet`, `cov_direct_sum_clog`,
     `cov_direct_sum_log`) via double counting over repaired coordinate slices `rectSliceS` (`∩`
     rather than `∪`), plus the `δ ≥ 1` boundary theorem (`cov_direct_sum_one_le_delta`).
2. **Protocol Size `L(R)`, Sub-Additivity (`Fact 2.5`), Tree Measure `φ`, & `Theorem 4.2` (`Section 2`):**
   - Defines `rectLeafSize` (`L(R)`) on `DetCommProtocol` with `L(∅) = 0` (`rectLeafSize_empty`)
     to repair the `0/1` leaf count in `Fact 4.6`.
   - Proves rectangle sub-additivity (`Fact 2.5`), defines the average protocol-tree measure
     `protoPhi` (`Definitions 4.3–4.4`), proves `Fact 4.5`, `Fact 4.6`, and the repaired
     `≥` inequality of `Theorem 4.2` (`leafSize_direct_sum_of_deltaFoolingSet`,
     `leafSize_direct_sum_clog`, `leafSize_direct_sum_log`), plus `leafSize_direct_sum_one_le_delta`
     and the negative control refuting `∪` in place of `∩` (`union_vs_inter_slice_counterexample`).
3. **Spira Balancing (`Fact 2.6`) & Aho–Ullman–Yannakakis (`Fact 2.7`) (`Section 3`):**
   - Proves constructive Spira balancing (`spira_balance_protocol`) directly on
     `PNP.DeterministicQueryLiftingCore.DetCommProtocol`, yielding
     `log₂ L(S) ≤ C(S) ≤ 3 · Nat.clog 2 L(S) ≤ 6 · log₂ L(S)`.
   - Applies `PNP.CommunicationComplexityClassesCore.aho_ullman_yannakakis_collapse` to prove
     `√(log₂ L(F)) - 3 ≤ log₂ Cov(F)` (`sqrt_log_leafSize_le_log_cov_add_three`).
4. **Two-Copy `[KRW95]` Protocol-Size Direct Sum (`Section 4`):**
   - Proves `krw_two_copy_leafSize_direct_sum` (`Theorem 1.3` / `Corollary 4.7`): both the
     unconditional `log₂ L(F × F) ≥ log₂ L(F) + √(log₂ L(F)) - log₂ log₂(|A||B|) - 7` bound and
     the `Ω(√(log₂ L(F))) - log₂ log₂(|A||B|) - 4` form when `36 ≤ log₂ L(F)`.
-/

set_option autoImplicit false

namespace PNP.Wu23MonochromaticCoverDirectSum

open Finset
open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasRelCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover HasN1Cost HasN0Cost
  aho_ullman_yannakakis_collapse)
open PNP.Wu23FortificationCore

/-! ## Section 1: `MonoRectCover` Bridge & `Cov(S × T)` Direct Sum (`Theorem 4.1`) -/

section CoverDirectSum

/-- Convert a `RelIsMonochromatic` rectangle with color `b : Bool` for `fnRel F` into
`BoolRect.IsMonochromatic`. -/
theorem relMono_fnRel_iff {X Y : Type} (R : BoolRect X Y) (F : X → Y → Bool) (b : Bool) :
    RelIsMonochromatic R (fnRel F) b ↔ R.IsMonochromatic F b :=
  Iff.rfl

/-- Any monochromatic cover of `fnRel F` of size `c` simultaneously yields a `1`-monochromatic
cover (`HasN1Cost F (Nat.clog 2 c)`) and a `0`-monochromatic cover (`HasN0Cost F (Nat.clog 2 c)`). -/
theorem covProblem_to_hasN1_hasN0 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (F : X → Y → Bool) :
    let c := covProblem (fnRel F) (fnRel_isTotal F)
    HasN1Cost F (Nat.clog 2 c) ∧ HasN0Cost F (Nat.clog 2 c) := by
  intro c
  obtain ⟨χ, hlen, hm, hcov⟩ := covNum_spec (fnRel F) (fnRel_isTotal F) Finset.univ
  have hclog : c ≤ 2 ^ Nat.clog 2 c := Nat.le_pow_clog (by decide) c
  refine ⟨?_, ?_⟩
  · let rects1 : List (BoolRect X Y) := (χ.filter fun p => p.2 == true).map Prod.fst
    refine ⟨{
      rects := rects1
      mono := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hp' := List.mem_filter.mp hp
        have hb : p.2 = true := by simpa using hp'.2
        intro x y hmem
        have h := hm p hp'.1 x y hmem
        simpa [fnRel, hb] using h
      covers := by
        intro x y hf
        obtain ⟨p, hp, hmem⟩ := hcov (x, y) (Finset.mem_univ (x, y))
        have hfp : F x y = p.2 := hm p hp x y hmem
        have hp2 : p.2 = true := by rw [← hfp, hf]
        refine ⟨p.1, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp2]⟩, rfl⟩, hmem⟩
    }, ?_⟩
    have hfl : rects1.length ≤ χ.length := by
      dsimp only [rects1]
      rw [List.length_map]
      exact List.length_filter_le _ _
    exact le_trans hfl (le_trans hlen hclog)
  · let rects0 : List (BoolRect X Y) := (χ.filter fun p => p.2 == false).map Prod.fst
    refine ⟨{
      rects := rects0
      mono := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hp' := List.mem_filter.mp hp
        have hb : p.2 = false := by simpa using hp'.2
        intro x y hmem
        have h := hm p hp'.1 x y hmem
        simpa [fnRel, hb] using h
      covers := by
        intro x y hf
        obtain ⟨p, hp, hmem⟩ := hcov (x, y) (Finset.mem_univ (x, y))
        have hfp : F x y = p.2 := hm p hp x y hmem
        have hp2 : p.2 = false := by rw [← hfp, hf]
        refine ⟨p.1, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp2]⟩, rfl⟩, hmem⟩
    }, ?_⟩
    have hfl : rects0.length ≤ χ.length := by
      dsimp only [rects0]
      rw [List.length_map]
      exact List.length_filter_le _ _
    exact le_trans hfl (le_trans hlen hclog)

/-- Conversely, `HasN1Cost F c₁` and `HasN0Cost F c₀` imply `Cov(F) ≤ 2 ^ c₁ + 2 ^ c₀`. -/
theorem hasN1_hasN0_to_covProblem {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {F : X → Y → Bool} {c₁ c₀ : Nat}
    (h1 : HasN1Cost F c₁) (h0 : HasN0Cost F c₀) :
    covProblem (fnRel F) (fnRel_isTotal F) ≤ 2 ^ c₁ + 2 ^ c₀ := by
  obtain ⟨C₁, hsz1⟩ := h1
  obtain ⟨C₀, hsz0⟩ := h0
  let χ : List (BoolRect X Y × Bool) :=
    C₁.rects.map (fun r => (r, true)) ++ C₀.rects.map (fun r => (r, false))
  have hcov : RelRectCovers χ (fnRel F) Finset.univ := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp0
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp1
        exact C₁.mono r hr
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp0
        exact C₀.mono r hr
    · intro xy _
      cases hval : F xy.1 xy.2 with
      | true =>
          obtain ⟨r, hr, hmem⟩ := C₁.covers xy.1 xy.2 hval
          exact ⟨(r, true), List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩), hmem⟩
      | false =>
          obtain ⟨r, hr, hmem⟩ := C₀.covers xy.1 xy.2 hval
          exact ⟨(r, false), List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), hmem⟩
  have hle : covProblem (fnRel F) (fnRel_isTotal F) ≤ 2 ^ c₁ + 2 ^ c₀ := by
    have hle0 := covNum_le (fnRel_isTotal F) hcov
    have hlen : χ.length = C₁.rects.length + C₀.rects.length := by
      dsimp only [χ]
      rw [List.length_append, List.length_map, List.length_map]
    have hs1 : C₁.rects.length ≤ 2 ^ c₁ := hsz1
    have hs0 : C₀.rects.length ≤ 2 ^ c₀ := hsz0
    dsimp only [covProblem]
    omega
  exact hle

/-- Helper relating filtered list length to an indexed `Fin` sum. -/
private theorem list_filter_len_eq_sum {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length = ∑ i : Fin xs.length, if p xs[i] = true then 1 else 0
  | [] => by simp
  | x :: xs => by
      have ih := list_filter_len_eq_sum p xs
      simp only [Fin.getElem_fin] at ih
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      by_cases hx : p x = true
      · simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons, ih]
        omega
      · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih

/-- Slice nonemptiness predicate for double-counting over `R : BoolRect (A × P) (B × Q)`:
true iff `rectSliceS R p q` contains at least one `(a, b) : A × B`. -/
def sliceNonempty {A B P Q : Type} [Fintype A] [Fintype B]
    (R : BoolRect (A × P) (B × Q)) (p : P) (q : Q) : Bool :=
  decide (∃ a : A, ∃ b : B, (rectSliceS R p q).mem a b = true)

/-- `sliceNonempty R p q = true` iff `(p, q) ∈ rectProjT R`. -/
theorem sliceNonempty_eq_true_iff_mem_projT {A B P Q : Type} [Fintype A] [Fintype B]
    (R : BoolRect (A × P) (B × Q)) (p : P) (q : Q) :
    sliceNonempty R p q = true ↔ (rectProjT R).mem p q = true := by
  simp only [sliceNonempty, decide_eq_true_eq]
  exact rectSliceS_nonempty_iff_mem_projT R p q

/-- **Theorem 4.1 (`δ`-Fooling Cover Direct Sum, Repaired `[Wu23-E3]`):**
If `Λ ⊆ P × Q` is a `δ`-fooling set for `T` (`0 < δ`) and `A, B` are finite nonempty, then
`Cov(S × T) ≥ Cov(S) / δ`. -/
theorem cov_direct_sum_of_deltaFoolingSet {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    {Λ : Finset (P × Q)} {δ : ℝ} (hfool : IsDeltaFoolingSet T Λ δ) (hδ : 0 < δ) :
    (covProblem S hS : ℝ) / δ ≤ (covProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
  classical
  obtain ⟨hΛne, hno_mono⟩ := hfool
  obtain ⟨χ, hlen, hm, hcov⟩ :=
    covNum_spec (prodRel S T) (prodRel_isTotal hS hT) Finset.univ
  have hslice_cov : ∀ pq ∈ Λ,
      covProblem S hS ≤ (χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).length := by
    intro pq _
    let χpq := (χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).map
      (fun r => (rectSliceS r.1 pq.1 pq.2, r.2.1))
    have hcov_pq : RelRectCovers χpq S Finset.univ := by
      refine ⟨?_, ?_⟩
      · intro r hr
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        have hu_mem := (List.mem_filter.mp hu).1
        exact prodRel_sliceS_monochromatic (hm u hu_mem) pq.1 pq.2
      · intro ab _
        obtain ⟨u, hu, hmem⟩ := hcov ((ab.1, pq.1), (ab.2, pq.2)) (Finset.mem_univ _)
        have hsn : sliceNonempty u.1 pq.1 pq.2 = true :=
          (decide_eq_true_eq).mpr ⟨ab.1, ab.2, hmem⟩
        refine ⟨(rectSliceS u.1 pq.1 pq.2, u.2.1),
          List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hsn⟩, rfl⟩, hmem⟩
    have hle := covNum_le hS hcov_pq
    have hlen_eq : χpq.length = (χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).length := by
      dsimp only [χpq]; rw [List.length_map]
    dsimp only [covProblem]
    omega
  have hΛposR : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛne.card_pos
  have hrect_bound : ∀ i : Fin χ.length,
      ((Λ.filter (fun pq => sliceNonempty (χ[i]).1 pq.1 pq.2)).card : ℝ) ≤
        δ * (Λ.card : ℝ) := by
    intro i
    let Λ' := Λ.filter (fun pq => sliceNonempty (χ[i]).1 pq.1 pq.2)
    by_contra hgt
    have hgt' : δ < (Λ'.card : ℝ) / (Λ.card : ℝ) :=
      (lt_div_iff₀ hΛposR).mpr (lt_of_not_ge hgt)
    have hmono_T := (prodRel_proj_monochromatic (hm (χ[i]) (List.getElem_mem i.isLt))).2
    refine hno_mono Λ' (Finset.filter_subset _ _) hgt' (rectProjT (χ[i]).1) (χ[i]).2.2 hmono_T ?_
    intro pq hpq
    exact (sliceNonempty_eq_true_iff_mem_projT _ _ _).mp (Finset.mem_filter.mp hpq).2
  have hsum_lb : (Λ.card : ℝ) * (covProblem S hS : ℝ) ≤
      ∑ pq ∈ Λ, ((χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).length : ℝ) := by
    have h1 : (Λ.card : ℝ) * (covProblem S hS : ℝ) = ∑ _pq ∈ Λ, (covProblem S hS : ℝ) := by
      simp
    rw [h1]
    exact Finset.sum_le_sum fun pq hpq => by exact_mod_cast hslice_cov pq hpq
  have hfilter_sum : ∀ (pq : P × Q),
      ((χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).length : ℝ) =
      ∑ i : Fin χ.length, if sliceNonempty (χ[i]).1 pq.1 pq.2 = true then (1 : ℝ) else 0 := by
    intro pq
    have hnat := list_filter_len_eq_sum (fun r => sliceNonempty r.1 pq.1 pq.2) χ
    exact_mod_cast hnat
  have hswap : (∑ pq ∈ Λ, ((χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).length : ℝ)) =
      ∑ i : Fin χ.length, ((Λ.filter (fun pq => sliceNonempty (χ[i]).1 pq.1 pq.2)).card : ℝ) := by
    calc (∑ pq ∈ Λ, ((χ.filter fun r => sliceNonempty r.1 pq.1 pq.2).length : ℝ))
        = ∑ pq ∈ Λ, ∑ i : Fin χ.length,
            if sliceNonempty (χ[i]).1 pq.1 pq.2 = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun pq _ => hfilter_sum pq
      _ = ∑ i : Fin χ.length, ∑ pq ∈ Λ,
            if sliceNonempty (χ[i]).1 pq.1 pq.2 = true then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ i : Fin χ.length,
            ((Λ.filter (fun pq => sliceNonempty (χ[i]).1 pq.1 pq.2)).card : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          simp
  have hsum_ub : ∑ i : Fin χ.length,
      ((Λ.filter (fun pq => sliceNonempty (χ[i]).1 pq.1 pq.2)).card : ℝ) ≤
      (χ.length : ℝ) * (δ * (Λ.card : ℝ)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin χ.length))) =>
      hrect_bound i
    simpa using this
  have hprod : (Λ.card : ℝ) * (covProblem S hS : ℝ) ≤ (χ.length : ℝ) * (δ * (Λ.card : ℝ)) :=
    le_trans hsum_lb (hswap ▸ hsum_ub)
  have hdiv_step : (covProblem S hS : ℝ) ≤ (χ.length : ℝ) * δ := by
    nlinarith
  have hle_χ : (covProblem S hS : ℝ) / δ ≤ (χ.length : ℝ) := (div_le_iff₀ hδ).mpr hdiv_step
  exact le_trans hle_χ (by exact_mod_cast hlen)

/-- `[Wu23-E6]` Boundary direct sum for `Cov` when `1 ≤ δ`: whenever `P` and `Q` are nonempty,
fixing `(p₀, q₀) ∈ P × Q` gives `Cov(S) ≤ Cov(S × T)`, hence `Cov(S) / δ ≤ Cov(S × T)`. -/
theorem cov_direct_sum_one_le_delta {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hP : Nonempty P) (hQ : Nonempty Q) :
    covProblem S hS ≤ covProblem (prodRel S T) (prodRel_isTotal hS hT) ∧
    ∀ δ : ℝ, 1 ≤ δ →
      (covProblem S hS : ℝ) / δ ≤ (covProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
  obtain ⟨p₀⟩ := hP
  obtain ⟨q₀⟩ := hQ
  obtain ⟨χ, hlen, hm, hcov⟩ :=
    covNum_spec (prodRel S T) (prodRel_isTotal hS hT) Finset.univ
  let χ' : List (BoolRect A B × O) := χ.map fun r => (rectSliceS r.1 p₀ q₀, r.2.1)
  have hcov' : RelRectCovers χ' S Finset.univ := by
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      exact prodRel_sliceS_monochromatic (hm u hu) p₀ q₀
    · intro ab _
      obtain ⟨u, hu, hmem⟩ := hcov ((ab.1, p₀), (ab.2, q₀)) (Finset.mem_univ _)
      exact ⟨(rectSliceS u.1 p₀ q₀, u.2.1), List.mem_map.mpr ⟨u, hu, rfl⟩, hmem⟩
  have hle : covProblem S hS ≤ covProblem (prodRel S T) (prodRel_isTotal hS hT) := by
    have h1 := covNum_le hS hcov'
    have h2 : χ'.length = χ.length := by dsimp only [χ']; rw [List.length_map]
    dsimp only [covProblem]
    omega
  refine ⟨hle, fun δ hδ => ?_⟩
  have hcov_nn : (0 : ℝ) ≤ (covProblem S hS : ℝ) := Nat.cast_nonneg _
  have hdiv_le : (covProblem S hS : ℝ) / δ ≤ (covProblem S hS : ℝ) :=
    div_le_self hcov_nn hδ
  exact le_trans hdiv_le (by exact_mod_cast hle)

/-- **Theorem 4.1 (Exact `Nat.clog 2` Cover Direct Sum):** For total `S, T` with `2 ≤ |P| · |Q|`,
`Cov(S) · Cov(T) ≤ 16 · Nat.clog 2 (|P| · |Q|) · Cov(S × T)`. -/
theorem cov_direct_sum_clog {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hPQ : 2 ≤ Fintype.card P * Fintype.card Q) :
    covProblem S hS * covProblem T hT ≤
      16 * Nat.clog 2 (Fintype.card P * Fintype.card Q) *
        covProblem (prodRel S T) (prodRel_isTotal hS hT) := by
  let c := Nat.clog 2 (Fintype.card P * Fintype.card Q)
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hcz : c = 0 := by omega
    have hle : Fintype.card P * Fintype.card Q ≤ 2 ^ c :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    rw [hcz, Nat.pow_zero] at hle
    omega
  have hPQne : (Finset.univ : Finset (P × Q)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_prod]
    omega
  have hcovT_pos : 0 < covProblem T hT := covNum_pos T hT hPQne
  obtain ⟨Λ, _, _, hfool⟩ := fortification_of_cover_number_clog T hT hPQ
  have hδ : 0 < (16 * (c : ℝ)) / (covProblem T hT : ℝ) := by positivity
  have hreal := cov_direct_sum_of_deltaFoolingSet S hS T hT hfool hδ
  have hcovT_posR : (0 : ℝ) < (covProblem T hT : ℝ) := Nat.cast_pos.mpr hcovT_pos
  have hcposR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
  have heq : (covProblem S hS : ℝ) / ((16 * (c : ℝ)) / (covProblem T hT : ℝ)) =
      ((covProblem S hS : ℝ) * (covProblem T hT : ℝ)) / (16 * (c : ℝ)) := by
    field_simp [ne_of_gt hcovT_posR, ne_of_gt hcposR]
  rw [heq, div_le_iff₀ (by positivity)] at hreal
  have hcast : ((covProblem S hS * covProblem T hT : Nat) : ℝ) ≤
      ((16 * c * covProblem (prodRel S T) (prodRel_isTotal hS hT) : Nat) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/-- **Theorem 4.1 / Theorem 1.6 (Logarithmic Cover Direct Sum):** For total `S, T` with `A, B`
nonempty and `2 ≤ |P| · |Q|`,
`log₂ Cov(S × T) ≥ log₂ Cov(S) + log₂ Cov(T) - log₂ log₂(|P| · |Q|) - 4`. -/
theorem cov_direct_sum_log {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B)
    (hPQ : 2 ≤ Fintype.card P * Fintype.card Q) :
    Real.logb 2 (covProblem S hS : ℝ) + Real.logb 2 (covProblem T hT : ℝ) -
      Real.logb 2 (Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ)) - 4 ≤
      Real.logb 2 (covProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
  have hABne : (Finset.univ : Finset (A × B)).Nonempty := by
    obtain ⟨a₀⟩ := hA; obtain ⟨b₀⟩ := hB; exact ⟨(a₀, b₀), Finset.mem_univ _⟩
  have hPQne : (Finset.univ : Finset (P × Q)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_prod]
    omega
  have hcovS_pos : (0 : ℝ) < (covProblem S hS : ℝ) := Nat.cast_pos.mpr (covNum_pos S hS hABne)
  have hcovT_pos : (0 : ℝ) < (covProblem T hT : ℝ) := Nat.cast_pos.mpr (covNum_pos T hT hPQne)
  have hPQR2 : (2 : ℝ) ≤ ((Fintype.card P * Fintype.card Q : Nat) : ℝ) := by exact_mod_cast hPQ
  have hlogPQ_ge1 : 1 ≤ Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPQR2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hlogPQ_pos : 0 < Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ) := by linarith
  obtain ⟨Λ, _, _, hfool⟩ := fortification_of_cover_number_real T hT hPQ
  let logPQ := Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ)
  have hδ : 0 < (16 * logPQ) / (covProblem T hT : ℝ) := by positivity
  have hreal := cov_direct_sum_of_deltaFoolingSet S hS T hT hfool hδ
  have hcovST_pos : (0 : ℝ) < (covProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
    have h1 : 0 < (covProblem S hS : ℝ) / ((16 * logPQ) / (covProblem T hT : ℝ)) :=
      div_pos hcovS_pos hδ
    linarith
  have hlog_mono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (div_pos hcovS_pos hδ) hreal
  have heq : (covProblem S hS : ℝ) / ((16 * logPQ) / (covProblem T hT : ℝ)) =
      ((covProblem S hS : ℝ) * (covProblem T hT : ℝ)) / (16 * logPQ) := by
    field_simp [ne_of_gt hcovT_pos, ne_of_gt hlogPQ_pos]
  rw [heq, Real.logb_div (ne_of_gt (mul_pos hcovS_pos hcovT_pos)) (by positivity),
    Real.logb_mul (ne_of_gt hcovS_pos) (ne_of_gt hcovT_pos),
    Real.logb_mul (by norm_num) (ne_of_gt hlogPQ_pos)] at hlog_mono
  have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : Nat) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog16] at hlog_mono
  linarith

end CoverDirectSum

/-! ## Section 2: Protocol Size `L(R)`, Sub-Additivity (`Fact 2.5`), & `Theorem 4.2` -/

section ProtocolSizeDirectSum

/-- Deterministic protocol `π : DetCommProtocol A B O` solves relation `S` on rectangle `R`
if `S a b (π.eval a b)` holds for every `(a, b) ∈ R`. -/
def solvesRelOn {A B O : Type} (π : DetCommProtocol A B O)
    (S : CommRel A B O) (R : BoolRect A B) : Prop :=
  ∀ a b, R.mem a b = true → S a b (π.eval a b)

-- Trivial Bob-side protocol resolving `b ∈ ys` over a finite list `ys : List B`.
private noncomputable def trivialBobProto {A B O : Type} [DecidableEq B]
    (S : CommRel A B O) (hS : S.IsTotal) (a : A) (b₀ : B) :
    List B → DetCommProtocol A B O
  | [] => .leaf (Classical.choose (hS a b₀))
  | b :: bs =>
      .bob (fun y => decide (y = b))
        (trivialBobProto S hS a b₀ bs)
        (.leaf (Classical.choose (hS a b)))

private theorem trivialBobProto_eval {A B O : Type} [DecidableEq B]
    (S : CommRel A B O) (hS : S.IsTotal) (a : A) (b₀ : B) :
    ∀ (ys : List B) (y : B), y ∈ ys → S a y ((trivialBobProto S hS a b₀ ys).eval a y)
  | [], _, h => by cases h
  | b :: bs, y, hy => by
      dsimp only [trivialBobProto, DetCommProtocol.eval]
      by_cases heq : y = b
      · subst heq
        simp only [decide_true, ↓reduceIte]
        exact Classical.choose_spec (hS a y)
      · have hy' : y ∈ bs := by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl heq
          · exact hy'
        simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte]
        exact trivialBobProto_eval S hS a b₀ bs y hy'

-- Trivial Alice-and-Bob protocol resolving `(x, y)` over `xs × ys`.
private noncomputable def trivialAliceProto {A B O : Type} [DecidableEq A] [DecidableEq B]
    (S : CommRel A B O) (hS : S.IsTotal) (a₀ : A) (b₀ : B) (ys : List B) :
    List A → DetCommProtocol A B O
  | [] => trivialBobProto S hS a₀ b₀ ys
  | a :: as =>
      .alice (fun x => decide (x = a))
        (trivialAliceProto S hS a₀ b₀ ys as)
        (trivialBobProto S hS a b₀ ys)

private theorem trivialAliceProto_eval {A B O : Type} [DecidableEq A] [DecidableEq B]
    (S : CommRel A B O) (hS : S.IsTotal) (a₀ : A) (b₀ : B) (ys : List B) :
    ∀ (xs : List A) (x : A) (y : B), x ∈ xs → y ∈ ys →
      S x y ((trivialAliceProto S hS a₀ b₀ ys xs).eval x y)
  | [], _, _, hx, _ => by cases hx
  | a :: as, x, y, hx, hy => by
      dsimp only [trivialAliceProto, DetCommProtocol.eval]
      by_cases heq : x = a
      · subst heq
        simp only [decide_true, ↓reduceIte]
        exact trivialBobProto_eval S hS x b₀ ys y hy
      · have hx' : x ∈ as := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd rfl heq
          · exact hx'
        simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte]
        exact trivialAliceProto_eval S hS a₀ b₀ ys as x y hx' hy

/-- Every total relation on finite nonempty `A × B` admits a `DetCommProtocol` solving `S` on
all of `A × B` (and hence on every rectangle `R`). -/
theorem exists_detComm_solvesRel {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {S : CommRel A B O} (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) :
    ∃ π : DetCommProtocol A B O, π.SolvesRel S := by
  classical
  obtain ⟨a₀⟩ := hA
  obtain ⟨b₀⟩ := hB
  refine ⟨trivialAliceProto S hS a₀ b₀ Finset.univ.toList Finset.univ.toList, fun x y => ?_⟩
  exact trivialAliceProto_eval S hS a₀ b₀ Finset.univ.toList Finset.univ.toList x y
    (Finset.mem_toList.mpr (Finset.mem_univ x))
    (Finset.mem_toList.mpr (Finset.mem_univ y))

private theorem exists_proto_solves_rect {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {S : CommRel A B O} (hS : S.IsTotal)
    {R : BoolRect A B} (hne : ∃ a : A, ∃ b : B, R.mem a b = true) :
    ∃ k : Nat, ∃ π : DetCommProtocol A B O, π.leafCount ≤ k ∧ solvesRelOn π S R := by
  obtain ⟨a₀, b₀, _⟩ := hne
  obtain ⟨π, hπ⟩ := exists_detComm_solvesRel hS ⟨a₀⟩ ⟨b₀⟩
  exact ⟨π.leafCount, π, le_rfl, fun a b _ => hπ a b⟩

/-- Protocol-size complexity `L(R)` of solving total relation `S` on rectangle `R`
(`Definition 2.4`), explicitly defined to be `0` when `R` is empty (`[Wu23-E6]`). -/
noncomputable def rectLeafSize {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (R : BoolRect A B) : Nat := by
  classical
  exact if h : ∃ a : A, ∃ b : B, R.mem a b = true then
    Nat.find (exists_proto_solves_rect hS h)
  else 0

/-- Whole-problem protocol-size complexity `L(S) := L(A × B)` (`Definition 2.4`). -/
noncomputable def leafSizeProblem {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal) : Nat :=
  rectLeafSize S hS ⟨fun _ => true, fun _ => true⟩

/-- `[Wu23-E6]` `L(∅) = 0`: every empty rectangle has protocol size `0`. -/
theorem rectLeafSize_empty {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    {R : BoolRect A B} (hempty : ∀ a b, R.mem a b = false) :
    rectLeafSize S hS R = 0 := by
  have hn : ¬ ∃ a : A, ∃ b : B, R.mem a b = true := by
    rintro ⟨a, b, hab⟩
    rw [hempty a b] at hab
    cases hab
  simp [rectLeafSize, hn]

/-- Every nonempty rectangle has `1 ≤ L(R)`. -/
theorem rectLeafSize_pos {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    {R : BoolRect A B} (hne : ∃ a : A, ∃ b : B, R.mem a b = true) :
    1 ≤ rectLeafSize S hS R := by
  classical
  simp only [rectLeafSize, hne, ↓reduceDIte]
  obtain ⟨π, hle, _⟩ := Nat.find_spec (exists_proto_solves_rect hS hne)
  exact le_trans π.leafCount_pos hle

/-- On nonempty domains, `1 ≤ L(S)`. -/
theorem leafSizeProblem_pos {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) :
    1 ≤ leafSizeProblem S hS := by
  obtain ⟨a₀⟩ := hA; obtain ⟨b₀⟩ := hB
  exact rectLeafSize_pos S hS ⟨a₀, b₀, rfl⟩

/-- Any protocol solving `S` on `R` upper-bounds `L(R)` by its leaf count. -/
theorem rectLeafSize_le_of_solves {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {S : CommRel A B O} (hS : S.IsTotal)
    {R : BoolRect A B} (π : DetCommProtocol A B O) (hsol : solvesRelOn π S R) :
    rectLeafSize S hS R ≤ π.leafCount := by
  classical
  by_cases hne : ∃ a : A, ∃ b : B, R.mem a b = true
  · simp only [rectLeafSize, hne, ↓reduceDIte]
    exact Nat.find_min' (exists_proto_solves_rect hS hne) ⟨π, le_rfl, hsol⟩
  · have hemp : ∀ a b, R.mem a b = false := fun a b =>
      Bool.eq_false_iff.mpr fun h => hne ⟨a, b, h⟩
    rw [rectLeafSize_empty S hS hemp]
    exact Nat.zero_le _

/-- Every nonempty rectangle `R` admits an optimal protocol of leaf count `≤ L(R)`. -/
theorem rectLeafSize_spec {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    {R : BoolRect A B} (hne : ∃ a : A, ∃ b : B, R.mem a b = true) :
    ∃ π : DetCommProtocol A B O, π.leafCount ≤ rectLeafSize S hS R ∧ solvesRelOn π S R := by
  classical
  simp only [rectLeafSize, hne, ↓reduceDIte]
  exact Nat.find_spec (exists_proto_solves_rect hS hne)

/-- Every monochromatic rectangle `R` satisfies `L(R) ≤ 1` (`0` if empty, `1` if nonempty). -/
theorem rectLeafSize_le_one_of_mono {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    {R : BoolRect A B} {o : O} (hmono : RelIsMonochromatic R S o) :
    rectLeafSize S hS R ≤ 1 :=
  rectLeafSize_le_of_solves hS (.leaf o) fun a b hm => hmono a b hm

/-- Monotonicity of `L(R)` under rectangle inclusion (`R₁ ⊆ R₂ → L(R₁) ≤ L(R₂)`). -/
theorem rectLeafSize_mono {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    {R₁ R₂ : BoolRect A B} (hsub : ∀ a b, R₁.mem a b = true → R₂.mem a b = true) :
    rectLeafSize S hS R₁ ≤ rectLeafSize S hS R₂ := by
  by_cases hne1 : ∃ a : A, ∃ b : B, R₁.mem a b = true
  · obtain ⟨a, b, hab⟩ := hne1
    have hne2 : ∃ a : A, ∃ b : B, R₂.mem a b = true := ⟨a, b, hsub a b hab⟩
    obtain ⟨π, hlen, hsol⟩ := rectLeafSize_spec S hS hne2
    exact le_trans (rectLeafSize_le_of_solves hS π fun x y hm => hsol x y (hsub x y hm)) hlen
  · have hemp : ∀ a b, R₁.mem a b = false := fun a b =>
      Bool.eq_false_iff.mpr fun h => hne1 ⟨a, b, h⟩
    rw [rectLeafSize_empty S hS hemp]
    exact Nat.zero_le _

/-- **Fact 2.5 (Alice Split Sub-Additivity):** Partitioning Alice's side of `R` via predicate
`f : A → Bool` satisfies `L(R) ≤ L(R₀) + L(R₁)`. -/
theorem rectLeafSize_subadd_alice {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (R : BoolRect A B) (f : A → Bool) :
    rectLeafSize S hS R ≤
      rectLeafSize S hS ⟨fun a => R.A a && !f a, R.B⟩ +
      rectLeafSize S hS ⟨fun a => R.A a && f a, R.B⟩ := by
  let R₀ : BoolRect A B := ⟨fun a => R.A a && !f a, R.B⟩
  let R₁ : BoolRect A B := ⟨fun a => R.A a && f a, R.B⟩
  by_cases h0 : ∃ a : A, ∃ b : B, R₀.mem a b = true
  · by_cases h1 : ∃ a : A, ∃ b : B, R₁.mem a b = true
    · obtain ⟨p0, hl0, hs0⟩ := rectLeafSize_spec S hS h0
      obtain ⟨p1, hl1, hs1⟩ := rectLeafSize_spec S hS h1
      let π : DetCommProtocol A B O := .alice f p0 p1
      have hsol : solvesRelOn π S R := by
        intro a b hm
        simp only [BoolRect.mem, Bool.and_eq_true] at hm
        dsimp only [π, DetCommProtocol.eval]
        cases hfa : f a with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hs0 a b (by simp [R₀, BoolRect.mem, hm.1, hm.2, hfa])
        | true =>
            simp only [↓reduceIte]
            exact hs1 a b (by simp [R₁, BoolRect.mem, hm.1, hm.2, hfa])
      have hle := rectLeafSize_le_of_solves hS π hsol
      have hlc : π.leafCount = p0.leafCount + p1.leafCount := rfl
      dsimp only [R₀] at hl0
      dsimp only [R₁] at hl1
      omega
    · have hemp1 : ∀ a b, R₁.mem a b = false := fun a b =>
        Bool.eq_false_iff.mpr fun h => h1 ⟨a, b, h⟩
      have hsub : ∀ a b, R.mem a b = true → R₀.mem a b = true := by
        intro a b hm
        cases hfa : f a with
        | false =>
            simp only [BoolRect.mem, Bool.and_eq_true] at hm
            simp [R₀, BoolRect.mem, hm.1, hm.2, hfa]
        | true =>
            simp only [BoolRect.mem, Bool.and_eq_true] at hm
            have h1t : R₁.mem a b = true := by simp [R₁, BoolRect.mem, hm.1, hm.2, hfa]
            rw [hemp1 a b] at h1t
            cases h1t
      have hm := rectLeafSize_mono S hS hsub
      dsimp only [R₀] at hm
      exact le_trans hm (Nat.le_add_right _ _)
  · have hemp0 : ∀ a b, R₀.mem a b = false := fun a b =>
      Bool.eq_false_iff.mpr fun h => h0 ⟨a, b, h⟩
    have hsub : ∀ a b, R.mem a b = true → R₁.mem a b = true := by
      intro a b hm
      cases hfa : f a with
      | true =>
          simp only [BoolRect.mem, Bool.and_eq_true] at hm
          simp [R₁, BoolRect.mem, hm.1, hm.2, hfa]
      | false =>
          simp only [BoolRect.mem, Bool.and_eq_true] at hm
          have h0t : R₀.mem a b = true := by simp [R₀, BoolRect.mem, hm.1, hm.2, hfa]
          rw [hemp0 a b] at h0t
          cases h0t
    have hm := rectLeafSize_mono S hS hsub
    dsimp only [R₁] at hm
    exact le_trans hm (Nat.le_add_left _ _)

/-- **Fact 2.5 (Bob Split Sub-Additivity):** Partitioning Bob's side of `R` via predicate
`g : B → Bool` satisfies `L(R) ≤ L(R₀) + L(R₁)`. -/
theorem rectLeafSize_subadd_bob {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (R : BoolRect A B) (g : B → Bool) :
    rectLeafSize S hS R ≤
      rectLeafSize S hS ⟨R.A, fun b => R.B b && !g b⟩ +
      rectLeafSize S hS ⟨R.A, fun b => R.B b && g b⟩ := by
  let R₀ : BoolRect A B := ⟨R.A, fun b => R.B b && !g b⟩
  let R₁ : BoolRect A B := ⟨R.A, fun b => R.B b && g b⟩
  by_cases h0 : ∃ a : A, ∃ b : B, R₀.mem a b = true
  · by_cases h1 : ∃ a : A, ∃ b : B, R₁.mem a b = true
    · obtain ⟨p0, hl0, hs0⟩ := rectLeafSize_spec S hS h0
      obtain ⟨p1, hl1, hs1⟩ := rectLeafSize_spec S hS h1
      let π : DetCommProtocol A B O := .bob g p0 p1
      have hsol : solvesRelOn π S R := by
        intro a b hm
        simp only [BoolRect.mem, Bool.and_eq_true] at hm
        dsimp only [π, DetCommProtocol.eval]
        cases hgb : g b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hs0 a b (by simp [R₀, BoolRect.mem, hm.1, hm.2, hgb])
        | true =>
            simp only [↓reduceIte]
            exact hs1 a b (by simp [R₁, BoolRect.mem, hm.1, hm.2, hgb])
      have hle := rectLeafSize_le_of_solves hS π hsol
      have hlc : π.leafCount = p0.leafCount + p1.leafCount := rfl
      dsimp only [R₀] at hl0
      dsimp only [R₁] at hl1
      omega
    · have hemp1 : ∀ a b, R₁.mem a b = false := fun a b =>
        Bool.eq_false_iff.mpr fun h => h1 ⟨a, b, h⟩
      have hsub : ∀ a b, R.mem a b = true → R₀.mem a b = true := by
        intro a b hm
        cases hgb : g b with
        | false =>
            simp only [BoolRect.mem, Bool.and_eq_true] at hm
            simp [R₀, BoolRect.mem, hm.1, hm.2, hgb]
        | true =>
            simp only [BoolRect.mem, Bool.and_eq_true] at hm
            have h1t : R₁.mem a b = true := by simp [R₁, BoolRect.mem, hm.1, hm.2, hgb]
            rw [hemp1 a b] at h1t
            cases h1t
      have hm := rectLeafSize_mono S hS hsub
      dsimp only [R₀] at hm
      exact le_trans hm (Nat.le_add_right _ _)
  · have hemp0 : ∀ a b, R₀.mem a b = false := fun a b =>
      Bool.eq_false_iff.mpr fun h => h0 ⟨a, b, h⟩
    have hsub : ∀ a b, R.mem a b = true → R₁.mem a b = true := by
      intro a b hm
      cases hgb : g b with
      | true =>
          simp only [BoolRect.mem, Bool.and_eq_true] at hm
          simp [R₁, BoolRect.mem, hm.1, hm.2, hgb]
      | false =>
          simp only [BoolRect.mem, Bool.and_eq_true] at hm
          have h0t : R₀.mem a b = true := by simp [R₀, BoolRect.mem, hm.1, hm.2, hgb]
          rw [hemp0 a b] at h0t
          cases h0t
    have hm := rectLeafSize_mono S hS hsub
    dsimp only [R₁] at hm
    exact le_trans hm (Nat.le_add_left _ _)

/-- Total slice protocol-size sum `∑_{(p,q) ∈ Λ} L(R_{(p,q)})` (`Definition 4.4`, unnormalized). -/
noncomputable def protoPhiSum {A B O P Q : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (Λ : Finset (P × Q)) (R : BoolRect (A × P) (B × Q)) : Nat :=
  ∑ pq ∈ Λ, rectLeafSize S hS (rectSliceS R pq.1 pq.2)

/-- Average protocol-tree measure `φ(R) = (1 / |Λ|) ∑_{(p,q) ∈ Λ} L(R_{(p,q)})` (`Definition 4.4`). -/
noncomputable def protoPhi {A B O P Q : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (Λ : Finset (P × Q)) (R : BoolRect (A × P) (B × Q)) : ℝ :=
  (protoPhiSum S hS Λ R : ℝ) / (Λ.card : ℝ)

/-- **Fact 4.5 (Root Value):** At the full product rectangle `(A × P) × (B × Q)`, `φ` equals
`L(S)` whenever `Λ` is nonempty. -/
theorem protoPhi_root {A B O P Q : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    {Λ : Finset (P × Q)} (hΛ : Λ.Nonempty) :
    protoPhi S hS Λ ⟨fun _ => true, fun _ => true⟩ = (leafSizeProblem S hS : ℝ) := by
  have hslice : ∀ pq : P × Q,
      rectSliceS (⟨fun _ => true, fun _ => true⟩ : BoolRect (A × P) (B × Q)) pq.1 pq.2 =
      ⟨fun _ => true, fun _ => true⟩ := fun _ => rfl
  have hsum : protoPhiSum S hS Λ ⟨fun _ => true, fun _ => true⟩ =
      Λ.card * leafSizeProblem S hS := by
    dsimp only [protoPhiSum, leafSizeProblem]
    simp [hslice]
  have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  dsimp only [protoPhi]
  rw [hsum]
  push_cast
  field_simp [ne_of_gt hΛpos]

/-- **Fact 4.5 (Tree Sub-Additivity):** Splitting a node of a protocol tree for `S × T` by
Alice or Bob preserves sub-additivity of `protoPhiSum` (`Definitions 4.3–4.4`). -/
theorem protoPhiSum_subadd_alice {A B O P Q : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (Λ : Finset (P × Q)) (R : BoolRect (A × P) (B × Q)) (f : A × P → Bool) :
    protoPhiSum S hS Λ R ≤
      protoPhiSum S hS Λ ⟨fun ap => R.A ap && !f ap, R.B⟩ +
      protoPhiSum S hS Λ ⟨fun ap => R.A ap && f ap, R.B⟩ := by
  dsimp only [protoPhiSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun pq _ => ?_
  simpa [rectSliceS] using
    rectLeafSize_subadd_alice S hS (rectSliceS R pq.1 pq.2) (fun a => f (a, pq.1))

/-- Bob-side node sub-additivity for `protoPhiSum` (`Fact 4.5`). -/
theorem protoPhiSum_subadd_bob {A B O P Q : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (Λ : Finset (P × Q)) (R : BoolRect (A × P) (B × Q)) (g : B × Q → Bool) :
    protoPhiSum S hS Λ R ≤
      protoPhiSum S hS Λ ⟨R.A, fun bq => R.B bq && !g bq⟩ +
      protoPhiSum S hS Λ ⟨R.A, fun bq => R.B bq && g bq⟩ := by
  dsimp only [protoPhiSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun pq _ => ?_
  simpa [rectSliceS] using
    rectLeafSize_subadd_bob S hS (rectSliceS R pq.1 pq.2) (fun b => g (b, pq.2))

/-- **Fact 4.6 (`[Wu23-E6]`):** For every monochromatic leaf rectangle `R` of a protocol solving
`S × T` and any `δ`-fooling set `Λ` for `T`, `φ(R) ≤ δ` (using `L(∅) = 0` on empty slices). -/
theorem protoPhi_leaf_le_delta {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q] [DecidableEq A] [DecidableEq B]
    (S : CommRel A B O) (hS : S.IsTotal) (T : CommRel P Q Z)
    {Λ : Finset (P × Q)} {δ : ℝ} (hfool : IsDeltaFoolingSet T Λ δ)
    {R : BoolRect (A × P) (B × Q)} {o : O} {z : Z}
    (hmono : RelIsMonochromatic R (prodRel S T) (o, z)) :
    protoPhi S hS Λ R ≤ δ := by
  classical
  obtain ⟨hΛne, hno_mono⟩ := hfool
  have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛne.card_pos
  have hpt : ∀ pq ∈ Λ,
      rectLeafSize S hS (rectSliceS R pq.1 pq.2) ≤
      if sliceNonempty R pq.1 pq.2 = true then 1 else 0 := by
    intro pq _
    by_cases hsn : sliceNonempty R pq.1 pq.2 = true
    · simp only [hsn, ↓reduceIte]
      exact rectLeafSize_le_one_of_mono S hS (prodRel_sliceS_monochromatic hmono pq.1 pq.2)
    · have hemp : ∀ a b, (rectSliceS R pq.1 pq.2).mem a b = false := by
        intro a b
        by_contra hnt
        have htr : (rectSliceS R pq.1 pq.2).mem a b = true := Bool.eq_true_of_not_eq_false hnt
        exact hsn ((decide_eq_true_eq).mpr ⟨a, b, htr⟩)
      simp only [hsn, Bool.false_eq_true, ↓reduceIte]
      rw [rectLeafSize_empty S hS hemp]
  have hsum_le : protoPhiSum S hS Λ R ≤
      (Λ.filter (fun pq => sliceNonempty R pq.1 pq.2)).card := by
    dsimp only [protoPhiSum]
    calc ∑ pq ∈ Λ, rectLeafSize S hS (rectSliceS R pq.1 pq.2)
        ≤ ∑ pq ∈ Λ, (if sliceNonempty R pq.1 pq.2 = true then 1 else 0) :=
          Finset.sum_le_sum hpt
      _ = (Λ.filter (fun pq => sliceNonempty R pq.1 pq.2)).card := by
          rw [← Finset.sum_filter]; simp
  let Λ' := Λ.filter (fun pq => sliceNonempty R pq.1 pq.2)
  have hΛ'_le : (Λ'.card : ℝ) ≤ δ * (Λ.card : ℝ) := by
    by_contra hgt
    have hgt' : δ < (Λ'.card : ℝ) / (Λ.card : ℝ) :=
      (lt_div_iff₀ hΛpos).mpr (lt_of_not_ge hgt)
    have hmono_T := (prodRel_proj_monochromatic hmono).2
    refine hno_mono Λ' (Finset.filter_subset _ _) hgt' (rectProjT R) z hmono_T ?_
    intro pq hpq
    exact (sliceNonempty_eq_true_iff_mem_projT R pq.1 pq.2).mp (Finset.mem_filter.mp hpq).2
  dsimp only [protoPhi]
  rw [div_le_iff₀ hΛpos]
  exact le_trans (by exact_mod_cast hsum_le) hΛ'_le

/-- Induction along any subtree of a protocol solving `S × T` on `R`:
`φ(R) ≤ π.leafCount · δ`. -/
theorem protoPhi_le_leafCount_mul_delta {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q] [DecidableEq A] [DecidableEq B]
    (S : CommRel A B O) (hS : S.IsTotal) (T : CommRel P Q Z)
    {Λ : Finset (P × Q)} {δ : ℝ} (hfool : IsDeltaFoolingSet T Λ δ) :
    ∀ (π : DetCommProtocol (A × P) (B × Q) (O × Z)) (R : BoolRect (A × P) (B × Q)),
      solvesRelOn π (prodRel S T) R →
      protoPhi S hS Λ R ≤ (π.leafCount : ℝ) * δ
  | .leaf (o, z), R, hsol => by
      dsimp only [DetCommProtocol.leafCount]
      rw [Nat.cast_one, one_mul]
      exact protoPhi_leaf_le_delta S hS T hfool (fun ap bq hm => hsol ap bq hm)
  | .alice f l r, R, hsol => by
      have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hfool.1.card_pos
      let R₀ : BoolRect (A × P) (B × Q) := ⟨fun ap => R.A ap && !f ap, R.B⟩
      let R₁ : BoolRect (A × P) (B × Q) := ⟨fun ap => R.A ap && f ap, R.B⟩
      have hl_sol : solvesRelOn l (prodRel S T) R₀ := by
        intro ap bq hm
        simp only [R₀, BoolRect.mem, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol ap bq ((Bool.and_eq_true _ _).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      have hr_sol : solvesRelOn r (prodRel S T) R₁ := by
        intro ap bq hm
        simp only [R₁, BoolRect.mem, Bool.and_eq_true] at hm
        have hs := hsol ap bq ((Bool.and_eq_true _ _).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      have ihL := protoPhi_le_leafCount_mul_delta S hS T hfool l R₀ hl_sol
      have ihR := protoPhi_le_leafCount_mul_delta S hS T hfool r R₁ hr_sol
      have hsub : protoPhi S hS Λ R ≤ protoPhi S hS Λ R₀ + protoPhi S hS Λ R₁ := by
        dsimp only [protoPhi]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast protoPhiSum_subadd_alice S hS Λ R f)
          (le_of_lt hΛpos)
      dsimp only [DetCommProtocol.leafCount]
      push_cast
      linarith
  | .bob g l r, R, hsol => by
      have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hfool.1.card_pos
      let R₀ : BoolRect (A × P) (B × Q) := ⟨R.A, fun bq => R.B bq && !g bq⟩
      let R₁ : BoolRect (A × P) (B × Q) := ⟨R.A, fun bq => R.B bq && g bq⟩
      have hl_sol : solvesRelOn l (prodRel S T) R₀ := by
        intro ap bq hm
        simp only [R₀, BoolRect.mem, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol ap bq ((Bool.and_eq_true _ _).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      have hr_sol : solvesRelOn r (prodRel S T) R₁ := by
        intro ap bq hm
        simp only [R₁, BoolRect.mem, Bool.and_eq_true] at hm
        have hs := hsol ap bq ((Bool.and_eq_true _ _).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      have ihL := protoPhi_le_leafCount_mul_delta S hS T hfool l R₀ hl_sol
      have ihR := protoPhi_le_leafCount_mul_delta S hS T hfool r R₁ hr_sol
      have hsub : protoPhi S hS Λ R ≤ protoPhi S hS Λ R₀ + protoPhi S hS Λ R₁ := by
        dsimp only [protoPhi]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast protoPhiSum_subadd_bob S hS Λ R g)
          (le_of_lt hΛpos)
      dsimp only [DetCommProtocol.leafCount]
      push_cast
      linarith

/-- **Theorem 4.2 (`δ`-Fooling Protocol-Size Direct Sum, Repaired `[Wu23-E2, E3, E6]`):**
If `Λ ⊆ P × Q` is a `δ`-fooling set for `T` (`0 < δ`) and `A, B` are nonempty, then
`L(S × T) ≥ L(S) / δ`. -/
theorem leafSize_direct_sum_of_deltaFoolingSet {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B)
    {Λ : Finset (P × Q)} {δ : ℝ} (hfool : IsDeltaFoolingSet T Λ δ) (hδ : 0 < δ) :
    (leafSizeProblem S hS : ℝ) / δ ≤
      (leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
  obtain ⟨a₀⟩ := hA; obtain ⟨b₀⟩ := hB
  obtain ⟨⟨p₀, q₀⟩, _⟩ := hfool.1
  have hne : ∃ ap : A × P, ∃ bq : B × Q,
      (⟨fun _ => true, fun _ => true⟩ : BoolRect (A × P) (B × Q)).mem ap bq = true :=
    ⟨(a₀, p₀), (b₀, q₀), rfl⟩
  obtain ⟨π, hlen, hsol⟩ := rectLeafSize_spec (prodRel S T) (prodRel_isTotal hS hT) hne
  have hphi := protoPhi_le_leafCount_mul_delta S hS T hfool π ⟨fun _ => true, fun _ => true⟩ hsol
  rw [protoPhi_root S hS hfool.1] at hphi
  have hdiv := (div_le_iff₀ hδ).mpr hphi
  exact le_trans hdiv (by exact_mod_cast hlen)

/-- Project a protocol on `(A × P) × (B × Q)` to `A × B` by fixing `(p₀, q₀) ∈ P × Q`. -/
def restrictProtoS {A B O P Q Z : Type} (p₀ : P) (q₀ : Q) :
    DetCommProtocol (A × P) (B × Q) (O × Z) → DetCommProtocol A B O
  | .leaf oz => .leaf oz.1
  | .alice f l r => .alice (fun a => f (a, p₀)) (restrictProtoS p₀ q₀ l) (restrictProtoS p₀ q₀ r)
  | .bob g l r => .bob (fun b => g (b, q₀)) (restrictProtoS p₀ q₀ l) (restrictProtoS p₀ q₀ r)

/-- `restrictProtoS` preserves leaf count and projects evaluation to the first coordinate. -/
theorem restrictProtoS_spec {A B O P Q Z : Type} (p₀ : P) (q₀ : Q) :
    ∀ (π : DetCommProtocol (A × P) (B × Q) (O × Z)),
      (restrictProtoS p₀ q₀ π).leafCount = π.leafCount ∧
      ∀ a b, (restrictProtoS p₀ q₀ π).eval a b = (π.eval (a, p₀) (b, q₀)).1
  | .leaf _ => ⟨rfl, fun _ _ => rfl⟩
  | .alice f l r => by
      obtain ⟨hlc, hevl⟩ := restrictProtoS_spec p₀ q₀ l
      obtain ⟨hrc, hevr⟩ := restrictProtoS_spec p₀ q₀ r
      refine ⟨?_, fun a b => ?_⟩
      · dsimp only [restrictProtoS, DetCommProtocol.leafCount]; omega
      · dsimp only [restrictProtoS, DetCommProtocol.eval]
        by_cases hfa : f (a, p₀) = true
        · simp only [hfa, ↓reduceIte, hevr]
        · simp only [hfa, Bool.false_eq_true, ↓reduceIte, hevl]
  | .bob g l r => by
      obtain ⟨hlc, hevl⟩ := restrictProtoS_spec p₀ q₀ l
      obtain ⟨hrc, hevr⟩ := restrictProtoS_spec p₀ q₀ r
      refine ⟨?_, fun a b => ?_⟩
      · dsimp only [restrictProtoS, DetCommProtocol.leafCount]; omega
      · dsimp only [restrictProtoS, DetCommProtocol.eval]
        by_cases hgb : g (b, q₀) = true
        · simp only [hgb, ↓reduceIte, hevr]
        · simp only [hgb, Bool.false_eq_true, ↓reduceIte, hevl]

/-- `[Wu23-E6]` Boundary direct sum for `L` when `1 ≤ δ`: whenever `A, B, P, Q` are nonempty,
`L(S) ≤ L(S × T)` and hence `L(S) / δ ≤ L(S × T)` for every `δ ≥ 1`. -/
theorem leafSize_direct_sum_one_le_delta {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) (hP : Nonempty P) (hQ : Nonempty Q) :
    leafSizeProblem S hS ≤ leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) ∧
    ∀ δ : ℝ, 1 ≤ δ →
      (leafSizeProblem S hS : ℝ) / δ ≤
        (leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
  obtain ⟨a₀⟩ := hA; obtain ⟨b₀⟩ := hB; obtain ⟨p₀⟩ := hP; obtain ⟨q₀⟩ := hQ
  have hne : ∃ ap : A × P, ∃ bq : B × Q,
      (⟨fun _ => true, fun _ => true⟩ : BoolRect (A × P) (B × Q)).mem ap bq = true :=
    ⟨(a₀, p₀), (b₀, q₀), rfl⟩
  obtain ⟨π, hlen, hsol⟩ := rectLeafSize_spec (prodRel S T) (prodRel_isTotal hS hT) hne
  obtain ⟨hlc, hev⟩ := restrictProtoS_spec p₀ q₀ π
  have hsolS : solvesRelOn (restrictProtoS p₀ q₀ π) S ⟨fun _ => true, fun _ => true⟩ := by
    intro a b _
    rw [hev a b]
    exact (hsol (a, p₀) (b, q₀) rfl).1
  have hle : leafSizeProblem S hS ≤ leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) := by
    have h1 := rectLeafSize_le_of_solves hS (restrictProtoS p₀ q₀ π) hsolS
    dsimp only [leafSizeProblem]
    omega
  refine ⟨hle, fun δ hδ => ?_⟩
  have hdiv := div_le_self (Nat.cast_nonneg (leafSizeProblem S hS)) hδ
  exact le_trans hdiv (by exact_mod_cast hle)

/-- **Theorem 4.2 (Exact `Nat.clog 2` Protocol-Size Direct Sum, `[Wu23-E2]`):**
`L(S) · Cov(T) ≤ 16 · Nat.clog 2 (|P| · |Q|) · L(S × T)` whenever `A, B` are nonempty and
`2 ≤ |P| · |Q|`. -/
theorem leafSize_direct_sum_clog {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B)
    (hPQ : 2 ≤ Fintype.card P * Fintype.card Q) :
    leafSizeProblem S hS * covProblem T hT ≤
      16 * Nat.clog 2 (Fintype.card P * Fintype.card Q) *
        leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) := by
  let c := Nat.clog 2 (Fintype.card P * Fintype.card Q)
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hcz : c = 0 := by omega
    have hle : Fintype.card P * Fintype.card Q ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) _
    rw [hcz, Nat.pow_zero] at hle
    omega
  have hPQne : (Finset.univ : Finset (P × Q)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_prod]
    omega
  have hcovT_pos : 0 < covProblem T hT := covNum_pos T hT hPQne
  obtain ⟨Λ, _, _, hfool⟩ := fortification_of_cover_number_clog T hT hPQ
  have hδ : 0 < (16 * (c : ℝ)) / (covProblem T hT : ℝ) := by positivity
  have hreal := leafSize_direct_sum_of_deltaFoolingSet S hS T hT hA hB hfool hδ
  have hcovT_posR : (0 : ℝ) < (covProblem T hT : ℝ) := Nat.cast_pos.mpr hcovT_pos
  have hcposR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
  have heq : (leafSizeProblem S hS : ℝ) / ((16 * (c : ℝ)) / (covProblem T hT : ℝ)) =
      ((leafSizeProblem S hS : ℝ) * (covProblem T hT : ℝ)) / (16 * (c : ℝ)) := by
    field_simp [ne_of_gt hcovT_posR, ne_of_gt hcposR]
  rw [heq, div_le_iff₀ (by positivity)] at hreal
  have hcast : ((leafSizeProblem S hS * covProblem T hT : Nat) : ℝ) ≤
      ((16 * c * leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) : Nat) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/-- **Theorem 4.2 / Theorem 1.7 (Logarithmic Protocol-Size Direct Sum, `[Wu23-E2]`):**
`log₂ L(S × T) ≥ log₂ L(S) + log₂ Cov(T) - log₂ log₂(|P| · |Q|) - 4` for nonempty `A, B` and
`2 ≤ |P| · |Q|`. -/
theorem leafSize_direct_sum_log {A B O P Q Z : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (S : CommRel A B O) (hS : S.IsTotal)
    (T : CommRel P Q Z) (hT : T.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B)
    (hPQ : 2 ≤ Fintype.card P * Fintype.card Q) :
    Real.logb 2 (leafSizeProblem S hS : ℝ) + Real.logb 2 (covProblem T hT : ℝ) -
      Real.logb 2 (Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ)) - 4 ≤
      Real.logb 2 (leafSizeProblem (prodRel S T) (prodRel_isTotal hS hT) : ℝ) := by
  have hPQne : (Finset.univ : Finset (P × Q)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_prod]
    omega
  have hLS_pos : (0 : ℝ) < (leafSizeProblem S hS : ℝ) :=
    Nat.cast_pos.mpr (leafSizeProblem_pos S hS hA hB)
  have hcovT_pos : (0 : ℝ) < (covProblem T hT : ℝ) := Nat.cast_pos.mpr (covNum_pos T hT hPQne)
  have hPQR2 : (2 : ℝ) ≤ ((Fintype.card P * Fintype.card Q : Nat) : ℝ) := by exact_mod_cast hPQ
  have hlogPQ_ge1 : 1 ≤ Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPQR2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hlogPQ_pos : 0 < Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ) := by linarith
  obtain ⟨Λ, _, _, hfool⟩ := fortification_of_cover_number_real T hT hPQ
  let logPQ := Real.logb 2 ((Fintype.card P * Fintype.card Q : Nat) : ℝ)
  have hδ : 0 < (16 * logPQ) / (covProblem T hT : ℝ) := by positivity
  have hreal := leafSize_direct_sum_of_deltaFoolingSet S hS T hT hA hB hfool hδ
  have hlog_mono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (div_pos hLS_pos hδ) hreal
  have heq : (leafSizeProblem S hS : ℝ) / ((16 * logPQ) / (covProblem T hT : ℝ)) =
      ((leafSizeProblem S hS : ℝ) * (covProblem T hT : ℝ)) / (16 * logPQ) := by
    field_simp [ne_of_gt hcovT_pos, ne_of_gt hlogPQ_pos]
  rw [heq, Real.logb_div (ne_of_gt (mul_pos hLS_pos hcovT_pos)) (by positivity),
    Real.logb_mul (ne_of_gt hLS_pos) (ne_of_gt hcovT_pos),
    Real.logb_mul (by norm_num) (ne_of_gt hlogPQ_pos)] at hlog_mono
  have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : Nat) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog16] at hlog_mono
  linarith

/-- Negative control (`[Wu23-E3]`): taking union `(R ∪ ((A × {p}) × (B × {q})))|_S` instead of
intersection yields the entire domain `A × B`, giving `L = L(S)` at every leaf rather than
`0` or `1` and refuting the paper's `∪` typo. -/
theorem union_vs_inter_slice_counterexample {A B P Q : Type}
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (R : BoolRect (A × P) (B × Q)) (p : P) (q : Q) (a : A) (b : B) :
    (rectProjS ⟨fun ap => R.A ap || decide (ap.2 = p),
      fun bq => R.B bq || decide (bq.2 = q)⟩).mem a b = true := by
  simp only [rectProjS, BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨p, by simp⟩, ⟨q, by simp⟩⟩

end ProtocolSizeDirectSum

/-! ## Section 3: Spira Balancing (`Fact 2.6`) & Aho–Ullman–Yannakakis (`Fact 2.7`) -/

section SpiraAndAUY

private theorem exists_proto_cost {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {S : CommRel A B O} (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) :
    ∃ c, ∃ π : DetCommProtocol A B O, π.ccCost ≤ c ∧ π.SolvesRel S := by
  obtain ⟨π, hπ⟩ := exists_detComm_solvesRel hS hA hB
  exact ⟨π.ccCost, π, le_rfl, hπ⟩

/-- Minimum deterministic communication complexity `C(S)` of total relation `S` on nonempty
`A × B`. -/
noncomputable def commComplexity {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) : Nat := by
  classical
  exact Nat.find (exists_proto_cost hS hA hB)

/-- Every protocol solving `S` upper-bounds `commComplexity S`. -/
theorem commComplexity_le_of_solves {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {S : CommRel A B O} (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) (π : DetCommProtocol A B O) (hsol : π.SolvesRel S) :
    commComplexity S hS hA hB ≤ π.ccCost := by
  classical
  exact Nat.find_min' (exists_proto_cost hS hA hB) ⟨π, le_rfl, hsol⟩

/-- An optimal deterministic protocol achieving `commComplexity S` always exists. -/
theorem commComplexity_spec {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) :
    ∃ π : DetCommProtocol A B O, π.ccCost ≤ commComplexity S hS hA hB ∧ π.SolvesRel S := by
  classical
  exact Nat.find_spec (exists_proto_cost hS hA hB)

/-- Equivalence between `commComplexity (fnRel F) ≤ c` and `HasCCCost F c`. -/
theorem commComplexity_fnRel_le_iff_hasCCCost {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (F : A → B → O) (hA : Nonempty A) (hB : Nonempty B)
    (c : Nat) :
    commComplexity (fnRel F) (fnRel_isTotal F) hA hB ≤ c ↔ HasCCCost F c := by
  constructor
  · intro hc
    obtain ⟨π, hcost, hsol⟩ := commComplexity_spec (fnRel F) (fnRel_isTotal F) hA hB
    refine ⟨π, le_trans hcost hc, fun a b => (hsol a b).symm⟩
  · rintro ⟨π, hcost, hcomp⟩
    exact le_trans (commComplexity_le_of_solves (fnRel_isTotal F) hA hB π fun a b =>
      (hcomp a b).symm) hcost

/-- Extract an arbitrary leaf value from a `DetCommProtocol`. -/
def protoSampleOut {X Y O : Type} : DetCommProtocol X Y O → O
  | .leaf o => o
  | .alice _ l _ => protoSampleOut l
  | .bob _ l _ => protoSampleOut l

/-- Packaged heavy-node decomposition of a `DetCommProtocol` with `N < 2 · π.leafCount`:
identifies an internal node `u` reachable on rectangle `A_u × B_u` whose two children have
`≤ N / 2` leaves while `u` has `> N / 2` leaves, together with the residual tree `rest`
obtained by replacing `u` with a dummy leaf. -/
private structure HeavySplit (X Y O : Type) (π : DetCommProtocol X Y O) (N : Nat) where
  A_u : X → Bool
  B_u : Y → Bool
  rest : DetCommProtocol X Y O
  isAlice : Bool
  fA : X → Bool
  gB : Y → Bool
  subL : DetCommProtocol X Y O
  subR : DetCommProtocol X Y O
  eval_inside : ∀ x y, A_u x = true → B_u y = true →
    π.eval x y =
      (if isAlice then DetCommProtocol.alice fA subL subR
       else DetCommProtocol.bob gB subL subR).eval x y
  eval_outside : ∀ x y, ¬ (A_u x = true ∧ B_u y = true) → rest.eval x y = π.eval x y
  subL_bound : 2 * subL.leafCount ≤ N
  subR_bound : 2 * subR.leafCount ≤ N
  u_heavy : N < 2 * (subL.leafCount + subR.leafCount)
  leaf_eq : rest.leafCount + (subL.leafCount + subR.leafCount) = π.leafCount + 1

private def findHeavySplit {X Y O : Type} (N : Nat) (hN : 2 ≤ N) :
    ∀ (π : DetCommProtocol X Y O), N < 2 * π.leafCount → HeavySplit X Y O π N
  | .leaf _, hlt => by
      dsimp only [DetCommProtocol.leafCount] at hlt
      omega
  | .alice f l r, hlt =>
      if hl : N < 2 * l.leafCount then
        let s := findHeavySplit N hN l hl
        { A_u := fun x => !f x && s.A_u x
          B_u := s.B_u
          rest := .alice f s.rest r
          isAlice := s.isAlice
          fA := s.fA
          gB := s.gB
          subL := s.subL
          subR := s.subR
          eval_inside := fun x y hAx hBy => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAx
            dsimp only [DetCommProtocol.eval]
            rw [hAx.1]
            exact s.eval_inside x y hAx.2 hBy
          eval_outside := fun x y hnot => by
            dsimp only [DetCommProtocol.eval]
            cases hfx : f x with
            | true => rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply s.eval_outside x y
                intro ⟨hA, hB⟩
                exact hnot ⟨by simp [hfx, hA], hB⟩
          subL_bound := s.subL_bound
          subR_bound := s.subR_bound
          u_heavy := s.u_heavy
          leaf_eq := by
            dsimp only [DetCommProtocol.leafCount]
            have := s.leaf_eq
            omega }
      else if hr : N < 2 * r.leafCount then
        let s := findHeavySplit N hN r hr
        { A_u := fun x => f x && s.A_u x
          B_u := s.B_u
          rest := .alice f l s.rest
          isAlice := s.isAlice
          fA := s.fA
          gB := s.gB
          subL := s.subL
          subR := s.subR
          eval_inside := fun x y hAx hBy => by
            simp only [Bool.and_eq_true] at hAx
            dsimp only [DetCommProtocol.eval]
            rw [hAx.1]
            exact s.eval_inside x y hAx.2 hBy
          eval_outside := fun x y hnot => by
            dsimp only [DetCommProtocol.eval]
            cases hfx : f x with
            | false => rfl
            | true =>
                simp only [↓reduceIte]
                apply s.eval_outside x y
                intro ⟨hA, hB⟩
                exact hnot ⟨by simp [hfx, hA], hB⟩
          subL_bound := s.subL_bound
          subR_bound := s.subR_bound
          u_heavy := s.u_heavy
          leaf_eq := by
            dsimp only [DetCommProtocol.leafCount]
            have := s.leaf_eq
            omega }
      else
        { A_u := fun _ => true
          B_u := fun _ => true
          rest := .leaf (protoSampleOut l)
          isAlice := true
          fA := f
          gB := fun _ => false
          subL := l
          subR := r
          eval_inside := fun _ _ _ _ => rfl
          eval_outside := fun _ _ hnot => absurd ⟨rfl, rfl⟩ hnot
          subL_bound := Nat.le_of_not_lt hl
          subR_bound := Nat.le_of_not_lt hr
          u_heavy := hlt
          leaf_eq := by
            dsimp only [DetCommProtocol.leafCount]
            omega }
  | .bob g l r, hlt =>
      if hl : N < 2 * l.leafCount then
        let s := findHeavySplit N hN l hl
        { A_u := s.A_u
          B_u := fun y => !g y && s.B_u y
          rest := .bob g s.rest r
          isAlice := s.isAlice
          fA := s.fA
          gB := s.gB
          subL := s.subL
          subR := s.subR
          eval_inside := fun x y hAx hBy => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBy
            dsimp only [DetCommProtocol.eval]
            rw [hBy.1]
            exact s.eval_inside x y hAx hBy.2
          eval_outside := fun x y hnot => by
            dsimp only [DetCommProtocol.eval]
            cases hgy : g y with
            | true => rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply s.eval_outside x y
                intro ⟨hA, hB⟩
                exact hnot ⟨hA, by simp [hgy, hB]⟩
          subL_bound := s.subL_bound
          subR_bound := s.subR_bound
          u_heavy := s.u_heavy
          leaf_eq := by
            dsimp only [DetCommProtocol.leafCount]
            have := s.leaf_eq
            omega }
      else if hr : N < 2 * r.leafCount then
        let s := findHeavySplit N hN r hr
        { A_u := s.A_u
          B_u := fun y => g y && s.B_u y
          rest := .bob g l s.rest
          isAlice := s.isAlice
          fA := s.fA
          gB := s.gB
          subL := s.subL
          subR := s.subR
          eval_inside := fun x y hAx hBy => by
            simp only [Bool.and_eq_true] at hBy
            dsimp only [DetCommProtocol.eval]
            rw [hBy.1]
            exact s.eval_inside x y hAx hBy.2
          eval_outside := fun x y hnot => by
            dsimp only [DetCommProtocol.eval]
            cases hgy : g y with
            | false => rfl
            | true =>
                simp only [↓reduceIte]
                apply s.eval_outside x y
                intro ⟨hA, hB⟩
                exact hnot ⟨hA, by simp [hgy, hB]⟩
          subL_bound := s.subL_bound
          subR_bound := s.subR_bound
          u_heavy := s.u_heavy
          leaf_eq := by
            dsimp only [DetCommProtocol.leafCount]
            have := s.leaf_eq
            omega }
      else
        { A_u := fun _ => true
          B_u := fun _ => true
          rest := .leaf (protoSampleOut l)
          isAlice := false
          fA := fun _ => false
          gB := g
          subL := l
          subR := r
          eval_inside := fun _ _ _ _ => rfl
          eval_outside := fun _ _ hnot => absurd ⟨rfl, rfl⟩ hnot
          subL_bound := Nat.le_of_not_lt hl
          subR_bound := Nat.le_of_not_lt hr
          u_heavy := hlt
          leaf_eq := by
            dsimp only [DetCommProtocol.leafCount]
            omega }

private def spiraBalanceAux {X Y O : Type} :
    ∀ (k : Nat) (π : DetCommProtocol X Y O), π.leafCount ≤ 2 ^ k → DetCommProtocol X Y O
  | 0, .leaf o, _ => .leaf o
  | 0, .alice _ l r, h => by
      have hl := l.leafCount_pos; have hr := r.leafCount_pos
      dsimp only [DetCommProtocol.leafCount] at h
      omega
  | 0, .bob _ l r, h => by
      have hl := l.leafCount_pos; have hr := r.leafCount_pos
      dsimp only [DetCommProtocol.leafCount] at h
      omega
  | k + 1, π, hk =>
      if hsmall : π.leafCount ≤ 2 ^ k then
        spiraBalanceAux k π hsmall
      else
        let s := findHeavySplit π.leafCount (by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega) π (by omega)
        have hl_le : s.subL.leafCount ≤ 2 ^ k := by
          have := s.subL_bound
          rw [Nat.pow_succ, Nat.mul_two] at hk
          omega
        have hr_le : s.subR.leafCount ≤ 2 ^ k := by
          have := s.subR_bound
          rw [Nat.pow_succ, Nat.mul_two] at hk
          omega
        have hrest_le : s.rest.leafCount ≤ 2 ^ k := by
          have h1 := s.leaf_eq
          have h2 := s.u_heavy
          rw [Nat.pow_succ, Nat.mul_two] at hk
          omega
        let bL := spiraBalanceAux k s.subL hl_le
        let bR := spiraBalanceAux k s.subR hr_le
        let bRest := spiraBalanceAux k s.rest hrest_le
        let mid := if s.isAlice then DetCommProtocol.alice s.fA bL bR
          else DetCommProtocol.bob s.gB bL bR
        .alice s.A_u bRest (.bob s.B_u bRest mid)

private theorem spiraBalanceAux_spec {X Y O : Type} :
    ∀ (k : Nat) (π : DetCommProtocol X Y O) (hk : π.leafCount ≤ 2 ^ k),
      (spiraBalanceAux k π hk).ccCost ≤ 3 * k ∧
      ∀ x y, (spiraBalanceAux k π hk).eval x y = π.eval x y
  | 0, .leaf o, _ => ⟨le_rfl, fun _ _ => rfl⟩
  | 0, .alice _ l r, h => by
      have hl := l.leafCount_pos; have hr := r.leafCount_pos
      dsimp only [DetCommProtocol.leafCount] at h
      omega
  | 0, .bob _ l r, h => by
      have hl := l.leafCount_pos; have hr := r.leafCount_pos
      dsimp only [DetCommProtocol.leafCount] at h
      omega
  | k + 1, π, hk => by
      dsimp only [spiraBalanceAux]
      by_cases hsmall : π.leafCount ≤ 2 ^ k
      · simp only [hsmall, ↓reduceDIte]
        obtain ⟨hc, hev⟩ := spiraBalanceAux_spec k π hsmall
        exact ⟨by omega, hev⟩
      · simp only [hsmall, ↓reduceDIte]
        have hN2 : 2 ≤ π.leafCount := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        let s := findHeavySplit π.leafCount hN2 π (by omega)
        have hl_le : s.subL.leafCount ≤ 2 ^ k := by
          have := s.subL_bound
          rw [Nat.pow_succ, Nat.mul_two] at hk
          omega
        have hr_le : s.subR.leafCount ≤ 2 ^ k := by
          have := s.subR_bound
          rw [Nat.pow_succ, Nat.mul_two] at hk
          omega
        have hrest_le : s.rest.leafCount ≤ 2 ^ k := by
          have h1 := s.leaf_eq
          have h2 := s.u_heavy
          rw [Nat.pow_succ, Nat.mul_two] at hk
          omega
        obtain ⟨hcL, hevL⟩ := spiraBalanceAux_spec k s.subL hl_le
        obtain ⟨hcR, hevR⟩ := spiraBalanceAux_spec k s.subR hr_le
        obtain ⟨hcRest, hevRest⟩ := spiraBalanceAux_spec k s.rest hrest_le
        refine ⟨?_, fun x y => ?_⟩
        · change (DetCommProtocol.alice s.A_u (spiraBalanceAux k s.rest hrest_le)
            (DetCommProtocol.bob s.B_u (spiraBalanceAux k s.rest hrest_le)
              (if s.isAlice then DetCommProtocol.alice s.fA
                (spiraBalanceAux k s.subL hl_le) (spiraBalanceAux k s.subR hr_le)
               else DetCommProtocol.bob s.gB
                (spiraBalanceAux k s.subL hl_le) (spiraBalanceAux k s.subR hr_le)))).ccCost ≤
            3 * (k + 1)
          cases hia : s.isAlice
          · simp only [Bool.false_eq_true, ↓reduceIte, DetCommProtocol.ccCost]; omega
          · simp only [↓reduceIte, DetCommProtocol.ccCost]; omega
        · change (DetCommProtocol.alice s.A_u (spiraBalanceAux k s.rest hrest_le)
            (DetCommProtocol.bob s.B_u (spiraBalanceAux k s.rest hrest_le)
              (if s.isAlice then DetCommProtocol.alice s.fA
                (spiraBalanceAux k s.subL hl_le) (spiraBalanceAux k s.subR hr_le)
               else DetCommProtocol.bob s.gB
                (spiraBalanceAux k s.subL hl_le) (spiraBalanceAux k s.subR hr_le)))).eval x y =
            π.eval x y
          dsimp only [DetCommProtocol.eval]
          cases hAx : s.A_u x with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hevRest]
              exact s.eval_outside x y fun ⟨hA, _⟩ => by rw [hA] at hAx; cases hAx
          | true =>
              simp only [↓reduceIte]
              cases hBy : s.B_u y with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hevRest]
                  exact s.eval_outside x y fun ⟨_, hB⟩ => by rw [hB] at hBy; cases hBy
              | true =>
                  simp only [↓reduceIte]
                  rw [s.eval_inside x y hAx hBy]
                  cases hia : s.isAlice with
                  | true =>
                      simp only [↓reduceIte, DetCommProtocol.eval]
                      cases hfx : s.fA x with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, hevL]
                      | true => simp only [↓reduceIte, hevR]
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, DetCommProtocol.eval]
                      cases hgy : s.gB y with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, hevL]
                      | true => simp only [↓reduceIte, hevR]

/-- **Spira Balancing on `DetCommProtocol` (`Fact 2.6`):** Every deterministic protocol `π`
can be rebalanced into a semantically identical protocol `π'` with communication cost
`π'.ccCost ≤ 3 · Nat.clog 2 π.leafCount`. -/
def spiraBalance {X Y O : Type} (π : DetCommProtocol X Y O) : DetCommProtocol X Y O :=
  spiraBalanceAux (Nat.clog 2 π.leafCount) π (Nat.le_pow_clog (by decide) π.leafCount)

/-- Correctness and `3 · Nat.clog 2 π.leafCount` cost bound for `spiraBalance`. -/
theorem spira_balance_protocol {X Y O : Type} (π : DetCommProtocol X Y O) :
    (spiraBalance π).ccCost ≤ 3 * Nat.clog 2 π.leafCount ∧
    ∀ x y, (spiraBalance π).eval x y = π.eval x y :=
  spiraBalanceAux_spec (Nat.clog 2 π.leafCount) π (Nat.le_pow_clog (by decide) π.leafCount)

/-- **Fact 2.6 (`C(S) = Θ(log₂ L(S))`):** For every total relation `S` on nonempty `A × B`,
`log₂ L(S) ≤ C(S) ≤ 3 · Nat.clog 2 L(S) ≤ 4 · Nat.clog 2 L(S)` (and `C(S) ≤ 6 · log₂ L(S)`
whenever `2 ≤ L(S)`). -/
theorem fact_2_6_commComplexity_vs_leafSize {A B O : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : CommRel A B O) (hS : S.IsTotal)
    (hA : Nonempty A) (hB : Nonempty B) :
    leafSizeProblem S hS ≤ 2 ^ commComplexity S hS hA hB ∧
    Real.logb 2 (leafSizeProblem S hS : ℝ) ≤ (commComplexity S hS hA hB : ℝ) ∧
    commComplexity S hS hA hB ≤ 3 * Nat.clog 2 (leafSizeProblem S hS) ∧
    commComplexity S hS hA hB ≤ 4 * Nat.clog 2 (leafSizeProblem S hS) ∧
    (2 ≤ leafSizeProblem S hS →
      (commComplexity S hS hA hB : ℝ) ≤ 6 * Real.logb 2 (leafSizeProblem S hS : ℝ)) := by
  obtain ⟨πC, hcC, hsC⟩ := commComplexity_spec S hS hA hB
  have hleaf_le : leafSizeProblem S hS ≤ 2 ^ commComplexity S hS hA hB := by
    have h1 : leafSizeProblem S hS ≤ πC.leafCount :=
      rectLeafSize_le_of_solves hS πC fun a b _ => hsC a b
    have h2 : πC.leafCount ≤ 2 ^ πC.ccCost := πC.leafCount_le_two_pow_ccCost
    have h3 : 2 ^ πC.ccCost ≤ 2 ^ commComplexity S hS hA hB :=
      Nat.pow_le_pow_right (by decide) hcC
    exact le_trans h1 (le_trans h2 h3)
  have hLS_pos : (0 : ℝ) < (leafSizeProblem S hS : ℝ) :=
    Nat.cast_pos.mpr (leafSizeProblem_pos S hS hA hB)
  have hlog_le : Real.logb 2 (leafSizeProblem S hS : ℝ) ≤ (commComplexity S hS hA hB : ℝ) := by
    have hpowR : (leafSizeProblem S hS : ℝ) ≤ (2 : ℝ) ^ (commComplexity S hS hA hB : Nat) := by
      exact_mod_cast hleaf_le
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hLS_pos hpowR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  let a₀ : A := Classical.choice hA
  let b₀ : B := Classical.choice hB
  obtain ⟨πL, hlL, hsL⟩ :=
    rectLeafSize_spec S hS (R := ⟨fun _ => true, fun _ => true⟩) ⟨a₀, b₀, rfl⟩
  obtain ⟨hbal_cost, hbal_eval⟩ := spira_balance_protocol πL
  have hbal_sol : (spiraBalance πL).SolvesRel S := fun a b => by
    rw [hbal_eval a b]; exact hsL a b rfl
  have hC_le_3 : commComplexity S hS hA hB ≤ 3 * Nat.clog 2 (leafSizeProblem S hS) := by
    have hc1 := commComplexity_le_of_solves hS hA hB (spiraBalance πL) hbal_sol
    have hclog_mono : Nat.clog 2 πL.leafCount ≤ Nat.clog 2 (leafSizeProblem S hS) :=
      Nat.clog_mono_right 2 hlL
    omega
  refine ⟨hleaf_le, hlog_le, hC_le_3, by omega, fun h2 => ?_⟩
  have hc1 : 1 ≤ Nat.clog 2 (leafSizeProblem S hS) := by
    by_contra h0
    have hcz : Nat.clog 2 (leafSizeProblem S hS) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (leafSizeProblem S hS)
    rw [hcz, Nat.pow_zero] at hle
    omega
  have hpow_lt : 2 ^ (Nat.clog 2 (leafSizeProblem S hS) - 1) < leafSizeProblem S hS := by
    by_contra hge
    have hle : leafSizeProblem S hS ≤ 2 ^ (Nat.clog 2 (leafSizeProblem S hS) - 1) := by omega
    have hc_le : Nat.clog 2 (leafSizeProblem S hS) ≤ Nat.clog 2 (leafSizeProblem S hS) - 1 :=
      Nat.clog_le_of_le_pow hle
    omega
  have hclog_sub_lt : ((Nat.clog 2 (leafSizeProblem S hS) : ℝ) - 1) <
      Real.logb 2 (leafSizeProblem S hS : ℝ) := by
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 (leafSizeProblem S hS) - 1 : Nat) <
        (leafSizeProblem S hS : ℝ) := by
      exact_mod_cast hpow_lt
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 (leafSizeProblem S hS) - 1 : Nat) := by positivity
    have hl := Real.logb_lt_logb (b := 2) (by norm_num) h2pos hpowR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hc1, Nat.cast_one] at hl
    exact hl
  have hlog_ge1 : 1 ≤ Real.logb 2 (leafSizeProblem S hS : ℝ) := by
    have h2R : (2 : ℝ) ≤ (leafSizeProblem S hS : ℝ) := by exact_mod_cast h2
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2R
    rwa [Real.logb_self_eq_one (by norm_num)] at hl
  have hclog_le_2log : (Nat.clog 2 (leafSizeProblem S hS) : ℝ) ≤
      2 * Real.logb 2 (leafSizeProblem S hS : ℝ) := by linarith
  have hCR : (commComplexity S hS hA hB : ℝ) ≤ 3 * (Nat.clog 2 (leafSizeProblem S hS) : ℝ) := by
    exact_mod_cast hC_le_3
  linarith

/-- **Fact 2.7 (`aho_ullman_yannakakis_collapse` Bridge):** For every Boolean function
`F : A → B → Bool` on nonempty finite `A × B`, setting `k := Nat.clog 2 Cov(F)` gives
`C(F) ≤ (k + 1) · (k + 2)` and hence `√(log₂ L(F)) ≤ √(C(F)) ≤ log₂ Cov(F) + 3`. -/
theorem fact_2_7_auy_cov_lower_bound {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (F : A → B → Bool) (hA : Nonempty A) (hB : Nonempty B) :
    let cov := covProblem (fnRel F) (fnRel_isTotal F)
    let k := Nat.clog 2 cov
    commComplexity (fnRel F) (fnRel_isTotal F) hA hB ≤ (k + 1) * (k + 2) ∧
    Real.sqrt (commComplexity (fnRel F) (fnRel_isTotal F) hA hB : ℝ) ≤
      Real.logb 2 (cov : ℝ) + 3 ∧
    Real.sqrt (Real.logb 2 (leafSizeProblem (fnRel F) (fnRel_isTotal F) : ℝ)) - 3 ≤
      Real.logb 2 (cov : ℝ) := by
  intro cov k
  obtain ⟨hn1, hn0⟩ := covProblem_to_hasN1_hasN0 F
  have hcc : HasCCCost F ((k + 1) * (k + 2)) := aho_ullman_yannakakis_collapse hn1 hn0
  have hC_le : commComplexity (fnRel F) (fnRel_isTotal F) hA hB ≤ (k + 1) * (k + 2) :=
    (commComplexity_fnRel_le_iff_hasCCCost F hA hB ((k + 1) * (k + 2))).mpr hcc
  have hC_sq : (commComplexity (fnRel F) (fnRel_isTotal F) hA hB : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
    have hnat : commComplexity (fnRel F) (fnRel_isTotal F) hA hB ≤ (k + 2) ^ 2 := by
      have : (k + 1) * (k + 2) ≤ (k + 2) * (k + 2) := Nat.mul_le_mul_right _ (by omega)
      rw [← sq] at this
      exact le_trans hC_le this
    exact_mod_cast hnat
  have hsqrtC : Real.sqrt (commComplexity (fnRel F) (fnRel_isTotal F) hA hB : ℝ) ≤
      (k : ℝ) + 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hC_sq⟩
  have hABne : (Finset.univ : Finset (A × B)).Nonempty := by
    obtain ⟨a₀⟩ := hA; obtain ⟨b₀⟩ := hB; exact ⟨(a₀, b₀), Finset.mem_univ _⟩
  have hcov_pos : 1 ≤ cov := covNum_pos (fnRel F) (fnRel_isTotal F) hABne
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 (cov : ℝ) + 1 := by
    by_cases hk0 : k = 0
    · have hkR : (k : ℝ) = 0 := by exact_mod_cast hk0
      have hlog_nn : 0 ≤ Real.logb 2 (cov : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hcov_pos)
      linarith
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpow_lt : 2 ^ (k - 1) < cov := by
        by_contra hge
        have hle : cov ≤ 2 ^ (k - 1) := by omega
        have hc_le : k ≤ k - 1 := Nat.clog_le_of_le_pow hle
        omega
      have hpowR : (2 : ℝ) ^ (k - 1 : Nat) < (cov : ℝ) := by exact_mod_cast hpow_lt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1 : Nat) := by positivity
      have hl := Real.logb_lt_logb (b := 2) (by norm_num) h2pos hpowR
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub hk1, Nat.cast_one] at hl
      linarith
  have hsqrt_L_le_C : Real.sqrt (Real.logb 2 (leafSizeProblem (fnRel F) (fnRel_isTotal F) : ℝ)) ≤
      Real.sqrt (commComplexity (fnRel F) (fnRel_isTotal F) hA hB : ℝ) :=
    Real.sqrt_le_sqrt (fact_2_6_commComplexity_vs_leafSize (fnRel F) (fnRel_isTotal F) hA hB).2.1
  refine ⟨hC_le, by linarith, by linarith⟩

end SpiraAndAUY

/-! ## Section 4: `[KRW95]` Two-Copy Protocol-Size Direct Sum (`Theorem 1.3` / `Corollary 4.7`) -/

section KRWDirectSum

/-- **Theorem 1.3 / Corollary 4.7 (`krw_two_copy_leafSize_direct_sum`):**
For every Boolean communication problem `F : A → B → Bool` with `2 ≤ |A| · |B|`:
1. Unconditionally, `log₂ L(F × F) ≥ log₂ L(F) + √(log₂ L(F)) - log₂ log₂(|A||B|) - 7`;
2. Whenever `36 ≤ log₂ L(F)`, `log₂ L(F × F) ≥ log₂ L(F) + (1 / 2) √(log₂ L(F)) - log₂ log₂(|A||B|) - 4`. -/
theorem krw_two_copy_leafSize_direct_sum {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (F : A → B → Bool)
    (hAB : 2 ≤ Fintype.card A * Fintype.card B) :
    let L := leafSizeProblem (fnRel F) (fnRel_isTotal F)
    let L2 := leafSizeProblem (prodRel (fnRel F) (fnRel F))
      (prodRel_isTotal (fnRel_isTotal F) (fnRel_isTotal F))
    Real.logb 2 (L : ℝ) + Real.sqrt (Real.logb 2 (L : ℝ)) -
      Real.logb 2 (Real.logb 2 ((Fintype.card A * Fintype.card B : Nat) : ℝ)) - 7 ≤
      Real.logb 2 (L2 : ℝ) ∧
    (36 ≤ Real.logb 2 (L : ℝ) →
      Real.logb 2 (L : ℝ) + (1 / 2 : ℝ) * Real.sqrt (Real.logb 2 (L : ℝ)) -
        Real.logb 2 (Real.logb 2 ((Fintype.card A * Fintype.card B : Nat) : ℝ)) - 4 ≤
        Real.logb 2 (L2 : ℝ)) := by
  intro L L2
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by nlinarith)
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by nlinarith)
  have h42 := leafSize_direct_sum_log (fnRel F) (fnRel_isTotal F) (fnRel F) (fnRel_isTotal F)
    hA hB hAB
  have h27 := (fact_2_7_auy_cov_lower_bound F hA hB).2.2
  have hmain : Real.logb 2 (L : ℝ) + Real.sqrt (Real.logb 2 (L : ℝ)) -
      Real.logb 2 (Real.logb 2 ((Fintype.card A * Fintype.card B : Nat) : ℝ)) - 7 ≤
      Real.logb 2 (L2 : ℝ) := by
    dsimp only [L, L2] at *
    linarith
  refine ⟨hmain, fun h36 => ?_⟩
  have h6 : 6 ≤ Real.sqrt (Real.logb 2 (L : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  linarith

end KRWDirectSum

end PNP.Wu23MonochromaticCoverDirectSum
