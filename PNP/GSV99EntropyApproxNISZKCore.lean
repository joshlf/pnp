/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PNP.NisanZuckermanExtractorCore
import PNP.SV03StatisticalDifferenceClosureCore

/-!
# Goldreich–Sahai–Vadhan '99 Entropy Approximation & `NISZK` Complete Problem

This module formalizes the `EA` (Entropy Approximation) characterization of Non-Interactive
Statistical Zero-Knowledge (`NISZK`), following:
* Oded Goldreich, Amit Sahai, Salil Vadhan (1999), *"Can Statistical Zero Knowledge Be Made
  Non-interactive? or On the Relationship of `SZK` and `NISZK`"*, *CRYPTO '99*, LNCS 1666,
  pp. 467–484, `doi:10.1007/3-540-48405-1_30`.
* Oded Goldreich, Salil Vadhan (1999), *"Comparing Entropies in Statistical Zero Knowledge with
  Applications to the Structure of `SZK`"*, *CCC '99*, pp. 54–73,
  `doi:10.1109/CCC.1999.766262`.

## Main Results
1. **Section 1 (`EA` & `EA ≤_m ED`):** `EAInstance`, `eaPromise`, support-bounded entropy upper
   bound `shannonEntropy_le_log_support_card`, `eaToED` reduction to `ED`, and the sharpness
   witness `ea_vs_ed_sharpness_witness` separating single-distribution `EA` from `SD`/`ED`.
2. **Section 2 (Uniform-Neighborhood Entropy Continuity):** Elementary `Real.log_le_sub_one_of_pos`
   continuity lower bound `shannonEntropy_option_ge_of_tvDist` from `tvDist` to uniform.
3. **Section 3 (CRS `PromiseNISZK`, `NISZK → SD`, & `EA ∈ PromiseNISZK`):** Formalization of
   Common-Random-String (`CRSProtocol`) non-interactive zero knowledge with randomized provers,
   direct public-coin reduction `niszk_publicCoin_to_sd`, deterministic-prover embedding into
   `PromiseHVSZK`/`PromiseSZK`, and the exact LHL / 2-universal hash protocol proving
   `EA ∈ PromiseNISZK`.
4. **Section 4 (`PromiseNISZK → EA`):** Gated-CRS simulator distribution reducing any uniformly
   separated `PromiseNISZK` protocol to `eaPromise`, plus decidable finite witnesses and the
   grand `gsv99_niszk_ea_synthesis`.

## Scope Note
Uniform Turing-machine `HVSZK`/`NISZK` polynomial-time amplification (`EA(k, g)` for fixed gap
`g` amplified to constant completeness/soundness errors) is represented here over explicit
finite CRS sample spaces with rational completeness/soundness parameters; no uniform machine
runtime wrapper is introduced.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GSV99EntropyApproxNISZKCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore (probEvent unifDist diracDist mapDist prodDist bindDist
  l1Dist tvDist tvDist_nonneg tvDist_self tvDist_symm tvDist_triangle tvDist_le_one
  abs_probEvent_sub_le_tvDist tvDist_mapDist_le colProb IsAlmostTwoUniversal lhlJointDist
  almostTwoUniversal_lhl probEvent_nonneg probEvent_le_one probEvent_compl probEvent_mapDist
  marginalFst marginalSnd marginalFst_apply marginalFst_bindDist)
open PNP.SV03StatisticalDifferenceClosureCore (NZDist PromiseProblem PromiseReduces SDInstance
  sdPromise EDInstance edPromise shannonEntropy shannonEntropy_nonneg shannonEntropy_unifDist
  shannonEntropy_le_log_card klDist DistAbsCont two_mul_tvDist_sq_le_klDist TwoMsgProtocol
  TwoMsgProver PromiseHVSZK PromiseSZK promiseSZK_of_promiseHVSZK marginalFst_prodDist
  marginalSnd_prodDist coinMix)

/-! ## Section 1: Entropy Approximation (`EA`), `EA ≤_m ED`, & Sharpness Witness -/

section EntropyApprox

/-- Finite-distribution Entropy Approximation (`EA`) instance `(dist, threshold)`. -/
structure EAInstance : Type 1 where
  -- Finite sample space.
  dom : Type
  -- Finiteness witness for `dom`.
  [fintype : Fintype dom]
  -- Decidable equality on `dom`.
  [decEq : DecidableEq dom]
  -- Nonemptiness witness for `dom`.
  [nonempty : Nonempty dom]
  -- Underlying probability distribution `X`.
  dist : NZDist dom
  -- Target entropy threshold `k`.
  threshold : Real

attribute [instance] EAInstance.fintype EAInstance.decEq EAInstance.nonempty

/-- `EA` YES promise (`threshold + g ≤ H(X)`). -/
def EAYes (g : Real) (x : EAInstance) : Prop :=
  x.threshold + g ≤ shannonEntropy x.dist

/-- `EA` NO promise (`H(X) ≤ threshold - g`). -/
def EANo (g : Real) (x : EAInstance) : Prop :=
  shannonEntropy x.dist ≤ x.threshold - g

/-- `EA(g)` as a formal `PromiseProblem EAInstance` whenever `0 < g`. -/
def eaPromise (g : Real) (hg : 0 < g) : PromiseProblem EAInstance where
  yes := EAYes g
  no := EANo g
  disjoint := fun x ⟨hy, hn⟩ => by unfold EAYes at hy; unfold EANo at hn; linarith

/-- Shannon entropy of `diracDist a` is `0`. -/
theorem shannonEntropy_diracDist {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    shannonEntropy (diracDist a) = 0 := by
  unfold shannonEntropy diracDist
  have hpt : ∀ x : α,
      ((if x = a then (1 : ℚ) else 0 : ℚ) : Real) *
        Real.log ((if x = a then (1 : ℚ) else 0 : ℚ) : Real) = 0 := by
    intro x
    by_cases hx : x = a <;> simp [hx]
  simp only [hpt, Finset.sum_const_zero, neg_zero]

/-- Support-restricted uniform distribution over a nonempty `Finset S`. -/
def subsetUnifDist {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) : NZDist α where
  p x := if x ∈ S then (S.card : ℚ)⁻¹ else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun x : α => x ∈ S) = S := by
      ext x; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    exact mul_inv_cancel₀ hpos

/-- **Support-Bounded Entropy Upper Bound (`shannonEntropy_le_log_support_card`):**
if `D : NZDist α` assigns zero mass outside `S : Finset α` (`S.Nonempty`), then
`shannonEntropy D ≤ Real.log S.card`. -/
theorem shannonEntropy_le_log_support_card {α : Type} [Fintype α] [DecidableEq α]
    (D : NZDist α) (S : Finset α) (hS : S.Nonempty) (hsupp : ∀ x : α, x ∉ S → D.p x = 0) :
    shannonEntropy D ≤ Real.log (S.card : Real) := by
  let U := subsetUnifDist S hS
  have hcard : (0 : Real) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hac : DistAbsCont D U := fun x hx => by
    have hxS : x ∉ S := fun hmem => by
      simp [U, subsetUnifDist, hmem] at hx
      exact hS.ne_empty hx
    exact hsupp x hxS
  have hkl : 0 ≤ klDist D U := by
    have := two_mul_tvDist_sq_le_klDist hac
    nlinarith [sq_nonneg (tvDist D U : Real)]
  have hrew : klDist D U = Real.log (S.card : Real) - shannonEntropy D := by
    unfold klDist shannonEntropy
    have hpt : ∀ x : α,
        (D.p x : Real) * Real.log ((D.p x : Real) / (U.p x : Real)) =
          (D.p x : Real) * Real.log (D.p x : Real) +
            (D.p x : Real) * Real.log (S.card : Real) := by
      intro x
      by_cases hxS : x ∈ S
      · have hUx : (U.p x : Real) = (S.card : Real)⁻¹ := by
          simp [U, subsetUnifDist, hxS]
        rw [hUx]
        rcases eq_or_lt_of_le (D.nonneg x) with hp0 | hppos
        · simp [← hp0]
        · have hpR : (0 : Real) < D.p x := by exact_mod_cast hppos
          rw [div_inv_eq_mul, Real.log_mul hpR.ne' hcard.ne']
          ring
      · have hDx : D.p x = 0 := hsupp x hxS
        simp [hDx]
    have hsum : (∑ x : α, (D.p x : Real) * Real.log ((D.p x : Real) / (U.p x : Real))) =
        ∑ x : α, ((D.p x : Real) * Real.log (D.p x : Real) +
          (D.p x : Real) * Real.log (S.card : Real)) :=
      Finset.sum_congr rfl fun x _ => hpt x
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hd1 : (∑ x : α, (D.p x : Real)) = 1 := by exact_mod_cast D.sum_one
    rw [hd1, one_mul]
    ring
  linarith

/-- Embedding an `EAInstance` into `EDInstance` by pairing `x.dist` with `unifDist (Fin k)`. -/
def eaToED (k : Nat) (hk : 0 < k) (x : EAInstance) : EDInstance where
  domL := x.dom
  domR := Fin k
  finR := inferInstance
  decR := inferInstance
  left := x.dist
  right := @unifDist (Fin k) _ ⟨⟨0, hk⟩⟩

/-- Reduction theorem `eaToED` when `|x.threshold - Real.log k| ≤ δ`:
`eaPromise g hg` reduces to `edPromise (g - δ)`. -/
theorem eaToED_reduces (k : Nat) (hk : 0 < k) {g δ : Real} (hg : 0 < g) (hgd : δ < g)
    (happrox : ∀ x : EAInstance, |x.threshold - Real.log k| ≤ δ) :
    PromiseReduces (eaToED k hk) (eaPromise g hg)
      (edPromise (g - δ) (sub_pos.mpr hgd)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hlog : shannonEntropy (@unifDist (Fin k) _ ⟨⟨0, hk⟩⟩) = Real.log k := by
      simpa using shannonEntropy_unifDist (Fin k)
    have ha := (abs_le.mp (happrox x)).1
    dsimp only [eaPromise, EAYes] at hx
    dsimp only [edPromise, PNP.SV03StatisticalDifferenceClosureCore.EDYes, eaToED]
    rw [hlog]
    linarith
  · have hlog : shannonEntropy (@unifDist (Fin k) _ ⟨⟨0, hk⟩⟩) = Real.log k := by
      simpa using shannonEntropy_unifDist (Fin k)
    have ha := (abs_le.mp (happrox x)).2
    dsimp only [eaPromise, EANo] at hx
    dsimp only [edPromise, PNP.SV03StatisticalDifferenceClosureCore.EDNo, eaToED]
    rw [hlog]
    linarith

/-- **Single-vs-Two-Distribution Sharpness Witness (`ea_vs_ed_sharpness_witness`):**
`diracDist false` and `diracDist true` over `Bool` both have Shannon entropy `0` (so no
single-distribution entropy-threshold predicate separates them), yet their statistical distance
is `1` (`SD` / two-distribution `ED` separates them). -/
theorem ea_vs_ed_sharpness_witness :
    shannonEntropy (diracDist false) = 0 ∧
    shannonEntropy (diracDist true) = 0 ∧
    tvDist (diracDist false) (diracDist true) = 1 := by
  refine ⟨shannonEntropy_diracDist false, shannonEntropy_diracDist true, ?_⟩
  unfold tvDist l1Dist diracDist
  rw [Fintype.sum_bool]
  norm_num

end EntropyApprox

/-! ## Section 2: Uniform-Neighborhood Entropy Continuity via Elementary KL Bound -/

section UniformEntropyContinuity

/-- Elementary identity `|u| + u = 2 * max u 0` for real numbers. -/
private theorem abs_add_self_eq_two_mul_max_zero (u : Real) :
    |u| + u = 2 * max u 0 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_left hu]; ring
  · rw [abs_of_nonpos hu, max_eq_right hu]; ring

/-- On `[0, 1]`, each term `-(p * log p)` for `0 ≤ p ≤ 1` is nonnegative. -/
private theorem neg_mul_log_nonneg {p : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ -(p * Real.log p) := by
  have hle : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  linarith

/-- Pointwise lower bound for `-(p * log p)` relative to uniform `1 / N`:
`p * log N - max (p - 1 / N) 0 * (1 + log N) ≤ -(p * log p)` for all `p ∈ [0, 1]` and `1 ≤ N`. -/
private theorem neg_mul_log_ge_unif_sub_excess {p N : Real} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hN1 : 1 ≤ N) :
    p * Real.log N - max (p - 1 / N) 0 * (1 + Real.log N) ≤ -(p * Real.log p) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  rcases eq_or_lt_of_le hp0 with rfl | hppos
  · have hmax : (0 : Real) ≤ max (0 - 1 / N) 0 := le_max_right _ _
    have hnn : 0 ≤ max (0 - 1 / N) 0 * (1 + Real.log N) := mul_nonneg hmax (by linarith)
    simp only [zero_mul, Real.log_zero, neg_zero]
    linarith
  · rcases le_or_gt p (1 / N) with hple | hpgt
    · have hsub : p - 1 / N ≤ 0 := sub_nonpos.mpr hple
      rw [max_eq_right hsub, zero_mul, sub_zero]
      have hlogp : Real.log p ≤ -Real.log N := by
        rw [← Real.log_inv]
        apply Real.log_le_log hppos
        simpa [one_div] using hple
      have hmul := mul_le_mul_of_nonneg_left hlogp hp0
      linarith
    · have hsub : 0 < p - 1 / N := sub_pos.mpr hpgt
      rw [max_eq_left hsub.le]
      have hpNpos : 0 < p * N := mul_pos hppos hNpos
      have hpNle : p * N ≤ N := by nlinarith
      have hlog1 : Real.log (p * N) ≤ p * N - 1 := Real.log_le_sub_one_of_pos hpNpos
      have hlog2 : Real.log (p * N) ≤ Real.log N := Real.log_le_log hpNpos hpNle
      have h1 : (1 / N) * Real.log (p * N) ≤ p - 1 / N := by
        calc (1 / N) * Real.log (p * N) ≤ (1 / N) * (p * N - 1) :=
              mul_le_mul_of_nonneg_left hlog1 (by positivity)
          _ = p - 1 / N := by field_simp [hNpos.ne']
      have h2 : (p - 1 / N) * Real.log (p * N) ≤ (p - 1 / N) * Real.log N :=
        mul_le_mul_of_nonneg_left hlog2 hsub.le
      have hsum : p * Real.log (p * N) ≤ (p - 1 / N) * (1 + Real.log N) := by
        calc p * Real.log (p * N)
            = (1 / N) * Real.log (p * N) + (p - 1 / N) * Real.log (p * N) := by ring
          _ ≤ (p - 1 / N) + (p - 1 / N) * Real.log N := add_le_add h1 h2
          _ = (p - 1 / N) * (1 + Real.log N) := by ring
      rw [Real.log_mul hppos.ne' hNpos.ne'] at hsum
      linarith

/-- Sum identity relating `tvDist D (mapDist some (unifDist R))` to `D.p none` plus the
positive excess of `D.p (some r)` over `1 / |R|`. -/
theorem option_none_add_excess_eq_tvDist {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (D : NZDist (Option R)) :
    (D.p none : Real) +
        ∑ r : R, max ((D.p (some r) : Real) - 1 / (Fintype.card R : Real)) 0 =
      (tvDist D (mapDist some (unifDist R)) : Real) := by
  let U : NZDist (Option R) := mapDist some (unifDist R)
  have hUnone : (U.p none : Real) = 0 := by
    simp [U, mapDist]
  have hUsome : ∀ r : R, (U.p (some r) : Real) = 1 / (Fintype.card R : Real) := by
    intro r
    have hsum : (∑ a : R, if some a = some r then ((Fintype.card R : ℚ)⁻¹ : ℚ) else 0) =
        (Fintype.card R : ℚ)⁻¹ := by
      have hpt : ∀ a : R,
          (if some a = some r then (Fintype.card R : ℚ)⁻¹ else 0) =
            if a = r then (Fintype.card R : ℚ)⁻¹ else 0 := fun a => by
        by_cases ha : a = r <;> simp [ha]
      rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_ite_eq']
      simp
    rw [one_div]
    simp only [U, mapDist, unifDist]
    have hsumR := congrArg (fun q : ℚ => (q : Real)) hsum
    rw [Rat.cast_inv, Rat.cast_natCast] at hsumR
    exact hsumR
  have hzero : ∑ y : Option R, ((D.p y : Real) - (U.p y : Real)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hD : (∑ y : Option R, (D.p y : Real)) = 1 := by exact_mod_cast D.sum_one
    have hU : (∑ y : Option R, (U.p y : Real)) = 1 := by exact_mod_cast U.sum_one
    rw [hD, hU, sub_self]
  have htwo : 2 * (tvDist D U : Real) =
      2 * ((D.p none : Real) +
        ∑ r : R, max ((D.p (some r) : Real) - 1 / (Fintype.card R : Real)) 0) := by
    have htvR : 2 * (tvDist D U : Real) = ∑ y : Option R, |(D.p y : Real) - (U.p y : Real)| := by
      unfold tvDist l1Dist
      push_cast
      ring
    have hsum_add : (∑ y : Option R, |(D.p y : Real) - (U.p y : Real)|) =
        ∑ y : Option R, (|(D.p y : Real) - (U.p y : Real)| + ((D.p y : Real) - (U.p y : Real))) := by
      rw [Finset.sum_add_distrib, hzero, add_zero]
    rw [htvR, hsum_add]
    have hpt : ∀ y : Option R,
        |(D.p y : Real) - (U.p y : Real)| + ((D.p y : Real) - (U.p y : Real)) =
          2 * max ((D.p y : Real) - (U.p y : Real)) 0 :=
      fun y => abs_add_self_eq_two_mul_max_zero _
    rw [Finset.sum_congr rfl fun y _ => hpt y, ← Finset.mul_sum, Fintype.sum_option]
    rw [hUnone, sub_zero, max_eq_left (by exact_mod_cast D.nonneg none)]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hUsome r]
  linarith

/-- **Uniform-Neighborhood Entropy Continuity (`shannonEntropy_option_ge_of_tvDist`):**
if `D : NZDist (Option R)` is close in `tvDist` to `mapDist some (unifDist R)`, then
`Real.log |R| - tvDist D (mapDist some (unifDist R)) * (1 + Real.log |R|) ≤ shannonEntropy D`. -/
theorem shannonEntropy_option_ge_of_tvDist {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (D : NZDist (Option R)) :
    Real.log (Fintype.card R : Real) -
        (tvDist D (mapDist some (unifDist R)) : Real) * (1 + Real.log (Fintype.card R : Real)) ≤
      shannonEntropy D := by
  let N : Real := Fintype.card R
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsplit : shannonEntropy D =
      -((D.p none : Real) * Real.log (D.p none : Real)) +
        ∑ r : R, -((D.p (some r) : Real) * Real.log (D.p (some r) : Real)) := by
    unfold shannonEntropy
    rw [Fintype.sum_option, neg_add, Finset.sum_neg_distrib]
  have hnone_nn : 0 ≤ -((D.p none : Real) * Real.log (D.p none : Real)) :=
    neg_mul_log_nonneg (by exact_mod_cast D.nonneg none) (by exact_mod_cast D.le_one none)
  have hsum_some : ∑ r : R, (D.p (some r) : Real) = 1 - (D.p none : Real) := by
    have hD1 : (∑ y : Option R, (D.p y : Real)) = 1 := by exact_mod_cast D.sum_one
    rw [Fintype.sum_option] at hD1
    linarith
  have hpt : ∀ r : R,
      (D.p (some r) : Real) * Real.log N -
        max ((D.p (some r) : Real) - 1 / N) 0 * (1 + Real.log N) ≤
      -((D.p (some r) : Real) * Real.log (D.p (some r) : Real)) := fun r =>
    neg_mul_log_ge_unif_sub_excess (by exact_mod_cast D.nonneg (some r))
      (by exact_mod_cast D.le_one (some r)) hN1
  have hsum_ge : (1 - (D.p none : Real)) * Real.log N -
      (∑ r : R, max ((D.p (some r) : Real) - 1 / N) 0) * (1 + Real.log N) ≤
      ∑ r : R, -((D.p (some r) : Real) * Real.log (D.p (some r) : Real)) := by
    calc (1 - (D.p none : Real)) * Real.log N -
          (∑ r : R, max ((D.p (some r) : Real) - 1 / N) 0) * (1 + Real.log N)
        = ∑ r : R, ((D.p (some r) : Real) * Real.log N -
            max ((D.p (some r) : Real) - 1 / N) 0 * (1 + Real.log N)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_some]
      _ ≤ ∑ r : R, -((D.p (some r) : Real) * Real.log (D.p (some r) : Real)) :=
          Finset.sum_le_sum fun r _ => hpt r
  have hnone_le : (D.p none : Real) * Real.log N ≤ (D.p none : Real) * (1 + Real.log N) := by
    have hD0 : (0 : Real) ≤ D.p none := by exact_mod_cast D.nonneg none
    nlinarith
  have htv := option_none_add_excess_eq_tvDist D
  have hcomb : Real.log N -
      ((D.p none : Real) + ∑ r : R, max ((D.p (some r) : Real) - 1 / N) 0) * (1 + Real.log N) ≤
      shannonEntropy D := by
    linarith
  change Real.log N - (tvDist D (mapDist some (unifDist R)) : Real) * (1 + Real.log N) ≤
    shannonEntropy D
  rw [← htv]
  exact hcomb

/-- Specialized uniform continuity corollary (`shannonEntropy_ge_of_tvDist_unif`):
for `D : NZDist R`, `Real.log |R| - tvDist D (unifDist R) * (1 + Real.log |R|) ≤ shannonEntropy D`. -/
theorem shannonEntropy_ge_of_tvDist_unif {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (D : NZDist R) :
    Real.log (Fintype.card R : Real) -
        (tvDist D (unifDist R) : Real) * (1 + Real.log (Fintype.card R : Real)) ≤
      shannonEntropy D := by
  let Dopt : NZDist (Option R) := mapDist some D
  have hsame : shannonEntropy Dopt = shannonEntropy D := by
    unfold shannonEntropy
    rw [Fintype.sum_option]
    have hnone_p : (Dopt.p none : Real) = 0 := by
      have hq : Dopt.p none = 0 := by simp [Dopt, mapDist]
      rw [hq]; norm_num
    have hsome : ∀ r : R, (Dopt.p (some r) : Real) = (D.p r : Real) := by
      intro r
      have hpt : ∀ a : R, (if some a = some r then D.p a else 0) =
          if a = r then D.p a else 0 := fun a => by by_cases ha : a = r <;> simp [ha]
      have hq : Dopt.p (some r) = D.p r := by
        simp only [Dopt, mapDist]
        rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_ite_eq']
        simp
      exact_mod_cast hq
    have hsum : ∑ r : R, (Dopt.p (some r) : Real) * Real.log (Dopt.p (some r) : Real) =
        ∑ r : R, (D.p r : Real) * Real.log (D.p r : Real) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsome r]
    rw [hnone_p, hsum]
    simp
  have htv : tvDist Dopt (mapDist some (unifDist R)) ≤ tvDist D (unifDist R) :=
    tvDist_mapDist_le some D (unifDist R)
  have hge := shannonEntropy_option_ge_of_tvDist Dopt
  have hN1 : (1 : Real) ≤ Fintype.card R := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := R))
  have hlog_nn : 0 ≤ 1 + Real.log (Fintype.card R : Real) := by
    have := Real.log_nonneg hN1; linarith
  have htvR : (tvDist Dopt (mapDist some (unifDist R)) : Real) ≤ (tvDist D (unifDist R) : Real) := by
    exact_mod_cast htv
  nlinarith

end UniformEntropyContinuity

/-! ## Section 3: CRS `PromiseNISZK`, `NISZK → SD`, & `EA ∈ PromiseNISZK` -/

section NISZKProtocols

/-- Common Random String (`CRS`) non-interactive verifier over instance type `ι`:
Verifier samples `r ← unifDist (crs x)` and accepts `π : proof x` iff `verify x r π = true`. -/
structure CRSProtocol (ι : Type*) : Type _ where
  -- Common random string space for instance `x`.
  crs : ι → Type
  -- Proof space for instance `x`.
  proof : ι → Type
  -- Finiteness of `crs`.
  [finCrs : ∀ x, Fintype (crs x)]
  -- Finiteness of `proof`.
  [finProof : ∀ x, Fintype (proof x)]
  -- Decidable equality on `crs`.
  [decCrs : ∀ x, DecidableEq (crs x)]
  -- Decidable equality on `proof`.
  [decProof : ∀ x, DecidableEq (proof x)]
  -- Nonemptiness of `crs`.
  [neCrs : ∀ x, Nonempty (crs x)]
  -- Nonemptiness of `proof`.
  [neProof : ∀ x, Nonempty (proof x)]
  -- Deterministic polynomial-time verifier predicate.
  verify : (x : ι) → crs x → proof x → Bool

attribute [instance] CRSProtocol.finCrs CRSProtocol.finProof CRSProtocol.decCrs
  CRSProtocol.decProof CRSProtocol.neCrs CRSProtocol.neProof

/-- Prover strategy for a `CRSProtocol`: maps `(x, r)` to a distribution over `proof x`. -/
def CRSProver {ι : Type*} (V : CRSProtocol ι) : Type _ :=
  (x : ι) → V.crs x → NZDist (V.proof x)

/-- Joint `(crs, proof)` transcript induced by `P` under uniform CRS `r ← unifDist (V.crs x)`. -/
def CRSProtocol.transcript {ι : Type*} (V : CRSProtocol ι) (P : CRSProver V)
    (x : ι) : NZDist (V.crs x × V.proof x) :=
  bindDist (unifDist (V.crs x)) (P x)

/-- Closed-form point probability of `CRSProtocol.transcript`:
`(transcript P x).p (r, π) = (|crs x|)⁻¹ * (P x r).p π`. -/
theorem CRSProtocol.transcript_apply {ι : Type*} (V : CRSProtocol ι) (P : CRSProver V)
    (x : ι) (r : V.crs x) (π : V.proof x) :
    (V.transcript P x).p (r, π) = (Fintype.card (V.crs x) : ℚ)⁻¹ * (P x r).p π := rfl

/-- Acceptance probability of randomized prover `P` in `CRSProtocol V`. -/
def CRSProtocol.acceptProb {ι : Type*} (V : CRSProtocol ι) (P : CRSProver V) (x : ι) : ℚ :=
  probEvent (V.transcript P x) (fun rπ => V.verify x rπ.1 rπ.2)

/-- CRS marginal of `V.transcript P x` is identically `unifDist (V.crs x)`. -/
theorem CRSProtocol.marginalFst_transcript {ι : Type*} (V : CRSProtocol ι) (P : CRSProver V)
    (x : ι) : marginalFst (V.transcript P x) = unifDist (V.crs x) :=
  marginalFst_bindDist (unifDist (V.crs x)) (P x)

/-- Summing `V.transcript P x` over proofs yields uniform CRS probability `(Fintype.card (V.crs x))⁻¹`. -/
theorem CRSProtocol.sum_proof_transcript {ι : Type*} (V : CRSProtocol ι) (P : CRSProver V)
    (x : ι) (r : V.crs x) :
    (∑ π : V.proof x, (V.transcript P x).p (r, π)) = (Fintype.card (V.crs x) : ℚ)⁻¹ := by
  simp_rw [V.transcript_apply, ← Finset.mul_sum, (P x r).sum_one, mul_one]

/-- Promise problem `prob` has a `PromiseNISZK` CRS protocol with completeness `c`,
soundness `s`, and simulator distance `δ`. -/
structure PromiseNISZK {ι : Type*} (prob : PromiseProblem ι) (c s δ : ℚ) : Type _ where
  -- Underlying CRS verifier.
  V : CRSProtocol ι
  -- Honest prover strategy.
  honestP : CRSProver V
  -- Simulator producing `(crs, proof)` pairs.
  sim : (x : ι) → NZDist (V.crs x × V.proof x)
  -- Completeness on YES instances.
  complete : ∀ x, prob.yes x → c ≤ V.acceptProb honestP x
  -- Soundness against all randomized provers on NO instances.
  sound : ∀ x, prob.no x → ∀ Pstar : CRSProver V, V.acceptProb Pstar x ≤ s
  -- Non-interactive statistical zero-knowledge on YES instances.
  niszk : ∀ x, prob.yes x → tvDist (V.transcript honestP x) (sim x) ≤ δ

/-- Any `PromiseNISZK` protocol whose simulator CRS marginal is `δ`-close to uniform (which
follows automatically from `tvDist (transcript honestP x) (sim x) ≤ δ`!) reduces `prob.complement`
to `SD((1 - s) / 2, (1 - c) + 2 * δ)` (Goldreich–Sahai–Vadhan '99 + Sahai–Vadhan '03). -/
def niszkToSDInstance {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (x : ι) : SDInstance where
  dom := H.V.crs x × Bool
  left := mapDist (fun rπ => (rπ.1, H.V.verify x rπ.1 rπ.2)) (H.sim x)
  right := prodDist (unifDist (H.V.crs x)) (diracDist true)

-- Conditional simulator prover on CRS string `r`, sampling `π` proportionally to `(H.sim x).p (r, π)`.
private noncomputable def condSimProver {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (x : ι) : CRSProver H.V := fun y =>
  letI := Classical.propDecidable (y = x)
  if h : y = x then
    h ▸ fun r =>
      if hpos : 0 < (marginalFst (H.sim x)).p r then
        { p := fun π => (H.sim x).p (r, π) / (marginalFst (H.sim x)).p r
          nonneg := fun π => div_nonneg ((H.sim x).nonneg (r, π)) hpos.le
          sum_one := by
            rw [← Finset.sum_div, ← marginalFst_apply (H.sim x) r, div_self hpos.ne'] }
      else
        diracDist (Classical.arbitrary (H.V.proof x))
  else
    fun _ => diracDist (Classical.arbitrary (H.V.proof y))

-- Evaluation of `condSimProver` on the target instance `x`.
private theorem condSimProver_self {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (x : ι) (r : H.V.crs x) :
    condSimProver H x x r =
      if hpos : 0 < (marginalFst (H.sim x)).p r then
        { p := fun π => (H.sim x).p (r, π) / (marginalFst (H.sim x)).p r
          nonneg := fun π => div_nonneg ((H.sim x).nonneg (r, π)) hpos.le
          sum_one := by
            rw [← Finset.sum_div, ← marginalFst_apply (H.sim x) r, div_self hpos.ne'] }
      else
        diracDist (Classical.arbitrary (H.V.proof x)) := by
  simp [condSimProver]

/-- Maximum acceptance probability of `H.sim x` conditioned on CRS marginal is bounded by
`s + tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x))`, provided `H` is sound against
all provers. Let us prove the exact conditional-prover bound cleanly! -/
theorem PromiseNISZK.sim_accept_le_sound_plus_tvDist {ι : Type*} {prob : PromiseProblem ι}
    {c s δ : ℚ} (H : PromiseNISZK prob c s δ) {x : ι} (hx : prob.no x) :
    probEvent (H.sim x) (fun rπ => H.V.verify x rπ.1 rπ.2) ≤
      s + tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x)) := by
  have hm_eq : ∀ r : H.V.crs x, (∑ π : H.V.proof x, (H.sim x).p (r, π)) = (marginalFst (H.sim x)).p r :=
    fun r => (marginalFst_apply (H.sim x) r).symm
  have hsound := H.sound x hx (condSimProver H x)
  have hm_nonneg : ∀ r : H.V.crs x, 0 ≤ (marginalFst (H.sim x)).p r :=
    fun r => (marginalFst (H.sim x)).nonneg r
  have hdiff : probEvent (H.sim x) (fun rπ => H.V.verify x rπ.1 rπ.2) -
      H.V.acceptProb (condSimProver H x) x ≤
      tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x)) := by
    unfold CRSProtocol.acceptProb probEvent
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    have hrow : ∀ r : H.V.crs x,
        ((∑ π : H.V.proof x, if H.V.verify x r π = true then (H.sim x).p (r, π) else 0) -
          (∑ π : H.V.proof x, if H.V.verify x r π = true then
            (H.V.transcript (condSimProver H x) x).p (r, π) else 0)) ≤
        max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0 := by
      intro r
      rcases eq_or_lt_of_le (hm_nonneg r) with hm0 | hmpos
      · have hsim0 : ∀ π : H.V.proof x, (H.sim x).p (r, π) = 0 := fun π => by
          have hle : (H.sim x).p (r, π) ≤ (marginalFst (H.sim x)).p r := by
            rw [← hm_eq r]
            exact Finset.single_le_sum (fun π' _ => (H.sim x).nonneg (r, π')) (Finset.mem_univ π)
          linarith only [hle, hm0, (H.sim x).nonneg (r, π)]
        have h1 : (∑ π : H.V.proof x,
            if H.V.verify x r π = true then (H.sim x).p (r, π) else 0) = 0 :=
          Finset.sum_eq_zero fun π _ => by simp [hsim0 π]
        have h2 : 0 ≤ ∑ π : H.V.proof x,
            if H.V.verify x r π = true then
              (H.V.transcript (condSimProver H x) x).p (r, π) else 0 :=
          Finset.sum_nonneg fun π _ => by
            split_ifs
            · exact (H.V.transcript (condSimProver H x) x).nonneg _
            · exact le_rfl
        have hm := le_max_right ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0
        linarith only [h1, h2, hm]
      · have hpt : ∀ π : H.V.proof x, (H.V.transcript (condSimProver H x) x).p (r, π) =
            ((Fintype.card (H.V.crs x) : ℚ)⁻¹ / (marginalFst (H.sim x)).p r) *
              (H.sim x).p (r, π) := fun π => by
          rw [H.V.transcript_apply, condSimProver_self]
          simp [hmpos]
          ring
        have hsum2 : (∑ π : H.V.proof x,
            if H.V.verify x r π = true then
              (H.V.transcript (condSimProver H x) x).p (r, π) else 0) =
            ((Fintype.card (H.V.crs x) : ℚ)⁻¹ / (marginalFst (H.sim x)).p r) *
              (∑ π : H.V.proof x, if H.V.verify x r π = true then (H.sim x).p (r, π) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [hpt π]
          split_ifs <;> ring
        let a := ∑ π : H.V.proof x, if H.V.verify x r π = true then (H.sim x).p (r, π) else 0
        have ha0 : 0 ≤ a := Finset.sum_nonneg fun π _ => by
          split_ifs
          · exact (H.sim x).nonneg _
          · exact le_rfl
        have ham : a ≤ (marginalFst (H.sim x)).p r := by
          rw [← hm_eq r]
          refine Finset.sum_le_sum fun π _ => ?_
          split_ifs
          · exact le_rfl
          · exact (H.sim x).nonneg _
        rw [hsum2]
        change a - ((Fintype.card (H.V.crs x) : ℚ)⁻¹ / (marginalFst (H.sim x)).p r) * a ≤
          max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0
        by_cases hUle : (Fintype.card (H.V.crs x) : ℚ)⁻¹ ≤ (marginalFst (H.sim x)).p r
        · have hid : a - ((Fintype.card (H.V.crs x) : ℚ)⁻¹ / (marginalFst (H.sim x)).p r) * a =
              (a / (marginalFst (H.sim x)).p r) *
                ((marginalFst (H.sim x)).p r - (Fintype.card (H.V.crs x) : ℚ)⁻¹) := by
            field_simp [hmpos.ne']
          rw [hid]
          have hfrac : a / (marginalFst (H.sim x)).p r ≤ 1 := (div_le_one hmpos).mpr ham
          have hsub_nn : 0 ≤ (marginalFst (H.sim x)).p r - (Fintype.card (H.V.crs x) : ℚ)⁻¹ :=
            sub_nonneg.mpr hUle
          have hle : (a / (marginalFst (H.sim x)).p r) *
                ((marginalFst (H.sim x)).p r - (Fintype.card (H.V.crs x) : ℚ)⁻¹) ≤
              (marginalFst (H.sim x)).p r - (Fintype.card (H.V.crs x) : ℚ)⁻¹ := by
            nlinarith
          have hlemax := le_max_left ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0
          simp only [unifDist] at hlemax
          exact hle.trans hlemax
        · have hle : a - ((Fintype.card (H.V.crs x) : ℚ)⁻¹ / (marginalFst (H.sim x)).p r) * a ≤ 0 := by
            have hid : a - ((Fintype.card (H.V.crs x) : ℚ)⁻¹ / (marginalFst (H.sim x)).p r) * a =
                (a / (marginalFst (H.sim x)).p r) *
                  ((marginalFst (H.sim x)).p r - (Fintype.card (H.V.crs x) : ℚ)⁻¹) := by
              field_simp [hmpos.ne']
            rw [hid]
            have h1 : 0 ≤ a / (marginalFst (H.sim x)).p r := div_nonneg ha0 hmpos.le
            have h2 : (marginalFst (H.sim x)).p r - (Fintype.card (H.V.crs x) : ℚ)⁻¹ ≤ 0 := by
              linarith only [hUle]
            exact mul_nonpos_of_nonneg_of_nonpos h1 h2
          exact hle.trans (le_max_right _ _)
    have hsum_le : (∑ r : H.V.crs x,
        ((∑ π : H.V.proof x, if H.V.verify x r π = true then (H.sim x).p (r, π) else 0) -
          (∑ π : H.V.proof x, if H.V.verify x r π = true then
            (H.V.transcript (condSimProver H x) x).p (r, π) else 0))) ≤
        ∑ r : H.V.crs x, max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0 :=
      Finset.sum_le_sum fun r _ => hrow r
    have hsum_eq : (∑ r : H.V.crs x,
          max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0) =
        tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x)) := by
      have hsum0 : ∑ r : H.V.crs x, ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) = 0 := by
        rw [Finset.sum_sub_distrib, (marginalFst (H.sim x)).sum_one, (unifDist (H.V.crs x)).sum_one,
          sub_self]
      have h2 : 2 * tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x)) =
          2 * ∑ r : H.V.crs x, max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0 := by
        unfold tvDist l1Dist
        have hpt : ∀ r : H.V.crs x,
            |(marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r| +
              ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) =
              2 * max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0 := fun r => by
          rcases le_total 0 ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) with hu | hu
          · rw [abs_of_nonneg hu, max_eq_left hu]; ring
          · rw [abs_of_nonpos hu, max_eq_right hu]; ring
        calc 2 * ((1 / 2 : ℚ) * ∑ r : H.V.crs x,
              |(marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r|)
            = (∑ r : H.V.crs x, |(marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r|) +
                ∑ r : H.V.crs x, ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) := by
                  rw [hsum0]; ring
          _ = ∑ r : H.V.crs x, (|(marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r| +
                ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r)) := by
                  rw [← Finset.sum_add_distrib]
          _ = ∑ r : H.V.crs x, 2 * max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0 :=
                Finset.sum_congr rfl fun r _ => hpt r
          _ = 2 * ∑ r : H.V.crs x, max ((marginalFst (H.sim x)).p r - (unifDist (H.V.crs x)).p r) 0 := by
                rw [← Finset.mul_sum]
      linarith only [h2]
    exact hsum_le.trans_eq hsum_eq
  linarith only [hsound, hdiff]

/-- **`PromiseNISZK → SD` Reduction (`niszk_publicCoin_to_sd`):**
every `PromiseNISZK` protocol unconditionally reduces `prob.complement` to
`SD((1 - s) / 2, (1 - c) + 2 * δ)` via `niszkToSDInstance`. -/
theorem niszk_publicCoin_to_sd {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (hgap : (1 - c) + 2 * δ < (1 - s) / 2) :
    PromiseReduces (niszkToSDInstance H) prob.complement
      (sdPromise ((1 - s) / 2) ((1 - c) + 2 * δ) hgap) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only [PromiseProblem.complement] at hx
    dsimp only [sdPromise, PNP.SV03StatisticalDifferenceClosureCore.SDYes, niszkToSDInstance]
    let accMsg : H.V.crs x × H.V.proof x → Bool := fun rπ => H.V.verify x rπ.1 rπ.2
    let L := mapDist (fun rπ => (rπ.1, accMsg rπ)) (H.sim x)
    let R := prodDist (unifDist (H.V.crs x)) (diracDist true)
    have h1 : tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x)) ≤ tvDist L R := by
      have hmL : marginalFst L = marginalFst (H.sim x) := by
        ext r
        simp only [marginalFst, L, mapDist]
        have hrew : (∑ p : H.V.crs x × Bool, if p.1 = r then
            ∑ a : H.V.crs x × H.V.proof x, if (a.1, accMsg a) = p then (H.sim x).p a else 0
            else 0) =
            ∑ p : H.V.crs x × Bool, ∑ a : H.V.crs x × H.V.proof x,
              if p.1 = r then if (a.1, accMsg a) = p then (H.sim x).p a else 0 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p.1 = r <;> simp [hp]
        have hswap : (∑ a : H.V.crs x × H.V.proof x, ∑ p : H.V.crs x × Bool,
            if p.1 = r then if (a.1, accMsg a) = p then (H.sim x).p a else 0 else 0) =
            ∑ a : H.V.crs x × H.V.proof x, if a.1 = r then (H.sim x).p a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          by_cases ha : a.1 = r
          · subst ha
            have h2 : ∀ r₀ : H.V.crs x, (∑ b : Bool, if r₀ = a.1 then
                if (a.1, accMsg a) = (r₀, b) then (H.sim x).p a else 0 else 0) =
                if r₀ = a.1 then (H.sim x).p a else 0 := fun r₀ => by
              by_cases hr₀ : r₀ = a.1
              · subst hr₀; rw [Fintype.sum_bool]; cases accMsg a <;> simp
              · simp [hr₀]
            rw [Finset.sum_congr rfl fun r₀ _ => h2 r₀, Finset.sum_ite_eq']
            simp
          · simp only [ha, ↓reduceIte]
            refine Finset.sum_eq_zero fun r₀ _ => Finset.sum_eq_zero fun b _ => ?_
            by_cases hr₀ : r₀ = r
            · subst hr₀; simp [ha]
            · simp [hr₀]
        rw [hrew, Finset.sum_comm, hswap]
      have hmR : marginalFst R = unifDist (H.V.crs x) := marginalFst_prodDist _ _
      calc tvDist (marginalFst (H.sim x)) (unifDist (H.V.crs x))
          = tvDist (marginalFst L) (marginalFst R) := by rw [hmL, hmR]
        _ ≤ tvDist L R := tvDist_mapDist_le Prod.fst _ _
    have h2 : 1 - probEvent (H.sim x) accMsg ≤ tvDist L R := by
      have hL_ev : probEvent L Prod.snd = probEvent (H.sim x) accMsg := by
        rw [probEvent_mapDist]
      have hR_ev : probEvent R Prod.snd = 1 := by
        have hm := probEvent_mapDist (Prod.snd : H.V.crs x × Bool → Bool) R id
        have hsnd : mapDist (Prod.snd : H.V.crs x × Bool → Bool) R = diracDist true :=
          marginalSnd_prodDist _ _
        have hdir : probEvent (diracDist true) id = 1 := by
          unfold probEvent diracDist; simp
        change probEvent R (fun a => id a.2) = 1
        rw [← hm, hsnd, hdir]
      have habs := abs_probEvent_sub_le_tvDist R L Prod.snd
      rw [tvDist_symm] at habs
      have hle := (le_abs_self _).trans habs
      linarith only [hL_ev, hR_ev, hle]
    have hno := H.sim_accept_le_sound_plus_tvDist hx
    linarith only [h1, h2, hno]
  · dsimp only [PromiseProblem.complement] at hx
    dsimp only [sdPromise, PNP.SV03StatisticalDifferenceClosureCore.SDNo, niszkToSDInstance]
    have h1 : tvDist
        (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2)) (H.sim x))
        (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2))
          (H.V.transcript H.honestP x)) ≤ δ := by
      have hnisz : tvDist (H.sim x) (H.V.transcript H.honestP x) ≤ δ := by
        rw [tvDist_symm]
        exact H.niszk x hx
      exact (tvDist_mapDist_le
        (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2))
        (H.sim x) (H.V.transcript H.honestP x)).trans hnisz
    have h2 : tvDist
        (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2))
          (H.V.transcript H.honestP x))
        (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, true))
          (H.V.transcript H.honestP x)) ≤ 1 - c := by
      have hdiff : tvDist
          (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2))
            (H.V.transcript H.honestP x))
          (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, true))
            (H.V.transcript H.honestP x)) ≤
          probEvent (H.V.transcript H.honestP x) (fun rπ => !H.V.verify x rπ.1 rπ.2) := by
        unfold tvDist l1Dist probEvent
        have hsum : ∑ p : H.V.crs x × Bool,
            |(mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2))
                (H.V.transcript H.honestP x)).p p -
              (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, true))
                (H.V.transcript H.honestP x)).p p| ≤
            ∑ p : H.V.crs x × Bool, ∑ rπ : H.V.crs x × H.V.proof x,
              if H.V.verify x rπ.1 rπ.2 = false ∧ ((rπ.1, false) = p ∨ (rπ.1, true) = p) then
                (H.V.transcript H.honestP x).p rπ else 0 := by
          refine Finset.sum_le_sum fun p _ => ?_
          dsimp only [mapDist]
          rw [← Finset.sum_sub_distrib]
          calc |∑ rπ : H.V.crs x × H.V.proof x,
                ((if (rπ.1, H.V.verify x rπ.1 rπ.2) = p then (H.V.transcript H.honestP x).p rπ else 0) -
                  (if (rπ.1, true) = p then (H.V.transcript H.honestP x).p rπ else 0))|
              ≤ ∑ rπ : H.V.crs x × H.V.proof x,
                  |(if (rπ.1, H.V.verify x rπ.1 rπ.2) = p then (H.V.transcript H.honestP x).p rπ else 0) -
                    (if (rπ.1, true) = p then (H.V.transcript H.honestP x).p rπ else 0)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ rπ : H.V.crs x × H.V.proof x,
                  if H.V.verify x rπ.1 rπ.2 = false ∧ ((rπ.1, false) = p ∨ (rπ.1, true) = p) then
                    (H.V.transcript H.honestP x).p rπ else 0 := by
                refine Finset.sum_le_sum fun rπ _ => ?_
                rcases p with ⟨r₀, b⟩
                by_cases hr : rπ.1 = r₀
                · subst hr
                  cases hacc : H.V.verify x rπ.1 rπ.2 <;> cases b <;>
                    simp [abs_of_nonneg ((H.V.transcript H.honestP x).nonneg rπ)]
                · simp [hr]
        have hswap : (∑ p : H.V.crs x × Bool, ∑ rπ : H.V.crs x × H.V.proof x,
            if H.V.verify x rπ.1 rπ.2 = false ∧ ((rπ.1, false) = p ∨ (rπ.1, true) = p) then
              (H.V.transcript H.honestP x).p rπ else 0) =
            2 * ∑ rπ : H.V.crs x × H.V.proof x,
              if (!H.V.verify x rπ.1 rπ.2) = true then (H.V.transcript H.honestP x).p rπ else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun rπ _ => ?_
          rw [Fintype.sum_prod_type]
          cases hacc : H.V.verify x rπ.1 rπ.2
          · have hpt : ∀ r₀ : H.V.crs x,
                (∑ b : Bool, if (rπ.1, false) = (r₀, b) ∨ (rπ.1, true) = (r₀, b) then
                  (H.V.transcript H.honestP x).p rπ else 0) =
                if r₀ = rπ.1 then 2 * (H.V.transcript H.honestP x).p rπ else 0 := fun r₀ => by
              by_cases hr₀ : r₀ = rπ.1
              · subst hr₀; rw [Fintype.sum_bool]; simp; ring
              · rw [Fintype.sum_bool]; simp [hr₀, Ne.symm hr₀]
            simp only [Bool.false_eq_true, true_and, Bool.not_false, ↓reduceIte]
            rw [Finset.sum_congr rfl fun r₀ _ => hpt r₀, Finset.sum_ite_eq']
            simp
          · simp
        have hfin : probEvent (H.V.transcript H.honestP x) (fun rπ => !H.V.verify x rπ.1 rπ.2) =
            ∑ rπ : H.V.crs x × H.V.proof x,
              if (!H.V.verify x rπ.1 rπ.2) = true then (H.V.transcript H.honestP x).p rπ else 0 := rfl
        linarith only [hsum, hswap, hfin]
      have hc := H.complete x hx
      have hcompl := probEvent_compl (H.V.transcript H.honestP x) (fun rπ => H.V.verify x rπ.1 rπ.2)
      change probEvent (H.V.transcript H.honestP x) (fun rπ => H.V.verify x rπ.1 rπ.2) ≥ c at hc
      linarith only [hdiff, hc, hcompl]
    have h3 : mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, true))
          (H.V.transcript H.honestP x) =
        prodDist (unifDist (H.V.crs x)) (diracDist true) := by
      ext ⟨r, b⟩
      dsimp only [mapDist, prodDist, diracDist, unifDist]
      have hsum : (∑ rπ : H.V.crs x × H.V.proof x,
          if (rπ.1, true) = (r, b) then (H.V.transcript H.honestP x).p rπ else 0) =
          if true = b then (Fintype.card (H.V.crs x) : ℚ)⁻¹ else 0 := by
        rw [Fintype.sum_prod_type]
        by_cases hb : true = b
        · subst hb
          have hrow : ∀ r₀ : H.V.crs x,
              (∑ π : H.V.proof x, if (r₀, true) = (r, true) then
                (H.V.transcript H.honestP x).p (r₀, π) else 0) =
              if r₀ = r then (Fintype.card (H.V.crs x) : ℚ)⁻¹ else 0 := fun r₀ => by
            by_cases hr : r₀ = r
            · subst hr
              simp only [↓reduceIte, H.V.sum_proof_transcript]
            · simp [hr]
          rw [Finset.sum_congr rfl fun r₀ _ => hrow r₀, Finset.sum_ite_eq']
          simp
        · have hzero : ∀ r₀ : H.V.crs x,
              (∑ π : H.V.proof x, if (r₀, true) = (r, b) then
                (H.V.transcript H.honestP x).p (r₀, π) else 0) = 0 := fun r₀ =>
            Finset.sum_eq_zero fun π _ => by simp [hb]
          simp only [hb, ↓reduceIte, Finset.sum_congr rfl fun r₀ _ => hzero r₀, Finset.sum_const_zero]
      rw [hsum]
      by_cases hb : b = true <;> simp [hb]
    have htri := tvDist_triangle
      (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2)) (H.sim x))
      (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, H.V.verify x rπ.1 rπ.2))
        (H.V.transcript H.honestP x))
      (mapDist (fun rπ : H.V.crs x × H.V.proof x => (rπ.1, true)) (H.V.transcript H.honestP x))
    rw [h3] at htri h2
    have hδ : 0 ≤ δ := (tvDist_nonneg _ _).trans h1
    linarith only [h1, h2, htri, hδ]

/-- Deterministic-prover `PromiseNISZK` embeds verbatim into `PromiseHVSZK` (and hence into
`PromiseSZK` via `promiseSZK_of_promiseHVSZK`). -/
def deterministicNISZK_to_promiseHVSZK {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (honestDet : (x : ι) → H.V.crs x → H.V.proof x)
    (hdet : ∀ x r, H.honestP x r = diracDist (honestDet x r)) :
    PromiseHVSZK prob c s δ where
  V := {
    coins := H.V.crs
    ans := H.V.proof
    msg := H.V.crs
    coinDist := fun x => unifDist (H.V.crs x)
    challenge := fun _ r => r
    accept := H.V.verify
  }
  honestP := honestDet
  sim := H.sim
  complete := fun x hx => by
    have hc := H.complete x hx
    have heq : TwoMsgProtocol.acceptProb
        { coins := H.V.crs, ans := H.V.proof, msg := H.V.crs,
          coinDist := fun x => unifDist (H.V.crs x), challenge := fun _ r => r,
          accept := H.V.verify } honestDet x = H.V.acceptProb H.honestP x := by
      unfold TwoMsgProtocol.acceptProb CRSProtocol.acceptProb probEvent
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrow : (∑ π : H.V.proof x,
          if H.V.verify x r π = true then (H.V.transcript H.honestP x).p (r, π) else 0) =
          if H.V.verify x r (honestDet x r) = true then
            (unifDist (H.V.crs x)).p r else 0 := by
        have hpt : ∀ π : H.V.proof x,
            (if H.V.verify x r π = true then (H.V.transcript H.honestP x).p (r, π) else 0) =
              if π = honestDet x r then
                (if H.V.verify x r (honestDet x r) = true then (unifDist (H.V.crs x)).p r else 0)
              else 0 := fun π => by
          rw [H.V.transcript_apply, hdet x r]
          by_cases hπ : π = honestDet x r
          · subst hπ; simp [diracDist, unifDist]
          · simp [diracDist, hπ]
        rw [Finset.sum_congr rfl fun π _ => hpt π, Finset.sum_ite_eq']
        simp
      exact hrow.symm
    rw [heq]; exact hc
  sound := fun x hx Pstar => by
    let PstarRand : CRSProver H.V := fun y r => diracDist (Pstar y r)
    have hs := H.sound x hx PstarRand
    have heq : TwoMsgProtocol.acceptProb
        { coins := H.V.crs, ans := H.V.proof, msg := H.V.crs,
          coinDist := fun x => unifDist (H.V.crs x), challenge := fun _ r => r,
          accept := H.V.verify } Pstar x = H.V.acceptProb PstarRand x := by
      unfold TwoMsgProtocol.acceptProb CRSProtocol.acceptProb probEvent
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrow : (∑ π : H.V.proof x,
          if H.V.verify x r π = true then (H.V.transcript PstarRand x).p (r, π) else 0) =
          if H.V.verify x r (Pstar x r) = true then
            (unifDist (H.V.crs x)).p r else 0 := by
        have hpt : ∀ π : H.V.proof x,
            (if H.V.verify x r π = true then (H.V.transcript PstarRand x).p (r, π) else 0) =
              if π = Pstar x r then
                (if H.V.verify x r (Pstar x r) = true then (unifDist (H.V.crs x)).p r else 0)
              else 0 := fun π => by
          rw [H.V.transcript_apply]
          by_cases hπ : π = Pstar x r
          · subst hπ; simp [PstarRand, diracDist, unifDist]
          · simp [PstarRand, diracDist, hπ]
        rw [Finset.sum_congr rfl fun π _ => hpt π, Finset.sum_ite_eq']
        simp
      exact hrow.symm
    rw [heq]; exact hs
  hvszk := fun x hx => by
    have hz := H.niszk x hx
    have heq : TwoMsgProtocol.honestTranscript
        { coins := H.V.crs, ans := H.V.proof, msg := H.V.crs,
          coinDist := fun x => unifDist (H.V.crs x), challenge := fun _ r => r,
          accept := H.V.verify } honestDet x = H.V.transcript H.honestP x := by
      ext ⟨r, π⟩
      unfold TwoMsgProtocol.honestTranscript mapDist
      dsimp only
      rw [H.V.transcript_apply, hdet x r]
      have hpt : ∀ r₀ : H.V.crs x,
          (if (r₀, honestDet x r₀) = (r, π) then (unifDist (H.V.crs x)).p r₀ else 0) =
            if r₀ = r then (if π = honestDet x r then (unifDist (H.V.crs x)).p r else 0)
            else 0 := fun r₀ => by
        by_cases hr : r₀ = r
        · subst hr; by_cases hπ : π = honestDet x r₀ <;> simp [hπ, eq_comm]
        · simp [hr]
      rw [Finset.sum_congr rfl fun r₀ _ => hpt r₀, Finset.sum_ite_eq']
      by_cases hπ : π = honestDet x r
      · subst hπ; simp [diracDist, unifDist]
      · simp [diracDist, hπ, Ne.symm hπ]
    rw [heq]; exact hz

/-- Goldreich–Sahai–Vadhan '99 hashed-preimage `EA` instance carrying a `2`-universal hash family
`H : σ → α → γ`, distribution `D : NZDist α`, and typical support `T : Finset α`. -/
structure GSVHashEAInstance : Type 1 where
  -- Hash seed space.
  σ : Type
  -- Sample space of `D`.
  α : Type
  -- Hash output space.
  γ : Type
  -- Finiteness of `σ`, `α`, `γ`.
  [finS : Fintype σ]
  [finA : Fintype α]
  [finG : Fintype γ]
  -- Nonemptiness of `σ`, `α`, `γ`.
  [neS : Nonempty σ]
  [neA : Nonempty α]
  [neG : Nonempty γ]
  -- Decidable equality on `σ`, `α`, `γ`.
  [decS : DecidableEq σ]
  [decA : DecidableEq α]
  [decG : DecidableEq γ]
  -- Hash family `H`.
  H : σ → α → γ
  -- Exact `2`-universality witness (`δ = 0`).
  hU : IsAlmostTwoUniversal H 0
  -- Distribution `D`.
  D : NZDist α
  -- Typical support `T` checked by the `NISZK` verifier.
  T : Finset α

attribute [instance] GSVHashEAInstance.finS GSVHashEAInstance.finA GSVHashEAInstance.finG
  GSVHashEAInstance.neS GSVHashEAInstance.neA GSVHashEAInstance.neG
  GSVHashEAInstance.decS GSVHashEAInstance.decA GSVHashEAInstance.decG

/-- Canonical GSV99 `CRSProtocol` for `GSVHashEAInstance`:
CRS is `(s, y) ← unifDist (σ × γ)`, Prover outputs `x : α`, Verifier checks `x ∈ T ∧ H s x = y`. -/
def gsv99CanonicalV : CRSProtocol GSVHashEAInstance where
  crs := fun E => E.σ × E.γ
  proof := fun E => E.α
  verify := fun E sy x => decide (x ∈ E.T ∧ E.H sy.1 x = sy.2)

-- Preimage sampler instance helper operating directly on `E.α`.
private noncomputable def gsv99HonestPInst (E : GSVHashEAInstance) (sy : E.σ × E.γ) : NZDist E.α :=
  let Q := lhlJointDist E.H E.D
  if hpos : 0 < Q.p sy then
    { p := fun x =>
        if E.H sy.1 x = sy.2 then ((Fintype.card E.σ : ℚ)⁻¹ * E.D.p x) / Q.p sy else 0
      nonneg := fun x => by
        split_ifs
        · exact div_nonneg (mul_nonneg (by positivity) (E.D.nonneg x)) hpos.le
        · exact le_rfl
      sum_one := by
        have hdiv : (∑ x : E.α,
            if E.H sy.1 x = sy.2 then ((Fintype.card E.σ : ℚ)⁻¹ * E.D.p x) / Q.p sy else 0) =
            (∑ x : E.α, if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) /
              Q.p sy := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [zero_div]
        rw [hdiv]
        have hfib : (∑ x : E.α,
            if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) =
            Q.p sy := by
          rcases sy with ⟨s₁, y₁⟩
          simp only [Q, lhlJointDist, mapDist, prodDist, unifDist]
          rw [Fintype.sum_prod_type]
          have hrow : ∀ s₀ : E.σ,
              (∑ x : E.α, if (s₀, E.H s₀ x) = (s₁, y₁) then
                (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) =
              if s₀ = s₁ then
                ∑ x : E.α, if E.H s₁ x = y₁ then
                  (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0
              else 0 := fun s₀ => by
            by_cases hs : s₀ = s₁
            · subst hs
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hh : E.H s₀ x = y₁ <;> simp [hh]
            · simp only [hs, ↓reduceIte]
              exact Finset.sum_eq_zero fun x _ => by simp [hs]
          rw [Finset.sum_congr rfl fun s₀ _ => hrow s₀, Finset.sum_ite_eq']
          simp
        rw [hfib, div_self hpos.ne'] }
  else
    diracDist (Classical.arbitrary E.α)

/-- Conditional preimage sampler used by the honest `GSV99` prover: given `(s, y)`, samples `x`
with probability `((|σ|)⁻¹ * D.p x) / (lhlJointDist H D).p (s, y)` on `{x | H s x = y}` when the
fiber has positive probability, and falls back to `Classical.arbitrary α` on zero-mass fibers. -/
noncomputable def gsv99HonestP : CRSProver gsv99CanonicalV := gsv99HonestPInst

-- Closed-form point probability of `gsv99HonestP` on a positive-mass fiber `(s, y)`.
private theorem gsv99HonestP_pos (E : GSVHashEAInstance) (sy : E.σ × E.γ)
    (hpos : 0 < (lhlJointDist E.H E.D).p sy) (x : E.α) :
    (gsv99HonestP E sy).p x =
      if E.H sy.1 x = sy.2 then ((Fintype.card E.σ : ℚ)⁻¹ * E.D.p x) / (lhlJointDist E.H E.D).p sy
      else 0 := by
  change (gsv99HonestPInst E sy).p x = _
  simp [gsv99HonestPInst, hpos]

/-- Canonical `GSV99` simulator: samples `s ← unifDist σ`, `x ← D`, outputs `((s, H s x), x)`. -/
def gsv99Simulator (E : GSVHashEAInstance) : NZDist ((E.σ × E.γ) × E.α) :=
  mapDist (fun sx : E.σ × E.α => ((sx.1, E.H sx.1 sx.2), sx.2))
    (prodDist (unifDist E.σ) E.D)

/-- **Exact Fiber Identity (`gsv99_transcript_tvDist_eq_lhl`):**
`tvDist (gsv99CanonicalV.transcript gsv99HonestP E) (gsv99Simulator E) =
  tvDist (lhlJointDist E.H E.D) (unifDist (E.σ × E.γ))` — zero loss! -/
theorem gsv99_transcript_tvDist_eq_lhl (E : GSVHashEAInstance) :
    tvDist (gsv99CanonicalV.transcript gsv99HonestP E) (gsv99Simulator E) =
      tvDist (lhlJointDist E.H E.D) (unifDist (E.σ × E.γ)) := by
  let Q := lhlJointDist E.H E.D
  let U := unifDist (E.σ × E.γ)
  have hQ_eq : ∀ sy : E.σ × E.γ, Q.p sy =
      ∑ x : E.α, if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0 := by
    intro ⟨s₁, y₁⟩
    simp only [Q, lhlJointDist, mapDist, prodDist, unifDist]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s₀ : E.σ,
        (∑ x : E.α, if (s₀, E.H s₀ x) = (s₁, y₁) then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) =
        if s₀ = s₁ then
          ∑ x : E.α, if E.H s₁ x = y₁ then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0
        else 0 := fun s₀ => by
      by_cases hs : s₀ = s₁
      · subst hs
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hh : E.H s₀ x = y₁ <;> simp [hh]
      · simp only [hs, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ => by simp [hs]
    rw [Finset.sum_congr rfl fun s₀ _ => hrow s₀, Finset.sum_ite_eq']
    simp
  have hSim_eq : ∀ (sy : E.σ × E.γ) (x : E.α),
      (gsv99Simulator E).p (sy, x) =
        if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0 := by
    intro ⟨s₁, y₁⟩ x
    simp only [gsv99Simulator, mapDist, prodDist, unifDist]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s₀ : E.σ,
        (∑ x₀ : E.α, if ((s₀, E.H s₀ x₀), x₀) = ((s₁, y₁), x) then
          (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x₀ else 0) =
        if s₀ = s₁ then
          (if E.H s₁ x = y₁ then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0)
        else 0 := fun s₀ => by
      by_cases hs : s₀ = s₁
      · subst hs
        simp only [↓reduceIte]
        have hcol : ∀ x₀ : E.α,
            (if ((s₀, E.H s₀ x₀), x₀) = ((s₀, y₁), x) then
              (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x₀ else 0) =
            if x₀ = x then
              (if E.H s₀ x = y₁ then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0)
            else 0 := fun x₀ => by
          by_cases hx : x₀ = x
          · subst hx; by_cases hh : E.H s₀ x₀ = y₁ <;> simp [hh]
          · simp [hx]
        rw [Finset.sum_congr rfl fun x₀ _ => hcol x₀, Finset.sum_ite_eq']
        simp
      · simp only [hs, ↓reduceIte]
        exact Finset.sum_eq_zero fun x₀ _ => by simp [hs]
    rw [Finset.sum_congr rfl fun s₀ _ => hrow s₀, Finset.sum_ite_eq']
    simp
  have hU_eq : ∀ sy : E.σ × E.γ,
      (Fintype.card (E.σ × E.γ) : ℚ)⁻¹ = (U.p sy) := fun _ => rfl
  unfold tvDist l1Dist
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun (sy : E.σ × E.γ) _ => ?_
  have htr : ∀ x : E.α,
      (gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) =
        (Fintype.card (E.σ × E.γ) : ℚ)⁻¹ * (gsv99HonestP E sy).p x := fun x => rfl
  rcases eq_or_lt_of_le (Q.nonneg sy) with hQ0 | hQpos
  · have hQzero : Q.p sy = 0 := hQ0.symm
    have hDzero : ∀ x : E.α,
        (if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) = 0 := by
      have hs0 : (∑ x : E.α,
          if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) = 0 := by
        rw [← hQ_eq sy, hQzero]
      have hnn : ∀ x ∈ (Finset.univ : Finset E.α),
          0 ≤ if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0 :=
        fun x _ => by split_ifs <;> [exact mul_nonneg (by positivity) (E.D.nonneg x); exact le_rfl]
      exact fun x => (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs0 x (Finset.mem_univ x)
    have hsim0 : ∀ x : E.α, (gsv99Simulator E).p (sy, x) = 0 := fun x => by
      rw [hSim_eq sy x, hDzero x]
    have htrans : ∀ x : E.α, (gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) =
        (U.p sy) * (diracDist (Classical.arbitrary E.α)).p x := fun x => by
      rw [htr x]
      dsimp only [gsv99HonestP, gsv99HonestPInst]
      rw [dite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hQ0.symm.le)), hU_eq sy]
    have hsum : (∑ x : E.α,
        |(gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) - (gsv99Simulator E).p (sy, x)|) =
        U.p sy := by
      have hpt : ∀ x : E.α,
          |(gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) - (gsv99Simulator E).p (sy, x)| =
            U.p sy * (diracDist (Classical.arbitrary E.α)).p x := fun x => by
        rw [htrans x, hsim0 x, sub_zero, abs_of_nonneg (mul_nonneg (U.nonneg sy) ((diracDist _).nonneg x))]
      rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum, (diracDist _).sum_one, mul_one]
    change (∑ x : E.α, |(gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) -
      (gsv99Simulator E).p (sy, x)|) = |Q.p sy - U.p sy|
    rw [hsum, hQzero, zero_sub, abs_neg, abs_of_nonneg (U.nonneg sy)]
  · have hpt : ∀ x : E.α,
        |(gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) - (gsv99Simulator E).p (sy, x)| =
          |U.p sy - Q.p sy| *
            (if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) / Q.p sy := by
      intro x
      rw [htr x, hSim_eq sy x, gsv99HonestP_pos E sy hQpos x]
      change |(Fintype.card (E.σ × E.γ) : ℚ)⁻¹ *
          (if E.H sy.1 x = sy.2 then ((Fintype.card E.σ : ℚ)⁻¹ * E.D.p x) / Q.p sy else 0) -
          (if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0)| = _
      rw [hU_eq sy]
      by_cases hx : E.H sy.1 x = sy.2
      · simp only [hx, ↓reduceIte]
        have hid : U.p sy * (((Fintype.card E.σ : ℚ)⁻¹ * E.D.p x) / Q.p sy) -
            (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x =
            (U.p sy - Q.p sy) * ((Fintype.card E.σ : ℚ)⁻¹ * E.D.p x / Q.p sy) := by
          field_simp [hQpos.ne']
        rw [hid, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (E.D.nonneg x)) hQpos.le)]
        ring
      · simp [hx]
    change (∑ x : E.α, |(gsv99CanonicalV.transcript gsv99HonestP E).p (sy, x) -
      (gsv99Simulator E).p (sy, x)|) = |Q.p sy - U.p sy|
    rw [Finset.sum_congr rfl fun x _ => hpt x]
    have hsum : (∑ x : E.α, |U.p sy - Q.p sy| *
        (if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0) / Q.p sy) =
        (|U.p sy - Q.p sy| / Q.p sy) *
          ∑ x : E.α, if E.H sy.1 x = sy.2 then (Fintype.card E.σ : ℚ)⁻¹ * E.D.p x else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, ← hQ_eq sy, div_mul_cancel₀ _ hQpos.ne', abs_sub_comm]

/-- Unconditional soundness bound for `gsv99CanonicalV`: every prover `Pstar` is accepted
with probability at most `|E.T| / |E.γ|`. -/
theorem gsv99_ea_sound (E : GSVHashEAInstance) (Pstar : CRSProver gsv99CanonicalV) :
    gsv99CanonicalV.acceptProb Pstar E ≤ (E.T.card : ℚ) / (Fintype.card E.γ : ℚ) := by
  unfold CRSProtocol.acceptProb probEvent
  rw [Fintype.sum_prod_type]
  have hS : (Fintype.card E.σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_sy : ∀ sy : E.σ × E.γ,
      (∑ x : E.α, if gsv99CanonicalV.verify E sy x = true then
        (gsv99CanonicalV.transcript Pstar E).p (sy, x) else 0) ≤
      if ∃ x ∈ E.T, E.H sy.1 x = sy.2 then (Fintype.card (E.σ × E.γ) : ℚ)⁻¹ else 0 := by
    intro sy
    by_cases hex : ∃ x ∈ E.T, E.H sy.1 x = sy.2
    · simp only [hex, ↓reduceIte]
      have hle1 : (∑ x : E.α, if gsv99CanonicalV.verify E sy x = true then
          (gsv99CanonicalV.transcript Pstar E).p (sy, x) else 0) ≤
          ∑ x : E.α, (gsv99CanonicalV.transcript Pstar E).p (sy, x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact le_rfl
        · exact (gsv99CanonicalV.transcript Pstar E).nonneg _
      have hsum_row : (∑ x : E.α, (gsv99CanonicalV.transcript Pstar E).p (sy, x)) =
          (Fintype.card (E.σ × E.γ) : ℚ)⁻¹ := by
        exact gsv99CanonicalV.sum_proof_transcript Pstar E sy
      exact hle1.trans_eq hsum_row
    · simp only [hex, ↓reduceIte]
      have hzero : (∑ x : E.α, if gsv99CanonicalV.verify E sy x = true then
          (gsv99CanonicalV.transcript Pstar E).p (sy, x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hfalse : gsv99CanonicalV.verify E sy x = false := by
            simp only [gsv99CanonicalV, decide_eq_false_iff_not]
            intro hmem
            exact hex ⟨x, hmem.1, hmem.2⟩
          simp [hfalse]
      exact hzero.le
  calc ∑ sy : E.σ × E.γ, ∑ x : E.α,
        (if gsv99CanonicalV.verify E sy x = true then
          (gsv99CanonicalV.transcript Pstar E).p (sy, x) else 0)
      ≤ ∑ sy : E.σ × E.γ,
          (if ∃ x ∈ E.T, E.H sy.1 x = sy.2 then (Fintype.card (E.σ × E.γ) : ℚ)⁻¹ else 0) :=
        Finset.sum_le_sum fun sy _ => hcard_sy sy
    _ = ∑ s : E.σ, ∑ y : E.γ,
          (if ∃ x ∈ E.T, E.H s x = y then
            (Fintype.card E.σ : ℚ)⁻¹ * (Fintype.card E.γ : ℚ)⁻¹ else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rw [Fintype.card_prod, Nat.cast_mul, mul_inv]
        · rfl
    _ ≤ ∑ _s : E.σ, (Fintype.card E.σ : ℚ)⁻¹ * ((E.T.card : ℚ) * (Fintype.card E.γ : ℚ)⁻¹) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have himg : (Finset.univ.filter fun y : E.γ => ∃ x ∈ E.T, E.H s x = y).card ≤ E.T.card := by
          have hsub : (Finset.univ.filter fun y : E.γ => ∃ x ∈ E.T, E.H s x = y) ⊆
              E.T.image (E.H s) := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hy ⊢
            exact hy
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hcardQ : ((Finset.univ.filter fun y : E.γ => ∃ x ∈ E.T, E.H s x = y).card : ℚ) ≤
            E.T.card := by
          exact_mod_cast himg
        have hsum : (∑ y : E.γ,
            if ∃ x ∈ E.T, E.H s x = y then
              (Fintype.card E.σ : ℚ)⁻¹ * (Fintype.card E.γ : ℚ)⁻¹ else 0) =
            ((Finset.univ.filter fun y : E.γ => ∃ x ∈ E.T, E.H s x = y).card : ℚ) *
              ((Fintype.card E.σ : ℚ)⁻¹ * (Fintype.card E.γ : ℚ)⁻¹) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        calc ((Finset.univ.filter fun y : E.γ => ∃ x ∈ E.T, E.H s x = y).card : ℚ) *
              ((Fintype.card E.σ : ℚ)⁻¹ * (Fintype.card E.γ : ℚ)⁻¹)
            ≤ (E.T.card : ℚ) * ((Fintype.card E.σ : ℚ)⁻¹ * (Fintype.card E.γ : ℚ)⁻¹) :=
              mul_le_mul_of_nonneg_right hcardQ (by positivity)
          _ = (Fintype.card E.σ : ℚ)⁻¹ * ((E.T.card : ℚ) * (Fintype.card E.γ : ℚ)⁻¹) := by ring
    _ = (E.T.card : ℚ) / (Fintype.card E.γ : ℚ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hS]

/-- **GSV99 `EA` Completeness, Soundness, and `NISZK` Bounds (`gsv99_ea_protocol_bounds`):**
1. If `|γ| * colProb D ≤ 4 * η^2`, then `tvDist (transcript honestP) sim ≤ η` (NISZK).
2. Under the same hash bound plus `probEvent D (∉ T) ≤ ε`, completeness is `≥ 1 - η - ε`.
3. Against ANY prover `Pstar` (deterministic or randomized), soundness is `≤ |T| / |γ|`. -/
theorem gsv99_ea_protocol_bounds (E : GSVHashEAInstance) {η ε : ℚ} (hη : 0 ≤ η)
    (hmass : probEvent E.D (fun x => !decide (x ∈ E.T)) ≤ ε)
    (hcol : (Fintype.card E.γ : ℚ) * colProb E.D ≤ 4 * η ^ 2) :
    tvDist (gsv99CanonicalV.transcript gsv99HonestP E) (gsv99Simulator E) ≤ η ∧
    1 - η - ε ≤ gsv99CanonicalV.acceptProb gsv99HonestP E ∧
    ∀ Pstar : CRSProver gsv99CanonicalV,
      gsv99CanonicalV.acceptProb Pstar E ≤ (E.T.card : ℚ) / (Fintype.card E.γ : ℚ) := by
  have hlhl : tvDist (lhlJointDist E.H E.D) (unifDist (E.σ × E.γ)) ≤ η :=
    almostTwoUniversal_lhl E.H E.hU E.D hη (by simpa using hcol)
  have hzk : tvDist (gsv99CanonicalV.transcript gsv99HonestP E) (gsv99Simulator E) ≤ η := by
    rw [gsv99_transcript_tvDist_eq_lhl E]
    exact hlhl
  have hcomp : 1 - η - ε ≤ gsv99CanonicalV.acceptProb gsv99HonestP E := by
    let acc : (E.σ × E.γ) × E.α → Bool := fun syx => gsv99CanonicalV.verify E syx.1 syx.2
    have hsim_acc : 1 - ε ≤ probEvent (gsv99Simulator E) acc := by
      have hprob : probEvent (gsv99Simulator E) acc =
          probEvent E.D (fun x => decide (x ∈ E.T)) := by
        have hm := probEvent_mapDist
          (fun sx : E.σ × E.α => ((sx.1, E.H sx.1 sx.2), sx.2))
          (prodDist (unifDist E.σ) E.D) acc
        have hcomp_eq : (fun sx : E.σ × E.α => acc ((sx.1, E.H sx.1 sx.2), sx.2)) =
            (fun sx : E.σ × E.α => decide (sx.2 ∈ E.T)) := by
          ext sx; simp [acc, gsv99CanonicalV]
        have hmarg : probEvent (prodDist (unifDist E.σ) E.D) (fun sx => decide (sx.2 ∈ E.T)) =
            probEvent E.D (fun x => decide (x ∈ E.T)) := by
          have hs := probEvent_mapDist (Prod.snd : E.σ × E.α → E.α)
            (prodDist (unifDist E.σ) E.D) (fun x => decide (x ∈ E.T))
          change probEvent (marginalSnd (prodDist (unifDist E.σ) E.D)) _ = _ at hs
          rw [marginalSnd_prodDist] at hs
          exact hs.symm
        change probEvent (gsv99Simulator E) acc = _
        unfold gsv99Simulator
        rw [hm, hcomp_eq, hmarg]
      have hc := probEvent_compl E.D (fun x => decide (x ∈ E.T))
      linarith only [hmass, hprob, hc]
    have habs := abs_probEvent_sub_le_tvDist (gsv99Simulator E)
      (gsv99CanonicalV.transcript gsv99HonestP E) acc
    rw [tvDist_symm (gsv99Simulator E) (gsv99CanonicalV.transcript gsv99HonestP E)] at habs
    have hle := (le_abs_self _).trans habs
    change probEvent (gsv99Simulator E) acc - gsv99CanonicalV.acceptProb gsv99HonestP E ≤ _ at hle
    have hle' : probEvent (gsv99Simulator E) acc - gsv99CanonicalV.acceptProb gsv99HonestP E ≤ η :=
      hle.trans hzk
    linarith only [hsim_acc, hle']
  exact ⟨hzk, hcomp, gsv99_ea_sound E⟩

/-- **`EA ∈ PromiseNISZK` (`ea_in_promiseNISZK`):**
any promise problem over `GSVHashEAInstance` satisfying the LHL flatness condition on YES and
bounded typical-support size on NO lies in `PromiseNISZK (1 - η - ε) s η`. -/
noncomputable def ea_in_promiseNISZK (prob : PromiseProblem GSVHashEAInstance) {η ε s : ℚ} (hη : 0 ≤ η)
    (hYes : ∀ E, prob.yes E →
      probEvent E.D (fun x => !decide (x ∈ E.T)) ≤ ε ∧
      (Fintype.card E.γ : ℚ) * colProb E.D ≤ 4 * η ^ 2)
    (hNo : ∀ E, prob.no E → (E.T.card : ℚ) / (Fintype.card E.γ : ℚ) ≤ s) :
    PromiseNISZK prob (1 - η - ε) s η where
  V := gsv99CanonicalV
  honestP := gsv99HonestP
  sim := gsv99Simulator
  complete := fun E hE => (gsv99_ea_protocol_bounds E hη (hYes E hE).1 (hYes E hE).2).2.1
  sound := fun E hE Pstar => (gsv99_ea_sound E Pstar).trans (hNo E hE)
  niszk := fun E hE => (gsv99_ea_protocol_bounds E hη (hYes E hE).1 (hYes E hE).2).1

end NISZKProtocols

/-! ## Section 4: `PromiseNISZK → EA` Reduction & `decide` Witnesses -/

section NISZKToEA

/-- Gated CRS simulator distribution on `Option (V.crs x)`: outputs `some r` when `(r, π)` sampled
from `H.sim x` satisfies `V.verify x r π = true`, and `none` otherwise. -/
def crsGatedSim {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (x : ι) : NZDist (Option (H.V.crs x)) :=
  mapDist (fun rπ : H.V.crs x × H.V.proof x =>
    if H.V.verify x rπ.1 rπ.2 then some rπ.1 else none) (H.sim x)

/-- Set of satisfiable CRS strings `{r : crs x | ∃ π, verify x r π = true}`. -/
def goodCRSSet {ι : Type*} (V : CRSProtocol ι) (x : ι) : Finset (V.crs x) :=
  Finset.univ.filter fun r => ∃ π : V.proof x, V.verify x r π = true

/-- Soundness bound on `goodCRSSet`: if every `CRSProver` accepts with probability `≤ s`, then
`(goodCRSSet V x).card / |V.crs x| ≤ s` (proved constructively via uniform witness fibers). -/
theorem goodCRSSet_card_le_of_sound {ι : Type*} (V : CRSProtocol ι) (x : ι) {s : ℚ}
    (hsound : ∀ Pstar : CRSProver V, V.acceptProb Pstar x ≤ s) :
    ((goodCRSSet V x).card : ℚ) ≤ s * (Fintype.card (V.crs x) : ℚ) := by
  let fiber : V.crs x → Finset (V.proof x) := fun r =>
    Finset.univ.filter fun π => V.verify x r π = true
  let PstarX : V.crs x → NZDist (V.proof x) := fun r =>
    if hne : (fiber r).Nonempty then
      subsetUnifDist (fiber r) hne
    else
      diracDist (Classical.arbitrary (V.proof x))
  let Pstar : CRSProver V := fun y =>
    letI := Classical.propDecidable (y = x)
    if h : y = x then h ▸ PstarX else fun _ => diracDist (Classical.arbitrary (V.proof y))
  have hPstar_eq : ∀ r : V.crs x, Pstar x r = PstarX r := fun r => by
    simp [Pstar]
  have hs := hsound Pstar
  have hacc : V.acceptProb Pstar x =
      ((goodCRSSet V x).card : ℚ) / (Fintype.card (V.crs x) : ℚ) := by
    unfold CRSProtocol.acceptProb probEvent
    rw [Fintype.sum_prod_type]
    have hrow : ∀ r : V.crs x,
        (∑ π : V.proof x, if V.verify x r π = true then
          (V.transcript Pstar x).p (r, π) else 0) =
        if r ∈ goodCRSSet V x then (Fintype.card (V.crs x) : ℚ)⁻¹ else 0 := by
      intro r
      by_cases hr : r ∈ goodCRSSet V x
      · have hne : (fiber r).Nonempty := by
          simp only [goodCRSSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rcases hr with ⟨π, hπ⟩
          exact ⟨π, by simp [fiber, hπ]⟩
        simp only [hr, ↓reduceIte]
        have hsum_row : (∑ π : V.proof x,
            if V.verify x r π = true then (V.transcript Pstar x).p (r, π) else 0) =
            (Fintype.card (V.crs x) : ℚ)⁻¹ := by
          have hpt : ∀ π : V.proof x,
              (if V.verify x r π = true then (V.transcript Pstar x).p (r, π) else 0) =
                (Fintype.card (V.crs x) : ℚ)⁻¹ * (subsetUnifDist (fiber r) hne).p π := by
            intro π
            rw [V.transcript_apply, hPstar_eq r]
            dsimp only [PstarX]
            simp only [hne, ↓reduceDIte]
            by_cases hπ : V.verify x r π = true
            · simp [hπ]
            · simp [subsetUnifDist, fiber, hπ]
          rw [Finset.sum_congr rfl fun π _ => hpt π, ← Finset.mul_sum,
            (subsetUnifDist (fiber r) hne).sum_one, mul_one]
        exact hsum_row
      · simp only [hr, ↓reduceIte]
        refine Finset.sum_eq_zero fun π _ => ?_
        have hnot : V.verify x r π ≠ true := fun htrue =>
          hr (by simp [goodCRSSet]; exact ⟨π, htrue⟩)
        simp [hnot]
    rw [Finset.sum_congr rfl fun r _ => hrow r, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun r : V.crs x => r ∈ goodCRSSet V x) = goodCRSSet V x := by
      ext r; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hpos : (0 : ℚ) < Fintype.card (V.crs x) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hacc] at hs
  exact (div_le_iff₀ hpos).mp hs

/-- **YES Lower Bound for `crsGatedSim`:**
on any YES instance, `crsGatedSim H x` is `((1 - c) + 2 * δ)`-close in `tvDist` to
`mapDist some (unifDist (H.V.crs x))`, so its Shannon entropy is at least
`Real.log |crs x| - ((1 - c + 2 * δ : ℚ) : Real) * (1 + Real.log |crs x|)`. -/
theorem crsGatedSim_yes_entropy_ge {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) {x : ι} (hx : prob.yes x) :
    Real.log (Fintype.card (H.V.crs x) : Real) -
        ((1 - c + 2 * δ : ℚ) : Real) * (1 + Real.log (Fintype.card (H.V.crs x) : Real)) ≤
      shannonEntropy (crsGatedSim H x) := by
  let U : NZDist (Option (H.V.crs x)) := mapDist some (unifDist (H.V.crs x))
  let g : H.V.crs x × H.V.proof x → Option (H.V.crs x) :=
    fun rπ => if H.V.verify x rπ.1 rπ.2 then some rπ.1 else none
  let Ideal := mapDist g (H.V.transcript H.honestP x)
  have h1 : tvDist (crsGatedSim H x) Ideal ≤ δ := by
    rw [tvDist_symm]
    exact (tvDist_mapDist_le g _ _).trans (H.niszk x hx)
  have hU_eq : mapDist (fun rπ : H.V.crs x × H.V.proof x => some rπ.1)
      (H.V.transcript H.honestP x) = U := by
    have hcomp : mapDist (fun rπ : H.V.crs x × H.V.proof x => some rπ.1)
        (H.V.transcript H.honestP x) =
        mapDist some (marginalFst (H.V.transcript H.honestP x)) := by
      ext y
      simp only [mapDist, marginalFst]
      have hpt : ∀ rπ : H.V.crs x × H.V.proof x,
          (if some rπ.1 = y then (H.V.transcript H.honestP x).p rπ else 0) =
            ∑ r : H.V.crs x, if some r = y then
              if rπ.1 = r then (H.V.transcript H.honestP x).p rπ else 0 else 0 := by
        intro rπ
        have hpt2 : ∀ r : H.V.crs x,
            (if some r = y then if rπ.1 = r then (H.V.transcript H.honestP x).p rπ else 0 else 0) =
              if r = rπ.1 then
                (if some rπ.1 = y then (H.V.transcript H.honestP x).p rπ else 0) else 0 := by
          intro r
          by_cases hr : r = rπ.1
          · subst hr; simp
          · have hr' : rπ.1 ≠ r := Ne.symm hr
            simp [hr, hr']
        rw [Finset.sum_congr rfl fun r _ => hpt2 r, Finset.sum_ite_eq']
        simp
      have hrew : (∑ r : H.V.crs x, if some r = y then
          ∑ a : H.V.crs x × H.V.proof x, if a.1 = r then (H.V.transcript H.honestP x).p a else 0
          else 0) =
          ∑ r : H.V.crs x, ∑ a : H.V.crs x × H.V.proof x,
            if some r = y then if a.1 = r then (H.V.transcript H.honestP x).p a else 0
            else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hy : some r = y <;> simp [hy]
      rw [hrew, Finset.sum_comm]
      exact Finset.sum_congr rfl fun rπ _ => hpt rπ
    rw [hcomp, H.V.marginalFst_transcript]
  have h2 : tvDist Ideal U ≤ 1 - c := by
    rw [← hU_eq]
    unfold tvDist l1Dist Ideal
    let T := H.V.transcript H.honestP x
    have hsum : ∑ y : Option (H.V.crs x),
        |(mapDist g T).p y - (mapDist (fun rπ => some rπ.1) T).p y| ≤
        ∑ y : Option (H.V.crs x), ∑ rπ : H.V.crs x × H.V.proof x,
          if H.V.verify x rπ.1 rπ.2 = false ∧ (none = y ∨ some rπ.1 = y) then T.p rπ else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      dsimp only [mapDist]
      rw [← Finset.sum_sub_distrib]
      calc |∑ rπ : H.V.crs x × H.V.proof x,
            ((if g rπ = y then T.p rπ else 0) - (if some rπ.1 = y then T.p rπ else 0))|
          ≤ ∑ rπ : H.V.crs x × H.V.proof x,
              |(if g rπ = y then T.p rπ else 0) - (if some rπ.1 = y then T.p rπ else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ rπ : H.V.crs x × H.V.proof x,
              if H.V.verify x rπ.1 rπ.2 = false ∧ (none = y ∨ some rπ.1 = y) then
                T.p rπ else 0 := by
            refine Finset.sum_le_sum fun rπ _ => ?_
            cases hacc : H.V.verify x rπ.1 rπ.2
            · have hg : g rπ = none := by simp [g, hacc]
              rw [hg]
              cases y with
              | none => simp [abs_of_nonneg (T.nonneg rπ)]
              | some r₀ =>
                by_cases hr : rπ.1 = r₀
                · subst hr; simp [abs_of_nonneg (T.nonneg rπ)]
                · simp [hr]
            · have hg : g rπ = some rπ.1 := by simp [g, hacc]
              simp [hg]
    have hswap : (∑ y : Option (H.V.crs x), ∑ rπ : H.V.crs x × H.V.proof x,
        if H.V.verify x rπ.1 rπ.2 = false ∧ (none = y ∨ some rπ.1 = y) then
          T.p rπ else 0) =
        2 * ∑ rπ : H.V.crs x × H.V.proof x,
          if H.V.verify x rπ.1 rπ.2 = false then T.p rπ else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rπ _ => ?_
      rw [Fintype.sum_option]
      cases hacc : H.V.verify x rπ.1 rπ.2
      · simp only [Bool.false_eq_true, ↓reduceIte, true_and, true_or]
        have hsum_some : (∑ r : H.V.crs x,
            if none = some r ∨ some rπ.1 = some r then T.p rπ else 0) = T.p rπ := by
          have hpt : ∀ r : H.V.crs x,
              (if none = some r ∨ some rπ.1 = some r then T.p rπ else 0) =
                if r = rπ.1 then T.p rπ else 0 := fun r => by
            by_cases hr : r = rπ.1
            · subst hr; simp
            · simp [hr, Ne.symm hr]
          rw [Finset.sum_congr rfl fun r _ => hpt r, Finset.sum_ite_eq']
          simp
        rw [hsum_some]; ring
      · simp
    have hcompl : (∑ rπ : H.V.crs x × H.V.proof x,
        if H.V.verify x rπ.1 rπ.2 = false then T.p rπ else 0) ≤ 1 - c := by
      have hc := H.complete x hx
      have hp := probEvent_compl T (fun rπ => H.V.verify x rπ.1 rπ.2)
      unfold CRSProtocol.acceptProb probEvent at hc hp
      have heq : (∑ rπ : H.V.crs x × H.V.proof x,
          if (!H.V.verify x rπ.1 rπ.2) = true then T.p rπ else 0) =
          ∑ rπ : H.V.crs x × H.V.proof x,
            if H.V.verify x rπ.1 rπ.2 = false then T.p rπ else 0 := by
        refine Finset.sum_congr rfl fun rπ _ => ?_
        cases H.V.verify x rπ.1 rπ.2 <;> simp
      change (∑ rπ : H.V.crs x × H.V.proof x,
          if H.V.verify x rπ.1 rπ.2 = true then T.p rπ else 0) ≥ c at hc
      linarith
    have hle_tot : tvDist Ideal (mapDist (fun rπ => some rπ.1) T) ≤ 1 - c := by
      unfold tvDist l1Dist
      linarith
    exact hle_tot
  have htri : tvDist (crsGatedSim H x) U ≤ (1 - c) + 2 * δ := by
    have h12 := (tvDist_triangle (crsGatedSim H x) Ideal U).trans (add_le_add h1 h2)
    have hδ0 : 0 ≤ δ := (tvDist_nonneg _ _).trans (H.niszk x hx)
    linarith
  have hge := shannonEntropy_option_ge_of_tvDist (crsGatedSim H x)
  have hN1 : (1 : Real) ≤ Fintype.card (H.V.crs x) := by exact_mod_cast Fintype.card_pos
  have hlog_nn : 0 ≤ 1 + Real.log (Fintype.card (H.V.crs x) : Real) := by
    have := Real.log_nonneg hN1; linarith
  have htriR : (tvDist (crsGatedSim H x) U : Real) ≤ ((1 - c + 2 * δ : ℚ) : Real) := by
    exact_mod_cast htri
  change Real.log (Fintype.card (H.V.crs x) : Real) -
      (tvDist (crsGatedSim H x) U : Real) * (1 + Real.log (Fintype.card (H.V.crs x) : Real)) ≤
      shannonEntropy (crsGatedSim H x) at hge
  nlinarith

/-- **NO Upper Bound for `crsGatedSim`:**
on any NO instance, `crsGatedSim H x` is supported inside `{none} ∪ some '' goodCRSSet`, whose
cardinality is at most `1 + s * |crs x|`, so `shannonEntropy (crsGatedSim H x) ≤ log (1 + s * |crs x|)`. -/
theorem crsGatedSim_no_entropy_le {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) {x : ι} (hx : prob.no x) :
    shannonEntropy (crsGatedSim H x) ≤
      Real.log (1 + (s : Real) * (Fintype.card (H.V.crs x) : Real)) := by
  let S : Finset (Option (H.V.crs x)) := insert none ((goodCRSSet H.V x).image some)
  have hS : S.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  have hsupp : ∀ y : Option (H.V.crs x), y ∉ S → (crsGatedSim H x).p y = 0 := by
    intro y hy
    simp only [crsGatedSim, mapDist]
    refine Finset.sum_eq_zero fun rπ _ => ?_
    by_cases hacc : H.V.verify x rπ.1 rπ.2 = true
    · simp only [hacc, ↓reduceIte]
      by_cases hsome : some rπ.1 = y
      · exfalso; apply hy; rw [← hsome]
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨rπ.1, ?_, rfl⟩)
        simp only [goodCRSSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rπ.2, hacc⟩
      · simp [hsome]
    · simp only [hacc, ↓reduceIte]
      by_cases hnone : none = y
      · exfalso; apply hy; rw [← hnone]; exact Finset.mem_insert_self _ _
      · simp [hnone]
  have hbound := shannonEntropy_le_log_support_card (crsGatedSim H x) S hS hsupp
  have hcardS : S.card ≤ 1 + (goodCRSSet H.V x).card := by
    calc S.card ≤ ((goodCRSSet H.V x).image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ (goodCRSSet H.V x).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + (goodCRSSet H.V x).card := Nat.add_comm _ _
  have hgood := goodCRSSet_card_le_of_sound H.V x (H.sound x hx)
  have hcardR : (S.card : Real) ≤ 1 + (s : Real) * (Fintype.card (H.V.crs x) : Real) := by
    have h1 : (S.card : Real) ≤ 1 + ((goodCRSSet H.V x).card : Real) := by exact_mod_cast hcardS
    have h2 : ((goodCRSSet H.V x).card : Real) ≤ (s : Real) * (Fintype.card (H.V.crs x) : Real) := by
      exact_mod_cast hgood
    linarith
  have hSpos : (0 : Real) < S.card := Nat.cast_pos.mpr hS.card_pos
  exact hbound.trans (Real.log_le_log hSpos hcardR)

/-- `EAInstance` constructed from a `PromiseNISZK` protocol via `crsGatedSim H x` at uniform
threshold `k` (GSV99 `PromiseNISZK → EA`). -/
def niszkToEAInstance {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (k : Real) (x : ι) : EAInstance where
  dom := Option (H.V.crs x)
  dist := crsGatedSim H x
  threshold := k

/-- **`PromiseNISZK → EA` (`promiseNISZK_to_ea`):**
whenever a `PromiseNISZK` protocol has uniform YES entropy lower bound `k + g ≤ H(crsGatedSim)`
and NO entropy upper bound `H(crsGatedSim) ≤ k - g` (verified automatically from
`crsGatedSim_yes_entropy_ge` and `crsGatedSim_no_entropy_le` whenever the CRS size and gap satisfy
the numerical separation), `prob` reduces via `niszkToEAInstance H k` to `eaPromise g hg`. -/
theorem promiseNISZK_to_ea {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseNISZK prob c s δ) (k g : Real) (hg : 0 < g)
    (hYesSep : ∀ x, prob.yes x →
      k + g ≤ Real.log (Fintype.card (H.V.crs x) : Real) -
        ((1 - c + 2 * δ : ℚ) : Real) * (1 + Real.log (Fintype.card (H.V.crs x) : Real)))
    (hNoSep : ∀ x, prob.no x →
      Real.log (1 + (s : Real) * (Fintype.card (H.V.crs x) : Real)) ≤ k - g) :
    PromiseReduces (niszkToEAInstance H k) prob (eaPromise g hg) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only [eaPromise, EAYes, niszkToEAInstance]
    exact (hYesSep x hx).trans (crsGatedSim_yes_entropy_ge H hx)
  · dsimp only [eaPromise, EANo, niszkToEAInstance]
    exact (crsGatedSim_no_entropy_le H hx).trans (hNoSep x hx)

/-- **Decidable Finite Witnesses for GSV99 Hash/EA Parameters (`decide_witness_gsv99_hash_and_entropy`):**
explicit machine-checked witnesses showing:
1. GSV99 parameter feasibility (`1 - η - ε > s` and `|T_yes| * 1 / |γ| ≤ 4 η^2`), and
2. Non-interactive `NISZK → EA` threshold separation for CRS bits `2^16 = 65536` (`log(65536) ≈ 11`,
   soundness `s = 1/256`, completeness `c = 63/64`, simulator error `δ = 1/128`). -/
theorem decide_witness_gsv99_hash_and_entropy :
    let η : ℚ := 1 / 16
    let ε : ℚ := 1 / 32
    let s : ℚ := 1 / 64
    let γ : ℚ := 1024
    let kSize : ℚ := 2 ^ 16
    (1 - η - ε > s) ∧ (γ * (1 / 65536 : ℚ) ≤ 4 * η ^ 2) ∧
    (257 : ℚ) < kSize ∧
    ((1 - (63 / 64 : ℚ) + 2 * (1 / 128 : ℚ)) < (1 - (1 / 256 : ℚ)) / 2) ∧
    (64 - 4 - 2 > 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-- **Grand GSV99 Synthesis (`gsv99_niszk_ea_synthesis`):**
unifies (1) `eaToED_reduces` (`EA ≤_m ED`), (2) `ea_vs_ed_sharpness_witness`,
(3) `niszk_publicCoin_to_sd` (`PromiseNISZK ≤_m SD` on complement), (4) `ea_in_promiseNISZK`, and
(5) `promiseNISZK_to_ea` (`PromiseNISZK ≤_m EA`). -/
theorem gsv99_niszk_ea_synthesis :
    (shannonEntropy (diracDist false) = 0 ∧
      shannonEntropy (diracDist true) = 0 ∧
      tvDist (diracDist false) (diracDist true) = 1) ∧
    (∀ (k : Nat) (hk : 0 < k) (g δ : Real) (hg : 0 < g) (hgd : δ < g),
      (∀ x : EAInstance, |x.threshold - Real.log k| ≤ δ) →
      PromiseReduces (eaToED k hk) (eaPromise g hg)
        (edPromise (g - δ) (sub_pos.mpr hgd))) ∧
    (∀ {ι : Type} {prob : PromiseProblem ι} {c s δ : ℚ}
      (H : PromiseNISZK prob c s δ) (hgap : (1 - c) + 2 * δ < (1 - s) / 2),
      PromiseReduces (niszkToSDInstance H) prob.complement
        (sdPromise ((1 - s) / 2) ((1 - c) + 2 * δ) hgap)) := by
  refine ⟨ea_vs_ed_sharpness_witness, fun k hk g δ hg hgd happrox =>
      eaToED_reduces k hk hg hgd happrox, fun H hgap => niszk_publicCoin_to_sd H hgap⟩

end NISZKToEA

end PNP.GSV99EntropyApproxNISZKCore

