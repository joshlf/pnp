/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hastad14CircuitCollapseCore
import PNP.Kumar23GC0AndLTFBalanceCore

/-!
# Kumar (2023) Single `G(k) ◦ {AND, OR}_w` Switching Base & `Lemma 30` Expansion

This module provides the subset-bounded decoupling, polarity normalization, unambiguous `DT_w`
block expansion, and single-circuit `G(k) ◦ {AND, OR}_w` switching foundation for Vinayak M. Kumar
(*"Tight Correlation Bounds for Circuits Between AC⁰ and TC⁰"*, CCC 2023,
`https://doi.org/10.4230/LIPIcs.CCC.2023.18`, `ECCC TR23-045`):

1. **`K`-Wise `p`-Bounded Subset Distributions (`Section 1`):**
   - `SubsetBoundedDist n K p` modeling random restrictions `restrictOfSubset Λ x` with
     `Pr[S ⊆ Λ] ≤ p^{|S|}` for all `|S| ≤ K`, exact specialization to `R_p`
     (`rpSubsetBoundedDist`), and the involution decoupling inequality (`decoupled_subset_prob_le`).
2. **Duality Normalization & `Lem 30` Unambiguous `DT_w` Expansion (`Section 2`):**
   - `HybridBaseNode.toCleanOrlike` normalizing `G(k) ◦ {AND, OR}_w` into clean `orlike`
     `G(k) ◦ AND_w` circuits (`CleanOrlikeGK`).
   - `dtToDNF_unambiguous` / `dtToCNF_unambiguous` and `hybrid_gk_of_dt_to_and_or` (`Lem 30`).
3. **Single `G(k) ◦ {AND, OR}_w` Switching Lemma (`Section 3`, `[KUM23-E2]`):**
   - `gc0CDT` (`Alg 1`), `gc0CDT_eval` (`Claim 21`), `PartialStep`, `PartialWitnessTrail`,
     repaired `repairedWitnessSearcher` (`Alg 2`), `SingleCode` (`2^k · (8w)^s`), and `Thm 20`
     (`kumar23_single_switching_subset` / `_rp` / `_hybrid_rp` with `(32pw)^t 2^k`).
-/

namespace PNP.Kumar23SingleSwitchingBase

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Kumar23GC0AndLTFBalanceCore

/-! ## Section 1: `K`-Wise `p`-Bounded Subset Distributions and Involution Decoupling -/

/-- Partial restriction induced by live variable subset `Λ : Finset (Fin n)` and completion
string `x : Fin n → Bool`: coordinates in `Λ` stay `*` (`none`), others are fixed to `x i`. -/
def restrictOfSubset {n : Nat} (Λ : Finset (Fin n)) (x : Fin n → Bool) : Restr n :=
  fun i => if i ∈ Λ then none else some (x i)

/-- The live coordinates of `restrictOfSubset Λ x` are exactly `Λ`. -/
@[simp] theorem liveVars_restrictOfSubset {n : Nat} (Λ : Finset (Fin n)) (x : Fin n → Bool) :
    liveVars (restrictOfSubset Λ x) = Λ := by
  ext i
  simp only [liveVars, restrictOfSubset]
  by_cases hi : i ∈ Λ <;> simp [hi]

/-- The star count of `restrictOfSubset Λ x` equals `Λ.card`. -/
@[simp] theorem stars_restrictOfSubset {n : Nat} (Λ : Finset (Fin n)) (x : Fin n → Bool) :
    stars (restrictOfSubset Λ x) = Λ.card := by
  simp [stars]

/-- A `K`-wise `p`-bounded distribution over subsets `Λ : Finset (Fin n)`. -/
structure SubsetBoundedDist (n K : Nat) (p : ℚ) where
  -- Probability mass assigned to each subset `Λ ⊆ Fin n`.
  prob : Finset (Fin n) → ℚ
  -- Nonnegativity of every subset probability.
  prob_nonneg : ∀ Λ, 0 ≤ prob Λ
  -- Total probability sums to `1`.
  sum_prob : ∑ Λ : Finset (Fin n), prob Λ = 1
  -- `K`-wise `p`-bounded condition on every subset `S` of size `≤ K`.
  k_wise_p_bounded : ∀ S : Finset (Fin n), S.card ≤ K →
    (∑ Λ : Finset (Fin n), if S ⊆ Λ then prob Λ else 0) ≤ p ^ S.card

/-- Probability of event `P : Restr n → Prop` under `(Λ, x)` with `Λ ~ D` and uniform `x`. -/
def subsetRestrProb {n K : Nat} {p : ℚ} (D : SubsetBoundedDist n K p)
    (P : Restr n → Prop) [DecidablePred P] : ℚ :=
  ∑ Λ : Finset (Fin n), D.prob Λ *
    ((∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) / (2 : ℚ) ^ n)

/-- Congruence of `subsetRestrProb` under change of `DecidablePred` instance. -/
theorem subsetRestrProb_congr_decidable {n K : Nat} {p : ℚ} (D : SubsetBoundedDist n K p)
    (P : Restr n → Prop) (d₁ d₂ : DecidablePred P) :
    @subsetRestrProb n K p D P d₁ = @subsetRestrProb n K p D P d₂ := by
  unfold subsetRestrProb
  apply Finset.sum_congr rfl; intro Λ _
  congr 2
  apply Finset.sum_congr rfl; intro x _
  by_cases h : P (restrictOfSubset Λ x) <;> simp [h]

/-- Nonnegativity of `subsetRestrProb`. -/
theorem subsetRestrProb_nonneg {n K : Nat} {p : ℚ} (D : SubsetBoundedDist n K p)
    (P : Restr n → Prop) [DecidablePred P] : 0 ≤ subsetRestrProb D P := by
  unfold subsetRestrProb
  apply Finset.sum_nonneg; intro Λ _
  apply mul_nonneg (D.prob_nonneg Λ)
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg; intro x _
  split_ifs <;> norm_num

/-- Every `subsetRestrProb` is at most `1`. -/
theorem subsetRestrProb_le_one {n K : Nat} {p : ℚ} (D : SubsetBoundedDist n K p)
    (P : Restr n → Prop) [DecidablePred P] : subsetRestrProb D P ≤ 1 := by
  have h2 : (∑ _x : Fin n → Bool, (1 : ℚ)) = (2 : ℚ) ^ n := by
    simp [Finset.sum_const, Fintype.card_bool]
  unfold subsetRestrProb
  calc
    ∑ Λ : Finset (Fin n), D.prob Λ *
        ((∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) / (2 : ℚ) ^ n)
        ≤ ∑ Λ : Finset (Fin n), D.prob Λ * (1 : ℚ) := by
          apply Finset.sum_le_sum; intro Λ _
          apply mul_le_mul_of_nonneg_left _ (D.prob_nonneg Λ)
          rw [div_le_one (by positivity), ← h2]
          apply Finset.sum_le_sum; intro x _
          split_ifs <;> norm_num
    _ = 1 := by simpa only [mul_one] using D.sum_prob

/-- Monotonicity of `subsetRestrProb` under implication. -/
theorem subsetRestrProb_mono {n K : Nat} {p : ℚ} (D : SubsetBoundedDist n K p)
    {P Q : Restr n → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ρ, P ρ → Q ρ) :
    subsetRestrProb D P ≤ subsetRestrProb D Q := by
  unfold subsetRestrProb
  apply Finset.sum_le_sum; intro Λ _
  apply mul_le_mul_of_nonneg_left _ (D.prob_nonneg Λ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro x _
  by_cases hp : P (restrictOfSubset Λ x)
  · simp [hp, hPQ _ hp]
  · by_cases hq : Q (restrictOfSubset Λ x) <;> simp [hp, hq]

/-- Binary union bound for `subsetRestrProb`. -/
theorem subsetRestrProb_union_le {n K : Nat} {p : ℚ} (D : SubsetBoundedDist n K p)
    (P Q : Restr n → Prop) [DecidablePred P] [DecidablePred Q] :
    subsetRestrProb D (fun ρ => P ρ ∨ Q ρ) ≤ subsetRestrProb D P + subsetRestrProb D Q := by
  unfold subsetRestrProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro Λ _
  rw [← mul_add, ← add_div, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (D.prob_nonneg Λ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro x _
  by_cases hp : P (restrictOfSubset Λ x) <;> by_cases hq : Q (restrictOfSubset Λ x) <;>
    simp [hp, hq]

/-- Finite list union bound for `subsetRestrProb`. -/
theorem subsetRestrProb_exists_mem_le {n K : Nat} {p : ℚ} {α : Type}
    (D : SubsetBoundedDist n K p) (l : List α) (P : α → Restr n → Prop)
    [∀ a, DecidablePred (P a)] (B : ℚ) (hB : ∀ a ∈ l, subsetRestrProb D (P a) ≤ B) :
    subsetRestrProb D (fun ρ => ∃ a ∈ l, P a ρ) ≤ (l.length : ℚ) * B := by
  induction l with
  | nil =>
      simp only [List.length_nil, Nat.cast_zero, zero_mul]
      have hz : subsetRestrProb D (fun ρ => ∃ a ∈ ([] : List α), P a ρ) = 0 := by
        unfold subsetRestrProb
        apply Finset.sum_eq_zero; intro Λ _
        simp
      exact le_of_eq hz
  | cons a rest ih =>
      have himp : ∀ ρ, (∃ b ∈ a :: rest, P b ρ) → P a ρ ∨ ∃ b ∈ rest, P b ρ := by
        intro ρ ⟨b, hb, hP⟩
        rcases List.mem_cons.mp hb with rfl | hr
        · exact Or.inl hP
        · exact Or.inr ⟨b, hr, hP⟩
      have h1 := subsetRestrProb_mono D himp
      have h2 := subsetRestrProb_union_le D (P a) (fun ρ => ∃ b ∈ rest, P b ρ)
      have h3 := hB a List.mem_cons_self
      have h4 := ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Product probability weight `p^{|Λ|} (1 - p)^{n - |Λ|}` of a subset `Λ ⊆ Fin n`. -/
def rpSubsetProb (n : Nat) (p : ℚ) (Λ : Finset (Fin n)) : ℚ :=
  p ^ Λ.card * (1 - p) ^ (n - Λ.card)

private theorem rpSubsetProb_eq_prod (n : Nat) (p : ℚ) (Λ : Finset (Fin n)) :
    rpSubsetProb n p Λ = ∏ i : Fin n, if i ∈ Λ then p else 1 - p := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => i ∈ Λ) (f := fun i => if i ∈ Λ then p else 1 - p)).symm
  rw [hsplit]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∈ Λ), (if i ∈ Λ then p else 1 - p) =
      p ^ Λ.card := by
    have hflt : Finset.univ.filter (fun i : Fin n => i ∈ Λ) = Λ := by ext i; simp
    rw [hflt]
    have heq_p : (∏ i ∈ Λ, (if i ∈ Λ then p else 1 - p)) = ∏ _i ∈ Λ, p :=
      Finset.prod_congr rfl (fun i hi => by simp [hi])
    rw [heq_p, Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ Λ), (if i ∈ Λ then p else 1 - p) =
      (1 - p) ^ (n - Λ.card) := by
    have heq_p : (∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ Λ), (if i ∈ Λ then p else 1 - p)) =
        ∏ _i ∈ Finset.univ.filter (fun i => ¬ i ∈ Λ), (1 - p) :=
      Finset.prod_congr rfl (fun i hi => by
        have hm : i ∉ Λ := (Finset.mem_filter.mp hi).2; simp [hm])
    rw [heq_p, Finset.prod_const]
    have hle : Λ.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ Λ
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => i ∈ Λ)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    have hflt : (Finset.univ.filter (fun i : Fin n => i ∈ Λ)).card = Λ.card := by
      have heq : Finset.univ.filter (fun i : Fin n => i ∈ Λ) = Λ := by ext i; simp
      rw [heq]
    have hsub : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ Λ)).card = n - Λ.card := by omega
    rw [hsub]
  rw [h1, h2, rpSubsetProb]

private def subsetIndicatorEquiv (n : Nat) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun Λ i := decide (i ∈ Λ)
  invFun f := Finset.univ.filter (fun i => f i = true)
  left_inv Λ := by ext i; simp
  right_inv f := by funext i; cases h : f i <;> simp [h]

private theorem sum_rpSubsetProb_filter_subset {n : Nat} (p : ℚ) (S : Finset (Fin n)) :
    (∑ Λ : Finset (Fin n), if S ⊆ Λ then rpSubsetProb n p Λ else 0) = p ^ S.card := by
  have hrew : (∑ Λ : Finset (Fin n), if S ⊆ Λ then rpSubsetProb n p Λ else 0) =
      ∑ f : Fin n → Bool,
        ∏ i : Fin n, if i ∈ S then (if f i then p else 0) else (if f i then p else 1 - p) := by
    apply Fintype.sum_equiv (subsetIndicatorEquiv n)
    intro Λ
    simp only [subsetIndicatorEquiv, Equiv.coe_fn_mk, rpSubsetProb_eq_prod]
    by_cases hS : S ⊆ Λ
    · simp only [hS, ↓reduceIte]
      apply Finset.prod_congr rfl; intro i _
      by_cases hiS : i ∈ S
      · have hiL : i ∈ Λ := hS hiS
        simp [hiS, hiL]
      · by_cases hiL : i ∈ Λ <;> simp [hiS, hiL]
    · simp only [hS, ↓reduceIte]
      obtain ⟨i₀, hi₀S, hi₀L⟩ := Finset.not_subset.mp hS
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp [hi₀S, hi₀L]
  rw [hrew]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i ∈ S then (if b then p else 0) else (if b then p else 1 - p))]
  have hprod : ∏ i : Fin n, ∑ b : Bool,
      (if i ∈ S then (if b then p else 0) else (if b then p else 1 - p)) =
      ∏ i : Fin n, if i ∈ S then p else 1 := by
    apply Finset.prod_congr rfl; intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hprod]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => i ∈ S) (f := fun i => if i ∈ S then p else (1 : ℚ))).symm
  rw [hsplit]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∈ S), (if i ∈ S then p else (1 : ℚ)) =
      p ^ S.card := by
    have hflt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [hflt]
    have heq_p : (∏ i ∈ S, (if i ∈ S then p else (1 : ℚ))) = ∏ _i ∈ S, p :=
      Finset.prod_congr rfl (fun i hi => by simp [hi])
    rw [heq_p, Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), (if i ∈ S then p else (1 : ℚ)) = 1 := by
    have heq_1 : (∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), (if i ∈ S then p else (1 : ℚ))) =
        ∏ _i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), (1 : ℚ) :=
      Finset.prod_congr rfl (fun i hi => by
        have hm : i ∉ S := (Finset.mem_filter.mp hi).2; simp [hm])
    rw [heq_1]
    exact Finset.prod_const_one
  rw [h1, h2, mul_one]

/-- Exact `R_p` product distribution bundled as a `SubsetBoundedDist n K p` for every `K`. -/
def rpSubsetBoundedDist (n K : Nat) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    SubsetBoundedDist n K p where
  prob := rpSubsetProb n p
  prob_nonneg Λ := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  sum_prob := by
    have h := sum_rpSubsetProb_filter_subset p (∅ : Finset (Fin n))
    simpa only [Finset.empty_subset, ↓reduceIte, Finset.card_empty, pow_zero] using h
  k_wise_p_bounded S _ := le_of_eq (sum_rpSubsetProb_filter_subset p S)

private def restrFiberEquiv {n : Nat} (Λ : Finset (Fin n)) :
    (Fin n → Bool) ≃ {ρ : Restr n // liveVars ρ = Λ} × ({i : Fin n // i ∈ Λ} → Bool) where
  toFun x := (⟨restrictOfSubset Λ x, liveVars_restrictOfSubset Λ x⟩, fun i => x i.1)
  invFun p i := if hi : i ∈ Λ then p.2 ⟨i, hi⟩ else (p.1.1 i).getD false
  left_inv x := by
    funext i
    by_cases hi : i ∈ Λ
    · simp [hi]
    · simp [hi, restrictOfSubset]
  right_inv p := by
    rcases p with ⟨⟨ρ, hρ⟩, y⟩
    ext1
    · ext i
      by_cases hi : i ∈ Λ
      · have hnone : ρ i = none := by
          have : i ∈ liveVars ρ := hρ.symm ▸ hi
          simpa [liveVars] using this
        simp [restrictOfSubset, hi, hnone]
      · have hne : ρ i ≠ none := by
          intro hnone
          have : i ∈ liveVars ρ := by simp [liveVars, hnone]
          rw [hρ] at this
          exact hi this
        cases hopt : ρ i with
        | none => exact absurd hopt hne
        | some b => simp [restrictOfSubset, hi, hopt]
    · funext i
      simp [i.2]

/-- Specialization theorem: sampling `(Λ, x)` with `Λ ~ R_p` (`rpSubsetBoundedDist`) and uniform
`x` matches `Hastad14CommonDecisionTreeCore.restrProb` on every event `P : Restr n → Prop`. -/
theorem subsetRestrProb_rp_eq {n K : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Restr n → Prop) [DecidablePred P] :
    subsetRestrProb (rpSubsetBoundedDist n K hp0 hp1) P = restrProb p P := by
  unfold subsetRestrProb rpSubsetBoundedDist
  dsimp only
  have hfiber : ∀ Λ : Finset (Fin n),
      (∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) =
        (2 : ℚ) ^ Λ.card *
          ∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0 := by
    intro Λ
    have heq_e := Fintype.sum_equiv (restrFiberEquiv Λ)
      (fun x => if P (restrictOfSubset Λ x) then (1 : ℚ) else 0)
      (fun q => if P q.1.1 then (1 : ℚ) else 0)
      (fun _ => rfl)
    calc
      (∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0)
          = ∑ q : {ρ : Restr n // liveVars ρ = Λ} × ({i : Fin n // i ∈ Λ} → Bool),
              if P q.1.1 then (1 : ℚ) else 0 := heq_e
      _ = ∑ _y : ({i : Fin n // i ∈ Λ} → Bool),
              ∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0 :=
            Fintype.sum_prod_type_right _
      _ = (Fintype.card ({i : Fin n // i ∈ Λ} → Bool) : ℚ) *
            ∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℚ) ^ Λ.card *
            ∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0 := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
            push_cast; rfl
  simp_rw [hfiber]
  have hscale : ∀ Λ : Finset (Fin n),
      rpSubsetProb n p Λ * ((2 : ℚ) ^ Λ.card *
        (∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0) / (2 : ℚ) ^ n) =
        ∑ ρ : {ρ : Restr n // liveVars ρ = Λ},
          if P ρ.1 then restrWeight p ρ.1 else 0 := by
    intro Λ
    have hle : Λ.card ≤ n := by
      simpa [Fintype.card_fin] using (Finset.card_le_univ Λ)
    have hpow2 : (2 : ℚ) ^ Λ.card / (2 : ℚ) ^ n = (1 / 2 : ℚ) ^ (n - Λ.card) := by
      have hsplit : (2 : ℚ) ^ n = (2 : ℚ) ^ Λ.card * (2 : ℚ) ^ (n - Λ.card) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hsplit]
      have hnz : (2 : ℚ) ^ Λ.card ≠ 0 := pow_ne_zero _ (by norm_num)
      have hnz2 : (2 : ℚ) ^ (n - Λ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [one_div, inv_pow]
      field_simp [hnz, hnz2]
    calc
      rpSubsetProb n p Λ * ((2 : ℚ) ^ Λ.card *
          (∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0) / (2 : ℚ) ^ n)
          = (rpSubsetProb n p Λ * ((2 : ℚ) ^ Λ.card / (2 : ℚ) ^ n)) *
              ∑ ρ : {ρ : Restr n // liveVars ρ = Λ}, if P ρ.1 then (1 : ℚ) else 0 := by ring
      _ = ∑ ρ : {ρ : Restr n // liveVars ρ = Λ},
            (rpSubsetProb n p Λ * ((2 : ℚ) ^ Λ.card / (2 : ℚ) ^ n)) *
              if P ρ.1 then (1 : ℚ) else 0 := Finset.mul_sum _ _ _
      _ = ∑ ρ : {ρ : Restr n // liveVars ρ = Λ},
            if P ρ.1 then restrWeight p ρ.1 else 0 := by
          apply Finset.sum_congr rfl; intro ρ _
          have hs : stars ρ.1 = Λ.card := by simp [stars, ρ.2]
          by_cases hP : P ρ.1
          · simp only [hP, ↓reduceIte, mul_one, restrWeight, hs, rpSubsetProb]
            rw [hpow2]
            calc
              p ^ Λ.card * (1 - p) ^ (n - Λ.card) * (1 / 2 : ℚ) ^ (n - Λ.card)
                  = p ^ Λ.card * ((1 - p) ^ (n - Λ.card) * (1 / 2 : ℚ) ^ (n - Λ.card)) := by
                    ring
              _ = p ^ Λ.card * ((1 - p) / 2) ^ (n - Λ.card) := by
                    rw [← mul_pow]; congr 2; ring
          · simp [hP]
  simp_rw [hscale]
  unfold restrProb
  exact Fintype.sum_fiberwise (fun ρ : Restr n => liveVars ρ)
    (fun ρ => if P ρ then restrWeight p ρ else 0)

/-- Involution `Φ_Λ` swapping coordinates in `Λ` between two assignments `(x, y)` while
preserving coordinates outside `Λ`. Notice `(flipDecouple Λ (x, y)).1 = applyRestr (restrictOfSubset Λ x) y`. -/
def flipDecouple {n : Nat} (Λ : Finset (Fin n)) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (applyRestr (restrictOfSubset Λ p.1) p.2, applyRestr (restrictOfSubset Λ p.2) p.1)

/-- First coordinate of `flipDecouple Λ (x, y)` equals `applyRestr (restrictOfSubset Λ x) y`. -/
@[simp] theorem flipDecouple_fst {n : Nat} (Λ : Finset (Fin n)) (x y : Fin n → Bool) :
    (flipDecouple Λ (x, y)).1 = applyRestr (restrictOfSubset Λ x) y := rfl

/-- `flipDecouple Λ` is an involution on `(Fin n → Bool) × (Fin n → Bool)`. -/
theorem flipDecouple_involutive {n : Nat} (Λ : Finset (Fin n)) :
    Function.Involutive (flipDecouple Λ) := by
  intro ⟨x, y⟩
  ext i <;> simp only [flipDecouple, applyRestr, restrictOfSubset] <;> by_cases hi : i ∈ Λ <;> simp [hi]

/-- Counting lemma over `(Fin n → Bool)`: assignments agreeing with `σ` on `I` have count `2^(n - |I|)`. -/
theorem card_agree_on_finset {n : Nat} (I : Finset (Fin n)) (σ : Fin n → Bool) :
    (Finset.univ.filter (fun y : Fin n → Bool => ∀ i ∈ I, y i = σ i)).card =
      2 ^ (n - I.card) := by
  let S := Finset.univ.filter (fun y : Fin n → Bool => ∀ i ∈ I, y i = σ i)
  let e : S ≃ ({i : Fin n // i ∉ I} → Bool) :=
    { toFun := fun y i => y.1 i.1
      invFun := fun g => ⟨fun i => if hi : i ∈ I then σ i else g ⟨i, hi⟩, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp [hi]⟩
      left_inv := fun ⟨y, hy⟩ => by
        ext1; funext i
        have hy' := (Finset.mem_filter.mp hy).2
        by_cases hi : i ∈ I
        · simp [hi, hy' i hi]
        · simp [hi]
      right_inv := fun g => by
        funext i
        simp [i.2] }
  change S.card = 2 ^ (n - I.card)
  rw [← Fintype.card_coe S, Fintype.card_congr e]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  congr 1
  have hcomp : Iᶜ.card + I.card = n := by
    rw [Finset.card_compl_add_card I, Fintype.card_fin]
  have hflt : Finset.univ.filter (fun i : Fin n => i ∉ I) = Iᶜ := by ext i; simp
  rw [hflt]; omega

/-- Generic involution-decoupling probability inequality (`Kumar '23`, Equation 6 / Lemma 26):
if every `ρ` in event `P` admits a subset `I ⊆ liveVars ρ` of cardinality `s ≤ K` and witness values
`σ` on `I` such that ANY completion `z = applyRestr ρ y` where `y` matches `σ` on `I` causes a
deterministic searcher `S` to output `some I'` with `I' = I` (and every `some I'` output has size `s`),
then `subsetRestrProb D P ≤ (2 * p) ^ s`. -/
theorem decoupled_subset_prob_le {n K s : Nat} {p : ℚ} (hp0 : 0 ≤ p)
    (D : SubsetBoundedDist n K p) (hs : s ≤ K)
    (P : Restr n → Prop) [DecidablePred P]
    (S : (Fin n → Bool) → Option (Finset (Fin n)))
    (hS_card : ∀ z I', S z = some I' → I'.card = s)
    (hS_sound : ∀ ρ, P ρ → ∃ (I : Finset (Fin n)) (σ : Fin n → Bool),
      I ⊆ liveVars ρ ∧ I.card = s ∧
      ∀ y : Fin n → Bool, (∀ i ∈ I, y i = σ i) → S (applyRestr ρ y) = some I) :
    subsetRestrProb D P ≤ (2 * p) ^ s := by
  let hit (Λ : Finset (Fin n)) (z : Fin n → Bool) : Bool :=
    match S z with | none => false | some I' => decide (I' ⊆ Λ)
  have hpair_le : ∀ Λ : Finset (Fin n),
      ((2 : ℚ) ^ n) *
        (∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) ≤
        (2 : ℚ) ^ s * ∑ z : Fin n → Bool,
          (if hit Λ z = true then (1 : ℚ) else 0) * (2 : ℚ) ^ n := by
    intro Λ
    have hinner : ∀ x : Fin n → Bool,
        (if P (restrictOfSubset Λ x) then (2 : ℚ) ^ (n - s) else 0) ≤
          ∑ y : Fin n → Bool,
            if hit Λ (applyRestr (restrictOfSubset Λ x) y) = true then (1 : ℚ) else 0 := by
      intro x
      by_cases hPx : P (restrictOfSubset Λ x)
      · simp only [hPx, ↓reduceIte]
        obtain ⟨I, σ, hIL, hIcard, hIsound⟩ := hS_sound (restrictOfSubset Λ x) hPx
        rw [liveVars_restrictOfSubset] at hIL
        let goodY := Finset.univ.filter (fun y : Fin n → Bool => ∀ i ∈ I, y i = σ i)
        have hgood_card : goodY.card = 2 ^ (n - s) := by
          rw [← hIcard]; exact card_agree_on_finset I σ
        calc
          (2 : ℚ) ^ (n - s) = (goodY.card : ℚ) := by rw [hgood_card]; norm_cast
          _ = ∑ _y ∈ goodY, (1 : ℚ) := by simp [Finset.sum_const]
          _ ≤ ∑ y ∈ goodY,
              if hit Λ (applyRestr (restrictOfSubset Λ x) y) = true then (1 : ℚ) else 0 := by
                apply Finset.sum_le_sum; intro y hy
                have hy' : ∀ i ∈ I, y i = σ i := (Finset.mem_filter.mp hy).2
                have hS := hIsound y hy'
                simp [hit, hS, hIL]
          _ ≤ ∑ y : Fin n → Bool,
              if hit Λ (applyRestr (restrictOfSubset Λ x) y) = true then (1 : ℚ) else 0 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                intro _ _ _; split_ifs <;> norm_num
      · simp only [hPx, ↓reduceIte]
        apply Finset.sum_nonneg; intro _ _; split_ifs <;> norm_num
    have hsum_x : (2 : ℚ) ^ (n - s) *
        (∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) ≤
        ∑ pair : (Fin n → Bool) × (Fin n → Bool),
          if hit Λ (applyRestr (restrictOfSubset Λ pair.1) pair.2) = true
          then (1 : ℚ) else 0 := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro x _
      by_cases hPx : P (restrictOfSubset Λ x)
      · simpa [hPx] using hinner x
      · simp only [hPx, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hinv_eq : (∑ pair : (Fin n → Bool) × (Fin n → Bool),
          if hit Λ (applyRestr (restrictOfSubset Λ pair.1) pair.2) = true
          then (1 : ℚ) else 0) =
        ∑ pair : (Fin n → Bool) × (Fin n → Bool),
          if hit Λ pair.1 = true then (1 : ℚ) else 0 := by
      let e := (flipDecouple_involutive Λ).toPerm (flipDecouple Λ)
      have he : ∀ pair,
          (if hit Λ (applyRestr (restrictOfSubset Λ pair.1) pair.2) = true
            then (1 : ℚ) else 0) =
          (if hit Λ (e pair).1 = true then (1 : ℚ) else 0) := fun _ => rfl
      simp_rw [he]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hinv_eq, Fintype.sum_prod_type] at hsum_x
    have hrhs : (∑ z : Fin n → Bool, ∑ _y' : Fin n → Bool,
          if hit Λ z = true then (1 : ℚ) else 0) =
        ∑ z : Fin n → Bool,
          (if hit Λ z = true then (1 : ℚ) else 0) * (2 : ℚ) ^ n := by
      apply Finset.sum_congr rfl; intro z _
      simp [Finset.sum_const, Fintype.card_bool]
    rw [hrhs] at hsum_x
    by_cases hsn : s ≤ n
    · have hmul := mul_le_mul_of_nonneg_left hsum_x (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ s)
      have hpow : (2 : ℚ) ^ s * (2 : ℚ) ^ (n - s) = (2 : ℚ) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hsn]
      simpa only [← mul_assoc, hpow] using hmul
    · have hP0 : ∀ x : Fin n → Bool, ¬ P (restrictOfSubset Λ x) := by
        intro x hx
        obtain ⟨I, _, _, hIcard, _⟩ := hS_sound (restrictOfSubset Λ x) hx
        have hle : I.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ I
        omega
      have hlhs0 : ∑ x : Fin n → Bool, (if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [hP0 x])
      rw [hlhs0, mul_zero]
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg; intro z _
      apply mul_nonneg _ (by positivity)
      split_ifs <;> norm_num
  have hper_Λ : ∀ Λ : Finset (Fin n),
      ((∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) / (2 : ℚ) ^ n) ≤
        (2 : ℚ) ^ s * ∑ z : Fin n → Bool,
          ((if hit Λ z = true then (1 : ℚ) else 0) / (2 : ℚ) ^ n) := by
    intro Λ
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hpair := hpair_le Λ
    calc
      (∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) / (2 : ℚ) ^ n
          ≤ ((2 : ℚ) ^ s * ∑ z : Fin n → Bool,
              (if hit Λ z = true then (1 : ℚ) else 0) * (2 : ℚ) ^ n) /
              ((2 : ℚ) ^ n * (2 : ℚ) ^ n) := by
            rw [div_le_div_iff₀ h2pos (by positivity)]
            nlinarith [hpair]
      _ = (2 : ℚ) ^ s * ∑ z : Fin n → Bool,
            ((if hit Λ z = true then (1 : ℚ) else 0) / (2 : ℚ) ^ n) := by
            rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro z _
            have h2nz : (2 : ℚ) ^ n ≠ 0 := by positivity
            field_simp [h2nz]
  unfold subsetRestrProb
  calc
    ∑ Λ : Finset (Fin n), D.prob Λ *
        ((∑ x : Fin n → Bool, if P (restrictOfSubset Λ x) then (1 : ℚ) else 0) / (2 : ℚ) ^ n)
        ≤ ∑ Λ : Finset (Fin n), D.prob Λ *
            ((2 : ℚ) ^ s * ∑ z : Fin n → Bool,
              ((if hit Λ z = true then (1 : ℚ) else 0) / (2 : ℚ) ^ n)) := by
          apply Finset.sum_le_sum; intro Λ _
          exact mul_le_mul_of_nonneg_left (hper_Λ Λ) (D.prob_nonneg Λ)
    _ = (2 : ℚ) ^ s * ∑ z : Fin n → Bool, (1 / (2 : ℚ) ^ n) *
          ∑ Λ : Finset (Fin n), (if hit Λ z = true then D.prob Λ else 0) := by
          have hpull : ∀ Λ : Finset (Fin n),
              D.prob Λ * ((2 : ℚ) ^ s * ∑ z : Fin n → Bool,
                ((if hit Λ z = true then (1 : ℚ) else 0) / (2 : ℚ) ^ n)) =
                (2 : ℚ) ^ s * ∑ z : Fin n → Bool,
                  (1 / (2 : ℚ) ^ n) * (if hit Λ z = true then D.prob Λ else 0) := by
            intro Λ
            rw [Finset.mul_sum (Finset.univ : Finset (Fin n → Bool)) _ ((2 : ℚ) ^ s)]
            rw [Finset.mul_sum (Finset.univ : Finset (Fin n → Bool)) _ (D.prob Λ)]
            rw [Finset.mul_sum (Finset.univ : Finset (Fin n → Bool)) _ ((2 : ℚ) ^ s)]
            apply Finset.sum_congr rfl; intro z _
            split_ifs <;> ring
          simp_rw [hpull]
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          exact (Finset.mul_sum (Finset.univ : Finset (Finset (Fin n)))
            (fun Λ => if hit Λ z = true then D.prob Λ else 0) (1 / (2 : ℚ) ^ n)).symm
    _ ≤ (2 : ℚ) ^ s * ∑ _z : Fin n → Bool, (1 / (2 : ℚ) ^ n) * p ^ s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro z _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          cases hSz : S z with
          | none =>
              have hz : (∑ Λ : Finset (Fin n),
                  if hit Λ z = true then D.prob Λ else 0) = 0 :=
                Finset.sum_eq_zero (fun Λ _ => by simp [hit, hSz])
              rw [hz]; exact pow_nonneg hp0 s
          | some I' =>
              have hcard := hS_card z I' hSz
              have hle : I'.card ≤ K := hcard.symm ▸ hs
              have hb := D.k_wise_p_bounded I' hle
              rw [hcard] at hb
              convert hb using 1
              apply Finset.sum_congr rfl; intro Λ _
              simp [hit, hSz]
    _ = (2 * p) ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          have h2nz : (2 : ℚ) ^ n ≠ 0 := by positivity
          calc
            (2 : ℚ) ^ s * (((2 ^ n : Nat) : ℚ) * (1 / (2 : ℚ) ^ n * p ^ s))
                = (2 : ℚ) ^ s * p ^ s := by push_cast; field_simp [h2nz]
            _ = (2 * p) ^ s := (mul_pow 2 p s).symm

/-! ## Section 2: Polarity Normalization & Lemma 30 (`G(k) ◦ DT_w → G(k) ◦ {AND, OR}_w`) -/

/-- A normalized `orlike` `G(k) ◦ AND` subcircuit with explicit `.orlike` polarity proof. -/
structure CleanOrlikeGK (n k : Nat) where
  -- Bottom `AND` terms feeding the `orlike` `G(k)` gate.
  terms : List (Term n)
  -- Top `G(k)` gate evaluated over `terms`.
  gate : GKGate terms.length k
  -- Normalization guarantee: top gate polarity is `.orlike`.
  gate_pol : gate.polarity = .orlike

/-- Evaluates a `CleanOrlikeGK` circuit on `x : Fin n → Bool`. -/
def CleanOrlikeGK.eval {n k : Nat} (x : Fin n → Bool) (C : CleanOrlikeGK n k) : Bool :=
  C.gate.eval (fun j => Term.eval (C.terms[j.val]'j.isLt) x)

/-- Maximum term width of a `CleanOrlikeGK`. -/
def CleanOrlikeGK.HasWidth {n k : Nat} (w : Nat) (C : CleanOrlikeGK n k) : Prop :=
  ∀ t ∈ C.terms, t.length ≤ w

/-- Variable-disjoint cleanliness of every term in a `CleanOrlikeGK`. -/
def CleanOrlikeGK.IsClean {n k : Nat} (C : CleanOrlikeGK n k) : Prop :=
  ∀ t ∈ C.terms, t.IsClean

private theorem negateAllInputs_polarity {m k : Nat} (g : GKGate m k) :
    (g.negateAllInputs).polarity = g.polarity.flip := by
  unfold GKGate.negateAllInputs
  rfl

/-- Normalizes any `HybridBaseNode n k` (`orlike` or `andlike`) into an equivalent `CleanOrlikeGK`,
cleaning every bottom term via `Term.normalize` while folding falsified/constant bottoms into
`GKGate.restrictList`. Preserves `bottoms.length` bound (`≤`) and width bound (`HasWidth`). -/
def toCleanOrlike {n k : Nat} (h : HybridBaseNode n k) : CleanOrlikeGK n k :=
  let rawTerms : List (Term n) :=
    h.bottoms.map (fun b => match b with | .andTerm t => t | .orClause c => Clause.negateToTerm c)
  let rawGate : GKGate rawTerms.length k :=
    match h.gate.polarity with
    | .orlike => h.gate.castLen (List.length_map _).symm
    | .andlike => (h.gate.negateAllInputs).castLen (List.length_map _).symm
  have hrawPol : rawGate.polarity = .orlike := by
    dsimp only [rawGate]
    cases hp : h.gate.polarity
    · exact (GKGate.castLen_polarity _ _).trans hp
    · exact (GKGate.castLen_polarity _ _).trans ((negateAllInputs_polarity h.gate).trans (by rw [hp]; rfl))
  let normPairs := (List.finRange rawTerms.length).filterMap (fun j =>
    (Term.normalize (rawTerms[j.val]'j.isLt)).map (fun t' => (j, t')))
  let liveIdxs := normPairs.map Prod.fst
  let liveTerms := normPairs.map Prod.snd
  let fixVal : Fin rawTerms.length → Bool := fun _ => false
  have hnd : liveIdxs.Nodup := by
    have hnd_fr : (List.finRange rawTerms.length).Nodup := List.nodup_finRange _
    have hinj : ∀ (l : List (Fin rawTerms.length)), l.Nodup →
        (l.filterMap (fun j =>
          (Term.normalize (rawTerms[j.val]'j.isLt)).map (fun _ => j))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a ls ih =>
          have ⟨ha_not, hls⟩ := List.nodup_cons.mp hl
          simp only [List.filterMap_cons]
          cases hnt : Term.normalize (rawTerms[a.val]'a.isLt) with
          | none => exact ih hls
          | some t' =>
              refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hls⟩
              rcases List.mem_filterMap.mp hmem with ⟨b, hb_mem, hb_eq⟩
              cases hbt : Term.normalize (rawTerms[b.val]'b.isLt) with
              | none => simp [hbt] at hb_eq
              | some t'' =>
                  simp only [hbt, Option.map_some, Option.some.injEq] at hb_eq
                  subst hb_eq
                  exact ha_not hb_mem
    have hfm : liveIdxs = (List.finRange rawTerms.length).filterMap (fun j =>
        (Term.normalize (rawTerms[j.val]'j.isLt)).map (fun _ => j)) := by
      dsimp only [liveIdxs, normPairs]
      clear hinj hnd_fr
      induction List.finRange rawTerms.length with
      | nil => rfl
      | cons a ls ih =>
          simp only [List.filterMap_cons]
          cases Term.normalize (rawTerms[a.val]'a.isLt) <;> simp [ih]
    rw [hfm]
    exact hinj _ hnd_fr
  have hlen : liveIdxs.length = liveTerms.length := by simp [liveIdxs, liveTerms]
  { terms := liveTerms
    gate := (rawGate.restrictList liveIdxs hnd fixVal).castLen hlen
    gate_pol := (GKGate.castLen_polarity hlen _).trans hrawPol }

private theorem hybridBaseNode_toCleanOrlike_raw_eval {n k : Nat} (h : HybridBaseNode n k)
    (x : Fin n → Bool) :
    let rawTerms : List (Term n) :=
      h.bottoms.map (fun b => match b with | .andTerm t => t | .orClause c => Clause.negateToTerm c)
    let rawGate : GKGate rawTerms.length k :=
      match h.gate.polarity with
      | .orlike => h.gate.castLen (List.length_map _).symm
      | .andlike => (h.gate.negateAllInputs).castLen (List.length_map _).symm
    rawGate.eval (fun j => Term.eval (rawTerms[j.val]'j.isLt) x) = h.eval x := by
  dsimp only
  cases hp : h.gate.polarity with
  | orlike =>
      simp only [HybridBaseNode.eval]
      rw [GKGate.castLen_eval]
      congr 1; ext j
      have hmatch := List.all_eq_true.mp h.polarity_match
        (h.bottoms[j.val]'j.isLt) (List.getElem_mem j.isLt)
      simp only [List.getElem_map]
      cases hb : h.bottoms[j.val]'j.isLt with
      | andTerm t => rfl
      | orClause c =>
          rw [hb, hp] at hmatch
          cases hmatch
  | andlike =>
      simp only [HybridBaseNode.eval]
      rw [GKGate.castLen_eval]
      unfold GKGate.negateAllInputs
      dsimp only
      congr 1; ext j
      have hmatch := List.all_eq_true.mp h.polarity_match
        (h.bottoms[j.val]'j.isLt) (List.getElem_mem j.isLt)
      simp only [List.getElem_map]
      cases hb : h.bottoms[j.val]'j.isLt with
      | andTerm t =>
          rw [hb, hp] at hmatch
          cases hmatch
      | orClause c =>
          simp only [BottomGate.eval]
          rw [Clause.eval_negateToTerm]
          cases Clause.eval c x <;> rfl

/-- Soundness, cleanliness, width, and term-count preservation for `toCleanOrlike`. -/
theorem toCleanOrlike_spec {n k w : Nat} (h : HybridBaseNode n k)
    (hw : h.HasWidth w) :
    (∀ x, (toCleanOrlike h).eval x = h.eval x) ∧
    (toCleanOrlike h).IsClean ∧
    (toCleanOrlike h).HasWidth w ∧
    (toCleanOrlike h).terms.length ≤ h.bottoms.length := by
  set rawTerms : List (Term n) :=
    h.bottoms.map (fun b => match b with | .andTerm t => t | .orClause c => Clause.negateToTerm c)
  set normPairs := (List.finRange rawTerms.length).filterMap (fun j =>
    (Term.normalize (rawTerms[j.val]'j.isLt)).map (fun t' => (j, t')))
  have hnorm_mem : ∀ {j : Fin rawTerms.length} {t' : Term n},
      (j, t') ∈ normPairs → Term.normalize (rawTerms[j.val]'j.isLt) = some t' := by
    intro j t' hmem
    rcases List.mem_filterMap.mp hmem with ⟨j', _, hj'⟩
    cases hnt : Term.normalize (rawTerms[j'.val]'j'.isLt) with
    | none => simp [hnt] at hj'
    | some t'' =>
        simp only [hnt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj'
        rcases hj' with ⟨hj1, hj2⟩
        subst hj1 hj2; exact hnt
  refine ⟨fun x => ?_, fun t' ht' => ?_, fun t' ht' => ?_, ?_⟩
  · unfold toCleanOrlike CleanOrlikeGK.eval
    dsimp only
    rw [GKGate.castLen_eval, GKGate.restrictList_eval]
    rw [← hybridBaseNode_toCleanOrlike_raw_eval h x]
    congr 1; ext i
    set liveIdxs := normPairs.map Prod.fst
    unfold expandAlongEmb
    cases hfind : (List.finRange liveIdxs.length).find? (fun j => decide (liveIdxs[j.val] = i)) with
    | some j =>
        have hsat_dec : decide (liveIdxs[j.val] = i) = true := (List.find?_eq_some_iff_append.mp hfind).1
        have hsat : liveIdxs[j.val] = i := of_decide_eq_true hsat_dec
        have hj_p : j.val < normPairs.length := by simpa [liveIdxs] using j.isLt
        have hmem_p : normPairs[j.val] ∈ normPairs := List.getElem_mem hj_p
        have hfst : normPairs[j.val].1 = i := by simpa [liveIdxs, List.getElem_map] using hsat
        have hnt := hnorm_mem (by
          have hp' : (i, normPairs[j.val].2) = normPairs[j.val] := Prod.ext hfst.symm rfl
          rw [hp']; exact hmem_p)
        have hspec := Term.normalize_spec (rawTerms[i.val]'i.isLt)
        rw [hnt] at hspec
        let liveTerms := normPairs.map Prod.snd
        have hsnd : liveTerms[j.val]'(by simp [liveTerms, hj_p]) = normPairs[j.val].2 := by
          simp [liveTerms]
        change Term.eval (liveTerms[j.val]'(by simp [liveTerms, hj_p])) x = _
        rw [hsnd, ← hspec.2.2 x]
    | none =>
        have hnone := List.find?_eq_none.mp hfind
        dsimp only
        cases hnt : Term.normalize (rawTerms[i.val]'i.isLt) with
        | none =>
            have hspec := Term.normalize_spec (rawTerms[i.val]'i.isLt)
            rw [hnt] at hspec
            exact (hspec x).symm
        | some t' =>
            exfalso
            have hmem_p : (i, t') ∈ normPairs := by
              exact List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hnt]⟩
            have hmem_idx : i ∈ liveIdxs := List.mem_map.mpr ⟨(i, t'), hmem_p, rfl⟩
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_idx
            have hbad := hnone ⟨j, hj⟩ (List.mem_finRange _)
            simp [hjeq] at hbad
  · rcases List.mem_map.mp ht' with ⟨⟨j, t''⟩, hmem_p, rfl⟩
    have hnt := hnorm_mem hmem_p
    have hspec := Term.normalize_spec (rawTerms[j.val]'j.isLt)
    rw [hnt] at hspec
    exact hspec.1
  · rcases List.mem_map.mp ht' with ⟨⟨j, t''⟩, hmem_p, rfl⟩
    have hnt := hnorm_mem hmem_p
    have hspec := Term.normalize_spec (rawTerms[j.val]'j.isLt)
    rw [hnt] at hspec
    have hj_w : (rawTerms[j.val]'j.isLt).length ≤ w := by
      have hj_b : j.val < h.bottoms.length := by simpa [rawTerms] using j.isLt
      have hbw := hw (h.bottoms[j.val]'hj_b) (List.getElem_mem hj_b)
      dsimp only [rawTerms]
      rw [List.getElem_map]
      cases hb : h.bottoms[j.val]'hj_b with
      | andTerm t => simpa [BottomGate.width, hb] using hbw
      | orClause c =>
          simpa [BottomGate.width, hb, Clause.negateToTerm, List.length_map] using hbw
    exact le_trans hspec.2.1 hj_w
  · unfold toCleanOrlike
    dsimp only
    calc
      (normPairs.map Prod.snd).length = normPairs.length := List.length_map _
      _ ≤ (List.finRange rawTerms.length).length := List.length_filterMap_le _ _
      _ = rawTerms.length := by simp
      _ = h.bottoms.length := List.length_map _

/-- Restricts a `CleanOrlikeGK` under partial assignment `ρ : Restr n`. -/
def CleanOrlikeGK.restrict {n k : Nat} (ρ : Restr n) (C : CleanOrlikeGK n k) :
    CleanOrlikeGK n k :=
  let pairs := (List.finRange C.terms.length).filterMap (fun j =>
    (Term.restrict (C.terms[j.val]'j.isLt) ρ).map (fun t' => (j, t')))
  let liveIdxs := pairs.map Prod.fst
  let liveTerms := pairs.map Prod.snd
  let fixVal : Fin C.terms.length → Bool := fun j =>
    match Term.restrict (C.terms[j.val]'j.isLt) ρ with
    | none => false
    | some _ => false
  have hnd : liveIdxs.Nodup := by
    have hnd_fr : (List.finRange C.terms.length).Nodup := List.nodup_finRange _
    have hinj : ∀ (l : List (Fin C.terms.length)), l.Nodup →
        (l.filterMap (fun j =>
          (Term.restrict (C.terms[j.val]'j.isLt) ρ).map (fun _ => j))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a ls ih =>
          have ⟨ha_not, hls⟩ := List.nodup_cons.mp hl
          simp only [List.filterMap_cons]
          cases ht : Term.restrict (C.terms[a.val]'a.isLt) ρ with
          | none => exact ih hls
          | some t' =>
              refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hls⟩
              rcases List.mem_filterMap.mp hmem with ⟨b, hb_mem, hb_eq⟩
              cases hbt : Term.restrict (C.terms[b.val]'b.isLt) ρ with
              | none => simp [hbt] at hb_eq
              | some t'' =>
                  simp only [hbt, Option.map_some, Option.some.injEq] at hb_eq
                  subst hb_eq
                  exact ha_not hb_mem
    have hfm : liveIdxs = (List.finRange C.terms.length).filterMap (fun j =>
        (Term.restrict (C.terms[j.val]'j.isLt) ρ).map (fun _ => j)) := by
      dsimp only [liveIdxs, pairs]
      clear hinj hnd_fr
      induction List.finRange C.terms.length with
      | nil => rfl
      | cons a ls ih =>
          simp only [List.filterMap_cons]
          cases Term.restrict (C.terms[a.val]'a.isLt) ρ <;> simp [ih]
    rw [hfm]
    exact hinj _ hnd_fr
  have hlen : liveIdxs.length = liveTerms.length := by simp [liveIdxs, liveTerms]
  { terms := liveTerms
    gate := (C.gate.restrictList liveIdxs hnd fixVal).castLen hlen
    gate_pol := (GKGate.castLen_polarity hlen _).trans C.gate_pol }

/-- Soundness and width preservation for `CleanOrlikeGK.restrict`. -/
theorem CleanOrlikeGK.restrict_spec {n k w : Nat} (ρ : Restr n) (C : CleanOrlikeGK n k)
    (hw : C.HasWidth w) :
    (∀ x, (C.restrict ρ).eval x = C.eval (applyRestr ρ x)) ∧ (C.restrict ρ).HasWidth w := by
  set pairs := (List.finRange C.terms.length).filterMap (fun j =>
    (Term.restrict (C.terms[j.val]'j.isLt) ρ).map (fun t' => (j, t')))
  have hmem_res : ∀ {j : Fin C.terms.length} {t' : Term n},
      (j, t') ∈ pairs → Term.restrict (C.terms[j.val]'j.isLt) ρ = some t' := by
    intro j t' hmem
    rcases List.mem_filterMap.mp hmem with ⟨j', _, hj'⟩
    cases hrt : Term.restrict (C.terms[j'.val]'j'.isLt) ρ with
    | none => simp [hrt] at hj'
    | some t'' =>
        simp only [hrt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj'
        rcases hj' with ⟨hj1, hj2⟩
        subst hj1 hj2; exact hrt
  refine ⟨fun x => ?_, fun t' ht' => ?_⟩
  · unfold CleanOrlikeGK.restrict CleanOrlikeGK.eval
    dsimp only
    rw [GKGate.castLen_eval, GKGate.restrictList_eval]
    congr 1; ext i
    set liveIdxs := pairs.map Prod.fst
    unfold expandAlongEmb
    cases hfind : (List.finRange liveIdxs.length).find? (fun j => decide (liveIdxs[j.val] = i)) with
    | some j =>
        have hsat_dec : decide (liveIdxs[j.val] = i) = true := (List.find?_eq_some_iff_append.mp hfind).1
        have hsat : liveIdxs[j.val] = i := of_decide_eq_true hsat_dec
        have hj_p : j.val < pairs.length := by simpa [liveIdxs] using j.isLt
        have hmem_p : pairs[j.val] ∈ pairs := List.getElem_mem hj_p
        have hfst : pairs[j.val].1 = i := by simpa [liveIdxs, List.getElem_map] using hsat
        have hrt := hmem_res (by
          have hp' : (i, pairs[j.val].2) = pairs[j.val] := Prod.ext hfst.symm rfl
          rw [hp']; exact hmem_p)
        let liveTerms := pairs.map Prod.snd
        have hts : liveTerms[j.val]'(by simp [liveTerms, hj_p]) = pairs[j.val].2 := by
          simp [liveTerms]
        change Term.eval (liveTerms[j.val]'(by simp [liveTerms, hj_p])) x = _
        rw [hts]
        exact (Term.eval_applyRestr_of_restrict_some _ ρ _ hrt x).symm
    | none =>
        have hnone := List.find?_eq_none.mp hfind
        dsimp only
        cases hrt : Term.restrict (C.terms[i.val]'i.isLt) ρ with
        | none => exact (Term.eval_applyRestr_of_restrict_none _ ρ hrt x).symm
        | some t' =>
            exfalso
            have hmem_p : (i, t') ∈ pairs :=
              List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hrt]⟩
            have hmem_idx : i ∈ liveIdxs := List.mem_map.mpr ⟨(i, t'), hmem_p, rfl⟩
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_idx
            have hbad := hnone ⟨j, hj⟩ (List.mem_finRange _)
            simp [hjeq] at hbad
  · rcases List.mem_map.mp ht' with ⟨⟨j, t''⟩, hmem_p, rfl⟩
    have hrt := hmem_res hmem_p
    have hspec := Term.restrict_some_spec (C.terms[j.val]'j.isLt) ρ t'' hrt
    exact le_trans hspec.2.2.1 (hw _ (List.getElem_mem j.isLt))

private theorem dtToDNF_countP_aux {n : Nat} (l : Lit n) (ts : List (Term n)) (x : Fin n → Bool) :
    (ts.map (l :: ·)).countP (fun t => Term.eval t x) =
      if l.eval x then ts.countP (fun t => Term.eval t x) else 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.countP_cons, Term.eval, List.all_cons]
      rw [show (ts.map (l :: ·)).countP (fun t => List.all t fun l => l.eval x) =
        if l.eval x = true then ts.countP (fun t => t.eval x) else 0 from ih]
      by_cases hl : l.eval x <;> by_cases ht : List.all t (fun l => l.eval x) <;>
        simp [Term.eval, hl, ht]

/-- Unambiguity of `dtToDNF`: on every input `x`, `countP (Term.eval · x) (dtToDNF T)` is
`1` when `T.eval x = true` and `0` when `T.eval x = false` (`≤ 1` satisfied term). -/
theorem dtToDNF_unambiguous {n : Nat} (T : DT n Bool) (x : Fin n → Bool) :
    (dtToDNF T).countP (fun t => Term.eval t x) = if T.eval x then 1 else 0 := by
  induction T with
  | leaf b => cases b <;> simp [dtToDNF, DT.eval, Term.eval]
  | branch v lo hi ihlo ihhi =>
      simp only [dtToDNF, List.countP_append, DT.eval, dtToDNF_countP_aux, ihlo, ihhi]
      by_cases hxv : x v <;> simp [Lit.eval, hxv]

private theorem dtToCNF_countP_aux {n : Nat} (l : Lit n) (cs : List (Clause n)) (x : Fin n → Bool) :
    (cs.map (l :: ·)).countP (fun c => !Clause.eval c x) =
      if l.eval x then 0 else cs.countP (fun c => !Clause.eval c x) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.countP_cons, Clause.eval, List.any_cons]
      rw [show (cs.map (l :: ·)).countP (fun c => !List.any c fun l => l.eval x) =
        if l.eval x = true then 0 else cs.countP (fun c => !c.eval x) from ih]
      by_cases hl : l.eval x <;> by_cases hc : List.any c (fun l => l.eval x) <;>
        simp [Clause.eval, hl, hc]

/-- Dual unambiguity of `dtToCNF`: on every input `x`, at most one clause evaluates to `false`
(`countP (fun c => !Clause.eval c x) (dtToCNF T) = if T.eval x then 0 else 1`). -/
theorem dtToCNF_unambiguous {n : Nat} (T : DT n Bool) (x : Fin n → Bool) :
    (dtToCNF T).countP (fun c => !Clause.eval c x) = if T.eval x then 0 else 1 := by
  induction T with
  | leaf b => cases b <;> simp [dtToCNF, DT.eval, Clause.eval]
  | branch v lo hi ihlo ihhi =>
      simp only [dtToCNF, List.countP_append, DT.eval, dtToCNF_countP_aux, ihlo, ihhi]
      by_cases hxv : x v <;> simp [Lit.eval, hxv]

/-- Size bound `(dtToDNF T).length ≤ 2 ^ T.depth`. -/
theorem dtToDNF_length_le {n : Nat} (T : DT n Bool) : (dtToDNF T).length ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [dtToDNF, DT.depth]
  | branch v lo hi ihlo ihhi =>
      simp only [dtToDNF, List.length_append, List.length_map, DT.depth]
      have h1 : lo.depth ≤ max lo.depth hi.depth := le_max_left _ _
      have h2 : hi.depth ≤ max lo.depth hi.depth := le_max_right _ _
      have p1 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by norm_num) h1
      have p2 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by norm_num) h2
      rw [Nat.pow_add, Nat.pow_one]
      omega

/-- Size bound `(dtToCNF T).length ≤ 2 ^ T.depth`. -/
theorem dtToCNF_length_le {n : Nat} (T : DT n Bool) : (dtToCNF T).length ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [dtToCNF, DT.depth]
  | branch v lo hi ihlo ihhi =>
      simp only [dtToCNF, List.length_append, List.length_map, DT.depth]
      have h1 : lo.depth ≤ max lo.depth hi.depth := le_max_left _ _
      have h2 : hi.depth ≤ max lo.depth hi.depth := le_max_right _ _
      have p1 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by norm_num) h1
      have p2 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by norm_num) h2
      rw [Nat.pow_add, Nat.pow_one]
      omega

/-- Distributivity of `List.map` over `List.flatten`. -/
theorem list_map_flatten_eq {α β : Type} (f : α → β) (xs : List (List α)) :
    (xs.map (List.map f)).flatten = xs.flatten.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih, List.map_append]

/-- `splitBlocks` recovers `blocks` from their lengths and concatenation. -/
theorem splitBlocks_eq_blocks_map {α : Type} (blocks : List (List α)) :
    splitBlocks (blocks.map List.length) blocks.flatten = blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, splitBlocks, List.take_left', List.drop_left']
      exact congrArg (b :: ·) ih

private theorem count_map_bool_eq_countP {α : Type} (l : List α) (f : α → Bool) (target : Bool) :
    (l.map f).count target = l.countP (fun a => f a == target) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.count_cons, List.countP_cons, ih]

/-- **`Kumar '23` Lemma 30 (`G(k) ◦ DT_w → G(k) ◦ {AND, OR}_w`):**
Compiles any `G(k)` gate over `m` decision trees of depth `≤ w` into an equivalent
`HybridBaseNode n k` (`orlike` uses `dtToDNF`, `andlike` uses `dtToCNF`) with width `≤ w` and at
most `m * 2^w` bottom gates. -/
def hybridBaseOfDTTrees {n k : Nat} (trees : List (DT n Bool)) (g : GKGate trees.length k) :
    HybridBaseNode n k :=
  let blocks : List (List (BottomGate n)) := match g.polarity with
    | .orlike => trees.map (fun T => (dtToDNF T).map BottomGate.andTerm)
    | .andlike => trees.map (fun T => (dtToCNF T).map BottomGate.orClause)
  let lens : List Nat := blocks.map List.length
  let flatBots : List (BottomGate n) := blocks.flatten
  have hlen_trees : lens.length = trees.length := by
    dsimp only [lens, blocks]
    cases g.polarity <;> simp
  have hlen_sum : lens.sum = flatBots.length := by
    dsimp only [lens, flatBots]
    rw [List.length_flatten]
  let g_lift := ((g.castLen hlen_trees.symm).liftBlocks lens).castLen hlen_sum
  { bottoms := flatBots
    gate := g_lift
    polarity_match := by
      have hpol : g_lift.polarity = g.polarity := by
        dsimp only [g_lift]
        rw [GKGate.castLen_polarity]
        exact GKGate.castLen_polarity hlen_trees.symm g
      rw [hpol, List.all_eq_true]
      intro b hb
      rcases List.mem_flatten.mp hb with ⟨blk, hblk_mem, hb_blk⟩
      cases hp : g.polarity <;> simp only [blocks, hp] at hblk_mem
      · rcases List.mem_map.mp hblk_mem with ⟨T, _, rfl⟩
        rcases List.mem_map.mp hb_blk with ⟨t, _, rfl⟩
        simp [BottomGate.matchesPolarity]
      · rcases List.mem_map.mp hblk_mem with ⟨T, _, rfl⟩
        rcases List.mem_map.mp hb_blk with ⟨c, _, rfl⟩
        simp [BottomGate.matchesPolarity] }

/-- Correctness, width, and size bound (`≤ trees.length * 2^w`) for `hybridBaseOfDTTrees`
(`Kumar '23` Lemma 30). -/
theorem hybrid_gk_of_dt_to_and_or {n k w : Nat} (trees : List (DT n Bool))
    (g : GKGate trees.length k) (hw : ∀ T ∈ trees, T.depth ≤ w) :
    (∀ x, (hybridBaseOfDTTrees trees g).eval x =
      g.eval (fun j => (trees[j.val]'j.isLt).eval x)) ∧
    (hybridBaseOfDTTrees trees g).HasWidth w ∧
    (hybridBaseOfDTTrees trees g).bottoms.length ≤ trees.length * 2 ^ w := by
  let blocks : List (List (BottomGate n)) := match g.polarity with
    | .orlike => trees.map (fun T => (dtToDNF T).map BottomGate.andTerm)
    | .andlike => trees.map (fun T => (dtToCNF T).map BottomGate.orClause)
  let lens : List Nat := blocks.map List.length
  let flatBots : List (BottomGate n) := blocks.flatten
  have hlen_trees : lens.length = trees.length := by
    dsimp only [lens, blocks]; cases g.polarity <;> simp
  have hlen_sum : lens.sum = flatBots.length := by
    dsimp only [lens, flatBots]; rw [List.length_flatten]
  refine ⟨fun x => ?_, fun b hb => ?_, ?_⟩
  · unfold hybridBaseOfDTTrees HybridBaseNode.eval
    dsimp only
    rw [GKGate.castLen_eval]
    let z : Fin lens.sum → Bool := fun i =>
      (flatBots[i.val]'(hlen_sum ▸ i.isLt)).eval x
    change (((g.castLen hlen_trees.symm).liftBlocks lens).eval z) = _
    have hsplit_eq : splitBlocks lens (List.ofFn z) = blocks.map (List.map (BottomGate.eval x)) := by
      have hlen_b : lens = (blocks.map (List.map (BottomGate.eval x))).map List.length := by
        simp [lens, List.map_map]
      have hflat : List.ofFn z = (blocks.map (List.map (BottomGate.eval x))).flatten := by
        apply List.ext_getElem
        · simp [lens, List.length_flatten, List.map_map, Function.comp_def]
        · intro i hi1 hi2
          have hflat2 : (blocks.map (List.map (BottomGate.eval x))).flatten =
              flatBots.map (BottomGate.eval x) := list_map_flatten_eq (BottomGate.eval x) blocks
          simp only [List.getElem_ofFn, hflat2, List.getElem_map]
          rfl
      calc
        splitBlocks lens (List.ofFn z)
            = splitBlocks ((blocks.map (List.map (BottomGate.eval x))).map List.length)
                (blocks.map (List.map (BottomGate.eval x))).flatten := by
              congr 1
        _ = blocks.map (List.map (BottomGate.eval x)) :=
            splitBlocks_eq_blocks_map (blocks.map (List.map (BottomGate.eval x)))
    have hunambig : ∀ grp ∈ splitBlocks lens (List.ofFn z),
        match (g.castLen hlen_trees.symm).polarity with
        | .orlike => grp.count true ≤ 1
        | .andlike => grp.count false ≤ 1 := by
      intro grp hgrp
      rw [hsplit_eq] at hgrp
      rcases List.mem_map.mp hgrp with ⟨blk, hblk_mem, rfl⟩
      rw [GKGate.castLen_polarity]
      cases hp : g.polarity <;> simp only [blocks, hp] at hblk_mem <;> dsimp only
      · rcases List.mem_map.mp hblk_mem with ⟨T, _, rfl⟩
        rw [List.map_map, count_map_bool_eq_countP]
        have heq_f : (dtToDNF T).countP (fun t => ((BottomGate.eval x ∘ BottomGate.andTerm) t == true)) =
            (dtToDNF T).countP (fun t => Term.eval t x) := by
          apply congrArg (fun f => List.countP f (dtToDNF T))
          funext t; simp [BottomGate.eval]
        rw [heq_f, dtToDNF_unambiguous]
        split_ifs <;> omega
      · rcases List.mem_map.mp hblk_mem with ⟨T, _, rfl⟩
        rw [List.map_map, count_map_bool_eq_countP]
        have heq_f : (dtToCNF T).countP (fun c => ((BottomGate.eval x ∘ BottomGate.orClause) c == false)) =
            (dtToCNF T).countP (fun c => !Clause.eval c x) := by
          apply congrArg (fun f => List.countP f (dtToCNF T))
          funext c; by_cases hc : Clause.eval c x <;> simp [BottomGate.eval, hc]
        rw [heq_f, dtToCNF_unambiguous]
        split_ifs <;> omega
    rw [GKGate.liftBlocks_eval_of_unambiguous lens (g.castLen hlen_trees.symm) z hunambig]
    rw [GKGate.castLen_eval, GKGate.castLen_polarity]
    congr 1; ext j
    have hblk_len : blocks.length = trees.length := by
      dsimp only [blocks]; cases g.polarity <;> simp
    have hj_b : j.val < blocks.length := hblk_len.symm ▸ j.isLt
    let mappedBlocks := blocks.map (List.map (BottomGate.eval x))
    let sp := splitBlocks lens (List.ofFn z)
    have hsp_len : j.val < sp.length := by
      dsimp [sp]; rw [splitBlocks_length]; exact hlen_trees.symm ▸ j.isLt
    have hget_grp : sp[j.val]'hsp_len = blocks[j.val].map (BottomGate.eval x) := by
      have h1 : sp[j.val]'hsp_len = mappedBlocks[j.val]'(by simp [mappedBlocks, hj_b]) := by
        have heq_opt : sp[j.val]? = mappedBlocks[j.val]? := congrArg (·[j.val]?) hsplit_eq
        rw [List.getElem?_eq_getElem hsp_len,
          List.getElem?_eq_getElem (by simp [mappedBlocks, hj_b])] at heq_opt
        exact Option.some.inj heq_opt
      rw [h1]
      simp only [mappedBlocks, List.getElem_map]
    have hj_t : j.val < trees.length := j.isLt
    cases hp : g.polarity
    · dsimp only
      change (sp[j.val]'hsp_len).any id = _
      rw [hget_grp]
      dsimp only [blocks]
      simp only [hp, List.getElem_map, List.map_map, List.any_map]
      have hev_any : (dtToDNF (trees[j.val]'hj_t)).any
          (id ∘ BottomGate.eval x ∘ BottomGate.andTerm) =
          DNF.eval (dtToDNF (trees[j.val]'hj_t)) x := rfl
      rw [hev_any, dtToDNF_eval]
    · dsimp only
      change (sp[j.val]'hsp_len).all id = _
      rw [hget_grp]
      dsimp only [blocks]
      simp only [hp, List.getElem_map, List.map_map, List.all_map]
      have hev_all : (dtToCNF (trees[j.val]'hj_t)).all
          (id ∘ BottomGate.eval x ∘ BottomGate.orClause) =
          CNF.eval (dtToCNF (trees[j.val]'hj_t)) x := rfl
      rw [hev_all, dtToCNF_eval]
  · unfold hybridBaseOfDTTrees at hb
    dsimp only at hb
    rcases List.mem_flatten.mp hb with ⟨blk, hblk_mem, hb_blk⟩
    cases hp : g.polarity <;> simp only [hp] at hblk_mem
    · rcases List.mem_map.mp hblk_mem with ⟨T, hT, rfl⟩
      rcases List.mem_map.mp hb_blk with ⟨t, ht, rfl⟩
      exact le_trans (dtToDNF_width T t ht) (hw T hT)
    · rcases List.mem_map.mp hblk_mem with ⟨T, hT, rfl⟩
      rcases List.mem_map.mp hb_blk with ⟨c, hc, rfl⟩
      exact le_trans (dtToCNF_width T c hc) (hw T hT)
  · unfold hybridBaseOfDTTrees
    dsimp only
    change flatBots.length ≤ trees.length * 2 ^ w
    dsimp only [flatBots]
    rw [List.length_flatten]
    have hsum_le : ∀ (ts : List (DT n Bool)),
        (∀ T ∈ ts, T.depth ≤ w) →
        ((match g.polarity with
          | .orlike => ts.map (fun T => (dtToDNF T).map BottomGate.andTerm)
          | .andlike => ts.map (fun T => (dtToCNF T).map BottomGate.orClause)).map List.length).sum ≤
          ts.length * 2 ^ w := by
      intro ts hts
      induction ts with
      | nil => cases g.polarity <;> simp
      | cons T ts' ih =>
          have hTw := hts T List.mem_cons_self
          have iht := ih (fun U hU => hts U (List.mem_cons_of_mem _ hU))
          have hpow : 2 ^ T.depth ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hTw
          cases hp : g.polarity <;> simp only [hp, List.map_cons, List.sum_cons, List.length_map,
              List.length_cons, Nat.succ_mul] at iht ⊢
          · have hd := le_trans (dtToDNF_length_le T) hpow
            omega
          · have hc := le_trans (dtToCNF_length_le T) hpow
            omega
    exact hsum_le trees hw

/-! ## Section 3: Canonical Decision Tree (`Alg 1`), Witnesses, Repaired `Alg 2` & `Thm 20` -/

/-- Recursive sweep implementing Kumar's Algorithm 1 (`CDT`) on remaining suffix `rem` at starting
index `base`, tracking fixed term evaluations `fix` and satisfied count `ctr < k`. -/
def gc0CDTAux {n m k : Nat} (g : GKGate m k) (terms : List (Term n)) (hm : terms.length = m) :
    (rem : List (Term n)) → Nat → (Fin m → Bool) → Nat → Restr n → DT n Bool
  | [], _, fix, ctr, _ =>
      if k ≤ ctr then DT.leaf g.constVal else DT.leaf (g.eval fix)
  | T :: rest, base, fix, ctr, ρ =>
      if _hctr : k ≤ ctr then DT.leaf g.constVal
      else
        match Term.restrict T ρ with
        | none =>
            let fix' := fun j : Fin m => if j.val = base then false else fix j
            gc0CDTAux g terms hm rest (base + 1) fix' ctr ρ
        | some [] =>
            let fix' := fun j : Fin m => if j.val = base then true else fix j
            let ctr' := ctr + 1
            if k ≤ ctr' then DT.leaf g.constVal
            else gc0CDTAux g terms hm rest (base + 1) fix' ctr' ρ
        | some (l :: ls) =>
            branchAll ((l :: ls).map Lit.var) (fun ρ' =>
              match Term.restrict T ρ' with
              | none =>
                  let fix' := fun j : Fin m => if j.val = base then false else fix j
                  gc0CDTAux g terms hm rest (base + 1) fix' ctr ρ'
              | some _ =>
                  let fix' := fun j : Fin m => if j.val = base then true else fix j
                  let ctr' := ctr + 1
                  if k ≤ ctr' then DT.leaf g.constVal
                  else gc0CDTAux g terms hm rest (base + 1) fix' ctr' ρ') ρ

/-- Canonical decision tree (`Kumar '23` Algorithm 1) for a normalized `orlike` `CleanOrlikeGK`
under partial restriction `ρ`. -/
def gc0CDT {n k : Nat} (C : CleanOrlikeGK n k) (ρ : Restr n) : DT n Bool :=
  gc0CDTAux C.gate C.terms rfl C.terms 0 (fun _ => false) 0 ρ

private theorem applyRestr_setVars_agree {n : Nat} (ρ : Restr n) (vs : List (Fin n))
    (x : Fin n → Bool) (hagree : ∀ v ∈ vs, (ρ v).getD (x v) = x v) :
    applyRestr (setVars ρ (vs.map (fun v => (v, x v)))) x = applyRestr ρ x := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, setVars_cons] at ih ⊢
      have hagree' : ∀ u ∈ vs, ((Function.update ρ v (some (x v))) u).getD (x u) = x u := by
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [Function.update_self]
        · simpa [Function.update_of_ne huv] using hagree u (List.mem_cons_of_mem _ hu)
      rw [ih (Function.update ρ v (some (x v))) hagree']
      funext i
      by_cases hi : i = v
      · subst hi
        have hv := hagree i List.mem_cons_self
        simpa [applyRestr, Function.update_self] using hv.symm
      · simp [applyRestr, Function.update_of_ne hi]

/-- `setVars` leaves coordinates outside the list unchanged. -/
theorem setVars_eq_of_not_mem {n : Nat} (r : Restr n) (qs : List (Fin n × Bool))
    (i : Fin n) (hni : ∀ q ∈ qs, q.1 ≠ i) :
    (setVars r qs) i = r i := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih =>
      simp only [setVars_cons] at ih ⊢
      have hne : q.1 ≠ i := hni q List.mem_cons_self
      rw [ih (Function.update r q.1 (some q.2)) (fun p hp => hni p (List.mem_cons_of_mem _ hp))]
      rw [Function.update_of_ne hne.symm]

private theorem setVars_extends_of_all_none {n : Nat} (r : Restr n) (qs : List (Fin n × Bool))
    (hnone : ∀ q ∈ qs, r q.1 = none) :
    Restr.Extends r (setVars r qs) := by
  intro i b hib
  have hni : ∀ q ∈ qs, q.1 ≠ i := by
    intro q hq hqi
    have hn := hnone q hq
    rw [hqi, hib] at hn
    cases hn
  rw [setVars_eq_of_not_mem r qs i hni]
  exact hib

/-- Coordinates set by `setVars` or already fixed remain non-`none`. -/
theorem setVars_mem_ne_none {n : Nat} (r : Restr n) (qs : List (Fin n × Bool)) (v : Fin n) :
    (v ∈ qs.map Prod.fst ∨ r v ≠ none) → (setVars r qs) v ≠ none := by
  induction qs generalizing r with
  | nil =>
      rintro (h | h)
      · simp at h
      · exact h
  | cons q qs ih =>
      intro hv
      simp only [setVars_cons]
      apply ih
      rcases hv with hmem | hr
      · simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · right; simp [Function.update_self]
        · left; exact htl
      · by_cases hvq : v = q.1
        · subst hvq; right; simp [Function.update_self]
        · right; simp [Function.update_of_ne hvq, hr]

private theorem applyRestr_of_extends {n : Nat} {ρ ρ' : Restr n} (hext : Restr.Extends ρ ρ')
    (x : Fin n → Bool) :
    applyRestr ρ (applyRestr ρ' x) = applyRestr ρ' x := by
  funext i
  cases h : ρ i with
  | none => simp [applyRestr, h]
  | some b =>
      have h' := hext i b h
      simp [applyRestr, h, h']

private theorem term_restrict_nil_of_extends_fixed {n : Nat} {t lits lits' : Term n}
    {ρ ρ' : Restr n} (hres : Term.restrict t ρ = some lits)
    (hext : Restr.Extends ρ ρ') (hfix : ∀ l ∈ lits, ρ' l.var ≠ none)
    (hres' : Term.restrict t ρ' = some lits') :
    lits' = [] := by
  induction t generalizing lits lits' with
  | nil =>
      simp [Term.restrict] at hres'
      exact hres'
  | cons l ls ih =>
      simp only [Term.restrict] at hres hres'
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · simp [hl] at hres
          · rw [hl] at hres
            have hl' : l.restrict ρ' = some true := by
              simp only [Lit.restrict] at hl ⊢
              cases hρv : ρ l.var with
              | none => rw [hρv] at hl; cases hl
              | some v =>
                  rw [hρv] at hl
                  rw [hext l.var v hρv]
                  exact hl
            rw [hl'] at hres'
            exact ih hres hfix hres'
      | none =>
          rw [hl] at hres
          rcases Option.map_eq_some_iff.mp hres with ⟨ls₀, hls₀, rfl⟩
          have hl_fix : ρ' l.var ≠ none := hfix l List.mem_cons_self
          have hl' : l.restrict ρ' = some true := by
            cases hopt : l.restrict ρ' with
            | none =>
                simp only [Lit.restrict] at hopt
                cases hρ'v : ρ' l.var with
                | none => exact absurd hρ'v hl_fix
                | some b => rw [hρ'v] at hopt; cases hopt
            | some b =>
                cases b
                · rw [hopt] at hres'; cases hres'
                · rfl
          rw [hl'] at hres'
          exact ih hls₀ (fun a ha => hfix a (List.mem_cons_of_mem _ ha)) hres'

/-- **`Kumar '23` Claim 21 (`gc0CDT_spec`):**
Under any restriction `ρ`, `gc0CDT C ρ` computes `C` on `applyRestr ρ x`; moreover, when `C` is
clean (`C.IsClean`), `gc0CDT C ρ` satisfies `DT.AllLive ρ`. -/
theorem gc0CDT_spec {n k : Nat} (C : CleanOrlikeGK n k) (ρ : Restr n) :
    (∀ x, (gc0CDT C ρ).eval x = C.eval (applyRestr ρ x)) ∧
    (C.IsClean → DT.AllLive ρ (gc0CDT C ρ)) := by
  have haux : ∀ (rem : List (Term n)) (base : Nat) (fix : Fin C.terms.length → Bool)
      (ctr : Nat) (ρ' : Restr n),
      base + rem.length = C.terms.length →
      C.terms.drop base = rem →
      ctr = (Finset.univ.filter (fun j : Fin C.terms.length => j.val < base ∧ fix j = true)).card →
      (∀ (j : Fin C.terms.length), j.val < base →
        ∀ x, fix j = Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ' x)) →
      (∀ x, (gc0CDTAux C.gate C.terms rfl rem base fix ctr ρ').eval x =
        C.eval (applyRestr ρ' x)) ∧
      (C.IsClean → DT.AllLive ρ' (gc0CDTAux C.gate C.terms rfl rem base fix ctr ρ')) := by
    intro rem
    induction rem with
    | nil =>
        intro base fix ctr ρ' hlen hdrop hctr hfix
        have hbase : base = C.terms.length := by simpa using hlen
        refine ⟨fun x => ?_, fun _ => ?_⟩
        · unfold gc0CDTAux
          by_cases hk : k ≤ ctr
          · simp only [hk, ↓reduceIte, DT.eval]
            apply Eq.symm
            apply C.gate.tail_const
            rw [C.gate_pol]
            unfold boolHammingWeight
            have hsub : Finset.univ.filter (fun j : Fin C.terms.length => j.val < base ∧ fix j = true) ⊆
                Finset.univ.filter (fun j : Fin C.terms.length =>
                  Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ' x) = true) := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨hjb, hfj⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [← hfix j hjb x, hfj]
            exact le_trans hk (by rw [hctr]; exact Finset.card_le_card hsub)
          · simp only [hk, ↓reduceIte, DT.eval]
            change C.gate.eval fix = C.gate.eval (fun j => Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ' x))
            congr 1; ext j
            exact hfix j (hbase.symm ▸ j.isLt) x
        · unfold gc0CDTAux
          split_ifs <;> trivial
    | cons T rest ih =>
        intro base fix ctr ρ' hlen hdrop hctr hfix
        have hbase_lt : base < C.terms.length := by simp at hlen; omega
        have hT_eq : C.terms[base]'hbase_lt = T := by
          have := congrArg List.head? hdrop
          rw [List.head?_drop, List.getElem?_eq_getElem hbase_lt] at this
          exact Option.some.inj this
        have hT_mem : T ∈ C.terms := hT_eq ▸ List.getElem_mem hbase_lt
        have hdrop_next : C.terms.drop (base + 1) = rest := by
          have h1 : C.terms.drop base = (C.terms[base]'hbase_lt) :: C.terms.drop (base + 1) :=
            List.drop_eq_getElem_cons hbase_lt
          rw [h1] at hdrop
          exact (List.cons.inj hdrop).2
        have hlen_next : (base + 1) + rest.length = C.terms.length := by
          simp only [List.length_cons] at hlen; omega
        by_cases hk : k ≤ ctr
        · refine ⟨fun x => ?_, fun _ => ?_⟩
          · unfold gc0CDTAux
            simp only [hk, ↓reduceDIte, DT.eval]
            apply Eq.symm
            apply C.gate.tail_const
            rw [C.gate_pol]
            unfold boolHammingWeight
            have hsub : Finset.univ.filter (fun j : Fin C.terms.length => j.val < base ∧ fix j = true) ⊆
                Finset.univ.filter (fun j : Fin C.terms.length =>
                  Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ' x) = true) := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨hjb, hfj⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [← hfix j hjb x, hfj]
            exact le_trans hk (by rw [hctr]; exact Finset.card_le_card hsub)
          · unfold gc0CDTAux
            simp only [hk, ↓reduceDIte]
            trivial
        · have hstep : ∀ (ρ'' : Restr n) (hfix_ρ'' : ∀ (j : Fin C.terms.length), j.val < base →
                ∀ x, fix j = Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ'' x))
              (bT : Bool) (hbT : ∀ x, Term.eval T (applyRestr ρ'' x) = bT),
              let fix' := fun j : Fin C.terms.length => if j.val = base then bT else fix j
              let ctr' := if bT then ctr + 1 else ctr
              (ctr' = (Finset.univ.filter (fun j : Fin C.terms.length =>
                  j.val < base + 1 ∧ fix' j = true)).card) ∧
              (∀ (j : Fin C.terms.length), j.val < base + 1 →
                ∀ x, fix' j = Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ'' x)) := by
            intro ρ'' hfix_ρ'' bT hbT fix' ctr'
            refine ⟨?_, fun j hj x => ?_⟩
            · have heq_flt : Finset.univ.filter (fun j : Fin C.terms.length =>
                  j.val < base + 1 ∧ fix' j = true) =
                  (if bT then insert ⟨base, hbase_lt⟩ else id)
                    (Finset.univ.filter (fun j : Fin C.terms.length =>
                      j.val < base ∧ fix j = true)) := by
                cases bT
                · simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fix']
                  constructor
                  · rintro ⟨hjlt, hfj⟩
                    by_cases heqb : j.val = base
                    · simp [heqb] at hfj
                    · exact ⟨by omega, by simpa [heqb] using hfj⟩
                  · rintro ⟨hjlt, hfj⟩
                    refine ⟨by omega, ?_⟩
                    have hne : j.val ≠ base := by omega
                    simp [hne, hfj]
                · simp only [↓reduceIte]
                  ext j
                  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, fix']
                  constructor
                  · rintro ⟨hjlt, hfj⟩
                    by_cases heqb : j.val = base
                    · left; exact Fin.ext heqb
                    · right; exact ⟨by omega, by simpa [heqb] using hfj⟩
                  · rintro (rfl | ⟨hjlt, hfj⟩)
                    · simp
                    · refine ⟨by omega, ?_⟩
                      have hne : j.val ≠ base := by omega
                      simp [hne, hfj]
              rw [heq_flt]
              cases bT
              · simpa [ctr'] using hctr
              · have hnot : (⟨base, hbase_lt⟩ : Fin C.terms.length) ∉
                    Finset.univ.filter (fun j : Fin C.terms.length => j.val < base ∧ fix j = true) := by
                  simp
                simp [ctr', Finset.card_insert_of_notMem hnot, hctr]
            · by_cases heqb : j.val = base
              · simp only [fix', heqb, ↓reduceIte]
                rw [hT_eq, hbT x]
              · simp only [fix', heqb, ↓reduceIte]
                exact hfix_ρ'' j (by omega) x
          cases hres : Term.restrict T ρ' with
          | none =>
              have hst := hstep ρ' hfix false (fun x => Term.eval_applyRestr_of_restrict_none T ρ' hres x)
              have ih_res := ih (base + 1) _ ctr ρ' hlen_next hdrop_next hst.1 hst.2
              refine ⟨fun x => ?_, fun hc => ?_⟩
              · unfold gc0CDTAux
                simp only [hk, ↓reduceDIte, hres]
                exact ih_res.1 x
              · unfold gc0CDTAux
                simp only [hk, ↓reduceDIte, hres]
                exact ih_res.2 hc
          | some lits =>
              cases lits with
              | nil =>
                  have hst := hstep ρ' hfix true
                    (fun x => Term.eval_applyRestr_of_restrict_some T ρ' [] hres x)
                  have ih_res := ih (base + 1) _ (ctr + 1) ρ' hlen_next hdrop_next hst.1 hst.2
                  refine ⟨fun x => ?_, fun hc => ?_⟩
                  · unfold gc0CDTAux
                    simp only [hk, ↓reduceDIte, hres]
                    by_cases hk' : k ≤ ctr + 1
                    · simp only [hk', ↓reduceIte, DT.eval]
                      apply Eq.symm; apply C.gate.tail_const; rw [C.gate_pol]
                      unfold boolHammingWeight
                      have hsub : Finset.univ.filter (fun j : Fin C.terms.length =>
                            j.val < base + 1 ∧ (fun j => if j.val = base then true else fix j) j = true) ⊆
                          Finset.univ.filter (fun j : Fin C.terms.length =>
                            Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ' x) = true) := by
                        intro j hj
                        rcases (Finset.mem_filter.mp hj).2 with ⟨hjb, hfj⟩
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                        rw [← hst.2 j hjb x, hfj]
                      have hctr' : ctr + 1 = (Finset.univ.filter (fun j : Fin C.terms.length =>
                          j.val < base + 1 ∧ (fun j => if j.val = base then true else fix j) j = true)).card := by
                        simpa using hst.1
                      exact le_trans hk' (by rw [hctr']; exact Finset.card_le_card hsub)
                    · simp only [hk', ↓reduceIte]
                      exact ih_res.1 x
                  · unfold gc0CDTAux
                    simp only [hk, ↓reduceDIte, hres]
                    split_ifs
                    · trivial
                    · exact ih_res.2 hc
              | cons l ls =>
                  have hspec := Term.restrict_some_spec T ρ' (l :: ls) hres
                  have hcont_spec : ∀ (vals : List (Fin n × Bool)),
                      vals.map Prod.fst = (l :: ls).map Lit.var →
                      let ρ'' := setVars ρ' vals
                      (∀ x, (match Term.restrict T ρ'' with
                        | none =>
                            gc0CDTAux C.gate C.terms rfl rest (base + 1)
                              (fun j => if j.val = base then false else fix j) ctr ρ''
                        | some _ =>
                            if k ≤ ctr + 1 then DT.leaf C.gate.constVal
                            else gc0CDTAux C.gate C.terms rfl rest (base + 1)
                              (fun j => if j.val = base then true else fix j) (ctr + 1) ρ'').eval x =
                        C.eval (applyRestr ρ'' x)) ∧
                      (C.IsClean → DT.AllLive ρ'' (match Term.restrict T ρ'' with
                        | none =>
                            gc0CDTAux C.gate C.terms rfl rest (base + 1)
                              (fun j => if j.val = base then false else fix j) ctr ρ''
                        | some _ =>
                            if k ≤ ctr + 1 then DT.leaf C.gate.constVal
                            else gc0CDTAux C.gate C.terms rfl rest (base + 1)
                              (fun j => if j.val = base then true else fix j) (ctr + 1) ρ'')) := by
                    intro vals hvals
                    dsimp only
                    set ρ'' := setVars ρ' vals
                    have hnone_vals : ∀ q ∈ vals, ρ' q.1 = none := by
                      intro q hq
                      have hmem_v : q.1 ∈ (l :: ls).map Lit.var := hvals ▸ List.mem_map_of_mem hq
                      rcases List.mem_map.mp hmem_v with ⟨l₁, hl₁, hl₁eq⟩
                      simpa [hl₁eq] using (hspec.1 l₁ hl₁).2
                    have hext : Restr.Extends ρ' ρ'' := setVars_extends_of_all_none ρ' vals hnone_vals
                    have hfix_ext : ∀ (j : Fin C.terms.length), j.val < base →
                        ∀ x, fix j = Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ'' x) := by
                      intro j hj x
                      rw [← applyRestr_of_extends hext x]
                      exact hfix j hj (applyRestr ρ'' x)
                    cases hres'' : Term.restrict T ρ'' with
                    | none =>
                        have hst := hstep ρ'' hfix_ext false
                          (fun x => Term.eval_applyRestr_of_restrict_none T ρ'' hres'' x)
                        have ih_res := ih (base + 1) _ ctr ρ'' hlen_next hdrop_next hst.1 hst.2
                        exact ⟨ih_res.1, ih_res.2⟩
                    | some lits'' =>
                        have hlits''_nil : lits'' = [] := by
                          apply term_restrict_nil_of_extends_fixed hres hext _ hres''
                          intro l₀ hl₀
                          have hv_mem : l₀.var ∈ vals.map Prod.fst :=
                            hvals ▸ List.mem_map_of_mem hl₀
                          exact setVars_mem_ne_none ρ' vals l₀.var (Or.inl hv_mem)
                        subst hlits''_nil
                        have hst := hstep ρ'' hfix_ext true
                          (fun x => Term.eval_applyRestr_of_restrict_some T ρ'' [] hres'' x)
                        have ih_res := ih (base + 1) _ (ctr + 1) ρ'' hlen_next hdrop_next hst.1 hst.2
                        refine ⟨fun x => ?_, fun hc => ?_⟩
                        · by_cases hk' : k ≤ ctr + 1
                          · simp only [hk', ↓reduceIte, DT.eval]
                            apply Eq.symm; apply C.gate.tail_const; rw [C.gate_pol]
                            unfold boolHammingWeight
                            have hsub : Finset.univ.filter (fun j : Fin C.terms.length =>
                                  j.val < base + 1 ∧ (fun j => if j.val = base then true else fix j) j = true) ⊆
                                Finset.univ.filter (fun j : Fin C.terms.length =>
                                  Term.eval (C.terms[j.val]'j.isLt) (applyRestr ρ'' x) = true) := by
                              intro j hj
                              rcases (Finset.mem_filter.mp hj).2 with ⟨hjb, hfj⟩
                              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                              rw [← hst.2 j hjb x, hfj]
                            have hctr' : ctr + 1 = (Finset.univ.filter (fun j : Fin C.terms.length =>
                                j.val < base + 1 ∧ (fun j => if j.val = base then true else fix j) j = true)).card := by
                              simpa using hst.1
                            exact le_trans hk' (by rw [hctr']; exact Finset.card_le_card hsub)
                          · simp only [hk', ↓reduceIte]
                            exact ih_res.1 x
                        · split_ifs
                          · trivial
                          · exact ih_res.2 hc
                  refine ⟨fun x => ?_, fun hc => ?_⟩
                  · unfold gc0CDTAux
                    simp only [hk, ↓reduceDIte, hres]
                    rw [branchAll_eval]
                    set vals := ((l :: ls).map Lit.var).map (fun v => (v, x v))
                    have hvals_eq : vals.map Prod.fst = (l :: ls).map Lit.var := by
                      simp [vals, List.map_map, Function.comp_def]
                    have h1 := (hcont_spec vals hvals_eq).1 x
                    have hagree : ∀ v ∈ (l :: ls).map Lit.var, (ρ' v).getD (x v) = x v := by
                      intro v hv
                      rcases List.mem_map.mp hv with ⟨l₁, hl₁, rfl⟩
                      simp [(hspec.1 l₁ hl₁).2]
                    rw [applyRestr_setVars_agree ρ' ((l :: ls).map Lit.var) x hagree] at h1
                    exact h1
                  · unfold gc0CDTAux
                    simp only [hk, ↓reduceDIte, hres]
                    have hclean_lits : Term.IsClean (l :: ls) := hspec.2.2.2 (hc T hT_mem)
                    apply branchAll_allLive ((l :: ls).map Lit.var) _ ρ' hclean_lits
                    · intro v hv
                      rcases List.mem_map.mp hv with ⟨l₁, hl₁, rfl⟩
                      exact (hspec.1 l₁ hl₁).2
                    · intro vals hvals
                      exact (hcont_spec vals hvals).2 hc
  exact haux C.terms 0 (fun _ => false) 0 ρ (by simp) rfl (by simp) (fun j hj => by omega)

/-- Convenience extraction of evaluation correctness (`gc0CDT_eval`) from `gc0CDT_spec`. -/
theorem gc0CDT_eval {n k : Nat} (C : CleanOrlikeGK n k) (ρ : Restr n) (x : Fin n → Bool) :
    (gc0CDT C ρ).eval x = C.eval (applyRestr ρ x) :=
  (gc0CDT_spec C ρ).1 x

/-- Convenience extraction of live-variable query invariant (`gc0CDT_allLive`) from `gc0CDT_spec`. -/
theorem gc0CDT_allLive {n k : Nat} (C : CleanOrlikeGK n k) (hc : C.IsClean) (ρ : Restr n) :
    DT.AllLive ρ (gc0CDT C ρ) :=
  (gc0CDT_spec C ρ).2 hc

/-- Relative positions in `T : Term n` whose literals remain live (`none`) under restriction `ρ`. -/
def livePosListAux {n : Nat} : (T : Term n) → Restr n → List (Fin T.length)
  | [], _ => []
  | l :: ls, ρ =>
      match l.restrict ρ with
      | none => ⟨0, Nat.succ_pos _⟩ :: (livePosListAux ls ρ).map Fin.succ
      | some _ => (livePosListAux ls ρ).map Fin.succ

private theorem livePosListAux_nodup {n : Nat} :
    ∀ (T : Term n) (ρ : Restr n), (livePosListAux T ρ).Nodup
  | [], _ => List.nodup_nil
  | l :: ls, ρ => by
      have ih := livePosListAux_nodup ls ρ
      have hinj : (livePosListAux ls ρ |>.map Fin.succ).Nodup :=
        List.Nodup.map (Fin.succ_injective (n := ls.length)) ih
      simp only [livePosListAux]
      cases l.restrict ρ with
      | some _ => exact hinj
      | none =>
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, hinj⟩
          rcases List.mem_map.mp hmem with ⟨p, _, hp⟩
          exact Fin.succ_ne_zero p hp

private theorem livePosListAux_map_eq_of_restrict_some {n : Nat} :
    ∀ (T : Term n) (ρ : Restr n) (lits : List (Lit n)),
      Term.restrict T ρ = some lits →
      (livePosListAux T ρ).map (fun p => T[p.val]'p.isLt) = lits
  | [], _, lits, hres => by
      simp [Term.restrict, livePosListAux] at hres ⊢
      exact hres
  | l :: ls, ρ, lits, hres => by
      simp only [Term.restrict] at hres
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · simp [hl] at hres
          · rw [hl] at hres
            simp only [livePosListAux, hl, List.map_map]
            exact livePosListAux_map_eq_of_restrict_some ls ρ lits hres
      | none =>
          rw [hl] at hres
          rcases Option.map_eq_some_iff.mp hres with ⟨ls₀, hls₀, rfl⟩
          simp only [livePosListAux, hl, List.map_cons, List.getElem_cons_zero, List.map_map]
          congr 1
          exact livePosListAux_map_eq_of_restrict_some ls ρ ls₀ hls₀

/-- A single step inside a partial `t`-witness (`Kumar '23` Definition 24): relative positions `pos`
within a term of width `w` together with the CDT query replies `assign` (`pos.length` bits). -/
structure PartialStep (w : Nat) where
  -- Strictly distinct positions within a width-`w` bottom term (`[]` when `s_i = 0`).
  pos : List (Fin w)
  -- Binary query replies matching `pos.length`.
  assign : List Bool
  -- Position indices are pairwise distinct.
  pos_nodup : pos.Nodup
  -- Length invariant linking `assign` to `pos`.
  len_eq : assign.length = pos.length
  deriving DecidableEq

/-- Updates a Boolean input assignment `z : Fin n → Bool` along an explicit `(var, val)` list. -/
def setBoolVars {n : Nat} (z : Fin n → Bool) : List (Fin n × Bool) → Fin n → Bool
  | [], x => z x
  | (v, b) :: rest, x => setBoolVars (Function.update z v b) rest x

@[simp] private theorem setBoolVars_nil {n : Nat} (z : Fin n → Bool) :
    setBoolVars z [] = z := by
  funext x; rfl

@[simp] private theorem setBoolVars_cons {n : Nat} (z : Fin n → Bool) (q : Fin n × Bool)
    (qs : List (Fin n × Bool)) :
    setBoolVars z (q :: qs) = setBoolVars (Function.update z q.1 q.2) qs := by
  funext x; rfl

/-- Updating a completion via `setBoolVars` commutes with `setVars` under `applyRestr`. -/
theorem setBoolVars_applyRestr {n : Nat} (ρ : Restr n) (y : Fin n → Bool) :
    ∀ qs : List (Fin n × Bool),
      setBoolVars (applyRestr ρ y) qs = applyRestr (setVars ρ qs) y
  | [] => by funext i; simp
  | (v, b) :: qs => by
      have heq : Function.update (applyRestr ρ y) v b =
          applyRestr (Function.update ρ v (some b)) y := by
        funext i
        by_cases hiv : i = v
        · subst hiv; simp [applyRestr, Function.update_self]
        · simp [applyRestr, Function.update_of_ne hiv]
      rw [setBoolVars_cons, heq, setVars_cons, setBoolVars_applyRestr]

/-- Finds the smallest index `j ≥ base` in `terms` such that `Term.eval terms[j] z = true`. -/
def findFirstSatTermAux {n : Nat} (terms : List (Term n)) (z : Fin n → Bool) :
    List (Term n) → Nat → Option (Fin terms.length)
  | [], _ => none
  | T :: rest, idx =>
      if hlt : idx < terms.length then
        if Term.eval T z then some ⟨idx, hlt⟩
        else findFirstSatTermAux terms z rest (idx + 1)
      else none

private theorem findFirstSatTermAux_spec {n : Nat} (terms : List (Term n)) (z : Fin n → Bool) :
    ∀ (rem : List (Term n)) (idx : Nat),
      idx + rem.length = terms.length →
      terms.drop idx = rem →
      ∀ j : Fin terms.length,
        idx ≤ j.val →
        (∀ i : Fin terms.length, idx ≤ i.val → i.val < j.val →
          Term.eval (terms[i.val]'i.isLt) z = false) →
        Term.eval (terms[j.val]'j.isLt) z = true →
        findFirstSatTermAux terms z rem idx = some j
  | [], idx, hlen, _, j, hle, _, _ => by
      have hj : j.val < terms.length := j.isLt
      simp at hlen; omega
  | T :: rest, idx, hlen, hdrop, j, hle, hfalse, htrue => by
      have hidx : idx < terms.length := by simp at hlen; omega
      have hT_eq : terms[idx]'hidx = T := by
        have := congrArg List.head? hdrop
        rw [List.head?_drop, List.getElem?_eq_getElem hidx] at this
        exact Option.some.inj this
      have hdrop_next : terms.drop (idx + 1) = rest := by
        have h1 := List.drop_eq_getElem_cons hidx
        rw [h1] at hdrop
        exact (List.cons.inj hdrop).2
      have hlen_next : (idx + 1) + rest.length = terms.length := by
        simp only [List.length_cons] at hlen; omega
      unfold findFirstSatTermAux
      simp only [hidx, ↓reduceDIte]
      by_cases hjeq : j.val = idx
      · have hTev : Term.eval T z = true := by
          have hEq : T = (terms[j.val]'j.isLt) := by
            rw [← hT_eq]; congr 1; exact hjeq.symm
          rw [hEq]; exact htrue
        simp only [hTev, ↓reduceIte, Option.some.injEq]
        exact Fin.ext hjeq.symm
      · have hjgt : idx < j.val := by omega
        have hTev : Term.eval T z = false := by
          rw [← hT_eq]
          exact hfalse ⟨idx, hidx⟩ (le_refl idx) hjgt
        simp only [hTev, Bool.false_eq_true, ↓reduceIte]
        exact findFirstSatTermAux_spec terms z rest (idx + 1) hlen_next hdrop_next j
          (by omega) (fun i hi1 hi2 => hfalse i (by omega) hi2) htrue

/-- **`[KUM23-E2]` Repaired Algorithm 2 (`repairedWitnessSearcherAux`):**
Deterministically searches `C.terms` starting from `base` for the first satisfied term `C_{ℓ_ctr}(z)`,
extracts the live variable indices `vars` via `step.pos` (halting with `none` on out-of-bounds,
duplicate variables, or overlap with `accVars`), overwrites `curZ` on `vars` with `step.assign`,
and returns `some (collected, accVars')`. -/
def repairedWitnessSearcherAux {n k w : Nat} (C : CleanOrlikeGK n k) (steps : List (PartialStep w))
    (base : Nat) (curZ : Fin n → Bool) (accVars : Finset (Fin n)) :
    Option (List (Fin n) × Finset (Fin n)) :=
  match steps with
  | [] => some ([], accVars)
  | step :: rest =>
      match findFirstSatTermAux C.terms curZ (C.terms.drop base) base with
      | none => none
      | some idx =>
          let T := C.terms[idx.val]'idx.isLt
          if hbd : ∀ p ∈ step.pos, p.val < T.length then
            let vars : List (Fin n) :=
              step.pos.attach.map (fun ⟨p, hp⟩ => (T[p.val]'(hbd p hp)).var)
            if _hdisj : vars.Nodup ∧ ∀ v ∈ vars, v ∉ accVars then
              let curZ' := setBoolVars curZ (vars.zip step.assign)
              let accVars' := accVars ∪ vars.toFinset
              match repairedWitnessSearcherAux C rest (idx.val + 1) curZ' accVars' with
              | none => none
              | some (vsRest, finAcc) => some (vars ++ vsRest, finAcc)
            else none
          else none

/-- Repaired Algorithm 2 (`repairedWitnessSearcher`): returns `some I'` only if every step
succeeds without overlap, guaranteeing `I'.card = (steps.map (·.pos.length)).sum`. -/
def repairedWitnessSearcher {n k w : Nat} (C : CleanOrlikeGK n k)
    (steps : List (PartialStep w)) (z : Fin n → Bool) : Option (Finset (Fin n)) :=
  (repairedWitnessSearcherAux C steps 0 z ∅).map Prod.snd

/-- Repaired Algorithm 2 outputting both the ordered queried variables list and final variable set. -/
def repairedWitnessSearcherVars {n k w : Nat} (C : CleanOrlikeGK n k)
    (steps : List (PartialStep w)) (z : Fin n → Bool) : Option (List (Fin n)) :=
  (repairedWitnessSearcherAux C steps 0 z ∅).map Prod.fst

/-- Correctness invariant and variable-disjointness of `repairedWitnessSearcherAux`. -/
theorem repairedWitnessSearcherAux_spec {n k w : Nat} (C : CleanOrlikeGK n k) :
    ∀ (steps : List (PartialStep w)) (base : Nat) (curZ : Fin n → Bool)
      (accVars : Finset (Fin n)) (vs : List (Fin n)) (finVars : Finset (Fin n)),
      repairedWitnessSearcherAux C steps base curZ accVars = some (vs, finVars) →
      vs.Nodup ∧ (∀ v ∈ vs, v ∉ accVars) ∧
      vs.length = (steps.map (fun st => st.pos.length)).sum ∧
      finVars = accVars ∪ vs.toFinset ∧
      finVars.card = accVars.card + (steps.map (fun st => st.pos.length)).sum
  | [], base, curZ, accVars, vs, finVars, h => by
      simp only [repairedWitnessSearcherAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | step :: rest, base, curZ, accVars, vs, finVars, h => by
      simp only [repairedWitnessSearcherAux] at h
      cases hfind : findFirstSatTermAux C.terms curZ (C.terms.drop base) base with
      | none => rw [hfind] at h; cases h
      | some idx =>
          rw [hfind] at h
          dsimp only at h
          split_ifs at h with hbd hdisj
          let T := C.terms[idx.val]'idx.isLt
          let vars : List (Fin n) :=
            step.pos.attach.map (fun ⟨p, hp⟩ => (T[p.val]'(hbd p hp)).var)
          cases hrec : repairedWitnessSearcherAux C rest (idx.val + 1)
              (setBoolVars curZ (vars.zip step.assign)) (accVars ∪ vars.toFinset) with
          | none => rw [hrec] at h; cases h
          | some p =>
              rw [hrec] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ih := repairedWitnessSearcherAux_spec C rest (idx.val + 1)
                (setBoolVars curZ (vars.zip step.assign)) (accVars ∪ vars.toFinset) p.1 p.2 hrec
              have hvars_len : vars.length = step.pos.length := by
                simp [vars, List.length_map, List.length_attach]
              have hnd : (vars ++ p.1).Nodup := by
                refine List.nodup_append.mpr ⟨hdisj.1, ih.1, fun a ha b hb heq => ?_⟩
                subst heq
                exact (ih.2.1 a hb) (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
              have hnot : ∀ v ∈ vars ++ p.1, v ∉ accVars := by
                intro v hv
                rcases List.mem_append.mp hv with h1 | h2
                · exact hdisj.2 v h1
                · intro ha
                  exact (ih.2.1 v h2) (Finset.mem_union_left _ ha)
              have hlen : (vars ++ p.1).length =
                  (List.map (fun st : PartialStep w => st.pos.length) (step :: rest)).sum := by
                simp only [List.length_append, hvars_len, ih.2.2.1, List.map_cons, List.sum_cons]
              have hfin : p.2 = accVars ∪ (vars ++ p.1).toFinset := by
                rw [ih.2.2.2.1, List.toFinset_append, Finset.union_assoc]
              have hdisj_f : Disjoint accVars vars.toFinset := by
                refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
                exact hdisj.2 v (List.mem_toFinset.mp hv2) hv1
              have hcard_u : (accVars ∪ vars.toFinset).card = accVars.card + step.pos.length := by
                rw [Finset.card_union_of_disjoint hdisj_f, List.toFinset_card_of_nodup hdisj.1,
                  hvars_len]
              have hcard : p.2.card =
                  accVars.card +
                    (List.map (fun st : PartialStep w => st.pos.length) (step :: rest)).sum := by
                rw [ih.2.2.2.2, hcard_u, List.map_cons, List.sum_cons, Nat.add_assoc]
              exact ⟨hnd, hnot, hlen, hfin, hcard⟩

/-- Cardinality soundness (`hS_card`) of `repairedWitnessSearcher` on arbitrary `z`. -/
theorem repairedWitnessSearcher_card {n k w : Nat} (C : CleanOrlikeGK n k)
    (steps : List (PartialStep w)) (z : Fin n → Bool) (I' : Finset (Fin n)) :
    repairedWitnessSearcher C steps z = some I' →
    I'.card = (steps.map (fun st => st.pos.length)).sum := by
  intro h
  unfold repairedWitnessSearcher at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨vs, finVars⟩, haux, rfl⟩
  have hsp := repairedWitnessSearcherAux_spec C steps 0 z ∅ vs finVars haux
  simpa using hsp.2.2.2.2

private def termLitAt {n : Nat} (T : Term n) (i : Nat) (h : i < T.length) : Lit n :=
  T[i]'h

/-- Soundness predicate asserting `(steps, pairs)` witnesses a genuine `gc0CDT` execution path
under `ρ'` starting at term index `base`, with uniquely determined witness variable values `pairs`
(`(vars.zip σ_vals)`). -/
inductive PartialWitnessTrail {n k w : Nat} (C : CleanOrlikeGK n k) :
    Restr n → Nat → List (PartialStep w) → List (Fin n × Bool) → Prop where
  | nil (ρ' : Restr n) (base : Nat) :
      PartialWitnessTrail C ρ' base [] []
  | skip (ρ' : Restr n) (base : Nat) (hbt : base < C.terms.length)
      (hnone : Term.restrict (C.terms[base]'hbt) ρ' = none)
      (steps : List (PartialStep w)) (pairs : List (Fin n × Bool)) :
      PartialWitnessTrail C ρ' (base + 1) steps pairs →
      PartialWitnessTrail C ρ' base steps pairs
  | take (ρ' : Restr n) (base : Nat) (hbt : base < C.terms.length)
      (lits : List (Lit n)) (hres : Term.restrict (C.terms[base]'hbt) ρ' = some lits)
      (step : PartialStep w)
      (hbd : ∀ p ∈ step.pos, p.val < (C.terms[base]'hbt).length)
      (hlits_eq : step.pos.attach.map
        (fun ⟨p, hp⟩ => termLitAt (C.terms[base]'hbt) p.val (hbd p hp)) = lits)
      (steps : List (PartialStep w)) (pairs : List (Fin n × Bool)) :
      PartialWitnessTrail C (setVars ρ' ((lits.map Lit.var).zip step.assign))
        (base + 1) steps pairs →
      PartialWitnessTrail C ρ' base (step :: steps) (lits.map (fun l => (l.var, !l.neg)) ++ pairs)

private theorem term_eval_applyRestr_of_agree {n : Nat} (T : Term n) (ρ : Restr n)
    (lits : List (Lit n)) (hres : Term.restrict T ρ = some lits) (y : Fin n → Bool)
    (hy : ∀ l ∈ lits, y l.var = !l.neg) :
    Term.eval T (applyRestr ρ y) = true := by
  induction T generalizing lits with
  | nil => rfl
  | cons l ls ih =>
      simp only [Term.restrict] at hres
      cases hl : l.restrict ρ with
      | some b =>
          cases b
          · simp [hl] at hres
          · rw [hl] at hres
            have hlev : l.eval (applyRestr ρ y) = true := by
              simp only [Lit.restrict] at hl
              cases hρv : ρ l.var with
              | none => rw [hρv] at hl; cases hl
              | some v =>
                  rw [hρv] at hl; injection hl with hbv
                  simpa [Lit.eval, applyRestr, hρv] using hbv
            simp only [Term.eval, List.all_cons, hlev, Bool.true_and]
            exact ih lits hres hy
      | none =>
          rw [hl] at hres
          rcases Option.map_eq_some_iff.mp hres with ⟨ls₀, hls₀, rfl⟩
          have hl_var_none : ρ l.var = none := by
            simp only [Lit.restrict] at hl
            cases hρv : ρ l.var <;> simp_all
          have hlev : l.eval (applyRestr ρ y) = true := by
            have hy_l := hy l List.mem_cons_self
            simp only [Lit.eval, applyRestr, hl_var_none, Option.getD_none, hy_l]
            cases l.neg <;> rfl
          simp only [Term.eval, List.all_cons, hlev, Bool.true_and]
          exact ih ls₀ hls₀ (fun a ha => hy a (List.mem_cons_of_mem _ ha))

private theorem findFirstSatTermAux_cons {n : Nat} (terms : List (Term n)) (z : Fin n → Bool)
    (T : Term n) (rest : List (Term n)) (idx : Nat) :
    findFirstSatTermAux terms z (T :: rest) idx =
      if hlt : idx < terms.length then
        if T.eval z = true then some ⟨idx, hlt⟩
        else findFirstSatTermAux terms z rest (idx + 1)
      else none := rfl

/-- Semantic and recovery specification of `PartialWitnessTrail`. -/
theorem partialWitnessTrail_spec {n k w : Nat} (C : CleanOrlikeGK n k)
    (hc : C.IsClean) :
    ∀ (steps : List (PartialStep w)) (ρ' : Restr n) (base : Nat) (pairs : List (Fin n × Bool)),
      PartialWitnessTrail C ρ' base steps pairs →
      (∀ q ∈ pairs, ρ' q.1 = none) ∧
      (pairs.map Prod.fst).Nodup ∧
      (pairs.map Prod.fst).length = (steps.map (fun st => st.pos.length)).sum ∧
      (∀ (accVars : Finset (Fin n)),
        (∀ v ∈ accVars, ρ' v ≠ none) →
        ∀ (y : Fin n → Bool), (∀ q ∈ pairs, y q.1 = q.2) →
          repairedWitnessSearcherAux C steps base (applyRestr ρ' y) accVars =
            some (pairs.map Prod.fst, accVars ∪ (pairs.map Prod.fst).toFinset)) := by
  intro steps ρ' base pairs htr
  induction htr with
  | nil ρ' base =>
      refine ⟨(fun _ h => nomatch h), List.nodup_nil, rfl, fun accVars _ y _ => ?_⟩
      simp [repairedWitnessSearcherAux]
  | skip ρ' base hbt hnone steps pairs hrest ih =>
      rcases ih with ⟨hnone_p, hnd_p, hlen_p, hrun⟩
      refine ⟨hnone_p, hnd_p, hlen_p, fun accVars hacc y hy => ?_⟩
      have hrun' := hrun accVars hacc y hy
      -- Notice `findFirstSatTermAux C.terms (applyRestr ρ' y) (C.terms.drop base) base`
      -- skips `base` because `Term.eval C.terms[base] (applyRestr ρ' y) = false`!
      have hT_false : Term.eval (C.terms[base]'hbt) (applyRestr ρ' y) = false :=
        Term.eval_applyRestr_of_restrict_none (C.terms[base]'hbt) ρ' hnone y
      cases steps with
      | nil =>
          have hnil : pairs = [] := by
            have := hlen_p; simp at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
          subst hnil
          simp [repairedWitnessSearcherAux]
      | cons st sts =>
          simp only [repairedWitnessSearcherAux] at hrun' ⊢
          have hfind_eq : findFirstSatTermAux C.terms (applyRestr ρ' y) (C.terms.drop base) base =
              findFirstSatTermAux C.terms (applyRestr ρ' y) (C.terms.drop (base + 1)) (base + 1) := by
            rw [List.drop_eq_getElem_cons hbt, findFirstSatTermAux_cons]
            simp [hbt, hT_false]
          rw [hfind_eq]
          exact hrun'
  | take ρ' base hbt lits hres step hbd hlits_eq steps pairs hrest ih =>
      rcases ih with ⟨hnone_rec, hnd_rec, hlen_rec, hrun_rec⟩
      let T := C.terms[base]'hbt
      let vars := lits.map Lit.var
      have hspec := Term.restrict_some_spec T ρ' lits hres
      have hTclean : T.IsClean := hc T (List.getElem_mem hbt)
      have hlits_clean : Term.IsClean lits := hspec.2.2.2 hTclean
      have hvars_nd : vars.Nodup := hlits_clean
      have hvars_none : ∀ v ∈ vars, ρ' v = none := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        exact (hspec.1 l hl).2
      have hvars_eq : step.pos.attach.map (fun ⟨p, hp⟩ => (T[p.val]'(hbd p hp)).var) = vars := by
        have := congrArg (List.map Lit.var) hlits_eq
        simpa [T, vars, termLitAt, List.map_map, Function.comp_def] using this
      have hstep_len : vars.length = step.pos.length := by
        rw [← hvars_eq]; simp [List.length_map, List.length_attach]
      have hlen_zip : vars.length = step.assign.length := by rw [hstep_len, step.len_eq]
      have hnone_new : ∀ q ∈ lits.map (fun l => (l.var, !l.neg)), ρ' q.1 = none := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨l, hl, rfl⟩
        exact (hspec.1 l hl).2
      have hdisj_rec : ∀ v ∈ pairs.map Prod.fst, v ∉ vars := by
        intro v hv hvin
        rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
        have hr_none := hnone_rec p hp
        have hmem_zip : p.1 ∈ (vars.zip step.assign).map Prod.fst := by
          rw [List.map_fst_zip hlen_zip.le]; exact hvin
        have hne := setVars_mem_ne_none ρ' (vars.zip step.assign) p.1 (Or.inl hmem_zip)
        exact hne hr_none
      have hnone_rec_ρ : ∀ q ∈ pairs, ρ' q.1 = none := by
        intro q hq
        have hnr := hnone_rec q hq
        have hni : ∀ p ∈ vars.zip step.assign, p.1 ≠ q.1 := by
          intro p hp hpq
          have hpm : p.1 ∈ vars := by
            have := List.mem_map_of_mem (f := Prod.fst) hp
            rwa [List.map_fst_zip hlen_zip.le] at this
          rw [hpq] at hpm
          exact hdisj_rec q.1 (List.mem_map_of_mem hq) hpm
        rwa [setVars_eq_of_not_mem ρ' (vars.zip step.assign) q.1 hni] at hnr
      refine ⟨fun q hq => ?_, ?_, ?_, fun accVars hacc y hy => ?_⟩
      · rcases List.mem_append.mp hq with h1 | h2
        · exact hnone_new q h1
        · exact hnone_rec_ρ q h2
      · have hmap_eq : (lits.map (fun l => (l.var, !l.neg)) ++ pairs).map Prod.fst =
            vars ++ pairs.map Prod.fst := by
          simp [vars, List.map_map, Function.comp_def]
        rw [hmap_eq]
        refine List.nodup_append.mpr ⟨hvars_nd, hnd_rec, fun a ha b hb heq => ?_⟩
        subst heq
        exact hdisj_rec a hb ha
      · have hmap_eq : (lits.map (fun l => (l.var, !l.neg)) ++ pairs).map Prod.fst =
            vars ++ pairs.map Prod.fst := by
          simp [vars, List.map_map, Function.comp_def]
        rw [hmap_eq, List.length_append, hstep_len, hlen_rec, List.map_cons, List.sum_cons]
      · have hT_true : Term.eval T (applyRestr ρ' y) = true := by
          apply term_eval_applyRestr_of_agree T ρ' lits hres y
          intro l hl
          exact hy (l.var, !l.neg) (List.mem_append_left _ (List.mem_map_of_mem hl))
        have hfind : findFirstSatTermAux C.terms (applyRestr ρ' y) (C.terms.drop base) base =
            some ⟨base, hbt⟩ := by
          apply findFirstSatTermAux_spec C.terms (applyRestr ρ' y) (C.terms.drop base) base
            (by rw [List.length_drop]; omega) rfl ⟨base, hbt⟩ (le_refl base)
          · intro i hi1 hi2
            change i.val < base at hi2
            omega
          · exact hT_true
        have hdisj_vars : vars.Nodup ∧ ∀ v ∈ vars, v ∉ accVars := by
          refine ⟨hvars_nd, fun v hv hvacc => ?_⟩
          exact (hacc v hvacc) (hvars_none v hv)
        have hacc_next : ∀ v ∈ accVars ∪ vars.toFinset,
            setVars ρ' (vars.zip step.assign) v ≠ none := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact setVars_mem_ne_none ρ' (vars.zip step.assign) v (Or.inr (hacc v hv1))
          · have hv_zip : v ∈ (vars.zip step.assign).map Prod.fst := by
              rw [List.map_fst_zip hlen_zip.le]
              exact List.mem_toFinset.mp hv2
            exact setVars_mem_ne_none ρ' (vars.zip step.assign) v (Or.inl hv_zip)
        have hrec := hrun_rec (accVars ∪ vars.toFinset) hacc_next y
          (fun q hq => hy q (List.mem_append_right _ hq))
        rw [← setBoolVars_applyRestr ρ' y (vars.zip step.assign)] at hrec
        simp only [repairedWitnessSearcherAux, hfind]
        rw [dite_eq_left_of_eq_true (eq_true hbd)]
        dsimp only [T] at hvars_eq hrec ⊢
        simp only [hvars_eq]
        rw [dite_eq_left_of_eq_true (eq_true hdisj_vars), hrec]
        simp only [vars, List.map_append, List.map_map, Function.comp_def, List.toFinset_append,
          Finset.union_assoc]

private theorem dt_depth_branchAll_ge_exists {n : Nat} {α : Type} :
    ∀ (vars : List (Fin n)) (cont : Restr n → DT n α) (ρ : Restr n) (thresh : Nat),
      vars.length < thresh →
      thresh ≤ (branchAll vars cont ρ).depth →
      ∃ vals : List (Fin n × Bool), vals.map Prod.fst = vars ∧
        thresh - vars.length ≤ (cont (setVars ρ vals)).depth
  | [], cont, ρ, thresh, _, hdep => ⟨[], rfl, by simpa [branchAll] using hdep⟩
  | v :: vs, cont, ρ, thresh, hlt, hdep => by
      simp only [branchAll, DT.depth] at hdep
      simp only [List.length_cons] at hlt
      have hmax : thresh - 1 ≤ (branchAll vs cont (Function.update ρ v (some false))).depth ∨
          thresh - 1 ≤ (branchAll vs cont (Function.update ρ v (some true))).depth := by omega
      rcases hmax with h0 | h1
      · obtain ⟨vals, hv, hd⟩ := dt_depth_branchAll_ge_exists vs cont
          (Function.update ρ v (some false)) (thresh - 1) (by omega) h0
        refine ⟨(v, false) :: vals, by simp [hv], ?_⟩
        simpa [setVars_cons, show thresh - (vs.length + 1) = (thresh - 1) - vs.length by omega] using hd
      · obtain ⟨vals, hv, hd⟩ := dt_depth_branchAll_ge_exists vs cont
          (Function.update ρ v (some true)) (thresh - 1) (by omega) h1
        refine ⟨(v, true) :: vals, by simp [hv], ?_⟩
        simpa [setVars_cons, show thresh - (vs.length + 1) = (thresh - 1) - vs.length by omega] using hd

private theorem livePosListAux_map_fin_attach {n w : Nat} (T : Term n) (hTw : T.length ≤ w)
    (rpos : List (Fin T.length))
    (hbd : ∀ p ∈ rpos.map (fun q => (⟨q.val, lt_of_lt_of_le q.isLt hTw⟩ : Fin w)), p.val < T.length) :
    (rpos.map (fun q => (⟨q.val, lt_of_lt_of_le q.isLt hTw⟩ : Fin w))).attach.map
      (fun ⟨p, hp⟩ => termLitAt T p.val (hbd p hp)) =
    rpos.map (fun q => T[q.val]'q.isLt) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [termLitAt]

/-- Every path of length `≥ thresh` in `gc0CDTAux` yields a `PartialWitnessTrail`. -/
theorem gc0CDTAux_witness_exists {n k w : Nat} (C : CleanOrlikeGK n k)
    (_hc : C.IsClean) (hw : C.HasWidth w) :
    ∀ (rem : List (Term n)) (base : Nat) (fix : Fin C.terms.length → Bool)
      (ctr : Nat) (ρ' : Restr n) (thresh : Nat),
      1 ≤ thresh →
      base + rem.length = C.terms.length →
      C.terms.drop base = rem →
      thresh ≤ (gc0CDTAux C.gate C.terms rfl rem base fix ctr ρ').depth →
      ∃ (steps : List (PartialStep w)) (pairs : List (Fin n × Bool)),
        PartialWitnessTrail C ρ' base steps pairs ∧
        thresh ≤ (steps.map (fun st => st.pos.length)).sum ∧
        (steps.map (fun st => st.pos.length)).sum ≤ thresh + w - 1 ∧
        ctr + (steps.countP (fun st => st.pos.length == 0)) ≤ k := by
  intro rem
  induction rem with
  | nil =>
      intro base fix ctr ρ' thresh hth _ _ hdep
      unfold gc0CDTAux at hdep
      split_ifs at hdep <;> simp [DT.depth] at hdep <;> omega
  | cons T rest ih =>
      intro base fix ctr ρ' thresh hth hlen hdrop hdep
      have hbt : base < C.terms.length := by simp at hlen; omega
      have hT_eq : C.terms[base]'hbt = T := by
        have := congrArg List.head? hdrop
        rw [List.head?_drop, List.getElem?_eq_getElem hbt] at this
        exact Option.some.inj this
      have hTw : T.length ≤ w := hw T (hT_eq ▸ List.getElem_mem hbt)
      have hdrop_next : C.terms.drop (base + 1) = rest := by
        have h1 := List.drop_eq_getElem_cons hbt
        rw [h1] at hdrop
        exact (List.cons.inj hdrop).2
      have hlen_next : (base + 1) + rest.length = C.terms.length := by
        simp only [List.length_cons] at hlen; omega
      by_cases hctr : k ≤ ctr
      · unfold gc0CDTAux at hdep
        simp only [hctr, ↓reduceDIte, DT.depth] at hdep
        omega
      · cases hres : Term.restrict T ρ' with
        | none =>
            have hdep' : thresh ≤ (gc0CDTAux C.gate C.terms rfl rest (base + 1)
                (fun j => if j.val = base then false else fix j) ctr ρ').depth := by
              unfold gc0CDTAux at hdep
              simpa [hctr, hres] using hdep
            obtain ⟨steps, pairs, htr, hlo, hhi, hzr⟩ := ih (base + 1) _ ctr ρ' thresh hth
              hlen_next hdrop_next hdep'
            exact ⟨steps, pairs, PartialWitnessTrail.skip ρ' base hbt (hT_eq.symm ▸ hres)
              steps pairs htr, hlo, hhi, hzr⟩
        | some lits =>
            cases lits with
            | nil =>
                have hk1 : ¬ k ≤ ctr + 1 := by
                  intro hk1
                  unfold gc0CDTAux at hdep
                  simp only [hctr, ↓reduceDIte, hres, hk1, ↓reduceIte, DT.depth] at hdep
                  omega
                have hdep' : thresh ≤ (gc0CDTAux C.gate C.terms rfl rest (base + 1)
                    (fun j => if j.val = base then true else fix j) (ctr + 1) ρ').depth := by
                  unfold gc0CDTAux at hdep
                  simpa [hctr, hres, hk1] using hdep
                obtain ⟨steps, pairs, htr, hlo, hhi, hzr⟩ := ih (base + 1) _ (ctr + 1) ρ' thresh
                  hth hlen_next hdrop_next hdep'
                let st0 : PartialStep w := ⟨[], [], List.nodup_nil, rfl⟩
                have hres_base : Term.restrict (C.terms[base]'hbt) ρ' = some [] :=
                  hT_eq.symm ▸ hres
                have htr' := PartialWitnessTrail.take ρ' base hbt [] hres_base st0
                  (fun _ h => by cases h) (by simp [st0]) steps pairs htr
                refine ⟨st0 :: steps, [] ++ pairs, htr', ?_, ?_, ?_⟩
                · simpa [st0] using hlo
                · simpa [st0] using hhi
                · simp only [st0, List.countP_cons, List.length_nil, beq_self_eq_true, ↓reduceIte]
                  omega
            | cons l ls =>
                let lits := l :: ls
                have hres_base : Term.restrict (C.terms[base]'hbt) ρ' = some lits :=
                  hT_eq.symm ▸ hres
                let rawPos := livePosListAux (C.terms[base]'hbt) ρ'
                have hraw_nd := livePosListAux_nodup (C.terms[base]'hbt) ρ'
                have hraw_map := livePosListAux_map_eq_of_restrict_some (C.terms[base]'hbt) ρ'
                  lits hres_base
                have hTb_w : (C.terms[base]'hbt).length ≤ w := hT_eq.symm ▸ hTw
                let pos : List (Fin w) :=
                  rawPos.map (fun p => ⟨p.val, lt_of_lt_of_le p.isLt hTb_w⟩)
                have hpos_nd : pos.Nodup := by
                  apply List.Nodup.map _ hraw_nd
                  intro a b hab
                  exact Fin.ext (Fin.mk.inj hab)
                have hpos_len : pos.length = lits.length := by
                  simp only [pos, List.length_map]
                  rw [← hraw_map, List.length_map]
                have hbd : ∀ p ∈ pos, p.val < (C.terms[base]'hbt).length := by
                  intro p hp
                  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
                  exact q.isLt
                have hpos_map : pos.attach.map
                    (fun ⟨p, hp⟩ => termLitAt (C.terms[base]'hbt) p.val (hbd p hp)) = lits := by
                  rw [← hraw_map]
                  exact livePosListAux_map_fin_attach (C.terms[base]'hbt) hTb_w rawPos hbd
                have hlen_lits_le : lits.length ≤ w := by
                  have hsp := Term.restrict_some_spec (C.terms[base]'hbt) ρ' lits hres_base
                  exact le_trans hsp.2.2.1 hTb_w
                have hlits_pos : 1 ≤ lits.length := by simp [lits]
                by_cases hstop : thresh ≤ lits.length
                · let assign := List.replicate pos.length false
                  let st : PartialStep w := ⟨pos, assign, hpos_nd, by simp [assign]⟩
                  have htr' := PartialWitnessTrail.take ρ' base hbt lits hres_base st hbd
                    hpos_map [] [] (PartialWitnessTrail.nil _ (base + 1))
                  refine ⟨[st], lits.map (fun l => (l.var, !l.neg)), ?_, ?_, ?_, ?_⟩
                  · simpa using htr'
                  · simp [st, hpos_len, hstop]
                  · simp only [st, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      Nat.add_zero, hpos_len]
                    omega
                  · simp only [st, List.countP_cons, List.countP_nil, hpos_len]
                    have hne0 : (lits.length == 0) = false := by
                      cases hll : lits.length <;> simp_all
                    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
                    omega
                · have hdep_branch : thresh ≤ (branchAll (lits.map Lit.var) (fun ρ'' =>
                      match Term.restrict T ρ'' with
                      | none => gc0CDTAux C.gate C.terms rfl rest (base + 1)
                          (fun j => if j.val = base then false else fix j) ctr ρ''
                      | some _ =>
                          if k ≤ ctr + 1 then DT.leaf C.gate.constVal
                          else gc0CDTAux C.gate C.terms rfl rest (base + 1)
                            (fun j => if j.val = base then true else fix j) (ctr + 1) ρ'')
                      ρ').depth := by
                    unfold gc0CDTAux at hdep
                    simpa [hctr, hres, lits] using hdep
                  obtain ⟨vals, hvals, hdep_cont⟩ := dt_depth_branchAll_ge_exists
                    (lits.map Lit.var) _ ρ' thresh (by simp [List.length_map]; omega) hdep_branch
                  set ρ'' := setVars ρ' vals
                  have hspec := Term.restrict_some_spec T ρ' lits hres
                  have hnone_vals : ∀ q ∈ vals, ρ' q.1 = none := by
                    intro q hq
                    have hm : q.1 ∈ lits.map Lit.var := hvals ▸ List.mem_map_of_mem hq
                    rcases List.mem_map.mp hm with ⟨l₀, hl₀, hlv⟩
                    rw [← hlv]
                    exact (hspec.1 l₀ hl₀).2
                  have hext := setVars_extends_of_all_none ρ' vals hnone_vals
                  let assign := vals.map Prod.snd
                  have hassign_len : assign.length = pos.length := by
                    simp only [assign, List.length_map, hpos_len]
                    have := congrArg List.length hvals
                    simpa [List.length_map] using this
                  have hzip_eq : (lits.map Lit.var).zip assign = vals := by
                    rw [← hvals]
                    dsimp only [assign]
                    clear hvals hnone_vals hext hdep_cont hassign_len
                    induction vals with
                    | nil => rfl
                    | cons a as iha => simp [iha]
                  let st : PartialStep w := ⟨pos, assign, hpos_nd, hassign_len⟩
                  have hth' : 1 ≤ thresh - lits.length := by omega
                  have hrec_base : (lits.map Lit.var).length = lits.length := List.length_map _
                  cases hres'' : Term.restrict T ρ'' with
                  | none =>
                      have hdep_sub : thresh - lits.length ≤
                          (gc0CDTAux C.gate C.terms rfl rest (base + 1)
                            (fun j => if j.val = base then false else fix j) ctr ρ'').depth := by
                        simpa [hres'', hrec_base] using hdep_cont
                      obtain ⟨steps', pairs', htr', hlo', hhi', hzr'⟩ := ih (base + 1) _ ctr ρ''
                        (thresh - lits.length) hth' hlen_next hdrop_next hdep_sub
                      have htr_wrap := PartialWitnessTrail.take ρ' base hbt lits hres_base st hbd
                        hpos_map steps' pairs' (by simpa [st, hzip_eq] using htr')
                      refine ⟨st :: steps', lits.map (fun l => (l.var, !l.neg)) ++ pairs',
                        htr_wrap, ?_, ?_, ?_⟩
                      · dsimp only [st]; simp only [List.map_cons, List.sum_cons, hpos_len]; omega
                      · dsimp only [st]; simp only [List.map_cons, List.sum_cons, hpos_len]; omega
                      · have hne0 : (st.pos.length == 0) = false := by
                          rw [hpos_len]; cases hll : lits.length <;> simp_all
                        simp only [List.countP_cons, hne0, Bool.false_eq_true, ↓reduceIte]
                        exact hzr'
                  | some lits'' =>
                      have hk1 : ¬ k ≤ ctr + 1 := by
                        intro hk1
                        simp only [hres'', hk1, ↓reduceIte, DT.depth] at hdep_cont
                        omega
                      have hdep_sub : thresh - lits.length ≤
                          (gc0CDTAux C.gate C.terms rfl rest (base + 1)
                            (fun j => if j.val = base then true else fix j)
                            (ctr + 1) ρ'').depth := by
                        simpa [hres'', hk1, hrec_base] using hdep_cont
                      obtain ⟨steps', pairs', htr', hlo', hhi', hzr'⟩ := ih (base + 1) _ (ctr + 1)
                        ρ'' (thresh - lits.length) hth' hlen_next hdrop_next hdep_sub
                      have htr_wrap := PartialWitnessTrail.take ρ' base hbt lits hres_base st hbd
                        hpos_map steps' pairs' (by simpa [st, hzip_eq] using htr')
                      refine ⟨st :: steps', lits.map (fun l => (l.var, !l.neg)) ++ pairs',
                        htr_wrap, ?_, ?_, ?_⟩
                      · dsimp only [st]; simp only [List.map_cons, List.sum_cons, hpos_len]; omega
                      · dsimp only [st]; simp only [List.map_cons, List.sum_cons, hpos_len]; omega
                      · have hne0 : (st.pos.length == 0) = false := by
                          rw [hpos_len]; cases hll : lits.length <;> simp_all
                        simp only [List.countP_cons, hne0, Bool.false_eq_true, ↓reduceIte]
                        omega

private theorem list_countP_pos_le_sum {α : Type} (f : α → Nat) :
    ∀ l : List α, l.countP (fun a => decide (0 < f a)) ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
      have ih := list_countP_pos_le_sum f l
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      by_cases h : 0 < f a
      · simp only [h, decide_true, ↓reduceIte]; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Step-count bound `steps.length ≤ ∑ s_i + k` when `≤ k` steps have length zero. -/
theorem partialStep_length_le_sum_add_k {w : Nat} (steps : List (PartialStep w)) (k : Nat)
    (hz : steps.countP (fun st => st.pos.length == 0) ≤ k) :
    steps.length ≤ (steps.map (fun st => st.pos.length)).sum + k := by
  have hsplit : ∀ xs : List (PartialStep w),
      xs.length =
      xs.countP (fun st => st.pos.length == 0) +
      xs.countP (fun st => decide (0 < st.pos.length)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a l ih =>
        by_cases h0 : a.pos.length = 0
        · have hnot : (decide (0 < 0)) = false := by decide
          simp only [List.length_cons, List.countP_cons, h0, beq_self_eq_true, ↓reduceIte, hnot,
            Bool.false_eq_true]
          omega
        · have hne0 : (a.pos.length == 0) = false := beq_false_of_ne h0
          have hpos0 : decide (0 < a.pos.length) = true := decide_eq_true (Nat.pos_of_ne_zero h0)
          simp only [List.length_cons, List.countP_cons, hne0, Bool.false_eq_true, ↓reduceIte,
            hpos0]
          omega
  have hsp := hsplit steps
  have hpos := list_countP_pos_le_sum (fun st : PartialStep w => st.pos.length) steps
  omega

/-- Unary run encoding of step lengths `[s_1, ..., s_r]` with `r ≤ s + k` and `∑ s_i = s`
into `Fin (2 * s + k) → Bool`: each `s_i` emits `s_i` `false` bits followed by `true`, padded
with trailing `false`s. -/
def encodeUnaryRunsList : List Nat → List Bool
  | [] => []
  | c :: cs => List.replicate c false ++ [true] ++ encodeUnaryRunsList cs

/-- Unary run decoder inverting `encodeUnaryRunsList` after arbitrary trailing `false` padding. -/
def decodeUnaryRunsAux (zeros : Nat) : List Bool → List Nat
  | [] => []
  | false :: bs => decodeUnaryRunsAux (zeros + 1) bs
  | true :: bs => zeros :: decodeUnaryRunsAux 0 bs

/-- Top-level unary run decoder returning the encoded length list on any `Bool` vector. -/
def decodeUnaryRunsList (bs : List Bool) : List Nat :=
  decodeUnaryRunsAux 0 bs

private theorem decodeUnaryRunsAux_replicate_false :
    ∀ (pad zeros : Nat), decodeUnaryRunsAux zeros (List.replicate pad false) = []
  | 0, _ => rfl
  | pad + 1, zeros => decodeUnaryRunsAux_replicate_false pad (zeros + 1)

private theorem decodeUnaryRunsAux_replicate_false_true (c zeros : Nat) (tail : List Bool) :
    decodeUnaryRunsAux zeros (List.replicate c false ++ [true] ++ tail) =
      (zeros + c) :: decodeUnaryRunsAux 0 tail := by
  induction c generalizing zeros with
  | zero => simp [decodeUnaryRunsAux]
  | succ c ih =>
      simp only [List.replicate_succ, List.cons_append, decodeUnaryRunsAux]
      simpa only [Nat.add_assoc, Nat.add_comm 1 c] using ih (zeros + 1)

/-- Exact round-trip decoding of `encodeUnaryRunsList` after trailing `false` padding. -/
theorem decodeUnaryRunsList_encode_pad :
    ∀ (cs : List Nat) (pad : Nat),
      decodeUnaryRunsList (encodeUnaryRunsList cs ++ List.replicate pad false) = cs
  | [], pad => by
      simpa [encodeUnaryRunsList, decodeUnaryRunsList] using decodeUnaryRunsAux_replicate_false pad 0
  | c :: cs, pad => by
      have ih := decodeUnaryRunsList_encode_pad cs pad
      simp only [encodeUnaryRunsList, decodeUnaryRunsList, List.append_assoc] at ih ⊢
      rw [← List.append_assoc (List.replicate c false) [true] _,
        decodeUnaryRunsAux_replicate_false_true, Nat.zero_add, ih]

/-- Total bit-length `cs.sum + cs.length` of `encodeUnaryRunsList cs`. -/
theorem encodeUnaryRunsList_length :
    ∀ cs : List Nat, (encodeUnaryRunsList cs).length = cs.sum + cs.length
  | [] => by simp [encodeUnaryRunsList]
  | c :: cs => by
      have ih := encodeUnaryRunsList_length cs
      simp only [encodeUnaryRunsList, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, List.sum_cons, ih]
      omega

private theorem splitBlocks_pos_assign_eq {α : Type} {w : Nat} :
    ∀ (steps : List (PartialStep w)) (f : PartialStep w → List α),
      (∀ st ∈ steps, (f st).length = st.pos.length) →
      splitBlocks (steps.map (fun st => st.pos.length)) ((steps.map f).flatten) = steps.map f
  | [], _, _ => rfl
  | st :: sts, f, h => by
      have h0 : (f st).length = st.pos.length := h st List.mem_cons_self
      have ih := splitBlocks_pos_assign_eq sts f (fun s hs => h s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons, List.flatten_cons, splitBlocks, h0, List.take_left',
        List.drop_left']
      exact congrArg (f st :: ·) ih

/-- Exact cardinality-`2^k * (8w)^s` code space for size-`s` `GC⁰` partial `t`-witnesses
(`Kumar '23` Theorem 20): `(Fin (2*s + k) → Bool) × (Fin s → Fin w) × (Fin s → Bool)`. -/
abbrev SingleCode (s k w : Nat) := (Fin (2 * s + k) → Bool) × (Fin s → Fin w) × (Fin s → Bool)

private theorem card_singleCode (s k w : Nat) :
    (Fintype.card (SingleCode s k w) : ℚ) = (2 : ℚ) ^ k * (8 * (w : ℚ)) ^ s := by
  simp only [SingleCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  calc
    (2 : ℚ) ^ (2 * s + k) * ((w : ℚ) ^ s * (2 : ℚ) ^ s)
        = (2 : ℚ) ^ k * ((2 : ℚ) ^ (2 * s) * (2 : ℚ) ^ s * (w : ℚ) ^ s) := by
          rw [pow_add]; ring
    _ = (2 : ℚ) ^ k * ((8 : ℚ) ^ s * (w : ℚ) ^ s) := by
          congr 1; congr 1
          rw [← pow_add, show 2 * s + s = 3 * s by omega, pow_mul]; norm_num
    _ = (2 : ℚ) ^ k * ((8 : ℚ) * (w : ℚ)) ^ s := by rw [← mul_pow]

private def encodeSingleSteps {s k w : Nat} (steps : List (PartialStep w))
    (hs_sum : (steps.map (fun st => st.pos.length)).sum = s)
    (hr_le : steps.length ≤ s + k) : SingleCode s k w :=
  let runBits := encodeUnaryRunsList (steps.map (fun st => st.pos.length))
  let hlen : runBits.length = s + steps.length := by
    simp only [runBits, encodeUnaryRunsList_length, hs_sum, List.length_map]
  let padded := runBits ++ List.replicate ((2 * s + k) - runBits.length) false
  let hp_len : padded.length = 2 * s + k := by simp [padded, hlen]; omega
  let flatPos := (steps.map PartialStep.pos).flatten
  let hpos_len : flatPos.length = s := by
    simp [flatPos, List.length_flatten, List.map_map, Function.comp_def, hs_sum]
  let flatAssign := (steps.map PartialStep.assign).flatten
  let hass_len : flatAssign.length = s := by
    have hme : steps.map (fun st : PartialStep w => st.assign.length) =
        steps.map (fun st => st.pos.length) := List.map_congr_left (fun st _ => st.len_eq)
    simp only [flatAssign, List.length_flatten, List.map_map, Function.comp_def, hme, hs_sum]
  ( fun i => padded[i.val]'(by omega),
    fun j => flatPos[j.val]'(by omega),
    fun j => flatAssign[j.val]'(by omega) )

private theorem encodeSingleSteps_inj {s k w : Nat} (steps₁ steps₂ : List (PartialStep w))
    (hsum₁ : (steps₁.map (fun st => st.pos.length)).sum = s)
    (hr₁ : steps₁.length ≤ s + k)
    (hsum₂ : (steps₂.map (fun st => st.pos.length)).sum = s)
    (hr₂ : steps₂.length ≤ s + k)
    (heq : encodeSingleSteps steps₁ hsum₁ hr₁ = encodeSingleSteps steps₂ hsum₂ hr₂) :
    steps₁ = steps₂ := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (Prod.fst ∘ Prod.snd) heq
  have h3 := congrArg (Prod.snd ∘ Prod.snd) heq
  have hlens : steps₁.map (fun st => st.pos.length) =
      steps₂.map (fun st => st.pos.length) := by
    have hp12 : List.ofFn (encodeSingleSteps steps₁ hsum₁ hr₁).1 =
        List.ofFn (encodeSingleSteps steps₂ hsum₂ hr₂).1 := congrArg List.ofFn h1
    have hof : ∀ (steps : List (PartialStep w))
        (hsum : (steps.map (fun st => st.pos.length)).sum = s)
        (hr : steps.length ≤ s + k),
        List.ofFn (encodeSingleSteps steps hsum hr).1 =
          encodeUnaryRunsList (steps.map (fun st => st.pos.length)) ++
            List.replicate ((2 * s + k) -
              (encodeUnaryRunsList (steps.map (fun st => st.pos.length))).length) false := by
      intro steps hsum hr
      apply List.ext_getElem
      · simp [encodeUnaryRunsList_length, hsum]; omega
      · intro _ _ _; simp [encodeSingleSteps]
    rw [hof steps₁ hsum₁ hr₁, hof steps₂ hsum₂ hr₂] at hp12
    have hdec := congrArg decodeUnaryRunsList hp12
    simpa [decodeUnaryRunsList_encode_pad] using hdec
  have hpos_eq : steps₁.map PartialStep.pos = steps₂.map PartialStep.pos := by
    have hf12 : List.ofFn (encodeSingleSteps steps₁ hsum₁ hr₁).2.1 =
        List.ofFn (encodeSingleSteps steps₂ hsum₂ hr₂).2.1 := congrArg List.ofFn h2
    have hof : ∀ (steps : List (PartialStep w))
        (hsum : (steps.map (fun st => st.pos.length)).sum = s)
        (hr : steps.length ≤ s + k),
        List.ofFn (encodeSingleSteps steps hsum hr).2.1 =
          (steps.map PartialStep.pos).flatten := by
      intro steps hsum hr; apply List.ext_getElem
      · simp [List.length_flatten, List.map_map, Function.comp_def, hsum]
      · intro _ _ _; simp [encodeSingleSteps]
    rw [hof steps₁ hsum₁ hr₁, hof steps₂ hsum₂ hr₂] at hf12
    have hsp₁ := splitBlocks_pos_assign_eq steps₁ PartialStep.pos (fun _ _ => rfl)
    have hsp₂ := splitBlocks_pos_assign_eq steps₂ PartialStep.pos (fun _ _ => rfl)
    rw [← hsp₁, ← hsp₂, hlens, hf12]
  have hass_eq : steps₁.map PartialStep.assign = steps₂.map PartialStep.assign := by
    have hf12 : List.ofFn (encodeSingleSteps steps₁ hsum₁ hr₁).2.2 =
        List.ofFn (encodeSingleSteps steps₂ hsum₂ hr₂).2.2 := congrArg List.ofFn h3
    have hof : ∀ (steps : List (PartialStep w))
        (hsum : (steps.map (fun st => st.pos.length)).sum = s)
        (hr : steps.length ≤ s + k),
        List.ofFn (encodeSingleSteps steps hsum hr).2.2 =
          (steps.map PartialStep.assign).flatten := by
      intro steps hsum hr; apply List.ext_getElem
      · have hme : steps.map (fun st : PartialStep w => st.assign.length) =
            steps.map (fun st => st.pos.length) := List.map_congr_left (fun st _ => st.len_eq)
        simp [List.length_flatten, List.map_map, Function.comp_def, hme, hsum]
      · intro _ _ _; simp [encodeSingleSteps]
    rw [hof steps₁ hsum₁ hr₁, hof steps₂ hsum₂ hr₂] at hf12
    have hsp₁ := splitBlocks_pos_assign_eq steps₁ PartialStep.assign (fun st _ => st.len_eq)
    have hsp₂ := splitBlocks_pos_assign_eq steps₂ PartialStep.assign (fun st _ => st.len_eq)
    rw [← hsp₁, ← hsp₂, hlens, hf12]
  clear h1 h2 h3 heq hlens hsum₁ hr₁ hsum₂ hr₂
  induction steps₁ generalizing steps₂ with
  | nil => cases steps₂ <;> simp at hpos_eq ⊢
  | cons a l ih =>
      cases steps₂ with
      | nil => simp at hpos_eq
      | cons b r =>
          simp only [List.map_cons, List.cons.injEq] at hpos_eq hass_eq
          rcases hpos_eq with ⟨hp_eq, hp_tl⟩
          rcases hass_eq with ⟨ha_eq, ha_tl⟩
          have heq_ab : a = b := by
            rcases a with ⟨pa, aa, _, _⟩; rcases b with ⟨pb, ab, _, _⟩
            simp only at hp_eq ha_eq; subst hp_eq ha_eq; rfl
          exact congrArg₂ (· :: ·) heq_ab (ih r hp_tl ha_tl)

/-- Finite geometric sum bound `∑_{s ∈ [t, t+w)} a^s ≤ 2 a^t` for `0 ≤ a ≤ 1/2`. -/
theorem sum_geom_Ico_le_two_mul {a : ℚ} (ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2)
    (t w : Nat) :
    ∑ s ∈ Finset.Ico t (t + w), a ^ s ≤ 2 * a ^ t := by
  have hshift : ∑ s ∈ Finset.Ico t (t + w), a ^ s =
      a ^ t * ∑ j ∈ Finset.range w, a ^ j := by
    have hbij : ∑ s ∈ Finset.Ico t (t + w), a ^ s = ∑ j ∈ Finset.range w, a ^ (t + j) := by
      apply Finset.sum_bij (fun s _ => s - t)
      · intro s hs; simp only [Finset.mem_Ico] at hs; simp only [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Ico] at hs₁ hs₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨t + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; simp only [Finset.mem_Ico] at hs; rw [Nat.add_sub_cancel' hs.1]
    rw [hbij, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; rw [pow_add]
  have hgeo : ∑ j ∈ Finset.range w, a ^ j ≤ 2 := by
    have hpos : (0 : ℚ) < 1 - a := by linarith
    have hid : (1 - a) * ∑ j ∈ Finset.range w, a ^ j = 1 - a ^ w := by
      have h := geom_sum_mul a w
      nlinarith
    have hle1 : 1 - a ^ w ≤ 1 := by have : 0 ≤ a ^ w := pow_nonneg ha0 w; linarith
    have hdiv : ∑ j ∈ Finset.range w, a ^ j ≤ 1 / (1 - a) := by
      rw [le_div_iff₀ hpos, mul_comm]; linarith
    have h2 : 1 / (1 - a) ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    exact le_trans hdiv h2
  rw [hshift]
  exact (mul_le_mul_of_nonneg_left hgeo (pow_nonneg ha0 t)).trans_eq (mul_comm _ _)

/-- Finite list union bound for `subsetRestrProb`. -/
theorem subsetRestrProb_exists_mem_sum_le {n K : Nat} {p : ℚ} {α : Type}
    (D : SubsetBoundedDist n K p) (l : List α) (P : α → Restr n → Prop)
    [∀ a, DecidablePred (P a)] :
    subsetRestrProb D (fun ρ => ∃ a ∈ l, P a ρ) ≤
      (l.map (fun a => subsetRestrProb D (P a))).sum := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : subsetRestrProb D (fun ρ => ∃ a ∈ ([] : List α), P a ρ) = 0 := by
        unfold subsetRestrProb; apply Finset.sum_eq_zero; intro Λ _; simp
      exact le_of_eq hz
  | cons a rest ih =>
      have himp : ∀ ρ, (∃ b ∈ a :: rest, P b ρ) → P a ρ ∨ ∃ b ∈ rest, P b ρ := by
        intro ρ ⟨b, hb, hP⟩
        rcases List.mem_cons.mp hb with rfl | hr
        · exact Or.inl hP
        · exact Or.inr ⟨b, hr, hP⟩
      have h1 := subsetRestrProb_mono D himp
      have h2 := subsetRestrProb_union_le D (P a) (fun ρ => ∃ b ∈ rest, P b ρ)
      simp only [List.map_cons, List.sum_cons]
      linarith

private theorem list_nodup_map_sum_toFinset {α : Type} [DecidableEq α] (f : α → ℚ) :
    ∀ (l : List α), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: l, hl => by
      have hnd := List.nodup_cons.mp hl
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (fun ha => hnd.1 (List.mem_toFinset.mp ha)),
        list_nodup_map_sum_toFinset f l hnd.2]

/-- List-map sum over `s.toList` equals the `Finset.sum` over `s`. -/
theorem finset_toList_map_sum_eq {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℚ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  simp [list_nodup_map_sum_toFinset f s.toList s.nodup_toList]

/-- **`Kumar '23` Theorem 20 (`kumar23_single_switching_subset`):**
For any clean width-`w` normalized `G(k) ◦ {AND, OR}_w` circuit `C : CleanOrlikeGK n k`,
any `t ≥ 1`, any `t + w - 1 ≤ K`, and any `K`-wise `p`-bounded subset distribution `D`,
`Pr_{(Λ, x) ~ D}[t ≤ (gc0CDT C ρ).depth] ≤ (32 * p * w) ^ t * 2 ^ k` (erratum `[KUM23-E2]`
repaired: holds unconditionally for all `p ≥ 0` with tight `32pw` base). -/
theorem kumar23_single_switching_subset {n k w t K : Nat} {p : ℚ} (hp0 : 0 ≤ p)
    (D : SubsetBoundedDist n K p) (ht : 1 ≤ t) (hK : t + w - 1 ≤ K)
    (C : CleanOrlikeGK n k) (hc : C.IsClean) (hw : C.HasWidth w) :
    subsetRestrProb D (fun ρ => t ≤ (gc0CDT C ρ).depth) ≤
      (32 * p * (w : ℚ)) ^ t * (2 : ℚ) ^ k := by
  classical
  by_cases hpw : 1 ≤ 32 * p * (w : ℚ)
  · have h1 : (1 : ℚ) ≤ (32 * p * (w : ℚ)) ^ t := one_le_pow₀ hpw
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    exact le_trans (subsetRestrProb_le_one D _) (by nlinarith)
  · have hpw_lt : 32 * p * (w : ℚ) < 1 := lt_of_not_ge hpw
    have h16_half : 16 * p * (w : ℚ) ≤ 1 / 2 := by linarith
    by_cases hw0 : w = 0
    · subst hw0
      have hle0 : ∀ ρ : Restr n, (gc0CDT C ρ).depth = 0 := by
        intro ρ
        by_contra hne0
        obtain ⟨steps, _, _, hlo, hhi, _⟩ :=
          gc0CDTAux_witness_exists C hc hw C.terms 0 _ 0 ρ 1 (le_refl 1) (by simp) rfl
            (Nat.pos_of_ne_zero hne0)
        omega
      have hz : subsetRestrProb D (fun ρ => t ≤ (gc0CDT C ρ).depth) = 0 := by
        unfold subsetRestrProb; apply Finset.sum_eq_zero; intro Λ _
        have hs0 : ∑ x : Fin n → Bool,
            (if t ≤ (gc0CDT C (restrictOfSubset Λ x)).depth then (1 : ℚ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          have hnot : ¬ t ≤ (gc0CDT C (restrictOfSubset Λ x)).depth := by rw [hle0]; omega
          simp [hnot]
        rw [hs0, zero_div, mul_zero]
      rw [hz]; positivity
    · let HasStepsSize (s : Nat) (steps : List (PartialStep w)) (ρ : Restr n) : Prop :=
        ∃ pairs, PartialWitnessTrail C ρ 0 steps pairs
      have hprob_step : ∀ (s : Nat), t ≤ s → s ≤ t + w - 1 →
          ∀ (steps : List (PartialStep w)),
            (steps.map (·.pos.length)).sum = s →
            subsetRestrProb D (HasStepsSize s steps) ≤ (2 * p) ^ s := by
        intro s _ hs_hi steps hsum
        apply decoupled_subset_prob_le hp0 D (by omega : s ≤ K) (HasStepsSize s steps)
          (repairedWitnessSearcher C steps)
        · intro z I' hSz
          rw [repairedWitnessSearcher_card C steps z I' hSz, hsum]
        · intro ρ ⟨pairs, htr⟩
          have hsp := partialWitnessTrail_spec C hc steps ρ 0 pairs htr
          let I := (pairs.map Prod.fst).toFinset
          let σ : Fin n → Bool := fun i =>
            match pairs.find? (fun q => decide (q.1 = i)) with
            | none => false | some q => q.2
          have hσ : ∀ q ∈ pairs, σ q.1 = q.2 := by
            intro q hq
            have hfind : pairs.find? (fun p => decide (p.1 = q.1)) = some q := by
              have hnd := hsp.2.1
              clear hsp htr hs_hi
              induction pairs with
              | nil => cases hq
              | cons a as iha =>
                  simp only [List.map_cons, List.nodup_cons] at hnd
                  simp only [List.find?_cons]
                  rcases List.mem_cons.mp hq with rfl | hmem
                  · simp
                  · have hne : a.1 ≠ q.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
                    simp only [decide_eq_false hne]
                    exact iha hmem hnd.2
            simp [σ, hfind]
          refine ⟨I, σ, fun i hi => ?_, ?_, fun y hy => ?_⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
            simp [liveVars, hsp.1 q hq]
          · rw [List.toFinset_card_of_nodup hsp.2.1, hsp.2.2.1, hsum]
          · have hy' : ∀ q ∈ pairs, y q.1 = q.2 := by
              intro q hq; rw [hy q.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hq)), hσ q hq]
            have hrun := hsp.2.2.2 ∅ (fun _ hv => by cases hv) y hy'
            unfold repairedWitnessSearcher; rw [hrun]; simp [I]
      let P_s (s : Nat) (ρ : Restr n) : Prop :=
        ∃ (steps : List (PartialStep w)) (_hsum : (steps.map (·.pos.length)).sum = s)
          (_hr : steps.length ≤ s + k), HasStepsSize s steps ρ
      have hPs_le : ∀ s ∈ Finset.Ico t (t + w),
          subsetRestrProb D (P_s s) ≤ (16 * p * (w : ℚ)) ^ s * (2 : ℚ) ^ k := by
        intro s hs_mem
        have hs_b := Finset.mem_Ico.mp hs_mem
        let WitnessAt (c : SingleCode s k w) (ρ : Restr n) : Prop :=
          ∃ (steps : List (PartialStep w)) (hsum : (steps.map (·.pos.length)).sum = s)
            (hr : steps.length ≤ s + k),
            encodeSingleSteps steps hsum hr = c ∧ HasStepsSize s steps ρ
        have himp : ∀ ρ, P_s s ρ →
            ∃ c ∈ (Finset.univ : Finset (SingleCode s k w)).toList, WitnessAt c ρ := by
          intro ρ ⟨steps, hsum, hr, hsz⟩
          exact ⟨encodeSingleSteps steps hsum hr, Finset.mem_toList.mpr (Finset.mem_univ _),
            steps, hsum, hr, rfl, hsz⟩
        have h1 := subsetRestrProb_mono D himp
        have h2 := subsetRestrProb_exists_mem_le D
          (Finset.univ : Finset (SingleCode s k w)).toList WitnessAt ((2 * p) ^ s) (fun c _ => by
            by_cases hex : ∃ (steps : List (PartialStep w))
                (hsum : (steps.map (·.pos.length)).sum = s) (hr : steps.length ≤ s + k),
                encodeSingleSteps steps hsum hr = c
            · rcases hex with ⟨steps, hsum, hr, henc⟩
              have heqv : ∀ ρ, WitnessAt c ρ → HasStepsSize s steps ρ := by
                intro ρ ⟨steps', hsum', hr', henc', hsz⟩
                have heq := encodeSingleSteps_inj steps' steps hsum' hr' hsum hr (henc'.trans henc.symm)
                subst heq; exact hsz
              exact le_trans (subsetRestrProb_mono D heqv)
                (hprob_step s hs_b.1 (by omega) steps hsum)
            · have hz : subsetRestrProb D (WitnessAt c) = 0 := by
                unfold subsetRestrProb; apply Finset.sum_eq_zero; intro Λ _
                have hs0 : ∑ x : Fin n → Bool,
                    (if WitnessAt c (restrictOfSubset Λ x) then (1 : ℚ) else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro x _
                  have hnot : ¬ WitnessAt c (restrictOfSubset Λ x) := by
                    intro ⟨steps', hsum', hr', henc', _⟩
                    exact hex ⟨steps', hsum', hr', henc'⟩
                  simp [hnot]
                rw [hs0, zero_div, mul_zero]
              rw [hz]; exact pow_nonneg (by positivity) s)
        have hlen_c : ((Finset.univ : Finset (SingleCode s k w)).toList.length : ℚ) =
            (2 : ℚ) ^ k * (8 * (w : ℚ)) ^ s := by
          rw [Finset.length_toList, Finset.card_univ]
          exact card_singleCode s k w
        have hcalc : (2 : ℚ) ^ k * (8 * (w : ℚ)) ^ s * (2 * p) ^ s =
            (16 * p * (w : ℚ)) ^ s * (2 : ℚ) ^ k := by
          calc
            (2 : ℚ) ^ k * (8 * (w : ℚ)) ^ s * (2 * p) ^ s
                = ((8 * (w : ℚ)) * (2 * p)) ^ s * (2 : ℚ) ^ k := by
                  rw [mul_assoc, ← mul_pow]; ring
            _ = (16 * p * (w : ℚ)) ^ s * (2 : ℚ) ^ k := by congr 2; ring
        rw [hlen_c, hcalc] at h2
        exact le_trans h1 h2
      have hcov : ∀ ρ, t ≤ (gc0CDT C ρ).depth →
          ∃ s ∈ (Finset.Ico t (t + w)).toList, P_s s ρ := by
        intro ρ hdep
        obtain ⟨steps, pairs, htr, hlo, hhi, hzr⟩ :=
          gc0CDTAux_witness_exists C hc hw C.terms 0 _ 0 ρ t ht (by simp) rfl hdep
        let s := (steps.map (·.pos.length)).sum
        have hr : steps.length ≤ s + k := partialStep_length_le_sum_add_k steps k (by simpa using hzr)
        exact ⟨s, Finset.mem_toList.mpr (Finset.mem_Ico.mpr ⟨hlo, by omega⟩),
          steps, rfl, hr, pairs, htr⟩
      have h1 := subsetRestrProb_mono D hcov
      have h2 := subsetRestrProb_exists_mem_sum_le D (Finset.Ico t (t + w)).toList P_s
      have hsum_eq :
          ((Finset.Ico t (t + w)).toList.map (fun s => subsetRestrProb D (P_s s))).sum =
          ∑ s ∈ Finset.Ico t (t + w), subsetRestrProb D (P_s s) :=
        finset_toList_map_sum_eq (Finset.Ico t (t + w)) (fun s => subsetRestrProb D (P_s s))
      have hsum_le : ∑ s ∈ Finset.Ico t (t + w), subsetRestrProb D (P_s s) ≤
          ∑ s ∈ Finset.Ico t (t + w), (16 * p * (w : ℚ)) ^ s * (2 : ℚ) ^ k :=
        Finset.sum_le_sum (fun s hs => hPs_le s hs)
      have hgeo := sum_geom_Ico_le_two_mul (by positivity : 0 ≤ 16 * p * (w : ℚ)) h16_half t w
      have hpow2 : (2 : ℚ) ≤ (2 : ℚ) ^ t := by
        have : 2 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht)
        exact_mod_cast this
      calc
        subsetRestrProb D (fun ρ => t ≤ (gc0CDT C ρ).depth)
            ≤ ((Finset.Ico t (t + w)).toList.map (fun s => subsetRestrProb D (P_s s))).sum :=
              le_trans h1 h2
        _ = ∑ s ∈ Finset.Ico t (t + w), subsetRestrProb D (P_s s) := hsum_eq
        _ ≤ ∑ s ∈ Finset.Ico t (t + w), (16 * p * (w : ℚ)) ^ s * (2 : ℚ) ^ k := hsum_le
        _ = (∑ s ∈ Finset.Ico t (t + w), (16 * p * (w : ℚ)) ^ s) * (2 : ℚ) ^ k :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (16 * p * (w : ℚ)) ^ t) * (2 : ℚ) ^ k :=
              mul_le_mul_of_nonneg_right hgeo (by positivity)
        _ ≤ ((2 : ℚ) ^ t * (16 * p * (w : ℚ)) ^ t) * (2 : ℚ) ^ k := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
        _ = (32 * p * (w : ℚ)) ^ t * (2 : ℚ) ^ k := by
              rw [← mul_pow]; congr 1; ring

/-- Specialization of `Kumar '23` Theorem 20 to `Hastad14CommonDecisionTreeCore.restrProb`
(arbitrary `0 ≤ p ≤ 1`, no `K` truncation). -/
theorem kumar23_single_switching_rp {n k w t : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 1 ≤ t) (C : CleanOrlikeGK n k) (hc : C.IsClean) (hw : C.HasWidth w) :
    restrProb p (fun ρ => t ≤ (gc0CDT C ρ).depth) ≤
      (32 * p * (w : ℚ)) ^ t * (2 : ℚ) ^ k := by
  rw [← subsetRestrProb_rp_eq hp0 hp1 (K := t + w)]
  exact kumar23_single_switching_subset hp0 (rpSubsetBoundedDist n (t + w) hp0 hp1) ht
    (by omega) C hc hw

/-- `HybridBaseNode` (`G(k) ◦ {AND, OR}_w`) switching lemma in `HasDTDepth` form under `R_p`:
for `t ≥ 1`, `Pr_{ρ ~ R_p}[¬ HasDTDepth h.eval ρ (t - 1)] ≤ (32 * p * w) ^ t * 2 ^ k`, and hence
`Pr_{ρ ~ R_p}[¬ HasDTDepth h.eval ρ t] ≤ (32 * p * w) ^ (t + 1) * 2 ^ k`. -/
theorem kumar23_single_switching_hybrid_rp {n k w t : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : HybridBaseNode n k) (hw : h.HasWidth w) :
    @restrProb n p (fun ρ => ¬ HasDTDepth h.eval ρ t) (fun _ => Classical.propDecidable _) ≤
      (32 * p * (w : ℚ)) ^ (t + 1) * (2 : ℚ) ^ k := by
  classical
  let C := toCleanOrlike h
  have hsp := toCleanOrlike_spec h hw
  have himp : ∀ ρ : Restr n, ¬ HasDTDepth h.eval ρ t → t + 1 ≤ (gc0CDT C ρ).depth := by
    intro ρ hnot
    by_contra hlt
    apply hnot
    refine ⟨gc0CDT C ρ, by omega, fun x => ?_⟩
    rw [gc0CDT_eval, hsp.1]
  rw [restrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _]
  exact le_trans (restrProb_mono hp0 hp1 himp)
    (kumar23_single_switching_rp hp0 hp1 (Nat.succ_pos t) C hsp.2.1 hsp.2.2.1)


end PNP.Kumar23SingleSwitchingBase
