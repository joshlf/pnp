/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.BB19ResilientPtrSeparationCore

/-!
# Aborting Query Trees, Err+Abort Yao Minimax, & Strong Direct Sum (`Prop 14`–`Thm 2`)

This module formalizes Section 3 and the Shaltiel distributional direct-sum counterexample from
Eric Blais and Joshua Brody, *Optimal Separation and Strong Direct Sum for Randomized Query
Complexity* (*34th CCC*, LIPIcs Vol. 137, pp. 29:1–29:17, 2019,
`https://doi.org/10.4230/LIPIcs.CCC.2019.29`):

1. **Algorithms That Can Abort (`AbortQueryDT`, `Proposition 14`):**
   - Represents aborting deterministic and randomized decision trees as `QueryDT (Fin n) Bool
     (Option α)` and `FinDist (AbortQueryDT n α)` with disjoint `abort` (`none`) and `err`
     (`some v` with `v ≠ f x`) indicators.
   - Proves **Proposition 14**: Markov truncation at depth `⌊q / δ⌋` gives `R_{δ,ε}(f) ≤ q / δ`,
     while `0`-depth leaf normalization (`d = 0`) and `M`-round retry with `fullQueryDT f` fallback
     (`d ≥ 1`) yield `R̄_ε(f) ≤ (1 / (1 - δ)) * R_{δ, (1 - δ)ε}(f)` (in homogeneous `2 * d / (1 - δ)`
     and arbitrary `+ γ` forms).
2. **Err+Abort Yao Minimax Principle (`Lemma 15`, `[BB19-F3]`):**
   - Proves `max_μ D^μ_{δ/α, ε/β}(f) ≤ R_{δ,ε}(f) ≤ max_μ D^μ_{αδ, βε}(f)` for all `α, β > 0`
     with `α + β ≤ 1` and all `δ, ε ≥ 0`, handling the `δ = 0` and `ε = 0` payoff-degeneracy
     boundaries via `InputDist.uniform` support perturbation (`Strat₀` / `Strat₁`).
3. **Distributional Strong Direct Sum (`Lemma 16`, `[BB19-LEM16-THM2-ERRATA]`):**
   - Uses unconditional joint coordinate-failure telescoping (`FailAt i`, `< i*` check in simulation
     Step 2, and reweighted `(1/6, 1/2, 1/24, 1/6)` Markov weights with `360 q / k` truncation)
     to establish `D^{μ^k}_{δ', ε'}(f^k) ≥ (k / 360) * D^μ_{1/20 + 6 δ' + 2 ε', 72 ε' / k}(f)`
     cleanly without dividing by `1 - δ` or suffering `Δ > 1` overflow.
4. **Expected-Query Strong Direct Sum (`Theorem 2`) & Shaltiel Counterexamples:**
   - Proves **Theorem 2**: `R̄_{ε/k}(f) ≤ 81504000 · R̄_ε(f^k) / k` uniformly for every
     `f : Assignment n → Bool`, `k ≥ 2`, and `0 ≤ ε ≤ 1 / 20` (`283`-run majority for `k ≥ 144`,
     coordinate-`0` projection + `19`-run majority for `2 ≤ k < 144`).
   - Proves explicit Shaltiel counterexamples showing why aborting is essential in distributional
     minimax direct-sum proofs (`1/8` vs `15/64` at `d = 0`, and `n + 2 < 2 (n + 1)` flagged parity).

## References

- Eric Blais and Joshua Brody (2019), *Optimal Separation and Strong Direct Sum for Randomized
  Query Complexity*, *34th Computational Complexity Conference (CCC 2019)*, LIPIcs Vol. 137,
  pp. 29:1–29:17, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`.
- Ronen Shaltiel (2003), *Towards proving strong direct product theorems*, *Computational
  Complexity*, 12(1-2):1–22.
-/

set_option autoImplicit false

namespace PNP.BB19AbortMinimaxDirectSumCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth dtComputeFn fullQueryDT fullQueryDT_spec)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT HasRandDTDepth dtDistErr HasDistDTDepth
  finite_yao_minimax seqDT)
open PNP.BB19ResilientPtrSeparationCore (genDepth genQueries dtQueries dtQueries_le_dtDepth GenRandDT
  GenRandDT.avgQueries_nonneg RandDT.avgQueries HasAvgRandDT finDist_expect_add finDist_expect_sub finDistPi
  finDistPi_expect_apply finDistPi_mem_support finDistVec iidList_entry_length iidList_entry_mem
  hasAvgRandDT_majority_amplify)

/-! ## Section 1: Aborting Decision Trees & `InputDist`/`FinDist` Product Helpers -/

/-- A deterministic decision tree that may abort by returning `none`. -/
abbrev AbortQueryDT (n : Nat) (α : Type) := QueryDT (Fin n) Bool (Option α)

/-- A randomized decision tree that may abort, represented as a finite distribution over
`AbortQueryDT n α`. -/
abbrev AbortRandDT (n : Nat) (α : Type) := FinDist (AbortQueryDT n α)

/-- Worst-case depth of an aborting randomized decision tree `T : AbortRandDT n α`. -/
def AbortRandDT.depth {n : Nat} {α : Type} (T : AbortRandDT n α) : Nat :=
  T.entries.foldr (fun e acc => max (dtDepth e.2) acc) 0

/-- Every tree in `T.entries` has depth at most `T.depth`. -/
theorem AbortRandDT.dtDepth_le_depth {n : Nat} {α : Type} (T : AbortRandDT n α) :
    ∀ e ∈ T.entries, dtDepth e.2 ≤ T.depth := by
  dsimp only [AbortRandDT.depth]
  induction T.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he; simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e hrest) (Nat.le_max_right _ _)

/-- Upper bound criterion for `AbortRandDT.depth`. -/
theorem AbortRandDT.depth_le_of_all {n : Nat} {α : Type} (T : AbortRandDT n α) (d : Nat)
    (h : ∀ e ∈ T.entries, dtDepth e.2 ≤ d) : T.depth ≤ d := by
  dsimp only [AbortRandDT.depth]
  have haux : ∀ L : List (ℝ × AbortQueryDT n α), (∀ e ∈ L, dtDepth e.2 ≤ d) →
      L.foldr (fun e acc => max (dtDepth e.2) acc) 0 ≤ d := by
    intro L
    induction L with
    | nil => intro _; exact Nat.zero_le d
    | cons a rest ih =>
        intro hL; simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux T.entries h

/-- Indicator (`1` iff `t` aborts on `x`, `0` otherwise). -/
noncomputable def abortInd {n : Nat} {α : Type} (t : AbortQueryDT n α) (x : Assignment n) : ℝ := by
  classical
  exact if t.eval x = none then 1 else 0

/-- Disjoint error indicator (`1` iff `t` returns `some v` with `v ≠ f x`, `0` otherwise). -/
noncomputable def errInd {n : Nat} {α : Type} (t : AbortQueryDT n α) (f : Assignment n → α)
    (x : Assignment n) : ℝ := by
  classical
  exact if ∃ v, t.eval x = some v ∧ v ≠ f x then 1 else 0

private theorem abortInd_nonneg {n : Nat} {α : Type} (t : AbortQueryDT n α) (x : Assignment n) :
    0 ≤ abortInd t x := by
  dsimp only [abortInd]; split_ifs <;> norm_num

private theorem errInd_nonneg {n : Nat} {α : Type} (t : AbortQueryDT n α) (f : Assignment n → α)
    (x : Assignment n) : 0 ≤ errInd t f x := by
  dsimp only [errInd]; split_ifs <;> norm_num

/-- Probability that `T : AbortRandDT n α` aborts on input `x`. -/
noncomputable def AbortRandDT.abortProb {n : Nat} {α : Type} (T : AbortRandDT n α)
    (x : Assignment n) : ℝ :=
  T.expect fun t => abortInd t x

/-- Probability that `T : AbortRandDT n α` outputs a non-aborting wrong answer for `f` on `x`. -/
noncomputable def AbortRandDT.errProb {n : Nat} {α : Type} (T : AbortRandDT n α)
    (f : Assignment n → α) (x : Assignment n) : ℝ :=
  T.expect fun t => errInd t f x

/-- Distributional abort probability of `t` under input distribution `μ`. -/
noncomputable def dtDistAbort {n : Nat} {α : Type} (t : AbortQueryDT n α)
    (μ : InputDist (Assignment n)) : ℝ :=
  μ.expect fun x => abortInd t x

/-- Distributional non-aborting error probability of `t` on `f` under `μ`. -/
noncomputable def dtDistErrAbort {n : Nat} {α : Type} (t : AbortQueryDT n α)
    (f : Assignment n → α) (μ : InputDist (Assignment n)) : ℝ :=
  μ.expect fun x => errInd t f x

/-- Worst-case randomized err+abort query complexity `R_{δ, ε}(f) ≤ d`. -/
def HasAbortRandDepth {n : Nat} {α : Type} (f : Assignment n → α) (δ ε : ℝ) (d : Nat) : Prop :=
  ∃ T : AbortRandDT n α, T.depth ≤ d ∧ ∀ x : Assignment n, T.abortProb x ≤ δ ∧ T.errProb f x ≤ ε

/-- Distributional err+abort query complexity `D^μ_{δ, ε}(f) ≤ d`. -/
def HasAbortDistDepth {n : Nat} {α : Type} (f : Assignment n → α)
    (μ : InputDist (Assignment n)) (δ ε : ℝ) (d : Nat) : Prop :=
  ∃ t : AbortQueryDT n α, dtDepth t ≤ d ∧ dtDistAbort t μ ≤ δ ∧ dtDistErrAbort t f μ ≤ ε

private theorem inputDist_expect_const {ι : Type} [Fintype ι] (μ : InputDist ι) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  dsimp only [InputDist.expect]; rw [← Finset.sum_mul, μ.sum_one, one_mul]

private theorem inputDist_expect_add {ι : Type} [Fintype ι] (μ : InputDist ι) (g₁ g₂ : ι → ℝ) :
    μ.expect (fun x => g₁ x + g₂ x) = μ.expect g₁ + μ.expect g₂ := by
  dsimp only [InputDist.expect]; simp_rw [mul_add]; exact Finset.sum_add_distrib

private theorem inputDist_expect_const_mul {ι : Type} [Fintype ι] (μ : InputDist ι) (c : ℝ)
    (g : ι → ℝ) : μ.expect (fun x => c * g x) = c * μ.expect g := by
  dsimp only [InputDist.expect]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem inputDist_expect_le_expect {ι : Type} [Fintype ι] (μ : InputDist ι) {g₁ g₂ : ι → ℝ}
    (h : ∀ x, g₁ x ≤ g₂ x) : μ.expect g₁ ≤ μ.expect g₂ :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

private theorem inputDist_expect_nonneg {ι : Type} [Fintype ι] (μ : InputDist ι) {g : ι → ℝ}
    (h : ∀ x, 0 ≤ g x) : 0 ≤ μ.expect g := by
  rw [← inputDist_expect_const μ 0]; exact inputDist_expect_le_expect μ h

private theorem inputDist_eq_zero_of_expect_le_zero {ι : Type} [Fintype ι] (μ : InputDist ι)
    {g : ι → ℝ} (hg : ∀ x, 0 ≤ g x) (hle : μ.expect g ≤ 0) {x : ι} (hpx : 0 < μ.prob x) :
    g x = 0 := by
  have hterm : μ.prob x * g x ≤ μ.expect g := by
    dsimp only [InputDist.expect]
    exact Finset.single_le_sum (fun y _ => mul_nonneg (μ.nonneg y) (hg y)) (Finset.mem_univ x)
  have hn : μ.prob x * g x ≤ 0 := le_trans hterm hle
  have hp : 0 ≤ μ.prob x * g x := mul_nonneg (μ.nonneg x) (hg x)
  exact (mul_eq_zero.mp (le_antisymm hn hp)).resolve_left (ne_of_gt hpx)

private theorem finDist_expect_swap_inputDist {α ι : Type} [Fintype ι]
    (D : FinDist α) (μ : InputDist ι) (F : α → ι → ℝ) :
    D.expect (fun a => μ.expect (fun x => F a x)) =
      μ.expect (fun x => D.expect (fun a => F a x)) := by
  dsimp only [InputDist.expect]
  rw [D.expect_finset_sum]
  exact Finset.sum_congr rfl fun x _ => D.expect_const_mul (μ.prob x) (fun a => F a x)

private theorem list_sum_le_of_le {α : Type} (L : List (ℝ × α)) (f g : α → ℝ)
    (hnn : ∀ e ∈ L, 0 ≤ e.1) (hle : ∀ e ∈ L, 0 < e.1 → f e.2 ≤ g e.2) :
    (L.map fun e => e.1 * f e.2).sum ≤ (L.map fun e => e.1 * g e.2).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha_nn : 0 ≤ a.1 := hnn a List.mem_cons_self
      have h1 : a.1 * f a.2 ≤ a.1 * g a.2 := by
        rcases eq_or_lt_of_le ha_nn with ha0 | hapos
        · rw [← ha0]; norm_num
        · exact mul_le_mul_of_nonneg_left (hle a List.mem_cons_self hapos) ha_nn
      exact add_le_add h1 (ih (fun e he => hnn e (List.mem_cons_of_mem a he))
        fun e he => hle e (List.mem_cons_of_mem a he))

private theorem list_sum_lt_of_le_of_lt {α : Type} (L : List (ℝ × α)) (f g : α → ℝ)
    (hnn : ∀ e ∈ L, 0 ≤ e.1) (hle : ∀ e ∈ L, 0 < e.1 → f e.2 ≤ g e.2)
    {e₀ : ℝ × α} (he₀ : e₀ ∈ L) (hw₀ : 0 < e₀.1) (hlt₀ : f e₀.2 < g e₀.2) :
    (L.map fun e => e.1 * f e.2).sum < (L.map fun e => e.1 * g e.2).sum := by
  induction L with
  | nil => cases he₀
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hrest_nn : ∀ e ∈ rest, 0 ≤ e.1 := fun e he => hnn e (List.mem_cons_of_mem a he)
      have hrest_le : ∀ e ∈ rest, 0 < e.1 → f e.2 ≤ g e.2 :=
        fun e he => hle e (List.mem_cons_of_mem a he)
      rcases List.mem_cons.mp he₀ with rfl | hmem
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt₀ hw₀)
          (list_sum_le_of_le rest f g hrest_nn hrest_le)
      · have ha_nn : 0 ≤ a.1 := hnn a List.mem_cons_self
        have h1 : a.1 * f a.2 ≤ a.1 * g a.2 := by
          rcases eq_or_lt_of_le ha_nn with ha0 | hapos
          · rw [← ha0]; norm_num
          · exact mul_le_mul_of_nonneg_left (hle a List.mem_cons_self hapos) ha_nn
        exact add_lt_add_of_le_of_lt h1 (ih hrest_nn hrest_le hmem)

private theorem exists_pos_weight_lt_of_expect_lt {α : Type} (D : FinDist α) {g : α → ℝ}
    {c : ℝ} (hlt : D.expect g < c) : ∃ e ∈ D.entries, 0 < e.1 ∧ g e.2 < c := by
  by_contra hnone; push Not at hnone
  have hge : D.expect (fun _ => c) ≤ D.expect g :=
    list_sum_le_of_le D.entries (fun _ => c) g D.nonneg hnone
  rw [D.expect_const] at hge; linarith

private theorem finDist_eq_zero_of_expect_le_zero {α : Type} (D : FinDist α) {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) (hle : D.expect g ≤ 0) {e : ℝ × α} (he : e ∈ D.entries) (hw : 0 < e.1) :
    g e.2 = 0 := by
  by_contra hne
  have hpos : 0 < g e.2 := lt_of_le_of_ne (hg e.2) (Ne.symm hne)
  have hlt : D.expect (fun _ => (0 : ℝ)) < D.expect g :=
    list_sum_lt_of_le_of_lt D.entries (fun _ => 0) g D.nonneg (fun x _ _ => hg x.2) he hw hpos
  rw [D.expect_const] at hlt; linarith

private theorem markov_exceed_lt {α : Type} (D : FinDist α) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    {μ_ub w : ℝ} (hw : 0 < w) (hμ : 0 ≤ μ_ub) (hE : D.expect p ≤ μ_ub) :
    D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) < w := by
  by_cases hex : ∃ e ∈ D.entries, 0 < e.1 ∧ μ_ub / w < p e.2
  · obtain ⟨e₀, he₀, hw₀, hgt₀⟩ := hex
    rcases eq_or_lt_of_le hμ with rfl | hμpos
    · have hz := finDist_eq_zero_of_expect_le_zero D hp hE he₀ hw₀
      simp only [zero_div, hz, lt_self_iff_false] at hgt₀
    · have hlt_exp : D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) <
          D.expect (fun a => (w / μ_ub) * p a) := by
        dsimp only [FinDist.expect]
        refine list_sum_lt_of_le_of_lt D.entries (fun a => if μ_ub / w < p a then (1 : ℝ) else 0)
          (fun a => (w / μ_ub) * p a) D.nonneg (fun e _ _ => ?_) he₀ hw₀ ?_
        · split_ifs with hgt
          · calc (1 : ℝ) = (w / μ_ub) * (μ_ub / w) := by field_simp
              _ ≤ (w / μ_ub) * p e.2 :=
                  mul_le_mul_of_nonneg_left (le_of_lt hgt) (div_nonneg (le_of_lt hw) (le_of_lt hμpos))
          · exact mul_nonneg (div_nonneg (le_of_lt hw) (le_of_lt hμpos)) (hp e.2)
        · simp only [hgt₀, ↓reduceIte]
          calc (1 : ℝ) = (w / μ_ub) * (μ_ub / w) := by field_simp
            _ < (w / μ_ub) * p e₀.2 := mul_lt_mul_of_pos_left hgt₀ (div_pos hw hμpos)
      rw [D.expect_const_mul] at hlt_exp
      exact lt_of_lt_of_le hlt_exp
        (by calc (w / μ_ub) * D.expect p ≤ (w / μ_ub) * μ_ub :=
                mul_le_mul_of_nonneg_left hE (div_nonneg (le_of_lt hw) (le_of_lt hμpos))
            _ = w := by field_simp)
  · push Not at hex
    have hle : D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) ≤ 0 := by
      have hzero : D.expect (fun _ => (0 : ℝ)) = 0 := D.expect_const 0
      conv_rhs => rw [← hzero]
      dsimp only [FinDist.expect]
      exact list_sum_le_of_le D.entries (fun a => if μ_ub / w < p a then (1 : ℝ) else 0)
        (fun _ => 0) D.nonneg fun e he hw1 => by
          have hle1 : p e.2 ≤ μ_ub / w := hex e he hw1
          simp [not_lt_of_ge hle1]
    have hge : 0 ≤ D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) :=
      calc (0 : ℝ) = D.expect (fun _ => 0) := (D.expect_const 0).symm
        _ ≤ _ := D.expect_le_expect fun _ _ => by split_ifs <;> norm_num
    linarith

/-- Convert any finite input distribution `μ : InputDist ι` into a `FinDist ι`. -/
noncomputable def inputToFinDist {ι : Type} [Fintype ι] (μ : InputDist ι) : FinDist ι where
  entries := (Finset.univ : Finset ι).toList.map fun x => (μ.prob x, x)
  nonneg _ he := by obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; exact μ.nonneg x
  sum_one := by
    rw [List.map_map]; change (Finset.univ.toList.map μ.prob).sum = 1
    have heq : (Finset.univ.toList.map μ.prob).sum = ∑ x : ι, μ.prob x := by
      change (Finset.univ.toList.map μ.prob).sum = (Finset.univ.val.map μ.prob).sum
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rw [heq, μ.sum_one]

/-- Expectation under `inputToFinDist μ` equals `μ.expect`. -/
theorem inputToFinDist_expect {ι : Type} [Fintype ι] (μ : InputDist ι) (g : ι → ℝ) :
    (inputToFinDist μ).expect g = μ.expect g := by
  dsimp only [inputToFinDist, FinDist.expect, InputDist.expect]; rw [List.map_map]
  change (Finset.univ.toList.map fun x => μ.prob x * g x).sum =
    ((Finset.univ : Finset ι).val.map fun x => μ.prob x * g x).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

private theorem iidList_expect_sum {α : Type} (D : FinDist α) (g : α → ℝ) :
    ∀ m : Nat, (FinDist.iidList m D).expect (fun ls => (ls.map g).sum) = (m : ℝ) * D.expect g
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : α, (FinDist.iidList m D).expect (fun b => ((a :: b).map g).sum) =
          g a + (m : ℝ) * D.expect g := fun a => by
        rw [show (fun b : List α => ((a :: b).map g).sum) = fun b => g a + (b.map g).sum from
              funext fun b => by simp [List.map_cons, List.sum_cons],
            finDist_expect_add, (FinDist.iidList m D).expect_const, iidList_expect_sum D g m]
      have hrew : D.expect (fun a => (FinDist.iidList m D).expect fun b => ((a :: b).map g).sum) =
          D.expect fun a => g a + (m : ℝ) * D.expect g := D.expect_congr fun e _ => hinner e.2
      rw [hrew, finDist_expect_add, D.expect_const]; push_cast; ring

/-- Convert any finite distribution `D : FinDist ι` over a finite type into an `InputDist ι`. -/
noncomputable def finDistToInputDist {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : FinDist ι) : InputDist ι where
  prob x := D.expect fun y => if y = x then 1 else 0
  nonneg x :=
    calc (0 : ℝ) = D.expect (fun _ => 0) := (D.expect_const 0).symm
      _ ≤ _ := D.expect_le_expect fun _ _ => by split_ifs <;> norm_num
  sum_one := by
    rw [← D.expect_finset_sum]
    have hrew : D.expect (fun a => ∑ x : ι, if a = x then (1 : ℝ) else 0) = D.expect fun _ => 1 :=
      D.expect_congr fun _ _ => by simp [Finset.mem_univ]
    rw [hrew, D.expect_const]

/-- Expectation under `finDistToInputDist D` equals `D.expect`. -/
theorem finDistToInputDist_expect {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : FinDist ι) (g : ι → ℝ) : (finDistToInputDist D).expect g = D.expect g := by
  dsimp only [InputDist.expect, finDistToInputDist]
  have h1 : ∀ x : ι, D.expect (fun y => if y = x then (1 : ℝ) else 0) * g x =
      D.expect (fun y => if y = x then g x else 0) := fun x => by
    rw [mul_comm, ← D.expect_const_mul]
    exact D.expect_congr fun e _ => by split_ifs <;> ring
  simp_rw [h1]; rw [← D.expect_finset_sum]
  exact D.expect_congr fun e _ => by simp

/-! ## Section 2: `Proposition 14` (`HasAvgRandDT` ↔ `HasAbortRandDepth`) -/

/-- Truncate a decision tree at depth `B`, aborting (`none`) whenever query budget `B` is exceeded. -/
def truncateAbortDT {n : Nat} {α : Type} :
    Nat → QueryDT (Fin n) Bool α → AbortQueryDT n α
  | _, .leaf a => .leaf (some a)
  | 0, .branch _ _ => .leaf none
  | B + 1, .branch v k => .branch v fun b => truncateAbortDT B (k b)

private theorem truncateAbortDT_depth_le {n : Nat} {α : Type} :
    ∀ (B : Nat) (t : QueryDT (Fin n) Bool α), dtDepth (truncateAbortDT B t) ≤ B
  | B, .leaf _ => by cases B <;> simp [truncateAbortDT, dtDepth]
  | 0, .branch _ _ => Nat.le_refl 0
  | B + 1, .branch _ k => by
      dsimp only [truncateAbortDT, dtDepth]
      have h0 := truncateAbortDT_depth_le B (k false)
      have h1 := truncateAbortDT_depth_le B (k true)
      omega

private theorem truncateAbortDT_eval_spec {n : Nat} {α : Type} :
    ∀ (B : Nat) (t : QueryDT (Fin n) Bool α) (x : Assignment n),
      (dtQueries t x ≤ B → (truncateAbortDT B t).eval x = some (t.eval x)) ∧
      (B < dtQueries t x → (truncateAbortDT B t).eval x = none)
  | B, .leaf a, x => by
      cases B <;> simp [truncateAbortDT, QueryDT.eval, dtQueries, genQueries]
  | 0, .branch _ _, _ => ⟨fun h => by simp [dtQueries, genQueries] at h, fun _ => rfl⟩
  | B + 1, .branch v k, x => by
      have ih := truncateAbortDT_eval_spec B (k (x v)) x
      dsimp only [truncateAbortDT, QueryDT.eval, dtQueries, genQueries] at ih ⊢
      exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩

/-- **Proposition 14 (Part 1, `R_{δ, ε}(f) ≤ ⌊q / δ⌋`):**
Any randomized algorithm solving `f` with error `≤ ε` and expected query cost `≤ q` compiles via
Markov truncation at depth `B = ⌊q / δ⌋` into an aborting tree of worst-case depth `≤ ⌊q / δ⌋`,
abort probability `≤ δ`, and error probability `≤ ε`. -/
theorem proposition14_avg_to_abort {n : Nat} {α : Type} {f : Assignment n → α} {ε q δ : ℝ}
    (hδ : 0 < δ) (h : HasAvgRandDT f ε q) :
    HasAbortRandDepth f δ ε (Nat.floor (q / δ)) := by
  classical
  obtain ⟨T, herr, havg⟩ := h
  let B := Nat.floor (q / δ)
  let T' : AbortRandDT n α := T.map (truncateAbortDT B)
  refine ⟨T', AbortRandDT.depth_le_of_all T' B fun e he => ?_, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact truncateAbortDT_depth_le B e₀.2
  · dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map]
    have hB_pos : (0 : ℝ) < ((B + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    have hlt : q / δ < ((B + 1 : Nat) : ℝ) := by
      simpa [B, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (q / δ)
    have hq_lt : q < δ * ((B + 1 : Nat) : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hlt
    have hmarkov : ((B + 1 : Nat) : ℝ) *
          T.expect (fun t => abortInd (truncateAbortDT B t) x) ≤ RandDT.avgQueries T x := by
      rw [← T.expect_const_mul]
      dsimp only [RandDT.avgQueries, GenRandDT.avgQueries]
      refine T.expect_le_expect fun e _ => ?_
      dsimp only [abortInd]
      by_cases hgt : B < dtQueries e.2 x
      · rw [(truncateAbortDT_eval_spec B e.2 x).2 hgt]; simp only [↓reduceIte, mul_one]
        exact_mod_cast hgt
      · have hle : dtQueries e.2 x ≤ B := Nat.le_of_not_gt hgt
        rw [(truncateAbortDT_eval_spec B e.2 x).1 hle]; simp only [Option.some_ne_none, ↓reduceIte,
          mul_zero, Nat.cast_nonneg]
    have h1 : ((B + 1 : Nat) : ℝ) * T.expect (fun t => abortInd (truncateAbortDT B t) x) ≤
        ((B + 1 : Nat) : ℝ) * δ := le_trans hmarkov (le_trans (havg x) (by linarith))
    exact le_of_mul_le_mul_left h1 hB_pos
  · dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map]
    refine le_trans (T.expect_le_expect fun e _ => ?_) (herr x)
    dsimp only [errInd]
    by_cases hle : dtQueries e.2 x ≤ B
    · rw [(truncateAbortDT_eval_spec B e.2 x).1 hle]
      split_ifs with h1 h2
      · obtain ⟨v, hv, hne⟩ := h1; cases Option.some.inj hv; exact False.elim (hne h2)
      · exact le_rfl
      · exact le_rfl
      · norm_num
    · rw [(truncateAbortDT_eval_spec B e.2 x).2 (Nat.lt_of_not_ge hle)]
      simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte]
      split_ifs <;> norm_num

private noncomputable def nonAbortEntries {n : Nat} {α : Type} (x₀ : Assignment n) (pSucc : ℝ)
    (e : ℝ × AbortQueryDT n α) : List (ℝ × QueryDT (Fin n) Bool α) :=
  (e.2.eval x₀).elim [] (fun v => [(e.1 / pSucc, .leaf v)])

private noncomputable def nonAbortZeroTreeDist {n : Nat} {α : Type} (T : AbortRandDT n α)
    (x₀ : Assignment n) (pSucc : ℝ) (hp : 0 < pSucc)
    (heq_p : T.expect (fun t => 1 - abortInd t x₀) = pSucc) : RandDT n α where
  entries := T.entries.flatMap (nonAbortEntries x₀ pSucc)
  nonneg e he := by
    obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he
    dsimp only [nonAbortEntries] at hm
    cases h : e₀.2.eval x₀ with
    | none => rw [h] at hm; cases hm
    | some v =>
        rw [h] at hm; simp only [Option.elim_some, List.mem_singleton] at hm; subst hm
        exact div_nonneg (T.nonneg e₀ he₀) (le_of_lt hp)
  sum_one := by
    have haux : ∀ L : List (ℝ × AbortQueryDT n α),
        ((L.flatMap (nonAbortEntries x₀ pSucc)).map Prod.fst).sum =
        (L.map fun e => e.1 * (if e.2.eval x₀ = none then (0 : ℝ) else 1)).sum / pSucc := fun L => by
      induction L with
      | nil => simp
      | cons a rest ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
          dsimp only [nonAbortEntries]
          cases a.2.eval x₀
          · simp
          · simp; ring
    have h1 := haux T.entries
    have hrew : (T.entries.map fun e => e.1 * (if e.2.eval x₀ = none then (0 : ℝ) else 1)).sum =
        T.expect (fun t => 1 - abortInd t x₀) := by
      dsimp only [FinDist.expect, abortInd]; congr 1
      exact List.map_congr_left fun e _ => by split_ifs <;> ring
    rw [h1, hrew, heq_p, div_self (ne_of_gt hp)]

private theorem dtDepth_zero_eval_const {n : Nat} {α : Type} :
    ∀ (t : QueryDT (Fin n) Bool α), dtDepth t = 0 → ∀ x y : Assignment n, t.eval x = t.eval y
  | .leaf _, _, _, _ => rfl
  | .branch _ _, h, _, _ => by simp [dtDepth] at h

/-- Retry a list of aborting decision trees sequentially, returning the first non-aborting answer
or running deterministic fallback `fb` if every round aborts. -/
def retryAbortTree {n : Nat} {α : Type} (fb : QueryDT (Fin n) Bool α) :
    List (AbortQueryDT n α) → QueryDT (Fin n) Bool α
  | [] => fb
  | t :: ts => seqDT t fun o => o.elim (retryAbortTree fb ts) .leaf

private theorem seqDT_eval_eq {n : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin n) Bool α) (cont : α → QueryDT (Fin n) Bool β) (x : Assignment n),
      (seqDT t cont).eval x = (cont (t.eval x)).eval x
  | .leaf _, _, _ => rfl
  | .branch _ k, cont, x => seqDT_eval_eq (k (x _)) cont x

private theorem seqDT_dtQueries_eq {n : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin n) Bool α) (cont : α → QueryDT (Fin n) Bool β) (x : Assignment n),
      dtQueries (seqDT t cont) x = dtQueries t x + dtQueries (cont (t.eval x)) x
  | .leaf _, _, _ => by simp [seqDT, dtQueries, genQueries, QueryDT.eval]
  | .branch v k, cont, x => by
      dsimp only [seqDT, dtQueries, genQueries, QueryDT.eval]
      have h := seqDT_dtQueries_eq (k (x v)) cont x; dsimp only [dtQueries] at h; omega

private theorem retryAbortTree_cons_eval {n : Nat} {α : Type} (fb : QueryDT (Fin n) Bool α)
    (t : AbortQueryDT n α) (ts : List (AbortQueryDT n α)) (x : Assignment n) :
    (retryAbortTree fb (t :: ts)).eval x =
      (t.eval x).elim ((retryAbortTree fb ts).eval x) id := by
  dsimp only [retryAbortTree]; rw [seqDT_eval_eq]; cases t.eval x <;> rfl

private theorem retryAbortTree_cons_dtQueries {n : Nat} {α : Type} (fb : QueryDT (Fin n) Bool α)
    (t : AbortQueryDT n α) (ts : List (AbortQueryDT n α)) (x : Assignment n) :
    dtQueries (retryAbortTree fb (t :: ts)) x =
      dtQueries t x + (t.eval x).elim (dtQueries (retryAbortTree fb ts) x) (fun _ => 0) := by
  dsimp only [retryAbortTree]; rw [seqDT_dtQueries_eq]
  cases t.eval x <;> simp [dtQueries, genQueries]

private theorem retryAbortTree_eval_iidList {n : Nat} {α : Type} (T : AbortRandDT n α)
    {f : Assignment n → α} {δ ε : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1) (hε0 : 0 ≤ ε)
    (hspec : ∀ x, T.abortProb x ≤ δ ∧ T.errProb f x ≤ (1 - δ) * ε)
    (fb : QueryDT (Fin n) Bool α) (hfb : ∀ x, fb.eval x = f x) (x : Assignment n) :
    ∀ M : Nat,
      (FinDist.iidList M T).expect (fun ts =>
        @ite ℝ ((retryAbortTree fb ts).eval x = f x) (Classical.propDecidable _) 0 1) ≤ ε := by
  classical
  intro M
  induction M with
  | zero =>
      simp only [FinDist.iidList, FinDist.expect_pure, retryAbortTree, hfb x, ↓reduceIte]; exact hε0
  | succ M ih =>
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ t : AbortQueryDT n α, (FinDist.iidList M T).expect (fun ts =>
            @ite ℝ ((retryAbortTree fb (t :: ts)).eval x = f x) (Classical.propDecidable _) 0 1) ≤
          errInd t f x + abortInd t x * ε := fun t => by
        dsimp only [errInd, abortInd]
        cases hte : t.eval x with
        | none =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  @ite ℝ ((retryAbortTree fb (t :: ts)).eval x = f x) (Classical.propDecidable _) 0 1) =
                (FinDist.iidList M T).expect (fun ts =>
                  @ite ℝ ((retryAbortTree fb ts).eval x = f x) (Classical.propDecidable _) 0 1) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by simp [retryAbortTree_cons_eval, hte]
            rw [hrew]; simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, zero_add,
              one_mul]; exact ih
        | some v =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  @ite ℝ ((retryAbortTree fb (t :: ts)).eval x = f x) (Classical.propDecidable _) 0 1) =
                (FinDist.iidList M T).expect (fun _ =>
                  @ite ℝ (v = f x) (Classical.propDecidable _) 0 1) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by simp [retryAbortTree_cons_eval, hte]
            rw [hrew, (FinDist.iidList M T).expect_const]; simp only [Option.some.injEq,
              exists_eq_left', reduceCtorEq, ↓reduceIte, zero_mul, add_zero]
            split_ifs <;> norm_num
      have h1 : T.expect (fun t => (FinDist.iidList M T).expect fun ts =>
            @ite ℝ ((retryAbortTree fb (t :: ts)).eval x = f x) (Classical.propDecidable _) 0 1) ≤
          T.expect (fun t => errInd t f x + abortInd t x * ε) := T.expect_le_expect fun et _ => hstep et.2
      have hlin : T.expect (fun t => errInd t f x + abortInd t x * ε) =
          T.errProb f x + T.abortProb x * ε := by
        rw [finDist_expect_add]; congr 1
        have hmul : T.expect (fun t => abortInd t x * ε) = ε * T.abortProb x := by
          dsimp only [AbortRandDT.abortProb]; rw [← T.expect_const_mul]
          exact T.expect_congr fun _ _ => mul_comm _ _
        rw [hmul, mul_comm]
      have hpa_le : T.abortProb x ≤ δ := (hspec x).1
      have hpe_le : T.errProb f x ≤ (1 - δ) * ε := (hspec x).2
      have hpa_mul : T.abortProb x * ε ≤ δ * ε := mul_le_mul_of_nonneg_right hpa_le hε0
      linarith

private theorem retryAbortTree_queries_iidList {n : Nat} {α : Type} (T : AbortRandDT n α)
    {d : Nat} (hdep : T.depth ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ < 1)
    (hab : ∀ x, T.abortProb x ≤ δ) (fb : QueryDT (Fin n) Bool α) (x : Assignment n) :
    ∀ M : Nat,
      (FinDist.iidList M T).expect (fun ts => (dtQueries (retryAbortTree fb ts) x : ℝ)) ≤
        (d : ℝ) * (∑ r ∈ Finset.range M, δ ^ r) + δ ^ M * (dtQueries fb x : ℝ) := by
  intro M
  induction M with
  | zero => simp [FinDist.iidList, retryAbortTree]
  | succ M ih =>
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      let qPrev := (FinDist.iidList M T).expect fun ts => (dtQueries (retryAbortTree fb ts) x : ℝ)
      have hqPrev_nn : 0 ≤ qPrev :=
        calc (0 : ℝ) = (FinDist.iidList M T).expect (fun _ => 0) :=
              ((FinDist.iidList M T).expect_const 0).symm
          _ ≤ _ := (FinDist.iidList M T).expect_le_expect fun _ _ => Nat.cast_nonneg _
      have hstep : ∀ t : AbortQueryDT n α, (FinDist.iidList M T).expect (fun ts =>
            (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
          (dtQueries t x : ℝ) + abortInd t x * qPrev := fun t => by
        dsimp only [abortInd]
        cases hte : t.eval x with
        | none =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
                (FinDist.iidList M T).expect (fun ts =>
                  (dtQueries t x : ℝ) + (dtQueries (retryAbortTree fb ts) x : ℝ)) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by
                rw [retryAbortTree_cons_dtQueries, hte]; push_cast; rfl
            rw [hrew, finDist_expect_add, (FinDist.iidList M T).expect_const]; simp [qPrev]
        | some _ =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
                (FinDist.iidList M T).expect (fun _ => (dtQueries t x : ℝ)) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by
                rw [retryAbortTree_cons_dtQueries, hte]; simp
            rw [hrew, (FinDist.iidList M T).expect_const]; simp
      have hrew_t : T.expect (fun t => (FinDist.iidList M T).expect fun ts =>
            (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
          T.expect (fun t => (dtQueries t x : ℝ)) + T.abortProb x * qPrev := by
        have hcon : T.expect (fun t => (FinDist.iidList M T).expect fun ts =>
              (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
            T.expect (fun t => (dtQueries t x : ℝ) + abortInd t x * qPrev) :=
          T.expect_congr fun et _ => hstep et.2
        rw [hcon, finDist_expect_add]; congr 1
        have hmul : T.expect (fun t => abortInd t x * qPrev) = qPrev * T.abortProb x := by
          dsimp only [AbortRandDT.abortProb]; rw [← T.expect_const_mul]
          exact T.expect_congr fun _ _ => mul_comm _ _
        rw [hmul, mul_comm]
      rw [hrew_t]
      have hTq_le : T.expect (fun t => (dtQueries t x : ℝ)) ≤ d := by
        rw [← T.expect_const (d : ℝ)]
        exact T.expect_le_expect fun e he => by
          exact_mod_cast Nat.le_trans (dtQueries_le_dtDepth e.2 x)
            (Nat.le_trans (T.dtDepth_le_depth e he) hdep)
      have h1 : T.abortProb x * qPrev ≤ δ * qPrev := mul_le_mul_of_nonneg_right (hab x) hqPrev_nn
      have h2 : δ * qPrev ≤ δ * ((d : ℝ) * (∑ r ∈ Finset.range M, δ ^ r) + δ ^ M * (dtQueries fb x : ℝ)) :=
        mul_le_mul_of_nonneg_left ih hδ0
      have hgeom : (d : ℝ) + δ * ((d : ℝ) * (∑ r ∈ Finset.range M, δ ^ r) +
            δ ^ M * (dtQueries fb x : ℝ)) =
          (d : ℝ) * (∑ r ∈ Finset.range (M + 1), δ ^ r) + δ ^ (M + 1) * (dtQueries fb x : ℝ) := by
        rw [Finset.sum_range_succ']
        have hsub : ∑ r ∈ Finset.range M, δ ^ (r + 1) = δ * ∑ r ∈ Finset.range M, δ ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']
        rw [hsub, pow_zero, pow_succ']; ring
      linarith

private theorem geom_sum_le_inv_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (M : Nat) :
    ∑ r ∈ Finset.range M, δ ^ r ≤ 1 / (1 - δ) := by
  have h1m : 0 < 1 - δ := by linarith
  have hsum : ∀ N : Nat, (∑ x ∈ Finset.range N, δ ^ x) * (1 - δ) = 1 - δ ^ N := fun N => by
    induction N with
    | zero => simp
    | succ k ihk => rw [Finset.sum_range_succ, add_mul, ihk]; ring
  rw [le_div_iff₀ h1m, hsum M]; linarith [pow_nonneg hδ0 M]

/-- **Proposition 14 (Part 2, `R̄_ε(f) ≤ (1 / (1 - δ)) · R_{δ, (1 - δ)ε}(f)`):**
Any aborting algorithm of worst-case depth `d`, abort probability `≤ δ < 1`, and error probability
`≤ (1 - δ) * ε` (`0 ≤ ε`) yields expected randomized query algorithms for `f` with error `≤ ε`
and expected cost at most `(d / (1 - δ)) + γ` for every `γ > 0`, as well as homogeneous cost
`2 * d / (1 - δ)` (exact `0` when `d = 0` via leaf renormalization). -/
theorem proposition14_abort_to_avg {n : Nat} {α : Type} {f : Assignment n → α} {δ ε : ℝ} {d : Nat}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε)
    (h : HasAbortRandDepth f δ ((1 - δ) * ε) d) :
    HasAvgRandDT f ε (2 * (d : ℝ) / (1 - δ)) ∧
    ∀ {γ : ℝ}, 0 < γ → HasAvgRandDT f ε ((d : ℝ) / (1 - δ) + γ) := by
  classical
  obtain ⟨T, hdep, hspec⟩ := h
  have h1m : 0 < 1 - δ := by linarith
  have hretry : ∀ {γ : ℝ}, 0 < γ → HasAvgRandDT f ε ((d : ℝ) / (1 - δ) + γ) := by
    intro γ hγ
    have hM_ex : ∃ M : Nat, δ ^ M * ((n : ℝ) + 1) < γ := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hγ hn1) hδ1
      exact ⟨M, (lt_div_iff₀ hn1).mp hM⟩
    obtain ⟨M, hM⟩ := hM_ex
    let fb := fullQueryDT f
    let T' : RandDT n α := (FinDist.iidList M T).map (retryAbortTree fb)
    refine ⟨T', fun x => ?_, fun x => ?_⟩
    · dsimp only [RandDT.fnErrProb, T']; rw [FinDist.expect_map]
      have hfb := fun z => (fullQueryDT_spec f).2 z
      have hres := retryAbortTree_eval_iidList T hδ0 hδ1 hε0 hspec fb hfb x M
      refine le_trans (FinDist.expect_le_expect _ fun e _ => ?_) hres
      by_cases hc : (retryAbortTree fb e.2).eval x = f x <;> simp [hc]
    · dsimp only [RandDT.avgQueries, GenRandDT.avgQueries, T']; rw [FinDist.expect_map]
      have hq := retryAbortTree_queries_iidList T hdep hδ0 hδ1 (fun z => (hspec z).1) fb x M
      have hfb_le : dtQueries fb x ≤ n := Nat.le_trans (dtQueries_le_dtDepth fb x) (fullQueryDT_spec f).1
      have hfb_r : (dtQueries fb x : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hfb_le
      have hpow_le : δ ^ M * (dtQueries fb x : ℝ) ≤ γ := le_trans
        (mul_le_mul_of_nonneg_left hfb_r (pow_nonneg hδ0 M)) (le_of_lt hM)
      have hgeom := mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub hδ0 hδ1 M) (Nat.cast_nonneg d)
      rw [mul_one_div] at hgeom
      linarith
  refine ⟨?_, hretry⟩
  by_cases hd0 : d = 0
  · subst hd0
    let x₀ : Assignment n := fun _ => false
    let pSucc : ℝ := T.expect fun t => 1 - abortInd t x₀
    have heq_p : pSucc = 1 - T.abortProb x₀ := by
      dsimp only [pSucc, AbortRandDT.abortProb]; rw [finDist_expect_sub, T.expect_const]
    have hp_ge : 1 - δ ≤ pSucc := by rw [heq_p]; linarith [(hspec x₀).1]
    have hp_pos : 0 < pSucc := lt_of_lt_of_le h1m hp_ge
    let T' : RandDT n α := nonAbortZeroTreeDist T x₀ pSucc hp_pos rfl
    refine ⟨T', fun x => ?_, fun x => ?_⟩
    · have herr_eq : T'.fnErrProb f x =
          (T.expect fun t => (t.eval x₀).elim 0 (fun v => if v = f x then (0 : ℝ) else 1)) / pSucc := by
        dsimp only [RandDT.fnErrProb, T', nonAbortZeroTreeDist, FinDist.expect]
        have haux : ∀ L : List (ℝ × AbortQueryDT n α),
            ((L.flatMap (nonAbortEntries x₀ pSucc)).map
                fun e => e.1 * if e.2.eval x = f x then (0 : ℝ) else 1).sum =
            (L.map fun e => e.1 * (e.2.eval x₀).elim 0 (fun v => if v = f x then (0 : ℝ) else 1)).sum /
              pSucc := fun L => by
          induction L with
          | nil => simp
          | cons a rest ih =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
              dsimp only [nonAbortEntries]
              cases a.2.eval x₀ with
              | none => simp
              | some v =>
                  simp only [Option.elim_some, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, add_zero]
                  have hev : (QueryDT.leaf v : QueryDT (Fin n) Bool α).eval x = v := rfl
                  rw [hev]
                  by_cases hv : v = f x
                  · simp [hv]
                  · simp [hv]; ring
        exact haux T.entries
      have hle_num : (T.expect fun t => (t.eval x₀).elim 0 (fun v => if v = f x then (0 : ℝ) else 1)) ≤
          T.errProb f x := by
        dsimp only [AbortRandDT.errProb]; refine T.expect_le_expect fun e he => ?_
        have hconst := dtDepth_zero_eval_const e.2 (Nat.eq_zero_of_le_zero
          (Nat.le_trans (T.dtDepth_le_depth e he) hdep)) x₀ x
        rw [hconst]; dsimp only [errInd]
        cases hx : e.2.eval x with
        | none => simp
        | some v => by_cases hv : v = f x <;> simp [hv]
      rw [herr_eq, div_le_iff₀ hp_pos, mul_comm ε pSucc]
      exact le_trans hle_num (le_trans (hspec x).2 (mul_le_mul_of_nonneg_right hp_ge hε0))
    · have havg0 : RandDT.avgQueries T' x = 0 := by
        dsimp only [RandDT.avgQueries, GenRandDT.avgQueries, FinDist.expect, T', nonAbortZeroTreeDist]
        have haux : ∀ L : List (ℝ × AbortQueryDT n α),
            ((L.flatMap (nonAbortEntries x₀ pSucc)).map
                fun e => e.1 * (dtQueries e.2 x : ℝ)).sum = 0 := fun L => by
          induction L with
          | nil => simp
          | cons a rest ih =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
              dsimp only [nonAbortEntries]
              cases h : a.2.eval x₀ <;> simp [dtQueries, genQueries]
        exact haux T.entries
      rw [havg0]; norm_num
  · have hpos_g : 0 < (d : ℝ) / (1 - δ) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)) h1m
    have hres := hretry hpos_g
    rwa [show (d : ℝ) / (1 - δ) + (d : ℝ) / (1 - δ) = 2 * (d : ℝ) / (1 - δ) by ring] at hres

/-! ## Section 3: Err+Abort Yao Minimax Principle (`Lemma 15`, `[BB19-F3]`) -/

/-- **Lemma 15 (Easy Direction, `max_μ D^μ_{δ/α, ε/β}(f) ≤ R_{δ,ε}(f)`):**
For any `α_w, β_w > 0` with `α_w + β_w ≤ 1`, and `δ, ε ≥ 0`, every worst-case err+abort algorithm
determinizes to an err+abort tree under every distribution `μ` with abort `≤ δ / α_w` and error
`≤ ε / β_w`. -/
theorem lemma15_minimax_easy {n : Nat} {α : Type} {f : Assignment n → α} {δ ε α_w β_w : ℝ} {d : Nat}
    (hα : 0 < α_w) (hβ : 0 < β_w) (hsum : α_w + β_w ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : HasAbortRandDepth f δ ε d) :
    ∀ μ : InputDist (Assignment n), HasAbortDistDepth f μ (δ / α_w) (ε / β_w) d := by
  classical
  obtain ⟨T, hdep, hspec⟩ := h
  intro μ
  let pA : AbortQueryDT n α → ℝ := fun t => dtDistAbort t μ
  let pE : AbortQueryDT n α → ℝ := fun t => dtDistErrAbort t f μ
  have hpA_nn : ∀ t, 0 ≤ pA t := fun t => inputDist_expect_nonneg μ (fun x => abortInd_nonneg t x)
  have hpE_nn : ∀ t, 0 ≤ pE t := fun t => inputDist_expect_nonneg μ (fun x => errInd_nonneg t f x)
  have hEA : T.expect pA ≤ δ := by
    dsimp only [pA, dtDistAbort]; rw [finDist_expect_swap_inputDist, ← inputDist_expect_const μ δ]
    exact inputDist_expect_le_expect μ fun x => (hspec x).1
  have hEE : T.expect pE ≤ ε := by
    dsimp only [pE, dtDistErrAbort]; rw [finDist_expect_swap_inputDist, ← inputDist_expect_const μ ε]
    exact inputDist_expect_le_expect μ fun x => (hspec x).2
  let indA : AbortQueryDT n α → ℝ := fun t => if δ / α_w < pA t then 1 else 0
  let indE : AbortQueryDT n α → ℝ := fun t => if ε / β_w < pE t then 1 else 0
  have hindA_lt : T.expect indA < α_w := markov_exceed_lt T pA hpA_nn hα hδ hEA
  have hindE_lt : T.expect indE < β_w := markov_exceed_lt T pE hpE_nn hβ hε hEE
  have hlt1 : T.expect (fun t => indA t + indE t) < 1 := by
    rw [finDist_expect_add]; linarith
  obtain ⟨e, he, _, hlt⟩ := exists_pos_weight_lt_of_expect_lt T hlt1
  have hA0 : ¬ (δ / α_w < pA e.2) := fun hgt => by
    have : (0 : ℝ) ≤ indE e.2 := by dsimp only [indE]; by_cases h : ε / β_w < pE e.2 <;> simp [h]
    simp only [indA, hgt, ↓reduceIte] at hlt; linarith
  have hE0 : ¬ (ε / β_w < pE e.2) := fun hgt => by
    have : (0 : ℝ) ≤ indA e.2 := by dsimp only [indA]; by_cases h : δ / α_w < pA e.2 <;> simp [h]
    simp only [indE, hgt, ↓reduceIte] at hlt; linarith
  exact ⟨e.2, Nat.le_trans (T.dtDepth_le_depth e he) hdep, le_of_not_gt hA0, le_of_not_gt hE0⟩

/-- **Lemma 15 (Hard Direction, `R_{δ,ε}(f) ≤ max_μ D^μ_{αδ, βε}(f)`, `[BB19-F3]`):**
For any `α_w, β_w > 0` with `α_w + β_w ≤ 1` and any `δ, ε ≥ 0`, if every input distribution `μ`
supports a depth-`d` err+abort tree with abort `≤ α_w * δ` and error `≤ β_w * ε`, then there exists
a depth-`d` randomized err+abort tree with worst-case abort `≤ δ` and worst-case error `≤ ε`.
Zero-parameter boundaries (`δ = 0` or `ε = 0`) are resolved via `InputDist.uniform` perturbation. -/
theorem lemma15_minimax_hard {n : Nat} {α : Type} {f : Assignment n → α} {δ ε α_w β_w : ℝ} {d : Nat}
    (hα : 0 < α_w) (hβ : 0 < β_w) (hsum : α_w + β_w ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : ∀ μ : InputDist (Assignment n), HasAbortDistDepth f μ (α_w * δ) (β_w * ε) d) :
    HasAbortRandDepth f δ ε d := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (Assignment n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hδ with rfl | hδpos <;> rcases eq_or_lt_of_le hε with rfl | hεpos
  · obtain ⟨t, htd, hta, hte⟩ := h (InputDist.uniform (Assignment n))
    have hno_ab : ∀ x, t.eval x ≠ none := fun x => by
      dsimp only [dtDistAbort] at hta
      have hz := inputDist_eq_zero_of_expect_le_zero (InputDist.uniform (Assignment n))
        (abortInd_nonneg t) (by simpa using hta) (x := x)
        (by dsimp [InputDist.uniform]; exact inv_pos.mpr hcard_pos)
      dsimp only [abortInd] at hz; by_contra hne; simp [hne] at hz
    have hno_er : ∀ x v, t.eval x = some v → v = f x := fun x v hv => by
      dsimp only [dtDistErrAbort] at hte
      have hz := inputDist_eq_zero_of_expect_le_zero (InputDist.uniform (Assignment n))
        (errInd_nonneg t f) (by simpa using hte) (x := x)
        (by dsimp [InputDist.uniform]; exact inv_pos.mpr hcard_pos)
      dsimp only [errInd] at hz; by_contra hne; simp [hv, hne] at hz
    refine ⟨FinDist.pure t, AbortRandDT.depth_le_of_all (FinDist.pure t) d (fun e he => by
      simp only [FinDist.pure, List.mem_singleton] at he; rw [he]; exact htd), fun x => ?_⟩
    simp only [AbortRandDT.abortProb, AbortRandDT.errProb, FinDist.expect_pure, abortInd, errInd]
    constructor
    · simp [hno_ab x]
    · by_cases hex : ∃ v, t.eval x = some v ∧ v ≠ f x
      · obtain ⟨v, hv, hne⟩ := hex; exact False.elim (hne (hno_er x v hv))
      · simp [hex]
  · let unif := InputDist.uniform (Assignment n)
    obtain ⟨t₀, htd₀, hta₀, _⟩ := h unif
    have hno_ab₀ : ∀ x, t₀.eval x ≠ none := fun x => by
      dsimp only [dtDistAbort] at hta₀
      have hz := inputDist_eq_zero_of_expect_le_zero unif (abortInd_nonneg t₀)
        (by simpa using hta₀) (x := x) (by dsimp [unif, InputDist.uniform]; exact inv_pos.mpr hcard_pos)
      dsimp only [abortInd] at hz; by_contra hne; simp [hne] at hz
    let Strat₀ := { t : AbortQueryDT n α // dtDepth t ≤ d ∧ ∀ x, t.eval x ≠ none }
    let _ : Nonempty Strat₀ := ⟨⟨t₀, htd₀, hno_ab₀⟩⟩
    let cost : Strat₀ → Assignment n → ℝ := fun σ x => errInd σ.1 f x
    have hfin : (Set.range cost).Finite := by
      let S : Set (Assignment n → ℝ) := Set.pi Set.univ fun _ => ({0, 1} : Set ℝ)
      refine (Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)).subset ?_
      rintro _ ⟨σ, rfl⟩ x _; dsimp only [cost, errInd]; split_ifs <;> simp
    have h1mb : 0 < 1 - β_w := by linarith
    have hdist : ∀ μ : InputDist (Assignment n), ∃ σ : Strat₀, μ.expect (fun x => cost σ x) ≤ ε := by
      intro μ
      let ν : InputDist (Assignment n) :=
        { prob := fun x => β_w * μ.prob x + (1 - β_w) * unif.prob x
          nonneg := fun x => add_nonneg (mul_nonneg (le_of_lt hβ) (μ.nonneg x))
            (mul_nonneg (le_of_lt h1mb) (unif.nonneg x))
          sum_one := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_one, unif.sum_one]; ring }
      obtain ⟨t, htd, hta, hte⟩ := h ν
      have hν_pos : ∀ x, 0 < ν.prob x := fun x => add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt hβ) (μ.nonneg x))
        (mul_pos h1mb (by dsimp [unif, InputDist.uniform]; exact inv_pos.mpr hcard_pos))
      have hno_ab : ∀ x, t.eval x ≠ none := fun x => by
        dsimp only [dtDistAbort] at hta
        have hz := inputDist_eq_zero_of_expect_le_zero ν (abortInd_nonneg t)
          (by simpa using hta) (x := x) (hν_pos x)
        dsimp only [abortInd] at hz; by_contra hne; simp [hne] at hz
      have hE_le : β_w * μ.expect (fun x => errInd t f x) ≤ β_w * ε := by
        have h1 : β_w * μ.expect (fun x => errInd t f x) ≤ ν.expect (fun x => errInd t f x) := by
          dsimp only [InputDist.expect, ν]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have h2 : 0 ≤ (1 - β_w) * unif.prob x * errInd t f x :=
            mul_nonneg (mul_nonneg (le_of_lt h1mb) (unif.nonneg x)) (errInd_nonneg t f x)
          nlinarith
        exact le_trans h1 hte
      exact ⟨⟨t, htd, hno_ab⟩, le_of_mul_le_mul_left hE_le hβ⟩
    obtain ⟨D, hD⟩ := (finite_yao_minimax cost hfin ε).mpr hdist
    let T' : AbortRandDT n α := D.map Subtype.val
    refine ⟨T', AbortRandDT.depth_le_of_all T' d fun e he => ?_, fun x => ⟨?_, ?_⟩⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact e₀.2.property.1
    · dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
      exact le_of_eq (D.expect_congr fun e _ => by
        dsimp only [abortInd]; simp [e.2.property.2 x])
    · dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map]; exact hD x
  · let unif := InputDist.uniform (Assignment n)
    obtain ⟨t₁, htd₁, _, hte₁⟩ := h unif
    have hno_er₁ : ∀ x v, t₁.eval x = some v → v = f x := fun x v hv => by
      dsimp only [dtDistErrAbort] at hte₁
      have hz := inputDist_eq_zero_of_expect_le_zero unif (errInd_nonneg t₁ f)
        (by simpa using hte₁) (x := x) (by dsimp [unif, InputDist.uniform]; exact inv_pos.mpr hcard_pos)
      dsimp only [errInd] at hz; by_contra hne; simp [hv, hne] at hz
    let Strat₁ := { t : AbortQueryDT n α // dtDepth t ≤ d ∧ ∀ x v, t.eval x = some v → v = f x }
    let _ : Nonempty Strat₁ := ⟨⟨t₁, htd₁, hno_er₁⟩⟩
    let cost : Strat₁ → Assignment n → ℝ := fun σ x => abortInd σ.1 x
    have hfin : (Set.range cost).Finite := by
      let S : Set (Assignment n → ℝ) := Set.pi Set.univ fun _ => ({0, 1} : Set ℝ)
      refine (Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)).subset ?_
      rintro _ ⟨σ, rfl⟩ x _; dsimp only [cost, abortInd]; split_ifs <;> simp
    have h1ma : 0 < 1 - α_w := by linarith
    have hdist : ∀ μ : InputDist (Assignment n), ∃ σ : Strat₁, μ.expect (fun x => cost σ x) ≤ δ := by
      intro μ
      let ν : InputDist (Assignment n) :=
        { prob := fun x => α_w * μ.prob x + (1 - α_w) * unif.prob x
          nonneg := fun x => add_nonneg (mul_nonneg (le_of_lt hα) (μ.nonneg x))
            (mul_nonneg (le_of_lt h1ma) (unif.nonneg x))
          sum_one := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_one, unif.sum_one]; ring }
      obtain ⟨t, htd, hta, hte⟩ := h ν
      have hν_pos : ∀ x, 0 < ν.prob x := fun x => add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt hα) (μ.nonneg x))
        (mul_pos h1ma (by dsimp [unif, InputDist.uniform]; exact inv_pos.mpr hcard_pos))
      have hno_er : ∀ x v, t.eval x = some v → v = f x := fun x v hv => by
        dsimp only [dtDistErrAbort] at hte
        have hz := inputDist_eq_zero_of_expect_le_zero ν (errInd_nonneg t f)
          (by simpa using hte) (x := x) (hν_pos x)
        dsimp only [errInd] at hz; by_contra hne; simp [hv, hne] at hz
      have hA_le : α_w * μ.expect (fun x => abortInd t x) ≤ α_w * δ := by
        have h1 : α_w * μ.expect (fun x => abortInd t x) ≤ ν.expect (fun x => abortInd t x) := by
          dsimp only [InputDist.expect, ν]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have h2 : 0 ≤ (1 - α_w) * unif.prob x * abortInd t x :=
            mul_nonneg (mul_nonneg (le_of_lt h1ma) (unif.nonneg x)) (abortInd_nonneg t x)
          nlinarith
        exact le_trans h1 hta
      exact ⟨⟨t, htd, hno_er⟩, le_of_mul_le_mul_left hA_le hα⟩
    obtain ⟨D, hD⟩ := (finite_yao_minimax cost hfin δ).mpr hdist
    let T' : AbortRandDT n α := D.map Subtype.val
    refine ⟨T', AbortRandDT.depth_le_of_all T' d fun e he => ?_, fun x => ⟨?_, ?_⟩⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact e₀.2.property.1
    · dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map]; exact hD x
    · dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
      exact le_of_eq (D.expect_congr fun e _ => by
        dsimp only [errInd]
        by_cases hex : ∃ v, e.2.1.eval x = some v ∧ v ≠ f x
        · obtain ⟨v, hv, hne⟩ := hex; exact False.elim (hne (e.2.property.2 x v hv))
        · simp [hex])
  · let Strat := { t : AbortQueryDT n α // dtDepth t ≤ d }
    let _ : Nonempty Strat := ⟨⟨.leaf none, Nat.zero_le d⟩⟩
    let cost : Strat → Assignment n → ℝ := fun σ x => ε * abortInd σ.1 x + δ * errInd σ.1 f x
    have hfin : (Set.range cost).Finite := by
      let S : Set (Assignment n → ℝ) := Set.pi Set.univ fun _ => ({0, ε, δ} : Set ℝ)
      refine (Set.Finite.pi fun _ => Set.toFinite ({0, ε, δ} : Set ℝ)).subset ?_
      rintro _ ⟨σ, rfl⟩ x _; dsimp only [cost, abortInd, errInd]
      cases ht : σ.1.eval x with
      | none => simp
      | some v => by_cases hv : v = f x <;> simp [hv]
    have hdist : ∀ μ : InputDist (Assignment n), ∃ σ : Strat, μ.expect (fun x => cost σ x) ≤ ε * δ := by
      intro μ; obtain ⟨t, htd, hta, hte⟩ := h μ
      refine ⟨⟨t, htd⟩, ?_⟩
      have hexp : μ.expect (fun x => cost ⟨t, htd⟩ x) =
          ε * dtDistAbort t μ + δ * dtDistErrAbort t f μ := by
        dsimp only [cost, dtDistAbort, dtDistErrAbort]
        rw [inputDist_expect_add, inputDist_expect_const_mul, inputDist_expect_const_mul]
      rw [hexp]
      have h1 : ε * dtDistAbort t μ ≤ ε * (α_w * δ) := mul_le_mul_of_nonneg_left hta (le_of_lt hεpos)
      have h2 : δ * dtDistErrAbort t f μ ≤ δ * (β_w * ε) := mul_le_mul_of_nonneg_left hte (le_of_lt hδpos)
      have h3 : (α_w + β_w) * (ε * δ) ≤ 1 * (ε * δ) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg (le_of_lt hεpos) (le_of_lt hδpos))
      linarith
    obtain ⟨D, hD⟩ := (finite_yao_minimax cost hfin (ε * δ)).mpr hdist
    let T' : AbortRandDT n α := D.map Subtype.val
    refine ⟨T', AbortRandDT.depth_le_of_all T' d fun e he => ?_, fun x => ?_⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact e₀.2.property
    · have hsum_x : ε * T'.abortProb x + δ * T'.errProb f x ≤ ε * δ := by
        dsimp only [AbortRandDT.abortProb, AbortRandDT.errProb, T']
        rw [FinDist.expect_map, FinDist.expect_map, ← D.expect_const_mul, ← D.expect_const_mul,
          ← finDist_expect_add]
        exact hD x
      have ha_nn : 0 ≤ T'.abortProb x := by
        dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
        exact D.expect_le_expect fun e _ => abortInd_nonneg e.2.1 x
      have he_nn : 0 ≤ T'.errProb f x := by
        dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
        exact D.expect_le_expect fun e _ => errInd_nonneg e.2.1 f x
      have ha_mul : ε * T'.abortProb x ≤ ε * δ := by nlinarith [mul_nonneg (le_of_lt hδpos) he_nn]
      have he_mul : δ * T'.errProb f x ≤ δ * ε := by nlinarith [mul_nonneg (le_of_lt hεpos) ha_nn]
      exact ⟨le_of_mul_le_mul_left ha_mul hεpos, le_of_mul_le_mul_left he_mul hδpos⟩

/-- Combined **Lemma 15 (Err+Abort Yao Minimax Equivalence, `[BB19-F3]`)**. -/
theorem lemma15_abort_yao_minimax {n : Nat} {α : Type} {f : Assignment n → α}
    {δ ε α_w β_w : ℝ} {d : Nat}
    (hα : 0 < α_w) (hβ : 0 < β_w) (hsum : α_w + β_w ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    (HasAbortRandDepth f δ ε d →
      ∀ μ : InputDist (Assignment n), HasAbortDistDepth f μ (δ / α_w) (ε / β_w) d) ∧
    ((∀ μ : InputDist (Assignment n), HasAbortDistDepth f μ (α_w * δ) (β_w * ε) d) →
      HasAbortRandDepth f δ ε d) :=
  ⟨lemma15_minimax_easy hα hβ hsum hδ hε, lemma15_minimax_hard hα hβ hsum hδ hε⟩

/-! ## Section 4: `Lemma 16` (`[BB19-LEM16-THM2-ERRATA]`) — Distributional Strong Direct Sum -/

/-- `k`-fold Cartesian power function `f^k : {0, 1}^{k * n} → α^k` indexed via `finProdFinEquiv`. -/
def vecFn {n : Nat} {α : Type} (f : Assignment n → α) (k : Nat) (z : Assignment (k * n)) : Fin k → α :=
  fun i => f fun j => z (finProdFinEquiv (i, j))

/-- Flatten `k` individual `n`-bit assignments into one `(k * n)`-bit assignment. -/
def flatVec {n k : Nat} (y : Fin k → Assignment n) : Assignment (k * n) :=
  fun p => y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Product input distribution `μ^k` on `Assignment (k * n)`. -/
noncomputable def flatVecDist {n : Nat} (μ : InputDist (Assignment n)) (k : Nat) :
    InputDist (Assignment (k * n)) :=
  finDistToInputDist ((finDistVec k (inputToFinDist μ)).map flatVec)

private theorem flatVec_update_eq {n k : Nat} (z : Fin k → Assignment n) (iStar : Fin k)
    (x : Assignment n) (p : Fin (k * n)) :
    let ij := finProdFinEquiv.symm p
    flatVec (Function.update z iStar x) p = if ij.1 = iStar then x ij.2 else z ij.1 ij.2 := by
  dsimp only [flatVec]; rw [Function.update_apply]; split_ifs <;> rfl

private theorem vecFn_flatVec {n k : Nat} {α : Type} (f : Assignment n → α)
    (y : Fin k → Assignment n) (i : Fin k) : vecFn f k (flatVec y) i = f (y i) := by
  dsimp only [vecFn, flatVec]; congr 1; funext j; simp

private theorem finDist_expect_swap {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β)
    (F : α → β → ℝ) :
    (D₁.expect fun a => D₂.expect fun b => F a b) =
      D₂.expect fun b => D₁.expect fun a => F a b := by
  dsimp only [FinDist.expect]
  have hmul : ∀ (c : ℝ) (L : List (ℝ × β)) (h : ℝ × β → ℝ),
      c * (L.map h).sum = (L.map fun b => c * h b).sum := fun c L h => by
    induction L with
    | nil => simp
    | cons x xs ihx => simp only [List.map_cons, List.sum_cons, mul_add, ihx]
  have hadd : ∀ (L : List (ℝ × β)) (h₁ h₂ : ℝ × β → ℝ),
      (L.map h₁).sum + (L.map h₂).sum = (L.map fun x => h₁ x + h₂ x).sum := fun L h₁ h₂ => by
    induction L with
    | nil => simp
    | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ← ihx]; ring
  induction D₁.entries with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      induction D₂.entries with
      | nil => simp
      | cons b rb ihr =>
          rw [List.map_cons, List.sum_cons, mul_zero, zero_add]
          exact ihr
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, hmul, hadd]
      congr 1; exact List.map_congr_left fun b _ => by ring

private theorem finDistPiAux_update_expect {γ δ : Type} [DecidableEq γ] [Fintype γ]
    (D : FinDist δ) (base : γ → δ) (g : (γ → δ) → ℝ) :
    ∀ (l : List γ), l.Nodup → ∀ iStar ∈ l,
      (PNP.BB19ResilientPtrSeparationCore.finDistPiAux l (fun _ => D) base).expect
        (fun y => D.expect fun x => g (Function.update y iStar x)) =
      (PNP.BB19ResilientPtrSeparationCore.finDistPiAux l (fun _ => D) base).expect g := by
  intro l hnd iStar hi
  induction l generalizing g with
  | nil => cases hi
  | cons c cs ih =>
      obtain ⟨hc_not, hcs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [PNP.BB19ResilientPtrSeparationCore.finDistPiAux]
      rw [FinDist.expect_map, FinDist.expect_prod, FinDist.expect_map, FinDist.expect_prod]
      dsimp only
      rcases List.mem_cons.mp hi with rfl | hmem
      · have hconst : ∀ a : δ,
            (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
              (fun b => D.expect fun x =>
                g (Function.update (fun z => if z = iStar then a else b z) iStar x)) =
            (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
              (fun b => D.expect fun x => g (fun z => if z = iStar then x else b z)) := fun a =>
          (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect_congr
            fun eb _ => D.expect_congr fun ex _ => by
              congr 1; funext z; by_cases hz : z = iStar <;> simp [hz]
        have hdrop :
            D.expect (fun a => (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
                fun b => D.expect fun x =>
                  g (Function.update (fun z => if z = iStar then a else b z) iStar x)) =
            D.expect (fun _ => (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
                fun b => D.expect fun x => g (fun z => if z = iStar then x else b z)) :=
          D.expect_congr fun ea _ => hconst ea.2
        rw [hdrop, D.expect_const]
        exact finDist_expect_swap
          (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base) D
          fun b a => g fun x => if x = iStar then a else b x
      · have hne : iStar ≠ c := fun h => hc_not (h ▸ hmem)
        have hswap : ∀ a : δ,
            (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
              (fun b => D.expect fun x => g (Function.update (fun z => if z = c then a else b z) iStar x)) =
            (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
              (fun b => g (fun z => if z = c then a else b z)) := fun a => by
          let ga : (γ → δ) → ℝ := fun b => g fun z => if z = c then a else b z
          have hrew : (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
                (fun b => D.expect fun x => g (Function.update (fun z => if z = c then a else b z) iStar x)) =
              (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect
                (fun b => D.expect fun x => ga (Function.update b iStar x)) :=
            (PNP.BB19ResilientPtrSeparationCore.finDistPiAux cs (fun _ => D) base).expect_congr
              fun eb _ => D.expect_congr fun ex _ => by
                dsimp only [ga]; congr 1; funext z
                by_cases hzc : z = c <;> by_cases hzi : z = iStar <;>
                  simp [hzc, hzi, hne, Ne.symm hne]
          rw [hrew]; exact ih ga hcs_nd hmem
        exact D.expect_congr fun ea _ => hswap ea.2

private theorem finDistVec_update_expect {n k : Nat} (D : FinDist (Assignment n))
    (iStar : Fin k) (g : (Fin k → Assignment n) → ℝ) :
    (finDistVec k D).expect (fun y => D.expect fun x => g (Function.update y iStar x)) =
      (finDistVec k D).expect g :=
  finDistPiAux_update_expect D (fun _ => default) g (Finset.univ : Finset (Fin k)).toList
    (Finset.nodup_toList _) iStar (Finset.mem_toList.mpr (Finset.mem_univ iStar))

/-- Number of queries made by `t : AbortQueryDT (k * n) (Fin k → α)` inside coordinate block `i`. -/
def coordQueries {n k : Nat} {α : Type} :
    AbortQueryDT (k * n) (Fin k → α) → Fin k → Assignment (k * n) → Nat
  | .leaf _, _, _ => 0
  | .branch p cont, i, z =>
      (if (finProdFinEquiv.symm p).1 = i then 1 else 0) + coordQueries (cont (z p)) i z

private theorem sum_coordQueries_eq_dtQueries {n k : Nat} {α : Type} :
    ∀ (t : AbortQueryDT (k * n) (Fin k → α)) (z : Assignment (k * n)),
      (∑ i : Fin k, coordQueries t i z) = dtQueries t z
  | .leaf _, _ => by simp [coordQueries, dtQueries, genQueries]
  | .branch p cont, z => by
      have ih := sum_coordQueries_eq_dtQueries (cont (z p)) z
      dsimp only [coordQueries, dtQueries, genQueries] at ih ⊢
      rw [Finset.sum_add_distrib, ih]
      have h1 : (∑ i : Fin k, if (finProdFinEquiv.symm p).1 = i then 1 else 0) = 1 := by
        simp [Finset.sum_ite_eq Finset.univ]
      omega

/-- Simulates an aborting joint decision tree `A` on `y^{(i* ← x)}` with query budget `rem`
on coordinate `i*`, fixing `y` on all other blocks `i ≠ i*` and checking strict prefix
`< i*` correctness at leaves (`[BB19-LEM16-THM2-ERRATA]`). -/
def simAbortTree {n k : Nat} {α : Type} [DecidableEq α] (f : Assignment n → α)
    (z₀ : Fin k → Assignment n) (iStar : Fin k) :
    Nat → AbortQueryDT (k * n) (Fin k → α) → AbortQueryDT n α
  | _, .leaf none => .leaf none
  | _, .leaf (some out) =>
      if ∀ j : Fin k, j.val < iStar.val → out j = f (z₀ j)
      then .leaf (some (out iStar))
      else .leaf none
  | rem, .branch p cont =>
      let ij := finProdFinEquiv.symm p
      if ij.1 = iStar then
        match rem with
        | 0 => .leaf none
        | rem' + 1 => .branch ij.2 fun b => simAbortTree f z₀ iStar rem' (cont b)
      else simAbortTree f z₀ iStar rem (cont (z₀ ij.1 ij.2))

private theorem simAbortTree_branch_hit {n k : Nat} {α : Type} [DecidableEq α]
    (f : Assignment n → α) (z₀ : Fin k → Assignment n) (iStar : Fin k)
    (p : Fin (k * n)) (cont : Bool → AbortQueryDT (k * n) (Fin k → α))
    (hp : (finProdFinEquiv.symm p).1 = iStar) :
    ∀ rem : Nat,
      simAbortTree f z₀ iStar rem (.branch p cont) =
        match rem with
        | 0 => .leaf none
        | rem' + 1 => .branch (finProdFinEquiv.symm p).2 fun b =>
            simAbortTree f z₀ iStar rem' (cont b)
  | 0 => by conv_lhs => (unfold simAbortTree; simp only [hp, ↓reduceIte])
  | _ + 1 => by conv_lhs => (unfold simAbortTree; simp only [hp, ↓reduceIte])

private theorem simAbortTree_branch_miss {n k : Nat} {α : Type} [DecidableEq α]
    (f : Assignment n → α) (z₀ : Fin k → Assignment n) (iStar : Fin k)
    (p : Fin (k * n)) (cont : Bool → AbortQueryDT (k * n) (Fin k → α))
    (hp : (finProdFinEquiv.symm p).1 ≠ iStar) (rem : Nat) :
    simAbortTree f z₀ iStar rem (.branch p cont) =
      simAbortTree f z₀ iStar rem
        (cont (z₀ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := by
  conv_lhs => (unfold simAbortTree; simp only [hp, ↓reduceIte])

private theorem simAbortTree_depth_le {n k : Nat} {α : Type} [DecidableEq α]
    (f : Assignment n → α) (z₀ : Fin k → Assignment n) (iStar : Fin k) :
    ∀ (t : AbortQueryDT (k * n) (Fin k → α)) (rem : Nat),
      dtDepth (simAbortTree f z₀ iStar rem t) ≤ rem
  | .leaf none, rem => Nat.zero_le rem
  | .leaf (some out), rem => by
      dsimp only [simAbortTree]; split_ifs <;> exact Nat.zero_le rem
  | .branch p cont, rem => by
      by_cases h : (finProdFinEquiv.symm p).1 = iStar
      · rw [simAbortTree_branch_hit f z₀ iStar p cont h rem]
        cases rem with
        | zero => exact Nat.le_refl 0
        | succ rem' =>
            dsimp only [dtDepth]
            have h0 := simAbortTree_depth_le f z₀ iStar (cont false) rem'
            have h1 := simAbortTree_depth_le f z₀ iStar (cont true) rem'
            omega
      · rw [simAbortTree_branch_miss f z₀ iStar p cont h rem]
        exact simAbortTree_depth_le f z₀ iStar _ rem

private theorem simAbortTree_eval_within_budget {n k : Nat} {α : Type} [DecidableEq α]
    (f : Assignment n → α) (z₀ : Fin k → Assignment n) (iStar : Fin k) (x : Assignment n) :
    ∀ (t : AbortQueryDT (k * n) (Fin k → α)) (rem : Nat),
      let zx := flatVec (Function.update z₀ iStar x)
      (coordQueries t iStar zx ≤ rem →
        (simAbortTree f z₀ iStar rem t).eval x =
          match t.eval zx with
          | none => none
          | some out => if ∀ j : Fin k, j.val < iStar.val → out j = f (z₀ j)
              then some (out iStar) else none) ∧
      (rem < coordQueries t iStar zx →
        (simAbortTree f z₀ iStar rem t).eval x = none)
  | .leaf none, rem => ⟨fun _ => rfl, fun h => by simp [coordQueries] at h⟩
  | .leaf (some out), rem => ⟨fun _ => by
      dsimp only [simAbortTree, QueryDT.eval]; split_ifs <;> rfl,
      fun h => by simp [coordQueries] at h⟩
  | .branch p cont, rem => by
      have hzx : flatVec (Function.update z₀ iStar x) p = if (finProdFinEquiv.symm p).1 = iStar then
          x (finProdFinEquiv.symm p).2 else z₀ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 :=
        flatVec_update_eq z₀ iStar x p
      dsimp only [coordQueries, QueryDT.eval]
      by_cases hpi : (finProdFinEquiv.symm p).1 = iStar
      · rw [simAbortTree_branch_hit f z₀ iStar p cont hpi rem]
        simp only [hpi, ↓reduceIte] at hzx ⊢
        cases rem with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ rem' =>
            dsimp only [QueryDT.eval]
            have ih := simAbortTree_eval_within_budget f z₀ iStar x
              (cont (flatVec (Function.update z₀ iStar x) p)) rem'
            dsimp only at ih
            rw [hzx] at ih ⊢
            exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩
      · rw [simAbortTree_branch_miss f z₀ iStar p cont hpi rem]
        simp only [hpi, ↓reduceIte] at hzx ⊢
        have ih := simAbortTree_eval_within_budget f z₀ iStar x
          (cont (flatVec (Function.update z₀ iStar x) p)) rem
        dsimp only at ih
        rw [hzx] at ih ⊢
        exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩

private theorem bad_three_third_card {k : Nat} (hk : 1 ≤ k) (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i)
    {S : ℝ} (hS : 0 ≤ S) (hsum : ∑ i : Fin k, s i ≤ S) :
    (Finset.univ.filter fun i : Fin k => (3 * S / (k : ℝ)) < s i).card * 3 ≤ k := by
  let B := Finset.univ.filter fun i : Fin k => (3 * S / (k : ℝ)) < s i
  by_contra hlt
  have hgt : k < B.card * 3 := Nat.lt_of_not_ge hlt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · have hb : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hb
    have hgt0 := (Finset.mem_filter.mp hi₀).2
    have hi_le : s i₀ ≤ ∑ i : Fin k, s i := Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ i₀)
    simp only [mul_zero, zero_div] at hgt0; linarith
  · have hsumB : (B.card : ℝ) * (3 * S / (k : ℝ)) < ∑ i ∈ B, s i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
        fun i hi => (Finset.mem_filter.mp hi).2
    have hleS : ∑ i ∈ B, s i ≤ S := le_trans (Finset.sum_le_univ_sum_of_nonneg hs) hsum
    have h1 : ((B.card * 3 : Nat) : ℝ) / (k : ℝ) * S < 1 * S := by
      push_cast; linarith [show (B.card : ℝ) * (3 * S / (k : ℝ)) =
        ((B.card : ℝ) * 3) / (k : ℝ) * S by ring]
    have h2 : ((B.card * 3 : Nat) : ℝ) / (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (le_of_lt hSpos)
    have h3 : ((B.card * 3 : Nat) : ℝ) < (k : ℝ) := (div_lt_one hk_pos).mp h2
    have h4 : B.card * 3 < k := by exact_mod_cast h3
    omega

/-- **Lemma 16 (Distributional Strong Direct Sum, `[BB19-LEM16-THM2-ERRATA]`):**
For every `n : Nat`, `k ≥ 2`, `f : Assignment n → α`, `μ : InputDist (Assignment n)`,
`δ', ε' ≥ 0`, and `q : Nat`:
`HasAbortDistDepth (vecFn f k) (flatVecDist μ k) δ' ε' q` implies
`HasAbortDistDepth f μ (1/20 + 6 * δ' + 2 * ε') (72 * ε' / k) ⌊360 * q / k⌋`. -/
theorem lemma16_distributional_direct_sum {n k : Nat} {α : Type} (hk : 2 ≤ k)
    (f : Assignment n → α) (μ : InputDist (Assignment n)) {δ' ε' : ℝ} {q : Nat}
    (_hδ' : 0 ≤ δ') (_hε' : 0 ≤ ε')
    (h : HasAbortDistDepth (vecFn f k) (flatVecDist μ k) δ' ε' q) :
    HasAbortDistDepth f μ (1 / 20 + 6 * δ' + 2 * ε') (72 * ε' / (k : ℝ))
      (Nat.floor ((360 * (q : ℝ)) / (k : ℝ))) := by
  classical
  let _ := Classical.decEq α
  obtain ⟨A, hdep, hAab, hAer⟩ := h
  let Dμ := inputToFinDist μ
  let Dk := finDistVec k Dμ
  have hDk_eq : ∀ g : Assignment (k * n) → ℝ,
      Dk.expect (fun y => g (flatVec y)) = (flatVecDist μ k).expect g := fun g => by
    dsimp only [flatVecDist, Dk]; rw [finDistToInputDist_expect, FinDist.expect_map]
  let failAt : Fin k → (Fin k → Assignment n) → Bool := fun i y =>
    decide (∃ out, A.eval (flatVec y) = some out ∧
      (∀ j : Fin k, j.val < i.val → out j = f (y j)) ∧ out i ≠ f (y i))
  let prefixWrong : Fin k → (Fin k → Assignment n) → Bool := fun i y =>
    decide (∃ out, A.eval (flatVec y) = some out ∧ ∃ j : Fin k, j.val < i.val ∧ out j ≠ f (y j))
  let globalErr : (Fin k → Assignment n) → Bool := fun y =>
    decide (∃ out, A.eval (flatVec y) = some out ∧ out ≠ vecFn f k (flatVec y))
  have hGlob_le : Dk.prob globalErr ≤ ε' := by
    have hrew : Dk.prob globalErr = dtDistErrAbort A (vecFn f k) (flatVecDist μ k) := by
      dsimp only [dtDistErrAbort]; rw [← hDk_eq]; dsimp only [FinDist.prob, errInd]
      exact Dk.expect_congr fun ey _ => by
        by_cases hg : ∃ out, A.eval (flatVec ey.2) = some out ∧ out ≠ vecFn f k (flatVec ey.2) <;>
          simp [globalErr, hg]
    rw [hrew]; exact hAer
  have hAb_le : Dk.expect (fun y => abortInd A (flatVec y)) ≤ δ' := by
    rw [hDk_eq]; exact hAab
  have hSumFail_le : ∑ i : Fin k, Dk.prob (failAt i) ≤ ε' := by
    have hpt : ∀ y : Fin k → Assignment n,
        (∑ i : Fin k, if failAt i y then (1 : ℝ) else 0) ≤ if globalErr y then 1 else 0 := fun y => by
      by_cases hex : ∃ i : Fin k, failAt i y = true
      · obtain ⟨i₀, hi₀⟩ := hex
        have huniq : ∀ i : Fin k, failAt i y = true → i = i₀ := fun i hi => by
          by_contra hne
          simp only [failAt, decide_eq_true_eq] at hi hi₀
          obtain ⟨out₁, hv₁, hpre₁, hne₁⟩ := hi
          obtain ⟨out₂, hv₂, hpre₂, hne₂⟩ := hi₀
          rw [hv₁] at hv₂; cases Option.some.inj hv₂
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact hne₁ (hpre₂ i hlt)
          · exact hne₂ (hpre₁ i₀ hlt)
        have hsum_eq : (∑ i : Fin k, if failAt i y then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i₀ (fun i _ hne => by
            have hf : failAt i y = false := by cases hf1 : failAt i y; rfl; exact False.elim (hne (huniq i hf1))
            simp [hf]) (fun h => False.elim (h (Finset.mem_univ _)))]
          simp [hi₀]
        simp only [failAt, decide_eq_true_eq] at hi₀
        obtain ⟨out₀, hv₀, _, hne₀⟩ := hi₀
        have hg_true : globalErr y = true := decide_eq_true ⟨out₀, hv₀, fun heq => by
          have h1 := congrFun heq i₀; rw [vecFn_flatVec] at h1; exact hne₀ h1⟩
        simp [hsum_eq, hg_true]
      · push Not at hex
        have h0 : ∀ i : Fin k, failAt i y = false := fun i => Bool.eq_false_iff.mpr (hex i)
        simp [h0]; split_ifs <;> norm_num
    have hexp : ∑ i : Fin k, Dk.prob (failAt i) ≤ Dk.prob globalErr := by
      dsimp only [FinDist.prob]; rw [← Dk.expect_finset_sum]
      exact Dk.expect_le_expect fun ey _ => hpt ey.2
    exact le_trans hexp hGlob_le
  have hSumQ_le : ∑ i : Fin k, Dk.expect (fun y => (coordQueries A i (flatVec y) : ℝ)) ≤ (q : ℝ) := by
    rw [← Dk.expect_finset_sum]
    rw [← Dk.expect_const (q : ℝ)]
    refine Dk.expect_le_expect fun ey _ => ?_
    have hsum_nat : (∑ i : Fin k, (coordQueries A i (flatVec ey.2) : ℝ)) =
        ((dtQueries A (flatVec ey.2) : Nat) : ℝ) := by
      rw [← Nat.cast_sum, sum_coordQueries_eq_dtQueries]
    rw [hsum_nat]
    exact_mod_cast Nat.le_trans (dtQueries_le_dtDepth A (flatVec ey.2)) hdep
  have hk1 : 1 ≤ k := by omega
  let BadFail := Finset.univ.filter fun i : Fin k => (3 * ε' / (k : ℝ)) < Dk.prob (failAt i)
  let BadQ := Finset.univ.filter fun i : Fin k => (3 * (q : ℝ) / (k : ℝ)) <
    Dk.expect fun y => (coordQueries A i (flatVec y) : ℝ)
  have hBadFail : BadFail.card * 3 ≤ k := bad_three_third_card hk1 (fun i => Dk.prob (failAt i))
    (fun i => (Dk.prob_bounds (failAt i)).1) _hε' hSumFail_le
  have hBadQ : BadQ.card * 3 ≤ k := bad_three_third_card hk1
    (fun i => Dk.expect fun y => (coordQueries A i (flatVec y) : ℝ))
    (fun i => by rw [← Dk.expect_const 0]; exact Dk.expect_le_expect fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg q) hSumQ_le
  have hgood_ne : (Finset.univ \ (BadFail ∪ BadQ)).Nonempty := by
    rw [← Finset.card_pos]
    have hcard_u : (BadFail ∪ BadQ).card ≤ BadFail.card + BadQ.card := Finset.card_union_le _ _
    have hsub : (BadFail ∪ BadQ).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_fin]; omega
    have := Finset.card_sdiff_add_card_inter Finset.univ (BadFail ∪ BadQ)
    have hinter : (Finset.univ ∩ (BadFail ∪ BadQ)).card ≤ (BadFail ∪ BadQ).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_fin] at this; omega
  obtain ⟨iStar, hiStar⟩ := hgood_ne
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hiStar
  have hi_fail : Dk.prob (failAt iStar) ≤ 3 * ε' / (k : ℝ) := by
    by_contra hgt; rw [not_le] at hgt; exact hiStar.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hi_q : Dk.expect (fun y => (coordQueries A iStar (flatVec y) : ℝ)) ≤ 3 * (q : ℝ) / (k : ℝ) := by
    by_contra hgt; rw [not_le] at hgt; exact hiStar.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hi_pre : Dk.prob (prefixWrong iStar) ≤ ε' := by
    refine le_trans (Dk.expect_le_expect fun ey _ => ?_) hGlob_le
    by_cases hp : prefixWrong iStar ey.2 = true
    · obtain ⟨out, hv, j, _, hne⟩ := (decide_eq_true_eq.mp hp)
      have hg : globalErr ey.2 = true := decide_eq_true ⟨out, hv, fun heq => by
        have h1 := congrFun heq j; rw [vecFn_flatVec] at h1; exact hne h1⟩
      simp [hp, hg]
    · simp [hp]; split_ifs <;> norm_num
  -- Apply `finDistVec_update_expect` to average over `z₀ ~ Dk` and `x ~ Dμ`.
  let X₁ : (Fin k → Assignment n) → ℝ := fun z => Dμ.expect fun x =>
    abortInd A (flatVec (Function.update z iStar x))
  let X₂ : (Fin k → Assignment n) → ℝ := fun z => Dμ.prob fun x =>
    prefixWrong iStar (Function.update z iStar x)
  let X₃ : (Fin k → Assignment n) → ℝ := fun z => Dμ.prob fun x =>
    failAt iStar (Function.update z iStar x)
  let X₄ : (Fin k → Assignment n) → ℝ := fun z => Dμ.expect fun x =>
    (coordQueries A iStar (flatVec (Function.update z iStar x)) : ℝ)
  have hX₁_nn : ∀ z, 0 ≤ X₁ z := fun z =>
    calc (0 : ℝ) = Dμ.expect (fun _ => 0) := (Dμ.expect_const 0).symm
      _ ≤ _ := Dμ.expect_le_expect fun _ _ => abortInd_nonneg A _
  have hX₂_nn : ∀ z, 0 ≤ X₂ z := fun z => (Dμ.prob_bounds _).1
  have hX₃_nn : ∀ z, 0 ≤ X₃ z := fun z => (Dμ.prob_bounds _).1
  have hX₄_nn : ∀ z, 0 ≤ X₄ z := fun z =>
    calc (0 : ℝ) = Dμ.expect (fun _ => 0) := (Dμ.expect_const 0).symm
      _ ≤ _ := Dμ.expect_le_expect fun _ _ => Nat.cast_nonneg _
  have hEX₁ : Dk.expect X₁ ≤ δ' := by
    dsimp only [X₁, Dk]
    exact le_trans (le_of_eq (finDistVec_update_expect Dμ iStar (fun w => abortInd A (flatVec w)))) hAb_le
  have hEX₂ : Dk.expect X₂ ≤ ε' := by
    dsimp only [X₂, FinDist.prob, Dk]
    exact le_trans (le_of_eq (finDistVec_update_expect Dμ iStar (fun w =>
      if prefixWrong iStar w = true then (1 : ℝ) else 0))) hi_pre
  have hEX₃ : Dk.expect X₃ ≤ 3 * ε' / (k : ℝ) := by
    dsimp only [X₃, FinDist.prob, Dk]
    exact le_trans (le_of_eq (finDistVec_update_expect Dμ iStar (fun w =>
      if failAt iStar w = true then (1 : ℝ) else 0))) hi_fail
  have hEX₄ : Dk.expect X₄ ≤ 3 * (q : ℝ) / (k : ℝ) := by
    dsimp only [X₄, Dk]
    exact le_trans (le_of_eq (finDistVec_update_expect Dμ iStar (fun w =>
      (coordQueries A iStar (flatVec w) : ℝ)))) hi_q
  let t₁ : (Fin k → Assignment n) → ℝ := fun z =>
    if δ' = 0 then (if 0 < X₁ z then 1 else 0) else X₁ z / (6 * δ')
  let t₂ : (Fin k → Assignment n) → ℝ := fun z =>
    if ε' = 0 then (if 0 < X₂ z then 1 else 0) else X₂ z / (2 * ε')
  let t₃ : (Fin k → Assignment n) → ℝ := fun z =>
    if ε' = 0 then (if 0 < X₃ z then 1 else 0) else X₃ z / (72 * ε' / (k : ℝ))
  let t₄ : (Fin k → Assignment n) → ℝ := fun z =>
    if q = 0 then (if 0 < X₄ z then 1 else 0) else X₄ z / (18 * (q : ℝ) / (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDk_zero : (Dk.entries.map fun e => e.1 * (0 : ℝ)).sum = 0 := by simp
  have ht₁_le : Dk.expect t₁ ≤ 1 / 6 := by
    rcases eq_or_lt_of_le _hδ' with hdz | hdpos
    · have hle0 : Dk.expect t₁ ≤ 0 := calc
          Dk.expect t₁ = (Dk.entries.map fun e => e.1 * t₁ e.2).sum := rfl
          _ ≤ (Dk.entries.map fun e => e.1 * (0 : ℝ)).sum :=
              list_sum_le_of_le Dk.entries t₁ (fun _ => 0) Dk.nonneg fun e he hw => by
                have hz := finDist_eq_zero_of_expect_le_zero Dk hX₁_nn (hdz ▸ hEX₁) he hw
                simp [t₁, hdz, hz]
          _ = 0 := hDk_zero
      linarith
    · have hrew : Dk.expect t₁ = (6 * δ')⁻¹ * Dk.expect X₁ := by
        rw [← Dk.expect_const_mul]; exact Dk.expect_congr fun e _ => by
          simp [t₁, ne_of_gt hdpos, div_eq_inv_mul]
      rw [hrew]; calc (6 * δ')⁻¹ * Dk.expect X₁ ≤ (6 * δ')⁻¹ * δ' :=
          mul_le_mul_of_nonneg_left hEX₁ (by positivity)
        _ = 1 / 6 := by field_simp
  have ht₂_le : Dk.expect t₂ ≤ 1 / 2 := by
    rcases eq_or_lt_of_le _hε' with hez | hepos
    · have hle0 : Dk.expect t₂ ≤ 0 := calc
          Dk.expect t₂ = (Dk.entries.map fun e => e.1 * t₂ e.2).sum := rfl
          _ ≤ (Dk.entries.map fun e => e.1 * (0 : ℝ)).sum :=
              list_sum_le_of_le Dk.entries t₂ (fun _ => 0) Dk.nonneg fun e he hw => by
                have hz := finDist_eq_zero_of_expect_le_zero Dk hX₂_nn (hez ▸ hEX₂) he hw
                simp [t₂, hez, hz]
          _ = 0 := hDk_zero
      linarith
    · have hrew : Dk.expect t₂ = (2 * ε')⁻¹ * Dk.expect X₂ := by
        rw [← Dk.expect_const_mul]; exact Dk.expect_congr fun e _ => by
          simp [t₂, ne_of_gt hepos, div_eq_inv_mul]
      rw [hrew]; calc (2 * ε')⁻¹ * Dk.expect X₂ ≤ (2 * ε')⁻¹ * ε' :=
          mul_le_mul_of_nonneg_left hEX₂ (by positivity)
        _ = 1 / 2 := by field_simp
  have ht₃_le : Dk.expect t₃ ≤ 1 / 24 := by
    rcases eq_or_lt_of_le _hε' with rfl | hepos
    · have hle0 : Dk.expect t₃ ≤ 0 := calc
          Dk.expect t₃ = (Dk.entries.map fun e => e.1 * t₃ e.2).sum := rfl
          _ ≤ (Dk.entries.map fun e => e.1 * (0 : ℝ)).sum :=
              list_sum_le_of_le Dk.entries t₃ (fun _ => 0) Dk.nonneg fun e he hw => by
                have hle0' : Dk.expect X₃ ≤ 0 := by simpa using hEX₃
                have hz := finDist_eq_zero_of_expect_le_zero Dk hX₃_nn hle0' he hw
                simp [t₃, hz]
          _ = 0 := hDk_zero
      linarith
    · have hrew : Dk.expect t₃ = (72 * ε' / (k : ℝ))⁻¹ * Dk.expect X₃ := by
        rw [← Dk.expect_const_mul]; exact Dk.expect_congr fun e _ => by
          simp [t₃, ne_of_gt hepos, div_eq_inv_mul]
      rw [hrew]; calc (72 * ε' / (k : ℝ))⁻¹ * Dk.expect X₃
          ≤ (72 * ε' / (k : ℝ))⁻¹ * (3 * ε' / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hEX₃ (by positivity)
        _ = 1 / 24 := by field_simp; ring
  have ht₄_le : Dk.expect t₄ ≤ 1 / 6 := by
    by_cases hqz : q = 0
    · have hle0 : Dk.expect t₄ ≤ 0 := calc
          Dk.expect t₄ = (Dk.entries.map fun e => e.1 * t₄ e.2).sum := rfl
          _ ≤ (Dk.entries.map fun e => e.1 * (0 : ℝ)).sum :=
              list_sum_le_of_le Dk.entries t₄ (fun _ => 0) Dk.nonneg fun e he hw => by
                have hEX₄0 : Dk.expect X₄ ≤ 0 := by simpa [hqz] using hEX₄
                have hz := finDist_eq_zero_of_expect_le_zero Dk hX₄_nn hEX₄0 he hw
                simp [t₄, hqz, hz]
          _ = 0 := hDk_zero
      linarith
    · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hqz)
      have hrew : Dk.expect t₄ = (18 * (q : ℝ) / (k : ℝ))⁻¹ * Dk.expect X₄ := by
        rw [← Dk.expect_const_mul]; exact Dk.expect_congr fun e _ => by
          simp [t₄, hqz, div_eq_inv_mul]
      rw [hrew]; calc (18 * (q : ℝ) / (k : ℝ))⁻¹ * Dk.expect X₄
          ≤ (18 * (q : ℝ) / (k : ℝ))⁻¹ * (3 * (q : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hEX₄ (by positivity)
        _ = 1 / 6 := by field_simp; ring
  have hsum_lt : Dk.expect (fun z => t₁ z + t₂ z + t₃ z + t₄ z) < 1 := by
    rw [finDist_expect_add, finDist_expect_add, finDist_expect_add]; linarith
  obtain ⟨⟨_, z₀⟩, _, _, hz₀_lt⟩ := exists_pos_weight_lt_of_expect_lt Dk hsum_lt
  have ht_nn : 0 ≤ t₁ z₀ ∧ 0 ≤ t₂ z₀ ∧ 0 ≤ t₃ z₀ ∧ 0 ≤ t₄ z₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [t₁]; split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (hX₁_nn z₀) (by linarith)
    · dsimp only [t₂]; split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (hX₂_nn z₀) (by linarith)
    · dsimp only [t₃]; split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (hX₃_nn z₀) (div_nonneg (by linarith) (le_of_lt hk_pos))
    · dsimp only [t₄]; split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (hX₄_nn z₀)
          (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) (le_of_lt hk_pos))
  have hX₁_z₀ : X₁ z₀ ≤ 6 * δ' := by
    rcases eq_or_lt_of_le _hδ' with rfl | hdpos
    · have hlt1 : t₁ z₀ < 1 := by linarith
      dsimp only [t₁] at hlt1; simp only [↓reduceIte] at hlt1
      have : ¬ (0 < X₁ z₀) := fun hgt => by simp [hgt] at hlt1
      linarith [hX₁_nn z₀]
    · have hlt1 : t₁ z₀ < 1 := by linarith
      dsimp only [t₁] at hlt1; simp only [ne_of_gt hdpos, ↓reduceIte] at hlt1
      exact le_of_lt ((div_lt_one (by positivity)).mp hlt1)
  have hX₂_z₀ : X₂ z₀ ≤ 2 * ε' := by
    rcases eq_or_lt_of_le _hε' with rfl | hepos
    · have hlt1 : t₂ z₀ < 1 := by linarith
      dsimp only [t₂] at hlt1; simp only [↓reduceIte] at hlt1
      have : ¬ (0 < X₂ z₀) := fun hgt => by simp [hgt] at hlt1
      linarith [hX₂_nn z₀]
    · have hlt1 : t₂ z₀ < 1 := by linarith
      dsimp only [t₂] at hlt1; simp only [ne_of_gt hepos, ↓reduceIte] at hlt1
      exact le_of_lt ((div_lt_one (by positivity)).mp hlt1)
  have hX₃_z₀ : X₃ z₀ ≤ 72 * ε' / (k : ℝ) := by
    rcases eq_or_lt_of_le _hε' with rfl | hepos
    · have hlt1 : t₃ z₀ < 1 := by linarith
      dsimp only [t₃] at hlt1; simp only [↓reduceIte] at hlt1
      have : ¬ (0 < X₃ z₀) := fun hgt => by simp [hgt] at hlt1
      simpa using le_antisymm (le_of_not_gt this) (hX₃_nn z₀) |> le_of_eq
    · have hlt1 : t₃ z₀ < 1 := by linarith
      dsimp only [t₃] at hlt1; simp only [ne_of_gt hepos, ↓reduceIte] at hlt1
      exact le_of_lt ((div_lt_one (by positivity)).mp hlt1)
  have hX₄_z₀ : X₄ z₀ ≤ 18 * (q : ℝ) / (k : ℝ) := by
    by_cases hqz : q = 0
    · have hlt1 : t₄ z₀ < 1 := by linarith
      dsimp only [t₄] at hlt1; simp only [hqz, ↓reduceIte] at hlt1
      have : ¬ (0 < X₄ z₀) := fun hgt => by simp [hgt] at hlt1
      simpa [hqz] using le_antisymm (le_of_not_gt this) (hX₄_nn z₀) |> le_of_eq
    · have hlt1 : t₄ z₀ < 1 := by linarith
      dsimp only [t₄] at hlt1; simp only [hqz, ↓reduceIte] at hlt1
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hqz)
      exact le_of_lt ((div_lt_one (by positivity)).mp hlt1)
  let B := Nat.floor ((360 * (q : ℝ)) / (k : ℝ))
  let A₀ := simAbortTree f z₀ iStar B A
  refine ⟨A₀, simAbortTree_depth_le f z₀ iStar A B, ?_, ?_⟩
  · dsimp only [dtDistAbort]; rw [← inputToFinDist_expect]
    have hpt_ab : ∀ x : Assignment n, abortInd A₀ x ≤
        abortInd A (flatVec (Function.update z₀ iStar x)) +
        (if prefixWrong iStar (Function.update z₀ iStar x) then (1 : ℝ) else 0) +
        (if B + 1 ≤ coordQueries A iStar (flatVec (Function.update z₀ iStar x)) then (1 : ℝ) else 0) :=
      fun x => by
        dsimp only [abortInd, A₀]
        have hspec := simAbortTree_eval_within_budget f z₀ iStar x A B
        by_cases hle : coordQueries A iStar (flatVec (Function.update z₀ iStar x)) ≤ B
        · rw [hspec.1 hle]
          cases hAx : A.eval (flatVec (Function.update z₀ iStar x)) with
          | none =>
              simp only [↓reduceIte]
              split_ifs <;> norm_num
          | some out =>
              dsimp only
              by_cases hpre : ∀ j : Fin k, j.val < iStar.val → out j = f (z₀ j)
              · simp only [eq_true hpre, ↓reduceIte, reduceCtorEq]
                split_ifs <;> norm_num
              · simp only [eq_false hpre, ↓reduceIte, reduceCtorEq]
                push Not at hpre; obtain ⟨j₀, hj₀, hne⟩ := hpre
                have hne_upd : (Function.update z₀ iStar x) j₀ = z₀ j₀ :=
                  Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt hj₀)) x z₀
                have hpw : prefixWrong iStar (Function.update z₀ iStar x) = true :=
                  decide_eq_true ⟨out, hAx, j₀, hj₀, by rw [hne_upd]; exact hne⟩
                rw [hpw]; simp only [↓reduceIte]
                split_ifs <;> norm_num
        · have hgt : B < coordQueries A iStar (flatVec (Function.update z₀ iStar x)) :=
            Nat.lt_of_not_ge hle
          rw [hspec.2 hgt]; simp only [↓reduceIte]
          have hge : B + 1 ≤ coordQueries A iStar (flatVec (Function.update z₀ iStar x)) := by omega
          simp only [eq_true hge, ↓reduceIte]
          split_ifs <;> norm_num
    have htrunc : Dμ.expect (fun x =>
          if B + 1 ≤ coordQueries A iStar (flatVec (Function.update z₀ iStar x))
          then (1 : ℝ) else 0) ≤ 1 / 20 := by
      have hB_pos : (0 : ℝ) < ((B + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
      have hlt_fl : (360 * (q : ℝ)) / (k : ℝ) < ((B + 1 : Nat) : ℝ) := by
        simpa [B, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((360 * (q : ℝ)) / (k : ℝ))
      have hmk : ((B + 1 : Nat) : ℝ) * Dμ.expect (fun x =>
            if B + 1 ≤ coordQueries A iStar (flatVec (Function.update z₀ iStar x))
            then (1 : ℝ) else 0) ≤ X₄ z₀ := by
        rw [← Dμ.expect_const_mul]; refine Dμ.expect_le_expect fun ex _ => ?_
        split_ifs with hge
        · simp only [mul_one]; exact_mod_cast hge
        · simp only [mul_zero]; exact Nat.cast_nonneg _
      have h1 : ((B + 1 : Nat) : ℝ) * Dμ.expect (fun x =>
            if B + 1 ≤ coordQueries A iStar (flatVec (Function.update z₀ iStar x))
            then (1 : ℝ) else 0) ≤ ((B + 1 : Nat) : ℝ) * (1 / 20) := by
        calc _ ≤ X₄ z₀ := hmk
          _ ≤ 18 * (q : ℝ) / (k : ℝ) := hX₄_z₀
          _ = (1 / 20 : ℝ) * ((360 * (q : ℝ)) / (k : ℝ)) := by ring
          _ ≤ (1 / 20 : ℝ) * ((B + 1 : Nat) : ℝ) := by linarith
          _ = ((B + 1 : Nat) : ℝ) * (1 / 20) := by ring
      exact le_of_mul_le_mul_left h1 hB_pos
    have hhub1 : Dμ.expect (fun x =>
          abortInd A (flatVec (Function.update z₀ iStar x)) +
          (if prefixWrong iStar (Function.update z₀ iStar x) then (1 : ℝ) else 0) +
          (if B + 1 ≤ coordQueries A iStar (flatVec (Function.update z₀ iStar x))
           then (1 : ℝ) else 0)) ≤ 6 * δ' + 2 * ε' + 1 / 20 := by
      rw [finDist_expect_add, finDist_expect_add]
      exact add_le_add (add_le_add hX₁_z₀ hX₂_z₀) htrunc
    have hsum_ab := le_trans (Dμ.expect_le_expect fun ex _ => hpt_ab ex.2) hhub1
    linarith
  · dsimp only [dtDistErrAbort]; rw [← inputToFinDist_expect]
    refine le_trans (Dμ.expect_le_expect fun ex _ => ?_) hX₃_z₀
    dsimp only [errInd]
    by_cases hex : ∃ v, A₀.eval ex.2 = some v ∧ v ≠ f ex.2
    · obtain ⟨v, hv, hne⟩ := hex
      have hspec := simAbortTree_eval_within_budget f z₀ iStar ex.2 A B
      have hle : coordQueries A iStar (flatVec (Function.update z₀ iStar ex.2)) ≤ B := by
        by_contra hgt
        have hnone := hspec.2 (Nat.lt_of_not_ge hgt)
        change A₀.eval ex.2 = none at hnone
        rw [hnone] at hv; cases hv
      dsimp only [A₀] at hv; rw [hspec.1 hle] at hv
      cases hAx : A.eval (flatVec (Function.update z₀ iStar ex.2)) with
      | none => rw [hAx] at hv; cases hv
      | some out =>
          rw [hAx] at hv; dsimp only at hv
          by_cases hpre : ∀ j : Fin k, j.val < iStar.val → out j = f (z₀ j)
          · simp only [eq_true hpre, ↓reduceIte, Option.some.injEq] at hv
            have hfail : failAt iStar (Function.update z₀ iStar ex.2) = true := by
              refine decide_eq_true ⟨out, hAx, fun j hj => ?_, ?_⟩
              · rw [Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt hj))]; exact hpre j hj
              · simpa [Function.update_self, hv] using hne
            simp only [hfail, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [eq_false hpre, ↓reduceIte] at hv; cases hv
    · simp only [eq_false hex, ↓reduceIte]; split_ifs <;> norm_num

/-! ## Section 5: `Theorem 2` (`0 ≤ ε ≤ 1/20`, all `k ≥ 2`) & Shaltiel Counterexamples -/

private noncomputable def projZeroTree {n k : Nat} {α : Type} (hkp : 0 < k)
    (t : QueryDT (Fin (k * n)) Bool (Fin k → α)) : QueryDT (Fin n) Bool α :=
  match t with
  | .leaf out => .leaf (out ⟨0, hkp⟩)
  | .branch p cont =>
      let ij := finProdFinEquiv.symm p
      if ij.1 = ⟨0, hkp⟩ then .branch ij.2 fun b => projZeroTree hkp (cont b)
      else projZeroTree hkp (cont false)

private theorem projZeroTree_eval_queries {n k : Nat} {α : Type} (hkp : 0 < k) (x : Assignment n) :
    ∀ t : QueryDT (Fin (k * n)) Bool (Fin k → α),
      (projZeroTree hkp t).eval x =
        t.eval (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)) ⟨0, hkp⟩ ∧
      dtQueries (projZeroTree hkp t) x ≤
        dtQueries t (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x))
  | .leaf _ => ⟨rfl, Nat.le_refl 0⟩
  | .branch p cont => by
      let z0 : Assignment (k * n) := flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)
      have hzp : z0 p = if (finProdFinEquiv.symm p).1 = ⟨0, hkp⟩ then x (finProdFinEquiv.symm p).2
          else false := flatVec_update_eq (fun _ _ => false) ⟨0, hkp⟩ x p
      have ih : (projZeroTree hkp (cont (z0 p))).eval x = (cont (z0 p)).eval z0 ⟨0, hkp⟩ ∧
          dtQueries (projZeroTree hkp (cont (z0 p))) x ≤ dtQueries (cont (z0 p)) z0 :=
        projZeroTree_eval_queries hkp x (cont (z0 p))
      change (projZeroTree hkp (QueryDT.branch p cont)).eval x =
          ((QueryDT.branch p cont).eval z0) ⟨0, hkp⟩ ∧
        dtQueries (projZeroTree hkp (QueryDT.branch p cont)) x ≤ dtQueries (QueryDT.branch p cont) z0
      dsimp only [projZeroTree, QueryDT.eval]
      by_cases h0 : (finProdFinEquiv.symm p).1 = ⟨0, hkp⟩
      · simp only [eq_true h0, ↓reduceIte] at hzp ⊢
        dsimp only [dtQueries, genQueries] at ih ⊢
        rw [hzp] at ih ⊢
        exact ⟨ih.1, by omega⟩
      · simp only [eq_false h0, ↓reduceIte] at hzp ⊢
        dsimp only [dtQueries, genQueries] at ih ⊢
        rw [hzp] at ih ⊢
        exact ⟨ih.1, by omega⟩

private theorem bb19_thm2_small_err_bound {x0 ε3 : ℝ} (hx0 : 0 < x0) (hsm : x0 ≤ 1 / 14745600)
    (heq : ε3 = 960 * x0) : (4 * ε3 * (1 - ε3)) ^ 141 ≤ x0 := by
  have hx0_nn : 0 ≤ x0 := le_of_lt hx0
  have hε3_nn : 0 ≤ ε3 := by linarith
  have h1m : 0 ≤ 1 - ε3 := by linarith
  have h4_nn : 0 ≤ 4 * ε3 * (1 - ε3) := mul_nonneg (mul_nonneg (by norm_num) hε3_nn) h1m
  have hsq_nn : 0 ≤ x0 * x0 := mul_nonneg hx0_nn hx0_nn
  have h4_le : 4 * ε3 * (1 - ε3) ≤ 3840 * x0 := by
    rw [heq]
    have hdiff : 3840 * x0 - 4 * (960 * x0) * (1 - 960 * x0) = 3686400 * (x0 * x0) := by ring
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3686400) hsq_nn]
  have hu0 : 0 ≤ 3840 * x0 := by linarith
  have hu1 : 3840 * x0 ≤ 1 := by linarith
  have hpow141 : (4 * ε3 * (1 - ε3)) ^ 141 ≤ (3840 * x0) ^ 141 := pow_le_pow_left₀ h4_nn h4_le 141
  have h141_le : (3840 * x0) ^ 141 ≤ (3840 * x0) ^ 2 := by
    calc (3840 * x0) ^ 141 = (3840 * x0) ^ 2 * (3840 * x0) ^ 139 := by rw [← pow_add]
      _ ≤ (3840 * x0) ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (sq_nonneg _)
      _ = (3840 * x0) ^ 2 := mul_one _
  have h2 : 14745600 * x0 ≤ 1 := by linarith
  calc (4 * ε3 * (1 - ε3)) ^ 141 ≤ (3840 * x0) ^ 141 := hpow141
    _ ≤ (3840 * x0) ^ 2 := h141_le
    _ = (14745600 * x0) * x0 := by ring
    _ ≤ 1 * x0 := mul_le_mul_of_nonneg_right h2 hx0_nn
    _ = x0 := one_mul _

private theorem bb19_thm2_large_err_bound {x0 ε3 : ℝ} (hgt : 1 / 14745600 < x0) (h0 : 0 ≤ ε3)
    (h13 : ε3 ≤ 1 / 3) : (4 * ε3 * (1 - ε3)) ^ 141 ≤ x0 := by
  have h1m : 0 ≤ 1 - ε3 := by linarith
  have h4_nn : 0 ≤ 4 * ε3 * (1 - ε3) := mul_nonneg (mul_nonneg (by norm_num) h0) h1m
  have hfact : 0 ≤ (1 - 3 * ε3) * (2 - 3 * ε3) := mul_nonneg (by linarith) (by linarith)
  have hquad : 4 * ε3 * (1 - ε3) ≤ 8 / 9 := by
    have hdiff : 8 / 9 - 4 * ε3 * (1 - ε3) = 4 / 9 * ((1 - 3 * ε3) * (2 - 3 * ε3)) := by ring
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 9) hfact]
  have hpow : (4 * ε3 * (1 - ε3)) ^ 141 ≤ (8 / 9 : ℝ) ^ 141 := pow_le_pow_left₀ h4_nn hquad 141
  have h12 : (8 / 9 : ℝ) ^ 12 ≤ 10 / 41 := by norm_num
  have h9 : (8 / 9 : ℝ) ^ 9 ≤ 7 / 20 := by norm_num
  have h11 : ((10 / 41 : ℝ) ^ 11) * (7 / 20) ≤ 1 / 14745600 := by norm_num
  have h132 : ((8 / 9 : ℝ) ^ 12) ^ 11 ≤ (10 / 41 : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) h12 11
  have h141_num : (8 / 9 : ℝ) ^ 141 ≤ 1 / 14745600 := by
    calc (8 / 9 : ℝ) ^ 141 = ((8 / 9 : ℝ) ^ 12) ^ 11 * (8 / 9 : ℝ) ^ 9 := by rw [← pow_mul, ← pow_add]
      _ ≤ (10 / 41 : ℝ) ^ 11 * (7 / 20 : ℝ) := mul_le_mul h132 h9 (by norm_num) (by norm_num)
      _ ≤ 1 / 14745600 := h11
  exact le_trans hpow (le_trans h141_num (le_of_lt hgt))

/-- **Theorem 2 (Expected-Query Strong Direct Sum, `[BB19-LEM16-THM2-ERRATA]`):**
For every Boolean function `f : Assignment n → Bool`, every `k ≥ 2`, and every `0 ≤ ε ≤ 1 / 20`,
`R̄_{ε / k}(f) ≤ 81504000 · R̄_ε(f^k) / k` (i.e., `R̄_ε(f^k) = Ω(k · R̄_{ε / k}(f))`). -/
theorem theorem2_strong_direct_sum {n k : Nat} (hk : 2 ≤ k) (f : Assignment n → Bool)
    {ε q : ℝ} (hε0 : 0 ≤ ε) (hεle : ε ≤ 1 / 20) (havg : HasAvgRandDT (vecFn f k) ε q) :
    HasAvgRandDT f (ε / (k : ℝ)) (81504000 * q / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h143_or : k ≤ 143 ∨ 144 ≤ k := by omega
  rcases h143_or with hk_lo | hk_hi
  · -- Coordinate-`0` projection + `19`-run majority (`k ∈ [2, 143]`).
    obtain ⟨T, hTerr, hTavg⟩ := havg
    have hkp : 0 < k := by omega
    let T0 : RandDT n Bool := T.map (projZeroTree hkp)
    have hproj : HasAvgRandDT f ε q := by
      refine ⟨T0, fun x => ?_, fun x => ?_⟩
      · refine le_trans ?_ (hTerr (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)))
        dsimp only [RandDT.fnErrProb, T0]; rw [FinDist.expect_map]
        refine T.expect_le_expect fun et _ => ?_
        rw [(projZeroTree_eval_queries hkp x et.2).1]
        by_cases h1 : et.2.eval (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)) ⟨0, hkp⟩ = f x
        · simp only [eq_true h1, ↓reduceIte]; split_ifs <;> norm_num
        · by_cases h2 : et.2.eval (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)) =
              vecFn f k (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x))
          · exfalso; apply h1
            have h0 := congrFun h2 ⟨0, hkp⟩
            have hf0 : vecFn f k (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)) ⟨0, hkp⟩ =
                f x := by
              rw [vecFn_flatVec, Function.update_self]
            exact h0.trans hf0
          · simp only [eq_false h1, eq_false h2, ↓reduceIte]; norm_num
      · let z0 := flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)
        refine le_trans ?_ (hTavg z0)
        dsimp only [RandDT.avgQueries, GenRandDT.avgQueries, T0]; rw [FinDist.expect_map]
        exact T.expect_le_expect fun et _ => by
          exact_mod_cast (projZeroTree_eval_queries hkp x et.2).2
    have hamp := hasAvgRandDT_majority_amplify hε0 (by linarith) hproj 9
    obtain ⟨Tm, hTm_err, hTm_avg⟩ := hamp
    refine ⟨Tm, fun x => le_trans (hTm_err x) ?_, fun x => le_trans (hTm_avg x) ?_⟩
    · rcases eq_or_lt_of_le hε0 with rfl | hεpos
      · simp
      · have hk_r : (k : ℝ) ≤ 143 := by exact_mod_cast hk_lo
        by_cases htiny : ε ≤ 1 / 3840
        · have h4ε_le : 4 * ε ≤ 1 / 960 := by linarith
          have hpow8 : (4 * ε) ^ 8 ≤ (1 / 960 : ℝ) ^ 8 :=
            pow_le_pow_left₀ (by positivity) h4ε_le 8
          have hprod_le : (4 * ε * (1 - ε)) ≤ 4 * ε := by nlinarith
          have h1 : (4 * ε * (1 - ε)) ^ 9 ≤ (4 * ε) ^ 9 :=
            pow_le_pow_left₀ (by nlinarith) hprod_le 9
          have hnum : (4 : ℝ) * (1 / 960 : ℝ) ^ 8 ≤ 1 / 143 := by
            have hpow4 : (1 / 960 : ℝ) ^ 8 ≤ (1 / 10 : ℝ) ^ 4 := le_trans
              (pow_le_pow_left₀ (by norm_num) (by norm_num) 8)
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 4 ≤ 8))
            have h410 : (4 : ℝ) * (1 / 10 : ℝ) ^ 4 ≤ 1 / 143 := by norm_num
            linarith
          calc (4 * ε * (1 - ε)) ^ 9 ≤ (4 * ε) ^ 9 := h1
            _ = ε * (4 * (4 * ε) ^ 8) := by ring
            _ ≤ ε * (4 * (1 / 960 : ℝ) ^ 8) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow8 (by norm_num)) (le_of_lt hεpos)
            _ ≤ ε * (1 / 143) := mul_le_mul_of_nonneg_left hnum (le_of_lt hεpos)
            _ = ε / 143 := by ring
            _ ≤ ε / (k : ℝ) := div_le_div_of_nonneg_left (le_of_lt hεpos) hkpos hk_r
        · have hε_lo : 1 / 3840 < ε := lt_of_not_ge htiny
          have hquad : 4 * ε * (1 - ε) ≤ 19 / 100 := by
            nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 20 * ε - 1 ≤ 0)
              (by linarith : 20 * ε - 19 ≤ 0)]
          have hpow : (4 * ε * (1 - ε)) ^ 9 ≤ (19 / 100 : ℝ) ^ 9 :=
            pow_le_pow_left₀ (by nlinarith) hquad 9
          have hnum : (19 / 100 : ℝ) ^ 9 ≤ 1 / (3840 * 143) := by
            have hle5 : (19 / 100 : ℝ) ^ 9 ≤ (1 / 5 : ℝ) ^ 9 :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) 9
            have h5n : (1 / 5 : ℝ) ^ 9 ≤ 1 / (3840 * 143) := by norm_num
            linarith
          have hdiv : 1 / (3840 * 143 : ℝ) ≤ ε / (k : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hkpos]; nlinarith
          exact le_trans hpow (le_trans hnum hdiv)
    · have hq_nn : 0 ≤ q := le_trans (GenRandDT.avgQueries_nonneg T _)
        (hTavg (flatVec (Function.update (fun _ _ => false) ⟨0, hkp⟩ x)))
      have hk_r : (k : ℝ) ≤ 143 := by exact_mod_cast hk_lo
      have h19 : ((2 * 9 + 1 : Nat) : ℝ) * q = 19 * q := by norm_num
      rw [h19, le_div_iff₀ hkpos]
      nlinarith
  · -- Full `Proposition 14(1)` -> `Lemma 15(easy)` -> `Lemma 16` -> `Lemma 15(hard)` -> `Prop 14(2)`.
    have hq_nn : 0 ≤ q := by
      obtain ⟨T, _, hTa⟩ := havg
      exact le_trans (GenRandDT.avgQueries_nonneg T _) (hTa (fun _ => false))
    let δ₁ : ℝ := 1 / 120
    have hp1 := proposition14_avg_to_abort (by norm_num : (0 : ℝ) < 1 / 120) havg
    let q₁ := Nat.floor (q / (1 / 120))
    have hq1_le : (q₁ : ℝ) ≤ 120 * q := by
      have hf : (q₁ : ℝ) ≤ q / (1 / 120 : ℝ) := Nat.floor_le (div_nonneg hq_nn (by norm_num))
      linarith [show q / (1 / 120 : ℝ) = 120 * q by ring]
    have hdist_k := lemma15_minimax_easy (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) hε0 hp1
    have hdist_1 : ∀ μ : InputDist (Assignment n),
        HasAbortDistDepth f μ (1 / 20 + 6 * ((1 / 120 : ℝ) / (1 / 2)) + 2 * (ε / (1 / 2)))
          (72 * (ε / (1 / 2)) / (k : ℝ)) (Nat.floor ((360 * (q₁ : ℝ)) / (k : ℝ))) := fun μ =>
      lemma16_distributional_direct_sum hk f μ (by norm_num) (by linarith)
        (hdist_k (flatVecDist μ k))
    let q₂ := Nat.floor ((360 * (q₁ : ℝ)) / (k : ℝ))
    have hq2_le : (q₂ : ℝ) ≤ 43200 * q / (k : ℝ) := by
      have hf : (q₂ : ℝ) ≤ (360 * (q₁ : ℝ)) / (k : ℝ) := Nat.floor_le (div_nonneg (by positivity) (le_of_lt hkpos))
      have hq_mul : 360 * (q₁ : ℝ) ≤ 43200 * q := by linarith
      exact le_trans hf (div_le_div_of_nonneg_right hq_mul (le_of_lt hkpos))
    let Δ : ℝ := 3 / 10 + 8 * ε
    let ε₂ : ℝ := 288 * ε / (k : ℝ)
    have hΔ_lt1 : Δ < 1 := by dsimp only [Δ]; linarith
    have hΔ_ge0 : 0 ≤ Δ := by dsimp only [Δ]; linarith
    have h1mΔ_ge : 3 / 10 ≤ 1 - Δ := by dsimp only [Δ]; linarith
    have hhard := lemma15_minimax_hard (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hΔ_ge0 (by positivity : 0 ≤ ε₂)
      (fun μ => by
        obtain ⟨t, ht, ha, he⟩ := hdist_1 μ
        exact ⟨t, ht, le_trans ha (le_of_eq (by dsimp only [Δ]; ring)),
          le_trans he (le_of_eq (by dsimp only [ε₂]; ring))⟩)
    let ε₃ : ℝ := 960 * ε / (k : ℝ)
    have hε3_nn : 0 ≤ ε₃ := by dsimp only [ε₃]; positivity
    have hhard' : HasAbortRandDepth f Δ ((1 - Δ) * ε₃) q₂ := by
      obtain ⟨T, hTd, hTs⟩ := hhard
      refine ⟨T, hTd, fun x => ⟨(hTs x).1, le_trans (hTs x).2 ?_⟩⟩
      have hmul : (3 / 10 : ℝ) * ε₃ = ε₂ := by dsimp only [ε₃, ε₂]; ring
      nlinarith [h1mΔ_ge, hε3_nn]
    have hp2 := (proposition14_abort_to_avg hΔ_ge0 hΔ_lt1 hε3_nn hhard').1
    have hq2_bd : 2 * (q₂ : ℝ) / (1 - Δ) ≤ 288000 * q / (k : ℝ) := by
      have h1mΔ_pos : 0 < 1 - Δ := by linarith
      calc 2 * (q₂ : ℝ) / (1 - Δ)
          ≤ 2 * (43200 * q / (k : ℝ)) / (1 - Δ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mΔ_pos)
        _ ≤ 2 * (43200 * q / (k : ℝ)) / (3 / 10) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mΔ_ge
        _ = 288000 * q / (k : ℝ) := by ring
    obtain ⟨T₂, hT2e, hT2q⟩ := hp2
    have hraw : HasAvgRandDT f ε₃ (288000 * q / (k : ℝ)) :=
      ⟨T₂, hT2e, fun x => le_trans (hT2q x) hq2_bd⟩
    rcases eq_or_lt_of_le hε0 with rfl | hεpos
    · obtain ⟨T₀, hT0e, hT0q⟩ := hraw
      exact ⟨T₀, fun x => by simpa [ε₃] using hT0e x,
        fun x => le_trans (hT0q x) (div_le_div_of_nonneg_right (by linarith) (le_of_lt hkpos))⟩
    · have hε3_le3 : ε₃ ≤ 1 / 3 := by
        have hk_ge : (144 : ℝ) ≤ k := by exact_mod_cast hk_hi
        dsimp only [ε₃]; rw [div_le_iff₀ hkpos]; nlinarith
      have hamp := hasAvgRandDT_majority_amplify hε3_nn (by linarith) hraw 141
      obtain ⟨Tm, hTm_e, hTm_q⟩ := hamp
      refine ⟨Tm, fun x => le_trans (hTm_e x) ?_, fun x => le_trans (hTm_q x) ?_⟩
      · let x0 : ℝ := ε / (k : ℝ)
        have hx0_pos : 0 < x0 := div_pos hεpos hkpos
        by_cases hx0_sm : x0 ≤ 1 / 14745600
        · exact bb19_thm2_small_err_bound hx0_pos hx0_sm (by dsimp only [ε₃, x0]; ring)
        · exact bb19_thm2_large_err_bound (lt_of_not_ge hx0_sm) hε3_nn hε3_le3
      · have hconst : (((2 * 141 + 1 : Nat) : ℝ) * (288000 * q / (k : ℝ))) =
            81504000 * q / (k : ℝ) := by norm_num; ring
        rw [hconst]

private theorem finDistPiAux_prod2_expect {α : Type} (D : FinDist α) (base : Fin 2 → α)
    (g₀ g₁ : α → ℝ) :
    ∀ (l : List (Fin 2)), l.Nodup → l.length = 2 → (∀ i : Fin 2, i ∈ l) →
      (PNP.BB19ResilientPtrSeparationCore.finDistPiAux l (fun _ => D) base).expect
        (fun y => g₀ (y 0) * g₁ (y 1)) = D.expect g₀ * D.expect g₁
  | [], _, hlen, _ => by simp at hlen
  | [_], _, hlen, _ => by simp at hlen
  | _ :: _ :: _ :: _, _, hlen, _ => by simp at hlen
  | [a, b], hnd, _, _ => by
      have hab : a ≠ b := by
        have := (List.nodup_cons.mp hnd).1
        exact fun h => this (by simp [h])
      dsimp only [PNP.BB19ResilientPtrSeparationCore.finDistPiAux]
      rw [FinDist.expect_map, FinDist.expect_prod]
      dsimp only
      have hstep : ∀ u : α, (((D.prod (FinDist.pure base)).map
            fun p x => if x = b then p.1 else p.2 x)).expect
              (fun y => g₀ (if (0 : Fin 2) = a then u else y 0) *
                g₁ (if (1 : Fin 2) = a then u else y 1)) =
          D.expect fun v =>
            g₀ (if (0 : Fin 2) = a then u else if (0 : Fin 2) = b then v else base 0) *
            g₁ (if (1 : Fin 2) = a then u else if (1 : Fin 2) = b then v else base 1) := fun u => by
        rw [FinDist.expect_map, FinDist.expect_prod]
        dsimp only
        exact D.expect_congr fun _ _ => by rw [FinDist.expect_pure]
      have hrew_prod : (D.expect fun u => (((D.prod (FinDist.pure base)).map
            fun p x => if x = b then p.1 else p.2 x)).expect
              (fun y => g₀ (if (0 : Fin 2) = a then u else y 0) *
                g₁ (if (1 : Fin 2) = a then u else y 1))) =
          D.expect fun u => D.expect fun v =>
            g₀ (if (0 : Fin 2) = a then u else if (0 : Fin 2) = b then v else base 0) *
            g₁ (if (1 : Fin 2) = a then u else if (1 : Fin 2) = b then v else base 1) :=
        D.expect_congr fun eu _ => hstep eu.2
      rw [hrew_prod]
      have hpull_r : ∀ D' : FinDist α, ∀ c : ℝ,
          D'.expect (fun x => g₀ x * c) = D'.expect g₀ * c := fun D' c => by
        rw [mul_comm, ← D'.expect_const_mul]; exact D'.expect_congr fun _ _ => mul_comm _ _
      have h00 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
      have h11 : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
      have h01 : (0 : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      have h10 : (1 : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · simp only [eq_true h00, eq_true h11, eq_false h10, ↓reduceIte]
        have h1 : (D.expect fun u => D.expect fun v => g₀ u * g₁ v) = D.expect fun u => g₀ u * D.expect g₁ :=
          D.expect_congr fun eu _ => D.expect_const_mul (g₀ eu.2) g₁
        rw [h1, hpull_r]
      · simp only [eq_true h00, eq_true h11, eq_false h01, ↓reduceIte]
        have h1 : (D.expect fun u => D.expect fun v => g₀ v * g₁ u) = D.expect fun u => D.expect g₀ * g₁ u :=
          D.expect_congr fun eu _ => hpull_r D (g₁ eu.2)
        rw [h1, ← D.expect_const_mul]
      · exact False.elim (hab rfl)

/-- **Shaltiel Distributional Non-Direct-Sum Counterexample (Exact `1/8` vs `15/64` & `D^μ` vs `D^{μ^2}`):**
Let `f(x) = x 0 : Assignment 1 → Bool` and `μ` put mass `1/8` on `true` and `7/8` on `false`:
1. `HasDistDTDepth f μ (1 / 8) 0` (`0` queries achieves error `1/8`).
2. `¬ HasDistDTDepth (vecFn f 2) (flatVecDist μ 2) (1 / 8) 0` (every `0`-query tree has error
   at least `1 - (7/8)^2 = 15 / 64 > 1 / 8`).
3. `HasDistDTDepth (vecFn f 2) (flatVecDist μ 2) (1 / 8) 1` (`1` query achieves error `1 / 8`),
   whereas `¬ HasDistDTDepth f μ (1 / 16) 0` (`D^{μ^2}_{1/8}(f^2) = 1 < 2 = 2 * D^μ_{1/16}(f)`). -/
theorem shaltiel_dist_direct_sum_counterexample :
    ∃ (f : Assignment 1 → Bool) (μ : InputDist (Assignment 1)),
      HasDistDTDepth f μ (1 / 8) 0 ∧
      ¬ HasDistDTDepth (vecFn f 2) (flatVecDist μ 2) (1 / 8) 0 ∧
      HasDistDTDepth (vecFn f 2) (flatVecDist μ 2) (1 / 8) 1 ∧
      ¬ HasDistDTDepth f μ (1 / 16) 0 := by
  classical
  let f : Assignment 1 → Bool := fun x => x 0
  let μ : InputDist (Assignment 1) :=
    { prob := fun x => if x 0 then (1 / 8 : ℝ) else (7 / 8 : ℝ)
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by
        let xF : Assignment 1 := fun _ => false
        let xT : Assignment 1 := fun _ => true
        have huniv : (Finset.univ : Finset (Assignment 1)) = {xF, xT} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases h : x 0
          · left; funext i; fin_cases i; exact h
          · right; funext i; fin_cases i; exact h
        rw [huniv, Finset.sum_pair (fun heq => by have := congrFun heq 0; simp [xF, xT] at this)]
        norm_num [xF, xT] }
  let xF : Assignment 1 := fun _ => false
  let xT : Assignment 1 := fun _ => true
  have hx_cases : ∀ x : Assignment 1, x = xF ∨ x = xT := fun x => by
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hdist_eval : ∀ (g : Assignment 1 → ℝ), μ.expect g = (7 / 8) * g xF + (1 / 8) * g xT := fun g => by
    dsimp only [InputDist.expect]
    have huniv : (Finset.univ : Finset (Assignment 1)) = {xF, xT} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hx_cases x
    rw [huniv, Finset.sum_pair (fun heq => by have := congrFun heq 0; simp [xF, xT] at this)]
    simp [μ, xF, xT]
  refine ⟨f, μ, ?_, ?_, ?_, ?_⟩
  · refine ⟨.leaf false, Nat.le_refl 0, ?_⟩
    dsimp only [dtDistErr]; rw [hdist_eval]; norm_num [QueryDT.eval, f, xF, xT]
  · rintro ⟨t, ht0, hte⟩
    have ht_eq : ∀ z : Assignment (2 * 1), t.eval z = t.eval (fun _ => false) :=
      fun z => dtDepth_zero_eval_const t (Nat.eq_zero_of_le_zero ht0) z (fun _ => false)
    let out := t.eval (fun _ => false)
    dsimp only [dtDistErr, flatVecDist] at hte
    rw [finDistToInputDist_expect, FinDist.expect_map] at hte
    have hrew : (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
          if t.eval (flatVec y) = vecFn f 2 (flatVec y) then (0 : ℝ) else 1) =
        1 - (inputToFinDist μ).expect (fun y0 => if y0 = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0) *
            (inputToFinDist μ).expect (fun y1 => if y1 = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0) := by
      have hsucc : (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
            if t.eval (flatVec y) = vecFn f 2 (flatVec y) then (0 : ℝ) else 1) =
          1 - (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
            (if y 0 = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0) *
            (if y 1 = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0)) := by
        rw [show (1 : ℝ) - (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
              (if y 0 = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0) *
              (if y 1 = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0)) =
            (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
              1 - (if y 0 = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0) *
                  (if y 1 = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0)) by
          rw [finDist_expect_sub, FinDist.expect_const]]
        refine (finDistVec 2 (inputToFinDist μ)).expect_congr fun e _ => ?_
        rw [ht_eq (flatVec e.2)]
        change (if out = vecFn f 2 (flatVec e.2) then (0 : ℝ) else 1) =
          1 - (if e.2 0 = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0) *
              (if e.2 1 = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0)
        have heq_iff : (out = vecFn f 2 (flatVec e.2)) ↔
            (e.2 0 = (fun _ => out ⟨0, by decide⟩) ∧ e.2 1 = (fun _ => out ⟨1, by decide⟩)) := by
          constructor
          · intro h; constructor
            · funext i; fin_cases i; have h0 := congrFun h ⟨0, by decide⟩
              rw [vecFn_flatVec] at h0; exact h0.symm
            · funext i; fin_cases i; have h1 := congrFun h ⟨1, by decide⟩
              rw [vecFn_flatVec] at h1; exact h1.symm
          · rintro ⟨h0, h1⟩; funext i; fin_cases i
            · change out 0 = vecFn f 2 (flatVec e.2) 0; rw [vecFn_flatVec, h0]; rfl
            · change out 1 = vecFn f 2 (flatVec e.2) 1; rw [vecFn_flatVec, h1]; rfl
        by_cases ho : out = vecFn f 2 (flatVec e.2)
        · have ⟨h0, h1⟩ := heq_iff.mp ho
          simp only [eq_true ho, eq_true h0, eq_true h1, ↓reduceIte]; norm_num
        · have hnot : ¬ (e.2 0 = (fun _ => out ⟨0, by decide⟩) ∧ e.2 1 = (fun _ => out ⟨1, by decide⟩)) :=
            fun hc => ho (heq_iff.mpr hc)
          simp only [eq_false ho, ↓reduceIte]
          by_cases h0 : e.2 0 = fun _ => out ⟨0, by decide⟩
          · have h1 : ¬ (e.2 1 = fun _ => out ⟨1, by decide⟩) := fun h1' => hnot ⟨h0, h1'⟩
            simp only [eq_true h0, eq_false h1, ↓reduceIte]; norm_num
          · simp only [eq_false h0, ↓reduceIte]; norm_num
      rw [hsucc]; congr 1
      exact finDistPiAux_prod2_expect (inputToFinDist μ) (fun _ => default)
        (fun x => if x = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0)
        (fun x => if x = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0)
        (Finset.univ : Finset (Fin 2)).toList (Finset.nodup_toList _)
        (by rw [Finset.length_toList, Finset.card_fin]) (fun i => Finset.mem_toList.mpr (Finset.mem_univ i))
    have hcoord_le : ∀ b : Bool,
        0 ≤ (inputToFinDist μ).expect (fun x : Assignment 1 => if x = (fun _ => b) then (1 : ℝ) else 0) ∧
        (inputToFinDist μ).expect (fun x : Assignment 1 => if x = (fun _ => b) then (1 : ℝ) else 0) ≤ 7 / 8 := by
      intro b; rw [inputToFinDist_expect, hdist_eval]
      have hfxF : xF = (fun _ => b) ↔ b = false :=
        ⟨fun h => by have := congrFun h 0; simp [xF] at this; exact this, fun h => by subst h; rfl⟩
      have hfxT : xT = (fun _ => b) ↔ b = true :=
        ⟨fun h => by have := congrFun h 0; simp [xT] at this; exact this, fun h => by subst h; rfl⟩
      simp only [hfxF, hfxT]; cases b <;> norm_num
    have h0b := hcoord_le (out ⟨0, by decide⟩)
    have h1b := hcoord_le (out ⟨1, by decide⟩)
    have hprod_le : (inputToFinDist μ).expect (fun y0 => if y0 = (fun _ => out ⟨0, by decide⟩) then (1 : ℝ) else 0) *
        (inputToFinDist μ).expect (fun y1 => if y1 = (fun _ => out ⟨1, by decide⟩) then (1 : ℝ) else 0) ≤
        (7 / 8 : ℝ) * (7 / 8) := mul_le_mul h0b.2 h1b.2 h1b.1 (by norm_num)
    have hte' : (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
          if t.eval (flatVec y) = vecFn f 2 (flatVec y) then (0 : ℝ) else 1) ≤ 1 / 8 :=
      le_trans (le_of_eq ((finDistVec 2 (inputToFinDist μ)).expect_congr fun ea _ => by
        by_cases h : t.eval (flatVec ea.2) = vecFn f 2 (flatVec ea.2) <;> simp [h])) hte
    rw [hrew] at hte'
    linarith
  · let t1 : QueryDT (Fin (2 * 1)) Bool (Fin 2 → Bool) :=
      .branch (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) fun b =>
        .leaf (Fin.cases b (fun _ => false))
    refine ⟨t1, by dsimp only [t1, dtDepth]; norm_num, ?_⟩
    dsimp only [dtDistErr, flatVecDist]
    rw [finDistToInputDist_expect, FinDist.expect_map]
    have hpt : ∀ y : Fin 2 → Assignment 1,
        (if t1.eval (flatVec y) = vecFn f 2 (flatVec y) then (0 : ℝ) else 1) ≤
          if f (y ⟨1, by decide⟩) = true then 1 else 0 := fun y => by
      dsimp only [t1, QueryDT.eval, flatVec]; simp only [Equiv.symm_apply_apply]
      by_cases h1 : f (y ⟨1, by decide⟩) = true
      · simp only [eq_true h1, ↓reduceIte]
        split_ifs <;> norm_num
      · have hf1 : f (y ⟨1, by decide⟩) = false := Bool.eq_false_iff.mpr h1
        have heq : (fun i => Fin.cases (y ⟨0, by decide⟩ ⟨0, by decide⟩) (fun _ => false) i) =
            vecFn f 2 (flatVec y) := by
          funext i; fin_cases i
          · dsimp only [vecFn, flatVec, f]; simp [Equiv.symm_apply_apply]
          · rw [vecFn_flatVec]; exact hf1.symm
        simp only [eq_true heq, eq_false h1, ↓reduceIte]; exact le_rfl
    have hmarg : (finDistVec 2 (inputToFinDist μ)).expect (fun y =>
          if f (y ⟨1, by decide⟩) = true then (1 : ℝ) else 0) = 1 / 8 := by
      dsimp only [finDistVec]
      rw [finDistPi_expect_apply (fun _ : Fin 2 => inputToFinDist μ) ⟨1, by decide⟩
        (fun x => if f x = true then (1 : ℝ) else 0), inputToFinDist_expect, hdist_eval]
      norm_num [f, xF, xT]
    exact le_trans ((finDistVec 2 (inputToFinDist μ)).expect_le_expect fun ey _ => by
        have h := hpt ey.2
        by_cases hc : t1.eval (flatVec ey.2) = vecFn f 2 (flatVec ey.2)
        · simpa [hc] using h
        · simpa [hc] using h)
      (le_of_eq hmarg)
  · rintro ⟨t, ht0, hte⟩
    have ht_eq : ∀ x, t.eval x = t.eval xF :=
      fun x => dtDepth_zero_eval_const t (Nat.eq_zero_of_le_zero ht0) x xF
    dsimp only [dtDistErr] at hte; rw [hdist_eval, ht_eq xF, ht_eq xT] at hte
    cases h : t.eval xF <;> simp [h, f, xF, xT] at hte <;> norm_num at hte

end PNP.BB19AbortMinimaxDirectSumCore
