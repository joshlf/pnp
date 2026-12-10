/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YZ24FlowerSmallKernelCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Lower Bound for Sampling Disjoint `k`-Sets (Yu & Zhan, 2024, §3.1)

This module proves the two-party communication complexity lower bound for sampling uniformly
distributed pairs of disjoint size-`k` subsets of `[n]` (`Theorem 2`, `Lemma 9`, `Lemma 10`, and
Mixture Statistical-Distance Inequality `(2)`) from Huacheng Yu and Wei Zhan (*"Sampling, Flowers
and Communication"*, *ITCS 2024*, LIPIcs Vol. 287, pp. 100:1–100:11,
`doi:10.4230/LIPIcs.ITCS.2024.100`):

1. **Mixture Statistical-Distance Inequality `(2)` and Protocol Product-Mixture Decomposition
   (Section 1):**
   Proves the elementary 3-line overlap inequality
   `Δ(∑_i w_i D_i, D) ≥ 1 - ∑_i (1 - Δ(D_i, D))`, its division-free subset-split refinement for
   separating large and small combinatorial rectangles without dividing by `∑_{i ∈ I} w_i`,
   convexity and product subadditivity of `tvDist`, and structural decomposition of any depth-`≤ c`
   two-party private-randomness protocol into a convex mixture of `2 ^ c` product distributions.
2. **Alon–Frankl Disjoint `k`-Set Density in Large Rectangles (`Lemma 9`, Section 2):**
   Defines `KSet n k` and the uniform disjoint-pair law `disjointKSetDist n k` (`D_{n,k}`), proves
   its exact uniform marginals, and proves `Lemma 9` via integer `t = ⌈2n / ((1 - σ) k)⌉`-fold
   independent sampling (`ρ(R)^t ≤ 2^{(σ - 1) k} + 2^{-n} ≤ 2^{(σ - 1) k / 2}`), yielding
   `ρ(R) ≤ 2^{-k^2 / (20 n)}` at `σ = 1 / 2` for all `4 ≤ k` with `2 * k ≤ n`.
3. **Point-Mass-Safe `2 ⌈log₂ N⌉` Uniform Mixture Decomposition (`Lemma 10`, Section 3):**
   Decomposes any finite distribution `D` over an `N`-element universe into at most
   `2 * Nat.clog 2 N + 1` uniform subset distributions within statistical distance `< 1 / N`
   (handling point-mass laws with zero error and expanding `q_x = ⌊2^L d_x⌋ < 2^L` at
   `L = 2 * Nat.clog 2 N` otherwise), together with a concrete `N = 4` witness showing why a single
   `log₂ N` bit cutoff leaves residual mass `3 / 4 > 1 / N`.
4. **Repaired `Theorem 2` — `Ω(k)` Disjoint `k`-Set Sampling Lower Bound (Section 4):**
   Proves `2 * 2 ^ k ≤ Nat.choose n k` for `3 ≤ k` and `2 * k ≤ n` (with `k = 1, 2` counterexample
   witnesses), exhibits the vacuity of Eq. `(6)` below `2 log₂ n`, and proves that for all
   `max(24 * log₂ n, 200) ≤ k` with `2 * k ≤ n` and `ε = 2^{-k^2 / (40 n)}`, no two-party
   private-randomness protocol of bit-depth `c ≤ k / 3` samples `D_{n,k}` within error `1 - ε`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PNP.YZ24DisjointSetSamplingCommLBCore

open scoped BigOperators
open PNP.YZ24FlowerSmallKernelCore

/-! ## Section 1: Mixture TV Inequality `(2)` & Protocol Product-Mixture Decomposition -/

/-- Pointwise subadditivity of `min (·) b` on non-negative reals:
`min (∑ i ∈ s, a i) b ≤ ∑ i ∈ s, min (a i) b` whenever `0 ≤ b` and `∀ i ∈ s, 0 ≤ a i`. -/
theorem min_sum_le_sum_min {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : 0 ≤ b) :
    min (∑ i ∈ s, a i) b ≤ ∑ i ∈ s, min (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [min_eq_left hb]
  | @insert j s hj ih =>
      have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have hih := ih hs0
      have hstep : min (a j + ∑ i ∈ s, a i) b ≤ min (a j) b + min (∑ i ∈ s, a i) b := by
        rcases le_total (a j) b with h1 | h1 <;>
          rcases le_total (∑ i ∈ s, a i) b with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]
          exact min_le_left _ _
        · rw [min_eq_right h2]
          exact (min_le_right _ _).trans (by linarith [le_min hj0 hb])
        · rw [min_eq_right h1]
          exact (min_le_right _ _).trans (by
            have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
            linarith [le_min hsum_nn hb])
        · rw [min_eq_right h1, min_eq_right h2]
          exact (min_le_right _ _).trans (by linarith)
      linarith

/-- **3-Line Overlap Form of Mixture TV Inequality `(2)` (`Yu & Zhan 2024`, §3.1):**
`1 - Δ(∑_i w_i D_i, D) ≤ ∑_i (1 - Δ(D_i, D))`. -/
theorem one_sub_tvDist_mix_le {ι α : Type*} [Fintype ι] [Fintype α]
    (w : FinProb ι) (F : ι → FinProb α) (D : FinProb α) :
    1 - tvDist (FinProb.mix w F) D ≤ ∑ i : ι, (1 - tvDist (F i) D) := by
  simp_rw [one_sub_tvDist_eq_sum_min]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    min (∑ i : ι, w.pmf i * (F i).pmf x) (D.pmf x)
        ≤ ∑ i : ι, min (w.pmf i * (F i).pmf x) (D.pmf x) :=
          min_sum_le_sum_min Finset.univ _ _
            (fun i _ => mul_nonneg (w.nonneg i) ((F i).nonneg x)) (D.nonneg x)
    _ ≤ ∑ i : ι, min ((F i).pmf x) (D.pmf x) := by
          refine Finset.sum_le_sum fun i _ => min_le_min_right (D.pmf x) ?_
          calc
            w.pmf i * (F i).pmf x ≤ 1 * (F i).pmf x :=
              mul_le_mul_of_nonneg_right (w.pmf_le_one i) ((F i).nonneg x)
            _ = (F i).pmf x := one_mul _

/-- **Mixture Statistical-Distance Inequality `(2)` (`Yu & Zhan 2024`, Eq. `(2)`):**
`Δ(∑_i w_i D_i, D) ≥ 1 - ∑_i (1 - Δ(D_i, D))`. -/
theorem mixture_tvDist_lb {ι α : Type*} [Fintype ι] [Fintype α]
    (w : FinProb ι) (F : ι → FinProb α) (D : FinProb α) :
    1 - ∑ i : ι, (1 - tvDist (F i) D) ≤ tvDist (FinProb.mix w F) D := by
  have h := one_sub_tvDist_mix_le w F D
  linarith

/-- **Division-Free Subset-Split Mixture Overlap Bound (`Theorem 2` Eq. `(6)` Core):**
For any index set `I : Finset ι` and support superset `E : Finset α` (`∀ x ∉ E, D(x) = 0`), if
every `i ∈ I` satisfies `(F i)(E) ≤ B` (`0 ≤ B`), then
`1 - Δ(∑_i w_i F_i, D) ≤ B + ∑_{i ∉ I} (1 - Δ(F_i, D))` without dividing by `∑_{i ∈ I} w_i`. -/
theorem one_sub_tvDist_mix_split_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (w : FinProb ι) (F : ι → FinProb α) (D : FinProb α)
    (I : Finset ι) (E : Finset α) (B : ℝ)
    (hsupp : ∀ x : α, x ∉ E → D.pmf x = 0)
    (hB_nn : 0 ≤ B)
    (hI_ub : ∀ i ∈ I, (F i).eventProb E ≤ B) :
    1 - tvDist (FinProb.mix w F) D ≤ B + ∑ i ∈ Iᶜ, (1 - tvDist (F i) D) := by
  rw [one_sub_tvDist_eq_sum_min]
  simp_rw [one_sub_tvDist_eq_sum_min]
  have hpt : ∀ x : α,
      min ((FinProb.mix w F).pmf x) (D.pmf x) ≤
        (if x ∈ E then ∑ i ∈ I, w.pmf i * (F i).pmf x else 0) +
          ∑ i ∈ Iᶜ, min ((F i).pmf x) (D.pmf x) := by
    intro x
    dsimp only [FinProb.mix]
    rw [← Finset.sum_add_sum_compl I (fun i => w.pmf i * (F i).pmf x)]
    have hsplit :
        min ((∑ i ∈ I, w.pmf i * (F i).pmf x) + (∑ i ∈ Iᶜ, w.pmf i * (F i).pmf x)) (D.pmf x) ≤
          min (∑ i ∈ I, w.pmf i * (F i).pmf x) (D.pmf x) +
            min (∑ i ∈ Iᶜ, w.pmf i * (F i).pmf x) (D.pmf x) := by
      have ha : 0 ≤ ∑ i ∈ I, w.pmf i * (F i).pmf x :=
        Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((F i).nonneg x)
      have hb : 0 ≤ ∑ i ∈ Iᶜ, w.pmf i * (F i).pmf x :=
        Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((F i).nonneg x)
      have hd : 0 ≤ D.pmf x := D.nonneg x
      rcases le_total (∑ i ∈ I, w.pmf i * (F i).pmf x) (D.pmf x) with h1 | h1 <;>
        rcases le_total (∑ i ∈ Iᶜ, w.pmf i * (F i).pmf x) (D.pmf x) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
        exact min_le_left _ _
      · rw [min_eq_right h2]
        exact (min_le_right _ _).trans (by linarith [le_min ha hd])
      · rw [min_eq_right h1]
        exact (min_le_right _ _).trans (by linarith [le_min hb hd])
      · rw [min_eq_right h1, min_eq_right h2]
        exact (min_le_right _ _).trans (by linarith)
    have h1 :
        min (∑ i ∈ I, w.pmf i * (F i).pmf x) (D.pmf x) ≤
          if x ∈ E then ∑ i ∈ I, w.pmf i * (F i).pmf x else 0 := by
      by_cases hxE : x ∈ E
      · simp only [hxE, ↓reduceIte]
        exact min_le_left _ _
      · simp only [hxE, ↓reduceIte, hsupp x hxE]
        exact min_le_right _ _
    have h2 :
        min (∑ i ∈ Iᶜ, w.pmf i * (F i).pmf x) (D.pmf x) ≤
          ∑ i ∈ Iᶜ, min ((F i).pmf x) (D.pmf x) := by
      calc
        min (∑ i ∈ Iᶜ, w.pmf i * (F i).pmf x) (D.pmf x)
            ≤ ∑ i ∈ Iᶜ, min (w.pmf i * (F i).pmf x) (D.pmf x) :=
              min_sum_le_sum_min Iᶜ _ _
                (fun i _ => mul_nonneg (w.nonneg i) ((F i).nonneg x)) (D.nonneg x)
        _ ≤ ∑ i ∈ Iᶜ, min ((F i).pmf x) (D.pmf x) := by
              refine Finset.sum_le_sum fun i _ => min_le_min_right (D.pmf x) ?_
              calc
                w.pmf i * (F i).pmf x ≤ 1 * (F i).pmf x :=
                  mul_le_mul_of_nonneg_right (w.pmf_le_one i) ((F i).nonneg x)
                _ = (F i).pmf x := one_mul _
    linarith
  calc
    ∑ x : α, min ((FinProb.mix w F).pmf x) (D.pmf x)
        ≤ ∑ x : α, ((if x ∈ E then ∑ i ∈ I, w.pmf i * (F i).pmf x else 0) +
            ∑ i ∈ Iᶜ, min ((F i).pmf x) (D.pmf x)) :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ x ∈ E, ∑ i ∈ I, w.pmf i * (F i).pmf x) +
          ∑ i ∈ Iᶜ, ∑ x : α, min ((F i).pmf x) (D.pmf x) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          have hsub : Finset.univ.filter (fun x : α => x ∈ E) = E := by ext x; simp
          rw [hsub, Finset.sum_comm (s := Finset.univ) (t := Iᶜ)]
    _ ≤ B + ∑ i ∈ Iᶜ, ∑ x : α, min ((F i).pmf x) (D.pmf x) := by
          refine add_le_add ?_ le_rfl
          rw [Finset.sum_comm]
          calc
            ∑ i ∈ I, ∑ x ∈ E, w.pmf i * (F i).pmf x
                = ∑ i ∈ I, w.pmf i * (F i).eventProb E := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← Finset.mul_sum]
                  rfl
            _ ≤ ∑ i ∈ I, w.pmf i * B :=
                  Finset.sum_le_sum fun i hi =>
                    mul_le_mul_of_nonneg_left (hI_ub i hi) (w.nonneg i)
            _ = (∑ i ∈ I, w.pmf i) * B := (Finset.sum_mul I w.pmf B).symm
            _ ≤ 1 * B := mul_le_mul_of_nonneg_right (w.eventProb_bounds I).2 hB_nn
            _ = B := one_mul B

/-- Joint convexity of statistical distance across parallel convex mixtures. -/
theorem tvDist_mix_le_mix {ι α : Type*} [Fintype ι] [Fintype α]
    (w : FinProb ι) (F G : ι → FinProb α) :
    tvDist (FinProb.mix w F) (FinProb.mix w G) ≤ ∑ i : ι, w.pmf i * tvDist (F i) (G i) := by
  unfold tvDist
  simp_rw [← mul_assoc, mul_comm (w.pmf _) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only [FinProb.mix]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : ι, (w.pmf i * (F i).pmf x - w.pmf i * (G i).pmf x)|
        ≤ ∑ i : ι, |w.pmf i * (F i).pmf x - w.pmf i * (G i).pmf x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w.pmf i * |(F i).pmf x - (G i).pmf x| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (w.nonneg i)]

/-- Subadditivity of statistical distance on product distributions:
`Δ(P₁ × Q₁, P₂ × Q₂) ≤ Δ(P₁, P₂) + Δ(Q₁, Q₂)`. -/
theorem tvDist_prod_le {α β : Type*} [Fintype α] [Fintype β]
    (P₁ P₂ : FinProb α) (Q₁ Q₂ : FinProb β) :
    tvDist (P₁.prod Q₁) (P₂.prod Q₂) ≤ tvDist P₁ P₂ + tvDist Q₁ Q₂ := by
  unfold tvDist
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_prod_type]
  have hpt : ∀ (x : α) (y : β),
      |P₁.pmf x * Q₁.pmf y - P₂.pmf x * Q₂.pmf y| ≤
        |P₁.pmf x - P₂.pmf x| * Q₁.pmf y + P₂.pmf x * |Q₁.pmf y - Q₂.pmf y| := by
    intro x y
    have hsplit : P₁.pmf x * Q₁.pmf y - P₂.pmf x * Q₂.pmf y =
        (P₁.pmf x - P₂.pmf x) * Q₁.pmf y + P₂.pmf x * (Q₁.pmf y - Q₂.pmf y) := by ring
    rw [hsplit]
    calc
      |(P₁.pmf x - P₂.pmf x) * Q₁.pmf y + P₂.pmf x * (Q₁.pmf y - Q₂.pmf y)|
          ≤ |(P₁.pmf x - P₂.pmf x) * Q₁.pmf y| + |P₂.pmf x * (Q₁.pmf y - Q₂.pmf y)| :=
            abs_add_le _ _
      _ = |P₁.pmf x - P₂.pmf x| * Q₁.pmf y + P₂.pmf x * |Q₁.pmf y - Q₂.pmf y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Q₁.nonneg y), abs_of_nonneg (P₂.nonneg x)]
  calc
    ∑ x : α, ∑ y : β, |P₁.pmf x * Q₁.pmf y - P₂.pmf x * Q₂.pmf y|
        ≤ ∑ x : α, ∑ y : β,
            (|P₁.pmf x - P₂.pmf x| * Q₁.pmf y + P₂.pmf x * |Q₁.pmf y - Q₂.pmf y|) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = (∑ x : α, |P₁.pmf x - P₂.pmf x| * ∑ y : β, Q₁.pmf y) +
          (∑ x : α, P₂.pmf x) * ∑ y : β, |Q₁.pmf y - Q₂.pmf y| := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          · simp_rw [← Finset.mul_sum]
            exact (Finset.sum_mul _ _ _).symm
    _ = (∑ x : α, |P₁.pmf x - P₂.pmf x|) + ∑ y : β, |Q₁.pmf y - Q₂.pmf y| := by
          simp_rw [Q₁.sum_one, mul_one, P₂.sum_one, one_mul]

private noncomputable def condCoin {R : Type*} [Fintype R]
    (coin : FinProb R) (bit : R → Bool) (b : Bool) : FinProb R :=
  let pb : ℝ := ∑ r ∈ Finset.univ.filter (fun r : R => bit r = b), coin.pmf r
  if hp : 0 < pb then
    { pmf := fun r => if bit r = b then pb⁻¹ * coin.pmf r else 0
      nonneg := fun r => by
        split_ifs
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hp)) (coin.nonneg r)
        · exact le_rfl
      sum_one := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (ne_of_gt hp) }
  else
    coin

private theorem mul_condCoin_pmf {R : Type*} [Fintype R]
    (coin : FinProb R) (bit : R → Bool) (b : Bool) (r : R) :
    (∑ r' ∈ Finset.univ.filter (fun r' : R => bit r' = b), coin.pmf r') *
      (condCoin coin bit b).pmf r =
    if bit r = b then coin.pmf r else 0 := by
  let pb : ℝ := ∑ r' ∈ Finset.univ.filter (fun r' : R => bit r' = b), coin.pmf r'
  change pb * (condCoin coin bit b).pmf r = if bit r = b then coin.pmf r else 0
  unfold condCoin
  dsimp only
  by_cases hp : 0 < pb
  · dsimp only [pb] at hp ⊢
    simp only [hp, ↓reduceDIte]
    split_ifs with hb
    · exact mul_inv_cancel_left₀ (ne_of_gt hp) (coin.pmf r)
    · exact mul_zero _
  · have hpb0 : pb = 0 := le_antisymm (le_of_not_gt hp)
      (Finset.sum_nonneg fun r' _ => coin.nonneg r')
    rw [hpb0, zero_mul]
    split_ifs with hb
    · have hle : coin.pmf r ≤ pb :=
        Finset.single_le_sum (fun r' _ => coin.nonneg r')
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hb⟩)
      linarith [coin.nonneg r]
    · rfl

private theorem prod_map_eq_map_prod {RA RB α β : Type*}
    [Fintype RA] [Fintype RB] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (coinA : FinProb RA) (coinB : FinProb RB) (outA : RA → α) (outB : RB → β) :
    (coinA.prod coinB).map (fun p => (outA p.1, outB p.2)) =
      (coinA.map outA).prod (coinB.map outB) := by
  classical
  ext z
  dsimp only [FinProb.map, FinProb.prod]
  have hprod :
      (Finset.univ.filter fun p : RA × RB => (outA p.1, outB p.2) = z) =
        (Finset.univ.filter fun rA : RA => outA rA = z.1) ×ˢ
          (Finset.univ.filter fun rB : RB => outB rB = z.2) := by
    ext p
    simp [Prod.ext_iff]
  rw [hprod, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Product-Mixture Decomposition of Two-Party Sampling Protocols:**
Every two-party private-randomness protocol `T` of bit-depth at most `c` induces an exact convex
combination of `2 ^ c` product distributions `DX_t × DY_t`. -/
theorem twoPartySampTree_is_product_mixture {RA RB α β : Type*}
    [Fintype RA] [Fintype RB] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : TwoPartySampTree RA RB α β) (coinA : FinProb RA) (coinB : FinProb RB)
    {c : ℕ} (hdep : T.depth ≤ c) :
    ∃ (w : FinProb (Fin (2 ^ c))) (DX : Fin (2 ^ c) → FinProb α) (DY : Fin (2 ^ c) → FinProb β),
      T.outDist coinA coinB = FinProb.mix w (fun t => (DX t).prod (DY t)) := by
  classical
  induction c generalizing T coinA coinB with
  | zero =>
      cases T with
      | leaf outA outB =>
          have h1 : 0 < 2 ^ 0 := by decide
          let w : FinProb (Fin (2 ^ 0)) :=
            { pmf := fun _ => 1
              nonneg := fun _ => by norm_num
              sum_one := by simp }
          refine ⟨w, fun _ => coinA.map outA, fun _ => coinB.map outB, ?_⟩
          ext z
          unfold TwoPartySampTree.outDist FinProb.mix
          dsimp only [TwoPartySampTree.eval]
          rw [prod_map_eq_map_prod]
          simp [w]
      | aliceBit _ _ =>
          dsimp only [TwoPartySampTree.depth] at hdep
          omega
      | bobBit _ _ =>
          dsimp only [TwoPartySampTree.depth] at hdep
          omega
  | succ c ih =>
      -- Helper gluing two `2 ^ c`-mixtures with non-negative weights `p₀ + p₁ = 1`.
      have hglue : ∀ (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1)
          (w₀ w₁ : FinProb (Fin (2 ^ c)))
          (DX₀ DX₁ : Fin (2 ^ c) → FinProb α) (DY₀ DY₁ : Fin (2 ^ c) → FinProb β),
          ∃ (w : FinProb (Fin (2 ^ (c + 1))))
            (DX : Fin (2 ^ (c + 1)) → FinProb α) (DY : Fin (2 ^ (c + 1)) → FinProb β),
            ∀ z : α × β,
              (FinProb.mix w (fun t => (DX t).prod (DY t))).pmf z =
                p₀ * (FinProb.mix w₀ (fun t => (DX₀ t).prod (DY₀ t))).pmf z +
                  p₁ * (FinProb.mix w₁ (fun t => (DX₁ t).prod (DY₁ t))).pmf z := by
        intro p₀ p₁ hp₀ hp₁ hsum w₀ w₁ DX₀ DX₁ DY₀ DY₁
        let eqv : Fin (2 ^ c) ⊕ Fin (2 ^ c) ≃ Fin (2 ^ (c + 1)) :=
          finSumFinEquiv.trans (finCongr (by rw [pow_succ']; ring))
        let wSum : Fin (2 ^ c) ⊕ Fin (2 ^ c) → ℝ
          | .inl t => p₀ * w₀.pmf t
          | .inr t => p₁ * w₁.pmf t
        let w : FinProb (Fin (2 ^ (c + 1))) :=
          { pmf := fun k => wSum (eqv.symm k)
            nonneg := fun k => by
              cases eqv.symm k with
              | inl t => exact mul_nonneg hp₀ (w₀.nonneg t)
              | inr t => exact mul_nonneg hp₁ (w₁.nonneg t)
            sum_one := by
              rw [Equiv.sum_comp eqv.symm, Fintype.sum_sum_type]
              dsimp only [wSum]
              rw [← Finset.mul_sum, ← Finset.mul_sum, w₀.sum_one, w₁.sum_one,
                mul_one, mul_one, hsum] }
        let DX : Fin (2 ^ (c + 1)) → FinProb α := fun k =>
          Sum.elim DX₀ DX₁ (eqv.symm k)
        let DY : Fin (2 ^ (c + 1)) → FinProb β := fun k =>
          Sum.elim DY₀ DY₁ (eqv.symm k)
        refine ⟨w, DX, DY, fun z => ?_⟩
        dsimp only [FinProb.mix, w, DX, DY]
        rw [Fintype.sum_equiv eqv.symm _
          (fun s => wSum s * ((Sum.elim DX₀ DX₁ s).prod (Sum.elim DY₀ DY₁ s)).pmf z)
          (fun _ => rfl), Fintype.sum_sum_type]
        dsimp only [wSum, Sum.elim]
        simp_rw [mul_assoc, ← Finset.mul_sum]
      cases T with
      | leaf outA outB =>
          obtain ⟨w₀, DX₀, DY₀, h₀⟩ := ih (TwoPartySampTree.leaf outA outB) coinA coinB
            (Nat.zero_le c)
          obtain ⟨w, DX, DY, hmix⟩ := hglue 1 0 (by norm_num) (by norm_num) (by norm_num)
            w₀ w₀ DX₀ DX₀ DY₀ DY₀
          refine ⟨w, DX, DY, ?_⟩
          ext z
          rw [hmix z, one_mul, zero_mul, add_zero, ← h₀]
      | aliceBit bit next =>
          dsimp only [TwoPartySampTree.depth] at hdep
          have hd₀ : (next false).depth ≤ c := by omega
          have hd₁ : (next true).depth ≤ c := by omega
          let p₀ : ℝ := ∑ rA ∈ Finset.univ.filter (fun r => bit r = false), coinA.pmf rA
          let p₁ : ℝ := ∑ rA ∈ Finset.univ.filter (fun r => bit r = true), coinA.pmf rA
          have hp₀ : 0 ≤ p₀ := Finset.sum_nonneg fun r _ => coinA.nonneg r
          have hp₁ : 0 ≤ p₁ := Finset.sum_nonneg fun r _ => coinA.nonneg r
          have hsum : p₀ + p₁ = 1 := by
            have hcompl : (Finset.univ.filter fun r : RA => bit r = false)ᶜ =
                Finset.univ.filter fun r : RA => bit r = true := by
              ext r
              cases bit r <;> simp
            dsimp only [p₀, p₁]
            rw [← hcompl, Finset.sum_add_sum_compl, coinA.sum_one]
          obtain ⟨w₀, DX₀, DY₀, h₀⟩ := ih (next false) (condCoin coinA bit false) coinB hd₀
          obtain ⟨w₁, DX₁, DY₁, h₁⟩ := ih (next true) (condCoin coinA bit true) coinB hd₁
          obtain ⟨w, DX, DY, hmix⟩ := hglue p₀ p₁ hp₀ hp₁ hsum w₀ w₁ DX₀ DX₁ DY₀ DY₁
          refine ⟨w, DX, DY, ?_⟩
          ext z
          rw [hmix z, ← h₀, ← h₁]
          dsimp only [TwoPartySampTree.outDist, FinProb.map, FinProb.prod]
          simp_rw [Finset.mul_sum, ← mul_assoc]
          have hterm : ∀ b : Bool,
              (∑ p ∈ Finset.univ.filter (fun p : RA × RB => (next b).eval p.1 p.2 = z),
                (if b then p₁ else p₀) * (condCoin coinA bit b).pmf p.1 * coinB.pmf p.2) =
              ∑ p ∈ Finset.univ.filter
                  (fun p : RA × RB => bit p.1 = b ∧ (next (bit p.1)).eval p.1 p.2 = z),
                coinA.pmf p.1 * coinB.pmf p.2 := by
            intro b
            have h1 : ∀ p : RA × RB,
                (if b then p₁ else p₀) * (condCoin coinA bit b).pmf p.1 * coinB.pmf p.2 =
                if bit p.1 = b then coinA.pmf p.1 * coinB.pmf p.2 else 0 := by
              intro p
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [mul_condCoin_pmf coinA bit false p.1]
                split_ifs <;> ring
              · simp only [↓reduceIte]
                rw [mul_condCoin_pmf coinA bit true p.1]
                split_ifs <;> ring
            simp_rw [h1, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hev, hb⟩ => ⟨hb, hb.symm ▸ hev⟩,
                   fun ⟨hb, hev⟩ => ⟨hb ▸ hev, hb⟩⟩
          have hf := hterm false
          have ht := hterm true
          simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
          rw [hf, ht, ← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p
            rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            dsimp only [TwoPartySampTree.eval]
            cases bit p.1 <;> simp
          · refine Finset.disjoint_filter.mpr fun p _ h1 h2 => ?_
            rw [h1.1] at h2
            exact Bool.false_ne_true h2.1
      | bobBit bit next =>
          dsimp only [TwoPartySampTree.depth] at hdep
          have hd₀ : (next false).depth ≤ c := by omega
          have hd₁ : (next true).depth ≤ c := by omega
          let p₀ : ℝ := ∑ rB ∈ Finset.univ.filter (fun r => bit r = false), coinB.pmf rB
          let p₁ : ℝ := ∑ rB ∈ Finset.univ.filter (fun r => bit r = true), coinB.pmf rB
          have hp₀ : 0 ≤ p₀ := Finset.sum_nonneg fun r _ => coinB.nonneg r
          have hp₁ : 0 ≤ p₁ := Finset.sum_nonneg fun r _ => coinB.nonneg r
          have hsum : p₀ + p₁ = 1 := by
            have hcompl : (Finset.univ.filter fun r : RB => bit r = false)ᶜ =
                Finset.univ.filter fun r : RB => bit r = true := by
              ext r
              cases bit r <;> simp
            dsimp only [p₀, p₁]
            rw [← hcompl, Finset.sum_add_sum_compl, coinB.sum_one]
          obtain ⟨w₀, DX₀, DY₀, h₀⟩ := ih (next false) coinA (condCoin coinB bit false) hd₀
          obtain ⟨w₁, DX₁, DY₁, h₁⟩ := ih (next true) coinA (condCoin coinB bit true) hd₁
          obtain ⟨w, DX, DY, hmix⟩ := hglue p₀ p₁ hp₀ hp₁ hsum w₀ w₁ DX₀ DX₁ DY₀ DY₁
          refine ⟨w, DX, DY, ?_⟩
          ext z
          rw [hmix z, ← h₀, ← h₁]
          dsimp only [TwoPartySampTree.outDist, FinProb.map, FinProb.prod]
          simp_rw [Finset.mul_sum]
          have hterm : ∀ b : Bool,
              (∑ p ∈ Finset.univ.filter (fun p : RA × RB => (next b).eval p.1 p.2 = z),
                (if b then p₁ else p₀) * (coinA.pmf p.1 * (condCoin coinB bit b).pmf p.2)) =
              ∑ p ∈ Finset.univ.filter
                  (fun p : RA × RB => bit p.2 = b ∧ (next (bit p.2)).eval p.1 p.2 = z),
                coinA.pmf p.1 * coinB.pmf p.2 := by
            intro b
            have h1 : ∀ p : RA × RB,
                (if b then p₁ else p₀) * (coinA.pmf p.1 * (condCoin coinB bit b).pmf p.2) =
                if bit p.2 = b then coinA.pmf p.1 * coinB.pmf p.2 else 0 := by
              intro p
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hm := mul_condCoin_pmf coinB bit false p.2
                calc
                  p₀ * (coinA.pmf p.1 * (condCoin coinB bit false).pmf p.2)
                      = coinA.pmf p.1 * (p₀ * (condCoin coinB bit false).pmf p.2) := by ring
                  _ = coinA.pmf p.1 * (if bit p.2 = false then coinB.pmf p.2 else 0) := by
                        rw [hm]
                  _ = if bit p.2 = false then coinA.pmf p.1 * coinB.pmf p.2 else 0 := by
                        split_ifs <;> ring
              · simp only [↓reduceIte]
                have hm := mul_condCoin_pmf coinB bit true p.2
                calc
                  p₁ * (coinA.pmf p.1 * (condCoin coinB bit true).pmf p.2)
                      = coinA.pmf p.1 * (p₁ * (condCoin coinB bit true).pmf p.2) := by ring
                  _ = coinA.pmf p.1 * (if bit p.2 = true then coinB.pmf p.2 else 0) := by
                        rw [hm]
                  _ = if bit p.2 = true then coinA.pmf p.1 * coinB.pmf p.2 else 0 := by
                        split_ifs <;> ring
            simp_rw [h1, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hev, hb⟩ => ⟨hb, hb.symm ▸ hev⟩,
                   fun ⟨hb, hev⟩ => ⟨hb ▸ hev, hb⟩⟩
          have hf := hterm false
          have ht := hterm true
          simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
          rw [hf, ht, ← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p
            rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            dsimp only [TwoPartySampTree.eval]
            cases bit p.2 <;> simp
          · refine Finset.disjoint_filter.mpr fun p _ h1 h2 => ?_
            rw [h1.1] at h2
            exact Bool.false_ne_true h2.1

/-! ## Section 2: Disjoint `k`-Set Law `D_{n,k}` & Repaired `Lemma 9` -/

/-- The finite collection `[n]^{(k)}` of size-`k` subsets of `Fin n`. -/
abbrev KSet (n k : ℕ) : Type :=
  {X : Finset (Fin n) // X.card = k}

/-- Exact cardinality `|[n]^{(k)}| = Nat.choose n k`. -/
theorem card_kSet (n k : ℕ) : Fintype.card (KSet n k) = Nat.choose n k := by
  let eqv : KSet n k ≃ {X // X ∈ (Finset.univ : Finset (Fin n)).powersetCard k} :=
    { toFun := fun X => ⟨X.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X.1, X.2⟩⟩
      invFun := fun Y => ⟨Y.1, (Finset.mem_powersetCard.mp Y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- For every `X : KSet n k`, the number of `Y : KSet n k` disjoint from `X` equals
`Nat.choose (n - k) k`. -/
theorem card_disjoint_kSet_fiber {n k : ℕ} (X : KSet n k) :
    (Finset.univ.filter fun Y : KSet n k => Disjoint X.1 Y.1).card =
      Nat.choose (n - k) k := by
  have hcompl_card : (X.1ᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, X.2]
  rw [← hcompl_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun Y _ => Y.1) ?_ ?_ ?_
  · intro Y hY
    have hdisj := (Finset.mem_filter.mp hY).2
    refine Finset.mem_powersetCard.mpr ⟨?_, Y.2⟩
    intro x hxY
    exact Finset.mem_compl.mpr fun hxX => Finset.disjoint_left.mp hdisj hxX hxY
  · intro Y₁ _ Y₂ _ heq
    exact Subtype.ext heq
  · intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
    refine ⟨⟨B, hBcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    refine Finset.disjoint_left.mpr fun x hxX hxB => ?_
    exact (Finset.mem_compl.mp (hBsub hxB)) hxX

/-- Support finset `{(X, Y) ∈ [n]^{(k)} × [n]^{(k)} | Disjoint X Y}` of `D_{n,k}`. -/
def disjointPairs (n k : ℕ) : Finset (KSet n k × KSet n k) :=
  Finset.univ.filter fun p : KSet n k × KSet n k => Disjoint p.1.1 p.2.1

/-- Exact cardinality `|supp D_{n,k}| = Nat.choose n k * Nat.choose (n - k) k`. -/
theorem card_disjointPairs (n k : ℕ) :
    (disjointPairs n k).card = Nat.choose n k * Nat.choose (n - k) k := by
  unfold disjointPairs
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ X : KSet n k,
      (∑ Y : KSet n k, if Disjoint X.1 Y.1 then 1 else 0) = Nat.choose (n - k) k := by
    intro X
    rw [← Finset.card_filter]
    exact card_disjoint_kSet_fiber X
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, card_kSet, smul_eq_mul]

/-- When `2 * k ≤ n`, `disjointPairs n k` is nonempty. -/
theorem disjointPairs_nonempty {n k : ℕ} (h2k : 2 * k ≤ n) :
    (disjointPairs n k).Nonempty := by
  rw [← Finset.card_pos, card_disjointPairs]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- **Uniform Disjoint `k`-Set Distribution `D_{n,k}` (`Yu & Zhan 2024`, Theorem 2):**
Uniform probability distribution over all pairs `(X, Y) ∈ [n]^{(k)} × [n]^{(k)}` with `X ∩ Y = ∅`. -/
noncomputable def disjointKSetDist (n k : ℕ) (h2k : 2 * k ≤ n) :
    FinProb (KSet n k × KSet n k) :=
  FinProb.unifSet (disjointPairs n k) (disjointPairs_nonempty h2k)

/-- Both single-party marginals of `D_{n,k}` are uniform over `[n]^{(k)}`. -/
theorem disjointKSetDist_marginals {n k : ℕ} (h2k : 2 * k ≤ n) :
    haveI : Nonempty (KSet n k) :=
      Fintype.card_pos_iff.mp (by rw [card_kSet]; exact Nat.choose_pos (by omega))
    (disjointKSetDist n k h2k).map Prod.fst = FinProb.unifUniv (KSet n k) ∧
    (disjointKSetDist n k h2k).map Prod.snd = FinProb.unifUniv (KSet n k) := by
  have hc1 : 0 < Nat.choose n k := Nat.choose_pos (by omega)
  have hc2 : 0 < Nat.choose (n - k) k := Nat.choose_pos (by omega)
  haveI : Nonempty (KSet n k) := Fintype.card_pos_iff.mp (by rwa [card_kSet])
  have hc1_r : (Nat.choose n k : ℝ) ≠ 0 := by positivity
  have hc2_r : (Nat.choose (n - k) k : ℝ) ≠ 0 := by positivity
  constructor
  · ext X
    dsimp only [FinProb.map, disjointKSetDist, FinProb.unifSet]
    rw [FinProb.unifUniv_pmf, card_kSet, ← Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter fun p : KSet n k × KSet n k => p.1 = X).filter
          fun p => p ∈ disjointPairs n k).card = Nat.choose (n - k) k := by
      rw [← card_disjoint_kSet_fiber X]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        have hX : p.1 = X := (Finset.mem_filter.mp hp1).2
        have hd : Disjoint p.1.1 p.2.1 := (Finset.mem_filter.mp hp2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hX ▸ hd⟩
      · intro p₁ h₁ p₂ h₂ heq
        have hX₁ : p₁.1 = X := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hX₂ : p₂.1 = X := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        exact Prod.ext (hX₁.trans hX₂.symm) heq
      · intro Y hY
        have hd : Disjoint X.1 Y.1 := (Finset.mem_filter.mp hY).2
        refine ⟨(X, Y), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, rfl⟩
    rw [Finset.sum_const, hcard, card_disjointPairs, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  · ext Y
    dsimp only [FinProb.map, disjointKSetDist, FinProb.unifSet]
    rw [FinProb.unifUniv_pmf, card_kSet, ← Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter fun p : KSet n k × KSet n k => p.2 = Y).filter
          fun p => p ∈ disjointPairs n k).card = Nat.choose (n - k) k := by
      rw [← card_disjoint_kSet_fiber Y]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        have hY : p.2 = Y := (Finset.mem_filter.mp hp1).2
        have hd : Disjoint p.1.1 p.2.1 := (Finset.mem_filter.mp hp2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, (hY ▸ hd).symm⟩
      · intro p₁ h₁ p₂ h₂ heq
        have hY₁ : p₁.2 = Y := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hY₂ : p₂.2 = Y := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        exact Prod.ext heq (hY₁.trans hY₂.symm)
      · intro X hX
        have hd : Disjoint Y.1 X.1 := (Finset.mem_filter.mp hX).2
        refine ⟨(X, Y), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.symm⟩⟩, rfl⟩
    rw [Finset.sum_const, hcard, card_disjointPairs, nsmul_eq_mul, Nat.cast_mul]
    field_simp

/-- Fraction `ρ(X_set × Y_set) = |(X_set × Y_set) ∩ supp D_{n,k}| / |X_set × Y_set|` of disjoint
pairs inside a combinatorial rectangle `X_set ×ˢ Y_set`. -/
noncomputable def rectDisjointDensity {n k : ℕ}
    (X_set Y_set : Finset (KSet n k)) : ℝ :=
  (((X_set ×ˢ Y_set).filter fun p => Disjoint p.1.1 p.2.1).card : ℝ) /
    ((X_set.card * Y_set.card : ℕ) : ℝ)

/-- Under the uniform distribution on a nonempty rectangle `X_set ×ˢ Y_set`, the probability of
`disjointPairs n k` equals `rectDisjointDensity X_set Y_set`. -/
theorem unifProduct_disjointPairs_eq_density {n k : ℕ}
    {X_set Y_set : Finset (KSet n k)} (hX : X_set.Nonempty) (hY : Y_set.Nonempty) :
    ((FinProb.unifSet X_set hX).prod (FinProb.unifSet Y_set hY)).eventProb (disjointPairs n k) =
      rectDisjointDensity X_set Y_set := by
  unfold FinProb.eventProb FinProb.prod FinProb.unifSet rectDisjointDensity
  have hterm : ∀ p ∈ disjointPairs n k,
      (if p.1 ∈ X_set then (X_set.card : ℝ)⁻¹ else 0) *
        (if p.2 ∈ Y_set then (Y_set.card : ℝ)⁻¹ else 0) =
      if p ∈ X_set ×ˢ Y_set then ((X_set.card * Y_set.card : ℕ) : ℝ)⁻¹ else 0 := by
    intro p _
    simp only [Finset.mem_product]
    by_cases hp1 : p.1 ∈ X_set <;> by_cases hp2 : p.2 ∈ Y_set
    · simp [hp1, hp2, Nat.cast_mul, mul_inv_rev, mul_comm]
    · simp [hp1, hp2]
    · simp [hp1, hp2]
    · simp [hp1, hp2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  have hset :
      ((disjointPairs n k).filter fun p => p ∈ X_set ×ˢ Y_set) =
        ((X_set ×ˢ Y_set).filter fun p => Disjoint p.1.1 p.2.1) := by
    ext p
    simp [disjointPairs, and_comm]
  rw [hset]

/-- Small-side overlap bound: if either `|X_set| < C(n, k) * δ` or `|Y_set| < C(n, k) * δ`, then
`1 - Δ(D_{n,k}, Unif(X_set) × Unif(Y_set)) < δ`. -/
theorem one_sub_tvDist_small_rect_lt {n k : ℕ} (h2k : 2 * k ≤ n) {δ : ℝ}
    {X_set Y_set : Finset (KSet n k)} (hX : X_set.Nonempty) (hY : Y_set.Nonempty)
    (hsmall : (X_set.card : ℝ) < (Nat.choose n k : ℝ) * δ ∨
              (Y_set.card : ℝ) < (Nat.choose n k : ℝ) * δ) :
    1 - tvDist (disjointKSetDist n k h2k)
      ((FinProb.unifSet X_set hX).prod (FinProb.unifSet Y_set hY)) < δ := by
  have hc_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  haveI : Nonempty (KSet n k) :=
    Fintype.card_pos_iff.mp (by rw [card_kSet]; exact Nat.choose_pos (by omega))
  have hmarg := disjointKSetDist_marginals h2k
  rcases hsmall with hXlt | hYlt
  · -- Test event `E = (X_set ×ˢ univ)ᶜ`, on which `Unif(X_set) × Unif(Y_set)` puts mass `0`.
    let R := (FinProb.unifSet X_set hX).prod (FinProb.unifSet Y_set hY)
    let E : Finset (KSet n k × KSet n k) := (X_set ×ˢ Finset.univ)ᶜ
    have hRE : R.eventProb E = 0 := by
      unfold FinProb.eventProb
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : p.1 ∉ X_set := by
        intro hx
        exact (Finset.mem_compl.mp hp) (Finset.mem_product.mpr ⟨hx, Finset.mem_univ p.2⟩)
      dsimp only [R, FinProb.prod, FinProb.unifSet]
      simp [hnot]
    have hDE : (disjointKSetDist n k h2k).eventProb E =
        1 - (X_set.card : ℝ) / (Nat.choose n k : ℝ) := by
      have hcompl : (disjointKSetDist n k h2k).eventProb E +
          (disjointKSetDist n k h2k).eventProb (X_set ×ˢ Finset.univ) = 1 := by
        unfold FinProb.eventProb
        rw [add_comm, Finset.sum_add_sum_compl]
        exact (disjointKSetDist n k h2k).sum_one
      have hunifX : ((FinProb.unifUniv (KSet n k)).eventProb X_set) =
          (X_set.card : ℝ) / (Nat.choose n k : ℝ) := by
        unfold FinProb.eventProb
        simp_rw [FinProb.unifUniv_pmf, card_kSet]
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hfst : (disjointKSetDist n k h2k).eventProb (X_set ×ˢ Finset.univ) =
          ((disjointKSetDist n k h2k).map Prod.fst).eventProb X_set := by
        unfold FinProb.eventProb FinProb.map
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun X _ => ?_
        refine Finset.sum_bij (fun Y _ => (X, Y)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro Y _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro Y₁ _ Y₂ _ heq
          exact (Prod.mk.inj heq).2
        · intro p hp
          have hpX : p.1 = X := (Finset.mem_filter.mp hp).2
          exact ⟨p.2, Finset.mem_univ _, Prod.ext hpX.symm rfl⟩
      rw [hfst, hmarg.1, hunifX] at hcompl
      linarith
    have htv := eventProb_sub_le_tvDist (disjointKSetDist n k h2k) R E
    rw [hDE, hRE, sub_zero] at htv
    have hdiv_lt : (X_set.card : ℝ) / (Nat.choose n k : ℝ) < δ :=
      (div_lt_iff₀ hc_pos).mpr (by linarith)
    linarith
  · let R := (FinProb.unifSet X_set hX).prod (FinProb.unifSet Y_set hY)
    let E : Finset (KSet n k × KSet n k) := (Finset.univ ×ˢ Y_set)ᶜ
    have hRE : R.eventProb E = 0 := by
      unfold FinProb.eventProb
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : p.2 ∉ Y_set := by
        intro hy
        exact (Finset.mem_compl.mp hp) (Finset.mem_product.mpr ⟨Finset.mem_univ p.1, hy⟩)
      dsimp only [R, FinProb.prod, FinProb.unifSet]
      simp [hnot]
    have hDE : (disjointKSetDist n k h2k).eventProb E =
        1 - (Y_set.card : ℝ) / (Nat.choose n k : ℝ) := by
      have hcompl : (disjointKSetDist n k h2k).eventProb E +
          (disjointKSetDist n k h2k).eventProb (Finset.univ ×ˢ Y_set) = 1 := by
        unfold FinProb.eventProb
        rw [add_comm, Finset.sum_add_sum_compl]
        exact (disjointKSetDist n k h2k).sum_one
      have hsnd : (disjointKSetDist n k h2k).eventProb (Finset.univ ×ˢ Y_set) =
          ((disjointKSetDist n k h2k).map Prod.snd).eventProb Y_set := by
        unfold FinProb.eventProb FinProb.map
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun Y _ => ?_
        refine Finset.sum_bij (fun X _ => (X, Y)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro X _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro X₁ _ X₂ _ heq
          exact (Prod.mk.inj heq).1
        · intro p hp
          have hpY : p.2 = Y := (Finset.mem_filter.mp hp).2
          exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hpY.symm⟩
      have hunifY : ((FinProb.unifUniv (KSet n k)).eventProb Y_set) =
          (Y_set.card : ℝ) / (Nat.choose n k : ℝ) := by
        unfold FinProb.eventProb
        simp_rw [FinProb.unifUniv_pmf, card_kSet]
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hsnd, hmarg.2, hunifY] at hcompl
      linarith
    have htv := eventProb_sub_le_tvDist (disjointKSetDist n k h2k) R E
    rw [hDE, hRE, sub_zero] at htv
    have hdiv_lt : (Y_set.card : ℝ) / (Nat.choose n k : ℝ) < δ :=
      (div_lt_iff₀ hc_pos).mpr (by linarith)
    linarith

/-- Finite power-mean / Jensen inequality via Chebyshev's order rearrangement:
for non-negative `a : ι → ℝ` on `s : Finset ι` and `1 ≤ t`,
`(∑ x ∈ s, a x) ^ t ≤ s.card ^ (t - 1) * ∑ x ∈ s, (a x) ^ t`. -/
private theorem sum_pow_le_card_pow_mul_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    ∀ {t : ℕ}, 1 ≤ t → (∑ x ∈ s, a x) ^ t ≤ (s.card : ℝ) ^ (t - 1) * ∑ x ∈ s, (a x) ^ t := by
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
      have hcheb :
          (∑ x ∈ s, a x) * (∑ y ∈ s, (a y) ^ (m + 1)) ≤
            (s.card : ℝ) * ∑ x ∈ s, (a x) ^ (m + 2) := by
        have hpair : ∀ x ∈ s, ∀ y ∈ s,
            0 ≤ (a x - a y) * ((a x) ^ (m + 1) - (a y) ^ (m + 1)) := by
          intro x hx y hy
          rcases le_total (a y) (a x) with hle | hle
          · have hp : (a y) ^ (m + 1) ≤ (a x) ^ (m + 1) := pow_le_pow_left₀ (ha y hy) hle _
            exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hp)
          · have hp : (a x) ^ (m + 1) ≤ (a y) ^ (m + 1) := pow_le_pow_left₀ (ha x hx) hle _
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hp)
        have hdouble :
            0 ≤ ∑ x ∈ s, ∑ y ∈ s, (a x - a y) * ((a x) ^ (m + 1) - (a y) ^ (m + 1)) :=
          Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => hpair x hx y hy
        have hexp :
            (∑ x ∈ s, ∑ y ∈ s, (a x - a y) * ((a x) ^ (m + 1) - (a y) ^ (m + 1))) =
              2 * ((s.card : ℝ) * (∑ x ∈ s, (a x) ^ (m + 2)) -
                (∑ x ∈ s, a x) * (∑ y ∈ s, (a y) ^ (m + 1))) := by
          have hterm : ∀ x y : ι,
              (a x - a y) * ((a x) ^ (m + 1) - (a y) ^ (m + 1)) =
                (a x) ^ (m + 2) + (a y) ^ (m + 2) -
                  (a x * (a y) ^ (m + 1) + a y * (a x) ^ (m + 1)) := by
            intro x y
            ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
          ring
        linarith
      have hsum_nn : 0 ≤ ∑ x ∈ s, a x := Finset.sum_nonneg ha
      calc
        (∑ x ∈ s, a x) ^ (m + 2)
            = (∑ x ∈ s, a x) ^ (m + 1) * (∑ x ∈ s, a x) := pow_succ _ _
        _ ≤ ((s.card : ℝ) ^ m * ∑ y ∈ s, (a y) ^ (m + 1)) * (∑ x ∈ s, a x) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) hsum_nn
        _ = (s.card : ℝ) ^ m * ((∑ x ∈ s, a x) * ∑ y ∈ s, (a y) ^ (m + 1)) := by ring
        _ ≤ (s.card : ℝ) ^ m * ((s.card : ℝ) * ∑ x ∈ s, (a x) ^ (m + 2)) :=
              mul_le_mul_of_nonneg_left hcheb (by positivity)
        _ = (s.card : ℝ) ^ (m + 1) * ∑ x ∈ s, (a x) ^ (m + 2) := by
              rw [pow_succ]
              ring

/-- Pure natural-number half-universe binomial bound `2 ^ k * Nat.choose (n / 2) k ≤ Nat.choose n k`. -/
theorem two_pow_mul_choose_half_le (n k : ℕ) :
    2 ^ k * Nat.choose (n / 2) k ≤ Nat.choose n k := by
  let m := n / 2
  change 2 ^ k * Nat.choose m k ≤ Nat.choose n k
  by_cases hkm : m < k
  · simp [Nat.choose_eq_zero_of_lt hkm]
  · have hle : k ≤ m := Nat.le_of_not_lt hkm
    have hdesc : ∀ j ≤ k, 2 ^ j * Nat.descFactorial m j ≤ Nat.descFactorial n j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          intro hjk
          have hj_lt_m : j < m := lt_of_lt_of_le (Nat.lt_of_succ_le hjk) hle
          have h2m : 2 * (m - j) ≤ n - j := by
            have hm2 : 2 * m ≤ n := by
              dsimp only [m]
              omega
            omega
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ']
          calc
            2 * 2 ^ j * ((m - j) * Nat.descFactorial m j)
                = (2 * (m - j)) * (2 ^ j * Nat.descFactorial m j) := by ring
            _ ≤ (n - j) * Nat.descFactorial n j :=
                  Nat.mul_le_mul h2m (ih (Nat.le_of_succ_le hjk))
    have hd := hdesc k le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose] at hd
    have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
    apply Nat.le_of_mul_le_mul_left _ hfac_pos
    linarith

private theorem two_rpow_pow (a : ℝ) (t : ℕ) :
    ((2 : ℝ) ^ a) ^ t = (2 : ℝ) ^ (a * (t : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private theorem le_two_rpow_div_of_pow_le {x b : ℝ} {t : ℕ}
    (_hx : 0 ≤ x) (ht : 0 < t) (h : x ^ t ≤ (2 : ℝ) ^ b) :
    x ≤ (2 : ℝ) ^ (b / (t : ℝ)) := by
  by_contra hlt
  have hgt : (2 : ℝ) ^ (b / (t : ℝ)) < x := lt_of_not_ge hlt
  have ht_r : (t : ℝ) ≠ 0 := by positivity
  have hp := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt ht)
  rw [two_rpow_pow, div_mul_cancel₀ b ht_r] at hp
  linarith

/-- **Repaired `Lemma 9` (General `σ ∈ [0, 1)` Form, `Yu & Zhan 2024`, §3.1):**
For all `σ ∈ [0, 1)`, `1 ≤ k`, `2 * k ≤ n` with `2 ≤ (1 - σ) * k`, and every rectangle
`X_set ×ˢ Y_set ⊆ [n]^{(k)} × [n]^{(k)}` satisfying `|X_set|, |Y_set| ≥ C(n, k) * 2^{-σ k}`,
setting integer `t = ⌈2n / ((1 - σ) k)⌉` yields
`ρ(X_set × Y_set)^t ≤ 2^{(σ - 1) k} + 2^{-n} ≤ 2^{(σ - 1) k / 2}` and
`ρ(X_set × Y_set) ≤ 2^{-(1 - σ) k / (2 t)}`. -/
theorem yz24_lemma9_disjoint_density_general {n k : ℕ} {σ : ℝ}
    {X_set Y_set : Finset (KSet n k)}
    (hk_pos : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hσk : 2 ≤ (1 - σ) * (k : ℝ))
    (hX_lb : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) ≤ (X_set.card : ℝ))
    (hY_lb : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) ≤ (Y_set.card : ℝ)) :
    let t : ℕ := Nat.ceil ((2 * (n : ℝ)) / ((1 - σ) * (k : ℝ)))
    0 < t ∧
    rectDisjointDensity X_set Y_set ^ t ≤
      (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) + (2 : ℝ) ^ (-(n : ℝ)) ∧
    rectDisjointDensity X_set Y_set ^ t ≤
      (2 : ℝ) ^ (((σ - 1) * (k : ℝ)) / 2) ∧
    rectDisjointDensity X_set Y_set ≤
      (2 : ℝ) ^ (-(((1 - σ) * (k : ℝ)) / (2 * (t : ℝ)))) := by
  intro t
  have hn_pos : 0 < n := by omega
  have hcnk_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hX_pos_r : (0 : ℝ) < (X_set.card : ℝ) := lt_of_lt_of_le (by positivity) hX_lb
  have hY_pos_r : (0 : ℝ) < (Y_set.card : ℝ) := lt_of_lt_of_le (by positivity) hY_lb
  have hX_ne : X_set.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX_pos_r)
  have hY_ne : Y_set.Nonempty := Finset.card_pos.mp (by exact_mod_cast hY_pos_r)
  haveI : Nonempty X_set := hX_ne.to_subtype
  have ht_arg_pos : 0 < (2 * (n : ℝ)) / ((1 - σ) * (k : ℝ)) := by
    have h1 : 0 < 1 - σ := by linarith
    positivity
  have ht_pos : 0 < t := Nat.ceil_pos.mpr ht_arg_pos
  -- Sample space `Ω = Fin t → X_set` of `t` independent uniform draws from `X_set`.
  let Ω := Fin t → X_set
  let unionOf (ω : Ω) : Finset (Fin n) := Finset.univ.biUnion fun j : Fin t => (ω j).1.1
  let survCount (ω : Ω) : ℕ :=
    (Y_set.filter fun Y => Disjoint (unionOf ω) Y.1).card
  -- Step 1: Lower bound `∑ ω, survCount ω ≥ |Y_set| * |X_set|^t * ρ(R)^t` (Eq. `(3)`).
  have hsum_surv_eq :
      (∑ ω : Ω, (survCount ω : ℝ)) =
        ∑ Y ∈ Y_set, ((X_set.filter fun X => Disjoint X.1 Y.1).card : ℝ) ^ t := by
    have hnat_eq :
        (∑ ω : Ω, survCount ω) =
          ∑ Y ∈ Y_set, ((X_set.filter fun X => Disjoint X.1 Y.1).card) ^ t := by
      dsimp only [survCount]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [← Finset.card_filter, ← Finset.card_filter]
      have hdisj_iff : ∀ ω : Ω, Disjoint (unionOf ω) Y.1 ↔ ∀ j : Fin t, Disjoint (ω j).1.1 Y.1 := by
        intro ω
        simp [unionOf, Finset.disjoint_biUnion_left]
      let GoodX := X_set.filter fun X => Disjoint X.1 Y.1
      have hset :
          (Finset.univ.filter fun ω : Ω => Disjoint (unionOf ω) Y.1) =
            (Finset.univ.filter fun ω : Ω => ∀ j : Fin t, (ω j).1 ∈ GoodX) := by
        ext ω
        simp [hdisj_iff, GoodX]
      rw [hset, ← Fintype.card_coe]
      let eqv : {ω : Ω // ω ∈ Finset.univ.filter fun ω : Ω => ∀ j : Fin t, (ω j).1 ∈ GoodX} ≃
          (Fin t → GoodX) :=
        { toFun := fun ω j => ⟨(ω.1 j).1, (Finset.mem_filter.mp ω.2).2 j⟩
          invFun := fun g =>
            ⟨fun j => ⟨(g j).1, (Finset.mem_filter.mp (g j).2).1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (g j).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact_mod_cast hnat_eq
  have hrect_sum :
      ∑ Y ∈ Y_set, ((X_set.filter fun X => Disjoint X.1 Y.1).card : ℝ) =
        (((X_set ×ˢ Y_set).filter fun p => Disjoint p.1.1 p.2.1).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp_rw [Finset.card_filter]
    rw [Finset.sum_product_right]
  have hEq3 :
      (Y_set.card : ℝ) * (X_set.card : ℝ) ^ t * rectDisjointDensity X_set Y_set ^ t ≤
        ∑ ω : Ω, (survCount ω : ℝ) := by
    have hj := sum_pow_le_card_pow_mul_sum Y_set
      (fun Y => ((X_set.filter fun X => Disjoint X.1 Y.1).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) ht_pos
    rw [hrect_sum, ← hsum_surv_eq] at hj
    unfold rectDisjointDensity
    rw [div_pow, Nat.cast_mul, mul_pow]
    have hden_pos : (0 : ℝ) < (X_set.card : ℝ) ^ t * (Y_set.card : ℝ) ^ t := by positivity
    have hY_pow : (Y_set.card : ℝ) * (Y_set.card : ℝ) ^ (t - 1) = (Y_set.card : ℝ) ^ t := by
      rw [← pow_succ', Nat.sub_add_cancel ht_pos]
    calc
      (Y_set.card : ℝ) * (X_set.card : ℝ) ^ t *
          ((((X_set ×ˢ Y_set).filter fun p => Disjoint p.1.1 p.2.1).card : ℝ) ^ t /
            ((X_set.card : ℝ) ^ t * (Y_set.card : ℝ) ^ t))
          = (((X_set ×ˢ Y_set).filter fun p => Disjoint p.1.1 p.2.1).card : ℝ) ^ t /
              (Y_set.card : ℝ) ^ (t - 1) := by
            have hX0 : (X_set.card : ℝ) ^ t ≠ 0 := by positivity
            have hY0 : (Y_set.card : ℝ) ^ (t - 1) ≠ 0 := by positivity
            have hY1 : (Y_set.card : ℝ) ≠ 0 := ne_of_gt hY_pos_r
            rw [← hY_pow]
            field_simp
      _ ≤ ∑ ω : Ω, (survCount ω : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            linarith
  -- Step 2: Bound `Nat.choose (n / 2) k` against `|X_set|` and `|Y_set|`.
  have hhalf_le_cnk : (Nat.choose (n / 2) k : ℝ) ≤ (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
    have hnat : (2 : ℝ) ^ k * (Nat.choose (n / 2) k : ℝ) ≤ (Nat.choose n k : ℝ) := by
      exact_mod_cast two_pow_mul_choose_half_le n k
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hhalf_le_Y : (Nat.choose (n / 2) k : ℝ) ≤ (Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) := by
    have hY' : (Nat.choose n k : ℝ) ≤ (Y_set.card : ℝ) * (2 : ℝ) ^ (σ * (k : ℝ)) := by
      have h1 : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) * (2 : ℝ) ^ (σ * (k : ℝ)) ≤
          (Y_set.card : ℝ) * (2 : ℝ) ^ (σ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hY_lb (by positivity)
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h1
      simpa [neg_mul] using h1
    calc
      (Nat.choose (n / 2) k : ℝ) ≤ (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := hhalf_le_cnk
      _ ≤ ((Y_set.card : ℝ) * (2 : ℝ) ^ (σ * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right hY' (by positivity)
      _ = (Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
  have hhalf_le_X : (Nat.choose (n / 2) k : ℝ) ≤ (X_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) := by
    have hX' : (Nat.choose n k : ℝ) ≤ (X_set.card : ℝ) * (2 : ℝ) ^ (σ * (k : ℝ)) := by
      have h1 : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) * (2 : ℝ) ^ (σ * (k : ℝ)) ≤
          (X_set.card : ℝ) * (2 : ℝ) ^ (σ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hX_lb (by positivity)
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h1
      simpa [neg_mul] using h1
    calc
      (Nat.choose (n / 2) k : ℝ) ≤ (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := hhalf_le_cnk
      _ ≤ ((X_set.card : ℝ) * (2 : ℝ) ^ (σ * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right hX' (by positivity)
      _ = (X_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
  -- Step 3: Split `Ω` at `n / 2 < (unionOf ω).card` vs `(unionOf ω).card ≤ n / 2` (works for odd & even `n`!).
  have hsurv_good : ∀ ω : Ω, n / 2 < (unionOf ω).card →
      survCount ω ≤ Nat.choose (n / 2) k := by
    intro ω hbig
    dsimp only [survCount]
    have hsub : (Y_set.filter fun Y => Disjoint (unionOf ω) Y.1).image Subtype.val ⊆
        ((unionOf ω)ᶜ).powersetCard k := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨Y, hY, rfl⟩
      have hd := (Finset.mem_filter.mp hY).2
      refine Finset.mem_powersetCard.mpr ⟨?_, Y.2⟩
      intro x hxY
      exact Finset.mem_compl.mpr fun hxU => Finset.disjoint_left.mp hd hxU hxY
    have hinj : Set.InjOn (Subtype.val : KSet n k → Finset (Fin n))
        ↑(Y_set.filter fun Y => Disjoint (unionOf ω) Y.1) :=
      fun _ _ _ _ h => Subtype.ext h
    rw [← Finset.card_image_of_injOn hinj]
    calc
      ((Y_set.filter fun Y => Disjoint (unionOf ω) Y.1).image Subtype.val).card
          ≤ (((unionOf ω)ᶜ).powersetCard k).card := Finset.card_le_card hsub
      _ = Nat.choose ((unionOf ω)ᶜ).card k := Finset.card_powersetCard k _
      _ ≤ Nat.choose (n / 2) k := by
            refine Nat.choose_le_choose k ?_
            rw [Finset.card_compl, Fintype.card_fin]
            omega
  let SmallUnion : Finset Ω := Finset.univ.filter fun ω : Ω => (unionOf ω).card ≤ n / 2
  have hSmallUnion_card :
      SmallUnion.card ≤ Nat.choose n (n / 2) * (Nat.choose (n / 2) k) ^ t := by
    let HalfSets := (Finset.univ : Finset (Fin n)).powersetCard (n / 2)
    let SliceW (W : Finset (Fin n)) : Finset Ω :=
      Finset.univ.filter fun ω : Ω => ∀ j : Fin t, (ω j).1.1 ⊆ W
    have hcov : SmallUnion ⊆ HalfSets.biUnion SliceW := by
      intro ω hω
      have hle : (unionOf ω).card ≤ n / 2 := (Finset.mem_filter.mp hω).2
      obtain ⟨W, hUW, hWcard⟩ := Finset.exists_superset_card_eq (s := unionOf ω) hle
        (by rw [Fintype.card_fin]; exact Nat.div_le_self n 2)
      refine Finset.mem_biUnion.mpr
        ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, hWcard⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
      exact (Finset.subset_biUnion_of_mem (fun i : Fin t => (ω i).1.1) (Finset.mem_univ j)).trans hUW
    have hSliceW_le : ∀ W ∈ HalfSets, (SliceW W).card ≤ (Nat.choose (n / 2) k) ^ t := by
      intro W hW
      have hWcard : W.card = n / 2 := (Finset.mem_powersetCard.mp hW).2
      let XW := X_set.filter fun X => X.1 ⊆ W
      have hXW_le : XW.card ≤ Nat.choose (n / 2) k := by
        have hinj : Set.InjOn (Subtype.val : KSet n k → Finset (Fin n)) ↑XW :=
          fun _ _ _ _ h => Subtype.ext h
        have hsub : XW.image Subtype.val ⊆ W.powersetCard k := by
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨X, hX, rfl⟩
          exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hX).2, X.2⟩
        rw [← Finset.card_image_of_injOn hinj, ← hWcard, ← Finset.card_powersetCard]
        exact Finset.card_le_card hsub
      have hSlice_eq : (SliceW W).card = XW.card ^ t := by
        rw [← Fintype.card_coe]
        let eqv : {ω : Ω // ω ∈ SliceW W} ≃ (Fin t → XW) :=
          { toFun := fun ω j =>
              ⟨(ω.1 j).1, Finset.mem_filter.mpr ⟨(ω.1 j).2, (Finset.mem_filter.mp ω.2).2 j⟩⟩
            invFun := fun g =>
              ⟨fun j => ⟨(g j).1, (Finset.mem_filter.mp (g j).2).1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                 fun j => (Finset.mem_filter.mp (g j).2).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [hSlice_eq]
      exact Nat.pow_le_pow_left hXW_le t
    calc
      SmallUnion.card ≤ (HalfSets.biUnion SliceW).card := Finset.card_le_card hcov
      _ ≤ ∑ W ∈ HalfSets, (SliceW W).card := Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ HalfSets, (Nat.choose (n / 2) k) ^ t := Finset.sum_le_sum hSliceW_le
      _ = HalfSets.card * (Nat.choose (n / 2) k) ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose n (n / 2) * (Nat.choose (n / 2) k) ^ t := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Step 4: Upper bound `∑ ω, survCount ω` (Eq. `(4)`).
  have hEq4 :
      (∑ ω : Ω, (survCount ω : ℝ)) ≤
        (Y_set.card : ℝ) * (X_set.card : ℝ) ^ t *
          ((2 : ℝ) ^ ((σ - 1) * (k : ℝ)) + (2 : ℝ) ^ ((n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ))) := by
    have hpt : ∀ ω : Ω,
        (survCount ω : ℝ) ≤
          (Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) +
            if ω ∈ SmallUnion then (Y_set.card : ℝ) else 0 := by
      intro ω
      by_cases hsm : ω ∈ SmallUnion
      · simp only [hsm, ↓reduceIte]
        have hle : survCount ω ≤ Y_set.card := Finset.card_filter_le _ _
        have hle_r : (survCount ω : ℝ) ≤ (Y_set.card : ℝ) := by exact_mod_cast hle
        have hnn : 0 ≤ (Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) := by positivity
        linarith
      · simp only [hsm, ↓reduceIte, add_zero]
        have hbig : n / 2 < (unionOf ω).card := by
          have hnot : ¬((unionOf ω).card ≤ n / 2) := fun h =>
            hsm (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩)
          omega
        have hg : (survCount ω : ℝ) ≤ (Nat.choose (n / 2) k : ℝ) := by
          exact_mod_cast hsurv_good ω hbig
        exact hg.trans hhalf_le_Y
    have hcard_Ω : (Fintype.card Ω : ℝ) = (X_set.card : ℝ) ^ t := by
      dsimp only [Ω]
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    have hch_2n : (Nat.choose n (n / 2) : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : Nat.choose n (n / 2) ≤ 2 ^ n := by
        rw [← Nat.sum_range_choose n]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n 2)))
      exact_mod_cast hnat
    have hSmall_r :
        (SmallUnion.card : ℝ) ≤
          (X_set.card : ℝ) ^ t * (2 : ℝ) ^ ((n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ)) := by
      have hc_r : (SmallUnion.card : ℝ) ≤
          (Nat.choose n (n / 2) : ℝ) * ((Nat.choose (n / 2) k : ℝ) ^ t) := by
        exact_mod_cast hSmallUnion_card
      calc
        (SmallUnion.card : ℝ)
            ≤ (Nat.choose n (n / 2) : ℝ) * ((Nat.choose (n / 2) k : ℝ) ^ t) := hc_r
        _ ≤ (2 : ℝ) ^ (n : ℝ) * (((X_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ))) ^ t) := by
              refine mul_le_mul hch_2n ?_ (by positivity) (by positivity)
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) hhalf_le_X t
        _ = (X_set.card : ℝ) ^ t * (2 : ℝ) ^ ((n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ)) := by
              rw [mul_pow, two_rpow_pow, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              ring
    calc
      ∑ ω : Ω, (survCount ω : ℝ)
          ≤ ∑ ω : Ω, ((Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) +
              if ω ∈ SmallUnion then (Y_set.card : ℝ) else 0) :=
            Finset.sum_le_sum fun ω _ => hpt ω
      _ = (Fintype.card Ω : ℝ) * ((Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ))) +
            (SmallUnion.card : ℝ) * (Y_set.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_filter]
            have hsub : Finset.univ.filter (fun ω : Ω => ω ∈ SmallUnion) = SmallUnion := by
              ext ω; simp
            rw [hsub, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X_set.card : ℝ) ^ t * ((Y_set.card : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ))) +
            ((X_set.card : ℝ) ^ t * (2 : ℝ) ^ ((n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ))) *
              (Y_set.card : ℝ) := by
            rw [hcard_Ω]
            linarith [mul_le_mul_of_nonneg_right hSmall_r (le_of_lt hY_pos_r)]
      _ = (Y_set.card : ℝ) * (X_set.card : ℝ) ^ t *
            ((2 : ℝ) ^ ((σ - 1) * (k : ℝ)) + (2 : ℝ) ^ ((n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ))) := by
            ring
  -- Step 5: Combine Eq. `(3)` and Eq. `(4)` at `t = ⌈2n / ((1 - σ) k)⌉`.
  have hYX_pos : (0 : ℝ) < (Y_set.card : ℝ) * (X_set.card : ℝ) ^ t := by positivity
  have hrho_t_raw :
      rectDisjointDensity X_set Y_set ^ t ≤
        (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) + (2 : ℝ) ^ ((n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ)) :=
    le_of_mul_le_mul_left (hEq3.trans hEq4) hYX_pos
  have ht_ge : 2 * (n : ℝ) ≤ (1 - σ) * (k : ℝ) * (t : ℝ) := by
    have hceil : (2 * (n : ℝ)) / ((1 - σ) * (k : ℝ)) ≤ (t : ℝ) := Nat.le_ceil _
    have hden : 0 < (1 - σ) * (k : ℝ) := by linarith
    have hm := (div_le_iff₀ hden).mp hceil
    linarith
  have hexp_n : (n : ℝ) + (σ - 1) * (k : ℝ) * (t : ℝ) ≤ -(n : ℝ) := by linarith
  have hrho_t_1 :
      rectDisjointDensity X_set Y_set ^ t ≤
        (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) + (2 : ℝ) ^ (-(n : ℝ)) := by
    refine hrho_t_raw.trans (add_le_add le_rfl ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_n
  have h_neg_n_le : -(n : ℝ) ≤ (σ - 1) * (k : ℝ) := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
    have h1 : (1 - σ) * (k : ℝ) ≤ 1 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
    linarith
  have hrho_t_2 :
      rectDisjointDensity X_set Y_set ^ t ≤ (2 : ℝ) ^ (((σ - 1) * (k : ℝ)) / 2) := by
    have h2neg : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h_neg_n_le
    calc
      rectDisjointDensity X_set Y_set ^ t
          ≤ (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) + (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) :=
            hrho_t_1.trans (add_le_add le_rfl h2neg)
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((σ - 1) * (k : ℝ)) := by
            rw [Real.rpow_one]
            ring
      _ = (2 : ℝ) ^ (1 + (σ - 1) * (k : ℝ)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (((σ - 1) * (k : ℝ)) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hrho_nn : 0 ≤ rectDisjointDensity X_set Y_set := by
    unfold rectDisjointDensity
    positivity
  have hrho_root :
      rectDisjointDensity X_set Y_set ≤
        (2 : ℝ) ^ (-(((1 - σ) * (k : ℝ)) / (2 * (t : ℝ)))) := by
    have hr := le_two_rpow_div_of_pow_le hrho_nn ht_pos hrho_t_2
    refine hr.trans_eq ?_
    congr 1
    ring
  exact ⟨ht_pos, hrho_t_1, hrho_t_2, hrho_root⟩

/-- **Repaired `Lemma 9` (`σ = 1 / 2` Specialization, `Yu & Zhan 2024`, §3.1):**
For all `4 ≤ k` with `2 * k ≤ n` and every rectangle `X_set ×ˢ Y_set` satisfying
`|X_set|, |Y_set| ≥ C(n, k) * 2^{-k / 2}`,
`rectDisjointDensity X_set Y_set ≤ 2^{-k^2 / (20 n)}`. -/
theorem yz24_lemma9_disjoint_density_half {n k : ℕ}
    {X_set Y_set : Finset (KSet n k)}
    (hk4 : 4 ≤ k) (h2k : 2 * k ≤ n)
    (hX_lb : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (X_set.card : ℝ))
    (hY_lb : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (Y_set.card : ℝ)) :
    rectDisjointDensity X_set Y_set ≤ (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (20 * (n : ℝ))) := by
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by omega
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hn_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
  have hX' : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) ≤ (X_set.card : ℝ) := by
    convert hX_lb using 3
    ring
  have hY' : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) ≤ (Y_set.card : ℝ) := by
    convert hY_lb using 3
    ring
  have hgen := yz24_lemma9_disjoint_density_general (by omega : 1 ≤ k) h2k
    (σ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by linarith) hX' hY'
  let t : ℕ := Nat.ceil ((2 * (n : ℝ)) / ((1 - (1 / 2 : ℝ)) * (k : ℝ)))
  have ht_pos : 0 < t := hgen.1
  have hrho_le : rectDisjointDensity X_set Y_set ≤
      (2 : ℝ) ^ (-(((1 - (1 / 2 : ℝ)) * (k : ℝ)) / (2 * (t : ℝ)))) := hgen.2.2.2
  refine hrho_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  -- Bound `t = ⌈4n / k⌉ < 4n / k + 1 ≤ 5n / k`.
  have ht_ub : (t : ℝ) ≤ (5 * (n : ℝ)) / (k : ℝ) := by
    have h4nk : (2 * (n : ℝ)) / ((1 - (1 / 2 : ℝ)) * (k : ℝ)) = (4 * (n : ℝ)) / (k : ℝ) := by
      ring
    have hpos_arg : 0 < (2 * (n : ℝ)) / ((1 - (1 / 2 : ℝ)) * (k : ℝ)) := by
      rw [h4nk]
      positivity
    have hlt1 : (t : ℝ) < (2 * (n : ℝ)) / ((1 - (1 / 2 : ℝ)) * (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt hpos_arg)
    rw [h4nk] at hlt1
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div (by positivity)).mpr (by linarith)
    have hsum : (4 * (n : ℝ)) / (k : ℝ) + (n : ℝ) / (k : ℝ) = (5 * (n : ℝ)) / (k : ℝ) := by ring
    linarith
  have hfrac_ge :
      ((k : ℝ) ^ 2) / (20 * (n : ℝ)) ≤ ((1 - (1 / 2 : ℝ)) * (k : ℝ)) / (2 * (t : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (k : ℝ) * (t : ℝ) ≤ 5 * (n : ℝ) := (le_div_iff₀' (by positivity)).mp ht_ub
    nlinarith
  rw [neg_div]
  exact neg_le_neg hfrac_ge

/-! ## Section 3: Point-Mass-Safe `2 ⌈log₂ N⌉` Uniform Decomposition (`Lemma 10`) -/

/-- Exact `L`-bit binary expansion of any natural number `q < 2 ^ L`. -/
private theorem nat_eq_sum_testBit (L : ℕ) :
    ∀ {q : ℕ}, q < 2 ^ L → q = ∑ j : Fin L, if q.testBit j.1 then 2 ^ j.1 else 0 := by
  induction L with
  | zero =>
      intro q hq
      simp only [pow_zero] at hq
      have h0 : q = 0 := by omega
      subst h0
      simp
  | succ L ih =>
      intro q hq
      rw [Fin.sum_univ_succ]
      have hdiv : q / 2 < 2 ^ L := by
        rw [pow_succ'] at hq
        omega
      have hhi := ih hdiv
      have hbit0 : (if q.testBit 0 then 2 ^ 0 else 0) = q % 2 := by
        rw [Nat.testBit_zero]
        have hrem : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
        rcases hrem with h0 | h1
        · simp [h0]
        · simp [h1]
      have hshift :
          (∑ j : Fin L, if q.testBit (Fin.succ j).1 then 2 ^ (Fin.succ j).1 else 0) =
            2 * ∑ j : Fin L, if (q / 2).testBit j.1 then 2 ^ j.1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if q.testBit (j.1 + 1) then 2 ^ (j.1 + 1) else 0) =
          2 * (if (q / 2).testBit j.1 then 2 ^ j.1 else 0)
        rw [Nat.testBit_succ]
        split_ifs
        · rw [pow_succ']
        · simp
      rw [Fin.val_zero, hbit0, hshift, ← hhi]
      omega

/-- **Repaired `Lemma 10` — Point-Mass-Safe Uniform Mixture Decomposition (`Yu & Zhan 2024`, §3.1):**
For every finite nonempty universe `α` of cardinality `N = Fintype.card α` and every probability
distribution `D : FinProb α`, there exist `m = 2 * Nat.clog 2 N + 1` nonempty subsets
`S : Fin m → Finset α` and a mixture weight law `w : FinProb (Fin m)` such that
`Δ(D, ∑_i w_i Unif(S_i)) < 1 / N` (and in particular `≤ 1 / N`). -/
theorem yz24_lemma10_uniform_decomposition {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (D : FinProb α) :
    let m : ℕ := 2 * Nat.clog 2 (Fintype.card α) + 1
    ∃ (S : Fin m → Finset α) (hS : ∀ i : Fin m, (S i).Nonempty) (w : FinProb (Fin m)),
      tvDist D (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))) <
        1 / (Fintype.card α : ℝ) ∧
      tvDist D (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))) ≤
        1 / (Fintype.card α : ℝ) := by
  intro m
  let N : ℕ := Fintype.card α
  let L : ℕ := 2 * Nat.clog 2 N
  have hN_pos : 0 < N := Fintype.card_pos
  have hinvN_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  suffices hstrict :
      ∃ (S : Fin (L + 1) → Finset α) (hS : ∀ i : Fin (L + 1), (S i).Nonempty)
        (w : FinProb (Fin (L + 1))),
        tvDist D (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))) < 1 / (N : ℝ) by
    rcases hstrict with ⟨S, hS, w, hlt⟩
    exact ⟨S, hS, w, hlt, le_of_lt hlt⟩
  by_cases hpt : ∃ x₀ : α, D.pmf x₀ = 1
  · -- Case 1 (Point Mass): `D = Unif({x₀})`, error is `0 < 1 / N`.
    rcases hpt with ⟨x₀, hx₀⟩
    let S : Fin (L + 1) → Finset α := fun i =>
      if i = 0 then {x₀} else Finset.univ
    have hS : ∀ i : Fin (L + 1), (S i).Nonempty := fun i => by
      dsimp only [S]
      split_ifs
      · exact Finset.singleton_nonempty x₀
      · exact Finset.univ_nonempty
    let w : FinProb (Fin (L + 1)) := FinProb.point 0
    refine ⟨S, hS, w, ?_⟩
    have hD_eq : FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i)) = D := by
      ext x
      dsimp only [FinProb.mix, w, FinProb.point]
      rw [Finset.sum_eq_single 0 (fun i _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ 0) h)]
      simp only [↓reduceIte, one_mul, S, FinProb.unifSet, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, inv_one]
      by_cases hx : x = x₀
      · subst hx
        simp [hx₀]
      · simp only [hx, ↓reduceIte]
        have hpair : D.pmf x₀ + D.pmf x ≤ 1 := by
          have hsub : ({x₀, x} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
          calc
            D.pmf x₀ + D.pmf x
                = ∑ y ∈ ({x₀, x} : Finset α), D.pmf y :=
                  (Finset.sum_pair (Ne.symm hx)).symm
            _ ≤ ∑ y : α, D.pmf y :=
                  Finset.sum_le_univ_sum_of_nonneg fun y => D.nonneg y
            _ = 1 := D.sum_one
        linarith [D.nonneg x]
    rw [hD_eq, tvDist_self]
    exact hinvN_pos
  · -- Case 2 (No Point Mass): `∀ x, D.pmf x < 1`, hence `N ≥ 2` and `q x = ⌊2^L D(x)⌋ < 2^L`.
    have hlt1 : ∀ x : α, D.pmf x < 1 := fun x =>
      lt_of_le_of_ne (D.pmf_le_one x) fun heq => hpt ⟨x, heq⟩
    let q : α → ℕ := fun x => Nat.floor ((2 : ℝ) ^ L * D.pmf x)
    have hq_lt : ∀ x : α, q x < 2 ^ L := by
      intro x
      have hnn : 0 ≤ (2 : ℝ) ^ L * D.pmf x := mul_nonneg (by positivity) (D.nonneg x)
      refine (Nat.floor_lt hnn).mpr ?_
      push_cast
      calc
        (2 : ℝ) ^ L * D.pmf x < (2 : ℝ) ^ L * 1 :=
          mul_lt_mul_of_pos_left (hlt1 x) (by positivity)
        _ = (2 : ℝ) ^ L := mul_one _
    have hq_le : ∀ x : α, (q x : ℝ) / (2 : ℝ) ^ L ≤ D.pmf x := by
      intro x
      rw [div_le_iff₀ (by positivity)]
      have hfl := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L) (D.nonneg x))
      linarith
    have hq_gt : ∀ x : α, D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L < 1 / (2 : ℝ) ^ L := by
      intro x
      have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ L * D.pmf x)
      have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ h2L]
      linarith
    let B : Fin L → Finset α := fun j => Finset.univ.filter fun x : α => (q x).testBit j.1 = true
    let S : Fin (L + 1) → Finset α := Fin.lastCases Finset.univ fun j =>
      if (B j).Nonempty then B j else Finset.univ
    have hS : ∀ i : Fin (L + 1), (S i).Nonempty := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp only [S]
        rw [Fin.lastCases_last]
        exact Finset.univ_nonempty
      · dsimp only [S]
        rw [Fin.lastCases_castSucc]
        split_ifs with hne
        · exact hne
        · exact Finset.univ_nonempty
    let wBit : Fin L → ℝ := fun j => ((B j).card : ℝ) * ((2 : ℝ) ^ j.1 / (2 : ℝ) ^ L)
    have hbit_sum_x : ∀ x : α,
        (∑ j : Fin L, wBit j * (FinProb.unifSet (S j.castSucc) (hS j.castSucc)).pmf x) =
          (q x : ℝ) / (2 : ℝ) ^ L := by
      intro x
      have hper_j : ∀ j : Fin L,
          wBit j * (FinProb.unifSet (S j.castSucc) (hS j.castSucc)).pmf x =
            (if (q x).testBit j.1 then ((2 ^ j.1 : ℕ) : ℝ) else 0) / (2 : ℝ) ^ L := by
        intro j
        dsimp only [wBit, FinProb.unifSet, S]
        simp only [Fin.lastCases_castSucc]
        by_cases hne : (B j).Nonempty
        · simp only [hne, ↓reduceIte]
          have hc0 : ((B j).card : ℝ) ≠ 0 := by
            exact_mod_cast (Finset.card_pos.mpr hne).ne'
          by_cases hxB : x ∈ B j
          · have htb : (q x).testBit j.1 = true := (Finset.mem_filter.mp hxB).2
            simp only [hxB, htb, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
          · have htb : (q x).testBit j.1 = false := by
              cases h : (q x).testBit j.1
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩) hxB
            simp [hxB, htb]
        · have hemp : B j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have htb : (q x).testBit j.1 = false := by
            cases h : (q x).testBit j.1
            · rfl
            · have hm : x ∈ B j := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
              rw [hemp] at hm
              exact absurd hm (Finset.notMem_empty x)
          simp [hne, hemp, htb]
      simp_rw [hper_j, ← Finset.sum_div]
      congr 1
      have hexp := nat_eq_sum_testBit L (hq_lt x)
      have hcast : (q x : ℝ) = ((∑ j : Fin L, if (q x).testBit j.1 then 2 ^ j.1 else 0 : ℕ) : ℝ) :=
        congrArg Nat.cast hexp
      rw [hcast, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hwBit_sum_eq :
        ∑ j : Fin L, wBit j = ∑ x : α, (q x : ℝ) / (2 : ℝ) ^ L := by
      calc
        ∑ j : Fin L, wBit j
            = ∑ j : Fin L, wBit j *
                ∑ x : α, (FinProb.unifSet (S j.castSucc) (hS j.castSucc)).pmf x := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [(FinProb.unifSet _ _).sum_one, mul_one]
        _ = ∑ x : α, ∑ j : Fin L,
              wBit j * (FinProb.unifSet (S j.castSucc) (hS j.castSucc)).pmf x := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ = ∑ x : α, (q x : ℝ) / (2 : ℝ) ^ L :=
              Finset.sum_congr rfl fun x _ => hbit_sum_x x
    let pRem : ℝ := 1 - ∑ j : Fin L, wBit j
    have hpRem_eq : pRem = ∑ x : α, (D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) := by
      dsimp only [pRem]
      rw [hwBit_sum_eq, Finset.sum_sub_distrib, D.sum_one]
    have hpRem_nn : 0 ≤ pRem := by
      rw [hpRem_eq]
      exact Finset.sum_nonneg fun x _ => sub_nonneg.mpr (hq_le x)
    have hpRem_lt : pRem < 1 / (N : ℝ) := by
      have hsum_lt : ∑ x : α, (D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) <
          ∑ _x : α, (1 / (2 : ℝ) ^ L) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hq_gt x
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at hsum_lt
      have hpow_clog : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide : 1 < 2) N
      have hN2_le : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by
        have hnat : N ^ 2 ≤ 2 ^ L := by
          dsimp only [L]
          rw [mul_comm 2 (Nat.clog 2 N), pow_mul]
          exact Nat.pow_le_pow_left hpow_clog 2
        exact_mod_cast hnat
      calc
        pRem < (N : ℝ) / (2 : ℝ) ^ L := by rwa [hpRem_eq]
        _ ≤ (N : ℝ) / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hN2_le
        _ = 1 / (N : ℝ) := by
              have hN0 : (N : ℝ) ≠ 0 := by positivity
              field_simp
    let w : FinProb (Fin (L + 1)) :=
      { pmf := Fin.lastCases pRem wBit
        nonneg := fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.lastCases_last]
            exact hpRem_nn
          · rw [Fin.lastCases_castSucc]
            dsimp only [wBit]
            positivity
        sum_one := by
          rw [Fin.sum_univ_castSucc]
          simp [pRem] }
    refine ⟨S, hS, w, ?_⟩
    have hmix_pmf : ∀ x : α,
        (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))).pmf x =
          (q x : ℝ) / (2 : ℝ) ^ L + pRem * (FinProb.unifUniv α).pmf x := by
      intro x
      dsimp only [FinProb.mix]
      rw [Fin.sum_univ_castSucc]
      have hcast_sum :
          (∑ j : Fin L,
            w.pmf j.castSucc * (FinProb.unifSet (S j.castSucc) (hS j.castSucc)).pmf x) =
            (q x : ℝ) / (2 : ℝ) ^ L := by
        simpa [w] using hbit_sum_x x
      have hlast :
          w.pmf (Fin.last L) * (FinProb.unifSet (S (Fin.last L)) (hS (Fin.last L))).pmf x =
            pRem * (FinProb.unifUniv α).pmf x := by
        dsimp only [w, S, FinProb.unifUniv]
        simp
      rw [hcast_sum, hlast, add_comm]
    have htv_le_pRem :
        tvDist D (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))) ≤ pRem := by
      unfold tvDist
      have hpt_abs : ∀ x : α,
          |D.pmf x - (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))).pmf x| ≤
            (D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) + pRem * (FinProb.unifUniv α).pmf x := by
        intro x
        rw [hmix_pmf x]
        have heq : D.pmf x - ((q x : ℝ) / (2 : ℝ) ^ L + pRem * (FinProb.unifUniv α).pmf x) =
            (D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) - pRem * (FinProb.unifUniv α).pmf x := by ring
        rw [heq]
        have ha : 0 ≤ D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L := sub_nonneg.mpr (hq_le x)
        have hb : 0 ≤ pRem * (FinProb.unifUniv α).pmf x :=
          mul_nonneg hpRem_nn ((FinProb.unifUniv α).nonneg x)
        calc
          |(D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) - pRem * (FinProb.unifUniv α).pmf x|
              ≤ |D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L| + |pRem * (FinProb.unifUniv α).pmf x| :=
                abs_sub _ _
          _ = (D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) + pRem * (FinProb.unifUniv α).pmf x := by
                rw [abs_of_nonneg ha, abs_of_nonneg hb]
      calc
        (1 / 2 : ℝ) *
            ∑ x : α, |D.pmf x - (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))).pmf x|
            ≤ (1 / 2 : ℝ) *
                ∑ x : α, ((D.pmf x - (q x : ℝ) / (2 : ℝ) ^ L) +
                  pRem * (FinProb.unifUniv α).pmf x) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt_abs x) (by norm_num)
        _ = (1 / 2 : ℝ) * (pRem + pRem * ∑ x : α, (FinProb.unifUniv α).pmf x) := by
              rw [Finset.sum_add_distrib, ← hpRem_eq, ← Finset.mul_sum]
        _ = pRem := by
              rw [(FinProb.unifUniv α).sum_one, mul_one]
              ring
    exact lt_of_le_of_lt htv_le_pRem hpRem_lt

/-- **Finite `N = 4` Witness for the `2 ⌈log₂ N⌉` Cutoff in `Lemma 10`:**
On `Fin 4` (`log₂ 4 = 2`), the probability vector `(3/16, 3/16, 3/16, 7/16)` sums to `1`, yet
truncating each mass to its first `log₂ 4 = 2` post-decimal binary bits `⌊2^2 d_x⌋ / 2^2` captures
only `1 / 4` of the mass and leaves residual tail `3 / 4 > 1 / 4 = 1 / N`, whereas `2 * log₂ 4 = 4`
bits leaves `0 ≤ 1 / 4`. -/
theorem lemma10_single_log_cutoff_insufficient_witness :
    let d : Fin 4 → ℚ := ![3 / 16, 3 / 16, 3 / 16, 7 / 16]
    (∑ x : Fin 4, d x = 1) ∧
    (1 - ∑ x : Fin 4, ((Nat.floor (2 ^ 2 * d x) : ℚ) / 2 ^ 2) = 3 / 4) ∧
    ((3 / 4 : ℚ) > 1 / 4) ∧
    (1 - ∑ x : Fin 4, ((Nat.floor (2 ^ 4 * d x) : ℚ) / 2 ^ 4) = 0) := by
  dsimp only
  have hf3 : Nat.floor (3 / 4 : ℚ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hf7 : Nat.floor (7 / 4 : ℚ) = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hf3' : Nat.floor (3 : ℚ) = 3 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hf7' : Nat.floor (7 : ℚ) = 7 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [Fin.sum_univ_four]; norm_num
  · rw [Fin.sum_univ_four]; norm_num [hf3, hf7]
  · rw [Fin.sum_univ_four]; norm_num [hf3', hf7']

/-! ## Section 4: Repaired `Theorem 2` — `Ω(k)` Disjoint `k`-Set Sampling Lower Bound -/

/-- Binomial guard `2 ^ (k + 1) ≤ Nat.choose n k` for all `3 ≤ k` and `2 * k ≤ n`, justifying
`2 / Nat.choose n k ≤ 2^{-k}` in `Theorem 2` Eq. `(5)`. -/
theorem two_pow_succ_le_choose {n k : ℕ} (hk3 : 3 ≤ k) (h2k : 2 * k ≤ n) :
    2 ^ (k + 1) ≤ Nat.choose n k := by
  have hcentral : ∀ m : ℕ, 3 ≤ m → 2 ^ (m + 1) ≤ Nat.choose (2 * m) m := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := Nat.exists_eq_add_of_le' hm
    clear hm
    induction d with
    | zero => decide
    | succ d ih =>
        have hstep : Nat.choose (2 * (d + 4)) (d + 4) =
            2 * Nat.choose (2 * (d + 3) + 1) (d + 3) := by
          have habs := Nat.add_one_mul_choose_eq (2 * (d + 3) + 1) (d + 3)
          -- `(2*(d+3)+2) * choose (2*(d+3)+1) (d+3) = choose (2*(d+3)+2) (d+4) * (d+4)`
          have h1 : (d + 4) * Nat.choose (2 * (d + 4)) (d + 4) =
              (d + 4) * (2 * Nat.choose (2 * (d + 3) + 1) (d + 3)) := by
            have hrew : 2 * (d + 4) = (2 * (d + 3) + 1) + 1 := by omega
            have hrew2 : d + 4 = (d + 3) + 1 := by omega
            rw [hrew, hrew2]
            linarith
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 4) h1
        have hmon : Nat.choose (2 * (d + 3)) (d + 3) ≤
            Nat.choose (2 * (d + 3) + 1) (d + 3) :=
          Nat.choose_le_choose (d + 3) (Nat.le_succ _)
        calc
          2 ^ ((d + 4) + 1) = 2 * 2 ^ ((d + 3) + 1) := by ring
          _ ≤ 2 * Nat.choose (2 * (d + 3)) (d + 3) := Nat.mul_le_mul_left 2 ih
          _ ≤ 2 * Nat.choose (2 * (d + 3) + 1) (d + 3) := Nat.mul_le_mul_left 2 hmon
          _ = Nat.choose (2 * (d + 4)) (d + 4) := hstep.symm
  exact (hcentral k hk3).trans (Nat.choose_le_choose k h2k)

/-- Concrete witnesses at `k = 1, n = 2` and `k = 2, n = 4` showing `2 ^ (k + 1) > Nat.choose n k`
when `k < 3` (hence `2 / C(n, k) > 2^{-k}`). -/
theorem choose_lt_two_pow_succ_below_three_witness :
    Nat.choose 2 1 < 2 ^ (1 + 1) ∧
    Nat.choose 4 2 < 2 ^ (2 + 1) ∧
    2 ^ (3 + 1) ≤ Nat.choose 6 3 := by
  decide

/-- Concrete witness at `k = 20, n = 2 ^ 100` (`k < 2 log₂ n`) showing that the RHS
`1 - 2^{-k^2 / (20 n)} - M * 2^{-k / 2}` of `Theorem 2` Eq. `(6)` is strictly negative even at
`M = 1` when `k = o(log n)` (because `2^{-k^2 / (20 n)} + 2^{-k / 2} > 1`). -/
theorem theorem2_eq6_vacuous_below_log_witness :
    let k : ℝ := 20
    let n : ℝ := (2 : ℝ) ^ (100 : ℕ)
    1 - (2 : ℝ) ^ (-(k ^ 2) / (20 * n)) - 1 * (2 : ℝ) ^ (-k / 2) < 0 := by
  dsimp only
  have hgen : ∀ N : ℝ, (2 : ℝ) ^ (15 : ℕ) < N →
      1 - (2 : ℝ) ^ (-((20 : ℝ) ^ 2) / (20 * N)) - 1 * (2 : ℝ) ^ (-(20 : ℝ) / 2) < 0 := by
    intro N hN
    have hN_pos : 0 < N := lt_trans (by positivity) hN
    let x : ℝ := (20 : ℝ) ^ 2 / (20 * N)
    have hx_pos : 0 < x := by positivity
    have hx_lt : x < ((2 : ℝ) ^ (10 : ℕ))⁻¹ := by
      dsimp only [x]
      rw [div_lt_iff₀ (by positivity)]
      have h15 : (20 : ℝ) ^ 2 < ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (20 * (2 : ℝ) ^ (15 : ℕ)) := by norm_num
      have hmul : ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (20 * (2 : ℝ) ^ (15 : ℕ)) <
          ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (20 * N) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hN (by norm_num)) (by positivity)
      linarith
    have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hexp_lb : 1 - x * Real.log 2 ≤ Real.exp (-(x * Real.log 2)) := by
      linarith [Real.add_one_le_exp (-(x * Real.log 2))]
    have hrpow : (2 : ℝ) ^ (-((20 : ℝ) ^ 2) / (20 * N)) = Real.exp (-(x * Real.log 2)) := by
      rw [show -((20 : ℝ) ^ 2) / (20 * N) = -x by dsimp only [x]; ring,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have h2 : (2 : ℝ) ^ (-(20 : ℝ) / 2) = ((2 : ℝ) ^ (10 : ℕ))⁻¹ := by
      rw [show -(20 : ℝ) / 2 = -((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hrpow, h2]
    nlinarith
  exact hgen ((2 : ℝ) ^ (100 : ℕ)) (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide))

/-- Elementary polynomial-vs-exponential domination `70 * (q + 1) ^ 4 < 2 ^ q` for all `25 ≤ q`,
used to close `Theorem 2`'s rectangle-tail vs density-gap comparison for all `k ≥ 200`. -/
private theorem seventy_mul_succ_pow_four_lt_two_pow {q : ℕ} (hq : 25 ≤ q) :
    70 * (q + 1) ^ 4 < 2 ^ q := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 25 := Nat.exists_eq_add_of_le' hq
  clear hq
  induction d with
  | zero => decide
  | succ d ih =>
      have hstep : (d + 25 + 2) ^ 4 ≤ 2 * (d + 25 + 1) ^ 4 := by
        have hident :
            (d + 25 + 2) ^ 4 + (d ^ 4 + 100 * d ^ 3 + 3738 * d ^ 2 + 61876 * d + 382511) =
              2 * (d + 25 + 1) ^ 4 := by ring
        omega
      calc
        70 * (d + 1 + 25 + 1) ^ 4 = 70 * (d + 25 + 2) ^ 4 := by ring
        _ ≤ 70 * (2 * (d + 25 + 1) ^ 4) := Nat.mul_le_mul_left 70 hstep
        _ = 2 * (70 * (d + 25 + 1) ^ 4) := by ring
        _ < 2 * 2 ^ (d + 25) := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
        _ = 2 ^ (d + 1 + 25) := by ring

/-- Analytical tail-vs-gap bound for `Theorem 2`: for `max (24 log₂ n) 200 ≤ k`, `2 * k ≤ n`, and
`c ≤ k / 3`, the total small-rectangle and rounding tail `(2 ^ c * m_side ^ 2) * 2^{-k / 2} + 2^{-k}`
is strictly smaller than the large-rectangle density gap `2^{-k^2 / (40 n)} - 2^{-k^2 / (20 n)}`. -/
private theorem theorem2_numeric_tail_lt_gap {n k c : ℕ}
    (hk_lb : max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k : ℝ))
    (h2k : 2 * k ≤ n) (hc : c ≤ k / 3) :
    let m_side : ℕ := 2 * Nat.clog 2 (Nat.choose n k) + 1
    let ε : ℝ := (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (40 * (n : ℝ)))
    let rhoUB : ℝ := (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (20 * (n : ℝ)))
    ((2 ^ c * (m_side * m_side) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) + (2 : ℝ) ^ (-(k : ℝ)) <
      ε - rhoUB := by
  intro m_side ε rhoUB
  have hk200_r : (200 : ℝ) ≤ (k : ℝ) := (le_max_right _ _).trans hk_lb
  have hk200 : 200 ≤ k := by exact_mod_cast hk200_r
  have hlog_n_le : 24 * Real.logb 2 (n : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk_lb
  have hn_pos : 0 < n := by omega
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  have hn_le_2pow : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 24) := by
    have hlog : Real.logb 2 (n : ℝ) ≤ (k : ℝ) / 24 := by linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hlog
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hr
  have hclog_le : Nat.clog 2 (Nat.choose n k) ≤ k ^ 2 / 24 + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hcnk_le_nk : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : Nat.choose n k ≤ n ^ k := by
        calc
          Nat.choose n k ≤ Nat.choose n k * k.factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
          _ = Nat.descFactorial n k := by
                rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast hnat
    have hlt_exp : (k : ℝ) ^ 2 / 24 < ((k ^ 2 / 24 + 1 : ℕ) : ℝ) := by
      have h1 : k ^ 2 < (k ^ 2 / 24 + 1) * 24 := by
        rw [add_mul, one_mul, mul_comm (k ^ 2 / 24) 24]
        have hm := Nat.div_add_mod (k ^ 2) 24
        have hr := Nat.mod_lt (k ^ 2) (by decide : 0 < 24)
        omega
      have hr : (k : ℝ) ^ 2 < (((k ^ 2 / 24 + 1) * 24 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hr ⊢
      linarith
    have hreal : (Nat.choose n k : ℝ) ≤ ((2 ^ (k ^ 2 / 24 + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      calc
        (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k := hcnk_le_nk
        _ ≤ ((2 : ℝ) ^ ((k : ℝ) / 24)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_2pow k
        _ = (2 : ℝ) ^ ((k : ℝ) ^ 2 / 24) := by
              rw [two_rpow_pow]
              congr 1
              ring
        _ ≤ (2 : ℝ) ^ ((k ^ 2 / 24 + 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt_exp)
    exact_mod_cast hreal
  have hmside_le : (m_side : ℝ) ≤ (k : ℝ) ^ 2 / 11 := by
    have hnat : 11 * m_side ≤ k ^ 2 := by
      have hc1 : m_side ≤ 2 * (k ^ 2 / 24 + 1) + 1 := by
        dsimp only [m_side]
        omega
      have hd : (k ^ 2 / 24) * 24 ≤ k ^ 2 := Nat.div_mul_le_self (k ^ 2) 24
      nlinarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 11)]
    have hr : (11 : ℝ) * (m_side : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have htail_ub :
      ((2 ^ c * (m_side * m_side) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) + (2 : ℝ) ^ (-(k : ℝ)) ≤
        ((k : ℝ) ^ 4 / 121 + 1) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
    have hIdx_card :
        ((2 ^ c * (m_side * m_side) : ℕ) : ℝ) = (2 : ℝ) ^ (c : ℝ) * (m_side : ℝ) ^ 2 := by
      push_cast
      rw [Real.rpow_natCast]
      ring
    have hc_le : (c : ℝ) ≤ (k : ℝ) / 3 := by
      have hnat : 3 * c ≤ k := by omega
      have hr : 3 * (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    have h2c_mul :
        (2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (2 : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2k_le : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmsq : (m_side : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 / 121 := by
      have h1 : (m_side : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2 / 11) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmside_le 2
      linarith [show ((k : ℝ) ^ 2 / 11) ^ 2 = (k : ℝ) ^ 4 / 121 by ring]
    rw [hIdx_card]
    calc
      (2 : ℝ) ^ (c : ℝ) * (m_side : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) + (2 : ℝ) ^ (-(k : ℝ))
          = (m_side : ℝ) ^ 2 * ((2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2)) +
              (2 : ℝ) ^ (-(k : ℝ)) := by ring
      _ ≤ ((k : ℝ) ^ 4 / 121) * (2 : ℝ) ^ (-(k : ℝ) / 6) + 1 * (2 : ℝ) ^ (-(k : ℝ) / 6) := by
            refine add_le_add (mul_le_mul hmsq h2c_mul (by positivity) (by positivity)) ?_
            simpa using h2k_le
      _ = ((k : ℝ) ^ 4 / 121 + 1) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by ring
  have hgap_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 24) ≤ ε - rhoUB := by
    let x : ℝ := ((k : ℝ) ^ 2) / (40 * (n : ℝ))
    have hx_pos : 0 < x := by positivity
    have hε_eq : ε = (2 : ℝ) ^ (-x) := by
      dsimp only [ε, x]
      congr 1
      ring
    have hrho_eq : rhoUB = ε ^ 2 := by
      dsimp only [rhoUB]
      rw [hε_eq, two_rpow_pow]
      congr 1
      ring
    have hdiff_eq : ε - rhoUB = ε * (1 - ε) := by
      rw [hrho_eq]
      ring
    rw [hdiff_eq]
    have hhalf_rpow : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      norm_num
    by_cases hx1 : 1 ≤ x
    · have hε_le_half : ε ≤ 1 / 2 := by
        rw [hε_eq, hhalf_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hx_le_k24 : x ≤ (k : ℝ) / 24 := by
        dsimp only [x]
        have h2kn_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hε_ge : (2 : ℝ) ^ (-(k : ℝ) / 24) ≤ ε := by
        rw [hε_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 24)
            = (2 : ℝ) ^ (-(k : ℝ) / 24) * (1 / 2 : ℝ) := mul_comm _ _
        _ ≤ ε * (1 - ε) := mul_le_mul hε_ge (by linarith) (by norm_num) (le_of_lt hε_pos)
    · have hx_lt1 : x < 1 := lt_of_not_ge hx1
      have hε_ge_half : 1 / 2 ≤ ε := by
        rw [hε_eq, hhalf_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h1_sub_ge : x / 4 ≤ 1 - ε := by
        have hlog_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 :=
          ⟨lt_of_le_of_lt (by norm_num) Real.log_two_gt_d9,
           Real.log_two_lt_d9.trans (by norm_num)⟩
        have h2x_ge : 1 + x * Real.log 2 ≤ (2 : ℝ) ^ x := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) x]
          linarith [Real.add_one_le_exp (x * Real.log 2)]
        have hε_inv : ε = ((2 : ℝ) ^ x)⁻¹ := by
          rw [hε_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hε_ub : ε ≤ 1 / (1 + x * Real.log 2) := by
          rw [hε_inv, one_div]
          exact inv_anti₀ (by positivity) h2x_ge
        have hfrac : x / 4 ≤ 1 - 1 / (1 + x * Real.log 2) := by
          have hpos : 0 < 1 + x * Real.log 2 := by positivity
          rw [one_sub_div (ne_of_gt hpos), div_le_div_iff₀ (by norm_num) hpos]
          have h1 : 1 + x * Real.log 2 ≤ 2 := by nlinarith [hlog_bounds.2, hx_pos, hx_lt1]
          have h2 : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [hlog_bounds.1]
          calc
            x * (1 + x * Real.log 2) ≤ x * 2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hx_pos)
            _ ≤ x * (4 * Real.log 2) := mul_le_mul_of_nonneg_left h2 (le_of_lt hx_pos)
            _ = (1 + x * Real.log 2 - 1) * 4 := by ring
        linarith
      have hx8_ge : (2 : ℝ) ^ (-(k : ℝ) / 24) ≤ x / 4 := by
        dsimp only [x]
        rw [show -(k : ℝ) / 24 = -((k : ℝ) / 24) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div,
          div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          1 * (40 * (n : ℝ) * 4)
              = 160 * (n : ℝ) := by ring
          _ ≤ 160 * (2 : ℝ) ^ ((k : ℝ) / 24) :=
                mul_le_mul_of_nonneg_left hn_le_2pow (by norm_num)
          _ ≤ (k : ℝ) ^ 2 * (2 : ℝ) ^ ((k : ℝ) / 24) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                nlinarith
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 24)
            ≤ ε * (x / 4) := mul_le_mul hε_ge_half hx8_ge (by positivity) (le_of_lt hε_pos)
        _ ≤ ε * (1 - ε) := mul_le_mul_of_nonneg_left h1_sub_ge (le_of_lt hε_pos)
  have hstrict_tail :
      ((k : ℝ) ^ 4 / 121 + 1) * (2 : ℝ) ^ (-(k : ℝ) / 6) <
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 24) := by
    let q : ℕ := k / 8
    have hq25 : 25 ≤ q := by
      dsimp only [q]
      omega
    have hk_lt_8q : (k : ℝ) ≤ 8 * ((q + 1 : ℕ) : ℝ) := by
      have hnat : k ≤ 8 * (q + 1) := by
        dsimp only [q]
        omega
      exact_mod_cast hnat
    have hq_le_k8 : (q : ℝ) ≤ (k : ℝ) / 8 := by
      have hnat : q * 8 ≤ k := Nat.div_mul_le_self k 8
      have hr : (q : ℝ) * 8 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hpoly_lt : 2 * ((k : ℝ) ^ 4 / 121 + 1) < (2 : ℝ) ^ ((k : ℝ) / 8) := by
      have hnat70 := seventy_mul_succ_pow_four_lt_two_pow hq25
      have hr70 : (70 : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 4 < (2 : ℝ) ^ (q : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hnat70
      have hq1_ge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q + 1)
        exact one_le_pow₀ h1
      calc
        2 * ((k : ℝ) ^ 4 / 121 + 1)
            ≤ 2 * ((8 * ((q + 1 : ℕ) : ℝ)) ^ 4 / 121 + 1) := by
              have hp : (k : ℝ) ^ 4 ≤ (8 * ((q + 1 : ℕ) : ℝ)) ^ 4 :=
                pow_le_pow_left₀ (Nat.cast_nonneg k) hk_lt_8q 4
              linarith
        _ ≤ 70 * ((q + 1 : ℕ) : ℝ) ^ 4 := by
              linarith
        _ < (2 : ℝ) ^ (q : ℝ) := hr70
        _ ≤ (2 : ℝ) ^ ((k : ℝ) / 8) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le_k8
    have hmul_pos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 6) := by positivity
    calc
      ((k : ℝ) ^ 4 / 121 + 1) * (2 : ℝ) ^ (-(k : ℝ) / 6)
          = (2 * ((k : ℝ) ^ 4 / 121 + 1)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 6)) := by ring
      _ < (2 : ℝ) ^ ((k : ℝ) / 8) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 6)) :=
            mul_lt_mul_of_pos_right hpoly_lt hmul_pos
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 8) * (2 : ℝ) ^ (-(k : ℝ) / 6)) := by ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 24) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
  linarith

/-- **Repaired `Theorem 2` — `Ω(k)` Disjoint `k`-Set Sampling Lower Bound (`Yu & Zhan 2024`, §3.1):**
For every `n, k : ℕ` satisfying `max (24 * log₂ n) 200 ≤ k` and `2 * k ≤ n`, setting
`ε = 2^{-k^2 / (40 n)}` (`0 < ε < 1`), no two-party private-randomness communication protocol of
bit-depth `c ≤ k / 3` samples `D_{n,k}` within statistical distance `1 - ε`. -/
theorem yz24_theorem2_disjoint_kset_sampling_lb {n k c : ℕ}
    (hk_lb : max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k : ℝ))
    (h2k : 2 * k ≤ n) (hc : c ≤ k / 3) :
    let ε : ℝ := (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (40 * (n : ℝ)))
    0 < ε ∧ ε < 1 ∧
    ¬HasTwoPartySampCost (disjointKSetDist n k h2k) (1 - ε) c := by
  intro ε
  have hk200_r : (200 : ℝ) ≤ (k : ℝ) := (le_max_right _ _).trans hk_lb
  have hk200 : 200 ≤ k := by exact_mod_cast hk200_r
  have hlog_n_le : 24 * Real.logb 2 (n : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk_lb
  have hn_pos : 0 < n := by omega
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [← Real.rpow_zero (2 : ℝ)]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hnum : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have hden : (0 : ℝ) < 40 * (n : ℝ) := by positivity
    have hq : 0 < ((k : ℝ) ^ 2) / (40 * (n : ℝ)) := div_pos hnum hden
    rw [neg_div]
    linarith
  refine ⟨hε_pos, hε_lt1, ?_⟩
  rintro ⟨RA, RB, hFA, hFB, coinA, coinB, T, hTdep, hTtv⟩
  letI := hFA
  letI := hFB
  haveI : Nonempty (KSet n k) :=
    Fintype.card_pos_iff.mp (by rw [card_kSet]; exact Nat.choose_pos (by omega))
  -- Step 1: Decompose `T.outDist` into a convex mixture of `2 ^ c` product laws `DX t × DY t`.
  obtain ⟨wProt, DX, DY, hout⟩ := twoPartySampTree_is_product_mixture T coinA coinB hTdep
  -- Step 2: Apply `Lemma 10` to each `DX t` and `DY t` (`m_side = 2 * clog 2 C(n, k) + 1`).
  let N_k : ℕ := Fintype.card (KSet n k)
  let m_side : ℕ := 2 * Nat.clog 2 N_k + 1
  have hexX : ∀ t : Fin (2 ^ c), ∃ (S : Fin m_side → Finset (KSet n k))
      (hS : ∀ i, (S i).Nonempty) (w : FinProb (Fin m_side)),
      tvDist (DX t) (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))) ≤ 1 / (N_k : ℝ) :=
    fun t => by
      obtain ⟨S, hS, w, _, hle⟩ := yz24_lemma10_uniform_decomposition (DX t)
      exact ⟨S, hS, w, hle⟩
  have hexY : ∀ t : Fin (2 ^ c), ∃ (S : Fin m_side → Finset (KSet n k))
      (hS : ∀ j, (S j).Nonempty) (w : FinProb (Fin m_side)),
      tvDist (DY t) (FinProb.mix w (fun j => FinProb.unifSet (S j) (hS j))) ≤ 1 / (N_k : ℝ) :=
    fun t => by
      obtain ⟨S, hS, w, _, hle⟩ := yz24_lemma10_uniform_decomposition (DY t)
      exact ⟨S, hS, w, hle⟩
  choose SX hSX wX htvX using hexX
  choose SY hSY wY htvY using hexY
  -- Index all `M = 2 ^ c * m_side ^ 2` uniform rectangle distributions over `Idx`.
  let Idx := Fin (2 ^ c) × Fin m_side × Fin m_side
  let wRect : FinProb Idx :=
    { pmf := fun idx => wProt.pmf idx.1 * (wX idx.1).pmf idx.2.1 * (wY idx.1).pmf idx.2.2
      nonneg := fun idx => mul_nonneg (mul_nonneg (wProt.nonneg _) ((wX _).nonneg _))
        ((wY _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ t : Fin (2 ^ c),
            (∑ p : Fin m_side × Fin m_side,
              wProt.pmf t * (wX t).pmf p.1 * (wY t).pmf p.2) = wProt.pmf t := by
          intro t
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (wY t).sum_one, mul_one, ← Finset.mul_sum,
            (wX t).sum_one, mul_one]
        simp_rw [hinner, wProt.sum_one] }
  let RectDist : Idx → FinProb (KSet n k × KSet n k) := fun idx =>
    (FinProb.unifSet (SX idx.1 idx.2.1) (hSX idx.1 idx.2.1)).prod
      (FinProb.unifSet (SY idx.1 idx.2.2) (hSY idx.1 idx.2.2))
  -- Step 3: Prove Eq. `(5)`: `Δ(D_{n,k}, mix wRect RectDist) ≤ 1 - ε + 2^{-k}`.
  have hmix_prod_eq : ∀ t : Fin (2 ^ c),
      ((FinProb.mix (wX t) (fun i => FinProb.unifSet (SX t i) (hSX t i))).prod
        (FinProb.mix (wY t) (fun j => FinProb.unifSet (SY t j) (hSY t j)))) =
      FinProb.mix
        ((wX t).prod (wY t))
        (fun p => (FinProb.unifSet (SX t p.1) (hSX t p.1)).prod
          (FinProb.unifSet (SY t p.2) (hSY t p.2))) := by
    intro t
    ext z
    dsimp only [FinProb.prod, FinProb.mix]
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hglobal_mix_eq :
      FinProb.mix wRect RectDist =
        FinProb.mix wProt (fun t =>
          (FinProb.mix (wX t) (fun i => FinProb.unifSet (SX t i) (hSX t i))).prod
            (FinProb.mix (wY t) (fun j => FinProb.unifSet (SY t j) (hSY t j)))) := by
    ext z
    simp_rw [hmix_prod_eq]
    dsimp only [FinProb.mix, wRect, RectDist, FinProb.prod]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have h2_div_cnk : 2 / (N_k : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    have hcnk_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    dsimp only [N_k]
    rw [card_kSet, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      ← one_div, div_le_div_iff₀ hcnk_pos (by positivity)]
    have hnat := two_pow_succ_le_choose (by omega : 3 ≤ k) h2k
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (Nat.choose n k : ℝ) := by exact_mod_cast hnat
    rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hEq5 : tvDist (disjointKSetDist n k h2k) (FinProb.mix wRect RectDist) ≤
      1 - ε + (2 : ℝ) ^ (-(k : ℝ)) := by
    have hdiff : tvDist (T.outDist coinA coinB) (FinProb.mix wRect RectDist) ≤ 2 / (N_k : ℝ) := by
      rw [hout, hglobal_mix_eq]
      calc
        tvDist (FinProb.mix wProt (fun t => (DX t).prod (DY t)))
            (FinProb.mix wProt (fun t =>
              (FinProb.mix (wX t) (fun i => FinProb.unifSet (SX t i) (hSX t i))).prod
                (FinProb.mix (wY t) (fun j => FinProb.unifSet (SY t j) (hSY t j)))))
            ≤ ∑ t : Fin (2 ^ c), wProt.pmf t * (2 / (N_k : ℝ)) := by
              refine (tvDist_mix_le_mix wProt _ _).trans (Finset.sum_le_sum fun t _ => ?_)
              refine mul_le_mul_of_nonneg_left ?_ (wProt.nonneg t)
              refine (tvDist_prod_le _ _ _ _).trans ?_
              have hx := htvX t
              have hy := htvY t
              have h12 : 1 / (N_k : ℝ) + 1 / (N_k : ℝ) = 2 / (N_k : ℝ) := by ring
              linarith
        _ = 2 / (N_k : ℝ) := by
              rw [← Finset.sum_mul, wProt.sum_one, one_mul]
    calc
      tvDist (disjointKSetDist n k h2k) (FinProb.mix wRect RectDist)
          ≤ tvDist (disjointKSetDist n k h2k) (T.outDist coinA coinB) +
              tvDist (T.outDist coinA coinB) (FinProb.mix wRect RectDist) :=
            tvDist_triangle _ _ _
      _ ≤ (1 - ε) + (2 : ℝ) ^ (-(k : ℝ)) := by
            rw [tvDist_comm (disjointKSetDist n k h2k)]
            exact add_le_add hTtv (hdiff.trans h2_div_cnk)
  -- Step 4: Prove Eq. `(6)` via our division-free subset-split `one_sub_tvDist_mix_split_le`!
  classical
  let LargeI : Finset Idx := Finset.univ.filter fun idx : Idx =>
    (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ ((SX idx.1 idx.2.1).card : ℝ) ∧
    (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ ((SY idx.1 idx.2.2).card : ℝ)
  let rhoUB : ℝ := (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (20 * (n : ℝ)))
  have hsupp_D : ∀ p : KSet n k × KSet n k, p ∉ disjointPairs n k →
      (disjointKSetDist n k h2k).pmf p = 0 := by
    intro p hp
    simp [disjointKSetDist, FinProb.unifSet, hp]
  have hLarge_ub : ∀ idx ∈ LargeI, (RectDist idx).eventProb (disjointPairs n k) ≤ rhoUB := by
    intro idx hidx
    rcases (Finset.mem_filter.mp hidx).2 with ⟨hX_lb, hY_lb⟩
    dsimp only [RectDist]
    rw [unifProduct_disjointPairs_eq_density (hSX idx.1 idx.2.1) (hSY idx.1 idx.2.2)]
    exact yz24_lemma9_disjoint_density_half (by omega : 4 ≤ k) h2k hX_lb hY_lb
  have hSmall_ub : ∀ idx ∈ LargeIᶜ,
      1 - tvDist (RectDist idx) (disjointKSetDist n k h2k) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    intro idx hidx
    have hnot : ¬((Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
        ((SX idx.1 idx.2.1).card : ℝ) ∧
      (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ ((SY idx.1 idx.2.2).card : ℝ)) := by
      simpa [LargeI] using hidx
    have hor : ((SX idx.1 idx.2.1).card : ℝ) < (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ∨
        ((SY idx.1 idx.2.2).card : ℝ) < (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      by_cases h1 : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
          ((SX idx.1 idx.2.1).card : ℝ)
      · right
        exact lt_of_not_ge fun h2 => hnot ⟨h1, h2⟩
      · left
        exact lt_of_not_ge h1
    rw [tvDist_comm]
    exact le_of_lt (one_sub_tvDist_small_rect_lt h2k (hSX _ _) (hSY _ _) hor)
  have hEq6 :
      1 - tvDist (disjointKSetDist n k h2k) (FinProb.mix wRect RectDist) ≤
        rhoUB + (Fintype.card Idx : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [tvDist_comm]
    calc
      1 - tvDist (FinProb.mix wRect RectDist) (disjointKSetDist n k h2k)
          ≤ rhoUB + ∑ idx ∈ LargeIᶜ,
              (1 - tvDist (RectDist idx) (disjointKSetDist n k h2k)) :=
            one_sub_tvDist_mix_split_le wRect RectDist (disjointKSetDist n k h2k)
              LargeI (disjointPairs n k) rhoUB hsupp_D (by positivity) hLarge_ub
      _ ≤ rhoUB + ∑ _idx ∈ LargeIᶜ, (2 : ℝ) ^ (-(k : ℝ) / 2) :=
            add_le_add le_rfl (Finset.sum_le_sum hSmall_ub)
      _ = rhoUB + (LargeIᶜ.card : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ rhoUB + (Fintype.card Idx : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact_mod_cast Finset.card_le_univ LargeIᶜ
  -- Step 5: Close via `theorem2_numeric_tail_lt_gap`.
  have hcomb_ineq :
      ε - rhoUB ≤ (Fintype.card Idx : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) + (2 : ℝ) ^ (-(k : ℝ)) := by
    linarith
  have hIdx_eq : Fintype.card Idx = 2 ^ c * (m_side * m_side) := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
  have hmside_eq : m_side = 2 * Nat.clog 2 (Nat.choose n k) + 1 := by
    dsimp only [m_side, N_k]
    rw [card_kSet]
  have hlt := theorem2_numeric_tail_lt_gap hk_lb h2k hc
  dsimp only at hlt
  rw [hIdx_eq, hmside_eq] at hcomb_ineq
  linarith

end PNP.YZ24DisjointSetSamplingCommLBCore
