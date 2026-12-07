/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Luby Transform Codes: Soliton Distributions, the Ripple, and the Coverage Barrier

This module formalizes the combinatorial core of rateless LT codes following Michael Luby
(*"LT codes"*, *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
Science*, 271–280, 2002, `doi:10.1109/SFCS.2002.1181950`). An LT code on `k` input symbols emits
an unbounded stream of encoding symbols: each draws a degree `d` from a distribution on
`{1, …, k}` and XORs `d` uniformly random distinct input symbols. The peeling decoder processes
input symbols one at a time; an encoding symbol is *released* into the *ripple* when exactly one
of its neighbours is still unprocessed.

1. **Ideal Soliton distribution (`Section 1`).** `idealSoliton k d` (`ρ(1) = 1 / k`,
   `ρ(d) = 1 / (d (d - 1))`), its normalisation `idealSoliton_sum`, and its mean degree
   `idealSoliton_mean` (`= H_k`).
2. **Release probabilities and the hockey-stick identity (`Section 2`).** The release probability
   `releaseProb k d L`, Luby's product formula `releaseProb_eq_luby_product`, its exact counting
   interpretation (`releasedAt`, `card_releasedAt`, `releaseProb_eq_count`), the fact that every
   symbol is released exactly once (`sum_card_releasedAt`, `releaseProb_sum`), the ratio identity
   `sum_choose_div_choose` (`∑_j C(m, j) / C(N, j) = (N + 1) / (N + 1 - m)`), and Luby's uniform
   release theorem `idealSoliton_release_uniform`: under the Ideal Soliton distribution an
   encoding symbol is released with probability exactly `1 / k` at every stage.
3. **Ripple statistics and extinction (`Section 3`).** Exact moments of independent trials
   (`trialWeight_marginal`, `trialWeight_mean`, `trialWeight_second_moment`,
   `trialWeight_variance`) give `idealSoliton_ripple_statistics`: with `n` encoding symbols the
   number released at a stage has mean `n / k`, variance `(n / k)(1 - 1 / k)`, and vanishes with
   probability `(1 - 1 / k) ^ n`. By `quarter_le_one_sub_inv_pow` and
   `idealSoliton_ripple_extinction` this probability is at least `4 ^ (-c)` at `n = c k`: an
   expected ripple size of `1` is not protected against fluctuations.
4. **Robust Soliton distribution (`Section 4`).** `robustTau`, `robustBeta`, `robustSoliton` with
   spike position `s = k / R` and spike weight `ℓ = ln (R / δ)`: the closed form `robustBeta_eq`,
   normalisation `robustSoliton_sum`, expected initial ripple `robustSoliton_initial_ripple`
   (`1 + k / s`), mean degree `robustSoliton_mean` and `robustSoliton_mean_le`
   (`≤ H_k + 1 + ℓ`), Luby's overhead bound `luby_robust_overhead`
   (`k β ≤ k + R (1 + ln (k / δ))`), the start-up bound `robustSoliton_start_failure_le`, and
   the non-negative drift `robustSoliton_release_ge` (release probability at least `1 / (k β)` at
   every stage).
5. **Coverage and the `Ω(k log k)` barrier (`Section 5`).** A random neighbour set of size `d`
   misses a fixed input with probability `1 - d / k` (`card_powersetCard_avoiding`,
   `miss_prob_eq`, `miss_prob_average`). Hence `lt_coverage_edge_lower_bound`: coverage failure
   probability at most `k ^ (-c)` forces at least `(c / 2) k ln k` edges, with the corollaries
   `lt_average_degree_lower_bound` and `lt_expected_uncovered_edge_bound`.
6. **Encoder, peeling decoder, and witnesses (`Section 6`).** `ltEncode`, `Covered`, `ripple`,
   `peelStep`, `peel`; soundness `peel_sound` and `peel_univ_injective`; necessity of coverage
   `ltEncode_not_injective_of_uncovered`; `peel_subset_covered`, `peel_stuck_of_ripple_empty`; and
   the kernel-checked witnesses `decide_peeling_witnesses`,
   `cycleSyms_injective_but_peeling_stalls`, and `decide_soliton_witnesses`.
7. **Side information, unique neighbours, and counting (`Section 7`).** `peelFrom`, the
   unique-neighbour progress theorem `peelFrom_univ_of_unique_neighbors` and its converse
   `peelFrom_disjoint_of_stopping_set` (the stopping-set criterion of Di, Proietti, Telatar,
   Richardson, and Urbanke, *IEEE Transactions on Information Theory* 48(6):1570–1579, 2002,
   `doi:10.1109/TIT.2002.1003839`), and the counting converse `ltEncode_injective_length`.

## Honest Scope Boundary

The ripple statistics are exact single-stage laws for independent encoding symbols. The joint
evolution of the ripple across all `k` stages (Luby's proof that the Robust Soliton distribution
decodes with probability `1 - δ` from `k + O(√k ln² (k / δ))` symbols) is not formalized; the
module proves the distributional identities and bounds on which that analysis rests. The
coverage barrier is the single-symbol form of Shokrollahi's edge lower bound for LT codes
(`doi:10.1109/TIT.2006.874390`).

## Prior-Art Credit

Peeling on *regular* random bipartite graphs and regular Gallager ensembles is formalized in
`https://github.com/google-deepmind/formal-papers` (`TwoCorePeeling.lean`, `GallagerEnsemble.lean`,
`StoppingDistance.lean`). This module treats rateless LT codes with irregular (Soliton) degree
distributions and does not duplicate those developments.
-/

set_option autoImplicit false

namespace PNP.Luby02SolitonFountainRippleCore

open Finset
open scoped BigOperators

/-! ## Section 1: The Ideal Soliton Distribution -/

/-- The **Ideal Soliton distribution** on output degrees `d ∈ {1, …, k}`:
`ρ(1) = 1 / k` and `ρ(d) = 1 / (d (d - 1))` for `2 ≤ d ≤ k`; it is `0` outside `{1, …, k}`. -/
def idealSoliton (k d : ℕ) : ℚ :=
  if d = 1 then 1 / (k : ℚ)
  else if 2 ≤ d ∧ d ≤ k then 1 / ((d : ℚ) * ((d : ℚ) - 1))
  else 0

/-- The Ideal Soliton distribution takes non-negative values. -/
theorem idealSoliton_nonneg (k d : ℕ) : 0 ≤ idealSoliton k d := by
  unfold idealSoliton
  split_ifs with h1 h2
  · positivity
  · have hd : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast h2.1
    have h3 : (0 : ℚ) < (d : ℚ) * ((d : ℚ) - 1) := by nlinarith
    positivity
  · exact le_refl 0

/-- Telescoping sum `∑_{d=2}^{k} 1 / (d (d - 1)) = 1 - 1 / k` for `k ≥ 1`. -/
theorem sum_inv_mul_pred (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Icc 2 k, (1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1)) = 1 - 1 / (k : ℚ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hn0 : (n : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- On `2 ≤ d ≤ k` the Ideal Soliton distribution equals `1 / (d (d - 1))`. -/
theorem idealSoliton_of_two_le {k d : ℕ} (h2 : 2 ≤ d) (hk : d ≤ k) :
    idealSoliton k d = 1 / ((d : ℚ) * ((d : ℚ) - 1)) := by
  have h1 : ¬ d = 1 := by omega
  simp only [idealSoliton, h1, h2, hk, and_self, ↓reduceIte]

/-- The Ideal Soliton distribution at degree one is `1 / k`. -/
theorem idealSoliton_one (k : ℕ) : idealSoliton k 1 = 1 / (k : ℚ) := by
  simp only [idealSoliton, ↓reduceIte]

/-- **Normalisation:** the Ideal Soliton distribution sums to `1` over `d ∈ {1, …, k}`. -/
theorem idealSoliton_sum (k : ℕ) (hk : 1 ≤ k) : ∑ d ∈ Icc 1 k, idealSoliton k d = 1 := by
  rw [← sum_Ioc_add_eq_sum_Icc hk, idealSoliton_one]
  have hIoc : Ioc 1 k = Icc 2 k := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hIoc, sum_congr rfl (fun d hd => idealSoliton_of_two_le (mem_Icc.mp hd).1 (mem_Icc.mp hd).2),
    sum_inv_mul_pred k hk]
  ring

/-- Shifted harmonic sum `∑_{d=2}^{m+1} 1 / (d - 1) = H_m`. -/
theorem sum_inv_pred_eq_harmonic (m : ℕ) :
    ∑ d ∈ Icc 2 (m + 1), (1 : ℚ) / ((d : ℚ) - 1) = harmonic m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, harmonic_succ]
    push_cast
    ring

/-- **Mean degree:** the expected degree under the Ideal Soliton distribution is the harmonic
number `H_k = 1 + 1/2 + ⋯ + 1/k ≈ ln k`. -/
theorem idealSoliton_mean (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Icc 1 k, (d : ℚ) * idealSoliton k d = harmonic k := by
  rw [← sum_Ioc_add_eq_sum_Icc hk, idealSoliton_one]
  have hIoc : Ioc 1 k = Icc 2 k := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  have hterm : ∀ d ∈ Icc 2 k, (d : ℚ) * idealSoliton k d = 1 / ((d : ℚ) - 1) := by
    intro d hd
    obtain ⟨h2, hdk⟩ := mem_Icc.mp hd
    rw [idealSoliton_of_two_le h2 hdk]
    have hd2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast h2
    have hd0 : (d : ℚ) ≠ 0 := by linarith
    have hd1 : (d : ℚ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hIoc, sum_congr rfl hterm]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [sum_inv_pred_eq_harmonic, harmonic_succ]
  push_cast
  ring

/-! ## Section 2: Release Probabilities and the Hockey-Stick Identity -/

/-- **Hockey-stick ratio identity:** `∑_{j=0}^{m} C(m, j) / C(N, j) = (N + 1) / (N + 1 - m)` for
`m ≤ N`. -/
theorem sum_choose_div_choose (m N : ℕ) (h : m ≤ N) :
    ∑ j ∈ range (m + 1), (m.choose j : ℚ) / (N.choose j : ℚ) =
      ((N : ℚ) + 1) / ((N : ℚ) + 1 - (m : ℚ)) := by
  have hNm : (0 : ℚ) < (N.choose m : ℚ) := by exact_mod_cast Nat.choose_pos h
  have hterm : ∀ j ∈ range (m + 1), (m.choose j : ℚ) / (N.choose j : ℚ) =
      ((N - j).choose (m - j) : ℚ) / (N.choose m : ℚ) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hNj : (0 : ℚ) < (N.choose j : ℚ) := by exact_mod_cast Nat.choose_pos (hj'.trans h)
    rw [div_eq_div_iff hNj.ne' hNm.ne']
    have h1 := Nat.choose_mul (n := N) (k := m) (s := j) hj'
    have h2 : ((N.choose m * m.choose j : ℕ) : ℚ) =
        ((N.choose j * (N - j).choose (m - j) : ℕ) : ℚ) := by rw [h1]
    push_cast at h2
    linarith
  have hsum : ∑ j ∈ range (m + 1), (N - j).choose (m - j) = (N + 1).choose m := by
    rw [← sum_range_reflect]
    have hre : ∀ j ∈ range (m + 1), (N - (m + 1 - 1 - j)).choose (m - (m + 1 - 1 - j)) =
        (j + (N - m)).choose (N - m) := by
      intro j hj
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have e1 : N - (m + 1 - 1 - j) = j + (N - m) := by omega
      have e2 : m - (m + 1 - 1 - j) = j := by omega
      rw [e1, e2]
      exact Nat.choose_symm_add
    rw [sum_congr rfl hre, Nat.sum_range_add_choose]
    have e : m + (N - m) + 1 = N + 1 := by omega
    rw [e]
    exact Nat.choose_symm_of_eq_add (by omega : N + 1 = (N - m + 1) + m)
  rw [sum_congr rfl hterm, ← sum_div]
  have hcast : ∑ j ∈ range (m + 1), ((N - j).choose (m - j) : ℚ) = ((N + 1).choose m : ℚ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) hsum
  rw [hcast]
  have hden : (0 : ℚ) < (N : ℚ) + 1 - (m : ℚ) := by
    have : (m : ℚ) ≤ (N : ℚ) := by exact_mod_cast h
    linarith
  rw [div_eq_div_iff hNm.ne' hden.ne']
  have h3 := Nat.choose_mul_succ_eq N m
  have h4 : ((N.choose m * (N + 1) : ℕ) : ℚ) = (((N + 1).choose m * (N + 1 - m) : ℕ) : ℚ) := by
    rw [h3]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h4
  push_cast at h4
  linarith

/-- **Release probability** `q(d, L)` of Luby's LT process (combinatorial form): the probability
that an encoding symbol of degree `d`, whose `d` neighbours form a uniformly random `d`-subset of
the `k` input symbols, is *released* (reduced to exactly one unprocessed neighbour) at the moment
when `L` input symbols remain unprocessed.

Degree-one symbols are released at the outset (`L = k`). For `d ≥ 2` and `L + d ≤ k + 1`, release
happens exactly when `d - 2` neighbours lie among the first `k - L - 1` processed inputs, one
neighbour is the input processed at step `k - L`, and the last neighbour is among the `L`
unprocessed inputs, giving `L · C(k - L - 1, d - 2) / C(k, d)`. -/
def releaseProb (k d L : ℕ) : ℚ :=
  if d = 1 then (if L = k then 1 else 0)
  else if 2 ≤ d ∧ L + d ≤ k + 1 then
    ((L : ℚ) * ((k - L - 1).choose (d - 2) : ℚ)) / (k.choose d : ℚ)
  else 0

/-- The release probability is non-negative. -/
theorem releaseProb_nonneg (k d L : ℕ) : 0 ≤ releaseProb k d L := by
  unfold releaseProb
  split_ifs <;> positivity

/-- **Luby's product formula:** for `d ≥ 2`, `L ≥ 1`, and `L + d ≤ k + 1`, the combinatorial release
probability agrees with Luby's closed form
`d (d - 1) · L · ∏_{j=0}^{d-3} (k - (L + 1) - j) / ∏_{j=0}^{d-1} (k - j)`. -/
theorem releaseProb_eq_luby_product (k d L : ℕ) (hd : 2 ≤ d) (hL : 1 ≤ L) (hLd : L + d ≤ k + 1) :
    releaseProb k d L =
      ((d : ℚ) * ((d : ℚ) - 1) * (L : ℚ) * ∏ j ∈ range (d - 2), ((k - L - 1 - j : ℕ) : ℚ)) /
        ∏ j ∈ range d, ((k - j : ℕ) : ℚ) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have h1 : ¬ (e + 2 = 1) := by omega
  simp only [releaseProb, h1, hd, hLd, and_self, ↓reduceIte, Nat.add_sub_cancel]
  have hnum : ∏ j ∈ range e, ((k - L - 1 - j : ℕ) : ℚ) =
      ((e.factorial * (k - L - 1).choose e : ℕ) : ℚ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    push_cast
    rfl
  have hden : ∏ j ∈ range (e + 2), ((k - j : ℕ) : ℚ) =
      (((e + 2).factorial * k.choose (e + 2) : ℕ) : ℚ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    push_cast
    rfl
  have hC : (k.choose (e + 2) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : e + 2 ≤ k)).ne'
  have hf : (e.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos e).ne'
  rw [hnum, hden, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The set of neighbour sets `S ⊆ {0, …, k - 1}` of size `d` that are **released exactly when input
symbol `t` is processed**, with inputs processed in the order `0, 1, 2, …`: symbol `t` is a
neighbour, and after processing it exactly one neighbour (necessarily larger than `t`) remains
unprocessed. -/
def releasedAt (k d t : ℕ) : Finset (Finset ℕ) :=
  (powersetCard d (range k)).filter (fun S => t ∈ S ∧ (S.filter (fun x => t < x)).card = 1)

/-- **Exact release count:** for `d ≥ 2` and `t < k`, exactly `C(t, d - 2) · (k - 1 - t)` neighbour
sets of size `d` are released when input symbol `t` is processed. -/
theorem card_releasedAt (k d t : ℕ) (hd : 2 ≤ d) (ht : t < k) :
    (releasedAt k d t).card = t.choose (d - 2) * (k - 1 - t) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcard : ((powersetCard e (range t)) ×ˢ (Ioo t k)).card = t.choose e * (k - 1 - t) := by
    rw [card_product, card_powersetCard, card_range, Nat.card_Ioo]
    congr 1
    omega
  rw [← hcard]
  symm
  apply card_bij (fun p _ => insert p.2 (insert t p.1))
  · rintro ⟨A, b⟩ hp
    simp only [mem_product, mem_powersetCard, mem_Ioo] at hp
    obtain ⟨⟨hA, hAc⟩, hb1, hb2⟩ := hp
    have htA : t ∉ A := fun h => by
      have := mem_range.mp (hA h)
      omega
    have hbA : b ∉ insert t A := by
      simp only [mem_insert, not_or]
      refine ⟨by omega, fun h => ?_⟩
      have := mem_range.mp (hA h)
      omega
    simp only [releasedAt, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact mem_range.mpr hb2
      · exact mem_range.mpr ht
      · exact mem_range.mpr (lt_trans (mem_range.mp (hA hx)) ht)
    · rw [card_insert_of_notMem hbA, card_insert_of_notMem htA, hAc]
    · simp
    · have hfil : (insert b (insert t A)).filter (fun x => t < x) = {b} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hx, hlt⟩
          · rfl
          · omega
          · have := mem_range.mp (hA hx)
            omega
        · rintro rfl
          exact ⟨Or.inl rfl, hb1⟩
      rw [hfil, card_singleton]
  · rintro ⟨A, b⟩ hp ⟨A', b'⟩ hp' heq
    simp only [mem_product, mem_powersetCard, mem_Ioo] at hp hp'
    obtain ⟨⟨hA, -⟩, hb1, -⟩ := hp
    obtain ⟨⟨hA', -⟩, hb1', -⟩ := hp'
    simp only at heq
    have hsub : ∀ (B B' : Finset ℕ) (c c' : ℕ), B ⊆ range t → t < c' →
        insert c (insert t B) = insert c' (insert t B') → B ⊆ B' := by
      intro B B' c c' hB hc' h x hx
      have hxt : x < t := mem_range.mp (hB hx)
      have hmem : x ∈ insert c' (insert t B') := h ▸ mem_insert_of_mem (mem_insert_of_mem hx)
      simp only [mem_insert] at hmem
      rcases hmem with rfl | rfl | h'
      · omega
      · omega
      · exact h'
    have hAeq : A = A' := by
      apply Subset.antisymm
      · exact hsub A A' b b' hA hb1' heq
      · exact hsub A' A b' b hA' hb1 heq.symm
    have hbeq : b = b' := by
      have hmem : b ∈ insert b' (insert t A') := heq ▸ mem_insert_self b _
      simp only [mem_insert] at hmem
      rcases hmem with h | rfl | h
      · exact h
      · omega
      · have := mem_range.mp (hA' h)
        omega
    rw [hAeq, hbeq]
  · intro S hS
    simp only [releasedAt, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hSk, hSc⟩, htS, hone⟩ := hS
    obtain ⟨b, hb⟩ := card_eq_one.mp hone
    have hbS : b ∈ S ∧ t < b := by
      have hmem : b ∈ S.filter (fun x => t < x) := by
        rw [hb]
        exact mem_singleton_self b
      simpa using hmem
    have hset : insert b (insert t (S.filter (fun x => x < t))) = S := by
      ext x
      simp only [mem_insert, mem_filter]
      constructor
      · rintro (rfl | rfl | ⟨hx, -⟩)
        · exact hbS.1
        · exact htS
        · exact hx
      · intro hx
        rcases lt_trichotomy x t with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨hx, hlt⟩)
        · exact Or.inr (Or.inl rfl)
        · left
          have hmem : x ∈ S.filter (fun x => t < x) := mem_filter.mpr ⟨hx, hgt⟩
          rw [hb] at hmem
          exact mem_singleton.mp hmem
    have htF : t ∉ S.filter (fun x => x < t) := by simp
    have hbF : b ∉ insert t (S.filter (fun x => x < t)) := by
      simp only [mem_insert, mem_filter, not_or, not_and]
      exact ⟨by omega, fun _ => by omega⟩
    refine ⟨(S.filter (fun x => x < t), b), ?_, hset⟩
    simp only [mem_product, mem_powersetCard, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, hbS.2, mem_range.mp (hSk hbS.1)⟩
    · intro x hx
      exact mem_range.mpr (mem_filter.mp hx).2
    · have hc : (insert b (insert t (S.filter (fun x => x < t)))).card = e + 2 := by
        rw [hset, hSc]
      rw [card_insert_of_notMem hbF, card_insert_of_notMem htF] at hc
      omega

/-- **Release probability as an exact counting ratio:** for `d ≥ 2`, `L ≥ 1`, and `L + d ≤ k + 1`,
`releaseProb k d L` is the fraction of the `C(k, d)` neighbour sets of size `d` that are released
when the input symbol with index `k - L - 1` is processed (after which `L` inputs remain). -/
theorem releaseProb_eq_count (k d L : ℕ) (hd : 2 ≤ d) (hL : 1 ≤ L) (hLd : L + d ≤ k + 1) :
    releaseProb k d L =
      ((releasedAt k d (k - L - 1)).card : ℚ) / ((powersetCard d (range k)).card : ℚ) := by
  have h1 : ¬ (d = 1) := by omega
  rw [card_releasedAt k d (k - L - 1) hd (by omega), card_powersetCard, card_range]
  simp only [releaseProb, h1, hd, hLd, and_self, ↓reduceIte]
  have hLe : k - 1 - (k - L - 1) = L := by omega
  rw [hLe]
  push_cast
  ring

/-- Hockey-stick sum `∑_{t < k} C(t, e) = C(k, e + 1)`. -/
theorem sum_range_choose_left (k e : ℕ) : ∑ t ∈ range k, t.choose e = k.choose (e + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- Convolution identity `∑_{t < k} C(t, e) · (k - 1 - t) = C(k, e + 2)`: the release counts over
all stages add up to the number of neighbour sets. -/
theorem sum_choose_mul_remaining (k e : ℕ) :
    ∑ t ∈ range k, t.choose e * (k - 1 - t) = k.choose (e + 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hlast : n.choose e * (n + 1 - 1 - n) = 0 := by
      rw [Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero]
    have hterm : ∀ t ∈ range n, t.choose e * (n + 1 - 1 - t) =
        t.choose e * (n - 1 - t) + t.choose e := by
      intro t ht
      have htn : t < n := mem_range.mp ht
      have he : n + 1 - 1 - t = (n - 1 - t) + 1 := by omega
      rw [he, Nat.mul_add, Nat.mul_one]
    rw [hlast, Nat.add_zero, sum_congr rfl hterm, sum_add_distrib, ih, sum_range_choose_left,
      Nat.choose_succ_succ n (e + 1), Nat.add_comm]

/-- **Every neighbour set is released exactly once:** for `d ≥ 2`, the release counts
`|releasedAt k d t|` over the stages `t = 0, …, k - 1` add up to `C(k, d)`. -/
theorem sum_card_releasedAt (k d : ℕ) (hd : 2 ≤ d) :
    ∑ t ∈ range k, (releasedAt k d t).card = k.choose d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [← sum_choose_mul_remaining k e]
  refine sum_congr rfl (fun t ht => ?_)
  rw [card_releasedAt k (e + 2) t hd (mem_range.mp ht), Nat.add_sub_cancel]

/-- **The release probabilities form a distribution over stages:** for every degree
`1 ≤ d ≤ k`, `∑_{L=1}^{k} q(d, L) = 1`, i.e. each encoding symbol is released at exactly one stage
of the LT process. -/
theorem releaseProb_sum (k d : ℕ) (hd : 1 ≤ d) (hdk : d ≤ k) :
    ∑ L ∈ Icc 1 k, releaseProb k d L = 1 := by
  rcases Nat.eq_or_lt_of_le hd with h1 | h2
  · subst h1
    rw [sum_eq_single k]
    · simp only [releaseProb, ↓reduceIte]
    · intro L _ hLk
      simp only [releaseProb, hLk, ↓reduceIte]
    · intro h
      exact absurd (mem_Icc.mpr ⟨hdk, le_refl k⟩) h
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hC : (0 : ℚ) < ((m + 1).choose (e + 2) : ℚ) := by exact_mod_cast Nat.choose_pos hdk
    have hne : ¬ (e + 2 = 1) := by omega
    have hd2 : 2 ≤ e + 2 := by omega
    have hterm : ∀ L ∈ Icc 1 (m + 1), releaseProb (m + 1) (e + 2) L =
        ((L : ℚ) * ((m + 1 - L - 1).choose e : ℚ) * (if L = m + 1 then 0 else 1)) /
          ((m + 1).choose (e + 2) : ℚ) := by
      intro L hL
      obtain ⟨hL1, hLm⟩ := mem_Icc.mp hL
      by_cases hLe : L = m + 1
      · subst hLe
        have hbig : ¬ (m + 1 + (e + 2) ≤ m + 1 + 1) := by omega
        simp only [releaseProb, hne, hbig, and_false, ↓reduceIte, mul_zero, zero_div]
      · by_cases hg : L + (e + 2) ≤ m + 1 + 1
        · simp only [releaseProb, hne, hd2, hg, and_self, ↓reduceIte, Nat.add_sub_cancel, hLe,
            mul_one]
        · have hz : (m + 1 - L - 1).choose e = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp only [releaseProb, hne, hg, and_false, ↓reduceIte, hz, Nat.cast_zero, mul_zero,
            zero_mul, zero_div]
    rw [sum_congr rfl hterm, ← sum_div, div_eq_one_iff_eq hC.ne']
    have hL : ∑ L ∈ Icc 1 (m + 1), L * (m + 1 - L - 1).choose e * (if L = m + 1 then 0 else 1) =
        ∑ x ∈ range m, (x + 1) * (m - x - 1).choose e := by
      rw [sum_Icc_succ_top (by omega)]
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
      have hshift := sum_Ico_add'
        (fun L => L * (m + 1 - L - 1).choose e * (if L = m + 1 then 0 else 1)) 0 m 1
      simp only [zero_add, Ico_add_one_right_eq_Icc] at hshift
      rw [← hshift, ← range_eq_Ico]
      refine sum_congr rfl (fun x hx => ?_)
      have hxm : x < m := mem_range.mp hx
      have h1 : ¬ (x + 1 = m + 1) := by omega
      have h2 : m + 1 - (x + 1) - 1 = m - x - 1 := by omega
      simp only [h1, ↓reduceIte, Nat.mul_one, h2]
    have hR : ∑ t ∈ range (m + 1), t.choose e * (m + 1 - 1 - t) =
        ∑ x ∈ range m, (x + 1) * (m - x - 1).choose e := by
      have hrefl := sum_range_reflect (fun t => t.choose e * (m + 1 - 1 - t)) (m + 1)
      rw [← hrefl, sum_range_succ']
      have hz : (m + 1 - 1 - 0).choose e * (m + 1 - 1 - (m + 1 - 1 - 0)) = 0 := by simp
      simp only [hz, Nat.add_zero]
      refine sum_congr rfl (fun x hx => ?_)
      have hxm : x < m := mem_range.mp hx
      have h1 : m + 1 - 1 - (x + 1) = m - x - 1 := by omega
      have h2 : m + 1 - 1 - (m - x - 1) = x + 1 := by omega
      rw [h1, h2, Nat.mul_comm]
    have hnat : ∑ L ∈ Icc 1 (m + 1), L * (m + 1 - L - 1).choose e * (if L = m + 1 then 0 else 1) =
        (m + 1).choose (e + 2) := by
      rw [hL, ← hR, sum_choose_mul_remaining]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) hnat

/-- Auxiliary form of the uniform-release identity, indexed by `j = d - 2` with `k = m + L + 1`. -/
theorem release_sum_aux (m L : ℕ) (hL : 1 ≤ L) :
    ∑ j ∈ range (m + 1), (1 / (((j : ℚ) + 2) * ((j : ℚ) + 1))) *
        ((L : ℚ) * (m.choose j : ℚ) / ((m + L + 1).choose (j + 2) : ℚ)) =
      1 / ((m : ℚ) + (L : ℚ) + 1) := by
  obtain ⟨N, hN⟩ : ∃ N, m + L + 1 = N + 2 := ⟨m + L - 1, by omega⟩
  have hmN : m ≤ N := by omega
  have hterm : ∀ j ∈ range (m + 1), (1 / (((j : ℚ) + 2) * ((j : ℚ) + 1))) *
        ((L : ℚ) * (m.choose j : ℚ) / ((m + L + 1).choose (j + 2) : ℚ)) =
      (L : ℚ) / (((N : ℚ) + 2) * ((N : ℚ) + 1)) * ((m.choose j : ℚ) / (N.choose j : ℚ)) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [hN]
    have h1 := Nat.add_one_mul_choose_eq (N + 1) (j + 1)
    have h2 := Nat.add_one_mul_choose_eq N j
    have hNj : (0 : ℚ) < (N.choose j : ℚ) := by exact_mod_cast Nat.choose_pos (hj'.trans hmN)
    have hC2 : (0 : ℚ) < ((N + 2).choose (j + 2) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : j + 2 ≤ N + 2)
    have h1' : ((N : ℚ) + 2) * ((N + 1).choose (j + 1) : ℚ) =
        ((N + 2).choose (j + 2) : ℚ) * ((j : ℚ) + 2) := by
      have := congrArg (Nat.cast : ℕ → ℚ) h1
      push_cast at this
      linarith
    have h2' : ((N : ℚ) + 1) * (N.choose j : ℚ) =
        ((N + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      have := congrArg (Nat.cast : ℕ → ℚ) h2
      push_cast at this
      linarith
    have key : ((N + 2).choose (j + 2) : ℚ) * (((j : ℚ) + 2) * ((j : ℚ) + 1)) =
        ((N : ℚ) + 2) * ((N : ℚ) + 1) * (N.choose j : ℚ) := by
      calc ((N + 2).choose (j + 2) : ℚ) * (((j : ℚ) + 2) * ((j : ℚ) + 1))
          = (((N + 2).choose (j + 2) : ℚ) * ((j : ℚ) + 2)) * ((j : ℚ) + 1) := by ring
        _ = ((N : ℚ) + 2) * (((N + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1)) := by
          rw [← h1']
          ring
        _ = ((N : ℚ) + 2) * ((N : ℚ) + 1) * (N.choose j : ℚ) := by
          rw [← h2']
          ring
    have hj2 : (0 : ℚ) < ((j : ℚ) + 2) * ((j : ℚ) + 1) := by positivity
    have hN2 : (0 : ℚ) < ((N : ℚ) + 2) * ((N : ℚ) + 1) := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, one_mul,
      div_eq_div_iff (mul_pos hj2 hC2).ne' (mul_pos hN2 hNj).ne']
    linear_combination (-(L : ℚ) * (m.choose j : ℚ)) * key
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_div_choose m N hmN]
  have hNq : (N : ℚ) = (m : ℚ) + (L : ℚ) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℚ) hN
    push_cast at this
    linarith
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hmpos : (0 : ℚ) ≤ (m : ℚ) := by positivity
  rw [hNq]
  have e1 : (m : ℚ) + (L : ℚ) - 1 + 1 - (m : ℚ) = (L : ℚ) := by ring
  have e2 : (m : ℚ) + (L : ℚ) - 1 + 2 = (m : ℚ) + (L : ℚ) + 1 := by ring
  have e3 : (m : ℚ) + (L : ℚ) - 1 + 1 = (m : ℚ) + (L : ℚ) := by ring
  rw [e1, e2, e3]
  have h4 : (0 : ℚ) < (m : ℚ) + (L : ℚ) := by linarith
  have h5 : (0 : ℚ) < (m : ℚ) + (L : ℚ) + 1 := by linarith
  field_simp

/-- **Luby's uniform release theorem (Ideal Soliton):** under the Ideal Soliton distribution, an
encoding symbol is released with probability exactly `1 / k` at *every* stage of the LT process,
that is, for every number `L ∈ {1, …, k}` of unprocessed input symbols:
`∑_{d=1}^{k} ρ(d) · q(d, L) = 1 / k`. -/
theorem idealSoliton_release_uniform (k L : ℕ) (hL : 1 ≤ L) (hLk : L ≤ k) :
    ∑ d ∈ Icc 1 k, idealSoliton k d * releaseProb k d L = 1 / (k : ℚ) := by
  rcases Nat.lt_or_ge L k with hlt | hge
  · obtain ⟨m, hm⟩ : ∃ m, k = m + L + 1 := ⟨k - L - 1, by omega⟩
    have hsub : (range (m + 1)).image (fun j => j + 2) ⊆ Icc 1 k := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
      have := mem_range.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hzero : ∀ d ∈ Icc 1 k, d ∉ (range (m + 1)).image (fun j => j + 2) →
        idealSoliton k d * releaseProb k d L = 0 := by
      intro d hd hnot
      obtain ⟨hd1, hdk⟩ := mem_Icc.mp hd
      have hrel : releaseProb k d L = 0 := by
        by_cases h1 : d = 1
        · subst h1
          have hLk' : ¬ (L = k) := by omega
          simp only [releaseProb, hLk', ↓reduceIte]
        · have hbig : ¬ (L + d ≤ k + 1) := by
            intro hle
            apply hnot
            exact mem_image.mpr ⟨d - 2, mem_range.mpr (by omega), by omega⟩
          simp only [releaseProb, h1, hbig, and_false, ↓reduceIte]
      rw [hrel, mul_zero]
    rw [← sum_subset hsub hzero, sum_image (fun a _ b _ h => by omega)]
    have hterm : ∀ j ∈ range (m + 1), idealSoliton k (j + 2) * releaseProb k (j + 2) L =
        (1 / (((j : ℚ) + 2) * ((j : ℚ) + 1))) *
          ((L : ℚ) * (m.choose j : ℚ) / ((m + L + 1).choose (j + 2) : ℚ)) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [idealSoliton_of_two_le (by omega) (by omega)]
      have h1 : ¬ (j + 2 = 1) := by omega
      have h2 : 2 ≤ j + 2 := by omega
      have h3 : L + (j + 2) ≤ k + 1 := by omega
      have h4 : k - L - 1 = m := by omega
      simp only [releaseProb, h1, h2, h3, and_self, ↓reduceIte, Nat.add_sub_cancel, h4]
      rw [hm]
      push_cast
      ring
    rw [sum_congr rfl hterm, release_sum_aux m L hL, hm]
    push_cast
    ring
  · have hLeq : L = k := le_antisymm hLk hge
    subst hLeq
    rw [sum_eq_single 1]
    · simp only [idealSoliton_one, releaseProb, ↓reduceIte, mul_one]
    · intro d hd hd1
      obtain ⟨hd1', -⟩ := mem_Icc.mp hd
      have hbig : ¬ (L + d ≤ L + 1) := by omega
      simp only [releaseProb, hd1, hbig, and_false, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (mem_Icc.mpr ⟨le_refl 1, hL⟩) h

/-! ## Section 3: Independent Trials, Ripple Statistics, and Ripple Extinction -/

/-- Product weight of an outcome `b : Fin n → Bool` of `n` independent two-point trials, where a
single trial yields `c : Bool` with weight `w c`. -/
def trialWeight {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R) (b : Fin n → Bool) : R :=
  ∏ i, w (b i)

/-- **Marginal law of independent trials:** if `w true + w false = 1`, the total weight of the
outcomes `b` that take the value `c` on every coordinate of `S` is `(w c) ^ |S|`. -/
theorem trialWeight_marginal {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R)
    (hw : w true + w false = 1) (S : Finset (Fin n)) (c : Bool) :
    ∑ b : Fin n → Bool, trialWeight w b * (if ∀ i ∈ S, b i = c then 1 else 0) = w c ^ S.card := by
  classical
  have hfac : ∀ i : Fin n,
      ∑ x ∈ (univ : Finset Bool), w x * (if i ∈ S then (if x = c then (1 : R) else 0) else 1) =
        if i ∈ S then w c else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Fintype.sum_bool]
      cases c <;> simp
    · simp only [hi, ↓reduceIte, Fintype.sum_bool, mul_one]
      exact hw
  have hprod : ∏ i : Fin n,
      ∑ x ∈ (univ : Finset Bool), w x * (if i ∈ S then (if x = c then (1 : R) else 0) else 1) =
        w c ^ S.card := by
    rw [prod_congr rfl (fun i _ => hfac i), Fintype.prod_ite_mem, prod_const]
  rw [← hprod, prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl (fun b _ => ?_)
  rw [trialWeight, prod_mul_distrib]
  congr 1
  by_cases hall : ∀ i ∈ S, b i = c
  · rw [ite_eq_left hall]
    symm
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, hall i hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    symm
    apply prod_eq_zero (mem_univ i)
    simp only [hi, hne, ↓reduceIte]

/-- The weights of all outcomes of `n` independent trials sum to `1`. -/
theorem trialWeight_total {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R)
    (hw : w true + w false = 1) : ∑ b : Fin n → Bool, trialWeight w b = 1 := by
  have h := trialWeight_marginal (n := n) w hw ∅ true
  simpa using h

/-- The probability that all `n` independent trials yield the value `c` is `(w c) ^ n`. -/
theorem trialWeight_all {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R)
    (hw : w true + w false = 1) (c : Bool) :
    ∑ b : Fin n → Bool, trialWeight w b * (if ∀ i, b i = c then 1 else 0) = w c ^ n := by
  have h := trialWeight_marginal (n := n) w hw univ c
  simpa using h

/-- Number of successful trials (coordinates equal to `true`) in an outcome. -/
def successCount {n : ℕ} (b : Fin n → Bool) : ℕ := (univ.filter (fun i => b i = true)).card

/-- **Expectation of the number of successes:** `𝔼[X] = n · w true`. -/
theorem trialWeight_mean {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R)
    (hw : w true + w false = 1) :
    ∑ b : Fin n → Bool, trialWeight w b * (successCount b : R) = (n : R) * w true := by
  have hcount : ∀ b : Fin n → Bool,
      (successCount b : R) = ∑ i : Fin n, (if ∀ j ∈ ({i} : Finset (Fin n)), b j = true then 1 else 0) := by
    intro b
    simp only [successCount, card_filter, Nat.cast_sum, mem_singleton, forall_eq, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [hcount, mul_sum]
  rw [sum_comm]
  simp_rw [trialWeight_marginal w hw _ true, card_singleton, pow_one]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Second moment of the number of successes:** `𝔼[X²] = n · p + n (n - 1) · p²` with
`p = w true`. -/
theorem trialWeight_second_moment {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R)
    (hw : w true + w false = 1) :
    ∑ b : Fin n → Bool, trialWeight w b * (successCount b : R) ^ 2 =
      (n : R) * w true + (n : R) * ((n : R) - 1) * w true ^ 2 := by
  classical
  have hcount : ∀ b : Fin n → Bool, (successCount b : R) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (if ∀ l ∈ ({i, j} : Finset (Fin n)), b l = true then 1 else 0) := by
    intro b
    have h1 : (successCount b : R) = ∑ i : Fin n, (if b i = true then 1 else 0) := by
      simp only [successCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sq, h1, sum_mul_sum]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    by_cases hi : b i = true <;> by_cases hj : b j = true <;> simp [hi, hj]
  simp_rw [hcount, mul_sum]
  rw [sum_comm]
  have hinner : ∀ i : Fin n, ∑ b : Fin n → Bool, ∑ j : Fin n,
      trialWeight w b * (if ∀ l ∈ ({i, j} : Finset (Fin n)), b l = true then 1 else 0) =
        w true + ((n : R) - 1) * w true ^ 2 := by
    intro i
    rw [sum_comm]
    simp_rw [trialWeight_marginal w hw _ true]
    have hcard : ∀ j : Fin n, w true ^ ({i, j} : Finset (Fin n)).card =
        w true ^ 2 + (if j = i then w true - w true ^ 2 else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp
      · have hij : i ≠ j := fun h => hji h.symm
        rw [card_pair hij]
        simp [hji]
    simp_rw [hcard]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
    ring
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Variance of the number of successes:** `𝔼[X²] - 𝔼[X]² = n · p · (1 - p)` with `p = w true`. -/
theorem trialWeight_variance {R : Type*} [CommRing R] {n : ℕ} (w : Bool → R)
    (hw : w true + w false = 1) :
    (∑ b : Fin n → Bool, trialWeight w b * (successCount b : R) ^ 2) -
        (∑ b : Fin n → Bool, trialWeight w b * (successCount b : R)) ^ 2 =
      (n : R) * w true * (1 - w true) := by
  rw [trialWeight_second_moment w hw, trialWeight_mean w hw]
  ring

/-- The two-point release law of one encoding symbol at the stage with `L` unprocessed inputs under
the Ideal Soliton distribution: `true` (released) has weight `∑_d ρ(d) q(d, L)`. -/
def solitonReleaseLaw (k L : ℕ) (c : Bool) : ℚ :=
  if c then ∑ d ∈ Icc 1 k, idealSoliton k d * releaseProb k d L
  else 1 - ∑ d ∈ Icc 1 k, idealSoliton k d * releaseProb k d L

/-- **Zero-drift ripple with constant-order fluctuations (Ideal Soliton):** with `n` independent
encoding symbols, at every stage `L ∈ {1, …, k}` the number `X` of symbols released satisfies
`𝔼[X] = n / k`, `Var[X] = (n / k)(1 - 1 / k)`, and `ℙ[X = 0] = (1 - 1 / k) ^ n`. In particular for
`n = k` exactly one symbol is released in expectation while one is consumed, so the expected
ripple size stays at `1`, but the variance `1 - 1 / k` is of the same order as the mean. -/
theorem idealSoliton_ripple_statistics (k n L : ℕ) (hL : 1 ≤ L) (hLk : L ≤ k) :
    (∑ b : Fin n → Bool, trialWeight (solitonReleaseLaw k L) b * (successCount b : ℚ) =
        (n : ℚ) / (k : ℚ)) ∧
    ((∑ b : Fin n → Bool, trialWeight (solitonReleaseLaw k L) b * (successCount b : ℚ) ^ 2) -
        (∑ b : Fin n → Bool, trialWeight (solitonReleaseLaw k L) b * (successCount b : ℚ)) ^ 2 =
        (n : ℚ) / (k : ℚ) * (1 - 1 / (k : ℚ))) ∧
    (∑ b : Fin n → Bool, trialWeight (solitonReleaseLaw k L) b *
        (if ∀ i, b i = false then 1 else 0) = (1 - 1 / (k : ℚ)) ^ n) := by
  have hw : solitonReleaseLaw k L true + solitonReleaseLaw k L false = 1 := by
    simp only [solitonReleaseLaw, ↓reduceIte, Bool.false_eq_true]
    ring
  have ht : solitonReleaseLaw k L true = 1 / (k : ℚ) := by
    simp only [solitonReleaseLaw, ↓reduceIte]
    exact idealSoliton_release_uniform k L hL hLk
  have hf : solitonReleaseLaw k L false = 1 - 1 / (k : ℚ) := by
    simp only [solitonReleaseLaw, Bool.false_eq_true, ↓reduceIte]
    rw [idealSoliton_release_uniform k L hL hLk]
  refine ⟨?_, ?_, ?_⟩
  · rw [trialWeight_mean _ hw, ht]
    ring
  · rw [trialWeight_variance _ hw, ht]
    ring
  · rw [trialWeight_all _ hw false, hf]

/-- **Bernoulli lower bound:** `(1 - 1 / k) ^ k ≥ 1 / 4` for every `k ≥ 2`. -/
theorem quarter_le_one_sub_inv_pow (k : ℕ) (hk : 2 ≤ k) :
    (1 / 4 : ℚ) ≤ (1 - 1 / (k : ℚ)) ^ k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hb := one_add_mul_le_pow (a := -(1 / ((2 * m : ℕ) : ℚ))) (by
      have : (0 : ℚ) ≤ 1 / ((2 * m : ℕ) : ℚ) := by positivity
      have : 1 / ((2 * m : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (by push_cast; linarith)]
        push_cast
        linarith
      linarith) m
    have h12 : (1 / 2 : ℚ) ≤ (1 - 1 / ((2 * m : ℕ) : ℚ)) ^ m := by
      have he : 1 + (m : ℚ) * -(1 / ((2 * m : ℕ) : ℚ)) = 1 / 2 := by
        push_cast
        field_simp
        ring
      rw [he, ← sub_eq_add_neg] at hb
      exact hb
    calc (1 / 4 : ℚ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ ((1 - 1 / ((2 * m : ℕ) : ℚ)) ^ m) ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
      _ = (1 - 1 / ((2 * m : ℕ) : ℚ)) ^ (2 * m) := by rw [← pow_mul, mul_comm]
  · have hm : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hk0 : (0 : ℚ) < 2 * (m : ℚ) + 1 := by linarith
    have ha_nonneg : (0 : ℚ) ≤ 1 - 1 / ((2 * m + 1 : ℕ) : ℚ) := by
      push_cast
      rw [sub_nonneg, div_le_one hk0]
      linarith
    have hb := one_add_mul_le_pow (a := -(1 / ((2 * m + 1 : ℕ) : ℚ))) (by
      have : 1 / ((2 * m + 1 : ℕ) : ℚ) ≤ 1 := by
        push_cast
        rw [div_le_one hk0]
        linarith
      linarith) m
    have h1 : ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) ≤ (1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) ^ m := by
      have he : 1 + (m : ℚ) * -(1 / ((2 * m + 1 : ℕ) : ℚ)) = ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by
        push_cast
        field_simp
        ring
      rw [he, ← sub_eq_add_neg] at hb
      exact hb
    have h0 : (0 : ℚ) ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) := by positivity
    have hlow : (1 / 4 : ℚ) ≤
        (1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) * (((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ^ 2 := by
      have hexp : (1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) * (((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ^ 2 =
          (2 * (m : ℚ) * ((m : ℚ) + 1) ^ 2) / (2 * (m : ℚ) + 1) ^ 3 := by
        push_cast
        field_simp
        ring
      rw [hexp, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((m : ℚ) - 1), sq_nonneg (m : ℚ)]
    calc (1 / 4 : ℚ)
        ≤ (1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) * (((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ^ 2 := hlow
      _ ≤ (1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) * ((1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) ha_nonneg
      _ = (1 - 1 / ((2 * m + 1 : ℕ) : ℚ)) ^ (2 * m + 1) := by ring

/-- **Ripple extinction of the Ideal Soliton distribution:** even with `n = c · k` encoding symbols
(a `c`-fold redundancy), the probability `(1 - 1 / k) ^ n` that *no* symbol is released at a given
stage is at least `4 ^ (-c)`, independently of `k ≥ 2`. At the first stage (`L = k`) this event
means that no degree-one symbol is present, so decoding cannot start: the failure probability of
the Ideal Soliton distribution is at least `4 ^ (-c)`, and failure probability `δ` forces
`c ≥ log₄ (1 / δ)`, i.e. `Ω(k log (1 / δ))` encoding symbols. -/
theorem idealSoliton_ripple_extinction (k c : ℕ) (hk : 2 ≤ k) :
    (1 / 4 : ℚ) ^ c ≤ (1 - 1 / (k : ℚ)) ^ (c * k) := by
  rw [mul_comm c k, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (quarter_le_one_sub_inv_pow k hk) c

/-! ## Section 4: The Robust Soliton Distribution -/

/-- The **Robust Soliton correction** `τ` with spike position `s = k / R` and logarithmic spike
weight `ℓ = ln (R / δ)`: `τ(d) = R / (d k) = 1 / (s d)` for `1 ≤ d < s`, `τ(s) = R ln (R / δ) / k
= ℓ / s`, and `τ(d) = 0` for `d > s`. -/
noncomputable def robustTau (s : ℕ) (ℓ : ℝ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d < s then 1 / ((s : ℝ) * (d : ℝ))
  else if d = s then ℓ / (s : ℝ)
  else 0

/-- The Robust Soliton correction is non-negative when the spike weight is. -/
theorem robustTau_nonneg (s : ℕ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (d : ℕ) : 0 ≤ robustTau s ℓ d := by
  unfold robustTau
  split_ifs <;> positivity

/-- The harmonic numbers are non-negative. -/
theorem harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ ((harmonic n : ℚ) : ℝ) := by
  have h : (0 : ℚ) ≤ harmonic n := by
    unfold harmonic
    exact sum_nonneg (fun i _ => by positivity)
  exact_mod_cast h

/-- The harmonic number as a real sum. -/
theorem harmonic_cast_eq (D : ℕ) :
    ((harmonic D : ℚ) : ℝ) = ∑ i ∈ range D, 1 / ((i : ℝ) + 1) := by
  unfold harmonic
  push_cast
  exact sum_congr rfl (fun i _ => (one_div _).symm)

/-- The harmonic number `H_D` is positive for `D ≥ 1`. -/
theorem harmonic_pos_real (D : ℕ) (hD : 1 ≤ D) : (0 : ℝ) < ((harmonic D : ℚ) : ℝ) := by
  rw [harmonic_cast_eq]
  apply sum_pos
  · intro i _
    positivity
  · exact ⟨0, mem_range.mpr (by omega)⟩

/-- **Mass of the correction:** `∑_{d=1}^{k} τ(d) = (H_{s-1} + ℓ) / s` for `1 ≤ s ≤ k`. -/
theorem robustTau_sum (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∑ d ∈ Icc 1 k, robustTau s ℓ d = (((harmonic (s - 1) : ℚ) : ℝ) + ℓ) / (s : ℝ) := by
  have hsub : Icc 1 s ⊆ Icc 1 k := Icc_subset_Icc_right hsk
  have hzero : ∀ d ∈ Icc 1 k, d ∉ Icc 1 s → robustTau s ℓ d = 0 := by
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    have h1 : ¬ (1 ≤ d ∧ d < s) := by omega
    have h2 : ¬ (d = s) := by omega
    simp only [robustTau, h1, h2, ↓reduceIte]
  rw [← sum_subset hsub hzero]
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [sum_Icc_succ_top (by omega)]
  have hlast : robustTau (m + 1) ℓ (m + 1) = ℓ / ((m + 1 : ℕ) : ℝ) := by
    simp only [robustTau, lt_irrefl, and_false, ↓reduceIte]
  have hterm : ∀ d ∈ Icc 1 m, robustTau (m + 1) ℓ d = (1 / ((m + 1 : ℕ) : ℝ)) * ((d : ℝ))⁻¹ := by
    intro d hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp hd
    have h3 : 1 ≤ d ∧ d < m + 1 := ⟨h1, by omega⟩
    simp only [robustTau, h3, and_self, ↓reduceIte]
    rw [one_div, one_div, mul_inv]
  rw [hlast, sum_congr rfl hterm, ← mul_sum, Nat.add_sub_cancel, harmonic_eq_sum_Icc]
  push_cast
  ring

/-- **Degree-weighted mass of the correction:** `∑_{d=1}^{k} d · τ(d) = (s - 1) / s + ℓ`. -/
theorem robustTau_weighted_sum (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∑ d ∈ Icc 1 k, (d : ℝ) * robustTau s ℓ d = ((s : ℝ) - 1) / (s : ℝ) + ℓ := by
  have hsub : Icc 1 s ⊆ Icc 1 k := Icc_subset_Icc_right hsk
  have hzero : ∀ d ∈ Icc 1 k, d ∉ Icc 1 s → (d : ℝ) * robustTau s ℓ d = 0 := by
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    have h1 : ¬ (1 ≤ d ∧ d < s) := by omega
    have h2 : ¬ (d = s) := by omega
    simp only [robustTau, h1, h2, ↓reduceIte, mul_zero]
  rw [← sum_subset hsub hzero]
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [sum_Icc_succ_top (by omega)]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlast : ((m + 1 : ℕ) : ℝ) * robustTau (m + 1) ℓ (m + 1) = ℓ := by
    simp only [robustTau, lt_irrefl, and_false, ↓reduceIte]
    field_simp
  have hterm : ∀ d ∈ Icc 1 m, (d : ℝ) * robustTau (m + 1) ℓ d = 1 / ((m + 1 : ℕ) : ℝ) := by
    intro d hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp hd
    have h3 : 1 ≤ d ∧ d < m + 1 := ⟨h1, by omega⟩
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      linarith
    simp only [robustTau, h3, and_self, ↓reduceIte]
    field_simp
  rw [hlast, sum_congr rfl hterm, sum_const, Nat.card_Icc, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The **Robust Soliton normaliser** `β = ∑_{d=1}^{k} (ρ(d) + τ(d))`. -/
noncomputable def robustBeta (k s : ℕ) (ℓ : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 k, (((idealSoliton k d : ℚ) : ℝ) + robustTau s ℓ d)

/-- **Closed form of the normaliser:** `β = 1 + (H_{s-1} + ℓ) / s`. -/
theorem robustBeta_eq (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) :
    robustBeta k s ℓ = 1 + (((harmonic (s - 1) : ℚ) : ℝ) + ℓ) / (s : ℝ) := by
  unfold robustBeta
  rw [sum_add_distrib, robustTau_sum k s ℓ hs hsk, ← Rat.cast_sum, idealSoliton_sum k (hs.trans hsk)]
  push_cast
  ring

/-- The normaliser satisfies `β ≥ 1` when the spike weight is non-negative. -/
theorem one_le_robustBeta (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ) :
    1 ≤ robustBeta k s ℓ := by
  rw [robustBeta_eq k s ℓ hs hsk]
  have h := harmonic_nonneg' (s - 1)
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have : 0 ≤ (((harmonic (s - 1) : ℚ) : ℝ) + ℓ) / (s : ℝ) := by positivity
  linarith

/-- The **Robust Soliton distribution** `μ(d) = (ρ(d) + τ(d)) / β`. -/
noncomputable def robustSoliton (k s : ℕ) (ℓ : ℝ) (d : ℕ) : ℝ :=
  (((idealSoliton k d : ℚ) : ℝ) + robustTau s ℓ d) / robustBeta k s ℓ

/-- The Robust Soliton distribution is non-negative. -/
theorem robustSoliton_nonneg (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ) (d : ℕ) :
    0 ≤ robustSoliton k s ℓ d := by
  have hβ := one_le_robustBeta k s ℓ hs hsk hℓ
  have h1 : (0 : ℝ) ≤ ((idealSoliton k d : ℚ) : ℝ) := by exact_mod_cast idealSoliton_nonneg k d
  have h2 := robustTau_nonneg s ℓ hℓ d
  unfold robustSoliton
  positivity

/-- **Normalisation:** the Robust Soliton distribution sums to `1`. -/
theorem robustSoliton_sum (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ) :
    ∑ d ∈ Icc 1 k, robustSoliton k s ℓ d = 1 := by
  have hβ := one_le_robustBeta k s ℓ hs hsk hℓ
  unfold robustSoliton
  rw [← sum_div]
  change robustBeta k s ℓ / robustBeta k s ℓ = 1
  exact div_self (by linarith)

/-- **Expected initial ripple of the Robust Soliton distribution:** with `n = k β` encoding symbols
the expected number of degree-one symbols is `k β μ(1) = 1 + k / s = 1 + R`, versus exactly `1`
for the Ideal Soliton distribution with `n = k`. -/
theorem robustSoliton_initial_ripple (k s : ℕ) (ℓ : ℝ) (hs : 2 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ) :
    (k : ℝ) * robustBeta k s ℓ * robustSoliton k s ℓ 1 = 1 + (k : ℝ) / (s : ℝ) := by
  have hβ := one_le_robustBeta k s ℓ (by omega) hsk hℓ
  have hβ0 : robustBeta k s ℓ ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs.trans hsk
    linarith
  have hs0 : (s : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hτ : robustTau s ℓ 1 = 1 / (s : ℝ) := by
    have h3 : 1 ≤ 1 ∧ 1 < s := ⟨le_refl 1, by omega⟩
    simp only [robustTau, h3, and_self, ↓reduceIte, Nat.cast_one, mul_one]
  unfold robustSoliton
  rw [idealSoliton_one, hτ]
  push_cast
  field_simp

/-- **Mean degree of the Robust Soliton distribution:**
`∑_{d=1}^{k} d · μ(d) = (H_k + (s - 1) / s + ℓ) / β`. -/
theorem robustSoliton_mean (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∑ d ∈ Icc 1 k, (d : ℝ) * robustSoliton k s ℓ d =
      (((harmonic k : ℚ) : ℝ) + ((s : ℝ) - 1) / (s : ℝ) + ℓ) / robustBeta k s ℓ := by
  have hsplit : ∀ d ∈ Icc 1 k, (d : ℝ) * robustSoliton k s ℓ d =
      ((((d : ℚ) * idealSoliton k d : ℚ) : ℝ) + (d : ℝ) * robustTau s ℓ d) / robustBeta k s ℓ := by
    intro d _
    unfold robustSoliton
    push_cast
    ring
  rw [sum_congr rfl hsplit, ← sum_div, sum_add_distrib, ← Rat.cast_sum,
    idealSoliton_mean k (hs.trans hsk), robustTau_weighted_sum k s ℓ hs hsk]
  ring

/-- **Logarithmic mean degree:** the Robust Soliton mean degree is at most `H_k + 1 + ℓ`, hence
`O(ln (k / δ))` for Luby's choice `ℓ = ln (R / δ)`. -/
theorem robustSoliton_mean_le (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ) :
    ∑ d ∈ Icc 1 k, (d : ℝ) * robustSoliton k s ℓ d ≤ ((harmonic k : ℚ) : ℝ) + 1 + ℓ := by
  rw [robustSoliton_mean k s ℓ hs hsk]
  have hβ := one_le_robustBeta k s ℓ hs hsk hℓ
  have hH := harmonic_nonneg' k
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hfrac : ((s : ℝ) - 1) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs']
    linarith
  have hfrac0 : 0 ≤ ((s : ℝ) - 1) / (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    apply div_nonneg <;> linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Luby's overhead bound:** with spike position `s` (so `R = k / s`) and `ℓ = ln (R / δ)`, the
number `k β` of encoding symbols satisfies `k β ≤ k + R (1 + ln (k / δ))`. For Luby's
`R = c ln (k / δ) √k` this is `k + O(√k ln² (k / δ))`. -/
theorem luby_robust_overhead (k s : ℕ) (δ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) (hδ : 0 < δ) :
    (k : ℝ) * robustBeta k s (Real.log ((k : ℝ) / ((s : ℝ) * δ))) ≤
      (k : ℝ) + (k : ℝ) / (s : ℝ) * (1 + Real.log ((k : ℝ) / δ)) := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hs.trans hsk
  rw [robustBeta_eq k s _ hs hsk]
  have hH : ((harmonic (s - 1) : ℚ) : ℝ) ≤ 1 + Real.log (s : ℝ) := by
    have h := harmonic_le_one_add_log (s - 1)
    rcases Nat.eq_or_lt_of_le hs with h1 | h1
    · rw [← h1]
      simp
    · have hpos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      have hle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
      exact h.trans (by linarith [Real.log_le_log hpos hle])
  have hlog : Real.log ((k : ℝ) / ((s : ℝ) * δ)) = Real.log ((k : ℝ) / δ) - Real.log (s : ℝ) := by
    rw [Real.log_div hk'.ne' (mul_pos hs' hδ).ne', Real.log_mul hs'.ne' hδ.ne',
      Real.log_div hk'.ne' hδ.ne']
    ring
  rw [hlog]
  have hks : (0 : ℝ) < (k : ℝ) / (s : ℝ) := div_pos hk' hs'
  have hexp : (k : ℝ) * (1 + (((harmonic (s - 1) : ℚ) : ℝ) +
      (Real.log ((k : ℝ) / δ) - Real.log (s : ℝ))) / (s : ℝ)) =
      (k : ℝ) + (k : ℝ) / (s : ℝ) * (((harmonic (s - 1) : ℚ) : ℝ) +
        (Real.log ((k : ℝ) / δ) - Real.log (s : ℝ))) := by
    field_simp
  rw [hexp]
  have := mul_le_mul_of_nonneg_left
    (show ((harmonic (s - 1) : ℚ) : ℝ) + (Real.log ((k : ℝ) / δ) - Real.log (s : ℝ)) ≤
      1 + Real.log ((k : ℝ) / δ) by linarith) hks.le
  linarith

/-- **Robust start-up:** with `n ≥ k β` encoding symbols drawn from the Robust Soliton
distribution, the probability `(1 - μ(1)) ^ n` that no degree-one symbol is present (so decoding
cannot even start) is at most `exp (-(1 + k / s)) = exp (-(1 + R))`. -/
theorem robustSoliton_start_failure_le (k s n : ℕ) (ℓ : ℝ) (hs : 2 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ)
    (hn : (k : ℝ) * robustBeta k s ℓ ≤ (n : ℝ)) :
    (1 - robustSoliton k s ℓ 1) ^ n ≤ Real.exp (-(1 + (k : ℝ) / (s : ℝ))) := by
  have hμ0 := robustSoliton_nonneg k s ℓ (by omega) hsk hℓ 1
  have hsum := robustSoliton_sum k s ℓ (by omega) hsk hℓ
  have hμ1 : robustSoliton k s ℓ 1 ≤ 1 := by
    rw [← hsum]
    exact single_le_sum (fun d _ => robustSoliton_nonneg k s ℓ (by omega) hsk hℓ d)
      (mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  have hrip := robustSoliton_initial_ripple k s ℓ hs hsk hℓ
  calc (1 - robustSoliton k s ℓ 1) ^ n
      ≤ Real.exp (-(robustSoliton k s ℓ 1)) ^ n :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) n
    _ = Real.exp ((n : ℝ) * -(robustSoliton k s ℓ 1)) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp (-(1 + (k : ℝ) / (s : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hn hμ0
        linarith

/-- **The Robust Soliton distribution never has negative ripple drift:** at every stage
`L ∈ {1, …, k}` an encoding symbol drawn from the Robust Soliton distribution is released with
probability at least `1 / (k β)`. With `n = k β` encoding symbols the expected number released per
stage is therefore at least `1`, on top of the `1 + k / s` symbols of the initial ripple. -/
theorem robustSoliton_release_ge (k s : ℕ) (ℓ : ℝ) (hs : 1 ≤ s) (hsk : s ≤ k) (hℓ : 0 ≤ ℓ) (L : ℕ)
    (hL : 1 ≤ L) (hLk : L ≤ k) :
    1 / ((k : ℝ) * robustBeta k s ℓ) ≤
      ∑ d ∈ Icc 1 k, robustSoliton k s ℓ d * ((releaseProb k d L : ℚ) : ℝ) := by
  have hβ := one_le_robustBeta k s ℓ hs hsk hℓ
  have hβ0 : (0 : ℝ) < robustBeta k s ℓ := by linarith
  have hterm : ∀ d ∈ Icc 1 k,
      (((idealSoliton k d * releaseProb k d L : ℚ) : ℝ)) / robustBeta k s ℓ ≤
        robustSoliton k s ℓ d * ((releaseProb k d L : ℚ) : ℝ) := by
    intro d _
    have hq : (0 : ℝ) ≤ ((releaseProb k d L : ℚ) : ℝ) := by
      exact_mod_cast releaseProb_nonneg k d L
    have hτ := robustTau_nonneg s ℓ hℓ d
    unfold robustSoliton
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ0]
    push_cast
    nlinarith
  have hsum := sum_le_sum hterm
  rw [← sum_div, ← Rat.cast_sum, idealSoliton_release_uniform k L hL hLk] at hsum
  have he : (((1 / (k : ℚ) : ℚ)) : ℝ) / robustBeta k s ℓ = 1 / ((k : ℝ) * robustBeta k s ℓ) := by
    push_cast
    rw [div_div]
  rw [he] at hsum
  exact hsum

/-! ## Section 5: Coverage and the `Ω(k log k)` Coupon-Collector Barrier -/

/-- Exactly `C(k - 1, d)` of the `C(k, d)` neighbour sets of size `d` avoid a fixed input symbol
`j`. -/
theorem card_powersetCard_avoiding (k d : ℕ) (j : Fin k) :
    ((powersetCard d (univ : Finset (Fin k))).filter (fun S => j ∉ S)).card = (k - 1).choose d := by
  have hset : (powersetCard d (univ : Finset (Fin k))).filter (fun S => j ∉ S) =
      powersetCard d (univ.erase j) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hc, hj⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun h => hj (h ▸ hx), mem_univ x⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hc, fun hj => (mem_erase.mp (hs hj)).1 rfl⟩
  rw [hset, card_powersetCard, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

/-- **Miss probability of one encoding symbol:** a uniformly random neighbour set of size `d ≤ k`
avoids a fixed input symbol with probability `C(k - 1, d) / C(k, d) = 1 - d / k`. -/
theorem miss_prob_eq (k d : ℕ) (hk : 1 ≤ k) (hd : d ≤ k) :
    ((k - 1).choose d : ℚ) / (k.choose d : ℚ) = 1 - (d : ℚ) / (k : ℚ) := by
  have hC : (0 : ℚ) < (k.choose d : ℚ) := by exact_mod_cast Nat.choose_pos hd
  have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have h := Nat.choose_mul_succ_eq (k - 1) d
  rw [Nat.sub_add_cancel hk] at h
  have h' : ((k - 1).choose d : ℚ) * (k : ℚ) = (k.choose d : ℚ) * ((k : ℚ) - (d : ℚ)) := by
    have := congrArg (Nat.cast : ℕ → ℚ) h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd] at this
    exact this
  rw [div_eq_iff hC.ne']
  field_simp
  linarith

/-- **Averaged miss probability:** if the output degree is drawn from a distribution `Ω` on
`{1, …, k}` with mean `a = ∑ d Ω_d`, one encoding symbol misses a fixed input symbol with
probability `∑_d Ω_d (1 - d / k) = 1 - a / k`. -/
theorem miss_prob_average (k : ℕ) (Ω : ℕ → ℝ) (a : ℝ) (hsum : ∑ d ∈ Icc 1 k, Ω d = 1)
    (hmean : ∑ d ∈ Icc 1 k, (d : ℝ) * Ω d = a) :
    ∑ d ∈ Icc 1 k, Ω d * (1 - (d : ℝ) / (k : ℝ)) = 1 - a / (k : ℝ) := by
  have hterm : ∀ d ∈ Icc 1 k, Ω d * (1 - (d : ℝ) / (k : ℝ)) = Ω d - (d : ℝ) * Ω d / (k : ℝ) := by
    intro d _
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_div, hsum, hmean]

/-- Elementary bound `exp (-2 x) ≤ 1 - x` on `0 ≤ x ≤ 1 / 2`. -/
theorem exp_neg_two_mul_le_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

/-- **`Ω(k log k)` edge barrier for LT codes without pre-coding:** let the output degree have
mean `a ≤ k / 2` and let `n` encoding symbols be collected. A fixed input symbol is covered by no
encoding symbol with probability `(1 - a / k) ^ n`, which lower-bounds the failure probability of
*every* decoder. If this is at most `k ^ (-c)`, then the decoding graph has at least
`a · n ≥ (c / 2) · k · ln k` edges. -/
theorem lt_coverage_edge_lower_bound (k n : ℕ) (a c : ℝ) (hk : 1 ≤ k) (ha0 : 0 ≤ a)
    (ha : 2 * a ≤ (k : ℝ)) (herr : (1 - a / (k : ℝ)) ^ n ≤ (k : ℝ) ^ (-c)) :
    c / 2 * (k : ℝ) * Real.log (k : ℝ) ≤ a * (n : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ a / (k : ℝ) := div_nonneg ha0 hk0.le
  have hx1 : a / (k : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hk0]
    linarith
  have hlow : Real.exp (-(2 * (a / (k : ℝ)))) ^ n ≤ (1 - a / (k : ℝ)) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub _ hx0 hx1) n
  rw [← Real.exp_nat_mul] at hlow
  have hchain := hlow.trans herr
  rw [Real.rpow_def_of_pos hk0, Real.exp_le_exp] at hchain
  have hmul := mul_le_mul_of_nonneg_left hchain hk0.le
  have he : (k : ℝ) * ((n : ℝ) * -(2 * (a / (k : ℝ)))) = -(2 * (a * (n : ℝ))) := by
    field_simp
  rw [he] at hmul
  nlinarith

/-- **Logarithmic average degree:** in the setting of `lt_coverage_edge_lower_bound` with at most
`n ≤ (1 + ε) k` collected symbols, the mean output degree satisfies
`a ≥ c · ln k / (2 (1 + ε))`; a constant mean degree is therefore impossible for LT codes. -/
theorem lt_average_degree_lower_bound (k n : ℕ) (a c ε : ℝ) (hk : 1 ≤ k) (ha0 : 0 ≤ a)
    (ha : 2 * a ≤ (k : ℝ)) (hε : 0 ≤ ε) (hn : (n : ℝ) ≤ (1 + ε) * (k : ℝ))
    (herr : (1 - a / (k : ℝ)) ^ n ≤ (k : ℝ) ^ (-c)) :
    c * Real.log (k : ℝ) / (2 * (1 + ε)) ≤ a := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := lt_coverage_edge_lower_bound k n a c hk ha0 ha herr
  have h2 : a * (n : ℝ) ≤ a * ((1 + ε) * (k : ℝ)) := mul_le_mul_of_nonneg_left hn ha0
  rw [div_le_iff₀ (by linarith)]
  have h3 : c / 2 * (k : ℝ) * Real.log (k : ℝ) ≤ a * ((1 + ε) * (k : ℝ)) := h.trans h2
  have h4 : (c / 2 * Real.log (k : ℝ)) * (k : ℝ) ≤ (a * (1 + ε)) * (k : ℝ) := by linarith
  have h5 := le_of_mul_le_mul_right h4 hk0
  linarith

/-- **Expected-coverage form of the coupon-collector barrier:** if the expected number
`k (1 - a / k) ^ n` of uncovered input symbols is at most `1`, then the decoding graph has at
least `(1 / 2) · k · ln k` edges. -/
theorem lt_expected_uncovered_edge_bound (k n : ℕ) (a : ℝ) (hk : 1 ≤ k) (ha0 : 0 ≤ a)
    (ha : 2 * a ≤ (k : ℝ)) (hexp : (k : ℝ) * (1 - a / (k : ℝ)) ^ n ≤ 1) :
    1 / 2 * (k : ℝ) * Real.log (k : ℝ) ≤ a * (n : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have herr : (1 - a / (k : ℝ)) ^ n ≤ (k : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hk0]
    linarith
  exact lt_coverage_edge_lower_bound k n a 1 hk ha0 ha herr

/-! ## Section 6: The LT Encoder, the Peeling Decoder, and Concrete Witnesses -/

/-- The **LT encoder** over `GF(2)`: each encoding symbol is the XOR of the input symbols in its
neighbour set. -/
def ltEncode {k : ℕ} (syms : List (Finset (Fin k))) (x : Fin k → ZMod 2) : List (ZMod 2) :=
  syms.map (fun S => ∑ j ∈ S, x j)

/-- Input symbol `j` is **covered** when it is a neighbour of at least one encoding symbol. -/
def Covered {k : ℕ} (syms : List (Finset (Fin k))) (j : Fin k) : Prop := ∃ S ∈ syms, j ∈ S

/-- **Coverage is necessary for every decoder:** if some input symbol is uncovered, the encoding
map is not injective, so no decoder (peeling, Gaussian elimination, or otherwise) recovers the
message. -/
theorem ltEncode_not_injective_of_uncovered {k : ℕ} (syms : List (Finset (Fin k))) (j : Fin k)
    (h : ¬ Covered syms j) : ¬ Function.Injective (ltEncode syms) := by
  intro hinj
  have heq : ltEncode syms (fun _ => 0) = ltEncode syms (Pi.single j 1) := by
    unfold ltEncode
    apply List.map_congr_left
    intro S hS
    have hj : j ∉ S := fun hjS => h ⟨S, hS, hjS⟩
    rw [sum_const_zero]
    symm
    apply sum_eq_zero
    intro i hi
    exact Pi.single_eq_of_ne (fun hij : i = j => hj (hij ▸ hi)) 1
  have hfun := congrFun (hinj heq) j
  rw [Pi.single_eq_same] at hfun
  exact absurd hfun (by decide)

/-- The **ripple**: input symbols that some encoding symbol determines once the symbols in `known`
are subtracted, i.e. encoding symbols with exactly one unknown neighbour. -/
def ripple {k : ℕ} (syms : List (Finset (Fin k))) (known : Finset (Fin k)) : Finset (Fin k) :=
  univ.filter (fun j => ∃ S ∈ syms, S \ known = {j})

/-- One round of the **peeling (belief-propagation) decoder**: add the ripple to the known set. -/
def peelStep {k : ℕ} (syms : List (Finset (Fin k))) (known : Finset (Fin k)) : Finset (Fin k) :=
  known ∪ ripple syms known

/-- The set of input symbols recovered by the peeling decoder after `n` rounds. -/
def peel {k : ℕ} (syms : List (Finset (Fin k))) : ℕ → Finset (Fin k)
  | 0 => ∅
  | n + 1 => peelStep syms (peel syms n)

/-- **Soundness of peeling:** two messages with the same encoding agree on every input symbol
recovered by the peeling decoder. -/
theorem peel_sound {k : ℕ} (syms : List (Finset (Fin k))) (x x' : Fin k → ZMod 2)
    (h : ltEncode syms x = ltEncode syms x') (n : ℕ) : ∀ j ∈ peel syms n, x j = x' j := by
  induction n with
  | zero =>
    intro j hj
    simp [peel] at hj
  | succ n ih =>
    intro j hj
    simp only [peel, peelStep, mem_union] at hj
    rcases hj with hj | hj
    · exact ih j hj
    · simp only [ripple, mem_filter, mem_univ, true_and] at hj
      obtain ⟨S, hS, hSj⟩ := hj
      have hsum : ∑ i ∈ S, x i = ∑ i ∈ S, x' i := by
        unfold ltEncode at h
        exact (List.map_inj_left.mp h) S hS
      rw [← sum_inter_add_sum_sdiff S (peel syms n) x, ← sum_inter_add_sum_sdiff S (peel syms n) x',
        hSj, sum_singleton, sum_singleton,
        sum_congr rfl (fun i hi => ih i (mem_inter.mp hi).2)] at hsum
      exact add_left_cancel hsum

/-- **Successful peeling implies unique decodability.** -/
theorem peel_univ_injective {k : ℕ} (syms : List (Finset (Fin k))) (n : ℕ)
    (h : peel syms n = univ) : Function.Injective (ltEncode syms) := by
  intro x x' hxx
  funext j
  exact peel_sound syms x x' hxx n j (h ▸ mem_univ j)

/-- **Peeling recovers only covered symbols.** -/
theorem peel_subset_covered {k : ℕ} (syms : List (Finset (Fin k))) (n : ℕ) :
    ∀ j ∈ peel syms n, Covered syms j := by
  induction n with
  | zero =>
    intro j hj
    simp [peel] at hj
  | succ n ih =>
    intro j hj
    simp only [peel, peelStep, mem_union] at hj
    rcases hj with hj | hj
    · exact ih j hj
    · simp only [ripple, mem_filter, mem_univ, true_and] at hj
      obtain ⟨S, hS, hSj⟩ := hj
      have hjS : j ∈ S \ peel syms n := by
        rw [hSj]
        exact mem_singleton_self j
      exact ⟨S, hS, (mem_sdiff.mp hjS).1⟩

/-- **Ripple extinction stalls the decoder:** once the ripple is empty, no further input symbol is
ever recovered. -/
theorem peel_stuck_of_ripple_empty {k : ℕ} (syms : List (Finset (Fin k))) (n : ℕ)
    (h : ripple syms (peel syms n) = ∅) : ∀ m, peel syms (n + m) = peel syms n := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : peel syms (n + (m + 1)) = peelStep syms (peel syms (n + m)) := rfl
    rw [hstep, ih, peelStep, h, union_empty]

/-- A successful LT instance on `k = 4` input symbols: a degree-one symbol starts a chain. -/
def chainSyms : List (Finset (Fin 4)) := [{0}, {0, 1}, {1, 2}, {2, 3}]

/-- An LT instance on `k = 4` input symbols whose ripple goes extinct after one round. -/
def stallSyms : List (Finset (Fin 4)) := [{0}, {1, 2}, {2, 3}, {1, 3}]

/-- An LT instance on `k = 3` input symbols with no degree-one symbol that is nevertheless
uniquely decodable by Gaussian elimination. -/
def cycleSyms : List (Finset (Fin 3)) := [{0, 1}, {1, 2}, {0, 2}, {0, 1, 2}]

/-- **Concrete peeling witnesses:**
1. `chainSyms` is decoded completely by `4` peeling rounds;
2. on `stallSyms` the ripple is empty after one round and only input `0` is ever recovered;
3. `cycleSyms` has an empty initial ripple, so peeling recovers nothing, although every input
   symbol is covered. -/
theorem decide_peeling_witnesses :
    peel chainSyms 4 = univ ∧
    (peel stallSyms 1 = {0} ∧ ripple stallSyms (peel stallSyms 1) = ∅ ∧ peel stallSyms 4 = {0}) ∧
    (ripple cycleSyms ∅ = ∅ ∧ peel cycleSyms 3 = ∅ ∧ ∀ j : Fin 3, ∃ S ∈ cycleSyms, j ∈ S) := by
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- **Ripple extinction is not information-theoretic failure:** the encoding map of `cycleSyms` is
injective (maximum-likelihood decoding succeeds), although the peeling decoder stalls
immediately. -/
theorem cycleSyms_injective_but_peeling_stalls :
    Function.Injective (ltEncode cycleSyms) ∧ peel cycleSyms 3 = ∅ := by
  refine ⟨?_, by decide⟩
  intro x x' h
  simp only [ltEncode, cycleSyms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h01, h12, h02, h012⟩ := h
  rw [sum_pair (by decide), sum_pair (by decide)] at h01 h12 h02
  have e3 : ∀ y : Fin 3 → ZMod 2, ∑ j ∈ ({0, 1, 2} : Finset (Fin 3)), y j = y 0 + y 1 + y 2 := by
    intro y
    rw [sum_insert (by decide), sum_pair (by decide)]
    ring
  rw [e3, e3] at h012
  have h2 : x 2 = x' 2 := by linear_combination h012 - h01
  have h1 : x 1 = x' 1 := by linear_combination h12 - h2
  have h0 : x 0 = x' 0 := by linear_combination h01 - h1
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- **Concrete soliton and release witnesses:**
1. the Ideal Soliton distribution for `k = 6`;
2. exact release counts: of the `C(6, 3) = 20` neighbour sets of size `3` in `{0, …, 5}`, exactly
   `C(t, 1) · (5 - t)` are released when input `t` is processed (`0, 4, 6, 6, 4, 0`);
3. the uniform release probability `1 / 6` at the stage with `L = 3` unprocessed inputs. -/
theorem decide_soliton_witnesses :
    (idealSoliton 6 1 = 1 / 6 ∧ idealSoliton 6 2 = 1 / 2 ∧ idealSoliton 6 3 = 1 / 6 ∧
      idealSoliton 6 4 = 1 / 12 ∧ idealSoliton 6 5 = 1 / 20 ∧ idealSoliton 6 6 = 1 / 30) ∧
    ((releasedAt 6 3 0).card = 0 ∧ (releasedAt 6 3 1).card = 4 ∧ (releasedAt 6 3 2).card = 6 ∧
      (releasedAt 6 3 3).card = 6 ∧ (releasedAt 6 3 4).card = 4 ∧ (releasedAt 6 3 5).card = 0) ∧
    ∑ d ∈ Icc 1 6, idealSoliton 6 d * releaseProb 6 d 3 = 1 / 6 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [idealSoliton]
  · norm_num [idealSoliton]
  · norm_num [idealSoliton]
  · norm_num [idealSoliton]
  · norm_num [idealSoliton]
  · norm_num [idealSoliton]
  · rw [card_releasedAt 6 3 0 (by norm_num) (by norm_num)]; rfl
  · rw [card_releasedAt 6 3 1 (by norm_num) (by norm_num)]; rfl
  · rw [card_releasedAt 6 3 2 (by norm_num) (by norm_num)]; rfl
  · rw [card_releasedAt 6 3 3 (by norm_num) (by norm_num)]; rfl
  · rw [card_releasedAt 6 3 4 (by norm_num) (by norm_num)]; rfl
  · rw [card_releasedAt 6 3 5 (by norm_num) (by norm_num)]; rfl
  · exact idealSoliton_release_uniform 6 3 (by norm_num) (by norm_num)

/-! ## Section 7: Peeling from Side Information, Unique Neighbours, and Counting -/

/-- The peeling decoder started from an initial set `known` of input symbols (for example the
unerased positions of a parity-check code on the erasure channel). -/
def peelFrom {k : ℕ} (syms : List (Finset (Fin k))) (known : Finset (Fin k)) : ℕ → Finset (Fin k)
  | 0 => known
  | n + 1 => peelStep syms (peelFrom syms known n)

/-- Peeling from the empty set is the plain LT peeling decoder. -/
theorem peelFrom_empty {k : ℕ} (syms : List (Finset (Fin k))) (n : ℕ) :
    peelFrom syms ∅ n = peel syms n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [peelFrom, peel, ih]

/-- The known set only grows during peeling. -/
theorem peelFrom_mono {k : ℕ} (syms : List (Finset (Fin k))) (known : Finset (Fin k)) (n : ℕ) :
    peelFrom syms known n ⊆ peelFrom syms known (n + 1) := by
  intro j hj
  simp only [peelFrom, peelStep, mem_union]
  exact Or.inl hj

/-- **Unique neighbours force progress:** let `E` be the set of initially unknown symbols and
suppose every non-empty `U ⊆ E` has a *unique-neighbour* symbol, i.e. some encoding (or check)
symbol `S` meeting `U` in exactly one element. Then peeling from `univ \ E` recovers every symbol
within `|E|` rounds. Equivalently: peeling can only fail on erasure patterns containing a stopping
set. -/
theorem peelFrom_univ_of_unique_neighbors {k : ℕ} (syms : List (Finset (Fin k)))
    (E : Finset (Fin k)) (h : ∀ U ⊆ E, U.Nonempty → ∃ S ∈ syms, ∃ j, S ∩ U = {j}) :
    peelFrom syms (univ \ E) E.card = univ := by
  have hsub : ∀ t, univ \ peelFrom syms (univ \ E) t ⊆ E := by
    intro t
    induction t with
    | zero =>
      intro x hx
      simp only [peelFrom, mem_sdiff, mem_univ, true_and, not_not] at hx
      exact hx
    | succ t ih =>
      intro x hx
      apply ih
      simp only [mem_sdiff, mem_univ, true_and] at hx ⊢
      exact fun hmem => hx (peelFrom_mono syms _ t hmem)
  have hcard : ∀ t, (univ \ peelFrom syms (univ \ E) t).card + t ≤ E.card ∨
      univ \ peelFrom syms (univ \ E) t = ∅ := by
    intro t
    induction t with
    | zero =>
      left
      have h0 : univ \ peelFrom syms (univ \ E) 0 = E := by
        ext x
        simp [peelFrom]
      rw [h0]
      omega
    | succ t ih =>
      have hmono : univ \ peelFrom syms (univ \ E) (t + 1) ⊆ univ \ peelFrom syms (univ \ E) t :=
        sdiff_subset_sdiff (Subset.refl _) (peelFrom_mono syms _ t)
      rcases ih with ih | ih
      · by_cases hne : (univ \ peelFrom syms (univ \ E) t).Nonempty
        · left
          obtain ⟨S, hS, j, hSj⟩ := h _ (hsub t) hne
          have hjU : j ∈ univ \ peelFrom syms (univ \ E) t := by
            have hj : j ∈ S ∩ (univ \ peelFrom syms (univ \ E) t) := by
              rw [hSj]
              exact mem_singleton_self j
            exact (mem_inter.mp hj).2
          have hjnew : j ∈ peelFrom syms (univ \ E) (t + 1) := by
            simp only [peelFrom, peelStep, mem_union, ripple, mem_filter, mem_univ, true_and]
            right
            refine ⟨S, hS, ?_⟩
            rw [← hSj]
            ext x
            simp only [mem_sdiff, mem_inter, mem_univ, true_and]
          have hlt : (univ \ peelFrom syms (univ \ E) (t + 1)).card <
              (univ \ peelFrom syms (univ \ E) t).card := by
            apply card_lt_card
            refine ⟨hmono, fun hrev => ?_⟩
            have hj' := hrev hjU
            simp only [mem_sdiff, mem_univ, true_and] at hj'
            exact hj' hjnew
          omega
        · right
          rw [not_nonempty_iff_eq_empty] at hne
          exact subset_empty.mp (hne ▸ hmono)
      · right
        exact subset_empty.mp (ih ▸ hmono)
  have hfinal : univ \ peelFrom syms (univ \ E) E.card = ∅ := by
    rcases hcard E.card with h1 | h1
    · have h0 : (univ \ peelFrom syms (univ \ E) E.card).card = 0 := by omega
      exact card_eq_zero.mp h0
    · exact h1
  ext x
  simp only [mem_univ, iff_true]
  by_contra hx
  have hmem : x ∈ univ \ peelFrom syms (univ \ E) E.card := mem_sdiff.mpr ⟨mem_univ x, hx⟩
  rw [hfinal] at hmem
  exact absurd hmem (notMem_empty x)

/-- **Stopping sets block peeling:** if `U` is disjoint from the initially known set and no
encoding (or check) symbol meets `U` in exactly one element, then no element of `U` is ever
recovered. -/
theorem peelFrom_disjoint_of_stopping_set {k : ℕ} (syms : List (Finset (Fin k)))
    (known U : Finset (Fin k)) (hdisj : Disjoint known U)
    (hstop : ∀ S ∈ syms, (S ∩ U).card ≠ 1) : ∀ n, Disjoint (peelFrom syms known n) U := by
  intro n
  induction n with
  | zero => exact hdisj
  | succ n ih =>
    rw [disjoint_left] at ih ⊢
    intro j hj hjU
    simp only [peelFrom, peelStep, mem_union, ripple, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨S, hS, hSj⟩
    · exact ih hj hjU
    · apply hstop S hS
      have hjS : j ∈ S := by
        have hj' : j ∈ S \ peelFrom syms known n := by
          rw [hSj]
          exact mem_singleton_self j
        exact (mem_sdiff.mp hj').1
      have hset : S ∩ U = {j} := by
        ext x
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hxS, hxU⟩
          have hx' : x ∈ S \ peelFrom syms known n :=
            mem_sdiff.mpr ⟨hxS, fun hxk => ih hxk hxU⟩
          rw [hSj] at hx'
          exact mem_singleton.mp hx'
        · rintro rfl
          exact ⟨hjS, hjU⟩
      rw [hset, card_singleton]

/-- **Counting converse (no negative overhead):** if the LT encoding map on `k` input bits is
injective, then at least `k` encoding symbols were collected. -/
theorem ltEncode_injective_length {k : ℕ} (syms : List (Finset (Fin k)))
    (h : Function.Injective (ltEncode syms)) : k ≤ syms.length := by
  have hinj : Function.Injective
      (fun (x : Fin k → ZMod 2) (i : Fin syms.length) => ∑ j ∈ syms[i], x j) := by
    intro x y hxy
    apply h
    unfold ltEncode
    apply List.map_congr_left
    intro S hS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    exact congrFun hxy ⟨i, hi⟩
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

/-- The Ideal Soliton distribution indexed by `i = d - 1 ∈ {0, …, k - 1}` sums to `1`. -/
theorem idealSoliton_sum_range (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, idealSoliton k (i + 1) = 1 := by
  rw [← idealSoliton_sum k hk, range_eq_Ico, sum_Ico_add' (fun d => idealSoliton k d) 0 k 1]
  simp only [zero_add, Ico_add_one_right_eq_Icc]

/-- The Ideal Soliton distribution is strictly positive on `{1, …, k}`. -/
theorem idealSoliton_pos {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) : 0 < idealSoliton k d := by
  rcases Nat.eq_or_lt_of_le hd with h1 | h1
  · rw [← h1, idealSoliton_one]
    have : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  · rw [idealSoliton_of_two_le h1 hdk]
    have hd2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast h1
    have h3 : (0 : ℚ) < (d : ℚ) * ((d : ℚ) - 1) := by nlinarith
    positivity

end PNP.Luby02SolitonFountainRippleCore
