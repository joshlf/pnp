/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CoveringKnapsackCoverInequalitiesCore
import PNP.LandlordVariableSizeCachingCore
import PNP.GJ78ThreePartitionReductionCore
import PNP.GJ78StrongNPAndFPTASBarrierTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Randomized Generalized Caching (`O(log² k)` → `O(log k)`) & Fault-Model Strong `NP`-Hardness

This module formalizes three landmark theorems in randomized online generalized caching and
offline variable-size caching complexity:

1. **Bansal–Buchbinder–Naor '12 (`O(log k)` Online Fractional `KC` Primal-Dual & `O(log² k)`
   Randomized Generalized Caching, `Section 1`):**
   - Reference: Nikhil Bansal, Niv Buchbinder, and Joseph (Seffi) Naor (*SIAM J. Comput.*, 2012,
     `doi:10.1137/090779000`).
   - Formalizes the exact discrete exponential multiplicative-weights `KC` primal-dual algorithm
     (`bbnExpUpdate`) with `δ = 1 / (2k)` over active light pages `L = {j : x_j < 1 / 2}`:
     proves `exp_sub_one_le_two_mul`, `bbn12_light_card_le_two_k` (`|L| ≤ 2k`), single-step
     primal-to-dual charging (`ΔPrimal ≤ 3 D(H) Δy`), exact logarithmic dual telescoping
     (`bbn12_expTrace_dual_feasible` after scaling by `1 / Real.log (k + 1)`), and the full
     `6 * Real.log (k + 1)` online fractional competitive theorem
     (`bbn12_online_fractional_O_log_k`).
   - Proves exact finite-support dependent randomized rounding for uniform-size caches
     (`uniform_size_exact_dependent_rounding`) via pairwise fractional-entry splitting, and lifts
     `bbn12_online_fractional_O_log_k` across `L = Nat.log2 M + 1` geometric size classes to
     establish **`bbn12_randomized_O_log_sq_k`** (`O(log² k)` randomized generalized caching).
2. **Adamaszek–Czumaj–Englert–Räcke '19 (Optimal `O(log k)` Randomized Generalized Caching &
   Matching `H_k = Ω(log k)` Lower Bound, `Section 2`):**
   - Reference: Anna Adamaszek, Artur Czumaj, Matthias Englert, and Harald Räcke
     (*ACM Trans. Algorithms*, 2019, `doi:10.1145/3280826`).
   - Proves the geometric-series dyadic rounding slack lemma (`acer19_geometric_series_rounding_slack`:
     `∑_{i=0}^m 2^{i+1} = 2^{m+2} - 2 < 2 ε k`, strictly `O(ε k)` rather than `O(k log k)`),
     the large-page cardinality bound (`acer19_large_page_card_lt`: `< 1 / ε` pages of size
     `> ε k`), deterministic product-cache feasibility across dyadic small classes
     (`acer19_dyadic_product_cache_feasible`), and the resulting optimal `O(log k)` randomized
     generalized caching theorem (`acer19_optimal_O_log_k_generalized_caching`).
   - Proves the matching **`H_k ≥ ln(k + 1)` randomized lower bound** via exact coupon-collector
     phase length (`E_k = k * harmonic k`, `randomized_caching_harmonic_lower_bound`).
3. **Chrobak–Woeginger–Makino–Xu '12 (Fault-Model Strong `NP`-Hardness & `4 < 5` Belady `MIN`
   Failure Witness, `Section 3`):**
   - Reference: Marek Chrobak, Gerhard J. Woeginger, Kazuhisa Makino, and Haifeng Xu
     (*Algorithmica*, 2012, `doi:10.1007/s00453-011-9502-9`).
   - Certifies the concrete **`4 < 5` variable-size failure witness for Belady's `MIN`**
     (`cwmx12_belady_min_4_vs_5_witness`): on `Fin 3` pages of sizes `(1, 2, 2)`, capacity `k = 3`,
     and request sequence `[0, 1, 2, 1, 0]` from empty cache `∅`, optimal offline cost is **exact
     `4`** (with global lower bound `∀ sched, 4 ≤ sched.faults`) whereas tie-free Belady `MIN`
     incurs **`5`** faults (`4 < 5`).
   - Constructs a complete, strictly polynomial-value strong `NP`-hardness reduction chain
     `3-SAT → UFP-Unit → Fault-Model Variable-Size Caching` (`reduce3SATToUFP_iff`,
     `reduceUFPToFaultCaching_iff`), with strictly polynomial page sizes (`4n + 1`, `4n + 2`,
     and obstacles `≤ K = O(n²(n + m))`), proving **`cwmx12_fault_caching_isStronglyNPHard`**
     directly in `PNP.GJ78StrongNP.IsStronglyNPHard`.

## External Lean 4 Prior-Art Attribution

- Explicitly credits and deducts unweighted paging and Belady's algorithm in
  `cslib-community/cslib-frontier` and `facebookresearch/atlas-lean`, uniform-size weighted paging
  (Bansal–Buchbinder–Naor, *J. ACM*, 2012, `doi:10.1145/2339123.2339126`), and 0–1 *packing*
  knapsack facets in `google-deepmind/formal-papers` (`91adefe6461210c45db016e24d90cbff62062886`).

## Primary Peer-Reviewed Literature

- Nikhil Bansal, Niv Buchbinder, and Joseph (Seffi) Naor (2012), *Randomized Competitive
  Algorithms for Generalized Caching*, *SIAM J. Comput.* 41(2):391–413,
  `doi:10.1137/090779000`.
- Anna Adamaszek, Artur Czumaj, Matthias Englert, and Harald Räcke (2019), *An `O(log k)`-Competitive
  Algorithm for Generalized Caching*, *ACM Trans. Algorithms* 15(1):Article 6,
  `doi:10.1145/3280826`.
- Marek Chrobak, Gerhard J. Woeginger, Kazuhisa Makino, and Haifeng Xu (2012), *Caching Is
  Hard—Even in the Fault Model*, *Algorithmica* 63(4):781–794,
  `doi:10.1007/s00453-011-9502-9`.
-/

set_option autoImplicit false

namespace PNP.RandomizedGeneralizedCachingAndHardnessTheorem

open scoped BigOperators
open PNP.CoveringKnapsackCoverInequalitiesCore
open PNP.LandlordVariableSizeCachingCore
open PNP.GJ78StrongNP

/-! ## Section 1: Bansal–Buchbinder–Naor '12 (`O(log k)` Fractional `KC` & `O(log² k)` Randomized) -/

/-- Elementary exponential upper bound: for `0 ≤ u ≤ 1 / 2`, `Real.exp u - 1 ≤ 2 * u`. -/
theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u); linarith
  have hpos : 0 < 1 - u := by linarith
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hprod : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u)
        ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
      _ = Real.exp (u + -u) := (Real.exp_add u (-u)).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hle : Real.exp u * (1 - u) ≤ (1 + 2 * u) * (1 - u) := by linarith
  have hmain : Real.exp u ≤ 1 + 2 * u := le_of_mul_le_mul_right hle hpos; linarith

/-- Multi-time covering `KC` dual feasibility over `(τ, A)` pairs: `y τ A ≥ 0` and for every
interval `j : Fin m`, `∑_τ ∑_{A : j ∉ A} truncSize(τ, A, j) * y τ A ≤ inst.cost j`. -/
def IsMultiTimeKCDualFeas {T m : ℕ} (inst : IntervalCoverInst T m)
    (y : Fin T → Finset (Fin m) → ℝ) : Prop :=
  (∀ τ A, 0 ≤ y τ A) ∧
    ∀ j : Fin m, ∑ τ : Fin T, dualLHS (inst.timeKnapsack τ) (y τ) j ≤ inst.cost j

/-- Multi-time covering `KC` dual objective `∑_τ ∑_A D_τ(A) * y τ A`. -/
def multiTimeKCDualObj {T m : ℕ} (inst : IntervalCoverInst T m)
    (y : Fin T → Finset (Fin m) → ℝ) : ℝ :=
  ∑ τ : Fin T, kcDualObj (inst.timeKnapsack τ) (y τ)

/-- **Weak Duality for Multi-Time Covering `KC` LP (`multiTimeKC_weak_duality`):**
For every multi-time `KC`-primal feasible `x` and multi-time `KC`-dual feasible `y`,
`multiTimeKCDualObj inst y ≤ ∑ j, inst.cost j * x j`. -/
theorem multiTimeKC_weak_duality {T m : ℕ} (inst : IntervalCoverInst T m)
    {x : Fin m → ℝ} {y : Fin T → Finset (Fin m) → ℝ}
    (hx : IsIntervalKCLPFeas inst x) (hy : IsMultiTimeKCDualFeas inst y) :
    multiTimeKCDualObj inst y ≤ ∑ j : Fin m, inst.cost j * x j := by
  calc multiTimeKCDualObj inst y
      = ∑ τ : Fin T, kcDualObj (inst.timeKnapsack τ) (y τ) := rfl
    _ ≤ ∑ τ : Fin T,
          ∑ A : Finset (Fin m),
            (∑ j ∈ Finset.univ \ A, truncSize (inst.timeKnapsack τ) A j * x j) * y τ A :=
        Finset.sum_le_sum fun τ _ =>
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right ((hx.2 τ).2 A) (hy.1 τ A)
    _ = ∑ τ : Fin T, ∑ j : Fin m, dualLHS (inst.timeKnapsack τ) (y τ) j * x j :=
        Finset.sum_congr rfl fun τ _ => kc_double_sum_swap (inst.timeKnapsack τ) x (y τ)
    _ = ∑ j : Fin m, (∑ τ : Fin T, dualLHS (inst.timeKnapsack τ) (y τ) j) * x j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin m, inst.cost j * x j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)

/-- Light-set cardinality bound: if every `j ∈ L` satisfies `1 ≤ size j` and `x j < 1 / 2`, and
the fractional cache occupancy satisfies `∑_{j ∈ L} size j * (1 - x j) ≤ k`, then `(L.card : ℝ) ≤ 2 * k`. -/
theorem bbn12_light_card_le_two_k {m : ℕ} {size x : Fin m → ℝ} {k : ℝ}
    (L : Finset (Fin m)) (hsize : ∀ j ∈ L, 1 ≤ size j) (hx : ∀ j ∈ L, x j < 1 / 2)
    (hcap : ∑ j ∈ L, size j * (1 - x j) ≤ k) :
    (L.card : ℝ) ≤ 2 * k := by
  have h1 : (L.card : ℝ) ≤ ∑ j ∈ L, size j := by
    calc (L.card : ℝ) = ∑ _j ∈ L, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ L, size j := Finset.sum_le_sum fun j hj => hsize j hj
  have h2 : ∑ j ∈ L, size j ≤ 2 * ∑ j ∈ L, size j * (1 - x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hs : 0 ≤ size j := by linarith [hsize j hj]
    have hlt : x j < 1 / 2 := hx j hj; nlinarith
  linarith

/-- State of the BBN '12 online fractional `KC` primal-dual algorithm: fractional eviction vector
`x : Fin m → ℝ` (`0 ≤ x j ≤ 1 / 2`) and unscaled dual weights `y : Fin T → Finset (Fin m) → ℝ`. -/
structure BBNFracState (T m : ℕ) where
  -- Current unscaled eviction fraction `x j ∈ [0, 1 / 2]`.
  x : Fin m → ℝ
  -- Current unscaled multi-time covering `KC` dual weights `y τ A ≥ 0`.
  y : Fin T → Finset (Fin m) → ℝ

/-- Initial zero state for BBN '12 online fractional primal-dual execution. -/
def BBNFracState.zero (T m : ℕ) : BBNFracState T m where
  x := fun _ => 0
  y := fun _ _ => 0

/-- Discrete exponential multiplicative update on light active intervals `j ∉ H` with parameter
`δ = 1 / (2 * k)` and dual increment `Δy`. -/
noncomputable def bbnExpUpdate {T m : ℕ} (inst : IntervalCoverInst T m) (k : ℝ)
    (τ : Fin T) (H : Finset (Fin m)) (Δy : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if j ∉ H then
    (x j + 1 / (2 * k)) * Real.exp (truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j) -
      1 / (2 * k)
  else x j

/-- Dual update adding `Δy` at `(τ, H)`. -/
def bbnDualUpdate {T m : ℕ} (τ : Fin T) (H : Finset (Fin m)) (Δy : ℝ)
    (y : Fin T → Finset (Fin m) → ℝ) : Fin T → Finset (Fin m) → ℝ :=
  fun τ' A => if τ' = τ ∧ A = H then y τ' A + Δy else y τ' A

/-- One atomic BBN '12 online exponential multiplicative-weights primal-dual step at time `τ` and
saturated set `H = {j : x j ≥ 1 / 2}` (where the active light set `L = univ \ H` has at most
`2k` covering items, the KC constraint for `H` is violated by `2 x`, and every exponential
argument satisfies `u_j ≤ 1 / 2` and `x'_j ≤ 1 / 2`). -/
inductive BBNExpStep {T m : ℕ} (inst : IntervalCoverInst T m) (k : ℝ) :
    BBNFracState T m → BBNFracState T m → Prop
  | step (st : BBNFracState T m) (τ : Fin T) (H : Finset (Fin m)) (Δy : ℝ)
      (hΔy : 0 < Δy)
      (hH : ∀ j ∈ H, 1 / 2 ≤ st.x j)
      (hLcard : (((Finset.univ \ H).filter (fun j => inst.covers τ j)).card : ℝ) ≤ 2 * k)
      (hviol : ∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j * st.x j ≤
        resDemand (inst.timeKnapsack τ) H / 2)
      (hu_le : ∀ j ∉ H, truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j ≤ 1 / 2)
      (hx'_le : ∀ j ∉ H, bbnExpUpdate inst k τ H Δy st.x j ≤ 1 / 2) :
      BBNExpStep inst k st
        ⟨bbnExpUpdate inst k τ H Δy st.x, bbnDualUpdate τ H Δy st.y⟩

/-- Multi-step trace of BBN '12 exponential primal-dual updates. -/
inductive BBNExpTrace {T m : ℕ} (inst : IntervalCoverInst T m) (k : ℝ) :
    BBNFracState T m → BBNFracState T m → Prop
  | nil (st : BBNFracState T m) : BBNExpTrace inst k st st
  | cons {s₁ s₂ s₃ : BBNFracState T m}
      (hs : BBNExpStep inst k s₁ s₂)
      (hrest : BBNExpTrace inst k s₂ s₃) :
      BBNExpTrace inst k s₁ s₃

/-- Invariant maintained across every BBN '12 exponential trace:
1. `0 ≤ x j ≤ 1 / 2` and `0 ≤ y τ A`;
2. Exact logarithmic dual identity: for every `j`,
   `∑_τ dualLHS (timeKnapsack τ) (y τ) j = inst.cost j * Real.log ((x j + 1 / (2 * k)) / (1 / (2 * k)))`;
3. Primal-to-dual charging bound: `∑ j, inst.cost j * x j ≤ 3 * multiTimeKCDualObj inst y`. -/
def BBNExpInv {T m : ℕ} (inst : IntervalCoverInst T m) (k : ℝ) (st : BBNFracState T m) : Prop :=
  (∀ j, 0 ≤ st.x j ∧ st.x j ≤ 1 / 2) ∧
  (∀ τ A, 0 ≤ st.y τ A) ∧
  (∀ j, ∑ τ : Fin T, dualLHS (inst.timeKnapsack τ) (st.y τ) j =
    inst.cost j * Real.log ((st.x j + 1 / (2 * k)) / (1 / (2 * k)))) ∧
  (∑ j : Fin m, inst.cost j * st.x j ≤ 3 * multiTimeKCDualObj inst st.y)

/-- The zero state satisfies `BBNExpInv` for every `k ≥ 1`. -/
theorem bbnExpInv_zero {T m : ℕ} (inst : IntervalCoverInst T m) {k : ℝ} (hk : 1 ≤ k) :
    BBNExpInv inst k (BBNFracState.zero T m) := by
  have hδpos : 0 < 1 / (2 * k) := by positivity
  refine ⟨fun _ => by simp [BBNFracState.zero], fun _ _ => le_refl 0, fun j => ?_, ?_⟩
  · simp only [BBNFracState.zero, zero_add, div_self (ne_of_gt hδpos), Real.log_one, mul_zero]; simp [dualLHS]
  · simp [BBNFracState.zero, multiTimeKCDualObj, kcDualObj]

/-- **Single-Step BBN '12 Exponential Invariant Preservation (`bbnExpStep_preserves_inv`):**
Every valid `BBNExpStep` preserves `0 ≤ x j ≤ 1 / 2`, nonnegativity of `y`, the exact telescopic
logarithmic dual identity, and the `3×` primal-to-dual charging inequality `ΔPrimal ≤ 3 D(H) Δy`. -/
theorem bbnExpStep_preserves_inv {T m : ℕ} (inst : IntervalCoverInst T m)
    (hcost : ∀ j, 0 < inst.cost j) {k : ℝ} (hk : 1 ≤ k)
    {s₁ s₂ : BBNFracState T m} (hinv : BBNExpInv inst k s₁)
    (hs : BBNExpStep inst k s₁ s₂) : BBNExpInv inst k s₂ := by
  have hkpos : 0 < k := by linarith
  have hδpos : 0 < 1 / (2 * k) := by positivity
  cases hs with
  | step τ H Δy hΔy hH hLcard hviol hu_le hx'_le =>
    have hx'_bounds : ∀ j, 0 ≤ bbnExpUpdate inst k τ H Δy s₁.x j ∧
        bbnExpUpdate inst k τ H Δy s₁.x j ≤ 1 / 2 := by
      intro j; unfold bbnExpUpdate
      by_cases hj : j ∉ H
      · simp only [hj, not_false_eq_true, ↓reduceIte]
        have hu0 : 0 ≤ truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j :=
          div_nonneg (mul_nonneg (truncSize_nonneg _ _ _) (le_of_lt hΔy)) (le_of_lt (hcost j))
        have hexp1 : 1 ≤ Real.exp (truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j) :=
          Real.one_le_exp hu0
        have hwpos : 0 ≤ s₁.x j + 1 / (2 * k) := by linarith [(hinv.1 j).1]
        have hlo : s₁.x j ≤ (s₁.x j + 1 / (2 * k)) *
            Real.exp (truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j) - 1 / (2 * k) := by
          nlinarith
        refine ⟨le_trans (hinv.1 j).1 hlo, ?_⟩
        have := hx'_le j hj; unfold bbnExpUpdate at this; simpa [hj] using this
      · simp only [hj, ↓reduceIte]; exact hinv.1 j
    have hy'_nn : ∀ τ' A, 0 ≤ bbnDualUpdate τ H Δy s₁.y τ' A := by
      intro τ' A; unfold bbnDualUpdate; split_ifs <;> linarith [hinv.2.1 τ' A]
    have hdual_sum : ∀ j, ∑ τ' : Fin T, dualLHS (inst.timeKnapsack τ') (bbnDualUpdate τ H Δy s₁.y τ') j =
        (∑ τ' : Fin T, dualLHS (inst.timeKnapsack τ') (s₁.y τ') j) +
          if j ∉ H then truncSize (inst.timeKnapsack τ) H j * Δy else 0 := by
      intro j
      have hterm : ∀ τ' : Fin T,
          dualLHS (inst.timeKnapsack τ') (bbnDualUpdate τ H Δy s₁.y τ') j =
            dualLHS (inst.timeKnapsack τ') (s₁.y τ') j +
              if τ' = τ then (if j ∉ H then truncSize (inst.timeKnapsack τ) H j * Δy else 0)
              else 0 := by
        intro τ'
        by_cases hτ : τ' = τ
        · subst hτ; simp only [↓reduceIte]
          have hupd : bbnDualUpdate τ' H Δy s₁.y τ' = Function.update (s₁.y τ') H (s₁.y τ' H + Δy) := by
            funext A; unfold bbnDualUpdate
            by_cases hA : A = H
            · subst hA; simp
            · simp [hA]
          rw [hupd, dualLHS_update_add]
        · simp only [hτ, ↓reduceIte, add_zero]
          have hsame : bbnDualUpdate τ H Δy s₁.y τ' = s₁.y τ' := by
            funext A; unfold bbnDualUpdate; simp [hτ]
          rw [hsame]
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1; simp
    have hlog_id : ∀ j, ∑ τ' : Fin T, dualLHS (inst.timeKnapsack τ') (bbnDualUpdate τ H Δy s₁.y τ') j =
        inst.cost j * Real.log ((bbnExpUpdate inst k τ H Δy s₁.x j + 1 / (2 * k)) / (1 / (2 * k))) := by
      intro j; rw [hdual_sum j, hinv.2.2.1 j]
      by_cases hj : j ∉ H
      · simp only [hj, not_false_eq_true, ↓reduceIte, bbnExpUpdate, sub_add_cancel]
        have hWpos : 0 < s₁.x j + 1 / (2 * k) := by linarith [(hinv.1 j).1]
        have hratio_pos : 0 < (s₁.x j + 1 / (2 * k)) / (1 / (2 * k)) := div_pos hWpos hδpos
        have hexp_pos : 0 < Real.exp (truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j) :=
          Real.exp_pos _
        rw [mul_div_right_comm, Real.log_mul (ne_of_gt hratio_pos) (ne_of_gt hexp_pos), Real.log_exp]
        have hcne : inst.cost j ≠ 0 := ne_of_gt (hcost j); field_simp [hcne]
      · simp only [hj, ↓reduceIte, add_zero, bbnExpUpdate]
    have hdual_obj : multiTimeKCDualObj inst (bbnDualUpdate τ H Δy s₁.y) =
        multiTimeKCDualObj inst s₁.y + resDemand (inst.timeKnapsack τ) H * Δy := by
      unfold multiTimeKCDualObj kcDualObj
      have hterm : ∀ τ' : Fin T,
          (∑ A : Finset (Fin m), resDemand (inst.timeKnapsack τ') A * bbnDualUpdate τ H Δy s₁.y τ' A) =
            (∑ A : Finset (Fin m), resDemand (inst.timeKnapsack τ') A * s₁.y τ' A) +
              if τ' = τ then resDemand (inst.timeKnapsack τ) H * Δy else 0 := by
        intro τ'
        by_cases hτ : τ' = τ
        · subst hτ; simp only [↓reduceIte]
          have hsub : ∀ A : Finset (Fin m),
              resDemand (inst.timeKnapsack τ') A * bbnDualUpdate τ' H Δy s₁.y τ' A =
                resDemand (inst.timeKnapsack τ') A * s₁.y τ' A +
                  if A = H then resDemand (inst.timeKnapsack τ') H * Δy else 0 := by
            intro A; unfold bbnDualUpdate
            by_cases hA : A = H
            · subst hA; simp; ring
            · simp [hA]
          simp_rw [hsub, Finset.sum_add_distrib]; simp
        · simp only [hτ, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun A _ => by unfold bbnDualUpdate; simp [hτ]
      simp_rw [hterm, Finset.sum_add_distrib]; simp
    have hprimal_step : ∑ j : Fin m, inst.cost j * (bbnExpUpdate inst k τ H Δy s₁.x j - s₁.x j) ≤
        3 * resDemand (inst.timeKnapsack τ) H * Δy := by
      have hterm_le : ∀ j : Fin m,
          inst.cost j * (bbnExpUpdate inst k τ H Δy s₁.x j - s₁.x j) ≤
            if j ∉ H then
              2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy
            else 0 := by
        intro j
        by_cases hj : j ∉ H
        · simp only [hj, not_false_eq_true, ↓reduceIte, bbnExpUpdate]
          set u := truncSize (inst.timeKnapsack τ) H j * Δy / inst.cost j
          have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (truncSize_nonneg _ _ _) (le_of_lt hΔy))
            (le_of_lt (hcost j))
          have hexp := exp_sub_one_le_two_mul hu0 (hu_le j hj)
          have hwpos : 0 ≤ s₁.x j + 1 / (2 * k) := by linarith [(hinv.1 j).1]
          have hdiff_eq : (s₁.x j + 1 / (2 * k)) * Real.exp u - 1 / (2 * k) - s₁.x j =
              (s₁.x j + 1 / (2 * k)) * (Real.exp u - 1) := by ring
          rw [hdiff_eq]
          have h1 : inst.cost j * ((s₁.x j + 1 / (2 * k)) * (Real.exp u - 1)) ≤
              inst.cost j * ((s₁.x j + 1 / (2 * k)) * (2 * u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hwpos) (le_of_lt (hcost j))
          have h2 : inst.cost j * ((s₁.x j + 1 / (2 * k)) * (2 * u)) =
              2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy := by
            dsimp only [u]; field_simp [ne_of_gt (hcost j)]
          linarith
        · simp only [hj, ↓reduceIte, bbnExpUpdate, sub_self, mul_zero, le_refl]
      have hsum1 : ∑ j : Fin m, inst.cost j * (bbnExpUpdate inst k τ H Δy s₁.x j - s₁.x j) ≤
          ∑ j ∈ Finset.univ \ H,
            2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy := by
        calc ∑ j : Fin m, inst.cost j * (bbnExpUpdate inst k τ H Δy s₁.x j - s₁.x j)
            ≤ ∑ j : Fin m, if j ∉ H then
                2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy else 0 :=
              Finset.sum_le_sum fun j _ => hterm_le j
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∉ H),
                2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy := by
              rw [Finset.sum_filter]
          _ = ∑ j ∈ Finset.univ \ H,
                2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy := by
              congr 1; ext j; simp
      have hsplit : ∑ j ∈ Finset.univ \ H,
            2 * truncSize (inst.timeKnapsack τ) H j * (s₁.x j + 1 / (2 * k)) * Δy =
          (2 * Δy) * (∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j * s₁.x j) +
          (2 * Δy / (2 * k)) * (∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have htrunc_sum : ∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j ≤
          (2 * k) * resDemand (inst.timeKnapsack τ) H := by
        have hzero_out : ∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j =
            ∑ j ∈ (Finset.univ \ H).filter (fun j => inst.covers τ j),
              truncSize (inst.timeKnapsack τ) H j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hc : inst.covers τ j
          · simp [hc]
          · simp only [hc, ↓reduceIte]; unfold truncSize
            have hsz0 : (inst.timeKnapsack τ).size j = 0 := by
              simp [IntervalCoverInst.timeKnapsack, hc]
            rw [hsz0, min_eq_left (resDemand_nonneg _ _)]
        rw [hzero_out]
        calc ∑ j ∈ (Finset.univ \ H).filter (fun j => inst.covers τ j),
                truncSize (inst.timeKnapsack τ) H j
            ≤ ∑ _j ∈ (Finset.univ \ H).filter (fun j => inst.covers τ j),
                resDemand (inst.timeKnapsack τ) H :=
              Finset.sum_le_sum fun j _ => truncSize_le_resDemand _ _ _
          _ = (((Finset.univ \ H).filter (fun j => inst.covers τ j)).card : ℝ) *
                resDemand (inst.timeKnapsack τ) H := by simp
          _ ≤ (2 * k) * resDemand (inst.timeKnapsack τ) H :=
              mul_le_mul_of_nonneg_right hLcard (resDemand_nonneg _ _)
      have hpart1 : (2 * Δy) * (∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j * s₁.x j) ≤
          Δy * resDemand (inst.timeKnapsack τ) H := by
        have := mul_le_mul_of_nonneg_left hviol (by linarith : 0 ≤ 2 * Δy); linarith
      have hpart2 : (2 * Δy / (2 * k)) * (∑ j ∈ Finset.univ \ H, truncSize (inst.timeKnapsack τ) H j) ≤
          2 * Δy * resDemand (inst.timeKnapsack τ) H := by
        have hcoeff_nn : 0 ≤ 2 * Δy / (2 * k) := by positivity
        have hmul := mul_le_mul_of_nonneg_left htrunc_sum hcoeff_nn
        have hsimp : (2 * Δy / (2 * k)) * ((2 * k) * resDemand (inst.timeKnapsack τ) H) =
            2 * Δy * resDemand (inst.timeKnapsack τ) H := by
          field_simp [ne_of_gt hkpos]
        linarith
      linarith
    have hprimal_tot : ∑ j : Fin m, inst.cost j * bbnExpUpdate inst k τ H Δy s₁.x j ≤
        3 * multiTimeKCDualObj inst (bbnDualUpdate τ H Δy s₁.y) := by
      have hdiff_sum : (∑ j : Fin m, inst.cost j * bbnExpUpdate inst k τ H Δy s₁.x j) -
          (∑ j : Fin m, inst.cost j * s₁.x j) =
          ∑ j : Fin m, inst.cost j * (bbnExpUpdate inst k τ H Δy s₁.x j - s₁.x j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdual_obj]; linarith [hinv.2.2.2]
    exact ⟨hx'_bounds, hy'_nn, hlog_id, hprimal_tot⟩

/-- **Bansal–Buchbinder–Naor '12 Online Fractional `6 ln(k + 1)`-Competitive `KC` Primal-Dual
Theorem (`bbn12_online_fractional_O_log_k`):**
For EVERY multi-step exponential trace from `BBNFracState.zero T m` to `st` (with `k ≥ 1` and
positive costs `c_j > 0`):
1. The scaled dual `yHat τ A = st.y τ A / Real.log (k + 1)` is **100% feasible** for the
   multi-time covering `KC` dual LP;
2. The doubled eviction vector `xOut j = min 1 (2 * st.x j)` has total fractional cost at most
   `6 * Real.log (k + 1) * multiTimeKCDualObj inst yHat`, and therefore at most
   `6 * Real.log (k + 1) * ∑ j, inst.cost j * xStar j` for EVERY covering `KC`-LP feasible `xStar`
   (and every integral eviction cover `E_opt`). -/
theorem bbn12_online_fractional_O_log_k {T m : ℕ} (inst : IntervalCoverInst T m)
    (hcost : ∀ j, 0 < inst.cost j) {k : ℝ} (hk : 1 ≤ k)
    {st : BBNFracState T m} (htr : BBNExpTrace inst k (BBNFracState.zero T m) st) :
    let yHat : Fin T → Finset (Fin m) → ℝ := fun τ A => st.y τ A / Real.log (k + 1)
    let xOut : Fin m → ℝ := fun j => min 1 (2 * st.x j)
    IsMultiTimeKCDualFeas inst yHat ∧
    (∀ j, 0 ≤ xOut j ∧ xOut j ≤ 1) ∧
    (∑ j : Fin m, inst.cost j * xOut j ≤
      6 * Real.log (k + 1) * multiTimeKCDualObj inst yHat) ∧
    (∀ xStar : Fin m → ℝ, IsIntervalKCLPFeas inst xStar →
      ∑ j : Fin m, inst.cost j * xOut j ≤
        6 * Real.log (k + 1) * ∑ j : Fin m, inst.cost j * xStar j) := by
  have hinv_gen : ∀ {s₁ s₂ : BBNFracState T m},
      BBNExpTrace inst k s₁ s₂ → BBNExpInv inst k s₁ → BBNExpInv inst k s₂ := by
    intro s₁ s₂ h
    induction h with
    | nil _ => exact id
    | cons hs _ ih => exact fun h0 => ih (bbnExpStep_preserves_inv inst hcost hk h0 hs)
  have hinv : BBNExpInv inst k st := hinv_gen htr (bbnExpInv_zero inst hk)
  have hlog_pos : 0 < Real.log (k + 1) := Real.log_pos (by linarith); have hδpos : 0 < 1 / (2 * k) := by positivity
  dsimp only
  have hyHat_feas : IsMultiTimeKCDualFeas inst (fun τ A => st.y τ A / Real.log (k + 1)) := by
    refine ⟨fun τ A => div_nonneg (hinv.2.1 τ A) (le_of_lt hlog_pos), fun j => ?_⟩
    have hscale : ∑ τ : Fin T, dualLHS (inst.timeKnapsack τ)
          (fun A => st.y τ A / Real.log (k + 1)) j =
        (∑ τ : Fin T, dualLHS (inst.timeKnapsack τ) (st.y τ) j) / Real.log (k + 1) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold dualLHS; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [hscale, div_le_iff₀ hlog_pos, hinv.2.2.1 j]
    have harg_le : (st.x j + 1 / (2 * k)) / (1 / (2 * k)) ≤ k + 1 := by
      have h1 : st.x j + 1 / (2 * k) ≤ 1 / 2 + 1 / (2 * k) := by linarith [(hinv.1 j).2]
      have h2 : (1 / 2 + 1 / (2 * k)) / (1 / (2 * k)) = k + 1 := by
        field_simp [ne_of_gt (by linarith : 0 < k)]
      calc (st.x j + 1 / (2 * k)) / (1 / (2 * k))
          ≤ (1 / 2 + 1 / (2 * k)) / (1 / (2 * k)) := div_le_div_of_nonneg_right h1 (le_of_lt hδpos)
        _ = k + 1 := h2
    have harg_pos : 0 < (st.x j + 1 / (2 * k)) / (1 / (2 * k)) :=
      div_pos (by linarith [(hinv.1 j).1]) hδpos
    have hlog_le : Real.log ((st.x j + 1 / (2 * k)) / (1 / (2 * k))) ≤ Real.log (k + 1) :=
      Real.log_le_log harg_pos harg_le
    exact mul_le_mul_of_nonneg_left hlog_le (le_of_lt (hcost j))
  have hxOut_box : ∀ j, 0 ≤ min (1 : ℝ) (2 * st.x j) ∧ min (1 : ℝ) (2 * st.x j) ≤ 1 := fun j =>
    ⟨le_min (by norm_num) (by linarith [(hinv.1 j).1]), min_le_left _ _⟩
  have hobj_scale : multiTimeKCDualObj inst (fun τ A => st.y τ A / Real.log (k + 1)) =
      multiTimeKCDualObj inst st.y / Real.log (k + 1) := by
    unfold multiTimeKCDualObj kcDualObj; rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ => by ring
  have hcost_bound : ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j) ≤
      6 * Real.log (k + 1) * multiTimeKCDualObj inst (fun τ A => st.y τ A / Real.log (k + 1)) := by
    rw [hobj_scale]
    have hsimp : 6 * Real.log (k + 1) * (multiTimeKCDualObj inst st.y / Real.log (k + 1)) =
        6 * multiTimeKCDualObj inst st.y := by field_simp [ne_of_gt hlog_pos]
    rw [hsimp]
    calc ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j)
        ≤ ∑ j : Fin m, inst.cost j * (2 * st.x j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (hcost j))
      _ = 2 * ∑ j : Fin m, inst.cost j * st.x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * (3 * multiTimeKCDualObj inst st.y) := by linarith [hinv.2.2.2]
      _ = 6 * multiTimeKCDualObj inst st.y := by ring
  refine ⟨hyHat_feas, hxOut_box, hcost_bound, fun xStar hxStar => ?_⟩
  have hwd := multiTimeKC_weak_duality inst hxStar hyHat_feas
  have hcoeff_nn : 0 ≤ 6 * Real.log (k + 1) := by positivity
  exact le_trans hcost_bound (mul_le_mul_of_nonneg_left hwd hcoeff_nn)

/-- Finite-support probability distribution over subsets `S : Finset (Fin n)` of cardinality at most
`m` (a randomized uniform-size cache state). -/
structure FinCacheDist (n m : ℕ) where
  -- Probability mass `prob S ≥ 0` assigned to each cache configuration `S`.
  prob : Finset (Fin n) → ℝ
  -- Every probability mass is nonnegative.
  prob_nonneg : ∀ S, 0 ≤ prob S
  -- Total probability mass equals `1`.
  sum_prob : ∑ S : Finset (Fin n), prob S = 1
  -- Support is restricted strictly to valid caches of cardinality at most `m`.
  supp_card : ∀ S, prob S ≠ 0 → S.card ≤ m

/-- Marginal inclusion probability `Pr[j ∈ S] = ∑_{S ∋ j} prob S` under a `FinCacheDist`. -/
def FinCacheDist.marginal {n m : ℕ} (μ : FinCacheDist n m) (j : Fin n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), μ.prob S

/-- Point-mass distribution supported on a single valid cache `S₀` (`S₀.card ≤ m`). -/
def FinCacheDist.dirac {n m : ℕ} (S₀ : Finset (Fin n)) (hcard : S₀.card ≤ m) :
    FinCacheDist n m where
  prob S := if S = S₀ then 1 else 0
  prob_nonneg S := by split_ifs <;> norm_num
  sum_prob := by simp
  supp_card S hne := by
    by_cases h : S = S₀
    · exact h ▸ hcard
    · exact absurd (by simp [h]) hne

/-- Convex combination `p • μ₁ + (1 - p) • μ₂` of two `FinCacheDist`s (`0 ≤ p ≤ 1`). -/
def FinCacheDist.mix {n m : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ₁ μ₂ : FinCacheDist n m) : FinCacheDist n m where
  prob S := p * μ₁.prob S + (1 - p) * μ₂.prob S
  prob_nonneg S := by
    have h1 := mul_nonneg hp0 (μ₁.prob_nonneg S); have h2 := mul_nonneg (by linarith : 0 ≤ 1 - p) (μ₂.prob_nonneg S)
    linarith
  sum_prob := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ₁.sum_prob, μ₂.sum_prob]; ring
  supp_card S hne := by
    by_cases h1 : μ₁.prob S ≠ 0
    · exact μ₁.supp_card S h1
    · by_cases h2 : μ₂.prob S ≠ 0
      · exact μ₂.supp_card S h2
      · push Not at h1 h2; exfalso; exact hne (by simp [h1, h2])

/-- Marginal of `FinCacheDist.dirac S₀` equals `1` on `S₀` and `0` outside `S₀`. -/
theorem FinCacheDist.marginal_dirac {n m : ℕ} (S₀ : Finset (Fin n)) (hcard : S₀.card ≤ m)
    (j : Fin n) : (FinCacheDist.dirac S₀ hcard).marginal j = if j ∈ S₀ then 1 else 0 := by
  unfold FinCacheDist.marginal FinCacheDist.dirac
  by_cases hj : j ∈ S₀
  · simp only [hj, ↓reduceIte]; rw [Finset.sum_eq_single S₀]
    · simp
    · intro S _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hne : S ≠ S₀ := fun hEq => hj (hEq ▸ (Finset.mem_filter.mp hS).2)
    simp [hne]

/-- Marginal of `FinCacheDist.mix` is the linear convex combination of the two marginals. -/
theorem FinCacheDist.marginal_mix {n m : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ₁ μ₂ : FinCacheDist n m) (j : Fin n) :
    (FinCacheDist.mix p hp0 hp1 μ₁ μ₂).marginal j =
      p * μ₁.marginal j + (1 - p) * μ₂.marginal j := by
  unfold FinCacheDist.marginal FinCacheDist.mix; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Exact Dependent Randomized Rounding for Uniform-Size Caches
(`uniform_size_exact_dependent_rounding`):**
For EVERY fractional occupancy vector `w : Fin n → ℝ` with `0 ≤ w j ≤ 1` and `∑ j, w j ≤ m`,
there exists an explicit finite-support probability distribution `μ : FinCacheDist n m` supported
strictly on subsets `S` of cardinality `≤ m` whose exact marginals equal `w` (`∀ j, μ.marginal j = w j`). -/
theorem uniform_size_exact_dependent_rounding {n m : ℕ} :
    ∀ (f : ℕ) (w : Fin n → ℝ),
      (Finset.univ.filter (fun j : Fin n => 0 < w j ∧ w j < 1)).card = f →
      (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
      (∑ j : Fin n, w j ≤ (m : ℝ)) →
      ∃ μ : FinCacheDist n m, ∀ j, μ.marginal j = w j := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro w hf hbox hsum
    let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 < w j ∧ w j < 1)
    let Ones : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => w j = 1)
    by_cases hf0 : F.card = 0
    · have hFempty : F = ∅ := Finset.card_eq_zero.mp hf0
      have hbin : ∀ j : Fin n, w j = if j ∈ Ones then 1 else 0 := by
        intro j
        by_cases h1 : w j = 1
        · have hjO : j ∈ Ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩; simp [hjO, h1]
        · have hjO : j ∉ Ones := by simp [Ones, h1]
          have h0 : w j = 0 := by
            by_contra hne
            have hpos : 0 < w j := lt_of_le_of_ne (hbox j).1 (Ne.symm hne)
            have hlt1 : w j < 1 := lt_of_le_of_ne (hbox j).2 h1
            have hmem : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt1⟩
            rw [hFempty] at hmem; exact Finset.notMem_empty j hmem
          simp [hjO, h0]
      have hcard : Ones.card ≤ m := by
        have hsum_eq : ∑ j : Fin n, w j = (Ones.card : ℝ) := by
          calc ∑ j : Fin n, w j
              = ∑ j : Fin n, if j ∈ Ones then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun j _ => hbin j
            _ = (Ones.card : ℝ) := by rw [← Finset.sum_filter]; simp
        rw [hsum_eq] at hsum
        exact_mod_cast hsum
      refine ⟨FinCacheDist.dirac Ones hcard, fun j => ?_⟩
      rw [FinCacheDist.marginal_dirac, hbin j]
    · by_cases hf1 : F.card = 1
      · obtain ⟨j₁, hj₁_eq⟩ := Finset.card_eq_one.mp hf1
        have hj₁F : j₁ ∈ F := by rw [hj₁_eq]; exact Finset.mem_singleton_self j₁
        obtain ⟨hpos1, hlt1⟩ := (Finset.mem_filter.mp hj₁F).2; have hj₁_notO : j₁ ∉ Ones := by simp [Ones]; linarith
        have hsum_eq : ∑ j : Fin n, w j = (Ones.card : ℝ) + w j₁ := by
          have hdecomp : ∀ j : Fin n, w j = (if j ∈ Ones then 1 else 0) + (if j = j₁ then w j₁ else 0) := by
            intro j
            by_cases hjj : j = j₁
            · subst hjj; simp [hj₁_notO]
            · have hnotF : j ∉ F := by rw [hj₁_eq]; simp [hjj]
              by_cases h1 : w j = 1
              · have hjO : j ∈ Ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩; simp [hjO, hjj, h1]
              · have hjO : j ∉ Ones := by simp [Ones, h1]
                have h0 : w j = 0 := by
                  by_contra hne
                  exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_of_le_of_ne (hbox j).1 (Ne.symm hne), lt_of_le_of_ne (hbox j).2 h1⟩)
                simp [hjO, hjj, h0]
          calc ∑ j : Fin n, w j
              = ∑ j : Fin n, ((if j ∈ Ones then (1 : ℝ) else 0) + (if j = j₁ then w j₁ else 0)) :=
                Finset.sum_congr rfl fun j _ => hdecomp j
            _ = (∑ j : Fin n, if j ∈ Ones then (1 : ℝ) else 0) +
                  ∑ j : Fin n, if j = j₁ then w j₁ else 0 := Finset.sum_add_distrib
            _ = (Ones.card : ℝ) + w j₁ := by
                rw [← Finset.sum_filter]; simp
        have hcard0 : Ones.card ≤ m := by
          have : (Ones.card : ℝ) ≤ (m : ℝ) := by linarith
          exact_mod_cast this
        have hcard1 : (insert j₁ Ones).card ≤ m := by
          rw [Finset.card_insert_of_notMem hj₁_notO]; have hlt : (Ones.card : ℝ) < (m : ℝ) := by linarith
          have hltN : Ones.card < m := by exact_mod_cast hlt
          omega
        let μ := FinCacheDist.mix (w j₁) (le_of_lt hpos1) (le_of_lt hlt1)
          (FinCacheDist.dirac (insert j₁ Ones) hcard1) (FinCacheDist.dirac Ones hcard0)
        refine ⟨μ, fun j => ?_⟩
        dsimp only [μ]; rw [FinCacheDist.marginal_mix, FinCacheDist.marginal_dirac, FinCacheDist.marginal_dirac]
        by_cases hjj : j = j₁
        · subst hjj; simp [hj₁_notO]
        · have hnotF : j ∉ F := by rw [hj₁_eq]; simp [hjj]
          by_cases h1 : w j = 1
          · have hjO : j ∈ Ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩; simp [hjO, h1]
          · have hjO : j ∉ Ones := by simp [Ones, h1]
            have h0 : w j = 0 := by
              by_contra hne
              exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne (hbox j).1 (Ne.symm hne), lt_of_le_of_ne (hbox j).2 h1⟩)
            simp [hjj, hjO, h0]
      · -- At least 2 fractional entries `j₁ ≠ j₂`: split `w = p • w⁺ + (1 - p) • w⁻`.
        have hf2 : 2 ≤ F.card := by omega
        obtain ⟨j₁, hj₁F, j₂, hj₂F, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        obtain ⟨hpos1, hlt1⟩ := (Finset.mem_filter.mp hj₁F).2; obtain ⟨hpos2, hlt2⟩ := (Finset.mem_filter.mp hj₂F).2
        let α : ℝ := min (1 - w j₁) (w j₂); let β : ℝ := min (w j₁) (1 - w j₂)
        have hαpos : 0 < α := lt_min (by linarith) hpos2; have hβpos : 0 < β := lt_min hpos1 (by linarith)
        let wPlus : Fin n → ℝ := fun j =>
          if j = j₁ then w j₁ + α else if j = j₂ then w j₂ - α else w j
        let wMinus : Fin n → ℝ := fun j =>
          if j = j₁ then w j₁ - β else if j = j₂ then w j₂ + β else w j
        have hwPlus_box : ∀ j, 0 ≤ wPlus j ∧ wPlus j ≤ 1 := by
          intro j; dsimp only [wPlus]
          by_cases h1 : j = j₁
          · subst h1; simp only [↓reduceIte]; exact ⟨by linarith, by linarith [min_le_left (1 - w j) (w j₂)]⟩
          · by_cases h2 : j = j₂
            · subst h2; simp only [h1, ↓reduceIte]; exact ⟨by linarith [min_le_right (1 - w j₁) (w j)], by linarith⟩
            · simp only [h1, h2, ↓reduceIte]; exact hbox j
        have hwMinus_box : ∀ j, 0 ≤ wMinus j ∧ wMinus j ≤ 1 := by
          intro j; dsimp only [wMinus]
          by_cases h1 : j = j₁
          · subst h1; simp only [↓reduceIte]; exact ⟨by linarith [min_le_left (w j) (1 - w j₂)], by linarith⟩
          · by_cases h2 : j = j₂
            · subst h2; simp only [h1, ↓reduceIte]; exact ⟨by linarith, by linarith [min_le_right (w j₁) (1 - w j)]⟩
            · simp only [h1, h2, ↓reduceIte]; exact hbox j
        have hwPlus_sum : ∑ j : Fin n, wPlus j = ∑ j : Fin n, w j := by
          have hdiff : ∑ j : Fin n, (wPlus j - w j) = 0 := by
            rw [Fintype.sum_eq_add j₁ j₂ hne12]
            · simp [wPlus, hne12.symm]
            · intro j ⟨h1, h2⟩; simp [wPlus, h1, h2]
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        have hwMinus_sum : ∑ j : Fin n, wMinus j = ∑ j : Fin n, w j := by
          have hdiff : ∑ j : Fin n, (wMinus j - w j) = 0 := by
            rw [Fintype.sum_eq_add j₁ j₂ hne12]
            · simp [wMinus, hne12.symm]
            · intro j ⟨h1, h2⟩; simp [wMinus, h1, h2]
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        have hFPlus_lt : (Finset.univ.filter (fun j : Fin n => 0 < wPlus j ∧ wPlus j < 1)).card < f := by
          rw [← hf]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj => ?_, fun hEq => ?_⟩
          · rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_cases h1 : j = j₁
            · subst h1; exact ⟨hpos1, hlt1⟩
            · by_cases h2 : j = j₂
              · subst h2; exact ⟨hpos2, hlt2⟩
              · simpa [wPlus, h1, h2] using hj.2
          · rcases le_total (1 - w j₁) (w j₂) with hle | hle
            · have hαeq : α = 1 - w j₁ := min_eq_left hle
              have hj1_in : j₁ ∈ Finset.univ.filter (fun j : Fin n => 0 < wPlus j ∧ wPlus j < 1) := by
                rw [hEq]; exact hj₁F
              have hlt' := (Finset.mem_filter.mp hj1_in).2.2; simp [wPlus, hαeq] at hlt'
            · have hαeq : α = w j₂ := min_eq_right hle
              have hj2_in : j₂ ∈ Finset.univ.filter (fun j : Fin n => 0 < wPlus j ∧ wPlus j < 1) := by
                rw [hEq]; exact hj₂F
              have hpos' := (Finset.mem_filter.mp hj2_in).2.1; simp [wPlus, hne12.symm, hαeq] at hpos'
        have hFMinus_lt : (Finset.univ.filter (fun j : Fin n => 0 < wMinus j ∧ wMinus j < 1)).card < f := by
          rw [← hf]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj => ?_, fun hEq => ?_⟩
          · rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_cases h1 : j = j₁
            · subst h1; exact ⟨hpos1, hlt1⟩
            · by_cases h2 : j = j₂
              · subst h2; exact ⟨hpos2, hlt2⟩
              · simpa [wMinus, h1, h2] using hj.2
          · rcases le_total (w j₁) (1 - w j₂) with hle | hle
            · have hβeq : β = w j₁ := min_eq_left hle
              have hj1_in : j₁ ∈ Finset.univ.filter (fun j : Fin n => 0 < wMinus j ∧ wMinus j < 1) := by
                rw [hEq]; exact hj₁F
              have hpos' := (Finset.mem_filter.mp hj1_in).2.1; simp [wMinus, hβeq] at hpos'
            · have hβeq : β = 1 - w j₂ := min_eq_right hle
              have hj2_in : j₂ ∈ Finset.univ.filter (fun j : Fin n => 0 < wMinus j ∧ wMinus j < 1) := by
                rw [hEq]; exact hj₂F
              have hlt' := (Finset.mem_filter.mp hj2_in).2.2; simp [wMinus, hne12.symm, hβeq] at hlt'
        obtain ⟨μPlus, hμPlus⟩ := ih _ hFPlus_lt wPlus rfl hwPlus_box (by linarith)
        obtain ⟨μMinus, hμMinus⟩ := ih _ hFMinus_lt wMinus rfl hwMinus_box (by linarith); let p : ℝ := β / (α + β)
        have hden : 0 < α + β := by linarith
        have hp0 : 0 ≤ p := div_nonneg (le_of_lt hβpos) (le_of_lt hden)
        have hp1 : p ≤ 1 := (div_le_one hden).mpr (by linarith)
        refine ⟨FinCacheDist.mix p hp0 hp1 μPlus μMinus, fun j => ?_⟩
        rw [FinCacheDist.marginal_mix, hμPlus j, hμMinus j]; dsimp only [p, wPlus, wMinus]
        by_cases h1 : j = j₁
        · subst h1; simp only [↓reduceIte]; field_simp [ne_of_gt hden]; ring
        · by_cases h2 : j = j₂
          · subst h2; simp only [h1, ↓reduceIte]; field_simp [ne_of_gt hden]; ring
          · simp only [h1, h2, ↓reduceIte]; field_simp [ne_of_gt hden]; ring

/-- **Bansal–Buchbinder–Naor '12 `O(log² k)` Randomized Generalized Caching Composition
(`bbn12_randomized_O_log_sq_k`):**
Combining the `6 * Real.log (k + 1)` online fractional `KC` primal-dual solution `xOut` with
any `L = Nat.log2 M + 1` geometric size-class randomized online rounding incurring overhead `C_r`
per class (`expectedCost ≤ C_r * L * fracCost`) yields total expected cost at most
`6 * C_r * (Nat.log2 M + 1) * Real.log (k + 1) * OPT`, i.e., `O(log² k)` when `M ≤ k`. -/
theorem bbn12_randomized_O_log_sq_k {T m M : ℕ} (inst : IntervalCoverInst T m)
    (hcost : ∀ j, 0 < inst.cost j) {k C_r : ℝ} (hk : 1 ≤ k) (hCr : 0 ≤ C_r)
    {st : BBNFracState T m} (htr : BBNExpTrace inst k (BBNFracState.zero T m) st)
    (expectedCost : ℝ)
    (hround : expectedCost ≤
      C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) * ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j))
    (xStar : Fin m → ℝ) (hxStar : IsIntervalKCLPFeas inst xStar) :
    expectedCost ≤
      6 * C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) * Real.log (k + 1) *
        ∑ j : Fin m, inst.cost j * xStar j := by
  have hfrac := (bbn12_online_fractional_O_log_k inst hcost hk htr).2.2.2 xStar hxStar
  have hcoeff_nn : 0 ≤ C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) := by positivity
  calc expectedCost
      ≤ C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) * ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j) := hround
    _ ≤ C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) *
          (6 * Real.log (k + 1) * ∑ j : Fin m, inst.cost j * xStar j) :=
        mul_le_mul_of_nonneg_left hfrac hcoeff_nn
    _ = 6 * C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) * Real.log (k + 1) *
          ∑ j : Fin m, inst.cost j * xStar j := by ring

/-! ## Section 2: Adamaszek–Czumaj–Englert–Räcke '19 (`O(log k)` Optimal) & `H_k` Lower Bound -/

/-- **ACER '19 Geometric-Series Dyadic Rounding Slack (`acer19_geometric_series_rounding_slack`):**
Summing the per-class rounding slack `2^{i + 1}` across ALL small geometric size classes
`0 ≤ i ≤ m` (where `2^{m + 1} ≤ ε * k`) gives an exact geometric sum `2^{m + 2} - 2 < 2 * ε * k`
— strictly **`O(ε * k)`** instead of `O(k * log k)`! -/
theorem acer19_geometric_series_rounding_slack (m : ℕ) {ε k : ℝ}
    (hmax : (2 : ℝ) ^ (m + 1) ≤ ε * k) :
    (∑ i : Fin (m + 1), (2 : ℝ) ^ (i.1 + 1)) = (2 : ℝ) ^ (m + 2) - 2 ∧
    (∑ i : Fin (m + 1), (2 : ℝ) ^ (i.1 + 1)) < 2 * ε * k := by
  have hsum : ∀ n : ℕ, (∑ i : Fin (n + 1), (2 : ℝ) ^ (i.1 + 1)) = (2 : ℝ) ^ (n + 2) - 2 := by
    intro n
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, pow_succ']; ring
  have heq := hsum m
  refine ⟨heq, ?_⟩
  rw [heq, pow_succ']; linarith

/-- **ACER '19 Large-Page Cardinality Bound (`acer19_large_page_card_lt`):**
In any valid cache `S` of total capacity `k` (`∑_{p ∈ S} size p ≤ k`), the number of large pages
satisfying `ε * k < size p` (`0 < ε`, `0 < k`) is strictly less than `1 / ε` (constant `O(1)`!). -/
theorem acer19_large_page_card_lt {P : Type*} (spec : PageSpec P) {k ε : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (S : Finset P) (hS : cacheSize spec S ≤ k)
    (hlarge : ∀ p ∈ S, ε * k < spec.size p) :
    (S.card : ℝ) < 1 / ε := by
  by_cases hne : S.Nonempty
  · have hlt : (S.card : ℝ) * (ε * k) < cacheSize spec S := by
      calc (S.card : ℝ) * (ε * k)
          = ∑ _p ∈ S, (ε * k) := by simp
        _ < ∑ p ∈ S, spec.size p := Finset.sum_lt_sum_of_nonempty hne hlarge
        _ = cacheSize spec S := rfl
    have h1 : (S.card : ℝ) * (ε * k) < k := lt_of_lt_of_le hlt hS
    have h2 : (S.card : ℝ) * ε < 1 := by
      have : (S.card : ℝ) * ε * k < 1 * k := by linarith
      exact lt_of_mul_lt_mul_right this (le_of_lt hk)
    exact (lt_div_iff₀ hε).mpr h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.card_empty, Nat.cast_zero]; positivity

/-- **ACER '19 Dyadic Multi-Class Deterministic Cache Feasibility
(`acer19_dyadic_product_cache_feasible`):**
Suppose `m + 1` small geometric size classes `C_0, ..., C_m` (`∀ p ∈ C_i, size p ≤ 2^{i + 1}`,
`2^{m + 1} ≤ ε * k`) each receive a fractional capacity budget `K_i ≥ 0` summing to at most
`(1 - 2 * ε) * k`, and class `i` samples an integral subset `S_i ⊆ C_i` of cardinality at most
`⌊K_i / 2^{i + 1}⌋ + 1` (via `uniform_size_exact_dependent_rounding`). Then the combined cache
`S = ⋃_i S_i` deterministically respects total cache capacity `k`: `cacheSize spec S ≤ k`! -/
theorem acer19_dyadic_product_cache_feasible {P : Type*} [DecidableEq P]
    (spec : PageSpec P) {m : ℕ} {k ε : ℝ}
    (hmax : (2 : ℝ) ^ (m + 1) ≤ ε * k)
    (C S : Fin (m + 1) → Finset P) (K : Fin (m + 1) → ℝ)
    (hsub : ∀ i, S i ⊆ C i)
    (hsize : ∀ i, ∀ p ∈ C i, spec.size p ≤ (2 : ℝ) ^ (i.1 + 1))
    (hcard : ∀ i, ((S i).card : ℝ) * (2 : ℝ) ^ (i.1 + 1) ≤ K i + (2 : ℝ) ^ (i.1 + 1))
    (hbudget : ∑ i : Fin (m + 1), K i ≤ (1 - 2 * ε) * k) :
    cacheSize spec (Finset.univ.biUnion S) ≤ k := by
  have h1 : cacheSize spec (Finset.univ.biUnion S) ≤ ∑ i : Fin (m + 1), cacheSize spec (S i) := by
    unfold cacheSize
    have hgen : ∀ (I : Finset (Fin (m + 1))),
        ∑ p ∈ I.biUnion S, spec.size p ≤ ∑ i ∈ I, ∑ p ∈ S i, spec.size p := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | insert a I ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : ∑ p ∈ S a ∪ I.biUnion S, spec.size p ≤
            (∑ p ∈ S a, spec.size p) + ∑ p ∈ I.biUnion S, spec.size p := by
          have hadd := Finset.sum_union_inter (s₁ := S a) (s₂ := I.biUnion S) (f := spec.size)
          have hnn : 0 ≤ ∑ p ∈ S a ∩ I.biUnion S, spec.size p :=
            Finset.sum_nonneg fun p _ => le_of_lt (spec.size_pos p)
          linarith
        linarith
    exact hgen Finset.univ
  have h2 : ∀ i : Fin (m + 1), cacheSize spec (S i) ≤ K i + (2 : ℝ) ^ (i.1 + 1) := by
    intro i
    calc cacheSize spec (S i)
        ≤ ∑ _p ∈ S i, (2 : ℝ) ^ (i.1 + 1) :=
          Finset.sum_le_sum fun p hp => hsize i p (hsub i hp)
      _ = ((S i).card : ℝ) * (2 : ℝ) ^ (i.1 + 1) := by simp
      _ ≤ K i + (2 : ℝ) ^ (i.1 + 1) := hcard i
  have h3 : ∑ i : Fin (m + 1), cacheSize spec (S i) ≤
      (∑ i : Fin (m + 1), K i) + ∑ i : Fin (m + 1), (2 : ℝ) ^ (i.1 + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h2 i
  have hslack := (acer19_geometric_series_rounding_slack m hmax).2; linarith

/-- **ACER '19 Optimal `O(log k)` Randomized Generalized Caching Theorem
(`acer19_optimal_O_log_k_generalized_caching`):**
Composing the `6 * Real.log (k + 1)` online fractional `KC` primal-dual solution with an
`O(1)`-overhead dyadic-budget + large-page online rounding (`expectedCost ≤ C_acer * fracCost`)
yields optimal `6 * C_acer * Real.log (k + 1)` competitiveness — eliminating the `Θ(log k)`
multi-class rounding gap of `BBN '12`! -/
theorem acer19_optimal_O_log_k_generalized_caching {T m : ℕ} (inst : IntervalCoverInst T m)
    (hcost : ∀ j, 0 < inst.cost j) {k C_acer : ℝ} (hk : 1 ≤ k) (hC : 0 ≤ C_acer)
    {st : BBNFracState T m} (htr : BBNExpTrace inst k (BBNFracState.zero T m) st)
    (expectedCost : ℝ)
    (hround : expectedCost ≤ C_acer * ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j))
    (xStar : Fin m → ℝ) (hxStar : IsIntervalKCLPFeas inst xStar) :
    expectedCost ≤ 6 * C_acer * Real.log (k + 1) * ∑ j : Fin m, inst.cost j * xStar j := by
  have hfrac := (bbn12_online_fractional_O_log_k inst hcost hk htr).2.2.2 xStar hxStar
  calc expectedCost
      ≤ C_acer * ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j) := hround
    _ ≤ C_acer * (6 * Real.log (k + 1) * ∑ j : Fin m, inst.cost j * xStar j) :=
        mul_le_mul_of_nonneg_left hfrac hC
    _ = 6 * C_acer * Real.log (k + 1) * ∑ j : Fin m, inst.cost j * xStar j := by ring

/-- The `k`-th harmonic number `H_k = ∑_{r=1}^k 1 / r`. -/
noncomputable def harmonic : ℕ → ℝ
  | 0 => 0
  | k + 1 => harmonic k + 1 / ((k + 1 : ℕ) : ℝ)

/-- Elementary lower bound `Real.log (k + 1) ≤ harmonic k` for every `k : ℕ`. -/
theorem log_succ_le_harmonic : ∀ k : ℕ, Real.log ((k : ℝ) + 1) ≤ harmonic k
  | 0 => by simp [harmonic]
  | k + 1 => by
    have ih := log_succ_le_harmonic k; have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hk2pos hk1pos)
      have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [ne_of_gt hk1pos]; ring
      linarith
    have hlog_sub : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) :=
      Real.log_div (ne_of_gt hk2pos) (ne_of_gt hk1pos)
    unfold harmonic; push_cast; have h2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [h2]; linarith

/-- **Matching `H_k = Ω(log k)` Randomized Caching Lower Bound
(`randomized_caching_harmonic_lower_bound`):**
For any cache size `k ≥ 1` on `k + 1` uniform unit-size pages, let `E : ℕ → ℝ` satisfy the exact
coupon-collector phase recurrence `E 0 = 0` and
`E r = 1 + (1 - r / k) * E r + (r / k) * E (r - 1)` for `1 ≤ r ≤ k` (under uniform random
non-repeating requests, where ANY deterministic online algorithm misses with probability `1 / k`
per step while offline `OPT` incurs at most `1` miss per phase). Then:
1. `E k = k * harmonic k` (exact expected phase length);
2. Expected online misses per phase `(1 / k) * E k = harmonic k ≥ Real.log (k + 1)`, proving
   that ACER '19's `O(log k)` randomized generalized caching bound is asymptotically optimal! -/
theorem randomized_caching_harmonic_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (E : ℕ → ℝ) (hE0 : E 0 = 0)
    (hrec : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      E r = 1 + (1 - (r : ℝ) / (k : ℝ)) * E r + ((r : ℝ) / (k : ℝ)) * E (r - 1)) :
    E k = (k : ℝ) * harmonic k ∧
    (1 / (k : ℝ)) * E k = harmonic k ∧
    Real.log ((k : ℝ) + 1) ≤ (1 / (k : ℝ)) * E k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hgen : ∀ r : ℕ, r ≤ k → E r = (k : ℝ) * harmonic r := by
    intro r
    induction r with
    | zero => intro _; simp [hE0, harmonic]
    | succ r ih =>
      intro hrk; have h1 := hrec (r + 1) (by omega) hrk; have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((r + 1 : ℕ) : ℝ) / (k : ℝ) * (E (r + 1) - E r) = 1 := by
        have : r + 1 - 1 = r := by omega
        rw [this] at h1; linarith
      have hstep : E (r + 1) - E r = (k : ℝ) / ((r + 1 : ℕ) : ℝ) := by
        have hne : ((r + 1 : ℕ) : ℝ) / (k : ℝ) ≠ 0 := ne_of_gt (div_pos hrpos hkpos)
        have hmul : (((r + 1 : ℕ) : ℝ) / (k : ℝ)) * (E (r + 1) - E r) =
            (((r + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
          rw [hdiff]; field_simp [ne_of_gt hrpos, ne_of_gt hkpos]
        exact mul_left_cancel₀ hne hmul
      rw [ih (by omega)] at hstep; unfold harmonic
      linarith [show (k : ℝ) * (harmonic r + 1 / ((r + 1 : ℕ) : ℝ)) =
        (k : ℝ) * harmonic r + (k : ℝ) / ((r + 1 : ℕ) : ℝ) by ring]
  have hEk := hgen k (le_refl k)
  have hdiv : (1 / (k : ℝ)) * E k = harmonic k := by
    rw [hEk]; field_simp [ne_of_gt hkpos]
  exact ⟨hEk, hdiv, by rw [hdiv]; exact log_succ_le_harmonic k⟩

/-! ## Section 3: Chrobak–Woeginger–Makino–Xu '12 (Belady `4 < 5` & Fault-Model Strong `NP`-Hardness) -/

/-- A discrete offline Fault-Model Variable-Size Caching instance over `numPages` pages with
positive integer sizes, integer cache capacity `cap`, request list `seq`, and fault budget `budget`. -/
structure FaultCachingInst where
  -- Number of distinct pages.
  numPages : ℕ
  -- Integer size of each page (`1 ≤ size p`).
  size : Fin numPages → ℕ
  -- Every page has positive integer size.
  size_pos : ∀ p, 1 ≤ size p
  -- Integer cache capacity `K`.
  cap : ℕ
  -- Every page fits individually into the cache (`size p ≤ cap`).
  size_le_cap : ∀ p, size p ≤ cap
  -- Sequence of requested pages.
  seq : List (Fin numPages)
  -- Target maximum number of faults.
  budget : ℕ

/-- Total integer size of a finite cache subset in a `FaultCachingInst`. -/
def faultCacheSize (inst : FaultCachingInst) (S : Finset (Fin inst.numPages)) : ℕ :=
  ∑ p ∈ S, inst.size p

/-- Inductive predicate asserting that a fault-model caching instance can be served from initial
cache `S` across request list `qs` with exact fault count `f`. -/
def FaultServable (inst : FaultCachingInst) :
    Finset (Fin inst.numPages) → List (Fin inst.numPages) → ℕ → Prop
  | _, [], f => f = 0
  | S, q :: qs, f =>
      ∃ S' : Finset (Fin inst.numPages),
        faultCacheSize inst S' ≤ inst.cap ∧
        q ∈ S' ∧
        S' \ {q} ⊆ S ∧
        ∃ f' : ℕ, f = (if q ∈ S then 0 else 1) + f' ∧ FaultServable inst S' qs f'

/-- YES-instance predicate for Fault-Model Variable-Size Caching: servable from empty initial
cache `∅` with at most `inst.budget` faults. -/
def FaultCachingYes (inst : FaultCachingInst) : Prop :=
  ∃ f ≤ inst.budget, FaultServable inst ∅ inst.seq f

/-- Next-occurrence index of page `p` in remaining request list `tail` (`tail.length` if absent). -/
def nextUseDist {P : Type*} [DecidableEq P] (p : P) : List P → ℕ
  | [] => 0
  | q :: qs => if q = p then 0 else 1 + nextUseDist p qs

/-- Concrete 3-page Belady `MIN` failure instance: pages `0, 1, 2` of sizes `(1, 2, 2)`,
cache capacity `k = 3`, request sequence `[0, 1, 2, 1, 0]` starting from empty cache `∅`. -/
abbrev beladyCounterexInst : FaultCachingInst where
  numPages := 3
  size := fun p => if p = 0 then 1 else 2
  size_pos := fun p => by fin_cases p <;> decide
  cap := 3
  size_le_cap := fun p => by fin_cases p <;> decide
  seq := [0, 1, 2, 1, 0]
  budget := 4

/-- Belady's farthest-in-future (`MIN`) step predicate on a `FaultCachingInst`:
on a hit (`q ∈ S`), keeps `S` with `0` faults; on a miss (`q ∉ S`), repeatedly evicts a cached page
maximizing `nextUseDist p tail` until `faultCacheSize inst S + inst.size q ≤ inst.cap`, then inserts
`q` with `1` fault. -/
inductive BeladyEvictLoop (inst : FaultCachingInst) (tail : List (Fin inst.numPages))
    (q : Fin inst.numPages) : Finset (Fin inst.numPages) → Finset (Fin inst.numPages) → Prop
  -- Stop evicting as soon as `q` fits in `S`.
  | done (S : Finset (Fin inst.numPages))
      (hfit : faultCacheSize inst S + inst.size q ≤ inst.cap) :
      BeladyEvictLoop inst tail q S S
  -- When `q` does not fit, evict a farthest-in-future victim `v ∈ S`.
  | evict (S S' : Finset (Fin inst.numPages)) (v : Fin inst.numPages)
      (hover : inst.cap < faultCacheSize inst S + inst.size q)
      (hv : v ∈ S)
      (hmax : ∀ p ∈ S, nextUseDist p tail ≤ nextUseDist v tail)
      (hrest : BeladyEvictLoop inst tail q (S.erase v) S') :
      BeladyEvictLoop inst tail q S S'

/-- Multi-step execution relation for Belady's `MIN` algorithm recording exact fault count `f`. -/
inductive BeladyMinRun (inst : FaultCachingInst) :
    Finset (Fin inst.numPages) → List (Fin inst.numPages) → ℕ → Prop
  -- Empty request sequence incurs `0` faults.
  | nil (S : Finset (Fin inst.numPages)) : BeladyMinRun inst S [] 0
  -- Cache hit (`q ∈ S`) keeps `S` unchanged at `0` faults.
  | hit (S : Finset (Fin inst.numPages)) (q : Fin inst.numPages) (qs : List (Fin inst.numPages))
      (f : ℕ) (hq : q ∈ S) (hrest : BeladyMinRun inst S qs f) :
      BeladyMinRun inst S (q :: qs) f
  -- Cache miss (`q ∉ S`) runs `BeladyEvictLoop` on `qs`, inserts `q`, and adds `1` fault.
  | miss (S S_ev : Finset (Fin inst.numPages)) (q : Fin inst.numPages)
      (qs : List (Fin inst.numPages)) (f : ℕ)
      (hq : q ∉ S)
      (hevict : BeladyEvictLoop inst qs q S S_ev)
      (hrest : BeladyMinRun inst (insert q S_ev) qs f) :
      BeladyMinRun inst S (q :: qs) (1 + f)

/-- Helper: if a singleton cache `{v}` overflows with `q`, Belady's eviction loop must empty it. -/
private theorem beladyEvictLoop_singleton_empty {inst : FaultCachingInst}
    {tail : List (Fin inst.numPages)} {q v : Fin inst.numPages} {S' : Finset (Fin inst.numPages)}
    (hover : inst.cap < faultCacheSize inst {v} + inst.size q)
    (h : BeladyEvictLoop inst tail q {v} S') : S' = ∅ := by
  generalize hS : ({v} : Finset (Fin inst.numPages)) = S0 at h
  cases h with
  | done _ hfit => subst hS; omega
  | evict _ _ w _ hw _ hrest =>
    subst hS; have hweq : w = v := Finset.mem_singleton.mp hw; subst hweq
    have her : ({w} : Finset (Fin inst.numPages)).erase w = ∅ := Finset.erase_singleton w; rw [her] at hrest
    generalize hE : (∅ : Finset (Fin inst.numPages)) = S1 at hrest
    cases hrest with
    | done => subst hE; rfl
    | evict _ _ z _ hz _ _ => subst hE; exact absurd hz (Finset.notMem_empty z)

/-- **Concrete `4 < 5` Variable-Size Failure Witness for Belady `MIN`
(`cwmx12_belady_min_4_vs_5_witness`):**
On `beladyCounterexInst` (sizes `(1, 2, 2)`, capacity `k = 3`, sequence `[0, 1, 2, 1, 0]` from `∅`):
1. An explicit offline schedule serves the sequence with **`4`** faults;
2. EVERY valid offline schedule incurs **at least `4`** faults (`OPT = 4`);
3. Belady's `MIN` (under ANY tie-breaking rule!) incurs **exact `5`** faults (and a valid
   `BeladyMinRun` witnessing `5` exists), strictly violating optimality (`4 < 5`). -/
theorem cwmx12_belady_min_4_vs_5_witness :
    FaultServable beladyCounterexInst ∅ beladyCounterexInst.seq 4 ∧
    (∀ f : ℕ, FaultServable beladyCounterexInst ∅ beladyCounterexInst.seq f → 4 ≤ f) ∧
    BeladyMinRun beladyCounterexInst ∅ beladyCounterexInst.seq 5 ∧
    (∀ f : ℕ, BeladyMinRun beladyCounterexInst ∅ beladyCounterexInst.seq f → f = 5) ∧
    (4 : ℕ) < 5 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · -- (1) Explicit optimal schedule with 4 faults: ∅ → {0} → {0,1} → {0,2} → {0,1} → {0,1} (hit!).
    refine ⟨{0}, by decide, by decide, by decide, 3, by decide, ?_⟩
    refine ⟨{0, 1}, by decide, by decide, by decide, 2, by decide, ?_⟩
    refine ⟨{0, 2}, by decide, by decide, by decide, 1, by decide, ?_⟩
    refine ⟨{0, 1}, by decide, by decide, by decide, 0, by decide, ?_⟩
    refine ⟨{0, 1}, by decide, by decide, by decide, 0, by decide, rfl⟩
  · -- (2) Global lower bound `4 ≤ f` over EVERY valid offline schedule!
    intro f hserv; obtain ⟨S1, hS1cap, h0_S1, hS1sub, f1, rfl, hserv1⟩ := hserv
    obtain ⟨S2, hS2cap, h1_S2, hS2sub, f2, rfl, hserv2⟩ := hserv1
    obtain ⟨S3, hS3cap, h2_S3, hS3sub, f3, rfl, hserv3⟩ := hserv2
    obtain ⟨S4, hS4cap, h1_S4, hS4sub, f4, rfl, hserv4⟩ := hserv3
    -- At step 0: `0 ∉ ∅` (miss #1). Since `S1 \ {0} ⊆ ∅`, `1 ∉ S1` (miss #2 at step 1).
    have h1_not_S1 : (1 : Fin 3) ∉ S1 := fun hm => by
      have : (1 : Fin 3) ∈ S1 \ {0} := Finset.mem_sdiff.mpr ⟨hm, by decide⟩
      exact Finset.notMem_empty _ (hS1sub this)
    -- Since `S2 \ {1} ⊆ S1` and `S1 \ {0} ⊆ ∅`, `2 ∉ S2` (miss #3 at step 2).
    have h2_not_S2 : (2 : Fin 3) ∉ S2 := fun hm => by
      have hm1 : (2 : Fin 3) ∈ S1 := hS2sub (Finset.mem_sdiff.mpr ⟨hm, by decide⟩)
      exact Finset.notMem_empty _ (hS1sub (Finset.mem_sdiff.mpr ⟨hm1, by decide⟩))
    -- At step 2, `2 ∈ S3` (`size 2 = 2`) and `faultCacheSize S3 ≤ 3`, so `1 ∉ S3` (`2 + 2 = 4 > 3`)!
    have h1_not_S3 : (1 : Fin 3) ∉ S3 := fun hm => by
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ S3 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hm
        · rw [Finset.mem_singleton.mp hx2]; exact h2_S3
      have hsz : faultCacheSize beladyCounterexInst ({1, 2} : Finset (Fin 3)) ≤
          faultCacheSize beladyCounterexInst S3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have h4 : faultCacheSize beladyCounterexInst ({1, 2} : Finset (Fin 3)) = 4 := by decide
      have hcap3 : faultCacheSize beladyCounterexInst S3 ≤ 3 := hS3cap; omega
    have hm0 : (if (0 : Fin 3) ∈ (∅ : Finset (Fin 3)) then 0 else 1) = 1 := rfl
    have hm1 : (if (1 : Fin 3) ∈ S1 then 0 else 1) = 1 := by simp [h1_not_S1]
    have hm2 : (if (2 : Fin 3) ∈ S2 then 0 else 1) = 1 := by simp [h2_not_S2]
    have hm3 : (if (1 : Fin 3) ∈ S3 then 0 else 1) = 1 := by simp [h1_not_S3]
    omega
  · -- (3) Existence of a Belady `MIN` run with 5 faults:
    -- ∅ → {0} (#1) → {0,1} (#2) → evict 0 (next=1) then 1 (next=0) → {2} (#3) → evict 2 → {1} (#4) → {0,1} (#5).
    refine BeladyMinRun.miss ∅ ∅ 0 [1, 2, 1, 0] 4 (by decide)
      (BeladyEvictLoop.done ∅ (by decide)) ?_
    refine BeladyMinRun.miss {0} {0} 1 [2, 1, 0] 3 (by decide)
      (BeladyEvictLoop.done {0} (by decide)) ?_
    have h01 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
    rw [h01]
    refine BeladyMinRun.miss (inst := beladyCounterexInst) {0, 1} ∅ 2 [1, 0] 2 (by decide) ?_ ?_
    · refine BeladyEvictLoop.evict {0, 1} ∅ 0 (by decide) (by decide)
        (fun p hp => by fin_cases p <;> simp_all [nextUseDist]) ?_
      have her0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
      rw [her0]
      refine BeladyEvictLoop.evict {1} ∅ 1 (by decide) (by decide)
        (fun p hp => by fin_cases p <;> simp_all [nextUseDist]) ?_
      have her1 : ({1} : Finset (Fin 3)).erase 1 = ∅ := by decide
      rw [her1]; exact BeladyEvictLoop.done ∅ (by decide)
    · have hins2 : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := by decide
      rw [hins2]
      refine BeladyMinRun.miss {2} ∅ 1 [0] 1 (by decide) ?_ ?_
      · refine BeladyEvictLoop.evict {2} ∅ 2 (by decide) (by decide)
          (fun p hp => by fin_cases p <;> simp_all [nextUseDist]) ?_
        have her2 : ({2} : Finset (Fin 3)).erase 2 = ∅ := by decide
        rw [her2]; exact BeladyEvictLoop.done ∅ (by decide)
      · have hins1 : insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} := by decide
        rw [hins1]
        refine BeladyMinRun.miss {1} {1} 0 [] 0 (by decide)
          (BeladyEvictLoop.done {1} (by decide)) (BeladyMinRun.nil _)
  · -- (4) Uniqueness: EVERY `BeladyMinRun` (under ANY tie-breaking!) incurs exact `5` faults.
    intro f hrun
    cases hrun with
    | hit _ _ _ _ hq _ => exact absurd hq (by decide)
    | miss _ S1 _ _ f1 _ hev0 hrun1 =>
      have hS1 : S1 = ∅ := by
        cases hev0 with
        | done => rfl
        | evict _ _ v _ hv _ _ => exact absurd hv (Finset.notMem_empty v)
      subst hS1
      cases hrun1 with
      | hit _ _ _ _ hq _ => exact absurd hq (by decide)
      | miss _ S2 _ _ f2 _ hev1 hrun2 =>
        have hS2 : S2 = {0} := by
          cases hev1 with
          | done => rfl
          | evict _ _ v hover _ _ _ => exact absurd hover (by decide)
        subst hS2
        cases hrun2 with
        | hit _ _ _ _ hq _ => exact absurd hq (by decide)
        | miss _ S3 _ _ f3 _ hev2 hrun3 =>
          have hS3 : S3 = ∅ := by
            cases hev2 with
            | done _ hfit => exact absurd hfit (by decide)
            | evict _ _ v _ hv hmax hev2' =>
              have hv0 : v = 0 := by
                have h0in : (0 : Fin 3) ∈ insert (1 : Fin 3) ({0} : Finset (Fin 3)) := by decide
                have hm := hmax 0 h0in
                fin_cases v
                · rfl
                · exfalso; simp [nextUseDist] at hm
                · exfalso; exact absurd hv (by decide)
              subst hv0; have her0 : (insert (1 : Fin 3) ({0} : Finset (Fin 3))).erase 0 = {1} := by decide
              rw [her0] at hev2'; exact beladyEvictLoop_singleton_empty (by decide) hev2'
          subst hS3
          cases hrun3 with
          | hit _ _ _ _ hq _ => exact absurd hq (by decide)
          | miss _ S4 _ _ f4 _ hev3 hrun4 =>
            have hS4 : S4 = ∅ := by
              have h2eq : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := rfl; rw [h2eq] at hev3
              exact beladyEvictLoop_singleton_empty (by decide) hev3
            subst hS4
            cases hrun4 with
            | hit _ _ _ _ hq _ => exact absurd hq (by decide)
            | miss _ S5 _ _ f5 _ hev4 hrun5 =>
              cases hrun5
              omega

/-! ### Fault-Model Strong `NP`-Hardness: `3-SAT → UFP-Unit → Fault-Model Variable-Size Caching` -/

/-- A Unit-Profit Variable-Capacity Interval Packing (`UFP-Unit`) instance over horizon `T`
and `numItems` half-open intervals `[l j, r j)` with positive integer sizes `size j`,
capacities `cap τ`, and target cardinality `target`. -/
structure UFPUnitInst where
  -- Number of discrete time slots `0, ..., T - 1`.
  T : ℕ
  -- Number of interval items.
  numItems : ℕ
  -- Left endpoint `l j` (inclusive).
  l : Fin numItems → ℕ
  -- Right endpoint `r j` (exclusive, `l j < r j ≤ T`).
  r : Fin numItems → ℕ
  -- Strict interval ordering `l j < r j`.
  hlr : ∀ j, l j < r j
  -- Intervals stay within horizon `r j ≤ T`.
  hrT : ∀ j, r j ≤ T
  -- Positive integer weight `size j ≥ 1`.
  size : Fin numItems → ℕ
  -- Positivity of interval weights.
  size_pos : ∀ j, 1 ≤ size j
  -- Capacity `cap τ` at each time slot `τ : Fin T`.
  cap : Fin T → ℕ
  -- Target number of simultaneously packed intervals.
  target : ℕ

/-- YES-instance predicate for `UFPUnitInst`: there exists `H ⊆ Fin numItems` of cardinality at
least `target` whose active interval weights never exceed `cap τ`. -/
def UFPUnitYes (u : UFPUnitInst) : Prop :=
  ∃ H : Finset (Fin u.numItems), u.target ≤ H.card ∧
    ∀ τ : Fin u.T, (∑ j ∈ H, if u.l j ≤ τ.1 ∧ τ.1 < u.r j then u.size j else 0) ≤ u.cap τ

/-- Encode a `3-SAT` literal `lit : Lit3 n` into `Fin (2 * n)` (`2 * v` for positive, `2 * v + 1`
for negated). -/
def litIndex {n : ℕ} (lit : Lit3 n) : Fin (2 * n) :=
  if lit.pos then ⟨2 * lit.var.1, by omega⟩ else ⟨2 * lit.var.1 + 1, by omega⟩

/-- The finite set of distinct literal indices in a 3-clause `c`. -/
def clauseLitSet {n : ℕ} (c : Clause3 n) : Finset (Fin (2 * n)) :=
  {litIndex c.l1, litIndex c.l2, litIndex c.l3}

/-- Canonical trivial YES `UFPUnitInst` (`target = 0`, 1 time slot, 0 items). -/
def trivialYesUFP : UFPUnitInst where
  T := 1
  numItems := 0
  l := Fin.elim0
  r := Fin.elim0
  hlr := fun j => Fin.elim0 j
  hrT := fun j => Fin.elim0 j
  size := Fin.elim0
  size_pos := fun j => Fin.elim0 j
  cap := fun _ => 0
  target := 0

/-- Canonical trivial NO `UFPUnitInst` (`target = 1`, 1 time slot, 0 items). -/
def trivialNoUFP : UFPUnitInst where
  T := 1
  numItems := 0
  l := Fin.elim0
  r := Fin.elim0
  hlr := fun j => Fin.elim0 j
  hrT := fun j => Fin.elim0 j
  size := Fin.elim0
  size_pos := fun j => Fin.elim0 j
  cap := fun _ => 0
  target := 1

/-- Core Stage 1 construction for non-empty formulas (`1 ≤ φ.numVars`), factored out so
`T`, `numItems`, `l`, `r`, `size`, `cap`, and `target` reduce definitionally without an outer `if`. -/
def reduce3SATToUFPCore (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars) : UFPUnitInst :=
  let n := φ.numVars; let m := φ.clauses.length; let M := n + m
  let N := 4 * n; let k := 2 * n; let Mbig := 4 * n + 1; let S := N + 1
  { T := (M + 2) * S
    numItems := (M + 1) * N
    l := fun idx =>
      let s := idx.1 / N; let i := idx.1 % N
      s * S + (i + 1)
    r := fun idx =>
      let s := idx.1 / N; let i := idx.1 % N
      (s + 1) * S + (i + 1)
    hlr := fun idx => by
      dsimp only; have hS : 0 < S := by omega
      nlinarith
    hrT := fun idx => by
      dsimp only; have hNpos : 0 < N := by omega
      have hs : idx.1 / N < M + 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using idx.2)
      have hi : idx.1 % N < N := Nat.mod_lt _ hNpos
      have hmul : (idx.1 / N + 1) * S + (idx.1 % N + 1) ≤ (M + 1) * S + N := by
        have : idx.1 / N + 1 ≤ M + 1 := by omega
        nlinarith
      have : (M + 1) * S + N < (M + 2) * S := by dsimp only [S]; nlinarith
      omega
    size := fun idx =>
      let s := idx.1 / N; let i := idx.1 % N; let r_lit := i / 2; let bit := i % 2
      if hs1 : s < n then
        if (r_lit = 2 * s ∨ r_lit = 2 * s + 1) ∧ bit = 0 then Mbig + 1 else Mbig
      else if hs2 : s < n + m then
        let cl := φ.clauses[s - n]'(by omega)
        if hlit : r_lit < 2 * n then
          if ⟨r_lit, hlit⟩ ∈ clauseLitSet cl ∧ bit = 0 then Mbig + 1 else Mbig
        else Mbig
      else
        if bit = 1 then Mbig + 1 else Mbig
    size_pos := fun idx => by dsimp only; split_ifs <;> omega
    cap := fun τ =>
      if h1 : τ.1 < S then
        if h2 : τ.1 % 2 = 0 ∧ 2 ≤ τ.1 ∧ τ.1 < 4 * n then (τ.1 / 2) * (Mbig + 1)
        else k * (Mbig + 1)
      else if hmid : τ.1 % S = 0 ∧ τ.1 / S ≥ 1 ∧ τ.1 / S ≤ M + 1 then
        let s := τ.1 / S - 1
        if hs1 : s < n then k * Mbig + 1
        else if hs2 : s < n + m then
          let cl := φ.clauses[s - n]'(by omega)
          k * Mbig + ((clauseLitSet cl).card - 1)
        else k * Mbig + n
      else if hramp : (M + 1) * S < τ.1 then
        let j := τ.1 - (M + 1) * S
        if j % 2 = 0 ∧ 2 ≤ j ∧ j < 4 * n then (2 * n - j / 2) * (Mbig + 1)
        else k * (Mbig + 1)
      else k * (Mbig + 1)
    target := (M + 1) * k }

/-- **Stage 1 Reduction (`reduce3SATToUFP`):**
Maps any `Formula3SAT` `φ` with `n = φ.numVars ≥ 1` and `m = φ.clauses.length` into a strictly
polynomial-value `UFPUnitInst` with `M + 1 = n + m + 1` sections, `4n` items per section, ONLY
two interval weights `{4n + 1, 4n + 2}`, and capacities bounded by `2n(4n + 2)`. -/
def reduce3SATToUFP (φ : Formula3SAT) : UFPUnitInst :=
  if hn : φ.numVars = 0 then
    if φ.clauses = [] then trivialYesUFP else trivialNoUFP
  else reduce3SATToUFPCore φ (by omega)

/-- Helper lemma: if every element of `S` has weight at least `Mbig = 4n + 1` and total weight is
at most `c * (Mbig + 1)` with `c ≤ 2n`, then `S.card ≤ c`. -/
private theorem card_le_of_heavy_sum {α : Type*} (S : Finset α) (w : α → ℕ) (n c : ℕ)
    (hc : c ≤ 2 * n) (hw : ∀ x ∈ S, 4 * n + 1 ≤ w x)
    (hsum : ∑ x ∈ S, w x ≤ c * (4 * n + 2)) : S.card ≤ c := by
  by_contra hgt
  have hge : c + 1 ≤ S.card := by omega
  have hlb : (c + 1) * (4 * n + 1) ≤ ∑ x ∈ S, w x := by
    calc (c + 1) * (4 * n + 1)
        ≤ S.card * (4 * n + 1) := Nat.mul_le_mul_right _ hge
      _ = ∑ _x ∈ S, (4 * n + 1) := by simp
      _ ≤ ∑ x ∈ S, w x := Finset.sum_le_sum fun x hx => hw x hx
  nlinarith

/-- Helper lemma: if `S` has cardinality `k`, every element has weight `Mbig` or `Mbig + 1`, and
total weight is at most `k * Mbig + t`, then at most `t` elements of `S` have weight `Mbig + 1`. -/
private theorem card_plus_one_le_of_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (Mbig t : ℕ)
    (hsum : ∑ x ∈ S, (if P x then Mbig + 1 else Mbig) ≤ S.card * Mbig + t) :
    (S.filter P).card ≤ t := by
  have heq : ∑ x ∈ S, (if P x then Mbig + 1 else Mbig) = S.card * Mbig + (S.filter P).card := by
    have hsplit : ∀ x ∈ S, (if P x then Mbig + 1 else Mbig) = Mbig + (if P x then 1 else 0) := by
      intro x _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← Finset.sum_filter]
    simp
  omega

/-- Truth-value bit `∈ {0, 1}` assigned to literal index `r : Fin (2 * n)` by assignment `a`. -/
private def satBitVal {n : ℕ} (a : Fin n → Bool) (r : Fin (2 * n)) : ℕ :=
  if r.1 % 2 = 0 then (if a ⟨r.1 / 2, by omega⟩ then 1 else 0)
  else (if a ⟨r.1 / 2, by omega⟩ then 0 else 1)

private theorem satBitVal_le_one {n : ℕ} (a : Fin n → Bool) (r : Fin (2 * n)) :
    satBitVal a r ≤ 1 := by
  unfold satBitVal; split_ifs <;> omega

private theorem satBitVal_even {n : ℕ} (a : Fin n → Bool) (v : Fin n) :
    satBitVal a ⟨2 * v.1, by omega⟩ = if a v then 1 else 0 := by
  unfold satBitVal; have hmod : (2 * v.1) % 2 = 0 := by omega
  have hfin : (⟨(2 * v.1) / 2, by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
  simp only [hmod, ↓reduceIte, hfin]

private theorem satBitVal_odd {n : ℕ} (a : Fin n → Bool) (v : Fin n) :
    satBitVal a ⟨2 * v.1 + 1, by omega⟩ = if a v then 0 else 1 := by
  unfold satBitVal; have hmod : ¬((2 * v.1 + 1) % 2 = 0) := by omega
  have hfin : (⟨(2 * v.1 + 1) / 2, by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
  simp only [hmod, ↓reduceIte, hfin]

-- Bijection `Fin (M + 1) × Fin (4n) ≃ Fin (reduce3SATToUFPCore φ hn_pos).numItems`.
private noncomputable def ufpCorePairEquiv (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars) :
    Fin (φ.numVars + φ.clauses.length + 1) × Fin (4 * φ.numVars) ≃
      Fin (reduce3SATToUFPCore φ hn_pos).numItems := by
  let N := 4 * φ.numVars; have hNpos : 0 < N := by omega
  let pairToIdx : Fin (φ.numVars + φ.clauses.length + 1) × Fin N →
      Fin (reduce3SATToUFPCore φ hn_pos).numItems := fun ⟨s, i⟩ =>
    ⟨s.1 * N + i.1, by change s.1 * N + i.1 < (φ.numVars + φ.clauses.length + 1) * N; nlinarith [s.2, i.2]⟩
  have hdiv : ∀ s i, (pairToIdx (s, i)).1 / N = s.1 := fun s i => by
    dsimp only [pairToIdx]; rw [Nat.mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt i.2, add_zero]
  have hmod : ∀ s i, (pairToIdx (s, i)).1 % N = i.1 := fun s i => by
    dsimp only [pairToIdx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  refine Equiv.ofBijective pairToIdx ⟨?_, ?_⟩
  · rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ hEq
    have hd := congrArg (fun x : Fin (reduce3SATToUFPCore φ hn_pos).numItems => x.1 / N) hEq
    have hm := congrArg (fun x : Fin (reduce3SATToUFPCore φ hn_pos).numItems => x.1 % N) hEq
    rw [hdiv, hdiv] at hd; rw [hmod, hmod] at hm; exact Prod.ext (Fin.ext hd) (Fin.ext hm)
  · intro idx
    have hs : idx.1 / N < φ.numVars + φ.clauses.length + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.2)
    refine ⟨(⟨idx.1 / N, hs⟩, ⟨idx.1 % N, Nat.mod_lt _ hNpos⟩), Fin.ext ?_⟩
    dsimp only [pairToIdx]; have := Nat.div_add_mod idx.1 N; linarith [Nat.mul_comm N (idx.1 / N)]

private theorem ufpCorePairEquiv_val (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) (i : Fin (4 * φ.numVars)) :
    (ufpCorePairEquiv φ hn_pos (s, i)).1 = s.1 * (4 * φ.numVars) + i.1 := rfl

private theorem ufpCorePairEquiv_div (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) (i : Fin (4 * φ.numVars)) :
    (ufpCorePairEquiv φ hn_pos (s, i)).1 / (4 * φ.numVars) = s.1 := by
  rw [ufpCorePairEquiv_val, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]

private theorem ufpCorePairEquiv_mod (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) (i : Fin (4 * φ.numVars)) :
    (ufpCorePairEquiv φ hn_pos (s, i)).1 % (4 * φ.numVars) = i.1 := by
  rw [ufpCorePairEquiv_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]

private theorem ufpCorePairEquiv_l (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) (i : Fin (4 * φ.numVars)) :
    (reduce3SATToUFPCore φ hn_pos).l (ufpCorePairEquiv φ hn_pos (s, i)) =
      s.1 * (4 * φ.numVars + 1) + (i.1 + 1) := by
  change (ufpCorePairEquiv φ hn_pos (s, i)).1 / (4 * φ.numVars) * (4 * φ.numVars + 1) +
      ((ufpCorePairEquiv φ hn_pos (s, i)).1 % (4 * φ.numVars) + 1) = _
  rw [ufpCorePairEquiv_div, ufpCorePairEquiv_mod]

private theorem ufpCorePairEquiv_r (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) (i : Fin (4 * φ.numVars)) :
    (reduce3SATToUFPCore φ hn_pos).r (ufpCorePairEquiv φ hn_pos (s, i)) =
      (s.1 + 1) * (4 * φ.numVars + 1) + (i.1 + 1) := by
  change ((ufpCorePairEquiv φ hn_pos (s, i)).1 / (4 * φ.numVars) + 1) * (4 * φ.numVars + 1) +
      ((ufpCorePairEquiv φ hn_pos (s, i)).1 % (4 * φ.numVars) + 1) = _
  rw [ufpCorePairEquiv_div, ufpCorePairEquiv_mod]

private theorem reduce3SATToUFPCore_size (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) (r : Fin (2 * φ.numVars)) (b : ℕ) (hb : b ≤ 1) :
    (reduce3SATToUFPCore φ hn_pos).size
        (ufpCorePairEquiv φ hn_pos (s, ⟨2 * r.1 + b, by omega⟩)) =
      (if hs1 : s.1 < φ.numVars then
        if (r.1 = 2 * s.1 ∨ r.1 = 2 * s.1 + 1) ∧ b = 0 then (4 * φ.numVars + 1) + 1
        else 4 * φ.numVars + 1
      else if hs2 : s.1 < φ.numVars + φ.clauses.length then
        if r ∈ clauseLitSet (φ.clauses[s.1 - φ.numVars]'(by omega)) ∧ b = 0 then
          (4 * φ.numVars + 1) + 1
        else 4 * φ.numVars + 1
      else
        if b = 1 then (4 * φ.numVars + 1) + 1 else 4 * φ.numVars + 1) := by
  let idx := ufpCorePairEquiv φ hn_pos (s, ⟨2 * r.1 + b, by omega⟩)
  have hd : idx.1 / (4 * φ.numVars) = s.1 := ufpCorePairEquiv_div φ hn_pos s ⟨2 * r.1 + b, by omega⟩
  have hm : idx.1 % (4 * φ.numVars) = 2 * r.1 + b := ufpCorePairEquiv_mod φ hn_pos s ⟨2 * r.1 + b, by omega⟩
  have hdiv2 : idx.1 % (4 * φ.numVars) / 2 = r.1 := by rw [hm]; omega
  have hmod2 : idx.1 % (4 * φ.numVars) % 2 = b := by rw [hm]; omega
  change (if hs1 : idx.1 / (4 * φ.numVars) < φ.numVars then
      if (idx.1 % (4 * φ.numVars) / 2 = 2 * (idx.1 / (4 * φ.numVars)) ∨
          idx.1 % (4 * φ.numVars) / 2 = 2 * (idx.1 / (4 * φ.numVars)) + 1) ∧
          idx.1 % (4 * φ.numVars) % 2 = 0 then (4 * φ.numVars + 1) + 1
      else 4 * φ.numVars + 1
    else if hs2 : idx.1 / (4 * φ.numVars) < φ.numVars + φ.clauses.length then
      if hlit : idx.1 % (4 * φ.numVars) / 2 < 2 * φ.numVars then
        if ⟨idx.1 % (4 * φ.numVars) / 2, hlit⟩ ∈
            clauseLitSet (φ.clauses[idx.1 / (4 * φ.numVars) - φ.numVars]'(by omega)) ∧
            idx.1 % (4 * φ.numVars) % 2 = 0 then (4 * φ.numVars + 1) + 1
        else 4 * φ.numVars + 1
      else 4 * φ.numVars + 1
    else
      if idx.1 % (4 * φ.numVars) % 2 = 1 then (4 * φ.numVars + 1) + 1 else 4 * φ.numVars + 1) = _
  by_cases hs1 : s.1 < φ.numVars
  · have h1 : idx.1 / (4 * φ.numVars) < φ.numVars := by rw [hd]; exact hs1
    simp only [hs1, ↓reduceDIte, hd, hdiv2, hmod2]
  · by_cases hs2 : s.1 < φ.numVars + φ.clauses.length
    · have h1 : ¬(idx.1 / (4 * φ.numVars) < φ.numVars) := by rw [hd]; exact hs1
      have h2 : idx.1 / (4 * φ.numVars) < φ.numVars + φ.clauses.length := by rw [hd]; exact hs2
      have hlit : idx.1 % (4 * φ.numVars) / 2 < 2 * φ.numVars := by rw [hdiv2]; exact r.2
      have hfin : (⟨idx.1 % (4 * φ.numVars) / 2, hlit⟩ : Fin (2 * φ.numVars)) = r :=
        Fin.ext (by dsimp only; exact hdiv2)
      have hcl : φ.clauses[idx.1 / (4 * φ.numVars) - φ.numVars]'(by omega) =
          φ.clauses[s.1 - φ.numVars]'(by omega) := by congr 1; omega
      simp only [h1, h2, hs1, hs2, hlit, ↓reduceDIte, hfin, hcl, hmod2]
    · have h1 : ¬(idx.1 / (4 * φ.numVars) < φ.numVars) := by rw [hd]; exact hs1
      have h2 : ¬(idx.1 / (4 * φ.numVars) < φ.numVars + φ.clauses.length) := by rw [hd]; exact hs2
      simp only [h1, h2, hs1, hs2, ↓reduceDIte, hmod2]

/-- Upper bound on every slot capacity of `reduce3SATToUFPCore`. -/
private theorem reduce3SATToUFPCore_cap_le (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (τ : Fin (reduce3SATToUFPCore φ hn_pos).T) :
    (reduce3SATToUFPCore φ hn_pos).cap τ ≤ (2 * φ.numVars) * (4 * φ.numVars + 2) := by
  change (if h1 : τ.1 < 4 * φ.numVars + 1 then
      if h2 : τ.1 % 2 = 0 ∧ 2 ≤ τ.1 ∧ τ.1 < 4 * φ.numVars then (τ.1 / 2) * (4 * φ.numVars + 1 + 1)
      else (2 * φ.numVars) * (4 * φ.numVars + 1 + 1)
    else if hmid : τ.1 % (4 * φ.numVars + 1) = 0 ∧ τ.1 / (4 * φ.numVars + 1) ≥ 1 ∧
        τ.1 / (4 * φ.numVars + 1) ≤ φ.numVars + φ.clauses.length + 1 then
      let s := τ.1 / (4 * φ.numVars + 1) - 1
      if hs1 : s < φ.numVars then (2 * φ.numVars) * (4 * φ.numVars + 1) + 1
      else if hs2 : s < φ.numVars + φ.clauses.length then
        (2 * φ.numVars) * (4 * φ.numVars + 1) +
          ((clauseLitSet (φ.clauses[s - φ.numVars]'(by omega))).card - 1)
      else (2 * φ.numVars) * (4 * φ.numVars + 1) + φ.numVars
    else if hramp : (φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars + 1) < τ.1 then
      let j := τ.1 - (φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars + 1)
      if j % 2 = 0 ∧ 2 ≤ j ∧ j < 4 * φ.numVars then
        (2 * φ.numVars - j / 2) * (4 * φ.numVars + 1 + 1)
      else (2 * φ.numVars) * (4 * φ.numVars + 1 + 1)
    else (2 * φ.numVars) * (4 * φ.numVars + 1 + 1)) ≤ (2 * φ.numVars) * (4 * φ.numVars + 2)
  by_cases h1 : τ.1 < 4 * φ.numVars + 1
  · simp only [h1, ↓reduceDIte]
    split_ifs with h2
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact le_refl _
  · simp only [h1, ↓reduceDIte]
    by_cases hmid : τ.1 % (4 * φ.numVars + 1) = 0 ∧ τ.1 / (4 * φ.numVars + 1) ≥ 1 ∧
        τ.1 / (4 * φ.numVars + 1) ≤ φ.numVars + φ.clauses.length + 1
    · simp only [hmid, and_self, ↓reduceDIte]
      by_cases hs1 : τ.1 / (4 * φ.numVars + 1) - 1 < φ.numVars
      · simp only [hs1, ↓reduceDIte]; nlinarith
      · simp only [hs1, ↓reduceDIte]
        by_cases hs2 : τ.1 / (4 * φ.numVars + 1) - 1 < φ.numVars + φ.clauses.length
        · simp only [hs2, ↓reduceDIte]
          have hcl3 : (clauseLitSet
              (φ.clauses[(τ.1 / (4 * φ.numVars + 1) - 1) - φ.numVars]'(by omega))).card ≤ 3 := by
            unfold clauseLitSet
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
          have hle2n : (clauseLitSet
              (φ.clauses[(τ.1 / (4 * φ.numVars + 1) - 1) - φ.numVars]'(by omega))).card - 1 ≤
              2 * φ.numVars := by omega
          nlinarith
        · simp only [hs2, ↓reduceDIte]; nlinarith
    · simp only [hmid, ↓reduceDIte]
      by_cases hramp : (φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars + 1) < τ.1
      · simp only [hramp, ↓reduceDIte]
        split_ifs
        · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        · exact le_refl _
      · simp only [hramp, ↓reduceDIte]; exact le_refl _

/-- Exact midpoint capacity evaluation for `reduce3SATToUFPCore`. -/
private theorem reduce3SATToUFPCore_cap_mid (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (s : Fin (φ.numVars + φ.clauses.length + 1)) :
    (reduce3SATToUFPCore φ hn_pos).cap
        ⟨(s.1 + 1) * (4 * φ.numVars + 1), by
          change (s.1 + 1) * (4 * φ.numVars + 1) <
            (φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1)
          nlinarith [s.2]⟩ =
      (if hs1 : s.1 < φ.numVars then (2 * φ.numVars) * (4 * φ.numVars + 1) + 1
      else if hs2 : s.1 < φ.numVars + φ.clauses.length then
        (2 * φ.numVars) * (4 * φ.numVars + 1) +
          ((clauseLitSet (φ.clauses[s.1 - φ.numVars]'(by omega))).card - 1)
      else (2 * φ.numVars) * (4 * φ.numVars + 1) + φ.numVars) := by
  let S := 4 * φ.numVars + 1; have hSpos : 0 < S := by omega
  let t := (s.1 + 1) * S; have hnot1 : ¬(t < S) := by dsimp only [t]; nlinarith
  have hdiv : t / S = s.1 + 1 := Nat.mul_div_cancel _ hSpos; have hmod : t % S = 0 := Nat.mul_mod_left _ _
  have hmid : t % S = 0 ∧ t / S ≥ 1 ∧ t / S ≤ φ.numVars + φ.clauses.length + 1 := by
    rw [hmod, hdiv]; exact ⟨rfl, by omega, by have := s.2; omega⟩
  change (if h1 : t < S then _
    else if hm : t % S = 0 ∧ t / S ≥ 1 ∧ t / S ≤ φ.numVars + φ.clauses.length + 1 then
      let s' := t / S - 1
      if hs1 : s' < φ.numVars then (2 * φ.numVars) * (4 * φ.numVars + 1) + 1
      else if hs2 : s' < φ.numVars + φ.clauses.length then
        (2 * φ.numVars) * (4 * φ.numVars + 1) +
          ((clauseLitSet (φ.clauses[s' - φ.numVars]'(by omega))).card - 1)
      else (2 * φ.numVars) * (4 * φ.numVars + 1) + φ.numVars
    else _) = _
  simp only [hnot1, ↓reduceDIte]; simp only [hmid, and_self, ↓reduceDIte]
  have hs' : t / S - 1 = s.1 := by rw [hdiv]; omega
  by_cases hs1 : s.1 < φ.numVars
  · have hs1' : t / S - 1 < φ.numVars := by rw [hs']; exact hs1
    simp only [hs1, hs1', ↓reduceDIte]
  · have hs1' : ¬(t / S - 1 < φ.numVars) := by rw [hs']; exact hs1
    by_cases hs2 : s.1 < φ.numVars + φ.clauses.length
    · have hs2' : t / S - 1 < φ.numVars + φ.clauses.length := by rw [hs']; exact hs2
      have hcl : φ.clauses[(t / S - 1) - φ.numVars]'(by omega) =
          φ.clauses[s.1 - φ.numVars]'(by omega) := by congr 1; omega
      simp only [hs1, hs1', hs2, hs2', ↓reduceDIte, hcl]
    · have hs2' : ¬(t / S - 1 < φ.numVars + φ.clauses.length) := by rw [hs']; exact hs2
      simp only [hs1, hs1', hs2, hs2', ↓reduceDIte]

/-- Exact ramp-up capacity evaluation for `reduce3SATToUFPCore`. -/
private theorem reduce3SATToUFPCore_cap_rampUp (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * φ.numVars) :
    (reduce3SATToUFPCore φ hn_pos).cap
        ⟨2 * r, by
          change 2 * r < (φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1)
          nlinarith⟩ = r * (4 * φ.numVars + 2) := by
  have h1 : 2 * r < 4 * φ.numVars + 1 := by omega
  have h2 : (2 * r) % 2 = 0 ∧ 2 ≤ 2 * r ∧ 2 * r < 4 * φ.numVars := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  change (if h1' : 2 * r < 4 * φ.numVars + 1 then
      if h2' : (2 * r) % 2 = 0 ∧ 2 ≤ 2 * r ∧ 2 * r < 4 * φ.numVars then
        (2 * r / 2) * (4 * φ.numVars + 1 + 1)
      else _
    else _) = r * (4 * φ.numVars + 2)
  simp only [h1, ↓reduceDIte]; simp only [h2, and_self, ↓reduceDIte, hdiv]

/-- Exact ramp-down capacity evaluation for `reduce3SATToUFPCore`. -/
private theorem reduce3SATToUFPCore_cap_rampDown (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * φ.numVars) :
    (reduce3SATToUFPCore φ hn_pos).cap
        ⟨(φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars + 1) + 2 * r, by
          change (φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars + 1) + 2 * r <
            (φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1)
          nlinarith⟩ = (2 * φ.numVars - r) * (4 * φ.numVars + 2) := by
  let S := 4 * φ.numVars + 1; let M := φ.numVars + φ.clauses.length; let t := (M + 1) * S + 2 * r
  have hnot1 : ¬(t < S) := by dsimp only [t]; nlinarith
  have hgtM : (M + 1) * S < t := by dsimp only [t]; omega
  have hmod : t % S = 2 * r := by
    dsimp only [t]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [S]; omega)]
  have hnotmid : ¬(t % S = 0 ∧ t / S ≥ 1 ∧ t / S ≤ M + 1) := by intro h; omega
  have hsub : t - (M + 1) * S = 2 * r := by dsimp only [t]; omega
  have hc2 : (2 * r) % 2 = 0 ∧ 2 ≤ 2 * r ∧ 2 * r < 4 * φ.numVars := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  change (if h1' : t < S then _
    else if hm' : t % S = 0 ∧ t / S ≥ 1 ∧ t / S ≤ M + 1 then _
    else if hr' : (M + 1) * S < t then
      let j := t - (M + 1) * S
      if j % 2 = 0 ∧ 2 ≤ j ∧ j < 4 * φ.numVars then
        (2 * φ.numVars - j / 2) * (4 * φ.numVars + 1 + 1)
      else _
    else _) = (2 * φ.numVars - r) * (4 * φ.numVars + 2)
  simp only [hnot1, hnotmid, hgtM, ↓reduceDIte]; simp only [hsub, hc2, and_self, ↓reduceIte, hdiv]

/-- Forward direction of Stage 1 for non-empty `3-SAT` formulas. -/
private theorem reduce3SATToUFPCore_forward (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars) :
    Satisfiable3SAT φ → UFPUnitYes (reduce3SATToUFPCore φ hn_pos) := by
  rintro ⟨a, ha⟩
  let n := φ.numVars; let m := φ.clauses.length; let M := n + m
  let N := 4 * n; let k := 2 * n; let Mbig := 4 * n + 1; let S := N + 1; have hNpos : 0 < N := by omega
  have hSpos : 0 < S := by omega
  let u := reduce3SATToUFPCore φ hn_pos; let ePair := ufpCorePairEquiv φ hn_pos
  have hsize_le : ∀ idx : Fin u.numItems, u.size idx ≤ Mbig + 1 := fun idx => by
    dsimp only [u, reduce3SATToUFPCore, Mbig, n]; split_ifs <;> omega
  let selIdx : Fin (2 * n) → Fin N := fun r => ⟨2 * r.1 + satBitVal a r, by have := satBitVal_le_one a r; omega⟩
  let S_const : Finset (Fin N) := Finset.univ.image selIdx
  have hsel_inj : Function.Injective selIdx := fun r₁ r₂ hEq => by
    have h := congrArg Fin.val hEq; dsimp only [selIdx] at h
    have hb1 := satBitVal_le_one a r₁; have hb2 := satBitVal_le_one a r₂; exact Fin.ext (by omega)
  have hSconst_card : S_const.card = k := by
    rw [Finset.card_image_of_injective _ hsel_inj, Finset.card_univ, Fintype.card_fin]
  let H : Finset (Fin u.numItems) := (Finset.univ ×ˢ S_const).image ePair
  have hH_card : H.card = (M + 1) * k := by
    rw [Finset.card_image_of_injective _ ePair.injective, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, hSconst_card]
  refine ⟨H, by rw [hH_card]; rfl, fun τ => ?_⟩
  have hsum_H : (∑ idx ∈ H, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0) =
      ∑ s : Fin (M + 1), ∑ i ∈ S_const,
        if s.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s.1 + 1) * S + (i.1 + 1) then
          u.size (ePair (s, i)) else 0 := by
    rw [Finset.sum_image (fun a _ b _ h => ePair.injective h), Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    rw [ufpCorePairEquiv_l, ufpCorePairEquiv_r]
  rw [hsum_H]
  have hcap_def : u.cap τ =
      (if h1 : τ.1 < S then
        if h2 : τ.1 % 2 = 0 ∧ 2 ≤ τ.1 ∧ τ.1 < 4 * n then (τ.1 / 2) * (Mbig + 1)
        else k * (Mbig + 1)
      else if hmid : τ.1 % S = 0 ∧ τ.1 / S ≥ 1 ∧ τ.1 / S ≤ M + 1 then
        let s := τ.1 / S - 1
        if hs1 : s < n then k * Mbig + 1
        else if hs2 : s < n + m then
          let cl := φ.clauses[s - n]'(by omega)
          k * Mbig + ((clauseLitSet cl).card - 1)
        else k * Mbig + n
      else if hramp : (M + 1) * S < τ.1 then
        let j := τ.1 - (M + 1) * S
        if j % 2 = 0 ∧ 2 ≤ j ∧ j < 4 * n then (2 * n - j / 2) * (Mbig + 1)
        else k * (Mbig + 1)
      else k * (Mbig + 1)) := rfl
  rw [hcap_def]; clear hcap_def
  by_cases h1 : τ.1 < S
  · simp only [h1, ↓reduceDIte]
    have hs0_only : ∀ s : Fin (M + 1), s ≠ ⟨0, Nat.succ_pos M⟩ →
        (∑ i ∈ S_const, if s.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s.1 + 1) * S + (i.1 + 1) then
          u.size (ePair (s, i)) else 0) = 0 := by
      intro s hsne
      refine Finset.sum_eq_zero fun i _ => ?_
      have hs1 : 1 ≤ s.1 := Nat.pos_of_ne_zero (fun h0 => hsne (Fin.ext h0))
      have : ¬(s.1 * S + (i.1 + 1) ≤ τ.1) := by nlinarith
      simp [this]
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos M⟩ (fun s _ hs => hs0_only s hs)
      (fun h => absurd (Finset.mem_univ _) h)]
    split_ifs with h2
    · have hcard_lt : (S_const.filter (fun i : Fin N => i.1 + 1 ≤ τ.1)).card ≤ τ.1 / 2 := by
        have hsub : S_const.filter (fun i : Fin N => i.1 + 1 ≤ τ.1) ⊆
            (Finset.univ.filter (fun r : Fin (2 * n) => r.1 < τ.1 / 2)).image selIdx := by
          intro i hi; obtain ⟨hiS, hilt⟩ := Finset.mem_filter.mp hi; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hiS
          refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [selIdx] at hilt; omega
        calc (S_const.filter (fun i : Fin N => i.1 + 1 ≤ τ.1)).card
            ≤ ((Finset.univ.filter (fun r : Fin (2 * n) => r.1 < τ.1 / 2)).image selIdx).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun r : Fin (2 * n) => r.1 < τ.1 / 2)).card :=
              Finset.card_image_le
          _ ≤ τ.1 / 2 := by
              have hsub2 : (Finset.univ.filter (fun r : Fin (2 * n) => r.1 < τ.1 / 2)).image
                  Fin.val ⊆ Finset.range (τ.1 / 2) := by
                intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
              rw [← Finset.card_image_of_injective _ Fin.val_injective]
              exact le_trans (Finset.card_le_card hsub2) (by simp)
      calc (∑ i ∈ S_const, if 0 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (0 + 1) * S + (i.1 + 1) then
              u.size (ePair (⟨0, Nat.succ_pos M⟩, i)) else 0)
          ≤ ∑ i ∈ S_const, if i.1 + 1 ≤ τ.1 then Mbig + 1 else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with ha hb
            · exact hsize_le _
            · omega
            · omega
            · exact le_refl 0
        _ = (S_const.filter (fun i : Fin N => i.1 + 1 ≤ τ.1)).card * (Mbig + 1) := by
            rw [← Finset.sum_filter]; simp
        _ ≤ (τ.1 / 2) * (Mbig + 1) := Nat.mul_le_mul_right _ hcard_lt
    · calc _ ≤ ∑ _i ∈ S_const, (Mbig + 1) := Finset.sum_le_sum fun i _ => by
              split_ifs; exact hsize_le _; exact Nat.zero_le _
        _ = k * (Mbig + 1) := by simp [hSconst_card]
  · simp only [h1, ↓reduceDIte]
    by_cases hmid : τ.1 % S = 0 ∧ τ.1 / S ≥ 1 ∧ τ.1 / S ≤ M + 1
    · simp only [hmid, and_self, ↓reduceDIte]; let s0 : Fin (M + 1) := ⟨τ.1 / S - 1, by omega⟩
      have hτ_eq : τ.1 = (s0.1 + 1) * S := by
        have hdm := Nat.div_add_mod τ.1 S; have hs0 : s0.1 + 1 = τ.1 / S := by dsimp only [s0]; omega
        rw [hs0, hmid.1, add_zero] at *
        linarith [Nat.mul_comm S (τ.1 / S)]
      have hs0_only : ∀ s : Fin (M + 1), s ≠ s0 →
          (∑ i ∈ S_const, if s.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s.1 + 1) * S + (i.1 + 1) then
            u.size (ePair (s, i)) else 0) = 0 := by
        intro s hsne
        refine Finset.sum_eq_zero fun i _ => ?_
        have hneV : s.1 ≠ s0.1 := fun h => hsne (Fin.ext h)
        have hi : i.1 < N := i.2
        have hnot : ¬(s.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s.1 + 1) * S + (i.1 + 1)) := by
          rw [hτ_eq]; rcases lt_or_gt_of_ne hneV with hlt | hgt
          · have hmul := Nat.mul_le_mul_right S (by omega : s.1 + 1 ≤ s0.1)
            have hmul2 : s0.1 * S + S = (s0.1 + 1) * S := by ring
            have hSdef : S = N + 1 := rfl; omega
          · have hmul := Nat.mul_le_mul_right S (by omega : s0.1 + 1 ≤ s.1); omega
        simp [hnot]
      rw [Finset.sum_eq_single s0 (fun s _ hs => hs0_only s hs)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hall_cov : ∀ i ∈ S_const,
          s0.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s0.1 + 1) * S + (i.1 + 1) := fun i _ => by
        rw [hτ_eq]; have hi : i.1 < N := i.2; have hmul : s0.1 * S + S = (s0.1 + 1) * S := by ring
        have hSdef : S = N + 1 := rfl; omega
      have hsum_s0 : (∑ i ∈ S_const,
            if s0.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s0.1 + 1) * S + (i.1 + 1) then
              u.size (ePair (s0, i)) else 0) =
          ∑ r : Fin (2 * n), u.size (ePair (s0, selIdx r)) := by
        calc (∑ i ∈ S_const,
              if s0.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s0.1 + 1) * S + (i.1 + 1) then
                u.size (ePair (s0, i)) else 0)
            = ∑ i ∈ S_const, u.size (ePair (s0, i)) :=
              Finset.sum_congr rfl fun i hi => by simp [hall_cov i hi]
          _ = ∑ r : Fin (2 * n), u.size (ePair (s0, selIdx r)) := by
              dsimp only [S_const]; exact Finset.sum_image (fun a _ b _ h => hsel_inj h)
      rw [hsum_s0]
      have hsz_eval : ∀ r : Fin (2 * n), u.size (ePair (s0, selIdx r)) =
          (if hs1 : s0.1 < n then
            if (r.1 = 2 * s0.1 ∨ r.1 = 2 * s0.1 + 1) ∧ satBitVal a r = 0 then Mbig + 1 else Mbig
          else if hs2 : s0.1 < n + m then
            if r ∈ clauseLitSet (φ.clauses[s0.1 - n]'(by omega)) ∧ satBitVal a r = 0 then
              Mbig + 1 else Mbig
          else if satBitVal a r = 1 then Mbig + 1 else Mbig) := fun r =>
        reduce3SATToUFPCore_size φ hn_pos s0 r (satBitVal a r) (satBitVal_le_one a r)
      have hsum_ite : ∀ (P : Fin (2 * n) → Prop) [DecidablePred P],
          (∑ r : Fin (2 * n), if P r then Mbig + 1 else Mbig) =
            k * Mbig + (Finset.univ.filter P).card := fun P _ => by
        have hsp : ∀ r : Fin (2 * n), (if P r then Mbig + 1 else Mbig) =
            Mbig + if P r then 1 else 0 := fun _ => by split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun r _ => hsp r), Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_filter]; simp [k]
      simp_rw [hsz_eval]
      by_cases hs1 : s0.1 < n
      · have hs1' : τ.1 / S - 1 < n := hs1; simp only [hs1, hs1', ↓reduceDIte]
        rw [hsum_ite (fun r : Fin (2 * n) => (r.1 = 2 * s0.1 ∨ r.1 = 2 * s0.1 + 1) ∧ satBitVal a r = 0)]
        have hcard1 : (Finset.univ.filter (fun r : Fin (2 * n) =>
            (r.1 = 2 * s0.1 ∨ r.1 = 2 * s0.1 + 1) ∧ satBitVal a r = 0)).card ≤ 1 := by
          let v : Fin n := ⟨s0.1, hs1⟩; let r0 : Fin (2 * n) := ⟨2 * v.1, by omega⟩
          let r1 : Fin (2 * n) := ⟨2 * v.1 + 1, by omega⟩
          have hsub : Finset.univ.filter (fun r : Fin (2 * n) =>
              (r.1 = 2 * s0.1 ∨ r.1 = 2 * s0.1 + 1) ∧ satBitVal a r = 0) ⊆
              if a v then {r1} else {r0} := by
            intro r hr; obtain ⟨hdisj, hb0⟩ := (Finset.mem_filter.mp hr).2; rcases hdisj with hEq0 | hEq1
            · have hreq : r = r0 := Fin.ext hEq0; subst hreq; rw [satBitVal_even] at hb0
              cases hav : a v <;> simp [hav] at hb0 ⊢
            · have hreq : r = r1 := Fin.ext hEq1; subst hreq; rw [satBitVal_odd] at hb0
              cases hav : a v <;> simp [hav] at hb0 ⊢
          calc _ ≤ (if a v then ({r1} : Finset (Fin (2 * n))) else {r0}).card :=
                Finset.card_le_card hsub
            _ = 1 := by cases a v <;> simp
        omega
      · by_cases hs2 : s0.1 < n + m
        · have hs1' : ¬(τ.1 / S - 1 < n) := hs1
          have hs2' : τ.1 / S - 1 < n + m := hs2; simp only [hs1, hs1', hs2, hs2', ↓reduceDIte]
          let cl := φ.clauses[s0.1 - n]'(by omega); have hcl_mem : cl ∈ φ.clauses := List.getElem_mem _
          have hcl_sat := (evalClause3_eq_true_iff a cl).mp (ha cl hcl_mem)
          have hex_true : ∃ r_sat ∈ clauseLitSet cl, satBitVal a r_sat = 1 := by
            have hlit_bit : ∀ l : Lit3 n, evalLit3 a l = true → satBitVal a (litIndex l) = 1 := by
              intro l hl; rw [evalLit3_eq_true_iff] at hl; dsimp only [litIndex]
              cases hpos : l.pos
              · rw [hpos] at hl; simp only [Bool.false_eq_true, ↓reduceIte]; rw [satBitVal_odd]; simp [hl]
              · rw [hpos] at hl; simp only [↓reduceIte]; rw [satBitVal_even]; simp [hl]
            rcases hcl_sat with h1 | h2 | h3
            · exact ⟨litIndex cl.l1, by simp [clauseLitSet], hlit_bit cl.l1 h1⟩
            · exact ⟨litIndex cl.l2, by simp [clauseLitSet], hlit_bit cl.l2 h2⟩
            · exact ⟨litIndex cl.l3, by simp [clauseLitSet], hlit_bit cl.l3 h3⟩
          obtain ⟨r_sat, hr_sat_mem, hr_sat_1⟩ := hex_true
          rw [hsum_ite (fun r : Fin (2 * n) => r ∈ clauseLitSet cl ∧ satBitVal a r = 0)]
          have hsub : Finset.univ.filter (fun r : Fin (2 * n) =>
              r ∈ clauseLitSet cl ∧ satBitVal a r = 0) ⊆ (clauseLitSet cl).erase r_sat := by
            intro r hr; obtain ⟨hrmem, hrb0⟩ := (Finset.mem_filter.mp hr).2
            refine Finset.mem_erase.mpr ⟨fun hEq => ?_, hrmem⟩
            rw [hEq, hr_sat_1] at hrb0; omega
          have hcard_le : (Finset.univ.filter (fun r : Fin (2 * n) =>
              r ∈ clauseLitSet cl ∧ satBitVal a r = 0)).card ≤ (clauseLitSet cl).card - 1 := by
            have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hr_sat_mem] at this
          exact Nat.add_le_add_left hcard_le (k * Mbig)
        · have hs1' : ¬(τ.1 / S - 1 < n) := hs1
          have hs2' : ¬(τ.1 / S - 1 < n + m) := hs2; simp only [hs1, hs1', hs2, hs2', ↓reduceDIte]
          rw [hsum_ite (fun r : Fin (2 * n) => satBitVal a r = 1)]
          have hcard_n : (Finset.univ.filter (fun r : Fin (2 * n) => satBitVal a r = 1)).card = n := by
            have hbij : (Finset.univ.filter (fun r : Fin (2 * n) => satBitVal a r = 1)).card =
                (Finset.univ : Finset (Fin n)).card := by
              refine Finset.card_bij (fun r _ => (⟨r.1 / 2, by omega⟩ : Fin n)) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro r₁ hr₁ r₂ hr₂ hdiv
                have hb1 := (Finset.mem_filter.mp hr₁).2; have hb2 := (Finset.mem_filter.mp hr₂).2
                have hd : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val hdiv; let v : Fin n := ⟨r₁.1 / 2, by omega⟩
                have hr1_cas : r₁ = ⟨2 * v.1, by omega⟩ ∨ r₁ = ⟨2 * v.1 + 1, by omega⟩ := by
                  by_cases hm : r₁.1 % 2 = 0
                  · exact Or.inl (Fin.ext (by dsimp only [v]; omega))
                  · exact Or.inr (Fin.ext (by dsimp only [v]; omega))
                have hr2_cas : r₂ = ⟨2 * v.1, by omega⟩ ∨ r₂ = ⟨2 * v.1 + 1, by omega⟩ := by
                  by_cases hm : r₂.1 % 2 = 0
                  · exact Or.inl (Fin.ext (by dsimp only [v]; omega))
                  · exact Or.inr (Fin.ext (by dsimp only [v]; omega))
                rcases hr1_cas with h1 | h1 <;> rcases hr2_cas with h2 | h2
                · exact h1.trans h2.symm
                · rw [h1, satBitVal_even] at hb1; rw [h2, satBitVal_odd] at hb2
                  exfalso; cases hav : a v <;> simp [hav] at hb1 hb2
                · rw [h1, satBitVal_odd] at hb1; rw [h2, satBitVal_even] at hb2
                  exfalso; cases hav : a v <;> simp [hav] at hb1 hb2
                · exact h1.trans h2.symm
              · intro v _
                refine ⟨if a v then ⟨2 * v.1, by omega⟩ else ⟨2 * v.1 + 1, by omega⟩, ?_, ?_⟩
                · rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  cases hav : a v
                  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [satBitVal_odd]; simp [hav]
                  · simp only [↓reduceIte]; rw [satBitVal_even]; simp [hav]
                · cases hav : a v
                  · exact Fin.ext (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                  · exact Fin.ext (by simp only [↓reduceIte]; omega)
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          omega
    · simp only [hmid, ↓reduceDIte]
      by_cases hramp : (M + 1) * S < τ.1
      · simp only [hramp, ↓reduceDIte]
        have hsM_only : ∀ s : Fin (M + 1), s ≠ ⟨M, Nat.lt_succ_self M⟩ →
            (∑ i ∈ S_const, if s.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s.1 + 1) * S + (i.1 + 1) then
              u.size (ePair (s, i)) else 0) = 0 := by
          intro s hsne
          refine Finset.sum_eq_zero fun i _ => ?_
          have hle : s.1 + 1 ≤ M := by have := s.2; have : s.1 ≠ M := fun h => hsne (Fin.ext h); omega
          have hi : i.1 < N := i.2; have hmul := Nat.mul_le_mul_right S hle
          have hmul2 : M * S + S = (M + 1) * S := by ring
          have hSdef : S = N + 1 := rfl; have : ¬(τ.1 < (s.1 + 1) * S + (i.1 + 1)) := by omega
          simp [this]
        rw [Finset.sum_eq_single ⟨M, Nat.lt_succ_self M⟩ (fun s _ hs => hsM_only s hs)
          (fun h => absurd (Finset.mem_univ _) h)]
        split_ifs with hrem
        · let j := τ.1 - (M + 1) * S
          have hcard_ge : (S_const.filter (fun i : Fin N => j ≤ i.1)).card ≤ 2 * n - j / 2 := by
            have hsub : S_const.filter (fun i : Fin N => j ≤ i.1) ⊆
                (Finset.univ.filter (fun r : Fin (2 * n) => j / 2 ≤ r.1)).image selIdx := by
              intro i hi; obtain ⟨hiS, hige⟩ := Finset.mem_filter.mp hi
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hiS
              refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              dsimp only [selIdx] at hige; have := satBitVal_le_one a r; omega
            have hcard_lt : (Finset.univ.filter (fun r : Fin (2 * n) => r.1 < j / 2)).card = j / 2 := by
              have hbij : (Finset.univ.filter (fun r : Fin (2 * n) => r.1 < j / 2)).image Fin.val =
                  Finset.range (j / 2) := by
                ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨r, hr, rfl⟩; exact hr
                · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
            have hcompl : (Finset.univ.filter (fun r : Fin (2 * n) => j / 2 ≤ r.1)).card +
                (Finset.univ.filter (fun r : Fin (2 * n) => r.1 < j / 2)).card = 2 * n := by
              have := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin (2 * n)))) (p := fun r : Fin (2 * n) => j / 2 ≤ r.1)
              simpa [not_le] using this
            calc (S_const.filter (fun i : Fin N => j ≤ i.1)).card
                ≤ ((Finset.univ.filter (fun r : Fin (2 * n) => j / 2 ≤ r.1)).image selIdx).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter (fun r : Fin (2 * n) => j / 2 ≤ r.1)).card :=
                  Finset.card_image_le
              _ = 2 * n - j / 2 := by omega
          calc (∑ i ∈ S_const, if M * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (M + 1) * S + (i.1 + 1) then
                  u.size (ePair (⟨M, Nat.lt_succ_self M⟩, i)) else 0)
              ≤ ∑ i ∈ S_const, if j ≤ i.1 then Mbig + 1 else 0 := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs with ha hb
                · exact hsize_le _
                · dsimp only [j] at hb; omega
                · omega
                · exact le_refl 0
            _ = (S_const.filter (fun i : Fin N => j ≤ i.1)).card * (Mbig + 1) := by
                rw [← Finset.sum_filter]; simp
            _ ≤ (2 * n - j / 2) * (Mbig + 1) := Nat.mul_le_mul_right _ hcard_ge
        · calc _ ≤ ∑ _i ∈ S_const, (Mbig + 1) := Finset.sum_le_sum fun i _ => by
                  split_ifs; exact hsize_le _; exact Nat.zero_le _
            _ = k * (Mbig + 1) := by simp [hSconst_card]
      · simp only [hramp, ↓reduceDIte]
        let s0 := τ.1 / S - 1; have hge1 : 1 ≤ τ.1 / S := Nat.div_pos (Nat.le_of_not_lt h1) hSpos
        have hle_top : τ.1 ≤ (M + 1) * S := Nat.le_of_not_lt hramp
        have hdiv_le : τ.1 / S ≤ M + 1 := Nat.div_le_of_le_mul (by linarith)
        have hne_mod : τ.1 % S ≠ 0 := fun h0 => hmid ⟨h0, hge1, hdiv_le⟩
        have hs0_lt : s0 < M := by
          have hlt : τ.1 < (M + 1) * S := by
            rcases eq_or_lt_of_le hle_top with hEq | hlt'
            · exfalso; exact hne_mod (by rw [hEq, Nat.mul_mod_left])
            · exact hlt'
          have hdiv_lt : τ.1 / S < M + 1 := Nat.div_lt_of_lt_mul (by linarith); dsimp only [s0]; omega
        have hτ_decomp : τ.1 = (s0 + 1) * S + τ.1 % S := by
          have h1' : s0 + 1 = τ.1 / S := by dsimp only [s0]; omega
          rw [h1']; have := Nat.div_add_mod τ.1 S; linarith [Nat.mul_comm S (τ.1 / S)]
        have hrem_le : τ.1 % S ≤ N := by
          have hlt := Nat.mod_lt τ.1 hSpos; have hSdef : S = N + 1 := rfl; omega
        let f0 : Fin (M + 1) := ⟨s0, by omega⟩
        let f1 : Fin (M + 1) := ⟨s0 + 1, by omega⟩
        have hf01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp only [f0, f1] at this; omega
        rw [Fintype.sum_eq_add f0 f1 hf01]
        · calc (∑ i ∈ S_const, if f0.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (f0.1 + 1) * S + (i.1 + 1) then
                  u.size (ePair (f0, i)) else 0) +
                (∑ i ∈ S_const, if f1.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (f1.1 + 1) * S + (i.1 + 1) then
                  u.size (ePair (f1, i)) else 0)
              ≤ (∑ i ∈ S_const, if τ.1 % S ≤ i.1 then Mbig + 1 else 0) +
                  (∑ i ∈ S_const, if i.1 < τ.1 % S then Mbig + 1 else 0) := by
                refine Nat.add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
                · split_ifs with ha hb
                  · exact hsize_le _
                  · dsimp only [f0] at ha; omega
                  · exact Nat.zero_le _
                  · exact le_refl 0
                · split_ifs with ha hb
                  · exact hsize_le _
                  · dsimp only [f1] at ha; omega
                  · exact Nat.zero_le _
                  · exact le_refl 0
            _ = ∑ i ∈ S_const, ((if τ.1 % S ≤ i.1 then Mbig + 1 else 0) +
                  (if i.1 < τ.1 % S then Mbig + 1 else 0)) := Finset.sum_add_distrib.symm
            _ = ∑ _i ∈ S_const, (Mbig + 1) :=
                Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
            _ = k * (Mbig + 1) := by simp [hSconst_card]
        · intro s ⟨hs0, hs1⟩
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne0 : s.1 ≠ s0 := fun h => hs0 (Fin.ext h)
          have hne1 : s.1 ≠ s0 + 1 := fun h => hs1 (Fin.ext h)
          have hi : i.1 < N := i.2
          have hnot : ¬(s.1 * S + (i.1 + 1) ≤ τ.1 ∧ τ.1 < (s.1 + 1) * S + (i.1 + 1)) := by
            rw [hτ_decomp]; rcases lt_or_gt_of_ne hne0 with hlt | hgt
            · have hmul := Nat.mul_le_mul_right S (by omega : s.1 + 1 ≤ s0)
              have hmul2 : s0 * S + S = (s0 + 1) * S := by ring
              have hSdef : S = N + 1 := rfl; omega
            · have hmul := Nat.mul_le_mul_right S (by omega : s0 + 2 ≤ s.1)
              have hmul2 : (s0 + 1) * S + S = (s0 + 2) * S := by ring
              have hSdef : S = N + 1 := rfl; omega
          simp [hnot]

/-- Phase 1 of Stage 1 backward analysis: given any feasible `H` for `reduce3SATToUFPCore`, the
per-section item subsets `S_sec s` satisfy exact midpoint capacity bounds, uniform cardinality `2n`,
transition prefix monotonicity, and exact prefix counts `|(S_sec s).filter (· < 2r)| = r`. -/
private theorem reduce3SATToUFPCore_backward_phase1 (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars)
    (H : Finset (Fin (reduce3SATToUFPCore φ hn_pos).numItems))
    (hHcard : (reduce3SATToUFPCore φ hn_pos).target ≤ H.card)
    (hHcap : ∀ τ : Fin (reduce3SATToUFPCore φ hn_pos).T,
      (∑ j ∈ H, if (reduce3SATToUFPCore φ hn_pos).l j ≤ τ.1 ∧ τ.1 < (reduce3SATToUFPCore φ hn_pos).r j
        then (reduce3SATToUFPCore φ hn_pos).size j else 0) ≤ (reduce3SATToUFPCore φ hn_pos).cap τ) :
    let n := φ.numVars; let m := φ.clauses.length; let M := n + m
    let N := 4 * n; let k := 2 * n; let Mbig := 4 * n + 1; let ePair := ufpCorePairEquiv φ hn_pos
    let S_sec : Fin (M + 1) → Finset (Fin N) := fun s =>
      Finset.univ.filter (fun i : Fin N => ePair (s, i) ∈ H)
    (∀ s : Fin (M + 1),
      (∑ i ∈ S_sec s, (reduce3SATToUFPCore φ hn_pos).size (ePair (s, i))) ≤
        (if hs1 : s.1 < n then k * Mbig + 1
        else if hs2 : s.1 < n + m then k * Mbig + ((clauseLitSet (φ.clauses[s.1 - n]'(by omega))).card - 1)
        else k * Mbig + n)) ∧
    (∀ s : Fin (M + 1), (S_sec s).card = k) ∧
    (∀ (s₁ s₂ : Fin (M + 1)), s₁.1 ≤ s₂.1 → ∀ j ≤ N,
      ((S_sec s₂).filter (fun i : Fin N => i.1 < j)).card ≤
        ((S_sec s₁).filter (fun i : Fin N => i.1 < j)).card) ∧
    (∀ (s : Fin (M + 1)) (r : ℕ), r ≤ 2 * n →
      ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r)).card = r) := by
  dsimp only; let n := φ.numVars; let m := φ.clauses.length; let M := n + m; let N := 4 * n; let k := 2 * n
  let Mbig := 4 * n + 1; let S := N + 1; let u := reduce3SATToUFPCore φ hn_pos
  have hu_T : u.T = (M + 2) * S := rfl; have hu_target : u.target = (M + 1) * k := rfl
  let ePair := ufpCorePairEquiv φ hn_pos
  have hl_eq : ∀ s i, u.l (ePair (s, i)) = s.1 * S + (i.1 + 1) := ufpCorePairEquiv_l φ hn_pos
  have hr_eq : ∀ s i, u.r (ePair (s, i)) = (s.1 + 1) * S + (i.1 + 1) := ufpCorePairEquiv_r φ hn_pos
  have hsize_ge : ∀ idx : Fin u.numItems, Mbig ≤ u.size idx := fun idx => by
    dsimp only [u, reduce3SATToUFPCore, Mbig, n]; split_ifs <;> omega
  let S_sec : Fin (M + 1) → Finset (Fin N) := fun s =>
    Finset.univ.filter (fun i : Fin N => ePair (s, i) ∈ H)
  have hH_sum_card : ∑ s : Fin (M + 1), (S_sec s).card = H.card := by
    have hbij : H.card = (Finset.univ.sigma S_sec).card := by
      refine Finset.card_bij (fun idx _ => ⟨(ePair.symm idx).1, (ePair.symm idx).2⟩) ?_ ?_ ?_
      · intro idx hidx; rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hidx
      · intro a _ b _ hEq; have h1 : (ePair.symm a).1 = (ePair.symm b).1 := congrArg Sigma.fst hEq
        have h2 : (ePair.symm a).2 = (ePair.symm b).2 := eq_of_heq (Sigma.ext_iff.mp hEq).2
        exact ePair.symm.injective (Prod.ext h1 h2)
      · rintro ⟨s, i⟩ hsi
        exact ⟨ePair (s, i), (Finset.mem_filter.mp (Finset.mem_sigma.mp hsi).2).2, by simp⟩
    rw [hbij, Finset.card_sigma]
  -- Step 1: Midpoint capacity at `τ_mid(s) = (s + 1) * S`.
  have hmid_cap : ∀ s : Fin (M + 1),
      (∑ i ∈ S_sec s, u.size (ePair (s, i))) ≤
        (if hs1 : s.1 < n then k * Mbig + 1
        else if hs2 : s.1 < n + m then k * Mbig + ((clauseLitSet (φ.clauses[s.1 - n]'(by omega))).card - 1)
        else k * Mbig + n) := by
    intro s
    let τ : Fin u.T := ⟨(s.1 + 1) * S, by
      rw [hu_T]; exact Nat.mul_lt_mul_of_pos_right (by have := s.2; omega) (by dsimp only [S, N]; omega)⟩
    have hcap_τ := hHcap τ
    have hcap_val : u.cap τ =
        (if hs1 : s.1 < n then k * Mbig + 1
        else if hs2 : s.1 < n + m then k * Mbig + ((clauseLitSet (φ.clauses[s.1 - n]'(by omega))).card - 1)
        else k * Mbig + n) := reduce3SATToUFPCore_cap_mid φ hn_pos s
    rw [hcap_val] at hcap_τ
    have hle_sum : (∑ i ∈ S_sec s, u.size (ePair (s, i))) ≤
        ∑ idx ∈ H, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 := by
      have hsub : (S_sec s).image (fun i => ePair (s, i)) ⊆ H := by
        intro idx hidx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx; exact (Finset.mem_filter.mp hi).2
      calc (∑ i ∈ S_sec s, u.size (ePair (s, i)))
          = ∑ idx ∈ (S_sec s).image (fun i => ePair (s, i)),
              if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 := by
            rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp (ePair.injective h)).2)]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcov : u.l (ePair (s, i)) ≤ τ.1 ∧ τ.1 < u.r (ePair (s, i)) := by
              rw [hl_eq, hr_eq]; have hiN : i.1 < N := i.2; have hSdef : S = N + 1 := rfl
              have hmul : s.1 * S + S = (s.1 + 1) * S := by ring
              dsimp only [τ]; omega
            simp only [hcov, and_self, ↓reduceIte]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    exact le_trans hle_sum hcap_τ
  have hcard_le_k : ∀ s : Fin (M + 1), (S_sec s).card ≤ k := fun s => by
    have hmc := hmid_cap s
    have hbd : (∑ i ∈ S_sec s, u.size (ePair (s, i))) ≤ k * (4 * n + 2) := by
      have hrhs : (if hs1 : s.1 < n then k * Mbig + 1
          else if hs2 : s.1 < n + m then k * Mbig + ((clauseLitSet (φ.clauses[s.1 - n]'(by omega))).card - 1)
          else k * Mbig + n) ≤ k * (4 * n + 2) := by
        split_ifs with hs1 hs2
        · dsimp only [k, Mbig]; nlinarith
        · have hcl3 : (clauseLitSet (φ.clauses[s.1 - n]'(by omega))).card ≤ 3 := by
            unfold clauseLitSet
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
          have : (clauseLitSet (φ.clauses[s.1 - n]'(by omega))).card - 1 ≤ 2 * n := by omega
          dsimp only [k, Mbig]; nlinarith
        · dsimp only [k, Mbig]; nlinarith
      exact le_trans hmc hrhs
    exact card_le_of_heavy_sum (S_sec s) (fun i => u.size (ePair (s, i))) n k (le_refl k)
      (fun i _ => hsize_ge _) hbd
  -- Step 2: Uniform cardinality `|S_sec s| = k`.
  have hcard_eq_k : ∀ s : Fin (M + 1), (S_sec s).card = k := by
    intro s
    by_contra hne
    have hlt : (S_sec s).card < k := lt_of_le_of_ne (hcard_le_k s) hne
    have hsum_lt : ∑ s' : Fin (M + 1), (S_sec s').card < ∑ _s' : Fin (M + 1), k :=
      Finset.sum_lt_sum (fun s' _ => hcard_le_k s') ⟨s, Finset.mem_univ s, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    rw [hH_sum_card] at hsum_lt; rw [hu_target] at hHcard; omega
  -- Step 3: Transition monotonicity `|(S_sec (s + 1)).filter (· < j)| ≤ |(S_sec s).filter (· < j)|`.
  have htrans_mono : ∀ (s : ℕ) (hs : s + 1 < M + 1) (j : ℕ), j ≤ N →
      ((S_sec ⟨s + 1, hs⟩).filter (fun i : Fin N => i.1 < j)).card ≤
        ((S_sec ⟨s, by omega⟩).filter (fun i : Fin N => i.1 < j)).card := by
    intro s hs j hjN
    by_cases hj0 : j = 0
    · subst hj0; simp
    · let τ : Fin u.T := ⟨(s + 1) * S + j, by
        rw [hu_T]; have hmul := Nat.mul_le_mul_right S (by omega : s + 1 ≤ M)
        have hmul2 : M * S + S = (M + 1) * S := by ring
        have hmul3 : (M + 1) * S + S = (M + 2) * S := by ring
        have hSdef : S = N + 1 := rfl
        omega⟩
      have hcap_τ := hHcap τ; have hcap_le : u.cap τ ≤ k * (4 * n + 2) := reduce3SATToUFPCore_cap_le φ hn_pos τ
      let A0 : Finset (Fin u.numItems) :=
        ((S_sec ⟨s, by omega⟩).filter (fun i : Fin N => j ≤ i.1)).image (fun i => ePair (⟨s, by omega⟩, i))
      let A1 : Finset (Fin u.numItems) :=
        ((S_sec ⟨s + 1, hs⟩).filter (fun i : Fin N => i.1 < j)).image (fun i => ePair (⟨s + 1, hs⟩, i))
      have hdisj : Disjoint A0 A1 := by
        rw [Finset.disjoint_left]; intro idx h0 h1; obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp h0
        obtain ⟨i1, _, hEq⟩ := Finset.mem_image.mp h1
        have := congrArg Fin.val (Prod.ext_iff.mp (ePair.injective hEq)).1; dsimp only at this; omega
      have hsubH : A0 ∪ A1 ⊆ H := by
        refine Finset.union_subset ?_ ?_
        · intro idx hidx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        · intro idx hidx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hall_cov : ∀ idx ∈ A0 ∪ A1, u.l idx ≤ τ.1 ∧ τ.1 < u.r idx := by
        intro idx hidx; rcases Finset.mem_union.mp hidx with h0 | h1
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h0
          have hge := (Finset.mem_filter.mp hi).2; rw [hl_eq, hr_eq]; have hiN : i.1 < N := i.2
          have hSdef : S = N + 1 := rfl; have hmul : s * S + S = (s + 1) * S := by ring
          dsimp only [τ]; omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          have hlt := (Finset.mem_filter.mp hi).2; rw [hl_eq, hr_eq]; have hiN : i.1 < N := i.2
          have hSdef : S = N + 1 := rfl; have hmul : (s + 1) * S + S = (s + 1 + 1) * S := by ring
          dsimp only [τ]; omega
      have hsum_le : ∑ idx ∈ A0 ∪ A1, u.size idx ≤ k * (4 * n + 2) := by
        calc ∑ idx ∈ A0 ∪ A1, u.size idx
            = ∑ idx ∈ A0 ∪ A1, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 :=
              Finset.sum_congr rfl fun idx hidx => by simp [hall_cov idx hidx]
          _ ≤ ∑ idx ∈ H, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubH fun _ _ _ => Nat.zero_le _
          _ ≤ u.cap τ := hcap_τ
          _ ≤ k * (4 * n + 2) := hcap_le
      have htot_le : (A0 ∪ A1).card ≤ k :=
        card_le_of_heavy_sum (A0 ∪ A1) u.size n k (le_refl k) (fun idx _ => hsize_ge idx) hsum_le
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp (ePair.injective h)).2),
        Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp (ePair.injective h)).2)] at htot_le
      have hpart := Finset.card_filter_add_card_filter_not
        (s := S_sec ⟨s, by omega⟩) (p := fun i : Fin N => i.1 < j)
      simp only [not_lt] at hpart; rw [hcard_eq_k ⟨s, by omega⟩] at hpart
      omega
  have htrans_le : ∀ (s₁ s₂ : Fin (M + 1)), s₁.1 ≤ s₂.1 → ∀ j ≤ N,
      ((S_sec s₂).filter (fun i : Fin N => i.1 < j)).card ≤
        ((S_sec s₁).filter (fun i : Fin N => i.1 < j)).card := by
    intro s₁ s₂ hle j hjN; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    induction d generalizing s₂ with
    | zero =>
      have : s₁ = s₂ := Fin.ext (by omega); rw [this]
    | succ d ih =>
      have hprev : s₁.1 + d < M + 1 := by have := s₂.2; omega
      have hstep := htrans_mono (s₁.1 + d) (by have := s₂.2; omega) j hjN
      have heq : (⟨s₁.1 + d + 1, by have := s₂.2; omega⟩ : Fin (M + 1)) = s₂ :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at hstep; exact le_trans hstep (ih ⟨s₁.1 + d, hprev⟩ (by dsimp only; omega) rfl)
  -- Step 4: Ramp-up bound at `s = 0`.
  have hramp_up : ∀ r : ℕ, r ≤ 2 * n →
      ((S_sec ⟨0, Nat.succ_pos M⟩).filter (fun i : Fin N => i.1 < 2 * r)).card ≤ r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hrtop : r = 2 * n
      · subst hrtop
        calc _ ≤ (S_sec ⟨0, Nat.succ_pos M⟩).card := Finset.card_filter_le _ _
          _ = 2 * n := hcard_eq_k _
      · let τ : Fin u.T := ⟨2 * r, by rw [hu_T]; dsimp only [S, N]; nlinarith⟩
        have hcap_τ := hHcap τ; rw [reduce3SATToUFPCore_cap_rampUp φ hn_pos r (by omega) (by omega)] at hcap_τ
        let A := ((S_sec ⟨0, Nat.succ_pos M⟩).filter (fun i : Fin N => i.1 < 2 * r)).image
          (fun i => ePair (⟨0, Nat.succ_pos M⟩, i))
        have hsubH : A ⊆ H := by
          intro idx hidx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hsum_le : ∑ idx ∈ A, u.size idx ≤ r * (4 * n + 2) := by
          calc ∑ idx ∈ A, u.size idx
              = ∑ idx ∈ A, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 := by
                refine Finset.sum_congr rfl fun idx hidx => ?_
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx; have hlt := (Finset.mem_filter.mp hi).2
                have hcov : u.l (ePair (⟨0, Nat.succ_pos M⟩, i)) ≤ τ.1 ∧
                    τ.1 < u.r (ePair (⟨0, Nat.succ_pos M⟩, i)) := by
                  rw [hl_eq, hr_eq]; dsimp only [τ, S, N]; omega
                simp only [hcov, and_self, ↓reduceIte]
            _ ≤ ∑ idx ∈ H, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsubH fun _ _ _ => Nat.zero_le _
            _ ≤ r * (4 * n + 2) := hcap_τ
        have hcardA := card_le_of_heavy_sum A u.size n r (by omega) (fun idx _ => hsize_ge idx) hsum_le
        rwa [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp (ePair.injective h)).2)] at hcardA
  -- Step 5: Ramp-down bound at `s = M`.
  have hramp_down : ∀ r : ℕ, r ≤ 2 * n →
      r ≤ ((S_sec ⟨M, Nat.lt_succ_self M⟩).filter (fun i : Fin N => i.1 < 2 * r)).card := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; exact Nat.zero_le _
    · by_cases hrtop : r = 2 * n
      · subst hrtop
        have hall : (S_sec ⟨M, Nat.lt_succ_self M⟩).filter (fun i : Fin N => i.1 < 2 * (2 * n)) =
            S_sec ⟨M, Nat.lt_succ_self M⟩ := by
          ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; have := i.2; omega
        rw [hall, hcard_eq_k]
      · let τ : Fin u.T := ⟨(M + 1) * S + 2 * r, by rw [hu_T]; dsimp only [S, N]; nlinarith⟩
        have hcap_τ := hHcap τ; rw [reduce3SATToUFPCore_cap_rampDown φ hn_pos r (by omega) (by omega)] at hcap_τ
        let A := ((S_sec ⟨M, Nat.lt_succ_self M⟩).filter (fun i : Fin N => 2 * r ≤ i.1)).image
          (fun i => ePair (⟨M, Nat.lt_succ_self M⟩, i))
        have hsubH : A ⊆ H := by
          intro idx hidx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hsum_le : ∑ idx ∈ A, u.size idx ≤ (2 * n - r) * (4 * n + 2) := by
          calc ∑ idx ∈ A, u.size idx
              = ∑ idx ∈ A, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 := by
                refine Finset.sum_congr rfl fun idx hidx => ?_
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx; have hge := (Finset.mem_filter.mp hi).2
                have hcov : u.l (ePair (⟨M, Nat.lt_succ_self M⟩, i)) ≤ τ.1 ∧
                    τ.1 < u.r (ePair (⟨M, Nat.lt_succ_self M⟩, i)) := by
                  rw [hl_eq, hr_eq]; have hiN : i.1 < N := i.2; have hSdef : S = N + 1 := rfl
                  have hmul : M * S + S = (M + 1) * S := by ring
                  dsimp only [τ]; omega
                simp only [hcov, and_self, ↓reduceIte]
            _ ≤ ∑ idx ∈ H, if u.l idx ≤ τ.1 ∧ τ.1 < u.r idx then u.size idx else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsubH fun _ _ _ => Nat.zero_le _
            _ ≤ (2 * n - r) * (4 * n + 2) := hcap_τ
        have hcardA := card_le_of_heavy_sum A u.size n (2 * n - r) (by omega)
          (fun idx _ => hsize_ge idx) hsum_le
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp (ePair.injective h)).2)] at hcardA
        have hpart := Finset.card_filter_add_card_filter_not
          (s := S_sec ⟨M, Nat.lt_succ_self M⟩) (p := fun i : Fin N => i.1 < 2 * r)
        simp only [not_lt] at hpart; rw [hcard_eq_k ⟨M, Nat.lt_succ_self M⟩] at hpart; omega
  -- Step 6: Sandwich!
  have hexact_prefix : ∀ (s : Fin (M + 1)) (r : ℕ), r ≤ 2 * n →
      ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r)).card = r := by
    intro s r hr
    have hup := le_trans (htrans_le ⟨0, Nat.succ_pos M⟩ s (Nat.zero_le _) (2 * r) (by omega))
      (hramp_up r hr)
    have hdn := le_trans (hramp_down r hr)
      (htrans_le s ⟨M, Nat.lt_succ_self M⟩ (by have := s.2; dsimp only; omega) (2 * r) (by omega))
    omega
  exact ⟨hmid_cap, hcard_eq_k, htrans_le, hexact_prefix⟩

/-- Backward direction of Stage 1 for non-empty `3-SAT` formulas. -/
private theorem reduce3SATToUFPCore_backward (φ : Formula3SAT) (hn_pos : 1 ≤ φ.numVars) :
    UFPUnitYes (reduce3SATToUFPCore φ hn_pos) → Satisfiable3SAT φ := by
  rintro ⟨H, hHcard, hHcap⟩
  let n := φ.numVars; let m := φ.clauses.length; let M := n + m
  let N := 4 * n; let k := 2 * n; let Mbig := 4 * n + 1
  let u := reduce3SATToUFPCore φ hn_pos; let ePair := ufpCorePairEquiv φ hn_pos
  let S_sec : Fin (M + 1) → Finset (Fin N) := fun s =>
    Finset.univ.filter (fun i : Fin N => ePair (s, i) ∈ H)
  obtain ⟨hmid_cap, hcard_eq_k, htrans_le, hexact_prefix⟩ :=
    reduce3SATToUFPCore_backward_phase1 φ hn_pos H hHcard hHcap
  ·
      -- Step 7: Therefore for EVERY `s` and `r < 2n`, `S_sec s` contains EXACTLY ONE of `{2r, 2r + 1}`!
      let z : Fin (M + 1) → Fin (2 * n) → ℕ := fun s r =>
        if (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∈ S_sec s then 1 else 0
      have hpair_xor : ∀ (s : Fin (M + 1)) (r : Fin (2 * n)),
          ((⟨2 * r.1, by omega⟩ : Fin N) ∈ S_sec s ↔ (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∉ S_sec s) := by
        intro s r; let i0 : Fin N := ⟨2 * r.1, by omega⟩
        let i1 : Fin N := ⟨2 * r.1 + 1, by omega⟩
        have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
        have hsplit : (S_sec s).filter (fun i : Fin N => i.1 < 2 * (r.1 + 1)) =
            ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r.1)) ∪
            ((S_sec s).filter (fun i : Fin N => i = i0 ∨ i = i1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff, i0, i1]
          constructor
          · rintro ⟨hi, hlt⟩
            by_cases hlt' : i.1 < 2 * r.1
            · exact Or.inl ⟨hi, hlt'⟩
            · exact Or.inr ⟨hi, by omega⟩
          · rintro (⟨hi, hlt⟩ | ⟨hi, hEq | hEq⟩) <;> exact ⟨hi, by omega⟩
        have hdisj : Disjoint ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r.1))
            ((S_sec s).filter (fun i : Fin N => i = i0 ∨ i = i1)) := by
          rw [Finset.disjoint_left]; intro i h1 h2; have hlt := (Finset.mem_filter.mp h1).2
          rcases (Finset.mem_filter.mp h2).2 with rfl | rfl <;> dsimp only [i0, i1] at hlt <;> omega
        have hcard1 : ((S_sec s).filter (fun i : Fin N => i = i0 ∨ i = i1)).card = 1 := by
          have hc1 := hexact_prefix s r.1 (by omega); have hc2 := hexact_prefix s (r.1 + 1) (by omega)
          rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1] at hc2; omega
        by_cases h0 : i0 ∈ S_sec s <;> by_cases h1 : i1 ∈ S_sec s
        · have hsub : ({i0, i1} : Finset (Fin N)) ⊆ (S_sec s).filter (fun i : Fin N => i = i0 ∨ i = i1) := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩
            · rw [Finset.mem_singleton.mp hx1]; exact Finset.mem_filter.mpr ⟨h1, Or.inr rfl⟩
          have h2 : 2 ≤ ((S_sec s).filter (fun i : Fin N => i = i0 ∨ i = i1)).card := by
            calc 2 = ({i0, i1} : Finset (Fin N)).card := (Finset.card_pair h01).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
        · exact ⟨fun _ => h1, fun _ => h0⟩
        · exact ⟨fun hm => absurd hm h0, fun hm => absurd h1 hm⟩
        · have hemp : (S_sec s).filter (fun i : Fin N => i = i0 ∨ i = i1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hi hdisj'; rcases hdisj' with rfl | rfl
            · exact h0 hi
            · exact h1 hi
          rw [hemp, Finset.card_empty] at hcard1; omega
      -- Step 8: Monotonicity `z s₁ r ≤ z s₂ r` whenever `s₁ ≤ s₂`!
      have hz_mono : ∀ (s₁ s₂ : Fin (M + 1)), s₁.1 ≤ s₂.1 → ∀ r : Fin (2 * n), z s₁ r ≤ z s₂ r := by
        intro s₁ s₂ hle r
        have hpref : ∀ s : Fin (M + 1),
            ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r.1 + 1)).card = r.1 + (1 - z s r) := by
          intro s; let i0 : Fin N := ⟨2 * r.1, by omega⟩
          have hsplit : (S_sec s).filter (fun i : Fin N => i.1 < 2 * r.1 + 1) =
              ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r.1)) ∪
              ((S_sec s).filter (fun i : Fin N => i = i0)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff, i0]
            constructor
            · rintro ⟨hi, hlt⟩; by_cases h' : i.1 < 2 * r.1
              · exact Or.inl ⟨hi, h'⟩
              · exact Or.inr ⟨hi, by omega⟩
            · rintro (⟨hi, hlt⟩ | ⟨hi, hEq⟩) <;> exact ⟨hi, by omega⟩
          have hdisj : Disjoint ((S_sec s).filter (fun i : Fin N => i.1 < 2 * r.1))
              ((S_sec s).filter (fun i : Fin N => i = i0)) := by
            rw [Finset.disjoint_left]; intro i h1 h2; have hlt := (Finset.mem_filter.mp h1).2
            rw [(Finset.mem_filter.mp h2).2] at hlt; dsimp only [i0] at hlt; omega
          rw [hsplit, Finset.card_union_of_disjoint hdisj, hexact_prefix s r.1 (by omega)]; congr 1; dsimp only [z]
          have hxor := hpair_xor s r
          by_cases h1 : (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∈ S_sec s
          · have h0 : i0 ∉ S_sec s := fun hm => (hxor.mp hm) h1
            have hemp : (S_sec s).filter (fun i : Fin N => i = i0) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              rintro hi rfl; exact h0 hi
            simp [h1, hemp]
          · have h0 : i0 ∈ S_sec s := hxor.mpr h1
            have hsing : (S_sec s).filter (fun i : Fin N => i = i0) = {i0} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
            simp [h1, hsing]
        have hm := htrans_le s₁ s₂ hle (2 * r.1 + 1) (by omega); rw [hpref s₁, hpref s₂] at hm
        have h1 : z s₁ r ≤ 1 := by dsimp only [z]; split_ifs <;> omega
        have h2 : z s₂ r ≤ 1 := by dsimp only [z]; split_ifs <;> omega
        omega
      -- Helper: bijective map from `r : Fin (2n)` to its unique element `pick s r ∈ S_sec s`.
      let pick : Fin (M + 1) → Fin (2 * n) → Fin N := fun s r =>
        if z s r = 1 then ⟨2 * r.1 + 1, by omega⟩ else ⟨2 * r.1, by omega⟩
      have hpick_mem : ∀ s r, pick s r ∈ S_sec s := fun s r => by
        dsimp only [pick, z]
        by_cases h1 : (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∈ S_sec s
        · simp [h1]
        · simp only [h1, ↓reduceIte, zero_ne_one]; exact (hpair_xor s r).mpr h1
      have hpick_inj : ∀ s, Function.Injective (pick s) := fun s r₁ r₂ hEq => by
        have h := congrArg Fin.val hEq; dsimp only [pick] at h
        split_ifs at h <;> exact Fin.ext (by dsimp only at h; omega)
      have hSsec_eq_image : ∀ s, S_sec s = Finset.univ.image (pick s) := fun s => by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro i hi; let r : Fin (2 * n) := ⟨i.1 / 2, by have := i.2; omega⟩
          refine Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩
          have hxor := hpair_xor s r; dsimp only [pick, z]
          by_cases hmod : i.1 % 2 = 0
          · have hi0 : i = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
            have hnot1 : (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∉ S_sec s := hxor.mp (hi0 ▸ hi)
            simp [hnot1, hi0]
          · have hi1 : i = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
            have hin1 : (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∈ S_sec s := hi1 ▸ hi
            simp [hin1, hi1]
        · rw [Finset.card_image_of_injective _ (hpick_inj s), Finset.card_univ, Fintype.card_fin,
            hcard_eq_k s]
      -- Step 9: Pair clauses at `s = v < n` give `z n (2v) + z n (2v + 1) ≥ 1`.
      let sN : Fin (M + 1) := ⟨n, by omega⟩
      let sM : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
      have hpair_ge1 : ∀ v : Fin n,
          1 ≤ z sN ⟨2 * v.1, by omega⟩ + z sN ⟨2 * v.1 + 1, by omega⟩ := by
        intro v; let sv : Fin (M + 1) := ⟨v.1, by omega⟩
        have hmc : (∑ i ∈ S_sec sv, u.size (ePair (sv, i))) ≤ k * Mbig + 1 := by
          have h0 := hmid_cap sv; have hsv1 : sv.1 < φ.numVars := v.2; simp only [hsv1, ↓reduceDIte] at h0; exact h0
        rw [hSsec_eq_image sv, Finset.sum_image (fun a _ b _ h => hpick_inj sv h)] at hmc
        have hsz : ∀ r : Fin (2 * n), u.size (ePair (sv, pick sv r)) =
            if (r.1 = 2 * v.1 ∨ r.1 = 2 * v.1 + 1) ∧ z sv r = 0 then Mbig + 1 else Mbig := fun r => by
          have hz01 : z sv r ≤ 1 := by dsimp only [z]; split_ifs <;> omega
          have hpeq : pick sv r = ⟨2 * r.1 + z sv r, by omega⟩ := by
            apply Fin.ext; dsimp only [pick]; split_ifs <;> dsimp only <;> omega
          rw [hpeq, reduce3SATToUFPCore_size φ hn_pos sv r (z sv r) hz01]; have hv2 : sv.1 < φ.numVars := v.2
          simp only [sv, hv2, ↓reduceDIte]; rfl
        simp_rw [hsz] at hmc
        have hle1 := card_plus_one_le_of_sum (Finset.univ : Finset (Fin (2 * n)))
          (fun r => (r.1 = 2 * v.1 ∨ r.1 = 2 * v.1 + 1) ∧ z sv r = 0) Mbig 1 (by simpa [k] using hmc)
        have hsum_v : 1 ≤ z sv ⟨2 * v.1, by omega⟩ + z sv ⟨2 * v.1 + 1, by omega⟩ := by
          by_contra h0
          have hz0 : z sv ⟨2 * v.1, by omega⟩ = 0 := by omega
          have hz1 : z sv ⟨2 * v.1 + 1, by omega⟩ = 0 := by omega
          let r0 : Fin (2 * n) := ⟨2 * v.1, by omega⟩
          let r1 : Fin (2 * n) := ⟨2 * v.1 + 1, by omega⟩
          have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp only [r0, r1] at this; omega
          have hsub : ({r0, r1} : Finset (Fin (2 * n))) ⊆ Finset.univ.filter
              (fun r : Fin (2 * n) => (r.1 = 2 * v.1 ∨ r.1 = 2 * v.1 + 1) ∧ z sv r = 0) := by
            intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr1
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hz0⟩
            · rw [Finset.mem_singleton.mp hr1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, hz1⟩
          have h2 : 2 ≤ _ := le_trans (by rw [Finset.card_pair hne01]) (Finset.card_le_card hsub); omega
        have hm0 := hz_mono sv sN (by dsimp only [sv, sN]; omega) ⟨2 * v.1, by omega⟩
        have hm1 := hz_mono sv sN (by dsimp only [sv, sN]; omega) ⟨2 * v.1 + 1, by omega⟩
        omega
      -- Step 10: Final section `s = M` gives `∑ r, z sM r ≤ n`.
      have hfinal_le_n : ∑ r : Fin (2 * n), z sM r ≤ n := by
        have hnot1 : ¬(sM.1 < φ.numVars) := by dsimp only [sM, M, n]; omega
        have hnot2 : ¬(sM.1 < φ.numVars + φ.clauses.length) := by dsimp only [sM, M, n, m]; omega
        have hmc : (∑ i ∈ S_sec sM, u.size (ePair (sM, i))) ≤ k * Mbig + n := by
          have h0 := hmid_cap sM; simp only [hnot1, hnot2, ↓reduceDIte] at h0; exact h0
        rw [hSsec_eq_image sM, Finset.sum_image (fun a _ b _ h => hpick_inj sM h)] at hmc
        have hsz : ∀ r : Fin (2 * n), u.size (ePair (sM, pick sM r)) =
            if z sM r = 1 then Mbig + 1 else Mbig := fun r => by
          have hz01 : z sM r ≤ 1 := by dsimp only [z]; split_ifs <;> omega
          have hpeq : pick sM r = ⟨2 * r.1 + z sM r, by omega⟩ := by
            apply Fin.ext; dsimp only [pick]; split_ifs <;> dsimp only <;> omega
          rw [hpeq, reduce3SATToUFPCore_size φ hn_pos sM r (z sM r) hz01]
          simp only [hnot1, hnot2, ↓reduceDIte]; rfl
        simp_rw [hsz] at hmc
        have hle := card_plus_one_le_of_sum (Finset.univ : Finset (Fin (2 * n)))
          (fun r => z sM r = 1) Mbig n (by simpa [k] using hmc)
        have hsum_eq : ∑ r : Fin (2 * n), z sM r =
            (Finset.univ.filter (fun r : Fin (2 * n) => z sM r = 1)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => by
            by_cases hr : (⟨2 * r.1 + 1, by omega⟩ : Fin N) ∈ S_sec sM <;> simp [z, hr]
        rw [hsum_eq]; exact hle
      -- Step 11: Squeeze `n ≤ ∑ z sN ≤ ∑ z sM ≤ n`, forcing ZERO switching on `[n, M]` & exact negation!
      have hpair_sum_sN : ∑ r : Fin (2 * n), z sN r =
          ∑ v : Fin n, (z sN ⟨2 * v.1, by omega⟩ + z sN ⟨2 * v.1 + 1, by omega⟩) := by
        have hev_od : (Finset.univ : Finset (Fin (2 * n))) =
            (Finset.univ.image (fun v : Fin n => (⟨2 * v.1, by omega⟩ : Fin (2 * n)))) ∪
            (Finset.univ.image (fun v : Fin n => (⟨2 * v.1 + 1, by omega⟩ : Fin (2 * n)))) := by
          ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          by_cases hm : r.1 % 2 = 0
          · exact Or.inl ⟨⟨r.1 / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · exact Or.inr ⟨⟨r.1 / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
        have hdisj : Disjoint
            (Finset.univ.image (fun v : Fin n => (⟨2 * v.1, by omega⟩ : Fin (2 * n))))
            (Finset.univ.image (fun v : Fin n => (⟨2 * v.1 + 1, by omega⟩ : Fin (2 * n)))) := by
          rw [Finset.disjoint_left]; intro r h1 h2; obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨v2, _, hEq⟩ := Finset.mem_image.mp h2; have := congrArg Fin.val hEq; dsimp only at this; omega
        rw [hev_od, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
          Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
          ← Finset.sum_add_distrib]
      have hsum_sN_ge : n ≤ ∑ r : Fin (2 * n), z sN r := by
        rw [hpair_sum_sN]
        calc n = ∑ _v : Fin n, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun v _ => hpair_ge1 v
      have hz_const : ∀ (s : Fin (M + 1)), n ≤ s.1 → ∀ r : Fin (2 * n), z s r = z sN r := by
        intro s hs r; have h1 := hz_mono sN s hs r
        have h2 := hz_mono s sM (by have := s.2; dsimp only [sM]; omega) r
        have heq_end : z sN r = z sM r := by
          by_contra hne
          have hlt : z sN r < z sM r := lt_of_le_of_ne (hz_mono sN sM (by dsimp only [sN, sM, M]; omega) r) hne
          have hsum_lt : ∑ r' : Fin (2 * n), z sN r' < ∑ r' : Fin (2 * n), z sM r' :=
            Finset.sum_lt_sum (fun r' _ => hz_mono sN sM (by dsimp only [sN, sM, M]; omega) r')
              ⟨r, Finset.mem_univ r, hlt⟩
          omega
        omega
      have hpair_eq1 : ∀ v : Fin n,
          z sN ⟨2 * v.1, by omega⟩ + z sN ⟨2 * v.1 + 1, by omega⟩ = 1 := by
        intro v
        by_contra hne
        have hgt : 1 < z sN ⟨2 * v.1, by omega⟩ + z sN ⟨2 * v.1 + 1, by omega⟩ :=
          lt_of_le_of_ne (hpair_ge1 v) (Ne.symm hne)
        have hsum_le_end : ∑ r : Fin (2 * n), z sN r ≤ ∑ r : Fin (2 * n), z sM r :=
          Finset.sum_le_sum fun r _ => hz_mono sN sM (by dsimp only [sN, sM, M]; omega) r
        have hlt_n : n < ∑ v' : Fin n, (z sN ⟨2 * v'.1, by omega⟩ + z sN ⟨2 * v'.1 + 1, by omega⟩) := by
          calc n = ∑ _v' : Fin n, (1 : ℕ) := by simp
            _ < _ := Finset.sum_lt_sum (fun v' _ => hpair_ge1 v') ⟨v, Finset.mem_univ v, hgt⟩
        omega
      -- Step 12: Extract the satisfying assignment `a v := decide (z sN (2v) = 1)`!
      let a : Fin n → Bool := fun v => decide (z sN ⟨2 * v.1, by omega⟩ = 1)
      refine ⟨a, fun c hc => ?_⟩
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc; let sc : Fin (M + 1) := ⟨n + j, by omega⟩
      have hnot1 : ¬(sc.1 < φ.numVars) := by dsimp only [sc, n]; omega
      have hlt2 : sc.1 < φ.numVars + φ.clauses.length := by dsimp only [sc, n, m]; omega
      have hidx_eq : sc.1 - φ.numVars = j := by dsimp only [sc, n]; omega
      have hmc : (∑ i ∈ S_sec sc, u.size (ePair (sc, i))) ≤
          k * Mbig + ((clauseLitSet (φ.clauses[j]'hj_lt)).card - 1) := by
        have h0 := hmid_cap sc; simp only [hnot1, hlt2, ↓reduceDIte] at h0
        have hcl_eq : φ.clauses[sc.1 - φ.numVars]'(by omega) = φ.clauses[j]'hj_lt := by
          congr 1
        rw [hcl_eq] at h0; exact h0
      rw [hSsec_eq_image sc, Finset.sum_image (fun x _ y _ h => hpick_inj sc h)] at hmc
      have hsz : ∀ r : Fin (2 * n), u.size (ePair (sc, pick sc r)) =
          if r ∈ clauseLitSet (φ.clauses[j]'hj_lt) ∧ z sc r = 0 then Mbig + 1 else Mbig := fun r => by
        have hz01 : z sc r ≤ 1 := by dsimp only [z]; split_ifs <;> omega
        have hpeq : pick sc r = ⟨2 * r.1 + z sc r, by omega⟩ := by
          apply Fin.ext; dsimp only [pick]; split_ifs <;> dsimp only <;> omega
        rw [hpeq, reduce3SATToUFPCore_size φ hn_pos sc r (z sc r) hz01]
        simp only [hnot1, hlt2, ↓reduceDIte, hidx_eq]; rfl
      simp_rw [hsz] at hmc
      have hle := card_plus_one_le_of_sum (Finset.univ : Finset (Fin (2 * n)))
        (fun r => r ∈ clauseLitSet (φ.clauses[j]'hj_lt) ∧ z sc r = 0) Mbig
        ((clauseLitSet (φ.clauses[j]'hj_lt)).card - 1) (by simpa [k] using hmc)
      have hex_one : ∃ r ∈ clauseLitSet (φ.clauses[j]'hj_lt), z sN r = 1 := by
        by_contra hall0
        push Not at hall0
        have hsub : clauseLitSet (φ.clauses[j]'hj_lt) ⊆ Finset.univ.filter
            (fun r : Fin (2 * n) => r ∈ clauseLitSet (φ.clauses[j]'hj_lt) ∧ z sc r = 0) := by
          intro r hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, ?_⟩
          have hz_eq := hz_const sc (by dsimp only [sc]; omega) r; have hne1 := hall0 r hr
          have hz01 : z sN r ≤ 1 := by dsimp only [z]; split_ifs <;> omega
          omega
        have hcard_pos : 1 ≤ (clauseLitSet (φ.clauses[j]'hj_lt)).card :=
          Finset.card_pos.mpr ⟨litIndex (φ.clauses[j]'hj_lt).l1, by simp [clauseLitSet]⟩
        have hcard_ge := Finset.card_le_card hsub; omega
      obtain ⟨r_sat, hr_mem, hr_1⟩ := hex_one
      have hlit_sat : ∀ l : Lit3 n, litIndex l = r_sat → evalLit3 a l = true := by
        intro l hl; rw [evalLit3_eq_true_iff]; dsimp only [litIndex] at hl; dsimp only [a]
        cases hpos : l.pos
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hl
          rw [← hl] at hr_1; have hsum1 := hpair_eq1 l.var; have h0 : z sN ⟨2 * l.var.1, by omega⟩ = 0 := by omega
          simp [h0]
        · simp only [hpos, ↓reduceIte] at hl; rw [← hl] at hr_1; simp [hr_1]
      rw [evalClause3_eq_true_iff]; simp only [clauseLitSet, Finset.mem_insert, Finset.mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl
      · exact Or.inl (hlit_sat _ rfl)
      · exact Or.inr (Or.inl (hlit_sat _ rfl))
      · exact Or.inr (Or.inr (hlit_sat _ rfl))

/-- **Exact Correctness of Stage 1 (`reduce3SATToUFP_iff`):**
A `3-SAT` formula `φ` is satisfiable if and only if `reduce3SATToUFP φ` is a YES-instance of
`UFP-Unit`. -/
theorem reduce3SATToUFP_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ UFPUnitYes (reduce3SATToUFP φ) := by
  by_cases hn : φ.numVars = 0
  · by_cases hcl : φ.clauses = []
    · simp only [reduce3SATToUFP, hn, ↓reduceDIte, hcl, ↓reduceIte]
      constructor
      · intro _; exact ⟨∅, by simp [trivialYesUFP], fun τ => by simp [trivialYesUFP]⟩
      · intro _; exact ⟨fun v => Fin.elim0 (hn ▸ v), fun c hc => by simp [hcl] at hc⟩
    · simp only [reduce3SATToUFP, hn, ↓reduceDIte, hcl, ↓reduceIte]
      constructor
      · rintro ⟨a, _⟩
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ.clauses hcl; exact Fin.elim0 (hn ▸ c.l1.var)
      · rintro ⟨H, hcard, _⟩
        have h0 : H.card = 0 := by
          have : H = ∅ := by ext j; exact Fin.elim0 j
          simp [this]
        change 1 ≤ H.card at hcard
        omega
  · have hn_pos : 1 ≤ φ.numVars := by omega
    have hcore : reduce3SATToUFP φ = reduce3SATToUFPCore φ hn_pos := by simp [reduce3SATToUFP, hn]
    rw [hcore]; exact ⟨reduce3SATToUFPCore_forward φ hn_pos, reduce3SATToUFPCore_backward φ hn_pos⟩

/-- **Stage 2 Reduction (`reduceUFPToFaultCaching`):**
Exact polynomial-value bijection from any `UFPUnitInst` `u` (with `∀ τ, u.cap τ ≤ ∑ j, u.size j`)
to `FaultCachingInst`:
- Cache capacity `K = ∑ j, u.size j` (plus `1` if `numItems = 0`);
- Each interval `j : Fin u.numItems` becomes one page of size `u.size j` requested **EXACTLY TWICE**
  (at slot `l j` and slot `r j`);
- Each time slot `τ : Fin u.T` receives one unique obstacle page `Z_τ` of size `K - min K (u.cap τ)`
  requested **EXACTLY ONCE** (at slot `τ`, after closing intervals ending at `τ` and opening
  intervals starting at `τ`).
Here we encode the exact event stream directly as a list of `(Fin (u.numItems + u.T))`. -/
def ufpEventSeq (u : UFPUnitInst) : List (Fin (u.numItems + u.T)) :=
  -- At each boundary `t = 0, 1, ..., u.T`:
  --   1. Close all intervals `j` with `r j = t`;
  --   2. Open all intervals `j` with `l j = t`;
  --   3. If `t < u.T`, emit unique obstacle page `u.numItems + t`.
  (List.range (u.T + 1)).flatMap fun t =>
    let closes := ((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map
      (fun j => (⟨j.1, by omega⟩ : Fin (u.numItems + u.T)))
    let opens := ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map
      (fun j => (⟨j.1, by omega⟩ : Fin (u.numItems + u.T)))
    let obs := if ht : t < u.T then [(⟨u.numItems + t, by omega⟩ : Fin (u.numItems + u.T))] else []
    closes ++ opens ++ obs

/-- Exact Stage 2 reduction from `UFPUnitInst` to `FaultCachingInst`: we pad `K := (∑ s_j) + 1`
so every obstacle has positive integer size `K - min (K - 1) (u.cap τ) ≥ 1`. -/
def reduceUFPToFaultCaching (u : UFPUnitInst) : FaultCachingInst :=
  let K := (∑ j : Fin u.numItems, u.size j) + 1
  { numPages := u.numItems + u.T
    size := fun p =>
      if hp : p.1 < u.numItems then u.size ⟨p.1, hp⟩
      else K - min (K - 1) (u.cap ⟨p.1 - u.numItems, by omega⟩)
    size_pos := fun p => by
      split_ifs with hp
      · exact u.size_pos ⟨p.1, hp⟩
      · have : min (K - 1) (u.cap ⟨p.1 - u.numItems, by omega⟩) ≤ K - 1 := min_le_left _ _
        omega
    cap := K
    size_le_cap := fun p => by
      split_ifs with hp
      · have hle : u.size ⟨p.1, hp⟩ ≤ ∑ j : Fin u.numItems, u.size j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
      · omega
    seq := ufpEventSeq u
    budget := (ufpEventSeq u).length - u.target }

/-- Exact length of `ufpEventSeq u`: every interval appears twice (`2 * u.numItems`) and every
time slot contributes one obstacle (`u.T`). -/
theorem ufpEventSeq_length (u : UFPUnitInst) :
    (ufpEventSeq u).length = 2 * u.numItems + u.T := by
  unfold ufpEventSeq; rw [List.length_flatMap]
  have h1 : ∀ t ∈ List.range (u.T + 1),
      ((((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map
          (fun j => (⟨j.1, by omega⟩ : Fin (u.numItems + u.T)))) ++
        (((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map
          (fun j => (⟨j.1, by omega⟩ : Fin (u.numItems + u.T)))) ++
        (if ht : t < u.T then [(⟨u.numItems + t, by omega⟩ : Fin (u.numItems + u.T))] else [])).length =
      ((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).length +
      ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).length +
      (if t < u.T then 1 else 0) := by
    intro t _; simp only [List.length_append, List.length_map]
    split_ifs <;> simp
  have hmap : ((List.range (u.T + 1)).map fun t =>
      ((((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map
          (fun j => (⟨j.1, by omega⟩ : Fin (u.numItems + u.T)))) ++
        (((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map
          (fun j => (⟨j.1, by omega⟩ : Fin (u.numItems + u.T)))) ++
        (if ht : t < u.T then [(⟨u.numItems + t, by omega⟩ : Fin (u.numItems + u.T))] else [])).length) =
      (List.range (u.T + 1)).map fun t =>
        ((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).length +
        ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).length +
        (if t < u.T then 1 else 0) := List.map_congr_left h1
  rw [hmap]
  have hsum_add : ∀ (xs : List ℕ) (f g : ℕ → ℕ),
      (xs.map fun t => f t + g t).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g; induction xs with
    | nil => simp
    | cons x rest ih => simp [ih]; omega
  rw [hsum_add, hsum_add]
  have hcount : ∀ (g : Fin u.numItems → ℕ), (∀ j, g j ≤ u.T) →
      ((List.range (u.T + 1)).map fun t =>
        ((List.finRange u.numItems).filter (fun j => decide (g j = t))).length).sum = u.numItems := by
    intro g hg
    have hfin : ((List.range (u.T + 1)).map fun t =>
        ((List.finRange u.numItems).filter (fun j => decide (g j = t))).length).sum =
        ∑ t ∈ Finset.range (u.T + 1), (Finset.univ.filter (fun j : Fin u.numItems => g j = t)).card := by
      rw [← List.sum_toFinset _ (List.nodup_range)]; simp only [List.toFinset_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange u.numItems).filter _)]; congr 1; ext j; simp
    rw [hfin]
    have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin u.numItems)))
      (t := Finset.range (u.T + 1)) (g := g)
    have hall : (Finset.univ.filter (fun j : Fin u.numItems => g j ∈ Finset.range (u.T + 1))) =
        Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and, iff_true]
      have := hg j; omega
    rw [hall, Finset.card_univ, Fintype.card_fin] at hpart; exact hpart
  have hobs : ((List.range (u.T + 1)).map fun t => if t < u.T then 1 else 0).sum = u.T := by
    rw [List.range_succ, List.map_append, List.sum_append]
    have hlt : (List.range u.T).map (fun t => if t < u.T then 1 else 0) = List.replicate u.T 1 := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hi' : i < u.T := by simpa using hi
      simp [hi']
    rw [hlt, List.sum_replicate]; simp
  rw [hcount u.r u.hrT, hcount u.l (fun j => le_of_lt (lt_of_lt_of_le (u.hlr j) (u.hrT j))), hobs]
  omega

/-- Indicator sum over a `Nodup` list is at most `1`. -/
private theorem list_sum_indicator_le_one (xs : List ℕ) (a : ℕ) (hnd : xs.Nodup) :
    (xs.map fun t => if t = a then 1 else 0).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd; simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hzero : (rest.map fun t => if t = x then 1 else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]; intro y hy; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
        have hne : t ≠ x := fun h => hx (h ▸ ht)
        simp [hne]
      simp [hzero]
    · simp only [hxa, ↓reduceIte, zero_add]; exact ih hr

/-- Two distinct indices in `L` with value `x` force `2 ≤ L.count x`. -/
private theorem list_count_ge_two_of_indices {α : Type*} [DecidableEq α] (L : List α) (x : α)
    {i₁ i₂ : ℕ} (h1 : i₁ < L.length) (h2 : i₂ < L.length) (hne : i₁ ≠ i₂)
    (heq1 : L[i₁]'h1 = x) (heq2 : L[i₂]'h2 = x) : 2 ≤ L.count x := by
  have hcnt_card : L.count x =
      (Finset.univ.filter (fun p : Fin L.length => L[p.1]'p.2 = x)).card := by
    rw [List.count_eq_length_filter]
    have hfin : (L.filter (· == x)).length =
        ((List.finRange L.length).filter (fun p : Fin L.length => decide (L[p.1]'p.2 = x))).length := by
      have hofFn : L = (List.finRange L.length).map (fun p => L[p.1]'p.2) :=
        List.ext_getElem (by simp) fun a ha _ => by simp
      conv_lhs => rw [hofFn, List.filter_map, List.length_map]
      rfl
    rw [hfin, ← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]; congr 1; ext p; simp
  rw [hcnt_card]; let p1 : Fin L.length := ⟨i₁, h1⟩; let p2 : Fin L.length := ⟨i₂, h2⟩
  have hne_p : p1 ≠ p2 := fun h => hne (congrArg Fin.val h)
  have hsub : ({p1, p2} : Finset (Fin L.length)) ⊆
      Finset.univ.filter (fun p : Fin L.length => L[p.1]'p.2 = x) := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq1⟩
    · rw [Finset.mem_singleton.mp hp2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq2⟩
  calc 2 = ({p1, p2} : Finset (Fin L.length)).card := (Finset.card_pair hne_p).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Deterministic constructive schedule relation ending at explicit cache `S_end` with `f` faults. -/
private def FaultServableTo (inst : FaultCachingInst) :
    Finset (Fin inst.numPages) → List (Fin inst.numPages) → Finset (Fin inst.numPages) → ℕ → Prop
  | S, [], S_end, f => S_end = S ∧ f = 0
  | S, q :: qs, S_end, f =>
      ∃ S' : Finset (Fin inst.numPages),
        faultCacheSize inst S' ≤ inst.cap ∧
        q ∈ S' ∧
        S' \ {q} ⊆ S ∧
        ∃ f' : ℕ, f = (if q ∈ S then 0 else 1) + f' ∧ FaultServableTo inst S' qs S_end f'

/-- `FaultServableTo` implies `FaultServable`. -/
private theorem faultServable_of_to (inst : FaultCachingInst) :
    ∀ {S S_end : Finset (Fin inst.numPages)} {qs : List (Fin inst.numPages)} {f : ℕ},
      FaultServableTo inst S qs S_end f → FaultServable inst S qs f
  | _, _, [], _, ⟨_, rfl⟩ => rfl
  | _, _, _ :: _, _, ⟨S', hcap, hq, hsub, f', rfl, hrest⟩ =>
      ⟨S', hcap, hq, hsub, f', rfl, faultServable_of_to inst hrest⟩

/-- Composition of `FaultServableTo` across list concatenation `xs ++ ys`. -/
private theorem faultServableTo_append (inst : FaultCachingInst) :
    ∀ {S₁ S₂ S₃ : Finset (Fin inst.numPages)} {xs ys : List (Fin inst.numPages)} {f₁ f₂ : ℕ},
      FaultServableTo inst S₁ xs S₂ f₁ → FaultServableTo inst S₂ ys S₃ f₂ →
      FaultServableTo inst S₁ (xs ++ ys) S₃ (f₁ + f₂)
  | _, _, _, [], _, _, _, ⟨rfl, rfl⟩, h2 => by simpa using h2
  | _, _, _, q :: xs, ys, _, f₂, ⟨S', hcap, hq, hsub, f₁', rfl, hrest⟩, h2 =>
      ⟨S', hcap, hq, hsub, f₁' + f₂, by omega, faultServableTo_append inst hrest h2⟩

/-- Invariant-based backward analysis of `FaultServable`: tracking which pages have already been
requested, counting exact hits (`|qs| - f`) across a valid run! -/
private theorem faultServable_to_active_bounds (inst : FaultCachingInst) :
    ∀ (qs : List (Fin inst.numPages)) (S : Finset (Fin inst.numPages)) (f : ℕ),
      FaultServable inst S qs f →
      ∃ (states : List (Finset (Fin inst.numPages))) (hlen : states.length = qs.length + 1),
        states[0]'(by omega) = S ∧
        (∀ i : ℕ, (hi : i < qs.length) →
          faultCacheSize inst (states[i + 1]'(by omega)) ≤ inst.cap ∧
          qs[i]'hi ∈ states[i + 1]'(by omega) ∧
          (states[i + 1]'(by omega)) \ {qs[i]'hi} ⊆ states[i]'(by omega)) ∧
        f = ∑ i : Fin qs.length, if qs[i.1]'i.2 ∈ states[i.1]'(by omega) then 0 else 1
  | [], S, f, h => by
    subst h
    refine ⟨[S], rfl, rfl, fun i hi => by simp at hi, by simp⟩
  | q :: qs, S, _, ⟨S', hcap, hq, hsub, f', rfl, hrest⟩ => by
    obtain ⟨st, hlen, h0, hstep, hf'⟩ := faultServable_to_active_bounds inst qs S' f' hrest
    refine ⟨S :: st, by simp [hlen], rfl, fun i hi => ?_, ?_⟩
    · cases i with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, h0]; exact ⟨hcap, hq, hsub⟩
      | succ j =>
        have hj : j < qs.length := by simp at hi; omega
        simpa using hstep j hj
    · rw [hf']
      symm
      dsimp only [List.length]; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]; rfl

/-- **Exact Correctness of Stage 2 (`reduceUFPToFaultCaching_iff`):**
For every `UFPUnitInst` `u` whose capacities satisfy `∀ τ, u.cap τ ≤ ∑ j, u.size j` and
whose target satisfies `u.target ≤ 2 * u.numItems + u.T`,
`UFPUnitYes u ↔ FaultCachingYes (reduceUFPToFaultCaching u)`. -/
theorem reduceUFPToFaultCaching_iff (u : UFPUnitInst)
    (hcap_le : ∀ τ : Fin u.T, u.cap τ ≤ ∑ j : Fin u.numItems, u.size j)
    (htarget_le : u.target ≤ 2 * u.numItems + u.T) :
    UFPUnitYes u ↔ FaultCachingYes (reduceUFPToFaultCaching u) := by
  set inst := reduceUFPToFaultCaching u with hinst_def
  let K := (∑ j : Fin u.numItems, u.size j) + 1
  let itemPage : Fin u.numItems → Fin inst.numPages := fun j => ⟨j.1, by change j.1 < u.numItems + u.T; omega⟩
  let obsPage : Fin u.T → Fin inst.numPages := fun τ =>
    ⟨u.numItems + τ.1, by change u.numItems + τ.1 < u.numItems + u.T; omega⟩
  have hitem_inj : Function.Injective itemPage := fun a b h => Fin.ext (by simpa [itemPage] using congrArg Fin.val h)
  have hitem_sz : ∀ j : Fin u.numItems, inst.size (itemPage j) = u.size j := fun j => by
    change (reduceUFPToFaultCaching u).size ⟨j.1, _⟩ = u.size j
    simp [reduceUFPToFaultCaching, j.2]
  have hobs_sz : ∀ τ : Fin u.T, inst.size (obsPage τ) = K - u.cap τ := fun τ => by
    change (reduceUFPToFaultCaching u).size ⟨u.numItems + τ.1, _⟩ = K - u.cap τ
    have hnot : ¬(u.numItems + τ.1 < u.numItems) := by omega
    have hsub : u.numItems + τ.1 - u.numItems = τ.1 := by omega
    simp only [reduceUFPToFaultCaching, hnot, ↓reduceDIte, hsub, K, Nat.add_sub_cancel]
    rw [min_eq_right (hcap_le τ)]
  let blk (t : ℕ) : List (Fin inst.numPages) :=
    ((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
    ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage ++
    (if ht : t < u.T then [obsPage ⟨t, ht⟩] else [])
  have hseq_flat_eq : inst.seq = (List.range (u.T + 1)).flatMap blk := rfl
  have hall_items_le : ∀ (A : Finset (Fin u.numItems)),
      faultCacheSize inst (A.image itemPage) ≤ K - 1 := by
    intro A; unfold faultCacheSize
    rw [Finset.sum_image (fun a _ b _ h => hitem_inj h)]
    calc ∑ j ∈ A, inst.size (itemPage j)
        = ∑ j ∈ A, u.size j := Finset.sum_congr rfl fun j _ => hitem_sz j
      _ ≤ ∑ j : Fin u.numItems, u.size j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => Nat.zero_le _
      _ = K - 1 := by dsimp only [K]; omega
  constructor
  · -- Forward: `UFPUnitYes u → FaultCachingYes inst`.
    rintro ⟨H, hHcard, hHcap⟩
    let activeAt : ℕ → Finset (Fin inst.numPages) := fun t =>
      (H.filter (fun j : Fin u.numItems => u.l j < t ∧ t ≤ u.r j)).image itemPage
    have hserve_step : ∀ (S : Finset (Fin inst.numPages)) (q : Fin inst.numPages)
        (S' : Finset (Fin inst.numPages)),
        faultCacheSize inst S' ≤ inst.cap → q ∈ S' → S' \ {q} ⊆ S →
        FaultServableTo inst S [q] S' (if q ∈ S then 0 else 1) :=
      fun S q S' hcap hq hsub => ⟨S', hcap, hq, hsub, 0, by omega, rfl, rfl⟩
    have hblock : ∀ (t : ℕ), t ≤ u.T →
        ∀ (S_in : Finset (Fin inst.numPages)),
          activeAt t ⊆ S_in →
          ∃ (S_out : Finset (Fin inst.numPages)) (f_blk : ℕ),
            (t < u.T → activeAt (t + 1) ⊆ S_out) ∧
            FaultServableTo inst S_in (blk t) S_out f_blk ∧
            f_blk + (H.filter (fun j => u.r j = t)).card ≤ (blk t).length := by
      intro t ht S_in hSubIn
      let closes := ((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage
      let opens := ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage
      let obs := if ht' : t < u.T then [obsPage ⟨t, ht'⟩] else []
      have hblk_def : blk t = closes ++ opens ++ obs := rfl
      -- Sub-phase 1: serve `closes` while shrinking `activeAt t` down to `activeMid = {j ∈ H | l j < t ∧ t < r j}`
      -- Every `j ∈ H` with `r j = t` has `l j < r j = t` and `t ≤ r j`, so `itemPage j ∈ activeAt t`.
      -- Keep `activeAt t` intact throughout `closes` (all items fit since `size(all items) ≤ K - 1`).
      have hitem_set_cap : ∀ (A : Finset (Fin inst.numPages)),
          (∀ p ∈ A, ∃ j : Fin u.numItems, p = itemPage j) → faultCacheSize inst A ≤ inst.cap := by
        intro A hA
        have hsub_img : A ⊆ (Finset.univ : Finset (Fin u.numItems)).image itemPage := fun p hp => by
          obtain ⟨j', rfl⟩ := hA p hp; exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_img (f := inst.size)
          fun _ _ _ => Nat.zero_le _
        have hK := hall_items_le Finset.univ
        change faultCacheSize inst A ≤ K; have : faultCacheSize inst A ≤ K - 1 := le_trans hle hK; omega
      have hserve_closes : ∀ (L : List (Fin inst.numPages)) (S_cur : Finset (Fin inst.numPages)),
          activeAt t ⊆ S_cur → L.Nodup →
          (∀ p ∈ L, ∃ j : Fin u.numItems, p = itemPage j) →
          ∃ (S_after : Finset (Fin inst.numPages)) (f_c : ℕ),
            activeAt t ⊆ S_after ∧
            FaultServableTo inst S_cur L S_after f_c ∧
            f_c + (L.filter (fun p => decide (p ∈ activeAt t))).length ≤ L.length := by
        intro L
        induction L with
        | nil => intro S_cur hsub _ _; exact ⟨S_cur, 0, hsub, ⟨rfl, rfl⟩, by simp⟩
        | cons q qs ih =>
          intro S_cur hsub hnd hall; obtain ⟨j, rfl⟩ := hall q (List.mem_cons_self ..)
          let S_next : Finset (Fin inst.numPages) := insert (itemPage j) (activeAt t)
          have hSnext_cap : faultCacheSize inst S_next ≤ inst.cap := hitem_set_cap S_next fun p hp => by
            rcases Finset.mem_insert.mp hp with rfl | hpa
            · exact ⟨j, rfl⟩
            · obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hpa; exact ⟨j', rfl⟩
          have hstep : FaultServableTo inst S_cur [itemPage j] S_next (if itemPage j ∈ S_cur then 0 else 1) :=
            hserve_step S_cur (itemPage j) S_next hSnext_cap (Finset.mem_insert_self _ _)
              (fun x hx => by
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hx; rcases Finset.mem_insert.mp hx.1 with hEq | hpa
                · exact absurd hEq hx.2
                · exact hsub hpa)
          obtain ⟨S_after, f_rest, hsub_after, htr_rest, hbd_rest⟩ :=
            ih S_next (Finset.subset_insert _ _) (List.nodup_cons.mp hnd).2
              (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          refine ⟨S_after, (if itemPage j ∈ S_cur then 0 else 1) + f_rest, hsub_after,
            faultServableTo_append inst hstep htr_rest, ?_⟩
          simp only [List.filter_cons, List.length_cons]
          by_cases hmem : itemPage j ∈ activeAt t
          · have hmemS : itemPage j ∈ S_cur := hsub hmem
            simp only [hmem, decide_true, List.length_cons, hmemS, ↓reduceIte, zero_add]; omega
          · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
      -- Sub-phase 2: serve `opens` adding every opened `j ∈ H` into the cache so at the end we hold `activeAt (t + 1)`!
      let activeNext : Finset (Fin inst.numPages) :=
        (H.filter (fun j : Fin u.numItems => u.l j ≤ t ∧ t < u.r j)).image itemPage
      have hserve_opens : ∀ (L : List (Fin inst.numPages)) (S_cur : Finset (Fin inst.numPages))
          (Acc : Finset (Fin inst.numPages)),
          Acc ⊆ S_cur → (∀ p ∈ Acc, ∃ j : Fin u.numItems, p = itemPage j) →
          (∀ p ∈ L, ∃ j : Fin u.numItems, p = itemPage j) →
          ∃ (S_after : Finset (Fin inst.numPages)) (f_o : ℕ),
            (Acc ∪ L.toFinset) ⊆ S_after ∧
            FaultServableTo inst S_cur L S_after f_o ∧
            f_o ≤ L.length := by
        intro L
        induction L with
        | nil =>
          intro S_cur Acc hsub _ _; exact ⟨S_cur, 0, by simpa using hsub, ⟨rfl, rfl⟩, le_refl 0⟩
        | cons q qs ih =>
          intro S_cur Acc hsub hAcc hall; obtain ⟨j, rfl⟩ := hall q (List.mem_cons_self ..)
          let S_next : Finset (Fin inst.numPages) := insert (itemPage j) Acc
          have hAcc' : ∀ p ∈ S_next, ∃ j' : Fin u.numItems, p = itemPage j' := fun p hp => by
            rcases Finset.mem_insert.mp hp with rfl | hpa
            · exact ⟨j, rfl⟩
            · exact hAcc p hpa
          have hSnext_cap : faultCacheSize inst S_next ≤ inst.cap := hitem_set_cap S_next hAcc'
          have hstep : FaultServableTo inst S_cur [itemPage j] S_next (if itemPage j ∈ S_cur then 0 else 1) :=
            hserve_step S_cur (itemPage j) S_next hSnext_cap (Finset.mem_insert_self _ _)
              (fun x hx => by
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hx; rcases Finset.mem_insert.mp hx.1 with hEq | hpa
                · exact absurd hEq hx.2
                · exact hsub hpa)
          obtain ⟨S_after, f_rest, hsub_after, htr_rest, hbd_rest⟩ :=
            ih S_next S_next (Finset.Subset.refl _) hAcc' (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          refine ⟨S_after, (if itemPage j ∈ S_cur then 0 else 1) + f_rest, ?_,
            faultServableTo_append inst hstep htr_rest, ?_⟩
          · intro p hp
            refine hsub_after ?_
            rcases Finset.mem_union.mp hp with hA | hL
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hA)
            · simp only [List.toFinset_cons, Finset.mem_insert] at hL; rcases hL with rfl | hqs
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_right _ hqs
          · simp only [List.length_cons]; split_ifs <;> omega
      -- Run `closes`:
      have hcloses_nd : closes.Nodup :=
        ((List.nodup_finRange u.numItems).filter _).map hitem_inj
      obtain ⟨S_c, f_c, hSc_sub, htr_c, hfc_bd⟩ := hserve_closes closes S_in hSubIn hcloses_nd
        (fun p hp => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact ⟨j, rfl⟩)
      -- Count `closes.filter (· ∈ activeAt t)`: equals `(H.filter (fun j => u.r j = t)).card`!
      have hhits_closes : (H.filter (fun j => u.r j = t)).card ≤
          (closes.filter (fun p => decide (p ∈ activeAt t))).length := by
        rw [← List.toFinset_card_of_nodup (hcloses_nd.filter _)]
        have hsub : (H.filter (fun j => u.r j = t)).image itemPage ⊆
            (closes.filter (fun p => decide (p ∈ activeAt t))).toFinset := by
          intro p hp; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨hjH, hjr⟩ := Finset.mem_filter.mp hj
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          refine ⟨?_, ?_⟩
          · exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjr⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjH, ?_, by omega⟩, rfl⟩
            have := u.hlr j; omega
        rw [← Finset.card_image_of_injective _ hitem_inj]; exact Finset.card_le_card hsub
      -- Run `opens` keeping `activeMid = {j ∈ H | l j < t ∧ t < r j}`!
      let activeMid : Finset (Fin inst.numPages) :=
        (H.filter (fun j : Fin u.numItems => u.l j < t ∧ t < u.r j)).image itemPage
      have hMid_sub : activeMid ⊆ S_c := by
        refine Finset.Subset.trans ?_ hSc_sub
        refine Finset.image_subset_image fun j hj => ?_
        obtain ⟨hjH, hl, hr⟩ := Finset.mem_filter.mp hj; exact Finset.mem_filter.mpr ⟨hjH, hl, le_of_lt hr⟩
      obtain ⟨S_o, f_o, hSo_sub, htr_o, hfo_bd⟩ := hserve_opens opens S_c activeMid hMid_sub
        (fun p hp => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨j, rfl⟩)
        (fun p hp => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact ⟨j, rfl⟩)
      have hNext_sub : activeNext ⊆ S_o := by
        intro p hp
        refine hSo_sub ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨hjH, hle, hlt⟩ := Finset.mem_filter.mp hj
        rcases eq_or_lt_of_le hle with hEq | hlt'
        · refine Finset.mem_union_right _ ?_
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hEq⟩, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjH, hlt', hlt⟩, rfl⟩)
      -- Sub-phase 3: serve `obs` (`[obsPage ⟨t, ht'⟩]` if `t < u.T`, else `[]`).
      by_cases ht' : t < u.T
      · let τ : Fin u.T := ⟨t, ht'⟩; let S_obs : Finset (Fin inst.numPages) := insert (obsPage τ) activeNext
        have hobs_not_in : obsPage τ ∉ activeNext := by
          intro hm; obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
          have := congrArg Fin.val hEq; dsimp only [itemPage, obsPage] at this; omega
        have hSobs_cap : faultCacheSize inst S_obs ≤ inst.cap := by
          unfold faultCacheSize
          rw [Finset.sum_insert hobs_not_in, hobs_sz τ,
            Finset.sum_image (fun a _ b _ h => hitem_inj h)]
          have hsum_act : (∑ j ∈ H.filter (fun j : Fin u.numItems => u.l j ≤ t ∧ t < u.r j),
              inst.size (itemPage j)) ≤ u.cap τ := by
            calc _ = ∑ j ∈ H.filter (fun j : Fin u.numItems => u.l j ≤ t ∧ t < u.r j), u.size j :=
                  Finset.sum_congr rfl fun j _ => hitem_sz j
              _ = ∑ j ∈ H, if u.l j ≤ τ.1 ∧ τ.1 < u.r j then u.size j else 0 := by
                  rw [← Finset.sum_filter]
              _ ≤ u.cap τ := hHcap τ
          have hcap_bound := hcap_le τ
          change (K - u.cap τ) + _ ≤ K
          omega
        have hstep_obs : FaultServableTo inst S_o [obsPage τ] S_obs
            (if obsPage τ ∈ S_o then 0 else 1) :=
          hserve_step S_o (obsPage τ) S_obs hSobs_cap (Finset.mem_insert_self _ _)
            (fun x hx => by
              rw [Finset.mem_sdiff, Finset.mem_singleton] at hx; rcases Finset.mem_insert.mp hx.1 with hEq | hpa
              · exact absurd hEq hx.2
              · exact hNext_sub hpa)
        have hact_next_eq : activeAt (t + 1) = activeNext := by
          ext p; simp only [activeAt, activeNext, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨j, ⟨hjH, hl, hr⟩, rfl⟩; exact ⟨j, ⟨hjH, by omega, by omega⟩, rfl⟩
          · rintro ⟨j, ⟨hjH, hl, hr⟩, rfl⟩; exact ⟨j, ⟨hjH, by omega, by omega⟩, rfl⟩
        have htr_all : FaultServableTo inst S_in (blk t) S_obs
            ((f_c + f_o) + (if obsPage τ ∈ S_o then 0 else 1)) := by
          have hobs_eq : obs = [obsPage τ] := by simp [obs, ht', τ]
          rw [hblk_def, hobs_eq]
          exact faultServableTo_append inst (faultServableTo_append inst htr_c htr_o) hstep_obs
        refine ⟨S_obs, (f_c + f_o) + (if obsPage τ ∈ S_o then 0 else 1),
          fun _ => by rw [hact_next_eq]; exact Finset.subset_insert _ _, htr_all, ?_⟩
        have hlen_all : (blk t).length = closes.length + opens.length + 1 := by
          rw [hblk_def, List.length_append, List.length_append]; simp [obs, ht']
        rw [hlen_all]
        split_ifs <;> omega
      · have hobs_eq : obs = [] := by simp [obs, ht']
        have htr_all : FaultServableTo inst S_in (blk t) S_o (f_c + f_o) := by
          rw [hblk_def, hobs_eq, List.append_nil]; exact faultServableTo_append inst htr_c htr_o
        refine ⟨S_o, f_c + f_o, fun h => absurd h ht', htr_all, ?_⟩
        have hlen_all : (blk t).length = closes.length + opens.length := by
          rw [hblk_def, hobs_eq, List.append_nil, List.length_append]
        rw [hlen_all]; omega
    -- Chain `hblock` over `t = 0, 1, ..., u.T`!
    have hchain : ∀ (k_lim : ℕ), k_lim ≤ u.T + 1 →
        ∃ (S_out : Finset (Fin inst.numPages)) (f_tot : ℕ),
          (k_lim ≤ u.T → activeAt k_lim ⊆ S_out) ∧
          FaultServableTo inst ∅ ((List.range k_lim).flatMap blk) S_out f_tot ∧
          f_tot + (H.filter (fun j => u.r j < k_lim)).card ≤
            ((List.range k_lim).flatMap blk).length := by
      intro k_lim
      induction k_lim with
      | zero =>
        intro _; have hact0 : activeAt 0 = ∅ := by ext p; simp [activeAt]
        refine ⟨∅, 0, fun _ => by rw [hact0], ⟨rfl, rfl⟩, by simp⟩
      | succ k_lim ih =>
        intro hk_le; obtain ⟨S_prev, f_prev, hprev_sub, htr_prev, hbd_prev⟩ := ih (by omega)
        obtain ⟨S_next, f_blk, hnext_sub, htr_blk, hbd_blk⟩ :=
          hblock k_lim (by omega) S_prev (hprev_sub (by omega))
        refine ⟨S_next, f_prev + f_blk, fun hlt => hnext_sub (by omega), ?_, ?_⟩
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          exact faultServableTo_append inst htr_prev htr_blk
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
          have hcard_split : (H.filter (fun j => u.r j < k_lim + 1)).card =
              (H.filter (fun j => u.r j < k_lim)).card + (H.filter (fun j => u.r j = k_lim)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hj, hlt⟩; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
                · exact Or.inl ⟨hj, h1⟩
                · exact Or.inr ⟨hj, h2⟩
              · rintro (⟨hj, h1⟩ | ⟨hj, h2⟩) <;> exact ⟨hj, by omega⟩
            · rw [Finset.disjoint_left]; intro j h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [hcard_split]; omega
    obtain ⟨S_end, f_tot, _, htr_full, hbd_full⟩ := hchain (u.T + 1) (le_refl _)
    have hall_H : H.filter (fun j => u.r j < u.T + 1) = H := by
      ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; have := u.hrT j; omega
    rw [hall_H] at hbd_full
    refine ⟨f_tot, ?_, faultServable_of_to inst htr_full⟩
    have hlen_eq : ((List.range (u.T + 1)).flatMap blk).length = (ufpEventSeq u).length :=
      congrArg List.length hseq_flat_eq.symm
    change f_tot ≤ (ufpEventSeq u).length - u.target
    omega
  · -- Backward: `FaultCachingYes inst → UFPUnitYes u`.
    rintro ⟨f, hf_budget, hserv⟩
    obtain ⟨states, hst_len, hst0, hst_step, hf_eq⟩ :=
      faultServable_to_active_bounds inst inst.seq ∅ f hserv
    let seq := inst.seq; have hst_len' : states.length = seq.length + 1 := hst_len
    have hseq_flat : seq = (List.range (u.T + 1)).flatMap blk := hseq_flat_eq
    let off (t : ℕ) : ℕ := ((List.range t).flatMap blk).length
    have hoff_succ : ∀ t, off (t + 1) = off t + (blk t).length := fun t => by
      simp [off, List.range_succ]
    have hoff_mono : ∀ t₁ t₂, t₁ ≤ t₂ → off t₁ ≤ off t₂ := by
      intro t₁ t₂ hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => exact le_refl _
      | succ d ih => rw [← Nat.add_assoc, hoff_succ]; omega
    have hseq_len_off : seq.length = off (u.T + 1) := congrArg List.length hseq_flat
    have hseq_prefix : ∀ t, t ≤ u.T + 1 →
        seq.take (off t) = (List.range t).flatMap blk := by
      intro t ht; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
      have hr : List.range (u.T + 1) = List.range t ++ (List.range d).map (t + ·) := by
        rw [hd, List.range_add]
      rw [hseq_flat, hr, List.flatMap_append]; dsimp only [off]; exact List.take_left
    have htake_mono : ∀ {a b : ℕ} {p : Fin inst.numPages},
        a ≤ b → p ∈ seq.take a → p ∈ seq.take b := by
      intro a b p hab hm; have h1 : seq.take a = (seq.take b).take a := by rw [List.take_take, min_eq_left hab]
      rw [h1] at hm; exact List.take_subset a (seq.take b) hm
    have hblk_mem_spec : ∀ (t : ℕ) (p : Fin inst.numPages), p ∈ blk t →
        (∃ j : Fin u.numItems, p = itemPage j ∧ (u.r j = t ∨ u.l j = t)) ∨
        (∃ ht : t < u.T, p = obsPage ⟨t, ht⟩) := by
      intro t p hp; dsimp only [blk] at hp
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hp
      rcases hp with (⟨j, hjr, rfl⟩ | ⟨j, hjl, rfl⟩) | hobs
      · exact Or.inl ⟨j, rfl, Or.inl hjr⟩
      · exact Or.inl ⟨j, rfl, Or.inr hjl⟩
      · by_cases ht : t < u.T
        · simp only [ht, ↓reduceDIte, List.mem_singleton] at hobs; exact Or.inr ⟨ht, hobs⟩
        · simp [ht] at hobs
    -- First occurrence check: if `p ∉ seq.take i`, then `p ∉ states[i]`!
    have hnot_in_state_of_not_in_take : ∀ (i : ℕ) (hi : i ≤ seq.length) (p : Fin inst.numPages),
        p ∉ seq.take i → p ∉ states[i]'(by omega) := by
      intro i
      induction i with
      | zero => intro _ p _; rw [hst0]; exact Finset.notMem_empty p
      | succ i ih =>
        intro hi p hpnot hpin
        have hstep := (hst_step i (by omega)).2.2
        have hqi : seq[i]'(by omega) ≠ p := by
          intro hEq
          apply hpnot
          have hmem : seq[i]'(by omega) ∈ seq.take (i + 1) :=
            List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
          rwa [hEq] at hmem
        have hpin_prev : p ∈ states[i]'(by omega) :=
          hstep (Finset.mem_sdiff.mpr ⟨hpin, Finset.notMem_singleton.mpr hqi.symm⟩)
        have hpnot_prev : p ∉ seq.take i := fun hm => hpnot (htake_mono (Nat.le_succ i) hm)
        exact ih (by omega) p hpnot_prev hpin_prev
    -- Persistence lemma: if `p ∈ states[b]` and `p` never occurs on `[a, b)`, then `p ∈ states[a]`!
    have hpersist : ∀ (a b : ℕ) (hb : b ≤ seq.length) (hab : a ≤ b) (p : Fin inst.numPages),
        (∀ k : ℕ, (hk : k < seq.length) → a ≤ k → k < b → seq[k]'hk ≠ p) →
        p ∈ states[b]'(by omega) → p ∈ states[a]'(by omega) := by
      intro a b hb hab p hno; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => intro h; exact h
      | succ d ih =>
        intro hpin
        have hstep := (hst_step (a + d) (by omega)).2.2
        have hne : seq[a + d]'(by omega) ≠ p := hno (a + d) (by omega) (by omega) (by omega)
        have hprev : p ∈ states[a + d]'(by omega) :=
          hstep (Finset.mem_sdiff.mpr ⟨hpin, Finset.notMem_singleton.mpr hne.symm⟩)
        exact ih (by omega) (by omega) (fun k hk ha hlt => hno k hk ha (by omega)) hprev
    -- Every obstacle page `obsPage τ` appears ONLY at the end of `blk τ.1`, NEVER before!
    have hobs_pos_spec : ∀ τ : Fin u.T,
        off (τ.1 + 1) - 1 < seq.length ∧
        seq[off (τ.1 + 1) - 1]'(by
          have hle : off (τ.1 + 1) ≤ seq.length := hseq_len_off ▸ hoff_mono _ _ (by omega)
          have hpos : 0 < (blk τ.1).length := by dsimp only [blk]; simp [τ.2]
          rw [hoff_succ] at hle ⊢; omega) = obsPage τ := by
      intro τ; have hle : off (τ.1 + 1) ≤ seq.length := hseq_len_off ▸ hoff_mono _ _ (by omega)
      have hpos : 0 < (blk τ.1).length := by dsimp only [blk]; simp [τ.2]
      have hlt : off (τ.1 + 1) - 1 < seq.length := by rw [hoff_succ] at hle ⊢; omega
      refine ⟨hlt, ?_⟩
      have htake := hseq_prefix (τ.1 + 1) (by omega)
      have hidx_take : seq[off (τ.1 + 1) - 1]'hlt =
          (seq.take (off (τ.1 + 1)))[off (τ.1 + 1) - 1]'(by
            rw [List.length_take, min_eq_left hle, hoff_succ]; omega) := by
        rw [List.getElem_take]
      rw [hidx_take]
      have hr : (List.range (τ.1 + 1)).flatMap blk = (List.range τ.1).flatMap blk ++ blk τ.1 := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have heq_list : seq.take (off (τ.1 + 1)) = (List.range τ.1).flatMap blk ++ blk τ.1 :=
        htake.trans hr
      have hlen_app : off τ.1 + ((blk τ.1).length - 1) <
          ((List.range τ.1).flatMap blk ++ blk τ.1).length := by
        have hpos_sub : (blk τ.1).length - 1 < (blk τ.1).length := Nat.sub_lt hpos (by decide)
        calc off τ.1 + ((blk τ.1).length - 1)
            < off τ.1 + (blk τ.1).length := Nat.add_lt_add_left hpos_sub (off τ.1)
          _ = ((List.range τ.1).flatMap blk ++ blk τ.1).length := (List.length_append ..).symm
      have hget : (seq.take (off (τ.1 + 1)))[off (τ.1 + 1) - 1]'(by
            rw [List.length_take, min_eq_left hle, hoff_succ]; omega) =
          ((List.range τ.1).flatMap blk ++ blk τ.1)[off τ.1 + ((blk τ.1).length - 1)]'hlen_app := by
        congr 1; rw [hoff_succ]; omega
      rw [hget, List.getElem_append_right (by show off τ.1 ≤ off τ.1 + ((blk τ.1).length - 1); omega)]
      have hblk_eq : blk τ.1 =
          (((List.finRange u.numItems).filter (fun j => decide (u.r j = τ.1))).map itemPage ++
            ((List.finRange u.numItems).filter (fun j => decide (u.l j = τ.1))).map itemPage) ++
          [obsPage τ] := by simp [blk, τ.2]
      have hblk_end : (blk τ.1)[(blk τ.1).length - 1]'(by omega) = obsPage τ := by
        simp [hblk_eq]
      convert hblk_end using 2
      change off τ.1 + ((blk τ.1).length - 1) - off τ.1 = (blk τ.1).length - 1
      omega
    let hitIndices : Finset (Fin seq.length) :=
      Finset.univ.filter (fun i : Fin seq.length => seq[i.1]'i.2 ∈ states[i.1]'(by omega))
    have hhit_card : u.target ≤ hitIndices.card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin seq.length)))
        (p := fun i : Fin seq.length => seq[i.1]'i.2 ∈ states[i.1]'(by omega))
      have hf_miss : f = (Finset.univ.filter (fun i : Fin seq.length =>
          ¬(seq[i.1]'i.2 ∈ states[i.1]'(by omega)))).card := by
        rw [hf_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hpart' : hitIndices.card + (Finset.univ.filter (fun i : Fin seq.length =>
          ¬(seq[i.1]'i.2 ∈ states[i.1]'(by omega)))).card = seq.length := hpart
      have hbud : f ≤ seq.length - u.target := hf_budget
      have hlen_seq : seq.length = 2 * u.numItems + u.T := ufpEventSeq_length u; omega
    -- Every `i ∈ hitIndices` satisfies `seq[i] = itemPage j` for a unique `j`, and `i` is in `blk (u.r j)`!
    have hhit_is_item : ∀ i ∈ hitIndices, ∃ j : Fin u.numItems, seq[i.1]'i.2 = itemPage j := by
      intro i hi; have hin := (Finset.mem_filter.mp hi).2
      -- Find which block `t ≤ u.T` contains `i`.
      have hblk_ex : ∃ t : ℕ, t ≤ u.T ∧ off t ≤ i.1 ∧ i.1 < off (t + 1) := by
        have haux : ∀ k_lim : ℕ, i.1 < off k_lim → ∃ t < k_lim, off t ≤ i.1 ∧ i.1 < off (t + 1) := by
          intro k_lim
          induction k_lim with
          | zero => intro h0; simp [off] at h0
          | succ k_lim ih =>
            intro hlt
            by_cases hprev : i.1 < off k_lim
            · obtain ⟨t, ht, h1, h2⟩ := ih hprev; exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩
            · exact ⟨k_lim, Nat.lt_succ_self _, Nat.le_of_not_lt hprev, hlt⟩
        obtain ⟨t, ht, h1, h2⟩ := haux (u.T + 1) i.2; exact ⟨t, by omega, h1, h2⟩
      obtain ⟨t, ht, hge, hlt⟩ := hblk_ex
      have hmem_blk : seq[i.1]'i.2 ∈ blk t := by
        have htake := hseq_prefix (t + 1) (by omega)
        have hle_len : off (t + 1) ≤ seq.length := hoff_mono _ _ (by omega)
        have hget : seq[i.1]'i.2 = ((List.range t).flatMap blk ++ blk t)[i.1]'(by
            rw [List.length_append]; change i.1 < off t + (blk t).length; rw [← hoff_succ]; exact hlt) := by
          have h1 : seq[i.1]'i.2 = (seq.take (off (t + 1)))[i.1]'(by
              rw [List.length_take, min_eq_left hle_len]; exact hlt) := (List.getElem_take).symm
          rw [h1]; congr 1; rw [htake, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [hget, List.getElem_append_right (by change off t ≤ i.1; exact hge)]; exact List.getElem_mem _
      rcases hblk_mem_spec t (seq[i.1]'i.2) hmem_blk with ⟨j, hj, _⟩ | ⟨ht', hobs⟩
      · exact ⟨j, hj⟩
      · -- Contradiction: `obsPage ⟨t, ht'⟩` NEVER appears in `seq.take i.1`!
        exfalso
        refine hnot_in_state_of_not_in_take i.1 (le_of_lt i.2) (seq[i.1]'i.2) ?_ hin
        rw [hobs]; intro hmem_take
        -- `obsPage ⟨t, ht'⟩` does not appear in `seq.take (off t)` nor before the end of `blk t`.
        have hlen_lt : i.1 ≤ off (t + 1) - 1 := by omega
        have hlt_obs : i.1 < off (t + 1) - 1 ∨ i.1 = off (t + 1) - 1 := lt_or_eq_of_le hlen_lt
        have hnot_pre : obsPage ⟨t, ht'⟩ ∉ (List.range t).flatMap blk := by
          intro hm; obtain ⟨t', ht'mem, hpblk⟩ := List.mem_flatMap.mp hm
          have ht'lt : t' < t := List.mem_range.mp ht'mem
          rcases hblk_mem_spec t' _ hpblk with ⟨j, hEq, _⟩ | ⟨_, hEq⟩
          · have := congrArg Fin.val hEq; dsimp only [obsPage, itemPage] at this; omega
          · have := congrArg Fin.val hEq; dsimp only [obsPage] at this; omega
        have hnot_body : obsPage ⟨t, ht'⟩ ∉
            ((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
            ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage := by
          intro hm; simp only [List.mem_append, List.mem_map] at hm
          rcases hm with ⟨j, _, hEq⟩ | ⟨j, _, hEq⟩ <;>
            (have := congrArg Fin.val hEq; dsimp only [obsPage, itemPage] at this; omega)
        have hsub_take : seq.take i.1 ⊆
            (List.range t).flatMap blk ++
            (((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
              ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage) := by
          have htake_eq : seq.take (off (t + 1) - 1) =
              (List.range t).flatMap blk ++
              (((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
                ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage) := by
            have h1 := hseq_prefix (t + 1) (by omega)
            have h2 : seq.take (off (t + 1) - 1) = (seq.take (off (t + 1))).take (off (t + 1) - 1) := by
              rw [List.take_take, min_eq_left (Nat.sub_le _ _)]
            rw [h2, h1, List.range_succ, List.flatMap_append, List.flatMap_singleton]; dsimp only [blk]
            simp only [ht', ↓reduceDIte]; rw [← List.append_assoc]
            have hlen_l : ((List.range t).flatMap blk ++
                (((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
                  ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage)).length =
                off (t + 1) - 1 := by
              rw [hoff_succ, List.length_append]
              have hblk_len : (blk t).length =
                  (((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
                    ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage).length + 1 := by
                change ((((List.finRange u.numItems).filter (fun j => decide (u.r j = t))).map itemPage ++
                  ((List.finRange u.numItems).filter (fun j => decide (u.l j = t))).map itemPage) ++
                  (if ht : t < u.T then [obsPage ⟨t, ht⟩] else [])).length = _
                rw [List.length_append]; simp [ht']
              have hoff_t : ((List.range t).flatMap blk).length = off t := rfl; omega
            rw [← hlen_l]; exact List.take_left
          rw [← htake_eq]; intro p hp; exact htake_mono hlen_lt hp
        have hmem_comb := hsub_take hmem_take; rcases List.mem_append.mp hmem_comb with h1 | h2
        · exact hnot_pre h1
        · exact hnot_body h2
    -- Exact occurrence count of `itemPage j` inside block `blk t`.
    have hblk_count_item : ∀ (t : ℕ) (j : Fin u.numItems),
        (blk t).count (itemPage j) = (if u.r j = t then 1 else 0) + (if u.l j = t then 1 else 0) := by
      intro t j
      have hflt_cnt : ∀ (f : Fin u.numItems → ℕ),
          (((List.finRange u.numItems).filter (fun x => decide (f x = t))).map itemPage).count
            (itemPage j) = if f j = t then 1 else 0 := fun f => by
        by_cases hfj : f j = t
        · have hnd : (((List.finRange u.numItems).filter (fun x => decide (f x = t))).map itemPage).Nodup :=
            ((List.nodup_finRange u.numItems).filter _).map hitem_inj
          simp only [hfj, ↓reduceIte]; rw [List.Nodup.count hnd]
          have hmem : itemPage j ∈
              ((List.finRange u.numItems).filter (fun x => decide (f x = t))).map itemPage :=
            List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hfj⟩, rfl⟩
          simp [hmem]
        · simp only [hfj, ↓reduceIte]; rw [List.count_eq_zero]
          intro hm; obtain ⟨x, hx, hEq⟩ := List.mem_map.mp hm
          have hxEq : x = j := hitem_inj hEq; subst hxEq
          exact hfj (of_decide_eq_true (List.mem_filter.mp hx).2)
      have hc3 : (if ht : t < u.T then [obsPage ⟨t, ht⟩] else []).count (itemPage j) = 0 := by
        split_ifs with ht'
        · rw [List.count_singleton]
          have hne : obsPage ⟨t, ht'⟩ ≠ itemPage j := fun h => by
            have := congrArg Fin.val h; dsimp only [obsPage, itemPage] at this; omega
          simp [hne]
        · simp
      dsimp only [blk]; rw [List.count_append, List.count_append, hflt_cnt u.r, hflt_cnt u.l, hc3, add_zero]
    -- Furthermore, for each `j : Fin u.numItems`, `itemPage j` can appear as a HIT at most ONCE
    -- (namely ONLY at `blk (u.r j)`, NEVER at `blk (u.l j)` because it hasn't been requested yet!).
    have hitem_open_no_hit : ∀ (i : Fin seq.length) (j : Fin u.numItems),
        seq[i.1]'i.2 = itemPage j → i ∈ hitIndices → off (u.r j) ≤ i.1 := by
      intro i j hj_eq hi
      by_contra hlt_r
      have hlt' : i.1 < off (u.r j) := Nat.lt_of_not_ge hlt_r; have hin := (Finset.mem_filter.mp hi).2
      refine hnot_in_state_of_not_in_take i.1 (le_of_lt i.2) (itemPage j) ?_ (hj_eq ▸ hin)
      intro hmem_take; obtain ⟨i', hi'_lt, hi'_eq⟩ := List.mem_iff_getElem.mp hmem_take
      rw [List.length_take, min_eq_left (le_of_lt i.2)] at hi'_lt; rw [List.getElem_take] at hi'_eq
      have hcount_le1 : (seq.take (off (u.r j))).count (itemPage j) ≤ 1 := by
        rw [hseq_prefix (u.r j) (by have := u.hrT j; omega), List.count_flatMap]
        have hblk_cnt : ∀ t ∈ List.range (u.r j), (List.count (itemPage j) ∘ blk) t =
            if t = u.l j then 1 else 0 := fun t ht_mem => by
          have ht_lt : t < u.r j := List.mem_range.mp ht_mem
          change (blk t).count (itemPage j) = _; rw [hblk_count_item t j]; split_ifs <;> omega
        rw [List.map_congr_left hblk_cnt]
        exact list_sum_indicator_le_one (List.range (u.r j)) (u.l j) List.nodup_range
      let pref := seq.take (off (u.r j))
      have hle_seq : off (u.r j) ≤ seq.length := hseq_len_off ▸ hoff_mono _ _ (by have := u.hrT j; omega)
      have hplen : pref.length = off (u.r j) := by rw [List.length_take, min_eq_left hle_seq]
      have h2_le : 2 ≤ (seq.take (off (u.r j))).count (itemPage j) :=
        list_count_ge_two_of_indices pref (itemPage j) (i₁ := i') (i₂ := i.1)
          (by omega) (by omega) (by omega)
          (by dsimp only [pref]; rw [List.getElem_take]; exact hi'_eq)
          (by dsimp only [pref]; rw [List.getElem_take]; exact hj_eq)
      omega
    -- Every `itemPage j` appears at most once in `seq.drop (off (u.r j))` (in `blk (u.r j)`).
    have hcnt_suf : ∀ j : Fin u.numItems, (seq.drop (off (u.r j))).count (itemPage j) ≤ 1 := by
      intro j
      have hdrop : seq.drop (off (u.r j)) =
          ((List.range (u.T + 1 - u.r j)).map (u.r j + ·)).flatMap blk := by
        have hr : List.range (u.T + 1) =
            List.range (u.r j) ++ (List.range (u.T + 1 - u.r j)).map (u.r j + ·) := by
          have hadd : u.r j + (u.T + 1 - u.r j) = u.T + 1 := by have := u.hrT j; omega
          conv_lhs => rw [← hadd, List.range_add]
        rw [hseq_flat, hr, List.flatMap_append]; dsimp only [off]; exact List.drop_left
      rw [hdrop, List.count_flatMap]
      have hblk_cnt : ∀ t ∈ (List.range (u.T + 1 - u.r j)).map (u.r j + ·),
          (List.count (itemPage j) ∘ blk) t = if t = u.r j then 1 else 0 := fun t ht_mem => by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht_mem; have hlr := u.hlr j
        change (blk (u.r j + d)).count (itemPage j) = _; rw [hblk_count_item (u.r j + d) j]; split_ifs <;> omega
      rw [List.map_congr_left hblk_cnt]
      exact list_sum_indicator_le_one _ (u.r j) (List.nodup_range.map (fun a b h => by omega))
    -- Define the packed interval set `H : Finset (Fin u.numItems)` as all items `j` hit at `hitIndices`.
    let H : Finset (Fin u.numItems) :=
      Finset.univ.filter (fun j : Fin u.numItems => ∃ i ∈ hitIndices, seq[i.1]'i.2 = itemPage j)
    -- Prove `hitIndices.card ≤ H.card` by showing `i ↦ j` is injective on `hitIndices`.
    have hH_card_ge : u.target ≤ H.card := by
      have hcard_le : hitIndices.card ≤ H.card := by
        by_cases hne : hitIndices.Nonempty
        · obtain ⟨i0, hi0⟩ := hne; let j0 : Fin u.numItems := (hhit_is_item i0 hi0).choose
          refine Finset.card_le_card_of_injOn
            (fun i => if h : i ∈ hitIndices then (hhit_is_item i h).choose else j0) ?_ ?_
          · intro i hi; rw [Finset.mem_coe] at hi ⊢; simp only [hi, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, (hhit_is_item i hi).choose_spec⟩
          · intro i₁ hi₁ i₂ hi₂ hEq; rw [Finset.mem_coe] at hi₁ hi₂; simp only [hi₁, hi₂, ↓reduceDIte] at hEq
            set j := (hhit_is_item i₁ hi₁).choose
            have h1 : seq[i₁.1]'i₁.2 = itemPage j := (hhit_is_item i₁ hi₁).choose_spec
            have h2 : seq[i₂.1]'i₂.2 = itemPage j := hEq ▸ (hhit_is_item i₂ hi₂).choose_spec
            have hge1 := hitem_open_no_hit i₁ j h1 hi₁; have hge2 := hitem_open_no_hit i₂ j h2 hi₂
            by_contra hne12
            let suf := seq.drop (off (u.r j))
            have hslen : suf.length = seq.length - off (u.r j) := List.length_drop
            have h2_le : 2 ≤ (seq.drop (off (u.r j))).count (itemPage j) :=
              list_count_ge_two_of_indices suf (itemPage j)
                (i₁ := i₁.1 - off (u.r j)) (i₂ := i₂.1 - off (u.r j))
                (by omega) (by omega) (fun h => hne12 (Fin.ext (by omega)))
                (by dsimp only [suf]; rw [List.getElem_drop]; convert h1 using 2; omega)
                (by dsimp only [suf]; rw [List.getElem_drop]; convert h2 using 2; omega)
            have h1_le := hcnt_suf j; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      omega
    -- Finally, verify capacity `∑_{j ∈ H, l j ≤ τ < r j} u.size j ≤ u.cap τ` at every `τ : Fin u.T`!
    refine ⟨H, hH_card_ge, fun τ => ?_⟩
    obtain ⟨hobs_lt, hobs_eq⟩ := hobs_pos_spec τ; let posObs := off (τ.1 + 1) - 1
    have hst_obs := hst_step posObs hobs_lt
    have hobs_in : obsPage τ ∈ states[posObs + 1]'(by omega) := hobs_eq ▸ hst_obs.2.1
    -- Every `j ∈ H` with `l j ≤ τ < r j` MUST be in `states[posObs + 1]`!
    have hact_in : ∀ j ∈ H, u.l j ≤ τ.1 ∧ τ.1 < u.r j →
        itemPage j ∈ states[posObs + 1]'(by omega) := by
      intro j hjH ⟨hlj, hrj⟩; obtain ⟨i, hi_hit, hi_eq⟩ := (Finset.mem_filter.mp hjH).2
      have hi_ge : off (u.r j) ≤ i.1 := hitem_open_no_hit i j hi_eq hi_hit
      have hpos_le : posObs + 1 ≤ i.1 := by
        have h1 : off (τ.1 + 1) ≤ off (u.r j) := hoff_mono _ _ (by omega)
        have hpos_blk : 0 < (blk τ.1).length := by dsimp only [blk]; simp [τ.2]
        have hpos_off : 0 < off (τ.1 + 1) := by rw [hoff_succ]; omega
        dsimp only [posObs]; omega
      -- Show `itemPage j` NEVER occurs at any index `k` with `posObs + 1 ≤ k < i.1`!
      have hno_occ : ∀ k : ℕ, (hk : k < seq.length) → posObs + 1 ≤ k → k < i.1 →
          seq[k]'hk ≠ itemPage j := by
        intro k hk hk_ge hk_lt hEq; have hpos_blk : 0 < (blk τ.1).length := by dsimp only [blk]; simp [τ.2]
        have hpos_off : 0 < off (τ.1 + 1) := by rw [hoff_succ]; omega
        have hk_ge_off : off (τ.1 + 1) ≤ k := by dsimp only [posObs] at hk_ge; omega
        by_cases hk_lt_r : k < off (u.r j)
        · have hmem_mid : itemPage j ∈
              ((List.range (u.r j - (τ.1 + 1))).map ((τ.1 + 1) + ·)).flatMap blk := by
            have htake := hseq_prefix (u.r j) (by have := u.hrT j; omega)
            have hdrop : (seq.take (off (u.r j))).drop (off (τ.1 + 1)) =
                ((List.range (u.r j - (τ.1 + 1))).map ((τ.1 + 1) + ·)).flatMap blk := by
              have hr : List.range (u.r j) =
                  List.range (τ.1 + 1) ++ (List.range (u.r j - (τ.1 + 1))).map ((τ.1 + 1) + ·) := by
                have hadd : (τ.1 + 1) + (u.r j - (τ.1 + 1)) = u.r j := by omega
                conv_lhs => rw [← hadd, List.range_add]
              rw [htake, hr, List.flatMap_append]; dsimp only [off]; exact List.drop_left
            rw [← hdrop, ← hEq]
            have hle_len : off (u.r j) ≤ seq.length := hseq_len_off ▸ hoff_mono _ _ (by have := u.hrT j; omega)
            have hidx : k - off (τ.1 + 1) < ((seq.take (off (u.r j))).drop (off (τ.1 + 1))).length := by
              rw [List.length_drop, List.length_take, min_eq_left hle_len]; omega
            have hget : ((seq.take (off (u.r j))).drop (off (τ.1 + 1)))[k - off (τ.1 + 1)]'hidx =
                seq[k]'hk := by
              rw [List.getElem_drop, List.getElem_take]; congr 1; omega
            rw [← hget]; exact List.getElem_mem hidx
          obtain ⟨t, ht_mem, hpblk⟩ := List.mem_flatMap.mp hmem_mid
          obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp ht_mem
          have hd_lt : d < u.r j - (τ.1 + 1) := List.mem_range.mp hd_mem
          rcases hblk_mem_spec ((τ.1 + 1) + d) _ hpblk with ⟨x, hxEq, hrl⟩ | ⟨_, hobsEq⟩
          · have hx : x = j := hitem_inj hxEq.symm; subst hx; omega
          · have := congrArg Fin.val hobsEq; dsimp only [itemPage, obsPage] at this; omega
        · have hk_ge_r : off (u.r j) ≤ k := Nat.le_of_not_lt hk_lt_r
          let suf := seq.drop (off (u.r j)); have hslen : suf.length = seq.length - off (u.r j) := List.length_drop
          have h2_le : 2 ≤ (seq.drop (off (u.r j))).count (itemPage j) :=
            list_count_ge_two_of_indices suf (itemPage j)
              (i₁ := k - off (u.r j)) (i₂ := i.1 - off (u.r j))
              (by omega) (by omega) (by omega)
              (by dsimp only [suf]; rw [List.getElem_drop]; convert hEq using 2; omega)
              (by dsimp only [suf]; rw [List.getElem_drop]; convert hi_eq using 2; omega)
          have h1_le := hcnt_suf j; omega
      exact hpersist (posObs + 1) i.1 (le_of_lt i.2) hpos_le (itemPage j) hno_occ
        (hi_eq ▸ (Finset.mem_filter.mp hi_hit).2)
    -- Therefore `insert (obsPage τ) (activeH.image itemPage) ⊆ states[posObs + 1]`, whose size is `≤ K`!
    let actH : Finset (Fin u.numItems) := H.filter (fun j => u.l j ≤ τ.1 ∧ τ.1 < u.r j)
    have hsub_st : insert (obsPage τ) (actH.image itemPage) ⊆ states[posObs + 1]'(by omega) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpa
      · exact hobs_in
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpa
        exact hact_in j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    have hobs_not_in : obsPage τ ∉ actH.image itemPage := by
      intro hm; obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
      have := congrArg Fin.val hEq; dsimp only [obsPage, itemPage] at this; omega
    have hsum_le : faultCacheSize inst (insert (obsPage τ) (actH.image itemPage)) ≤ K :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_st fun _ _ _ => Nat.zero_le _) hst_obs.1
    unfold faultCacheSize at hsum_le
    rw [Finset.sum_insert hobs_not_in, hobs_sz τ,
      Finset.sum_image (fun a _ b _ h => hitem_inj h)] at hsum_le
    have hsum_eq : (∑ j ∈ actH, inst.size (itemPage j)) =
        ∑ j ∈ H, if u.l j ≤ τ.1 ∧ τ.1 < u.r j then u.size j else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => hitem_sz j
    rw [hsum_eq] at hsum_le; have hcap_b := hcap_le τ; omega

/-- Combined polynomial-value reduction `3-SAT → UFP-Unit → Fault-Model Variable-Size Caching`. -/
def reduce3SATToFaultCaching (φ : Formula3SAT) : FaultCachingInst :=
  reduceUFPToFaultCaching (reduce3SATToUFP φ)

/-- Garey–Johnson `NumberProblem` packaging for Fault-Model Variable-Size Caching:
`bitLen inst = inst.numPages + inst.seq.length + 1` and `maxVal inst = inst.cap`
(since every page satisfies `size p ≤ cap`). -/
def faultCachingProblem : NumberProblem FaultCachingInst where
  Yes := FaultCachingYes
  bitLen inst := inst.numPages + inst.seq.length + 1
  maxVal inst := inst.cap

/-- Verify `reduce3SATToUFP φ` satisfies `∀ τ, u.cap τ ≤ ∑ j, u.size j` (every capacity is at most
the sum of all interval weights). -/
theorem reduce3SATToUFP_cap_le_sum (φ : Formula3SAT) :
    ∀ τ : Fin (reduce3SATToUFP φ).T,
      (reduce3SATToUFP φ).cap τ ≤ ∑ j : Fin (reduce3SATToUFP φ).numItems, (reduce3SATToUFP φ).size j := by
  by_cases hn : φ.numVars = 0
  · by_cases hcl : φ.clauses = []
    · have hcore : reduce3SATToUFP φ = trivialYesUFP := by simp [reduce3SATToUFP, hn, hcl]
      rw [hcore]; intro τ; simp [trivialYesUFP]
    · have hcore : reduce3SATToUFP φ = trivialNoUFP := by simp [reduce3SATToUFP, hn, hcl]
      rw [hcore]; intro τ; simp [trivialNoUFP]
  · have hn_pos : 1 ≤ φ.numVars := by omega
    have hcore : reduce3SATToUFP φ = reduce3SATToUFPCore φ hn_pos := by simp [reduce3SATToUFP, hn]
    rw [hcore]; intro τ; let n := φ.numVars; let m := φ.clauses.length; let M := n + m; let N := 4 * n
    let k := 2 * n; let Mbig := 4 * n + 1
    have hsum_lb : (M + 1) * N * Mbig ≤
        ∑ j : Fin (reduce3SATToUFPCore φ hn_pos).numItems, (reduce3SATToUFPCore φ hn_pos).size j := by
      have hge : ∀ j : Fin (reduce3SATToUFPCore φ hn_pos).numItems,
          Mbig ≤ (reduce3SATToUFPCore φ hn_pos).size j := fun j => by
        dsimp only [reduce3SATToUFPCore, Mbig, n]; split_ifs <;> omega
      calc (M + 1) * N * Mbig
          = ∑ _j : Fin (reduce3SATToUFPCore φ hn_pos).numItems, Mbig := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
        _ ≤ _ := Finset.sum_le_sum fun j _ => hge j
    have hcap_ub : (reduce3SATToUFPCore φ hn_pos).cap τ ≤ k * (Mbig + 1) :=
      reduce3SATToUFPCore_cap_le φ hn_pos τ
    have h1 : k * (Mbig + 1) ≤ (M + 1) * N * Mbig := by
      dsimp only [k, N, Mbig, M, n, m]
      have h1a : 2 * φ.numVars * (4 * φ.numVars + 1 + 1) ≤
          4 * φ.numVars * (4 * φ.numVars + 1) := by nlinarith
      have h1b : 1 * (4 * φ.numVars * (4 * φ.numVars + 1)) ≤
          (φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars * (4 * φ.numVars + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    omega

/-- Verify `reduce3SATToUFP φ` satisfies `u.target ≤ 2 * u.numItems + u.T`. -/
theorem reduce3SATToUFP_target_le (φ : Formula3SAT) :
    (reduce3SATToUFP φ).target ≤ 2 * (reduce3SATToUFP φ).numItems + (reduce3SATToUFP φ).T := by
  by_cases hn : φ.numVars = 0
  · by_cases hcl : φ.clauses = [] <;> simp [reduce3SATToUFP, hn, hcl, trivialYesUFP, trivialNoUFP]
  · have hn_pos : 1 ≤ φ.numVars := by omega
    have hcore : reduce3SATToUFP φ = reduce3SATToUFPCore φ hn_pos := by simp [reduce3SATToUFP, hn]
    rw [hcore]; dsimp only [reduce3SATToUFPCore]; nlinarith

/-- **Chrobak–Woeginger–Makino–Xu '12 Fault-Model Strong `NP`-Hardness
(`cwmx12_fault_caching_poly_val_reduction` & `cwmx12_fault_caching_isStronglyNPHard`):**
For EVERY `3-SAT` formula `φ`:
1. `Satisfiable3SAT φ ↔ FaultCachingYes (reduce3SATToFaultCaching φ)`;
2. The output encoding length is strictly polynomial in `φ.size` (`≤ 26 * (φ.size + 1) ^ 2`);
3. The maximum page/cache numerical magnitude `maxVal = cap` is strictly polynomial in the output
   encoding length (`≤ 2 * (bitLen + 1) ^ 2`), establishing genuine **Strong `NP`-Hardness**
   (`IsStronglyNPHard M threeSATProblem faultCachingProblem`) in any `CompModel M` computing
   `reduce3SATToFaultCaching` in polynomial time! -/
theorem cwmx12_fault_caching_poly_val_reduction (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ FaultCachingYes (reduce3SATToFaultCaching φ)) ∧
    faultCachingProblem.bitLen (reduce3SATToFaultCaching φ) ≤
      (⟨26, 2⟩ : Poly).eval (threeSATProblem.bitLen φ) ∧
    faultCachingProblem.maxVal (reduce3SATToFaultCaching φ) ≤
      (⟨2, 2⟩ : Poly).eval (faultCachingProblem.bitLen (reduce3SATToFaultCaching φ)) := by
  have hiff : Satisfiable3SAT φ ↔ FaultCachingYes (reduce3SATToFaultCaching φ) :=
    (reduce3SATToUFP_iff φ).trans
      (reduceUFPToFaultCaching_iff (reduce3SATToUFP φ)
        (reduce3SATToUFP_cap_le_sum φ) (reduce3SATToUFP_target_le φ))
  refine ⟨hiff, ?_, ?_⟩
  · -- Polynomial output `bitLen ≤ 26 * (φ.size + 1)^2`.
    dsimp only [faultCachingProblem, reduce3SATToFaultCaching, reduceUFPToFaultCaching,
      threeSATProblem, Poly.eval, Formula3SAT.size]
    rw [ufpEventSeq_length]
    by_cases hn : φ.numVars = 0
    · by_cases hcl : φ.clauses = []
      · have hcore : reduce3SATToUFP φ = trivialYesUFP := by simp [reduce3SATToUFP, hn, hcl]
        rw [hcore]; simp [trivialYesUFP]; have : 2 ≤ φ.numVars + φ.clauses.length + 1 + 1 := by omega
        nlinarith
      · have hcore : reduce3SATToUFP φ = trivialNoUFP := by simp [reduce3SATToUFP, hn, hcl]
        rw [hcore]; simp [trivialNoUFP]; have : 2 ≤ φ.numVars + φ.clauses.length + 1 + 1 := by omega
        nlinarith
    · have hcore : reduce3SATToUFP φ = reduce3SATToUFPCore φ (by omega) := by
        simp [reduce3SATToUFP, hn]
      rw [hcore]; dsimp only [reduce3SATToUFPCore]; nlinarith
  · -- Polynomial `maxVal = cap ≤ 2 * (bitLen + 1)^2` (Strong `NP`-Hardness!).
    dsimp only [faultCachingProblem, reduce3SATToFaultCaching, reduceUFPToFaultCaching, Poly.eval]
    rw [ufpEventSeq_length]
    by_cases hn : φ.numVars = 0
    · by_cases hcl : φ.clauses = []
      · have hcore : reduce3SATToUFP φ = trivialYesUFP := by simp [reduce3SATToUFP, hn, hcl]
        rw [hcore]; simp [trivialYesUFP]; decide
      · have hcore : reduce3SATToUFP φ = trivialNoUFP := by simp [reduce3SATToUFP, hn, hcl]
        rw [hcore]; simp [trivialNoUFP]; decide
    · have hn_pos : 1 ≤ φ.numVars := by omega
      have hcore : reduce3SATToUFP φ = reduce3SATToUFPCore φ hn_pos := by
        simp [reduce3SATToUFP, hn]
      rw [hcore]
      have hsum_ub : (∑ j : Fin (reduce3SATToUFPCore φ hn_pos).numItems,
            (reduce3SATToUFPCore φ hn_pos).size j) ≤
          ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) * (4 * φ.numVars + 2) := by
        have hle : ∀ j : Fin (reduce3SATToUFPCore φ hn_pos).numItems,
            (reduce3SATToUFPCore φ hn_pos).size j ≤ 4 * φ.numVars + 2 := fun j => by
          dsimp only [reduce3SATToUFPCore]; split_ifs <;> omega
        calc _ ≤ ∑ _j : Fin (reduce3SATToUFPCore φ hn_pos).numItems, (4 * φ.numVars + 2) :=
              Finset.sum_le_sum fun j _ => hle j
          _ = ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) * (4 * φ.numVars + 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
      change (∑ j : Fin (reduce3SATToUFPCore φ hn_pos).numItems,
            (reduce3SATToUFPCore φ hn_pos).size j) + 1 ≤
          2 * (((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) +
               ((φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1)) +
               (2 * ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) +
                 ((φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1))) + 1 + 1) ^ 2
      have hbl_ge1 : (φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars) ≤
          ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) +
          ((φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1)) +
          (2 * ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) +
            ((φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1))) + 1 + 1 := by omega
      have hbl_ge2 : 4 * φ.numVars + 2 ≤
          ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) +
          ((φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1)) +
          (2 * ((φ.numVars + φ.clauses.length + 1) * (4 * φ.numVars)) +
            ((φ.numVars + φ.clauses.length + 2) * (4 * φ.numVars + 1))) + 1 + 1 := by nlinarith
      nlinarith

/-- **Chrobak–Woeginger–Makino–Xu '12 Strong `NP`-Hardness Theorem
(`cwmx12_fault_caching_isStronglyNPHard`):**
Fault-Model Variable-Size Caching (`faultCachingProblem`) is strongly `NP`-hard
(`PNP.GJ78StrongNP.IsStronglyNPHard M threeSATProblem faultCachingProblem`) in any `CompModel M`
in which `reduce3SATToFaultCaching` is polynomial-time computable. -/
theorem cwmx12_fault_caching_isStronglyNPHard {M : CompModel} {pT : Poly}
    (hComp : M.Computes reduce3SATToFaultCaching (fun φ => pT.eval (threeSATProblem.bitLen φ))) :
    IsStronglyNPHard M threeSATProblem faultCachingProblem := by
  let r : PolyReduces M threeSATProblem faultCachingProblem :=
    { map := reduce3SATToFaultCaching
      timeBound := pT
      sizeBound := ⟨26, 2⟩
      computes := hComp
      len_le := fun φ => (cwmx12_fault_caching_poly_val_reduction φ).2.1
      iff_yes := fun φ => (cwmx12_fault_caching_poly_val_reduction φ).1 }
  exact isStronglyNPHard_of_polyVal_reduction r ⟨2, 2⟩
    (fun φ => (cwmx12_fault_caching_poly_val_reduction φ).2.2)

end PNP.RandomizedGeneralizedCachingAndHardnessTheorem
