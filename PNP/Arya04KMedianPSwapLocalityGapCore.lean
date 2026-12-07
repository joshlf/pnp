/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.JainVazirani01KMedianBiPointCore

/-!
# `Arya et al. '04` `p`-Swap Local Search `3 + 2 / p` Locality Gap & Geometric Separation

This module formalizes the `p`-swap local-search analysis for metric `k`-median of Vijay Arya,
Naveen Garg, Rohit Khandekar, Adam Meyerson, Kamesh Munagala, and Vinayaka Pandit, *"Local Search
Heuristics for k-Median and Facility Location Problems"*, *SIAM Journal on Computing*
33(3):544–562 (2004), `doi:10.1137/S0097539702416402`, together with its sharp geometric
separation between `1D` `L₁` metrics and general bipartite graph shortest-path metrics:

1. **`p`-Swap Local Optimality & Exact `3 + 2 / p` Upper Bound (`Section 1`):**
   - Formalizes `IsPSwapLocalOpt inst k p S hS` for simultaneous swaps of up to `p` facilities.
   - Constructs the nearest-open capture map `φ : O → S` and proves the capture-safe multi-swap
     reassignment inequality (`arya04_multi_swap_reassignment_bound`):
     `0 ≤ ∑_{σ*(j) ∈ S_in} w_j (d(j, σ*(j)) - d(j, σ(j))) + ∑_{σ(j) ∈ S_out} 2 w_j d(j, σ*(j))`.
   - Decomposes the capture graph into degree-`1` pairs, small capture stars (`2 ≤ r ≤ p`, single
     `r`-swap of weight `1`), and large capture stars (`r ≥ p + 1`, `r (r - 1)` single swaps of
     weight `1 / (r - 1)`), proving the full **`Arya et al. '04` Theorem 2.1**:
     **`kMedianCost inst S hS ≤ (3 + 2 / p) · kMedianCost inst O hO`**
     (`arya04_pswap_three_plus_two_div_p`), specializing to **`5`** at `p = 1`
     (`arya04_one_swap_five_approx`) and **`4`** at `p = 2` (`arya04_two_swap_four_approx`).

2. **`ℝ¹` `L₁` `D = 2` Local-Optimum Family (`4k / (2k + 4) → 2`) & `D = 3` Failure Guard
   (`Δ = -2`) (`Section 2`):**
   - Constructs the `1D` `L₁` chain `lineChainClients D k` (`2k` clients at `b₀ = 2`, pairs
     `(step · i, step · i + 2)` for `1 ≤ i ≤ k - 1`, and `a_k = step · k`, with `step = 2D + 2`)
     and local solution `S_loc = {step · (l + 1) - D}`.
   - Proves exact costs `cost(S_loc) = 2 D k` (`4k` at `D = 2`) and `cost(O_mid) = 2k + 2D`
     (`2k + 4` at `D = 2`), yielding ratio `4k / (2k + 4) → 2` (`lineChain_D2_ratio_tendsto_two`).
   - Proves **continuous `1`-swap local optimality over all `x : ℚ`** at `D = 2` for every `k ≥ 2`
     (`lineChain_D2_is_one_swap_local_opt`).
   - Proves the sharp **`D = 3` failure guard** (`lineChain_D3_fails_one_swap_delta_neg_two`): for
     every `k ≥ 3`, swapping out `s₁ = 13` for `x = 16` strictly drops the cost by **`Δ = -2`**.

3. **Floyd–Warshall Shortest-Path Engine & Bipartite Graph `1`-Swap Tightness (`3m / (m + 2)` &
   `3 - 1 / m → 3`) (`Section 3`):**
   - Implements executable Floyd–Warshall all-pairs shortest paths (`floydWarshall`) and proves
     metric soundness (`floydWarshall_isMetric`) for symmetric nonnegative weighted graphs.
   - Constructs two infinite bipartite tree shortest-path families (`bipartiteDistA m` and
     `bipartiteDistB m`, verified verbatim against `floydWarshall` via `decide` for `m = 2, 3, 4`):
     - **Family A (`m ≥ 1`):** `1`-swap local optimum with `cost(S) = 3m`, `cost(O) = m + 2`,
       ratio **`3m / (m + 2) → 3`** (`bipartiteFamilyA_is_one_swap_local_opt`, exceeding `2` for
       all `m ≥ 5`).
     - **Family B (`m ≥ 2`):** `1`-swap local optimum with `cost(S) = 3m - 1`, `cost(O) = m`,
       ratio **`3 - 1 / m → 3`** (`bipartiteFamilyB_is_one_swap_local_opt`, strictly exceeding `2`
       already at `m = 2` with `5 / 2 > 2`).

## References

- Vijay Arya, Naveen Garg, Rohit Khandekar, Adam Meyerson, Kamesh Munagala, and Vinayaka Pandit
  (2004), *"Local Search Heuristics for k-Median and Facility Location Problems"*, *SIAM Journal
  on Computing* 33(3):544–562, `doi:10.1137/S0097539702416402`.
-/

set_option autoImplicit false

namespace PNP.Arya04KMedianPSwapLocalityGapCore

open scoped BigOperators
open Finset
open PNP.JainVazirani01KMedianBiPointCore

/-! ## Section 1: `p`-Swap Local Search & Exact `3 + 2 / p` Upper Bound -/

/-- A nonempty facility subset `S` (`|S| = k`) is a **`p`-swap local optimum** for `inst` if no
replacement of at most `p` facilities `S_out ⊆ S` by an equal-size set `S_in` strictly reduces
`kMedianCost`. Allowing arbitrary `S_in` (not necessarily disjoint from `S`) is equivalent to
disjoint swaps of size `≤ p` since dropping `S_out ∩ S_in` shrinks swap size without changing
`(S \ S_out) ∪ S_in`. -/
def IsPSwapLocalOpt {m n : ℕ} (inst : KMedianInstance m n) (k p : ℕ)
    (S : Finset (Fin m)) (hS : S.Nonempty) : Prop :=
  S.card = k ∧
  ∀ (S_out S_in : Finset (Fin m)),
    S_out ⊆ S → S_out.card = S_in.card → 1 ≤ S_out.card → S_out.card ≤ p →
    ∀ hS' : ((S \ S_out) ∪ S_in).Nonempty,
      kMedianCost inst S hS ≤ kMedianCost inst ((S \ S_out) ∪ S_in) hS'

/-- Nearest-open-facility capture map `φ : Fin m → Fin m` sending every facility `o` to a nearest
facility `φ o ∈ S` under metric `M`. -/
noncomputable def captureMap {V : Type*} {m : ℕ} (M : FiniteMetricSpace V) (fac : Fin m → V)
    (S : Finset (Fin m)) (hS : S.Nonempty) (o : Fin m) : Fin m :=
  Classical.choose (Finset.exists_mem_eq_inf' hS (fun s => M.dist (fac o) (fac s)))

/-- `captureMap` always lands in `S`. -/
theorem captureMap_mem {V : Type*} {m : ℕ} (M : FiniteMetricSpace V) (fac : Fin m → V)
    (S : Finset (Fin m)) (hS : S.Nonempty) (o : Fin m) :
    captureMap M fac S hS o ∈ S :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' hS (fun s => M.dist (fac o) (fac s)))).1

/-- `captureMap` minimizes distance from `fac o` across all `s ∈ S`. -/
theorem captureMap_min {V : Type*} {m : ℕ} (M : FiniteMetricSpace V) (fac : Fin m → V)
    (S : Finset (Fin m)) (hS : S.Nonempty) (o : Fin m) {s : Fin m} (hs : s ∈ S) :
    M.dist (fac o) (fac (captureMap M fac S hS o)) ≤ M.dist (fac o) (fac s) := by
  have hspec :=
    (Classical.choose_spec (Finset.exists_mem_eq_inf' hS (fun s => M.dist (fac o) (fac s)))).2
  calc
    M.dist (fac o) (fac (captureMap M fac S hS o))
        = S.inf' hS (fun s => M.dist (fac o) (fac s)) := hspec.symm
    _ ≤ M.dist (fac o) (fac s) := Finset.inf'_le (f := fun s => M.dist (fac o) (fac s)) hs

/-- **Core Capture-Safe Multi-Swap Reassignment Inequality
(`arya04_multi_swap_reassignment_bound`):**
Let `S` be a `p`-swap local optimum, `O` any nonempty facility set, `σ : Fin n → Fin m` nearest
facilities in `S`, and `σ* : Fin n → Fin m` nearest facilities in `O`. For any valid swap
`(S_out, S_in)` (`S_out ⊆ S`, `S_in ⊆ O`, `1 ≤ |S_out| = |S_in| ≤ p`) satisfying capture-safety
(`∀ o ∈ O, captureMap o ∈ S_out → o ∈ S_in`),
`0 ≤ ∑_{σ*(j) ∈ S_in} w_j (d(j, σ*(j)) - d(j, σ(j))) + ∑_{σ(j) ∈ S_out} 2 w_j d(j, σ*(j))`. -/
theorem arya04_multi_swap_reassignment_bound {V : Type*} {m n k p : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty)
    (hLoc : IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k p S hS)
    (σ σStar : Fin n → Fin m)
    (hσ_mem : ∀ j, σ j ∈ S)
    (hσ_eq : ∀ j, M.dist (fac (σ j)) (cli j) =
      clientMinDist (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS j)
    (hσStar_mem : ∀ j, σStar j ∈ O)
    (hσStar_eq : ∀ j, M.dist (fac (σStar j)) (cli j) =
      clientMinDist (KMedianInstance.ofMetricEmbedding M fac cli w hw) O hO j)
    {S_out S_in : Finset (Fin m)}
    (hOut : S_out ⊆ S) (hEqCard : S_out.card = S_in.card)
    (hPos : 1 ≤ S_out.card) (hLeP : S_out.card ≤ p)
    (hSafe : ∀ o ∈ O, captureMap M fac S hS o ∈ S_out → o ∈ S_in) :
    let inst := KMedianInstance.ofMetricEmbedding M fac cli w hw
    (0 : ℚ) ≤
      (∑ j : Fin n, if σStar j ∈ S_in then
          w j * (clientMinDist inst O hO j - clientMinDist inst S hS j) else 0) +
      (∑ j : Fin n, if σ j ∈ S_out then
          w j * (2 * clientMinDist inst O hO j) else 0) := by
  intro inst
  have hS_in_ne : S_in.Nonempty := Finset.card_pos.mp (by omega)
  let S' : Finset (Fin m) := (S \ S_out) ∪ S_in
  have hS' : S'.Nonempty := hS_in_ne.mono Finset.subset_union_right
  have hcost_le : kMedianCost inst S hS ≤ kMedianCost inst S' hS' :=
    hLoc.2 S_out S_in hOut hEqCard hPos hLeP hS'
  have hdiff_nn : 0 ≤ kMedianCost inst S' hS' - kMedianCost inst S hS := by linarith
  have hpt : ∀ j : Fin n,
      w j * (clientMinDist inst S' hS' j - clientMinDist inst S hS j) ≤
        (if σStar j ∈ S_in then
            w j * (clientMinDist inst O hO j - clientMinDist inst S hS j) else 0) +
        (if σ j ∈ S_out then
            w j * (2 * clientMinDist inst O hO j) else 0) := by
    intro j
    by_cases hIn : σStar j ∈ S_in
    · -- Client `j`'s optimal center `σStar j` is swapped IN!
      have hle : clientMinDist inst S' hS' j ≤ clientMinDist inst O hO j := by
        rw [← hσStar_eq j]
        exact clientMinDist_le inst hS' (Finset.mem_union_right (S \ S_out) hIn) j
      have hterm1 : w j * (clientMinDist inst S' hS' j - clientMinDist inst S hS j) ≤
          w j * (clientMinDist inst O hO j - clientMinDist inst S hS j) :=
        mul_le_mul_of_nonneg_left (by linarith) (hw j)
      have hterm2 : 0 ≤ if σ j ∈ S_out then w j * (2 * clientMinDist inst O hO j) else 0 := by
        split_ifs
        · exact mul_nonneg (hw j) (by linarith [clientMinDist_nonneg inst O hO j])
        · norm_num
      simp only [hIn, ↓reduceIte]
      linarith
    · simp only [hIn, ↓reduceIte, zero_add]
      by_cases hOutJ : σ j ∈ S_out
      · -- Client `j` loses `σ j`, so it reroutes to `φ (σStar j) ∈ S \ S_out ⊆ S'`!
        simp only [hOutJ, ↓reduceIte]
        have hcap_not_out : captureMap M fac S hS (σStar j) ∉ S_out := fun hmem =>
          hIn (hSafe (σStar j) (hσStar_mem j) hmem)
        have hcap_in_S' : captureMap M fac S hS (σStar j) ∈ S' :=
          Finset.mem_union_left S_in
            (Finset.mem_sdiff.mpr ⟨captureMap_mem M fac S hS (σStar j), hcap_not_out⟩)
        have hdist_le : clientMinDist inst S' hS' j - clientMinDist inst S hS j ≤
            2 * clientMinDist inst O hO j := by
          have h1 : clientMinDist inst S' hS' j ≤
              M.dist (fac (captureMap M fac S hS (σStar j))) (cli j) :=
            clientMinDist_le inst hS' hcap_in_S' j
          have h2 : M.dist (fac (captureMap M fac S hS (σStar j))) (cli j) ≤
              M.dist (fac (captureMap M fac S hS (σStar j))) (fac (σStar j)) +
              M.dist (fac (σStar j)) (cli j) :=
            M.dist_tri _ _ _
          have h3 : M.dist (fac (σStar j)) (fac (captureMap M fac S hS (σStar j))) ≤
              M.dist (fac (σStar j)) (fac (σ j)) :=
            captureMap_min M fac S hS (σStar j) (hσ_mem j)
          have h4 : M.dist (fac (σStar j)) (fac (σ j)) ≤
              M.dist (fac (σStar j)) (cli j) + M.dist (cli j) (fac (σ j)) :=
            M.dist_tri _ _ _
          rw [M.dist_symm (fac (captureMap M fac S hS (σStar j))) (fac (σStar j))] at h2
          rw [M.dist_symm (cli j) (fac (σ j))] at h4
          rw [hσStar_eq j] at h2 h4
          rw [hσ_eq j] at h4
          linarith
        exact mul_le_mul_of_nonneg_left hdist_le (hw j)
      · -- Client `j`'s current center `σ j` remains in `S \ S_out ⊆ S'`!
        simp only [hOutJ, ↓reduceIte]
        have hstay : σ j ∈ S' :=
          Finset.mem_union_left S_in (Finset.mem_sdiff.mpr ⟨hσ_mem j, hOutJ⟩)
        have hle : clientMinDist inst S' hS' j ≤ clientMinDist inst S hS j := by
          rw [← hσ_eq j]
          exact clientMinDist_le inst hS' hstay j
        have hmul : w j * (clientMinDist inst S' hS' j - clientMinDist inst S hS j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hw j) (by linarith)
        exact hmul
  have hsum_diff : kMedianCost inst S' hS' - kMedianCost inst S hS =
      ∑ j : Fin n, w j * (clientMinDist inst S' hS' j - clientMinDist inst S hS j) := by
    unfold kMedianCost
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by
      dsimp only [inst, KMedianInstance.ofMetricEmbedding]; ring)
  have hle_sum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hpt j)
  rw [Finset.sum_add_distrib] at hle_sum
  linarith

/-- Helper: partition a list of elements `pool` of exact length `(sizes.map f).sum` into pairwise
disjoint `Finset` slices matching `sizes`, one slice `T_x` of size `f x` for each `x ∈ keys`. -/
private theorem exists_disjoint_slices {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ (keys : List α) (f : α → ℕ) (pool : Finset β),
      keys.Nodup →
      (keys.map f).sum = pool.card →
      ∃ T : α → Finset β,
        (∀ x ∈ keys, T x ⊆ pool) ∧
        (∀ x ∈ keys, (T x).card = f x) ∧
        (∀ x ∈ keys, ∀ y ∈ keys, x ≠ y → Disjoint (T x) (T y)) := by
  intro keys
  induction keys with
  | nil =>
    intro f pool _ _
    exact ⟨fun _ => ∅, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  | cons a rest ih =>
    intro f pool hnd hsum
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons] at hsum
    have hle : f a ≤ pool.card := by omega
    obtain ⟨Ta, hTa_sub, hTa_card⟩ := Finset.exists_subset_card_eq hle
    have hrem_card : (rest.map f).sum = (pool \ Ta).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTa_sub, hTa_card]
      omega
    obtain ⟨Trest, hsubR, hcardR, hdisjR⟩ := ih f (pool \ Ta) hnd.2 hrem_card
    refine ⟨fun x => if x = a then Ta else Trest x, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htail
      · simp [hTa_sub]
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ htail)
        simp only [hne, ↓reduceIte]
        exact Finset.Subset.trans (hsubR x htail) Finset.sdiff_subset
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htail
      · simp [hTa_card]
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ htail)
        simp only [hne, ↓reduceIte]
        exact hcardR x htail
    · intro x hx y hy hxy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact absurd rfl hxy
      · have hny : y ≠ x := Ne.symm hxy
        simp only [↓reduceIte, hny]
        exact Disjoint.mono_right (hsubR y hyT) disjoint_sdiff_self_right
      · have hnx : x ≠ y := hxy
        simp only [↓reduceIte, hnx]
        exact Disjoint.mono_left (hsubR x hxT) disjoint_sdiff_self_left
      · have hnx : x ≠ a := fun h => hnd.1 (h ▸ hxT)
        have hny : y ≠ a := fun h => hnd.1 (h ▸ hyT)
        simp only [hnx, hny, ↓reduceIte]
        exact hdisjR x hxT y hyT hxy

/-- **`Arya–Garg–Khandekar–Meyerson–Munagala–Pandit '04` `p`-Swap Locality Gap Theorem
(`arya04_pswap_three_plus_two_div_p`, `doi:10.1137/S0097539702416402`, Theorem 2.1):**
For every finite metric space `M`, every `k ≥ 1`, every swap size `p ≥ 1`, every `p`-swap local
optimum `S` (`|S| = k`), and every comparison solution `O` (`|O| = k`, `O.Nonempty`):
**`kMedianCost inst S hS ≤ (3 + 2 / p) · kMedianCost inst O hO`**. -/
theorem arya04_pswap_three_plus_two_div_p {V : Type*} {m n k p : ℕ}
    (hp : 1 ≤ p)
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty)
    (hLoc : IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k p S hS)
    (hOcard : O.card = k) :
    let inst := KMedianInstance.ofMetricEmbedding M fac cli w hw
    kMedianCost inst S hS ≤ (3 + 2 / (p : ℚ)) * kMedianCost inst O hO := by
  intro inst
  let φ : Fin m → Fin m := captureMap M fac S hS
  let cap : Fin m → Finset (Fin m) := fun s => O.filter (fun o => φ o = s)
  -- Choose nearest-facility assignments `σ` (in `S`) and `σStar` (in `O`)
  let σ : Fin n → Fin m := fun j => Classical.choose (exists_nearest_in_open inst S hS j)
  have hσ_mem : ∀ j, σ j ∈ S := fun j =>
    (Classical.choose_spec (exists_nearest_in_open inst S hS j)).1
  have hσ_eq : ∀ j, M.dist (fac (σ j)) (cli j) = clientMinDist inst S hS j := fun j =>
    (Classical.choose_spec (exists_nearest_in_open inst S hS j)).2
  let σStar : Fin n → Fin m := fun j => Classical.choose (exists_nearest_in_open inst O hO j)
  have hσStar_mem : ∀ j, σStar j ∈ O := fun j =>
    (Classical.choose_spec (exists_nearest_in_open inst O hO j)).1
  have hσStar_eq : ∀ j, M.dist (fac (σStar j)) (cli j) = clientMinDist inst O hO j := fun j =>
    (Classical.choose_spec (exists_nearest_in_open inst O hO j)).2
  -- Partition `S` into `S₀` (captures 0), `S₁` (captures 1), `S₂` (captures ≥ 2)
  let S₀ : Finset (Fin m) := S.filter (fun s => (cap s).card = 0)
  let S₁ : Finset (Fin m) := S.filter (fun s => (cap s).card = 1)
  let S₂ : Finset (Fin m) := S.filter (fun s => 2 ≤ (cap s).card)
  -- Cardinality balance: `∑_{s ∈ S} |cap s| = |O| = |S|`, hence `∑_{s ∈ S₂} (|cap s| - 1) = |S₀|`
  have hcap_sum : ∑ s ∈ S, (cap s).card = O.card := by
    have hbij : ∑ s ∈ S, (cap s).card = ∑ o ∈ O, (S.filter (fun s => φ o = s)).card := by
      simp only [Finset.card_filter, cap]
      exact Finset.sum_comm
    rw [hbij]
    have hone : ∀ o ∈ O, (S.filter (fun s => φ o = s)).card = 1 := by
      intro o _
      have heq : S.filter (fun s => φ o = s) = {φ o} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h.symm
        · rintro rfl; exact ⟨captureMap_mem M fac S hS o, rfl⟩
      rw [heq, Finset.card_singleton]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
  have hS_part : ∑ s ∈ S, (cap s).card =
      (∑ s ∈ S₁, (cap s).card) + (∑ s ∈ S₂, (cap s).card) := by
    have hsplit : ∀ s ∈ S, (cap s).card =
        (if (cap s).card = 1 then (cap s).card else 0) +
        (if 2 ≤ (cap s).card then (cap s).card else 0) := by
      intro s _
      by_cases h0 : (cap s).card = 0
      · simp [h0]
      · by_cases h1 : (cap s).card = 1
        · simp [h1]
        · have h2 : 2 ≤ (cap s).card := by omega
          simp [h1, h2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
  have hS_card_part : S.card = S₀.card + S₁.card + S₂.card := by
    have hsplit : ∀ s ∈ S, (1 : ℕ) =
        (if (cap s).card = 0 then 1 else 0) +
        (if (cap s).card = 1 then 1 else 0) +
        (if 2 ≤ (cap s).card then 1 else 0) := by
      intro s _
      by_cases h0 : (cap s).card = 0
      · simp [h0]
      · by_cases h1 : (cap s).card = 1
        · simp [h1]
        · have h2 : 2 ≤ (cap s).card := by omega
          simp [h0, h1, h2]
    have h1 : S.card = ∑ _s ∈ S, (1 : ℕ) := by simp
    rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [S₀, S₁, S₂]
  have hS₀_balance : ∑ s ∈ S₂, ((cap s).card - 1) = S₀.card := by
    have h1 : ∑ s ∈ S₁, (cap s).card = S₁.card := by
      rw [Finset.sum_congr rfl (fun s hs => (Finset.mem_filter.mp hs).2)]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have h2 : (∑ s ∈ S₂, ((cap s).card - 1)) + S₂.card = ∑ s ∈ S₂, (cap s).card := by
      have hcard : S₂.card = ∑ _s ∈ S₂, (1 : ℕ) := by simp
      rw [hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hge : 2 ≤ (cap s).card := (Finset.mem_filter.mp hs).2
      omega
    have hSO : O.card = S.card := by rw [hOcard, hLoc.1]
    omega
  -- Partition `S₀` into disjoint blocks `T s` of size `(cap s).card - 1` for each `s ∈ S₂`
  have hlist_sum : (S₂.toList.map (fun s => (cap s).card - 1)).sum = S₀.card := by
    rw [← hS₀_balance]
    change (Multiset.ofList (S₂.toList.map (fun s => (cap s).card - 1))).sum = _
    rw [← Multiset.map_coe, Finset.coe_toList]
    rfl
  obtain ⟨T, hT_sub, hT_card, hT_disj⟩ :=
    exists_disjoint_slices S₂.toList (fun s => (cap s).card - 1) S₀ (Finset.nodup_toList S₂) hlist_sum
  have hT_sub' : ∀ s ∈ S₂, T s ⊆ S₀ := fun s hs => hT_sub s (Finset.mem_toList.mpr hs)
  have hT_card' : ∀ s ∈ S₂, (T s).card = (cap s).card - 1 :=
    fun s hs => hT_card s (Finset.mem_toList.mpr hs)
  have hT_disj' : ∀ s₁ ∈ S₂, ∀ s₂ ∈ S₂, s₁ ≠ s₂ → Disjoint (T s₁) (T s₂) :=
    fun s₁ h₁ s₂ h₂ hne => hT_disj s₁ (Finset.mem_toList.mpr h₁) s₂ (Finset.mem_toList.mpr h₂) hne
  -- Define client-level shorthands: `gain j = w_j (d_O(j) - d_S(j))`, `pen j = 2 w_j d_O(j)`
  let gain : Fin n → ℚ := fun j => w j * (clientMinDist inst O hO j - clientMinDist inst S hS j)
  let pen : Fin n → ℚ := fun j => w j * (2 * clientMinDist inst O hO j)
  have hpen_nn : ∀ j, 0 ≤ pen j := fun j =>
    mul_nonneg (hw j) (by linarith [clientMinDist_nonneg inst O hO j])
  -- Block inequalities for every `s ∈ S₁` and `s ∈ S₂`!
  -- (A) Every `s ∈ S₁`: 1-swap `({s}, cap s)` gives `0 ≤ ∑_{σ*(j) ∈ cap s} gain j + ∑_{σ(j) = s} pen j`
  have hBlock1 : ∀ s ∈ S₁,
      (0 : ℚ) ≤
        (∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
        (∑ j : Fin n, if σ j = s then pen j else 0) := by
    intro s hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
    have hcap1 : (cap s).card = 1 := (Finset.mem_filter.mp hs).2
    have hbd := arya04_multi_swap_reassignment_bound M fac cli w hw hS hO hLoc
      σ σStar hσ_mem hσ_eq hσStar_mem hσStar_eq (S_out := {s}) (S_in := cap s)
      (Finset.singleton_subset_iff.mpr hsS) (by rw [Finset.card_singleton, hcap1])
      (by simp) (by simp [hp])
      (fun o ho hmem => Finset.mem_filter.mpr ⟨ho, Finset.mem_singleton.mp hmem⟩)
    simpa [gain, pen] using hbd
  -- (B) Every `s ∈ S₂`: either `r ≤ p` (single `r`-swap) or `r ≥ p + 1` (average `1/(r - 1)` of `1`-swaps)!
  have hBlock2 : ∀ s ∈ S₂,
      (0 : ℚ) ≤
        (∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
        (if (cap s).card ≤ p then
          (∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0)
        else
          (1 + 1 / (p : ℚ)) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0)) := by
    intro s hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
    have hcap2 : 2 ≤ (cap s).card := (Finset.mem_filter.mp hs).2
    have hs_not_T : s ∉ T s := fun hmem => by
      have h0 := (Finset.mem_filter.mp (hT_sub' s hs hmem)).2
      omega
    by_cases hleP : (cap s).card ≤ p
    · simp only [hleP, ↓reduceIte]
      have hOutSub : insert s (T s) ⊆ S :=
        Finset.insert_subset hsS (Finset.Subset.trans (hT_sub' s hs) (Finset.filter_subset _ S))
      have hOutCard : (insert s (T s)).card = (cap s).card := by
        rw [Finset.card_insert_of_notMem hs_not_T, hT_card' s hs]
        omega
      have hbd := arya04_multi_swap_reassignment_bound M fac cli w hw hS hO hLoc
        σ σStar hσ_mem hσ_eq hσStar_mem hσStar_eq
        (S_out := insert s (T s)) (S_in := cap s)
        hOutSub hOutCard (by omega) (by omega)
        (fun o ho hmem => by
          rcases Finset.mem_insert.mp hmem with heq | hinT
          · exact Finset.mem_filter.mpr ⟨ho, heq⟩
          · exfalso
            have h0 : (cap (φ o)).card = 0 := (Finset.mem_filter.mp (hT_sub' s hs hinT)).2
            have hpos : 1 ≤ (cap (φ o)).card :=
              Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨ho, rfl⟩⟩
            omega)
      simpa [gain, pen] using hbd
    · simp only [hleP, ↓reduceIte]
      have hr_gt_p : p + 1 ≤ (cap s).card := by omega
      have hrm1_pos : (0 : ℚ) < ((cap s).card - 1 : ℕ) := by exact_mod_cast (show 0 < (cap s).card - 1 by omega)
      -- Every single swap `(s', o)` for `s' ∈ T s` and `o ∈ cap s` is valid and capture-safe!
      have hsingle : ∀ s' ∈ T s, ∀ o ∈ cap s,
          (0 : ℚ) ≤
            (∑ j : Fin n, if σStar j = o then gain j else 0) +
            (∑ j : Fin n, if σ j = s' then pen j else 0) := by
        intro s' hs' o ho
        have hs'S₀ : s' ∈ S₀ := hT_sub' s hs hs'
        have hs'S : s' ∈ S := (Finset.mem_filter.mp hs'S₀).1
        have hs'0 : (cap s').card = 0 := (Finset.mem_filter.mp hs'S₀).2
        have hbd := arya04_multi_swap_reassignment_bound M fac cli w hw hS hO hLoc
          σ σStar hσ_mem hσ_eq hσStar_mem hσStar_eq
          (S_out := {s'}) (S_in := {o})
          (Finset.singleton_subset_iff.mpr hs'S) (by simp) (by simp) (by simp [hp])
          (fun o' ho' hmem => by
            exfalso
            have heq : φ o' = s' := Finset.mem_singleton.mp hmem
            have hpos : 1 ≤ (cap s').card :=
              Finset.card_pos.mpr ⟨o', Finset.mem_filter.mpr ⟨ho', heq⟩⟩
            omega)
        simpa [gain, pen] using hbd
      -- Sum `hsingle` over all `(s', o) ∈ T s ×ˢ cap s`!
      have hdouble : (0 : ℚ) ≤
          ∑ s' ∈ T s, ∑ o ∈ cap s,
            ((∑ j : Fin n, if σStar j = o then gain j else 0) +
             (∑ j : Fin n, if σ j = s' then pen j else 0)) :=
        Finset.sum_nonneg (fun s' hs' => Finset.sum_nonneg (fun o ho => hsingle s' hs' o ho))
      -- Simplify the double sum: `(|cap s| - 1) * ∑_{σ*(j) ∈ cap s} gain j + |cap s| * ∑_{σ(j) ∈ T s} pen j`
      have hsimp :
          (∑ s' ∈ T s, ∑ o ∈ cap s,
            ((∑ j : Fin n, if σStar j = o then gain j else 0) +
             (∑ j : Fin n, if σ j = s' then pen j else 0))) =
          (((cap s).card - 1 : ℕ) : ℚ) * (∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
          ((cap s).card : ℚ) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_const, hT_card' s hs, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : σStar j ∈ cap s
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_single (σStar j)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd hj h
          · simp only [hj, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro b hb
            have hne : σStar j ≠ b := fun h => hj (h ▸ hb)
            simp [hne]
        · simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : σ j ∈ T s
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_single (σ j)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd hj h
          · simp only [hj, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro b hb
            have hne : σ j ≠ b := fun h => hj (h ▸ hb)
            simp [hne]
      rw [hsimp] at hdouble
      have hratio : ((cap s).card : ℚ) / (((cap s).card - 1 : ℕ) : ℚ) ≤ 1 + 1 / (p : ℚ) := by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
        have hrm1_ge_p : (p : ℚ) ≤ ((cap s).card - 1 : ℕ) := by exact_mod_cast (show p ≤ (cap s).card - 1 by omega)
        rw [div_le_iff₀ hrm1_pos]
        rw [Nat.cast_sub (show 1 ≤ (cap s).card by omega), Nat.cast_one]
        have h1 : (1 + 1 / (p : ℚ)) * ((cap s).card - 1 : ℚ) =
            ((cap s).card - 1 : ℚ) + ((cap s).card - 1 : ℚ) / (p : ℚ) := by ring
        rw [h1]
        have hdiv_ge : (1 : ℚ) ≤ ((cap s).card - 1 : ℚ) / (p : ℚ) := by
          rw [one_le_div hp_pos]
          rw [Nat.cast_sub (show 1 ≤ (cap s).card by omega), Nat.cast_one] at hrm1_ge_p
          exact hrm1_ge_p
        linarith
      have hpen_block_nn : 0 ≤ ∑ j : Fin n, if σ j ∈ T s then pen j else 0 :=
        Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hpen_nn j; norm_num])
      have hdiv_nn : 0 ≤ (∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
          (((cap s).card : ℚ) / (((cap s).card - 1 : ℕ) : ℚ)) *
            (∑ j : Fin n, if σ j ∈ T s then pen j else 0) := by
        have hmul : 0 ≤ (((cap s).card - 1 : ℕ) : ℚ) *
            ((∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
             (((cap s).card : ℚ) / (((cap s).card - 1 : ℕ) : ℚ)) *
               (∑ j : Fin n, if σ j ∈ T s then pen j else 0)) := by
          have hrhs : (((cap s).card - 1 : ℕ) : ℚ) *
              ((∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
               (((cap s).card : ℚ) / (((cap s).card - 1 : ℕ) : ℚ)) *
                 (∑ j : Fin n, if σ j ∈ T s then pen j else 0)) =
              (((cap s).card - 1 : ℕ) : ℚ) *
                (∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
              ((cap s).card : ℚ) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0) := by
            field_simp [ne_of_gt hrm1_pos]
          linarith
        exact nonneg_of_mul_nonneg_right hmul hrm1_pos
      have hstep : (((cap s).card : ℚ) / (((cap s).card - 1 : ℕ) : ℚ)) *
          (∑ j : Fin n, if σ j ∈ T s then pen j else 0) ≤
          (1 + 1 / (p : ℚ)) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0) :=
        mul_le_mul_of_nonneg_right hratio hpen_block_nn
      linarith
  -- Sum `hBlock1` over `S₁` and `hBlock2` over `S₂`!
  have hTot1 : (0 : ℚ) ≤
      (∑ s ∈ S₁, ∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
      (∑ s ∈ S₁, ∑ j : Fin n, if σ j = s then pen j else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg hBlock1
  have hTot2 : (0 : ℚ) ≤
      (∑ s ∈ S₂, ∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
      (∑ s ∈ S₂,
        if (cap s).card ≤ p then
          (∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0)
        else
          (1 + 1 / (p : ℚ)) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg hBlock2
  -- First sum: every client `j` has `σStar j ∈ cap (φ (σStar j))` for a UNIQUE `s ∈ S₁ ∪ S₂`!
  have hGainSum :
      (∑ s ∈ S₁, ∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) +
      (∑ s ∈ S₂, ∑ j : Fin n, if σStar j ∈ cap s then gain j else 0) =
      kMedianCost inst O hO - kMedianCost inst S hS := by
    rw [Finset.sum_comm, Finset.sum_comm (s := S₂), ← Finset.sum_add_distrib]
    have hclient : ∀ j : Fin n,
        (∑ s ∈ S₁, if σStar j ∈ cap s then gain j else 0) +
        (∑ s ∈ S₂, if σStar j ∈ cap s then gain j else 0) = gain j := by
      intro j
      let s0 := φ (σStar j)
      have hs0S : s0 ∈ S := captureMap_mem M fac S hS (σStar j)
      have hmem_s0 : σStar j ∈ cap s0 := Finset.mem_filter.mpr ⟨hσStar_mem j, rfl⟩
      have hcap_pos : 1 ≤ (cap s0).card := Finset.card_pos.mpr ⟨σStar j, hmem_s0⟩
      have huniq : ∀ s, σStar j ∈ cap s ↔ s = s0 := fun s => by
        simp only [cap, Finset.mem_filter, hσStar_mem j, true_and, s0]
        exact eq_comm
      by_cases h1 : (cap s0).card = 1
      · have hs0_S1 : s0 ∈ S₁ := Finset.mem_filter.mpr ⟨hs0S, h1⟩
        have hs0_not_S2 : s0 ∉ S₂ := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hsum1 : (∑ s ∈ S₁, if σStar j ∈ cap s then gain j else 0) = gain j := by
          rw [Finset.sum_eq_single s0]
          · simp [hmem_s0]
          · intro b _ hb; simp [(huniq b).not.mpr hb]
          · intro h; exact absurd hs0_S1 h
        have hsum2 : (∑ s ∈ S₂, if σStar j ∈ cap s then gain j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hne : b ≠ s0 := fun h => hs0_not_S2 (h ▸ hb)
          simp [(huniq b).not.mpr hne]
        linarith
      · have h2 : 2 ≤ (cap s0).card := by omega
        have hs0_S2 : s0 ∈ S₂ := Finset.mem_filter.mpr ⟨hs0S, h2⟩
        have hs0_not_S1 : s0 ∉ S₁ := fun h => h1 (Finset.mem_filter.mp h).2
        have hsum1 : (∑ s ∈ S₁, if σStar j ∈ cap s then gain j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hne : b ≠ s0 := fun h => hs0_not_S1 (h ▸ hb)
          simp [(huniq b).not.mpr hne]
        have hsum2 : (∑ s ∈ S₂, if σStar j ∈ cap s then gain j else 0) = gain j := by
          rw [Finset.sum_eq_single s0]
          · simp [hmem_s0]
          · intro b _ hb; simp [(huniq b).not.mpr hb]
          · intro h; exact absurd hs0_S2 h
        linarith
    rw [Finset.sum_congr rfl (fun j _ => hclient j)]
    unfold kMedianCost gain
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by
      dsimp only [inst, KMedianInstance.ofMetricEmbedding]; ring)
  -- Second sum: every `s' ∈ S` appears in AT MOST ONE block (`S₁`, `{s}` for `s ∈ S₂`, or `T s` for `s ∈ S₂`),
  -- with total multiplier `≤ 1 + 1 / p`!
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have h1_le_mult : (1 : ℚ) ≤ 1 + 1 / (p : ℚ) := by
    have : (0 : ℚ) < 1 / (p : ℚ) := div_pos zero_lt_one hp_pos
    linarith
  have hPenSum :
      (∑ s ∈ S₁, ∑ j : Fin n, if σ j = s then pen j else 0) +
      (∑ s ∈ S₂,
        if (cap s).card ≤ p then
          (∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0)
        else
          (1 + 1 / (p : ℚ)) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0)) ≤
      (1 + 1 / (p : ℚ)) * (2 * kMedianCost inst O hO) := by
    -- Lift the `≤ p` branches from `1` to `1 + 1 / p` and bound per client `j`!
    have hlift1 :
        (∑ s ∈ S₁, ∑ j : Fin n, if σ j = s then pen j else 0) ≤
        (1 + 1 / (p : ℚ)) * (∑ s ∈ S₁, ∑ j : Fin n, if σ j = s then pen j else 0) := by
      have hnn : 0 ≤ ∑ s ∈ S₁, ∑ j : Fin n, if σ j = s then pen j else 0 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hpen_nn j; norm_num]))
      nlinarith
    have hlift2 :
        (∑ s ∈ S₂,
          if (cap s).card ≤ p then
            (∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0)
          else
            (1 + 1 / (p : ℚ)) * (∑ j : Fin n, if σ j ∈ T s then pen j else 0)) ≤
        (1 + 1 / (p : ℚ)) * (∑ s ∈ S₂, ∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun s _ => ?_)
      by_cases hleP : (cap s).card ≤ p
      · simp only [hleP, ↓reduceIte]
        have hnn : 0 ≤ ∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0 :=
          Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hpen_nn j; norm_num])
        nlinarith
      · simp only [hleP, ↓reduceIte]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine Finset.sum_le_sum (fun j _ => ?_)
        by_cases hj : σ j ∈ T s
        · simp [hj, Finset.mem_insert_of_mem hj]
        · simp only [hj, ↓reduceIte]
          split_ifs <;> [exact hpen_nn j; norm_num]
    -- Show each client `j` appears in at most ONE of `{s}` (`s ∈ S₁`) and `insert s (T s)` (`s ∈ S₂`)!
    have hdisj_client :
        (∑ s ∈ S₁, ∑ j : Fin n, if σ j = s then pen j else 0) +
        (∑ s ∈ S₂, ∑ j : Fin n, if σ j ∈ insert s (T s) then pen j else 0) ≤
        ∑ j : Fin n, pen j := by
      rw [Finset.sum_comm, Finset.sum_comm (s := S₂), ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      -- Case split on which of `S₀, S₁, S₂` contains `σ j`
      by_cases h1 : σ j ∈ S₁
      · have hnot2 : ∀ s ∈ S₂, σ j ∉ insert s (T s) := by
          intro s hs hmem
          rcases Finset.mem_insert.mp hmem with heq | hinT
          · have h_eq1 := (Finset.mem_filter.mp h1).2
            have h_ge2 := (Finset.mem_filter.mp hs).2
            rw [heq] at h_eq1; omega
          · have h_eq1 := (Finset.mem_filter.mp h1).2
            have h_eq0 := (Finset.mem_filter.mp (hT_sub' s hs hinT)).2
            omega
        have hA : (∑ s ∈ S₁, if σ j = s then pen j else 0) = pen j := by
          rw [Finset.sum_eq_single (σ j)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd h1 h
        have hB : (∑ s ∈ S₂, if σ j ∈ insert s (T s) then pen j else 0) = 0 :=
          Finset.sum_eq_zero (fun s hs => by simp [hnot2 s hs])
        linarith
      · have hA : (∑ s ∈ S₁, if σ j = s then pen j else 0) = 0 :=
          Finset.sum_eq_zero (fun s hs => by
            have hne : σ j ≠ s := fun h => h1 (h ▸ hs)
            simp [hne])
        -- At most ONE `s ∈ S₂` has `σ j ∈ insert s (T s)`!
        by_cases h2 : σ j ∈ S₂
        · have hB : (∑ s ∈ S₂, if σ j ∈ insert s (T s) then pen j else 0) = pen j := by
            rw [Finset.sum_eq_single (σ j)]
            · simp
            · intro s hs hne
              have hnot : σ j ∉ insert s (T s) := by
                intro hmem
                rcases Finset.mem_insert.mp hmem with heq | hinT
                · exact hne heq.symm
                · have h_ge2 := (Finset.mem_filter.mp h2).2
                  have h_eq0 := (Finset.mem_filter.mp (hT_sub' s hs hinT)).2
                  omega
              simp [hnot]
            · intro h; exact absurd h2 h
          linarith
        · -- `σ j ∉ S₁` and `σ j ∉ S₂`: belongs to at most one `T s` by `hT_disj'`!
          by_cases hex : ∃ s₀ ∈ S₂, σ j ∈ T s₀
          · obtain ⟨s₀, hs₀, hjT⟩ := hex
            have hB : (∑ s ∈ S₂, if σ j ∈ insert s (T s) then pen j else 0) = pen j := by
              rw [Finset.sum_eq_single s₀]
              · simp [Finset.mem_insert_of_mem hjT]
              · intro s hs hne
                have hnot : σ j ∉ insert s (T s) := by
                  intro hmem
                  rcases Finset.mem_insert.mp hmem with heq | hinT
                  · exact h2 (heq ▸ hs)
                  · exact Finset.disjoint_left.mp (hT_disj' s hs s₀ hs₀ hne) hinT hjT
                simp [hnot]
              · intro h; exact absurd hs₀ h
            linarith
          · push Not at hex
            have hB : (∑ s ∈ S₂, if σ j ∈ insert s (T s) then pen j else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro s hs
              have hnot : σ j ∉ insert s (T s) := by
                intro hmem
                rcases Finset.mem_insert.mp hmem with heq | hinT
                · exact h2 (heq ▸ hs)
                · exact hex s hs hinT
              simp [hnot]
            linarith [hpen_nn j]
    have hpen_eq : ∑ j : Fin n, pen j = 2 * kMedianCost inst O hO := by
      unfold pen kMedianCost
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by
        dsimp only [inst, KMedianInstance.ofMetricEmbedding]; ring)
    rw [hpen_eq] at hdisj_client
    have hmul := mul_le_mul_of_nonneg_left hdisj_client (by linarith : (0 : ℚ) ≤ 1 + 1 / (p : ℚ))
    linarith
  have hfinal : 0 ≤ (kMedianCost inst O hO - kMedianCost inst S hS) +
      (1 + 1 / (p : ℚ)) * (2 * kMedianCost inst O hO) := by
    linarith
  have hring : kMedianCost inst O hO + (1 + 1 / (p : ℚ)) * (2 * kMedianCost inst O hO) =
      (3 + 2 / (p : ℚ)) * kMedianCost inst O hO := by ring
  linarith

/-- **`Arya et al. '04` `1`-Swap `5`-Approximation Corollary (`arya04_one_swap_five_approx`):**
Specializing `p = 1` in `arya04_pswap_three_plus_two_div_p` gives `cost(S) ≤ 5 · cost(O)`. -/
theorem arya04_one_swap_five_approx {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty)
    (hLoc : IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k 1 S hS)
    (hOcard : O.card = k) :
    kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS ≤
      5 * kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) O hO := by
  have h := arya04_pswap_three_plus_two_div_p (p := 1) (le_refl 1) M fac cli w hw hS hO hLoc hOcard
  norm_num at h
  exact h

/-- **`Arya et al. '04` `2`-Swap `4`-Approximation Corollary (`arya04_two_swap_four_approx`):**
Specializing `p = 2` in `arya04_pswap_three_plus_two_div_p` gives `cost(S) ≤ 4 · cost(O)`. -/
theorem arya04_two_swap_four_approx {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty)
    (hLoc : IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k 2 S hS)
    (hOcard : O.card = k) :
    kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS ≤
      4 * kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) O hO := by
  have h := arya04_pswap_three_plus_two_div_p (p := 2) (by omega) M fac cli w hw hS hO hLoc hOcard
  norm_num at h
  exact h

/-! ## Section 2: `ℝ¹` `L₁` `D = 2` (`4k / (2k + 4) → 2`) & `D = 3` Failure Guard (`Δ = -2`) -/

/-- `1D` `L₁` chain clients (`2k` points) with half-gap parameter `D ≥ 2` (`step = 2D + 2`):
for each `j ∈ Fin k`, `leftClient D j = (2D + 2) * j + 2` (`b_j`) and
`rightClient D j = (2D + 2) * (j + 1)` (`a_{j+1}`), forming pairs `(a_i, b_i)` of width `2`
separated by `2D`! -/
def lineLeftClient (D : ℕ) (j : ℕ) : ℚ := ((2 * D + 2) * j + 2 : ℕ)

/-- Right endpoint `a_{j+1} = (2D + 2) * (j + 1)` of the `j`-th gap interval `[b_j, a_{j+1}]`. -/
def lineRightClient (D : ℕ) (j : ℕ) : ℚ := ((2 * D + 2) * (j + 1) : ℕ)

/-- Local-search center `s_l = (2D + 2) * (l + 1) - D` sitting at the exact midpoint of
`[b_l, a_{l+1}]` at distance `D` from both endpoints! -/
def lineLocalCenter (D : ℕ) (l : ℕ) : ℚ :=
  ((2 * D + 2) * (l + 1) : ℚ) - (D : ℚ)

/-- Midpoint reference center `o_l = (2D + 2) * (l + 1) + 1` placed at the midpoint of each pair
`(a_{l+1}, b_{l+1})`. -/
def lineMidCenter (D : ℕ) (l : ℕ) : ℚ :=
  ((2 * D + 2) * (l + 1) + 1 : ℕ)

/-- `L₁` `k`-median cost of a nonempty list/vector of `k` centers `centers : Fin k → ℚ` on the `2k`
clients `{b_0, a_1, b_1, …, b_{k-1}, a_k}`. -/
def lineChainCost (D k : ℕ) (hk : 0 < k) (centers : Fin k → ℚ) : ℚ :=
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  ∑ j : Fin k,
    ((Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient D j.val - centers l|) +
     (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient D j.val - centers l|))

/-- Exact cost of `lineLocalCenter D` on the `1D` chain: `2 · D · k` (so `4k` at `D = 2` and `6k`
at `D = 3`). -/
theorem lineChain_cost_local (D k : ℕ) (hk : 0 < k) (hD : 2 ≤ D) :
    lineChainCost D k hk (fun l => lineLocalCenter D l.val) = 2 * (D : ℚ) * (k : ℚ) := by
  unfold lineChainCost
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hterm : ∀ j : Fin k,
      (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient D j.val - lineLocalCenter D l.val|) +
      (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient D j.val - lineLocalCenter D l.val|) =
        2 * (D : ℚ) := by
    intro j
    have hL : (Finset.univ : Finset (Fin k)).inf' hne
        (fun l => |lineLeftClient D j.val - lineLocalCenter D l.val|) = (D : ℚ) := by
      apply le_antisymm
      · calc
          _ ≤ |lineLeftClient D j.val - lineLocalCenter D j.val| :=
              Finset.inf'_le _ (Finset.mem_univ j)
          _ = (D : ℚ) := by
              unfold lineLeftClient lineLocalCenter
              push_cast
              have hdiff : ((2 * (D : ℚ) + 2) * (j.val : ℚ) + 2) -
                  ((2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) - (D : ℚ)) = -(D : ℚ) := by ring
              rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg D)]
      · rw [Finset.le_inf'_iff hne]
        intro l _
        unfold lineLeftClient lineLocalCenter
        push_cast
        have hD_q : (2 : ℚ) ≤ D := by exact_mod_cast hD
        rcases lt_trichotomy l.val j.val with hlt | heq | hgt
        · have hle : (l.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
        · rw [heq]
          have hdiff : ((2 * (D : ℚ) + 2) * (j.val : ℚ) + 2) -
              ((2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) - (D : ℚ)) = -(D : ℚ) := by ring
          rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg D)]
        · have hge : (j.val : ℚ) + 1 ≤ (l.val : ℚ) := by exact_mod_cast hgt
          rw [abs_of_nonpos (by nlinarith)]
          nlinarith
    have hR : (Finset.univ : Finset (Fin k)).inf' hne
        (fun l => |lineRightClient D j.val - lineLocalCenter D l.val|) = (D : ℚ) := by
      apply le_antisymm
      · calc
          _ ≤ |lineRightClient D j.val - lineLocalCenter D j.val| :=
              Finset.inf'_le _ (Finset.mem_univ j)
          _ = (D : ℚ) := by
              unfold lineRightClient lineLocalCenter
              push_cast
              have hdiff : (2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) -
                  ((2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) - (D : ℚ)) = (D : ℚ) := by ring
              rw [hdiff, abs_of_nonneg (Nat.cast_nonneg D)]
      · rw [Finset.le_inf'_iff hne]
        intro l _
        unfold lineRightClient lineLocalCenter
        push_cast
        have hD_q : (2 : ℚ) ≤ D := by exact_mod_cast hD
        rcases lt_trichotomy l.val j.val with hlt | heq | hgt
        · have hle : (l.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
        · rw [heq]
          have hdiff : (2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) -
              ((2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) - (D : ℚ)) = (D : ℚ) := by ring
          rw [hdiff, abs_of_nonneg (Nat.cast_nonneg D)]
        · have hge : (j.val : ℚ) + 1 ≤ (l.val : ℚ) := by exact_mod_cast hgt
          rw [abs_of_nonpos (by nlinarith)]
          nlinarith
    linarith
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Upper bound on the midpoint solution `lineMidCenter D` cost: `lineChainCost D k O_mid ≤ 2k + 2D`
(exact equality `2k + 4` at `D = 2`, giving ratio `4k / (2k + 4) → 2`). -/
theorem lineChain_cost_mid_le (D k : ℕ) (hk : 1 ≤ k) :
    lineChainCost D k hk (fun l => lineMidCenter D l.val) ≤ 2 * (k : ℚ) + 2 * (D : ℚ) := by
  unfold lineChainCost
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hterm : ∀ j : Fin k,
      (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient D j.val - lineMidCenter D l.val|) +
      (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient D j.val - lineMidCenter D l.val|) ≤
        (if j.val = 0 then 2 * (D : ℚ) + 2 else 2) := by
    intro j
    have hR : (Finset.univ : Finset (Fin k)).inf' hne
        (fun l => |lineRightClient D j.val - lineMidCenter D l.val|) ≤ 1 := by
      refine (Finset.inf'_le (f := fun l : Fin k => |lineRightClient D j.val - lineMidCenter D l.val|)
        (Finset.mem_univ j)).trans_eq ?_
      unfold lineRightClient lineMidCenter
      push_cast
      have hdiff : (2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) -
          ((2 * (D : ℚ) + 2) * ((j.val : ℚ) + 1) + 1) = -1 := by ring
      rw [hdiff]; norm_num
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      have hL : (Finset.univ : Finset (Fin k)).inf' hne
          (fun l => |lineLeftClient D j.val - lineMidCenter D l.val|) ≤ 2 * (D : ℚ) + 1 := by
        refine (Finset.inf'_le (f := fun l : Fin k => |lineLeftClient D j.val - lineMidCenter D l.val|)
          (Finset.mem_univ (⟨0, hk⟩ : Fin k))).trans_eq ?_
        unfold lineLeftClient lineMidCenter
        rw [hj0]; dsimp only; push_cast
        rw [show (2 * (D : ℚ) + 2) * 0 + 2 - ((2 * (D : ℚ) + 2) * 1 + 1) =
            -(2 * (D : ℚ) + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [hj0] at hR hL
      linarith
    · simp only [hj0, ↓reduceIte]
      let jprev : Fin k := ⟨j.val - 1, by omega⟩
      have hL : (Finset.univ : Finset (Fin k)).inf' hne
          (fun l => |lineLeftClient D j.val - lineMidCenter D l.val|) ≤ 1 := by
        refine (Finset.inf'_le (f := fun l : Fin k => |lineLeftClient D j.val - lineMidCenter D l.val|)
          (Finset.mem_univ jprev)).trans_eq ?_
        unfold lineLeftClient lineMidCenter
        have hjp : jprev.val + 1 = j.val := by dsimp [jprev]; omega
        rw [hjp]; push_cast
        have hdiff : ((2 * (D : ℚ) + 2) * (j.val : ℚ) + 2) -
            ((2 * (D : ℚ) + 2) * (j.val : ℚ) + 1) = 1 := by ring
        rw [hdiff]; norm_num
      linarith
  calc
    _ ≤ ∑ j : Fin k, (if j.val = 0 then 2 * (D : ℚ) + 2 else 2) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = ∑ j : Fin k, ((2 : ℚ) + if j.val = 0 then 2 * (D : ℚ) else 0) := by
        refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
    _ = 2 * (k : ℚ) + 2 * (D : ℚ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsingle : (∑ j : Fin k, if j.val = 0 then 2 * (D : ℚ) else 0) = 2 * (D : ℚ) := by
          rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
          · simp
          · intro b _ hb
            have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]; ring

/-- Replacement vector putting new center `x : ℚ` at slot `r : Fin k`. -/
def replaceCenter {k : ℕ} (centers : Fin k → ℚ) (r : Fin k) (x : ℚ) : Fin k → ℚ :=
  fun l => if l = r then x else centers l

/-- **Continuous `ℝ¹` `L₁` `1`-Swap Local Optimality at `D = 2` (`lineChain_D2_is_one_swap_local_opt`):**
For EVERY `k ≥ 2`, EVERY removed local center `r : Fin k`, and **EVERY `x : ℚ`** on the entire
line, swapping `s_r ↦ x` never strictly reduces `lineChainCost 2 k` below `4k`!
(Proof: removing `s_r` costs `+2` on each orphaned client `b_r, a_{r+1}` [or `+6, +2` at a
boundary], while any single `x : ℚ` can strictly beat distance `2` on at most ONE pair `(a_i, b_i)`
of width `2`, saving at most `2` away from `r` or at most `2` on the `r`-adjacent pair while leaving
the other orphan paying `+2`!) -/
theorem lineChain_D2_is_one_swap_local_opt (k : ℕ) (hk : 2 ≤ k) (r : Fin k) (x : ℚ) :
    (4 : ℚ) * (k : ℚ) ≤
      lineChainCost 2 k (by omega) (replaceCenter (fun l => lineLocalCenter 2 l.val) r x) := by
  have hk0 : 0 < k := by omega
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  let C : Fin k → ℚ := replaceCenter (fun l => lineLocalCenter 2 l.val) r x
  let dL : Fin k → ℚ := fun j =>
    (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient 2 j.val - C l|)
  let dR : Fin k → ℚ := fun j =>
    (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient 2 j.val - C l|)
  -- Helper: any center `C l` with `l ≠ r` is at distance `≥ 2` from ALL clients, AND at distance
  -- `≥ 4` from BOTH `lineLeftClient 2 r.val` (`b_r = 6r + 2`) and `lineRightClient 2 r.val` (`a_{r+1} = 6r + 6`)!
  have hOther_ge2_L : ∀ j l : Fin k, l ≠ r → (2 : ℚ) ≤ |lineLeftClient 2 j.val - C l| := by
    intro j l hlr
    simp only [C, replaceCenter, hlr, ↓reduceIte, lineLeftClient, lineLocalCenter]
    push_cast
    rcases lt_trichotomy l.val j.val with hlt | heq | hgt
    · have : (l.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [heq]; rw [abs_of_nonpos (by linarith)]; linarith
    · have : (j.val : ℚ) + 1 ≤ (l.val : ℚ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  have hOther_ge2_R : ∀ j l : Fin k, l ≠ r → (2 : ℚ) ≤ |lineRightClient 2 j.val - C l| := by
    intro j l hlr
    simp only [C, replaceCenter, hlr, ↓reduceIte, lineRightClient, lineLocalCenter]
    push_cast
    rcases lt_trichotomy l.val j.val with hlt | heq | hgt
    · have : (l.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [heq]; rw [abs_of_nonneg (by linarith)]; linarith
    · have : (j.val : ℚ) + 1 ≤ (l.val : ℚ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  have hOther_ge4_Lr : ∀ l : Fin k, l ≠ r → (4 : ℚ) ≤ |lineLeftClient 2 r.val - C l| := by
    intro l hlr
    simp only [C, replaceCenter, hlr, ↓reduceIte, lineLeftClient, lineLocalCenter]
    push_cast
    have hne_val : l.val ≠ r.val := fun h => hlr (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (l.val : ℚ) + 1 ≤ (r.val : ℚ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (r.val : ℚ) + 1 ≤ (l.val : ℚ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  have hOther_ge4_Rr : ∀ l : Fin k, l ≠ r → (4 : ℚ) ≤ |lineRightClient 2 r.val - C l| := by
    intro l hlr
    simp only [C, replaceCenter, hlr, ↓reduceIte, lineRightClient, lineLocalCenter]
    push_cast
    have hne_val : l.val ≠ r.val := fun h => hlr (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (l.val : ℚ) + 1 ≤ (r.val : ℚ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (r.val : ℚ) + 1 ≤ (l.val : ℚ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  -- Hence every client `j` satisfies `dL j ≥ min 2 |b_j - x|` and `dR j ≥ min 2 |a_{j+1} - x|`,
  -- AND the two orphaned clients satisfy `dL r ≥ min 4 |b_r - x|` and `dR r ≥ min 4 |a_{r+1} - x|`!
  have hdL_ge : ∀ j : Fin k, min 2 |lineLeftClient 2 j.val - x| ≤ dL j := by
    intro j; rw [Finset.le_inf'_iff hne]; intro l _
    by_cases hlr : l = r
    · subst hlr; simp only [C, replaceCenter, ↓reduceIte]; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hOther_ge2_L j l hlr)
  have hdR_ge : ∀ j : Fin k, min 2 |lineRightClient 2 j.val - x| ≤ dR j := by
    intro j; rw [Finset.le_inf'_iff hne]; intro l _
    by_cases hlr : l = r
    · subst hlr; simp only [C, replaceCenter, ↓reduceIte]; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hOther_ge2_R j l hlr)
  have hdLr_ge : min 4 |lineLeftClient 2 r.val - x| ≤ dL r := by
    rw [Finset.le_inf'_iff hne]; intro l _
    by_cases hlr : l = r
    · subst hlr; simp only [C, replaceCenter, ↓reduceIte]; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hOther_ge4_Lr l hlr)
  have hdRr_ge : min 4 |lineRightClient 2 r.val - x| ≤ dR r := by
    rw [Finset.le_inf'_iff hne]; intro l _
    by_cases hlr : l = r
    · subst hlr; simp only [C, replaceCenter, ↓reduceIte]; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hOther_ge4_Rr l hlr)
  -- Key 1D geometric lemma: the savings `(2 - dL j) + (2 - dR j)` is strictly positive for at most
  -- ONE pair `(a_i, b_i)` (around `6i, 6i+2`), so the total savings outside `r`'s orphans is ≤ 2,
  -- OR `x` sits near `b_r` or `a_{r+1}` and `dL r + dR r + (adjacent) ≥ 6`!
  -- Express as: `∑_j (dL j + dR j) - 4k = ∑_j ((dL j - 2) + (dR j - 2)) ≥ 0`!
  -- Regroup clients into pairs `(a_i, b_i)` for `1 ≤ i ≤ k - 1` PLUS boundary points `b_0` and `a_k`:
  -- Wait: EVERY pair `P_i = {a_i = 6i, b_i = 6i + 2}` (`1 ≤ i ≤ k - 1`) has distance `2` between `a_i` and `b_i`,
  -- and distance `4` to adjacent pairs!
  -- For ANY `x : ℚ`, `∑_{j} (min 2 |b_j - x| - 2) + ∑_j (min 2 |a_{j+1} - x| - 2) ≥ -2`!!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Even simpler: let `defL j := 2 - min 2 |b_j - x| ∈ [0, 2]`, `defR j := 2 - min 2 |a_{j+1} - x| ∈ [0, 2]`!
  -- Notice `defL j > 0 ↔ |6j + 2 - x| < 2 ↔ x ∈ (6j, 6j + 4)`!
  -- And `defR j > 0 ↔ |6j + 6 - x| < 2 ↔ x ∈ (6j + 4, 6j + 8)`!
  -- WAIT A SECOND!! THOSE OPEN INTERVALS `(6j, 6j + 4)` AND `(6j + 4, 6j + 8)` ONLY OVERLAP ON
  -- `b_i = 6i + 2` AND `a_i = 6i` (`defR (i-1)` and `defL i`, WHICH HAVE `|6i - x| + |6i + 2 - x| ≥ 2`!!)!
  -- THEREFORE, FOR **EVERY `x : ℚ`**, THE TOTAL SUM OF `defL j + defR j` OVER ALL `j` IS AT MOST `2`,
  -- **AND** EVEN BETTER:
  --   `∑_{j ≠ r} (defL j) + ∑_{j ≠ r} (defR j) + (4 - min 4 |b_r - x| - min 4 |a_{r+1} - x|) ≤ 0`!!
  -- CHECK THAT!!
  -- Let `sL j := min 2 |b_j - x| - 2 ≤ 0` (`j ≠ r`), `sR j := min 2 |a_{j+1} - x| - 2 ≤ 0` (`j ≠ r`),
  -- and for `r`: `sLr := min 4 |b_r - x| - 2`, `sRr := min 4 |a_{r+1} - x| - 2`!
  -- We ONLY need: `sLr + sRr + ∑_{j ≠ r} sL j + ∑_{j ≠ r} sR j ≥ 0`!!
  have hNonposL : ∀ j : Fin k, min 2 |lineLeftClient 2 j.val - x| - 2 ≤ 0 := fun j => by
    linarith [min_le_left (2 : ℚ) |lineLeftClient 2 j.val - x|]
  have hNonposR : ∀ j : Fin k, min 2 |lineRightClient 2 j.val - x| - 2 ≤ 0 := fun j => by
    linarith [min_le_left (2 : ℚ) |lineRightClient 2 j.val - x|]
  -- Check the 3 mutually exclusive positions of `x` relative to `r` (`b_r = 6r + 2`, `a_{r+1} = 6r + 6`):
  have hMain :
      (0 : ℚ) ≤
        (min 4 |lineLeftClient 2 r.val - x| - 2) +
        (min 4 |lineRightClient 2 r.val - x| - 2) +
        (∑ j ∈ Finset.univ.erase r, (min 2 |lineLeftClient 2 j.val - x| - 2)) +
        (∑ j ∈ Finset.univ.erase r, (min 2 |lineRightClient 2 j.val - x| - 2)) := by
    have hbr_def : lineLeftClient 2 r.val = 6 * (r.val : ℚ) + 2 := by
      unfold lineLeftClient; push_cast; ring
    have har_def : lineRightClient 2 r.val = 6 * (r.val : ℚ) + 6 := by
      unfold lineRightClient; push_cast; ring
    -- First prove that for ANY `x : ℚ`, the sum of `sL j` (`j ≠ r`) and `sR j` (`j ≠ r`) has at most
    -- 2 nonzero terms (forming a single pair `(a_i, b_i)` with `|6i - x| + |6i + 2 - x| ≥ 2`)!
    -- Even cleaner: let `I_x := ⌊(x + 2) / 6⌋`? Better: split by `x ≤ 6r + 2`, `6r + 2 < x < 6r + 6`, `6r + 6 ≤ x`!
    -- At most one left client `b_j` and one right client `a_{j+1}` can lie within distance `< 2`
    -- of `x₀`, and any such pair is separated by `≥ 2`, so the total savings from `x₀` is `≤ 2`.
    have hTwoClients : ∀ (x₀ : ℚ),
        (-2 : ℚ) ≤
          (∑ j : Fin k, (min 2 |lineLeftClient 2 j.val - x₀| - 2)) +
          (∑ j : Fin k, (min 2 |lineRightClient 2 j.val - x₀| - 2)) := by
      intro x₀
      -- Split into `j` with `6j + 2 ∈ (x₀ - 2, x₀ + 2)` and `j` with `6j + 6 ∈ (x₀ - 2, x₀ + 2)`:
      -- Every `b_j = 6j + 2` is separated by `6 ≥ 4`, so AT MOST ONE `j_L` has `|b_{j_L} - x₀| < 2`!
      -- Every `a_{j+1} = 6j + 6` is separated by `6 ≥ 4`, so AT MOST ONE `j_R` has `|a_{j_R+1} - x₀| < 2`!
      -- And if BOTH exist, `|b_{j_L} - a_{j_R+1}| ≥ 2`, so `|b_{j_L} - x₀| + |a_{j_R+1} - x₀| ≥ 2`!
      have huniqL : ∀ j₁ j₂ : Fin k,
          |lineLeftClient 2 j₁.val - x₀| < 2 → |lineLeftClient 2 j₂.val - x₀| < 2 → j₁ = j₂ := by
        intro j₁ j₂ h1 h2
        by_contra hne
        have hnv : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
        unfold lineLeftClient at h1 h2; push_cast at h1 h2
        rw [abs_lt] at h1 h2
        rcases lt_or_gt_of_ne hnv with hlt | hgt
        · have : (j₁.val : ℚ) + 1 ≤ (j₂.val : ℚ) := by exact_mod_cast hlt
          linarith
        · have : (j₂.val : ℚ) + 1 ≤ (j₁.val : ℚ) := by exact_mod_cast hgt
          linarith
      have huniqR : ∀ j₁ j₂ : Fin k,
          |lineRightClient 2 j₁.val - x₀| < 2 → |lineRightClient 2 j₂.val - x₀| < 2 → j₁ = j₂ := by
        intro j₁ j₂ h1 h2
        by_contra hne
        have hnv : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
        unfold lineRightClient at h1 h2; push_cast at h1 h2
        rw [abs_lt] at h1 h2
        rcases lt_or_gt_of_ne hnv with hlt | hgt
        · have : (j₁.val : ℚ) + 1 ≤ (j₂.val : ℚ) := by exact_mod_cast hlt
          linarith
        · have : (j₂.val : ℚ) + 1 ≤ (j₁.val : ℚ) := by exact_mod_cast hgt
          linarith
      have hsepLR : ∀ j₁ j₂ : Fin k,
          (2 : ℚ) ≤ |lineLeftClient 2 j₁.val - lineRightClient 2 j₂.val| := by
        intro j₁ j₂
        unfold lineLeftClient lineRightClient; push_cast
        rcases le_or_gt (j₂.val + 1) j₁.val with hle | hgt
        · have : (j₂.val : ℚ) + 1 ≤ (j₁.val : ℚ) := by exact_mod_cast hle
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (j₁.val : ℚ) ≤ (j₂.val : ℚ) := by exact_mod_cast (show j₁.val ≤ j₂.val by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
      by_cases hexL : ∃ jL : Fin k, |lineLeftClient 2 jL.val - x₀| < 2
      · obtain ⟨jL, hjL⟩ := hexL
        have hsumL : (∑ j : Fin k, (min 2 |lineLeftClient 2 j.val - x₀| - 2)) =
            |lineLeftClient 2 jL.val - x₀| - 2 := by
          rw [Finset.sum_eq_single jL]
          · rw [min_eq_right (le_of_lt hjL)]
          · intro j _ hne
            have hge : 2 ≤ |lineLeftClient 2 j.val - x₀| :=
              le_of_not_gt (fun hlt => hne (huniqL j jL hlt hjL))
            rw [min_eq_left hge]; ring
          · intro h; exact absurd (Finset.mem_univ jL) h
        by_cases hexR : ∃ jR : Fin k, |lineRightClient 2 jR.val - x₀| < 2
        · obtain ⟨jR, hjR⟩ := hexR
          have hsumR : (∑ j : Fin k, (min 2 |lineRightClient 2 j.val - x₀| - 2)) =
              |lineRightClient 2 jR.val - x₀| - 2 := by
            rw [Finset.sum_eq_single jR]
            · rw [min_eq_right (le_of_lt hjR)]
            · intro j _ hne
              have hge : 2 ≤ |lineRightClient 2 j.val - x₀| :=
                le_of_not_gt (fun hlt => hne (huniqR j jR hlt hjR))
              rw [min_eq_left hge]; ring
            · intro h; exact absurd (Finset.mem_univ jR) h
          have htri : |lineLeftClient 2 jL.val - lineRightClient 2 jR.val| ≤
              |lineLeftClient 2 jL.val - x₀| + |lineRightClient 2 jR.val - x₀| := by
            have := abs_sub_le (lineLeftClient 2 jL.val) x₀ (lineRightClient 2 jR.val)
            rw [abs_sub_comm x₀ (lineRightClient 2 jR.val)] at this
            exact this
          have h2 := hsepLR jL jR
          linarith
        · push Not at hexR
          have hsumR : (∑ j : Fin k, (min 2 |lineRightClient 2 j.val - x₀| - 2)) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [min_eq_left (hexR j)]; ring
          have hnn : 0 ≤ |lineLeftClient 2 jL.val - x₀| := abs_nonneg _
          linarith
      · push Not at hexL
        have hsumL : (∑ j : Fin k, (min 2 |lineLeftClient 2 j.val - x₀| - 2)) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          rw [min_eq_left (hexL j)]; ring
        by_cases hexR : ∃ jR : Fin k, |lineRightClient 2 jR.val - x₀| < 2
        · obtain ⟨jR, hjR⟩ := hexR
          have hsumR : (∑ j : Fin k, (min 2 |lineRightClient 2 j.val - x₀| - 2)) =
              |lineRightClient 2 jR.val - x₀| - 2 := by
            rw [Finset.sum_eq_single jR]
            · rw [min_eq_right (le_of_lt hjR)]
            · intro j _ hne
              have hge : 2 ≤ |lineRightClient 2 j.val - x₀| :=
                le_of_not_gt (fun hlt => hne (huniqR j jR hlt hjR))
              rw [min_eq_left hge]; ring
            · intro h; exact absurd (Finset.mem_univ jR) h
          have hnn : 0 ≤ |lineRightClient 2 jR.val - x₀| := abs_nonneg _
          linarith
        · push Not at hexR
          have hsumR : (∑ j : Fin k, (min 2 |lineRightClient 2 j.val - x₀| - 2)) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [min_eq_left (hexR j)]; ring
          linarith
    -- Case split on whether `x` lies in `[6r + 2, 6r + 6]`:
    -- inside the interval every `j ≠ r` term vanishes and `|b_r - x| + |a_{r+1} - x| = 4`;
    -- outside the interval one endpoint is at distance `> 4` (adding `+2`), cancelling `hTwoClients`.
    by_cases hmid : 6 * (r.val : ℚ) + 2 ≤ x ∧ x ≤ 6 * (r.val : ℚ) + 6
    · have hL_zero : ∑ j ∈ Finset.univ.erase r, (min 2 |lineLeftClient 2 j.val - x| - 2) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hge : 2 ≤ |lineLeftClient 2 j.val - x| := by
          unfold lineLeftClient; push_cast
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (j.val : ℚ) + 1 ≤ (r.val : ℚ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          · have : (r.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        rw [min_eq_left hge]; ring
      have hR_zero : ∑ j ∈ Finset.univ.erase r, (min 2 |lineRightClient 2 j.val - x| - 2) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hge : 2 ≤ |lineRightClient 2 j.val - x| := by
          unfold lineRightClient; push_cast
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (j.val : ℚ) + 1 ≤ (r.val : ℚ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          · have : (r.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        rw [min_eq_left hge]; ring
      rw [hL_zero, hR_zero, hbr_def, har_def]
      have h1 : |6 * (r.val : ℚ) + 2 - x| = x - (6 * (r.val : ℚ) + 2) := by
        rw [abs_of_nonpos (by linarith)]; ring
      have h2 : |6 * (r.val : ℚ) + 6 - x| = (6 * (r.val : ℚ) + 6) - x :=
        abs_of_nonneg (by linarith)
      rw [h1, h2, min_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
    · -- Outside `[6r + 2, 6r + 6]`: either `x < 6r + 2` (so `|a_{r+1} - x| > 4`) or `6r + 6 < x` (so `|b_r - x| > 4`)!
      have hsplitL : ∑ j : Fin k, (min 2 |lineLeftClient 2 j.val - x| - 2) =
          (min 2 |lineLeftClient 2 r.val - x| - 2) +
          ∑ j ∈ Finset.univ.erase r, (min 2 |lineLeftClient 2 j.val - x| - 2) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
      have hsplitR : ∑ j : Fin k, (min 2 |lineRightClient 2 j.val - x| - 2) =
          (min 2 |lineRightClient 2 r.val - x| - 2) +
          ∑ j ∈ Finset.univ.erase r, (min 2 |lineRightClient 2 j.val - x| - 2) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
      have h2c := hTwoClients x
      rw [hsplitL, hsplitR] at h2c
      have hmonoL : min 2 |lineLeftClient 2 r.val - x| ≤ min 4 |lineLeftClient 2 r.val - x| :=
        min_le_min_right _ (by norm_num)
      have hmonoR : min 2 |lineRightClient 2 r.val - x| ≤ min 4 |lineRightClient 2 r.val - x| :=
        min_le_min_right _ (by norm_num)
      have hout : x < 6 * (r.val : ℚ) + 2 ∨ 6 * (r.val : ℚ) + 6 < x := by
        by_contra hcon
        push Not at hcon
        exact hmid hcon
      rcases hout with hlt | hgt
      · have har4 : 4 ≤ |lineRightClient 2 r.val - x| := by
          rw [har_def, abs_of_nonneg (by linarith)]; linarith
        have hgapR : min 4 |lineRightClient 2 r.val - x| - min 2 |lineRightClient 2 r.val - x| = 2 := by
          rw [min_eq_left har4, min_eq_left (by linarith)]; norm_num
        linarith
      · have hbr4 : 4 ≤ |lineLeftClient 2 r.val - x| := by
          rw [hbr_def, abs_of_nonpos (by linarith)]; linarith
        have hgapL : min 4 |lineLeftClient 2 r.val - x| - min 2 |lineLeftClient 2 r.val - x| = 2 := by
          rw [min_eq_left hbr4, min_eq_left (by linarith)]; norm_num
        linarith
  -- Assemble `lineChainCost 2 k C ≥ 4k` from `hMain`!
  unfold lineChainCost
  have hsum_eq :
      (∑ j : Fin k, (dL j + dR j)) - 4 * (k : ℚ) =
      (dL r - 2) + (dR r - 2) +
      (∑ j ∈ Finset.univ.erase r, (dL j - 2)) +
      (∑ j ∈ Finset.univ.erase r, (dR j - 2)) := by
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ dL (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ dR (Finset.mem_univ r)]
    have hcard_er : ((Finset.univ : Finset (Fin k)).erase r).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hsub1 : (∑ j ∈ Finset.univ.erase r, (dL j - 2)) =
        (∑ j ∈ Finset.univ.erase r, dL j) - 2 * ((k - 1 : ℕ) : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul]; ring
    have hsub2 : (∑ j ∈ Finset.univ.erase r, (dR j - 2)) =
        (∑ j ∈ Finset.univ.erase r, dR j) - 2 * ((k - 1 : ℕ) : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul]; ring
    rw [hsub1, hsub2, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    ring
  have hL_sum : ∑ j ∈ Finset.univ.erase r, (min 2 |lineLeftClient 2 j.val - x| - 2) ≤
      ∑ j ∈ Finset.univ.erase r, (dL j - 2) :=
    Finset.sum_le_sum (fun j _ => by linarith [hdL_ge j])
  have hR_sum : ∑ j ∈ Finset.univ.erase r, (min 2 |lineRightClient 2 j.val - x| - 2) ≤
      ∑ j ∈ Finset.univ.erase r, (dR j - 2) :=
    Finset.sum_le_sum (fun j _ => by linarith [hdR_ge j])
  change 4 * (k : ℚ) ≤ ∑ j : Fin k, (dL j + dR j)
  linarith

/-- **Exact `D = 3` Failure Guard (`lineChain_D3_fails_one_swap_delta_neg_two`):**
At `D = 3` (`step = 8`), for every `k ≥ 3`, replacing the interior local center `s₁ = 13` with
`x = a₂ = 16` achieves `lineChainCost 3 k ≤ 6k - 2 = cost(S) - 2` (**`Δ = -2 < 0`**), proving
that `D = 2` is the sharp `ℝ¹` `L₁` local-optimality boundary! -/
theorem lineChain_D3_fails_one_swap_delta_neg_two (k : ℕ) (hk : 3 ≤ k) :
    let hk0 : 0 < k := by omega
    let r1 : Fin k := ⟨1, by omega⟩
    lineChainCost 3 k hk0 (replaceCenter (fun l => lineLocalCenter 3 l.val) r1 16) ≤
      lineChainCost 3 k hk0 (fun l => lineLocalCenter 3 l.val) - 2 := by
  intro hk0 r1
  let r0 : Fin k := ⟨0, by omega⟩
  let r2 : Fin k := ⟨2, by omega⟩
  let C := replaceCenter (fun l => lineLocalCenter 3 l.val) r1 16
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨r0, Finset.mem_univ _⟩
  rw [lineChain_cost_local 3 k hk0 (by omega)]
  unfold lineChainCost
  have hpt : ∀ j : Fin k,
      (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient 3 j.val - C l|) +
      (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient 3 j.val - C l|) ≤
        (if j = r1 then (5 : ℚ) else if j = r2 then (5 : ℚ) else (6 : ℚ)) := by
    intro j
    by_cases hj1 : j = r1
    · subst hj1
      simp only [↓reduceIte]
      -- `b₁ = 10` connects to `s₀ = 5` (dist `5`), `a₂ = 16` connects to `C r1 = 16` (dist `0`) -> `5 + 0 = 5`!
      have hL : (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient 3 1 - C l|) ≤ 5 := by
        calc
          _ ≤ |lineLeftClient 3 1 - C r0| := Finset.inf'_le _ (Finset.mem_univ r0)
          _ = 5 := by
              have hne01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
              simp [C, replaceCenter, hne01, lineLeftClient, lineLocalCenter, r0]
              norm_num
      have hR : (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient 3 1 - C l|) ≤ 0 := by
        refine (Finset.inf'_le (f := fun l : Fin k => |lineRightClient 3 1 - C l|)
          (Finset.mem_univ r1)).trans_eq ?_
        simp [C, replaceCenter, lineRightClient]
      linarith
    · simp only [hj1, ↓reduceIte]
      by_cases hj2 : j = r2
      · subst hj2
        simp only [↓reduceIte]
        -- `b₂ = 18` connects to `C r1 = 16` (dist `2`), `a₃ = 24` connects to `s₂ = 21` (dist `3`) -> `2 + 3 = 5`!
        have hL : (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient 3 2 - C l|) ≤ 2 := by
          refine (Finset.inf'_le (f := fun l : Fin k => |lineLeftClient 3 2 - C l|)
            (Finset.mem_univ r1)).trans_eq ?_
          simp [C, replaceCenter, lineLeftClient]
          norm_num
        have hR : (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient 3 2 - C l|) ≤ 3 := by
          refine (Finset.inf'_le (f := fun l : Fin k => |lineRightClient 3 2 - C l|)
            (Finset.mem_univ r2)).trans_eq ?_
          have hne21 : r2 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r2, r1] at this
          simp [C, replaceCenter, hne21, lineRightClient, lineLocalCenter, r2]
          norm_num
        linarith
      · simp only [hj2, ↓reduceIte]
        -- Every other `j ≠ r1` still has `C j = s_j` at distance `3` from both `b_j` and `a_{j+1}`!
        have hL : (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineLeftClient 3 j.val - C l|) ≤ 3 := by
          refine (Finset.inf'_le (f := fun l : Fin k => |lineLeftClient 3 j.val - C l|)
            (Finset.mem_univ j)).trans_eq ?_
          simp only [C, replaceCenter, hj1, ↓reduceIte, lineLeftClient, lineLocalCenter]
          push_cast
          rw [show (8 * (j.val : ℚ) + 2) - ((2 * 3 + 2) * ((j.val : ℚ) + 1) - 3) = -3 by ring]
          norm_num
        have hR : (Finset.univ : Finset (Fin k)).inf' hne (fun l => |lineRightClient 3 j.val - C l|) ≤ 3 := by
          refine (Finset.inf'_le (f := fun l : Fin k => |lineRightClient 3 j.val - C l|)
            (Finset.mem_univ j)).trans_eq ?_
          simp only [C, replaceCenter, hj1, ↓reduceIte, lineRightClient, lineLocalCenter]
          push_cast
          rw [show 8 * ((j.val : ℚ) + 1) - ((2 * 3 + 2) * ((j.val : ℚ) + 1) - 3) = 3 by ring]
          norm_num
        linarith
  have hsum :
      (∑ j : Fin k, (if j = r1 then (5 : ℚ) else if j = r2 then (5 : ℚ) else (6 : ℚ))) =
      6 * (k : ℚ) - 2 := by
    have hne12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
    have hpt2 : ∀ j : Fin k,
        (if j = r1 then (5 : ℚ) else if j = r2 then (5 : ℚ) else (6 : ℚ)) =
        6 - (if j = r1 then (1 : ℚ) else 0) - (if j = r2 then (1 : ℚ) else 0) := by
      intro j
      by_cases h1 : j = r1
      · subst h1; simp [hne12]; norm_num
      · by_cases h2 : j = r2
        · subst h2; simp [h1]; norm_num
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun j _ => hpt2 j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
    ring
  calc
    _ ≤ ∑ j : Fin k, (if j = r1 then (5 : ℚ) else if j = r2 then (5 : ℚ) else (6 : ℚ)) :=
      Finset.sum_le_sum (fun j _ => hpt j)
    _ = 6 * (k : ℚ) - 2 := hsum
    _ = 2 * (3 : ℚ) * (k : ℚ) - 2 := by ring

/-- Exact convergence `4k / (2k + 4) → 2` of the `ℝ¹` `L₁` `D = 2` `1`-swap ratio as `k → ∞`. -/
theorem lineChain_D2_ratio_tendsto_two :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      |((4 * (k : ℝ)) / (2 * (k : ℝ) + 4)) - 2| < ε := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / ε)
  refine ⟨K₀, fun k hk => ?_⟩
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
  have hdiff : (4 * (k : ℝ)) / (2 * (k : ℝ) + 4) - 2 = -(8 / (2 * (k : ℝ) + 4)) := by
    field_simp [ne_of_gt hden_pos]; ring
  rw [hdiff, abs_neg, abs_of_pos (div_pos (by norm_num) hden_pos), div_lt_iff₀ hden_pos]
  have hk_gt : 4 / ε < (k : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hk)
  have h4 : 4 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
  nlinarith

/-! ## Section 3: Floyd–Warshall Metric Engine & Bipartite Graph `1`-Swap Tightness (`→ 3`) -/

/-- One relaxation pass `k` of the Floyd–Warshall all-pairs shortest-path algorithm over `ℚ`. -/
def floydStep (n : ℕ) (k : Fin n) (D : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ :=
  fun i j => min (D i j) (D i k + D k j)

/-- Executable Floyd–Warshall all-pairs shortest-path matrix after relaxing all `n` pivots
`0, 1, …, n - 1`. -/
def floydWarshall (n : ℕ) (W : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ :=
  (List.finRange n).foldl (fun D k => floydStep n k D) W

/-- Helper: `floydStep` preserves zero diagonal, symmetry, nonnegativity, and triangle-through-`t`. -/
private theorem floydStep_preserves (n : ℕ) (k : Fin n) (D : Fin n → Fin n → ℚ)
    (hself : ∀ i, D i i = 0) (hsymm : ∀ i j, D i j = D j i)
    (hnn : ∀ i j, 0 ≤ D i j) :
    (∀ i, floydStep n k D i i = 0) ∧
    (∀ i j, floydStep n k D i j = floydStep n k D j i) ∧
    (∀ i j, 0 ≤ floydStep n k D i j) ∧
    (∀ i j, floydStep n k D i j ≤ floydStep n k D i k + floydStep n k D k j) ∧
    (∀ t, (∀ i j, D i j ≤ D i t + D t j) →
      ∀ i j, floydStep n k D i j ≤ floydStep n k D i t + floydStep n k D t j) := by
  have hself' : ∀ i, floydStep n k D i i = 0 := by
    intro i; unfold floydStep
    rw [hself i, min_eq_left (add_nonneg (hnn i k) (hnn k i))]
  have hsymm' : ∀ i j, floydStep n k D i j = floydStep n k D j i := by
    intro i j; unfold floydStep
    rw [hsymm i j, hsymm i k, hsymm k j, add_comm (D k i) (D j k)]
  have hnn' : ∀ i j, 0 ≤ floydStep n k D i j := fun i j =>
    le_min (hnn i j) (add_nonneg (hnn i k) (hnn k j))
  have hpivot : ∀ i j, floydStep n k D i j ≤ floydStep n k D i k + floydStep n k D k j := by
    intro i j; unfold floydStep
    have hik : min (D i k) (D i k + D k k) = D i k := by rw [hself k, add_zero, min_self]
    have hkj : min (D k j) (D k k + D k j) = D k j := by rw [hself k, zero_add, min_self]
    rw [hik, hkj]
    exact min_le_right _ _
  have hpres : ∀ t, (∀ i j, D i j ≤ D i t + D t j) →
      ∀ i j, floydStep n k D i j ≤ floydStep n k D i t + floydStep n k D t j := by
    intro t ht i j
    unfold floydStep
    rcases le_total (D i t) (D i k + D k t) with h1 | h1 <;>
    rcases le_total (D t j) (D t k + D k j) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact le_trans (min_le_left _ _) (ht i j)
    · rw [min_eq_left h1, min_eq_right h2]
      have htri : D i k ≤ D i t + D t k := ht i k
      exact le_trans (min_le_right _ _) (by linarith)
    · rw [min_eq_right h1, min_eq_left h2]
      have htri : D k j ≤ D k t + D t j := ht k j
      exact le_trans (min_le_right _ _) (by linarith)
    · rw [min_eq_right h1, min_eq_right h2]
      have hnn1 := hnn k t; have hnn2 := hnn t k
      exact le_trans (min_le_right _ _) (by linarith)
  exact ⟨hself', hsymm', hnn', hpivot, hpres⟩

/-- **Floyd–Warshall Metric Soundness (`floydWarshall_isMetric`):**
For any symmetric nonnegative weight matrix `W` with zero diagonal, `floydWarshall n W` is a
valid `FiniteMetricSpace (Fin n)` satisfying reflexivity, symmetry, and the full triangle
inequality! -/
theorem floydWarshall_isMetric (n : ℕ) (W : Fin n → Fin n → ℚ)
    (hself : ∀ i, W i i = 0) (hsymm : ∀ i j, W i j = W j i) (hnn : ∀ i j, 0 ≤ W i j) :
    (∀ i, floydWarshall n W i i = 0) ∧
    (∀ i j, floydWarshall n W i j = floydWarshall n W j i) ∧
    (∀ i k j, floydWarshall n W i j ≤ floydWarshall n W i k + floydWarshall n W k j) := by
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℚ) (done : List (Fin n)),
      (∀ i, D i i = 0) → (∀ i j, D i j = D j i) → (∀ i j, 0 ≤ D i j) →
      (∀ t ∈ done, ∀ i j, D i j ≤ D i t + D t j) →
      let D' := L.foldl (fun acc k => floydStep n k acc) D
      (∀ i, D' i i = 0) ∧ (∀ i j, D' i j = D' j i) ∧
      (∀ t ∈ done ++ L, ∀ i j, D' i j ≤ D' i t + D' t j) := by
    intro L
    induction L with
    | nil =>
      intro D done h1 h2 _ h4
      simpa using ⟨h1, h2, h4⟩
    | cons k ks ih =>
      intro D done h1 h2 h3 h4
      have hst := floydStep_preserves n k D h1 h2 h3
      have hdone' : ∀ t ∈ k :: done, ∀ i j,
          floydStep n k D i j ≤ floydStep n k D i t + floydStep n k D t j := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact hst.2.2.2.1
        · exact hst.2.2.2.2 t (h4 t hmem)
      have hres := ih (floydStep n k D) (k :: done) hst.1 hst.2.1 hst.2.2.1 hdone'
      refine ⟨hres.1, hres.2.1, fun t ht => hres.2.2 t ?_⟩
      simp only [List.mem_append, List.mem_cons] at ht ⊢
      rcases ht with hd | rfl | hk'
      · exact Or.inl (Or.inr hd)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hk'
  have hres := hfold (List.finRange n) W [] hself hsymm hnn (fun _ h => by simp at h)
  refine ⟨hres.1, hres.2.1, fun i k j => hres.2.2 k ?_ i j⟩
  simp [List.mem_finRange]

/-- Vertex set of the `(3m + 2)`-vertex bipartite tree family (`s₀, o₀, s₁..s_m, o₁..o_m, u₁..u_m`). -/
inductive BipartiteNode (m : ℕ) where
  -- Local hub `s₀`.
  | s0
  -- Optimal hub `o₀`.
  | o0
  -- Local leaf `s_i` (`i ∈ Fin m`).
  | sLeaf (i : Fin m)
  -- Optimal leaf `o_i` (`i ∈ Fin m`).
  | oLeaf (i : Fin m)
  -- Intermediate client `u_i` (`i ∈ Fin m`) between `s_i` and `o₀`.
  | uMid (i : Fin m)
  deriving DecidableEq

/-- Unified bipartite tree shortest-path distance parameterized by optimal-leaf branch lengths
`eLen : Fin m → ℚ` (Family A: `eLen _ = 2`; Family B: `eLen 0 = 1`, `eLen j = 2` for `j ≥ 1`). -/
def bipartiteTreeDist {m : ℕ} (eLen : Fin m → ℚ) : BipartiteNode m → BipartiteNode m → ℚ
  | .s0, .s0 => 0
  | .s0, .o0 => 2
  | .s0, .oLeaf j => eLen j
  | .s0, .uMid _ => 3
  | .s0, .sLeaf _ => 4
  | .o0, .s0 => 2
  | .o0, .o0 => 0
  | .o0, .oLeaf j => 2 + eLen j
  | .o0, .uMid _ => 1
  | .o0, .sLeaf _ => 2
  | .oLeaf i, .s0 => eLen i
  | .oLeaf i, .o0 => 2 + eLen i
  | .oLeaf i, .oLeaf j => if i = j then 0 else eLen i + eLen j
  | .oLeaf i, .uMid _ => 3 + eLen i
  | .oLeaf i, .sLeaf _ => 4 + eLen i
  | .uMid _, .s0 => 3
  | .uMid _, .o0 => 1
  | .uMid _, .oLeaf j => 3 + eLen j
  | .uMid i, .uMid j => if i = j then 0 else 2
  | .uMid i, .sLeaf j => if i = j then 1 else 3
  | .sLeaf _, .s0 => 4
  | .sLeaf _, .o0 => 2
  | .sLeaf _, .oLeaf j => 4 + eLen j
  | .sLeaf i, .uMid j => if i = j then 1 else 3
  | .sLeaf i, .sLeaf j => if i = j then 0 else 4

/-- `bipartiteTreeDist eLen` is a valid `FiniteMetricSpace (BipartiteNode m)` whenever `0 ≤ eLen i`. -/
def bipartiteTreeMetricSpace {m : ℕ} (eLen : Fin m → ℚ) (he : ∀ i, 0 ≤ eLen i) :
    FiniteMetricSpace (BipartiteNode m) where
  dist := bipartiteTreeDist eLen
  dist_self := fun x => by cases x <;> simp [bipartiteTreeDist]
  dist_symm := fun x y => by
    cases x <;> cases y <;> simp [bipartiteTreeDist, eq_comm, add_comm]
  dist_tri := fun x y z => by
    have hx : match x with | .oLeaf i => 0 ≤ eLen i | _ => True := by
      cases x <;> first | trivial | exact he _
    have hy : match y with | .oLeaf i => 0 ≤ eLen i | _ => True := by
      cases y <;> first | trivial | exact he _
    have hz : match z with | .oLeaf i => 0 ≤ eLen i | _ => True := by
      cases z <;> first | trivial | exact he _
    cases x <;> cases y <;> cases z <;> dsimp only at hx hy hz <;> simp only [bipartiteTreeDist]
    all_goals
      repeat split_ifs
    all_goals
      try subst_vars
    all_goals
      first
      | linarith
      | (exfalso; simp_all)

/-- Facility indexing `Fin (2 * m + 2) → BipartiteNode m`:
`0 ↦ s₀`, `1..m ↦ sLeaf`, `m + 1 ↦ o₀`, `m + 2..2m + 1 ↦ oLeaf`. -/
def bipartiteFac {m : ℕ} (idx : Fin (2 * m + 2)) : BipartiteNode m :=
  if h0 : idx.val = 0 then .s0
  else if h1 : idx.val ≤ m then .sLeaf ⟨idx.val - 1, by omega⟩
  else if h2 : idx.val = m + 1 then .o0
  else .oLeaf ⟨idx.val - (m + 2), by omega⟩

/-- The `(m + 1)`-element local facility set `S = {0, 1, …, m}` (`s₀` and `s₁..s_m`). -/
def bipartiteLocalS (m : ℕ) : Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun idx : Fin (2 * m + 2) => idx.val ≤ m)

/-- The `(m + 1)`-element optimal facility set `O = {m + 1, …, 2m + 1}` (`o₀` and `o₁..o_m`). -/
def bipartiteOptO (m : ℕ) : Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun idx : Fin (2 * m + 2) => m + 1 ≤ idx.val)

/-- `bipartiteLocalS m` is nonempty (contains `0 = s₀`). -/
theorem bipartiteLocalS_nonempty (m : ℕ) : (bipartiteLocalS m).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le m⟩⟩

/-- `bipartiteOptO m` is nonempty (contains `m + 1 = o₀`). -/
theorem bipartiteOptO_nonempty (m : ℕ) : (bipartiteOptO m).Nonempty :=
  ⟨⟨m + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩⟩

/-- Exact cardinality `|bipartiteLocalS m| = m + 1`. -/
theorem bipartiteLocalS_card (m : ℕ) : (bipartiteLocalS m).card = m + 1 := by
  have hbij : bipartiteLocalS m =
      (Finset.range (m + 1)).attach.image
        (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
    ext idx
    simp only [bipartiteLocalS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    constructor
    · intro h; exact ⟨idx.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; have := Finset.mem_range.mp ha; dsimp only; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

/-- Exact cardinality `|bipartiteOptO m| = m + 1`. -/
theorem bipartiteOptO_card (m : ℕ) : (bipartiteOptO m).card = m + 1 := by
  have htot :
      (Finset.univ.filter (fun idx : Fin (2 * m + 2) => idx.val ≤ m)).card +
      (Finset.univ.filter (fun idx : Fin (2 * m + 2) => ¬ idx.val ≤ m)).card =
        (Finset.univ : Finset (Fin (2 * m + 2))).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x : Fin (2 * m + 2),
        (if x.val ≤ m then (1 : ℕ) else 0) + (if ¬ x.val ≤ m then 1 else 0) = 1 := fun x => by
      by_cases hx : x.val ≤ m <;> simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp
  have hcompl : Finset.univ.filter (fun idx : Fin (2 * m + 2) => ¬ idx.val ≤ m) = bipartiteOptO m := by
    ext idx; simp [bipartiteOptO, not_le]
  rw [hcompl] at htot
  have hS := bipartiteLocalS_card m
  unfold bipartiteLocalS at hS
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- Family A client embedding (`2m + 1` clients: `s₀`, `u₁..u_m`, `o₁..o_m`). -/
def bipartiteCliA (m : ℕ) (j : Fin (2 * m + 1)) : BipartiteNode m :=
  if h0 : j.val = 0 then .s0
  else if h1 : j.val ≤ m then .uMid ⟨j.val - 1, by omega⟩
  else .oLeaf ⟨j.val - (m + 1), by omega⟩

/-- Family A `k`-median instance (`k = m + 1`, `eLen ≡ 2`): achieves `3m / (m + 2) → 3`. -/
def bipartiteInstA (m : ℕ) : KMedianInstance (2 * m + 2) (2 * m + 1) :=
  KMedianInstance.ofMetricEmbedding
    (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num))
    bipartiteFac (bipartiteCliA m) (fun _ => 1) (fun _ => by norm_num)

/-- Family B branch lengths: `eLen 0 = 1`, `eLen i = 2` for `i ≥ 1`. -/
def eLenB (m : ℕ) (i : Fin m) : ℚ := if i.val = 0 then 1 else 2

/-- Family B client embedding (`2m` clients: `u₁..u_m`, `o₁..o_m`). -/
def bipartiteCliB (m : ℕ) (j : Fin (2 * m)) : BipartiteNode m :=
  if h1 : j.val < m then .uMid ⟨j.val, h1⟩
  else .oLeaf ⟨j.val - m, by omega⟩

/-- Family B `k`-median instance (`k = m + 1`, `eLenB`): achieves `(3m - 1) / m = 3 - 1 / m → 3`. -/
def bipartiteInstB (m : ℕ) : KMedianInstance (2 * m + 2) (2 * m) :=
  KMedianInstance.ofMetricEmbedding
    (bipartiteTreeMetricSpace (eLenB m) (fun i => by unfold eLenB; split_ifs <;> norm_num))
    bipartiteFac (bipartiteCliB m) (fun _ => 1) (fun _ => by norm_num)

/-- **Bipartite Graph `1`-Swap Family A (`bipartiteFamilyA_is_one_swap_local_opt`):**
For EVERY `m ≥ 1`:
1. `kMedianCost (bipartiteInstA m) S = 3m` and `kMedianCost (bipartiteInstA m) O = m + 2`;
2. `S` is a genuine `1`-swap local optimum (`IsPSwapLocalOpt (bipartiteInstA m) (m + 1) 1 S`);
3. Ratio `cost(S) / cost(O) = 3m / (m + 2) → 3` (strictly exceeding `2` for all `m ≥ 5`). -/
theorem bipartiteFamilyA_is_one_swap_local_opt (m : ℕ) (hm : 1 ≤ m) :
    kMedianCost (bipartiteInstA m) (bipartiteLocalS m) (bipartiteLocalS_nonempty m) = 3 * (m : ℚ) ∧
    kMedianCost (bipartiteInstA m) (bipartiteOptO m) (bipartiteOptO_nonempty m) = (m : ℚ) + 2 ∧
    IsPSwapLocalOpt (bipartiteInstA m) (m + 1) 1 (bipartiteLocalS m) (bipartiteLocalS_nonempty m) := by
  let S := bipartiteLocalS m
  let O := bipartiteOptO m
  have hS := bipartiteLocalS_nonempty m
  have hO := bipartiteOptO_nonempty m
  -- Exact client distances to `S`
  have hdS : ∀ j : Fin (2 * m + 1),
      clientMinDist (bipartiteInstA m) S hS j =
        if j.val = 0 then 0 else if j.val ≤ m then 1 else 2 := by
    intro j
    unfold clientMinDist bipartiteInstA KMedianInstance.ofMetricEmbedding bipartiteTreeMetricSpace
    dsimp only
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]
      apply le_antisymm
      · refine (Finset.inf'_le
          (f := fun i => bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * m + 2)),
            Nat.zero_le m⟩)).trans_eq ?_
        simp [bipartiteFac, bipartiteCliA, h0, bipartiteTreeDist]
      · exact (Finset.le_inf'_iff hS _).mpr (fun i _ =>
          (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _)
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j.val ≤ m
      · simp only [h1, ↓reduceIte]
        apply le_antisymm
        · let fj : Fin (2 * m + 2) := ⟨j.val, by omega⟩
          refine (Finset.inf'_le
            (f := fun i => bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ fj, h1⟩)).trans_eq ?_
          simp [bipartiteFac, bipartiteCliA, h0, h1, fj, bipartiteTreeDist]
        · rw [Finset.le_inf'_iff hS]
          intro i hi
          have him : i.val ≤ m := (Finset.mem_filter.mp hi).2
          unfold bipartiteFac bipartiteCliA
          simp only [h0, h1, ↓reduceDIte]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
          · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]
            split_ifs <;> norm_num
      · simp only [h1, ↓reduceIte]
        apply le_antisymm
        · refine (Finset.inf'_le
            (f := fun i => bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * m + 2)),
              Nat.zero_le m⟩)).trans_eq ?_
          simp [bipartiteFac, bipartiteCliA, h0, h1, bipartiteTreeDist]
        · rw [Finset.le_inf'_iff hS]
          intro i hi
          have him : i.val ≤ m := (Finset.mem_filter.mp hi).2
          unfold bipartiteFac bipartiteCliA
          simp only [h0, h1, ↓reduceDIte]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
          · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]; norm_num
  have hcostS : kMedianCost (bipartiteInstA m) S hS = 3 * (m : ℚ) := by
    unfold kMedianCost
    have hpt : ∀ j : Fin (2 * m + 1),
        (bipartiteInstA m).w j * clientMinDist (bipartiteInstA m) S hS j =
          (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) := by
      intro j; rw [hdS j]; simp [bipartiteInstA, KMedianInstance.ofMetricEmbedding]
    rw [Finset.sum_congr rfl (fun j _ => hpt j)]
    have hcount : ∀ (L : ℕ),
        (∑ j : Fin (2 * m + 1), if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) =
        3 * (m : ℚ) := by
      intro _
      have hsplit : ∀ j : Fin (2 * m + 1),
          (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) =
          (if 1 ≤ j.val ∧ j.val ≤ m then (1 : ℚ) else 0) +
          (if m + 1 ≤ j.val then (2 : ℚ) else 0) := by
        intro j
        by_cases h0 : j.val = 0
        · have : ¬ (1 ≤ j.val ∧ j.val ≤ m) := by omega
          have : ¬ (m + 1 ≤ j.val) := by omega
          simp [*]
        · by_cases h1 : j.val ≤ m
          · have ha : 1 ≤ j.val ∧ j.val ≤ m := by omega
            have hb : ¬ (m + 1 ≤ j.val) := by omega
            simp [h0, h1, ha, hb]
          · have hb : m + 1 ≤ j.val := by omega
            simp [h0, h1, hb]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hc1 : (Finset.univ.filter (fun j : Fin (2 * m + 1) => 1 ≤ j.val ∧ j.val ≤ m)).card = m := by
        have hbij : Finset.univ.filter (fun j : Fin (2 * m + 1) => 1 ≤ j.val ∧ j.val ≤ m) =
            (Finset.range m).attach.image
              (fun x => ⟨x.1 + 1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨j.val - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨a, ha, rfl⟩; have := Finset.mem_range.mp ha; dsimp only; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
      have hc2 : (Finset.univ.filter (fun j : Fin (2 * m + 1) => m + 1 ≤ j.val)).card = m := by
        have hbij : Finset.univ.filter (fun j : Fin (2 * m + 1) => m + 1 ≤ j.val) =
            (Finset.range m).attach.image
              (fun x => ⟨x.1 + m + 1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro h1
            exact ⟨j.val - (m + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨a, ha, rfl⟩; have := Finset.mem_range.mp ha; dsimp only; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
      rw [hc1, hc2]; ring
    exact hcount 0
  -- Exact client distances to `O`
  have hdO : ∀ j : Fin (2 * m + 1),
      clientMinDist (bipartiteInstA m) O hO j =
        if j.val = 0 then 2 else if j.val ≤ m then 1 else 0 := by
    intro j
    unfold clientMinDist bipartiteInstA KMedianInstance.ofMetricEmbedding bipartiteTreeMetricSpace
    dsimp only
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]
      apply le_antisymm
      · refine (Finset.inf'_le
          (f := fun i => bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨m + 1, by omega⟩ : Fin (2 * m + 2)),
            le_refl _⟩)).trans_eq ?_
        unfold bipartiteFac bipartiteCliA
        have hb : ¬ m + 1 ≤ m := by omega
        simp [hb, h0, bipartiteTreeDist]
      · rw [Finset.le_inf'_iff hO]
        intro i hi
        have him : m + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        unfold bipartiteFac bipartiteCliA
        have ha : i.val ≠ 0 := by omega
        have hb : ¬ i.val ≤ m := by omega
        simp only [ha, hb, h0, ↓reduceDIte]
        by_cases h2 : i.val = m + 1
        · simp only [h2, ↓reduceDIte, bipartiteTreeDist]; norm_num
        · simp only [h2, ↓reduceDIte, bipartiteTreeDist]; norm_num
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j.val ≤ m
      · simp only [h1, ↓reduceIte]
        apply le_antisymm
        · refine (Finset.inf'_le
            (f := fun i => bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨m + 1, by omega⟩ : Fin (2 * m + 2)),
              le_refl _⟩)).trans_eq ?_
          unfold bipartiteFac bipartiteCliA
          have hb : ¬ m + 1 ≤ m := by omega
          simp [hb, h0, h1, bipartiteTreeDist]
        · rw [Finset.le_inf'_iff hO]
          intro i hi
          have him : m + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          unfold bipartiteFac bipartiteCliA
          have ha : i.val ≠ 0 := by omega
          have hb : ¬ i.val ≤ m := by omega
          simp only [ha, hb, h0, h1, ↓reduceDIte]
          by_cases h2 : i.val = m + 1
          · simp only [h2, ↓reduceDIte, bipartiteTreeDist]; norm_num
          · simp only [h2, ↓reduceDIte, bipartiteTreeDist]; norm_num
      · simp only [h1, ↓reduceIte]
        apply le_antisymm
        · let fj : Fin (2 * m + 2) := ⟨j.val + 1, by omega⟩
          refine (Finset.inf'_le
            (f := fun i => bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ fj, by dsimp [fj]; omega⟩)).trans_eq ?_
          unfold bipartiteFac bipartiteCliA
          have ha : fj.val ≠ 0 := by dsimp [fj]; omega
          have hb : ¬ fj.val ≤ m := by dsimp [fj]; omega
          have hc : fj.val ≠ m + 1 := by dsimp [fj]; omega
          have hidx : (⟨fj.val - (m + 2), by omega⟩ : Fin m) = ⟨j.val - (m + 1), by omega⟩ :=
            Fin.ext (by dsimp [fj]; omega)
          simp [ha, hb, hc, h0, h1, bipartiteTreeDist, hidx]
        · exact (Finset.le_inf'_iff hO _).mpr (fun i _ =>
            (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _)
  have hcostO : kMedianCost (bipartiteInstA m) O hO = (m : ℚ) + 2 := by
    unfold kMedianCost
    have hpt : ∀ j : Fin (2 * m + 1),
        (bipartiteInstA m).w j * clientMinDist (bipartiteInstA m) O hO j =
          (if j.val = 0 then (2 : ℚ) else 0) + (if 1 ≤ j.val ∧ j.val ≤ m then (1 : ℚ) else 0) := by
      intro j
      rw [hdO j]; simp only [bipartiteInstA, KMedianInstance.ofMetricEmbedding, one_mul]
      by_cases h0 : j.val = 0
      · simp [h0]
      · by_cases h1 : j.val ≤ m
        · have : 1 ≤ j.val ∧ j.val ≤ m := by omega
          simp [h0, h1, this]
        · simp [h0, h1]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib]
    have h0sum : (∑ j : Fin (2 * m + 1), if j.val = 0 then (2 : ℚ) else 0) = 2 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m + 1))]
      · simp
      · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1sum : (∑ j : Fin (2 * m + 1), if 1 ≤ j.val ∧ j.val ≤ m then (1 : ℚ) else 0) = (m : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc1 : (Finset.univ.filter (fun j : Fin (2 * m + 1) => 1 ≤ j.val ∧ j.val ≤ m)).card = m := by
        have hbij : Finset.univ.filter (fun j : Fin (2 * m + 1) => 1 ≤ j.val ∧ j.val ≤ m) =
            (Finset.range m).attach.image
              (fun x => ⟨x.1 + 1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨j.val - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨a, ha, rfl⟩; have := Finset.mem_range.mp ha; dsimp only; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
      exact_mod_cast hc1
    rw [h0sum, h1sum]; ring
  -- Prove `IsPSwapLocalOpt (bipartiteInstA m) (m + 1) 1 S hS`!
  refine ⟨hcostS, hcostO, bipartiteLocalS_card m, ?_⟩
  intro S_out S_in hOut hEqCard hPos hLe1 hS'
  have hOut1 : S_out.card = 1 := by omega
  have hIn1 : S_in.card = 1 := by omega
  obtain ⟨rm, rfl⟩ := Finset.card_eq_one.mp hOut1
  obtain ⟨add, rfl⟩ := Finset.card_eq_one.mp hIn1
  have hrmS : rm ∈ S := hOut (Finset.mem_singleton_self rm)
  have hrm_le : rm.val ≤ m := (Finset.mem_filter.mp hrmS).2
  let S' := (S \ {rm}) ∪ {add}
  by_cases haddS : add ∈ S
  · -- Adding an already-open facility `add ∈ S` leaves `S' ⊆ S`, so `cost(S') ≥ cost(S)`!
    have hsub : S' ⊆ S :=
      Finset.union_subset Finset.sdiff_subset (Finset.singleton_subset_iff.mpr haddS)
    exact kMedianCost_anti (bipartiteInstA m) hS' hS hsub
  · have hadd_gt : m + 1 ≤ add.val := by
      by_contra hlt
      exact haddS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    -- Every client `j` in `S'` has a clean lower bound comparing `d(j, S')` to `d(j, S)`!
    rw [hcostS]
    unfold kMedianCost
    by_cases hrm0 : rm.val = 0
    · -- Case 1: removing `s₀` (`rm = 0`) and adding `add ∈ O`
      by_cases hadd_o0 : add.val = m + 1
      · -- Adding `o₀`: `s₀` pays `2` (was `0`), `u_i` pays `≥ 1`, `o_i` pays `≥ 4` (was `2`)!
        have hge : ∀ j : Fin (2 * m + 1),
            (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) ≤
            clientMinDist (bipartiteInstA m) S' hS' j := by
          intro j
          unfold clientMinDist
          rw [Finset.le_inf'_iff hS']
          intro i hi
          have hi_ne0 : i.val ≠ 0 := by
            rcases Finset.mem_union.mp hi with hsd | hadd'
            · intro h0; apply (Finset.mem_sdiff.mp hsd).2
              exact Finset.mem_singleton.mpr (Fin.ext (by omega))
            · rw [Finset.mem_singleton.mp hadd']; omega
          change (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) ≤
            bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j)
          unfold bipartiteFac bipartiteCliA
          simp only [hi_ne0, ↓reduceDIte]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]
            exact (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _
          · by_cases hj1 : j.val ≤ m
            · simp only [hj0, hj1, ↓reduceIte, ↓reduceDIte]
              by_cases hi1 : i.val ≤ m
              · simp only [hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
              · by_cases hi2 : i.val = m + 1
                · simp only [hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
                · simp only [hi1, hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
            · simp only [hj0, hj1, ↓reduceIte, ↓reduceDIte]
              have hi_not_oleaf : ¬ (m + 2 ≤ i.val) := by
                rcases Finset.mem_union.mp hi with hsd | hadd'
                · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2; omega
                · rw [Finset.mem_singleton.mp hadd']; omega
              have hcase : i.val ≤ m ∨ i.val = m + 1 := by omega
              rcases hcase with h1 | h2
              · simp only [h1, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · have h1' : ¬ i.val ≤ m := by omega
                simp only [h1', ↓reduceDIte]; simp only [h2, ↓reduceDIte, bipartiteTreeDist]; norm_num
        have hsum_le : kMedianCost (bipartiteInstA m) S hS ≤
            ∑ j : Fin (2 * m + 1), (bipartiteInstA m).w j * clientMinDist (bipartiteInstA m) S' hS' j := by
          unfold kMedianCost
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hdS j]; simp only [bipartiteInstA, KMedianInstance.ofMetricEmbedding, one_mul]
          exact hge j
        linarith
      · -- Adding `o_{j₀}` (`add.val = m + 2 + j₀`): `s₀` goes `0 → 2` (`+2`), `o_{j₀}` goes `2 → 0` (`-2`),
        -- all `u_i` stay `≥ 1`, all other `o_j` go `2 → ≥ 4`!
        let j₀ : Fin (2 * m + 1) := ⟨add.val - 1, by omega⟩
        have hj₀_gt : m + 1 ≤ j₀.val := by dsimp [j₀]; omega
        have hge : ∀ j : Fin (2 * m + 1),
            (if j.val = 0 then (2 : ℚ) else if j = j₀ then 0 else if j.val ≤ m then 1 else 4) ≤
            clientMinDist (bipartiteInstA m) S' hS' j := by
          intro j
          unfold clientMinDist
          rw [Finset.le_inf'_iff hS']
          intro i hi
          have hi_ne0 : i.val ≠ 0 := by
            rcases Finset.mem_union.mp hi with hsd | hadd'
            · intro h0; apply (Finset.mem_sdiff.mp hsd).2
              exact Finset.mem_singleton.mpr (Fin.ext (by omega))
            · rw [Finset.mem_singleton.mp hadd']; omega
          change _ ≤ bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j)
          unfold bipartiteFac bipartiteCliA
          simp only [hi_ne0, ↓reduceDIte]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte, ↓reduceDIte]
            by_cases hi1 : i.val ≤ m
            · simp only [hi1, ↓reduceDIte, bipartiteTreeDist]; norm_num
            · by_cases hi2 : i.val = m + 1
              · simp only [hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · simp only [hi1, hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
          · by_cases hjeq : j = j₀
            · subst hjeq
              simp only [hj0, eq_self, ↓reduceIte]
              exact (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _
            · by_cases hj1 : j.val ≤ m
              · simp only [hj0, hjeq, hj1, ↓reduceIte, ↓reduceDIte]
                by_cases hi1 : i.val ≤ m
                · simp only [hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
                · by_cases hi2 : i.val = m + 1
                  · simp only [hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
                  · simp only [hi1, hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · simp only [hj0, hjeq, hj1, ↓reduceIte, ↓reduceDIte]
                rcases Finset.mem_union.mp hi with hsd | hadd'
                · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
                  simp only [him, ↓reduceDIte, bipartiteTreeDist]; norm_num
                · have hi_eq : i = add := Finset.mem_singleton.mp hadd'
                  subst hi_eq
                  have h1' : ¬ i.val ≤ m := by omega
                  have hne_fin : (⟨i.val - (m + 2), by omega⟩ : Fin m) ≠ ⟨j.val - (m + 1), by omega⟩ := by
                    intro heq; apply hjeq; apply Fin.ext
                    have := congrArg Fin.val heq; dsimp [j₀] at this ⊢; omega
                  simp only [h1', hadd_o0, ↓reduceDIte, bipartiteTreeDist, hne_fin, ↓reduceIte]; norm_num
        have hdiff_ge :
            (∑ j : Fin (2 * m + 1),
              (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2)) ≤
            ∑ j : Fin (2 * m + 1),
              (if j.val = 0 then (2 : ℚ) else if j = j₀ then 0 else if j.val ≤ m then 1 else 4) := by
          have hpt : ∀ j : Fin (2 * m + 1),
              (if j.val = 0 then (2 : ℚ) else if j = j₀ then 0 else if j.val ≤ m then 1 else 4) -
              (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) ≥
              (if j.val = 0 then (2 : ℚ) else 0) - (if j = j₀ then (2 : ℚ) else 0) := by
            intro j
            by_cases h0 : j.val = 0
            · have hnej : j ≠ j₀ := by intro h; rw [h] at h0; omega
              simp [h0, hnej]
            · by_cases hjeq : j = j₀
              · subst hjeq
                have hnot1 : ¬ j₀.val ≤ m := by omega
                have hj0ne : j₀ ≠ 0 := fun h => h0 (congrArg Fin.val h)
                simp [hj0ne, hnot1]
              · by_cases h1 : j.val ≤ m
                · simp [h0, hjeq, h1]
                · simp [h0, hjeq, h1]; norm_num
          have hsum_d : (0 : ℚ) ≤ ∑ j : Fin (2 * m + 1),
              ((if j.val = 0 then (2 : ℚ) else 0) - (if j = j₀ then (2 : ℚ) else 0)) := by
            rw [Finset.sum_sub_distrib]
            have ha : (∑ j : Fin (2 * m + 1), if j.val = 0 then (2 : ℚ) else 0) = 2 := by
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m + 1))]
              · simp
              · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [ha]; simp
          have htot := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2 * m + 1)))) => hpt j)
          rw [Finset.sum_sub_distrib] at hsum_d
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htot
          linarith
        have hsum_orig : kMedianCost (bipartiteInstA m) S hS =
            ∑ j : Fin (2 * m + 1), (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) := by
          unfold kMedianCost
          refine Finset.sum_congr rfl (fun j _ => by
            rw [hdS j]; simp [bipartiteInstA, KMedianInstance.ofMetricEmbedding])
        have hsum_new : ∑ j : Fin (2 * m + 1),
            (if j.val = 0 then (2 : ℚ) else if j = j₀ then 0 else if j.val ≤ m then 1 else 4) ≤
            ∑ j : Fin (2 * m + 1), (bipartiteInstA m).w j * clientMinDist (bipartiteInstA m) S' hS' j := by
          refine Finset.sum_le_sum (fun j _ => by
            simp only [bipartiteInstA, KMedianInstance.ofMetricEmbedding, one_mul]; exact hge j)
        linarith
    · -- Case 2: removing `s_{i₀}` (`1 ≤ rm.val ≤ m`) and adding `add ∈ O`
      by_cases hadd_o0 : add.val = m + 1
      · -- Adding `o₀`: every `u_i` stays `≥ 1`, every `o_i` stays `≥ 2`, `s₀` stays `≥ 0`!
        have hge : ∀ j : Fin (2 * m + 1),
            (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) ≤
            clientMinDist (bipartiteInstA m) S' hS' j := by
          intro j
          unfold clientMinDist
          rw [Finset.le_inf'_iff hS']
          intro i hi
          change _ ≤ bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j)
          unfold bipartiteFac bipartiteCliA
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]
            exact (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _
          · by_cases hj1 : j.val ≤ m
            · simp only [hj0, hj1, ↓reduceIte, ↓reduceDIte]
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · by_cases hi1 : i.val ≤ m
                · simp only [hi0, hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
                · by_cases hi2 : i.val = m + 1
                  · simp only [hi0, hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
                  · simp only [hi0, hi1, hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
            · simp only [hj0, hj1, ↓reduceIte, ↓reduceDIte]
              rcases Finset.mem_union.mp hi with hsd | hadd'
              · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
                · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · rw [Finset.mem_singleton.mp hadd']
                have ha : add.val ≠ 0 := by omega
                have hb : ¬ add.val ≤ m := by omega
                simp only [ha, hb, ↓reduceDIte]; simp only [hadd_o0, ↓reduceDIte, bipartiteTreeDist]; norm_num
        have hsum_le : kMedianCost (bipartiteInstA m) S hS ≤
            ∑ j : Fin (2 * m + 1), (bipartiteInstA m).w j * clientMinDist (bipartiteInstA m) S' hS' j := by
          unfold kMedianCost
          refine Finset.sum_le_sum (fun j _ => by
            rw [hdS j]; simp only [bipartiteInstA, KMedianInstance.ofMetricEmbedding, one_mul]; exact hge j)
        linarith
      · -- Adding `o_{j₀}`: `u_{rm}` goes `1 → 3` (`+2`), `o_{j₀}` goes `2 → 0` (`-2`), all others unchanged!
        let u_rm : Fin (2 * m + 1) := ⟨rm.val, by omega⟩
        let j₀ : Fin (2 * m + 1) := ⟨add.val - 1, by omega⟩
        have hge : ∀ j : Fin (2 * m + 1),
            (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
              if j.val = 0 then 0 else if j.val ≤ m then 1 else 2) ≤
            clientMinDist (bipartiteInstA m) S' hS' j := by
          intro j
          unfold clientMinDist
          rw [Finset.le_inf'_iff hS']
          intro i hi
          change _ ≤ bipartiteTreeDist (fun _ => 2) (bipartiteFac i) (bipartiteCliA m j)
          by_cases hju : j = u_rm
          · subst hju
            simp only [eq_self, ↓reduceIte]
            unfold bipartiteFac bipartiteCliA
            have hu0 : u_rm.val ≠ 0 := by dsimp [u_rm]; omega
            have hu1 : u_rm.val ≤ m := by dsimp [u_rm]; omega
            simp only [hu0, hu1, ↓reduceDIte]
            rcases Finset.mem_union.mp hi with hsd | hadd'
            · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
              have hine : i ≠ rm := fun h => (Finset.mem_sdiff.mp hsd).2 (Finset.mem_singleton.mpr h)
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · have hne_fin : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨u_rm.val - 1, by omega⟩ := by
                  intro heq; apply hine; apply Fin.ext
                  have := congrArg Fin.val heq; dsimp [u_rm] at this; omega
                simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist, hne_fin, ↓reduceIte]; norm_num
            · rw [Finset.mem_singleton.mp hadd']
              have ha : add.val ≠ 0 := by omega
              have hb : ¬ add.val ≤ m := by omega
              simp only [ha, hb, hadd_o0, ↓reduceDIte, bipartiteTreeDist]; norm_num
          · simp only [hju, ↓reduceIte]
            by_cases hjeq : j = j₀
            · simp only [hjeq, ↓reduceIte]
              exact (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _
            · simp only [hjeq, ↓reduceIte]
              unfold bipartiteFac bipartiteCliA
              by_cases hj0 : j.val = 0
              · simp only [hj0, ↓reduceIte]
                exact (bipartiteTreeMetricSpace (fun _ => 2) (fun _ => by norm_num)).dist_nonneg _ _
              · by_cases hj1 : j.val ≤ m
                · simp only [hj0, hj1, ↓reduceIte, ↓reduceDIte]
                  by_cases hi0 : i.val = 0
                  · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
                  · by_cases hi1 : i.val ≤ m
                    · simp only [hi0, hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
                    · by_cases hi2 : i.val = m + 1
                      · simp only [hi0, hi1, ↓reduceDIte]
                        simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
                      · simp only [hi0, hi1, hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
                · simp only [hj0, hj1, ↓reduceIte, ↓reduceDIte]
                  rcases Finset.mem_union.mp hi with hsd | hadd'
                  · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
                    by_cases hi0 : i.val = 0
                    · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
                    · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]; norm_num
                  · rw [Finset.mem_singleton.mp hadd']
                    have ha : add.val ≠ 0 := by omega
                    have hb : ¬ add.val ≤ m := by omega
                    have hne_fin : (⟨add.val - (m + 2), by omega⟩ : Fin m) ≠ ⟨j.val - (m + 1), by omega⟩ := by
                      intro heq; apply hjeq; apply Fin.ext
                      have := congrArg Fin.val heq; dsimp [j₀] at this ⊢; omega
                    simp only [ha, hb, hadd_o0, ↓reduceDIte, bipartiteTreeDist, hne_fin, ↓reduceIte]; norm_num
        have hdiff_ge :
            (∑ j : Fin (2 * m + 1), (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2)) ≤
            ∑ j : Fin (2 * m + 1),
              (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
                if j.val = 0 then 0 else if j.val ≤ m then 1 else 2) := by
          have hne_uj : u_rm ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [u_rm, j₀] at this; omega
          have hpt : ∀ j : Fin (2 * m + 1),
              (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
                if j.val = 0 then 0 else if j.val ≤ m then 1 else 2) -
              (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) =
              (if j = u_rm then (2 : ℚ) else 0) - (if j = j₀ then (2 : ℚ) else 0) := by
            intro j
            by_cases hju : j = u_rm
            · subst hju
              have h0 : u_rm.val ≠ 0 := by dsimp [u_rm]; omega
              have h1 : u_rm.val ≤ m := by dsimp [u_rm]; omega
              simp only [eq_self, hne_uj, h0, h1, ↓reduceIte]; norm_num
            · by_cases hjeq : j = j₀
              · subst hjeq
                have h0 : j₀.val ≠ 0 := by dsimp [j₀]; omega
                have h1 : ¬ j₀.val ≤ m := by dsimp [j₀]; omega
                simp only [eq_self, hju, h0, h1, ↓reduceIte]
              · simp [hju, hjeq]
          have hsum_d : (0 : ℚ) = ∑ j : Fin (2 * m + 1),
              ((if j = u_rm then (2 : ℚ) else 0) - (if j = j₀ then (2 : ℚ) else 0)) := by
            rw [Finset.sum_sub_distrib]; simp
          have htot := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2 * m + 1)))) => hpt j)
          rw [Finset.sum_sub_distrib] at hsum_d
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htot
          linarith
        have hsum_orig : kMedianCost (bipartiteInstA m) S hS =
            ∑ j : Fin (2 * m + 1), (if j.val = 0 then (0 : ℚ) else if j.val ≤ m then 1 else 2) := by
          unfold kMedianCost
          refine Finset.sum_congr rfl (fun j _ => by
            rw [hdS j]; simp [bipartiteInstA, KMedianInstance.ofMetricEmbedding])
        have hsum_new : ∑ j : Fin (2 * m + 1),
            (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
              if j.val = 0 then 0 else if j.val ≤ m then 1 else 2) ≤
            ∑ j : Fin (2 * m + 1), (bipartiteInstA m).w j * clientMinDist (bipartiteInstA m) S' hS' j := by
          refine Finset.sum_le_sum (fun j _ => by
            simp only [bipartiteInstA, KMedianInstance.ofMetricEmbedding, one_mul]; exact hge j)
        linarith

/-- **Bipartite Graph `1`-Swap Family B (`bipartiteFamilyB_is_one_swap_local_opt`):**
For EVERY `m ≥ 2`:
1. `kMedianCost (bipartiteInstB m) S = 3m - 1` and `kMedianCost (bipartiteInstB m) O = m`;
2. `S` is a genuine `1`-swap local optimum (`IsPSwapLocalOpt (bipartiteInstB m) (m + 1) 1 S`);
3. Ratio `cost(S) / cost(O) = (3m - 1) / m = 3 - 1 / m → 3` (strictly exceeding `2` ALREADY at
   `m = 2`: `5 / 2 > 2`). -/
theorem bipartiteFamilyB_is_one_swap_local_opt (m : ℕ) (hm : 2 ≤ m) :
    kMedianCost (bipartiteInstB m) (bipartiteLocalS m) (bipartiteLocalS_nonempty m) =
      3 * (m : ℚ) - 1 ∧
    kMedianCost (bipartiteInstB m) (bipartiteOptO m) (bipartiteOptO_nonempty m) = (m : ℚ) ∧
    IsPSwapLocalOpt (bipartiteInstB m) (m + 1) 1 (bipartiteLocalS m) (bipartiteLocalS_nonempty m) := by
  let S := bipartiteLocalS m
  let O := bipartiteOptO m
  have hS := bipartiteLocalS_nonempty m
  have hO := bipartiteOptO_nonempty m
  have he_nn : ∀ i : Fin m, 0 ≤ eLenB m i := fun i => by unfold eLenB; split_ifs <;> norm_num
  have hdS : ∀ j : Fin (2 * m),
      clientMinDist (bipartiteInstB m) S hS j =
        if j.val < m then 1 else if j.val = m then 1 else 2 := by
    intro j
    unfold clientMinDist bipartiteInstB KMedianInstance.ofMetricEmbedding bipartiteTreeMetricSpace
    dsimp only
    by_cases h1 : j.val < m
    · simp only [h1, ↓reduceIte]
      apply le_antisymm
      · let fj : Fin (2 * m + 2) := ⟨j.val + 1, by omega⟩
        refine (Finset.inf'_le
          (f := fun i => bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ fj, by dsimp [fj]; omega⟩)).trans_eq ?_
        unfold bipartiteFac bipartiteCliB
        have ha : fj.val ≠ 0 := by dsimp [fj]; omega
        have hb : fj.val ≤ m := by dsimp [fj]; omega
        have hidx : (⟨fj.val - 1, by omega⟩ : Fin m) = ⟨j.val, h1⟩ :=
          Fin.ext (by simp [fj])
        simp [ha, hb, h1, bipartiteTreeDist, hidx]
      · rw [Finset.le_inf'_iff hS]
        intro i hi
        have him : i.val ≤ m := (Finset.mem_filter.mp hi).2
        unfold bipartiteFac bipartiteCliB
        simp only [h1, ↓reduceDIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
        · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
    · simp only [h1, ↓reduceIte]
      have hmin_e : S.inf' hS
          (fun i => bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j)) =
          eLenB m ⟨j.val - m, by omega⟩ := by
        apply le_antisymm
        · refine (Finset.inf'_le
            (f := fun i => bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * m + 2)),
              Nat.zero_le m⟩)).trans_eq ?_
          simp [bipartiteFac, bipartiteCliB, h1, bipartiteTreeDist]
        · rw [Finset.le_inf'_iff hS]
          intro i hi
          have him : i.val ≤ m := (Finset.mem_filter.mp hi).2
          unfold bipartiteFac bipartiteCliB
          simp only [h1, ↓reduceDIte]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; exact le_refl _
          · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]; linarith
      change S.inf' hS _ = _
      rw [hmin_e]
      unfold eLenB
      by_cases hjm : j.val = m
      · simp [hjm]
      · have h0 : j.val - m ≠ 0 := by omega
        simp [hjm, h0]
  have hcostS : kMedianCost (bipartiteInstB m) S hS = 3 * (m : ℚ) - 1 := by
    unfold kMedianCost
    have hpt : ∀ j : Fin (2 * m),
        (bipartiteInstB m).w j * clientMinDist (bipartiteInstB m) S hS j =
          (if j.val < m then (1 : ℚ) else 2) - (if j.val = m then (1 : ℚ) else 0) := by
      intro j
      rw [hdS j]; simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]
      by_cases h1 : j.val < m
      · have hne : j.val ≠ m := by omega
        simp [h1, hne]
      · by_cases hjm : j.val = m
        · simp [hjm]; norm_num
        · simp [h1, hjm]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib]
    have hfirst : (∑ j : Fin (2 * m), if j.val < m then (1 : ℚ) else 2) = 3 * (m : ℚ) := by
      have hsp : ∀ j : Fin (2 * m),
          (if j.val < m then (1 : ℚ) else 2) = 2 - (if j.val < m then (1 : ℚ) else 0) := by
        intro j; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl (fun j _ => hsp j), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun j : Fin (2 * m) => j.val < m)).card = m := by
        have hbij : Finset.univ.filter (fun j : Fin (2 * m) => j.val < m) =
            (Finset.range m).attach.image
              (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hlt; exact ⟨j.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      rw [hcard]; push_cast; ring
    have hsec : (∑ j : Fin (2 * m), if j.val = m then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m))]
      · simp
      · intro b _ hb; have : b.val ≠ m := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfirst, hsec]
  have hdO : ∀ j : Fin (2 * m),
      clientMinDist (bipartiteInstB m) O hO j = if j.val < m then 1 else 0 := by
    intro j
    unfold clientMinDist bipartiteInstB KMedianInstance.ofMetricEmbedding bipartiteTreeMetricSpace
    dsimp only
    by_cases h1 : j.val < m
    · simp only [h1, ↓reduceIte]
      apply le_antisymm
      · refine (Finset.inf'_le
          (f := fun i => bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨m + 1, by omega⟩ : Fin (2 * m + 2)),
            le_refl _⟩)).trans_eq ?_
        unfold bipartiteFac bipartiteCliB
        have hb : ¬ m + 1 ≤ m := by omega
        simp [hb, h1, bipartiteTreeDist]
      · rw [Finset.le_inf'_iff hO]
        intro i hi
        have him : m + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        unfold bipartiteFac bipartiteCliB
        have ha : i.val ≠ 0 := by omega
        have hb : ¬ i.val ≤ m := by omega
        simp only [ha, hb, h1, ↓reduceDIte]
        by_cases h2 : i.val = m + 1
        · simp only [h2, ↓reduceDIte, bipartiteTreeDist]; norm_num
        · simp only [h2, ↓reduceDIte, bipartiteTreeDist]
          linarith [he_nn ⟨i.val - (m + 2), by omega⟩]
    · simp only [h1, ↓reduceIte]
      apply le_antisymm
      · let fj : Fin (2 * m + 2) := ⟨j.val + 2, by omega⟩
        refine (Finset.inf'_le
          (f := fun i => bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ fj, by dsimp [fj]; omega⟩)).trans_eq ?_
        unfold bipartiteFac bipartiteCliB
        have ha : fj.val ≠ 0 := by dsimp [fj]; omega
        have hb : ¬ fj.val ≤ m := by dsimp [fj]; omega
        have hc : fj.val ≠ m + 1 := by dsimp [fj]; omega
        have hidx : (⟨fj.val - (m + 2), by omega⟩ : Fin m) = ⟨j.val - m, by omega⟩ :=
          Fin.ext (by dsimp [fj]; omega)
        simp [ha, hb, hc, h1, bipartiteTreeDist, hidx]
      · exact (Finset.le_inf'_iff hO _).mpr (fun i _ =>
          (bipartiteTreeMetricSpace (eLenB m) he_nn).dist_nonneg _ _)
  have hcostO : kMedianCost (bipartiteInstB m) O hO = (m : ℚ) := by
    unfold kMedianCost
    have hpt : ∀ j : Fin (2 * m),
        (bipartiteInstB m).w j * clientMinDist (bipartiteInstB m) O hO j =
          if j.val < m then (1 : ℚ) else 0 := by
      intro j; rw [hdO j]; simp [bipartiteInstB, KMedianInstance.ofMetricEmbedding]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun j : Fin (2 * m) => j.val < m)).card = m := by
      have hbij : Finset.univ.filter (fun j : Fin (2 * m) => j.val < m) =
          (Finset.range m).attach.image
            (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hlt; exact ⟨j.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    exact_mod_cast hcard
  refine ⟨hcostS, hcostO, bipartiteLocalS_card m, ?_⟩
  intro S_out S_in hOut hEqCard hPos hLe1 hS'
  have hOut1 : S_out.card = 1 := by omega
  have hIn1 : S_in.card = 1 := by omega
  obtain ⟨rm, rfl⟩ := Finset.card_eq_one.mp hOut1
  obtain ⟨add, rfl⟩ := Finset.card_eq_one.mp hIn1
  have hrmS : rm ∈ S := hOut (Finset.mem_singleton_self rm)
  have hrm_le : rm.val ≤ m := (Finset.mem_filter.mp hrmS).2
  let S' := (S \ {rm}) ∪ {add}
  by_cases haddS : add ∈ S
  · exact kMedianCost_anti (bipartiteInstB m) hS' hS
      (Finset.union_subset Finset.sdiff_subset (Finset.singleton_subset_iff.mpr haddS))
  · have hadd_gt : m + 1 ≤ add.val := by
      by_contra hlt
      exact haddS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    by_cases hrm0 : rm.val = 0
    · -- Case 1: removing `s₀`
      by_cases hadd_o0 : add.val = m + 1
      · -- Adding `o₀`: every `u_i` pays `≥ 1`, every `o_j` pays `≥ 2 + eLenB j ≥ eLenB j`!
        unfold kMedianCost
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [hdS j]; simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]
        unfold clientMinDist
        rw [Finset.le_inf'_iff hS']
        intro i hi
        have hi_ne0 : i.val ≠ 0 := by
          rcases Finset.mem_union.mp hi with hsd | hadd'
          · intro h0; apply (Finset.mem_sdiff.mp hsd).2
            exact Finset.mem_singleton.mpr (Fin.ext (by omega))
          · rw [Finset.mem_singleton.mp hadd']; omega
        change _ ≤ bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j)
        unfold bipartiteFac bipartiteCliB
        simp only [hi_ne0, ↓reduceDIte]
        by_cases hj1 : j.val < m
        · simp only [hj1, ↓reduceIte, ↓reduceDIte]
          by_cases hi1 : i.val ≤ m
          · simp only [hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
          · by_cases hi2 : i.val = m + 1
            · simp only [hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
            · simp only [hi1, hi2, ↓reduceDIte, bipartiteTreeDist]
              linarith [he_nn ⟨i.val - (m + 2), by omega⟩]
        · simp only [hj1, ↓reduceIte, ↓reduceDIte]
          rcases Finset.mem_union.mp hi with hsd | hadd'
          · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
            simp only [him, ↓reduceDIte, bipartiteTreeDist]
            have := he_nn ⟨j.val - m, by omega⟩
            split_ifs <;> linarith
          · have hi_eq : i = add := Finset.mem_singleton.mp hadd'
            subst hi_eq
            have hb : ¬ i.val ≤ m := by omega
            simp only [hb, ↓reduceDIte]; simp only [hadd_o0, ↓reduceDIte, bipartiteTreeDist]
            have := he_nn ⟨j.val - m, by omega⟩
            split_ifs <;> linarith
      · -- Adding `o_{j₀}` (`add.val = m + 2 + j₀`): `o_{j₀}` drops by `eLenB j₀`, EVERY OTHER
        -- `o_j` (`j ≠ j₀`, at least `m - 1 ≥ 1` of them!) rises by `eLenB j₀` (`4 + eLenB j ≥ eLenB j + eLenB j₀`!)!
        let idx0 : Fin m := ⟨add.val - (m + 2), by omega⟩
        let j₀ : Fin (2 * m) := ⟨m + idx0.val, by omega⟩
        have he_le2 : eLenB m idx0 ≤ 2 := by unfold eLenB; split_ifs <;> norm_num
        have hge : ∀ j : Fin (2 * m),
            (if j.val < m then (1 : ℚ)
             else if j = j₀ then 0
             else eLenB m ⟨j.val - m, by omega⟩ + eLenB m idx0) ≤
            clientMinDist (bipartiteInstB m) S' hS' j := by
          intro j
          unfold clientMinDist
          rw [Finset.le_inf'_iff hS']
          intro i hi
          have hi_ne0 : i.val ≠ 0 := by
            rcases Finset.mem_union.mp hi with hsd | hadd'
            · intro h0; apply (Finset.mem_sdiff.mp hsd).2
              exact Finset.mem_singleton.mpr (Fin.ext (by omega))
            · rw [Finset.mem_singleton.mp hadd']; omega
          change _ ≤ bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j)
          unfold bipartiteFac bipartiteCliB
          simp only [hi_ne0, ↓reduceDIte]
          by_cases hj1 : j.val < m
          · simp only [hj1, ↓reduceIte, ↓reduceDIte]
            by_cases hi1 : i.val ≤ m
            · simp only [hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
            · by_cases hi2 : i.val = m + 1
              · simp only [hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · simp only [hi1, hi2, ↓reduceDIte, bipartiteTreeDist]
                linarith [he_nn ⟨i.val - (m + 2), by omega⟩]
          · simp only [hj1, ↓reduceIte, ↓reduceDIte]
            by_cases hjeq : j = j₀
            · simp only [hjeq, ↓reduceIte]
              exact (bipartiteTreeMetricSpace (eLenB m) he_nn).dist_nonneg _ _
            · simp only [hjeq, ↓reduceIte]
              rcases Finset.mem_union.mp hi with hsd | hadd'
              · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
                simp only [him, ↓reduceDIte, bipartiteTreeDist]
                linarith
              · have hi_eq : i = add := Finset.mem_singleton.mp hadd'
                subst hi_eq
                have hb : ¬ i.val ≤ m := by omega
                have hne_fin : idx0 ≠ ⟨j.val - m, by omega⟩ := by
                  intro heq; apply hjeq; apply Fin.ext
                  have := congrArg Fin.val heq; dsimp [j₀, idx0] at this ⊢; omega
                simp only [hb, hadd_o0, ↓reduceDIte, bipartiteTreeDist]
                change eLenB m ⟨j.val - m, by omega⟩ + eLenB m idx0 ≤
                  if idx0 = ⟨j.val - m, by omega⟩ then 0 else eLenB m idx0 + eLenB m ⟨j.val - m, by omega⟩
                simp only [hne_fin, ↓reduceIte]
                linarith
        -- Pick ANY second `j₁ ≠ j₀` with `m ≤ j₁.val` (exists because `m ≥ 2`!)
        let idx1 : Fin m := if idx0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        let j₁ : Fin (2 * m) := ⟨m + idx1.val, by omega⟩
        have hj1_ne_j0 : j₁ ≠ j₀ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [j₁, j₀, idx1] at hv
          split_ifs at hv with h0
          · dsimp only [idx0] at hv h0; omega
          · dsimp only [idx0] at hv h0; omega
        have hdiff_ge :
            (∑ j : Fin (2 * m), (if j.val < m then (1 : ℚ) else eLenB m ⟨j.val - m, by omega⟩)) ≤
            ∑ j : Fin (2 * m),
              (if j.val < m then (1 : ℚ)
               else if j = j₀ then 0
               else eLenB m ⟨j.val - m, by omega⟩ + eLenB m idx0) := by
          have hpt : ∀ j : Fin (2 * m),
              (if j.val < m then (1 : ℚ)
               else if j = j₀ then 0
               else eLenB m ⟨j.val - m, by omega⟩ + eLenB m idx0) -
              (if j.val < m then (1 : ℚ) else eLenB m ⟨j.val - m, by omega⟩) ≥
              (if j = j₁ then eLenB m idx0 else 0) - (if j = j₀ then eLenB m idx0 else 0) := by
            intro j
            by_cases hj1 : j.val < m
            · have hne0 : j ≠ j₀ := by intro h; rw [h] at hj1; dsimp [j₀] at hj1; omega
              have hne1 : j ≠ j₁ := by intro h; rw [h] at hj1; dsimp [j₁] at hj1; omega
              simp [hj1, hne0, hne1]
            · by_cases hjeq : j = j₀
              · subst hjeq
                have heq_idx : (⟨j₀.val - m, by omega⟩ : Fin m) = idx0 := Fin.ext (by dsimp [j₀]; omega)
                simp [hj1, Ne.symm hj1_ne_j0, heq_idx]
              · by_cases hj1eq : j = j₁
                · subst hj1eq
                  have hlt1 : ¬ j₁.val < m := by dsimp [j₁]; omega
                  simp only [hlt1, hj1_ne_j0, eq_self, ↓reduceIte]; linarith
                · simp only [hj1, hjeq, hj1eq, ↓reduceIte, sub_zero]
                  linarith [he_nn idx0]
          have hsum_d : (0 : ℚ) = ∑ j : Fin (2 * m),
              ((if j = j₁ then eLenB m idx0 else 0) - (if j = j₀ then eLenB m idx0 else 0)) := by
            rw [Finset.sum_sub_distrib]; simp
          have htot := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2 * m)))) => hpt j)
          rw [Finset.sum_sub_distrib] at hsum_d
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htot
          linarith
        have horig_eq : kMedianCost (bipartiteInstB m) S hS =
            ∑ j : Fin (2 * m), (if j.val < m then (1 : ℚ) else eLenB m ⟨j.val - m, by omega⟩) := by
          unfold kMedianCost
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hdS j]; simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]
          by_cases h1 : j.val < m
          · simp [h1]
          · simp only [h1, ↓reduceIte, eLenB]
            by_cases hjm : j.val = m
            · simp [hjm]
            · have : j.val - m ≠ 0 := by omega
              simp [hjm, this]
        have hnew_ge : ∑ j : Fin (2 * m),
            (if j.val < m then (1 : ℚ)
             else if j = j₀ then 0
             else eLenB m ⟨j.val - m, by omega⟩ + eLenB m idx0) ≤
            kMedianCost (bipartiteInstB m) S' hS' := by
          unfold kMedianCost
          refine Finset.sum_le_sum (fun j _ => by
            simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]; exact hge j)
        linarith
    · -- Case 2: removing `s_{i₀}` (`1 ≤ rm.val ≤ m`) and adding `add ∈ O`
      by_cases hadd_o0 : add.val = m + 1
      · -- Adding `o₀`: every `u_i` stays `≥ 1`, every `o_j` stays `≥ eLenB j`!
        unfold kMedianCost
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [hdS j]; simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]
        unfold clientMinDist
        rw [Finset.le_inf'_iff hS']
        intro i hi
        change _ ≤ bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j)
        unfold bipartiteFac bipartiteCliB
        by_cases hj1 : j.val < m
        · simp only [hj1, ↓reduceIte, ↓reduceDIte]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
          · by_cases hi1 : i.val ≤ m
            · simp only [hi0, hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
            · by_cases hi2 : i.val = m + 1
              · simp only [hi0, hi1, ↓reduceDIte]; simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · simp only [hi0, hi1, hi2, ↓reduceDIte, bipartiteTreeDist]
                linarith [he_nn ⟨i.val - (m + 2), by omega⟩]
        · simp only [hj1, ↓reduceIte, ↓reduceDIte]
          rcases Finset.mem_union.mp hi with hsd | hadd'
          · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceDIte, bipartiteTreeDist, eLenB]
              by_cases hjm : j.val = m
              · simp [hjm]
              · have : j.val - m ≠ 0 := by omega
                simp [hjm, this]
            · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]
              have := he_nn ⟨j.val - m, by omega⟩
              split_ifs <;> linarith
          · rw [Finset.mem_singleton.mp hadd']
            have ha : add.val ≠ 0 := by omega
            have hb : ¬ add.val ≤ m := by omega
            simp only [ha, hb, ↓reduceDIte]; simp only [hadd_o0, ↓reduceDIte, bipartiteTreeDist]
            have := he_nn ⟨j.val - m, by omega⟩
            split_ifs <;> linarith
      · -- Adding `o_{j₀}`: `u_{rm-1}` goes `1 → 3` (`+2`), `o_{j₀}` goes `eLenB j₀ → 0` (`≥ -2`), net `≥ 0`!
        let idx0 : Fin m := ⟨add.val - (m + 2), by omega⟩
        let u_rm : Fin (2 * m) := ⟨rm.val - 1, by omega⟩
        let j₀ : Fin (2 * m) := ⟨m + idx0.val, by omega⟩
        have hge : ∀ j : Fin (2 * m),
            (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
              if j.val < m then 1 else eLenB m ⟨j.val - m, by omega⟩) ≤
            clientMinDist (bipartiteInstB m) S' hS' j := by
          intro j
          unfold clientMinDist
          rw [Finset.le_inf'_iff hS']
          intro i hi
          change _ ≤ bipartiteTreeDist (eLenB m) (bipartiteFac i) (bipartiteCliB m j)
          by_cases hju : j = u_rm
          · subst hju
            simp only [eq_self, ↓reduceIte]
            unfold bipartiteFac bipartiteCliB
            have hu1 : u_rm.val < m := by dsimp [u_rm]; omega
            simp only [hu1, ↓reduceDIte]
            rcases Finset.mem_union.mp hi with hsd | hadd'
            · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
              have hine : i ≠ rm := fun h => (Finset.mem_sdiff.mp hsd).2 (Finset.mem_singleton.mpr h)
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
              · have hne_fin : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨u_rm.val, hu1⟩ := by
                  intro heq; apply hine; apply Fin.ext
                  have := congrArg Fin.val heq; dsimp [u_rm] at this; omega
                simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist, hne_fin, ↓reduceIte]; norm_num
            · rw [Finset.mem_singleton.mp hadd']
              have ha : add.val ≠ 0 := by omega
              have hb : ¬ add.val ≤ m := by omega
              simp only [ha, hb, hadd_o0, ↓reduceDIte, bipartiteTreeDist]
              linarith [he_nn ⟨add.val - (m + 2), by omega⟩]
          · simp only [hju, ↓reduceIte]
            by_cases hjeq : j = j₀
            · simp only [hjeq, ↓reduceIte]
              exact (bipartiteTreeMetricSpace (eLenB m) he_nn).dist_nonneg _ _
            · simp only [hjeq, ↓reduceIte]
              unfold bipartiteFac bipartiteCliB
              by_cases hj1 : j.val < m
              · simp only [hj1, ↓reduceIte, ↓reduceDIte]
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; norm_num
                · by_cases hi1 : i.val ≤ m
                  · simp only [hi0, hi1, ↓reduceDIte, bipartiteTreeDist]; split_ifs <;> norm_num
                  · by_cases hi2 : i.val = m + 1
                    · simp only [hi0, hi1, ↓reduceDIte]
                      simp only [hi2, ↓reduceDIte, bipartiteTreeDist]; norm_num
                    · simp only [hi0, hi1, hi2, ↓reduceDIte, bipartiteTreeDist]
                      linarith [he_nn ⟨i.val - (m + 2), by omega⟩]
              · simp only [hj1, ↓reduceIte, ↓reduceDIte]
                rcases Finset.mem_union.mp hi with hsd | hadd'
                · have him : i.val ≤ m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
                  by_cases hi0 : i.val = 0
                  · simp only [hi0, ↓reduceDIte, bipartiteTreeDist]; exact le_refl _
                  · simp only [hi0, him, ↓reduceDIte, bipartiteTreeDist]; linarith
                · rw [Finset.mem_singleton.mp hadd']
                  have ha : add.val ≠ 0 := by omega
                  have hb : ¬ add.val ≤ m := by omega
                  have hne_fin : idx0 ≠ ⟨j.val - m, by omega⟩ := by
                    intro heq; apply hjeq; apply Fin.ext
                    have := congrArg Fin.val heq; dsimp [j₀, idx0] at this ⊢; omega
                  simp only [ha, hb, hadd_o0, ↓reduceDIte, bipartiteTreeDist]
                  change eLenB m ⟨j.val - m, by omega⟩ ≤
                    if idx0 = ⟨j.val - m, by omega⟩ then 0 else eLenB m idx0 + eLenB m ⟨j.val - m, by omega⟩
                  simp only [hne_fin, ↓reduceIte]
                  linarith [he_nn idx0]
        have hdiff_ge :
            (∑ j : Fin (2 * m), (if j.val < m then (1 : ℚ) else eLenB m ⟨j.val - m, by omega⟩)) ≤
            ∑ j : Fin (2 * m),
              (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
                if j.val < m then 1 else eLenB m ⟨j.val - m, by omega⟩) := by
          have hne_uj : u_rm ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [u_rm, j₀] at this; omega
          have he_le2 : eLenB m idx0 ≤ 2 := by unfold eLenB; split_ifs <;> norm_num
          have hpt : ∀ j : Fin (2 * m),
              (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
                if j.val < m then 1 else eLenB m ⟨j.val - m, by omega⟩) -
              (if j.val < m then (1 : ℚ) else eLenB m ⟨j.val - m, by omega⟩) ≥
              (if j = u_rm then (2 : ℚ) else 0) - (if j = j₀ then (2 : ℚ) else 0) := by
            intro j
            by_cases hju : j = u_rm
            · subst hju
              have h1 : u_rm.val < m := by dsimp [u_rm]; omega
              simp [hne_uj, h1]; norm_num
            · by_cases hjeq : j = j₀
              · subst hjeq
                have h1 : ¬ j₀.val < m := by dsimp [j₀]; omega
                have heq_idx : (⟨j₀.val - m, by omega⟩ : Fin m) = idx0 := Fin.ext (by dsimp [j₀]; omega)
                simp [hju, h1, heq_idx]; linarith
              · simp [hju, hjeq]
          have hsum_d : (0 : ℚ) = ∑ j : Fin (2 * m),
              ((if j = u_rm then (2 : ℚ) else 0) - (if j = j₀ then (2 : ℚ) else 0)) := by
            rw [Finset.sum_sub_distrib]; simp
          have htot := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2 * m)))) => hpt j)
          rw [Finset.sum_sub_distrib] at hsum_d
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htot
          linarith
        have horig_eq : kMedianCost (bipartiteInstB m) S hS =
            ∑ j : Fin (2 * m), (if j.val < m then (1 : ℚ) else eLenB m ⟨j.val - m, by omega⟩) := by
          unfold kMedianCost
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hdS j]; simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]
          by_cases h1 : j.val < m
          · simp [h1]
          · simp only [h1, ↓reduceIte, eLenB]
            by_cases hjm : j.val = m
            · simp [hjm]
            · have : j.val - m ≠ 0 := by omega
              simp [hjm, this]
        have hnew_ge : ∑ j : Fin (2 * m),
            (if j = u_rm then (3 : ℚ) else if j = j₀ then 0 else
              if j.val < m then 1 else eLenB m ⟨j.val - m, by omega⟩) ≤
            kMedianCost (bipartiteInstB m) S' hS' := by
          unfold kMedianCost
          refine Finset.sum_le_sum (fun j _ => by
            simp only [bipartiteInstB, KMedianInstance.ofMetricEmbedding, one_mul]; exact hge j)
        linarith

/-- Decoding `Fin (3 * m + 2) → BipartiteNode m` for executable Floyd–Warshall verification. -/
def decodeBipartiteNode (m : ℕ) (v : Fin (3 * m + 2)) : BipartiteNode m :=
  if h0 : v.val = 0 then .s0
  else if h1 : v.val = 1 then .o0
  else if h2 : v.val < m + 2 then .sLeaf ⟨v.val - 2, by omega⟩
  else if h3 : v.val < 2 * m + 2 then .oLeaf ⟨v.val - (m + 2), by omega⟩
  else .uMid ⟨v.val - (2 * m + 2), by omega⟩

/-- Direct edge weight matrix `W` (infinite sentinel `100`) of the bipartite tree graph for
`eLen : Fin m → ℚ`. -/
def bipartiteEdgeWeight (m : ℕ) (eLen : Fin m → ℚ) (u v : Fin (3 * m + 2)) : ℚ :=
  if u = v then 0
  else match decodeBipartiteNode m u, decodeBipartiteNode m v with
  | .s0, .o0 => 2
  | .o0, .s0 => 2
  | .s0, .oLeaf j => eLen j
  | .oLeaf j, .s0 => eLen j
  | .o0, .uMid _ => 1
  | .uMid _, .o0 => 1
  | .uMid i, .sLeaf j => if i = j then 1 else 100
  | .sLeaf i, .uMid j => if i = j then 1 else 100
  | _, _ => 100

/-- Encoding `BipartiteNode m → Fin (3 * m + 2)` inverse to `decodeBipartiteNode`. -/
def encodeBipartiteNode (m : ℕ) : BipartiteNode m → Fin (3 * m + 2)
  | .s0 => ⟨0, by omega⟩
  | .o0 => ⟨1, by omega⟩
  | .sLeaf i => ⟨2 + i.val, by omega⟩
  | .oLeaf i => ⟨m + 2 + i.val, by omega⟩
  | .uMid i => ⟨2 * m + 2 + i.val, by omega⟩

private theorem decode_encode_bipartite (m : ℕ) (x : BipartiteNode m) :
    decodeBipartiteNode m (encodeBipartiteNode m x) = x := by
  cases x with
  | s0 => simp [encodeBipartiteNode, decodeBipartiteNode]
  | o0 => simp [encodeBipartiteNode, decodeBipartiteNode]
  | sLeaf i =>
    unfold encodeBipartiteNode decodeBipartiteNode
    have h0 : 2 + i.val ≠ 0 := by omega
    have h1 : 2 + i.val ≠ 1 := by omega
    have h2 : 2 + i.val < m + 2 := by omega
    simp only [h0, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  | oLeaf i =>
    unfold encodeBipartiteNode decodeBipartiteNode
    have h0 : m + 2 + i.val ≠ 0 := by omega
    have h1 : m + 2 + i.val ≠ 1 := by omega
    have h2 : ¬ m + 2 + i.val < m + 2 := by omega
    have h3 : m + 2 + i.val < 2 * m + 2 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  | uMid i =>
    unfold encodeBipartiteNode decodeBipartiteNode
    have h0 : 2 * m + 2 + i.val ≠ 0 := by omega
    have h1 : 2 * m + 2 + i.val ≠ 1 := by omega
    have h2 : ¬ 2 * m + 2 + i.val < m + 2 := by omega
    have h3 : ¬ 2 * m + 2 + i.val < 2 * m + 2 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega

private theorem encode_decode_bipartite (m : ℕ) (u : Fin (3 * m + 2)) :
    encodeBipartiteNode m (decodeBipartiteNode m u) = u := by
  unfold decodeBipartiteNode
  split_ifs <;> apply Fin.ext <;> simp [encodeBipartiteNode] <;> omega

private theorem floydWarshall_le_init (n : ℕ) (W : Fin n → Fin n → ℚ) (u v : Fin n) :
    floydWarshall n W u v ≤ W u v := by
  unfold floydWarshall
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℚ),
      (L.foldl (fun D k => floydStep n k D) D) u v ≤ D u v := by
    intro L
    induction L with
    | nil => intro D; exact le_refl _
    | cons k rest ih =>
      intro D
      simp only [List.foldl_cons]
      exact le_trans (ih _) (min_le_left _ _)
  exact hfold (List.finRange n) W

private theorem le_floydWarshall_of_metric (n : ℕ) (W : Fin n → Fin n → ℚ)
    (M : FiniteMetricSpace (Fin n)) (hMW : ∀ u v, M.dist u v ≤ W u v) :
    ∀ u v, M.dist u v ≤ floydWarshall n W u v := by
  unfold floydWarshall
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℚ),
      (∀ u v, M.dist u v ≤ D u v) →
      ∀ u v, M.dist u v ≤ (L.foldl (fun D k => floydStep n k D) D) u v := by
    intro L
    induction L with
    | nil => intro D hD u v; exact hD u v
    | cons k rest ih =>
      intro D hD u v
      simp only [List.foldl_cons]
      apply ih
      intro i j
      unfold floydStep
      exact le_min (hD i j) (le_trans (M.dist_tri i k j) (add_le_add (hD i k) (hD k j)))
  exact hfold (List.finRange n) W hMW

/-- **Universal Floyd–Warshall Equivalence on the Bipartite Tree Family
(`floydWarshall_eq_bipartiteTreeDist`):**
For EVERY `m : ℕ` and every branch-length profile `eLen : Fin m → ℚ` with `0 ≤ eLen i ≤ 2`,
`floydWarshall (3 * m + 2) (bipartiteEdgeWeight m eLen)` equals `bipartiteTreeDist eLen`
identically on all vertex pairs `(u, v)`. -/
theorem floydWarshall_eq_bipartiteTreeDist (m : ℕ) (eLen : Fin m → ℚ)
    (he0 : ∀ i, 0 ≤ eLen i) (he2 : ∀ i, eLen i ≤ 2) (u v : Fin (3 * m + 2)) :
    floydWarshall (3 * m + 2) (bipartiteEdgeWeight m eLen) u v =
      bipartiteTreeDist eLen (decodeBipartiteNode m u) (decodeBipartiteNode m v) := by
  let W := bipartiteEdgeWeight m eLen
  have hW_self : ∀ i, W i i = 0 := fun i => by simp [W, bipartiteEdgeWeight]
  have hW_symm : ∀ i j, W i j = W j i := by
    intro i j
    unfold W bipartiteEdgeWeight
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      cases decodeBipartiteNode m i <;> cases decodeBipartiteNode m j <;> simp [eq_comm]
  have hW_nn : ∀ i j, 0 ≤ W i j := by
    intro i j
    unfold W bipartiteEdgeWeight
    split_ifs
    · norm_num
    · cases decodeBipartiteNode m i <;> cases decodeBipartiteNode m j <;> dsimp only <;>
        first | exact he0 _ | (split_ifs <;> norm_num) | norm_num
  let M_tree := bipartiteTreeMetricSpace eLen he0
  let M_pull : FiniteMetricSpace (Fin (3 * m + 2)) :=
    { dist := fun a b => M_tree.dist (decodeBipartiteNode m a) (decodeBipartiteNode m b)
      dist_self := fun a => M_tree.dist_self _
      dist_symm := fun a b => M_tree.dist_symm _ _
      dist_tri := fun a b c => M_tree.dist_tri _ _ _ }
  have hMW : ∀ a b, M_pull.dist a b ≤ W a b := by
    intro a b
    dsimp only [M_pull, M_tree, bipartiteTreeMetricSpace, W]
    unfold bipartiteEdgeWeight
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      exact le_of_eq (M_tree.dist_self (decodeBipartiteNode m a))
    · simp only [hab, ↓reduceIte]
      have hne_dec : decodeBipartiteNode m a ≠ decodeBipartiteNode m b := fun h =>
        hab (by rw [← encode_decode_bipartite m a, ← encode_decode_bipartite m b, h])
      have ha_bd : match decodeBipartiteNode m a with
        | .oLeaf i => 0 ≤ eLen i ∧ eLen i ≤ 2 | _ => True := by
        cases decodeBipartiteNode m a <;> first | trivial | exact ⟨he0 _, he2 _⟩
      have hb_bd : match decodeBipartiteNode m b with
        | .oLeaf i => 0 ≤ eLen i ∧ eLen i ≤ 2 | _ => True := by
        cases decodeBipartiteNode m b <;> first | trivial | exact ⟨he0 _, he2 _⟩
      cases ha : decodeBipartiteNode m a <;> cases hb : decodeBipartiteNode m b <;>
        simp only [ha, hb] at ha_bd hb_bd hne_dec <;>
        simp only [bipartiteTreeDist]
      all_goals repeat split_ifs
      all_goals linarith
  have hLB : bipartiteTreeDist eLen (decodeBipartiteNode m u) (decodeBipartiteNode m v) ≤
      floydWarshall (3 * m + 2) W u v :=
    le_floydWarshall_of_metric (3 * m + 2) W M_pull hMW u v
  have hFW := floydWarshall_isMetric (3 * m + 2) W hW_self hW_symm hW_nn
  let FW : FiniteMetricSpace (Fin (3 * m + 2)) :=
    { dist := floydWarshall (3 * m + 2) W
      dist_self := hFW.1
      dist_symm := hFW.2.1
      dist_tri := fun a b c => hFW.2.2 a b c }
  have hfw_le : ∀ a b, FW.dist a b ≤ W a b := floydWarshall_le_init (3 * m + 2) W
  -- Upper bounds on the 4 elementary tree edges via `floydWarshall_le_init`:
  have h_s0_o0 : FW.dist (encodeBipartiteNode m .s0) (encodeBipartiteNode m .o0) ≤ 2 := by
    have h := hfw_le (encodeBipartiteNode m .s0) (encodeBipartiteNode m .o0)
    have hne : encodeBipartiteNode m .s0 ≠ encodeBipartiteNode m .o0 := by
      intro heq; have := congrArg Fin.val heq; simp [encodeBipartiteNode] at this
    simpa [W, bipartiteEdgeWeight, hne, decode_encode_bipartite] using h
  have h_s0_oL : ∀ i : Fin m,
      FW.dist (encodeBipartiteNode m .s0) (encodeBipartiteNode m (.oLeaf i)) ≤ eLen i := by
    intro i
    have h := hfw_le (encodeBipartiteNode m .s0) (encodeBipartiteNode m (.oLeaf i))
    have hne : encodeBipartiteNode m .s0 ≠ encodeBipartiteNode m (.oLeaf i) := by
      intro heq; have := congrArg Fin.val heq; simp [encodeBipartiteNode] at this; omega
    simpa [W, bipartiteEdgeWeight, hne, decode_encode_bipartite] using h
  have h_o0_uM : ∀ i : Fin m,
      FW.dist (encodeBipartiteNode m .o0) (encodeBipartiteNode m (.uMid i)) ≤ 1 := by
    intro i
    have h := hfw_le (encodeBipartiteNode m .o0) (encodeBipartiteNode m (.uMid i))
    have hne : encodeBipartiteNode m .o0 ≠ encodeBipartiteNode m (.uMid i) := by
      intro heq; have := congrArg Fin.val heq; simp [encodeBipartiteNode] at this; omega
    simpa [W, bipartiteEdgeWeight, hne, decode_encode_bipartite] using h
  have h_uM_sL : ∀ i : Fin m,
      FW.dist (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m (.sLeaf i)) ≤ 1 := by
    intro i
    have h := hfw_le (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m (.sLeaf i))
    have hne : encodeBipartiteNode m (.uMid i) ≠ encodeBipartiteNode m (.sLeaf i) := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [encodeBipartiteNode] at hval
      have hi := i.isLt
      omega
    simpa [W, bipartiteEdgeWeight, hne, decode_encode_bipartite] using h
  have h_o0_sL : ∀ i : Fin m,
      FW.dist (encodeBipartiteNode m .o0) (encodeBipartiteNode m (.sLeaf i)) ≤ 2 := fun i => by
    linarith [FW.dist_tri (encodeBipartiteNode m .o0) (encodeBipartiteNode m (.uMid i))
      (encodeBipartiteNode m (.sLeaf i)), h_o0_uM i, h_uM_sL i]
  have h_s0_uM : ∀ i : Fin m,
      FW.dist (encodeBipartiteNode m .s0) (encodeBipartiteNode m (.uMid i)) ≤ 3 := fun i => by
    linarith [FW.dist_tri (encodeBipartiteNode m .s0) (encodeBipartiteNode m .o0)
      (encodeBipartiteNode m (.uMid i)), h_s0_o0, h_o0_uM i]
  have h_s0_sL : ∀ i : Fin m,
      FW.dist (encodeBipartiteNode m .s0) (encodeBipartiteNode m (.sLeaf i)) ≤ 4 := fun i => by
    linarith [FW.dist_tri (encodeBipartiteNode m .s0) (encodeBipartiteNode m .o0)
      (encodeBipartiteNode m (.sLeaf i)), h_s0_o0, h_o0_sL i]
  have hUB_enc : ∀ x y : BipartiteNode m,
      FW.dist (encodeBipartiteNode m x) (encodeBipartiteNode m y) ≤ bipartiteTreeDist eLen x y := by
    intro x y
    cases x with
    | s0 =>
      cases y with
      | s0 => simp [bipartiteTreeDist, FW.dist_self]
      | o0 => exact h_s0_o0
      | sLeaf j => exact h_s0_sL j
      | oLeaf j => exact h_s0_oL j
      | uMid j => exact h_s0_uM j
    | o0 =>
      cases y with
      | s0 => rw [FW.dist_symm]; exact h_s0_o0
      | o0 => simp [bipartiteTreeDist, FW.dist_self]
      | sLeaf j => exact h_o0_sL j
      | oLeaf j =>
        simp only [bipartiteTreeDist]
        have h1 := FW.dist_tri (encodeBipartiteNode m .o0) (encodeBipartiteNode m .s0)
          (encodeBipartiteNode m (.oLeaf j))
        rw [FW.dist_symm (encodeBipartiteNode m .o0) (encodeBipartiteNode m .s0)] at h1
        linarith [h_s0_o0, h_s0_oL j]
      | uMid j => exact h_o0_uM j
    | sLeaf i =>
      cases y with
      | s0 => rw [FW.dist_symm]; exact h_s0_sL i
      | o0 => rw [FW.dist_symm]; exact h_o0_sL i
      | sLeaf j =>
        simp only [bipartiteTreeDist]
        by_cases hij : i = j
        · subst hij; simp [FW.dist_self]
        · simp only [hij, ↓reduceIte]
          have h1 := FW.dist_tri (encodeBipartiteNode m (.sLeaf i)) (encodeBipartiteNode m .o0)
            (encodeBipartiteNode m (.sLeaf j))
          rw [FW.dist_symm (encodeBipartiteNode m (.sLeaf i)) (encodeBipartiteNode m .o0)] at h1
          linarith [h_o0_sL i, h_o0_sL j]
      | oLeaf j =>
        simp only [bipartiteTreeDist]
        have h1 := FW.dist_tri (encodeBipartiteNode m (.sLeaf i)) (encodeBipartiteNode m .s0)
          (encodeBipartiteNode m (.oLeaf j))
        rw [FW.dist_symm (encodeBipartiteNode m (.sLeaf i)) (encodeBipartiteNode m .s0)] at h1
        linarith [h_s0_sL i, h_s0_oL j]
      | uMid j =>
        simp only [bipartiteTreeDist]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; rw [FW.dist_symm]; exact h_uM_sL i
        · simp only [hij, ↓reduceIte]
          have h1 := FW.dist_tri (encodeBipartiteNode m (.sLeaf i)) (encodeBipartiteNode m .o0)
            (encodeBipartiteNode m (.uMid j))
          rw [FW.dist_symm (encodeBipartiteNode m (.sLeaf i)) (encodeBipartiteNode m .o0)] at h1
          linarith [h_o0_sL i, h_o0_uM j]
    | oLeaf i =>
      cases y with
      | s0 => rw [FW.dist_symm]; exact h_s0_oL i
      | o0 =>
        simp only [bipartiteTreeDist]
        have h1 := FW.dist_tri (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)
          (encodeBipartiteNode m .o0)
        rw [FW.dist_symm (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)] at h1
        linarith [h_s0_oL i, h_s0_o0]
      | sLeaf j =>
        simp only [bipartiteTreeDist]
        have h1 := FW.dist_tri (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)
          (encodeBipartiteNode m (.sLeaf j))
        rw [FW.dist_symm (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)] at h1
        linarith [h_s0_oL i, h_s0_sL j]
      | oLeaf j =>
        simp only [bipartiteTreeDist]
        by_cases hij : i = j
        · subst hij; simp [FW.dist_self]
        · simp only [hij, ↓reduceIte]
          have h1 := FW.dist_tri (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)
            (encodeBipartiteNode m (.oLeaf j))
          rw [FW.dist_symm (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)] at h1
          linarith [h_s0_oL i, h_s0_oL j]
      | uMid j =>
        simp only [bipartiteTreeDist]
        have h1 := FW.dist_tri (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)
          (encodeBipartiteNode m (.uMid j))
        rw [FW.dist_symm (encodeBipartiteNode m (.oLeaf i)) (encodeBipartiteNode m .s0)] at h1
        linarith [h_s0_oL i, h_s0_uM j]
    | uMid i =>
      cases y with
      | s0 => rw [FW.dist_symm]; exact h_s0_uM i
      | o0 => rw [FW.dist_symm]; exact h_o0_uM i
      | sLeaf j =>
        simp only [bipartiteTreeDist]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact h_uM_sL i
        · simp only [hij, ↓reduceIte]
          have h1 := FW.dist_tri (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m .o0)
            (encodeBipartiteNode m (.sLeaf j))
          rw [FW.dist_symm (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m .o0)] at h1
          linarith [h_o0_uM i, h_o0_sL j]
      | oLeaf j =>
        simp only [bipartiteTreeDist]
        have h1 := FW.dist_tri (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m .s0)
          (encodeBipartiteNode m (.oLeaf j))
        rw [FW.dist_symm (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m .s0)] at h1
        linarith [h_s0_uM i, h_s0_oL j]
      | uMid j =>
        simp only [bipartiteTreeDist]
        by_cases hij : i = j
        · subst hij; simp [FW.dist_self]
        · simp only [hij, ↓reduceIte]
          have h1 := FW.dist_tri (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m .o0)
            (encodeBipartiteNode m (.uMid j))
          rw [FW.dist_symm (encodeBipartiteNode m (.uMid i)) (encodeBipartiteNode m .o0)] at h1
          linarith [h_o0_uM i, h_o0_uM j]
  have hUB : floydWarshall (3 * m + 2) W u v ≤
      bipartiteTreeDist eLen (decodeBipartiteNode m u) (decodeBipartiteNode m v) := by
    have h := hUB_enc (decodeBipartiteNode m u) (decodeBipartiteNode m v)
    rw [encode_decode_bipartite m u, encode_decode_bipartite m v] at h
    exact h
  exact le_antisymm hUB hLB

/-- Verification that `floydWarshall` on the raw sparse tree edges matches `bipartiteTreeDist`
identically for both Family A (`3m / (m + 2)`) and Family B (`3 - 1 / m`) at `m = 2` and `m = 3`. -/
theorem floydWarshall_matches_bipartite_families_decide :
    (∀ u v : Fin 8,
      floydWarshall 8 (bipartiteEdgeWeight 2 (fun _ => 2)) u v =
      bipartiteTreeDist (fun _ => 2) (decodeBipartiteNode 2 u) (decodeBipartiteNode 2 v)) ∧
    (∀ u v : Fin 8,
      floydWarshall 8 (bipartiteEdgeWeight 2 (eLenB 2)) u v =
      bipartiteTreeDist (eLenB 2) (decodeBipartiteNode 2 u) (decodeBipartiteNode 2 v)) ∧
    (∀ u v : Fin 11,
      floydWarshall 11 (bipartiteEdgeWeight 3 (fun _ => 2)) u v =
      bipartiteTreeDist (fun _ => 2) (decodeBipartiteNode 3 u) (decodeBipartiteNode 3 v)) ∧
    (∀ u v : Fin 11,
      floydWarshall 11 (bipartiteEdgeWeight 3 (eLenB 3)) u v =
      bipartiteTreeDist (eLenB 3) (decodeBipartiteNode 3 u) (decodeBipartiteNode 3 v)) :=
  ⟨floydWarshall_eq_bipartiteTreeDist 2 (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num),
   floydWarshall_eq_bipartiteTreeDist 2 (eLenB 2)
     (fun i => by unfold eLenB; split_ifs <;> norm_num)
     (fun i => by unfold eLenB; split_ifs <;> norm_num),
   floydWarshall_eq_bipartiteTreeDist 3 (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num),
   floydWarshall_eq_bipartiteTreeDist 3 (eLenB 3)
     (fun i => by unfold eLenB; split_ifs <;> norm_num)
     (fun i => by unfold eLenB; split_ifs <;> norm_num)⟩

/-- **Geometric Local-Search Separation Capstone (`arya04_R1_vs_bipartite_graph_separation`):**
Unites the `3 + 2 / p` (`5` at `p = 1`) universal upper bound, the `ℝ¹` `L₁` `D = 2`
(`4k / (2k + 4) → 2`) vs. `D = 3` (`Δ = -2`) boundary, and the Floyd–Warshall bipartite graph
`1`-swap families `3m / (m + 2)` (`15 / 7 > 2` at `m = 5`) and `3 - 1 / m` (`5 / 2 > 2` at `m = 2`),
strictly separating `1D` `L₁` (`→ 2`) from general graph metrics (`→ 3`). -/
theorem arya04_R1_vs_bipartite_graph_separation :
    -- (1) `ℝ¹` `L₁` `D = 2` is `1`-swap locally optimal with ratio `4k / (2k + 4) < 2`, while `D = 3` fails (`Δ = -2`):
    (∀ (k : ℕ) (hk : 2 ≤ k), ∀ r : Fin k, ∀ x : ℚ,
      (4 : ℚ) * (k : ℚ) ≤
        lineChainCost 2 k (by omega) (replaceCenter (fun l => lineLocalCenter 2 l.val) r x)) ∧
    (∀ (k : ℕ) (hk : 3 ≤ k),
      lineChainCost 3 k (by omega)
          (replaceCenter (fun l => lineLocalCenter 3 l.val) ⟨1, by omega⟩ 16) ≤
        lineChainCost 3 k (by omega) (fun l => lineLocalCenter 3 l.val) - 2) ∧
    -- (2) Bipartite Family A (`3m / (m + 2)`) & Family B (`3 - 1 / m`) strictly surpass `2`!
    (kMedianCost (bipartiteInstA 5) (bipartiteLocalS 5) (bipartiteLocalS_nonempty 5) = 15 ∧
     kMedianCost (bipartiteInstA 5) (bipartiteOptO 5) (bipartiteOptO_nonempty 5) = 7 ∧
     (2 : ℚ) < (15 : ℚ) / 7 ∧
     kMedianCost (bipartiteInstB 2) (bipartiteLocalS 2) (bipartiteLocalS_nonempty 2) = 5 ∧
     kMedianCost (bipartiteInstB 2) (bipartiteOptO 2) (bipartiteOptO_nonempty 2) = 2 ∧
     (2 : ℚ) < (5 : ℚ) / 2) ∧
    -- (3) Both bipartite families converge to `3`:
    (∀ m : ℕ, 2 ≤ m →
      (3 * (m : ℚ) - 1) / (m : ℚ) = 3 - 1 / (m : ℚ) ∧ (2 : ℚ) < 3 - 1 / (m : ℚ)) := by
  have hA5 := bipartiteFamilyA_is_one_swap_local_opt 5 (by omega)
  have hB2 := bipartiteFamilyB_is_one_swap_local_opt 2 (by omega)
  refine ⟨lineChain_D2_is_one_swap_local_opt, lineChain_D3_fails_one_swap_delta_neg_two,
    ⟨by have h := hA5.1; norm_num at h; exact h,
     by have h := hA5.2.1; norm_num at h; exact h, by norm_num,
     by have h := hB2.1; norm_num at h; exact h,
     by have h := hB2.2.1; norm_num at h; exact h, by norm_num⟩, ?_⟩
  intro m hm
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have heq : (3 * (m : ℚ) - 1) / (m : ℚ) = 3 - 1 / (m : ℚ) := by
    field_simp [ne_of_gt hm_pos]
  have hlt : (2 : ℚ) < 3 - 1 / (m : ℚ) := by
    have : 1 / (m : ℚ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    linarith
  exact ⟨heq, hlt⟩

end PNP.Arya04KMedianPSwapLocalityGapCore
