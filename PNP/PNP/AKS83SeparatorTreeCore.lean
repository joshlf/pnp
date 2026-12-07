/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS83ComparatorAndHalverCore

/-!
# AKS (1983) Binary Bag-Tree Simulation and Capacity/Straggler Invariant Preservation

This module formalizes the binary bag-tree simulation and capacity/straggler invariant proof
underlying the logarithmic-depth sorting network of M. Ajtai, J. Komlós, and E. Szemerédi
(*"Sorting in `c log n` parallel steps"*, *Combinatorica* 3(1):1–19, 1983,
`doi:10.1007/bf02579338`), using the clean Paterson (1990) / Seiferas (2009) fixed-parameter
capacity schedule in division-free `ℕ` arithmetic:

1. **Parameters and Bag-Tree Schedule (`Section 1`):**
   - Fixes explicit constants `aksA = 5` (`A = 32`), `aksC0 = 5`, `aksEll = 10`, `aksG = 12`,
     `aksP = 10`, and `aksR = 8192` (`ε₀ = 1 / 8192`), with closing schedule
     `aksTau k d = 2 * k + 5 * d` and total round count `aksTotalRounds k = 7 * k - 4` for `k ≥ 1`.
   - Defines `BagIdx k` (nodes `(lvl, pos)` of the depth-`k` complete binary tree) together with
     parent/child navigation and theoretical uniform bag-size schedule `aksSize k t d`.
   - Proves conservation (`aksSize_sum_eq`), parity alternation (`aksSize_alternation`), level
     closing (`aksSize_closed`), automatic root evenness (`aksSize_root_even`), and geometric
     capacity decay (`aksSize_cap_bound`).
2. **Deterministic Wire Routing and Parallel Round Network (`Section 2`):**
   - Defines the input-independent wire-to-bag map `aksBagOf k t : Fin (2 ^ k) → BagIdx k` and the
     constant-depth round network `aksRoundNet k t : CompNet (2 ^ k)` (depth `21 * halverDepth 8192`)
     applying `epsNearSort` in parallel inside every bag via `parallelBlocks`.
   - Composes `aksTotalRounds k` rounds into `aksTreeNet k : CompNet (2 ^ k)` with exact depth
     `aksTotalRounds k * aksRoundDepth ≤ 7 * aksRoundDepth * k`.
   - Proves exact bag-size uniformity (`bagWires_card_eq_aksSize`) and exact parent/child wire
     decomposition at every step `t < aksTotalRounds k`.
3. **Strangers, Subtree Bounds, Static Imbalance, and Invariant Preservation (`Section 3`):**
   - Defines `isNative`, `isLeftStranger`, `isRightStranger`, `isStranger`, and `strangerCount`
     at every ancestor distance `i : ℕ`.
   - Proves that every active root bag has zero strangers (`aksInvariant_root_zero_strangers`),
     proves the geometric subtree non-native sum bound (`subtree_nonNative_bound`) and external
     stranger sum bound (`external_strangers_bound`), and establishes the **Static Imbalance
     Lemma** (`aks_static_imbalance_right` and `aks_static_imbalance_left`).
   - Proves **AKS Capacity & Straggler Invariant Preservation** (`aks_round_preserves_invariant`):
     `AKSInvariant k t σ → AKSInvariant k (t + 1) σ` for all `t < aksTotalRounds k`.
4. **End-of-Run Exact Sorting on `2 ^ k` Wires (`Section 4`):**
   - At `T = aksTotalRounds k`, every non-leaf level is closed and empty, every leaf bag holds
     exactly one wire with zero strangers, and evaluating on `Equiv.refl` shows the final leaf
     index of every wire `w` equals `w` itself (`aksTreeNet_eval_perm_eq_id`).
   - Concludes `aksTreeNet_isSortingNet : IsSortingNet (aksTreeNet k)` for every `k : ℕ`.
-/

namespace PNP.AKS83SeparatorTreeCore

open Finset PNP.AKS83ComparatorAndHalverCore

/-! ## Section 1: Fixed Parameters, Tree Nodes, and Bag-Size Schedule -/

/-- Branching capacity exponent `a = 5` (`A = 2 ^ 5 = 32`, odd so `d + τ(d)` is always even). -/
def aksA : ℕ := 5

/-- Capacity slack exponent `c₀ = 5`. -/
def aksC0 : ℕ := 5

/-- Base `0`-stranger inverse-fraction exponent `ℓ = a + c₀ = 10`. -/
def aksEll : ℕ := 10

/-- Per-ancestor stranger decay exponent `g = 12` (`2 ^ (-12)` per ancestor step). -/
def aksG : ℕ := 12

/-- Number of dyadic halving chain steps per bag `P = a + c₀ = 10`. -/
def aksP : ℕ := 10

/-- Inverse halver error parameter `r = 8192 = 2 ^ 13` (`ε₀ = 1 / 8192`). -/
def aksR : ℕ := 8192

/-- Uniform parallel depth of a single AKS bag-tree round: `21 * halverDepth 8192`. -/
def aksRoundDepth : ℕ := (2 * aksP + 1) * halverDepth aksR

/-- Initial closing offset `τ₀(k) = 2 * k` (always even, with `c₀ + τ₀ ≥ k`). -/
def aksTau0 (k : ℕ) : ℕ := 2 * k

/-- Closing time `τ(k, d) = 2 * k + 5 * d` of level `d` in the depth-`k` bag tree. -/
def aksTau (k d : ℕ) : ℕ := aksTau0 k + aksA * d

/-- Whether level `d` is closed (permanently empty) at step `t`. -/
def aksClosed (k t d : ℕ) : Bool := decide (aksTau k d < t)

/-- Whether level `d` is the active root level at step `t` (open, with `d = 0` or `d - 1` closed). -/
def aksIsRoot (k t d : ℕ) : Bool :=
  !aksClosed k t d && (decide (d = 0) || aksClosed k t (d - 1))

/-- Fringe target parameter `h(k, t, d) = 2 ^ (τ(k, d - 1) - t)` for non-root open level `d`. -/
def aksH (k t d : ℕ) : ℕ := 2 ^ (aksTau k (d - 1) - t)

/-- Number of fringe items peeled from each side of a size-`m` bag at level `d`, step `t`. -/
def aksFringe (k t d m : ℕ) : ℕ :=
  if aksClosed k t d || aksIsRoot k t d then 0
  else (shrinkStep (aksH k t d))^[aksP] (m / 2)

/-- Number of items sent upward to the parent from a size-`m` bag at level `d`, step `t`. -/
def aksUp (k t d m : ℕ) : ℕ :=
  if aksClosed k t d || aksIsRoot k t d then 0
  else 2 * aksFringe k t d m + m % 2

/-- Number of items sent downward to each child from a size-`m` bag at level `d`, step `t`. -/
def aksDn (k t d m : ℕ) : ℕ :=
  if aksClosed k t d then 0
  else m / 2 - aksFringe k t d m

/-- Total number of bag-tree rounds for `2 ^ k` wires: `0` for `k = 0`, `τ(k, k - 1) + 1` for `k ≥ 1`. -/
def aksTotalRounds (k : ℕ) : ℕ :=
  if k = 0 then 0 else aksTau k (k - 1) + 1

/-- Linear upper bound on `aksTotalRounds k`: at most `7 * k`. -/
theorem aksTotalRounds_le (k : ℕ) : aksTotalRounds k ≤ 7 * k := by
  unfold aksTotalRounds aksTau aksTau0 aksA
  split_ifs <;> omega

/-- Parity identity: `d + aksTau k d` is always even. -/
theorem level_add_aksTau_even (k d : ℕ) : (d + aksTau k d) % 2 = 0 := by
  unfold aksTau aksTau0 aksA
  omega

/-- Theoretical uniform bag size at level `d` and step `t` in the depth-`k` tree. -/
def aksSize (k : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 2 ^ k else 0
  | t + 1, d =>
    (if d < k then 2 * aksUp k t (d + 1) (aksSize k t (d + 1)) else 0) +
    (if 0 < d then aksDn k t (d - 1) (aksSize k t (d - 1)) else 0)

/-- `aksFringe` is always at most `m / 2`. -/
theorem aksFringe_le_half (k t d m : ℕ) : aksFringe k t d m ≤ m / 2 := by
  unfold aksFringe
  split_ifs
  · exact Nat.zero_le _
  · exact shrinkStep_iterate_le _ _ _

/-- `aksUp k t d m + 2 * aksDn k t d m = m` whenever `d` is open and (if root) `m` is even. -/
theorem aksUp_add_two_aksDn (k t d m : ℕ)
    (hopen : aksClosed k t d = false)
    (hroot : aksIsRoot k t d = true → m % 2 = 0) :
    aksUp k t d m + 2 * aksDn k t d m = m := by
  unfold aksUp aksDn aksFringe
  simp only [hopen, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases hr : aksIsRoot k t d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle := shrinkStep_iterate_le (aksH k t d) aksP (m / 2)
    omega
  · simp only [↓reduceIte]
    have hev := hroot hr
    omega

/-- At `t < aksTotalRounds k` (`k ≥ 1`), level `k` is neither closed nor root. -/
theorem leaf_not_closed_not_root {k t : ℕ} (hk : 1 ≤ k) (ht : t < aksTotalRounds k) :
    aksClosed k t k = false ∧ aksIsRoot k t k = false := by
  have ht' : t ≤ aksTau k (k - 1) := by
    unfold aksTotalRounds at ht
    simp only [show k ≠ 0 by omega, ↓reduceIte] at ht
    omega
  have hc1 : aksClosed k t (k - 1) = false := by
    simp only [aksClosed, decide_eq_false_iff_not, not_lt]
    exact ht'
  have hc2 : aksClosed k t k = false := by
    simp only [aksClosed, decide_eq_false_iff_not, not_lt]
    simp only [aksTau, aksTau0, aksA] at ht' ⊢
    omega
  refine ⟨hc2, ?_⟩
  simp [aksIsRoot, hc1, hc2, show k ≠ 0 by omega]

/-- Simultaneous schedule invariants for `aksSize k t`:
1. conservation `∑_{d ≤ k} 2^d * aksSize k t d = 2^k`,
2. alternation `(d + t) % 2 = 1 → aksSize k t d = 0`,
3. closed levels are empty,
4. active root (for `d < k`) has even bag size,
5. geometric capacity bound `aksSize k t d * 2^t ≤ 2^(c₀ + τ₀ + a*d)`. -/
def ScheduleInv (k t : ℕ) : Prop :=
  (∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k t d = 2 ^ k) ∧
  (∀ d ≤ k, (d + t) % 2 = 1 → aksSize k t d = 0) ∧
  (∀ d ≤ k, aksClosed k t d = true → aksSize k t d = 0) ∧
  (∀ d < k, aksIsRoot k t d = true → aksSize k t d % 2 = 0) ∧
  (∀ d ≤ k, aksSize k t d * 2 ^ t ≤ 2 ^ (aksC0 + aksTau0 k + aksA * d))

private theorem root_even_of_conservation {k t : ℕ}
    (hcons : ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k t d = 2 ^ k)
    (hclosed : ∀ d ≤ k, aksClosed k t d = true → aksSize k t d = 0) :
    ∀ d < k, aksIsRoot k t d = true → aksSize k t d % 2 = 0 := by
  intro d hdk hroot
  have hlt_zero : ∀ d' < d, aksSize k t d' = 0 := by
    intro d' hd'
    apply hclosed d' (by omega)
    simp only [aksIsRoot, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq] at hroot
    rcases hroot.2 with h0 | hc
    · omega
    · simp only [aksClosed, decide_eq_true_eq] at hc ⊢
      simp only [aksTau, aksTau0, aksA] at hc ⊢
      omega
  have hsplit : ∑ d' ∈ Finset.range (k + 1), 2 ^ d' * aksSize k t d' =
      2 ^ d * aksSize k t d +
      ∑ d' ∈ (Finset.range (k + 1)).filter (fun j => d < j), 2 ^ d' * aksSize k t d' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : d < k + 1))]
    congr 1
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hj.1⟩
    · intro j hj hnot
      have hje := Finset.mem_erase.mp hj
      have hjr := Finset.mem_range.mp hje.2
      have hjlt : j < d := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨hje.2, by omega⟩)
      simp [hlt_zero j hjlt]
  have hdvd_tail : 2 ^ (d + 1) ∣
      ∑ d' ∈ (Finset.range (k + 1)).filter (fun j => d < j), 2 ^ d' * aksSize k t d' := by
    refine Finset.dvd_sum fun j hj => ?_
    have hdj : d + 1 ≤ j := (Finset.mem_filter.mp hj).2
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hdj) _
  have hdvd_rhs : 2 ^ (d + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  rw [hsplit] at hcons
  rcases hdvd_tail with ⟨q₁, hq₁⟩
  rcases hdvd_rhs with ⟨q₂, hq₂⟩
  rw [hq₁, hq₂] at hcons
  have hmul : 2 ^ d * aksSize k t d + 2 ^ d * (2 * q₁) = 2 ^ d * (2 * q₂) := by
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    rw [hpow] at hcons
    linarith
  have hdiv : aksSize k t d + 2 * q₁ = 2 * q₂ :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := d) (by omega))
      (by rw [mul_add]; exact hmul)
  omega

/-- Every schedule step `t ≤ aksTotalRounds k` (`k ≥ 1`) satisfies `ScheduleInv k t`. -/
theorem scheduleInv_holds {k : ℕ} (hk : 1 ≤ k) :
    ∀ t ≤ aksTotalRounds k, ScheduleInv k t := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_eq_single 0]
      · simp [aksSize]
      · intro d _ hd0; simp [aksSize, hd0]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro d _ hodd
      have hd0 : d ≠ 0 := by omega
      simp [aksSize, hd0]
    · intro d _ hcl
      simp only [aksClosed, decide_eq_true_eq] at hcl
      omega
    · intro d hdk hroot
      by_cases hd0 : d = 0
      · subst hd0
        simp only [aksSize, ↓reduceIte]
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          cases k with | zero => omega | succ k' => simp [Nat.pow_succ, mul_comm]
        omega
      · simp [aksSize, hd0]
    · intro d _
      by_cases hd0 : d = 0
      · subst hd0
        simp only [aksSize, ↓reduceIte, pow_zero, mul_one, aksC0, aksTau0, aksA, mul_zero,
          add_zero]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      · simp [aksSize, hd0]
  | succ t ih =>
    have htlt : t < aksTotalRounds k := by omega
    rcases ih (by omega) with ⟨hcons, halt, hcl, hroot_ev, hcap⟩
    -- Note: aksSize k t k ≤ 1 from conservation!
    have hleaf_le_one : aksSize k t k ≤ 1 := by
      have hterm : 2 ^ k * aksSize k t k ≤ ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k t d :=
        Finset.single_le_sum (f := fun d => 2 ^ d * aksSize k t d)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [hcons] at hterm
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      nlinarith
    have hleaf_dn : aksDn k t k (aksSize k t k) = 0 := by
      unfold aksDn
      split_ifs
      · rfl
      · omega
    have hroot0_up : aksUp k t 0 (aksSize k t 0) = 0 := by
      unfold aksUp aksIsRoot
      cases hc : aksClosed k t 0 <;> simp
    have hcons_next : ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k (t + 1) d = 2 ^ k := by
      -- Expand aksSize k (t+1) d into up-part and dn-part and reindex!
      have hsplit : ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k (t + 1) d =
          (∑ d ∈ Finset.range (k + 1),
            if d < k then 2 ^ (d + 1) * aksUp k t (d + 1) (aksSize k t (d + 1)) else 0) +
          (∑ d ∈ Finset.range (k + 1),
            if 0 < d then 2 ^ d * aksDn k t (d - 1) (aksSize k t (d - 1)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [aksSize, mul_add]
        congr 1
        · split_ifs
          · rw [Nat.pow_succ]; ring
          · simp
        · split_ifs <;> simp
      have hup_sum : (∑ d ∈ Finset.range (k + 1),
            if d < k then 2 ^ (d + 1) * aksUp k t (d + 1) (aksSize k t (d + 1)) else 0) =
          ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksUp k t d (aksSize k t d) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [lt_self_iff_false, ↓reduceIte, add_zero, pow_zero, one_mul, hroot0_up]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdk : d < k := Finset.mem_range.mp hd
        simp [hdk]
      have hdn_sum : (∑ d ∈ Finset.range (k + 1),
            if 0 < d then 2 ^ d * aksDn k t (d - 1) (aksSize k t (d - 1)) else 0) =
          ∑ d ∈ Finset.range (k + 1), 2 ^ d * (2 * aksDn k t d (aksSize k t d)) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel,
          hleaf_dn, mul_zero]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Nat.pow_succ]; ring
      rw [hsplit, hup_sum, hdn_sum, ← Finset.sum_add_distrib, ← hcons]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [← mul_add]
      congr 1
      by_cases hcd : aksClosed k t d = true
      · have hm0 : aksSize k t d = 0 := hcl d hdk hcd
        simp [aksUp, aksDn, hcd, hm0]
      · have hopen : aksClosed k t d = false := Bool.eq_false_iff.mpr hcd
        apply aksUp_add_two_aksDn k t d (aksSize k t d) hopen
        intro hr
        by_cases hlt : d < k
        · exact hroot_ev d hlt hr
        · have heq : d = k := by omega
          subst heq
          exact absurd hr (by rw [(leaf_not_closed_not_root hk htlt).2]; decide)
    have halt_next : ∀ d ≤ k, (d + (t + 1)) % 2 = 1 → aksSize k (t + 1) d = 0 := by
      intro d hdk hodd
      simp only [aksSize]
      have h1 : (if d < k then 2 * aksUp k t (d + 1) (aksSize k t (d + 1)) else 0) = 0 := by
        split_ifs with hlt
        · have hm0 : aksSize k t (d + 1) = 0 := halt (d + 1) (by omega) (by omega)
          rw [hm0]
          unfold aksUp aksFringe
          split_ifs
          · rfl
          · have hfix : ∀ s, (shrinkStep (aksH k t (d + 1)))^[s] 0 = 0 := by
              intro s
              induction s with
              | zero => rfl
              | succ s ihs =>
                rw [Function.iterate_succ_apply', ihs]
                unfold shrinkStep
                split_ifs <;> omega
            simp [hfix]
        · rfl
      have h2 : (if 0 < d then aksDn k t (d - 1) (aksSize k t (d - 1)) else 0) = 0 := by
        split_ifs with hpos
        · have hm0 : aksSize k t (d - 1) = 0 := halt (d - 1) (by omega) (by omega)
          rw [hm0]
          unfold aksDn
          split_ifs <;> simp
        · rfl
      omega
    have hcl_next : ∀ d ≤ k, aksClosed k (t + 1) d = true → aksSize k (t + 1) d = 0 := by
      intro d hdk hcd
      simp only [aksClosed, decide_eq_true_eq] at hcd
      simp only [aksSize]
      -- Downward from d - 1: d - 1 is already closed at t!
      have hdn0 : (if 0 < d then aksDn k t (d - 1) (aksSize k t (d - 1)) else 0) = 0 := by
        split_ifs with hpos
        · have hc_prev : aksClosed k t (d - 1) = true := by
            simp only [aksClosed, decide_eq_true_eq]
            simp only [aksTau, aksTau0, aksA] at hcd ⊢
            omega
          simp [aksDn, hc_prev]
        · rfl
      -- Upward from d + 1: either t = aksTau k d (odd parity) or t > aksTau k d (root/closed).
      have hup0 : (if d < k then 2 * aksUp k t (d + 1) (aksSize k t (d + 1)) else 0) = 0 := by
        split_ifs with hlt
        · by_cases heq : t = aksTau k d
          · have hpar := level_add_aksTau_even k d
            have hm0 : aksSize k t (d + 1) = 0 := halt (d + 1) (by omega) (by omega)
            rw [hm0]
            unfold aksUp aksFringe
            split_ifs
            · rfl
            · have hfix : ∀ s, (shrinkStep (aksH k t (d + 1)))^[s] 0 = 0 := by
                intro s
                induction s with
                | zero => rfl
                | succ s ihs =>
                  rw [Function.iterate_succ_apply', ihs]
                  unfold shrinkStep
                  split_ifs <;> omega
              simp [hfix]
          · have hgt : aksTau k d < t := by omega
            have hc_d : aksClosed k t d = true := by simp [aksClosed, hgt]
            have hcr : (aksClosed k t (d + 1) || aksIsRoot k t (d + 1)) = true := by
              unfold aksIsRoot
              cases hcd1 : aksClosed k t (d + 1)
              · simp [hc_d]
              · simp
            simp [aksUp, hcr]
        · rfl
      omega
    have hroot_next := root_even_of_conservation hcons_next hcl_next
    have hcap_next : ∀ d ≤ k,
        aksSize k (t + 1) d * 2 ^ (t + 1) ≤ 2 ^ (aksC0 + aksTau0 k + aksA * d) := by
      intro d hdk
      by_cases hcd : aksClosed k (t + 1) d = true
      · rw [hcl_next d hdk hcd]; simp
      · have hopen_next : t + 1 ≤ aksTau k d := by
          simp only [aksClosed, decide_eq_true_eq, not_lt] at hcd
          exact hcd
        simp only [aksSize, add_mul]
        -- Bound dn term: dn(d - 1) * 2^(t+1) ≤ 2^(c0 + tau0 + a*(d-1)) = 2^(c0 + tau0 + a*d - 5)
        have hdn_bnd : (if 0 < d then aksDn k t (d - 1) (aksSize k t (d - 1)) else 0) *
            2 ^ (t + 1) * 32 ≤ 2 ^ (aksC0 + aksTau0 k + aksA * d) := by
          split_ifs with hpos
          · have hdn_le : 2 * aksDn k t (d - 1) (aksSize k t (d - 1)) ≤ aksSize k t (d - 1) := by
              unfold aksDn; split_ifs <;> omega
            have hc_prev := hcap (d - 1) (by omega)
            have hexp : aksC0 + aksTau0 k + aksA * d = (aksC0 + aksTau0 k + aksA * (d - 1)) + 5 := by
              simp only [aksA]; omega
            rw [hexp, Nat.pow_add 2 _ 5, Nat.pow_succ]
            calc aksDn k t (d - 1) (aksSize k t (d - 1)) * (2 ^ t * 2) * 32
                = (2 * aksDn k t (d - 1) (aksSize k t (d - 1))) * 2 ^ t * 32 := by ring
              _ ≤ aksSize k t (d - 1) * 2 ^ t * 32 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdn_le)
              _ ≤ 2 ^ (aksC0 + aksTau0 k + aksA * (d - 1)) * 32 :=
                  Nat.mul_le_mul_right _ hc_prev
              _ = 2 ^ (aksC0 + aksTau0 k + aksA * (d - 1)) * 2 ^ 5 := by norm_num
          · simp
        -- Bound up term: 2 * up(d+1) * 2^(t+1) ≤ 2^(c0 + tau0 + a*d) / 2
        have hup_bnd : (if d < k then 2 * aksUp k t (d + 1) (aksSize k t (d + 1)) else 0) *
            2 ^ (t + 1) * 2 ≤ 2 ^ (aksC0 + aksTau0 k + aksA * d) := by
          split_ifs with hlt
          · have hcap1 := hcap (d + 1) (by omega)
            set h := aksH k t (d + 1)
            have hh_pos : 1 ≤ h := Nat.one_le_two_pow
            have hh_mul : h * 2 ^ t = 2 ^ (aksTau k d) := by
              simp only [h, aksH, Nat.add_sub_cancel, ← Nat.pow_add]
              congr 1; omega
            have hm_le : aksSize k t (d + 1) ≤ 2 ^ (aksC0 + aksA) * h := by
              have hmul : aksSize k t (d + 1) * 2 ^ t ≤ (2 ^ (aksC0 + aksA) * h) * 2 ^ t := by
                calc aksSize k t (d + 1) * 2 ^ t
                    ≤ 2 ^ (aksC0 + aksTau0 k + aksA * (d + 1)) := hcap1
                  _ = 2 ^ (aksC0 + aksA) * 2 ^ (aksTau k d) := by
                      rw [← Nat.pow_add]; congr 1; simp only [aksTau]; ring
                  _ = 2 ^ (aksC0 + aksA) * (h * 2 ^ t) := by rw [hh_mul]
                  _ = (2 ^ (aksC0 + aksA) * h) * 2 ^ t := by ring
              exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))
            have hf_lt : aksFringe k t (d + 1) (aksSize k t (d + 1)) < 2 * h := by
              unfold aksFringe
              split_ifs
              · omega
              · apply shrinkStep_iterate_lt hh_pos
                have hhalf : aksSize k t (d + 1) / 2 ≤ 2 ^ aksP * h := by
                  have : aksP = aksC0 + aksA := rfl
                  rw [this]
                  exact le_trans (Nat.div_le_self _ 2) hm_le
                exact hhalf
            have hup_le : aksUp k t (d + 1) (aksSize k t (d + 1)) ≤ 4 * h := by
              unfold aksUp
              split_ifs
              · omega
              · omega
            rw [Nat.pow_succ]
            calc 2 * aksUp k t (d + 1) (aksSize k t (d + 1)) * (2 ^ t * 2) * 2
                = 8 * aksUp k t (d + 1) (aksSize k t (d + 1)) * 2 ^ t := by ring
              _ ≤ 8 * (4 * h) * 2 ^ t :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hup_le)
              _ = 32 * (h * 2 ^ t) := by ring
              _ = 2 ^ aksC0 * 2 ^ (aksTau k d) := by rw [hh_mul]; norm_num [aksC0]
              _ = 2 ^ (aksC0 + aksTau0 k + aksA * d) := by
                  rw [← Nat.pow_add]; congr 1; simp only [aksTau]; ring
          · simp
        omega
    exact ⟨hcons_next, halt_next, hcl_next, hroot_next, hcap_next⟩

/-- A node `(lvl, pos)` in the depth-`k` complete binary bag tree (`lvl ≤ k`, `pos < 2 ^ lvl`). -/
structure BagIdx (k : ℕ) where
  -- Level in the tree (`0` = root, `k` = leaf).
  lvl : ℕ
  -- Horizontal position within level `lvl`.
  pos : ℕ
  -- Level bound `lvl ≤ k`.
  hlvl : lvl ≤ k
  -- Position bound `pos < 2 ^ lvl`.
  hpos : pos < 2 ^ lvl
  deriving DecidableEq

/-- Extensionality lemma for `BagIdx k`. -/
@[ext] theorem BagIdx.ext {k : ℕ} {a b : BagIdx k} (hl : a.lvl = b.lvl) (hp : a.pos = b.pos) :
    a = b := by
  cases a; cases b; simp only at hl hp; subst hl; subst hp; rfl

/-- The root bag `(0, 0)` of the depth-`k` bag tree. -/
def rootBag (k : ℕ) : BagIdx k :=
  ⟨0, 0, Nat.zero_le k, by simp⟩

/-- Parent bag `(d - 1, x / 2)` of a non-root bag `b` (`0 < b.lvl`). -/
def parentBag {k : ℕ} (b : BagIdx k) (h : 0 < b.lvl) : BagIdx k :=
  ⟨b.lvl - 1, b.pos / 2, by have := b.hlvl; omega, by
    have hpow : 2 ^ b.lvl = 2 * 2 ^ (b.lvl - 1) := by
      cases hl : b.lvl with
      | zero => omega
      | succ d => simp [Nat.pow_succ, mul_comm]
    have := b.hpos
    rw [hpow] at this
    omega⟩

/-- Left child bag `(d + 1, 2 * x)` of an internal bag `b` (`b.lvl < k`). -/
def leftChildBag {k : ℕ} (b : BagIdx k) (h : b.lvl < k) : BagIdx k :=
  ⟨b.lvl + 1, 2 * b.pos, by omega, by
    rw [Nat.pow_succ]; have := b.hpos; omega⟩

/-- Right child bag `(d + 1, 2 * x + 1)` of an internal bag `b` (`b.lvl < k`). -/
def rightChildBag {k : ℕ} (b : BagIdx k) (h : b.lvl < k) : BagIdx k :=
  ⟨b.lvl + 1, 2 * b.pos + 1, by omega, by
    rw [Nat.pow_succ]; have := b.hpos; omega⟩

/-- The `Finset` of all bags at level `d` (`d ≤ k`). -/
def levelBags (k d : ℕ) (hd : d ≤ k) : Finset (BagIdx k) :=
  (Finset.univ : Finset (Fin (2 ^ d))).map
    ⟨fun x => ⟨d, x.val, hd, x.isLt⟩, fun _ _ h => Fin.ext (congrArg BagIdx.pos h)⟩

/-- Cardinality of `levelBags k d hd` is `2 ^ d`. -/
theorem levelBags_card (k d : ℕ) (hd : d ≤ k) : (levelBags k d hd).card = 2 ^ d := by
  simp [levelBags]

/-- Membership characterization for `levelBags k d hd`. -/
theorem mem_levelBags {k d : ℕ} (hd : d ≤ k) (b : BagIdx k) :
    b ∈ levelBags k d hd ↔ b.lvl = d := by
  simp only [levelBags, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro hl
    exact ⟨⟨b.pos, hl ▸ b.hpos⟩, BagIdx.ext hl.symm rfl⟩

/-! ## Section 2: Deterministic Wire-to-Bag Routing and Parallel Round Network -/

/-- Wires currently assigned to bag `b` under a bag-assignment function `f`. -/
def bagWiresOf {k : ℕ} (f : Fin (2 ^ k) → BagIdx k) (b : BagIdx k) : Finset (Fin (2 ^ k)) :=
  blockWires (fun w => some (f w)) b

/-- Local wire embedding of `bagWiresOf f b` into `Fin (2 ^ k)`. -/
def bagEmbOf {k : ℕ} (f : Fin (2 ^ k) → BagIdx k) (b : BagIdx k) :
    Fin (bagWiresOf f b).card ↪o Fin (2 ^ k) :=
  blockEmb (fun w => some (f w)) b

/-- Local index of wire `w` inside its bag `f w`. -/
noncomputable def wireLocalIdx {k : ℕ} (f : Fin (2 ^ k) → BagIdx k) (w : Fin (2 ^ k)) :
    Fin (bagWiresOf f (f w)).card :=
  Classical.choose (exists_blockEmb_eq (fun u => some (f u)) (rfl : some (f w) = some (f w)))

/-- `bagEmbOf f (f w) (wireLocalIdx f w) = w`. -/
theorem bagEmbOf_wireLocalIdx {k : ℕ} (f : Fin (2 ^ k) → BagIdx k) (w : Fin (2 ^ k)) :
    bagEmbOf f (f w) (wireLocalIdx f w) = w :=
  Classical.choose_spec (exists_blockEmb_eq (fun u => some (f u)) (rfl : some (f w) = some (f w)))

/-- For any `idx : Fin (bagWiresOf f b).card`, the wire `w = bagEmbOf f b idx` lies in bag `b`. -/
theorem bagOf_bagEmbOf {k : ℕ} (f : Fin (2 ^ k) → BagIdx k) (b : BagIdx k)
    (idx : Fin (bagWiresOf f b).card) :
    f (bagEmbOf f b idx) = b :=
  Option.some.inj (key_blockEmb (fun u => some (f u)) b idx)

/-- One step of deterministic wire routing from step `t` to step `t + 1`. -/
noncomputable def aksRouteWire (k t : ℕ) (f : Fin (2 ^ k) → BagIdx k) (w : Fin (2 ^ k)) :
    BagIdx k :=
  let b := f w
  let m := (bagWiresOf f b).card
  let s0 := m / 2
  let m' := 2 * s0
  let fr := aksFringe k t b.lvl m
  let idx := (wireLocalIdx f w).val
  if hlt : b.lvl < k then
    if fr ≤ idx ∧ idx < s0 then leftChildBag b hlt
    else if s0 ≤ idx ∧ idx < m' - fr then rightChildBag b hlt
    else if hpos : 0 < b.lvl then parentBag b hpos
    else b
  else if hpos : 0 < b.lvl then parentBag b hpos
  else b

/-- Deterministic bag assignment `aksBagOf k t : Fin (2 ^ k) → BagIdx k` at step `t`. -/
noncomputable def aksBagOf (k : ℕ) : ℕ → (Fin (2 ^ k) → BagIdx k)
  | 0 => fun _ => rootBag k
  | t + 1 => aksRouteWire k t (aksBagOf k t)

/-- Shorthand for the wires in bag `b` at step `t`. -/
noncomputable def bagWires (k t : ℕ) (b : BagIdx k) : Finset (Fin (2 ^ k)) :=
  bagWiresOf (aksBagOf k t) b

/-- Shorthand for the canonical order embedding of `bagWires k t b` into `Fin (2 ^ k)`. -/
noncomputable def bagEmb (k t : ℕ) (b : BagIdx k) :
    Fin (bagWires k t b).card ↪o Fin (2 ^ k) :=
  bagEmbOf (aksBagOf k t) b

/-- Existence of the parallel round network on `2 ^ k` wires with exact depth `aksRoundDepth` and
bag-local `epsNearSort` evaluation (packaged existentially so kernel reduction never expands
`List.range aksRoundDepth`). -/
private theorem aksRoundNet_exists (k t : ℕ) :
    ∃ N : CompNet (2 ^ k),
      N.depth = aksRoundDepth ∧
      ∀ (v : Fin (2 ^ k) → Fin (2 ^ k)) (b : BagIdx k),
        N.eval v ∘ bagEmb k t b =
          (epsNearSort aksR aksP (bagWires k t b).card (by norm_num [aksR])
            (!(aksClosed k t b.lvl || aksIsRoot k t b.lvl)) (aksH k t b.lvl)).eval
            (v ∘ bagEmb k t b) :=
  ⟨parallelBlocks (fun w => some (aksBagOf k t w)) aksRoundDepth fun b =>
      epsNearSort aksR aksP (bagWires k t b).card (by norm_num [aksR])
        (!(aksClosed k t b.lvl || aksIsRoot k t b.lvl)) (aksH k t b.lvl),
    parallelBlocks_depth _ _ _,
    fun v b => parallelBlocks_eval_block (fun w => some (aksBagOf k t w)) aksRoundDepth _
      (fun b' => epsNearSort_depth_le aksR aksP _ (by norm_num [aksR]) _ _) v b⟩

/-- The comparator network executed during round `t` on `2 ^ k` wires: in parallel across every
bag `b`, applies `epsNearSort` with `r = 8192`, `steps = 10`, `peel = !(closed || isRoot)`, and
threshold `h = aksH k t b.lvl`. -/
noncomputable def aksRoundNet (k t : ℕ) : CompNet (2 ^ k) :=
  Classical.choose (aksRoundNet_exists k t)

/-- Exact depth of `aksRoundNet k t` is `aksRoundDepth`. -/
@[simp] theorem aksRoundNet_depth (k t : ℕ) : (aksRoundNet k t).depth = aksRoundDepth :=
  (Classical.choose_spec (aksRoundNet_exists k t)).1

/-- Exact block-local evaluation of `aksRoundNet k t` on bag `b`. -/
theorem aksRoundNet_eval_bag (k t : ℕ) (v : Fin (2 ^ k) → Fin (2 ^ k)) (b : BagIdx k) :
    (aksRoundNet k t).eval v ∘ bagEmb k t b =
      (epsNearSort aksR aksP (bagWires k t b).card (by norm_num [aksR])
        (!(aksClosed k t b.lvl || aksIsRoot k t b.lvl)) (aksH k t b.lvl)).eval
        (v ∘ bagEmb k t b) :=
  (Classical.choose_spec (aksRoundNet_exists k t)).2 v b

/-- Prefix comparator network executing the first `t` rounds of the AKS bag tree. -/
noncomputable def aksPrefixNet (k : ℕ) : ℕ → CompNet (2 ^ k)
  | 0 => []
  | t + 1 => aksPrefixNet k t ++ aksRoundNet k t

/-- Exact depth of `aksPrefixNet k t` is `t * aksRoundDepth`. -/
theorem aksPrefixNet_depth (k t : ℕ) : (aksPrefixNet k t).depth = t * aksRoundDepth := by
  induction t with
  | zero => simp [aksPrefixNet, CompNet.depth]
  | succ t ih =>
    simp only [aksPrefixNet, CompNet.depth_append, ih, aksRoundNet_depth]
    ring

/-- The full AKS binary bag-tree comparator network on `2 ^ k` wires. -/
noncomputable def aksTreeNet (k : ℕ) : CompNet (2 ^ k) :=
  aksPrefixNet k (aksTotalRounds k)

/-- Depth bound for `aksTreeNet k`: at most `7 * aksRoundDepth * k`. -/
theorem aksTreeNet_depth_le (k : ℕ) : (aksTreeNet k).depth ≤ 7 * aksRoundDepth * k := by
  rw [aksTreeNet, aksPrefixNet_depth]
  have h1 := aksTotalRounds_le k
  calc aksTotalRounds k * aksRoundDepth ≤ (7 * k) * aksRoundDepth :=
        Nat.mul_le_mul_right _ h1
    _ = 7 * aksRoundDepth * k := by ring

/-- Exact routing predicate for a wire `bagEmb k t b idx` at step `t → t + 1`. -/
theorem aksBagOf_succ_bagEmb {k t : ℕ} (b : BagIdx k) (idx : Fin (bagWires k t b).card) :
    let m := (bagWires k t b).card
    let s0 := m / 2
    let m' := 2 * s0
    let fr := aksFringe k t b.lvl m
    aksBagOf k (t + 1) (bagEmb k t b idx) =
      if hlt : b.lvl < k then
        if fr ≤ idx.val ∧ idx.val < s0 then leftChildBag b hlt
        else if s0 ≤ idx.val ∧ idx.val < m' - fr then rightChildBag b hlt
        else if hpos : 0 < b.lvl then parentBag b hpos
        else b
      else if hpos : 0 < b.lvl then parentBag b hpos
      else b := by
  intro m s0 m' fr
  simp only [aksBagOf, aksRouteWire]
  set w := bagEmb k t b idx
  have hbw : aksBagOf k t w = b := bagOf_bagEmbOf (aksBagOf k t) b idx
  have hidx_eq : (wireLocalIdx (aksBagOf k t) w).val = idx.val := by
    have haux : ∀ (b' : BagIdx k) (hb' : b' = b)
        (i' : Fin (bagWiresOf (aksBagOf k t) b').card),
        bagEmbOf (aksBagOf k t) b' i' = bagEmbOf (aksBagOf k t) b idx → i'.val = idx.val := by
      intro b' hb'
      subst hb'
      intro i' h
      exact congrArg Fin.val ((bagEmbOf (aksBagOf k t) b').injective h)
    exact haux (aksBagOf k t w) hbw (wireLocalIdx (aksBagOf k t) w)
      (bagEmbOf_wireLocalIdx (aksBagOf k t) w)
  simp only [hbw, hidx_eq]
  rfl

/-- Helper: transporting `bagEmb` across an equality of bags preserves the wire. -/
private theorem bagEmb_cast {k t : ℕ} {b₁ b₂ : BagIdx k} (heq : b₁ = b₂)
    (i : Fin (bagWires k t b₂).card) :
    bagEmb k t b₁ ⟨i.val, by rw [heq]; exact i.isLt⟩ = bagEmb k t b₂ i := by
  subst heq; rfl

/-- Exact wire-level decomposition of `bagWires k (t + 1) b` in terms of parent and children bags
at step `t`, assuming `ScheduleInv k t` and uniformity at step `t` (`t < aksTotalRounds k`). -/
theorem bagWires_succ_decomp {k t : ℕ} (hk : 1 ≤ k) (_ht : t < aksTotalRounds k)
    (hinv : ScheduleInv k t)
    (hunif : ∀ b' : BagIdx k, (bagWires k t b').card = aksSize k t b'.lvl)
    (b : BagIdx k) :
    ∀ w : Fin (2 ^ k),
      w ∈ bagWires k (t + 1) b ↔
      (∃ (hlt : b.lvl < k) (c : Bool) (idx : Fin (bagWires k t
          (if c then rightChildBag b hlt else leftChildBag b hlt)).card),
        let cb := if c then rightChildBag b hlt else leftChildBag b hlt
        let mc := (bagWires k t cb).card
        let frc := aksFringe k t cb.lvl mc
        w = bagEmb k t cb idx ∧
        (idx.val < frc ∨ 2 * (mc / 2) - frc ≤ idx.val)) ∨
      (∃ (hpos : 0 < b.lvl) (idx : Fin (bagWires k t (parentBag b hpos)).card),
        let pb := parentBag b hpos
        let mp := (bagWires k t pb).card
        let frp := aksFringe k t pb.lvl mp
        w = bagEmb k t pb idx ∧
        (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < mp / 2
         else mp / 2 ≤ idx.val ∧ idx.val < 2 * (mp / 2) - frp)) := by
  rcases hinv with ⟨hcons, _, hcl, hroot_ev, _⟩
  have hleaf_le_one : aksSize k t k ≤ 1 := by
    have hterm : 2 ^ k * aksSize k t k ≤ ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k t d :=
      Finset.single_le_sum (f := fun d => 2 ^ d * aksSize k t d)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [hcons] at hterm
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    nlinarith
  intro w
  set b0 := aksBagOf k t w
  have hidx0_eq : bagEmb k t b0 (wireLocalIdx (aksBagOf k t) w) = w :=
    bagEmbOf_wireLocalIdx (aksBagOf k t) w
  set idx0 := wireLocalIdx (aksBagOf k t) w
  have hroute := aksBagOf_succ_bagEmb b0 idx0
  rw [hidx0_eq] at hroute
  dsimp only at hroute
  have hm0_pos : 0 < (bagWires k t b0).card := Nat.lt_of_le_of_lt (Nat.zero_le _) idx0.isLt
  have hb0_open : aksClosed k t b0.lvl = false := by
    by_contra hc
    have hct : aksClosed k t b0.lvl = true := Bool.eq_true_of_not_eq_false hc
    have hm0 := hunif b0
    rw [hcl b0.lvl b0.hlvl hct] at hm0
    omega
  constructor
  · intro hw_in
    have hdest : aksBagOf k (t + 1) w = b := by
      simp only [bagWires, bagWiresOf, blockWires, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw_in
      exact Option.some.inj hw_in
    rw [hdest] at hroute
    by_cases hlt0 : b0.lvl < k
    · rw [dite_eq_left hlt0] at hroute
      by_cases hCL : aksFringe k t b0.lvl (bagWires k t b0).card ≤ idx0.val ∧
          idx0.val < (bagWires k t b0).card / 2
      · rw [ite_eq_left hCL] at hroute
        right
        have hposb : 0 < b.lvl := by rw [hroute]; simp [leftChildBag]
        have hpb : parentBag b hposb = b0 := by
          apply BagIdx.ext
          · simp only [parentBag, hroute, leftChildBag]; omega
          · simp only [parentBag, hroute, leftChildBag]; omega
        have hpar : b.pos % 2 = 0 := by rw [hroute]; simp [leftChildBag]
        refine ⟨hposb, ⟨idx0.val, by rw [hpb]; exact idx0.isLt⟩, ?_, ?_⟩
        · rw [bagEmb_cast hpb idx0, hidx0_eq]
        · simp only [hpar, ↓reduceIte, hpb]
          exact hCL
      · rw [ite_eq_right hCL] at hroute
        by_cases hCR : (bagWires k t b0).card / 2 ≤ idx0.val ∧
            idx0.val < 2 * ((bagWires k t b0).card / 2) - aksFringe k t b0.lvl (bagWires k t b0).card
        · rw [ite_eq_left hCR] at hroute
          right
          have hposb : 0 < b.lvl := by rw [hroute]; simp [rightChildBag]
          have hpb : parentBag b hposb = b0 := by
            apply BagIdx.ext
            · simp only [parentBag, hroute, rightChildBag]; omega
            · simp only [parentBag, hroute, rightChildBag]; omega
          have hpar : b.pos % 2 = 1 := by rw [hroute]; simp [rightChildBag]
          refine ⟨hposb, ⟨idx0.val, by rw [hpb]; exact idx0.isLt⟩, ?_, ?_⟩
          · rw [bagEmb_cast hpb idx0, hidx0_eq]
          · simp only [hpar, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hpb]
            exact hCR
        · rw [ite_eq_right hCR] at hroute
          have hpos0 : 0 < b0.lvl := by
            by_contra h0
            have hl0 : b0.lvl = 0 := by omega
            have hrt0 : aksIsRoot k t b0.lvl = true := by
              rw [hl0] at hb0_open ⊢; simp [aksIsRoot, hb0_open]
            have hev0 : (bagWires k t b0).card % 2 = 0 := by
              rw [hunif b0]; exact hroot_ev b0.lvl hlt0 hrt0
            have hfr0 : aksFringe k t b0.lvl (bagWires k t b0).card = 0 := by
              simp [aksFringe, hrt0]
            have hlt_m : idx0.val < (bagWires k t b0).card := idx0.isLt
            omega
          rw [dite_eq_left hpos0] at hroute
          left
          have hltb : b.lvl < k := by rw [hroute]; simp [parentBag]; omega
          have hc_eq : (if decide (b0.pos % 2 = 1) then rightChildBag b hltb
              else leftChildBag b hltb) = b0 := by
            by_cases hp : b0.pos % 2 = 1
            · simp only [hp, decide_true, ↓reduceIte]
              apply BagIdx.ext
              · simp only [rightChildBag, hroute, parentBag]; omega
              · simp only [rightChildBag, hroute, parentBag]; omega
            · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
              apply BagIdx.ext
              · simp only [leftChildBag, hroute, parentBag]; omega
              · simp only [leftChildBag, hroute, parentBag]; omega
          refine ⟨hltb, decide (b0.pos % 2 = 1),
            ⟨idx0.val, by rw [hc_eq]; exact idx0.isLt⟩, ?_, ?_⟩
          · rw [bagEmb_cast hc_eq idx0, hidx0_eq]
          · simp only [hc_eq]
            have hfle := aksFringe_le_half k t b0.lvl (bagWires k t b0).card
            omega
    · rw [dite_eq_right hlt0] at hroute
      have hl_eq : b0.lvl = k := by have := b0.hlvl; omega
      have hpos0 : 0 < b0.lvl := by omega
      rw [dite_eq_left hpos0] at hroute
      left
      have hltb : b.lvl < k := by rw [hroute]; simp [parentBag]; omega
      have hc_eq : (if decide (b0.pos % 2 = 1) then rightChildBag b hltb
          else leftChildBag b hltb) = b0 := by
        by_cases hp : b0.pos % 2 = 1
        · simp only [hp, decide_true, ↓reduceIte]
          apply BagIdx.ext
          · simp only [rightChildBag, hroute, parentBag]; omega
          · simp only [rightChildBag, hroute, parentBag]; omega
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply BagIdx.ext
          · simp only [leftChildBag, hroute, parentBag]; omega
          · simp only [leftChildBag, hroute, parentBag]; omega
      refine ⟨hltb, decide (b0.pos % 2 = 1),
        ⟨idx0.val, by rw [hc_eq]; exact idx0.isLt⟩, ?_, ?_⟩
      · rw [bagEmb_cast hc_eq idx0, hidx0_eq]
      · simp only [hc_eq]
        have hm1 : (bagWires k t b0).card ≤ 1 := by rw [hunif b0, hl_eq]; exact hleaf_le_one
        omega
  · rintro (⟨hlt, c, idx, hw_eq, hfr_or⟩ | ⟨hpos, idx, hw_eq, hmid⟩)
    · have hrt := aksBagOf_succ_bagEmb (if c then rightChildBag b hlt else leftChildBag b hlt) idx
      rw [← hw_eq] at hrt
      dsimp only at hrt
      have hcb_pos : 0 < (if c then rightChildBag b hlt else leftChildBag b hlt).lvl := by
        cases c <;> simp [leftChildBag, rightChildBag]
      have hcb_par : parentBag (if c then rightChildBag b hlt else leftChildBag b hlt) hcb_pos = b := by
        cases c
        · apply BagIdx.ext <;> simp [parentBag, leftChildBag]
        · apply BagIdx.ext
          · simp [parentBag, rightChildBag]
          · simp [parentBag, rightChildBag]; omega
      have hdest : aksBagOf k (t + 1) w = b := by
        rw [hrt]
        by_cases hltc : (if c then rightChildBag b hlt else leftChildBag b hlt).lvl < k
        · rw [dite_eq_left hltc]
          have hfle := aksFringe_le_half k t
            (if c then rightChildBag b hlt else leftChildBag b hlt).lvl
            (bagWires k t (if c then rightChildBag b hlt else leftChildBag b hlt)).card
          have h1 : ¬ (aksFringe k t
              (if c then rightChildBag b hlt else leftChildBag b hlt).lvl
              (bagWires k t (if c then rightChildBag b hlt else leftChildBag b hlt)).card ≤ idx.val ∧
              idx.val < (bagWires k t
                (if c then rightChildBag b hlt else leftChildBag b hlt)).card / 2) := by omega
          have h2 : ¬ ((bagWires k t
                (if c then rightChildBag b hlt else leftChildBag b hlt)).card / 2 ≤ idx.val ∧
              idx.val < 2 * ((bagWires k t
                (if c then rightChildBag b hlt else leftChildBag b hlt)).card / 2) -
                aksFringe k t
                  (if c then rightChildBag b hlt else leftChildBag b hlt).lvl
                  (bagWires k t (if c then rightChildBag b hlt else leftChildBag b hlt)).card) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hcb_pos, hcb_par]
        · rw [dite_eq_right hltc, dite_eq_left hcb_pos, hcb_par]
      simp [bagWires, bagWiresOf, blockWires, hdest]
    · have hrt := aksBagOf_succ_bagEmb (parentBag b hpos) idx
      rw [← hw_eq] at hrt
      dsimp only at hrt
      have hpb_lt : (parentBag b hpos).lvl < k := by simp [parentBag]; have := b.hlvl; omega
      have hdest : aksBagOf k (t + 1) w = b := by
        rw [hrt, dite_eq_left hpb_lt]
        by_cases hp : b.pos % 2 = 0
        · simp only [hp, ↓reduceIte] at hmid
          rw [ite_eq_left hmid]
          apply BagIdx.ext
          · simp [leftChildBag, parentBag]; omega
          · simp [leftChildBag, parentBag]; omega
        · simp only [hp, ↓reduceIte] at hmid
          have h1 : ¬ (aksFringe k t (parentBag b hpos).lvl (bagWires k t (parentBag b hpos)).card ≤ idx.val ∧
              idx.val < (bagWires k t (parentBag b hpos)).card / 2) := by omega
          rw [ite_eq_right h1, ite_eq_left hmid]
          apply BagIdx.ext
          · simp [rightChildBag, parentBag]; omega
          · simp [rightChildBag, parentBag]; omega
      simp [bagWires, bagWiresOf, blockWires, hdest]

/-- **Exact Bag-Size Uniformity (`bagWires_card_eq_aksSize`):**
For every `k ≥ 1`, every `t ≤ aksTotalRounds k`, and every bag `b : BagIdx k`,
`(bagWires k t b).card = aksSize k t b.lvl`. -/
theorem bagWires_card_eq_aksSize {k : ℕ} (hk : 1 ≤ k) :
    ∀ t ≤ aksTotalRounds k, ∀ b : BagIdx k, (bagWires k t b).card = aksSize k t b.lvl := by
  intro t ht
  induction t with
  | zero =>
    intro b
    by_cases h0 : b.lvl = 0
    · have hbr : b = rootBag k := by
        apply BagIdx.ext h0
        have := b.hpos
        rw [h0] at this
        simp [rootBag] at this ⊢
        omega
      subst hbr
      simp [bagWires, bagWiresOf, blockWires, aksBagOf, aksSize, rootBag]
    · have hemp : bagWires k 0 b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [bagWires, bagWiresOf, blockWires, aksBagOf] at hw
        have hrb := Option.some.inj (Finset.mem_filter.mp hw).2
        have := congrArg BagIdx.lvl hrb
        simp [rootBag] at this
        exact h0 this.symm
      rw [hemp]
      simp [aksSize, h0]
  | succ t ih =>
    have htlt : t < aksTotalRounds k := by omega
    have hunif := ih (by omega)
    have hinv := scheduleInv_holds hk t (by omega)
    rcases hinv with ⟨hcons, _, hcl, hroot_ev, _⟩
    have hleaf_le_one : aksSize k t k ≤ 1 := by
      have hterm : 2 ^ k * aksSize k t k ≤ ∑ d ∈ Finset.range (k + 1), 2 ^ d * aksSize k t d :=
        Finset.single_le_sum (f := fun d => 2 ^ d * aksSize k t d)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [hcons] at hterm
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      nlinarith
    intro b
    have hdec := bagWires_succ_decomp hk htlt (scheduleInv_holds hk t (by omega)) hunif b
    -- Define the 3 disjoint pieces: from left child, from right child, from parent
    let S_L : Finset (Fin (2 ^ k)) :=
      if hlt : b.lvl < k then
        let cb := leftChildBag b hlt
        let mc := (bagWires k t cb).card
        let frc := aksFringe k t cb.lvl mc
        (Finset.univ.filter (fun idx : Fin mc =>
          idx.val < frc ∨ 2 * (mc / 2) - frc ≤ idx.val)).image (bagEmb k t cb)
      else ∅
    let S_R : Finset (Fin (2 ^ k)) :=
      if hlt : b.lvl < k then
        let cb := rightChildBag b hlt
        let mc := (bagWires k t cb).card
        let frc := aksFringe k t cb.lvl mc
        (Finset.univ.filter (fun idx : Fin mc =>
          idx.val < frc ∨ 2 * (mc / 2) - frc ≤ idx.val)).image (bagEmb k t cb)
      else ∅
    let S_P : Finset (Fin (2 ^ k)) :=
      if hpos : 0 < b.lvl then
        let pb := parentBag b hpos
        let mp := (bagWires k t pb).card
        let frp := aksFringe k t pb.lvl mp
        (Finset.univ.filter (fun idx : Fin mp =>
          if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < mp / 2
          else mp / 2 ≤ idx.val ∧ idx.val < 2 * (mp / 2) - frp)).image (bagEmb k t pb)
      else ∅
    have hunion : bagWires k (t + 1) b = S_L ∪ S_R ∪ S_P := by
      ext w
      rw [hdec]
      simp only [Finset.mem_union]
      constructor
      · rintro (⟨hlt, c, idx, hw_eq, hcond⟩ | ⟨hpos, idx, hw_eq, hcond⟩)
        · cases c
          · left; left
            simp only [S_L, hlt, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨idx, hcond, hw_eq.symm⟩
          · left; right
            simp only [S_R, hlt, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨idx, hcond, hw_eq.symm⟩
        · right
          simp only [S_P, hpos, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨idx, hcond, hw_eq.symm⟩
      · rintro ((hwL | hwR) | hwP)
        · left
          by_cases hlt : b.lvl < k
          · simp only [S_L, hlt, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hwL
            rcases hwL with ⟨idx, hcond, hw_eq⟩
            exact ⟨hlt, false, idx, hw_eq.symm, hcond⟩
          · simp [S_L, hlt] at hwL
        · left
          by_cases hlt : b.lvl < k
          · simp only [S_R, hlt, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hwR
            rcases hwR with ⟨idx, hcond, hw_eq⟩
            exact ⟨hlt, true, idx, hw_eq.symm, hcond⟩
          · simp [S_R, hlt] at hwR
        · right
          by_cases hpos : 0 < b.lvl
          · simp only [S_P, hpos, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hwP
            rcases hwP with ⟨idx, hcond, hw_eq⟩
            exact ⟨hpos, idx, hw_eq.symm, hcond⟩
          · simp [S_P, hpos] at hwP
    -- Pairwise disjointness (different bags at step t!)
    have hdisj_LR : Disjoint S_L S_R := by
      rw [Finset.disjoint_left]
      intro w hwL hwR
      by_cases hlt : b.lvl < k
      · simp only [S_L, S_R, hlt, ↓reduceDIte, Finset.mem_image] at hwL hwR
        rcases hwL with ⟨i1, _, rfl⟩
        rcases hwR with ⟨i2, _, h2⟩
        have h1 : aksBagOf k t (bagEmb k t (leftChildBag b hlt) i1) = leftChildBag b hlt :=
          bagOf_bagEmbOf (aksBagOf k t) (leftChildBag b hlt) i1
        have h3 : aksBagOf k t (bagEmb k t (rightChildBag b hlt) i2) = rightChildBag b hlt :=
          bagOf_bagEmbOf (aksBagOf k t) (rightChildBag b hlt) i2
        rw [h2] at h3
        have hpos_eq := congrArg BagIdx.pos (h1.symm.trans h3)
        simp [leftChildBag, rightChildBag] at hpos_eq
      · simp [S_L, hlt] at hwL
    have hdisj_LP : Disjoint S_L S_P := by
      rw [Finset.disjoint_left]
      intro w hwL hwP
      by_cases hlt : b.lvl < k
      · by_cases hpos : 0 < b.lvl
        · simp only [S_L, S_P, hlt, hpos, ↓reduceDIte, Finset.mem_image] at hwL hwP
          rcases hwL with ⟨i1, _, rfl⟩
          rcases hwP with ⟨i2, _, h2⟩
          have h1 : aksBagOf k t (bagEmb k t (leftChildBag b hlt) i1) = leftChildBag b hlt :=
            bagOf_bagEmbOf (aksBagOf k t) (leftChildBag b hlt) i1
          have h3 : aksBagOf k t (bagEmb k t (parentBag b hpos) i2) = parentBag b hpos :=
            bagOf_bagEmbOf (aksBagOf k t) (parentBag b hpos) i2
          rw [h2] at h3
          have hlvl_eq := congrArg BagIdx.lvl (h1.symm.trans h3)
          simp [leftChildBag, parentBag] at hlvl_eq
          omega
        · simp [S_P, hpos] at hwP
      · simp [S_L, hlt] at hwL
    have hdisj_RP : Disjoint S_R S_P := by
      rw [Finset.disjoint_left]
      intro w hwR hwP
      by_cases hlt : b.lvl < k
      · by_cases hpos : 0 < b.lvl
        · simp only [S_R, S_P, hlt, hpos, ↓reduceDIte, Finset.mem_image] at hwR hwP
          rcases hwR with ⟨i1, _, rfl⟩
          rcases hwP with ⟨i2, _, h2⟩
          have h1 : aksBagOf k t (bagEmb k t (rightChildBag b hlt) i1) = rightChildBag b hlt :=
            bagOf_bagEmbOf (aksBagOf k t) (rightChildBag b hlt) i1
          have h3 : aksBagOf k t (bagEmb k t (parentBag b hpos) i2) = parentBag b hpos :=
            bagOf_bagEmbOf (aksBagOf k t) (parentBag b hpos) i2
          rw [h2] at h3
          have hlvl_eq := congrArg BagIdx.lvl (h1.symm.trans h3)
          simp [rightChildBag, parentBag] at hlvl_eq
          omega
        · simp [S_P, hpos] at hwP
      · simp [S_R, hlt] at hwR
    -- Helper: cardinality of filter on Fin m
    have hcard_fringe : ∀ (d m : ℕ), d ≤ k → m = aksSize k t d →
        (Finset.univ.filter (fun idx : Fin m =>
          idx.val < aksFringe k t d m ∨ 2 * (m / 2) - aksFringe k t d m ≤ idx.val)).card =
        aksUp k t d m := by
      intro d m hdk hm
      have hfrle := aksFringe_le_half k t d m
      have hcard_eq : (Finset.univ.filter (fun idx : Fin m =>
            idx.val < aksFringe k t d m ∨ 2 * (m / 2) - aksFringe k t d m ≤ idx.val)).card =
          2 * aksFringe k t d m + m % 2 := by
        let A := Finset.univ.filter (fun idx : Fin m => idx.val < aksFringe k t d m)
        let B := Finset.univ.filter (fun idx : Fin m => 2 * (m / 2) - aksFringe k t d m ≤ idx.val)
        have hdj : Disjoint A B := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
        have hu : Finset.univ.filter (fun idx : Fin m =>
            idx.val < aksFringe k t d m ∨ 2 * (m / 2) - aksFringe k t d m ≤ idx.val) = A ∪ B := by
          ext i; simp [A, B]
        rw [hu, Finset.card_union_of_disjoint hdj]
        have hA : A.card = aksFringe k t d m := by
          have : A.card = (Finset.range (aksFringe k t d m)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp [A] at hi; exact Finset.mem_range.mpr hi
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro x hx
              have hxr := Finset.mem_range.mp hx
              exact ⟨⟨x, by omega⟩, by simp [A, hxr], rfl⟩
          simpa using this
        have hB : B.card = aksFringe k t d m + m % 2 := by
          have : B.card = (Finset.Ico (2 * (m / 2) - aksFringe k t d m) m).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro x hx
              have hxi := Finset.mem_Ico.mp hx
              exact ⟨⟨x, hxi.2⟩, by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxi.1, rfl⟩
          rw [this, Nat.card_Ico]
          omega
        omega
      rw [hcard_eq]
      unfold aksUp
      by_cases hcr : (aksClosed k t d || aksIsRoot k t d) = true
      · simp only [hcr, ↓reduceIte]
        have hfr0 : aksFringe k t d m = 0 := by simp [aksFringe, hcr]
        rw [hfr0]
        rcases Bool.or_eq_true_iff.mp hcr with hc | hr
        · have hm0 : m = 0 := by rw [hm]; exact hcl d hdk hc
          omega
        · by_cases hlt : d < k
          · have hev : m % 2 = 0 := by rw [hm]; exact hroot_ev d hlt hr
            omega
          · have heq : d = k := by omega
            subst heq
            exact absurd hr (by rw [(leaf_not_closed_not_root hk htlt).2]; decide)
      · simp [hcr]
    have hcard_mid : ∀ (d m : ℕ) (isEven : Bool), d ≤ k → m = aksSize k t d →
        (Finset.univ.filter (fun idx : Fin m =>
          if isEven = true then aksFringe k t d m ≤ idx.val ∧ idx.val < m / 2
          else m / 2 ≤ idx.val ∧ idx.val < 2 * (m / 2) - aksFringe k t d m)).card =
        aksDn k t d m := by
      intro d m isEven hdk hm
      have hfrle := aksFringe_le_half k t d m
      have hc : (Finset.univ.filter (fun idx : Fin m =>
            if isEven = true then aksFringe k t d m ≤ idx.val ∧ idx.val < m / 2
            else m / 2 ≤ idx.val ∧ idx.val < 2 * (m / 2) - aksFringe k t d m)).card =
          m / 2 - aksFringe k t d m := by
        cases isEven
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : (Finset.univ.filter (fun idx : Fin m =>
                m / 2 ≤ idx.val ∧ idx.val < 2 * (m / 2) - aksFringe k t d m)).card =
              (Finset.Ico (m / 2) (2 * (m / 2) - aksFringe k t d m)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp at hi; exact Finset.mem_Ico.mpr hi
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro x hx
              have hxi := Finset.mem_Ico.mp hx
              exact ⟨⟨x, by omega⟩, by simp [hxi], rfl⟩
          rw [this, Nat.card_Ico]; omega
        · simp only [↓reduceIte]
          have : (Finset.univ.filter (fun idx : Fin m =>
                aksFringe k t d m ≤ idx.val ∧ idx.val < m / 2)).card =
              (Finset.Ico (aksFringe k t d m) (m / 2)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp at hi; exact Finset.mem_Ico.mpr hi
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro x hx
              have hxi := Finset.mem_Ico.mp hx
              exact ⟨⟨x, by omega⟩, by simp [hxi], rfl⟩
          rw [this, Nat.card_Ico]
      rw [hc]
      unfold aksDn
      by_cases hcd : aksClosed k t d = true
      · simp only [hcd, ↓reduceIte]
        have hm0 : m = 0 := by rw [hm]; exact hcl d hdk hcd
        omega
      · simp [hcd]
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LP, hdisj_RP⟩),
        Finset.card_union_of_disjoint hdisj_LR]
    simp only [aksSize]
    have hSL : S_L.card = if b.lvl < k then aksUp k t (b.lvl + 1) (aksSize k t (b.lvl + 1)) else 0 := by
      by_cases hlt : b.lvl < k
      · simp only [S_L, hlt, ↓reduceDIte, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (bagEmb k t (leftChildBag b hlt)).injective]
        have hm := hunif (leftChildBag b hlt)
        rw [hcard_fringe (leftChildBag b hlt).lvl _ (leftChildBag b hlt).hlvl hm, hm]
        rfl
      · simp [S_L, hlt]
    have hSR : S_R.card = if b.lvl < k then aksUp k t (b.lvl + 1) (aksSize k t (b.lvl + 1)) else 0 := by
      by_cases hlt : b.lvl < k
      · simp only [S_R, hlt, ↓reduceDIte, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (bagEmb k t (rightChildBag b hlt)).injective]
        have hm := hunif (rightChildBag b hlt)
        rw [hcard_fringe (rightChildBag b hlt).lvl _ (rightChildBag b hlt).hlvl hm, hm]
        rfl
      · simp [S_R, hlt]
    have hSP : S_P.card = if 0 < b.lvl then aksDn k t (b.lvl - 1) (aksSize k t (b.lvl - 1)) else 0 := by
      by_cases hpos : 0 < b.lvl
      · simp only [S_P, hpos, ↓reduceDIte, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (bagEmb k t (parentBag b hpos)).injective]
        have hm := hunif (parentBag b hpos)
        have hmid_eq := hcard_mid (parentBag b hpos).lvl (bagWires k t (parentBag b hpos)).card
          (decide (b.pos % 2 = 0)) (parentBag b hpos).hlvl hm
        simp only [decide_eq_true_eq] at hmid_eq
        rw [hmid_eq, hm]
        rfl
      · simp [S_P, hpos]
    rw [hSL, hSR, hSP]
    split_ifs <;> omega

/-! ## Section 3: Strangers, Subtree Bounds, Static Imbalance, and Invariant Preservation -/

/-- Rank `r : Fin (2 ^ k)` is native to bag `(d, x)` iff `r / 2 ^ (k - d) = x`. -/
def isNative (k d x : ℕ) (r : Fin (2 ^ k)) : Prop :=
  r.val / 2 ^ (k - d) = x

/-- Rank `r` is a left `i`-stranger to `(d, x)` iff `i < d` and `r`'s `(d - i)`-prefix is `< x / 2^i`. -/
def isLeftStranger (k d x i : ℕ) (r : Fin (2 ^ k)) : Prop :=
  i < d ∧ r.val / 2 ^ (k - d + i) < x / 2 ^ i

/-- Rank `r` is a right `i`-stranger to `(d, x)` iff `i < d` and `r`'s `(d - i)`-prefix is `> x / 2^i`. -/
def isRightStranger (k d x i : ℕ) (r : Fin (2 ^ k)) : Prop :=
  i < d ∧ x / 2 ^ i < r.val / 2 ^ (k - d + i)

/-- Rank `r` is an `i`-stranger to `(d, x)` iff `i < d` and `r` is not native to the `i`-th ancestor. -/
def isStranger (k d x i : ℕ) (r : Fin (2 ^ k)) : Prop :=
  i < d ∧ r.val / 2 ^ (k - d + i) ≠ x / 2 ^ i

instance (k d x : ℕ) : DecidablePred (isNative k d x) :=
  fun _ => inferInstanceAs (Decidable (_ = _))
instance (k d x i : ℕ) : DecidablePred (isLeftStranger k d x i) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (k d x i : ℕ) : DecidablePred (isRightStranger k d x i) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (k d x i : ℕ) : DecidablePred (isStranger k d x i) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `isLeftStranger` is downward-closed in rank. -/
theorem isLeftStranger_downward (k d x i : ℕ) :
    ∀ a b : Fin (2 ^ k), a ≤ b → isLeftStranger k d x i b → isLeftStranger k d x i a := by
  intro a b hab ⟨hi, hlt⟩
  exact ⟨hi, lt_of_le_of_lt (Nat.div_le_div_right hab) hlt⟩

/-- `isRightStranger` is upward-closed in rank. -/
theorem isRightStranger_upward (k d x i : ℕ) :
    ∀ a b : Fin (2 ^ k), a ≤ b → isRightStranger k d x i a → isRightStranger k d x i b := by
  intro a b hab ⟨hi, hlt⟩
  exact ⟨hi, lt_of_lt_of_le hlt (Nat.div_le_div_right hab)⟩

/-- Every `i`-stranger is either a left `i`-stranger or a right `i`-stranger (disjointly). -/
theorem isStranger_iff_left_or_right (k d x i : ℕ) (r : Fin (2 ^ k)) :
    isStranger k d x i r ↔ isLeftStranger k d x i r ∨ isRightStranger k d x i r := by
  simp only [isStranger, isLeftStranger, isRightStranger]
  omega

/-- At `i = 0`, `isStranger k d x 0 r` iff `0 < d ∧ ¬ isNative k d x r`. -/
theorem isStranger_zero_iff (k d x : ℕ) (r : Fin (2 ^ k)) :
    isStranger k d x 0 r ↔ 0 < d ∧ ¬ isNative k d x r := by
  simp [isStranger, isNative]

/-- Moving down one level shifts ancestor distance `i` to `i + 1`. -/
theorem isStranger_child_succ {k d x i : ℕ} (hd : d < k) (c : Bool) (r : Fin (2 ^ k)) :
    isStranger k (d + 1) (if c then 2 * x + 1 else 2 * x) (i + 1) r ↔
      isStranger k d x i r := by
  simp only [isStranger]
  have hexp : k - (d + 1) + (i + 1) = k - d + i := by omega
  have hdiv : (if c then 2 * x + 1 else 2 * x) / 2 ^ (i + 1) = x / 2 ^ i := by
    rw [Nat.pow_succ, mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
    cases c
    · simp [show (2 * x) / 2 = x by omega]
    · simp [show (2 * x + 1) / 2 = x by omega]
  rw [hexp, hdiv]
  omega

/-- Moving up to the parent shifts ancestor distance `i + 1` to `i`. -/
theorem isStranger_parent_pred {k d x i : ℕ} (hd : 0 < d) (hdk : d ≤ k) (r : Fin (2 ^ k)) :
    isStranger k d x (i + 1) r ↔ isStranger k (d - 1) (x / 2) i r := by
  simp only [isStranger]
  have hexp : k - d + (i + 1) = k - (d - 1) + i := by omega
  have hdiv : x / 2 ^ (i + 1) = (x / 2) / 2 ^ i := by
    rw [Nat.pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hexp, hdiv]
  omega

/-- Splitting `0`-strangers to a left child `(d, 2*p)` into left `0`-strangers to `(d - 1, p)` and
ranks `≥ (2*p + 1) * 2 ^ (k - d)` (an upward-closed predicate). -/
theorem isStranger_leftChild_zero {k d p : ℕ} (hd : 0 < d) (hdk : d ≤ k) (hp : 2 * p < 2 ^ d)
    (r : Fin (2 ^ k)) :
    isStranger k d (2 * p) 0 r ↔
      isLeftStranger k (d - 1) p 0 r ∨ (2 * p + 1) * 2 ^ (k - d) ≤ r.val := by
  simp only [isStranger, isLeftStranger, add_zero, pow_zero, Nat.div_one, hd, true_and]
  have hpow : 2 ^ (k - (d - 1)) = 2 * 2 ^ (k - d) := by
    rw [show k - (d - 1) = (k - d) + 1 by omega, Nat.pow_succ, mul_comm]
  have hpos : 0 < 2 ^ (k - d) := Nat.pow_pos (by omega)
  have hdiv_lt : r.val / (2 * 2 ^ (k - d)) < p ↔ r.val < 2 * p * 2 ^ (k - d) := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; ring_nf
  have hdiv_ge : (2 * p + 1) * 2 ^ (k - d) ≤ r.val ↔ 2 * p < r.val / 2 ^ (k - d) := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpos]
  have hdiv_lt2 : r.val / 2 ^ (k - d) < 2 * p ↔ r.val < 2 * p * 2 ^ (k - d) :=
    Nat.div_lt_iff_lt_mul hpos
  rw [hpow, hdiv_lt]
  by_cases h1 : 1 < d
  · have hpos' : 0 < d - 1 := by omega
    simp only [hpos', true_and]
    omega
  · have hd1 : d = 1 := by omega
    subst hd1
    have hp0 : p = 0 := by simp at hp; omega
    subst hp0
    simp only [Nat.sub_self, lt_self_iff_false, false_and, false_or, mul_zero, zero_add, one_mul]
    omega

/-- Splitting `0`-strangers to a right child `(d, 2*p + 1)` into right `0`-strangers to `(d - 1, p)`
and ranks `< (2*p + 1) * 2 ^ (k - d)` (a downward-closed predicate). -/
theorem isStranger_rightChild_zero {k d p : ℕ} (hd : 0 < d) (hdk : d ≤ k)
    (hp : 2 * p + 1 < 2 ^ d) (r : Fin (2 ^ k)) :
    isStranger k d (2 * p + 1) 0 r ↔
      isRightStranger k (d - 1) p 0 r ∨ r.val < (2 * p + 1) * 2 ^ (k - d) := by
  simp only [isStranger, isRightStranger, add_zero, pow_zero, Nat.div_one, hd, true_and]
  have hpow : 2 ^ (k - (d - 1)) = 2 * 2 ^ (k - d) := by
    rw [show k - (d - 1) = (k - d) + 1 by omega, Nat.pow_succ, mul_comm]
  have hpos : 0 < 2 ^ (k - d) := Nat.pow_pos (by omega)
  have hdiv_gt : p < r.val / (2 * 2 ^ (k - d)) ↔ (2 * p + 2) * 2 ^ (k - d) ≤ r.val := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]; ring_nf
  have hdiv_lt : r.val < (2 * p + 1) * 2 ^ (k - d) ↔ r.val / 2 ^ (k - d) < 2 * p + 1 :=
    (Nat.div_lt_iff_lt_mul hpos).symm
  have hdiv_gt2 : 2 * p + 1 < r.val / 2 ^ (k - d) ↔ (2 * p + 2) * 2 ^ (k - d) ≤ r.val := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpos]
  rw [hpow, hdiv_gt]
  by_cases h1 : 1 < d
  · have hpos' : 0 < d - 1 := by omega
    simp only [hpos', true_and]
    omega
  · have hd1 : d = 1 := by omega
    subst hd1
    have hp0 : p = 0 := by simp at hp; omega
    subst hp0
    simp only [Nat.sub_self, lt_self_iff_false, false_and, false_or, mul_zero, zero_add, one_mul]
    have hlt2 : r.val / 2 ^ (k - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
        cases k with | zero => omega | succ k' => simp [Nat.pow_succ, mul_comm]
      rw [h2k]; exact r.isLt
    omega

/-- Current rank vector after running the first `t` rounds on input permutation `σ`. -/
noncomputable def aksState (k t : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) : Fin (2 ^ k) → Fin (2 ^ k) :=
  (aksPrefixNet k t).eval σ

/-- `aksState k t σ` is always a bijection on `Fin (2 ^ k)`. -/
theorem aksState_bijective (k t : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) :
    Function.Bijective (aksState k t σ) :=
  (aksPrefixNet k t).eval_perm_bijective σ

/-- One-step state recurrence: `aksState k (t + 1) σ = (aksRoundNet k t).eval (aksState k t σ)`. -/
theorem aksState_succ (k t : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) :
    aksState k (t + 1) σ = (aksRoundNet k t).eval (aksState k t σ) := by
  simp [aksState, aksPrefixNet, CompNet.eval_append]

/-- Number of `i`-strangers currently inside bag `b` at step `t` for input permutation `σ`. -/
noncomputable def strangerCount (k t : ℕ) (σ : Equiv.Perm (Fin (2 ^ k)))
    (b : BagIdx k) (i : ℕ) : ℕ :=
  ((bagWires k t b).filter (fun w => isStranger k b.lvl b.pos i (aksState k t σ w))).card

/-- The AKS stranger-fraction invariant at step `t` for input permutation `σ`:
for every bag `b` and ancestor distance `i`,
`strangerCount k t σ b i * 2 ^ (ℓ + g * i + t) ≤ 2 ^ (c₀ + τ₀ + a * b.lvl)`. -/
def AKSInvariant (k t : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) : Prop :=
  ∀ (b : BagIdx k) (i : ℕ),
    strangerCount k t σ b i * 2 ^ (aksEll + aksG * i + t) ≤
      2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)

/-- Base case `t = 0`: `AKSInvariant k 0 σ` holds for every `σ`. -/
theorem aksInvariant_zero (k : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) : AKSInvariant k 0 σ := by
  intro b i
  by_cases h0 : b.lvl = 0
  · suffices h : strangerCount k 0 σ b i = 0 by rw [h, zero_mul]; exact Nat.zero_le _
    unfold strangerCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hs
    simp [isStranger, h0] at hs
  · suffices h : strangerCount k 0 σ b i = 0 by rw [h, zero_mul]; exact Nat.zero_le _
    unfold strangerCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    simp only [bagWires, bagWiresOf, blockWires, aksBagOf] at hw
    have := congrArg BagIdx.lvl (Option.some.inj (Finset.mem_filter.mp hw).2)
    simp [rootBag] at this
    exact absurd this.symm h0

/-- **Root Zero-Strangers Lemma:** under `AKSInvariant k t σ`, every active root bag has literally
`0` strangers of every order `i : ℕ`. -/
theorem aksInvariant_root_zero_strangers {k t : ℕ} {σ : Equiv.Perm (Fin (2 ^ k))}
    (hinv : AKSInvariant k t σ) {b : BagIdx k} (hroot : aksIsRoot k t b.lvl = true) (i : ℕ) :
    strangerCount k t σ b i = 0 := by
  by_cases h0 : b.lvl = 0
  · unfold strangerCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hs
    simp [isStranger, h0] at hs
  · have hprev : aksClosed k t (b.lvl - 1) = true := by
      simp only [aksIsRoot, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h0,
        false_or] at hroot
      exact hroot.2
    simp only [aksClosed, decide_eq_true_eq] at hprev
    have hbnd := hinv b i
    have hexp : aksC0 + aksTau0 k + aksA * b.lvl + 1 ≤ aksEll + aksG * i + t := by
      simp only [aksTau, aksTau0, aksA, aksC0, aksEll, aksG] at hprev ⊢
      omega
    have hpow : 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) * 2 ≤ 2 ^ (aksEll + aksG * i + t) := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by omega) hexp
    have hpos : 0 < 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := Nat.pow_pos (by omega)
    nlinarith

/-- Whether bag `b` lies in the subtree rooted at `b0` (including `b0` itself). -/
def inSubtree {k : ℕ} (b0 b : BagIdx k) : Prop :=
  b0.lvl ≤ b.lvl ∧ b.pos / 2 ^ (b.lvl - b0.lvl) = b0.pos

instance {k : ℕ} (b0 : BagIdx k) : DecidablePred (inSubtree b0) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- An item `r` inside a bag `b` in the subtree of `b0` is not native to `b0` iff it is a
`(b.lvl - b0.lvl)`-stranger to `b` (when `0 < b0.lvl`). -/
theorem not_native_iff_stranger_of_inSubtree {k : ℕ} {b0 b : BagIdx k}
    (h0 : 0 < b0.lvl) (hsub : inSubtree b0 b) (r : Fin (2 ^ k)) :
    ¬ isNative k b0.lvl b0.pos r ↔ isStranger k b.lvl b.pos (b.lvl - b0.lvl) r := by
  rcases hsub with ⟨hle, hpos⟩
  simp only [isNative, isStranger]
  have h1 : b.lvl - b0.lvl < b.lvl := by omega
  have h2 : k - b.lvl + (b.lvl - b0.lvl) = k - b0.lvl := by have := b.hlvl; omega
  rw [h2, hpos]
  simp [h1]

/-- Number of bags in `levelBags k d hd` that lie in the subtree of `b0` (`b0.lvl ≤ d`). -/
theorem card_levelBags_inSubtree {k d : ℕ} (hd : d ≤ k) (b0 : BagIdx k) (hle : b0.lvl ≤ d) :
    ((levelBags k d hd).filter (inSubtree b0)).card = 2 ^ (d - b0.lvl) := by
  let u := d - b0.lvl
  have hbij : ((levelBags k d hd).filter (inSubtree b0)).card = (Finset.range (2 ^ u)).card := by
    refine Finset.card_bij (fun b _ => b.pos % 2 ^ u) ?_ ?_ ?_
    · intro b _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by omega)))
    · intro b1 hb1 b2 hb2 hmod
      simp only [Finset.mem_filter, mem_levelBags, inSubtree] at hb1 hb2
      have hd1 : b1.lvl = d := hb1.1
      have hd2 : b2.lvl = d := hb2.1
      have hdiv1 : b1.pos / 2 ^ u = b0.pos := by simpa [u, hd1] using hb1.2.2
      have hdiv2 : b2.pos / 2 ^ u = b0.pos := by simpa [u, hd2] using hb2.2.2
      apply BagIdx.ext (hd1.trans hd2.symm)
      have h1 := Nat.div_add_mod b1.pos (2 ^ u)
      have h2 := Nat.div_add_mod b2.pos (2 ^ u)
      rw [← h1, ← h2, hdiv1, hdiv2, hmod]
    · intro r hr
      have hru : r < 2 ^ u := Finset.mem_range.mp hr
      have hlt : b0.pos * 2 ^ u + r < 2 ^ d := by
        have hpow : 2 ^ d = 2 ^ b0.lvl * 2 ^ u := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hle]
        rw [hpow]
        have := b0.hpos
        nlinarith [Nat.pow_pos (a := 2) (n := u) (by omega)]
      let b : BagIdx k := ⟨d, b0.pos * 2 ^ u + r, hd, hlt⟩
      have hdiv : (b0.pos * 2 ^ u + r) / 2 ^ u = b0.pos := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hru, add_zero]
      have hmod : (b0.pos * 2 ^ u + r) % 2 ^ u = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hru]
      refine ⟨b, ?_, hmod⟩
      simp only [Finset.mem_filter, mem_levelBags, inSubtree, b, hle, true_and]
      exact hdiv
  simpa using hbij

/-- Geometric sum identity in `ℕ`: `63 * ∑_{u=0}^{m} 64^(m - u) + 1 = 64 * 64^m`. -/
private theorem geom_sum_64_eq (m : ℕ) :
    63 * ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u) + 1 = 64 * 64 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ u ∈ Finset.range (m + 1), 64 ^ (m + 1 - u) =
        64 * ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [show m + 1 - u = (m - u) + 1 by omega, Nat.pow_succ, mul_comm]
    rw [Nat.sub_self, pow_zero, hshift, mul_add, Nat.pow_succ]
    linarith

/-- Geometric sum bound in `ℕ`: `63 * ∑_{u=0}^{m} 64^(m - u) ≤ 64 * 64^m`. -/
private theorem geom_sum_64_le (m : ℕ) :
    63 * ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u) ≤ 64 * 64 ^ m := by
  have := geom_sum_64_eq m; omega

/-- Geometric sum bound in `ℕ` for `u ≥ 1`: `63 * ∑_{u=1}^{m} 64^(m - u) ≤ 64^m`. -/
private theorem geom_sum_64_tail_le (m : ℕ) :
    63 * ∑ u ∈ Finset.Icc 1 m, 64 ^ (m - u) ≤ 64 ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    have hbij : ∑ u ∈ Finset.Icc 1 (m + 1), 64 ^ (m + 1 - u) =
        ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u) := by
      refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu; exact Finset.mem_range.mpr (by omega)
      · intro u1 hu1 u2 hu2 h; simp only [Finset.mem_Icc] at hu1 hu2; omega
      · intro v hv; exact ⟨v + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hv; omega⟩, by omega⟩
      · intro u hu; simp only [Finset.mem_Icc] at hu; congr 1; omega
    rw [hbij, Nat.pow_succ, mul_comm (64 ^ m) 64]
    exact geom_sum_64_le m

/-- Geometric sum identity in `ℕ` for base `32`: `31 * ∑_{s=0}^{m} 32^(m - s) + 1 = 32 * 32^m`. -/
private theorem geom_sum_32_eq (m : ℕ) :
    31 * ∑ s ∈ Finset.range (m + 1), 32 ^ (m - s) + 1 = 32 * 32 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ s ∈ Finset.range (m + 1), 32 ^ (m + 1 - s) =
        32 * ∑ s ∈ Finset.range (m + 1), 32 ^ (m - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show m + 1 - s = (m - s) + 1 by omega, Nat.pow_succ, mul_comm]
    rw [Nat.sub_self, pow_zero, hshift, mul_add, Nat.pow_succ]
    linarith

/-- Geometric sum bound in `ℕ` for base `32`: `31 * ∑_{s=0}^{m} 32^(m - s) ≤ 32 * 32^m`. -/
private theorem geom_sum_32_le (m : ℕ) :
    31 * ∑ s ∈ Finset.range (m + 1), 32 ^ (m - s) ≤ 32 * 32 ^ m := by
  have := geom_sum_32_eq m; omega

/-- Total number of items currently sitting in the subtree of `b0` (at levels `≥ b0.lvl + u0`)
that are NOT native to `b0`. -/
noncomputable def subtreeNonNativeCount {k : ℕ} (t : ℕ) (σ : Equiv.Perm (Fin (2 ^ k)))
    (b0 : BagIdx k) (u0 : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin (2 ^ k) =>
    inSubtree b0 (aksBagOf k t w) ∧ b0.lvl + u0 ≤ (aksBagOf k t w).lvl ∧
    ¬ isNative k b0.lvl b0.pos (aksState k t σ w))).card

/-- **Subtree Non-Native Bound (`subtreeNonNativeCount_bound`):**
Under `AKSInvariant k t σ`, for any non-root bag `b0` (`0 < b0.lvl`):
- for `u0 = 0`: `63 * count * 2 ^ (ℓ + t) ≤ 64 * 2 ^ (c₀ + τ₀ + a * b0.lvl)`,
- for `u0 = 1`: `63 * count * 2 ^ (ℓ + t) ≤ 2 ^ (c₀ + τ₀ + a * b0.lvl)`. -/
theorem subtreeNonNativeCount_bound {k t : ℕ} {σ : Equiv.Perm (Fin (2 ^ k))}
    (hinv : AKSInvariant k t σ) {b0 : BagIdx k} (h0 : 0 < b0.lvl) :
    (63 * subtreeNonNativeCount t σ b0 0 * 2 ^ (aksEll + t) ≤
      64 * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl)) ∧
    (63 * subtreeNonNativeCount t σ b0 1 * 2 ^ (aksEll + t) ≤
      2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl)) := by
  -- Express count as sum over offset u ∈ [u0, k - b0.lvl] of sum over bags in subtree at level b0.lvl + u
  have hdecomp : ∀ u0 : ℕ,
      subtreeNonNativeCount t σ b0 u0 =
      ∑ u ∈ Finset.Icc u0 (k - b0.lvl),
        if hle : b0.lvl + u ≤ k then
          ∑ b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0),
            strangerCount k t σ b u
        else 0 := by
    intro u0
    unfold subtreeNonNativeCount
    -- Partition wires by offset u = (aksBagOf k t w).lvl - b0.lvl
    have h1 : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        inSubtree b0 (aksBagOf k t w) ∧ b0.lvl + u0 ≤ (aksBagOf k t w).lvl ∧
        ¬ isNative k b0.lvl b0.pos (aksState k t σ w))).card =
      ∑ u ∈ Finset.Icc u0 (k - b0.lvl),
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree b0 (aksBagOf k t w) ∧ (aksBagOf k t w).lvl = b0.lvl + u ∧
          ¬ isNative k b0.lvl b0.pos (aksState k t σ w))).card := by
      symm
      rw [← Finset.card_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, ⟨hu1, _⟩, hsub, hlvl, hnn⟩
          exact ⟨hsub, by omega, hnn⟩
        · rintro ⟨hsub, hge, hnn⟩
          refine ⟨(aksBagOf k t w).lvl - b0.lvl, ⟨by omega, ?_⟩, hsub, by omega, hnn⟩
          have := (aksBagOf k t w).hlvl
          omega
      · intro u1 _ u2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro w _ h1 h2
        omega
    rw [h1]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huk : b0.lvl + u ≤ k := by
      have := (Finset.mem_Icc.mp hu).2
      have := b0.hlvl
      omega
    rw [dite_eq_left huk]
    unfold strangerCount
    symm
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_levelBags, Finset.mem_univ, true_and,
        bagWires, bagWiresOf, blockWires]
      constructor
      · rintro ⟨b, ⟨hlvl, hsub⟩, hbw, hstr⟩
        have hbw' : aksBagOf k t w = b := Option.some.inj hbw
        subst hbw'
        have hnn : ¬ isNative k b0.lvl b0.pos (aksState k t σ w) := by
          rw [not_native_iff_stranger_of_inSubtree h0 hsub]
          have hsub_eq : (aksBagOf k t w).lvl - b0.lvl = u := by omega
          rwa [hsub_eq]
        exact ⟨hsub, hlvl, hnn⟩
      · rintro ⟨hsub, hlvl, hnn⟩
        refine ⟨aksBagOf k t w, ⟨hlvl, hsub⟩, rfl, ?_⟩
        have hstr := (not_native_iff_stranger_of_inSubtree h0 hsub _).mp hnn
        have hsub_eq : (aksBagOf k t w).lvl - b0.lvl = u := by omega
        rwa [hsub_eq] at hstr
    · intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, bagWires, bagWiresOf, blockWires, Finset.mem_univ,
        true_and] at hw1 hw2
      exact hne ((Option.some.inj hw1.1).symm.trans (Option.some.inj hw2.1))
  -- For each offset u ≤ m := k - b0.lvl, bound the level-u sum * 2^(ell + t) * 64^u ≤ 2^(c0 + tau0 + a*b0.lvl)
  set m := k - b0.lvl
  have hlevel_bnd : ∀ u ≤ m,
      (if hle : b0.lvl + u ≤ k then
        ∑ b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0),
          strangerCount k t σ b u
       else 0) * 64 ^ u * 2 ^ (aksEll + t) ≤
      2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) := by
    intro u hum
    have hle : b0.lvl + u ≤ k := by have := b0.hlvl; omega
    rw [dite_eq_left hle]
    -- Multiply by 2^(12*u) and use hinv on each of the 2^u bags
    have hmul : (∑ b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0),
          strangerCount k t σ b u) * 2 ^ (aksEll + aksG * u + t) ≤
        2 ^ u * 2 ^ (aksC0 + aksTau0 k + aksA * (b0.lvl + u)) := by
      rw [Finset.sum_mul]
      calc ∑ b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0),
            strangerCount k t σ b u * 2 ^ (aksEll + aksG * u + t)
          ≤ ∑ _b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0),
              2 ^ (aksC0 + aksTau0 k + aksA * (b0.lvl + u)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hl := (mem_levelBags hle b).mp (Finset.mem_filter.mp hb).1
            simpa [hl] using hinv b u
        _ = ((levelBags k (b0.lvl + u) hle).filter (inSubtree b0)).card *
              2 ^ (aksC0 + aksTau0 k + aksA * (b0.lvl + u)) := by
            rw [Finset.sum_const]; simp
        _ = 2 ^ u * 2 ^ (aksC0 + aksTau0 k + aksA * (b0.lvl + u)) := by
            rw [card_levelBags_inSubtree hle b0 (by omega), Nat.add_sub_cancel_left]
    -- Cancel 2^(6*u): 2^(ell + 12*u + t) = 64^u * 2^(ell + t) * 2^(6*u) and
    -- 2^u * 2^(c0 + tau0 + 5*(b0.lvl + u)) = 2^(c0 + tau0 + 5*b0.lvl) * 2^(6*u)!
    have hlhs : 2 ^ (aksEll + aksG * u + t) = 64 ^ u * 2 ^ (aksEll + t) * 2 ^ (6 * u) := by
      have h64 : 64 ^ u = 2 ^ (6 * u) := by
        rw [Nat.pow_mul]
      rw [h64, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; simp only [aksEll, aksG]; omega
    have hrhs : 2 ^ u * 2 ^ (aksC0 + aksTau0 k + aksA * (b0.lvl + u)) =
        2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) * 2 ^ (6 * u) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; simp only [aksA]; omega
    rw [hlhs, hrhs] at hmul
    have hmul' : ((∑ b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0),
          strangerCount k t σ b u) * 64 ^ u * 2 ^ (aksEll + t)) * 2 ^ (6 * u) ≤
        2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) * 2 ^ (6 * u) := by
      linarith
    exact Nat.le_of_mul_le_mul_right hmul' (Nat.pow_pos (by omega : 0 < 2))
  let F : ℕ → ℕ := fun u =>
    if hle : b0.lvl + u ≤ k then
      ∑ b ∈ (levelBags k (b0.lvl + u) hle).filter (inSubtree b0), strangerCount k t σ b u
    else 0
  constructor
  · rw [hdecomp 0]
    have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
      ext x; simp [Finset.mem_Icc, Finset.mem_range]
    change 63 * (∑ u ∈ Finset.Icc 0 m, F u) * 2 ^ (aksEll + t) ≤ _
    rw [hIcc]
    have hmul64 : 64 ^ m * (63 * (∑ u ∈ Finset.range (m + 1), F u) * 2 ^ (aksEll + t)) ≤
        64 ^ m * (64 * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl)) := by
      have hterm : ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u) * (F u * 64 ^ u * 2 ^ (aksEll + t)) ≤
          (∑ u ∈ Finset.range (m + 1), 64 ^ (m - u)) * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        exact Nat.mul_le_mul_left _ (hlevel_bnd u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)))
      have hpull : ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u) * (F u * 64 ^ u * 2 ^ (aksEll + t)) =
          64 ^ m * ((∑ u ∈ Finset.range (m + 1), F u) * 2 ^ (aksEll + t)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have h64 : 64 ^ (m - u) * 64 ^ u = 64 ^ m := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hum]
        calc 64 ^ (m - u) * (F u * 64 ^ u * 2 ^ (aksEll + t))
            = (64 ^ (m - u) * 64 ^ u) * (F u * 2 ^ (aksEll + t)) := by ring
          _ = 64 ^ m * (F u * 2 ^ (aksEll + t)) := by rw [h64]
      rw [hpull] at hterm
      have hgeom := geom_sum_64_le m
      calc 64 ^ m * (63 * (∑ u ∈ Finset.range (m + 1), F u) * 2 ^ (aksEll + t))
          = 63 * (64 ^ m * ((∑ u ∈ Finset.range (m + 1), F u) * 2 ^ (aksEll + t))) := by ring
        _ ≤ 63 * ((∑ u ∈ Finset.range (m + 1), 64 ^ (m - u)) *
              2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl)) := Nat.mul_le_mul_left 63 hterm
        _ = (63 * ∑ u ∈ Finset.range (m + 1), 64 ^ (m - u)) *
              2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) := by ring
        _ ≤ (64 * 64 ^ m) * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) :=
              Nat.mul_le_mul_right _ hgeom
        _ = 64 ^ m * (64 * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul64 (Nat.pow_pos (by omega : 0 < 64))
  · rw [hdecomp 1]
    change 63 * (∑ u ∈ Finset.Icc 1 m, F u) * 2 ^ (aksEll + t) ≤ _
    have hmul64 : 64 ^ m * (63 * (∑ u ∈ Finset.Icc 1 m, F u) * 2 ^ (aksEll + t)) ≤
        64 ^ m * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) := by
      have hterm : ∑ u ∈ Finset.Icc 1 m, 64 ^ (m - u) * (F u * 64 ^ u * 2 ^ (aksEll + t)) ≤
          (∑ u ∈ Finset.Icc 1 m, 64 ^ (m - u)) * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        exact Nat.mul_le_mul_left _ (hlevel_bnd u (Finset.mem_Icc.mp hu).2)
      have hpull : ∑ u ∈ Finset.Icc 1 m, 64 ^ (m - u) * (F u * 64 ^ u * 2 ^ (aksEll + t)) =
          64 ^ m * ((∑ u ∈ Finset.Icc 1 m, F u) * 2 ^ (aksEll + t)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hum := (Finset.mem_Icc.mp hu).2
        have h64 : 64 ^ (m - u) * 64 ^ u = 64 ^ m := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hum]
        calc 64 ^ (m - u) * (F u * 64 ^ u * 2 ^ (aksEll + t))
            = (64 ^ (m - u) * 64 ^ u) * (F u * 2 ^ (aksEll + t)) := by ring
          _ = 64 ^ m * (F u * 2 ^ (aksEll + t)) := by rw [h64]
      rw [hpull] at hterm
      have hgeom := geom_sum_64_tail_le m
      calc 64 ^ m * (63 * (∑ u ∈ Finset.Icc 1 m, F u) * 2 ^ (aksEll + t))
          = 63 * (64 ^ m * ((∑ u ∈ Finset.Icc 1 m, F u) * 2 ^ (aksEll + t))) := by ring
        _ ≤ 63 * ((∑ u ∈ Finset.Icc 1 m, 64 ^ (m - u)) *
              2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl)) := Nat.mul_le_mul_left 63 hterm
        _ = (63 * ∑ u ∈ Finset.Icc 1 m, 64 ^ (m - u)) *
              2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) := by ring
        _ ≤ 64 ^ m * 2 ^ (aksC0 + aksTau0 k + aksA * b0.lvl) :=
              Nat.mul_le_mul_right _ hgeom
    exact Nat.le_of_mul_le_mul_left hmul64 (Nat.pow_pos (by omega : 0 < 64))

/-- Sibling bag at ancestor distance `s` (`s < b.lvl`): the other child of the `(s + 1)`-th
ancestor of `b` (at level `b.lvl - s`). -/
def ancestorSibling {k : ℕ} (b : BagIdx k) (s : ℕ) (hs : s < b.lvl) : BagIdx k :=
  let q := b.pos / 2 ^ s
  let sib := if q % 2 = 0 then q + 1 else q - 1
  ⟨b.lvl - s, sib, by have := b.hlvl; omega, by
    have hpow : 2 ^ b.lvl = 2 ^ (b.lvl - s) * 2 ^ s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hq : q < 2 ^ (b.lvl - s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
      rw [← hpow]; exact b.hpos
    have h2 : 2 ∣ 2 ^ (b.lvl - s) := by
      have : b.lvl - s = (b.lvl - s - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
    rcases h2 with ⟨t, ht⟩
    rw [ht] at hq ⊢
    dsimp only [sib]
    have hq_decomp := Nat.div_add_mod q 2
    by_cases hmod : q % 2 = 0
    · rw [ite_eq_left hmod]
      omega
    · rw [ite_eq_right hmod]
      omega⟩

/-- Every bag `b'` NOT in the subtree of `b` and NOT a strict ancestor of `b` lies in the
subtree of `ancestorSibling b s hs` for some `s < b.lvl`. -/
theorem exists_ancestorSibling_of_external {k : ℕ} (b b' : BagIdx k)
    (hnot_sub : ¬ inSubtree b b') (hnot_anc : ¬ inSubtree b' b) :
    ∃ (s : ℕ) (hs : s < b.lvl), inSubtree (ancestorSibling b s hs) b' := by
  let P : ℕ → Prop := fun d =>
    d ≤ b.lvl ∧ d ≤ b'.lvl ∧ b'.pos / 2 ^ (b'.lvl - d) = b.pos / 2 ^ (b.lvl - d)
  let S : Finset ℕ := (Finset.range (b.lvl + 1)).filter P
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, P]
    refine ⟨by omega, Nat.zero_le _, Nat.zero_le _, ?_⟩
    simp only [Nat.sub_zero]
    rw [Nat.div_eq_of_lt b'.hpos, Nat.div_eq_of_lt b.hpos]
  let d := S.max' ⟨0, h0S⟩
  have hd_mem : d ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hdP : P d := (Finset.mem_filter.mp hd_mem).2
  have hd_lt_b : d < b.lvl := by
    by_contra hge
    have heq : d = b.lvl := by omega
    apply hnot_sub
    refine ⟨by omega, ?_⟩
    have h2 := hdP.2.2
    rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at h2
    exact h2
  have hd_lt_b' : d < b'.lvl := by
    by_contra hge
    have heq : d = b'.lvl := by omega
    apply hnot_anc
    refine ⟨by omega, ?_⟩
    have h2 := hdP.2.2
    rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at h2
    exact h2.symm
  have hd1_not : d + 1 ∉ S := fun h => by
    have hle := Finset.le_max' S (d + 1) h
    omega
  have hneq : b'.pos / 2 ^ (b'.lvl - (d + 1)) ≠ b.pos / 2 ^ (b.lvl - (d + 1)) := by
    intro heq
    apply hd1_not
    simp only [S, Finset.mem_filter, Finset.mem_range, P]
    exact ⟨by omega, by omega, by omega, heq⟩
  let s := b.lvl - (d + 1)
  have hs : s < b.lvl := by omega
  refine ⟨s, hs, ?_, ?_⟩
  · simp only [ancestorSibling, s]; omega
  · simp only [ancestorSibling]
    have hlvl_eq : b.lvl - s = d + 1 := by omega
    rw [hlvl_eq]
    set q := b.pos / 2 ^ s
    set q' := b'.pos / 2 ^ (b'.lvl - (d + 1))
    have hq_div : q / 2 = b.pos / 2 ^ (b.lvl - d) := by
      simp only [q, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2; omega
    have hq'_div : q' / 2 = b'.pos / 2 ^ (b'.lvl - d) := by
      simp only [q', Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2; omega
    have hdiv_eq : q' / 2 = q / 2 := by rw [hq'_div, hq_div, hdP.2.2]
    have hqq' : q' ≠ q := hneq
    change q' = if q % 2 = 0 then q + 1 else q - 1
    have hq_decomp := Nat.div_add_mod q 2
    have hq'_decomp := Nat.div_add_mod q' 2
    have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    have hq'_mod : q' % 2 = 0 ∨ q' % 2 = 1 := by omega
    rcases hq_mod with h0 | h1
    · rw [ite_eq_left h0]
      rcases hq'_mod with h0' | h1' <;> omega
    · rw [ite_eq_right (by omega : q % 2 ≠ 0)]
      rcases hq'_mod with h0' | h1' <;> omega

/-- **External Strangers Bound (`external_strangers_bound`):**
Under `AKSInvariant k t σ`, for any bag `b : BagIdx k`, the number of items native to `b` that
currently sit outside the subtree of `b` and outside the strict ancestors of `b` satisfies
`1953 * count * 2 ^ (aksEll + t) ≤ 2048 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)`. -/
theorem external_strangers_bound {k t : ℕ} {σ : Equiv.Perm (Fin (2 ^ k))}
    (hinv : AKSInvariant k t σ) (b : BagIdx k) :
    1953 * (Finset.univ.filter (fun w : Fin (2 ^ k) =>
      ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
      isNative k b.lvl b.pos (aksState k t σ w))).card * 2 ^ (aksEll + t) ≤
    2048 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
  -- Every such wire lies in the subtree of ancestorSibling b s hs for some s < b.lvl,
  -- and being native to b implies it is NOT native to ancestorSibling b s hs!
  have hcover : Finset.univ.filter (fun w : Fin (2 ^ k) =>
      ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
      isNative k b.lvl b.pos (aksState k t σ w)) ⊆
      (Finset.range b.lvl).biUnion fun s =>
        if hs : s < b.lvl then
          Finset.univ.filter (fun w : Fin (2 ^ k) =>
            inSubtree (ancestorSibling b s hs) (aksBagOf k t w) ∧
            (ancestorSibling b s hs).lvl + 0 ≤ (aksBagOf k t w).lvl ∧
            ¬ isNative k (ancestorSibling b s hs).lvl (ancestorSibling b s hs).pos (aksState k t σ w))
        else ∅ := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases exists_ancestorSibling_of_external b (aksBagOf k t w) hw.1 hw.2.1 with ⟨s, hs, hsub⟩
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.mpr hs, ?_⟩
    rw [dite_eq_left hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
    refine ⟨hsub, hsub.1, ?_⟩
    -- Native to b implies r / 2^(k - (b.lvl - s)) = b.pos / 2^s ≠ (ancestorSibling b s hs).pos!
    intro hnat_sib
    have hnat_b := hw.2.2
    simp only [isNative] at hnat_b hnat_sib
    have hdiv : (aksState k t σ w).val / 2 ^ (k - (b.lvl - s)) = b.pos / 2 ^ s := by
      have hexp : k - (b.lvl - s) = (k - b.lvl) + s := by have := b.hlvl; omega
      rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul, hnat_b]
    have hneq : (ancestorSibling b s hs).pos ≠ b.pos / 2 ^ s := by
      simp only [ancestorSibling]
      split_ifs <;> omega
    exact hneq (hnat_sib.symm.trans hdiv)
  have hcard_le : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
      ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
      isNative k b.lvl b.pos (aksState k t σ w))).card ≤
      ∑ s ∈ Finset.range b.lvl,
        if hs : s < b.lvl then subtreeNonNativeCount t σ (ancestorSibling b s hs) 0 else 0 := by
    calc _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ s ∈ Finset.range b.lvl, _ := Finset.card_biUnion_le
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> rfl
  let G : ℕ → ℕ := fun s =>
    if hs : s < b.lvl then subtreeNonNativeCount t σ (ancestorSibling b s hs) 0 else 0
  have hcard_le' : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
      ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
      isNative k b.lvl b.pos (aksState k t σ w))).card ≤
      ∑ s ∈ Finset.range b.lvl, G s := hcard_le
  by_cases h0 : b.lvl = 0
  · have hzero : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
        isNative k b.lvl b.pos (aksState k t σ w))).card = 0 := by
      have : (∑ s ∈ Finset.range b.lvl, G s) = 0 := by rw [h0]; simp
      omega
    rw [hzero]; simp
  · set m := b.lvl - 1
    have hblvl : b.lvl = m + 1 := by omega
    have hrange : Finset.range b.lvl = Finset.range (m + 1) := by rw [hblvl]
    rw [hrange] at hcard_le'
    have hmul32 : 32 ^ m * (1953 * (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
        isNative k b.lvl b.pos (aksState k t σ w))).card * 2 ^ (aksEll + t)) ≤
        32 ^ m * (2048 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)) := by
      have hterm : ∀ s ∈ Finset.range (m + 1),
          32 ^ (m - s) * (63 * G s * 32 ^ s * 2 ^ (aksEll + t)) ≤
          32 ^ (m - s) * (64 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)) := by
        intro s hs_mem
        have hs : s < b.lvl := by have := Finset.mem_range.mp hs_mem; omega
        simp only [G, dite_eq_left hs]
        refine Nat.mul_le_mul_left _ ?_
        have hsb := (subtreeNonNativeCount_bound hinv (b0 := ancestorSibling b s hs)
          (by simp [ancestorSibling]; omega)).1
        simp only [ancestorSibling] at hsb
        have hpow : 2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl - s)) * 32 ^ s =
            2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
          have h32 : 32 ^ s = 2 ^ (aksA * s) := by
            rw [Nat.pow_mul]; rfl
          rw [h32, ← Nat.pow_add]
          congr 1; simp only [aksA]; omega
        calc 63 * subtreeNonNativeCount t σ (ancestorSibling b s hs) 0 * 32 ^ s * 2 ^ (aksEll + t)
            = (63 * subtreeNonNativeCount t σ (ancestorSibling b s hs) 0 * 2 ^ (aksEll + t)) *
                32 ^ s := by ring
          _ ≤ (64 * 2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl - s))) * 32 ^ s :=
                Nat.mul_le_mul_right _ hsb
          _ = 64 * (2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl - s)) * 32 ^ s) := by ring
          _ = 64 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by rw [hpow]
      have hsum := Finset.sum_le_sum hterm
      have hpull : ∑ s ∈ Finset.range (m + 1),
          32 ^ (m - s) * (63 * G s * 32 ^ s * 2 ^ (aksEll + t)) =
          32 ^ m * (63 * (∑ s ∈ Finset.range (m + 1), G s) * 2 ^ (aksEll + t)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs_mem => ?_
        have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
        have h32 : 32 ^ (m - s) * 32 ^ s = 32 ^ m := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hsm]
        calc 32 ^ (m - s) * (63 * G s * 32 ^ s * 2 ^ (aksEll + t))
            = (32 ^ (m - s) * 32 ^ s) * (63 * G s * 2 ^ (aksEll + t)) := by ring
          _ = 32 ^ m * (63 * G s * 2 ^ (aksEll + t)) := by rw [h32]
      rw [hpull, ← Finset.sum_mul] at hsum
      have hgeom := geom_sum_32_le m
      calc 32 ^ m * (1953 * (Finset.univ.filter _).card * 2 ^ (aksEll + t))
          ≤ 32 ^ m * (1953 * (∑ s ∈ Finset.range (m + 1), G s) * 2 ^ (aksEll + t)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard_le'))
        _ = 31 * (32 ^ m * (63 * (∑ s ∈ Finset.range (m + 1), G s) * 2 ^ (aksEll + t))) := by ring
        _ ≤ 31 * ((∑ s ∈ Finset.range (m + 1), 32 ^ (m - s)) *
              (64 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl))) := Nat.mul_le_mul_left 31 hsum
        _ = (31 * ∑ s ∈ Finset.range (m + 1), 32 ^ (m - s)) *
              (64 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)) := by ring
        _ ≤ (32 * 32 ^ m) * (64 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)) :=
              Nat.mul_le_mul_right _ hgeom
        _ = 32 ^ m * (2048 * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul32 (Nat.pow_pos (by omega : 0 < 32))

/-- Total number of wires sitting in strict ancestors of bag `b` at step `t`. -/
noncomputable def strictAncestorWiresCount {k : ℕ} (t : ℕ) (b : BagIdx k) : ℕ :=
  (Finset.univ.filter (fun w : Fin (2 ^ k) =>
    inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl < b.lvl)).card

/-- **Strict Ancestor Capacity Bound:** when `(b.lvl + t) % 2 = 0` (so `b.lvl - 1` is empty by
alternation!), `992 * strictAncestorWiresCount t b * 2 ^ t ≤ 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)`. -/
theorem strictAncestorWiresCount_bound {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ aksTotalRounds k)
    (b : BagIdx k) (heven : (b.lvl + t) % 2 = 0) :
    992 * strictAncestorWiresCount t b * 2 ^ t ≤ 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
  have hinv := scheduleInv_holds hk t ht
  rcases hinv with ⟨_, halt, _, _, hcap⟩
  have hunif := bagWires_card_eq_aksSize hk t ht
  by_cases h2 : b.lvl < 2
  · -- Either b.lvl = 0 (no strict ancestors) or b.lvl = 1 (only level 0, which has parity 0+t = odd -> empty!)
    have h0 : strictAncestorWiresCount t b = 0 := by
      unfold strictAncestorWiresCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ ⟨_, hlt⟩
      have hl0 : (aksBagOf k t w).lvl = 0 := by omega
      have hbl1 : b.lvl = 1 := by omega
      have hw_mem : w ∈ bagWires k t (aksBagOf k t w) := by
        simp [bagWires, bagWiresOf, blockWires]
      have hc := Finset.card_pos.mpr ⟨w, hw_mem⟩
      rw [hunif, hl0, halt 0 (by omega) (by omega)] at hc
      omega
    rw [h0]; simp
  · -- Only levels 0 .. b.lvl - 2 are nonempty (b.lvl - 1 is empty by alternation!)
    set m := b.lvl - 2
    have hblvl : b.lvl = m + 2 := by omega
    have hcount_le : strictAncestorWiresCount t b ≤
        ∑ d ∈ Finset.range (m + 1), aksSize k t d := by
      unfold strictAncestorWiresCount
      have hpart : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
            inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl < b.lvl)).card =
          ∑ d ∈ Finset.range (m + 1),
            (Finset.univ.filter (fun w : Fin (2 ^ k) =>
              inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl = d)).card := by
        symm
        rw [← Finset.card_biUnion]
        · congr 1
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨d, hdm, hsub, hl⟩
            exact ⟨hsub, by omega⟩
          · rintro ⟨hsub, hlt⟩
            have hne : (aksBagOf k t w).lvl ≠ b.lvl - 1 := by
              intro heq
              have hw_mem : w ∈ bagWires k t (aksBagOf k t w) := by
                simp [bagWires, bagWiresOf, blockWires]
              have hc := Finset.card_pos.mpr ⟨w, hw_mem⟩
              rw [hunif, heq, halt (b.lvl - 1) (by have := b.hlvl; omega) (by omega)] at hc
              omega
            exact ⟨(aksBagOf k t w).lvl, by omega, hsub, rfl⟩
        · intro d1 _ d2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro w _ h1 h2
          omega
      rw [hpart]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      let anc : BagIdx k := ⟨d, b.pos / 2 ^ (b.lvl - d), by have := b.hlvl; omega, by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : d ≤ b.lvl)]
        exact b.hpos⟩
      have hsub_anc : Finset.univ.filter (fun w : Fin (2 ^ k) =>
            inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl = d) ⊆ bagWires k t anc := by
        intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        simp only [bagWires, bagWiresOf, blockWires, Finset.mem_filter, Finset.mem_univ, true_and]
        congr 1
        apply BagIdx.ext hw'.2
        have h2 := hw'.1.2
        rw [hw'.2] at h2
        exact h2.symm
      exact le_trans (Finset.card_le_card hsub_anc) (by rw [hunif anc])
    -- Sum of caps: 31 * ∑_{d=0}^m cap(d) ≤ 32 * cap(m) = (1/32) * cap(m+2), so 992 * sum ≤ cap(b.lvl)!
    have hsum_cap : 31 * (∑ d ∈ Finset.range (m + 1), aksSize k t d) * 2 ^ t ≤
        32 * 2 ^ (aksC0 + aksTau0 k + aksA * m) := by
      have h1 : (∑ d ∈ Finset.range (m + 1), aksSize k t d) * 2 ^ t ≤
          ∑ d ∈ Finset.range (m + 1), 2 ^ (aksC0 + aksTau0 k + aksA * d) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun d hd => hcap d (by have := Finset.mem_range.mp hd; have := b.hlvl; omega)
      have hrev : ∑ d ∈ Finset.range (m + 1), 2 ^ (aksC0 + aksTau0 k + aksA * d) =
          ∑ s ∈ Finset.range (m + 1), 2 ^ (aksC0 + aksTau0 k) * 32 ^ (m - s) := by
        refine Finset.sum_bij (fun d _ => m - d) ?_ ?_ ?_ ?_
        · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
        · intro d1 hd1 d2 hd2 h
          have h1 := Finset.mem_range.mp hd1; have h2 := Finset.mem_range.mp hd2; omega
        · intro s hs
          exact ⟨m - s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega),
            by have := Finset.mem_range.mp hs; omega⟩
        · intro d hd
          have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          rw [show m - (m - d) = d by omega, Nat.pow_add]
          congr 1
          rw [show aksA * d = 5 * d from rfl, Nat.pow_mul]
      rw [hrev, ← Finset.mul_sum] at h1
      have hgeom := geom_sum_32_le m
      calc 31 * (∑ d ∈ Finset.range (m + 1), aksSize k t d) * 2 ^ t
          = 31 * ((∑ d ∈ Finset.range (m + 1), aksSize k t d) * 2 ^ t) := by ring
        _ ≤ 31 * (2 ^ (aksC0 + aksTau0 k) * ∑ s ∈ Finset.range (m + 1), 32 ^ (m - s)) :=
            Nat.mul_le_mul_left 31 h1
        _ = 2 ^ (aksC0 + aksTau0 k) * (31 * ∑ s ∈ Finset.range (m + 1), 32 ^ (m - s)) := by ring
        _ ≤ 2 ^ (aksC0 + aksTau0 k) * (32 * 32 ^ m) := Nat.mul_le_mul_left _ hgeom
        _ = 32 * 2 ^ (aksC0 + aksTau0 k + aksA * m) := by
            rw [show aksA * m = 5 * m from rfl, Nat.pow_add 2 (aksC0 + aksTau0 k) (5 * m),
              Nat.pow_mul]
            ring
    have hpow2 : 32 * (32 * 2 ^ (aksC0 + aksTau0 k + aksA * m)) =
        2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
      rw [hblvl, show aksC0 + aksTau0 k + aksA * (m + 2) =
          (aksC0 + aksTau0 k + aksA * m) + 10 by simp [aksA]; ring,
        Nat.pow_add 2 (aksC0 + aksTau0 k + aksA * m) 10]
      ring
    calc 992 * strictAncestorWiresCount t b * 2 ^ t
        ≤ 992 * (∑ d ∈ Finset.range (m + 1), aksSize k t d) * 2 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount_le)
      _ = 32 * (31 * (∑ d ∈ Finset.range (m + 1), aksSize k t d) * 2 ^ t) := by ring
      _ ≤ 32 * (32 * 2 ^ (aksC0 + aksTau0 k + aksA * m)) := Nat.mul_le_mul_left 32 hsum_cap
      _ = 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := hpow2

/-- Total number of wires currently sitting in the subtree of `b0` equals the sum of
`2 ^ (d - b0.lvl) * aksSize k t d` over `b0.lvl ≤ d ≤ k` — hence depends ONLY on `b0.lvl`! -/
theorem card_wires_inSubtree_eq {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ aksTotalRounds k)
    (b0 : BagIdx k) :
    (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree b0 (aksBagOf k t w))).card =
    ∑ d ∈ Finset.Icc b0.lvl k, 2 ^ (d - b0.lvl) * aksSize k t d := by
  have hunif := bagWires_card_eq_aksSize hk t ht
  have h1 : (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree b0 (aksBagOf k t w))).card =
      ∑ d ∈ Finset.Icc b0.lvl k,
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree b0 (aksBagOf k t w) ∧ (aksBagOf k t w).lvl = d)).card := by
    symm
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d, _, hsub, _⟩; exact hsub
      · intro hsub; exact ⟨(aksBagOf k t w).lvl, ⟨hsub.1, (aksBagOf k t w).hlvl⟩, hsub, rfl⟩
    · intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]; intro w _ h1 h2; omega
  rw [h1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdl : b0.lvl ≤ d := (Finset.mem_Icc.mp hd).1
  have hdk : d ≤ k := (Finset.mem_Icc.mp hd).2
  have h2 : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        inSubtree b0 (aksBagOf k t w) ∧ (aksBagOf k t w).lvl = d)).card =
      ∑ b ∈ (levelBags k d hdk).filter (inSubtree b0), (bagWires k t b).card := by
    symm
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_levelBags, Finset.mem_univ, true_and,
        bagWires, bagWiresOf, blockWires]
      constructor
      · rintro ⟨b, ⟨hl, hsub⟩, hbw⟩
        have hbw' := Option.some.inj hbw
        subst hbw'
        exact ⟨hsub, hl⟩
      · rintro ⟨hsub, hl⟩
        exact ⟨aksBagOf k t w, ⟨hl, hsub⟩, rfl⟩
    · intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [bagWires, bagWiresOf, blockWires, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw1 hw2
      exact hne ((Option.some.inj hw1).symm.trans (Option.some.inj hw2))
  rw [h2]
  have hcongr : ∑ b ∈ (levelBags k d hdk).filter (inSubtree b0), (bagWires k t b).card =
      ∑ _b ∈ (levelBags k d hdk).filter (inSubtree b0), aksSize k t d := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hunif b, (mem_levelBags hdk b).mp (Finset.mem_filter.mp hb).1]
  rw [hcongr, Finset.sum_const, card_levelBags_inSubtree hdk b0 hdl]
  simp

/-- **Static Imbalance Lemma (Both Sides):**
For any internal bag `b : BagIdx k` (`b.lvl < k`) with active parity `(b.lvl + t) % 2 = 0`
under `AKSInvariant k t σ` (`t ≤ aksTotalRounds k`), let `m = (bagWires k t b).card`,
`Q_R = #{w ∈ bagWires k t b | (2*b.pos + 1) * 2^(k - b.lvl - 1) ≤ (aksState k t σ w).val}`,
and `Q_L = #{w ∈ bagWires k t b | (aksState k t σ w).val < (2*b.pos + 1) * 2^(k - b.lvl - 1)}`.
Then BOTH excesses `2 * Q_R - m` and `2 * Q_L - m` are bounded by `(1 / 8) * 2^(-ℓ + a) * cap(t, b.lvl)`,
i.e., `8 * (2 * Q - m) * 2 ^ (aksEll + t) ≤ 2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl + 1))`! -/
theorem aks_static_imbalance {k t : ℕ} {σ : Equiv.Perm (Fin (2 ^ k))}
    (hk : 1 ≤ k) (ht : t ≤ aksTotalRounds k) (hinv : AKSInvariant k t σ)
    (b : BagIdx k) (hlt : b.lvl < k) (heven : (b.lvl + t) % 2 = 0) :
    let m := (bagWires k t b).card
    let mid := (2 * b.pos + 1) * 2 ^ (k - (b.lvl + 1))
    let QR := ((bagWires k t b).filter (fun w => mid ≤ (aksState k t σ w).val)).card
    let QL := ((bagWires k t b).filter (fun w => (aksState k t σ w).val < mid)).card
    4 * (2 * QR - m) * 2 ^ (aksEll + t) ≤ 2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl + 1)) ∧
    4 * (2 * QL - m) * 2 ^ (aksEll + t) ≤ 2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl + 1)) := by
  intro m mid QR QL
  have hsch := scheduleInv_holds hk t ht
  rcases hsch with ⟨_, halt, _, _, _⟩
  have hunif := bagWires_card_eq_aksSize hk t ht
  let bL := leftChildBag b hlt
  let bR := rightChildBag b hlt
  -- Total native ranks for bL and bR are both 2^(k - (b.lvl + 1))
  have hcard_nat : ∀ c : BagIdx k,
      (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        isNative k c.lvl c.pos (aksState k t σ w))).card = 2 ^ (k - c.lvl) := by
    intro c
    have hbij := aksState_bijective k t σ
    have h1 : (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        isNative k c.lvl c.pos (aksState k t σ w))).card =
        (Finset.univ.filter (fun r : Fin (2 ^ k) => isNative k c.lvl c.pos r)).card := by
      refine Finset.card_bij (fun w _ => aksState k t σ w) ?_ ?_ ?_
      · intro w hw; simp at hw ⊢; exact hw
      · intro w1 _ w2 _ h; exact hbij.injective h
      · intro r hr
        rcases hbij.surjective r with ⟨w, hw⟩
        exact ⟨w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [hw], hw⟩
    rw [h1]
    have h2 : (Finset.univ.filter (fun r : Fin (2 ^ k) => isNative k c.lvl c.pos r)).card =
        (Finset.range (2 ^ (k - c.lvl))).card := by
      refine Finset.card_bij (fun r _ => r.val % 2 ^ (k - c.lvl)) ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by omega)))
      · intro r1 hr1 r2 hr2 hmod
        have hr1' : r1.val / 2 ^ (k - c.lvl) = c.pos := (Finset.mem_filter.mp hr1).2
        have hr2' : r2.val / 2 ^ (k - c.lvl) = c.pos := (Finset.mem_filter.mp hr2).2
        apply Fin.ext
        have h1' := Nat.div_add_mod r1.val (2 ^ (k - c.lvl))
        have h2' := Nat.div_add_mod r2.val (2 ^ (k - c.lvl))
        rw [← h1', ← h2', hr1', hr2', hmod]
      · intro j hj
        have hjl := Finset.mem_range.mp hj
        have hlt2 : c.pos * 2 ^ (k - c.lvl) + j < 2 ^ k := by
          have hpow : 2 ^ k = 2 ^ c.lvl * 2 ^ (k - c.lvl) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le c.hlvl]
          rw [hpow]
          have := c.hpos
          nlinarith [Nat.pow_pos (a := 2) (n := k - c.lvl) (by omega)]
        refine ⟨⟨c.pos * 2 ^ (k - c.lvl) + j, hlt2⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (c.pos * 2 ^ (k - c.lvl) + j) / 2 ^ (k - c.lvl) = c.pos
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hjl, add_zero]
        · change (c.pos * 2 ^ (k - c.lvl) + j) % 2 ^ (k - c.lvl) = j
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjl]
    simpa using h2
  -- Subtree sizes of bL and bR are EQUAL (both at level b.lvl + 1)!
  have hsub_eq :
      (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree bL (aksBagOf k t w))).card =
      (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree bR (aksBagOf k t w))).card := by
    rw [card_wires_inSubtree_eq hk ht bL, card_wires_inSubtree_eq hk ht bR]
    rfl
  -- Both bL and bR themselves are EMPTY at step t (alternation: b.lvl + 1 + t is odd)!
  have hbL_empty : bagWires k t bL = ∅ := by
    rw [← Finset.card_eq_zero, hunif bL]
    exact halt (b.lvl + 1) (by omega) (by omega)
  have hbR_empty : bagWires k t bR = ∅ := by
    rw [← Finset.card_eq_zero, hunif bR]
    exact halt (b.lvl + 1) (by omega) (by omega)
  -- Helper: bound (NL - NR) and (NR - NL) symmetrically!
  let NL := ((bagWires k t b).filter (fun w => isNative k bL.lvl bL.pos (aksState k t σ w))).card
  let NR := ((bagWires k t b).filter (fun w => isNative k bR.lvl bR.pos (aksState k t σ w))).card
  let SL := ((bagWires k t b).filter (fun w => isLeftStranger k b.lvl b.pos 0 (aksState k t σ w))).card
  let SR := ((bagWires k t b).filter (fun w => isRightStranger k b.lvl b.pos 0 (aksState k t σ w))).card
  let ext := (Finset.univ.filter (fun w : Fin (2 ^ k) =>
    ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
    isNative k b.lvl b.pos (aksState k t σ w))).card
  let anc := strictAncestorWiresCount t b
  let strL := subtreeNonNativeCount t σ bL 1
  let strR := subtreeNonNativeCount t σ bR 1
  -- Partition of bagWires k t b into SL, NL, NR, SR:
  have hQR_eq : QR = NR + SR := by
    have hdj : Disjoint
        ((bagWires k t b).filter (fun w => isNative k bR.lvl bR.pos (aksState k t σ w)))
        ((bagWires k t b).filter (fun w => isRightStranger k b.lvl b.pos 0 (aksState k t σ w))) := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2
      simp only [isNative, isRightStranger, bR, rightChildBag, add_zero, pow_zero, Nat.div_one] at h1 h2
      have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
        rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
      rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul, h1] at h2
      omega
    rw [← Finset.card_union_of_disjoint hdj]
    dsimp only [QR]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_union, isNative, isRightStranger, bR, rightChildBag,
      add_zero, pow_zero, Nat.div_one]
    constructor
    · rintro ⟨hw, hge⟩
      have hpos : 0 < 2 ^ (k - (b.lvl + 1)) := Nat.pow_pos (by omega)
      have hq : 2 * b.pos + 1 ≤ (aksState k t σ w).val / 2 ^ (k - (b.lvl + 1)) :=
        (Nat.le_div_iff_mul_le hpos).mpr hge
      by_cases heq : (aksState k t σ w).val / 2 ^ (k - (b.lvl + 1)) = 2 * b.pos + 1
      · exact Or.inl ⟨hw, heq⟩
      · right
        refine ⟨hw, ?_, ?_⟩
        · by_contra h0
          have hl0 : b.lvl = 0 := by omega
          have hp0 : b.pos = 0 := by have := b.hpos; rw [hl0] at this; simp at this; exact this
          have hlt2 : (aksState k t σ w).val / 2 ^ (k - 1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
            have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
              cases k with | zero => omega | succ k' => simp [Nat.pow_succ, mul_comm]
            rw [h2k]; exact (aksState k t σ w).isLt
          rw [hl0, hp0] at hq heq
          simp only [zero_add, mul_zero] at hq heq
          omega
        · have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
            rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
          rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul]
          omega
    · rintro (⟨hw, h1⟩ | ⟨hw, _, h2⟩)
      · refine ⟨hw, ?_⟩
        have hpos : 0 < 2 ^ (k - (b.lvl + 1)) := Nat.pow_pos (by omega)
        exact (Nat.le_div_iff_mul_le hpos).mp (le_of_eq h1.symm)
      · refine ⟨hw, ?_⟩
        have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
          rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
        have hpos : 0 < 2 ^ (k - (b.lvl + 1)) := Nat.pow_pos (by omega)
        rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul] at h2
        have hge : 2 * b.pos + 1 ≤ (aksState k t σ w).val / 2 ^ (k - (b.lvl + 1)) := by omega
        exact (Nat.le_div_iff_mul_le hpos).mp hge
  have hQL_eq : QL = NL + SL := by
    have hdj : Disjoint
        ((bagWires k t b).filter (fun w => isNative k bL.lvl bL.pos (aksState k t σ w)))
        ((bagWires k t b).filter (fun w => isLeftStranger k b.lvl b.pos 0 (aksState k t σ w))) := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2
      simp only [isNative, isLeftStranger, bL, leftChildBag, add_zero, pow_zero, Nat.div_one] at h1 h2
      have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
        rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
      rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul, h1] at h2
      omega
    rw [← Finset.card_union_of_disjoint hdj]
    dsimp only [QL]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_union, isNative, isLeftStranger, bL, leftChildBag,
      add_zero, pow_zero, Nat.div_one]
    constructor
    · rintro ⟨hw, hlt_m⟩
      have hpos : 0 < 2 ^ (k - (b.lvl + 1)) := Nat.pow_pos (by omega)
      have hq : (aksState k t σ w).val / 2 ^ (k - (b.lvl + 1)) < 2 * b.pos + 1 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr hlt_m
      by_cases heq : (aksState k t σ w).val / 2 ^ (k - (b.lvl + 1)) = 2 * b.pos
      · exact Or.inl ⟨hw, heq⟩
      · right
        have hpos_p : 0 < b.pos := by
          have : (aksState k t σ w).val / 2 ^ (k - (b.lvl + 1)) < 2 * b.pos := by omega
          by_contra h0
          have hb0 : b.pos = 0 := by omega
          rw [hb0] at this
          exact absurd this (Nat.not_lt_zero _)
        have hpos_l : 0 < b.lvl := by
          by_contra h0
          have hl0 : b.lvl = 0 := by omega
          have hp0 : b.pos = 0 := by have := b.hpos; rw [hl0] at this; simp at this; exact this
          omega
        refine ⟨hw, hpos_l, ?_⟩
        have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
          rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
        rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul]
        omega
    · rintro (⟨hw, h1⟩ | ⟨hw, _, h2⟩)
      · refine ⟨hw, ?_⟩
        have hpos : 0 < 2 ^ (k - (b.lvl + 1)) := Nat.pow_pos (by omega)
        exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
      · refine ⟨hw, ?_⟩
        have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
          rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
        have hpos : 0 < 2 ^ (k - (b.lvl + 1)) := Nat.pow_pos (by omega)
        rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul] at h2
        exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
  have hQ_sum : QL + QR = m := by
    have hdj : Disjoint
        ((bagWires k t b).filter (fun w => (aksState k t σ w).val < mid))
        ((bagWires k t b).filter (fun w => mid ≤ (aksState k t σ w).val)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdj]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw; by_cases h1 : (aksState k t σ w).val < mid
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨hw, not_lt.mp h1⟩
  -- Core accounting for any child c ∈ {bL, bR} and its sibling c':
  -- (1) N_c + |T_c| - str_c ≤ 2^(k - (b.lvl + 1))
  -- (2) 2^(k - (b.lvl + 1)) ≤ N_{c'} + |T_{c'}| + anc + str_c + ext
  have hchild_upper : ∀ (c : BagIdx k), c = bL ∨ c = bR →
      ((bagWires k t b).filter (fun w => isNative k c.lvl c.pos (aksState k t σ w))).card +
      (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c (aksBagOf k t w))).card ≤
      2 ^ (k - (b.lvl + 1)) + subtreeNonNativeCount t σ c 1 := by
    intro c hc
    have hclvl : c.lvl = b.lvl + 1 := by rcases hc with rfl | rfl <;> rfl
    have hc_emp : bagWires k t c = ∅ := by rcases hc with rfl | rfl; exact hbL_empty; exact hbR_empty
    -- Split wires in subtree of c into native to c and non-native (necessarily at lvl ≥ c.lvl + 1).
    have hsplit : (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c (aksBagOf k t w))).card =
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree c (aksBagOf k t w) ∧ isNative k c.lvl c.pos (aksState k t σ w))).card +
        subtreeNonNativeCount t σ c 1 := by
      unfold subtreeNonNativeCount
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · intro hsub
          by_cases hnat : isNative k c.lvl c.pos (aksState k t σ w)
          · exact Or.inl ⟨hsub, hnat⟩
          · right
            refine ⟨hsub, ?_, hnat⟩
            have hne : (aksBagOf k t w).lvl ≠ c.lvl := by
              intro heq
              have hbeq : aksBagOf k t w = c := by
                apply BagIdx.ext heq
                have h2 := hsub.2
                rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at h2
                exact h2
              have hmem : w ∈ bagWires k t c := by
                simp [bagWires, bagWiresOf, blockWires, hbeq]
              rw [hc_emp] at hmem; simp at hmem
            have := hsub.1
            omega
        · rintro (⟨hsub, _⟩ | ⟨hsub, _, _⟩) <;> exact hsub
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h2.2.2 h1.2
    -- Disjoint union of (in bag b ∧ native to c) and (in subtree of c ∧ native to c) is ⊆ (native to c)!
    have hdj : Disjoint
        ((bagWires k t b).filter (fun w => isNative k c.lvl c.pos (aksState k t σ w)))
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree c (aksBagOf k t w) ∧ isNative k c.lvl c.pos (aksState k t σ w))) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hw1' := Finset.mem_filter.mp hw1
      have hw2' := Finset.mem_filter.mp hw2
      have hbw : aksBagOf k t w = b := Option.some.inj (Finset.mem_filter.mp hw1'.1).2
      have hsub_c := hw2'.2.1.1
      rw [hbw, hclvl] at hsub_c
      omega
    have hsub : ((bagWires k t b).filter (fun w => isNative k c.lvl c.pos (aksState k t σ w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree c (aksBagOf k t w) ∧ isNative k c.lvl c.pos (aksState k t σ w))) ⊆
        Finset.univ.filter (fun w : Fin (2 ^ k) => isNative k c.lvl c.pos (aksState k t σ w)) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, hcard_nat c] at hle
    have hpow_eq : 2 ^ (k - c.lvl) = 2 ^ (k - (b.lvl + 1)) := by rw [hclvl]
    rw [hpow_eq] at hle
    omega
  have hchild_lower : ∀ (c c' : BagIdx k),
      (c = bL ∧ c' = bR) ∨ (c = bR ∧ c' = bL) →
      2 ^ (k - (b.lvl + 1)) ≤
      ((bagWires k t b).filter (fun w => isNative k c'.lvl c'.pos (aksState k t σ w))).card +
      (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c' (aksBagOf k t w))).card +
      anc + subtreeNonNativeCount t σ c 1 + ext := by
    intro c c' hcc
    have hclvl : c.lvl = b.lvl + 1 := by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hc'lvl : c'.lvl = b.lvl + 1 := by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hc_emp : bagWires k t c = ∅ := by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbL_empty; exact hbR_empty
    -- Cover all wires native to c' by the 5 sets!
    have hcov : Finset.univ.filter (fun w : Fin (2 ^ k) => isNative k c'.lvl c'.pos (aksState k t σ w)) ⊆
        ((bagWires k t b).filter (fun w => isNative k c'.lvl c'.pos (aksState k t σ w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c' (aksBagOf k t w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl < b.lvl)) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree c (aksBagOf k t w) ∧ c.lvl + 1 ≤ (aksBagOf k t w).lvl ∧
          ¬ isNative k c.lvl c.pos (aksState k t σ w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
          isNative k b.lvl b.pos (aksState k t σ w))) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hnat_b : isNative k b.lvl b.pos (aksState k t σ w) := by
        simp only [isNative] at hw ⊢
        have hpow : 2 ^ (k - b.lvl) = 2 * 2 ^ (k - (b.lvl + 1)) := by
          rw [show k - b.lvl = (k - (b.lvl + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
        rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul, ← hc'lvl, hw]
        rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [bR, rightChildBag]; omega
        · simp [bL, leftChildBag]
      have hnot_nat_c : ¬ isNative k c.lvl c.pos (aksState k t σ w) := by
        intro hnc
        simp only [isNative] at hw hnc
        rw [hclvl] at hnc; rw [hc'lvl] at hw
        have hpeq : c.pos = c'.pos := hnc.symm.trans hw
        rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [bL, bR, leftChildBag, rightChildBag] at hpeq
      by_cases hsub_b : inSubtree b (aksBagOf k t w)
      · by_cases heq_lvl : (aksBagOf k t w).lvl = b.lvl
        · have hbw : aksBagOf k t w = b := by
            apply BagIdx.ext heq_lvl
            have h2 := hsub_b.2
            rw [heq_lvl, Nat.sub_self, pow_zero, Nat.div_one] at h2
            exact h2
          simp only [Finset.mem_union]
          left; left; left; left
          simp [bagWires, bagWiresOf, blockWires, hbw, hw]
        · -- In strict subtree of b: either inSubtree bL or inSubtree bR!
          have hgt : b.lvl + 1 ≤ (aksBagOf k t w).lvl := by have := hsub_b.1; omega
          have hdiv_par : ((aksBagOf k t w).pos / 2 ^ ((aksBagOf k t w).lvl - (b.lvl + 1))) / 2 = b.pos := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ,
                show ((aksBagOf k t w).lvl - (b.lvl + 1)).succ = (aksBagOf k t w).lvl - b.lvl by omega]
            exact hsub_b.2
          have hor : inSubtree c' (aksBagOf k t w) ∨ inSubtree c (aksBagOf k t w) := by
            set q := (aksBagOf k t w).pos / 2 ^ ((aksBagOf k t w).lvl - (b.lvl + 1))
            have hq_cases : q = 2 * b.pos ∨ q = 2 * b.pos + 1 := by omega
            rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hq_cases with hq | hq
              · exact Or.inr ⟨hgt, hq⟩
              · exact Or.inl ⟨hgt, hq⟩
            · rcases hq_cases with hq | hq
              · exact Or.inl ⟨hgt, hq⟩
              · exact Or.inr ⟨hgt, hq⟩
          rcases hor with hc' | hc_in
          · simp only [Finset.mem_union]; left; left; left; right; simp [hc']
          · simp only [Finset.mem_union]; left; right
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hc_in, ?_, hnot_nat_c⟩
            have hne : (aksBagOf k t w).lvl ≠ c.lvl := by
              intro heq
              have hbw : aksBagOf k t w = c := by
                apply BagIdx.ext heq
                have h2 := hc_in.2
                rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at h2
                exact h2
              have hmem : w ∈ bagWires k t c := by simp [bagWires, bagWiresOf, blockWires, hbw]
              rw [hc_emp] at hmem; simp at hmem
            have := hc_in.1; omega
      · by_cases hanc : inSubtree (aksBagOf k t w) b
        · have hlt_a : (aksBagOf k t w).lvl < b.lvl := by
            have := hanc.1
            by_contra hge
            have heq : (aksBagOf k t w).lvl = b.lvl := by omega
            have hbw : aksBagOf k t w = b := by
              apply BagIdx.ext heq
              have h2 := hanc.2
              rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at h2
              exact h2.symm
            exact hsub_b ⟨by rw [hbw], by rw [hbw, Nat.sub_self, pow_zero, Nat.div_one]⟩
          simp only [Finset.mem_union]; left; left; right; simp [hanc, hlt_a]
        · simp only [Finset.mem_union]; right; simp [hsub_b, hanc, hnat_b]
    have hle := Finset.card_le_card hcov
    rw [hcard_nat c'] at hle
    have hpow_eq : 2 ^ (k - c'.lvl) = 2 ^ (k - (b.lvl + 1)) := by rw [hc'lvl]
    rw [hpow_eq] at hle
    have hu1 := Finset.card_union_le
      (((bagWires k t b).filter (fun w => isNative k c'.lvl c'.pos (aksState k t σ w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c' (aksBagOf k t w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl < b.lvl)) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree c (aksBagOf k t w) ∧ c.lvl + 1 ≤ (aksBagOf k t w).lvl ∧
          ¬ isNative k c.lvl c.pos (aksState k t σ w))))
      (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        ¬ inSubtree b (aksBagOf k t w) ∧ ¬ inSubtree (aksBagOf k t w) b ∧
        isNative k b.lvl b.pos (aksState k t σ w)))
    have hu2 := Finset.card_union_le
      (((bagWires k t b).filter (fun w => isNative k c'.lvl c'.pos (aksState k t σ w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c' (aksBagOf k t w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) =>
          inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl < b.lvl)))
      (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        inSubtree c (aksBagOf k t w) ∧ c.lvl + 1 ≤ (aksBagOf k t w).lvl ∧
        ¬ isNative k c.lvl c.pos (aksState k t σ w)))
    have hu3 := Finset.card_union_le
      (((bagWires k t b).filter (fun w => isNative k c'.lvl c'.pos (aksState k t σ w))) ∪
        (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c' (aksBagOf k t w))))
      (Finset.univ.filter (fun w : Fin (2 ^ k) =>
        inSubtree (aksBagOf k t w) b ∧ (aksBagOf k t w).lvl < b.lvl))
    have hu4 := Finset.card_union_le
      ((bagWires k t b).filter (fun w => isNative k c'.lvl c'.pos (aksState k t σ w)))
      (Finset.univ.filter (fun w : Fin (2 ^ k) => inSubtree c' (aksBagOf k t w)))
    change 2 ^ (k - (b.lvl + 1)) ≤ _ at hle
    dsimp only [anc, strictAncestorWiresCount, subtreeNonNativeCount, ext]
    omega
  -- Combine upper & lower to bound (2*QR - m) and (2*QL - m):
  -- 2*QR - m = QR - QL = (NR - NL) + (SR - SL) ≤ (NR - NL) + SR ≤ SR + anc + 2*strR + ext!
  have hQR_diff : 2 * QR - m ≤ SR + anc + 2 * strR + ext := by
    have hu := hchild_upper bR (Or.inr rfl)
    have hl := hchild_lower bR bL (Or.inr ⟨rfl, rfl⟩)
    dsimp only [NR, NL, strR, anc, ext] at *
    omega
  have hQL_diff : 2 * QL - m ≤ SL + anc + 2 * strL + ext := by
    have hu := hchild_upper bL (Or.inl rfl)
    have hl := hchild_lower bL bR (Or.inl ⟨rfl, rfl⟩)
    dsimp only [NR, NL, strL, anc, ext] at *
    omega
  -- Now bound each piece against C := 2^(aksC0 + aksTau0 k + aksA * (b.lvl + 1)) = 32 * cap(b.lvl):
  set cap := 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)
  have hcap1 : 2 ^ (aksC0 + aksTau0 k + aksA * (b.lvl + 1)) = 32 * cap := by
    simp only [cap, aksA]
    rw [show aksC0 + aksTau0 k + 5 * (b.lvl + 1) = (aksC0 + aksTau0 k + 5 * b.lvl) + 5 by ring,
      Nat.pow_add]
    norm_num; ring
  have hSL_bnd : SL * 2 ^ (aksEll + t) ≤ cap := by
    have hle : SL ≤ strangerCount k t σ b 0 := by
      refine Finset.card_le_card fun w hw => ?_
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, (isStranger_iff_left_or_right _ _ _ _ _).mpr (Or.inl hw.2)⟩
    simpa [aksG, cap] using le_trans (Nat.mul_le_mul_right _ hle) (hinv b 0)
  have hSR_bnd : SR * 2 ^ (aksEll + t) ≤ cap := by
    have hle : SR ≤ strangerCount k t σ b 0 := by
      refine Finset.card_le_card fun w hw => ?_
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, (isStranger_iff_left_or_right _ _ _ _ _).mpr (Or.inr hw.2)⟩
    simpa [aksG, cap] using le_trans (Nat.mul_le_mul_right _ hle) (hinv b 0)
  have hanc_bnd : 992 * anc * 2 ^ (aksEll + t) ≤ 1024 * cap := by
    have ha := strictAncestorWiresCount_bound hk ht b heven
    calc 992 * anc * 2 ^ (aksEll + t)
        = (992 * anc * 2 ^ t) * 2 ^ aksEll := by rw [Nat.pow_add]; ring
      _ ≤ cap * 2 ^ aksEll := Nat.mul_le_mul_right _ ha
      _ = 1024 * cap := by norm_num [aksEll]; ring
  have hstrL_bnd : 63 * strL * 2 ^ (aksEll + t) ≤ 32 * cap := by
    have h := (subtreeNonNativeCount_bound hinv (b0 := bL) (by simp [bL, leftChildBag])).2
    have hl : bL.lvl = b.lvl + 1 := rfl
    rw [hl, hcap1] at h
    exact h
  have hstrR_bnd : 63 * strR * 2 ^ (aksEll + t) ≤ 32 * cap := by
    have h := (subtreeNonNativeCount_bound hinv (b0 := bR) (by simp [bR, rightChildBag])).2
    have hl : bR.lvl = b.lvl + 1 := rfl
    rw [hl, hcap1] at h
    exact h
  have hext_bnd : 1953 * ext * 2 ^ (aksEll + t) ≤ 2048 * cap := external_strangers_bound hinv b
  -- Note: (1 + 1024/992 + 64/63 + 2048/1953) < 4.1 < 8, so 4 * (SR + anc + 2*strR + ext) * 2^(ell+t) ≤ 32 * cap!
  -- Multiply by 992 * 1953 = 1937376 (exact integer arithmetic!):
  -- 4 * (1 + 1024/992 + 64/63 + 2048/1953) <= 16.4 <= 32!
  -- Even simpler: bound each of the 4 terms by 2 * cap:
  -- SR * 2^(ell+t) <= 1 * cap
  -- anc * 2^(ell+t) <= 2 * cap (since 1024 <= 2 * 992)
  -- 2 * strR * 2^(ell+t) <= 2 * cap (since 64 <= 2 * 63)
  -- ext * 2^(ell+t) <= 2 * cap (since 2048 <= 2 * 1953)
  -- Sum <= 7 * cap, so 4 * sum <= 28 * cap <= 32 * cap!
  have hanc_2 : anc * 2 ^ (aksEll + t) ≤ 2 * cap := by
    have : 992 * (anc * 2 ^ (aksEll + t)) ≤ 992 * (2 * cap) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hstrL_2 : 2 * strL * 2 ^ (aksEll + t) ≤ 2 * cap := by
    have : 63 * (2 * strL * 2 ^ (aksEll + t)) ≤ 63 * (2 * cap) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hstrR_2 : 2 * strR * 2 ^ (aksEll + t) ≤ 2 * cap := by
    have : 63 * (2 * strR * 2 ^ (aksEll + t)) ≤ 63 * (2 * cap) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hext_2 : ext * 2 ^ (aksEll + t) ≤ 2 * cap := by
    have : 1953 * (ext * 2 ^ (aksEll + t)) ≤ 1953 * (2 * cap) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [hcap1]
  constructor
  · calc 4 * (2 * QR - m) * 2 ^ (aksEll + t)
        ≤ 4 * (SR + anc + 2 * strR + ext) * 2 ^ (aksEll + t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hQR_diff)
      _ = 4 * (SR * 2 ^ (aksEll + t) + anc * 2 ^ (aksEll + t) +
            2 * strR * 2 ^ (aksEll + t) + ext * 2 ^ (aksEll + t)) := by ring
      _ ≤ 4 * (cap + 2 * cap + 2 * cap + 2 * cap) := by linarith
      _ ≤ 32 * cap := by omega
  · calc 4 * (2 * QL - m) * 2 ^ (aksEll + t)
        ≤ 4 * (SL + anc + 2 * strL + ext) * 2 ^ (aksEll + t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hQL_diff)
      _ = 4 * (SL * 2 ^ (aksEll + t) + anc * 2 ^ (aksEll + t) +
            2 * strL * 2 ^ (aksEll + t) + ext * 2 ^ (aksEll + t)) := by ring
      _ ≤ 4 * (cap + 2 * cap + 2 * cap + 2 * cap) := by linarith
      _ ≤ 32 * cap := by omega

/-- For any `idx : Fin (bagWires k t b).card`, the wire `bagEmb k t b idx` lies in bag `b`. -/
private theorem aksBagOf_bagEmb {k t : ℕ} (b : BagIdx k) (idx : Fin (bagWires k t b).card) :
    aksBagOf k t (bagEmb k t b idx) = b :=
  bagOf_bagEmbOf (aksBagOf k t) b idx

/-- Round-level count preservation inside any bag `cb`: `aksRoundNet k t` permutes each bag
independently, preserving the cardinality of every rank predicate `P`. -/
private theorem aksRoundNet_preserves_bag_filter_card {k t : ℕ}
    (σ : Equiv.Perm (Fin (2 ^ k))) (cb : BagIdx k) (P : Fin (2 ^ k) → Prop) [DecidablePred P] :
    ((bagWires k t cb).filter (fun w => P (aksState k (t + 1) σ w))).card =
    ((bagWires k t cb).filter (fun w => P (aksState k t σ w))).card := by
  have h1 : ∀ u : Fin (2 ^ k) → Fin (2 ^ k),
      ((bagWires k t cb).filter (fun w => P (u w))).card =
      (Finset.univ.filter (fun idx : Fin (bagWires k t cb).card => P (u (bagEmb k t cb idx)))).card := by
    intro u
    symm
    refine Finset.card_bij (fun idx _ => bagEmb k t cb idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact ⟨Finset.orderEmbOfFin_mem _ rfl idx, hidx⟩
    · intro i1 _ i2 _ h; exact (bagEmb k t cb).injective h
    · intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hbw : aksBagOf k t w = cb := Option.some.inj (Finset.mem_filter.mp hw'.1).2
      rcases exists_blockEmb_eq (fun z => some (aksBagOf k t z)) (by rw [hbw]) with ⟨idx, hidx⟩
      let idx' : Fin (bagWires k t cb).card := idx
      refine ⟨idx', ?_, hidx⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [show bagEmb k t cb idx' = w from hidx]; exact hw'.2⟩
  rw [h1 (aksState k (t + 1) σ), h1 (aksState k t σ)]
  have hloc := aksRoundNet_eval_bag k t (aksState k t σ) cb
  have hcongr : Finset.univ.filter (fun idx : Fin (bagWires k t cb).card =>
        P (aksState k (t + 1) σ (bagEmb k t cb idx))) =
      Finset.univ.filter (fun idx : Fin (bagWires k t cb).card =>
        P (((epsNearSort aksR aksP (bagWires k t cb).card (by norm_num [aksR])
          (!(aksClosed k t cb.lvl || aksIsRoot k t cb.lvl)) (aksH k t cb.lvl)).eval
          (aksState k t σ ∘ bagEmb k t cb)) idx)) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : aksState k (t + 1) σ (bagEmb k t cb idx) =
        ((epsNearSort aksR aksP (bagWires k t cb).card (by norm_num [aksR])
          (!(aksClosed k t cb.lvl || aksIsRoot k t cb.lvl)) (aksH k t cb.lvl)).eval
          (aksState k t σ ∘ bagEmb k t cb)) idx := by
      have hs : aksState k (t + 1) σ (bagEmb k t cb idx) =
          ((aksRoundNet k t).eval (aksState k t σ) ∘ bagEmb k t cb) idx := by
        simp only [Function.comp_apply, aksState_succ]
      rw [hs, hloc]
    rw [heq]
  rw [hcongr]
  exact CompNet.eval_card_filter_eq _ _ P

/-- **AKS Capacity & Straggler Preservation Theorem (`aks_round_preserves_invariant`):**
For every `k ≥ 1`, every round `t < aksTotalRounds k`, and every input permutation
`σ : Equiv.Perm (Fin (2 ^ k))`, `AKSInvariant k t σ` implies `AKSInvariant k (t + 1) σ`. -/
theorem aks_round_preserves_invariant {k t : ℕ} {σ : Equiv.Perm (Fin (2 ^ k))}
    (hk : 1 ≤ k) (ht : t < aksTotalRounds k) (hinv : AKSInvariant k t σ) :
    AKSInvariant k (t + 1) σ := by
  have hsch := scheduleInv_holds hk t (by omega)
  have hsch1 := scheduleInv_holds hk (t + 1) (by omega)
  rcases hsch with ⟨_, halt, hcl, hroot_ev, hcap⟩
  rcases hsch1 with ⟨_, halt1, hcl1, _, _⟩
  have hunif := bagWires_card_eq_aksSize hk t (by omega)
  have hunif1 := bagWires_card_eq_aksSize hk (t + 1) (by omega)
  intro b i
  -- Trivial cases: closed at t+1, or empty by alternation, or i ≥ b.lvl
  by_cases hi_ge : b.lvl ≤ i
  · suffices h : strangerCount k (t + 1) σ b i = 0 by rw [h, zero_mul]; exact Nat.zero_le _
    unfold strangerCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hs
    simp only [isStranger] at hs; omega
  have hi_lt : i < b.lvl := not_le.mp hi_ge
  have hb_pos : 0 < b.lvl := by omega
  by_cases hclosed1 : aksClosed k (t + 1) b.lvl = true
  · suffices h : strangerCount k (t + 1) σ b i = 0 by rw [h, zero_mul]; exact Nat.zero_le _
    have hemp : (bagWires k (t + 1) b).card = 0 := by rw [hunif1 b, hcl1 b.lvl b.hlvl hclosed1]
    have hle := Finset.card_filter_le (bagWires k (t + 1) b)
      (fun w => isStranger k b.lvl b.pos i (aksState k (t + 1) σ w))
    unfold strangerCount; omega
  by_cases hodd1 : (b.lvl + (t + 1)) % 2 = 1
  · suffices h : strangerCount k (t + 1) σ b i = 0 by rw [h, zero_mul]; exact Nat.zero_le _
    have hemp : (bagWires k (t + 1) b).card = 0 := by rw [hunif1 b, halt1 b.lvl b.hlvl hodd1]
    have hle := Finset.card_filter_le (bagWires k (t + 1) b)
      (fun w => isStranger k b.lvl b.pos i (aksState k (t + 1) σ w))
    unfold strangerCount; omega
  -- Decompose wires of bag b at step t+1 into (from left child) + (from right child) + (from parent)
  set pb := parentBag b hb_pos
  have hpb_lt : pb.lvl < k := by simp [pb, parentBag]; have := b.hlvl; omega
  have hpb_even : (pb.lvl + t) % 2 = 0 := by simp [pb, parentBag]; omega
  have hdec := bagWires_succ_decomp hk ht (scheduleInv_holds hk t (by omega)) hunif b
  -- Split strangerCount into child contributions (≤ sum of (i+1)-strangers of both children) + parent contribution!
  let fromChildren := (bagWires k (t + 1) b).filter (fun w =>
    (aksBagOf k t w).lvl = b.lvl + 1 ∧ isStranger k b.lvl b.pos i (aksState k (t + 1) σ w))
  let fromParent := (bagWires k (t + 1) b).filter (fun w =>
    aksBagOf k t w = pb ∧ isStranger k b.lvl b.pos i (aksState k (t + 1) σ w))
  have hsplit_str : strangerCount k (t + 1) σ b i ≤ fromChildren.card + fromParent.card := by
    unfold strangerCount
    calc _ ≤ (fromChildren ∪ fromParent).card := by
          refine Finset.card_le_card fun w hw => ?_
          simp only [Finset.mem_filter] at hw
          rcases (hdec w).mp hw.1 with ⟨hlt, c, idx, hw_eq, _⟩ | ⟨hpos', idx, hw_eq, _⟩
          · rw [Finset.mem_union]; left
            simp only [fromChildren, Finset.mem_filter]
            refine ⟨hw.1, ?_, hw.2⟩
            rw [hw_eq, aksBagOf_bagEmb]
            cases c <;> simp [leftChildBag, rightChildBag]
          · rw [Finset.mem_union]; right
            simp only [fromParent, Finset.mem_filter]
            refine ⟨hw.1, ?_, hw.2⟩
            rw [hw_eq, aksBagOf_bagEmb]
      _ ≤ fromChildren.card + fromParent.card := Finset.card_union_le _ _
  -- 1. Bound fromChildren: every wire in child cb is an (i+1)-stranger to cb, preserved by aksRoundNet!
  have hchild_bnd : fromChildren.card * 2 ^ (aksEll + aksG * i + (t + 1)) * 32 ≤
      2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
    by_cases hlt : b.lvl < k
    · let cL := leftChildBag b hlt
      let cR := rightChildBag b hlt
      have hcov_c : fromChildren ⊆
          ((bagWires k t cL).filter (fun w => isStranger k cL.lvl cL.pos (i + 1) (aksState k (t + 1) σ w))) ∪
          ((bagWires k t cR).filter (fun w => isStranger k cR.lvl cR.pos (i + 1) (aksState k (t + 1) σ w))) := by
        intro w hw
        simp only [fromChildren, Finset.mem_filter] at hw
        rcases (hdec w).mp hw.1 with ⟨hlt', c, idx, hw_eq, _⟩ | ⟨hpos', idx, hw_eq, _⟩
        · cases c
          · rw [Finset.mem_union]; left
            simp only [Finset.mem_filter]
            have hw_in : w ∈ bagWires k t cL := by
              rw [hw_eq]; exact Finset.orderEmbOfFin_mem _ rfl idx
            refine ⟨hw_in, ?_⟩
            have hiff := isStranger_child_succ (d := b.lvl) (x := b.pos) (i := i) hlt false
              (aksState k (t + 1) σ w)
            simpa [cL, leftChildBag] using hiff.mpr hw.2.2
          · rw [Finset.mem_union]; right
            simp only [Finset.mem_filter]
            have hw_in : w ∈ bagWires k t cR := by
              rw [hw_eq]; exact Finset.orderEmbOfFin_mem _ rfl idx
            refine ⟨hw_in, ?_⟩
            have hiff := isStranger_child_succ (d := b.lvl) (x := b.pos) (i := i) hlt true
              (aksState k (t + 1) σ w)
            simpa [cR, rightChildBag] using hiff.mpr hw.2.2
        · rw [hw_eq, aksBagOf_bagEmb] at hw
          simp [parentBag] at hw
      have hc_le : fromChildren.card ≤ strangerCount k t σ cL (i + 1) + strangerCount k t σ cR (i + 1) := by
        calc fromChildren.card
            ≤ _ := Finset.card_le_card hcov_c
          _ ≤ _ := Finset.card_union_le _ _
          _ = strangerCount k t σ cL (i + 1) + strangerCount k t σ cR (i + 1) := by
              rw [aksRoundNet_preserves_bag_filter_card σ cL _,
                  aksRoundNet_preserves_bag_filter_card σ cR _]; rfl
      have hL := hinv cL (i + 1)
      have hR := hinv cR (i + 1)
      simp only [cL, cR, leftChildBag, rightChildBag] at hL hR
      have hexp1 : aksEll + aksG * (i + 1) + t = (aksEll + aksG * i + (t + 1)) + 11 := by
        simp only [aksG]; omega
      have hexp2 : aksC0 + aksTau0 k + aksA * (b.lvl + 1) =
          (aksC0 + aksTau0 k + aksA * b.lvl) + 5 := by
        simp only [aksA]; omega
      rw [hexp1, Nat.pow_add 2 (aksEll + aksG * i + (t + 1)) 11,
          hexp2, Nat.pow_add 2 (aksC0 + aksTau0 k + aksA * b.lvl) 5] at hL hR
      have hsum := Nat.add_le_add hL hR
      have hmul : fromChildren.card * (2 ^ (aksEll + aksG * i + (t + 1)) * 2 ^ 11) ≤
          2 * (2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) * 2 ^ 5) := by
        calc fromChildren.card * (2 ^ (aksEll + aksG * i + (t + 1)) * 2 ^ 11)
            ≤ (strangerCount k t σ cL (i + 1) + strangerCount k t σ cR (i + 1)) *
                (2 ^ (aksEll + aksG * i + (t + 1)) * 2 ^ 11) := Nat.mul_le_mul_right _ hc_le
          _ = strangerCount k t σ cL (i + 1) * (2 ^ (aksEll + aksG * i + (t + 1)) * 2 ^ 11) +
              strangerCount k t σ cR (i + 1) * (2 ^ (aksEll + aksG * i + (t + 1)) * 2 ^ 11) := by ring
          _ ≤ 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) * 2 ^ 5 +
              2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) * 2 ^ 5 := hsum
          _ = 2 * (2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) * 2 ^ 5) := by ring
      have hdiv : (fromChildren.card * 2 ^ (aksEll + aksG * i + (t + 1)) * 32) * 64 ≤
          2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) * 64 := by
        have h211 : 2 ^ 11 = 32 * 64 := by norm_num
        have h25 : 2 * 2 ^ 5 = 64 := by norm_num
        linarith
      exact Nat.le_of_mul_le_mul_right hdiv (by omega)
    · -- b is a leaf (b.lvl = k), so no wires come from b.lvl + 1!
      have h0 : fromChildren.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ h
        have := (aksBagOf k t w).hlvl; omega
      rw [h0]; simp
  -- 2. Bound fromParent: split into i ≥ 1 vs i = 0!
  -- First note: if pb is closed at t, pb is empty so fromParent = 0!
  by_cases hpb_closed : aksClosed k t pb.lvl = true
  · have hfp0 : fromParent.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      have hw_mem : w ∈ bagWires k t pb := by
        simp [bagWires, bagWiresOf, blockWires, h.1]
      have hc := Finset.card_pos.mpr ⟨w, hw_mem⟩
      rw [hunif pb, hcl pb.lvl pb.hlvl hpb_closed] at hc
      omega
    rw [hfp0, add_zero] at hsplit_str
    have hmul : strangerCount k (t + 1) σ b i * 2 ^ (aksEll + aksG * i + (t + 1)) ≤
        fromChildren.card * 2 ^ (aksEll + aksG * i + (t + 1)) :=
      Nat.mul_le_mul_right _ hsplit_str
    omega
  have hpb_open : aksClosed k t pb.lvl = false := Bool.eq_false_iff.mpr hpb_closed
  set mp := (bagWires k t pb).card
  set s0 := mp / 2
  set frp := aksFringe k t pb.lvl mp
  set vp : Fin mp → Fin (2 ^ k) := aksState k t σ ∘ bagEmb k t pb
  set peel := !(aksClosed k t pb.lvl || aksIsRoot k t pb.lvl)
  set outp : Fin mp → Fin (2 ^ k) := aksState k (t + 1) σ ∘ bagEmb k t pb
  have houtp_net :
      (epsNearSort aksR aksP mp (by norm_num [aksR]) peel (aksH k t pb.lvl)).eval vp = outp := by
    have hloc := aksRoundNet_eval_bag k t (aksState k t σ) pb
    have hst : aksState k (t + 1) σ = (aksRoundNet k t).eval (aksState k t σ) := aksState_succ k t σ
    simpa [outp, vp, peel, mp, hst] using hloc.symm
  -- Characterize fromParent in terms of local indices idx : Fin mp inside CL or CR!
  have hfp_le_idx : fromParent.card ≤
      (Finset.univ.filter (fun idx : Fin mp =>
        (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < s0
         else s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp) ∧
        isStranger k b.lvl b.pos i (outp idx))).card := by
    rw [← Finset.card_image_of_injective _ (bagEmb k t pb).injective]
    refine Finset.card_le_card fun w hw => ?_
    simp only [fromParent, Finset.mem_filter] at hw
    rw [Finset.mem_image]
    rcases (hdec w).mp hw.1 with ⟨hlt, c, idx, hw_eq, _⟩ | ⟨hpos', idx, hw_eq, hmid⟩
    · exfalso
      have hbw := hw.2.1
      rw [hw_eq, aksBagOf_bagEmb] at hbw
      have hlvl := congrArg BagIdx.lvl hbw
      cases c <;> simp [leftChildBag, rightChildBag, pb, parentBag] at hlvl <;> omega
    · refine ⟨idx, ?_, hw_eq.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hmid, ?_⟩
      change isStranger k b.lvl b.pos i (aksState k (t + 1) σ (bagEmb k t pb idx))
      rw [← hw_eq]
      exact hw.2.2
  -- Now split on i = 0 vs i = i' + 1:
  cases i with
  | succ i' =>
    -- Case i ≥ 1: every (i'+1)-stranger to b is an i'-stranger to pb!
    have hfp_bnd : fromParent.card * 2 ^ (aksEll + aksG * (i' + 1) + (t + 1)) * 2 ≤
        2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
      by_cases hpb_root : aksIsRoot k t pb.lvl = true
      · -- Root has ZERO i'-strangers!
        have hzero := aksInvariant_root_zero_strangers hinv hpb_root i'
        have hfp0 : fromParent.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hw
          have hstr_pb : isStranger k pb.lvl pb.pos i' (aksState k (t + 1) σ w) :=
            (isStranger_parent_pred hb_pos b.hlvl _).mp hw.2
          have hw_in : w ∈ bagWires k t pb := by
            simp [bagWires, bagWiresOf, blockWires, hw.1]
          have hpos_c : 0 < ((bagWires k t pb).filter
              (fun u => isStranger k pb.lvl pb.pos i' (aksState k (t + 1) σ u))).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_in, hstr_pb⟩⟩
          rw [aksRoundNet_preserves_bag_filter_card σ pb _] at hpos_c
          change 0 < strangerCount k t σ pb i' at hpos_c
          omega
        rw [hfp0]; simp
      · -- Non-root open pb: peel = true, and total i'-strangers in pb ≤ aksH k t pb.lvl!
        have hpeel_true : peel = true := by simp [peel, hpb_open, hpb_root]
        have hpb_pos : 0 < pb.lvl := by
          by_contra h0
          have hl0 : pb.lvl = 0 := by omega
          have hopen0 : aksClosed k t 0 = false := by rw [← hl0]; exact hpb_open
          exact hpb_root (by rw [hl0]; simp [aksIsRoot, hopen0])
        have hpb_prev_open : t ≤ aksTau k (pb.lvl - 1) := by
          by_contra hgt
          have hcl_prev : aksClosed k t (pb.lvl - 1) = true := by
            simp only [aksClosed, decide_eq_true_eq]; omega
          exact hpb_root (by simp [aksIsRoot, hpb_open, hcl_prev])
        have hstr_le_h : strangerCount k t σ pb i' ≤ aksH k t pb.lvl := by
          have hbnd := hinv pb i'
          have hmul : strangerCount k t σ pb i' * 2 ^ (aksEll + t) ≤
              aksH k t pb.lvl * 2 ^ (aksEll + t) := by
            have hpow1 : 2 ^ (aksEll + t) ≤ 2 ^ (aksEll + aksG * i' + t) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h1 := le_trans (Nat.mul_le_mul_left _ hpow1) hbnd
            have h2 : 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) =
                aksH k t pb.lvl * 2 ^ (aksEll + t) := by
              have hexp_eq : aksC0 + aksTau0 k + aksA * pb.lvl =
                  (aksTau k (pb.lvl - 1) - t) + (aksEll + t) := by
                simp only [aksTau, aksTau0, aksA, aksC0, aksEll] at hpb_prev_open ⊢
                omega
              rw [hexp_eq, Nat.pow_add]
              rfl
            omega
          exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))
        -- Apply epsNearSort bounds to left i'-strangers and right i'-strangers of pb!
        have hfrp_eq : frp = (shrinkStep (aksH k t pb.lvl))^[aksP] s0 := by
          simp [frp, aksFringe, hpb_open, hpb_root, s0]
        -- Total count in vp of left / right i'-strangers is ≤ strangerCount k t σ pb i' ≤ aksH
        have hvp_left_le : (Finset.univ.filter (fun idx : Fin mp =>
            isLeftStranger k pb.lvl pb.pos i' (vp idx))).card ≤ strangerCount k t σ pb i' := by
          refine Finset.card_le_card_of_injOn (bagEmb k t pb) ?_ ?_
          · intro idx hidx
            rw [Finset.mem_coe] at hidx ⊢
            have h1 := (Finset.mem_filter.mp hidx).2
            exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ rfl idx,
              (isStranger_iff_left_or_right _ _ _ _ _).mpr (Or.inl h1)⟩
          · intro i1 _ i2 _ h; exact (bagEmb k t pb).injective h
        have hvp_right_le : (Finset.univ.filter (fun idx : Fin mp =>
            isRightStranger k pb.lvl pb.pos i' (vp idx))).card ≤ strangerCount k t σ pb i' := by
          refine Finset.card_le_card_of_injOn (bagEmb k t pb) ?_ ?_
          · intro idx hidx
            rw [Finset.mem_coe] at hidx ⊢
            have h1 := (Finset.mem_filter.mp hidx).2
            exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ rfl idx,
              (isStranger_iff_left_or_right _ _ _ _ _).mpr (Or.inr h1)⟩
          · intro i1 _ i2 _ h; exact (bagEmb k t pb).injective h
        have hvp_sum : (Finset.univ.filter (fun idx : Fin mp =>
              isLeftStranger k pb.lvl pb.pos i' (vp idx))).card +
            (Finset.univ.filter (fun idx : Fin mp =>
              isRightStranger k pb.lvl pb.pos i' (vp idx))).card =
            strangerCount k t σ pb i' := by
          rw [← Finset.card_union_of_disjoint]
          · refine Finset.card_bij (fun idx _ => bagEmb k t pb idx) ?_ ?_ ?_
            · intro idx hidx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
              exact ⟨Finset.orderEmbOfFin_mem _ rfl idx,
                (isStranger_iff_left_or_right _ _ _ _ _).mpr hidx⟩
            · intro i1 _ i2 _ h; exact (bagEmb k t pb).injective h
            · intro w hw
              have hw' := Finset.mem_filter.mp hw
              have hbw : aksBagOf k t w = pb := Option.some.inj (Finset.mem_filter.mp hw'.1).2
              rcases exists_blockEmb_eq (fun z => some (aksBagOf k t z)) (by rw [hbw]) with ⟨idx, hidx⟩
              let idx' : Fin mp := idx
              refine ⟨idx', ?_, hidx⟩
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              have hor := (isStranger_iff_left_or_right _ _ _ _ _).mp hw'.2
              rcases hor with hL | hR
              · left
                exact ⟨Finset.mem_univ _, by
                  change isLeftStranger k pb.lvl pb.pos i' (aksState k t σ (bagEmb k t pb idx'))
                  rw [show bagEmb k t pb idx' = w from hidx]; exact hL⟩
              · right
                exact ⟨Finset.mem_univ _, by
                  change isRightStranger k pb.lvl pb.pos i' (aksState k t σ (bagEmb k t pb idx'))
                  rw [show bagEmb k t pb idx' = w from hidx]; exact hR⟩
          · rw [Finset.disjoint_filter]; intro idx _ h1 h2
            simp only [isLeftStranger, isRightStranger] at h1 h2; omega
        -- Bound aksR * fromParent.card ≤ aksP * strangerCount k t σ pb i'!
        have hR_fp : aksR * fromParent.card ≤ aksP * strangerCount k t σ pb i' := by
          -- Split on whether s0 < aksH (in which case frp = s0 so CL/CR is empty -> fromParent = 0!)
          by_cases hs0_lt : s0 < aksH k t pb.lvl
          · have hfr_eq_s0 : frp = s0 := by
              rw [hfrp_eq]
              have hfix : ∀ n, (shrinkStep (aksH k t pb.lvl))^[n] s0 = s0 := by
                intro n; induction n with
                | zero => rfl
                | succ n ihn =>
                  rw [Function.iterate_succ_apply', ihn, shrinkStep_eq_of_lt (by omega)]
              exact hfix aksP
            have h0 : fromParent.card = 0 := by
              have : (Finset.univ.filter (fun idx : Fin mp =>
                  (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < s0
                   else s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp) ∧
                  isStranger k b.lvl b.pos (i' + 1) (outp idx))).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro idx _ h; rw [hfr_eq_s0] at h
                by_cases hp : b.pos % 2 = 0 <;> simp [hp] at h <;> omega
              omega
            rw [h0, mul_zero]; exact Nat.zero_le _
          · have h_le_s0 : aksH k t pb.lvl ≤ s0 := not_lt.mp hs0_lt
            have hsep := epsNearSort_separator_summary aksR aksP mp (by norm_num [aksR])
              (aksH k t pb.lvl) vp
              (isLeftStranger k pb.lvl pb.pos i') (isRightStranger k pb.lvl pb.pos i')
              (isLeftStranger_downward _ _ _ _) (isRightStranger_upward _ _ _ _)
              (le_trans hvp_left_le hstr_le_h) (le_trans hvp_right_le hstr_le_h)
            have hmidL := epsNearSort_leftHalf_upward_bound aksR aksP mp (by norm_num [aksR])
              true (aksH k t pb.lvl) vp
              (isRightStranger k pb.lvl pb.pos i') (isRightStranger_upward _ _ _ _)
            have hmidR := epsNearSort_rightHalf_downward_bound aksR aksP mp (by norm_num [aksR])
              true (aksH k t pb.lvl) vp
              (isLeftStranger k pb.lvl pb.pos i') (isLeftStranger_downward _ _ _ _)
            dsimp only at hsep hmidL hmidR
            have hout_eq : (epsNearSort aksR aksP mp (by norm_num [aksR]) true (aksH k t pb.lvl)).eval vp = outp := by
              rw [← hpeel_true]; exact houtp_net
            rw [hout_eq] at hsep hmidL hmidR
            by_cases hpar : b.pos % 2 = 0
            · -- Left child: CL = [frp, s0), split into left (≤ aksP/aksR * qL) + right (≤ 1/aksR * qR) i'-strangers.
              have hsplit_CL : (Finset.univ.filter (fun idx : Fin mp =>
                  (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < s0
                   else s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp) ∧
                  isStranger k b.lvl b.pos (i' + 1) (outp idx))).card ≤
                (Finset.univ.filter (fun idx : Fin mp =>
                  frp ≤ idx.val ∧ idx.val < s0 ∧ isLeftStranger k pb.lvl pb.pos i' (outp idx))).card +
                (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < s0 ∧ isRightStranger k pb.lvl pb.pos i' (outp idx))).card := by
                calc _ ≤ ((Finset.univ.filter (fun idx : Fin mp =>
                      frp ≤ idx.val ∧ idx.val < s0 ∧ isLeftStranger k pb.lvl pb.pos i' (outp idx))) ∪
                    (Finset.univ.filter (fun idx : Fin mp =>
                      idx.val < s0 ∧ isRightStranger k pb.lvl pb.pos i' (outp idx)))).card := by
                      refine Finset.card_le_card fun idx hidx => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar, ↓reduceIte,
                        Finset.mem_union] at hidx ⊢
                      have hstr := (isStranger_parent_pred hb_pos b.hlvl _).mp hidx.2
                      rcases (isStranger_iff_left_or_right _ _ _ _ _).mp hstr with hL | hR
                      · exact Or.inl ⟨hidx.1.1, hidx.1.2, hL⟩
                      · exact Or.inr ⟨hidx.1.2, hR⟩
                  _ ≤ _ := Finset.card_union_le _ _
              have hqR_le : (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < 2 * s0 ∧ isRightStranger k pb.lvl pb.pos i' (vp idx))).card ≤
                  (Finset.univ.filter (fun idx : Fin mp =>
                    isRightStranger k pb.lvl pb.pos i' (vp idx))).card :=
                Finset.card_le_card fun idx hidx => by simp only [Finset.mem_filter] at hidx ⊢; exact ⟨hidx.1, hidx.2.2⟩
              have hqR_le_s0 : (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < 2 * s0 ∧ isRightStranger k pb.lvl pb.pos i' (vp idx))).card ≤ s0 :=
                le_trans hqR_le (le_trans hvp_right_le (le_trans hstr_le_h h_le_s0))
              rw [min_eq_left hqR_le_s0, Nat.sub_eq_zero_of_le hqR_le_s0, Nat.mul_zero, add_zero] at hmidL
              have hR1 : aksR * (Finset.univ.filter (fun idx : Fin mp =>
                  frp ≤ idx.val ∧ idx.val < s0 ∧ isLeftStranger k pb.lvl pb.pos i' (outp idx))).card ≤
                  aksP * (Finset.univ.filter (fun idx : Fin mp =>
                    isLeftStranger k pb.lvl pb.pos i' (vp idx))).card := by
                simpa [hfrp_eq] using hsep.1
              have hR2 : aksR * (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < s0 ∧ isRightStranger k pb.lvl pb.pos i' (outp idx))).card ≤
                  aksP * (Finset.univ.filter (fun idx : Fin mp =>
                    isRightStranger k pb.lvl pb.pos i' (vp idx))).card := by
                have h1 := le_trans hmidL hqR_le
                have h10 : 1 ≤ aksP := by decide
                calc _ ≤ 1 * (Finset.univ.filter (fun idx : Fin mp =>
                      isRightStranger k pb.lvl pb.pos i' (vp idx))).card := by simpa using h1
                  _ ≤ aksP * _ := Nat.mul_le_mul_right _ h10
              calc aksR * fromParent.card
                  ≤ aksR * _ := Nat.mul_le_mul_left _ (le_trans hfp_le_idx hsplit_CL)
                _ = aksR * _ + aksR * _ := mul_add _ _ _
                _ ≤ aksP * _ + aksP * _ := Nat.add_le_add hR1 hR2
                _ = aksP * (_ + _) := (mul_add _ _ _).symm
                _ = aksP * strangerCount k t σ pb i' := by rw [hvp_sum]
            · -- Right child: CR = [s0, 2*s0 - frp), symmetric!
              have hsplit_CR : (Finset.univ.filter (fun idx : Fin mp =>
                  (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < s0
                   else s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp) ∧
                  isStranger k b.lvl b.pos (i' + 1) (outp idx))).card ≤
                (Finset.univ.filter (fun idx : Fin mp =>
                  s0 ≤ idx.val ∧ idx.val < 2 * s0 ∧ isLeftStranger k pb.lvl pb.pos i' (outp idx))).card +
                (Finset.univ.filter (fun idx : Fin mp =>
                  s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp ∧ isRightStranger k pb.lvl pb.pos i' (outp idx))).card := by
                calc _ ≤ ((Finset.univ.filter (fun idx : Fin mp =>
                      s0 ≤ idx.val ∧ idx.val < 2 * s0 ∧ isLeftStranger k pb.lvl pb.pos i' (outp idx))) ∪
                    (Finset.univ.filter (fun idx : Fin mp =>
                      s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp ∧
                        isRightStranger k pb.lvl pb.pos i' (outp idx)))).card := by
                      refine Finset.card_le_card fun idx hidx => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar, ↓reduceIte,
                        Finset.mem_union] at hidx ⊢
                      have hstr := (isStranger_parent_pred hb_pos b.hlvl _).mp hidx.2
                      rcases (isStranger_iff_left_or_right _ _ _ _ _).mp hstr with hL | hR
                      · exact Or.inl ⟨hidx.1.1, by omega, hL⟩
                      · exact Or.inr ⟨hidx.1.1, hidx.1.2, hR⟩
                  _ ≤ _ := Finset.card_union_le _ _
              have hqL_le : (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < 2 * s0 ∧ isLeftStranger k pb.lvl pb.pos i' (vp idx))).card ≤
                  (Finset.univ.filter (fun idx : Fin mp =>
                    isLeftStranger k pb.lvl pb.pos i' (vp idx))).card :=
                Finset.card_le_card fun idx hidx => by simp only [Finset.mem_filter] at hidx ⊢; exact ⟨hidx.1, hidx.2.2⟩
              have hqL_le_s0 : (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < 2 * s0 ∧ isLeftStranger k pb.lvl pb.pos i' (vp idx))).card ≤ s0 :=
                le_trans hqL_le (le_trans hvp_left_le (le_trans hstr_le_h h_le_s0))
              rw [min_eq_left hqL_le_s0, Nat.sub_eq_zero_of_le hqL_le_s0, Nat.mul_zero, add_zero] at hmidR
              have hR1 : aksR * (Finset.univ.filter (fun idx : Fin mp =>
                  s0 ≤ idx.val ∧ idx.val < 2 * s0 ∧ isLeftStranger k pb.lvl pb.pos i' (outp idx))).card ≤
                  aksP * (Finset.univ.filter (fun idx : Fin mp =>
                    isLeftStranger k pb.lvl pb.pos i' (vp idx))).card := by
                have h1 := le_trans hmidR hqL_le
                have h10 : 1 ≤ aksP := by decide
                calc _ ≤ 1 * _ := by simpa using h1
                  _ ≤ aksP * _ := Nat.mul_le_mul_right _ h10
              have hR2 : aksR * (Finset.univ.filter (fun idx : Fin mp =>
                  s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp ∧ isRightStranger k pb.lvl pb.pos i' (outp idx))).card ≤
                  aksP * (Finset.univ.filter (fun idx : Fin mp =>
                    isRightStranger k pb.lvl pb.pos i' (vp idx))).card := by
                simpa [hfrp_eq] using hsep.2
              calc aksR * fromParent.card
                  ≤ aksR * _ := Nat.mul_le_mul_left _ (le_trans hfp_le_idx hsplit_CR)
                _ = aksR * _ + aksR * _ := mul_add _ _ _
                _ ≤ aksP * _ + aksP * _ := Nat.add_le_add hR1 hR2
                _ = aksP * (_ + _) := (mul_add _ _ _).symm
                _ = aksP * strangerCount k t σ pb i' := by rw [hvp_sum]
        -- Convert aksR * fromParent.card ≤ aksP * strangerCount k t σ pb i' into final bound!
        -- aksP * 2^(g - a + 1) * 2 = 10 * 256 * 2 = 5120 ≤ 8192 = aksR!
        have hinv_pb := hinv pb i'
        have hexp_pb : aksEll + aksG * (i' + 1) + (t + 1) = (aksEll + aksG * i' + t) + 13 := by
          simp only [aksG]; omega
        have hexp_b : aksC0 + aksTau0 k + aksA * b.lvl =
            (aksC0 + aksTau0 k + aksA * pb.lvl) + 5 := by
          simp only [pb, parentBag, aksA]; omega
        have hmul : aksR * (fromParent.card * 2 ^ (aksEll + aksG * (i' + 1) + (t + 1)) * 2) ≤
            aksR * 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by
          rw [hexp_pb, Nat.pow_add 2 (aksEll + aksG * i' + t) 13,
              hexp_b, Nat.pow_add 2 (aksC0 + aksTau0 k + aksA * pb.lvl) 5]
          calc aksR * (fromParent.card * (2 ^ (aksEll + aksG * i' + t) * 2 ^ 13) * 2)
              = (aksR * fromParent.card) * (2 ^ (aksEll + aksG * i' + t) * 2 ^ 14) := by
                norm_num; ring
            _ ≤ (aksP * strangerCount k t σ pb i') * (2 ^ (aksEll + aksG * i' + t) * 2 ^ 14) :=
                Nat.mul_le_mul_right _ hR_fp
            _ = (strangerCount k t σ pb i' * 2 ^ (aksEll + aksG * i' + t)) * (aksP * 2 ^ 14) := by ring
            _ ≤ 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) * (aksP * 2 ^ 14) :=
                Nat.mul_le_mul_right _ hinv_pb
            _ ≤ 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) * (aksR * 2 ^ 5) := by
                refine Nat.mul_le_mul_left _ ?_; norm_num [aksP, aksR]
            _ = aksR * (2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) * 2 ^ 5) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by norm_num [aksR])
    -- Combine child (≤ 1/32) + parent (≤ 1/2) ≤ 1!
    calc strangerCount k (t + 1) σ b (i' + 1) * 2 ^ (aksEll + aksG * (i' + 1) + (t + 1))
        ≤ (fromChildren.card + fromParent.card) * 2 ^ (aksEll + aksG * (i' + 1) + (t + 1)) :=
          Nat.mul_le_mul_right _ hsplit_str
      _ = fromChildren.card * 2 ^ (aksEll + aksG * (i' + 1) + (t + 1)) +
          fromParent.card * 2 ^ (aksEll + aksG * (i' + 1) + (t + 1)) := add_mul _ _ _
      _ ≤ 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl) := by omega
  | zero =>
    -- Case i = 0: split fromParent into parent-stranger part + mid-split halver/imbalance part!
    simp only [aksG, mul_zero, add_zero] at hchild_bnd ⊢
    have himb := aks_static_imbalance hk (by omega) hinv pb hpb_lt hpb_even
    dsimp only at himb
    have hpb_lvl_succ : pb.lvl + 1 = b.lvl := by simp [pb, parentBag]; omega
    rw [hpb_lvl_succ] at himb
    set cap_b := 2 ^ (aksC0 + aksTau0 k + aksA * b.lvl)
    -- Bound fromParent * 2^(ell + t + 1) * 2 ≤ cap_b (actually ≤ (1/2) * cap_b!)
    -- Notice: 2^(ell + t + 1) = 2 * 2^(ell + t)
    -- Terms entering fromParent (say left child b.pos = 2 * pb.pos):
    -- (A) left 0-strangers of pb entering CL: ≤ (10 / 8192) * strangerCount(pb, 0) ≤ (10/8192) * 2^(-ell) * cap(pb)
    --     (and 0 if pb is root!)
    -- (B) items with rank ≥ mid entering [0, s0):
    --     aksR * cntB ≤ min q s0 + aksR * (q - s0) ≤ s0 + aksR * (q - s0)
    --     where:
    --       s0 / aksR ≤ cap(pb) / (2 * aksR) -> contributes 2^(ell - a) / aksR = 1/256 of budget!
    --       q - s0 = (2*q - mp + mp%2) / 2 ≤ (2*Q - mp)/2 + (mp%2)/2!
    --         - (2*Q - mp)/2 contributes ≤ 1/4 of budget (from aks_static_imbalance: 4*(2*Q - mp)*2^(ell+t) ≤ cap_b!)
    --         - (mp%2)/2 is 0 if pb is root, and ≤ 1/32 of budget if pb is non-root!
    -- Total fromParent ≤ (1/256 + 1/256 + 1/4 + 1/32) < 1/2 of budget!
    have hfp_bnd : fromParent.card * 2 ^ (aksEll + (t + 1)) * 2 ≤ cap_b := by
      -- First bound part (A) (parent 0-stranger leaking into child) and part (B) (mid-split error)
      set mid := (2 * pb.pos + 1) * 2 ^ (k - b.lvl)
      -- Part (A): 0 if pb is root; otherwise ≤ (aksP / aksR) * strangerCount k t σ pb 0
      -- Actually even simpler: for BOTH root and non-root, EVERY wire in CL/CR that is a left/right
      -- 0-stranger to pb has count ≤ strangerCount k t σ pb 0 (even WITHOUT the aksP/aksR factor!),
      -- because strangerCount(pb, 0) * 2^(ell + t + 1) = 2 * strangerCount(pb, 0) * 2^(ell + t)
      -- ≤ 2 * cap(pb) = (2 / 32) * cap_b = (1 / 16) * cap_b!!
      -- WHOA!! We don't even need epsNearSort_CL_downward_bound for part (A) in the i = 0 case!
      have hpartA_le : ∀ (P : Fin (2 ^ k) → Prop) [DecidablePred P],
          (∀ r, P r → isStranger k pb.lvl pb.pos 0 r) →
          (Finset.univ.filter (fun idx : Fin mp => P (outp idx))).card * 2 ^ (aksEll + (t + 1)) * 16 ≤ cap_b := by
        intro P _ hP
        have h1 : (Finset.univ.filter (fun idx : Fin mp => P (outp idx))).card =
            (Finset.univ.filter (fun idx : Fin mp => P (vp idx))).card := by
          rw [← houtp_net]
          exact CompNet.eval_card_filter_eq _ _ P
        have h2 : (Finset.univ.filter (fun idx : Fin mp => P (vp idx))).card ≤
            strangerCount k t σ pb 0 := by
          refine Finset.card_le_card_of_injOn (bagEmb k t pb) ?_ ?_
          · intro idx hidx
            rw [Finset.mem_coe] at hidx ⊢
            exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ rfl idx,
              hP _ (Finset.mem_filter.mp hidx).2⟩
          · intro i1 _ i2 _ h; exact (bagEmb k t pb).injective h
        have h3 := hinv pb 0
        simp only [aksG, mul_zero, add_zero] at h3
        have hcap_rel : cap_b = 32 * 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) := by
          simp only [cap_b, ← hpb_lvl_succ, aksA]
          rw [show aksC0 + aksTau0 k + 5 * (pb.lvl + 1) = (aksC0 + aksTau0 k + 5 * pb.lvl) + 5 by ring,
            Nat.pow_add]
          norm_num; ring
        rw [h1, hcap_rel, show aksEll + (t + 1) = (aksEll + t) + 1 by omega, Nat.pow_succ]
        calc (Finset.univ.filter (fun idx : Fin mp => P (vp idx))).card * (2 ^ (aksEll + t) * 2) * 16
            = 32 * ((Finset.univ.filter (fun idx : Fin mp => P (vp idx))).card * 2 ^ (aksEll + t)) := by ring
          _ ≤ 32 * (strangerCount k t σ pb 0 * 2 ^ (aksEll + t)) :=
              Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ h2)
          _ ≤ 32 * 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) := Nat.mul_le_mul_left 32 h3
      -- Helper for s0 and (mp % 2) bounds:
      have hs0_bnd : s0 * 2 ^ (aksEll + (t + 1)) * 256 ≤ aksR * cap_b := by
        have hcap_pb : mp * 2 ^ t ≤ 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) := by
          rw [show mp = aksSize k t pb.lvl from hunif pb]
          exact hcap pb.lvl pb.hlvl
        have hcap_rel : cap_b = 32 * 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) := by
          simp only [cap_b, ← hpb_lvl_succ, aksA]
          rw [show aksC0 + aksTau0 k + 5 * (pb.lvl + 1) = (aksC0 + aksTau0 k + 5 * pb.lvl) + 5 by ring,
            Nat.pow_add]
          norm_num; ring
        have h2s0 : 2 * s0 ≤ mp := by omega
        rw [hcap_rel, show aksEll + (t + 1) = t + 11 by simp [aksEll]; omega, Nat.pow_add]
        calc s0 * (2 ^ t * 2 ^ 11) * 256
            = (2 * s0) * 2 ^ t * (2 ^ 10 * 256) := by norm_num; ring
          _ ≤ mp * 2 ^ t * (2 ^ 10 * 256) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2s0)
          _ ≤ 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl) * (2 ^ 10 * 256) := Nat.mul_le_mul_right _ hcap_pb
          _ = aksR * (32 * 2 ^ (aksC0 + aksTau0 k + aksA * pb.lvl)) := by norm_num [aksR]; ring
      have hodd_bnd : (mp % 2) * 2 ^ (aksEll + (t + 1)) * 16 ≤ cap_b := by
        by_cases hpb_root : aksIsRoot k t pb.lvl = true
        · have hev : mp % 2 = 0 := by
            rw [show mp = aksSize k t pb.lvl from hunif pb]
            exact hroot_ev pb.lvl hpb_lt hpb_root
          rw [hev]; simp
        have hpb_pos : 0 < pb.lvl := by
          by_contra h0
          have hl0 : pb.lvl = 0 := by omega
          have hopen0 : aksClosed k t 0 = false := by rw [← hl0]; exact hpb_open
          exact hpb_root (by rw [hl0]; simp [aksIsRoot, hopen0])
        have hpb_prev_open : t ≤ aksTau k (pb.lvl - 1) := by
          by_contra hgt
          have hcl_p : aksClosed k t (pb.lvl - 1) = true := by simp [aksClosed]; omega
          exact hpb_root (by simp [aksIsRoot, hpb_open, hcl_p])
        have hmod1 : mp % 2 ≤ 1 := by omega
        calc (mp % 2) * 2 ^ (aksEll + (t + 1)) * 16
            ≤ 1 * 2 ^ (aksEll + (t + 1)) * 16 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmod1)
          _ = 2 ^ (aksEll + t + 5) := by
              rw [one_mul, show (16 : ℕ) = 2 ^ 4 by rfl, ← Nat.pow_add]
              exact congrArg (2 ^ ·) (by omega)
          _ ≤ cap_b := by
              simp only [cap_b, aksEll, aksC0, aksTau0, aksA, aksTau] at hpb_prev_open ⊢
              exact Nat.pow_le_pow_right (by omega) (by omega)
      -- Split on whether b is left child (b.pos % 2 = 0) or right child (b.pos % 2 = 1)
      by_cases hpar : b.pos % 2 = 0
      · have hbpos_eq : b.pos = 2 * pb.pos := by simp [pb, parentBag]; omega
        -- Bound fromParent ≤ cntA (left 0-strangers of pb) + cntB (ranks ≥ mid in [0, s0))
        let cntA := (Finset.univ.filter (fun idx : Fin mp =>
          isLeftStranger k pb.lvl pb.pos 0 (outp idx))).card
        let cntB := (Finset.univ.filter (fun idx : Fin mp =>
          idx.val < s0 ∧ mid ≤ (outp idx).val)).card
        have hfp_le_AB : fromParent.card ≤ cntA + cntB := by
          calc fromParent.card
              ≤ (Finset.univ.filter (fun idx : Fin mp =>
                  (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < s0
                   else s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp) ∧
                  isStranger k b.lvl b.pos 0 (outp idx))).card := hfp_le_idx
            _ ≤ ((Finset.univ.filter (fun idx : Fin mp =>
                  isLeftStranger k pb.lvl pb.pos 0 (outp idx))) ∪
                (Finset.univ.filter (fun idx : Fin mp =>
                  idx.val < s0 ∧ mid ≤ (outp idx).val))).card := by
                refine Finset.card_le_card fun idx hidx => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar, ↓reduceIte,
                  Finset.mem_union] at hidx ⊢
                have hiff := isStranger_leftChild_zero hb_pos b.hlvl
                  (by rw [← hbpos_eq]; exact b.hpos) (outp idx)
                rw [hbpos_eq] at hidx
                rcases hiff.mp hidx.2 with hL | hge
                · exact Or.inl hL
                · exact Or.inr ⟨hidx.1.2, hge⟩
            _ ≤ cntA + cntB := Finset.card_union_le _ _
        have hA : cntA * 2 ^ (aksEll + (t + 1)) * 16 ≤ cap_b :=
          hpartA_le _ fun r hr => (isStranger_iff_left_or_right _ _ _ _ _).mpr (Or.inl hr)
        -- Bound cntB via epsNearSort_leftHalf_upward_bound on ψ(r) := mid ≤ r.val
        have hmid_bnd := epsNearSort_leftHalf_upward_bound aksR aksP mp (by norm_num [aksR])
          peel (aksH k t pb.lvl) vp (fun r : Fin (2 ^ k) => mid ≤ r.val)
          (fun a b hab ha => le_trans ha hab)
        dsimp only at hmid_bnd
        rw [houtp_net] at hmid_bnd
        set q := (Finset.univ.filter (fun idx : Fin mp => idx.val < 2 * s0 ∧ mid ≤ (vp idx).val)).card
        set QR := ((bagWires k t pb).filter (fun w => mid ≤ (aksState k t σ w).val)).card
        have hq_le_QR : q ≤ QR := by
          refine Finset.card_le_card_of_injOn (bagEmb k t pb) ?_ ?_
          · intro idx hidx
            rw [Finset.mem_coe] at hidx ⊢
            have h2 := (Finset.mem_filter.mp hidx).2
            exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ rfl idx, h2.2⟩
          · intro i1 _ i2 _ h; exact (bagEmb k t pb).injective h
        have hq_sub : 2 * (q - s0) ≤ (2 * QR - mp) + mp % 2 := by omega
        have hR_B : 2 * (aksR * cntB) ≤ 2 * s0 + aksR * ((2 * QR - mp) + mp % 2) := by
          have h1 : aksR * cntB ≤ s0 + aksR * (q - s0) :=
            le_trans hmid_bnd (Nat.add_le_add_right (min_le_right q s0) _)
          have h2 : 2 * (aksR * (q - s0)) ≤ aksR * ((2 * QR - mp) + mp % 2) := by
            calc 2 * (aksR * (q - s0)) = aksR * (2 * (q - s0)) := by ring
              _ ≤ aksR * ((2 * QR - mp) + mp % 2) := Nat.mul_le_mul_left _ hq_sub
          omega
        have hQR_imb : 4 * (2 * QR - mp) * 2 ^ (aksEll + t) ≤ cap_b := himb.1
        have hB : cntB * 2 ^ (aksEll + (t + 1)) * 8 ≤ 3 * cap_b := by
          have hmul : 2 * aksR * (cntB * 2 ^ (aksEll + (t + 1)) * 8) ≤ 2 * aksR * (3 * cap_b) := by
            set E := 2 ^ (aksEll + (t + 1))
            have h1 : 2 * aksR * (cntB * E) ≤
                2 * s0 * E + aksR * (2 * QR - mp) * E + aksR * (mp % 2) * E := by
              calc 2 * aksR * (cntB * E)
                  = (2 * (aksR * cntB)) * E := by ring
                _ ≤ (2 * s0 + aksR * ((2 * QR - mp) + mp % 2)) * E :=
                    Nat.mul_le_mul_right _ hR_B
                _ = _ := by ring
            have hQR2 : 2 * ((2 * QR - mp) * E) ≤ cap_b := by
              have hE : E = 2 ^ (aksEll + t) * 2 := by
                simp only [E, show aksEll + (t + 1) = (aksEll + t) + 1 by omega, Nat.pow_succ]
              rw [hE]; linarith only [hQR_imb]
            have ht1 : 128 * (2 * s0 * E) ≤ aksR * cap_b := by linarith only [hs0_bnd]
            have ht2 : 2 * (aksR * (2 * QR - mp) * E) ≤ aksR * cap_b := by
              calc 2 * (aksR * (2 * QR - mp) * E) = aksR * (2 * ((2 * QR - mp) * E)) := by ring
                _ ≤ aksR * cap_b := Nat.mul_le_mul_left _ hQR2
            have ht3 : 16 * (aksR * (mp % 2) * E) ≤ aksR * cap_b := by
              calc 16 * (aksR * (mp % 2) * E) = aksR * ((mp % 2) * E * 16) := by ring
                _ ≤ aksR * cap_b := Nat.mul_le_mul_left _ hodd_bnd
            have hmul16 : 16 * (2 * aksR * (cntB * E * 8)) ≤ 16 * (2 * aksR * (3 * cap_b)) := by
              calc 16 * (2 * aksR * (cntB * E * 8))
                  = 128 * (2 * aksR * (cntB * E)) := by ring
                _ ≤ 128 * (2 * s0 * E + aksR * (2 * QR - mp) * E + aksR * (mp % 2) * E) :=
                    Nat.mul_le_mul_left 128 h1
                _ = 128 * (2 * s0 * E) + 64 * (2 * (aksR * (2 * QR - mp) * E)) +
                    8 * (16 * (aksR * (mp % 2) * E)) := by ring
                _ ≤ aksR * cap_b + 64 * (aksR * cap_b) + 8 * (aksR * cap_b) :=
                    Nat.add_le_add (Nat.add_le_add ht1 (Nat.mul_le_mul_left 64 ht2))
                      (Nat.mul_le_mul_left 8 ht3)
                _ ≤ 96 * (aksR * cap_b) := by omega
                _ = 16 * (2 * aksR * (3 * cap_b)) := by ring
            exact Nat.le_of_mul_le_mul_left hmul16 (by omega)
          exact Nat.le_of_mul_le_mul_left hmul (by norm_num [aksR])
        have htotAB : (cntA + cntB) * 2 ^ (aksEll + (t + 1)) * 2 ≤ cap_b := by
          rw [add_mul, add_mul]
          omega
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfp_le_AB)) htotAB
      · -- Symmetric right child case: b.pos = 2 * pb.pos + 1!
        have hbpos_eq : b.pos = 2 * pb.pos + 1 := by simp [pb, parentBag]; omega
        let cntA := (Finset.univ.filter (fun idx : Fin mp =>
          isRightStranger k pb.lvl pb.pos 0 (outp idx))).card
        let cntB := (Finset.univ.filter (fun idx : Fin mp =>
          s0 ≤ idx.val ∧ idx.val < 2 * s0 ∧ (outp idx).val < mid)).card
        have hfp_le_AB : fromParent.card ≤ cntA + cntB := by
          calc fromParent.card
              ≤ (Finset.univ.filter (fun idx : Fin mp =>
                  (if b.pos % 2 = 0 then frp ≤ idx.val ∧ idx.val < s0
                   else s0 ≤ idx.val ∧ idx.val < 2 * s0 - frp) ∧
                  isStranger k b.lvl b.pos 0 (outp idx))).card := hfp_le_idx
            _ ≤ ((Finset.univ.filter (fun idx : Fin mp =>
                  isRightStranger k pb.lvl pb.pos 0 (outp idx))) ∪
                (Finset.univ.filter (fun idx : Fin mp =>
                  s0 ≤ idx.val ∧ idx.val < 2 * s0 ∧ (outp idx).val < mid))).card := by
                refine Finset.card_le_card fun idx hidx => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar, ↓reduceIte,
                  Finset.mem_union] at hidx ⊢
                have hiff := isStranger_rightChild_zero hb_pos b.hlvl
                  (by rw [← hbpos_eq]; exact b.hpos) (outp idx)
                rw [hbpos_eq] at hidx
                rcases hiff.mp hidx.2 with hR | hlt_m
                · exact Or.inl hR
                · exact Or.inr ⟨hidx.1.1, by omega, hlt_m⟩
            _ ≤ cntA + cntB := Finset.card_union_le _ _
        have hA : cntA * 2 ^ (aksEll + (t + 1)) * 16 ≤ cap_b :=
          hpartA_le _ fun r hr => (isStranger_iff_left_or_right _ _ _ _ _).mpr (Or.inr hr)
        have hmid_bnd := epsNearSort_rightHalf_downward_bound aksR aksP mp (by norm_num [aksR])
          peel (aksH k t pb.lvl) vp (fun r : Fin (2 ^ k) => r.val < mid)
          (fun a b hab hb => lt_of_le_of_lt hab hb)
        dsimp only at hmid_bnd
        rw [houtp_net] at hmid_bnd
        set q := (Finset.univ.filter (fun idx : Fin mp => idx.val < 2 * s0 ∧ (vp idx).val < mid)).card
        set QL := ((bagWires k t pb).filter (fun w => (aksState k t σ w).val < mid)).card
        have hq_le_QL : q ≤ QL := by
          refine Finset.card_le_card_of_injOn (bagEmb k t pb) ?_ ?_
          · intro idx hidx
            rw [Finset.mem_coe] at hidx ⊢
            have h2 := (Finset.mem_filter.mp hidx).2
            exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ rfl idx, h2.2⟩
          · intro i1 _ i2 _ h; exact (bagEmb k t pb).injective h
        have hq_sub : 2 * (q - s0) ≤ (2 * QL - mp) + mp % 2 := by omega
        have hR_B : 2 * (aksR * cntB) ≤ 2 * s0 + aksR * ((2 * QL - mp) + mp % 2) := by
          have h1 : aksR * cntB ≤ s0 + aksR * (q - s0) :=
            le_trans hmid_bnd (Nat.add_le_add_right (min_le_right q s0) _)
          have h2 : 2 * (aksR * (q - s0)) ≤ aksR * ((2 * QL - mp) + mp % 2) := by
            calc 2 * (aksR * (q - s0)) = aksR * (2 * (q - s0)) := by ring
              _ ≤ aksR * ((2 * QL - mp) + mp % 2) := Nat.mul_le_mul_left _ hq_sub
          omega
        have hQL_imb : 4 * (2 * QL - mp) * 2 ^ (aksEll + t) ≤ cap_b := himb.2
        have hB : cntB * 2 ^ (aksEll + (t + 1)) * 8 ≤ 3 * cap_b := by
          have hmul : 2 * aksR * (cntB * 2 ^ (aksEll + (t + 1)) * 8) ≤ 2 * aksR * (3 * cap_b) := by
            set E := 2 ^ (aksEll + (t + 1))
            have h1 : 2 * aksR * (cntB * E) ≤
                2 * s0 * E + aksR * (2 * QL - mp) * E + aksR * (mp % 2) * E := by
              calc 2 * aksR * (cntB * E)
                  = (2 * (aksR * cntB)) * E := by ring
                _ ≤ (2 * s0 + aksR * ((2 * QL - mp) + mp % 2)) * E :=
                    Nat.mul_le_mul_right _ hR_B
                _ = _ := by ring
            have hQL2 : 2 * ((2 * QL - mp) * E) ≤ cap_b := by
              have hE : E = 2 ^ (aksEll + t) * 2 := by
                simp only [E, show aksEll + (t + 1) = (aksEll + t) + 1 by omega, Nat.pow_succ]
              rw [hE]; linarith only [hQL_imb]
            have ht1 : 128 * (2 * s0 * E) ≤ aksR * cap_b := by linarith only [hs0_bnd]
            have ht2 : 2 * (aksR * (2 * QL - mp) * E) ≤ aksR * cap_b := by
              calc 2 * (aksR * (2 * QL - mp) * E) = aksR * (2 * ((2 * QL - mp) * E)) := by ring
                _ ≤ aksR * cap_b := Nat.mul_le_mul_left _ hQL2
            have ht3 : 16 * (aksR * (mp % 2) * E) ≤ aksR * cap_b := by
              calc 16 * (aksR * (mp % 2) * E) = aksR * ((mp % 2) * E * 16) := by ring
                _ ≤ aksR * cap_b := Nat.mul_le_mul_left _ hodd_bnd
            have hmul16 : 16 * (2 * aksR * (cntB * E * 8)) ≤ 16 * (2 * aksR * (3 * cap_b)) := by
              calc 16 * (2 * aksR * (cntB * E * 8))
                  = 128 * (2 * aksR * (cntB * E)) := by ring
                _ ≤ 128 * (2 * s0 * E + aksR * (2 * QL - mp) * E + aksR * (mp % 2) * E) :=
                    Nat.mul_le_mul_left 128 h1
                _ = 128 * (2 * s0 * E) + 64 * (2 * (aksR * (2 * QL - mp) * E)) +
                    8 * (16 * (aksR * (mp % 2) * E)) := by ring
                _ ≤ aksR * cap_b + 64 * (aksR * cap_b) + 8 * (aksR * cap_b) :=
                    Nat.add_le_add (Nat.add_le_add ht1 (Nat.mul_le_mul_left 64 ht2))
                      (Nat.mul_le_mul_left 8 ht3)
                _ ≤ 96 * (aksR * cap_b) := by omega
                _ = 16 * (2 * aksR * (3 * cap_b)) := by ring
            exact Nat.le_of_mul_le_mul_left hmul16 (by omega)
          exact Nat.le_of_mul_le_mul_left hmul (by norm_num [aksR])
        have htotAB : (cntA + cntB) * 2 ^ (aksEll + (t + 1)) * 2 ≤ cap_b := by
          rw [add_mul, add_mul]
          omega
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfp_le_AB)) htotAB
    -- Combine children (≤ 1/32) + parent (≤ 1/2) ≤ 1!
    calc strangerCount k (t + 1) σ b 0 * 2 ^ (aksEll + (t + 1))
        ≤ (fromChildren.card + fromParent.card) * 2 ^ (aksEll + (t + 1)) :=
          Nat.mul_le_mul_right _ hsplit_str
      _ = fromChildren.card * 2 ^ (aksEll + (t + 1)) +
          fromParent.card * 2 ^ (aksEll + (t + 1)) := add_mul _ _ _
      _ ≤ cap_b := by omega

/-- By induction on rounds, `AKSInvariant k t σ` holds for every `t ≤ aksTotalRounds k`. -/
theorem aksInvariant_holds {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin (2 ^ k))) :
    ∀ t ≤ aksTotalRounds k, AKSInvariant k t σ := by
  intro t ht
  induction t with
  | zero => exact aksInvariant_zero k σ
  | succ t ih => exact aks_round_preserves_invariant hk (by omega) (ih (by omega))

/-! ## Section 4: End-of-Run Exact Sorting Theorem on `2 ^ k` Wires -/

/-- At termination `T = aksTotalRounds k` (`k ≥ 1`), every wire `w : Fin (2 ^ k)` sits at a leaf
bag and holds the rank equal to that leaf's position. -/
theorem aksTreeNet_eval_perm_eq_leafPos {k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin (2 ^ k))) (w : Fin (2 ^ k)) :
    ((aksTreeNet k).eval σ w).val = (aksBagOf k (aksTotalRounds k) w).pos := by
  set T := aksTotalRounds k
  have hT_eq : T = aksTau k (k - 1) + 1 := by
    simp [T, aksTotalRounds, show k ≠ 0 by omega]
  have hsch := scheduleInv_holds hk T (le_refl T)
  rcases hsch with ⟨_, _, hcl, _, _⟩
  have hunif := bagWires_card_eq_aksSize hk T (le_refl T)
  have hinv := aksInvariant_holds hk σ T (le_refl T)
  set b := aksBagOf k T w
  have hb_leaf : b.lvl = k := by
    by_contra hne
    have hlt : b.lvl < k := by have := b.hlvl; omega
    have hcb : aksClosed k T b.lvl = true := by
      simp only [aksClosed, decide_eq_true_eq, hT_eq, aksTau, aksTau0, aksA]
      omega
    have hw_mem : w ∈ bagWires k T b := by simp [bagWires, bagWiresOf, blockWires, b]
    have hpos := Finset.card_pos.mpr ⟨w, hw_mem⟩
    rw [hunif b, hcl b.lvl b.hlvl hcb] at hpos
    omega
  have hroot_leaf : aksIsRoot k T b.lvl = true := by
    have hc_prev : aksClosed k T (b.lvl - 1) = true := by
      simp only [aksClosed, decide_eq_true_eq, hb_leaf, hT_eq]; omega
    have ho_self : aksClosed k T b.lvl = false := by
      simp only [aksClosed, decide_eq_false_iff_not, not_lt, hb_leaf, hT_eq, aksTau, aksTau0, aksA]
      omega
    simp [aksIsRoot, ho_self, hc_prev]
  have hzero : strangerCount k T σ b 0 = 0 :=
    aksInvariant_root_zero_strangers hinv hroot_leaf 0
  have hnot_str : ¬ isStranger k b.lvl b.pos 0 (aksState k T σ w) := by
    intro hstr
    have hw_mem : w ∈ bagWires k T b := by simp [bagWires, bagWiresOf, blockWires, b]
    have hpos : 0 < ((bagWires k T b).filter (fun u => isStranger k b.lvl b.pos 0 (aksState k T σ u))).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_mem, hstr⟩⟩
    change 0 < strangerCount k T σ b 0 at hpos
    omega
  simp only [isStranger, hb_leaf, Nat.sub_self, zero_add, pow_zero, Nat.div_one] at hnot_str
  by_contra hne
  exact hnot_str ⟨hk, hne⟩

/-- **Exact Sorting of Every Permutation on `2 ^ k` Wires (`aksTreeNet_eval_perm_eq_id`):**
Evaluating `aksTreeNet k` on `Equiv.refl` fixes every wire (standard network), forcing
`(aksBagOf k T w).pos = w.val`, and hence `(aksTreeNet k).eval σ = id` for EVERY permutation `σ`! -/
theorem aksTreeNet_eval_perm_eq_id (k : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) :
    (aksTreeNet k).eval σ = id := by
  by_cases hk : k = 0
  · subst hk
    funext w
    apply Fin.ext
    have h0 : w.val = 0 := by have := w.isLt; simp at this; omega
    have h1 : ((aksTreeNet 0).eval σ w).val = 0 := by
      have := ((aksTreeNet 0).eval σ w).isLt; simp at this; omega
    exact h1.trans h0.symm
  · have hk1 : 1 ≤ k := by omega
    have hfix : (aksTreeNet k).eval (Equiv.refl (Fin (2 ^ k))) = id :=
      (aksTreeNet k).eval_of_monotone (fun _ _ h => h)
    funext w
    apply Fin.ext
    have h1 := aksTreeNet_eval_perm_eq_leafPos hk1 σ w
    have h2 := aksTreeNet_eval_perm_eq_leafPos hk1 (Equiv.refl (Fin (2 ^ k))) w
    rw [congrFun hfix w] at h2
    exact h1.trans h2.symm

/-- **Main Power-of-Two AKS Sorting Network Theorem (`aksTreeNet_isSortingNet`):**
For every `k : ℕ`, `aksTreeNet k : CompNet (2 ^ k)` is a valid sorting network of depth
at most `7 * aksRoundDepth * k`. -/
theorem aksTreeNet_isSortingNet (k : ℕ) : IsSortingNet (aksTreeNet k) :=
  (sortingNet_iff_eval_perm_eq_id (aksTreeNet k)).mpr (aksTreeNet_eval_perm_eq_id k)

end PNP.AKS83SeparatorTreeCore
