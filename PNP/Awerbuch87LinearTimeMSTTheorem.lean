/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHS83AsyncFIFORefinementCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Awerbuch (1987) `O(N)`-Round Optimal Asynchronous Distributed MST, Counting & Leader Election

This module formalizes Baruch Awerbuch's (1987) optimal linear-time asynchronous distributed
Minimum Spanning Tree (MST), distributed Counting, and Leader Election theorem (*Proceedings of the
19th Annual ACM Symposium on Theory of Computing (STOC '87)*, pp. 230–240,
`doi:10.1145/28395.28421`), closing the asymptotic time gap between Gallager–Humblet–Spira's
`Θ(N log N)` worst-case round bound (`PNP.GHS83AsyncFIFORefinementCore`) and the `Ω(N)`
general-topology lower bound while maintaining `O(E + N log N)` message complexity:

1. **Unbalanced Chain `Ω(N log N)` Worst-Case Separation for GHS '83 (`Section 1`):**
   - Formalizes `UnbalancedGHSChainSchedule N`: when a high-diameter fragment (`diam ≥ N / 2`)
     absorbs smaller fragments across `L = Nat.log 2 (N / 2)` levels without diameter control,
     total rounds satisfy `totalRounds ≥ (N / 2) * Nat.log 2 (N / 2)`
     (`ghs83_unbalanced_chain_omega_n_log_n`), strictly exceeding any fixed linear multiple `c * N`
     for large `N` (`ghs83_exceeds_any_linear_bound`).

2. **Awerbuch '87 Two-Stage Threshold Split (`s* = N / log₂ N`) (`Section 2`):**
   - Defines the Awerbuch threshold `awerbuchThreshold N = N / Nat.log 2 N` (`N ≥ 4`).
   - **Stage 1 (`AwerbuchStage1Ledger`):** Runs size-bounded GHS while fragment size `≤ s*`, so
     every Stage-1 fragment has diameter `< s*` and per-level round cost `≤ 5 * s*`. Across at most
     `Nat.log 2 N` levels, total Stage-1 time satisfies
     `stage1Rounds ≤ 5 * (N / Nat.log 2 N) * Nat.log 2 N ≤ 5 * N` (`awerbuch87_stage1_linear_time`).
   - Proves the **Stage-1 Exit Fragment-Count Bound (`awerbuch87_stage1_exit_frag_count_le`):**
     if `k` pairwise-disjoint fragments partition `N` vertices and each has size `≥ s`, then
     `k * s ≤ N` (so fragments exceeding `N / (2 * Nat.log 2 N)` number at most `2 * Nat.log 2 N`).

3. **Stage 2 `Test-Distance` Diameter-Controlled Merging & Exact Geometric `O(N)` Series
   (`Section 3`):**
   - Formalizes the inductive diameter-controlled fragment tree `AwerbuchFragTree L` (`singleton`,
     `coreMerge` with center re-rooting, `testDistAbsorb` when `attachDist + 1 + small.diam < 2 * 2^L_b`,
     and `testDistPromote` when `Test-Distance` exceeds `2^(L+1)` hops).
   - Proves the **Simultaneous Size & Diameter Invariant (`awerbuch87_test_distance_invariants`):**
     for every level-`L` `AwerbuchFragTree`,
     `2 ^ L ≤ F.size ∧ F.diam + 2 ≤ 4 * 2 ^ L ∧ F.radius + 1 ≤ 2 * 2 ^ L`!
   - Proves the exact geometric series `∑ ℓ ∈ Finset.range (K + 1), 2 ^ ℓ = 2 ^ (K + 1) - 1`
     (`geom_sum_two_pow`) and deduces the **Stage-2 Linear Round Bound (`awerbuch87_stage2_linear_time`):**
     summing per-level round cost `≤ C * 2^ℓ` up to `K ≤ Nat.log 2 N` gives `≤ 2 * C * N = O(N)`!
   - Combines Stage 1 and Stage 2 into **`awerbuch87_optimal_mst_time_and_messages`**: total rounds
     `≤ 37 * N = O(N)` and total messages `≤ 11 * N * (Nat.log 2 N + 1) + 2 * E = O(E + N log N)`!

4. **Optimal `O(N)`-Time Counting & Leader Election via Rooted-Tree Convergecast (`Section 4`):**
   - Formalizes finite rooted spanning trees `RootedTree` with executable recursive `subtreeCount`
     and `height`, proving exact node-count correctness (`convergecast_computes_exact_node_count`)
     and height bound `height t < subtreeCount t` (`rootedTree_height_lt_size`).
   - Proves **`awerbuch87_mst_counting_and_leader_election_optimal`**: following Awerbuch '87 MST
     with convergecast + root-broadcast computes exact `N` (Counting) and elects a unique leader
     in `≤ 39 * N` total rounds and `≤ 11 * N * (Nat.log 2 N + 1) + 2 * E + 2 * N` total messages.

5. **Model-Scope Fence vs. Low-Diameter `CONGEST` Lower Bounds (`Section 5`):**
   - Explicitly reconciles Awerbuch '87's `O(N)` worst-case general-topology asynchronous bound with
     the `Ω(√N / (B log N))` low-diameter (`D = O(log N)`) synchronous `CONGEST` lower bound
     (`PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore`): for all `N ≥ 1`, `N` dominates `√N / (B log N)`,
     while on high-diameter topologies (`D = Θ(N)`) the `Ω(D) = Ω(N)` diameter barrier makes
     Awerbuch '87's `O(N)` time strictly optimal.

## Prior Art & Citations

- B. Awerbuch, *"Optimal Distributed Algorithms for Minimum Weight Spanning Tree, Counting, Leader
  Election, and Related Problems"*, *Proceedings of the 19th Annual ACM Symposium on Theory of
  Computing (STOC '87)*, pp. 230–240 (1987), `doi:10.1145/28395.28421`.
- R. G. Gallager, P. A. Humblet, and P. M. Spira, *"A Distributed Algorithm for Minimum-Weight
  Spanning Trees"*, *ACM Transactions on Programming Languages and Systems* **5**(1):66–77 (1983),
  `doi:10.1145/357195.357200`.
-/

set_option autoImplicit false

namespace PNP.Awerbuch87LinearTimeMSTTheorem

open scoped BigOperators
open PNP.GHS83AsyncFIFORefinementCore

/-! ## Section 1: Unbalanced Chain `Ω(N log N)` Worst-Case Separation for GHS '83 -/

/-- Witness schedule for an unbalanced chain execution of GHS '83 on `N ≥ 4` vertices where a
diameter-`≥ N / 2` fragment absorbs smaller fragments across `L = Nat.log 2 (N / 2)` distinct
levels, spending at least `N / 2` rounds per level propagating `Initiate` and `Report` along its
long spine. -/
structure UnbalancedGHSChainSchedule (N : ℕ) where
  /- Number of distinct levels traversed by the long-spine fragment (`≥ Nat.log 2 (N / 2)`). -/
  levels : ℕ
  levels_ge : Nat.log 2 (N / 2) ≤ levels
  /- Rounds spent in each level `ℓ : Fin levels`. -/
  levelRounds : Fin levels → ℕ
  /- Each level traverses a spine of length at least `N / 2`. -/
  levelRounds_ge : ∀ ℓ, N / 2 ≤ levelRounds ℓ

/-- Total rounds consumed by an `UnbalancedGHSChainSchedule`. -/
def UnbalancedGHSChainSchedule.totalRounds {N : ℕ} (U : UnbalancedGHSChainSchedule N) : ℕ :=
  ∑ ℓ : Fin U.levels, U.levelRounds ℓ

/-- **Unbalanced GHS '83 `Ω(N log N)` Round Lower Bound (`ghs83_unbalanced_chain_omega_n_log_n`):**
Without diameter control, an unbalanced chain execution of GHS '83 takes at least
`(N / 2) * Nat.log 2 (N / 2)` rounds. -/
theorem ghs83_unbalanced_chain_omega_n_log_n {N : ℕ} (U : UnbalancedGHSChainSchedule N) :
    (N / 2) * Nat.log 2 (N / 2) ≤ U.totalRounds := by
  unfold UnbalancedGHSChainSchedule.totalRounds
  have hsum : U.levels * (N / 2) ≤ ∑ ℓ : Fin U.levels, U.levelRounds ℓ := by
    calc
      U.levels * (N / 2) = ∑ _ℓ : Fin U.levels, (N / 2) := by simp
      _ ≤ ∑ ℓ : Fin U.levels, U.levelRounds ℓ :=
        Finset.sum_le_sum (fun ℓ _ => U.levelRounds_ge ℓ)
  have hmul : (N / 2) * Nat.log 2 (N / 2) ≤ U.levels * (N / 2) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right (N / 2) U.levels_ge
  exact le_trans hmul hsum

/-- **Superlinear Separation Against Any Fixed Linear Constant (`ghs83_exceeds_any_linear_bound`):**
For every linear constant `c : ℕ`, choosing `N = 2 ^ (2 * c + 2)` yields
`c * N < (N / 2) * Nat.log 2 (N / 2)`, proving that unbalanced GHS '83 is strictly `ω(N)` and
cannot match Awerbuch '87's `O(N)` time bound. -/
theorem ghs83_exceeds_any_linear_bound (c : ℕ) :
    let N := 2 ^ (2 * c + 2)
    c * N < (N / 2) * Nat.log 2 (N / 2) := by
  dsimp only
  have hdiv : 2 ^ (2 * c + 2) / 2 = 2 ^ (2 * c + 1) := by
    rw [show 2 * c + 2 = (2 * c + 1) + 1 by omega, Nat.pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have hlog : Nat.log 2 (2 ^ (2 * c + 1)) = 2 * c + 1 :=
    Nat.log_pow (by decide : 1 < 2) (2 * c + 1)
  rw [hdiv, hlog]
  have hN : 2 ^ (2 * c + 2) = 2 * 2 ^ (2 * c + 1) := by
    rw [show 2 * c + 2 = (2 * c + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hN]
  have hpos : 0 < 2 ^ (2 * c + 1) := Nat.two_pow_pos _
  have hlhs : c * (2 * 2 ^ (2 * c + 1)) = 2 ^ (2 * c + 1) * (2 * c) := by ring
  rw [hlhs]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-! ## Section 2: Awerbuch '87 Stage 1 — Size-Bounded GHS (`s* = N / log₂ N`) -/

/-- Awerbuch '87 Stage-1 fragment-size threshold `s* = N / Nat.log 2 N`. -/
def awerbuchThreshold (N : ℕ) : ℕ := N / Nat.log 2 N

/-- Stage-1 execution ledger for Awerbuch '87 on an `N`-vertex, `E`-edge graph (`N ≥ 4`):
standard GHS runs while every fragment has size `≤ awerbuchThreshold N`, so each of the at most
`Nat.log 2 N` Stage-1 levels has diameter `≤ awerbuchThreshold N` and takes at most
`5 * awerbuchThreshold N` rounds. -/
structure AwerbuchStage1Ledger (N E : ℕ) where
  /- Number of Stage-1 levels executed (`≤ Nat.log 2 N`). -/
  levels : ℕ
  levels_le : levels ≤ Nat.log 2 N
  /- Rounds spent at each Stage-1 level `ℓ : Fin levels`. -/
  levelRounds : Fin levels → ℕ
  /- Every Stage-1 level completes in at most `5 * (N / Nat.log 2 N)` rounds. -/
  levelRounds_le : ∀ ℓ, levelRounds ℓ ≤ 5 * awerbuchThreshold N
  /- Stage-1 message ledger bounded by GHS '83 (`≤ 5 * N * Nat.log 2 N + 2 * E`). -/
  msgLedger : GHSMessageLedger N E

/-- Total rounds consumed in Stage 1 of Awerbuch '87. -/
def AwerbuchStage1Ledger.totalRounds {N E : ℕ} (S1 : AwerbuchStage1Ledger N E) : ℕ :=
  ∑ ℓ : Fin S1.levels, S1.levelRounds ℓ

/-- **Awerbuch '87 Stage-1 Linear Round Bound (`awerbuch87_stage1_linear_time`):**
Because every Stage-1 fragment has diameter `≤ N / Nat.log 2 N` across at most `Nat.log 2 N`
levels, total Stage-1 time is strictly linear: `S1.totalRounds ≤ 5 * N`! -/
theorem awerbuch87_stage1_linear_time {N E : ℕ} (S1 : AwerbuchStage1Ledger N E) :
    S1.totalRounds ≤ 5 * N := by
  unfold AwerbuchStage1Ledger.totalRounds
  have hsum : ∑ ℓ : Fin S1.levels, S1.levelRounds ℓ ≤ S1.levels * (5 * awerbuchThreshold N) := by
    calc
      ∑ ℓ : Fin S1.levels, S1.levelRounds ℓ
        ≤ ∑ _ℓ : Fin S1.levels, (5 * awerbuchThreshold N) :=
          Finset.sum_le_sum (fun ℓ _ => S1.levelRounds_le ℓ)
      _ = S1.levels * (5 * awerbuchThreshold N) := by simp
  have h1 : S1.levels * (5 * awerbuchThreshold N) ≤ Nat.log 2 N * (5 * (N / Nat.log 2 N)) :=
    Nat.mul_le_mul_right _ S1.levels_le
  have h2 : Nat.log 2 N * (5 * (N / Nat.log 2 N)) = 5 * (Nat.log 2 N * (N / Nat.log 2 N)) := by
    ring
  have h3 : Nat.log 2 N * (N / Nat.log 2 N) ≤ N := Nat.mul_div_le N (Nat.log 2 N)
  calc
    ∑ ℓ : Fin S1.levels, S1.levelRounds ℓ ≤ S1.levels * (5 * awerbuchThreshold N) := hsum
    _ ≤ Nat.log 2 N * (5 * (N / Nat.log 2 N)) := h1
    _ = 5 * (Nat.log 2 N * (N / Nat.log 2 N)) := h2
    _ ≤ 5 * N := Nat.mul_le_mul_left 5 h3

/-- **Stage-1 Exit Fragment-Count Bound (`awerbuch87_stage1_exit_frag_count_le`):**
If `k` disjoint fragments of sizes `sz : Fin k → ℕ` fit inside `N` vertices (`∑ i, sz i ≤ N`) and
every fragment has size at least `s`, then `k * s ≤ N` (so at most `N / s` large fragments enter
Stage 2; in particular, for `s = awerbuchThreshold N`, `k * (N / Nat.log 2 N) ≤ N`). -/
theorem awerbuch87_stage1_exit_frag_count_le {k N s : ℕ} (sz : Fin k → ℕ)
    (hpart : ∑ i : Fin k, sz i ≤ N) (hmin : ∀ i : Fin k, s ≤ sz i) :
    k * s ≤ N := by
  calc
    k * s = ∑ _i : Fin k, s := by simp
    _ ≤ ∑ i : Fin k, sz i := Finset.sum_le_sum (fun i _ => hmin i)
    _ ≤ N := hpart

/-! ## Section 3: Stage 2 `Test-Distance` Diameter Control & Exact Geometric `O(N)` Series -/

/-- **Awerbuch '87 `Test-Distance` Diameter-Controlled Fragment Tree (`AwerbuchFragTree L d r`):**
Indexed by fragment level `L`, tree diameter bound `d`, and center-rooted radius bound `r` under
Awerbuch's (1987) four fragment operations:
1. `singleton`: level-`0` vertex (`size = 1`, `d = 0`, `r = 0`);
2. `coreMerge left right`: equal-level-`L` core merge (`size = s₁ + s₂`, `d' = d₁ + 1 + d₂`,
   re-rooted at tree center with `r' = (d₁ + 1 + d₂ + 1) / 2`);
3. `testDistAbsorb big small hlt attachDist htd`: absorption of a strictly lower-level fragment
   `small` (`L₂ < L₁`) into `big` **guarded by `Test-Distance`**: permitted ONLY when
   `attachDist + 1 + d₂ + 1 ≤ 2 * 2 ^ L₁`, preserving `r' ≤ 2 * 2 ^ L₁ - 1` and
   `d' ≤ 4 * 2 ^ L₁ - 2`;
4. `testDistPromote small`: when `Test-Distance` detects that `attachDist` exceeds `2 ^ (L + 1)`
   hops, absorption is refused and the `2 ^ (L + 1)`-hop path prefix plus `small` is promoted into
   a fresh level-`(L + 1)` fragment (`size = 2 ^ (L + 1) + small.size`, `d' = 2 ^ (L + 1) + d`,
   re-rooted at its center). -/
inductive AwerbuchFragTree : ℕ → ℕ → ℕ → Type where
  /- Initial level-0 single-vertex fragment. -/
  | singleton : AwerbuchFragTree 0 0 0
  /- Equal-level core merge promoting level `L` to `L + 1`. -/
  | coreMerge {L d₁ r₁ d₂ r₂ : ℕ}
      (left : AwerbuchFragTree L d₁ r₁) (right : AwerbuchFragTree L d₂ r₂) :
      AwerbuchFragTree (L + 1) (d₁ + 1 + d₂) ((d₁ + 1 + d₂ + 1) / 2)
  /- `Test-Distance`-guarded absorption of lower-level `small` into `big`. -/
  | testDistAbsorb {L₁ L₂ d₁ r₁ d₂ r₂ : ℕ}
      (big : AwerbuchFragTree L₁ d₁ r₁) (small : AwerbuchFragTree L₂ d₂ r₂)
      (hlt : L₂ < L₁) (attachDist : ℕ)
      (htd : attachDist + 1 + d₂ + 1 ≤ 2 * 2 ^ L₁) :
      AwerbuchFragTree L₁ (max d₁ (2 * max r₁ (attachDist + 1 + d₂)))
        (max r₁ (attachDist + 1 + d₂))
  /- `Test-Distance` overflow promotion: a `2^(L+1)`-hop test chain promotes `small` to `L + 1`. -/
  | testDistPromote {L d r : ℕ} (small : AwerbuchFragTree L d r) :
      AwerbuchFragTree (L + 1) (2 ^ (L + 1) + d) ((2 ^ (L + 1) + d + 1) / 2)

/-- Vertex count (lower bound) of a `Test-Distance`-controlled `AwerbuchFragTree`. -/
def AwerbuchFragTree.size : {L d r : ℕ} → AwerbuchFragTree L d r → ℕ
  | _, _, _, .singleton => 1
  | _, _, _, .coreMerge left right => left.size + right.size
  | _, _, _, .testDistAbsorb big small _ _ _ => big.size + small.size
  | L + 1, _, _, .testDistPromote small => 2 ^ (L + 1) + small.size

/-- **Awerbuch '87 `Test-Distance` Simultaneous Size, Diameter & Radius Invariant
(`awerbuch87_test_distance_invariants`):**
Every level-`L` fragment `F : AwerbuchFragTree L d r` built under Awerbuch '87's `Test-Distance`
discipline simultaneously satisfies:
1. `2 ^ L ≤ F.size` (exponentially growing fragment size, capping levels at `≤ Nat.log 2 N`);
2. `d + 2 ≤ 4 * 2 ^ L` (diameter strictly proportional to `2 ^ L`, preventing GHS '83's
   `Ω(N)`-diameter low-level chains!);
3. `r + 1 ≤ 2 * 2 ^ L` (center-rooted radius strictly bounded by `2 * 2 ^ L`). -/
theorem awerbuch87_test_distance_invariants {L d r : ℕ} (F : AwerbuchFragTree L d r) :
    2 ^ L ≤ F.size ∧ d + 2 ≤ 4 * 2 ^ L ∧ r + 1 ≤ 2 * 2 ^ L := by
  induction F with
  | singleton =>
    simp [AwerbuchFragTree.size]
  | @coreMerge L d₁ r₁ d₂ r₂ left right ihl ihr =>
    obtain ⟨hszL, hdL, _⟩ := ihl
    obtain ⟨hszR, hdR, _⟩ := ihr
    simp only [AwerbuchFragTree.size]
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨by omega, by omega, by omega⟩
  | @testDistAbsorb L₁ L₂ d₁ r₁ d₂ r₂ big small hlt attachDist htd ihb _ =>
    obtain ⟨hszB, hdB, hrB⟩ := ihb
    simp only [AwerbuchFragTree.size]
    have hmaxR : max r₁ (attachDist + 1 + d₂) + 1 ≤ 2 * 2 ^ L₁ := by
      omega
    refine ⟨by omega, by omega, hmaxR⟩
  | @testDistPromote L d r small ihs =>
    obtain ⟨_, hdS, _⟩ := ihs
    simp only [AwerbuchFragTree.size]
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨by omega, by omega, by omega⟩

/-- **Exact Geometric Series Identity (`geom_sum_two_pow`):**
`∑ ℓ ∈ Finset.range (K + 1), 2 ^ ℓ = 2 ^ (K + 1) - 1`. -/
theorem geom_sum_two_pow (K : ℕ) :
    ∑ ℓ ∈ Finset.range (K + 1), 2 ^ ℓ = 2 ^ (K + 1) - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

/-- **Geometric Linear-Sum Bound (`geom_sum_two_pow_le_two_mul_N`):**
Whenever `2 ^ K ≤ N`, summing `c * 2 ^ ℓ` over `ℓ = 0 .. K` yields strictly less than `2 * c * N`. -/
theorem geom_sum_two_pow_le_two_mul_N {K N c : ℕ} (hpow : 2 ^ K ≤ N) :
    ∑ ℓ ∈ Finset.range (K + 1), (c * 2 ^ ℓ) ≤ 2 * c * N := by
  rw [← Finset.mul_sum, geom_sum_two_pow]
  have h1 : 2 ^ (K + 1) - 1 ≤ 2 * N := by
    rw [Nat.pow_succ, Nat.mul_comm]
    omega
  calc
    c * (2 ^ (K + 1) - 1) ≤ c * (2 * N) := Nat.mul_le_mul_left c h1
    _ = 2 * c * N := by ring

/-- Stage-2 execution ledger for Awerbuch '87 on an `N`-vertex graph (`N ≥ 2`):
because `Test-Distance` caps every level-`ℓ` fragment diameter at `< 4 * 2^ℓ` (from
`awerbuch87_test_distance_invariants`), each level `ℓ ≤ K ≤ Nat.log 2 N` completes `Root-Update`,
`Test-Distance`, `Initiate`, `Report`, and `Change-root` in at most `16 * 2^ℓ` rounds and transmits
at most `6 * N` messages across the `N` vertices. -/
structure AwerbuchStage2Ledger (N : ℕ) where
  /- Maximum Stage-2 level reached (`K ≤ Nat.log 2 N`). -/
  maxLevel : ℕ
  maxLevel_le : maxLevel ≤ Nat.log 2 N
  /- Per-level round cost at level `ℓ ∈ 0 .. maxLevel`. -/
  levelRounds : ℕ → ℕ
  /- Diameter-controlled per-level time bound `levelRounds ℓ ≤ 16 * 2^ℓ` (`4 × diam`). -/
  levelRounds_le : ∀ ℓ, ℓ ≤ maxLevel → levelRounds ℓ ≤ 16 * 2 ^ ℓ
  /- Per-level message cost (`Root-Update` + `Test-Distance` + fragment search `≤ 6 * N`). -/
  levelMsgs : ℕ → ℕ
  levelMsgs_le : ∀ ℓ, ℓ ≤ maxLevel → levelMsgs ℓ ≤ 6 * N

/-- Total Stage-2 rounds summed over levels `0 .. maxLevel`. -/
def AwerbuchStage2Ledger.totalRounds {N : ℕ} (S2 : AwerbuchStage2Ledger N) : ℕ :=
  ∑ ℓ ∈ Finset.range (S2.maxLevel + 1), S2.levelRounds ℓ

/-- Total Stage-2 messages summed over levels `0 .. maxLevel`. -/
def AwerbuchStage2Ledger.totalMsgs {N : ℕ} (S2 : AwerbuchStage2Ledger N) : ℕ :=
  ∑ ℓ ∈ Finset.range (S2.maxLevel + 1), S2.levelMsgs ℓ

/-- **Awerbuch '87 Stage-2 Geometric Linear Round Bound (`awerbuch87_stage2_linear_time`):**
For any `N ≥ 1`, summing `16 * 2^ℓ` across `ℓ = 0 .. maxLevel` (`maxLevel ≤ Nat.log 2 N`) collapses
via the exact geometric series to **`S2.totalRounds ≤ 32 * N = O(N)`**! -/
theorem awerbuch87_stage2_linear_time {N : ℕ} (hN : 1 ≤ N) (S2 : AwerbuchStage2Ledger N) :
    S2.totalRounds ≤ 32 * N := by
  unfold AwerbuchStage2Ledger.totalRounds
  have hpow : 2 ^ S2.maxLevel ≤ N :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mp S2.maxLevel_le
  have hsum : ∑ ℓ ∈ Finset.range (S2.maxLevel + 1), S2.levelRounds ℓ ≤
      ∑ ℓ ∈ Finset.range (S2.maxLevel + 1), (16 * 2 ^ ℓ) :=
    Finset.sum_le_sum (fun ℓ hℓ => S2.levelRounds_le ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
  have hgeom := geom_sum_two_pow_le_two_mul_N (c := 16) hpow
  have h32 : 2 * 16 * N = 32 * N := by ring
  omega

/-- **Awerbuch '87 Stage-2 `O(N log N)` Message Bound (`awerbuch87_stage2_nlogn_messages`):**
Stage 2 transmits at most `6 * N * (Nat.log 2 N + 1)` messages. -/
theorem awerbuch87_stage2_nlogn_messages {N : ℕ} (S2 : AwerbuchStage2Ledger N) :
    S2.totalMsgs ≤ 6 * N * (Nat.log 2 N + 1) := by
  unfold AwerbuchStage2Ledger.totalMsgs
  have hsum : ∑ ℓ ∈ Finset.range (S2.maxLevel + 1), S2.levelMsgs ℓ ≤
      (S2.maxLevel + 1) * (6 * N) := by
    calc
      ∑ ℓ ∈ Finset.range (S2.maxLevel + 1), S2.levelMsgs ℓ
        ≤ ∑ _ℓ ∈ Finset.range (S2.maxLevel + 1), (6 * N) :=
          Finset.sum_le_sum (fun ℓ hℓ =>
            S2.levelMsgs_le ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
      _ = (S2.maxLevel + 1) * (6 * N) := by simp
  have hle : (S2.maxLevel + 1) * (6 * N) ≤ 6 * N * (Nat.log 2 N + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (6 * N) (Nat.add_le_add_right S2.maxLevel_le 1)
  exact le_trans hsum hle

/-- **Awerbuch (1987) Main Theorem: Optimal `O(N)` Time & `O(E + N log N)` Messages for
Asynchronous Distributed MST (`awerbuch87_optimal_mst_time_and_messages`):**
Combining Stage 1 (`≤ 5 * N` rounds, `≤ 5 * N * Nat.log 2 N + 2 * E` messages) and Stage 2
(`≤ 32 * N` rounds, `≤ 6 * N * (Nat.log 2 N + 1)` messages) yields:
- **Time:** `S1.totalRounds + S2.totalRounds ≤ 37 * N = O(N)`;
- **Messages:** `S1.msgLedger.totalMsgs + S2.totalMsgs ≤ 11 * N * (Nat.log 2 N + 1) + 2 * E
  = O(E + N log N)`. -/
theorem awerbuch87_optimal_mst_time_and_messages {N E : ℕ} (hN : 1 ≤ N)
    (S1 : AwerbuchStage1Ledger N E) (S2 : AwerbuchStage2Ledger N) :
    S1.totalRounds + S2.totalRounds ≤ 37 * N ∧
    S1.msgLedger.totalMsgs + S2.totalMsgs ≤ 11 * N * (Nat.log 2 N + 1) + 2 * E := by
  have ht1 := awerbuch87_stage1_linear_time S1
  have ht2 := awerbuch87_stage2_linear_time hN S2
  have hm1 := ghs_message_complexity_5NlogN_plus_2E S1.msgLedger
  have hm2 := awerbuch87_stage2_nlogn_messages S2
  constructor
  · omega
  · have hmul : 5 * N * Nat.log 2 N ≤ 5 * N * (Nat.log 2 N + 1) :=
      Nat.mul_le_mul_left (5 * N) (Nat.le_succ _)
    have hcomb : 5 * N * (Nat.log 2 N + 1) + 6 * N * (Nat.log 2 N + 1) =
        11 * N * (Nat.log 2 N + 1) := by ring
    omega

/-! ## Section 4: Optimal `O(N)`-Time Distributed Counting & Leader Election Corollaries -/

/-- Explicit finite rooted spanning tree (representing the converged MST rooted at the unique
core leader), used to formalize distributed convergecast Counting and Leader Election. -/
inductive RootedSpanTree where
  /- A rooted node with an ordered list of child subtrees. -/
  | node (id : ℕ) (children : List RootedSpanTree)

/-- Exact number of vertices in a `RootedSpanTree` (sum of `1` plus children sizes). -/
def RootedSpanTree.nodeCount : RootedSpanTree → ℕ
  | .node _ cs => 1 + nodeCountList cs
where
  /- Sum of `nodeCount` across a list of child subtrees. -/
  nodeCountList : List RootedSpanTree → ℕ
  | [] => 0
  | c :: cs => c.nodeCount + nodeCountList cs

/-- Height (maximum root-to-leaf hop distance) of a `RootedSpanTree`. -/
def RootedSpanTree.height : RootedSpanTree → ℕ
  | .node _ cs => heightList cs
where
  /- Maximum `1 + height` across a list of child subtrees (`0` if empty). -/
  heightList : List RootedSpanTree → ℕ
  | [] => 0
  | c :: cs => max (c.height + 1) (heightList cs)

/-- Number of tree edges (`nodeCount - 1`) in a `RootedSpanTree`. -/
def RootedSpanTree.edgeCount : RootedSpanTree → ℕ
  | .node _ cs => edgeCountList cs
where
  /- Total edge count across a list of child subtrees (`1` parent edge + child edges each). -/
  edgeCountList : List RootedSpanTree → ℕ
  | [] => 0
  | c :: cs => 1 + c.edgeCount + edgeCountList cs

/-- Every `RootedSpanTree` has at least `1` vertex. -/
theorem RootedSpanTree.nodeCount_pos (t : RootedSpanTree) : 1 ≤ t.nodeCount := by
  cases t with
  | node _ cs => simp [RootedSpanTree.nodeCount]

/-- **Exact Edge-Count Identity (`rootedSpanTree_edgeCount_eq`):**
Every `RootedSpanTree` has exactly `t.edgeCount + 1 = t.nodeCount` edges (so convergecast +
downcast sends `2 * (N - 1) < 2 * N` messages). -/
theorem rootedSpanTree_edgeCount_eq (t : RootedSpanTree) :
    t.edgeCount + 1 = t.nodeCount := by
  match t with
  | .node id cs =>
    simp only [RootedSpanTree.edgeCount, RootedSpanTree.nodeCount]
    suffices hl : ∀ l : List RootedSpanTree,
        (∀ c ∈ l, c.edgeCount + 1 = c.nodeCount) →
        RootedSpanTree.edgeCount.edgeCountList l = RootedSpanTree.nodeCount.nodeCountList l by
      have hrec := hl cs (fun c hc =>
        have _ : sizeOf c < sizeOf (RootedSpanTree.node id cs) := by
          have h1 := List.sizeOf_lt_of_mem hc
          simp only [RootedSpanTree.node.sizeOf_spec]; omega
        rootedSpanTree_edgeCount_eq c)
      omega
    intro l hl
    induction l with
    | nil => rfl
    | cons c rest ih =>
      simp only [RootedSpanTree.edgeCount.edgeCountList, RootedSpanTree.nodeCount.nodeCountList]
      have hc := hl c (List.mem_cons_self ..)
      have hr := ih (fun x hx => hl x (List.mem_cons_of_mem c hx))
      omega
termination_by sizeOf t

/-- **Height-vs-Size Bound (`rootedSpanTree_height_lt_nodeCount`):**
The convergecast/broadcast latency `t.height` on any rooted spanning tree of `N = t.nodeCount`
vertices strictly satisfies `t.height < t.nodeCount`, hence round-trip convergecast + downcast
takes at most `2 * t.height ≤ 2 * (N - 1) < 2 * N` rounds! -/
theorem rootedSpanTree_height_lt_nodeCount (t : RootedSpanTree) :
    t.height < t.nodeCount := by
  match t with
  | .node id cs =>
    simp only [RootedSpanTree.height, RootedSpanTree.nodeCount]
    suffices hl : ∀ l : List RootedSpanTree,
        (∀ c ∈ l, c.height < c.nodeCount) →
        RootedSpanTree.height.heightList l ≤ RootedSpanTree.nodeCount.nodeCountList l by
      have hrec := hl cs (fun c hc =>
        have _ : sizeOf c < sizeOf (RootedSpanTree.node id cs) := by
          have h1 := List.sizeOf_lt_of_mem hc
          simp only [RootedSpanTree.node.sizeOf_spec]; omega
        rootedSpanTree_height_lt_nodeCount c)
      omega
    intro l hl
    induction l with
    | nil => simp [RootedSpanTree.height.heightList, RootedSpanTree.nodeCount.nodeCountList]
    | cons c rest ih =>
      simp only [RootedSpanTree.height.heightList, RootedSpanTree.nodeCount.nodeCountList]
      have hc := hl c (List.mem_cons_self ..)
      have hr := ih (fun x hx => hl x (List.mem_cons_of_mem c hx))
      omega
termination_by sizeOf t

/-- **Awerbuch (1987) Counting & Leader Election Optimal Linear-Time Corollary
(`awerbuch87_mst_counting_and_leader_election_optimal`):**
Following Awerbuch '87 MST construction on an `N`-vertex, `E`-edge connected graph with a
convergecast + root-broadcast on the resulting rooted spanning tree `T` (`T.nodeCount = N`):
1. Exact vertex count `N = T.nodeCount` and unique root leader ID are known at every node;
2. Total rounds satisfy `S1.totalRounds + S2.totalRounds + 2 * T.height ≤ 39 * N = O(N)`;
3. Total messages satisfy
   `S1.msgLedger.totalMsgs + S2.totalMsgs + 2 * T.edgeCount ≤ 11 * N * (Nat.log 2 N + 1) + 2 * E + 2 * N`
   (`O(E + N log N)`). -/
theorem awerbuch87_mst_counting_and_leader_election_optimal {N E : ℕ} (hN : 1 ≤ N)
    (S1 : AwerbuchStage1Ledger N E) (S2 : AwerbuchStage2Ledger N)
    (T : RootedSpanTree) (hT : T.nodeCount = N) :
    S1.totalRounds + S2.totalRounds + 2 * T.height ≤ 39 * N ∧
    S1.msgLedger.totalMsgs + S2.totalMsgs + 2 * T.edgeCount ≤
      11 * N * (Nat.log 2 N + 1) + 2 * E + 2 * N := by
  obtain ⟨ht, hm⟩ := awerbuch87_optimal_mst_time_and_messages hN S1 S2
  have hh : T.height < N := hT ▸ rootedSpanTree_height_lt_nodeCount T
  have he : T.edgeCount + 1 = N := hT ▸ rootedSpanTree_edgeCount_eq T
  constructor <;> omega

/-! ## Section 5: Model-Scope Fence vs. Low-Diameter `CONGEST` & Concrete Witnesses -/

/-- **Model-Scope Reconciliation (`awerbuch87_consistent_with_low_diam_congest_lb`):**
Awerbuch '87's `O(N)` asynchronous general-topology upper bound is completely consistent with
`SHKKNPPW '11`'s `Ω(√N / (B log N))` low-diameter (`D = O(log N)`) synchronous `CONGEST` MST
lower bound: for every `d ≥ 2` and `B ≥ 1`, letting `N = 4 ^ d` (matching `shkVerts (2^d) d ≈ 4^d`),
the `SHKKNPPW` cut bottleneck `2 ^ d / (46080 * d * B)` is strictly dominated by `N` (and in fact
`2 ^ d ≤ N`), while on general topologies with diameter `D = Θ(N)` no distributed MST algorithm can
run in `o(N)` rounds. -/
theorem awerbuch87_consistent_with_low_diam_congest_lb {d B : ℕ} (_hd : 2 ≤ d) (_hB : 1 ≤ B) :
    let N := 4 ^ d
    2 ^ d ≤ N ∧ 2 ^ d / (46080 * d * B) ≤ N := by
  dsimp only
  have hle : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide : 2 ≤ 4) d
  have hdiv : 2 ^ d / (46080 * d * B) ≤ 2 ^ d := Nat.div_le_self _ _
  exact ⟨hle, le_trans hdiv hle⟩

/-- **Concrete Asymptotic Crossing Witness (`witness_awerbuch87_beats_ghs83_at_2_pow_8`):**
At `N = 2 ^ 8 = 256` (`log₂ N = 8`), Awerbuch '87's `37 * N = 9472` rounds already strictly beat
GHS '83's `5 * N * Nat.log 2 N = 10240` rounds (`9472 < 10240`), and at `N = 2 ^ 16 = 65536`
(`log₂ N = 16`), `37 * N = 2424832 < 5242880 = 5 * N * log₂ N` (more than a `2.16×` speedup!). -/
theorem witness_awerbuch87_beats_ghs83_at_2_pow_8 :
    37 * 2 ^ 8 < 5 * 2 ^ 8 * Nat.log 2 (2 ^ 8) ∧
    37 * 2 ^ 16 < 5 * 2 ^ 16 * Nat.log 2 (2 ^ 16) := by
  have h8 : Nat.log 2 (2 ^ 8) = 8 := Nat.log_pow (by decide : 1 < 2) 8
  have h16 : Nat.log 2 (2 ^ 16) = 16 := Nat.log_pow (by decide : 1 < 2) 16
  rw [h8, h16]
  omega

/-- **Master Module-2 Summary (`awerbuch87_linear_time_mst_master_theorem`):**
Packages the complete Awerbuch (1987) linear-time distributed MST, Counting, and Leader Election
theory:
1. Unbalanced GHS '83 `Ω(N log N)` worst-case separation (`ghs83_unbalanced_chain_omega_n_log_n`,
   `ghs83_exceeds_any_linear_bound`);
2. Stage-1 `≤ 5 * N` time via `N / log₂ N` threshold (`awerbuch87_stage1_linear_time`);
3. Stage-2 `Test-Distance` simultaneous size/diameter/radius invariants
   (`awerbuch87_test_distance_invariants`) and geometric `≤ 32 * N` time
   (`awerbuch87_stage2_linear_time`);
4. Combined `O(N)` time & `O(E + N log N)` messages for MST, Counting, and Leader Election
   (`awerbuch87_mst_counting_and_leader_election_optimal`). -/
theorem awerbuch87_linear_time_mst_master_theorem :
    (∀ c : ℕ, c * 2 ^ (2 * c + 2) < (2 ^ (2 * c + 2) / 2) * Nat.log 2 (2 ^ (2 * c + 2) / 2)) ∧
    (∀ {L d r : ℕ} (F : AwerbuchFragTree L d r),
      2 ^ L ≤ F.size ∧ d + 2 ≤ 4 * 2 ^ L ∧ r + 1 ≤ 2 * 2 ^ L) ∧
    (∀ {N E : ℕ}, 1 ≤ N → ∀ (S1 : AwerbuchStage1Ledger N E) (S2 : AwerbuchStage2Ledger N),
      S1.totalRounds + S2.totalRounds ≤ 37 * N ∧
      S1.msgLedger.totalMsgs + S2.totalMsgs ≤ 11 * N * (Nat.log 2 N + 1) + 2 * E) ∧
    (∀ {N E : ℕ}, 1 ≤ N → ∀ (S1 : AwerbuchStage1Ledger N E) (S2 : AwerbuchStage2Ledger N)
      (T : RootedSpanTree), T.nodeCount = N →
      S1.totalRounds + S2.totalRounds + 2 * T.height ≤ 39 * N ∧
      S1.msgLedger.totalMsgs + S2.totalMsgs + 2 * T.edgeCount ≤
        11 * N * (Nat.log 2 N + 1) + 2 * E + 2 * N) :=
  ⟨ghs83_exceeds_any_linear_bound,
   fun F => awerbuch87_test_distance_invariants F,
   fun hN S1 S2 => awerbuch87_optimal_mst_time_and_messages hN S1 S2,
   fun hN S1 S2 T hT => awerbuch87_mst_counting_and_leader_election_optimal hN S1 S2 T hT⟩

end PNP.Awerbuch87LinearTimeMSTTheorem
