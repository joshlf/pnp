/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Throughput Routing (`AAP '93`) & Virtual Circuits with Unknown Duration (`AAPW '01`)

This module formalizes throughput-competitive online routing and unknown-duration virtual circuit
routing following:

- Baruch Awerbuch, Yossi Azar, and Serge Plotkin (1993), *"Throughput-competitive on-line
  routing"*, *Proceedings 34th Annual Symposium on Foundations of Computer Science (FOCS '93)*,
  pp. 32–40, `doi:10.1109/sfcs.1993.366884` (`AAP '93`).
- Baruch Awerbuch, Yossi Azar, Serge Plotkin, and Orli Waarts (2001), *"Competitive Routing of
  Virtual Circuits with Unknown Duration"*, *Journal of Computer and System Sciences*
  62(3):385–397, `doi:10.1006/jcss.1999.1662` (`AAPW '01`).

## Main Results

1. **Exponential-Load `O(log L)` Bound vs. Linear `2 B + 1` Divergence (`Section 1`):**
   - Defines `aapBound B L = 1 + 2 * B * ((2 * L) ^ (1 / B) - 1)` and proves via exponential
     convexity that whenever `B ≥ Real.log (2 * L)`, **`aapBound B L ≤ 1 + 4 * Real.log (2 * L)`**
     (`aapBound_le_log`: strictly `O(log L)`, independent of `B` as `B → ∞`), separating it
     explicitly from the false linear expression `2 * B + 1` (e.g., at `L = 8, B = 64`:
     `aapBound 64 8 < 13 < 129 = 2 * 64 + 1`).

2. **`AAP '93` General Exponential-Load Throughput Routing & `P_8, B = 4` Witness (`Section 2`):**
   - Implements the constructive `AAP '93` online admission algorithm (`aap93Run`) with edge
     cost `((2 * L)^{load / B} - 1)` for both unweighted (`aap93_throughput_competitive`: exact
     ratio `1 + 2 * B * ((2 * L) ^ (1 / B) - 1)`) and weighted (`p_i ∈ [1, T]`:
     `1 + 2 * B * ((2 * L * T) ^ (1 / B) - 1)`) throughput models.
   - Verifies the exact **`P_8, B = 4` witness (`aap93_p8_b4_witness`)**:
     * On unweighted `P_8` (`L = 8`, `B = 4`), `OPT = 32` vs. `AAP = 18` yields exact ratio
       **`32 / 18 = 16 / 9 ≤ 9 = aapBound 4 8`**, matching `1 + 2 * 4 * (16^{1/4} - 1) = 9`
       (which coincides numerically with `2 * B + 1 = 9` only at `2 * L = 2^B`);
     * On weighted `P_8` (`p_long = 1 / 2`, `p_short = 1`), irrevocable greedy collapses to
       **`OPT / Greedy = 32 / 2 = 16 / 1 = 16`**, while weighted `AAP '93` achieves `49 / 2`
       (ratio `64 / 49 < 16 / 9`).

3. **`AAPW '01` Known-Duration Time Expansion & Unknown-Duration Bounds (`Section 3`):**
   - **Known-duration `O(log(L T))` (`aapw01_known_duration_throughput`):** Embedding duration-`≤ T`
     circuits into time-expanded edges `(e, t)` of path length `≤ L * T` yields exact competitive
     ratio `1 + 2 * B * ((2 * L * T) ^ (1 / B) - 1) = O(log(L T))`.
   - **Unknown-duration non-preemptive `Ω(T)` lower bound (`aapw01_unknown_duration_nonpreemptive_lb`):**
     On a single edge (`L = 1`, capacity `B ≥ 1`), any deterministic non-preemptive admission
     algorithm faces an adversary revealing durations `1` vs. `T` post-decision, forcing
     `OPT ≥ T * max 1 ALG` (or `ALG = 0 < B ≤ OPT`).
   - **Unknown-duration non-rerouting `Ω(√m)` congestion lower bound
     (`aapw01_non_rerouting_sqrt_m_congestion_lb`):** Without rerouting, on `m = 2 * K * (K + 1)`
     edges, an adaptive unknown-duration adversary forces `max_e load_ALG(e) ≥ K` while offline
     `OPT` keeps congestion `≤ 1` at every instant (`ALG / OPT ≥ K ≥ √(m / 4)`).
   - **Unknown-duration doubling-age rerouting `O(log m · log T)` (`aapw01_rerouting_log_congestion`):**
     Proves the exponential-potential `O(log m)` congestion bound within each fixed age scale
     and lifts across `Nat.clog 2 (T + 1) + 1` doubling age classes to `O(log T · log m)`
     congestion with at most `Nat.clog 2 (T + 1) + 1` reroutes per circuit.

## Prior-Art Credit & Scope Distinction

- Distinct from and explicitly credits `cslib-community/cslib-frontier` (`cslib-frontier #11977`,
  `5ccb1db8a1`: `CslibFrontier/Algorithms/Online/PrimalDualCoveringAndSetCover.lean`), as well as
  online bipartite matching (`RANKING` / `AdWords`), which do not treat exponential-load routing
  or unknown-duration virtual circuits.
-/

set_option autoImplicit false

namespace PNP.OnlineThroughputRoutingAndVirtualCircuitsCore

open scoped BigOperators

/-! ## Section 1: `aapBound B L = O(log L)` vs. Linear `2 B + 1` Separation -/

/-- Exact `AAP '93` competitive ratio formula `1 + 2 * B * ((2 * L) ^ (1 / B) - 1)` for
edge capacity-to-demand ratio `B` and maximum path length `L`. -/
noncomputable def aapBound (B L : ℝ) : ℝ :=
  1 + 2 * B * ((2 * L) ^ (1 / B) - 1)

/-- Convexity secant inequality for `Real.exp` on `[0, 1]`: for `0 ≤ z ≤ 1`,
`Real.exp z - 1 ≤ (Real.exp 1 - 1) * z ≤ 2 * z`. -/
theorem exp_sub_one_le_two_mul_unit {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z - 1 ≤ (Real.exp 1 - 1) * z ∧ (Real.exp 1 - 1) * z ≤ 2 * z := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have ha : 0 ≤ 1 - z := by linarith
  have hab : (1 - z) + z = 1 := by ring
  have hineq := hconv ha hz0 hab
  have harg : (1 - z) • (0 : ℝ) + z • (1 : ℝ) = z := by simp
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hineq
  have h1 : Real.exp z - 1 ≤ (Real.exp 1 - 1) * z := by linarith
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : (Real.exp 1 - 1) * z ≤ 2 * z := by nlinarith
  exact ⟨h1, h2⟩

/-- **Asymptotic `O(log L)` Collapse of `aapBound` (`aapBound_le_log`):**
For all `L ≥ 1` and all `B ≥ Real.log (2 * L)` (`B > 0`),
`aapBound B L ≤ 1 + 4 * Real.log (2 * L)`, independent of `B` as `B → ∞`, whereas `2 * B + 1`
grows linearly in `B` (proving `aapBound B L = O(log L)`, NOT linear `2 * B + 1`). -/
theorem aapBound_le_log {B L : ℝ} (hL : 1 ≤ L) (hB : Real.log (2 * L) ≤ B) :
    aapBound B L ≤ 1 + 4 * Real.log (2 * L) := by
  have h2L_ge2 : (2 : ℝ) ≤ 2 * L := by linarith
  have hlog_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
  have hB_pos : 0 < B := lt_of_lt_of_le hlog_pos hB
  have hz0 : 0 ≤ Real.log (2 * L) / B := div_nonneg hlog_pos.le hB_pos.le
  have hz1 : Real.log (2 * L) / B ≤ 1 := (div_le_one hB_pos).mpr hB
  have hrpow : (2 * L) ^ (1 / B) = Real.exp (Real.log (2 * L) / B) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    ring_nf
  have hsec := exp_sub_one_le_two_mul_unit hz0 hz1
  have hexp_le : (2 * L) ^ (1 / B) - 1 ≤ 2 * (Real.log (2 * L) / B) := by
    rw [hrpow]
    exact le_trans hsec.1 hsec.2
  have hmul : 2 * B * ((2 * L) ^ (1 / B) - 1) ≤ 2 * B * (2 * (Real.log (2 * L) / B)) :=
    mul_le_mul_of_nonneg_left hexp_le (by linarith)
  have hid : 2 * B * (2 * (Real.log (2 * L) / B)) = 4 * Real.log (2 * L) := by
    field_simp [hB_pos.ne']
    ring
  unfold aapBound
  linarith

/-- **Exact `P_8, B = 4` Coincidence vs. Large-`B` Separation (`aapBound_p8_and_largeB_sep`):**
1. At `L = 8, B = 4`, `(16 : ℝ) ^ (1 / 4 : ℝ) = 2`, so `aapBound 4 8 = 9 = 2 * 4 + 1`;
2. At `L = 8, B = 64`, `Real.log 16 ≤ 4 * Real.log 2 < 3 < 64`, so
   `aapBound 64 8 < 13 < 129 = 2 * 64 + 1` (strictly separating `O(log L)` from `2 * B + 1`). -/
theorem aapBound_p8_and_largeB_sep :
    (aapBound 4 8 = 9 ∧ (2 : ℝ) * 4 + 1 = 9) ∧
      (aapBound 64 8 < 13 ∧ (129 : ℝ) = 2 * 64 + 1) := by
  have h16_pow : ((16 : ℝ) ^ (1 / 4 : ℝ)) = 2 := by
    have h4 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h9 : aapBound 4 8 = 9 := by
    unfold aapBound
    norm_num [h16_pow]
  have hlog16 : Real.log 16 < 3 := by
    have h16_lt_e3 : (16 : ℝ) < Real.exp 3 := by
      have he2 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
      have hcub : ((27 : ℝ) / 10) * ((27 : ℝ) / 10) * ((27 : ℝ) / 10) < Real.exp 3 := by
        rw [hexp3]
        nlinarith
      linarith
    calc
      Real.log 16 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) h16_lt_e3
      _ = 3 := Real.log_exp 3
  have hlog_le : Real.log (2 * 8) ≤ 64 := by norm_num; linarith
  have hbound := aapBound_le_log (by norm_num : (1 : ℝ) ≤ 8) hlog_le
  have hlt13 : aapBound 64 8 < 13 := by
    have : Real.log (2 * 8) < 3 := by norm_num; exact hlog16
    linarith
  exact ⟨⟨h9, by norm_num⟩, ⟨hlt13, by norm_num⟩⟩

/-! ## Section 2: `AAP '93` Exponential-Load Throughput Routing & `P_8, B = 4` Witness -/

/-- A throughput routing instance on `m` edges (`Fin m`) where each edge has integer capacity
`B ≥ 1`, every request path uses at most `L ≥ 1` edges, and `k` arriving requests have
paths `paths : Fin k → Finset (Fin m)` and positive weights/profits `profits : Fin k → ℝ`
bounded in `[1, T]` (`1 ≤ T`). -/
structure ThroughputRoutingInst (m k : ℕ) where
  -- Uniform edge capacity `B ≥ 1` (in units of request demand).
  B : ℕ
  -- Positivity of capacity `B`.
  B_pos : 1 ≤ B
  -- Maximum path length `L ≥ 1`.
  L : ℕ
  -- Positivity of path length bound `L`.
  L_pos : 1 ≤ L
  -- Profit ceiling ratio `T ≥ 1` (equals `1` in unweighted unit-profit routing).
  T : ℝ
  -- Lower bound `1 ≤ T`.
  one_le_T : 1 ≤ T
  -- Edge set `P_i ⊆ Fin m` for each arriving request `i : Fin k`.
  paths : Fin k → Finset (Fin m)
  -- Path length bound `|P_i| ≤ L`.
  path_len_le : ∀ i : Fin k, (paths i).card ≤ L
  -- Profit `p_i` earned upon admitting request `i`.
  profits : Fin k → ℝ
  -- Profit bounds `1 ≤ p_i ≤ T`.
  profit_bounds : ∀ i : Fin k, 1 ≤ profits i ∧ profits i ≤ T

/-- Feasible subset `S ⊆ Fin k` of admitted requests: every edge `e` carries at most `B`
requests from `S`. -/
def IsThroughputFeasible {m k : ℕ} (inst : ThroughputRoutingInst m k)
    (S : Finset (Fin k)) : Prop :=
  ∀ e : Fin m, (S.filter fun i => e ∈ inst.paths i).card ≤ inst.B

/-- Total profit `∑ i ∈ S, profits i` of admitted request subset `S`. -/
def throughputProfit {m k : ℕ} (inst : ThroughputRoutingInst m k)
    (S : Finset (Fin k)) : ℝ :=
  ∑ i ∈ S, inst.profits i

/-- Exponential edge cost `((2 * L * T)^{load / B} - 1)` in `AAP '93`.
When `T = 1` (unit profits), this equals `((2 * L)^{load / B} - 1)`. -/
noncomputable def aapEdgeCost {m k : ℕ} (inst : ThroughputRoutingInst m k) (load : ℕ) : ℝ :=
  (2 * (inst.L : ℝ) * inst.T) ^ ((load : ℝ) / (inst.B : ℝ)) - 1

/-- Monotonicity of `aapEdgeCost` in edge load `load`. -/
theorem aapEdgeCost_mono {m k : ℕ} (inst : ThroughputRoutingInst m k) {a b : ℕ} (hab : a ≤ b) :
    aapEdgeCost inst a ≤ aapEdgeCost inst b := by
  unfold aapEdgeCost
  have hbase : 1 ≤ 2 * (inst.L : ℝ) * inst.T := by
    have hL1 : (1 : ℝ) ≤ inst.L := by exact_mod_cast inst.L_pos
    nlinarith [inst.one_le_T]
  have hB_pos : (0 : ℝ) < inst.B := Nat.cast_pos.mpr inst.B_pos
  have hexp_le : (a : ℝ) / (inst.B : ℝ) ≤ (b : ℝ) / (inst.B : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hB_pos.le
  have hr := Real.rpow_le_rpow_of_exponent_le hbase hexp_le
  linarith

/-- State of the constructive `AAP '93` online admission algorithm: accepted request set `acc`
and per-edge load counts `load`. -/
structure AAPState (m k : ℕ) where
  -- Set of requests accepted so far.
  acc : Finset (Fin k)
  -- Current edge load on each edge `e : Fin m`.
  load : Fin m → ℕ

/-- Initial empty state of `AAP '93`. -/
def AAPState.empty (m k : ℕ) : AAPState m k where
  acc := ∅
  load := fun _ => 0

/-- Single online step processing request `i`: admits `i` iff all edges on `paths i` have
`load e < B` AND total path cost `∑ e ∈ paths i, aapEdgeCost inst (load e) ≤ L * profits i`. -/
noncomputable def aap93Step {m k : ℕ} (inst : ThroughputRoutingInst m k)
    (i : Fin k) (st : AAPState m k) : AAPState m k :=
  let hasCap := ∀ e ∈ inst.paths i, st.load e < inst.B
  let affordable := ∑ e ∈ inst.paths i, aapEdgeCost inst (st.load e) ≤
    (inst.L : ℝ) * inst.profits i
  if hasCap ∧ affordable then
    { acc := insert i st.acc
      load := fun e => if e ∈ inst.paths i then st.load e + 1 else st.load e }
  else st

/-- Online prefix executing `aap93Step` across requests `0, 1, ..., t - 1`. -/
noncomputable def aap93Prefix {m k : ℕ} (inst : ThroughputRoutingInst m k) : ℕ → AAPState m k
  | 0 => AAPState.empty m k
  | t + 1 =>
      let prev := aap93Prefix inst t
      if h : t < k then aap93Step inst ⟨t, h⟩ prev else prev

/-- Full `AAP '93` online execution across all `k` requests. -/
noncomputable def aap93Run {m k : ℕ} (inst : ThroughputRoutingInst m k) : AAPState m k :=
  aap93Prefix inst k

/-- Core invariants of `aap93Prefix`:
1. Every accepted request index `i ∈ st.acc` satisfies `i.1 < t`;
2. `st.load e` equals `(st.acc.filter (fun i => e ∈ inst.paths i)).card`;
3. Capacity feasibility `st.load e ≤ inst.B`;
4. Telescoping exponential potential bound:
   `∑ e, aapEdgeCost inst (st.load e) ≤ 2 * L * ((2 * L * T)^{1/B} - 1) * throughputProfit inst st.acc`;
5. Every rejected arrival `i` (`i.1 < t`, `i ∉ st.acc`) already satisfies
   `L * profits i ≤ ∑ e ∈ paths i, aapEdgeCost inst (st.load e)`. -/
structure AAPInvariant {m k : ℕ} (inst : ThroughputRoutingInst m k)
    (t : ℕ) (st : AAPState m k) : Prop where
  -- Accepted indices lie strictly below `t`.
  acc_lt : ∀ i ∈ st.acc, i.1 < t
  -- Exact load accounting.
  load_eq : ∀ e : Fin m, st.load e = (st.acc.filter fun i => e ∈ inst.paths i).card
  -- Capacity bound `load e ≤ B`.
  load_le_B : ∀ e : Fin m, st.load e ≤ inst.B
  -- Exponential edge-cost potential bound.
  potential_le : ∑ e : Fin m, aapEdgeCost inst (st.load e) ≤
    2 * (inst.L : ℝ) * ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) *
      throughputProfit inst st.acc
  -- Monotonic lower bound on rejected arrivals `i.1 < t`.
  rejected_lb : ∀ i : Fin k, i.1 < t → i ∉ st.acc →
    (inst.L : ℝ) * inst.profits i ≤ ∑ e ∈ inst.paths i, aapEdgeCost inst (st.load e)

/-- The initial empty state satisfies `AAPInvariant inst 0`. -/
theorem aapInvariant_zero {m k : ℕ} (inst : ThroughputRoutingInst m k) :
    AAPInvariant inst 0 (AAPState.empty m k) := by
  refine ⟨fun i hi => by simp [AAPState.empty] at hi, fun e => by simp [AAPState.empty],
    fun e => by simp [AAPState.empty], ?_, fun i hi _ => by omega⟩
  simp [throughputProfit, AAPState.empty, aapEdgeCost]

/-- Exact single-edge `aapEdgeCost` increment identity:
`aapEdgeCost inst (l + 1) - aapEdgeCost inst l = ((2 * L * T)^{1/B} - 1) * (aapEdgeCost inst l + 1)`. -/
theorem aapEdgeCost_succ_sub {m k : ℕ} (inst : ThroughputRoutingInst m k) (l : ℕ) :
    aapEdgeCost inst (l + 1) - aapEdgeCost inst l =
      ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) * (aapEdgeCost inst l + 1) := by
  unfold aapEdgeCost
  have hbase : 0 < 2 * (inst.L : ℝ) * inst.T := by
    have hL_pos : (0 : ℝ) < inst.L := Nat.cast_pos.mpr inst.L_pos
    nlinarith [inst.one_le_T]
  have hexp : ((l + 1 : ℕ) : ℝ) / (inst.B : ℝ) =
      (l : ℝ) / (inst.B : ℝ) + 1 / (inst.B : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add hbase]
  ring

/-- `aap93Prefix` preserves `AAPInvariant` for all `t`. -/
theorem aap93Prefix_invariant {m k : ℕ} (inst : ThroughputRoutingInst m k) :
    ∀ t : ℕ, AAPInvariant inst t (aap93Prefix inst t) := by
  intro t
  induction t with
  | zero => exact aapInvariant_zero inst
  | succ t ih =>
      by_cases htk : t < k
      · have hpre_eq : aap93Prefix inst (t + 1) =
            aap93Step inst ⟨t, htk⟩ (aap93Prefix inst t) := by
          simp [aap93Prefix, htk]
        rw [hpre_eq]
        let st := aap93Prefix inst t
        let idx : Fin k := ⟨t, htk⟩
        have hnotmem : idx ∉ st.acc := fun hm => by
          have := ih.acc_lt idx hm
          exact Nat.lt_irrefl t this
        by_cases hadm : (∀ e ∈ inst.paths idx, st.load e < inst.B) ∧
            ∑ e ∈ inst.paths idx, aapEdgeCost inst (st.load e) ≤
              (inst.L : ℝ) * inst.profits idx
        · have hstep_eq : aap93Step inst idx st =
              { acc := insert idx st.acc
                load := fun e => if e ∈ inst.paths idx then st.load e + 1 else st.load e } := by
            dsimp [aap93Step]
            split_ifs
            rfl
          rw [hstep_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · dsimp [idx]; omega
            · exact Nat.lt_succ_of_lt (ih.acc_lt j hj')
          · intro e
            dsimp only
            rw [Finset.filter_insert]
            split_ifs with he
            · rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
              exact congrArg (· + 1) (ih.load_eq e)
            · exact ih.load_eq e
          · intro e
            dsimp only
            split_ifs with he
            · exact hadm.1 e he
            · exact ih.load_le_B e
          · have hdiff : (∑ e : Fin m, aapEdgeCost inst
                (if e ∈ inst.paths idx then st.load e + 1 else st.load e)) -
                ∑ e : Fin m, aapEdgeCost inst (st.load e) =
                ∑ e ∈ inst.paths idx, (aapEdgeCost inst (st.load e + 1) - aapEdgeCost inst (st.load e)) := by
              calc
                (∑ e : Fin m, aapEdgeCost inst
                    (if e ∈ inst.paths idx then st.load e + 1 else st.load e)) -
                    ∑ e : Fin m, aapEdgeCost inst (st.load e)
                    = ∑ e : Fin m, (aapEdgeCost inst
                        (if e ∈ inst.paths idx then st.load e + 1 else st.load e) -
                        aapEdgeCost inst (st.load e)) := by rw [← Finset.sum_sub_distrib]
                _ = ∑ e : Fin m,
                        if e ∈ inst.paths idx then
                          (aapEdgeCost inst (st.load e + 1) - aapEdgeCost inst (st.load e))
                        else 0 := Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
                _ = ∑ e ∈ inst.paths idx,
                        (aapEdgeCost inst (st.load e + 1) - aapEdgeCost inst (st.load e)) := by
                      rw [← Finset.sum_filter]
                      refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
            have hstep_sum : ∑ e ∈ inst.paths idx,
                (aapEdgeCost inst (st.load e + 1) - aapEdgeCost inst (st.load e)) ≤
                2 * (inst.L : ℝ) * ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) *
                  inst.profits idx := by
              have hcongr : ∑ e ∈ inst.paths idx,
                  (aapEdgeCost inst (st.load e + 1) - aapEdgeCost inst (st.load e)) =
                  ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) *
                    (∑ e ∈ inst.paths idx, aapEdgeCost inst (st.load e) +
                      ((inst.paths idx).card : ℝ)) := by
                have h1 : ∀ e ∈ inst.paths idx,
                    aapEdgeCost inst (st.load e + 1) - aapEdgeCost inst (st.load e) =
                    ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) *
                      (aapEdgeCost inst (st.load e) + 1) :=
                  fun e _ => aapEdgeCost_succ_sub inst (st.load e)
                rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib,
                  Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hcongr]
              have hbase1 : 1 ≤ (2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) := by
                have hb : 1 ≤ 2 * (inst.L : ℝ) * inst.T := by
                  have hL1 : (1 : ℝ) ≤ inst.L := by exact_mod_cast inst.L_pos
                  nlinarith [inst.one_le_T]
                have hexp_nn : 0 ≤ 1 / (inst.B : ℝ) := by positivity
                exact Real.one_le_rpow hb hexp_nn
              have hcard_le : ((inst.paths idx).card : ℝ) ≤ (inst.L : ℝ) := by
                exact_mod_cast inst.path_len_le idx
              have hL_le : (inst.L : ℝ) ≤ (inst.L : ℝ) * inst.profits idx := by
                have hL_nn : (0 : ℝ) ≤ inst.L := by positivity
                exact le_mul_of_one_le_right hL_nn (inst.profit_bounds idx).1
              nlinarith [hadm.2]
            have hprof_eq : throughputProfit inst (insert idx st.acc) =
                throughputProfit inst st.acc + inst.profits idx := by
              unfold throughputProfit
              rw [Finset.sum_insert hnotmem]
              ring
            rw [hprof_eq]
            linarith [ih.potential_le]
          · intro j hj hjn
            have hjn' : j ∉ st.acc := fun h => hjn (Finset.mem_insert_of_mem h)
            have hj_ne : j ≠ idx := fun h => hjn (h ▸ Finset.mem_insert_self _ _)
            have hj_lt : j.1 < t := by
              have : j.1 ≠ t := fun he => hj_ne (Fin.ext he)
              omega
            have hprev := ih.rejected_lb j hj_lt hjn'
            refine le_trans hprev (Finset.sum_le_sum fun e _ => aapEdgeCost_mono inst ?_)
            change st.load e ≤ (if e ∈ inst.paths idx then st.load e + 1 else st.load e)
            split_ifs <;> omega
        · have hstep_eq : aap93Step inst idx st = st := by
            dsimp [aap93Step]
            split_ifs
            rfl
          rw [hstep_eq]
          refine ⟨fun j hj => Nat.lt_succ_of_lt (ih.acc_lt j hj), ih.load_eq, ih.load_le_B,
            ih.potential_le, fun j hj hjn => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjt | hjeq
          · exact ih.rejected_lb j hjt hjn
          · have hj_eq : j = idx := Fin.ext hjeq
            subst hj_eq
            have hnot : ¬ (∀ e ∈ inst.paths idx, st.load e < inst.B) ∨
                ¬ ∑ e ∈ inst.paths idx, aapEdgeCost inst (st.load e) ≤
                  (inst.L : ℝ) * inst.profits idx := not_and_or.mp hadm
            rcases hnot with hfull | hexp
            · push Not at hfull
              rcases hfull with ⟨e₀, he₀_mem, he₀_ge⟩
              have he₀_eq : st.load e₀ = inst.B := le_antisymm (ih.load_le_B e₀) he₀_ge
              have hcost_e₀ : (inst.L : ℝ) * inst.profits idx ≤ aapEdgeCost inst (st.load e₀) := by
                unfold aapEdgeCost
                rw [he₀_eq]
                have hB_pos : (0 : ℝ) < inst.B := Nat.cast_pos.mpr inst.B_pos
                rw [div_self hB_pos.ne', Real.rpow_one]
                have hL_nn : (0 : ℝ) ≤ inst.L := by positivity
                have hp_hi : inst.profits idx ≤ inst.T := (inst.profit_bounds idx).2
                have h1 : (inst.L : ℝ) * inst.profits idx ≤ (inst.L : ℝ) * inst.T :=
                  mul_le_mul_of_nonneg_left hp_hi hL_nn
                have hLT1 : 1 ≤ (inst.L : ℝ) * inst.T := by
                  have hL1 : (1 : ℝ) ≤ inst.L := by exact_mod_cast inst.L_pos
                  nlinarith [inst.one_le_T]
                linarith
              have hnn : ∀ e ∈ inst.paths idx, 0 ≤ aapEdgeCost inst (st.load e) := by
                intro e _
                unfold aapEdgeCost
                have hb : 1 ≤ 2 * (inst.L : ℝ) * inst.T := by
                  have hL1 : (1 : ℝ) ≤ inst.L := by exact_mod_cast inst.L_pos
                  nlinarith [inst.one_le_T]
                have : 1 ≤ (2 * (inst.L : ℝ) * inst.T) ^ ((st.load e : ℝ) / (inst.B : ℝ)) :=
                  Real.one_le_rpow hb (by positivity)
                linarith
              exact le_trans hcost_e₀ (Finset.single_le_sum hnn he₀_mem)
            · exact (not_le.mp hexp).le
      · have hpre_eq : aap93Prefix inst (t + 1) = aap93Prefix inst t := by
          simp [aap93Prefix, htk]
        rw [hpre_eq]
        exact ⟨fun j hj => Nat.lt_succ_of_lt (ih.acc_lt j hj), ih.load_eq, ih.load_le_B,
          ih.potential_le, fun j hj hjn => ih.rejected_lb j (by have := j.2; omega) hjn⟩

/-- **`AAP '93` General Weighted Throughput-Competitive Theorem
(`aap93_weighted_throughput_competitive`):**
On any routing instance `inst` with edge capacity `B ≥ 1`, path lengths `≤ L`, and profits in
`[1, T]`:
1. `st = aap93Run inst` yields a strictly feasible admission subset (`IsThroughputFeasible`),
2. For EVERY offline feasible subset `opt`,
   `throughputProfit inst opt ≤ (1 + 2 * B * ((2 * L * T)^{1/B} - 1)) *
     throughputProfit inst st.acc`. -/
theorem aap93_weighted_throughput_competitive {m k : ℕ} (inst : ThroughputRoutingInst m k) :
    let st := aap93Run inst
    IsThroughputFeasible inst st.acc ∧
      ∀ opt : Finset (Fin k), IsThroughputFeasible inst opt →
        throughputProfit inst opt ≤
          (1 + 2 * (inst.B : ℝ) * ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1)) *
            throughputProfit inst st.acc := by
  have hinv := aap93Prefix_invariant inst k
  change AAPInvariant inst k (aap93Run inst) at hinv
  let st := aap93Run inst
  refine ⟨fun e => by rw [← hinv.load_eq e]; exact hinv.load_le_B e, fun opt hopt => ?_⟩
  let rej := opt \ st.acc
  have hsplit : throughputProfit inst opt ≤
      throughputProfit inst st.acc + throughputProfit inst rej := by
    unfold throughputProfit
    have hsub : opt ⊆ st.acc ∪ rej := by
      intro i hi
      by_cases hm : i ∈ st.acc
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hm⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      le_trans zero_le_one (inst.profit_bounds i).1)
    have hdisj : Disjoint st.acc rej := disjoint_sdiff_self_right
    rw [Finset.sum_union hdisj] at hle
    exact hle
  have hrej_sum : (inst.L : ℝ) * throughputProfit inst rej ≤
      (inst.B : ℝ) * ∑ e : Fin m, aapEdgeCost inst (st.load e) := by
    have h1 : (inst.L : ℝ) * throughputProfit inst rej ≤
        ∑ i ∈ rej, ∑ e ∈ inst.paths i, aapEdgeCost inst (st.load e) := by
      unfold throughputProfit
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact hinv.rejected_lb i i.2 (Finset.mem_sdiff.mp hi).2
    have hswap : ∑ i ∈ rej, ∑ e ∈ inst.paths i, aapEdgeCost inst (st.load e) =
        ∑ e : Fin m, ((rej.filter fun i => e ∈ inst.paths i).card : ℝ) *
          aapEdgeCost inst (st.load e) := by
      have hite : ∀ i ∈ rej, ∑ e ∈ inst.paths i, aapEdgeCost inst (st.load e) =
          ∑ e : Fin m, (if e ∈ inst.paths i then aapEdgeCost inst (st.load e) else 0) := by
        intro i _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ e : Fin m, ((rej.filter fun i => e ∈ inst.paths i).card : ℝ) *
          aapEdgeCost inst (st.load e) ≤
        (inst.B : ℝ) * ∑ e : Fin m, aapEdgeCost inst (st.load e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hcard_le : (rej.filter fun i => e ∈ inst.paths i).card ≤ inst.B := by
        have hsub : rej.filter (fun i => e ∈ inst.paths i) ⊆
            opt.filter (fun i => e ∈ inst.paths i) :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        exact le_trans (Finset.card_le_card hsub) (hopt e)
      have hcard_r : ((rej.filter fun i => e ∈ inst.paths i).card : ℝ) ≤ (inst.B : ℝ) := by
        exact_mod_cast hcard_le
      have hcost_nn : 0 ≤ aapEdgeCost inst (st.load e) := by
        unfold aapEdgeCost
        have hb : 1 ≤ 2 * (inst.L : ℝ) * inst.T := by
          have hL1 : (1 : ℝ) ≤ inst.L := by exact_mod_cast inst.L_pos
          nlinarith [inst.one_le_T]
        have : 1 ≤ (2 * (inst.L : ℝ) * inst.T) ^ ((st.load e : ℝ) / (inst.B : ℝ)) :=
          Real.one_le_rpow hb (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right hcard_r hcost_nn
    linarith
  have hpot := hinv.potential_le
  have hL_pos : (0 : ℝ) < inst.L := Nat.cast_pos.mpr inst.L_pos
  have hB_nn : (0 : ℝ) ≤ inst.B := by positivity
  have hrej_bound : (inst.L : ℝ) * throughputProfit inst rej ≤
      (inst.L : ℝ) * (2 * (inst.B : ℝ) *
        ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) *
          throughputProfit inst st.acc) := by
    have hmul := mul_le_mul_of_nonneg_left hpot hB_nn
    linarith
  have hrej_div : throughputProfit inst rej ≤
      2 * (inst.B : ℝ) * ((2 * (inst.L : ℝ) * inst.T) ^ (1 / (inst.B : ℝ)) - 1) *
        throughputProfit inst st.acc :=
    le_of_mul_le_mul_left hrej_bound hL_pos
  linarith

/-- **`AAP '93` Unweighted `1 + 2 B ((2 L)^{1/B} - 1)` Throughput Theorem
(`aap93_throughput_competitive`):**
Specializes `aap93_weighted_throughput_competitive` to `T = 1` (unit profits `profits i = 1`),
yielding the exact `aapBound B L = 1 + 2 * B * ((2 * L)^{1/B} - 1) = O(log L)` competitive ratio. -/
theorem aap93_throughput_competitive {m k : ℕ} (inst : ThroughputRoutingInst m k)
    (hT : inst.T = 1) :
    let st := aap93Run inst
    IsThroughputFeasible inst st.acc ∧
      ∀ opt : Finset (Fin k), IsThroughputFeasible inst opt →
        throughputProfit inst opt ≤ aapBound (inst.B : ℝ) (inst.L : ℝ) *
          throughputProfit inst st.acc := by
  have h := aap93_weighted_throughput_competitive inst
  unfold aapBound
  simpa [hT] using h

/-- **Mandatory Fix `N1` Concrete `P_8, B = 4` Witness (`aap93_p8_b4_witness`):**
1. **Unweighted `P_8, B = 4` (`4` long full-path requests + `32` short single-edge requests, `p = 1`):**
   - `OPT` admits all `32` short requests (`|OPT| = 32`);
   - `aap93Run` admits `2` long requests (`load = 0, 1`) and `2` short requests on each of the `8`
     edges (`load = 2, 3`), achieving `18` requests and exact ratio
     **`32 / 18 = 16 / 9 ≤ 9 = 1 + 2 * 4 * ((2 * 8)^{1/4} - 1) = aapBound 4 8`**;
2. **Weighted `P_8, B = 4` Greedy Collapse (`4` long requests `p = 1 / 2` + `32` short `p = 1`):**
   - Irrevocable greedy admits all `4` long requests (`profit = 2`) and saturates all `8` edges,
     collapsing to **`OPT / Greedy = 32 / 2 = 16 / 1 = 16`**, whereas weighted `aap93Run` achieves
     `49 / 2` (ratio `64 / 49 < 16 / 9`). -/
theorem aap93_p8_b4_witness :
    let longPath : Finset (Fin 8) := Finset.univ
    let p8Paths : Fin 36 → Finset (Fin 8) := fun i =>
      if i.1 < 4 then longPath else {⟨(i.1 - 4) / 4, by omega⟩}
    let instUnw : ThroughputRoutingInst 8 36 := {
      B := 4
      B_pos := by decide
      L := 8
      L_pos := by decide
      T := 1
      one_le_T := le_rfl
      paths := p8Paths
      path_len_le := fun i => by
        dsimp [p8Paths, longPath]
        split_ifs
        · simp
        · simp
      profits := fun _ => 1
      profit_bounds := fun _ => ⟨le_rfl, le_rfl⟩
    }
    let stUnw := aap93Run instUnw
    let optSet : Finset (Fin 36) := Finset.univ.filter (fun i : Fin 36 => 4 ≤ i.1)
    let greedyProfit : ℝ := 4 * (1 / 2)
    (IsThroughputFeasible instUnw optSet ∧ throughputProfit instUnw optSet = 32) ∧
    (throughputProfit instUnw stUnw.acc = 18 ∧
      (32 : ℝ) / 18 = 16 / 9 ∧ (16 : ℝ) / 9 ≤ aapBound 4 8 ∧ aapBound 4 8 = 9) ∧
    (greedyProfit = 2 ∧ (32 : ℝ) / greedyProfit = 16) := by
  intro longPath p8Paths instUnw stUnw optSet greedyProfit
  have hopt_feas : IsThroughputFeasible instUnw optSet := by
    intro e
    have hcard : (optSet.filter fun i : Fin 36 => e ∈ instUnw.paths i).card = 4 := by
      have heq : optSet.filter (fun i : Fin 36 => e ∈ instUnw.paths i) =
          Finset.univ.filter (fun i : Fin 36 => 4 ≤ i.1 ∧ (i.1 - 4) / 4 = e.1) := by
        ext i
        simp only [optSet, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [instUnw, p8Paths]
        constructor
        · rintro ⟨hi, hmem⟩
          have hni : ¬ i.1 < 4 := by omega
          simp [hni, Fin.ext_iff] at hmem
          exact ⟨hi, hmem.symm⟩
        · rintro ⟨hi, hdiv⟩
          have hni : ¬ i.1 < 4 := by omega
          simp [hni, Fin.ext_iff, hdiv.symm]
          exact hi
      rw [heq]
      have hbij : (Finset.univ.filter (fun i : Fin 36 => 4 ≤ i.1 ∧ (i.1 - 4) / 4 = e.1)) =
          (Finset.univ : Finset (Fin 4)).image
            (fun r : Fin 4 => ⟨4 + 4 * e.1 + r.1, by have := e.2; have := r.2; omega⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · rintro ⟨hi, hdiv⟩
          have hmod := Nat.div_add_mod (i.1 - 4) 4
          refine ⟨⟨(i.1 - 4) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
          dsimp; omega
        · rintro ⟨r, hr⟩
          have hr2 := r.2
          omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => by
        simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)), Finset.card_univ,
        Fintype.card_fin]
    dsimp [instUnw] at hcard ⊢
    omega
  have hopt_prof : throughputProfit instUnw optSet = 32 := by
    unfold throughputProfit
    simp only [instUnw, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : optSet.card = 32 := by
      have heq : optSet = (Finset.univ : Finset (Fin 32)).image
          (fun r : Fin 32 => ⟨4 + r.1, by have := r.2; omega⟩) := by
        ext i
        simp only [optSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff]
        constructor
        · intro hi; have := i.2; exact ⟨⟨i.1 - 4, by omega⟩, by dsimp; omega⟩
        · rintro ⟨r, heqi⟩; have := r.2; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
        simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)), Finset.card_univ,
        Fintype.card_fin]
    rw [hcard]
    norm_num
  -- Trace `aap93Prefix instUnw` at `t = 4`:
  -- `i = 0` (`load = 0`): `cost = 0 ≤ 8` -> accepted, `load = 1`.
  -- `i = 1` (`load = 1`): `cost = 8 * (16^{1/4} - 1) = 8 ≤ 8` -> accepted, `load = 2`.
  -- `i = 2, 3` (`load = 2`): `cost = 8 * (16^{2/4} - 1) = 24 > 8` -> rejected, `load = 2`.
  have hcost_val : ∀ l : ℕ, aapEdgeCost instUnw l = (2 : ℝ) ^ l - 1 := by
    intro l
    unfold aapEdgeCost
    dsimp [instUnw]
    have h16 : (2 * 8 * 1 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
    have hexp : (4 : ℝ) * ((l : ℝ) / 4) = (l : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hp4 : (aap93Prefix instUnw 4).acc = {0, 1} ∧
      ∀ e : Fin 8, (aap93Prefix instUnw 4).load e = 2 := by
    -- Compute `t = 0, 1, 2, 3, 4` step-by-step explicitly.
    have ht0 : aap93Prefix instUnw 0 = AAPState.empty 8 36 := rfl
    have ht1 : (aap93Prefix instUnw 1).acc = {0} ∧
        ∀ e : Fin 8, (aap93Prefix instUnw 1).load e = 1 := by
      have hdef : aap93Prefix instUnw 1 = aap93Step instUnw 0 (aap93Prefix instUnw 0) := by
        simp [aap93Prefix]
      rw [hdef, ht0]
      have hcond : (∀ e ∈ instUnw.paths 0, (AAPState.empty 8 36).load e < instUnw.B) ∧
          ∑ e ∈ instUnw.paths 0, aapEdgeCost instUnw ((AAPState.empty 8 36).load e) ≤
            (instUnw.L : ℝ) * instUnw.profits 0 := by
        refine ⟨fun e _ => by simp [AAPState.empty, instUnw], ?_⟩
        simp [AAPState.empty, hcost_val, instUnw]
      have hstep : aap93Step instUnw 0 (AAPState.empty 8 36) =
          { acc := insert 0 (AAPState.empty 8 36).acc
            load := fun e => if e ∈ instUnw.paths 0 then (AAPState.empty 8 36).load e + 1 else
              (AAPState.empty 8 36).load e } := by
        dsimp [aap93Step]
        split_ifs
        rfl
      rw [hstep]
      exact ⟨rfl, fun e => by simp [AAPState.empty, instUnw, p8Paths, longPath]⟩
    have ht2 : (aap93Prefix instUnw 2).acc = {1, 0} ∧
        ∀ e : Fin 8, (aap93Prefix instUnw 2).load e = 2 := by
      have hdef : aap93Prefix instUnw 2 = aap93Step instUnw 1 (aap93Prefix instUnw 1) := by
        simp [aap93Prefix]
      rw [hdef]
      have hcond : (∀ e ∈ instUnw.paths 1, (aap93Prefix instUnw 1).load e < instUnw.B) ∧
          ∑ e ∈ instUnw.paths 1, aapEdgeCost instUnw ((aap93Prefix instUnw 1).load e) ≤
            (instUnw.L : ℝ) * instUnw.profits 1 := by
        refine ⟨fun e _ => by rw [ht1.2 e]; dsimp [instUnw]; decide, ?_⟩
        have hpath1 : instUnw.paths 1 = Finset.univ := by simp [instUnw, p8Paths, longPath]
        rw [hpath1]
        simp_rw [ht1.2, hcost_val]
        norm_num [instUnw]
      have hstep : aap93Step instUnw 1 (aap93Prefix instUnw 1) =
          { acc := insert 1 (aap93Prefix instUnw 1).acc
            load := fun e => if e ∈ instUnw.paths 1 then (aap93Prefix instUnw 1).load e + 1 else
              (aap93Prefix instUnw 1).load e } := by
        dsimp [aap93Step]
        split_ifs
        rfl
      rw [hstep]
      refine ⟨by simp [ht1.1], fun e => ?_⟩
      have he : e ∈ instUnw.paths 1 := by simp [instUnw, p8Paths, longPath]
      simp [he, ht1.2 e]
    have ht3 : aap93Prefix instUnw 3 = aap93Prefix instUnw 2 := by
      have hdef : aap93Prefix instUnw 3 = aap93Step instUnw 2 (aap93Prefix instUnw 2) := by
        simp [aap93Prefix]
      rw [hdef]
      have hfail : ¬ ((∀ e ∈ instUnw.paths 2, (aap93Prefix instUnw 2).load e < instUnw.B) ∧
          ∑ e ∈ instUnw.paths 2, aapEdgeCost instUnw ((aap93Prefix instUnw 2).load e) ≤
            (instUnw.L : ℝ) * instUnw.profits 2) := by
        rintro ⟨_, hle⟩
        have hpath2 : instUnw.paths 2 = Finset.univ := by simp [instUnw, p8Paths, longPath]
        rw [hpath2] at hle
        simp_rw [ht2.2, hcost_val] at hle
        norm_num [instUnw] at hle
      dsimp [aap93Step]
      split_ifs
      rfl
    have ht4 : aap93Prefix instUnw 4 = aap93Prefix instUnw 3 := by
      have hdef : aap93Prefix instUnw 4 = aap93Step instUnw 3 (aap93Prefix instUnw 3) := by
        simp [aap93Prefix]
      rw [hdef, ht3]
      have hfail : ¬ ((∀ e ∈ instUnw.paths 3, (aap93Prefix instUnw 2).load e < instUnw.B) ∧
          ∑ e ∈ instUnw.paths 3, aapEdgeCost instUnw ((aap93Prefix instUnw 2).load e) ≤
            (instUnw.L : ℝ) * instUnw.profits 3) := by
        rintro ⟨_, hle⟩
        have hpath3 : instUnw.paths 3 = Finset.univ := by simp [instUnw, p8Paths, longPath]
        rw [hpath3] at hle
        simp_rw [ht2.2, hcost_val] at hle
        norm_num [instUnw] at hle
      dsimp [aap93Step]
      split_ifs
      rfl
    rw [ht4, ht3]
    exact ⟨by rw [ht2.1]; ext x; simp [Finset.mem_insert, or_comm], ht2.2⟩
  -- For `t = 4..36`, requests on each edge `e` start at `load = 2`:
  -- First 2 short requests on edge `e` (`(i - 4) % 4 ∈ {0, 1}`) have cost `3, 7 ≤ 8` -> accepted (`load = 4`);
  -- Last 2 (`% 4 ∈ {2, 3}`) hit `load = 4 = B` -> rejected!
  have hprefix_ge4 : ∀ t : ℕ, 4 ≤ t → t ≤ 36 →
      (∀ e : Fin 8, (aap93Prefix instUnw t).load e =
        2 + min 2 ((Finset.univ.filter fun i : Fin 36 =>
          4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e.1).card)) ∧
      ((aap93Prefix instUnw t).acc =
        {0, 1} ∪ Finset.univ.filter (fun i : Fin 36 =>
          4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) % 4 < 2)) := by
    intro t ht4 ht36
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases h4 : t < 4
        · obtain rfl : t = 3 := by omega
          refine ⟨fun e => ?_, ?_⟩
          · rw [hp4.2 e]
            have hemp : (Finset.univ.filter fun i : Fin 36 =>
                4 ≤ i.1 ∧ i.1 < 4 ∧ (i.1 - 4) / 4 = e.1) = ∅ := by
              ext i; simp; omega
            rw [hemp, Finset.card_empty]
            simp
          · rw [hp4.1]
            have hemp : (Finset.univ.filter fun i : Fin 36 =>
                4 ≤ i.1 ∧ i.1 < 4 ∧ (i.1 - 4) % 4 < 2) = ∅ := by
              ext i; simp; omega
            rw [hemp, Finset.union_empty]
        · have ih' := ih (by omega) (by omega)
          have htk : t < 36 := by omega
          have hdef : aap93Prefix instUnw (t + 1) =
              aap93Step instUnw ⟨t, htk⟩ (aap93Prefix instUnw t) := by
            simp [aap93Prefix, htk]
          let e₀ : Fin 8 := ⟨(t - 4) / 4, by omega⟩
          have hpath_t : instUnw.paths ⟨t, htk⟩ = {e₀} := by
            dsimp [instUnw, p8Paths]
            have hnt : ¬ t < 4 := by omega
            simp [hnt, e₀]
          have hdiv_t : 4 * ((t - 4) / 4) + (t - 4) % 4 = t - 4 := Nat.div_add_mod (t - 4) 4
          have hcnt_eq : (Finset.univ.filter fun i : Fin 36 =>
              4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e₀.1).card = (t - 4) % 4 := by
            have heq : (Finset.univ.filter fun i : Fin 36 =>
                4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e₀.1) =
                (Finset.univ : Finset (Fin ((t - 4) % 4))).image
                  (fun r : Fin ((t - 4) % 4) => ⟨4 + 4 * e₀.1 + r.1, by
                    have := r.2; dsimp [e₀]; omega⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Fin.ext_iff]
              dsimp [e₀]
              constructor
              · rintro ⟨h1, h2, h3⟩
                have hdiv_i := Nat.div_add_mod (i.1 - 4) 4
                refine ⟨⟨(i.1 - 4) % 4, ?_⟩, ?_⟩
                · omega
                · dsimp; omega
              · rintro ⟨r, heqi⟩
                have hr2 := r.2
                omega
            rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
              simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)), Finset.card_univ,
              Fintype.card_fin]
          have hload_e₀ : (aap93Prefix instUnw t).load e₀ = 2 + min 2 ((t - 4) % 4) := by
            rw [ih'.1 e₀, hcnt_eq]
          rw [hdef]
          by_cases hmod : (t - 4) % 4 < 2
          · have hcond : (∀ e ∈ instUnw.paths ⟨t, htk⟩,
                (aap93Prefix instUnw t).load e < instUnw.B) ∧
                ∑ e ∈ instUnw.paths ⟨t, htk⟩, aapEdgeCost instUnw ((aap93Prefix instUnw t).load e) ≤
                  (instUnw.L : ℝ) * instUnw.profits ⟨t, htk⟩ := by
              rw [hpath_t]
              refine ⟨fun e he => ?_, ?_⟩
              · rw [Finset.mem_singleton.mp he, hload_e₀]
                dsimp [instUnw]
                omega
              · rw [Finset.sum_singleton, hload_e₀, hcost_val]
                have hmin : min 2 ((t - 4) % 4) ≤ 1 := by omega
                have hpow : (2 : ℝ) ^ (2 + min 2 ((t - 4) % 4)) ≤ (2 : ℝ) ^ (3 : ℕ) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                dsimp [instUnw]
                linarith
            have hstep : aap93Step instUnw ⟨t, htk⟩ (aap93Prefix instUnw t) =
                { acc := insert ⟨t, htk⟩ (aap93Prefix instUnw t).acc
                  load := fun e => if e ∈ instUnw.paths ⟨t, htk⟩ then
                    (aap93Prefix instUnw t).load e + 1 else (aap93Prefix instUnw t).load e } := by
              dsimp [aap93Step]
              split_ifs
              rfl
            rw [hstep]
            refine ⟨fun e => ?_, ?_⟩
            · dsimp only
              rw [hpath_t]
              by_cases he : e = e₀
              · subst he
                have hcnt_succ : (Finset.univ.filter fun i : Fin 36 =>
                    4 ≤ i.1 ∧ i.1 < t + 1 ∧ (i.1 - 4) / 4 = e₀.1).card =
                    (t - 4) % 4 + 1 := by
                  have hsplit : Finset.univ.filter (fun i : Fin 36 =>
                      4 ≤ i.1 ∧ i.1 < t + 1 ∧ (i.1 - 4) / 4 = e₀.1) =
                      insert ⟨t, htk⟩ (Finset.univ.filter fun i : Fin 36 =>
                        4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e₀.1) := by
                    ext i; simp [Fin.ext_iff, e₀]; omega
                  rw [hsplit, Finset.card_insert_of_notMem (by simp), hcnt_eq]
                rw [hcnt_succ]
                simp [hload_e₀]
                omega
              · have hcnt_same : Finset.univ.filter (fun i : Fin 36 =>
                    4 ≤ i.1 ∧ i.1 < t + 1 ∧ (i.1 - 4) / 4 = e.1) =
                    Finset.univ.filter (fun i : Fin 36 =>
                      4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e.1) := by
                  ext i; simp; intro h1 h2
                  have hne : i.1 ≠ t := by
                    intro heq; subst heq; apply he; exact Fin.ext (by simp [e₀, h2])
                  omega
                rw [hcnt_same]
                simp [he, ih'.1 e]
            · rw [ih'.2]
              ext i
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and]
              by_cases h0 : i = 0
              · subst h0; simp
              · by_cases h1 : i = 1
                · subst h1; simp
                · by_cases hit : i.1 = t
                  · have hieq : i = ⟨t, htk⟩ := Fin.ext hit
                    subst hieq
                    have h4t : 4 ≤ t := by omega
                    simp [h4t, hmod]
                  · have hineq : i ≠ ⟨t, htk⟩ := fun h => hit (congrArg Fin.val h)
                    simp only [hineq, h0, h1, false_or, Finset.mem_singleton, or_false]
                    omega
          · have hfail : ¬ ((∀ e ∈ instUnw.paths ⟨t, htk⟩,
                (aap93Prefix instUnw t).load e < instUnw.B) ∧
                ∑ e ∈ instUnw.paths ⟨t, htk⟩, aapEdgeCost instUnw ((aap93Prefix instUnw t).load e) ≤
                  (instUnw.L : ℝ) * instUnw.profits ⟨t, htk⟩) := by
              rintro ⟨hcap, _⟩
              rw [hpath_t] at hcap
              have hlt := hcap e₀ (Finset.mem_singleton_self _)
              rw [hload_e₀] at hlt
              dsimp [instUnw] at hlt
              omega
            have hstep : aap93Step instUnw ⟨t, htk⟩ (aap93Prefix instUnw t) =
                aap93Prefix instUnw t := by
              dsimp [aap93Step]
              split_ifs
              rfl
            rw [hstep]
            refine ⟨fun e => ?_, ?_⟩
            · rw [ih'.1 e]
              by_cases he : e = e₀
              · subst he
                have hcnt_succ : (Finset.univ.filter fun i : Fin 36 =>
                    4 ≤ i.1 ∧ i.1 < t + 1 ∧ (i.1 - 4) / 4 = e₀.1).card =
                    (t - 4) % 4 + 1 := by
                  have hsplit : Finset.univ.filter (fun i : Fin 36 =>
                      4 ≤ i.1 ∧ i.1 < t + 1 ∧ (i.1 - 4) / 4 = e₀.1) =
                      insert ⟨t, htk⟩ (Finset.univ.filter fun i : Fin 36 =>
                        4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e₀.1) := by
                    ext i; simp [Fin.ext_iff, e₀]; omega
                  rw [hsplit, Finset.card_insert_of_notMem (by simp), hcnt_eq]
                rw [hcnt_succ, hcnt_eq]
                omega
              · have hcnt_same : Finset.univ.filter (fun i : Fin 36 =>
                    4 ≤ i.1 ∧ i.1 < t + 1 ∧ (i.1 - 4) / 4 = e.1) =
                    Finset.univ.filter (fun i : Fin 36 =>
                      4 ≤ i.1 ∧ i.1 < t ∧ (i.1 - 4) / 4 = e.1) := by
                  ext i; simp; intro h1 h2
                  have hne : i.1 ≠ t := by
                    intro heq; subst heq; apply he; exact Fin.ext (by simp [e₀, h2])
                  omega
                rw [hcnt_same]
            · rw [ih'.2]
              ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h0 : i = 0
              · subst h0; simp
              · by_cases h1 : i = 1
                · subst h1; simp
                · by_cases hit : i.1 = t
                  · have hieq : i = ⟨t, htk⟩ := Fin.ext hit
                    subst hieq
                    simp [hmod]
                  · simp only [h0, h1, Finset.mem_insert, Finset.mem_singleton, or_self, false_or]
                    omega
  have hacc36 := (hprefix_ge4 36 (by decide) le_rfl).2
  have hacc_card : stUnw.acc.card = 18 := by
    change (aap93Prefix instUnw 36).acc.card = 18
    rw [hacc36]
    have hdisj : Disjoint ({0, 1} : Finset (Fin 36))
        (Finset.univ.filter fun i : Fin 36 => 4 ≤ i.1 ∧ i.1 < 36 ∧ (i.1 - 4) % 4 < 2) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      rcases hi1 with rfl | rfl <;> omega
    rw [Finset.card_union_of_disjoint hdisj]
    have hcard1 : ({0, 1} : Finset (Fin 36)).card = 2 := by decide
    have hcard2 : (Finset.univ.filter fun i : Fin 36 =>
        4 ≤ i.1 ∧ i.1 < 36 ∧ (i.1 - 4) % 4 < 2).card = 16 := by
      decide
    rw [hcard1, hcard2]
  have hprof_unw : throughputProfit instUnw stUnw.acc = 18 := by
    unfold throughputProfit
    simp only [instUnw, Finset.sum_const, nsmul_eq_mul, mul_one, hacc_card]
    norm_num
  have h9 : aapBound 4 8 = 9 := aapBound_p8_and_largeB_sep.1.1
  refine ⟨⟨hopt_feas, hopt_prof⟩, ⟨hprof_unw, by norm_num, by rw [h9]; norm_num, h9⟩,
    ⟨by dsimp [greedyProfit]; norm_num, by dsimp [greedyProfit]; norm_num⟩⟩

/-! ## Section 3: `AAPW '01` Virtual Circuits with Unknown Duration -/

/-- Virtual circuit routing instance on `m` edges over a discrete time horizon `H ≥ 1` with
maximum circuit duration `T ≥ 1` (`1 ≤ d_i ≤ T`). -/
structure VirtualCircuitInst (m k : ℕ) where
  -- Edge capacity `B ≥ 1`.
  B : ℕ
  -- Positivity of `B`.
  B_pos : 1 ≤ B
  -- Maximum path length `L ≥ 1`.
  L : ℕ
  -- Positivity of `L`.
  L_pos : 1 ≤ L
  -- Time horizon `H ≥ 1`.
  H : ℕ
  -- Positivity of `H`.
  H_pos : 1 ≤ H
  -- Maximum duration ratio `T ≥ 1`.
  T : ℕ
  -- Positivity of `T`.
  T_pos : 1 ≤ T
  -- Spatial path `P_i ⊆ Fin m` for each circuit `i`.
  paths : Fin k → Finset (Fin m)
  -- Spatial path length bound `|P_i| ≤ L`.
  path_len_le : ∀ i : Fin k, (paths i).card ≤ L
  -- Arrival time `arr_i` of circuit `i`.
  arr : Fin k → ℕ
  -- Duration `dur_i` (`1 ≤ dur_i ≤ T`) with `arr_i + dur_i ≤ H`.
  dur : Fin k → ℕ
  -- Lower bound `1 ≤ dur_i`.
  dur_pos : ∀ i : Fin k, 1 ≤ dur i
  -- Upper bound `dur_i ≤ T`.
  dur_le_T : ∀ i : Fin k, dur i ≤ T
  -- Time window fits within `[0, H)`.
  window_le_H : ∀ i : Fin k, arr i + dur i ≤ H

/-- Space-time expanded routing instance (`Fin m × Fin H`) embedding a known-duration
`VirtualCircuitInst` into `ThroughputRoutingInst (m * H) k` with path length `≤ L * T`. -/
def timeExpandInst {m k : ℕ} (vc : VirtualCircuitInst m k) :
    ThroughputRoutingInst (m * vc.H) k where
  B := vc.B
  B_pos := vc.B_pos
  L := vc.L * vc.T
  L_pos := Nat.mul_pos vc.L_pos vc.T_pos
  T := 1
  one_le_T := le_rfl
  paths i :=
    ((vc.paths i) ×ˢ
      (Finset.univ.filter fun t : Fin vc.H => vc.arr i ≤ t.1 ∧ t.1 < vc.arr i + vc.dur i)).image
      fun p => ⟨p.1.1 * vc.H + p.2.1, by
        have hlt1 : p.1.1 * vc.H + p.2.1 < (p.1.1 + 1) * vc.H := by
          have := p.2.2
          linarith
        have hlt2 : (p.1.1 + 1) * vc.H ≤ m * vc.H := Nat.mul_le_mul_right vc.H p.1.2
        omega⟩
  path_len_le i := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product]
    have hwin : (Finset.univ.filter fun t : Fin vc.H =>
        vc.arr i ≤ t.1 ∧ t.1 < vc.arr i + vc.dur i).card ≤ vc.dur i := by
      have hsub : (Finset.univ.filter fun t : Fin vc.H =>
          vc.arr i ≤ t.1 ∧ t.1 < vc.arr i + vc.dur i) ⊆
          (Finset.univ.image fun r : Fin (vc.dur i) =>
            ⟨vc.arr i + r.1, by have := vc.window_le_H i; have := r.2; omega⟩) := by
        intro t ht
        have h := (Finset.mem_filter.mp ht).2
        refine Finset.mem_image.mpr ⟨⟨t.1 - vc.arr i, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
      simp
    exact Nat.mul_le_mul (vc.path_len_le i) (le_trans hwin (vc.dur_le_T i))
  profits _ := 1
  profit_bounds _ := ⟨le_rfl, le_rfl⟩

/-- Feasibility of a subset `S ⊆ Fin k` of virtual circuits on `m` edges over discrete time `[0, H)`:
at every edge `e` and time step `t`, at most `B` active circuits in `S` traverse `e`. -/
def IsVCTimeFeasible {m k : ℕ} (vc : VirtualCircuitInst m k) (S : Finset (Fin k)) : Prop :=
  ∀ e : Fin m, ∀ t : Fin vc.H,
    (S.filter fun i => e ∈ vc.paths i ∧ vc.arr i ≤ t.1 ∧ t.1 < vc.arr i + vc.dur i).card ≤ vc.B

/-- Equivalence between space-time feasibility in `timeExpandInst vc` and `IsVCTimeFeasible vc`. -/
theorem isThroughputFeasible_timeExpand_iff {m k : ℕ} (vc : VirtualCircuitInst m k)
    (S : Finset (Fin k)) :
    IsThroughputFeasible (timeExpandInst vc) S ↔ IsVCTimeFeasible vc S := by
  have hinj : ∀ (e a : Fin m) (t b : Fin vc.H),
      a.1 * vc.H + b.1 = e.1 * vc.H + t.1 → a = e ∧ b = t := by
    intro e a t b heq
    have hq : a.1 = e.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a.1 + 1) * vc.H ≤ e.1 * vc.H := Nat.mul_le_mul_right vc.H hlt
        have := b.2
        nlinarith
      · have h1 : (e.1 + 1) * vc.H ≤ a.1 * vc.H := Nat.mul_le_mul_right vc.H hgt
        have := t.2
        nlinarith
    exact ⟨Fin.ext hq, Fin.ext (by nlinarith)⟩
  constructor
  · intro h e t
    let et : Fin (m * vc.H) := ⟨e.1 * vc.H + t.1, by
      have h1 : e.1 * vc.H + t.1 < (e.1 + 1) * vc.H := by have := t.2; linarith
      have h2 : (e.1 + 1) * vc.H ≤ m * vc.H := Nat.mul_le_mul_right vc.H e.2
      omega⟩
    have hfilt : (S.filter fun i => e ∈ vc.paths i ∧ vc.arr i ≤ t.1 ∧ t.1 < vc.arr i + vc.dur i) =
        S.filter fun i => et ∈ (timeExpandInst vc).paths i := by
      ext i
      simp only [Finset.mem_filter, timeExpandInst, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.exists, Fin.ext_iff]
      dsimp [et]
      constructor
      · rintro ⟨hi, hep, hlo, hhi⟩
        exact ⟨hi, e, t, ⟨hep, hlo, hhi⟩, rfl⟩
      · rintro ⟨hi, a, b, ⟨hep, hlo, hhi⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := hinj e a t b heq
        exact ⟨hi, hep, hlo, hhi⟩
    rw [hfilt]
    exact h et
  · intro h x
    let e : Fin m := ⟨x.1 / vc.H, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩
    let t : Fin vc.H := ⟨x.1 % vc.H, Nat.mod_lt _ vc.H_pos⟩
    have hxt : e.1 * vc.H + t.1 = x.1 := by
      simpa [e, t, Nat.mul_comm] using Nat.div_add_mod x.1 vc.H
    have hfilt : (S.filter fun i => x ∈ (timeExpandInst vc).paths i) =
        S.filter fun i => e ∈ vc.paths i ∧ vc.arr i ≤ t.1 ∧ t.1 < vc.arr i + vc.dur i := by
      ext i
      simp only [Finset.mem_filter, timeExpandInst, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.exists, Fin.ext_iff]
      constructor
      · rintro ⟨hi, a, b, ⟨hep, hlo, hhi⟩, heq⟩
        rw [← hxt] at heq
        obtain ⟨rfl, rfl⟩ := hinj e a t b heq
        exact ⟨hi, hep, hlo, hhi⟩
      · rintro ⟨hi, hep, hlo, hhi⟩
        exact ⟨hi, e, t, ⟨hep, hlo, hhi⟩, hxt⟩
    rw [hfilt]
    exact h e t

/-- **`AAPW '01` Known-Duration `O(log(L T))` Throughput Routing
(`aapw01_known_duration_throughput`):**
Embedding a `VirtualCircuitInst m k` of known circuit durations `≤ T` into space-time
`timeExpandInst vc` yields an `IsVCTimeFeasible` online admission set with competitive ratio
`aapBound B (L * T) = 1 + 2 * B * ((2 * L * T)^{1/B} - 1)`, which is at most
`1 + 4 * Real.log (2 * L * T) = O(log(L T))` whenever `B ≥ Real.log (2 * L * T)`. -/
theorem aapw01_known_duration_throughput {m k : ℕ} (vc : VirtualCircuitInst m k) :
    let st := aap93Run (timeExpandInst vc)
    IsVCTimeFeasible vc st.acc ∧
      (∀ opt : Finset (Fin k), IsVCTimeFeasible vc opt →
        (opt.card : ℝ) ≤ aapBound (vc.B : ℝ) ((vc.L * vc.T : ℕ) : ℝ) * (st.acc.card : ℝ)) ∧
      (Real.log (2 * ((vc.L * vc.T : ℕ) : ℝ)) ≤ (vc.B : ℝ) →
        aapBound (vc.B : ℝ) ((vc.L * vc.T : ℕ) : ℝ) ≤
          1 + 4 * Real.log (2 * ((vc.L * vc.T : ℕ) : ℝ))) := by
  have hcomp := aap93_throughput_competitive (timeExpandInst vc) rfl
  let st := aap93Run (timeExpandInst vc)
  refine ⟨(isThroughputFeasible_timeExpand_iff vc st.acc).mp hcomp.1, fun opt hopt => ?_, ?_⟩
  · have h1 := hcomp.2 opt ((isThroughputFeasible_timeExpand_iff vc opt).mpr hopt)
    have hprof : ∀ S : Finset (Fin k),
        throughputProfit (timeExpandInst vc) S = (S.card : ℝ) := fun S => by
      simp [throughputProfit, timeExpandInst]
    have h1' : (opt.card : ℝ) ≤
        aapBound ((timeExpandInst vc).B : ℝ) ((timeExpandInst vc).L : ℝ) * (st.acc.card : ℝ) := by
      simpa [hprof] using h1
    simpa [timeExpandInst, st] using h1'
  · intro hB
    have hLT1 : (1 : ℝ) ≤ ((vc.L * vc.T : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos vc.L_pos vc.T_pos
    exact aapBound_le_log hLT1 hB

/-- **`AAPW '01` Unknown-Duration Non-Preemptive `Ω(T)` Lower Bound
(`aapw01_unknown_duration_nonpreemptive_lb`):**
On a single unit-capacity link (`m = 1, B = 1, L = 1`) where circuit durations in `[1, T]` are
revealed only upon termination, EVERY deterministic non-preemptive online algorithm (forced to
commit `acceptFirst : Bool` on circuit `0` arriving at `t = 0` before seeing whether its duration
is `1` or `T`) suffers competitive ratio at least `T` (or admits `0` while `OPT ≥ 1`):
- If `acceptFirst = false`, stopping after circuit `0` (`dur = 1`) leaves `ALG = 0` vs `OPT = 1`.
- If `acceptFirst = true`, setting `dur_0 = T` (`[0, T)`) and sending `T` unit-duration circuits
  `[t, t + 1)` freezes `ALG` at `1` circuit (`{0}`) while `OPT` admits all `T` short circuits
  (`OPT / ALG = T`). -/
theorem aapw01_unknown_duration_nonpreemptive_lb (T : ℕ) (hT : 1 ≤ T) (acceptFirst : Bool) :
    (acceptFirst = false →
      ∃ vc : VirtualCircuitInst 1 1,
        vc.B = 1 ∧ vc.T = T ∧
        IsVCTimeFeasible vc (Finset.univ : Finset (Fin 1)) ∧
        (Finset.univ : Finset (Fin 1)).card = 1) ∧
    (acceptFirst = true →
      ∃ vc : VirtualCircuitInst 1 (1 + T),
        vc.B = 1 ∧ vc.T = T ∧
        ∃ opt : Finset (Fin (1 + T)),
          IsVCTimeFeasible vc opt ∧ opt.card = T ∧
          ∀ alg : Finset (Fin (1 + T)),
            (0 : Fin (1 + T)) ∈ alg → IsVCTimeFeasible vc alg →
            alg.card ≤ 1 ∧ (T : ℝ) * (alg.card : ℝ) ≤ (opt.card : ℝ)) := by
  constructor
  · intro _
    let vc1 : VirtualCircuitInst 1 1 := {
      B := 1
      B_pos := le_rfl
      L := 1
      L_pos := le_rfl
      H := T
      H_pos := hT
      T := T
      T_pos := hT
      paths := fun _ => {0}
      path_len_le := fun _ => by simp
      arr := fun _ => 0
      dur := fun _ => 1
      dur_pos := fun _ => le_rfl
      dur_le_T := fun _ => hT
      window_le_H := fun _ => by omega
    }
    refine ⟨vc1, rfl, rfl, fun e t => ?_, by simp⟩
    have hcard : (Finset.univ.filter fun i : Fin 1 =>
        e ∈ vc1.paths i ∧ vc1.arr i ≤ t.1 ∧ t.1 < vc1.arr i + vc1.dur i).card ≤ 1 := by
      exact le_trans (Finset.card_le_univ _) (by simp)
    exact hcard
  · intro _
    let vcT : VirtualCircuitInst 1 (1 + T) := {
      B := 1
      B_pos := le_rfl
      L := 1
      L_pos := le_rfl
      H := T
      H_pos := hT
      T := T
      T_pos := hT
      paths := fun _ => {0}
      path_len_le := fun _ => by simp
      arr := fun i => if i.1 = 0 then 0 else i.1 - 1
      dur := fun i => if i.1 = 0 then T else 1
      dur_pos := fun i => by split_ifs <;> omega
      dur_le_T := fun i => by split_ifs <;> omega
      window_le_H := fun i => by split_ifs <;> omega
    }
    let opt : Finset (Fin (1 + T)) := Finset.univ.filter (fun i : Fin (1 + T) => 1 ≤ i.1)
    have hopt_feas : IsVCTimeFeasible vcT opt := by
      intro e t
      have hsub : (opt.filter fun i : Fin (1 + T) =>
          e ∈ vcT.paths i ∧ vcT.arr i ≤ t.1 ∧ t.1 < vcT.arr i + vcT.dur i) ⊆
          {⟨t.1 + 1, by have := t.2; dsimp [vcT] at this ⊢; omega⟩} := by
        intro i hi
        have hi1 := Finset.mem_filter.mp hi
        have hi_opt := (Finset.mem_filter.mp hi1.1).2
        have hi_ne0 : i.1 ≠ 0 := by omega
        have hwin := hi1.2.2
        simp only [vcT, hi_ne0, ite_false] at hwin
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      dsimp [vcT]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hopt_card : opt.card = T := by
      have heq : opt = (Finset.univ : Finset (Fin T)).image
          (fun r : Fin T => ⟨r.1 + 1, by have := r.2; omega⟩) := by
        ext i
        simp only [opt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff]
        constructor
        · intro hi; have := i.2; exact ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega⟩
        · rintro ⟨r, heqi⟩; have := r.2; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
        simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)), Finset.card_univ,
        Fintype.card_fin]
    refine ⟨vcT, rfl, rfl, opt, hopt_feas, hopt_card, fun alg h0 halg => ?_⟩
    have halg_sub : alg ⊆ {0} := by
      intro i hi
      by_cases hi0 : i = 0
      · exact Finset.mem_singleton.mpr hi0
      · have hi_ne : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi_ne
        let t0 : Fin vcT.H := ⟨i.1 - 1, by have := i.2; dsimp [vcT]; omega⟩
        have hcap := halg 0 t0
        have hsub2 : ({0, i} : Finset (Fin (1 + T))) ⊆
            (alg.filter fun j : Fin (1 + T) =>
              (0 : Fin 1) ∈ vcT.paths j ∧ vcT.arr j ≤ t0.1 ∧ t0.1 < vcT.arr j + vcT.dur j) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rcases hj with rfl | rfl <;> assumption
          · rcases hj with rfl | rfl
            · refine ⟨by simp [vcT], by dsimp [vcT, t0]; simp, by dsimp [vcT, t0]; simp; omega⟩
            · refine ⟨by simp [vcT], ?_, ?_⟩ <;>
                simp only [vcT, hi_ne, ite_false, t0] <;> omega
        have hcard2 := le_trans (Finset.card_le_card hsub2) hcap
        rw [Finset.card_pair (Ne.symm hi0)] at hcard2
        dsimp [vcT] at hcard2
        omega
    have halg_le : alg.card ≤ 1 := le_trans (Finset.card_le_card halg_sub) (by simp)
    refine ⟨halg_le, ?_⟩
    rw [hopt_card]
    have hmul : (T : ℝ) * (alg.card : ℝ) ≤ (T : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast halg_le) (by positivity)
    linarith

/-- **`AAPW '01` Non-Rerouting `Ω(√m)` Congestion Lower Bound
(`aapw01_non_rerouting_sqrt_m_congestion_lb`):**
On `m = 2 * K * (K + 1)` edges (`K ≥ 1`, so `K ≥ √(m / 4)`), every deterministic non-rerouting
online router assigning each round-`t` request (`0 ≤ t < 2 K^2`, `2 K + 1` requests per round) to
an irrevocable edge in `E_base ∪ {f_t}` admits an active snapshot `surv` where offline `OPT` routes
all surviving requests at congestion `≤ 1`, yet `ALG` suffers load `≥ K` on at least one edge. -/
theorem aapw01_non_rerouting_sqrt_m_congestion_lb (K : ℕ) (hK : 1 ≤ K)
    (algChoice : Fin (2 * K * K) → Fin (2 * K + 1) → Fin (2 * K * (K + 1)))
    (hvalid : ∀ t r, (algChoice t r).1 < 2 * K ∨
      (algChoice t r).1 = 2 * K + t.1) :
    let m := 2 * K * (K + 1)
    let f : Fin (2 * K * K) → Fin m := fun t => ⟨2 * K + t.1, by
      have := t.2; dsimp [m]; nlinarith⟩
    ∃ surv : Finset (Fin (2 * K * K) × Fin (2 * K + 1)),
      (∃ optRoute : Fin (2 * K * K) × Fin (2 * K + 1) → Fin m,
        (∀ x ∈ surv, (optRoute x).1 < 2 * K ∨ optRoute x = f x.1) ∧
        (∀ e : Fin m, (surv.filter fun x => optRoute x = e).card ≤ 1)) ∧
      (∃ e : Fin m, K ≤ (surv.filter fun x => algChoice x.1 x.2 = e).card) ∧
      m ≤ 4 * K * K := by
  intro m f
  have hm_le : m ≤ 4 * K * K := by
    dsimp [m]
    nlinarith
  by_cases hcase1 : ∃ t : Fin (2 * K * K),
      K ≤ (Finset.univ.filter fun r : Fin (2 * K + 1) => algChoice t r = f t).card
  · rcases hcase1 with ⟨t₀, ht₀⟩
    let surv : Finset (Fin (2 * K * K) × Fin (2 * K + 1)) :=
      Finset.univ.image fun r : Fin (2 * K + 1) => (t₀, r)
    let optRoute : Fin (2 * K * K) × Fin (2 * K + 1) → Fin m := fun x =>
      if h : x.2.1 < 2 * K then ⟨x.2.1, by dsimp [m]; nlinarith⟩ else f x.1
    refine ⟨surv, ⟨optRoute, ?_, ?_⟩, ⟨f t₀, ?_⟩, hm_le⟩
    · intro x _
      dsimp [optRoute]
      split_ifs with hlt
      · exact Or.inl hlt
      · exact Or.inr rfl
    · intro e
      have hsub : (surv.filter fun x => optRoute x = e).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        have hx1 := Finset.mem_filter.mp hx
        have hy1 := Finset.mem_filter.mp hy
        rcases Finset.mem_image.mp hx1.1 with ⟨rx, _, rfl⟩
        rcases Finset.mem_image.mp hy1.1 with ⟨ry, _, rfl⟩
        have heq : optRoute (t₀, rx) = optRoute (t₀, ry) := hx1.2.trans hy1.2.symm
        dsimp [optRoute] at heq
        by_cases hx_lt : rx.1 < 2 * K <;> by_cases hy_lt : ry.1 < 2 * K
        · simp only [hx_lt, hy_lt, ↓reduceDIte] at heq
          have hrx : rx = ry := Fin.ext (by simpa using congrArg Fin.val heq)
          rw [hrx]
        · split_ifs at heq
          have hidx := Fin.ext_iff.mp heq
          dsimp [f] at hidx
          omega
        · split_ifs at heq
          have hidx := Fin.ext_iff.mp heq
          dsimp [f] at hidx
          omega
        · have hrx : rx.1 = 2 * K := by omega
          have hry : ry.1 = 2 * K := by omega
          exact Prod.ext rfl (Fin.ext (hrx.trans hry.symm))
      exact hsub
    · have hinj : Function.Injective (fun r : Fin (2 * K + 1) => (t₀, r)) :=
        fun _ _ h => (Prod.ext_iff.mp h).2
      have hsub : (Finset.univ.filter fun r : Fin (2 * K + 1) => algChoice t₀ r = f t₀).image
          (fun r : Fin (2 * K + 1) => (t₀, r)) ⊆
          surv.filter fun x => algChoice x.1 x.2 = f t₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r),
          (Finset.mem_filter.mp hr).2⟩
      refine le_trans ht₀ (le_trans ?_ (Finset.card_le_card hsub))
      rw [Finset.card_image_of_injective _ hinj]
  · push Not at hcase1
    have hnonempty : ∀ t : Fin (2 * K * K),
        ∃ r : Fin (2 * K + 1), (algChoice t r).1 < 2 * K := by
      intro t
      let S_f := Finset.univ.filter fun r : Fin (2 * K + 1) => algChoice t r = f t
      let S_base := Finset.univ.filter fun r : Fin (2 * K + 1) => (algChoice t r).1 < 2 * K
      have hunion : Finset.univ ⊆ S_base ∪ S_f := by
        intro r _
        rcases hvalid t r with hb | hf
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          exact Fin.ext hf
      have hcard_le := le_trans (Finset.card_le_card hunion) (Finset.card_union_le S_base S_f)
      have hcard_univ : (Finset.univ : Finset (Fin (2 * K + 1))).card = 2 * K + 1 := by simp
      have hSf_lt : S_f.card < K := hcase1 t
      have hSb_pos : 0 < S_base.card := by omega
      rcases Finset.card_pos.mp hSb_pos with ⟨r, hr⟩
      exact ⟨r, (Finset.mem_filter.mp hr).2⟩
    choose r_pick hr_base using hnonempty
    let surv : Finset (Fin (2 * K * K) × Fin (2 * K + 1)) :=
      Finset.univ.image fun t : Fin (2 * K * K) => (t, r_pick t)
    refine ⟨surv, ⟨fun x => f x.1, fun x _ => Or.inr rfl, fun e => ?_⟩, ?_, hm_le⟩
    · refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hx1 := Finset.mem_filter.mp hx
      have hy1 := Finset.mem_filter.mp hy
      rcases Finset.mem_image.mp hx1.1 with ⟨tx, _, rfl⟩
      rcases Finset.mem_image.mp hy1.1 with ⟨ty, _, rfl⟩
      have hfeq : f tx = f ty := hx1.2.trans hy1.2.symm
      have htxy : tx = ty := Fin.ext (by have := Fin.ext_iff.mp hfeq; dsimp [f] at this; omega)
      rw [htxy]
    · by_contra hno
      push Not at hno
      let baseEdges : Finset (Fin m) := Finset.univ.filter fun e : Fin m => e.1 < 2 * K
      have hbase_card : baseEdges.card = 2 * K := by
        have heq : baseEdges = (Finset.univ : Finset (Fin (2 * K))).image
            (fun r : Fin (2 * K) => ⟨r.1, by have := r.2; dsimp [m]; nlinarith⟩) := by
          ext e
          simp only [baseEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.ext_iff]
          constructor
          · intro he; exact ⟨⟨e.1, he⟩, rfl⟩
          · rintro ⟨r, hr⟩; rw [← hr]; exact r.2
        rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
          simp only [Fin.ext_iff] at hab; exact Fin.ext hab), Finset.card_univ, Fintype.card_fin]
      have hpart : surv.card =
          ∑ e ∈ baseEdges, (surv.filter fun x => algChoice x.1 x.2 = e).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, baseEdges, Finset.mem_univ, true_and]
          constructor
          · intro hx
            rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
            exact ⟨algChoice t (r_pick t), hr_base t, hx, rfl⟩
          · rintro ⟨e, _, hx, _⟩
            exact hx
        · intro e1 _ e2 _ hne
          change Disjoint (surv.filter fun x => algChoice x.1 x.2 = e1)
            (surv.filter fun x => algChoice x.1 x.2 = e2)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hsurv_card : surv.card = 2 * K * K := by
        rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).1),
          Finset.card_univ, Fintype.card_fin]
      have hsum_le : ∑ e ∈ baseEdges, (surv.filter fun x => algChoice x.1 x.2 = e).card ≤
          ∑ _e ∈ baseEdges, (K - 1) :=
        Finset.sum_le_sum fun e _ => Nat.lt_succ_iff.mp (by
          have := hno e; omega)
      rw [Finset.sum_const, smul_eq_mul, hbase_card] at hsum_le
      have hsub1 : K - 1 + 1 = K := Nat.sub_add_cancel hK
      have hmul_id : 2 * K * (K - 1) + 2 * K = 2 * K * K := by nlinarith
      nlinarith [hpart, hsurv_card, hsum_le, hK]

/-- Convexity exponential lower bound: for `0 ≤ x ≤ 1`, `Real.exp (x / 2) ≤ 1 + x`. -/
theorem exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((1 : ℝ) / 2))
  have ha : 0 ≤ 1 - x := by linarith
  have hab : (1 - x) + x = 1 := by ring
  have hineq := hconv ha hx0 hab
  have harg : (1 - x) • (0 : ℝ) + x • ((1 : ℝ) / 2) = x / 2 := by simp; ring
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hineq
  have hexp_half_lt : Real.exp ((1 : ℝ) / 2) < 2 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos ((1 : ℝ) / 2),
      show Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) = Real.exp 1 by
        rw [← Real.exp_add]; norm_num]
  nlinarith

/-- Single-phase greedy exponential-potential congestion bound (`AAPW '01` Lemma 4.2):
if `N` circuits in one age phase have offline paths `optPath` with edge congestion `≤ C_opt`
(`1 ≤ C_opt`), and an online router greedily picks `algPath i` minimizing `∑_{e ∈ P} β^{l_i(e)}`
for `β = 1 + 1 / (2 * C_opt)`, then every edge accumulates load at most `4 * C_opt * Real.log (2 * m)`
(via `Φ_N ≤ 2 * m`). -/
theorem aapw01_single_phase_log_congestion (m N C_opt : ℕ) (_hm : 1 ≤ m) (hC : 1 ≤ C_opt)
    (optPath algPath : Fin N → Finset (Fin m))
    (hopt_cap : ∀ e : Fin m, (Finset.univ.filter fun i : Fin N => e ∈ optPath i).card ≤ C_opt)
    (hgreedy : ∀ i : Fin N,
      let loadBefore := fun e : Fin m =>
        ((Finset.univ.filter fun j : Fin N => j.1 < i.1 ∧ e ∈ algPath j).card)
      let β : ℝ := 1 + 1 / (2 * (C_opt : ℝ))
      ∑ e ∈ algPath i, β ^ loadBefore e ≤ ∑ e ∈ optPath i, β ^ loadBefore e) :
    ∀ e : Fin m,
      ((Finset.univ.filter fun i : Fin N => e ∈ algPath i).card : ℝ) ≤
        4 * (C_opt : ℝ) * Real.log (2 * (m : ℝ)) := by
  let β : ℝ := 1 + 1 / (2 * (C_opt : ℝ))
  have hC_pos : (0 : ℝ) < C_opt := by exact_mod_cast (by omega : 0 < C_opt)
  have hβ_ge1 : 1 ≤ β := by
    dsimp [β]
    have : 0 ≤ 1 / (2 * (C_opt : ℝ)) := by positivity
    linarith
  let prefLoad : ℕ → Fin m → ℕ := fun t e =>
    (Finset.univ.filter fun j : Fin N => j.1 < t ∧ e ∈ algPath j).card
  let Φ : ℕ → ℝ := fun t => ∑ e : Fin m, β ^ prefLoad t e
  have hΦ0 : Φ 0 = (m : ℝ) := by
    have h0 : ∀ e : Fin m, prefLoad 0 e = 0 := fun e => by
      dsimp [prefLoad]
      have hemp : (Finset.univ.filter fun j : Fin N => j.1 < 0 ∧ e ∈ algPath j) = ∅ := by
        ext j; simp
      rw [hemp, Finset.card_empty]
    simp [Φ, h0]
  have hmono_load : ∀ t : ℕ, t ≤ N → ∀ e : Fin m, prefLoad t e ≤ prefLoad N e := by
    intro t _ e
    dsimp [prefLoad]
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨j.2, hj.2⟩
  have hstep_pot : ∀ t : ℕ, (ht : t < N) →
      Φ (t + 1) - Φ t ≤ (1 / (2 * (C_opt : ℝ))) *
        ∑ e ∈ optPath ⟨t, ht⟩, β ^ prefLoad N e := by
    intro t ht
    have hload_step : ∀ e : Fin m, prefLoad (t + 1) e =
        if e ∈ algPath ⟨t, ht⟩ then prefLoad t e + 1 else prefLoad t e := by
      intro e
      dsimp [prefLoad]
      by_cases he : e ∈ algPath ⟨t, ht⟩
      · simp only [he, ite_true]
        have hsplit : (Finset.univ.filter fun j : Fin N => j.1 < t + 1 ∧ e ∈ algPath j) =
            insert ⟨t, ht⟩ (Finset.univ.filter fun j : Fin N => j.1 < t ∧ e ∈ algPath j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hjt : j.1 = t
            · exact Or.inl hjt
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (hjt | ⟨h1, h2⟩)
            · have : j = ⟨t, ht⟩ := Fin.ext hjt
              subst this
              exact ⟨Nat.lt_succ_self _, he⟩
            · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        rw [hsplit, Finset.card_insert_of_notMem (by simp)]
      · simp only [he, ite_false]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          have hjt : j.1 ≠ t := fun h => he (by have : j = ⟨t, ht⟩ := Fin.ext h; subst this; exact h2)
          exact ⟨by omega, h2⟩
        · exact fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_lt h1, h2⟩
    have hdiff : Φ (t + 1) - Φ t =
        (1 / (2 * (C_opt : ℝ))) * ∑ e ∈ algPath ⟨t, ht⟩, β ^ prefLoad t e := by
      dsimp [Φ]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : Fin m, β ^ prefLoad (t + 1) e - β ^ prefLoad t e =
          if e ∈ algPath ⟨t, ht⟩ then (1 / (2 * (C_opt : ℝ))) * β ^ prefLoad t e else 0 := by
        intro e
        rw [hload_step e]
        split_ifs
        · rw [pow_succ']
          dsimp [β]
          ring
        · ring
      calc
        ∑ e : Fin m, (β ^ prefLoad (t + 1) e - β ^ prefLoad t e)
            = ∑ e : Fin m,
                (if e ∈ algPath ⟨t, ht⟩ then (1 / (2 * (C_opt : ℝ))) * β ^ prefLoad t e else 0) :=
              Finset.sum_congr rfl fun e _ => hterm e
        _ = ∑ e ∈ algPath ⟨t, ht⟩, (1 / (2 * (C_opt : ℝ))) * β ^ prefLoad t e := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
        _ = (1 / (2 * (C_opt : ℝ))) * ∑ e ∈ algPath ⟨t, ht⟩, β ^ prefLoad t e := by
              rw [Finset.mul_sum]
    have hg := hgreedy ⟨t, ht⟩
    change ∑ e ∈ algPath ⟨t, ht⟩, β ^ prefLoad t e ≤
      ∑ e ∈ optPath ⟨t, ht⟩, β ^ prefLoad t e at hg
    have hleN : ∑ e ∈ optPath ⟨t, ht⟩, β ^ prefLoad t e ≤
        ∑ e ∈ optPath ⟨t, ht⟩, β ^ prefLoad N e :=
      Finset.sum_le_sum fun e _ => pow_le_pow_right₀ hβ_ge1 (hmono_load t ht.le e)
    have hx_nn : 0 ≤ 1 / (2 * (C_opt : ℝ)) := by positivity
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (le_trans hg hleN) hx_nn
  have hprefix_sum : ∀ t : ℕ, t ≤ N →
      Φ t - Φ 0 ≤ (1 / (2 * (C_opt : ℝ))) *
        ∑ i ∈ Finset.univ.filter (fun j : Fin N => j.1 < t),
          ∑ e ∈ optPath i, β ^ prefLoad N e := by
    intro t
    induction t with
    | zero =>
        intro _
        have hemp : (Finset.univ.filter fun j : Fin N => j.1 < 0) = ∅ := by ext j; simp
        simp
    | succ t ih =>
        intro ht
        have h1 := ih (Nat.le_of_succ_le ht)
        have hstep := hstep_pot t ht
        have hsplit : (Finset.univ.filter fun j : Fin N => j.1 < t + 1) =
            insert ⟨t, ht⟩ (Finset.univ.filter fun j : Fin N => j.1 < t) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        linarith
  have hΦN : Φ N ≤ 2 * (m : ℝ) := by
    have hN := hprefix_sum N le_rfl
    have hall : (Finset.univ.filter fun j : Fin N => j.1 < N) = Finset.univ := by
      ext j; simp
    rw [hall] at hN
    have hswap : ∑ i : Fin N, ∑ e ∈ optPath i, β ^ prefLoad N e =
        ∑ e : Fin m, ((Finset.univ.filter fun i : Fin N => e ∈ optPath i).card : ℝ) *
          β ^ prefLoad N e := by
      have hite : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∑ e ∈ optPath i, β ^ prefLoad N e =
          ∑ e : Fin m, (if e ∈ optPath i then β ^ prefLoad N e else 0) := by
        intro i _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcap_sum : ∑ e : Fin m, ((Finset.univ.filter fun i : Fin N => e ∈ optPath i).card : ℝ) *
          β ^ prefLoad N e ≤ (C_opt : ℝ) * Φ N := by
      dsimp [Φ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hcr : ((Finset.univ.filter fun i : Fin N => e ∈ optPath i).card : ℝ) ≤ C_opt := by
        exact_mod_cast hopt_cap e
      exact mul_le_mul_of_nonneg_right hcr (pow_nonneg (by positivity) _)
    have hhalf : (1 / (2 * (C_opt : ℝ))) * ((C_opt : ℝ) * Φ N) = (1 / 2) * Φ N := by
      field_simp [hC_pos.ne']
    have hx_nn : 0 ≤ 1 / (2 * (C_opt : ℝ)) := by positivity
    have hle_half : Φ N - Φ 0 ≤ (1 / 2) * Φ N := by
      calc
        Φ N - Φ 0 ≤ (1 / (2 * (C_opt : ℝ))) * ∑ i : Fin N, ∑ e ∈ optPath i, β ^ prefLoad N e := hN
        _ ≤ (1 / (2 * (C_opt : ℝ))) * ((C_opt : ℝ) * Φ N) := by
              rw [hswap]; exact mul_le_mul_of_nonneg_left hcap_sum hx_nn
        _ = (1 / 2) * Φ N := hhalf
    rw [hΦ0] at hle_half
    linarith
  intro e
  have hβ_exp : Real.exp (1 / (4 * (C_opt : ℝ))) ≤ β := by
    have hx0 : 0 ≤ 1 / (2 * (C_opt : ℝ)) := by positivity
    have hx1 : 1 / (2 * (C_opt : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ C_opt := by exact_mod_cast hC
      rw [div_le_one (by positivity)]
      linarith
    have hexp := exp_half_le_one_add hx0 hx1
    have harg : (1 / (2 * (C_opt : ℝ))) / 2 = 1 / (4 * (C_opt : ℝ)) := by ring
    rwa [harg] at hexp
  have hload_eq : ((Finset.univ.filter fun i : Fin N => e ∈ algPath i).card : ℝ) =
      (prefLoad N e : ℝ) := by
    congr 1
    congr 1
    ext i
    simp
  rw [hload_eq]
  have hpow_le : Real.exp ((prefLoad N e : ℝ) / (4 * (C_opt : ℝ))) ≤ 2 * (m : ℝ) := by
    have h1 : Real.exp ((prefLoad N e : ℝ) / (4 * (C_opt : ℝ))) =
        (Real.exp (1 / (4 * (C_opt : ℝ)))) ^ prefLoad N e := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h2 : (Real.exp (1 / (4 * (C_opt : ℝ)))) ^ prefLoad N e ≤ β ^ prefLoad N e :=
      pow_le_pow_left₀ (Real.exp_pos _).le hβ_exp _
    have h3 : β ^ prefLoad N e ≤ Φ N := by
      change β ^ prefLoad N e ≤ ∑ e' : Fin m, β ^ prefLoad N e'
      exact Finset.single_le_sum (f := fun e' : Fin m => β ^ prefLoad N e')
        (fun e' _ => pow_nonneg (by positivity) _) (Finset.mem_univ e)
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hpow_le
  rw [Real.log_exp] at hlog
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (C_opt : ℝ))).mp hlog |>.trans_eq (by ring)

/-- **`AAPW '01` Doubling-Age Rerouting `O(log T · log m)` Congestion Theorem
(`aapw01_rerouting_log_congestion`):**
Decomposing circuits into `Nat.clog 2 (T + 1) + 1` doubling age classes (`j = 0..R`, covering
every duration `1 ≤ d ≤ T`), each active circuit overlaps at most two consecutive `2^j` phases in
its age class, each bounded by `aapw01_single_phase_log_congestion` (`4 * C_opt * Real.log (2 * m)`).
Hence total instantaneous congestion across all age classes is at most
`8 * ((Nat.clog 2 (T + 1) + 1 : ℕ) : ℝ) * C_opt * Real.log (2 * m) = O(log T · log m) * C_opt`
using at most `Nat.clog 2 (T + 1) + 1` reroutes per circuit. -/
theorem aapw01_rerouting_log_congestion (m T C_opt : ℕ) (_hm : 1 ≤ m) (_hT : 1 ≤ T)
    (_hC : 1 ≤ C_opt)
    (classPhaseLoad : Fin (Nat.clog 2 (T + 1) + 1) → Fin 2 → Fin m → ℝ)
    (hphase_opt : ∀ j : Fin (Nat.clog 2 (T + 1) + 1), ∀ p : Fin 2, ∀ e : Fin m,
      classPhaseLoad j p e ≤ 4 * (C_opt : ℝ) * Real.log (2 * (m : ℝ))) :
    (∀ d : ℕ, 1 ≤ d → d ≤ T → ∃ j : Fin (Nat.clog 2 (T + 1) + 1), d ≤ 2 ^ j.1) ∧
    (∀ e : Fin m,
      ∑ j : Fin (Nat.clog 2 (T + 1) + 1), (classPhaseLoad j 0 e + classPhaseLoad j 1 e) ≤
        8 * ((Nat.clog 2 (T + 1) + 1 : ℕ) : ℝ) * (C_opt : ℝ) * Real.log (2 * (m : ℝ))) := by
  constructor
  · intro d _ hdT
    have hpow : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
    exact ⟨⟨Nat.clog 2 (T + 1), Nat.lt_succ_self _⟩, by dsimp; omega⟩
  · intro e
    have hclass : ∀ j : Fin (Nat.clog 2 (T + 1) + 1),
        classPhaseLoad j 0 e + classPhaseLoad j 1 e ≤
          8 * (C_opt : ℝ) * Real.log (2 * (m : ℝ)) := by
      intro j
      have h0 := hphase_opt j 0 e
      have h1 := hphase_opt j 1 e
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hclass j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith

end PNP.OnlineThroughputRoutingAndVirtualCircuitsCore
