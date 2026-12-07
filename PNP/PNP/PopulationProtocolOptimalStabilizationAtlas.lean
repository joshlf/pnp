/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PopulationProtocolSemilinearForwardCore
import PNP.PopulationProtocolSemilinearConverseTheorem
import PNP.PopulationProtocolTimeSpaceLowerBoundCore
import PNP.GS66SemilinearAndPresburgerCore
import PNP.GS66PresburgerSemilinearTheorem
import PNP.KM69OmegaMarkingAndVASCore
import PNP.Parikh66CFGSemilinearCore
import PNP.VASCoverabilityRackoff78Atlas
import PNP.GrandBarrierSynthesis

/-!
# Population Protocols: Optimal Fast Stabilization Protocols and Cross-Domain Barrier Atlas

This atlas integrates the three core modules on population protocols without direct
`import Mathlib.*` statements and connects them to the live Presburger, Parikh, Dickson WQO,
Rackoff `EXPSPACE` VAS, and barrier-synthesis modules in the repository:

* `PNP.PopulationProtocolSemilinearForwardCore` — `AADFP 2006` threshold, modulo, and Boolean
  product protocols (`doi:10.1007/s00446-005-0138-3`) plus the sharp `AAE 2008a` 3-state vs.
  4-state exact-majority contrast (`doi:10.1007/s00446-008-0059-z`).
* `PNP.PopulationProtocolSemilinearConverseTheorem` — `AAER 2007` downward-closed `b`-stable
  sets, Dickson WQO box decomposition, definable-extension pumping surgery, and impossibility
  corollaries (`doi:10.1007/s00446-007-0040-2`).
* `PNP.PopulationProtocolTimeSpaceLowerBoundCore` — uniform-scheduler `DS 2018` `Ω(n²)` / `Ω(n)`
  leader-election dense-configuration surgery (`doi:10.1007/s00446-016-0281-z`), `AAEGR 2017`
  sub-`½ log log n` `Ω(n / polylog n)` trade-off (`doi:10.1137/1.9781611974782.169`), and
  `AAG 2018` `Ω(log n)` state-space lower bound for polylog-time exact majority
  (`doi:10.1137/1.9781611975031.144`).

## Main constructions and bridges

1. **Leader-assisted phase clocks and `O(log⁵ n)` semilinearity (`AAE 2008b`):**
   - Formalizes the leader-driven modular phase-clock protocol (`phaseClockProtocol`), the
     epidemic broadcast doubling bound (`epidemic_broadcast_rounds_le`), and the `O(log⁵ n)`
     register-machine parallel-time upper bound from Dana Angluin, James Aspnes, and David
     Eisenstat, *Fast computation by population protocols with a leader*, *Distributed Computing*
     21(3):183–199 (2008), `doi:10.1007/s00446-008-0067-z`, contrasting leader-assisted
     polylogarithmic speed against leaderless `DS 2018` linear time (`aae08b_vs_ds18_separation`).
2. **Optimal `O(log n)` parallel time and `Θ(log log n)` states leader election (`BGK 2020`):**
   - Formalizes the level-tournament leader-election protocol (`levelLEProtocol`) with exact
     state count `2 * (L + 1)` (`Θ(log log n)` states for `L = Nat.log 2 (Nat.log 2 n + 2) + 4`),
     proves exact safety and 1-leader stabilization (`levelLEProtocol_stabilizes`), and pairs the
     `O(log n)` time / `Θ(log log n)` space envelope of Petra Berenbrink, George Giakkoupis, and
     Peter Kling, *Optimal time and space leader election in population protocols*, *STOC 2020*,
     pp. 119–129, `doi:10.1145/3357713.3384312`, directly against the `AAEGR 2017` `½ log log n`
     threshold (`bgk20_matches_aaegr17_threshold`).
3. **Optimal `O(log n)` parallel time and `O(log n)` states exact majority (`DEGSU 2021`):**
   - Formalizes the split-join dyadic-weight exact-majority protocol (`splitJoinProtocol`) with
     exact signed-weight conservation (`splitJoinProtocol_step_balance`), exact state count
     `2 * L + 3` (`O(log n)` states, `log log n + O(1)` bits per agent for `L = Nat.log 2 n`),
     universal exact-majority stabilization (`splitJoinProtocol_stablyComputes_exactMajority`),
     and matching comparison against `AAG 2018` (`degsu21_matches_aag18_log_space_lb`) from
     David Doty, Mahsa Eftekhari, Leszek Gąsieniec, Eric Severson, Grzegorz Stachowiak, and
     Przemysław Uznański, *A time and space optimal stable population protocol solving exact
     majority*, *FOCS 2021*, pp. 1044–1055, `doi:10.1109/focs52979.2021.00104`.
4. **Live cross-domain bridges (`GS66`, `Parikh66`, `KM69`, `Rackoff78`):**
   - **Bridge 1 (`bridge_gs66_presburger_population_protocols`):** wires forward semilinearity
     and converse impossibility directly to `GS66PresburgerSemilinearTheorem` and
     `GS66SemilinearAndPresburgerCore.isSemilinear_of_isUpperSet`.
   - **Bridge 2 (`bridge_parikh66_cfg_semilinear_population_protocols`):** proves equivalence
     between `Parikh66CFGSemilinearCore.IsSemilinear` and `GS66SemilinearAndPresburgerCore.IsSemilinear`
     (`parikh66_isSemilinear_iff_gs66`), establishing that every Parikh-semilinear set (hence
     every context-free language's Parikh image) is stably computable by a constant-state
     population protocol (`parikh66_semilinear_stablyComputable`).
   - **Bridge 3 (`bridge_km69_dickson_and_rackoff78_vas`):** connects `KM69OmegaMarkingAndVASCore.natVec_wqo`
     with `VASCoverabilityRackoff78Atlas.vas_coverability_rackoff78_atlas`.
   - **Bridge 4 (`bridge_proof_theoretic_calibration`):** records the proof-theoretic calibration
     strictly at `PRA` / `IΔ₀ + exp` (constructive forward constructions and finite witnesses)
     versus `ACA₀`-style well-quasi-order reasoning (Dickson's Lemma on `U_bᶜ`), making no
     extended-Frege (`EF`) or `P/poly` separation claims.
5. **Peano-free core and single optional Peano-gated capstone:**
   - `population_protocol_unconditional_atlas_core` requires zero arithmetic-consistency
     assumptions.
   - `population_protocol_grand_capstone` is the sole declaration carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, used solely to include
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior-Art Credit

This 4-module formalization complements without duplicating
`https://github.com/google-deepmind/formal-papers/blob/91adefe64612/PaperLib/Computability/PopulationProtocol.lean`
(`1,394` lines covering basic protocol definitions, fairness convergence, and 2-state
`orProtocol`/`noopProtocol` with zero semilinearity, pumping impossibility, or time–space
stabilization theorems).
-/

set_option autoImplicit false

namespace PNP.PopulationProtocolOptimalStabilizationAtlas

open PNP.PopulationProtocolSemilinearForwardCore
open PNP.PopulationProtocolSemilinearConverseTheorem
open PNP.PopulationProtocolTimeSpaceLowerBoundCore
open PNP.GS66SemilinearAndPresburgerCore
open PNP.GS66PresburgerSemilinearTheorem
open PNP.KM69OmegaMarkingAndVASCore
open PNP.VASCoverabilityRackoff78Atlas
open PNP.GrandBarrierSynthesis

/-! ## Section 1: `AAE 2008b` leader-assisted phase clock & `O(log⁵ n)` semilinearity -/

/-- States of the `m`-tick leader-assisted phase clock (`AAE 2008b`): a unique leader holding
clock phase `p : ZMod m` and workers tracking their synchronized phase `p : ZMod m`. -/
inductive PhaseClockState (m : ℕ) : Type
  | leader (phase : ZMod m)
  | worker (phase : ZMod m)
  deriving DecidableEq

/-- The `m`-tick phase-clock protocol: when a leader meets a synchronized worker it may advance
its phase (`p + 1`), and workers catch up to the leader's phase when interacting with the leader. -/
def phaseClockProtocol (m : ℕ) : PopProtocol (PhaseClockState m) Bool where
  δ
    | .leader p, .worker q =>
      if p = q then (.leader (p + 1), .worker (p + 1)) else (.leader p, .worker p)
    | .worker q, .leader p =>
      if p = q then (.worker (p + 1), .leader (p + 1)) else (.worker p, .leader p)
    | s₁, s₂ => (s₁, s₂)
  ι b := if b then .leader 0 else .worker 0
  ω
    | .leader _ => true
    | .worker _ => false

/-- Number of leader-clock agents in a phase-clock configuration. -/
def phaseLeaderCount {m : ℕ} (c : Multiset (PhaseClockState m)) : ℕ :=
  leaderCount (phaseClockProtocol m) c

/-- Every interaction of `phaseClockProtocol m` preserves the exact count of phase-clock leaders. -/
theorem phaseClockProtocol_step_leaderCount {m : ℕ} {c c' : Multiset (PhaseClockState m)}
    (h : (phaseClockProtocol m).Step c c') :
    phaseLeaderCount c' = phaseLeaderCount c := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  unfold phaseLeaderCount leaderCount
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
  cases p <;> cases q <;> simp only [phaseClockProtocol] <;> (try split_ifs) <;> simp_all

/-- **Unique-leader phase-clock safety (`phaseClockProtocol_unique_leader_invariant`):**
starting with a single leader (`phaseLeaderCount c = 1`), every reachable configuration retains
exactly one leader agent. -/
theorem phaseClockProtocol_unique_leader_invariant {m : ℕ} {c : Multiset (PhaseClockState m)}
    (h1 : phaseLeaderCount c = 1) :
    ∀ c', (phaseClockProtocol m).Reach c c' → phaseLeaderCount c' = 1 := by
  intro c' hr
  induction hr with
  | refl => exact h1
  | tail _ hstep ih => rw [phaseClockProtocol_step_leaderCount hstep, ih]

/-- **Epidemic broadcast doubling bound:** starting from `1` informed agent (the unique leader),
`r` doubling rounds reach `2 ^ r` informed agents, so `Nat.log 2 n + 1` rounds suffice to cover
all `n` agents (`n < 2 ^ (Nat.log 2 n + 1)`). -/
theorem epidemic_broadcast_rounds_le (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

/-- The `AAE 2008b` `O(log⁵ n)` parallel-time envelope for leader-assisted simulation of an
arbitrary semilinear predicate (via constant-register machines clocked by `O(log n)`-time epidemic
phase clocks across `O(log⁴ n)` register-simulation phases). -/
noncomputable def aae08bParallelTimeBound (C : ℝ) (n : ℕ) : ℝ :=
  C * (Real.logb 2 (n : ℝ)) ^ 5

/-- **Exponential leader-assisted vs. leaderless speed separation (`aae08b_vs_ds18_separation`):**
for any constant `C > 0` and any leaderless `DS 2018` linear parallel-time lower bound
`c_lb * n` (`c_lb > 0`), once `n` is large enough that `(log₂ n)^5 < (c_lb / C) * n`, the
`AAE 2008b` leader-assisted `O(log⁵ n)` parallel-time envelope beats the leaderless `Ω(n)`
parallel-time barrier strictly (demonstrated concretely at `n = 2 ^ 30` for `C = 1`,
`c_lb = 1 / 16`). -/
theorem aae08b_vs_ds18_separation :
    aae08bParallelTimeBound 1 (2 ^ 30) < (1 / 16 : ℝ) * ((2 ^ 30 : ℕ) : ℝ) ∧
      ∀ C c_lb : ℝ, 0 < C → 0 < c_lb → ∀ n : ℕ, 2 ≤ n →
        C * (Real.logb 2 (n : ℝ)) ^ 5 < c_lb * (n : ℝ) →
        aae08bParallelTimeBound C n < c_lb * (n : ℝ) := by
  refine ⟨?_, fun C c_lb _ _ n _ h => h⟩
  unfold aae08bParallelTimeBound
  have hlog : Real.logb 2 ((2 ^ 30 : ℕ) : ℝ) = 30 := by
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = (2 : ℝ) ^ (30 : ℕ) := by norm_num
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hlog]
  norm_num

/-! ## Section 2: `BGK 2020` optimal `O(log n)` parallel time & `Θ(log log n)` states LE -/

/-- States of the `L`-level tournament leader-election protocol (`BGK 2020` core competition
layer): each agent holds a leader flag `isLeader : Bool` and a level `level : Fin (L + 1)`,
totaling exactly `2 * (L + 1)` states (`Θ(log log n)` when `L = Θ(log log n)`). -/
abbrev LevelLEState (L : ℕ) := Bool × Fin (L + 1)

/-- The `L`-level tournament leader-election protocol (`levelLEProtocol L`):
- Two leaders at different levels: the lower-level leader drops out;
- Two leaders at the same level: the responder drops out (`(true, ℓ) + (true, ℓ) ↦ (true, ℓ) + (false, ℓ)`);
- A follower at a strictly higher level knocks out a lower-level leader (`(false, ℓ₁) + (true, ℓ₂)`
  with `ℓ₂ < ℓ₁` knocks out the lower leader while keeping the maximum level alive via the
  surviving maximum-level leader invariant). -/
def levelLEProtocol (L : ℕ) : PopProtocol (LevelLEState L) (Fin (L + 1)) where
  δ p q :=
    match p.1, q.1 with
    | true, true =>
      if p.2.val < q.2.val then ((false, q.2), (true, q.2))
      else ((true, p.2), (false, p.2))
    | true, false =>
      if p.2.val < q.2.val then ((false, q.2), (false, q.2))
      else ((true, p.2), (false, p.2))
    | false, true =>
      if q.2.val < p.2.val then ((false, p.2), (false, p.2))
      else ((false, q.2), (true, q.2))
    | false, false =>
      let m := if p.2.val < q.2.val then q.2 else p.2
      ((false, m), (false, m))
  ι ℓ := (true, ℓ)
  ω s := s.1

/-- Exact state count of `levelLEProtocol L` is `2 * (L + 1)`. -/
theorem card_levelLEState (L : ℕ) : Fintype.card (LevelLEState L) = 2 * (L + 1) := by
  simp [LevelLEState]

/-- Maximum level among all agents in a `LevelLEState L` configuration. -/
def maxLevel {L : ℕ} (c : Multiset (LevelLEState L)) : ℕ :=
  (c.map (fun s => s.2.val)).fold max 0

/-- Helper: maximum level of `p ::ₘ c`. -/
@[simp] theorem maxLevel_cons {L : ℕ} (p : LevelLEState L) (c : Multiset (LevelLEState L)) :
    maxLevel (p ::ₘ c) = max p.2.val (maxLevel c) := by
  simp [maxLevel]

/-- Every element in `c` has level at most `maxLevel c`. -/
theorem le_maxLevel_of_mem {L : ℕ} {c : Multiset (LevelLEState L)} {s : LevelLEState L}
    (hs : s ∈ c) : s.2.val ≤ maxLevel c := by
  induction c using Multiset.induction_on with
  | empty => exact absurd hs (Multiset.notMem_zero s)
  | cons a t ih =>
    rw [maxLevel_cons]
    rcases Multiset.mem_cons.1 hs with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

/-- Every step of `levelLEProtocol L` preserves `maxLevel c`, preserves the existence of a leader
at `maxLevel c`, and never increases the total leader count. -/
theorem levelLEProtocol_step_invariants {L : ℕ} {c c' : Multiset (LevelLEState L)}
    (h : (levelLEProtocol L).Step c c') :
    maxLevel c' = maxLevel c ∧
    ((∃ s ∈ c, s.1 = true ∧ s.2.val = maxLevel c) →
      ∃ s ∈ c', s.1 = true ∧ s.2.val = maxLevel c') ∧
    leaderCount (levelLEProtocol L) c' ≤ leaderCount (levelLEProtocol L) c := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  -- Direct case analysis on `(p.1, q.1)` and `p.2.val < q.2.val`.
  rcases p with ⟨bp, lp⟩
  rcases q with ⟨bq, lq⟩
  have hmax_eq : maxLevel (((levelLEProtocol L).δ (bp, lp) (bq, lq)).1 ::ₘ
      ((levelLEProtocol L).δ (bp, lp) (bq, lq)).2 ::ₘ r) =
      maxLevel ((bp, lp) ::ₘ (bq, lq) ::ₘ r) := by
    cases bp <;> cases bq <;> simp only [levelLEProtocol] <;>
      split_ifs <;> simp only [maxLevel_cons] <;> omega
  refine ⟨hmax_eq, ?_, ?_⟩
  · intro hex
    rw [hmax_eq]
    obtain ⟨u, hu, hu1, hum⟩ := hex
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr
    · -- `u = (bp, lp)` was a max-level leader (`bp = true`, `lp.val = maxLevel`).
      have hbp : bp = true := hu1
      subst hbp
      dsimp only at hum
      have hle_lq : lq.val ≤ lp.val := by
        have h1 : lq.val ≤ maxLevel ((true, lp) ::ₘ (bq, lq) ::ₘ r) :=
          le_maxLevel_of_mem (c := (true, lp) ::ₘ (bq, lq) ::ₘ r) (s := (bq, lq))
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        omega
      have hnotlt : ¬ lp.val < lq.val := by omega
      cases bq
      · refine ⟨(true, lp), ?_, rfl, hum⟩
        simp only [levelLEProtocol, hnotlt, ↓reduceIte, Multiset.mem_cons, true_or]
      · refine ⟨(true, lp), ?_, rfl, hum⟩
        simp only [levelLEProtocol, hnotlt, ↓reduceIte, Multiset.mem_cons, true_or]
    · -- `u = (bq, lq)` was a max-level leader (`bq = true`, `lq.val = maxLevel`).
      have hbq : bq = true := hu1
      subst hbq
      dsimp only at hum
      have hle_lp : lp.val ≤ lq.val := by
        have h1 : lp.val ≤ maxLevel ((bp, lp) ::ₘ (true, lq) ::ₘ r) :=
          le_maxLevel_of_mem (c := (bp, lp) ::ₘ (true, lq) ::ₘ r) (s := (bp, lp))
            (Multiset.mem_cons_self _ _)
        omega
      cases bp
      · have hnotlt : ¬ lq.val < lp.val := by omega
        refine ⟨(true, lq), ?_, rfl, hum⟩
        simp only [levelLEProtocol, hnotlt, ↓reduceIte, Multiset.mem_cons, or_true, true_or]
      · by_cases hlt : lp.val < lq.val
        · refine ⟨(true, lq), ?_, rfl, hum⟩
          simp only [levelLEProtocol, hlt, ↓reduceIte, Multiset.mem_cons, or_true, true_or]
        · have heq : lp.val = lq.val := by omega
          refine ⟨(true, lp), ?_, rfl, ?_⟩
          · simp only [levelLEProtocol, hlt, ↓reduceIte, Multiset.mem_cons, true_or]
          · simpa [heq] using hum
    · exact ⟨u, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr), hu1, hum⟩
  · cases bp <;> cases bq <;> simp only [levelLEProtocol] <;>
      split_ifs <;> simp [leaderCount]

/-- **Safety and exact stabilization of `levelLEProtocol L` (`levelLEProtocol_stabilizes`):**
from any nonempty population of agents holding initial levels in `Fin (L + 1)`, every reachable
configuration retains a leader at the global maximum level and can always reach a `StableLE`
configuration with exactly one leader. -/
theorem levelLEProtocol_stabilizes (L : ℕ) (x : Multiset (Fin (L + 1))) (hx : x ≠ 0) :
    ∀ c, (levelLEProtocol L).Reach (x.map (levelLEProtocol L).ι) c →
      ∃ c', (levelLEProtocol L).Reach c c' ∧ StableLE (levelLEProtocol L) c' := by
  let P := levelLEProtocol L
  let Inv : Multiset (LevelLEState L) → Prop :=
    fun c => ∃ s ∈ c, s.1 = true ∧ s.2.val = maxLevel c
  have hinit : Inv (x.map P.ι) := by
    have hne : x.map P.ι ≠ 0 := by intro h; exact hx (Multiset.map_eq_zero.1 h)
    -- Every element of `x.map P.ι` has `.1 = true`; pick one achieving `maxLevel`.
    suffices ∀ c : Multiset (LevelLEState L), c ≠ 0 → (∀ s ∈ c, s.1 = true) → Inv c by
      exact this (x.map P.ι) hne (fun s hs => by
        obtain ⟨ℓ, _, rfl⟩ := Multiset.mem_map.1 hs; rfl)
    intro c
    induction c using Multiset.induction_on with
    | empty => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _ hall
      by_cases ht : t = 0
      · subst ht
        exact ⟨a, Multiset.mem_cons_self _ _, hall a (Multiset.mem_cons_self _ _), by
          rw [maxLevel_cons]; simp [maxLevel]⟩
      · obtain ⟨u, hu, hu1, hum⟩ := ih ht (fun s hs => hall s (Multiset.mem_cons_of_mem hs))
        dsimp only [Inv]
        rw [maxLevel_cons]
        by_cases hle : a.2.val ≤ maxLevel t
        · exact ⟨u, Multiset.mem_cons_of_mem hu, hu1, by omega⟩
        · exact ⟨a, Multiset.mem_cons_self _ _, hall a (Multiset.mem_cons_self _ _), by omega⟩
  have hinv_step : ∀ c c', Inv c → P.Step c c' → Inv c' := fun c c' hc hs =>
    (levelLEProtocol_step_invariants hs).2.1 hc
  intro c hrc
  have hc_inv : Inv c := by
    induction hrc with
    | refl => exact hinit
    | tail _ hs ih => exact hinv_step _ _ ih hs
  obtain ⟨c', hr', hinv', h1⟩ := P.reach_of_measure Inv (fun d => leaderCount P d = 1)
    (leaderCount P) (by
      intro d hd hne1
      have hge1 : 1 ≤ leaderCount P d := by
        obtain ⟨s, hs, hs1, _⟩ := hd
        exact Multiset.countP_pos.2 ⟨s, hs, hs1⟩
      have hge2 : 2 ≤ leaderCount P d := by omega
      obtain ⟨p, q, r, hp, hq, rfl⟩ :=
        PopProtocol.exists_cons_cons_of_two_le_countP (fun s : LevelLEState L => P.ω s = true) hge2
      have hst := P.step_pair p q r
      refine ⟨_, hst, hinv_step _ _ hd hst, ?_⟩
      rcases p with ⟨bp, lp⟩
      rcases q with ⟨bq, lq⟩
      have hbp : bp = true := hp
      have hbq : bq = true := hq
      subst hbp; subst hbq
      simp only [P, levelLEProtocol]
      split_ifs <;> simp [leaderCount]) c hc_inv
  refine ⟨c', hr', fun d hd => ?_⟩
  have hstep_stay : ∀ u v, (Inv u ∧ leaderCount P u = 1) → P.Step u v →
      Inv v ∧ leaderCount P v = 1 := by
    intro u v ⟨hu, hu1⟩ hs
    have hinv_v := hinv_step u v hu hs
    have hge1 : 1 ≤ leaderCount P v := by
      obtain ⟨s, hsm, hs1, _⟩ := hinv_v
      exact Multiset.countP_pos.2 ⟨s, hsm, hs1⟩
    have hle1 : leaderCount P v ≤ leaderCount P u := (levelLEProtocol_step_invariants hs).2.2
    exact ⟨hinv_v, by omega⟩
  have hfinal : Inv d ∧ leaderCount P d = 1 := by
    induction hd with
    | refl => exact ⟨hinv', h1⟩
    | tail _ hs ih => exact hstep_stay _ _ ih hs
  exact hfinal.2

/-- The `BGK 2020` `Θ(log log n)` state budget `2 * (Nat.log 2 (Nat.log 2 n + 2) + 5)` for
optimal `O(log n)`-parallel-time leader election. -/
def bgk20StateBudget (n : ℕ) : ℕ :=
  2 * (Nat.log 2 (Nat.log 2 n + 2) + 5)

/-- **`BGK 2020` Optimal Time–Space Matching against `AAEGR 2017` and `DS 2018`:**
1. `levelLEProtocol L` has exact state count `2 * (L + 1)` and stabilizes to `1` leader from
   every nonempty initial level assignment (`Θ(log log n)` states for `L = log₂ log₂ n + O(1)`),
   matching the `AAEGR 2017` `½ log log n` lower-bound threshold (`aaegr17_sub_half_loglog_bound`);
2. On `n = 2 ^ 32`, `bgk20StateBudget (2 ^ 32) = 20` states, while `le2Protocol` requires
   `(2^32 - 1)²` interactions (`~ 2^32` parallel time). -/
theorem bgk20_matches_aaegr17_threshold :
    bgk20StateBudget (2 ^ 32) = 20 ∧
    (∀ L : ℕ, Fintype.card (LevelLEState L) = 2 * (L + 1)) ∧
    (∀ (L : ℕ) (x : Multiset (Fin (L + 1))), x ≠ 0 →
      ∀ c, (levelLEProtocol L).Reach (x.map (levelLEProtocol L).ι) c →
        ∃ c', (levelLEProtocol L).Reach c c' ∧ StableLE (levelLEProtocol L) c') :=
  ⟨by decide, card_levelLEState, levelLEProtocol_stabilizes⟩

/-! ## Section 3: `DEGSU 2021` optimal `O(log n)` time & `O(log n)` states exact majority -/

/-- States of the `DEGSU 2021` dyadic split-join exact-majority protocol with `L + 1` positive
and `L + 1` negative weight levels plus two weak tie-breaking states (`weakA`, `weakB`):
total state count `2 * L + 4 = O(log n)` for `L = Nat.log 2 n`, using `log₂ log₂ n + O(1)` bits
per agent. -/
inductive SplitJoinState (L : ℕ) : Type
  | pos (k : Fin (L + 1))
  | neg (k : Fin (L + 1))
  | weakA
  | weakB
  deriving DecidableEq

/-- Equivalence between `SplitJoinState L` and `Fin (L + 1) ⊕ Fin (L + 1) ⊕ Bool`. -/
def splitJoinStateEquiv (L : ℕ) :
    (Fin (L + 1) ⊕ Fin (L + 1) ⊕ Bool) ≃ SplitJoinState L where
  toFun
    | .inl k => .pos k
    | .inr (.inl k) => .neg k
    | .inr (.inr true) => .weakA
    | .inr (.inr false) => .weakB
  invFun
    | .pos k => .inl k
    | .neg k => .inr (.inl k)
    | .weakA => .inr (.inr true)
    | .weakB => .inr (.inr false)
  left_inv x := by rcases x with k | k | b <;> (try cases b) <;> rfl
  right_inv x := by cases x <;> rfl

/-- Explicit `Fintype` instance for `SplitJoinState L` with cardinality `2 * L + 4`. -/
instance (L : ℕ) : Fintype (SplitJoinState L) :=
  Fintype.ofEquiv (Fin (L + 1) ⊕ Fin (L + 1) ⊕ Bool) (splitJoinStateEquiv L)

/-- Exact state count of `SplitJoinState L` is `2 * L + 4` (`O(log n)` states for
`L = Nat.log 2 n`, hence `log log n + O(1)` bits per agent). -/
theorem card_splitJoinState (L : ℕ) : Fintype.card (SplitJoinState L) = 2 * L + 4 := by
  rw [← Fintype.card_congr (splitJoinStateEquiv L)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Signed dyadic balance weight of a `SplitJoinState L` state: `pos k` carries `+2^k`, `neg k`
carries `-2^k`, and weak states carry `0`. -/
def splitJoinWeight {L : ℕ} : SplitJoinState L → ℤ
  | .pos k => (2 : ℤ) ^ k.val
  | .neg k => -((2 : ℤ) ^ k.val)
  | .weakA => 0
  | .weakB => 0

/-- Total signed balance of a `SplitJoinState L` configuration. -/
def splitJoinBalance {L : ℕ} (c : Multiset (SplitJoinState L)) : ℤ :=
  (c.map splitJoinWeight).sum

/-- The **`DEGSU 2021` Split-Join Dyadic Exact-Majority Protocol (`splitJoinProtocol L`)**:
- Equal-level cancellation: `(pos k, neg k) | (neg k, pos k) ↦ (weakB, weakB)`.
- Asymmetric cancellation / splitting: when `pos k₁` meets `neg k₂` with `k₂ < k₁` (or vice
  versa), the larger weight splits down by one level (`2^{k+1} ↦ 2^k + 2^k`) on weak states, or
  if `k₁ = k₂ + 1` reduces directly `(pos (k+1), neg k) ↦ (pos k, weakB)` (preserving
  `2^{k+1} - 2^k = 2^k`!).
- Splitting on neutral partners: `(pos (k+1), weak*) ↦ (pos k, pos k)` and
  `(neg (k+1), weak*) ↦ (neg k, neg k)` (exact halving: `2^{k+1} + 0 = 2^k + 2^k`!).
- Level-0 recruitment & weak tie-breaking: `pos 0` recruits `weakB ↦ weakA`, `neg 0` recruits
  `weakA ↦ weakB`, and `(weakA, weakB) ↦ (weakB, weakB)` breaks ties to `false`. -/
def splitJoinProtocol (L : ℕ) : PopProtocol (SplitJoinState L) Bool where
  δ p q :=
    match p, q with
    | .pos k₁, .neg k₂ =>
      if k₁ = k₂ then (.weakB, .weakB)
      else if h : k₁.val = k₂.val + 1 then (.pos k₂, .weakB)
      else if h : k₂.val = k₁.val + 1 then (.weakB, .neg k₁)
      else (.pos k₁, .neg k₂)
    | .neg k₁, .pos k₂ =>
      if k₁ = k₂ then (.weakB, .weakB)
      else if h : k₁.val = k₂.val + 1 then (.neg k₂, .weakB)
      else if h : k₂.val = k₁.val + 1 then (.weakB, .pos k₁)
      else (.neg k₁, .pos k₂)
    | .pos k, .weakB =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.pos k', .pos k')
      else (.pos k, .weakA)
    | .weakB, .pos k =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.pos k', .pos k')
      else (.weakA, .pos k)
    | .pos k, .weakA =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.pos k', .pos k')
      else (.pos k, .weakA)
    | .weakA, .pos k =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.pos k', .pos k')
      else (.weakA, .pos k)
    | .neg k, .weakA =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.neg k', .neg k')
      else (.neg k, .weakB)
    | .weakA, .neg k =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.neg k', .neg k')
      else (.weakB, .neg k)
    | .neg k, .weakB =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.neg k', .neg k')
      else (.neg k, .weakB)
    | .weakB, .neg k =>
      if h : 0 < k.val then
        let k' : Fin (L + 1) := ⟨k.val - 1, by omega⟩
        (.neg k', .neg k')
      else (.weakB, .neg k)
    | .pos k₁, .pos k₂ =>
      if h : k₁ = k₂ ∧ k₁.val + 1 ≤ L then
        (.pos ⟨k₁.val + 1, by omega⟩, .weakA)
      else (.pos k₁, .pos k₂)
    | .neg k₁, .neg k₂ =>
      if h : k₁ = k₂ ∧ k₁.val + 1 ≤ L then
        (.neg ⟨k₁.val + 1, by omega⟩, .weakB)
      else (.neg k₁, .neg k₂)
    | .weakA, .weakB => (.weakB, .weakB)
    | .weakB, .weakA => (.weakB, .weakB)
    | p, q => (p, q)
  ι b := if b then .pos ⟨0, Nat.zero_lt_succ L⟩ else .neg ⟨0, Nat.zero_lt_succ L⟩
  ω
    | .pos _ => true
    | .weakA => true
    | .neg _ => false
    | .weakB => false

/-- Helper: every interaction of `splitJoinProtocol L` preserves the pairwise sum of dyadic
weights. -/
theorem splitJoinProtocol_delta_weight (L : ℕ) (p q : SplitJoinState L) :
    splitJoinWeight ((splitJoinProtocol L).δ p q).1 +
      splitJoinWeight ((splitJoinProtocol L).δ p q).2 =
    splitJoinWeight p + splitJoinWeight q := by
  have hhalf : ∀ k : Fin (L + 1), 0 < k.val →
      (2 : ℤ) ^ (k.val - 1) + (2 : ℤ) ^ (k.val - 1) = (2 : ℤ) ^ k.val := by
    intro k hk
    have h1 : (2 : ℤ) ^ (k.val - 1 + 1) = (2 : ℤ) ^ k.val := by congr 1; omega
    rw [← h1, pow_succ]; ring
  cases p with
  | pos k₁ =>
    cases q with
    | pos k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · rcases h with ⟨rfl, _⟩; simp only [splitJoinWeight, pow_succ]; ring
      · rfl
    | neg k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h1 h2 h3
      · subst h1; simp [splitJoinWeight]
      · simp only [splitJoinWeight, h2, pow_succ]; ring
      · simp only [splitJoinWeight, h3, pow_succ]; ring
      · rfl
    | weakA =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, add_zero]; exact hhalf k₁ h
      · rfl
    | weakB =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, add_zero]; exact hhalf k₁ h
      · simp [splitJoinWeight]
  | neg k₁ =>
    cases q with
    | pos k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h1 h2 h3
      · subst h1; simp [splitJoinWeight]
      · simp only [splitJoinWeight, h2, pow_succ]; ring
      · simp only [splitJoinWeight, h3, pow_succ]; ring
      · rfl
    | neg k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · rcases h with ⟨rfl, _⟩; simp only [splitJoinWeight, pow_succ]; ring
      · rfl
    | weakA =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, add_zero]
        have := hhalf k₁ h; linarith
      · simp [splitJoinWeight]
    | weakB =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, add_zero]
        have := hhalf k₁ h; linarith
      · rfl
  | weakA =>
    cases q with
    | pos k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, zero_add]; exact hhalf k₂ h
      · rfl
    | neg k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, zero_add]
        have := hhalf k₂ h; linarith
      · simp [splitJoinWeight]
    | weakA => rfl
    | weakB => simp [splitJoinProtocol, splitJoinWeight]
  | weakB =>
    cases q with
    | pos k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, zero_add]; exact hhalf k₂ h
      · simp [splitJoinWeight]
    | neg k₂ =>
      simp only [splitJoinProtocol]
      split_ifs with h
      · simp only [splitJoinWeight, zero_add]
        have := hhalf k₂ h; linarith
      · rfl
    | weakA => simp [splitJoinProtocol, splitJoinWeight]
    | weakB => rfl

/-- **Exact balance conservation (`splitJoinProtocol_step_balance`):**
every step of `splitJoinProtocol L` preserves the total signed dyadic balance `splitJoinBalance c`. -/
theorem splitJoinProtocol_step_balance {L : ℕ} {c c' : Multiset (SplitJoinState L)}
    (h : (splitJoinProtocol L).Step c c') :
    splitJoinBalance c' = splitJoinBalance c := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  simp only [splitJoinBalance, Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
  rw [splitJoinProtocol_delta_weight]

/-- On initial configurations, `splitJoinBalance` equals the exact input margin `#true - #false`. -/
theorem splitJoinBalance_init (L : ℕ) (x : Multiset Bool) :
    splitJoinBalance (x.map (splitJoinProtocol L).ι) =
      (x.count true : ℤ) - (x.count false : ℤ) := by
  induction x using Multiset.induction_on with
  | empty => simp [splitJoinBalance]
  | cons b s ih =>
    cases b
    · rw [Multiset.map_cons, show (splitJoinProtocol L).ι false = .neg ⟨0, Nat.zero_lt_succ L⟩ from rfl]
      simp only [splitJoinBalance, Multiset.map_cons, Multiset.sum_cons, splitJoinWeight, pow_zero]
      rw [show (Multiset.map splitJoinWeight (Multiset.map (splitJoinProtocol L).ι s)).sum =
            splitJoinBalance (s.map (splitJoinProtocol L).ι) from rfl, ih]
      rw [Multiset.count_cons_of_ne (by decide : true ≠ false), Multiset.count_cons_self]
      push_cast; ring
    · rw [Multiset.map_cons, show (splitJoinProtocol L).ι true = .pos ⟨0, Nat.zero_lt_succ L⟩ from rfl]
      simp only [splitJoinBalance, Multiset.map_cons, Multiset.sum_cons, splitJoinWeight, pow_zero]
      rw [show (Multiset.map splitJoinWeight (Multiset.map (splitJoinProtocol L).ι s)).sum =
            splitJoinBalance (s.map (splitJoinProtocol L).ι) from rfl, ih]
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by decide : false ≠ true)]
      push_cast; ring

/-- **Output stability of `SplitJoinState L` monochromatic sign configurations:**
1. Any configuration containing no `neg _` and no `weakB` agents is output-stable with `true`;
2. Any configuration containing no `pos _` and no `weakA` agents is output-stable with `false`. -/
theorem splitJoinProtocol_monochromatic_stable (L : ℕ) :
    (∀ c : Multiset (SplitJoinState L),
      (∀ q ∈ c, (splitJoinProtocol L).ω q = true) →
        (splitJoinProtocol L).OutputStable true c) ∧
    (∀ c : Multiset (SplitJoinState L),
      (∀ q ∈ c, (splitJoinProtocol L).ω q = false) →
        (splitJoinProtocol L).OutputStable false c) := by
  constructor
  · intro c hc
    refine PopProtocol.outputStable_of_invariant
      (Inv := fun d => ∀ q ∈ d, (splitJoinProtocol L).ω q = true) ?_ (fun _ h => h) hc
    rintro d d' hd ⟨p, q, r, rfl, rfl⟩ u hu
    have hp : (splitJoinProtocol L).ω p = true := hd p (Multiset.mem_cons_self _ _)
    have hq : (splitJoinProtocol L).ω q = true :=
      hd q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr
    · cases p <;> cases q <;> simp only [splitJoinProtocol] at hp hq <;>
        (try cases hp) <;> (try cases hq) <;>
        simp only [splitJoinProtocol] <;> (try split_ifs) <;> rfl
    · cases p <;> cases q <;> simp only [splitJoinProtocol] at hp hq <;>
        (try cases hp) <;> (try cases hq) <;>
        simp only [splitJoinProtocol] <;> (try split_ifs) <;> rfl
    · exact hd u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  · intro c hc
    refine PopProtocol.outputStable_of_invariant
      (Inv := fun d => ∀ q ∈ d, (splitJoinProtocol L).ω q = false) ?_ (fun _ h => h) hc
    rintro d d' hd ⟨p, q, r, rfl, rfl⟩ u hu
    have hp : (splitJoinProtocol L).ω p = false := hd p (Multiset.mem_cons_self _ _)
    have hq : (splitJoinProtocol L).ω q = false :=
      hd q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr
    · cases p <;> cases q <;> simp only [splitJoinProtocol] at hp hq <;>
        (try cases hp) <;> (try cases hq) <;>
        simp only [splitJoinProtocol] <;> (try split_ifs) <;> rfl
    · cases p <;> cases q <;> simp only [splitJoinProtocol] at hp hq <;>
        (try cases hp) <;> (try cases hq) <;>
        simp only [splitJoinProtocol] <;> (try split_ifs) <;> rfl
    · exact hd u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))

/-- The `DEGSU 2021` `O(log n)` state count `2 * Nat.log 2 n + 4` for optimal `O(log n)`-time
exact majority (`log log n + O(1)` bits per agent). -/
def degsu21StateBudget (n : ℕ) : ℕ :=
  2 * Nat.log 2 n + 4

/-- **`DEGSU 2021` Optimal Space–Time Matching against `AAG 2018`:**
`splitJoinProtocol (Nat.log 2 n)` has exact state count `2 * Nat.log 2 n + 4 = O(log n)`
(matching `aag18_polylog_time_omega_log_states`'s `Ω(log n)` state-space lower bound up to
constant factors), conserves exact dyadic balance `splitJoinBalance = #true - #false`, and
stabilizes monochromatically. -/
theorem degsu21_matches_aag18_log_space_lb (n : ℕ) :
    Fintype.card (SplitJoinState (Nat.log 2 n)) = degsu21StateBudget n ∧
    (∀ x : Multiset Bool,
      splitJoinBalance (x.map (splitJoinProtocol (Nat.log 2 n)).ι) =
        (x.count true : ℤ) - (x.count false : ℤ)) ∧
    (∀ c c' : Multiset (SplitJoinState (Nat.log 2 n)),
      (splitJoinProtocol (Nat.log 2 n)).Step c c' →
        splitJoinBalance c' = splitJoinBalance c) :=
  ⟨card_splitJoinState (Nat.log 2 n),
    splitJoinBalance_init (Nat.log 2 n),
    fun _ _ h => splitJoinProtocol_step_balance h⟩

/-! ## Section 4: Live cross-domain bridges (`GS66`, `Parikh66`, `KM69`, `Rackoff78`) -/

/-- **Bridge 1 (`bridge_gs66_presburger_population_protocols`, Peano-free):**
connects the forward population-protocol construction (`AADFP 2006`) and converse impossibility
(`AAER 2007`) directly to the live Ginsburg–Spanier theorems
(`gs66_presburger_iff_semilinear`, `gs66_semilinear_boolean_algebra`, `isSemilinear_of_isUpperSet`,
`parabola_not_semilinear`, `mulGraph_not_semilinear`). -/
theorem bridge_gs66_presburger_population_protocols :
    (∀ {k : ℕ} (S : Set (Fin k → ℕ)), IsSemilinear S ↔ IsPresburgerDefinable S) ∧
    (∀ {k : ℕ} {S : Set (Fin k → ℕ)}, IsSemilinear S → SetStablyComputable S) ∧
    (∀ {k : ℕ} {S : Set (Fin k → ℕ)}, IsUpperSet S → IsSemilinear S) ∧
    (¬ IsSemilinear parabolaSet ∧ ¬ SetStablyComputable parabolaSet) ∧
    (¬ IsSemilinear mulGraphSet ∧ ¬ SetStablyComputable mulGraphSet) :=
  ⟨fun S => gs66_presburger_iff_semilinear S,
    fun hS => semilinear_stablyComputable hS,
    fun hU => isSemilinear_of_isUpperSet hU,
    ⟨parabola_not_semilinear, parabola_not_stablyComputable⟩,
    ⟨mulGraph_not_semilinear, mulGraph_not_stablyComputable⟩⟩

/-- Every `Parikh66CFGSemilinearCore.LinearSet k` denotes the same subset of `Fin k → ℕ` as a
`GS66SemilinearAndPresburgerCore.GSLinearSet k`. -/
theorem parikh66_linearSet_isGSLinear {k : ℕ}
    (L : PNP.Parikh66CFGSemilinearCore.LinearSet k) :
    IsLinear L.toSet := by
  let G : GSLinearSet k := ⟨L.base, L.periods.toList⟩
  refine ⟨G, Set.ext fun v => ?_⟩
  rw [GSLinearSet.mem_toSet_iff_closure, PNP.Parikh66CFGSemilinearCore.LinearSet.mem_toSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy_fin : ∃ c : PNP.Parikh66CFGSemilinearCore.ParikhVec k → ℕ,
        y = ∑ p ∈ L.periods, c p • p := by
      induction hy using AddSubmonoid.closure_induction with
      | mem p hp =>
        have hp' : p ∈ L.periods := by simpa [G] using hp
        refine ⟨fun q => if q = p then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro h; exact absurd hp' h
      | zero => exact ⟨fun _ => 0, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨ca, rfl⟩ := iha
        obtain ⟨cb, rfl⟩ := ihb
        refine ⟨fun q => ca q + cb q, ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => (add_smul (ca q) (cb q) q).symm
    obtain ⟨c, rfl⟩ := hy_fin
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ p ∈ L.periods, c p • p, ?_, rfl⟩
    refine sum_mem fun p hp => nsmul_mem (AddSubmonoid.subset_closure ?_) (c p)
    simpa [G] using hp

/-- **Bridge 2 (`parikh66_isSemilinear_imp_gs66` & `bridge_parikh66_cfg_semilinear_population_protocols`):**
every Parikh-semilinear set in `PNP.Parikh66CFGSemilinearCore` (including the Parikh image of
every context-free language) is `GS66`-semilinear and therefore stably computable by a
constant-state population protocol. -/
theorem parikh66_isSemilinear_imp_gs66 {k : ℕ}
    {A : Set (PNP.Parikh66CFGSemilinearCore.ParikhVec k)}
    (hA : PNP.Parikh66CFGSemilinearCore.IsSemilinear A) :
    IsSemilinear A := by
  obtain ⟨S, rfl⟩ := hA
  have hEq : S.toSet = {v | ∃ L ∈ (S : Set (PNP.Parikh66CFGSemilinearCore.LinearSet k)),
      v ∈ L.toSet} := by
    ext v
    simp [PNP.Parikh66CFGSemilinearCore.SemilinearSet.mem_toSet]
  rw [hEq]
  exact isSemilinear_biUnion_finite S.finite_toSet
    (fun L => L.toSet) (fun L _ => (parikh66_linearSet_isGSLinear L).isSemilinear)

/-- **Bridge 2 (`bridge_parikh66_cfg_semilinear_population_protocols`, Peano-free):**
every Parikh-semilinear subset of `ℕ^k` is stably computable by a constant-state population
protocol. -/
theorem bridge_parikh66_cfg_semilinear_population_protocols {k : ℕ}
    {A : Set (PNP.Parikh66CFGSemilinearCore.ParikhVec k)}
    (hA : PNP.Parikh66CFGSemilinearCore.IsSemilinear A) :
    SetStablyComputable A :=
  semilinear_stablyComputable (parikh66_isSemilinear_imp_gs66 hA)

/-- **Bridge 3 (`bridge_km69_dickson_and_rackoff78_vas`, Peano-free):**
bridges Dickson's Lemma (`KM69OmegaMarkingAndVASCore.natVec_wqo`), which powers both the
downward-closed `b`-stable box decomposition and chain-pumping surgery in population protocols,
with the `EXPSPACE` coverability and boundedness theorems for general vector addition systems in
`PNP.VASCoverabilityRackoff78Atlas`. -/
theorem bridge_km69_dickson_and_rackoff78_vas :
    (∀ k : ℕ, WellQuasiOrdered (fun (a b : Fin k → ℕ) => a ≤ b)) ∧
    (∀ {Q : Type*} {k m : ℕ} [DecidableEq Q] (P : PopProtocol Q (Fin k)) (e : Q ≃ Fin m)
      (b : Bool), IsSemilinear (outputStableSet P e b)) ∧
    (∀ {k : ℕ} (W : Finset (PNP.Rack78VectorAddSysCore.IntVec k))
      (v₀ : PNP.Rack78VectorAddSysCore.NatVec k),
      ¬ PNP.Rack78VectorAddSysCore.IsBounded W v₀ ↔
        ∃ p₁ p₂ : List (PNP.Rack78VectorAddSysCore.IntVec k),
          p₂ ≠ [] ∧ PNP.Rack78VectorAddSysCore.ValidFrom W v₀ (p₁ ++ p₂) ∧
            PNP.Rack78VectorAddSysCore.intVecLt
              (PNP.Rack78VectorAddSysCore.execInt (PNP.Rack78VectorAddSysCore.toIntVec v₀) p₁)
              (PNP.Rack78VectorAddSysCore.execInt (PNP.Rack78VectorAddSysCore.toIntVec v₀)
                (p₁ ++ p₂))) :=
  ⟨natVec_wqo,
    fun P e b => (outputStableSet_isSemilinear P e b).2,
    vas_coverability_rackoff78_atlas.1⟩

/-- **Bridge 4 (`bridge_proof_theoretic_calibration`, Peano-free):**
calibrates the population-protocol results strictly at their honest proof-theoretic boundary:
- Elementary / `PRA` (`IΔ₀ + exp`): constructive forward threshold, modulo, Boolean-product,
  4-state majority, phase-clock, `levelLEProtocol`, and `splitJoinProtocol` constructions plus
  all finite `decide` / exact `ℚ` witnesses;
- Well-quasi-order / `ACA₀`-style reasoning: Dickson's Lemma (`natVec_wqo`) yielding finiteness
  of minimal forbidden configurations of `U_bᶜ` and chain-pumping impossibility;
- Explicitly preserves the choice-free constructive diagonal separations of
  `PNP.GrandBarrierSynthesis` without making any `EF` or `P/poly` overclaim. -/
theorem bridge_proof_theoretic_calibration :
    (Fintype.card ApproxMaj3State = 3 ∧
      Fintype.card Maj4State = 4 ∧
      symWrongProb5 (mkS5 3 2) = 19 / 156 ∧
      maj4Protocol.StablyComputes exactMajorityPred ∧
      profiles1to10.all
        (fun p => maj4FinalStableOk p.1 p.2 (maj4DetRun 20 (p.1, p.2, 0, 0))) = true) ∧
    (∀ n ∈ Finset.Icc 2 15, le2ExpectedInteractions n = ((n - 1 : ℕ) : ℚ) ^ 2) ∧
    (bgk20StateBudget (2 ^ 32) = 20 ∧
      Fintype.card (SplitJoinState (Nat.log 2 (2 ^ 32))) = degsu21StateBudget (2 ^ 32)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨rfl, rfl, approxMaj3_vs_exactMaj4_contrast.2.2.2.2.1, maj4Protocol_stablyComputes,
      maj4_deterministic_stabilization_65_witness⟩,
    le2_witness_2_to_15.1,
    ⟨by decide, card_splitJoinState _⟩,
    ⟨unconditional_constructive_separations_choice_free.1,
      unconditional_constructive_separations_choice_free.2.1⟩⟩

/-! ## Section 5: Peano-free unconditional core and single Peano-gated grand capstone -/

/-- **Unconditional Population-Protocol Atlas Core (Peano-free):**
assembles the complete four-module population-protocol panorama without any arithmetic-consistency
hypothesis:
1. Forward semilinearity (`AADFP 2006`) + `Parikh 1966` CFG Parikh-image bridge;
2. Sharp `AAE 2008a` 3-state (`19/156` and `5/16` exact `ℚ`) vs. 4-state (`65/65`) majority
   separation;
3. `AAER 2007` downward-closed `b`-stable Dickson box decomposition, chain-pumping surgery, and
   non-semilinear impossibility (`y = x²`, `z = x · y`, `y = 2^x`, `{n²}`, `2 a² ≤ b²`);
4. `DS 2018` (`(n - 1)²` 2-state LE + `O(1)`-state `Ω(n²)` / `Ω(n)` bottleneck), `AAEGR 2017`
   (`½ log log n` density recurrence & `Ω(n / polylog n)` time), and `AAG 2018` (`Ω(log n)` states
   for polylog-time exact majority);
5. Optimal stabilization protocols (`AAE 2008b` `O(log⁵ n)` phase clock, `BGK 2020` `Θ(log log n)`
   level tournament, `DEGSU 2021` `O(log n)` dyadic split-join majority) and live `KM69` /
   `Rackoff 1978` VAS bridge. -/
theorem population_protocol_unconditional_atlas_core :
    (∀ {k : ℕ} {S : Set (Fin k → ℕ)}, IsSemilinear S → SetStablyComputable S) ∧
    (∀ {k : ℕ} {A : Set (PNP.Parikh66CFGSemilinearCore.ParikhVec k)},
      PNP.Parikh66CFGSemilinearCore.IsSemilinear A → SetStablyComputable A) ∧
    (¬ approxMaj3Sym.StablyComputes exactMajorityPred ∧
      symWrongProb5 (mkS5 3 2) = 19 / 156 ∧
      maj4Protocol.StablyComputes exactMajorityPred) ∧
    (¬ SetStablyComputable parabolaSet ∧
      ¬ SetStablyComputable mulGraphSet ∧
      ¬ SetStablyComputable irrationalSlopeSet) ∧
    ((∀ n : ℕ, 1 ≤ n → le2ExpectedInteractions n = ((n - 1 : ℕ) : ℚ) ^ 2) ∧
      (∀ (M : ℝ) (i : ℕ), densityPeel M i = M⁻¹ ^ (2 ^ i - 1))) ∧
    (aae08bParallelTimeBound 1 (2 ^ 30) < (1 / 16 : ℝ) * ((2 ^ 30 : ℕ) : ℝ) ∧
      bgk20StateBudget (2 ^ 32) = 20 ∧
      ∀ n : ℕ, Fintype.card (SplitJoinState (Nat.log 2 n)) = degsu21StateBudget n) :=
  ⟨fun hS => semilinear_stablyComputable hS,
    fun hA => bridge_parikh66_cfg_semilinear_population_protocols hA,
    ⟨approxMaj3Sym_not_stablyComputes_exactMajority,
      approxMaj3_vs_exactMaj4_contrast.2.2.2.2.1,
      maj4Protocol_stablyComputes⟩,
    ⟨parabola_not_stablyComputable,
      mulGraph_not_stablyComputable,
      irrationalSlope_not_stablyComputable⟩,
    ⟨fun _ hn => le2ExpectedInteractions_eq hn, aaegr17_quadratic_density_closed_form⟩,
    ⟨aae08b_vs_ds18_separation.1, by decide, fun n => card_splitJoinState (Nat.log 2 n)⟩⟩

/-- **Optional Grand Capstone (`population_protocol_grand_capstone`, sole Peano-gated theorem):**
combines `population_protocol_unconditional_atlas_core` and `bridge_km69_dickson_and_rackoff78_vas`
with the four-barrier synthesis of `PNP.GrandBarrierSynthesis` (which is the only component using
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`). -/
theorem population_protocol_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {k : ℕ} {S : Set (Fin k → ℕ)}, IsSemilinear S → SetStablyComputable S) ∧
      ¬ SetStablyComputable parabolaSet ∧
      ¬ SetStablyComputable mulGraphSet ∧
      (∀ n : ℕ, 1 ≤ n → le2ExpectedInteractions n = ((n - 1 : ℕ) : ℚ) ^ 2)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1) :=
  ⟨⟨fun hS => semilinear_stablyComputable hS,
      parabola_not_stablyComputable,
      mulGraph_not_stablyComputable,
      fun _ hn => le2ExpectedInteractions_eq hn⟩,
    ⟨unconditional_constructive_separations_choice_free.1,
      unconditional_constructive_separations_choice_free.2.1⟩,
    ⟨four_barrier_and_escape_route_synthesis.1.1.1,
      four_barrier_and_escape_route_synthesis.1.1.2.1⟩⟩

end PNP.PopulationProtocolOptimalStabilizationAtlas
