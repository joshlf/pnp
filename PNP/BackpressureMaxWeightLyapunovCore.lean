/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Irreducible
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Hop Backpressure `MaxWeight` Lyapunov Stability & Foster Recurrence (`Tassiulas–Ephremides '92`)

This module formalizes multi-hop multicommodity Backpressure routing and scheduling (`Tassiulas–Ephremides '92`),
together with a complete, self-contained kernel-checked proof of Foster's recurrence criterion for countable
irreducible Markov chains and its direct application to quadratic Lyapunov queue stability:

1. **Multicommodity Capacity Region `Λ = conv(𝒮)` & Differential-Backlog Backpressure (`Section 1`):**
   - Defines `MulticommodityNetwork V C m`, the multicommodity capacity region `InCapacityRegion` with internal-node
     flow conservation (`λ_i^{(c)} + ∑_j f_{ji}^{(c)} ≤ ∑_j f_{ij}^{(c)}` for `i ≠ dest(c)`), and strict interior
     `InStrictInterior net lam ε` (`λ + ε · 1_{i ≠ dest(c)} ∈ Λ`).
   - Defines differential-backlog link weights `W_{ij}^*(Q) = max_c (Q_i^{(c)} - Q_j^{(c)})_+` (`optLinkWeight`) and
     proves the exact flow-rearrangement identity `routing_flow_rearrangement`, Backpressure pressure optimality
     `backpressure_maximizes_routing_pressure`, and strict negative linear drift across `Λ°`
     (`backpressure_linear_drift_neg_of_strictInterior`).
2. **Quadratic Lyapunov Drift `ΔV(Q) ≤ -2ε ‖Q‖₁ + B` & Time-Average Queue Stability (`Section 2`):**
   - Proves the one-step queue-update quadratic bound `(max(0, q - d) + a)^2 - q^2 ≤ 2 q (a - d) + a^2 + d^2`
     (`queue_update_sq_sub_le`), the full multi-hop Backpressure expected quadratic drift theorem
     `tassiulas_ephremides_92_backpressure_quadratic_drift` (`ΔV(Q) ≤ -2ε ‖Q‖₁ + B`), and the Cesàro time-average
     backlog bound `lyapunov_telescoping_time_average_bound`.
3. **Foster's Recurrence Criterion (`Section 3`):**
   - Directly discharges the open external specification in
     `https://github.com/facebookresearch/atlas-lean` (commit
     `2ad3174227de761d00a1151ad6bd8703c5eaef53`, `WantedExt/Probability/FosterRecurrenceWanted.lean`,
     `MarkovChainRecurrence.foster_recurrent`) using Mathlib's `ProbabilityTheory.Kernel.IsIrreducible`,
     `MeasureTheory.Measure.count`, and the canonical Ionescu–Tulcea Markov chain measure `Kernel.trajMeasure`.
   - Connects quadratic Lyapunov drift on countable integer queue lattices directly to `foster_recurrent` via
     `quadratic_lyapunov_drift_implies_foster_recurrent`.
4. **Concrete `2`-Hop `1 → 2 → sink` Witness (`Section 4`):**
   - On the `2`-hop tandem `1 → 2 → sink` under primary interference (`λ = 2/5 < 1/2`), proves that Backpressure
     achieves negative drift `≤ -(1/20) Q_1 - (1/10) Q_2` for all nonnegative `(Q_1, Q_2)` and exhaustively over
     `[0..20]^2` (`twoHop_bp_drift_exhaustive_20x20`), whereas naive single-hop `max(Q_1, Q_2)` at `(10, 9)` incurs
     positive drift `+3` versus Backpressure's `-5` (`twoHop_naive_vs_bp_at_10_9`).

## Verified Literature

- Leandros Tassiulas and Anthony Ephremides (1992), *Stability Properties of Constrained Queueing Systems and
  Scheduling Policies for Maximum Throughput in Multihop Radio Networks*, *IEEE Transactions on Automatic Control*
  37(12):1936–1948, `doi:10.1109/9.182479`.
- P. J. Fitzsimmons (2012), *Foster–Liapunov criterion*, Math 280C Lecture Notes, Theorem 1.

## Prior-Art Credits & Deductions

- Strictly credits and distinguishes prior Lean 4 queueing and drift libraries:
  * `https://github.com/google-deepmind/formal-papers` (commit `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Probability/Queueing/ParallelQueue.lean` (single-hop `Tassiulas–Ephremides '93` parallel-queue LQF),
    `PaperLib/Probability/MarkovChain/FosterDrift.lean`,
    `PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean`, and
    `PaperLib/Probability/MarkovChain/HajekDrift.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
    `CslibFrontier/GameTheory/ResourceAllocation/WirelessScheduler.lean` (single-hop deterministic network utility
    maximization and greedy `1/2`-approximation matching without multi-hop Backpressure or stochastic queueing).
- Directly discharges `MarkovChainRecurrence.foster_recurrent` from
  `https://github.com/facebookresearch/atlas-lean` (commit
  `2ad3174227de761d00a1151ad6bd8703c5eaef53`):
  `WantedExt/Probability/FosterRecurrenceWanted.lean`.
-/

set_option autoImplicit false

namespace PNP.BackpressureMaxWeightLyapunovCore

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Kernel

/-! ## Section 1: Multicommodity Capacity Region `Λ = conv(𝒮)` & Differential-Backlog Backpressure -/

/-- A finite multicommodity store-and-forward network (`Tassiulas–Ephremides '92`) over node set `V`,
commodity set `C`, and `m` feasible link-rate schedules `sched : Fin m → V → V → ℝ`. -/
structure MulticommodityNetwork (V C : Type*) (m : ℕ) where
  -- Sink destination node for each commodity `c : C`.
  dest : C → V
  -- Feasible link-rate schedule table `sched k i j ≥ 0`.
  sched : Fin m → V → V → ℝ
  -- Every schedule allocates nonnegative link capacity on every directed pair `(i, j)`.
  sched_nonneg : ∀ k i j, 0 ≤ sched k i j
  -- The feasible schedule family is nonempty (`0 < m`).
  hm_pos : 0 < m

/-- Nonnegative queue backlog state `Q : V → C → ℝ` vanishing at each commodity's destination sink. -/
def IsQueueState {V C : Type*} {m : ℕ} (net : MulticommodityNetwork V C m)
    (Q : V → C → ℝ) : Prop :=
  (∀ i c, 0 ≤ Q i c) ∧ (∀ c, Q (net.dest c) c = 0)

/-- An arrival rate matrix `lam : V → C → ℝ` belongs to the multicommodity capacity region
`Λ = conv(𝒮)` if it is supported by a convex combination `α` of feasible schedules and nonnegative
per-commodity routing flows `f c i j` satisfying internal-node flow conservation at every `i ≠ dest c`. -/
def InCapacityRegion {V C : Type*} [Fintype V] [Fintype C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (lam : V → C → ℝ) : Prop :=
  (∀ i c, 0 ≤ lam i c) ∧ (∀ c, lam (net.dest c) c = 0) ∧
  ∃ (α : Fin m → ℝ) (f : C → V → V → ℝ),
    (∀ k, 0 ≤ α k) ∧
    (∑ k : Fin m, α k = 1) ∧
    (∀ c i j, 0 ≤ f c i j) ∧
    (∀ i j, ∑ c : C, f c i j ≤ ∑ k : Fin m, α k * net.sched k i j) ∧
    (∀ c i, i ≠ net.dest c →
      lam i c + ∑ j : V, f c j i ≤ ∑ j : V, f c i j)

/-- Arrival rate matrix `lam` lies in the strict interior `Λ°` with uniform additive margin `ε > 0`
if `lam + ε · 1_{i ≠ dest c}` lies in `Λ`. -/
def InStrictInterior {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] {m : ℕ}
    (net : MulticommodityNetwork V C m) (lam : V → C → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧
  InCapacityRegion net (fun i c => if i = net.dest c then 0 else lam i c + ε)

/-- Differential queue backlog `Q_i^{(c)} - Q_j^{(c)}` for commodity `c` across directed link `(i, j)`. -/
def diffBacklog {V C : Type*} (Q : V → C → ℝ) (c : C) (i j : V) : ℝ :=
  Q i c - Q j c

/-- Optimal differential-backlog link weight `W_{ij}^*(Q) = max_c (Q_i^{(c)} - Q_j^{(c)})_+` on a
nonempty finite commodity set `C`. -/
def optLinkWeight {V C : Type*} [Fintype C] [Nonempty C]
    (Q : V → C → ℝ) (i j : V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun c => max (0 : ℝ) (diffBacklog Q c i j))

/-- Every optimal differential-backlog link weight is nonnegative. -/
lemma optLinkWeight_nonneg {V C : Type*} [Fintype C] [Nonempty C]
    (Q : V → C → ℝ) (i j : V) : 0 ≤ optLinkWeight Q i j := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  exact le_trans (le_max_left 0 _)
    (Finset.le_sup' (f := fun c => max (0 : ℝ) (diffBacklog Q c i j)) (Finset.mem_univ c₀))

/-- Every commodity's differential backlog `Q_i^{(c)} - Q_j^{(c)}` is bounded above by `optLinkWeight Q i j`. -/
lemma diffBacklog_le_optLinkWeight {V C : Type*} [Fintype C] [Nonempty C]
    (Q : V → C → ℝ) (c : C) (i j : V) : diffBacklog Q c i j ≤ optLinkWeight Q i j :=
  le_trans (le_max_right 0 _)
    (Finset.le_sup' (f := fun c' => max (0 : ℝ) (diffBacklog Q c' i j)) (Finset.mem_univ c))

/-- Every directed link `(i, j)` admits a commodity `c` achieving `max 0 (Q_i^{(c)} - Q_j^{(c)}) = W_{ij}^*(Q)`. -/
lemma exists_optCommodity {V C : Type*} [Fintype C] [Nonempty C]
    (Q : V → C → ℝ) (i j : V) :
    ∃ c : C, max (0 : ℝ) (diffBacklog Q c i j) = optLinkWeight Q i j := by
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun c => max (0 : ℝ) (diffBacklog Q c i j))
  exact ⟨c, hc.symm⟩

/-- Aggregate Backpressure weight `∑_{i,j} W_{ij}^*(Q) · μ_k(i, j)` of feasible schedule `k`. -/
def linkScheduleWeight {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (Q : V → C → ℝ) (k : Fin m) : ℝ :=
  ∑ i : V, ∑ j : V, optLinkWeight Q i j * net.sched k i j

/-- Schedule index `kStar` is a Backpressure-optimal `MaxWeight` schedule for backlog state `Q` if it
maximizes `linkScheduleWeight net Q k` over all `k : Fin m`. -/
def IsBackpressureSchedule {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (Q : V → C → ℝ) (kStar : Fin m) : Prop :=
  ∀ k : Fin m, linkScheduleWeight net Q k ≤ linkScheduleWeight net Q kStar

/-- Every nonempty finite schedule family admits a Backpressure-optimal `MaxWeight` schedule. -/
theorem exists_backpressureSchedule {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (Q : V → C → ℝ) :
    ∃ kStar : Fin m, IsBackpressureSchedule net Q kStar := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, net.hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨kStar, _, hk⟩ := Finset.exists_max_image Finset.univ (linkScheduleWeight net Q) hne
  exact ⟨kStar, fun k => hk k (Finset.mem_univ k)⟩

/-- **Flow-Conservation Rearrangement Identity (`routing_flow_rearrangement`):**
Summing `Q_i^{(c)} · (outflow - inflow)` over all nodes `i` and commodities `c` equals the
differential-backlog inner product `∑_{i,j,c} (Q_i^{(c)} - Q_j^{(c)}) · f_{ij}^{(c)}`. -/
theorem routing_flow_rearrangement {V C : Type*} [Fintype V] [Fintype C]
    (Q : V → C → ℝ) (f : C → V → V → ℝ) :
    ∑ c : C, ∑ i : V, Q i c * (∑ j : V, f c i j - ∑ j : V, f c j i) =
      ∑ i : V, ∑ j : V, ∑ c : C, diffBacklog Q c i j * f c i j := by
  have hinner : ∀ c : C,
      ∑ i : V, Q i c * (∑ j : V, f c i j - ∑ j : V, f c j i) =
        ∑ i : V, ∑ j : V, (Q i c - Q j c) * f c i j := by
    intro c
    have h1 : ∑ i : V, Q i c * (∑ j : V, f c i j - ∑ j : V, f c j i) =
        (∑ i : V, ∑ j : V, Q i c * f c i j) - (∑ i : V, ∑ j : V, Q i c * f c j i) := by
      simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    have h2 : ∑ i : V, ∑ j : V, Q i c * f c j i = ∑ i : V, ∑ j : V, Q j c * f c i j := by
      rw [Finset.sum_comm]
    rw [h1, h2]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  simp_rw [hinner, diffBacklog]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- **Backpressure Pressure Optimality (`backpressure_maximizes_routing_pressure`):**
For any feasible routing flow `f` supported by a convex combination `α` of schedules in `𝒮`, the
net queue-weighted outflow pressure is bounded above by the Backpressure `MaxWeight` schedule weight. -/
theorem backpressure_maximizes_routing_pressure
    {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (Q : V → C → ℝ)
    (α : Fin m → ℝ) (f : C → V → V → ℝ) (kStar : Fin m)
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα_sum : ∑ k : Fin m, α k = 1)
    (hf_nonneg : ∀ c i j, 0 ≤ f c i j)
    (hcap : ∀ i j, ∑ c : C, f c i j ≤ ∑ k : Fin m, α k * net.sched k i j)
    (hbp : IsBackpressureSchedule net Q kStar) :
    ∑ c : C, ∑ i : V, Q i c * (∑ j : V, f c i j - ∑ j : V, f c j i) ≤
      linkScheduleWeight net Q kStar := by
  rw [routing_flow_rearrangement]
  have hstep1 :
      ∑ i : V, ∑ j : V, ∑ c : C, diffBacklog Q c i j * f c i j ≤
        ∑ i : V, ∑ j : V, optLinkWeight Q i j * (∑ k : Fin m, α k * net.sched k i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc ∑ c : C, diffBacklog Q c i j * f c i j
        ≤ ∑ c : C, optLinkWeight Q i j * f c i j :=
          Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_right (diffBacklog_le_optLinkWeight Q c i j) (hf_nonneg c i j)
      _ = optLinkWeight Q i j * ∑ c : C, f c i j := (Finset.mul_sum _ _ _).symm
      _ ≤ optLinkWeight Q i j * ∑ k : Fin m, α k * net.sched k i j :=
          mul_le_mul_of_nonneg_left (hcap i j) (optLinkWeight_nonneg Q i j)
  have hstep2 :
      ∑ i : V, ∑ j : V, optLinkWeight Q i j * (∑ k : Fin m, α k * net.sched k i j) =
        ∑ k : Fin m, α k * linkScheduleWeight net Q k := by
    simp_rw [Finset.mul_sum]
    have hcomm1 :
        ∑ i : V, ∑ j : V, ∑ k : Fin m, optLinkWeight Q i j * (α k * net.sched k i j) =
          ∑ i : V, ∑ k : Fin m, ∑ j : V, α k * (optLinkWeight Q i j * net.sched k i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcomm1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [linkScheduleWeight, Finset.mul_sum]
  have hstep3 :
      ∑ k : Fin m, α k * linkScheduleWeight net Q k ≤ linkScheduleWeight net Q kStar := by
    calc ∑ k : Fin m, α k * linkScheduleWeight net Q k
        ≤ ∑ k : Fin m, α k * linkScheduleWeight net Q kStar :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbp k) (hα_nonneg k)
      _ = (∑ k : Fin m, α k) * linkScheduleWeight net Q kStar := (Finset.sum_mul _ _ _).symm
      _ = linkScheduleWeight net Q kStar := by rw [hα_sum, one_mul]
  exact le_trans hstep1 (hstep2.le.trans hstep3)

/-- **Strict-Interior Negative Linear Drift (`backpressure_linear_drift_neg_of_strictInterior`):**
Whenever `lam ∈ Λ°` with additive margin `ε > 0`, Backpressure achieves negative linear drift
`∑ Q_i^{(c)} λ_i^{(c)} - W*(Q) · μ^* ≤ -ε ‖Q‖₁`. -/
theorem backpressure_linear_drift_neg_of_strictInterior
    {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [Nonempty C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (lam : V → C → ℝ) (ε : ℝ)
    (Q : V → C → ℝ) (kStar : Fin m)
    (hint : InStrictInterior net lam ε)
    (hQ : IsQueueState net Q)
    (hbp : IsBackpressureSchedule net Q kStar) :
    (∑ c : C, ∑ i : V, Q i c * lam i c) - linkScheduleWeight net Q kStar ≤
      -ε * ∑ c : C, ∑ i : V, Q i c := by
  obtain ⟨_, _, _, α, f, hα_nn, hα_sum, hf_nn, hcap, hcons⟩ := hint
  have hpres := backpressure_maximizes_routing_pressure net Q α f kStar hα_nn hα_sum hf_nn hcap hbp
  have hterm :
      (∑ c : C, ∑ i : V, Q i c * lam i c) + ε * ∑ c : C, ∑ i : V, Q i c ≤
        ∑ c : C, ∑ i : V, Q i c * (∑ j : V, f c i j - ∑ j : V, f c j i) := by
    have hlhs :
        (∑ c : C, ∑ i : V, Q i c * lam i c) + ε * ∑ c : C, ∑ i : V, Q i c =
          ∑ c : C, ∑ i : V, Q i c * (lam i c + ε) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs]
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = net.dest c
    · subst hi; simp [hQ.2 c]
    · have hci := hcons c i hi
      simp only [hi, ite_false] at hci
      have hdiff : lam i c + ε ≤ ∑ j : V, f c i j - ∑ j : V, f c j i := by linarith
      exact mul_le_mul_of_nonneg_left hdiff (hQ.1 i c)
  linarith

/-! ## Section 2: Quadratic Lyapunov Drift `ΔV(Q) ≤ -2ε ‖Q‖₁ + B` & Time-Average Stability -/

/-- Quadratic Lyapunov potential `V(Q) = ∑_{c,i} (Q_i^{(c)})^2`. -/
def quadLyapunov {V C : Type*} [Fintype V] [Fintype C] (Q : V → C → ℝ) : ℝ :=
  ∑ c : C, ∑ i : V, (Q i c) ^ 2

/-- Total `ℓ₁` queue backlog `‖Q‖₁ = ∑_{c,i} Q_i^{(c)}`. -/
def l1Backlog {V C : Type*} [Fintype V] [Fintype C] (Q : V → C → ℝ) : ℝ :=
  ∑ c : C, ∑ i : V, Q i c

/-- **Elementary Queue-Update Quadratic Bound (`queue_update_sq_sub_le`):**
For any nonnegative queue `q`, arrivals `a`, and service allocation `d`,
`(max(0, q - d) + a)^2 - q^2 ≤ 2 q (a - d) + a^2 + d^2`. -/
theorem queue_update_sq_sub_le {q a d : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (max (0 : ℝ) (q - d) + a) ^ 2 - q ^ 2 ≤ 2 * q * (a - d) + a ^ 2 + d ^ 2 := by
  by_cases h : d ≤ q
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have hda : 0 ≤ 2 * a * d := by positivity
    nlinarith
  · push Not at h
    rw [max_eq_left (sub_nonpos.mpr h.le), zero_add]
    nlinarith

/-- Backpressure commodity allocation on link `(i, j)` under schedule `kStar`: assigns the full
scheduled link capacity `net.sched kStar i j` to a chosen maximizing commodity `cStar i j` whenever
`optLinkWeight Q i j > 0`, and `0` otherwise. -/
noncomputable def bpAlloc {V C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {m : ℕ}
    (net : MulticommodityNetwork V C m) (Q : V → C → ℝ) (kStar : Fin m)
    (cStar : V → V → C) (c : C) (i j : V) : ℝ :=
  if 0 < optLinkWeight Q i j ∧ c = cStar i j then net.sched kStar i j else 0

/-- Exact Backpressure allocation pressure identity: routing `bpAlloc` along maximizing commodities
`cStar i j` realizes `∑_{c,i} Q_i^{(c)} (out - in) = linkScheduleWeight net Q kStar`. -/
theorem bpAlloc_pressure_eq {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] [Nonempty C]
    {m : ℕ} (net : MulticommodityNetwork V C m) (Q : V → C → ℝ) (kStar : Fin m)
    (cStar : V → V → C)
    (hcStar : ∀ i j, max (0 : ℝ) (diffBacklog Q (cStar i j) i j) = optLinkWeight Q i j) :
    ∑ c : C, ∑ i : V, Q i c *
      (∑ j : V, bpAlloc net Q kStar cStar c i j - ∑ j : V, bpAlloc net Q kStar cStar c j i) =
      linkScheduleWeight net Q kStar := by
  rw [routing_flow_rearrangement]
  unfold linkScheduleWeight
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hpos : 0 < optLinkWeight Q i j
  · have hmax := hcStar i j
    have hdiff_eq : diffBacklog Q (cStar i j) i j = optLinkWeight Q i j := by
      have hpos' : 0 < max (0 : ℝ) (diffBacklog Q (cStar i j) i j) := hmax.symm ▸ hpos
      have hgt : 0 < diffBacklog Q (cStar i j) i j := by
        by_contra hle; push Not at hle
        rw [max_eq_left hle] at hpos'; exact lt_irrefl 0 hpos'
      rw [max_eq_right hgt.le] at hmax; exact hmax
    have hsum :
        ∑ c : C, diffBacklog Q c i j * bpAlloc net Q kStar cStar c i j =
          diffBacklog Q (cStar i j) i j * net.sched kStar i j := by
      rw [Finset.sum_eq_single (cStar i j)]
      · simp [bpAlloc, hpos]
      · intro c _ hne; simp [bpAlloc, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum, hdiff_eq]
  · have hzero : optLinkWeight Q i j = 0 := le_antisymm (not_lt.mp hpos) (optLinkWeight_nonneg Q i j)
    simp [bpAlloc, hzero]

/-- **Multi-Hop Backpressure Quadratic Lyapunov Drift (`tassiulas_ephremides_92_backpressure_quadratic_drift`):**
For any finite probability distribution `p` over arrival realizations `A ω` with mean `lam ∈ Λ°`
(additive margin `ε > 0`) and second-moment / capacity-increment bound `B`, every Backpressure
schedule `kStar` satisfies `𝔼[V(Q') - V(Q)] ≤ -2ε ‖Q‖₁ + B`. -/
theorem tassiulas_ephremides_92_backpressure_quadratic_drift
    {V C Ω : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]
    [Fintype Ω] {m : ℕ}
    (net : MulticommodityNetwork V C m)
    (lam : V → C → ℝ) (ε B : ℝ)
    (Q : V → C → ℝ) (kStar : Fin m) (cStar : V → V → C)
    (p : Ω → ℝ) (A Q' : Ω → V → C → ℝ)
    (hint : InStrictInterior net lam ε)
    (hQ : IsQueueState net Q)
    (hbp : IsBackpressureSchedule net Q kStar)
    (hcStar : ∀ i j, max (0 : ℝ) (diffBacklog Q (cStar i j) i j) = optLinkWeight Q i j)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (hA_nn : ∀ ω i c, 0 ≤ A ω i c)
    (hA_mean : ∀ i c, ∑ ω : Ω, p ω * A ω i c = lam i c)
    (hQ'_dyn : ∀ ω i c, 0 ≤ Q' ω i c ∧
      Q' ω i c ≤ max (0 : ℝ) (Q i c - ∑ j : V, bpAlloc net Q kStar cStar c i j) +
        (A ω i c + ∑ j : V, bpAlloc net Q kStar cStar c j i))
    (hB : ∑ ω : Ω, p ω *
        (∑ c : C, ∑ i : V,
          ((A ω i c + ∑ j : V, bpAlloc net Q kStar cStar c j i) ^ 2 +
            (∑ j : V, bpAlloc net Q kStar cStar c i j) ^ 2)) ≤ B) :
    ∑ ω : Ω, p ω * (quadLyapunov (Q' ω) - quadLyapunov Q) ≤ -2 * ε * l1Backlog Q + B := by
  let μ := bpAlloc net Q kStar cStar
  have hμ_nn : ∀ c i j, 0 ≤ μ c i j := by
    intro c i j; dsimp only [μ, bpAlloc]; split_ifs
    · exact net.sched_nonneg kStar i j
    · exact le_rfl
  have hpw : ∀ ω : Ω,
      quadLyapunov (Q' ω) - quadLyapunov Q ≤
        2 * (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j)) +
        (∑ c : C, ∑ i : V,
          ((A ω i c + ∑ j : V, μ c j i) ^ 2 + (∑ j : V, μ c i j) ^ 2)) := by
    intro ω
    unfold quadLyapunov
    rw [← Finset.sum_sub_distrib]
    have hsplit :
        ∑ c : C, (∑ i : V, Q' ω i c ^ 2 - ∑ i : V, Q i c ^ 2) =
          ∑ c : C, ∑ i : V, (Q' ω i c ^ 2 - Q i c ^ 2) :=
      Finset.sum_congr rfl fun c _ => (Finset.sum_sub_distrib _ _).symm
    rw [hsplit]
    have hcell : ∀ c i,
        Q' ω i c ^ 2 - Q i c ^ 2 ≤
          2 * Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j) +
          ((A ω i c + ∑ j : V, μ c j i) ^ 2 + (∑ j : V, μ c i j) ^ 2) := by
      intro c i
      have hd_nn : 0 ≤ ∑ j : V, μ c i j := Finset.sum_nonneg fun j _ => hμ_nn c i j
      have ha_nn : 0 ≤ A ω i c + ∑ j : V, μ c j i :=
        add_nonneg (hA_nn ω i c) (Finset.sum_nonneg fun j _ => hμ_nn c j i)
      have hsq_le : Q' ω i c ^ 2 ≤
          (max (0 : ℝ) (Q i c - ∑ j : V, μ c i j) + (A ω i c + ∑ j : V, μ c j i)) ^ 2 := by
        have hdyn := hQ'_dyn ω i c
        exact pow_le_pow_left₀ hdyn.1 hdyn.2 2
      have hq := queue_update_sq_sub_le (hQ.1 i c) ha_nn hd_nn
      linarith
    calc ∑ c : C, ∑ i : V, (Q' ω i c ^ 2 - Q i c ^ 2)
        ≤ ∑ c : C, ∑ i : V,
            (2 * Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j) +
              ((A ω i c + ∑ j : V, μ c j i) ^ 2 + (∑ j : V, μ c i j) ^ 2)) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hcell c i
      _ = 2 * (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j)) +
            ∑ c : C, ∑ i : V, ((A ω i c + ∑ j : V, μ c j i) ^ 2 + (∑ j : V, μ c i j) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hexp_le :
      ∑ ω : Ω, p ω * (quadLyapunov (Q' ω) - quadLyapunov Q) ≤
        2 * (∑ ω : Ω, p ω *
          (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j))) + B := by
    have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpw ω) (hp_nn ω)
    have h2 :
        ∑ ω : Ω, p ω *
          (2 * (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j)) +
            ∑ c : C, ∑ i : V, ((A ω i c + ∑ j : V, μ c j i) ^ 2 + (∑ j : V, μ c i j) ^ 2)) =
        2 * (∑ ω : Ω, p ω *
          (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j))) +
        ∑ ω : Ω, p ω *
          (∑ c : C, ∑ i : V, ((A ω i c + ∑ j : V, μ c j i) ^ 2 + (∑ j : V, μ c i j) ^ 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => mul_left_comm (p ω) 2 _
    linarith
  have hlin_eq :
      ∑ ω : Ω, p ω *
          (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j)) =
        (∑ c : C, ∑ i : V, Q i c * lam i c) - linkScheduleWeight net Q kStar := by
    have hrearr :
        ∑ ω : Ω, p ω *
            (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j)) =
          (∑ c : C, ∑ i : V, Q i c * (∑ ω : Ω, p ω * A ω i c)) -
          (∑ ω : Ω, p ω) *
            (∑ c : C, ∑ i : V, Q i c * (∑ j : V, μ c i j - ∑ j : V, μ c j i)) := by
      have hterm : ∀ ω : Ω,
          p ω * (∑ c : C, ∑ i : V, Q i c * (A ω i c + ∑ j : V, μ c j i - ∑ j : V, μ c i j)) =
            (∑ c : C, ∑ i : V, Q i c * (p ω * A ω i c)) -
            p ω * (∑ c : C, ∑ i : V, Q i c * (∑ j : V, μ c i j - ∑ j : V, μ c j i)) := by
        intro ω
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hrearr, hp_sum, one_mul]
    simp_rw [hA_mean]
    rw [bpAlloc_pressure_eq net Q kStar cStar hcStar]
  have hneg := backpressure_linear_drift_neg_of_strictInterior net lam ε Q kStar hint hQ hbp
  rw [hlin_eq] at hexp_le
  unfold l1Backlog
  linarith

/-- **Lyapunov Telescoping Time-Average Bound (`lyapunov_telescoping_time_average_bound`):**
Any nonnegative process satisfying one-step drift `v (t + 1) - v t ≤ -2ε · q t + B` (`ε > 0`)
has uniformly bounded Cesàro time-average backlog `(1/T) ∑_{t<T} q t ≤ v 0 / (2ε T) + B / (2ε)`. -/
theorem lyapunov_telescoping_time_average_bound
    (v q : ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε) (hv_nn : ∀ t, 0 ≤ v t)
    (hdrift : ∀ t, v (t + 1) - v t ≤ -2 * ε * q t + B) (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T, q t) / (T : ℝ) ≤ v 0 / (2 * ε * (T : ℝ)) + B / (2 * ε) := by
  have htele : ∀ n : ℕ, v n - v 0 ≤ -2 * ε * (∑ t ∈ Finset.range n, q t) + (n : ℝ) * B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hstep := hdrift n
      linarith
  have hsum : 2 * ε * (∑ t ∈ Finset.range T, q t) ≤ v 0 + (T : ℝ) * B := by
    have hvT := hv_nn T
    have hT_tele := htele T
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h2ε_pos : (0 : ℝ) < 2 * ε := by positivity
  have hden_pos : (0 : ℝ) < 2 * ε * (T : ℝ) := by positivity
  rw [div_le_iff₀ hT_pos]
  have hrhs : (v 0 / (2 * ε * (T : ℝ)) + B / (2 * ε)) * (T : ℝ) =
      (v 0 + (T : ℝ) * B) / (2 * ε) := by
    field_simp
  rw [hrhs, le_div_iff₀ h2ε_pos]
  linarith

/-! ## Section 3: Direct Discharge of `atlas-lean` `FosterRecurrenceWanted.lean` (`foster_recurrent`) -/

section FosterRecurrence

/-- Lifting a Markov kernel `κ : Kernel S S` to finite path histories `S^{{0..n}}`, reading off the
last coordinate `n` (verbatim counterpart of `MarkovChainConstruction.markovLiftKernel`). -/
noncomputable def markovLiftKernel {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (n : ℕ) :
    Kernel ((i : ↥(Finset.Iic n)) → S) S :=
  κ.comap (fun x => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

/-- `markovLiftKernel κ n` is a Markov kernel whenever `κ` is. -/
instance instIsMarkovKernel_markovLiftKernel {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (markovLiftKernel κ n) := by
  unfold markovLiftKernel; infer_instance

/-- Canonical path-space Markov chain measure `P_μ` constructed via Mathlib's Ionescu–Tulcea
`Kernel.trajMeasure` (verbatim counterpart of `MarkovChainConstruction.markovChainMeasure`). -/
noncomputable def markovChainMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S) : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ : ℕ => S) μ (markovLiftKernel κ)

/-- `markovChainMeasure κ μ` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasure_markovChainMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (markovChainMeasure κ μ) := by
  unfold markovChainMeasure; infer_instance

/-- Initial coordinate pushforward of `markovChainMeasure κ μ` equals `μ`. -/
theorem markovChainMeasure_initial_distribution {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S) :
    Measure.map (fun (ω : ℕ → S) => ω 0) (markovChainMeasure κ μ) = μ := by
  have h_decomp : (fun (f : ℕ → S) => f 0) =
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)) ∘
      (Preorder.frestrictLe 0) := by
    ext ω; rfl
  rw [h_decomp,
    ← Measure.map_map
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)).measurable
      (Preorder.measurable_frestrictLe 0)]
  unfold markovChainMeasure trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    traj_map_frestrictLe, partialTraj_self, MeasureTheory.Measure.id_comp]
  rw [Measure.map_map
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)).measurable
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Paths hitting state `x` at some strictly positive time `n > 0`
(verbatim counterpart of `MarkovChainRecurrence.returnPaths`). -/
def returnPaths {S : Type*} (x : S) : Set (ℕ → S) := {ω | ∃ n : ℕ, 0 < n ∧ ω n = x}

/-- Positive-time return event membership rewritten via `n + 1`. -/
theorem mem_returnPaths {S : Type*} {x : S} {ω : ℕ → S} :
    ω ∈ returnPaths x ↔ ∃ n : ℕ, ω (n + 1) = x := by
  constructor
  · rintro ⟨_ | n, hn, h⟩
    · exact (Nat.lt_irrefl 0 hn).elim
    · exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.succ_pos n, hn⟩

/-- Measurability of `returnPaths x` under `MeasurableSingletonClass S`. -/
theorem measurableSet_returnPaths {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : S) : MeasurableSet (returnPaths x) := by
  have heq : returnPaths x = ⋃ n : ℕ, (fun ω : ℕ → S => ω (n + 1)) ⁻¹' ({x} : Set S) := by
    ext ω; simp only [mem_returnPaths, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n => (measurable_pi_apply (n + 1)) (measurableSet_singleton x)

/-- Recurrence of a Markov kernel `κ` (verbatim counterpart of `MarkovChainRecurrence.IsRecurrent`):
started at any state `x`, the canonical chain returns to `x` at a strictly positive time a.s. -/
def IsRecurrent {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] : Prop :=
  ∀ x : S, (markovChainMeasure κ (Measure.dirac x)) (returnPaths x) = 1

/-- Extended nonnegative one-step expectation of `f : S → ℝ≥0` against transition row `κ x`
(verbatim counterpart of `MarkovChainRecurrence.stepMean`). -/
noncomputable def stepMean {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    (f : S → ℝ≥0) (x : S) : ℝ≥0∞ :=
  ∫⁻ y, (f y : ℝ≥0∞) ∂κ x

/-- On a countable state space with measurable singletons, `stepMean κ f x` is the weighted sum
over singleton transition masses. -/
theorem stepMean_eq_tsum {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (f : S → ℝ≥0) (x : S) :
    stepMean κ f x = ∑' y, κ x {y} * (f y : ℝ≥0∞) := by
  simp only [stepMean, lintegral_countable', mul_comm]

/-- One-step Markov integration identity on `markovChainMeasure κ (Measure.dirac x)`: integrating
a measurable functional of `(frestrictLe n ω, ω (n + 1))` conditions `ω (n + 1)` on `κ (ω n)`. -/
private lemma lintegral_markov_step {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) (n : ℕ)
    {F : ((i : ↥(Finset.Iic n)) → S) → S → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (Preorder.frestrictLe n ω) (ω (n + 1)) ∂(markovChainMeasure κ (Measure.dirac x)) =
      ∫⁻ ω, (∫⁻ y, F (Preorder.frestrictLe n ω) y ∂(κ (ω n)))
        ∂(markovChainMeasure κ (Measure.dirac x)) := by
  have hmeas_pair : Measurable (fun ω : ℕ → S => (Preorder.frestrictLe n ω, ω (n + 1))) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hlhs :
      ∫⁻ ω, F (Preorder.frestrictLe n ω) (ω (n + 1)) ∂(markovChainMeasure κ (Measure.dirac x)) =
        ∫⁻ p, Function.uncurry F p
          ∂((markovChainMeasure κ (Measure.dirac x)).map
              (fun ω => (Preorder.frestrictLe n ω, ω (n + 1)))) :=
    (lintegral_map hF hmeas_pair).symm
  rw [hlhs]
  have hcp :
      (markovChainMeasure κ (Measure.dirac x)).map
          (fun ω => (Preorder.frestrictLe n ω, ω (n + 1))) =
        (markovChainMeasure κ (Measure.dirac x)).map (Preorder.frestrictLe n) ⊗ₘ
          markovLiftKernel κ n :=
    (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm
  rw [hcp, Measure.lintegral_compProd hF]
  simp only [Function.uncurry_apply_pair]
  have hinner_meas :
      Measurable (fun h : (i : ↥(Finset.Iic n)) → S => ∫⁻ y, F h y ∂markovLiftKernel κ n h) :=
    Measurable.lintegral_kernel_prod_right hF
  rw [lintegral_map hinner_meas (Preorder.measurable_frestrictLe n)]
  rfl

/-- Applying the zeroth power of a kernel yields the Dirac measure at `x`. -/
private lemma kernel_pow_zero_apply {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (x : S) : (κ ^ 0) x = Measure.dirac x := by
  rw [pow_zero]; exact Kernel.id_apply x

/-- Marginal law of coordinate `ω n` under `markovChainMeasure κ (Measure.dirac x)` is `(κ ^ n) x`. -/
private lemma markovChainMeasure_map_apply {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) (n : ℕ) :
    (markovChainMeasure κ (Measure.dirac x)).map (fun ω => ω n) = (κ ^ n) x := by
  induction n with
  | zero =>
    rw [markovChainMeasure_initial_distribution, kernel_pow_zero_apply]
  | succ n ih =>
    ext A hA
    rw [Measure.map_apply (measurable_pi_apply (n + 1)) hA]
    have hind :
        (markovChainMeasure κ (Measure.dirac x)) ((fun ω : ℕ → S => ω (n + 1)) ⁻¹' A) =
          ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) (ω (n + 1))
            ∂(markovChainMeasure κ (Measure.dirac x)) := by
      rw [← lintegral_indicator_one (measurable_pi_apply (n + 1) hA)]
      rfl
    rw [hind]
    have hF : Measurable (Function.uncurry
        (fun (_ : (i : ↥(Finset.Iic n)) → S) (y : S) => A.indicator (fun _ => (1 : ℝ≥0∞)) y)) :=
      (measurable_const.indicator hA).comp measurable_snd
    rw [lintegral_markov_step κ x n hF]
    have hstep : ∀ ω : ℕ → S, ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂κ (ω n) = κ (ω n) A :=
      fun _ => lintegral_indicator_one hA
    simp_rw [hstep]
    have hmeas_k : Measurable (fun b : S => κ b A) := Kernel.measurable_coe κ hA
    rw [← lintegral_map hmeas_k (measurable_pi_apply n), ih,
      Kernel.pow_succ_apply_eq_lintegral κ n x hA]

-- Every power `(κ ^ n) x` of a Markov kernel assigns total mass `1` to `Set.univ`.
private lemma kernel_pow_univ {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) (x : S) : (κ ^ n) x Set.univ = 1 := by
  induction n with
  | zero => rw [kernel_pow_zero_apply]; exact measure_univ
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral κ n x MeasurableSet.univ]
    have h1 : ∀ b : S, κ b Set.univ = 1 := fun _ => measure_univ
    simp_rw [h1, lintegral_one]
    exact ih

-- Taboo backward operator outside a finite exceptional set `F`: `tabooOp κ F k g x` is the
-- `k`-step expectation of `g (ω k)` restricted to paths staying outside `F` at times `0..k`.
private noncomputable def tabooOp {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (κ : Kernel S S) (F : Finset S) : ℕ → (S → ℝ≥0∞) → S → ℝ≥0∞
  | 0, g, x => if x ∈ F then 0 else g x
  | k + 1, g, x => if x ∈ F then 0 else ∫⁻ y, tabooOp κ F k g y ∂(κ x)

/-- Right-shift composition identity for `tabooOp`. -/
private lemma tabooOp_succ_right {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (κ : Kernel S S) (F : Finset S) (k : ℕ) (g : S → ℝ≥0∞) :
    tabooOp κ F k (fun z => ∫⁻ y, (if y ∈ F then 0 else g y) ∂(κ z)) =
      tabooOp κ F (k + 1) g := by
  induction k with
  | zero =>
    funext x; rfl
  | succ k ih =>
    funext x
    simp only [tabooOp, ih]

/-- Under nonpositive Foster drift outside `F`, `tabooOp κ F k (fun y => (f y : ℝ≥0∞)) x ≤ f x`. -/
private lemma tabooOp_le_of_drift {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (κ : Kernel S S) (F : Finset S) (f : S → ℝ≥0)
    (hdrift : ∀ x ∉ F, stepMean κ f x ≤ (f x : ℝ≥0∞)) (k : ℕ) (x : S) :
    tabooOp κ F k (fun y => (f y : ℝ≥0∞)) x ≤ (f x : ℝ≥0∞) := by
  induction k generalizing x with
  | zero =>
    unfold tabooOp; split_ifs
    · exact bot_le
    · exact le_rfl
  | succ k ih =>
    unfold tabooOp; split_ifs with hx
    · exact bot_le
    · calc ∫⁻ y, tabooOp κ F k (fun y => (f y : ℝ≥0∞)) y ∂(κ x)
          ≤ ∫⁻ y, (f y : ℝ≥0∞) ∂(κ x) := lintegral_mono fun y => ih y
        _ = stepMean κ f x := rfl
        _ ≤ (f x : ℝ≥0∞) := hdrift x hx

/-- Window event that a path avoids `F` at every time `m + j` for `0 ≤ j ≤ k`. -/
private def noHitWindow {S : Type*} (F : Finset S) (m k : ℕ) : Set (ℕ → S) :=
  {ω | ∀ j ≤ k, ω (m + j) ∉ F}

/-- Measurability of `noHitWindow F m k` on a countable space with measurable singletons. -/
private lemma measurableSet_noHitWindow {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (F : Finset S) (m k : ℕ) :
    MeasurableSet (noHitWindow F m k) := by
  have heq : noHitWindow F m k =
      ⋂ j ∈ Finset.range (k + 1), (fun ω : ℕ → S => ω (m + j)) ⁻¹' (F : Set S)ᶜ := by
    ext ω
    simp only [noHitWindow, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ =>
    (measurable_pi_apply (m + j)) (MeasurableSet.of_discrete)

/-- Fundamental finite-horizon taboo Markov identity: integrating `g (ω (m + k))` over paths
avoiding `F` throughout `[m, m + k]` equals `∫⁻ y, tabooOp κ F k g y ∂((κ ^ m) x)`. -/
private lemma lintegral_noHitWindow_eq {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] (κ : Kernel S S) [IsMarkovKernel κ]
    (F : Finset S) (x : S) (m k : ℕ) (g : S → ℝ≥0∞) :
    ∫⁻ ω in noHitWindow F m k, g (ω (m + k)) ∂(markovChainMeasure κ (Measure.dirac x)) =
      ∫⁻ y, tabooOp κ F k g y ∂((κ ^ m) x) := by
  induction k generalizing g with
  | zero =>
    have hset : noHitWindow F m 0 = (fun ω : ℕ → S => ω m) ⁻¹' (F : Set S)ᶜ := by
      ext ω; simp [noHitWindow]
    rw [hset, ← lintegral_indicator (measurable_pi_apply m MeasurableSet.of_discrete)]
    have hfn :
        (fun ω : ℕ → S => ((fun ω : ℕ → S => ω m) ⁻¹' (F : Set S)ᶜ).indicator
            (fun ω => g (ω (m + 0))) ω) =
          fun ω : ℕ → S => tabooOp κ F 0 g (ω m) := by
      ext ω; by_cases h : ω m ∈ F <;> simp [tabooOp, h]
    rw [hfn, ← lintegral_map Measurable.of_discrete (measurable_pi_apply m),
      markovChainMeasure_map_apply]
  | succ k ih =>
    have hsplit : noHitWindow F m (k + 1) =
        noHitWindow F m k ∩ ((fun ω : ℕ → S => ω (m + k + 1)) ⁻¹' (F : Set S)ᶜ) := by
      ext ω
      simp only [noHitWindow, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff, Finset.mem_coe]
      constructor
      · intro h; exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (k + 1) le_rfl⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact h2
        · exact h1 j (Nat.lt_succ_iff.mp hlt)
    rw [hsplit, ← lintegral_indicator
      ((measurableSet_noHitWindow F m k).inter
        (measurable_pi_apply (m + k + 1) MeasurableSet.of_discrete))]
    let Hset : Set ((i : ↥(Finset.Iic (m + k))) → S) :=
      {h | ∀ j (hj : j ≤ k), h ⟨m + j, Finset.mem_Iic.mpr (Nat.add_le_add_left hj m)⟩ ∉ F}
    have hHset_meas : MeasurableSet Hset := by
      have heq : Hset = ⋂ (j : Fin (k + 1)),
          (fun h : (i : ↥(Finset.Iic (m + k))) → S =>
            h ⟨m + j.1, Finset.mem_Iic.mpr (Nat.add_le_add_left (Nat.lt_succ_iff.mp j.2) m)⟩) ⁻¹'
            (F : Set S)ᶜ := by
        ext h
        simp only [Hset, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_compl_iff, Finset.mem_coe]
        exact ⟨fun hh j => hh j.1 (Nat.lt_succ_iff.mp j.2),
          fun hh j hj => hh ⟨j, Nat.lt_succ_iff.mpr hj⟩⟩
      rw [heq]
      exact MeasurableSet.iInter fun j => (measurable_pi_apply _) MeasurableSet.of_discrete
    let stepFn : ((i : ↥(Finset.Iic (m + k))) → S) → S → ℝ≥0∞ :=
      fun h y => Hset.indicator (fun _ => if y ∈ F then 0 else g y) h
    have hstepFn_meas : Measurable (Function.uncurry stepFn) := by
      have hpair : Function.uncurry stepFn =
          (Hset ×ˢ Set.univ).indicator
            ((fun y : S => if y ∈ F then 0 else g y) ∘ Prod.snd) := by
        ext ⟨h, y⟩; by_cases hh : h ∈ Hset <;> simp [stepFn, hh]
      rw [hpair]
      exact (Measurable.of_discrete.comp measurable_snd).indicator (hHset_meas.prod MeasurableSet.univ)
    have hind_eq :
        (noHitWindow F m k ∩ ((fun ω : ℕ → S => ω (m + k + 1)) ⁻¹' (F : Set S)ᶜ)).indicator
            (fun ω => g (ω (m + (k + 1)))) =
          fun ω => stepFn (Preorder.frestrictLe (m + k) ω) (ω (m + k + 1)) := by
      ext ω
      have hmem : Preorder.frestrictLe (m + k) ω ∈ Hset ↔ ω ∈ noHitWindow F m k := by
        simp [Hset, noHitWindow, Preorder.frestrictLe]
      rw [← Nat.add_assoc]
      by_cases h1 : ω ∈ noHitWindow F m k
      · by_cases h2 : ω (m + k + 1) ∈ F
        · simp [stepFn, hmem.mpr h1, h1, h2]
        · simp [stepFn, hmem.mpr h1, h1, h2]
      · simp [stepFn, mt hmem.mp h1, h1]
    rw [hind_eq, lintegral_markov_step κ x (m + k) hstepFn_meas]
    have hback :
        (fun ω : ℕ → S => ∫⁻ y, stepFn (Preorder.frestrictLe (m + k) ω) y ∂(κ (ω (m + k)))) =
          (noHitWindow F m k).indicator
            (fun ω => ∫⁻ y, (if y ∈ F then 0 else g y) ∂(κ (ω (m + k)))) := by
      ext ω
      have hmem : Preorder.frestrictLe (m + k) ω ∈ Hset ↔ ω ∈ noHitWindow F m k := by
        simp [Hset, noHitWindow, Preorder.frestrictLe]
      by_cases h1 : ω ∈ noHitWindow F m k
      · simp [stepFn, hmem.mpr h1, h1]
      · simp [stepFn, mt hmem.mp h1, h1]
    rw [hback, lintegral_indicator (measurableSet_noHitWindow F m k),
      ih (fun z => ∫⁻ y, (if y ∈ F then 0 else g y) ∂(κ z)), tabooOp_succ_right]

/-- First strictly positive return event at exact time `k` (`k ≥ 1`). -/
private def firstReturnAt {S : Type*} (x₀ : S) (k : ℕ) : Set (ℕ → S) :=
  {ω | (∀ j, 0 < j → j < k → ω j ≠ x₀) ∧ ω k = x₀}

/-- Measurability of `firstReturnAt x₀ k` on a countable space with measurable singletons. -/
private lemma measurableSet_firstReturnAt {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (x₀ : S) (k : ℕ) :
    MeasurableSet (firstReturnAt x₀ k) := by
  have heq : firstReturnAt x₀ k =
      (⋂ j ∈ Finset.Ioo 0 k, (fun ω : ℕ → S => ω j) ⁻¹' ({x₀} : Set S)ᶜ) ∩
      ((fun ω : ℕ → S => ω k) ⁻¹' {x₀}) := by
    ext ω
    simp only [firstReturnAt, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_Ioo, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j ⟨h0, hk⟩ => h1 j h0 hk, h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun j h0 hk => h1 j ⟨h0, hk⟩, h2⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun j _ =>
      (measurable_pi_apply j) MeasurableSet.of_discrete).inter
    ((measurable_pi_apply k) (measurableSet_singleton x₀))

/-- Post-return Markov factorization: for `k ≥ 1` and `d ≥ 0`,
`P_{x₀}(firstReturnAt x₀ k ∩ {ω | ω (k + d) ∈ A}) = P_{x₀}(firstReturnAt x₀ k) * (κ ^ d) x₀ A`. -/
private lemma prob_firstReturnAt_inter_apply {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (x₀ : S) (k d : ℕ)
    (A : Set S) :
    (markovChainMeasure κ (Measure.dirac x₀)) (firstReturnAt x₀ k ∩ {ω | ω (k + d) ∈ A}) =
      (markovChainMeasure κ (Measure.dirac x₀)) (firstReturnAt x₀ k) * (κ ^ d) x₀ A := by
  induction d generalizing A with
  | zero =>
    rw [Nat.add_zero, kernel_pow_zero_apply]
    by_cases hx : x₀ ∈ A
    · have hsub : firstReturnAt x₀ k ∩ {ω | ω k ∈ A} = firstReturnAt x₀ k := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro h; rw [h.2]; exact hx
      rw [hsub, Measure.dirac_apply' x₀ MeasurableSet.of_discrete, Set.indicator_of_mem hx,
        Pi.one_apply, mul_one]
    · have hemp : firstReturnAt x₀ k ∩ {ω | ω k ∈ A} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩; rw [h1.2] at h2; exact hx h2
      rw [hemp, measure_empty, Measure.dirac_apply' x₀ MeasurableSet.of_discrete,
        Set.indicator_of_notMem hx, mul_zero]
  | succ d ih =>
    let P := markovChainMeasure κ (Measure.dirac x₀)
    let Hset : Set ((i : ↥(Finset.Iic (k + d))) → S) :=
      {h | (∀ j (hj1 : 0 < j) (hj2 : j < k),
              h ⟨j, Finset.mem_Iic.mpr (le_trans hj2.le (Nat.le_add_right k d))⟩ ≠ x₀) ∧
            h ⟨k, Finset.mem_Iic.mpr (Nat.le_add_right k d)⟩ = x₀}
    have hHset_meas : MeasurableSet Hset := by
      have heq : Hset =
          (⋂ j : {j : ℕ // 0 < j ∧ j < k},
            (fun h : (i : ↥(Finset.Iic (k + d))) → S =>
              h ⟨j.1, Finset.mem_Iic.mpr (le_trans j.2.2.le (Nat.le_add_right k d))⟩) ⁻¹'
              ({x₀} : Set S)ᶜ) ∩
          ((fun h : (i : ↥(Finset.Iic (k + d))) → S =>
              h ⟨k, Finset.mem_Iic.mpr (Nat.le_add_right k d)⟩) ⁻¹' {x₀}) := by
        ext h
        simp only [Hset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.forall]
        exact ⟨fun ⟨h1, h2⟩ => ⟨fun j ⟨h0, hk⟩ => h1 j h0 hk, h2⟩,
          fun ⟨h1, h2⟩ => ⟨fun j h0 hk => h1 j ⟨h0, hk⟩, h2⟩⟩
      rw [heq]
      exact (MeasurableSet.iInter fun _ => (measurable_pi_apply _) MeasurableSet.of_discrete).inter
        ((measurable_pi_apply _) (measurableSet_singleton x₀))
    let stepFn : ((i : ↥(Finset.Iic (k + d))) → S) → S → ℝ≥0∞ :=
      fun h y => Hset.indicator (fun _ => A.indicator (fun _ => (1 : ℝ≥0∞)) y) h
    have hstepFn_meas : Measurable (Function.uncurry stepFn) := by
      have hpair : Function.uncurry stepFn =
          (Hset ×ˢ Set.univ).indicator
            ((fun y : S => A.indicator (fun _ => (1 : ℝ≥0∞)) y) ∘ Prod.snd) := by
        ext ⟨h, y⟩; by_cases hh : h ∈ Hset <;> simp [stepFn, hh]
      rw [hpair]
      exact (Measurable.of_discrete.comp measurable_snd).indicator (hHset_meas.prod MeasurableSet.univ)
    have hmeas_evt : MeasurableSet (firstReturnAt x₀ k ∩ {ω | ω (k + (d + 1)) ∈ A}) :=
      (measurableSet_firstReturnAt x₀ k).inter
        (show MeasurableSet ((fun ω : ℕ → S => ω (k + (d + 1))) ⁻¹' A) from
          measurable_pi_apply (k + (d + 1)) MeasurableSet.of_discrete)
    have hlhs :
        P (firstReturnAt x₀ k ∩ {ω | ω (k + (d + 1)) ∈ A}) =
          ∫⁻ ω, stepFn (Preorder.frestrictLe (k + d) ω) (ω (k + d + 1)) ∂P := by
      rw [← lintegral_indicator_one hmeas_evt]
      congr 1; ext ω
      have hmem : Preorder.frestrictLe (k + d) ω ∈ Hset ↔ ω ∈ firstReturnAt x₀ k := by
        simp [Hset, firstReturnAt, Preorder.frestrictLe]
      rw [← Nat.add_assoc]
      by_cases h1 : ω ∈ firstReturnAt x₀ k
      · by_cases h2 : ω (k + d + 1) ∈ A
        · simp [stepFn, hmem.mpr h1, h1, h2]
        · simp [stepFn, hmem.mpr h1, h1, h2]
      · simp [stepFn, mt hmem.mp h1, h1]
    rw [hlhs, lintegral_markov_step κ x₀ (k + d) hstepFn_meas]
    have hinner :
        (fun ω : ℕ → S => ∫⁻ y, stepFn (Preorder.frestrictLe (k + d) ω) y ∂(κ (ω (k + d)))) =
          (firstReturnAt x₀ k).indicator (fun ω => κ (ω (k + d)) A) := by
      ext ω
      have hmem : Preorder.frestrictLe (k + d) ω ∈ Hset ↔ ω ∈ firstReturnAt x₀ k := by
        simp [Hset, firstReturnAt, Preorder.frestrictLe]
      by_cases h1 : ω ∈ firstReturnAt x₀ k
      · simp only [stepFn, Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mpr h1)]
        exact lintegral_indicator_one MeasurableSet.of_discrete
      · simp [stepFn, mt hmem.mp h1, h1]
    rw [hinner, lintegral_indicator (measurableSet_firstReturnAt x₀ k)]
    have hpart :
        ∫⁻ ω in firstReturnAt x₀ k, κ (ω (k + d)) A ∂P =
          ∑' b : S, P (firstReturnAt x₀ k ∩ {ω | ω (k + d) = b}) * κ b A := by
      have hdecomp :
          firstReturnAt x₀ k = ⋃ b : S, (firstReturnAt x₀ k ∩ {ω | ω (k + d) = b}) := by
        ext ω; simp
      have hdisj : Pairwise fun b₁ b₂ : S =>
          Disjoint (firstReturnAt x₀ k ∩ {ω | ω (k + d) = b₁})
            (firstReturnAt x₀ k ∩ {ω | ω (k + d) = b₂}) := by
        intro b₁ b₂ hne
        refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
        exact h1.2.symm.trans h2.2
      have hmeas_piece : ∀ b : S, MeasurableSet (firstReturnAt x₀ k ∩ {ω | ω (k + d) = b}) :=
        fun b => (measurableSet_firstReturnAt x₀ k).inter
          (show MeasurableSet ((fun ω : ℕ → S => ω (k + d)) ⁻¹' {b}) from
            measurable_pi_apply (k + d) (measurableSet_singleton b))
      conv_lhs => rw [hdecomp]
      rw [lintegral_iUnion hmeas_piece hdisj]
      refine tsum_congr fun b => ?_
      have hconst :
          ∫⁻ ω in firstReturnAt x₀ k ∩ {ω | ω (k + d) = b}, κ (ω (k + d)) A ∂P =
            ∫⁻ _ in firstReturnAt x₀ k ∩ {ω | ω (k + d) = b}, κ b A ∂P := by
        refine setLIntegral_congr_fun (hmeas_piece b) fun ω hω => ?_
        have hEq : ω (k + d) = b := hω.2
        rw [hEq]
      rw [hconst, MeasureTheory.setLIntegral_const, mul_comm]
    rw [hpart]
    have hih : ∀ b : S,
        P (firstReturnAt x₀ k ∩ {ω | ω (k + d) = b}) = P (firstReturnAt x₀ k) * (κ ^ d) x₀ {b} :=
      fun b => ih {b}
    simp_rw [hih, mul_assoc, ENNReal.tsum_mul_left]
    congr 1
    rw [Kernel.pow_succ_apply_eq_lintegral κ d x₀ MeasurableSet.of_discrete,
      lintegral_countable']
    refine tsum_congr fun b => mul_comm _ _

/-- Strictly positive reachability from `Kernel.IsIrreducible Measure.count κ`: for EVERY pair
`x, y : S` (including `x = y`), there exists `n ≥ 1` with `(κ ^ n) x {y} > 0`. -/
private lemma exists_pos_step_pos {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (hirr : Kernel.IsIrreducible Measure.count κ) (x y : S) :
    ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) x {y} := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hsub : ∀ z : S, z = x
    · refine ⟨1, Nat.one_pos, ?_⟩
      have huniv : ({x} : Set S) = Set.univ := by ext z; simp [hsub z]
      rw [pow_one, huniv, measure_univ]
      exact zero_lt_one
    · push Not at hsub
      obtain ⟨z, hzx⟩ := hsub
      have hcnt_z : (0 : ℝ≥0∞) < Measure.count ({z} : Set S) := by simp
      have hcnt_x : (0 : ℝ≥0∞) < Measure.count ({x} : Set S) := by simp
      obtain ⟨m, hm⟩ := hirr.irreducible (measurableSet_singleton z) hcnt_z x
      obtain ⟨k, hk⟩ := hirr.irreducible (measurableSet_singleton x) hcnt_x z
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · rw [kernel_pow_zero_apply] at hm
          simp [hzx.symm] at hm
        · exact hpos
      refine ⟨m + k, Nat.add_pos_left hm_pos k, ?_⟩
      rw [Kernel.pow_add_apply_eq_lintegral κ m k x (measurableSet_singleton x),
        lintegral_countable']
      have hle : (κ ^ k) z {x} * (κ ^ m) x {z} ≤
          ∑' b : S, (κ ^ k) b {x} * (κ ^ m) x {b} :=
        ENNReal.le_tsum (f := fun b : S => (κ ^ k) b {x} * (κ ^ m) x {b}) z
      exact lt_of_lt_of_le (ENNReal.mul_pos hk.ne' hm.ne') hle
  · have hcnt_y : (0 : ℝ≥0∞) < Measure.count ({y} : Set S) := by simp
    obtain ⟨n, hn⟩ := hirr.irreducible (measurableSet_singleton y) hcnt_y x
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [kernel_pow_zero_apply] at hn
        simp [hxy] at hn
      · exact hpos
    exact ⟨n, hn_pos, hn⟩

/-- If `P_{x₀}(returnPaths x₀) < 1`, then the Green potential `∑' n, (κ ^ n) x₀ {x₀}` is finite. -/
private lemma green_potential_lt_top_of_return_lt_one {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (x₀ : S)
    (hlt : (markovChainMeasure κ (Measure.dirac x₀)) (returnPaths x₀) < 1) :
    (∑' n : ℕ, (κ ^ n) x₀ {x₀}) < ∞ := by
  classical
  let P := markovChainMeasure κ (Measure.dirac x₀)
  let p : ℝ≥0∞ := P (returnPaths x₀)
  have hret_union : returnPaths x₀ = ⋃ k : ℕ, firstReturnAt x₀ (k + 1) := by
    ext ω
    constructor
    · intro h
      rw [mem_returnPaths] at h
      let m := Nat.find h
      have hm : ω (m + 1) = x₀ := Nat.find_spec h
      refine Set.mem_iUnion.mpr ⟨m, ?_, hm⟩
      intro j hj0 hjm
      have hlt_m : j - 1 < m := by omega
      have hspec := Nat.find_min h hlt_m
      have hj_eq : j - 1 + 1 = j := by omega
      rwa [hj_eq] at hspec
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      exact mem_returnPaths.mpr ⟨k, hk.2⟩
  have hret_disj : Pairwise fun k₁ k₂ : ℕ =>
      Disjoint (firstReturnAt x₀ (k₁ + 1)) (firstReturnAt x₀ (k₂ + 1)) := by
    intro k₁ k₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact h2.1 (k₁ + 1) (Nat.succ_pos k₁) (Nat.succ_lt_succ hlt') h1.2
    · exact h1.1 (k₂ + 1) (Nat.succ_pos k₂) (Nat.succ_lt_succ hgt') h2.2
  have hp_eq : p = ∑' k : ℕ, P (firstReturnAt x₀ (k + 1)) := by
    dsimp only [p]
    rw [hret_union, measure_iUnion hret_disj (fun k => measurableSet_firstReturnAt x₀ (k + 1))]
  have hrenew : ∀ n : ℕ,
      (κ ^ (n + 1)) x₀ {x₀} =
        ∑ k ∈ Finset.range (n + 1), P (firstReturnAt x₀ (k + 1)) * (κ ^ (n - k)) x₀ {x₀} := by
    intro n
    have hmeas_at : (κ ^ (n + 1)) x₀ {x₀} = P {ω | ω (n + 1) = x₀} := by
      rw [← markovChainMeasure_map_apply κ x₀ (n + 1),
        Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton x₀)]
      rfl
    rw [hmeas_at]
    have hdecomp : {ω : ℕ → S | ω (n + 1) = x₀} =
        ⋃ k ∈ Finset.range (n + 1), (firstReturnAt x₀ (k + 1) ∩ {ω | ω (n + 1) = x₀}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      constructor
      · intro h
        have hex : ∃ m : ℕ, ω (m + 1) = x₀ := ⟨n, h⟩
        let m := Nat.find hex
        have hm_le : m ≤ n := Nat.find_min' hex h
        refine ⟨m, Nat.lt_succ_of_le hm_le, ⟨?_, Nat.find_spec hex⟩, h⟩
        intro j hj0 hjm
        have hspec := Nat.find_min hex (show j - 1 < m by omega)
        have hj_eq : j - 1 + 1 = j := by omega
        rwa [hj_eq] at hspec
      · rintro ⟨_, _, _, h⟩; exact h
    have hdisj_fin : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
        (fun k => firstReturnAt x₀ (k + 1) ∩ {ω | ω (n + 1) = x₀}) := by
      intro k₁ _ k₂ _ hne
      exact (hret_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    rw [hdecomp, measure_biUnion_finset hdisj_fin
      (fun k _ => (measurableSet_firstReturnAt x₀ (k + 1)).inter
        (show MeasurableSet ((fun ω : ℕ → S => ω (n + 1)) ⁻¹' {x₀}) from
          measurable_pi_apply (n + 1) (measurableSet_singleton x₀)))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : (k + 1) + (n - k) = n + 1 := by omega
    have hfact := prob_firstReturnAt_inter_apply κ x₀ (k + 1) (n - k) {x₀}
    rw [hidx] at hfact
    exact hfact
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (κ ^ n) x₀ {x₀}) ≤ (1 - p)⁻¹ := by
    intro N
    let S_N : ℝ≥0∞ := ∑ n ∈ Finset.range (N + 1), (κ ^ n) x₀ {x₀}
    have hS_split : S_N = 1 + ∑ n ∈ Finset.range N, (κ ^ (n + 1)) x₀ {x₀} := by
      dsimp only [S_N]
      rw [Finset.sum_range_succ', kernel_pow_zero_apply]
      simp [add_comm]
    have hS_le : S_N ≤ 1 + p * S_N := by
      conv_lhs => rw [hS_split]
      gcongr
      simp_rw [hrenew]
      have hswap :
          ∑ n ∈ Finset.range N,
            ∑ k ∈ Finset.range (n + 1), P (firstReturnAt x₀ (k + 1)) * (κ ^ (n - k)) x₀ {x₀} ≤
            ∑ k ∈ Finset.range N, P (firstReturnAt x₀ (k + 1)) * S_N := by
        have hstep_le : ∀ n ∈ Finset.range N,
            ∑ k ∈ Finset.range (n + 1), P (firstReturnAt x₀ (k + 1)) * (κ ^ (n - k)) x₀ {x₀} =
              ∑ k ∈ Finset.range N,
                if k ≤ n then P (firstReturnAt x₀ (k + 1)) * (κ ^ (n - k)) x₀ {x₀} else 0 := by
          intro n hn
          have hn' : n < N := Finset.mem_range.mp hn
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [Finset.sum_congr rfl hstep_le, Finset.sum_comm]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k < N := Finset.mem_range.mp hk
        have hsum_k :
            ∑ n ∈ Finset.range N,
                (if k ≤ n then P (firstReturnAt x₀ (k + 1)) * (κ ^ (n - k)) x₀ {x₀} else 0) =
              P (firstReturnAt x₀ (k + 1)) *
                ∑ m ∈ Finset.range (N - k), (κ ^ m) x₀ {x₀} := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun n _ => n - k) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂; omega
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨m + k, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          · intro _ _; rfl
        rw [hsum_k]
        gcongr
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      calc ∑ n ∈ Finset.range N,
              ∑ k ∈ Finset.range (n + 1), P (firstReturnAt x₀ (k + 1)) * (κ ^ (n - k)) x₀ {x₀}
          ≤ ∑ k ∈ Finset.range N, P (firstReturnAt x₀ (k + 1)) * S_N := hswap
        _ = (∑ k ∈ Finset.range N, P (firstReturnAt x₀ (k + 1))) * S_N := (Finset.sum_mul _ _ _).symm
        _ ≤ p * S_N := by
            have hle : ∑ k ∈ Finset.range N, P (firstReturnAt x₀ (k + 1)) ≤ p :=
              hp_eq ▸ ENNReal.sum_le_tsum (Finset.range N)
            gcongr
    have hS_fin : S_N ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.natCast_lt_top (N + 1)))
      calc S_N ≤ ∑ _n ∈ Finset.range (N + 1), (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun n _ => by
              calc (κ ^ n) x₀ {x₀} ≤ (κ ^ n) x₀ Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := kernel_pow_univ κ n x₀
        _ = ((N + 1 : ℕ) : ℝ≥0∞) := by simp
    have hp_fin : p ≠ ∞ := ne_of_lt (lt_trans hlt ENNReal.one_lt_top)
    have hmul_le : (1 - p) * S_N ≤ 1 := by
      have hadd : (1 - p) * S_N + p * S_N = S_N := by
        rw [← add_mul, tsub_add_cancel_of_le hlt.le, one_mul]
      have hpS_fin : p * S_N ≠ ∞ := ENNReal.mul_ne_top hp_fin hS_fin
      have hS_le' : (1 - p) * S_N + p * S_N ≤ 1 + p * S_N := hadd.symm ▸ hS_le
      exact (ENNReal.add_le_add_iff_right hpS_fin).mp hS_le'
    exact ENNReal.le_inv_iff_mul_le.mpr (by rwa [mul_comm])
  have htsum_le : (∑' n : ℕ, (κ ^ n) x₀ {x₀}) ≤ (1 - p)⁻¹ := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))) (hpartial N)
  have hinv_lt : (1 - p)⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)
  exact lt_of_le_of_lt htsum_le hinv_lt

/-- Finite-sum exchange with `tsum` in `ℝ≥0∞`. -/
private lemma ennreal_tsum_finsetSum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑ z ∈ s, g z k) = ∑ z ∈ s, ∑' k : ℕ, g z k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]

/-- Prefix-plus-tail decomposition for infinite sums in `ℝ≥0∞`. -/
private lemma ennreal_sum_add_tsum_nat_add (a : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑ n ∈ Finset.range m, a n) + (∑' k : ℕ, a (m + k)) = ∑' n : ℕ, a n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hshift : a m + ∑' k : ℕ, a (m + 1 + k) = ∑' k : ℕ, a (m + k) := by
      have hz := tsum_eq_zero_add' (f := fun k => a (m + k)) ENNReal.summable
      simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using hz.symm
    rw [hshift, ih]

/-- **Foster's Recurrence Criterion (`foster_recurrent`):**
Direct, self-contained kernel-checked discharge of `atlas-lean`
`WantedExt/Probability/FosterRecurrenceWanted.lean` (`MarkovChainRecurrence.foster_recurrent`).
An irreducible Markov chain on a countable state space with measurable singletons is recurrent if
a nonnegative function `f : S → ℝ≥0` has finite positive sublevel sets and nonpositive one-step
expectation outside a finite exceptional set `exceptional : Finset S`. -/
theorem foster_recurrent {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (irreducible : Kernel.IsIrreducible Measure.count κ) (exceptional : Finset S) (f : S → ℝ≥0)
    (drift : ∀ x ∉ exceptional, stepMean κ f x ≤ (f x : ℝ≥0∞))
    (finite_sublevels : ∀ r : ℝ≥0, 0 < r → {x : S | f x ≤ r}.Finite) : IsRecurrent κ := by
  classical
  intro x₀
  by_contra hne
  have hle1 : (markovChainMeasure κ (Measure.dirac x₀)) (returnPaths x₀) ≤ 1 := by
    calc (markovChainMeasure κ (Measure.dirac x₀)) (returnPaths x₀)
        ≤ (markovChainMeasure κ (Measure.dirac x₀)) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hlt1 : (markovChainMeasure κ (Measure.dirac x₀)) (returnPaths x₀) < 1 :=
    lt_of_le_of_ne hle1 hne
  have hgreen₀ : (∑' n : ℕ, (κ ^ n) x₀ {x₀}) < ∞ :=
    green_potential_lt_top_of_return_lt_one κ x₀ hlt1
  have hgreen_all : ∀ x z : S, (∑' n : ℕ, (κ ^ n) x {z}) < ∞ := by
    intro x z
    obtain ⟨m, _, hm⟩ := exists_pos_step_pos κ irreducible x₀ x
    obtain ⟨ℓ, _, hℓ⟩ := exists_pos_step_pos κ irreducible z x₀
    have hterm : ∀ n : ℕ,
        ((κ ^ m) x₀ {x} * (κ ^ ℓ) z {x₀}) * (κ ^ n) x {z} ≤
          (κ ^ (m + n + ℓ)) x₀ {x₀} := by
      intro n
      have h1 : (κ ^ m) x₀ {x} * (κ ^ n) x {z} ≤ (κ ^ (m + n)) x₀ {z} := by
        rw [Kernel.pow_add_apply_eq_lintegral κ m n x₀ (measurableSet_singleton z),
          lintegral_countable']
        calc (κ ^ m) x₀ {x} * (κ ^ n) x {z}
            = (κ ^ n) x {z} * (κ ^ m) x₀ {x} := mul_comm _ _
          _ ≤ ∑' b : S, (κ ^ n) b {z} * (κ ^ m) x₀ {b} :=
              ENNReal.le_tsum (f := fun b : S => (κ ^ n) b {z} * (κ ^ m) x₀ {b}) x
      have h2 : (κ ^ (m + n)) x₀ {z} * (κ ^ ℓ) z {x₀} ≤ (κ ^ (m + n + ℓ)) x₀ {x₀} := by
        rw [Kernel.pow_add_apply_eq_lintegral κ (m + n) ℓ x₀ (measurableSet_singleton x₀),
          lintegral_countable']
        calc (κ ^ (m + n)) x₀ {z} * (κ ^ ℓ) z {x₀}
            = (κ ^ ℓ) z {x₀} * (κ ^ (m + n)) x₀ {z} := mul_comm _ _
          _ ≤ ∑' b : S, (κ ^ ℓ) b {x₀} * (κ ^ (m + n)) x₀ {b} :=
              ENNReal.le_tsum (f := fun b : S => (κ ^ ℓ) b {x₀} * (κ ^ (m + n)) x₀ {b}) z
      calc ((κ ^ m) x₀ {x} * (κ ^ ℓ) z {x₀}) * (κ ^ n) x {z}
          = ((κ ^ m) x₀ {x} * (κ ^ n) x {z}) * (κ ^ ℓ) z {x₀} := mul_right_comm _ _ _
        _ ≤ (κ ^ (m + n)) x₀ {z} * (κ ^ ℓ) z {x₀} := by gcongr
        _ ≤ (κ ^ (m + n + ℓ)) x₀ {x₀} := h2
    have hmul_tsum :
        ((κ ^ m) x₀ {x} * (κ ^ ℓ) z {x₀}) * (∑' n : ℕ, (κ ^ n) x {z}) < ∞ := by
      rw [← ENNReal.tsum_mul_left]
      have hle_sum :
          (∑' n : ℕ, ((κ ^ m) x₀ {x} * (κ ^ ℓ) z {x₀}) * (κ ^ n) x {z}) ≤
            ∑' k : ℕ, (κ ^ k) x₀ {x₀} := by
        calc (∑' n : ℕ, ((κ ^ m) x₀ {x} * (κ ^ ℓ) z {x₀}) * (κ ^ n) x {z})
            ≤ ∑' n : ℕ, (κ ^ (m + n + ℓ)) x₀ {x₀} := ENNReal.tsum_le_tsum hterm
          _ ≤ ∑' k : ℕ, (κ ^ k) x₀ {x₀} := by
              refine ENNReal.tsum_comp_le_tsum_of_injective ?_ (fun k => (κ ^ k) x₀ {x₀})
              intro a b hab; dsimp only at hab; omega
      exact lt_of_le_of_lt hle_sum hgreen₀
    have hc_pos : (0 : ℝ≥0∞) < (κ ^ m) x₀ {x} * (κ ^ ℓ) z {x₀} :=
      ENNReal.mul_pos hm.ne' hℓ.ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hmul_tsum
    exact lt_irrefl ∞ hmul_tsum
  have htendsto_zero : ∀ x z : S, Filter.Tendsto (fun n => (κ ^ n) x {z}) Filter.atTop (nhds 0) :=
    fun x z => ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hgreen_all x z).ne
  -- Step 1: For every starting state `y`, staying outside `exceptional` forever has probability `0`.
  have hnohit_zero : ∀ y : S,
      (markovChainMeasure κ (Measure.dirac y)) (⋂ n : ℕ, noHitWindow exceptional 0 n) = 0 := by
    intro y
    let Py := markovChainMeasure κ (Measure.dirac y)
    let Ainf : Set (ℕ → S) := ⋂ n : ℕ, noHitWindow exceptional 0 n
    suffices hle : ∀ r : ℝ≥0, 0 < r → Py Ainf ≤ (f y : ℝ≥0∞) / (r : ℝ≥0∞) by
      by_contra hne0
      have hpos : (0 : ℝ≥0∞) < Py Ainf := pos_iff_ne_zero.mpr hne0
      have hdiv_fin : (f y : ℝ≥0∞) / Py Ainf ≠ ∞ :=
        ENNReal.div_ne_top ENNReal.coe_ne_top hpos.ne'
      obtain ⟨N : ℕ, hN⟩ := ENNReal.exists_nat_gt hdiv_fin
      have hr_pos : (0 : ℝ≥0) < ((N + 1 : ℕ) : ℝ≥0) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hbound := hle ((N + 1 : ℕ) : ℝ≥0) hr_pos
      have hmul : Py Ainf * ((N + 1 : ℕ) : ℝ≥0∞) ≤ (f y : ℝ≥0∞) := by
        have hcast : (((N + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) = ((N + 1 : ℕ) : ℝ≥0∞) := by simp
        rw [hcast] at hbound
        exact (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)))
          (Or.inl (ENNReal.natCast_ne_top (N + 1)))).mp hbound
      have hleN : ((N + 1 : ℕ) : ℝ≥0∞) ≤ (f y : ℝ≥0∞) / Py Ainf := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne')
          (Or.inl (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
            (by rw [measure_univ]; exact ENNReal.one_lt_top))))]
        rwa [mul_comm]
      have hltN : (N : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.lt_succ_self N
      exact absurd (lt_trans hN hltN) (not_lt.mpr hleN)
    intro r hr
    let Kr : Finset S := (finite_sublevels r hr).toFinset
    have hstep_n : ∀ n : ℕ, Py Ainf ≤ (∑ z ∈ Kr, (κ ^ n) y {z}) + (f y : ℝ≥0∞) / (r : ℝ≥0∞) := by
      intro n
      have hsub : Ainf ⊆ noHitWindow exceptional 0 n := Set.iInter_subset _ n
      have hsplit : noHitWindow exceptional 0 n ⊆
          (⋃ z ∈ Kr, {ω : ℕ → S | ω n = z}) ∪
            (noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)}) := by
        intro ω hω
        by_cases hle_r : f (ω n) ≤ r
        · left
          refine Set.mem_iUnion₂.mpr ⟨ω n, (Set.Finite.mem_toFinset _).mpr hle_r, rfl⟩
        · right
          exact ⟨hω, not_le.mp hle_r⟩
      have hmeas_union :
          Py (⋃ z ∈ Kr, {ω : ℕ → S | ω n = z}) ≤ ∑ z ∈ Kr, (κ ^ n) y {z} := by
        calc Py (⋃ z ∈ Kr, {ω : ℕ → S | ω n = z})
            ≤ ∑ z ∈ Kr, Py {ω : ℕ → S | ω n = z} := measure_biUnion_finset_le Kr _
          _ = ∑ z ∈ Kr, (κ ^ n) y {z} := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← markovChainMeasure_map_apply κ y n,
                Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton z)]
              rfl
      have hmarkov :
          Py (noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)}) ≤
            (f y : ℝ≥0∞) / (r : ℝ≥0∞) := by
        have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
        have hr_top : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
        rw [ENNReal.le_div_iff_mul_le (Or.inl hr_ne0) (Or.inl hr_top), mul_comm]
        have hmeas_gt : MeasurableSet (noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)}) :=
          (measurableSet_noHitWindow exceptional 0 n).inter
            (show MeasurableSet ((fun ω : ℕ → S => ω n) ⁻¹' {z : S | r < f z}) from
              measurable_pi_apply n MeasurableSet.of_discrete)
        calc (r : ℝ≥0∞) * Py (noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)})
            = ∫⁻ _ in noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)},
                (r : ℝ≥0∞) ∂Py := (MeasureTheory.setLIntegral_const _ _).symm
          _ ≤ ∫⁻ ω in noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)},
                (f (ω n) : ℝ≥0∞) ∂Py := by
              have hf_meas : Measurable (fun ω : ℕ → S => (f (ω n) : ℝ≥0∞)) :=
                (Measurable.of_discrete (f := fun z : S => (f z : ℝ≥0∞))).comp (measurable_pi_apply n)
              refine setLIntegral_mono_ae hf_meas.aemeasurable ?_
              exact ae_of_all _ fun ω hω => ENNReal.coe_le_coe.mpr hω.2.le
          _ ≤ ∫⁻ ω in noHitWindow exceptional 0 n, (f (ω n) : ℝ≥0∞) ∂Py :=
              lintegral_mono_set Set.inter_subset_left
          _ = ∫⁻ z, tabooOp κ exceptional n (fun u => (f u : ℝ≥0∞)) z ∂((κ ^ 0) y) := by
              simpa only [Nat.zero_add] using
                lintegral_noHitWindow_eq κ exceptional y 0 n (fun u => (f u : ℝ≥0∞))
          _ = tabooOp κ exceptional n (fun u => (f u : ℝ≥0∞)) y := by
              rw [kernel_pow_zero_apply, lintegral_dirac]
          _ ≤ (f y : ℝ≥0∞) := tabooOp_le_of_drift κ exceptional f drift n y
      calc Py Ainf
          ≤ Py (noHitWindow exceptional 0 n) := measure_mono hsub
        _ ≤ Py ((⋃ z ∈ Kr, {ω : ℕ → S | ω n = z}) ∪
              (noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)})) := measure_mono hsplit
        _ ≤ Py (⋃ z ∈ Kr, {ω : ℕ → S | ω n = z}) +
              Py (noHitWindow exceptional 0 n ∩ {ω : ℕ → S | r < f (ω n)}) :=
            measure_union_le _ _
        _ ≤ (∑ z ∈ Kr, (κ ^ n) y {z}) + (f y : ℝ≥0∞) / (r : ℝ≥0∞) :=
            add_le_add hmeas_union hmarkov
    have hsum_tendsto :
        Filter.Tendsto (fun n => ∑ z ∈ Kr, (κ ^ n) y {z}) Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _z ∈ Kr, (0 : ℝ≥0∞) := by simp
      rw [h0]
      exact tendsto_finsetSum Kr fun z _ => htendsto_zero y z
    have hrhs_tendsto :
        Filter.Tendsto (fun n => (∑ z ∈ Kr, (κ ^ n) y {z}) + (f y : ℝ≥0∞) / (r : ℝ≥0∞))
          Filter.atTop (nhds ((f y : ℝ≥0∞) / (r : ℝ≥0∞))) := by
      simpa using hsum_tendsto.add tendsto_const_nhds
    exact ge_of_tendsto' hrhs_tendsto hstep_n
  -- Step 2: For every shift `m : ℕ`, `P_{x₀}(∃ k ≥ m, ω k ∈ exceptional) = 1`.
  have htail_one : ∀ m : ℕ,
      (markovChainMeasure κ (Measure.dirac x₀)) (⋃ k : ℕ, {ω | ω (m + k) ∈ exceptional}) = 1 := by
    intro m
    let P := markovChainMeasure κ (Measure.dirac x₀)
    have hanti : Antitone (fun k => noHitWindow exceptional m k) := by
      intro k₁ k₂ hle ω hω j hj
      exact hω j (le_trans hj hle)
    have hmeas_w : ∀ k, MeasurableSet (noHitWindow exceptional m k) :=
      fun k => measurableSet_noHitWindow exceptional m k
    have hfin0 : P (noHitWindow exceptional m 0) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [measure_univ]; exact ENNReal.one_lt_top))
    have hinter_eq :
        P (⋂ k : ℕ, noHitWindow exceptional m k) = ⨅ k : ℕ, P (noHitWindow exceptional m k) :=
      hanti.measure_iInter (fun k => (hmeas_w k).nullMeasurableSet) ⟨0, hfin0⟩
    have hshift_eq : ∀ k : ℕ,
        P (noHitWindow exceptional m k) =
          ∫⁻ y, (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 k)
            ∂((κ ^ m) x₀) := by
      intro k
      have hl := lintegral_noHitWindow_eq κ exceptional x₀ m k (fun _ => (1 : ℝ≥0∞))
      simp only [setLIntegral_one] at hl
      rw [hl]
      refine lintegral_congr fun y => ?_
      have hr := lintegral_noHitWindow_eq κ exceptional y 0 k (fun _ => (1 : ℝ≥0∞))
      rw [setLIntegral_one, kernel_pow_zero_apply, lintegral_dirac] at hr
      exact hr.symm
    have hanti_fn :
        Antitone (fun k (y : S) =>
          (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 k)) := by
      intro k₁ k₂ hle y
      exact measure_mono fun ω hω j hj => hω j (le_trans hj hle)
    have hfin_int :
        (∫⁻ y, (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 0)
          ∂((κ ^ m) x₀)) ≠ ∞ := by
      have hle_one :
          (∫⁻ y, (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 0)
            ∂((κ ^ m) x₀)) ≤ 1 := by
        calc ∫⁻ y, (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 0)
                ∂((κ ^ m) x₀)
            ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂((κ ^ m) x₀) :=
              lintegral_mono fun y => by
                calc (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 0)
                    ≤ (markovChainMeasure κ (Measure.dirac y)) Set.univ :=
                      measure_mono (Set.subset_univ _)
                  _ = 1 := measure_univ
          _ = (κ ^ m) x₀ Set.univ := lintegral_one
          _ = 1 := kernel_pow_univ κ m x₀
      exact ne_of_lt (lt_of_le_of_lt hle_one ENNReal.one_lt_top)
    have hinter_zero : P (⋂ k : ℕ, noHitWindow exceptional m k) = 0 := by
      rw [hinter_eq]
      simp_rw [hshift_eq]
      rw [← lintegral_iInf (fun _ => Measurable.of_discrete) hanti_fn hfin_int]
      have hpoint : ∀ y : S,
          (⨅ k : ℕ, (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 k)) = 0 := by
        intro y
        have hanti_y : Antitone (fun k => noHitWindow exceptional 0 k) :=
          fun k₁ k₂ hle ω hω j hj => hω j (le_trans hj hle)
        have hfin_y : (markovChainMeasure κ (Measure.dirac y)) (noHitWindow exceptional 0 0) ≠ ∞ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
            (by rw [measure_univ]; exact ENNReal.one_lt_top))
        rw [← hanti_y.measure_iInter
          (fun k => (measurableSet_noHitWindow exceptional 0 k).nullMeasurableSet) ⟨0, hfin_y⟩]
        exact hnohit_zero y
      simp [hpoint]
    have hcompl :
        (⋃ k : ℕ, {ω : ℕ → S | ω (m + k) ∈ exceptional}) =
          (⋂ k : ℕ, noHitWindow exceptional m k)ᶜ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter,
        noHitWindow, not_forall, Classical.not_not]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩
    rw [hcompl, prob_compl_eq_one_sub
      (MeasurableSet.iInter fun k => measurableSet_noHitWindow exceptional m k),
      hinter_zero, tsub_zero]
  -- Step 3: Contradict `1 ≤ tail(m) → 0` using summability of `(κ ^ n) x₀ {z}` on finite `exceptional`.
  have htail_bound : ∀ m : ℕ,
      (1 : ℝ≥0∞) ≤ ∑ z ∈ exceptional, ∑' k : ℕ, (κ ^ (m + k)) x₀ {z} := by
    intro m
    calc (1 : ℝ≥0∞)
        = (markovChainMeasure κ (Measure.dirac x₀)) (⋃ k : ℕ, {ω | ω (m + k) ∈ exceptional}) :=
          (htail_one m).symm
      _ ≤ ∑' k : ℕ, (markovChainMeasure κ (Measure.dirac x₀)) {ω | ω (m + k) ∈ exceptional} :=
          measure_iUnion_le _
      _ = ∑' k : ℕ, (κ ^ (m + k)) x₀ (exceptional : Set S) := by
          refine tsum_congr fun k => ?_
          rw [← markovChainMeasure_map_apply κ x₀ (m + k),
            Measure.map_apply (measurable_pi_apply (m + k)) MeasurableSet.of_discrete]
          rfl
      _ ≤ ∑' k : ℕ, ∑ z ∈ exceptional, (κ ^ (m + k)) x₀ {z} := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have hfin_eq : (exceptional : Set S) = ⋃ z ∈ exceptional, ({z} : Set S) := by
            ext u; simp
          conv_lhs => rw [hfin_eq]
          exact measure_biUnion_finset_le exceptional _
      _ = ∑ z ∈ exceptional, ∑' k : ℕ, (κ ^ (m + k)) x₀ {z} :=
          ennreal_tsum_finsetSum exceptional (fun z k => (κ ^ (m + k)) x₀ {z})
  have htail_tendsto :
      Filter.Tendsto (fun m => ∑ z ∈ exceptional, ∑' k : ℕ, (κ ^ (m + k)) x₀ {z})
        Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _z ∈ exceptional, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_finsetSum exceptional fun z _ => ?_
    have hsum_fin := (hgreen_all x₀ z).ne
    have hpart_lim := ENNReal.tendsto_nat_tsum (fun n => (κ ^ n) x₀ {z})
    have hdiff : ∀ m : ℕ,
        (∑' k : ℕ, (κ ^ (m + k)) x₀ {z}) =
          (∑' n : ℕ, (κ ^ n) x₀ {z}) - ∑ n ∈ Finset.range m, (κ ^ n) x₀ {z} := by
      intro m
      have hsplit := ennreal_sum_add_tsum_nat_add (fun n => (κ ^ n) x₀ {z}) m
      have hfin_pref : (∑ n ∈ Finset.range m, (κ ^ n) x₀ {z}) ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (ENNReal.sum_le_tsum _) (hgreen_all x₀ z))
      have heq := congrArg (fun t => t - ∑ n ∈ Finset.range m, (κ ^ n) x₀ {z}) hsplit.symm
      have hsub_eq : (∑' n : ℕ, (κ ^ n) x₀ {z}) - ∑ n ∈ Finset.range m, (κ ^ n) x₀ {z} =
          ∑' k : ℕ, (κ ^ (m + k)) x₀ {z} := by
        simpa only [add_comm (∑ n ∈ Finset.range m, (κ ^ n) x₀ {z}),
          ENNReal.add_sub_cancel_right hfin_pref] using heq
      exact hsub_eq.symm
    simp_rw [hdiff]
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hpart_lim (Or.inl hsum_fin)
    simpa only [tsub_self] using hsub
  have h1_le_0 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' htail_tendsto htail_bound
  exact absurd h1_le_0 (by simp)

/-- **Lyapunov Drift to Foster Recurrence Bridge (`quadratic_lyapunov_drift_implies_foster_recurrent`):**
Any irreducible countable Markov chain on integer multicommodity queue lattices `S := V → C → ℕ`
whose quadratic Lyapunov potential `V_nat Q = ∑ i, ∑ c, (Q i c)^2` has nonpositive drift outside a
bounded `ℓ₁`-norm ball `{Q | ∑ i, ∑ c, Q i c ≤ M}` is recurrent (`IsRecurrent κ`) by `foster_recurrent`. -/
theorem quadratic_lyapunov_drift_implies_foster_recurrent
    {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [MeasurableSpace (V → C → ℕ)] [MeasurableSingletonClass (V → C → ℕ)]
    (κ : Kernel (V → C → ℕ) (V → C → ℕ)) [IsMarkovKernel κ]
    (irreducible : Kernel.IsIrreducible Measure.count κ)
    (M : ℕ)
    (hdrift : ∀ Q : V → C → ℕ, M < (∑ i : V, ∑ c : C, Q i c) →
      stepMean κ (fun q => ∑ i : V, ∑ c : C, ((q i c : ℝ≥0) ^ 2)) Q ≤
        ((∑ i : V, ∑ c : C, ((Q i c : ℝ≥0) ^ 2) : ℝ≥0) : ℝ≥0∞)) :
    IsRecurrent κ := by
  let f : (V → C → ℕ) → ℝ≥0 := fun q => ∑ i : V, ∑ c : C, ((q i c : ℝ≥0) ^ 2)
  have hsub : ∀ r : ℝ≥0, 0 < r → {Q : V → C → ℕ | f Q ≤ r}.Finite := by
    intro r _
    let N : ℕ := Nat.ceil (r : ℝ) + 1
    have hsub_box : {Q : V → C → ℕ | f Q ≤ r} ⊆ {Q | ∀ i c, Q i c ≤ N} := by
      intro Q hQ i c
      have hterm : ((Q i c : ℝ≥0) ^ 2) ≤ f Q := by
        calc ((Q i c : ℝ≥0) ^ 2)
            ≤ ∑ c' : C, ((Q i c' : ℝ≥0) ^ 2) :=
              Finset.single_le_sum (f := fun c' : C => ((Q i c' : ℝ≥0) ^ 2))
                (fun _ _ => bot_le) (Finset.mem_univ c)
          _ ≤ ∑ i' : V, ∑ c' : C, ((Q i' c' : ℝ≥0) ^ 2) :=
              Finset.single_le_sum (f := fun i' : V => ∑ c' : C, ((Q i' c' : ℝ≥0) ^ 2))
                (fun _ _ => Finset.sum_nonneg fun _ _ => bot_le) (Finset.mem_univ i)
      have hle_r : ((Q i c : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) := by
        exact_mod_cast le_trans hterm hQ
      have hq_le_sq : ((Q i c : ℕ) : ℝ) ≤ ((Q i c : ℕ) : ℝ) ^ 2 := by
        have hnat : Q i c ≤ Q i c * Q i c := Nat.le_mul_self (Q i c)
        have hcast : ((Q i c : ℕ) : ℝ) ≤ ((Q i c : ℕ) : ℝ) * ((Q i c : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [sq] using hcast
      have hle_real : ((Q i c : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hceil : (r : ℝ) ≤ (Nat.ceil (r : ℝ) : ℝ) := Nat.le_ceil (r : ℝ)
        have hN : (Nat.ceil (r : ℝ) : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
        linarith
      exact_mod_cast hle_real
    have hbox_fin : {Q : V → C → ℕ | ∀ i c, Q i c ≤ N}.Finite := by
      let e : (V → C → Fin (N + 1)) → (V → C → ℕ) := fun g i c => (g i c).1
      refine (Set.finite_range e).subset ?_
      intro Q hQ
      exact ⟨fun i c => ⟨Q i c, Nat.lt_succ_of_le (hQ i c)⟩, rfl⟩
    exact hbox_fin.subset hsub_box
  have hex_fin : {Q : V → C → ℕ | (∑ i : V, ∑ c : C, Q i c) ≤ M}.Finite := by
    have hsub_box : {Q : V → C → ℕ | (∑ i : V, ∑ c : C, Q i c) ≤ M} ⊆
        {Q | ∀ i c, Q i c ≤ M} := by
      intro Q hQ i c
      calc Q i c
          ≤ ∑ c' : C, Q i c' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        _ ≤ ∑ i' : V, ∑ c' : C, Q i' c' :=
            Finset.single_le_sum (f := fun i' => ∑ c' : C, Q i' c')
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ M := hQ
    let e : (V → C → Fin (M + 1)) → (V → C → ℕ) := fun g i c => (g i c).1
    have hbox_fin : {Q : V → C → ℕ | ∀ i c, Q i c ≤ M}.Finite :=
      (Set.finite_range e).subset fun Q hQ =>
        ⟨fun i c => ⟨Q i c, Nat.lt_succ_of_le (hQ i c)⟩, rfl⟩
    exact hbox_fin.subset hsub_box
  refine foster_recurrent κ irreducible hex_fin.toFinset f ?_ hsub
  intro Q hQ
  have hgt : M < ∑ i : V, ∑ c : C, Q i c := by
    rw [Set.Finite.mem_toFinset] at hQ
    exact not_le.mp hQ
  exact hdrift Q hgt

end FosterRecurrence

/-! ## Section 4: Concrete `2`-Hop `1 → 2 → sink` Witness (`λ = 2/5 < 1/2`) -/

/-- Exact linear drift `Q_1 (λ - μ_1) + Q_2 (μ_1 - μ_2)` of Backpressure on the `2`-hop
primary-interference tandem `1 → 2 → sink` at arrival rate `λ = 2/5 < 1/2`. -/
def twoHopBPDrift (q1 q2 : ℚ) : ℚ :=
  let w12 : ℚ := max 0 (q1 - q2)
  let w2s : ℚ := max 0 q2
  if w12 > w2s then q1 * ((2 / 5 : ℚ) - 1) + q2 * (1 - 0)
  else if w2s > 0 then q1 * ((2 / 5 : ℚ) - 0) + q2 * (0 - 1)
  else q1 * (2 / 5 : ℚ)

/-- Exact `20×`-scaled integer linear drift of Backpressure on `1 → 2 → sink` (`λ = 2/5`) for
decidable exhaustive grid verification over `[0..20]^2`. -/
def twoHopBPDriftScaled20 (q1 q2 : ℤ) : ℤ :=
  let w12 : ℤ := max 0 (q1 - q2)
  let w2s : ℤ := max 0 q2
  if w12 > w2s then -12 * q1 + 20 * q2
  else if w2s > 0 then 8 * q1 - 20 * q2
  else 8 * q1

/-- Exact linear drift `Q_1 (λ - μ_1) + Q_2 (μ_1 - μ_2)` of naive single-hop `max(Q_1, Q_2)`
scheduling on the same `2`-hop tandem `1 → 2 → sink` at `λ = 2/5`. -/
def twoHopNaiveDrift (q1 q2 : ℚ) : ℚ :=
  if q1 > q2 then q1 * ((2 / 5 : ℚ) - 1) + q2 * (1 - 0)
  else if q2 > 0 then q1 * ((2 / 5 : ℚ) - 0) + q2 * (0 - 1)
  else q1 * (2 / 5 : ℚ)

/-- **Universal `2`-Hop Backpressure Negative Drift (`twoHop_bp_drift_le_all`):**
For ALL nonnegative queue backlogs `q1, q2 ≥ 0` on `1 → 2 → sink` (`λ = 2/5`), Backpressure
guarantees linear drift `≤ -(1/20) q1 - (1/10) q2` (realizing convex split `(9/20, 11/20)`). -/
theorem twoHop_bp_drift_le_all (q1 q2 : ℚ) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    twoHopBPDrift q1 q2 ≤ -(1 / 20 : ℚ) * q1 - (1 / 10 : ℚ) * q2 := by
  unfold twoHopBPDrift
  simp only [max_eq_right hq2]
  by_cases h1 : q2 < max 0 (q1 - q2)
  · simp only [gt_iff_lt, h1, ite_true]
    have hq12 : q2 < q1 - q2 := by
      by_cases hsub : 0 ≤ q1 - q2
      · rwa [max_eq_right hsub] at h1
      · rw [max_eq_left (le_of_not_ge hsub)] at h1; linarith
    linarith
  · simp only [gt_iff_lt, h1, ite_false]
    by_cases h2 : 0 < q2
    · simp only [h2, ite_true]
      have hle : q1 - q2 ≤ q2 := le_trans (le_max_right 0 _) (not_lt.mp h1)
      linarith
    · simp only [h2, ite_false]
      have hq20 : q2 = 0 := le_antisymm (not_lt.mp h2) hq2
      have hle : q1 - q2 ≤ q2 := le_trans (le_max_right 0 _) (not_lt.mp h1)
      have hq10 : q1 = 0 := by linarith
      rw [hq10, hq20]; norm_num

/-- **Exhaustive `[0..20]^2` Verification (`twoHop_bp_drift_exhaustive_20x20`):**
Certifies `twoHopBPDrift q1 q2 ≤ -(1/20) q1 - (1/10) q2` across all `441` integer pairs in
`[0..20]^2`, paired with direct kernel-reduction certification (`decide`) of the `20×`-scaled
integer inequality `twoHopBPDriftScaled20 q1 q2 ≤ -q1 - 2 * q2`. -/
theorem twoHop_bp_drift_exhaustive_20x20 :
    (∀ q1 q2 : Fin 21,
      twoHopBPDrift (q1.1 : ℚ) (q2.1 : ℚ) ≤
        -(1 / 20 : ℚ) * (q1.1 : ℚ) - (1 / 10 : ℚ) * (q2.1 : ℚ)) ∧
    (∀ q1 q2 : Fin 21,
      twoHopBPDriftScaled20 (q1.1 : ℤ) (q2.1 : ℤ) ≤ -(q1.1 : ℤ) - 2 * (q2.1 : ℤ)) :=
  ⟨fun q1 q2 => twoHop_bp_drift_le_all _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _), by decide⟩

/-- **Naive Single-Hop Failure vs. Backpressure Witness at `(10, 9)` (`twoHop_naive_vs_bp_at_10_9`):**
At `(Q_1, Q_2) = (10, 9)` with `λ = 2/5 < 1/2`, naive single-hop `max(Q_1, Q_2)` serves link `1 → 2`
and incurs strictly positive drift `+3`, whereas Backpressure serves `2 → sink` (`W_{2,sink} = 9 > 1 = W_{12}`)
and achieves strictly negative drift `-5`. -/
theorem twoHop_naive_vs_bp_at_10_9 :
    twoHopNaiveDrift 10 9 = 3 ∧
    twoHopBPDrift 10 9 = -5 ∧
    (0 : ℚ) < twoHopNaiveDrift 10 9 ∧
    twoHopBPDrift 10 9 ≤ -(1 / 20 : ℚ) * 10 - (1 / 10 : ℚ) * 9 := by
  unfold twoHopNaiveDrift twoHopBPDrift
  norm_num

/-- Explicit `2`-hop network instance `1 → 2 → sink` (`Fin 3`, single commodity `Fin 1`, sink `2`)
with `2` primary-interference schedules (`0`: link `0 → 1`, `1`: link `1 → 2`). -/
def twoHopNet : MulticommodityNetwork (Fin 3) (Fin 1) 2 where
  dest _ := 2
  sched k i j :=
    if k = 0 ∧ i = 0 ∧ j = 1 then 1
    else if k = 1 ∧ i = 1 ∧ j = 2 then 1
    else 0
  sched_nonneg k i j := by split_ifs <;> norm_num
  hm_pos := by decide

/-- Arrival rate `λ = 2/5` at node `0` lies in the strict interior `Λ°` of `twoHopNet` with
uniform additive margin `ε = 1/20` (witnessed by schedule mix `(9/20, 11/20)`). -/
theorem twoHopNet_strictInterior_two_fifths :
    InStrictInterior twoHopNet (fun i _ => if i = 0 then (2 / 5 : ℝ) else 0) (1 / 20) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i c; dsimp only; split_ifs <;> norm_num
  · intro c; simp [twoHopNet]
  · refine ⟨fun k => if k = 0 then (9 / 20 : ℝ) else (11 / 20 : ℝ),
      fun _ i j => if i = 0 ∧ j = 1 then (9 / 20 : ℝ)
        else if i = 1 ∧ j = 2 then (11 / 20 : ℝ) else 0,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · intro c i j; dsimp only; split_ifs <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [twoHopNet]
    · intro c i hi
      fin_cases i
      · simp [twoHopNet]; norm_num
      · simp [twoHopNet]; norm_num
      · exact absurd rfl hi

end PNP.BackpressureMaxWeightLyapunovCore
