/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Bertsekas (1983) Totally Asynchronous Nested-Box Convergence Core

This module formalizes the continuous-time totally asynchronous fixed-point iteration framework of
D. P. Bertsekas, *"Distributed asynchronous computation of fixed points"* (*Mathematical
Programming* 27, 1983, 107–120, `doi:10.1007/bf02591967`):

1. **Exact Model Construction (`Section 1`):**
   Discharges the open `facebookresearch/atlas-lean` specification
   `WantedExt/ComputerScience/TotallyAsynchronousIterationModelWanted.lean` (lines 40–112),
   defining `Activity`, `Schedule`, `TransmissionIntervals`, `BufferHistory`, `IsSchedule`,
   `TransmissionsUninterrupted`, `ComputationRule`, `TransmissionRule`, `UpdateTimes`,
   `BuffersConstant`, `AssumptionA`, `ConvergenceQuestion`, and `totallyAsynchronousIterationModel`.
   It also formalizes the minimal non-Zeno regularity predicate `LocallyFiniteUpdates` and proves
   with an explicit Zeno witness (`zeno_locallyFiniteUpdates_necessary`) why local finiteness is
   necessary for continuous-time invariant persistence.

2. **Continuous-to-Discrete Stage Synchronization & Nested-Box Convergence (`Section 2`):**
   Promotes bare docstring comments (lines 84 and 86 in `formal-papers`
   `PaperLib/Optimization/FirstOrder/AsynchronousIteration/Contraction.lean`) strictly past discrete
   `ℕ`-indexed contractions (`AsynchronousIteration.lean`) to full continuous-time `EReal`
   nested-box convergence:
   - Defines Cartesian block-box systems (`IsBlockBox`, `BertsekasBoxSystem`) and coordinatewise
     shrinking (`ShrinksToCoordinatewise`), proving automatic fixed-point extraction
     (`fixedPoint_of_mem_all_boxes`).
   - Proves base-stage invariance (`bertsekas_base_stage_persistence`) by well-founded induction on
     the finite set of update times in `(0, t]`.
   - Constructs the explicit continuous-to-discrete stage synchronization sequence
     `AssumptionA → stageTime : ℕ → ℝ` (`bertsekas_stage_sync_step`,
     `bertsekas_stage_time_sequence`), proving `∀ k t j, stageTime k ≤ t → x t j ∈ S.box k` using
     disjoint activity intervals and own-buffer constancy during uninterrupted transmissions.
   - Proves the main **Bertsekas (1983) Totally Asynchronous Convergence Theorem**
     (`bertsekas83_totally_asynchronous_convergence`) yielding `ConvergenceQuestion I n X f x xStar`.

3. **Discrete-Time Totally Asynchronous Box & Weighted-Max Embeddings (`Section 3`):**
   Provides the discrete-time totally asynchronous model (`DiscreteAsyncSchedule`,
   `discreteAsyncIter`), proves discrete nested-box convergence
   (`bertsekas83_discrete_box_convergence`), and embeds real-valued weighted max-norm contractions
   directly into the continuous-time `EReal` model
   (`bertsekas83_weighted_max_contraction_continuous`).

4. **Non-Box Euclidean Contraction Divergence Counterexample (`Section 4`):**
   Constructs the exact rational `2 × 2` matrix
   `R = ![![-12/25, -16/25], ![16/25, -12/25]]` satisfying `‖R x‖₂ = (4/5) ‖x‖₂` for every
   `x ∈ ℝ²` (`‖R‖₂ = 4/5 < 1`, so Euclidean balls contract and synchronous iteration converges
   geometrically to `0`), together with an explicit locally finite continuous-time trajectory
   `(σ, τ, x) ∈ totallyAsynchronousIterationModel` that diverges geometrically at rate
   `≥ (28/25)^k → ∞` (`bertsekas83_euclidean_contraction_async_divergence`).
-/

set_option autoImplicit false

namespace PNP.BertsekasAsyncBoxConvergenceCore

open Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Totally Asynchronous Continuous-Time Iteration Model -/

section ContinuousModel

/-- A node computes, transmits its owned block, or idles. -/
inductive Activity where
  | compute
  | transmit
  | idle
  deriving DecidableEq

/-- Each node's activities, with their real start and end times. -/
abbrev Schedule (n : ℕ) := Fin n → Set (Activity × ℝ × ℝ)

/-- Transmission intervals, indexed first by sender and then by recipient. -/
abbrev TransmissionIntervals (n : ℕ) := Fin n → Fin n → Set (ℝ × ℝ)

/-- `x t j i` is coordinate `i` in node `j`'s local view at time `t`. -/
abbrev BufferHistory (I : Type*) (n : ℕ) := ℝ → Fin n → I → EReal

/-- Activities occupy nonoverlapping uninterrupted intervals, covering nonnegative time.
The half-open convention assigns a shared endpoint to the next activity; buffer updates
occur at the end of the preceding activity. -/
def IsSchedule (n : ℕ) (σ : Schedule n) : Prop :=
  (∀ j e, e ∈ σ j → 0 ≤ e.2.1 ∧ e.2.1 < e.2.2) ∧
  (∀ j, (σ j).PairwiseDisjoint fun e => Set.Ico e.2.1 e.2.2) ∧
  ∀ j t, 0 ≤ t → ∃ e ∈ σ j, t ∈ Set.Ico e.2.1 e.2.2

/-- A transmission to another node takes place during an uninterrupted transmitting
activity of its sender. Communications to different recipients can overlap. -/
def TransmissionsUninterrupted (n : ℕ) (σ : Schedule n)
    (τ : TransmissionIntervals n) : Prop :=
  ∀ m j a b, (a, b) ∈ τ m j → m ≠ j ∧ a < b ∧
    ∃ s u, (Activity.transmit, s, u) ∈ σ m ∧ s ≤ a ∧ b ≤ u

/-- At a computation's end, only the computing node's owned coordinates are updated,
using its local view at the start. That view must lie in the domain of `f`. -/
def ComputationRule (I : Type*) (n : ℕ) (owner : I → Fin n)
    (X : Set (I → EReal)) (f : X → X) (σ : Schedule n) (x : BufferHistory I n) : Prop :=
  ∀ j a b, (Activity.compute, a, b) ∈ σ j →
    ∃ hx : x a j ∈ X, ∀ i, owner i = j → x b j i = (f ⟨x a j, hx⟩).val i

/-- A completed transmission from `m` to `j` copies `m`'s owned buffer at its start. -/
def TransmissionRule (I : Type*) (n : ℕ) (owner : I → Fin n)
    (τ : TransmissionIntervals n) (x : BufferHistory I n) : Prop :=
  ∀ m j a b, (a, b) ∈ τ m j →
    ∀ i, owner i = m → x b j i = x a m i

/-- For `j = m`, the end times of node `j`'s computation intervals; for `j ≠ m`, the end times of
the transmission intervals from `m` to `j`. -/
def UpdateTimes (n : ℕ) (σ : Schedule n) (τ : TransmissionIntervals n)
    (j m : Fin n) : Set ℝ :=
  {t | (j = m ∧ ∃ a, (Activity.compute, a, t) ∈ σ j) ∨
    (j ≠ m ∧ ∃ a, (a, t) ∈ τ m j)}

/-- Each buffer is constant across any time window without an update to that buffer. -/
def BuffersConstant (I : Type*) (n : ℕ) (owner : I → Fin n)
    (σ : Schedule n) (τ : TransmissionIntervals n) (x : BufferHistory I n) : Prop :=
  ∀ j m s t, 0 ≤ s → s ≤ t → Disjoint (Set.Ioc s t) (UpdateTimes n σ τ j m) →
    ∀ i, owner i = m → x t j i = x s j i

/-- Assumption A: after every time, each node completes a computation and sends its
owned block to every other node within one sufficiently long future window. -/
def AssumptionA (n : ℕ) (σ : Schedule n) (τ : TransmissionIntervals n) : Prop :=
  ∀ j t, 0 ≤ t → ∃ t', t < t' ∧
    (∃ a b, t ≤ a ∧ b ≤ t' ∧ (Activity.compute, a, b) ∈ σ j) ∧
    ∀ m, m ≠ j → ∃ a b, t ≤ a ∧ b ≤ t' ∧ (a, b) ∈ τ j m

/-- The question of convergence to a fixed point, coordinatewise at every node. -/
def ConvergenceQuestion (I : Type*) (n : ℕ) (X : Set (I → EReal)) (f : X → X)
    (x : BufferHistory I n) (xStar : X) : Prop :=
  f xStar = xStar ∧ ∀ i j,
    Filter.Tendsto (fun t => x t j i) Filter.atTop (nhds (xStar.val i))

/-- **Totally Asynchronous Iteration Model (`totallyAsynchronousIterationModel`):**
Exact discharge of the open `atlas-lean` specification
`WantedExt/ComputerScience/TotallyAsynchronousIterationModelWanted.lean` (lines 40–112).
Packages the set of all `(σ, τ, x)` satisfying `IsSchedule`, `TransmissionsUninterrupted`,
`ComputationRule`, `TransmissionRule`, `BuffersConstant`, and `AssumptionA`, together with its
exact membership characterization. -/
def totallyAsynchronousIterationModel (I : Type*) (n : ℕ) (owner : I → Fin n)
    (X : Set (I → EReal)) (f : X → X) :
    {model : Set (Schedule n × TransmissionIntervals n × BufferHistory I n) // ∀ σ τ x,
      (σ, τ, x) ∈ model ↔ IsSchedule n σ ∧ TransmissionsUninterrupted n σ τ ∧
        ComputationRule I n owner X f σ x ∧ TransmissionRule I n owner τ x ∧
        BuffersConstant I n owner σ τ x ∧ AssumptionA n σ τ} :=
  ⟨{p | IsSchedule n p.1 ∧ TransmissionsUninterrupted n p.1 p.2.1 ∧
      ComputationRule I n owner X f p.1 p.2.2 ∧ TransmissionRule I n owner p.2.1 p.2.2 ∧
      BuffersConstant I n owner p.1 p.2.1 p.2.2 ∧ AssumptionA n p.1 p.2.1},
    fun _ _ _ => Iff.rfl⟩

/-- Non-Zeno regularity: every node-block pair `(j, m)` has only finitely many update times in any
bounded time prefix `(-∞, T]`. -/
def LocallyFiniteUpdates (n : ℕ) (σ : Schedule n) (τ : TransmissionIntervals n) : Prop :=
  ∀ j m (T : ℝ), (UpdateTimes n σ τ j m ∩ Set.Iic T).Finite

private lemma ico_disjoint_le_of_lt_end {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hdisj : Disjoint (Set.Ico a₁ b₁) (Set.Ico a₂ b₂))
    (hb : b₁ ≤ b₂) : b₁ ≤ a₂ := by
  by_contra hlt
  push Not at hlt
  by_cases ha : a₂ ≤ a₁
  · exact Set.disjoint_left.mp hdisj ⟨le_rfl, h1⟩ ⟨ha, lt_of_lt_of_le h1 hb⟩
  · push Not at ha
    exact Set.disjoint_left.mp hdisj ⟨le_of_lt ha, hlt⟩ ⟨le_rfl, h2⟩

private lemma compute_start_ge_of_end_ge {n : ℕ} {σ : Schedule n} (hσ : IsSchedule n σ)
    {j : Fin n} {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : (Activity.compute, a₁, b₁) ∈ σ j) (h2 : (Activity.compute, a₂, b₂) ∈ σ j)
    (hb : b₁ ≤ b₂) : a₁ ≤ a₂ := by
  by_cases heq : (Activity.compute, a₁, b₁) = (Activity.compute, a₂, b₂)
  · cases heq; exact le_rfl
  · have hlt1 := (hσ.1 j _ h1).2
    have hlt2 := (hσ.1 j _ h2).2
    have hdisj := hσ.2.1 j h1 h2 heq
    exact le_of_lt (lt_of_lt_of_le hlt1 (ico_disjoint_le_of_lt_end hlt1 hlt2 hdisj hb))

private lemma transmit_no_compute_update {n : ℕ} {σ : Schedule n} {τ : TransmissionIntervals n}
    (hσ : IsSchedule n σ) {m : Fin n} {s u : ℝ}
    (htr : (Activity.transmit, s, u) ∈ σ m) :
    Disjoint (Set.Ioc s u) (UpdateTimes n σ τ m m) := by
  refine Set.disjoint_left.mpr fun t ht hup => ?_
  rcases hup with ⟨_, a, hcomp⟩ | ⟨hne, _⟩
  · have hne_act : (Activity.compute, a, t) ≠ (Activity.transmit, s, u) := by
      intro h; cases h
    have hdisj := hσ.2.1 m hcomp htr hne_act
    have hlt_c := (hσ.1 m _ hcomp).2
    have hlt_t := (hσ.1 m _ htr).2
    by_cases ha : a ≤ s
    · exact Set.disjoint_left.mp hdisj ⟨ha, ht.1⟩ ⟨le_rfl, hlt_t⟩
    · push Not at ha
      exact Set.disjoint_left.mp hdisj ⟨le_rfl, hlt_c⟩ ⟨le_of_lt ha, lt_of_lt_of_le hlt_c ht.2⟩
  · exact hne rfl

/-- **Zeno Necessity Witness (`zeno_locallyFiniteUpdates_necessary`):**
Without `LocallyFiniteUpdates`, there exists a single-node model trajectory `(σ, τ, x)` for the
constant-zero map `f(y) = 0` with `x 0 0 () = 0` whose Zeno compute intervals
`[1 - 2^{-k}, 1 - 2^{-(k+1)})` accumulate at `t = 1` and permit `x t 0 () = 1 ≠ 0` throughout
`[1, 2)`, proving that non-Zeno local finiteness is essential for continuous-time persistence. -/
theorem zeno_locallyFiniteUpdates_necessary :
    let X : Set (Unit → EReal) := Set.univ
    let f : X → X := fun _ => ⟨fun _ => 0, trivial⟩
    ∃ σ τ x, (σ, τ, x) ∈ (totallyAsynchronousIterationModel Unit 1 (fun _ => 0) X f).1 ∧
      x 0 0 () = 0 ∧ x 1 0 () = 1 := by
  intro X f
  let zenoLeft : ℕ → ℝ := fun k => 1 - (2 : ℝ)⁻¹ ^ k
  let zenoRight : ℕ → ℝ := fun k => 1 - (2 : ℝ)⁻¹ ^ (k + 1)
  let σ : Schedule 1 := fun _ =>
    Set.range (fun k : ℕ => (Activity.compute, zenoLeft k, zenoRight k)) ∪
    Set.range (fun k : ℕ => (Activity.compute, (k + 1 : ℝ), (k + 2 : ℝ)))
  let τ : TransmissionIntervals 1 := fun _ _ => ∅
  let x : BufferHistory Unit 1 := fun t _ _ => if 1 ≤ t ∧ t < 2 then 1 else 0
  have hpow_pos : ∀ k : ℕ, (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := fun k => by positivity
  have hpow_le_one : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ k ≤ 1 := fun k =>
    pow_le_one₀ (by positivity) (by norm_num)
  have hpow_strict : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < (2 : ℝ)⁻¹ ^ k := fun k => by
    rw [pow_succ]; have hp := hpow_pos k; linarith
  have hpow_anti : Antitone (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) :=
    antitone_nat_of_succ_le fun k => le_of_lt (hpow_strict k)
  have hz_lt_one : ∀ k : ℕ, zenoRight k < 1 := fun k => by
    dsimp [zenoRight]; linarith [hpow_pos (k + 1)]
  have hz_nonneg : ∀ k : ℕ, 0 ≤ zenoLeft k := fun k => by
    dsimp [zenoLeft]; linarith [hpow_le_one k]
  have hz_lt : ∀ k : ℕ, zenoLeft k < zenoRight k := fun k => by
    dsimp [zenoLeft, zenoRight]; linarith [hpow_strict k]
  refine ⟨σ, τ, x, ?_, by simp [x], by simp [x]⟩
  rw [(totallyAsynchronousIterationModel Unit 1 (fun _ => 0) X f).2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro j e he
      rcases he with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨hz_nonneg k, hz_lt k⟩
      · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    · intro j e₁ he₁ e₂ he₂ hne
      rcases he₁ with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases he₂ with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
      · have hkne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
        refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hle : (2 : ℝ)⁻¹ ^ k₂ ≤ (2 : ℝ)⁻¹ ^ (k₁ + 1) := hpow_anti (Nat.succ_le_of_lt hlt)
          have hzr : zenoRight k₁ ≤ zenoLeft k₂ := by dsimp [zenoRight, zenoLeft]; linarith
          linarith [ht1.2, ht2.1]
        · have hle : (2 : ℝ)⁻¹ ^ k₁ ≤ (2 : ℝ)⁻¹ ^ (k₂ + 1) := hpow_anti (Nat.succ_le_of_lt hgt)
          have hzr : zenoRight k₂ ≤ zenoLeft k₁ := by dsimp [zenoRight, zenoLeft]; linarith
          linarith [ht2.2, ht1.1]
      · refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        have h1 : t < 1 := lt_trans ht1.2 (hz_lt_one k₁)
        have h2 : (1 : ℝ) ≤ t := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k₂]) ht2.1
        linarith
      · refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        have h1 : (1 : ℝ) ≤ t := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k₁]) ht1.1
        have h2 : t < 1 := lt_trans ht2.2 (hz_lt_one k₂)
        linarith
      · have hkne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
        refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hle : (k₁ + 2 : ℝ) ≤ (k₂ + 1 : ℝ) := by
            exact_mod_cast (show k₁ + 2 ≤ k₂ + 1 by omega)
          linarith [ht1.2, ht2.1]
        · have hle : (k₂ + 2 : ℝ) ≤ (k₁ + 1 : ℝ) := by
            exact_mod_cast (show k₂ + 2 ≤ k₁ + 1 by omega)
          linarith [ht2.2, ht1.1]
    · intro j t ht
      by_cases ht1 : t < 1
      · have hpos : 0 < 1 - t := by linarith
        have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k < 1 - t := by
          have htend : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          exact (htend.eventually (gt_mem_nhds hpos)).exists
        classical
        let k := Nat.find hex
        have hk_lt : (2 : ℝ)⁻¹ ^ k < 1 - t := Nat.find_spec hex
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
          rw [hk0, pow_zero] at hk_lt
          linarith
        refine ⟨(Activity.compute, zenoLeft (k - 1), zenoRight (k - 1)), Or.inl ⟨k - 1, rfl⟩, ?_, ?_⟩
        · have hge_prev : 1 - t ≤ (2 : ℝ)⁻¹ ^ (k - 1) :=
            le_of_not_gt (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos))
          dsimp [zenoLeft]; linarith
        · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
          dsimp [zenoRight]; rw [hsucc]; linarith
      · push Not at ht1
        let k := Nat.floor (t - 1)
        refine ⟨(Activity.compute, (k + 1 : ℝ), (k + 2 : ℝ)), Or.inr ⟨k, rfl⟩, ?_, ?_⟩
        · have := Nat.floor_le (sub_nonneg.mpr ht1); linarith
        · have := Nat.lt_floor_add_one (t - 1); linarith
  · intro m j a b h; exact False.elim h
  · intro j a b hab
    refine ⟨trivial, fun i _ => ?_⟩
    rcases hab with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hb : b = zenoRight k := by cases hk; rfl
      have hlt1 : b < 1 := hb ▸ hz_lt_one k
      have hnot : ¬ (1 ≤ b ∧ b < 2) := fun h => not_lt_of_ge h.1 hlt1
      simp [x, f, hnot]
    · have hb : b = (k + 2 : ℝ) := by cases hk; rfl
      have hge2 : (2 : ℝ) ≤ b := by rw [hb]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnot : ¬ (1 ≤ b ∧ b < 2) := fun h => not_lt_of_ge hge2 h.2
      simp [x, f, hnot]
  · intro m j a b h; exact False.elim h
  · intro j m s t _hst_nonneg hst hdisj i _
    by_cases hs12 : 1 ≤ s ∧ s < 2
    · by_cases ht2 : t < 2
      · have ht12 : 1 ≤ t ∧ t < 2 := ⟨le_trans hs12.1 hst, ht2⟩
        simp [x, hs12, ht12]
      · push Not at ht2
        exfalso
        have hmem_ioc : (2 : ℝ) ∈ Set.Ioc s t := ⟨hs12.2, ht2⟩
        have hmem_up : (2 : ℝ) ∈ UpdateTimes 1 σ τ j m :=
          Or.inl ⟨Subsingleton.elim j m, 1, Or.inr ⟨0, by norm_num⟩⟩
        exact Set.disjoint_left.mp hdisj hmem_ioc hmem_up
    · by_cases ht12 : 1 ≤ t ∧ t < 2
      · exfalso
        have hslt1 : s < 1 := by
          by_contra hsge1
          push Not at hsge1
          exact hs12 ⟨hsge1, lt_of_le_of_lt hst ht12.2⟩
        have hpos : 0 < 1 - s := by linarith
        have htend : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
        have hmem_ioc : zenoRight k ∈ Set.Ioc s t := by
          refine ⟨?_, le_trans (le_of_lt (hz_lt_one k)) ht12.1⟩
          dsimp [zenoRight]; linarith
        have hmem_up : zenoRight k ∈ UpdateTimes 1 σ τ j m :=
          Or.inl ⟨Subsingleton.elim j m, zenoLeft k, Or.inl ⟨k, rfl⟩⟩
        exact Set.disjoint_left.mp hdisj hmem_ioc hmem_up
      · simp [x, hs12, ht12]
  · intro j t _ht
    let k := Nat.floor t + 1
    refine ⟨(k + 2 : ℝ), ?_, ?_, fun m hm => absurd (Subsingleton.elim m j) hm⟩
    · have := Nat.lt_floor_add_one t
      have hk : (k : ℝ) = (Nat.floor t : ℝ) + 1 := by simp [k]
      linarith
    · refine ⟨(k + 1 : ℝ), (k + 2 : ℝ), ?_, le_rfl, Or.inr ⟨k, rfl⟩⟩
      have := Nat.lt_floor_add_one t
      have hk : (k : ℝ) = (Nat.floor t : ℝ) + 1 := by simp [k]
      linarith

end ContinuousModel

/-! ## Section 2: Nested-Box Conditions & `F1` Continuous-to-Discrete Stage Synchronization -/

section NestedBoxes

/-- **Box Condition (`IsBlockBox`):** A set `S ⊆ (I → EReal)` is a Cartesian product across the
coordinate blocks owned by nodes `0, ..., n - 1`: a vector `y` lies in `S` iff on every node's
block `m : Fin n`, `y` agrees with some element `z ∈ S`. -/
def IsBlockBox {I : Type*} {n : ℕ} (owner : I → Fin n) (S : Set (I → EReal)) : Prop :=
  ∀ y : I → EReal, y ∈ S ↔ ∀ m : Fin n, ∃ z ∈ S, ∀ i, owner i = m → y i = z i

/-- **Bertsekas (1983) Nested-Box System (`BertsekasBoxSystem`):**
A nested sequence of Cartesian block boxes `box (k + 1) ⊆ box k ⊆ X` satisfying the Synchronous
Convergence inclusion `y ∈ box k → f y ∈ box (k + 1)`. -/
structure BertsekasBoxSystem (I : Type*) (n : ℕ) (owner : I → Fin n)
    (X : Set (I → EReal)) (f : X → X) where
  -- The stage-`k` Cartesian block box `X(k)`.
  box : ℕ → Set (I → EReal)
  -- Every box lies inside the domain `X` of `f`.
  subset_domain : ∀ k, box k ⊆ X
  -- Nested monotonicity: `X(k + 1) ⊆ X(k)`.
  antitone : ∀ k, box (k + 1) ⊆ box k
  -- Box condition: each `X(k)` is a Cartesian product over owner blocks.
  isBlockBox : ∀ k, IsBlockBox owner (box k)
  -- Synchronous convergence inclusion: `f(X(k)) ⊆ X(k + 1)`.
  synchronous_step : ∀ k (y : X), y.val ∈ box k → (f y).val ∈ box (k + 1)

/-- Coordinatewise shrinking of a box sequence to a limit point `xStar : I → EReal`. -/
def ShrinksToCoordinatewise {I : Type*} (box : ℕ → Set (I → EReal)) (xStar : I → EReal) : Prop :=
  ∀ i : I, ∀ U ∈ nhds (xStar i), ∃ K : ℕ, ∀ k ≥ K, ∀ y ∈ box k, y i ∈ U

/-- Monotonicity of `S.box` across arbitrary indices `k₁ ≤ k₂`. -/
theorem BertsekasBoxSystem.box_antitone {I : Type*} {n : ℕ} {owner : I → Fin n}
    {X : Set (I → EReal)} {f : X → X} (S : BertsekasBoxSystem I n owner X f) :
    Antitone S.box :=
  antitone_nat_of_succ_le S.antitone

/-- **Automatic Fixed-Point Extraction (`fixedPoint_of_mem_all_boxes`):**
If `xStar : X` belongs to every nested box `S.box k` and `S.box` shrinks coordinatewise to
`xStar.val`, then `f xStar = xStar` automatically by Hausdorffness of `EReal`. -/
theorem fixedPoint_of_mem_all_boxes {I : Type*} {n : ℕ} {owner : I → Fin n}
    {X : Set (I → EReal)} {f : X → X} (S : BertsekasBoxSystem I n owner X f)
    {xStar : X} (hmem : ∀ k, xStar.val ∈ S.box k)
    (hshrink : ShrinksToCoordinatewise S.box xStar.val) :
    f xStar = xStar := by
  apply Subtype.ext
  funext i
  by_contra hne
  obtain ⟨U, V, hUopen, hVopen, hfxU, hxV, hUV⟩ := t2_separation hne
  obtain ⟨K', hK'⟩ := hshrink i V (hVopen.mem_nhds hxV)
  have hmem_step : (f xStar).val ∈ S.box (K' + 1) := S.synchronous_step K' xStar (hmem K')
  have hinV : (f xStar).val i ∈ V := hK' (K' + 1) (Nat.le_succ K') _ hmem_step
  exact Set.disjoint_left.mp hUV hfxU hinV

private lemma exists_last_update_or_disjoint {n : ℕ} {σ : Schedule n} {τ : TransmissionIntervals n}
    (hlf : LocallyFiniteUpdates n σ τ) (j m : Fin n) {t : ℝ} :
    Disjoint (Set.Ioc 0 t) (UpdateTimes n σ τ j m) ∨
    ∃ s ∈ UpdateTimes n σ τ j m, 0 < s ∧ s ≤ t ∧
      Disjoint (Set.Ioc s t) (UpdateTimes n σ τ j m) := by
  let Sset : Set ℝ := UpdateTimes n σ τ j m ∩ Set.Ioc 0 t
  have hfin : Sset.Finite := (hlf j m t).subset (fun x hx => ⟨hx.1, hx.2.2⟩)
  by_cases hemp : Sset = ∅
  · left
    refine Set.disjoint_left.mpr fun r hr hup => ?_
    have : r ∈ Sset := ⟨hup, hr⟩
    rw [hemp] at this
    exact this
  · right
    have hne : Sset.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    classical
    let F : Finset ℝ := hfin.toFinset
    have hFne : F.Nonempty := by
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, hfin.mem_toFinset.mpr hr⟩
    let s := F.max' hFne
    have hs_mem : s ∈ Sset := hfin.mem_toFinset.mp (Finset.max'_mem F hFne)
    refine ⟨s, hs_mem.1, hs_mem.2.1, hs_mem.2.2, ?_⟩
    refine Set.disjoint_left.mpr fun r hr hup => ?_
    have hr_S : r ∈ Sset := ⟨hup, lt_trans hs_mem.2.1 hr.1, hr.2⟩
    have hr_le : r ≤ s := Finset.le_max' F r (hfin.mem_toFinset.mpr hr_S)
    exact not_lt_of_ge hr_le hr.1

/-- **Base-Stage Persistence (`bertsekas_base_stage_persistence`):**
Under `LocallyFiniteUpdates`, if every node's initial view `x 0 j` lies in `S.box 0`, then every
node's local view `x t j` remains in `S.box 0` for all `t ≥ 0`. -/
theorem bertsekas_base_stage_persistence {I : Type*} {n : ℕ} {owner : I → Fin n}
    {X : Set (I → EReal)} {f : X → X}
    {σ : Schedule n} {τ : TransmissionIntervals n} {x : BufferHistory I n}
    (hmodel : (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1)
    (hlf : LocallyFiniteUpdates n σ τ)
    (S : BertsekasBoxSystem I n owner X f)
    (hinit : ∀ j, x 0 j ∈ S.box 0) :
    ∀ t : ℝ, 0 ≤ t → ∀ j : Fin n, x t j ∈ S.box 0 := by
  rw [(totallyAsynchronousIterationModel I n owner X f).2] at hmodel
  rcases hmodel with ⟨hσ, hτ, hcomp, htr, hconst, _hA⟩
  intro T hT
  -- Collect all update times across all `(j, m)` in `(0, T]`.
  let Uset : Set ℝ := (⋃ j : Fin n, ⋃ m : Fin n, UpdateTimes n σ τ j m) ∩ Set.Ioc 0 T
  have hUfin : Uset.Finite := by
    have hunion : (⋃ j : Fin n, ⋃ m : Fin n, UpdateTimes n σ τ j m ∩ Set.Iic T).Finite :=
      Set.finite_iUnion fun j => Set.finite_iUnion fun m => hlf j m T
    refine hunion.subset fun r hr => ?_
    rcases hr with ⟨hr1, hr2⟩
    simp only [Set.mem_iUnion] at hr1 ⊢
    rcases hr1 with ⟨j, m, hjm⟩
    exact ⟨j, m, hjm, hr2.2⟩
  classical
  let Ufin : Finset ℝ := hUfin.toFinset
  have hstrong : ∀ N : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ T →
      (Ufin.filter (fun r => r ≤ t)).card ≤ N → ∀ j : Fin n, x t j ∈ S.box 0 := by
    intro N
    induction N with
    | zero =>
      intro t ht0 htT hcard j
      rw [S.isBlockBox 0]
      intro m
      refine ⟨x 0 j, hinit j, ?_⟩
      have hdisj : Disjoint (Set.Ioc 0 t) (UpdateTimes n σ τ j m) := by
        refine Set.disjoint_left.mpr fun r hr hup => ?_
        have hrU : r ∈ Uset := by
          refine ⟨?_, hr.1, le_trans hr.2 htT⟩
          simp only [Set.mem_iUnion]
          exact ⟨j, m, hup⟩
        have hrF : r ∈ Ufin.filter (fun r => r ≤ t) :=
          Finset.mem_filter.mpr ⟨hUfin.mem_toFinset.mpr hrU, hr.2⟩
        have hpos : 0 < (Ufin.filter (fun r => r ≤ t)).card := Finset.card_pos.mpr ⟨r, hrF⟩
        omega
      exact hconst j m 0 t le_rfl ht0 hdisj
    | succ N ih =>
      intro t ht0 htT hcard j
      rw [S.isBlockBox 0]
      intro m
      rcases exists_last_update_or_disjoint hlf j m (t := t) with hdisj | ⟨s, hsup, hs0, hst, hdisj⟩
      · exact ⟨x 0 j, hinit j, hconst j m 0 t le_rfl ht0 hdisj⟩
      · have hcard_lt : ∀ a : ℝ, 0 ≤ a → a < s →
            (Ufin.filter (fun r => r ≤ a)).card ≤ N := by
          intro a _ha0 has
          have hsub : Ufin.filter (fun r => r ≤ a) ⊂ Ufin.filter (fun r => r ≤ t) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨s, ?_, ?_⟩
              · have hsU : s ∈ Uset := by
                  refine ⟨?_, hs0, le_trans hst htT⟩
                  simp only [Set.mem_iUnion]; exact ⟨j, m, hsup⟩
                exact Finset.mem_filter.mpr ⟨hUfin.mem_toFinset.mpr hsU, hst⟩
              · intro hmem
                have := (Finset.mem_filter.mp hmem).2
                linarith
            · intro r hr
              rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩
              exact Finset.mem_filter.mpr ⟨hr1, le_trans (le_of_lt (lt_of_le_of_lt hr2 has)) hst⟩
          have hlt := Finset.card_lt_card hsub
          omega
        rcases hsup with ⟨rfl, a, hca⟩ | ⟨hne, a, hta⟩
        · have ha0 := (hσ.1 j _ hca).1
          have has := (hσ.1 j _ hca).2
          have hxa : x a j ∈ S.box 0 :=
            ih a ha0 (le_trans (le_of_lt has) (le_trans hst htT)) (hcard_lt a ha0 has) j
          obtain ⟨hx_dom, hfeq⟩ := hcomp j a s hca
          refine ⟨(f ⟨x a j, hx_dom⟩).val, S.antitone 0 (S.synchronous_step 0 ⟨x a j, hx_dom⟩ hxa), ?_⟩
          intro i hi
          rw [hconst j j s t (le_of_lt hs0) hst hdisj i hi, hfeq i hi]
        · obtain ⟨_, has, s', u', htr', hs'a, _⟩ := hτ m j a s hta
          have ha0 : 0 ≤ a := le_trans (hσ.1 m _ htr').1 hs'a
          have hxa : x a m ∈ S.box 0 :=
            ih a ha0 (le_trans (le_of_lt has) (le_trans hst htT)) (hcard_lt a ha0 has) m
          refine ⟨x a m, hxa, ?_⟩
          intro i hi
          rw [hconst j m s t (le_of_lt hs0) hst hdisj i hi, htr m j a s hta i hi]
  exact hstrong (Ufin.filter (fun r => r ≤ T)).card T hT le_rfl le_rfl

/-- **Stage Synchronization Step (`bertsekas_stage_sync_step`):**
Given a stage time `t_k ≥ 0` after which all local buffers lie in `S.box k`, `AssumptionA`
produces a strictly larger stage time `t_{k+1} > t_k` after which all local buffers lie in
`S.box (k + 1)`. -/
theorem bertsekas_stage_sync_step {I : Type*} {n : ℕ} {owner : I → Fin n}
    {X : Set (I → EReal)} {f : X → X}
    {σ : Schedule n} {τ : TransmissionIntervals n} {x : BufferHistory I n}
    (hmodel : (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1)
    (hlf : LocallyFiniteUpdates n σ τ)
    (S : BertsekasBoxSystem I n owner X f)
    {k : ℕ} {tk : ℝ} (htk0 : 0 ≤ tk)
    (hstage : ∀ t ≥ tk, ∀ j : Fin n, x t j ∈ S.box k) :
    ∃ tk1 : ℝ, tk < tk1 ∧ ∀ t ≥ tk1, ∀ j : Fin n, x t j ∈ S.box (k + 1) := by
  rw [(totallyAsynchronousIterationModel I n owner X f).2] at hmodel
  rcases hmodel with ⟨hσ, hτ, hcomp, htr, hconst, hA⟩
  classical
  -- Phase 1: Wait until every node completes at least one computation started ≥ tk.
  have hcomp_ex : ∀ j : Fin n, ∃ u : ℝ, tk < u ∧
      ∃ a b, tk ≤ a ∧ b ≤ u ∧ (Activity.compute, a, b) ∈ σ j := by
    intro j
    obtain ⟨u, htu, hcab, _⟩ := hA j tk htk0
    exact ⟨u, htu, hcab⟩
  choose u hu_gt a_c b_c ha_c hb_c hσ_c using hcomp_ex
  let sk : ℝ := Finset.univ.sup' ⟨none, by simp⟩ (fun j : Option (Fin n) =>
    match j with | none => tk + 1 | some m => u m)
  have htk_lt_sk : tk < sk := by
    have hle : tk + 1 ≤ sk := Finset.le_sup' (f := fun j : Option (Fin n) =>
      match j with | none => tk + 1 | some m => u m) (Finset.mem_univ none)
    linarith
  have hu_le_sk : ∀ j : Fin n, u j ≤ sk := fun j =>
    Finset.le_sup' (f := fun o : Option (Fin n) =>
      match o with | none => tk + 1 | some m => u m) (Finset.mem_univ (some j))
  have hsk0 : 0 ≤ sk := le_of_lt (lt_of_le_of_lt htk0 htk_lt_sk)
  -- Own-block lemma: for every t ≥ sk and every node j, block j of x t j lies in S.box (k + 1).
  have hown : ∀ t ≥ sk, ∀ j : Fin n, ∃ z ∈ S.box (k + 1), ∀ i, owner i = j → x t j i = z i := by
    intro t ht j
    have hbj_le_t : b_c j ≤ t := le_trans (hb_c j) (le_trans (hu_le_sk j) ht)
    have hbj_pos : 0 < b_c j := lt_of_le_of_lt (le_trans htk0 (ha_c j)) (hσ.1 j _ (hσ_c j)).2
    rcases exists_last_update_or_disjoint hlf j j (t := t) with hdisj | ⟨s, hsup, hs0, hst, hdisj⟩
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨hbj_pos, hbj_le_t⟩ (Or.inl ⟨rfl, a_c j, hσ_c j⟩)
    · have hbj_le_s : b_c j ≤ s := by
        by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp hdisj ⟨hlt, hbj_le_t⟩ (Or.inl ⟨rfl, a_c j, hσ_c j⟩)
      rcases hsup with ⟨_, a', hca'⟩ | ⟨hne, _⟩
      · have ha'_ge : tk ≤ a' := le_trans (ha_c j) (compute_start_ge_of_end_ge hσ (hσ_c j) hca' hbj_le_s)
        have hxa' : x a' j ∈ S.box k := hstage a' ha'_ge j
        obtain ⟨hx_dom, hfeq⟩ := hcomp j a' s hca'
        refine ⟨(f ⟨x a' j, hx_dom⟩).val, S.synchronous_step k ⟨x a' j, hx_dom⟩ hxa', ?_⟩
        intro i hi
        rw [hconst j j s t (le_of_lt hs0) hst hdisj i hi, hfeq i hi]
      · exact absurd rfl hne
  -- Phase 2: Wait until every node m transmits its fresh own block to every j ≠ m after sk.
  have htr_ex : ∀ m : Fin n, ∃ v : ℝ, sk < v ∧
      ∀ j : Fin n, j ≠ m → ∃ c d, sk ≤ c ∧ d ≤ v ∧ (c, d) ∈ τ m j := by
    intro m
    obtain ⟨v, hsv, _, hsend⟩ := hA m sk hsk0
    exact ⟨v, hsv, hsend⟩
  choose v hv_gt hsend using htr_ex
  let tk1 : ℝ := Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
    match o with | none => sk + 1 | some m => v m)
  have hsk_lt_tk1 : sk < tk1 := by
    have hle : sk + 1 ≤ tk1 := Finset.le_sup' (f := fun o : Option (Fin n) =>
      match o with | none => sk + 1 | some m => v m) (Finset.mem_univ none)
    linarith
  have hv_le_tk1 : ∀ m : Fin n, v m ≤ tk1 := fun m =>
    Finset.le_sup' (f := fun o : Option (Fin n) =>
      match o with | none => sk + 1 | some m => v m) (Finset.mem_univ (some m))
  refine ⟨tk1, lt_trans htk_lt_sk hsk_lt_tk1, ?_⟩
  intro t ht j
  rw [S.isBlockBox (k + 1)]
  intro m
  by_cases hjm : j = m
  · subst hjm
    exact hown t (le_trans (le_of_lt hsk_lt_tk1) ht) j
  · obtain ⟨c₁, d₁, hsk_c₁, hd₁_v, hcd₁⟩ := hsend m j hjm
    have hd₁_le_t : d₁ ≤ t := le_trans hd₁_v (le_trans (hv_le_tk1 m) ht)
    obtain ⟨_, hc₁d₁, s₁, u₁, htr₁, hs₁c₁, hd₁u₁⟩ := hτ m j c₁ d₁ hcd₁
    have hd₁_pos : 0 < d₁ := lt_of_le_of_lt (le_trans hsk0 hsk_c₁) hc₁d₁
    rcases exists_last_update_or_disjoint hlf j m (t := t) with hdisj | ⟨d₂, hsup, hd₂0, hd₂t, hdisj⟩
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨hd₁_pos, hd₁_le_t⟩ (Or.inr ⟨hjm, c₁, hcd₁⟩)
    · have hd₁_le_d₂ : d₁ ≤ d₂ := by
        by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp hdisj ⟨hlt, hd₁_le_t⟩ (Or.inr ⟨hjm, c₁, hcd₁⟩)
      rcases hsup with ⟨heq, _⟩ | ⟨_, c₂, hcd₂⟩
      · exact absurd heq hjm
      · obtain ⟨_, hc₂d₂, s₂, u₂, htr₂, hs₂c₂, hd₂u₂⟩ := hτ m j c₂ d₂ hcd₂
        by_cases hsame : (Activity.transmit, s₁, u₁) = (Activity.transmit, s₂, u₂)
        · -- Same transmit interval: m's own block is constant throughout [s₁, u₁], so x c₂ m = x c₁ m!
          have hs_eq : s₁ = s₂ := by cases hsame; rfl
          have hu_eq : u₁ = u₂ := by cases hsame; rfl
          subst hs_eq; subst hu_eq
          have hdisj_tr : Disjoint (Set.Ioc s₁ u₁) (UpdateTimes n σ τ m m) :=
            transmit_no_compute_update hσ htr₁
          have hs₁0 : 0 ≤ s₁ := (hσ.1 m _ htr₁).1
          have hc₁_le_u₁ : c₁ ≤ u₁ := le_trans (le_of_lt hc₁d₁) hd₁u₁
          have hc₂_le_u₁ : c₂ ≤ u₁ := le_trans (le_of_lt hc₂d₂) hd₂u₂
          have hdisj1 : Disjoint (Set.Ioc s₁ c₁) (UpdateTimes n σ τ m m) :=
            hdisj_tr.mono_left (Set.Ioc_subset_Ioc_right hc₁_le_u₁)
          have hdisj2 : Disjoint (Set.Ioc s₁ c₂) (UpdateTimes n σ τ m m) :=
            hdisj_tr.mono_left (Set.Ioc_subset_Ioc_right hc₂_le_u₁)
          obtain ⟨z, hz, hz_eq⟩ := hown c₁ hsk_c₁ m
          refine ⟨z, hz, fun i hi => ?_⟩
          rw [hconst j m d₂ t (le_of_lt hd₂0) hd₂t hdisj i hi,
            htr m j c₂ d₂ hcd₂ i hi,
            hconst m m s₁ c₂ hs₁0 hs₂c₂ hdisj2 i hi,
            ← hconst m m s₁ c₁ hs₁0 hs₁c₁ hdisj1 i hi,
            hz_eq i hi]
        · -- Distinct transmit intervals: disjointness forces u₁ ≤ s₂, hence c₂ ≥ sk!
          have hdisj_int := hσ.2.1 m htr₁ htr₂ hsame
          have hu₁_le_u₂ : u₁ ≤ u₂ := by
            by_contra hlt
            push Not at hlt
            have hlt1 := (hσ.1 m _ htr₁).2
            have hlt2 := (hσ.1 m _ htr₂).2
            have hle := ico_disjoint_le_of_lt_end hlt2 hlt1 hdisj_int.symm (le_of_lt hlt)
            linarith
          have hlt1 := (hσ.1 m _ htr₁).2
          have hlt2 := (hσ.1 m _ htr₂).2
          have hu₁_le_s₂ : u₁ ≤ s₂ := ico_disjoint_le_of_lt_end hlt1 hlt2 hdisj_int hu₁_le_u₂
          have hsk_c₂ : sk ≤ c₂ := by linarith
          obtain ⟨z, hz, hz_eq⟩ := hown c₂ hsk_c₂ m
          refine ⟨z, hz, fun i hi => ?_⟩
          rw [hconst j m d₂ t (le_of_lt hd₂0) hd₂t hdisj i hi,
            htr m j c₂ d₂ hcd₂ i hi, hz_eq i hi]

/-- **`F1` Continuous-to-Discrete Stage Synchronization (`bertsekas_stage_time_sequence`):**
Constructs a strictly increasing real stage sequence `stageTime : ℕ → ℝ` with `stageTime 0 = 0`
directly from `AssumptionA`, proving that for every stage `k : ℕ`, every time `t ≥ stageTime k`,
and every node `j : Fin n`, node `j`'s local buffer `x t j` lies in `S.box k`. -/
theorem bertsekas_stage_time_sequence {I : Type*} {n : ℕ} {owner : I → Fin n}
    {X : Set (I → EReal)} {f : X → X}
    {σ : Schedule n} {τ : TransmissionIntervals n} {x : BufferHistory I n}
    (hmodel : (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1)
    (hlf : LocallyFiniteUpdates n σ τ)
    (S : BertsekasBoxSystem I n owner X f)
    (hinit : ∀ j, x 0 j ∈ S.box 0) :
    ∃ stageTime : ℕ → ℝ, stageTime 0 = 0 ∧ StrictMono stageTime ∧
      ∀ k : ℕ, ∀ t ≥ stageTime k, ∀ j : Fin n, x t j ∈ S.box k := by
  have hbase : ∀ t ≥ (0 : ℝ), ∀ j : Fin n, x t j ∈ S.box 0 :=
    bertsekas_base_stage_persistence hmodel hlf S hinit
  let recStage : ∀ k : ℕ, {t : ℝ // 0 ≤ t ∧ ∀ s ≥ t, ∀ j : Fin n, x s j ∈ S.box k} :=
    Nat.rec ⟨0, le_rfl, hbase⟩ fun k cur => by
      classical
      have hex := bertsekas_stage_sync_step hmodel hlf S cur.2.1 cur.2.2
      exact ⟨Classical.choose hex,
        le_of_lt (lt_of_le_of_lt cur.2.1 (Classical.choose_spec hex).1),
        (Classical.choose_spec hex).2⟩
  refine ⟨fun k => (recStage k).1, rfl, ?_, fun k => (recStage k).2.2⟩
  refine strictMono_nat_of_lt_succ fun k => ?_
  change (recStage k).1 < (recStage (k + 1)).1
  dsimp [recStage]
  exact (Classical.choose_spec
    (bertsekas_stage_sync_step hmodel hlf S (recStage k).2.1 (recStage k).2.2)).1

/-- **Bertsekas (1983) Totally Asynchronous Convergence Theorem
(`bertsekas83_totally_asynchronous_convergence`):**
Let `(σ, τ, x)` be any locally finite execution of `totallyAsynchronousIterationModel I n owner X f`.
If `S` is a nested Cartesian block-box system shrinking coordinatewise to `xStar.val`, `xStar`
belongs to every box `S.box k`, and every node starts in `S.box 0`, then
`ConvergenceQuestion I n X f x xStar` holds: `f xStar = xStar` and `x t j i → xStar.val i` as
`t → ∞` for every coordinate `i` and every node `j`. -/
theorem bertsekas83_totally_asynchronous_convergence {I : Type*} {n : ℕ} {owner : I → Fin n}
    {X : Set (I → EReal)} {f : X → X}
    {σ : Schedule n} {τ : TransmissionIntervals n} {x : BufferHistory I n}
    (hmodel : (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1)
    (hlf : LocallyFiniteUpdates n σ τ)
    (S : BertsekasBoxSystem I n owner X f)
    {xStar : X} (hxStar : ∀ k, xStar.val ∈ S.box k)
    (hshrink : ShrinksToCoordinatewise S.box xStar.val)
    (hinit : ∀ j, x 0 j ∈ S.box 0) :
    ConvergenceQuestion I n X f x xStar := by
  refine ⟨fixedPoint_of_mem_all_boxes S hxStar hshrink, ?_⟩
  obtain ⟨stageTime, _, _, hstage⟩ := bertsekas_stage_time_sequence hmodel hlf S hinit
  intro i j
  rw [Filter.tendsto_atTop']
  intro U hU
  obtain ⟨K, hK⟩ := hshrink i U hU
  refine ⟨stageTime K, fun t ht => ?_⟩
  exact hK K le_rfl (x t j) (hstage K t ht j)

end NestedBoxes

/-! ## Section 3: Discrete-Time Totally Asynchronous Box & Weighted-Max Embeddings -/

section DiscreteAndWeightedMax

/-- A discrete-time totally asynchronous schedule on `n` coordinates:
at step `t`, coordinates in `upd t` are updated, with coordinate `i` reading coordinate `j` from
causal timestamp `src t i j ≤ t`. -/
structure DiscreteAsyncSchedule (n : ℕ) where
  -- Set of coordinates updated at step `t`.
  upd : ℕ → Finset (Fin n)
  -- Source timestamp `src t i j` read by coordinate `i` from coordinate `j` at step `t`.
  src : ℕ → Fin n → Fin n → ℕ
  -- Causality: updates only read present or past values.
  causal : ∀ t i j, src t i j ≤ t
  -- Infinite updates: every coordinate is updated infinitely often.
  infinitely_often : ∀ i N, ∃ t ≥ N, i ∈ upd t
  -- Eventual obsolescence: read timestamps tend to infinity.
  obsolescence : ∀ i j M, ∃ T, ∀ t ≥ T, M ≤ src t i j

/-- Discrete-time totally asynchronous iterate sequence `x : ℕ → Fin n → α` for `F` starting at
`x₀` under schedule `sched`. -/
def discreteAsyncIter {n : ℕ} {α : Type*} (F : (Fin n → α) → (Fin n → α))
    (sched : DiscreteAsyncSchedule n) (x₀ : Fin n → α) : ℕ → Fin n → α
  | 0 => x₀
  | t + 1 => fun i =>
    if i ∈ sched.upd t then
      F (fun j => discreteAsyncIter F sched x₀ (sched.src t i j) j) i
    else
      discreteAsyncIter F sched x₀ t i
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_of_le (sched.causal t i j)
  · exact Nat.lt_succ_self t

/-- **Discrete-Time Bertsekas (1983) Nested-Box Theorem (`bertsekas83_discrete_box_convergence`):**
If `box : ℕ → Set (Fin n → α)` is a nested sequence of coordinatewise Cartesian boxes with
`y ∈ box k → F y ∈ box (k + 1)` and `x₀ ∈ box 0`, then for any discrete totally asynchronous
schedule `sched`, there exists a stage sequence `stage : ℕ → ℕ` such that
`∀ k t, stage k ≤ t → discreteAsyncIter F sched x₀ t ∈ box k`. -/
theorem bertsekas83_discrete_box_convergence {n : ℕ} {α : Type*}
    (F : (Fin n → α) → (Fin n → α)) (sched : DiscreteAsyncSchedule n) (x₀ : Fin n → α)
    (box : ℕ → Set (Fin n → α))
    (hanti : ∀ k, box (k + 1) ⊆ box k)
    (hbox : ∀ k (y : Fin n → α), y ∈ box k ↔ ∀ i : Fin n, ∃ z ∈ box k, y i = z i)
    (hstep : ∀ k y, y ∈ box k → F y ∈ box (k + 1))
    (hinit : x₀ ∈ box 0) :
    ∃ stage : ℕ → ℕ, stage 0 = 0 ∧ StrictMono stage ∧
      ∀ k t, stage k ≤ t → discreteAsyncIter F sched x₀ t ∈ box k := by
  have hbase : ∀ t : ℕ, discreteAsyncIter F sched x₀ t ∈ box 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => rw [discreteAsyncIter]; exact hinit
      | succ m =>
        rw [hbox 0]
        intro i
        rw [discreteAsyncIter]
        dsimp only
        by_cases hi : i ∈ sched.upd m
        · simp only [hi, ↓reduceIte]
          have hy : (fun j => discreteAsyncIter F sched x₀ (sched.src m i j) j) ∈ box 0 := by
            rw [hbox 0]
            intro j
            exact ⟨discreteAsyncIter F sched x₀ (sched.src m i j),
              ih (sched.src m i j) (Nat.lt_succ_of_le (sched.causal m i j)), rfl⟩
          exact ⟨F _, hanti 0 (hstep 0 _ hy), rfl⟩
        · simp only [hi, ↓reduceIte]
          exact ⟨discreteAsyncIter F sched x₀ m, ih m (Nat.lt_succ_self m), rfl⟩
  have hsync : ∀ k tk : ℕ, (∀ t ≥ tk, discreteAsyncIter F sched x₀ t ∈ box k) →
      ∃ tk1 : ℕ, tk < tk1 ∧ ∀ t ≥ tk1, discreteAsyncIter F sched x₀ t ∈ box (k + 1) := by
    intro k tk htk
    classical
    -- Step 1: find `T_obs ≥ tk` after which all source timestamps are `≥ tk`.
    have hobs_all : ∀ p : Fin n × Fin n, ∃ T, ∀ t ≥ T, tk ≤ sched.src t p.1 p.2 :=
      fun p => sched.obsolescence p.1 p.2 tk
    choose Tobs hTobs using hobs_all
    let s0 : ℕ := max tk (Finset.univ.sup Tobs)
    have hs0_obs : ∀ t ≥ s0, ∀ i j, tk ≤ sched.src t i j := by
      intro t ht i j
      exact hTobs (i, j) t (le_trans (le_trans (Finset.le_sup (Finset.mem_univ (i, j))) (le_max_right _ _)) ht)
    -- Step 2: for each coordinate i, find an update time t_i ≥ s0.
    have hupd_ex : ∀ i : Fin n, ∃ ti ≥ s0, i ∈ sched.upd ti :=
      fun i => sched.infinitely_often i s0
    choose t_i ht_i_ge ht_i_mem using hupd_ex
    let tk1 : ℕ := max (tk + 1) (Finset.univ.sup t_i + 1)
    refine ⟨tk1, by omega, ?_⟩
    intro t ht
    rw [hbox (k + 1)]
    intro i
    -- Prove by induction on `t` from `t_i i + 1` upward that coordinate `i` matches `box (k + 1)`.
    have hti_lt : t_i i < t := by
      have hle : t_i i ≤ Finset.univ.sup t_i := Finset.le_sup (Finset.mem_univ i)
      omega
    have hcoord : ∀ r : ℕ, t_i i < r → ∃ z ∈ box (k + 1), discreteAsyncIter F sched x₀ r i = z i := by
      intro r hr
      induction r with
      | zero => omega
      | succ m ihm =>
        rw [discreteAsyncIter]
        dsimp only
        by_cases hi : i ∈ sched.upd m
        · simp only [hi, ↓reduceIte]
          have hm_ge_s0 : s0 ≤ m := by
            have : t_i i ≤ m := Nat.lt_succ_iff.mp hr
            exact le_trans (ht_i_ge i) this
          have hy : (fun j => discreteAsyncIter F sched x₀ (sched.src m i j) j) ∈ box k := by
            rw [hbox k]
            intro j
            exact ⟨discreteAsyncIter F sched x₀ (sched.src m i j),
              htk _ (hs0_obs m hm_ge_s0 i j), rfl⟩
          exact ⟨F _, hstep k _ hy, rfl⟩
        · simp only [hi, ↓reduceIte]
          have hm_ne : m ≠ t_i i := fun h => hi (h ▸ ht_i_mem i)
          exact ihm (by omega)
    exact hcoord t hti_lt
  let recStage : ∀ k : ℕ, {t : ℕ // ∀ s ≥ t, discreteAsyncIter F sched x₀ s ∈ box k} :=
    Nat.rec ⟨0, fun s _ => hbase s⟩ fun k cur => by
      classical
      have hex := hsync k cur.1 cur.2
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  refine ⟨fun k => (recStage k).1, rfl, ?_, fun k => (recStage k).2⟩
  refine strictMono_nat_of_lt_succ fun k => ?_
  change (recStage k).1 < (recStage (k + 1)).1
  dsimp [recStage]
  exact (Classical.choose_spec (hsync k (recStage k).1 (recStage k).2)).1

/-- Positive weight vector weighted max-norm `‖x‖_v = sup_i |x i| / v i` on `Fin n → ℝ`. -/
noncomputable def weightedMaxNorm {n : ℕ} (v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
    match o with | none => 0 | some i => |x i| / v i)

/-- Nonnegativity of `weightedMaxNorm`. -/
theorem weightedMaxNorm_nonneg {n : ℕ} (v x : Fin n → ℝ) : 0 ≤ weightedMaxNorm v x :=
  Finset.le_sup' (f := fun o : Option (Fin n) =>
    match o with | none => 0 | some i => |x i| / v i) (Finset.mem_univ none)

/-- Coordinate bound from `weightedMaxNorm`: for `v i > 0`, `|x i| ≤ weightedMaxNorm v x * v i`. -/
theorem abs_le_weightedMaxNorm_mul {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ weightedMaxNorm v x * v i := by
  have hle : |x i| / v i ≤ weightedMaxNorm v x :=
    Finset.le_sup' (f := fun o : Option (Fin n) =>
      match o with | none => 0 | some j => |x j| / v j) (Finset.mem_univ (some i))
  exact (div_le_iff₀ (hv i)).mp hle

/-- Upper bound characterization of `weightedMaxNorm`. -/
theorem weightedMaxNorm_le_iff {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    weightedMaxNorm v x ≤ c ↔ ∀ i, |x i| ≤ c * v i := by
  constructor
  · intro h i
    exact le_trans (abs_le_weightedMaxNorm_mul hv x i) (mul_le_mul_of_nonneg_right h (le_of_lt (hv i)))
  · intro h
    unfold weightedMaxNorm
    refine Finset.sup'_le _ _ fun o _ => ?_
    cases o with
    | none => exact hc
    | some i => exact (div_le_iff₀ (hv i)).mpr (h i)

/-- **Continuous-Time Weighted Max-Norm Contraction Convergence
(`bertsekas83_weighted_max_contraction_continuous`):**
Any real-valued operator `F : (Fin n → ℝ) → (Fin n → ℝ)` with fixed point `xStar` that is a
`γ`-contraction (`0 ≤ γ < 1`) in `weightedMaxNorm v` (`v > 0`) embeds into the continuous-time
`EReal` model `totallyAsynchronousIterationModel` on finite-valued vectors and satisfies
`ConvergenceQuestion` under every locally finite totally asynchronous execution starting in a
bounded box around `xStar`. -/
theorem bertsekas83_weighted_max_contraction_continuous {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (v xStar : Fin n → ℝ) {γ C : ℝ}
    (hv : ∀ i, 0 < v i) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hC : 0 ≤ C)
    (_hfix : F xStar = xStar)
    (hcontr : ∀ x, weightedMaxNorm v (F x - xStar) ≤ γ * weightedMaxNorm v (x - xStar)) :
    let X : Set (Fin n → EReal) := {y | ∀ i, y i ≠ ⊥ ∧ y i ≠ ⊤}
    let f : X → X := fun y =>
      ⟨fun i => (F (fun j => (y.val j).toReal) i : EReal),
        fun _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
    ∀ σ τ x, (σ, τ, x) ∈ (totallyAsynchronousIterationModel (Fin n) n id X f).1 →
      LocallyFiniteUpdates n σ τ →
      (∀ j i, ∃ r : ℝ, x 0 j i = (r : EReal) ∧ |r - xStar i| ≤ C * v i) →
      ConvergenceQuestion (Fin n) n X f x
        ⟨fun i => (xStar i : EReal), fun _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩ := by
  intro X f σ τ x hmodel hlf hinit
  let box : ℕ → Set (Fin n → EReal) := fun k =>
    {y | ∀ i, ∃ r : ℝ, y i = (r : EReal) ∧ |r - xStar i| ≤ γ ^ k * C * v i}
  let S : BertsekasBoxSystem (Fin n) n id X f :=
    { box := box
      subset_domain := fun k y hy i => by
        obtain ⟨r, hr, _⟩ := hy i
        rw [hr]
        exact ⟨EReal.coe_ne_bot r, EReal.coe_ne_top r⟩
      antitone := fun k y hy i => by
        obtain ⟨r, hr, hle⟩ := hy i
        refine ⟨r, hr, le_trans hle ?_⟩
        have hpow : γ ^ (k + 1) ≤ γ ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg hγ0 k]
        have hCv : 0 ≤ C * v i := mul_nonneg hC (le_of_lt (hv i))
        calc γ ^ (k + 1) * C * v i = γ ^ (k + 1) * (C * v i) := by ring
          _ ≤ γ ^ k * (C * v i) := mul_le_mul_of_nonneg_right hpow hCv
          _ = γ ^ k * C * v i := by ring
      isBlockBox := fun k y => by
        constructor
        · intro hy m; exact ⟨y, hy, fun _ _ => rfl⟩
        · intro hall i
          obtain ⟨z, hz, hzeq⟩ := hall i
          rw [hzeq i rfl]
          exact hz i
      synchronous_step := fun k y hy i => by
        let yr : Fin n → ℝ := fun j => (y.val j).toReal
        have hyr_bound : weightedMaxNorm v (yr - xStar) ≤ γ ^ k * C := by
          rw [weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg hγ0 k) hC)]
          intro j
          obtain ⟨r, hr, hle⟩ := hy j
          have hyj : yr j = r := by dsimp [yr]; rw [hr]; exact EReal.toReal_coe r
          simpa [yr, hyj] using hle
        have hfy : weightedMaxNorm v (F yr - xStar) ≤ γ ^ (k + 1) * C := by
          calc weightedMaxNorm v (F yr - xStar)
              ≤ γ * weightedMaxNorm v (yr - xStar) := hcontr yr
            _ ≤ γ * (γ ^ k * C) := mul_le_mul_of_nonneg_left hyr_bound hγ0
            _ = γ ^ (k + 1) * C := by rw [pow_succ']; ring
        refine ⟨F yr i, rfl, ?_⟩
        exact (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg hγ0 (k + 1)) hC)).mp hfy i }
  have hxStar_mem : ∀ k, (fun i => (xStar i : EReal)) ∈ S.box k := fun k i => by
    refine ⟨xStar i, rfl, ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hγ0 k) hC) (le_of_lt (hv i))
  have hshrink : ShrinksToCoordinatewise S.box (fun i => (xStar i : EReal)) := by
    intro i U hU
    have hpre : ((↑) : ℝ → EReal) ⁻¹' U ∈ nhds (xStar i) :=
      continuous_coe_real_ereal.continuousAt.preimage_mem_nhds hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have htend : Tendsto (fun k : ℕ => γ ^ k * C * v i) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => γ ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
      simpa using (h1.mul_const C).mul_const (v i)
    obtain ⟨K', hK'⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨K', fun k hk y hy => ?_⟩
    obtain ⟨r, hr, hle⟩ := hy i
    have hdist : dist r (xStar i) < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hle (hK' k hk)
    have hmem : r ∈ ((↑) : ℝ → EReal) ⁻¹' U := hball hdist
    simpa [hr] using hmem
  have hinit' : ∀ j, x 0 j ∈ S.box 0 := by
    intro j i
    obtain ⟨r, hr, hle⟩ := hinit j i
    exact ⟨r, hr, by simpa using hle⟩
  exact bertsekas83_totally_asynchronous_convergence hmodel hlf S hxStar_mem hshrink hinit'

end DiscreteAndWeightedMax

/-! ## Section 4: Non-Box Euclidean Contraction (`‖R‖₂ = 4/5 < 1`) Async Divergence Witness -/

section EuclideanCounterexample

/-- Explicit rational `2 × 2` matrix `R = (4/5) * Q` where `Q` is an orthogonal rotation:
`R = ![![-12/25, -16/25], ![16/25, -12/25]]`.
Its Euclidean operator norm is exactly `‖R‖₂ = 4/5 < 1`, yet its entrywise modulus `|R|` has
row sums `28/25 > 1`, enabling geometric divergence under totally asynchronous updates. -/
noncomputable def euclideanCounterexampleMat : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(-12 : ℝ) / 25, (-16 : ℝ) / 25], ![16 / 25, (-12 : ℝ) / 25]]

/-- **Exact Euclidean Norm Contraction (`euclideanCounterexampleMat_l2_contraction`):**
For every `x : EuclideanSpace ℝ (Fin 2)`, `‖R x‖₂ = (4/5) ‖x‖₂`, so `R` strictly contracts every
Euclidean ball `B₂(0, r)` by factor `4/5 < 1`, and synchronous iterates converge geometrically to
`0` (`‖R^k x‖₂ = (4/5)^k ‖x‖₂ → 0`). -/
theorem euclideanCounterexampleMat_l2_contraction :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ‖euclideanCounterexampleMat.toEuclideanLin x‖ = (4 / 5 : ℝ) * ‖x‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun k : ℕ => ‖(euclideanCounterexampleMat ^ k).toEuclideanLin x‖) atTop (nhds 0)) ∧
    (∀ x : Fin 2 → ℝ, euclideanCounterexampleMat *ᵥ x = x ↔ x = 0) := by
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖euclideanCounterexampleMat.toEuclideanLin x‖ = (4 / 5 : ℝ) * ‖x‖ := by
    intro x
    have hsq : ‖euclideanCounterexampleMat.toEuclideanLin x‖ ^ 2 = ((4 / 5 : ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (euclideanCounterexampleMat.toEuclideanLin x) 0 =
          (-12 / 25 : ℝ) * x 0 + (-16 / 25 : ℝ) * x 1 := by
        change (euclideanCounterexampleMat *ᵥ x.ofLp) 0 = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, euclideanCounterexampleMat]
      have h1 : (euclideanCounterexampleMat.toEuclideanLin x) 1 =
          (16 / 25 : ℝ) * x 0 + (-12 / 25 : ℝ) * x 1 := by
        change (euclideanCounterexampleMat *ᵥ x.ofLp) 1 = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, euclideanCounterexampleMat]
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hnonneg1 : 0 ≤ ‖euclideanCounterexampleMat.toEuclideanLin x‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ (4 / 5 : ℝ) * ‖x‖ := mul_nonneg (by norm_num) (norm_nonneg _)
    nlinarith [sq_nonneg (‖euclideanCounterexampleMat.toEuclideanLin x‖ - (4 / 5 : ℝ) * ‖x‖)]
  refine ⟨hnorm, ?_, ?_⟩
  · intro x
    have hpow : ∀ k : ℕ, ‖(euclideanCounterexampleMat ^ k).toEuclideanLin x‖ = (4 / 5 : ℝ) ^ k * ‖x‖ := by
      intro k
      induction k with
      | zero => simp [Matrix.toLpLin_one]
      | succ k ih =>
        rw [pow_succ', Matrix.toLpLin_mul_same 2]
        simp only [LinearMap.comp_apply]
        rw [hnorm, ih, pow_succ', mul_assoc]
    simp_rw [hpow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)).mul_const ‖x‖
  · intro x
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, euclideanCounterexampleMat,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      funext i
      fin_cases i <;> simp <;> linarith
    · intro h; subst h; simp

/-- Discrete 4-phase alternating Gauss–Seidel state sequence for `euclideanCounterexampleMat`:
phase `0` updates node `0`, phase `1` transmits to node `1`, phase `2` updates node `1`,
phase `3` transmits to node `0`. -/
noncomputable def euclidDivRound : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := euclidDivRound k
    let x0' := (-12 / 25 : ℝ) * p.1 + (-16 / 25 : ℝ) * p.2
    let x1' := (16 / 25 : ℝ) * x0' + (-12 / 25 : ℝ) * p.2
    (x0', x1')

private lemma euclidDivRound_growth (k : ℕ) :
    (-1 : ℝ) ^ k * (euclidDivRound k).1 ≥ (28 / 25 : ℝ) ^ k ∧
    (-1 : ℝ) ^ k * (euclidDivRound k).2 ≥ (28 / 25 : ℝ) ^ k := by
  induction k with
  | zero => simp [euclidDivRound]
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    have hpow_pos : (0 : ℝ) ≤ (28 / 25 : ℝ) ^ k := by positivity
    dsimp [euclidDivRound]
    have hneg : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    have hpow_succ : (28 / 25 : ℝ) ^ (k + 1) = (28 / 25 : ℝ) ^ k * (28 / 25) := pow_succ _ _
    have hx0 : (-1 : ℝ) ^ (k + 1) * ((-12 / 25 : ℝ) * (euclidDivRound k).1 +
        (-16 / 25 : ℝ) * (euclidDivRound k).2) ≥ (28 / 25 : ℝ) ^ (k + 1) := by
      have hrewrite :
          (-1 : ℝ) ^ (k + 1) * ((-12 / 25 : ℝ) * (euclidDivRound k).1 +
            (-16 / 25 : ℝ) * (euclidDivRound k).2) =
          (12 / 25 : ℝ) * ((-1 : ℝ) ^ k * (euclidDivRound k).1) +
          (16 / 25 : ℝ) * ((-1 : ℝ) ^ k * (euclidDivRound k).2) := by rw [hneg]; ring
      rw [hrewrite, hpow_succ]
      linarith
    refine ⟨hx0, ?_⟩
    have hx1 : (-1 : ℝ) ^ (k + 1) *
        ((16 / 25 : ℝ) * ((-12 / 25 : ℝ) * (euclidDivRound k).1 +
          (-16 / 25 : ℝ) * (euclidDivRound k).2) +
          (-12 / 25 : ℝ) * (euclidDivRound k).2) ≥ (28 / 25 : ℝ) ^ (k + 1) := by
      have hrewrite :
          (-1 : ℝ) ^ (k + 1) *
            ((16 / 25 : ℝ) * ((-12 / 25 : ℝ) * (euclidDivRound k).1 +
              (-16 / 25 : ℝ) * (euclidDivRound k).2) +
              (-12 / 25 : ℝ) * (euclidDivRound k).2) =
          (16 / 25 : ℝ) * ((-1 : ℝ) ^ (k + 1) *
            ((-12 / 25 : ℝ) * (euclidDivRound k).1 + (-16 / 25 : ℝ) * (euclidDivRound k).2)) +
          (12 / 25 : ℝ) * ((-1 : ℝ) ^ k * (euclidDivRound k).2) := by
        rw [hneg]; ring
      rw [hrewrite]
      have hge1 : (28 / 25 : ℝ) ^ k ≤ (28 / 25 : ℝ) ^ (k + 1) := by
        rw [hpow_succ]; nlinarith
      linarith
    exact hx1

/-- **Non-Box Euclidean Contraction Divergence Counterexample
(`bertsekas83_euclidean_contraction_async_divergence`):**
For the `2 × 2` real matrix `R = euclideanCounterexampleMat` (lifted to `EReal`), `‖R‖₂ = 4/5 < 1`
so synchronous iteration converges geometrically to `0`, yet there exists a locally finite
continuous-time trajectory `(σ, τ, x) ∈ totallyAsynchronousIterationModel (Fin 2) 2 id Set.univ f_R`
satisfying `AssumptionA` whose coordinates diverge geometrically (`|(x (4k) 0 0).toReal| ≥ (28/25)^k`),
refuting `ConvergenceQuestion` and demonstrating why the Cartesian box condition cannot be replaced
by Euclidean ball contraction. -/
theorem bertsekas83_euclidean_contraction_async_divergence :
    let X : Set (Fin 2 → EReal) := Set.univ
    let fR : X → X := fun y =>
      ⟨fun i => ((euclideanCounterexampleMat *ᵥ (fun j => (y.val j).toReal)) i : EReal), trivial⟩
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ‖euclideanCounterexampleMat.toEuclideanLin x‖ = (4 / 5 : ℝ) * ‖x‖) ∧
    ∃ σ τ x, (σ, τ, x) ∈ (totallyAsynchronousIterationModel (Fin 2) 2 id X fR).1 ∧
      LocallyFiniteUpdates 2 σ τ ∧
      (∀ k : ℕ, (28 / 25 : ℝ) ^ k ≤ |(x (4 * k : ℝ) 0 0).toReal|) ∧
      ¬ ConvergenceQuestion (Fin 2) 2 X fR x ⟨fun _ => (0 : EReal), trivial⟩ := by
  intro X fR
  refine ⟨euclideanCounterexampleMat_l2_contraction.1, ?_⟩
  -- Periodic 4-slot unit-interval schedule:
  -- Slot 4k + 0: node 0 computes, node 1 idles
  -- Slot 4k + 1: node 0 transmits to 1, node 1 idles
  -- Slot 4k + 2: node 1 computes, node 0 idles
  -- Slot 4k + 3: node 1 transmits to 0, node 0 idles
  let slotAct : Fin 2 → ℕ → Activity := fun j m =>
    match j.val, m % 4 with
    | 0, 0 => Activity.compute
    | 0, 1 => Activity.transmit
    | 1, 2 => Activity.compute
    | 1, 3 => Activity.transmit
    | _, _ => Activity.idle
  let σ : Schedule 2 := fun j =>
    Set.range (fun m : ℕ => (slotAct j m, (m : ℝ), (m + 1 : ℝ)))
  let τ : TransmissionIntervals 2 := fun m j =>
    if m = 0 ∧ j = 1 then
      Set.range (fun k : ℕ => (((4 * k + 1 : ℕ) : ℝ), ((4 * k + 2 : ℕ) : ℝ)))
    else if m = 1 ∧ j = 0 then
      Set.range (fun k : ℕ => (((4 * k + 3 : ℕ) : ℝ), ((4 * k + 4 : ℕ) : ℝ)))
    else ∅
  -- State at integer slot m = 4k + r (0 ≤ r < 4):
  -- r = 0: node 0 has (x0_k, x1_k), node 1 has (x0_k, x1_k)
  -- r = 1: node 0 has (x0_{k+1}, x1_k), node 1 has (x0_k, x1_k)
  -- r = 2: node 0 has (x0_{k+1}, x1_k), node 1 has (x0_{k+1}, x1_k)
  -- r = 3: node 0 has (x0_{k+1}, x1_k), node 1 has (x0_{k+1}, x1_{k+1})
  let slotVal : ℕ → Fin 2 → Fin 2 → ℝ := fun m j i =>
    let k := m / 4
    let r := m % 4
    match j.val, i.val with
    | 0, 0 => if r = 0 then (euclidDivRound k).1 else (euclidDivRound (k + 1)).1
    | 0, 1 => (euclidDivRound k).2
    | 1, 0 => if r ≤ 1 then (euclidDivRound k).1 else (euclidDivRound (k + 1)).1
    | 1, 1 => if r ≤ 2 then (euclidDivRound k).2 else (euclidDivRound (k + 1)).2
    | _, _ => 0
  let x : BufferHistory (Fin 2) 2 := fun t j i => (slotVal (Nat.floor t) j i : EReal)
  -- Helper: integer floor properties
  have hfloor_nat : ∀ m : ℕ, Nat.floor (m : ℝ) = m := fun m => Nat.floor_natCast m
  -- Check that `x` satisfies all model axioms.
  have hσ_ok : IsSchedule 2 σ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j e he
      rcases he with ⟨m, rfl⟩
      exact ⟨Nat.cast_nonneg m, by linarith⟩
    · intro j e₁ he₁ e₂ he₂ hne
      rcases he₁ with ⟨m₁, rfl⟩
      rcases he₂ with ⟨m₂, rfl⟩
      have hmne : m₁ ≠ m₂ := fun h => hne (by subst h; rfl)
      refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
      rcases lt_or_gt_of_ne hmne with hlt | hgt
      · have hle : (m₁ + 1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [ht1.2, ht2.1]
      · have hle : (m₂ + 1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [ht2.2, ht1.1]
    · intro j t ht
      refine ⟨(slotAct j (Nat.floor t), (Nat.floor t : ℝ), (Nat.floor t + 1 : ℝ)),
        ⟨Nat.floor t, rfl⟩, Nat.floor_le ht, Nat.lt_floor_add_one t⟩
  have hτ_ok : TransmissionsUninterrupted 2 σ τ := by
    intro m j a b hab
    fin_cases m <;> fin_cases j
    · simp [τ] at hab
    · simp only [τ, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte] at hab
      rcases hab with ⟨k, hk⟩
      have ha : a = ((4 * k + 1 : ℕ) : ℝ) := congrArg Prod.fst hk.symm
      have hb : b = ((4 * k + 2 : ℕ) : ℝ) := congrArg Prod.snd hk.symm
      subst ha; subst hb
      refine ⟨by decide, by push_cast; linarith, ((4 * k + 1 : ℕ) : ℝ), ((4 * k + 2 : ℕ) : ℝ),
        ?_, le_rfl, le_rfl⟩
      refine ⟨4 * k + 1, ?_⟩
      have hmod : (4 * k + 1) % 4 = 1 := by omega
      simp only [slotAct, hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
      ring_nf
    · simp only [τ, Fin.mk_one, Fin.zero_eta, one_ne_zero, false_and, ↓reduceIte, and_self] at hab
      rcases hab with ⟨k, hk⟩
      have ha : a = ((4 * k + 3 : ℕ) : ℝ) := congrArg Prod.fst hk.symm
      have hb : b = ((4 * k + 4 : ℕ) : ℝ) := congrArg Prod.snd hk.symm
      subst ha; subst hb
      refine ⟨by decide, by push_cast; linarith, ((4 * k + 3 : ℕ) : ℝ), ((4 * k + 4 : ℕ) : ℝ),
        ?_, le_rfl, le_rfl⟩
      refine ⟨4 * k + 3, ?_⟩
      have hmod : (4 * k + 3) % 4 = 3 := by omega
      simp only [slotAct, hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf
    · simp [τ] at hab
  have hcomp_ok : ComputationRule (Fin 2) 2 id X fR σ x := by
    intro j a b hab
    refine ⟨trivial, fun i hi => ?_⟩
    have hij : i = j := hi
    subst hij
    rcases hab with ⟨m, hm⟩
    have hact : slotAct i m = Activity.compute := congrArg Prod.fst hm
    have ha : a = (m : ℝ) := congrArg (fun p => p.2.1) hm.symm
    have hb : b = (m + 1 : ℝ) := congrArg (fun p => p.2.2) hm.symm
    subst ha; subst hb
    have hfm : Nat.floor (m : ℝ) = m := hfloor_nat m
    have hfm1 : Nat.floor ((m : ℝ) + 1) = m + 1 := by
      have : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, hfloor_nat]
    fin_cases i
    · have hmod : m % 4 = 0 := by
        dsimp [slotAct] at hact
        split at hact <;> simp_all
      have hdiv1 : (m + 1) / 4 = m / 4 := by omega
      have hmod1 : (m + 1) % 4 = 1 := by omega
      simp only [x, fR, hfm, hfm1, EReal.toReal_coe]
      congr 1
      simp only [slotVal, Fin.val_zero, Fin.val_one, hmod, hmod1, hdiv1, ↓reduceIte,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, euclideanCounterexampleMat, euclidDivRound]
      rfl
    · have hmod : m % 4 = 2 := by
        dsimp [slotAct] at hact
        split at hact <;> simp_all
      have hdiv1 : (m + 1) / 4 = m / 4 := by omega
      have hmod1 : (m + 1) % 4 = 3 := by omega
      simp only [x, fR, hfm, hfm1, EReal.toReal_coe]
      congr 1
      simp only [slotVal, Fin.val_zero, Fin.val_one, hmod, hmod1, hdiv1,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, euclideanCounterexampleMat, euclidDivRound]
      norm_num
  have htr_ok : TransmissionRule (Fin 2) 2 id τ x := by
    intro m j a b hab i hi
    have him : i = m := hi
    subst him
    fin_cases i <;> fin_cases j
    · simp [τ] at hab
    · simp only [τ, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte] at hab
      rcases hab with ⟨k, hk⟩
      have ha : a = ((4 * k + 1 : ℕ) : ℝ) := congrArg Prod.fst hk.symm
      have hb : b = ((4 * k + 2 : ℕ) : ℝ) := congrArg Prod.snd hk.symm
      subst ha; subst hb
      simp only [x, hfloor_nat]
      congr 1
      have hdiv1 : (4 * k + 1) / 4 = k := by omega
      have hmod1 : (4 * k + 1) % 4 = 1 := by omega
      have hdiv2 : (4 * k + 2) / 4 = k := by omega
      have hmod2 : (4 * k + 2) % 4 = 2 := by omega
      simp [slotVal, hdiv1, hmod1, hdiv2, hmod2]
    · simp only [τ, Fin.mk_one, Fin.zero_eta, one_ne_zero, false_and, ↓reduceIte, and_self] at hab
      rcases hab with ⟨k, hk⟩
      have ha : a = ((4 * k + 3 : ℕ) : ℝ) := congrArg Prod.fst hk.symm
      have hb : b = ((4 * k + 4 : ℕ) : ℝ) := congrArg Prod.snd hk.symm
      subst ha; subst hb
      simp only [x, hfloor_nat]
      congr 1
      have hdiv3 : (4 * k + 3) / 4 = k := by omega
      have hmod3 : (4 * k + 3) % 4 = 3 := by omega
      have hdiv4 : (4 * k + 4) / 4 = k + 1 := by omega
      simp [slotVal, hdiv3, hmod3, hdiv4]
    · simp [τ] at hab
  -- Helper: adjacent slot constancy whenever the transition `m + 1` is not an update time for `(j, m')`.
  have hslot_step : ∀ j m' : Fin 2, ∀ q : ℕ,
      ((q + 1 : ℕ) : ℝ) ∉ UpdateTimes 2 σ τ j m' →
      slotVal (q + 1) j m' = slotVal q j m' := by
    intro j m' q hnot
    have hq_cases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    fin_cases j <;> fin_cases m'
    · -- (0, 0): updates at q % 4 = 0 (end time q + 1 = 4k + 1)
      rcases hq_cases with h0 | h1 | h2 | h3
      · exfalso
        apply hnot
        refine Or.inl ⟨rfl, (q : ℝ), ⟨q, ?_⟩⟩
        simp only [slotAct, h0, Nat.cast_add, Nat.cast_one]
      · have hd : (q + 1) / 4 = q / 4 := by omega
        have hm : (q + 1) % 4 = 2 := by omega
        simp [slotVal, h1, hd, hm]
      · have hd : (q + 1) / 4 = q / 4 := by omega
        have hm : (q + 1) % 4 = 3 := by omega
        simp [slotVal, h2, hd, hm]
      · have hd : (q + 1) / 4 = q / 4 + 1 := by omega
        have hm : (q + 1) % 4 = 0 := by omega
        simp [slotVal, h3, hd, hm]
    · -- (0, 1): updates at q % 4 = 3 (end time q + 1 = 4k + 4)
      rcases hq_cases with h0 | h1 | h2 | h3
      · have hd : (q + 1) / 4 = q / 4 := by omega
        simp [slotVal, hd]
      · have hd : (q + 1) / 4 = q / 4 := by omega
        simp [slotVal, hd]
      · have hd : (q + 1) / 4 = q / 4 := by omega
        simp [slotVal, hd]
      · exfalso
        apply hnot
        refine Or.inr ⟨by decide, (q : ℝ), ?_⟩
        simp only [τ, Fin.mk_one, Fin.zero_eta, one_ne_zero, false_and, ↓reduceIte, and_self]
        refine ⟨q / 4, ?_⟩
        have hq1 : 4 * (q / 4) + 3 = q := by omega
        have hq2 : 4 * (q / 4) + 4 = q + 1 := by omega
        dsimp only; rw [hq1, hq2]
    · -- (1, 0): updates at q % 4 = 1 (end time q + 1 = 4k + 2)
      rcases hq_cases with h0 | h1 | h2 | h3
      · have hd : (q + 1) / 4 = q / 4 := by omega
        have hm : (q + 1) % 4 = 1 := by omega
        simp [slotVal, h0, hd, hm]
      · exfalso
        apply hnot
        refine Or.inr ⟨by decide, (q : ℝ), ?_⟩
        simp only [τ, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte]
        refine ⟨q / 4, ?_⟩
        have hq1 : 4 * (q / 4) + 1 = q := by omega
        have hq2 : 4 * (q / 4) + 2 = q + 1 := by omega
        dsimp only; rw [hq1, hq2]
      · have hd : (q + 1) / 4 = q / 4 := by omega
        have hm : (q + 1) % 4 = 3 := by omega
        simp [slotVal, h2, hd, hm]
      · have hd : (q + 1) / 4 = q / 4 + 1 := by omega
        have hm : (q + 1) % 4 = 0 := by omega
        simp [slotVal, h3, hd, hm]
    · -- (1, 1): updates at q % 4 = 2 (end time q + 1 = 4k + 3)
      rcases hq_cases with h0 | h1 | h2 | h3
      · have hd : (q + 1) / 4 = q / 4 := by omega
        have hm : (q + 1) % 4 = 1 := by omega
        simp [slotVal, h0, hd, hm]
      · have hd : (q + 1) / 4 = q / 4 := by omega
        have hm : (q + 1) % 4 = 2 := by omega
        simp [slotVal, h1, hd, hm]
      · exfalso
        apply hnot
        refine Or.inl ⟨rfl, (q : ℝ), ⟨q, ?_⟩⟩
        simp only [slotAct, h2, Nat.cast_add, Nat.cast_one]
      · have hd : (q + 1) / 4 = q / 4 + 1 := by omega
        have hm : (q + 1) % 4 = 0 := by omega
        simp [slotVal, h3, hd, hm]
  have hconst_ok : BuffersConstant (Fin 2) 2 id σ τ x := by
    intro j m' s t hs hst hdisj i hi
    have him : i = m' := hi
    subst him
    simp only [x]
    congr 1
    have hfl_le : Nat.floor s ≤ Nat.floor t := Nat.floor_mono hst
    have hind : ∀ d : ℕ, Nat.floor s + d ≤ Nat.floor t →
        slotVal (Nat.floor s + d) j i = slotVal (Nat.floor s) j i := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hnot : ((Nat.floor s + d + 1 : ℕ) : ℝ) ∉ UpdateTimes 2 σ τ j i := by
          intro hmem
          have hs_lt : s < ((Nat.floor s + d + 1 : ℕ) : ℝ) := by
            have := Nat.lt_floor_add_one s
            push_cast; linarith
          have hle_t : ((Nat.floor s + d + 1 : ℕ) : ℝ) ≤ t := by
            have h1 : ((Nat.floor s + d + 1 : ℕ) : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hd
            exact le_trans h1 (Nat.floor_le (le_trans hs hst))
          exact Set.disjoint_left.mp hdisj ⟨hs_lt, hle_t⟩ hmem
        rw [← Nat.add_assoc, hslot_step j i (Nat.floor s + d) hnot, ih (by omega)]
    have h := hind (Nat.floor t - Nat.floor s) (by omega)
    rwa [Nat.add_sub_of_le hfl_le] at h
  have hA_ok : AssumptionA 2 σ τ := by
    intro j t _ht
    let k := Nat.floor t + 1
    have ht_lt : t < (4 * (k : ℝ)) := by
      have := Nat.lt_floor_add_one t
      have hk : (k : ℝ) = (Nat.floor t : ℝ) + 1 := by simp [k]
      linarith
    refine ⟨((4 * k + 4 : ℕ) : ℝ), by push_cast; linarith, ?_, ?_⟩
    · fin_cases j
      · refine ⟨((4 * k : ℕ) : ℝ), ((4 * k + 1 : ℕ) : ℝ), by push_cast; linarith,
          by push_cast; linarith, ⟨4 * k, ?_⟩⟩
        have hmod : (4 * k) % 4 = 0 := by omega
        simp [slotAct, hmod]
      · refine ⟨((4 * k + 2 : ℕ) : ℝ), ((4 * k + 3 : ℕ) : ℝ), by push_cast; linarith,
          by push_cast; linarith, ⟨4 * k + 2, ?_⟩⟩
        have hmod : (4 * k + 2) % 4 = 2 := by omega
        simp only [slotAct, hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring_nf
    · intro m hm
      fin_cases j <;> fin_cases m
      · exact absurd rfl hm
      · refine ⟨((4 * k + 1 : ℕ) : ℝ), ((4 * k + 2 : ℕ) : ℝ), by push_cast; linarith,
          by push_cast; linarith, ?_⟩
        simp only [τ, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte]
        exact ⟨k, rfl⟩
      · refine ⟨((4 * k + 3 : ℕ) : ℝ), ((4 * k + 4 : ℕ) : ℝ), by push_cast; linarith,
          le_rfl, ?_⟩
        simp only [τ, Fin.mk_one, Fin.zero_eta, one_ne_zero, false_and, ↓reduceIte, and_self]
        exact ⟨k, rfl⟩
      · exact absurd rfl hm
  have hlf_ok : LocallyFiniteUpdates 2 σ τ := by
    intro j m' T
    have hsub : UpdateTimes 2 σ τ j m' ∩ Set.Iic T ⊆
        (fun q : ℕ => (q : ℝ)) '' (Set.Iic (Nat.floor (max T 0) + 1)) := by
      intro r ⟨hup, hrT⟩
      have hnat : ∃ q : ℕ, r = (q : ℝ) := by
        rcases hup with ⟨_, a, q, hq⟩ | ⟨_, a, hab⟩
        · exact ⟨q + 1, by
            have hr : (q : ℝ) + 1 = r := congrArg (fun p => p.2.2) hq
            push_cast; exact hr.symm⟩
        · fin_cases m' <;> fin_cases j
          · simp [τ] at hab
          · simp only [τ, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte] at hab
            rcases hab with ⟨k, hk⟩
            exact ⟨4 * k + 2, congrArg Prod.snd hk.symm⟩
          · simp only [τ, Fin.mk_one, Fin.zero_eta, one_ne_zero, false_and, ↓reduceIte, and_self] at hab
            rcases hab with ⟨k, hk⟩
            exact ⟨4 * k + 4, congrArg Prod.snd hk.symm⟩
          · simp [τ] at hab
      rcases hnat with ⟨q, rfl⟩
      refine ⟨q, ?_, rfl⟩
      have hqle : (q : ℝ) ≤ max T 0 := le_trans hrT (le_max_left T 0)
      have hfl : q ≤ Nat.floor (max T 0) := Nat.le_floor hqle
      exact Nat.le_succ_of_le hfl
    exact ((Set.finite_Iic (Nat.floor (max T 0) + 1)).image _).subset hsub
  have hgrowth : ∀ k : ℕ, (28 / 25 : ℝ) ^ k ≤ |(x (4 * k : ℝ) 0 0).toReal| := by
    intro k
    have h4k : (4 * k : ℝ) = ((4 * k : ℕ) : ℝ) := by push_cast; rfl
    rw [h4k]
    simp only [x, hfloor_nat, EReal.toReal_coe]
    have hdiv : (4 * k) / 4 = k := by omega
    have hmod : (4 * k) % 4 = 0 := by omega
    simp only [slotVal, Fin.val_zero, hdiv, hmod, ↓reduceIte]
    have hg := (euclidDivRound_growth k).1
    have habs : |(-1 : ℝ) ^ k * (euclidDivRound k).1| = |(euclidDivRound k).1| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc (28 / 25 : ℝ) ^ k
        ≤ (-1 : ℝ) ^ k * (euclidDivRound k).1 := hg
      _ ≤ |(-1 : ℝ) ^ k * (euclidDivRound k).1| := le_abs_self _
      _ = |(euclidDivRound k).1| := habs
  refine ⟨σ, τ, x, ?_, hlf_ok, hgrowth, ?_⟩
  · rw [(totallyAsynchronousIterationModel (Fin 2) 2 id X fR).2]
    exact ⟨hσ_ok, hτ_ok, hcomp_ok, htr_ok, hconst_ok, hA_ok⟩
  · intro hconv
    have htend : Tendsto (fun t : ℝ => x t 0 0) atTop (nhds (0 : EReal)) := hconv.2 0 0
    have hopen : Set.Ioo ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) ∈ nhds (0 : EReal) :=
      isOpen_Ioo.mem_nhds ⟨by norm_cast, by norm_cast⟩
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually hopen)
    let k : ℕ := max 1 (Nat.floor (max T 0) + 1)
    have h4k_ge : T ≤ (4 * k : ℝ) := by
      have h1 : T ≤ max T 0 := le_max_left T 0
      have h2 : max T 0 < (Nat.floor (max T 0) + 1 : ℝ) := Nat.lt_floor_add_one (max T 0)
      have h3 : (Nat.floor (max T 0) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    have hmem := hT (4 * k : ℝ) h4k_ge
    have hlt1 : |(x (4 * k : ℝ) 0 0).toReal| < 1 := by
      have h4k_eq : (4 * k : ℝ) = ((4 * k : ℕ) : ℝ) := by push_cast; rfl
      rw [h4k_eq] at hmem ⊢
      simp only [x, EReal.toReal_coe] at hmem ⊢
      have hlo : (-1 : ℝ) < slotVal (Nat.floor ((4 * k : ℕ) : ℝ)) 0 0 :=
        EReal.coe_lt_coe_iff.mp hmem.1
      have hhi : slotVal (Nat.floor ((4 * k : ℕ) : ℝ)) 0 0 < 1 :=
        EReal.coe_lt_coe_iff.mp hmem.2
      exact abs_lt.mpr ⟨hlo, hhi⟩
    have hge1 : (1 : ℝ) ≤ (28 / 25 : ℝ) ^ k :=
      one_le_pow₀ (by norm_num)
    linarith [hgrowth k]

end EuclideanCounterexample

end PNP.BertsekasAsyncBoxConvergenceCore
