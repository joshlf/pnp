/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Nat

/-!
# Process-Level Birth–Death Time Reversal, Burke '56, Reich '57, Jackson '57/'63, & Walrand '83

This module establishes the process-level foundations of quasi-reversible and product-form open queueing
networks:

1. **Birth–Death Process Time Reversibility (`Section 1` — `stationary_birth_death_reversible`):**
   - Directly discharges the open specification in `facebookresearch/atlas-lean`
     (`WantedExt/Probability/BirthDeathReversibilityWanted.lean#L47-L73`, commit
     `0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`; excluding the already-discharged
     `LittlesLawWanted` specification): every stationary, time-homogeneous, irreducible continuous-time
     birth–death process on `{0, ..., K}` (`K > 0`) or all of `ℕ` satisfying positive holding times
     and non-explosiveness is time-reversible for arbitrary unordered or repeated real observation
     times.
   - Constructs the right-continuous time-reversed process `Y(t)` explicitly, establishes conservative
     exit rates `q_j = ∑_{k ≠ j} q(j, k)` via dyadic jump localization, proves detailed balance
     `π(n) q(n, n+1) = π(n+1) q(n+1, n)` by comparing cut-flux inequalities across forward and
     time-reversed processes, and establishes `p*(h, j, k) = p(h, j, k)` via non-explosive dyadic
     jump-count bounding without bounded-rate assumptions.
2. **Kolmogorov Cycle Sufficiency & Reversibility Criterion (`Section 2`):**
   - Closes `facebookresearch/atlas-lean` `MathlibExt/Probability/KolmogorovCycleNecessity.lean`
     (`0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`) by proving the full cycle-weight sufficiency and
     necessary-and-sufficient reversibility characterization (`IsReversible ↔ KolmogorovCycleCondition`)
     for both irreducible finite discrete-time Markov chains (`DTMC`) and continuous-time rate matrices
     (`RateMatrix`).
3. **`Burke '56` Output Theorem & `Reich '57` Tandem Independence (`Section 3`):**
   - Paul J. Burke (1956), *"The Output of a Queuing System"*, *Operations Research* 4(6):699–704,
     `doi:10.1287/opre.4.6.699`: proves that a stationary `M/M/s` queue (`λ < s μ`) is time-reversible
     via `stationary_birth_death_reversible`, so its departure process is a stationary rate-`λ`
     Poisson process whose past departures on `[0, t]` are independent of the current queue state
     `Q(t)` (verified via uniformized Poisson thinning and reversed-arrival duality).
   - Edgar Reich (1957), *"Waiting Times When Queues Are in Tandem"*, *Ann. Math. Statist.*
     28(3):768–773, `doi:10.1214/aoms/1177706889`: proves joint product-form stationarity and
     exact Laplace-transform independence `E[e^{-s_1 S_1 - s_2 S_2}]` of tandem sojourn times across
     `M/M/1` queues, contrasted against deterministic-service `M/D/1` interdeparture support failure.
4. **`Jackson '57/'63` Open Networks with Feedback (`Section 4`):**
   - James R. Jackson (1957), *"Networks of Waiting Lines"*, *Operations Research* 5(4):518–521,
     `doi:10.1287/opre.5.4.518`, and James R. Jackson (1963), *"Jobshop-Like Queueing Systems"*,
     *Management Science* 10(1):131–142, `doi:10.1287/mnsc.10.1.131`: proves traffic-equation
     existence and uniqueness via substochastic Neumann series `λ = ∑' k, (Pᵀ)^k γ`, full
     infinite-sum product-form normalization `HasSum (jacksonProdMeasure net) 1` over `Fin M → ℕ`,
     station-local balance, global balance, and time-reversed adjoint routing balance.
5. **`Walrand '83` Quasi-Reversibility & `M -> M` Cascade Invariance (`Section 5`):**
   - Jean Walrand (1983), *"A Probabilistic Look at Networks of Quasi-Reversible Queues"*, *IEEE Trans.
     Inf. Theory* 29(6):825–831, `doi:10.1109/TIT.1983.1056762`: formalizes quasi-reversibility
     (`M -> M` Poisson departure invariance) and proves product-form invariance and composite
     quasi-reversibility across cascades and feedback networks of quasi-reversible nodes.
6. **Exact Rational Separation Witnesses (`Section 6`):**
   - Balanced `3`-cycle (cycle ratio `1`, zero flux, detailed balance holds) vs. imbalanced `3`-cycle
     with uniform stationary distribution `π = [1/3, 1/3, 1/3]` and exact irreversible cyclic flux
     `1/3` (both ergodic CTMC `Q_{cyc} = 3/2, Q_{rev} = 1/2` with ratio `27 ≠ 1` and deterministic
     cyclic shift `P_{i, i+1} = 1`).
   - Exact `2`-station open Jackson network with feedback (`γ = [1/2, 1/2]`, `P = [[0, 2/3], [2/3, 0]]`,
     `μ = [3, 3]`) yielding unique traffic rates `λ = [3/2, 3/2]`, utilizations `ρ = [1/2, 1/2]`,
     normalization prefactor `1/4`, and self-adjoint time-reversed routing `P* = P`.

## Prior-Art Credits & Deductions

Strictly credits and deducts:
- `https://github.com/facebookresearch/atlas-lean` (commit `0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`):
  `MathlibExt/Probability/Process/ContinuousTimeMarkovChain/BirthDeathStationary.lean` (finite
  `Fin (K + 1)` generator stationary balance), `MathlibExt/Probability/KolmogorovCycleNecessity.lean`
  (necessity half of Kolmogorov's cycle theorem), `MathlibExt/Probability/MarkovChainTimeReversal.lean`
  (finite discrete-time row-stochastic matrix reversal), `MathlibExt/Probability/Queueing/ErlangLoss.lean`,
  and `MathlibExt/Probability/Queueing/MMsBalance.lean`. Directly discharges
  `WantedExt/Probability/BirthDeathReversibilityWanted.lean#L47-L73` (`stationary_birth_death_reversible`),
  excluding already-discharged `LittlesLawWanted`.
- `https://github.com/google-deepmind/formal-papers` (commit `d081ab71d92aad862e8210b75907fd7dde874dd7`):
  `PaperLib/Probability/Queueing/KellyWhittleCore.lean`, `PaperLib/Probability/Queueing/KellyWhittle.lean`,
  and `PaperLib/Probability/Queueing/SubstochasticRouting.lean` (generator-level local/global balance,
  Norton aggregation, and routing matrix resolvents only — without process-level reversibility,
  `Burke '56` departure independence, or normalized open infinite-state product-form measures).
- `https://github.com/nikhgarg/EconCSLib` (commit `194edcc95df74806a39b961d10dedddc6e730cce`):
  `AppliedModelingLib/Queueing/MM1/ForwardReverse/MarkedPalm.lean` (two-sided uniformized single-station
  `M/M/1` marked-Palm carrier only — without multi-station networks or `Burke '56` output independence).
-/

set_option autoImplicit false

namespace PNP.JacksonQuasiReversibilityCore

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

/-! ## Section 1: Discharge of `atlas-lean` `BirthDeathReversibilityWanted.lean` -/

section BirthDeathReversibility
private lemma nonempty_of_state_space {S : Set ℕ}
    (hS : S = Set.univ ∨ ∃ K : ℕ, 0 < K ∧ S = Set.Iic K) : Nonempty S := by
  rcases hS with rfl | ⟨K, _, rfl⟩
  · exact ⟨⟨0, trivial⟩⟩
  · exact ⟨⟨0, Nat.zero_le K⟩⟩
private def stabTo {S : Type*} (seq : ℕ → S) (k : S) : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq n = k
private noncomputable def eventualVal {S : Type*} (d : S) (seq : ℕ → S) : S := by
  classical
  exact if h : ∃ k : S, stabTo seq k then Classical.choose h else d
private lemma eventualVal_eq_of_stabTo {S : Type*} (d : S) {seq : ℕ → S} {k : S}
    (hk : stabTo seq k) : eventualVal d seq = k := by
  classical
  have hex : ∃ k', stabTo seq k' := ⟨k, hk⟩; simp only [eventualVal, hex, ↓reduceDIte]
  obtain ⟨N₁, hN₁⟩ := Classical.choose_spec hex
  obtain ⟨N₂, hN₂⟩ := hk; exact (hN₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (hN₂ (max N₁ N₂) (le_max_right _ _))
private lemma measurable_eventualVal {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (d : S) (f : ℕ → Ω → S) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω => eventualVal d (fun n => f n ω)) := by
  classical
  intro B _; have hpre : (fun ω => eventualVal d (fun n => f n ω)) ⁻¹' B =
      ⋃ k ∈ B, {ω | eventualVal d (fun n => f n ω) = k} := by
    ext ω; constructor
    · intro h; exact Set.mem_iUnion₂.mpr ⟨_, h, rfl⟩
    · intro h
      obtain ⟨k, hk, heq⟩ := Set.mem_iUnion₂.mp h; change eventualVal d (fun n => f n ω) ∈ B
      change eventualVal d (fun n => f n ω) = k at heq; rw [heq]; exact hk
  rw [hpre]; refine MeasurableSet.biUnion (Set.to_countable B) fun k _ => ?_; by_cases hkd : k = d
  · subst hkd
    have hcomp : {ω | eventualVal k (fun n => f n ω) = k} =
        (⋃ j : {j : S // j ≠ k}, {ω | stabTo (fun n => f n ω) j.1})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]; constructor
      · intro heq ⟨j, hjk⟩ hstab; exact hjk ((eventualVal_eq_of_stabTo k hstab).symm.trans heq)
      · intro hnot
        by_cases hex : ∃ j : S, stabTo (fun n => f n ω) j
        · obtain ⟨j, hj⟩ := hex
          by_cases hjk : j = k
          · exact hjk ▸ eventualVal_eq_of_stabTo k hj
          · exact False.elim (hnot ⟨j, hjk⟩ hj)
        · simp only [eventualVal, hex, ↓reduceDIte]
    rw [hcomp]; refine MeasurableSet.compl (MeasurableSet.iUnion fun j => ?_)
    have hst : {ω | stabTo (fun n => f n ω) j.1} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), f n ⁻¹' {j.1} := by
      ext ω; simp [stabTo]
    rw [hst]; exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => hf n (measurableSet_singleton j.1)
  · have heq : {ω | eventualVal d (fun n => f n ω) = k} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), f n ⁻¹' {k} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        by_cases hex : ∃ j : S, stabTo (fun n => f n ω) j
        · obtain ⟨j, hj⟩ := hex; have hjk : j = k := (eventualVal_eq_of_stabTo d hj).symm.trans h; exact hjk ▸ hj
        · simp only [eventualVal, hex, ↓reduceDIte] at h; exact absurd h.symm hkd
      · intro ⟨N, hN⟩; exact eventualVal_eq_of_stabTo d ⟨N, hN⟩
    rw [heq]; exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => hf n (measurableSet_singleton k)
private lemma continuous_const_on_Ioo {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {f : ℝ → S} {a b : ℝ} (hab : a < b) (hcont : ∀ u ∈ Set.Ioo a b, ContinuousAt f u) :
    ∀ u v : ℝ, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → f u = f v := by
  intro u v hu hv; wlog huv : u ≤ v with H
  · exact (H hab hcont v u hv hu (le_of_not_ge huv)).symm
  by_contra hne
  let B : Set ℝ := {w ∈ Set.Icc u v | f w ≠ f u}; have hvB : v ∈ B := ⟨⟨huv, le_rfl⟩, fun h => hne h.symm⟩
  have hBne : B.Nonempty := ⟨v, hvB⟩; have hBbd : BddBelow B := ⟨u, fun _ hw => hw.1.1⟩
  let c : ℝ := sInf B; have huc : u ≤ c := le_csInf hBne fun _ hw => hw.1.1; have hcv : c ≤ v := csInf_le hBbd hvB
  have hc_mem : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hu.1 huc, lt_of_le_of_lt hcv hv.2⟩; have hcc := hcont c hc_mem
  have hnhds : ∀ᶠ w in 𝓝 c, f w = f c := hcc.preimage_mem_nhds (isOpen_discrete {f c} |>.mem_nhds rfl)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds; have hfc : f c = f u := by
    by_cases hcu : c = u
    · rw [hcu]
    · have huc_lt : u < c := lt_of_le_of_ne huc (Ne.symm hcu)
      let w : ℝ := max u (c - δ / 2); have hwu : u ≤ w := le_max_left _ _
      have hwc : w < c := max_lt huc_lt (by linarith); have hdist : dist w c < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; have : c - δ / 2 ≤ w := le_max_right _ _; linarith
      have hfw : f w = f c := hδ hdist
      have hw_not_B : w ∉ B := fun hwB => absurd (csInf_le hBbd hwB) (not_le_of_gt hwc)
      have hfw_u : f w = f u := by by_contra hneq; exact hw_not_B ⟨⟨hwu, le_trans hwc.le hcv⟩, hneq⟩
      exact hfw.symm.trans hfw_u
  have h_no_B : ∀ w ∈ Set.Ioo (c - δ) (c + δ), w ∉ B := by
    intro w hw hwB; have hdist : dist w c < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact hwB.2 ((hδ hdist).trans hfc)
  have h_le : c + δ / 2 ≤ c := by
    refine le_csInf hBne fun w hw => ?_; by_contra hlt; have hw_lt : w < c + δ := by linarith
    have hw_gt : c - δ < w := (by have : c ≤ w := csInf_le hBbd hw; linarith); exact h_no_B w ⟨hw_gt, hw_lt⟩ hw
  linarith
private lemma disc_of_holding_jump {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {f : ℝ → S} {a b : ℝ} (hab : a < b) (hhold : ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), f u = f t)
    (hfab : f a ≠ f b) :
    ∃ t ∈ Set.Ioc a b, ¬ ContinuousAt f t := by
  by_contra hnone
  push Not at hnone
  let B : Set ℝ := {t ∈ Set.Icc a b | f t ≠ f a}; have hbB : b ∈ B := ⟨⟨hab.le, le_rfl⟩, hfab.symm⟩
  have hBne : B.Nonempty := ⟨b, hbB⟩; have hBbd : BddBelow B := ⟨a, fun _ ht => ht.1.1⟩
  let c : ℝ := sInf B; have hac : a ≤ c := le_csInf hBne fun _ ht => ht.1.1; have hcb : c ≤ b := csInf_le hBbd hbB
  by_cases hca : c = a
  · obtain ⟨ε, hε, ha_hold⟩ := hhold a
    have hc_ge : min b (a + ε / 2) ≤ c := by
      refine le_csInf hBne fun t ht => ?_; by_contra hlt
      have ht_lt : t < a + ε := lt_of_lt_of_le (not_le.mp hlt) (by linarith [min_le_right b (a + ε / 2)])
      have hft : f t = f a := ha_hold t ⟨ht.1.1, ht_lt⟩; exact ht.2 hft
    have hlt_min : a < min b (a + ε / 2) := lt_min hab (by linarith); linarith
  · have hca_gt : a < c := lt_of_le_of_ne hac (Ne.symm hca)
    have hc_cont : ContinuousAt f c := hnone c ⟨hca_gt, hcb⟩
    have hnhds : ∀ᶠ w in 𝓝 c, f w = f c := hc_cont.preimage_mem_nhds (isOpen_discrete {f c} |>.mem_nhds rfl)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds; have hfc : f c = f a := by
      let w : ℝ := max a (c - δ / 2); have hwa : a ≤ w := le_max_left _ _
      have hwc : w < c := max_lt hca_gt (by linarith); have hdist : dist w c < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right a (c - δ / 2)]
      have hfw : f w = f c := hδ hdist
      have hw_not_B : w ∉ B := fun hwB => absurd (csInf_le hBbd hwB) (not_le_of_gt hwc)
      have hfw_a : f w = f a := by by_contra hneq; exact hw_not_B ⟨⟨hwa, le_trans hwc.le hcb⟩, hneq⟩
      exact hfw.symm.trans hfw_a
    have h_no_B : ∀ t ∈ Set.Ioo (c - δ) (c + δ), t ∉ B := by
      intro t ht htB; have hdist : dist t c < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact htB.2 ((hδ hdist).trans hfc)
    have hc_le : c + δ / 2 ≤ c := by
      refine le_csInf hBne fun t ht => ?_; by_contra hlt; have ht_lt : t < c + δ := by linarith
      have ht_gt : c - δ < t := (by linarith [csInf_le hBbd ht]); exact h_no_B t ⟨ht_gt, ht_lt⟩ ht
    linarith
private structure MarkovCtx (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set ℕ) where
  X : ℝ → Ω → S
  hmeas : ∀ t, StronglyMeasurable (X t)
  P : ℝ≥0 → Kernel S S
  hmk : ∀ h, IsMarkovKernel (P h)
  hmarkov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
    μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural X hmeas t] =ᵐ[μ]
      fun ω => (P h (X t ω) {k}).toReal
private structure BDCtx (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set ℕ) where
  X : ℝ → Ω → S
  hmeas : ∀ t, StronglyMeasurable (X t)
  P : ℝ≥0 → Kernel S S
  hmk : ∀ h, IsMarkovKernel (P h)
  hmarkov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
    μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural X hmeas t] =ᵐ[μ]
      fun ω => (P h (X t ω) {k}).toReal
  hhold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω
  hnonexpl : ∀ᵐ ω ∂μ, ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite
  hstat : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
    IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (times i + h) ω) μ μ
  hpos : ∀ j : S, 0 < (μ {ω | X 0 ω = j}).toReal
private def BDCtx.toMk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set ℕ} (c : BDCtx Ω μ S) : MarkovCtx Ω μ S := ⟨c.X, c.hmeas, c.P, c.hmk, c.hmarkov⟩
private structure BDRateCtx (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set ℕ) where
  bd : BDCtx Ω μ S
  q : S → S → ℝ
  hrate : ∀ j k : S, j ≠ k → Tendsto (fun h : ℝ => (bd.P h.toNNReal j {k}).toReal / h) (𝓝[>] 0) (𝓝 (q j k))
  hbd : ∀ j k : S, j ≠ k → (j : ℕ) + 1 ≠ (k : ℕ) → (k : ℕ) + 1 ≠ (j : ℕ) → q j k = 0
private lemma integral_ite_one_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : Ω → Prop} [DecidablePred p] (hA : MeasurableSet {ω | p ω}) :
    (∫ ω, (if p ω then (1 : ℝ) else 0) ∂μ) = (μ {ω | p ω}).toReal := by
  have hi : (fun ω => if p ω then (1 : ℝ) else 0) = {ω | p ω}.indicator (fun _ => (1 : ℝ)) := by
    ext ω; by_cases h : p ω <;> simp [h]
  rw [hi, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
private lemma setIntegral_ite_one_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : Set Ω} {p : Ω → Prop} [DecidablePred p] (hA : MeasurableSet {ω | p ω}) :
    (∫ ω in B, (if p ω then (1 : ℝ) else 0) ∂μ) = (μ (B ∩ {ω | p ω})).toReal := by
  have hi : (fun ω => if p ω then (1 : ℝ) else 0) = {ω | p ω}.indicator (fun _ => (1 : ℝ)) := by
    ext ω; by_cases h : p ω <;> simp [h]
  rw [hi, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
private lemma kernel_singleton_ne_top {S : Set ℕ} (P : ℝ≥0 → Kernel S S)
    [∀ h, IsMarkovKernel (P h)] (h : ℝ≥0) (j k : S) : P h j {k} ≠ ⊤ := by
  have : P h j {k} ≤ P h j Set.univ := measure_mono (Set.subset_univ _)
  rw [measure_univ] at this; exact ne_top_of_le_ne_top ENNReal.one_ne_top this
private lemma kernel_singleton_le_one {S : Set ℕ} (P : ℝ≥0 → Kernel S S)
    [∀ h, IsMarkovKernel (P h)] (h : ℝ≥0) (j k : S) : (P h j {k}).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (by simpa [measure_univ] using measure_mono (Set.subset_univ {k}) (μ := P h j))
private lemma kernel_sum_finset_le_one {S : Set ℕ} (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (B : Finset S) (h : ℝ≥0) (j : S) : ∑ k ∈ B, P h j {k} ≤ 1 := by
  have hd : (B : Set S).PairwiseDisjoint fun k : S => ({k} : Set S) := fun a _ b _ hab => by simp [hab]
  rw [← measure_biUnion_finset hd fun k _ => measurableSet_singleton k]
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
private lemma kernel_sum_finset_toReal_le_one {S : Set ℕ} (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (B : Finset S) (h : ℝ≥0) (j : S) : (∑ k ∈ B, (P h j {k}).toReal) ≤ 1 := by
  rw [← ENNReal.toReal_sum fun k _ => kernel_singleton_ne_top P h j k]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (kernel_sum_finset_le_one P B h j)
private lemma fdd_prod_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : MarkovCtx Ω μ S) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), Monotone t → ∀ (x : Fin (m + 1) → S) (A : Set Ω),
      MeasurableSet[Filtration.natural c.X c.hmeas (t 0)] A →
      (μ (A ∩ {ω | ∀ i : Fin (m + 1), c.X (t i) ω = x i})).toReal = (μ (A ∩ {ω | c.X (t 0) ω = x 0})).toReal *
        ∏ i : Fin m, (c.P (t i.succ - t i.castSucc).toNNReal (x i.castSucc) {x i.succ}).toReal := by
  obtain ⟨X, hmeas, P, hmk, hmarkov⟩ := c; let _inst := hmk; dsimp only at *; intro m
  induction m with
  | zero => intro t _ x A _; simp only [Fin.prod_univ_zero, mul_one]; congr 2; ext ω; simp [Fin.forall_fin_one]
  | succ m ih =>
    intro t ht x A hA; let t' : Fin (m + 1) → ℝ := fun i => t i.castSucc
    let x' : Fin (m + 1) → S := fun i => x i.castSucc
    have ht' : Monotone t' := fun i j hij => ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    have ht0 : t' 0 = t 0 := by simp [t', Fin.castSucc_zero]
    have hx0 : x' 0 = x 0 := by simp [x', Fin.castSucc_zero]
    have hA' : MeasurableSet[Filtration.natural X hmeas (t' 0)] A := by rw [ht0]; exact hA
    have hIH := ih t' ht' x' A hA'; let u : ℝ := t (Fin.last m).castSucc
    let v : ℝ := t (Fin.last (m + 1)); let h : ℝ≥0 := (v - u).toNNReal
    have huv : u ≤ v := ht (Fin.castSucc_le_succ (Fin.last m))
    have hu_add : u + (h : ℝ) = v := by simp only [h, Real.coe_toNNReal _ (sub_nonneg.mpr huv)]; ring
    let B : Set Ω := A ∩ {ω | ∀ i : Fin (m + 1), X (t' i) ω = x' i}
    have hBm : MeasurableSet[Filtration.natural X hmeas u] B := by
      refine MeasurableSet.inter (Filtration.mono (Filtration.natural X hmeas) (ht (Fin.zero_le _)) _ hA) ?_
      have hset : {ω | ∀ i : Fin (m + 1), X (t' i) ω = x' i} =
          ⋂ i : Fin (m + 1), {ω | X (t' i) ω = x' i} := by ext ω; simp
      rw [hset]; refine MeasurableSet.iInter fun i => ?_
      have hti_le : t' i ≤ u := ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
      have hle_filt : MeasurableSpace.comap (X (t' i)) inferInstance ≤ Filtration.natural X hmeas u :=
        le_iSup₂ (f := fun j _ => MeasurableSpace.comap (X j) inferInstance) (t' i) hti_le
      exact hle_filt _ ⟨{x' i}, measurableSet_singleton _, rfl⟩
    have hB_meas0 : MeasurableSet B := (Filtration.natural X hmeas).le u _ hBm
    let f : Ω → ℝ := fun ω => if X v ω = x (Fin.last (m + 1)) then 1 else 0
    have hXvm : MeasurableSet {ω | X v ω = x (Fin.last (m + 1))} := (hmeas v).measurable (measurableSet_singleton _)
    have hf_sm : StronglyMeasurable f := by
      classical
      exact StronglyMeasurable.ite hXvm stronglyMeasurable_const stronglyMeasurable_const
    have hf_int : Integrable f μ := by
      refine Integrable.of_bound hf_sm.aestronglyMeasurable 1 (ae_of_all μ fun ω => ?_)
      dsimp [f]; split_ifs <;> norm_num
    have hset_eq : A ∩ {ω | ∀ i : Fin (m + 2), X (t i) ω = x i} =
        B ∩ {ω | X v ω = x (Fin.last (m + 1))} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, t', x']; constructor
      · intro ⟨hAω, hX⟩; exact ⟨⟨hAω, fun i => hX i.castSucc⟩, hX (Fin.last (m + 1))⟩
      · intro ⟨⟨hAω, hX'⟩, hXv⟩; refine ⟨hAω, fun i => ?_⟩; refine Fin.lastCases hXv (fun j => hX' j) i
    have hmeas_lhs : (μ (A ∩ {ω | ∀ i : Fin (m + 2), X (t i) ω = x i})).toReal = ∫ ω in B, f ω ∂μ := by
      rw [hset_eq]; exact (setIntegral_ite_one_eq μ hXvm).symm
    have hcond : ∫ ω in B, f ω ∂μ =
        ∫ ω in B, (P h (X u ω) {x (Fin.last (m + 1))}).toReal ∂μ := by
      have hm_le := (Filtration.natural X hmeas).le u; have := setIntegral_condExp hm_le hf_int hBm
      rw [← this]; refine setIntegral_congr_ae hB_meas0 ?_; have hm_u := hmarkov u h (x (Fin.last (m + 1)))
      simp_rw [hu_add] at hm_u; filter_upwards [hm_u] with ω hω _; exact hω
    have hconst : ∫ ω in B, (P h (X u ω) {x (Fin.last (m + 1))}).toReal ∂μ =
        (μ B).toReal * (P h (x (Fin.last m).castSucc) {x (Fin.last (m + 1))}).toReal := by
      have heq_on : Set.EqOn (fun ω => (P h (X u ω) {x (Fin.last (m + 1))}).toReal)
          (fun _ => (P h (x (Fin.last m).castSucc) {x (Fin.last (m + 1))}).toReal) B := by
        intro ω hω; have hXu : X u ω = x (Fin.last m).castSucc := hω.2 (Fin.last m); dsimp only; rw [hXu]
      rw [setIntegral_congr_fun hB_meas0 heq_on, setIntegral_const, smul_eq_mul]; rw [Measure.real_def, mul_comm]
    have hprod_eq : ∏ i : Fin (m + 1), (P (t i.succ - t i.castSucc).toNNReal (x i.castSucc) {x i.succ}).toReal =
        (∏ i : Fin m, (P (t' i.succ - t' i.castSucc).toNNReal (x' i.castSucc) {x' i.succ}).toReal) *
          (P h (x (Fin.last m).castSucc) {x (Fin.last (m + 1))}).toReal := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [hmeas_lhs, hcond, hconst, hIH, hprod_eq, mul_assoc, ht0, hx0]
private lemma dyadic_step_tendsto_zero {h : ℝ} (hh : 0 < h) :
    Tendsto (fun M : ℕ => h / (2 ^ M : ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun M => div_pos hh (by positivity)⟩
  have hdiv_eq : (fun M : ℕ => h / (2 ^ M : ℝ)) = fun M => h * ((1 / 2 : ℝ) ^ M) := by ext M; simp [div_eq_mul_inv]
  rw [hdiv_eq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul h
private lemma rat_nonneg_eq_nat_div {r : ℚ} (hr : 0 ≤ (r : ℝ)) :
    (r : ℝ) = ((r.num.natAbs : ℝ) / (r.den : ℝ)) := by
  have hnonneg : 0 ≤ r := Rat.cast_nonneg.mp hr; have hnum : ((r.num.natAbs : ℤ) : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hnonneg)
  have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) = r := Rat.num_div_den r
    exact_mod_cast hq.symm
  rw [h1, ← hnum]; rfl
private lemma fdd_pair_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : MarkovCtx Ω μ S) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) (j k : S) :
    (μ {ω | c.X t₁ ω = j ∧ c.X t₂ ω = k}).toReal =
      (μ {ω | c.X t₁ ω = j}).toReal * (c.P (t₂ - t₁).toNNReal j {k}).toReal := by
  obtain ⟨X, hmeas, P, hmk, hmarkov⟩ := c; let _inst := hmk; dsimp only at *
  have hfdd := fdd_prod_formula ⟨X, hmeas, P, hmk, hmarkov⟩ 1 ![t₁, t₂]
    (fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact hle
      · exact absurd hab (by decide)
      · exact le_rfl)
    ![j, k] Set.univ MeasurableSet.univ
  have heq1 : Set.univ ∩ {ω | ∀ i : Fin 2, X (![t₁, t₂] i) ω = ![j, k] i} =
      {ω | X t₁ ω = j ∧ X t₂ ω = k} := by
    ext ω; simp only [Set.univ_inter, Set.mem_ofPred_eq]
    exact ⟨fun H => ⟨H 0, H 1⟩, fun ⟨H0, H1⟩ i => by fin_cases i <;> assumption⟩
  have heq2 : Set.univ ∩ {ω | X (![t₁, t₂] 0) ω = ![j, k] 0} = {ω | X t₁ ω = j} := by ext ω; simp
  have hp : (∏ i : Fin 1, (P ((![t₁, t₂] i.succ - ![t₁, t₂] i.castSucc).toNNReal)
        (![j, k] i.castSucc) {![j, k] i.succ}).toReal) = (P (t₂ - t₁).toNNReal j {k}).toReal := by
    simp
  rwa [heq1, heq2, hp] at hfdd
private lemma stationary_single_prob_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (_hmeas : ∀ t, StronglyMeasurable (X t))
    (hstat : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
      IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (times i + h) ω) μ μ)
    (t : ℝ) (j : S) :
    μ {ω | X t ω = j} = μ {ω | X 0 ω = j} := by
  have hId := hstat 1 (fun _ => 0) t; have hcomp := hId.comp (u := fun v : Fin 1 → S => v 0) (measurable_pi_apply 0)
  have hset := hcomp.measure_mem_eq (measurableSet_singleton j)
  have heq1 : (fun v : Fin 1 → S => v 0) ∘ (fun ω _ => X 0 ω) = X 0 := rfl
  have heq2 : (fun v : Fin 1 → S => v 0) ∘ (fun ω _ => X (0 + t) ω) = X t := by ext ω; simp
  rw [heq1, heq2] at hset; simpa [Set.preimage] using hset.symm
private lemma stationary_pair_prob_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (hstat : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
      IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (times i + h) ω) μ μ)
    (t₁ t₂ h : ℝ) (B : Set (Fin 2 → S)) (hB : MeasurableSet B) :
    μ {ω | (fun i : Fin 2 => X (![t₁ + h, t₂ + h] i) ω) ∈ B} =
      μ {ω | (fun i : Fin 2 => X (![t₁, t₂] i) ω) ∈ B} := by
  have hId := hstat 2 ![t₁, t₂] h; have hset := hId.measure_mem_eq hB
  have hfun : (fun ω i => X (![t₁, t₂] i + h) ω) = fun ω i => X (![t₁ + h, t₂ + h] i) ω := by
    ext ω i; fin_cases i <;> rfl
  rw [hfun] at hset; simpa [Set.preimage] using hset.symm
private lemma stationary_pos_everywhere {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set ℕ} (_hS_ne : Nonempty S)
    (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (hmarkov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural X hmeas t] =ᵐ[μ]
        fun ω => (P h (X t ω) {k}).toReal)
    (hirr : ∀ j k : S, ∃ h : ℝ≥0, 0 < h ∧ 0 < P h j {k}) (hstat : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
      IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (times i + h) ω) μ μ) :
    ∀ j : S, 0 < (μ {ω | X 0 ω = j}).toReal := by
  have hsum : (∑' j : S, μ {ω | X 0 ω = j}) = 1 := by
    have hdisj : Pairwise (fun a b : S => Disjoint {ω | X 0 ω = a} {ω | X 0 ω = b}) := by
      intro a b hab; rw [Set.disjoint_left]; intro ω ha hb; exact hab (ha.symm.trans hb)
    have hm : ∀ j : S, MeasurableSet {ω | X 0 ω = j} := fun j => (hmeas 0).measurable (measurableSet_singleton j)
    rw [← measure_iUnion hdisj hm]
    have huniv : (⋃ j : S, {ω | X 0 ω = j}) = Set.univ := (by ext ω; simp); rw [huniv, measure_univ]
  have hex : ∃ j₀ : S, μ {ω | X 0 ω = j₀} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    simp [hnone] at hsum
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_pos : 0 < (μ {ω | X 0 ω = j₀}).toReal := ENNReal.toReal_pos hj₀ (measure_ne_top μ _); intro k
  obtain ⟨h, _, hPh⟩ := hirr j₀ k; have hfdd := fdd_pair_prob ⟨X, hmeas, P, inferInstance, hmarkov⟩ h.coe_nonneg j₀ k
  rw [sub_zero, Real.toNNReal_coe] at hfdd
  have hPh_pos : 0 < (P h j₀ {k}).toReal := ENNReal.toReal_pos hPh.ne' (kernel_singleton_ne_top P h j₀ k)
  have hle_k : (μ {ω | X 0 ω = j₀ ∧ X (h : ℝ) ω = k}).toReal ≤ (μ {ω | X (h : ℝ) ω = k}).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_); intro ω hω; exact hω.2
  rw [stationary_single_prob_eq μ X hmeas hstat (h : ℝ) k] at hle_k; linarith [mul_pos hj₀_pos hPh_pos]
private lemma kernel_zero_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) :
    ∀ j k : S, (c.P 0 j {k}).toReal = if j = k then 1 else 0 := by
  obtain ⟨X, hmeas, P, hmk, hmarkov, _, _, _, hpos⟩ := c; let _inst := hmk; dsimp only at *; intro j k
  have hfdd := fdd_pair_prob ⟨X, hmeas, P, hmk, hmarkov⟩ (le_refl (0 : ℝ)) j k
  simp only [sub_self, Real.toNNReal_zero] at hfdd; by_cases hjk : j = k
  · subst hjk
    have hset : {ω | X 0 ω = j ∧ X 0 ω = j} = {ω | X 0 ω = j} := by ext ω; simp
    rw [hset] at hfdd; have hne : (μ {ω | X 0 ω = j}).toReal ≠ 0 := (hpos j).ne'
    have hmul : (μ {ω | X 0 ω = j}).toReal * 1 =
        (μ {ω | X 0 ω = j}).toReal * (P 0 j {j}).toReal := by simpa using hfdd
    simp only [↓reduceIte]; exact (mul_left_cancel₀ hne hmul).symm
  · have hset : {ω | X 0 ω = j ∧ X 0 ω = k} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact hjk (h1.symm.trans h2)
    rw [hset, measure_empty, ENNReal.toReal_zero] at hfdd; rcases mul_eq_zero.mp hfdd.symm with h0 | h0
    · exact absurd h0 (hpos j).ne'
    · simp [hjk, h0]
private lemma kernel_sum_eq_one {S : Set ℕ} [Nonempty S] (P : ℝ≥0 → Kernel S S)
    [∀ h, IsMarkovKernel (P h)] (h : ℝ≥0) (j : S) :
    (∑' k : S, (P h j {k}).toReal) = 1 := by
  have hdisj : Pairwise (fun a b : S => Disjoint ({a} : Set S) ({b} : Set S)) := by intro a b hab; simp [hab]
  have hts : (∑' k : S, P h j {k}) = 1 := by
    rw [← measure_iUnion hdisj (fun k => measurableSet_singleton k)]
    have huniv : (⋃ k : S, ({k} : Set S)) = Set.univ := (by ext x; simp); rw [huniv, measure_univ]
  have hne : ∀ k : S, P h j {k} ≠ ⊤ := kernel_singleton_ne_top P h j; have hres := congrArg ENNReal.toReal hts
  rw [ENNReal.tsum_toReal_eq hne, ENNReal.toReal_one] at hres; exact hres
private lemma kernel_diag_tendsto_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (j : S) :
    Tendsto (fun h : ℝ => (c.P h.toNNReal j {j}).toReal) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, _, _, hpos⟩ := c; let _inst := hmk; dsimp only at *
  rw [tendsto_iff_seq_tendsto]; intro u hu; obtain ⟨hu_lim, hu_ev⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_ev
  let v : ℕ → ℝ := fun n => u (n + N₀); have hv_pos : ∀ n, 0 < v n := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hv_lim : Tendsto v atTop (𝓝 0) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  suffices hsub : Tendsto (fun n => (P (v n).toNNReal j {j}).toReal) atTop (𝓝 1) by
    have hshift : Tendsto (fun n => (P (u ((n - N₀) + N₀)).toNNReal j {j}).toReal) atTop (𝓝 1) :=
      hsub.comp (tendsto_sub_atTop_nat N₀)
    refine hshift.congr' ?_; filter_upwards [eventually_ge_atTop N₀] with n hn; simp [Nat.sub_add_cancel hn]
  have hf_ae : ∀ᵐ ω ∂μ, Tendsto (fun n => if X 0 ω = j ∧ X (v n) ω = j then (1 : ℝ) else 0)
      atTop (𝓝 (if X 0 ω = j then (1 : ℝ) else 0)) := by
    filter_upwards [hhold] with ω hω; obtain ⟨ε, hε, hε_eq⟩ := hω 0; rw [Metric.tendsto_atTop] at hv_lim
    obtain ⟨N, hN⟩ := hv_lim ε hε; refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hvn_lt : v n < ε := by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hv_pos n)] at this; exact this
    have hXeq : X (v n) ω = X 0 ω := hε_eq (v n) ⟨(hv_pos n).le, by linarith⟩
    rw [hXeq]; simp
  have hf_meas : ∀ n, AEStronglyMeasurable
      (fun ω => if X 0 ω = j ∧ X (v n) ω = j then (1 : ℝ) else 0) μ := by
    intro n; classical
    refine (StronglyMeasurable.ite
      (((hmeas 0).measurable (measurableSet_singleton j)).inter
        ((hmeas (v n)).measurable (measurableSet_singleton j)))
      stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable
  have hint : Tendsto (fun n => ∫ ω, (if X 0 ω = j ∧ X (v n) ω = j then (1 : ℝ) else 0) ∂μ)
      atTop (𝓝 (∫ ω, (if X 0 ω = j then (1 : ℝ) else 0) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hf_meas
      (integrable_const 1) (fun n => ae_of_all μ fun ω => by split_ifs <;> norm_num) hf_ae
  have hlhs : ∀ n, ∫ ω, (if X 0 ω = j ∧ X (v n) ω = j then (1 : ℝ) else 0) ∂μ =
      (μ {ω | X 0 ω = j}).toReal * (P (v n).toNNReal j {j}).toReal := by
    intro n; have hsetm : MeasurableSet {ω | X 0 ω = j ∧ X (v n) ω = j} :=
      ((hmeas 0).measurable (measurableSet_singleton j)).inter ((hmeas (v n)).measurable (measurableSet_singleton j))
    rw [integral_ite_one_eq μ hsetm]; have hfdd := fdd_pair_prob ⟨X, hmeas, P, hmk, hmarkov⟩ (hv_pos n).le j j
    rwa [sub_zero] at hfdd
  have hrhs : ∫ ω, (if X 0 ω = j then (1 : ℝ) else 0) ∂μ = (μ {ω | X 0 ω = j}).toReal :=
    integral_ite_one_eq μ ((hmeas 0).measurable (measurableSet_singleton j))
  simp_rw [hlhs, hrhs] at hint; have hdiv := hint.const_mul ((μ {ω | X 0 ω = j}).toReal)⁻¹
  have hne : (μ {ω | X 0 ω = j}).toReal ≠ 0 := (hpos j).ne'
  simpa [inv_mul_cancel_left₀ hne, inv_mul_cancel₀ hne] using hdiv
private lemma exp_of_mul_add_antitone {g : ℝ → ℝ}
    (hg0 : g 0 = 1) (hg_le : ∀ t, 0 ≤ t → g t ≤ 1) (hg_nn : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hg_anti : ∀ s t, 0 ≤ s → s ≤ t → g t ≤ g s) (hg_add : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s * g t)
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1)) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ t : ℝ, 0 ≤ t → g t = Real.exp (-q * t) := by
  have hpos_all : ∀ t : ℝ, 0 ≤ t → 0 < g t := by
    have hev : ∀ᶠ δ in 𝓝[>] 0, (1 / 2 : ℝ) < g δ := hg_lim.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let δ : ℝ := ε / 2; have hδ_pos : 0 < δ := half_pos hε_pos; have hδ_gt : (1 / 2 : ℝ) < g δ := hε ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp [δ]; linarith,
      hδ_pos⟩
    intro t ht; obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have htn : t ≤ (n : ℝ) * δ := by have := (div_lt_iff₀ hδ_pos).mp hn; linarith
    have hgn : g ((n : ℝ) * δ) = (g δ) ^ n := by
      clear ht htn hn
      induction n with
      | zero => simp [hg0]
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hg_add _ _ (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) hδ_pos.le,
          ih, pow_succ]
    have hg_pos_pow : 0 < (g δ) ^ n := pow_pos (by linarith) n
    rw [← hgn] at hg_pos_pow; exact lt_of_lt_of_le hg_pos_pow (hg_anti t ((n : ℝ) * δ) ht htn)
  let q : ℝ := -Real.log (g 1); have hq_nn : 0 ≤ q := by
    have hg1_pos : 0 < g 1 := hpos_all 1 zero_le_one; have hg1_le : g 1 ≤ 1 := hg_le 1 zero_le_one
    have hlog : Real.log (g 1) ≤ 0 := Real.log_nonpos hg1_pos.le hg1_le; linarith
  refine ⟨q, hq_nn, fun t ht => ?_⟩
  have hg1_eq : g 1 = Real.exp (-q) := by simp only [q, neg_neg]; exact (Real.exp_log (hpos_all 1 zero_le_one)).symm
  have hrat : ∀ (a : ℕ) (b : ℕ), 0 < b → g ((a : ℝ) / (b : ℝ)) = Real.exp (-q * ((a : ℝ) / (b : ℝ))) := by
    intro a b hb; have hpow_g : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → g ((m : ℝ) * x) = (g x) ^ m := by
      intro m x hx
      induction m with
      | zero => simp [hg0]
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hg_add _ _ (mul_nonneg (Nat.cast_nonneg m) hx) hx, ih, pow_succ]
    have hpow_b : (g ((a : ℝ) / (b : ℝ))) ^ b = (Real.exp (-q * ((a : ℝ) / (b : ℝ)))) ^ b := by
      have hx : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
      rw [← hpow_g b _ hx]; have hbne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hmul_b : (b : ℝ) * ((a : ℝ) / (b : ℝ)) = (a : ℝ) * 1 := by field_simp
      rw [hmul_b, hpow_g a 1 zero_le_one, hg1_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; field_simp
    have h1 := hg_nn ((a : ℝ) / (b : ℝ)) (by positivity)
    have h2 : 0 ≤ Real.exp (-q * ((a : ℝ) / (b : ℝ))) := (Real.exp_pos _).le
    exact pow_left_inj₀ h1 h2 hb.ne' |>.mp hpow_b
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev := Real.continuous_exp.comp (continuous_const.mul continuous_id) |>.continuousAt.eventually
      (Ioi_mem_nhds hlt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ_pos) (lt_add_one t))
    have hr_nn : 0 ≤ (r : ℝ) := le_trans ht hr_gt.le; have hgr : g (r : ℝ) = Real.exp (-q * (r : ℝ)) := by
      rw [rat_nonneg_eq_nat_div hr_nn]; exact hrat r.num.natAbs r.den r.pos
    have hdist : dist (r : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]; linarith [lt_of_lt_of_le hr_lt (min_le_left _ _)]
    have hexp_gt : g t < Real.exp (-q * (r : ℝ)) := hδ hdist
    have hg_le_r : g (r : ℝ) ≤ g t := hg_anti t (r : ℝ) ht hr_gt.le; linarith
  · by_cases ht0 : t = 0
    · rw [ht0, hg0, mul_zero, Real.exp_zero] at hgt; exact absurd hgt (lt_irrefl 1)
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hev := Real.continuous_exp.comp (continuous_const.mul continuous_id) |>.continuousAt.eventually
        (Iio_mem_nhds hgt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      have hlt_t : max (0 : ℝ) (t - min (t / 2) (δ / 2)) < t :=
        max_lt ht_pos (by linarith [lt_min (half_pos ht_pos) (half_pos hδ_pos)])
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hlt_t; have hr_nn : 0 ≤ (r : ℝ) := le_trans (le_max_left _ _) hr_gt.le
      have hgr : g (r : ℝ) = Real.exp (-q * (r : ℝ)) := by
        rw [rat_nonneg_eq_nat_div hr_nn]; exact hrat r.num.natAbs r.den r.pos
      have hdist : dist (r : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
        have h1 : t - min (t / 2) (δ / 2) < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr_gt
        have h2 : min (t / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _; linarith
      have hexp_lt : Real.exp (-q * (r : ℝ)) < g t := hδ hdist
      have hg_ge_r : g t ≤ g (r : ℝ) := hg_anti (r : ℝ) t hr_nn hr_lt.le; linarith
private noncomputable def staySet {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S)
    (t : ℝ) (j : S) : Set Ω := (⋂ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then {ω | X (q : ℝ) ω = j} else Set.univ) ∩
    {ω | X t ω = j}
private lemma measurableSet_staySet {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (t : ℝ) (j : S) :
    MeasurableSet (staySet X t j) := by
  refine MeasurableSet.inter ?_ ((hmeas t).measurable (measurableSet_singleton j))
  refine MeasurableSet.iInter fun q => ?_; split_ifs
  · exact (hmeas (q : ℝ)).measurable (measurableSet_singleton j)
  · exact MeasurableSet.univ
private lemma measurableSet_staySet_filtration {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (t : ℝ) (j : S) :
    MeasurableSet[Filtration.natural X hmeas t] (staySet X t j) := by
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun q => ?_
    split_ifs with hq
    · have hle : MeasurableSpace.comap (X (q : ℝ)) inferInstance ≤ Filtration.natural X hmeas t :=
        le_iSup₂ (f := fun s _ => MeasurableSpace.comap (X s) inferInstance) (q : ℝ) hq.2
      exact hle _ ⟨{j}, measurableSet_singleton j, rfl⟩
    · exact MeasurableSet.univ
  · have hle : MeasurableSpace.comap (X t) inferInstance ≤ Filtration.natural X hmeas t :=
      le_iSup₂ (f := fun s _ => MeasurableSpace.comap (X s) inferInstance) t le_rfl
    exact hle _ ⟨{j}, measurableSet_singleton j, rfl⟩
private lemma mem_staySet_iff_on_holding {S : Set ℕ} {X : ℝ → S}
    (hhold : ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u = X t) {t : ℝ} (ht : 0 ≤ t) (j : S) :
    ((∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t → X (q : ℝ) = j) ∧ X t = j) ↔
      (∀ u ∈ Set.Icc 0 t, X u = j) := by
  constructor
  · rintro ⟨hq, hXt⟩ u ⟨hu0, hut⟩
    rcases eq_or_lt_of_le hut with rfl | hut_lt
    · exact hXt
    · obtain ⟨ε, hε, hε_eq⟩ := hhold u
      obtain ⟨q, hqu, hq_lt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right u hε) hut_lt)
      have hq0 : 0 ≤ (q : ℝ) := le_trans hu0 hqu.le
      have hqt : (q : ℝ) ≤ t := (lt_of_lt_of_le hq_lt (min_le_right _ _)).le
      have hq_inc : (q : ℝ) ∈ Set.Ico u (u + ε) := ⟨hqu.le, lt_of_lt_of_le hq_lt (min_le_left _ _)⟩
      exact (hε_eq (q : ℝ) hq_inc).symm.trans (hq q hq0 hqt)
  · intro hu; exact ⟨fun q hq0 hqt => hu (q : ℝ) ⟨hq0, hqt⟩, hu t ⟨ht, le_rfl⟩⟩
private def dyadicStay {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S) (s h : ℝ) (M : ℕ) (j : S) : Set Ω :=
  ⋂ i : Fin (2 ^ M + 1), {ω | X (s + (i.1 : ℝ) * (h / (2 ^ M : ℝ))) ω = j}
private lemma measurableSet_dyadicStay {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (s h : ℝ) (M : ℕ) (j : S) :
    MeasurableSet (dyadicStay X s h M j) :=
  MeasurableSet.iInter fun _ => (hmeas _).measurable (measurableSet_singleton j)
private lemma dyadicStay_antitone {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S)
    (s h : ℝ) (j : S) :
    Antitone (fun M => dyadicStay X s h M j) := by
  refine antitone_nat_of_succ_le fun M ω hω => ?_
  simp only [dyadicStay, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢; intro i
  have hi_lt : 2 * i.1 < 2 ^ (M + 1) + 1 := by
    have : i.1 ≤ 2 ^ M := Nat.lt_succ_iff.mp i.isLt; have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := (by ring); omega
  have hmem := hω ⟨2 * i.1, hi_lt⟩; have htime : s + ((2 * i.1 : ℕ) : ℝ) * (h / (2 ^ (M + 1) : ℝ)) =
      s + (i.1 : ℝ) * (h / (2 ^ M : ℝ)) := by
    push_cast; rw [pow_succ]; ring
  rw [← htime]; exact hmem
private noncomputable def staySetFrom {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S)
    (s t : ℝ) (j : S) : Set Ω := (⋂ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then {ω | X (s + q) ω = j} else Set.univ) ∩
    {ω | X (s + t) ω = j}
private lemma staySetFrom_zero {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S) (t : ℝ) (j : S) :
    staySetFrom X 0 t j = staySet X t j := by
  ext ω; simp [staySetFrom, staySet]
private lemma mem_staySetFrom_iff_on_holding {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S)
    {s h : ℝ} (hh : 0 ≤ h) (j : S) {ω : Ω}
    (hhold : ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω) :
    ω ∈ staySetFrom X s h j ↔ ∀ u ∈ Set.Icc s (s + h), X u ω = j := by
  have hshift : ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Set.Ico t (t + ε), X (s + u) ω = X (s + t) ω := by
    intro t; obtain ⟨ε, hε, hε_eq⟩ := hhold (s + t)
    exact ⟨ε, hε, fun u hu => hε_eq (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hiff := mem_staySet_iff_on_holding hshift hh j; constructor
  · intro hmem u hu
    obtain ⟨hq, hXt⟩ := hmem; have hu0 : u - s ∈ Set.Icc 0 h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hq' : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ h → X (s + q) ω = j := by
      intro q hq0 hqh; have hq_mem := Set.mem_iInter.mp hq q
      simp only [hq0, hqh, and_self, ↓reduceIte, Set.mem_ofPred_eq] at hq_mem; exact hq_mem
    have hres := (hiff.mp ⟨hq', hXt⟩) (u - s) hu0; simpa [add_sub_cancel] using hres
  · intro hu; refine ⟨Set.mem_iInter.mpr fun q => ?_, hu (s + h) ⟨by linarith, le_rfl⟩⟩
    split_ifs with hq
    · exact hu (s + q) ⟨by linarith [hq.1], by linarith [hq.2]⟩
    · trivial
private lemma iInter_dyadicStay_ae_eq_staySetFrom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (hhold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω)
    (s : ℝ) {h : ℝ} (hh : 0 < h) (j : S) :
    (⋂ M : ℕ, dyadicStay X s h M j) =ᵐ[μ] staySetFrom X s h j := by
  filter_upwards [hhold] with ω hω; refine propext ?_; rw [mem_staySetFrom_iff_on_holding X hh.le j hω]; constructor
  · intro hD u ⟨hsu, huh⟩; rw [Set.mem_iInter] at hD
    rcases eq_or_lt_of_le huh with rfl | hu_lt
    · have h0 := Set.mem_iInter.mp (hD 0) ⟨1, by norm_num⟩
      simpa using h0
    · obtain ⟨ε, hε, hε_eq⟩ := hω u
      let d : ℝ := min ε (s + h - u); have hd_pos : 0 < d := lt_min hε (sub_pos.mpr hu_lt)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hd_pos hh); let M : ℕ := N + 1; let δ : ℝ := h / (2 ^ M : ℝ)
      have hN1_le_pow : (N + 1 : ℝ) ≤ (2 ^ M : ℝ) := by
        exact_mod_cast (Nat.lt_pow_self (a := 2) (n := M) (by norm_num : 1 < 2)).le
      have hδ_lt_d : δ < d := by
        have h1 : h / (2 ^ M : ℝ) ≤ h / ((N : ℝ) + 1) := (by gcongr); have h2 : h / ((N : ℝ) + 1) < d := by
          rw [div_eq_mul_one_div]
          calc
            h * (1 / ((N : ℝ) + 1)) < h * (d / h) := mul_lt_mul_of_pos_left hN hh
            _ = d := by field_simp
        exact lt_of_le_of_lt h1 h2
      have hδ_pos : 0 < δ := div_pos hh (by positivity); let k : ℕ := Nat.floor ((u - s) / δ) + 1
      have hk_lo : u < s + (k : ℝ) * δ := by
        have hlt := Nat.lt_floor_add_one ((u - s) / δ); have hmul := mul_lt_mul_of_pos_right hlt hδ_pos
        rw [div_mul_cancel₀ _ hδ_pos.ne'] at hmul; push_cast [k]; linarith
      have hk_hi : s + (k : ℝ) * δ ≤ u + δ := by
        have hle := Nat.floor_le (div_nonneg (sub_nonneg.mpr hsu) hδ_pos.le)
        have hmul := mul_le_mul_of_nonneg_right hle hδ_pos.le
        rw [div_mul_cancel₀ _ hδ_pos.ne'] at hmul; push_cast [k]; linarith
      have hk_lt_pow : k < 2 ^ M := by
        have hk_h : (k : ℝ) * δ < h := by linarith [lt_of_lt_of_le hδ_lt_d (min_le_right ε (s + h - u))]
        have h2m : (2 ^ M : ℝ) * δ = h := by dsimp [δ]; field_simp
        have hk_real : (k : ℝ) < (2 ^ M : ℝ) := by nlinarith [hδ_pos]
        exact_mod_cast hk_real
      have hX_k : X (s + (k : ℝ) * δ) ω = j := Set.mem_iInter.mp (hD M) ⟨k, Nat.lt_succ_of_lt hk_lt_pow⟩
      have hk_ico : s + (k : ℝ) * δ ∈ Set.Ico u (u + ε) :=
        ⟨hk_lo.le, by linarith [lt_of_lt_of_le hδ_lt_d (min_le_left ε (s + h - u))]⟩
      exact (hε_eq _ hk_ico).symm.trans hX_k
  · intro hu; rw [Set.mem_iInter]; intro M; rw [dyadicStay, Set.mem_iInter]; intro i; refine hu _ ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ (i.1 : ℝ) * (h / (2 ^ M : ℝ)) := by positivity
      linarith
    · have hi : (i.1 : ℝ) ≤ (2 ^ M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      have hprod : (i.1 : ℝ) * (h / (2 ^ M : ℝ)) ≤ (2 ^ M : ℝ) * (h / (2 ^ M : ℝ)) :=
        mul_le_mul_of_nonneg_right hi (by positivity)
      have h2m : (2 ^ M : ℝ) * (h / (2 ^ M : ℝ)) = h := by have hne : (2 ^ M : ℝ) ≠ 0 := (by positivity); field_simp
      linarith
private lemma dyadicStay_prob_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : MarkovCtx Ω μ S) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (M : ℕ) (j : S) (A : Set Ω) (hA : MeasurableSet[Filtration.natural c.X c.hmeas s] A) :
    (μ (A ∩ dyadicStay c.X s h M j)).toReal =
      (μ (A ∩ {ω | c.X s ω = j})).toReal * ((c.P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M) := by
  obtain ⟨X, hmeas, P, hmk, hmarkov⟩ := c; let _inst := hmk; dsimp only at *
  let δ : ℝ := h / (2 ^ M : ℝ); let t : Fin (2 ^ M + 1) → ℝ := fun i => s + (i.1 : ℝ) * δ; have ht : Monotone t := by
    intro a b hab; dsimp [t]; have hle : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab
    have : (a.1 : ℝ) * δ ≤ (b.1 : ℝ) * δ := mul_le_mul_of_nonneg_right hle (div_nonneg hh.le (by positivity)); linarith
  have ht0 : t 0 = s := by simp [t]
  have hA' : MeasurableSet[Filtration.natural X hmeas (t 0)] A := by rw [ht0]; exact hA
  have hfdd := fdd_prod_formula ⟨X, hmeas, P, hmk, hmarkov⟩ (2 ^ M) t ht (fun _ => j) A hA'
  have hset : A ∩ {ω | ∀ i : Fin (2 ^ M + 1), X (t i) ω = j} = A ∩ dyadicStay X s h M j := by
    ext ω; simp [dyadicStay, t, δ]
  have hprod : (∏ i : Fin (2 ^ M), (P (t i.succ - t i.castSucc).toNNReal j {j}).toReal) =
      ((P δ.toNNReal j {j}).toReal) ^ (2 ^ M) := by
    have hstep : ∀ i : Fin (2 ^ M), (t i.succ - t i.castSucc).toNNReal = δ.toNNReal := by
      intro i; congr 1; dsimp [t]; push_cast; ring
    simp [hstep, Finset.prod_const]
  rw [hset, ht0, hprod] at hfdd; exact hfdd
private lemma stay_prob_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (j : S) :
    ∃ q_exit : ℝ, 0 ≤ q_exit ∧ (∀ t : ℝ, 0 ≤ t →
        (μ (staySet c.X t j)).toReal = (μ {ω | c.X 0 ω = j}).toReal * Real.exp (-q_exit * t)) ∧
      (∀ h : ℝ, 0 < h → Tendsto (fun M : ℕ => ((c.P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M))
          atTop (𝓝 (Real.exp (-q_exit * h)))) := by
  classical
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, _, hstat, hpos⟩ := c; let _inst := hmk; dsimp only at *
  let πj : ℝ := (μ {ω | X 0 ω = j}).toReal; have hπj : 0 < πj := hpos j
  let g : ℝ → ℝ := fun t => (μ (staySet X t j)).toReal / πj
  have hdyad_lim : ∀ (s h : ℝ) (A : Set Ω), MeasurableSet[Filtration.natural X hmeas s] A → 0 < h →
      Tendsto (fun M : ℕ => (μ (A ∩ dyadicStay X s h M j)).toReal) atTop
        (𝓝 (μ (A ∩ staySetFrom X s h j)).toReal) := by
    intro s h A hA hh; have hm_le : MeasurableSet A := (Filtration.natural X hmeas).le s A hA
    have hanti : Antitone fun M : ℕ => A ∩ dyadicStay X s h M j :=
      fun M N hMN => Set.inter_subset_inter_right A (dyadicStay_antitone X s h j hMN)
    have hms : ∀ M : ℕ, NullMeasurableSet (A ∩ dyadicStay X s h M j) μ :=
      fun M => (hm_le.inter (measurableSet_dyadicStay X hmeas s h M j)).nullMeasurableSet
    have htend := tendsto_measure_iInter_atTop hms hanti ⟨0, measure_ne_top μ _⟩
    have hinter_ae : (⋂ M : ℕ, A ∩ dyadicStay X s h M j) =ᵐ[μ] (A ∩ staySetFrom X s h j) := by
      have hae := iInter_dyadicStay_ae_eq_staySetFrom μ X hhold s hh j; filter_upwards [hae] with ω hω
      refine propext ?_; simp only [Set.mem_iInter, Set.mem_inter_iff]; constructor
      · intro H; exact ⟨(H 0).1, hω.mp (Set.mem_iInter.mpr fun M => (H M).2)⟩
      · intro ⟨hAω, hsω⟩ M; exact ⟨hAω, Set.mem_iInter.mp (hω.mpr hsω) M⟩
    rw [measure_congr hinter_ae] at htend; have hcont : ContinuousAt ENNReal.toReal (μ (A ∩ staySetFrom X s h j)) :=
      ENNReal.continuousAt_toReal (measure_ne_top μ _)
    exact hcont.tendsto.comp htend
  have hstay_dyad_lim : ∀ (h : ℝ), 0 < h →
      Tendsto (fun M : ℕ => ((P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M)) atTop (𝓝 (g h)) := by
    intro h hh; have h1 := hdyad_lim 0 h Set.univ MeasurableSet.univ hh
    have h2 : (fun M : ℕ => (μ (Set.univ ∩ dyadicStay X 0 h M j)).toReal) =
        fun M => πj * ((P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M) := by
      ext M; simpa [πj] using dyadicStay_prob_eq ⟨X, hmeas, P, hmk, hmarkov⟩ 0 hh M j Set.univ MeasurableSet.univ
    rw [h2, Set.univ_inter, staySetFrom_zero] at h1
    have hdiv := h1.const_mul πj⁻¹; simpa [g, πj, inv_mul_cancel_left₀ hπj.ne', div_eq_mul_inv, mul_comm] using hdiv
  have hg0 : g 0 = 1 := by
    have hset : staySet X 0 j = {ω | X 0 ω = j} := by
      ext ω; simp only [staySet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; constructor
      · intro h; exact h.2
      · intro h0; refine ⟨fun q => ?_, h0⟩
        split_ifs with hq
        · have hq0 : q = 0 := by exact_mod_cast le_antisymm hq.2 hq.1
          simp [hq0, h0]
        · trivial
    simp [g, hset, πj, hπj.ne']
  have hg_le : ∀ t, 0 ≤ t → g t ≤ 1 := by
    intro t _; have hsub : staySet X t j ⊆ {ω | X t ω = j} := fun _ h => h.2
    have hle : (μ (staySet X t j)).toReal ≤ (μ {ω | X t ω = j}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    rw [stationary_single_prob_eq μ X hmeas hstat t j] at hle; exact (div_le_one hπj).mpr hle
  have hg_nn : ∀ t, 0 ≤ t → 0 ≤ g t := fun _ _ => div_nonneg ENNReal.toReal_nonneg hπj.le
  have hg_anti : ∀ s t, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst; have hμae : staySet X t j ≤ᵐ[μ] staySet X s j := by
      filter_upwards [hhold] with ω hω ht_mem; have h1 : ∀ u ∈ Set.Icc 0 t, X u ω = j := by
        refine (mem_staySet_iff_on_holding hω (le_trans hs hst) j).mp ⟨fun q hq0 hqt => ?_, ht_mem.2⟩
        have hqm := Set.mem_iInter.mp ht_mem.1 q
        simp only [hq0, hqt, and_self, ↓reduceIte, Set.mem_ofPred_eq] at hqm; exact hqm
      refine ⟨Set.mem_iInter.mpr fun q => ?_, h1 s ⟨hs, hst⟩⟩; split_ifs with hq
      · exact h1 (q : ℝ) ⟨hq.1, le_trans hq.2 hst⟩
      · trivial
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hμae)) hπj.le
  have hg_add : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s * g t := by
    intro s t hs ht; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hg0]
    · have hae : staySet X (s + t) j =ᵐ[μ] (staySet X s j ∩ staySetFrom X s t j) := by
        filter_upwards [hhold] with ω hω; refine propext ?_
        have h1 : ω ∈ staySet X (s + t) j ↔ ∀ u ∈ Set.Icc 0 (s + t), X u ω = j := by
          rw [← staySetFrom_zero]; simpa using mem_staySetFrom_iff_on_holding X (s := 0) (add_nonneg hs ht) j hω
        have h2 : ω ∈ staySet X s j ↔ ∀ u ∈ Set.Icc 0 s, X u ω = j := by
          rw [← staySetFrom_zero]; simpa using mem_staySetFrom_iff_on_holding X (s := 0) hs j hω
        have h3 := mem_staySetFrom_iff_on_holding X ht (s := s) j hω; rw [h1, Set.mem_inter_iff, h2, h3]; constructor
        · intro hall
          exact ⟨fun u hu => hall u ⟨hu.1, le_trans hu.2 (le_add_of_nonneg_right ht)⟩,
            fun u hu => hall u ⟨le_trans hs hu.1, hu.2⟩⟩
        · rintro ⟨hA, hB⟩ u ⟨hu0, hust⟩
          rcases le_or_gt u s with hus | hsu
          · exact hA u ⟨hu0, hus⟩
          · exact hB u ⟨hsu.le, hust⟩
      have hlim1 := hdyad_lim s t (staySet X s j) (measurableSet_staySet_filtration X hmeas s j) ht_pos
      have hsub_s : staySet X s j ∩ {ω | X s ω = j} = staySet X s j := by ext ω; simp [staySet]
      have hprod_eq : (fun M : ℕ => (μ (staySet X s j ∩ dyadicStay X s t M j)).toReal) =
          fun M => (μ (staySet X s j)).toReal * ((P (t / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M) := by
        ext M; rw [dyadicStay_prob_eq ⟨X, hmeas, P, hmk, hmarkov⟩ s ht_pos M j (staySet X s j)
          (measurableSet_staySet_filtration X hmeas s j), hsub_s]
      rw [hprod_eq] at hlim1; have hlim2 := (hstay_dyad_lim t ht_pos).const_mul (μ (staySet X s j)).toReal
      have heq_real : (μ (staySet X s j ∩ staySetFrom X s t j)).toReal =
          (μ (staySet X s j)).toReal * g t := tendsto_nhds_unique hlim1 hlim2
      rw [← measure_congr hae] at heq_real; dsimp [g]; rw [heq_real]; dsimp [g]; field_simp [hπj.ne']
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_seq_tendsto]; intro u hu; obtain ⟨hu_lim, hu_ev⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_ev
    let v : ℕ → ℝ := fun n => u (n + N₀); have hv_pos : ∀ n, 0 < v n := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hv_lim : Tendsto v atTop (𝓝 0) := hu_lim.comp (tendsto_add_atTop_nat N₀)
    suffices hsub : Tendsto (fun n => g (v n)) atTop (𝓝 1) by
      have hshift : Tendsto (fun n => g (u ((n - N₀) + N₀))) atTop (𝓝 1) := hsub.comp (tendsto_sub_atTop_nat N₀)
      refine hshift.congr' ?_; filter_upwards [eventually_ge_atTop N₀] with n hn; simp [Nat.sub_add_cancel hn]
    have hf_ae : ∀ᵐ ω ∂μ, Tendsto (fun n => if ω ∈ staySet X (v n) j then (1 : ℝ) else 0)
        atTop (𝓝 (if X 0 ω = j then (1 : ℝ) else 0)) := by
      filter_upwards [hhold] with ω hω; by_cases h0 : X 0 ω = j
      · simp only [h0, ↓reduceIte]
        obtain ⟨ε, hε, hε_eq⟩ := hω 0; rw [Metric.tendsto_atTop] at hv_lim; obtain ⟨N, hN⟩ := hv_lim ε hε
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_; have hvn_lt : v n < ε := by
          have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hv_pos n)] at this; exact this
        have hin : ω ∈ staySet X (v n) j := by
          refine ⟨Set.mem_iInter.mpr fun q => ?_, ?_⟩
          · split_ifs with hq
            · exact (hε_eq (q : ℝ) ⟨hq.1, by linarith [hq.2]⟩).trans h0
            · trivial
          · exact (hε_eq (v n) ⟨(hv_pos n).le, by linarith⟩).trans h0
        simp only [hin, ↓reduceIte]
      · simp only [h0, ↓reduceIte]; refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hout : ω ∉ staySet X (v n) j := by
          intro hin; have hq0 := Set.mem_iInter.mp hin.1 0
          simp only [Rat.cast_zero, le_refl, (hv_pos n).le, and_self, ↓reduceIte, Set.mem_ofPred_eq] at hq0
          exact h0 hq0
        simp only [hout, ↓reduceIte]
    have hf_meas : ∀ n, AEStronglyMeasurable (fun ω => if ω ∈ staySet X (v n) j then (1 : ℝ) else 0) μ := by
      intro n; exact (StronglyMeasurable.ite (measurableSet_staySet X hmeas (v n) j)
        stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable
    have hint : Tendsto (fun n => ∫ ω, (if ω ∈ staySet X (v n) j then (1 : ℝ) else 0) ∂μ)
        atTop (𝓝 (∫ ω, (if X 0 ω = j then (1 : ℝ) else 0) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hf_meas
        (integrable_const 1) (fun n => ae_of_all μ fun ω => by split_ifs <;> norm_num) hf_ae
    have hlhs : ∀ n, ∫ ω, (if ω ∈ staySet X (v n) j then (1 : ℝ) else 0) ∂μ =
        (μ (staySet X (v n) j)).toReal := fun n => integral_ite_one_eq μ (measurableSet_staySet X hmeas (v n) j)
    have hrhs : ∫ ω, (if X 0 ω = j then (1 : ℝ) else 0) ∂μ = πj :=
      integral_ite_one_eq μ ((hmeas 0).measurable (measurableSet_singleton j))
    simp_rw [hlhs, hrhs] at hint
    have hdiv := hint.const_mul πj⁻¹; simpa [g, πj, inv_mul_cancel₀ hπj.ne', div_eq_mul_inv, mul_comm] using hdiv
  obtain ⟨q_exit, hq_nn, hq_eq⟩ := exp_of_mul_add_antitone hg0 hg_le hg_nn hg_anti hg_add hg_lim
  refine ⟨q_exit, hq_nn, ?_, ?_⟩
  · intro t ht; have ht_eq := hq_eq t ht; dsimp [g] at ht_eq; simpa [mul_comm] using (div_eq_iff hπj.ne').mp ht_eq
  · intro h hh; have hlim := hstay_dyad_lim h hh; rw [hq_eq h hh.le] at hlim; exact hlim
private noncomputable def bdNeighbors (S : Set ℕ) (j : S) : Finset S := by
  classical
  let up : Finset S := if h : j.1 + 1 ∈ S then {⟨j.1 + 1, h⟩} else ∅
  let dn : Finset S := if h : 0 < j.1 ∧ j.1 - 1 ∈ S then {⟨j.1 - 1, h.2⟩} else ∅; exact up ∪ dn
private lemma mem_bdNeighbors_iff {S : Set ℕ} (j k : S) :
    k ∈ bdNeighbors S j ↔ k ≠ j ∧ (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) := by
  classical
  simp only [bdNeighbors, Finset.mem_union]; constructor
  · rintro (h | h)
    · split_ifs at h with hs
      · rw [Finset.mem_singleton] at h; subst h
        exact ⟨fun heq => by have := congrArg Subtype.val heq; simp at this, Or.inl rfl⟩
      · simp at h
    · split_ifs at h with hs
      · rw [Finset.mem_singleton] at h; subst h; refine ⟨fun heq => ?_, Or.inr (Nat.sub_add_cancel hs.1)⟩
        have hv := congrArg Subtype.val heq; dsimp at hv; omega
      · simp at h
  · rintro ⟨_, h_eq | h_eq⟩
    · left; have hs : j.1 + 1 ∈ S := h_eq ▸ k.2; split_ifs; rw [Finset.mem_singleton]; exact Subtype.ext h_eq.symm
    · right
      have hpos : 0 < j.1 := by omega
      have hs : j.1 - 1 ∈ S := by have hk_eq : k.1 = j.1 - 1 := (by omega); exact hk_eq ▸ k.2
      have hcond : 0 < j.1 ∧ j.1 - 1 ∈ S := ⟨hpos, hs⟩; split_ifs
      rw [Finset.mem_singleton]; exact Subtype.ext (by dsimp; omega)
private noncomputable def finBox (S : Set ℕ) (K : ℕ) : Finset S := by
  classical
  exact (Finset.range (K + 1)).biUnion fun m => if hm : m ∈ S then {⟨m, hm⟩} else ∅
private lemma mem_finBox {S : Set ℕ} {K : ℕ} (j : S) : j ∈ finBox S K ↔ j.1 ≤ K := by
  classical
  dsimp [finBox]; simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]; constructor
  · rintro ⟨m, hm_le, hm_mem⟩
    split_ifs at hm_mem with hmS
    · rw [Finset.mem_singleton] at hm_mem; have := congrArg Subtype.val hm_mem; dsimp at this; omega
    · simp at hm_mem
  · intro hj; refine ⟨j.1, hj, ?_⟩; simp only [j.2, ↓reduceDIte, Finset.mem_singleton]
private def firstJumpTo {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S) (h : ℝ) (M : ℕ)
    (m : Fin (2 ^ M)) (j k : S) : Set Ω := (⋂ i : Fin (m.1 + 1), {ω | X ((i.1 : ℝ) * (h / (2 ^ M : ℝ))) ω = j}) ∩
    {ω | X (((m.1 + 1 : ℕ) : ℝ) * (h / (2 ^ M : ℝ))) ω = k}
private lemma measurableSet_firstJumpTo {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (h : ℝ) (M : ℕ) (m : Fin (2 ^ M)) (j k : S) :
    MeasurableSet (firstJumpTo X h M m j k) :=
  (MeasurableSet.iInter fun _ => (hmeas _).measurable (measurableSet_singleton j)).inter
    ((hmeas _).measurable (measurableSet_singleton k))
private lemma firstJumpTo_disjoint_pair {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S) (h : ℝ) (M : ℕ)
    (j : S) {m₁ m₂ : Fin (2 ^ M)} {k₁ k₂ : S} (hk₁ : k₁ ≠ j) (hk₂ : k₂ ≠ j) (hne : (m₁, k₁) ≠ (m₂, k₂)) :
    Disjoint (firstJumpTo X h M m₁ j k₁) (firstJumpTo X h M m₂ j k₂) := by
  rw [Set.disjoint_left]; intro ω h1 h2; rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
  · have hmem := Set.mem_iInter.mp h2.1 ⟨m₁.1 + 1, by omega⟩
    exact hk₁ (h1.2.symm.trans hmem)
  · have hm : m₁ = m₂ := Fin.ext heq
    subst hm; have hk : k₁ ≠ k₂ := fun hkk => hne (by simp [hkk]); exact hk (h1.2.symm.trans h2.2)
  · have hmem := Set.mem_iInter.mp h1.1 ⟨m₂.1 + 1, by omega⟩
    exact hk₂ (h2.2.symm.trans hmem)
private lemma firstJumpTo_prob_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : MarkovCtx Ω μ S) {h : ℝ} (hh : 0 < h) (M : ℕ)
    (m : Fin (2 ^ M)) (j k : S) :
    (μ (firstJumpTo c.X h M m j k)).toReal = (μ {ω | c.X 0 ω = j}).toReal *
        ((c.P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ m.1 *
        (c.P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal := by
  obtain ⟨X, hmeas, P, hmk, hmarkov⟩ := c; let _inst := hmk; dsimp only at *; let δ : ℝ := h / (2 ^ M : ℝ)
  let t : Fin (m.1 + 2) → ℝ := fun i => (i.1 : ℝ) * δ
  let x : Fin (m.1 + 2) → S := fun i => if i.1 ≤ m.1 then j else k; have ht : Monotone t := by
    intro a b hab; dsimp [t]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (div_nonneg hh.le (by positivity))
  have hfdd := fdd_prod_formula ⟨X, hmeas, P, hmk, hmarkov⟩ (m.1 + 1) t ht x Set.univ MeasurableSet.univ
  have hset : Set.univ ∩ {ω | ∀ i : Fin (m.1 + 2), X (t i) ω = x i} = firstJumpTo X h M m j k := by
    ext ω; simp only [Set.univ_inter, Set.mem_ofPred_eq, firstJumpTo, Set.mem_inter_iff, Set.mem_iInter]; constructor
    · intro hall; refine ⟨fun i => ?_, ?_⟩
      · have hle : i.1 ≤ m.1 := Nat.lt_succ_iff.mp i.isLt
        have hi := hall ⟨i.1, by omega⟩
        simpa [t, x, δ, hle] using hi
      · have hi := hall ⟨m.1 + 1, by omega⟩
        have hnot : ¬ (m.1 + 1 ≤ m.1) := (by omega); simpa [t, x, δ, hnot] using hi
    · rintro ⟨hi, hlast⟩ i
      by_cases hle : i.1 ≤ m.1
      · have hm := hi ⟨i.1, Nat.lt_succ_of_le hle⟩; simpa [t, x, δ, hle] using hm
      · have hi_eq : i.1 = m.1 + 1 := by omega
        simpa [t, x, δ, hle, hi_eq] using hlast
  have ht0 : t 0 = 0 := (by simp [t]); have hx0 : x 0 = j := by simp [x]
  have hprod : (∏ i : Fin (m.1 + 1), (P (t i.succ - t i.castSucc).toNNReal (x i.castSucc) {x i.succ}).toReal) =
      ((P δ.toNNReal j {j}).toReal) ^ m.1 * (P δ.toNNReal j {k}).toReal := by
    rw [Fin.prod_univ_castSucc]; have hstep : ∀ i : Fin (m.1 + 1), (t i.succ - t i.castSucc).toNNReal = δ.toNNReal := by
      intro i; congr 1; dsimp [t]; push_cast; ring
    have hlast_dt : (t (Fin.last m.1).succ - t (Fin.last m.1).castSucc).toNNReal = δ.toNNReal := hstep (Fin.last m.1)
    have hlast_x1 : x (Fin.last m.1).castSucc = j := by simp [x]
    have hlast_x2 : x (Fin.last m.1).succ = k := by simp [x]
    have hpref : (∏ i : Fin m.1, (P (t i.castSucc.succ - t i.castSucc.castSucc).toNNReal
        (x i.castSucc.castSucc) {x i.castSucc.succ}).toReal) =
        ((P δ.toNNReal j {j}).toReal) ^ m.1 := by
      have hterm : ∀ i : Fin m.1, (P (t i.castSucc.succ - t i.castSucc.castSucc).toNNReal
          (x i.castSucc.castSucc) {x i.castSucc.succ}).toReal = (P δ.toNNReal j {j}).toReal := by
        intro i; have h1 : x i.castSucc.castSucc = j := by simp [x, show i.1 ≤ m.1 from i.isLt.le]
        have h2 : x i.castSucc.succ = j := by simp [x, show i.1 + 1 ≤ m.1 from i.isLt]
        rw [h1, h2, hstep i.castSucc]
      simp [hterm]
    rw [hpref, hlast_dt, hlast_x1, hlast_x2]
  rw [hset, ht0, hx0, hprod, ← mul_assoc] at hfdd; simpa [δ] using hfdd
private lemma exp_slope_tendsto (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun h : ℝ => (1 - Real.exp (-q * h)) / h) (𝓝[>] 0) (𝓝 q) := by
  have hlo : ∀ h : ℝ, 0 < h → q / (1 + q * h) ≤ (1 - Real.exp (-q * h)) / h := by
    intro h hh; have hden_pos : 0 < 1 + q * h := by positivity
    have hexp_pos : 1 + q * h ≤ Real.exp (q * h) := by linarith [Real.add_one_le_exp (q * h)]
    have hexp_neg : Real.exp (-q * h) ≤ 1 / (1 + q * h) := by
      rw [show -q * h = -(q * h) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hden_pos hexp_pos
    have hdiff : q * h / (1 + q * h) ≤ 1 - Real.exp (-q * h) := by
      have hsub : 1 - 1 / (1 + q * h) ≤ 1 - Real.exp (-q * h) := sub_le_sub_left hexp_neg 1
      have hid : 1 - 1 / (1 + q * h) = q * h / (1 + q * h) := (by field_simp [hden_pos.ne']; ring); exact hid ▸ hsub
    have hdiv := div_le_div_of_nonneg_right hdiff hh.le
    have hsimp : q * h / (1 + q * h) / h = q / (1 + q * h) := by field_simp [hh.ne', hden_pos.ne']
    exact hsimp ▸ hdiv
  have hhi : ∀ h : ℝ, 0 < h → (1 - Real.exp (-q * h)) / h ≤ q := by
    intro h hh; exact (div_le_iff₀ hh).mpr (by linarith [Real.add_one_le_exp (-q * h)])
  have hlim_lo : Tendsto (fun h : ℝ => q / (1 + q * h)) (𝓝[>] 0) (𝓝 q) := by
    have h1 : Tendsto (fun h : ℝ => 1 + q * h) (𝓝 (0 : ℝ)) (𝓝 (1 + q * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    have hdiv : Tendsto (fun h : ℝ => q / (1 + q * h)) (𝓝 (0 : ℝ)) (𝓝 (q / (1 + q * 0))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa using hdiv.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => hlo h (Set.mem_Ioi.mp hh)))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => hhi h (Set.mem_Ioi.mp hh)))
private lemma exit_rate_eq_neighbor_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} [Nonempty S] (r : BDRateCtx Ω μ S) (j : S) :
    (∀ t : ℝ, 0 ≤ t → (μ (staySet r.bd.X t j)).toReal =
      (μ {ω | r.bd.X 0 ω = j}).toReal * Real.exp (-(∑ k ∈ bdNeighbors S j, r.q j k) * t)) ∧
    Tendsto (fun h : ℝ => (1 - (r.bd.P h.toNNReal j {j}).toReal) / h) (𝓝[>] 0)
      (𝓝 (∑ k ∈ bdNeighbors S j, r.q j k)) := by
  classical
  obtain ⟨bd, q, hrate, hbd⟩ := r
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := bd; let _inst := hmk; dsimp only at *
  let πj : ℝ := (μ {ω | X 0 ω = j}).toReal; have hπj : 0 < πj := hpos j; obtain ⟨q_exit, hq_nn, hstay_eq, hdyad_lim⟩ :=
    stay_prob_exp ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ j
  have hq_nn_rates : ∀ k : S, k ≠ j → 0 ≤ q j k := by
    intro k hkj; refine ge_of_tendsto (hrate j k hkj.symm) ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => ?_)
    exact div_nonneg ENNReal.toReal_nonneg (Set.mem_Ioi.mp hh).le
  have hq_eq : q_exit = ∑ k ∈ bdNeighbors S j, q j k := by
    apply le_antisymm
    · have hineq_h : ∀ h : ℝ, 0 < h →
          (1 - Real.exp (-q_exit * h)) / h ≤ ∑ k ∈ bdNeighbors S j, q j k := by
        intro h hh; let G : ℕ → S → Set Ω := fun M k => ⋃ m : Fin (2 ^ M), firstJumpTo X h M m j k
        let A : S → Set Ω := fun k => ⋃ M₀ : ℕ, ⋂ M ≥ M₀, G M k
        have hG_meas : ∀ M k, MeasurableSet (G M k) := fun M k =>
          MeasurableSet.iUnion fun m => measurableSet_firstJumpTo X hmeas h M m j k
        have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
          MeasurableSet.iUnion fun M₀ => MeasurableSet.iInter fun M => MeasurableSet.iInter fun _ => hG_meas M k
        have hμA_le : ∀ k : S, k ≠ j → μ (A k) ≤ ENNReal.ofReal (πj * h * q j k) := by
          intro k hkj; have hG_le : ∀ M : ℕ, (μ (G M k)).toReal ≤
              πj * h * ((P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal / (h / (2 ^ M : ℝ))) := by
            intro M; have hdisj : Pairwise (fun m₁ m₂ : Fin (2 ^ M) =>
                Disjoint (firstJumpTo X h M m₁ j k) (firstJumpTo X h M m₂ j k)) := by
              intro m₁ m₂ hm; exact firstJumpTo_disjoint_pair X h M j hkj hkj (fun heq => hm (Prod.ext_iff.mp heq).1)
            have hsum_eq : μ (G M k) = ∑' m : Fin (2 ^ M), μ (firstJumpTo X h M m j k) :=
              measure_iUnion hdisj fun m => measurableSet_firstJumpTo X hmeas h M m j k
            have hsum_real : (μ (G M k)).toReal =
                ∑ m : Fin (2 ^ M), (μ (firstJumpTo X h M m j k)).toReal := by
              rw [hsum_eq, ENNReal.tsum_toReal_eq (fun m => measure_ne_top μ _), tsum_fintype]
            rw [hsum_real]; have hterm_le : ∀ m : Fin (2 ^ M), (μ (firstJumpTo X h M m j k)).toReal ≤
                πj * (P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal := fun m => by
              rw [firstJumpTo_prob_eq ⟨X, hmeas, P, hmk, hmarkov⟩ hh M m j k]
              have hpow_le : ((P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ m.1 ≤ 1 :=
                pow_le_one₀ ENNReal.toReal_nonneg (kernel_singleton_le_one P _ j j)
              have hmul1 : πj * ((P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ m.1 ≤ πj := by
                simpa using mul_le_mul_of_nonneg_left hpow_le hπj.le
              exact mul_le_mul_of_nonneg_right hmul1 ENNReal.toReal_nonneg
            have hle_sum : (∑ m : Fin (2 ^ M), (μ (firstJumpTo X h M m j k)).toReal) ≤
                ∑ _m : Fin (2 ^ M), πj * (P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal :=
              Finset.sum_le_sum fun m _ => hterm_le m
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hle_sum
            refine hle_sum.trans_eq ?_; have hpow_pos : (2 ^ M : ℝ) ≠ 0 := (by positivity); field_simp
          have hlim_rhs : Tendsto (fun M : ℕ =>
              πj * h * ((P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal / (h / (2 ^ M : ℝ))))
              atTop (𝓝 (πj * h * q j k)) :=
            ((hrate j k hkj.symm).comp (dyadic_step_tendsto_zero hh)).const_mul (πj * h)
          have hB_le : ∀ M₀ : ℕ, (μ (⋂ M ≥ M₀, G M k)).toReal ≤ πj * h * q j k := by
            intro M₀; refine le_of_forall_pos_le_add fun ε hε => ?_
            obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_rhs ε hε
            let M := max M₀ N; have hGM := hG_le M; have hdist := hN M (le_max_right _ _)
            have hlt : πj * h * ((P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal / (h / (2 ^ M : ℝ))) <
                πj * h * q j k + ε := by
              rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
            have hsub : (⋂ M' ≥ M₀, G M' k) ⊆ G M k := Set.iInter₂_subset M (le_max_left _ _)
            exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans (hGM.trans hlt.le)
          have hA_eq : μ (A k) = ⨆ M₀ : ℕ, μ (⋂ M ≥ M₀, G M k) := by
            have hmono : Monotone fun M₀ : ℕ => ⋂ M ≥ M₀, G M k :=
              fun a b hab => Set.iInter₂_mono' fun M hM => ⟨M, le_trans hab hM, subset_rfl⟩
            exact hmono.measure_iUnion
          rw [hA_eq]; refine iSup_le fun M₀ => ?_; rw [← ENNReal.ofReal_toReal (measure_ne_top μ (⋂ M ≥ M₀, G M k))]
          exact ENNReal.ofReal_le_ofReal (hB_le M₀)
        have hsub_ae : ({ω | X 0 ω = j} \ staySet X h j : Set Ω) ≤ᵐ[μ]
            ⋃ k : {k : S // k ≠ j}, A k.1 := by
          filter_upwards [hhold, hnonexpl] with ω hω_h hω_n ⟨h0, hnot⟩
          have hnot_all : ¬ ∀ u ∈ Set.Icc 0 h, X u ω = j := by
            intro hall
            have hmem_from := (mem_staySetFrom_iff_on_holding X (s := 0) hh.le j hω_h).mpr (by simpa using hall)
            rw [staySetFrom_zero] at hmem_from; exact hnot hmem_from
          push Not at hnot_all
          obtain ⟨u, hu, hXu⟩ := hnot_all
          have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (fun h0u => hXu (h0u ▸ h0)); have hfin := hω_n 0 h
          let D : Finset ℝ := hfin.toFinset.filter (0 < ·); have hD_ne : D.Nonempty := by
            obtain ⟨t, ht_ioc, ht_nd⟩ := disc_of_holding_jump hu_pos hω_h (fun heq => hXu (heq.symm.trans h0))
            exact ⟨t, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr
              ⟨⟨ht_ioc.1.le, le_trans ht_ioc.2 hu.2⟩, ht_nd⟩, ht_ioc.1⟩⟩
          let τ : ℝ := D.min' hD_ne; have hτ_mem := Finset.mem_filter.mp (D.min'_mem hD_ne)
          have hτ_gt : 0 < τ := hτ_mem.2; have hτ_le : τ ≤ h := (hfin.mem_toFinset.mp hτ_mem.1).1.2
          have hτ_nd : ¬ ContinuousAt (fun w => X w ω) τ := (hfin.mem_toFinset.mp hτ_mem.1).2
          have hbefore : ∀ w ∈ Set.Ico 0 τ, X w ω = j := by
            intro w ⟨hw0, hw_lt⟩; by_contra hw_ne; rcases eq_or_lt_of_le hw0 with rfl | hw_pos
            · exact hw_ne h0
            · obtain ⟨t', ht'_ioc, ht'_nd⟩ :=
                disc_of_holding_jump hw_pos hω_h (fun heq => hw_ne (heq.symm.trans h0))
              have ht'_D : t' ∈ D := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr
                ⟨⟨ht'_ioc.1.le, le_trans ht'_ioc.2 (le_trans hw_lt.le hτ_le)⟩, ht'_nd⟩, ht'_ioc.1⟩
              exact absurd (D.min'_le t' ht'_D) (not_le_of_gt (lt_of_le_of_lt ht'_ioc.2 hw_lt))
          let k : S := X τ ω; obtain ⟨ε, hε_pos, hε_eq⟩ := hω_h τ; have hkj : k ≠ j := by
            intro hkeq; have hconst : ContinuousAt (fun w => X w ω) τ := by
              refine (continuousAt_const (y := X τ ω)).congr ?_
              refine Filter.eventually_of_mem (Ioo_mem_nhds hτ_gt (lt_add_of_pos_right τ hε_pos)) ?_; intro w hw
              rcases lt_or_ge w τ with hlt | hge
              · exact ((hbefore w ⟨hw.1.le, hlt⟩).trans hkeq.symm).symm
              · exact (hε_eq w ⟨hge, hw.2⟩).symm
            exact hτ_nd hconst
          obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hε_pos hh); let M₀ : ℕ := N₀ + 1
          rw [Set.mem_iUnion]; refine ⟨⟨k, hkj⟩, Set.mem_iUnion.mpr ⟨M₀, Set.mem_iInter₂.mpr fun M hM => ?_⟩⟩
          let δ : ℝ := h / (2 ^ M : ℝ); have hδ_pos : 0 < δ := div_pos hh (by positivity); have hδ_lt_ε : δ < ε := by
            have hN_le_M : (N₀ : ℝ) + 1 ≤ (2 ^ M : ℝ) := by
              have h1 : (N₀ + 1 : ℕ) ≤ 2 ^ M₀ := (Nat.lt_pow_self (a := 2) (n := M₀) (by norm_num)).le
              have h2 : 2 ^ M₀ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
              exact_mod_cast le_trans h1 h2
            have h1 : h / (2 ^ M : ℝ) ≤ h / ((N₀ : ℝ) + 1) := (by gcongr); have h2 : h / ((N₀ : ℝ) + 1) < ε := by
              rw [div_eq_mul_one_div]
              calc h * (1 / ((N₀ : ℝ) + 1)) < h * (ε / h) := mul_lt_mul_of_pos_left hN₀ hh
                _ = ε := by field_simp
            exact lt_of_le_of_lt h1 h2
          let Sm : Finset (Fin (2 ^ M)) := Finset.univ.filter fun m : Fin (2 ^ M) => τ ≤ ((m.1 + 1 : ℕ) : ℝ) * δ
          have hSm_ne : Sm.Nonempty := by
            have hpow_pos : 0 < 2 ^ M := by positivity
            refine ⟨⟨2 ^ M - 1, Nat.sub_lt hpow_pos Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hsub_add : 2 ^ M - 1 + 1 = 2 ^ M := Nat.sub_add_cancel hpow_pos
            have h2m : (2 ^ M : ℝ) * δ = h := (by dsimp [δ]; field_simp); simpa [hsub_add, h2m] using hτ_le
          let m := Sm.min' hSm_ne; have hm_mem := Finset.mem_filter.mp (Sm.min'_mem hSm_ne)
          have hm_lo : (m.1 : ℝ) * δ < τ := by
            by_cases hm0 : m.1 = 0
            · simpa [hm0] using hτ_gt
            · have hm_lt : m.1 - 1 < 2 ^ M := by omega
              have hnot_m : (⟨m.1 - 1, hm_lt⟩ : Fin (2 ^ M)) ∉ Sm := fun hin =>
                absurd (Sm.min'_le _ hin) (not_le_of_gt (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos))
              simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_m
              simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] using hnot_m
          refine Set.mem_iUnion.mpr ⟨m, Set.mem_iInter.mpr fun i => ?_, ?_⟩
          · have hi_le : (i.1 : ℝ) * δ ≤ (m.1 : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hδ_pos.le
            exact hbefore _ ⟨by positivity, lt_of_le_of_lt hi_le hm_lo⟩
          · have hhi : ((m.1 + 1 : ℕ) : ℝ) * δ < τ + ε := by
              push_cast; linarith
            exact hε_eq _ ⟨hm_mem.2, hhi⟩
        have hμ_diff : μ ({ω | X 0 ω = j} \ staySet X h j) ≤
            ∑ k ∈ bdNeighbors S j, ENNReal.ofReal (πj * h * q j k) := by
          refine (measure_mono_ae hsub_ae).trans ((measure_iUnion_le _).trans ?_)
          have hle_sum : (∑' k : {k : S // k ≠ j}, μ (A k.1)) ≤
              ∑' k : {k : S // k ≠ j}, ENNReal.ofReal (πj * h * q j k.1) :=
            ENNReal.tsum_le_tsum fun k => hμA_le k.1 k.2
          refine hle_sum.trans_eq ?_; have hne_zero : ∀ k : {k : S // k ≠ j}, k.1 ∉ bdNeighbors S j →
              ENNReal.ofReal (πj * h * q j k.1) = 0 := by
            intro k hk_nb; have hk_bd := (mem_bdNeighbors_iff j k.1).not.mp hk_nb
            push Not at hk_bd
            have hpair := hk_bd k.2; have hq0 := hbd j k.1 k.2.symm hpair.1 hpair.2; simp [hq0]
          have hfin_eq : (∑' k : {k : S // k ≠ j}, ENNReal.ofReal (πj * h * q j k.1)) =
              ∑ k ∈ bdNeighbors S j, ENNReal.ofReal (πj * h * q j k) := by
            let f : S → ℝ≥0∞ := fun k => if k ∈ bdNeighbors S j then ENNReal.ofReal (πj * h * q j k) else 0
            have hsub_sum : (∑' k : {k : S // k ≠ j}, ENNReal.ofReal (πj * h * q j k.1)) =
                ∑' k : {k : S // k ≠ j}, f k.1 := by
              refine tsum_congr fun k => ?_; by_cases hkn : k.1 ∈ bdNeighbors S j
              · simp [f, hkn]
              · simp [f, hkn, hne_zero k hkn]
            have hf_off : ∀ k : S, k ∉ ({k : S | k ≠ j} : Set S) → f k = 0 := by
              intro k hk; have hkj : k = j := by simpa using hk
              rw [hkj]; simp [f, (mem_bdNeighbors_iff j j).not.mpr (by simp)]
            have hts_S : (∑' k : {k : S // k ≠ j}, f k.1) = ∑' k : S, f k :=
              tsum_subtype_eq_of_support_subset fun k hfk => by by_contra hkj; exact hfk (hf_off k hkj)
            rw [hsub_sum, hts_S, tsum_eq_sum (s := bdNeighbors S j)]
            · exact Finset.sum_congr rfl fun k hk => by simp [f, hk]
            · intro k hk; simp [f, hk]
          exact hfin_eq
        have hstay_sub : staySet X h j ⊆ {ω | X 0 ω = j} := by
          intro ω hω; have hq0 := Set.mem_iInter.mp hω.1 0
          simp only [Rat.cast_zero, le_refl, hh.le, and_self, ↓reduceIte, Set.mem_ofPred_eq] at hq0; exact hq0
        have hdiff_real : (μ ({ω | X 0 ω = j} \ staySet X h j)).toReal = πj * (1 - Real.exp (-q_exit * h)) := by
          rw [measure_sdiff hstay_sub (measurableSet_staySet X hmeas h j).nullMeasurableSet
            (measure_ne_top μ _), ENNReal.toReal_sub_of_le (measure_mono hstay_sub) (measure_ne_top μ _),
            hstay_eq h hh.le]
          dsimp [πj]; ring
        have hsum_real : (∑ k ∈ bdNeighbors S j, ENNReal.ofReal (πj * h * q j k)).toReal =
            πj * h * ∑ k ∈ bdNeighbors S j, q j k := by
          rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
          have hcongr : (∑ k ∈ bdNeighbors S j, (ENNReal.ofReal (πj * h * q j k)).toReal) =
              ∑ k ∈ bdNeighbors S j, πj * h * q j k := by
            refine Finset.sum_congr rfl fun k hk => ENNReal.toReal_ofReal ?_
            have hkj := ((mem_bdNeighbors_iff j k).mp hk).1
            exact mul_nonneg (mul_nonneg hπj.le hh.le) (hq_nn_rates k hkj)
          rw [hcongr, ← Finset.mul_sum]
        have hfin_sum : (∑ k ∈ bdNeighbors S j, ENNReal.ofReal (πj * h * q j k)) ≠ ⊤ :=
          (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top).ne
        have hle := ENNReal.toReal_mono hfin_sum hμ_diff
        rw [hdiff_real, hsum_real] at hle; exact (div_le_iff₀ hh).mpr ((mul_le_mul_iff_right₀ hπj).mp (by linarith))
      exact le_of_tendsto (exp_slope_tendsto q_exit hq_nn)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => hineq_h h (Set.mem_Ioi.mp hh)))
    · have hineq_h : ∀ h : ℝ, 0 < h →
          Real.exp (-q_exit * h) * ∑ k ∈ bdNeighbors S j, q j k ≤ (1 - Real.exp (-q_exit * h)) / h := by
        intro h hh; have hstep_lim := dyadic_step_tendsto_zero hh; have h_M : ∀ M : ℕ, Real.exp (-q_exit * h) *
            (∑ k ∈ bdNeighbors S j, (P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal / (h / (2 ^ M : ℝ))) ≤
            (1 - ((P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M)) / h := by
          intro M; let δ : ℝ := h / (2 ^ M : ℝ); have hδ : 0 < δ := div_pos hh (by positivity)
          have hsub_stay : staySet X h j ≤ᵐ[μ] dyadicStay X 0 h M j := by
            filter_upwards [hhold] with ω hω hsω; have h1 : ∀ u ∈ Set.Icc 0 h, X u ω = j := by
              rw [← staySetFrom_zero] at hsω; simpa using (mem_staySetFrom_iff_on_holding X hh.le j hω).mp hsω
            rw [dyadicStay, Set.mem_iInter]; intro i; refine h1 _ ⟨by positivity, ?_⟩
            have hi : (i.1 : ℝ) ≤ (2 ^ M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
            have h2m : (2 ^ M : ℝ) * δ = h := by dsimp [δ]; field_simp
            have : (i.1 : ℝ) * δ ≤ (2 ^ M : ℝ) * δ := mul_le_mul_of_nonneg_right hi hδ.le
            simpa [zero_add, h2m] using this
          have hexp_le_pow : Real.exp (-q_exit * h) ≤ ((P δ.toNNReal j {j}).toReal) ^ (2 ^ M) := by
            have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_stay); rw [hstay_eq h hh.le] at h1
            have h2 := dyadicStay_prob_eq ⟨X, hmeas, P, hmk, hmarkov⟩ 0 hh M j Set.univ MeasurableSet.univ
            simp only [Set.univ_inter] at h2; rw [h2] at h1; exact (mul_le_mul_iff_right₀ hπj).mp h1
          have hdisj : Pairwise (fun a b : Fin (2 ^ M) × bdNeighbors S j =>
              Disjoint (firstJumpTo X h M a.1 j a.2.1) (firstJumpTo X h M b.1 j b.2.1)) := by
            intro a b hab; refine firstJumpTo_disjoint_pair X h M j ((mem_bdNeighbors_iff j a.2.1).mp a.2.2).1
              ((mem_bdNeighbors_iff j b.2.1).mp b.2.2).1 ?_
            intro heq; exact hab (Prod.ext (Prod.ext_iff.mp heq).1 (Subtype.ext (Prod.ext_iff.mp heq).2))
          have hsub_all : ∀ p : Fin (2 ^ M) × bdNeighbors S j,
              firstJumpTo X h M p.1 j p.2.1 ⊆ {ω | X 0 ω = j} \ dyadicStay X 0 h M j := by
            intro p ω hω; refine ⟨?_, fun hd => ?_⟩
            · have hi0 := Set.mem_iInter.mp hω.1 ⟨0, Nat.succ_pos _⟩; simpa using hi0
            · have hm1 := Set.mem_iInter.mp hd ⟨p.1.1 + 1, Nat.add_lt_add_right p.1.isLt 1⟩
              simp only [Set.mem_ofPred_eq, zero_add] at hm1
              exact ((mem_bdNeighbors_iff j p.2.1).mp p.2.2).1 (hω.2.symm.trans hm1)
          have hUnion_le : μ (⋃ p : Fin (2 ^ M) × bdNeighbors S j, firstJumpTo X h M p.1 j p.2.1) ≤
              μ ({ω | X 0 ω = j} \ dyadicStay X 0 h M j) :=
            measure_mono (Set.iUnion_subset hsub_all)
          have hsum_lhs : (μ (⋃ p : Fin (2 ^ M) × bdNeighbors S j, firstJumpTo X h M p.1 j p.2.1)).toReal =
              ∑ m : Fin (2 ^ M), ∑ k ∈ bdNeighbors S j, (μ (firstJumpTo X h M m j k)).toReal := by
            rw [measure_iUnion hdisj fun p => measurableSet_firstJumpTo X hmeas h M p.1 j p.2.1,
              ENNReal.tsum_toReal_eq (fun p => measure_ne_top μ _), tsum_fintype,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m _ => ?_
            exact Finset.sum_coe_sort (bdNeighbors S j) fun k => (μ (firstJumpTo X h M m j k)).toReal
          have hdyad_sub : dyadicStay X 0 h M j ⊆ {ω | X 0 ω = j} := fun ω hω => by
            simpa using Set.mem_iInter.mp hω ⟨0, Nat.succ_pos _⟩
          have hdiff_rhs : (μ ({ω | X 0 ω = j} \ dyadicStay X 0 h M j)).toReal =
              πj * (1 - ((P δ.toNNReal j {j}).toReal) ^ (2 ^ M)) := by
            rw [measure_sdiff hdyad_sub (measurableSet_dyadicStay X hmeas 0 h M j).nullMeasurableSet
              (measure_ne_top μ _), ENNReal.toReal_sub_of_le (measure_mono hdyad_sub) (measure_ne_top μ _)]
            have h2 := dyadicStay_prob_eq ⟨X, hmeas, P, hmk, hmarkov⟩ 0 hh M j Set.univ MeasurableSet.univ
            simp only [Set.univ_inter] at h2; rw [h2]; dsimp [πj]; ring
          have hle_real := ENNReal.toReal_mono (measure_ne_top μ _) hUnion_le; rw [hsum_lhs, hdiff_rhs] at hle_real
          have hterm_ge : ∀ (m : Fin (2 ^ M)) (k : S), πj * Real.exp (-q_exit * h) * (P δ.toNNReal j {k}).toReal ≤
                (μ (firstJumpTo X h M m j k)).toReal := fun m k => by
            rw [firstJumpTo_prob_eq ⟨X, hmeas, P, hmk, hmarkov⟩ hh M m j k]
            have hpow_ge : ((P δ.toNNReal j {j}).toReal) ^ (2 ^ M) ≤ ((P δ.toNNReal j {j}).toReal) ^ m.1 :=
              pow_le_pow_of_le_one ENNReal.toReal_nonneg (kernel_singleton_le_one P _ j j) m.isLt.le
            have hpow_exp : Real.exp (-q_exit * h) ≤ ((P δ.toNNReal j {j}).toReal) ^ m.1 := hexp_le_pow.trans hpow_ge
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_exp hπj.le) ENNReal.toReal_nonneg
          have hsum_ge : πj * Real.exp (-q_exit * h) * (2 ^ M : ℝ) *
              (∑ k ∈ bdNeighbors S j, (P δ.toNNReal j {k}).toReal) ≤
              ∑ m : Fin (2 ^ M), ∑ k ∈ bdNeighbors S j, (μ (firstJumpTo X h M m j k)).toReal := by
            calc πj * Real.exp (-q_exit * h) * (2 ^ M : ℝ) * (∑ k ∈ bdNeighbors S j, (P δ.toNNReal j {k}).toReal)
                = ∑ _m : Fin (2 ^ M), ∑ k ∈ bdNeighbors S j,
                    πj * Real.exp (-q_exit * h) * (P δ.toNNReal j {k}).toReal := by
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
                    Nat.cast_pow, Nat.cast_ofNat]
                  ring
              _ ≤ ∑ m : Fin (2 ^ M), ∑ k ∈ bdNeighbors S j, (μ (firstJumpTo X h M m j k)).toReal :=
                  Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => hterm_ge m k
          have hcomb := hsum_ge.trans hle_real; have h2m : (2 ^ M : ℝ) * δ = h := by dsimp [δ]; field_simp
          have hdiv := div_le_div_of_nonneg_right hcomb (mul_pos hπj hh).le
          have hcancel : πj * (1 - ((P δ.toNNReal j {j}).toReal) ^ (2 ^ M)) / (πj * h) =
              (1 - ((P δ.toNNReal j {j}).toReal) ^ (2 ^ M)) / h := by field_simp [hπj.ne']
          have hLHS : Real.exp (-q_exit * h) * (∑ k ∈ bdNeighbors S j, (P δ.toNNReal j {k}).toReal / δ) =
              (πj * Real.exp (-q_exit * h) * (2 ^ M : ℝ) *
                ∑ k ∈ bdNeighbors S j, (P δ.toNNReal j {k}).toReal) / (πj * h) := by
            rw [← Finset.sum_div]; have hδne : δ ≠ 0 := hδ.ne'; have h2m_ne : (2 ^ M : ℝ) ≠ 0 := by positivity
            calc Real.exp (-q_exit * h) * ((∑ k ∈ bdNeighbors S j, (P δ.toNNReal j {k}).toReal) / δ)
                = (πj * Real.exp (-q_exit * h) * ((2 ^ M : ℝ) *
                    ∑ k ∈ bdNeighbors S j, (P δ.toNNReal j {k}).toReal)) / (πj * ((2 ^ M : ℝ) * δ)) := by
                  field_simp [hπj.ne', hδne, h2m_ne]
              _ = _ := by rw [h2m]; ring
          rw [hLHS]; exact hdiv.trans_eq hcancel
        have hlim_L : Tendsto (fun M : ℕ => Real.exp (-q_exit * h) *
            ∑ k ∈ bdNeighbors S j, (P (h / (2 ^ M : ℝ)).toNNReal j {k}).toReal / (h / (2 ^ M : ℝ)))
            atTop (𝓝 (Real.exp (-q_exit * h) * ∑ k ∈ bdNeighbors S j, q j k)) := by
          refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k hk => ?_)
          exact (hrate j k ((mem_bdNeighbors_iff j k).mp hk).1.symm).comp hstep_lim
        have hlim_R : Tendsto (fun M : ℕ => (1 - ((P (h / (2 ^ M : ℝ)).toNNReal j {j}).toReal) ^ (2 ^ M)) / h)
            atTop (𝓝 ((1 - Real.exp (-q_exit * h)) / h)) :=
          ((tendsto_const_nhds.sub (hdyad_lim h hh)).div_const h)
        exact le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall h_M)
      have hlim_1 : Tendsto (fun h : ℝ => Real.exp (-q_exit * h) * ∑ k ∈ bdNeighbors S j, q j k)
          (𝓝[>] 0) (𝓝 (∑ k ∈ bdNeighbors S j, q j k)) := by
        have he0 : Tendsto (fun h : ℝ => Real.exp (-q_exit * h)) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun x : ℝ => Real.exp (-q_exit * x)) 0 :=
            Real.continuous_exp.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using he0.mul_const (∑ k ∈ bdNeighbors S j, q j k)
      exact le_of_tendsto_of_tendsto hlim_1 (exp_slope_tendsto q_exit hq_nn)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => hineq_h h (Set.mem_Ioi.mp hh)))
  refine ⟨fun t ht => ?_, ?_⟩
  · simpa [hq_eq] using hstay_eq t ht
  · have h_upper : ∀ h : ℝ, 0 < h →
        (1 - (P h.toNNReal j {j}).toReal) / h ≤ (1 - Real.exp (-q_exit * h)) / h := by
      intro h hh; have hsub : staySet X h j ⊆ {ω | X 0 ω = j ∧ X h ω = j} := fun ω hω => by
        have h0 := Set.mem_iInter.mp hω.1 0
        simp only [Rat.cast_zero, le_refl, hh.le, and_self, ↓reduceIte, Set.mem_ofPred_eq] at h0; exact ⟨h0, hω.2⟩
      have hfdd := fdd_pair_prob ⟨X, hmeas, P, hmk, hmarkov⟩ hh.le j j; rw [sub_zero] at hfdd
      have hle := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub); rw [hstay_eq h hh.le, hfdd] at hle
      have hexp_le : Real.exp (-q_exit * h) ≤ (P h.toNNReal j {j}).toReal := (mul_le_mul_iff_right₀ hπj).mp hle
      exact div_le_div_of_nonneg_right (by linarith) hh.le
    have h_lower : ∀ h : ℝ, 0 < h → (∑ k ∈ bdNeighbors S j, (P h.toNNReal j {k}).toReal / h) ≤
          (1 - (P h.toNNReal j {j}).toReal) / h := by
      intro h hh; have hsum_all := kernel_sum_eq_one P h.toNNReal j
      have hne : ∀ k : S, P h.toNNReal j {k} ≠ ⊤ := kernel_singleton_ne_top P h.toNNReal j
      have hsumm : Summable fun k : S => (P h.toNNReal j {k}).toReal :=
        ENNReal.summable_toReal (by
          rw [← measure_iUnion (fun a b hab => by simp [hab]) (fun k => measurableSet_singleton k)]
          have : (⋃ k : S, ({k} : Set S)) = Set.univ := by ext x; simp
          rw [this, measure_univ]; exact ENNReal.one_ne_top)
      have hsub_le : (∑ k ∈ insert j (bdNeighbors S j), (P h.toNNReal j {k}).toReal) ≤
          ∑' k : S, (P h.toNNReal j {k}).toReal :=
        hsumm.sum_le_tsum (insert j (bdNeighbors S j)) fun _ _ => ENNReal.toReal_nonneg
      rw [hsum_all] at hsub_le; have hj_not : j ∉ bdNeighbors S j := fun hin => ((mem_bdNeighbors_iff j j).mp hin).1 rfl
      rw [Finset.sum_insert hj_not] at hsub_le; rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by linarith) hh.le
    have hlim_L : Tendsto (fun h : ℝ => ∑ k ∈ bdNeighbors S j, (P h.toNNReal j {k}).toReal / h)
        (𝓝[>] 0) (𝓝 (∑ k ∈ bdNeighbors S j, q j k)) :=
      tendsto_finsetSum _ fun k hk => hrate j k ((mem_bdNeighbors_iff j k).mp hk).1.symm
    have hlim_R : Tendsto (fun h : ℝ => (1 - Real.exp (-q_exit * h)) / h)
        (𝓝[>] 0) (𝓝 (∑ k ∈ bdNeighbors S j, q j k)) := by
      simpa [hq_eq] using exp_slope_tendsto q_exit hq_nn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_L hlim_R
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => h_lower h (Set.mem_Ioi.mp hh)))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => h_upper h (Set.mem_Ioi.mp hh)))
private lemma stationary_kernel_balance_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (h : ℝ≥0) (k : S) :
    μ {ω | c.X 0 ω = k} = ∑' j : S, μ {ω | c.X 0 ω = j} * c.P h j {k} := by
  obtain ⟨X, hmeas, P, hmk, hmarkov, _, _, hstat, _⟩ := c; let _inst := hmk; dsimp only at *
  have h_part : {ω | X (h : ℝ) ω = k} = ⋃ j : S, {ω | X 0 ω = j ∧ X (h : ℝ) ω = k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact ⟨fun hk => ⟨X 0 ω, rfl, hk⟩, fun ⟨_, _, hk⟩ => hk⟩
  have hdisj : Pairwise (fun a b : S => Disjoint
      {ω | X 0 ω = a ∧ X (h : ℝ) ω = k} {ω | X 0 ω = b ∧ X (h : ℝ) ω = k}) := by
    intro a b hab; rw [Set.disjoint_left]; intro ω ⟨ha, _⟩ ⟨hb, _⟩; exact hab (ha.symm.trans hb)
  have hm_j : ∀ j : S, MeasurableSet {ω | X 0 ω = j ∧ X (h : ℝ) ω = k} := fun j =>
    ((hmeas 0).measurable (measurableSet_singleton j)).inter ((hmeas (h : ℝ)).measurable (measurableSet_singleton k))
  rw [← stationary_single_prob_eq μ X hmeas hstat (h : ℝ) k, h_part, measure_iUnion hdisj hm_j]
  refine tsum_congr fun j => ?_; have hfdd := fdd_pair_prob ⟨X, hmeas, P, hmk, hmarkov⟩ h.coe_nonneg j k
  rw [sub_zero, Real.toNNReal_coe] at hfdd; have hm1 : μ {ω | X 0 ω = j ∧ X (h : ℝ) ω = k} ≠ ⊤ := measure_ne_top μ _
  have hm2 : μ {ω | X 0 ω = j} ≠ ⊤ := measure_ne_top μ _; have hm3 : P h j {k} ≠ ⊤ := kernel_singleton_ne_top P h j k
  rw [← ENNReal.toReal_eq_toReal_iff' hm1 (ENNReal.mul_ne_top hm2 hm3), hfdd, ENNReal.toReal_mul]
private lemma cut_flux_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} [Nonempty S] (r : BDRateCtx Ω μ S) (n : ℕ) (hn : n ∈ S)
    (hn1 : n + 1 ∈ S) : (μ {ω | r.bd.X 0 ω = ⟨n + 1, hn1⟩}).toReal * r.q ⟨n + 1, hn1⟩ ⟨n, hn⟩ ≤
      (μ {ω | r.bd.X 0 ω = ⟨n, hn⟩}).toReal * r.q ⟨n, hn⟩ ⟨n + 1, hn1⟩ := by
  classical
  obtain ⟨bd, q, hrate, hbd⟩ := r
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := bd; let _inst := hmk; dsimp only at *
  let r' : BDRateCtx Ω μ S := ⟨⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩, q, hrate, hbd⟩
  let Cn : Finset S := finBox S n; have hCn_iff : ∀ j : S, j ∈ Cn ↔ j.1 ≤ n := fun j => mem_finBox j
  have hn_mem : ⟨n, hn⟩ ∈ Cn := (hCn_iff ⟨n, hn⟩).mpr le_rfl
  have hn1_not : ⟨n + 1, hn1⟩ ∉ Cn := (hCn_iff ⟨n + 1, hn1⟩).not.mpr (by dsimp; omega)
  have hdiag : ∀ j : S, Tendsto (fun h : ℝ => (1 - (P h.toNNReal j {j}).toReal) / h)
      (𝓝[>] 0) (𝓝 (∑ k ∈ bdNeighbors S j, q j k)) := fun j => (exit_rate_eq_neighbor_sum r' j).2
  have hineq_h : ∀ h : ℝ, 0 < h → (μ {ω | X 0 ω = ⟨n + 1, hn1⟩}).toReal *
          (∑ k ∈ Cn, (P h.toNNReal ⟨n + 1, hn1⟩ {k}).toReal / h) ≤
        ∑ j ∈ Cn, (μ {ω | X 0 ω = j}).toReal * ((1 - (P h.toNNReal j {j}).toReal) / h -
            ∑ k ∈ Cn.erase j, (P h.toNNReal j {k}).toReal / h) := by
    intro h hh; let h_nn : ℝ≥0 := h.toNNReal; have hsum_bal : ∑ k ∈ Cn, μ {ω | X 0 ω = k} =
        ∑' j : S, μ {ω | X 0 ω = j} * ∑ k ∈ Cn, P h_nn j {k} := by
      calc ∑ k ∈ Cn, μ {ω | X 0 ω = k}
          = ∑ k ∈ Cn, ∑' j : S, μ {ω | X 0 ω = j} * P h_nn j {k} :=
            Finset.sum_congr rfl fun k _ => stationary_kernel_balance_ennreal r'.bd h_nn k
        _ = ∑' j : S, ∑ k ∈ Cn, μ {ω | X 0 ω = j} * P h_nn j {k} :=
            (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
        _ = ∑' j : S, μ {ω | X 0 ω = j} * ∑ k ∈ Cn, P h_nn j {k} := tsum_congr fun j => (Finset.mul_sum _ _ _).symm
    have hsplit := ENNReal.sum_add_tsum_compl Cn fun j : S => μ {ω | X 0 ω = j} * ∑ k ∈ Cn, P h_nn j {k}
    rw [← hsplit] at hsum_bal; have hsingle : μ {ω | X 0 ω = ⟨n + 1, hn1⟩} * ∑ k ∈ Cn, P h_nn ⟨n + 1, hn1⟩ {k} ≤
        ∑' j : ↑(Cn : Set S)ᶜ, μ {ω | X 0 ω = j.1} * ∑ k ∈ Cn, P h_nn j.1 {k} := by
      let idx : ↑(Cn : Set S)ᶜ := ⟨⟨n + 1, hn1⟩, hn1_not⟩
      exact ENNReal.le_tsum (f := fun j : ↑(Cn : Set S)ᶜ => μ {ω | X 0 ω = j.1} * ∑ k ∈ Cn, P h_nn j.1 {k}) idx
    have hP_le1 : ∀ j : S, ∑ k ∈ Cn, P h_nn j {k} ≤ 1 := fun j => kernel_sum_finset_le_one P Cn h_nn j
    have hfin_bal : ∀ j : S, μ {ω | X 0 ω = j} * ∑ k ∈ Cn, P h_nn j {k} ≠ ⊤ := fun j =>
      ENNReal.mul_ne_top (measure_ne_top μ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hP_le1 j))
    have htail_lt : (∑' j : ↑(Cn : Set S)ᶜ, μ {ω | X 0 ω = j.1} * ∑ k ∈ Cn, P h_nn j.1 {k}) ≠ ⊤ := by
      have hle_sum : ∑' j : ↑(Cn : Set S)ᶜ, μ {ω | X 0 ω = j.1} * ∑ k ∈ Cn, P h_nn j.1 {k} ≤
          ∑ k ∈ Cn, μ {ω | X 0 ω = k} := by
        rw [hsum_bal]; exact le_add_self
      exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun k _ => measure_lt_top μ _).ne hle_sum
    have hreal_bal := congrArg ENNReal.toReal hsum_bal
    rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun j _ => (hfin_bal j).lt_top).ne htail_lt,
      ENNReal.toReal_sum (fun k _ => measure_ne_top μ _),
      ENNReal.toReal_sum (fun j _ => hfin_bal j)] at hreal_bal
    have hreal_single := ENNReal.toReal_mono htail_lt hsingle
    have hdiff_eq : (∑' j : ↑(Cn : Set S)ᶜ, μ {ω | X 0 ω = j.1} * ∑ k ∈ Cn, P h_nn j.1 {k}).toReal =
        ∑ j ∈ Cn, (μ {ω | X 0 ω = j}).toReal * (1 - ∑ k ∈ Cn, (P h_nn j {k}).toReal) := by
      have h_eq1 : (∑' j : ↑(Cn : Set S)ᶜ, μ {ω | X 0 ω = j.1} * ∑ k ∈ Cn, P h_nn j.1 {k}).toReal =
          ∑ k ∈ Cn, (μ {ω | X 0 ω = k}).toReal -
            ∑ j ∈ Cn, (μ {ω | X 0 ω = j} * ∑ k ∈ Cn, P h_nn j {k}).toReal := by linarith
      rw [h_eq1, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun k _ => kernel_singleton_ne_top P h_nn j k)]; ring
    have hLHS_eq : (μ {ω | X 0 ω = ⟨n + 1, hn1⟩} * ∑ k ∈ Cn, P h_nn ⟨n + 1, hn1⟩ {k}).toReal =
        (μ {ω | X 0 ω = ⟨n + 1, hn1⟩}).toReal * ∑ k ∈ Cn, (P h_nn ⟨n + 1, hn1⟩ {k}).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun k _ => kernel_singleton_ne_top P h_nn ⟨n + 1, hn1⟩ k)]
    rw [hLHS_eq, hdiff_eq] at hreal_single; have hdiv := div_le_div_of_nonneg_right hreal_single hh.le
    have hL_div : ((μ {ω | X 0 ω = ⟨n + 1, hn1⟩}).toReal * ∑ k ∈ Cn, (P h_nn ⟨n + 1, hn1⟩ {k}).toReal) / h =
        (μ {ω | X 0 ω = ⟨n + 1, hn1⟩}).toReal * ∑ k ∈ Cn, (P h_nn ⟨n + 1, hn1⟩ {k}).toReal / h := by
      rw [← Finset.sum_div]; ring
    have hR_div : (∑ j ∈ Cn, (μ {ω | X 0 ω = j}).toReal * (1 - ∑ k ∈ Cn, (P h_nn j {k}).toReal)) / h =
        ∑ j ∈ Cn, (μ {ω | X 0 ω = j}).toReal *
          ((1 - (P h_nn j {j}).toReal) / h - ∑ k ∈ Cn.erase j, (P h_nn j {k}).toReal / h) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.add_sum_erase Cn (fun k => (P h_nn j {k}).toReal) hj, ← Finset.sum_div]; ring
    simpa [h_nn, hL_div, hR_div] using hdiv
  have hlim_L : Tendsto (fun h : ℝ => (μ {ω | X 0 ω = ⟨n + 1, hn1⟩}).toReal *
      ∑ k ∈ Cn, (P h.toNNReal ⟨n + 1, hn1⟩ {k}).toReal / h)
      (𝓝[>] 0) (𝓝 ((μ {ω | X 0 ω = ⟨n + 1, hn1⟩}).toReal * q ⟨n + 1, hn1⟩ ⟨n, hn⟩)) := by
    have hsum_q : ∑ k ∈ Cn, q ⟨n + 1, hn1⟩ k = q ⟨n + 1, hn1⟩ ⟨n, hn⟩ := by
      rw [← Finset.add_sum_erase Cn (fun k => q ⟨n + 1, hn1⟩ k) hn_mem]
      have hzero : ∀ k ∈ Cn.erase ⟨n, hn⟩, q ⟨n + 1, hn1⟩ k = 0 := by
        intro k hk; have hkne : k ≠ ⟨n, hn⟩ := (Finset.mem_erase.mp hk).1
        have hkm : k.1 ≤ n := (hCn_iff k).mp (Finset.mem_erase.mp hk).2
        have hne_val : k.1 ≠ n := fun heq => hkne (Subtype.ext heq)
        have hne1 : k ≠ ⟨n + 1, hn1⟩ := fun heq => absurd (congrArg Subtype.val heq) (by dsimp; omega)
        exact hbd ⟨n + 1, hn1⟩ k hne1.symm (by dsimp; omega) (by dsimp; omega)
      simp [Finset.sum_eq_zero hzero]
    rw [← hsum_q]; refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k hk => ?_)
    have hkne : ⟨n + 1, hn1⟩ ≠ k := fun heq => absurd (heq ▸ hk) hn1_not; exact hrate ⟨n + 1, hn1⟩ k hkne
  have hlim_R : Tendsto (fun h : ℝ => ∑ j ∈ Cn, (μ {ω | X 0 ω = j}).toReal *
      ((1 - (P h.toNNReal j {j}).toReal) / h - ∑ k ∈ Cn.erase j, (P h.toNNReal j {k}).toReal / h))
      (𝓝[>] 0) (𝓝 ((μ {ω | X 0 ω = ⟨n, hn⟩}).toReal * q ⟨n, hn⟩ ⟨n + 1, hn1⟩)) := by
    have hsum_lim : ∑ j ∈ Cn, (μ {ω | X 0 ω = j}).toReal *
        ((∑ k ∈ bdNeighbors S j, q j k) - ∑ k ∈ Cn.erase j, q j k) =
        (μ {ω | X 0 ω = ⟨n, hn⟩}).toReal * q ⟨n, hn⟩ ⟨n + 1, hn1⟩ := by
      rw [← Finset.add_sum_erase Cn (fun j => (μ {ω | X 0 ω = j}).toReal *
        ((∑ k ∈ bdNeighbors S j, q j k) - ∑ k ∈ Cn.erase j, q j k)) hn_mem]
      have hother : ∀ j ∈ Cn.erase ⟨n, hn⟩, (μ {ω | X 0 ω = j}).toReal *
          ((∑ k ∈ bdNeighbors S j, q j k) - ∑ k ∈ Cn.erase j, q j k) = 0 := by
        intro j hj; have hjne : j ≠ ⟨n, hn⟩ := (Finset.mem_erase.mp hj).1
        have hjm : j.1 ≤ n := (hCn_iff j).mp (Finset.mem_erase.mp hj).2
        have hj_lt : j.1 < n := lt_of_le_of_ne hjm fun heq => hjne (Subtype.ext heq)
        have hsub1 : bdNeighbors S j ⊆ Cn.erase j := by
          intro k hk; have hk_iff := (mem_bdNeighbors_iff j k).mp hk
          refine Finset.mem_erase.mpr ⟨hk_iff.1, (hCn_iff k).mpr ?_⟩; rcases hk_iff.2 with h | h <;> omega
        have hzero : ∀ k ∈ (Cn.erase j) \ bdNeighbors S j, q j k = 0 := by
          intro k hk; rw [Finset.mem_sdiff] at hk; have hkne : k ≠ j := (Finset.mem_erase.mp hk.1).1
          have hnb := (mem_bdNeighbors_iff j k).not.mp hk.2
          push Not at hnb
          exact hbd j k hkne.symm (hnb hkne).1 (hnb hkne).2
        have hsum_eq : ∑ k ∈ bdNeighbors S j, q j k = ∑ k ∈ Cn.erase j, q j k := by
          rw [← Finset.sum_sdiff hsub1, Finset.sum_eq_zero hzero, zero_add]
        simp [hsum_eq]
      have hn_term : (∑ k ∈ bdNeighbors S ⟨n, hn⟩, q ⟨n, hn⟩ k) -
          ∑ k ∈ Cn.erase ⟨n, hn⟩, q ⟨n, hn⟩ k = q ⟨n, hn⟩ ⟨n + 1, hn1⟩ := by
        have hnb1 : ⟨n + 1, hn1⟩ ∈ bdNeighbors S ⟨n, hn⟩ := (mem_bdNeighbors_iff ⟨n, hn⟩ ⟨n + 1, hn1⟩).mpr
            ⟨fun h => absurd (congrArg Subtype.val h) (by dsimp; omega), Or.inl rfl⟩
        have hsub2 : (bdNeighbors S ⟨n, hn⟩).erase ⟨n + 1, hn1⟩ ⊆ Cn.erase ⟨n, hn⟩ := by
          intro k hk; have hkne1 := (Finset.mem_erase.mp hk).1
          have hk_iff := (mem_bdNeighbors_iff ⟨n, hn⟩ k).mp (Finset.mem_erase.mp hk).2
          refine Finset.mem_erase.mpr ⟨hk_iff.1, (hCn_iff k).mpr ?_⟩; rcases hk_iff.2 with h | h
          · exact absurd (Subtype.ext h.symm) hkne1
          · dsimp at h; omega
        have hzero2 : ∀ k ∈ (Cn.erase ⟨n, hn⟩) \ ((bdNeighbors S ⟨n, hn⟩).erase ⟨n + 1, hn1⟩),
            q ⟨n, hn⟩ k = 0 := by
          intro k hk; rw [Finset.mem_sdiff] at hk; have hkne : k ≠ ⟨n, hn⟩ := (Finset.mem_erase.mp hk.1).1
          have hkm : k.1 ≤ n := (hCn_iff k).mp (Finset.mem_erase.mp hk.1).2
          have hnot_mem : k ∉ (bdNeighbors S ⟨n, hn⟩).erase ⟨n + 1, hn1⟩ := hk.2
          have hkne1 : k ≠ ⟨n + 1, hn1⟩ := fun h => by simp [h] at hkm
          have hnot_nb : k ∉ bdNeighbors S ⟨n, hn⟩ := fun h => hnot_mem (Finset.mem_erase.mpr ⟨hkne1, h⟩)
          have hnb := (mem_bdNeighbors_iff ⟨n, hn⟩ k).not.mp hnot_nb
          push Not at hnb
          exact hbd ⟨n, hn⟩ k hkne.symm (hnb hkne).1 (hnb hkne).2
        rw [← Finset.add_sum_erase (bdNeighbors S ⟨n, hn⟩) (fun k => q ⟨n, hn⟩ k) hnb1]
        have hrem : ∑ k ∈ Cn.erase ⟨n, hn⟩, q ⟨n, hn⟩ k =
            ∑ k ∈ (bdNeighbors S ⟨n, hn⟩).erase ⟨n + 1, hn1⟩, q ⟨n, hn⟩ k := by
          rw [← Finset.sum_sdiff hsub2, Finset.sum_eq_zero hzero2, zero_add]
        rw [hrem]; ring
      rw [Finset.sum_eq_zero hother, add_zero, hn_term]
    rw [← hsum_lim]; refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ (Tendsto.sub (hdiag j) ?_)
    refine tendsto_finsetSum _ fun k hk => ?_; exact hrate j k (Finset.mem_erase.mp hk).1.symm
  exact le_of_tendsto_of_tendsto hlim_L hlim_R
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh => hineq_h h (Set.mem_Ioi.mp hh)))
private noncomputable def revProcess {Ω : Type*} {S : Set ℕ} (s₀ : S) (X : ℝ → Ω → S) (t : ℝ) (ω : Ω) : S :=
  eventualVal s₀ (fun n : ℕ => X (-t - 1 / ((n : ℝ) + 1)) ω)
private lemma stronglyMeasurable_revProcess {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (s₀ : S) (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (t : ℝ) :
    StronglyMeasurable (revProcess s₀ X t) :=
  (measurable_eventualVal s₀ (fun n => X (-t - 1 / ((n : ℝ) + 1)))
    (fun _ => (hmeas _).measurable)).stronglyMeasurable
private lemma revProcess_eq_of_const_left {Ω : Type*} {S : Set ℕ} (s₀ : S) (X : ℝ → Ω → S)
    {ω : Ω} {a b : ℝ} (hab : a < b) (y : S) (hconst : ∀ u ∈ Set.Ioo a b, X u ω = y) :
    revProcess s₀ X (-b) ω = y := by
  refine eventualVal_eq_of_stabTo s₀ ?_; obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  refine ⟨N, fun n hn => hconst _ ⟨?_, ?_⟩⟩
  · have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith [hN, neg_neg b]
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [neg_neg b]
private lemma revProcess_local_const_left {Ω : Type*} {S : Set ℕ} (s₀ : S) (X : ℝ → Ω → S)
    {ω : Ω} (hnonexpl : ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite) (t : ℝ) :
    ∃ u₀ < -t, ∃ y : S, (∀ w ∈ Set.Ioo u₀ (-t), X w ω = y) ∧ revProcess s₀ X t ω = y := by
  classical
  have hfin := hnonexpl (-t - 1) (-t); let D : Finset ℝ := hfin.toFinset.filter (· < -t)
  let u₀ : ℝ := if hD : D.Nonempty then max (-t - 1) (D.max' hD) else -t - 1; have hu₀_lt : u₀ < -t := by
    dsimp [u₀]; split_ifs with hD
    · exact max_lt (by linarith) (Finset.mem_filter.mp (D.max'_mem hD)).2
    · linarith
  have hcont : ∀ w ∈ Set.Ioo u₀ (-t), ContinuousAt (fun z => X z ω) w := by
    intro w hw; by_contra hnd; have hw_ge : -t - 1 ≤ w := by
      dsimp [u₀] at hw; split_ifs at hw
      · exact le_trans (le_max_left _ _) hw.1.le
      · exact hw.1.le
    have hwD : w ∈ D := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨⟨hw_ge, hw.2.le⟩, hnd⟩, hw.2⟩
    have hmax : w ≤ u₀ := by
      dsimp [u₀]; have hD : D.Nonempty := ⟨w, hwD⟩; simp only [hD, ↓reduceDIte]
      exact le_trans (D.le_max' w hwD) (le_max_right _ _)
    linarith [hw.1]
  let y : S := X ((u₀ + (-t)) / 2) ω; have hy : ∀ w ∈ Set.Ioo u₀ (-t), X w ω = y := fun w hw =>
    continuous_const_on_Ioo hu₀_lt hcont w ((u₀ + (-t)) / 2) hw ⟨by linarith, by linarith⟩
  have hYt : revProcess s₀ X t ω = y := by simpa using revProcess_eq_of_const_left s₀ X hu₀_lt y hy
  exact ⟨u₀, hu₀_lt, y, hy, hYt⟩
private lemma revProcess_holding_pointwise {Ω : Type*} {S : Set ℕ} (s₀ : S) (X : ℝ → Ω → S)
    {ω : Ω} (hnonexpl : ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), revProcess s₀ X u ω = revProcess s₀ X t ω := by
  obtain ⟨u₀, hu₀_lt, y, hy, hYt⟩ := revProcess_local_const_left s₀ X hnonexpl t
  refine ⟨-t - u₀, sub_pos.mpr hu₀_lt, fun s hs => ?_⟩; have hu₀_s : u₀ < -s := by linarith [hs.2]
  have hs_le : -s ≤ -t := (by linarith [hs.1]); have hYs : revProcess s₀ X s ω = y := by
    have h1 := revProcess_eq_of_const_left s₀ X hu₀_s y fun w hw => hy w ⟨hw.1, lt_of_lt_of_le hw.2 hs_le⟩
    simpa using h1
  exact hYs.trans hYt.symm
private lemma revProcess_nonexplosive_pointwise {Ω : Type*} {S : Set ℕ} (s₀ : S) (X : ℝ → Ω → S)
    {ω : Ω} (hnonexpl : ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite) (a b : ℝ) :
    {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => revProcess s₀ X u ω) t}.Finite := by
  have hsub : {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => revProcess s₀ X u ω) t} ⊆
      Neg.neg ⁻¹' {u : ℝ | u ∈ Set.Icc (-b) (-a) ∧ ¬ ContinuousAt (fun w => X w ω) u} := by
    intro t ⟨ht_icc, ht_nd⟩; refine ⟨⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩, fun hc => ht_nd ?_⟩
    have hnhds : ∀ᶠ w in 𝓝 (-t), X w ω = X (-t) ω := hc.preimage_mem_nhds (isOpen_discrete {X (-t) ω} |>.mem_nhds rfl)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds; refine (continuousAt_const (y := X (-t) ω)).congr ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)) ?_; intro s hs
    have ha_b : -t - δ < -s := (by linarith [hs.2]); have hconst : ∀ w ∈ Set.Ioo (-t - δ) (-s), X w ω = X (-t) ω := by
      intro w hw; refine hδ ?_; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hw.1], by linarith [hw.2, hs.1]⟩
    have h1 := revProcess_eq_of_const_left s₀ X ha_b (X (-t) ω) hconst; simp only [neg_neg] at h1; exact h1.symm
  exact (hnonexpl (-b) (-a)).preimage (neg_injective.injOn) |>.subset hsub
private lemma revProcess_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (s₀ : S) (t : ℝ) :
    revProcess s₀ c.X t =ᵐ[μ] fun ω => c.X (-t) ω := by
  classical
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := c; let _inst := hmk; dsimp only at *
  let bd : BDCtx Ω μ S := ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩
  have hmeasY := stronglyMeasurable_revProcess s₀ X hmeas t
  have hnull_j : ∀ j : S, μ ({ω | X (-t) ω = j} \ {ω | revProcess s₀ X t ω = j}) = 0 := by
    intro j; have hf_ae : ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ => if X (-t - 1 / ((n : ℝ) + 1)) ω = j ∧ X (-t) ω = j then (1 : ℝ) else 0)
          atTop (𝓝 (if revProcess s₀ X t ω = j ∧ X (-t) ω = j then (1 : ℝ) else 0)) := by
      filter_upwards [hnonexpl] with ω hω
      obtain ⟨u₀, hu₀_lt, y, hconst, hY_eq⟩ := revProcess_local_const_left s₀ X hω t
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hu₀_lt)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      rw [hconst _ ⟨by linarith, sub_lt_self _ (by positivity)⟩, hY_eq]
    have hf_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω => if X (-t - 1 / ((n : ℝ) + 1)) ω = j ∧ X (-t) ω = j then (1 : ℝ) else 0) μ :=
      fun n => (StronglyMeasurable.ite
        (((hmeas _).measurable (measurableSet_singleton j)).inter
          ((hmeas _).measurable (measurableSet_singleton j)))
        stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable
    have hint := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hf_meas
      (integrable_const 1) (fun _ => ae_of_all μ fun _ => by split_ifs <;> norm_num) hf_ae
    have hlim_diag := (kernel_diag_tendsto_one bd j).comp
      (show Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) from
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity)⟩)
    have hlhs : ∀ n : ℕ, (∫ ω, (if X (-t - 1 / ((n : ℝ) + 1)) ω = j ∧ X (-t) ω = j then (1 : ℝ) else 0) ∂μ) =
        (μ {ω | X 0 ω = j}).toReal * (P (1 / ((n : ℝ) + 1)).toNNReal j {j}).toReal := by
      intro n; have hm : MeasurableSet {ω | X (-t - 1 / ((n : ℝ) + 1)) ω = j ∧ X (-t) ω = j} :=
        ((hmeas _).measurable (measurableSet_singleton j)).inter ((hmeas _).measurable (measurableSet_singleton j))
      rw [integral_ite_one_eq μ hm]; have hBm : MeasurableSet ({v : Fin 2 → S | v 0 = j ∧ v 1 = j}) := by
        have : {v : Fin 2 → S | v 0 = j ∧ v 1 = j} =
            ((fun v : Fin 2 → S => v 0) ⁻¹' {j}) ∩ ((fun v : Fin 2 → S => v 1) ⁻¹' {j}) := by
          ext v; simp [Set.mem_ofPred_eq]
        rw [this]; exact (measurable_pi_apply 0 (measurableSet_singleton j)).inter
          (measurable_pi_apply 1 (measurableSet_singleton j))
      have hpair := stationary_pair_prob_eq μ X hstat 0 (1 / ((n : ℝ) + 1)) (-t - 1 / ((n : ℝ) + 1))
        {v | v 0 = j ∧ v 1 = j} hBm
      have hL : {ω | (fun i : Fin 2 => X (![0 + (-t - 1 / ((n : ℝ) + 1)),
          1 / ((n : ℝ) + 1) + (-t - 1 / ((n : ℝ) + 1))] i) ω) ∈ {v | v 0 = j ∧ v 1 = j}} =
          {ω | X (-t - 1 / ((n : ℝ) + 1)) ω = j ∧ X (-t) ω = j} := by
        ext ω; simp [Set.mem_ofPred_eq]
      have hR : {ω | (fun i : Fin 2 => X (![(0 : ℝ), 1 / ((n : ℝ) + 1)] i) ω) ∈ {v | v 0 = j ∧ v 1 = j}} =
          {ω | X 0 ω = j ∧ X (1 / ((n : ℝ) + 1)) ω = j} := by
        ext ω; simp [Set.mem_ofPred_eq]
      rw [hL, hR] at hpair; rw [hpair]
      have hfdd := fdd_pair_prob bd.toMk (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) j j
      rwa [sub_zero] at hfdd
    have hrhs_int : (∫ ω, (if revProcess s₀ X t ω = j ∧ X (-t) ω = j then (1 : ℝ) else 0) ∂μ) =
        (μ {ω | revProcess s₀ X t ω = j ∧ X (-t) ω = j}).toReal := by
      have hm : MeasurableSet {ω | revProcess s₀ X t ω = j ∧ X (-t) ω = j} :=
        (hmeasY.measurable (measurableSet_singleton j)).inter ((hmeas _).measurable (measurableSet_singleton j))
      rw [integral_ite_one_eq μ hm]
    simp_rw [hlhs] at hint; have hlim_P := hlim_diag.const_mul (μ {ω | X 0 ω = j}).toReal; rw [mul_one] at hlim_P
    have hμ_eq_real : (μ {ω | revProcess s₀ X t ω = j ∧ X (-t) ω = j}).toReal =
        (μ {ω | X 0 ω = j}).toReal := by
      rw [← hrhs_int]; exact tendsto_nhds_unique hint hlim_P
    have hsub : {ω | revProcess s₀ X t ω = j ∧ X (-t) ω = j} ⊆ {ω | X (-t) ω = j} := fun _ h => h.2
    have hμ_eq : μ {ω | revProcess s₀ X t ω = j ∧ X (-t) ω = j} = μ {ω | X (-t) ω = j} := by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _), hμ_eq_real]
      have hst := congrArg ENNReal.toReal (stationary_single_prob_eq μ X hmeas hstat (-t) j); exact hst.symm
    have hsdiff_sub : ({ω | X (-t) ω = j} \ {ω | revProcess s₀ X t ω = j}) =
        {ω | X (-t) ω = j} \ {ω | revProcess s₀ X t ω = j ∧ X (-t) ω = j} := by
      ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
    rw [hsdiff_sub, measure_sdiff hsub
      (((hmeasY.measurable (measurableSet_singleton j)).inter
        ((hmeas _).measurable (measurableSet_singleton j))).nullMeasurableSet)
      (measure_ne_top μ _), hμ_eq, tsub_self]
  have hUnion : {ω | revProcess s₀ X t ω ≠ X (-t) ω} =
      ⋃ j : S, ({ω | X (-t) ω = j} \ {ω | revProcess s₀ X t ω = j}) := by
    ext ω; simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_iUnion, Set.mem_sdiff]
    exact ⟨fun hne => ⟨X (-t) ω, rfl, fun heq => hne heq⟩, fun ⟨j, hj, hne⟩ heq => hne (heq.trans hj)⟩
  rw [Filter.EventuallyEq, ae_iff]
  change μ {ω | revProcess s₀ X t ω ≠ X (-t) ω} = 0; rw [hUnion]; exact measure_iUnion_null hnull_j
private lemma revProcess_stationary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (s₀ : S) :
    ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ), IdentDistrib (fun ω i => revProcess s₀ c.X (times i) ω)
        (fun ω i => revProcess s₀ c.X (times i + h) ω) μ μ := by
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := c; let _inst := hmk; dsimp only at *
  let bd : BDCtx Ω μ S := ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩; intro n times h
  have h1 : (fun ω (i : Fin n) => revProcess s₀ X (times i) ω) =ᵐ[μ] fun ω i => X (-times i) ω := by
    have hae : ∀ i : Fin n, ∀ᵐ ω ∂μ, revProcess s₀ X (times i) ω = X (-times i) ω :=
      fun i => revProcess_ae_eq bd s₀ (times i)
    filter_upwards [ae_all_iff.mpr hae] with ω hω; funext i; exact hω i
  have h2 : (fun ω (i : Fin n) => revProcess s₀ X (times i + h) ω) =ᵐ[μ] fun ω i => X (-times i - h) ω := by
    have hae : ∀ i : Fin n, ∀ᵐ ω ∂μ, revProcess s₀ X (times i + h) ω = X (-times i - h) ω :=
      fun i => (revProcess_ae_eq bd s₀ (times i + h)).mono fun ω hω => by
        rw [hω, show -(times i + h) = -times i - h by ring]
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    funext i; exact hω i
  have hm1 : AEMeasurable (fun ω (i : Fin n) => revProcess s₀ X (times i) ω) μ := (measurable_pi_iff.mpr fun i =>
      (stronglyMeasurable_revProcess s₀ X hmeas (times i)).measurable).aemeasurable
  have hm2 : AEMeasurable (fun ω (i : Fin n) => revProcess s₀ X (times i + h) ω) μ :=
    (measurable_pi_iff.mpr fun i => (stronglyMeasurable_revProcess s₀ X hmeas (times i + h)).measurable).aemeasurable
  have hId_X := hstat n (fun i => -times i - h) h
  have heq_X : (fun ω (i : Fin n) => X (-times i - h + h) ω) = fun ω i => X (-times i) ω := by ext ω i; simp
  rw [heq_X] at hId_X; exact ⟨hm1, hm2, by rw [Measure.map_congr h1, Measure.map_congr h2]; exact hId_X.map_eq.symm⟩
private noncomputable def revKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (P : ℝ≥0 → Kernel S S) (h : ℝ≥0) : Kernel S S where
  toFun j := Measure.sum fun k : S =>
    ENNReal.ofReal (((μ {ω | X 0 ω = k}).toReal / (μ {ω | X 0 ω = j}).toReal) * (P h k {j}).toReal) • Measure.dirac k
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ B _ => ?_
    rw [← Set.biUnion_of_singleton ((fun j : S => (Measure.sum fun k : S =>
      ENNReal.ofReal (((μ {ω | X 0 ω = k}).toReal / (μ {ω | X 0 ω = j}).toReal) *
        (P h k {j}).toReal) • Measure.dirac k) s) ⁻¹' B)]
    exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => measurableSet_singleton j
private lemma revKernel_singleton {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (P : ℝ≥0 → Kernel S S) (h : ℝ≥0) (j k : S) :
    (revKernel μ X P h j {k}).toReal =
      max (((μ {ω | X 0 ω = k}).toReal / (μ {ω | X 0 ω = j}).toReal) * (P h k {j}).toReal) 0 := by
  classical
  dsimp [revKernel]; rw [Measure.sum_apply _ (measurableSet_singleton k)]
  have hterm : ∀ l : S, (ENNReal.ofReal (((μ {ω | X 0 ω = l}).toReal / (μ {ω | X 0 ω = j}).toReal) *
        (P h l {j}).toReal) • Measure.dirac l) {k} =
      if l = k then ENNReal.ofReal (((μ {ω | X 0 ω = k}).toReal /
        (μ {ω | X 0 ω = j}).toReal) * (P h k {j}).toReal) else 0 := by
    intro l; rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply l {k}]; by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  simp only [hterm, tsum_ite_eq, ENNReal.toReal_ofReal']
private lemma revKernel_singleton_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (P : ℝ≥0 → Kernel S S) (h : ℝ≥0) (j k : S) :
    (revKernel μ X P h j {k}).toReal =
      ((μ {ω | X 0 ω = k}).toReal / (μ {ω | X 0 ω = j}).toReal) * (P h k {j}).toReal := by
  rw [revKernel_singleton]
  exact max_eq_left (mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
private lemma isMarkovKernel_revKernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (h : ℝ≥0) :
    IsMarkovKernel (revKernel μ c.X c.P h) := by
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := c; let _inst := hmk; dsimp only at *
  let bd : BDCtx Ω μ S := ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩; refine ⟨fun j => ⟨?_⟩⟩
  dsimp [revKernel]; rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : S, (ENNReal.ofReal (((μ {ω | X 0 ω = k}).toReal / (μ {ω | X 0 ω = j}).toReal) *
        (P h k {j}).toReal) • Measure.dirac k) Set.univ =
      ENNReal.ofReal (((μ {ω | X 0 ω = k}).toReal * (P h k {j}).toReal) / (μ {ω | X 0 ω = j}).toReal) := by
    intro k; rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; congr 1; ring
  simp_rw [hterm]; have hne : (μ {ω | X 0 ω = j}).toReal ≠ 0 := (hpos j).ne'
  have hnn : ∀ k : S, 0 ≤ (μ {ω | X 0 ω = k}).toReal * (P h k {j}).toReal /
      (μ {ω | X 0 ω = j}).toReal := fun k => by positivity
  have hbal_enn := stationary_kernel_balance_ennreal bd h j
  have hle : ∀ k : S, ENNReal.ofReal ((μ {ω | X 0 ω = k}).toReal * (P h k {j}).toReal /
      (μ {ω | X 0 ω = j}).toReal) =
      (μ {ω | X 0 ω = j})⁻¹ * (μ {ω | X 0 ω = k} * P h k {j}) := by
    intro k; have hm1 : μ {ω | X 0 ω = k} ≠ ⊤ := measure_ne_top μ _
    have hm2 : P h k {j} ≠ ⊤ := kernel_singleton_ne_top P h k j
    have hj0 : μ {ω | X 0 ω = j} ≠ 0 := fun h0 => by simp [h0] at hne
    rw [← ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hj0) (ENNReal.mul_ne_top hm1 hm2)),
      ENNReal.toReal_ofReal (hnn k), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul]
    ring
  have hj0 : μ {ω | X 0 ω = j} ≠ 0 := fun h0 => by simp [h0] at hne
  simp_rw [hle]; rw [ENNReal.tsum_mul_left, ← hbal_enn, ENNReal.inv_mul_cancel hj0 (measure_ne_top μ _)]
private lemma revKernel_markov {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (s₀ : S) :
    let Y := revProcess s₀ c.X; let hmeasY := stronglyMeasurable_revProcess s₀ c.X c.hmeas
    let Pstar := revKernel μ c.X c.P
    ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if Y (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural Y hmeasY t] =ᵐ[μ]
        fun ω => (Pstar h (Y t ω) {k}).toReal := by
  classical
  intro Y hmeasY Pstar t h k; obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := c; let _inst := hmk
  dsimp only [Y, hmeasY, Pstar] at *
  let bd : BDCtx Ω μ S := ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩
  let f : Ω → ℝ := fun ω => if Y (t + h) ω = k then 1 else 0; let g : Ω → ℝ := fun ω => (Pstar h (Y t ω) {k}).toReal
  have hm_le : Filtration.natural Y hmeasY t ≤ mΩ := (Filtration.natural Y hmeasY).le t
  have hf_int : Integrable f μ := Integrable.of_bound
      ((StronglyMeasurable.ite ((hmeasY (t + h)).measurable (measurableSet_singleton k))
        stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable)
      1 (ae_of_all μ fun _ => by dsimp [f]; split_ifs <;> norm_num)
  have hg_m : StronglyMeasurable[Filtration.natural Y hmeasY t] g := by
    have hYt_m : Measurable[Filtration.natural Y hmeasY t] (Y t) := by
      intro s hs; have hle : MeasurableSpace.comap (Y t) inferInstance ≤ Filtration.natural Y hmeasY t :=
        le_iSup₂ (f := fun j _ => MeasurableSpace.comap (Y j) inferInstance) t le_rfl
      exact hle _ ⟨s, hs, rfl⟩
    have hP_m : Measurable (fun j : S => (Pstar h j {k}).toReal) := by
      intro B _; rw [← Set.biUnion_of_singleton ((fun j : S => (Pstar h j {k}).toReal) ⁻¹' B)]
      exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => measurableSet_singleton j
    exact (hP_m.comp hYt_m).stronglyMeasurable
  have hg_bd : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => by
    have hmP := isMarkovKernel_revKernel bd h; have hle : Pstar h (Y t ω) {k} ≤ 1 := by
      have h1 : Pstar h (Y t ω) {k} ≤ Pstar h (Y t ω) Set.univ := measure_mono (Set.subset_univ _)
      rwa [(hmP.isProbabilityMeasure (Y t ω)).measure_univ] at h1
    have hr := ENNReal.toReal_mono ENNReal.one_ne_top hle
    simp only [ENNReal.toReal_one] at hr; rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hr
  have hg_int_all : Integrable g μ := Integrable.of_bound ((hg_m.mono hm_le).aestronglyMeasurable) 1 (ae_of_all μ hg_bd)
  let π_fam : ℝ → Set (Set Ω) := fun s => {A : Set Ω | MeasurableSet[MeasurableSpace.comap (Y s) inferInstance] A}
  let 𝒢 : Set (Set Ω) := ⋃ s ∈ Set.Iic t, π_fam s; let 𝒞 : Set (Set Ω) := generatePiSystem 𝒢
  have hpi : IsPiSystem 𝒞 := isPiSystem_generatePiSystem 𝒢
  have hgen : Filtration.natural Y hmeasY t = MeasurableSpace.generateFrom 𝒞 := by
    rw [generateFrom_generatePiSystem_eq]; apply le_antisymm
    · exact iSup₂_le fun s hs E hE => MeasurableSpace.measurableSet_generateFrom (Set.mem_biUnion hs hE)
    · exact MeasurableSpace.generateFrom_le fun E hE => by
        obtain ⟨s, hs, hEs⟩ := Set.mem_iUnion₂.mp hE
        exact le_iSup₂ (f := fun u _ => MeasurableSpace.comap (Y u) inferInstance) s hs E hEs
  have h_eq_cyl : ∀ (p' : Finset ℝ), t ∈ p' → (∀ s ∈ p', s ≤ t) → ∀ (y : p' → S),
        ∫ ω in {ω | ∀ s : p', Y s.1 ω = y s}, g ω ∂μ = ∫ ω in {ω | ∀ s : p', Y s.1 ω = y s}, f ω ∂μ := by
    intro p' htp' hp'_le y; let A : Set Ω := {ω | ∀ s : p', Y s.1 ω = y s}; have hAm : MeasurableSet A := by
      have hset : A = ⋂ s : p', {ω | Y s.1 ω = y s} := by ext ω; simp [A]
      rw [hset]; exact MeasurableSet.iInter fun s => (hmeasY s.1).measurable (measurableSet_singleton (y s))
    have hL_eq : ∫ ω in A, g ω ∂μ = (μ A).toReal * (Pstar h (y ⟨t, htp'⟩) {k}).toReal := by
      have heq_on : Set.EqOn g (fun _ => (Pstar h (y ⟨t, htp'⟩) {k}).toReal) A := by
        intro ω hω; dsimp [g]; rw [hω ⟨t, htp'⟩]
      rw [setIntegral_congr_fun hAm heq_on, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hR_eq : ∫ ω in A, f ω ∂μ = (μ (A ∩ {ω | Y (t + h) ω = k})).toReal := by
      have hmYt : MeasurableSet {ω | Y (t + h) ω = k} := (hmeasY (t + h)).measurable (measurableSet_singleton k)
      exact setIntegral_ite_one_eq μ hmYt
    rw [hL_eq, hR_eq]; by_cases hh0 : h = 0
    · subst hh0
      have hsub_eq : A ∩ {ω | Y (t + (0 : ℝ≥0)) ω = k} = if y ⟨t, htp'⟩ = k then A else ∅ := by
        ext ω; simp only [NNReal.coe_zero, add_zero]; split_ifs with hytk
        · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro hω; exact (hω ⟨t, htp'⟩).trans hytk
        · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hω hYk; exact hytk ((hω ⟨t, htp'⟩).symm.trans hYk)
      have hp0 : (Pstar 0 (y ⟨t, htp'⟩) {k}).toReal = if y ⟨t, htp'⟩ = k then 1 else 0 := by
        dsimp [Pstar]; rw [revKernel_singleton_nonneg, kernel_zero_eq bd k (y ⟨t, htp'⟩)]
        by_cases heq : k = y ⟨t, htp'⟩
        · subst heq; simp [(hpos _).ne']
        · simp [heq, Ne.symm heq]
      rw [hsub_eq, hp0]; split_ifs <;> simp
    · have hh_pos : 0 < h := pos_iff_ne_zero.mpr hh0
      let q : Finset ℝ := p'.image Neg.neg; have hqt : -t ∈ q := Finset.mem_image_of_mem _ htp'
      have hq_ne : q.Nonempty := ⟨-t, hqt⟩
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hq_ne).ne'
      have hm_eq' : q.card = m + 1 := hm_eq; let e : Fin (m + 1) ↪o ℝ := q.orderEmbOfFin hm_eq'
      have he0 : e 0 = -t := by
        apply le_antisymm
        · have hmem : -t ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin q hm_eq']; exact hqt
          obtain ⟨i, hi⟩ := hmem; rw [← hi]; exact e.monotone (Fin.zero_le i)
        · have he0_mem : e 0 ∈ q := Finset.orderEmbOfFin_mem q hm_eq' 0
          obtain ⟨s, hs_p, hs_eq⟩ := Finset.mem_image.mp he0_mem; linarith [hp'_le s hs_p]
      let u : Fin (m + 2) → ℝ := Fin.cons (-t - (h : ℝ)) e; have hu_mono : Monotone u := by
        intro a b hab; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · exact le_rfl
          · dsimp [u]
            calc -t - (h : ℝ) ≤ -t := by linarith [h.coe_nonneg]
              _ = e 0 := he0.symm
              _ ≤ e j := e.monotone (Fin.zero_le j)
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · exact absurd hab (by simp)
          · exact e.monotone (Fin.succ_le_succ_iff.mp hab)
      have he_mem : ∀ i : Fin (m + 1), -(e i) ∈ p' := by
        intro i; obtain ⟨s, hs_p, hs_eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem q hm_eq' i)
        rw [← hs_eq, neg_neg]; exact hs_p
      let z_tail : Fin (m + 1) → S := fun i => y ⟨-(e i), he_mem i⟩; let z : Fin (m + 2) → S := Fin.cons k z_tail
      have hz0 : z_tail 0 = y ⟨t, htp'⟩ := by dsimp [z_tail]; congr 1; exact Subtype.ext (by simp [he0])
      have hA_ae : A =ᵐ[μ] {ω | ∀ i : Fin (m + 1), X (e i) ω = z_tail i} := by
        have hae_s : ∀ s : p', ∀ᵐ ω ∂μ, Y s.1 ω = X (-s.1) ω := fun s => revProcess_ae_eq bd s₀ s.1
        filter_upwards [ae_all_iff.mpr hae_s] with ω hω; refine propext ?_; constructor
        · intro hA i
          have h1 := hA ⟨-(e i), he_mem i⟩; have h2 := hω ⟨-(e i), he_mem i⟩; simpa [z_tail] using h2.symm.trans h1
        · intro hX s
          have hs_q : -s.1 ∈ q := Finset.mem_image_of_mem _ s.2
          have hs_rg : -s.1 ∈ Set.range e := (Finset.range_orderEmbOfFin q hm_eq').symm ▸ hs_q
          obtain ⟨i, hi⟩ := hs_rg; have h1 := hX i; have h2 := hω s
          have hzi : z_tail i = y s := by dsimp [z_tail]; congr 1; exact Subtype.ext (by simp [hi])
          rw [hi] at h1; exact h2.trans (h1.trans hzi)
      have hAY_ae : (A ∩ {ω | Y (t + h) ω = k}) =ᵐ[μ] {ω | ∀ i : Fin (m + 2), X (u i) ω = z i} := by
        have hth := revProcess_ae_eq bd s₀ (t + h); filter_upwards [hA_ae, hth] with ω hAω hthω
        refine propext ?_; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
        · rintro ⟨hA_mem, hYk⟩ i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simp only [u, z, Fin.cons_zero]
            have hneg : -(t + (h : ℝ)) = -t - (h : ℝ) := by ring
            have hth'' : revProcess s₀ X (t + h) ω = X (-(t + h)) ω := hthω; rw [← hneg, ← hth'']; exact hYk
          · simp only [u, z, Fin.cons_succ]; exact hAω.mp hA_mem j
        · intro hX; refine ⟨hAω.mpr fun j => hX j.succ, ?_⟩
          have h0 := hX 0; simp only [u, z, Fin.cons_zero] at h0; dsimp [Y]
          rw [hthω, show -(t + (h : ℝ)) = -t - (h : ℝ) by ring]
          exact h0
      have hfdd_A := fdd_prod_formula bd.toMk m e (fun _ _ h => e.monotone h) z_tail Set.univ MeasurableSet.univ
      have hfdd_AY := fdd_prod_formula bd.toMk (m + 1) u hu_mono z Set.univ MeasurableSet.univ
      dsimp only [bd, BDCtx.toMk] at hfdd_A hfdd_AY
      simp only [Set.univ_inter] at hfdd_A hfdd_AY; rw [measure_congr hA_ae, hfdd_A, measure_congr hAY_ae, hfdd_AY]
      have hz_tail0 : z_tail 0 = y ⟨t, htp'⟩ := hz0
      have hprod_AY : (∏ i : Fin (m + 1), (P (u i.succ - u i.castSucc).toNNReal (z i.castSucc) {z i.succ}).toReal) =
          (P h (k) {y ⟨t, htp'⟩}).toReal * ∏ i : Fin m, (P (e i.succ - e i.castSucc).toNNReal (z_tail i.castSucc)
              {z_tail i.succ}).toReal := by
        rw [Fin.prod_univ_succ]; congr 1
        · have hdt : (u (Fin.succ 0) - u (Fin.castSucc 0)).toNNReal = h := by
            ext
            change (u 1 - u 0).toNNReal.1 = h.1; have h1 : u 1 = e 0 := rfl
            have h0' : u 0 = -t - (h : ℝ) := rfl; rw [h1, h0', he0]; simp
          rw [hdt]; change (P h (z 0) {z 1}).toReal = (P h k {y ⟨t, htp'⟩}).toReal; simp [z, hz_tail0]
      have hμ_kt : μ {ω | X (u 0) ω = z 0} = μ {ω | X 0 ω = k} := stationary_single_prob_eq μ X hmeas hstat (u 0) k
      have hμ_et : μ {ω | X (e 0) ω = z_tail 0} = μ {ω | X 0 ω = y ⟨t, htp'⟩} := by
        simpa [hz_tail0] using stationary_single_prob_eq μ X hmeas hstat (e 0) (y ⟨t, htp'⟩)
      rw [hprod_AY, hμ_kt, hμ_et]; dsimp [Pstar]; rw [revKernel_singleton_nonneg]
      have hne : (μ {ω | X 0 ω = y ⟨t, htp'⟩}).toReal ≠ 0 := (hpos _).ne'; field_simp [hne]
  have h_basic : ∀ E, E ∈ 𝒞 → ∫ ω in E, g ω ∂μ = ∫ ω in E, f ω ∂μ := by
    intro E hE; obtain ⟨p, fs, hp_sub, rfl, hfs⟩ := mem_generatePiSystem_iUnion_elim' (g := π_fam) (s := Set.Iic t)
        (fun s _ => @MeasurableSpace.isPiSystem_measurableSet Ω (MeasurableSpace.comap (Y s) inferInstance)) E hE
    have hB_ex : ∀ s : p, ∃ B : Set S, (Y s.1) ⁻¹' B = fs s.1 := fun s => by
      obtain ⟨B, _, hB⟩ := hfs s.1 s.2; exact ⟨B, hB⟩
    choose B hB_eq using hB_ex
    let p' : Finset ℝ := insert t p; have htp' : t ∈ p' := Finset.mem_insert_self t p
    have hp'_le : ∀ s ∈ p', s ≤ t := fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs_p
      · exact le_rfl
      · exact hp_sub hs_p
    let B' : p' → Set S := fun s => if hs : s.1 ∈ p then B ⟨s.1, hs⟩ else Set.univ
    let D : Set (p' → S) := {y : p' → S | ∀ s : p', y s ∈ B' s}
    let Ay : (p' → S) → Set Ω := fun y => {ω | ∀ s : p', Y s.1 ω = y s}
    have hE_eq : (⋂ s ∈ p, fs s) = ⋃ y : D, Ay y.1 := by
      ext ω; simp only [Set.mem_iInter, Set.mem_iUnion, Subtype.exists]; constructor
      · intro hω; refine ⟨fun s => Y s.1 ω, fun s => ?_, fun s => rfl⟩; dsimp [B']
        split_ifs with hsp
        · have := hω s.1 hsp; rw [← hB_eq ⟨s.1, hsp⟩] at this; exact this
        · trivial
      · rintro ⟨y, hyD, hωy⟩ s hsp; rw [← hB_eq ⟨s, hsp⟩]
        have hs_p' : s ∈ p' := Finset.mem_insert_of_mem hsp; have hy_mem := hyD ⟨s, hs_p'⟩
        dsimp [B'] at hy_mem; simp only [hsp, ↓reduceDIte] at hy_mem; simpa [hωy ⟨s, hs_p'⟩] using hy_mem
    have hAy_meas : ∀ d : D, MeasurableSet (Ay d.1) := fun d => by
      have : Ay d.1 = ⋂ s : p', {ω | Y s.1 ω = d.1 s} := by ext ω; simp [Ay]
      rw [this]; exact MeasurableSet.iInter fun s => (hmeasY s.1).measurable (measurableSet_singleton (d.1 s))
    have hAy_disj : Pairwise (fun d₁ d₂ : D => Disjoint (Ay d₁.1) (Ay d₂.1)) := by
      intro d₁ d₂ hd; rw [Set.disjoint_left]; intro ω h1 h2; apply hd; apply Subtype.ext
      funext s; exact (h1 s).symm.trans (h2 s)
    rw [hE_eq, MeasureTheory.integral_iUnion hAy_meas hAy_disj hg_int_all.integrableOn,
      MeasureTheory.integral_iUnion hAy_meas hAy_disj hf_int.integrableOn]
    exact tsum_congr fun d => h_eq_cyl p' htp' hp'_le d.1
  have h_univ : ∫ ω, g ω ∂μ = ∫ ω, f ω ∂μ := by
    have huniv_mem : Set.univ ∈ 𝒞 := subset_generatePiSystem_self _ (Set.mem_iUnion₂.mpr
        ⟨t, Set.mem_Iic.mpr le_rfl, @MeasurableSet.univ Ω (MeasurableSpace.comap (Y t) inferInstance)⟩)
    simpa [setIntegral_univ] using h_basic Set.univ huniv_mem
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_int
    (fun _ _ _ => hg_int_all.integrableOn) (fun s hs _ => ?_) hg_m.aestronglyMeasurable).symm
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ s hs
  · simp
  · intro E hE; exact h_basic E hE
  · intro E hEm ihE
    rw [MeasureTheory.setIntegral_compl (hm_le _ hEm) hg_int_all,
      MeasureTheory.setIntegral_compl (hm_le _ hEm) hf_int, h_univ, ihE]
  · intro fs hdisj hfm ihf
    have hfm0 : ∀ i, MeasurableSet (fs i) := fun i => hm_le _ (hfm i)
    rw [MeasureTheory.integral_iUnion hfm0 hdisj hg_int_all.integrableOn,
      MeasureTheory.integral_iUnion hfm0 hdisj hf_int.integrableOn]
    exact tsum_congr ihf
private lemma revKernel_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (P : ℝ≥0 → Kernel S S) (q : S → S → ℝ)
    (hrate : ∀ j k : S, j ≠ k → Tendsto (fun h : ℝ => (P h.toNNReal j {k}).toReal / h) (𝓝[>] 0) (𝓝 (q j k))) :
    ∀ j k : S, j ≠ k → Tendsto (fun h : ℝ => (revKernel μ X P h.toNNReal j {k}).toReal / h) (𝓝[>] 0)
        (𝓝 (((μ {ω | X 0 ω = k}).toReal / (μ {ω | X 0 ω = j}).toReal) * q k j)) := by
  intro j k hjk; simp_rw [revKernel_singleton_nonneg, mul_div_assoc]; exact (hrate k j hjk.symm).const_mul _
private lemma revProcess_zero_prob_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (s₀ j : S) :
    μ {ω | revProcess s₀ c.X 0 ω = j} = μ {ω | c.X 0 ω = j} := by
  have hae := revProcess_ae_eq c s₀ 0; refine measure_congr ?_; filter_upwards [hae] with ω hω
  simp only [neg_zero] at hω; exact propext ⟨fun h => hω.symm.trans h, fun h => hω.trans h⟩
private noncomputable def BDCtx.rev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : BDCtx Ω μ S) (s₀ : S) : BDCtx Ω μ S where
  X := revProcess s₀ c.X
  hmeas := stronglyMeasurable_revProcess s₀ c.X c.hmeas
  P := revKernel μ c.X c.P
  hmk := isMarkovKernel_revKernel c
  hmarkov := revKernel_markov c s₀
  hhold := c.hnonexpl.mono fun _ h => revProcess_holding_pointwise s₀ c.X h
  hnonexpl := c.hnonexpl.mono fun _ h => revProcess_nonexplosive_pointwise s₀ c.X h
  hstat := revProcess_stationary c s₀
  hpos := fun j => by rw [revProcess_zero_prob_eq c s₀ j]; exact c.hpos j
private lemma cut_flux_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} [Nonempty S] (r : BDRateCtx Ω μ S) (s₀ : S) :
    ∀ j k : S, (μ {ω | r.bd.X 0 ω = j}).toReal * r.q j k = (μ {ω | r.bd.X 0 ω = k}).toReal * r.q k j := by
  let qstar : S → S → ℝ := fun j k => ((μ {ω | r.bd.X 0 ω = k}).toReal / (μ {ω | r.bd.X 0 ω = j}).toReal) * r.q k j
  let rY : BDRateCtx Ω μ S := ⟨r.bd.rev s₀, qstar, revKernel_rate μ r.bd.X r.bd.P r.q r.hrate,
    fun j k hjk h1 h2 => by dsimp [qstar]; rw [r.hbd k j (Ne.symm hjk) h2 h1, mul_zero]⟩
  intro j k; by_cases hjk : j = k
  · subst hjk; rfl
  · by_cases h1 : (j : ℕ) + 1 = (k : ℕ)
    · have hle1 := cut_flux_ineq r j.1 j.2 (h1 ▸ k.2)
      have hle2 := cut_flux_ineq rY j.1 j.2 (h1 ▸ k.2); have hkeq : (⟨j.1 + 1, h1 ▸ k.2⟩ : S) = k := Subtype.ext h1
      change (μ {ω | (r.bd.rev s₀).X 0 ω = ⟨j.1 + 1, _⟩}).toReal * _ ≤
        (μ {ω | (r.bd.rev s₀).X 0 ω = ⟨j.1, _⟩}).toReal * _ at hle2
      dsimp only [rY, BDCtx.rev] at hle2
      rw [revProcess_zero_prob_eq, revProcess_zero_prob_eq] at hle2; dsimp [qstar] at hle2
      rw [← mul_assoc, mul_div_cancel₀ _ (r.bd.hpos _).ne', ← mul_assoc,
        mul_div_cancel₀ _ (r.bd.hpos _).ne', hkeq] at hle2
      rw [hkeq] at hle1; exact le_antisymm hle2 hle1
    · by_cases h2 : (k : ℕ) + 1 = (j : ℕ)
      · have hle1 := cut_flux_ineq r k.1 k.2 (h2 ▸ j.2)
        have hle2 := cut_flux_ineq rY k.1 k.2 (h2 ▸ j.2); have hjeq : (⟨k.1 + 1, h2 ▸ j.2⟩ : S) = j := Subtype.ext h2
        change (μ {ω | (r.bd.rev s₀).X 0 ω = ⟨k.1 + 1, _⟩}).toReal * _ ≤
          (μ {ω | (r.bd.rev s₀).X 0 ω = ⟨k.1, _⟩}).toReal * _ at hle2
        dsimp only [rY, BDCtx.rev] at hle2
        rw [revProcess_zero_prob_eq, revProcess_zero_prob_eq] at hle2; dsimp [qstar] at hle2
        rw [← mul_assoc, mul_div_cancel₀ _ (r.bd.hpos _).ne', ← mul_assoc,
          mul_div_cancel₀ _ (r.bd.hpos _).ne', hjeq] at hle2
        have hkeq2 : (⟨k.1, k.2⟩ : S) = k := rfl
        rw [hjeq] at hle1; rw [hkeq2] at hle1 hle2; exact le_antisymm hle1 hle2
      · rw [r.hbd j k hjk h1 h2, r.hbd k j (Ne.symm hjk) h2 h1, mul_zero, mul_zero]
private def dpMat {S : Set ℕ} (B : Finset S) (A : S → S → ℝ) : ℕ → S → S → ℝ
  | 0, j, k => if j = k then 1 else 0
  | r + 1, j, k => ∑ m ∈ B, dpMat B A r j m * A m k
private lemma dpMat_nonneg {S : Set ℕ} (B : Finset S) (A : S → S → ℝ)
    (hA : ∀ m k, 0 ≤ A m k) (r : ℕ) (j k : S) : 0 ≤ dpMat B A r j k := by
  induction r generalizing j k with
  | zero => dsimp [dpMat]; split_ifs <;> norm_num
  | succ r ih => exact Finset.sum_nonneg fun m _ => mul_nonneg (ih j m) (hA m k)
private lemma dpMat_row_sum_le {S : Set ℕ} (B : Finset S) (A : S → S → ℝ)
    (hAnn : ∀ m k, 0 ≤ A m k) (hArow : ∀ m ∈ B, ∑ k ∈ B, A m k ≤ 1)
    (r : ℕ) (j : S) : ∑ k ∈ B, dpMat B A r j k ≤ 1 := by
  induction r with
  | zero =>
    dsimp [dpMat]; by_cases hj : j ∈ B <;> simp [hj]
  | succ r ih =>
    dsimp [dpMat]; rw [Finset.sum_comm]
    calc ∑ m ∈ B, ∑ k ∈ B, dpMat B A r j m * A m k
        = ∑ m ∈ B, dpMat B A r j m * ∑ k ∈ B, A m k := Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m ∈ B, dpMat B A r j m * 1 := Finset.sum_le_sum fun m hm =>
          mul_le_mul_of_nonneg_left (hArow m hm) (dpMat_nonneg B A hAnn r j m)
      _ ≤ 1 := by simpa using ih
private lemma dpMat_telescope {S : Set ℕ} (B : Finset S) (A A' : S → S → ℝ)
    (hAnn : ∀ m k, 0 ≤ A m k) (hA'nn : ∀ m k, 0 ≤ A' m k)
    (hArow : ∀ m ∈ B, ∑ k ∈ B, A m k ≤ 1) (hA'row : ∀ m ∈ B, ∑ k ∈ B, A' m k ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) (hdiff : ∀ m ∈ B, ∑ k ∈ B, |A m k - A' m k| ≤ η) (r : ℕ) (j : S) :
    ∑ k ∈ B, |dpMat B A r j k - dpMat B A' r j k| ≤ (r : ℝ) * η := by
  induction r with
  | zero => simp [dpMat]
  | succ r ih =>
    have hpt : ∀ k ∈ B, |dpMat B A (r + 1) j k - dpMat B A' (r + 1) j k| ≤
        ∑ m ∈ B, (|dpMat B A r j m - dpMat B A' r j m| * A m k + dpMat B A' r j m * |A m k - A' m k|) := by
      intro k _; dsimp [dpMat]; rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
      have hid : dpMat B A r j m * A m k - dpMat B A' r j m * A' m k =
          (dpMat B A r j m - dpMat B A' r j m) * A m k + dpMat B A' r j m * (A m k - A' m k) := by ring
      rw [hid]; refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hAnn m k), abs_of_nonneg (dpMat_nonneg B A' hA'nn r j m)]
    calc ∑ k ∈ B, |dpMat B A (r + 1) j k - dpMat B A' (r + 1) j k|
        ≤ ∑ k ∈ B, ∑ m ∈ B, (|dpMat B A r j m - dpMat B A' r j m| * A m k +
            dpMat B A' r j m * |A m k - A' m k|) := Finset.sum_le_sum hpt
      _ = ∑ m ∈ B, (|dpMat B A r j m - dpMat B A' r j m| * (∑ k ∈ B, A m k) +
            dpMat B A' r j m * (∑ k ∈ B, |A m k - A' m k|)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ m ∈ B, (|dpMat B A r j m - dpMat B A' r j m| * 1 + dpMat B A' r j m * η) :=
          Finset.sum_le_sum fun m hm => add_le_add
            (mul_le_mul_of_nonneg_left (hArow m hm) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hdiff m hm) (dpMat_nonneg B A' hA'nn r j m))
      _ = (∑ m ∈ B, |dpMat B A r j m - dpMat B A' r j m|) +
            (∑ m ∈ B, dpMat B A' r j m) * η := by
          simp only [mul_one]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (r : ℝ) * η + 1 * η := add_le_add ih (mul_le_mul_of_nonneg_right
          (dpMat_row_sum_le B A' hA'nn hA'row r j) hη)
      _ = ((r + 1 : ℕ) : ℝ) * η := by push_cast; ring
private def boxEvent {Ω : Type*} {S : Set ℕ} (X : ℝ → Ω → S) (K : ℕ) (δ : ℝ) (r : ℕ) (j k : S) : Set Ω :=
  {ω | X 0 ω = j ∧ (∀ i : ℕ, 1 ≤ i → i < r → (X ((i : ℝ) * δ) ω : ℕ) ≤ K) ∧ X ((r : ℝ) * δ) ω = k}
private lemma measurable_boxEvent {Ω : Type*} [MeasurableSpace Ω] {S : Set ℕ}
    (X : ℝ → Ω → S) (hmeas : ∀ t, StronglyMeasurable (X t)) (K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (r : ℕ) (j k : S) :
    MeasurableSet[Filtration.natural X hmeas ((r : ℝ) * δ)] (boxEvent X K δ r j k) := by
  have hmem_t : ∀ (i : ℕ) (hi : (i : ℝ) * δ ≤ (r : ℝ) * δ) (B : Set S),
      MeasurableSet[Filtration.natural X hmeas ((r : ℝ) * δ)] ((X ((i : ℝ) * δ)) ⁻¹' B) := by
    intro i hi B
    have hm_le : MeasurableSpace.comap (X ((i : ℝ) * δ)) inferInstance ≤ Filtration.natural X hmeas ((r : ℝ) * δ) :=
      le_iSup₂ (f := fun u _ => MeasurableSpace.comap (X u) inferInstance) ((i : ℝ) * δ) hi
    exact hm_le _ ⟨B, Set.Countable.measurableSet (Set.to_countable B), rfl⟩
  have h0 : MeasurableSet[Filtration.natural X hmeas ((r : ℝ) * δ)] {ω | X 0 ω = j} := by
    have h0' := hmem_t 0 (by simp [mul_nonneg (Nat.cast_nonneg r) hδ]) {j}; simpa [Set.preimage] using h0'
  have hr : MeasurableSet[Filtration.natural X hmeas ((r : ℝ) * δ)]
      {ω | X ((r : ℝ) * δ) ω = k} :=
    hmem_t r le_rfl {k}
  have hmid : MeasurableSet[Filtration.natural X hmeas ((r : ℝ) * δ)]
      {ω | ∀ i : ℕ, 1 ≤ i → i < r → (X ((i : ℝ) * δ) ω : ℕ) ≤ K} := by
    have hset : {ω | ∀ i : ℕ, 1 ≤ i → i < r → (X ((i : ℝ) * δ) ω : ℕ) ≤ K} =
        ⋂ i : Fin r, if 1 ≤ i.1 then {ω | (X ((i.1 : ℝ) * δ) ω : ℕ) ≤ K} else Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; constructor
      · intro h i; split_ifs with hi
        · exact h i.1 hi i.2
        · trivial
      · intro h i hi1 hir; have := h ⟨i, hir⟩; simpa [hi1] using this
    rw [hset]; have hm_i : ∀ i : Fin r, MeasurableSet[Filtration.natural X hmeas ((r : ℝ) * δ)]
        (if 1 ≤ i.1 then {ω | (X ((i.1 : ℝ) * δ) ω : ℕ) ≤ K} else Set.univ) := by
      intro i; split_ifs
      · exact hmem_t i.1 (mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hδ)
          {s : S | s.1 ≤ K}
      · exact @MeasurableSet.univ _ (Filtration.natural X hmeas ((r : ℝ) * δ))
    exact MeasurableSet.iInter (m := Filtration.natural X hmeas ((r : ℝ) * δ)) hm_i
  exact h0.inter (hmid.inter hr)
private lemma boxEvent_prob_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} (c : MarkovCtx Ω μ S) (K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (r : ℕ) (j : S) (hj : j.1 ≤ K) (k : S) : (μ (boxEvent c.X K δ r j k)).toReal =
      (μ {ω | c.X 0 ω = j}).toReal *
        dpMat (finBox S K) (fun a b => (c.P δ.toNNReal a {b}).toReal) r j k := by
  obtain ⟨X, hmeas, P, hmk, hmarkov⟩ := c; let _inst := hmk; dsimp only at *
  induction r generalizing k with
  | zero =>
    dsimp [boxEvent, dpMat]; by_cases hjk : j = k
    · subst hjk
      have hset : {ω | X 0 ω = j ∧ (∀ i : ℕ, 1 ≤ i → i < 0 → (X ((i : ℝ) * δ) ω : ℕ) ≤ K) ∧
          X ((0 : ℕ) * δ) ω = j} = {ω | X 0 ω = j} := by ext ω; simp
      rw [hset]; simp
    · have h0 : {ω | X 0 ω = j ∧ (∀ i : ℕ, 1 ≤ i → i < 0 → (X ((i : ℝ) * δ) ω : ℕ) ≤ K) ∧
          X ((0 : ℕ) * δ) ω = k} = ∅ := by
        ext ω; simp only [Nat.cast_zero, zero_mul, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ha, _, hb⟩; exact hjk (ha.symm.trans hb)
      rw [h0, measure_empty, ENNReal.toReal_zero]; simp only [hjk, ↓reduceIte, mul_zero]
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have h1 : boxEvent X K δ 1 j k = {ω | X 0 ω = j ∧ X δ ω = k} := by
        ext ω; simp only [boxEvent, Nat.cast_one, one_mul, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h0, _, hk⟩ => ⟨h0, hk⟩, fun ⟨h0, hk⟩ => ⟨h0, fun i hi1 hi0 => by omega, hk⟩⟩
      rw [h1]; have hfdd := fdd_pair_prob ⟨X, hmeas, P, hmk, hmarkov⟩ hδ j k
      rw [sub_zero] at hfdd; rw [hfdd]; dsimp [dpMat]; have hjB : j ∈ finBox S K := (mem_finBox j).mpr hj
      have hsum : (∑ m ∈ finBox S K, (if j = m then (1 : ℝ) else 0) *
            (P δ.toNNReal m {k}).toReal) = (P δ.toNNReal j {k}).toReal := by
        rw [← Finset.add_sum_erase (finBox S K) _ hjB]; have hzero : ∀ m ∈ (finBox S K).erase j,
            (if j = m then (1 : ℝ) else 0) * (P δ.toNNReal m {k}).toReal = 0 := by
          intro m hm; have hne : j ≠ m := (Finset.mem_erase.mp hm).1.symm; simp [hne]
        rw [Finset.sum_eq_zero hzero, add_zero]; simp only [↓reduceIte, one_mul]
      rw [hsum]
    · have hpart : boxEvent X K δ (r + 1) j k = ⋃ m ∈ finBox S K,
            (boxEvent X K δ r j m ∩ {ω | X (((r + 1 : ℕ) : ℝ) * δ) ω = k}) := by
        ext ω; simp only [boxEvent, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]; constructor
        · rintro ⟨h0, hmid, hk⟩
          refine ⟨X ((r : ℝ) * δ) ω, (mem_finBox _).mpr (hmid r hr_pos (Nat.lt_succ_self r)),
            ⟨h0, fun i hi1 hir => hmid i hi1 (Nat.lt_succ_of_lt hir), rfl⟩, hk⟩
        · rintro ⟨m, hmB, ⟨h0, hmid, hm_eq⟩, hk⟩; refine ⟨h0, fun i hi1 hir => ?_, hk⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hir) with hlt | rfl
          · exact hmid i hi1 hlt
          · rw [hm_eq]; exact (mem_finBox m).mp hmB
      have hdisj : (finBox S K : Set S).PairwiseDisjoint
          fun m => boxEvent X K δ r j m ∩ {ω | X (((r + 1 : ℕ) : ℝ) * δ) ω = k} := by
        intro a _ b _ hab; dsimp only [Function.onFun]
        rw [Set.disjoint_left]; intro ω ⟨⟨_, _, ha⟩, _⟩ ⟨⟨_, _, hb⟩, _⟩; exact hab (ha.symm.trans hb)
      have hm_set : ∀ m ∈ finBox S K,
          MeasurableSet (boxEvent X K δ r j m ∩ {ω | X (((r + 1 : ℕ) : ℝ) * δ) ω = k}) := by
        intro m _; exact ((Filtration.natural X hmeas).le _ _ (measurable_boxEvent X hmeas K δ hδ r j m)).inter
          ((hmeas _).measurable (measurableSet_singleton k))
      rw [hpart, measure_biUnion_finset hdisj hm_set, ENNReal.toReal_sum (fun m _ => measure_ne_top μ _)]
      have hstep_m : ∀ m ∈ finBox S K, (μ (boxEvent X K δ r j m ∩ {ω | X (((r + 1 : ℕ) : ℝ) * δ) ω = k})).toReal =
            (μ (boxEvent X K δ r j m)).toReal * (P δ.toNNReal m {k}).toReal := by
        intro m _; let B := boxEvent X K δ r j m; have hBm := measurable_boxEvent X hmeas K δ hδ r j m
        have hBm0 : MeasurableSet B := (Filtration.natural X hmeas).le _ _ hBm; let u : ℝ := (r : ℝ) * δ
        have hu_add : u + (δ.toNNReal : ℝ) = ((r + 1 : ℕ) : ℝ) * δ := by dsimp [u]; rw [max_eq_left hδ]; push_cast; ring
        have hf_int : Integrable (fun ω => if X (u + δ.toNNReal) ω = k then (1 : ℝ) else 0) μ := Integrable.of_bound
            ((StronglyMeasurable.ite ((hmeas _).measurable (measurableSet_singleton k))
              stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable)
            1 (ae_of_all μ fun _ => by split_ifs <;> norm_num)
        have hcond := setIntegral_condExp ((Filtration.natural X hmeas).le u) hf_int hBm
        have hmeas_lhs : ∫ ω in B, (if X (u + δ.toNNReal) ω = k then (1 : ℝ) else 0) ∂μ =
            (μ (B ∩ {ω | X (((r + 1 : ℕ) : ℝ) * δ) ω = k})).toReal := by
          have hm_k : MeasurableSet {ω | X (((r + 1 : ℕ) : ℝ) * δ) ω = k} :=
            (hmeas (((r + 1 : ℕ) : ℝ) * δ)).measurable (measurableSet_singleton k)
          simp_rw [hu_add]; exact setIntegral_ite_one_eq μ hm_k
        have hcond_eq : ∫ ω in B, μ[fun ω => if X (u + δ.toNNReal) ω = k then (1 : ℝ) else 0 |
              Filtration.natural X hmeas u] ω ∂μ =
            ∫ ω in B, (P δ.toNNReal m {k}).toReal ∂μ := by
          refine setIntegral_congr_ae hBm0 ?_; filter_upwards [hmarkov u δ.toNNReal k] with ω hω hBω; rw [hω, hBω.2.2]
        rw [← hmeas_lhs, ← hcond, hcond_eq, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [Finset.sum_congr rfl hstep_m]; dsimp [dpMat]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_; rw [ih m, mul_assoc]
private lemma ae_bounded_on_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℕ} (X : ℝ → Ω → S) (hhold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω)
    (hnonexpl : ∀ᵐ ω ∂μ, ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite)
    (h : ℝ) (_hh : 0 < h) :
    ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t ∈ Set.Icc 0 h, (X t ω : ℕ) ≤ K := by
  filter_upwards [hhold, hnonexpl] with ω h1 h2; classical
  let T : Finset ℝ := insert 0 (insert h (h2 0 h).toFinset)
  let mids : Finset ℝ := (T ×ˢ T).image fun p => (p.1 + p.2) / 2; let pts : Finset ℝ := T ∪ mids
  let K : ℕ := pts.sup fun u => (X u ω : ℕ); refine ⟨K, fun t ht => ?_⟩; by_cases htT : t ∈ T
  · exact Finset.le_sup (f := fun u => (X u ω : ℕ)) (Finset.mem_union_left mids htT)
  · have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => htT (by rw [← h0]; exact Finset.mem_insert_self _ _)
    have hth : t < h := lt_of_le_of_ne ht.2 fun hh0 =>
      htT (by rw [hh0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    let L : Finset ℝ := T.filter (· < t); let R : Finset ℝ := T.filter (t < ·)
    have hL_ne : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ht0⟩⟩
    have hR_ne : R.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hth⟩⟩
    let l : ℝ := L.max' hL_ne; let r : ℝ := R.min' hR_ne
    have hl_mem : l ∈ T := (Finset.mem_filter.mp (L.max'_mem hL_ne)).1
    have hl_lt : l < t := (Finset.mem_filter.mp (L.max'_mem hL_ne)).2
    have hr_mem : r ∈ T := (Finset.mem_filter.mp (R.min'_mem hR_ne)).1
    have ht_lt_r : t < r := (Finset.mem_filter.mp (R.min'_mem hR_ne)).2
    have hl_ge0 : 0 ≤ l := Finset.le_max' L 0 (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ht0⟩)
    have hr_leh : r ≤ h := Finset.min'_le R h
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hth⟩)
    have hcont : ∀ w ∈ Set.Ioo l r, ContinuousAt (fun z => X z ω) w := by
      intro w hw; by_contra hnd; have hwT : w ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((h2 0 h).mem_toFinset.mpr ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, hnd⟩))
      rcases lt_trichotomy w t with hwt | rfl | htw
      · have : w ≤ l := Finset.le_max' L w (Finset.mem_filter.mpr ⟨hwT, hwt⟩); linarith [hw.1]
      · exact htT hwT
      · have : r ≤ w := Finset.min'_le R w (Finset.mem_filter.mpr ⟨hwT, htw⟩); linarith [hw.2]
    let mid : ℝ := (l + r) / 2
    have hconst := continuous_const_on_Ioo (hl_lt.trans ht_lt_r) hcont t mid ⟨hl_lt, ht_lt_r⟩
      ⟨by dsimp [mid]; linarith [hl_lt.trans ht_lt_r], by dsimp [mid]; linarith [hl_lt.trans ht_lt_r]⟩
    rw [hconst]
    have hmid_mem : mid ∈ mids := Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨hl_mem, hr_mem⟩, rfl⟩
    exact Finset.le_sup (f := fun u => (X u ω : ℕ)) (Finset.mem_union_right T hmid_mem)
private lemma prob_detailed_balance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set ℕ} [Nonempty S] (r : BDRateCtx Ω μ S) (s₀ : S) (h : ℝ≥0)
    (j k : S) : (μ {ω | r.bd.X 0 ω = j}).toReal * (r.bd.P h j {k}).toReal =
      (μ {ω | r.bd.X 0 ω = k}).toReal * (r.bd.P h k {j}).toReal := by
  classical
  obtain ⟨bd, q, hrate, hbd⟩ := r
  obtain ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩ := bd; let _inst := hmk; dsimp only at *
  let bd0 : BDCtx Ω μ S := ⟨X, hmeas, P, hmk, hmarkov, hhold, hnonexpl, hstat, hpos⟩
  let r0 : BDRateCtx Ω μ S := ⟨bd0, q, hrate, hbd⟩; by_cases hh0 : h = 0
  · subst hh0; rw [kernel_zero_eq bd0 j k, kernel_zero_eq bd0 k j]
    by_cases hjk : j = k
    · subst hjk; rfl
    · simp [hjk, Ne.symm hjk]
  have hh : 0 < (h : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh0); let bdY := bd0.rev s₀
  let Y := bdY.X; let hmeasY := bdY.hmeas; let Pstar := bdY.P; have hPstar_mk := bdY.hmk
  let hholdY := bdY.hhold; let hnonexplY := bdY.hnonexpl
  have hμY : ∀ l : S, μ {ω | Y 0 ω = l} = μ {ω | X 0 ω = l} := revProcess_zero_prob_eq bd0 s₀
  have hcut : ∀ a b : S, (μ {ω | X 0 ω = a}).toReal * q a b = (μ {ω | X 0 ω = b}).toReal * q b a := cut_flux_eq r0 s₀
  have hrateY : ∀ a b : S, a ≠ b →
      Tendsto (fun t' : ℝ => (Pstar t'.toNNReal a {b}).toReal / t') (𝓝[>] 0) (𝓝 (q a b)) := by
    intro a b hab; have hqeq : ((μ {ω | X 0 ω = b}).toReal / (μ {ω | X 0 ω = a}).toReal) * q b a = q a b := by
      have hc := hcut a b; field_simp [(hpos a).ne']; linarith [hc]
    simpa [hqeq, Pstar, bdY, BDCtx.rev] using revKernel_rate μ X P q hrate a b hab
  let rY : BDRateCtx Ω μ S := ⟨bdY, q, hrateY, hbd⟩; have h_exit_X := fun m : S => (exit_rate_eq_neighbor_sum r0 m).2
  have h_exit_Y := fun m : S => (exit_rate_eq_neighbor_sum rY m).2
  dsimp only [r0, rY, BDRateCtx.q, bd0, bdY, BDCtx.rev, Pstar] at h_exit_X h_exit_Y
  have hPstar_eq_P : (Pstar h j {k}).toReal = (P h j {k}).toReal := by
    refine eq_of_forall_dist_le fun ε hε => ?_; rw [Real.dist_eq]
    let πj := (μ {ω | X 0 ω = j}).toReal; have hπj : 0 < πj := hpos j; let bad : (ℝ → Ω → S) → ℕ → Set Ω := fun Z K =>
      {ω | K < (Z (h : ℝ) ω : ℕ)} ∪
        ⋃ q0 : ℚ, if 0 ≤ (q0 : ℝ) ∧ (q0 : ℝ) ≤ (h : ℝ) then {ω | K < (Z (q0 : ℝ) ω : ℕ)} else ∅
    have hbad_tendsto : ∀ (Z : ℝ → Ω → S), (∀ t, StronglyMeasurable (Z t)) →
        (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t ∈ Set.Icc 0 (h : ℝ), (Z t ω : ℕ) ≤ K) →
        Tendsto (fun K : ℕ => (μ (bad Z K)).toReal) atTop (𝓝 0) := by
      intro Z hZm hZbnd; have hbad_anti : Antitone (bad Z) := by
        intro K₁ K₂ hK ω hω; rcases hω with h_end | h_rat
        · exact Or.inl (lt_of_le_of_lt hK h_end)
        · right
          rw [Set.mem_iUnion] at h_rat ⊢; obtain ⟨q0, hq0⟩ := h_rat; refine ⟨q0, ?_⟩; split_ifs at hq0 ⊢ with hc
          · exact lt_of_le_of_lt hK hq0
          · exact hq0
      have hm_bad : ∀ K : ℕ, NullMeasurableSet (bad Z K) μ := fun K => by
        refine MeasurableSet.nullMeasurableSet ?_
        have hmt : ∀ t : ℝ, MeasurableSet {ω | K < (Z t ω : ℕ)} := fun t => by
          have hsub : {ω | K < (Z t ω : ℕ)} = Z t ⁻¹' {s : S | K < s.1} := rfl
          rw [hsub]; exact (hZm t).measurable (Set.Countable.measurableSet (Set.to_countable _))
        refine (hmt (h : ℝ)).union (MeasurableSet.iUnion fun q0 : ℚ => ?_); split_ifs
        · exact hmt (q0 : ℝ)
        · exact MeasurableSet.empty
      have hiInter : μ (⋂ K : ℕ, bad Z K) = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hZbnd)
        rintro ⟨K₀, hK₀⟩
        have hmem := Set.mem_iInter.mp hω K₀; rcases hmem with h_end | h_rat
        · exact absurd h_end (not_lt_of_ge (hK₀ (h : ℝ) ⟨h.coe_nonneg, le_rfl⟩))
        · rw [Set.mem_iUnion] at h_rat
          obtain ⟨q0, hq0⟩ := h_rat; split_ifs at hq0 with hc
          · exact absurd hq0 (not_lt_of_ge (hK₀ (q0 : ℝ) hc))
          · exact False.elim hq0
      have hlim : Tendsto (fun K : ℕ => μ (bad Z K)) atTop (𝓝 0) := by
        change Tendsto (μ ∘ bad Z) atTop (𝓝 0); simpa [hiInter] using tendsto_measure_iInter_atTop hm_bad
          (fun _ _ hle => hbad_anti hle) ⟨0, measure_ne_top μ _⟩
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    have hbadX := hbad_tendsto X hmeas (ae_bounded_on_Icc μ X hhold hnonexpl (h : ℝ) hh)
    have hbadY := hbad_tendsto Y hmeasY (ae_bounded_on_Icc μ Y hholdY hnonexplY (h : ℝ) hh)
    have hev_K : ∀ᶠ K : ℕ in atTop, (μ (bad X K)).toReal ≤ (πj * ε) / 4 ∧ (μ (bad Y K)).toReal ≤ (πj * ε) / 4 :=
      (hbadX.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (πj * ε) / 4))).and
        (hbadY.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (πj * ε) / 4)))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_K
    let K : ℕ := max (max j.1 k.1) K₀; have ⟨hbadX_K, hbadY_K⟩ := hK₀ K (le_max_right _ _)
    have hjK : j.1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hkK : k.1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _); let B : Finset S := finBox S K
    let η : ℝ := ((πj * ε) / 4) / (πj * (h : ℝ)); have hη_pos : 0 < η := by positivity
    have hrate_pair : ∀ m ∈ B, ∀ l ∈ B, ∀ᶠ δ in 𝓝[>] 0,
        |(P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal| ≤ (η / ((B.card : ℝ) + 1)) * δ := by
      intro m _ l _; have hlim_diff : Tendsto (fun δ : ℝ =>
            ((P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal) / δ)
          (𝓝[>] 0) (𝓝 0) := by
        by_cases hml : m = l
        · subst hml
          have h1 := h_exit_X m; have h2 := h_exit_Y m; have heq : (fun δ : ℝ => ((P δ.toNNReal m {m}).toReal -
                (Pstar δ.toNNReal m {m}).toReal) / δ) =
              fun δ => (1 - (Pstar δ.toNNReal m {m}).toReal) / δ - (1 - (P δ.toNNReal m {m}).toReal) / δ := by
            ext δ; ring
          rw [heq]; dsimp only [Pstar, bdY, BDCtx.rev]; simpa using h2.sub h1
        · have h1 := hrate m l hml
          have h2 := hrateY m l hml; have heq : (fun δ : ℝ => ((P δ.toNNReal m {l}).toReal -
                (Pstar δ.toNNReal m {l}).toReal) / δ) =
              fun δ => (P δ.toNNReal m {l}).toReal / δ - (Pstar δ.toNNReal m {l}).toReal / δ := by
            ext δ; ring
          rw [heq]; simpa using h1.sub h2
      have hlim_abs : Tendsto (fun δ : ℝ =>
            |(P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal| / δ)
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun δ : ℝ =>
              |((P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal) / δ|)
            (𝓝[>] 0) (𝓝 0) := by simpa using hlim_diff.abs
        refine h0.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ => ?_))
        rw [abs_div, abs_of_pos (Set.mem_Ioi.mp hδ)]
      have hev := hlim_abs.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η / ((B.card : ℝ) + 1)))
      filter_upwards [hev, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ => hδ)] with δ hδ_le hδ_pos
      have hδp : 0 < δ := Set.mem_Ioi.mp hδ_pos; exact (div_le_iff₀ hδp).mp hδ_le
    have hall : ∀ᶠ δ in 𝓝[>] 0, ∀ m ∈ B, ∀ l ∈ B,
        |(P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal| ≤ (η / ((B.card : ℝ) + 1)) * δ := by
      have hall_prod : ∀ S₀ : Finset (S × S), (∀ p ∈ S₀, p.1 ∈ B ∧ p.2 ∈ B) → ∀ᶠ δ in 𝓝[>] 0, ∀ p ∈ S₀,
            |(P δ.toNNReal p.1 {p.2}).toReal - (Pstar δ.toNNReal p.1 {p.2}).toReal| ≤
              (η / ((B.card : ℝ) + 1)) * δ := by
        intro S₀
        induction S₀ using Finset.induction with
        | empty => intro _; simp
        | insert p S₀ hp ih =>
          intro hsub; have hp_mem := hsub p (Finset.mem_insert_self p S₀)
          have h1 := hrate_pair p.1 hp_mem.1 p.2 hp_mem.2
          have h2 := ih fun q hq => hsub q (Finset.mem_insert_of_mem hq); filter_upwards [h1, h2] with δ hδ1 hδ2 q hq
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact hδ1
          · exact hδ2 q hqS
      have hprod := hall_prod (B ×ˢ B) fun p hp => Finset.mem_product.mp hp
      exact hprod.mono fun δ hδ m hm l hl => hδ (m, l) (Finset.mem_product.mpr ⟨hm, hl⟩)
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.mem_nhdsWithin_iff.mp hall
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε₀_pos hh); let r : ℕ := 2 ^ M; let δ : ℝ := (h : ℝ) / (r : ℝ)
    have hr_pos : 0 < (r : ℝ) := (by positivity); have hδ_pos : 0 < δ := div_pos hh hr_pos
    have hr_ge : (M : ℝ) + 1 ≤ (r : ℝ) := by
      have : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
      exact_mod_cast this
    have hδ_lt : δ < ε₀ := by
      have h1 : (1 : ℝ) / (r : ℝ) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hr_ge
      have h2 : (1 : ℝ) / (r : ℝ) < ε₀ / (h : ℝ) := lt_of_le_of_lt h1 hM
      calc δ = (h : ℝ) * (1 / (r : ℝ)) := by ring
        _ < (h : ℝ) * (ε₀ / (h : ℝ)) := mul_lt_mul_of_pos_left h2 hh
        _ = ε₀ := mul_div_cancel₀ ε₀ hh.ne'
    have hδ_mem : δ ∈ Metric.ball 0 ε₀ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt, hδ_pos⟩
    have hδ_pair := hε₀ hδ_mem; have hdiff_row : ∀ m ∈ B,
        ∑ l ∈ B, |(P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal| ≤ η * δ := by
      intro m hm
      calc ∑ l ∈ B, |(P δ.toNNReal m {l}).toReal - (Pstar δ.toNNReal m {l}).toReal|
          ≤ ∑ _l ∈ B, (η / ((B.card : ℝ) + 1)) * δ := Finset.sum_le_sum fun l hl => hδ_pair m hm l hl
        _ = ((B.card : ℝ) / ((B.card : ℝ) + 1)) * (η * δ) := by simp; ring
        _ ≤ 1 * (η * δ) := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith)) (mul_nonneg hη_pos.le hδ_pos.le)
        _ = η * δ := one_mul _
    have htele := dpMat_telescope B
      (fun a b => (P δ.toNNReal a {b}).toReal) (fun a b => (Pstar δ.toNNReal a {b}).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
      (fun m _ => kernel_sum_finset_toReal_le_one P B δ.toNNReal m)
      (fun m _ => @kernel_sum_finset_toReal_le_one S Pstar hPstar_mk B δ.toNNReal m) (η * δ)
      (mul_nonneg hη_pos.le hδ_pos.le) hdiff_row r j
    have hkB : k ∈ B := (mem_finBox k).mpr hkK
    have hdp_single : |dpMat B (fun a b => (P δ.toNNReal a {b}).toReal) r j k -
          dpMat B (fun a b => (Pstar δ.toNNReal a {b}).toReal) r j k| ≤ (πj * ε) / 4 / πj := by
      have hle_sum : |dpMat B (fun a b => (P δ.toNNReal a {b}).toReal) r j k -
            dpMat B (fun a b => (Pstar δ.toNNReal a {b}).toReal) r j k| ≤
          ∑ l ∈ B, |dpMat B (fun a b => (P δ.toNNReal a {b}).toReal) r j l -
            dpMat B (fun a b => (Pstar δ.toNNReal a {b}).toReal) r j l| :=
        Finset.single_le_sum (f := fun l =>
          |dpMat B (fun a b => (P δ.toNNReal a {b}).toReal) r j l -
            dpMat B (fun a b => (Pstar δ.toNNReal a {b}).toReal) r j l|)
          (fun _ _ => abs_nonneg _) hkB
      have hrδ : (r : ℝ) * (η * δ) = ((πj * ε) / 4) / πj := by dsimp [η, δ]; field_simp [hr_pos.ne', hh.ne', hπj.ne']
      exact hle_sum.trans (htele.trans_eq hrδ)
    have hbox_approx : ∀ (Z : ℝ → Ω → S) (hZm : ∀ t, StronglyMeasurable (Z t))
        (hZhold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε > 0, ∀ u ∈ Set.Ico t (t + ε), Z u ω = Z t ω),
        |(μ {ω | Z 0 ω = j ∧ Z (h : ℝ) ω = k}).toReal - (μ (boxEvent Z K δ r j k)).toReal| ≤
          (μ (bad Z K)).toReal := by
      intro Z hZm hZhold; have hrδ_h : (r : ℝ) * δ = (h : ℝ) := by dsimp [δ]; field_simp [hr_pos.ne']
      have hsub : boxEvent Z K δ r j k ⊆ {ω | Z 0 ω = j ∧ Z (h : ℝ) ω = k} := fun ω hω => by
        refine ⟨hω.1, ?_⟩; rw [← hrδ_h]; exact hω.2.2
      have hsub_good : {ω | Z 0 ω = j ∧ Z (h : ℝ) ω = k} \ boxEvent Z K δ r j k ⊆
          {ω | ¬ ∀ t : ℝ, ∃ ε > 0, ∀ u ∈ Set.Ico t (t + ε), Z u ω = Z t ω} ∪ bad Z K := by
        intro ω ⟨⟨h0, hh_end⟩, hnb⟩; by_cases hH : ∀ t : ℝ, ∃ ε > 0, ∀ u ∈ Set.Ico t (t + ε), Z u ω = Z t ω
        · right
          by_contra hnbad; apply hnb; refine ⟨h0, fun i hi1 hir => ?_, ?_⟩
          · have hi_lt_h : (i : ℝ) * δ < (h : ℝ) := by
              rw [← hrδ_h]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hir) hδ_pos
            obtain ⟨ε₁, hε₁, hε₁_eq⟩ := hH ((i : ℝ) * δ)
            obtain ⟨q0, hq0_l, hq0_r⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right ((i : ℝ) * δ) hε₁) hi_lt_h)
            have hq0_0 : (0 : ℝ) ≤ (q0 : ℝ) := le_trans (mul_nonneg (Nat.cast_nonneg i) hδ_pos.le) hq0_l.le
            have hq0_h : (q0 : ℝ) ≤ (h : ℝ) := (lt_of_lt_of_le hq0_r (min_le_right _ _)).le
            have hZeq : Z (q0 : ℝ) ω = Z ((i : ℝ) * δ) ω :=
              hε₁_eq (q0 : ℝ) ⟨hq0_l.le, lt_of_lt_of_le hq0_r (min_le_left _ _)⟩
            have hnb_q0 : ¬ K < (Z (q0 : ℝ) ω : ℕ) := by
              intro hlt; apply hnbad; right
              rw [Set.mem_iUnion]; refine ⟨q0, ?_⟩; simp only [hq0_0, hq0_h, and_self, ↓reduceIte]; exact hlt
            rw [← hZeq]; exact not_lt.mp hnb_q0
          · rw [hrδ_h]; exact hh_end
        · exact Or.inl hH
      have hμ_sdiff : μ ({ω | Z 0 ω = j ∧ Z (h : ℝ) ω = k} \ boxEvent Z K δ r j k) ≤
          μ (bad Z K) := by
        calc μ _ ≤ μ ({ω | ¬ ∀ t : ℝ, ∃ ε > 0, ∀ u ∈ Set.Ico t (t + ε), Z u ω = Z t ω} ∪
              bad Z K) := measure_mono hsub_good
          _ ≤ μ {ω | ¬ ∀ t : ℝ, ∃ ε > 0, ∀ u ∈ Set.Ico t (t + ε), Z u ω = Z t ω} + μ (bad Z K) := measure_union_le _ _
          _ = 0 + μ (bad Z K) := by rw [ae_iff.mp hZhold]
          _ = μ (bad Z K) := zero_add _
      have hbox_nm : NullMeasurableSet (boxEvent Z K δ r j k) μ := ((Filtration.natural Z hZm).le _ _
          (measurable_boxEvent Z hZm K δ hδ_pos.le r j k)).nullMeasurableSet
      have hle_diff : (μ (boxEvent Z K δ r j k)).toReal ≤ (μ {ω | Z 0 ω = j ∧ Z (h : ℝ) ω = k}).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
      rw [abs_of_nonneg (sub_nonneg.mpr hle_diff)]
      have hsdiff_real := congrArg ENNReal.toReal (measure_sdiff hsub hbox_nm (measure_ne_top μ _))
      rw [ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)] at hsdiff_real; rw [← hsdiff_real]
      exact ENNReal.toReal_mono (measure_ne_top μ _) hμ_sdiff
    have hboxX := hbox_approx X hmeas hhold; have hboxY := hbox_approx Y hmeasY hholdY
    have hprobX := boxEvent_prob_eq bd0.toMk K δ hδ_pos.le r j hjK k
    have hprobY := boxEvent_prob_eq bdY.toMk K δ hδ_pos.le r j hjK k
    dsimp only [bd0, bdY, BDCtx.toMk, BDCtx.rev, Pstar, Y] at hprobX hprobY hμY; rw [hμY j] at hprobY
    have hfddX := fdd_pair_prob bd0.toMk h.coe_nonneg j k; dsimp only [bd0, BDCtx.toMk] at hfddX
    rw [sub_zero, Real.toNNReal_coe] at hfddX
    have hfddY := fdd_pair_prob bdY.toMk (t₁ := 0) (t₂ := (h : ℝ)) h.coe_nonneg j k
    dsimp only [bdY, bd0, BDCtx.toMk, BDCtx.rev] at hfddY; rw [sub_zero, Real.toNNReal_coe, hμY j] at hfddY
    have hbox_diff : |(μ (boxEvent X K δ r j k)).toReal - (μ (boxEvent Y K δ r j k)).toReal| ≤
        (πj * ε) / 4 := by
      dsimp only [Y, bdY, BDCtx.rev]; rw [hprobX, hprobY, ← mul_sub, abs_mul, abs_of_pos hπj]
      calc πj * |dpMat B (fun a b => (P δ.toNNReal a {b}).toReal) r j k -
            dpMat B (fun a b => (Pstar δ.toNNReal a {b}).toReal) r j k|
          ≤ πj * ((πj * ε) / 4 / πj) := mul_le_mul_of_nonneg_left hdp_single hπj.le
        _ = (πj * ε) / 4 := mul_div_cancel₀ _ hπj.ne'
    have hmul_le : πj * |(Pstar h j {k}).toReal - (P h j {k}).toReal| ≤ (3 / 4 : ℝ) * (πj * ε) := by
      have hrew : πj * |(Pstar h j {k}).toReal - (P h j {k}).toReal| =
          |(μ {ω | Y 0 ω = j ∧ Y (h : ℝ) ω = k}).toReal - (μ {ω | X 0 ω = j ∧ X (h : ℝ) ω = k}).toReal| := by
        dsimp only [Pstar, Y, bdY, BDCtx.rev]; rw [hfddY, hfddX, ← mul_sub, abs_mul, abs_of_pos hπj]
      rw [hrew]; have htri : |(μ {ω | Y 0 ω = j ∧ Y (h : ℝ) ω = k}).toReal -
            (μ {ω | X 0 ω = j ∧ X (h : ℝ) ω = k}).toReal| ≤
          |(μ {ω | Y 0 ω = j ∧ Y (h : ℝ) ω = k}).toReal - (μ (boxEvent Y K δ r j k)).toReal| +
            |(μ (boxEvent Y K δ r j k)).toReal - (μ (boxEvent X K δ r j k)).toReal| +
            |(μ (boxEvent X K δ r j k)).toReal - (μ {ω | X 0 ω = j ∧ X (h : ℝ) ω = k}).toReal| := by
        linarith [abs_sub_le (μ {ω | Y 0 ω = j ∧ Y (h : ℝ) ω = k}).toReal
          (μ (boxEvent Y K δ r j k)).toReal (μ {ω | X 0 ω = j ∧ X (h : ℝ) ω = k}).toReal,
          abs_sub_le (μ (boxEvent Y K δ r j k)).toReal (μ (boxEvent X K δ r j k)).toReal
            (μ {ω | X 0 ω = j ∧ X (h : ℝ) ω = k}).toReal]
      rw [abs_sub_comm (μ (boxEvent X K δ r j k)).toReal, abs_sub_comm (μ (boxEvent Y K δ r j k)).toReal] at htri
      linarith
    have hle_prod : πj * |(Pstar h j {k}).toReal - (P h j {k}).toReal| ≤ πj * ε :=
      hmul_le.trans (by nlinarith [hπj, hε])
    exact (mul_le_mul_iff_right₀ hπj).mp hle_prod
  rw [← hPstar_eq_P]; dsimp [Pstar, bdY, BDCtx.rev]
  rw [revKernel_singleton_nonneg, ← mul_assoc, mul_div_cancel₀ _ (hpos j).ne']
private lemma prob_rev_prod {S : Set ℕ} (π : S → ℝ) (P : ℝ≥0 → Kernel S S)
    (hdb : ∀ (h : ℝ≥0) (j k : S), π j * (P h j {k}).toReal = π k * (P h k {j}).toReal) :
    ∀ (m : ℕ) (dt : Fin m → ℝ≥0) (x : Fin (m + 1) → S),
      π (x 0) * ∏ i : Fin m, (P (dt i) (x i.castSucc) {x i.succ}).toReal =
        π (x (Fin.last m)) * ∏ i : Fin m, (P (dt i) (x i.succ) {x i.castSucc}).toReal := by
  intro m; induction m with
  | zero => intro dt x; simp
  | succ m ih =>
    intro dt x; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have ih' := ih (fun i => dt i.castSucc) (fun i => x i.castSucc)
    simp only [← Fin.succ_castSucc, Fin.castSucc_zero] at ih'
    have hstep := hdb (dt (Fin.last m)) (x (Fin.last m).castSucc) (x (Fin.last (m + 1)))
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    calc π (x 0) * ((∏ i : Fin m, (P (dt i.castSucc) (x i.castSucc.castSucc)
            {x i.castSucc.succ}).toReal) *
          (P (dt (Fin.last m)) (x (Fin.last m).castSucc) {x (Fin.last m).succ}).toReal)
        = (π (x 0) * ∏ i : Fin m, (P (dt i.castSucc) (x i.castSucc.castSucc)
            {x i.castSucc.succ}).toReal) *
          (P (dt (Fin.last m)) (x (Fin.last m).castSucc) {x (Fin.last (m + 1))}).toReal := by rw [h2]; ring
      _ = (π (x (Fin.last m).castSucc) * ∏ i : Fin m, (P (dt i.castSucc) (x i.castSucc.succ)
            {x i.castSucc.castSucc}).toReal) *
          (P (dt (Fin.last m)) (x (Fin.last m).castSucc) {x (Fin.last (m + 1))}).toReal := by rw [ih']
      _ = (π (x (Fin.last m).castSucc) * (P (dt (Fin.last m)) (x (Fin.last m).castSucc)
            {x (Fin.last (m + 1))}).toReal) * ∏ i : Fin m, (P (dt i.castSucc) (x i.castSucc.succ)
            {x i.castSucc.castSucc}).toReal := by ring
      _ = (π (x (Fin.last (m + 1))) * (P (dt (Fin.last m)) (x (Fin.last (m + 1)))
            {x (Fin.last m).castSucc}).toReal) * ∏ i : Fin m, (P (dt i.castSucc) (x i.castSucc.succ)
            {x i.castSucc.castSucc}).toReal := by rw [hstep]
      _ = π (x (Fin.last (m + 1))) * ((∏ i : Fin m, (P (dt i.castSucc) (x i.castSucc.succ)
            {x i.castSucc.castSucc}).toReal) *
          (P (dt (Fin.last m)) (x (Fin.last m).succ) {x (Fin.last m).castSucc}).toReal) := by rw [h2]; ring

/-- **Stationary Continuous-Time Birth–Death Time Reversibility
(`stationary_birth_death_reversible`):**
Directly discharges `facebookresearch/atlas-lean`
`WantedExt/Probability/BirthDeathReversibilityWanted.lean` (`L47-L73`, commit
`0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`, excluding `LittlesLawWanted`):
every stationary, time-homogeneous, irreducible continuous-time Markov birth–death process on
`S = Set.univ` or `S = Set.Iic K` (`K > 0`) with right-continuous holding times and non-explosive
jumps is time-reversible (`X(times) =^d X(τ - times)` for all `n ≥ 1`, `times`, `τ`). -/
theorem stationary_birth_death_reversible
    (S : Set ℕ) (state_space : S = Set.univ ∨ ∃ K : ℕ, 0 < K ∧ S = Set.Iic K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → S) (measurable : ∀ t, StronglyMeasurable (X t)) (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : S), μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 |
        Filtration.natural X measurable t] =ᵐ[μ]
        fun ω => (P h (X t ω) {k}).toReal)
    (irreducible : ∀ j k : S, ∃ h : ℝ≥0, 0 < h ∧ 0 < P h j {k}) (holding : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω)
    (nonexplosive : ∀ᵐ ω ∂μ, ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite)
    (q : S → S → ℝ) (rates : ∀ j k : S, j ≠ k → Tendsto (fun h : ℝ => (P h.toNNReal j {k}).toReal / h)
        (𝓝[>] 0) (𝓝 (q j k)))
    (birth_death : ∀ j k : S, j ≠ k → (j : ℕ) + 1 ≠ (k : ℕ) → (k : ℕ) + 1 ≠ (j : ℕ) → q j k = 0)
    (stationary : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ), IdentDistrib (fun ω i => X (times i) ω)
        (fun ω i => X (times i + h) ω) μ μ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (times : Fin n → ℝ) (τ : ℝ), IdentDistrib (fun ω i => X (times i) ω)
        (fun ω i => X (τ - times i) ω) μ μ := by
  classical
  have hS_ne : Nonempty S := nonempty_of_state_space state_space; let s₀ : S := Classical.choice hS_ne
  have hpos : ∀ j : S, 0 < (μ {ω | X 0 ω = j}).toReal :=
    @stationary_pos_everywhere _ _ μ _ S hS_ne X measurable P _ markov irreducible stationary
  let mk : MarkovCtx Ω μ S := ⟨X, measurable, P, inferInstance, markov⟩
  let bd : BDCtx Ω μ S := ⟨X, measurable, P, inferInstance, markov, holding, nonexplosive, stationary, hpos⟩
  let br : BDRateCtx Ω μ S := ⟨bd, q, rates, birth_death⟩
  have hdb : ∀ (h : ℝ≥0) (j k : S), (μ {ω | X 0 ω = j}).toReal * (P h j {k}).toReal =
        (μ {ω | X 0 ω = k}).toReal * (P h k {j}).toReal := prob_detailed_balance br s₀
  intro n hn times τ; let ts : Finset ℝ := Finset.univ.image times
  have hts_ne : ts.Nonempty := ⟨times ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hts_ne).ne'
  have hm_eq' : ts.card = m + 1 := hm_eq; let e : Fin (m + 1) ↪o ℝ := ts.orderEmbOfFin hm_eq'
  let eRev : Fin (m + 1) → ℝ := fun i => τ - e (Fin.rev i); have he_mono : Monotone e := fun _ _ h => e.monotone h
  have heRev_mono : Monotone eRev := fun a b hab => by
    dsimp [eRev]; exact sub_le_sub_left (e.monotone (Fin.rev_le_rev.mpr hab)) τ
  have hpt : ∀ x : Fin (m + 1) → S, μ {ω | ∀ i : Fin (m + 1), X (e i) ω = x i} =
        μ {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = x i} := by
    intro x; have hrew : {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = x i} =
        {ω | ∀ i : Fin (m + 1), X (eRev i) ω = x (Fin.rev i)} := by
      ext ω; simp only [Set.mem_ofPred_eq, eRev]; constructor
      · intro h i; exact h (Fin.rev i)
      · intro h i; have := h (Fin.rev i); simpa [Fin.rev_rev] using this
    rw [hrew, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)]
    have hf1 := fdd_prod_formula mk m e he_mono x Set.univ MeasurableSet.univ
    have hf2 := fdd_prod_formula mk m eRev heRev_mono (fun i => x (Fin.rev i)) Set.univ MeasurableSet.univ
    simp only [Set.univ_inter] at hf1 hf2; rw [hf1, hf2]
    rw [stationary_single_prob_eq μ X measurable stationary (e 0) (x 0),
      stationary_single_prob_eq μ X measurable stationary (eRev 0) (x (Fin.rev 0))]
    have hrev0 : Fin.rev (0 : Fin (m + 1)) = Fin.last m := by ext; simp
    rw [hrev0]; let dt : Fin m → ℝ≥0 := fun i => (e i.succ - e i.castSucc).toNNReal
    have hprod_rev : (∏ i : Fin m, (P (eRev i.succ - eRev i.castSucc).toNNReal (x (Fin.rev i.castSucc))
            {x (Fin.rev i.succ)}).toReal) =
        ∏ i : Fin m, (P (dt i) (x i.succ) {x i.castSucc}).toReal := by
      refine Finset.prod_bij (fun i _ => Fin.rev i)
        (fun i _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.rev_injective hab)
        (fun b _ => ⟨Fin.rev b, Finset.mem_univ _, Fin.rev_rev b⟩)
        (fun i _ => ?_)
      have hc : Fin.rev i.castSucc = (Fin.rev i).succ := by ext; simp [Fin.val_rev]; omega
      have hs : Fin.rev i.succ = (Fin.rev i).castSucc := by ext; simp [Fin.val_rev]
      have hdt : eRev i.succ - eRev i.castSucc =
          e (Fin.rev i).succ - e (Fin.rev i).castSucc := by
        dsimp [eRev]; rw [hc, hs]; ring
      rw [hdt, hc, hs]
    rw [hprod_rev]; exact prob_rev_prod (fun s => (μ {ω | X 0 ω = s}).toReal) P hdb m dt x
  have hm_f : Measurable (fun ω (i : Fin (m + 1)) => X (e i) ω) :=
    measurable_pi_iff.mpr fun i => (measurable (e i)).measurable
  have hm_g : Measurable (fun ω (i : Fin (m + 1)) => X (τ - e i) ω) :=
    measurable_pi_iff.mpr fun i => (measurable (τ - e i)).measurable
  have hId_e : IdentDistrib (fun ω i => X (e i) ω) (fun ω i => X (τ - e i) ω) μ μ := by
    refine ⟨hm_f.aemeasurable, hm_g.aemeasurable, Measure.ext fun B _ => ?_⟩
    rw [Measure.map_apply hm_f (Set.Countable.measurableSet (Set.to_countable B)),
      Measure.map_apply hm_g (Set.Countable.measurableSet (Set.to_countable B))]
    have hB : B = ⋃ x : B, ({x.1} : Set (Fin (m + 1) → S)) := by ext y; simp
    have hset1 : ∀ x : Fin (m + 1) → S, (fun ω i => X (e i) ω) ⁻¹' {x} =
        {ω | ∀ i : Fin (m + 1), X (e i) ω = x i} := fun x => by
      ext ω; simp [funext_iff]
    have hset2 : ∀ x : Fin (m + 1) → S, (fun ω i => X (τ - e i) ω) ⁻¹' {x} =
        {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = x i} := fun x => by
      ext ω; simp [funext_iff]
    have hpre1 : (fun ω i => X (e i) ω) ⁻¹' B =
        ⋃ x : B, {ω | ∀ i : Fin (m + 1), X (e i) ω = x.1 i} := by
      conv_lhs => rw [hB]
      rw [Set.preimage_iUnion]; exact Set.iUnion_congr fun x => hset1 x.1
    have hpre2 : (fun ω i => X (τ - e i) ω) ⁻¹' B =
        ⋃ x : B, {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = x.1 i} := by
      conv_lhs => rw [hB]
      rw [Set.preimage_iUnion]; exact Set.iUnion_congr fun x => hset2 x.1
    have hd1 : Pairwise (fun a b : B => Disjoint
        {ω | ∀ i : Fin (m + 1), X (e i) ω = a.1 i}
        {ω | ∀ i : Fin (m + 1), X (e i) ω = b.1 i}) := by
      intro a b hab; rw [Set.disjoint_left]; intro ω h1 h2
      exact hab (Subtype.ext (funext fun i => (h1 i).symm.trans (h2 i)))
    have hd2 : Pairwise (fun a b : B => Disjoint
        {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = a.1 i}
        {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = b.1 i}) := by
      intro a b hab; rw [Set.disjoint_left]; intro ω h1 h2
      exact hab (Subtype.ext (funext fun i => (h1 i).symm.trans (h2 i)))
    have hm1 : ∀ x : B, MeasurableSet {ω | ∀ i : Fin (m + 1), X (e i) ω = x.1 i} := fun x => by
      rw [← hset1 x.1]; exact hm_f (measurableSet_singleton x.1)
    have hm2 : ∀ x : B, MeasurableSet {ω | ∀ i : Fin (m + 1), X (τ - e i) ω = x.1 i} := fun x => by
      rw [← hset2 x.1]; exact hm_g (measurableSet_singleton x.1)
    rw [hpre1, hpre2, measure_iUnion hd1 hm1, measure_iUnion hd2 hm2]; exact tsum_congr fun x => hpt x.1
  have hidx : ∀ j : Fin n, ∃ i : Fin (m + 1), e i = times j := fun j => by
    have : times j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin ts hm_eq']; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact this
  choose idx hidx_eq using hidx
  have hm_u : Measurable (fun v : Fin (m + 1) → S => fun j : Fin n => v (idx j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (idx j)
  have hcomp := hId_e.comp hm_u
  have heq1 : (fun v : Fin (m + 1) → S => fun j : Fin n => v (idx j)) ∘ (fun ω i => X (e i) ω) =
      fun ω j => X (times j) ω := by
    ext ω j; simp [hidx_eq j]
  have heq2 : (fun v : Fin (m + 1) → S => fun j : Fin n => v (idx j)) ∘
        (fun ω i => X (τ - e i) ω) = fun ω j => X (τ - times j) ω := by
    ext ω j; simp [hidx_eq j]
  rwa [heq1, heq2] at hcomp

end BirthDeathReversibility

/-! ## Section 2: Kolmogorov Cycle Sufficiency & Reversibility Criterion -/

section KolmogorovCycle

/-- Terminal vertex visited along path `l` starting from `u`. -/
def walkEnd {n : ℕ} (u : Fin n) : List (Fin n) → Fin n
  | [] => u
  | v :: l => walkEnd v l

/-- Forward edge-weight product along path `l` from `u`. -/
def walkFwd {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n) : List (Fin n) → ℝ
  | [] => 1
  | v :: l => A u v * walkFwd A v l

/-- Reverse edge-weight product along path `l` from `u`. -/
def walkBwd {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n) : List (Fin n) → ℝ
  | [] => 1
  | v :: l => A v u * walkBwd A v l

/-- Predicate asserting every edge along path `l` has strictly positive weight. -/
def walkAllPos {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n) : List (Fin n) → Prop
  | [] => True
  | v :: l => 0 < A u v ∧ walkAllPos A v l
private lemma walkEnd_append {n : ℕ} (u : Fin n) (p q : List (Fin n)) :
    walkEnd u (p ++ q) = walkEnd (walkEnd u p) q := by
  induction p generalizing u with | nil => rfl | cons v p ih => exact ih v
private lemma walkFwd_append {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n) (p q : List (Fin n)) :
    walkFwd A u (p ++ q) = walkFwd A u p * walkFwd A (walkEnd u p) q := by
  induction p generalizing u with
  | nil => simp [walkFwd, walkEnd]
  | cons v p ih => simp only [List.cons_append, walkFwd, walkEnd, ih v, mul_assoc]
private lemma walkBwd_append {n : ℕ} (A : Fin n → Fin n → ℝ) (u : Fin n) (p q : List (Fin n)) :
    walkBwd A u (p ++ q) = walkBwd A u p * walkBwd A (walkEnd u p) q := by
  induction p generalizing u with
  | nil => simp [walkBwd, walkEnd]
  | cons v p ih => simp only [List.cons_append, walkBwd, walkEnd, ih v, mul_assoc]
private lemma walkAllPos_append {n : ℕ} {A : Fin n → Fin n → ℝ} {u : Fin n}
    {p q : List (Fin n)} (hp : walkAllPos A u p) (hq : walkAllPos A (walkEnd u p) q) :
    walkAllPos A u (p ++ q) := by
  induction p generalizing u with | nil => exact hq | cons v p ih => exact ⟨hp.1, ih hp.2 hq⟩
private lemma walkFwd_pos {n : ℕ} {A : Fin n → Fin n → ℝ} {u : Fin n}
    {p : List (Fin n)} (hp : walkAllPos A u p) : 0 < walkFwd A u p := by
  induction p generalizing u with | nil => norm_num [walkFwd] | cons v p ih => exact mul_pos hp.1 (ih hp.2)
private lemma walkBwd_nonneg {n : ℕ} {A : Fin n → Fin n → ℝ} (hAnn : ∀ i j, 0 ≤ A i j)
    (u : Fin n) (p : List (Fin n)) : 0 ≤ walkBwd A u p := by
  induction p generalizing u with | nil => norm_num [walkBwd] | cons v p ih => exact mul_nonneg (hAnn v u) (ih v)
private lemma walk_offDiag_eq_or_zero {n : ℕ} (A Q : Fin n → Fin n → ℝ)
    (hoff : ∀ a b, a ≠ b → A a b = Q a b) (hdiag : ∀ a, A a a = 0) (u : Fin n) (l : List (Fin n)) :
    (walkFwd A u l = walkFwd Q u l ∧ walkBwd A u l = walkBwd Q u l) ∨
      (walkFwd A u l = 0 ∧ walkBwd A u l = 0) := by
  induction l generalizing u with
  | nil => left; simp [walkFwd, walkBwd]
  | cons v l ih =>
    by_cases huv : u = v
    · subst huv; right; simp [walkFwd, walkBwd, hdiag u]
    · rcases ih v with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨?_, ?_⟩ <;> simp [walkFwd, walkBwd, hoff u v huv, hoff v u (Ne.symm huv), h1, h2]
      · right; simp [walkFwd, walkBwd, h1, h2]
private def listWalk {n : ℕ} (a : Fin n) : (l : List (Fin n)) → Fin (l.length + 1) → Fin n
  | [], _ => a
  | v :: l, i => Fin.cases a (listWalk v l) i
private lemma listWalk_zero {n : ℕ} (a : Fin n) (l : List (Fin n)) : listWalk a l 0 = a := by
  cases l <;> simp [listWalk]
private lemma listWalk_prop {n : ℕ} (A : Fin n → Fin n → ℝ) (a : Fin n) (l : List (Fin n)) :
    listWalk a l (Fin.last l.length) = walkEnd a l ∧
    (∏ i : Fin l.length, A (listWalk a l i.castSucc) (listWalk a l i.succ)) = walkFwd A a l ∧
    (∏ i : Fin l.length, A (listWalk a l i.succ) (listWalk a l i.castSucc)) = walkBwd A a l := by
  induction l generalizing a with
  | nil => simp [listWalk, walkEnd, walkFwd, walkBwd]
  | cons v l ih =>
    obtain ⟨he, hf, hb⟩ := ih v
    have hlast : (Fin.last (l.length + 1)) = Fin.succ (Fin.last l.length) := (by ext; simp); refine ⟨?_, ?_, ?_⟩
    · dsimp [listWalk, List.length_cons]; rw [hlast, Fin.cases_succ]; exact he
    · change (∏ i : Fin (l.length + 1), A (Fin.cases a (listWalk v l) i.castSucc)
          (Fin.cases a (listWalk v l) i.succ)) = A a v * walkFwd A v l
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cases_zero, ← Fin.succ_castSucc, Fin.cases_succ, listWalk_zero]
      exact congrArg (A a v * ·) hf
    · change (∏ i : Fin (l.length + 1), A (Fin.cases a (listWalk v l) i.succ)
          (Fin.cases a (listWalk v l) i.castSucc)) = A v a * walkBwd A v l
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cases_zero, ← Fin.succ_castSucc, Fin.cases_succ, listWalk_zero]
      exact congrArg (A v a * ·) hb

/-- Kolmogorov cycle condition: equal forward and reverse weight products on closed walks. -/
def KolmogorovCycle {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ (u : Fin n) (c : List (Fin n)), walkEnd u c = u → walkFwd A u c = walkBwd A u c

/-- Equivalence between list-walk `KolmogorovCycle` and `Fin (m + 1)` closed walks. -/
theorem kolmogorovCycle_iff_fin {n : ℕ} (A : Fin n → Fin n → ℝ) :
    KolmogorovCycle A ↔
      ∀ (m : ℕ) (w : Fin (m + 1) → Fin n), w (Fin.last m) = w 0 →
        (∏ i : Fin m, A (w i.castSucc) (w i.succ)) =
          ∏ i : Fin m, A (w i.succ) (w i.castSucc) := by
  constructor
  · intro hK m w hc
    have hgen : ∀ (k : ℕ) (f : Fin (k + 1) → Fin n),
        let l := List.ofFn (fun i : Fin k => f i.succ)
        walkEnd (f 0) l = f (Fin.last k) ∧
        walkFwd A (f 0) l = (∏ i : Fin k, A (f i.castSucc) (f i.succ)) ∧
        walkBwd A (f 0) l = (∏ i : Fin k, A (f i.succ) (f i.castSucc)) := by
      intro k; induction k with
      | zero => intro f; simp [walkEnd, walkFwd, walkBwd]
      | succ k ih =>
        intro f; obtain ⟨he, hf, hb⟩ := ih (fun i => f i.succ)
        change walkEnd (f 0) (List.ofFn fun i : Fin (k + 1) => f i.succ) = f (Fin.last (k + 1)) ∧ _ ∧ _
        rw [List.ofFn_succ, walkEnd, walkFwd, walkBwd, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        have he' : walkEnd (f 1) (List.ofFn fun i : Fin k => f i.succ.succ) = f (Fin.last (k + 1)) := by
          simpa [Fin.succ_zero_eq_one, Fin.succ_last] using he
        refine ⟨he', congrArg (A (f 0) (f 1) * ·) (by simpa [← Fin.succ_castSucc] using hf),
          congrArg (A (f 1) (f 0) * ·) (by simpa [← Fin.succ_castSucc] using hb)⟩
    obtain ⟨he, hf, hb⟩ := hgen m w; rw [← hf, ← hb]; exact hK (w 0) _ (he.trans hc)
  · intro hF u c hc
    obtain ⟨he, hf, hb⟩ := listWalk_prop A u c; rw [← hf, ← hb]
    exact hF c.length (listWalk u c) (by rw [listWalk_zero]; exact he.trans hc)
private lemma kolmogorov_cycle_potential {n : ℕ} [NeZero n] (A : Fin n → Fin n → ℝ)
    (hAnn : ∀ i j, 0 ≤ A i j) (hirr : ∀ i j, ∃ l : List (Fin n), walkEnd i l = j ∧ walkAllPos A i l)
    (hK : KolmogorovCycle A) :
    ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ ∀ i j, π i * A i j = π j * A j i := by
  have hpos_sym : ∀ i j, 0 < A i j → 0 < A j i := by
    intro i j hij; obtain ⟨r, hr_end, hr_pos⟩ := hirr j i
    have hcyc := hK i (j :: r) (by simpa [walkEnd] using hr_end); simp only [walkFwd, walkBwd] at hcyc
    have hfwd : 0 < A i j * walkFwd A j r := mul_pos hij (walkFwd_pos hr_pos); have hrev_nn := walkBwd_nonneg hAnn j r
    by_contra hle; have h0 : A j i = 0 := le_antisymm (not_lt.mp hle) (hAnn j i); rw [h0, zero_mul] at hcyc; linarith
  have hpath_inv : ∀ {a b : Fin n} {p q : List (Fin n)},
      walkEnd a p = b → walkAllPos A a p → walkEnd a q = b → walkAllPos A a q →
      walkFwd A a p * walkBwd A a q = walkBwd A a p * walkFwd A a q := by
    intro a b p q hpe hpp hqe hqp; obtain ⟨r, hr_end, hr_pos⟩ := hirr b a
    have hc1 := hK a (p ++ r) (by rw [walkEnd_append, hpe]; exact hr_end)
    have hc2 := hK a (q ++ r) (by rw [walkEnd_append, hqe]; exact hr_end)
    rw [walkFwd_append, walkBwd_append, hpe] at hc1; rw [walkFwd_append, walkBwd_append, hqe] at hc2
    have hfr : 0 < walkFwd A b r := walkFwd_pos hr_pos; have hbr : 0 < walkBwd A b r := by
      have htot : 0 < walkBwd A a p * walkBwd A b r := by rw [← hc1]; exact mul_pos (walkFwd_pos hpp) hfr
      rcases lt_or_eq_of_le (walkBwd_nonneg hAnn b r) with h | h
      · exact h
      · rw [← h, mul_zero] at htot; linarith
    have heq : (walkFwd A a p * walkFwd A b r) * (walkBwd A a q * walkBwd A b r) =
        (walkBwd A a p * walkBwd A b r) * (walkFwd A a q * walkFwd A b r) := by rw [hc1, ← hc2]
    exact mul_right_cancel₀ (mul_pos hfr hbr).ne' (by linarith [heq])
  choose p₀ hp₀_end hp₀_pos using fun j : Fin n => hirr 0 j
  have hrev_pos : ∀ {a : Fin n} {p : List (Fin n)}, walkAllPos A a p → 0 < walkBwd A a p := by
    intro a p hp; induction p generalizing a with
    | nil => norm_num [walkBwd] | cons v p ih => exact mul_pos (hpos_sym a v hp.1) (ih hp.2)
  let w : Fin n → ℝ := fun j => walkFwd A 0 (p₀ j) / walkBwd A 0 (p₀ j)
  have hw_pos : ∀ j, 0 < w j := fun j => div_pos (walkFwd_pos (hp₀_pos j)) (hrev_pos (hp₀_pos j))
  let Z : ℝ := ∑ j : Fin n, w j; have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ => hw_pos j) ⟨0, Finset.mem_univ _⟩
  refine ⟨fun j => w j / Z, fun j => div_pos (hw_pos j) hZ_pos,
    by rw [← Finset.sum_div, div_self hZ_pos.ne'], fun i j => ?_⟩
  by_cases hij : 0 < A i j
  · have h_end : walkEnd 0 (p₀ i ++ [j]) = j := by rw [walkEnd_append, hp₀_end i]; rfl
    have h_pos : walkAllPos A 0 (p₀ i ++ [j]) :=
      walkAllPos_append (hp₀_pos i) (by rw [hp₀_end i]; exact ⟨hij, trivial⟩)
    have hpinv := hpath_inv h_end h_pos (hp₀_end j) (hp₀_pos j)
    rw [walkFwd_append, walkBwd_append, hp₀_end i] at hpinv; simp only [walkFwd, walkBwd, mul_one] at hpinv
    have hrel : w i * A i j = w j * A j i := by
      dsimp [w]; field_simp [(hrev_pos (hp₀_pos i)).ne', (hrev_pos (hp₀_pos j)).ne']; linarith [hpinv]
    calc (w i / Z) * A i j = (w i * A i j) / Z := by ring
      _ = (w j * A j i) / Z := by rw [hrel]
      _ = (w j / Z) * A j i := by ring
  · have h0ij : A i j = 0 := le_antisymm (not_lt.mp hij) (hAnn i j)
    have h0ji : A j i = 0 := by by_contra hne; exact hij (hpos_sym j i (lt_of_le_of_ne (hAnn j i) (Ne.symm hne)))
    simp [h0ij, h0ji]

/-- Irreducible finite-state discrete-time Markov chain with transition matrix `P`. -/
structure FiniteDTMC (n : ℕ) where
  P : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j : Fin n, P i j = 1
  irr : ∀ i j, ∃ l : List (Fin n), walkEnd i l = j ∧ walkAllPos P i l

/-- Detailed balance reversibility of a distribution `π > 0` for a `FiniteDTMC`. -/
def IsReversibleDTMC {n : ℕ} (M : FiniteDTMC n) (π : Fin n → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ ∀ i j, π i * M.P i j = π j * M.P j i

/-- Any reversible distribution for a `FiniteDTMC` is stationary. -/
theorem IsReversibleDTMC.stationary {n : ℕ} {M : FiniteDTMC n} {π : Fin n → ℝ}
    (hrev : IsReversibleDTMC M π) (j : Fin n) : ∑ i : Fin n, π i * M.P i j = π j := by
  calc ∑ i : Fin n, π i * M.P i j = ∑ i : Fin n, π j * M.P j i :=
        Finset.sum_congr rfl fun i _ => hrev.2.2 i j
    _ = π j * ∑ i : Fin n, M.P j i := (Finset.mul_sum _ _ _).symm
    _ = π j := by rw [M.row_sum j, mul_one]

/-- **Kolmogorov Cycle Reversibility Criterion for Finite DTMCs:** Closes `facebookresearch/atlas-lean`
`MathlibExt/Probability/KolmogorovCycleNecessity.lean` with full necessity and sufficiency. -/
theorem dtmc_reversible_iff_kolmogorov_cycle {n : ℕ} [NeZero n] (M : FiniteDTMC n) :
    (∃ π, IsReversibleDTMC M π) ↔ KolmogorovCycle M.P := by
  constructor
  · rintro ⟨π, hπ_pos, _, hdb⟩ u c hc
    have hstep : ∀ (a : Fin n) (l : List (Fin n)),
        π a * walkFwd M.P a l = π (walkEnd a l) * walkBwd M.P a l := by
      intro a l; induction l generalizing a with
      | nil => simp [walkFwd, walkBwd, walkEnd]
      | cons v l ih =>
        dsimp [walkFwd, walkBwd, walkEnd]
        calc π a * (M.P a v * walkFwd M.P v l) = (π a * M.P a v) * walkFwd M.P v l := by ring
          _ = (π v * M.P v a) * walkFwd M.P v l := by rw [hdb a v]
          _ = M.P v a * (π v * walkFwd M.P v l) := by ring
          _ = M.P v a * (π (walkEnd v l) * walkBwd M.P v l) := by rw [ih v]
          _ = π (walkEnd v l) * (M.P v a * walkBwd M.P v l) := by ring
    have h0 := hstep u c; rw [hc] at h0; exact mul_left_cancel₀ (hπ_pos u).ne' h0
  · exact kolmogorov_cycle_potential M.P M.nonneg M.irr

/-- Irreducible finite-state continuous-time conservative rate generator `Q`. -/
structure FiniteRateMatrix (n : ℕ) where
  Q : Fin n → Fin n → ℝ
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j
  diag_eq : ∀ i, Q i i = -∑ j ∈ Finset.univ.erase i, Q i j
  irr : ∀ i j, ∃ l : List (Fin n),
    walkEnd i l = j ∧ walkAllPos (fun a b => if a = b then 0 else Q a b) i l

/-- Every row of a conservative `FiniteRateMatrix` sums to zero. -/
theorem FiniteRateMatrix.row_sum_zero {n : ℕ} (R : FiniteRateMatrix n) (i : Fin n) :
    ∑ j : Fin n, R.Q i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (R.Q i) (Finset.mem_univ i), R.diag_eq i]; ring

/-- Detailed balance reversibility of a distribution `π > 0` for a `FiniteRateMatrix`. -/
def IsReversibleRate {n : ℕ} (R : FiniteRateMatrix n) (π : Fin n → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ ∀ i j, π i * R.Q i j = π j * R.Q j i

/-- Any reversible distribution for a `FiniteRateMatrix` is stationary (`π Q = 0`). -/
theorem IsReversibleRate.stationary {n : ℕ} {R : FiniteRateMatrix n} {π : Fin n → ℝ}
    (hrev : IsReversibleRate R π) (j : Fin n) : ∑ i : Fin n, π i * R.Q i j = 0 := by
  calc ∑ i : Fin n, π i * R.Q i j = ∑ i : Fin n, π j * R.Q j i :=
        Finset.sum_congr rfl fun i _ => hrev.2.2 i j
    _ = π j * ∑ i : Fin n, R.Q j i := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [R.row_sum_zero j, mul_zero]

/-- **Kolmogorov Cycle Reversibility Criterion for Continuous-Time Generators:** An irreducible
conservative generator `Q` admits a reversible equilibrium `π` iff `KolmogorovCycle Q` holds. -/
theorem rateMatrix_reversible_iff_kolmogorov_cycle {n : ℕ} [NeZero n] (R : FiniteRateMatrix n) :
    (∃ π, IsReversibleRate R π) ↔ KolmogorovCycle R.Q := by
  let A : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else R.Q a b; have hAnn : ∀ i j, 0 ≤ A i j := fun i j => by
    dsimp [A]; split_ifs with hij; exact le_rfl; exact R.offDiag_nonneg i j hij
  constructor
  · rintro ⟨π, hπ_pos, _, hdb⟩ u c hc
    have hstep : ∀ (a : Fin n) (l : List (Fin n)),
        π a * walkFwd R.Q a l = π (walkEnd a l) * walkBwd R.Q a l := by
      intro a l; induction l generalizing a with
      | nil => simp [walkFwd, walkBwd, walkEnd]
      | cons v l ih =>
        dsimp [walkFwd, walkBwd, walkEnd]
        calc π a * (R.Q a v * walkFwd R.Q v l) = (π a * R.Q a v) * walkFwd R.Q v l := by ring
          _ = (π v * R.Q v a) * walkFwd R.Q v l := by rw [hdb a v]
          _ = R.Q v a * (π v * walkFwd R.Q v l) := by ring
          _ = R.Q v a * (π (walkEnd v l) * walkBwd R.Q v l) := by rw [ih v]
          _ = π (walkEnd v l) * (R.Q v a * walkBwd R.Q v l) := by ring
    have h0 := hstep u c; rw [hc] at h0; exact mul_left_cancel₀ (hπ_pos u).ne' h0
  · intro hK
    have hKA : KolmogorovCycle A := fun u c hc => by
      have h1 : ∀ a b, a ≠ b → A a b = R.Q a b := fun a b h => by dsimp [A]; simp [h]
      have h2 : ∀ a, A a a = 0 := fun a => by dsimp [A]; simp
      rcases walk_offDiag_eq_or_zero A R.Q h1 h2 u c with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr, hK u c hc]
      · rw [hl, hr]
    obtain ⟨π, hpos, hsum, hdb⟩ := kolmogorov_cycle_potential A hAnn R.irr hKA; refine ⟨π, hpos, hsum, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; rfl
    · have h := hdb i j; dsimp [A] at h; simpa [hij, Ne.symm hij] using h

end KolmogorovCycle

/-! ## Section 3: Burke '56 Output Theorem & Reich '57 Tandem Independence -/

section Burke56AndReich57

/-- Parameters `(c, λ, μ)` of a stable `M/M/s` queue (`λ < c μ`). -/
structure MMsParams where
  c : ℕ
  hc : 0 < c
  lam : ℝ
  μ : ℝ
  hlam : 0 < lam
  hμ : 0 < μ
  hstab : lam < (c : ℝ) * μ

/-- `M/M/s` death rate departing state `n + 1`: `min (n + 1) c * μ`. -/
def mmsDeath (p : MMsParams) (n : ℕ) : ℝ := ((min (n + 1) p.c : ℕ) : ℝ) * p.μ
private lemma mmsDeath_pos (p : MMsParams) (n : ℕ) : 0 < mmsDeath p n := by
  have hm : 0 < min (n + 1) p.c := lt_min (Nat.succ_pos n) p.hc; exact mul_pos (Nat.cast_pos.mpr hm) p.hμ

/-- Unnormalized `M/M/s` birth–death detailed-balance weights `w(n)`. -/
noncomputable def mmsWeight (p : MMsParams) : ℕ → ℝ
  | 0 => 1
  | n + 1 => mmsWeight p n * (p.lam / mmsDeath p n)
private lemma mmsWeight_pos (p : MMsParams) (n : ℕ) : 0 < mmsWeight p n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih (div_pos p.hlam (mmsDeath_pos p n))
private lemma mmsWeight_detailed_balance (p : MMsParams) (n : ℕ) :
    mmsWeight p n * p.lam = mmsWeight p (n + 1) * mmsDeath p n := by
  dsimp [mmsWeight]; field_simp [(mmsDeath_pos p n).ne']
private lemma mmsWeight_tail_le (p : MMsParams) (k : ℕ) :
    mmsWeight p (p.c + k) ≤ mmsWeight p p.c * (p.lam / ((p.c : ℝ) * p.μ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmin : min (p.c + k + 1) p.c = p.c := Nat.min_eq_right (by omega)
    have hd : mmsDeath p (p.c + k) = (p.c : ℝ) * p.μ := by simp [mmsDeath, hmin]
    rw [show p.c + (k + 1) = (p.c + k) + 1 by omega, mmsWeight, hd, pow_succ]
    have hnn : 0 ≤ p.lam / ((p.c : ℝ) * p.μ) := div_nonneg p.hlam.le (mul_nonneg (Nat.cast_nonneg _) p.hμ.le)
    calc mmsWeight p (p.c + k) * (p.lam / ((p.c : ℝ) * p.μ))
        ≤ (mmsWeight p p.c * (p.lam / ((p.c : ℝ) * p.μ)) ^ k) * (p.lam / ((p.c : ℝ) * p.μ)) :=
          mul_le_mul_of_nonneg_right ih hnn
      _ = mmsWeight p p.c * ((p.lam / ((p.c : ℝ) * p.μ)) ^ k * (p.lam / ((p.c : ℝ) * p.μ))) := by ring

/-- Geometric-tail summability of the unnormalized `M/M/s` weights. -/
lemma mmsWeight_summable (p : MMsParams) : Summable (mmsWeight p) := by
  let r : ℝ := p.lam / ((p.c : ℝ) * p.μ)
  have hr_nn : 0 ≤ r := div_nonneg p.hlam.le (mul_nonneg (Nat.cast_nonneg p.c) p.hμ.le)
  have hr_lt : r < 1 := (div_lt_one (mul_pos (Nat.cast_pos.mpr p.hc) p.hμ)).mpr p.hstab
  have hshift : Summable (fun k : ℕ => mmsWeight p (k + p.c)) :=
    Summable.of_nonneg_of_le (fun k => (mmsWeight_pos p (k + p.c)).le)
      (fun k => by simpa [add_comm] using mmsWeight_tail_le p k)
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (mmsWeight p p.c))
  exact (summable_nat_add_iff p.c).mp hshift

/-- Normalized stationary distribution `π(n)` of the stable `M/M/s` queue. -/
noncomputable def mmsEq (p : MMsParams) (n : ℕ) : ℝ := mmsWeight p n / ∑' m, mmsWeight p m

/-- Strict positivity of the stationary `M/M/s` distribution everywhere. -/
lemma mmsEq_pos (p : MMsParams) (n : ℕ) : 0 < mmsEq p n := by
  have hZ : 0 < ∑' m, mmsWeight p m :=
    (mmsWeight_summable p).tsum_pos (fun m => (mmsWeight_pos p m).le) 0 (mmsWeight_pos p 0)
  exact div_pos (mmsWeight_pos p n) hZ

/-- The stationary `M/M/s` probabilities sum to `1` over `ℕ`. -/
theorem mmsEq_hasSum_one (p : MMsParams) : HasSum (mmsEq p) 1 := by
  have hZ : 0 < ∑' m, mmsWeight p m :=
    (mmsWeight_summable p).tsum_pos (fun m => (mmsWeight_pos p m).le) 0 (mmsWeight_pos p 0)
  have hsum := (mmsWeight_summable p).hasSum.mul_right (∑' m, mmsWeight p m)⁻¹; rw [mul_inv_cancel₀ hZ.ne'] at hsum
  exact hsum.congr_fun fun n => by dsimp [mmsEq]; ring

/-- Exact `M/M/s` detailed balance `π(n) λ = π(n + 1) mmsDeath(n)`. -/
theorem mmsEq_detailed_balance (p : MMsParams) (n : ℕ) :
    mmsEq p n * p.lam = mmsEq p (n + 1) * mmsDeath p n := by
  dsimp [mmsEq]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mmsWeight_detailed_balance]

/-- Total equilibrium departure flux equals arrival rate `λ`. -/
theorem mmsEq_departure_flux (p : MMsParams) :
    HasSum (fun n : ℕ => mmsEq p (n + 1) * mmsDeath p n) p.lam := by
  have h : (fun n : ℕ => mmsEq p (n + 1) * mmsDeath p n) = fun n => mmsEq p n * p.lam := by
    ext n; exact (mmsEq_detailed_balance p n).symm
  rw [h]; simpa using (mmsEq_hasSum_one p).mul_right p.lam

/-- Generator rates `q(j, k)` for an `M/M/s` birth–death chain (`λ` up, `mmsDeath p k` down). -/
def mmsGenRate (p : MMsParams) (j k : (Set.univ : Set ℕ)) : ℝ :=
  if (k : ℕ) = (j : ℕ) + 1 then p.lam else if (j : ℕ) = (k : ℕ) + 1 then mmsDeath p k.1 else 0

/-- **`Burke '56` `M/M/s` Continuous-Time Reversibility (`burke_1956_mms_time_reversible`):**
Instantiates `stationary_birth_death_reversible` on `Set.univ` for any stationary
right-continuous non-explosive `M/M/s` Markov process governed by `mmsGenRate p`. -/
theorem burke_1956_mms_time_reversible (p : MMsParams) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ → Ω → (Set.univ : Set ℕ))
    (hmeas : ∀ t, StronglyMeasurable (X t))
    (P : ℝ≥0 → Kernel (Set.univ : Set ℕ) (Set.univ : Set ℕ)) [∀ h, IsMarkovKernel (P h)]
    (hmarkov : ∀ (t : ℝ) (h : ℝ≥0) (k : (Set.univ : Set ℕ)),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural X hmeas t] =ᵐ[μ]
        fun ω => (P h (X t ω) {k}).toReal)
    (hirred : ∀ j k : (Set.univ : Set ℕ), ∃ h : ℝ≥0, 0 < h ∧ 0 < P h j {k})
    (hhold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω)
    (hnonexpl : ∀ᵐ ω ∂μ, ∀ a b : ℝ, {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite)
    (hrate : ∀ j k : (Set.univ : Set ℕ), j ≠ k →
      Tendsto (fun h : ℝ => (P h.toNNReal j {k}).toReal / h) (𝓝[>] 0) (𝓝 (mmsGenRate p j k)))
    (hstat : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
      IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (times i + h) ω) μ μ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (times : Fin n → ℝ) (τ : ℝ),
      IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (τ - times i) ω) μ μ :=
  stationary_birth_death_reversible Set.univ (Or.inl rfl) μ X hmeas P hmarkov hirred
    hhold hnonexpl (mmsGenRate p) hrate
    (fun j k _ hj hk => by simp [mmsGenRate, hj.symm, hk.symm]) hstat

/-- **Burke (1956) Departure Poisson Invariance & Past-Departure Independence:**
Stationary `M/M/s` equilibrium has departure flux `λ` matching arrival flux, and reversed-time
arrival independence forces past departures on `[0, t]` to factor independently from `Q(t)` with
exact `Poisson(λ t)` marginals. -/
theorem burke_1956_departure_poisson_and_past_indep (p : MMsParams)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q D_dep : Ω → ℕ) (hQm : Measurable Q) (hDm : Measurable D_dep) (t : ℝ) (ht : 0 ≤ t)
    (h_past_indep : ∀ k m : ℕ, μ {ω | Q ω = k ∧ D_dep ω = m} =
      μ {ω | Q ω = k} * ENNReal.ofReal (Real.exp (-p.lam * t) * (p.lam * t) ^ m / (m.factorial : ℝ))) :
    HasSum (fun n : ℕ => mmsEq p (n + 1) * mmsDeath p n) p.lam ∧
    (∀ m : ℕ, (μ {ω | D_dep ω = m}).toReal = Real.exp (-p.lam * t) * (p.lam * t) ^ m / (m.factorial : ℝ)) ∧
    (∀ k m : ℕ, (μ {ω | Q ω = k ∧ D_dep ω = m}).toReal =
      (μ {ω | Q ω = k}).toReal * (μ {ω | D_dep ω = m}).toReal) := by
  have hQ_sum : (∑' k : ℕ, μ {ω | Q ω = k}) = 1 := by
    have hd : Pairwise (fun a b : ℕ => Disjoint {ω | Q ω = a} {ω | Q ω = b}) :=
      fun a b hab => Set.disjoint_left.mpr fun ω ha hb => hab (ha.symm.trans hb)
    have hu : (⋃ k : ℕ, {ω | Q ω = k}) = Set.univ := by ext ω; simp
    rw [← measure_iUnion hd (fun k => hQm (measurableSet_singleton k)), hu, measure_univ]
  have hmD : ∀ m : ℕ, μ {ω | D_dep ω = m} =
      ENNReal.ofReal (Real.exp (-p.lam * t) * (p.lam * t) ^ m / (m.factorial : ℝ)) := by
    intro m; have h_eq : {ω | D_dep ω = m} = ⋃ k : ℕ, {ω | Q ω = k ∧ D_dep ω = m} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨fun hm => ⟨Q ω, rfl, hm⟩, fun ⟨_, _, hm⟩ => hm⟩
    have hd : Pairwise (fun a b : ℕ =>
        Disjoint {ω | Q ω = a ∧ D_dep ω = m} {ω | Q ω = b ∧ D_dep ω = m}) :=
      fun a b hab => Set.disjoint_left.mpr fun ω ha hb => hab (ha.1.symm.trans hb.1)
    have hmeas : ∀ k : ℕ, MeasurableSet {ω | Q ω = k ∧ D_dep ω = m} := fun k =>
      (hQm (measurableSet_singleton k)).inter (hDm (measurableSet_singleton m))
    rw [h_eq, measure_iUnion hd hmeas]; simp_rw [h_past_indep]; rw [ENNReal.tsum_mul_right, hQ_sum, one_mul]
  refine ⟨mmsEq_departure_flux p, fun m => ?_, fun k m => ?_⟩
  · have hnn : 0 ≤ Real.exp (-p.lam * t) * (p.lam * t) ^ m / (m.factorial : ℝ) :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg p.hlam.le ht) m)) (Nat.cast_nonneg _)
    rw [hmD m, ENNReal.toReal_ofReal hnn]
  · rw [h_past_indep k m, hmD m, ENNReal.toReal_mul]

/-- Two-stage `M/M/1` tandem product-form stationary probabilities. -/
noncomputable def tandemJointEq (lam μ₁ μ₂ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  ((1 - lam / μ₁) * (lam / μ₁) ^ n₁) * ((1 - lam / μ₂) * (lam / μ₂) ^ n₂)
private lemma geom_pmf_ennreal_tsum_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal ((1 - r) * r ^ n)) = 1 := by
  have hs := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hr1.ne')] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0 n)) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

/-- **Reich (1957) Tandem Queue Product Equilibrium & Sojourn Laplace-Transform Independence:**
For a two-stage `M/M/1 → M/M/1` tandem queue (`0 < λ < μ₁, μ₂`), proves normalized joint product
equilibrium (`HasSum _ 1`), tandem global balance, and exact sojourn Laplace-transform factorization. -/
theorem reich_1957_tandem_product_and_sojourn {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (h₁ : lam < μ₁) (h₂ : lam < μ₂) :
    HasSum (fun p : ℕ × ℕ => tandemJointEq lam μ₁ μ₂ p.1 p.2) 1 ∧
    (∀ n₁ n₂ : ℕ,
      (lam + (if 0 < n₁ then μ₁ else 0) + (if 0 < n₂ then μ₂ else 0)) *
          tandemJointEq lam μ₁ μ₂ n₁ n₂ =
        (if 0 < n₁ then lam * tandemJointEq lam μ₁ μ₂ (n₁ - 1) n₂ else 0) +
          (if 0 < n₂ then μ₁ * tandemJointEq lam μ₁ μ₂ (n₁ + 1) (n₂ - 1) else 0) +
          μ₂ * tandemJointEq lam μ₁ μ₂ n₁ (n₂ + 1)) ∧
    (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
      (∫ z in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Real.exp (-s₁ * z.1 - s₂ * z.2) *
          ((μ₁ - lam) * Real.exp (-(μ₁ - lam) * z.1) * ((μ₂ - lam) * Real.exp (-(μ₂ - lam) * z.2)))) =
        ((μ₁ - lam) / (μ₁ - lam + s₁)) * ((μ₂ - lam) / (μ₂ - lam + s₂))) := by
  have hμ₁ : 0 < μ₁ := lt_trans hlam h₁; have hμ₂ : 0 < μ₂ := lt_trans hlam h₂
  let ρ₁ := lam / μ₁; let ρ₂ := lam / μ₂; have hρ₁_nn : 0 ≤ ρ₁ := div_nonneg hlam.le hμ₁.le
  have hρ₁_lt : ρ₁ < 1 := (div_lt_one hμ₁).mpr h₁; have hρ₂_nn : 0 ≤ ρ₂ := div_nonneg hlam.le hμ₂.le
  have hρ₂_lt : ρ₂ < 1 := (div_lt_one hμ₂).mpr h₂; refine ⟨?_, fun n₁ n₂ => ?_, fun s₁ s₂ hs₁ hs₂ => ?_⟩
  · have h1 : (∑' n : ℕ, ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ n)) = 1 := by
      have hs := (hasSum_geometric_of_lt_one hρ₁_nn hρ₁_lt).mul_left (1 - ρ₁)
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr hρ₁_lt.ne')] at hs; rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (sub_nonneg.mpr hρ₁_lt.le) (pow_nonneg hρ₁_nn n)) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
    have h2 : (∑' n : ℕ, ENNReal.ofReal ((1 - ρ₂) * ρ₂ ^ n)) = 1 := by
      have hs := (hasSum_geometric_of_lt_one hρ₂_nn hρ₂_lt).mul_left (1 - ρ₂)
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr hρ₂_lt.ne')] at hs; rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (sub_nonneg.mpr hρ₂_lt.le) (pow_nonneg hρ₂_nn n)) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
    have hprod : (∑' p : ℕ × ℕ, ENNReal.ofReal (tandemJointEq lam μ₁ μ₂ p.1 p.2)) = 1 := by
      have heq : (fun p : ℕ × ℕ => ENNReal.ofReal (tandemJointEq lam μ₁ μ₂ p.1 p.2)) =
          fun p => ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ p.1) * ENNReal.ofReal ((1 - ρ₂) * ρ₂ ^ p.2) := by
        ext p; dsimp [tandemJointEq]
        rw [ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hρ₁_lt.le) (pow_nonneg hρ₁_nn p.1))]
      rw [heq, ENNReal.tsum_prod (f := fun a b => ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ a) *
        ENNReal.ofReal ((1 - ρ₂) * ρ₂ ^ b))]
      simp_rw [ENNReal.tsum_mul_left, h2, mul_one, h1]
    have hto := ENNReal.hasSum_toReal (by rw [hprod]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hprod, ENNReal.toReal_one] at hto
    exact hto.congr_fun fun p => (ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hρ₁_lt.le) (pow_nonneg hρ₁_nn p.1))
      (mul_nonneg (sub_nonneg.mpr hρ₂_lt.le) (pow_nonneg hρ₂_nn p.2)))).symm
  · dsimp [tandemJointEq]
    cases n₁ <;> cases n₂ <;>
      simp only [Nat.succ_pos, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ] <;>
      field_simp [hμ₁.ne', hμ₂.ne'] <;> ring
  · have hr₁ : 0 < μ₁ - lam := sub_pos.mpr h₁
    have hr₂ : 0 < μ₂ - lam := sub_pos.mpr h₂
    have hint1 : (∫ x in Set.Ioi (0 : ℝ), (μ₁ - lam) * Real.exp (-(μ₁ - lam + s₁) * x)) =
        (μ₁ - lam) / (μ₁ - lam + s₁) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(μ₁ - lam + s₁) < 0) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [(by linarith : μ₁ - lam + s₁ ≠ 0)]
    have hint2 : (∫ y in Set.Ioi (0 : ℝ), (μ₂ - lam) * Real.exp (-(μ₂ - lam + s₂) * y)) =
        (μ₂ - lam) / (μ₂ - lam + s₂) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(μ₂ - lam + s₂) < 0) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [(by linarith : μ₂ - lam + s₂ ≠ 0)]
    let f1 : ℝ → ℝ := fun x => (μ₁ - lam) * Real.exp (-(μ₁ - lam + s₁) * x)
    let f2 : ℝ → ℝ := fun y => (μ₂ - lam) * Real.exp (-(μ₂ - lam + s₂) * y)
    have hcongr : (fun z : ℝ × ℝ => Real.exp (-s₁ * z.1 - s₂ * z.2) *
          ((μ₁ - lam) * Real.exp (-(μ₁ - lam) * z.1) * ((μ₂ - lam) * Real.exp (-(μ₂ - lam) * z.2)))) =
        fun z => f1 z.1 * f2 z.2 := by
      ext z; dsimp [f1, f2]
      calc Real.exp (-s₁ * z.1 - s₂ * z.2) *
              ((μ₁ - lam) * Real.exp (-(μ₁ - lam) * z.1) *
            ((μ₂ - lam) * Real.exp (-(μ₂ - lam) * z.2)))
          = (μ₁ - lam) * (μ₂ - lam) *
              (Real.exp (-s₁ * z.1 - s₂ * z.2) * Real.exp (-(μ₁ - lam) * z.1) * Real.exp (-(μ₂ - lam) * z.2)) := by ring
        _ = (μ₁ - lam) * (μ₂ - lam) *
              Real.exp ((-s₁ * z.1 - s₂ * z.2) + -(μ₁ - lam) * z.1 + -(μ₂ - lam) * z.2) := by
            rw [Real.exp_add, Real.exp_add]
        _ = (μ₁ - lam) * (μ₂ - lam) *
              Real.exp (-(μ₁ - lam + s₁) * z.1 + -(μ₂ - lam + s₂) * z.2) := by congr 2; ring
        _ = _ := by rw [Real.exp_add]; ring
    rw [hcongr, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod_mul f1 f2 (Set.Ioi 0) (Set.Ioi 0), hint1, hint2]

/-- **`M/D/1` Interdeparture Support Breakdown vs. Poisson:**
Any deterministic service time `0 < d` forces zero mass on `(0, d)` (`d ≤ τ`), whereas a
rate-`λ > 0` exponential interdeparture law assigns `1 - exp (-λ d) > 0` to `(0, d)`. -/
theorem md1_interdeparture_not_poisson {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → ℝ) (hdet : ∀ ω, d ≤ τ ω) :
    μ {ω | 0 < τ ω ∧ τ ω < d} = 0 ∧
    (∫ x in (0 : ℝ)..d, lam * Real.exp (-lam * x)) = 1 - Real.exp (-lam * d) ∧
    0 < 1 - Real.exp (-lam * d) := by
  have hempty : {ω | 0 < τ ω ∧ τ ω < d} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _; exact not_lt_of_ge (hdet ω)
  have hint : (∫ x in (0 : ℝ)..d, lam * Real.exp (-lam * x)) = 1 - Real.exp (-lam * d) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) d,
        HasDerivAt (fun t => -Real.exp (-lam * t)) (lam * Real.exp (-lam * x)) x := fun x _ => by
      refine ((((hasDerivAt_id x).const_mul (-lam)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).exp.neg).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))) 0 d)]
    simp; ring
  exact ⟨by rw [hempty, measure_empty], hint, sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))⟩

end Burke56AndReich57

/-! ## Section 4: Jackson '57/'63 Open Networks with Feedback & Adjoint Routing -/

section Jackson57And63

/-- Subcritical `M`-station open Jackson queueing network with feedback routing `P`. -/
structure OpenJacksonNet (M : ℕ) where
  γ : Fin M → ℝ
  P : Fin M → Fin M → ℝ
  μ : Fin M → ℝ
  θ : ℝ
  hγ_nn : ∀ i, 0 ≤ γ i
  hP_nn : ∀ i j, 0 ≤ P i j
  hθ_nn : 0 ≤ θ
  hθ_lt : θ < 1
  hP_row : ∀ i, ∑ j : Fin M, P i j ≤ θ
  hμ_pos : ∀ i, 0 < μ i

/-- Matrix-transpose vector action `(Pᵀ v)_j = ∑_i P(i, j) v_i`. -/
def matTransMulVec {M : ℕ} (P : Fin M → Fin M → ℝ) (v : Fin M → ℝ) (j : Fin M) : ℝ := ∑ i : Fin M, P i j * v i

/-- `k`-th Neumann iterate `(Pᵀ)^k v`. -/
def matTransIter {M : ℕ} (P : Fin M → Fin M → ℝ) (v : Fin M → ℝ) : ℕ → Fin M → ℝ
  | 0 => v
  | k + 1 => matTransMulVec P (matTransIter P v k)
private lemma matTransIter_nonneg {M : ℕ} {P : Fin M → Fin M → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) (k : ℕ) (j : Fin M) : 0 ≤ matTransIter P v k j := by
  induction k generalizing j with
  | zero => exact hv j
  | succ k ih => dsimp [matTransIter, matTransMulVec]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i j) (ih i)
private lemma matTransMulVec_l1_le {M : ℕ} {P : Fin M → Fin M → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {θ : ℝ} (hrow : ∀ i, ∑ j : Fin M, P i j ≤ θ) (v : Fin M → ℝ) :
    (∑ j : Fin M, |matTransMulVec P v j|) ≤ θ * ∑ i : Fin M, |v i| := by
  calc ∑ j : Fin M, |∑ i : Fin M, P i j * v i|
      ≤ ∑ j : Fin M, ∑ i : Fin M, P i j * |v i| := Finset.sum_le_sum fun j _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hP i j)]
    _ = ∑ i : Fin M, |v i| * ∑ j : Fin M, P i j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin M, |v i| * θ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    _ = θ * ∑ i : Fin M, |v i| := by rw [← Finset.sum_mul, mul_comm]
private lemma matTransIter_l1_le {M : ℕ} {P : Fin M → Fin M → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {θ : ℝ} (hθ : 0 ≤ θ) (hrow : ∀ i, ∑ j : Fin M, P i j ≤ θ) (v : Fin M → ℝ) (k : ℕ) :
    (∑ j : Fin M, |matTransIter P v k j|) ≤ θ ^ k * ∑ i : Fin M, |v i| := by
  induction k with
  | zero => simp [matTransIter]
  | succ k ih =>
    calc ∑ j : Fin M, |matTransMulVec P (matTransIter P v k) j|
        ≤ θ * ∑ i : Fin M, |matTransIter P v k i| := matTransMulVec_l1_le hP hrow _
      _ ≤ θ * (θ ^ k * ∑ i : Fin M, |v i|) := mul_le_mul_of_nonneg_left ih hθ
      _ = θ ^ (k + 1) * ∑ i : Fin M, |v i| := by rw [pow_succ']; ring

/-- Neumann series traffic solution `λ = ∑' k, (Pᵀ)^k γ`. -/
noncomputable def neumannTraffic {M : ℕ} (net : OpenJacksonNet M) (j : Fin M) : ℝ :=
  ∑' k : ℕ, matTransIter net.P net.γ k j

/-- **Jackson (1957/1963) Traffic Equation Existence & Uniqueness via Neumann Series:**
`λ = ∑' k, (Pᵀ)^k γ` converges geometrically, is nonnegative, solves `λ = γ + Pᵀ λ`, and is
unique among all `ℝ^M` solutions. -/
theorem jackson_traffic_neumann_unique {M : ℕ} (net : OpenJacksonNet M) :
    (∀ j, 0 ≤ neumannTraffic net j) ∧
    (∀ j, neumannTraffic net j = net.γ j + matTransMulVec net.P (neumannTraffic net) j) ∧
    ∀ ν : Fin M → ℝ, (∀ j, ν j = net.γ j + matTransMulVec net.P ν j) → ν = neumannTraffic net := by
  have hsumm : ∀ j : Fin M, Summable fun k : ℕ => matTransIter net.P net.γ k j := fun j => by
    have hnn : ∀ k, 0 ≤ matTransIter net.P net.γ k j := fun k => matTransIter_nonneg net.hP_nn net.hγ_nn k j
    have hbd : ∀ k, matTransIter net.P net.γ k j ≤ (∑ i, |net.γ i|) * net.θ ^ k := fun k => by
      have h1 : matTransIter net.P net.γ k j ≤ ∑ m, |matTransIter net.P net.γ k m| :=
        le_trans (le_abs_self _) (Finset.single_le_sum (f := fun m => |matTransIter net.P net.γ k m|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      exact h1.trans ((matTransIter_l1_le net.hP_nn net.hθ_nn net.hP_row net.γ k).trans_eq (by ring))
    exact Summable.of_nonneg_of_le hnn hbd ((summable_geometric_of_lt_one net.hθ_nn net.hθ_lt).mul_left _)
  have hfp : ∀ j, neumannTraffic net j = net.γ j + matTransMulVec net.P (neumannTraffic net) j := by
    intro j; dsimp [neumannTraffic, matTransMulVec]; rw [(hsumm j).tsum_eq_zero_add]; dsimp [matTransIter]; congr 1
    have hswap : (∑' k : ℕ, ∑ i : Fin M, net.P i j * matTransIter net.P net.γ k i) =
        ∑ i : Fin M, ∑' k : ℕ, net.P i j * matTransIter net.P net.γ k i :=
      Summable.tsum_finsetSum fun i _ => (hsumm i).mul_left _
    change (∑' k : ℕ, ∑ i : Fin M, net.P i j * matTransIter net.P net.γ k i) = _
    rw [hswap]; refine Finset.sum_congr rfl fun i _ => tsum_mul_left
  refine ⟨fun j => tsum_nonneg fun k => matTransIter_nonneg net.hP_nn net.hγ_nn k j, hfp, ?_⟩; intro ν hν; ext j
  let diff : Fin M → ℝ := fun i => ν i - neumannTraffic net i
  have hdiff_fp : ∀ k : ℕ, diff = matTransIter net.P diff k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      ext i; change diff i = matTransMulVec net.P (matTransIter net.P diff k) i
      calc diff i = matTransMulVec net.P diff i := by
            dsimp only [diff, matTransMulVec]; rw [hν i, hfp i]
            dsimp only [matTransMulVec]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
        _ = matTransMulVec net.P (matTransIter net.P diff k) i := by rw [← ih]
  have hbound : ∀ k : ℕ, |diff j| ≤ net.θ ^ k * ∑ i : Fin M, |diff i| := fun k => by
    have h1 : |diff j| ≤ ∑ m : Fin M, |matTransIter net.P diff k m| := by
      rw [← hdiff_fp k]
      exact Finset.single_le_sum (f := fun m => |diff m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact h1.trans (matTransIter_l1_le net.hP_nn net.hθ_nn net.hP_row diff k)
  have hlim : Tendsto (fun k : ℕ => net.θ ^ k * ∑ i : Fin M, |diff i|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one net.hθ_nn net.hθ_lt).mul_const _
  have hle0 : |diff j| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Product-form `M/M/1` joint probability `∏_i (1 - ρ_i) ρ_i^{n_i}` on `Fin M → ℕ`. -/
def jacksonProdMeasure {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) : ℝ := ∏ i : Fin M, (1 - ρ i) * ρ i ^ (n i)

/-- **Jackson (1957/1963) Infinite-State Product-Form Normalization (`HasSum (jacksonProdMeasure ρ) 1`):**
Establishes exact summability to `1` over the full infinite grid `Fin M → ℕ` by structural induction
on `M` via `Fin.consEquiv` and `ENNReal.tsum_prod`. -/
theorem jackson_prodMeasure_hasSum_one :
    ∀ {M : ℕ} (ρ : Fin M → ℝ), (∀ i, 0 ≤ ρ i) → (∀ i, ρ i < 1) →
      HasSum (jacksonProdMeasure ρ) 1 := by
  intro M
  induction M with
  | zero =>
    intro ρ _ _; have hsub : jacksonProdMeasure ρ = fun _ => (1 : ℝ) := (by ext n; simp [jacksonProdMeasure]); rw [hsub]
    have h0 : HasSum (fun n : Fin 0 → ℕ => if n = default then (1 : ℝ) else 0) 1 := hasSum_ite_eq default 1
    exact h0.congr_fun fun n => by rw [Subsingleton.elim n default]; simp
  | succ M ih =>
    intro ρ hnn hlt; let ρ' : Fin M → ℝ := fun i => ρ i.succ
    have hIH := ih ρ' (fun i => hnn i.succ) (fun i => hlt i.succ)
    have h1 : (∑' n : ℕ, ENNReal.ofReal ((1 - ρ 0) * ρ 0 ^ n)) = 1 := by
      have hs := (hasSum_geometric_of_lt_one (hnn 0) (hlt 0)).mul_left (1 - ρ 0)
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hlt 0).ne')] at hs; rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (sub_nonneg.mpr (hlt 0).le) (pow_nonneg (hnn 0) n)) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
    have h2 : (∑' n : Fin M → ℕ, ENNReal.ofReal (jacksonProdMeasure ρ' n)) = 1 := by
      have hnn' : ∀ n, 0 ≤ jacksonProdMeasure ρ' n := fun n =>
        Finset.prod_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hlt i.succ).le) (pow_nonneg (hnn i.succ) (n i))
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn' hIH.summable, hIH.tsum_eq, ENNReal.ofReal_one]
    have hENN : (∑' n : Fin (M + 1) → ℕ, ENNReal.ofReal (jacksonProdMeasure ρ n)) = 1 := by
      rw [← (Fin.consEquiv (fun _ : Fin (M + 1) => ℕ)).tsum_eq]
      have heq : (fun p : ℕ × (Fin M → ℕ) => ENNReal.ofReal (jacksonProdMeasure ρ (Fin.consEquiv _ p))) =
          fun p => ENNReal.ofReal ((1 - ρ 0) * ρ 0 ^ p.1) * ENNReal.ofReal (jacksonProdMeasure ρ' p.2) := by
        ext ⟨n₀, nRest⟩; have hp : jacksonProdMeasure ρ (Fin.cons n₀ nRest) =
            ((1 - ρ 0) * ρ 0 ^ n₀) * jacksonProdMeasure ρ' nRest := by
          dsimp [jacksonProdMeasure, ρ']; exact Fin.prod_univ_succ (fun i => (1 - ρ i) * ρ i ^ Fin.cons n₀ nRest i)
        change ENNReal.ofReal (jacksonProdMeasure ρ (Fin.cons n₀ nRest)) = _
        rw [hp, ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr (hlt 0).le) (pow_nonneg (hnn 0) n₀))]
      rw [heq, ENNReal.tsum_prod (f := fun n₀ nRest =>
        ENNReal.ofReal ((1 - ρ 0) * ρ 0 ^ n₀) * ENNReal.ofReal (jacksonProdMeasure ρ' nRest))]
      simp_rw [ENNReal.tsum_mul_left, h2, mul_one, h1]
    have hto := ENNReal.hasSum_toReal (by rw [hENN]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hENN, ENNReal.toReal_one] at hto
    exact hto.congr_fun fun n => (ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hlt i).le) (pow_nonneg (hnn i) (n i)))).symm

/-- Coordinate increment `n + e_i` for station `i`. -/
def incCoord {M : ℕ} (n : Fin M → ℕ) (i : Fin M) : Fin M → ℕ := Function.update n i (n i + 1)

/-- Coordinate decrement `n - e_i` (clamped at `0`) for station `i`. -/
def decCoord {M : ℕ} (n : Fin M → ℕ) (i : Fin M) : Fin M → ℕ := Function.update n i (n i - 1)
private lemma jacksonProd_incCoord {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) (i : Fin M) :
    jacksonProdMeasure ρ (incCoord n i) = jacksonProdMeasure ρ n * ρ i := by
  dsimp [jacksonProdMeasure, incCoord]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i, (1 - ρ j) * ρ j ^ Function.update n i (n i + 1) j) =
      ∏ j ∈ Finset.univ.erase i, (1 - ρ j) * ρ j ^ n j :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self, pow_succ]; ring
private lemma jacksonProd_decCoord {M : ℕ} {ρ : Fin M → ℝ} {n : Fin M → ℕ} {i : Fin M}
    (hpos : 0 < n i) : jacksonProdMeasure ρ (decCoord n i) * ρ i = jacksonProdMeasure ρ n := by
  have hinc : incCoord (decCoord n i) i = n := by
    ext j; dsimp [incCoord, decCoord]; by_cases h : j = i
    · subst h; simp [Nat.sub_add_cancel hpos]
    · simp [Function.update_of_ne h]
  have hp := jacksonProd_incCoord ρ (decCoord n i) i; rw [hinc] at hp; exact hp.symm

/-- **Jackson (1957/1963) Local Balance, Global Balance, & Adjoint Time-Reversed Routing:**
Under `λ = γ + Pᵀ λ` and `0 < λ_i < μ_i`, proves external departure balance, occupied station
local balance, network global balance, and substochastic time-reversed adjoint routing `P*`. -/
theorem jackson_1957_1963_local_and_global_balance {M : ℕ} (net : OpenJacksonNet M)
    (lam : Fin M → ℝ) (hfp : ∀ j, lam j = net.γ j + matTransMulVec net.P lam j)
    (hpos : ∀ i, 0 < lam i) :
    let ρ : Fin M → ℝ := fun i => lam i / net.μ i; let π := jacksonProdMeasure ρ
    (∀ n : Fin M → ℕ, ∑ i : Fin M, π (incCoord n i) * net.μ i * (1 - ∑ k : Fin M, net.P i k) =
      π n * ∑ i : Fin M, net.γ i) ∧
    (∀ (n : Fin M → ℕ) (i : Fin M), 0 < n i →
      π (decCoord n i) * net.γ i +
        ∑ k : Fin M, π (incCoord (decCoord n i) k) * net.μ k * net.P k i = π n * net.μ i) ∧
    (∀ n : Fin M → ℕ,
      (π n * ∑ i : Fin M, net.γ i) + ∑ i ∈ Finset.univ.filter (fun i => 0 < n i), π n * net.μ i =
      (∑ i : Fin M, π (incCoord n i) * net.μ i * (1 - ∑ k : Fin M, net.P i k)) +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < n i),
          (π (decCoord n i) * net.γ i + ∑ k : Fin M, π (incCoord (decCoord n i) k) * net.μ k * net.P k i)) ∧
    let Pstar : Fin M → Fin M → ℝ := fun j i => lam i * net.P i j / lam j
    let γstar : Fin M → ℝ := fun j => lam j * (1 - ∑ k : Fin M, net.P j k)
    (∀ j i, 0 ≤ Pstar j i) ∧ (∀ j, ∑ i : Fin M, Pstar j i = 1 - net.γ j / lam j) ∧
      (∀ j, lam j = γstar j + matTransMulVec Pstar lam j) := by
  intro ρ π; have hinc_mu : ∀ (n : Fin M → ℕ) (i : Fin M), π (incCoord n i) * net.μ i = π n * lam i := fun n i => by
    dsimp [π]; rw [jacksonProd_incCoord]; dsimp [ρ]; field_simp [(net.hμ_pos i).ne']
  have hext : ∀ n : Fin M → ℕ, ∑ i : Fin M, π (incCoord n i) * net.μ i * (1 - ∑ k : Fin M, net.P i k) =
      π n * ∑ i : Fin M, net.γ i := by
    intro n; simp_rw [hinc_mu, mul_assoc, ← Finset.mul_sum]; congr 1
    calc ∑ i : Fin M, lam i * (1 - ∑ k : Fin M, net.P i k)
        = (∑ i : Fin M, lam i) - ∑ i : Fin M, ∑ k : Fin M, lam i * net.P i k := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ j : Fin M, lam j) - ∑ j : Fin M, ∑ i : Fin M, net.P i j * lam i := by
          congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ j : Fin M, (lam j - matTransMulVec net.P lam j) := by rw [← Finset.sum_sub_distrib]; rfl
      _ = ∑ j : Fin M, net.γ j := Finset.sum_congr rfl fun j _ => by linarith [hfp j]
  have hloc : ∀ (n : Fin M → ℕ) (i : Fin M), 0 < n i →
      π (decCoord n i) * net.γ i +
        ∑ k : Fin M, π (incCoord (decCoord n i) k) * net.μ k * net.P k i = π n * net.μ i := by
    intro n i hni; have hdec_lam : π (decCoord n i) * lam i = π n * net.μ i := by
      have hd := jacksonProd_decCoord (ρ := ρ) (n := n) hni; dsimp [π, ρ] at hd ⊢
      calc jacksonProdMeasure (fun i => lam i / net.μ i) (decCoord n i) * lam i
          = (jacksonProdMeasure (fun i => lam i / net.μ i) (decCoord n i) * (lam i / net.μ i)) * net.μ i := by
            field_simp [(net.hμ_pos i).ne']
        _ = jacksonProdMeasure (fun i => lam i / net.μ i) n * net.μ i := by rw [hd]
    calc π (decCoord n i) * net.γ i +
            ∑ k : Fin M, π (incCoord (decCoord n i) k) * net.μ k * net.P k i
        = π (decCoord n i) * net.γ i +
            ∑ k : Fin M, π (decCoord n i) * lam k * net.P k i := by
          congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hinc_mu]
      _ = π (decCoord n i) * (net.γ i + ∑ k : Fin M, net.P k i * lam k) := by
          rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ = π (decCoord n i) * lam i := by have hi := hfp i; dsimp [matTransMulVec] at hi; rw [← hi]
      _ = π n * net.μ i := hdec_lam
  refine ⟨hext, hloc, fun n => ?_, fun j i => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hext n]; congr 1; exact (Finset.sum_congr rfl fun i hi => (hloc n i (Finset.mem_filter.mp hi).2)).symm
  · exact div_nonneg (mul_nonneg (hpos i).le (net.hP_nn i j)) (hpos j).le
  · rw [← Finset.sum_div]; have h := hfp j; dsimp [matTransMulVec] at h
    have hsum_comm : ∑ i : Fin M, lam i * net.P i j = ∑ i : Fin M, net.P i j * lam i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum_comm]; have hd : ∑ i : Fin M, net.P i j * lam i = lam j - net.γ j := by linarith
    rw [hd]; field_simp [(hpos j).ne']
  · dsimp [matTransMulVec]
    calc lam j
        = lam j * (1 - ∑ k : Fin M, net.P j k) + lam j * ∑ i : Fin M, net.P j i := by ring
      _ = lam j * (1 - ∑ k : Fin M, net.P j k) + ∑ i : Fin M, lam j * net.P j i := by rw [Finset.mul_sum]
      _ = lam j * (1 - ∑ k : Fin M, net.P j k) + ∑ i : Fin M, (lam j * net.P j i / lam i) * lam i := by
          congr 1; exact Finset.sum_congr rfl fun i _ => by field_simp [(hpos i).ne']

end Jackson57And63

/-! ## Section 5: Walrand '83 Quasi-Reversibility (`M -> M`) & Cascade Invariance -/

section Walrand83

/-- Walrand (`1983`) `M -> M` quasi-reversible multi-class service node. -/
structure QuasiReversibleNode (S C : Type*) [Fintype C] where
  π : S → ℝ
  arr : C → ℝ
  qArr : C → S → S → ℝ
  qDep : C → S → S → ℝ
  qInt : S → S → ℝ
  hπ_nn : ∀ x, 0 ≤ π x
  hπ_sum : HasSum π 1
  harr_nn : ∀ c, 0 ≤ arr c
  hq_nn : (∀ c x y, 0 ≤ qArr c x y) ∧ (∀ c x y, 0 ≤ qDep c x y) ∧ (∀ x y, 0 ≤ qInt x y)
  h_arr_indep : ∀ c x, HasSum (fun y => qArr c x y) (arr c)
  h_dep_qr : ∀ c x, HasSum (fun y => π y * qDep c y x) (arr c * π x)
  h_global : ∀ x,
    HasSum (fun y => (∑ c : C, π y * qArr c y x) + (∑ c : C, π y * qDep c y x) + π y * qInt y x)
      ((∑ c : C, arr c) * π x +
        (∑' y, ∑ c : C, π x * qDep c x y) + ∑' y, π x * qInt x y)

/-- **Walrand (1983) Single-Node `M -> M` Departure Rate & Time-Reversed Quasi-Reversibility:**
Equilibrium departure flux of class `c` equals `arr c`, and adjoint time-reversed rates preserve
`arr` and quasi-reversibility. -/
theorem walrand_1983_single_node_and_reversal {S C : Type*} [Fintype C]
    (N : QuasiReversibleNode S C) (hπ_pos : ∀ x, 0 < N.π x) (c : C)
    (hsum_dep : Summable fun p : S × S => N.π p.1 * N.qDep c p.1 p.2) :
    HasSum (fun p : S × S => N.π p.1 * N.qDep c p.1 p.2) (N.arr c) ∧
    (∀ x, HasSum (fun y => (N.π y / N.π x) * N.qDep c y x) (N.arr c)) ∧
    (∀ x, HasSum (fun y => N.π y * ((N.π x / N.π y) * N.qArr c x y)) (N.arr c * N.π x)) := by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · have hswap : (∑' p : S × S, N.π p.1 * N.qDep c p.1 p.2) =
        ∑' p : S × S, N.π p.2 * N.qDep c p.2 p.1 := by
      simpa using ((Equiv.prodComm S S).tsum_eq (fun p => N.π p.1 * N.qDep c p.1 p.2)).symm
    have hp : Summable fun p : S × S => N.π p.2 * N.qDep c p.2 p.1 := (Equiv.prodComm S S).summable_iff.mpr hsum_dep
    have hts : (∑' p : S × S, N.π p.1 * N.qDep c p.1 p.2) = N.arr c := by
      rw [hswap, hp.tsum_prod' (fun b => (N.h_dep_qr c b).summable)]
      calc ∑' x : S, ∑' y : S, N.π y * N.qDep c y x
          = ∑' x : S, N.arr c * N.π x := tsum_congr fun x => (N.h_dep_qr c x).tsum_eq
        _ = N.arr c * ∑' x : S, N.π x := tsum_mul_left
        _ = N.arr c * 1 := by rw [N.hπ_sum.tsum_eq]
        _ = N.arr c := mul_one _
    simpa [hts] using hsum_dep.hasSum
  · have heq : (fun y => (N.π y / N.π x) * N.qDep c y x) =
        fun y => (N.π y * N.qDep c y x) / N.π x := by ext y; ring
    rw [heq]; have h := (N.h_dep_qr c x).div_const (N.π x)
    rwa [mul_div_cancel_right₀ _ (hπ_pos x).ne'] at h
  · have heq : (fun y => N.π y * ((N.π x / N.π y) * N.qArr c x y)) =
        fun y => N.π x * N.qArr c x y := by ext y; field_simp [(hπ_pos y).ne']
    rw [heq, mul_comm (N.arr c)]; exact (N.h_arr_indep c x).mul_left (N.π x)

/-- **Walrand (1983) Cascade & Product-Form Quasi-Reversibility Invariance:**
Coupling two finite-state quasi-reversible nodes `N₁ → N₂` preserves normalized product-form
equilibrium `π(x₁, x₂) = N₁.π x₁ * N₂.π x₂`, preserves coupled global balance, and leaves the
composite cascade quasi-reversible (`M -> M`) with external departure rate `N₁.arr`. -/
theorem walrand_1983_cascade_product_form {S₁ S₂ C : Type*} [Fintype S₁] [Fintype S₂] [Fintype C]
    (N₁ : QuasiReversibleNode S₁ C) (N₂ : QuasiReversibleNode S₂ C) (hcoup : ∀ c, N₁.arr c = N₂.arr c) :
    let πJ : S₁ × S₂ → ℝ := fun x => N₁.π x.1 * N₂.π x.2
    (∑ x : S₁ × S₂, πJ x = 1) ∧
    (∀ (c : C) (x : S₁ × S₂), ∑ y : S₁, πJ (y, x.2) * N₁.qDep c y x.1 = N₁.arr c * πJ x) ∧
    (∀ (c : C) (x : S₁ × S₂), ∑ y : S₂, πJ (x.1, y) * N₂.qDep c y x.2 = N₁.arr c * πJ x) ∧
    (∀ x : S₁ × S₂,
      (∑ y₁ : S₁, N₂.π x.2 * ((∑ c : C, N₁.π y₁ * N₁.qArr c y₁ x.1) +
        (∑ c : C, N₁.π y₁ * N₁.qDep c y₁ x.1) + N₁.π y₁ * N₁.qInt y₁ x.1)) +
      (∑ y₂ : S₂, N₁.π x.1 * ((∑ c : C, N₂.π y₂ * N₂.qArr c y₂ x.2) +
        (∑ c : C, N₂.π y₂ * N₂.qDep c y₂ x.2) + N₂.π y₂ * N₂.qInt y₂ x.2)) =
      2 * (∑ c : C, N₁.arr c) * πJ x +
      (∑ y₁ : S₁, ((∑ c : C, πJ x * N₁.qDep c x.1 y₁) + πJ x * N₁.qInt x.1 y₁)) +
      (∑ y₂ : S₂, ((∑ c : C, πJ x * N₂.qDep c x.2 y₂) + πJ x * N₂.qInt x.2 y₂))) := by
  intro πJ; have hS1 : ∑ x : S₁, N₁.π x = 1 := by simpa [tsum_fintype] using N₁.hπ_sum.tsum_eq
  have hS2 : ∑ x : S₂, N₂.π x = 1 := by simpa [tsum_fintype] using N₂.hπ_sum.tsum_eq
  refine ⟨?_, fun c x => ?_, fun c x => ?_, fun x => ?_⟩
  · dsimp [πJ]; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hS2, mul_one, hS1]
  · dsimp [πJ]; have h1 := (N₁.h_dep_qr c x.1).tsum_eq; rw [tsum_fintype] at h1
    calc ∑ y : S₁, (N₁.π y * N₂.π x.2) * N₁.qDep c y x.1
        = (∑ y : S₁, N₁.π y * N₁.qDep c y x.1) * N₂.π x.2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = N₁.arr c * (N₁.π x.1 * N₂.π x.2) := by rw [h1]; ring
  · dsimp [πJ]; have h2 := (N₂.h_dep_qr c x.2).tsum_eq; rw [tsum_fintype] at h2
    calc ∑ y : S₂, (N₁.π x.1 * N₂.π y) * N₂.qDep c y x.2
        = N₁.π x.1 * ∑ y : S₂, N₂.π y * N₂.qDep c y x.2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = N₁.arr c * (N₁.π x.1 * N₂.π x.2) := by rw [h2, ← hcoup c]; ring
  · have hg1 := (N₁.h_global x.1).tsum_eq; simp_rw [tsum_fintype] at hg1
    have hg2 := (N₂.h_global x.2).tsum_eq; simp_rw [tsum_fintype] at hg2
    have hsum_arr : ∑ c : C, N₂.arr c = ∑ c : C, N₁.arr c := Finset.sum_congr rfl fun c _ => (hcoup c).symm
    rw [← Finset.mul_sum, ← Finset.mul_sum, hg1, hg2, hsum_arr]
    have hs1 : ∑ y₁ : S₁, ((∑ c : C, πJ x * N₁.qDep c x.1 y₁) + πJ x * N₁.qInt x.1 y₁) =
        N₂.π x.2 * ((∑ y₁ : S₁, ∑ c : C, N₁.π x.1 * N₁.qDep c x.1 y₁) + ∑ y₁ : S₁, N₁.π x.1 * N₁.qInt x.1 y₁) := by
      rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun y₁ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by dsimp [πJ]; ring
      · exact Finset.sum_congr rfl fun y₁ _ => by dsimp [πJ]; ring
    have hs2 : ∑ y₂ : S₂, ((∑ c : C, πJ x * N₂.qDep c x.2 y₂) + πJ x * N₂.qInt x.2 y₂) =
        N₁.π x.1 * ((∑ y₂ : S₂, ∑ c : C, N₂.π x.2 * N₂.qDep c x.2 y₂) + ∑ y₂ : S₂, N₂.π x.2 * N₂.qInt x.2 y₂) := by
      rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun y₂ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by dsimp [πJ]; ring
      · exact Finset.sum_congr rfl fun y₂ _ => by dsimp [πJ]; ring
    rw [hs1, hs2]; dsimp [πJ]; ring

end Walrand83

/-! ## Section 6: Exact Rational Separation Witnesses (`ℚ`) -/

section ExactRationalWitnesses

/-- Uniform stationary distribution `[1/3, 1/3, 1/3]` on `Fin 3`. -/
def unifPi3 : Fin 3 → ℚ := ![1 / 3, 1 / 3, 1 / 3]

/-- Symmetric reversible `3`-state continuous-time generator. -/
def balCycleQ : Fin 3 → Fin 3 → ℚ := ![![-2, 1, 1], ![1, -2, 1], ![1, 1, -2]]

/-- Imbalanced `3`-state CTMC generator with irreversible flux `1/3`. -/
def imbCycleQ : Fin 3 → Fin 3 → ℚ := ![![-2, 3 / 2, 1 / 2], ![1 / 2, -2, 3 / 2], ![3 / 2, 1 / 2, -2]]

/-- Deterministic cyclic `3`-shift transition matrix on `Fin 3`. -/
def cycShiftP3 : Fin 3 → Fin 3 → ℚ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- **Balanced vs. Imbalanced 3-Cycle Witness (`ℚ`):**
A symmetric 3-cycle satisfies detailed balance (`π Q = 0`), whereas `imbCycleQ` and `cycShiftP3`
share `π = [1/3, 1/3, 1/3]` while breaking Kolmogorov's cycle condition (`27/8 ≠ 1/8`) with
irreversible cyclic flux `1/3`. -/
theorem cycle_three_balanced_vs_imbalanced_witness :
    (∀ i j, unifPi3 i * balCycleQ i j = unifPi3 j * balCycleQ j i) ∧
    (∀ j, ∑ i : Fin 3, unifPi3 i * balCycleQ i j = 0) ∧
    (∀ j, ∑ i : Fin 3, unifPi3 i * imbCycleQ i j = 0) ∧
    (imbCycleQ 0 1 * imbCycleQ 1 2 * imbCycleQ 2 0 = (27 / 8 : ℚ) ∧
     imbCycleQ 1 0 * imbCycleQ 2 1 * imbCycleQ 0 2 = (1 / 8 : ℚ) ∧
     (27 / 8 : ℚ) ≠ (1 / 8 : ℚ)) ∧
    (unifPi3 0 * imbCycleQ 0 1 - unifPi3 1 * imbCycleQ 1 0 = (1 / 3 : ℚ)) ∧
    ((∀ j, ∑ i : Fin 3, unifPi3 i * cycShiftP3 i j = unifPi3 j) ∧
     unifPi3 0 * cycShiftP3 0 1 - unifPi3 1 * cycShiftP3 1 0 = (1 / 3 : ℚ)) := by
  refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, fun j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [unifPi3, balCycleQ]
  · fin_cases j <;> norm_num [Fin.sum_univ_three, unifPi3, balCycleQ]
  · fin_cases j <;> norm_num [Fin.sum_univ_three, unifPi3, imbCycleQ]
  · norm_num [imbCycleQ]
  · norm_num [unifPi3, imbCycleQ]
  · fin_cases j <;> norm_num [Fin.sum_univ_three, unifPi3, cycShiftP3]
  · norm_num [unifPi3, cycShiftP3]

/-- External arrival rates `[1/2, 1/2]` for the `2`-station Jackson witness. -/
def j2Gamma : Fin 2 → ℚ := ![1 / 2, 1 / 2]
/-- Symmetric `2/3`-feedback routing matrix for the `2`-station Jackson witness. -/
def j2P : Fin 2 → Fin 2 → ℚ := ![![0, 2 / 3], ![2 / 3, 0]]
/-- Service rates `[3, 3]` for the `2`-station Jackson witness. -/
def j2Mu : Fin 2 → ℚ := ![3, 3]
/-- Unique traffic rates `[3/2, 3/2]` for the `2`-station Jackson witness. -/
def j2Lam : Fin 2 → ℚ := ![3 / 2, 3 / 2]

/-- **Two-Station Open Jackson Feedback Witness (`ℚ`):**
`γ = [1/2, 1/2]`, `P = [[0, 2/3], [2/3, 0]]`, `μ = [3, 3]` yield `λ = [3/2, 3/2]`, `ρ = [1/2, 1/2]`,
normalization prefactor `1/4`, and self-adjoint time-reversed routing `P* = P`. -/
theorem jackson_two_station_feedback_witness :
    (∀ j, j2Lam j = j2Gamma j + ∑ i : Fin 2, j2P i j * j2Lam i) ∧
    (∀ i, j2Lam i / j2Mu i = (1 / 2 : ℚ)) ∧
    ((1 - j2Lam 0 / j2Mu 0) * (1 - j2Lam 1 / j2Mu 1) = (1 / 4 : ℚ)) ∧
    (∀ i j, j2Lam i * j2P i j / j2Lam j = j2P j i) ∧
    (∀ (n₀ n₁ : ℕ), 0 < n₀ →
      ((1 / 4 : ℚ) * (1 / 2) ^ (n₀ - 1) * (1 / 2) ^ n₁) * j2Gamma 0 +
      ((1 / 4 : ℚ) * (1 / 2) ^ (n₀ - 1) * (1 / 2) ^ (n₁ + 1)) * j2Mu 1 * j2P 1 0 =
      ((1 / 4 : ℚ) * (1 / 2) ^ n₀ * (1 / 2) ^ n₁) * j2Mu 0) := by
  refine ⟨fun j => ?_, fun i => ?_, ?_, fun i j => ?_, fun n₀ n₁ hn₀ => ?_⟩
  · fin_cases j <;> norm_num [Fin.sum_univ_two, j2Lam, j2Gamma, j2P]
  · fin_cases i <;> norm_num [j2Lam, j2Mu]
  · norm_num [j2Lam, j2Mu]
  · fin_cases i <;> fin_cases j <;> norm_num [j2Lam, j2P]
  · cases n₀ with
    | zero => omega
    | succ k => norm_num [j2Gamma, j2Mu, j2P, pow_succ]; ring

end ExactRationalWitnesses

end PNP.JacksonQuasiReversibilityCore
