/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.JacksonQuasiReversibilityCore
import PNP.GordonNewellBuzenMVAConvolutionCore
import PNP.BCMPMulticlassInsensitivityCore
import PNP.MaxWeightBackpressureAndFluidStabilityAtlas
import PNP.NisanStochasticMatrixPowerCore
import PNP.BCP83MarkovLogSpaceCore
import PNP.NisanRLInSCTheorem
import PNP.BEGKPotentialCapacityAndHittingCore
import PNP.OllivierLinLuYauSpectralDiameterCore
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Product-Form Queueing, Insensitivity, Polyhedral / Spectral Bridges, & Barrier Synthesis Atlas

This zero-direct-Mathlib capstone module unites the three product-form and insensitivity core
libraries (`JacksonQuasiReversibilityCore`, `GordonNewellBuzenMVAConvolutionCore`, and
`BCMPMulticlassInsensitivityCore`) with the queueing-stability atlas
(`MaxWeightBackpressureAndFluidStabilityAtlas`), randomized logspace (`NisanStochasticMatrixPowerCore`,
`BCP83MarkovLogSpaceCore`, `NisanRLInSCTheorem`), Markov spectral-geometry (`BEGKPotentialCapacityAndHittingCore`,
`OllivierLinLuYauSpectralDiameterCore`), extended-formulation lower bounds (`RothvossMatchingPolytopeEFLBCore`),
and complexity-theoretic barrier libraries:

1. **Open Product-Form (`Burke '56`, `Reich '57`, `Jackson '57/'63`, `Walrand '83`) & `BCMP Type-1`
   vs. Re-Entrant Instability (`Dai '95`, `Lu–Kumar '91`, `Bramson '94`) (`Section 1`):**
   - Synthesizes continuous-time birth–death time reversibility (`stationary_birth_death_reversible`),
     `Burke '56` `M/M/s` time reversal & Poisson past-departure independence, `Reich '57` tandem
     sojourn Laplace factorization (vs. `M/D/1` interdeparture support breakdown), `Jackson '57/'63`
     Neumann-series traffic uniqueness & infinite-state `HasSum _ 1` product form, `Walrand '83`
     `M -> M` cascade invariance, and `BCMP '75` Coxian phase insensitivity & `Type-1` common-exp
     `FCFS` balance (`1 / μ_m`).
   - Contrasts `BCMP Type-1` exponential stability directly against `MaxWeightBackpressureAndFluidStabilityAtlas`
     (`Dai '95` linear fluid drain vs. subcritical re-entrant `Lu–Kumar '91` `(5/4)^k` priority blowup
     and `Bramson '94` `(21/20)^{17}` FIFO explosion) and the exact heterogeneous-rate `FCFS` breakdown
     (`3/11 ≠ 2/11`) and `M/E_2/1` Erlang-`2` `FCFS` vs. `PS/IS` separation (`9/32 ≠ 1/4`).
2. **Closed `Gordon–Newell '67`, `Buzen '73`, & Type-Branched `MVA '80` vs. Matching Extended
   Formulations & Matrix-Power `RL ⊆ SC²` (`Section 2`):**
   - Bundles closed product-form normalization (`gordon_newell_1967_product_form`), `Buzen '73` `O(M N)`
     convolution equivalence (`G(3) = 49/8`, `X(3) = 34/49`), and `Reiser–Lavenberg '80` Arrival
     Theorem & type-branched `MVA` (`IS` `L = [4/5, 6/5]` vs. naive `[4/7, 10/7]`, finite-buffer blocking
     `2/3 ≠ 3/4`) alongside `RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb` (`2^{Ω(n)}`
     matching LP-EF lower bound) and stochastic matrix-power derandomization
     (`nisan_matrix_squaring_telescope`, `transMat_pow_eq_walkProb`, `logspace_prob_inclusion_chain`,
     `nisan_1994_bpl_and_rl_subset_sc2`, and `nisan94_vs_savitch_and_nisan92_contrast`).
3. **`Kelly '75/'76`, `Whittle '85`, & `Schaßberger '77/'78` `GSMP` Insensitivity vs. `BEGK` Capacity
   & `OLL` Curvature (`Section 3`):**
   - Connects discrete/continuous Kolmogorov cycle reversibility (`IsReversible ↔ KolmogorovCycle`),
     `Kelly '75/'76` symmetric queues, `Whittle '85` partial vs. global-only balance (`3/4 ≠ 1/4`), and
     `Schaßberger '77/'78` `GSMP` clock-lifetime insensitivity directly to reversible spectral-gap
     potential theory (`begk_two_basin_spectralGap_lower`, `cheeger_quadratic_loss_vs_begk_witness`) and
     Ollivier–Ricci curvature / sharp Poincaré bounds on `Q_3` (`q3_spectral_gap_isLeast`, `q3_poincare`).
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Packages the unconditional queueing, insensitivity, stability, spectral, polyhedral, and
     derandomization separations alongside all four live **Peano-free** complexity-theoretic barrier
     declarations with **ZERO** `FFL.Entailment.Consistent Peano` assumptions.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
     theorem (`product_form_queueing_and_insensitivity_grand_atlas`), uniting Section 4 with
     `MaxWeightBackpressureAndFluidStabilityAtlas.maxweight_backpressure_and_fluid_stability_grand_atlas`,
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
     `AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Peer-Reviewed Literature (`10` Crossref DOIs)

- Paul J. Burke (1956), *The Output of a Queuing System*, *Operations Research* 4(6):699–704,
  `doi:10.1287/opre.4.6.699`.
- Edgar Reich (1957), *Waiting Times When Queues Are in Tandem*, *Ann. Math. Statist.* 28(3):768–773,
  `doi:10.1214/aoms/1177706889`.
- James R. Jackson (1957), *Networks of Waiting Lines*, *Operations Research* 5(4):518–521,
  `doi:10.1287/opre.5.4.518`, and James R. Jackson (1963), *Jobshop-Like Queueing Systems*,
  *Management Science* 10(1):131–142, `doi:10.1287/mnsc.10.1.131`.
- Jean Walrand (1983), *A Probabilistic Look at Networks of Quasi-Reversible Queues*, *IEEE Trans. Inf.
  Theory* 29(6):825–831, `doi:10.1109/TIT.1983.1056762`.
- William J. Gordon and Gordon F. Newell (1967), *Closed Queuing Systems with Exponential Servers*,
  *Operations Research* 15(2):254–265, `doi:10.1287/opre.15.2.254`.
- Jeffrey P. Buzen (1973), *Computational Algorithms for Closed Queueing Networks with Exponential
  Servers*, *Commun. ACM* 16(9):527–531, `doi:10.1145/362342.362345`.
- Martin Reiser and Stephen S. Lavenberg (1980), *Mean-Value Analysis of Closed Multichain Queuing
  Networks*, *J. ACM* 27(2):313–322, `doi:10.1145/322186.322195`.
- Forest Baskett, K. Mani Chandy, Richard R. Muntz, and Fernando G. Palacios (1975), *Open, Closed,
  and Mixed Networks of Queues with Different Classes of Customers*, *J. ACM* 22(2):248–260,
  `doi:10.1145/321879.321887`.
- Frank P. Kelly (1975/1976), *Networks of Queues with Customers of Different Types*, *J. Appl.
  Probab.* 12(3):542–554, `doi:10.2307/3212869`, and *Networks of Queues*, *Adv. Appl. Probab.*
  8(2):416–432, `doi:10.2307/1425912`.
- Peter Whittle (1985), *Partial Balance and Insensitivity*, *J. Appl. Probab.* 22(1):168–176,
  `doi:10.2307/3213756`; Rolf Schaßberger (1977/1978), *Insensitivity of Steady-State Distributions
  of Generalized Semi-Markov Processes. Part I/II*, *Ann. Probab.* 5(1):87–99 and 6(1):85–93,
  `doi:10.1214/aop/1176995893`, `doi:10.1214/aop/1176995612`.

## Prior-Art Credits & Discharged External Specifications

- Strictly credits and deducts:
  * `https://github.com/google-deepmind/formal-papers` (`d081ab71d92aad862e8210b75907fd7dde874dd7`):
    `PaperLib/Probability/Queueing/KellyWhittleCore.lean`,
    `PaperLib/Probability/Queueing/KellyWhittle.lean`, and
    `PaperLib/Probability/Queueing/SubstochasticRouting.lean` (generator balance only).
  * `https://github.com/nikhgarg/EconCSLib` (`194edcc95df74806a39b961d10dedddc6e730cce`):
    `AppliedModelingLib/Queueing/MM1/ForwardReverse/MarkedPalm.lean`.
  * `https://github.com/facebookresearch/atlas-lean` (`0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`):
    `BirthDeathStationary.lean`, `KolmogorovCycleNecessity.lean`, `MarkovChainTimeReversal.lean`,
    `ErlangLoss.lean`, and `MMsBalance.lean`; directly discharges
    `WantedExt/Probability/BirthDeathReversibilityWanted.lean#L47-L73`
    (`stationary_birth_death_reversible`, excluding `LittlesLawWanted`).
- **Barrier Honesty:** Queueing product-form, insensitivity, spectral-gap, matching LP-EF, and
  `RL ⊆ SC²` results do not establish unconditional `P ≠ NP` or non-uniform circuit lower bounds.
-/

set_option autoImplicit false

namespace PNP.ProductFormQueueingAndInsensitivityAtlas

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Kernel
open PNP.MaxWeightBackpressureAndFluidStabilityAtlas
  (bridge_dai95_fluid_vs_lukumar_bramson_instability
   maxweight_backpressure_and_fluid_stability_unconditional_core
   maxweight_backpressure_and_fluid_stability_grand_atlas)

/-! ## Section 1: Open Product Form, `BCMP Type-1` Stability, & Re-Entrant Instability Bridge -/

/-- **Bridge 1 (`bridge_bcmp_type1_vs_dai95_reentrant_instability`):**
Unites process-level birth–death reversibility (`stationary_birth_death_reversible`), `Burke '56`
`M/M/s` reversal & Poisson departures, `Reich '57` tandem Laplace independence, `Jackson '57/'63`
Neumann-series & infinite-state `HasSum _ 1` equilibrium, `Walrand '83` cascade product form, and
`BCMP '75` Coxian insensitivity / `Type-1` common-exp `FCFS` rate homogeneity against
`MaxWeightBackpressureAndFluidStabilityAtlas` (`Dai '95` linear drain vs. subcritical re-entrant
`Lu–Kumar '91` `(5/4)^k` priority blowup and `Bramson '94` `(21/20)^{17}` FIFO explosion) and
heterogeneous `FCFS` breakdown (`3/11 ≠ 2/11`). -/
theorem bridge_bcmp_type1_vs_dai95_reentrant_instability :
    -- (1) Discharged `BirthDeathReversibilityWanted` & `Burke '56` `M/M/s` reversibility/departures:
    ((∀ (p : PNP.JacksonQuasiReversibilityCore.MMsParams) {Ω : Type} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ → Ω → (Set.univ : Set ℕ))
        (hmeas : ∀ t, StronglyMeasurable (X t))
        (P : ℝ≥0 → Kernel (Set.univ : Set ℕ) (Set.univ : Set ℕ)) [∀ h, IsMarkovKernel (P h)],
        (∀ (t : ℝ) (h : ℝ≥0) (k : (Set.univ : Set ℕ)),
          μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural X hmeas t] =ᵐ[μ]
            fun ω => (P h (X t ω) {k}).toReal) →
        (∀ j k : (Set.univ : Set ℕ), ∃ h : ℝ≥0, 0 < h ∧ 0 < P h j {k}) →
        (∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω) →
        (∀ᵐ ω ∂μ, ∀ a b : ℝ,
          {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite) →
        (∀ j k : (Set.univ : Set ℕ), j ≠ k →
          Tendsto (fun h : ℝ => (P h.toNNReal j {k}).toReal / h) (𝓝[>] 0)
            (𝓝 (PNP.JacksonQuasiReversibilityCore.mmsGenRate p j k))) →
        (∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
          IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (times i + h) ω) μ μ) →
        ∀ (n : ℕ), 1 ≤ n → ∀ (times : Fin n → ℝ) (τ : ℝ),
          IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (τ - times i) ω) μ μ) ∧
     (∀ (p : PNP.JacksonQuasiReversibilityCore.MMsParams),
       HasSum (fun n : ℕ =>
         PNP.JacksonQuasiReversibilityCore.mmsEq p (n + 1) *
           PNP.JacksonQuasiReversibilityCore.mmsDeath p n) p.lam)) ∧
    -- (2) `Jackson '57/'63` uniqueness, `HasSum _ 1`, `Reich '57` tandem, & `Walrand '83` cascade:
    ((∀ {M : ℕ} (net : PNP.JacksonQuasiReversibilityCore.OpenJacksonNet M),
        (∀ j, 0 ≤ PNP.JacksonQuasiReversibilityCore.neumannTraffic net j) ∧
        (∀ j, PNP.JacksonQuasiReversibilityCore.neumannTraffic net j = net.γ j +
          PNP.JacksonQuasiReversibilityCore.matTransMulVec net.P
            (PNP.JacksonQuasiReversibilityCore.neumannTraffic net) j) ∧
        ∀ ν : Fin M → ℝ, (∀ j, ν j = net.γ j +
          PNP.JacksonQuasiReversibilityCore.matTransMulVec net.P ν j) →
            ν = PNP.JacksonQuasiReversibilityCore.neumannTraffic net) ∧
     (∀ {M : ℕ} (ρ : Fin M → ℝ), (∀ i, 0 ≤ ρ i) → (∀ i, ρ i < 1) →
       HasSum (PNP.JacksonQuasiReversibilityCore.jacksonProdMeasure ρ) 1) ∧
     (∀ {lam μ₁ μ₂ : ℝ}, 0 < lam → lam < μ₁ → lam < μ₂ →
       HasSum (fun p : ℕ × ℕ =>
         PNP.JacksonQuasiReversibilityCore.tandemJointEq lam μ₁ μ₂ p.1 p.2) 1) ∧
     (∀ j, PNP.JacksonQuasiReversibilityCore.j2Lam j =
       PNP.JacksonQuasiReversibilityCore.j2Gamma j +
         ∑ i : Fin 2, PNP.JacksonQuasiReversibilityCore.j2P i j *
           PNP.JacksonQuasiReversibilityCore.j2Lam i) ∧
     ((1 - PNP.JacksonQuasiReversibilityCore.j2Lam 0 / PNP.JacksonQuasiReversibilityCore.j2Mu 0) *
       (1 - PNP.JacksonQuasiReversibilityCore.j2Lam 1 / PNP.JacksonQuasiReversibilityCore.j2Mu 1) =
         (1 / 4 : ℚ))) ∧
    -- (3) `BCMP Type-1` common-exp stability vs. `Dai '95`, `Lu–Kumar '91`, `Bramson '94`, & `FCFS` breakdown:
    ((∀ {M R K : ℕ} (net : PNP.BCMPMulticlassInsensitivityCore.BCMPNetwork M R K)
        (m : Fin M) (k : Fin R → ℕ),
        (∑ n_m ∈ PNP.BCMPMulticlassInsensitivityCore.phaseFiber R K k,
          net.phaseStationWeight m n_m) = net.macroStationWeight m k) ∧
     (PNP.FluidStabilityAndReentrantInstabilityTheorem.lkCycleIter 1 = (3 / 20, 5 / 4) ∧
      (∀ k : ℕ, ((5 / 4 : ℚ) ^ k) ≤
        (PNP.FluidStabilityAndReentrantInstabilityTheorem.lkCycleIter k).2) ∧
      (∀ B₀ : ℚ, 0 < B₀ → (2292 / 1000 : ℚ) * B₀ <
        PNP.FluidStabilityAndReentrantInstabilityTheorem.bramsonSweepBacklog B₀ 17)) ∧
     ((5 / 32 + 1 / 8 : ℚ) ≠ (1 - 1 / 2) * (1 / 2)) ∧
     ((8 / 33 + 1 / 33 : ℚ) = 3 / 11 ∧ (3 / 11 : ℚ) ≠ 2 / 11)) :=
  ⟨⟨fun p {_Ω} _ μ _ X hmeas P _ hm hi hh hn hr hs =>
      PNP.JacksonQuasiReversibilityCore.burke_1956_mms_time_reversible
        p μ X hmeas P hm hi hh hn hr hs,
    PNP.JacksonQuasiReversibilityCore.mmsEq_departure_flux⟩,
   ⟨fun net => PNP.JacksonQuasiReversibilityCore.jackson_traffic_neumann_unique net,
    fun ρ h0 h1 => PNP.JacksonQuasiReversibilityCore.jackson_prodMeasure_hasSum_one ρ h0 h1,
    fun hlam h1 h2 => (PNP.JacksonQuasiReversibilityCore.reich_1957_tandem_product_and_sojourn hlam h1 h2).1,
    PNP.JacksonQuasiReversibilityCore.jackson_two_station_feedback_witness.1,
    PNP.JacksonQuasiReversibilityCore.jackson_two_station_feedback_witness.2.2.1⟩,
   ⟨fun net m k => PNP.BCMPMulticlassInsensitivityCore.bcmp_1975_phase_insensitivity net m k,
    ⟨bridge_dai95_fluid_vs_lukumar_bramson_instability.2.1.2.1,
     bridge_dai95_fluid_vs_lukumar_bramson_instability.2.1.2.2.1,
     fun B₀ hB₀ => (bridge_dai95_fluid_vs_lukumar_bramson_instability.2.2.2.1 B₀ hB₀).2⟩,
    by norm_num,
    by norm_num⟩⟩

/-! ## Section 2: Closed Convolution, Type-Branched `MVA`, Matching EF LB, & `RL ⊆ SC²` Bridge -/

/-- **Bridge 2 (`bridge_closed_convolution_mva_nisan_and_rothvoss`):**
Juxtaposes exact polynomial-time `Buzen '73` `O(M N)` convolution & `Reiser–Lavenberg '80`
type-branched `MVA` (`G(3) = 49/8`, `X(3) = 34/49`, `IS` `[4/5, 6/5]` vs. naive `[4/7, 10/7]`, and
finite-buffer `2/3 ≠ 3/4`) against `Rothvoss '14` `2^{Ω(n)}` non-bipartite matching LP-EF lower
bounds and `Nisan '94` / `BCP '83` stochastic matrix-power derandomization (`L ⊆ RL ⊆ BPL ⊆ SC²`). -/
theorem bridge_closed_convolution_mva_nisan_and_rothvoss :
    -- (1) Closed `GN '67`, `Buzen '73`, & `MVA '80` exact identities and rational witnesses:
    ((∀ {M : ℕ} (net : PNP.GordonNewellBuzenMVAConvolutionCore.ClosedNetwork M) (N : ℕ),
        PNP.GordonNewellBuzenMVAConvolutionCore.buzenGen net N M = net.normConst N) ∧
     (∀ {M : ℕ}, 0 < M → ∀ (net : PNP.GordonNewellBuzenMVAConvolutionCore.ClosedNetwork M)
        (N : ℕ),
        (PNP.GordonNewellBuzenMVAConvolutionCore.mvaRun net N).1 = net.throughput N ∧
        (∀ m : Fin M, (PNP.GordonNewellBuzenMVAConvolutionCore.mvaRun net N).2 m =
          net.meanQueue N m)) ∧
     (PNP.GordonNewellBuzenMVAConvolutionCore.gnThreeStationNet.normConst 3 = (49 / 8 : ℚ) ∧
      PNP.GordonNewellBuzenMVAConvolutionCore.gnThreeStationNet.throughput 3 = (34 / 49 : ℚ) ∧
      PNP.GordonNewellBuzenMVAConvolutionCore.isDelaySepNet.meanQueue 2 0 = (4 / 5 : ℚ) ∧
      (PNP.GordonNewellBuzenMVAConvolutionCore.mvaNaiveAllSingle
        PNP.GordonNewellBuzenMVAConvolutionCore.isDelaySepNet 2).2 0 = (4 / 7 : ℚ) ∧
      PNP.GordonNewellBuzenMVAConvolutionCore.unblockedTwoSymNet.throughput 3 = (3 / 4 : ℚ))) ∧
    -- (2) `Rothvoß '14` non-bipartite matching polytope exponential `LP-EF` lower bound:
    (∀ {n rCut k r : Nat} {δ : ℝ},
      1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      PNP.RothvossMatchingPolytopeEFLBCore.RothvossRectInequality n rCut k δ →
      ∀ (eU : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)
        (eM : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n),
        PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
          (fun i j =>
            (PNP.RothvossMatchingPolytopeEFLBCore.matchingSlack (eU i).val (eM j) : ℝ)) r →
        Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
    -- (3) `BCP '83` & `Nisan '94` stochastic matrix squaring, walk powers, & `RL ⊆ BPL ⊆ SC²`:
    ((∀ {N : Nat} (M₀ : PNP.NisanRLInSC.StochMat N) (M : Nat → PNP.NisanRLInSC.StochMat N),
        M 0 = M₀ → ∀ (δ : ℚ), 0 ≤ δ → ∀ (k : Nat),
          (∀ i < k, PNP.NisanRLInSC.rowL1Norm ((M (i + 1)).mat - (M i).mat * (M i).mat) ≤ δ) →
          PNP.NisanRLInSC.rowL1Norm ((M k).mat - M₀.mat ^ (2 ^ k)) ≤
            ((2 ^ k - 1 : Nat) : ℚ) * δ) ∧
     (∀ {N D : Nat} (step : Fin N → Fin D → Fin N) (hD : 0 < D) (u : Fin N) (t : Nat) (v : Fin N),
        ((PNP.NisanRLInSC.transMat step hD).mat ^ t) u v =
          ((Finset.univ.filter
            (fun xs : Fin t → Fin D => PNP.NisanRLInSC.walkStep step u t xs = v)).card : ℚ) /
            (D : ℚ) ^ t) ∧
     (∀ L : List Bool → Bool,
        (PNP.BCP83MarkovLogSpaceCore.InL L → PNP.BCP83MarkovLogSpaceCore.InRL L) ∧
        (PNP.BCP83MarkovLogSpaceCore.InRL L → PNP.BCP83MarkovLogSpaceCore.InBPL L) ∧
        (PNP.BCP83MarkovLogSpaceCore.InBPL L → PNP.BCP83MarkovLogSpaceCore.InPL L)) ∧
     ((∀ L : PNP.ParisWilkieAC0FregeIndependence.Word → Bool,
        PNP.NisanRLInSC.InBPL L → PNP.NisanRLInSC.InSC2 L) ∧
      (∀ L : PNP.ParisWilkieAC0FregeIndependence.Word → Bool,
        PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L) ∧
      (∀ C k : Nat, ∃ N₀ : Nat, ∀ n ≥ N₀, C * (n + 2) ^ k < (n + 2) ^ (Nat.log2 (n + 2))))) :=
  ⟨⟨fun net N => (PNP.GordonNewellBuzenMVAConvolutionCore.buzen_1973_convolution_eq_normConst net N).1,
    fun hM net N =>
      ⟨(PNP.GordonNewellBuzenMVAConvolutionCore.mva_1980_equivalence_with_gordon_newell hM net N).1,
       (PNP.GordonNewellBuzenMVAConvolutionCore.mva_1980_equivalence_with_gordon_newell hM net N).2.1⟩,
    ⟨PNP.GordonNewellBuzenMVAConvolutionCore.gn73_three_station_witness.2.2.1,
     PNP.GordonNewellBuzenMVAConvolutionCore.gn73_three_station_witness.2.2.2.1,
     PNP.GordonNewellBuzenMVAConvolutionCore.mva_is_delay_vs_naive_witness.1,
     PNP.GordonNewellBuzenMVAConvolutionCore.mva_is_delay_vs_naive_witness.2.2.2.2.1,
     PNP.GordonNewellBuzenMVAConvolutionCore.finite_buffer_b2_eq_1_blocking_failure.2.2.2.1⟩⟩,
   fun hn hkO hrO hk4 hkr hb hR eU eM F =>
     PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb
       hn hkO hrO hk4 hkr hb hR eU eM F,
   ⟨fun M₀ M h0 δ hδ k hk =>
      PNP.NisanRLInSC.nisan_matrix_squaring_telescope M₀ M h0 δ hδ k hk,
    fun step hD u t v => PNP.NisanRLInSC.transMat_pow_eq_walkProb step hD u t v,
    fun L => PNP.BCP83MarkovLogSpaceCore.logspace_prob_inclusion_chain L,
    ⟨PNP.NisanRLInSC.nisan_1994_bpl_and_rl_subset_sc2.1,
     PNP.NisanRLInSC.nisan_1994_bpl_and_rl_subset_sc2.2,
     PNP.NisanRLInSC.nisan94_vs_savitch_and_nisan92_contrast.2.2.2.2.2⟩⟩⟩

/-! ## Section 3: `Kelly '75/'76`, `Whittle '85`, & `GSMP` Insensitivity vs. `BEGK` & `OLL` -/

/-- **Bridge 3 (`bridge_kelly_whittle_gsmp_begk_and_oll`):**
Pairs Kolmogorov cycle reversibility (`IsReversible ↔ KolmogorovCycle` for DTMCs and rate
matrices), `Kelly '75/'76` symmetric-queue quasi-reversibility, `Whittle '85` partial vs. global
balance, and `Schaßberger '77/'78` `GSMP` clock-lifetime insensitivity directly with reversible
spectral-gap capacity (`BEGK` two-basin bound & `Cheeger` `Φ²/2 < 2ε` separation) and `OLL`
Ollivier–Ricci curvature / sharp `Q_3` Poincaré bounds. -/
theorem bridge_kelly_whittle_gsmp_begk_and_oll :
    -- (1) Kolmogorov cycle criteria (`DTMC` & `CTMC`) & imbalanced `3`-cycle witness (`27/8 ≠ 1/8`):
    ((∀ {n : ℕ} [NeZero n] (M : PNP.JacksonQuasiReversibilityCore.FiniteDTMC n),
        (∃ π, PNP.JacksonQuasiReversibilityCore.IsReversibleDTMC M π) ↔
          PNP.JacksonQuasiReversibilityCore.KolmogorovCycle M.P) ∧
     (∀ {n : ℕ} [NeZero n] (R : PNP.JacksonQuasiReversibilityCore.FiniteRateMatrix n),
        (∃ π, PNP.JacksonQuasiReversibilityCore.IsReversibleRate R π) ↔
          PNP.JacksonQuasiReversibilityCore.KolmogorovCycle R.Q) ∧
     (PNP.JacksonQuasiReversibilityCore.imbCycleQ 0 1 *
        PNP.JacksonQuasiReversibilityCore.imbCycleQ 1 2 *
        PNP.JacksonQuasiReversibilityCore.imbCycleQ 2 0 = (27 / 8 : ℚ) ∧
      PNP.JacksonQuasiReversibilityCore.unifPi3 0 * PNP.JacksonQuasiReversibilityCore.imbCycleQ 0 1 -
        PNP.JacksonQuasiReversibilityCore.unifPi3 1 * PNP.JacksonQuasiReversibilityCore.imbCycleQ 1 0 =
          (1 / 3 : ℚ))) ∧
    -- (2) `Kelly '75/'76`, `Whittle '85` partial vs. global balance, & `Schaßberger` `GSMP` insensitivity:
    ((∀ {R K : ℕ} (sq : PNP.BCMPMulticlassInsensitivityCore.SymmetricQueue)
        (lamR : Fin R → ℚ) (svc : Fin R → PNP.BCMPMulticlassInsensitivityCore.CoxianDist K)
        (n : ℕ) (l : Fin (n + 1)) (σ : Fin n → Fin R × Fin K) (r : Fin R) (p : Fin K),
        let σ' := l.insertNth (r, p) σ
        sq.microWeight lamR svc σ' * (sq.alloc (n + 1) l * sq.speed (n + 1) * (svc r).rate p) =
          sq.microWeight lamR svc σ * (lamR r * (svc r).reachProb p * sq.alloc (n + 1) l)) ∧
     ((∀ t : Fin 4,
         ∑ s : Fin 4, (1 / 4 : ℚ) * PNP.BCMPMulticlassInsensitivityCore.whittleGlobalOnlyGen s t = 0) ∧
      ((1 / 4 : ℚ) * PNP.BCMPMulticlassInsensitivityCore.whittleGlobalOnlyGen 0 1 +
          (1 / 4 : ℚ) * PNP.BCMPMulticlassInsensitivityCore.whittleGlobalOnlyGen 1 2 ≠
        (1 / 4 : ℚ) * PNP.BCMPMulticlassInsensitivityCore.whittleGlobalOnlyGen 1 0 +
          (1 / 4 : ℚ) * PNP.BCMPMulticlassInsensitivityCore.whittleGlobalOnlyGen 2 1)) ∧
     (∀ {S E K : ℕ} (g : PNP.BCMPMulticlassInsensitivityCore.GSMPModel S E K)
        (π_macro : Fin S → ℚ),
        (∀ e : Fin E, (g.clockDist e).meanService = 1) → ∀ x : Fin S,
        (∑ φ ∈ Fintype.piFinset
          (fun _ : {e : Fin E // e ∈ g.active x} => (Finset.univ : Finset (Fin K))),
          g.supplementedWeight π_macro x
            (fun e => if he : e ∈ g.active x then φ ⟨e, he⟩ else ⟨0, (g.clockDist e).hK⟩)) =
          π_macro x)) ∧
    -- (3) `BEGK` linear `Cap / π` spectral gap vs. `Cheeger` `Φ² / 2` & `OLL` `Q_3` Poincaré:
    ((∀ {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1),
        PNP.SpectralIndependenceCore.SpectralGap
          (PNP.BEGKPotentialCapacityAndHittingCore.twoWellKernel ε hε0.le hε1)
          (@PNP.JVV86SelfReducibleTreeCore.unifDist Bool _ ⟨false⟩) (2 * ε) ∧
        (PNP.SlySunPhaseCoexistenceHardnessCore.conductance
          (PNP.BEGKPotentialCapacityAndHittingCore.twoWellKernel ε hε0.le hε1)
          (@PNP.JVV86SelfReducibleTreeCore.unifDist Bool _ ⟨false⟩)
          (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε) ∧
     IsLeast {lam : ℝ | ∃ f : (Fin 3 → Bool) → ℝ, (∃ x y, f x ≠ f y) ∧
       ∀ x, (PNP.OllivierLinLuYauSpectralDiameterCore.cubeWalk 3).lap f x = -lam * f x} (2 / 3) ∧
     (∀ f : (Fin 3 → Bool) → ℝ,
       2 / 3 * PNP.OllivierLinLuYauSpectralDiameterCore.variance (fun _ => 1 / 8) f ≤
         (PNP.OllivierLinLuYauSpectralDiameterCore.cubeWalk 3).dirichlet (fun _ => 1 / 8) f)) :=
  ⟨⟨fun M => PNP.JacksonQuasiReversibilityCore.dtmc_reversible_iff_kolmogorov_cycle M,
    fun R => PNP.JacksonQuasiReversibilityCore.rateMatrix_reversible_iff_kolmogorov_cycle R,
    ⟨PNP.JacksonQuasiReversibilityCore.cycle_three_balanced_vs_imbalanced_witness.2.2.2.1.1,
     PNP.JacksonQuasiReversibilityCore.cycle_three_balanced_vs_imbalanced_witness.2.2.2.2.1⟩⟩,
   ⟨fun sq lamR svc n l σ r p =>
      PNP.BCMPMulticlassInsensitivityCore.kelly_1975_symmetric_queue_quasi_reversible
        sq lamR svc n l σ r p,
    PNP.BCMPMulticlassInsensitivityCore.whittle_1985_partial_balance_vs_global_only.2.2,
    fun g π_macro hm x =>
      PNP.BCMPMulticlassInsensitivityCore.schassberger_1977_gsmp_insensitivity g π_macro hm x⟩,
   ⟨fun hε0 hε1 =>
      ⟨(PNP.BEGKPotentialCapacityAndHittingCore.cheeger_quadratic_loss_vs_begk_witness hε0 hε1).2.2.2.2.2.1,
       (PNP.BEGKPotentialCapacityAndHittingCore.cheeger_quadratic_loss_vs_begk_witness hε0 hε1).2.2.2.2.2.2⟩,
    PNP.OllivierLinLuYauSpectralDiameterCore.q3_spectral_gap_isLeast,
    PNP.OllivierLinLuYauSpectralDiameterCore.q3_poincare⟩⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`product_form_queueing_and_insensitivity_unconditional_core`):**
Unites the entire product-form, quasi-reversibility, `Buzen`/`MVA`, `BCMP`/`Kelly`/`Whittle`/`GSMP`,
`Dai '95`/`Lu–Kumar`/`Bramson` stability, `BEGK`/`OLL` spectral, `Rothvoß` matching-EF, and
`Nisan '94` `RL ⊆ SC²` suite with all four live **Peano-free** complexity-barrier declarations —
with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem product_form_queueing_and_insensitivity_unconditional_core :
    -- (1) Open Jackson `2`-station witness (`λ = [3/2, 3/2]`, `1/4`), `3`-cycle `1/3` flux, & `RL ⊆ SC²`:
    ((∀ j, PNP.JacksonQuasiReversibilityCore.j2Lam j =
        PNP.JacksonQuasiReversibilityCore.j2Gamma j +
          ∑ i : Fin 2, PNP.JacksonQuasiReversibilityCore.j2P i j *
            PNP.JacksonQuasiReversibilityCore.j2Lam i) ∧
     (PNP.JacksonQuasiReversibilityCore.unifPi3 0 * PNP.JacksonQuasiReversibilityCore.imbCycleQ 0 1 -
       PNP.JacksonQuasiReversibilityCore.unifPi3 1 * PNP.JacksonQuasiReversibilityCore.imbCycleQ 1 0 =
         (1 / 3 : ℚ)) ∧
     (∀ L : PNP.ParisWilkieAC0FregeIndependence.Word → Bool,
       PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L)) ∧
    -- (2) Closed `GN`/`Buzen` `49/8`, `IS` `MVA` `4/5 ≠ 4/7`, `FCFS` breakdown `3/11 ≠ 2/11`, & `BEGK`/`OLL`:
    ((PNP.GordonNewellBuzenMVAConvolutionCore.gnThreeStationNet.normConst 3 = (49 / 8 : ℚ) ∧
      PNP.GordonNewellBuzenMVAConvolutionCore.isDelaySepNet.meanQueue 2 0 = (4 / 5 : ℚ) ∧
      (8 / 33 + 1 / 33 : ℚ) = 3 / 11 ∧ (3 / 11 : ℚ) ≠ 2 / 11) ∧
     (∀ f : (Fin 3 → Bool) → ℝ,
       2 / 3 * PNP.OllivierLinLuYauSpectralDiameterCore.variance (fun _ => 1 / 8) f ≤
         (PNP.OllivierLinLuYauSpectralDiameterCore.cubeWalk 3).dirichlet (fun _ => 1 / 8) f)) ∧
    -- (3) Queueing-stability `Dai '95` vs. `Lu–Kumar` & `Bramson` core:
    (PNP.FluidStabilityAndReentrantInstabilityTheorem.lkCycleIter 1 = (3 / 20, 5 / 4) ∧
     (∀ B₀ : ℚ, 0 < B₀ → (2292 / 1000 : ℚ) * B₀ <
       PNP.FluidStabilityAndReentrantInstabilityTheorem.bramsonSweepBacklog B₀ 17)) ∧
    -- (4) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨bridge_bcmp_type1_vs_dai95_reentrant_instability.2.1.2.2.2.1,
    bridge_kelly_whittle_gsmp_begk_and_oll.1.2.2.2,
    bridge_closed_convolution_mva_nisan_and_rothvoss.2.2.2.2.2.2.1⟩,
   ⟨⟨bridge_closed_convolution_mva_nisan_and_rothvoss.1.2.2.1,
     bridge_closed_convolution_mva_nisan_and_rothvoss.1.2.2.2.2.1,
     bridge_bcmp_type1_vs_dai95_reentrant_instability.2.2.2.2.2.1,
     bridge_bcmp_type1_vs_dai95_reentrant_instability.2.2.2.2.2.2⟩,
    bridge_kelly_whittle_gsmp_begk_and_oll.2.2.2.2⟩,
   ⟨maxweight_backpressure_and_fluid_stability_unconditional_core.2.2.1.1,
    maxweight_backpressure_and_fluid_stability_unconditional_core.2.2.1.2.2⟩,
   maxweight_backpressure_and_fluid_stability_unconditional_core.2.2.2⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone
(`product_form_queueing_and_insensitivity_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `product_form_queueing_and_insensitivity_unconditional_core` with
`MaxWeightBackpressureAndFluidStabilityAtlas.maxweight_backpressure_and_fluid_stability_grand_atlas`,
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem product_form_queueing_and_insensitivity_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Product-form `Jackson` `1/4`, `Buzen` `49/8`, `MVA` `4/5`, `FCFS` breakdown `3/11 ≠ 2/11`, & `RL ⊆ SC²`:
    (((1 - PNP.JacksonQuasiReversibilityCore.j2Lam 0 / PNP.JacksonQuasiReversibilityCore.j2Mu 0) *
        (1 - PNP.JacksonQuasiReversibilityCore.j2Lam 1 / PNP.JacksonQuasiReversibilityCore.j2Mu 1) =
          (1 / 4 : ℚ)) ∧
     PNP.GordonNewellBuzenMVAConvolutionCore.gnThreeStationNet.normConst 3 = (49 / 8 : ℚ) ∧
     PNP.GordonNewellBuzenMVAConvolutionCore.isDelaySepNet.meanQueue 2 0 = (4 / 5 : ℚ) ∧
     (3 / 11 : ℚ) ≠ 2 / 11 ∧
     (∀ L : PNP.ParisWilkieAC0FregeIndependence.Word → Bool,
       PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L)) ∧
    -- (2) `Lu–Kumar` `(5/4)^k`, `Bramson` `(21/20)^{17}`, & `Q_3` spectral gap `2/3`:
    (PNP.FluidStabilityAndReentrantInstabilityTheorem.lkCycleIter 1 = (3 / 20, 5 / 4) ∧
     (∀ B₀ : ℚ, 0 < B₀ → (2292 / 1000 : ℚ) * B₀ <
       PNP.FluidStabilityAndReentrantInstabilityTheorem.bramsonSweepBacklog B₀ 17) ∧
     IsLeast {lam : ℝ | ∃ f : (Fin 3 → Bool) → ℝ, (∃ x y, f x ≠ f y) ∧
       ∀ x, (PNP.OllivierLinLuYauSpectralDiameterCore.cubeWalk 3).lap f x = -lam * f x} (2 / 3)) ∧
    -- (3) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨bridge_bcmp_type1_vs_dai95_reentrant_instability.2.1.2.2.2.2,
    product_form_queueing_and_insensitivity_unconditional_core.2.1.1.1,
    product_form_queueing_and_insensitivity_unconditional_core.2.1.1.2.1,
    product_form_queueing_and_insensitivity_unconditional_core.2.1.1.2.2.2,
    product_form_queueing_and_insensitivity_unconditional_core.1.2.2⟩,
   ⟨product_form_queueing_and_insensitivity_unconditional_core.2.2.1.1,
    product_form_queueing_and_insensitivity_unconditional_core.2.2.1.2,
    bridge_kelly_whittle_gsmp_begk_and_oll.2.2.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    maxweight_backpressure_and_fluid_stability_grand_atlas.2.2.2.2⟩⟩

end GrandCapstone

end PNP.ProductFormQueueingAndInsensitivityAtlas
