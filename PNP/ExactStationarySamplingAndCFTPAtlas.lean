/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProppWilsonMonotoneCFTPCore
import PNP.FillInterruptibleExactSamplingCore
import PNP.FossTweedieBackwardSRSAndAntiCFTPCore
import PNP.JVV86CountSampleEquivTheorem
import PNP.CountSampleEquivJVV86Atlas
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.SamplingPhaseTransitionJVV86Atlas
import PNP.AKLLR79CoverTimeAndUTSCore
import PNP.PolarizingRandomWalkCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Exact Stationary Sampling, Coupling From the Past (`CFTP`), & Complexity Atlas

This zero-direct-Mathlib capstone module synthesizes the three exact-stationary-sampling and CFTP
core libraries (`ProppWilsonMonotoneCFTPCore`, `FillInterruptibleExactSamplingCore`, and
`FossTweedieBackwardSRSAndAntiCFTPCore`) with the repository's counting–sampling, spectral
independence, localization/MLSI, phase-transition, universal-traversal/polarizing-walk, and
complexity-barrier infrastructure:

1. **Monotone CFTP, Patience Bias, Fill '98, `FMMR '00`, `Wilson '00` Read-Once Coupling, & JVV '86
   Exact Upgrade (`Section 1`):**
   - Synthesizes `Propp–Wilson '96/'98` backward monotone grand coupling, extremal sandwiching,
     exponential coalescence under unbounded doubling, and unique stationarity, alongside the
     exact `T = 2` reversible monotone patience-bias counterexample (`TV_bias = 5/24 > 0`) and
     rigorous separation from Letac / `Diaconis–Freedman '99` injective `ρ`-contractions (`2^{-10} =
     1/1024 > 0`, `3^{-10} = 1/59049 > 0`, never hitting `1/3`).
   - Bridges directly into `Fill '98` time-reversed interruptible sampling (exact `0` bias across
     `z₀ ∈ {0, 1, 2}` with acceptance probabilities `2/3`, `2/9`, `2/3`), `FMMR '00` generalized
     Fill–user / rejection equivalence, `Wilson '00` read-once geometric convergence at rate
     `(1 / 2)^M`, and `PNP.JVV86CountSampleEquivTheorem` / `PNP.CountSampleEquivJVV86Atlas` exact
     rejection and `#P`-sampling upgrades (`HasFPRAS ↔ HasFPAUS`, `multUniform_rejection_exact_uniform`).
2. **`Loynes '62`, `Foss–Tweedie '98`, `Häggström–Nelander '99`, & `Murdoch–Green '98` (`Section 2`):**
   - Synthesizes `Loynes '62` backward Lindley replay and its explicit non-Doeblin non-uniformity
     separation (`∀ T ξ, ∃ x ≥ 0` not coalesced with `0`), the `Foss–Tweedie '98` equivalence
     `HasCoalescingBlockSRS K ↔ HasDoeblinMinorization K ↔ IsUniformlyErgodic K` (plus
     `bijection_coupling_never_coalesces`), `Häggström–Nelander '99` crossed anti-monotone CFTP on
     `K_2` (`[1/3, 1/3, 1/3, 0]`, `0 < Pr[C_2]`) and `P_3` (`5` ISets, `0 < Pr[C_3]`), and
     `Murdoch–Green '98` multigamma `k`-image collapse & grid-discretization envelopes.
   - Connects directly to `SpectralIndependenceCore.varianceFactorization_implies_glauber_spectralGap`,
     `ChenEldanLocalizationMLSICore` (`#k-SAT` LLL strict separation at `k = 20`, `demo3CNF` = `12`),
     and `SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core`.
3. **Derandomized & Exact Randomized Walk Bridges (`Section 3`):**
   - Unites backward exact-sampling stochastic walks with deterministic `O(d² n³ log(n d))`
     universal traversal sequences (`PNP.AKLLR79CoverTimeAndUTSCore`) and `O(t² polylog)`
     polarizing-walk PRGs (`PNP.PolarizingRandomWalkCore`).
4. **Peano-Free Unconditional Core & Four-Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live Peano-free complexity-barrier theorems:
     `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
     `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, plus
     Peano-free `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single
     capstone theorem (`exact_stationary_sampling_and_cftp_grand_atlas`) uniting the unconditional
     core with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
     `AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
     `SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas`.

## Verified Literature (`10` Crossref DOIs, `0` Preprints)

- James G. Propp and David B. Wilson (1996), *Exact Sampling with Coupled Markov Chains and
  Applications to Statistical Mechanics*, *Random Struct. Algorithms* 9(1–2):223–252,
  `doi:10.1002/(SICI)1098-2418(199608/09)9:1/2<223::AID-RSA14>3.0.CO;2-O`.
- James G. Propp and David B. Wilson (1998), *How to Get a Perfectly Random Sample from a Generic
  Markov Chain and Generate a Random Spanning Tree of a Directed Graph*, *J. Algorithms*
  27(2):170–217, `doi:10.1006/jagm.1997.0917`.
- Persi Diaconis and David Freedman (1999), *Iterated Random Functions*, *SIAM Rev.* 41(1):45–76,
  `doi:10.1137/S0036144598338446`.
- James Allen Fill (1998), *An Interruptible Algorithm for Perfect Sampling via Markov Chains*,
  *Ann. Appl. Probab.* 8(1):131–162, `doi:10.1214/aoap/1027961037`.
- James Allen Fill, Motoya Machida, Duncan J. Murdoch, and Jeffrey S. Rosenthal (2000),
  *Extension of Fill's Perfect Rejection Sampling Algorithm to General Chains*, *Random Struct.
  Algorithms* 17(3–4):290–316, `doi:10.1002/1098-2418(200010/12)17:3/4<290::AID-RSA6>3.0.CO;2-Q`.
- David Bruce Wilson (2000), *How to Randomize Coupling from the Past*, *Random Struct.
  Algorithms* 16(1):85–113, `doi:10.1002/(SICI)1098-2418(200001)16:1<85::AID-RSA6>3.0.CO;2-H`.
- S. G. Foss and R. L. Tweedie (1998), *Perfect Simulation and Backward Coupling*, *Commun. Stat.
  Stoch. Models* 14(1–2):187–203, `doi:10.1080/15326349808807466`.
- R. M. Loynes (1962), *The Stability of a Queue with Non-Independent Inter-Arrival and Service
  Times*, *Math. Proc. Camb. Phil. Soc.* 58(3):497–520, `doi:10.1017/S0305004100036781`.
- Olle Häggström and Karin Nelander (1999), *On Exact Simulation of Markov Random Fields Using
  Coupling from the Past*, *Scand. J. Stat.* 26(3):395–411, `doi:10.1111/1467-9469.00156`.
- D. J. Murdoch and P. J. Green (1998), *Exact Sampling from a Continuous State Space*, *Scand. J.
  Stat.* 25(3):483–502, `doi:10.1111/1467-9469.00116`.

## Prior-Art Credits & Honest Barrier Scoping

- Strictly credits and deducts:
  `mt0-svg/stochastic-bco` (`BcoDim/Stage/Item5/Cftp.lean`),
  `cslib-community/cslib-frontier` (`ExactSampler.lean`),
  `google-deepmind/formal-papers` (`StrongStationaryTime.lean`, `StationaryLindley.lean`), and
  `nikhgarg/EconCSLib` (`RemotePastCausalUniqueness.lean`).
- **Barrier Honesty:** Finite-state exact sampling (`CFTP`, Fill '98, `FMMR '00`, `Wilson '00`),
  `Foss–Tweedie '98` ergodicity characterizations, `JVV86` counting–sampling equivalence, and
  derandomized traversal/PRG constructions do not establish unconditional `P ≠ NP` or non-uniform
  `P/poly` circuit lower bounds.
-/

set_option autoImplicit false

namespace PNP.ExactStationarySamplingAndCFTPAtlas

open PNP.JVV86SelfReducibleTreeCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.SpectralIndependenceCore
open PNP.ProppWilsonMonotoneCFTPCore
open PNP.FillInterruptibleExactSamplingCore
open PNP.FossTweedieBackwardSRSAndAntiCFTPCore

/-! ## Section 1: Monotone CFTP, Fill '98, `Wilson '00`, & JVV '86 Exact-Upgrade Bridge -/

section MonotoneFillWilsonAndJVV86

/-- **Bridge 1 (`bridge_monotone_fill_wilson_and_jvv86_exact_upgrade`):**
Unites:
1. `Propp–Wilson '96/'98` unbounded backward-doubling unbiasedness, unique stationarity, the
   exact `T = 2` reversible monotone patience-bias witness (`TV_bias = 5/24 > 0`), and the
   Letac / `Diaconis–Freedman '99` injective-contraction separation (`2^{-10} = 1/1024 > 0`);
2. `Fill '98` zero-bias across all roots `z₀ ∈ {0, 1, 2}` on the same `patienceChain` (`2/3, 2/9,
   2/3`), `FMMR '00` generalized Fill–user / rejection equivalence, and `Wilson '00` read-once
   `(1/2)^M` convergence;
3. `PNP.JVV86CountSampleEquivTheorem.jvv86_count_sample_equiv` (`HasFPRAS ↔ HasFPAUS`) and
   `PNP.CountSampleEquivJVV86Atlas.count_sample_equiv_jvv86_grand_atlas` exact `#P` and
   multiplicative-to-exact rejection upgrades (`K_{3, 3}` and `C_4` combinatorial witnesses). -/
theorem bridge_monotone_fill_wilson_and_jvv86_exact_upgrade :
    -- (1) `Propp–Wilson '96/'98` unbounded CFTP, patience bias `5/24 > 0`, & Letac contrast:
    ((∀ {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
        (C : RandomMapChain S U) {π : RatDist S} (_hstat : IsStationary C.inducedKernel π)
        (T₀ : Nat) (x₀ : S) (_hpos : 0 < probEvent (iidDist C.μ T₀) (coalesced C.f T₀))
        (k : Nat) (_hk : 1 ≤ k),
        (probEvent (iidDist C.μ (k * T₀)) fun us => !coalesced C.f (k * T₀) us) ≤
          (1 - probEvent (iidDist C.μ T₀) (coalesced C.f T₀)) ^ k ∧
        (∑ y : S, |π.p y - cftpSubdist C (k * T₀) x₀ y| ≤
          (1 - probEvent (iidDist C.μ T₀) (coalesced C.f T₀)) ^ k) ∧
        ∃ hpk : 0 < probEvent (iidDist C.μ (k * T₀)) (coalesced C.f (k * T₀)),
          tvDist (cftpCondDist C (k * T₀) x₀ hpk) π ≤
            (1 - probEvent (iidDist C.μ T₀) (coalesced C.f T₀)) ^ k) ∧
     (tvDist patienceAbortDist patiencePi = 5 / 24 ∧
      (0 : ℚ) < tvDist patienceAbortDist patiencePi) ∧
     (∀ us : Fin 10 → Bool,
       |bwdEval letacBinaryStep 10 us 1 - bwdEval letacBinaryStep 10 us 0| = 1 / 1024 ∧
       bwdEval letacBinaryStep 10 us 1 ≠ bwdEval letacBinaryStep 10 us 0)) ∧
    -- (2) `Fill '98` zero-bias, `FMMR '00` Fill–user/rejection equivalence, & `Wilson '00`:
    ((probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
          patienceChain_stationary 2 0) (fillAccept patienceChain 2 0) = 2 / 3 ∧
      probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
          patienceChain_stationary 2 1) (fillAccept patienceChain 2 1) = 2 / 9 ∧
      probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
          patienceChain_stationary 2 2) (fillAccept patienceChain 2 2) = 2 / 3 ∧
      ∀ z₀ : Fin 3,
        ∃ hacc : 0 < probEvent
            (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 z₀)
            (fillAccept patienceChain 2 z₀),
          tvDist (fillCondDist patienceChain patiencePi patiencePi_pos
            patienceChain_stationary 2 z₀ hacc) patiencePi = 0) ∧
     (∃ (hpos : 0 < probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2))
        (hnon : 0 < probEvent (iidDist patienceChain.μ 2) (fun u => !coalesced patienceChain.f 2 u)),
        ∀ M : Nat,
          tvDist (wilson00ReadOnceTruncDist patienceChain 2 0 hpos hnon M) patiencePi ≤
            (1 / 2 : ℚ) ^ M)) ∧
    -- (3) Live `JVV86` equivalence (`HasFPRAS ↔ HasFPAUS`) & exact rejection upgrade:
    ((∀ {R : PolyBalancedSelfReducible}
        {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
        {hdepthAll : ∀ x y,
          @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y ≤ R.depthBound.eval (R.size x) + 1}
        {hnonemptyAll : ∀ x y,
          0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y}
        (M : PNP.JVV86CountSampleEquivTheorem.JVVPolyReductionModel R hnonemptyW
          hdepthAll hnonemptyAll),
        PNP.JVV86CountSampleEquivTheorem.HasFPRAS M ↔
          PNP.JVV86CountSampleEquivTheorem.HasFPAUS M) ∧
     (∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
        (T : SelfReducibleTree Node Witness) (k : Nat) (x : Node),
        T.depth x ≤ k → (hc : 0 < T.count x) →
          tvDist (PNP.JVV86CountSampleEquivTheorem.jvvDetCounterSample T
            (fun y => (T.count y : ℚ)) (fun _ => Nat.cast_nonneg _) k x)
            (T.unifWitness x hc) = 0) ∧
     (PNP.JVV86CountSampleEquivTheorem.k33MatchingTree.count [] = 6 ∧
      PNP.JVV86CountSampleEquivTheorem.c4IndSetTree.count [] = 7)) := by
  refine ⟨⟨fun {_ _ _ _ _ _} C {_} hstat T₀ x₀ hpos k hk =>
      proppWilson_unbounded_cftp_exact C hstat T₀ x₀ hpos k hk,
    ⟨patienceChain_T2_abort_tv_bias.2.2.2.1, patienceChain_T2_abort_tv_bias.2.2.2.2⟩,
    fun us => ⟨(letacBinary_t10_nonzero.2.1 us).1, (letacBinary_t10_nonzero.2.1 us).2.2⟩⟩,
   ⟨patienceChain_fill98_zero_bias_all_roots,
    ⟨patienceChain_wilson00_L2_identity.choose,
     patienceChain_wilson00_L2_identity.choose_spec.choose,
     patienceChain_wilson00_L2_identity.choose_spec.choose_spec.2⟩⟩,
   ⟨fun {_ _ _ _} M => PNP.JVV86CountSampleEquivTheorem.jvv86_count_sample_equiv M,
    fun {_ _ _ _ _} T k x hdx hc =>
      PNP.CountSampleEquivJVV86Atlas.count_sample_equiv_jvv86_grand_atlas.exact_upgrade.1 T k x hdx
        hc,
    ⟨let ga := PNP.CountSampleEquivJVV86Atlas.count_sample_equiv_jvv86_grand_atlas
     ga.concrete_witnesses_and_sharpness.1,
     let ga := PNP.CountSampleEquivJVV86Atlas.count_sample_equiv_jvv86_grand_atlas
     ga.concrete_witnesses_and_sharpness.2.1⟩⟩⟩

end MonotoneFillWilsonAndJVV86

/-! ## Section 2: `Foss–Tweedie '98`, Anti-Monotone `CFTP`, & Phase-Transition Bridge -/

section FossTweedieAntiCFTPAndPhaseTransitions

/-- **Bridge 2 (`bridge_foss_tweedie_anti_cftp_and_phase_transition`):**
Unites:
1. `Loynes '62` non-uniformity on `ℚ ≥ 0` and `Foss–Tweedie '98` equivalence
   (`HasCoalescingBlockSRS K ↔ HasDoeblinMinorization K ↔ IsUniformlyErgodic K` and
   `HasCoalescingBackwardSRS K → IsUniformlyErgodic K`), plus `bijection_coupling_never_coalesces`;
2. `Häggström–Nelander '99` crossed hardcore envelope `K_2` (`[1/3, 1/3, 1/3, 0]`, positive
   `2`-step coalescence) and `P_3` (`5` ISets, positive `3`-step coalescence), plus `Murdoch–Green '98`
   multigamma `k`-image collapse & discrete grid envelopes;
3. `SpectralIndependenceCore.varianceFactorization_implies_glauber_spectralGap`,
   `ChenEldanLocalizationMLSICore` (`#k-SAT` LLL strict separation at `k = 20`, `demo3CNF` = `12`),
   and Peano-free `SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core`. -/
theorem bridge_foss_tweedie_anti_cftp_and_phase_transition :
    -- (1) `Loynes '62` non-uniformity & `Foss–Tweedie '98` characterization:
    ((∀ (T : Nat) (ξ : Fin T → ℚ),
        ∃ x : ℚ, 0 ≤ x ∧ bwdEval lindleyStep T ξ x ≠ bwdEval lindleyStep T ξ 0) ∧
     (∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (K : S → RatDist S),
        (HasCoalescingBlockSRS K ↔ HasDoeblinMinorization K) ∧
        (HasDoeblinMinorization K ↔ IsUniformlyErgodic K) ∧
        (HasCoalescingBackwardSRS K → IsUniformlyErgodic K))) ∧
    -- (2) `Häggström–Nelander '99` `K_2` / `P_3` witnesses & `Murdoch–Green '98` grid envelope:
    ((let μK2 := hardcoreGibbs k2Graph 1 (by norm_num)
      μK2.p (fun _ => false) = 1 / 3 ∧
      μK2.p (fun _ => true) = 0 ∧
      0 < probEvent (iidDist (hcGlauberChain (by omega) k2Graph).μ 2)
        (coalesced (hcGlauberChain (by omega) k2Graph).f 2) ∧
      (indSetConfigs p3Graph).card = 5 ∧
      0 < probEvent (iidDist (hcGlauberChain (by omega) p3Graph).μ 3)
        (coalesced (hcGlauberChain (by omega) p3Graph).f 3)) ∧
     (∀ {U : Type} {φ : ℚ → U → ℚ} (_hmono : IsMonotoneStep φ) {M : Nat} (_hM : 0 < M)
        (T : Nat) (us : Fin T → U) {l x h : ℚ}, l ≤ x → x ≤ h →
        bwdEval (fun s u => gridFloor M (φ s u)) T us l ≤ bwdEval φ T us x ∧
        bwdEval φ T us x ≤ bwdEval (fun s u => gridCeil M (φ s u)) T us h)) ∧
    -- (3) Spectral independence, `MLSI` / `#k-SAT` LLL separation, & phase-transition core:
    ((∀ {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam) {C : ℚ}
        (hC : 0 < C), HasVarianceFactorization G lam hlam C →
        SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) (1 / (C * (n : ℚ)))) ∧
     (PNP.ChenEldanLocalizationMLSICore.InFGYZRegime 20 2 ∧
      PNP.ChenEldanLocalizationMLSICore.ksatCount PNP.ChenEldanLocalizationMLSICore.demo3CNF = 12) ∧
     (treeUniquenessThreshold 3 = 4 ∧ treeUniquenessThreshold 4 = 27 / 16)) :=
  ⟨⟨loynes_lindley_not_uniform_coalescent,
    fun K => fossTweedie98_cftp_iff_doeblin_uniform_ergodic K⟩,
   ⟨⟨k2_and_p3_anti_monotone_cftp_witness.1.1,
     k2_and_p3_anti_monotone_cftp_witness.1.2.2.2.1,
     k2_and_p3_anti_monotone_cftp_witness.1.2.2.2.2.2,
     k2_and_p3_anti_monotone_cftp_witness.2.1,
     k2_and_p3_anti_monotone_cftp_witness.2.2.2.2⟩,
    fun {_ _} hmono {_} hM T us {_ _ _} hlx hxh =>
      murdochGreen98_grid_dominating_envelope hmono hM T us hlx hxh⟩,
   ⟨fun {_} hn G lam hlam {_} hC hvf =>
      (varianceFactorization_implies_glauber_spectralGap hn G lam hlam hC hvf).1,
    ⟨PNP.ChenEldanLocalizationMLSICore.fgyz_jpv_hwy_strict_separation_k20.1,
     PNP.ChenEldanLocalizationMLSICore.demo3CNF_ksat_count_witness.1⟩,
    PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core.1.1,
    PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core.1.2.1⟩⟩

end FossTweedieAntiCFTPAndPhaseTransitions

/-! ## Section 3: Universal Traversal Sequences (`AKLLR '79`) & Polarizing-Walk `PRG` (`CHHL '19`) -/

section DerandomizedRandomWalkBridges

/-- **Bridge 3 (`bridge_cftp_and_derandomized_walks`):**
Bridges backward exact Markov-chain sampling (`CFTP`, `Foss–Tweedie '98`) with deterministic and
low-seed derandomized walk constructions across the repository:
1. `AKLLR '79` (`PNP.AKLLR79CoverTimeAndUTSCore`): existence of a single polynomial-length
   Universal Traversal Sequence of length `≤ 12 · d² · n³ · (log₂(n · d) + 1)` covering all
   connected `d`-regular graphs on `m ∈ [1, n]` vertices;
2. `CHHL '19` (`PNP.PolarizingRandomWalkCore`): explicit polarizing-walk pseudorandom generator
   `(1 / invEps)`-fooling functions with bounded restricted Fourier `L_1` weight using seed length
   `O(t² · polylog(n · A · t / ε))`. -/
theorem bridge_cftp_and_derandomized_walks :
    -- (1) `AKLLR '79` all-sizes polynomial-length Universal Traversal Sequence:
    ((∀ (n d : Nat), 0 < n → 0 < d →
        ∃ U : List (Fin d),
          U.length = PNP.AKLLR79CoverTimeAndUTSCore.utsAllLen n d ∧
          ∀ m : Nat, 1 ≤ m → m ≤ n →
            PNP.AKLLR79GraphRandomWalkCore.IsUniversalTraversalSeq m d U) ∧
     (∀ (n d : Nat), 1 ≤ n → 1 ≤ d →
        PNP.AKLLR79CoverTimeAndUTSCore.utsAllLen n d ≤
          12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1))) ∧
    -- (2) `CHHL '19` polarizing-walk PRG theorem:
    (∀ {n A_nat tNat invEps : Nat},
      1 ≤ n → 1 ≤ A_nat → 1 ≤ tNat → 1 ≤ invEps →
      ∀ {f : (Fin n → Bool) → ℝ},
        (∀ z : Fin n → Bool, |f z| ≤ 1) →
        (∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
          PNP.RazTalAC0FourierTailCore.fourierL1Level
            (PNP.RazTalAC0FourierTailCore.restrictFn f ρ) k ≤
            (A_nat : ℝ) * (tNat : ℝ) ^ k) →
        |(PNP.PolarizingRandomWalkCore.distExpectR
              (PNP.NisanZuckermanExtractorCore.unifDist
                (Fin (PNP.PolarizingRandomWalkCore.chhlSeedLen n A_nat tNat invEps) → Bool))
              (fun seed => f (PNP.PolarizingRandomWalkCore.chhlPRG n A_nat tNat invEps seed))) -
            PNP.ForrelationQuantumQueryCore.uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ) ∧
          PNP.PolarizingRandomWalkCore.chhlSeedLen n A_nat tNat invEps ≤
            2 * 256 * tNat ^ 2 *
              (Nat.clog 2 (4 * n * invEps + 2) + 2) *
              (Nat.clog 2 (8 * PNP.PolarizingRandomWalkCore.chhlSteps n tNat invEps *
                n * A_nat * invEps + 512 * n * tNat ^ 2 + 2) + 8)) :=
  ⟨⟨PNP.AKLLR79CoverTimeAndUTSCore.akllr79_exists_poly_uts_all_sizes,
    PNP.AKLLR79CoverTimeAndUTSCore.utsAllLen_le_poly⟩,
   fun {_ _ _ _} hn hA ht heps {_} hf hL1 =>
     PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem hn hA ht heps hf hL1⟩

end DerandomizedRandomWalkBridges

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`exact_stationary_sampling_and_cftp_unconditional_core`):**
Unites the entire three-module exact-stationary-sampling and CFTP suite (monotone CFTP, `5/24`
patience bias, `Fill '98` `0`-bias elimination, `FMMR '00` / `Wilson '00` read-once coupling,
Letac `2^{-10}` separation, `Loynes '62`, `Foss–Tweedie '98`, `Häggström–Nelander '99`, and
`Murdoch–Green '98`) plus `AKLLR '79` / `CHHL '19` and all four live **Peano-free**
complexity-barrier declarations (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability` ×2, and `GrandBarrierSynthesis` constructive separations) — with
**ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem exact_stationary_sampling_and_cftp_unconditional_core :
    -- (1) Exact sampling & CFTP quantitative witnesses (`5/24` bias vs. `Fill '98` `0` & `Wilson '00`):
    (tvDist patienceAbortDist patiencePi = 5 / 24 ∧
     probEvent (fillJointDist patienceChain patiencePi patiencePi_pos
         patienceChain_stationary 2 0) (fillAccept patienceChain 2 0) = 2 / 3 ∧
     (∀ z₀ : Fin 3,
       ∃ hacc : 0 < probEvent
           (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 z₀)
           (fillAccept patienceChain 2 z₀),
         tvDist (fillCondDist patienceChain patiencePi patiencePi_pos
           patienceChain_stationary 2 z₀ hacc) patiencePi = 0) ∧
     (∃ (hpos : 0 < probEvent (iidDist patienceChain.μ 2) (coalesced patienceChain.f 2))
        (hnon : 0 < probEvent (iidDist patienceChain.μ 2) (fun u => !coalesced patienceChain.f 2 u)),
        ∀ M : Nat,
          tvDist (wilson00ReadOnceTruncDist patienceChain 2 0 hpos hnon M) patiencePi ≤
            (1 / 2 : ℚ) ^ M)) ∧
    -- (2) `Foss–Tweedie '98` equivalence, `K_2` / `P_3` crossed CFTP, & uniqueness thresholds:
    ((∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (K : S → RatDist S),
        (HasCoalescingBlockSRS K ↔ HasDoeblinMinorization K) ∧
        (HasDoeblinMinorization K ↔ IsUniformlyErgodic K)) ∧
     (indSetConfigs p3Graph).card = 5 ∧
     treeUniquenessThreshold 3 = 4 ∧
     treeUniquenessThreshold 4 = 27 / 16) ∧
    -- (3) Live `AKLLR '79` UTS polynomial bound & `JVV86` `K_{3, 3}`/`C_4` combinatorial anchors:
    ((∀ (n d : Nat), 1 ≤ n → 1 ≤ d →
        PNP.AKLLR79CoverTimeAndUTSCore.utsAllLen n d ≤
          12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1)) ∧
     PNP.JVV86CountSampleEquivTheorem.k33MatchingTree.count [] = 6 ∧
     PNP.JVV86CountSampleEquivTheorem.c4IndSetTree.count [] = 7) ∧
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
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨bridge_monotone_fill_wilson_and_jvv86_exact_upgrade.1.2.1.1,
    bridge_monotone_fill_wilson_and_jvv86_exact_upgrade.2.1.1.1,
    bridge_monotone_fill_wilson_and_jvv86_exact_upgrade.2.1.1.2.2.2,
    bridge_monotone_fill_wilson_and_jvv86_exact_upgrade.2.1.2⟩,
   ⟨fun K => ⟨(bridge_foss_tweedie_anti_cftp_and_phase_transition.1.2 K).1,
      (bridge_foss_tweedie_anti_cftp_and_phase_transition.1.2 K).2.1⟩,
    bridge_foss_tweedie_anti_cftp_and_phase_transition.2.1.1.2.2.2.1,
    bridge_foss_tweedie_anti_cftp_and_phase_transition.2.2.2.2.1,
    bridge_foss_tweedie_anti_cftp_and_phase_transition.2.2.2.2.2⟩,
   ⟨bridge_cftp_and_derandomized_walks.1.2,
    bridge_monotone_fill_wilson_and_jvv86_exact_upgrade.2.2.2.2.1,
    bridge_monotone_fill_wilson_and_jvv86_exact_upgrade.2.2.2.2.2⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    by intro S invDenom F hsec P
       exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
    by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
         hP hn hs hsp hf hR
       exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
         hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone (`exact_stationary_sampling_and_cftp_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
capstone theorem uniting `exact_stationary_sampling_and_cftp_unconditional_core` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
`SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas`. -/
theorem exact_stationary_sampling_and_cftp_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Exact CFTP / Fill / Wilson quantitative invariants (`5/24` vs. `0`, `P_3` `5` ISets):
    (tvDist patienceAbortDist patiencePi = 5 / 24 ∧
     (∀ z₀ : Fin 3,
       ∃ hacc : 0 < probEvent
           (fillJointDist patienceChain patiencePi patiencePi_pos patienceChain_stationary 2 z₀)
           (fillAccept patienceChain 2 z₀),
         tvDist (fillCondDist patienceChain patiencePi patiencePi_pos
           patienceChain_stationary 2 z₀ hacc) patiencePi = 0) ∧
     (indSetConfigs p3Graph).card = 5 ∧
     treeUniquenessThreshold 3 = 4 ∧
     treeUniquenessThreshold 4 = 27 / 16) ∧
    -- (2) Consistency-scoped `GrandBarrierSynthesis`, non-extensional barrier, & phase transitions:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
     (∀ {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam) {γ : ℚ},
        SpectralGap
          (glauberKernel (show 0 < m + m by omega)
            (PNP.SlySunPhaseCoexistenceHardnessCore.completeBipartiteGraph m)
            lam (le_of_lt hlam))
          (hardcoreGibbs
            (PNP.SlySunPhaseCoexistenceHardnessCore.completeBipartiteGraph m)
            lam (le_of_lt hlam)) γ →
        γ ≤ 2 / ((1 + lam) ^ m - 1))) :=
  ⟨⟨exact_stationary_sampling_and_cftp_unconditional_core.1.1,
    exact_stationary_sampling_and_cftp_unconditional_core.1.2.2.1,
    exact_stationary_sampling_and_cftp_unconditional_core.2.1.2.1,
    exact_stationary_sampling_and_cftp_unconditional_core.2.1.2.2.1,
    exact_stationary_sampling_and_cftp_unconditional_core.2.1.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2,
    PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.ExactStationarySamplingAndCFTPAtlas
