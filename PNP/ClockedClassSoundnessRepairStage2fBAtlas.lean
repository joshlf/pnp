/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.ClockedOS17AndCLORS23PseudodetRepairBase
import PNP.ClockedOS17AndCLORS23PseudodetRepairCore
import PNP.ClockedCT21CTW23TargetedDerandRepairCore
import PNP.ClockedIW01BFNWUniformSubexpRepairCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Clocked Class Soundness Repair Atlas (`OS '17`–`CLORS '23`–`CT '21`–`CTW '23`–`CT '23`–`BFNW '93`–`IW '01`)

This module unifies the four `BinaryMachine`-clocked class soundness repair modules with the four
classical complexity-barrier modules (`PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`,
`PNP.PichVTC0AndVNC1Unprovability`, and `PNP.GrandBarrierSynthesis`), using **zero** direct
`import Mathlib.*` imports and **zero** Mathlib tactics, and isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
capstone theorem:

1. **Legacy Collapse Refutations (`Section 1`):**
   Unifies the concrete refutations showing why unclocked `Prop`-erased complexity carriers collapse:
   - Oliveira–Santhanam (*STOC '17*, `https://doi.org/10.1145/3055399.3055500`) and
     Chen–Lu–Oliveira–Ren–Santhanam (*FOCS '23*, `https://doi.org/10.1109/FOCS57990.2023.00074`)
     search/oracle/`AEPolyPseudodet`/`IOPolyPseudodet`/`DensePProperty` collapses;
   - Chen–Tell (*FOCS '21*, `https://doi.org/10.1109/FOCS52979.2021.00021`),
     Chen–Tell–Williams (*FOCS '23*, `https://doi.org/10.1109/FOCS57990.2023.00062`), and
     Chen–Tell (*STOC '23*, `https://doi.org/10.1145/3564246.3585215`) `PromiseRP`/`PromiseBPP`,
     `HasPolyCAPP`, `¬ PrBPPEqPrP`, sharp finite scaling at `(11, 4, 13)`, `EveryBPTIMERefutedAE`,
     and `verNP`/`amVer` collapse;
   - Babai–Fortnow–Nisan–Wigderson (*Comput. Complex. '93*, `https://doi.org/10.1007/BF01275486`)
     and Impagliazzo–Wigderson (*JCSS '01*, `https://doi.org/10.1006/jcss.2001.1780`) unconditional
     Chernoff collapse of `IoSubexpDerandomizes` & `HeurIoSubexpDerandBPP` for all polynomial `sz`
     together with `UniformSamplerFamily.sizeBound` decoupling.
2. **Clocked `Type 0` Carriers, Blindness, Anti-Collapse & Inhabitedness (`Section 2`):**
   Packages exact zero-step / prefix blindness (`T = 0` packet guards and `T ≤ 1` `false^4` CAPP
   guards), countable program-clock determinism, Cantor diagonal anti-collapse, and constructive
   inhabitedness across all four clocked modules.
3. **Re-Anchored Uniform Theorems & `BFNW` Repair Upgrade (`Section 3`):**
   Synthesizes the physical `RProg`/`SProg`/`BinaryMachine` compilers and re-anchored uniform
   theorems across all seven papers, including the direct upgrade of
   `PNP.ClockedBFNWPublishableProofsRepairCore.clocked_bfnw_main_dichotomy` to genuinely clocked
   `ClockedIoSubexpDerandomizes`.
4. **Peano-Free Complexity Barrier Synthesis (`Section 4`):**
   Connects the clocked soundness repair to `AlgebrizationBarrier`, `NaturalProofsBarrier`
   (Razborov–Rudich natural proofs), and `PichVTC0AndVNC1Unprovability` (`V⁰ ⊊ VTC⁰ ⊆ VNC¹`
   witnessing separation and conditional `TC0PRF`/`NC1PRF` lower-bound unprovability).
5. **Single Isolated Final Peano-Consistency Capstone (`Section 5`):**
   Integrates Sections 1–4 with `pa_cannot_prove_no_contradiction_trigger` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under a single
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2fBAtlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.OS17PseudodeterministicModelCore (StringProp IsInvPolyDense IsSubexpTimeBound)
open PNP.OS17SubexpConstructionsAndSharpnessTheorem (isNBitPrime)
open PNP.CTW23DerandomizationVsRefutationCore (UniformPromiseDecider)
open PNP.HeytingFPBinaryBridge (BMDeciderWitness BMDecidableInP BMTransducerWitness evalTransducer)
open PNP.ParisWilkieAC0FregeIndependence
  (NumTerm SigmaB0Form satSigmaB0 updateEnv singleLen isParityPrefixForm)
open PNP.SecondOrderBoundedArith
  (V0CalcProof VTC0Proof VNC1Proof V1Proof InUniformTC0 InUniformNC1 InNC1 phpSigmaB0Form
   BoolCircuitDAG circuitEncLen circuitEncLenTerm circuitWellFormedForm isPow2TableForm pow2Table)
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.VTC0AndVNC1KPTWitnessing (SecondOrderKPTProof ttBitAtWord circuitLBTTBodyS2)
open PNP.Depth3TC0AndPRFFrontier (tc0CompiledPolyBound)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.OracleTapeMachine (evalCode)
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool evalQBF)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity
   UsefulAgainstBitSize uniformHits isFirstHardProp razborov_rudich_natural_proofs_barrier)
open PNP.PichVTC0AndVNC1Unprovability
  (TC0PRF TC0PRFSecure NC1PRF NC1PRFSecure nc1CompiledPolyBound witnessedCircuitLBMatrix
   v0_vtc0_vnc1_unconditional_witnessing_contrast)
open PNP.AlgebrizationBarrier
  (algFixOracle algExtOracle AlgQueryTree mleExt pairOracle disjPred
   PolyTower boolVec boolToZMod andBool orBool IsPrimeModulus
   boolSupportCount honestSumcheckProver sumcheckVerify allFieldPoints arithQBFRound
   arithFormula algebrization_prevents_p_eq_np_and_p_neq_np
   three_barriers_p_vs_np_synthesis)

/-! ## Section 1: Unified Legacy Collapse Refutations -/

/-- **Unified Legacy Collapse Refutations (`clocked_repair_legacy_refutations_atlas`):**
Simultaneously proves all legacy unclocked class/collapse refutations across `OS '17`
(`https://doi.org/10.1145/3055399.3055500`), `CLORS '23`
(`https://doi.org/10.1109/FOCS57990.2023.00074`), `CT '21`
(`https://doi.org/10.1109/FOCS52979.2021.00021`), `CTW '23`
(`https://doi.org/10.1109/FOCS57990.2023.00062`), `CT '23`
(`https://doi.org/10.1145/3564246.3585215`), `BFNW '93`
(`https://doi.org/10.1007/BF01275486`), and `IW '01`
(`https://doi.org/10.1006/jcss.2001.1780`). -/
theorem clocked_repair_legacy_refutations_atlas :
    -- (1) OS '17 search/HSG/oracle zero-time collapses & trivial PSPACE bridge:
    ((∀ Q : StringProp, (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Q w = true) →
        ∃ D : PNP.OS17PseudodeterministicModelCore.DetSearchProg,
          D.timeBound = (fun _ => 0) ∧
          ∀ n : Nat, ∃ y : List Bool, D.run n = some y ∧ Q y = true ∧ y.length = n) ∧
      (∀ Q : StringProp, (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Q w = true) →
        ∃ A : PNP.OS17PseudodeterministicModelCore.RandSearchProg,
          A.randBits = (fun _ => 0) ∧ A.timeBound = (fun _ => 0) ∧
          ∀ n : Nat, ∃ y : List Bool,
            PNP.OS17PseudodeterministicModelCore.IsZeroErrorPseudoDetAt A Q n y) ∧
      (∀ (F : (m : Nat) → (Fin m → Bool) → Bool) (k c : Nat),
        PNP.OS17PSPACEWinWinAndNWGeneratorCore.UniformPSPACECollapseBridge F k c)) ∧
    -- (2) CLORS '23 vacuous AE/IO pseudodet & zero-clock DensePProperty collapse:
    ((∀ Q : Word → Bool, (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ w : Word, w.length = n ∧ Q w = true) →
        PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.AEPolyPseudodet Q ∧
        PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.IOPolyPseudodet Q) ∧
      (∀ Q : Word → Bool, (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          2 ^ n ≤ 1 * (n + 2) ^ 0 * ((wordsOfLen n).filter Q).length) →
        ∃ P : PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.DensePProperty,
          P.Q = Q ∧ P.timeC = 0 ∧ P.timeK = 0)) ∧
    -- (3) CT '21, CTW '23, & CT '23 universal collapse, sharp (11, 4, 13) CAPP, & AE refutation:
    ((∀ P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem,
        Nonempty (PNP.ChenTell21TargetedHSGBootstrapCore.PromiseRPVerifier P) ∧
        Nonempty (PNP.ChenTell21TargetedHSGBootstrapCore.PromiseBPPVerifier P)) ∧
      (¬ PNP.CTW23DerandomizationVsRefutationCore.PrBPPEqPrP ∧
        PNP.CTW23DerandomizationVsRefutationCore.HasPolyCAPP ∧
        PNP.CTW23DerandomizationVsRefutationCore.HasFinePolyCAPP) ∧
      (∀ (c : Nat) (M : PNP.CTW23DerandomizationVsRefutationCore.BPTIMEFamily c),
        PNP.CTW23DerandomizationVsRefutationCore.EveryBPTIMERefutedAE c M)) ∧
    -- (4) BFNW '93 & IW '01 unconditional polynomial-sz Chernoff & dead sampler refutation:
    ((∀ (k c₀ d₀ : Nat), 1 ≤ k → ∀ (sz : Nat → Nat),
        (∀ M, sz M ≤ c₀ * (M + 1) ^ d₀) →
        PNP.BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz ∧
        PNP.IW01UniformAvgCaseDerandCore.HeurIoSubexpDerandBPP k sz) ∧
      (∀ f : (n : Nat) → (Fin n → Bool),
        ∃ F : PNP.IW01UniformAvgCaseDerandCore.UniformSamplerFamily,
          F.coins = (fun _ => 0) ∧ F.sizeBound = (fun _ => 0) ∧
          PNP.IW01UniformAvgCaseDerandCore.IsPolySamplable F ∧
          ∀ n w, (F.dist n).sample w = f n)) :=
  ⟨⟨PNP.ClockedOS17AndCLORS23PseudodetRepairBase.refute_os17_all_search_and_oracle_classes_collapse.1,
    PNP.ClockedOS17AndCLORS23PseudodetRepairBase.refute_os17_all_search_and_oracle_classes_collapse.2.1,
    PNP.ClockedOS17AndCLORS23PseudodetRepairBase.refute_os17_all_search_and_oracle_classes_collapse.2.2.2.2⟩,
   PNP.ClockedOS17AndCLORS23PseudodetRepairBase.refute_clors23_ae_io_polyPseudodet_collapse,
   ⟨PNP.ClockedCT21CTW23TargetedDerandRepairCore.refute_ct21_promiseRP_and_bpp_universal_collapse.1,
    ⟨PNP.ClockedCT21CTW23TargetedDerandRepairCore.refute_ctw23_prbpp_capp_and_sharp_scale.1,
     PNP.ClockedCT21CTW23TargetedDerandRepairCore.refute_ctw23_prbpp_capp_and_sharp_scale.2.1,
     PNP.ClockedCT21CTW23TargetedDerandRepairCore.refute_ctw23_prbpp_capp_and_sharp_scale.2.2.1⟩,
    PNP.ClockedCT21CTW23TargetedDerandRepairCore.refute_ctw23_ae_refutation_and_ct23_superfast_collapse.1⟩,
   ⟨fun k c₀ d₀ hk sz hsz =>
      PNP.ClockedIW01BFNWUniformSubexpRepairCore.refute_bfnw_and_iw01_unconditional_poly_sz
        k c₀ d₀ hk sz hsz,
    PNP.ClockedIW01BFNWUniformSubexpRepairCore.refute_iw01_uniformSamplerFamily_dead_sizeBound⟩⟩

/-! ## Section 2: Unified `Type 0` Blindness, Anti-Collapse & Inhabitedness -/

/-- **Unified Clocked `Type 0` Guard, Anti-Collapse & Inhabitedness Atlas
(`clocked_repair_guards_anticollapse_atlas`):**
Collects zero-step packet blindness (`T = 0` & `T ≤ 1` prefix locality), Cantor diagonalization
anti-collapse, and constructive inhabitedness across all four clocked repair modules (`OS '17`,
`CLORS '23`, `CT '21`, `CTW '23`, `CT '23`, `BFNW '93`, `IW '01`). -/
theorem clocked_repair_guards_anticollapse_atlas :
    -- (1) OS '17 / CLORS '23 T = 0 blindness, Cantor diagonalization, & constructive primes witness:
    ((∀ G : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedHittingSetGen,
        G.evalTime = (fun _ => 0) → False) ∧
      (∃ Q : StringProp, (∀ n : Nat, 12 ≤ n → ∃ w : Word, w.length = n ∧ Q w = true) ∧
        (∀ D : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedDetSearchProg,
          ¬ PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedSolvesDetIO D Q) ∧
        (∀ A : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedRandSearchProg,
          ¬ PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedSolvesZeroErrorPseudoDetIO A Q) ∧
        ¬ PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedIOPolyPseudodet Q ∧
        ¬ PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedAEPolyPseudodet Q) ∧
      (Nonempty PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedDensePProperty ∧
        PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedAEPolyPseudodet (fun _ => true) ∧
        ∃ G : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedPolyPseudodetGenerator,
          G.SucceedsAt isNBitPrime 4 ∧
          G.SucceedsAt PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.primeWordPred 4)) ∧
    -- (2) CT '21 / CTW '23 / CT '23 fine->coarse CAPP, T <= 1 / T = 0 IsEmpty, & anti-collapse:
    ((PNP.ClockedCT21CTW23TargetedDerandRepairCore.HasClockedFinePolyCAPP →
        PNP.ClockedCT21CTW23TargetedDerandRepairCore.HasClockedPolyCAPP) ∧
      IsEmpty { E : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPolyCAPPEstimator //
        E.coeff ≤ 1 ∧ E.deg = 0 } ∧
      IsEmpty { R : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedDetRefuter //
        ∃ w : BMTransducerWitness
            (fun z => [R.ref (PNP.HeytingRefutationLattice.fstWord z).length
              (PNP.HeytingRefutationLattice.sndWord z)]),
          w.coeff = 0 } ∧
      (∃ P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem,
        (∀ x : Word, P.yes x ∨ P.no x) ∧
        ¬ Nonempty (PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPromiseBPPVerifier P) ∧
        ¬ Nonempty (PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPromiseRPVerifier P) ∧
        ¬ Nonempty (UniformPromiseDecider P)) ∧
      (∃ g : Word → Word, (∀ x, (g x).length = 1) ∧
        ∀ F : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPolyTimeMultiFn, F.fn ≠ g)) ∧
    -- (3) BFNW '93 / IW '01 T = 0 blindness, uniqueness, Cantor diagonalization, & inhabitedness:
    ((∀ (p : PNP.BinaryMachine.Program) (q m j : Nat) (s : Word),
        (evalTransducer p
          (PNP.ClockedIW01BFNWUniformSubexpRepairCore.encodeSubexpGenQuery q m j s) 0).bind
          PNP.ClockedIW01BFNWUniformSubexpRepairCore.decodeGenBit = none) ∧
      (∀ {k : Nat} (G₁ G₂ :
          PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedUniformSubexpGen k),
        G₁.prog = G₂.prog → G₁.gen = G₂.gen) ∧
      (∀ (k : Nat), 1 ≤ k →
        ∃ F : (q m : Nat) → 1 ≤ m → m ≤ q ^ (2 * k) → (Fin (q ^ 2) → Bool) → (Fin m → Bool),
          ¬ ∃ G : PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedUniformSubexpGen k,
            G.gen = F) ∧
      (∀ k : Nat,
        Nonempty (PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedUniformSubexpGen k) ∧
        Nonempty PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedUniformSamplerFamily)) := by
  obtain ⟨Q, hQ1, hQ2, hQ3, _, hQ5, hQ6⟩ :=
    PNP.ClockedOS17AndCLORS23PseudodetRepairBase.clocked_cantor_diag_anti_collapse
  obtain ⟨⟨_, hDense, _, _, _, hAE, _⟩, ⟨_, _, _, _, _, _, hPrimes⟩⟩ :=
    PNP.ClockedOS17AndCLORS23PseudodetRepairBase.clocked_os17_and_clors23_inhabitedness
  obtain ⟨⟨P, hP1, hP2, hP3, hP4, _, _⟩, hct2, _⟩ :=
    PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_ct_cantor_anti_collapse
  exact ⟨⟨PNP.ClockedOS17AndCLORS23PseudodetRepairBase.clocked_os17_t0_blindness.2.2.1,
      ⟨Q, hQ1, hQ2, hQ3, hQ5, hQ6⟩,
      ⟨hDense, hAE, hPrimes⟩⟩,
    ⟨PNP.ClockedCT21CTW23TargetedDerandRepairCore.hasClockedFinePolyCAPP_implies_hasClockedPolyCAPP,
      PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_polyCAPP_t_le_1_isEmpty.2.1,
      PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_zero_step_refuter_isEmpty,
      ⟨P, hP1, hP2, hP3, hP4⟩,
      hct2⟩,
    ⟨PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_subexpGen_t0_blind,
      fun G₁ G₂ hp =>
        PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_subexpGen_unique_of_prog G₁ G₂ hp,
      fun k hk =>
        PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_subexpGen_anticollapse k hk,
      fun k =>
        ⟨(PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_iw01_and_bfnw_inhabitedness k).1,
         (PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_iw01_and_bfnw_inhabitedness k).2.1⟩⟩⟩

/-! ## Section 3: Unified Re-Anchored Uniform Theorems & `BFNW` Upgrade -/

/-- **Unified Re-Anchored Uniform Derandomization & Pseudodeterminism Theorems
(`clocked_repair_reanchored_theorems_atlas`):**
Synthesizes the re-anchored main theorems across all seven archival references, including the
Stage 2c `BFNW` dichotomy upgrade (`stage2fB_upgrades_stage2c_bfnw_dichotomy` and its all-roots /
non-MA counterparts). -/
theorem clocked_repair_reanchored_theorems_atlas :
    -- (1) OS '17 & CLORS '23 ZPP-to-pseudodet, win-win dichotomy, subexp & poly primes:
    ((∀ (F : (m : Nat) → (Fin m → Bool) → Bool) {k c cF : Nat}, 1 ≤ k →
        (wF : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedExpFamily F cF) →
        PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedUniformPSPACECollapseBridge F k c →
        ∀ Q : StringProp, (∃ wQ : BMDeciderWitness Q, wQ.deg ≤ c) → IsInvPolyDense Q c →
          ∃ A : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedRandSearchProg,
            IsSubexpTimeBound k A.timeBound ∧
            PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedSolvesZeroErrorPseudoDetIO A Q) ∧
      (∀ (wAKS : BMDecidableInP PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.primeWordPred),
        PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedCLORSWinWinLadder
          (PNP.ClockedOS17AndCLORS23PseudodetRepairCore.clockedPrimesDenseProperty wAKS) →
        PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedIOPolyPseudodet
          PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.primeWordPred)) ∧
    -- (2) CT '21, CTW '23, & CT '23 clocked targeted derand, CAPP->AE refut, & superfast MA/AM/BPP:
    ((∀ {evalM : Nat → Word → Option Bool} {f : Word → Bool}
        (_sys : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedCT21UniformBootstrapSystem
          evalM f),
        PNP.ChenTell21TargetedHSGBootstrapCore.AlmostAllInputsHard evalM f →
        ∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem}
          (_V : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPromiseBPPVerifier P),
          Nonempty (UniformPromiseDecider P)) ∧
      (PNP.ClockedCT21CTW23TargetedDerandRepairCore.HasClockedPolyCAPP →
        PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPrBPPEqPrP ∧
        ∀ (c : Nat) (M : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedBPTIMEFamily c),
          PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedEveryBPTIMERefutedAE c M) ∧
      (∀ {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
        (boot : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedCT23SuperfastBootstrap
          evalRecon f epsNum epsDen),
        PNP.ChenTell21TargetedHSGBootstrapCore.AlmostAllInputsHard evalRecon f →
        ∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem}
          (M : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedMAProtocolBM P),
          ∃ _N : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedNPDerandVer P M.witLen,
            ∀ n : Nat, 1 ≤ M.timeBound n →
              (boot.simTime M.timeBound n) ^ epsDen ≤
                boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum))) ∧
    -- (3) BFNW '93, IW '01, & Stage 2c clocked dichotomy upgrade:
    ((∀ (k : Nat), 1 ≤ k → ∀ (sz : Nat → Nat) (g : (q : Nat) → (Fin q → Bool) → Bool)
        {cG : Nat} (_wG : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedExpFamily g cG),
        (∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ q.Prime ∧
          PNP.BFNWSubexpDerandomizationCore.BFNWHardAt k sz q (g q)) →
        PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedIoSubexpDerandomizes k sz ∧
        PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedHeurIoSubexpDerandBPP k sz) ∧
      (∀ {k : Nat} {sz : Nat → Nat}
        (W : PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedIW01ComplexityWorld k sz),
        (∃ L : Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) →
        PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedHeurIoSubexpDerandBPP k sz) ∧
      (∀ {EXP : (Word → Bool) → Prop}
        (H : PNP.ClockedBFNWPublishableProofsRepairCore.ClockedHasExpCompleteChecker EXP)
        (sz : Nat → Nat → Nat) (c e cG : Nat → Nat)
        (A : ∀ k, 1 ≤ k →
          PNP.BFNWPublishableProofsCollapse.BFNWAmplifier H.L k (sz k)
            (fun m => c k * (m + 1) ^ e k))
        (_wG : ∀ k (hk : 1 ≤ k),
          PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedExpFamily (A k hk).g (cG k)),
        (∀ K : Word → Bool, EXP K →
          PNP.ClockedBFNWPublishableProofsRepairCore.ClockedInCircuitMA K) ∨
        ∀ k, 1 ≤ k →
          PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedIoSubexpDerandomizes k (sz k))) :=
  ⟨⟨fun F _ _ _ hk wF hB =>
      PNP.ClockedOS17AndCLORS23PseudodetRepairCore.clocked_os17_io_subexp_zeroErrorPseudoDet
        F hk wF hB,
    fun wAKS L =>
      PNP.ClockedOS17AndCLORS23PseudodetRepairCore.clocked_clors23_io_pseudodet_primes_bridge.2.2.2.2.1
        wAKS L⟩,
   ⟨fun sys hAA _ V =>
      (PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_ct21_almost_all_inputs_derand
        sys hAA V).2.2,
    fun hC =>
      ⟨PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_hasPolyCAPP_implies_prbpp_eq_prp hC,
       PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_ctw23_capp_implies_ae_refutation hC⟩,
    fun boot hAA _ M =>
      (PNP.ClockedCT21CTW23TargetedDerandRepairCore.clocked_ct23_superfast_ma_am_derand
        boot hAA).1 M⟩,
   ⟨fun k hk sz g _ wG hH =>
      let h := PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_bfnw_io_subexp_derandomization
        k hk sz g wG hH
      ⟨h, PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_ioSubexp_implies_heurIoSubexp h⟩,
    fun W hSep =>
      PNP.ClockedIW01BFNWUniformSubexpRepairCore.clocked_iw01_bpp_neq_exp_implies_avg_subexp_derand
        W hSep,
    fun H sz c e cG A wG =>
      PNP.ClockedIW01BFNWUniformSubexpRepairCore.stage2fB_upgrades_stage2c_bfnw_dichotomy_all_roots
        H sz c e cG A wG⟩⟩

/-! ## Section 4: Peano-Free Complexity Barrier Synthesis -/

/-- **Peano-Free Three-Barrier & Pich `V⁰/VTC⁰/VNC¹` Synthesis
(`stage2fB_peano_free_barriers_bridge`):**
Connects the clocked repair layer to all Peano-free classical complexity barriers:
1. **Aaronson–Wigderson Algebrization & Three Classical Barriers** (`AlgebrizationBarrier`):
   algebrizing collapse `NP^{\tilde{A}} ⊆ P^{\tilde{A}}`, bidirectional algebrizing separation,
   `DISJ_n` query lower bound, and `three_barriers_p_vs_np_synthesis`;
2. **Razborov–Rudich Natural Proofs** (`NaturalProofsBarrier`): constructive large useful
   properties fail against secure `PRFEnsemble`s, while `isFirstHardProp` evades largeness;
3. **Pich `V⁰ ⊊ VTC⁰ ⊆ VNC¹` Unconditional Witnessing & Conditional `TC⁰`/`NC¹` Unprovability**
   (`PichVTC0AndVNC1Unprovability`). -/
theorem stage2fB_peano_free_barriers_bridge :
    -- (1) Algebrization collapse, separation, DISJ lower bound, & degree wall:
    (((∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
      ((InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ InPA (algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (InNPA (algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
        ¬ InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool
            (algExtOracle PNP.AlgebrizationBarrier.sepOracle)))) ∧
      (∀ {p n d : Nat}, 1 ≤ p → ∀ (T : AlgQueryTree (n + 1) p), T.depth ≤ d →
        (∀ X Y, T.eval (mleExt p (pairOracle X Y)) = disjPred X Y) → 2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
      (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PolyTower p n),
        ((∀ b, P.eval (boolVec p b) = boolToZMod p (andBool b)) ∨
         (∀ b, P.eval (boolVec p b) = boolToZMod p (orBool b))) → n ≤ P.totalDeg)) ∧
    -- (2) Relativization, Razborov–Rudich Natural Proofs, & Sumcheck/QBF arithmetization:
    (((∀ L : List Bool → Bool,
        InNPA PNP.CircuitClosureOracle.bstar L → InPA PNP.CircuitClosureOracle.bstar L) ∧
      (InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool, InNPA A L → InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
          PRFSecure F invDenom → ∀ P : TruthTableProperty,
            ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
        (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          UsefulAgainstBitSize (isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {p : Nat}, IsPrimeModulus p → ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
          (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
            (honestSumcheckProver p (mleExt p A)) r = true) ∧
          (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
            ((allFieldPoints p n).filter fun r =>
              sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
        (∀ (p : Nat) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
          arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (evalQBF qs f)) ∧
        (∀ L : List Bool → Bool,
          InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
        (InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ InPA (algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (3) Pich V⁰ ⊊ VTC⁰ ⊆ VNC¹ unconditional witnessing separation & LB collapse:
    (((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
     (∀ lenTerm fBit,
       (∀ n : Nat,
         let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
         n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
       IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
     (∀ lenTerm fBit,
       VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
       ∀ (L : PNP.ParisWilkieAC0FregeIndependence.Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
       ∀ (B : Nat → BoolCircuitDAG),
         (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
         (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
         (∀ n, ∀ x ∈ wordsOfLen n, (B n).eval x = L x) →
         (∀ n, n + (B n).gates.length ≤
           lenTerm.evalLen (fun _ => 0)
             (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
         InTC0 L) ∧
     (∀ lenTerm fBit,
       VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
       ∀ (L : PNP.ParisWilkieAC0FregeIndependence.Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
       ∀ (B : Nat → BoolCircuitDAG),
         (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
         (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
         (∀ n, ∀ x ∈ wordsOfLen n, (B n).eval x = L x) →
         (∀ n, n + (B n).gates.length ≤
           lenTerm.evalLen (fun _ => 0)
             (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
         InNC1 L)) ∧
    -- (4) Pich conditional unprovability in VTC⁰ (via TC0PRF) & VNC¹ (via NC1PRF):
    ((∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k), TC0PRFSecure F invDenom →
        ∀ {tVar mVar cVar xVar wVar : Nat},
          tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
          mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
          cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
          ∀ {nTerm pow2Term sTerm : NumTerm},
            nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
            sTerm.hasStrVar tVar = false →
            nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
            sTerm.hasStrVar mVar = false →
            nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
            sTerm.hasStrVar cVar = false →
            nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
            sTerm.hasStrVar xVar = false →
            nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
            sTerm.hasStrVar wVar = false →
            ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
              ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
                (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
                (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
                (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
                ∀ (P : Word → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
                  (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
                    satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                      premForm = true) →
                  IsEmpty (SecondOrderKPTProof .vtc0
                    [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                     (cVar, circuitEncLenTerm nTerm sTerm)]
                    [isPow2TableForm mVar nTerm pow2Term
                       (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                     premForm,
                     circuitWellFormedForm cVar nTerm sTerm
                       (max (max nTerm.maxVar sTerm.maxVar)
                         (ttBitAtWord tVar mVar xVar nTerm pow2Term
                           (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar +
                         1)]
                    [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
      (∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k), NC1PRFSecure F invDenom →
        ∀ {tVar mVar cVar xVar wVar : Nat},
          tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
          mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
          cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
          ∀ {nTerm pow2Term sTerm : NumTerm},
            nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
            sTerm.hasStrVar tVar = false →
            nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
            sTerm.hasStrVar mVar = false →
            nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
            sTerm.hasStrVar cVar = false →
            nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
            sTerm.hasStrVar xVar = false →
            nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
            sTerm.hasStrVar wVar = false →
            ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
              ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
                (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
                (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
                (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
                ∀ (P : Word → Bool), InUniformNC1 P → LargeDensity (fun _ T => P T) invDenom →
                  (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
                    satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                      premForm = true) →
                  IsEmpty (SecondOrderKPTProof .vnc1
                    [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                     (cVar, circuitEncLenTerm nTerm sTerm)]
                    [isPow2TableForm mVar nTerm pow2Term
                       (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                     premForm,
                     circuitWellFormedForm cVar nTerm sTerm
                       (max (max nTerm.maxVar sTerm.maxVar)
                         (ttBitAtWord tVar mVar xVar nTerm pow2Term
                           (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar +
                         1)]
                    [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]))) :=
  ⟨algebrization_prevents_p_eq_np_and_p_neq_np,
   three_barriers_p_vs_np_synthesis,
   v0_vtc0_vnc1_unconditional_witnessing_contrast,
   ⟨fun {_ _ _ _} F hS {_ _ _ _ _} h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 {_ _ _} h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 prem hpc ρ n₀ hn hp2 hs P hP hL hPp =>
      PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf
        F hS h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        h24 h25 prem hpc ρ n₀ hn hp2 hs P hP hL hPp,
    fun {_ _ _ _ _} F hS {_ _ _ _ _} h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 {_ _ _} h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 prem hpc ρ n₀ hn hp2 hs P hP hL hPp =>
      PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf
        F hS h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        h24 h25 prem hpc ρ n₀ hn hp2 hs P hP hL hPp⟩⟩

/-! ## Section 5: Isolated Single Final Peano-Consistency Capstone -/

section IsolatedPeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Single Isolated Final Capstone (`stage2fB_clocked_class_soundness_grand_atlas`):**
The **sole** declaration in this atlas requiring `[Entailment.Consistent Peano]`, uniting:
1. All legacy unclocked class/collapse refutations (`clocked_repair_legacy_refutations_atlas`);
2. All clocked `Type 0` blindness/prefix guards, anti-collapse, and inhabitedness proofs
   (`clocked_repair_guards_anticollapse_atlas`);
3. All re-anchored uniform theorems and the Stage 2c `BFNW` dichotomy upgrade
   (`clocked_repair_reanchored_theorems_atlas`);
4. The Peano-free three-barriers & Pich `V⁰/VTC⁰/VNC¹` bridge
   (`stage2fB_peano_free_barriers_bridge`);
5. Gödel II finite-obstruction unprovability
   (`PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`) and the four-barrier
   escape-route synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem stage2fB_clocked_class_soundness_grand_atlas
    [Entailment.Consistent Peano] :
    -- (1) Legacy refutations across all 7 Stage 2f-B papers:
    ((∀ (c : Nat) (M : PNP.CTW23DerandomizationVsRefutationCore.BPTIMEFamily c),
        PNP.CTW23DerandomizationVsRefutationCore.EveryBPTIMERefutedAE c M) ∧
      (∀ (k c₀ d₀ : Nat), 1 ≤ k → ∀ (sz : Nat → Nat),
        (∀ M, sz M ≤ c₀ * (M + 1) ^ d₀) →
        PNP.BFNWSubexpDerandomizationCore.IoSubexpDerandomizes k sz ∧
        PNP.IW01UniformAvgCaseDerandCore.HeurIoSubexpDerandBPP k sz)) ∧
    -- (2) Clocked Type 0 blindness & anti-collapse across all 7 papers:
    ((∀ G : PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedHittingSetGen,
        G.evalTime = (fun _ => 0) → False) ∧
      IsEmpty { E : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPolyCAPPEstimator //
        E.coeff ≤ 1 ∧ E.deg = 0 } ∧
      (∀ (p : PNP.BinaryMachine.Program) (q m j : Nat) (s : Word),
        (evalTransducer p
          (PNP.ClockedIW01BFNWUniformSubexpRepairCore.encodeSubexpGenQuery q m j s) 0).bind
          PNP.ClockedIW01BFNWUniformSubexpRepairCore.decodeGenBit = none)) ∧
    -- (3) Re-anchored clocked theorems & Stage 2c BFNW upgrade:
    ((∀ (wAKS : BMDecidableInP PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.primeWordPred),
        PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedCLORSWinWinLadder
          (PNP.ClockedOS17AndCLORS23PseudodetRepairCore.clockedPrimesDenseProperty wAKS) →
        PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedIOPolyPseudodet
          PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem.primeWordPred) ∧
      (PNP.ClockedCT21CTW23TargetedDerandRepairCore.HasClockedPolyCAPP →
        PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedPrBPPEqPrP ∧
        ∀ (c : Nat) (M : PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedBPTIMEFamily c),
          PNP.ClockedCT21CTW23TargetedDerandRepairCore.ClockedEveryBPTIMERefutedAE c M) ∧
      (∀ {EXP : (Word → Bool) → Prop}
        (H : PNP.ClockedBFNWPublishableProofsRepairCore.ClockedHasExpCompleteChecker EXP)
        (sz : Nat → Nat → Nat) (c e cG : Nat → Nat)
        (A : ∀ k, 1 ≤ k →
          PNP.BFNWPublishableProofsCollapse.BFNWAmplifier H.L k (sz k)
            (fun m => c k * (m + 1) ^ e k))
        (_wG : ∀ k (hk : 1 ≤ k),
          PNP.ClockedOS17AndCLORS23PseudodetRepairBase.ClockedExpFamily (A k hk).g (cG k)),
        (∀ K : Word → Bool, EXP K →
          PNP.ClockedBFNWPublishableProofsRepairCore.ClockedInCircuitMA K) ∨
        ∀ k, 1 ≤ k →
          PNP.ClockedIW01BFNWUniformSubexpRepairCore.ClockedIoSubexpDerandomizes k (sz k))) ∧
    -- (4) Peano-free three barriers & Pich V⁰ ⊊ VTC⁰ ⊆ VNC¹ bridge:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (5) Isolated Peano-consistent Gödel II guard & four-barrier escape-route synthesis:
    ((∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        (∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)))) :=
  let hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  let hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨clocked_repair_legacy_refutations_atlas.2.2.1.2.2,
    clocked_repair_legacy_refutations_atlas.2.2.2.1⟩,
   ⟨clocked_repair_guards_anticollapse_atlas.1.1,
    clocked_repair_guards_anticollapse_atlas.2.1.2.1,
    clocked_repair_guards_anticollapse_atlas.2.2.1⟩,
   ⟨clocked_repair_reanchored_theorems_atlas.1.2,
    clocked_repair_reanchored_theorems_atlas.2.1.2.1,
    clocked_repair_reanchored_theorems_atlas.2.2.2.2⟩,
   ⟨stage2fB_peano_free_barriers_bridge.2.1.2.1.1,
    stage2fB_peano_free_barriers_bridge.2.2.1.1.1,
    stage2fB_peano_free_barriers_bridge.2.2.1.1.2.2.2.2.2⟩,
   ⟨hpa.1, hpa.2.1, hpa.2.2.2.1,
    ⟨hfour.2.2.1.1, hfour.2.2.1.2.1, hfour.2.2.2.1, hfour.2.2.2.2.2.1⟩⟩⟩

end IsolatedPeanoCapstone

end PNP.ClockedClassSoundnessRepairStage2fBAtlas
