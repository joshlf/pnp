/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NonStreamingHypothesisRefutationsCore
import PNP.GoodPairPRGBKLSDischarge
import PNP.NonStreamingHypothesisRepairedSpec
import PNP.KMPS25CollapsingCatalyticClassesTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Clean-Room Non-Streaming Soundness, Catalytic Discharge & Four-Barrier Atlas

Synthesizes the non-streaming hypothesis refutation core, unconditional `BKLS '16`
(`doi:10.4230/LIPIcs.STACS.2016.24`) / `KMPS '25` (`doi:10.1109/focs63196.2025.00025`) catalytic
discharge, repaired computational specifications, and four-barrier alignment:

1. **Unconditional Non-Streaming Refutation & Vacuity Atlas (`Section 1`):**
   Collects all constructive refutations and vacuities on the unguarded definitions in
   `PNP.NonStreamingHypothesisRefutationsCore`.
2. **Catalytic `BKLS '16` / `KMPS '25` & Uniform vs. Non-Uniform Atlas (`Section 2`):**
   Unites `goodPairPRGHypothesis_uncond`, `CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP`, and
   `UniformInCNL ⊊ InCNL` (`diagUnaryLang`).
3. **Repaired Specifications & Negative Controls (`Section 3`):**
   Packages biorthogonal `TrueDualLatticePair`, clocked `BMExplicitPromiseInNP` (`⊊ PromiseInNP`),
   strict sublinear `NontrivialSublinearCHLTPRGSpec` (`CHLT '19`, `doi:10.4230/LIPIcs.ITCS.2019.22`),
   subcritical/supercritical Feige `3`-SAT split, uniform near-linear `PGC`, protocol-linked
   `PIR`, sound `HNY`, non-degenerate `Alekhnovich` / `Feige–DSS`, guarded `XOR` log-rank,
   `BinaryMachine`-grounded time models, explicit `log³` `FK '18` (`doi:10.1109/FOCS.2018.00093`)
   `ROBP` PRGs, and non-vacuous `ConsistentOracleDelta1Spec`.
4. **`Peano`-Free Barrier Alignment (`Section 4`):**
   Connects the unconditional and repaired non-streaming atlas directly to
   `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
   `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
   `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, and
   `PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`.
5. **Standalone `[Consistent Peano]` Grand Synthesis (`Section 5`):**
   The sole theorem in this module carrying `[FFL.Entailment.Consistent Peano]`, joining the
   entire non-streaming synthesis with `four_barrier_and_escape_route_synthesis` and
   `three_barriers_with_nonextensional_counterexample`.
-/

set_option autoImplicit false

namespace PNP.NonStreamingSoundnessRepairedAtlas

/-! ## Section 1: Unconditional Non-Streaming Refutation & Vacuity Atlas -/

section RefutationsAtlas

open PNP.NonStreamingHypothesisRefutationsCore
open PNP.GapSVPGapCVPInNPInterCoNPTheorem
  (CVPInst AR05DualSamplingHypothesis AR05DualWitnessBounded PeikertLpWitnessBounded
   PeikertLinfWitnessBounded PromiseProblem PromiseInNP PromiseInAM)
open PNP.SecondFourierLevelPRGTheorem
  (AC0ParitySecondFourierConjecture CHLTFractionalPRGSpec)
open PNP.AtseriasPolynomialRefutationThreshold (Feige3SATHypothesis)
open PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore (ProjectionGamesConjecture)
open PNP.KRRNoSignalingPolytopeDelegationCore
  (SubexpPIRHypothesis KRR1RoundPIRProtocol)
open PNP.AvgNPToTFNPWitnessingCore (HNYDistNPHypothesis)
open PNP.PittValiantAndRandomKCNFDNFHardness
  (Noisy3XORInstance AlekhnovichNoisy3XORHypothesis
   KSATInstance evalKSATClause FeigeDSSRandomKSATRefutationHypothesis)
open PNP.XORProtocolsHHLAtlas (XORLogRankConjecture)
open PNP.IPZSERFReductionsAndETHSETH (ETH SETH ParamProblem InP SubExp)
open PNP.BHKK07CDLMNOPSW16SubsetSETHCore (SharpSETH)
open PNP.PaleyWeilThresholdAndKBicliqueCore (rETH)
open PNP.Williams16MASETHBatchEvalAndUPITCore (NSETH)
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.UnorderedROBPFourierGrowthCore (fk18SeedLen FK18DampedPRGSpec)
open PNP.OracleCircuitVerifier (OracleDelta1Hypothesis)
open PNP.OracleCounterexample
  (counterexampleOracleDef counterexampleOraclePos counterexampleOracleNeg)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-- **`Peano`-Free Unconditional Non-Streaming Refutations & Vacuities Atlas:**
Packages every constructive refutation and triviality boundary witnessed in
`PNP.NonStreamingHypothesisRefutationsCore` across dual lattices, unclocked promise classes,
`AC⁰[⊕]` Fourier PRGs, Feige `3`-SAT, `PGC`, `PIR`, `HNY`, `Alekhnovich` `3`-XOR, `Feige–DSS`
`K`-SAT, `XOR` log-rank, ungrounded time models, `FK '18` `ROBP` PRGs, and `𝚫ᴬ₁` oracles. -/
theorem nonStreaming_refutations_and_vacuities_atlas :
    ((∀ (n : Nat), 1 ≤ n → ∀ N B,
        ¬ AR05DualSamplingHypothesis n N B ∧ ¬ AR05DualWitnessBounded n N B) ∧
      (∀ (n : Nat), 1 ≤ n → ∀ {p : ℝ}, 2 < p → ∀ γ (hγ : 1 ≤ γ n) N B,
        ¬ PeikertLpWitnessBounded n p γ hγ N B) ∧
      (∀ (n : Nat), 1 ≤ n → ∀ γ (hγ : 1 ≤ γ n) N B,
        ¬ PeikertLinfWitnessBounded n γ hγ N B) ∧
      (∀ N B, AR05DualSamplingHypothesis 0 N B) ∧
      (∀ {α : Type} (Pr : PromiseProblem α), PromiseInNP Pr ∧ PromiseInAM Pr)) ∧
    ((∀ d : Nat, AC0ParitySecondFourierConjecture d (fun m _ => max m 1)) ∧
      (∀ {n bNat invEps : Nat}, n ≤ 80 → CHLTFractionalPRGSpec n bNat invEps) ∧
      (∀ n invEps : Nat, CHLTFractionalPRGSpec n (max n 1) invEps)) ∧
    ((∀ {m : Nat → Nat}, (∀ n, m n ≤ 1) → Feige3SATHypothesis m) ∧
      (∀ {m : Nat → Nat},
        (∃ N₁, ∀ n, N₁ ≤ n → 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m n) →
        ¬ Feige3SATHypothesis m) ∧
      ProjectionGamesConjecture ∧
      Nonempty SubexpPIRHypothesis ∧
      (∀ L T, Nonempty (KRR1RoundPIRProtocol L T)) ∧
      Nonempty HNYDistNPHypothesis ∧
      (∀ n invGap : Nat,
        (∀ U : List (Noisy3XORInstance n),
          ¬ AlekhnovichNoisy3XORHypothesis n (fun _ => True) [] U invGap) ∧
        (∀ P : List (Noisy3XORInstance n),
          ¬ AlekhnovichNoisy3XORHypothesis n (fun _ => True) P [] invGap)) ∧
      (∀ {n K invRate : Nat}, K ≤ 2 → 1 ≤ invRate →
        ∀ IsEff, IsEff twoSATGraphRefuter →
        ∀ Pool : List (KSATInstance n K),
        (∀ Φ ∈ Pool, ¬ ∃ a, ∀ C ∈ Φ, evalKSATClause a C = true) →
        ¬ FeigeDSSRandomKSATRefutationHypothesis n K IsEff Pool invRate) ∧
      (∀ p : Nat, ¬ XORLogRankConjecture 0 p) ∧
      (∀ C : Nat, ¬ XORLogRankConjecture C 0)) ∧
    ((ETH emptyTimeModel ∧ SETH emptyTimeModel) ∧
      ((∀ A : ParamProblem, InP oracleAllTimeModel A ∧ SubExp oracleAllTimeModel A) ∧
        ¬ ETH oracleAllTimeModel ∧ ¬ SETH oracleAllTimeModel) ∧
      (SharpSETH emptyCountTimeModel ∧ ¬ SharpSETH oracleAllCountTimeModel) ∧
      (rETH emptyRandTimeModel ∧ ¬ rETH oracleAllRandTimeModel) ∧
      (NSETH emptyNTimeModel ∧ ¬ NSETH oracleAllNTimeModel) ∧
      (∀ {W : Nat}, 2 ≤ W → ¬ FK18DampedPRGSpec W 0) ∧
      (∀ {n W invEps : Nat}, n ≤ 125 →
        ∃ prg : (Fin (fk18SeedLen n W invEps) → Bool) → Fin n → Bool, ∀ B : PermROBP W n,
          |PNP.PolarizingRandomWalkCore.distExpectR
              (PNP.NisanZuckermanExtractorCore.unifDist (Fin (fk18SeedLen n W invEps) → Bool))
              (fun seed => PNP.RazTalAC0FourierTailCore.boolToReal (B.eval (prg seed))) -
            PNP.ForrelationQuantumQueryCore.uniformExpect
              (fun x => PNP.RazTalAC0FourierTailCore.boolToReal (B.eval x))| ≤
            (1 : ℝ) / (invEps : ℝ)) ∧
      ((OracleDelta1Hypothesis counterexampleOracleDef
          counterexampleOraclePos counterexampleOracleNeg).Evalb (M := Nat) ![] ∧
        Nonempty (Peano ⊢ OracleDelta1Hypothesis counterexampleOracleDef
          counterexampleOraclePos counterexampleOracleNeg) ∧
        ∀ O : ArithmeticSemisentence 1,
          ¬ (OracleDelta1Hypothesis O alwaysTrueSigma alwaysTrueSigma).Evalb (M := Nat) ![])) :=
  ⟨⟨fun n hn N B => ⟨not_ar05DualSamplingHypothesis n hn N B,
      not_ar05DualWitnessBounded n hn N B⟩,
    fun n hn {_} hp γ hγ N B => not_peikertLpWitnessBounded n hn hp γ hγ N B,
    fun n hn γ hγ N B => not_peikertLinfWitnessBounded n hn γ hγ N B,
    ar05DualSamplingHypothesis_zero_vacuous,
    fun Pr => ⟨promiseInNP_universal_unclocked Pr, promiseInAM_universal_unclocked Pr⟩⟩,
   ⟨ac0ParitySecondFourierConjecture_uncond,
    fun hn => chltFractionalPRGSpec_le_80 hn,
    chltFractionalPRGSpec_large_b⟩,
   ⟨fun hm => feige3SATHypothesis_le_one_vacuous hm,
    fun hm => not_feige3SATHypothesis_supercritical hm,
    projectionGamesConjecture_uncond,
    subexpPIRHypothesis_uncond,
    krr1RoundPIRProtocol_all_langs,
    hnyDistNPHypothesis_vacuous,
    alekhnovich_empty_false,
    fun hK hr IsEff hEff Pool hunsat => not_feigeDSS_of_K_le_two hK hr IsEff hEff Pool hunsat,
    not_xorLogRank_C_zero,
    not_xorLogRank_p_zero⟩,
   ⟨⟨eth_emptyTimeModel, seth_emptyTimeModel⟩,
    oracleAllTimeModel_collapses,
    countTimeModel_vacuous_split,
    randTimeModel_vacuous_split,
    nTimeModel_vacuous_split,
    fun hW => not_fk18DampedPRGSpec_invEps_zero hW,
    fun hn => fk18DampedPRGSpec_trivial_small_n hn,
    ⟨oracleDelta1Hypothesis_nonvacuous_witness.1,
     oracleDelta1Hypothesis_nonvacuous_witness.2,
     oracleDelta1Hypothesis_not_alwaysTrue⟩⟩⟩

end RefutationsAtlas

/-! ## Section 2: Unconditional `BKLS '16` / `KMPS '25` Catalytic Atlas -/

section CatalyticAtlas

open PNP.BKLS16CatalyticNondetAndHierarchyCore
open PNP.KMPS25CollapsingCatalyticClassesTheorem
open PNP.GoodPairPRGBKLSDischarge

/-- **`Peano`-Free Unconditional Catalytic Logspace & Uniformity Atlas:**
Unites `goodPairPRGHypothesis_uncond` (`BKLS '16`), `BKLS` `CNL = co-CNL`, the `KMPS '25`
(`doi:10.1109/focs63196.2025.00025`) four-class collapse `CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP`,
and the strict separation `UniformInCNL ⊊ InCNL` via `diagUnaryLang`. -/
theorem catalytic_bkls_kmps25_unconditional_atlas :
    GoodPairPRGHypothesis ∧
    (∀ L : Lang,
      (InCL L ↔ InCUL L) ∧
      (InCUL L ↔ InCNL L) ∧
      (InCNL L ↔ InCPrL L) ∧
      (InCL L ↔ InCPrL L) ∧
      (InCNL L ↔ InCNL (fun x => ¬ L x)) ∧
      (InCPrL L → InZPP L)) ∧
    (∀ L : Lang, UniformInCNL L → InCNL L) ∧
    (InCNL diagUnaryLang ∧ ¬ UniformInCNL diagUnaryLang) :=
  ⟨goodPairPRGHypothesis_uncond,
   fun L =>
     let hk := kmps25_unconditional_catalytic_collapse L
     ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2,
      kmps25_unconditional_cnl_eq_cocnl L, cprl_subset_zpp⟩,
   uniform_vs_nonuniform_cnl_separation.1,
   ⟨diagUnaryLang_inCNL, diagUnaryLang_not_uniformInCNL⟩⟩

end CatalyticAtlas

/-! ## Section 3: Repaired Non-Streaming Specifications & Negative Controls -/

section RepairedSpecsAtlas

open PNP.NonStreamingHypothesisRepairedSpec
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-- **`Peano`-Free Repaired Non-Streaming Specification & Negative-Control Atlas:**
Assembles every repaired specification and rejected degeneracy witness from
`PNP.NonStreamingHypothesisRepairedSpec`: biorthogonal dual lattices, clocked `BinaryMachine`
promise classes (`⊊ PromiseInNP`), tightened sublinear `CHLT '19` PRGs (`b = max m 1`,
`m ≤ 80`, `(100, 99, 10)` rejected; `m = 2 ^ 35` admissible), subcritical vs supercritical
Feige `3`-SAT split, uniform `PGC` negative control, protocol-linked `PIR` exclusion on
`diagNPHardLang`, non-vacuous sound `HNY`, guarded `Alekhnovich` / `Feige–DSS` / `XOR` log-rank
negative controls, grounded `BMInP` / `BMGroundedTimeModel` boundaries, explicit `log³` `FK '18`
PRG bridge, and consistent `ConsistentOracleDelta1Spec`. -/
theorem repaired_nonStreaming_specifications_atlas :
    ((∀ (n : Nat), 1 ≤ n →
        (∀ inst : TrueDualCVPInst n,
          inst.toCVPInst.lattice ≠ PNP.NonStreamingHypothesisRefutationsCore.subdualLatticePair n) ∧
        (∃ inst : TrueDualCVPInst n,
          inst.trueLattice = scaledIntTrueDualLatticePair n (fun _ => 1) (fun _ => one_pos))) ∧
      (∀ {n : Nat} (hn : 1 ≤ n) (N B : TrueDualCVPInst n → Nat),
        RepairedAR05DualSamplingSpec n hn N B →
        ∀ (inst : TrueDualCVPInst n) {N' : Nat} (m : Fin N' → Fin n → ℤ),
          (PNP.GapSVPGapCVPInNPInterCoNPTheorem.GapCVP2 n
            PNP.GapSVPGapCVPInNPInterCoNPTheorem.ar05GapFactor
            (PNP.GapSVPGapCVPInNPInterCoNPTheorem.ar05GapFactor_ge_one n)).yes inst.toCVPInst →
          ¬ PNP.GapSVPGapCVPInNPInterCoNPTheorem.AR05DualWitnessPred inst.toCVPInst m) ∧
      (∀ {α : Type} {encode : α → BitWord} {Pr : PNP.GapSVPGapCVPInNPInterCoNPTheorem.PromiseProblem α},
        BMExplicitPromiseInNP encode Pr →
        PNP.GapSVPGapCVPInNPInterCoNPTheorem.PromiseInNP Pr ∧ BMExplicitPromiseInAM encode Pr) ∧
      (PNP.GapSVPGapCVPInNPInterCoNPTheorem.PromiseInNP
          (PNP.GapSVPGapCVPInNPInterCoNPTheorem.langToPromise diagNPHardLang) ∧
        ¬ BMExplicitPromiseInNP id
          (PNP.GapSVPGapCVPInNPInterCoNPTheorem.langToPromise diagNPHardLang))) ∧
    ((∀ m invEps : Nat, ¬ NontrivialSublinearCHLTPRGSpec m (max m 1) invEps) ∧
      (∀ {m bNat invEps : Nat}, m ≤ 80 → ¬ NontrivialSublinearCHLTPRGSpec m bNat invEps) ∧
      ¬ NontrivialSublinearCHLTPRGSpec 100 99 10 ∧
      512 * 10 ^ 2 * 2 ^ 2 * (Nat.clog 2 (4 * 2 ^ 35 * 2 + 2) + 4) ^ 3 < 2 ^ 35 ∧
      (∀ C E : Nat, ∃ m : Nat, polylogFourierBound C E m 0 < m) ∧
      (∀ {d C E m S invEps : Nat},
        AC0ParityBoundedSecondFourierSpec d C E →
        NontrivialSublinearCHLTPRGSpec m (polylogFourierBound C E m S) invEps →
        PNP.SecondFourierLevelPRGTheorem.chltSeedLen m (polylogFourierBound C E m S) invEps < m)) ∧
    ((∀ m : Nat → Nat,
        (SubcriticalFeige3SATConjecture m →
          PNP.AtseriasPolynomialRefutationThreshold.Feige3SATHypothesis m) ∧
        (SupercriticalFeige3SATSpec m →
          ¬ PNP.AtseriasPolynomialRefutationThreshold.Feige3SATHypothesis m ∧
          ¬ SubcriticalFeige3SATConjecture m) ∧
        ((∀ n : Nat, m n ≤ 1) → ¬ SubcriticalFeige3SATConjecture m)) ∧
      (∀ T : Nat → Nat, IsEmpty (ProtocolLinkedKRR1RoundPIR diagNPHardLang T)) ∧
      (∀ H : BoundedSoundHNYHypothesis, ¬ ∀ S, ¬ H.base.DistSolverOK S) ∧
      (∀ n K : Nat,
        (∀ IsEff P U, ¬ BoundedAlekhnovichSpec n IsEff P U 0) ∧
        (K ≤ 2 → ∀ IsEff Pool invRate, ¬ BoundedFeigeDSSRandomKSATSpec n K IsEff Pool invRate)) ∧
      (∀ p : Nat, ¬ GuardedXORLogRankConjecture 0 p ∧ ¬ GuardedXORLogRankPDTConjecture 0 p) ∧
      (∀ C : Nat, ¬ GuardedXORLogRankConjecture C 0 ∧ ¬ GuardedXORLogRankPDTConjecture C 0)) ∧
    (BMDecidesInTime constTrueBMProblem (fun _ => 1) ∧
      ¬ BMInP diagBMPolyTimeProblem ∧
      (∀ h : BMGroundedTimeModel,
        h.base ≠ PNP.NonStreamingHypothesisRefutationsCore.emptyTimeModel ∧
        h.base ≠ PNP.NonStreamingHypothesisRefutationsCore.oracleAllTimeModel) ∧
      (∀ W invEps : Nat,
        ¬ ExplicitLogCubeFK18PRGSpec W 0 ∧
        (∀ n : Nat, PNP.UnorderedROBPFourierGrowthCore.fk18SeedLen n W invEps < n → 125 < n) ∧
        (ExplicitLogCubeFK18PRGSpec W invEps →
          PNP.UnorderedROBPFourierGrowthCore.FK18DampedPRGSpec W invEps)) ∧
      Nonempty ConsistentOracleDelta1Spec ∧
      (∀ O : ArithmeticSemisentence 1,
        ¬ (PNP.OracleCircuitVerifier.OracleDelta1Hypothesis O
            PNP.NonStreamingHypothesisRefutationsCore.alwaysTrueSigma
            PNP.NonStreamingHypothesisRefutationsCore.alwaysTrueSigma).Evalb (M := Nat) ![])) :=
  ⟨⟨fun _ hn => subdual_excluded_from_repaired_lattice hn,
    fun hn N B hSpec => (repairedAR05Dual_sound_and_in_coNP hn N B hSpec).1,
    fun hNP => bmExplicitPromiseInNP_embeddings hNP,
    bmExplicitPromiseInNP_strict_subset_unclocked.2⟩,
   ⟨not_nontrivialSublinearCHLTPRGSpec_max_m,
    fun hm => not_nontrivialSublinearCHLTPRGSpec_le_80 hm,
    not_nontrivialSublinearCHLTPRGSpec_p02_counterexample,
    chlt_sublinear_admissible_m_2_pow_35,
    not_ac0Parity_linear_witness,
    fun hConj hSpec => (nontrivial_ac0_parity_chlt_prg hConj hSpec).1⟩,
   ⟨feige3SAT_repaired_split,
    protocolLinkedKRR1RoundPIR_not_diagNPHard,
    fun H => (boundedSoundHNY_nonvacuous_and_tfnp H).1,
    fun n K =>
      ⟨(alekhnovich_feigeDSS_negative_controls n K).1,
       (alekhnovich_feigeDSS_negative_controls n K).2.2.2.2.1⟩,
    guardedXORLogRank_controls_and_bridge.1,
    guardedXORLogRank_controls_and_bridge.2.1⟩,
   ⟨bmDecidesInTime_constTrue,
    bmInP_not_universal,
    empty_and_oracleAll_rejected_by_bmGrounded.1,
    explicitLogCubeFK18_controls_and_bridge,
    consistentOracleDelta1Spec_witness_and_control.1,
    consistentOracleDelta1Spec_witness_and_control.2⟩⟩

end RepairedSpecsAtlas

/-! ## Section 4: `Peano`-Free Barrier Alignment -/

section BarrierAlignment

open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.CircuitClosureOracle (bstar satBool)
open PNP.NaturalProofsBarrier
open PNP.AlgebrizationBarrier
open PNP.NonStreamingHypothesisRepairedSpec

/-- **`Peano`-Free Four-Axis Barrier Alignment Atlas:**
Links the repaired `BinaryMachine` computational specifications directly to the Peano-free
complexity-theoretic barrier theorems proved across `PNP`:
1. Relativization (`bstar`, `sepOracle`) and uniform solver impossibility;
2. Razborov–Rudich natural proofs barrier alongside anti-largeness (`isFirstHardProp`) and
   non-extensional white-box tableau compilation (`compileTableauWord_non_extensional`);
3. Aaronson–Wigderson algebrization (`algExtOracle`, sumcheck, Shamir QBF arithmetization);
4. Unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing separation and `V⁰` circuit-LB unprovability;
5. Exact 7-way `¬ SATCertificate.InP SATCertificate.satWord` equivalence leaving `P vs NP` open. -/
theorem nonStreaming_repaired_barrier_alignment_atlas :
    ((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
      (InNPA sepOracle (satBool sepOracle) ∧ ¬ InPA sepOracle (satBool sepOracle)) ∧
      (∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      (InNPA sepOracle (satBool sepOracle) ∧
        ¬ InPA (algExtOracle sepOracle) (satBool sepOracle))) ∧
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
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      Nonempty
        (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty
        (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      ((∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    (¬ BMInP diagBMPolyTimeProblem ∧
      ¬ BMExplicitPromiseInNP id
        (PNP.GapSVPGapCVPInNPInterCoNPTheorem.langToPromise diagNPHardLang)) := by
  have h3 := three_barriers_p_vs_np_synthesis
  have hV := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨⟨h3.1.1, h3.1.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
    h3.2.1,
    ⟨hV.1.1, hV.1.2.1, hV.1.2.2.1, hV.1.2.2.2.1, hV.1.2.2.2.2.2⟩,
    ⟨h7.1, h7.2.2.2.2.2⟩,
    ⟨bmInP_not_universal, bmExplicitPromiseInNP_strict_subset_unclocked.2.2⟩⟩

end BarrierAlignment

/-! ## Section 5: Standalone `[Entailment.Consistent Peano]` Grand Capstone -/

section PeanoCapstone

/-- **Grand Synthesis Capstone (Isolated Single `[FFL.Entailment.Consistent Peano]` Assumption):**
Connects the entire `Peano`-free non-streaming refutation atlas, unconditional `BKLS '16` /
`KMPS '25` catalytic collapse & uniformity separation, repaired non-streaming specifications, and
`Peano`-free barrier alignment to `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`
and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem nonStreaming_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Non-streaming refutations & vacuities atlas
    (∀ d : Nat,
      PNP.SecondFourierLevelPRGTheorem.AC0ParitySecondFourierConjecture d (fun m _ => max m 1)) ∧
    -- (2) Unconditional `BKLS '16` PRG & `KMPS '25` catalytic collapses + uniformity boundary
    (PNP.BKLS16CatalyticNondetAndHierarchyCore.GoodPairPRGHypothesis ∧
      PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL
        PNP.GoodPairPRGBKLSDischarge.diagUnaryLang ∧
      ¬ PNP.GoodPairPRGBKLSDischarge.UniformInCNL
        PNP.GoodPairPRGBKLSDischarge.diagUnaryLang) ∧
    -- (3) Repaired non-streaming specifications & grounded `BinaryMachine` separations
    (¬ PNP.NonStreamingHypothesisRepairedSpec.BMInP
        PNP.NonStreamingHypothesisRepairedSpec.diagBMPolyTimeProblem ∧
      ¬ PNP.NonStreamingHypothesisRepairedSpec.NontrivialSublinearCHLTPRGSpec 100 99 10 ∧
      Nonempty PNP.NonStreamingHypothesisRepairedSpec.ConsistentOracleDelta1Spec) ∧
    -- (4) `Peano`-free barrier alignment & non-extensional `counterexampleOracle` separation
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    -- (5) Indirect-diagonalization `Θ(T⁴)` tableau wall & `c* < 2` barrier (`GrandBarrierSynthesis`)
    ((∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2))) := by
  have hRef := nonStreaming_refutations_and_vacuities_atlas
  have hCat := catalytic_bkls_kmps25_unconditional_atlas
  have hRep := repaired_nonStreaming_specifications_atlas
  have hAl := nonStreaming_repaired_barrier_alignment_atlas
  have hBar := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨hRef.2.1.1,
    ⟨hCat.1, hCat.2.2.2.1, hCat.2.2.2.2⟩,
    ⟨hRep.2.2.2.2.1, hRep.2.1.2.2.1, hRep.2.2.2.2.2.2.2.1⟩,
    ⟨hAl.2.2.2.1.1, hBar.2.2.1, hBar.2.2.2.1⟩,
    ⟨fun p x m T => (hFour.2.2.1.1 p x m T).2, hFour.2.2.1.2.1⟩⟩

end PeanoCapstone

end PNP.NonStreamingSoundnessRepairedAtlas
