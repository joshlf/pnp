/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedDerandCRTYAndLiuPassRepair
import PNP.ClockedSpaceDoronTellAndDPTW25Repair
import PNP.ClockedPratt75PrimalityRepair
import PNP.ClockedILW23AvoidAMAndPratt75Repair
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.FL93InteractiveAlternationTheorem

/-!
# Clocked Complexity Class Soundness Repair — Stage 2b Unified Atlas

This atlas module (with zero direct `Mathlib` imports) unifies the additive, clean-room
legacy refutations, physical clocked `BinaryMachine` / `SpaceTM` repairs, countable
anti-collapse separations, and concrete inhabitedness witnesses across all seven complexity-class
families covered in Stage 2b, and anchors them to four Peano-free complexity-theoretic barriers
plus one isolated `Peano`-consistency capstone:

1. **Chen–Rothblum–Tell–Yogev (`CRTY '23`, *JACM* `doi:10.1145/3593581`, *FOCS '20*
   `doi:10.1109/FOCS46700.2020.00010`):** `PNP.ClockedDerandCRTYAndLiuPassRepair` — refutes the
   unbounded `n ≤ 2 ^ (n / 4 + 1)` vacuity (`{3, 5, 6, 7, 9, 10, 11}`), `¬ PRBPPInIOSUBEXP`,
   trivial `PRBPPInIONSUBEXP`, `IsEmpty CRTYNethBootstrap`, and unclocked `NTIMEUniformB2Circuits`,
   and restores clocked `BinaryMachine` `CAPP` estimators, `ClockedCRTYNethBootstrap` low/high-end
   equivalences, exponential inhabitedness, and countable diagonalization.
2. **Liu–Pass (`CCC '23`, `doi:10.4230/LIPIcs.CCC.2023.32`):**
   `PNP.ClockedDerandCRTYAndLiuPassRepair` — refutes unclocked `AlmostAllLeakageHard`,
   uncountable `enumPair` (including uncountable `coinLen`), and trivial `PrBPPSubsetDTIMEClass`,
   and restores pure `Nat × Nat` clocked attacker pairs with fixed `coinBudget`, unconditional
   `enumClockedPair_complete` via `Nat.unpair_pair`, explicit inhabitedness, anti-collapse, and
   re-anchored characterization/amplification equivalences.
3. **Doron–Tell (`CCC '23`, `doi:10.4230/LIPIcs.CCC.2023.11`):**
   `PNP.ClockedSpaceDoronTellAndDPTW25Repair` — refutes both the legacy `2^m` vs `2^n` scaling
   bug and the unbounded-distinguisher co-defect (`dorontell23_rescaled_unbounded_D_still_isEmpty`),
   and restores `B2Circuit`-bounded clocked `ClockedLogspaceCryptoPRG` (with `n₀` threshold),
   identity and strictly-stretching junta witnesses, non-uniform Shannon PRG existence, and
   re-anchored black-box, non-black-box, and catalytic `BPL` derandomization bridges.
4. **Doron–Pyne–Tell–Wigderson (`DPTW '25`, *STOC '25* `doi:10.1145/3717823.3718303`):**
   `PNP.ClockedSpaceDoronTellAndDPTW25Repair` — refutes unclocked `detEval` and vacuous
   `USpaceIsolationSystem`, and introduces physical `NSpaceTM`-based `InClockedUSPACE` aligned
   on `Word → Bool` with `DSPACE ⊆ USPACE ⊆ NSPACE`, concrete diamond/unique/zero witnesses,
   countable diagonalization, and re-anchored `BPL = L` / `NSPACE = USPACE` synthesis.
5. **Ilango–Li–Williams (`ILW '23`, *STOC '23* `doi:10.1145/3564246.3585187`):**
   `PNP.ClockedILW23AvoidAMAndPratt75Repair` — refutes legacy `CoNPInIOAM`, `¬ CoNPInIOAM`, and
   the `PV1ProvesDWPHP` co-defect (`genAvoidCodes.min'`), and restores clocked `ClockedAMProtocol`,
   `ClockedPV1DWPHPSolver`, `ClockedIOScheme`, countable `AM` diagonalization, zero-time
   impossibility, and re-anchored Flagship Theorem 2.
6. **`AVOID` in `AM ∩ coAM` & Polynomial Hierarchy Collapse (Goldwasser–Sipser *STOC '86*
   `doi:10.1145/12130.12137`; Babai–Moran *JCSS '88* `doi:10.1016/0022-0000(88)90028-1`;
   Boppana–Håstad–Zachos *IPL '87* `doi:10.1016/0020-0190(87)90232-8`;
   Korten *FOCS '21* `doi:10.1109/focs52979.2021.00051`):**
   `PNP.ClockedILW23AvoidAMAndPratt75Repair` — refutes legacy `AMProto` / unclocked PH collapse,
   and machine-compiles clocked `StrongInnerAMA ⊆ AM`, `1`-query `AVOID ∈ AM ∩ coAM`,
   `AM ⊆ Π₂ᵖ`, `∃ · AM ⊆ AM`, full PH collapse `coNP ⊆ AM → PH = Σ₂ᵖ = Π₂ᵖ`, countable
   anti-collapse, and the concrete `c4Test` (`4 → 5`) witness.
7. **Pratt (`Pratt '75`, *SIAM J. Comput. '75* `doi:10.1137/0204018`):**
   `PNP.ClockedPratt75PrimalityRepair` — refutes legacy `InSuccinctNP` and vacuous
   `PolyManyOneReduction L Nat.Prime`, and compiles binary `modNatB`, `modPowNatB`, and the
   single-pass stream verifier `verifyPrattStreamW` into `CorePolyTimeFn → InBM_NP`, establishing
   `PRIMES ∈ NP ∩ coNP`, countable anti-collapse, concrete verified prime certificates
   (`2, 3, 5, 7, 17, 257, 65537`), and Carmichael-`561` negative controls.

**Cross-Reference Note (`FL93.InNC`):** The legacy Fortnow–Lund (`1993`,
`doi:10.1016/0304-3975(93)90210-k`) `PNP.FL93InteractiveAlternationTheorem.InNC` predicate is
repaired separately in Stage 2 Module 6 (disjoint from this Stage 2b bundle and not duplicated
or imported from any WIP file here); `PNP.FL93InteractiveAlternationTheorem` is imported strictly
for read-only upstream context.
-/

namespace PNP.ClockedClassSoundnessRepairStage2bAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.ClockedDerandCRTYAndLiuPassRepair
open PNP.ClockedSpaceDoronTellAndDPTW25Repair
open PNP.ClockedPratt75PrimalityRepair
open PNP.ClockedILW23AvoidAMAndPratt75Repair
open PNP.NearMaxCircuitAndLinearBounds (HasB2Size)
open PNP.KV87ProbSpaceAndConstructibilityCore (NSpaceTM InDSPACE InNSPACE)
open PNP.OracleTapeMachine (evalCode)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)

/-! ## Section 1: Unified Additive Legacy Refutation Ledger (All 7 Families + 4 Co-Defects) -/

/-- **Stage 2b Legacy Refutation Ledger (`clocked_stage2b_legacy_refutation_ledger`):**
Bundles all additive refutations of the seven unclocked legacy complexity-class formalizations
(including the four hidden co-defects in `DoronTell '23`, `ILW '23`, `Liu–Pass '23`, and
`AvoidAM`) with zero edits to any upstream file. -/
theorem clocked_stage2b_legacy_refutation_ledger :
    -- (1) CRTY '23 legacy vacuity & collapse refutations:
    (((List.range 64).filter (fun n => decide (¬ (n ≤ 2 ^ (n / 4 + 1)))) =
        [3, 5, 6, 7, 9, 10, 11] ∧ ¬ (3 ≤ 2 ^ (3 / 4 + 1))) ∧
      ¬ PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInIOSUBEXP ∧
      PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInIONSUBEXP ∧
      IsEmpty PNP.CRTY23IteratedHSGAndCircuitLB.CRTYNethBootstrap ∧
      (∀ (L : PNP.HeytingRefutationLattice.Word → Bool) (S : Nat → Nat),
        (∀ n : Nat, HasB2Size L n (S n)) →
        Nonempty (PNP.CRTY23IteratedHSGAndCircuitLB.NTIMEUniformB2Circuits (fun _ => 0) S L))) ∧
    -- (2) Liu–Pass '23 legacy refutations (including uncountable `coinLen` co-defect):
    ((∀ (T ℓ : Nat → Nat) (f : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word),
        ¬ PNP.LiuPass23LeakageResilientDerand.AlmostAllLeakageHard T ℓ f) ∧
      (∀ (T_leak ℓ T_att : Nat → Nat)
        (enumPair : Nat →
          PNP.LiuPass23LeakageResilientDerand.LeakageAttackerPair T_leak ℓ T_att),
        ¬ ∀ P : PNP.LiuPass23LeakageResilientDerand.LeakageAttackerPair T_leak ℓ T_att,
            ∃ idx : Nat, enumPair idx = P) ∧
      (∀ (C : (Nat → Nat) → Prop), (∃ T, C T) →
        PNP.LiuPass23LeakageResilientDerand.PrBPPSubsetDTIMEClass C)) ∧
    -- (3) Doron–Tell '23 legacy refutations (including unbounded-`D` `IsEmpty` co-defect):
    ((∀ (eta C cCry cOver : Nat),
        IsEmpty (PNP.DoronTell23MinimalMemoryDerand.LogspaceCryptoPRG eta C cCry cOver)) ∧
      (∀ (eta C : Nat), 1 ≤ eta → eta < C → ¬ RescaledUnboundedPRG eta C)) ∧
    -- (4) DPTW '25 unclocked `detEval` & `USpaceIsolationSystem` collapse refutations:
    ((∀ (invEps n bVerts : Nat) (langB : (Fin n → Bool) → Bool),
        ∃ (detEval : (Fin n → Bool) → Bool) (workSpace : Nat),
          workSpace ≤ (invEps + 2) * (n + Nat.clog 2 (bVerts + 2) + 1) ∧
          ∀ x : Fin n → Bool, detEval x = langB x) ∧
      (∀ (invEps c : Nat) (_langU _langN : PNP.HeytingRefutationLattice.Word → Bool),
        Nonempty (PNP.DPTW25CatalyticDerandBPL.USpaceIsolationSystem invEps c))) ∧
    -- (5) ILW '23 legacy refutations (including `PV1ProvesDWPHP` dual collapse co-defect):
    (PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM ∧
      (¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM → False) ∧
      PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP) ∧
    -- (6) AvoidAM legacy `AMProto` and unclocked Polynomial Hierarchy collapse refutations:
    ((∀ {α : Type} (L : α → Prop),
        PNP.AvoidInAMIntersectCoAMTheorem.InAM L ∧
        PNP.AvoidInAMIntersectCoAMTheorem.InCoAM L) ∧
      (∀ {α : Type} (L : α → Prop),
        PNP.AvoidInAMIntersectCoAMTheorem.InNPBounded L ∧
        PNP.AvoidInAMIntersectCoAMTheorem.InSigmaP2Bounded L ∧
        PNP.AvoidInAMIntersectCoAMTheorem.InPiP2Bounded L)) ∧
    -- (7) Pratt '75 legacy `InSuccinctNP` and `PolyManyOneReduction` total-collapse refutations:
    ((∀ L : ℕ → Prop, PNP.Pratt75.InSuccinctNP L ∧ PNP.Pratt75.InSuccinctCoNP L) ∧
      (∀ L : ℕ → Prop, Nonempty (PNP.Pratt75.PolyManyOneReduction L Nat.Prime))) :=
  ⟨⟨crty23_time_le_failure_set_decide,
    crty23_not_prbpp_in_iosubexp,
    crty23_prbpp_in_ionsubexp_trivial,
    crty23_neth_bootstrap_isEmpty,
    fun _ _ h => crty23_unclocked_ntime_uniform_collapse h⟩,
   ⟨liupass23_no_almost_all_leakage_hard,
    liupass23_not_enum_complete,
    liupass23_prbpp_subset_dtime_trivial⟩,
   ⟨dorontell23_logspace_crypto_prg_isEmpty,
    fun _ _ hEta hLt => dorontell23_rescaled_unbounded_D_still_isEmpty hEta hLt⟩,
   ⟨dptw25_unclocked_deteval_trivial,
    dptw25_unclocked_uspace_isolation_collapse⟩,
   ⟨ilw23_conp_in_ioam_trivial,
    ilw23_not_conp_in_ioam_false,
    ilw23_pv1_proves_dwphp_trivial⟩,
   ⟨fun L => avoidam_amproto_total_collapse L,
    fun L => avoidam_ph_total_collapse L⟩,
   ⟨pratt75_succinct_np_total_collapse,
    pratt75_primes_trivially_all_hard⟩⟩

/-! ## Section 2: Unified Clocked Complexity Class Repair, Anti-Collapse & Inhabitedness Ledger -/

/-- **Stage 2b Clocked Repair Ledger (`clocked_stage2b_clocked_repair_ledger`):**
Bundles the physical clocked `BinaryMachine` / `SpaceTM` repairs, countable anti-collapse
separations, concrete inhabitedness witnesses, and re-anchored flagship theorems across all
seven complexity-class families (`CRTY '23`, `Liu–Pass '23`, `Doron–Tell '23`, `DPTW '25`,
`ILW '23`, `AvoidAM`, and `Pratt '75`). -/
theorem clocked_stage2b_clocked_repair_ledger :
    -- (1) CRTY '23 clocked CAPP & NETH repair:
    (IsEmpty (ClockedIODetCAPPEstimator (fun _ => 1)) ∧
      IsEmpty (ClockedIONonDetCAPPEstimator (fun _ => 1)) ∧
      (∀ T S : Nat → Nat,
        ∃ L : PNP.HeytingRefutationLattice.Word → Bool,
          ¬ Nonempty (ClockedNTIMEUniformB2Circuits T S L)) ∧
      (∃ cExp : Nat, Nonempty (ClockedAADetCAPPEstimator (fun s => 2 ^ (cExp * (s + 1))))) ∧
      (ClockedPRBPPInIOSUBEXP → ClockedPRBPPInIONSUBEXP) ∧
      (∀ _B : ClockedCRTYNethBootstrap,
        (ClockedPRBPPInIONSUBEXP ↔ ClockedPRBPPInIOSUBEXP) ∧
        (ClockedPRBPPInIOSUBEXP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly) ∧
        (ClockedPRBPPInIOPRP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeIO) ∧
        (ClockedPRBPPInAAPRP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeAA))) ∧
    -- (2) Liu–Pass '23 clocked leakage-resilient derandomization repair:
    ((∀ P : ClockedLeakageAttackerPair, ∃ idx : Nat, enumClockedPair idx = P) ∧
      (∀ T coinBudget : Nat → Nat,
        (∀ x : PNP.HeytingRefutationLattice.Word,
          (explicitNearFullHardFn T coinBudget x).length = x.length) ∧
        ClockedAlmostAllLeakageHard T (fun n => n - 3 * Nat.clog 2 n) coinBudget
          (explicitNearFullHardFn T coinBudget)) ∧
      (∃ (c₀ k₀ : Nat), ∀ (T ℓ coinBudget : Nat → Nat),
        (∀ n : Nat, c₀ * (2 * n + 2 * ℓ n + coinBudget n + 4) ^ k₀ ≤ T n) →
        ¬ ClockedAlmostAllLeakageHard T ℓ coinBudget (fun x => x)) ∧
      ¬ ClockedPrBPPSubsetDTIMEClass (fun T => ∀ n, T n ≤ 1) ∧
      (∃ L : PNP.HeytingRefutationLattice.Word → Bool,
        ¬ ∃ (T : Nat → Nat) (_ : PNP.LiuPass23LeakageResilientDerand.PolyTimeClass T)
            (prog : PNP.BinaryMachine.Program),
          ∀ x : PNP.HeytingRefutationLattice.Word,
            PNP.ClockedAlternationCore.bmEvaluate prog x (T x.length) = some (L x))) ∧
    -- (3) Doron–Tell '23 clocked `B2Circuit`-bounded PRG & space derandomization repair:
    (Nonempty (ClockedLogspaceCryptoPRG 1 1 2 4 (fun n => n ^ 2) 1) ∧
      Nonempty (ClockedLogspaceCryptoPRG 1 2 2 6 (fun _ => 0) 2) ∧
      (∀ {m K : Nat}, 1 ≤ K →
        ∀ (ℱ : Finset ((Fin m → Bool) → Bool)),
          (2 : ℝ) * (ℱ.card : ℝ) * Real.exp (-(K : ℝ) / 288) < 1 →
          ∃ G : Fin K → (Fin m → Bool),
            ∀ D ∈ ℱ,
              let gHits := (Finset.univ.filter fun s : Fin K => D (G s) = true).card
              let uHits := (Finset.univ.filter fun r : Fin m → Bool => D r = true).card
              12 * Int.natAbs ((gHits : Int) * (2 ^ m : Nat) - (uHits : Int) * (K : Nat)) ≤
                K * 2 ^ m)) ∧
    -- (4) DPTW '25 clocked `USPACE` hierarchy, diamond separation, & diagonalization:
    ((∀ (s : Nat → Nat) (L : PNP.HeytingRefutationLattice.Word → Bool),
        InDSPACE s L → InClockedUSPACE s L) ∧
      (∀ (s : Nat → Nat) (L : PNP.HeytingRefutationLattice.Word → Bool),
        InClockedUSPACE s L → InNSPACE s L) ∧
      (∃ (M_diamond M_unique M_zero : NSpaceTM (Fin 4) Unit),
        (M_diamond.Accepts 0 [] ∧ ¬ NSpaceUniqueAccepts M_diamond 0 []) ∧
        NSpaceUniqueAccepts M_unique 0 [] ∧
        NSpaceZeroAccepts M_zero 0 []) ∧
      (∀ s : Nat → Nat, ∃ L : PNP.HeytingRefutationLattice.Word → Bool, ¬ InClockedUSPACE s L)) ∧
    -- (5) ILW '23 clocked `AM`, `PV1DWPHPSolver`, & re-anchored Flagship Theorem 2:
    ((∃ L : PNP.PichWitnessingAndIEFTransfersCore.BoolCircuit → Prop,
        ¬ InClockedAMBoolCircuit L) ∧
      (∀ S : ClockedPV1DWPHPSolver, S.timeC ≠ 0) ∧
      InClockedAMBoolCircuit (fun _ => True) ∧
      (ClockedHasIO → ¬ ClockedCoNPInIOAM →
        ¬ ClockedPV1ProvesDWPHP ∧ PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP)) ∧
    -- (6) AvoidAM clocked `AM`, `AVOID ∈ AM ∩ coAM`, PH collapse, & `c4Test` witness:
    ((∀ {L : PNP.HeytingRefutationLattice.Word → Bool},
        ClockedStrongInnerAMA L → InClockedAM L) ∧
      (∀ {L : PNP.HeytingRefutationLattice.Word → Bool},
        ClockedOneQueryAvoidRed L →
        (∀ k : Nat, InClockedAMWith 1 ((1 / 2 : ℚ) ^ k) L) ∧ InClockedAM L ∧ InClockedCoAM L) ∧
      (∀ {L : PNP.HeytingRefutationLattice.Word → Bool},
        InClockedAM L → PNP.ClockedAlternationCore.InBM_Pi2 L) ∧
      ((∀ L : PNP.HeytingRefutationLattice.Word → Bool, InBM_CoNP L → InClockedAM L) →
        ∀ (k : Nat) (L : PNP.HeytingRefutationLattice.Word → Bool),
          (InClockedSigmaPK k L ∨ InClockedPiPK k L) →
          PNP.ClockedAlternationCore.InBM_Sigma2 L ∧ PNP.ClockedAlternationCore.InBM_Pi2 L) ∧
      (∃ L : PNP.HeytingRefutationLattice.Word → Bool, ¬ InClockedAM L) ∧
      (∀ k : Nat, ∃ L : PNP.HeytingRefutationLattice.Word → Bool,
        ¬ InClockedSigmaPK k L ∧ ¬ InClockedPiPK k L) ∧
      (InClockedAMWith 1 (1 / 16) (fun x : PNP.HeytingRefutationLattice.Word => !x.isEmpty) ∧
        (Finset.univ.filter fun y : PNP.AvoidDualGoldwasserSipserAMCore.BWord 5 =>
          PNP.AvoidDualGoldwasserSipserAMCore.AvoidWitness
            PNP.AvoidDualGoldwasserSipserAMCore.c4Test y).card = 16)) ∧
    -- (7) Pratt '75 compiled binary `PRIMES ∈ NP ∩ coNP`, anti-collapse, & Carmichael-`561`:
    ((InClockedNatNP (fun n => decide (Nat.Prime n)) ∧
        InClockedNatCoNP (fun n => decide (Nat.Prime n))) ∧
      ((∀ L : ℕ → Bool, InClockedNatNP L →
          Nonempty (ClockedPolyManyOneReduction L (fun n => decide (Nat.Prime n)))) →
        ∀ L : ℕ → Bool, InClockedNatNP L ↔ InClockedNatCoNP L) ∧
      (∃ P : ℕ → Bool, ¬ InClockedNatNP P) ∧
      (∃ L : ℕ → Bool, IsEmpty (ClockedPolyManyOneReduction L (fun n => decide (Nat.Prime n)))) ∧
      (verifyPrattStreamW (PNP.CuttingPlanesWordArith.encodeNatB 65537)
          (encodeFlatPrattStream PNP.Pratt75.cert65537) = true ∧
        ∀ certW : PNP.HeytingRefutationLattice.Word,
          verifyPrattStreamW (PNP.CuttingPlanesWordArith.encodeNatB 561) certW = false)) :=
  ⟨⟨clocked_ioDetCAPP_one_step_isEmpty,
    clocked_ioNonDetCAPP_one_step_isEmpty,
    clocked_ntime_uniform_countable_diag,
    clocked_aaDetCAPP_exp_inhabited,
    clocked_prbppInIOSUBEXP_implies_IONSUBEXP,
    fun B => ⟨(clocked_crty23_neth_low_end_equiv B).1,
      (clocked_crty23_neth_low_end_equiv B).2.1,
      (clocked_crty23_neth_high_end_equiv B).1,
      (clocked_crty23_neth_high_end_equiv B).2⟩⟩,
   ⟨enumClockedPair_complete,
    clocked_almost_all_leakage_hard_inhabited,
    clocked_almost_all_leakage_hard_anti_collapse,
    clocked_prbpp_subset_dtime_one_step_false,
    clocked_polyTime_dtime_diag⟩,
   ⟨dorontell23_clocked_prg_identity_inhabited (by omega) (fun n => n ^ 2),
    dorontell23_clocked_prg_stretching_junta_inhabited,
    fun hK ℱ hCount => dorontell23_nonuniform_shannon_prg_exists hK ℱ hCount⟩,
   ⟨fun _ _ h => dspace_subset_clocked_uspace h,
    fun _ _ h => clocked_uspace_subset_nspace h,
    clocked_uspace_diamond_distinction,
    clocked_uspace_countable_diag⟩,
   ⟨clocked_ilw23_am_countable_diag,
    clocked_ilw23_pv1_zero_time_impossible,
    clocked_ilw23_am_const_true_inhabited,
    clocked_ilw23_flagship_thm2.1⟩,
   ⟨fun M => clocked_strongInnerAMA_to_inClockedAM M,
    fun R => clocked_oneQuery_avoid_in_am_inter_coam R,
    fun hAM => clocked_inAM_subset_inBM_Pi2 hAM,
    clocked_coNP_in_am_collapses_ph,
    clocked_avoidam_am_countable_diag,
    clocked_avoidam_ph_countable_diag,
    ⟨clocked_c4Test_avoid_am_witness.1, clocked_c4Test_avoid_am_witness.2.1⟩⟩,
   ⟨clocked_pratt75_primes_in_np_inter_conp,
    clocked_pratt75_np_complete_primes_implies_np_eq_conp,
    clocked_pratt75_nat_np_countable_diag,
    clocked_pratt75_primes_not_all_hard,
    ⟨clocked_pratt75_concrete_witnesses_and_carmichael561.1.2.2.2.2.2.2,
     clocked_pratt75_concrete_witnesses_and_carmichael561.2.1⟩⟩⟩

/-! ## Section 3: Four Peano-Free Complexity Barrier Bridges -/

/-- **Four Peano-Free Complexity Barrier Bridges (`clocked_stage2b_four_peano_free_barrier_bridges`):**
Unconditionally bridges Stage 2b's clocked complexity-class repairs to all four Peano-free
complexity-theoretic barriers in the repository:
1. **Relativization** (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2`): no
   uniform relativizing solver collapses `NP^A` into `P^A` across all collapsing oracles `A`.
2. **Algebrization** (`PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2`):
   polynomial-tower degree lower bound `n ≤ P.totalDeg` for `AND`/`OR`.
3. **Razborov–Rudich Natural Proofs** (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`):
   no constructive, large, `S`-useful property exists against any secure `PRFEnsemble`.
4. **Bounded-Arithmetic Witnessing**
   (`PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`):
   strict `V⁰ ⊊ VTC⁰` parity separation (`IsEmpty V0CalcProof` vs `Nonempty VTC0Proof`). -/
theorem clocked_stage2b_four_peano_free_barrier_bridges :
    -- (1) Relativization barrier:
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
    -- (2) Algebrization barrier:
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
      ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
       (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
      n ≤ P.totalDeg) ∧
    -- (3) Razborov–Rudich Natural Proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (4) Bounded-arithmetic `V⁰ ⊊ VTC⁰` witnessing contrast:
    (IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩

/-! ## Section 4: Peano-Free Unified Stage 2b Atlas & Isolated Peano Capstone -/

/-- **Stage 2b Peano-Free Unified Atlas (`clocked_stage2b_unified_atlas`):**
Master Peano-free synthesis combining all seven additive legacy refutation families (with all
four co-defects), all seven physical clocked `BinaryMachine`/`SpaceTM` repairs and countable
anti-collapse witnesses, and all four Peano-free barrier bridges (Relativization, Algebrization,
Natural Proofs, and `V⁰ ⊊ VTC⁰` Bounded-Arithmetic Witnessing). -/
theorem clocked_stage2b_unified_atlas :
    -- Legacy refutations across all 7 families:
    (IsEmpty PNP.CRTY23IteratedHSGAndCircuitLB.CRTYNethBootstrap ∧
      (∀ (T ℓ : Nat → Nat)
          (f : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word),
        ¬ PNP.LiuPass23LeakageResilientDerand.AlmostAllLeakageHard T ℓ f) ∧
      (∀ (eta C : Nat), 1 ≤ eta → eta < C → ¬ RescaledUnboundedPRG eta C) ∧
      (∀ (invEps c : Nat) (_langU _langN : PNP.HeytingRefutationLattice.Word → Bool),
        Nonempty (PNP.DPTW25CatalyticDerandBPL.USpaceIsolationSystem invEps c)) ∧
      (PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM ∧
        PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP) ∧
      (∀ {α : Type} (L : α → Prop),
        PNP.AvoidInAMIntersectCoAMTheorem.InAM L ∧
        PNP.AvoidInAMIntersectCoAMTheorem.InCoAM L) ∧
      (∀ L : ℕ → Prop,
        PNP.Pratt75.InSuccinctNP L ∧
        Nonempty (PNP.Pratt75.PolyManyOneReduction L Nat.Prime))) ∧
    -- Clocked repairs & anti-collapse across all 7 families:
    (IsEmpty (ClockedIODetCAPPEstimator (fun _ => 1)) ∧
      (∀ P : ClockedLeakageAttackerPair, ∃ idx : Nat, enumClockedPair idx = P) ∧
      (Nonempty (ClockedLogspaceCryptoPRG 1 1 2 4 (fun n => n ^ 2) 1) ∧
        Nonempty (ClockedLogspaceCryptoPRG 1 2 2 6 (fun _ => 0) 2)) ∧
      (∀ s : Nat → Nat, ∃ L : PNP.HeytingRefutationLattice.Word → Bool, ¬ InClockedUSPACE s L) ∧
      (ClockedHasIO → ¬ ClockedCoNPInIOAM →
        ¬ ClockedPV1ProvesDWPHP ∧ PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP) ∧
      ((∀ L : PNP.HeytingRefutationLattice.Word → Bool, InBM_CoNP L → InClockedAM L) →
        ∀ (k : Nat) (L : PNP.HeytingRefutationLattice.Word → Bool),
          (InClockedSigmaPK k L ∨ InClockedPiPK k L) →
          PNP.ClockedAlternationCore.InBM_Sigma2 L ∧ PNP.ClockedAlternationCore.InBM_Pi2 L) ∧
      (InClockedNatNP (fun n => decide (Nat.Prime n)) ∧
        InClockedNatCoNP (fun n => decide (Nat.Prime n)) ∧
        (∃ P : ℕ → Bool, ¬ InClockedNatNP P) ∧
        (∀ certW : PNP.HeytingRefutationLattice.Word,
          verifyPrattStreamW (PNP.CuttingPlanesWordArith.encodeNatB 561) certW = false))) ∧
    -- Four Peano-free barrier bridges:
    ((¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
      (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
        ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
         (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
        n ≤ P.totalDeg) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]))) := by
  have hL := clocked_stage2b_legacy_refutation_ledger
  have hR := clocked_stage2b_clocked_repair_ledger
  have hB := clocked_stage2b_four_peano_free_barrier_bridges
  exact ⟨⟨hL.1.2.2.2.1, hL.2.1.1, hL.2.2.1.2, hL.2.2.2.1.2,
      ⟨hL.2.2.2.2.1.1, hL.2.2.2.2.1.2.2⟩, hL.2.2.2.2.2.1.1,
      fun L => ⟨(hL.2.2.2.2.2.2.1 L).1, hL.2.2.2.2.2.2.2 L⟩⟩,
    ⟨hR.1.1, hR.2.1.1, ⟨hR.2.2.1.1, hR.2.2.1.2.1⟩, hR.2.2.2.1.2.2.2,
      hR.2.2.2.2.1.2.2.2, hR.2.2.2.2.2.1.2.2.2.1,
      ⟨hR.2.2.2.2.2.2.1.1, hR.2.2.2.2.2.2.1.2, hR.2.2.2.2.2.2.2.2.1,
       hR.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    hB⟩

/-- **Isolated Peano Grand Synthesis Capstone (`clocked_stage2b_peano_grand_synthesis`):**
Under `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, combines the Stage 2b
clocked complexity-class repair ledger and four Peano-free barrier bridges with Peano
unprovability of wordwise oracle extensionality from
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem clocked_stage2b_peano_grand_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (InClockedNatNP (fun n => decide (Nat.Prime n)) ∧
      InClockedNatCoNP (fun n => decide (Nat.Prime n)) ∧
      IsEmpty (ClockedIODetCAPPEstimator (fun _ => 1)) ∧
      (∀ P : ClockedLeakageAttackerPair, ∃ idx : Nat, enumClockedPair idx = P) ∧
      Nonempty (ClockedLogspaceCryptoPRG 1 1 2 4 (fun n => n ^ 2) 1) ∧
      (∀ s : Nat → Nat, ∃ L : PNP.HeytingRefutationLattice.Word → Bool, ¬ InClockedUSPACE s L) ∧
      (ClockedHasIO → ¬ ClockedCoNPInIOAM →
        ¬ ClockedPV1ProvesDWPHP ∧ PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP) ∧
      ((∀ L : PNP.HeytingRefutationLattice.Word → Bool, InBM_CoNP L → InClockedAM L) →
        ∀ (k : Nat) (L : PNP.HeytingRefutationLattice.Word → Bool),
          (InClockedSigmaPK k L ∨ InClockedPiPK k L) →
          PNP.ClockedAlternationCore.InBM_Sigma2 L ∧ PNP.ClockedAlternationCore.InBM_Pi2 L)) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hA := clocked_stage2b_unified_atlas
  exact ⟨⟨hA.2.1.2.2.2.2.2.2.1, hA.2.1.2.2.2.2.2.2.2.1, hA.2.1.1, hA.2.1.2.1,
      hA.2.1.2.2.1.1, hA.2.1.2.2.2.1, hA.2.1.2.2.2.2.1, hA.2.1.2.2.2.2.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end PNP.ClockedClassSoundnessRepairStage2bAtlas
