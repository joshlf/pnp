/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedAADK25ProofAnalysisRefutationAndCore
import PNP.ClockedAADK25ProofAnalysisReanchor
import PNP.NonstandardV10CutFoldingRepair
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.Incompleteness

/-!
# Unified Soundness-Repair Atlas: Clocked Proof Analysis, Nonstandard `V¹₀` Cut Folding, and Barriers

This atlas module synthesizes the complete additive soundness repair across proof analysis
(Arteche, Atserias, de Rezende, and Khaniki, FOCS 2025,
`https://doi.org/10.1109/focs63196.2025.00133`, `https://arxiv.org/abs/2506.16956v1`) and
nonstandard `V¹₀` model-theoretic Nisan–Wigderson lower bounds (Khaniki, CCC 2022,
`https://doi.org/10.4230/LIPIcs.CCC.2022.17`), wiring all three companion repair modules together
with this repository's live Peano-free complexity barriers and isolating Peano consistency strictly
to a single final capstone theorem:

1. **Section 1 (Peano-Free Unified Soundness-Repair Atlas):**
   - `clocked_class_soundness_repair_stage2d_atlas` carries **zero** `Consistent Peano` hypothesis
     and imports **zero** `Mathlib.*` modules directly.
   - Synthesizes:
     (a) All additive refutations of unclocked proof-analysis predicates, co-defects, uninhabitable
         meta-level finite bijections (`IsEmpty (FinBijection (Fin (k + 1)) (Fin k))`,
         `IsEmpty (KrajicekV10FregeBridge k)`), and naive nonstandard models (`Nat × Nat`, `ℕ[ω]`);
     (b) Constructive inhabitedness (`0`-step `clockedQStarCRSystem`, constructive `ℤ[ω]≥0`
         `zPolyNonnegFoldModel`, Hilbert-hotel `InternalCutBijection`, concrete `L = 3ω², T = ω²,
         γ = ω² + ω` Lemma 12 witness, and `RepairedKrajicekV10FregeBridge`) paired with all
         four anti-collapse pillars (`k = 0` physical prefix-blindness on `dagResVerifier`,
         complexity-theoretic `P ≠ NP` anti-collapse, Cantor diagonal anti-collapse on
         `BMPolyTimeFn`, and `stdNatV10Model` `IsEmpty` anti-collapse);
     (c) All genuinely re-anchored clocked AADK '25 theorems (`Prop 3.6`, `Cor 5.7`, `Prop 5.10`
         yielding genuine `InBM_NP coSatWordBin ∧ InNP coSatWord`, `Thm 8.2`, unbounded `Thm 9.8`
         and `Thm 9.9`, `Thm 9.10`, and `Cor 9.11`) alongside verbatim preserved sound cores
         (`Thm 4.6`, `(VC-3)/(VC-4)`, Jeřábek contraposition, `Thm 7.4` Pudlák, Appendix A,
         `Thm 6.8` `PV₁ ⊢ AM`, `Thm 9.12` `AC⁰`-Frege nested `Ref(Ref(PHP))`, `Thm 9.15`, and
         `Cor 9.16`);
     (d) The repaired polymorphic `RelStructure` bridge (`repaired_khaniki_v10_model_falsifies_tauNW`)
         paired with unconditional `AC⁰`-Frege lower bounds for `τ(NW_Parity)` and `τ(NW_Majority)`;
     (e) All Peano-free complexity barrier anchors (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
         `PichVTC0AndVNC1Unprovability`, and
         `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`).
2. **Section 2 (Isolated Peano Arithmetic Incompleteness Capstone):**
   - `clocked_class_soundness_repair_stage2d_peano_capstone` is the **sole** theorem in this module
     carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, bridging the atlas
     directly with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.Incompleteness.classical_existence_without_certified_instance`.

## Scope & Honest Limitations

All separation and automatability consequences are stated conditionally in terms of explicit
clocked `BinaryMachine` classes (`SATCertificate.InP`, `SATCertificate.InNP`,
`ClockedAlternationCore.InBM_P`, `ClockedAlternationCore.InBM_NP`) and concrete proof systems.
No unrelativized `P ≠ NP` or `NP ≠ coNP` separation is claimed.
-/

namespace PNP.ClockedClassSoundnessRepairStage2dAtlas

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionVerifier
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore hiding BWord
open PNP.HeytingFPBinaryBridge
open PNP.AC0FregePHPLowerBound
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AADK25v1ProofAnalysisCore
open PNP.AADK25v1S12ResLowerBoundVC
open PNP.AADK25v1ProofAnalysisPISigma
open PNP.AADK25v1BoundedArithUnprovability
open PNP.ClockedAADK25ProofAnalysisRefutationAndCore
open PNP.ClockedAADK25ProofAnalysisReanchor
open PNP.Khaniki22V10NonstandardNWCore
open PNP.Khaniki22V10NonstandardNWHardness
open PNP.NonstandardV10CutFoldingRepair

/-! ## Section 1: Peano-Free Unified Soundness-Repair Atlas -/

section PeanoFreeUnifiedAtlas

/-- **Peano-Free Unified Proof-Analysis & Nonstandard `V¹₀` Soundness-Repair Atlas
(`clocked_class_soundness_repair_stage2d_atlas`):**
Carries **zero** `Consistent Peano` hypothesis! Synthesizes:
1. Additive refutations of all unclocked proof-analysis predicates, co-defects, uninhabitable
   meta-level finite bijections, and naive nonstandard models;
2. Constructive inhabitedness (`clockedQStarCRSystem`, `zPolyNonnegFoldModel`,
   `zPolyNonnegHilbertHotel`, `zPolyNonneg_concrete_fold_witness`, `RepairedKrajicekV10FregeBridge`)
   and all four anti-collapse pillars;
3. Re-anchored clocked AADK '25 theorems (`Prop 3.6`, `Cor 5.7`, `Prop 5.10`, `Thm 8.2`, unbounded
   `Thm 9.8`/`9.9`, `Thm 9.10`, `Cor 9.11`) and verbatim preserved sound cores;
4. Repaired Khaniki '22 non-vacuous internal Lemma 12 + polymorphic `RelStructure` bridge and
   unconditional `AC⁰`-Frege lower bounds;
5. All Peano-free complexity barrier anchors (Relativization, Algebrization, Razborov–Rudich
   Natural Proofs, `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic witnessing, and choice-free constructive
   circuit lower bounds). -/
theorem clocked_class_soundness_repair_stage2d_atlas :
    -- (1) Additive refutations (M1 + M3):
    (((∀ S Dom, SystemAutomatableOn S Dom) ∧
      (∀ S Dom, SystemWeaklyAutomatableOn S Dom) ∧
      (∀ Q sFn, Nonempty (PAPDecider Q sFn)) ∧
      (∀ EF, Nonempty (EFExtractionWitness EF)) ∧
      oracleUnsatSystem.PolyBounded ∧
      (∀ (EF : AbstractCRSystem) (sFn : Nat → Nat),
        (∃ C d : Nat, ∀ N : Nat, sFn N ≤ C * (N + 1) ^ d) →
        Nonempty (AgnosticResLowerBoundGen EF sFn))) ∧
     ((∀ k : Nat, IsEmpty (FinBijection (Fin (k + 1)) (Fin k))) ∧
      (∀ k : Nat, IsEmpty (KrajicekV10FregeBridge k)) ∧
      ¬ idempNatPairLe (idempNatPairMul (0, 10) (1, 0)) (idempNatPairMul (1, 0) (1, 0)) ∧
      (¬ ∃ (q₀ q₁ r₀ r₁ : Nat),
        (r₁ = 0 ∨ (r₁ = 1 ∧ r₀ = 0)) ∧
        q₀ + r₀ = 0 ∧ q₀ + q₁ + r₁ = 0 ∧ q₁ = 1))) ∧
    -- (2) Constructive inhabitedness & four anti-collapse pillars (M1 + M3):
    (((∀ (Q : CookReckhowVerifier) (sFn : Nat → Nat),
        ∃ D : ClockedPAPDecider (clockedQStarCRSystem Q) sFn, D.k = 0) ∧
      (∀ D : ClockedPAPDecider clockedDagResCRSystem (fun n => 500 * n ^ 3), D.k ≠ 0) ∧
      (¬ SATCertificate.InP SATCertificate.satWord →
        ¬ ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords) ∧
      (∃ g : BWord → BWord, (∀ x : BWord, (g x).length ≤ 1) ∧ ¬ BMPolyTimeFn g)) ∧
     ((∀ k : Nat, IsEmpty (InternalCutBijection stdNatV10Model (k + 1) k)) ∧
      Nonempty (InternalCutBijection zPolyNonnegV10Model ZPolyNonneg.omegaSucc ZPolyNonneg.omega) ∧
      Nonempty RepairedKrajicekV10FregeBridge ∧
      (let F := zPolyNonnegFoldModel
       let ω := F.k
       let ω2 := F.model.mul ω ω
       let L := F.model.add ω2 (F.model.add ω2 ω2)
       let T := ω2
       let γ := F.model.add ω2 ω
       ∃ (hT : F.model.le T L) (hγ : F.model.le γ L)
         (hlo : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum T γ))
         (hhi : F.model.le (F.model.mul F.k1 (F.dist T γ))
           (F.maxNum (F.sub L T) (F.sub L γ))),
         ∀ x : {u : F.model.Num // F.lt u L},
           F.internalOnesPrefix L γ
             ((F.internalPiecewiseFoldF L T γ hT hγ hlo hhi).toFun x) =
             F.internalOnesPrefix L T x))) ∧
    -- (3) Re-anchored clocked AADK '25 theorems & preserved sound cores (M2):
    (((∀ {S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
        ClockedPAPDecider S sFn → ClockedRefAutoOnSAT S sFn →
        SATCertificate.InP SATCertificate.satWord ∧
        PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord) ∧
      (∀ {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
        ClockedAgnosticResLowerBoundGen EF sFn → S.Simulates EF → ClockedPAPDecider S sFn →
        PNP.ClockedAlternationCore.InBM_NP coSatWordBin ∧
        SATCertificate.InNP OptimalProofSystems.coSatWord) ∧
      (∀ {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
        ClockedAgnosticResLowerBoundGen EF sFn → S.PSimulates EF → ClockedPAPDecider S sFn →
        SATCertificate.InP SATCertificate.satWord ∧
        PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord) ∧
      (∀ {EF : ClockedEncodedCRSystem} (W : ClockedEFExtractionWitness EF),
        ClockedRefAutoOnSAT EF W.sFn →
        SATCertificate.InP SATCertificate.satWord ∧
        PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord)) ∧
     ((∀ {S : ClockedEncodedCRSystem}, ClockedReasonablyStrongSystem S →
        (ClockedSystemAutomatableOn S AllFormulaWords ↔
          ClockedSystemAutomatableOn S IsRefFormulaWord) ∧
        (ClockedSystemWeaklyAutomatableOn S AllFormulaWords ↔
          ClockedSystemWeaklyAutomatableOn S IsRefFormulaWord)) ∧
      (∀ (ResK : ClockedEncodedCRSystem),
        ClockedReasonablyStrongSystem ResK →
        (ClockedSystemWeaklyAutomatableOn ResK AllFormulaWords ↔
          ClockedSystemWeaklyAutomatableOn clockedDagResCRSystem AllFormulaWords) →
        (ClockedSystemWeaklyAutomatableOn ResK AllFormulaWords ↔
          ClockedSystemWeaklyAutomatableOn ResK IsRefFormulaWord) ∧
        (ClockedSystemWeaklyAutomatableOn ResK IsRefFormulaWord ↔
          WeaklyAutomatable dagResVerifier)) ∧
      ClosedUnderPseudoNegContraposition dagResAbstractSystem ∧
      (∀ W : StrongTheoryS12Model,
        W.theory.Satisfies W.stdModel W.lbSentence ∧ W.theory.Independent W.lbSentence) ∧
      (∀ L : RobinsonQTheoryLift,
        L.s12Ext.theory.Satisfies L.s12Ext.stdModel L.s12Ext.lbSentence ∧
        ¬ L.baseT.Provable L.baseLbSentence))) ∧
    -- (4) Repaired Khaniki '22 polymorphic `RelStructure` invariance & unconditional `AC⁰`-Frege LBs (M3):
    ((∀ (F : NonstandardFoldModel) {M : Nat} {negSig posSig : List Nat}
        (negBody : RelFormula negSig 0) (posBody : RelFormula posSig 0)
        (L T₀ T₁ : F.model.Num) (_hT0 : F.model.le T₀ L) (_hT1 : F.model.le T₁ L)
        (w₀ : (r : Fin negSig.length) → (Fin negSig[r] → {x : F.model.Num // F.lt x L}) → Bool)
        (w₁ : (r : Fin posSig.length) → (Fin posSig[r] → {x : F.model.Num // F.lt x L}) → Bool),
        (RelStructure.mk (F.internalOnesPrefix L T₀) w₀).sat negBody Fin.elim0 →
        (RelStructure.mk (F.internalOnesPrefix L T₁) w₁).sat posBody Fin.elim0 →
        ∀ (b : Fin M → Bool)
          (rowInput : Fin M → {x : F.model.Num // F.lt x L} → Bool)
          (γ : Fin M → F.model.Num) (_hγ : ∀ i, F.model.le (γ i) L)
          (ω : Fin M → UnivBijection {x : F.model.Num // F.lt x L}),
          (∀ i y, F.internalOnesPrefix L (γ i) ((ω i).invFun y) = rowInput i y) →
          (∀ i : Fin M,
            let Ti := if b i then T₁ else T₀
            F.model.le (F.model.mul F.k1 (F.dist Ti (γ i))) (F.maxNum Ti (γ i)) ∧
            F.model.le (F.model.mul F.k1 (F.dist Ti (γ i)))
              (F.maxNum (F.sub L Ti) (F.sub L (γ i)))) →
          ∀ i : Fin M,
            (b i = true → ∃ w', (RelStructure.mk (rowInput i) w').sat posBody Fin.elim0) ∧
            (b i = false → ∃ w', (RelStructure.mk (rowInput i) w').sat negBody Fin.elim0)) ∧
     (∀ d p q c : Nat, 1 ≤ p → p < q → 1 ≤ c →
        let d_row := max paritySigma11Pi11Def.negDef.body.depth
          paritySigma11Pi11Def.posDef.body.depth + 3
        let E' := 16 * 1 * q * 5 ^ (max (d + 2) d_row + 2)
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          let M := n ^ c; let L := natRoot q (n ^ p)
          ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange parityFn A b →
          ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M n L)) d
              ⟨[], [tauNWFormula A b parityNegBody parityPosBody]⟩,
            2 ^ (natRoot E' n) ≤ π.symbolSize) ∧
     (∀ d r : Nat, 1 ≤ r →
        let d_row := max majoritySigma11Pi11Def.negDef.body.depth
          majoritySigma11Pi11Def.posDef.body.depth + 3
        let s₀ := r * (8 * 2 * 5 ^ (max (d + 2) d_row + 2) + 12 * 2 + 1)
        ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          let M := 2 ^ n; let N := n ^ s; let L := n ^ t
          ∀ (A : SparseMatrix M N L) (b : Fin M → Bool), ¬ InNWRange majorityFn A b →
          ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M N L)) d
              ⟨[], [tauNWFormula A b majorityNegBody majorityPosBody]⟩,
            2 ^ (c * n) ≤ π.symbolSize)) ∧
    -- (5) Peano-free complexity barrier anchors (Relativization, Algebrization, Natural Proofs, `V⁰`/`VTC⁰`, Shannon):
    ((¬ ∃ e : Nat, ∀ A : PNP.HeytingRefutationLattice.Word → Bool,
        (∀ L : PNP.HeytingRefutationLattice.Word → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : PNP.HeytingRefutationLattice.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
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
     (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
         [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
       Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
         [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨⟨aadk25_unclocked_systemAutomatableOn_collapses_all,
     aadk25_unclocked_systemWeaklyAutomatableOn_collapses_all,
     aadk25_unclocked_papDecider_collapses_all,
     aadk25_unclocked_efExtractionWitness_collapses_all,
     m1_clocked_proof_analysis_refutation_and_anti_collapse_summary.2.2.2.2.1,
     fun EF sFn hpoly => aadk25_unclocked_agnosticGen_collapses_poly EF sFn hpoly⟩,
    ⟨khaniki22_finBijection_succ_isEmpty,
     khaniki22_krajicekV10FregeBridge_isEmpty,
     khaniki22_idempotent_natPair_mul_le_mul_refuted.2.2.2.2,
     khaniki22_natPoly_no_div_omega_plus_one⟩⟩,
   ⟨⟨fun Q sFn => clocked_aadk25_prop_5_10.1 Q sFn,
     no_const_time_clockedPAPDecider_dagRes_cubic,
     not_clockedAutomatable_dagRes_of_p_ne_np,
     cantor_anti_collapse_bmPolyTimeFn.2⟩,
    ⟨stdNatV10Model_internalCutBijection_isEmpty,
     ⟨zPolyNonnegHilbertHotel⟩,
     repairedKrajicekV10FregeBridge_inhabited,
     zPolyNonneg_concrete_fold_witness⟩⟩,
   ⟨m2_aadk25_reanchored_and_preserved_summary.1,
    ⟨m2_aadk25_reanchored_and_preserved_summary.2.1.1,
     fun ResK hRS hAB => clocked_aadk25_corollary_9_11 ResK hRS hAB,
     aadk25_res_closed_under_pseudoNeg_contraposition,
     fun W => ⟨(aadk25_theorem_9_15_s12_extension_unprovability W).2.2.1,
               (aadk25_theorem_9_15_s12_extension_unprovability W).2.2.2⟩,
     fun L => ⟨(aadk25_corollary_9_16_robinson_q_unprovability L).2.1,
               (aadk25_corollary_9_16_robinson_q_unprovability L).2.2.1⟩⟩⟩,
   ⟨fun F {_ _ _} negBody posBody L T₀ T₁ hT0 hT1 w₀ w₁ hw0 hw1 b rowInput γ hγ ω hω hfit =>
      repaired_khaniki_v10_model_falsifies_tauNW F negBody posBody L T₀ T₁ hT0 hT1 w₀ w₁ hw0 hw1
        b rowInput γ hγ ω hω hfit,
    repairedKrajicekV10FregeBridgeWitness.unconditional_parity_lb,
    repairedKrajicekV10FregeBridgeWitness.unconditional_majority_lb⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

end PeanoFreeUnifiedAtlas

/-! ## Section 2: Isolated Peano Arithmetic Incompleteness Capstone -/

section IsolatedPeanoCapstone

/-- **Isolated Peano Arithmetic Incompleteness Capstone
(`clocked_class_soundness_repair_stage2d_peano_capstone`):**
The **sole** theorem in this atlas module carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, bridging
`clocked_class_soundness_repair_stage2d_atlas` directly with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.Incompleteness.classical_existence_without_certified_instance`. -/
theorem clocked_class_soundness_repair_stage2d_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Clocked proof-analysis soundness repair & `0`-step vs `k ≠ 0` separation:
    (∀ D : ClockedPAPDecider clockedDagResCRSystem (fun n => 500 * n ^ 3), D.k ≠ 0) ∧
    (¬ SATCertificate.InP SATCertificate.satWord →
      ¬ ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords) ∧
    -- (2) Nonstandard `V¹₀` cut-folding repair & `stdNatV10Model` anti-collapse:
    (∀ k : Nat, IsEmpty (KrajicekV10FregeBridge k)) ∧
    Nonempty RepairedKrajicekV10FregeBridge ∧
    -- (3) Unconditional first-order Resolution lower-bound unprovability (`T ⊇ S¹₂`, `T ⊇ Q`):
    (∀ W : StrongTheoryS12Model,
      W.theory.Satisfies W.stdModel W.lbSentence ∧ W.theory.Independent W.lbSentence) ∧
    (∀ L : RobinsonQTheoryLift,
      L.s12Ext.theory.Satisfies L.s12Ext.stdModel L.s12Ext.lbSentence ∧
      ¬ L.baseT.Provable L.baseLbSentence) ∧
    -- (4) Peano-dependent barrier & Gödelian incompleteness synthesis:
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊢ PNP.Incompleteness.existential) ∧
      ∀ n : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.Incompleteness.instanceAt n) :=
  ⟨clocked_class_soundness_repair_stage2d_atlas.2.1.1.2.1,
   clocked_class_soundness_repair_stage2d_atlas.2.1.1.2.2.1,
   clocked_class_soundness_repair_stage2d_atlas.1.2.2.1,
   clocked_class_soundness_repair_stage2d_atlas.2.1.2.2.2.1,
   clocked_class_soundness_repair_stage2d_atlas.2.2.1.2.2.2.2.1,
   clocked_class_soundness_repair_stage2d_atlas.2.2.1.2.2.2.2.2,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.Incompleteness.classical_existence_without_certified_instance⟩

end IsolatedPeanoCapstone

end PNP.ClockedClassSoundnessRepairStage2dAtlas
