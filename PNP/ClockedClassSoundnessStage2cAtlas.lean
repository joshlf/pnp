/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedBFNWPublishableProofsRepairCore
import PNP.ClockedFR96TruthTableClosureRepairCore
import PNP.ClockedGW14QuantifiedDerandRepairCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Clocked Complexity-Class Soundness Repair for `BFNW`, `FR '96`, & `GW '14` / `Tell '18–'19`

This synthesis atlas unifies the three clean-room clocked soundness repairs developed in:

- `PNP.ClockedBFNWPublishableProofsRepairCore` (Babai–Fortnow–Nisan–Wigderson 1993 publishable
  proofs, instance checkers, and length-regular reductions),
- `PNP.ClockedFR96TruthTableClosureRepairCore` (Fortnow–Reingold 1996 `PP` truth-table and
  `O(log n)`-adaptive query-tree closure across all 12 complexity classes), and
- `PNP.ClockedGW14QuantifiedDerandRepairCore` (Goldreich–Wigderson 2014 and Tell 2018–2019
  quantified derandomization, `Gap-CAPP`, and wire-exponent-lifting lower-bound bridges),

and connects them directly to four classical and proof-theoretic barriers in the repository
(Relativization, Algebrization, Natural Proofs, and Pich–Krajíček Bounded Arithmetic `VTC⁰`/`VNC¹`),
with `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` isolated strictly to the final
grand-capstone theorem.

## Literature Anchors

- László Babai, Lance Fortnow, Noam Nisan, and Avi Wigderson, *BPP has subexponential time
  simulations unless EXPTIME has publishable proofs*, Computational Complexity 3(4):307–318, 1993,
  `doi:10.1007/BF01275486`.
- Lance Fortnow and Nick Reingold, *PP is closed under truth-table reductions*, Information and
  Computation 124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`.
- Richard Beigel, Nick Reingold, and Daniel Spielman, *PP is closed under intersection*, J. Comput.
  Syst. Sci. 50(2):191–202, 1995, `doi:10.1006/jcss.1995.1017`.
- Seinosuke Toda, *PP is as hard as the polynomial-time hierarchy*, SIAM J. Comput. 20(5):865–877,
  1991, `doi:10.1137/0220053`.
- Oded Goldreich and Avi Wigderson, *On derandomizing algorithms that err extremely rarely*,
  STOC 2014, pp. 109–118, `doi:10.1145/2591796.2591808`.
- Roei Tell, *Quantified derandomization of linear threshold circuits*, STOC 2018, pp. 855–865,
  `doi:10.1145/3188745.3188822`.
- Roei Tell, *Improved Bounds for Quantified Derandomization of Constant-Depth Circuits and
  Polynomials*, Computational Complexity 28(2):259–343, 2019, `doi:10.1007/s00037-019-00179-2`.
- Lijie Chen and Roei Tell, *Bootstrapping results for threshold circuits "just beyond" known
  lower bounds*, STOC 2019, pp. 34–41, `doi:10.1145/3313276.3316333`.
- Scott Aaronson and Avi Wigderson, *Algebrization: A New Barrier in Complexity Theory*, ACM Trans.
  Comput. Theory 1(1):2:1–2:54, 2009, `doi:10.1145/1490270.1490272`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. Syst. Sci. 55(1):24–35,
  1997, `doi:10.1006/jcss.1997.1494`.

## Main Sections

1. **Unified Unclocked Collapse Refutations (`stage2c_unclocked_collapse_refutations`):**
   Certifies the exact unclocked collapse defects across all three families and all six co-defects
   (`BFNW` `InCircuitMA`, `InstanceChecker`, `LengthRegularReduction`, `HasExpCompleteChecker`;
   all 12 `FR '96` classes including `InPAdaptiveLogPPFamily`; `GW '14`/`Tell '18`/`Tell '19`
   `QuantifiedDerand`, `GapCAPPSolver`, `Tell18QuantifiedToWilliamsBridge` short-circuit, and dead
   `cost`/`stepCost` fields).
2. **Constructive Inhabitedness & Unconditional Anti-Collapse
   (`stage2c_constructive_inhabitedness_and_anticollapse`):**
   Simultaneously proves that every repaired clocked class is constructively inhabited by concrete
   `BinaryMachine` / `OracleTapeMachine` programs and unconditionally avoids total collapse
   (via Cantor diagonalization for `BFNW` and `FR '96`, and prefix-locality sublinear-time
   impossibility for `GW '14`/`Tell '18`/`Tell '19`).
3. **Re-Anchored Clocked Main Theorems (`stage2c_reanchored_clocked_theorems`):**
   Unites the repaired `BFNW` dichotomy and non-vacuous contrapositive, the repaired `FR '96` `PP`
   closure equalities and `O(log n)`-adaptive inclusion, and the repaired `GW '14` / `Tell '18` /
   `Tell '19` quantified-derandomization and `NEXP ⊄ TC⁰` bridges.
4. **Four Peano-Free Barrier Bridges (`Section 4`):**
   - `stage2c_relativization_barrier_bridge` (Baker–Gill–Solovay relativization),
   - `stage2c_algebrization_barrier_bridge` (Aaronson–Wigderson algebrization),
   - `stage2c_natural_proofs_barrier_bridge` (Razborov–Rudich natural proofs & `IKW` bypass),
   - `stage2c_bounded_arithmetic_barrier_bridge` (Pich–Krajíček `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing).
5. **Peano-Free Synthesis & Peano-Isolated Grand Capstone (`Section 5`):**
   - `stage2c_clocked_soundness_peano_free_synthesis` (zero Peano consistency assumptions),
   - `stage2c_clocked_soundness_grand_capstone` (strictly isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`).

## Scope and Axioms

Zero direct `import Mathlib.*` lines appear in this atlas. Every theorem relies strictly on Lean's
standard axioms (`[propext, Classical.choice, Quot.sound]`). Unrelativized `P vs NP`, unconditional
`EXP ⊄ P/poly`, unconditional `NEXP ⊄ TC⁰`, and unconditional `promise-BPP = promise-P` remain open
and are not claimed.
-/

namespace PNP.ClockedClassSoundnessStage2cAtlas

open PNP.OracleCircuit (Word)
open PNP.ClockedBFNWPublishableProofsRepairCore hiding Word
open PNP.ClockedFR96TruthTableClosureRepairCore hiding Word
open PNP.ClockedGW14QuantifiedDerandRepairCore
open PNP.BFNWPublishableProofsCollapse
  (InCircuitMA InstanceChecker LengthRegularReduction HasExpCompleteChecker PolyBounded
   ClassInPPolyAE BFNWAmplifier)
open PNP.BFNWSubexpDerandomizationCore (IoSubexpDerandomizes)
open PNP.FR96PPTruthTableClosureTheorem
  (LangFamily InPPFamily InBinaryPPFamily InPTT_PPFamily InBPPTT_PPFamily InPPTT_PPFamily
   InNPFamily InCeqPFamily InCoCeqPFamily InBPPFamily InPTT_NPFamily InPTT_CeqPFamily
   InPAdaptiveLogPPFamily)
open PNP.GW14QuantifiedDerandCore
  (NonOverlapBudget QuantifiedDerand GapCAPPSolver DeterministicSubcubeFinder
   IsPureAC0 AC0XorCircuit InAC0XorClass Depth1Clause InDepth1Clause subexpExp subexpBudget)
open PNP.Tell18TC0QuantifiedDerandTheorem
  (HasTell18SuperlinearWires PolyWireTC0Class Tell18WireReductionSchedule
   Tell18QuantifiedToWilliamsBridge tell18ExceptionalBudget tell18RuntimeBound tell18WireExpDenom)
open PNP.Tell19ModularPolyQuantifiedDerand
  (BundledGF2Poly InLowDegGF2Poly Depth4AC0XorClass Tell19Depth4Reducer)
open PNP.AllenderKouckyTC0Amplification (natCeilRoot)
open PNP.AC0ParityLowerBound (AC0Circuit)
open PNP.ThresholdAndNaturalProofsFrontier (TC0Circuit InTC0)
open PNP.Depth3TC0AndPRFFrontier (TC0Depth3PRF UsefulAgainstDepth3TC0 UsefulAgainstTC0)
open PNP.NaturalProofsBarrier
  (ConstructiveProperty LargeDensity UsefulAgainstBitSize TruthTableProperty PRFEnsemble PRFSecure
   isFirstHardProp uniformHits razborov_rudich_natural_proofs_barrier
   firstHardTable_useful_yet_anti_large compileTableauWord_non_extensional)
open PNP.EasyWitnessWilliamsBridge
  (SuccinctTableVerifier HasEasyWitnesses WilliamsComplexitySystem
   AlgorithmicLowerBoundHypothesis AcceptsTable)
open PNP.CT19ThresholdBootstrappingTheorem (CT19UniformTC0CAPPBridge)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.AlgebrizationBarrier
  (IsPrimeModulus mleExt boolSupportCount sumcheckVerify honestSumcheckProver allFieldPoints
   arithQBFRound arithFormula boolToZMod algExtOracle algFixOracle sepOracle
   three_barriers_p_vs_np_synthesis)
open PNP.SelfReduciblePSPACE (evalQBF)
open PNP.PichVTC0AndVNC1Unprovability
  (witnessedCircuitLBMatrix v0_vtc0_vnc1_unconditional_witnessing_contrast)
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.GrandBarrierSynthesis
  (unconditional_constructive_separations_choice_free
   seven_way_not_inP_satWord_equivalence
   four_barrier_and_escape_route_synthesis)

/-! ## Section 1: Unified Unclocked Collapse Refutations -/

/-- **Unified Unclocked Collapse Refutations (`stage2c_unclocked_collapse_refutations`):**
Bundles the exact formal collapse refutations across all three complexity-class families and all
six co-defects:
1. `BFNW`: universal `InCircuitMA`, false contrapositive premise, universal `InstanceChecker`,
   universal `LengthRegularReduction`, and universal `HasExpCompleteChecker` for non-constant `EXP`.
2. `FR '96`: all 12 unclocked witness-table classes (including the 12th adaptive tree class
   `InPAdaptiveLogPPFamily`) hold universally for every `LangFamily`.
3. `GW '14` / `Tell '18` / `Tell '19`: universal `QuantifiedDerand` and `GapCAPPSolver` at any
   nominal budget `T` (including `T = 0`), direct short-circuit of `Tell18QuantifiedToWilliamsBridge`
   without any quantified derandomizer, and dead `cost`/`stepCost` fields on subcube finders,
   wire-reduction schedules, and depth-4 reducers. -/
theorem stage2c_unclocked_collapse_refutations :
    -- (1) BFNW unclocked collapses (primary + instance-checker & reduction co-defects):
    ((∀ L : Word → Bool, InCircuitMA L) ∧
     (∀ EXP : (Word → Bool) → Prop, ¬ (¬ ∀ K : Word → Bool, EXP K → InCircuitMA K)) ∧
     (∀ L : Word → Bool, ∃ IC : InstanceChecker L, IC.IsPolyBounded) ∧
     (∀ (K L : Word → Bool) (w₁ w₀ : Word),
        w₁.length = w₀.length → L w₁ = true → L w₀ = false →
        ∃ R : LengthRegularReduction K L, PolyBounded R.lenMap) ∧
     (∀ (EXP : (Word → Bool) → Prop) (L : Word → Bool), EXP L →
        (∃ w₁ w₀ : Word, w₁.length = w₀.length ∧ L w₁ = true ∧ L w₀ = false) →
        Nonempty (HasExpCompleteChecker EXP))) ∧
    -- (2) FR '96 all 12 unclocked classes universal (including `InPAdaptiveLogPPFamily`):
    (∀ L : LangFamily,
      InPPFamily L ∧ InBinaryPPFamily L ∧ InPTT_PPFamily L ∧ InBPPTT_PPFamily L ∧
      InPPTT_PPFamily L ∧ InNPFamily L ∧ InCeqPFamily L ∧ InCoCeqPFamily L ∧
      InBPPFamily L ∧ InPTT_NPFamily L ∧ InPTT_CeqPFamily L ∧ InPAdaptiveLogPPFamily L) ∧
    -- (3) GW '14 / Tell '18 / Tell '19 total collapses, bridge short-circuit, & dead costs:
    ((∀ {γ : Type} (InClass : Nat → γ → Prop) (evalC : γ → Word → Bool) (B T : Nat → Nat),
        NonOverlapBudget B → Nonempty (QuantifiedDerand InClass evalC B T)) ∧
     (∀ {γ : Type} (InClass : Nat → γ → Prop) (evalC : γ → Word → Bool) (T : Nat → Nat),
        Nonempty (GapCAPPSolver InClass evalC T)) ∧
     (∀ {sys : WilliamsComplexitySystem} {d A c wExp : Nat}
        {T_gap S D_bound T_fast : Nat → Nat},
        Tell18QuantifiedToWilliamsBridge sys d A c wExp T_gap S D_bound T_fast →
        Nonempty (CT19UniformTC0CAPPBridge sys S D_bound T_fast) ∧
        (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S))) ∧
     (∀ {γ : Type} {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool} {k T : Nat → Nat},
        DeterministicSubcubeFinder InClass evalC k T → ∀ T' : Nat → Nat,
        Nonempty (DeterministicSubcubeFinder InClass evalC k T')) ∧
     (∀ {d c wExp rExp : Nat}, Tell18WireReductionSchedule d c wExp rExp → ∀ rExp' : Nat,
        Nonempty (Tell18WireReductionSchedule d c wExp rExp')) ∧
     (∀ {s B k d_p T : Nat → Nat}, Tell19Depth4Reducer s B k d_p T → ∀ T' : Nat → Nat,
        Nonempty (Tell19Depth4Reducer s B k d_p T'))) :=
  ⟨⟨bfnw_inCircuitMA_universal, bfnw_not_ma_hypothesis_false, bfnw_instanceChecker_poly_universal,
    bfnw_lengthRegularReduction_universal, bfnw_hasExpCompleteChecker_of_nonconst⟩,
   fr96_all_12_classes_universal,
   ⟨fun InClass evalC B T hB => gw14_quantifiedDerand_total_collapse InClass evalC B T hB,
    fun InClass evalC T => gw14_gapCAPPSolver_total_collapse InClass evalC T,
    fun W => tell18_williamsBridge_short_circuit W,
    fun F T' => ⟨gw14_subcubeFinder_cost_dead F T'⟩,
    fun S rExp' => ⟨tell18_wireSchedule_cost_dead S rExp'⟩,
    fun R T' => ⟨tell19_depth4Reducer_cost_dead R T'⟩⟩⟩

/-! ## Section 2: Constructive Inhabitedness & Unconditional Anti-Collapse -/

/-- **Constructive Inhabitedness & Unconditional Anti-Collapse
(`stage2c_constructive_inhabitedness_and_anticollapse`):**
Certifies simultaneously that every repaired clocked class is inhabited by concrete finite
`BinaryMachine` / `OracleTapeMachine` programs AND unconditionally rejects total collapse (with
zero open conjectures):
1. `BFNW`: constant languages inhabit `ClockedInCircuitMA` and `ClockedInstanceChecker`, while
   Cantor diagonalization unconditionally separates `ClockedInCircuitMA`, `ClockedInstanceChecker`,
   and `ClockedLengthRegularReduction` from their unclocked counterparts and witnesses
   `∃ EXP, ¬ ∀ K, EXP K → ClockedInCircuitMA K`.
2. `FR '96`: `constTrueFamily`, `constFalseFamily`, and `firstBitFamily` inhabit all clocked
   classes, while `diagNotClockedPP` lies inside all 12 unclocked classes and strictly outside all
   12 clocked classes.
3. `GW '14` / `Tell '18` / `Tell '19`: depth-1 clauses and low-degree `𝔽₂`-polynomials inhabit
   `ClockedQuantifiedDerand` and `ClockedGapCAPPSolver` at `T = 1`, while prefix-locality proves
   unconditional emptiness at every sublinear budget `T(n)` for `AC⁰[⊕]`, `PolyWireTC0Class`
   (blocking the `Tell '18` bridge short-circuit), and `HasTell18SuperlinearWires`. -/
theorem stage2c_constructive_inhabitedness_and_anticollapse :
    -- (1) BFNW inhabitedness + Cantor anti-collapse + non-vacuous contrapositive premise:
    ((ClockedInCircuitMA (fun _ => true) ∧ ClockedInCircuitMA (fun _ => false) ∧
      Nonempty (ClockedInstanceChecker (fun _ => true)) ∧
      Nonempty (ClockedInstanceChecker (fun _ => false))) ∧
     (InCircuitMA diagNotClockedMA ∧ ¬ ClockedInCircuitMA diagNotClockedMA) ∧
     ((∃ IC : InstanceChecker diagNotClockedIC, IC.IsPolyBounded) ∧
      ¬ Nonempty (ClockedInstanceChecker diagNotClockedIC)) ∧
     ((∃ R : LengthRegularReduction diagNotClockedMA headBitLang, PolyBounded R.lenMap) ∧
      ¬ Nonempty (ClockedLengthRegularReduction diagNotClockedMA headBitLang)) ∧
     (∃ EXP : (Word → Bool) → Prop, ¬ ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K)) ∧
    -- (2) FR '96 inhabitedness + complete 12-class Cantor separation:
    (((ClockedInPPFamily constTrueFamily ∧ ClockedInPAdaptiveLogPPFamily constTrueFamily) ∧
      (ClockedInPPFamily constFalseFamily ∧ ClockedInPAdaptiveLogPPFamily constFalseFamily) ∧
      (ClockedInPPFamily firstBitFamily ∧ ClockedInPAdaptiveLogPPFamily firstBitFamily)) ∧
     ((InPPFamily diagNotClockedPP ∧ InBinaryPPFamily diagNotClockedPP ∧
       InPTT_PPFamily diagNotClockedPP ∧ InBPPTT_PPFamily diagNotClockedPP ∧
       InPPTT_PPFamily diagNotClockedPP ∧ InNPFamily diagNotClockedPP ∧
       InCeqPFamily diagNotClockedPP ∧ InCoCeqPFamily diagNotClockedPP ∧
       InBPPFamily diagNotClockedPP ∧ InPTT_NPFamily diagNotClockedPP ∧
       InPTT_CeqPFamily diagNotClockedPP ∧ InPAdaptiveLogPPFamily diagNotClockedPP) ∧
      (¬ ClockedInPPFamily diagNotClockedPP ∧ ¬ ClockedInBinaryPPFamily diagNotClockedPP ∧
       ¬ ClockedInPTT_PPFamily diagNotClockedPP ∧ ¬ ClockedInBPPTT_PPFamily diagNotClockedPP ∧
       ¬ ClockedInPPTT_PPFamily diagNotClockedPP ∧ ¬ ClockedInNPFamily diagNotClockedPP ∧
       ¬ ClockedInCeqPFamily diagNotClockedPP ∧ ¬ ClockedInCoCeqPFamily diagNotClockedPP ∧
       ¬ ClockedInBPPFamily diagNotClockedPP ∧ ¬ ClockedInPTT_NPFamily diagNotClockedPP ∧
       ¬ ClockedInPTT_CeqPFamily diagNotClockedPP ∧
       ¬ ClockedInPAdaptiveLogPPFamily diagNotClockedPP))) ∧
    -- (3) GW '14 / Tell '18 / Tell '19 inhabitedness + sublinear-time prefix-locality anti-collapse:
    ((Nonempty (ClockedQuantifiedDerand encDepth1Clause InDepth1Clause Depth1Clause.eval
        (fun n => 2 ^ (n - 1) - 1) (fun _ => 1)) ∧
      Nonempty (ClockedGapCAPPSolver encDepth1Clause InDepth1EmptyOrUnsatClause
        Depth1Clause.eval (fun _ => 1)) ∧
      (∀ (d : Nat → Nat), (∀ n, 1 ≤ n → 1 ≤ d n) →
        Nonempty (ClockedQuantifiedDerand encGF2Poly (InLowDegGF2Poly d)
          BundledGF2Poly.eval (fun n => 2 ^ (n - d n) - 1) (fun _ => 1)))) ∧
     (∀ {d : Nat} {s B T : Nat → Nat} (n : Nat), 1 ≤ n → T n + 2 ≤ s n →
        IsEmpty (ClockedQuantifiedDerand encAC0XorCircuit (InAC0XorClass d s)
          AC0XorCircuit.eval B T)) ∧
     (∀ {d : Nat} {s T : Nat → Nat} (n : Nat), T n + 2 ≤ s n →
        IsEmpty (ClockedGapCAPPSolver encAC0XorCircuit (InAC0XorClass d s)
          AC0XorCircuit.eval T)) ∧
     (∀ {d A c wExp : Nat} {T : Nat → Nat} (m : Nat), T m + 2 ≤ A * (m + 2) ^ c →
        IsEmpty (ClockedGapCAPPSolver encTC0Circuit (PolyWireTC0Class d A c wExp)
          TC0Circuit.eval T)) ∧
     (∀ {d c wExp : Nat} {B T : Nat → Nat} (n : Nat), 1 ≤ n →
        T n + 2 ≤ c * (n + 2) * natCeilRoot (tell18WireExpDenom d) (n + 2) →
        IsEmpty (ClockedQuantifiedDerand encTC0Circuit
          (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval B T))) :=
  ⟨⟨⟨constTrue_clockedInCircuitMA, constFalse_clockedInCircuitMA,
     ⟨constTrue_clockedInstanceChecker⟩, ⟨constFalse_clockedInstanceChecker⟩⟩,
    bfnw_clockedCircuitMA_anticollapse,
    bfnw_clockedInstanceChecker_anticollapse,
    bfnw_clockedLengthRegularReduction_anticollapse,
    bfnw_clocked_not_ma_premise_inhabited⟩,
   ⟨fr96_clocked_constructive_inhabitedness, fr96_diagNotClockedPP_separates_all_12_classes⟩,
   ⟨⟨⟨clocked_gw14_depth1_ac0_quantified_derand⟩,
     ⟨clocked_depth1_emptyOrUnsat_gapCAPP⟩,
     fun d hd => ⟨clocked_tell19_gf2_poly_quantified_derand d hd⟩⟩,
    fun n hn hSub => clocked_ac0Xor_quantifiedDerand_sublinear_empty n hn hSub,
    fun n hSub => clocked_ac0Xor_gapCAPP_sublinear_empty n hSub,
    fun m hSub => clocked_polyWireTC0_gapCAPP_sublinear_empty m hSub,
    fun n hn hSub => clocked_tell18SuperlinearTC0_quantifiedDerand_sublinear_empty n hn hSub⟩⟩

/-! ## Section 3: Re-Anchored Clocked Main Theorems -/

/-- **Unified Re-Anchored Clocked Theorems (`stage2c_reanchored_clocked_theorems`):**
Collects the full re-anchored theorem suites across `BFNW`, `FR '96`, and `GW '14` / `Tell '18` /
`Tell '19` over concrete step-counted `BinaryMachine` / `OracleTapeMachine` complexity classes. -/
theorem stage2c_reanchored_clocked_theorems :
    -- (1) Re-anchored BFNW publishable-proofs collapse, dichotomy, & non-vacuous contrapositive:
    ((∀ {EXP : (Word → Bool) → Prop},
        ClockedHasExpCompleteChecker EXP → ClassInPPolyAE EXP →
        ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∧
     (∀ {EXP : (Word → Bool) → Prop} (H : ClockedHasExpCompleteChecker EXP)
        (sz : Nat → Nat → Nat) (c e : Nat → Nat),
        (∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k)) →
        (∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∨
          ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k)) ∧
     (∀ {EXP : (Word → Bool) → Prop} (H : ClockedHasExpCompleteChecker EXP)
        (sz : Nat → Nat → Nat) (c e : Nat → Nat),
        (∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k)) →
        (¬ ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) →
        ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k))) ∧
    -- (2) Re-anchored FR '96 truth-table equalities, Boolean closure, & `O(log n)`-adaptive inclusion:
    ((∀ L : LangFamily, ClockedInPTT_PPFamily L ↔ ClockedInPPFamily L) ∧
     (∀ L : LangFamily, ClockedInBPPTT_PPFamily L ↔ ClockedInPPFamily L) ∧
     (∀ L : LangFamily, ClockedInPPTT_PPFamily L ↔ ClockedInPPFamily L) ∧
     (∀ L : LangFamily, ClockedInPPFamily L → ClockedInPPFamily (fun n x => !L n x)) ∧
     (∀ L₁ L₂ : LangFamily, ClockedInPPFamily L₁ → ClockedInPPFamily L₂ →
        ClockedInPPFamily (fun n x => L₁ n x && L₂ n x) ∧
        ClockedInPPFamily (fun n x => L₁ n x || L₂ n x)) ∧
     (∀ L : LangFamily, ClockedInPAdaptiveLogPPFamily L →
        ClockedInPTT_PPFamily L ∧ ClockedInPPFamily L)) ∧
    -- (3) Re-anchored GW '14 / Tell '18 / Tell '19 quantified derandomization & `NEXP ⊄ TC⁰` bridge:
    ((∀ {encAC0 : Nat → AC0Circuit → Word} {d e : Nat} {s k T : Nat → Nat},
        ClockedSubcubeFinder encAC0 (IsPureAC0 d s) AC0Circuit.eval k T →
        (∀ n, 1 ≤ n → subexpExp e n < k n) →
        Nonempty (ClockedQuantifiedDerand encAC0 (IsPureAC0 d s) AC0Circuit.eval
          (subexpBudget e) T)) ∧
     (∀ {encAC0Xor : Nat → AC0XorCircuit → Word} {d d' : Nat}
        {s s' B N r T_comp T_Q T_G : Nat → Nat},
        ClockedAC0XorAveragingCompiler encAC0Xor d d' s s' B N r T_comp →
        (∀ n, 1 ≤ n → 3 * B n ≤ 2 ^ n) →
        (Nonempty (ClockedQuantifiedDerand encAC0Xor (InAC0XorClass d' s')
            AC0XorCircuit.eval B T_Q) →
          Nonempty (ClockedGapCAPPSolver encAC0Xor (InAC0XorClass d s) AC0XorCircuit.eval
            (fun m => T_comp m + 1 + T_Q (N m)))) ∧
        (Nonempty (ClockedGapCAPPSolver encAC0Xor (InAC0XorClass d s) AC0XorCircuit.eval T_G) →
          Nonempty (ClockedQuantifiedDerand encAC0Xor (InAC0XorClass d s)
            AC0XorCircuit.eval B T_G))) ∧
     (∀ {encTC0 : Nat → TC0Circuit → Word} {d c wExp rExp : Nat},
        ClockedTell18WireReductionSchedule encTC0 d c wExp rExp →
        Nonempty (ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d c wExp)
          TC0Circuit.eval (tell18ExceptionalBudget d) (tell18RuntimeBound rExp))) ∧
     (∀ {encTC0 : Nat → TC0Circuit → Word} {sys : WilliamsComplexitySystem}
        {d A c wExp d' A' wExp' : Nat} {B N r T_comp T_Q S D_bound T_fast : Nat → Nat},
        ClockedTell18PolyWireToSuperlinearLift encTC0 d A c wExp d' A' wExp' B N r T_comp →
        ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d' A' wExp')
          TC0Circuit.eval B T_Q →
        ClockedTell18QuantifiedToWilliamsBridge encTC0 sys d A c wExp
          (fun m => T_comp m + 1 + T_Q (N m)) S D_bound T_fast →
        ¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) ∧
     (∀ {encAC0Xor : Nat → AC0XorCircuit → Word} {s B k d_p T : Nat → Nat},
        ClockedTell19Depth4Reducer encAC0Xor s B k d_p T →
        Nonempty (ClockedQuantifiedDerand encAC0Xor (Depth4AC0XorClass s)
          AC0XorCircuit.eval B T))) :=
  ⟨⟨fun H hP => clocked_exp_in_ppoly_implies_exp_in_ma H hP,
    fun H sz c e A => clocked_bfnw_main_dichotomy_all_roots H sz c e A,
    fun H sz c e A hnot => clocked_not_ma_implies_io_subexp H sz c e A hnot⟩,
   ⟨clocked_fr96_p_pp_tt_eq_pp_family,
    clocked_fr96_bpp_pp_tt_eq_pp_family,
    clocked_fr96_pp_pp_tt_eq_pp_family,
    fun _ hL => clocked_pp_closed_under_complement hL,
    fun _ _ h₁ h₂ => ⟨clocked_pp_closed_under_and h₁ h₂, clocked_pp_closed_under_or h₁ h₂⟩,
    fun _ h => clocked_fr96_p_pp_log_adaptive_subset_pp h⟩,
   ⟨fun F hDim => clocked_gw14_ac0_quantified_derand F hDim,
    fun comp hB => clocked_gw14_ac0_xor_quantified_to_capp comp hB,
    fun S => ⟨clocked_tell18_tc0_superlinear_quantified_derand S⟩,
    fun L Q W => (clocked_tell18_tc0_quantified_implies_nexp_not_in_tc0 L Q W).2.1,
    fun R => ⟨clocked_tell19_depth4_ac0_xor_quantified_derand R⟩⟩⟩

/-! ## Section 4: Four Peano-Free Barrier Bridges -/

/-- **Barrier Bridge 1 — Baker–Gill–Solovay Relativization (`stage2c_relativization_barrier_bridge`):**
Connects the non-vacuous clocked `BFNW` contrapositive (`clocked_not_ma_implies_io_subexp`) and
12-class `FR '96` anti-collapse directly to the repository's relativization barrier
(`bstar` collapse, `sepOracle` separation, and non-existence of any uniform oracle-collapsing
solver), with zero Peano consistency assumption. -/
theorem stage2c_relativization_barrier_bridge :
    (∀ L : Word → Bool, InNPA PNP.CircuitClosureOracle.bstar L →
      InPA PNP.CircuitClosureOracle.bstar L) ∧
    (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      (∀ L : Word → Bool, InNPA A L → InPA A L) →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
    (∃ EXP : (Word → Bool) → Prop, ¬ ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∧
    (¬ ClockedInPPFamily diagNotClockedPP ∧ ¬ ClockedInPAdaptiveLogPPFamily diagNotClockedPP) :=
  ⟨three_barriers_p_vs_np_synthesis.1.1,
   three_barriers_p_vs_np_synthesis.1.2.1,
   three_barriers_p_vs_np_synthesis.1.2.2,
   bfnw_clocked_not_ma_premise_inhabited,
   ⟨fr96_diagNotClockedPP_separates_all_12_classes.2.1,
    fr96_diagNotClockedPP_separates_all_12_classes.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Barrier Bridge 2 — Aaronson–Wigderson Algebrization (`stage2c_algebrization_barrier_bridge`):**
Connects the clocked `BFNW` (`EXP ⊆ P/poly ⇒ EXP ⊆ ClockedInCircuitMA`) and clocked `FR '96`
(`ClockedInPTT_PPFamily ↔ ClockedInPPFamily`) theorems to Sumcheck multilinear extensions
(`mleExt`), Shamir QBF arithmetization (`arithQBF_correct`), algebraic collapse
(`InPA (algExtOracle algFixOracle)`), and algebraic separation (`¬ InPA (algExtOracle sepOracle)`),
with zero Peano consistency assumption. -/
theorem stage2c_algebrization_barrier_bridge :
    (∀ {p : Nat}, IsPrimeModulus p → ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
      (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
        (honestSumcheckProver p (mleExt p A)) r = true) ∧
      (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
        ((allFieldPoints p n).filter fun r =>
          sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
    (∀ (p : Nat) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (evalQBF qs f)) ∧
    (∀ L : Word → Bool,
      InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
    (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
    (∀ L : LangFamily, ClockedInPTT_PPFamily L ↔ ClockedInPPFamily L) ∧
    (∀ {EXP : (Word → Bool) → Prop},
      ClockedHasExpCompleteChecker EXP → ClassInPPolyAE EXP →
      ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) :=
  ⟨three_barriers_p_vs_np_synthesis.2.2.1,
   three_barriers_p_vs_np_synthesis.2.2.2.1,
   three_barriers_p_vs_np_synthesis.2.2.2.2.1,
   three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   clocked_fr96_p_pp_tt_eq_pp_family,
   fun H hP => clocked_exp_in_ppoly_implies_exp_in_ma H hP⟩

/-- **Barrier Bridge 3 — Razborov–Rudich Natural Proofs (`stage2c_natural_proofs_barrier_bridge`):**
Connects the clocked `Tell '18` / `IKW` natural-proofs bypass (`clocked_tell18_bypasses_rr97_via_ikw`)
and sublinear-time `PolyWireTC0Class` anti-collapse directly to `razborov_rudich_natural_proofs_barrier`,
anti-largeness (`firstHardTable_useful_yet_anti_large`), and non-extensional tableau compilation
(`compileTableauWord_non_extensional`), with zero Peano consistency assumption. -/
theorem stage2c_natural_proofs_barrier_bridge :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∀ {encTC0 : Nat → TC0Circuit → Word}
      {A_prf k_prf : Nat} {invDenom : Nat → Nat} (_F : TC0Depth3PRF A_prf k_prf invDenom)
      {sys : WilliamsComplexitySystem}
      {d A c wExp d' A' wExp' : Nat} {B N r T_comp T_Q S D_bound T_fast : Nat → Nat}
      (_L : ClockedTell18PolyWireToSuperlinearLift encTC0 d A c wExp d' A' wExp' B N r T_comp)
      (_Q : ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d' A' wExp')
        TC0Circuit.eval B T_Q)
      (_W : ClockedTell18QuantifiedToWilliamsBridge encTC0 sys d A c wExp
        (fun m => T_comp m + 1 + T_Q (N m)) S D_bound T_fast),
      (∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
            UsefulAgainstDepth3TC0 P A_prf k_prf) ∧
        ∀ d_t : Nat, 3 ≤ d_t →
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
              UsefulAgainstTC0 P d_t A_prf k_prf)) ∧
      (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S))) ∧
    (∀ {d A c wExp : Nat} {T : Nat → Nat} (m : Nat), T m + 2 ≤ A * (m + 2) ^ c →
      IsEmpty (ClockedGapCAPPSolver encTC0Circuit (PolyWireTC0Class d A c wExp)
        TC0Circuit.eval T)) :=
  ⟨razborov_rudich_natural_proofs_barrier,
   fun S hS => ⟨(firstHardTable_useful_yet_anti_large S hS).1,
     (firstHardTable_useful_yet_anti_large S hS).2.1⟩,
   (fun ⟨p₁, p₂, hev, _, hne⟩ => ⟨p₁, p₂, hev, hne⟩) compileTableauWord_non_extensional,
   clocked_tell18_bypasses_rr97_via_ikw,
   fun m hSub => clocked_polyWireTC0_gapCAPP_sublinear_empty m hSub⟩

/-- **Barrier Bridge 4 — Pich–Krajíček Bounded Arithmetic (`stage2c_bounded_arithmetic_barrier_bridge`):**
Connects the clocked `TC⁰` quantified-derandomization and `Gap-CAPP` repairs to the repository's
bounded-arithmetic witnessing hierarchy (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`, unconditional `V⁰` witnessed
lower-bound impossibility, and `VTC⁰`/`VNC¹` witnessed lower-bound collapses to `InTC0`/`InNC1`),
with zero Peano consistency assumption. -/
theorem stage2c_bounded_arithmetic_barrier_bridge :
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
      ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
        (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
        (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
        (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
        (∀ n, n + (B n).gates.length ≤
          lenTerm.evalLen (fun _ => 0)
            (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
        InTC0 L) ∧
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
      ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
        (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
        (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
        (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
        (∀ n, n + (B n).gates.length ≤
          lenTerm.evalLen (fun _ => 0)
            (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
        InNC1 L) ∧
    (∀ {d c wExp : Nat} {B T : Nat → Nat} (n : Nat), 1 ≤ n →
      T n + 2 ≤ c * (n + 2) * natCeilRoot (tell18WireExpDenom d) (n + 2) →
      IsEmpty (ClockedQuantifiedDerand encTC0Circuit
        (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval B T)) :=
  ⟨⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.2.2.1,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.2.2.2,
   fun n hn hSub => clocked_tell18SuperlinearTC0_quantifiedDerand_sublinear_empty n hn hSub⟩

/-! ## Section 5: Peano-Free Core Synthesis & Strictly Peano-Isolated Grand Capstone -/

/-- **Peano-Free Core Synthesis (`stage2c_clocked_soundness_peano_free_synthesis`):**
Unites the three families' unclocked collapse refutations, constructive inhabitedness and
unconditional anti-collapse, re-anchored clocked theorems, all four Peano-free barrier bridges,
and the choice-free Shannon non-uniform lower bound `diagonalHardLang ∉ P/poly` from
`GrandBarrierSynthesis`, with **zero** Peano consistency assumption. -/
theorem stage2c_clocked_soundness_peano_free_synthesis :
    (InCircuitMA diagNotClockedMA ∧ ¬ ClockedInCircuitMA diagNotClockedMA) ∧
    (InPPFamily diagNotClockedPP ∧ InPAdaptiveLogPPFamily diagNotClockedPP ∧
      ¬ ClockedInPPFamily diagNotClockedPP ∧ ¬ ClockedInPAdaptiveLogPPFamily diagNotClockedPP) ∧
    (Nonempty (ClockedQuantifiedDerand encDepth1Clause InDepth1Clause Depth1Clause.eval
        (fun n => 2 ^ (n - 1) - 1) (fun _ => 1)) ∧
      Nonempty (ClockedGapCAPPSolver encDepth1Clause InDepth1EmptyOrUnsatClause
        Depth1Clause.eval (fun _ => 1)) ∧
      (∀ {d A c wExp : Nat} {T : Nat → Nat} (m : Nat), T m + 2 ≤ A * (m + 2) ^ c →
        IsEmpty (ClockedGapCAPPSolver encTC0Circuit (PolyWireTC0Class d A c wExp)
          TC0Circuit.eval T))) ∧
    (∀ L : LangFamily, ClockedInPTT_PPFamily L ↔ ClockedInPPFamily L) ∧
    (∀ {EXP : (Word → Bool) → Prop},
      ClockedHasExpCompleteChecker EXP → ClassInPPolyAE EXP →
      ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∧
    (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨bfnw_clockedCircuitMA_anticollapse,
   ⟨fr96_diagNotClockedPP_separates_all_12_classes.1.1,
    fr96_diagNotClockedPP_separates_all_12_classes.1.2.2.2.2.2.2.2.2.2.2.2,
    fr96_diagNotClockedPP_separates_all_12_classes.2.1,
    fr96_diagNotClockedPP_separates_all_12_classes.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨⟨clocked_gw14_depth1_ac0_quantified_derand⟩,
    ⟨clocked_depth1_emptyOrUnsat_gapCAPP⟩,
    fun m hSub => clocked_polyWireTC0_gapCAPP_sublinear_empty m hSub⟩,
   clocked_fr96_p_pp_tt_eq_pp_family,
   fun H hP => clocked_exp_in_ppoly_implies_exp_in_ma H hP,
   three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Peano-Isolated Grand Capstone (`stage2c_clocked_soundness_grand_capstone`):**
Unites the complete Peano-free clocked soundness repair synthesis
(`stage2c_clocked_soundness_peano_free_synthesis`) with `GrandBarrierSynthesis`'s seven-way
`¬InP satWord` equivalence and Peano-consistency barrier synthesis
(`four_barrier_and_escape_route_synthesis`).

`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to this single
capstone theorem. Unrelativized `P vs NP`, unconditional `NEXP ⊄ TC⁰`, and unconditional
`promise-BPP = promise-P` remain open. -/
theorem stage2c_clocked_soundness_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((InCircuitMA diagNotClockedMA ∧ ¬ ClockedInCircuitMA diagNotClockedMA) ∧
     (InPPFamily diagNotClockedPP ∧ InPAdaptiveLogPPFamily diagNotClockedPP ∧
       ¬ ClockedInPPFamily diagNotClockedPP ∧ ¬ ClockedInPAdaptiveLogPPFamily diagNotClockedPP) ∧
     (Nonempty (ClockedQuantifiedDerand encDepth1Clause InDepth1Clause Depth1Clause.eval
         (fun n => 2 ^ (n - 1) - 1) (fun _ => 1)) ∧
       Nonempty (ClockedGapCAPPSolver encDepth1Clause InDepth1EmptyOrUnsatClause
         Depth1Clause.eval (fun _ => 1)) ∧
       (∀ {d A c wExp : Nat} {T : Nat → Nat} (m : Nat), T m + 2 ≤ A * (m + 2) ^ c →
         IsEmpty (ClockedGapCAPPSolver encTC0Circuit (PolyWireTC0Class d A c wExp)
           TC0Circuit.eval T))) ∧
     (∀ L : LangFamily, ClockedInPTT_PPFamily L ↔ ClockedInPPFamily L) ∧
     (∀ {EXP : (Word → Bool) → Prop},
       ClockedHasExpCompleteChecker EXP → ClassInPPolyAE EXP →
       ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∧
     (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
       ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) :=
  ⟨stage2c_clocked_soundness_peano_free_synthesis,
   ⟨seven_way_not_inP_satWord_equivalence.1,
    ⟨four_barrier_and_escape_route_synthesis.1.1.1,
     four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩⟩

end PNP.ClockedClassSoundnessStage2cAtlas
