/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BurgisserIkenmeyerFundInvCore
import PNP.BurgisserIkenmeyerHookWitnesses
import PNP.IkenmeyerPanovaRectKroneckerCore
import PNP.BIP19NoOccurrenceObstructionsTheorem
import PNP.SpechtSymmetryAdaptedSoSCore
import PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GCT No-Occurrence-Obstructions Barrier & `VP` vs. `VNP` Unified Barrier Atlas

This atlas synthesizes the three-paper geometric complexity theory (`GCT`) barrier chain alongside
the repository's algebraic, representation-theoretic, and Boolean complexity barriers, with zero
direct `import Mathlib.*` dependencies:

- **P. Bürgisser & C. Ikenmeyer** (*STOC* 2013, `doi:10.1145/2488608.2488627`): fundamental
  invariants `f_H`, the `3n - 2` chromatic-index barrier, the formalized odd-`m` Claim 6.9 /
  `m ≡ 3 (mod 4)` mode-`(2 ↔ 3)` parity erratum (`PNP.BurgisserIkenmeyerFundInvCore`), positive
  computable hook-design witnesses `f_{H_1}(B·M_2) = 4` and `f_{H_2}(B·M_3) = 56`
  (`PNP.BurgisserIkenmeyerHookWitnesses`), and the unconditional `(3m² - 1)/2 ≤ 2m² - m ≤ R̲(M_m)`
  odd-`m` Koszul bridge.
- **C. Ikenmeyer & G. Panova** (*Adv. Math.* **319**:40–66, 2017,
  `doi:10.1016/j.aim.2017.08.024`): strict `n > 3 m⁴` rectangular-Kronecker positivity, isolated
  `BB04SquarePositivity`, exact column-rectangle decomposition, and unconditional `pBox` strict
  unimodality (`PNP.IkenmeyerPanovaRectKroneckerCore`).
- **P. Bürgisser, C. Ikenmeyer, & G. Panova** (*J. Amer. Math. Soc.* **32**(1):163–193, 2019
  [online 2018], `doi:10.1090/jams/908`): non-strict `n ≥ m^{25}` no-occurrence-obstructions
  theorem refuting Mulmuley–Sohoni Conjecture 1.3 for every exponent `c ≥ 25`, together with the
  positive multiplicity-obstruction escape (`PNP.BIP19NoOccurrenceObstructionsTheorem`).

## Bridges & Deductions

- Connects the GCT occurrence-obstruction wall directly to `PNP.GIMOWWMulmuleyNNLAndNullConeBarrier`
  (Garg–Ikenmeyer–Makam–Oliveira–Walter–Wigderson `ST_n^3`/`SL_{2kn}` invariant-generator barriers
  and Mulmuley `NNL` exponential degree bounds), `PNP.SpechtSymmetryAdaptedSoSCore` (`RSST '18`
  Specht stabilization), `PNP.AlgebrizationBarrier` (Baker–Gill–Solovay / Aaronson–Wigderson),
  `PNP.NaturalProofsBarrier` (Razborov–Rudich), `PNP.PichVTC0AndVNC1Unprovability` (`V⁰`/`VTC⁰`/`VNC¹`),
  and one isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
  capstone bridging `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
- Credits and deducts external formalizations (`formal-papers` Kronecker/plethysm suite,
  `complexitylib` `GeometricBorderRank.lean`, `thomasahle/matrix-multiplication` `Aargau`,
  `atlas-lean` `KroneckerCoefficient.lean`, `cslib-frontier`, and `grwtsk/math`).
-/

namespace PNP.GCTOccurrenceBarrierAndVPVNPAtlas

open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.IdealProofSystem
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.BurgisserIkenmeyerFundInvCore
open PNP.BurgisserIkenmeyerHookWitnesses
open PNP.IkenmeyerPanovaRectKroneckerCore
open PNP.BIP19NoOccurrenceObstructionsTheorem
open PNP.SpechtSymmetryAdaptedSoSCore
open PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Three-Paper GCT Barrier Chain (`BI '13` + `IP '17` + `BIP '19`) -/

/-- **Three-Paper GCT Barrier Core (`gct_three_paper_barrier_core`):**
Packages the central quantitative theorems across `BI '13`, `IP '17`, and `BIP '19`:
1. `BI '13`: positive hook witnesses `f_{H_1}(B·M_2) = 4` (`R̲(M_2) ≥ 4`) and `f_{H_2}(B·M_3) = 56`
   (`R̲(M_3) ≥ 7`), the `m ≡ 3 (mod 4)` parity vanishing (`f_{H_4}(B·M_3) = 0`), and the unconditional
   odd-`m` bridge `(3m² - 1)/2 ≤ 2m² - m ≤ R̲(M_m)`.
2. `IP '17`: strict `n > 3 m⁴` rectangular-Kronecker positivity in the block-aligned and two-row
   regimes, plus kernel-checked `BB04` instances `k = 1, 2, 3`.
3. `BIP '19`: non-strict `n ≥ m^{25}` no-occurrence-obstructions theorem refuting Conjecture 1.3 for
   every `c ≥ 25`, alongside the unconditional multiplicity-obstruction escape (`Prop 1.5`). -/
theorem gct_three_paper_barrier_core (hK : RectKroneckerContext) (hB : BIP19OrbitClosureContext) :
    -- (1) BI '13 positive witnesses, parity vanishing, and odd-m Koszul bridge
    (runHookList 1 2 B_H1_0 B_H1_1 B_H1_2 = 4 ∧
     runHookList 2 3 B_H2_0 B_H2_1 B_H2_2 = 56 ∧
     (∀ (K : Type*) [Field K] [CharZero K] (B₁ B₂ B₃ : Matrix (Fin 9) (Fin 9) K),
       let H := hookDesign 4
       let hS : SliceCardLe H 9 := by simpa using hookDesign_sliceCardLe 4
       MvPolynomial.eval (tensorToPoint (mapModes B₁ B₂ B₃ (matMulTensor K 3 3 3)))
         (obstructionPoly K H hS) = 0) ∧
     (∀ (K : Type*) [Field K] {m : Nat}, Odd m → 3 ≤ m →
       let κ := hookKappa m
       (3 * m ^ 2 - 1) / 2 = 3 * κ + 1 ∧
       3 * κ + 1 = chromaticIndex (hookDesign κ) ∧
       chromaticIndex (hookDesign κ) ≤ 2 * m ^ 2 - m ∧
       2 * m ^ 2 - m ≤ curveBorderRank (matMulTensor K m m m))) ∧
    -- (2) IP '17 BB04 instances, strict n > 3 m⁴ threshold, and rectangular non-obstruction
    ((∀ k : Nat, 1 ≤ k → k ≤ 3 → 0 < kron (rect k k) (rect k k) (rect k k)) ∧
     (∀ m : Nat, ¬ IP17PaddingRegime m (3 * m ^ 4) ∧ IP17PaddingRegime m (3 * m ^ 4 + 1)) ∧
     (∀ m n d la, 1 ≤ m → IP17PaddingRegime m n → m ^ 2 ≤ d → IsBlockAlignedTail la →
       ¬ RectKroneckerOccurrenceObstruction m n d la)) ∧
    -- (3) BIP '19 non-strict n ≥ m^{25} barrier, Conj. 1.3 refutation, and multiplicity escape
    ((∀ m : Nat, 1 ≤ m → BIP19PaddingRegime m (m ^ 25) ∧ ¬ BIP19PaddingRegime m (m ^ 25 - 1)) ∧
     (∀ c m d : Nat, 25 ≤ c → 1 ≤ m → 1 ≤ d → ∀ la : List Nat,
       ¬ IsOccurrenceObstruction (hB.detMult (m ^ c)) (hB.permMult m (m ^ c)) d la) ∧
     ((∀ d la, ¬ IsOccurrenceObstruction multEscapeDet multEscapePerm d la) ∧
       IsMultiplicityObstruction multEscapeDet multEscapePerm 1 [4, 2, 2])) := by
  refine ⟨⟨runHookList_H1_eq_four, runHookList_H2_eq_56,
      fun K _ _ B₁ B₂ B₃ => eval_obstructionPoly_H4_matMul3_eq_zero K B₁ B₂ B₃,
      fun K _ m hm hm3 =>
        let h := odd_matmul_border_rank_lb_bridge K hm hm3
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩,
    ⟨bb04_instances_le_three, ip17_padding_strict, (ip17_no_rect_kronecker_obstruction hK).1⟩,
    ⟨fun _ hm => bip19_padding_nonstrict hm,
     fun _ m d hc hm hd la => bip19_refutes_occurrence_obstruction_conjecture hB hc m d hm hd la,
     ⟨multObstruction_without_occObstruction_witness.1,
      multObstruction_without_occObstruction_witness.2.2.2⟩⟩⟩

/-! ## Section 2: Algebraic GCT Barriers (`BIP '19` + `GIMOWW '20` + `NNL` + `RSST '18`) -/

/-- **Unified Algebraic GCT & Representation-Theoretic Barrier Synthesis
(`algebraic_gct_nullcone_and_specht_synthesis`):**
Combines all four representation-theoretic pillars in `PNP`:
1. `BIP '19` + `IP '17`: no occurrence obstructions for `det_n` vs. padded `per_m` (`n ≥ m^{25}`).
2. `GIMOWW '20`: refutation of succinct invariant-ring generators for `ST_n^3` (via `3DM`) and
   `SL_{2kn}` (under `VP ≠ VNP`).
3. Mulmuley `NNL`: exponential degree barrier blocking polynomial-degree `HSOP`s for cubic forms
   and `3`-tensors.
4. `RSST '18`: Specht stabilization counts (`5`, `7`, `12`) and small-`n` collision threshold
   (`n < 2 d`), cross-checked via `snChar [3, 3, 3] (1⁹) = spechtDimRaw 9 [3, 3, 3] = 42`. -/
theorem algebraic_gct_nullcone_and_specht_synthesis (R : Type) [CommRing R]
    (hK : RectKroneckerContext) (hB : BIP19OrbitClosureContext) :
    -- (1) BIP '19 + IP '17 combined padding barrier
    (∀ m n : Nat, 2 ≤ m → BIP19PaddingRegime m n →
      IP17PaddingRegime m n ∧
      (∀ d la, 1 ≤ d → ¬ IsOccurrenceObstruction (hB.detMult n) (hB.permMult m n) d la)) ∧
    -- (2) GIMOWW '20 ST_n^3 and SL_{2kn} succinct-generator obstructions
    ((∀ dec : (n : Nat) → Hypergraph3 n → Bool,
      DecidesST3NullCone dec → ∀ (n : Nat) (H : Hypergraph3 n), dec n H = true ↔ HasPerfect3DM H) ∧
     (InVNP R (gimowwPfaffianKFamily R) ∧
      (¬ InVP R (permanentFamily R) → ¬ HasSuccinctSLInvariantGenerators R))) ∧
    -- (3) Mulmuley NNL exponential tensor HSOP degree barrier
    (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N,
      c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
      c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n) ∧
    -- (4) Specht / RSST '18 stabilization and dimension agreement
    (snChar [3, 3, 3] (List.replicate 9 1) = 42 ∧ spechtDimRaw 9 [3, 3, 3] = 42 ∧
     ((partitionsOf 8).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 12) := by
  refine ⟨fun m n hm hn =>
      let h := bip19_and_ip17_unified_padding_hierarchy hK hB hm hn
      ⟨h.1, h.2.2⟩,
    gimoww_both_counterexamples_guardrail R,
    fun c k =>
      let h := mulmuley_nnl_no_poly_degree_hsop_for_tensors.{0, 0} c k
      ⟨h.choose, fun n hn => ⟨(h.choose_spec n hn).1, (h.choose_spec n hn).2.1⟩⟩,
    ⟨snChar_333_identity_eq_spechtDimRaw.1, snChar_333_identity_eq_spechtDimRaw.2,
     rsst_deg2_stabilization_counts_witness.2.2.1⟩⟩

/-! ## Section 3: Algebraic GCT vs. Boolean Complexity Barriers (Choice/Peano-Free Layer) -/

/-- **GCT vs. Classical Boolean Barriers (`gct_and_boolean_barriers_atlas`):**
Bridges the algebraic GCT occurrence-obstruction wall (`BI '13` + `IP '17` + `BIP '19` + `GIMOWW`)
directly alongside the repository's Peano-free Boolean complexity barriers:
1. Baker–Gill–Solovay relativization & Aaronson–Wigderson algebrization (`AlgebrizationBarrier`).
2. Razborov–Rudich natural proofs barrier & anti-large evasion (`NaturalProofsBarrier`).
3. Pich `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic unprovability contrast (`PichVTC0AndVNC1Unprovability`). -/
theorem gct_and_boolean_barriers_atlas (hK : RectKroneckerContext) (hB : BIP19OrbitClosureContext) :
    -- (1) GCT occurrence-obstruction barrier & multiplicity escape
    ((∀ c m d : Nat, 25 ≤ c → 1 ≤ m → 1 ≤ d → ∀ la : List Nat,
        ¬ IsOccurrenceObstruction (hB.detMult (m ^ c)) (hB.permMult m (m ^ c)) d la) ∧
     (∀ m n d la, 1 ≤ m → IP17PaddingRegime m n → m ^ 2 ≤ d → IsBlockAlignedTail la →
        ¬ RectKroneckerOccurrenceObstruction m n d la) ∧
     IsMultiplicityObstruction multEscapeDet multEscapePerm 1 [4, 2, 2]) ∧
    -- (2) Relativization + Algebrization collapse & separation
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
        PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
     (PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
        (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
    -- (3) Razborov–Rudich natural proofs barrier
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (4) Bounded arithmetic V⁰ / VTC⁰ / VNC¹ witnessing hierarchy separation
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨⟨fun _ m d hc hm hd la => bip19_refutes_occurrence_obstruction_conjecture hB hc m d hm hd la,
    (ip17_no_rect_kronecker_obstruction hK).1,
    multObstruction_without_occObstruction_witness.2.2.2⟩,
   ⟨algebrization_prevents_p_eq_np_and_p_neq_np.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-! ## Section 4: Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Isolated `Peano`-Consistency Grand Barrier Capstone (`gct_and_grand_barrier_synthesis_capstone`):**
The SOLE theorem in this five-module formalization carrying the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption, uniting the
GCT occurrence-obstruction wall (`BI '13` + `IP '17` + `BIP '19` + `GIMOWW`) with the repository's
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` capstone. -/
theorem gct_and_grand_barrier_synthesis_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (hK : RectKroneckerContext) (hB : BIP19OrbitClosureContext) :
    -- (1) GCT occurrence-obstruction barrier (n ≥ m^{25}) + BI '13 witnesses + IP '17 (n > 3m⁴)
    (runHookList 1 2 B_H1_0 B_H1_1 B_H1_2 = 4 ∧
     runHookList 2 3 B_H2_0 B_H2_1 B_H2_2 = 56 ∧
     (∀ m n : Nat, 2 ≤ m → BIP19PaddingRegime m n →
       IP17PaddingRegime m n ∧
       (∀ d la, 1 ≤ d → ¬ IsOccurrenceObstruction (hB.detMult n) (hB.permMult m n) d la))) ∧
    -- (2) GrandBarrierSynthesis non-extensional Peano-independence + Razborov–Rudich + Williams frontier
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
       PRFSecure F invDenom → ∀ P : TruthTableProperty,
         ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
       PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨runHookList_H1_eq_four, runHookList_H2_eq_56, fun m n hm hn =>
      let h := bip19_and_ip17_unified_padding_hierarchy hK hB hm hn
      ⟨h.1, h.2.2⟩⟩,
    ⟨hG.1.1.2.2.2.2.2.2, hG.2.1.1, hG.2.2.2.1⟩⟩

end PNP.GCTOccurrenceBarrierAndVPVNPAtlas
