/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SokolovSplitExpanderAndMN15Core
import PNP.GrigorievTseitinFourierCosetCore
import PNP.GrigorievPositivstellensatzAndCharSep
import PNP.SumOfSquaresCoreAndDuality
import PNP.BerkholzPCSoSSASeparationCore
import PNP.FLMNVPCRVsPCSeparation
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Fourier `{±1}` `SOS` vs. `PCR` Separation & Mikša–Nordström `FPHP` Synthesis Atlas

Unifies the four core proof modules of the `{±1}` semi-algebraic / algebraic separation
architecture with the surrounding proof-complexity and complexity-barrier library (with zero
direct `Mathlib` imports):

1. **Core Proof Modules Bridged:**
   - `PNP.FourierBasisQuadRepProofCore`: multilinear `{±1}` algebra `FourierMLPoly`,
     `FourierSoSProof`, `FourierPCRMLProof`, uncancelled quadratic representations (`qSize`, `qDeg`),
     quadratic-degree halving (`sos_qDeg_le_implies_redDeg_le_two_mul`,
     `pcr_qDeg_le_implies_deg_le_two_mul`), Berkholz `PCR^F_{±1} → SOS_{±1}`, and forward
     `{0, 1} → {±1}` switching.
   - `PNP.SokolovGadgetSymmetrySoSLB`: compliant symmetric gadgets (`maj3`), swap-symmetrization
     (`symmetrize_step_fatDrop`), Sokolov Theorems 4.1–4.2 and Corollary 4.3, and unconditional
     `exp(Ω(n))` `SOS_{±1}` / `PCR^F_{±1}` lower bounds for `Tseitin ∘ MAJ_3` over every ordered
     field (`tseitin_maj3_sos_pcr_f2_contrast`).
   - `PNP.FourierBasisReverseSwitchCore`: reverse `{±1} → {0, 1}` basis switching for both `PCR`
     (`fourierPCRML_to_pc_switch`, `fourierPCRML_equiv_pc_deg_and_size`) and `SoS`
     (`fourier_to_bool_sos_switch`, `fourier_to_bool_sos_cnf_switch`, `fourierSoS_equiv_realSoS`).
   - `PNP.SokolovSplitExpanderAndMN15Core`: Mikša–Nordström *CCC* '15 sparse graph `FPHP`
     `DegLex` ideal reduction and explicit `(n / 1000, 12, 4)`-boundary expander (`mn15_thm_4_10`),
     Sokolov `Split_x` (`xorSplitML`, `sokolov_sos_xorSplit_lift`), explicit `[GHP02]`
     `O(1)`-degree `O(n)`-size `SOS_{±1}` upper bounds (`ghp_graphFPHP_realSoS_ub`,
     `ghp_graphFPHP_fourierSoS_ub`, `ghp_xorSubst_graphFPHP_fourierSoS_ub`), and
     `sokolov_thm_5_10` / `sokolov_cor_5_11` / `sokolov_thm_6_3` / `sokolov_thm_6_6`.
2. **Existing Library Bridges:**
   - `PNP.GrigorievTseitinFourierCosetCore` & `PNP.GrigorievPositivstellensatzAndCharSep`:
     Grigoriev coset functional well-definedness and `NS_{𝔽₂}` vs. `SoS`/`PC_{char ≠ 2}` contrast.
   - `PNP.SumOfSquaresCoreAndDuality` & `PNP.BerkholzPCSoSSASeparationCore`:
     `SA ≤ SoS` embedding, pseudo-expectation soundness/duality, and `PC_ℝ` vs. `SA`
     incomparability.
   - `PNP.FLMNVPCRVsPCSeparation`: `XOR_2` degree-to-size lifting (`mgtCNF_xorSubst_pcr_exp_size_lb`).
   - `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`:
     unconditional (`Peano`-free) three-barrier and bounded-arithmetic witnessing landscape.
   - `PNP.GrandBarrierSynthesis`: isolated single `[FFL.Entailment.Consistent Peano]` capstone
     (`fourier_sos_pcr_grand_barrier_capstone`).

## Prior Art & Attribution

- Dmitry Sokolov (*STOC* '20, `doi:10.1145/3357713.3384288`): `(Semi)Algebraic Proofs over {±1}
  Variables`.
- Matej Mikša and Jakob Nordström (*CCC* '15, `doi:10.4230/LIPIcs.CCC.2015.467`): `A Generalized
  Method for Proving Polynomial Calculus Degree Lower Bounds`.
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (*Moscow Math. J.* '02): `Complexity
  of Semialgebraic Proofs`.
- Prior formalizations credited and deducted: `formal-papers` (`SumOfSquares/{SizeDegree,
  FourierSOS}.lean`), `complexitylib` (`SumOfSquares/Pigeonhole.lean`, `FunctionalPigeonhole/*`,
  `Tseitin*`, `SigmaPiSigma.lean`, `ShiftJacobian.lean`), and the existing `PNP` proof-complexity
  modules imported above.
-/

set_option autoImplicit false

namespace PNP.FourierSoSPCRSeparationAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize (TseitinGraph totalCharge tseitinCNF)
open PNP.BussFregePHP (cnfSize)
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.PCXORSubstitutionCore
open PNP.ExpanderCosetROperatorCore (zmodWt)
open PNP.GraphOrderingPrincipleCore (mgtCNF explicitMGTGraph)
open PNP.OrderingPrincipleSeparation (gtCNF)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.GrigorievLinearNSAndPCLowerBound (explicitTseitinGraph)
open PNP.GrigorievTseitinFourierCosetCore
open PNP.GrigorievPositivstellensatzAndCharSep
open PNP.SumOfSquaresCoreAndDuality
open PNP.BerkholzPCSoSSASeparationCore
open PNP.FLMNVPCRVsPCSeparation
open PNP.FourierBasisQuadRepProofCore
open PNP.FourierBasisQuadRepProofCore.FourierMLPoly
open PNP.SokolovGadgetSymmetrySoSLB
open PNP.FourierBasisReverseSwitchCore
open PNP.SokolovSplitExpanderAndMN15Core

/-! ## Section 1: `{±1} ↔ {0, 1}` Basis Equivalence, Quadratic Representations, & Duality Bridge -/

section BasisAndDualityBridges

/-- **Unified `{±1} ↔ {0, 1}` Basis Equivalence & Quadratic-Representation Bridge
(`fourier_basis_equivalence_bridge`):**
Packages:
1. Bidirectional `{±1} ↔ {0, 1}` `SoS` basis switching (`fourierSoS_equiv_realSoS`) plus exact
   degree preservation on duplicate-free clauses (`fourier_to_bool_sos_cnf_switch_nodup`);
2. Bidirectional `{±1} ↔ {0, 1}` `PCR` basis switching over every field `(2 : F) ≠ 0`
   (`fourierPCRML_equiv_pc_deg_and_size`);
3. Berkholz's `PCR^F_{±1} → SOS_{±1}` simulation over every ordered field
   (`berkholz_fourier_pcr_to_sos`);
4. Quadratic-representation degree halving for both `SOS_{±1}` and `PCR^F_{±1}`
   (`sos_qDeg_le_implies_redDeg_le_two_mul`, `pcr_qDeg_le_implies_deg_le_two_mul`). -/
theorem fourier_basis_equivalence_bridge :
    (∀ {n : Nat} (cnf : CNF n),
      (∀ π : RealSoSRefutation (cnf.map (clausePoly ℝ)),
        ∃ π' : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
          π'.deg ≤ π.deg ∧ π'.redDeg ≤ π.deg ∧ π'.size ≤ realSoSSize π * 2 ^ π.deg) ∧
      (∀ π : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
        ∃ π' : RealSoSRefutation (cnf.map (clausePoly ℝ)),
          π'.deg ≤ π.deg + cnfMaxLen cnf ∧
          realSoSSize π' ≤
            (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) + 1) ∧
      ((∀ c ∈ cnf, (c.map Lit.var).Nodup) →
        ∀ π : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
          ∃ π' : RealSoSRefutation (cnf.map (clausePoly ℝ)), π'.deg ≤ π.deg)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {n : Nat} (cnf : CNF n),
      (∀ π : PCRProof F cnf, ∃ π' : FourierPCRMLProof F (cnf.map (mlClause F)),
        π'.deg ≤ π.deg ∧ π'.size ≤ 3 * π.size * 2 ^ π.deg) ∧
      (∀ π : FourierPCRMLProof F (cnf.map (mlClause F)),
        ∃ π' : PCProof F (cnf.map (clausePoly F)),
          π'.deg ≤ max π.deg (cnfMaxLen cnf) + 1 ∧
          π'.size ≤ (n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
            2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1)) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
        {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms),
      ∃ π' : FourierSoSProof F axioms [],
        π'.deg ≤ 2 * π.deg ∧ π'.redDeg ≤ 2 * π.deg ∧ π'.size ≤ 2 * π.size ^ 2 + 1) ∧
    ((∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
        {eqs ineqs : List (FourierMLPoly F n)} (π : FourierSoSProof F eqs ineqs) {d : Nat},
      π.qDeg ≤ d → ∃ π' : FourierSoSProof F eqs ineqs, π'.redDeg ≤ 2 * d) ∧
     (∀ (F : Type) [Field F] {n : Nat} {axioms : List (FourierMLPoly F n)} {d₀ d : Nat},
      (∀ f ∈ axioms, f.deg ≤ d₀) → ∀ π : FourierPCRMLProof F axioms, π.qDeg ≤ d →
        ∃ π' : FourierPCRMLProof F axioms,
          π'.deg ≤ max (2 * d) (min (2 * d₀) (d + d₀)) ∧ (d₀ ≤ d → π'.deg ≤ 2 * d))) := by
  refine ⟨fun cnf => ?_, fun F _ h2 _ cnf => fourierPCRML_equiv_pc_deg_and_size h2 cnf,
    fun F _ _ _ _ _ π => berkholz_fourier_pcr_to_sos π,
    ⟨fun F _ _ _ _ _ _ π _ hq => ?_, fun F _ _ _ _ _ hax π hq =>
      pcr_qDeg_le_implies_deg_le_two_mul hax π hq⟩⟩
  · obtain ⟨hfwd, hrev⟩ := fourierSoS_equiv_realSoS cnf
    refine ⟨hfwd, hrev, fun hnd π => ?_⟩
    obtain ⟨π', hd, _⟩ := fourier_to_bool_sos_cnf_switch_nodup hnd π
    exact ⟨π', hd⟩
  · obtain ⟨π', hred, _⟩ := sos_qDeg_le_implies_redDeg_le_two_mul π hq
    exact ⟨π', hred⟩

/-- **SoS Duality, Sherali–Adams, Grigoriev Coset, & Characteristic-Separation Bridge
(`fourier_sos_pcr_duality_and_sa_bridge`):**
Connects the `{±1}` proof-complexity hierarchy with `SumOfSquaresCoreAndDuality` (`sa_embeds_into_sos`,
`sos_sound_via_pseudoExpectation`), `BerkholzPCSoSSASeparationCore` (`pc_real_vs_sa_incomparability`),
`GrigorievTseitinFourierCosetCore` (`grigorievFunctional_well_defined`), and
`GrigorievPositivstellensatzAndCharSep` (`ns_f2_not_simulated_by_sos_or_charNe2_pc`). -/
theorem fourier_sos_pcr_duality_and_sa_bridge :
    (∀ {n : Nat} {cnf : CNF n} (π : PNP.SheraliAdamsCore.SAProof cnf),
      (saToSoS π).degree ≤ 2 * π.degree ∧ (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount) ∧
    (∀ {n D : Nat} {cnf : CNF n}, SoSPseudoExpectation D cnf → ∀ π : SoSProof cnf,
      π.degree ≤ D → False) ∧
    (∀ {G : TseitinGraph} {χ : Fin G.numV → Bool} {E d : Nat}, GrigorievHyp G E d →
      (∀ U : Finset (Fin G.numV), zmodWt (cutVec G U) < E →
        U.card ≤ G.numV / 3 ∨ 2 * G.numV / 3 < U.card) ∧
      (∀ U W : Finset (Fin G.numV), U.card ≤ G.numV / 3 → W.card ≤ G.numV / 3 →
        cutVec G U = cutVec G W → U = W ∧ chargePar G χ U = chargePar G χ W)) ∧
    (∀ (n : Nat), 4200 ≤ n →
      ∀ (χ : Fin (explicitTseitinGraph n).numV → Bool),
        totalCharge (explicitTseitinGraph n) χ = true →
        (∃ π : AlgNSRefutation (ZMod 2)
          ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly (ZMod 2))), π.deg ≤ 22) ∧
        (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
          ∀ π : PCProof F ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly F)),
            n / 200 < π.deg) ∧
        (∀ π : PsatzRefutation ℚ (boolBools ℚ (explicitTseitinGraph n).numE)
          ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly ℚ)), n / 200 < π.deg)) ∧
    (∀ n : Nat, 1 ≤ n →
      (∃ σ : PNP.SheraliAdamsCore.SAProof (gtCNF n),
        σ.denom = 1 ∧ σ.termCount ≤ (4 * (n * n) + 3) * (3 * n ^ 3 + n)) ∧
      (∀ π : PCProof ℝ ((gtCNF n).map (clausePoly ℝ)),
        2 ^ (n - 1) + 1 ≤ π.size)) := by
  refine ⟨fun π => ⟨(sa_embeds_into_sos π).1, (sa_embeds_into_sos π).2.2.2.1⟩,
    fun E π hdeg => sos_sound_via_pseudoExpectation E π hdeg,
    fun {_} {χ} {_} {_} hyp =>
      ⟨(grigorievFunctional_well_defined (χ := χ) hyp).1,
        (grigorievFunctional_well_defined (χ := χ) hyp).2.1⟩,
    fun n hn χ hodd => ?_, pc_real_vs_sa_incomparability.1⟩
  obtain ⟨h1, h2, h3⟩ := ns_f2_not_simulated_by_sos_or_charNe2_pc n hn χ hodd
  exact ⟨h1, fun F _ h2F => (h2 F h2F).2, h3⟩

end BasisAndDualityBridges

/-! ## Section 2: Two-Way `SOS_{±1}` vs. `PCR` Separation & FLMNV `XOR_2` Lifting Atlas -/

section TwoWaySeparationAtlas

/-- **Two-Way `{±1}` `SOS` vs. `PCR` / `NS_{𝔽₂}` Separation Atlas
(`fourier_sos_vs_pcr_two_way_separation_atlas`):**
Assembles all three separation axes in one Peano-free theorem:
1. **`SOS_{±1}` exponentially separates from `PCR` & sublinear-deg `PCR^F_{±1}`
   (`sokolov_thm_6_6`, `sokolov_thm_6_3`, `mn15_thm_4_10`, `[GHP02]`):** On the explicit sparse
   boundary-expander `FPHP` family `F_n` and its `XOR_2` lift `F_n ∘ XOR_2` (`n ≥ 4000000`),
   `SOS_{±1}` refutes both in `O(1)` degree (`≤ 12` / `≤ 48`) and `O(n)` size, while `PCR` over
   **every** field requires `Ω(n)` degree and `2 ^ Ω(n)` size, and `PCR^F_{±1}` over every field
   with `2 ≠ 0` requires `Ω(n)` degree and `qDeg` plus the linear-exponent size-degree tradeoff.
2. **Unconditional `exp(Ω(n))` `SOS_{±1}` & `PCR^F_{±1}` lower bounds vs. `NS_{𝔽₂}`
   (`tseitin_maj3_sos_pcr_f2_contrast`, Sokolov Thm 4.2 / Cor 4.3):** On `Tseitin ∘ MAJ_3`
   (`n ≥ 20000`), `SOS_{±1}` and `PCR^F_{±1}` require `exp(Ω(n))` size over every ordered field,
   contrasted with degree-`≤ 22` `NS_{𝔽₂}` refutations on expander Tseitin.
3. **FLMNV `XOR_2` lifting contrast (`mgtCNF_xorSubst_pcr_exp_size_lb`):** Parallel linear-exponent
   `2 ^ (n / 3072)` `PCR` lower bounds on `MGT(G)[⊕_2]` over every field. -/
theorem fourier_sos_vs_pcr_two_way_separation_atlas :
    (∀ {n : Nat} (hn : 4000000 ≤ n),
      let hn' : 1000 ≤ n := by omega
      let G := explicitBoundaryGraph n hn'
      let F_n := graphFPHPCNF G
      let F_xor := xorSubstCNF F_n
      (F_n.Unsatisfiable ∧ F_xor.Unsatisfiable ∧ cnfMaxLen F_n ≤ 12 ∧ cnfMaxLen F_xor ≤ 24 ∧
        G.numEdges ≤ 12 * (n + 1)) ∧
      ((∃ π : FourierSoSProof ℝ (F_n.map (mlClause ℝ)) [], π.deg ≤ 12 ∧ π.size ≤ (n + 1) * 2 ^ 32) ∧
        (∃ π : FourierSoSProof ℝ (F_xor.map (mlClause ℝ)) [],
          π.deg ≤ 48 ∧ π.size ≤ (n + 1) * 2 ^ 44)) ∧
      (∀ (F : Type) [Field F],
        (∀ π : PCRProof F F_n,
          n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 80000 - 12) ^ 2 / (96 * (n + 1))) ≤ π.size) ∧
        (∀ π : PCRProof F F_xor,
          n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 160000 - 1) / 3) ≤ π.size)) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        (∀ π : FourierPCRMLProof F (F_n.map (mlClause F)),
          n / 80000 ≤ π.deg ∧ n / 160000 ≤ π.qDeg) ∧
        (∀ π : FourierPCRMLProof F (F_xor.map (mlClause F)),
          n / 80000 ≤ π.deg ∧ n / 160000 ≤ π.qDeg))) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ∃ c k : Nat, ∀ {n : Nat} (hn : 1600000 ≤ n),
        let hn' : 1000 ≤ n := by omega
        let G := explicitBoundaryGraph n hn'
        let F_xor := xorSubstCNF (graphFPHPCNF G)
        ∀ π : FourierPCRMLProof F (F_xor.map (mlClause F)),
          2 ^ ((n / 160000 - 1) / 3) ≤
            c * (((2 * G.numEdges + 1) ^ 2 * (π.deg + 28) * (π.size + 2) ^ 3 *
              2 ^ (2 * π.deg + 150) + 1) + cnfSize F_xor + 2 * G.numEdges + 2) ^ k) ∧
    (∀ (n : Nat), 20000 ≤ n →
      ∀ (χ : Fin (explicitTseitinGraph n).numV → Bool),
        totalCharge (explicitTseitinGraph n) χ = true →
        (∃ π : AlgNSRefutation (ZMod 2)
          ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly (ZMod 2))), π.deg ≤ 22) ∧
        (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
          (∀ π : FourierSoSProof F
              (((tseitinFourierSys F (explicitTseitinGraph n) χ).map
                (mvToFourierML F _)).map (liftPolyML (two_ne_zero (α := F)) maj3)) [],
            Real.exp ((n : ℝ) / (10 ^ 10 : ℝ)) ≤ (π.size : ℝ)) ∧
          (∀ π : FourierPCRMLProof F
              (((tseitinFourierSys F (explicitTseitinGraph n) χ).map
                (mvToFourierML F _)).map (liftPolyML (two_ne_zero (α := F)) maj3)),
            Real.exp ((n : ℝ) / (2 * 10 ^ 10 : ℝ)) ≤ 2 * (π.size : ℝ)))) ∧
    (∀ (F : Type) [Field F] {n : Nat} (_hn : 12288 ≤ n),
      let F₀ := mgtCNF (explicitMGTGraph n)
      (xorSubstCNF F₀).Unsatisfiable ∧ cnfMaxLen (xorSubstCNF F₀) ≤ 44 ∧
      (∀ π : PCRProof F (xorSubstCNF F₀), n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size)) := by
  refine ⟨fun hn => sokolov_thm_6_6 hn, fun F _ h2 => sokolov_thm_6_3 F h2,
    fun n hn χ hodd => tseitin_maj3_sos_pcr_f2_contrast n hn χ hodd, fun F _ n hn => ?_⟩
  obtain ⟨h1, h2, _, h4⟩ := mgtCNF_xorSubst_pcr_exp_size_lb F hn
  exact ⟨h1, h2, h4⟩

end TwoWaySeparationAtlas

/-! ## Section 3: Unconditional Master Atlas & Isolated `Peano`-Consistency Grand Barrier Capstone -/

section MasterAtlasAndCapstone

/-- **Unconditional (`Peano`-Free) Fourier `SOS` vs. `PCR` & Classical Barrier Master Atlas
(`fourier_sos_pcr_separation_master_atlas`):**
Combines all Peano-free components into a single top-level theorem (axioms strictly within
`{propext, Classical.choice, Quot.sound}`):
1. Bidirectional `{±1} ↔ {0, 1}` basis switching, Berkholz `PCR^F_{±1} → SOS_{±1}`, and
   quadratic-representation halving (`fourier_basis_equivalence_bridge`);
2. `SoS`/`SA` duality, Grigoriev coset well-definedness, and `NS_{𝔽₂}` vs. `SoS`/`PC_{char ≠ 2}`
   separation (`fourier_sos_pcr_duality_and_sa_bridge`);
3. Two-way `SOS_{±1}` vs. `PCR` / `PCR^F_{±1}` separation on `FPHP` / `FPHP ∘ XOR_2` and
   `Tseitin ∘ MAJ_3` (`fourier_sos_vs_pcr_two_way_separation_atlas`);
4. Unconditional Relativization, Razborov–Rudich Natural Proofs, and Aaronson–Wigderson
   Algebrization barriers (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
   `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`);
5. Bounded-arithmetic witnessing hierarchy `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
   (`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem fourier_sos_pcr_separation_master_atlas :
    -- (1) Explicit `SOS_{±1}` vs. `PCR` / `PCR^F_{±1}` separation on sparse `FPHP` & `FPHP ∘ XOR_2`
    (∀ {n : Nat} (hn : 4000000 ≤ n),
      let hn' : 1000 ≤ n := by omega
      let G := explicitBoundaryGraph n hn'
      let F_n := graphFPHPCNF G
      let F_xor := xorSubstCNF F_n
      (∃ π : FourierSoSProof ℝ (F_n.map (mlClause ℝ)) [], π.deg ≤ 12 ∧ π.size ≤ (n + 1) * 2 ^ 32) ∧
      (∃ π : FourierSoSProof ℝ (F_xor.map (mlClause ℝ)) [], π.deg ≤ 48 ∧ π.size ≤ (n + 1) * 2 ^ 44) ∧
      (∀ (F : Type) [Field F],
        ∀ π : PCRProof F F_xor, n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 160000 - 1) / 3) ≤ π.size) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        ∀ π : FourierPCRMLProof F (F_xor.map (mlClause F)),
          n / 80000 ≤ π.deg ∧ n / 160000 ≤ π.qDeg)) ∧
    -- (2) Bidirectional `{±1} ↔ {0, 1}` `SoS` & `PCR` basis equivalence
    ((∀ {n : Nat} (cnf : CNF n),
        (∀ π : RealSoSRefutation (cnf.map (clausePoly ℝ)),
          ∃ π' : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
            π'.deg ≤ π.deg ∧ π'.redDeg ≤ π.deg ∧ π'.size ≤ realSoSSize π * 2 ^ π.deg) ∧
        (∀ π : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
          ∃ π' : RealSoSRefutation (cnf.map (clausePoly ℝ)),
            π'.deg ≤ π.deg + cnfMaxLen cnf ∧
            realSoSSize π' ≤
              (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) + 1)) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {n : Nat} (cnf : CNF n),
        (∀ π : PCRProof F cnf, ∃ π' : FourierPCRMLProof F (cnf.map (mlClause F)),
          π'.deg ≤ π.deg ∧ π'.size ≤ 3 * π.size * 2 ^ π.deg) ∧
        (∀ π : FourierPCRMLProof F (cnf.map (mlClause F)),
          ∃ π' : PCProof F (cnf.map (clausePoly F)),
            π'.deg ≤ max π.deg (cnfMaxLen cnf) + 1 ∧
            π'.size ≤ (n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
              2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1))) ∧
    -- (3) `SoS`/`SA` duality and `Tseitin ∘ MAJ_3` exponential lower bounds vs. `NS_{𝔽₂}`
    ((∀ {n D : Nat} {cnf : CNF n}, SoSPseudoExpectation D cnf → ∀ π : SoSProof cnf,
        π.degree ≤ D → False) ∧
      (∀ (n : Nat), 20000 ≤ n →
        ∀ (χ : Fin (explicitTseitinGraph n).numV → Bool),
          totalCharge (explicitTseitinGraph n) χ = true →
          ∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
            (∀ π : FourierSoSProof F
                (((tseitinFourierSys F (explicitTseitinGraph n) χ).map
                  (mvToFourierML F _)).map (liftPolyML (two_ne_zero (α := F)) maj3)) [],
              Real.exp ((n : ℝ) / (10 ^ 10 : ℝ)) ≤ (π.size : ℝ)) ∧
            (∀ π : FourierPCRMLProof F
                (((tseitinFourierSys F (explicitTseitinGraph n) χ).map
                  (mvToFourierML F _)).map (liftPolyML (two_ne_zero (α := F)) maj3)),
              Real.exp ((n : ℝ) / (2 * 10 ^ 10 : ℝ)) ≤ 2 * (π.size : ℝ)))) ∧
    -- (4) Three Classical `P vs. NP` Barriers (Relativization, Natural Proofs, Algebrization)
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (5) Bounded-Arithmetic Witnessing Contrast (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`)
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) := by
  refine ⟨fun hn => ?_, ⟨fun cnf => fourierSoS_equiv_realSoS cnf,
      fourier_basis_equivalence_bridge.2.1⟩,
    ⟨fourier_sos_pcr_duality_and_sa_bridge.2.1,
      fun n hn χ hodd => (fourier_sos_vs_pcr_two_way_separation_atlas.2.2.1 n hn χ hodd).2⟩,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
      fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩
  have h66 := sokolov_thm_6_6 hn
  exact ⟨h66.2.1.1, h66.2.1.2, fun F _ => (h66.2.2.1 F).2, fun F _ h2 => (h66.2.2.2 F h2).2⟩

/-- **Isolated `Peano`-Consistency Grand Barrier Capstone
(`fourier_sos_pcr_grand_barrier_capstone`):**
The sole theorem in this four/five-module suite invoking
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: bridges the unconditional
`SOS_{±1}` vs. `PCR` separation (`fourier_sos_pcr_separation_master_atlas`) with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`. -/
theorem fourier_sos_pcr_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Explicit `SOS_{±1}` vs. `PCR` / `PCR^F_{±1}` separation on `FPHP ∘ XOR_2`
    (∀ {n : Nat} (hn : 4000000 ≤ n),
      let hn' : 1000 ≤ n := by omega
      let G := explicitBoundaryGraph n hn'
      let F_xor := xorSubstCNF (graphFPHPCNF G)
      (∃ π : FourierSoSProof ℝ (F_xor.map (mlClause ℝ)) [], π.deg ≤ 48 ∧ π.size ≤ (n + 1) * 2 ^ 44) ∧
      (∀ (F : Type) [Field F],
        ∀ π : PCRProof F F_xor, n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 160000 - 1) / 3) ≤ π.size)) ∧
    -- (2) Non-extensional oracle & Peano unprovability from `GrandBarrierSynthesis`
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    -- (3) Gödelian finite-slice vs. uniform unprovability (`NaturalProofsBarrier`)
    ((∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence)) := by
  refine ⟨fun hn => ?_,
    ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
      PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.1,
      PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1⟩,
    ⟨PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.1,
      PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.1⟩⟩
  have h1 := fourier_sos_pcr_separation_master_atlas.1 hn
  exact ⟨h1.2.1, h1.2.2.1⟩

end MasterAtlasAndCapstone

end PNP.FourierSoSPCRSeparationAtlas
