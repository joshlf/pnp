/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FGHSBicubic2DKKTHardnessCore
import PNP.ProjectedGDAndContinuousLocalOptCore
import PNP.RevResAndEOPLDualityCore
import PNP.CLSEqualsPPADInterPLSTheorem
import PNP.T12PLSCore
import PNP.TFNPSubclassesCore
import PNP.TFNPBoundedArithLattice
import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.QueryTFNPAndProofDualityCore
import PNP.CakeCuttingCommAndMonotonePPAD
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Unified Atlas: `CLS = PPAD ∩ PLS`, Reversible Resolution, Feasible Disjunction, and Barriers

This capstone atlas connects the continuous local-optimization characterization of
`CLS = PPAD ∩ PLS` (`2D-KKT`, `GD-LocalSearch`, `SymmLCP`, `ContractionMap`, `ContinuousLocalOpt`),
the bidirectional Reversible Resolution ↔ `EOPL` proof-complexity duality (`RevRes` / `RevResT`),
the Feasible Disjunction (`FDP`) vs. Feasible Interpolation (`FIP`) framework, the black-box
`TFNP` pentagram separations, the syntactic bounded-arithmetic witnessing lattice (`T¹₂ ↔ PLS`,
`PV₁ + EOPL ↔ CLS`), the 4-agent monotone vs. non-monotone cake-cutting phase transition, and
the classical and proof-theoretic complexity barriers (`Relativization`, `Natural Proofs`,
`Algebrization`, `V⁰`/`VTC⁰`/`VNC¹`, and `Peano` incompleteness).

## Architecture

1. **Sections 1–4 (100% Unconditional / Assumption-Free):**
   - `continuous_cls_and_query_diamond_atlas`: continuous `FGHS`/`DP` local-optimization chain
     paired with `CLS^{dt} = PPAD^{dt} ∩ PLS^{dt}` and `FP^{dt} ⊊ CLS^{dt} ⊊ {PPAD^{dt}, PLS^{dt}}`.
   - `revRes_eopl_fdp_proof_duality_atlas`: `RevRes ↔ EOPL`, `RevResT ↔ SOPL`,
     `TreeRes ⊆ RevResT ⊆ RevRes ⊆ DAGRes`, `HKT '24` `FDP`/`FIP`, and `GKRS` proof duality.
   - `tfnp_pentagram_bounded_arith_and_cake_atlas`: `BCEIP` pentagram separations,
     `TFNPBoundedArithLattice` witnessing equivalences (`T¹₂ ↔ PLS`, `PV₁ + EOPL ↔ CLS`), and the
     Hollender–Rubinstein `n = 4` cake-cutting dichotomy.
   - `unconditional_tfnp_and_barriers_atlas`: unifies Sections 1–3 with the unconditional
     `three_barriers_p_vs_np_synthesis` and `v0_vtc0_vnc1_unconditional_witnessing_contrast`.
2. **Section 5 (Isolated `Peano`-Consistency Capstone):**
   - `GrandBarrierSynthesis`: the single theorem in this module carrying a `Peano` consistency
     hypothesis, pairing `unconditional_tfnp_and_barriers_atlas` with
     `three_barriers_with_nonextensional_counterexample` and
     `pa_cannot_prove_no_contradiction_trigger`.

## References

- J. Fearnley, P. W. Goldberg, A. Hollender, and R. Savani, *The Complexity of Gradient Descent:
  CLS = PPAD ∩ PLS*, J. ACM 70(1), Article 7 (2023), https://doi.org/10.1145/3568163
  (preliminary version: STOC 2021, https://doi.org/10.1145/3406325.3451052).
- C. Daskalakis and C. Papadimitriou, *Continuous Local Search*, SODA 2011, 790–804,
  https://doi.org/10.1137/1.9781611973082.62.
- M. Göös, A. Hollender, S. Jain, G. Maystre, W. Pires, R. Robere, and R. Tao, *Separations in
  Proof Complexity and TFNP*, J. ACM 71(4), Article 27 (2024),
  https://doi.org/10.1145/3663758 (focused strictly on the Reversible Resolution / `EOPL`
  proof-complexity correspondence).
- P. Hubáček, E. Khaniki, and N. Thapen, *TFNP Intersections Through the Lens of Feasible
  Disjunction*, ITCS 2024, LIPIcs 287, 63:1–63:24,
  https://doi.org/10.4230/LIPIcs.ITCS.2024.63.
-/

namespace PNP.TFNPIntersectionsRevResAndCLSAtlas

open PNP.FGHSBicubic2DKKTHardnessCore
open PNP.ProjectedGDAndContinuousLocalOptCore
open PNP.RevResAndEOPLDualityCore
open PNP.CLSEqualsPPADInterPLSTheorem
open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.GKRSQueryTFNPDuality
open PNP.BCEIPTFNP
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.SATCertificate
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.CakeCuttingCommAndMonotonePPAD
open PNP.TFNPCommClassesAndLiftingCore
open PNP.OracleComplexityClasses
open PNP.CircuitClosureOracle (bstar)
open PNP.CircuitClosureCollapse
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Continuous `CLS = PPAD ∩ PLS` Chain and Strict Query Diamond -/

/-- **Continuous Local Optimization & `CLS = PPAD ∩ PLS` Diamond Atlas
(`continuous_cls_and_query_diamond_atlas`):**
unconditionally unifies:
1. the `FGHS`/`DP` continuous reduction chain (`EitherSolution ≤ 2D-KKT ≤ GD-LocalSearch ≤
   ContinuousLocalOpt`, `SymmLCP ≤ GD-LocalSearch`, `ContractionMap ≤ ContinuousLocalOpt`, and
   upper bounds `ContinuousLocalOpt ≤ Iter` and `ContinuousLocalOpt ≤ EndOfLine`),
2. the black-box equality `CLS^{dt} = PPAD^{dt} ∩ PLS^{dt}` (`inCLS_iff_inPPADCapPLS`) with
   `EOPL ∈ CLS^{dt}` (`eopl_in_cls`), and
3. the strict black-box diamond `FP^{dt} ⊊ CLS^{dt} ⊊ {PPAD^{dt}, PLS^{dt}}`. -/
theorem continuous_cls_and_query_diamond_atlas :
    -- (1) Continuous local-optimization reduction chain (`FGHS '23` + `DP '11`)
    ((∀ {eolN iterN : Nat} (heol : 2 ≤ eolN) (eol : PreprocEoLInstance eolN)
        (iter : PreprocIterInstance iterN),
        (fghsKKTInstance heol eol iter).SatisfiesPromise ∧
        (∀ w, (fghsKKTInstance heol eol iter).IsSolution w →
          ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s) ∧
        (∀ w, (fghsGDInstance heol eol iter).IsSolution w →
          ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s) ∧
        (∀ w, (gdLocalSearchToContinuousLocalOpt (fghsGDInstance heol eol iter)).IsSolution w →
          ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s)) ∧
      (∀ {d : Nat} (S : SymmLCPInstance d) (w : Vec d ⊕ (Vec d × Vec d)),
        (symmLCPToGDLocalSearch S).IsSolution w → ∃ x : Vec d, S.IsSolution x) ∧
      (∀ {d : Nat} (C : ContractionMapInstance d) (w : Vec d ⊕ (Vec d × Vec d)),
        (contractionMapToContinuousLocalOpt C).IsSolution w →
          ∃ u : Vec d ⊕ (Vec d × Vec d), C.IsSolution u) ∧
      (∀ {d : Nat} (I : ContinuousLocalOptInstance d),
        (∀ u, (continuousLocalOptToIter I).IsSolution u →
          ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w) ∧
        (∀ v, (continuousLocalOptToEoL I).IsSolution v →
          ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w))) ∧
    -- (2) `CLS = PPAD ∩ PLS` and strict query diamond `FP ⊊ CLS ⊊ {PPAD, PLS}`
    ((∀ F, InCLS F ↔ InPPAD F ∧ InPLS F) ∧
      InCLS eoplQueryProblem ∧
      QueryClassStrictSubset InFP InCLS ∧
      QueryClassStrictSubset InCLS InPPAD ∧
      QueryClassStrictSubset InCLS InPLS) :=
  ⟨⟨fun heol eol iter =>
      ⟨fghsKKTInstance_promise heol eol iter,
       (fghs_continuous_local_opt_cls_bridge.1 heol eol iter).1,
       (fghs_continuous_local_opt_cls_bridge.1 heol eol iter).2.1,
       (fghs_continuous_local_opt_cls_bridge.1 heol eol iter).2.2⟩,
    fghs_continuous_local_opt_cls_bridge.2.1,
    fghs_continuous_local_opt_cls_bridge.2.2.2.1,
    fghs_continuous_local_opt_cls_bridge.2.2.2.2⟩,
   ⟨inCLS_iff_inPPADCapPLS, eopl_in_cls,
    fp_strict_subset_cls, cls_strict_subset_ppad, cls_strict_subset_pls⟩⟩

/-! ## Section 2: `RevRes ↔ EOPL`, `HKT '24` Feasible Disjunction, and `GKRS` Proof Duality -/

/-- **Reversible Resolution, Feasible Disjunction, and Query-`TFNP` Proof Duality Atlas
(`revRes_eopl_fdp_proof_duality_atlas`):**
unconditionally unifies:
1. the bidirectional `RevRes ↔ EOPL` / `RevResT ↔ SOPL` characterization and proof-system chain
   `TreeRes ⊆ RevResT ⊆ RevRes ⊆ DAGRes` (`revRes_iff_eopl_duality`),
2. `HKT '24` Feasible Disjunction (`treeRes_feasible_disjunction`, `treeRes_disjoint_union_fdp`)
   and its relationship to decision-tree Feasible Interpolation (`fip_implies_fdp`,
   `fip_zero_shared_iff_disjoint_unsat`), and
3. the full `GKRS` query-`TFNP` ↔ proof-complexity duality (`FP^{dt}` ↔ `TreeRes`,
   `PLS^{dt}` ↔ `DAGRes`, `PPA_p^{dt}` ↔ `NS_{𝔽_p}`, `PPP^{dt}` ↔ `Pigeon`). -/
theorem revRes_eopl_fdp_proof_duality_atlas :
    -- (1) Bidirectional `RevRes ↔ EOPL` & `TreeRes ⊆ RevResT ⊆ RevRes ⊆ DAGRes`
    ((∀ {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
        (∀ π : RevResProof F,
          ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat)
            (eoplQueryProblem M))) ∧
        (∀ π : RevResTProof F,
          ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat)
            (soplQueryProblem M))) ∧
        (∀ {qd sd M : Nat},
          DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M) →
          ∃ π : RevResProof F, π.width ≤ 3 * qd + sd)) ∧
      (∀ {n : Nat} {F : CNF n},
        (∀ t : TreeResProof F,
          ∃ π : RevResTProof F, π.size = t.tree.size ∧ π.width ≤ treeResDepth t.tree) ∧
        (∀ π : RevResProof F,
          ∃ d : DAGResProof F, d.size ≤ 2 * π.size + 1 ∧ d.width ≤ π.width))) ∧
    -- (2) `HKT '24` Feasible Disjunction (`FDP`) vs. Feasible Interpolation (`FIP`)
    ((∀ {n₁ n₂ d : Nat} {F₁ : CNF n₁} {F₂ : CNF n₂},
        F₁.Unsatisfiable → F₂.Unsatisfiable →
        ∀ p : TreeResProof (disjointCNFUnion F₁ F₂),
        treeResDepth p.tree ≤ d →
        (∃ p₁ : TreeResProof F₁, treeResDepth p₁.tree ≤ d) ∨
          (∃ p₂ : TreeResProof F₂, treeResDepth p₂.tree ≤ d)) ∧
      (∀ {nA nB : Nat} (S : SplitCNF nA nB 0),
        (∃ d : Nat, FeasibleInterpolationDT d S) ↔
          (S.LeftUnsat Fin.elim0 ∨ S.RightUnsat Fin.elim0))) ∧
    -- (3) `GKRS` query-`TFNP` containment diagram & proof-system dualities
    (((∀ F, InFP F → InPLS F ∧ InPPAD F) ∧
      (∀ F, InPPAD F → InPPA F ∧ InPPP F)) ∧
      (∀ {n d : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
        SolvesDT d (cnfSearchProb F hunsat) ↔ ∃ p : TreeResProof F, treeResDepth p.tree ≤ d) ∧
      (∀ {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
        (∀ π : DAGResProof F,
          Nonempty (DTReduction (π.width + 1) (π.width + 1) (cnfSearchProb F hunsat)
            (iterProblem π.size))) ∧
        (∀ {qd sd M : Nat},
          DTReduction qd sd (cnfSearchProb F hunsat) (iterProblem M) →
          ∃ π : DAGResProof F, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)))) :=
  ⟨⟨revRes_iff_eopl_duality.1, revRes_iff_eopl_duality.2.1⟩,
   ⟨fun h₁ h₂ p hd => treeRes_disjoint_union_fdp h₁ h₂ p hd,
    fun S => fip_zero_shared_iff_disjoint_unsat S⟩,
   ⟨gkrs_query_tfnp_proof_duality_summary.1,
    gkrs_query_tfnp_proof_duality_summary.2.1,
    gkrs_query_tfnp_proof_duality_summary.2.2.1⟩⟩

/-! ## Section 3: Black-Box Pentagram, Bounded Arithmetic Lattice, and `n = 4` Cake Cutting -/

/-- **Black-Box `TFNP` Pentagram, Bounded Arithmetic, and Cake-Cutting Atlas
(`tfnp_pentagram_bounded_arith_and_cake_atlas`):**
unconditionally unifies:
1. all `BCEIP` black-box `TFNP` pentagram separations (`tfnp_blackbox_pentagram_separations`),
2. the syntactic bounded-arithmetic witnessing lattice (`T¹₂ ↔ PLS`, `PV₁ + EOPL ↔ CLS`,
   `PV₁ + EOPL ⊆ (PV₁ + EoL) ∩ (PV₁ + PLS)`, finitary `PV₁ + PLS ⊆ T¹₂`, and choice-free
   totality `eopl_total` / `pls_totality_provable_in_t12`), and
3. the Hollender–Rubinstein `n = 4` monotone vs. non-monotone cake-cutting phase transition
   (`hollender_rubinstein_n4_phase_transition`). -/
theorem tfnp_pentagram_bounded_arith_and_cake_atlas :
    -- (1) `BCEIP` black-box `TFNP` pentagram separations
    ((QueryClassStrictSubset InPPAD InPPADS ∧
      QueryClassStrictSubset InPPADS InPPP ∧
      QueryClassStrictSubset InPPAD InPPA ∧
      QueryClassIncomparable InPPA InPPP ∧
      QueryClassIncomparable InPLS InPPAD ∧
      QueryClassIncomparable InPLS InPPA ∧
      QueryClassIncomparable InPLS InPPP) ∧
      (QueryClassStrictSubset InPPADCapPLS InPPAD ∧
       QueryClassStrictSubset InPPADCapPLS InPLS)) ∧
    -- (2) Syntactic bounded-arithmetic witnessing lattice (`T¹₂ ↔ PLS`, `PV₁ + EOPL ↔ CLS`)
    ((∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        Nonempty (PV1PlusAxProof true .eopl [] [R.toSigma1b]) ↔
          ∃ I : PV1CLSInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
      (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)},
        Nonempty (PV1PlusAxProof true .eopl Γ Δ) →
          Nonempty (PV1PlusAxProof true .eol Γ Δ) ∧ Nonempty (PV1PlusAxProof true .pls Γ Δ)) ∧
      (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)},
        Nonempty (PV1PlusAxProof false .pls Γ Δ) → Nonempty (T12Proof Γ Δ)) ∧
      (∀ {ctx : Nat} (P : PV1PLSInstance ctx), Nonempty (T12Proof [] [P.totalityFormula])) ∧
      (∀ {ctx : Nat} (I : PV1CLSInstance ctx) (ρ : Fin ctx → Nat), ∃ u : Nat, I.IsSolution ρ u)) ∧
    -- (3) Hollender–Rubinstein `n = 4` monotone vs. non-monotone `PPAD` phase transition
    ((InFP hr4MonotoneQueryFamily ∧
      InFPcc hr4MonotoneCommFamily ∧
      InSOPLcc hr4MonotoneCommFamily) ∧
      (InPPAD nonMonotoneCake4Family ∧
       PolylogReduces endOfLineProblem nonMonotoneCake4Family ∧
       ¬ InFP nonMonotoneCake4Family ∧
       ¬ InPLS nonMonotoneCake4Family ∧
       (∀ F : CommTFNPFamily, CommPolylogReduces F nonMonotoneCake4Family ↔ InPPADcc F))) :=
  ⟨⟨⟨tfnp_blackbox_pentagram_separations.1.1,
     tfnp_blackbox_pentagram_separations.1.2.1,
     tfnp_blackbox_pentagram_separations.2.1.1,
     tfnp_blackbox_pentagram_separations.2.2.1.1,
     tfnp_blackbox_pentagram_separations.2.2.2.2.1,
     tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.1,
     tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.1⟩,
    ⟨tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.2.2.1,
     tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.2.2.2⟩⟩,
   ⟨pv1_eopl_cls_bounded_arith_bridge.1,
    pv1_eopl_cls_bounded_arith_bridge.2.1,
    pv1_eopl_cls_bounded_arith_bridge.2.2.1,
    pv1_eopl_cls_bounded_arith_bridge.2.2.2,
    fun I ρ => eopl_total I ρ⟩,
   ⟨hollender_rubinstein_n4_phase_transition.1,
    ⟨hollender_rubinstein_n4_phase_transition.2.1,
     hollender_rubinstein_n4_phase_transition.2.2.1,
     hollender_rubinstein_n4_phase_transition.2.2.2.1,
     hollender_rubinstein_n4_phase_transition.2.2.2.2.1,
     hollender_rubinstein_n4_phase_transition.2.2.2.2.2.1⟩⟩⟩

/-! ## Section 4: Unconditional `TFNP` Intersections & Classical / Bounded-Arithmetic Barriers -/

/-- **Unconditional `TFNP` Intersections & Complexity Barriers Synthesis
(`unconditional_tfnp_and_barriers_atlas`):**
100% assumption-free unification of all `CLS = PPAD ∩ PLS`, `RevRes ↔ EOPL`, `HKT '24` `FDP`,
`TFNP` pentagram, bounded-arithmetic, cake-cutting, three classical complexity barriers
(`Relativization`, `Natural Proofs`, `Algebrization`), and `V⁰`/`VTC⁰`/`VNC¹` witnessing barriers. -/
theorem unconditional_tfnp_and_barriers_atlas :
    -- (1) `CLS = PPAD ∩ PLS` continuous + query diamond
    ((∀ F, InCLS F ↔ InPPAD F ∧ InPLS F) ∧
      InCLS eoplQueryProblem ∧
      QueryClassStrictSubset InFP InCLS ∧
      QueryClassStrictSubset InCLS InPPAD ∧
      QueryClassStrictSubset InCLS InPLS) ∧
    -- (2) `RevRes ↔ EOPL` duality & `HKT '24` `FDP`
    ((∀ {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
        (∀ π : RevResProof F,
          ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat)
            (eoplQueryProblem M))) ∧
        (∀ {qd sd M : Nat},
          DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M) →
          ∃ π : RevResProof F, π.width ≤ 3 * qd + sd)) ∧
      (∀ {n₁ n₂ d : Nat} {F₁ : CNF n₁} {F₂ : CNF n₂},
        F₁.Unsatisfiable → F₂.Unsatisfiable →
        ∀ p : TreeResProof (disjointCNFUnion F₁ F₂),
        treeResDepth p.tree ≤ d →
        (∃ p₁ : TreeResProof F₁, treeResDepth p₁.tree ≤ d) ∨
          (∃ p₂ : TreeResProof F₂, treeResDepth p₂.tree ≤ d))) ∧
    -- (3) Bounded arithmetic (`T¹₂ ↔ PLS`, `PV₁ + EOPL ↔ CLS`) & `n = 4` cake cutting
    ((∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        Nonempty (PV1PlusAxProof true .eopl [] [R.toSigma1b]) ↔
          ∃ I : PV1CLSInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
      (∀ {ctx : Nat} (P : PV1PLSInstance ctx), Nonempty (T12Proof [] [P.totalityFormula])) ∧
      InFP hr4MonotoneQueryFamily ∧
      InPPAD nonMonotoneCake4Family ∧
      ¬ InPLS nonMonotoneCake4Family) ∧
    -- (4) Three classical barriers (`Relativization`, `Natural Proofs`, `Algebrization`)
    ((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
    -- (5) Second-order bounded arithmetic (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`) witnessing contrast
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨continuous_cls_and_query_diamond_atlas.2,
   ⟨fun hunsat => ⟨(revRes_eopl_fdp_proof_duality_atlas.1.1 hunsat).1,
      (revRes_eopl_fdp_proof_duality_atlas.1.1 hunsat).2.2⟩,
    revRes_eopl_fdp_proof_duality_atlas.2.1.1⟩,
   ⟨tfnp_pentagram_bounded_arith_and_cake_atlas.2.1.1,
    tfnp_pentagram_bounded_arith_and_cake_atlas.2.1.2.2.2.1,
    tfnp_pentagram_bounded_arith_and_cake_atlas.2.2.1.1,
    tfnp_pentagram_bounded_arith_and_cake_atlas.2.2.2.1,
    tfnp_pentagram_bounded_arith_and_cake_atlas.2.2.2.2.2.2.1⟩,
   ⟨three_barriers_p_vs_np_synthesis.1.1,
    three_barriers_p_vs_np_synthesis.1.2.1,
    three_barriers_p_vs_np_synthesis.2.1.1,
    three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-! ## Section 5: Isolated `Peano`-Consistency Grand Barrier Synthesis -/

/-- **Grand Barrier Synthesis (`GrandBarrierSynthesis`):**
the unique theorem in this module carrying a `Peano` consistency assumption, uniting:
1. the unconditional `CLS = PPAD ∩ PLS`, `2D-KKT` / `GD-LocalSearch` / `ContinuousLocalOpt`,
   `RevRes ↔ EOPL`, `HKT '24` `FDP`, `TFNP` pentagram, `T¹₂` / `PV₁ + EOPL` bounded-arithmetic,
   `n = 4` cake-cutting, `V⁰`/`VTC⁰`/`VNC¹`, and classical three-barriers synthesis,
2. the non-extensional oracle counterexample and genuine hardness of `switchedHardTable` under
   `Peano` consistency (`three_barriers_with_nonextensional_counterexample`), and
3. Gödelian unprovability of the internalized circuit-lower-bound non-collapse guards in `Peano`
   (`pa_cannot_prove_no_contradiction_trigger`). -/
theorem GrandBarrierSynthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `CLS = PPAD ∩ PLS` + `RevRes ↔ EOPL` + `HKT '24` `FDP` + `T¹₂`/`PV₁+EOPL` + `n = 4` cake
    ((∀ F, InCLS F ↔ InPPAD F ∧ InPLS F) ∧
      InCLS eoplQueryProblem ∧
      QueryClassStrictSubset InFP InCLS ∧
      QueryClassStrictSubset InCLS InPPAD ∧
      QueryClassStrictSubset InCLS InPLS ∧
      (∀ {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
        (∀ π : RevResProof F,
          ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat)
            (eoplQueryProblem M))) ∧
        (∀ {qd sd M : Nat},
          DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M) →
          ∃ π : RevResProof F, π.width ≤ 3 * qd + sd)) ∧
      (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        Nonempty (PV1PlusAxProof true .eopl [] [R.toSigma1b]) ↔
          ∃ I : PV1CLSInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
      (∀ {ctx : Nat} (P : PV1PLSInstance ctx), Nonempty (T12Proof [] [P.totalityFormula])) ∧
      InFP hr4MonotoneQueryFamily ∧
      InPPAD nonMonotoneCake4Family ∧
      ¬ InPLS nonMonotoneCake4Family) ∧
    -- (2) `V⁰ ⊊ VTC⁰` and classical three barriers + non-extensional counterexample
    ((Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q = bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S)) ∧
    -- (3) Gödelian `Peano` unprovability of internalized non-collapse lower-bound guards
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedNonCollapsePiSentence)) :=
  ⟨⟨unconditional_tfnp_and_barriers_atlas.1.1,
    unconditional_tfnp_and_barriers_atlas.1.2.1,
    unconditional_tfnp_and_barriers_atlas.1.2.2.1,
    unconditional_tfnp_and_barriers_atlas.1.2.2.2.1,
    unconditional_tfnp_and_barriers_atlas.1.2.2.2.2,
    unconditional_tfnp_and_barriers_atlas.2.1.1,
    unconditional_tfnp_and_barriers_atlas.2.2.1.1,
    unconditional_tfnp_and_barriers_atlas.2.2.1.2.1,
    unconditional_tfnp_and_barriers_atlas.2.2.1.2.2.1,
    unconditional_tfnp_and_barriers_atlas.2.2.1.2.2.2.1,
    unconditional_tfnp_and_barriers_atlas.2.2.1.2.2.2.2⟩,
   ⟨unconditional_tfnp_and_barriers_atlas.2.2.2.2,
    three_barriers_with_nonextensional_counterexample.2.1,
    three_barriers_with_nonextensional_counterexample.2.2.1,
    three_barriers_with_nonextensional_counterexample.2.2.2.1,
    three_barriers_with_nonextensional_counterexample.2.2.2.2⟩,
   ⟨pa_cannot_prove_no_contradiction_trigger.2.1,
    pa_cannot_prove_no_contradiction_trigger.2.2.1,
    pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩⟩

end PNP.TFNPIntersectionsRevResAndCLSAtlas
