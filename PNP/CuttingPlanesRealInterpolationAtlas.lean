/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.CuttingPlanesRealInterpolationCore
import PNP.BrokenMosquitoScreenRealLB
import PNP.HrubesPudlakRandomCNFCPLB
import PNP.BonacinaTotalSpaceLowerBounds
import PNP.CommunicationLiftingGrandAtlas
import PNP.StabbingPlanesLowerBounds

/-!
# Grand Cutting Planes Real-Interpolation, Explicit Lower-Bound, & Random-SAT Atlas

Synthesizes the full Pudlák (1997), Haken–Cook (1999), and Hrubeš–Pudlák (*FOCS 2017* /
*J. ACM* 2018) Cutting Planes monotone real interpolation, unconditional monotone real-circuit
lower bounds, and high-probability random `Θ(log n)`-CNF exponential Cutting Planes lower bounds,
together with space/lifting/Stabbing Planes bridges across the verified proof-complexity stack:

1. **Cutting Planes → Monotone Real Interpolation & `UnsatCert` Extraction
   (`CPRealInterpolationPackage`):**
   - Symmetric `SplitCNF` monotone real-circuit feasible interpolation under both `zPosOnlyInA` and
     `zNegOnlyInB` (`PNP.CuttingPlanesRealInterpolationCore.cp_to_monotone_real_interpolant`);
   - Global clause-selector unsatisfiability certification
     (`PNP.CuttingPlanesRealInterpolationCore.cp_to_clause_selector_unsatCert`);
   - Partitioned `(X₀, X₁)`-unsatisfiability certification and promise-sub-CNF projection
     (`PNP.CuttingPlanesRealInterpolationCore.{cp_to_monotone_real_unsatCert,
       hp_unsatCert_subcnf_projection}`).
2. **Unconditional Exponential Monotone Real & `CP` Lower Bounds on Explicit Graphs
   (`MonotoneRealAndCPExplicitLBPackage`):**
   - Haken–Cook Broken Mosquito Screen (`BMS_m`, `N = m ^ 2 - 2`): unconditional `2 ^ Ω(m ^ (1/6))`
     monotone real-circuit and Cutting Planes lower bounds
     (`PNP.BrokenMosquitoScreenRealLB.{monotone_real_circuit_bms_exp_lb, cp_bms_exp_lb}`);
   - Tightened Clique–Coloring (`k = t ^ 2 + 1`): unconditional `2 ^ Ω((n / log^2 n) ^ (1/6))`
     monotone real-circuit and Cutting Planes lower bounds
     (`PNP.BrokenMosquitoScreenRealLB.{monotone_real_circuit_clique_coloring_tight_exp_lb,
       cp_clique_coloring_tight_exp_lb}`).
3. **Hrubeš–Pudlák High-Probability Random `Θ(log n)`-CNF `CP` Lower Bounds
   (`HrubesPudlakRandomCNFLBPackage`):**
   - Finite uniform `m`-clause `k`-CNF unsatisfiability concentration (`random_kcnf_whp_unsat`);
   - Random-vs-planted monotone real-circuit indistinguishability
     (`hp_random_vs_planted_monotone_real_lb`, `hp_random_vs_planted_quasipoly_size_lb`);
   - Simultaneous high-probability unsatisfiability and `2 ^ Ω(n ^ (1 / 8))` Cutting Planes
     refutation size lower bound at `k = 48 * (Nat.log2 n₀ + 2)`, `m = 4 * n₀ * 2 ^ k`
     (`hp_unsatCert_of_goodKCNF`, `hrubes_pudlak_random_kcnf_cp_exp_lb`).
4. **Upper-Bound Contrast, `GGKS` Lifting, & Stabbing Planes Bridges
   (`CPSpaceLiftingAndStabbingPlanesBridgePackage`):**
   - Constant-line-space (`≤ 4`), polynomial-size `CP` refutations of `phpCNF n` vs. `Ω(n²)`
     Blackboard Resolution total space (`PNP.BonacinaTotalSpaceLowerBounds`);
   - `TriangleDAG ↔ MonotoneRealCircuit`, `GGKS` `DAGRes`-width → `CP` lifting, and `GKMP`
     explicit `CP` separation (`PNP.CommunicationLiftingGrandAtlas`);
   - Stabbing Planes simulation `DAG-CP ≤_p SP`, split-monotone `Clique–Coloring` lower bounds,
     and `SP` depth vs. `CG`-rank separation (`PNP.StabbingPlanes`).

## Prior Art & Attribution

External Lean 4 formalizations of Cutting Planes and monotone circuit lower bounds include
`cslib-community/cslib-frontier` (`Logics/Propositional/CuttingPlanes/Interpolation.lean` for
Boolean/monotone `CP` interpolation and
`Computability/Circuit/Monotone/Clique/Approximator.lean` for Boolean Clique monotone circuit
lower bounds) and `open-goat/pequalnp-proofs` (`Search/Helpers/CP/TriDag.lean` for Cutting
Planes `BPHP` lower bounds). This atlas unites our four-module formalization with published
`PNP.*` proof-complexity, communication-lifting, and Stabbing Planes infrastructure.
-/

namespace PNP.CuttingPlanesRealInterpolationAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiPudlakThapenCPSpace
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.BrokenMosquitoScreenRealLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.BonacinaTotalSpaceLowerBounds
open PNP.CommunicationLiftingGrandAtlas
open PNP.StabbingPlanes

/-- Bundled theorem package for Pudlák / Hrubeš–Pudlák Cutting Planes monotone real-circuit
feasible interpolation and `UnsatCert` extraction. -/
structure CPRealInterpolationPackage : Prop where
  -- Symmetric `SplitCNF` (`zPosOnlyInA ∨ zNegOnlyInB`) Cutting Planes → `AllBinaryMRC`
  -- monotone real interpolant extraction.
  split_interpolant :
    ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
      (S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) →
      ∀ π : CPProof S.toCNF,
        ∃ I : MonotoneRealCircuit nZ,
          I.WellFormed ∧
          AllBinaryMRC I ∧
          I.size ≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1 ∧
          SeparatesMRC I
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true)
  -- Global clause-selector `UnsatCert(F)` extraction from any Cutting Planes refutation.
  clause_selector_unsatCert :
    ∀ {N : Nat} (U : List (Clause N)) (sF : Assignment U.length),
      ∀ π : CPProof (selectClauses U sF),
        ∃ C : MonotoneRealCircuit U.length,
          C.size ≤ π.size + 3 * (selectClauses U sF).length + 2 ∧
          IsClauseSelectorUnsatCert U sF C
  -- Partitioned `(X₀, X₁)`-`UnsatCert` extraction producing an `AllBinaryMRC` certificate.
  partitioned_unsatCert :
    ∀ {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : CPProof cnf),
      ∃ C : MonotoneRealCircuit cnf.length,
        C.size ≤ π.size + 3 * cnf.length + 2 ∧
        AllBinaryMRC C ∧
        IsRealUnsatCertificate cnf C
  -- Promise-restricted sub-CNF projection preserving `AllBinaryMRC` and circuit size.
  promise_projection :
    ∀ {n₀ n₁ : Nat} {cnf cnf₀ : CNF (n₀ + n₁)}
      {Γ₀ : Assignment n₀ → Prop} {Γ₁ : Assignment n₁ → Prop}
      {C : MonotoneRealCircuit cnf.length},
      AllBinaryMRC C →
      IsRealUnsatCertificate cnf C →
      ∀ (idxMap : Fin cnf.length → Option (Fin cnf₀.length)),
        (∀ (i : Fin cnf.length) (j : Fin cnf₀.length),
          idxMap i = some j → cnf[i.val]'i.isLt = cnf₀[j.val]'j.isLt) →
        (∀ i : Fin cnf.length, idxMap i = none →
          ∀ α₀ α₁, Γ₀ α₀ → Γ₁ α₁ → (cnf[i.val]'i.isLt).eval (joinAssign α₀ α₁) = true) →
        ∃ C' : MonotoneRealCircuit cnf₀.length,
          C'.size ≤ C.size ∧ AllBinaryMRC C' ∧ IsRealGammaCertificate cnf₀ Γ₀ Γ₁ C'

/-- Bundled theorem package for unconditional exponential monotone real-circuit and Cutting Planes
lower bounds on Haken–Cook Broken Mosquito Screen (`BMS_m`) and tightened Clique–Coloring. -/
structure MonotoneRealAndCPExplicitLBPackage : Prop where
  -- Unconditional `2 ^ Ω(m ^ (1 / 6))` monotone real-circuit lower bound on `BMS_m`.
  bms_mrc_lb :
    ∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ {C : MonotoneRealCircuit (bmsVertices m * bmsVertices m)},
        SeparatesBMS m C → 2 ^ r ≤ C.size
  -- Unconditional `2 ^ Ω(m ^ (1 / 6))` Cutting Planes refutation size lower bound on `bmsSplitCNF m`.
  bms_cp_lb :
    ∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : CPProof (bmsSplitCNF m).toCNF,
        2 ^ r ≤ π.size + 1 ∧ 2 ^ r - 1 ≤ π.size
  -- Tightened `2 ^ Ω((n / log^2 n) ^ (1 / 6))` monotone real-circuit lower bound on Clique–Coloring.
  clique_coloring_tight_mrc_lb :
    ∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ {C : MonotoneRealCircuit (n * n)},
        StrictlySeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size
  -- Tightened `2 ^ Ω((n / log^2 n) ^ (1 / 6))` Cutting Planes lower bound on `cliqueColoringSplitCNF`.
  clique_coloring_tight_cp_lb :
    ∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ t ≤ π.size + 1 ∧ 2 ^ t - 1 ≤ π.size

/-- Bundled theorem package for Hrubeš–Pudlák finite random `k`-CNF lower bounds: high-probability
unsatisfiability, random-vs-planted monotone real indistinguishability, and high-probability
`2 ^ Ω(n ^ (1 / 8))` Cutting Planes refutation size lower bounds for random `Θ(log n)`-CNFs. -/
structure HrubesPudlakRandomCNFLBPackage : Prop where
  -- At most `2 ^ (-n)` fraction of `m`-clause `k`-CNFs are satisfiable when `2 * n * 2 ^ k ≤ m`.
  random_whp_unsat :
    ∀ {n k m : Nat}, 1 ≤ n → 1 ≤ k → 2 * n * 2 ^ k ≤ m →
      2 ^ n * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m)
  -- Random-vs-planted monotone real-circuit upper bound on distinguished random formulas.
  random_vs_planted_mrc_lb :
    ∀ {n k m : Nat}, 1 ≤ m → ∀ (α : Assignment n),
      (plantedKCNFs n k m α).Nonempty →
      ∀ (C : MonotoneRealCircuit (kcnfUniversalTable n k).length),
        (∀ F' ∈ plantedKCNFs n k m α, C.eval (kcnfClauseVec n k F') ≤ 0) →
        ((Finset.univ : Finset (KCNF n k m)).filter
          (fun F => (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F))).card ≤
          m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1)
  -- Quasipolynomial size lower bound for distinguishing random from planted `k`-CNFs.
  random_vs_planted_quasipoly_lb :
    ∀ {n k m : Nat}, 1 ≤ m → ∀ (α : Assignment n),
      (plantedKCNFs n k m α).Nonempty →
      ∀ (C : MonotoneRealCircuit (kcnfUniversalTable n k).length),
        (∀ F' ∈ plantedKCNFs n k m α, C.eval (kcnfClauseVec n k F') ≤ 0) →
        Fintype.card (KCNF n k m) ≤
          2 * ((Finset.univ : Finset (KCNF n k m)).filter
            (fun F => (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F))).card →
        (2 * n) ^ k ≤ 2 * m * (2 * C.size + 1)
  -- Monotone real `(Γ₀, Γ₁)`-certificate lower bound for good random `k`-CNFs (`2 ^ t ≤ C.size`).
  gamma_mrc_exp_lb :
    ∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      ∀ {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)},
        HrubesPudlakGoodKCNF n₀ F →
        ∀ {C : MonotoneRealCircuit (hpGoodCNF F).length},
          IsRealGammaCertificate (hpGoodCNF F) (hpGamma0 F) (hpGamma1 F) C →
          2 ^ hpParamT n₀ ≤ C.size
  -- Typical-event `CP` refutation projection to `AllBinaryMRC` `(Γ₀, Γ₁)`-certificate & LB.
  goodKCNF_cp_cert_lb :
    ∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      ∀ {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)},
        HrubesPudlakGoodKCNF n₀ F →
        ∀ π : CPProof F.toCNF,
          ∃ C' : MonotoneRealCircuit (hpGoodCNF F).length,
            C'.size ≤ π.size + 3 * F.toCNF.length + 2 ∧
            AllBinaryMRC C' ∧
            IsRealGammaCertificate (hpGoodCNF F) (hpGamma0 F) (hpGamma1 F) C' ∧
            2 ^ (hpParamT n₀ - 1) ≤ π.size
  -- Main Hrubeš–Pudlák theorem: `≥ 1 - 2 ^ (-L)` of `KCNF (2*n₀) k m` are unsatisfiable and hard.
  random_kcnf_cp_exp_lb :
    ∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      let badAndSat := @Finset.filter _
        (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
          ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
        (Classical.decPred _) Finset.univ
      2 ^ hpParamL n₀ * badAndSat.card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
        F ∉ badAndSat →
        F.toCNF.Unsatisfiable ∧
        ∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size

/-- Cross-paradigm bridge package connecting Cutting Planes real interpolation to constant-space
`CP` upper bounds (`phpCNF n`), `GGKS` `DAG` lifting, and Stabbing Planes (`SP`). -/
structure CPSpaceLiftingAndStabbingPlanesBridgePackage : Prop where
  -- `CP` refutes `phpCNF n` in polynomial size & `≤ 4` line space vs. `Ω(n²)` `Res` total space.
  cp_const_space_vs_res :
    ∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
        cpLineSpace π_cp ≤ 4 ∧
        cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
      (∀ π_res : ResSpaceProof (phpCNF n), n ^ 2 / 4 ≤ resTotalSpace π_res) ∧
      (∀ π_cfg : ResConfigProof (phpCNF n), n ^ 2 / 4 ≤ π_cfg.totalSpace)
  -- Full Tree-Like & DAG-Like `GGKS` / `KRW` communication-lifting grand atlas.
  communication_lifting : CommunicationLiftingGrandAtlasPackage
  -- `SP` p-simulates `DAG-CP`, bridging Cutting Planes interpolation to Stabbing Planes.
  sp_simulates_dagCP : PSimulates spSystem cuttingPlanesSystem
  -- Exponential split-monotone Stabbing Planes lower bound on `Clique–Coloring`.
  sp_split_clique_coloring :
    ∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitSeparatedTree ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree →
        2 ^ t ≤ 4 * spProofSize π
  -- Unbounded separation of `SP` depth below `CG`-rank on `completeGraph n` Tseitin formulas.
  sp_vs_cg_rank :
    ∀ C : Nat, ∃ n : Nat, 6 ≤ n ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        C * spDepth π_sp < (n / 2 - 2) * (n / 2)

/-- Grand Cutting Planes Real-Interpolation & Random-SAT Atlas unifying all four packages. -/
structure CuttingPlanesRealInterpolationAtlasPackage : Prop where
  interpolation : CPRealInterpolationPackage
  explicitLB : MonotoneRealAndCPExplicitLBPackage
  randomSATLB : HrubesPudlakRandomCNFLBPackage
  bridges : CPSpaceLiftingAndStabbingPlanesBridgePackage

/-- Constructive instantiation of `CPRealInterpolationPackage`. -/
theorem cp_real_interpolation_package : CPRealInterpolationPackage where
  split_interpolant := fun {_ _ _} S hmono π => cp_to_monotone_real_interpolant S hmono π
  clause_selector_unsatCert := fun {_} U sF π => cp_to_clause_selector_unsatCert U sF π
  partitioned_unsatCert := fun {_ _} cnf π => cp_to_monotone_real_unsatCert cnf π
  promise_projection := fun {_ _ _ _ _ _ _} hbin hcert idxMap hmap hdrop =>
    hp_unsatCert_subcnf_projection hbin hcert idxMap hmap hdrop

/-- Constructive instantiation of `MonotoneRealAndCPExplicitLBPackage`. -/
theorem monotone_real_and_cp_explicit_lb_package : MonotoneRealAndCPExplicitLBPackage where
  bms_mrc_lb := fun {_ _} hr hm {_} hsep => monotone_real_circuit_bms_exp_lb hr hm hsep
  bms_cp_lb := fun {_ _} hr hm π => cp_bms_exp_lb hr hm π
  clique_coloring_tight_mrc_lb := fun {_ _} ht hn {_} hsep =>
    monotone_real_circuit_clique_coloring_tight_exp_lb ht hn hsep
  clique_coloring_tight_cp_lb := fun {_ _} ht hn π => cp_clique_coloring_tight_exp_lb ht hn π

/-- Constructive instantiation of `HrubesPudlakRandomCNFLBPackage`. -/
theorem hrubes_pudlak_random_cnf_lb_package : HrubesPudlakRandomCNFLBPackage where
  random_whp_unsat := fun {_ _ _} hn hk hm => random_kcnf_whp_unsat hn hk hm
  random_vs_planted_mrc_lb := fun {_ _ _} hm α hne C hneg =>
    hp_random_vs_planted_monotone_real_lb hm α hne C hneg
  random_vs_planted_quasipoly_lb := fun {_ _ _} hm α hne C hneg hdist =>
    hp_random_vs_planted_quasipoly_size_lb hm α hne C hneg hdist
  gamma_mrc_exp_lb := fun {_} hln {_} hgood {_} hcert => hp_gamma_mrc_exp_lb hln hgood hcert
  goodKCNF_cp_cert_lb := fun {_} hln {_} hgood π => hp_unsatCert_of_goodKCNF hln hgood π
  random_kcnf_cp_exp_lb := fun {_} hln => hrubes_pudlak_random_kcnf_cp_exp_lb hln

/-- Constructive instantiation of `CPSpaceLiftingAndStabbingPlanesBridgePackage`. -/
theorem cp_space_lifting_and_stabbing_planes_bridge_package :
    CPSpaceLiftingAndStabbingPlanesBridgePackage where
  cp_const_space_vs_res := cp_const_line_space_vs_res_quadratic_total_space
  communication_lifting := communication_lifting_grand_atlas
  sp_simulates_dagCP := stabbing_planes_grand_atlas.1
  sp_split_clique_coloring := fun {_ _} ht hn π hsep =>
    stabbing_planes_grand_atlas.2.2.2.2.2.2.2.2.1 ht hn π hsep
  sp_vs_cg_rank := stabbing_planes_grand_atlas.2.2.2.2.2.2.2.2.2.2

/-- **Grand Cutting Planes Real-Interpolation & Random-SAT Atlas
(`cutting_planes_real_interpolation_and_random_sat_atlas`):**
Master Lean 4 unification of:
1. Pudlák (1997) & Hrubeš–Pudlák (2017/2018) `CP` → monotone real circuit feasible
   interpolation (`zPosOnlyInA ∨ zNegOnlyInB`) and global/partitioned `UnsatCert` extraction;
2. Unconditional exponential monotone real-circuit and `CP` lower bounds for Haken–Cook Broken
   Mosquito Screen (`2 ^ Ω(m ^ (1/6))`) and tightened Clique–Coloring
   (`2 ^ Ω((n / log^2 n) ^ (1/6))`);
3. Hrubeš–Pudlák high-probability `2 ^ Ω(n ^ (1 / 8))` Cutting Planes lower bounds for random
   `Θ(log n)`-CNFs (`k = 48 * (Nat.log2 n₀ + 2)`, `m = 4 * n₀ * 2 ^ k`); and
4. Cross-paradigm contrast with constant-line-space `CP` on `phpCNF n`, `GGKS` `DAGRes`-width
   lifting, `TriangleDAG ↔ MonotoneRealCircuit`, and `DAG-CP ≤_p SP`. -/
theorem cutting_planes_real_interpolation_and_random_sat_atlas :
    CuttingPlanesRealInterpolationAtlasPackage where
  interpolation := cp_real_interpolation_package
  explicitLB := monotone_real_and_cp_explicit_lb_package
  randomSATLB := hrubes_pudlak_random_cnf_lb_package
  bridges := cp_space_lifting_and_stabbing_planes_bridge_package

end PNP.CuttingPlanesRealInterpolationAtlas
