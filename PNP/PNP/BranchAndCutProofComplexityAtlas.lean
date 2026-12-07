/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BranchAndCutSlabGeometryCore
import PNP.FGIPRTWStabbingToCuttingPlanesSim
import PNP.FGIPRTWBoundedSPExpLowerBounds
import PNP.StabbingPlanesLowerBounds
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.CuttingPlanesRobustnessAndThresholdAtlas
import PNP.CuttingPlanesFirstOrderDOMAtlas

/-!
# Unified Branch-and-Cut & Stabbing Planes Proof-Complexity Atlas

This capstone atlas synthesizes the complete Fleming–Göös–Impagliazzo–Pitassi–Robere–Tan–Wigderson
(*On the Power and Limitations of Branch and Cut*, *CCC 2021*, LIPIcs vol. 200, Art. 6,
pp. 6:1–6:30, `doi:10.4230/LIPIcs.CCC.2021.6`) and Dadush–Tiwari (*On the Complexity of Branching
Proofs*, *IPCO 2020*, LNCS vol. 12125, pp. 135–149) proof-complexity stack across
`PNP.BranchAndCutSlabGeometryCore`, `PNP.FGIPRTWStabbingToCuttingPlanesSim`, and
`PNP.FGIPRTWBoundedSPExpLowerBounds`, uniting them with the repository's four adjacent
Stabbing Planes and Cutting Planes atlases:

1. **Bounded-Slab Geometry, Branch-and-Cut Semantics, & Choice-Free Conditional `CP`
   (`SlabGeometryAndBranchAndCutPackage`):**
   - Exact integer-slab decomposition (`integer_slab_decomposition`: any query `a · x ≥ b` of
     max coefficient `≤ W` partitions `[0, 1]^n` into `≤ lineqL1Norm q + 1 ≤ 2 * W * n + 1`
     discrete level hyperplanes);
   - Centroid tree balancing (`sp_tree_balance`, `sp_centroid_depth_bound`);
   - Choice-free Branch-and-Cut proof system (`BranchAndCutProof`, `bc_sound`,
     `branchAndCut_equiv_sp_and_sim_cp`: `Branch-and-Cut ≡_p SP` and `DAG-CP ≤_p Branch-and-Cut`);
   - Choice-free conditional Cutting Planes derivation and deduction step
     (`cp_derive_conditional`, `cp_deduction_step`).
2. **Dadush–Tiwari / FGIPRTW Quasipolynomial `SP* ≤_{qp} CP` & Tseitin / `𝔽_2` Upper Bounds
   (`SPToCPSimulationAndTseitinPackage`):**
   - Exact simultaneous heavy-light leaf-balanced and depth-sensitive Branch-and-Cut / `SP*` → `CP`
     compilation (`branchAndCut_to_cp_exact`, `spStar_to_cp_exact`,
     `spStar_quasipoly_simulated_by_cp`, `spStar_depth_simulated_by_cp`,
     `spStar_const_depth_poly_simulated_by_cp`, `cp_quasipoly_simulates_unarySP`);
   - Unconditional quasipolynomial Cutting Planes refutations of all odd-charged bounded-degree
     Tseitin formulas (`cp_tseitin_quasipoly_ub`), 4D grid Tseitin (`cp_gridTseitin_quasipoly_ub`),
     and arbitrary unsatisfiable bounded-width `𝔽_2` parity systems
     (`spStar_refutes_f2_parity_system`, `cp_f2_linear_system_quasipoly_ub`).
3. **Unconditional Exponential `SP*` / `Unary-SP` / `BC*` Lower Bounds & Separation Atlas
   (`BoundedSPExpLBAndSeparationPackage`):**
   - General `CP → SP* / Unary-SP / BC*` exponential lower-bound inversion transfers;
   - Unconditional `2 ^ Ω(n^δ)` refutation-size lower bounds for `SP_W`, `Unary-SP`, and `BC_W` on
     **Clique–Coloring** (`spStar_clique_coloring_exp_lb`, `unarySP_clique_coloring_exp_lb`,
     `bcStar_clique_coloring_exp_lb`, `unarySP_clique_coloring_superpoly`),
     **Broken Mosquito Screen `BMS_m`** (`spStar_bms_exp_lb`, `unarySP_bms_exp_lb`,
     `bcStar_bms_exp_lb`), and **Hrubeš–Pudlák Random `Θ(log n)`-CNFs**
     (`spStar_and_unarySP_random_kcnf_exp_lb`);
   - Strict semi-algebraic separations `DAGRes ⊊_{qp} CP`, `TreeRes ⊊_p Unary-SP ≤_{qp} CP`,
     `Unary-CP ≤_p Unary-SP`, `TreeCP ⊊_p DAG-CP ≤_p SP`, and the settled-vs.-open `SP` boundary
     (`SPBoundaryPackage`).
4. **Cross-Atlas Bridge to Published Stabbing Planes & Cutting Planes Stacks
   (`BranchAndCutCrossAtlasBridgePackage`):**
   - Unites `PNP.StabbingPlanesLowerBounds.stabbing_planes_grand_atlas`,
     `PNP.CuttingPlanesRealInterpolationAtlas.cutting_planes_real_interpolation_and_random_sat_atlas`,
     `PNP.CuttingPlanesRobustnessAndThresholdAtlas.cutting_planes_robustness_and_threshold_atlas`,
     and `PNP.CuttingPlanesFirstOrderDOMAtlas.cutting_planes_first_order_dom_atlas`.

## References

- Noah Fleming, Mika Göös, Russell Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, and
  Avi Wigderson, *On the Power and Limitations of Branch and Cut*, *CCC 2021*, LIPIcs vol. 200,
  Art. 6, pp. 6:1–6:30, 2021 (`doi:10.4230/LIPIcs.CCC.2021.6`).
- Daniel Dadush and Samarth Tiwari, *On the Complexity of Branching Proofs*, *IPCO 2020*, LNCS
  vol. 12125, pp. 135–149, 2020.
- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov, Toniann
  Pitassi, and Robert Robere, *Stabbing planes*, *ITCS 2018* / *J. ACM* 69(5), 2022.
- Samuel R. Buss and Peter Clote, *Cutting planes, connectivity, and threshold logic*, *Arch.
  Math. Logic* 35(1):33–62, 1996.
- Jan Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes proof
  system*, *J. Symbolic Logic* 63(4):1582–1596, 1998.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BranchAndCutProofComplexityAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.BrokenMosquitoScreenRealLB (bmsSplitCNF)
open PNP.HrubesPudlakRandomCNFCPLB
  (KCNF HrubesPudlakGoodKCNF hpParamL hpParamK hpParamM hpParamT)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.ChvatalGomoryRankCore (CGRankAtLeast cnfToPolySystem)
open PNP.ChvatalGomoryRankBounds (allCubeCNF completeGraph completeOddCharge)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.StabbingPlanes
open PNP.TreeCPCommunicationCore (treeCPSystem)
open PNP.DisjunctiveCuttingPlanes (unaryCPWeightSystem)
open PNP.BranchAndCutSlabGeometryCore
open PNP.FGIPRTWStabbingToCuttingPlanesSim
open PNP.FGIPRTWBoundedSPExpLowerBounds
open PNP.CuttingPlanesRealInterpolationAtlas
  (CuttingPlanesRealInterpolationAtlasPackage
   cutting_planes_real_interpolation_and_random_sat_atlas)
open PNP.CuttingPlanesRobustnessAndThresholdAtlas
  (CuttingPlanesRobustnessAndThresholdAtlasPackage
   cutting_planes_robustness_and_threshold_atlas)
open PNP.CuttingPlanesFirstOrderDOMAtlas
  (CuttingPlanesFirstOrderDOMAtlasPackage
   cutting_planes_first_order_dom_atlas)

/-! ## Section 1: Bounded-Slab Geometry, Branch-and-Cut, & Conditional `CP` Package -/

/-- Bundled theorem package for Module 1 (`PNP.BranchAndCutSlabGeometryCore`):
integer-slab level-hyperplane decomposition, centroid tree balancing, choice-free Branch-and-Cut
soundness and equivalence `BC ≡_p SP` / `DAG-CP ≤_p BC`, and choice-free conditional `CP`
implication and deduction elimination. -/
structure SlabGeometryAndBranchAndCutPackage : Prop where
  -- Integer-slab decomposition into `≤ lineqL1Norm q + 1 ≤ 2 * W * n + 1` discrete hyperplanes.
  slab_decomposition :
    ∀ {n W : Nat} (q : CPLineq n), lineqMaxCoeff q ≤ W →
      (slabLevels q).Nodup ∧
      (slabLevels q).length = lineqL1Norm q + 1 ∧
      (slabLevels q).length ≤ 2 * W * n + 1 ∧
      (∀ a : Assignment n, q.lhs a ∈ slabLevels q) ∧
      (∀ a : Assignment n, q.lhs a ∈ slabLevelsBounded n W) ∧
      (∀ a : Assignment n, q.eval a = true ∨ (negSlab q).eval a = true)
  -- Centroid subtree balancing (`L / 3 ≤ u.leaves ≤ 2 * L / 3`).
  tree_balance :
    ∀ {n : Nat} (t : StabbingPlanesTree n), 2 ≤ t.leaves →
      ∃ u : StabbingPlanesTree n,
        IsSPSubtree u t ∧ t.leaves ≤ 3 * u.leaves ∧ 3 * u.leaves ≤ 2 * t.leaves
  -- Choice-free semantic soundness of Branch-and-Cut refutations.
  bc_soundness : ∀ {n : Nat} {cnf : CNF n}, BranchAndCutProof cnf → cnf.Unsatisfiable
  -- Bidirectional polynomial equivalence `BC ≡_p SP` and simulation `DAG-CP ≤_p BC`.
  bc_equiv_sp_and_cp :
    PSimulates branchAndCutSystem spSystem ∧
    PSimulates spSystem branchAndCutSystem ∧
    PSimulates branchAndCutSystem cuttingPlanesSystem
  -- Choice-free conditional `CP` derivation compilation (`≤ 3 * ss.length + 1` steps).
  conditional_cp_deriv :
    ∀ {n : Nat} {cnf : CNF n} (prev : List (CPLineq n)) (q : CPLineq n)
      (idxNegEq : Nat) (_hidx : idxNegEq < prev.length)
      (_hneg : prev.getD idxNegEq (.zero n) = negEq q)
      (ss : List (CPStep n)) (_hv : cpStepsValid cnf (prev ++ [q]) ss = true),
      ∃ st : CondSimState cnf prev q (cpRun (prev ++ [q]) ss),
        st.outSteps.length ≤ 3 * ss.length + 1
  -- Choice-free `CP` deduction step eliminating `q` from a conditional refutation (`≤ 3 * len + 2`).
  deduction_step :
    ∀ {n : Nat} {cnf : CNF n} (prev : List (CPLineq n)) (q : CPLineq n)
      (idxNegEq : Nat) (_hidx : idxNegEq < prev.length)
      (_hneg : prev.getD idxNegEq (.zero n) = negEq q)
      (d : CPDeriv cnf (prev ++ [q]) (cpContraIneq n)),
      ∃ out : CPDeriv cnf prev (negSlab q), out.steps.length ≤ 3 * d.steps.length + 2

/-- Constructive instantiation of `SlabGeometryAndBranchAndCutPackage`. -/
theorem slab_geometry_and_branch_and_cut_package : SlabGeometryAndBranchAndCutPackage where
  slab_decomposition := fun q hW =>
    let h := integer_slab_decomposition q hW
    ⟨h.1, h.2.1, h.2.2.1, fun a => (h.2.2.2.2.2 a).1, fun a => (h.2.2.2.2.2 a).2.1,
     fun a => match (h.2.2.2.2.2 a).2.2 with
       | Or.inl h1 => Or.inl h1.2.1
       | Or.inr h2 => Or.inr h2.2.1⟩
  tree_balance := fun t h2 =>
    let ⟨u, hu1, hu2, hu3, _⟩ := sp_tree_balance t h2
    ⟨u, hu1, hu2, hu3⟩
  bc_soundness := fun π => bc_sound π
  bc_equiv_sp_and_cp := branchAndCut_equiv_sp_and_sim_cp
  conditional_cp_deriv := fun prev q idx hidx hneg ss hv =>
    let r := cp_derive_conditional prev q idx hidx hneg ss hv
    ⟨r.1, r.2⟩
  deduction_step := fun prev q idx hidx hneg d =>
    let r := cp_deduction_step prev q idx hidx hneg d
    ⟨r.1, r.2⟩

/-! ## Section 2: `SP* ≤_{qp} CP` Simulation & Tseitin / `𝔽_2` Upper-Bound Package -/

/-- Bundled theorem package for Module 2 (`PNP.FGIPRTWStabbingToCuttingPlanesSim`):
simultaneous heavy-light / depth-sensitive `BC*` and `SP*` → `CP` simulation, constant-depth
polynomial simulation, `Unary-SP ≤_{qp} CP`, and quasipolynomial `CP` refutations of all
odd-charged bounded-degree Tseitin formulas, 4D grid Tseitin, and general bounded-width
unsatisfiable `𝔽_2` parity systems. -/
structure SPToCPSimulationAndTseitinPackage : Prop where
  -- Exact simultaneous Branch-and-Cut → `CP` compilation (`min branchDepth (log2 leaves)`).
  bc_to_cp_exact :
    ∀ {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) {M : Nat},
      bcQueryL1Max π ≤ M →
      ∃ π_cp : CPProof cnf,
        π_cp.size ≤
          bcSimPotential n M π.tree *
            (3 * (M + 1)) ^ (min (bcBranchDepth π) (Nat.log 2 (bcLeaves π))) + 1
  -- Quasipolynomial simulation of bounded-coefficient `SP_W` by `CP`.
  spStar_qp_sim :
    ∀ {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) {W : Nat},
      spQueryMaxCoeff π ≤ W →
      ∃ π_cp : CPProof cnf,
        π_cp.size ≤
          (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
            (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) + 1 ∧
        π_cp.size ≤
          (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (Nat.log 2 (spLeaves π) + 1)
  -- Sharp depth-`d` simulation `S · (20(Wn + n + 2))^{d + 1}` (polynomial for `d = O(1)`).
  spStar_depth_sim :
    ∀ {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) {W : Nat},
      spQueryMaxCoeff π ≤ W →
      ∃ π_cp : CPProof cnf,
        π_cp.size ≤
          (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
            (3 * (W * n + 1)) ^ (spDepth π) + 1 ∧
        π_cp.size ≤ (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (spDepth π + 1)
  -- Polynomial `CP` simulation of constant-depth unary-weight `SP`.
  spStar_const_depth_poly :
    ∀ (d : Nat) {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf),
      spDepth π ≤ d →
      ∃ π_cp : CPProof cnf,
        π_cp.size ≤ 20 ^ (d + 1) * (spUnarySize π + n + 2) ^ (d + 2)
  -- Quasipolynomial simulation `Unary-SP ≤_{qp} CP` in `CNFProofSystem` form.
  cp_qp_sim_unarySP : QPSimulates cuttingPlanesSystem unarySPSystem
  -- Quasipolynomial `CP` refutations of arbitrary odd-charged bounded-degree Tseitin formulas.
  cp_tseitin_qp :
    ∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      totalCharge G charge = true →
      ∀ D : Nat, (∀ v, (incEdges G v).length ≤ D) →
      let B := 2 * G.numE * D + 6 * G.numE + 4 * D + 8
      let L := (2 * G.numE + 1) ^ (Nat.log 2 (G.numV + 1) + 2) * 2 ^ D
      let T := (G.numE + 1) * (Nat.log 2 (G.numV + 1) + 2) + D
      let U := (2 * L) * ((T + 1) * (3 * (B + 1) + 1) + 2 * B + 2)
      ∃ π_cp : CPProof (tseitinCNF G charge),
        π_cp.size ≤
          (3 * U + (17 * (U + 1) + 3 * G.numE + 13) * L) *
            (3 * (U + 1)) ^ (Nat.log 2 L) + 1 ∧
        π_cp.size ≤ qpBound 4 (U + cnfSize (tseitinCNF G charge) + G.numE)
  -- Explicit `2 ^ (6000000 * (t + 1) ^ 4)` `CP` upper bound on 4D grid Tseitin (`m = 64 * 2^t`).
  cp_gridTseitin_qp :
    ∀ (t : Nat) (_ht : 1 ≤ t),
      let m := 64 * 2 ^ t
      have hm : 2 ≤ m := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
      ∃ π_cp : CPProof (gridTseitinCNF m hm),
        π_cp.size + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2 ≤
          2 ^ (6000000 * (t + 1) ^ 4)
  -- Quasipolynomial `CP` refutations of arbitrary unsatisfiable bounded-width `𝔽_2` parity systems.
  cp_f2_linear_system_qp :
    ∀ {n D : Nat} (eqs S : List (F2ParityEq n)),
      (∀ e ∈ S, e ∈ eqs) →
      (∀ e ∈ eqs, e.vars.length ≤ D) →
      (∀ v : Fin n, eqVarCount S v % 2 = 0) →
      eqTrueCount S % 2 = 1 →
      let k := S.length
      let M := max 1 (k * D)
      let L := (k * D + 1) ^ (Nat.log 2 (k + 1) + 2) * 2 ^ D
      let dp := (Nat.log 2 (k + 1) + 2) * (Nat.log 2 (k * D + 1) + 1) + D
      ∃ π_cp : CPProof (f2ParityCNF eqs),
        ∃ π_sp : StabbingPlanesProof (f2ParityCNF eqs),
          spLeaves π_sp ≤ L ∧
          spDepth π_sp ≤ dp ∧
          spQueryL1Max π_sp ≤ M ∧
          π_cp.size ≤
            (3 * π_sp.tree.totalFarkasTerms + (17 * (M + 1) + 3 * n + 13) * L) *
              (3 * (M + 1)) ^ (min dp (Nat.log 2 L)) + 1

/-- Constructive instantiation of `SPToCPSimulationAndTseitinPackage`. -/
theorem sp_to_cp_simulation_and_tseitin_package : SPToCPSimulationAndTseitinPackage where
  bc_to_cp_exact := fun {_ _} π {_} hM => branchAndCut_to_cp_exact π hM
  spStar_qp_sim := fun {_ _} π {_} hW => spStar_quasipoly_simulated_by_cp π hW
  spStar_depth_sim := fun {_ _} π {_} hW => spStar_depth_simulated_by_cp π hW
  spStar_const_depth_poly := fun d {_ _} π hd => spStar_const_depth_poly_simulated_by_cp d π hd
  cp_qp_sim_unarySP := cp_quasipoly_simulates_unarySP
  cp_tseitin_qp := fun G charge hodd D hdeg => cp_tseitin_quasipoly_ub G charge hodd D hdeg
  cp_gridTseitin_qp := fun t ht => cp_gridTseitin_quasipoly_ub t ht
  cp_f2_linear_system_qp := fun {_ _} eqs S hsub hdeg heven hodd =>
    cp_f2_linear_system_quasipoly_ub eqs S hsub hdeg heven hodd

/-! ## Section 3: Unconditional Exponential `SP*` / `Unary-SP` Lower Bounds & Separations Package -/

/-- Bundled theorem package for Module 3 (`PNP.FGIPRTWBoundedSPExpLowerBounds`):
unconditional exponential lower bounds for `SP_W`, `Unary-SP`, and `BC_W` on `Clique–Coloring`,
`BMS_m`, and random `Θ(log n)`-CNFs, together with the strict separation atlas
`DAGRes ⊊_{qp} CP`, `TreeRes ⊊_p Unary-SP ≤_{qp} CP`, and the settled-vs.-open `SP` boundary. -/
structure BoundedSPExpLBAndSeparationPackage : Prop where
  -- Exponential `SP_W`, `Unary-SP`, and `BC_W` lower bounds on `Clique–Coloring`.
  clique_coloring_lbs :
    (∀ {t n W : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        spQueryMaxCoeff π ≤ W →
        let N := ccVarCount n (t ^ 2 + 1)
        2 ^ (t / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ spProofSize π + 2 ∧
        2 ^ (t - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (spDepth π + 1) - 1) ≤
          spProofSize π + 2) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (Nat.sqrt t - 2) ≤ 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2)) ∧
    (∀ {t n W : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : BranchAndCutProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        bcQueryMaxCoeff π ≤ W →
        let N := ccVarCount n (t ^ 2 + 1)
        2 ^ (t / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ bcProofSize π + 2 ∧
        2 ^ (t - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤
          bcProofSize π + 2) ∧
    (∀ A d : Nat, ∃ n k : Nat, k ≤ n ∧
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < spUnarySize π)
  -- Exponential `SP_W`, `Unary-SP`, and `BC_W` lower bounds on Broken Mosquito Screen `BMS_m`.
  bms_lbs :
    (∀ {m r W : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : StabbingPlanesProof (bmsSplitCNF m).toCNF, spQueryMaxCoeff π ≤ W →
        let N := bmsVarCount m
        2 ^ (r / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ spProofSize π + 2 ∧
        2 ^ (r - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (spDepth π + 1) - 1) ≤
          spProofSize π + 2) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : StabbingPlanesProof (bmsSplitCNF m).toCNF,
        2 ^ (Nat.sqrt r - 2) ≤ 20 * (spUnarySize π + bmsVarCount m + 2)) ∧
    (∀ {m r W : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : BranchAndCutProof (bmsSplitCNF m).toCNF, bcQueryMaxCoeff π ≤ W →
        let N := bmsVarCount m
        2 ^ (r / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ bcProofSize π + 2 ∧
        2 ^ (r - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤
          bcProofSize π + 2)
  -- High-probability exponential `SP_W`, `Unary-SP`, and `BC_W` lower bounds on random `Θ(log n)`-CNFs.
  random_kcnf_lbs :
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
        (∀ (W : Nat) (π : StabbingPlanesProof F.toCNF), spQueryMaxCoeff π ≤ W →
          2 ^ ((hpParamT n₀ - 1) / (Nat.log 2 (20 * (W * (n₀ + n₀) + (n₀ + n₀) + 2)) + 2) - 1) ≤
            spProofSize π + 2) ∧
        (∀ π : StabbingPlanesProof F.toCNF,
          2 ^ (Nat.sqrt (hpParamT n₀ - 1) - 2) ≤ 20 * (spUnarySize π + (n₀ + n₀) + 2)) ∧
        (∀ (W : Nat) (π : BranchAndCutProof F.toCNF), bcQueryMaxCoeff π ≤ W →
          2 ^ ((hpParamT n₀ - 1) / (Nat.log 2 (20 * (W * (n₀ + n₀) + (n₀ + n₀) + 2)) + 2) - 1) ≤
            bcProofSize π + 2)
  -- Strict quasipolynomial separation `DAGRes ⊊_{qp} CP` (both 4D grid Tseitin & `PHP_n` witnesses).
  dagRes_strict_qp_below_cp :
    PSimulates cuttingPlanesSystem dagResSystem ∧
    QPSimulates cuttingPlanesSystem dagResSystem ∧
    ¬ QPSimulates dagResSystem cuttingPlanesSystem ∧
    (∀ (t : Nat) (_ht : 1 ≤ t),
      let m := 64 * 2 ^ t
      have hm : 2 ≤ m := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
      (∃ π_cp : CPProof (gridTseitinCNF m hm),
        π_cp.size + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2 ≤
          2 ^ (6000000 * (t + 1) ^ 4)) ∧
      (∀ π_dag : DAGResProof (gridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ π_dag.size)) ∧
    (∀ n : Nat,
      (∃ π_cp : CPProof (phpCNF n), π_cp.size ≤ 3 * (n + 1) ^ 3) ∧
      (4 ^ 125 ≤ n → ∀ π_dag : DAGResProof (phpCNF n),
        2 ^ (natRoot 125 n) ≤
          (π_dag.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1))
  -- Strict separation chain `TreeRes ⊊_p Unary-SP ≤_{qp} CP`, `Unary-CP ≤_p Unary-SP`, `TreeCP ⊊_p SP`.
  treeRes_spStar_cp_chain :
    (PSimulates unarySPSystem treeResSystem ∧ ¬ QPSimulates treeResSystem unarySPSystem ∧
      ¬ PSimulates treeResSystem unarySPSystem) ∧
    (PSimulates unarySPSystem unaryCPWeightSystem ∧ QPSimulates cuttingPlanesSystem unarySPSystem) ∧
    (PSimulates spSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem spSystem)
  -- Settled hierarchy vs. open bounded/unbounded `SP` frontier.
  sp_boundary : SPBoundaryPackage

/-- Constructive instantiation of `BoundedSPExpLBAndSeparationPackage`. -/
theorem bounded_sp_exp_lb_and_separation_package : BoundedSPExpLBAndSeparationPackage where
  clique_coloring_lbs :=
    ⟨fun ht hn π hW => spStar_clique_coloring_exp_lb ht hn π hW,
     fun ht hn π => unarySP_clique_coloring_exp_lb ht hn π,
     fun ht hn π hW => bcStar_clique_coloring_exp_lb ht hn π hW,
     unarySP_clique_coloring_superpoly⟩
  bms_lbs :=
    ⟨fun hr hm π hW => spStar_bms_exp_lb hr hm π hW,
     fun hr hm π => unarySP_bms_exp_lb hr hm π,
     fun hr hm π hW => bcStar_bms_exp_lb hr hm π hW⟩
  random_kcnf_lbs := fun hln => spStar_and_unarySP_random_kcnf_exp_lb hln
  dagRes_strict_qp_below_cp := dagRes_strictly_qp_dominated_by_cp
  treeRes_spStar_cp_chain :=
    ⟨treeRes_lt_p_spStar_le_qp_cp.1, treeRes_lt_p_spStar_le_qp_cp.2.1,
     treeRes_lt_p_spStar_le_qp_cp.2.2.1⟩
  sp_boundary := sp_boundary_package

/-! ## Section 4: Cross-Atlas Bridge & Master Branch-and-Cut Proof-Complexity Atlas -/

/-- Bundled cross-atlas bridge uniting the four published Stabbing Planes and Cutting Planes
capstones in `PNP.*`. -/
structure BranchAndCutCrossAtlasBridgePackage : Prop where
  -- Published Stabbing Planes grand atlas: split-monotone `Clique–Coloring`, tight `n - 1` `SP`
  -- depth lower bound on `allCubeCNF n`, and unbounded `SP`-depth vs. `CG`-rank separation.
  sp_depth_and_cg_rank :
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitSeparatedTree ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree →
        2 ^ t ≤ 4 * spProofSize π) ∧
    (∀ {n : Nat}, 2 ≤ n →
      (∀ π : StabbingPlanesProof (allCubeCNF n),
        2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π) ∧
      (∃ π : StabbingPlanesProof (allCubeCNF n),
        spDepth π = n - 1 ∧ spLeaves π = 2 ^ (n - 1))) ∧
    (∀ C : Nat, ∃ n : Nat, 6 ≤ n ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        C * spDepth π_sp < (n / 2 - 2) * (n / 2))
  -- Published Pudlák / Haken–Cook / Hrubeš–Pudlák real-interpolation & random-SAT atlas.
  cp_real_interpolation_atlas : CuttingPlanesRealInterpolationAtlasPackage
  -- Published Buss–Clote fixed-divisor robustness (`CP_q ≡_p CP`), `STCONN`, & `PTK` / `R(CP)` atlas.
  cp_robustness_and_threshold_atlas : CuttingPlanesRobustnessAndThresholdAtlasPackage
  -- Published Krajíček first-order Discretely Ordered Modules (`DOM =_p CP`) atlas.
  cp_first_order_dom_atlas : CuttingPlanesFirstOrderDOMAtlasPackage

/-- Constructive instantiation of `BranchAndCutCrossAtlasBridgePackage`. -/
theorem branch_and_cut_cross_atlas_bridge_package : BranchAndCutCrossAtlasBridgePackage where
  sp_depth_and_cg_rank :=
    ⟨stabbing_planes_grand_atlas.2.2.2.2.2.2.2.2.1,
     stabbing_planes_grand_atlas.2.2.2.2.2.2.2.2.2.1,
     stabbing_planes_grand_atlas.2.2.2.2.2.2.2.2.2.2⟩
  cp_real_interpolation_atlas := cutting_planes_real_interpolation_and_random_sat_atlas
  cp_robustness_and_threshold_atlas := cutting_planes_robustness_and_threshold_atlas
  cp_first_order_dom_atlas := cutting_planes_first_order_dom_atlas

/-- **Master Branch-and-Cut & Stabbing Planes Proof-Complexity Atlas Package
(`BranchAndCutProofComplexityAtlasPackage`):**
Unifies all four pillars: slab geometry & choice-free conditional `CP`, Dadush–Tiwari / FGIPRTW
`SP* ≤_{qp} CP` & Tseitin/`𝔽_2` quasipolynomial `CP` upper bounds, unconditional exponential
`SP*` / `Unary-SP` / `BC*` lower bounds & strict semi-algebraic separations, and all four published
Stabbing Planes / Cutting Planes neighbour atlases. -/
structure BranchAndCutProofComplexityAtlasPackage : Prop where
  -- Bounded-slab decomposition, centroid tree balance, Branch-and-Cut, & conditional `CP`.
  slabGeometryAndBC : SlabGeometryAndBranchAndCutPackage
  -- Dadush–Tiwari / FGIPRTW `SP* ≤_{qp} CP`, depth-`d` `CP` sim, & Tseitin / `𝔽_2` `CP` UBs.
  spToCPSimAndTseitin : SPToCPSimulationAndTseitinPackage
  -- Unconditional `2 ^ Ω(n^δ)` `SP*` / `Unary-SP` / `BC*` LBs, strict separations, & `SP` boundary.
  boundedSPExpLBsAndSeps : BoundedSPExpLBAndSeparationPackage
  -- Bridges to published Stabbing Planes, Real Interpolation, Robustness, & First-Order `DOM` atlases.
  crossAtlasBridges : BranchAndCutCrossAtlasBridgePackage

/-- **Grand Branch-and-Cut & Stabbing Planes Proof-Complexity Atlas
(`branch_and_cut_proof_complexity_atlas`):**
Constructive instantiation of `BranchAndCutProofComplexityAtlasPackage`. -/
theorem branch_and_cut_proof_complexity_atlas : BranchAndCutProofComplexityAtlasPackage where
  slabGeometryAndBC := slab_geometry_and_branch_and_cut_package
  spToCPSimAndTseitin := sp_to_cp_simulation_and_tseitin_package
  boundedSPExpLBsAndSeps := bounded_sp_exp_lb_and_separation_package
  crossAtlasBridges := branch_and_cut_cross_atlas_bridge_package

/-- **Headline Branch-and-Cut & Stabbing Planes Summary (`branch_and_cut_headline_summary`):**
Flat projection of the seven headline theorems across M1–M3:
1. Bidirectional `BC ≡_p SP` and `DAG-CP ≤_p BC`;
2. `Unary-SP ≤_{qp} CP` (`QPSimulates cuttingPlanesSystem unarySPSystem`);
3. Quasipolynomial `CP` upper bound on 4D grid Tseitin (`2 ^ (6000000 * (t + 1) ^ 4)`);
4. Unconditional `2 ^ Ω((n / log² n) ^ (1 / 12))` `Unary-SP` lower bound on `Clique–Coloring`;
5. Unconditional `2 ^ Ω(m ^ (1 / 12))` `Unary-SP` lower bound on Broken Mosquito Screen `BMS_m`;
6. High-probability `2 ^ Ω(n ^ (1 / 16))` `Unary-SP` lower bound on random `Θ(log n)`-CNFs;
7. Strict separations `DAGRes ⊊_{qp} CP` and `TreeRes ⊊_p Unary-SP ≤_{qp} CP` alongside
   `TreeCP ⊊_p DAG-CP ≤_p SP`. -/
theorem branch_and_cut_headline_summary :
    (PSimulates branchAndCutSystem spSystem ∧
     PSimulates spSystem branchAndCutSystem ∧
     PSimulates branchAndCutSystem cuttingPlanesSystem) ∧
    QPSimulates cuttingPlanesSystem unarySPSystem ∧
    (∀ (t : Nat) (_ht : 1 ≤ t),
      let m := 64 * 2 ^ t
      have hm : 2 ≤ m := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
      ∃ π_cp : CPProof (gridTseitinCNF m hm),
        π_cp.size + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2 ≤
          2 ^ (6000000 * (t + 1) ^ 4)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (Nat.sqrt t - 2) ≤ 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2)) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : StabbingPlanesProof (bmsSplitCNF m).toCNF,
        2 ^ (Nat.sqrt r - 2) ≤ 20 * (spUnarySize π + bmsVarCount m + 2)) ∧
    (∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      let badAndSat := @Finset.filter _
        (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
          ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
        (Classical.decPred _) Finset.univ
      2 ^ hpParamL n₀ * badAndSat.card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
        F ∉ badAndSat →
        F.toCNF.Unsatisfiable ∧
        ∀ π : StabbingPlanesProof F.toCNF,
          2 ^ (Nat.sqrt (hpParamT n₀ - 1) - 2) ≤ 20 * (spUnarySize π + (n₀ + n₀) + 2)) ∧
    ((PSimulates cuttingPlanesSystem dagResSystem ∧
      ¬ QPSimulates dagResSystem cuttingPlanesSystem) ∧
     (PSimulates unarySPSystem treeResSystem ∧
      ¬ QPSimulates treeResSystem unarySPSystem) ∧
     (PSimulates spSystem treeCPSystem ∧
      ¬ PSimulates treeCPSystem spSystem)) := by
  let A := branch_and_cut_proof_complexity_atlas
  refine ⟨A.slabGeometryAndBC.bc_equiv_sp_and_cp,
    A.spToCPSimAndTseitin.cp_qp_sim_unarySP,
    A.spToCPSimAndTseitin.cp_gridTseitin_qp,
    A.boundedSPExpLBsAndSeps.clique_coloring_lbs.2.1,
    A.boundedSPExpLBsAndSeps.bms_lbs.2.1,
    fun {n₀} hln => ?_,
    ⟨⟨A.boundedSPExpLBsAndSeps.dagRes_strict_qp_below_cp.1,
      A.boundedSPExpLBsAndSeps.dagRes_strict_qp_below_cp.2.2.1⟩,
     ⟨A.boundedSPExpLBsAndSeps.treeRes_spStar_cp_chain.1.1,
      A.boundedSPExpLBsAndSeps.treeRes_spStar_cp_chain.1.2.1⟩,
     A.boundedSPExpLBsAndSeps.treeRes_spStar_cp_chain.2.2⟩⟩
  obtain ⟨hcard, hgood⟩ := A.boundedSPExpLBsAndSeps.random_kcnf_lbs hln
  exact ⟨hcard, fun F hF => let h := hgood F hF; ⟨h.1, h.2.2.1⟩⟩

end PNP.BranchAndCutProofComplexityAtlas
