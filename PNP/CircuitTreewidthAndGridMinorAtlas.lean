/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeaklySkewAndABPEquivCore
import PNP.MultDisjointCircuitEquivCore
import PNP.TreewidthPermanentAndPlanarMatchCore
import PNP.PlanarMatchingsAndABPDualityCore
import PNP.PlanarBipartiteMatchingsCore
import PNP.HexPlanarABPPathsTheoremCore
import PNP.BoundedTreewidthCircuitBalancingTheorem
import PNP.GraphBranchWidthAndTreeWidthCore
import PNP.CanonicalGraphWidthFamilies
import PNP.VSBRMainTheorem
import PNP.MonotoneAlgebraicCore
import PNP.ValiantPermanentAssembly
import PNP.BerkowitzNC2DeterminantCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Circuit Treewidth, Algebraic Complexity Equivalences, & Grid-Minor Synthesis Atlas

This top-level atlas unifies bounded-width graph/grid-minor foundations with algebraic and
Boolean circuit-treewidth equivalences, depth-balancing reductions, monotone homomorphism
hierarchies, and formal complexity barrier synthesis (zero direct Mathlib imports; strict
isolation of `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the final
Peano/barriers capstone):

1. **Weakly-Skew, Multiplicatively Disjoint, & ABP Equivalences (`PNP.WeaklySkewAndABPEquivCore`,
   `PNP.MultDisjointCircuitEquivCore`):**
   - Malod–Portier (*J. Complexity* 24(1):16–32, 2008, `doi:10.1016/j.jco.2006.09.006`) and
     Allender–Jiao–Mahajan–Vinay (*Theor. Comput. Sci.* 209(1–2):47–86, 1998,
     `doi:10.1016/S0304-3975(97)00227-2`): `VP_{ws} = VBP` (`inVPws_iff_inVBP`),
     `VP_{md} = VP` (`inVPmd_iff_inVP`), `VF ⊆ VBP ⊆ VP`, and `vpmd_log_depth_reduction`.
2. **Bounded-Treewidth Permanent & Planar Bipartite Perfect Matching Duality
   (`PNP.TreewidthPermanentAndPlanarMatchCore`, `PNP.PlanarMatchingsAndABPDualityCore`,
   `PNP.PlanarBipartiteMatchingsCore`, `PNP.HexPlanarABPPathsTheoremCore`):**
   - Flarup–Koiran–Lyaudet (*WG '07*, `doi:10.1007/978-3-540-77120-3_13`; *Theory Comput. Syst.*
     46(3):527–548, 2010, `doi:10.1007/s00224-009-9241-3`): tridiagonal `perm(T_n) = F_{n+1}`,
     `tw(T_n) = 1`, explicit `7 × 7` formula-witness matrix (`(71, 9, 32)`), and the full
     bidirectional equivalence `VF = per(tw ≤ 2)` (`inVF_iff_boundedTwTwoPerm`).
   - Mahajan–Vinay (`'97`) & Mahajan–Rao (*Comput. Complex.* 22(1):75–121, 2013,
     `doi:10.1007/s00037-011-0024-2`): `DET ∈ VBP` (`detFamily_inVBP`, `-78` witness) and signed
     planar bipartite perfect matchings `SPM(planar) ≡ VBP` (`inVBP_iff_inSPMPlanar`).
3. **Bounded-Treewidth Circuit Balancing & Monotone Homomorphism Separations
   (`PNP.BoundedTreewidthCircuitBalancingTheorem`):**
   - Jansen–Sarma (*MFCS '10*, `doi:10.1007/978-3-642-13182-0_21`; *Theory Comput. Syst.*
     55(1):1–25, 2014, `doi:10.1007/s00224-013-9519-3`): `SC^0[tw = O(1)] ⊆ NC^1`
     (`sc0_boundedTw_subset_nc1`) and `VP_{md}` depth balancing (`vpmd_depth_balancing_companion`).
   - Komarath–Pandey–Rahul (*Algorithmica* 85(8):2429–2450, 2023,
     `doi:10.1007/s00453-023-01108-0`): unconditional monotone algebraic homomorphism hierarchy
     `mVF ⊊ mVBP ⊊ mVP ⊆ VP` (`kpr_monotone_hierarchy_separations`), `homK3_traceCube` (`8088 / 6`),
     and the syntactic-treewidth non-transfer scope guard (`syntactic_tw_non_transfer_guard`).
4. **Live Graph-Width, Grid-Minor, `VSBR`, Valiant, Berkowitz, & Barrier Bridges:**
   - Graph width & grid minors (`PNP.GraphBranchWidthAndTreeWidthCore`,
     `PNP.CanonicalGraphWidthFamilies`; Chekuri–Chuzhoy *J. ACM* 63(5):40, 2016,
     `doi:10.1145/2820609`; Chuzhoy–Tan *JCTB* 146:219–265, 2021,
     `doi:10.1016/j.jctb.2020.09.010`).
   - `VSBR` log-depth reduction (`PNP.VSBRMainTheorem`), monotone lower-bound transfer
     (`PNP.MonotoneAlgebraicCore`), Valiant permanent counting (`PNP.ValiantPermanentAssembly`),
     `DET_{𝔽₂} ∈ NC²` (`PNP.BerkowitzNC2DeterminantCore`), Five-Barriers Boolean × Algebraic
     synthesis (`PNP.AlgebraicNaturalProofsBarrier`), and Peano barriers (`PNP.NaturalProofsBarrier`,
     `PNP.GrandBarrierSynthesis`).

We credit the public Lean 4 formalizations in
`https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.CircuitTreewidthAndGridMinorAtlas

/-! ## Section 1: Graph Treewidth, Branchwidth, Carvingwidth, & Grid-Minor Bridges -/

/-- **Pillar 1 — Graph Width & Grid-Minor Pillar (`circuitTreewidth_widthAndGridMinor_bridge`):**
Unifies exact `m × m` grid treewidth/branchwidth bounds (`grid2Graph_tw_exact`,
`grid2Graph_bw_bounds`), the carving-width vs. branchwidth sandwich (`bw_cw_sandwich`),
canonical `grid3Graph` treewidth upper bound & edge-expansion (`grid3Graph_tw_le`,
`grid3_expansion`), and exact treewidth bounds on paths, forests, and cycles. -/
theorem circuitTreewidth_widthAndGridMinor_bridge :
    (∀ m : Nat, 2 ≤ m →
      PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.grid2Graph m)) = m) ∧
    (∀ m : Nat, 2 ≤ m →
      2 * (m + 1) ≤ 3 * PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.grid2Graph m)) ∧
      PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.grid2Graph m)) ≤ m + 1) ∧
    (∀ (G : PNP.DAGResolutionWidthSize.TseitinGraph) {Δ : Nat},
      PNP.GraphBranchWidthAndTreeWidthCore.TseitinHasMaxDeg G Δ →
      PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph G) ≤
        PNP.GraphBranchWidthAndTreeWidthCore.carvingWidth G ∧
      PNP.GraphBranchWidthAndTreeWidthCore.carvingWidth G ≤
        Δ * max 1 (PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph G))) ∧
    (∀ m : Nat,
      PNP.GraphBranchWidthAndTreeWidthCore.HasTreeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.grid3Graph m)) (m * m)) ∧
    (∀ (m : Nat) (S : List (Fin (PNP.CanonicalGraphWidthFamilies.grid3Graph m).numV)),
      S.Nodup →
      m * m * m / 3 ≤ S.length →
      S.length ≤ 2 * (m * m * m) / 3 →
      (m * m) / 9 ≤ (PNP.DAGResolutionWidthSize.cutEdges
        (PNP.CanonicalGraphWidthFamilies.grid3Graph m) S).length) ∧
    (∀ n : Nat, 2 ≤ n →
      PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.pathGraph n)) = 1) ∧
    (∀ G : PNP.DAGResolutionWidthSize.TseitinGraph,
      PNP.CanonicalGraphWidthFamilies.IsAcyclicGraph G →
      PNP.GraphBranchWidthAndTreeWidthCore.HasTreeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph G) 1) ∧
    (∀ n : Nat,
      PNP.GraphBranchWidthAndTreeWidthCore.HasTreeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.cycleGraph n)) 2) :=
  ⟨PNP.CanonicalGraphWidthFamilies.grid2Graph_tw_exact,
   PNP.CanonicalGraphWidthFamilies.grid2Graph_bw_bounds,
   fun G _ hdeg => PNP.GraphBranchWidthAndTreeWidthCore.bw_cw_sandwich G hdeg,
   PNP.CanonicalGraphWidthFamilies.grid3Graph_tw_le,
   PNP.CanonicalGraphWidthFamilies.grid3_expansion,
   PNP.CanonicalGraphWidthFamilies.pathGraph_tw_exact,
   fun _ h => PNP.CanonicalGraphWidthFamilies.forest_tw_le_one h,
   PNP.CanonicalGraphWidthFamilies.cycleGraph_tw_le_two⟩

/-! ## Section 2: Algebraic Circuit Classes, Bounded-Treewidth Permanents, & Planar Matchings -/

/-- **Pillar 2 — Algebraic Treewidth & Planar Matching Equivalences
(`circuitTreewidth_algebraicEquiv_bridge`):**
Over every commutative ring `R : Type`, establishes `VP_{ws} = VBP`, `VP_{md} = VP`,
`VF ⊆ VBP ⊆ VP`, `VF = per(tw ≤ 2)` (`FKL '07/'10`), `DET ∈ VBP` (`Mahajan–Vinay '97`),
`SPM(planar) ≡ VBP` (`Mahajan–Rao '13`), tridiagonal `tw = 1` Fibonacci permanents, and the
explicit `7 × 7` witness `(x₀ + x₁)(x₂ + x₃) + x₄`. -/
theorem circuitTreewidth_algebraicEquiv_bridge (R : Type) [CommRing R] :
    (∀ P : PNP.IdealProofSystem.PolyFamily R,
      PNP.WeaklySkewAndABPEquivCore.InVPws R P ↔
        PNP.WeaklySkewAndABPEquivCore.InVBP R P) ∧
    (∀ P : PNP.IdealProofSystem.PolyFamily R,
      PNP.WeaklySkewAndABPEquivCore.InVPmd R P ↔
        PNP.IdealProofSystem.InVP R P) ∧
    (∀ P : PNP.IdealProofSystem.PolyFamily R,
      PNP.WeaklySkewAndABPEquivCore.InVF R P →
        PNP.WeaklySkewAndABPEquivCore.InVBP R P) ∧
    (∀ P : PNP.IdealProofSystem.PolyFamily R,
      PNP.WeaklySkewAndABPEquivCore.InVBP R P →
        PNP.IdealProofSystem.InVP R P) ∧
    (∀ P : PNP.IdealProofSystem.PolyFamily R,
      PNP.WeaklySkewAndABPEquivCore.InVF R P ↔
        PNP.TreewidthPermanentAndPlanarMatchCore.HasBoundedTwPermFamily R 2 P) ∧
    PNP.WeaklySkewAndABPEquivCore.InVBP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
    (∀ P : PNP.IdealProofSystem.PolyFamily R,
      PNP.PlanarBipartiteMatchingsCore.InSPMPlanar R P ↔
        PNP.WeaklySkewAndABPEquivCore.InVBP R P) ∧
    (∀ n : Nat, 2 ≤ n →
      PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.TreewidthPermanentAndPlanarMatchCore.matSupportGraph
            (PNP.TreewidthPermanentAndPlanarMatchCore.tridiagOnes n))) = 1) ∧
    (∀ n : Nat,
      PNP.ValiantPermanentSelfReduce.permMat n
        (PNP.TreewidthPermanentAndPlanarMatchCore.tridiagOnes n) =
        (PNP.TreewidthPermanentAndPlanarMatchCore.fibSeq (n + 1) : Int)) ∧
    (∀ x : Fin 5 → R,
      PNP.ValiantPermanentSelfReduce.permMat 7
        (PNP.TreewidthPermanentAndPlanarMatchCore.fkl7WitnessMat x) =
        (x 0 + x 1) * (x 2 + x 3) + x 4) :=
  ⟨PNP.WeaklySkewAndABPEquivCore.inVPws_iff_inVBP R,
   PNP.MultDisjointCircuitEquivCore.inVPmd_iff_inVP R,
   fun _ h => PNP.WeaklySkewAndABPEquivCore.inVF_subset_inVBP h,
   fun _ h => PNP.WeaklySkewAndABPEquivCore.inVBP_subset_inVP h,
   PNP.PlanarMatchingsAndABPDualityCore.inVF_iff_boundedTwTwoPerm (R := R),
   PNP.PlanarBipartiteMatchingsCore.detFamily_inVBP R,
   @PNP.HexPlanarABPPathsTheoremCore.inVBP_iff_inSPMPlanar R _,
   PNP.TreewidthPermanentAndPlanarMatchCore.tridiagOnes_tw_exact,
   PNP.TreewidthPermanentAndPlanarMatchCore.tridiagOnes_perm_eq_fib,
   fun x => PNP.TreewidthPermanentAndPlanarMatchCore.fkl7WitnessMat_perm_eq x⟩

/-! ## Section 3: VSBR Depth Reduction, Valiant Permanent Assembly, & `DET_{𝔽₂} ∈ NC²` -/

/-- **Pillar 3 — `VSBR`, Valiant Permanent Counting, & Berkowitz `NC²` Bridges
(`circuitTreewidth_vsbrValiantBerkowitz_bridge`):**
Connects `VSBR` log-depth balancing (`vsbr_log_depth_reduction`, `vpmd_log_depth_reduction`),
Valiant formula/#SAT permanent counting (`valiant_formula_perm_eq`, `valiant_formula_unsat_iff`,
`valiant_circuit_mod2Pow_exact`), and `DET_{𝔽₂} ∈ NC²` (`detF2_in_NC2`). -/
theorem circuitTreewidth_vsbrValiantBerkowitz_bridge :
    (∀ (F : Type) [CommSemiring F] (n : Nat)
        (C : PNP.VSBRDepthReduction.HomogArithDAG F n),
      C.WellFormed = true →
      let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
        (PNP.VSBRMainTheorem.vsbrCompile C)
      D.WellFormed ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤
        3 * PNP.VSBRDepthReduction.ceilLog2 C.degree + 1 ∧
      D.toMvPoly = C.toMvPoly) ∧
    (∀ (R : Type) [CommRing R] (n : Nat)
        (C : PNP.AlgebraicNaturalProofsCore.ArithDAG R n),
      PNP.WeaklySkewAndABPEquivCore.dagIsMultDisjoint C = true →
      ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
      let H := PNP.VSBRDepthReduction.strassenHomogenizeAt C d d
      let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
        (PNP.VSBRMainTheorem.vsbrCompile H)
      D.WellFormed ∧ C.degree ≤ C.size ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤
        3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
      D.toMvPoly = C.toMvPoly) ∧
    (∀ (n : Nat) (f : PNP.FiniteSearch.Formula n),
      PNP.ValiantPermanentSelfReduce.permMat
        (PNP.ValiantPermanentAssembly.valiantDim
          (PNP.ValiantPermanentSelfReduce.formula3CNFVars f)
          (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length)
        (PNP.ValiantPermanentAssembly.valiantMatrix
          (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)) =
        (4 : Int) ^ (3 * (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length) *
          (((PNP.IdealProofSystem.allAssignments n).filter fun a => f.eval a).length : Int)) ∧
    (∀ (n : Nat) (f : PNP.FiniteSearch.Formula n),
      ¬ PNP.FiniteSearch.Satisfiable f ↔
        PNP.ValiantPermanentSelfReduce.permMat
          (PNP.ValiantPermanentAssembly.valiantDim
            (PNP.ValiantPermanentSelfReduce.formula3CNFVars f)
            (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length)
          (PNP.ValiantPermanentAssembly.valiantMatrix
            (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)) = (0 : Int)) ∧
    (∀ (pit : PNP.SchwartzZippelPIT.WhiteBoxPIT Int) (n : Nat)
        (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n)
        (C : (k : Nat) → PNP.IdealProofSystem.AlgCircuit Int (k * k)),
      (pit.decideZero (PNP.ValiantPermanentSelfReduce.permBaseDiff (C 1)) = true ∧
        ∀ k : Nat, 1 ≤ k →
          k < PNP.ValiantPermanentAssembly.valiantDim n Φ.length →
          pit.decideZero (PNP.ValiantPermanentSelfReduce.permStepDiff k (C k) (C (k + 1))) = true) →
      let N := PNP.ValiantPermanentAssembly.valiantDim n Φ.length
      let M : Nat := 2 ^ (N * N + 2 * N + 1)
      let varMod : Fin (N * N) → Nat := fun idx =>
        ((PNP.ValiantPermanentSelfReduce.flatMat
          (PNP.ValiantPermanentAssembly.valiantMatrix Φ) idx % (M : Int) + (M : Int)) %
            (M : Int)).toNat
      PNP.ValiantPermanentSelfReduce.evalCircuitModNat M (C N) varMod =
        4 ^ (3 * Φ.length) * PNP.ValiantPermanentSelfReduce.satCount3 Φ) ∧
    PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n)
      PNP.BerkowitzNC2Determinant.detF2Bool :=
  ⟨fun _ _ _ C hWF =>
      let h := PNP.VSBRMainTheorem.vsbr_log_depth_reduction C hWF
      ⟨h.1, h.2.2.1, h.2.2.2.2⟩,
   fun _ _ _ C hmd d hhom =>
      let h := PNP.MultDisjointCircuitEquivCore.vpmd_log_depth_reduction C hmd d hhom
      ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩,
   fun _ f => PNP.ValiantPermanentAssembly.valiant_formula_perm_eq f,
   fun _ f => PNP.ValiantPermanentAssembly.valiant_formula_unsat_iff f,
   fun pit _ Φ C hpit => PNP.ValiantPermanentAssembly.valiant_circuit_mod2Pow_exact pit Φ C hpit,
   PNP.BerkowitzNC2Determinant.detF2_in_NC2⟩

/-! ## Section 4: Boolean Balancing (`SC^0[tw=O(1)] ⊆ NC^1`) & Monotone `mVF ⊊ mVBP ⊊ mVP` -/

/-- **Pillar 4 — Jansen–Sarma Boolean Balancing, `KPR` Monotone Separations, & `mVP` Bridge
(`circuitTreewidth_balancingAndMonotone_bridge`):**
Combines `SC^0[tw = O(1)] ⊆ NC^1` (`sc0_boundedTw_subset_nc1`), `jansenSarmaCompileBool_eval_eq`,
the `KPR` unconditional monotone algebraic separations (`mVF ⊊ mVBP ⊊ mVP ⊆ VP`), and the
`PNP.MonotoneAlgebraicCore` exponential lower-bound transfer criterion (`mvp_subset_vp`,
`not_inMVP_of_exp_lower_bound`). -/
theorem circuitTreewidth_balancingAndMonotone_bridge :
    (∀ {n k : Nat} (G : PNP.BoundedTreewidthCircuitBalancingCore.BoolDAG n)
        (td : PNP.BoundedTreewidthCircuitBalancingCore.DAGTreeDecomp G k),
      G.WellFormed = true →
      ∀ x : Fin n → Bool,
        (PNP.BoundedTreewidthCircuitBalancingCore.jansenSarmaCompileBool G td).eval x = G.eval x) ∧
    (∀ {k : Nat} {L : (n : Nat) → (Fin n → Bool) → Bool},
      PNP.BoundedTreewidthCircuitBalancingCore.InBoolBoundedTw k L →
      PNP.BoundedTreewidthCircuitBalancingCore.InBoolNC1 L) ∧
    (∀ F,
      PNP.MonotoneHomomorphismHierarchyCore.InMVF F →
      PNP.MonotoneHomomorphismHierarchyCore.InMVBP F) ∧
    (∀ F,
      PNP.MonotoneHomomorphismHierarchyCore.InMVBP F →
      PNP.MonotoneAlgebraicCore.InMVP F) ∧
    (∀ F,
      PNP.MonotoneAlgebraicCore.InMVP F →
      PNP.MonotoneAlgebraicCore.InVP F) ∧
    ((PNP.MonotoneHomomorphismHierarchyCore.InMVBP
        PNP.KPRHomomorphismSeparationsCore.lhomPathFamily ∧
      ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVF
        PNP.KPRHomomorphismSeparationsCore.lhomPathFamily) ∧
     (PNP.MonotoneAlgebraicCore.InMVP
        PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily ∧
      ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVBP
        PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily)) ∧
    (∀ F : PNP.MonotoneAlgebraicCore.PolyFamily,
      PNP.MonotoneAlgebraicCore.InMVP F →
      PNP.MonotoneAlgebraicCore.InVP F) ∧
    (∀ (F : PNP.MonotoneAlgebraicCore.PolyFamily) (n₀ step a b : Nat),
      1 ≤ step →
      (∀ n : Nat, n₀ ≤ n →
        ∀ C : PNP.MonotoneAlgebraicCore.MonotoneAlgCirc (F.numVars n), C.WellFormed →
          (∀ x : Fin (F.numVars n) → Int,
            PNP.MonotoneAlgebraicCore.evalMonotone C x = F.eval n x) →
          2 ^ (n / step) ≤ a * (n + 1) ^ b * C.size) →
      ¬ PNP.MonotoneAlgebraicCore.InMVP F) :=
  ⟨fun G td hWF x =>
      PNP.BoundedTreewidthCircuitBalancingTheorem.jansenSarmaCompileBool_eval_eq G td hWF x,
   fun h => PNP.BoundedTreewidthCircuitBalancingTheorem.sc0_boundedTw_subset_nc1 h,
   PNP.BoundedTreewidthCircuitBalancingTheorem.kpr_monotone_hierarchy_separations.1,
   PNP.BoundedTreewidthCircuitBalancingTheorem.kpr_monotone_hierarchy_separations.2.1,
   PNP.BoundedTreewidthCircuitBalancingTheorem.kpr_monotone_hierarchy_separations.2.2.1,
   ⟨PNP.BoundedTreewidthCircuitBalancingTheorem.kpr_monotone_hierarchy_separations.2.2.2.1,
    PNP.BoundedTreewidthCircuitBalancingTheorem.kpr_monotone_hierarchy_separations.2.2.2.2⟩,
   fun _ h => PNP.MonotoneAlgebraicCore.mvp_subset_vp h,
   fun _ _ _ _ _ hstep hlb => PNP.MonotoneAlgebraicCore.not_inMVP_of_exp_lower_bound hstep hlb⟩

/-! ## Section 5: Scope Guards & Choice-Free Finite `decide` Witnesses -/

/-- Local choice-free `decide` check certifying the algebraic identity `(2 + 3) * (5 + 7) + 11 = 71`,
grid branchwidth bounds at `m = 4`, and trace-cube quotient `8088 / 6 = 1348`. -/
theorem atlas_choice_free_decide_witness :
    ((2 + 3) * (5 + 7) + 11 : Int) = 71 ∧
    (2 * (4 + 1) ≤ 3 * 5 ∧ 5 ≤ 4 + 1) ∧
    (8088 / (6 : Int) = 1348) := by
  decide

/-- **Pillar 5 — Scope Guards & Choice-Free Witnesses (`circuitTreewidth_scopeGuards_and_witnesses_bridge`):**
Packages the algebraic trace-cube homomorphy identity `6 * homK3_4 X = trace(X³)` with
concrete witness `8088 / 6 = 1348`, the syntactic treewidth non-transfer guard (`tw(G₀) = 0` vs.
`tw(G_k) ≥ k` for equivalent DAGs computing `x₀`), and choice-free `decide` witnesses across
the batch (`71`, `(2,3,5,8,13)`, `(71,9,32)`, `-78`, `8088 / 6 = 1348`). -/
theorem circuitTreewidth_scopeGuards_and_witnesses_bridge :
    ((∀ (X : Matrix (Fin 4) (Fin 4) Int),
        (∀ i, X i i = 0) → (∀ i j, X i j = X j i) →
        6 * PNP.BoundedTreewidthCircuitBalancingTheorem.homK3_4 X =
          Matrix.trace (X * X * X)) ∧
      8088 / (6 : Int) = 1348) ∧
    (∀ k : Nat,
      let C₀ := PNP.BoundedTreewidthCircuitBalancingTheorem.trivialConstX0DAG k
      let Ck := PNP.BoundedTreewidthCircuitBalancingTheorem.gridBloatX0DAG k
      C₀.WellFormed = true ∧ Ck.WellFormed = true ∧
      (∀ x : Fin (k + 1) → Bool, C₀.eval x = x ⟨0, Nat.zero_lt_succ k⟩) ∧
      (∀ x : Fin (k + 1) → Bool, Ck.eval x = x ⟨0, Nat.zero_lt_succ k⟩) ∧
      PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.BoundedTreewidthCircuitBalancingTheorem.boolDAGGraph C₀)) = 0 ∧
      k ≤ PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.BoundedTreewidthCircuitBalancingTheorem.boolDAGGraph Ck))) ∧
    ((let f : PNP.AlgebraicNaturalProofsCore.ArithCirc Int 5 :=
        .add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.var 4)
      let D := PNP.WeaklySkewAndABPEquivCore.arithCircToArithDAG f
      let A := PNP.WeaklySkewAndABPEquivCore.weaklySkewToABP D
      let x : Fin 5 → Int := fun i =>
        match i.val with | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 7 | _ => 11
      D.evalRing (RingHom.id Int) x = 71 ∧ A.evalRing (RingHom.id Int) x = 71) ∧
     (PNP.TreewidthPermanentAndPlanarMatchCore.sparsePerm 2
        (PNP.TreewidthPermanentAndPlanarMatchCore.tridiagOnes 2) = 2 ∧
      PNP.TreewidthPermanentAndPlanarMatchCore.sparsePerm 6
        (PNP.TreewidthPermanentAndPlanarMatchCore.tridiagOnes 6) = 13) ∧
     (PNP.TreewidthPermanentAndPlanarMatchCore.sparsePerm 7
        (PNP.TreewidthPermanentAndPlanarMatchCore.fkl7WitnessMat ![2, 3, 5, 7, (11 : Int)]) = 71 ∧
      PNP.TreewidthPermanentAndPlanarMatchCore.sparsePerm 7
        (PNP.TreewidthPermanentAndPlanarMatchCore.fkl7WitnessMat ![0, 1, 2, 3, (4 : Int)]) = 9 ∧
      PNP.TreewidthPermanentAndPlanarMatchCore.sparsePerm 7
        (PNP.TreewidthPermanentAndPlanarMatchCore.fkl7WitnessMat ![1, 2, 3, 4, (11 : Int)]) = 32) ∧
     ((PNP.MahajanVinayDetCore.mvDetABP Int 3).evalRing (RingHom.id Int)
        PNP.PlanarBipartiteMatchingsCore.mvDetWitnessMat3 = -78) ∧
     (8088 / (6 : Int) = 1348)) :=
  ⟨⟨PNP.BoundedTreewidthCircuitBalancingTheorem.homK3_traceCube_witness.1,
    PNP.BoundedTreewidthCircuitBalancingTheorem.homK3_traceCube_witness.2.2.2⟩,
   PNP.BoundedTreewidthCircuitBalancingTheorem.syntactic_tw_non_transfer_guard,
   ⟨⟨PNP.WeaklySkewAndABPEquivCore.weaklySkewAndABP_decide_witness.2.2.2.1,
     PNP.WeaklySkewAndABPEquivCore.weaklySkewAndABP_decide_witness.2.2.2.2⟩,
    ⟨PNP.TreewidthPermanentAndPlanarMatchCore.tridiag_fib_decide_witness.1,
     PNP.TreewidthPermanentAndPlanarMatchCore.tridiag_fib_decide_witness.2.2.2.2⟩,
    PNP.TreewidthPermanentAndPlanarMatchCore.fkl7_decide_witness,
    PNP.PlanarBipartiteMatchingsCore.mvDet_three_decide_check.1,
    atlas_choice_free_decide_witness.2.2⟩⟩

/-! ## Section 6: Unconditional Atlas & Strictly Isolated Peano Capstone -/

/-- **Unconditional Unified Atlas (`circuitTreewidth_gridMinor_unconditional_atlas`):**
Assembles all five unconditional pillars above (graph/grid-minor bounds, `VP_{ws} = VBP`,
`VP_{md} = VP`, `VF = per(tw ≤ 2)`, `DET ∈ VBP`, `SPM(planar) ≡ VBP`, `VSBR`, Valiant permanent
counting, `DET_{𝔽₂} ∈ NC²`, `SC^0[tw = O(1)] ⊆ NC^1`, `mVF ⊊ mVBP ⊊ mVP`, trace-cube &
syntactic-treewidth guards, and choice-free finite witnesses) together with the Five-Barriers
Boolean × Algebraic synthesis (`five_barriers_p_vs_np_and_vp_synthesis`) and the unconditional
seven-way `¬InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`), requiring ZERO
Peano consistency assumptions. -/
theorem circuitTreewidth_gridMinor_unconditional_atlas :
    (∀ m : Nat, 2 ≤ m →
      PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
          (PNP.CanonicalGraphWidthFamilies.grid2Graph m)) = m) ∧
    (∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
      (PNP.WeaklySkewAndABPEquivCore.InVPws R P ↔
        PNP.WeaklySkewAndABPEquivCore.InVBP R P) ∧
      (PNP.WeaklySkewAndABPEquivCore.InVPmd R P ↔
        PNP.IdealProofSystem.InVP R P) ∧
      (PNP.WeaklySkewAndABPEquivCore.InVF R P ↔
        PNP.TreewidthPermanentAndPlanarMatchCore.HasBoundedTwPermFamily R 2 P) ∧
      (PNP.PlanarBipartiteMatchingsCore.InSPMPlanar R P ↔
        PNP.WeaklySkewAndABPEquivCore.InVBP R P) ∧
      PNP.WeaklySkewAndABPEquivCore.InVBP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
    PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n)
      PNP.BerkowitzNC2Determinant.detF2Bool ∧
    (∀ {k : Nat} {L : (n : Nat) → (Fin n → Bool) → Bool},
      PNP.BoundedTreewidthCircuitBalancingCore.InBoolBoundedTw k L →
      PNP.BoundedTreewidthCircuitBalancingCore.InBoolNC1 L) ∧
    ((PNP.MonotoneHomomorphismHierarchyCore.InMVBP
        PNP.KPRHomomorphismSeparationsCore.lhomPathFamily ∧
      ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVF
        PNP.KPRHomomorphismSeparationsCore.lhomPathFamily) ∧
     (PNP.MonotoneAlgebraicCore.InMVP
        PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily ∧
      ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVBP
        PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily)) ∧
    ((∀ k : Nat,
        PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
            (PNP.BoundedTreewidthCircuitBalancingTheorem.boolDAGGraph
              (PNP.BoundedTreewidthCircuitBalancingTheorem.trivialConstX0DAG k))) = 0 ∧
        k ≤ PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
            (PNP.BoundedTreewidthCircuitBalancingTheorem.boolDAGGraph
              (PNP.BoundedTreewidthCircuitBalancingTheorem.gridBloatX0DAG k)))) ∧
      ((2 + 3) * (5 + 7) + 11 : Int) = 71) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
      ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
     (∀ (F : Type) [Field F],
       (∀ (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.SetMultilinearCirc F k),
         C.toMvPoly = PNP.AlgebraicNaturalProofsCore.diagProdPoly k F → 2 ^ k ≤ C.size) ∧
       (∀ (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.Depth3SPS F (2 * (8 * k))),
         C.HasProdDegreeBound (2 * k) →
         C.toMvPoly = PNP.AlgebraicNaturalProofsCore.blockInnerProdPoly k F → 2 ^ k ≤ C.size))) :=
  ⟨circuitTreewidth_widthAndGridMinor_bridge.1,
   fun R _ P =>
     let h := circuitTreewidth_algebraicEquiv_bridge R
     ⟨h.1 P, h.2.1 P, h.2.2.2.2.1 P, h.2.2.2.2.2.2.1 P, h.2.2.2.2.2.1⟩,
   circuitTreewidth_vsbrValiantBerkowitz_bridge.2.2.2.2.2,
   circuitTreewidth_balancingAndMonotone_bridge.2.1,
   circuitTreewidth_balancingAndMonotone_bridge.2.2.2.2.2.1,
   ⟨fun k =>
      ⟨(circuitTreewidth_scopeGuards_and_witnesses_bridge.2.1 k).2.2.2.2.1,
       (circuitTreewidth_scopeGuards_and_witnesses_bridge.2.1 k).2.2.2.2.2⟩,
    atlas_choice_free_decide_witness.1⟩,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis.2.2.1⟩⟩

section PeanoBarrierCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Strictly Isolated Peano Consistency & Four-Barrier Capstone
(`circuitTreewidth_peano_and_capstone_synthesis`):**
Strictly isolates `[Entailment.Consistent Peano]` from all unconditional circuit-treewidth,
grid-minor, algebraic-class, and monotone theorems above, combining the unconditional atlas
(`circuitTreewidth_gridMinor_unconditional_atlas`) with `NaturalProofsBarrier`
(`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`,
`switchedHardTable_collapses_iff`, `pa_cannot_prove_no_contradiction_trigger`) and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem circuitTreewidth_peano_and_capstone_synthesis [Entailment.Consistent Peano] :
    ((∀ m : Nat, 2 ≤ m →
        PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
            (PNP.CanonicalGraphWidthFamilies.grid2Graph m)) = m) ∧
      (∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        (PNP.WeaklySkewAndABPEquivCore.InVPws R P ↔
          PNP.WeaklySkewAndABPEquivCore.InVBP R P) ∧
        (PNP.WeaklySkewAndABPEquivCore.InVPmd R P ↔
          PNP.IdealProofSystem.InVP R P) ∧
        (PNP.WeaklySkewAndABPEquivCore.InVF R P ↔
          PNP.TreewidthPermanentAndPlanarMatchCore.HasBoundedTwPermFamily R 2 P)) ∧
      (∀ {k : Nat} {L : (n : Nat) → (Fin n → Bool) → Bool},
        PNP.BoundedTreewidthCircuitBalancingCore.InBoolBoundedTw k L →
        PNP.BoundedTreewidthCircuitBalancingCore.InBoolNC1 L) ∧
      (PNP.MonotoneHomomorphismHierarchyCore.InMVBP
          PNP.KPRHomomorphismSeparationsCore.lhomPathFamily ∧
        ¬ PNP.MonotoneHomomorphismHierarchyCore.InMVF
          PNP.KPRHomomorphismSeparationsCore.lhomPathFamily)) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ (n : Nat), 4 ≤ n →
        (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1))) n (2 ^ n - 1) ↔
          PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence ∧
       Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence ∧
       Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.SATCertificate.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length)) :=
  let hU := circuitTreewidth_gridMinor_unconditional_atlas
  let hPA := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  let hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hU.1,
    fun R _ P => let h := hU.2.1 R P; ⟨h.1, h.2.1, h.2.2.1⟩,
    hU.2.2.2.1,
    hU.2.2.2.2.1.1⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun S hS =>
      let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩,
    PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff,
    ⟨hPA.2.1, hPA.2.2.1, hPA.2.2.2.1⟩,
    hFour.2.2.1.1⟩⟩

end PeanoBarrierCapstone

end PNP.CircuitTreewidthAndGridMinorAtlas
