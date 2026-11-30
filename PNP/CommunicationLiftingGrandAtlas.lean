/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.MonotoneCircuitFromResolutionLB
import PNP.RazMcKenzieLiftingTheorem
import PNP.MonotoneNCHierarchySeparations
import PNP.KRWFormulaDepthHorizonAtlas

/-!
# Communication Lifting Grand Atlas: Tree-Like & DAG-Like Lifting, Monotone & Formula Complexity

Synthesizes the full Tree-Like and DAG-Like communication lifting, monotone circuit / formula
complexity, KRW / GMWW formula-depth, and Cutting Planes lifting stack across:

1. **Tree-Like Lifting & Monotone Hierarchy Stack (`TreeLikeCommunicationLiftingPackage`):**
   - Karchmer–Wigderson monotone formula-depth equivalence
     (`PNP.MonotoneKWAndRazborovBarrier.kw_monotone_depth_iff`);
   - Raz–McKenzie / Göös–Pitassi–Watson tree-like query-to-communication lifting over the
     `Index_m`-lifted pyramid pebbling search problem
     (`PNP.RazMcKenzieLiftingTheorem.razMcKenzie_lifted_kw_lifting`);
   - Unconditional strict monotone `NC` hierarchy `mNC¹ ⊊ mNC² ⊊ …` and `mP ⊄ mNC`
     (`PNP.MonotoneNCHierarchySeparations.{monotone_nc_strict_hierarchy, monotone_p_not_subseteq_monotone_nc}`);
   - Tree-like Cutting Planes real-protocol lifting yielding `TreeCP ⊊_p DAG-CP` and
     `TreeCP ⋈_p DAGRes`
     (`PNP.TreeCPVsDAGCP.{treeCP_strictly_p_dominated_by_dagCP, treeCP_incomparable_dagRes}`).
2. **DAG-Like GGKS Lifting & Rectangle-DAG / Triangle-DAG Stack (`DAGLikeGGKSLiftingPackage`):**
   - Exact equivalence `RectDAG ↔ MonotoneCircuit` (`PNP.RectangleDAGCore.rectDAG_iff_monotoneCircuit`),
     exact equivalence `TriangleDAG ↔ MonotoneRealCircuit`
     (`PNP.RectangleDAGCore.triangleDAG_iff_monotoneRealCircuit`), and Cutting Planes /
     `MultiSimplexDAG` extraction
     (`PNP.RectangleDAGCore.{cpProof_to_triangleDAG, triangleDAG_to_rectDAG_or_monotone}`);
   - GGKS DAG-like width simulation (`PNP.GGKSResolutionLifting.ggks_rectDAG_width_simulation`)
     and master `RectDAG` lower bound from `DAGRes` width
     (`PNP.GGKSResolutionLifting.ggks_rectDAG_size_lb_from_res_width`);
   - Exponential monotone circuit lower bounds from Resolution width
     (`PNP.MonotoneCircuitFromResolutionLB.monotoneCircuit_exp_lb_from_res_width`), instantiated
     explicitly on 4D grid Tseitin (`liftedTseitin_monotoneCircuit_exp_lb`), Pigeonhole
     (`phpCNF_dag_width_lower_bound`, `liftedPHP_rectDAG_and_monotoneCircuit_exp_lb`), and ABSRW
     explicit boundary expanders (`liftedABSRWExpander_monotoneCircuit_exp_lb`).
3. **Cutting Planes & Real-Monotone-Circuit Lifting Stack (`CuttingPlanesLiftingPackage`):**
   - Resolution-width to Cutting Planes and degree-`≤ 1` `MultiSimplexDAG` size lifting
     (`PNP.MonotoneCircuitFromResolutionLB.{ggks_cp_size_lb_from_res_width, liftedTseitin_cp_exp_lb,
       liftedPHP_cp_exp_lb}`);
   - Explicit exponential-vs-polynomial Cutting Planes separation via lifted `RRef`
     (`PNP.GKMPDagLiftingAndRRefLB.cp_explicit_exp_poly_separation`).
4. **KRW Composition & Non-Monotone Formula-Depth Horizon (`KRWCompositionHorizonPackage`):**
   - Exact reduction of `KW(f ⋄ g)` to relational composition
     (`PNP.KRWBlockCompositionCore.kw_blockComp_reduces_to_relComp`);
   - Conditional `KRWConjecture → P ⊄ NC¹` and super-polynomial De Morgan formula size
     (`PNP.MultiplexorAndKRWToPNotInNC1.{krw_conjecture_implies_P_not_subseteq_NC1,
       krw_conjecture_implies_superpoly_formula_size}`);
   - GMWW semi-monotone composition, Dinur–Meir top-down formula-depth lower bounds, and the
     monotone-vs-non-monotone composition dichotomy (`PNP.KRWFormulaDepthHorizonAtlas`).

## References

- Maurizio Karchmer and Avi Wigderson (1988), *Monotone circuits for connectivity require
  super-logarithmic depth*, STOC 1988 / SIAM J. Disc. Math. 3(2), 1990.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, Combinatorica 19.
- Pavel Pudlák (1997 / 2010), *Lower bounds for resolution and cutting plane proofs and monotone
  computations*, JSL 62(3); FSTTCS 2010.
- Dmitry Sokolov (2017), *Dag-like communication and its applications*, CSR 2017.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2018 / 2020), *Monotone circuit
  lower bounds from resolution*, STOC 2018 / JACM 67(6), Article 34.
- Mika Göös, Pritish Kamath, Robert Robere, and Dmitry Sokolov (2019), *Adventures in monotone
  complexity and TFNP*, ITCS 2019.
- Mauricio Karchmer, Ran Raz, and Avi Wigderson (1995), *Super-logarithmic depth lower bounds via
  the direct sum in communication complexity*, Computational Complexity 5.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CommunicationLiftingGrandAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.SimplexDAGLiftingCore
open PNP.GKMPDagLiftingAndRRefLB
open PNP.TreeCPCommunicationCore (treeCPSystem)
open PNP.TreeCPDensityCore (XDom YDom tri tri_pos hasDTBool pebPyrCNF)
open PNP.TreeCPVsDAGCP
open PNP.BussFregePHP (PSimulates)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.ConstructiveKarpLipton (Word wordAssignment)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily InMonotoneNCLevel InMonotoneP InMonotoneNC
    pyrGenVars pyrGenEval)
open PNP.RazMcKenzieLiftingTheorem (razMcKenzie_lifted_kw_lifting)
open PNP.MonotoneNCHierarchySeparations
  (monotone_nc_strict_hierarchy monotone_p_not_subseteq_monotone_nc)
open PNP.KRWBlockCompositionCore
open PNP.MultiplexorAndKRWToPNotInNC1
open PNP.KRWFormulaDepthHorizonAtlas
open PNP.RectangleDAGCore
open PNP.GGKSResolutionLifting
open PNP.MonotoneCircuitFromResolutionLB
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier
open PNP.ABSRWGenerator

/-- Bundled theorem package for the **Tree-Like Communication Lifting & Monotone Hierarchy**
stack (Karchmer–Wigderson, Raz–McKenzie / GPW, strict `mNC` hierarchy, `mP ⊄ mNC`, and
tree-like Cutting Planes real-protocol lifting). -/
structure TreeLikeCommunicationLiftingPackage : Prop where
  -- Exact Karchmer–Wigderson monotone formula-depth equivalence.
  kw_depth_equiv :
    ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool) (d : Nat),
      (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
      (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x : Assignment n, φ.eval x = f x)
  -- Raz–McKenzie lifted query-to-communication depth lower bound on `pyrGenEval`.
  raz_mckenzie_depth_lb :
    ∀ (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M),
      let m := M ^ 5
      (∀ π : KWProtocol (pyrGenVars h m),
        π.SolvesMonoKW (pyrGenEval h m (by omega)
          (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega))) →
        (h - 1) * Nat.log 2 M ≤ 2 * π.depth) ∧
      (∀ φ : MonoFormula (pyrGenVars h m),
        (∀ z, φ.eval z = pyrGenEval h m (by omega)
          (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) z) →
        (h - 1) * Nat.log 2 M ≤ 2 * φ.depth)
  -- Strict monotone `NC` hierarchy `∀ i ≥ 1, mNC^i ⊊ mNC^{i+1}`.
  monotone_nc_strict :
    ∀ i : Nat, 1 ≤ i →
      ∃ F : BoolFamily, IsMonotoneFamily F ∧
        InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F
  -- Unconditional separation `mP ⊄ mNC`.
  monotone_p_vs_nc :
    ∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F
  -- Unconditional strict domination `TreeCP ⊊_p DAG-CP` via real-protocol lifting.
  treeCP_strictly_below_dagCP :
    PSimulates cuttingPlanesSystem treeCPSystem ∧
    ¬ PSimulates treeCPSystem cuttingPlanesSystem
  -- Unconditional incomparability `TreeCP ⋈_p DAGRes`.
  treeCP_incomp_dagRes :
    ¬ PSimulates treeCPSystem dagResSystem ∧
    ¬ PSimulates dagResSystem treeCPSystem

/-- Bundled theorem package for the **DAG-Like GGKS Communication Lifting & Monotone Circuit**
stack (Rectangle-DAGs, Triangle-DAGs, GGKS width simulation, and explicit exponential monotone
circuit lower bounds on lifted Tseitin, `PHP_n`, and ABSRW boundary expanders). -/
structure DAGLikeGGKSLiftingPackage : Prop where
  -- Exact bidirectional equivalence between `RectDAG`s solving `mKW(f)` and `MonotoneCircuit`s.
  rectDAG_equiv_monotoneCircuit :
    ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool) (s : Nat),
      (∃ C : MonotoneCircuit n, C.WellFormed ∧ (∀ z, C.eval z = f z) ∧ C.size ≤ s) ↔
      (∃ D : RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
        D.internalCount ≤ s ∧ D.size ≤ 3 * s + 1)
  -- Exact bidirectional equivalence between `TriangleDAG`s and `MonotoneRealCircuit`s.
  triangleDAG_equiv_monotoneRealCircuit :
    ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool) (s : Nat),
      ((∃ C : MonotoneRealCircuit n, C.WellFormed ∧
          SeparatesMRC C (fun x => f x = true) (fun y => f y = false) ∧ C.size ≤ s) →
        ∃ D : TriangleDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
          D.internalCount ≤ s ∧ D.size ≤ 3 * s + 1) ∧
      ((∃ D : TriangleDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
          D.internalCount ≤ s) →
        ∃ C : MonotoneRealCircuit n, C.WellFormed ∧
          SeparatesMRC C (fun x => f x = true) (fun y => f y = false) ∧ C.size ≤ s + 1)
  -- GGKS width simulation: small `RectDAG` for `liftedSearchCNF F (M ^ 5)` yields narrow `DAGRes`.
  ggks_width_simulation :
    ∀ {N d M : Nat} {F : CNF N}, 1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
      ∀ D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)),
        4 * D.size ≤ M ^ d → ∃ π : DAGResProof F, π.width ≤ 3 * d
  -- GGKS master `RectDAG` size lower bound from `DAGRes` refutation width.
  ggks_rectDAG_lb :
    ∀ {N d M : Nat} {F : CNF N}, 1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
      (∀ π : DAGResProof F, 3 * d < π.width) →
      ∀ D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)),
        M ^ d < 4 * D.size
  -- GGKS exponential monotone circuit lower bound from `DAGRes` refutation width.
  ggks_monotoneCircuit_lb :
    ∀ {N d M : Nat} {F : CNF N}, 1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
      F.Unsatisfiable → (∀ π : DAGResProof F, 3 * d < π.width) →
      ∀ C : MonotoneCircuit (liftedInputLen F (M ^ 5)), C.WellFormed →
        (∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) →
        M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)
  -- Explicit lifted 4D grid Tseitin exponential monotone circuit lower bound.
  lifted_tseitin_lb :
    ∀ (g : Nat) (hg : 4 ≤ g),
      let hg2 : 2 ≤ g := by omega
      let N := (grid4Graph g hg2).numE
      let M := 512 * N
      let d := (g ^ 3 / 9 - 1) / 3
      liftedInputLen (gridTseitinCNF g hg2) (M ^ 5) ≤ (gridTseitinCNF g hg2).length * (M ^ 5) ^ 8 ∧
      ∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) (M ^ 5)), C.WellFormed →
        (∀ u, C.eval u = liftedMonotoneFn (gridTseitinCNF g hg2) (M ^ 5) u) →
        M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)
  -- Explicit lifted `PHP_n` `RectDAG` and monotone circuit exponential lower bound.
  lifted_php_lb :
    ∀ (n : Nat), 4 ≤ n →
      let N := (n + 1) * n
      let M := 512 * N
      let d := (n - 1) / 3
      (∀ D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N)
          (liftedSearchCNF (phpCNF n) (M ^ 5)), M ^ d < 4 * D.size) ∧
      (∀ C : MonotoneCircuit (liftedInputLen (phpCNF n) (M ^ 5)), C.WellFormed →
        (∀ u, C.eval u = liftedMonotoneFn (phpCNF n) (M ^ 5) u) →
        M ^ d < 4 * (3 * C.size + 1))
  -- Explicit lifted ABSRW boundary-expander `2 ^ Ω(n log n)` monotone circuit lower bound.
  lifted_absrw_lb :
    ∀ (n : Nat), 1208 ≤ n →
      ∃ b : Fin (2 * n) → Bool,
        let F := f2LinearSystemCNF (explicitExpanderMat n) b
        let M := 512 * n
        let d := (2 * ((n / 604) / 2 + 1) - 1) / 3
        F.Unsatisfiable ∧
        liftedInputLen F (M ^ 5) ≤ F.length * (M ^ 5) ^ 8 ∧
        ∀ C : MonotoneCircuit (liftedInputLen F (M ^ 5)), C.WellFormed →
          (∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) →
          M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)

/-- Bundled theorem package for the **Cutting Planes & Monotone-Real-Circuit Lifting** stack
(Pudlák / Sokolov / GGKS / GKMP). -/
structure CuttingPlanesLiftingPackage : Prop where
  -- General Cutting Planes, degree-`≤ 1` `MultiSimplexDAG`, and `MonotoneRealCircuit` UNSAT
  -- certificate lower-bound lifting from `DAGRes` width.
  cp_from_res_width :
    ∀ {N d : Nat} {F : CNF N}, 400 * d + 100 < N →
      (∀ π : DAGResProof F, 6 * (400 * d + 100) < π.width) →
      let k := 10 * (Nat.log2 (N + 16) + 20)
      (∀ ρ : CPProof (unitBlockLiftCNF F k), 2 ^ (d * k) < ρ.size) ∧
      (∀ D : MultiSimplexDAG N 1 (2 ^ k) (Clause (N * 1))
          (fun x y c => c ∈ cnfToUnitBlock F ∧
            c.eval (indBlockAssign (by decide : 0 < 1) x y) = false),
        (∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1) → 2 ^ (d * k) < D.size) ∧
      (∀ ρ : CPProof (unitBlockLiftCNF F k),
        ∃ C : MonotoneRealCircuit (unitBlockLiftCNF F k).length,
          C.size ≤ ρ.size + 3 * (unitBlockLiftCNF F k).length + 2 ∧
          IsRealUnsatCertificate (unitBlockLiftCNF F k) C)
  -- Concrete lifted Tseitin exponential Cutting Planes lower bound.
  lifted_tseitin_cp_lb :
    ∀ (g : Nat) (hg : 31 ≤ g),
      let hg2 : 2 ≤ g := by omega
      let N := (grid4Graph g hg2).numE
      let d := (g ^ 3 / 9 - 601) / 2400
      let k := 10 * (Nat.log2 (N + 16) + 20)
      1 ≤ d ∧ ∀ ρ : CPProof (unitBlockLiftCNF (gridTseitinCNF g hg2) k), 2 ^ (d * k) < ρ.size
  -- Concrete lifted `PHP_n` exponential Cutting Planes lower bound.
  lifted_php_cp_lb :
    ∀ (n : Nat), 3001 ≤ n →
      let N := (n + 1) * n
      let d := (n - 601) / 2400
      let k := 10 * (Nat.log2 (N + 16) + 20)
      1 ≤ d ∧ ∀ ρ : CPProof (unitBlockLiftCNF (phpCNF n) k), 2 ^ (d * k) < ρ.size
  -- Explicit Cutting Planes exponential-vs-polynomial separation via lifted `RRef`.
  gkmp_explicit_cp_sep :
    ∃ C : Nat, ∀ m : Nat,
      let d := m + 1
      let w := 1200 * d + 301
      let n := 2 * w + 30
      let s := 6 * n * w
      let k := 10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20)
      let F_sat : CNF n :=
        [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, true⟩]]
      let F_unsat : CNF n :=
        [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, false⟩]]
      liftVarCount s (rrefBlockLen n 2 s) k ≤ C * (m + 1) ^ 50 ∧
      (∃ ρ : CPProof (gkmpLiftedRRefCNF F_sat s k), ρ.size ≤ C * (m + 1) ^ 200) ∧
      (∀ ρ : CPProof (gkmpLiftedRRefCNF F_unsat s k), 2 ^ (m + 1) < ρ.size)

/-- Bundled theorem package for the **KRW Block Composition & Non-Monotone Formula-Depth Horizon**
stack (`KRWBlockCompositionCore`, `MultiplexorAndKRWToPNotInNC1`, `KRWFormulaDepthHorizonAtlas`). -/
structure KRWCompositionHorizonPackage : Prop where
  -- Exact reduction of `KW(f ⋄ g)` to relational composition `relComp (kwRel f) (kwDiffRel g)`.
  kw_blockComp_reduction :
    ∀ {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
      (p : CommProtocol (Assignment m × (Fin m → Assignment k))
                        (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k)),
      p.SolvesRel
        (fun ax by_ => (f ax.1 = true ∧ f by_.1 = false) ∧
          ∀ i, kwRel f ax.1 by_.1 i → g (ax.2 i) ≠ g (by_.2 i))
        (relComp (kwRel f) (kwDiffRel g)) →
      ∃ p' : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin (m * k)),
        p'.depth = p.depth ∧ p'.leafCount = p.leafCount ∧ SolvesKW p' (blockComp f g)
  -- Conditional `KRWConjecture → P ⊄ NC¹`.
  krw_to_P_not_NC1 :
    KRWConjecture → ∃ L : ConstructiveKarpLipton.Word → Bool, InBM_P L ∧ ¬ InNC1 L
  -- Conditional `KRWConjecture →` super-polynomial De Morgan formula size.
  krw_to_superpoly_formula :
    KRWConjecture →
      ∀ (A k : Nat) (Φ : ∀ n : Nat, DeMorganFormula n),
        (∀ n : Nat, ∀ x : ConstructiveKarpLipton.Word,
          x.length = n → (Φ n).eval (wordAssignment x) = krwIteratedTarget x) →
        ∃ n : Nat, A * (n + 2) ^ k < (Φ n).leafSize
  -- Full KRW / GMWW / Dinur–Meir monotone-vs-non-monotone depth horizon atlas.
  krw_gmww_horizon : KRWGMWWHorizonAtlas

/-- Complete **Communication Lifting Grand Atlas** combining all four packages:
1. Tree-Like Lifting & Monotone Hierarchy (`TreeLikeCommunicationLiftingPackage`),
2. DAG-Like GGKS Lifting & Monotone Circuit Lower Bounds (`DAGLikeGGKSLiftingPackage`),
3. Cutting Planes & Monotone-Real-Circuit Lifting (`CuttingPlanesLiftingPackage`),
4. KRW Block Composition & Non-Monotone Formula-Depth Horizon (`KRWCompositionHorizonPackage`). -/
structure CommunicationLiftingGrandAtlasPackage : Prop where
  treeLike : TreeLikeCommunicationLiftingPackage
  dagLikeGGKS : DAGLikeGGKSLiftingPackage
  cuttingPlanes : CuttingPlanesLiftingPackage
  krwHorizon : KRWCompositionHorizonPackage

/-- Constructive instantiation of `TreeLikeCommunicationLiftingPackage`. -/
theorem treeLike_communication_lifting_package : TreeLikeCommunicationLiftingPackage where
  kw_depth_equiv := fun hn f d => kw_monotone_depth_iff hn f d
  raz_mckenzie_depth_lb := fun h M hh hM => by
    have hrm := razMcKenzie_lifted_kw_lifting h M hh hM
    exact ⟨hrm.2.2.2.2.1, hrm.2.2.2.2.2.1⟩
  monotone_nc_strict := monotone_nc_strict_hierarchy
  monotone_p_vs_nc := monotone_p_not_subseteq_monotone_nc
  treeCP_strictly_below_dagCP := treeCP_strictly_p_dominated_by_dagCP
  treeCP_incomp_dagRes := treeCP_incomparable_dagRes

/-- Constructive instantiation of `DAGLikeGGKSLiftingPackage`. -/
theorem dagLike_ggks_lifting_package : DAGLikeGGKSLiftingPackage where
  rectDAG_equiv_monotoneCircuit := fun hn f s => rectDAG_iff_monotoneCircuit hn f s
  triangleDAG_equiv_monotoneRealCircuit := fun hn f s =>
    triangleDAG_iff_monotoneRealCircuit hn f s
  ggks_width_simulation := fun hN hd1 hdN hM D hsz =>
    ggks_rectDAG_width_simulation hN hd1 hdN hM D hsz
  ggks_rectDAG_lb := fun hN hd1 hdN hM hw D =>
    ggks_rectDAG_size_lb_from_res_width hN hd1 hdN hM hw D
  ggks_monotoneCircuit_lb := fun hN hd1 hdN hM hU hw C hWF hcomp =>
    monotoneCircuit_exp_lb_from_res_width hN hd1 hdN hM hU hw C hWF hcomp
  lifted_tseitin_lb := fun g hg => liftedTseitin_monotoneCircuit_exp_lb g hg
  lifted_php_lb := fun n hn => liftedPHP_rectDAG_and_monotoneCircuit_exp_lb n hn
  lifted_absrw_lb := fun n hn => by
    obtain ⟨b, _, hU⟩ := exists_unsat_absrw_target n (by omega)
    obtain ⟨hlen, hlb⟩ := liftedABSRWExpander_monotoneCircuit_exp_lb n hn b hU
    exact ⟨b, hU, hlen, hlb⟩

/-- Constructive instantiation of `CuttingPlanesLiftingPackage`. -/
theorem cuttingPlanes_lifting_package : CuttingPlanesLiftingPackage where
  cp_from_res_width := fun hN hw => ggks_cp_size_lb_from_res_width hN hw
  lifted_tseitin_cp_lb := fun g hg => liftedTseitin_cp_exp_lb g hg
  lifted_php_cp_lb := fun n hn => liftedPHP_cp_exp_lb n hn
  gkmp_explicit_cp_sep := cp_explicit_exp_poly_separation

/-- Constructive instantiation of `KRWCompositionHorizonPackage`. -/
theorem krw_composition_horizon_package : KRWCompositionHorizonPackage where
  kw_blockComp_reduction := fun f g p hp => kw_blockComp_reduces_to_relComp f g p hp
  krw_to_P_not_NC1 := krw_conjecture_implies_P_not_subseteq_NC1
  krw_to_superpoly_formula := krw_conjecture_implies_superpoly_formula_size
  krw_gmww_horizon := krw_gmww_monotone_depth_horizon_atlas

/-- **Communication Lifting Grand Atlas (`communication_lifting_grand_atlas`):**
Master unification of the Tree-Like (`KW`, Raz–McKenzie, `mNC` hierarchy, `TreeCP`),
DAG-Like (`RectDAG ↔ MonotoneCircuit`, `TriangleDAG ↔ MonotoneRealCircuit`, GGKS Resolution-width
lifting to exponential monotone circuits on Tseitin / `PHP_n` / ABSRW expanders),
Cutting Planes (Resolution-width and GKMP `RRef` lifting), and KRW / GMWW formula-depth horizon
stacks in Lean 4. -/
theorem communication_lifting_grand_atlas : CommunicationLiftingGrandAtlasPackage where
  treeLike := treeLike_communication_lifting_package
  dagLikeGGKS := dagLike_ggks_lifting_package
  cuttingPlanes := cuttingPlanes_lifting_package
  krwHorizon := krw_composition_horizon_package

end PNP.CommunicationLiftingGrandAtlas
