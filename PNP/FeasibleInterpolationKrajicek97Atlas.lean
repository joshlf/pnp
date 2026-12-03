/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Krajicek97SemanticProofLBTheorem

/-!
# Capstone Atlas: Krajíček (1997) Communication-Complexity Feasible Interpolation

This capstone atlas bundles the complete four-module formalization of Jan Krajíček,
*Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results for Bounded
Arithmetic*, *The Journal of Symbolic Logic* 62(2):457–486, 1997 (`doi:10.2307/2275541`),
connecting all five mathematical pillars to the repository's published monotone circuit lower
bounds and cryptographic non-interpolation barriers:

1. **General Semantic Proofs & `c`-Bit Line Communication Cost
   (`PNP.Krajicek97CommInterpCore`):**
   * Split propositional conjunctions `A(p, q) ∧ B(p, r)` (`SplitPred`, `splitCNFToPred`),
     general DAG and tree-like semantic proof systems (`SemanticProof`, `TreeSemanticProof`),
     size-preserving embeddings of `DAGResProof`, `CPProof`, and `TreeResTree`, and tree-to-DAG
     flattening (`treeSemanticProofToDAG`).
   * Unconditional two-party deterministic communication-cost bounds (`HasCommCost`):
     Resolution clauses (`c ≤ 2`), small-weight Cutting Planes linear inequalities
     (`c ≤ Nat.clog 2 (2 * (W * n_A) + 1) + 1`), and degree-`d` split-monomial polynomial /
     threshold inequalities (`SplitPolyIneq`, `c ≤ Nat.clog 2 (2 * W + 1) + 1`).

2. **Tree-Like Spira/Brent Centroid `O(c · log S)` Interpolation & Monotone Formulas
   (`PNP.Krajicek97CommInterpCore`, `PNP.Krajicek97MonotoneFeasInterpCore`):**
   * Spira/Brent tree-centroid false-axiom search (`krajicek_tree_centroid_find_false_axiom`),
     shared-input `O(c · log S)` decision interpolation (`krajicek_tree_shared_decision_interp`),
     monotone Karchmer–Wigderson `O(c · log S + c_ax)` protocol (`krajicek_tree_monoKW_interp`),
     and `O(c · log S + c_ax)`-depth, `S^{O(c)}`-leaf monotone Boolean formula extraction
     (`krajicek_tree_semantic_monotone_formula`).

3. **Communication `DAG`-Protocols & Monotone Boolean Circuit Interpolation
   (`PNP.Krajicek97MonotoneFeasInterpCore`):**
   * Krajíček's `S`-size, `c`-bit `CommDAGProtocol` compiled unconditionally into a well-formed
     `MonotoneCircuit` of size `≤ S * 2 ^ c` (`commDAGProtocol_to_monotoneCircuit`).
   * Direct `CommDAGProtocol` and `MonotoneCircuit` extraction for `HasStepCommCost` semantic
     proofs (`≤ S * 2 ^ c`), DAG Resolution (`≤ 2 * S`), and arbitrary `c`-bit line-communication
     DAG semantic proofs (`≤ (S * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax`).
   * Krajíček's `CP*` Boolean monotone circuit interpolation via thermometer encoding and a
     self-contained Batcher bitonic merge (`evalBitonicMerge_sorted`,
     `krajicek_cpStar_monotone_circuit_of_radius`, `krajicek_cpStar_monotone_circuit`), yielding
     `O(S · ((W · n_A + 1) · log(W · n_A + 2) + n_Z))`-size Boolean monotone circuits.

4. **Unconditional Exponential `Clique–Coloring` Lower Bounds & Bounded-Arithmetic
   Independence (`PNP.Krajicek97SemanticProofLBTheorem`):**
   * Live bridge to `PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_clique_coloring_monotone_lb`
     yielding unconditional exponential (`2 ^ t = 2 ^ Ω((n / log² n) ^ (1 / 6))`) and
     super-polynomial lower bounds on `Clique–Coloring` for DAG Resolution, `CP*`, step-comm
     semantic proofs, arbitrary `c`-bit DAG semantic proofs (including `c_ax = 0` clausal
     refutations), and tree-like `c`-bit semantic proofs.
   * Abstract bounded-arithmetic translation interface (`BoundedArithTheory`,
     `HasBoundedCommTranslation`) proving unconditional unprovability of `Clique–Coloring` (and
     every super-polynomially monotone-hard disjoint `NP` family) in theories translating proofs
     into polynomial-size, `O(log N)`-bit semantic refutations (including Resolution and `CP*`).

5. **Explicit Contrast with Non-Interpolating Proof Systems
   (`PNP.Krajicek97SemanticProofLBTheorem`):**
   * Live bridge to `PNP.BoundedDepthFregeAndInterpolation`,
     `PNP.CanonicalPairsInterpolationBridge`, and `PNP.BDGMPAC0FregeNonInterpAndNonAutom`,
     contrasting unconditional feasible interpolation for Resolution, `CP*`, and low-communication
     semantic proofs against conditional cryptographic non-interpolation and non-automatability
     barriers for `AC⁰`-Frege, `NC¹`-Frege, Tree-Frege, DAG-Frege, and Frege/Extended Frege.

## Honest Scope Caveats

1. **`CP*` Boolean vs. Unrestricted-Weight Real Interpolation:**
   `krajicek_cpStar_monotone_circuit` produces a pure Boolean `MonotoneCircuit` of size
   `O(S · ((W · n_A + 1) · log(W · n_A + 2) + n_Z))` under an explicit coefficient weight bound
   `W` (or Alice partial-sum radius `R`). Unrestricted-weight Cutting Planes requires Pudlák's
   monotone real circuits (`cp_extracts_monotone_real_interpolant`), which lies outside the pure
   Boolean monotone circuit model formalized here.
2. **Abstract Bounded-Arithmetic Translation Interface:**
   `BoundedArithTheory` and `HasBoundedCommTranslation` capture Krajíček's propositional
   translation bridge abstractly (`T ⊢ φ` produces polynomial-size `O(log N)`-bit semantic
   refutations), rather than formalizing the full first-order Buss / Paris–Wilkie sequent syntax
   of `S¹_2(α)` or `S²_2(α)` and its syntactic translation metatheorem.
3. **Inherited Alon–Boppana Exponent:**
   All exponential `Clique–Coloring` lower bounds inherit the published Alon–Boppana vertex
   threshold `n ≥ abVertexThreshold t = 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2` (`k = t ^ 2 + 1`,
   `s = t ^ 2`), giving `2 ^ t = 2 ^ Ω((n / log² n) ^ (1 / 6))` rather than the tighter
   `2 ^ Ω(n ^ (1 / 3))` bound for general clique/coloring parameters.
4. **Conditional Cryptographic Hypotheses for Stronger Systems:**
   The non-interpolation barriers for `AC⁰`-Frege, `NC¹`-Frege, Tree-Frege, DAG-Frege, and
   Frege/Extended Frege in Pillar 5 are conditional on the published cryptographic hardness
   assumptions (`DiffieHellmanBitSubexpHard q`, `DiffieHellmanBitHardness`, or a hard
   `CryptoCommitmentPair` / `SuperPolyDisjointPairHard` pair), whereas all positive interpolation
   results and `Clique–Coloring` lower bounds in Pillars 1–4 are unconditional.
-/

namespace PNP.FeasibleInterpolationKrajicek97Atlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.Krajicek97CommInterpCore
open PNP.Krajicek97MonotoneFeasInterpCore
open PNP.Krajicek97SemanticProofLBTheorem
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing (PolySeparableDisjointPair)
open PNP.FregeTreeAndLogDepth (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.WeakAutomatabilityAndReflectionCore (WeaklyAutomatable SizeSimulates)
open PNP.CanonicalPairsInterpolationBridge
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
open PNP.BonetPitassiRazFregeBarrier

/-- **Unified Capstone Package for Krajíček (1997) Communication-Complexity Feasible
Interpolation:** bundles all five formal pillars across `Krajicek97CommInterpCore`,
`Krajicek97MonotoneFeasInterpCore`, `Krajicek97SemanticProofLBTheorem`, and the published
Alon–Boppana and Frege non-interpolation barriers into a single `Prop`-valued record. -/
structure FeasibleInterpolationKrajicek97AtlasPackage : Prop where
  -- Pillar 1a: Unconditional `c ≤ 2` communication cost for every Resolution clause line.
  clause_comm_cost :
    ∀ {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)), HasCommCost (clauseSemLine c) 2
  -- Pillar 1b: Unconditional `O(log(W · n_A))` communication cost for weight-`W` Cutting Planes.
  cp_comm_cost :
    ∀ {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (W : Nat),
      (∀ j : Fin nA,
        -(W : Int) ≤ l.coeffs (splitVarX nA nB nZ j) ∧
        l.coeffs (splitVarX nA nB nZ j) ≤ (W : Int)) →
      HasCommCost (cpLineqSemLine l) (Nat.clog 2 (2 * (W * nA) + 1) + 1)
  -- Pillar 1c: Unconditional `O(log W)` communication cost for degree-`d` split polynomial lines.
  split_poly_comm_cost :
    ∀ {nA nB nZ d : Nat} (P : SplitPolyIneq nA nB nZ d) (W : Nat),
      P.aliceWeight ≤ W → HasCommCost P.toSemLine (Nat.clog 2 (2 * W + 1) + 1)
  -- Pillar 2a: Krajíček Theorem 5.1 — tree-like `O(c · log S)` shared-input decision protocol.
  tree_shared_decision_interp :
    ∀ {n : Nat} {α β : Type} {P : SplitPred n α β} (τ : TreeSemanticProof P) (c : Nat),
      τ.tree.AllLines (fun L => HasSharedCommCost L c) →
      ∃ proto : DetCommProto (Assignment n × α) (Assignment n × β) Bool,
        proto.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) ∧
        ∀ (p : Assignment n) (q : α) (r : β),
          (proto.run (p, q) (p, r) = false → P.A p q = false) ∧
          (proto.run (p, q) (p, r) = true → P.B p r = false)
  -- Pillar 2b: Tree-like `O(c · log S + c_ax)` monotone KW protocol & monotone formula extraction.
  tree_monotone_formula_interp :
    ∀ {n : Nat} {α β : Type} {P : SplitPred n α β} (τ : TreeSemanticProof P) (c c_ax : Nat),
      τ.tree.AllLines (fun L => HasCommCost L c) →
      τ.tree.AllAxA (fun L => HasMonoKWLeafResolver P L c_ax) →
      0 < n →
      ∃ φ : MonoFormula n,
        φ.depth ≤ 4 * c * (Nat.log 2 τ.size + 1) + c_ax ∧
        monoFormulaLeaves φ ≤ 2 ^ (4 * c + c_ax) * τ.size ^ (4 * c) ∧
        (∀ p, P.U p → φ.eval p = true) ∧ (∀ p, P.V p → φ.eval p = false)
  -- Pillar 3a: Krajíček Theorem 6.1 — `CommDAGProtocol` compiles to an `O(S · 2 ^ c)` monotone
  -- Boolean circuit.
  commDAG_to_monotoneCircuit :
    ∀ {α β : Type} {n : Nat} {P : CommDAGProtocol α β n}
      {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop},
      P.SolvesDisjointMono pa pb U V →
      let C := P.toMonotoneCircuit
      C.WellFormed ∧ C.size = P.totalGates ∧
      (∀ c, P.MaxBits c → C.size ≤ P.size * 2 ^ c) ∧
      (∀ a, U a → C.eval (pa a) = true) ∧ (∀ b, V b → C.eval (pb b) = false)
  -- Pillar 3b: DAG Resolution compiles directly to a `2 * S`-gate monotone Boolean circuit.
  dagRes_monotone_circuit :
    ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
      ∀ π : DAGResProof S.toCNF,
        ∃ I : MonotoneCircuit nZ, I.WellFormed ∧ I.size ≤ 2 * π.size ∧
          (∀ p, (splitCNFToPred S).U p → I.eval p = true) ∧
          (∀ p, (splitCNFToPred S).V p → I.eval p = false)
  -- Pillar 3c: Arbitrary `c`-bit DAG semantic proofs compile to `(S · 2 ^ c + 1) · 2 ^ max(2c, c_ax)`
  -- monotone Boolean circuits via `CommDAGProtocol`.
  general_dag_semantic_monotone_circuit :
    ∀ {n : Nat} {α β : Type} {P : SplitPred n α β} (π : SemanticProof P) (c c_ax : Nat),
      (∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c) →
      (∀ (k : Nat) (hk : k < π.lines.length),
        (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA → HasMonoKWLeafResolver P (π.lines[k]'hk) c_ax) →
      ∃ I : MonotoneCircuit n, I.WellFormed ∧
        I.size ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax ∧
        (∀ p, P.U p → I.eval p = true) ∧ (∀ p, P.V p → I.eval p = false)
  -- Pillar 3d: `CP*` Boolean monotone circuit interpolation via Batcher bitonic merge.
  cpStar_monotone_circuit :
    ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
      ∀ (π : CPProof S.toCNF) (W : Nat),
        (∀ (k : Nat), k < π.steps.length → ∀ v : Fin (nA + nB + nZ),
          -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
          ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) →
        ∃ I : MonotoneCircuit nZ, I.WellFormed ∧
          I.size ≤ π.size * (2 * (Nat.clog 2 (3 * (W * nA) + 1) + 1) *
            2 ^ Nat.clog 2 (3 * (W * nA) + 1) + nZ) ∧
          (∀ p, (splitCNFToPred S).U p → I.eval p = true) ∧
          (∀ p, (splitCNFToPred S).V p → I.eval p = false)
  -- Pillar 4a: Unconditional exponential `Clique–Coloring` lower bounds for Resolution, `CP*`,
  -- step-comm semantic proofs, general `c`-bit DAG semantic proofs, and tree-like semantic proofs.
  clique_coloring_resolution_exp_lb :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ 2 * π.size
  -- Pillar 4b: Unconditional exponential `CP*` lower bound on `Clique–Coloring`.
  clique_coloring_cpStar_exp_lb :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (W : Nat),
        (∀ (k : Nat), k < π.steps.length →
          ∀ v : Fin ((t ^ 2 + 1) * n + n * (t ^ 2 + 1 - 1) + n * n),
            -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
            ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) →
        2 ^ t ≤ π.size * (2 * (Nat.clog 2 (3 * (W * ((t ^ 2 + 1) * n)) + 1) + 1) *
          2 ^ Nat.clog 2 (3 * (W * ((t ^ 2 + 1) * n)) + 1) + n * n)
  -- Pillar 4c: Unconditional exponential lower bound for general `c`-bit DAG semantic proofs.
  clique_coloring_general_comm_exp_lb :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ (π : SemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))) (c c_ax : Nat),
        (∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c) →
        (∀ (k : Nat) (hk : k < π.lines.length),
          (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA →
          HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))
            (π.lines[k]'hk) c_ax) →
        2 ^ t ≤ (π.size * 2 ^ c + 1) * 2 ^ max (2 * c) c_ax
  -- Pillar 4d: Unconditional tree-like semantic proof depth lower bound on `Clique–Coloring`.
  clique_coloring_tree_depth_lb :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ (τ : TreeSemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))))
        (c c_ax : Nat),
        τ.tree.AllLines (fun L => HasCommCost L c) →
        τ.tree.AllAxA (fun L =>
          HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))) L c_ax) →
        t < 4 * c * (Nat.log 2 τ.size + 1) + c_ax
  -- Pillar 4e: Bounded-arithmetic unprovability of `Clique–Coloring` and general monotone-hard
  -- disjoint `NP` families under polynomial-size `O(log N)`-bit semantic translation.
  bounded_arith_independence :
    (∀ (T : BoundedArithTheory) (F : MonotoneDisjointFamily) (φ : T.Sentence),
      F.SuperPolyMonotoneHard → HasBoundedCommTranslation T F φ → ¬ T.Proves φ) ∧
    (∀ (T : BoundedArithTheory) (φ : T.Sentence),
      HasBoundedCommTranslation T cliqueColoringMonotoneFamily φ → ¬ T.Proves φ)
  -- Pillar 5: Sharp contrast with published non-interpolation barriers (`AC⁰`-Frege, `NC¹`-Frege,
  -- Tree-Frege, DAG-Frege, and Frege/Extended Frege).
  non_interpolation_contrast :
    AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
    (∀ q : Nat, 1 ≤ q →
      ∃ d₀ : Nat, 1 ≤ d₀ ∧
        (DiffieHellmanBitSubexpHard q →
          ∀ d : Nat, d₀ ≤ d →
            ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
            ¬ WeaklyAutomatable (ac0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
            ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
              ¬ WeaklyAutomatable Q ∧ ¬ CircuitAutomatable Q)) ∧
    (∀ (S : CNFProofSystem) (P : DisjointNPVerifierPair),
      IsCanonicalPairForCNF S P →
      (AdmitsPolyFeasibleInterpolation S ↔ PolySeparableDisjointPair P)) ∧
    (∃ C₁ C₂ : Nat,
      DiffieHellmanBitHardness →
        ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
    (∃ C₁ C₂ : Nat,
      DiffieHellmanBitHardness →
        (∀ P, IsCanonicalPairForCNF dagFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF treeFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF (logDepthFregeCNFSystem C₁ C₂) P →
          ¬ PolySeparableDisjointPair P)) ∧
    ((∀ (S : CNFProofSystem) (C : CryptoCommitmentPair) (cRef kRef : Nat),
        (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
          S.size π ≤ cRef * (n + 1) ^ kRef) →
        ¬ AdmitsPolyFeasibleInterpolation S) ∧
     (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
        SuperPolyDisjointPairHard P →
        (∀ n : Nat, ∃ π : FregeProof (P.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
        ¬ AdmitsPolyFeasibleInterpolation fregeSystem))

/-- **Master Capstone Theorem (`feasible_interpolation_krajicek97_atlas`):**
Instantiates all five pillars of `FeasibleInterpolationKrajicek97AtlasPackage` with zero custom
axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem feasible_interpolation_krajicek97_atlas : FeasibleInterpolationKrajicek97AtlasPackage where
  clause_comm_cost c := clauseSemLine_hasCommCost c
  cp_comm_cost l W hW := cpLineq_hasCommCost_maxWeight l W hW
  split_poly_comm_cost P W hW := splitPolyIneq_hasCommCost P W hW
  tree_shared_decision_interp τ c hcomm := krajicek_tree_shared_decision_interp τ c hcomm
  tree_monotone_formula_interp τ c c_ax hcomm hax hn :=
    krajicek_tree_semantic_monotone_formula τ c c_ax hcomm hax hn
  commDAG_to_monotoneCircuit hsol := commDAGProtocol_to_monotoneCircuit hsol
  dagRes_monotone_circuit S hpos π := by
    obtain ⟨_, _, _, _, _, I, hWF, hsz, hU, hV⟩ := krajicek_dagRes_to_commDAG S hpos π
    exact ⟨I, hWF, hsz, hU, hV⟩
  general_dag_semantic_monotone_circuit π c c_ax hcomm hax := by
    obtain ⟨_, _, _, _, I, hWF, hsz, hU, hV⟩ :=
      krajicek_general_dag_semantic_to_monotoneCircuit π c c_ax hcomm hax
    exact ⟨I, hWF, hsz, hU, hV⟩
  cpStar_monotone_circuit S hpos π W hW := krajicek_cpStar_monotone_circuit S hpos π W hW
  clique_coloring_resolution_exp_lb ht hn π :=
    krajicek97_resolution_clique_coloring_exp_lb ht hn π
  clique_coloring_cpStar_exp_lb ht hn π W hW :=
    krajicek97_cpStar_clique_coloring_exp_lb ht hn π W hW
  clique_coloring_general_comm_exp_lb ht hn π c c_ax hcomm hax :=
    krajicek97_general_comm_semantic_clique_coloring_exp_lb ht hn π c c_ax hcomm hax
  clique_coloring_tree_depth_lb ht hn τ c c_ax hcomm hax :=
    krajicek97_tree_semantic_clique_coloring_depth_lb ht hn τ c c_ax hcomm hax
  bounded_arith_independence :=
    ⟨krajicek97_bounded_arith_monotone_independence,
     krajicek97_bounded_arith_cannot_prove_clique_coloring⟩
  non_interpolation_contrast := by
    obtain ⟨hRes, _, hAC0, hCanIff, hNC1, hBPR, hPRF⟩ := krajicek97_interpolation_landscape_contrast
    exact ⟨hRes, hAC0, hCanIff, hNC1, hBPR, hPRF⟩

/-- **Simultaneous Super-Polynomial Lower Bound Summary:**
Extracts from `Krajicek97SemanticProofLBTheorem` the unconditional super-polynomial lower bounds
for DAG Resolution, polynomial-weight `CP*`, and `O(log N)`-bit semantic proof systems on
`Clique–Coloring`, together with the super-polynomial hardness of `cliqueColoringMonotoneFamily`. -/
theorem krajicek97_superpoly_lower_bound_summary :
    cliqueColoringMonotoneFamily.SuperPolyMonotoneHard ∧
    (∀ A d : Nat, ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        A * (n * n + 2) ^ d < π.size) ∧
    (∀ A d A_w d_w : Nat, ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (W : Nat),
        W ≤ A_w * (n * n + 2) ^ d_w →
        (∀ (k : Nat), k < π.steps.length →
          ∀ v : Fin ((t ^ 2 + 1) * n + n * (t ^ 2 + 1 - 1) + n * n),
            -(W : Int) ≤ ((cpRun [] π.steps).getD k (.zero _)).coeffs v ∧
            ((cpRun [] π.steps).getD k (.zero _)).coeffs v ≤ (W : Int)) →
        A * (n * n + 2) ^ d < π.size) ∧
    (∀ A d k_c b_c k_ax b_ax : Nat, ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      let c := k_c * Nat.log 2 (n * n + 2) + b_c
      let c_ax := k_ax * Nat.log 2 (n * n + 2) + b_ax
      ∀ π : SemanticProof (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1))),
        (∀ (k : Nat) (hk : k < π.lines.length), HasCommCost (π.lines[k]'hk) c) →
        (∀ (k : Nat) (hk : k < π.lines.length),
          (π.steps[k]'(π.len_eq.symm ▸ hk)) = .axA →
          HasMonoKWLeafResolver (splitCNFToPred (cliqueColoringSplitCNF n (t ^ 2 + 1)))
            (π.lines[k]'hk) c_ax) →
        A * (n * n + 2) ^ d < π.size) :=
  ⟨cliqueColoringMonotoneFamily_superPolyHard,
   krajicek97_resolution_clique_coloring_superpoly_lb,
   krajicek97_cpStar_clique_coloring_superpoly_lb,
   krajicek97_general_comm_semantic_clique_coloring_superpoly_lb⟩

end PNP.FeasibleInterpolationKrajicek97Atlas
