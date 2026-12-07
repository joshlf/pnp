/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Arora98MetricPerturbationCore
import PNP.Arora98ShiftedQuadtreeAndPatchingCore
import PNP.Arora98StructureAndPTASTheorem
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Grand Atlas — Arora (1998) Euclidean TSP PTAS and Complexity-Theoretic Bridges

Unifies the Lean 4 formalization of Sanjeev Arora's Polynomial-Time Approximation Scheme for
planar Euclidean Traveling Salesman (*"Polynomial time approximation schemes for Euclidean
traveling salesman and other geometric problems"*, *Journal of the ACM* **45**(5):753–782,
September 1998, `doi:10.1145/290179.290180`) with five live proof-complexity, alternation,
time-space, and barrier modules in this repository:

1. **Metric, Hierholzer Eulerian Shortcutting, & Perturbation Package
   (`Arora98MetricAndPerturbationPackage`):**
   Planar `L_∞ ≤ L_2 ≤ L_1 ≤ √2 · L_2` norm equivalences, sublist shortcutting, Hierholzer's
   Eulerian circuit theorem (`exists_eulerian_closedWalk`, `eulerian_shortcut_le`), the diameter
   lower bound `2 · diam(P) ≤ OPT(P)` (`opt_ge_two_diam`), tour perturbation stability, and
   Arora's Perturbation Lemma (`arora98_perturbation_lemma`) snapping `n` planar points onto a
   power-of-two grid `{0, ..., 2 ^ k - 1}²` with `2 ^ k = O(n / ε)` and `≤ (ε / 2) · OPT` error.
2. **Shifted Quadtree, Patching Lemma, & Random-Shift Expectation Package
   (`Arora98QuadtreeAndPatchingPackage`):**
   Randomly shifted quadtree dissection `ShiftedQuadtree k`, `2 * m₀ + 1` equispaced nested
   portals (`parentPortal_is_childPortal`, `exists_nearest_portal`), Arora's Patching Lemma
   (`arora98_patching_lemma`, `arora98_patching_preserves_eulerian`) reducing `t ≥ 3` crossings
   of a length-`s` segment to `≤ 2` crossings with added length `≤ 3 · s` (and `≤ 6 · s`),
   exact crossing-sum identity `∑ t_V + ∑ t_H = L₁(T) ≤ √2 · len(T)`, exact level-threshold
   cancellation `|{a | j ≤ lineHeight k (x + 1 + a)}| · 2^j = 2^k`, and deterministic existence
   of a good shift `(a*, b*)` (`arora98_expected_shifted_crossings`).
3. **Structure Theorem, Quadtree DP, PTAS, & Sharpness Package
   (`Arora98StructureDPAndSharpnessPackage`):**
   Arora's Structure Theorem (`arora98_structure_theorem`), exact bottom-up quadtree dynamic
   programming optimality (`aroraQuadtreeDP_eq_min_portal_tour`) over `≤ (m + 1)^{4r} · (4r)!`
   states per square (`card_dpState_eq`), explicit `n ^ O(1 / ε)` polynomial derandomized table
   size (`aroraQuadtreeDP_poly_bound`), end-to-end deterministic `(1 + ε)` PTAS
   (`arora98_euclidean_tsp_ptas`), non-metric `HAM-CYCLE` inapproximability gap
   (`general_tsp_hamCycle_gap`), bad-shift vs. good-shift contrast
   (`bad_shift_vs_good_shift_contrast`), and concrete kernel-verified witnesses
   (`unitSquare_optTourLen`, `rightTri_optTourLen`, `fourCrossing_patching_witness`).
4. **Five Cross-Module Complexity Bridges (`Arora98CrossModuleBridgesPackage`):**
   - **Bridge 1 (`PNP.GraphIndependentSetProofComplexityAtlas`):** Contrasts geometric
     `n ^ O(1 / ε)` PTAS tractability for planar Euclidean TSP against `2 ^ Ω(n)` Resolution /
     `CDCL + Restarts` proof-complexity hardness for sparse/random graph Independent Set and
     Vertex Cover (and non-metric `HAM-CYCLE` inapproximability).
   - **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Contrasts deterministic polynomial-time `(1 + ε)`
     geometric approximation against uniform-oracle `TQBF` / `PSPACE` collapse refutations
     (`no_uniform_qbf_collapsing_solver`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects polynomial-time quadtree DP table
     evaluation (`n ^ O(1 / ε)` for fixed `ε > 0`) to the Chandra–Kozen–Stockmeyer
     `ALOGSPACE = P` and `APSPACE = EXPTIME` simulation framework (`alogspace_p_simulations`).
   - **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Contrasts `n ^ O(1 / ε)` polynomial-time
     approximation against SAT time-space indirect-diagonalization lower bounds and the `c ≥ 2`
     indirect-diagonalization ceiling barrier (`indirect_diag_ceiling_barrier`,
     `indirect_diag_barrier_model`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Integrates geometric PTAS tractability and
     non-metric TSP inapproximability into the repository's seven-way `¬ InP satWord` equivalence
     and constructive separation panorama (`seven_way_not_inP_satWord_equivalence`,
     `unconditional_constructive_separations_choice_free`).

## Prior-Art Context and Honest Scope Disclosures

- **Prior-Art Context:** General metric TSP approximations (such as Christofides–Serdyukov and
  double-tree MST 2-approximation) and `L`-reductions / `MAX-SNP` hardness frameworks have been
  studied across interactive theorem provers; this four-module development formalizes Arora's
  1998 planar Euclidean quadtree PTAS pipeline in Lean 4 within this complexity-theory atlas.
- **Scope Disclosures:**
  1. We formalize Arora's classic deterministic-derandomized `n ^ O(1 / ε)` PTAS over `ℝ²`
     (via `L²` shift enumeration and `DPState` tables of size `(m + 1)^{4r} · (4r)!`). Arora
     (1998) also presents a randomized `O(n · (log n)^{O(1 / ε)})` near-linear improvement
     using binary-tree dissection and `r`-light refinement, as well as the fixed-dimension `ℝ^d`
     generalization (`O(n · (log n)^{O((√d / ε)^{d - 1})})`); those refinements are left as
     natural future extensions.
  2. Real Euclidean distances use exact `ℝ` and `Real.sqrt` from Mathlib rather than finite-precision
     floating-point arithmetic; in a bit-complexity implementation, `O(log (n / ε))` bits of
     precision per square root suffice to preserve the `(1 + ε)` approximation ratio.
-/

namespace PNP.EuclideanTSPPTASArora98Atlas

open scoped BigOperators
open PNP.Arora98MetricPerturbationCore
open PNP.Arora98ShiftedQuadtreeAndPatchingCore
open PNP.Arora98StructureAndPTASTheorem
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore

/-! ## Section 1: Core Arora (1998) Packages -/

/-- Package 1: Planar Euclidean metric equivalences, shortcutting, Hierholzer Eulerian circuits,
diameter lower bound (`OPT ≥ 2 · diam`), and Arora's Perturbation Lemma. -/
structure Arora98MetricAndPerturbationPackage : Prop where
  -- Planar Euclidean triangle inequality.
  triangle : ∀ p q r : Pt, euclidDist p r ≤ euclidDist p q + euclidDist q r
  -- Norm equivalence `L_∞ ≤ L_2 ≤ L_1 ≤ √2 · L_2`.
  normEquiv : ∀ p q : Pt,
    linfDist p q ≤ euclidDist p q ∧
    euclidDist p q ≤ l1Dist p q ∧
    l1Dist p q ≤ Real.sqrt 2 * euclidDist p q
  -- Triangle-inequality shortcutting of any closed walk visiting `P`.
  walkShortcut : ∀ {n : ℕ} (P : Fin n → Pt) (w : List Pt),
    VisitsAll P w → ∃ σ : Tour n, tourLen P σ ≤ closedWalkLen w
  -- Hierholzer Eulerian circuit extraction & shortcutting.
  eulerianShortcut : ∀ {α : Type} [DecidableEq α] {n : ℕ} (P : Fin n → Pt) (coord : α → Pt)
    (E : List (α × α)), E ≠ [] → IsEulerian E → IsConnectedEdges E →
    (∀ i : Fin n, ∃ x : α, Incident E x ∧ coord x = P i) →
    ∃ σ : Tour n, tourLen P σ ≤ edgeListLen coord E
  -- Bounding-box diameter lower bound `2 · diam(P) ≤ optTourLen P`.
  twoDiamLB : ∀ {n : ℕ} (hn : 0 < n) (P : Fin n → Pt), 2 * diam hn P ≤ optTourLen P
  -- Arora's Perturbation / Grid-Rounding Lemma.
  perturbation : ∀ {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Pt),
    0 < diam (by omega : 0 < n) P → ∀ {ε : ℝ}, 0 < ε →
    ∃ (k : ℕ) (α : ℝ) (P_grid P_snap : Fin n → Pt),
      1 ≤ k ∧
      2 ^ k ≤ max 4 (4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)) ∧
      0 < α ∧
      IsGridInstance (2 ^ k) P_grid ∧
      (∀ i : Fin n, euclidDist (P i) (P_snap i) ≤ ε * optTourLen P / (4 * (n : ℝ))) ∧
      |optTourLen P_snap - optTourLen P| ≤ (ε / 2) * optTourLen P ∧
      (∀ σ : Tour n, tourLen P_grid σ = α * tourLen P_snap σ) ∧
      optTourLen P_grid = α * optTourLen P_snap ∧
      (∀ i j : Fin n, P_grid i ≠ P_grid j → 1 ≤ euclidDist (P_grid i) (P_grid j))

/-- Package 2: Randomly shifted quadtree, downward nested portals, Arora's Patching Lemma,
exact crossing-sum identity, and random-shift expectation / good-shift existence. -/
structure Arora98QuadtreeAndPatchingPackage : Prop where
  -- Every `{0, ..., 2^k - 1}²` grid point lies strictly inside the shifted root square.
  rootContains : ∀ {k : ℕ} (qt : ShiftedQuadtree k) (gx gy : ℕ),
    gx < 2 ^ k → gy < 2 ^ k → (rootSquare k).containsStrict qt ((gx : ℝ), (gy : ℝ))
  -- Downward nesting of `2 * m₀ + 1` equispaced parent portals into child half-segments.
  portalNesting : ∀ (u s : ℝ) {m₀ : ℕ} (_hm : 1 ≤ m₀) (p : Fin (2 * m₀ + 1)),
    (∃ q : Fin (2 * m₀ + 1), portalCoord u (s / 2) m₀ q = portalCoord u s m₀ p) ∨
    (∃ q : Fin (2 * m₀ + 1), portalCoord (u + s / 2) (s / 2) m₀ q = portalCoord u s m₀ p)
  -- Exact shifted-quadtree side-length sum identity `∑ z < 2^k, gridCellSide k z = (k / 2 + 1) * 2^k`.
  sideSumIdentity : ∀ k : ℕ,
    ∑ z ∈ Finset.range (2 ^ k), (gridCellSide k z : ℝ) = ((k : ℝ) / 2 + 1) * (2 ^ k : ℝ)
  -- Exact level-threshold cancellation `|{a | j ≤ lineHeight k (x + 1 + a)}| * 2^j = 2^k`.
  levelCancellation : ∀ (k j : ℕ), j ≤ k → ∀ x : Fin (2 ^ k),
    ∑ a : Fin (2 ^ k), (if j ≤ lineHeight k (x.val + 1 + a.val) then (2 ^ j : ℝ) else 0) =
      (2 ^ k : ℝ)
  -- Arora's Patching Lemma (`≤ 2` crossings, `≤ 3 · s` and `≤ 6 · s` added length, odd degrees, connected).
  patchingLemma : ∀ {t : ℕ} (ht : 1 ≤ t) (coord : Fin t → Pt) (s : ℝ), 0 ≤ s →
    (∑ i : Fin (t - 1),
      euclidDist (coord ⟨i.val, by omega⟩) (coord ⟨i.val + 1, by omega⟩)) ≤ s →
    ∃ alt : Bool,
      (keptCrossings t ht alt).length = (if t % 2 = 1 then 1 else 2) ∧
      (keptCrossings t ht alt).length ≤ 2 ∧
      edgeListLen (Sum.elim coord coord) (patchedSegmentEdges t ht alt) ≤ 3 * s ∧
      edgeListLen (Sum.elim coord coord) (patchedSegmentEdges t ht alt) ≤ 6 * s ∧
      (∀ v : PatchNode t, Odd (edgeDegree (patchedSegmentEdges t ht alt) v)) ∧
      (∀ u v : PatchNode t, EdgeReach (patchedSegmentEdges t ht alt) u v)
  -- Exact grid-tour crossing sum `∑ t_V + ∑ t_H = L₁(T) ≤ √2 · len(T)`.
  crossingSumEqL1 : ∀ {n L : ℕ} (P : Fin n → Pt) (gx gy : Fin n → ℕ),
    (∀ i : Fin n, gx i < L ∧ gy i < L ∧ P i = ((gx i : ℝ), (gy i : ℝ))) →
    ∀ σ : Tour n,
      (∑ c : Fin L, (tourEdgeVCrossings gx σ c.val : ℝ)) +
        (∑ d : Fin L, (tourEdgeHCrossings gy σ d.val : ℝ)) = tourL1Len P σ ∧
      (∑ c : Fin L, (tourEdgeVCrossings gx σ c.val : ℝ)) +
        (∑ d : Fin L, (tourEdgeHCrossings gy σ d.val : ℝ)) ≤ Real.sqrt 2 * tourLen P σ
  -- Random-shift expectation bound and deterministic existence of a good shift `(a*, b*)`.
  expectedShiftedCrossings : ∀ {n k r m₀ : ℕ}, 3 ≤ r → 1 ≤ m₀ →
    ∀ (P : Fin n → Pt) (gx gy : Fin n → ℕ),
    (∀ i : Fin n, gx i < 2 ^ k ∧ gy i < 2 ^ k ∧ P i = ((gx i : ℝ), (gy i : ℝ))) →
    ∀ (σ : Tour n) (vLeaf hLeaf : Fin (2 ^ k) → Fin (2 ^ k) → List ℕ),
    (∀ b x, (vLeaf b x).sum = tourEdgeVCrossings gx σ x.val) →
    (∀ a y, (hLeaf a y).sum = tourEdgeHCrossings gy σ y.val) →
    ∃ a b : Fin (2 ^ k),
      shiftedTourCost r m₀ vLeaf hLeaf a b ≤
        (3 / ((r - 1 : ℕ) : ℝ) + ((k : ℝ) + 2) / (4 * (m₀ : ℝ))) * Real.sqrt 2 * tourLen P σ

/-- Package 3: Arora's Structure Theorem, exact quadtree DP optimality, polynomial `n ^ O(1 / ε)`
table-size bound, deterministic PTAS, and sharpness / concrete witnesses. -/
structure Arora98StructureDPAndSharpnessPackage : Prop where
  -- Exact DP state-space cardinality `(m + 1) ^ (4 * r) * (4 * r)!`.
  dpStateCard : ∀ m₀ r : ℕ,
    Fintype.card (DPState m₀ r) = ((2 * m₀ + 1) + 1) ^ (4 * r) * Nat.factorial (4 * r)
  -- Exact bottom-up quadtree DP realizability and global optimality.
  dpOptimality : ∀ {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ) (P : Fin n → Pt)
    (h : ℕ) (ix iy : ℤ) (st : DPState m₀ r),
    (∀ val : ℝ, aroraQuadtreeDP qt m₀ r P h ix iy st = some val →
      ∃ T : PortalTourTree qt m₀ r P h ix iy st, T.totalLen = val) ∧
    (∀ T : PortalTourTree qt m₀ r P h ix iy st,
      ∃ val : ℝ, aroraQuadtreeDP qt m₀ r P h ix iy st = some val ∧ val ≤ T.totalLen)
  -- Explicit `n ^ O(1 / ε)` polynomial derandomized DP table size.
  dpPolyBound : ∀ {ε : ℝ}, 0 < ε →
    ∃ (C d : ℕ),
      d = 4 * aroraR ε + 4 ∧
      ∀ (n k : ℕ),
        2 ^ k ≤ max 4 (4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)) →
        aroraDPTableSize k (aroraM0 k ε) (aroraR ε) ≤ C * (n + 1) ^ d
  -- Flagship Theorem 1: Arora's Structure Theorem.
  structureTheorem : ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
    ∀ (P : Fin n → Pt), IsGridInstance (2 ^ k) P → ∀ {ε : ℝ}, 0 < ε →
    ∃ (qt : ShiftedQuadtree k) (T_portal : PortalRespectingTour qt (aroraM0 k ε) (aroraR ε) P),
      T_portal.totalLen ≤ (1 + ε) * optTourLen P
  -- Flagship Theorem 2: Deterministic `(1 + ε)` Euclidean TSP PTAS in time `n ^ O(1 / ε)`.
  euclideanPTAS : ∀ {ε : ℝ}, 0 < ε →
    let ε' : ℝ := min (ε / 4) 1
    ∃ (C d : ℕ),
      d = 4 * aroraR ε' + 4 ∧
      ∀ {n : ℕ} (_hn : 2 ≤ n) (P : Fin n → Pt),
        (∃ σ : Tour n, tourLen P σ ≤ (1 + ε) * optTourLen P) ∧
        (0 < diam (by omega : 0 < n) P →
          ∃ (k : ℕ) (P_grid : Fin n → Pt) (qt : ShiftedQuadtree k)
            (_T_portal : PortalRespectingTour qt (aroraM0 k ε') (aroraR ε') P_grid)
            (σ : Tour n),
            1 ≤ k ∧
            IsGridInstance (2 ^ k) P_grid ∧
            aroraDPTableSize k (aroraM0 k ε') (aroraR ε') ≤ C * (n + 1) ^ d ∧
            tourLen P σ ≤ (1 + ε) * optTourLen P)
  -- Flagship Theorem 3: Non-metric `HAM-CYCLE` gap, bad-shift contrast, and concrete witnesses.
  sharpnessAndWitnesses :
    (∀ {n : ℕ} (_hn : 3 ≤ n) (adj : Fin n → Fin n → Prop) [DecidableRel adj] {c : ℝ} (_hc : 1 ≤ c),
      (HasHamCycle adj → optWeightedTourLen (hamGapWeight adj c) ≤ (n : ℝ)) ∧
      (¬ HasHamCycle adj → c * (n : ℝ) < optWeightedTourLen (hamGapWeight adj c))) ∧
    (∀ {k : ℕ} (_hk : 2 ≤ k),
      optTourLen (badShiftPts k) = 2 ∧
      gridCellSide k ((2 ^ (k - 1) - 1) + 1 + 0) = 2 ^ (k - 1) ∧
      gridCellSide k ((2 ^ (k - 1) - 1) + 1 + 1) = 1) ∧
    optTourLen unitSquarePts = 4 ∧
    optTourLen rightTriPts = 12 ∧
    (∃ alt : Bool,
      (keptCrossings 4 (by decide) alt).length = 2 ∧
      edgeListLen (Sum.elim fourCrossingPts fourCrossingPts)
        (patchedSegmentEdges 4 (by decide) alt) ≤ 3)

/-! ## Section 2: Five Live Cross-Module Complexity Bridges -/

/-- **Bridge 1 (`arora98_bridge_independent_set_proof_complexity`):**
Contrasts Arora's `n ^ O(1 / ε)` geometric PTAS for planar Euclidean TSP (and the non-metric
`HAM-CYCLE` inapproximability gap) against the Beame–Impagliazzo–Sabharwal `2 ^ Ω(n)` Resolution
and `CDCL + Restarts` proof-complexity hardness atlas for sparse and random graph Independent Set
and Vertex Cover (`PNP.GraphIndependentSetProofComplexityAtlas`). -/
theorem arora98_bridge_independent_set_proof_complexity :
    PNP.GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C d : ℕ, d = 4 * aroraR ε + 4 ∧
      ∀ n k : ℕ, 2 ^ k ≤ max 4 (4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)) →
        aroraDPTableSize k (aroraM0 k ε) (aroraR ε) ≤ C * (n + 1) ^ d) ∧
    (∀ {n : ℕ}, 3 ≤ n → ∀ (adj : Fin n → Fin n → Prop) [DecidableRel adj] {c : ℝ}, 1 ≤ c →
      (HasHamCycle adj → optWeightedTourLen (hamGapWeight adj c) ≤ (n : ℝ)) ∧
      (¬ HasHamCycle adj → c * (n : ℝ) < optWeightedTourLen (hamGapWeight adj c))) :=
  ⟨PNP.GraphIndependentSetProofComplexityAtlas.graph_independent_set_proof_complexity_grand_atlas,
   fun hε => aroraQuadtreeDP_poly_bound hε,
   fun hn adj _ _ hc =>
     let h := general_tsp_hamCycle_gap hn adj hc
     ⟨h.1, h.2.1⟩⟩

/-- **Bridge 2 (`arora98_bridge_self_reducible_pspace`):**
Pairs Arora's deterministic `(1 + ε)` Euclidean TSP PTAS (tractable approximation for every fixed
`ε > 0`) with the uniform-oracle `TQBF` / `PSPACE` collapse refutation in
`PNP.SelfReduciblePSPACE` (`no_uniform_qbf_collapsing_solver`), contrasting geometric PTAS
approximation against exact `PSPACE` / `QBF` decision barriers. -/
theorem arora98_bridge_self_reducible_pspace :
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) =
            some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 2 ≤ n → ∀ P : Fin n → Pt,
      ∃ σ : Tour n, tourLen P σ ≤ (1 + ε) * optTourLen P) :=
  ⟨PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun {_ε} hε {_n} hn P =>
     let ⟨_, _, _, hall⟩ := arora98_euclidean_tsp_ptas hε
     (hall hn P).1⟩

/-- **Bridge 3 (`arora98_bridge_cks_alternation`):**
Connects Arora's polynomial-time (`n ^ O(1 / ε)`) bottom-up quadtree dynamic programming
evaluation (`aroraQuadtreeDP_eq_min_portal_tour`, `aroraQuadtreeDP_poly_bound`) to the
Chandra–Kozen–Stockmeyer `ALOGSPACE = P` two-way simulation framework in
`PNP.CKSAPTimeEqPSPACETheorem` (`alogspace_p_simulations`). -/
theorem arora98_bridge_cks_alternation :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : TapeATM Q Γ) (c b : ℕ),
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ labels (M.toATM x)
            (cfgSet x.length (c * Nat.log 2 x.length + c))
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
            Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
              ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
          fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : DTM1 Q Γ)
        (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ) (k : ℕ),
        ∀ x : List Bool,
          (L x = true ↔
            (tableauATM (M.tableau (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
              (2 * T x.length + 1) (.root (T x.length)) = true) ∧
          (tableauATM (M.tableau (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
            TabCfg.size
            (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length)))) ∧
    (∀ {n k : ℕ} (qt : ShiftedQuadtree k) (m₀ r : ℕ) (P : Fin n → Pt)
      (h : ℕ) (ix iy : ℤ) (st : DPState m₀ r),
      (∀ val : ℝ, aroraQuadtreeDP qt m₀ r P h ix iy st = some val →
        ∃ T : PortalTourTree qt m₀ r P h ix iy st, T.totalLen = val) ∧
      (∀ T : PortalTourTree qt m₀ r P h ix iy st,
        ∃ val : ℝ, aroraQuadtreeDP qt m₀ r P h ix iy st = some val ∧ val ≤ T.totalLen)) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations,
   fun qt m₀ r P h ix iy st => aroraQuadtreeDP_eq_min_portal_tour qt m₀ r P h ix iy st⟩

/-- **Bridge 4 (`arora98_bridge_sat_time_space_tradeoff`):**
Contrasts Arora's `n ^ O(1 / ε)` polynomial-time geometric PTAS against the Fortnow–Van Melkebeek
/ Williams SAT time-space indirect-diagonalization ceiling (`c ≥ 2`) and explicit `barrierModel`
in `PNP.SATTimeSpaceTradeoff`. -/
theorem arora98_bridge_sat_time_space_tradeoff :
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C d : ℕ, d = 4 * aroraR ε + 4 ∧
      ∀ n k : ℕ, 2 ^ k ≤ max 4 (4 * Nat.ceil (4 * Real.sqrt 2 * (n : ℝ) / ε)) →
        aroraDPTableSize k (aroraM0 k ε) (aroraR ε) ≤ C * (n + 1) ^ d) :=
  ⟨fun D c ε a₀ hD hc hε ha =>
      PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   fun hε => aroraQuadtreeDP_poly_bound hε⟩

/-- **Bridge 5 (`arora98_bridge_grand_barrier_synthesis`):**
Integrates Arora's Euclidean TSP PTAS and non-metric TSP `HAM-CYCLE` sharpness gap into the
repository's seven-way `¬ InP satWord` equivalence (`PNP.GrandBarrierSynthesis`). -/
theorem arora98_bridge_grand_barrier_synthesis :
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
      (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
        ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
      (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    (optTourLen unitSquarePts = 4 ∧ optTourLen rightTriPts = 12) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 2 ≤ n → ∀ P : Fin n → Pt,
      ∃ σ : Tour n, tourLen P σ ≤ (1 + ε) * optTourLen P) :=
  ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   ⟨unitSquare_optTourLen, rightTri_optTourLen⟩,
   fun {_ε} hε {_n} hn P =>
     let ⟨_, _, _, hall⟩ := arora98_euclidean_tsp_ptas hε
     (hall hn P).1⟩

/-! ## Section 3: Master Atlas Unification -/

/-- Package 4: Combined five-bridge cross-module complexity synthesis. -/
structure Arora98CrossModuleBridgesPackage : Prop where
  -- Bridge 1: Independent-Set / Vertex-Cover proof-complexity hardness contrast.
  indSetBridge :
    PNP.GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage
  -- Bridge 2: Uniform-oracle `TQBF` / `PSPACE` collapse refutation contrast.
  pspaceBridge :
    ¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) =
            some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)
  -- Bridge 3: CKS `ALOGSPACE = P` alternation simulation bridge.
  cksBridge :
    ∀ L, PNP.CKSAPTimeEqPSPACETheorem.PTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : DTM1 Q Γ)
        (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ) (k : ℕ),
        ∀ x : List Bool,
          (L x = true ↔
            (tableauATM (M.tableau (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
              (2 * T x.length + 1) (.root (T x.length)) = true) ∧
          (tableauATM (M.tableau (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
            TabCfg.size
            (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length))
  -- Bridge 4: SAT time-space indirect-diagonalization barrier model.
  timeSpaceBridge :
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0
  -- Bridge 5: Seven-way `¬ InP satWord` grand barrier equivalence.
  grandBarrierBridge :
    (¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])

/-- Complete Arora (1998) Euclidean TSP PTAS Grand Atlas record. -/
structure EuclideanTSPPTASArora98AtlasPackage : Prop where
  -- Metric geometry, Hierholzer shortcutting, `OPT ≥ 2 · diam`, and Perturbation Lemma.
  metricAndPerturbation : Arora98MetricAndPerturbationPackage
  -- Randomly shifted quadtree, nested portals, Patching Lemma, and shift expectations.
  quadtreeAndPatching : Arora98QuadtreeAndPatchingPackage
  -- Structure Theorem, exact quadtree DP, `n ^ O(1 / ε)` PTAS, and sharpness witnesses.
  structureDPAndSharpness : Arora98StructureDPAndSharpnessPackage
  -- Five live cross-module complexity bridges.
  crossModuleBridges : Arora98CrossModuleBridgesPackage

/-- Instantiation of `Arora98MetricAndPerturbationPackage`. -/
theorem arora98_metric_and_perturbation_package : Arora98MetricAndPerturbationPackage where
  triangle := euclidDist_triangle
  normEquiv := fun p q =>
    ⟨linfDist_le_euclidDist p q, euclidDist_le_l1Dist p q, l1Dist_le_sqrt_two_mul_euclidDist p q⟩
  walkShortcut := fun P w hvis => exists_tour_of_closedWalk P w hvis
  eulerianShortcut := fun P coord E hne hE hconn hcov =>
    eulerian_shortcut_le P coord E hne hE hconn hcov
  twoDiamLB := fun hn P => opt_ge_two_diam hn P
  perturbation := fun {_n} hn P hdiam {_ε} hε => arora98_perturbation_lemma hn P hdiam hε

/-- Instantiation of `Arora98QuadtreeAndPatchingPackage`. -/
theorem arora98_quadtree_and_patching_package : Arora98QuadtreeAndPatchingPackage where
  rootContains := fun qt gx gy hgx hgy => gridPt_mem_rootSquare qt gx gy hgx hgy
  portalNesting := fun u s {_m₀} hm p => parentPortal_is_childPortal u s hm p
  sideSumIdentity := sum_gridCellSide
  levelCancellation := fun k j hj x => sum_pow_if_le_lineHeight_shifted k j hj x
  patchingLemma := fun ht coord s hs htele => arora98_patching_lemma ht coord s hs htele
  crossingSumEqL1 := fun P gx gy hP σ => tour_crossings_sum_eq_l1 P gx gy hP σ
  expectedShiftedCrossings := fun hr hm P gx gy hP σ vLeaf hLeaf hvSum hhSum =>
    (arora98_expected_shifted_crossings hr hm P gx gy hP σ vLeaf hLeaf hvSum hhSum).2

/-- Instantiation of `Arora98StructureDPAndSharpnessPackage`. -/
theorem arora98_structure_dp_and_sharpness_package : Arora98StructureDPAndSharpnessPackage where
  dpStateCard := card_dpState_eq
  dpOptimality := fun qt m₀ r P h ix iy st =>
    aroraQuadtreeDP_eq_min_portal_tour qt m₀ r P h ix iy st
  dpPolyBound := fun hε => aroraQuadtreeDP_poly_bound hε
  structureTheorem := fun {_n _k} hn hk P hgrid {_ε} hε =>
    arora98_structure_theorem hn hk P hgrid hε
  euclideanPTAS := fun hε => arora98_euclidean_tsp_ptas hε
  sharpnessAndWitnesses := arora98_sharpness_and_concrete_witnesses

/-- Instantiation of `Arora98CrossModuleBridgesPackage`. -/
theorem arora98_cross_module_bridges_package : Arora98CrossModuleBridgesPackage where
  indSetBridge :=
    PNP.GraphIndependentSetProofComplexityAtlas.graph_independent_set_proof_complexity_grand_atlas
  pspaceBridge := PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver
  cksBridge := PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.2
  timeSpaceBridge := PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model
  grandBarrierBridge := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1

/-- **Grand Arora (1998) Euclidean TSP PTAS Atlas (`euclidean_tsp_ptas_arora98_grand_atlas`):**
Master Lean 4 unification of Arora's 1998 planar Euclidean TSP `PTAS` (grid perturbation,
randomly shifted quadtree, Patching Lemma, random-shift expectations, Structure Theorem, exact
bottom-up quadtree dynamic programming, explicit `n ^ O(1 / ε)` polynomial runtime bound,
non-metric `HAM-CYCLE` sharpness gap, bad-shift counterexample, and kernel-verified concrete
witnesses) with five live complexity-theoretic bridge modules. -/
theorem euclidean_tsp_ptas_arora98_grand_atlas : EuclideanTSPPTASArora98AtlasPackage where
  metricAndPerturbation := arora98_metric_and_perturbation_package
  quadtreeAndPatching := arora98_quadtree_and_patching_package
  structureDPAndSharpness := arora98_structure_dp_and_sharpness_package
  crossModuleBridges := arora98_cross_module_bridges_package

end PNP.EuclideanTSPPTASArora98Atlas
