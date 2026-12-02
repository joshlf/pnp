/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PTCOmegaNOverLogNPebblingLB
import PNP.NarrowSpaciousPebblingCore

/-!
# Atlas: Linear-Size Superconcentrators and Paul–Tarjan–Celoni `Ω(n / log n)` Black Pebbling

This capstone atlas unites the three preceding modules on linear-size fan-in-2 superconcentrators,
the Paul–Tarjan–Celoni (1976/1977) / Gilbert–Tarjan (1978) `Ω(n / log n)` black-pebbling lower
bound, and the resulting Ben-Sasson–Impagliazzo–Wigderson (2004) near-optimal tree-like versus
DAG-like resolution separation, placing them alongside existing pebbling-formula results for
unsubstituted (`pebCNF`) and `OR₂`-substituted (`pebOR2CNF`) contradictions.

## Pillars assembled

1. **Valiant–Pippenger linear-size fan-in-2 superconcentrators (`valiant_pippenger_superconcentrator_landscape`):**
   - For every `n ≥ 4`, a bounded-degree (`≤ 12`) bipartite `(n, ⌈3n/4⌉)`-concentrator exists via
     finite probabilistic counting (`exists_bipConcentrator`).
   - For every `n`, `valiantSC n` is a fan-in-2 `n`-input/`n`-output DAG of size `≤ 512 * n`
     satisfying the superconcentrator vertex-cut property `IsSuperconcentratorCut (valiantSC n)`.
   - Every black pebbling interval on a superconcentrator whose initial pebble count is below the
     number of outputs pebbled forces a linear number of newly placed inputs
     (`superconcentrator_pebbling_bottleneck`).
2. **Tight `Θ(m / log m)` Paul–Tarjan–Celoni black pebbling (`ptc_black_pebbling_tight_landscape`):**
   - The recursive family `ptcGraph i` (`N(i) = 200 * 2 ^ i`, size `≤ 204800 * (i + 1) * 2 ^ i`)
     satisfies the two-endpoint interval-accounting invariant `ptc_interval_lemma`.
   - At scale `ptcScale m = Nat.log 2 (m / (Nat.log 2 m + 1))`, `ptcPebDAG m` has linear size
     `m ≤ numVerts ≤ 205002 * (m + 1)`, black pebbling lower bound
     `m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)`, and matching upper bound
     `BlackPebblable (ptcPebDAG m) (206000 * (m / (Nat.log 2 m + 1) + 1) + 3)`.
   - Concrete inhabitant `ptcHardBlackPebblingFamily : HardBlackPebblingFamily`.
   - General fan-in-2 Valiant-cut black pebbling upper bound (`pebDAG_cut_height_blackPebblable`
     and `pebDAG_valiant_black_pebbling_ub`).
3. **BSIW exponential tree-like vs. linear DAG-like resolution separation (`bsiw_tree_vs_dag_separation_landscape`):**
   - Exact reduction `¬ Surv G (emptyLab G) k → BlackPebblable G k` (`blackPebblable_of_not_surv`).
   - Concrete inhabitant `ptcHardVertexGameFamily : HardVertexGameFamily`.
   - Explicit `6`-CNF family `pebXorCNF (ptcPebDAG m)` with `O(m)` clauses and `O(m)` DAG-like
     refutations, while every tree-like refutation needs at least
     `2 ^ (m / (5 * (Nat.log 2 m + 1)))` leaves (`bsiw_ptc_near_optimal_separation`).
   - Contrast with unsubstituted `pebCNF (ptcPebDAG m)`, which has a `2`-pebble Galesi–Thapen
     strategy and linear-size narrow-width-`≤ 2` DAG-like refutations.
4. **Substitution and black–white pebbling context (`pebbling_substitution_contrast_landscape`):**
   - On `ptcPebDAG m`, `pebOR2CNF (ptcPebDAG m)` is an unsatisfiable `4`-CNF with linear-length
     constant-width-`≤ 4` DAG and blackboard refutations, and every subconfiguration derivation
     bounds `bwPebCost` from above (`bwPebCost_le_subcfgDeriv_peak`), alongside the `Ω(h)`
     black–white pebbling lower bound on complete binary trees (`bwPeb_tree_lower_bound`).

## Honest scope

- **General-DAG upper bound vs. family-specific tightness:** For arbitrary fan-in-2 `PebDAG`s,
  this development derives the Valiant-cut black pebbling upper bound `O(N log log N / log N)` via
  `pebDAG_valiant_depth_reduction`; the Hopcroft–Paul–Valiant (1977) general-DAG `O(N / log N)`
  upper bound is not formalized. On the constructed family `ptcPebDAG m` itself, the recursive
  pebbling upper bound is exact `O(m / log m)`, matching the `Ω(m / log m)` lower bound up to
  constants.
- **Black vs. black–white pebbling:** The `Ω(m / log m)` lower bound proved here is for *black*
  pebbling (`BlackPebblable`) and the BSIW vertex-decision game (`Surv`). It does not formalize a
  matching `Ω(m / log m)` lower bound for *black–white* pebbling (`bwPebCost`) on `ptcPebDAG m`.

## References

- Leslie G. Valiant (1976), *Graph-theoretic properties in computational complexity*, J. Comput.
  Syst. Sci. 13(3), 278–285.
- Nicholas Pippenger (1977), *Superconcentrators*, SIAM J. Comput. 6(2), 298–304.
- Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10(1), 239–251 (`doi:10.1007/bf01683275`).
- John R. Gilbert and Robert Endre Tarjan (1978), *Variations of a pebble game on graphs*,
  Technical Report STAN-CS-78-661, Stanford University.
- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *Near optimal separation of
  tree-like and general resolution*, Combinatorica 24(4), 585–603 (`doi:10.1007/s00493-004-0036-5`).
- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1), 59–121.
-/

namespace PNP

namespace SuperconcentratorPebblingAtlas

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.GalesiThapenPebbleGameCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.BSIWExpTreeVsLinearDAGSeparation
open PNP.NarrowSpaciousPebblingCore
open PNP.SuperconcentratorGraphCore
open PNP.PTCPebblingExpansionSubgraphCore
open PNP.PTCOmegaNOverLogNPebblingLB

/-- **Pillar 1: Valiant–Pippenger linear-size fan-in-2 superconcentrators and pebbling
bottleneck.** -/
theorem valiant_pippenger_superconcentrator_landscape :
    (∀ n : Nat, 4 ≤ n → Nonempty (BipConcentrator n ((3 * n + 3) / 4))) ∧
    (∀ n : Nat, (valiantSC n).size ≤ 512 * n ∧ IsSuperconcentratorCut (valiantSC n)) ∧
    (∀ {n : Nat} {H : IODAG n} {G : IdxDAG}, IsSuperconcentratorCut H →
      ∀ (φ : SubDAG H G) (P : PebSeq G) {σ τ : Nat}, τ ≤ P.len →
      ∀ (B : Finset (Fin n)), (∀ j ∈ B, PebbledIn P σ τ (φ.map (H.out j))) →
      (P.cfg σ ∩ φ.verts).card < B.card →
      ∃ A : Finset (Fin n),
        (∀ r ∈ A, NewlyPlacedIn P σ τ (φ.map (H.inp r))) ∧
        n ≤ A.card + (P.cfg σ ∩ φ.verts).card) :=
  ⟨fun n hn => exists_bipConcentrator n hn,
   fun n => ⟨valiantSC_size_le n, valiantSC_isSuperconcentrator n⟩,
   fun {_ _ _} hSC φ P {_ _} hτ B hB hlt =>
     superconcentrator_pebbling_bottleneck hSC φ P hτ B hB hlt⟩

/-- **Pillar 2: Paul–Tarjan–Celoni tight `Θ(m / log m)` black pebbling on linear-size fan-in-2
DAGs, concrete `HardBlackPebblingFamily`, and general Valiant-cut pebbling upper bound.** -/
theorem ptc_black_pebbling_tight_landscape :
    (∀ i : Nat, IsSuperconcentratorCut (ptcGraph i) ∧
      (ptcGraph i).size ≤ 204800 * (i + 1) * 2 ^ i) ∧
    (∀ m : Nat, m ≤ (ptcPebDAG m).numVerts ∧
      (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
      BlackPebblable (ptcPebDAG m) (206000 * (m / (Nat.log 2 m + 1) + 1) + 3) ∧
      ∀ s, BlackPebblable (ptcPebDAG m) s → m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)) ∧
    Nonempty HardBlackPebblingFamily ∧
    (∀ (G : PebDAG) (r : Nat), G.numVerts ≤ 2 ^ r → ∀ s, s ≤ r →
      ∃ k : Nat, k * (r - s + 1) ≤ 2 * s * G.numVerts ∧ BlackPebblable G (k + 2 ^ (r - s))) :=
  ⟨fun i => ⟨ptcGraph_isSuperconcentrator i, ptcGraph_size_le i⟩,
   ptcPebDAG_theta_n_over_log_n,
   ⟨ptcHardBlackPebblingFamily⟩,
   fun G r hN s hs => pebDAG_valiant_black_pebbling_ub G r hN s hs⟩

/-- **Pillar 3: Black pebbling to vertex-decision game reduction, concrete `HardVertexGameFamily`,
explicit BSIW `2 ^ Ω(m / log m)` vs. `O(m)` tree-vs-DAG resolution separation, and contrast with
unsubstituted `pebCNF`.** -/
theorem bsiw_tree_vs_dag_separation_landscape :
    (∀ (G : PebDAG) (k : Nat), ¬ BlackPebblable G k → Surv G (emptyLab G) k) ∧
    Nonempty HardVertexGameFamily ∧
    (∀ m : Nat,
      (pebXorCNF (ptcPebDAG m)).length ≤ 8 * (205002 * (m + 1)) + 2 ∧
      cnfWidth (pebXorCNF (ptcPebDAG m)) ≤ 6 ∧
      (∃ π : DAGResProof (pebXorCNF (ptcPebDAG m)),
        π.size ≤ 26 * (205002 * (m + 1)) + 6) ∧
      ∀ T : TreeResProof (pebXorCNF (ptcPebDAG m)),
        2 ^ (m / (5 * (Nat.log 2 m + 1))) ≤ T.tree.leaves) ∧
    (∀ m : Nat, GTPebbleGame (pebCNF (ptcPebDAG m)) 2 ∧
      ∃ π : DAGResProof (pebCNF (ptcPebDAG m)),
        π.size ≤ 3 * (ptcPebDAG m).numVerts + 2) := by
  refine ⟨surv_of_not_blackPebblable, ⟨ptcHardVertexGameFamily⟩,
    bsiw_ptc_near_optimal_separation, fun m => ?_⟩
  obtain ⟨hgt, π, hπ⟩ :=
    TreeVsDAGNearOptimalResolutionAtlas.tree_vs_dag_lower_bound_landscape.2.2.2.2 (ptcPebDAG m)
  exact ⟨hgt, π, hπ⟩

/-- **Pillar 4: Substitution and black–white pebbling context.**
On `ptcPebDAG m`, the `OR₂`-substituted formula `pebOR2CNF (ptcPebDAG m)` is an unsatisfiable
`4`-CNF with linear-size constant-width-`≤ 4` DAG-like refutations, while subconfiguration
derivations project to black–white pebbling traces (`bwPebCost_le_subcfgDeriv_peak`), alongside the
`Ω(h)` black–white pebbling lower bound on complete binary trees. -/
theorem pebbling_substitution_contrast_landscape :
    (∀ m : Nat, CNF.Unsatisfiable (pebOR2CNF (ptcPebDAG m)) ∧
      cnfWidth (pebOR2CNF (ptcPebDAG m)) ≤ 4 ∧
      ∃ π : DAGResProof (pebOR2CNF (ptcPebDAG m)),
        π.size ≤ 10 * (ptcPebDAG m).numVerts + 5 ∧ π.width ≤ 4) ∧
    (∀ {G : PebDAG} (D : SubcfgDeriv G), bwPebCost G ≤ D.peak) ∧
    (∀ (h : Nat) (hh : 1 ≤ h), 2 ≤ h → h / 2 + 2 ≤ bwPebCost (treePebDAG h hh)) :=
  ⟨fun m => ⟨pebOR2CNF_unsat (ptcPebDAG m), cnfWidth_pebOR2CNF_le_4 (ptcPebDAG m),
     pebOR2CNF_dagRes_linear_const_width (ptcPebDAG m)⟩,
   fun D => bwPebCost_le_subcfgDeriv_peak D,
   fun h hh hh2 => bwPeb_tree_lower_bound h hh hh2⟩

/-- **Grand Atlas: Superconcentrators, Paul–Tarjan–Celoni `Θ(n / log n)` Black Pebbling, and
BSIW Tree-vs-DAG Resolution Separation.** -/
theorem superconcentrator_pebbling_grand_atlas :
    (∀ n : Nat, (valiantSC n).size ≤ 512 * n ∧ IsSuperconcentratorCut (valiantSC n)) ∧
    (∀ m : Nat, m ≤ (ptcPebDAG m).numVerts ∧
      (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
      BlackPebblable (ptcPebDAG m) (206000 * (m / (Nat.log 2 m + 1) + 1) + 3) ∧
      ∀ s, BlackPebblable (ptcPebDAG m) s → m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)) ∧
    Nonempty HardBlackPebblingFamily ∧
    Nonempty HardVertexGameFamily ∧
    (∀ (G : PebDAG) (r : Nat), G.numVerts ≤ 2 ^ r → ∀ s, s ≤ r →
      ∃ k : Nat, k * (r - s + 1) ≤ 2 * s * G.numVerts ∧ BlackPebblable G (k + 2 ^ (r - s))) ∧
    (∀ m : Nat,
      (∃ π : DAGResProof (pebXorCNF (ptcPebDAG m)),
        π.size ≤ 26 * (205002 * (m + 1)) + 6) ∧
      ∀ T : TreeResProof (pebXorCNF (ptcPebDAG m)),
        2 ^ (m / (5 * (Nat.log 2 m + 1))) ≤ T.tree.leaves) := by
  obtain ⟨_, hSC, _⟩ := valiant_pippenger_superconcentrator_landscape
  obtain ⟨_, hTheta, hHBP, hVal⟩ := ptc_black_pebbling_tight_landscape
  obtain ⟨_, hHVG, hSep, _⟩ := bsiw_tree_vs_dag_separation_landscape
  exact ⟨hSC, hTheta, hHBP, hHVG, hVal, fun m =>
    let ⟨_, _, hπ, hT⟩ := hSep m
    ⟨hπ, hT⟩⟩

end SuperconcentratorPebblingAtlas

end PNP
