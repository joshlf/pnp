/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.HastadGridTseitinLowerBound
import PNP.AC0FregeDepthHierarchyAtlas
import PNP.AC0ModPFregeCountingSeparations
import PNP.BranchWidthResolutionDichotomyAtlas

/-!
# Atlas: Tseitin Formulas on the Torus Across Resolution, Decision Trees, and Bounded-Depth Frege

This module collects the results about the `N × N` torus Tseitin formula `grid2DTseitinCNF N hN`
proved in `PNP.GridTseitinBlockAndKTreeCore`, `PNP.HastadGridTseitinSwitchingCore`, and
`PNP.HastadGridTseitinLowerBound`, and places them next to the existing constant-depth Frege
separations.

## Main results

- `torus_kConsistency`: for `4 ≤ k < N / 9` the torus formula has a `(k + 1)`-consistency family,
  so Spoiler cannot win the existential `(k + 1)`-pebble game and there is no narrow refutation of
  width `k` (Atserias–Dalmau duality applied to the width lower bound).
- `gridTseitin_ac0Frege_grand_atlas`: one statement bundling
  1. unsatisfiability, clause width `≤ 4`, and the `2 N²` variable count;
  2. the isoperimetric inequality of the torus;
  3. block coarsening preserves the odd total charge;
  4. DAG resolution width `≥ N / 9`, tree-like resolution size `≥ 2 ^ (N / 9 - 4)`, and decision
     tree height `≥ N / 9 - 4` for the search problem;
  5. the pebble-game consistency above;
  6. the unconditional depth-`d` `AC⁰`-Frege lower bound `2 ^ natRoot E ((N - 3) / 3) / 1585`;
  7. linear `Res(⊕)`, polynomial depth-`6` `AC⁰[2]`-Frege, and quasipolynomial Stabbing Planes
     refutations of the same formulas;
  8. from the constant-depth Frege atlas: `AC⁰[2]`-Frege strictly `p`-simulates `AC⁰`-Frege at
     every depth `d ≥ 1`, and the same holds for `AC⁰[3]`-Frege.

The grid switching lemma that gives Håstad's sharper exponent `N ^ Ω(1 / d)` is not part of this
atlas; see the module documentation of `PNP.HastadGridTseitinLowerBound`.
-/

namespace PNP.GridTseitinAC0FregeAtlas

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence PNP.AC02FregeWRPBarrier PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound PNP.AC0FregeTseitinSeparations PNP.ModularFregeCore
open PNP.ExistentialPebbleConsistencyCore PNP.AtseriasDalmauWidthDuality
open PNP.GridTseitinBlockAndKTreeCore PNP.HastadGridTseitinSwitchingCore
open PNP.HastadGridTseitinLowerBound

/-- **Pebble-game consistency on the torus.**  For `4 ≤ k < N / 9`, the torus formula has a
`(k + 1)`-consistency family, Spoiler does not win the existential `(k + 1)`-pebble game, and there
is no resolution refutation of width `k`. -/
theorem torus_kConsistency (N : Nat) (hN : 2 ≤ N) (k : Nat) (hk4 : 4 ≤ k) (hk : k < N / 9) :
    Nonempty (KConsistencyFamily (grid2DTseitinCNF N hN) (k + 1)) ∧
    ¬ SpoilerWinsPebbleGame (grid2DTseitinCNF N hN) (k + 1) ∧
    ¬ HasNarrowWidthRefutation (grid2DTseitinCNF N hN) k := by
  have hcnfw : cnfWidth (grid2DTseitinCNF N hN) ≤ k := (grid2DTseitinCNF_width_le N hN).trans hk4
  have hno_narrow : ¬ HasNarrowWidthRefutation (grid2DTseitinCNF N hN) k := by
    rw [hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcnfw]
    rintro ⟨π, hπ⟩
    have := grid2DTseitin_dagRes_width_lb N hN π
    omega
  have hduality := atserias_dalmau_width_duality (grid2DTseitinCNF N hN) k
  exact ⟨hduality.2.2.mp hno_narrow, fun hs => hno_narrow (hduality.1.mpr hs), hno_narrow⟩

/-- **Grand atlas for the torus Tseitin formula** (see the module documentation for the list of
components). -/
theorem gridTseitin_ac0Frege_grand_atlas :
    -- 1. basic properties
    (∀ (N : Nat) (hN : 2 ≤ N), (grid2DTseitinCNF N hN).Unsatisfiable ∧
      cnfWidth (grid2DTseitinCNF N hN) ≤ 4 ∧ (torus2D N hN).numE = 2 * (N * N)) ∧
    -- 2. isoperimetry
    (∀ (N : Nat) (hN : 2 ≤ N) (S : List (Fin (torus2D N hN).numV)), S.Nodup →
      (torus2D N hN).numV / 3 < S.length → S.length ≤ 2 * (torus2D N hN).numV / 3 →
      N / 9 ≤ (cutEdges (torus2D N hN) S).length) ∧
    -- 3. coarsening
    (∀ (m b : Nat) (hm : 0 < m) (hb : 0 < b) (hN : 2 ≤ m * b),
      xorList (blockCharge (torus2D (m * b) hN) (torusBlockOf m b hm hb)
        (vertexZeroCharge (torus2D (m * b) hN))) (List.finRange (m * m)) = true) ∧
    -- 4. resolution and decision trees
    (∀ (N : Nat) (hN : 2 ≤ N),
      (∀ π : DAGResProof (grid2DTseitinCNF N hN), N / 9 ≤ π.width) ∧
      (∀ t : TreeResProof (grid2DTseitinCNF N hN), 2 ^ (N / 9 - 4) ≤ t.tree.leaves) ∧
      (∀ T : DPLLRefutation (grid2DTseitinCNF N hN), N / 9 - 4 ≤ dpllHeight T.tree)) ∧
    -- 5. pebble games
    (∀ (N : Nat) (hN : 2 ≤ N) (k : Nat), 4 ≤ k → k < N / 9 →
      Nonempty (KConsistencyFamily (grid2DTseitinCNF N hN) (k + 1)) ∧
      ¬ SpoilerWinsPebbleGame (grid2DTseitinCNF N hN) (k + 1)) ∧
    -- 6. bounded-depth Frege lower bound
    (∀ d : Nat,
      let d' := max d 2
      let E₀ := 5 ^ (d' + 4)
      let E := 5 ^ (d' + 5)
      let N₀ := (200 * E₀ ^ 2) ^ E
      ∀ (N : Nat) (hN : 2 ≤ N), N₀ ≤ (N - 3) / 3 →
        ∀ π : AC0FregeRefutation (grid2DTseitinCNF N hN) d,
          2 ^ natRoot E ((N - 3) / 3) ≤ π.symbolSize * 1585) ∧
    -- 7. upper bounds
    (∀ (N : Nat) (hN : 2 ≤ N),
      (∃ π : ParityExtendedResProof (grid2DTseitinCNF N hN), π.size ≤ 2 * (N * N) + 1) ∧
      (∃ π : AC02BoundedProof (grid2DTseitinCNF N hN) 6,
        π.proof.stepCount ≤ 4200 * N ^ 4 ∧ π.proof.symbolSize ≤ 1000000 * N ^ 6) ∧
      (∃ π : PNP.StabbingPlanes.StabbingPlanesProof (grid2DTseitinCNF N hN),
        PNP.StabbingPlanes.spDepth π ≤
          (Nat.log 2 (N * N + 1) + 2) * (Nat.log 2 (2 * (2 * (N * N)) + 1) + 1) + 4)) ∧
    -- 8. constant-depth Frege with modular counting gates
    (∀ d : Nat, 1 ≤ d →
      StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, 1 ≤ d →
      StrictPSimulates (ac0ModPFregeSystem 3 d (by decide)) (ac0PKFregeSystem d)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun N hN => ⟨grid2DTseitinCNF_unsat N hN, grid2DTseitinCNF_width_le N hN, rfl⟩,
    fun N hN S hnd hlo hhi => torus2D_expansion N hN S hnd hlo hhi,
    fun m b hm hb hN => torus_coarsened_charge_odd m b hm hb hN,
    fun N hN => ⟨grid2DTseitin_dagRes_width_lb N hN, grid2DTseitin_treeRes_size_lb N hN,
      gridTseitin_shallow_dt_lb N hN⟩,
    fun N hN k hk4 hk => ⟨(torus_kConsistency N hN k hk4 hk).1, (torus_kConsistency N hN k hk4 hk).2.1⟩,
    grid2DTseitin_ac0Frege_lower_bound,
    fun N hN => ⟨grid2DTseitin_parity_refutation_linear N hN, grid2DTseitin_ac02_poly_refutation N hN,
      (grid2DTseitin_sp_quasipoly N hN).imp fun _ h => h.1⟩,
    PNP.AC0FregeDepthHierarchyAtlas.ac0Frege_depth_hierarchy_grand_atlas.2.2.2.2.2.2.1,
    (PNP.AC0ModPFregeCountingSeparations.ac0ModPFrege_counting_and_smolensky_bundle 3 2
      (by decide)).2.2.1⟩

end PNP.GridTseitinAC0FregeAtlas
