/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GalesiThapenDelayerLowerBounds

/-!
# Resolution and Pebbling Games Equivalence & Separation Grand Atlas

This capstone atlas unites Modules 1–3 (`PNP.GalesiThapenPebbleGameCore`,
`PNP.GalesiThapenGameUpperBoundsAndSearch`, `PNP.GalesiThapenDelayerLowerBounds`) with
`PNP.AtseriasDalmauWidthDuality`, `PNP.DAGResolutionWidthSize`,
`PNP.OrderingPrincipleSeparation`, `PNP.BonetGalesiWidthOptimalityLB`, and
`PNP.ResolutionWidthGameAndSAAtlas`, synthesizing the complete Galesi–Thapen (2005)
Resolution–Pebbling Game correspondence:

1. **Pillar I — Exact Determinacy, Narrow-Width Equivalence, & Atserias–Dalmau Duality (`Section 1`):**
   - Bundles `gt_pebble_game_determinacy`, `gt_pebble_game_iff_narrow_res`,
     `gtExtensionFamily_iff_gtDelayer`, and `atserias_dalmau_width_duality` into a six-way
     characterization linking `GTPebbleGame F k`, `HasNarrowRes F k`, `SpoilerWinsPebbleGame F (k + 1)`,
     `IsEmpty (KConsistencyFamily F (k + 1))`, `IsEmpty (GTDelayerStrategy F k)`, and
     `IsEmpty (GTExtensionFamily F (k + 1))` (with standard-width collapse under `IsKLocalCNF F k`).
2. **Pillar II — Computable `k`-Pebble Backward-Induction Proof Search (`Section 2`):**
   - Synthesizes `gtSolvePebbleGame` soundness, completeness, exact DAG size bounds
     (`≤ (2 * n + 1) ^ k` under `IsKLocalCNF F k`, `≤ 3 * (2 * n + 1) ^ k` unconditionally),
     and `n ^ {O(k)}` work bound (`gtSolvePebbleGameSteps_bound`).
3. **Pillar III — `O(1)`-Pebble Upper Bounds on Extended `LOP_n` & Pebbling DAGs (`Section 3`):**
   - Unites `extLopCNF n` (`4`-pebble Prover, width-`≤ 4` `O(n^3)` `DAGResProof`, equisatisfiable
     with `gtCNF n`), `gtCNF n` (`O(n^3)` `DAGResProof`), `pebCNF G` (`2`-pebble Prover,
     width-`≤ 3` linear `DAGResProof` for every `PebDAG` including `treePebDAG h` and
     `pyrPebDAG h`), and the black-pebbling compiler `blackPebTrace_to_gtProverStrategy`.
4. **Pillar IV — Delayer Extension Criterion, Concrete `Ω(n)`-Pebble Lower Bounds, & Separations (`Section 4`):**
   - Synthesizes `gt_delayer_width_lb`, `gt_delayer_exp_size_of_super_sqrt`, Sherali–Adams
     `gtExtensionFamily_of_sheraliAdams`, concrete Delayer lower bounds on `PHP_n`, 4D-grid
     `Tseitin` (contrasted with linear `Res(⊕)`), `ABSRW` `𝔽₂` expanders, unmodified `gtCNF n`
     (`n - 2` pebbles), and sparse Graph-`LOP` `MGT(G)` (`n / 256` pebbles), culminating in the
     grand capstone `resolution_pebble_game_equiv_grand_atlas`.

## References

- Nicola Galesi and Neil Thapen (2005), *Resolution and Pebbling Games*, SAT 2005, LNCS 3569,
  pp. 76–90, `doi:10.1007/11499107_6`.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Maria Luisa Bonet and Nicola Galesi (2001), *Optimality of size-width tradeoffs for resolution*,
  Comput. Complex. 10(4), 261–276.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Gunnar Stålmarck (1996), *Short resolution proofs for a sequence of tricky formulas*, Acta
  Informatica 33(3), 277–280.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResolutionPebbleGameEquivAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.GraphOrderingPrincipleCore
open PNP.BonetGalesiWidthOptimalityLB
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.SheraliAdamsCore
open PNP.AC02FregeWRPBarrier
open PNP.ABSRWGenerator
open PNP.MonotoneCircuitFromResolutionLB
open PNP.ResolutionWidthGameAndSAAtlas
open PNP.GalesiThapenPebbleGameCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.GalesiThapenDelayerLowerBounds
open PNP (PebDAG treePebDAG pyrPebDAG)

/-! ## Section 1: Six-Way Resolution–Pebble Equivalence & Automated Search Synthesis -/

/-- **Six-Way Galesi–Thapen / Atserias–Dalmau Equivalence & Automated Solver Characterization
(`gt_six_way_pebble_width_and_solver_equiv`):**
For every `F : CNF n` and every `k : Nat`, the following are pairwise equivalent:
1. `GTPebbleGame F k` (Prover wins the Galesi–Thapen `k`-pebble game),
2. `HasNarrowRes F k` (`F` has a narrow width-`≤ k` `DAGRes` refutation),
3. `SpoilerWinsPebbleGame F (k + 1)` (Atserias–Dalmau existential `(k + 1)`-pebble game),
4. `IsEmpty (KConsistencyFamily F (k + 1))`,
5. `IsEmpty (GTDelayerStrategy F k)` (and `IsEmpty (GTExtensionFamily F (k + 1))`),
6. `(gtSolvePebbleGame F k).isSome = true` (computable backward-induction solver succeeds,
   extracting an explicit `DAGResProof F` of size `≤ 3 * (2 * n + 1) ^ k`, and `≤ (2 * n + 1) ^ k`
   with `π.width ≤ k` whenever `IsKLocalCNF F k`). -/
theorem gt_six_way_pebble_width_and_solver_equiv {n : Nat} (F : CNF n) (k : Nat) :
    (GTPebbleGame F k ↔ HasNarrowRes F k) ∧
    (GTPebbleGame F k ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
    (GTPebbleGame F k ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
    (GTPebbleGame F k ↔ IsEmpty (GTDelayerStrategy F k)) ∧
    (GTPebbleGame F k ↔ IsEmpty (GTExtensionFamily F (k + 1))) ∧
    (GTPebbleGame F k ↔ (gtSolvePebbleGame F k).isSome = true) ∧
    (IsKLocalCNF F k → (GTPebbleGame F k ↔ HasKWideRes F k)) ∧
    (GTPebbleGame F k →
      ∃ π : DAGResProof F,
        gtSolvePebbleGame F k = some π ∧
        narrowWidth π ≤ k ∧
        π.size ≤ 3 * (2 * n + 1) ^ k ∧
        (IsKLocalCNF F k → π.width ≤ k ∧ π.size ≤ (2 * n + 1) ^ k)) ∧
    gtSolvePebbleGameSteps F k ≤
      ((2 * n + 1) ^ k + 1) * (2 * n + 1) ^ k * (n + 1) * ((2 * n + 1) ^ k + F.length + 1) := by
  obtain ⟨h1, h2, h3, h4, _, hloc⟩ := gt_pebble_game_iff_narrow_res F k
  have h5 : GTPebbleGame F k ↔ IsEmpty (GTExtensionFamily F (k + 1)) := by
    have hext := (gtExtensionFamily_iff_gtDelayer F k).2.1
    constructor
    · intro hP
      exact ⟨fun H => hext.mp ⟨H⟩ hP⟩
    · intro hemp
      have hnot : ¬ Nonempty (GTExtensionFamily F (k + 1)) := fun ⟨H⟩ => hemp.false H
      exact (gt_pebble_game_determinacy F k).1.resolve_right fun hD =>
        hnot ((gtExtensionFamily_iff_gtDelayer F k).1.mpr hD)
  have h6 : GTPebbleGame F k ↔ (gtSolvePebbleGame F k).isSome = true :=
    (gtSolvePebbleGame_isSome_iff F k).1.symm
  exact ⟨h1, h2, h3, h4, h5, h6, hloc, gtSolvePebbleGame_size_bound,
    gtSolvePebbleGameSteps_bound F k⟩

/-! ## Section 2: Unified Ordering-Principle & Pebbling Benchmark Landscape -/

/-- **Unified Ordering-Principle & Pebbling Landscape (`gt_lop_and_pebbling_landscape`):**
Compares all four ordering/pebbling families in one theorem:
1. `extLopCNF n` (`3`-local conservative extension of `gtCNF n`): `4`-pebble Prover, width-`≤ 4`
   `O(n^3)` `DAGResProof`.
2. `pebCNF G` (`3`-local pebbling CNF on any `PebDAG`, including `treePebDAG h` and `pyrPebDAG h`):
   `2`-pebble Prover, width-`≤ 3` linear `≤ 3 * G.numVerts + 2` `DAGResProof`, plus direct
   black-pebbling trace compilation.
3. Unmodified `gtCNF n` (`n ≥ 3`): `O(n^3)` `RegularRes` / `DAGResProof`, `2 ^ (n - 1)` `TreeRes`
   lower bound, and `(n - 3)`-pebble Delayer (`n - 2 ≤ narrowWidth π`).
4. Constant-width sparse Graph-`LOP` `mgtCNF (explicitMGTGraph n)` (`n ≥ 512`, `IsKLocalCNF ... 22`):
   `O(n^3)` `RegularRes` / `DAGResProof`, `(n / 256 - 1)`-pebble Delayer (`n / 256 ≤ narrowWidth π`),
   and `2 ^ (n / 256 - 22)` `TreeRes` lower bound. -/
theorem gt_lop_and_pebbling_landscape :
    (∀ n : Nat, 1 ≤ n →
      IsKLocalCNF (extLopCNF n) 3 ∧
      ((∃ α : Assignment (extLopVars n), (extLopCNF n).eval α = true) ↔
        (∃ β : Assignment (n * n), (gtCNF n).eval β = true)) ∧
      GTPebbleGame (extLopCNF n) 4 ∧
      (∃ π : DAGResProof (extLopCNF n),
        π.width ≤ 4 ∧ π.size ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4)) ∧
    (∀ G : PebDAG,
      IsKLocalCNF (pebCNF G) 3 ∧
      GTPebbleGame (pebCNF G) 2 ∧
      (∃ π : DAGResProof (pebCNF G),
        narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧ π.size ≤ 3 * G.numVerts + 2)) ∧
    (∀ (G : PebDAG) (s : Nat), BlackPebTrace G s →
      GTPebbleGame (pebCNF G) s ∧ HasNarrowRes (pebCNF G) s) ∧
    (∀ n : Nat, 3 ≤ n →
      (∃ π : DAGResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      Nonempty (GTDelayerStrategy (gtCNF n) (n - 3)) ∧
      (∀ π : DAGResProof (gtCNF n), n - 2 ≤ narrowWidth π) ∧
      (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.size)) ∧
    (∀ n : Nat, 512 ≤ n →
      IsKLocalCNF (mgtCNF (explicitMGTGraph n)) 22 ∧
      (∃ π : DAGResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      Nonempty (GTDelayerStrategy (mgtCNF (explicitMGTGraph n)) (n / 256 - 1)) ∧
      (∀ π : DAGResProof (mgtCNF (explicitMGTGraph n)), n / 256 ≤ narrowWidth π) ∧
      (∀ t : TreeResProof (mgtCNF (explicitMGTGraph n)), 2 ^ (n / 256 - 22) ≤ t.tree.size)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hloc, _, hgame, _, hdag⟩ := gt_lop_const_pebble_strategy n hn
    exact ⟨hloc, extLopCNF_equisat_gtCNF n, hgame, hdag⟩
  · intro G
    obtain ⟨hloc, _, hgame, _, hdag⟩ := pebCNF_two_pebble_and_linear_dagRes G
    exact ⟨hloc, hgame, hdag⟩
  · intro G s tr
    obtain ⟨hg, hn, _⟩ := blackPebTrace_to_gtProverStrategy tr
    exact ⟨hg, hn⟩
  · intro n hn
    obtain ⟨_, hdag⟩ := gtCNF_dagRes_poly_refutation n (by omega)
    obtain ⟨_, hD, _, hW⟩ := gtCNF_gt_delayer_lb n hn
    exact ⟨hdag, hD, fun π => (hW π).1, fun t => (gtCNF_treeRes_exp_lower_bound n t).2.1⟩
  · intro n hn
    obtain ⟨_, hcw, _, hD, _, _, hW, hT, _, hdag⟩ := mgt_gt_delayer_lb n hn
    exact ⟨hcw, hdag, hD, fun π => (hW π).1, fun t => (hT t).2⟩

/-! ## Section 3: Grand Resolution & Pebbling Games Equivalence Atlas -/

/-- **Grand Resolution & Pebbling Games Equivalence and Separation Atlas
(`resolution_pebble_game_equiv_grand_atlas`):**
Master capstone theorem uniting all four pillars of Galesi & Thapen (*SAT 2005*) with
`AtseriasDalmauWidthDuality`, `DAGResolutionWidthSize`, `OrderingPrincipleSeparation`,
`BonetGalesiWidthOptimalityLB`, and `ResolutionWidthGameAndSAAtlas`:
1. **Pillar I:** Exact six-way equivalence & constructive determinacy linking `GTPebbleGame F k`,
   `HasNarrowRes F k`, `SpoilerWinsPebbleGame F (k + 1)`, `KConsistencyFamily F (k + 1)`,
   `GTDelayerStrategy F k`, `GTExtensionFamily F (k + 1)`, and `gtSolvePebbleGame F k`.
2. **Pillar II:** Computable `n^{O(k)}` backward-induction narrow-refutation extraction with exact
   `(2 * n + 1) ^ k` size bound on `k`-local CNFs and `3 * (2 * n + 1) ^ k` unconditionally.
3. **Pillar III:** Explicit `O(1)`-pebble Prover strategies & polynomial `DAGRes` upper bounds on
   `extLopCNF n` (`4` pebbles, `O(n^3)`), `pebCNF G` (`2` pebbles, `O(|V|)` on every `PebDAG`,
   including binary trees & pyramids), and black-pebbling compilation.
4. **Pillar IV:** General Galesi–Thapen Extension/Locality Delayer Criterion (`gt_delayer_width_lb`),
   Sherali–Adams bridge, and concrete `Ω(n)`-pebble lower bounds + `BSW` exponential `DAGRes` /
   `TreeRes` lower bounds on `PHP_n`, 4D-grid `Tseitin` (vs linear `Res(⊕)`), `ABSRW` `𝔽₂`
   boundary expanders, unmodified `gtCNF n`, and sparse Graph-`LOP` `MGT(G)`, strictly separating
   `O(1)`-pebble vs `Ω(n)`-pebble families and `TreeRes` vs `RegularRes` / `DAGRes`. -/
theorem resolution_pebble_game_equiv_grand_atlas :
    -- Pillar I + II: Six-way equivalence, exact determinacy, & n^{O(k)} backward-induction solver
    (∀ (n k : Nat) (F : CNF n),
      (GTPebbleGame F k ↔ HasNarrowRes F k) ∧
      (GTPebbleGame F k ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
      (GTPebbleGame F k ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
      (GTPebbleGame F k ↔ IsEmpty (GTDelayerStrategy F k)) ∧
      (GTPebbleGame F k ↔ (gtSolvePebbleGame F k).isSome = true) ∧
      (IsKLocalCNF F k → (GTPebbleGame F k ↔ HasKWideRes F k)) ∧
      (GTPebbleGame F k →
        ∃ π : DAGResProof F,
          narrowWidth π ≤ k ∧ π.size ≤ 3 * (2 * n + 1) ^ k ∧
          (IsKLocalCNF F k → π.width ≤ k ∧ π.size ≤ (2 * n + 1) ^ k)) ∧
      gtSolvePebbleGameSteps F k ≤
        ((2 * n + 1) ^ k + 1) * (2 * n + 1) ^ k * (n + 1) * ((2 * n + 1) ^ k + F.length + 1)) ∧
    -- Pillar III: O(1)-pebble upper bounds on extLopCNF (4 pebbles, O(n^3)) & pebCNF (2 pebbles, O(|V|))
    ((∀ n : Nat, 1 ≤ n →
        IsKLocalCNF (extLopCNF n) 3 ∧ GTPebbleGame (extLopCNF n) 4 ∧
        ∃ π : DAGResProof (extLopCNF n),
          π.width ≤ 4 ∧ π.size ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4) ∧
     (∀ G : PebDAG,
        IsKLocalCNF (pebCNF G) 3 ∧ GTPebbleGame (pebCNF G) 2 ∧
        ∃ π : DAGResProof (pebCNF G),
          narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧ π.size ≤ 3 * G.numVerts + 2) ∧
     (∀ (G : PebDAG) (s : Nat), BlackPebTrace G s →
        GTPebbleGame (pebCNF G) s ∧ HasNarrowRes (pebCNF G) s)) ∧
    -- Pillar IVa: General Delayer Extension Criterion & Sherali–Adams bridge
    ((∀ (n k : Nat) (F : CNF n) (_H : GTExtensionFamily F (k + 1)),
        Nonempty (GTDelayerStrategy F k) ∧
        ¬ GTPebbleGame F k ∧
        gtSolvePebbleGame F k = none ∧
        (∀ π : DAGResProof F,
          k + 1 ≤ narrowWidth π ∧ k + 1 ≤ π.width ∧
          2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size) ∧
        (∀ t : TreeResProof F, 2 ^ (k + 1 - cnfWidth F) ≤ t.tree.size)) ∧
     (∀ (n k : Nat) (F : CNF n),
        (CNF.ClauseNodup F ∨ IsKLocalCNF F k) →
        SAPseudoExpectation (k + 1) F →
        Nonempty (GTExtensionFamily F (k + 1)) ∧ Nonempty (GTDelayerStrategy F k))) ∧
    -- Pillar IVb: Concrete Ω(n)-pebble Delayer LBs (PHP, Grid Tseitin vs Res(⊕), ABSRW, MGT(G)) & Separations
    ((∀ n : Nat, 1 ≤ n →
        Nonempty (GTDelayerStrategy (phpCNF n) (n - 1)) ∧
        (∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π) ∧
        (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size)) ∧
     (∀ (m : Nat) (hm5 : 5 ≤ m),
        let hm : 2 ≤ m := by omega
        let F := gridTseitinCNF m hm
        Nonempty (GTDelayerStrategy F (m ^ 3 / 9 - 1)) ∧
        (∀ π : DAGResProof F, 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
        (∃ π_xor : ParityExtendedResProof F, π_xor.size ≤ 2 * m ^ 4 + 1)) ∧
     (∀ n : Nat, 4832 ≤ n →
        ∃ b : Fin (2 * n) → Bool,
          let F := f2LinearSystemCNF (explicitExpanderMat n) b
          let W := 2 * ((n / 604) / 2 + 1)
          F.Unsatisfiable ∧
          Nonempty (GTDelayerStrategy F (W - 1)) ∧
          ∀ π : DAGResProof F, W ≤ narrowWidth π ∧ 2 ^ ((W - 8) ^ 2 / (8 * n)) ≤ π.size) ∧
     (∀ n : Nat, 512 ≤ n →
        let F := mgtCNF (explicitMGTGraph n)
        IsKLocalCNF F 22 ∧
        Nonempty (GTDelayerStrategy F (n / 256 - 1)) ∧
        (∀ π : DAGResProof F, n / 256 ≤ narrowWidth π) ∧
        (∃ π : DAGResProof F, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
        (∀ t : TreeResProof F, 2 ^ (n / 256 - 22) ≤ t.tree.size)) ∧
     (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
        (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
        (∀ t : TreeResProof (gtCNF n), c * (3 * n ^ 3 + n + 1) ^ k < t.tree.size))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k F
    obtain ⟨h1, h2, h3, h4, _, h6, hloc, hsz, hsteps⟩ :=
      gt_six_way_pebble_width_and_solver_equiv F k
    exact ⟨h1, h2, h3, h4, h6, hloc,
      fun hw => let ⟨π, _, hnw, hs3, hkl⟩ := hsz hw; ⟨π, hnw, hs3, hkl⟩, hsteps⟩
  · obtain ⟨hLop, hPeb, hTr, _, _⟩ := gt_lop_and_pebbling_landscape
    exact ⟨fun n hn => let ⟨hl, _, hg, hd⟩ := hLop n hn; ⟨hl, hg, hd⟩, hPeb, hTr⟩
  · refine ⟨fun n k F H => ?_, fun n k F hF E => gtExtensionFamily_of_sheraliAdams hF E⟩
    obtain ⟨hD, hnoP, _, hnone, hdagW, hdagS, htree⟩ := gt_delayer_width_lb H
    exact ⟨hD, hnoP, hnone, fun π => ⟨(hdagW π).1, (hdagW π).2, hdagS π⟩,
      fun t => (htree t).2.2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨_, hD, _, _, _, hW, hT⟩ := php_gt_delayer_lb n hn
      exact ⟨hD, fun π => (hW π).1, fun t => (hT t).2⟩
    · intro m hm5 hm F
      obtain ⟨_, _, _, hD, _, _, _, hS, hxor⟩ := gridTseitin_gt_delayer_lb m hm5
      exact ⟨hD, hS, hxor⟩
    · intro n hn
      obtain ⟨b, hU, hD, _, hdag⟩ := lop_vs_php_tseitin_mgt_pebble_separation.2.2.2.2.2 n hn
      exact ⟨b, hU, hD, hdag⟩
    · intro n hn F
      obtain ⟨_, hcw, _, hD, _, _, hW, hT, _, hdag⟩ := mgt_gt_delayer_lb n hn
      exact ⟨hcw, hD, fun π => (hW π).1, hdag, fun t => (hT t).2⟩
    · exact lop_treeRes_vs_const_pebble_dagRes_separation.2.2.1

end PNP.ResolutionPebbleGameEquivAtlas
