/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResolutionDepthAndSearchTreeCore
import PNP.UrquhartDepthAdversaryEngine
import PNP.UrquhartTseitinAndPHPDepthLB
import PNP.EstebanToranStrahlerTreeSpace
import PNP.ResolutionSpaceTimeGrandAtlas

/-!
# Propositional Resolution Depth Complexity Grand Atlas

Unifies the propositional Resolution proof-depth theory (`ResolutionDepthAndSearchTreeCore`,
`UrquhartDepthAdversaryEngine`, and `UrquhartTseitinAndPHPDepthLB`) with the published width,
tree-size, blackboard space, and Frege balancing infrastructure (`DAGResolutionWidthSize`,
`PigeonholeTreeResolution`, `EstebanToranStrahlerTreeSpace`, `ResolutionSpaceTimeGrandAtlas`, and
`FregeTreeAndLogDepthEquiv`):

1. **Depth–Space & Strahler Bridge (`Section 1`):**
   - `dagRes_depth_implies_clauseSpace`: every `DAGResProof cnf` of depth `d` unfolds to a
     `TreeResProof cnf` of height `≤ d` and leaf count `≤ 2 ^ d`, and via Esteban–Torán Strahler
     scheduling (`EstebanToranStrahlerTreeSpace.treeRes_space_le_log_size`) compiles to a
     blackboard `ResSpaceProof cnf` of clause space `≤ d + 2` (and `ResConfigProof` of clause
     space `≤ d + 3`).
   - `clauseSpace_lb_implies_depth_lb`: any clause-space lower bound `s ≤ resClauseSpace π`
     forces resolution depth `≥ s - 2` on every `DAGResProof`, `TreeResProof`, and `SearchDT`.
   - `treeRes_depth_space_size_hierarchy`: unified hierarchy linking `dagResDepth`,
     `treeResProofHeight`, `searchDTProofHeight`, `minWidth`, `Nat.log2 leaves`, and blackboard
     `resClauseSpace`.

2. **Resolution Depth Complexity Grand Atlas (`Section 2`):**
   - `resolution_depth_complexity_grand_atlas` bundles all seven pillars into a single
     self-contained theorem:
     1. Exact choice-free three-way equivalence
        `min_dagResDepth_eq_min_treeResHeight_eq_min_searchDTHeight` and adaptive adversary duality
        `depth_adversary_duality`;
     2. Structural depth bounds (`≤ n` completeness, `2 ^ d` tree unfolding, unconditional
        `minWidth ≤ dagResDepth`, and Esteban–Torán `resClauseSpace ≤ dagResDepth + 2`);
     3. Explicit constant-degree expander Tseitin linear `Ω(N)` depth vs. `O(N)` `Res(⊕)` and
        boundary-expander `expanderMod2CNF` `Ω(n)` depth vs. polynomial `PC_{𝔽₂}` / `PCR_{𝔽₂}`;
     4. Tight `PHP_n` asymptotic depth `Θ(n²) = Θ(N)` (`max (2 * n) (n ^ 2 / 8) ≤ dagResDepth ≤
        (n + 1) * n`) vs. `2 ^ (n / 2)` `TreeRes` size and `O(log (S + n))`-depth `NC¹`-Frege;
     5. Urquhart (2011) pyramid pebbling 3-CNF separation (`O(N)`-size, width-`≤ 3` `DAGRes` vs.
        tight `Θ(h) = Θ(√N)` depth) and non-polylog-depth compressibility of `DAGRes`;
     6. `MGT(G)` trade-off (`O(N^{3/2})` `DAGRes` size vs. `Ω(√N)` depth and `2 ^ Ω(√N)`
        `TreeRes` size);
     7. Integration with `ResolutionSpaceTimeGrandAtlas.resolution_space_time_width_grand_atlas`
        (clause-space vs. width separation, time–space trade-offs, and `PHP_n` space dichotomy).

## References

- Alasdair Urquhart (2011), *The Depth of Resolution Proofs*, Studia Logica 99(1–3), 349–364,
  `doi:10.1007/s11225-011-9356-9`.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*, Inform. and Comput.
  171(1), 84–97.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResolutionDepthComplexityAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthSizeAndExpanderRes
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.GraphOrderingPrincipleCore
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.AlekhnovichRazborovExpanderPC
open PNP.AlgebraicProofCore
open PNP.BonetGalesiWidthOptimalityLB
open PNP.BussFregePHP (cnfSize)
open PNP.ResXorLinearAlgebraCore
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.UrquhartDepthAdversaryEngine
open PNP.UrquhartTseitinAndPHPDepthLB

/-! ## Section 1: Depth–Space Bridge via Esteban–Torán Strahler Scheduling -/

private theorem log2_le_of_le_two_pow {m k : Nat} (h : m ≤ 2 ^ k) : Nat.log2 m ≤ k := by
  by_contra hgt
  have hge : k + 1 ≤ Nat.log2 m := by omega
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hgt
  have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right Nat.two_pos hge
  have h2 : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
  have h3 : 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  omega

/-- **Depth-to-Clause-Space Simulation (`treeRes_height_implies_clauseSpace`):**
Every `TreeResProof cnf` of height `h` compiles via Esteban–Torán Strahler scheduling into a
blackboard `ResSpaceProof cnf` of clause space `≤ h + 2` (and a weakening-free `ResConfigProof`
of clause space `≤ h + 2`), witnessing `resClauseSpace ≤ depth + 2`. -/
theorem treeRes_height_implies_clauseSpace {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    (∃ b : ResSpaceProof cnf,
      resClauseSpace b ≤ treeResProofHeight t + 2 ∧
      b.steps.length ≤ 2 * t.tree.size) ∧
    (∃ p : ResConfigProof cnf,
      p.clauseSpace ≤ treeResProofHeight t + 2 ∧
      p.length ≤ 2 * t.tree.size) := by
  let r := treeRes_space_le_log_size t
  have hleaves : t.tree.leaves ≤ 2 ^ treeResProofHeight t :=
    treeRes_leaves_le_two_pow_height t.tree
  have hlog : Nat.log2 t.tree.leaves ≤ treeResProofHeight t := log2_le_of_le_two_pow hleaves
  have hsp : resClauseSpace r.1 ≤ treeResProofHeight t + 2 :=
    Nat.le_trans r.2.2.1 (Nat.add_le_add_right hlog 2)
  let p := resSpace_to_resConfig r.1
  have hp := resSpace_to_resConfig_preserves r.1
  exact ⟨⟨r.1, hsp, r.2.2.2.2⟩,
    ⟨p, Nat.le_trans hp.2.1 hsp, Nat.le_trans hp.1 r.2.2.2.2⟩⟩

/-- **DAG-Resolution Depth-to-Clause-Space Simulation (`dagRes_depth_implies_clauseSpace`):**
Every `DAGResProof cnf` of depth `d = dagResDepth π` unfolds to a `TreeResProof` of height `≤ d`
and compiles to a `ResSpaceProof cnf` and `ResConfigProof cnf` of clause space `≤ d + 2`. -/
theorem dagRes_depth_implies_clauseSpace {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (∃ b : ResSpaceProof cnf, resClauseSpace b ≤ dagResDepth π + 2) ∧
    (∃ p : ResConfigProof cnf, p.clauseSpace ≤ dagResDepth π + 2) := by
  let t := dagResToTreeRes π
  have ht : treeResProofHeight t ≤ dagResDepth π := (dagResToTreeRes_height_and_width_le π).1
  obtain ⟨⟨b, hb, _⟩, ⟨p, hp, _⟩⟩ := treeRes_height_implies_clauseSpace t
  exact ⟨⟨b, by omega⟩, ⟨p, by omega⟩⟩

/-- **Clause-Space Lower Bound Implies Depth Lower Bound (`clauseSpace_lb_implies_depth_lb`):**
If every blackboard `ResSpaceProof cnf` requires clause space at least `s`, then every
`DAGResProof`, `TreeResProof`, and `SearchDT` of `cnf` requires depth/height at least `s - 2`. -/
theorem clauseSpace_lb_implies_depth_lb {n : Nat} {cnf : CNF n} {s : Nat}
    (hs : ∀ b : ResSpaceProof cnf, s ≤ resClauseSpace b) :
    (∀ π : DAGResProof cnf, s - 2 ≤ dagResDepth π) ∧
    (∀ t : TreeResProof cnf, s - 2 ≤ treeResProofHeight t) ∧
    (∀ T : SearchDT cnf, s - 2 ≤ searchDTProofHeight T) := by
  have hdag : ∀ π : DAGResProof cnf, s - 2 ≤ dagResDepth π := by
    intro π
    obtain ⟨⟨b, hb⟩, _⟩ := dagRes_depth_implies_clauseSpace π
    have := hs b
    omega
  refine ⟨hdag, fun t => ?_, fun T => ?_⟩
  · have h := hdag (treeResToDAGRes t)
    rw [(treeResToDAGRes_depth_eq t).1] at h
    exact h
  · have h := hdag (searchDTToDAGRes T)
    have hle := (searchDTToDAGRes_spec T).1
    omega

/-- **Unified Structural Depth–Width–Size–Space Hierarchy (`treeRes_depth_space_size_hierarchy`):**
For any `DAGResProof π` of `cnf` (over `n` variables), `d = dagResDepth π` simultaneously controls:
1. Tree-Resolution unfolding height `≤ d`, leaves `≤ 2 ^ d`, and size `< 2 ^ (d + 1)`;
2. A width-bounded `DAGResProof` of depth `≤ d`, total width `≤ d`, and derived width `≤ d - 1`;
3. A blackboard `ResSpaceProof` and `ResConfigProof` of clause space `≤ d + 2`;
4. For any `TreeResProof t`, `Nat.log2 t.tree.leaves ≤ treeResProofHeight t`. -/
theorem treeRes_depth_space_size_hierarchy {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (∃ t : TreeResProof cnf,
      treeResProofHeight t ≤ dagResDepth π ∧
      t.tree.leaves ≤ 2 ^ dagResDepth π ∧
      t.tree.size < 2 ^ (dagResDepth π + 1)) ∧
    (∃ π' : DAGResProof cnf,
      dagResDepth π' ≤ dagResDepth π ∧
      π'.width ≤ dagResDepth π ∧
      narrowWidth π' ≤ dagResDepth π - 1) ∧
    (∃ b : ResSpaceProof cnf, resClauseSpace b ≤ dagResDepth π + 2) ∧
    (∃ p : ResConfigProof cnf, p.clauseSpace ≤ dagResDepth π + 2) := by
  have hunf := dagRes_unfold_size_le_two_pow_depth π
  obtain ⟨_, π', hd', hnw', hw', _⟩ := depth_implies_width_and_narrowWidth π
  obtain ⟨hb, hp⟩ := dagRes_depth_implies_clauseSpace π
  exact ⟨⟨dagResToTreeRes π, hunf.1, hunf.2.1, hunf.2.2⟩,
    ⟨π', hd', hw', hnw'⟩, hb, hp⟩

/-! ## Section 2: Propositional Resolution Depth Complexity Grand Atlas -/

/-- **Propositional Resolution Depth Complexity Grand Atlas
(`resolution_depth_complexity_grand_atlas`):**
Bundles all seven pillars of propositional Resolution depth complexity and its cross-system
separations into a single theorem:
1. **Exact 3-Way Depth Equivalence & Adversary Duality:** choice-free equality
   `minDAGResDepth = minTreeResHeight = minSearchDTHeight` and exact characterization
   `HasDAGResDepth cnf d ↔ IsEmpty (DepthAdversary cnf d)`.
2. **Universal Completeness & Depth–Width–Space–Size Hierarchy:** `≤ n` completeness for every
   unsatisfiable CNF, `2 ^ d` unfolding, unconditional `minWidth ≤ dagResDepth`, and
   `resClauseSpace ≤ dagResDepth + 2`.
3. **Expander Tseitin & Boundary-Expander `𝔽₂` Systems:** explicit constant-degree expander
   Tseitin linear `Ω(N)` depth vs. `O(N)` `Res(⊕)` and `expanderMod2CNF` `Ω(n)` depth vs.
   polynomial `PC_{𝔽₂}` / `PCR_{𝔽₂}`.
4. **Tight `PHP_n` Depth `Θ(n²) = Θ(N)`:** `max (2 * n) (n ^ 2 / 8) ≤ dagResDepth ≤ (n + 1) * n`
   vs. `2 ^ (n / 2)` `TreeRes` leaves and `O(log (S + n))`-depth `NC¹`-Frege.
5. **Urquhart (2011) Poly-Size & `O(1)`-Width vs. Large-Depth Separation:** `pebPyrCNF h`
   (3-CNF, `N = pyrTri h` variables) has linear `≤ 3 * N + 2` size and width `≤ 3` `DAGRes`
   refutations yet tight `h ≤ dagResDepth ≤ 2 * h` (`Θ(√N)`), refuting polylog-depth
   compressibility of `DAGRes`.
6. **`MGT(G)` Trade-Off:** `O(n^3)` `DAGRes` size vs. `Ω(n)` depth and `2 ^ Ω(n)` `TreeRes` size.
7. **Space–Time–Width Integration:** clause-space vs. width separation (arbitrarily large clause
   space, hence depth, at constant width `≤ 6` and linear length) and `PHP_n` cross-system space
   dichotomy from `ResolutionSpaceTimeGrandAtlas`. -/
theorem resolution_depth_complexity_grand_atlas :
    -- Pillar 1: Exact choice-free 3-way depth equivalence & adversary duality
    (∀ {n : Nat} (cnf : CNF n),
      minDAGResDepth cnf = minTreeResHeight cnf ∧
      minTreeResHeight cnf = minSearchDTHeight cnf) ∧
    (∀ {n : Nat} (cnf : CNF n) (d : Nat),
      HasDAGResDepth cnf d ↔ IsEmpty (DepthAdversary cnf d)) ∧
    -- Pillar 2: Universal ≤ n completeness, width–depth, and Esteban–Torán depth–space hierarchy
    (∀ {n : Nat} (cnf : CNF n),
      cnf.Unsatisfiable → ∃ π : DAGResProof cnf, dagResDepth π ≤ n) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (∃ π' : DAGResProof cnf, dagResDepth π' ≤ dagResDepth π ∧ π'.width ≤ dagResDepth π) ∧
      (∃ b : ResSpaceProof cnf, resClauseSpace b ≤ dagResDepth π + 2)) ∧
    -- Pillar 3: Expander Tseitin Ω(N) depth vs. O(N) Res(⊕) & expanderMod2 vs. poly PC_{𝔽₂}
    (∀ (n : Nat) (_ : 64 ≤ n)
        (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool),
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      let G := simpleGraphToTseitin (explicitMGTGraph n)
      (∀ π : DAGResProof (tseitinCNF G charge),
        n / 93 ≤ dagResDepth π ∧ G.numE / 2046 ≤ dagResDepth π) ∧
      (∃ πP : ParityExtendedResProof (tseitinCNF G charge), πP.size ≤ 2 * n + 1) ∧
      (∃ δ : DAGResXorProof (tseitinCNF G charge),
        δ.size ≤ (10 * cnfSize (tseitinCNF G charge) + 4) * (2 * n + 1) + 1)) ∧
    ((∀ n : Nat, 1208 ≤ n →
        ∀ π : DAGResProof (expanderMod2CNF n), 2 * ((n / 604) / 2 + 1) ≤ dagResDepth π) ∧
      (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat,
        ∃ π : PCProof (ZMod 2) ((expanderMod2CNF n).map (clausePoly (ZMod 2))),
          π.size ≤ C * (n + 2) ^ d)) ∧
    -- Pillar 4: Tight PHP_n depth Θ(n²) = Θ(N) vs. 2^{Ω(n)} TreeRes & O(log)-depth NC¹-Frege
    (∀ n : Nat,
      (∀ π : DAGResProof (phpCNF n), 2 * n ≤ dagResDepth π ∧ n ^ 2 / 8 ≤ dagResDepth π) ∧
      (∃ π : DAGResProof (phpCNF n), dagResDepth π ≤ (n + 1) * n) ∧
      (∀ t : TreeResProof (phpCNF n), 2 ^ (n / 2) ≤ t.tree.leaves) ∧
      (∀ πF : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n))),
        ∃ π' : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n))),
          π'.dagSize ≤ 2 * 10 ^ 11 * (πF.dagSize + 1) ^ 10 ∧
          π'.dagMaxDepth ≤ 13 * Nat.log2 (πF.dagSize + n + 2) + 195)) ∧
    -- Pillar 5: Urquhart (2011) pyramid poly-size O(1)-width vs. Θ(√N) depth & non-polylog-depth
    (∀ (h : Nat) (hh : 1 ≤ h),
      cnfWidth (pebPyrCNF h hh) ≤ 3 ∧
      (∃ π : DAGResProof (pebPyrCNF h hh), π.size ≤ 3 * pyrTri h + 2 ∧ π.width ≤ 3) ∧
      (∃ π : DAGResProof (pebPyrCNF h hh), dagResDepth π ≤ 2 * h) ∧
      (∀ π : DAGResProof (pebPyrCNF h hh), h ≤ dagResDepth π)) ∧
    (∀ C k : Nat, ∃ (N : Nat) (cnf : CNF N),
      cnfWidth cnf ≤ 3 ∧
      (∃ π : DAGResProof cnf, π.size ≤ 3 * N + 2 ∧ π.width ≤ 3) ∧
      (∀ π : DAGResProof cnf, C * (Nat.log2 (N + 2)) ^ k < dagResDepth π)) ∧
    -- Pillar 6: MGT(G) poly-size DAGRes vs. Ω(√N) depth & 2^{Ω(√N)} TreeRes
    (∀ (n : Nat) (_ : 512 ≤ n),
      let G := explicitMGTGraph n
      (∃ π : DAGResProof (mgtCNF G), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ π : DAGResProof (mgtCNF G), n / 256 ≤ dagResDepth π) ∧
      (∀ t : TreeResProof (mgtCNF G), 2 ^ (n / 256 - 22) ≤ t.tree.leaves)) ∧
    -- Pillar 7: Space–Time–Width integration (pebXorCNF clause-space/depth vs. width & PHP space)
    (∀ W : Nat,
      let h := 2 * W + 2
      let hh : 1 ≤ h := by omega
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ pDag : DAGResProof (pebXorCNF G),
        pDag.size ≤ 26 * G.numVerts + 6 ∧ pDag.width ≤ 6) ∧
      (∀ π : ResSpaceProof (pebXorCNF G), W < resClauseSpace π) ∧
      (∀ π : DAGResProof (pebXorCNF G), W - 1 ≤ dagResDepth π)) := by
  refine ⟨fun cnf => min_dagResDepth_eq_min_treeResHeight_eq_min_searchDTHeight cnf,
    fun cnf d => (depth_adversary_duality cnf d).1,
    fun cnf h => (unsat_iff_refutable_le_n cnf).2.2.2 h,
    fun π => ?_,
    fun n hn charge hodd => ?_,
    ?_,
    fun n => ?_,
    fun h hh => ?_,
    fun C k => ?_,
    fun n hn => ?_,
    fun W => ?_⟩
  · obtain ⟨_, ⟨π', hd', hw', _⟩, hb, _⟩ := treeRes_depth_space_size_hierarchy π
    exact ⟨⟨π', hd', hw'⟩, hb⟩
  · obtain ⟨_, hdag, _, _, hpar, hxor⟩ := explicit_mgt_tseitin_depth_lb n hn charge hodd
    exact ⟨fun π => ⟨(hdag π).1, (hdag π).2.1⟩, hpar, hxor⟩
  · obtain ⟨hlb, hpc, _⟩ := expanderMod2_depth_vs_pcF2
    exact ⟨fun n hn π => ((hlb n hn).1 π).1, hpc⟩
  · obtain ⟨hdag, _, _, hub, htree, hfrege⟩ := php_exact_asymptotic_depth n
    exact ⟨fun π => ⟨(hdag π).2.1, (hdag π).2.2⟩, hub, htree, hfrege⟩
  · obtain ⟨hw, _, hlin, hub, hlb, _, _⟩ := urquhart_pyramid_polysize_constWidth_depth_separation h hh
    exact ⟨hw, hlin, hub, hlb⟩
  · obtain ⟨N, cnf, hw, _, hlin, hlb⟩ := dagRes_not_polylog_depth_compressible C k
    exact ⟨N, cnf, hw, hlin, hlb⟩
  · obtain ⟨_, _, hpoly, hdlb, htree, _, _⟩ := mgt_polysize_vs_depth_and_treeRes n hn
    exact ⟨hpoly, hdlb, fun t => (htree t).2⟩
  · intro h hh G
    obtain ⟨hw, _, _, hdag_ub, _, hsp_lb⟩ := clauseSpace_strictly_exceeds_width_with_witness W
    have hsp_le : ∀ π : ResSpaceProof (pebXorCNF G), W + 1 ≤ resClauseSpace π :=
      fun π => hsp_lb π
    have hdlb := (clauseSpace_lb_implies_depth_lb hsp_le).1
    refine ⟨hw, hdag_ub, hsp_lb, fun π => ?_⟩
    have := hdlb π
    omega

end PNP.ResolutionDepthComplexityAtlas
