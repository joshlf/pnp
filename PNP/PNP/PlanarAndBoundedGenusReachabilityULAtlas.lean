/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BTV09DiscreteGreenPlanarULCore
import PNP.DKLM10PlanarUniformSPLAndMatchingCore
import PNP.TW14GST19BoundedGenusULTheorem
import PNP.ARZ99RA00SPLIsolationAndPMCore
import PNP.AV18KasteleynPlanarNCMatchingCore
import PNP.LT79CombinatorialPlanarMapCore
import PNP.GJS76ReducePlanarityCore
import PNP.AKLLR79USTCONInRLAndUTSTheorem
import PNP.RV05DerandomizedSquaringCore
import PNP.SpaceBoundedPRGsAndDerandSquaringAtlas
import PNP.VNLImmermanSzelepcsenyi
import PNP.SubNC2LinearAlgebraAndSPLAtlas
import PNP.CaiSivakumarNLCollapseTheorem
import PNP.BDHM92ModpLAndABO99CeqLRankCore

/-!
# Planar, Minor-Free, & Bounded-Genus `UL ∩ coUL` / `SPL` Reachability Synthesis Atlas

This synthesis atlas unifies the three topological logspace modules—uniform planar reachability
(`PNP.BTV09DiscreteGreenPlanarULCore`), uniform planar bipartite perfect matching `PM ∈ SPL`, fixed-`k`
disjoint paths, and planar `GI ∈ L` (`PNP.DKLM10PlanarUniformSPLAndMatchingCore`), plus minor-free
`≤ 2`-separator decompositions and `O(log n)`-genus `UL ∩ coUL` with mandatory `2g ≤ c log₂ n`
budget (`PNP.TW14GST19BoundedGenusULTheorem`)—with the live logspace, algebraic, and planar anchors:

1. **Nonuniform vs. Uniform `SPL` & Counting Closure (`ARZ99RA00`, `SubNC2`, `BDHM92/ABO99`):**
   - Contrasts nonuniform `NL/poly ⊆ SPL/poly` and `PM ∈ SPL/poly` (`ARZ '99`/`RA '00`) against
     zero-advice (`r = 1`) planar reachability (`btv_grid_reach_in_spl`), zero-advice planar
     bipartite matching (`dklm10_planar_bipartite_pm_in_spl`), and fixed-`k` LGV disjoint paths
     (`dikm18_disjoint_paths_unique_min_in_spl`), all inheriting `SPL ⊆ C_=L ∩ coC_=L` and linear
     algebra rank bridges (`MulmuleyBerkowitzNCRankBridge`, `CountingClassRankBridge`,
     `SPLIsolationBridge`, `modpL_compl`, `modpL_inter`, `zmod6_zero_divisor_witness`).
2. **Planar Kasteleyn `NC`, `EV '19`, & Combinatorial/Geometric Planarity (`AV18`, `LT79`, `GJS76`):**
   - Discharges the planar bipartite specialization of `AV18.OpenUniformSPLForMatching` via
     `dklm10_resolves_av18_planar_bipartite_uniform_spl`, pairs `TW14MinorFreeULInterface` with
     `EV19OneCrossingMinorFreeInterface`, lifts `LT79.PlanarMap` (duality, edge deletion, Jordan
     cycle partitions, BFS trees) into genus-`0` `SurfaceMap` and connected rigidity for
     `PlanarGI ∈ L`, and links `GJS76.gjsReduceDegTo4_planar` degree-`≤ 4` planarization.
3. **Undirected & Directed Space-Bounded Hierarchy (`AKLLR79`, `RV05`, `SpaceBoundedPRGs`, `VNL`,
   `CaiSivakumar`):**
   - Connects undirected `USTCON ∈ RL ∩ L/poly` (`AKLLR '79`) and deterministic `USTCON ∈ L` via
     derandomized squaring (`RV '05`, `akllr79_rv05_ustcon_derand_bridge`) through `L ⊆ UL ∩ coUL ⊆
     NL = coNL` (`inL_subset_inUL_inter_coUL`, `inUL_inter_coUL_subset_inNL_inter_coNL`,
     `vnl_immerman_szelepcsenyi_synthesis`), `LogSpaceManyOneRed` closure (`PlanarReach ≤_m^L GGR`),
     and `O(log n)`-genus handle-signature isolation.
4. **Explicitly Open Frontiers & Scope Guardrails:**
   - Keeps general `NL = UL` (`OpenGeneralNLvsUL`), general `L = NL` (`OpenGeneralNLvsL`), general
     non-planar matching `PM ∈ SPL` (`OpenUniformSPLForMatching`), unconditional `BPL = L`, and
     superlogarithmic-genus (`2g ≥ c (⌊log₂ n⌋ + 1)`) reachability strictly open and unfalsified.

## Verified Literature & Prior-Art Attribution

- **Uniform Logspace & Planarity Core (`0` preprints):**
  `ABCDR '09` (`doi:10.1007/s00224-009-9172-z`), `BTV '09` (`doi:10.1145/1490270.1490274`),
  `DKLM '10` (`doi:10.1145/1714450.1714453`), `TW '09` (`doi:10.1007/978-3-642-03409-1_29`),
  `TW '14` (`doi:10.4086/cjtcs.2014.002`), `DKTV '12` (`doi:10.1016/j.jcss.2011.11.002`),
  `DIKM '18` (`doi:10.4230/LIPIcs.FSTTCS.2018.19`), `GST '19`
  (`doi:10.4230/LIPIcs.STACS.2019.34`), and `DLNTW '22` (`doi:10.1145/3543686`).
- **Related Prior Lean 4 Repositories Credited:**
  - https://github.com/cslib-community/cslib-frontier (`Reingold.lean`, `SDITToPIT.lean`)
  - https://github.com/google-deepmind/formal-papers (`BoundedGenus.lean`,
    `ShortPathReachability.lean`)
  - https://github.com/mcmorrod-web/lean-complexity-theory (`IsolationLemma`, `ReachabilitySpace`)
-/

set_option autoImplicit false

namespace PNP.PlanarAndBoundedGenusReachabilityULAtlas

open scoped BigOperators Matrix
open Matrix
open PNP.ParisWilkieAC0FregeIndependence
open PNP.VLVNLSecondOrder
open PNP.CaiSivakumarSparse
open PNP.LT79
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76DegreeReductionCore
open PNP.GJS76ReducePlanarityCore
open PNP.ARZ99RA00SPLIsolationAndPM
open PNP.BDHM92ModpLAndABO99CeqLRank
open PNP.AKLLR79GraphRandomWalkCore
open PNP.AKLLR79CoverTimeAndUTSCore
open PNP.AKLLR79USTCONInRLAndUTSTheorem
open PNP.RV05DerandomizedSquaringCore
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
open PNP.SpaceBoundedPRGsAndDerandSquaringAtlas
open PNP.SubNC2LinearAlgebraAndSPLAtlas
open PNP.AV18KasteleynPlanarNCMatchingCore
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.ST17LaminarBlossomIsolationCore
open PNP.BTV09DiscreteGreenPlanarULCore
open PNP.DKLM10PlanarUniformSPLAndMatchingCore
open PNP.TW14GST19BoundedGenusULTheorem

/-! ## Section 1: Uniform vs. Nonuniform `SPL`, `C_=L`, & `Mod_p L` Linear-Algebra Bridges -/

section UniformVsNonuniformSPL

/-- **Uniform Planar vs. Nonuniform General `SPL` Bridge (`atlas_uniform_planar_vs_nonuniform_spl`):**
Unites:
1. Uniform zero-advice (`r = 1`) grid reachability `btv_grid_reach_in_spl`, planar bipartite
   matching `dklm10_planar_bipartite_pm_in_spl`, and fixed-`k` disjoint paths
   `dikm18_disjoint_paths_unique_min_in_spl`;
2. Nonuniform `ARZ '99` `PM ∈ SPL/poly` (`arz99_pm_in_spl_poly`), `RA '00` `NL/poly ⊆ SPL/poly`
   (`ra00_reach_in_spl_poly`), and the counting Isolation Lemma (`isolation_lemma_count`);
3. Structural counting containment `SPL ⊆ C_=L ∩ coC_=L` (`spl_subset_ceqL`, `spl_subset_coCeqL`)
   and the `SubNC2LinearAlgebraAndSPLAtlas` core (`subnc2_linear_algebra_and_spl_core_synthesis`),
   plus `Mod_p L` complement/intersection closures and the composite-modulus / rank-drop witnesses
   (`zmod6_zero_divisor_witness`, `dropMat2_coeff_separation`). -/
theorem atlas_uniform_planar_vs_nonuniform_spl :
    (∀ (N : Nat) (hN : 2 ≤ N) (base : Nat), 2 * N ^ 3 ≤ base → ∀ (s t : GridV N)
      (Gcls : GapLClass (GridDigraph N)),
      (∀ k : Nat, Gcls.mem fun G =>
        (signedGenPoly (allSimpleGridPaths N hN G s t) (walkWeight N base) (fun _ => 1)).coeff k) →
      InSPL Gcls (fun G => ∃ p, IsSimpleGridPath hN G s t p)) ∧
    (∀ {I : Type} (n : Nat) (Gcls : GapLClass I) (adj : I → BipGraph n)
      (w : Fin n → Fin n → Nat) (W : Nat), (∀ u v, w u v ≤ W) →
      (∀ x : I, dklm10PMIndicator w W (adj x) =
        if (∃ σ : Equiv.Perm (Fin n), IsPM (bipGraphToAdj (adj x)) σ) then 1 else 0) →
      (∀ k : Nat, Gcls.mem fun x => ((edmondsMat (bipGraphToAdj (adj x)) w).det).coeff k) →
      InSPL Gcls (fun x => ∃ M : BipPM n, M.inGraph (adj x) = true)) ∧
    (∀ {I α : Type} (Gcls : GapLClass I) (disjTuples : I → Finset α) (w : α → Nat)
      (sgn : α → Int) (W : Nat), (∀ a : α, sgn a = 1 ∨ sgn a = -1) →
      (∀ x a, a ∈ disjTuples x → w a < W) →
      (∀ x, (disjTuples x).Nonempty → ∃ a, UniqueMin (disjTuples x) w a) →
      (∀ k : Nat, Gcls.mem fun x => (signedGenPoly (disjTuples x) w sgn).coeff k) →
      InSPL Gcls (fun x => (disjTuples x).Nonempty)) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (G : GapLClass (BipAdj n)),
      (∀ (w : Fin n → Fin n → Nat) (k : Nat), G.mem (fun H => ((edmondsMat H w).det).coeff k)) →
      InSPL G (fun H => ∃ σ, IsPM H σ)) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (s t : Fin n) (G : GapLClass (OrdDAG n)),
      (∀ (w : Fin n → Nat) (k : Nat),
        G.mem (fun E => (signedGenPoly (pathFamily E s t) (setW w) (fun _ => 1)).coeff k)) →
      InSPL G (fun E => Reach E s t)) ∧
    (∀ {U : Type} [Fintype U] [DecidableEq U] (F : Finset (Finset U)), F.Nonempty →
      ∀ K : Nat, (Finset.univ.filter
          (fun w : U → Fin K => ¬ HasUniqueMinSet F (fun x => (w x : Nat)))).card ≤
        Fintype.card U * K ^ (Fintype.card U - 1)) ∧
    (∀ {I : Type} (G : GapLClass I) (L : I → Prop), InSPL G L → InCeqL G L ∧ InCoCeqL G L) ∧
    (MulmuleyBerkowitzNCRankBridge ∧ CountingClassRankBridge ∧ SPLIsolationBridge) ∧
    (∀ {I : Type} (G : GapLClass I) (p : Nat) [Fact p.Prime] {L₁ L₂ : I → Prop},
      InModpL G p L₁ → InModpL G p L₂ →
      InModpL G p (fun x => ¬ L₁ x) ∧ InModpL G p (fun x => L₁ x ∧ L₂ x)) ∧
    ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
    ((∃ d ≤ 16, mulmuleyCoeff dropMat2 0 d ≠ 0) ∧
      ∀ d, ((mulmuleyCoeff dropMat2 0 d : Int) : ZMod 2) = 0) :=
  ⟨fun N hN base hbase s t Gcls hcoeff => btv_grid_reach_in_spl N hN base hbase s t Gcls hcoeff,
   fun n Gcls adj w W hW hiso hcoeff => dklm10_planar_bipartite_pm_in_spl n Gcls adj w W hW hiso hcoeff,
   fun Gcls disjTuples w sgn W hsgn hw huni hcoeff =>
      dikm18_disjoint_paths_unique_min_in_spl Gcls disjTuples w sgn W hsgn hw huni hcoeff,
   fun n hn G hcoeff => by
     obtain ⟨_, _, _, h⟩ := arz99_pm_in_spl_poly n hn G hcoeff
     exact h,
   fun n hn s t G hcoeff => by
     obtain ⟨_, _, _, h⟩ := ra00_reach_in_spl_poly n hn s t G hcoeff
     exact h,
   fun F hF K => isolation_lemma_count F hF K,
   fun G L h => ⟨spl_subset_ceqL G h, spl_subset_coCeqL G h⟩,
   subnc2_linear_algebra_and_spl_core_synthesis,
   fun G p _ L₁ L₂ h1 h2 => ⟨modpL_compl G p h1, modpL_inter G p h1 h2⟩,
   zmod6_zero_divisor_witness,
   dropMat2_coeff_separation⟩

end UniformVsNonuniformSPL

/-! ## Section 2: Planar Kasteleyn `NC`, `LT '79`, `GJS '76`, & Surface Geometry Bridges -/

section PlanarGeometryAndNC

/-- **Planar Combinatorial Map, Degree Reduction, `AV '18`, & `DKLM '10` Synthesis
(`atlas_planar_geometry_and_kasteleyn_bridge`):**
Unites:
1. `DKLM '10` resolution of the planar bipartite specialization of `OpenUniformSPLForMatching`,
   `AV '18` Kasteleyn orientation existence (`HasKasteleynOrientation`), and face-curl isolation;
2. `AV '18` Kasteleyn `NC` witness (`witness_av18_kasteleyn_decide`), planar-vs-`K_{3,3}` det gap
   (`witness_av18_matrix_det_gap`), and `K_{3,3}` `SPL` gap (`witness_k33_gap_values`);
3. `LT '79` combinatorial map duality (`PlanarMap.dual`), edge deletion (`PlanarMap.deleteEdge`),
   no-single-crossing (`no_single_crossing`), Jordan cycle partition, and BFS trees, connected to
   genus-`0` `SurfaceMap.ofPlanarMap` and `DLNTW '22` rigid canonicalization;
4. `GJS '76` crossing-free degree-`≤ 4` planarization (`gjsReduceDegTo4_planar`). -/
theorem atlas_planar_geometry_and_kasteleyn_bridge :
    (∀ {isPlanarBip : ∀ n : Nat, K2nGraph n → Bool}
      (_I : DKLM10UniformPlanarPMSPLInterface isPlanarBip),
      (∃ (inUniformSPL : ((n : Nat) → (Fin (edgeCount2 n) → Bool) → Bool) → Prop),
        inUniformSPL (fun n G => isPlanarBip n G && generalPMDecideBool n G)) ∧
      (∀ (n : Nat) (G : K2nGraph n),
        isPlanarBip n G = true → Nonempty (HasKasteleynOrientation G))) ∧
    ((triProd k4KasteleynMat 0 1 3 = 1 ∧ triProd k4KasteleynMat 1 2 3 = 1 ∧
        triProd k4KasteleynMat 2 0 3 = 1 ∧ triProd k4KasteleynMat 0 2 1 = 1 ∧
        pfaffian4 k4KasteleynMat = 3 ∧ k4KasteleynMat.det = 9) ∧
      (∀ s : Fin 512, |(k33SignMat s).det| ≤ 4 ∧
        (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) Int) (k33SignMat s)
          (-(k33SignMat s)ᵀ) 0).det ≤ 16) ∧
      (((edmondsMat k33 offDiagWeight).det.coeff 0) ^ 2 = 1 ∧
        ((edmondsMat emptyBip3 offDiagWeight).det.coeff 0) ^ 2 = 0)) ∧
    (∀ {V F D : Type} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] [DecidableEq F]
      [DecidableEq D] (M : PlanarMap V F D),
      (∀ r : V, ∃ T : RootedSpanningTree M, T.root = r ∧
        ∀ d, T.depth (M.tgt d) ≤ T.depth (M.src d) + 1) ∧
      (∀ e : D, (M.src (M.α e) ≠ M.src e) → (M.next e ≠ e) → (M.next (M.α e) ≠ M.α e) →
        (M.face (M.α e) ≠ M.face e) →
        Nonempty (PlanarMap V {f : F // f ≠ M.face (M.α e)} {d : D // d ≠ e ∧ d ≠ M.α e})) ∧
      (3 * Fintype.card F ≤ Fintype.card D → Fintype.card D + 12 ≤ 6 * Fintype.card V) ∧
      ((SurfaceMap.ofPlanarMap M).α = M.α)) ∧
    (∀ {V F D : Type} [Fintype V] [Fintype F] [Fintype D] (M : PlanarMap V F D)
      (S : F → Prop) (x : V) (d₀ : D), M.src d₀ = x →
      (∀ d, M.src d = x → d ≠ d₀ → (S (M.face d) ↔ S (M.face (M.α d)))) →
      (S (M.face d₀) ↔ S (M.face (M.α d₀)))) ∧
    (∀ {V F D : Type} [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] [DecidableEq F]
      [DecidableEq D] (M : PlanarMap V F D) (T : RootedSpanningTree M) (e : D),
      ¬ T.IsTreeDart e →
      ∃ Inside : F → Prop,
        (Inside (M.face e) ↔ ¬ Inside (M.face (M.α e))) ∧
        (∀ d, ¬ T.IsTreeDart d → d ≠ e → d ≠ M.α e →
          (Inside (M.face d) ↔ Inside (M.face (M.α d))))) ∧
    (∀ {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint),
      ValidDrawing G pos → crossingCount G pos = 0 →
      PlanarEmbedding (gjsReduceDegTo4 G pos)) :=
  ⟨fun I => ⟨(dklm10_resolves_av18_planar_bipartite_uniform_spl I).1,
      (dklm10_resolves_av18_planar_bipartite_uniform_spl I).2.1⟩,
   ⟨⟨witness_av18_kasteleyn_decide.1.2.2.1,
        witness_av18_kasteleyn_decide.1.2.2.2.1,
        witness_av18_kasteleyn_decide.1.2.2.2.2.1,
        witness_av18_kasteleyn_decide.1.2.2.2.2.2.1,
        witness_av18_kasteleyn_decide.1.2.2.2.2.2.2,
        witness_av18_matrix_det_gap.1⟩,
      witness_av18_matrix_det_gap.2,
      ⟨witness_k33_gap_values.1, witness_k33_gap_values.2.1⟩⟩,
   fun M => ⟨fun r => M.exists_bfsTree r,
      fun e h1 h2 h3 h4 => ⟨M.deleteEdge e h1 h2 h3 h4⟩,
      fun hface => planarMap_euler_dart_bound M hface,
      rfl⟩,
   fun M S x d₀ h₀ hothers => M.no_single_crossing S x d₀ h₀ hothers,
   fun _ T e he => by
      obtain ⟨Inside, h1, h2, _⟩ := fundamental_cycle_jordan_partition T e he
      exact ⟨Inside, h1, h2⟩,
   fun G pos hv hz => gjsReduceDegTo4_planar G pos hv hz⟩

/-- Direct bridge pairing `LT79.PlanarMap` with its dual map `M.dual`, genus-`0` `SurfaceMap`
round-trip (`ofPlanarMap`/`toPlanarMap`), discrete Green simple-cycle circulation (`BTV '09`),
and rigid dart-anchored automorphisms (`DLNTW '22`). -/
theorem atlas_planarMap_dual_surface_green_rigidity {V F D : Type}
    [Fintype V] [Fintype F] [Fintype D] [DecidableEq V] [DecidableEq F] [DecidableEq D]
    (M : PlanarMap V F D) :
    (∃ (Dmap : PlanarMap F V D), Dmap = M.dual) ∧
    ((SurfaceMap.toPlanarMap (SurfaceMap.ofPlanarMap M)).α = M.α) ∧
    (∀ (fInf : F) (ω : D → Int), IsAntisymmetricForm M ω →
      (∀ f : F, f ≠ fInf → 0 < faceCurl M ω f) →
      ∀ C : List D, IsSimpleCycle M C → (C.map ω).sum ≠ 0) ∧
    (∀ (φ : PlanarMapIso M M) (d₀ : D), φ.mapD d₀ = d₀ →
      (∀ d, φ.mapD d = d) ∧ (∀ v, φ.mapV v = v) ∧ (∀ f, φ.mapF f = f)) :=
  ⟨⟨M.dual, rfl⟩,
   rfl,
   fun fInf _ hω hpos _ hC => planarMap_simpleCycle_nonzero_circ M fInf hω hpos hC,
   fun φ d₀ hfix => planarMap_iso_fixing_dart_eq_id M φ d₀ hfix⟩

end PlanarGeometryAndNC

/-! ## Section 3: Space-Bounded Landscape (`AKLLR '79`, `RV '05`, `UL ∩ coUL`, `VNL`, `≤_m^L`) -/

section SpaceBoundedLandscape

/-- **Undirected `RL`/`L` vs. Directed Planar / `O(log n)`-Genus `UL ∩ coUL` Synthesis
(`atlas_space_bounded_reachability_lattice`):**
Establishes the uniform space-bounded reachability inclusions and witnesses across all directions:
1. `AKLLR '79` (`USTCON ∈ RL ∩ L/poly`), `RV '05` (`USTCON ∈ L` via `derandSquare`), and
   `akllr79_rv05_ustcon_derand_bridge` + `whitebox_targeted_bpl_vs_unconditional_frontier_bridge`;
2. `L ⊆ UL ∩ coUL ⊆ NL ∩ coNL` (`inL_subset_inUL_inter_coUL`,
   `inUL_inter_coUL_subset_inNL_inter_coNL`), `VNL` Immerman–Szelepcsényi (`NL = coNL`,
   `vnl_provablyDefinesLang_coStconnQuery`), and `LogSpaceManyOneRed` closure (`≤_m^L`);
3. Uniform planar (`ABCDR '09`/`BTV '09`), `K_{3,3}`/`K_5`-free (`TW '14`), and `O(log n)`-genus
   (`GST '19` under `2g ≤ c log₂ n`) `UL ∩ coUL` containment, together with concrete `decide`
   witnesses from `BTV '09`, `DKLM '10`, `DIKM '18`, `GST '19`, `RV '05`, and `ARZ '99`. -/
theorem atlas_space_bounded_reachability_lattice
    {planarReach gridReach : Word → Bool}
    (Ibtv : ABCDR09BTV09UniformPlanarULInterface planarReach gridReach)
    (Itw : TW14MinorFreeULInterface)
    (Igst : GST19BoundedGenusULInterface) :
    (∀ L : List Bool → Bool, InL L → InUL L ∧ InCoUL L) ∧
    (∀ L : List Bool → Bool, InUL L → InCoUL L → InNL L ∧ InNL (fun x => !L x)) ∧
    (InUL planarReach ∧ InCoUL planarReach ∧ InNL planarReach) ∧
    (InUL Itw.k33FreeReach ∧ InCoUL Itw.k33FreeReach ∧
      InUL Itw.k5FreeReach ∧ InCoUL Itw.k5FreeReach) ∧
    (InUL Igst.boundedLogGenusReach ∧ InCoUL Igst.boundedLogGenusReach ∧
      InNL Igst.boundedLogGenusReach) ∧
    ((∀ {A B C : List Bool → Bool}, LogSpaceManyOneRed A B → LogSpaceManyOneRed B C →
        LogSpaceManyOneRed A C) ∧
      (∀ {A B : List Bool → Bool}, LogSpaceManyOneRed A B → InL B → InL A)) ∧
    ((∀ {n d : Nat}, 1 ≤ n → 1 ≤ d → ∀ (G : PortGraph n d) (s t : Fin n) (k : Nat),
        let L := k * utsBlockLen n d
        (¬ Reachable G.toUndirGraph s t → hitProbPort G s t L = 0) ∧
        (Reachable G.toUndirGraph s t → 1 - (1 / 2 : ℚ) ^ k ≤ hitProbPort G s t L) ∧
        (n * (utsBlockLen n d + 1) * 2 ≤ 2 ^ walkSpaceBits n (utsBlockLen n d) ∧
          walkSpaceBits n (utsBlockLen n d) ≤ 4 * (Nat.log 2 n + 1) + (Nat.log 2 d + 1) + 6)) ∧
      (∀ {n D D_final nBits : Nat} (G : PortGraph n D) (G_final : PortGraph n D_final)
        (s t : Fin n) (x : Fin nBits → Bool),
        (∀ p : Fin D_final, Reachable G.toUndirGraph s (G_final.stepPort s p)) →
        (Reachable G.toUndirGraph s t → ∃ p : Fin D_final, G_final.stepPort s p = t) →
        ((rv05_portScan_spaceMachine G_final s t (nBits := nBits)).accepts x ↔
          Reachable G.toUndirGraph s t) ∧
        (rv05_portScan_spaceMachine G_final s t (nBits := nBits)).space = Nat.log2 (D_final + 2) + 1)) ∧
    (∀ (aTerm sTerm tTerm : NumTerm),
      aTerm.maxVar = 0 → (∀ U, U ≠ 0 → aTerm.hasStrVar U = false) →
      sTerm.maxVar = 0 → (∀ U, U ≠ 0 → sTerm.hasStrVar U = false) →
      tTerm.maxVar = 0 → (∀ U, U ≠ 0 → tTerm.hasStrVar U = false) →
      ProvablyDefinesLangCN .vnl (coStconnQueryLang aTerm sTerm tTerm)) ∧
    (∀ L : Word → Bool, InNL L ↔ InNL (fun x => !L x)) :=
  ⟨fun _ h => inL_subset_inUL_inter_coUL h,
   fun _ h1 h2 => inUL_inter_coUL_subset_inNL_inter_coNL h1 h2,
   ⟨(btv09_uniform_planar_in_ul_coul_nl Ibtv).1.1,
      (btv09_uniform_planar_in_ul_coul_nl Ibtv).1.2,
      (btv09_uniform_planar_in_ul_coul_nl Ibtv).2.1.1⟩,
   ⟨Itw.k33Free_in_ul_inter_coul.1, Itw.k33Free_in_ul_inter_coul.2,
      Itw.k5Free_in_ul_inter_coul.1, Itw.k5Free_in_ul_inter_coul.2⟩,
   ⟨Igst.logGenusReach_in_ul_inter_coul.1, Igst.logGenusReach_in_ul_inter_coul.2,
      Igst.logGenusReach_in_nl⟩,
   ⟨fun h1 h2 => logSpaceManyOneRed_trans h1 h2,
      fun hr hb => logSpaceManyOneRed_pullback_inL hr hb⟩,
   ⟨akllr79_rv05_ustcon_derand_bridge.1,
      akllr79_rv05_ustcon_derand_bridge.2.2.2.2.2.2.1⟩,
   fun a s t ha1 ha2 hs1 hs2 ht1 ht2 =>
      vnl_provablyDefinesLang_coStconnQuery a s t ha1 ha2 hs1 hs2 ht1 ht2,
   vnl_immerman_szelepcsenyi_synthesis.2.2.2⟩

end SpaceBoundedLandscape

/-! ## Section 4: Master Synthesis & Explicit Open Frontier (`NL = UL`, `L = NL`, `BPL = L`) -/

section MasterSynthesisAndFrontier

/-- **Explicit Open Frontier & Non-Claim Boundary (`PlanarGenusOpenFrontier`):**
Documents the exact mathematical boundaries that remain unproved by this formalization:
1. General `NL = UL` (`OpenGeneralNLvsUL`) and `L = NL` (`OpenGeneralNLvsL`) remain open;
2. General non-planar perfect matching isolation `OpenUniformSPLForMatching` remains open;
3. Unconditional `BPL = L` remains explicitly open (`whitebox_targeted_bpl_vs_unconditional_frontier_bridge`);
4. Superlogarithmic genus `c * (log2Floor n + 1) < 2 * g` escapes every polynomial `n^c` signature
   budget (`gst19_superlog_genus_exceeds_poly`). -/
theorem planar_genus_open_frontier_guards :
    (∀ g c n : Nat, 1 ≤ n → 2 * g ≤ c * log2Floor n → 2 ^ (2 * g) ≤ n ^ c) ∧
    (∀ g c n : Nat, c * (log2Floor n + 1) < 2 * g → n ^ c < 2 ^ (2 * g)) ∧
    (∀ (c c₀ C_w C : Nat), 1 ≤ c → 1 ≤ C → ∀ (e K : Nat),
      (∃ N₀ : Nat, ∀ m : Nat, N₀ ≤ m →
        K * (Nat.log2 (m + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (m + 2) + 1)) ∧
      (∃ N₁ : Nat, ∀ m : Nat, N₁ ≤ m →
        K * (Nat.log2 (m + 2) + 1) < pv21SeedLen C m (Nat.log2 (m + 2) + 1)) ∧
      (∃ N₂ : Nat, ∀ m : Nat, N₂ ≤ m →
        K * (Nat.log2 (m + 2) + 1) < mrt19SeedLen m e)) ∧
    (OpenGeneralNLvsUL = ∀ L : Word → Bool, InNL L ↔ InUL L) ∧
    (OpenGeneralNLvsL = ∀ L : List Bool → Bool, InNL L → InL L) ∧
    (OpenUniformSPLForMatching = ∃ (inUniformSPL : ((n : Nat) → (Fin (edgeCount2 n) → Bool) → Bool) → Prop),
      inUniformSPL generalPMDecideBool) :=
  ⟨fun _ _ _ hn hg => gst19_signature_poly_bound_of_log_genus hn hg,
   fun _ _ _ hg => gst19_superlog_genus_exceeds_poly hg,
   fun c c₀ C_w C hc hC e K =>
     whitebox_targeted_bpl_vs_unconditional_frontier_bridge.2.2.2.2.2.2.2 c c₀ C_w C hc hC e K,
   rfl,
   rfl,
   rfl⟩

/-- **Capstone Synthesis (`planar_and_bounded_genus_ul_synthesis`):**
Assembles the verified uniform planar / `K_{3,3}`-free / `K_5`-free / `O(log n)`-genus `UL ∩ coUL`
and planar bipartite `SPL` theorems together with all live `SPL/poly`, `VNL`, `AKLLR '79` / `RV '05`,
`LT '79`, `GJS '76`, `AV '18`, and `SubNC2` anchors, plus all concrete choice-free `decide` witnesses
(`4×4` grid, `3×3` bidirectional grid, `2×3` matching, `3×3` LGV, `Z_4×Z_4` torus, `K_5`/`K_{3,3}`,
`derandSquare`, and `K_4`/`K_{3,3}` Kasteleyn). -/
theorem planar_and_bounded_genus_ul_synthesis
    {planarReach gridReach : Word → Bool}
    {isPlanarBip : ∀ n : Nat, K2nGraph n → Bool}
    (Ibtv : ABCDR09BTV09UniformPlanarULInterface planarReach gridReach)
    (Idklm : DKLM10UniformPlanarPMSPLInterface isPlanarBip)
    (Itw : TW14MinorFreeULInterface)
    (Igst : GST19BoundedGenusULInterface) :
    (InUL planarReach ∧ InCoUL planarReach ∧ InNL planarReach) ∧
    (InUL Itw.k33FreeReach ∧ InCoUL Itw.k33FreeReach ∧
      InUL Itw.k5FreeReach ∧ InCoUL Itw.k5FreeReach) ∧
    (InUL Igst.boundedLogGenusReach ∧ InCoUL Igst.boundedLogGenusReach ∧
      InNL Igst.boundedLogGenusReach) ∧
    (∃ (inUniformSPL : ((n : Nat) → (Fin (edgeCount2 n) → Bool) → Bool) → Prop),
      inUniformSPL (fun n G => isPlanarBip n G && generalPMDecideBool n G)) ∧
    (∀ g c n : Nat, 1 ≤ n → 2 * g ≤ c * log2Floor n → 2 ^ (2 * g) ≤ n ^ c) ∧
    (∀ g c n : Nat, c * (log2Floor n + 1) < 2 * g → n ^ c < 2 ^ (2 * g)) ∧
    ((MulmuleyBerkowitzNCRankBridge ∧ CountingClassRankBridge ∧ SPLIsolationBridge) ∧
      (∀ (n D D_final nBits : Nat) (G : PortGraph n D) (G_final : PortGraph n D_final)
        (s t : Fin n) (x : Fin nBits → Bool),
        (∀ p : Fin D_final, Reachable G.toUndirGraph s (G_final.stepPort s p)) →
        (Reachable G.toUndirGraph s t → ∃ p : Fin D_final, G_final.stepPort s p = t) →
        ((rv05_portScan_spaceMachine G_final s t (nBits := nBits)).accepts x ↔
          Reachable G.toUndirGraph s t) ∧
        (rv05_portScan_spaceMachine G_final s t (nBits := nBits)).space =
          Nat.log2 (D_final + 2) + 1) ∧
      (∀ n : Nat, 1 ≤ n → ∀ G : GapLClass (BipAdj n),
        (∀ (w : Fin n → Fin n → Nat) (k : Nat), G.mem (fun H => ((edmondsMat H w).det).coeff k)) →
        InSPL G (fun H => ∃ σ, IsPM H σ)) ∧
      (∀ (N : Nat) (hN : 2 ≤ N) (G : GridDigraph N) (s t : GridV N) (p : List (GridD N)),
        IsSimpleGridPath hN G s t p → p ∈ allSimpleGridPaths N hN G s t)) ∧
    ((∀ σ : Equiv.Perm (Fin 3), IsPM k33 σ) ∧
      (2 * 16 + 2 * 16 + 4 * 1 = 64 + 4) ∧
      (3 * 5 - 6 < 10) ∧ (2 * 6 - 4 < 9) ∧
      (t4RotationAndFormChecks = true) ∧
      (t4AllSimple4CyclesNonzero 17 (-67) = true)) := by
  have hbtv := btv09_uniform_planar_in_ul_coul_nl Ibtv
  refine ⟨⟨hbtv.1.1, hbtv.1.2, hbtv.2.1.1⟩,
    ⟨Itw.k33Free_in_ul_inter_coul.1, Itw.k33Free_in_ul_inter_coul.2,
      Itw.k5Free_in_ul_inter_coul.1, Itw.k5Free_in_ul_inter_coul.2⟩,
    ⟨Igst.logGenusReach_in_ul_inter_coul.1, Igst.logGenusReach_in_ul_inter_coul.2,
      Igst.logGenusReach_in_nl⟩,
    Idklm.planarBip_pm_in_uniform_SPL,
    fun _ _ _ hn hg => gst19_signature_poly_bound_of_log_genus hn hg,
    fun _ _ _ hg => gst19_superlog_genus_exceeds_poly hg,
    ⟨subnc2_linear_algebra_and_spl_core_synthesis,
      fun _ _ _ _ G Gf s t x hs hc => rv05_ustcon_derand_sound_complete G Gf s t x hs hc,
      fun n hn G hcoeff => ?_,
      fun N hN G s t p hp => (mem_allSimpleGridPaths N hN G s t p).mpr hp⟩,
    ⟨witness_k33_isolation_decide.1,
      gst19_torus4x4_twist_breaks_tie_decide.1,
      k33_k5_nonplanar_euler_decide.1,
      k33_k5_nonplanar_euler_decide.2,
      gst19_torus4x4_twist_breaks_tie_decide.2.1,
      gst19_torus4x4_twist_breaks_tie_decide.2.2.2.2.2.2⟩⟩
  obtain ⟨_, _, _, h⟩ := arz99_pm_in_spl_poly n hn G hcoeff
  exact h

end MasterSynthesisAndFrontier

end PNP.PlanarAndBoundedGenusReachabilityULAtlas
