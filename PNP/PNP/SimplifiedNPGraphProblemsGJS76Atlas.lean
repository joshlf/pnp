/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76SimplifiedNPCompleteTheorem
import PNP.GraphColoringAndHajosEFAtlas
import PNP.AlgebraicGraphColoringAtlas
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Simplified NP-Complete Graph Problems Atlas (Garey–Johnson–Stockmeyer 1976)

Master repository atlas uniting the constructive mechanization of Garey, Johnson, & Stockmeyer
(1976), *"Some simplified NP-complete graph problems"*, *Theoretical Computer Science*
**1**(3):237–267 (`doi:10.1016/0304-3975(76)90059-1`; *6th ACM STOC '74*, pp. 47–63,
`doi:10.1145/800119.803884`), with the broader coloring, independent-set proof complexity,
time-space tableau, and complexity-barrier synthesis in `PNP`:

1. **Planar Degree-`4` `3`-Colorability & Sharp Tractability Thresholds (`Section 1`):**
   - Planar `W_4` (`13`-vertex) and `W_41` (`41`-vertex) crossing-transfer gadgets, straight-line
     planarization (`gjsPlanarize3Color`), `H_3` degree-`4` sector fan reduction (`gjsReduceDegTo4`),
     `MAX-2SAT` `10`-clause gadget (`7` vs. `6`), unweighted simple `SIMPLE MAX-CUT` (`K_{B, B}`
     cores), and cubic (`Δ ≤ 3`) `VertexCover` / `IndependentSet` reductions.
   - Word-level `PolyManyOneRed`, `SAT ≤_m^p L` (`SatManyOneRed`), computable polynomial-time
     `NPVerifier` witnesses (with binary-lattice bounded `Planar-3-COLOR(Δ ≤ 4)` soundness),
     contrasted against exact `P`-side solvers (`twoColorDecide`, `deg2MaxIndSet`,
     `deg2VertexCoverDecide`, `twoSATDecide`) and **Brooks' Degree-`3` Contrast**
     (`deg3_noK4_threeColorable`: every `K₄`-free graph of degree `Δ ≤ 3` is `3`-colorable).
2. **Cross-Domain Repository Synthesis (`Section 2`):**
   - Bridges GJS (1976) `Planar-3-COLOR(Δ ≤ 4)` and Brooks' `Δ ≤ 3` threshold directly with
     `GraphColoringAndHajosEFAtlas` (Hajós completeness, Pitassi–Urquhart `EF` `p`-equivalence,
     BCMM random `3`-coloring lower bounds, and Diffie–Hellman non-interpolation) and
     `AlgebraicGraphColoringAtlas` (PC/NS polynomial encodings, Lauria–Nordström bounded-degree
     gadget `1`-in-`3` SAT pullback, and CEI Gröbner hardness).
   - Connects GJS (1976) cubic `VertexCover(Δ ≤ 3)` / `IndependentSet(Δ ≤ 3)` NP-completeness and
     `Δ ≤ 2` tractability with `IndependentSetAndVertexCoverCNFCore` (Gallai complement duality and
     clique-cover `DAGRes` collapse) and `GraphIndependentSetProofComplexityAtlas` (Beame–
     Impagliazzo–Sabharwal sparse-graph and Turán hierarchy lower bounds).
   - Aligns polynomial-size GJS reduction chains with `SATTimeSpaceTradeoff` ($\Theta(T^4)$ unary
     tableaux and indirect-diagonalization exponent ceiling) and `GrandBarrierSynthesis`
     (`four_barrier_and_escape_route_synthesis` and `seven_way_not_inP_satWord_equivalence`).

**Prior-art credit (Rev 92 scope boundary):** We explicitly credit `cslib-frontier`
(`NCL/Planar/Crossover.lean` and `VertexCover/Matching.lean`),
`PierreSenellart/descriptive-complexity` (`DescriptiveComplexity/Problems/ThreeColorability.lean`),
and Isabelle AFP `Karp21` for general graph `NP`-completeness reductions; our contribution
formalizes the distinct Garey–Johnson–Stockmeyer (1976) planar `W_4` crossover `Δ ≤ 4`
`3-COLOR`, `10`-clause `MAX-2SAT` gadget, unweighted `SIMPLE MAX-CUT`, cubic `Δ ≤ 3` `VC`/`IS`
sharpening, and exact `P`-side / Brooks degree-`3` dichotomy contrasts.
-/

set_option autoImplicit false

namespace PNP.SimplifiedNPGraphProblemsGJS76Atlas

open PNP.Fortune79
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76DegreeReductionCore
open PNP.GJS76ReducePlanarityCore
open PNP.GJS76ReductionAndBrooksCore
open PNP.GJS76SimplifiedNPCompleteTheorem
open PNP.GraphColoringAndHajosEFAtlas
open PNP.AlgebraicGraphColoringAtlas
open PNP.GraphIndependentSetProofComplexityAtlas
open PNP.SATTimeSpaceTradeoff
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: GJS (1976) Flagship `NP`-Completeness & Sharp Threshold Package -/

/-- Unified record collecting all `5` flagship GJS (1976) `NP`-completeness bundles, bidirectional
gadget equivalences, planar / degree certificates, concrete kernel-checked witnesses, `P`-side
solvers, and Brooks' degree-`3` contrast. -/
structure GJS76CompleteReductionPackage where
  -- Flagship `Planar-3-COLOR(Δ ≤ 4)` bundle (`NPVerifier`, word/formula reductions).
  planar_deg4_3color :
    NPVerifier planarBoundedThreeColorLang ×
    PolyManyOneRed threeSATLang planarBoundedThreeColorLang ×
    PolyManyOneRed threeSATLang planarDeg4ThreeColorLang ×
    SatManyOneRed planarBoundedThreeColorLang ×
    SatManyOneRed planarDeg4ThreeColorLang
  -- Soundness from bounded `Planar-3-COLOR(Δ ≤ 4)` to unbounded `planarDeg4ThreeColorLang`.
  planar_bounded_sound :
    ∀ x : Fortune79.Word,
      planarBoundedThreeColorLang x = true → planarDeg4ThreeColorLang x = true
  -- Planar embedding, `Δ ≤ 4`, and `3`-colorability equivalence of `threeSATToPlanarDeg4_3Color`.
  planar_reduction_specs :
    ∀ {n : Nat} (φ : GJS3SAT n),
      PlanarEmbedding (threeSATToPlanarDeg4_3Color φ) ∧
      DegAtMost4 (threeSATToPlanarDeg4_3Color φ) ∧
      (IsSat3SAT φ ↔ IsKColorable (threeSATToPlanarDeg4_3Color φ) 3)
  -- Flagship `MAX-2SAT` `NP`-completeness bundle.
  max2sat :
    NPVerifier max2SATLang ×
    PolyManyOneRed threeSATLang max2SATLang ×
    SatManyOneRed max2SATLang
  -- Bidirectional `10`-clause `3-SAT → MAX-2SAT` `7` vs. `6` equivalence.
  max2sat_iff :
    ∀ {n : Nat} (φ : GJS3SAT n),
      IsSat3SAT φ ↔ HasMax2SAT (threeSATToMax2SAT φ) (7 * φ.length)
  -- Flagship `SIMPLE MAX-CUT` `NP`-completeness bundle.
  simple_maxcut :
    NPVerifier simpleMaxCutLang ×
    PolyManyOneRed max2SATLang simpleMaxCutLang ×
    PolyManyOneRed threeSATLang simpleMaxCutLang ×
    SatManyOneRed simpleMaxCutLang
  -- Bidirectional `MAX-2SAT → SIMPLE MAX-CUT` unweighted `K_{B, B}` equivalence.
  simple_maxcut_iff :
    ∀ {n : Nat} (φ : GJS2SAT n) (k : Nat),
      HasMax2SAT φ k ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k)
  -- Flagship cubic (`Δ ≤ 3`) `VertexCover` `NP`-completeness bundle.
  cubic_vc :
    NPVerifier cubicVCLang ×
    PolyManyOneRed threeSATLang cubicVCLang ×
    SatManyOneRed cubicVCLang
  -- Flagship cubic (`Δ ≤ 3`) `IndependentSet` `NP`-completeness bundle.
  cubic_is :
    NPVerifier cubicIndSetLang ×
    PolyManyOneRed threeSATLang cubicIndSetLang ×
    SatManyOneRed cubicIndSetLang
  -- Cubic degree bound and bidirectional `VertexCover`/`IndependentSet` equivalences.
  cubic_vc_is_specs :
    ∀ {n : Nat} (φ : GJS3SAT n),
      DegAtMost3 (threeSATToCubicVC φ) ∧
      (IsSat3SAT φ ↔ HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ)) ∧
      (IsSat3SAT φ ↔ HasIndSet (threeSATToCubicVC φ) (threeSATToCubicISTarget φ))
  -- Kernel-checked all-`9` boundary colorings of `W_4` (`13`v) and `W_41` (`41`v).
  w4_witness :
    ∀ a b : Fin 3,
      IsProperKColoring gjsCrossoverGadget 3 (gjsCrossoverWitness a b) ∧
      gjsCrossoverWitness a b 0 = a ∧ gjsCrossoverWitness a b 1 = b ∧
      gjsCrossoverWitness a b 2 = a ∧ gjsCrossoverWitness a b 3 = b ∧
      IsProperKColoring gjsCrossoverGadgetDeg4 3 (liftG24ToDeg4 (gjsCrossoverWitness a b)) ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 0 = a ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 1 = b ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 2 = a ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 3 = b
  -- Kernel-checked `10`-clause `MAX-2SAT` `7` vs. `6` sample witness.
  max2sat_witness :
    sat2Count gjs10ClauseSampleBlock (fun i => i == 0) = 7 ∧
    sat2Count gjs10ClauseSampleBlock (fun _ => false) = 6 ∧
    ∀ fn : Fin 4 → Bool, fn 0 = false → fn 1 = false → fn 2 = false →
      sat2Count gjs10ClauseSampleBlock fn ≤ 6
  -- Kernel-checked degree-`3` contrast witnesses `C_4` vs. `K_4`.
  c4_k4_witness :
    (DegAtMost3 c4Graph ∧ NoK4 c4Graph ∧ IsKColorable c4Graph 3) ∧
    (DegAtMost3 k4Graph ∧ ¬ NoK4 k4Graph ∧ ¬ IsKColorable k4Graph 3)
  -- `P`-side exact solvers (`2-COLOR`, `Δ ≤ 2` `IS`/`VC`, `2-SAT`) and Brooks' `Δ ≤ 3` `NoK4` theorem.
  sharp_dichotomy :
    (∀ {n : Nat} (G : GJSGraph n), twoColorDecide G = true ↔ IsKColorable G 2) ∧
    (∀ {n : Nat} (G : GJSGraph n), HasMaxDeg G 2 →
      (∀ S : Finset (Fin n), IsIndSet G S → S.card ≤ (deg2MaxIndSet G).card) ∧
      (∀ s : Nat, deg2VertexCoverDecide G s = true ↔ HasVertexCover G s)) ∧
    (∀ {n : Nat} (φ : GJS2SAT n), twoSATDecide φ = true ↔ IsSat2SAT φ) ∧
    (∀ {n : Nat} (G : GJSGraph n), DegAtMost3 G → NoK4 G → IsKColorable G 3)

/-- Constructive instantiation of `GJS76CompleteReductionPackage`. -/
noncomputable def gjs76_complete_reduction_package : GJS76CompleteReductionPackage where
  planar_deg4_3color := gjs76_planar_deg4_3color_np_complete
  planar_bounded_sound := fun _ hx => planarBoundedThreeColorLang_sound hx
  planar_reduction_specs := fun φ =>
    ⟨threeSATToPlanarDeg4_3Color_planar φ,
     threeSATToPlanarDeg4_3Color_maxDeg φ,
     threeSATToPlanarDeg4_3Color_iff φ⟩
  max2sat := gjs76_max2sat_np_complete
  max2sat_iff := fun φ => threeSATToMax2SAT_iff φ
  simple_maxcut := gjs76_simple_maxcut_np_complete
  simple_maxcut_iff := fun φ k =>
    PNP.GJS76SimplifiedNPCompleteTheorem.max2SATToSimpleMaxCut_iff φ k
  cubic_vc := gjs76_cubic_vertex_cover_np_complete
  cubic_is := gjs76_cubic_indset_np_complete
  cubic_vc_is_specs := fun φ =>
    ⟨threeSATToCubicVC_maxDeg φ,
     PNP.GJS76SimplifiedNPCompleteTheorem.threeSATToCubicVC_iff φ,
     PNP.GJS76SimplifiedNPCompleteTheorem.threeSATToCubicIndSet_iff φ⟩
  w4_witness := PNP.GJS76SimplifiedNPCompleteTheorem.w4_and_w41_all_9_boundary_colorings
  max2sat_witness := PNP.GJS76SimplifiedNPCompleteTheorem.max2sat_10clause_7_vs_6
  c4_k4_witness := PNP.GJS76SimplifiedNPCompleteTheorem.c4_k4_deg3_contrast_witness
  sharp_dichotomy := gjs76_sharp_complexity_dichotomy

/-! ## Section 2: Six-Way Cross-Domain Synthesis Package & Master Atlas -/

/-- Bridges the GJS (1976) reduction chain across all six live repository atlases and barrier
foundations: Hajós/EF coloring, algebraic Gröbner coloring, sparse-graph IS/VC proof complexity,
Gallai VC/IS CNF duality, $\Theta(T^4)$ time-space indirect diagonalization, and the four-barrier
synthesis under `Entailment.Consistent Peano`. -/
structure GJS76CrossDomainBridgePackage where
  -- 1. Hajós completeness, Pitassi–Urquhart `EF`, and BCMM random `3`-coloring lower bounds.
  coloring_hajos_ef : GraphColoringAndHajosEFAtlasPackage
  -- 2. Algebraic `k`-colorability encodings, LN17 bounded-degree gadgets, and CEI Gröbner hardness.
  algebraic_coloring : AlgebraicGraphColoringAtlasPackage
  -- 3. Sparse-graph `TreeRes`/`DAGRes`/`CDCL` independent-set & vertex-cover proof complexity.
  indset_proof_complexity : GraphIndependentSetProofComplexityAtlasPackage
  -- 4. Exact Gallai complement duality and `2`-clique-cover `DAGRes` collapse bridging cubic `VC`/`IS`.
  cubic_vc_is_duality :
    (∀ {n s : Nat} (G : SimpleGraphSpec n), HasVertexCover G s ↔ HasIndSet G (n - s)) ∧
    (∀ {n m k : Nat} {G : SimpleGraphSpec n}, m ≤ k → HasIndSet G k → HasIndSet G m) ∧
    (∀ {n : Nat} (φ : GJS3SAT n),
      HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ) ↔
      HasIndSet (threeSATToCubicVC φ) (threeSATToCubicVCVerts φ - threeSATToCubicVCTarget φ)) ∧
    (∀ n : Nat,
      ¬ HasIndSet (cliqueUnionGraph n 2) 3 ∧
      ∃ π : DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3),
        π.size ≤ 36 * n ^ 2 + 8 * n + 9)
  -- 5. Quartic unary Cook–Levin tableaux (`Θ(T⁴)`) and indirect-diagonalization ceiling (`c* < 2`).
  time_space_barriers :
    (∀ (p : BinaryMachine.Program) (x : SATCertificate.Word) (m T : Nat),
      (SATCertificate.compileTableauWord p x m T).length ≤
        1630000 * (p.length + 1) ^ 4 * (T + 1) ^ 2 * (T + x.length + m + 2) ^ 2 ∧
      (SATCertificate.compileTableauWord p x m T).length ≤
        1630000 * (p.length + 1) ^ 4 * (T + x.length + m + 2) ^ 4 ∧
      (SATCertificate.satWord (SATCertificate.compileTableauWord p x m T) = true ↔
        ∃ w : SATCertificate.Word, w.length = m ∧ BinaryMachine.evaluate p (x ++ w) T = some true)) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    SATInDTIMESpace barrierModel 2 0
  -- 6. Unified `7`-way `¬InP satWord` equivalence and consistent-Peano `4`-barrier synthesis.
  grand_barrier_bridge :
    Entailment.Consistent Peano →
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0

/-- Constructive instantiation of `GJS76CrossDomainBridgePackage` uniting all 6 live repository
atlases without modifying tracked modules. -/
theorem gjs76_cross_domain_bridge_package : GJS76CrossDomainBridgePackage where
  coloring_hajos_ef := graph_coloring_and_hajos_ef_grand_atlas
  algebraic_coloring := algebraic_graph_coloring_grand_atlas
  indset_proof_complexity := graph_independent_set_proof_complexity_grand_atlas
  cubic_vc_is_duality :=
    ⟨fun G => hasVertexCover_iff_hasIndSet_sub G,
     fun hmk hk => hasIndSet_of_le hmk hk,
     fun φ => hasVertexCover_iff_hasIndSet_sub (threeSATToCubicVC φ),
     fun n => cliqueUnionGraph_3_indSetCNF_poly_dagRes n⟩
  time_space_barriers :=
    ⟨quartic_tseitin_tableau, indirect_diag_ceiling_barrier, indirect_diag_barrier_model⟩
  grand_barrier_bridge := fun hcon => by
    have hgb := @four_barrier_and_escape_route_synthesis hcon
    exact ⟨hgb.1.1.2.1, hgb.1.1.2.2.2.2.1, hgb.2.2.1.2.2⟩

/-- **Grand Simplified NP-Complete Graph Problems Atlas Package
(`SimplifiedNPGraphProblemsGJS76AtlasPackage`):** combines the complete GJS (1976) reduction web,
sharp degree/clause thresholds, Brooks' `Δ ≤ 3` theorem, and six-way repository cross-bridges. -/
structure SimplifiedNPGraphProblemsGJS76AtlasPackage where
  -- Complete GJS (1976) `NP`-completeness web and sharp `P` vs. `NP`-complete threshold package.
  gjs76 : GJS76CompleteReductionPackage
  -- Cross-domain bridges into coloring/EF, algebraic PC/NS, sparse IS/VC, and complexity barriers.
  bridges : GJS76CrossDomainBridgePackage

/-- **Grand Simplified NP-Complete Graph Problems Atlas
(`simplified_np_graph_problems_gjs76_grand_atlas`):**
Master Lean 4 mechanization of Garey, Johnson, & Stockmeyer (1976) unified with all six
graph-coloring, proof-complexity, time-space tableau, and complexity-barrier atlases. -/
noncomputable def simplified_np_graph_problems_gjs76_grand_atlas :
    SimplifiedNPGraphProblemsGJS76AtlasPackage where
  gjs76 := gjs76_complete_reduction_package
  bridges := gjs76_cross_domain_bridge_package

/-- Parametric four-barrier capstone specialization packaged with GJS (1976) under explicit
`[Entailment.Consistent Peano]`. -/
theorem gjs76_with_grand_barriers [Entailment.Consistent Peano] :
    (∀ {n : Nat} (G : GJSGraph n), DegAtMost3 G → NoK4 G → IsKColorable G 3) ∧
    (∀ {n : Nat} (φ : GJS3SAT n),
      PlanarEmbedding (threeSATToPlanarDeg4_3Color φ) ∧
      DegAtMost4 (threeSATToPlanarDeg4_3Color φ) ∧
      (IsSat3SAT φ ↔ IsKColorable (threeSATToPlanarDeg4_3Color φ) 3)) ∧
    ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
    SATInDTIMESpace barrierModel 2 0 := by
  have hgb := four_barrier_and_escape_route_synthesis
  exact
    ⟨fun G hΔ hK4 => PNP.GJS76SimplifiedNPCompleteTheorem.deg3_noK4_threeColorable G hΔ hK4,
     fun φ =>
       ⟨threeSATToPlanarDeg4_3Color_planar φ,
        threeSATToPlanarDeg4_3Color_maxDeg φ,
        threeSATToPlanarDeg4_3Color_iff φ⟩,
     hgb.1.1.2.1,
     hgb.2.2.1.2.2⟩

end PNP.SimplifiedNPGraphProblemsGJS76Atlas
