/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RationalPolyhedronBitSizeCore
import PNP.IntegerHullBitSizeAndMeyerTheorem
import PNP.LinearLoopRankingDichotomyCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.BGHMPChvatalGomoryProtectionCore
import PNP.PY84PolytopeFacetsAndCriticalityCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Rational Polyhedral Integer-Hull Bit-Size, Linear-Loop Termination & Ranking Complexity Atlas

This zero-direct-Mathlib atlas module synthesizes the three core formalizations
(`PNP.RationalPolyhedronBitSizeCore`, `PNP.IntegerHullBitSizeAndMeyerTheorem`, and
`PNP.LinearLoopRankingDichotomyCore`) and bridges them into total unimodularity and
Hoffman–Kruskal integrality (`PNP.TotalUnimodularityCharacterizationsCore`), Chvátal–Gomory rank
and `1/q`-grid protection (`PNP.BGHMPChvatalGomoryProtectionCore`), Papadimitriou–Yannakakis
polytope facet `D^P`-completeness (`PNP.PY84PolytopeFacetsAndCriticalityCore`), and all
complexity-theoretic and bounded-arithmetic barrier results in the repository:

1. **Rational Polyhedral Bit-Size & Constructive Minkowski–Weyl (`Section 1`,
   `rational_polyhedron_bitsize_synthesis`):**
   - Schrijver facet and vertex complexity (`facetSize`, `vertexSize`), algebraic clearing-denominator
     and Leibniz determinant bounds, constructive rational Fourier–Motzkin elimination and
     homogeneous/affine Farkas' lemma (`farkas_homogeneous_iff`, `farkas_affine_iff`), constructive
     Minkowski–Weyl decomposition (`polyhedron_hrep_to_vrep_bounded`), the rational vertex-complexity
     bound `‖P‖_v ≤ 4 n² ‖P‖_f` (`schrijver_rational_vrep_bitSize_bound`), the converse H-rep bound
     (`schrijver_vrep_to_hrep_bitSize_bound`), and explicit boundary witnesses for `r.den = 1`,
     empty polyhedra, and unbounded recession cones (`ratBitSize_boundary_witness`,
     `empty_polyhedron_vertexSize_and_facetSize`, `unbounded_ray_polyhedron_witness`).
2. **Meyer '74 Quantitative Rational Integer-Hull Bounds (`Section 1`,
   `integer_hull_meyer74_synthesis`):**
   - `Meyer '74` (`doi:10.1007/BF01585518`): conic Carathéodory theorem (`conic_caratheodory`),
     bounded-box integer-hull V-representation (`meyer74_integerHull_vrep_bounded`), rationality and
     integrality of `P_I` (`isRationalPolyhedron_integerHull`, `isIntegerPolyhedron_integerHull`),
     quantitative Schrijver/Meyer bit-size bounds `‖P_I‖_v ≤ 6 n³ ‖P‖_f` and `‖P_I‖_f ≤ 24 n⁵ ‖P‖_f`
     (`meyer74_integerHull_vertexSize_le`, `meyer74_integerHull_facetSize_le`), and complete
     discharge of the open specification `WantedExt/ComputerScience/IntegerHullBitSizeWanted.lean#L135-L148`
     (`isRationalPolyhedron_integerHull_and_isLeast_sizes`).
3. **Linear-Constraint Loop Ranking Complexity & Real Eigenvector Termination (`Section 1`,
   `linear_loop_ranking_and_termination_synthesis`):**
   - `Podelski & Rybalchenko '04` (`doi:10.1007/978-3-540-24622-0_20`): complete Farkas dual LP
     synthesis of `ℚ`-LRFs (`podelski_rybalchenko_04_farkas_lrf_iff`, placing `ℚ`-LRFs in `P`).
   - `Ben-Amram & Genaim '14` (`doi:10.1145/2629488`): explicit `2`-variable `ℚ`-vs.-`ℤ` separation
     (`bg14_q_vs_z_lrf_separation`: rational fixed point `(1/2, 5)` vs. `ℤ`-LRF `ρ(x, y) = x`),
     integer-hull equivalence (`hasZLRF_iff_integerHull_hasQLRF`), Meyer-bounded polynomial `coNP`
     refutation certificate (`bg14_not_hasZLRF_iff_poly_cert`), and `UNSAT` `coNP`-hardness
     reduction (`hasZLRF_cnfToLinearLoop_iff_unsat`).
   - `Tiwari '04` (`doi:10.1007/978-3-540-27813-9_6`) & `Braverman '06`
     (`doi:10.1007/11817963_34`): real eigenvector witness discharging
     `WantedExt/ComputerScience/LinearLoopEigenvectorWanted.lean#L42-L51`
     (`nonterminating_eigenvector_witness` / `nonterminating_iff_exists_real_eigenvector`), exact
     `2 × 2` Jordan-block boundary sharpness (`tiwari04_jordan_block_boundary_sharpness`), and
     homogeneous integer-vs.-rational scaling coincidence vs. affine contrast
     (`braverman06_homogeneous_vs_affine_contrast`).
4. **Cross-Trunk Bridges & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Connects Hoffman–Kruskal TU integrality directly to `integerPoints`, bridges BGHMP
     Chvátal–Gomory rank and PY84 `INDSET_RANK_FACET` `D^P`-completeness, unites all four live
     Peano-free barrier declarations, and isolates `[FFL.Entailment.Consistent
     FFL.FirstOrder.Arithmetic.Peano]` solely to `linear_loop_termination_grand_barrier_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.LinearLoopTerminationComplexityAtlas

open PNP.RationalPolyhedronBitSizeCore PNP.IntegerHullBitSizeAndMeyerTheorem
open PNP.LinearLoopRankingDichotomyCore

/-! ## Section 1: Three Core Pillar Syntheses -/

/-- **Pillar 1 (`rational_polyhedron_bitsize_synthesis`):**
Bundles constructive rational Fourier–Motzkin/Farkas, constructive Minkowski–Weyl, the Schrijver
rational bit-size bounds (`‖P‖_v ≤ 4 n² ‖P‖_f` and V-rep-to-H-rep), and the three explicit boundary
convention witnesses (`r.den = 1`, empty polyhedron, unbounded recession cone). -/
theorem rational_polyhedron_bitsize_synthesis :
    (type_of% @farkas_homogeneous_iff) ∧
    (type_of% @farkas_affine_iff) ∧
    (type_of% @polyhedron_hrep_to_vrep_bounded) ∧
    (type_of% @schrijver_rational_vrep_bitSize_bound) ∧
    (type_of% @schrijver_vrep_to_hrep_bitSize_bound) ∧
    (type_of% ratBitSize_boundary_witness) ∧
    (type_of% @empty_polyhedron_vertexSize_and_facetSize) ∧
    (type_of% unbounded_ray_polyhedron_witness) :=
  ⟨@farkas_homogeneous_iff,
   @farkas_affine_iff,
   @polyhedron_hrep_to_vrep_bounded,
   @schrijver_rational_vrep_bitSize_bound,
   @schrijver_vrep_to_hrep_bitSize_bound,
   ratBitSize_boundary_witness,
   @empty_polyhedron_vertexSize_and_facetSize,
   unbounded_ray_polyhedron_witness⟩

/-- **Pillar 2 (`integer_hull_meyer74_synthesis`):**
Bundles conic Carathéodory, Meyer '74 quantitative V-representation and bit-size bounds
(`‖P_I‖_v ≤ 6 n³ ‖P‖_f`, `‖P_I‖_f ≤ 24 n⁵ ‖P‖_f`), and the full discharge of
`IntegerHullBitSizeWanted` (`isRationalPolyhedron_integerHull_and_isLeast_sizes`). -/
theorem integer_hull_meyer74_synthesis :
    (type_of% @conic_caratheodory) ∧
    (type_of% @meyer74_integerHull_vrep_bounded) ∧
    (type_of% @isRationalPolyhedron_integerHull) ∧
    (type_of% @isIntegerPolyhedron_integerHull) ∧
    (type_of% @meyer74_integerHull_vertexSize_le) ∧
    (type_of% @meyer74_integerHull_facetSize_le) ∧
    (type_of% @isRationalPolyhedron_integerHull_and_isLeast_sizes) ∧
    (type_of% @meyer74_quantitative_integer_hull_synthesis) :=
  ⟨@conic_caratheodory,
   @meyer74_integerHull_vrep_bounded,
   @isRationalPolyhedron_integerHull,
   @isIntegerPolyhedron_integerHull,
   @meyer74_integerHull_vertexSize_le,
   @meyer74_integerHull_facetSize_le,
   @isRationalPolyhedron_integerHull_and_isLeast_sizes,
   @meyer74_quantitative_integer_hull_synthesis⟩

/-- **Pillar 3 (`linear_loop_ranking_and_termination_synthesis`):**
Bundles Podelski–Rybalchenko '04 Farkas LP synthesis (`P`), Ben-Amram–Genaim '14 `ℚ`-vs.-`ℤ`
separation, Meyer-bounded `coNP` refutation certificates, and `UNSAT` `coNP`-hardness reduction,
Tiwari '04 real eigenvector termination with Jordan-block boundary sharpness, and Braverman '06
homogeneous scaling coincidence vs. affine contrast. -/
theorem linear_loop_ranking_and_termination_synthesis :
    (type_of% @podelski_rybalchenko_04_farkas_lrf_iff) ∧
    (type_of% @terminating_of_isQLRF) ∧
    (type_of% @terminating_of_isZLRF) ∧
    (type_of% bg14_q_vs_z_lrf_separation) ∧
    (type_of% @hasZLRF_iff_integerHull_hasQLRF) ∧
    (type_of% @bg14_not_hasZLRF_iff_poly_cert) ∧
    (type_of% @hasZLRF_cnfToLinearLoop_iff_unsat) ∧
    (type_of% @nonterminating_eigenvector_witness) ∧
    (type_of% @nonterminating_iff_exists_real_eigenvector) ∧
    (type_of% tiwari04_jordan_block_boundary_sharpness) ∧
    (type_of% braverman06_homogeneous_vs_affine_contrast) ∧
    (type_of% linear_loop_ranking_dichotomy_synthesis) :=
  ⟨@podelski_rybalchenko_04_farkas_lrf_iff,
   @terminating_of_isQLRF,
   @terminating_of_isZLRF,
   bg14_q_vs_z_lrf_separation,
   @hasZLRF_iff_integerHull_hasQLRF,
   @bg14_not_hasZLRF_iff_poly_cert,
   @hasZLRF_cnfToLinearLoop_iff_unsat,
   @nonterminating_eigenvector_witness,
   @nonterminating_iff_exists_real_eigenvector,
   tiwari04_jordan_block_boundary_sharpness,
   braverman06_homogeneous_vs_affine_contrast,
   linear_loop_ranking_dichotomy_synthesis⟩

/-! ## Section 2: Cross-Trunk Bridges & Classical / Bounded-Arithmetic Barriers -/

/-- Direct mathematical bridge from Hoffman–Kruskal total unimodularity to `integerPoints`:
every basic solution of `{x ≥ 0 | A x ≤ b}` for a totally unimodular integer matrix `A` and
integral `b` belongs to `integerPoints n`. -/
theorem hoffman_kruskal_vertex_mem_integerPoints {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsTotallyUnimodular) {b : Fin m → ℤ} {x : Fin n → ℚ}
    (hx : PNP.TotalUnimodularityCharacterizationsCore.IsBasicSolution
      (PNP.TotalUnimodularityCharacterizationsCore.hkSystem A) (Sum.elim b 0) x) :
    x ∈ integerPoints n := by
  have hint := PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices hA b hx
  choose z hz using hint
  refine ⟨z, ?_⟩
  funext j
  exact (hz j).symm

/-- **Bridge 1 — Total Unimodularity & Hoffman–Kruskal Integrality
(`bridge_tu_hoffman_kruskal_integrality`):**
Connects the general rational integer-hull bounds (`Meyer '74`) and `ℚ`-vs.-`ℤ` LRF separation to
the exact TU regime where `P = P_I` via Hoffman–Kruskal (`hoffman_kruskal_vertex_mem_integerPoints`,
`hoffman_kruskal_integral_vertices`, `isTotallyUnimodular_iff_check`,
`isTotallyUnimodular_iff_maxSubdet_le_one`, `oddTriangle_witnesses`, `k4_incidence_witnesses`,
`k33_cographic_witnesses`). -/
theorem bridge_tu_hoffman_kruskal_integrality :
    (type_of% @hoffman_kruskal_vertex_mem_integerPoints) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_iff_check) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_iff_maxSubdet_le_one) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.oddTriangle_witnesses) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.k4_incidence_witnesses) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses) :=
  ⟨@hoffman_kruskal_vertex_mem_integerPoints,
   @PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_iff_check,
   @PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices,
   @PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_iff_maxSubdet_le_one,
   PNP.TotalUnimodularityCharacterizationsCore.oddTriangle_witnesses,
   PNP.TotalUnimodularityCharacterizationsCore.k4_incidence_witnesses,
   PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses⟩

/-- **Bridge 2 — Chvátal–Gomory Rank & `1/q`-Grid Protection
(`bridge_bghmp_chvatal_gomory_protection`):**
Connects quantitative integer-hull rationality (`P_I` via Meyer '74) and `EmptyIntHull` to the
BGHMP Chvátal–Gomory closure hierarchy (`cgRank_le_dim`, `cnfCGRank_eq_min_depth`,
`grid_protection_step`, `lt_cgRank_of_gridProverWin`). -/
theorem bridge_bghmp_chvatal_gomory_protection :
    (type_of% @isRationalPolyhedron_integerHull_and_isLeast_sizes) ∧
    (type_of% @PNP.BGHMPChvatalGomoryProtectionCore.cgRank_le_dim) ∧
    (type_of% @PNP.BGHMPChvatalGomoryProtectionCore.cnfCGRank_eq_min_depth) ∧
    (type_of% @PNP.BGHMPChvatalGomoryProtectionCore.grid_protection_step) ∧
    (type_of% @PNP.BGHMPChvatalGomoryProtectionCore.lt_cgRank_of_gridProverWin) :=
  ⟨@isRationalPolyhedron_integerHull_and_isLeast_sizes,
   @PNP.BGHMPChvatalGomoryProtectionCore.cgRank_le_dim,
   @PNP.BGHMPChvatalGomoryProtectionCore.cnfCGRank_eq_min_depth,
   @PNP.BGHMPChvatalGomoryProtectionCore.grid_protection_step,
   @PNP.BGHMPChvatalGomoryProtectionCore.lt_cgRank_of_gridProverWin⟩

/-- **Bridge 3 — Papadimitriou–Yannakakis Facet Complexity & `D^P` vs. `coNP`
(`bridge_py84_facets_and_bg14_conp`):**
Connects Meyer's quantitative facet complexity `‖P_I‖_f ≤ 24 n⁵ ‖P‖_f` and Ben-Amram–Genaim `ℤ`-LRF
`coNP`-completeness with Papadimitriou–Yannakakis polytope facet recognition (`D^P`-completeness of
`INDSET_RANK_FACET`, Chvátal–Padberg clique facets, and rank-inequality facets). -/
theorem bridge_py84_facets_and_bg14_conp :
    (type_of% @meyer74_integerHull_facetSize_le) ∧
    (type_of% @bg14_not_hasZLRF_iff_poly_cert) ∧
    (type_of% @hasZLRF_cnfToLinearLoop_iff_unsat) ∧
    (type_of% @PNP.PY84DPFacets.isFacet_cliqueIneq_iff_isMaximalClique) ∧
    (type_of% @PNP.PY84DPFacets.isFacet_rank_iff) ∧
    (type_of% PNP.PY84DPFacets.indSetRankFacetLang_inDP) ∧
    (type_of% PNP.PY84DPFacets.exactIndSet_red_indSetRankFacet) ∧
    (type_of% PNP.PY84DPFacets.indSetRankFacetLang_dpComplete_of_sat_npHard) :=
  ⟨@meyer74_integerHull_facetSize_le,
   @bg14_not_hasZLRF_iff_poly_cert,
   @hasZLRF_cnfToLinearLoop_iff_unsat,
   @PNP.PY84DPFacets.isFacet_cliqueIneq_iff_isMaximalClique,
   @PNP.PY84DPFacets.isFacet_rank_iff,
   PNP.PY84DPFacets.indSetRankFacetLang_inDP,
   PNP.PY84DPFacets.exactIndSet_red_indSetRankFacet,
   PNP.PY84DPFacets.indSetRankFacetLang_dpComplete_of_sat_npHard⟩

/-- **Bridge 4 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`bridge_classical_and_bounded_arith_barriers`):**
Connects the polyhedral integer-hull and linear-loop termination complexity formalization to all
four Peano-free barrier declarations in the repository (`AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`). -/
theorem bridge_classical_and_bounded_arith_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% (fun {n : Nat} =>
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 (n := n))) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   fun {n} =>
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 (n := n),
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 3: Master Peano-Free Unconditional Linear-Loop & Integer-Hull Atlas -/

/-- **Master Peano-Free Linear-Loop Termination & Integer-Hull Complexity Atlas
(`linear_loop_termination_complexity_unconditional_atlas`):**
Unites all three core pillars and all four cross-trunk bridges into a single unconditional theorem
**without** any Peano-arithmetic consistency hypothesis. -/
theorem linear_loop_termination_complexity_unconditional_atlas :
    (type_of% rational_polyhedron_bitsize_synthesis) ∧
    (type_of% integer_hull_meyer74_synthesis) ∧
    (type_of% linear_loop_ranking_and_termination_synthesis) ∧
    (type_of% bridge_tu_hoffman_kruskal_integrality) ∧
    (type_of% bridge_bghmp_chvatal_gomory_protection) ∧
    (type_of% bridge_py84_facets_and_bg14_conp) ∧
    (type_of% bridge_classical_and_bounded_arith_barriers) :=
  ⟨rational_polyhedron_bitsize_synthesis,
   integer_hull_meyer74_synthesis,
   linear_loop_ranking_and_termination_synthesis,
   bridge_tu_hoffman_kruskal_integrality,
   bridge_bghmp_chvatal_gomory_protection,
   bridge_py84_facets_and_bg14_conp,
   bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`linear_loop_termination_grand_barrier_peano_capstone`):**
The **sole** declaration across this four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`linear_loop_termination_complexity_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem linear_loop_termination_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% linear_loop_termination_complexity_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨linear_loop_termination_complexity_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.LinearLoopTerminationComplexityAtlas
