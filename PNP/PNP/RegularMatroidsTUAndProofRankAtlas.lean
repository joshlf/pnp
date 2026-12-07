/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.SeymourR10AndRegularMatroidDecompCore
import PNP.BoundedSubdeterminantAndCGRankFrontierCore
import PNP.BrandenHuhLorentzianCore
import PNP.AHKChowRingAndBrandenIngletonCore
import PNP.ChvatalGomoryRankCore
import PNP.ChvatalGomoryRankBounds
import PNP.CuttingPlanesRankGapsBGHMPAtlas
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.MatchingEFAndUnboundedSPAtlas
import PNP.BranchAndCutProofComplexityAtlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Regular Matroids, Total Unimodularity, and Proof Rank

This atlas connects the three modules on totally unimodular matrices and regular matroids to
the Lorentzian-polynomial, Ingleton, Chvátal–Gomory, extended-formulation, and Branch-and-Cut
developments elsewhere in this library.

1. **`PNP.TotalUnimodularityCharacterizationsCore`.** An exact, kernel-evaluable checker for
   total unimodularity and for subdeterminant bounds; closure properties; total unimodularity of
   network-like, directed incidence, and bipartite incidence matrices; the necessity of Camion's
   odd-row and Gomory's `±2` criteria; Hoffman–Kruskal integrality; and the odd-triangle,
   `K₄`, and `M*(K₃,₃)` witnesses.
2. **`PNP.SeymourR10AndRegularMatroidDecompCore`.** Seymour's `R₁₀` (totally unimodular,
   determinant `1`, `162` bases, girth `4`, self-dual, not the cycle matroid of any six-vertex
   graph by Mantel's bound), its two-pivot `{0, 1}` representation, total unimodularity of
   `1`-sums, `2`- and `3`-sum instances with the `3`-sum sign guard, and Tutte's excluded
   minors (`U₂,₄` is not binary, and none of the `512` signings of the Fano matrix is totally
   unimodular).
3. **`PNP.BoundedSubdeterminantAndCGRankFrontierCore`.** Denominator bounds for vertices of
   bounded-subdeterminant systems, the nearly totally unimodular bound `max 1 ‖w‖₁`, the
   Chvátal–Gomory rank of the odd triangle, the contrast between `CG` rank `1` and LP extension
   complexity for perfect matchings, and the non-representability of the Vámos matroid.

The bridges are `bridge_regular_binary_lorentzian_vamos` (to `BrandenHuhLorentzianCore` and
`AHKChowRingAndBrandenIngletonCore`), `bridge_cg_rank_zero_versus_one` (to
`ChvatalGomoryRankBounds`, `CuttingPlanesRankGapsBGHMPAtlas`, and
`BranchAndCutProofComplexityAtlas`), and `bridge_cg_one_versus_lp_extension` (to
`RothvossMatchingPolytopeEFLBCore` and `MatchingEFAndUnboundedSPAtlas`). The unconditional
package is `regular_matroids_tu_atlas`. Only `bridge_peano_barrier` and the capstone
`regular_matroids_tu_and_proof_rank_capstone` assume the consistency of Peano arithmetic, which
they use solely through `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Scope

See the scope sections of the three modules. In particular, Seymour's decomposition theorem, the
general closure of total unimodularity under `2`- and `3`-sums (the `1`-sum case is proved), the
converse of Hoffman–Kruskal, and the Ghouila-Houri and Camion characterizations in full
generality are not formalized here.
Whether integer programs with all subdeterminants bounded by a fixed `Δ ≥ 3` are solvable in
polynomial time remains open, and nothing here gives lower bounds for any Frege-type proof
system.
-/

namespace PNP.RegularMatroidsTUAndProofRankAtlas

open Matrix
open PNP.TotalUnimodularityCharacterizationsCore
open PNP.SeymourR10AndRegularMatroidDecompCore
open PNP.BoundedSubdeterminantAndCGRankFrontierCore
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds

/-! ## Bridge 1: Regular, Binary, Lorentzian, and Non-Representable Matroids -/

/-- **Regular matroids versus the Lorentzian and Ingleton trunks.**
1. `R₁₀` is regular (its representation `[I₅ | A_{R₁₀}]` is totally unimodular), self-dual, of
   girth `4`, with `162` bases, and is not the cycle matroid of any six-vertex graph.
2. The Fano matroid `F₇` of `BrandenHuhLorentzianCore` is binary (realized by `[I₃ | F]` over
   `GF(2)`), Lorentzian but not real stable, and none of the `512` signings of `F` is totally
   unimodular.
3. The Vámos matroid `V₈` of `AHKChowRingAndBrandenIngletonCore` (`65` bases) has no rational
   representation at all. -/
theorem bridge_regular_binary_lorentzian_vamos :
    (r10Rep.IsTotallyUnimodular ∧
      ((List.finRange 10).sublistsLen 5).countP (fun cs => decide (IsColBasis r10Rep cs)) = 162 ∧
      (∀ S : Finset (Fin 10), S.card ≤ 3 → ¬ ColsDependent r10Rep S) ∧
      (∀ cs ∈ (List.finRange 10).sublistsLen 5,
        IsColBasis r10Rep cs ↔ IsColBasis r10Rep (dualShift cs)) ∧
      (∀ (arcs : Fin 10 → Fin 6 × Fin 6) (π : Equiv.Perm (Fin 10)), ¬ ∀ S : Finset (Fin 10),
        ColsDependent (incidenceMatrix arcs) S ↔ ColsDependent r10Rep (S.map π.toEmbedding))) ∧
    ((∀ T ∈ (List.finRange 7).sublistsLen 3,
        (T.toFinset ∈ PNP.BrandenHuhLorentzianCore.fanoMatroid.bases ↔
          (listDet fanoFullRep (List.finRange 3) (T.map fanoRelabel)).natAbs % 2 = 1)) ∧
      (PNP.BrandenHuhLorentzianCore.IsLorentzianSquarefree PNP.BrandenHuhLorentzianCore.fanoBases ∧
        ¬ PNP.BrandenHuhLorentzianCore.IsRealStableOnRatUHP
          PNP.BrandenHuhLorentzianCore.fanoBasesList) ∧
      (∀ s : Fin 9 → Bool, ¬ (fanoSigning s).IsTotallyUnimodular)) ∧
    (PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid.bases.card = 65 ∧
      ∀ (r : ℕ) (w : Fin 8 → (Fin r → ℚ)),
        ¬ (∀ S : Finset (Fin 8),
          Module.finrank ℚ ↥(Submodule.span ℚ (w '' (S : Set (Fin 8)))) =
            PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid.rankOf S)) :=
  ⟨⟨r10Rep_isTotallyUnimodular, r10_basis_count.1, r10_girth_four.1,
      fun cs hcs => (r10_self_dual cs hcs).2, r10_not_graphic_on_six_vertices⟩,
    ⟨fanoFullRep_realizes_fanoMatroid,
      PNP.BrandenHuhLorentzianCore.isRealStable_strictly_contained_in_isLorentzian.2,
      fun s => (fano_no_tu_signing s).1⟩,
    ⟨PNP.AHKChowRingAndBrandenIngletonCore.vamosBases_card, vamos_no_rational_representation⟩⟩

/-! ## Bridge 2: Chvátal–Gomory Rank `0` versus Rank `≥ 1` -/

/-- **Rank `0` for totally unimodular systems, rank `≥ 1` beyond them.**
1. Hoffman–Kruskal: if `A` is totally unimodular, every vertex of `{x ≥ 0 | A x ≤ b}` is integral.
2. Bimodular systems (all subdeterminants in `{0, ±1, ±2}`) have half-integral vertices.
3. The odd triangle, which sits inside the Fano matrix `F` (minor `-2`), has the half-integral
   vertex `(1/2, 1/2, 1/2)`, cut off by a rank-`1` Chvátal–Gomory cut.
4. Chvátal–Gomory rank grows without bound on other families: the full-cube CNF on `n ≥ 2`
   variables has rank exactly `n - 1` (`ChvatalGomoryRankBounds`), and the rank and
   integrality-gap package of `CuttingPlanesRankGapsBGHMPAtlas` and the Branch-and-Cut atlas
   hold. -/
theorem bridge_cg_rank_zero_versus_one :
    (∀ {m n : Type*} [Fintype n] [DecidableEq n] {A : Matrix m n ℤ}, A.IsTotallyUnimodular →
      ∀ (b : m → ℤ) {x : n → ℚ}, IsBasicSolution (hkSystem A) (Sum.elim b 0) x →
        ∀ j, ∃ z : ℤ, x j = z) ∧
    (∀ {m n : Type*} [Fintype n] [DecidableEq n] {A : Matrix m n ℤ}, HasSubdetBound A 2 →
      ∀ (b : m → ℤ) {x : n → ℚ}, IsBasicSolution (hkSystem A) (Sum.elim b 0) x →
        ∀ j, ∃ z : ℤ, 2 * x j = z) ∧
    (listDet fanoBinaryRep [0, 1, 2] [0, 1, 2] = -2 ∧
      CGPolytope 0 trianglePolySystem halfPoint ∧ ¬ CGPolytope 1 trianglePolySystem halfPoint) ∧
    (∀ n : ℕ, 2 ≤ n → HasCGRefutation (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
      CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n))) ∧
    PNP.CuttingPlanesRankGapsBGHMPAtlas.BGHMPRankAndGapsAtlasPackage ∧
    PNP.BranchAndCutProofComplexityAtlas.BranchAndCutProofComplexityAtlasPackage :=
  ⟨fun hA b _ hx => hoffman_kruskal_integral_vertices hA b hx,
    fun hA b _ hx => half_integral_vertices_of_bimodular hA b hx,
    ⟨subdet_hierarchy_values.2.2.2.2.2, triangle_cg_rank_ge_one.2.1,
      triangle_cg_rank_ge_one.2.2.1⟩,
    fun _ hn => ⟨(allCubeCNF_cgRank_exact hn).1, (allCubeCNF_cgRank_exact hn).2.1⟩,
    PNP.CuttingPlanesRankGapsBGHMPAtlas.bghmp_rank_and_gaps_atlas,
    PNP.BranchAndCutProofComplexityAtlas.branch_and_cut_proof_complexity_atlas⟩

/-! ## Bridge 3: Rank `1` Does Not Give Polynomial LP Extended Formulations -/

/-- **`CG = 1` does not imply polynomial LP extension complexity.** Perfect matchings have a
linear-time verifiable canonical witness and Chvátal–Gomory rank `1` (every blossom inequality is
a rank-`1` cut; strict on `K₆`), while every nonnegative factorization of the `K₆` slack fooling
matrix has rank at least `10`, and Rothvoß's bound gives exponential LP extension complexity under
his rectangle inequality. -/
theorem bridge_cg_one_versus_lp_extension :
    (∀ n : ℕ, PNP.RothvossMatchingPolytopeEFLBCore.verifyMatchingCert n
      (PNP.RothvossMatchingPolytopeEFLBCore.canonicalMatching n).partner = true) ∧
    (∀ (n : ℕ) (U : Finset (Fin (2 * n))), Odd U.card →
      CGClosure 1 (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem n)
        (PNP.RothvossMatchingPolytopeEFLBCore.blossomCutIneq n U)) ∧
    (¬ CGPolytope 1 (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
      PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf) ∧
    (∀ k, PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
      PNP.RothvossMatchingPolytopeEFLBCore.k6Slack10 k → 10 ≤ k) := by
  obtain ⟨hcert, hcl, hk6, hfool, _⟩ :=
    PNP.MatchingEFAndUnboundedSPAtlas.sharpness_matching_p_cg1_vs_lp_ef_and_psd_open
  exact ⟨hcert, hcl, hk6.2.2, fun _ F => hfool F⟩

/-! ## Unconditional Synthesis -/

/-- The packaged statement of this atlas (no consistency hypothesis). -/
structure RegularMatroidsTUAtlasPackage : Prop where
  -- The exact checker decides total unimodularity on every integer matrix over `Fin`.
  checkerExact : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    A.IsTotallyUnimodular ↔ subdetBoundCheck A 1 = true
  -- Network-like matrices, in particular directed incidence matrices, are totally unimodular.
  networkTU : ∀ {V E : Type} [DecidableEq V] (arc : E → V × V),
    (incidenceMatrix arc).IsTotallyUnimodular
  -- Bipartite incidence matrices are totally unimodular.
  bipartiteTU : ∀ {L R E : Type} [DecidableEq L] [DecidableEq R] (ends : E → L × R),
    (bipartiteIncidence ends).IsTotallyUnimodular
  -- Hoffman–Kruskal integrality.
  hoffmanKruskal : ∀ {m n : Type} [Fintype n] [DecidableEq n] {A : Matrix m n ℤ},
    A.IsTotallyUnimodular → ∀ (b : m → ℤ) {x : n → ℚ},
      IsBasicSolution (hkSystem A) (Sum.elim b 0) x → ∀ j, ∃ z : ℤ, x j = z
  -- The odd triangle: determinant `2`, fails all characterizations, fractional vertex.
  oddTriangle : oddTriangle.det = 2 ∧ ¬ oddTriangle.IsTotallyUnimodular ∧
    ¬ HasEquitableBicolorings oddTriangle ∧ ¬ HasCamionProperty oddTriangle
  -- `R₁₀`: totally unimodular with determinant `1`.
  r10 : r10Matrix.IsTotallyUnimodular ∧ r10Matrix.det = 1 ∧ r10Rep.IsTotallyUnimodular
  -- No signing of the Fano binary matrix is totally unimodular.
  fano : ∀ s : Fin 9 → Bool, ¬ (fanoSigning s).IsTotallyUnimodular
  -- The `1`-sum of totally unimodular matrices is totally unimodular.
  oneSumTU : ∀ {m n m' n' : Type} {A : Matrix m n ℤ} {B : Matrix m' n' ℤ},
    A.IsTotallyUnimodular → B.IsTotallyUnimodular → (oneSum A B).IsTotallyUnimodular
  -- The `3`-sum sign guard.
  threeSumGuard : ¬ (finReindex (threeSum sumA (-sumVa) sumVc sumB sumVb sumVd)).IsTotallyUnimodular
  -- Nearly totally unimodular matrices have subdeterminants bounded by `max 1 ‖w‖₁`.
  nearlyTU : ∀ {m n : Type} [Fintype n] {T : Matrix m n ℤ} (w : n → ℤ), T.IsTotallyUnimodular →
    HasSubdetBound (appendRow T w) (max 1 (∑ j, (w j).natAbs))
  -- Rank `1` versus extension complexity.
  cgOneVersusEF : ∀ k, PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
    PNP.RothvossMatchingPolytopeEFLBCore.k6Slack10 k → 10 ≤ k

/-- **Unconditional atlas.** All fields of `RegularMatroidsTUAtlasPackage` hold. -/
theorem regular_matroids_tu_atlas : RegularMatroidsTUAtlasPackage where
  checkerExact := isTotallyUnimodular_iff_check
  networkTU := fun arc => (incidenceMatrix_isTotallyUnimodular arc).1
  bipartiteTU := bipartiteIncidence_isTotallyUnimodular
  hoffmanKruskal := fun hA b _ hx => hoffman_kruskal_integral_vertices hA b hx
  oddTriangle := ⟨oddTriangle_witnesses.1, oddTriangle_witnesses.2.1, oddTriangle_witnesses.2.2.1,
    oddTriangle_witnesses.2.2.2.1⟩
  r10 := ⟨r10Matrix_isTotallyUnimodular, r10Matrix_det, r10Rep_isTotallyUnimodular⟩
  fano := fun s => (fano_no_tu_signing s).1
  oneSumTU := fun hA hB => oneSum_isTotallyUnimodular hA hB
  threeSumGuard := threeSum_sign_guard.2.1
  nearlyTU := fun w hT => appendRow_hasSubdetBound w hT
  cgOneVersusEF := bridge_cg_one_versus_lp_extension.2.2.2

/-! ## Peano Bridge and Capstone -/

/-- **Peano bridge.** Under the consistency of Peano arithmetic, the four-barrier synthesis of
`GrandBarrierSynthesis` yields a concrete `Π₁` sentence about the counterexample oracle that
Peano arithmetic does not prove. -/
theorem bridge_peano_barrier [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar :=
  PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2

/-- **Capstone.** The unconditional atlas together with the Peano bridge. The consistency
hypothesis is used only by the Peano bridge. -/
theorem regular_matroids_tu_and_proof_rank_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    RegularMatroidsTUAtlasPackage ∧
      FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar :=
  ⟨regular_matroids_tu_atlas, bridge_peano_barrier⟩

end PNP.RegularMatroidsTUAndProofRankAtlas
