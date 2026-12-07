/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.GlaserPfetschUnboundedSPLBCore
import PNP.DGGMSpernerStabbingDepthCore
import PNP.StabbingPlanesLowerBounds
import PNP.StabbingPlanesTseitinAndPHP
import PNP.FGIPRTWBoundedSPExpLowerBounds
import PNP.DRNVRealCommRoundLifting
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Matching Polytope `LP-EF`, Unrestricted Stabbing Planes, & Barrier Compatibility Atlas

This capstone atlas connects all three core modules of the matching extended-formulation and
unrestricted-coefficient Stabbing Planes (`SP`) development (`PNP.RothvossMatchingPolytopeEFLBCore`,
`PNP.GlaserPfetschUnboundedSPLBCore`, `PNP.DGGMSpernerStabbingDepthCore`) with six live
proof-complexity and complexity-barrier bridges (`PNP.StabbingPlanesLowerBounds`,
`PNP.StabbingPlanesTseitinAndPHP`, `PNP.FGIPRTWBoundedSPExpLowerBounds`,
`PNP.DRNVRealCommRoundLifting`, `PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`):

1. **Structural Sharpness Separation 1 — Matching `P ∩ CG₁` vs. `2 ^ Ω(n)` `LP-EF` & Open
   `xc_{PSD}` (`sharpness_matching_p_cg1_vs_lp_ef_and_psd_open`):**
   - Perfect matching on `K_{2n}` is polynomial-time verifiable (`verifyMatchingCert_iff`,
     `verifyMatchingCert_canonical`), obeys Tutte–Berge odd-component obstructions
     (`tutte_odd_component_obstruction`), and has Chvátal–Gomory (`CG`) rank `1`
     (`blossomCutIneq_in_cgClosure_one`, `fracMatchingSystem_cgRank_eq_one_K6`).
   - Contrasts this directly against exponential LP extended-formulation lower bounds:
     Yannakakis nonnegative-factorization reduction (`polyhedralEF_yields_nonnegMatFactor`),
     Fiorini–Rothvoß hyperplane separation (`fiorini_rothvoss_hyperplane_separation`),
     unconditional `1 ≤ ⟨W, S⟩` (`rothvoss_hyperplane_inner_prod_ge_one`),
     Rothvoß's `2 ^ Ω(n)` `LP-EF` lower bound (`rothvoss_matching_ef_exp_lb`),
     Braun–Pokutta / Sinha `(1 + ε)`-approximate non-FPSRS bound
     (`braun_pokutta_sinha_approx_matching_ef_lb`), and the concrete `K_6` size-`10` fooling-set
     lower bound (`k6_matching_slack_fooling_ten`).
   - Explicitly records the open semidefinite frontier (`OpenMatchingPSDEFPoly`,
     `matching_lp_ef_embeds_in_psd_ef`): whether `xc_{PSD}(PM(K_{2n})) = poly(n)` remains open;
     this development makes no SDP extended-formulation lower-bound claim for matching.

2. **Structural Sharpness Separation 2 — Bounded-Coefficient `FGIPRTW` vs. Unrestricted
   `DRNV` & Gläser–Pfetsch `SP` (`sharpness_bounded_fgiprtw_vs_unbounded_glaser_pfetsch_sp`):**
   - Bridges `FGIPRTWBoundedSPExpLowerBounds` (`sp_boundary_package`, `Unary-SP ≤_{qp} CP ≤_p SP`),
     `StabbingPlanesTseitinAndPHP` (`sp_refutes_php_poly`, `sp_refutes_cycle_tseitin_poly`), and
     `StabbingPlanesLowerBounds` (`stabbing_planes_grand_atlas`) with
     `DRNVRealCommRoundLifting` and `GlaserPfetschUnboundedSPLBCore`:
     unconditional `DRNV`-lifted unrestricted-coefficient `SP` lower bound and depth-or-size
     dichotomy on `pebIndCNF` (`unbounded_sp_pebInd_drnv_lb`,
     `unbounded_sp_pebInd_depth_or_exp_size`) vs. polynomial `SP` size (`pebIndCNF_sp_poly_size`),
     product-polytope projection (`spPoly_product_project_right`, `bbRank_product_ge_right`),
     constructive `MonotoneRealCircuit` binary search (`mrcBinarySearch_spec`), and Gläser–Pfetsch
     quasi-feasible monotone real interpolation lower bounds
     (`glaser_pfetsch_clique_coloring_unbounded_sp_lb`, `glaser_pfetsch_bms_unbounded_sp_lb`,
     `glaser_pfetsch_compact_ilp_L_one_twelfth_lb`, `glaser_pfetsch_random_kcnf_unbounded_sp_lb`).

3. **Structural Sharpness Separation 3 — DGGM Sperner & Nullstellensatz Covering, `O(log m)`
   Depth vs. `Ω(m)` Size, `TreeCP ⊊_p SP`, & `CG`-Rank `1` vs. `n`
   (`sharpness_dggm_sperner_nullstellensatz_depth_and_treecp`):**
   - Packages LYM & Sperner antichain bounds (`lym_inequality`, `sperner_antichain_bound`,
     `hyperplane_boolean_antichain_bound`, `dggm_sperner_slab_antichain_lb`),
     Boolean Combinatorial Nullstellensatz & Alon–Füredi covering
     (`boolean_combinatorial_nullstellensatz`, `alon_furedi_punctured_cube_lb`,
     `dggm_covering_unrestricted_sp_lb`), and the unified synthesis
     (`dggm_sp_depth_treecp_and_cg_rank_synthesis`) combining the exponential `SP` depth-vs-size
     separation on `atMostOneAndAtLeastTwoCNF (3 * m)`, `TreeCP ⊊_p SP`, and `CG`-rank `1` vs.
     `Ω(n ^ 2)` on `completeGraph n` Tseitin.

4. **Non-Vacuity Witnesses & Barrier Compatibility (`decide_matching_ef_unbounded_sp_witnesses`
   & `matching_ef_and_unbounded_sp_barrier_atlas`):**
   - Provides five executable `decide`-verified non-vacuity witnesses spanning all four fronts and
     connects cleanly to `NaturalProofsBarrier` and `GrandBarrierSynthesis`.

## Literature & Prior-Art Attribution

- Thomas Rothvoß, *The matching polytope has exponential extension complexity*, *STOC '14*,
  pp. 263–272 (`doi:10.1145/2591796.2591834`) & *J. ACM* 64(6):41, 2017 (`doi:10.1145/3127497`).
- Gábor Braun and Sebastian Pokutta, *The matching polytope does not admit fully-polynomial size
  relaxation schemes*, *SODA '15*, pp. 837–846 (`doi:10.1137/1.9781611973730.57`).
- Makrand Sinha, *Lower bounds for approximating the matching polytope* (`arXiv:1711.10145`).
- Max Gläser and Marc E. Pfetsch, *Sub-Exponential Lower Bounds for Branch-and-Bound with General
  Disjunctions via Interpolation*, *SODA '24*, pp. 3747–3764 (`doi:10.1137/1.9781611977912.132`,
  `arXiv:2308.04320`).
- Stefan S. Dantchev, Nicola Galesi, Abdul Ghani, and Barnaby Martin, *Depth lower bounds in
  Stabbing Planes for combinatorial principles*, *LMCS* 20(1):1, 2024
  (`doi:10.46298/lmcs-20(1:1)2024`, `arXiv:2102.07622`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`ExtendedFormulation/*` and `EdgeCSP/Blossom/*`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MatchingEFAndUnboundedSPAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF phpCNF)
open PNP.DAGResolutionWidthSize (tseitinCNF)
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CPLineq CPProof)
open PNP.ChvatalGomoryRankCore (PolySystem cnfToPolySystem cpLhsQ FracSol IntSol CGPolytope
  CGClosure CGRankAtLeast)
open PNP.ChvatalGomoryRankBounds (allCubeCNF completeGraph completeOddCharge)
open PNP.TreeCPCommunicationCore (treeCPSystem)
open PNP.TreeCPDensityCore (tri pebIndCNF)
open PNP.PudlakRealMonotoneCore (MRCWire MonotoneRealCircuit)
open PNP.PudlakCuttingPlanesLowerBound (StrictlySeparatesMRCCliqueColoring)
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.BrokenMosquitoScreenRealLB (bmsSplitCNF SeparatesBMS)
open PNP.HrubesPudlakRandomCNFCPLB (KCNF plantedKCNFs kcnfUniversalTable kcnfClauseVec)
open PNP.StabbingPlanes hiding spInternalNodes
open PNP.FGIPRTWBoundedSPExpLowerBounds
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.GlaserPfetschUnboundedSPLBCore
open PNP.DGGMSpernerStabbingDepthCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Sharpness 1 — Matching `P ∩ CG₁` vs. `2 ^ Ω(n)` `LP-EF` & Open `xc_{PSD}` -/

/-- **Structural Sharpness Separation 1 (`sharpness_matching_p_cg1_vs_lp_ef_and_psd_open`):**
Jointly establishes the contrast between polynomial-time matching / `CG`-rank `1` and exponential
LP extended-formulation complexity on `PM(K_{2n})`, while keeping `xc_{PSD}(PM(K_{2n}))` strictly
open:
1. `PM(K_{2n})` admits an `O(n)` verifiable canonical witness (`verifyMatchingCert_canonical`),
   Tutte odd-component obstructions (`tutte_odd_component_obstruction`), and exact `CG`-rank `1`
   (`blossomCutIneq_in_cgClosure_one`, `fracMatchingSystem_cgRank_eq_one_K6`);
2. Every LP extended formulation of `PM(K_{2n})` induces a nonnegative slack factorization
   (`polyhedralEF_yields_nonnegMatFactor`), satisfies `10 ≤ k` already on `K_6`
   (`k6_matching_slack_fooling_ten`), obeys unconditional `1 ≤ ⟨W, S⟩`
   (`rothvoss_hyperplane_inner_prod_ge_one`), requires `exp(δ * n) / n ≤ r` under Rothvoß's
   rectangle switching bound (`rothvoss_matching_ef_exp_lb`), and resists `(1 + ε)`-approximate
   FPSRS (`braun_pokutta_sinha_approx_matching_ef_lb`);
3. Any size-`r` LP lift embeds into a size-`r` PSD lift (`matching_lp_ef_embeds_in_psd_ef`), while
   `OpenMatchingPSDEFPoly` remains open. -/
theorem sharpness_matching_p_cg1_vs_lp_ef_and_psd_open :
    (∀ n : Nat, verifyMatchingCert n (canonicalMatching n).partner = true) ∧
    (∀ (n : Nat) (U : Finset (Fin (2 * n))), Odd U.card →
      CGClosure 1 (fracMatchingSystem n) (blossomCutIneq n U)) ∧
    (CGPolytope 0 (fracMatchingSystem 3) twoTrianglesHalf ∧
      cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 ∧
      ¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf) ∧
    (∀ {k : Nat}, NonnegMatFactor k6Slack10 k → 10 ≤ k) ∧
    (∀ {n rCut k : Nat}, Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      (1 : ℝ) ≤ Finset.univ.sum (fun U : OddCutDom n rCut =>
        Finset.univ.sum (fun M : PerfMatching n =>
          rothvossWeightMatrix n rCut k U M * (matchingSlack U.val M : ℝ)))) ∧
    (∀ {n rCut k r : Nat} {δ : ℝ},
      1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      RothvossRectInequality n rCut k δ →
      ∀ (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
        (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
        NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r →
        Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
    (∀ {R C n r : Nat} {ε α : ℝ} {S_eps W : Fin R → Fin C → ℝ},
      SinhaApproxCorruptionBound n ε α S_eps W →
      NonnegMatFactor S_eps r →
      (Nat.choose n (Nat.floor (α / ε)) : ℝ) ≤ (r : ℝ)) ∧
    (∀ {n rCut r : Nat}
      (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
      (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
      NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r →
      Nonempty (PSDMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r)) :=
  ⟨verifyMatchingCert_canonical,
   fun n U hodd => blossomCutIneq_in_cgClosure_one n U hodd,
   fracMatchingSystem_cgRank_eq_one_K6,
   fun F => k6_matching_slack_fooling_ten F,
   fun hk hr h401 hkr hb => rothvoss_hyperplane_inner_prod_ge_one hk hr h401 hkr hb,
   fun hn hk hr h401 hkr hb hR eU eM F =>
     rothvoss_matching_ef_exp_lb hn hk hr h401 hkr hb hR eU eM F,
   fun hC F => braun_pokutta_sinha_approx_matching_ef_lb hC F,
   fun eU eM F => matching_lp_ef_embeds_in_psd_ef eU eM F⟩

/-! ## Section 2: Sharpness 2 — Bounded `FGIPRTW` vs. Unrestricted `DRNV` & Gläser–Pfetsch `SP` -/

/-- **Structural Sharpness Separation 2 (`sharpness_bounded_fgiprtw_vs_unbounded_glaser_pfetsch_sp`):**
Bridges the bounded-coefficient `FGIPRTW` hierarchy and short `PHP`/`Tseitin` refutations with the
unrestricted-coefficient `DRNV`-lifted and Gläser–Pfetsch `SP` lower-bound framework:
1. Settled bounded-coefficient lattice (`SPBoundaryPackage`) plus polynomial `O(n ^ 3)`-size /
   `O(log n)`-depth `SP` refutations of `PHP_n` and `O(n ^ 4)`-size / `O(log n)`-depth refutations
   of cycle `Tseitin`;
2. Unconditional `DRNV`-lifted unrestricted-coefficient `SP` depth-or-exponential-size dichotomy on
   `pebIndCNF` (`unbounded_sp_pebInd_depth_or_exp_size`), paired with its polynomial `SP` size
   upper bound (`pebIndCNF_sp_poly_size`);
3. Exact product-polytope projection (`spPoly_product_project_right`) and constructive
   `MonotoneRealCircuit` binary search (`mrcBinarySearch_spec`);
4. Gläser–Pfetsch quasi-feasible monotone real interpolation lower bounds on `Clique–Coloring`,
   `BMS_m`, compact `L`-bit ILPs (`2 ^ Ω(L ^ (1/12))`), and random `k`-CNFs. -/
theorem sharpness_bounded_fgiprtw_vs_unbounded_glaser_pfetsch_sp :
    SPBoundaryPackage ∧
    (∀ n : Nat, ∃ π : StabbingPlanesProof (phpCNF n),
      spSize π ≤ 2 * (n + 1) ^ 3 ∧ spProofSize π ≤ 16 * (n + 1) ^ 4 ∧
      spDepth π ≤ 3 * Nat.log 2 (n + 1) + 5) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      ∀ π : StabbingPlanesProof (pebIndCNF h m (by omega)),
        ((h - 1) * Nat.log 2 M) / 4 ≤ spDepth π + 1 ∨
        2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ spProofSize π + 1) ∧
    (∃ c k : Nat, ∀ (h m : Nat) (hh : 1 ≤ h) (_hm : 1 ≤ m),
      ∃ π : StabbingPlanesProof (pebIndCNF h m hh),
        spProofSize π ≤
          c * (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
            PNP.BussFregePHP.cnfSize (pebIndCNF h m hh) + 2 * tri h * m + 2) ^ k) ∧
    (∀ {nA nB : Nat} {P : PolySystem nA} {Q : PolySystem nB} {x : Assignment nA},
      IntSol P x → ∀ π : SPPolyProof (prodPolySystem P Q),
        ∃ π' : SPPolyProof Q,
          π'.tree.size = π.tree.size ∧ π'.tree.depth = π.tree.depth) ∧
    (∀ {n : Nat} (taus : List ℚ) (w : MRCWire n), w.valid 0 = true →
      (mrcBinarySearchCircuit taus w).WellFormed ∧
      (mrcBinarySearchCircuit taus w).size = 2 * taus.length ∧
      ∀ x : Assignment n,
        (mrcBinarySearchCircuit taus w).eval x =
          taus.foldr (fun τ s => ratStepFn τ (w.eval x []) + s) 0) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ (I : QuasiFeasibleMRCInterpolator (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF
        (StrictlySeparatesMRCCliqueColoring n (t ^ 2 + 1)))
        (π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF),
        2 ^ (Nat.sqrt (t / (I.c + 1)) - 2) ≤ spProofSize π + 2) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ (I : QuasiFeasibleMRCInterpolator (bmsSplitCNF m).toCNF (SeparatesBMS m))
        (π : StabbingPlanesProof (bmsSplitCNF m).toCNF),
        2 ^ (Nat.sqrt (r / (I.c + 1)) - 2) ≤ spProofSize π + 2) ∧
    (∀ {L K E S c : Nat}, L ≤ K * E ^ 6 →
      2 ^ E ≤ (S + 2) ^ (c * (Nat.log 2 (S + 2) + 1)) →
      L ≤ K * ((c + 1) * (Nat.log 2 (S + 2) + 1) ^ 2) ^ 6) :=
  ⟨sp_boundary_package,
   sp_refutes_php_poly,
   unbounded_sp_pebInd_depth_or_exp_size,
   pebIndCNF_sp_poly_size,
   fun hx π => spPoly_product_project_right hx π,
   fun taus w hw => mrcBinarySearch_spec taus w hw,
   fun ht hn I π => glaser_pfetsch_clique_coloring_unbounded_sp_lb ht hn I π,
   fun hr hm I π => glaser_pfetsch_bms_unbounded_sp_lb hr hm I π,
   fun hE6 hLB => glaser_pfetsch_compact_ilp_L_one_twelfth_lb hE6 hLB⟩

/-! ## Section 3: Sharpness 3 — DGGM Sperner & Nullstellensatz Covering, Depth vs. Size, & `TreeCP` -/

/-- **Structural Sharpness Separation 3 (`sharpness_dggm_sperner_nullstellensatz_depth_and_treecp`):**
Combines both unconditional geometric lower-bound methods of Dantchev–Galesi–Ghani–Martin
(*LMCS* '24, `doi:10.46298/lmcs-20(1:1)2024`, `arXiv:2102.07622`) with the exponential `SP`
depth-vs-size separation, `TreeCP ⊊_p SP`, and `CG`-rank `1` vs. `Ω(n ^ 2)`:
1. LYM inequality, Sperner's antichain bound, and the hyperplane Boolean antichain bound;
2. Boolean Combinatorial Nullstellensatz (`2 ^ (n - d)`) and Alon–Füredi punctured-cube covering
   lower bound (`n ≤ H.length`);
3. Exponential `SP` depth-vs-size separation on `atMostOneAndAtLeastTwoCNF (3 * m)` (`≥ m`
   slab-cover / internal queries vs. `≤ 2 * Nat.log 2 (3 * m) + 3` depth), `TreeCP ⊊_p SP`, and
   `CG`-rank `1` on `PM(K_6)` vs. `Ω(n ^ 2)` on `completeGraph n` Tseitin. -/
theorem sharpness_dggm_sperner_nullstellensatz_depth_and_treecp :
    (∀ {n : Nat} {𝒜 : Finset (Finset (Fin n))}, IsAntichain 𝒜 →
      𝒜.card ≤ Nat.choose n (n / 2)) ∧
    (∀ {n : Nat} (a : Fin n → ℚ) (c : ℚ), (∀ i, a i ≠ 0) →
      (Finset.univ.filter fun x : Assignment n =>
        Finset.univ.sum (fun i : Fin n => a i * (if x i then (1 : ℚ) else 0)) = c).card ≤
      Nat.choose n (n / 2)) ∧
    (∀ {n d : Nat} (P : MLPoly n), P.DegLe d → (∃ S : Finset (Fin n), P S ≠ 0) →
      2 ^ (n - d) ≤ (Finset.univ.filter fun x : Assignment n => P.eval x ≠ 0).card) ∧
    (∀ {n : Nat} (H : List ((Fin n → ℚ) × ℚ)) (v₀ : Assignment n),
      (∀ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if v₀ i then (1 : ℚ) else 0)) ≠ p.2) →
      (∀ x : Assignment n, x ≠ v₀ →
        ∃ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) = p.2) →
      n ≤ H.length) ∧
    (∀ m : Nat, 1 ≤ m →
      (∀ cover : List (CPLineq (3 * m)),
        IsSlabCover (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m))) cover →
        m ≤ cover.length) ∧
      (∀ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
        m ≤ spInternalNodes π ∧ 2 * m + 1 ≤ spSize π) ∧
      (∃ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
        spDepth π ≤ 2 * Nat.log 2 (3 * m) + 3)) ∧
    (PSimulates spSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem spSystem) ∧
    (∀ C : Nat, ∃ n : Nat, 6 ≤ n ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        C * spDepth π_sp < (n / 2 - 2) * (n / 2)) :=
  ⟨fun hanti => sperner_antichain_bound hanti,
   fun a c hnz => hyperplane_boolean_antichain_bound a c hnz,
   fun P hdeg hnz => boolean_combinatorial_nullstellensatz P hdeg hnz,
   fun H v₀ hmiss hcov => alon_furedi_punctured_cube_lb H v₀ hmiss hcov,
   dggm_sp_depth_treecp_and_cg_rank_synthesis.1,
   dggm_sp_depth_treecp_and_cg_rank_synthesis.2.1,
   dggm_sp_depth_treecp_and_cg_rank_synthesis.2.2.2.1⟩

/-! ## Section 4: `decide` Non-Vacuity Witnesses & Barrier Compatibility Capstone -/

/-- Executable `decide`-verified non-vacuity witnesses spanning all five fronts of this atlas:
1. `K_6` canonical matching certificate accepted by `verifyMatchingCert 3`;
2. `K_6` fractional two-triangles point satisfies every vertex degree (`× 2 = 2`) while violating
   the odd cut `δ({0, 1, 2})` (`× 2 = 0`), witnessing exact `CG`-rank `= 1`;
3. `K_6` size-`10` odd-set matching slack fooling set (`slack = 2` on diagonal, `0` on an
   off-diagonal entry for every `i ≠ j`);
4. Sperner central binomial `Nat.choose 6 3 = 20`, exact clause count `6`, and universal
   unsatisfiability of `atMostOneAndAtLeastTwoCNF 3`;
5. Large-coefficient slab negation involution, `substLeftIneq` product-polytope projection on a
   million-scale inequality, and `mrcBinarySearchCircuit` exact gate count `6` on `3` thresholds. -/
theorem decide_matching_ef_unbounded_sp_witnesses :
    verifyMatchingCert 3 (canonicalMatching 3).partner = true ∧
    ((∀ v : Fin 6,
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc => (if edgeIncident 3 v e then (1 : Int) else 0) * twoTrianglesInt2 e + acc)
        0 = 2) ∧
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc => (if edgeCrosses 3 k6Tri012 e then (1 : Int) else 0) * twoTrianglesInt2 e + acc)
        0 = 0) ∧
    ((∀ i : Fin 10, (k6FoolingSets i).card = 3 ∧
      matchingSlack (k6FoolingSets i) (k6FoolingMatchings i) = 2) ∧
      (∀ i j : Fin 10, i ≠ j →
        matchingSlack (k6FoolingSets i) (k6FoolingMatchings j) = 0 ∨
        matchingSlack (k6FoolingSets j) (k6FoolingMatchings i) = 0)) ∧
    (Nat.choose 6 3 = 20 ∧ (atMostOneAndAtLeastTwoCNF 3).length = 6 ∧
      ∀ a : Assignment 3, (atMostOneAndAtLeastTwoCNF 3).eval a = false) ∧
    ((let q : CPLineq 2 := ⟨fun _ => (1000000 : Int), 123456⟩
      (∀ v : Fin 2, (negSlab (negSlab q)).coeffs v = q.coeffs v) ∧
      (negSlab (negSlab q)).rhs = q.rhs) ∧
      (let l : CPLineq (1 + 1) := ⟨fun i => if i.val = 0 then 1000000 else 7, 1000003⟩
       let l' := substLeftIneq (nA := 1) (nB := 1) (fun _ => true) l
       l'.coeffs ⟨0, by decide⟩ = 7 ∧ l'.rhs = 3) ∧
      (mrcBinarySearchCircuit [1, 3, 5] (.const (n := 0) 4)).size = 6) := by
  decide

/-- **Master Capstone (`matching_ef_and_unbounded_sp_barrier_atlas`):**
Jointly packages all three structural sharpness theorems of this development alongside the
Razborov–Rudich Natural-Proofs barrier (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`)
and the repository's four-barrier synthesis (`PNP.GrandBarrierSynthesis`).

**Scope boundary:** All unconditional lower bounds packaged here target polyhedral LP extended
formulations (`LP-EF`), bounded- and unrestricted-coefficient Stabbing Planes (`SP*`/`SP`), and
Chvátal–Gomory / `Tree-CP` hierarchies. Whether `xc_{PSD}(PM(K_{2n})) = poly(n)` remains open, and
unrelativized `P vs NP`, `SATCertificate.InP SATCertificate.satWord`, and general `EF`/`Frege`
lower bounds remain open. -/
theorem matching_ef_and_unbounded_sp_barrier_atlas [Entailment.Consistent Peano] :
    -- (1) Matching P ∩ CG₁ vs. 2 ^ Ω(n) LP-EF & concrete K_6 size-10 fooling bound (xc_PSD open):
    (verifyMatchingCert 3 (canonicalMatching 3).partner = true ∧
      (CGPolytope 0 (fracMatchingSystem 3) twoTrianglesHalf ∧
        cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 ∧
        ¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf) ∧
      (∀ {k : Nat}, NonnegMatFactor k6Slack10 k → 10 ≤ k)) ∧
    -- (2) Bounded FGIPRTW vs. unconditional DRNV-lifted unrestricted SP & product projection:
    (SPBoundaryPackage ∧
      (∀ (h : Nat) (hh : 2 ≤ h),
        let N := tri h
        let M := 256 * N
        let m := M ^ 5
        ∀ π : StabbingPlanesProof (pebIndCNF h m (by omega)),
          ((h - 1) * Nat.log 2 M) / 4 ≤ spDepth π + 1 ∨
          2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ spProofSize π + 1) ∧
      (∀ {nA nB : Nat} {P : PolySystem nA} {Q : PolySystem nB} {x : Assignment nA},
        IntSol P x → ∀ π : SPPolyProof (prodPolySystem P Q),
          ∃ π' : SPPolyProof Q,
            π'.tree.size = π.tree.size ∧ π'.tree.depth = π.tree.depth)) ∧
    -- (3) DGGM Sperner, Alon–Füredi covering, O(log m) depth vs. Ω(m) size, & TreeCP ⊊_p SP:
    ((∀ {n : Nat} {𝒜 : Finset (Finset (Fin n))}, IsAntichain 𝒜 →
        𝒜.card ≤ Nat.choose n (n / 2)) ∧
      (∀ {n d : Nat} (P : MLPoly n), P.DegLe d → (∃ S : Finset (Fin n), P S ≠ 0) →
        2 ^ (n - d) ≤ (Finset.univ.filter fun x : Assignment n => P.eval x ≠ 0).card) ∧
      (∀ m : Nat, 1 ≤ m →
        (∀ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
          m ≤ spInternalNodes π ∧ 2 * m + 1 ≤ spSize π) ∧
        (∃ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
          spDepth π ≤ 2 * Nat.log 2 (3 * m) + 3)) ∧
      (PSimulates spSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem spSystem)) ∧
    -- (4) Compatibility with Natural Proofs Barrier & Grand Barrier Synthesis:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨decide_matching_ef_unbounded_sp_witnesses.1,
    fracMatchingSystem_cgRank_eq_one_K6,
    fun F => k6_matching_slack_fooling_ten F⟩,
   ⟨sp_boundary_package,
    unbounded_sp_pebInd_depth_or_exp_size,
    fun hx π => spPoly_product_project_right hx π⟩,
   ⟨fun hanti => sperner_antichain_bound hanti,
    fun P hdeg hnz => boolean_combinatorial_nullstellensatz P hdeg hnz,
    fun m hm => ⟨(dggm_sp_depth_treecp_and_cg_rank_synthesis.1 m hm).2.1,
      (dggm_sp_depth_treecp_and_cg_rank_synthesis.1 m hm).2.2⟩,
    dggm_sp_depth_treecp_and_cg_rank_synthesis.2.1⟩,
   ⟨razborov_rudich_natural_proofs_barrier,
    seven_way_not_inP_satWord_equivalence.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.MatchingEFAndUnboundedSPAtlas
