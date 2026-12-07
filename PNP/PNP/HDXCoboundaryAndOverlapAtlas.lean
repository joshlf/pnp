/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SimplicialCoboundaryExpansionCore
import PNP.GromovTopologicalOverlapTheorem
import PNP.LocalToGlobalCosystolicHDXCore
import PNP.GoodLTCAndQLDPCNLTSAtlas
import PNP.ExpanderSoSLowerBounds
import PNP.BoundaryExpanderKCNFCore
import PNP.ResXorLinearAlgebraCore
import PNP.LGT14HigherOrderCheegerSSECore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# High-Dimensional Expanders, Simplicial Coboundary & Cosystolic Expansion, and Gromov Overlap: Cross-Trunk Atlas

This atlas integrates the three standalone high-dimensional expander cores
(`PNP.SimplicialCoboundaryExpansionCore`, `PNP.GromovTopologicalOverlapTheorem`, and
`PNP.LocalToGlobalCosystolicHDXCore`) with the repository's live trunks on good locally testable
and `qLDPC` codes, higher-order Cheeger / Small-Set Expansion, expander `SoS` and boundary-expander
`k`-CNF proof complexity, `GF(2)` linear algebra (`Res(⊕)`), Razborov–Rudich Natural Proofs, and
the Grand Barrier Synthesis. This file imports **zero** `Mathlib.*` modules directly.

1. **Bridge 1 (`bridge_simplicial_coboundary_to_good_ltc_qldpc`, Peano-free):**
   - Connects the simplicial cochain complex (`δ^{k+1} ∘ δ^k = 0`), Meshulam–Wallach coboundary
     expansion `h^k(K_n^{(d)}; 𝔽₂) ≥ n / (n - k - 1)`, the strict `K_4` separation `3 > 2`, and
     the `S^1 × I` coboundary-vs-cosystolic separation (`h^0 ≥ 8 / 9`, `H^1 ≠ 0`, `h^1 = 0`,
     `(3, 2 / 9)`-cosystolic) to `PNP.GoodLTCAndQLDPCNLTSAtlas` (`good_ltc_qldpc_unconditional_core`
     and `decide_good_ltc_qldpc_witnesses`).
2. **Bridge 2 (`bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos`, Peano-free):**
   - Connects Gromov's dimension-`1` and cochain-tower overlap theorems, the `KKL '16` / `EK '16/'23`
     cosystolic overlap extensions, general-dimension Radon full overlap on `K_{d+2}^{(d)}`, the
     planar `K_5` / `K_6` overlap witnesses, and the `S^1 × I` pairwise-disjoint planar annulus
     guard to `PNP.LGT14HigherOrderCheegerSSECore` (`graphK4_sse_half_vs_one_witness`,
     `graphTwoK3_higher_order_jump`), `PNP.ExpanderSoSLowerBounds` (`explicitExpander_sos_degree_lb`,
     `expander_sos_exp_monomial_size_lb`), and `PNP.BoundaryExpanderKCNFCore` (`expanderMod3CNF_unsat`,
     `universalExpanderKCNF_unsat`).
3. **Bridge 3 (`bridge_local_to_global_hdx_gf2_collapse_and_natural_proofs`, Peano-free):**
   - Connects Garland's exact link-localization identity, Oppenheim's trickling-down recurrence,
     the `KKL '16` / `EK '16/'23` global-to-local minimality and local-to-global cosystolic
     criterion, coboundary/cosystolic agreement testing (`Dinur–Kaufman '17`, `Dikstein–Dinur '19`,
     `Gotlib–Kaufman '23`, `Bafna–Minzer '24`) with the `S^1 × I` agreement obstruction, and the
     mandatory `GF(2)` linear-algebraic collapse (`coboundary_system_gf2_linear_collapse`) to
     `PNP.ResXorLinearAlgebraCore` (`rref_sols_length`) and `PNP.NaturalProofsBarrier`
     (`razborov_rudich_barrier`, `firstHardTable_useful_yet_anti_large`).
4. **Witnesses, Peano-Free Unconditional Atlas, and Peano-Isolated Capstone:**
   - `decide_hdx_coboundary_and_overlap_witnesses` collects the concrete finite witnesses.
   - `hdx_coboundary_and_overlap_atlas_unconditional` packages Bridges 1–3 and witnesses with NO
     arithmetic-consistency hypothesis.
   - `hdx_coboundary_and_overlap_barrier_synthesis_with_peano` is the single final capstone
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to bridge with
     `PNP.GrandBarrierSynthesis`.

## Honest Scope Boundary

- All algebraic, combinatorial, linear-algebraic, and geometric theorems in Modules 1–3 are proved
  without axioms beyond Lean's standard core (`propext`, `Quot.sound`, `Classical.choice`).
- Bounded-degree Ramanujan / Lubotzky–Samuels–Vishne coset complexes achieving positive `d`-dimensional
  cosystolic expansion enter via explicit hypotheses (`IsLinkSpectralExpander`, `HasCosystolicExpansion`)
  and are not constructed here.
- By the `GF(2)` collapse guard (`coboundary_system_gf2_linear_collapse`), simplicial `𝔽₂` coboundary
  and cosystolic equations are decidable in polynomial time via Gaussian elimination; HDX and
  cosystolic expansion therefore supply proof-complexity, LTC, and PCP-agreement structure rather
  than direct `P ≠ NP` or `Res(⊕)` lower bounds.

## Literature & Upstream Lean 4 Attribution

- Nathan Linial and Roy Meshulam, *Homological Connectivity of Random 2-Complexes*, Combinatorica
  26(4):475–487 (2006), `doi:10.1007/s00493-006-0027-9`.
- Roy Meshulam and Nathan Wallach, *Homological Connectivity of Random `k`-Dimensional Complexes*,
  Random Structures & Algorithms 34(3):408–417 (2009), `doi:10.1002/rsa.20238`.
- Mikhail Gromov, *Singularities, Expanders and Topology of Maps. Part 2: From Combinatorics to
  Topology via Algebraic Isoperimetry*, Geom. Funct. Anal. 20(2):416–526 (2010),
  `doi:10.1007/s00039-010-0073-8`.
- Tali Kaufman, David Kazhdan, and Alexander Lubotzky, *Isoperimetric Inequalities for Ramanujan
  Complexes and Topological Expanders*, Geom. Funct. Anal. 26(1):250–287 (2016),
  `doi:10.1007/s00039-016-0362-y`.
- Shai Evra and Tali Kaufman, *Bounded Degree Cosystolic Expanders of Every Dimension*, STOC '16,
  `doi:10.1145/2897518.2897543`, and *J. Amer. Math. Soc.* (2023), `doi:10.1090/jams/1019`.
- Irit Dinur and Tali Kaufman, *High Dimensional Expanders Imply Agreement Expanders*, FOCS '17,
  `doi:10.1109/focs.2017.94`.
- Yotam Dikstein and Irit Dinur, *Agreement Testing Theorems on Layered Set Systems*, FOCS '19,
  `doi:10.1109/focs.2019.00088`.
- Roy Gotlib and Tali Kaufman, *List Agreement Expansion from Coboundary Expansion*, ITCS '23,
  `doi:10.4230/lipics.itcs.2023.61`.
- Mitali Bafna and Dor Minzer, *Characterizing Direct Product Testing via Coboundary Expansion*,
  STOC '24, `doi:10.1145/3618260.3649714`.
- Prior Lean 4 formalizations acknowledged: `TauCetiProject/TauCeti` (`CoboundaryExpansion/*`,
  1-cochain Cheeger & Kozlov staircase) and `facebookresearch/atlas-lean` (`CosetComplex.lean` /
  `WeightedSimplicialFaceLaws.lean`).
-/

set_option autoImplicit false

namespace PNP.HDXCoboundaryAndOverlapAtlas

open PNP.SimplicialCoboundaryExpansionCore
open PNP.GromovTopologicalOverlapTheorem
open PNP.LocalToGlobalCosystolicHDXCore
open PNP.GoodLTCAndQLDPCNLTSAtlas
open PNP.LGT14HigherOrderCheegerSSECore
open PNP.ResXorLinearAlgebraCore

/-! ## Section 1: Bridge 1 — Simplicial Coboundary & Cosystolic Core to Good LTC / `qLDPC` -/

/-- **Bridge 1 (`bridge_simplicial_coboundary_to_good_ltc_qldpc`, Peano-free):**
connects the simplicial cochain complex (`δ^{k+1} ∘ δ^k = 0`), Meshulam–Wallach coboundary
expansion on `K_n^{(d)}`, the strict `K_4` witness (`h^1 = 3 > 2`), and the `S^1 × I`
coboundary-vs-cosystolic separation (`h^0 ≥ 8 / 9`, `H^1 ≠ 0`, `h^1 = 0`, `(3, 2 / 9)`-cosystolic)
to the live `PNP.GoodLTCAndQLDPCNLTSAtlas` unconditional core and finite witnesses. -/
theorem bridge_simplicial_coboundary_to_good_ltc_qldpc :
    -- (1) Cochain complex identity & Meshulam–Wallach lower bound on `K_n^{(d)}`:
    ((∀ {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (f : Cochain n),
        coboundary X (k + 1) (coboundary X k f) = 0) ∧
      (∀ {n d k : Nat} (h : d + 1 ≤ n), k < d →
        HasCoboundaryExpansion (completeComplex n d h) k
          ((n : ℝ) / ((n - k - 1 : Nat) : ℝ)))) ∧
    -- (2) Sharp `K_4` strict inequality (`3 > 2`) and `S^1 × I` coboundary-vs-cosystolic guard:
    ((HasCoboundaryExpansion (completeComplex 4 2 (by decide)) 1 3 ∧
        ((4 : ℝ) / ((4 - 1 - 1 : Nat) : ℝ) < 3)) ∧
      (HasCoboundaryExpansion cylinderComplex 0 (8 / 9) ∧
        IsCocycle cylinderComplex 1 cylinderCocycle ∧
        ¬ IsCoboundary cylinderComplex 1 cylinderCocycle ∧
        HasCosystolicExpansion cylinderComplex 1 3 (2 / 9) ∧
        ∀ β : ℝ, 0 < β → ¬ HasCoboundaryExpansion cylinderComplex 1 β)) ∧
    -- (3) Live `GoodLTCAndQLDPCNLTSAtlas` locally testable CSS & non-abelian lifted-product anchor:
    ((∀ n : Nat, 0 < n →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS
          (PNP.TensorCodeRobustTestabilityDELMCore.repPairCSS n) 1 n) ∧
      (∀ κ : Rat, 6 / 7 < κ →
        ¬ PNP.TensorCodeRobustTestabilityDELMCore.IsRobustTensor
            PNP.TensorCodeRobustTestabilityDELMCore.rep4Check
            PNP.TensorCodeRobustTestabilityDELMCore.rep4Check κ) ∧
      (PNP.QuantumTannerAndLiftedProductQLDPCCore.d3Code.checkWeight = 6 ∧
        f2Dim (List.ofFn PNP.QuantumTannerAndLiftedProductQLDPCCore.d3Code.hx) = 5 ∧
        f2Dim (List.ofFn PNP.QuantumTannerAndLiftedProductQLDPCCore.d3Code.hz) = 5)) :=
  ⟨⟨fun X k f => coboundary_coboundary_eq_zero X k f,
    fun h hk => meshulam_wallach_completeComplex_coboundaryExpansion h hk⟩,
   ⟨⟨k4_k1_exact_coboundary_gt_mw_bound.1, k4_k1_exact_coboundary_gt_mw_bound.2.1⟩,
    ⟨cylinderComplex_h1_eq_zero.1, cylinderComplex_nonvanishing_H1.1,
      cylinderComplex_nonvanishing_H1.2, cylinderComplex_cosystolic_separation.1,
      cylinderComplex_h1_eq_zero.2⟩⟩,
   ⟨good_ltc_qldpc_unconditional_core.1,
    good_ltc_qldpc_unconditional_core.2.1,
    decide_good_ltc_qldpc_witnesses.2.2.2.1⟩⟩

/-! ## Section 2: Bridge 2 — Gromov Overlap to Higher-Order Cheeger, `SoS`, and Boundary Expanders -/

/-- **Bridge 2 (`bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos`, Peano-free):**
connects Gromov's dimension-`1` and cochain-tower overlap theorems, the `KKL '16` / `EK '16/'23`
cosystolic overlap extensions, Radon full overlap on `K_{d+2}^{(d)}`, the planar `K_5` / `K_6`
witnesses, and the `S^1 × I` planar annulus open-disjointness guard to live higher-order Cheeger /
SSE (`LGT14HigherOrderCheegerSSECore`), expander `SoS` (`ExpanderSoSLowerBounds`), and mod-`3` /
universal boundary-expander `k`-CNF (`BoundaryExpanderKCNFCore`). -/
theorem bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos :
    -- (1) Dimension-1 coboundary & cosystolic overlap + Radon full overlap on `K_{d+2}^{(d)}`:
    ((∀ {n : Nat} (X : PureSimplicialComplex n 1) {β : ℝ},
        0 < β → HasCoboundaryExpansion X 0 β →
          HasAffineOverlap X (min (1 / 4) (β / 4))) ∧
      (∀ {n : Nat} (X : PureSimplicialComplex n 1) {ε μ : ℝ},
        0 < ε → 0 < μ → HasCosystolicExpansion X 0 ε μ →
          HasAffineOverlap X (min (min (1 / 4) (μ / 4)) (ε * min (1 / 4) (μ / 4)))) ∧
      (∀ d : Nat,
        HasAffineOverlap (completeComplex (d + 2) d (by omega)) 1 ∧
        HasTopologicalOverlap (completeComplex (d + 2) d (by omega)) 1)) ∧
    -- (2) General-`d` Gromov cochain-tower overlap & `S^1 × I` planar annulus open-disjointness:
    ((∀ {n d : Nat}, 1 ≤ d → ∀ (X : PureSimplicialComplex n d)
        (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d), GromovCochainTower X φ p →
        ∀ (ε μ : Fin d → ℝ), (∀ k : Fin d, 0 < ε k) →
        (∀ k : Fin d, HasCosystolicExpansion X k.val (ε k) (μ k)) →
        (∃ (k : Fin d) (z : Cochain n),
          IsCocycle X k.val z ∧ ¬ IsCoboundary X k.val z ∧ μ k ≤ cochainNorm X k.val z) ∨
        (∃ (Ftilde0 : Fin (d + 1) → Cochain n),
          (∑ r : Fin (d + 1), Ftilde0 r = augCoboundary X 1) ∧
          (∀ r : Fin (d + 1),
            coboundaryDist X 0 (Ftilde0 r) ≤
              ((d.factorial : ℝ) / (∏ k : Fin d, ε k)) * pointCoverage X φ p) ∧
          ((∃ c : Fin (d + 1) → ZMod 2, (∑ r : Fin (d + 1), c r = 0) ∧
              ∀ r : Fin (d + 1), coboundaryDist X 0 (Ftilde0 r) =
                cochainNorm X 0 (Ftilde0 r + augCoboundary X (c r))) →
            (∏ k : Fin d, ε k) / ((d + 1).factorial : ℝ) ≤ pointCoverage X φ p))) ∧
      (∀ τ₁ ∈ cylinderComplex.topFaces, ∀ τ₂ ∈ cylinderComplex.topFaces,
        τ₁ ≠ τ₂ → ∀ p : EuclideanPoint 2,
          InOpenAffineSimplex annulusEmbedding τ₁ p →
            ¬ InOpenAffineSimplex annulusEmbedding τ₂ p)) ∧
    -- (3) Live `LGT14` SSE / higher-order Cheeger, `ExpanderSoSLowerBounds`, & `BoundaryExpanderKCNF`:
    ((smallSetExpansion graphK4 (1 / 2 : ℝ) = 2 / 3 ∧
        kWayConductance graphTwoK3 2 = 0 ∧ (1 / 2 : ℝ) ≤ kWayConductance graphTwoK3 3) ∧
      (∀ (n : Nat), 2416 ≤ n → ∀ (b : Fin (2 * n) → Bool)
        (π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF (PNP.ABSRWGenerator.explicitExpanderMat n) b)),
        n / 604 - 18 < π.degree ∨ n < 12080) ∧
      (∀ n : Nat, (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n).Unsatisfiable) ∧
      (∀ n : Nat, (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n).Unsatisfiable)) :=
  ⟨⟨gromov_overlap_dim1_coboundary,
    evra_kaufman_overlap_dim1_cosystolic,
    completeComplex_radon_full_overlap⟩,
   ⟨fun hd X φ p T ε μ hε hcos => kkl_evra_kaufman_cosystolic_overlap_extension hd X φ p T ε μ hε hcos,
    cylinderComplex_planar_annulus_open_disjoint⟩,
   ⟨⟨graphK4_sse_half_vs_one_witness.1, graphTwoK3_higher_order_jump.1,
      graphTwoK3_higher_order_jump.2⟩,
    fun n hn b π => PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb n hn b π,
    PNP.BoundaryExpanderKCNFCore.expanderMod3CNF_unsat,
    PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_unsat⟩⟩

/-! ## Section 3: Bridge 3 — Local-to-Global HDX, Agreement, `GF(2)` Collapse, & Natural Proofs -/

/-- **Bridge 3 (`bridge_local_to_global_hdx_gf2_collapse_and_natural_proofs`, Peano-free):**
connects Garland localization, Oppenheim's trickling-down recurrence, global-to-local minimality,
the `KKL '16` / `EK '16/'23` local-to-global cosystolic criterion, coboundary/cosystolic agreement
testing (`S^1 × I` obstruction), and the `GF(2)` RREF collapse of simplicial coboundary systems to
`PNP.ResXorLinearAlgebraCore` and `PNP.NaturalProofsBarrier`. -/
theorem bridge_local_to_global_hdx_gf2_collapse_and_natural_proofs :
    -- (1) Garland exact localization & Oppenheim trickling-down recurrence:
    ((∀ {n d j k : Nat} (X : PureSimplicialComplex n d) (hjk : j < k) (hkd : k ≤ d)
        (f : Cochain n),
        ∑ σ ∈ (faces X j).attach,
          faceProb X j σ.1 *
            cochainNorm (linkComplex X (by omega) σ.1 σ.2) (k - j - 1) (localize σ.1 f) =
          cochainNorm X k f) ∧
      (∀ (γ : Nat → ℝ) (m : Nat),
        0 ≤ γ 0 → (m : ℝ) * γ 0 < 1 →
        (∀ k, k < m → γ k < 1 → γ (k + 1) ≤ γ k / (1 - γ k)) →
        ∀ k, k ≤ m → γ k ≤ γ 0 / (1 - (k : ℝ) * γ 0))) ∧
    -- (2) Local-to-global cosystolic criterion & agreement testing (`S^1 × I` obstruction):
    ((∀ {n d k : Nat} (X : PureSimplicialComplex n d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
        {ε μ : ℝ}, 0 < ε →
        (∀ f : Cochain n, IsLocallyMinimal X (by omega) k f →
          cochainNorm X k f < μ →
          ε * cochainNorm X k f ≤ cochainNorm X (k + 1) (coboundary X k f)) →
        (∀ z : Cochain n, IsCocycle X k z → ¬ IsCoboundary X k z → μ ≤ cochainNorm X k z) ∧
        (∀ f : Cochain n, coboundaryDist X k f < μ →
          ε * coboundaryDist X k f ≤ cochainNorm X (k + 1) (coboundary X k f))) ∧
      (∀ {n d : Nat} (X : PureSimplicialComplex n d) {β ε : ℝ},
        0 < β → HasCoboundaryExpansion X 1 β →
        ∀ F : EdgeAgreementEnsemble n, agreementRejectionProb X F ≤ ε →
          globalAgreementDist X F ≤ ε / β) ∧
      (agreementRejectionProb cylinderComplex cylinderCocycle = 0 ∧
        (2 / 9 : ℝ) ≤ globalAgreementDist cylinderComplex cylinderCocycle)) ∧
    -- (3) `GF(2)` RREF collapse (`ResXorLinearAlgebraCore`) & Razborov–Rudich Natural Proofs:
    ((∀ {n d k m r : Nat} (X : PureSimplicialComplex n d)
        (enumK : Fin m ≃ { σ // σ ∈ faces X k })
        (enumK1 : Fin r ≃ { τ // τ ∈ faces X (k + 1) })
        (target : Cochain n),
        (match rrefBuild (List.finRange m) (coboundarySystemLits X enumK enumK1 target) with
         | none => ∀ f : Cochain n, ¬ (∀ τ ∈ faces X (k + 1), coboundary X k f τ = target τ)
         | some B =>
             IsRREF B ∧
             ((allF2Vecs m).filter fun a => B.all fun pr => pr.2.eval a).length =
               2 ^ (m - B.length) ∧
             ∃ f : Cochain n, ∀ τ ∈ faces X (k + 1), coboundary X k f τ = target τ) ∧
        f2RrefOps r m ≤ (r + m) ^ 3) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S)
        (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
        (∀ D : PNP.NaturalProofsBarrier.TruthTableProperty, IsEasy D →
          ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
            PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F D invDenom n) →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨⟨fun X hjk hkd f => garland_localization_norm_identity X hjk hkd f,
    fun γ m h0 hm hstep => oppenheim_trickling_down_bound γ m h0 hm hstep⟩,
   ⟨local_to_global_cosystolic_criterion,
    agreement_soundness_of_coboundary_expansion,
    cylinder_agreement_obstruction_witness⟩,
   ⟨fun X eK eK1 t => coboundary_system_gf2_linear_collapse X eK eK1 t,
    fun F IsEasy hSec P => PNP.NaturalProofsBarrier.razborov_rudich_barrier F IsEasy hSec P⟩⟩

/-! ## Section 4: Concrete Witnesses, Peano-Free Atlas, & Peano-Isolated Capstone -/

/-- **Concrete Finite Witnesses (`decide_hdx_coboundary_and_overlap_witnesses`):**
collects the choice-free `decide` certificates for `K_4` (`h^1 = 3 > 2`), `S^1 × I`
(`h^0 ≥ 8 / 9`, `H^1 ≠ 0`, `(3, 2 / 9)`-cosystolic, `15` planar annulus separating lines), the
planar `K_5` (`≥ 1 / 2 > 2 / 9`) and `K_6` (`≥ 2 / 5 > 2 / 9`) overlap witnesses, and the
unsatisfiable `𝔽₂` coboundary witnesses on `K_4` and `S^1 × I`. -/
theorem decide_hdx_coboundary_and_overlap_witnesses :
    -- (1) `K_4` strict coboundary witness (`3 > 2`) and `S^1 × I` planar annulus separation:
    (HasCoboundaryExpansion (completeComplex 4 2 (by decide)) 1 3 ∧
      ((4 : ℝ) / ((4 - 1 - 1 : Nat) : ℝ) < 3)) ∧
    -- (2) Planar `K_5` (`≥ 1 / 2`) & `K_6` (`≥ 2 / 5`) Boros–Füredi / Gromov overlap witnesses:
    ((2 / 9 : ℝ) < pointCoverage (completeComplex 5 2 (by decide)) pentagonEmbedding (fun _ => 0) ∧
      (1 / 2 : ℝ) ≤ pointCoverage (completeComplex 5 2 (by decide)) pentagonEmbedding (fun _ => 0) ∧
      (2 / 9 : ℝ) < pointCoverage (completeComplex 6 2 (by decide)) hexagonEmbedding (fun _ => 0) ∧
      (2 / 5 : ℝ) ≤ pointCoverage (completeComplex 6 2 (by decide)) hexagonEmbedding (fun _ => 0)) ∧
    -- (3) Unsatisfiable `𝔽₂` coboundary witnesses on `K_4^{(2)}` and `S^1 × I`:
    ((∀ g : Cochain 4, ¬ (∀ σ ∈ faces (completeComplex 4 2 (by decide)) 1,
        coboundary (completeComplex 4 2 (by decide)) 0 g σ = if σ = {0, 1} then 1 else 0)) ∧
      (∀ g : Cochain 6, ¬ (∀ σ ∈ faces cylinderComplex 1,
        coboundary cylinderComplex 0 g σ = cylinderCocycle σ))) :=
  ⟨⟨k4_k1_exact_coboundary_gt_mw_bound.1, k4_k1_exact_coboundary_gt_mw_bound.2.1⟩,
   ⟨pentagon_k5_overlap_witness.1, pentagon_k5_overlap_witness.2,
    hexagon_k6_overlap_witness.1, hexagon_k6_overlap_witness.2⟩,
   k4_and_cylinder_unsat_coboundary_witnesses⟩

/-- **Peano-Free Unconditional Atlas (`hdx_coboundary_and_overlap_atlas_unconditional`):**
packages the complete unconditional cross-trunk synthesis across simplicial coboundary/cosystolic
expansion, Gromov topological overlap, local-to-global HDX localization, agreement testing,
`GF(2)` RREF collapse, good LTC/`qLDPC` codes, higher-order Cheeger/SSE, expander `SoS`, and
Razborov–Rudich Natural Proofs, with **no** arithmetic-consistency hypothesis. -/
theorem hdx_coboundary_and_overlap_atlas_unconditional :
    -- (1) Meshulam–Wallach lower bound & strict `K_4` witness (`3 > 2`):
    ((∀ {n d k : Nat} (h : d + 1 ≤ n), k < d →
        HasCoboundaryExpansion (completeComplex n d h) k
          ((n : ℝ) / ((n - k - 1 : Nat) : ℝ))) ∧
      HasCoboundaryExpansion (completeComplex 4 2 (by decide)) 1 3) ∧
    -- (2) `S^1 × I` simultaneous cohomology, cosystolic, planar-annulus, & agreement guards:
    (HasCoboundaryExpansion cylinderComplex 0 (8 / 9) ∧
      HasCosystolicExpansion cylinderComplex 1 3 (2 / 9) ∧
      (∀ β : ℝ, 0 < β → ¬ HasCoboundaryExpansion cylinderComplex 1 β) ∧
      (∀ τ₁ ∈ cylinderComplex.topFaces, ∀ τ₂ ∈ cylinderComplex.topFaces,
        τ₁ ≠ τ₂ → ∀ p : EuclideanPoint 2,
          InOpenAffineSimplex annulusEmbedding τ₁ p →
            ¬ InOpenAffineSimplex annulusEmbedding τ₂ p) ∧
      (agreementRejectionProb cylinderComplex cylinderCocycle = 0 ∧
        (2 / 9 : ℝ) ≤ globalAgreementDist cylinderComplex cylinderCocycle)) ∧
    -- (3) Dimension-1 Gromov overlap, Radon full overlap, Garland localization, & Oppenheim bound:
    ((∀ {n : Nat} (X : PureSimplicialComplex n 1) {β : ℝ},
        0 < β → HasCoboundaryExpansion X 0 β →
          HasAffineOverlap X (min (1 / 4) (β / 4))) ∧
      (∀ d : Nat, HasTopologicalOverlap (completeComplex (d + 2) d (by omega)) 1) ∧
      (∀ (γ : Nat → ℝ) (m : Nat),
        0 ≤ γ 0 → (m : ℝ) * γ 0 < 1 →
        (∀ k, k < m → γ k < 1 → γ (k + 1) ≤ γ k / (1 - γ k)) →
        ∀ k, k ≤ m → γ k ≤ γ 0 / (1 - (k : ℝ) * γ 0))) ∧
    -- (4) Live anchors (`GoodLTC`, `LGT14`, `ExpanderSoS`, `BoundaryExpanderKCNF`, `ResXor`, `NaturalProofs`):
    ((smallSetExpansion graphK4 (1 / 2 : ℝ) = 2 / 3 ∧
        kWayConductance graphTwoK3 2 = 0 ∧ (1 / 2 : ℝ) ≤ kWayConductance graphTwoK3 3) ∧
      (∀ n : Nat, (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n).Unsatisfiable) ∧
      (∀ {n d k m r : Nat} (X : PureSimplicialComplex n d)
        (enumK : Fin m ≃ { σ // σ ∈ faces X k })
        (enumK1 : Fin r ≃ { τ // τ ∈ faces X (k + 1) })
        (target : Cochain n),
        f2RrefOps r m ≤ (r + m) ^ 3) ∧
      (∀ {n : Nat}, 0 < n →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS
          (PNP.TensorCodeRobustTestabilityDELMCore.repPairCSS n) 1 n)) :=
  ⟨⟨bridge_simplicial_coboundary_to_good_ltc_qldpc.1.2,
    bridge_simplicial_coboundary_to_good_ltc_qldpc.2.1.1.1⟩,
   ⟨bridge_simplicial_coboundary_to_good_ltc_qldpc.2.1.2.1,
    bridge_simplicial_coboundary_to_good_ltc_qldpc.2.1.2.2.2.2.1,
    bridge_simplicial_coboundary_to_good_ltc_qldpc.2.1.2.2.2.2.2,
    bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos.2.1.2,
    bridge_local_to_global_hdx_gf2_collapse_and_natural_proofs.2.1.2.2⟩,
   ⟨bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos.1.1,
    fun d => (bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos.1.2.2 d).2,
    bridge_local_to_global_hdx_gf2_collapse_and_natural_proofs.1.2⟩,
   ⟨bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos.2.2.1,
    bridge_gromov_overlap_to_higher_order_cheeger_and_expander_sos.2.2.2.2.1,
    fun X eK eK1 t => (bridge_local_to_global_hdx_gf2_collapse_and_natural_proofs.2.2.1 X eK eK1 t).2,
    fun hn => bridge_simplicial_coboundary_to_good_ltc_qldpc.2.2.1 _ hn⟩⟩

/-- **Unified Peano-Isolated Barrier Synthesis Capstone
(`hdx_coboundary_and_overlap_barrier_synthesis_with_peano`):**
the single declaration in this family introducing
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the Peano-free
high-dimensional expander / coboundary / overlap atlas with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).

**Scope boundary:** bounded-degree Ramanujan coset complexes enter only via explicit local-expansion
hypotheses; `𝔽₂` coboundary systems collapse in `P` via RREF; `P vs NP` remains open. -/
theorem hdx_coboundary_and_overlap_barrier_synthesis_with_peano
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Peano-free HDX coboundary, cosystolic, overlap, & `S^1 × I` guard core:
    (HasCoboundaryExpansion (completeComplex 4 2 (by decide)) 1 3 ∧
      HasCoboundaryExpansion cylinderComplex 0 (8 / 9) ∧
      HasCosystolicExpansion cylinderComplex 1 3 (2 / 9) ∧
      (∀ β : ℝ, 0 < β → ¬ HasCoboundaryExpansion cylinderComplex 1 β) ∧
      (∀ d : Nat, HasTopologicalOverlap (completeComplex (d + 2) d (by omega)) 1)) ∧
    -- (2) Choice-free constructive separations (`GrandBarrierSynthesis`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Peano-isolated Grand Barrier Synthesis (`Relativization`, `Natural Proofs`, `Peano ⊬`):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨⟨hdx_coboundary_and_overlap_atlas_unconditional.1.2,
    hdx_coboundary_and_overlap_atlas_unconditional.2.1.1,
    hdx_coboundary_and_overlap_atlas_unconditional.2.1.2.1,
    hdx_coboundary_and_overlap_atlas_unconditional.2.1.2.2.1,
    hdx_coboundary_and_overlap_atlas_unconditional.2.2.1.2.1⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end PNP.HDXCoboundaryAndOverlapAtlas
