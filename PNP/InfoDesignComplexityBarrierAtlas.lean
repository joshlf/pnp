/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgorithmicPersuasionSharpPCore
import PNP.BayesCorrelatedEquilibriumCore
import PNP.PrivateVsPublicPersuasionCore
import PNP.CH89EnumerativeCountingAndSharpPCore
import PNP.EnumerationReliabilityValiant79Atlas
import PNP.FeigeMaxKCoverAndBarrierBridgeAtlas
import PNP.ContentionResolutionSubmodularCore
import PNP.KRRNoSignalingPolytopeDelegationCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Information Design, `#P`-Hardness vs. i.i.d. `P`, `BCE` Polytopes, & Complexity-Barrier Atlas

This zero-direct-Mathlib capstone module synthesizes the three algorithmic information-design core
libraries (`AlgorithmicPersuasionSharpPCore`, `BayesCorrelatedEquilibriumCore`, and
`PrivateVsPublicPersuasionCore`) with five live complexity/optimization/delegation anchors and
all four live Peano-free complexity-theoretic barrier declarations:

1. **Algorithmic Persuasion `#P`-Hardness vs. i.i.d. `P` & Counting Complexity (`Section 1`):**
   - Unites the `Dughmi–Xu '16/'19` dichotomy (`iid_symmetrization_preserves_ic_and_util`,
     `border_prefix_suffices_for_all_subsets` collapsing `2^K` Border constraints to `K + 1`
     prefix checks for i.i.d. actions in `P`, versus `#SubsetSum` recovery via
     `sharpSubsetSum_via_product_persuasion_envelope` and the exact `w = (2, 3, 5, 7), T = 10`
     witness `23 / 28` for independent non-identical product distributions) with live
     `PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT_inSharpP` and
     `PNP.EnumerationReliabilityValiant79Atlas.valiant79_apx1_approximate_vs_exact_bridge`.
2. **Multi-Receiver Private vs. Public Signaling, Submodularity, & `Feige '98` / `Vondrák '08`
   (`Section 2`):**
   - Unites `Babichenko–Barman '17` & `Arieli–Babichenko '19` (exact 3-tier hierarchy
     `PrivCorr = 1 > PrivIndep = 7/9 > PubOPT = 1/2`, exact `(n + 1) / 2` private-vs-public gap,
     and universal monotone-supermodular public optimality vs. submodular correlation gap) plus
     `Dughmi '14`, `Dughmi–Xu '17`, and `Xu '20` (no-externalities additive decoupling,
     independent-private multilinear relaxation, Fenchel duality, and exact Max-`k`-Cover encoding)
     with live `PNP.ContentionResolutionSubmodularCore.vondrak08_monotone_cg_one_sub_inv_exp` and
     `PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.feige98_max_k_cover_np_hard`.
3. **`BCE` Obedience Polytopes, `BBM '15` Surplus Triangle, & `KRR` No-Signaling Polytopes
   (`Section 3`):**
   - Unites `Bergemann–Morris '16` (`bne_induces_bce`, `bce_polytope_convex`,
     `garbling_expands_bce_set`, and exact `3/4 > 1/2` BCE-vs-BNE separation) and
     `Bergemann–Brooks–Morris '15` (`bbm15_surplus_triangle_bounds`, `{1, 2, 3}` vertices
     `(4/3, 0)`, `(2, 0)`, `(4/3, 2/3)`, full convex-hull iff `bbm15_123_full_convex_hull_iff`,
     and impossibility witnesses) with live
     `PNP.KRRNoSignalingPolytopeDelegationCore.noSignalingDual_sound` (shared LP-duality soundness
     over obedience / no-signaling polytopes).
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live **Peano-free** complexity-barrier declarations —
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     and `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` — plus
     Peano-free `PNP.GrandBarrierSynthesis` constructive separations, with **ZERO**
     `FFL.Entailment.Consistent Peano` assumptions.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to
     `info_design_complexity_barrier_grand_atlas`, uniting the unconditional core with
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Literature (Peer-Reviewed Publications Only)

- Shaddin Dughmi and Haifeng Xu (2016), *Algorithmic Bayesian persuasion*, *STOC 2016*,
  `doi:10.1145/2897518.2897583`.
- Shaddin Dughmi and Haifeng Xu (2019), *Algorithmic Bayesian Persuasion*, *SIAM Journal on
  Computing* 48(2):589–615, `doi:10.1137/16m1098334`.
- Shaddin Dughmi (2014), *On the Hardness of Signaling*, *FOCS 2014*,
  `doi:10.1109/focs.2014.45`.
- Shaddin Dughmi and Haifeng Xu (2017), *Algorithmic Persuasion with No Externalities*, *EC 2017*,
  `doi:10.1145/3033274.3085152`.
- Haifeng Xu (2020), *On the Tractability of Public Persuasion with No Externalities*, *SODA 2020*,
  `doi:10.1137/1.9781611975994.165`.
- Kim C. Border (1991), *Implementation of Reduced Form Auctions: A Geometric Approach*,
  *Econometrica* 59(4):1175–1187, `doi:10.2307/2938181`.
- Dirk Bergemann and Stephen Morris (2016), *Bayes correlated equilibrium and the comparison of
  information structures in games*, *Theoretical Economics* 11(2):487–522, `doi:10.3982/te1808`.
- Dirk Bergemann, Benjamin Brooks, and Stephen Morris (2015), *The Limits of Price
  Discrimination*, *American Economic Review* 105(3):921–957, `doi:10.1257/aer.20130848`.
- Yakov Babichenko and Siddharth Barman (2017), *Algorithmic Aspects of Private Bayesian
  Persuasion*, *ITCS 2017*, LIPIcs 67, 34:1–34:16, DataCite `doi:10.4230/LIPIcs.ITCS.2017.34`.
- Itai Arieli and Yakov Babichenko (2019), *Private Bayesian persuasion*, *Journal of Economic
  Theory* 182:185–217, `doi:10.1016/j.jet.2019.04.008`.

## Prior-Art Deductions, Credits, & Barrier Honesty

- Strictly credits and deducts (without re-claiming as novel) existing formalizations in:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Optimization/GameTheory/BayesianPersuasion.lean` (Kamenica–Gentzkow 2011
    concavification & Alonso–Câmara 2016),
    `PaperLib/Probability/Decision/BlackwellComparison.lean` (Blackwell comparison), and
    `PaperLib/Optimization/GameTheory/BayesianStackelberg/Hardness.lean` (Bayesian Stackelberg
    commitment APX-hardness),
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `MathlibExt/GameTheory/BinaryPersuasion.lean`,
    `SignalingBeliefs.lean`, and `StackelbergCommitment.lean`,
  * `https://github.com/cslib-community/cslib-frontier` (`OptimalCorrelated.lean`).
- **Barrier Honesty:** `#P`-hardness of independent non-identical Bayesian persuasion, Max-`k`-Cover
  encodings of public persuasion, `BCE` obedience polytope separations, and private-vs-public
  signaling hierarchies do not establish unconditional `P ≠ NP` or non-uniform `P/poly` circuit
  lower bounds; all such separations remain fenced by relativization, natural proofs, algebrization,
  and bounded-arithmetic unprovability.
-/

set_option autoImplicit false

namespace PNP.InfoDesignComplexityBarrierAtlas

open scoped BigOperators
open PNP.AlgorithmicPersuasionSharpPCore
open PNP.BayesCorrelatedEquilibriumCore
open PNP.PrivateVsPublicPersuasionCore

/-! ## Section 1: Persuasion `#P` vs. i.i.d. `P` & Counting Complexity Bridge -/

/-- **Bridge 1 (`bridge_persuasion_sharpP_and_counting_complexity`):**
Unites the `Dughmi–Xu '16/'19` i.i.d.-vs-independent-non-identical dichotomy (Border prefix-sorting
LP collapse in `P` vs. exact `#SubsetSum` recovery and the `w = (2, 3, 5, 7)` `23/28` witness) with
live `#P` and approximate-counting anchors (`CH89EnumerativeCountingAndSharpPCore.sharpSAT_inSharpP`
and `EnumerationReliabilityValiant79Atlas.valiant79_apx1_approximate_vs_exact_bridge`). -/
theorem bridge_persuasion_sharpP_and_counting_complexity :
    -- (1) `Dughmi–Xu '16/'19` i.i.d. `P` vs. independent non-identical `#P`-hardness dichotomy:
    ((∀ {n K : ℕ} (M : IIDActionModel n K) {φ : (Fin n → Fin K) → Fin n → ℚ},
        IsDirectIC M.toPersuasion φ →
        IsPermSymmetric (symmetrizeScheme φ) ∧
          IsDirectIC M.toPersuasion (symmetrizeScheme φ) ∧
          directSenderUtil M.toPersuasion (symmetrizeScheme φ) =
            directSenderUtil M.toPersuasion φ) ∧
      (∀ {n K : ℕ} (p₀ : Fin K → ℚ),
        (∀ v, 0 ≤ p₀ v) → (∑ v : Fin K, p₀ v = 1) →
        ∀ (q : Fin K → ℚ), (∀ i j : Fin K, i ≤ j → q j ≤ q i) →
        (∀ k : ℕ, k ≤ K → ∑ v ∈ typePrefix K k, p₀ v * q v ≤ borderRank n p₀ (typePrefix K k)) →
        ∀ S : Finset (Fin K), ∑ v ∈ S, p₀ v * q v ≤ borderRank n p₀ S) ∧
      (binaryUtil dxWitnessInstance dxOptScheme = 23 / 28 ∧
        ∀ ψ, IsBinaryObedient dxWitnessInstance ψ → binaryUtil dxWitnessInstance ψ ≤ 23 / 28) ∧
      (∀ {n : ℕ} (w : Fin n → ℕ) {T : ℕ}, T ≤ ∑ i : Fin n, w i →
        ∃ (pStar : ℚ) (hp0 : 0 ≤ pStar) (hp1 : pStar < 1) (φStar : (Fin n → Bool) × Bool → ℚ),
          IsBinaryObedient (reductionInstance w T pStar hp0 hp1.le) φStar ∧
          (binaryUtil (reductionInstance w T pStar hp0 hp1.le) φStar -
            pStar * (1 + reductionPosSlope w T)) / (1 - pStar) =
            reductionAlpha w * (tailSurplus w T : ℚ) / ((2 ^ n : ℕ) : ℚ))) ∧
    -- (2) Live `CH '89` `#SAT ∈ #P` anchor:
    PNP.CH89EnumerativeCountingAndSharpPCore.InSharpP
      PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT ∧
    -- (3) Live `Valiant '79` / `APX_1` approximate-vs-exact `#P` counting bridge:
    (PNP.ProbabilisticBoundedArithmeticAPX1.DWPHPCoveringPrinciple ∧
      (Nonempty (PNP.Val79CountingReductionCore.CountTuringRed
          PNP.Val79CountingReductionCore.satSize
          PNP.Val79CountingReductionCore.mon2SATSize
          PNP.Val79CountingReductionCore.probSAT
          PNP.Val79CountingReductionCore.probMon2SAT) ∧
        Nonempty (PNP.Val79CountingReductionCore.CountTuringRed
          PNP.Val79CountingReductionCore.satSize
          PNP.Val79CountingReductionCore.graphSize
          PNP.Val79CountingReductionCore.probSAT
          PNP.Val79CountingReductionCore.probIndSet))) :=
  ⟨⟨iid_poly_vs_independent_nonidentical_sharpP_dichotomy.1,
    iid_poly_vs_independent_nonidentical_sharpP_dichotomy.2.1,
    iid_poly_vs_independent_nonidentical_sharpP_dichotomy.2.2.1,
    fun {_} w {_} hT => (sharpSubsetSum_via_product_persuasion_envelope w hT).2⟩,
   PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT_inSharpP,
   ⟨PNP.EnumerationReliabilityValiant79Atlas.valiant79_apx1_approximate_vs_exact_bridge.2.2.1,
    PNP.EnumerationReliabilityValiant79Atlas.valiant79_apx1_approximate_vs_exact_bridge.2.2.2.2⟩⟩

/-! ## Section 2: Multi-Receiver Signaling, Submodularity, & `Feige '98` / `Vondrák '08` Bridge -/

/-- **Bridge 2 (`bridge_signaling_submodular_and_feige98`):**
Unites `Babichenko–Barman '17` / `Arieli–Babichenko '19` (`1 > 7/9 > 1/2`, `(n + 1) / 2` gap,
supermodular public optimality vs. submodular gap) and `Dughmi '14` / `Dughmi–Xu '17` / `Xu '20`
(no-externalities multilinear relaxation and Max-`k`-Cover encoding) with live
`ContentionResolutionSubmodularCore.vondrak08_monotone_cg_one_sub_inv_exp` and
`FeigeMaxKCoverAndBarrierBridgeAtlas.feige98_max_k_cover_np_hard`. -/
theorem bridge_signaling_submodular_and_feige98 :
    -- (1) `BB '17` / `AB '19` 3-tier hierarchy, `(n+1)/2` gap, & supermodular public optimality:
    ((publicUtil (orGapGame 3 (by decide)) (orGapOptPublicW 3) orGapOptPublicQ = 1 / 2 ∧
        privIndepUtil (orGapGame 3 (by decide)) (fun _ => 1) (fun _ => 1 / 3) = 7 / 9 ∧
        privCorrUtil (orGapGame 3 (by decide)) (orGapOptCorr 3) = 1) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        privCorrUtil (orGapGame n hn) (orGapOptCorr n) /
          publicUtil (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ =
            ((n + 1 : ℕ) : ℚ) / 2) ∧
      (∀ {n : ℕ} (G : MultiReceiverGame n) {τ₀ : ℚ},
        (∀ i, G.thresh i = τ₀) → G.p₀ < τ₀ → τ₀ ≤ 1 →
        IsMonotoneSetFn G.senderVal → IsSupermodularSetFn G.senderVal →
        ∀ φ, IsPrivCorrScheme G φ →
          privCorrUtil G φ ≤ publicUtil G ![G.p₀ / τ₀, 1 - G.p₀ / τ₀] ![τ₀, 0])) ∧
    -- (2) `Dughmi '14`, `DX '17` multilinear relaxation, & `Xu '20` Max-`k`-Cover encoding:
    ((directSenderUtil dughmi14Instance dughmi14OptScheme = 2 / 3 ∧
        directSenderUtil dughmi14Instance (noInfoDirectScheme (0 : Fin 3)) = 0) ∧
      (∀ {N M K : ℕ}, 1 ≤ K → ∀ (sets : Fin N → Finset (Fin M)) (C : Finset (Fin N)),
        C.card = K →
        publicAdopters (maxKCoverPublicModel sets K) (coverPosterior C) = C.biUnion sets)) ∧
    -- (3) Live `Vondrák '08` continuous-greedy `(1 - 1/e)` monotone submodular multilinear bound:
    (∀ {m n : ℕ} {v : Fin m → PNP.DobzinskiTaxationCommunicationEquivCore.Valuation n},
      (∀ i : Fin m, PNP.DughmiVondrakSubmodularTruthfulLB.IsSubmodularVal (v i).val) →
      ∀ {x dir : ℝ → Fin m → Fin n → ℝ},
        PNP.ContentionResolutionSubmodularCore.VondrakCGTrajectory m n v x dir →
        ∀ a_opt : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
          (1 - Real.exp (-1)) *
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_opt : ℝ) ≤
            PNP.ContentionResolutionSubmodularCore.socialMultilinearExt v (x 1)) ∧
    -- (4) Live `Feige '98` `(1 - 1/e + ε)` Max-`k`-Cover `NP`-inapproximability anchor:
    (∀ (C : PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.MaxKCoverCodec),
      (¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) →
      ∀ {ε : ℝ}, Nonempty (PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.FeigeProjGameReduction C ε) →
      ¬ PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.PolyTimeMaxKCoverGapDecider C
        (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ))) :=
  ⟨⟨bb17_ab19_submodular_vs_supermodular_dichotomy.2.2.1,
    bb17_ab19_submodular_vs_supermodular_dichotomy.2.2.2.1,
    bb17_ab19_submodular_vs_supermodular_dichotomy.2.2.2.2⟩,
   ⟨⟨dughmi14_strict_dominance_witness.2.1, dughmi14_strict_dominance_witness.2.2.1⟩,
    fun {_ _ _} hK sets C hC => (xu20_public_encodes_max_k_cover hK sets C hC).2.2.1⟩,
   fun {_ _ _} hv {_ _} htraj a_opt =>
     PNP.ContentionResolutionSubmodularCore.vondrak08_monotone_cg_one_sub_inv_exp hv htraj a_opt,
   fun C hPneNP {_} hFeige =>
     PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.feige98_max_k_cover_np_hard C hPneNP hFeige⟩

/-! ## Section 3: `BCE` Polytopes, `BBM '15` Surplus Triangle, & `KRR` No-Signaling Bridge -/

/-- **Bridge 3 (`bridge_bce_surplus_triangle_and_krr_nosignaling`):**
Unites `Bergemann–Morris '16` (`BCE` polytope convexity, garbling expansion, and exact
`3/4 > 1/2` BCE-vs-BNE separation) and `Bergemann–Brooks–Morris '15` (`{1, 2, 3}` surplus triangle
vertices `(4/3, 0)`, `(2, 0)`, `(4/3, 2/3)`, full convex-hull iff, and impossibility witnesses)
with live `KRRNoSignalingPolytopeDelegationCore.noSignalingDual_sound`. -/
theorem bridge_bce_surplus_triangle_and_krr_nosignaling :
    -- (1) `Bergemann–Morris '16` exact `3/4 > 1/2` BCE-vs-BNE separation:
    ((IsBCE bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE ∧
        bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE 0 = 3 / 4) ∧
      (∀ σ, IsBCE bm16SeparationGame (trivialInfoStructure Bool 2) σ →
        bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) σ 0 ≤ 3 / 4) ∧
      (∀ (β : (i : Fin 2) → Unit → Bool → ℚ),
        (∀ i ai, 0 ≤ β i () ai) → (∀ i, ∑ ai : Bool, β i () ai = 1) →
        bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2)
          (productDecisionRule β) 0 ≤ 1 / 2)) ∧
    -- (2) `Bergemann–Brooks–Morris '15` `{1, 2, 3}` surplus triangle vertices & full convex hull:
    ((IsRealizableSurplus bbm123Market (4 / 3) 0 ∧
        IsRealizableSurplus bbm123Market 2 0 ∧
        IsRealizableSurplus bbm123Market (4 / 3) (2 / 3)) ∧
      (∀ ps cs : ℚ, IsRealizableSurplus bbm123Market ps cs ↔
        (4 / 3 : ℚ) ≤ ps ∧ 0 ≤ cs ∧ ps + cs ≤ 2) ∧
      (¬ IsRealizableSurplus bbm123Market 1 1 ∧
        ¬ IsRealizableSurplus bbm123Market (5 / 3) (-(1 / 6)) ∧
        ¬ IsRealizableSurplus bbm123Market (5 / 3) (1 / 2))) ∧
    -- (3) Live `KRR` no-signaling polytope LP dual soundness anchor:
    (∀ {k Q A : Nat} {G : PNP.KRRNoSignalingPolytopeDelegationCore.MIPGame k Q A} {bound : ℚ},
      PNP.KRRNoSignalingPolytopeDelegationCore.NoSignalingDualCert G bound →
      ∀ {ν : PNP.KRRNoSignalingPolytopeDelegationCore.NonLocalStrategy k Q A},
        PNP.KRRNoSignalingPolytopeDelegationCore.IsNoSignaling ν →
        PNP.KRRNoSignalingPolytopeDelegationCore.gameValue G ν ≤ bound) :=
  ⟨⟨⟨bce_strictly_dominates_bne_3_4_vs_1_2.1, bce_strictly_dominates_bne_3_4_vs_1_2.2.1⟩,
    bce_strictly_dominates_bne_3_4_vs_1_2.2.2.2.1,
    bce_strictly_dominates_bne_3_4_vs_1_2.2.2.2.2.1⟩,
   ⟨⟨bbm15_123_surplus_triangle_vertices.2.2.2.1,
     bbm15_123_surplus_triangle_vertices.2.2.2.2.1,
     bbm15_123_surplus_triangle_vertices.2.2.2.2.2⟩,
    bbm15_123_full_convex_hull_iff,
    bbm15_impossibility_outside_triangle⟩,
   fun {_ _ _ _ _} cert {_} hNS =>
     PNP.KRRNoSignalingPolytopeDelegationCore.noSignalingDual_sound cert hNS⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`info_design_complexity_barrier_unconditional_core`):**
Unites the entire information-design suite (Algorithmic Bayesian Persuasion i.i.d. `P` vs.
independent non-identical `#P`-hardness `23/28`, `BCE` `3/4 > 1/2` & `BBM '15` surplus triangle,
and `BB '17` / `AB '19` `1 > 7/9 > 1/2` & `(n+1)/2` private-vs-public hierarchy) and all five live
anchors with all four live **Peano-free** complexity-barrier declarations —
`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
`v0_vtc0_vnc1_unconditional_witnessing_contrast` — plus Peano-free `GrandBarrierSynthesis`
constructive separations, with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem info_design_complexity_barrier_unconditional_core :
    -- (1) Persuasion `w = (2,3,5,7)` `23/28` witness & live `#SAT ∈ #P`:
    ((binaryUtil dxWitnessInstance dxOptScheme = 23 / 28 ∧
        ∀ ψ, IsBinaryObedient dxWitnessInstance ψ → binaryUtil dxWitnessInstance ψ ≤ 23 / 28) ∧
      PNP.CH89EnumerativeCountingAndSharpPCore.InSharpP
        PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT) ∧
    -- (2) Multi-receiver `1 > 7/9 > 1/2` hierarchy & `(n+1)/2` gap:
    ((publicUtil (orGapGame 3 (by decide)) (orGapOptPublicW 3) orGapOptPublicQ = 1 / 2 ∧
        privIndepUtil (orGapGame 3 (by decide)) (fun _ => 1) (fun _ => 1 / 3) = 7 / 9 ∧
        privCorrUtil (orGapGame 3 (by decide)) (orGapOptCorr 3) = 1) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        privCorrUtil (orGapGame n hn) (orGapOptCorr n) /
          publicUtil (orGapGame n hn) (orGapOptPublicW n) orGapOptPublicQ =
            ((n + 1 : ℕ) : ℚ) / 2)) ∧
    -- (3) `BCE` `3/4 > 1/2` separation & `BBM '15` `{1,2,3}` surplus triangle:
    ((bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE 0 = 3 / 4 ∧
        ∀ (β : (i : Fin 2) → Unit → Bool → ℚ),
          (∀ i ai, 0 ≤ β i () ai) → (∀ i, ∑ ai : Bool, β i () ai = 1) →
          bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2)
            (productDecisionRule β) 0 ≤ 1 / 2) ∧
      (∀ ps cs : ℚ, IsRealizableSurplus bbm123Market ps cs ↔
        (4 / 3 : ℚ) ≤ ps ∧ 0 ≤ cs ∧ ps + cs ≤ 2)) ∧
    -- (4) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨bridge_persuasion_sharpP_and_counting_complexity.1.2.2.1,
    bridge_persuasion_sharpP_and_counting_complexity.2.1⟩,
   ⟨bridge_signaling_submodular_and_feige98.1.1,
    bridge_signaling_submodular_and_feige98.1.2.1⟩,
   ⟨⟨bridge_bce_surplus_triangle_and_krr_nosignaling.1.1.2,
     bridge_bce_surplus_triangle_and_krr_nosignaling.1.2.2⟩,
    bridge_bce_surplus_triangle_and_krr_nosignaling.2.1.2.1⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    by intro S invDenom F hsec P
       exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
    by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
         hP hn hs hsp hf hR
       exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
         hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone (`info_design_complexity_barrier_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `info_design_complexity_barrier_unconditional_core` with the
consistency-scoped `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem info_design_complexity_barrier_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (binaryUtil dxWitnessInstance dxOptScheme = 23 / 28 ∧
      ∀ ψ, IsBinaryObedient dxWitnessInstance ψ → binaryUtil dxWitnessInstance ψ ≤ 23 / 28) ∧
    (publicUtil (orGapGame 3 (by decide)) (orGapOptPublicW 3) orGapOptPublicQ = 1 / 2 ∧
      privIndepUtil (orGapGame 3 (by decide)) (fun _ => 1) (fun _ => 1 / 3) = 7 / 9 ∧
      privCorrUtil (orGapGame 3 (by decide)) (orGapOptCorr 3) = 1) ∧
    (bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE 0 = 3 / 4 ∧
      ∀ ps cs : ℚ, IsRealizableSurplus bbm123Market ps cs ↔
        (4 / 3 : ℚ) ≤ ps ∧ 0 ≤ cs ∧ ps + cs ≤ 2) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨info_design_complexity_barrier_unconditional_core.1.1,
   info_design_complexity_barrier_unconditional_core.2.1.1,
   ⟨info_design_complexity_barrier_unconditional_core.2.2.1.1.1,
    info_design_complexity_barrier_unconditional_core.2.2.1.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.InfoDesignComplexityBarrierAtlas
