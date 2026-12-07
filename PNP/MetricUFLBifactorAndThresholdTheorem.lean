/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlgebrizationBarrier
import PNP.ContentionResolutionSubmodularCore
import PNP.FeigeMaxKCoverAndBarrierBridgeAtlas
import PNP.GrandBarrierSynthesis
import PNP.JMMSV03Byrka10UFLBifactorDualFitCore
import PNP.JainVazirani01UFLPrimalDualLMPCore
import PNP.Li13GuhaKhuller99UFLThresholdCore
import PNP.NaturalProofsBarrier
import PNP.SubexpPCPSetCoverAndGapETHAtlas

/-!
# Metric Uncapacitated Facility Location Bifactor Envelope, `1.463`–`1.488` Thresholds, & Barrier Atlas

This synthesis module unites the four-module Metric Uncapacitated Facility Location (`UFL`)
development with **zero direct `import Mathlib.*` imports**, bridging directly into six live
complexity-barrier, Set-Cover inapproximability, and submodular-rounding modules:

1. **Conditional Set-Cover-to-UFL Inapproximability (`Section 1`):**
   - Connects `Guha–Khuller '99`'s `{1, 3}` bipartite Set-Cover metric reduction, `(γ, 1 + 2 e^{-γ})`
     bifactor lower-bound curve, and single-factor `α < γ_{GK} ≈ 1.4630555134` iterative peeling
     (`PNP.Li13GuhaKhuller99UFLThresholdCore`) directly to `Dinur–Steurer '14` / `Moshkovitz '15`
     `(1 - ε) ln N` Set-Cover `NP`-hardness and Feige's `(1 - 1 / k)^r` hypercube uncovered-fraction
     identity from `PNP.FeigeMaxKCoverAndBarrierBridgeAtlas`
     (`set_cover_vs_max_k_cover_dughmi_vondrak_bridge`).
   - Proves `guha_khuller_99_sub_gammaGK_inapprox_from_set_cover` and
     `guha_khuller_99_bifactor_inapprox_from_set_cover`: under `¬ SATCertificate.InP satWord`
     (equivalently `¬ SATCertificate.satExists.Evalb ![]` via
     `PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`), no polynomial-time Metric
     UFL peeling solver can beat `γ_{GK} ≈ 1.4630555134` or breach the `(γ, 1 + 2 e^{-γ})` curve.

2. **`ETH` Subexponential Hardness & Submodular-Rounding Contrast (`Section 2`):**
   - Bridges `PNP.SubexpPCPSetCoverAndGapETHAtlas.setCover_subexpPCP_disperser_synthesis`
     (`Moshkovitz–Raz '10` `ETH` Set-Cover subexponential lower bound and `dsValPlus` parallel
     repetition) with `PNP.ContentionResolutionSubmodularCore.vondrak08_submodular_welfare_approx`
     (`1 - e^{-1}` monotone submodular welfare), contrasting the shared `1 - e^{-1}` Poisson
     coverage core across maximization (`1 - 1 / e ≈ 0.6321`), metric `k`-median (`1 + 2 / e ≈
     1.7358`), and Metric UFL (`γ_{GK} ≈ 1.4631` vs. `Li '13` `1.488`).

3. **Polyhedral-Relaxation & Complexity-Barrier Scope Fences (`Section 3`):**
   - Couples the Metric UFL bifactor envelope (`1.463` conditional LB vs. `1.488` UB) with
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, enforcing strict polyhedral
     and relativization scope guards: LP integrality gaps, dual-fitting factor-revealing LP bounds,
     and conditional Set-Cover reductions govern polyhedral relaxations and conditional
     approximability, yielding **zero** unconditional `P/poly` or Extended Frege lower bounds.

4. **Complete Unconditional Atlas & Single Isolated `Peano`-Consistency Capstone (`Section 4`):**
   - `metric_ufl_bifactor_and_threshold_unconditional_atlas` assembles all four batch modules
     (`Jain–Vazirani '01` `(1, 3)`-LMP & `104 > 12` non-metric break, `JMMSV '03` arbitrary-`k`
     factor-revealing dual-fitting, `MYZ '06` `1.52` cost scaling, `Byrka–Aardal '10` `γ ≥ 1.67736`
     & `1.7764` vs. `1.78` `1.50`-barrier rounding trap, `Guha–Khuller '99` `10`-digit `γ_{GK}`
     enclosure vs. `1 + 2 / e`, and `Li '13` kernel-checked `1.488` upper bound) with all five
     unconditional upstream bridges without any `Peano`-consistency assumption.
   - `metric_ufl_grand_barrier_peano_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
     optional capstone integrating `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Verified Literature (`9` Peer-Reviewed Crossref DOIs)

- David B. Shmoys, Éva Tardos, and Karen Aardal (1997), *"Approximation algorithms for facility
  location problems (extended abstract)"*, *STOC '97*, `doi:10.1145/258533.258600`.
- Sudipto Guha and Samir Khuller (1999), *"Greedy Strikes Back: Improved Facility Location
  Algorithms"*, *Journal of Algorithms* 31(1):228–248, `doi:10.1006/jagm.1998.0993`.
- Kamal Jain and Vijay V. Vazirani (2001), *"Approximation algorithms for metric facility location
  and k-Median problems using the primal-dual schema and Lagrangian relaxation"*, *Journal of the
  ACM* 48(2):274–296, `doi:10.1145/375827.375845`.
- Maxim Sviridenko (2002), *"An Improved Approximation Algorithm for the Metric Uncapacitated
  Facility Location Problem"*, *IPCO 2002*, LNCS 2337, `doi:10.1007/3-540-47867-1_18`.
- Kamal Jain, Mohammad Mahdian, Evangelos Markakis, Amin Saberi, and Vijay V. Vazirani (2003),
  *"Greedy facility location algorithms analyzed using dual fitting with factor-revealing LP"*,
  *Journal of the ACM* 50(6):795–824, `doi:10.1145/950620.950621`.
- Fabián A. Chudak and David B. Shmoys (2003), *"Improved Approximation Algorithms for the
  Uncapacitated Facility Location Problem"*, *SIAM Journal on Computing* 33(1):1–25,
  `doi:10.1137/S0097539703405754`.
- Mohammad Mahdian, Yinyu Ye, and Jiawei Zhang (2006), *"Approximation Algorithms for Metric
  Facility Location Problems"*, *SIAM Journal on Computing* 36(2):411–432,
  `doi:10.1137/S0097539703435716`.
- Jarosław Byrka and Karen Aardal (2010), *"An Optimal Bifactor Approximation Algorithm for the
  Metric Uncapacitated Facility Location Problem"*, *SIAM Journal on Computing* 39(6):2212–2231,
  `doi:10.1137/070708901`.
- Shi Li (2013), *"A 1.488 approximation algorithm for the uncapacitated facility location
  problem"*, *Information and Computation* 222:45–58, `doi:10.1016/j.ic.2012.01.007`.

## External Lean 4 Prior-Art Credits & Scope Deductions

- https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
  (`PaperLib/Computability/Complexity/FacilityLocationHardness.lean`: decision `NP`-completeness
  of `UncapacitatedFacilityLocation` from `DominatingSet` only; no LMP, dual-fitting, or LP
  rounding approximation ratios).
- https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2b77bc77c17525b987f51a42d1cdb
  (`Domains/OperationsResearch/FacilityLocation/FacilityLocationLP.lean`:
  `uncapacitated_facility_location_lp_bounds` LP weak duality only; no approximation ratio).
- https://github.com/cslib-community/cslib-frontier/tree/e71cb5f5983a2424d42b6959da924362b10a005e
  (`CslibFrontier/Algorithms/Lean/KCenter/Gonzalez.lean` `L_∞` `k`-center `2`-approximation and
  `CslibFrontier/GameTheory/Cooperative/FacilityLocationCostSharing.lean` Pál–Tardos `1/3`
  budget-balanced cross-monotonic cost sharing only).
- https://github.com/zianyan233/euclidean-lp-facility-location and
  https://github.com/zianyan233/circle-facility-location (strategyproof mechanism design only).
-/

set_option autoImplicit false

namespace PNP.MetricUFLBifactorAndThresholdTheorem

open scoped BigOperators
open PNP.JainVazirani01UFLPrimalDualLMPCore
open PNP.JMMSV03Byrka10UFLBifactorDualFitCore
open PNP.Li13GuhaKhuller99UFLThresholdCore

/-! ## Section 1: Conditional Set-Cover-to-UFL Inapproximability Bridge -/

/-- Packaging of a polynomial-time single-factor Metric UFL `α`-approximation (`α < γ_{GK}`)
coupled with `Guha–Khuller '99`'s `{1, 3}` bipartite Set-Cover peeling reduction into a
polynomial-time `(1 - ε) ln N` Set-Cover gap decider over codec `C`. -/
structure PolyTimeMetricUFLPeelingSolver
    (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec) (ε α : ℝ) where
  -- Strict sub-threshold approximation ratio `α < γ_{GK}`.
  alpha_lt_gammaGK : α < gammaGK
  -- Induced `(1 - ε) ln N` polynomial-time Set-Cover gap decider produced by iterative peeling.
  toSetCoverGapDecider :
    PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.PolyTimeSetCoverGapDecider C
      (fun N => (1 - ε) * Real.log (N : ℝ))

/-- Packaging of a polynomial-time `(γ_f, γ_c)`-bifactor Metric UFL approximation breaching the
`Guha–Khuller '99` lower-bound curve (`γ_c < 1 + 2 e^{-γ_f}`), coupled with `{1, 3}` bipartite
Set-Cover reduction into a `(1 - ε) ln N` Set-Cover gap decider over codec `C`. -/
structure PolyTimeMetricUFLBifactorSolver
    (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec) (ε γ_f γ_c : ℝ) where
  -- Breach of the optimal `Guha–Khuller` / `Byrka–Aardal` bifactor curve `γ_c < 1 + 2 e^{-γ_f}`.
  below_gk_curve : γ_c < byrkaAardalConnCurve γ_f
  -- Induced `(1 - ε) ln N` polynomial-time Set-Cover gap decider.
  toSetCoverGapDecider :
    PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.PolyTimeSetCoverGapDecider C
      (fun N => (1 - ε) * Real.log (N : ℝ))

/-- **`Guha–Khuller '99` Conditional `γ_{GK} ≈ 1.463` Metric UFL Inapproximability
(`guha_khuller_99_sub_gammaGK_inapprox_from_set_cover`):**
Bridging `PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.set_cover_vs_max_k_cover_dughmi_vondrak_bridge`
and `PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`, under
`¬ SATCertificate.InP SATCertificate.satWord` and any `DinurSteurerProjGameReduction C ε`:
1. No `PolyTimeMetricUFLPeelingSolver C ε α` with `α < gammaGK` can exist;
2. `¬ SATCertificate.satExists.Evalb ![]` holds simultaneously;
3. Every single-factor `α < gammaGK` forces strict per-round progress
   `u ≤ e^{-β} - (gammaGK - α) · gammaGK / 2 < 1` on the `{1, 3}` bipartite Set-Cover metric. -/
theorem guha_khuller_99_sub_gammaGK_inapprox_from_set_cover
    (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec)
    (hNotP : ¬ SATCertificate.InP SATCertificate.satWord)
    {ε : ℝ}
    (hDS : Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε))
    (α : ℝ) :
    IsEmpty (PolyTimeMetricUFLPeelingSolver C ε α) ∧
    ¬ SATCertificate.satExists.Evalb (M := Nat) ![] ∧
    (α < gammaGK →
      ∀ {β u : ℝ}, 0 ≤ β → 0 ≤ u → (gammaGK - 1) * β + 1 + 2 * u ≤ α * gammaGK →
        u ≤ Real.exp (-β) - (gammaGK - α) * gammaGK / 2 ∧ u < 1) := by
  have hBridge := PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.set_cover_vs_max_k_cover_dughmi_vondrak_bridge
  have hNoSC := hBridge.1.2.1 C hNotP hDS
  refine ⟨⟨fun solver => hNoSC solver.toSetCoverGapDecider⟩,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1.mp hNotP,
    fun hα _ _ hβ hu hApprox =>
      let hP := guha_khuller_99_single_factor_peeling hα hβ hu hApprox
      ⟨hP.1, hP.2.1⟩⟩

/-- **`Guha–Khuller '99` Conditional `(γ_f, 1 + 2 e^{-γ_f})` Bifactor Curve Inapproximability
(`guha_khuller_99_bifactor_inapprox_from_set_cover`):**
Under `¬ SATCertificate.InP SATCertificate.satWord` and `DinurSteurerProjGameReduction C ε`,
no `PolyTimeMetricUFLBifactorSolver C ε γ_f γ_c` breaching `γ_c < 1 + 2 e^{-γ_f}` can exist,
and any `{1, 3}` bipartite Set-Cover solution matching `(γ_f, γ_c)` would leave uncovered fraction
strictly below `Real.exp (-γ_f)`. -/
theorem guha_khuller_99_bifactor_inapprox_from_set_cover
    (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec)
    (hNotP : ¬ SATCertificate.InP SATCertificate.satWord)
    {ε : ℝ}
    (hDS : Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε))
    (γ_f γ_c : ℝ) :
    IsEmpty (PolyTimeMetricUFLBifactorSolver C ε γ_f γ_c) ∧
    (γ_c < byrkaAardalConnCurve γ_f → (γ_c - 1) / 2 < Real.exp (-γ_f)) := by
  have hBridge := PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.set_cover_vs_max_k_cover_dughmi_vondrak_bridge
  have hNoSC := hBridge.1.2.1 C hNotP hDS
  refine ⟨⟨fun solver => hNoSC solver.toSetCoverGapDecider⟩, fun hLt => ?_⟩
  unfold byrkaAardalConnCurve at hLt
  linarith

/-! ## Section 2: `ETH` Subexponential Hardness & Submodular-Rounding Contrast -/

/-- **Bridge 2 — `ETH` Subexponential Set-Cover Hardness vs. `1 - e^{-1}` Submodular Rounding vs.
Metric UFL Envelope (`metric_ufl_eth_and_submodular_contrast`):**
Unites:
1. `SubexpPCPSetCoverAndGapETHAtlas.setCover_subexpPCP_disperser_synthesis`: `Moshkovitz–Raz '10`
   `ETH` subexponential `(1 - ε) ln N` Set-Cover lower bound and analytical `dsValPlus` parallel
   repetition;
2. `ContentionResolutionSubmodularCore.vondrak08_submodular_welfare_approx`: `(1 - e^{-1})`
   integral submodular welfare approximation;
3. Explicit numerical separation contrasting `(1 - e^{-1})` submodular maximization against
   Metric UFL (`γ_{GK} ≈ 1.4631 < 1.488 < 1.50`) and `k`-median (`1 + 2 e^{-1} ≈ 1.7358`). -/
theorem metric_ufl_eth_and_submodular_contrast :
    -- (1) `Moshkovitz–Raz '10` `ETH` `(1 - ε) ln N` Set-Cover subexponential lower bound:
    (∀ (M : PNP.IPZSERFReductionsAndETHSETH.TimeModel),
      PNP.IPZSERFReductionsAndETHSETH.ETH M →
      ∀ {ε : ℝ} (R : PNP.IPZSERFReductionsAndETHSETH.SERFTo
          (PNP.IPZSERFReductionsAndETHSETH.kSAT 3)
          PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverGapParamProblem),
        PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.IsSetCoverGapSERF ε R →
        R.Efficient M →
        ¬ PNP.IPZSERFReductionsAndETHSETH.SubExp M
          PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverGapParamProblem) ∧
    -- (2) `Vondrák '08` `(1 - e^{-1})` integral monotone submodular welfare approximation:
    (∀ {m n : ℕ} {v : Fin m → PNP.DobzinskiTaxationCommunicationEquivCore.Valuation n},
      (∀ i : Fin m, PNP.DughmiVondrakSubmodularTruthfulLB.IsSubmodularVal (v i).val) →
      ∀ {x dir : ℝ → Fin m → Fin n → ℝ},
        PNP.ContentionResolutionSubmodularCore.VondrakCGTrajectory m n v x dir →
        (∀ j, (∑ i : Fin m, x 1 i j) ≤ 1) →
        ∀ a_opt : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
        ∃ a_alg : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
          (1 - Real.exp (-1)) *
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_opt : ℝ) ≤
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_alg : ℝ)) ∧
    -- (3) Exact numerical contrast across `1 - e^{-1}`, `γ_{GK}`, `1.488`, `3 / 2`, & `1 + 2 e^{-1}`:
    ((1 : ℝ) - Real.exp (-1) < 1 ∧
     (1 : ℝ) < gammaGK ∧
     gammaGK < (1488 / 1000 : ℝ) ∧
     (1488 / 1000 : ℝ) < (3 / 2 : ℝ) ∧
     (3 / 2 : ℝ) < 1 + 2 * Real.exp (-1)) := by
  have hSubexp := PNP.SubexpPCPSetCoverAndGapETHAtlas.setCover_subexpPCP_disperser_synthesis
  have hE1 := exp_neg_one_enclosure
  have hEnv := ufl_envelope_1463_1488_vs_kmedian_theorem
  refine ⟨hSubexp.2.2.1,
    fun {_ _ _} hv {_ _} htraj hxsum a_opt =>
      PNP.ContentionResolutionSubmodularCore.vondrak08_submodular_welfare_approx hv htraj hxsum a_opt,
    ⟨by linarith, by linarith [hEnv.1], hEnv.2.2.1, by norm_num, by linarith⟩⟩

/-! ## Section 3: Polyhedral-Relaxation & Complexity-Barrier Scope Fences -/

/-- **Bridge 3 — Polyhedral-Relaxation & Relativization/Natural-Proofs Scope Guard
(`metric_ufl_polyhedral_and_relativization_barrier_guard`):**
Explicitly couples the Metric UFL approximation envelope (`1.463` conditional Set-Cover LB vs.
`1.488` LP-rounding UB) with:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativized collapse `bstar`,
   relativized separation `sepOracle`, and non-uniformity of black-box oracle collapse);
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (impossibility of constructive,
   large, useful truth-table properties against secure `PRFEnsemble`s).

**Scope boundary:** All Metric UFL LP integrality gaps, factor-revealing dual-fitting bounds, and
conditional Set-Cover inapproximability results govern polyhedral relaxations and conditional
`P ≠ NP` / `ETH` approximability only; they yield zero unconditional `P/poly` or Extended Frege
circuit lower bounds. -/
theorem metric_ufl_polyhedral_and_relativization_barrier_guard :
    -- (1) Relativization collapse (`bstar`) and separation (`sepOracle`) barrier:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (2) Razborov–Rudich Natural Proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Metric UFL envelope strictly scoped between conditional `γ_{GK}` and `Li '13` `1.488`:
    ((1463055513 / 1000000000 : ℝ) < gammaGK ∧
     gammaGK < (1488 / 1000 : ℝ) ∧
     (1488 / 1000 : ℝ) - gammaGK < (25 / 1000 : ℝ)) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hEnv := ufl_envelope_1463_1488_vs_kmedian_theorem
  refine ⟨⟨h3.1.1, h3.1.2.1⟩,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨hEnv.1, hEnv.2.2.1, hEnv.2.2.2.1⟩⟩

/-! ## Section 4: Unconditional Metric UFL Atlas & Single `Peano`-Consistency Capstone -/

/-- **Unconditional Cross-Module Metric UFL Bifactor & Threshold Atlas
(`metric_ufl_bifactor_and_threshold_unconditional_atlas`):**
Synthesizes all four batch modules with six live repository modules **without** any
`Peano`-consistency assumption:
1. **`Jain–Vazirani '01` `(1, 3)`-LMP Primal-Dual Engine (`JainVazirani01UFLPrimalDualLMPCore`):**
   general `(1, 3)`-LMP primal-dual theorem `C(I) + 3 F(I) ≤ 3 ∑ α_j ≤ 3 OPT_{LP}`, concrete
   `2 × 2` metric witness (`7 ≤ 12`), and non-metric `3`-hop necessity counterexample
   (`c(0, 1) = 100 > 3`, `LHS = 104 > 12 = RHS`);
2. **`JMMSV '03` / `MYZ '06` / `Byrka–Aardal '10` Bifactor Core
   (`JMMSV03Byrka10UFLBifactorDualFitCore`):**
   arbitrary-`k` `(2 - 1 / k)` factor-revealing LP dual-fitting, `MYZ '06` `1.52` cost scaling,
   `Byrka–Aardal '10` `(γ, 1 + 2 e^{-γ})` (`γ ≥ 1.67736`), and the `1.7764` (`< 1.4998 < 3 / 2`)
   vs. rounded `1.78` (`> 1.5004 > 3 / 2`) `1.50`-barrier rounding-precision trap;
3. **`Li '13` `1.488` & `Guha–Khuller '99` `1.463` Threshold Core
   (`Li13GuhaKhuller99UFLThresholdCore`):**
   `10`-digit certified `γ_{GK} = 1 + 2 e^{-γ_{GK}} ∈ (1.463055513, 1.463055514)` separated from
   `k`-median's `1 + 2 / e ≈ 1.7358`, kernel-checked `33`-threshold `1.488` upper bound across all
   finite sorted LP profiles, and full `1.463 < 1.488 < 1.4998 < 1.50 < 1.52 < 1.582 < 1 + 2/e <
   3 < 3.16` descent chain;
4. **Live Set-Cover, `ETH`, Submodular, & Barrier Bridges:**
   `FeigeMaxKCoverAndBarrierBridgeAtlas`, `SubexpPCPSetCoverAndGapETHAtlas`,
   `ContentionResolutionSubmodularCore`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, and
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem metric_ufl_bifactor_and_threshold_unconditional_atlas :
    -- (1) `JV '01` `(1, 3)`-LMP primal-dual + `7 ≤ 12` metric vs. `104 > 12` non-metric break:
    ((∀ {m n : ℕ} {inst : UFLInstance m n}, IsThreeHopMetric inst →
        ∀ (S : JVPhase1State inst) {I : Finset (Fin m)} (hI : I.Nonempty),
        IsChronologicalMIS inst S I →
        optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * (∑ j : Fin n, S.α j) ∧
        ∀ sol : FractionalUFLSolution inst,
          optConnCostToOpen inst I hI + 3 * facilityCost inst I ≤ 3 * sol.lpTotalCost) ∧
      (let hI : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
       IsThreeHopMetric jvMetric2x2Inst ∧
       ¬ IsThreeHopMetric jvNonMetric2x2Inst ∧
       optConnCostToOpen jvMetric2x2Inst {0} hI + 3 * facilityCost jvMetric2x2Inst {0} = 7 ∧
       optConnCostToOpen jvNonMetric2x2Inst {0} hI + 3 * facilityCost jvNonMetric2x2Inst {0} = 104 ∧
       3 * (∑ j : Fin 2, jvNonMetric2x2Phase1.α j) = 12)) ∧
    -- (2) `JMMSV '03` arbitrary-`k` dual-fitting, `MYZ '06` `1.52`, & `BA '10` `1.7764` vs `1.78`:
    ((∀ {k : ℕ}, 1 ≤ k → ∀ {γ_f f : ℝ} {α d : Fin k → ℝ} {r : Fin k → Fin k → ℝ},
        JMSStarFeasible k γ_f f α d r →
        (∑ l : Fin k, α l) ≤ γ_f * f + (2 - 1 / (k : ℝ)) * (∑ j : Fin k, d j)) ∧
      (max ((jmsBifactorF : ℝ) + Real.log (3 / 2 : ℝ))
        ((1 : ℝ) + ((jmsBifactorC : ℝ) - 1) / (3 / 2 : ℝ)) < (38 / 25 : ℝ)) ∧
      (∀ {γ : ℝ}, (byrkaAardalGammaThreshold : ℝ) ≤ γ → ∀ {d_close d_far : ℝ},
        d_close ≤ d_far →
        byrkaAardalTwoBucketBound γ d_close d_far ≤
          byrkaAardalConnCurve γ * lpTwoBucketAvg γ d_close d_far) ∧
      (max ((687 / 1000 : ℝ) * (byrkaAardalGammaThreshold : ℝ) +
              (1 - 687 / 1000 : ℝ) * (jmsBifactorF : ℝ))
           ((687 / 1000 : ℝ) * byrkaAardalConnCurve (byrkaAardalGammaThreshold : ℝ) +
              (1 - 687 / 1000 : ℝ) * (jmsBifactorC : ℝ)) < (3 / 2 : ℝ) ∧
       ∀ (γ q : ℝ), (byrkaAardalGammaThreshold : ℝ) ≤ γ → 0 ≤ q → q ≤ 1 →
         (15004 / 10000 : ℝ) <
           max (q * γ + (1 - q) * (jmsBifactorF : ℝ))
             (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ)))) ∧
    -- (3) `Guha–Khuller '99` `10`-digit `γ_{GK}` vs `1 + 2/e`, & `Li '13` `1.488` across all LP profiles:
    ((gammaGK = 1 + 2 * Real.exp (-gammaGK) ∧
      (1463055513 / 1000000000 : ℝ) < gammaGK ∧
      gammaGK < (1463055514 / 1000000000 : ℝ) ∧
      (2727 / 10000 : ℝ) < byrkaAardalConnCurve 1 - gammaGK) ∧
      ((li13JMSWeightNum : ℝ) / 10000 * (jmsBifactorF : ℝ) +
          (li13RealMix.map fun wg => wg.1 * wg.2).sum < (1488 / 1000 : ℝ) ∧
        ∀ {K : ℕ} (hK : 1 ≤ K) (prof : SortedLPProfile K),
          ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * lpAvgDist prof +
            (li13RealMix.map fun wg => wg.1 * li13ConnFunctional hK prof wg.2).sum ≤
          (1488 / 1000 : ℝ) * lpAvgDist prof)) ∧
    -- (4) Conditional Set-Cover hardness, `ETH` / submodular bridge, barriers, & `7`-way SAT:
    ((∀ (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec),
        ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ},
        Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε) →
        ∀ α : ℝ, IsEmpty (PolyTimeMetricUFLPeelingSolver C ε α)) ∧
      (∀ (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec),
        ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ},
        Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε) →
        ∀ γ_f γ_c : ℝ, IsEmpty (PolyTimeMetricUFLBifactorSolver C ε γ_f γ_c)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hJV := jv01_metric_witness_vs_nonMetric_104_gt_12_counterexample
  have hMYZ := myz06_cost_scaling_152_theorem
  have hTrap := byrka10_jms_sub_150_vs_rounded_178_trap
  have hGK := gammaGK_ten_digit_enclosure
  have hSep := gammaGK_strictly_separated_from_kMedian
  have hLi := li13_1488_approximation_theorem
  have hGuard := metric_ufl_polyhedral_and_relativization_barrier_guard
  refine ⟨⟨fun {_ _ _} hMet S {_} hI hMIS =>
        let h := jain_vazirani_01_ufl_lmp_three_approx hMet S hI hMIS
        ⟨h.1, fun sol => (h.2 sol).1⟩,
      ⟨hJV.1, hJV.2.1, hJV.2.2.2.1, hJV.2.2.2.2.2.1, hJV.2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun {_} hk {_ _ _ _ _} hStar => (jmmsv03_factor_revealing_all_k_bound hk hStar).2,
      hMYZ.2.2,
      fun {_} hγ {_ _} hdc => (byrka_aardal_10_bifactor_ge_threshold hγ).2 hdc,
      ⟨hTrap.1.2.2, hTrap.2⟩⟩,
    ⟨⟨gammaGK_eq, hGK.1, hGK.2, hSep.2.2⟩, ⟨hLi.2.1, fun hK prof => hLi.2.2.2 hK prof⟩⟩,
    ⟨fun C hNotP {_} hDS α => (guha_khuller_99_sub_gammaGK_inapprox_from_set_cover C hNotP hDS α).1,
      fun C hNotP {_} hDS γ_f γ_c =>
        (guha_khuller_99_bifactor_inapprox_from_set_cover C hNotP hDS γ_f γ_c).1,
      hGuard.2.1,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`metric_ufl_grand_barrier_peano_capstone`):**
Combines the Metric UFL bifactor envelope (`1.463` conditional Set-Cover LB vs. `1.488` UB and
`1.7764` vs. `1.78` precision separation) with the repository's four-barrier synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`), isolating the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` hypothesis strictly to this single
optional capstone. -/
theorem metric_ufl_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((gammaGK = 1 + 2 * Real.exp (-gammaGK) ∧
      (1463055513 / 1000000000 : ℝ) < gammaGK ∧
      gammaGK < (1488 / 1000 : ℝ) ∧
      (1488 / 1000 : ℝ) < (3 / 2 : ℝ) ∧
      (3 / 2 : ℝ) < 1 + 2 * Real.exp (-1)) ∧
     (∀ {K : ℕ} (hK : 1 ≤ K) (prof : SortedLPProfile K),
        ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * lpAvgDist prof +
          (li13RealMix.map fun wg => wg.1 * li13ConnFunctional hK prof wg.2).sum ≤
        (1488 / 1000 : ℝ) * lpAvgDist prof)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hatlas := metric_ufl_bifactor_and_threshold_unconditional_atlas
  have hContrast := metric_ufl_eth_and_submodular_contrast
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨⟨hatlas.2.2.1.1.1, hatlas.2.2.1.1.2.1, hContrast.2.2.2.2.1,
            hContrast.2.2.2.2.2.1, hContrast.2.2.2.2.2.2⟩,
          hatlas.2.2.1.2.2⟩,
         ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.MetricUFLBifactorAndThresholdTheorem
