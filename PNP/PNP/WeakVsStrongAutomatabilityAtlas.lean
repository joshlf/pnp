/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakAutomatabilityAndReflectionCore
import PNP.Res2ProvesResolutionReflection
import PNP.AtseriasBonetWeakAutomEquivalence
import PNP.ProofAutomatabilityAlgorithmsAtlas
import PNP.BonetPitassiRazFregeBarrier

/-!
# Weak versus Strong Automatability Atlas across Resolution, `Res(k)`, `AC⁰`-Frege, and Frege

Synthesizes the positive proof-search algorithms, strong-automatability `NP`-hardness barriers,
the Atserias–Bonet (*ICALP 2002* / *Information and Computation* 2004) weak-automatability
characterization, and the Bonet–Pitassi–Raz / Krajíček–Pudlák cryptographic non-interpolation
barriers across the propositional proof-complexity hierarchy:

1. **Positive Algorithmic Frontier (`Section 1`):**
   - Beame–Pitassi quasi-polynomial `TreeRes` automation (`treeRes_quasipoly_automation`) and
     Ben-Sasson–Wigderson subexponential `DAGRes` automation (`dagRes_subexp_automation`).
   - Unconditional polynomial feasible interpolation for `DAGRes` and `Res(1)`
     (`res1_unconditional_feasible_interpolation`).
2. **Strong `NP`-Hardness vs. Weak Collapse (`Section 2`):**
   - Automating `DAGRes` or any `Res(k)` (`k ≥ 1`)—even boundedly—implies `SAT ∈ P`
     (`strong_vs_weak_automatability_dagRes_dichotomy`).
   - Although the constant-width simulation hierarchy `Res(k) ⊊_p Res(k + 1)` is strict for every
     `k ≥ 1`, weak automatability collapses the entire ladder onto `DAGRes` and `Res(2)` feasible
     interpolation (`resK_hierarchy_strong_hard_but_weak_collapses`).
3. **Conditional Non-Interpolation & Cryptographic Barriers (`Section 3`):**
   - Hard disjoint `NP`-pairs or circuit-hiding cryptographic commitments polynomially refuted in
     any `Res(k)` (`k ≥ 2`) block `AdmitsPolyFeasibleInterpolation (resKSystem 2)`, collapse
     `WeaklyAutomatable dagResSystem` and `WeaklyAutomatable (resKSystem m)` for every `m ≥ 1`,
     and rule out `AC⁰`-Frege feasible interpolation (`hard_disjoint_pair_resK_blocks_weak_automatability`).
   - Connects directly to Diffie–Hellman / PRF barriers for tree-like, DAG, and `NC¹`-Frege
     (`BonetPitassiRazFregeBarrier`) and Extended Frege (`EFAutomatabilityBarrier`).
4. **Grand Atlas (`Section 4`):** `weak_vs_strong_automatability_grand_atlas`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakVsStrongAutomatabilityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (CNF)
open PNP.BoundedDepthFregeAndInterpolation
  (CNFProofSystem dagResSystem AdmitsFeasibleInterpolation AdmitsPolyFeasibleInterpolation
    DisjointNPVerifierPair SuperPolyDisjointPairHard CryptoCommitmentPair
    hard_disjoint_pair_blocks_feasible_interpolation
    prf_or_hard_disjoint_pair_blocks_feasible_interpolation)
open PNP.CanonicalPairsInterpolationBridge (dagRes_admitsPolyFeasibleInterpolation)
open PNP.BussFregePHP (PSimulates)
open PNP.ResKCoreAndHierarchy
  (resKSystem res1_p_equiv_dagRes dagRes_p_simulates_res1 resK_p_simulates_le
    resK_p_simulates_in_ac0Frege)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.ResKSwitchingAndSeparations (resK_strictly_p_dominated_by_succ
  resK_strictly_p_dominated_by_ac0Frege)
open PNP.ProofAutomatabilityAlgorithmsAtlas
  (treeRes_quasipoly_automation dagRes_subexp_automation automatability_np_hardness_wall
    semialgebraic_and_cryptographic_barriers)
open PNP.BonetPitassiRazFregeBarrier
  (DiffieHellmanBitHardness DiffieHellmanBitComputableInPPoly
    bonet_pitassi_raz_frege_non_interpolation_barrier
    bonet_pitassi_raz_treeFrege_non_interpolation_barrier
    bonet_pitassi_raz_nc1_frege_non_interpolation_barrier)
open PNP.FregeTreeAndLogDepth
  (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.WeakAutomatabilityAndReflectionCore
  (ProvesReflectionPoly feasibleInterpolation_of_weaklyAutomatable_resK
    feasibleInterpolation_of_pSimulates_resK)
open PNP.Res2ProvesResolutionReflection
  (resKReflectionSplit resKSucc_proves_resK_reflection_poly resKReflSplit resKReflSplit_unsat
    dagResReflectionSplit res2_proves_dagRes_reflection_poly dagResReflSplitCNF
    dagResReflSplitCNF_unsat)
open PNP.AtseriasBonetWeakAutomEquivalence
  (weaklyAutomatable_resK_iff_dagRes dagRes_weakly_automatable_iff_res2_feasible_interpolation
    res2_feasible_interp_iff_all_resK_weaklyAutomatable_and_feasible_interp
    ac0Frege_feasible_interp_implies_all_resK_weaklyAutomatable)

/-- Non-uniform circuit weak automatability for a `CNFProofSystem`. -/
abbrev WeaklyAutomatableCNF := PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable

/-! ## Section 1: Positive Algorithms and the `Res(1)` Feasible-Interpolation Frontier -/

section PositiveFrontier

/-- **Sharp `k = 1` interpolation frontier:** both general DAG Resolution and `Res(1)`
unconditionally admit polynomial feasible interpolation (`Res(1)` via `dagRes_p_simulates_res1`
and `feasibleInterpolation_of_pSimulates_resK`). -/
theorem res1_unconditional_feasible_interpolation :
    AdmitsPolyFeasibleInterpolation dagResSystem ∧
    AdmitsPolyFeasibleInterpolation (resKSystem 1) :=
  ⟨dagRes_admitsPolyFeasibleInterpolation,
   feasibleInterpolation_of_pSimulates_resK 1 dagRes_admitsPolyFeasibleInterpolation
     dagRes_p_simulates_res1⟩

/-- **Positive search and interpolation frontier:** unites Beame–Pitassi quasi-polynomial
`TreeRes` search, Ben-Sasson–Wigderson subexponential `DAGRes` search, and unconditional
polynomial feasible interpolation at the base level `DAGRes ≡_p Res(1)`. -/
theorem positive_automatability_and_base_interpolation :
    (∀ {n : Nat} (F : CNF n) (t : PNP.PigeonholeTreeResolution.TreeResProof F),
      ∃ π : PNP.PigeonholeTreeResolution.TreeResProof F,
        PNP.TreeResBeamePitassiAutomator.beamePitassiAutomate F (Nat.clog 2 t.tree.size) = some π ∧
        π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
        PNP.TreeResBeamePitassiAutomator.beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
          (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1)) ∧
    (∀ {n : Nat} (F : CNF n) (π : PNP.DAGResolutionWidthSize.DAGResProof F),
      let wStar := min (PNP.DAGResolutionWidthSize.cnfWidth F +
        Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
      ∃ π' : PNP.DAGResolutionWidthSize.DAGResProof F,
        PNP.BSWWidthBoundedResAutomator.bswWidthAutomate F wStar = some π' ∧
        π'.width ≤ wStar ∧
        π'.size ≤ (2 * n + 1) ^ (wStar + 1) ∧
        PNP.BSWWidthBoundedResAutomator.bswWidthAutomateSteps F wStar ≤
          (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4)) ∧
    AdmitsPolyFeasibleInterpolation dagResSystem ∧
    AdmitsPolyFeasibleInterpolation (resKSystem 1) :=
  ⟨fun F t => treeRes_quasipoly_automation F t,
   fun F π => dagRes_subexp_automation F π,
   res1_unconditional_feasible_interpolation.1,
   res1_unconditional_feasible_interpolation.2⟩

end PositiveFrontier

/-! ## Section 2: Strong `NP`-Hardness versus Weak Collapse across `Res(k)` -/

section StrongVsWeakDichotomy

/-- **Strong vs. weak automatability dichotomy for `DAGRes` and `Res(k)`:**
1. **Strong automatability is `NP`-hard** for `DAGRes` and for every `Res(k)` (`k ≥ 1`), even
   under bounded proof-size promises (`Automatable` / `BoundedAutomatable` implies `SAT ∈ P`).
2. **Weak automatability collapses** across all constant-width `Res(k)` (`k ≥ 1`) onto `DAGRes`
   and is equivalent to polynomial feasible interpolation for `Res(2)`. -/
theorem strong_vs_weak_automatability_dagRes_dichotomy :
    (PNP.ProofAutomatabilityCore.Automatable PNP.DAGResolutionVerifier.dagResVerifier →
      SATCertificate.InP SATCertificate.satWord) ∧
    (∀ k : Nat, 1 ≤ k →
      (PNP.ProofAutomatabilityCore.Automatable (PNP.ResKVerifierCore.resKVerifier k) →
        SATCertificate.InP SATCertificate.satWord) ∧
      (PNP.ProofAutomatabilityCore.BoundedAutomatable (PNP.ResKVerifierCore.resKVerifier k) →
        SATCertificate.InP SATCertificate.satWord)) ∧
    (WeaklyAutomatableCNF dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)) ∧
    (∀ k : Nat, 1 ≤ k → (WeaklyAutomatableCNF (resKSystem k) ↔ WeaklyAutomatableCNF dagResSystem)) :=
  ⟨automatability_np_hardness_wall.1,
   fun k hk =>
     ⟨automatability_np_hardness_wall.2.1 k hk,
      PNP.ResKAutomatabilityHardness.boundedAutomatable_resK_is_np_hard k hk⟩,
   dagRes_weakly_automatable_iff_res2_feasible_interpolation,
   weaklyAutomatable_resK_iff_dagRes⟩

/-- **Simulation strictness versus weak-automatability collapse:**
While `DAGRes ≡_p Res(1)` and the `Res(k)` hierarchy is strictly separated under `p`-simulation
(`Res(k) ⊊_p Res(k + 1)` and `Res(k) ⊊_p AC⁰-Frege_d`), weak automatability cannot distinguish
any `Res(k)` from `DAGRes`, and `Res(2)` feasible interpolation lifts simultaneously to every
`Res(k)` (`k ≥ 1`). -/
theorem resK_hierarchy_strong_hard_but_weak_collapses :
    (PSimulates (resKSystem 1) dagResSystem ∧ PSimulates dagResSystem (resKSystem 1)) ∧
    (∀ k : Nat, 1 ≤ k →
      PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) ∧
    (∀ k d : Nat, 1 ≤ k → 1 ≤ d →
      PSimulates (ac0PKFregeSystem d) (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (ac0PKFregeSystem d)) ∧
    (∀ k : Nat, 1 ≤ k → (WeaklyAutomatableCNF (resKSystem k) ↔ WeaklyAutomatableCNF dagResSystem)) ∧
    (AdmitsPolyFeasibleInterpolation (resKSystem 2) ↔
      (∀ k : Nat, 1 ≤ k →
        WeaklyAutomatableCNF (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k))) :=
  ⟨res1_p_equiv_dagRes,
   fun k hk => resK_strictly_p_dominated_by_succ k hk,
   fun k d hk hd => resK_strictly_p_dominated_by_ac0Frege k d hk hd,
   weaklyAutomatable_resK_iff_dagRes,
   res2_feasible_interp_iff_all_resK_weaklyAutomatable_and_feasible_interp⟩

end StrongVsWeakDichotomy

/-! ## Section 3: Reflection Barriers, Non-Interpolation, and the Frege / `EF` Horizon -/

section ConditionalBarriers

/-- **Contrapositive Atserias–Bonet barrier:** if `Res(2)` fails polynomial feasible
interpolation, then neither `DAGRes` nor any `Res(k)` (`k ≥ 1`) is weakly automatable, and
neither can any `AC⁰`-Frege system (`d ≥ 1`) admit polynomial feasible interpolation. -/
theorem non_interpolation_res2_blocks_weak_automatability_and_ac0Frege :
    ¬ AdmitsPolyFeasibleInterpolation (resKSystem 2) →
      ¬ WeaklyAutomatableCNF dagResSystem ∧
      (∀ k : Nat, 1 ≤ k → ¬ WeaklyAutomatableCNF (resKSystem k)) ∧
      (∀ d : Nat, 1 ≤ d → ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)) := by
  intro hNo
  refine ⟨fun hD => hNo (dagRes_weakly_automatable_iff_res2_feasible_interpolation.mp hD),
    fun k hk hK =>
      hNo (dagRes_weakly_automatable_iff_res2_feasible_interpolation.mp
        ((weaklyAutomatable_resK_iff_dagRes k hk).mp hK)),
    fun d hd hAC0 => hNo (feasibleInterpolation_of_pSimulates_resK 2 hAC0
      (resK_p_simulates_in_ac0Frege 2 d hd))⟩

/-- **Disjoint `NP`-pair and cryptographic commitment barrier for `Res(k)` (`k ≥ 2`):**
if ANY constant level `k ≥ 2` polynomially refutes either a `SuperPolyDisjointPairHard` pair `P`
or a circuit-hiding `CryptoCommitmentPair` `C`, then `Res(k)` fails feasible interpolation,
collapsing `¬ WeaklyAutomatableCNF dagResSystem`, `¬ WeaklyAutomatableCNF (resKSystem m)` for all
`m ≥ 1`, `¬ AdmitsPolyFeasibleInterpolation (resKSystem 2)`, and `¬ AdmitsPolyFeasibleInterpolation
(ac0PKFregeSystem d)` for all `d ≥ 1`. -/
theorem hard_disjoint_pair_or_crypto_in_resK_blocks_weak_automatability (k : Nat) (hk : 2 ≤ k) :
    ((∃ P : DisjointNPVerifierPair, SuperPolyDisjointPairHard P ∧
        ∃ cRef kRef : Nat, ∀ n : Nat,
          ∃ π : (resKSystem k).Proof (P.splitCNF n).toCNF,
            (resKSystem k).size π ≤ cRef * (n + 1) ^ kRef) ∨
      (∃ C : CryptoCommitmentPair, ∃ cRef kRef : Nat, ∀ n : Nat,
        ∃ π : (resKSystem k).Proof (C.toDisjointPair.splitCNF n).toCNF,
          (resKSystem k).size π ≤ cRef * (n + 1) ^ kRef)) →
      ¬ AdmitsPolyFeasibleInterpolation (resKSystem k) ∧
      ¬ AdmitsPolyFeasibleInterpolation (resKSystem 2) ∧
      ¬ WeaklyAutomatableCNF dagResSystem ∧
      (∀ m : Nat, 1 ≤ m → ¬ WeaklyAutomatableCNF (resKSystem m)) ∧
      (∀ d : Nat, 1 ≤ d → ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)) := by
  intro hEx
  have hNoK : ¬ AdmitsPolyFeasibleInterpolation (resKSystem k) := by
    rcases hEx with ⟨P, hHard, cRef, kRef, hRef⟩ | ⟨C, cRef, kRef, hRef⟩
    · exact hard_disjoint_pair_blocks_feasible_interpolation P hHard hRef
    · exact prf_or_hard_disjoint_pair_blocks_feasible_interpolation.1 (resKSystem k) C cRef kRef hRef
  have hNo2 : ¬ AdmitsPolyFeasibleInterpolation (resKSystem 2) := fun h2 =>
    hNoK ((res2_feasible_interp_iff_all_resK_weaklyAutomatable_and_feasible_interp.mp h2) k
      (by omega)).2
  have hRest := non_interpolation_res2_blocks_weak_automatability_and_ac0Frege hNo2
  exact ⟨hNoK, hNo2, hRest.1, hRest.2.1, hRest.2.2⟩

/-- **Unified non-interpolation & cryptographic horizon across `Res(k)`, `AC⁰`-Frege,
tree/`DAG`/`NC¹`-Frege, and Extended Frege (`EF`).** -/
theorem bonet_pitassi_raz_and_ef_automatability_horizon :
    (∀ d : Nat, 1 ≤ d →
      AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) →
        WeaklyAutomatableCNF dagResSystem ∧
        AdmitsPolyFeasibleInterpolation (resKSystem 2) ∧
        (∀ k : Nat, 1 ≤ k →
          WeaklyAutomatableCNF (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k))) ∧
    (DiffieHellmanBitHardness →
      ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem ∧
      ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem ∧
      (∃ C₁ C₂ : Nat, ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂))) ∧
    (SuperPolyDisjointPairHard
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
          PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
      ∀ V : PNP.OptimalProofSystems.CookReckhowVerifier,
        PNP.ProofAutomatabilityCore.SimulatesEF V →
        ¬ PNP.ProofAutomatabilityCore.WeaklyAutomatable V ∧
        ¬ PNP.ProofAutomatabilityCore.Automatable V) := by
  refine ⟨fun d hd hAC0 => ?_, fun hDH => ?_, semialgebraic_and_cryptographic_barriers.2⟩
  · have h := ac0Frege_feasible_interp_implies_all_resK_weaklyAutomatable d hd hAC0
    exact ⟨h.1, (h.2 2 (by omega)).2, h.2⟩
  · obtain ⟨C₁, C₂, _, _, _, _, hNC1⟩ := bonet_pitassi_raz_nc1_frege_non_interpolation_barrier
    exact ⟨bonet_pitassi_raz_frege_non_interpolation_barrier.2 hDH,
      bonet_pitassi_raz_treeFrege_non_interpolation_barrier.2 hDH,
      ⟨C₁, C₂, hNC1 hDH⟩⟩

end ConditionalBarriers

/-! ## Section 4: Grand Synthesis Atlas -/

section GrandSynthesis

/-- **Grand Weak- versus Strong-Automatability Synthesis Atlas
(`weak_vs_strong_automatability_grand_atlas`):**
Unites the entire landscape connecting strong automatability, weak automatability, feasible
interpolation, and reflection across `TreeRes`, `DAGRes`, `Res(k)`, `AC⁰`-Frege, Frege, and `EF`:

1. **Unconditional Positive Algorithms & `Res(1)` Interpolation:** quasi-polynomial `TreeRes`
   search, subexponential `DAGRes` search, and unconditional polynomial feasible interpolation for
   both `DAGRes` and `Res(1)`.
2. **Strong Automatability `NP`-Hardness Wall:** automating `DAGRes` or any `Res(k)` (`k ≥ 1`)
   places `SAT ∈ P`.
3. **Strict `p`-Simulation Hierarchy vs. Weak-Automatability Collapse:** `DAGRes ≡_p Res(1)` and
   `Res(k) ⊊_p Res(k + 1) ⊊_p AC⁰-Frege_d`, while `WeaklyAutomatable (resKSystem k) ↔
   WeaklyAutomatable dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)` for every
   `k ≥ 1`.
4. **Inductive Reflection Ladder:** explicit polynomial-size `Res(k + 1)` refutations of
   `resKReflectionSplit k hk` (`Res(2)` for `dagResReflSplitCNF`), transferring feasible
   interpolation downward from `Res(k + 1)` to weak automatability of `Res(k)` and from
   `AC⁰`-Frege to all `Res(k)`.
5. **Conditional Non-Interpolation & Cryptographic Barriers:** polynomial refutations of any
   hard disjoint `NP`-pair or `CryptoCommitmentPair` in any `Res(k)` (`k ≥ 2`) refute weak
   automatability of `DAGRes` and every `Res(m)` as well as `AC⁰`-Frege interpolation, matching
   the Diffie–Hellman and `EF` cryptographic barriers for stronger Frege systems. -/
theorem weak_vs_strong_automatability_grand_atlas :
    -- (1) Unconditional positive frontier & Res(1) interpolation
    (AdmitsPolyFeasibleInterpolation dagResSystem ∧
      AdmitsPolyFeasibleInterpolation (resKSystem 1)) ∧
    -- (2) Strong automatability NP-hardness wall
    ((PNP.ProofAutomatabilityCore.Automatable PNP.DAGResolutionVerifier.dagResVerifier →
        SATCertificate.InP SATCertificate.satWord) ∧
      (∀ k : Nat, 1 ≤ k →
        PNP.ProofAutomatabilityCore.Automatable (PNP.ResKVerifierCore.resKVerifier k) →
          SATCertificate.InP SATCertificate.satWord)) ∧
    -- (3) Atserias–Bonet equivalence & hierarchy collapse
    ((WeaklyAutomatableCNF dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)) ∧
      (∀ k : Nat, 1 ≤ k →
        (WeaklyAutomatableCNF (resKSystem k) ↔ WeaklyAutomatableCNF dagResSystem)) ∧
      (∀ k : Nat, 1 ≤ k → ¬ PSimulates (resKSystem k) (resKSystem (k + 1)))) ∧
    -- (4) Reflection proofs & AC⁰-Frege consequence
    ((∀ (k : Nat) (hk : 1 ≤ k),
        ProvesReflectionPoly (resKSystem (k + 1)) (resKReflectionSplit k hk) ∧
        (∀ n m s : Nat, (resKReflSplit k n m s hk).toCNF.Unsatisfiable)) ∧
      ProvesReflectionPoly (resKSystem 2) dagResReflectionSplit ∧
      (∀ n m s : Nat, (dagResReflSplitCNF n m s).toCNF.Unsatisfiable) ∧
      (∀ d : Nat, 1 ≤ d →
        AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) →
          WeaklyAutomatableCNF dagResSystem ∧
          ∀ k : Nat, 1 ≤ k →
            WeaklyAutomatableCNF (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k))) ∧
    -- (5) Conditional barriers (Res(k) hard pairs, DH Frege, EF)
    ((∀ k : Nat, 2 ≤ k →
        ∀ P : DisjointNPVerifierPair, SuperPolyDisjointPairHard P →
          (∀ cRef kRef : Nat, (∀ n : Nat,
              ∃ π : (resKSystem k).Proof (P.splitCNF n).toCNF,
                (resKSystem k).size π ≤ cRef * (n + 1) ^ kRef) →
            ¬ WeaklyAutomatableCNF dagResSystem ∧
            ¬ AdmitsPolyFeasibleInterpolation (resKSystem 2) ∧
            ∀ d : Nat, 1 ≤ d → ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d))) ∧
      (DiffieHellmanBitHardness →
        ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem ∧
        ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem ∧
        ∃ C₁ C₂ : Nat, ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
      (SuperPolyDisjointPairHard
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair
            PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP) →
        ∀ V : PNP.OptimalProofSystems.CookReckhowVerifier,
          PNP.ProofAutomatabilityCore.SimulatesEF V →
          ¬ PNP.ProofAutomatabilityCore.WeaklyAutomatable V ∧
          ¬ PNP.ProofAutomatabilityCore.Automatable V)) := by
  refine ⟨res1_unconditional_feasible_interpolation,
    ⟨strong_vs_weak_automatability_dagRes_dichotomy.1,
      fun k hk => (strong_vs_weak_automatability_dagRes_dichotomy.2.1 k hk).1⟩,
    ⟨dagRes_weakly_automatable_iff_res2_feasible_interpolation,
      weaklyAutomatable_resK_iff_dagRes,
      fun k hk => (resK_strictly_p_dominated_by_succ k hk).2⟩,
    ⟨fun k hk => ⟨resKSucc_proves_resK_reflection_poly k hk, fun n m s => resKReflSplit_unsat k n m s hk⟩,
      res2_proves_dagRes_reflection_poly,
      dagResReflSplitCNF_unsat,
      ac0Frege_feasible_interp_implies_all_resK_weaklyAutomatable⟩,
    ⟨fun k hk P hHard cRef kRef hRef => ?_,
      bonet_pitassi_raz_and_ef_automatability_horizon.2.1,
      bonet_pitassi_raz_and_ef_automatability_horizon.2.2⟩⟩
  have hB := hard_disjoint_pair_or_crypto_in_resK_blocks_weak_automatability k hk
    (Or.inl ⟨P, hHard, cRef, kRef, hRef⟩)
  exact ⟨hB.2.2.1, hB.2.1, hB.2.2.2.2⟩

end GrandSynthesis

end PNP.WeakVsStrongAutomatabilityAtlas
