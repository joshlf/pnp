/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EffectivePSimulationCore
import PNP.PitassiSanthanamEffectiveSeparations
import PNP.PitassiSanthanamAutomAndQBFBridge
import PNP.OptimalProofSystems
import PNP.ProofComplexityDiagonalizationAtlas
import PNP.WeakAutomatabilityAndReflectionCore

/-!
# Unified Effective Simulation Complexity Atlas (Pitassi–Santhanam 2010)

This capstone atlas unites the three core effective-simulation modules
(`PNP.EffectivePSimulationCore`, `PNP.PitassiSanthanamEffectiveSeparations`,
`PNP.PitassiSanthanamAutomAndQBFBridge`) with the published optimality, reflection,
diagonalization, and weak-automatability foundations (`PNP.OptimalProofSystems`,
`PNP.ProofComplexityDiagonalizationAtlas`, `PNP.WeakAutomatabilityAndReflectionCore`,
`PNP.WeakVsStrongAutomatabilityAtlas`, `PNP.BoundedDepthAutomatabilityBarrierAtlas`,
`PNP.EFReflectionPrinciple`, and `PNP.QuantifiedFregeGEquiv`). Every theorem below is proved
purely by assembling verified theorems from these modules, introducing no new axioms or hypotheses.

1. **Pillar 1 — Effective `p`-Simulation Preorder & Exact Optimality Equivalence
   (`effective_psim_preorder_and_optimality_pillar`):**
   - Reflexivity, transitivity (`effPSim_refl`, `effPSim_trans`, `effSim_trans`), strict relaxation
     of standard `p`-simulation (`pSim_implies_effPSim`), preservation of polynomial boundedness
     (`effPSim_preserves_polyBounded`), and transfer of super-polynomial lower bounds
     (`effPSim_transfers_superpoly_lb`).
   - Exact constructive optimality equivalence (`effPOptimal_iff_pOptimal`,
     `effOptimal_iff_optimal`) via the wrapper verifier `wrapEffVerifier`, plus wrapper-closed
     per-system equivalence (`isEffPOptimal_iff_isPOptimal_of_wrapClosed`) and the `CoNP_Q4_Model`
     consequence (`effOptimal_implies_coNP_Q4`).
2. **Pillar 2 — Unconditional Strict Separation, Tseitin Extensions, & Reflection Characterization
   (`effective_separations_tseitin_and_reflection_pillar`):**
   - Unconditional strict separation `≤_p ⊊ ≤_{eff-p}` (`pSim_strictly_stronger_than_effPSim`),
     witnessed by concrete sound Cook–Reckhow verifiers `gatedDoubleNegVerifier` and
     `fastZeroVarVerifier`.
   - Formula-level Tseitin extension lets `DAGRes` simulate every `ER` and `EF` proof on the
     equisatisfiable Tseitin-extended CNF (`dagRes_tseitin_effectively_simulates_er_proof`,
     `dagRes_tseitin_effectively_simulates_ef_proof`, `dagRes_tseitin_php_vs_raw_separation`), in
     sharp contrast to formula-only disjoint satisfiable padding, which preserves the full
     super-polynomial `DAGRes` lower bound on `PHP` (`dagRes_formula_only_padding_preserves_php_lb`).
   - Exact reflection principle characterization (`effSim_of_poly_reflection`,
     `effPSim_of_poly_reflection`, `polyProvesRef_wrap_of_effSim`) linking effective simulation to
     `FinitisticConsistencyAndRefCore.RefData`.
3. **Pillar 3 — Automatability Transfer & the `G_0` / `EF` / `G_1^*` / Frege Bridge
   (`automatability_transfer_and_g0_ef_bridge_pillar`):**
   - Uniform `BinaryMachine` weak-automatability downward transfer (`weakAutom_of_effPSim_autom`,
     `weakAutom_of_effSim_weakAutom`) and upward transfer of `EF` non-weak-automatability barriers
     under hard disjoint `NP`-pairs or cryptographic commitments.
   - Non-uniform circuit `CNFEffSim` weak-automatability transfer (`cnfWeakAutom_of_cnfEffSim`)
     and upward transfer of published `DAGRes`/`Res(k)` (Atserias–Bonet) and `AC⁰`/`TC⁰`-Frege
     (BDGMP 2004, under `DiffieHellmanBitSubexpHard q`) barriers.
   - Pitassi–Santhanam `G_0` / `EF` / `G_1^*` reflection bridge
     (`g0_proves_rfn_implies_ef_and_g1Star_simulate`, `g0_simulates_ef_under_ext_hypotheses`) and
     the transparent Frege-vs-`EF` effective-simulation barrier boundary
     (`frege_vs_ef_effective_simulation_barrier`).
4. **Pillar 4 — Published Optimality, Diagonalization, & Weak-Automatability Integration
   (`published_foundations_integration_pillar`):**
   - Bridges directly to `PNP.ProofComplexityDiagonalizationAtlas.proof_complexity_diagonalization_atlas`,
     `PNP.WeakAutomatabilityAndReflectionCore.short_reflection_plus_feasible_interp_implies_weaklyAutomatable`,
     `PNP.WeakAutomatabilityAndReflectionCore.feasibleInterpolation_of_weaklyAutomatable_resK`, and
     `PNP.EFReflectionPrinciple.ef_p_optimal_iff_ef_proves_all_sound_rfn`.
5. **Grand Capstone Theorem (`effective_simulation_complexity_atlas`):**
   Combines all four pillars into a single verified master theorem cleanly separating unconditional
   structural theorems from explicit reflection and cryptographic/hardness interfaces.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EffectiveSimulationComplexityAtlas

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.ProofAutomatabilityCore hiding liftLit liftClause liftCNF liftCNF_eval
open PNP.EffectivePSimulation
open PNP.PitassiSanthanamSeparations
open PNP.PitassiSanthanamAutomAndQBFBridge
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause
open PNP.WeakAutomatabilityAndReflectionCore
open PNP.ResKCoreAndHierarchy
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
open PNP.EFReflectionPrinciple
open PNP.QuantifiedFregeG
open PNP.ExtendedResAndPR
open PNP.BussFregePHP (cnfSize)
open PNP.KrajicekDiagonalizationHierarchy (iterRef)
open PNP.ProofComplexityDiagonalizationAtlas

/-! ## Section 1: Pillar 1 — Effective `p`-Simulation Preorder & Exact Optimality Equivalence -/

/-- **Pillar 1 (`effective_psim_preorder_and_optimality_pillar`):**
collects the algebraic preorder laws of effective `p`-simulation, preservation of polynomial
boundedness and transfer of super-polynomial lower bounds, the exact constructive optimality
equivalences `effPOptimal_iff_pOptimal` and `effOptimal_iff_optimal`, wrapper-closed per-system
optimality collapse, and the `CoNP_Q4_Model` consequence. -/
theorem effective_psim_preorder_and_optimality_pillar :
    -- (1) Preorder: reflexivity, transitivity, and strict relaxation of standard p-simulation
    ((∀ U : CookReckhowVerifier, EffPSim U U) ∧
      (∀ U V W : CookReckhowVerifier, EffPSim U V → EffPSim V W → EffPSim U W) ∧
      (∀ U V W : CookReckhowVerifier, EffSim U V → EffSim V W → EffSim U W) ∧
      (∀ U V : CookReckhowVerifier, OptimalProofSystems.pSimulates U V → EffPSim U V)) ∧
    -- (2) Preservation of polynomial boundedness & transfer of super-polynomial lower bounds
    ((∀ U V : CookReckhowVerifier, EffPSim U V → PolyBoundedProofs V →
        (∃ W : CookReckhowVerifier, PolyBoundedProofs W) ∧ SATCertificate.InNP coSatWord) ∧
      (∀ (U V : CookReckhowVerifier) (f : Word → Word), EffSimVia U V f → ∀ F : Nat → Word,
        (∀ cV kV cU kU : Nat, ∃ n : Nat,
          ∀ π' : Word, π'.length ≤ cU * ((F n).length + 1) ^ kU →
            U.accepts (f (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))) π' =
              false) →
        ∀ cV kV : Nat, ∃ n : Nat,
          ∀ π : Word, π.length ≤ cV * ((F n).length + 1) ^ kV → V.accepts (F n) π = false)) ∧
    -- (3) Exact optimality equivalence (uniform p-optimal and size-optimal)
    (((∃ U : CookReckhowVerifier, IsUniformEffPOptimal U) ↔
        (∃ U' : CookReckhowVerifier, IsPOptimalProofSystem U')) ∧
      ((∃ U : CookReckhowVerifier, IsUniformEffOptimal U) ↔
        (∃ U' : CookReckhowVerifier, IsOptimalProofSystem U'))) ∧
    -- (4) Wrapper-closed per-system optimality equivalence & CoNP_Q4 consequence
    ((∀ U : CookReckhowVerifier,
        (∀ (f : Word → Word) (hf : CorePolyTimeFn f)
          (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))),
          OptimalProofSystems.pSimulates U (wrapEffVerifier U f hf hcorr)) →
        (IsEffPOptimal U ↔ IsPOptimalProofSystem U)) ∧
      (∀ U : CookReckhowVerifier, IsUniformEffOptimal U →
        CoNP_Q4_Model ∧ ∃ U' : CookReckhowVerifier, OptimalIn VerifierAdm (ofVerifier U'))) :=
  ⟨⟨effPSim_refl, fun _ _ _ h1 h2 => effPSim_trans h1 h2,
    fun _ _ _ h1 h2 => effSim_trans h1 h2, fun _ _ h => pSim_implies_effPSim h⟩,
   ⟨fun _ _ hS hB => ⟨(effPSim_preserves_polyBounded hS hB).1,
      (effPSim_preserves_polyBounded hS hB).2.1⟩,
    fun _ _ _ hSim F => (effPSim_transfers_superpoly_lb hSim F).2⟩,
   ⟨effPOptimal_iff_pOptimal, effOptimal_iff_optimal⟩,
   ⟨fun _ hC => isEffPOptimal_iff_isPOptimal_of_wrapClosed hC,
    fun _ hOpt => effOptimal_implies_coNP_Q4 hOpt⟩⟩

/-! ## Section 2: Pillar 2 — Unconditional Strict Separation, Tseitin Extensions, & Reflection -/

/-- **Pillar 2 (`effective_separations_tseitin_and_reflection_pillar`):**
collects the unconditional strict separation of `≤_p` from `≤_{eff-p}`, the sharp dichotomy between
proof-coupled Tseitin-extension simulation in `DAGRes` (`ER` / `EF` on `PHP`) and formula-only
disjoint satisfiable padding (which preserves super-polynomial `DAGRes` lower bounds on `PHP`), and
the exact reflection principle characterizations (`effSim_of_poly_reflection`,
`effPSim_of_poly_reflection`, `polyProvesRef_wrap_of_effSim`). -/
theorem effective_separations_tseitin_and_reflection_pillar :
    -- (1) Unconditional strict separation: ≤_p strictly stronger than ≤_{eff-p}
    ((∀ U V : CookReckhowVerifier, OptimalProofSystems.pSimulates U V → EffPSim U V) ∧
      (∃ P Q : CookReckhowVerifier,
        EffPSim0 P Q ∧ EffPSim P Q ∧
        ¬ optimalSimulates P Q ∧ ¬ OptimalProofSystems.pSimulates P Q)) ∧
    -- (2) Tseitin-extension effective simulation vs. formula-only padding lower-bound boundary
    ((∀ {n : Nat} {cnf : CNF n} (π : ERProof cnf),
        let G := erExtendedCNF cnf π.extDefs
        (G.Unsatisfiable ↔ cnf.Unsatisfiable) ∧
        cnfSize G ≤ cnfSize cnf + 10 * π.size ∧
        ∃ ρ : DAGResProof G, ρ.size ≤ π.size) ∧
      (∃ c d : Nat, ∀ {n : Nat} {cnf : CNF n} (π : EFProof cnf),
        ∃ (k : Nat) (defs : List (ERExtDef (n + k))),
          defs.length = k ∧ erExtDefsValid n k 0 defs = true ∧
          ((erExtendedCNF cnf defs).Unsatisfiable ↔ cnf.Unsatisfiable) ∧
          cnfSize (erExtendedCNF cnf defs) ≤
            cnfSize cnf + 10 * (c * (π.symbolSize + cnfSize cnf + n + 2) ^ d) ∧
          ∃ ρ : DAGResProof (erExtendedCNF cnf defs),
            ρ.size ≤ c * (π.symbolSize + cnfSize cnf + n + 2) ^ d) ∧
      (∀ K C : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∀ (k : Nat) (extra : CNF ((n + 1) * n + k)) (β : Fin k → Bool),
          ExtraSatByFresh extra β →
          ∀ π : DAGResProof (liftCNF k (phpCNF n) ++ extra), C * (n + 2) ^ K < π.size)) ∧
    -- (3) Exact reflection characterization (size-bounded & p-time) + upward reflection transfer
    ((∀ (U V : CookReckhowVerifier) (R : RefData (ofVerifier V)) (f : Word → Word),
        PolyProvesRef (ofVerifier U) R → EffInstantiates U V R f →
        EffSimVia U V f ∧ EffSim U V) ∧
      (∀ (U V : CookReckhowVerifier) (R : RefData (ofVerifier V)) (f : Word → Word),
        PolyPProvesRef U R → EffPInstantiates U V R f →
        EffPSimVia U V f ∧ EffPSim U V) ∧
      (∀ (U V W : CookReckhowVerifier) (R : RefData (ofVerifier W))
        (f : Word → Word) (hf : CorePolyTimeFn f)
        (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))),
        EffSimVia U V f → PolyProvesRef (ofVerifier V) R →
        PolyProvesRef (ofVerifier (wrapEffVerifier U f hf hcorr)) R)) :=
  ⟨pSim_strictly_stronger_than_effPSim,
   ⟨fun π => dagRes_tseitin_effectively_simulates_er_proof π,
    dagRes_tseitin_effectively_simulates_ef_proof,
    dagRes_formula_only_padding_preserves_php_lb⟩,
   ⟨fun _ _ _ _ hR hI => effSim_of_poly_reflection hR hI,
    fun _ _ _ _ hR hI => effPSim_of_poly_reflection hR hI,
    fun _ _ _ _ _ hf hcorr hS hR => (polyProvesRef_wrap_of_effSim hf hcorr hS hR).1⟩⟩

/-! ## Section 3: Pillar 3 — Automatability Transfer & the `G_0` / `EF` / Frege Bridge -/

/-- **Pillar 3 (`automatability_transfer_and_g0_ef_bridge_pillar`):**
collects the uniform `BinaryMachine` and non-uniform `CNFProofSystem` weak-automatability downward
transfer theorems, upward transfer of `DAGRes`/`Res(k)`/`AC⁰`-Frege/`TC⁰`-Frege/`EF` barriers
across effective simulations, the `G_0` / `EF` / `G_1^*` reflection and extension-hypothesis
bridge, and the Frege-vs-`EF` effective-simulation barrier boundary. -/
theorem automatability_transfer_and_g0_ef_bridge_pillar :
    -- (1) Uniform BinaryMachine weak-automatability transfer & EF barrier upward transfer
    ((∀ P Q : CookReckhowVerifier, EffPSim P Q →
        ProofAutomatabilityCore.Automatable P → ProofAutomatabilityCore.WeaklyAutomatable Q) ∧
      (∀ P Q : CookReckhowVerifier, EffSim P Q →
        ¬ ProofAutomatabilityCore.WeaklyAutomatable Q →
        ¬ ProofAutomatabilityCore.WeaklyAutomatable P ∧ ¬ ProofAutomatabilityCore.Automatable P) ∧
      (SuperPolyDisjointPairHard
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair botCircuitTFNP) →
        ∀ P Q : CookReckhowVerifier, SimulatesEF Q → EffSim P Q →
          ¬ ProofAutomatabilityCore.WeaklyAutomatable P ∧
          ¬ ProofAutomatabilityCore.Automatable P)) ∧
    -- (2) Non-uniform CNFProofSystem CNFEffSim weak-automatability & Res(k) / AC⁰-Frege barriers
    ((∀ P Q : CNFProofSystem, CNFEffSim P Q →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable Q) ∧
      (¬ AdmitsPolyFeasibleInterpolation (resKSystem 2) →
        ∀ P : CNFProofSystem, CNFEffSim P dagResSystem →
          ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧ ¬ CircuitAutomatable P) ∧
      (∀ q : Nat, 1 ≤ q → ∃ d₀ : Nat, 1 ≤ d₀ ∧
        (DiffieHellmanBitSubexpHard q →
          ∀ d : Nat, d₀ ≤ d → ∀ P : CNFProofSystem,
            (CNFEffSim P (ac0PKFregeSystem d) →
              ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧
              ¬ CircuitAutomatable P) ∧
            (CNFEffSim P (tc0PKFregeSystem d) →
              ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧
              ¬ CircuitAutomatable P)))) ∧
    -- (3) Pitassi–Santhanam G_0 / EF / G_1^* reflection & extension-hypothesis bridge
    ((∀ Q : CircuitProofSystem, PolyCircuitSystem Q → HasPolyG0Rfn Q →
        HasPolyRfn Q ∧ EFPSimulates Q ∧ G1StarSimulates Q) ∧
      (∀ {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
        (d : EFDeriv hyps goal),
        let hypsExt := hyps.map (liftFormula d.extCount) ++ efExtAxiomHyps d.extDefs
        let goalExt := liftFormula d.extCount goal
        (∃ d0 : EFDeriv hypsExt goalExt, d0.extCount = 0 ∧ d0.size ≤ d.size) ∧
        (∃ p : GDAGProof 0 (hypsExt.map fregeToQForm) [fregeToQForm goalExt],
          gDagStepCount p ≤ 13 * d.size))) ∧
    -- (4) Frege vs. EF effective-simulation barrier boundary
    ((∀ F E : CookReckhowVerifier,
        (∀ (f : Word → Word) (hf : CorePolyTimeFn f)
          (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))),
          OptimalProofSystems.pSimulates F (wrapEffVerifier F f hf hcorr)) →
        (EffPSim F E ↔ OptimalProofSystems.pSimulates F E)) ∧
      (efCodeSystem.Sound ∧
        ∀ n m : Nat, EFProvesRfn efCodeSystem n m (15000000 * (n + m + 2) ^ 3))) :=
  ⟨⟨fun _ _ hS hA => weakAutom_of_effPSim_autom hS hA,
    fun _ _ hS hNW => not_autom_of_effSim_not_weakAutom hS hNW,
    fun hH _ _ hQ hPQ => effSim_ef_not_automatable_of_hard_disjoint_pair hH hQ hPQ⟩,
   ⟨fun _ _ hS hW => cnfWeakAutom_of_cnfEffSim hS hW,
    fun hNo => (effSim_dagRes_resK_non_weak_autom_transfer hNo).1,
    effSim_ac0Frege_non_weak_autom_transfer⟩,
   ⟨fun _ hQ hG0 => g0_proves_rfn_implies_ef_and_g1Star_simulate hQ hG0,
    fun d => ⟨(g0_simulates_ef_under_ext_hypotheses d).2.1,
      (g0_simulates_ef_under_ext_hypotheses d).2.2⟩⟩,
   ⟨fun _ _ hC => effPSim_iff_pSim_of_wrapClosed hC,
    ⟨efCodeSystem_sound, ef_proves_own_reflection_cubic⟩⟩⟩

/-! ## Section 4: Pillar 4 — Published Optimality, Diagonalization, & Weak-Automatability Integration -/

/-- **Pillar 4 (`published_foundations_integration_pillar`):**
connects the effective-simulation theory directly to the published optimality, finitistic Gödel
incompleteness, strict reflection-tower, `Res(k)` feasible-interpolation / weak-automatability,
and `EF` optimality foundations from `PNP.OptimalProofSystems`,
`PNP.ProofComplexityDiagonalizationAtlas`, and `PNP.WeakAutomatabilityAndReflectionCore`. -/
theorem published_foundations_integration_pillar :
    -- (1) Cook–Reckhow optimality ↔ VerifierAdm optimality & CoNP_Q4
    ((∀ U : CookReckhowVerifier, IsOptimalProofSystem U ↔ OptimalIn VerifierAdm (ofVerifier U)) ∧
      (∀ U : CookReckhowVerifier, IsOptimalProofSystem U → CoNP_Q4_Model)) ∧
    -- (2) Pudlák finitistic second incompleteness & Krajíček strict reflection tower
    ((∀ S : PNP.PudlakFinitisticSecondIncompleteness.PolyFinitisticSystem,
        ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n →
          S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d) ∧
      (∀ (L : PropLanguage) (Rs : RefScheme L) (P : ProofRel L),
        (∀ i : Nat, ¬ PolyProvesRef (iterRef Rs P i) (Rs (iterRef Rs P i))) →
          ∀ i j : Nat, i < j → ¬ Simulates (iterRef Rs P i) (iterRef Rs P j))) ∧
    -- (3) Weak-automatability reflection/interpolation criterion & Res(k) feasible interpolation
    ((∀ (Q S : CNFProofSystem) (R : ReflectionSplit S),
        ProvesReflectionPoly Q R → AdmitsPolyFeasibleInterpolation Q →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable S) ∧
      (∀ k : Nat, 1 ≤ k →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable (resKSystem k) →
        AdmitsPolyFeasibleInterpolation (resKSystem k))) ∧
    -- (4) Krajíček–Pudlák EF optimality characterization & non-uniform SizeSimulates → CNFEffSim
    ((EFIsPOptimal ↔ EFProvesAllSoundRfn) ∧
      (∀ P Q : CNFProofSystem, SizeSimulates P Q → CNFEffSim P Q)) :=
  ⟨⟨proof_complexity_diagonalization_atlas.1,
    weak_systems_and_ef_reflection_atlas.2.2.2.2⟩,
   ⟨proof_complexity_diagonalization_atlas.2.1,
    proof_complexity_diagonalization_atlas.2.2.2.1⟩,
   ⟨fun _ _ R hRef hFI =>
      short_reflection_plus_feasible_interp_implies_weaklyAutomatable hFI R hRef,
    fun k hk => feasibleInterpolation_of_weaklyAutomatable_resK k hk⟩,
   ⟨proof_complexity_diagonalization_atlas.2.2.2.2.2,
    fun _ _ hS => sizeSimulates_implies_cnfEffSim hS⟩⟩

/-! ## Section 5: Grand Capstone Theorem -/

/-- **Effective Simulation Complexity Atlas (`effective_simulation_complexity_atlas`):**
unified Pitassi–Santhanam (`ICS 2010`) master theorem combining:
1. Effective `p`-simulation preorder laws, lower-bound transfer, and exact constructive optimality
   equivalence (`effPOptimal_iff_pOptimal`, `effOptimal_iff_optimal`);
2. Unconditional strict separation `≤_p ⊊ ≤_{eff-p}`, Tseitin-extension simulation vs. formula-only
   padding `PHP` lower-bound preservation, and the exact reflection principle characterization;
3. Uniform and non-uniform weak-automatability transfer, upward transfer of `DAGRes`/`Res(k)`/
   `AC⁰`-Frege/`TC⁰`-Frege/`EF` barriers, the `G_0` / `EF` / `G_1^*` reflection bridge, and the
   Frege-vs-`EF` effective-simulation barrier boundary;
4. Integration with the published optimality, finitistic Gödel / Krajíček reflection-tower, and
   `Res(k)` / `EF` reflection foundations. -/
theorem effective_simulation_complexity_atlas :
    -- Pillar 1: Preorder & Exact Optimality Equivalence
    ((∀ U V W : CookReckhowVerifier, EffPSim U V → EffPSim V W → EffPSim U W) ∧
      ((∃ U : CookReckhowVerifier, IsUniformEffPOptimal U) ↔
        (∃ U' : CookReckhowVerifier, IsPOptimalProofSystem U')) ∧
      ((∃ U : CookReckhowVerifier, IsUniformEffOptimal U) ↔
        (∃ U' : CookReckhowVerifier, IsOptimalProofSystem U'))) ∧
    -- Pillar 2: Strict Separation, Tseitin vs. Formula-Only Padding, & Reflection
    ((∃ P Q : CookReckhowVerifier,
        EffPSim0 P Q ∧ EffPSim P Q ∧
        ¬ optimalSimulates P Q ∧ ¬ OptimalProofSystems.pSimulates P Q) ∧
      (∀ K C : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∀ (k : Nat) (extra : CNF ((n + 1) * n + k)) (β : Fin k → Bool),
          ExtraSatByFresh extra β →
          ∀ π : DAGResProof (liftCNF k (phpCNF n) ++ extra), C * (n + 2) ^ K < π.size) ∧
      (∀ (U V : CookReckhowVerifier) (R : RefData (ofVerifier V)) (f : Word → Word),
        PolyPProvesRef U R → EffPInstantiates U V R f →
        EffPSimVia U V f ∧ EffPSim U V)) ∧
    -- Pillar 3: Automatability Transfer & G_0 / EF / G_1^* Bridge
    ((∀ P Q : CookReckhowVerifier, EffPSim P Q →
        ProofAutomatabilityCore.Automatable P → ProofAutomatabilityCore.WeaklyAutomatable Q) ∧
      (∀ P Q : CNFProofSystem, CNFEffSim P Q →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable Q) ∧
      (∀ Q : CircuitProofSystem, PolyCircuitSystem Q → HasPolyG0Rfn Q →
        HasPolyRfn Q ∧ EFPSimulates Q ∧ G1StarSimulates Q)) ∧
    -- Pillar 4: Published Optimality, Diagonalization, & Weak-Automatability Foundations
    ((∀ U : CookReckhowVerifier, IsOptimalProofSystem U ↔ OptimalIn VerifierAdm (ofVerifier U)) ∧
      (EFIsPOptimal ↔ EFProvesAllSoundRfn) ∧
      (∀ (Q S : CNFProofSystem) (R : ReflectionSplit S),
        ProvesReflectionPoly Q R → AdmitsPolyFeasibleInterpolation Q →
        WeakAutomatabilityAndReflectionCore.WeaklyAutomatable S)) :=
  ⟨⟨effective_psim_preorder_and_optimality_pillar.1.2.1,
    effective_psim_preorder_and_optimality_pillar.2.2.1.1,
    effective_psim_preorder_and_optimality_pillar.2.2.1.2⟩,
   ⟨effective_separations_tseitin_and_reflection_pillar.1.2,
    effective_separations_tseitin_and_reflection_pillar.2.1.2.2,
    effective_separations_tseitin_and_reflection_pillar.2.2.2.1⟩,
   ⟨automatability_transfer_and_g0_ef_bridge_pillar.1.1,
    automatability_transfer_and_g0_ef_bridge_pillar.2.1.1,
    automatability_transfer_and_g0_ef_bridge_pillar.2.2.1.1⟩,
   ⟨published_foundations_integration_pillar.1.1,
    published_foundations_integration_pillar.2.2.2.1,
    published_foundations_integration_pillar.2.2.1.1⟩⟩

end PNP.EffectiveSimulationComplexityAtlas
