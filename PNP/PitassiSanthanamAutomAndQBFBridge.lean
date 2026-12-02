/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EffectivePSimulationCore
import PNP.PitassiSanthanamEffectiveSeparations
import PNP.WeakVsStrongAutomatabilityAtlas
import PNP.BoundedDepthAutomatabilityBarrierAtlas
import PNP.EFReflectionPrinciple
import PNP.QuantifiedFregeGEquiv

/-!
# Pitassi–Santhanam Automatability Transfer and the `G_0` / `EF` / Frege Bridge

This module formalizes the automatability-transfer theorems and the propositional / quantified
proof-system bridge from Pitassi and Santhanam (*ICS 2010*, pp. 370–382), connecting
`PNP.EffectivePSimulationCore` and `PNP.PitassiSanthanamEffectiveSeparations` directly to the
published automatability, reflection, and quantified Frege modules in the repository:

1. **Uniform `BinaryMachine` Automatability & Weak-Automatability Transfer (Section 1):**
   - `polyDistinguishesCanonPair_of_effSim`: any Pitassi–Santhanam effective simulation `EffSim P Q`
     (in particular `EffPSim P Q`) reduces the canonical disjoint `NP`-pair of `Q` in polynomial
     time to that of `P`.
   - `weakAutom_of_effSim_weakAutom`, `weakAutom_of_effPSim_weakAutom`, and
     `weakAutom_of_effPSim_autom`: if `P` is automatable or weakly automatable and `P` effectively
     (`p`-)simulates `Q` via polynomial-time `f`, then `Q` is **weakly automatable**.
   - Contrapositive upward barrier transfer (`not_autom_of_effSim_not_weakAutom`,
     `effSim_ef_not_automatable_of_hard_disjoint_pair`,
     `effSim_ef_not_automatable_of_crypto_commitment`): non-weak-automatability of `EF` (under
     hard disjoint `NP`-pairs or cryptographic commitments) transfers upward to every `P`
     effectively simulating any verifier simulating `EF`.
2. **Non-Uniform Circuit `CNFProofSystem` Effective Simulation & Barrier Transfer (Section 2):**
   - `CNFEffSim P Q`: circuit-computable CNF-code effective simulation generalizing `SizeSimulates`
     (`sizeSimulates_implies_cnfEffSim`).
   - `cnfWeakAutom_of_cnfEffSim` and `cnfWeakAutom_of_cnfEffSim_circuitAutom`: non-uniform weak
     automatability (and `CircuitAutomatable`) transfers downward across `CNFEffSim`.
   - Upward transfer of published `DAGRes` / `Res(k)` (Atserias–Bonet) and `AC⁰_d`-Frege /
     `TC⁰_d`-Frege (BDGMP 2004, under `DiffieHellmanBitSubexpHard q`) non-weak-automatability
     barriers to every `CNFProofSystem` effectively simulating them.
3. **Pitassi–Santhanam `G_0` / `EF` / `G_1^*` Effective-Simulation Bridge (Section 3):**
   - `ef_and_g1Star_simulate_of_poly_rfn`: any polynomial-size circuit proof system `Q` whose
     reflection principle `rfnFormula Q n m` has polynomial-size `EF` proofs (`HasPolyRfn Q`) is
     polynomially simulated by both `EF` and tree-like `G_1^*` (`GStarProof 1`), instantiated
     unconditionally on `efCodeSystem`.
   - `g0_proves_rfn_implies_ef_and_g1Star_simulate`: polynomial-size `G_0` (`GDAGProof 0`) proofs
     of `rfnFormula Q n m` (`HasPolyG0Rfn Q`) compile via `G_0 ≡_p Frege` into extension-free `EF`
     proofs of reflection, yielding `EF` and `G_1^*` simulation of `Q`.
   - `g0_simulates_ef_under_ext_hypotheses`: every `EFDeriv hyps goal` compiles linearly (`≤ 13 * |π|`)
     into a quantifier-free `G_0` (`GDAGProof 0`) derivation once its extension axioms
     `e_j → D_j`, `D_j → e_j` are placed in the antecedent, with exact tautology equivalence
     (`efExtAxiomHyps_taut_iff`).
4. **Frege vs. Extended Frege Effective-Simulation Barrier Boundary (Section 4):**
   - `frege_vs_ef_effective_simulation_barrier`: transparently separates **unconditional**
     equivalences (`G_0 ≡_p Frege`, `G_1^* ≡_p EF`, `ER ≡_p EF`, wrapper-closed collapse
     `EffPSim F E ↔ pSimulates F E`, and downward weak-automatability transfer) from
     **conditional** non-automatability / non-interpolation barriers (Diffie–Hellman hardness and
     hard disjoint `NP`-pairs for `EF`). Open conjectures (`Frege ≥_p EF`, `Frege ≥_{eff-p} EF`)
     are neither assumed nor claimed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PitassiSanthanamAutomAndQBFBridge

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.ProofAutomatabilityCore hiding liftLit liftClause liftCNF liftCNF_eval
open PNP.EffectivePSimulation
open PNP.PitassiSanthanamSeparations
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause
open PNP.WeakAutomatabilityAndReflectionCore
open PNP.ResKCoreAndHierarchy
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP (PSimulates)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
open PNP.WeakVsStrongAutomatabilityAtlas
open PNP.BoundedDepthAutomatabilityBarrierAtlas
open PNP.EFReflectionPrinciple
open PNP.QuantifiedFregeG
open PNP.ExtendedResAndPR

/-! ## Section 1: Uniform `BinaryMachine` Automatability & Weak-Automatability Transfer -/

section UniformAutomTransfer

/-- **Canonical-pair reduction along `EffSim` (`polyDistinguishesCanonPair_of_effSim`):**
if `P` effectively simulates `Q` (`EffSim P Q`, in particular `EffPSim P Q`) via polynomial-time
`f`, and `P`'s canonical disjoint `NP`-pair `(SAT*, REF_P)` is polynomial-time distinguishable,
then `Q`'s canonical pair `(SAT*, REF_Q)` is polynomial-time distinguishable. -/
theorem polyDistinguishesCanonPair_of_effSim {P Q : CookReckhowVerifier}
    (hSim : EffSim P Q) (hDist : PolyDistinguishesCanonPair P) :
    PolyDistinguishesCanonPair Q := by
  obtain ⟨f, hf, hcorr, c, k, hEff⟩ := hSim
  obtain ⟨DP, hDP_inP, hDP_sat, hDP_ref⟩ := hDist
  let padF : Word → Word := fun z => pairProof (f z) (unaryOnes (c * (z.length + 1) ^ k))
  have hPad : CorePolyTimeFn padF := core_pairProof_of hf (core_polyBudget c k)
  have hDP_core : CorePolyTimeFn (fun w => [DP w]) := (inP_iff_corePolyTimeFn_bool).mp hDP_inP
  have hDQ_core : CorePolyTimeFn (fun z => [DP (padF z)]) := core_comp hDP_core hPad
  refine ⟨fun z => DP (padF z), corePolyTimeFn_bool_to_inP hDQ_core,
    fun x u hsat => ?_, fun x π u hπ hacc => ?_⟩
  · have hsatF : satWord (f (pairProof x u)) = true := by
      have hco : coSatWord x = false := by simp [coSatWord, hsat]
      have hcoF : coSatWord (f (pairProof x u)) = false := by rw [← hcorr x u]; exact hco
      exact (coSatWord_eq_false_iff _).mp hcoF
    exact hDP_sat (f (pairProof x u)) _ hsatF
  · obtain ⟨π', hπ'_len, hπ'_acc⟩ := hEff x u ⟨π, hπ, hacc⟩
    have hxu : x.length + u.length + 1 ≤ (pairProof x u).length + 1 := by
      simp only [pairProof_length]; omega
    have hlen' : π'.length ≤ (unaryOnes (c * ((pairProof x u).length + 1) ^ k)).length := by
      simp only [unaryOnes_length]
      exact Nat.le_trans hπ'_len (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxu k))
    exact hDP_ref (f (pairProof x u)) π' _ hlen' hπ'_acc

/-- **Weak-automatability downward transfer along `EffSim` (`weakAutom_of_effSim_weakAutom`):**
if `P` is weakly automatable and `P` effectively simulates `Q`, then `Q` is weakly automatable
(proved constructively via Pudlák's canonical-pair equivalence
`weaklyAutomatable_iff_poly_distinguisher_sat_ref`). -/
theorem weakAutom_of_effSim_weakAutom {P Q : CookReckhowVerifier}
    (hSim : EffSim P Q) (hW : ProofAutomatabilityCore.WeaklyAutomatable P) :
    ProofAutomatabilityCore.WeaklyAutomatable Q :=
  (weaklyAutomatable_iff_poly_distinguisher_sat_ref Q).mpr
    (polyDistinguishesCanonPair_of_effSim hSim
      ((weaklyAutomatable_iff_poly_distinguisher_sat_ref P).mp hW))

/-- Weak-automatability downward transfer along `EffPSim`. -/
theorem weakAutom_of_effPSim_weakAutom {P Q : CookReckhowVerifier}
    (hSim : EffPSim P Q) (hW : ProofAutomatabilityCore.WeaklyAutomatable P) :
    ProofAutomatabilityCore.WeaklyAutomatable Q :=
  weakAutom_of_effSim_weakAutom (effPSim_implies_effSim hSim) hW

/-- **Pitassi–Santhanam Automatability Transfer (`weakAutom_of_effPSim_autom`):**
if `P` is automatable (`ProofAutomatabilityCore.Automatable P`) and `P` effectively `p`-simulates
`Q` (`EffPSim P Q`), then `Q` is **weakly automatable**. -/
theorem weakAutom_of_effPSim_autom {P Q : CookReckhowVerifier}
    (hSim : EffPSim P Q) (hAuto : ProofAutomatabilityCore.Automatable P) :
    ProofAutomatabilityCore.WeaklyAutomatable Q :=
  weakAutom_of_effPSim_weakAutom hSim (automatable_implies_weaklyAutomatable hAuto)

/-- Size-bounded variant: if `P` is automatable and `EffSim P Q`, then `Q` is weakly automatable. -/
theorem weakAutom_of_effSim_autom {P Q : CookReckhowVerifier}
    (hSim : EffSim P Q) (hAuto : ProofAutomatabilityCore.Automatable P) :
    ProofAutomatabilityCore.WeaklyAutomatable Q :=
  weakAutom_of_effSim_weakAutom hSim (automatable_implies_weaklyAutomatable hAuto)

/-- **Contrapositive upward barrier transfer (`not_autom_of_effSim_not_weakAutom`):**
if `Q` is NOT weakly automatable, then every proof system `P` effectively simulating `Q`
(in particular every `P` with `EffPSim P Q`) is neither weakly automatable nor automatable. -/
theorem not_autom_of_effSim_not_weakAutom {P Q : CookReckhowVerifier}
    (hSim : EffSim P Q) (hNotW : ¬ ProofAutomatabilityCore.WeaklyAutomatable Q) :
    ¬ ProofAutomatabilityCore.WeaklyAutomatable P ∧ ¬ ProofAutomatabilityCore.Automatable P :=
  ⟨fun hWP => hNotW (weakAutom_of_effSim_weakAutom hSim hWP),
   fun hAP => hNotW (weakAutom_of_effSim_autom hSim hAP)⟩

/-- **Upward transfer of the `EF` hard-disjoint-`NP`-pair barrier across effective simulations
(`effSim_ef_not_automatable_of_hard_disjoint_pair`):**
under `SuperPolyDisjointPairHard (concreteEFTFNPCanonPair botCircuitTFNP)`, any proof system `P`
effectively simulating ANY verifier `Q` that simulates `EF` (`SimulatesEF Q`) is neither weakly
automatable nor automatable. -/
theorem effSim_ef_not_automatable_of_hard_disjoint_pair
    (hHard : SuperPolyDisjointPairHard
      (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair botCircuitTFNP))
    {P Q : CookReckhowVerifier} (hQ : SimulatesEF Q) (hPQ : EffSim P Q) :
    ¬ ProofAutomatabilityCore.WeaklyAutomatable P ∧ ¬ ProofAutomatabilityCore.Automatable P :=
  not_autom_of_effSim_not_weakAutom hPQ
    (PNP.EFAutomatabilityBarrier.ef_not_weaklyAutomatable_of_hard_disjoint_np_pair hHard hQ).1

/-- **Upward transfer of the `EF` cryptographic-commitment barrier across effective simulations
(`effSim_ef_not_automatable_of_crypto_commitment`):**
if a `CryptoCommitmentPair C` has polynomial-size `EF` refutations, then any proof system `P`
effectively simulating ANY `Q` simulating `EF` is neither weakly automatable nor automatable. -/
theorem effSim_ef_not_automatable_of_crypto_commitment
    (C : CryptoCommitmentPair) {cRef kRef : Nat}
    (hPolyRef : ∀ n : Nat,
      ∃ π : EFProof (C.toDisjointPair.splitCNF n).toCNF,
        π.size + (C.toDisjointPair.splitCNF n).toCNF.length ≤ cRef * (n + 1) ^ kRef)
    {P Q : CookReckhowVerifier} (hQ : SimulatesEF Q) (hPQ : EffSim P Q) :
    ¬ ProofAutomatabilityCore.WeaklyAutomatable P ∧ ¬ ProofAutomatabilityCore.Automatable P :=
  not_autom_of_effSim_not_weakAutom hPQ
    (PNP.EFAutomatabilityBarrier.ef_not_weaklyAutomatable_of_crypto_commitment C hPolyRef hQ).1

/-- **Per-system effective optimality + weak automatability collapses all canonical pairs:**
if `U` is per-system effectively optimal (`IsEffOptimal U`, in particular `IsEffPOptimal U`) and
weakly automatable (or automatable), then EVERY `CookReckhowVerifier V` is weakly automatable and
has a `P`-distinguishable canonical disjoint `NP`-pair. -/
theorem effOptimal_and_weakAutom_makes_all_systems_weaklyAutomatable
    {U : CookReckhowVerifier} (hOpt : IsEffOptimal U)
    (hW : ProofAutomatabilityCore.WeaklyAutomatable U) :
    ∀ V : CookReckhowVerifier,
      ProofAutomatabilityCore.WeaklyAutomatable V ∧ PolyDistinguishesCanonPair V := by
  intro V
  have hWV := weakAutom_of_effSim_weakAutom (hOpt V) hW
  exact ⟨hWV, (weaklyAutomatable_iff_poly_distinguisher_sat_ref V).mp hWV⟩

end UniformAutomTransfer

/-! ## Section 2: Non-Uniform Circuit `CNFProofSystem` Effective Simulation & Barrier Transfer -/

section NonUniformCNFEffSim

/-- Compose a single-output `InterpCircuit m` after a `MultiCircuit n m`, yielding an
`InterpCircuit n` of size `enc.size + D.size`. -/
def composeMultiInterpCircuit {n m : Nat} (enc : MultiCircuit n m) (D : InterpCircuit m) :
    InterpCircuit n :=
  let mcD : MultiCircuit m 1 := ⟨D.gates, [D.output], rfl⟩
  let comp := composeMultiCircuit enc mcD
  ⟨comp.gates, comp.outputs.get ⟨0, by rw [comp.outputs_len]; omega⟩⟩

/-- Well-formedness of `composeMultiInterpCircuit enc D`. -/
theorem composeMultiInterpCircuit_wf {n m : Nat} {enc : MultiCircuit n m} {D : InterpCircuit m}
    (henc : enc.WellFormed) (hD : D.WellFormed) :
    (composeMultiInterpCircuit enc D).WellFormed := by
  let mcD : MultiCircuit m 1 := ⟨D.gates, [D.output], rfl⟩
  have hmcD : mcD.WellFormed := ⟨fun w hw => by
    simp only [mcD, List.mem_singleton] at hw; subst hw; exact hD.1, hD.2⟩
  have hcomp := composeMultiCircuit_wf henc hmcD
  exact ⟨hcomp.1 _ (List.get_mem _ _), hcomp.2⟩

/-- Exact gate-count formula: `(composeMultiInterpCircuit enc D).size = enc.size + D.size`. -/
theorem composeMultiInterpCircuit_size {n m : Nat} (enc : MultiCircuit n m) (D : InterpCircuit m) :
    (composeMultiInterpCircuit enc D).size = enc.size + D.size := by
  simp [composeMultiInterpCircuit, composeMultiCircuit, substMultiCircuit, InterpCircuit.size,
    MultiCircuit.size]
  omega

/-- Exact evaluation semantics:
`(composeMultiInterpCircuit enc D).eval a = D.eval (enc.evalAssign a)`. -/
theorem composeMultiInterpCircuit_eval {n m : Nat} {enc : MultiCircuit n m} {D : InterpCircuit m}
    (henc : enc.WellFormed) (hD : D.WellFormed) (a : Assignment n) :
    (composeMultiInterpCircuit enc D).eval a = D.eval (enc.evalAssign a) := by
  let mcD : MultiCircuit m 1 := ⟨D.gates, [D.output], rfl⟩
  have hmcD : mcD.WellFormed := ⟨fun w hw => by
    simp only [mcD, List.mem_singleton] at hw; subst hw; exact hD.1, hD.2⟩
  have hev := congrFun (composeMultiCircuit_evalAssign henc hmcD a) ⟨0, by omega⟩
  simpa [composeMultiInterpCircuit, MultiCircuit.evalAssign, InterpCircuit.eval, mcD] using hev

/-- **Non-uniform circuit effective simulation between `CNFProofSystem`s (`CNFEffSim P Q`):**
for all `(n, m, s)`, there exist polynomially bounded target dimensions `(n', m', s')` and a
polynomial-size well-formed `MultiCircuit` `E : MultiCircuit (codeVarCount n m) (codeVarCount n' m')`
mapping the bit code `cnfCode F m` of every `m`-clause CNF `F` over `n` variables to the bit code
`cnfCode F' m'` of an `m'`-clause CNF `F'` over `n'` variables that preserves satisfiability and
admits a `P`-refutation of size `≤ s'` whenever `F` has a `Q`-refutation of size `≤ s`. -/
def CNFEffSim (P Q : CNFProofSystem) : Prop :=
  ∃ c k : Nat, ∀ n m s : Nat,
    ∃ (n' m' s' : Nat) (E : MultiCircuit (codeVarCount n m) (codeVarCount n' m')),
      E.WellFormed ∧
      n' + m' + s' ≤ c * (n + m + s + 1) ^ k ∧
      E.size ≤ c * (n + m + s + 1) ^ k ∧
      ∀ F : CNF n, F.length = m →
        ∃ F' : CNF n', F'.length = m' ∧
          cnfCode F' m' = E.evalAssign (cnfCode F m) ∧
          ((∃ α : Assignment n, F.eval α = true) → ∃ α' : Assignment n', F'.eval α' = true) ∧
          ((∃ π : Q.Proof F, Q.size π ≤ s) → ∃ π' : P.Proof F', P.size π' ≤ s')

/-- Every standard size simulation `SizeSimulates P Q` induces a `CNFEffSim P Q` via the identity
multi-circuit `idMultiCircuit`. -/
theorem sizeSimulates_implies_cnfEffSim {P Q : CNFProofSystem} (h : SizeSimulates P Q) :
    CNFEffSim P Q := by
  obtain ⟨c, d, hsim⟩ := h
  refine ⟨c + 2, d + 2, fun n m s => ?_⟩
  let s' := c * (s + n + m + 1) ^ d
  let X := n + m + s + 1
  have hX : 1 ≤ X := Nat.succ_pos _
  refine ⟨n, m, s', idMultiCircuit (codeVarCount n m), idMultiCircuit_wf _, ?_, ?_,
    fun F hm => ⟨F, hm, by rw [idMultiCircuit_evalAssign], id, fun ⟨π, hπ⟩ => ?_⟩⟩
  · have h1 : n + m ≤ X ^ (d + 2) := by
      calc n + m ≤ X := by omega
        _ = X ^ 1 := (Nat.pow_one _).symm
        _ ≤ X ^ (d + 2) := Nat.pow_le_pow_right hX (by omega)
    have h2 : (s + n + m + 1) ^ d ≤ X ^ (d + 2) := by
      have heq : s + n + m + 1 = X := by omega
      rw [heq]
      exact Nat.pow_le_pow_right hX (by omega)
    have hs' : s' ≤ c * X ^ (d + 2) := Nat.mul_le_mul_left c h2
    have hpow : (c + 2) * X ^ (d + 2) = c * X ^ (d + 2) + 2 * X ^ (d + 2) := Nat.add_mul c 2 _
    change n + m + s' ≤ (c + 2) * X ^ (d + 2)
    omega
  · simp only [idMultiCircuit, MultiCircuit.size, List.length_nil, Nat.zero_add, codeVarCount]
    have hmn : m * n ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    have hsq : X * X ≤ X ^ (d + 2) := by
      rw [← Nat.pow_two]
      exact Nat.pow_le_pow_right hX (by omega)
    have h2 : m * n * 2 ≤ 2 * X ^ (d + 2) := by
      rw [Nat.mul_comm (m * n) 2]
      exact Nat.mul_le_mul_left 2 (Nat.le_trans hmn hsq)
    have hpow : (c + 2) * X ^ (d + 2) = c * X ^ (d + 2) + 2 * X ^ (d + 2) := Nat.add_mul c 2 _
    change m * n * 2 ≤ (c + 2) * X ^ (d + 2)
    omega
  · obtain ⟨π', hπ'⟩ := hsim π
    refine ⟨π', Nat.le_trans hπ' ?_⟩
    rw [hm]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- **Non-uniform weak-automatability transfer along `CNFEffSim` (`cnfWeakAutom_of_cnfEffSim`):**
if `P` effectively simulates `Q` on CNF bit codes (`CNFEffSim P Q`) and `P` is weakly automatable
(`WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P`), then `Q` is weakly automatable. -/
theorem cnfWeakAutom_of_cnfEffSim {P Q : CNFProofSystem}
    (hSim : CNFEffSim P Q) (hP : WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P) :
    WeakAutomatabilityAndReflectionCore.WeaklyAutomatable Q := by
  obtain ⟨cE, kE, hE⟩ := hSim
  obtain ⟨cP, kP, hDP⟩ := hP
  let C := cE + cP * (cE + 1) ^ kP
  let K := kE + kE * kP
  refine ⟨C, K, fun n m s => ?_⟩
  obtain ⟨n', m', s', E, hEwf, hDim, hEsz, hMap⟩ := hE n m s
  obtain ⟨D, hDwf, hDsz, hDsat, hDref⟩ := hDP n' m' s'
  refine ⟨composeMultiInterpCircuit E D, composeMultiInterpCircuit_wf hEwf hDwf, ?_,
    fun F hm hsat => ?_, fun F hm π hπ => ?_⟩
  · rw [composeMultiInterpCircuit_size]
    have hX : 1 ≤ n + m + s + 1 := Nat.succ_pos _
    have hsum : n' + m' + s' + 1 ≤ (cE + 1) * (n + m + s + 1) ^ kE :=
      add_one_le_succ_mul_pow hX hDim
    have hpow := Nat.pow_le_pow_left hsum kP
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hDbd : D.size ≤ (cP * (cE + 1) ^ kP) * (n + m + s + 1) ^ (kE * kP) := by
      calc D.size ≤ cP * (n' + m' + s' + 1) ^ kP := hDsz
        _ ≤ cP * ((cE + 1) ^ kP * (n + m + s + 1) ^ (kE * kP)) := Nat.mul_le_mul_left cP hpow
        _ = (cP * (cE + 1) ^ kP) * (n + m + s + 1) ^ (kE * kP) := (Nat.mul_assoc _ _ _).symm
    have h1 : (n + m + s + 1) ^ kE ≤ (n + m + s + 1) ^ K :=
      Nat.pow_le_pow_right hX (Nat.le_add_right kE (kE * kP))
    have h2 : (n + m + s + 1) ^ (kE * kP) ≤ (n + m + s + 1) ^ K :=
      Nat.pow_le_pow_right hX (Nat.le_add_left (kE * kP) kE)
    have hE' := Nat.le_trans hEsz (Nat.mul_le_mul_left cE h1)
    have hD' := Nat.le_trans hDbd (Nat.mul_le_mul_left (cP * (cE + 1) ^ kP) h2)
    dsimp only [C]
    rw [Nat.add_mul]
    omega
  · obtain ⟨F', hm', hcode, hsat', _⟩ := hMap F hm
    rw [composeMultiInterpCircuit_eval hEwf hDwf, ← hcode]
    exact hDsat F' hm' (hsat' hsat)
  · obtain ⟨F', hm', hcode, _, href'⟩ := hMap F hm
    obtain ⟨π', hπ'⟩ := href' ⟨π, hπ⟩
    rw [composeMultiInterpCircuit_eval hEwf hDwf, ← hcode]
    exact hDref F' hm' π' hπ'

/-- Non-uniform circuit automatability (`CircuitAutomatable P`) transfers downward across
`CNFEffSim P Q` to weak automatability of `Q`. -/
theorem cnfWeakAutom_of_cnfEffSim_circuitAutom {P Q : CNFProofSystem}
    (hSim : CNFEffSim P Q) (hP : CircuitAutomatable P) :
    WeakAutomatabilityAndReflectionCore.WeaklyAutomatable Q :=
  cnfWeakAutom_of_cnfEffSim hSim (circuitAutomatable_implies_weaklyAutomatable hP)

/-- **Upward transfer of `DAGRes` / `Res(k)` non-weak-automatability across `CNFEffSim`
(`effSim_dagRes_resK_non_weak_autom_transfer`):**
if `Res(2)` fails polynomial feasible interpolation (Atserias–Bonet barrier), then EVERY
`CNFProofSystem P` effectively simulating `DAGRes` or any `Res(k)` (`k ≥ 1`) is neither weakly
automatable nor circuit-automatable. -/
theorem effSim_dagRes_resK_non_weak_autom_transfer
    (hNoRes2 : ¬ AdmitsPolyFeasibleInterpolation (resKSystem 2)) :
    (∀ P : CNFProofSystem, CNFEffSim P dagResSystem →
      ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧ ¬ CircuitAutomatable P) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ P : CNFProofSystem, CNFEffSim P (resKSystem k) →
      ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧ ¬ CircuitAutomatable P) := by
  have hBar := non_interpolation_res2_blocks_weak_automatability_and_ac0Frege hNoRes2
  refine ⟨fun P hSim =>
      ⟨fun hW => hBar.1 (cnfWeakAutom_of_cnfEffSim hSim hW),
       fun hC => hBar.1 (cnfWeakAutom_of_cnfEffSim_circuitAutom hSim hC)⟩,
    fun k hk P hSim =>
      ⟨fun hW => hBar.2.1 k hk (cnfWeakAutom_of_cnfEffSim hSim hW),
       fun hC => hBar.2.1 k hk (cnfWeakAutom_of_cnfEffSim_circuitAutom hSim hC)⟩⟩

/-- **Upward transfer of the BDGMP (`2004`) `AC⁰`-Frege / `TC⁰`-Frege barrier across `CNFEffSim`
(`effSim_ac0Frege_non_weak_autom_transfer`):**
for every `q ≥ 1`, there exists `d₀ ≥ 1` such that under `DiffieHellmanBitSubexpHard q`, EVERY
`CNFProofSystem P` effectively simulating `AC⁰_d`-Frege or `TC⁰_d`-Frege (`d ≥ d₀`) is neither
weakly automatable nor circuit-automatable. -/
theorem effSim_ac0Frege_non_weak_autom_transfer (q : Nat) (hq : 1 ≤ q) :
    ∃ d₀ : Nat, 1 ≤ d₀ ∧
      (DiffieHellmanBitSubexpHard q →
        ∀ d : Nat, d₀ ≤ d → ∀ P : CNFProofSystem,
          (CNFEffSim P (ac0PKFregeSystem d) →
            ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧
            ¬ CircuitAutomatable P) ∧
          (CNFEffSim P (tc0PKFregeSystem d) →
            ¬ WeakAutomatabilityAndReflectionCore.WeaklyAutomatable P ∧
            ¬ CircuitAutomatable P)) := by
  obtain ⟨d₀, _, hd₀, _, hBar⟩ := bdgmp_ac0_frege_phase_cliff_pillar.2.2.2 q hq
  refine ⟨d₀, hd₀, fun hHard d hd P => ?_⟩
  have hD := hBar hHard d hd
  refine ⟨fun hSim =>
      ⟨fun hW => hD.2.1 (cnfWeakAutom_of_cnfEffSim hSim hW),
       fun hC => hD.2.1 (cnfWeakAutom_of_cnfEffSim_circuitAutom hSim hC)⟩,
    fun hSim =>
      ⟨fun hW => hD.2.2.2.2.1 (cnfWeakAutom_of_cnfEffSim hSim hW),
       fun hC => hD.2.2.2.2.1 (cnfWeakAutom_of_cnfEffSim_circuitAutom hSim hC)⟩⟩

end NonUniformCNFEffSim

/-! ## Section 3: Pitassi–Santhanam `G_0` / `EF` / `G_1^*` Effective-Simulation Bridge -/

section G0EFBridge

/-- Tree-like `G_1^*` (`GStarProof 1`) polynomially simulates a `CircuitProofSystem Q`: every
accepted `Q`-proof of `encodeFormula φ₀` (`fsize φ₀ ≤ n + 1`) yields a `G_1^*` proof of
`[fregeToQForm φ₀]` whose step count is bounded by a fixed polynomial in `n, m`. -/
def G1StarSimulates (Q : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ (n m : Nat) (φ₀ : FregeFormula n),
    fsize φ₀ ≤ n + 1 → ∀ π₀ : List Bool, Q.accepts n m (encodeFormula φ₀) π₀ = true →
      ∃ p : GStarProof 1 [] [fregeToQForm φ₀], gStarStepCount p ≤ f n m

/-- Quantifier-free DAG sequent calculus `G_0` (`GDAGProof 0`) proves the reflection formula
`rfnFormula Q n m` in size `≤ s`. -/
def G0ProvesRfn (Q : CircuitProofSystem) (n m s : Nat) : Prop :=
  ∃ p : GDAGProof 0 [] [fregeToQForm (rfnFormula Q n m)], gDagSize p ≤ s

/-- `G_0` has polynomial-size proofs of the propositional reflection principle `rfnFormula Q n m`. -/
def HasPolyG0Rfn (Q : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ n m : Nat, G0ProvesRfn Q n m (f n m)

/-- **Reflection-to-Simulation Bridge for `EF` and `G_1^*` (`ef_and_g1Star_simulate_of_poly_rfn`):**
for any polynomial-size circuit proof system `Q`, polynomial-size `EF` provability of `rfnFormula Q`
(`HasPolyRfn Q`) implies that BOTH `EF` (`EFPSimulates Q`) and tree-like `G_1^*`
(`G1StarSimulates Q`) polynomially simulate `Q`. In particular, `EF` and `G_1^*` unconditionally
simulate `efCodeSystem`. -/
theorem ef_and_g1Star_simulate_of_poly_rfn {Q : CircuitProofSystem}
    (hQ : PolyCircuitSystem Q) (hRfn : HasPolyRfn Q) :
    EFPSimulates Q ∧ G1StarSimulates Q := by
  have hEF : EFPSimulates Q := ef_proves_rfn_implies_ef_p_simulates hQ hRfn
  obtain ⟨f, hf, hSim⟩ := hEF
  have hf' : PolyB (fun n m => 14 * f n m + 1) := by
    obtain ⟨C, K, hC⟩ := hf
    refine ⟨14 * C + 1, K, fun n m => ?_⟩
    have h1 : 1 ≤ (n + m + 2) ^ K := Nat.one_le_pow K _ (by omega)
    have hfm : 14 * f n m ≤ (14 * C) * (n + m + 2) ^ K := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 14 (hC n m)
    dsimp only
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨⟨f, hf, hSim⟩, fun n m => 14 * f n m + 1, hf', fun n m φ₀ hsz π₀ hacc => ?_⟩
  obtain ⟨π, hπ⟩ := hSim n m φ₀ hsz π₀ hacc
  have h1 : gStarStepCount (g1StarOfEF π) ≤ 14 * π.size + 1 := g1Star_p_simulates_ef π
  exact ⟨g1StarOfEF π, by dsimp only; omega⟩

/-- **`G_0` reflection compiles to `EF` reflection and `EF` / `G_1^*` simulation
(`g0_proves_rfn_implies_ef_and_g1Star_simulate`):**
if `G_0` (`GDAGProof 0`) proves `rfnFormula Q n m` in polynomial size (`HasPolyG0Rfn Q`), then
extension-free `EF` (`extCount = 0`) proves `rfnFormula Q n m` in polynomial size (`HasPolyRfn Q`),
and hence both `EF` and `G_1^*` polynomially simulate `Q`. -/
theorem g0_proves_rfn_implies_ef_and_g1Star_simulate {Q : CircuitProofSystem}
    (hQ : PolyCircuitSystem Q) (hG0 : HasPolyG0Rfn Q) :
    HasPolyRfn Q ∧ EFPSimulates Q ∧ G1StarSimulates Q := by
  obtain ⟨f, hf, hPrf⟩ := hG0
  have hRfn : HasPolyRfn Q := by
    let g : Nat → Nat → Nat := fun n m => 5 * g0SchemaMax * f n m + g0SchemaMax + 8
    have hg : PolyB g := by
      obtain ⟨C, K, hC⟩ := hf
      refine ⟨5 * g0SchemaMax * C + g0SchemaMax + 8, K, fun n m => ?_⟩
      have h1 : 1 ≤ (n + m + 2) ^ K := Nat.one_le_pow K _ (by omega)
      have hfm : (5 * g0SchemaMax) * f n m ≤ (5 * g0SchemaMax * C) * (n + m + 2) ^ K := by
        calc (5 * g0SchemaMax) * f n m
            ≤ (5 * g0SchemaMax) * (C * (n + m + 2) ^ K) := Nat.mul_le_mul_left _ (hC n m)
          _ = (5 * g0SchemaMax * C) * (n + m + 2) ^ K := (Nat.mul_assoc _ _ _).symm
      have hg0 : g0SchemaMax + 8 ≤ (g0SchemaMax + 8) * (n + m + 2) ^ K :=
        Nat.le_mul_of_pos_right _ h1
      dsimp only [g]
      have hdist : (5 * g0SchemaMax * C + g0SchemaMax + 8) * (n + m + 2) ^ K =
          (5 * g0SchemaMax * C) * (n + m + 2) ^ K + (g0SchemaMax + 8) * (n + m + 2) ^ K := by
        rw [Nat.add_assoc (5 * g0SchemaMax * C) g0SchemaMax 8, Nat.add_mul]
      omega
    refine ⟨g, hg, fun n m => ?_⟩
    obtain ⟨p, hp⟩ := hPrf n m
    obtain ⟨d, _, hdSz⟩ := g0_p_equiv_ef_frege.2.2.1 (rfnW Q n m) p
    let φ := rfnFormula Q n m
    have hq : qToFrege (rfnW Q n m) (seqToForm [] [fregeToQForm φ]) =
        fregeTop.imp φ.neg.neg := by
      simp [seqToForm, qConj, qDisj, qToFrege, qToFrege_fregeToQForm, fregeOr, FregeFormula.neg]
    have hcastSize : ∀ {A B : FregeFormula (rfnW Q n m)} (h : A = B)
        (d' : EFDeriv ([] : List (FregeFormula (rfnW Q n m))) A), (h ▸ d').size = d'.size := by
      intro _ _ h _; cases h; rfl
    let dImp : EFDeriv ([] : List (FregeFormula (rfnW Q n m))) (fregeTop.imp φ.neg.neg) :=
      hq ▸ d
    have hdImp_sz : dImp.size = d.size := hcastSize hq d
    let dTop : EFDeriv ([] : List (FregeFormula (rfnW Q n m))) fregeTop :=
      efDeriv_id [] .falsum
    have hdTop_sz : dTop.size = 5 := efDeriv_id_size [] .falsum
    let dOr : EFDeriv ([] : List (FregeFormula (rfnW Q n m))) φ.neg.neg :=
      efDeriv_mp dTop dImp
    let dDN : EFDeriv ([] : List (FregeFormula (rfnW Q n m))) (φ.neg.neg.imp φ) :=
      efDeriv_axDN [] φ
    have hdDN_sz : dDN.size = 1 := rfl
    let dFinal : EFDeriv ([] : List (FregeFormula (rfnW Q n m))) φ :=
      efDeriv_mp dOr dDN
    refine ⟨dFinal, ?_⟩
    have hSz : dFinal.size = dTop.size + dImp.size + 1 + dDN.size + 1 := by
      dsimp only [dFinal, dOr]
      rw [efDeriv_mp_size, efDeriv_mp_size]
    rw [hSz, hdTop_sz, hdImp_sz, hdDN_sz]
    dsimp only [g]
    have hmul := Nat.mul_le_mul_left (5 * g0SchemaMax) hp
    omega
  have hSim := ef_and_g1Star_simulate_of_poly_rfn hQ hRfn
  exact ⟨hRfn, hSim.1, hSim.2⟩

/-- Explicit list of forward and backward extension axiom formulas `e_j → D_j` and `D_j → e_j`
for `j < m` over `n + m` variables. -/
def efExtAxiomHyps {n m : Nat} (extDefs : List (FregeFormula (n + m))) :
    List (FregeFormula (n + m)) :=
  (List.finRange m).flatMap fun j =>
    let v : FregeFormula (n + m) := .var ⟨n + j.val, by omega⟩
    let D := extDefs.getD j.val .falsum
    [v.imp D, D.imp v]

private theorem extFwd_mem_efExtAxiomHyps {n m : Nat} (extDefs : List (FregeFormula (n + m)))
    {i : Nat} (hi : i < m) :
    ((FregeFormula.var ⟨n + i, by omega⟩).imp (extDefs.getD i .falsum)) ∈
      efExtAxiomHyps extDefs := by
  unfold efExtAxiomHyps
  rw [List.mem_flatMap]
  exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp⟩

private theorem extBwd_mem_efExtAxiomHyps {n m : Nat} (extDefs : List (FregeFormula (n + m)))
    {i : Nat} (hi : i < m) :
    ((extDefs.getD i .falsum).imp (FregeFormula.var ⟨n + i, by omega⟩)) ∈
      efExtAxiomHyps extDefs := by
  unfold efExtAxiomHyps
  rw [List.mem_flatMap]
  exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp⟩

/-- **Exact tautology preservation for extension-hypothesis augmentation (`efExtAxiomHyps_taut_iff`):**
for any acyclic extension definitions `extDefs`, `hyps ⊨ goal` over `n` variables holds **if and
only if** `hyps.map (liftFormula m) ++ efExtAxiomHyps extDefs ⊨ liftFormula m goal` over `n + m`
variables. -/
theorem efExtAxiomHyps_taut_iff {n m : Nat} (hyps : List (FregeFormula n))
    (goal : FregeFormula n) (extDefs : List (FregeFormula (n + m)))
    (hLen : extDefs.length = m) (hVal : extDefsValid n m 0 extDefs = true) :
    (∀ a : Assignment n, (∀ h ∈ hyps, h.eval a = true) → goal.eval a = true) ↔
      (∀ b : Assignment (n + m),
        (∀ h ∈ hyps.map (liftFormula m) ++ efExtAxiomHyps extDefs, h.eval b = true) →
        (liftFormula m goal).eval b = true) := by
  constructor
  · intro hTaut b hb
    have hBase : ∀ h ∈ hyps, h.eval (fun v => b (Fin.castAdd m v)) = true := by
      intro h hh
      have := hb (liftFormula m h) (List.mem_append_left _ (List.mem_map_of_mem hh))
      rwa [liftFormula_eval] at this
    rw [liftFormula_eval]
    exact hTaut (fun v => b (Fin.castAdd m v)) hBase
  · intro hExt a ha
    let b := extendAssign a extDefs
    have hbaseEq : (fun v => b (Fin.castAdd m v)) = a := funext (extendAssign_base a extDefs)
    have hb : ∀ h ∈ hyps.map (liftFormula m) ++ efExtAxiomHyps extDefs, h.eval b = true := by
      intro h hh
      rcases List.mem_append.mp hh with h1 | h2
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp h1
        rw [liftFormula_eval, hbaseEq]
        exact ha φ hφ
      · unfold efExtAxiomHyps at h2
        rw [List.mem_flatMap] at h2
        obtain ⟨j, _, hj⟩ := h2
        have hEq := extendAssign_ext a extDefs hLen hVal j.val j.isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · simp only [FregeFormula.eval, b] at hEq ⊢
          rw [hEq]
          cases (extDefs.getD j.val .falsum).eval (extendAssign a extDefs) <;> rfl
        · simp only [FregeFormula.eval, b] at hEq ⊢
          rw [hEq]
          cases (extDefs.getD j.val .falsum).eval (extendAssign a extDefs) <;> rfl
    have hres := hExt b hb
    rw [liftFormula_eval, hbaseEq] at hres
    exact hres

/-- Translate an `EFStep n m` (using extension axioms `extFwd`/`extBwd`) into an extension-free
`EFStep (n + m) 0` whose hypotheses include `efExtAxiomHyps extDefs`. -/
def efStepToExtFree {n m : Nat} (extDefs : List (FregeFormula (n + m))) :
    EFStep n m → EFStep (n + m) 0
  | .hyp φ => .hyp (liftFormula m φ)
  | .extFwd i =>
      if h : i < m then
        .hyp ((FregeFormula.var ⟨n + i, by omega⟩).imp (extDefs.getD i .falsum))
      else .hyp .falsum
  | .extBwd i =>
      if h : i < m then
        .hyp ((extDefs.getD i .falsum).imp (FregeFormula.var ⟨n + i, by omega⟩))
      else .hyp .falsum
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j

private theorem liftFormula_zero_eq {N : Nat} : ∀ φ : FregeFormula N, liftFormula 0 φ = φ
  | .var _ => rfl
  | .falsum => rfl
  | .imp a b => congrArg₂ FregeFormula.imp (liftFormula_zero_eq a) (liftFormula_zero_eq b)

private theorem efStepToExtFree_formula {n m : Nat} (extDefs : List (FregeFormula (n + m)))
    (prev : List (FregeFormula (n + m))) (s : EFStep n m) :
    EFStep.formula ([] : List (FregeFormula ((n + m) + 0))) prev (efStepToExtFree extDefs s) =
      EFStep.formula extDefs prev s := by
  cases s with
  | hyp φ => exact liftFormula_zero_eq _
  | extFwd i =>
      dsimp only [efStepToExtFree, EFStep.formula]
      split_ifs with h <;> exact liftFormula_zero_eq _
  | extBwd i =>
      dsimp only [efStepToExtFree, EFStep.formula]
      split_ifs with h <;> exact liftFormula_zero_eq _
  | axK _ _ => rfl
  | axS _ _ _ => rfl
  | axDN _ => rfl
  | mp _ j =>
      dsimp only [efStepToExtFree, EFStep.formula]
      cases prev.getD j .falsum <;> rfl

private theorem efStepToExtFree_isValid {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (prev : List (FregeFormula (n + m)))
    (s : EFStep n m) (hs : s.isValid hyps extDefs prev = true) :
    EFStep.isValid (hyps.map (liftFormula m) ++ efExtAxiomHyps extDefs)
      ([] : List (FregeFormula ((n + m) + 0))) prev (efStepToExtFree extDefs s) = true := by
  cases s with
  | hyp φ =>
      simp only [EFStep.isValid, decide_eq_true_eq] at hs
      simp only [efStepToExtFree, EFStep.isValid, decide_eq_true_eq]
      exact List.mem_append_left _ (List.mem_map_of_mem hs)
  | extFwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [efStepToExtFree, hs.1, ↓reduceDIte, EFStep.isValid, decide_eq_true_eq]
      exact List.mem_append_right _ (extFwd_mem_efExtAxiomHyps extDefs hs.1)
  | extBwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [efStepToExtFree, hs.1, ↓reduceDIte, EFStep.isValid, decide_eq_true_eq]
      exact List.mem_append_right _ (extBwd_mem_efExtAxiomHyps extDefs hs.1)
  | axK _ _ => rfl
  | axS _ _ _ => rfl
  | axDN _ => rfl
  | mp i j =>
      dsimp only [efStepToExtFree, EFStep.isValid] at hs ⊢
      cases h : prev.getD j .falsum <;> simp only [h] at hs ⊢ <;> exact hs

private theorem efStepsToExtFree_run {n m : Nat} (extDefs : List (FregeFormula (n + m))) :
    ∀ (prev : List (FregeFormula (n + m))) (ss : List (EFStep n m)),
      efRun ([] : List (FregeFormula ((n + m) + 0))) prev (ss.map (efStepToExtFree extDefs)) =
        efRun extDefs prev ss
  | _, [] => rfl
  | prev, s :: ss => by
      simp only [List.map_cons, efRun, efStepToExtFree_formula]
      exact efStepsToExtFree_run extDefs _ ss

private theorem efStepsToExtFree_valid {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) :
    ∀ (prev : List (FregeFormula (n + m))) (ss : List (EFStep n m)),
      efStepsValid hyps extDefs prev ss = true →
      efStepsValid (hyps.map (liftFormula m) ++ efExtAxiomHyps extDefs)
        ([] : List (FregeFormula ((n + m) + 0))) prev
        (ss.map (efStepToExtFree extDefs)) = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [efStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, efStepsValid, Bool.and_eq_true, efStepToExtFree_formula]
      exact ⟨efStepToExtFree_isValid hyps extDefs prev s hv.1,
        efStepsToExtFree_valid hyps extDefs _ ss hv.2⟩

/-- **Linear `G_0` simulation of `EF` under extension hypotheses
(`g0_simulates_ef_under_ext_hypotheses`):**
every Extended Frege derivation `d : EFDeriv hyps goal` compiles constructively into an
extension-free `EFDeriv` (`extCount = 0`) and a quantifier-free `G_0` (`GDAGProof 0`) derivation
whose antecedent augments `hyps` with the tautology-preserving extension axioms
`efExtAxiomHyps d.extDefs`, with linear step bound `gDagStepCount ≤ 13 * d.size`. -/
theorem g0_simulates_ef_under_ext_hypotheses {n : Nat} {hyps : List (FregeFormula n)}
    {goal : FregeFormula n} (d : EFDeriv hyps goal) :
    let hypsExt := hyps.map (liftFormula d.extCount) ++ efExtAxiomHyps d.extDefs
    let goalExt := liftFormula d.extCount goal
    ((∀ a : Assignment n, (∀ h ∈ hyps, h.eval a = true) → goal.eval a = true) ↔
      (∀ b : Assignment (n + d.extCount),
        (∀ h ∈ hypsExt, h.eval b = true) → goalExt.eval b = true)) ∧
    (∃ d0 : EFDeriv hypsExt goalExt, d0.extCount = 0 ∧ d0.size ≤ d.size) ∧
    (∃ p : GDAGProof 0 (hypsExt.map fregeToQForm) [fregeToQForm goalExt],
      gDagStepCount p ≤ 13 * d.size) := by
  let hypsExt := hyps.map (liftFormula d.extCount) ++ efExtAxiomHyps d.extDefs
  let goalExt := liftFormula d.extCount goal
  let d0 : EFDeriv hypsExt goalExt :=
    { extCount := 0
      extDefs := []
      extLen := rfl
      extValid := rfl
      steps := d.steps.map (efStepToExtFree d.extDefs)
      valid := efStepsToExtFree_valid hyps d.extDefs [] d.steps d.valid
      nonempty := by simp [d.nonempty]
      last_eq := by
        rw [List.length_map, efStepsToExtFree_run, d.last_eq, liftFormula_zero_eq] }
  have hd0_sz : d0.size ≤ d.size := by
    simp only [d0, EFDeriv.size, List.length_map, Nat.zero_add]
    omega
  obtain ⟨p, hp⟩ := g0_p_equiv_ef_frege.1 d0 rfl
  exact ⟨efExtAxiomHyps_taut_iff hyps goal d.extDefs d.extLen d.extValid,
    ⟨d0, rfl, hd0_sz⟩, ⟨p, Nat.le_trans hp (Nat.mul_le_mul_left 13 hd0_sz)⟩⟩

end G0EFBridge

/-! ## Section 4: Frege vs. Extended Frege Effective-Simulation Barrier Boundary -/

section FregeVsEFBarrier

/-- **Wrapper-closed effective-simulation collapse (`effPSim_iff_pSim_of_wrapClosed`):**
for any proof system `F` closed under its own polynomial-time truth-preserving effective wrappers
(`∀ f, pSimulates F (wrapEffVerifier F f)`), effective `p`-simulation of `E` by `F` collapses to
standard Cook–Reckhow `p`-simulation `pSimulates F E`. -/
theorem effPSim_iff_pSim_of_wrapClosed {F E : CookReckhowVerifier}
    (hClosed : ∀ (f : Word → Word) (hf : CorePolyTimeFn f)
      (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))),
      OptimalProofSystems.pSimulates F (wrapEffVerifier F f hf hcorr)) :
    EffPSim F E ↔ OptimalProofSystems.pSimulates F E := by
  constructor
  · rintro ⟨f, hVia⟩
    have hf : CorePolyTimeFn f := hVia.1
    have hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)) := hVia.2.1
    have hW := effPSimVia_implies_wrap_pSimulates hf hcorr hVia
    obtain ⟨g₁, hg₁BM, hsim₁⟩ := hClosed f hf hcorr
    obtain ⟨g₂, hg₂BM, hsim₂⟩ := hW
    have hg₁ := (corePolyTimeFn_iff_polyTimeBlockMap g₁).mpr hg₁BM
    have hg₂ := (corePolyTimeFn_iff_polyTimeBlockMap g₂).mpr hg₂BM
    let g : Word → Word := fun z => g₁ (pairProof (pairFst z) (g₂ z))
    have hg : CorePolyTimeFn g := core_comp hg₁ (core_pairProof_of core_pairFst hg₂)
    refine ⟨g, (corePolyTimeFn_iff_polyTimeBlockMap g).mp hg, fun x π hacc => ?_⟩
    simpa [g] using hsim₁ x (g₂ (pairProof x π)) (hsim₂ x π hacc)
  · exact pSim_implies_effPSim

/-- **Frege vs. Extended Frege Effective-Simulation Barrier Boundary
(`frege_vs_ef_effective_simulation_barrier`):**
transparently unites the unconditional structural equivalences and conditional cryptographic /
disjoint-`NP`-pair barriers governing Frege (`G_0`) versus Extended Frege (`EF` / `G_1^*` / `ER`):
1. **Unconditional equivalences:** `G_0 ≡_p Frege`, `G_1^* ≡_p EF`, and `ER ≡_p EF`;
2. **Unconditional `G_0` / `EF` reflection bridge:** polynomial-size `G_0` proofs of `rfnFormula Q`
   imply `HasPolyRfn Q`, `EFPSimulates Q`, and `G1StarSimulates Q`, while every `EFDeriv` compiles
   linearly into `G_0` under its tautology-preserving extension hypotheses;
3. **Unconditional wrapper-closure collapse & automatizability transfer:** any wrapper-closed
   verifier `F` satisfies `EffPSim F E ↔ pSimulates F E`, and any `EffSim F E` transfers weak
   automatability (and automatability) of `F` downward to weak automatability of `E`;
4. **Conditional non-automatability & non-interpolation barriers:** under
   `SuperPolyDisjointPairHard (concreteEFTFNPCanonPair botCircuitTFNP)`, NO proof system `F`
   effectively simulating any `EF`-simulating verifier `E` can be automatable or weakly
   automatable, and under `DiffieHellmanBitHardness`, Frege fails polynomial feasible interpolation.

Scope note: Whether Frege (`G_0`) `p`-simulates or effectively `p`-simulates Extended Frege without
additional reflection or closure hypotheses remains an open problem and is not claimed here. -/
theorem frege_vs_ef_effective_simulation_barrier :
    -- (1) Unconditional equivalences: G_0 ≡_p Frege, G_1^* ≡_p EF, ER ≡_p EF
    ((∀ {n : Nat} {cnf : CNF n} (π : FregeProof cnf),
        ∃ p : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
          gDagStepCount p ≤ 13 * π.size + 2) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : EFProof cnf),
        ∃ p : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
          gStarStepCount p ≤ 14 * π.size + 3) ∧
      (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem)) ∧
    -- (2) Unconditional reflection bridge & extension-hypothesis G_0 simulation
    ((∀ Q : CircuitProofSystem, PolyCircuitSystem Q → HasPolyG0Rfn Q →
        HasPolyRfn Q ∧ EFPSimulates Q ∧ G1StarSimulates Q) ∧
      (efCodeSystem.Sound ∧
        ∀ n m : Nat, EFProvesRfn efCodeSystem n m (15000000 * (n + m + 2) ^ 3))) ∧
    -- (3) Unconditional wrapper-closure collapse & downward weak-automatability transfer
    ((∀ F E : CookReckhowVerifier,
        (∀ (f : Word → Word) (hf : CorePolyTimeFn f)
          (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))),
          OptimalProofSystems.pSimulates F (wrapEffVerifier F f hf hcorr)) →
        (EffPSim F E ↔ OptimalProofSystems.pSimulates F E)) ∧
      (∀ F E : CookReckhowVerifier, EffSim F E →
        ProofAutomatabilityCore.Automatable F → ProofAutomatabilityCore.WeaklyAutomatable E)) ∧
    -- (4) Conditional barriers (EF disjoint-NP-pair hardness & DH Frege non-interpolation)
    ((SuperPolyDisjointPairHard
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair botCircuitTFNP) →
        ∀ F E : CookReckhowVerifier, SimulatesEF E → EffSim F E →
          ¬ ProofAutomatabilityCore.WeaklyAutomatable F ∧
          ¬ ProofAutomatabilityCore.Automatable F) ∧
      (PNP.BonetPitassiRazFregeBarrier.DiffieHellmanBitHardness →
        ¬ AdmitsPolyFeasibleInterpolation PNP.FregeTreeAndLogDepth.dagFregeCNFSystem ∧
        ¬ AdmitsPolyFeasibleInterpolation PNP.FregeTreeAndLogDepth.treeFregeCNFSystem ∧
        ∃ C₁ C₂ : Nat,
          ¬ AdmitsPolyFeasibleInterpolation
            (PNP.FregeTreeAndLogDepth.logDepthFregeCNFSystem C₁ C₂))) :=
  ⟨⟨g0_p_equiv_ef_frege.2.1, g1Star_p_equiv_ef.2.1, er_p_equiv_ef⟩,
   ⟨fun _ hQ hG0 => g0_proves_rfn_implies_ef_and_g1Star_simulate hQ hG0,
    ⟨efCodeSystem_sound, ef_proves_own_reflection_cubic⟩⟩,
   ⟨fun _ _ hC => effPSim_iff_pSim_of_wrapClosed hC,
    fun _ _ hSim hA => weakAutom_of_effSim_autom hSim hA⟩,
   ⟨fun hHard _ _ hE hFE => effSim_ef_not_automatable_of_hard_disjoint_pair hHard hE hFE,
    bonet_pitassi_raz_and_ef_automatability_horizon.2.1⟩⟩

end FregeVsEFBarrier

end PNP.PitassiSanthanamAutomAndQBFBridge
