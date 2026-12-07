/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakCryptographicAndOracleSeparations
import PNP.ProofComplexityDiagonalizationAtlas
import PNP.DisjNPAndFiniteConsistencyAtlas

/-!
# Atlas: Incompleteness in the Finite Domain

This capstone module bundles the results of `PNP.FiniteDomainIncompletenessConjecturesCore`,
`PNP.PudlakFiniteConsistencyTower`, and `PNP.PudlakCryptographicAndOracleSeparations` on
Pudlák's programme *Incompleteness in the Finite Domain* (*Bull. Symbolic Logic* 23(4), 2017)
with the published atlases `PNP.ProofComplexityDiagonalizationAtlas` and
`PNP.DisjNPAndFiniteConsistencyAtlas`, the optimality theory of `PNP.OptimalProofSystems` and
`PNP.CanonicalPairsAndOptimalSystems`, and the syntactic `TFNP` separation of
`PNP.TFNPUniversalQ4`.

## Main results

1. **Collapse consequences (`pEqNP_refutes_all_conjectures`, `disj_implies_lower_conjectures`):**
   `P = NP` refutes `DISJ`, `CON`, `CON_p`, `SAT^c`, `SAT`, and `NE` at once, and `DISJ` implies
   `CON`, `CON_p`, `SAT`, and `NE`.
2. **The conjecture web (`finite_domain_conjecture_web_atlas`):** the unconditional arrows, the
   positive collapse chain, and the interface arrows of Pudlák's diagram.
3. **Finite consistency (`finite_consistency_atlas`):** Pudlák's quantitative finite
   incompleteness for all first-order finitistic systems, the concrete tower
   `T ⊊_p T + ∀x Con_T(x)`, strict consistency towers of proof relations, the consistency
   criterion for optimality, and the canonical form of complete disjoint `NP` pairs.
4. **Cryptographic and weak-system bridges (`cryptographic_and_weak_system_atlas`):** hard-core
   hardness gives hard disjoint `NP` pairs and rules out weakly automatizable optimal systems,
   one-way permutations give total search problems outside `FP`, and `Res(k)` cannot reflect
   `Res(k + 1)`.
5. **Grand atlas (`finite_domain_incompleteness_atlas`):** the conjunction of the above with the
   published proof-complexity diagonalization atlas and the disjoint `NP` pair / finite
   consistency atlas.

## Scope

No conjecture of the web is claimed. Interface hypotheses appear only as explicit antecedents.
-/

set_option autoImplicit false

namespace PNP.FiniteDomainIncompletenessAtlas

open PNP.OptimalProofSystems
open PNP.PV1BoundedArithmetic (PolyBound bitLen)
open PNP.PudlakFinitisticConsistencyBounds
open PNP.DisjointNPPairsCore (DisjNPPair DisjNPEquiv IsSeparableInP IsSeparableInPPoly)
open PNP.CanonicalPairsAndOptimalSystems (canonicalPair IsWeaklyAutomatizable
  HasPPolyCanonicalSeparator)
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.FiniteDomainIncompletenessConjecturesCore
open PNP.PudlakFiniteConsistencyTower
open PNP.PudlakCryptographicAndOracleSeparations
open PNP.KrajicekDiagonalizationHierarchy (addRef ofCNFSystem)
open PNP.ResKCoreAndHierarchy (resKSystem)

/-! ## Section 1: Collapse Consequences -/

/-- **`P = NP` refutes every conjecture of the web except `TFNP`:** it yields an optimal and a
`p`-optimal propositional proof system, a `p`-optimal proof system for `SAT`, a polynomially
bounded proof system, and a complete disjoint `NP` pair. -/
theorem pEqNP_refutes_all_conjectures (h : PeqNP) :
    ¬ ConjDISJ ∧ ¬ ConjCON ∧ ¬ ConjCONp ∧ ¬ ConjSATc ∧ ¬ ConjSAT ∧ ¬ ConjNE :=
  ⟨fun hD => conjDISJ_imp_conjNE hD h, fun hC => conjCON_imp_conjNE hC h,
   fun hC => conjCONp_imp_conjNE hC h, fun hS => conjSATc_imp_conjNE hS h,
   fun hS => conjSAT_imp_conjNE hS h, fun hN => hN h⟩

/-- **`DISJ` is the strongest conjecture of the unconditional chain:** it implies `CON`, `CON_p`,
`SAT`, and `NE`. -/
theorem disj_implies_lower_conjectures (h : ConjDISJ) :
    ConjCON ∧ ConjCONp ∧ ConjSAT ∧ ConjNE :=
  ⟨conjDISJ_imp_conjCON h, conjDISJ_imp_conjCONp h, conjDISJ_imp_conjSAT h,
   conjDISJ_imp_conjNE h⟩

/-- Under `TFNP` and the `p`-optimal-`SAT` interface, `SAT^c` and `NE` hold. -/
theorem tfnp_implies_lower_conjectures_of_bridge (hB : POptimalSATCompleteTFNPBridge)
    (h : ConjTFNP) : ConjSATc ∧ ConjNE ∧ ¬ TFNPInFP :=
  ⟨conjTFNP_imp_conjSATc_of_bridge hB h, conjTFNP_imp_conjNE_of_satc_bridge hB h,
   conjTFNP_imp_not_tfnpInFP h⟩

/-! ## Section 2: The Conjecture Web -/

/-- **Atlas of the conjecture web:** the unconditional arrows, the positive collapse chain, the
interface arrows, and the collapse consequences of `P = NP`. -/
theorem finite_domain_conjecture_web_atlas :
    (type_of% pudlak_conjecture_implication_web) ∧
    (type_of% pudlak_positive_collapse_chain) ∧
    (type_of% pudlak_conjecture_interface_web) ∧
    (PeqNP → ¬ ConjDISJ ∧ ¬ ConjCON ∧ ¬ ConjCONp ∧ ¬ ConjSATc ∧ ¬ ConjSAT ∧ ¬ ConjNE) ∧
    (ConjDISJ → ConjCON ∧ ConjCONp ∧ ConjSAT ∧ ConjNE) :=
  ⟨pudlak_conjecture_implication_web, pudlak_positive_collapse_chain,
   pudlak_conjecture_interface_web, pEqNP_refutes_all_conjectures,
   disj_implies_lower_conjectures⟩

/-! ## Section 3: Finite Consistency -/

/-- **Atlas of finite consistency:** quantitative finite incompleteness for every linear- and
polynomial-overhead finitistic system, the concrete tower `T ⊊_p T + ∀x Con_T(x)`, the strict
consistency tower of proof relations, the consistency criterion for optimality, and the
canonical form of complete disjoint `NP` pairs. -/
theorem finite_consistency_atlas :
    (type_of% @pudlak_finite_incompleteness_tower) ∧
    (type_of% @poly_finite_incompleteness_tower) ∧
    (type_of% reflProof_consistency_tower) ∧
    (∀ (L : PropLanguage) (Cs : ConScheme L) (P : ProofRel L),
      (∀ i : Nat, ¬ PolyProvesCon (iterCon Cs P i) (Cs (iterCon Cs P i))) →
        ∀ i j : Nat, i < j → ¬ Simulates (iterCon Cs P i) (iterCon Cs P j)) ∧
    (∀ (L : PropLanguage) (D : ConsistencyCriterionData L),
      (∃ U : ProofRel L, D.Prv U ∧ OptimalIn D.Adm U) ↔
        ∃ U : ProofRel L, D.Prv U ∧ UniversalForConsistency D U) ∧
    (UniversalForConsistency semConsistencyCriterion truthRel) ∧
    (ExistsCompleteDisjNP ↔
      ∃ V : CookReckhowVerifier, IsCompleteDisjNPPair (canonicalPair V)) ∧
    (∀ P : DisjNPPair, IsCompleteDisjNPPair P →
      ∃ V : CookReckhowVerifier, DisjNPEquiv P (canonicalPair V) ∧
        IsCompleteDisjNPPair (canonicalPair V)) :=
  ⟨pudlak_finite_incompleteness_tower, poly_finite_incompleteness_tower,
   reflProof_consistency_tower,
   fun _ Cs P h _ _ hij => iterCon_strict_hierarchy Cs P h hij,
   fun _ D => optimal_iff_universal_finite_consistency D,
   sem_truthRel_universal_and_optimal.1,
   disj_complete_iff_universal_ref_pair,
   fun _ hP => complete_disjNP_equiv_canonicalPair hP⟩

/-! ## Section 4: Cryptographic and Weak-System Bridges -/

/-- **Atlas of cryptographic and weak-system bridges.** -/
theorem cryptographic_and_weak_system_atlas :
    (∀ F : InjectiveWithPredicate, HardcoreHard F →
      ¬ IsSeparableInPPoly (owfPair F) ∧ ¬ IsSeparableInP (owfPair F)) ∧
    (∀ F : InjectiveWithPredicate, HardcoreHard F → ConjNE) ∧
    (∀ F : InjectiveWithPredicate, HardcoreHard F → ∀ U : CookReckhowVerifier,
      IsOptimalProofSystem U → ¬ HasPPolyCanonicalSeparator U ∧ ¬ IsWeaklyAutomatizable U) ∧
    (∀ F : LengthPreservingPermutation, OneWay F →
      ¬ PNP.HeytingRefutationLattice.InFP (invertTFNP F).search ∧ ¬ TFNPInFP ∧
        ¬ IsCompleteTFNP botTFNP) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ R : RefData (ofCNFSystem (resKSystem (k + 1))),
      Instantiates (ofCNFSystem (resKSystem k)) R →
        ¬ PolyProvesRef (ofCNFSystem (resKSystem k)) R ∧
        ¬ Simulates (ofCNFSystem (resKSystem k)) (addRef (ofCNFSystem (resKSystem k)) R)) :=
  ⟨fun _ hF => owf_implies_hard_disjoint_np_pair hF,
   fun _ hF => owf_implies_conjNE hF,
   fun _ hF _ hU => owf_optimal_not_weaklyAutomatizable hF hU,
   fun _ hF => owp_implies_hard_tfnp hF,
   fun k hk R hInst =>
     let h := resK_reflection_incompleteness k hk R hInst
     ⟨h.1, h.2.2.2⟩⟩

/-! ## Section 5: Grand Atlas -/

/-- **Finite-domain incompleteness atlas:** the conjecture web, finite consistency, and the
cryptographic and weak-system bridges, together with the published proof-complexity
diagonalization atlas, the disjoint `NP` pair / finite consistency atlas, and the Krajíček–Pudlák
consequence that an optimal proof system witnesses `CoNP_Q4_Model`. -/
theorem finite_domain_incompleteness_atlas :
    (type_of% finite_domain_conjecture_web_atlas) ∧
    (type_of% finite_consistency_atlas) ∧
    (type_of% cryptographic_and_weak_system_atlas) ∧
    (type_of% PNP.ProofComplexityDiagonalizationAtlas.proof_complexity_diagonalization_atlas) ∧
    (type_of% PNP.DisjNPAndFiniteConsistencyAtlas.cook_reckhow_disjnp_finite_consistency_atlas) ∧
    (ExistsOptimal → CoNP_Q4_Model) :=
  ⟨finite_domain_conjecture_web_atlas, finite_consistency_atlas,
   cryptographic_and_weak_system_atlas,
   PNP.ProofComplexityDiagonalizationAtlas.proof_complexity_diagonalization_atlas,
   PNP.DisjNPAndFiniteConsistencyAtlas.cook_reckhow_disjnp_finite_consistency_atlas,
   fun ⟨U, hU⟩ => optimal_proofSystem_implies_coNP_Q4 U hU⟩

/-- **Boundary atlas:** assuming the consistency of `Peano` in each conjunct, the open boundary of
the conjectures
(universal form, one-system-at-a-time refutations, relativization and natural-proofs barriers)
together with the syntactic `TFNP` separation of `PNP.TFNPUniversalQ4`. -/
theorem finite_domain_boundary_atlas :
    (type_of% @pudlak_conjectures_open_boundary) ∧
    (type_of% @PNP.TFNPUniversalQ4.tfnp_headline_separation) :=
  ⟨@pudlak_conjectures_open_boundary, @PNP.TFNPUniversalQ4.tfnp_headline_separation⟩

end PNP.FiniteDomainIncompletenessAtlas
