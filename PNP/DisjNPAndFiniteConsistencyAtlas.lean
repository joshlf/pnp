import PNP.PudlakFiniteConsistencyBounds
import PNP.CanonicalPairsInterpolationBridge
import PNP.EFReflectionPrinciple

/-!
# Atlas: Disjoint NP Pairs, Canonical Pairs, Feasible Interpolation, and Finite Consistency

This module packages the results of `PNP.PolyTimeTransducerBridge`, `PNP.DisjointNPPairsCore`,
`PNP.CanonicalPairsAndOptimalSystems`, `PNP.CanonicalPairsInterpolationBridge`, and
`PNP.PudlakFiniteConsistencyBounds`, together with the Krajíček–Pudlák reflection criterion of
`PNP.EFReflectionPrinciple`, into a single synthesis theorem
`cook_reckhow_disjnp_finite_consistency_atlas`. Its seven groups are:

1. **Machine-model & circuit bridges:** `CorePolyTimeFn ↔ PolyTimeBlockMap ↔ BMPolyTimeFn`, the
   constructive Cook–Levin reduction to `SATCertificate.satWord`, closure of `P/poly` under
   polynomial-time reductions, and the exact equivalence between `InPPoly` and polynomial-size
   `InterpCircuit` families.
2. **The preorder `(DisjNP, ≤_m^pp)`:** reflexivity, transitivity, the empty pair as least element,
   the join as least upper bound, and downward closure of `P`- and `P/poly`-separability.
3. **Collapse theorems:** `P = NP` makes every disjoint `NP` pair `P`-separable and `NP = coNP`
   makes every pair `NP ∩ coNP`-separable.
4. **Canonical pairs, GSSZ universality, and optimal proof systems:** simulation induces reductions
   between canonical pairs, every non-trivial disjoint `NP` pair is `≡_m^pp`-equivalent to the
   canonical pair of a Cook–Reckhow verifier (GSSZ), the canonical pair of an optimal proof system
   is `≤_m^pp`-complete for all of `DisjNP`, weak automatizability of an optimal system separates
   every disjoint `NP` pair, and a polynomially bounded system makes every pair `NP ∩ coNP`-separable.
5. **Feasible interpolation ↔ canonical-pair separability & Bonet–Pitassi–Raz barrier:** exact
   equivalence between `AdmitsPolyFeasibleInterpolation S` and `PolySeparableDisjointPair P` for any
   canonical pair `P` of `S`; positive separability for `dagResSystem` and monotone real
   interpolation for `cuttingPlanesSystem`; the concrete Extended Frege / TFNP canonical-pair
   equivalence; uniform `HasPPolyCanonicalSeparator V → AdmitsPolyFeasibleInterpolation S` under
   split restriction; and the Diffie–Hellman non-separability barrier for `DAGFrege`, `TreeFrege`,
   `O(log n)`-depth `NC¹`-Frege, and optimal proof systems.
6. **Finite consistency:** the finite consistency sentences have no polynomial-size proofs, no
   consistent system proves its universal consistency, and the reflection calculus does not
   polynomially simulate its extension by the consistency axiom.
7. **Krajíček–Pudlák:** Extended Frege is p-optimal iff it has polynomial-size proofs of all sound
   reflection principles.
-/

set_option autoImplicit false

namespace PNP.DisjNPAndFiniteConsistencyAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PV1BoundedArithmetic (PolyBound)
open PNP.PudlakFinitisticConsistencyBounds
open PNP.SATCertificate (satWord)
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton (InPPoly)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge
open PNP.DisjointNPPairsCore
open PNP.CanonicalPairsAndOptimalSystems
open PNP.CanonicalPairsInterpolationBridge
open PNP.PudlakFiniteConsistencyBounds
open PNP.BoundedDepthFregeAndInterpolation (SplitCNF InterpCircuit CNFProofSystem dagResSystem
  cuttingPlanesSystem AdmitsPolyFeasibleInterpolation DisjointNPVerifierPair)
open PNP.ExtendedFregeTFNPWitnessing (PolySeparableDisjointPair efTFNPSystem wrpCircuitTFNP)
open PNP.FregeTreeAndLogDepth (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.BonetPitassiRazFregeBarrier (DiffieHellmanBitHardness)

/-- **Atlas theorem** uniting machine-model and circuit bridges, the structure of
`(DisjNP, ≤_m^pp)`, collapse theorems, canonical pairs with GSSZ universal representation and
optimal-system completeness, feasible interpolation ↔ canonical-pair separability with the
Bonet–Pitassi–Raz Diffie–Hellman barrier, finite consistency lower bounds and speedups, and the
Krajíček–Pudlák reflection criterion for Extended Frege. -/
theorem cook_reckhow_disjnp_finite_consistency_atlas :
    -- (1) Machine-model & circuit bridges
    (∀ f : List Bool → List Bool, CorePolyTimeFn f ↔ PolyTimeBlockMap f) ∧
    (∀ f : List Bool → List Bool, BMPolyTimeFn f ↔ PolyTimeBlockMap f) ∧
    (∀ L : List Bool → Bool, UniversalMachineNKt.InBM_NP L →
      ∃ f : List Bool → List Bool, CorePolyTimeFn f ∧ ∀ x, L x = satWord (f x)) ∧
    (∀ (S : List Bool → Bool) (f : List Bool → List Bool), InPPoly S → CorePolyTimeFn f →
      InPPoly (fun x => S (f x))) ∧
    (∀ L : List Bool → Bool, InPPoly L ↔
      ∃ c k : Nat, ∀ n : Nat, ∃ C : InterpCircuit n,
        C.WellFormed ∧ C.size ≤ c * (n + 1) ^ k ∧
        ∀ z : Assignment n, C.eval z = L (List.ofFn z)) ∧
    -- (2) The preorder `(DisjNP, ≤_m^pp)`
    (∀ P : DisjNPPair, DisjNPReduces P P) ∧
    (∀ P Q R : DisjNPPair, DisjNPReduces P Q → DisjNPReduces Q R → DisjNPReduces P R) ∧
    (∀ P : DisjNPPair, DisjNPReduces emptyDisjNPPair P) ∧
    (∀ P Q R : DisjNPPair,
      DisjNPReduces (P.join Q) R ↔ DisjNPReduces P R ∧ DisjNPReduces Q R) ∧
    (∀ P Q : DisjNPPair, DisjNPReduces P Q → IsSeparableInP Q → IsSeparableInP P) ∧
    (∀ P Q : DisjNPPair, DisjNPReduces P Q → IsSeparableInPPoly Q → IsSeparableInPPoly P) ∧
    -- (3) Collapse theorems
    ((∀ L : List Bool → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L) →
      ∀ P : DisjNPPair, IsSeparableInP P) ∧
    ((∀ L : List Bool → Bool, UniversalMachineNKt.InBM_NP L →
        UniversalMachineNKt.InBM_NP (fun x => !L x)) →
      ∀ P : DisjNPPair, IsSeparableInNPcoNP P) ∧
    -- (4) Canonical pairs, GSSZ universality, and optimal proof systems
    (∀ U V : CookReckhowVerifier, optimalSimulates U V →
      DisjNPReduces (canonicalPair V) (canonicalPair U)) ∧
    (∀ U V : CookReckhowVerifier, pSimulates U V →
      DisjNPReduces (canonicalPair V) (canonicalPair U)) ∧
    (∀ P : DisjNPPair, ∃ V : CookReckhowVerifier,
      DisjNPReduces P (canonicalPair V) ∧ (NonTrivial P → DisjNPEquiv P (canonicalPair V))) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U →
      ∀ P : DisjNPPair, DisjNPReduces P (canonicalPair U)) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U → IsWeaklyAutomatizable U →
      ∀ P : DisjNPPair, IsSeparableInP P) ∧
    (∀ V : CookReckhowVerifier, PolyBoundedProofs V → ∀ P : DisjNPPair, IsSeparableInNPcoNP P) ∧
    -- (5) Feasible interpolation ↔ canonical-pair separability & Bonet–Pitassi–Raz barrier
    (∀ (S : CNFProofSystem) (P : DisjointNPVerifierPair),
      IsCanonicalPairForCNF S P →
      (AdmitsPolyFeasibleInterpolation S ↔ PolySeparableDisjointPair P)) ∧
    (AdmitsPolyFeasibleInterpolation dagResSystem ∧
      ∀ P : DisjointNPVerifierPair,
        IsCanonicalPairForCNF dagResSystem P → PolySeparableDisjointPair P) ∧
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
      ∀ π : cuttingPlanesSystem.Proof S.toCNF,
        let I := PNP.PudlakRealMonotoneCore.extractCPRealInterpolant S π
        I.WellFormed ∧
        I.size ≤ max 1 (PNP.PudlakRealMonotoneCore.maxZLiterals S.clausesA) *
          cuttingPlanesSystem.size π + 1 ∧
        PNP.PudlakRealMonotoneCore.SeparatesMRC I
          (fun z => ∃ x : Assignment nA, S.evalA x z = true)
          (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
    (Nonempty (IsCanonicalPairForCNF (efTFNPSystem wrpCircuitTFNP)
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair wrpCircuitTFNP)) ∧
      (AdmitsPolyFeasibleInterpolation (efTFNPSystem wrpCircuitTFNP) ↔
        PolySeparableDisjointPair
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair wrpCircuitTFNP))) ∧
    (∀ (V : CookReckhowVerifier) (S : CNFProofSystem),
      SimulatesSplitRestriction V S → HasPPolyCanonicalSeparator V →
      AdmitsPolyFeasibleInterpolation S) ∧
    (∃ C₁ C₂ : Nat,
      (DiffieHellmanBitHardness →
        (∀ P, IsCanonicalPairForCNF dagFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF treeFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF (logDepthFregeCNFSystem C₁ C₂) P →
          ¬ PolySeparableDisjointPair P)) ∧
      (DiffieHellmanBitHardness →
        ∀ V : CookReckhowVerifier,
          (SimulatesSplitRestriction V dagFregeCNFSystem ∨
           SimulatesSplitRestriction V treeFregeCNFSystem ∨
           SimulatesSplitRestriction V (logDepthFregeCNFSystem C₁ C₂) ∨
           PolyRefutesDHSplit V) →
          ¬ HasPPolyCanonicalSeparator V ∧ ¬ IsWeaklyAutomatizable V) ∧
      (DiffieHellmanBitHardness →
        (∃ V : CookReckhowVerifier,
          SimulatesSplitRestriction V dagFregeCNFSystem ∨
          SimulatesSplitRestriction V treeFregeCNFSystem ∨
          SimulatesSplitRestriction V (logDepthFregeCNFSystem C₁ C₂) ∨
          PolyRefutesDHSplit V) →
        ∀ U : CookReckhowVerifier, IsOptimalProofSystem U →
          ¬ HasPPolyCanonicalSeparator U ∧ ¬ IsWeaklyAutomatizable U)) ∧
    -- (6) Finite consistency
    (∀ S : FinitisticProofSystem,
      ¬ ∃ p : PolyBound, ∀ n : Nat, S.ProvLe (S.conSent n) (p.eval (S.formLen (S.conSent n)))) ∧
    (∀ (S : FinitisticProofSystem) (L : Nat), ¬ S.ProvLe S.allCon L) ∧
    (¬ ∃ p : PolyBound, ∀ n m : Nat,
      ReflPlusConProvLe (reflConSent n) m → ReflProvLe (reflConSent n) (p.eval m)) ∧
    -- (7) Krajíček–Pudlák reflection criterion for Extended Frege
    (EFReflectionPrinciple.EFIsPOptimal ↔ EFReflectionPrinciple.EFProvesAllSoundRfn) :=
  ⟨corePolyTimeFn_iff_polyTimeBlockMap,
   bmPolyTimeFn_iff_polyTimeBlockMap,
   fun _ hL => inBM_NP_cookLevin_reduction hL,
   fun _ _ hS hf => inPPoly_comp_corePolyTimeFn hS hf,
   inPPoly_iff_exists_interpCircuit_family,
   disjNPReduces_refl,
   fun _ _ _ h₁ h₂ => disjNPReduces_trans h₁ h₂,
   emptyDisjNPPair_reduces,
   disjNP_join_le_iff,
   fun _ _ h hQ => isSeparableInP_of_reduces h hQ,
   fun _ _ h hQ => isSeparableInPPoly_of_reduces h hQ,
   fun hPNP P => p_eq_np_implies_all_disjNP_separable hPNP P,
   fun hNP P => np_eq_conp_implies_all_disjNP_np_conp_separable hNP P,
   fun _ _ h => optimalSimulates_implies_canonicalPair_reduces h,
   fun _ _ h => pSimulates_implies_canonicalPair_reduces h,
   gssz_canonicalPair_exists,
   fun _ hU P => optimal_proofSystem_implies_complete_for_all_disjNP hU P,
   fun _ hU hW P => optimal_weaklyAutomatizable_implies_all_disjNP_separable hU hW P,
   fun _ hV P => polyBounded_implies_all_disjNP_npconp_separable hV P,
   feasible_interpolation_iff_canonicalPair_separable,
   ⟨dagRes_admitsPolyFeasibleInterpolation, dagRes_canonicalPair_polySeparable⟩,
   fun S hPos π => cuttingPlanes_monotone_separable S hPos π,
   wrp_ef_tfnp_canonicalPair_interpolation_equiv,
   fun _ _ hSim hSep => hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation hSim hSep,
   bonet_pitassi_raz_canonicalPair_barrier,
   conSent_not_polyBounded,
   finite_second_incompleteness,
   reflProof_no_poly_simulation_of_con,
   EFReflectionPrinciple.ef_p_optimal_iff_ef_proves_all_sound_rfn⟩

/-- Under `P = NP` every Cook–Reckhow verifier is weakly automatizable, and every disjoint `NP`
pair (in particular every canonical pair) is separable in `P`, in `P/poly`, and in `NP ∩ coNP`. -/
theorem p_eq_np_disjNP_summary
    (hPNP : ∀ L : List Bool → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L) :
    (∀ V : CookReckhowVerifier, IsWeaklyAutomatizable V) ∧
    (∀ P : DisjNPPair, IsSeparableInP P ∧ IsSeparableInPPoly P ∧ IsSeparableInNPcoNP P) :=
  ⟨p_eq_np_implies_weaklyAutomatizable hPNP, fun P =>
    have h := p_eq_np_implies_all_disjNP_separable hPNP P
    ⟨h, isSeparableInPPoly_of_isSeparableInP h, isSeparableInNPcoNP_of_isSeparableInP h⟩⟩

/-- Contrapositive form: a disjoint `NP` pair that is not `P`-separable refutes `P = NP`, and one
that is not `NP ∩ coNP`-separable refutes every polynomially bounded Cook–Reckhow system. -/
theorem hard_disjNP_pair_consequences (P : DisjNPPair) :
    (¬ IsSeparableInP P →
      ¬ ∀ L : List Bool → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L) ∧
    (¬ IsSeparableInNPcoNP P → ∀ V : CookReckhowVerifier, ¬ PolyBoundedProofs V) :=
  ⟨fun hP hPNP => hP (p_eq_np_implies_all_disjNP_separable hPNP P),
   fun hP _ hV => hP (polyBounded_implies_all_disjNP_npconp_separable hV P)⟩

end PNP.DisjNPAndFiniteConsistencyAtlas
