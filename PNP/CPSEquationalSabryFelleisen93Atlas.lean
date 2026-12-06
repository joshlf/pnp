/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SF93LambdaCAndCPSCore
import PNP.SF93InverseUnCPSTransCore
import PNP.SF93EquationalCorrespondenceTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Sabry–Felleisen (1993) Synthesis Atlas: Equational Correspondence for CPS

This synthesis atlas unifies our four-module formalization of Amr Sabry and Matthias Felleisen,
*"Reasoning about programs in continuation-passing style"*, *LISP and Symbolic Computation*
**6**(3–4):289–360 (November 1993), `doi:10.1007/bf01019462`, and connects its equational
correspondence (`λ_c ≃ CPS / β_η`), administrative-free direct-style reflection (ANF), and
Plotkin `λ_v` incompleteness boundary to five live repository pillars:

1. **Verified AST Compilation (`PNP.ComputablePeanoProof`):**
   Pairs Sabry–Felleisen's semantics-preserving administrative-free CPS compiler and inverse
   (`sf93_equational_correspondence_source`, `sf93_equational_correspondence_target`) with
   total soundness of `PrimrecAST`-to-`Nat.Partrec.Code` compilation
   (`checkProofPeanoCode_sound`, `conditionalCodeAST_sound`).
2. **Finite-Automaton Compilation (`PNP.FiniteAutomata`):**
   Pairs the quotient setoid isomorphism `SrcQuot ≃ CPSQuot` and concrete ANF normalization
   (`witness_anf_normalization`) with exact finite-list-to-DFA compilation
   (`compile_accepts`, `decideWord_iff`, `diagonal_language_regular`).
3. **Bidirectional Computational Simulation (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Pairs bidirectional equational reflection between direct-style `λ_c` and CPS `β_η` with
   Chandra–Kozen–Stockmeyer's bidirectional alternating-time / polynomial-space simulation
   (`aptime_pspace_simulations`, `qbfATM_eval`).
4. **Invertible Representation & Parsing (`PNP.SelfReduciblePSPACE`):**
   Pairs the mutual round-trip identities `unCPS (cpsTerm M) =_{λ_c} M` and
   `cpsTerm (unCPS P) =_{CPS} P` with exact left-inverse parsing of well-formed `OracleQBF`
   encodings (`parseOracleQBF_encodeOracleQBF`, `parseOracleQBF_sound`).
5. **Equational & Complexity Completeness Boundaries (`PNP.GrandBarrierSynthesis`):**
   Pairs Sabry–Felleisen's strict separation between Plotkin's `λ_v` and computational `λ_c`
   (`sf93_plotkin_lambdaV_strictly_incomplete`, backed by full `λ_v` Church–Rosser confluence)
   with the seven-way equivalence characterizing `¬ SATCertificate.InP SATCertificate.satWord`
   (`seven_way_not_inP_satWord_equivalence`).

## Historical Credit and Prior Art

- **Plotkin (1975):** Formulated Call-by-Value `λ_v` (`β_v`, `η_v`) and proved the CPS
  Simulation Theorem, posing the open question of finding the exact source equational theory
  complete for CPS `β_η`-reasoning.
- **Moggi (1988, 1991):** Introduced the computational `λ_c`-calculus via monadic `let`-axioms.
- **Sabry & Felleisen (1992 LFP / 1993 LASC, `doi:10.1007/bf01019462`):** Axiomatized `λ_c`
  directly on untyped CBV `λ`-terms (`β_v`, `η_v`, `β_lift`, `β_flat`, `β_id`), constructed
  the direct-style inverse `unCPS`, and proved the Equational Correspondence Theorem.
- **Flanagan, Sabry, Duba, & Felleisen (1993):** Characterized A-Normal Form (ANF) directly
  from the administrative-free CPS/un-CPS round-trip (`unCPS ∘ cpsTerm`).
- **Sabry & Wadler (1997):** Refined the correspondence into a reduction-preserving Galois
  connection (*A Reflection on Call-by-Value*).
- **Prior Mechanizations:** CPS translations, administrative-free colon invariants, and
  equational correspondence theorems have been mechanized in Coq, Agda, and Lean in prior
  programming-language formalization literature.

## Honest Scope and Boundary Statement

- **Target grammar stratification:** Our CPS target (`CPSVal`, `CPSCont`, `CPSTerm`) is the
  stratified Sabry–Felleisen administrative-free CPS grammar with explicit `CPSEq` (`β_v`,
  `η_v`, `β_k`, `η_k`), where each CPS function binds a fresh current continuation `.halt`
  and continuation abstractions `.cont` share the enclosing continuation. Unrestricted
  untyped `λ_βη` target terms outside the CPS image (such as terms capturing multiple nested
  continuations via `call/cc` or arbitrary non-CPS redexes) are not part of `CPSTerm`.
- **Plotkin `λ_v` vs. Sabry–Felleisen `λ_c` sharpness:** We prove full Church–Rosser
  confluence of `LambdaVEq` (`β_v + η_v`) via Takahashi complete developments and exhibit
  four concrete witness pairs separating `λ_v` from `λ_c` (`β_lift` left, `β_lift` right,
  `β_flat`, and `β_id`).
- **Pure CBV setting:** This formalization covers the pure untyped CBV `λ_c`-calculus without
  first-class control operators (`call/cc`, `shift`/`reset`) or mutable state.
-/

namespace PNP.CPSEquationalSabryFelleisen93Atlas

open PNP.SF93LambdaCAndCPSCore
open PNP.SF93InverseUnCPSTransCore
open PNP.SF93EquationalCorrespondenceTheorem

/-! ## Section 1: Five Live Cross-Module Atlas Bridges -/

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):** pairs Sabry–Felleisen's bidirectional
equational soundness/completeness of administrative-free CPS compilation with total
soundness of `PrimrecAST`-to-`Nat.Partrec.Code` compilation (`checkProofPeanoCode_sound`,
`conditionalCodeAST_sound`). -/
theorem sf93_computable_peano_compiler_bridge :
    (∀ M N : SrcTerm, LambdaCEq M N ↔ CPSEq (cpsTerm M) (cpsTerm N)) ∧
    (∀ P Q : CPSTerm, CPSEq P Q ↔ LambdaCEq (unCPS P) (unCPS Q)) ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      PNP.ComputablePeanoProof.checkProofPeanoCode
      (PNP.ReifiedPartrec.evalAST PNP.ComputablePeanoProof.checkProofPeanoAST) ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      (PNP.ReifiedPartrec.compileAST PNP.ComputablePeanoProof.conditionalCodeAST)
      PNP.ComputablePeanoProof.conditionalCodeNat :=
  ⟨sf93_equational_correspondence_source,
   sf93_equational_correspondence_target,
   PNP.ComputablePeanoProof.checkProofPeanoCode_sound,
   PNP.ComputablePeanoProof.conditionalCodeAST_sound⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):** pairs the quotient setoid bijection
`SrcQuot ≃ CPSQuot` and direct-style ANF normalization (`witness_anf_normalization`) with
verified finite-list-to-DFA compilation (`compile_accepts`, `decideWord_iff`,
`diagonal_language_regular`). -/
theorem sf93_finite_automata_compiler_bridge :
    Function.Bijective cpsQuot ∧
    Function.Bijective unCPSQuot ∧
    (unCPS (cpsTerm (.app (.app (.var 0) (.var 1)) (.var 2))) =
      srcLet (.app (.var 0) (.var 1)) (.app (.var 0) (.var 3))) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      _root_.Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) :=
  ⟨sf93_quotient_iso.bijective,
   sf93_quotient_iso.symm.bijective,
   witness_anf_normalization.2,
   fun words input => PNP.FiniteAutomata.compile_accepts words input,
   fun words input => PNP.FiniteAutomata.decideWord_iff words input,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** pairs Sabry–Felleisen's bidirectional
equational correspondence between `λ_c` and stratified CPS `β_η` with Chandra–Kozen–Stockmeyer's
bidirectional alternating-time / polynomial-space simulations (`aptime_pspace_simulations`,
`qbfATM_eval`). -/
theorem sf93_cks_simulation_bridge :
    (∀ M : SrcTerm, LambdaCEq (unCPS (cpsTerm M)) M) ∧
    (∀ P : CPSTerm, CPSEq (cpsTerm (unCPS P)) P) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x ∧
            ∀ t' q,
              PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨sf93_uncps_cps_eq,
   sf93_cps_uncps_eq,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** pairs Sabry–Felleisen's direct-style inverse
round-trips (`sf93_uncps_cps_eq`, `sf93_cps_uncps_eq`) with invertible `OracleQBF`
encoding/parsing (`parseOracleQBF_encodeOracleQBF`, `parseOracleQBF_sound`). -/
theorem sf93_self_reducible_roundtrip_bridge :
    (∀ q : SrcQuot, unCPSQuot (cpsQuot q) = q) ∧
    (∀ q : CPSQuot, cpsQuot (unCPSQuot q) = q) ∧
    (∀ (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      Φ.WellFormed →
      PNP.SelfReduciblePSPACE.parseOracleQBF
        (PNP.SelfReduciblePSPACE.encodeOracleQBF Φ) = some Φ) ∧
    (∀ (xs : List Bool) (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      PNP.SelfReduciblePSPACE.parseOracleQBF xs = some Φ →
      xs = PNP.SelfReduciblePSPACE.encodeOracleQBF Φ ∧ Φ.WellFormed) :=
  ⟨unCPSQuot_cpsQuot,
   cpsQuot_unCPSQuot,
   PNP.SelfReduciblePSPACE.parseOracleQBF_encodeOracleQBF,
   PNP.SelfReduciblePSPACE.parseOracleQBF_sound⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** pairs Sabry–Felleisen's completeness boundary
between Plotkin's `λ_v` and `λ_c` (`sf93_plotkin_lambdaV_strictly_incomplete`, together with
all four concrete axiom-necessity witnesses) with the seven-way equivalence characterizing
`¬ SATCertificate.InP SATCertificate.satWord` (`seven_way_not_inP_satWord_equivalence`). -/
theorem sf93_grand_barrier_completeness_bridge :
    (∀ {M N : SrcTerm}, LambdaVEq M N → LambdaCEq M N) ∧
    (∃ M₁ M₂ : SrcTerm,
      CPSEq (cpsTerm M₁) (cpsTerm M₂) ∧ LambdaCEq M₁ M₂ ∧ ¬ LambdaVEq M₁ M₂) ∧
    (¬ LambdaVEq witnessLiftL₁ witnessLiftL₂ ∧
      ¬ LambdaVEq witnessLiftR₁ witnessLiftR₂ ∧
      ¬ LambdaVEq witnessFlat₁ witnessFlat₂ ∧
      ¬ LambdaVEq witnessId₁ witnessId₂) ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck)) :=
  ⟨sf93_plotkin_lambdaV_strictly_incomplete.1,
   sf93_plotkin_lambdaV_strictly_incomplete.2,
   ⟨sf93_sharpness_betaLiftL.2.2,
    sf93_sharpness_betaLiftR.2.2,
    sf93_sharpness_betaFlat.2.2,
    sf93_sharpness_betaId.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.1⟩⟩

/-! ## Section 2: Master Sabry–Felleisen (1993) Synthesis Theorem -/

/-- **Master Synthesis Theorem (`sf93_cps_equational_correspondence_master`):**
Combines all four core Sabry–Felleisen correspondence lemmas, full source/target equational
reflection, quotient setoid bijection `SrcQuot ≃ CPSQuot`, Plotkin `λ_v` Church–Rosser
confluence, strict incompleteness of `λ_v` without `β_lift` / `β_flat` / `β_id`, and
concrete ANF round-trip verification. -/
theorem sf93_cps_equational_correspondence_master :
    (∀ M N : SrcTerm, LambdaCEq M N ↔ CPSEq (cpsTerm M) (cpsTerm N)) ∧
    (∀ P Q : CPSTerm, CPSEq P Q ↔ LambdaCEq (unCPS P) (unCPS Q)) ∧
    (∀ M : SrcTerm, LambdaCEq (unCPS (cpsTerm M)) M) ∧
    (∀ P : CPSTerm, CPSEq (cpsTerm (unCPS P)) P) ∧
    Function.Bijective cpsQuot ∧
    Function.Bijective unCPSQuot ∧
    (∀ M N : SrcTerm, LambdaVEq M N ↔ ∃ P : SrcTerm, ParVStar M P ∧ ParVStar N P) ∧
    (∃ M₁ M₂ : SrcTerm,
      CPSEq (cpsTerm M₁) (cpsTerm M₂) ∧ LambdaCEq M₁ M₂ ∧ ¬ LambdaVEq M₁ M₂) ∧
    (unCPS (cpsTerm (.app (.app (.var 0) (.var 1)) (.var 2))) =
      srcLet (.app (.var 0) (.var 1)) (.app (.var 0) (.var 3))) :=
  ⟨sf93_equational_correspondence_source,
   sf93_equational_correspondence_target,
   sf93_uncps_cps_eq,
   sf93_cps_uncps_eq,
   sf93_quotient_iso.bijective,
   sf93_quotient_iso.symm.bijective,
   lambdaVEq_iff_joinable,
   sf93_plotkin_lambdaV_strictly_incomplete.2,
   witness_anf_normalization.2⟩

end PNP.CPSEquationalSabryFelleisen93Atlas
