/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CanonicalPairsAndOptimalSystems
import PNP.PudlakFiniteConsistencyBounds

/-!
# Pudlák's Finite-Domain Incompleteness Conjectures and Their Implication Web

This module states the central conjectures of Pudlák's programme *Incompleteness in the Finite
Domain* (*Bull. Symbolic Logic* 23(4), 2017) on top of the physical `BinaryMachine` Cook–Reckhow
infrastructure of `PNP.OptimalProofSystems`, the disjoint `NP` pair theory of
`PNP.DisjointNPPairsCore` and `PNP.CanonicalPairsAndOptimalSystems`, and the search-problem
reductions of `PNP.HeytingRefutationLattice`, and proves the implications between them that hold
unconditionally.

## The conjectures

* `ConjCON`: there is no optimal propositional proof system (Krajíček–Pudlák `IsOptimalProofSystem`).
  By the Krajíček–Pudlák theorem this is the finite-domain form of the statement that no single
  theory proves the finite consistency statements of all theories with polynomial-size proofs.
* `ConjCONp`: there is no `p`-optimal propositional proof system (`IsPOptimalProofSystem`).
* `ConjSATc`: there is no `p`-optimal proof system for the satisfiable formulas (`satWord`).
* `ConjDISJ`: no disjoint `NP` pair is complete under polynomial-time pair reductions.
* `ConjTFNP`: no total `NP` search problem is complete under polynomial-time Levin reductions.
* `ConjSAT`: `NP ≠ coNP`, i.e. no Cook–Reckhow proof system is polynomially bounded.
* `ConjNE`: `P ≠ NP` on clocked `BinaryMachine` deciders.

## Unconditional arrows (`pudlak_conjecture_implication_web`)

1. `ConjDISJ → ConjCON` (Razborov, with the GSSZ representation theorem): the canonical pair of an
   optimal proof system is complete for all disjoint `NP` pairs.
2. `ConjCON → ConjCONp`: every `p`-optimal system is optimal.
3. `ConjCON → ConjSAT`: a polynomially bounded proof system is optimal.
4. `ConjSAT → ConjNE`: `P = NP` puts `coSatWord` into `NP`, hence yields a polynomially bounded
   Cook–Reckhow verifier.
5. `ConjCONp → ConjNE` and `ConjSATc → ConjNE`: `P = NP` yields `p`-optimal proof systems for both
   the tautologies and the satisfiable formulas. The systems are built explicitly from a
   polynomial-time decider whose proofs are empty, and every proof of any other system is mapped
   to the empty proof by a constant polynomial-time transducer.
6. `ConjTFNP → ¬ TFNPInFP`: if every total `NP` search problem is solvable in polynomial time, then
   the trivial problem `botTFNP` is complete; conversely completeness of `botTFNP` forces every
   total `NP` search problem into `FP` (`botTFNP_complete_iff_tfnpInFP`).

## Interface arrows

Two further arrows of Pudlák's diagram rely on encodings that are not formalized here, and they
are stated with the corresponding statement as an explicit hypothesis:

* `SearchToDecisionBridge` (`P = NP` makes every total `NP` search problem solvable in polynomial
  time, by prefix search over witnesses) yields `ConjTFNP → ConjNE`.
* `POptimalSATCompleteTFNPBridge` (a `p`-optimal proof system for `SAT` yields a complete total
  `NP` search problem, in the style of Beyersdorff, Köbler and Messner) yields
  `ConjTFNP → ConjSATc`.

## Scope

None of the conjectures is claimed. The implications `ConjCONp → ConjSAT` (equivalently,
`NP = coNP` implies a `p`-optimal system) and `ConjCON → ConjDISJ` are open problems and are not
asserted.
-/

set_option autoImplicit false

namespace PNP.FiniteDomainIncompletenessConjecturesCore

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch PNP.FramedCallLayout
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.SATCertificate (satWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_const)
open PNP.PolyTimeTransducerBridge (corePolyTimeFn_iff_polyTimeBlockMap inBM_P_complement
  inBM_P_implies_inBM_NP inBM_P_iff_satInP)
open PNP.HeytingRefutationLattice (SearchProblem VerifiableSearchProblem PolyReduces InFP
  PolyTimeFn botSearch botSearch_inFP botSearch_le inFP_iff_reduces_bot inFP_of_le
  search_preorder_trans polyTimeFn_comp polyTimeFn_isNil polyTimeFn_snd)
open PNP.DisjointNPPairsCore (DisjNPPair DisjNPReduces disjNPReduces_trans)
open PNP.CanonicalPairsAndOptimalSystems (canonicalPair
  optimal_proofSystem_implies_complete_for_all_disjNP)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Complexity-Theoretic Hypotheses -/

/-- `P = NP` on physical machines: every `UniversalMachineNKt.InBM_NP` language is decided by a
clocked polynomial-time `BinaryMachine` (`SecondOrderBoundedArith.InBM_P`). -/
def PeqNP : Prop :=
  ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L

/-- `NP = coNP` in Cook–Reckhow form: some Cook–Reckhow verifier has polynomial-size proofs. -/
def NPeqCoNP : Prop :=
  ∃ V : CookReckhowVerifier, PolyBoundedProofs V

/-- An optimal propositional proof system exists. -/
def ExistsOptimal : Prop :=
  ∃ U : CookReckhowVerifier, IsOptimalProofSystem U

/-- A `p`-optimal propositional proof system exists. -/
def ExistsPOptimal : Prop :=
  ∃ U : CookReckhowVerifier, IsPOptimalProofSystem U

/-- A disjoint `NP` pair is complete when every disjoint `NP` pair reduces to it. -/
def IsCompleteDisjNPPair (P : DisjNPPair) : Prop :=
  ∀ Q : DisjNPPair, DisjNPReduces Q P

/-- A complete disjoint `NP` pair exists. -/
def ExistsCompleteDisjNP : Prop :=
  ∃ P : DisjNPPair, IsCompleteDisjNPPair P

/-! ## Section 2: Proof Systems for an Arbitrary Language and `p`-Optimality -/

/-- `p`-simulation between clocked verifiers for an arbitrary language `L`: one polynomial-time
transducer maps every accepted `V`-proof to an accepted `U`-proof of the same input. -/
def PSimulatesFor {L : Word → Bool} (U V : ClockedVerifierFor L) : Prop :=
  ∃ f : Word → Word, PolyTimeBlockMap f ∧
    ∀ x π : Word, V.accepts x π = true → U.accepts x (f (pairProof x π)) = true

/-- `U` is a `p`-optimal proof system for `L`: it `p`-simulates every clocked verifier for `L`. -/
def IsPOptimalFor {L : Word → Bool} (U : ClockedVerifierFor L) : Prop :=
  ∀ V : ClockedVerifierFor L, PSimulatesFor U V

/-- For Cook–Reckhow verifiers, the general notion coincides with `pSimulates`. -/
theorem pSimulatesFor_iff_pSimulates (U V : CookReckhowVerifier) :
    PSimulatesFor U V ↔ pSimulates U V :=
  Iff.rfl

/-- For Cook–Reckhow verifiers, the general notion coincides with `IsPOptimalProofSystem`. -/
theorem isPOptimalFor_iff_isPOptimal (U : CookReckhowVerifier) :
    IsPOptimalFor U ↔ IsPOptimalProofSystem U :=
  Iff.rfl

/-- A `p`-optimal proof system for the satisfiable formulas `satWord` exists. -/
def ExistsPOptimalSAT : Prop :=
  ∃ U : ClockedVerifierFor satWord, IsPOptimalFor U

/-! ## Section 3: Verifiers With a Prescribed Acceptance Relation -/

/-- **Explicit `NP` verifier:** for `NP` data `(p, cw, kw, ct, kt)` defining `L`, there is a
clocked verifier for `L` that accepts `(x, pf)` exactly when `pf` has the prescribed length and
`p` accepts `x ++ pf` within its clock. This is the construction behind
`inNP_imp_exists_polyBounded_verifier`, with its acceptance relation exposed. -/
theorem exists_verifier_with_acceptance {L : Word → Bool} (p_np : Program) (cw kw ct kt : Nat)
    (hp_np : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧
        evaluate p_np (x ++ w) (ct * (x.length + 1) ^ kt) = some true) :
    ∃ V : ClockedVerifierFor L, ∀ x pf : Word, V.accepts x pf = true ↔
      (pf.length = cw * (x.length + 1) ^ kw ∧
        evaluate p_np (x ++ pf) (ct * (x.length + 1) ^ kt) = some true) := by
  set e := Encodable.encode p_np
  set B := verifierOfNPBlock cw kw ct kt e
  set prog := runBoolBlock B
  set c_v := verifierOfNPCost cw kw ct kt e
  set k_v := verifierOfNPDeg kw kt
  have heval : ∀ z : Word,
      evaluate prog z (c_v * (z.length + 1) ^ k_v) =
        some (match unpackPairProof z with
          | none => false
          | some (x, pf) =>
              decide (pf.length = cw * (x.length + 1) ^ kw) &&
                decide (BinaryMachine.evalCode e (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)) := by
    intro z
    set ans := match unpackPairProof z with
      | none => false
      | some (x, pf) =>
          decide (pf.length = cw * (x.length + 1) ^ kw) &&
            decide (BinaryMachine.evalCode e (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)
    set cap := c_v * (z.length + 1) ^ k_v
    have h2 : 2 ≤ cap := by
      have h1 : 1 ≤ (z.length + 1) ^ k_v := Nat.one_le_pow k_v (z.length + 1) (by omega)
      have hc : 10 ≤ c_v := by
        dsimp only [c_v, verifierOfNPCost]
        have h10 : 1 ≤ 10 ^ k_v := Nat.one_le_pow k_v 10 (by decide)
        have := Nat.mul_le_mul
          (show 10 ≤ 950 + checkNPWitnessLenCost cw kw + runNPSimCost ct kt e + 10 by omega) h10
        omega
      have := Nat.mul_le_mul hc h1
      dsimp only [cap]; omega
    have hev := runBoolBlock_eval (verifierOfNPBlock_len_pos cw kw ct kt e)
      (x := z) (fuel := cap - 2) (ans := ans)
      (fun hi => by
        obtain ⟨tf, RF, htf, hex⟩ := verifierOfNPBlock_exec cw kw ct kt e hi z 0
        exact ⟨tf, ([], none, RF), by dsimp only [cap, c_v, k_v] at h2 ⊢; omega, hex⟩)
    exact evaluate_mono_fuel (by omega) hev
  let V : ClockedVerifierFor L :=
    { prog := prog
      c := c_v
      k := k_v
      total := fun z => ⟨_, heval z⟩
      sound := fun x pf hacc => by
        rw [heval (pairProof x pf), unpackPairProof_pairProof] at hacc
        injection hacc with hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, e, evalCode_encode_eq_evaluate] at hb
        exact (hp_np x).mpr ⟨pf, hb.1, hb.2⟩
      complete := fun x hx => by
        obtain ⟨w, hw_len, hw_ev⟩ := (hp_np x).mp hx
        refine ⟨w, ?_⟩
        rw [heval (pairProof x w), unpackPairProof_pairProof]
        simp [hw_len, e, hw_ev] }
  refine ⟨V, fun x pf => ?_⟩
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  change evaluate prog (pairProof x pf) (c_v * ((pairProof x pf).length + 1) ^ k_v) = some true ↔ _
  rw [heval (pairProof x pf), unpackPairProof_pairProof]
  simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, e,
    evalCode_encode_eq_evaluate]

/-- **Decider-based verifier:** every language in `SecondOrderBoundedArith.InBM_P` has a clocked
verifier that accepts the empty proof of every member. -/
theorem exists_verifier_accepting_nil {L : Word → Bool}
    (hL : SecondOrderBoundedArith.InBM_P L) :
    ∃ V : ClockedVerifierFor L, ∀ x : Word, L x = true → V.accepts x [] = true := by
  obtain ⟨p, c, k, hp⟩ := (inBM_P_iff_satInP L).mp hL
  have hdata : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = 0 * (x.length + 1) ^ 0 ∧
        evaluate p (x ++ w) (c * (x.length + 1) ^ k) = some true := by
    intro x
    constructor
    · intro hx
      exact ⟨[], by simp, by simpa [hp x] using hx⟩
    · rintro ⟨w, hw, hev⟩
      have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      subst hwnil
      rw [List.append_nil, hp x] at hev
      exact Option.some.inj hev
  obtain ⟨V, hV⟩ := exists_verifier_with_acceptance p 0 0 c k hdata
  refine ⟨V, fun x hx => (hV x []).mpr ⟨by simp, ?_⟩⟩
  rw [List.append_nil, hp x, hx]

/-- The constant transducer `fun _ => []` is a polynomial-time block map. -/
theorem polyTimeBlockMap_const_nil : PolyTimeBlockMap (fun _ : Word => ([] : Word)) :=
  (corePolyTimeFn_iff_polyTimeBlockMap _).mp (core_const [])

/-- **`P`-decidable languages have `p`-optimal proof systems:** if `L ∈ P`, the decider-based
verifier `p`-simulates every clocked verifier for `L`, by mapping every proof to the empty proof. -/
theorem inBM_P_imp_exists_pOptimalFor {L : Word → Bool}
    (hL : SecondOrderBoundedArith.InBM_P L) :
    ∃ U : ClockedVerifierFor L, IsPOptimalFor U := by
  obtain ⟨U, hU⟩ := exists_verifier_accepting_nil hL
  exact ⟨U, fun V => ⟨fun _ => [], polyTimeBlockMap_const_nil,
    fun x π hacc => hU x (V.accepts_sound hacc)⟩⟩

/-! ## Section 4: Total `NP` Search Problems -/

/-- A total `NP` search problem: a polynomially bounded, polynomial-time verifiable relation in
which every instance has a solution. -/
structure TFNPProblem extends VerifiableSearchProblem where
  -- Totality: every instance has a solution.
  total : ∀ x : Word, ∃ y : Word, rel x y

/-- The underlying search problem of a total `NP` search problem. -/
def TFNPProblem.search (R : TFNPProblem) : SearchProblem :=
  R.toVerifiableSearchProblem.toSearchProblem

/-- A total `NP` search problem is complete when every total `NP` search problem reduces to it. -/
def IsCompleteTFNP (R : TFNPProblem) : Prop :=
  ∀ S : TFNPProblem, PolyReduces S.search R.search

/-- A complete total `NP` search problem exists. -/
def ExistsCompleteTFNP : Prop :=
  ∃ R : TFNPProblem, IsCompleteTFNP R

/-- Every total `NP` search problem is solvable in polynomial time (`TFNP ⊆ FP`). -/
def TFNPInFP : Prop :=
  ∀ R : TFNPProblem, InFP R.search

/-- The trivial total search problem whose unique solution is the empty word. -/
def botTFNP : TFNPProblem where
  rel _ w := w = []
  verify _ w := w.isEmpty
  verify_poly := polyTimeFn_comp polyTimeFn_isNil polyTimeFn_snd
  verify_spec := fun _ w => by cases w <;> simp
  polyBound := ⟨0, 0, fun _ w (h : w = []) => by simp [h]⟩
  total := fun _ => ⟨[], rfl⟩

/-- The underlying search problem of `botTFNP` is `botSearch`. -/
theorem botTFNP_search : botTFNP.search = botSearch :=
  rfl

/-- `botTFNP` is solvable in polynomial time. -/
theorem botTFNP_inFP : InFP botTFNP.search :=
  botSearch_inFP

/-- `botTFNP` reduces to every total `NP` search problem. -/
theorem botTFNP_le (R : TFNPProblem) : PolyReduces botTFNP.search R.search :=
  botSearch_le R.search

/-- Membership in `FP` is the same as reducing to `botTFNP`. -/
theorem inFP_iff_reduces_botTFNP (R : TFNPProblem) :
    InFP R.search ↔ PolyReduces R.search botTFNP.search :=
  inFP_iff_reduces_bot R.search

/-- **Collapse of the `TFNP` preorder:** `botTFNP` is complete exactly when `TFNP ⊆ FP`. -/
theorem botTFNP_complete_iff_tfnpInFP : IsCompleteTFNP botTFNP ↔ TFNPInFP :=
  ⟨fun h R => (inFP_iff_reduces_botTFNP R).mpr (h R),
   fun h R => (inFP_iff_reduces_botTFNP R).mp (h R)⟩

/-- If `TFNP ⊆ FP`, every total `NP` search problem is complete. -/
theorem tfnpInFP_imp_all_complete (h : TFNPInFP) (R : TFNPProblem) : IsCompleteTFNP R :=
  fun S => search_preorder_trans ((botTFNP_complete_iff_tfnpInFP.mpr h) S) (botTFNP_le R)

/-- A complete problem that is solvable in polynomial time forces `TFNP ⊆ FP`. -/
theorem complete_inFP_imp_tfnpInFP {R : TFNPProblem} (hR : IsCompleteTFNP R)
    (hFP : InFP R.search) : TFNPInFP :=
  fun S => inFP_of_le (hR S) hFP

/-! ## Section 5: The Conjectures -/

/-- `CON`: there is no optimal propositional proof system. -/
def ConjCON : Prop := ¬ ExistsOptimal

/-- `CON_p`: there is no `p`-optimal propositional proof system. -/
def ConjCONp : Prop := ¬ ExistsPOptimal

/-- `SAT^c`: there is no `p`-optimal proof system for the satisfiable formulas. -/
def ConjSATc : Prop := ¬ ExistsPOptimalSAT

/-- `DISJ`: there is no complete disjoint `NP` pair. -/
def ConjDISJ : Prop := ¬ ExistsCompleteDisjNP

/-- `TFNP`: there is no complete total `NP` search problem. -/
def ConjTFNP : Prop := ¬ ExistsCompleteTFNP

/-- `SAT`: `NP ≠ coNP`, i.e. no Cook–Reckhow proof system is polynomially bounded. -/
def ConjSAT : Prop := ¬ NPeqCoNP

/-- `NE`: `P ≠ NP`. -/
def ConjNE : Prop := ¬ PeqNP

/-! ## Section 6: The Unconditional Arrows -/

/-- A polynomially bounded Cook–Reckhow verifier is optimal: its short proofs dominate the proofs
of every other verifier. -/
theorem polyBounded_isOptimal {V : CookReckhowVerifier} (hV : PolyBoundedProofs V) :
    IsOptimalProofSystem V := by
  obtain ⟨cp, kp, hVp⟩ := hV
  intro W
  refine ⟨cp, kp, fun x π hacc => ?_⟩
  obtain ⟨π', hlen, hacc'⟩ := hVp x (W.accepts_sound hacc)
  refine ⟨π', Nat.le_trans hlen (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left ?_ kp)), hacc'⟩
  omega

/-- `NP = coNP` yields an optimal proof system. -/
theorem npEqCoNP_imp_existsOptimal (h : NPeqCoNP) : ExistsOptimal :=
  let ⟨V, hV⟩ := h
  ⟨V, polyBounded_isOptimal hV⟩

/-- A `p`-optimal proof system is optimal. -/
theorem existsPOptimal_imp_existsOptimal (h : ExistsPOptimal) : ExistsOptimal :=
  let ⟨U, hU⟩ := h
  ⟨U, isPOptimal_imp_isOptimal hU⟩

/-- **Razborov + GSSZ:** an optimal proof system has a complete canonical pair. -/
theorem existsOptimal_imp_existsCompleteDisjNP (h : ExistsOptimal) : ExistsCompleteDisjNP :=
  let ⟨U, hU⟩ := h
  ⟨canonicalPair U, fun Q => optimal_proofSystem_implies_complete_for_all_disjNP hU Q⟩

/-- Under `P = NP` the complement `coSatWord` of `satWord` is decidable in polynomial time. -/
theorem pEqNP_imp_inBM_P_coSatWord (h : PeqNP) : SecondOrderBoundedArith.InBM_P coSatWord :=
  inBM_P_complement (h _ UniversalMachineNKt.inBM_NP_satWord)

/-- Under `P = NP` the satisfiable formulas are decidable in polynomial time. -/
theorem pEqNP_imp_inBM_P_satWord (h : PeqNP) : SecondOrderBoundedArith.InBM_P satWord :=
  h _ UniversalMachineNKt.inBM_NP_satWord

/-- `P = NP` implies `NP = coNP`. -/
theorem pEqNP_imp_npEqCoNP (h : PeqNP) : NPeqCoNP :=
  inNP_coSatWord_iff_exists_polyBounded_verifier.mp
    ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP _).mp
      (inBM_P_implies_inBM_NP (pEqNP_imp_inBM_P_coSatWord h)))

/-- `P = NP` yields a `p`-optimal propositional proof system. -/
theorem pEqNP_imp_existsPOptimal (h : PeqNP) : ExistsPOptimal :=
  inBM_P_imp_exists_pOptimalFor (pEqNP_imp_inBM_P_coSatWord h)

/-- `P = NP` yields a `p`-optimal proof system for the satisfiable formulas. -/
theorem pEqNP_imp_existsPOptimalSAT (h : PeqNP) : ExistsPOptimalSAT :=
  inBM_P_imp_exists_pOptimalFor (pEqNP_imp_inBM_P_satWord h)

/-- `DISJ → CON`. -/
theorem conjDISJ_imp_conjCON (h : ConjDISJ) : ConjCON :=
  fun hopt => h (existsOptimal_imp_existsCompleteDisjNP hopt)

/-- `CON → CON_p`. -/
theorem conjCON_imp_conjCONp (h : ConjCON) : ConjCONp :=
  fun hp => h (existsPOptimal_imp_existsOptimal hp)

/-- `CON → SAT` (`NP ≠ coNP`). -/
theorem conjCON_imp_conjSAT (h : ConjCON) : ConjSAT :=
  fun hnp => h (npEqCoNP_imp_existsOptimal hnp)

/-- `SAT → NE`: `NP ≠ coNP` implies `P ≠ NP`. -/
theorem conjSAT_imp_conjNE (h : ConjSAT) : ConjNE :=
  fun hp => h (pEqNP_imp_npEqCoNP hp)

/-- `CON_p → NE`. -/
theorem conjCONp_imp_conjNE (h : ConjCONp) : ConjNE :=
  fun hp => h (pEqNP_imp_existsPOptimal hp)

/-- `SAT^c → NE`. -/
theorem conjSATc_imp_conjNE (h : ConjSATc) : ConjNE :=
  fun hp => h (pEqNP_imp_existsPOptimalSAT hp)

/-- `TFNP → (TFNP ⊄ FP)`. -/
theorem conjTFNP_imp_not_tfnpInFP (h : ConjTFNP) : ¬ TFNPInFP :=
  fun hFP => h ⟨botTFNP, botTFNP_complete_iff_tfnpInFP.mpr hFP⟩

/-- `DISJ → CON_p`. -/
theorem conjDISJ_imp_conjCONp (h : ConjDISJ) : ConjCONp :=
  conjCON_imp_conjCONp (conjDISJ_imp_conjCON h)

/-- `DISJ → SAT`. -/
theorem conjDISJ_imp_conjSAT (h : ConjDISJ) : ConjSAT :=
  conjCON_imp_conjSAT (conjDISJ_imp_conjCON h)

/-- `DISJ → NE`. -/
theorem conjDISJ_imp_conjNE (h : ConjDISJ) : ConjNE :=
  conjSAT_imp_conjNE (conjDISJ_imp_conjSAT h)

/-- `CON → NE`. -/
theorem conjCON_imp_conjNE (h : ConjCON) : ConjNE :=
  conjSAT_imp_conjNE (conjCON_imp_conjSAT h)

/-! ## Section 7: Interface Arrows -/

/-- **Search-to-decision interface:** `P = NP` makes every total `NP` search problem solvable in
polynomial time. This holds by prefix search over witnesses; the encoding is not formalized here,
so the statement is used as an explicit hypothesis. -/
def SearchToDecisionBridge : Prop :=
  PeqNP → TFNPInFP

/-- **`p`-optimal `SAT` systems and complete `TFNP` problems (interface):** a `p`-optimal proof
system for the satisfiable formulas yields a complete total `NP` search problem. Used as an
explicit hypothesis. -/
def POptimalSATCompleteTFNPBridge : Prop :=
  ExistsPOptimalSAT → ExistsCompleteTFNP

/-- Under the search-to-decision interface, `TFNP → NE`. -/
theorem conjTFNP_imp_conjNE_of_bridge (hB : SearchToDecisionBridge) (h : ConjTFNP) : ConjNE :=
  fun hp => conjTFNP_imp_not_tfnpInFP h (hB hp)

/-- Under the `p`-optimal-`SAT` interface, `TFNP → SAT^c`. -/
theorem conjTFNP_imp_conjSATc_of_bridge (hB : POptimalSATCompleteTFNPBridge) (h : ConjTFNP) :
    ConjSATc :=
  fun hp => h (hB hp)

/-- Under the `p`-optimal-`SAT` interface, `TFNP → NE`, through `SAT^c → NE`. -/
theorem conjTFNP_imp_conjNE_of_satc_bridge (hB : POptimalSATCompleteTFNPBridge) (h : ConjTFNP) :
    ConjNE :=
  conjSATc_imp_conjNE (conjTFNP_imp_conjSATc_of_bridge hB h)

/-! ## Section 8: The Implication Web -/

/-- **Pudlák's implication web (unconditional part).** In conjecture form:
`DISJ → CON`, `CON → CON_p`, `CON → SAT`, `SAT → NE`, `CON_p → NE`, `SAT^c → NE`, and
`TFNP → ¬ (TFNP ⊆ FP)`, together with the collapse criterion for `botTFNP`. -/
theorem pudlak_conjecture_implication_web :
    (ConjDISJ → ConjCON) ∧
    (ConjCON → ConjCONp) ∧
    (ConjCON → ConjSAT) ∧
    (ConjSAT → ConjNE) ∧
    (ConjCONp → ConjNE) ∧
    (ConjSATc → ConjNE) ∧
    (ConjTFNP → ¬ TFNPInFP) ∧
    (IsCompleteTFNP botTFNP ↔ TFNPInFP) :=
  ⟨conjDISJ_imp_conjCON, conjCON_imp_conjCONp, conjCON_imp_conjSAT, conjSAT_imp_conjNE,
   conjCONp_imp_conjNE, conjSATc_imp_conjNE, conjTFNP_imp_not_tfnpInFP,
   botTFNP_complete_iff_tfnpInFP⟩

/-- **The implication web in the positive direction:** `P = NP → NP = coNP → ∃ optimal →
∃ complete disjoint NP pair`, `P = NP → ∃ p-optimal → ∃ optimal`, and `P = NP → ∃ p-optimal
SAT system`. -/
theorem pudlak_positive_collapse_chain :
    (PeqNP → NPeqCoNP) ∧
    (NPeqCoNP → ExistsOptimal) ∧
    (ExistsOptimal → ExistsCompleteDisjNP) ∧
    (PeqNP → ExistsPOptimal) ∧
    (ExistsPOptimal → ExistsOptimal) ∧
    (PeqNP → ExistsPOptimalSAT) :=
  ⟨pEqNP_imp_npEqCoNP, npEqCoNP_imp_existsOptimal, existsOptimal_imp_existsCompleteDisjNP,
   pEqNP_imp_existsPOptimal, existsPOptimal_imp_existsOptimal, pEqNP_imp_existsPOptimalSAT⟩

/-- **Interface arrows of the web:** under the stated interfaces, `TFNP → NE` and
`TFNP → SAT^c`. -/
theorem pudlak_conjecture_interface_web :
    (SearchToDecisionBridge → ConjTFNP → ConjNE) ∧
    (POptimalSATCompleteTFNPBridge → ConjTFNP → ConjSATc) ∧
    (POptimalSATCompleteTFNPBridge → ConjTFNP → ConjNE) :=
  ⟨conjTFNP_imp_conjNE_of_bridge, conjTFNP_imp_conjSATc_of_bridge,
   conjTFNP_imp_conjNE_of_satc_bridge⟩

end PNP.FiniteDomainIncompletenessConjecturesCore
