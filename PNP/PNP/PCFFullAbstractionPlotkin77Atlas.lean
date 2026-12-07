/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.Plotkin77AdequacyLogicalRelCore
import PNP.Plotkin77PCFSemanticsCore
import PNP.Plotkin77ParallelOrFullAbstractionTheorem
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: PCF Operational & Scott `ω`-CPO Semantics, Adequacy, and Failure of Full Abstraction (Plotkin 1977)

This atlas unites the complete formalization of G. D. Plotkin, *"LCF considered as a programming
language"*, *Theoretical Computer Science* **5**(3):223–255 (December 1977),
`doi:10.1016/0304-3975(77)90044-5`, across three core modules and five live cross-module bridges
linking programming-language semantics and observational-indistinguishability barriers to
computability, finite automata, alternation, and complexity-theoretic barriers in `PNP`.

## Core Pillars (`Plotkin77PCFSemanticsCore`, `Plotkin77AdequacyLogicalRelCore`,
`Plotkin77ParallelOrFullAbstractionTheorem`)

1. **Syntax, Operational Semantics & Scott `ω`-CPO Model (`PNP.Plotkin77PCFSemanticsCore`):**
   - Intrinsically-typed de Bruijn PCF (`PCFType`, `PCFVar`, `PCFTerm`, `PCFContext`),
     capture-avoiding renaming/substitution with fusion laws (`rename_comp`, `subst_comp`,
     `subst1_subst_lift`), and deterministic call-by-name small-step operational semantics
     (`PCFStep`, `PCFRedStar`, `pcfStep_det`, `pcf_progress`, canonical forms).
   - Pointed `ω`-CPOs (`OmegaCPO`), flat domains on `Option α`, Scott-continuous function spaces
     (`ContFun`), Scott-continuous Kleene least fixed points (`kleeneFix`, `kleeneFixFun`),
     compositional semantics `denote`, and **Denotational Soundness (`plotkin77_soundness`)**.
2. **Tait–Plotkin Logical Relations & Computational Adequacy (`PNP.Plotkin77AdequacyLogicalRelCore`):**
   - Logical relation `LogRel τ d e` proved bottom-closed (`logRel_bot`), downward-closed,
     Scott-admissible (`logRel_lub`), backward operationally closed, and preserved by every PCF
     term (`plotkin77_fundamental_lemma`).
   - **Flagship Theorem 1 (`plotkin77_computational_adequacy`):** exact convergence and divergence
     adequacy at both ground types `.nat` and `.bool` (`denoteClosed e = some n ↔ PCFRedStar e
     (numeral n)`), yielding denotational soundness for contextual equivalence
     (`denotational_eq_implies_contextEquiv`) and contextual preorder
     (`denotational_le_implies_contextPreorder`).
3. **Sequentiality, Parallel-OR Non-Definability & Failure of Full Abstraction
   (`PNP.Plotkin77ParallelOrFullAbstractionTheorem`):**
   - Explicit Scott-continuous `parallelOr : Sem (.bool ⇒ .bool ⇒ .bool)` (`parallelOr_continuous`).
   - **Flagship Theorem 2 (`plotkin77_parallel_or_not_definable`, `plotkin77_no_pcf_por_behavior`,
     `plotkin77_parallel_or_not_definable_op`):** proved via the Sieber–Plotkin ternary
     sequentiality logical relation `SeqRel` (`plotkin77_seqRel_fundamental`).
   - **Flagship Theorem 3 (`plotkin77_failure_of_full_abstraction`):** Plotkin's third-order
     testers `testerTrue` and `testerFalse` satisfy `ContextEquiv testerTrue testerFalse` while
     `denoteClosed testerTrue ≠ denoteClosed testerFalse` (separated on `parallelOr`), plus
     **Sharpness (`plotkin77_por_separates_testers`)** in `PCF + por` and kernel-verified
     operational reduction traces for `fix`-recursive addition, multiplication, and factorial.

## Five Live Cross-Module Bridges & Structural Barrier Parallel

A central structural theme of this atlas is the common architecture shared by
**observational-indistinguishability barriers** in programming-language semantics and in
computational complexity theory (`ObserverBarrier`):
- **Bridge 1 (`PNP.ComputablePeanoProof`):** Primitive-recursive proof checking in `Peano`
  embeds faithfully into terminating ground PCF booleans via adequacy, contrasting total
  primitive-recursive arithmetic with `fix`-divergence and semantic undefinability of `parallelOr`.
- **Bridge 2 (`PNP.FiniteAutomata`):** Compiled finite-list DFAs and regular diagonal languages
  embed faithfully into PCF ground observations, contrasting decidable regular language membership
  with third-order contextual indistinguishability of `testerTrue` and `testerFalse`.
- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Pairs Plotkin's sequentiality obstruction with the
  uniform `QBF`-collapsing oracle obstruction (`no_uniform_qbf_collapsing_solver_unbounded_fuel`):
  in both settings, bounded/sequential observers cannot probe hidden structure in parallel.
- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects 1-bit existential branching in
  `sigmaATM` (`APTIME = PSPACE`) directly to `porRaw` on total booleans, sharpening why parallel
  disjunction separates `PCF + por` from sequential PCF on partial inputs.
- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites Plotkin's adequacy, non-definability, and
  full-abstraction failure theorems with the four complexity-theoretic barriers (relativization,
  natural proofs, indirect diagonalization, and meta-complexity) in `GrandBarrierSynthesis`.

## Prior Art & Honest Scope Disclosures

This formalization builds on a deep mathematical and formal-methods lineage:
- **Mathematical lineage:** Plotkin (1977) introduced PCF, proved computational adequacy, proved
  non-definability of `parallelOr` and failure of full abstraction for the Scott continuous model,
  and showed that adding `por` and an existential quantifier restores full abstraction; Milner
  (1977) constructed the unique fully abstract syntactic/extensional model of sequential PCF;
  Scott (1993, circulating since 1969) introduced the underlying LCF logic and domain semantics;
  Sieber (1992) crystallized ternary sequentiality logical relations; and Streicher (*Domain-
  Theoretic Foundations of Functional Programming*, 2006) gave a modern textbook synthesis.
- **Existing formalizations:** Domain-theoretic semantics and PCF adequacy have been mechanized
  previously across multiple proof assistants, including Isabelle/HOL's `HOLCF` library (Müller,
  Nipkow, von Oheimb, Slotosch, Huffman), Coq/Rocq formalizations of PCF adequacy and domain
  theory (Benton, Kennedy, Varming), and Lean 4 domain/operational-semantics developments.
- **Honest scope boundaries:** This 4-module development formalizes Plotkin's call-by-name PCF
  operational semantics, pointed `ω`-CPO semantics, soundness, computational adequacy,
  non-definability of `parallelOr`, failure of full abstraction for sequential PCF, and the
  concrete `PCF + por` separation of `testerTrue` and `testerFalse`. Plotkin's converse full
  abstraction theorem for `PCF + por + exists` (requiring finite-element definability at all
  higher types) and Milner's syntactic term-model full abstraction (or Hyland–Ong / Abramsky–
  Jagadeesan–Malacaria game semantics) lie outside the scope formalized here.
-/

namespace PNP.PCFFullAbstractionPlotkin77Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.ComputablePeanoProof
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.Plotkin77AdequacyLogicalRelCore
open PNP.Plotkin77PCFSemanticsCore
open PNP.Plotkin77ParallelOrFullAbstractionTheorem
open PNP.SelfReduciblePSPACE

/-! ## Abstract Observer-Indistinguishability Barrier Schema -/

/-- An abstract observational-indistinguishability barrier: a semantic carrier `S` and syntactic
object space `Obj` equipped with an interpretation `interp : Obj → S` and an observational
equivalence `obsEq : Obj → Obj → Prop` for which `interp` is sound (`interp x = interp y →
obsEq x y`) yet NOT fully abstract (`∃ x y, obsEq x y ∧ interp x ≠ interp y`). -/
structure ObserverBarrier (Obj S : Type) where
  -- Denotational / semantic interpretation map.
  interp : Obj → S
  -- Operational / observational equivalence relation.
  obsEq : Obj → Obj → Prop
  -- Soundness: semantically equal objects are observationally indistinguishable.
  sound : ∀ x y : Obj, interp x = interp y → obsEq x y
  -- First witness of full-abstraction failure.
  witness₁ : Obj
  -- Second witness of full-abstraction failure.
  witness₂ : Obj
  -- The two witnesses are observationally indistinguishable.
  witness_obsEq : obsEq witness₁ witness₂
  -- Yet the two witnesses have distinct semantic interpretations.
  witness_sem_ne : interp witness₁ ≠ interp witness₂

/-- Instantiation of `ObserverBarrier` by Plotkin's 1977 failure of full abstraction for
sequential PCF at third-order type `TesterType = (.bool ⇒ .bool ⇒ .bool) ⇒ .bool`. -/
noncomputable def pcfObserverBarrier :
    ObserverBarrier (PCFTerm [] TesterType) (Sem TesterType) where
  interp := denoteClosed
  obsEq := ContextEquiv
  sound _ _ h := denoteClosed_eq_implies_contextEquiv h
  witness₁ := testerTrue
  witness₂ := testerFalse
  witness_obsEq := testerTrue_contextEquiv_testerFalse
  witness_sem_ne := testerTrue_ne_testerFalse_denote

/-- Bundled statement of all core Plotkin (1977) theorems proved across Modules 1–3. -/
theorem plotkin77_complete_landmark_package :
    -- (1) Denotational soundness of small-step reduction:
    (∀ {τ : PCFType} {e e' : PCFTerm [] τ}, PCFRedStar e e' → denoteClosed e = denoteClosed e') ∧
    -- (2) Computational adequacy at `.nat` and `.bool` (convergence and divergence):
    (∀ (e : PCFTerm [] .nat) (n : Nat),
      denoteClosed e = some n ↔ PCFRedStar e (numeral n)) ∧
    (∀ (e : PCFTerm [] .bool) (b : Bool),
      denoteClosed e = some b ↔ PCFRedStar e (boolTerm b)) ∧
    -- (3) Non-definability of `parallelOr` in sequential PCF:
    (∀ e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool), denoteClosed e ≠ parallelOr) ∧
    -- (4) Failure of full abstraction for sequential PCF:
    (∃ (M₁ M₂ : PCFTerm [] TesterType),
      ContextEquiv M₁ M₂ ∧ denoteClosed M₁ ≠ denoteClosed M₂) ∧
    -- (5) Sharpness: adding primitive `por` separates `testerTrue` and `testerFalse`:
    ¬ PorContextEquiv (embedPCF testerTrue) (embedPCF testerFalse) :=
  ⟨fun h => plotkin77_soundness h,
   plotkin77_computational_adequacy_nat,
   plotkin77_computational_adequacy_bool,
   plotkin77_parallel_or_not_definable,
   plotkin77_failure_of_full_abstraction,
   plotkin77_por_separates_testers⟩

/-! ## Bridge 1 (`PNP.ComputablePeanoProof`): Primitive-Recursive Arithmetic vs. PCF `fix` -/

/-- Closed ground boolean PCF encoding of the primitive-recursive Peano proof checker
`checkProofPeanoNat d φ`. -/
def peanoProofCheckTerm (d φ : Nat) : PCFTerm [] .bool :=
  boolTerm (checkProofPeanoNat d φ)

/-- **Live Bridge 1 (`PNP.ComputablePeanoProof`):** every `Peano` proof-checking query `(d, φ)`
is represented both as a primitive-recursive relation (`primrecRel_proof_peano`) and as a
terminating ground PCF term whose Scott denotation and operational reduction agree exactly with
`Proof Peano d φ`, contrasted with `fix`-divergence (`omegaTerm_diverges_nat`) and sequential
non-definability of `parallelOr`. -/
theorem bridge1_computable_peano_proof_and_pcf_adequacy :
    (∀ d φ : Nat,
      (denoteClosed (peanoProofCheckTerm d φ) = some true ↔
        Proof Peano d φ) ∧
      (PCFRedStar (peanoProofCheckTerm d φ) .tt ↔
        Proof Peano d φ)) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ v : PCFTerm [] .nat, IsValue v → ¬ PCFRedStar (omegaTerm [] .nat) v) ∧
    (∀ e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool), denoteClosed e ≠ parallelOr) := by
  refine ⟨fun d φ => ?_, primrecRel_proof_peano, omegaTerm_diverges_nat,
    plotkin77_parallel_or_not_definable⟩
  have hden : denoteClosed (peanoProofCheckTerm d φ) = some true ↔
      Proof Peano d φ := by
    unfold peanoProofCheckTerm
    rw [denoteClosed_boolTerm]
    constructor
    · intro h
      exact (checkProofPeanoNat_iff d φ).1 (Option.some.inj h)
    · intro hp
      rw [(checkProofPeanoNat_iff d φ).2 hp]
  refine ⟨hden, ?_⟩
  change PCFRedStar (peanoProofCheckTerm d φ) (boolTerm true) ↔ _
  rw [← plotkin77_computational_adequacy_bool (peanoProofCheckTerm d φ) true]
  exact hden

/-! ## Bridge 2 (`PNP.FiniteAutomata`): Finite-State Regular Recognizers vs. PCF Contexts -/

/-- Closed ground boolean PCF encoding of finite-word-list DFA acceptance `decideWord words w`. -/
def dfaMembershipTerm (words : List (List Bool)) (w : List Bool) : PCFTerm [] .bool :=
  boolTerm (decideWord words w)

/-- **Live Bridge 2 (`PNP.FiniteAutomata`):** finite-state DFA recognition (`compile`,
`decideWord`, and regularity of `FiniteDiagonal.language`) embeds faithfully into ground PCF
operational and denotational semantics via Computational Adequacy, contrasting decidable regular
observers with third-order PCF contextual indistinguishability (`pcfObserverBarrier`). -/
theorem bridge2_finite_automata_and_pcf_observers :
    (∀ (words : List (List Bool)) (w : List Bool),
      (PCFRedStar (dfaMembershipTerm words w) .tt ↔ w ∈ (compile words).accepts) ∧
      (denoteClosed (dfaMembershipTerm words w) = some true ↔ w ∈ words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) ∧
    (ContextEquiv testerTrue testerFalse ∧ denoteClosed testerTrue ≠ denoteClosed testerFalse) := by
  refine ⟨fun words w => ?_, diagonal_language_regular,
    ⟨testerTrue_contextEquiv_testerFalse, testerTrue_ne_testerFalse_denote⟩⟩
  have hmem : denoteClosed (dfaMembershipTerm words w) = some true ↔ w ∈ words := by
    unfold dfaMembershipTerm
    rw [denoteClosed_boolTerm]
    constructor
    · intro h
      exact (decideWord_iff words w).1 (Option.some.inj h)
    · intro hw
      rw [(decideWord_iff words w).2 hw]
  refine ⟨?_, hmem⟩
  change PCFRedStar (dfaMembershipTerm words w) (boolTerm true) ↔ _
  rw [← plotkin77_computational_adequacy_bool (dfaMembershipTerm words w) true, hmem]
  exact (compile_accepts words w).symm

/-! ## Bridge 3 (`PNP.SelfReduciblePSPACE`): Sequentiality vs. Uniform Oracle Obstructions -/

/-- **Live Bridge 3 (`PNP.SelfReduciblePSPACE`):** pairs two observational-indistinguishability
obstructions — Plotkin's sequentiality obstruction (`plotkin77_failure_of_full_abstraction`,
`plotkin77_parallel_or_not_definable_op`) and the uniform `QBF`-collapsing oracle obstruction
(`no_uniform_qbf_collapsing_solver_unbounded_fuel`) — showing how sequential / bounded-query
observers fail to distinguish objects that differ on hidden parallel or oracle structure. -/
theorem bridge3_sequentiality_and_uniform_qbf_obstruction :
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ OracleQBF.Sat bstarQBF x)) ∧
      (∀ A : List Bool → Bool, QBFCollapsingOracle A → ∀ x : List Bool, ∃ t : Nat, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x t = some b ∧
        (b = true ↔ OracleQBF.Sat A x))) ∧
    (∃ (M₁ M₂ : PCFTerm [] TesterType),
      ContextEquiv M₁ M₂ ∧ denoteClosed M₁ ≠ denoteClosed M₂) ∧
    (∀ e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool),
      ¬ (PCFRedStar (.app (.app e .tt) (omegaTerm [] .bool)) .tt ∧
         PCFRedStar (.app (.app e (omegaTerm [] .bool)) .tt) .tt ∧
         PCFRedStar (.app (.app e .ff) .ff) .ff)) :=
  ⟨no_uniform_qbf_collapsing_solver_unbounded_fuel,
   plotkin77_failure_of_full_abstraction,
   plotkin77_parallel_or_not_definable_op⟩

/-! ## Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`): Existential Alternation vs. Parallel-OR -/

/-- Two-branch 1-bit verifier indexing `(b₁, b₂)` by a single guessed bit `[false]` or `[true]`. -/
def twoBranchVerifier (b₁ b₂ : Bool) : List (List Bool) → Bool
  | [[false]] => b₁
  | [[true]] => b₂
  | _ => false

/-- On total boolean inputs `(some b₁, some b₂)`, 1-bit existential branching in `sigmaATM`
(`APTIME = PSPACE`, `CKSAPTimeEqPSPACETheorem.sigma_in_dspace`) agrees identically with
Plotkin's `porRaw`. -/
theorem sigmaATM_one_bit_exist_iff_porRaw (b₁ b₂ : Bool) :
    dfsEval (sigmaATM 1 (twoBranchVerifier b₁ b₂)) ⟨1, true, [], []⟩ 2 [] = true ↔
      porRaw (some b₁) (some b₂) = some true := by
  have hcks := (sigma_in_dspace 1 (twoBranchVerifier b₁ b₂) 1 true).1
  rw [hcks]
  unfold QPred
  constructor
  · rintro ⟨y, hlen, hy⟩
    cases y with
    | nil => cases hlen
    | cons bit rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
            cases bit with
            | false =>
                have hb1 : b₁ = true := hy
                subst hb1
                rfl
            | true =>
                have hb2 : b₂ = true := hy
                subst hb2
                cases b₁ <;> rfl
  · intro hpor
    cases b₁ with
    | true => exact ⟨[false], rfl, rfl⟩
    | false =>
        cases b₂ with
        | true => exact ⟨[true], rfl, rfl⟩
        | false => cases hpor

/-- **Live Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** on total booleans, 1-bit existential
alternation (`sigmaATM` in `APTIME = PSPACE`) computes the exact same disjunction as `porRaw`,
whereas on partial Scott-domain booleans `Option Bool`, sequential PCF cannot define `parallelOr`
while `PCF + por` separates `testerTrue` and `testerFalse`. -/
theorem bridge4_alternation_existential_vs_parallel_or :
    (∀ b₁ b₂ : Bool,
      dfsEval (sigmaATM 1 (twoBranchVerifier b₁ b₂)) ⟨1, true, [], []⟩ 2 [] = true ↔
        porRaw (some b₁) (some b₂) = some true) ∧
    (∀ e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool), denoteClosed e ≠ parallelOr) ∧
    ¬ PorContextEquiv (embedPCF testerTrue) (embedPCF testerFalse) :=
  ⟨sigmaATM_one_bit_exist_iff_porRaw,
   plotkin77_parallel_or_not_definable,
   plotkin77_por_separates_testers⟩

/-! ## Bridge 5 (`PNP.GrandBarrierSynthesis`): Grand Barrier & Semantics Synthesis -/

/-- **Live Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites Plotkin's (1977) PCF landmark
theorems (computational adequacy, non-definability of `parallelOr`, failure of full abstraction,
and `PCF + por` separation) with the unconditional constructive circuit lower bounds and the
four complexity-theoretic barriers (relativization/non-extensionality, natural proofs, indirect
diagonalization, and meta-complexity) in `PNP.GrandBarrierSynthesis`. -/
theorem plotkin77_pcf_and_complexity_barriers_synthesis
    [Entailment.Consistent Peano] :
    -- (A) Plotkin (1977) complete PCF landmark package:
    ((∀ (e : PCFTerm [] .nat) (n : Nat),
        denoteClosed e = some n ↔ PCFRedStar e (numeral n)) ∧
      (∀ (e : PCFTerm [] .bool) (b : Bool),
        denoteClosed e = some b ↔ PCFRedStar e (boolTerm b)) ∧
      (∀ e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool), denoteClosed e ≠ parallelOr) ∧
      (∃ (M₁ M₂ : PCFTerm [] TesterType),
        ContextEquiv M₁ M₂ ∧ denoteClosed M₁ ≠ denoteClosed M₂) ∧
      ¬ PorContextEquiv (embedPCF testerTrue) (embedPCF testerFalse)) ∧
    -- (B) Constructive separations from `GrandBarrierSynthesis`:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (C) Program non-extensionality & Razborov–Rudich natural-proofs barrier:
    ((∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcons := unconditional_constructive_separations_choice_free
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨⟨plotkin77_computational_adequacy_nat,
      plotkin77_computational_adequacy_bool,
      plotkin77_parallel_or_not_definable,
      plotkin77_failure_of_full_abstraction,
      plotkin77_por_separates_testers⟩,
    hcons.2.1,
    ⟨hbar.1.2, hbar.2.1.1⟩⟩

end PNP.PCFFullAbstractionPlotkin77Atlas
