/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Landin64SECDMachineCore
import PNP.Landin64EnvironmentClosureCore
import PNP.Landin64BigStepEquivalenceTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Landin (1964) SECD Abstract Machine & Lexical Closures (SECDMachineLandin64Atlas)

This capstone atlas synthesizes the complete four-module formalization of P. J. Landin's landmark
paper *"The Mechanical Evaluation of Expressions"*, *The Computer Journal* **6**(4):308–320
(January 1964), `doi:10.1093/comjnl/6.4.308` — introducing the **SECD abstract machine**
`(S, E, C, D)`, **lexical closures** `(code, env)`, applicative-order environment-machine
evaluation, and the foundation of functional-language compilers — together with five live
cross-module bridges across the repository's computability, automata, space-complexity, and
barrier infrastructure:

1. **SECD Machine Syntax, Closures, Bytecode, & Transitions (`PNP.Landin64SECDMachineCore`):**
   - Concrete de Bruijn Applicative Expression Language (`AE`: `var`, `nat`, `add`, `sub`,
     `ifZero`, `lam`, `app`, `letIn`, `fix`), well-scopedness (`AE.WellScoped`, `AE.Closed`),
     SECD bytecode instructions (`ACCESS`, `CONST`, `CLOSURE`, `FIXCLOS`, `APPLY`, `TAILAPPLY`,
     `RETURN`, `ADD`, `SUB`, `BRANCH`), lexical closures (`Val`: `vNat`, `vClos`, `vRecClos`)
     with structural `DecidableEq`, and SECD configurations `SECDState := (S, E, C, D)`.
   - Deterministic transition function `secdStep : SECDState → Option SECDState`
     (`secdStep_deterministic`, `secdStepStar_stuck_unique`), step-indexed `SECDStepN`,
     multi-step `SECDStepStar`, Dump-depth upper/lower trackers (`SECDStepMaxDump`,
     `SECDReachesDumpDepth`, `secdReachesDumpDepth_not_maxDump`), computable drivers
     (`secdRun`, `secdRunWithMaxDump`), and both standard (`compile`) and tail-call optimizing
     (`compileTailSub` / `compileTail`) compilers.
2. **Environment & Lexical Closure Semantics (`PNP.Landin64EnvironmentClosureCore`):**
   - Source-level lexical closures (`SVal`, `SEnv`), closed-value simultaneous substitution
     (`substEnvFrom`, `subst0`, `subst2`, and composition law `substEnvFrom_append`), closure
     realization (`unfoldVal`), environment big-step semantics (`EvalEnv`, `evalEnv_det`,
     `evalEnv_closed`), and substitution CBV semantics (`EvalSubst`, `evalSubst_det`,
     `evalSubst_closed`).
   - **Flagship Theorem 1 (`landin64_env_subst_iff`, `landin64_flagship_env_closure_equivalence`):**
     exact bidirectional equivalence between Landin's lexical environment semantics and Plotkin's
     call-by-value substitution semantics `λ_v` on all closed `AE` expressions, static lexical-
     binding invariance (`lexical_closure_captures_def_env`), and explicit static-vs.-dynamic
     scope separation on both de Bruijn `AE` (`EvalDynEnv`) and named-variable `NamedAE`
     (`EvalNamedLex` vs. `EvalNamedDyn`).
3. **SECD Compiler Equivalence, Tail-Call Dump Sharpness, & Traces
   (`PNP.Landin64BigStepEquivalenceTheorem`):**
   - **Flagship Theorem 2 (`landin64_secd_complete_gen`, `landin64_secd_sound_gen`,
     `landin64_secd_iff_evalEnv`, `landin64_secd_iff_evalSubst_nat`):**
     generalized `(S, E, C, D)` compiler completeness and strong-induction step-indexed soundness
     yielding full bidirectional equivalence between SECD bytecode execution, lexical-environment
     evaluation, and CBV substitution, plus exact semantic preservation of tail-call optimization
     (`secd_tail_iff_evalEnv`, `secd_tail_equiv`).
   - **Flagship Theorem 3 (`landin64_dump_depth_sharpness`,
     `landin64_static_vs_dynamic_scope_separation`, `landin64_concrete_secd_traces`):**
     - **Dump-Depth Sharpness (`O(1)` vs. `Ω(k)`):** on the `k`-step tail-recursive countdown
       `countdownProg k`, `compileTail` executes with Dump depth `≤ 1` (`SECDStepMaxDump 1`) for
       every `k : Nat`, whereas standard `APPLY` pushes `≥ k + 1` Dump frames
       (`SECDReachesDumpDepth (k + 1)`) and violates every bound `≤ k`.
     - **Static vs. Dynamic Scope Separation:** `let x = 1 in let f = λ y. x + y in let x = 10 in
       f 5` evaluates to `6` in Landin's standard and tail-call SECD machines (and `EvalEnv` /
       `EvalSubst`) vs. `15` under dynamic scoping (`6 ≠ 15`).
     - **Kernel-Verified Concrete Witnesses:** closure capture `(λ x. λ y. x) 3 4 = 3`,
       higher-order `applyTwice (+3) 10 = 16`, recursive `sumTo 5 = 15`, general recursive
       factorial `evalEnv_fact n` (`fact 4 = 24`), lexical scope `scopeSepAE = 6`, and concrete
       Dump-depth contrast (`5` vs. `1`) on `countdownProg 4`.
4. **Five Live Cross-Module Atlas Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs Landin's deterministic SECD execution,
     general recursive factorial evaluation (`evalEnv_fact`), and three-way CBV equivalence
     (`landin64_secd_iff_evalSubst_nat`) with primitive-recursive Peano proof checking
     (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Encodes boolean words injectively into zero-Dump `AE`
     literals (`encodeBoolWordAE_inj`, `encodeBoolAE_zero_dump`) and contrasts finite-state DFA
     language recognition (`FiniteAutomata.compile_accepts`, `decideWord_iff`,
     `list_language_regular`) with unbounded-Dump vs. `O(1)` tail-call recursive SECD machines.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs SECD deterministic execution and the
     `O(1)` vs. `Ω(k)` Dump-stack space separation (`landin64_dump_depth_sharpness`,
     `secd_tail_equiv`) with Chandra–Kozen–Stockmeyer bounded-space / alternating-time
     simulations (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts local single-step SECD simulation
     invariants certifying global three-way CBV equivalence and scope separation against downward
     local-test certification for `PSPACE`-complete `TQBF` (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Landin (1964) SECD theory
     with the repository's unconditional constructive separation core
     (`landin64_grand_atlas_synthesis`) and consistency-conditional four-barrier synthesis
     (`landin64_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Notes

- **Prior Art Credit:** The SECD abstract machine and lexical closures were introduced by
  P. J. Landin (*The Computer Journal* **6**(4):308–320, January 1964,
  `doi:10.1093/comjnl/6.4.308`). Call-by-value substitution semantics `λ_v` was formulated by
  G. D. Plotkin (*Theoretical Computer Science* 1975). Modern compiler-verification lineages
  deriving from Landin's machine include Xavier Leroy's ZINC abstract machine and CompCert
  verified compiler framework, Olivier Danvy's functional correspondence between evaluators and
  abstract machines (refocusing/defunctionalization), and numerous prior Coq, Isabelle/HOL, and
  Lean formalizations of the SECD and Krivine abstract machines. The present four-module
  development provides a self-contained Lean 4 mechanization tailored for direct integration with
  this repository's computability, automata, and space-complexity modules.
- **Honest Scope Notes:**
  - *De Bruijn bytecode vs. 1964 AST control list:* Landin (1964) placed named applicative
    expressions and `ap` markers directly on control stack `C` and modeled recursive definitions
    via circular environment pointers. Here we formalize the compiled de Bruijn bytecode SECD
    machine (`ACCESS`, `CONST`, `CLOSURE`, `FIXCLOS`, `APPLY`, `TAILAPPLY`, `RETURN`, `ADD`,
    `SUB`, `BRANCH`) with purely inductive self-referential closures (`vRecClos`), preserving the
    exact `(S, E, C, D)` state-transition architecture, exact equivalence with CBV `λ_v`
    (`EvalSubst`), and exact Dump-stack behavior while remaining 100% kernel-computable and
    constructively sound.
  - *Dynamic scoping:* To ensure static-vs.-dynamic scope separation does not rely on an artifact
    of de Bruijn index renumbering, `Landin64EnvironmentClosureCore` proves the `6 ≠ 15`
    separation both on the de Bruijn `AE` term `scopeSepAE` (`EvalEnv` vs. `EvalDynEnv`) and on
    the authentic named-identifier shadowing term `scopeSepNamed` (`EvalNamedLex` vs.
    `EvalNamedDyn`).

## References

- P. J. Landin, *The Mechanical Evaluation of Expressions*, *The Computer Journal*
  **6**(4):308–320, January 1964, `doi:10.1093/comjnl/6.4.308`.
- G. D. Plotkin, *Call-by-name, call-by-value and the `λ`-calculus*, *Theoretical Computer
  Science* **1**(2):125–159, 1975.
- X. Leroy, *The ZINC experiment: an economical implementation of the ML language*, Technical
  Report 117, INRIA, 1990.
- M. S. Ager, D. Biernacki, O. Danvy, and J. Midtgaard, *A functional correspondence between
  evaluators and abstract machines*, PPDP 2003, pp. 8–19, 2003.
-/

namespace PNP.SECDMachineLandin64Atlas

open PNP.Landin64SECDMachineCore
open PNP.Landin64EnvironmentClosureCore
open PNP.Landin64BigStepEquivalenceTheorem
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  checkProofBlueprint checkProofBlueprint_eval_nat primrecRel_proof_peano)
open PNP.FiniteAutomata (compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (SECD Computation & Peano Proof Checking) -/

/-- **Bridge 1 (`bridge_computable_peano_vs_secd_machine`):**
Pairs Landin's deterministic SECD machine execution, exact three-way equivalence with CBV `λ_v`
(`landin64_secd_iff_evalSubst_nat`), and general recursive factorial evaluation (`evalEnv_fact`)
with primitive-recursive proof verification in Peano Arithmetic (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_vs_secd_machine :
    (∀ {st st₁ st₂ : SECDState}, SECDStep st st₁ → SECDStep st st₂ → st₁ = st₂) ∧
    (∀ {e : AE}, e.Closed → ∀ n : Nat,
      SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔ EvalSubst e (.nat n)) ∧
    (∀ n : Nat,
      EvalEnv [] (factProg n) (.sNat (natFact n)) ∧
      SECDStepStar (initSECD (factProg n)) ⟨[.vNat (natFact n)], [], [], []⟩) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨fun h₁ h₂ => secdStep_deterministic h₁ h₂,
   fun hc n => landin64_secd_iff_evalSubst_nat hc n,
   fun n => ⟨evalEnv_fact n, landin64_secd_complete (evalEnv_fact n)⟩,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Finite-State DFA vs. SECD Stack/Dump Machines) -/

/-- Encode a single boolean bit as a ground natural-number `AE` literal (`false ↦ 0`, `true ↦ 1`). -/
def encodeBoolAE (b : Bool) : AE :=
  .nat (if b then 1 else 0)

/-- Encode a boolean word `List Bool` as a list of closed `AE` literals. -/
def encodeBoolWordAE (w : List Bool) : List AE :=
  w.map encodeBoolAE

/-- `encodeBoolWordAE` is injective on boolean words. -/
theorem encodeBoolWordAE_inj {w₁ w₂ : List Bool}
    (h : encodeBoolWordAE w₁ = encodeBoolWordAE w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons _ _ => simp [encodeBoolWordAE] at h
  | cons b₁ t₁ ih =>
      cases w₂ with
      | nil => simp [encodeBoolWordAE] at h
      | cons b₂ t₂ =>
          simp only [encodeBoolWordAE, List.map_cons, List.cons.injEq] at h
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> simp [encodeBoolAE] at h ⊢
          rw [hb, ih h.2]

/-- Every encoded boolean literal evaluates on the SECD machine in constant Dump depth `0`. -/
theorem encodeBoolAE_zero_dump (b : Bool) :
    SECDStepMaxDump 0 (initSECD (encodeBoolAE b))
      ⟨[.vNat (if b then 1 else 0)], [], [], []⟩ :=
  .single (Nat.le_refl 0) (Nat.le_refl 0)
    (secdStep_const [] [] (if b then 1 else 0) [] [])

/-- **Bridge 2 (`bridge_finite_automata_vs_secd_machine`):**
Contrasts finite-state DFA compilation and word decision (`FiniteAutomata.compile_accepts`,
`decideWord_iff`, `list_language_regular`) with Landin's SECD abstract machine, where ground
encoded bits run in zero Dump depth (`encodeBoolAE_zero_dump`), tail-call optimization keeps
recursive countdowns within `O(1)` Dump depth `≤ 1`, and standard non-tail `APPLY` requires
unbounded `Ω(k)` Dump depth (`landin64_dump_depth_sharpness`). -/
theorem bridge_finite_automata_vs_secd_machine :
    (∀ {w₁ w₂ : List Bool}, encodeBoolWordAE w₁ = encodeBoolWordAE w₂ → w₁ = w₂) ∧
    (∀ b : Bool,
      SECDStepMaxDump 0 (initSECD (encodeBoolAE b))
        ⟨[.vNat (if b then 1 else 0)], [], [], []⟩) ∧
    (∀ k : Nat,
      SECDStepMaxDump 1 (initSECDTail (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
      ¬ SECDStepMaxDump k (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (PNP.FiniteAutomata.compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      decideWord words input = true ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) :=
  ⟨encodeBoolWordAE_inj,
   encodeBoolAE_zero_dump,
   fun k => ⟨countdown_tail_const_dump k, countdown_nontail_not_bounded k⟩,
   compile_accepts,
   decideWord_iff,
   list_language_regular⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Dump Space Bounds & CKS Hierarchy) -/

/-- **Bridge 3 (`bridge_cks_pspace_vs_secd_dump_space`):**
Pairs SECD deterministic configuration transitions, exact semantic preservation of tail-call
optimization (`secd_tail_equiv`), and the sharp `O(1)` vs. `Ω(k)` Dump-stack space separation
(`landin64_dump_depth_sharpness`) with the Chandra–Kozen–Stockmeyer bounded-space / alternating-
time hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem bridge_cks_pspace_vs_secd_dump_space :
    (∀ {st st₁ st₂ : SECDState},
      SECDStepStar st st₁ → SECDStepStar st st₂ →
      secdStep st₁ = none → secdStep st₂ = none → st₁ = st₂) ∧
    (∀ (e : AE) (n : Nat),
      SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔
        SECDStepStar (initSECDTail e) ⟨[.vNat n], [], [], []⟩) ∧
    (∀ k : Nat,
      SECDStepMaxDump 1 (initSECDTail (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
      SECDReachesDumpDepth (k + 1) (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
      ¬ SECDStepMaxDump k (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun h₁ h₂ hs₁ hs₂ => secdStepStar_stuck_unique h₁ h₂ hs₁ hs₂,
   fun e n => (secd_tail_equiv e).1 n,
   fun k => ⟨countdown_tail_const_dump k, countdown_nontail_linear_dump k,
     countdown_nontail_not_bounded k⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local SECD Invariants vs. Local QBF Tests) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_secd_invariants`):**
Contrasts two local-to-global operational certification theorems:
1. In Landin's SECD machine, local single-step transition invariants over arbitrary `(S, E, C, D)`
   frames certify global bidirectional equivalence across SECD bytecode, lexical environments, and
   CBV substitution (`landin64_secd_iff_evalEnv`, `landin64_env_subst_iff`) alongside sharp static
   vs. dynamic scope separation (`landin64_static_vs_dynamic_scope_separation`);
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction tests
   (`qbfLocalTest`) certifies global evaluation correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_secd_invariants :
    (∀ (e : AE) (v : Val),
      SECDStepStar (initSECD e) ⟨[v], [], [], []⟩ ↔
        ∃ sv : SVal, EvalEnv [] e sv ∧ compileVal sv = v) ∧
    (∀ {e : AE}, e.Closed → ∀ u : AE,
      (∃ v : SVal, EvalEnv [] e v ∧ unfoldVal v = u) ↔ EvalSubst e u) ∧
    (SECDStepStar (initSECD scopeSepAE) ⟨[.vNat 6], [], [], []⟩ ∧
      EvalDynEnv [] scopeSepAE (.dNat 15) ∧
      EvalNamedLex [] scopeSepNamed (.nlNat 6) ∧
      EvalNamedDyn [] scopeSepNamed (.ndNat 15) ∧
      (6 : Nat) ≠ 15) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨landin64_secd_iff_evalEnv,
   fun hc u => landin64_env_subst_iff hc u,
   ⟨landin64_static_vs_dynamic_scope_separation.1,
    landin64_static_vs_dynamic_scope_separation.2.2.2.2.1,
    landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.1,
    landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.2.1,
    landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.2.2⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`landin64_grand_atlas_synthesis`):**
Unites every flagship theorem of the Landin (1964) SECD machine formalization — lexical closure
determinism and environment-vs.-substitution CBV equivalence (Flagship Theorem 1), generalized
SECD compiler soundness & completeness and tail-call semantic preservation (Flagship Theorem 2),
`O(1)` vs. `Ω(k)` Dump-depth sharpness, static-vs.-dynamic scope separation, and kernel-verified
concrete execution traces (Flagship Theorem 3) — with the repository's unconditional constructive
separation core (`unconditional_constructive_separations_choice_free`). -/
theorem landin64_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1 (Lexical Closure Soundness — Environment vs. Substitution Equivalence):
    ((∀ {E : SEnv} {e : AE} {v₁ v₂ : SVal}, EvalEnv E e v₁ → EvalEnv E e v₂ → v₁ = v₂) ∧
      (∀ {e v₁ v₂ : AE}, EvalSubst e v₁ → EvalSubst e v₂ → v₁ = v₂) ∧
      (∀ {e : AE}, e.Closed → ∀ u : AE,
        (∃ v : SVal, EvalEnv [] e v ∧ unfoldVal v = u) ↔ EvalSubst e u)) ∧
    -- (2) Flagship Theorem 2 (SECD Compiler Soundness, Completeness, & TCO Preservation):
    ((∀ (e : AE) (v : Val),
        SECDStepStar (initSECD e) ⟨[v], [], [], []⟩ ↔
          ∃ sv : SVal, EvalEnv [] e sv ∧ compileVal sv = v) ∧
      (∀ (e : AE) (v : Val),
        SECDStepStar (initSECDTail e) ⟨[v], [], [], []⟩ ↔
          ∃ sv : SVal, EvalEnv [] e sv ∧ compileTailVal sv = v) ∧
      (∀ (e : AE) (n : Nat),
        SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔
          SECDStepStar (initSECDTail e) ⟨[.vNat n], [], [], []⟩)) ∧
    -- (3) Flagship Theorem 3A (Dump-Depth Sharpness: `O(1)` TCO vs. `Ω(k)` Non-Tail `APPLY`):
    (∀ k : Nat,
      EvalEnv [] (countdownProg k) (.sNat 0) ∧
      SECDStepMaxDump 1 (initSECDTail (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
      SECDReachesDumpDepth (k + 1) (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
      ¬ SECDStepMaxDump k (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩) ∧
    -- (4) Flagship Theorem 3B & Concrete Traces (Static vs. Dynamic Scope & Verified Runs):
    ((SECDStepStar (initSECD scopeSepAE) ⟨[.vNat 6], [], [], []⟩ ∧
        EvalDynEnv [] scopeSepAE (.dNat 15) ∧
        EvalNamedLex [] scopeSepNamed (.nlNat 6) ∧
        EvalNamedDyn [] scopeSepNamed (.ndNat 15) ∧
        (6 : Nat) ≠ 15) ∧
      (EvalEnv [] kAppTerm (.sNat 3) ∧
        EvalEnv [] higherOrderTerm (.sNat 16) ∧
        EvalEnv [] (sumToProg 5) (.sNat 15) ∧
        EvalEnv [] (factProg 4) (.sNat 24) ∧
        (secdRunWithMaxDump 60 (initSECD (countdownProg 4))).2 = 5 ∧
        (secdRunWithMaxDump 60 (initSECDTail (countdownProg 4))).2 = 1)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun h₁ h₂ => evalEnv_det h₁ h₂,
    fun h₁ h₂ => evalSubst_det h₁ h₂,
    fun hc u => landin64_env_subst_iff hc u⟩,
   ⟨landin64_secd_iff_evalEnv,
    secd_tail_iff_evalEnv,
    fun e n => (secd_tail_equiv e).1 n⟩,
   fun k => ⟨(landin64_dump_depth_sharpness k).1,
     (landin64_dump_depth_sharpness k).2.2.1,
     (landin64_dump_depth_sharpness k).2.2.2.1,
     (landin64_dump_depth_sharpness k).2.2.2.2⟩,
   ⟨⟨landin64_static_vs_dynamic_scope_separation.1,
     landin64_static_vs_dynamic_scope_separation.2.2.2.2.1,
     landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.1,
     landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.2.1,
     landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.2.2⟩,
    landin64_concrete_secd_traces⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`landin64_four_barrier_bridge`):**
Pairs the Landin (1964) SECD compiler equivalence, `O(1)` vs. `Ω(k)` Dump-depth sharpness, and
lexical scope separation theorems with the repository's consistency-conditional four-barrier
complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem landin64_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {e : AE}, e.Closed → ∀ n : Nat,
      SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔ EvalSubst e (.nat n)) ∧
    (∀ k : Nat,
      SECDStepMaxDump 1 (initSECDTail (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
      ¬ SECDStepMaxDump k (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩) ∧
    (SECDStepStar (initSECD scopeSepAE) ⟨[.vNat 6], [], [], []⟩ ∧
      EvalDynEnv [] scopeSepAE (.dNat 15) ∧
      (6 : Nat) ≠ 15) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun hc n => landin64_secd_iff_evalSubst_nat hc n,
   fun k => ⟨countdown_tail_const_dump k, countdown_nontail_not_bounded k⟩,
   ⟨landin64_static_vs_dynamic_scope_separation.1,
    landin64_static_vs_dynamic_scope_separation.2.2.2.2.1,
    landin64_static_vs_dynamic_scope_separation.2.2.2.2.2.2.2⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.SECDMachineLandin64Atlas
