/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Krivine07MachineStateCore
import PNP.Krivine07HeadReductionAndCBNCores
import PNP.Krivine07SoundnessCompletenessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Krivine (2007) Abstract Machine Synthesis Atlas (`KrivineMachineKrivine07Atlas`)

This synthesis atlas unifies our four-module formalization of Jean-Louis Krivine,
*"A call-by-name lambda-calculus machine"*, *Higher-Order and Symbolic Computation*
**20**(3):199–207 (2007), `doi:10.1007/s10990-007-9018-9`, and connects its three flagship
theorems to five live public pillars of the repository:

1. **Machine Syntax, Closures, CBN Semantics, & Readback (`PNP.Krivine07MachineStateCore`):**
   - De Bruijn untyped `λ`-terms `KTerm` (`var`, `lam`, `app`), scope predicates
     (`KTerm.WellScoped`, `KTerm.Closed`), capture-avoiding `shift` / `substOne` / `subst0` /
     `substEnv`, and the closure-instantiation law `substOne_substEnv`.
   - Weak-head normal forms (`IsWHNF`, `isWHNF_closed_iff`), deterministic small-step (`CBNStep`,
     `CBNStepN`, `CBNStepStar`) and big-step (`CBNBigStep`) weak-head call-by-name semantics, and
     their equivalence `cbnBigStep_iff_cbnStepStar`.
   - Krivine Abstract Machine (`KAM`) configurations `(term, env, stack)` with mutually structured
     thunk closures `Closure`, exact 3-rule transitions (`push`, `grab`, `access`), determinism
     (`kamStep_det`), well-scopedness preservation (`kamStep_wellScoped`), progress
     (`kam_progress`), and closure/state readback (`readbackClosure`, `readbackState`).
2. **Head Reduction, Overhead Termination, & Lockstep Simulation
   (`PNP.Krivine07HeadReductionAndCBNCores`):**
   - Exact readback commutation (`readback_push`, `readback_access`, `readback_grab`).
   - Disjoint partition of `KAMStep` into administrative overhead (`KAMOverheadStep`: `Push`,
     `Access`) and principal `β`-steps (`KAMGrabStep`: `Grab`), with the single-integer measure
     `stateOverhead st := st.term.size + envWeight st.env` strictly decreasing on every overhead
     transition (`kamOverheadStep_measure_lt`).
   - **Overhead Termination (`kam_no_infinite_overhead`, `kam_overhead_normalize`):** no infinite
     sequence of `Push`/`Access` transitions exists, and every well-scoped state reaches a
     `λ`-headed state in strictly fewer than `stateOverhead st` overhead steps.
   - **Bidirectional Lockstep Simulation:** forward (`kamStepGrabs_implies_cbnStepN`) and backward
     (`cbnStep_simulated_by_kam`, `cbnStepN_simulated_by_kamGrabs`,
     `cbn_whnf_simulated_by_kam_final`) `1`-to-`1` correspondence between `Grab` steps and
     weak-head `CBNStep`s.
3. **Soundness, Completeness, Non-Strictness Separation, & Concrete Traces
   (`PNP.Krivine07SoundnessCompletenessTheorem`):**
   - **Flagship Theorem 1 (`kam_iff_cbnBigStep`, `kam_grabs_iff_cbnStepN`,
     `kam_halts_iff_cbn_halts`, `kam_infinite_iff_cbn_infinite`):** exact bidirectional `KAM ↔ CBN`
     equivalence on closed terms, including exact `Grab`-step matching and divergence equivalence.
   - **Flagship Theorem 2 (`krivine07_flagship_non_strictness_and_stack_bound`):** constructive
     lazy non-strictness separation against deterministic Plotkin CBV (`(λx. λy. y) Ω` halts in
     `2` `KAM` transitions while diverging under CBV; `K v Ω` halts in `5` `KAM` transitions while
     diverging under CBV; Curry's `Y f` diverges under CBV while lazily unfolding on the `KAM`),
     plus constant-stack (`≤ 1`) infinite execution of `Ω` and sharp `O(1)` vs. `Ω(n)` stack-depth
     separation between `tailChain n` and `wideSpine (n + 1)`.
   - **Flagship Theorem 3 (`krivine07_flagship_concrete_traces`):** kernel-verified `rfl` `KAM`
     execution traces for Church Booleans, Church numerals (`add 2 3 = 5`, `mul 2 3 = 6` via
     linear-time Scott peeling `scottIs`), `K v Ω`, and Curry fixed-point unfolding (`Y (λr. I)`
     and `Y scottCountdownBody (scottNum 3)`).
4. **Five Live Cross-Module Atlas Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** pairs deterministic `KAM` execution, exact
     `KAM ↔ CBN` equivalence, and `Grab`-counted lockstep simulation with primitive-recursive
     Peano proof verification (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`,
     `checkProofBlueprint_eval_nat`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** injectively encodes boolean words as closed zero-stack
     Church-Boolean `KTerm` lists (`encodeBoolWordKAM_inj`, `encodeBoolKAM_zero_stack`) and
     contrasts finite-state DFA recognition (`compile_accepts`, `decideWord_iff`,
     `list_language_regular`) with `O(1)` tail-chain vs. `Ω(n)` wide-spine `KAM` stack usage.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** pairs `KAM` overhead termination, exact
     lockstep simulation, and the `O(1)` vs. `Ω(n)` stack-space separation with
     Chandra–Kozen–Stockmeyer bounded-space / alternating-time simulations
     (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** contrasts local single-step `KAM` readback and
     overhead-measure invariants certifying global `KAM ↔ CBN` equivalence against downward
     local-test certification for `PSPACE`-complete `TQBF` (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites all three Krivine (2007) flagship theorems
     with the repository's unconditional constructive separation core
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art Credit & Honest Scope Notes

- **Prior Art Credit:** Jean-Louis Krivine introduced the Krivine Abstract Machine in 1985 and
  published the canonical account in *Higher-Order and Symbolic Computation* **20**(3):199–207
  (2007), `doi:10.1007/s10990-007-9018-9`. Foundational theoretical analyses include Pierre-Louis
  Curien (1991) on explicit substitutions and environment machines, Małgorzata Biernacka & Olivier
  Danvy (2007) on the functional correspondence for call-by-name evaluators, and Beniamino
  Accattoli, Pablo Barenbaum, & Damiano Mazza (2014) on reasonable cost models and overhead bounds
  for abstract machines. Prior mechanizations of the KAM and its CBN equivalence exist in Coq,
  Agda, Isabelle/HOL, and Lean.
- **Honest Scope Notes:**
  - *Pure untyped weak-head CBN:* This formalization models pure untyped de Bruijn `λ`-terms
    (`var`, `lam`, `app`) evaluated to weak-head normal form (`λ. u`) without control operators
    (Krivine's classical `call/cc` / continuation constants) or strong normalization under binders.
  - *Call-by-name thunk duplication vs. call-by-need sharing:* The authentic 3-rule Krivine machine
    implements call-by-name (re-evaluating a thunk each time its variable is accessed) rather than
    call-by-need memoization (heap update frames). Accordingly, our `Ω` constant-stack bound
    (`omega_kam_const_stack`) bounds the argument stack `stack.length ≤ 1` at every step while the
    unoptimized environment thunk chain `omegaClos k` grows linearly with iteration count.
  - *Exact transition counts:* On `(λx. λy. y) Ω`, the authentic 3-rule `KAM` halts in exact `2`
    transitions (`Push`, `Grab`, visiting `3` configurations); on `K v Ω`, it halts in exact `5`
    transitions (`Push`, `Push`, `Grab`, `Grab`, `Access`).
-/

namespace PNP.KrivineMachineKrivine07Atlas

open PNP.Krivine07MachineStateCore
open PNP.Krivine07HeadReductionAndCBNCores
open PNP.Krivine07SoundnessCompletenessTheorem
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

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (KAM Determinism & Peano Proof Checking) -/

/-- **Bridge 1 (`bridge_computable_peano_vs_krivine_kam`):**
Pairs `KAM` transition determinism (`kamStep_det`), exact bidirectional `KAM ↔ CBN` equivalence
(`kam_iff_cbnBigStep`), and `Grab`-counted lockstep simulation (`kam_grabs_iff_cbnStepN`) with
primitive-recursive Peano proof verification (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_vs_krivine_kam :
    (∀ {st st₁ st₂ : KAMState}, KAMStep st st₁ → KAMStep st st₂ → st₁ = st₂) ∧
    (∀ {t u : KTerm}, t.Closed →
      (CBNBigStep t (.lam u) ↔
        ∃ (b : KTerm) (e : Env),
          KAMStepStar (initKAM t) ⟨.lam b, e, []⟩ ∧
          readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
    (∀ {g : Nat} {t u : KTerm}, t.Closed →
      (CBNStepN g t (.lam u) ↔
        ∃ (b : KTerm) (e : Env),
          KAMStepGrabs g (initKAM t) ⟨.lam b, e, []⟩ ∧
          readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨fun h₁ h₂ => kamStep_det h₁ h₂,
   fun ht => kam_iff_cbnBigStep ht,
   fun ht => kam_grabs_iff_cbnStepN ht,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Finite-State DFA vs. KAM Stack Depth) -/

/-- Encode a single boolean bit as its closed Church Boolean `KTerm` (`true ↦ cTrue`,
`false ↦ cFalse`). -/
def encodeBoolKAM (b : Bool) : KTerm :=
  if b then cTrue else cFalse

/-- Encode a boolean word `List Bool` pointwise into closed Church Boolean `KTerm`s. -/
def encodeBoolWordKAM (w : List Bool) : List KTerm :=
  w.map encodeBoolKAM

/-- `encodeBoolKAM` is injective (`cTrue ≠ cFalse`). -/
theorem encodeBoolKAM_inj {b₁ b₂ : Bool} (h : encodeBoolKAM b₁ = encodeBoolKAM b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [encodeBoolKAM, cTrue, cFalse, cK, cKI] at h ⊢

/-- `encodeBoolWordKAM` is injective on boolean words. -/
theorem encodeBoolWordKAM_inj {w₁ w₂ : List Bool}
    (h : encodeBoolWordKAM w₁ = encodeBoolWordKAM w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons _ _ => simp [encodeBoolWordKAM] at h
  | cons b₁ t₁ ih =>
      cases w₂ with
      | nil => simp [encodeBoolWordKAM] at h
      | cons b₂ t₂ =>
          simp only [encodeBoolWordKAM, List.map_cons, List.cons.injEq] at h
          rw [encodeBoolKAM_inj h.1, ih h.2]

/-- Every encoded Church Boolean bit is a closed `KTerm` already halted in zero stack depth. -/
theorem encodeBoolKAM_zero_stack (b : Bool) :
    (encodeBoolKAM b).Closed ∧
    kamStepFn (initKAM (encodeBoolKAM b)) = none ∧
    KAMStepMaxStack 0 (initKAM (encodeBoolKAM b)) (initKAM (encodeBoolKAM b)) := by
  cases b <;> exact ⟨by decide, rfl, .refl (Nat.le_refl 0)⟩

/-- **Bridge 2 (`bridge_finite_automata_vs_krivine_kam`):**
Contrasts finite-state DFA compilation and word decision (`FiniteAutomata.compile_accepts`,
`decideWord_iff`, `list_language_regular`) with Krivine's abstract machine, where encoded boolean
bits halt immediately in stack depth `0` (`encodeBoolKAM_zero_stack`), terminating tail chains run
in `O(1)` stack depth `≤ 1`, and wide curried spines require unbounded `Ω(n)` stack depth. -/
theorem bridge_finite_automata_vs_krivine_kam :
    (∀ {w₁ w₂ : List Bool}, encodeBoolWordKAM w₁ = encodeBoolWordKAM w₂ → w₁ = w₂) ∧
    (∀ b : Bool,
      (encodeBoolKAM b).Closed ∧
      kamStepFn (initKAM (encodeBoolKAM b)) = none ∧
      KAMStepMaxStack 0 (initKAM (encodeBoolKAM b)) (initKAM (encodeBoolKAM b))) ∧
    (∀ n : Nat,
      KAMStepMaxStack 1 (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
      ¬ KAMStepMaxStack n (initKAM (wideSpine (n + 1)))
        ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (PNP.FiniteAutomata.compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      decideWord words input = true ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) :=
  ⟨encodeBoolWordKAM_inj,
   encodeBoolKAM_zero_stack,
   fun n => ⟨(krivine07_flagship_non_strictness_and_stack_bound.2.2 n).1,
     (krivine07_flagship_non_strictness_and_stack_bound.2.2 n).2.2⟩,
   compile_accepts,
   decideWord_iff,
   list_language_regular⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Stack Space & Overhead vs. CKS) -/

/-- **Bridge 3 (`bridge_cks_pspace_vs_krivine_stack_space`):**
Pairs Krivine's administrative overhead termination (`kam_no_infinite_overhead`), halted-state
uniqueness (`kamStepStar_halted_unique`), and sharp `O(1)` vs. `Ω(n)` argument-stack separation
(`krivine07_flagship_non_strictness_and_stack_bound`) with Chandra–Kozen–Stockmeyer bounded-space
and alternating-time simulations (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem bridge_cks_pspace_vs_krivine_stack_space :
    (¬ ∃ f : Nat → KAMState, ∀ i : Nat, KAMOverheadStep (f i) (f (i + 1))) ∧
    (∀ {st st₁ st₂ : KAMState},
      KAMStepStar st st₁ → KAMStepStar st st₂ →
      kamStepFn st₁ = none → kamStepFn st₂ = none → st₁ = st₂) ∧
    (∀ n : Nat,
      KAMStepMaxStack 1 (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
      KAMReachesStackDepth (n + 1) (initKAM (wideSpine (n + 1)))
        ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩ ∧
      ¬ KAMStepMaxStack n (initKAM (wideSpine (n + 1)))
        ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨kam_no_infinite_overhead,
   fun h₁ h₂ hh₁ hh₂ => kamStepStar_halted_unique h₁ h₂ hh₁ hh₂,
   krivine07_flagship_non_strictness_and_stack_bound.2.2,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local Readback Invariants vs. QBF Tests) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_krivine_invariants`):**
Contrasts two local-to-global operational certification principles:
1. In the Krivine Abstract Machine, local single-step readback commutation
   (`kamStep_readback_dichotomy`) and strict overhead decrease (`kamOverheadStep_measure_lt`)
   certify global bidirectional `KAM ↔ CBN` equivalence (`kam_iff_cbnBigStep`,
   `kam_infinite_iff_cbn_infinite`) and lazy non-strictness separation (`lazySep_kam_halts`,
   `lazySep_cbv_diverges`);
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction tests
   (`qbfLocalTest`) certifies global evaluation correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_krivine_invariants :
    (∀ {st st' : KAMState}, st.WellScoped → KAMStep st st' →
      readbackState st' = readbackState st ∨ CBNStep (readbackState st) (readbackState st')) ∧
    (∀ {st st' : KAMState}, KAMOverheadStep st st' → stateOverhead st' < stateOverhead st) ∧
    (∀ {t : KTerm}, t.Closed → (KAMInfiniteRun (initKAM t) ↔ CBNInfiniteRun t)) ∧
    (CBNBigStep lazySepTerm cI ∧ ¬ CBVHalts lazySepTerm) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hw hs => kamStep_readback_dichotomy hw hs,
   fun ho => kamOverheadStep_measure_lt ho,
   fun ht => kam_infinite_iff_cbn_infinite ht,
   ⟨lazySep_kam_halts.2.2.2, lazySep_cbv_diverges.2.2⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`krivine07_grand_atlas_synthesis`):**
Unites every flagship theorem of the Krivine (2007) Abstract Machine formalization — overhead
termination and bidirectional `KAM ↔ CBN` equivalence (Flagship Theorem 1), lazy non-strictness
separation against CBV and constant-stack `O(1)` vs. `Ω(n)` bounds (Flagship Theorem 2), and
kernel-verified concrete `rfl` traces for Church Booleans, Church arithmetic (`add 2 3`, `mul 2 3`),
`K v Ω`, and fixed-point combinator `Y` unfolding (Flagship Theorem 3) — with the repository's
unconditional constructive separation core (`unconditional_constructive_separations_choice_free`). -/
theorem krivine07_grand_atlas_synthesis :
    -- (1) Overhead termination & Flagship Theorem 1 (Bidirectional `KAM ↔ CBN` Equivalence):
    ((¬ ∃ f : Nat → KAMState, ∀ i : Nat, KAMOverheadStep (f i) (f (i + 1))) ∧
      (∀ {t u : KTerm}, t.Closed →
        (CBNBigStep t (.lam u) ↔
          ∃ (b : KTerm) (e : Env),
            KAMStepStar (initKAM t) ⟨.lam b, e, []⟩ ∧
            readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
      (∀ {g : Nat} {t u : KTerm}, t.Closed →
        (CBNStepN g t (.lam u) ↔
          ∃ (b : KTerm) (e : Env),
            KAMStepGrabs g (initKAM t) ⟨.lam b, e, []⟩ ∧
            readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
      (∀ {t : KTerm}, t.Closed → (KAMInfiniteRun (initKAM t) ↔ CBNInfiniteRun t))) ∧
    -- (2) Flagship Theorem 2 (Lazy Non-Strictness vs. CBV & `O(1)` vs. `Ω(n)` Stack Bounds):
    ((KAMStepN 2 (initKAM lazySepTerm) ⟨cI, [.mk omegaTerm []], []⟩ ∧
        readbackState ⟨cI, [.mk omegaTerm []], []⟩ = cI ∧
        CBNBigStep lazySepTerm cI ∧
        CBVInfiniteRun lazySepTerm ∧
        ¬ CBVHalts lazySepTerm) ∧
      (KAMInfiniteRun (initKAM omegaTerm) ∧
        ∀ n : Nat, (kamIter n (initKAM omegaTerm)).stack.length ≤ 1) ∧
      (∀ n : Nat,
        KAMStepMaxStack 1 (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
        KAMReachesStackDepth (n + 1) (initKAM (wideSpine (n + 1)))
          ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩ ∧
        ¬ KAMStepMaxStack n (initKAM (wideSpine (n + 1)))
          ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩)) ∧
    -- (3) Flagship Theorem 3 (Concrete `rfl` `KAM` Execution Traces):
    ((kamEvalReadback 20 (.app cNot cTrue) = some cFalse ∧
        kamEvalReadback 20 (.app (.app cAnd cTrue) cFalse) = some cFalse ∧
        kamEvalReadback 20 (.app (.app cOr cFalse) cTrue) = some cTrue ∧
        kamEvalReadback 20 (.app (.app cTrue cI) omegaTerm) = some cI) ∧
      (kamEvalReadback 120 (scottIs 5 (churchToScott (.app (.app cAdd (cNum 2)) (cNum 3)))) =
          some cTrue ∧
        kamEvalReadback 160 (scottIs 6 (churchToScott (.app (.app cMul (cNum 2)) (cNum 3)))) =
          some cTrue) ∧
      (kamEvalReadback 10 (.app (.app cK cI) omegaTerm) = some cI ∧
        (kamRunCount 10 (initKAM (.app (.app cK cI) omegaTerm))).map Prod.snd = some 5) ∧
      (kamEvalReadback 20 (.app cY (.lam cI)) = some cI ∧
        kamEvalReadback 120 (.app (.app cY scottCountdownBody) (scottNum 3)) = some cTrue)) ∧
    -- (4) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨kam_no_infinite_overhead,
    krivine07_flagship_bidirectional_equivalence.1,
    krivine07_flagship_bidirectional_equivalence.2.1,
    krivine07_flagship_bidirectional_equivalence.2.2.2⟩,
   krivine07_flagship_non_strictness_and_stack_bound,
   krivine07_flagship_concrete_traces,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`krivine07_four_barrier_bridge`):**
Pairs the Krivine (2007) bidirectional `KAM ↔ CBN` equivalence, lazy non-strictness separation,
and `O(1)` vs. `Ω(n)` stack-depth sharpness with the repository's consistency-conditional
four-barrier synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem krivine07_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {t u : KTerm}, t.Closed →
      (CBNBigStep t (.lam u) ↔
        ∃ (b : KTerm) (e : Env),
          KAMStepStar (initKAM t) ⟨.lam b, e, []⟩ ∧
          readbackState ⟨.lam b, e, []⟩ = .lam u)) ∧
    (CBNBigStep lazySepTerm cI ∧ ¬ CBVHalts lazySepTerm) ∧
    (∀ n : Nat,
      KAMStepMaxStack 1 (initKAM (tailChain n)) ⟨cI, [], []⟩ ∧
      ¬ KAMStepMaxStack n (initKAM (wideSpine (n + 1)))
        ⟨cI, List.replicate (n + 1) (.mk cI []), []⟩) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun ht => kam_iff_cbnBigStep ht,
   ⟨lazySep_kam_halts.2.2.2, lazySep_cbv_diverges.2.2⟩,
   fun n => ⟨(krivine07_flagship_non_strictness_and_stack_bound.2.2 n).1,
     (krivine07_flagship_non_strictness_and_stack_bound.2.2 n).2.2⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.KrivineMachineKrivine07Atlas
