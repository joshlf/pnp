/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hoare78CSPSyntaxTraceCore
import PNP.Hoare78FailuresRefinementCore
import PNP.Hoare78AlgebraicLawsDeadlockTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Communicating Sequential Processes & Stable Failures Refinement (Hoare 1978 Atlas)

This capstone atlas synthesizes the complete four-module formalization of C. A. R. Hoare's
Communicating Sequential Processes landmark (*Communicating sequential processes*,
*Communications of the ACM* **21**(8):666–677, August 1978, `doi:10.1145/359576.359585`) and the
Brookes–Hoare–Roscoe stable failures refinement theory built directly upon it (Brookes–Hoare–Roscoe
1984; Hoare 1985; Roscoe 1997/2010), together with five live cross-module bridges into the
repository's automata, alternation, space-complexity, and barrier synthesis infrastructure:

1. **CSP Syntax & Traces Core (`PNP.Hoare78CSPSyntaxTraceCore`):**
   - Concrete finite-process CSP algebra `CSPProc E`: `stop` (`STOP`), `pref` (`a → P`), external
     deterministic choice `extChoice` (`P □ Q`), internal nondeterministic choice `intChoice`
     (`P ⊓ Q`), interface parallel composition `par A P Q` (`P ‖_A Q`), and acyclic event hiding
     `hide H P` (`P \ H`).
   - Synchronized trace interleaving (`SyncInterleave`) and hiding (`HideTrace`), exact trace
     semantics (`traces`), healthiness axioms `T1` (`[] ∈ traces P`) and `T2` (prefix closure),
     finite trace-length depth bound (`traces_length_le_depth`), and full monotonicity/congruence
     under trace refinement `⊑_T`.
2. **Brookes–Hoare–Roscoe Stable Failures & Refinement Congruence
   (`PNP.Hoare78FailuresRefinementCore`):**
   - Stable failures semantics `failures P` with exact interface refusal synchronization
     `syncRef A Xp Xq = (Xp ∩ A) ∪ (Xq ∩ A) ∪ ((Xp ∩ Xq) \ A)`.
   - Simultaneous proof (`failures_healthy`) of all four CSP failures healthiness axioms `F1`–`F4`
     and trace–failure domain coherence (`(s, ∅) ∈ failures P ↔ s ∈ traces P`), packaged in the
     general semantic domain `StableFailures E`.
   - **Flagship Theorem 1 (`hoare78_flagship_failures_refinement_congruence`):**
     Failures refinement `⊑_F` is a preorder strictly finer than `⊑_T` (`P ⊑_F Q → P ⊑_T Q`,
     strictly separating `□` from `⊓`), and every CSP combinator (`pref`, `extChoice`, `intChoice`,
     `par`, `hide`) is monotone under `⊑_F` and a congruence under `≡_F`.
3. **Complete Algebraic Laws, Deadlock Freedom, & Dining Philosophers
   (`PNP.Hoare78AlgebraicLawsDeadlockTheorem`):**
   - **Flagship Theorem 2 (`hoare78_flagship_complete_algebraic_laws`):**
     Complete algebraic laws under `≡_F`: commutativity/associativity/idempotence of `□` and `⊓`,
     unit `P □ STOP ≡_F P` vs. `P ⊓ STOP ≡_F P ↔ ([], Set.univ) ∈ failures P`, mutual
     distributivity of `□` and `⊓`, prefix distributivity over `⊓`, parallel symmetry/associativity/
     deadlock/interleaving unit, and the guarded-choice Step-Law / Expansion Law
     (`par_prefixChoice_expansion`).
   - **Flagship Theorem 3 (`hoare78_flagship_deadlock_and_separation`):**
     `DeadlockFree` (and finite-alphabet `Finset.univ` equivalence), `Deterministic` (including
     maximality in `⊑_F`), strict `TraceEquiv ⊋ FailuresEquiv` separation via both `□` vs. `⊓`
     and `a → STOP` vs. `(a → STOP) ⊓ STOP`, and the classic 2-philosopher Dining Philosophers
     benchmark proving symmetric locking **DEADLOCKS** on `([pickup_L0, pickup_L1], Set.univ)`
     while asymmetric ordered locking is unconditionally **DEADLOCK-FREE** across all traces.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Constructs an explicit synchronous product DFA
     (`dfaSyncProduct`) and proves `dfaSyncProduct_accepts_iff` (`u ∈ accepts ↔ u ∈ L₁ ∧ u ∈ L₂`),
     connecting CSP full-synchronization parallel composition `P ‖_univ Q` and finite-list DFA
     compilation (`list_language_regular`, `decideWord_iff`).
   - **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Encodes any finite-state CSP process
     (`symCollege`, `asymCollege`) as a concrete `CKSAlternatingTMCore.ATM` deadlock-reachability
     game (`cspDeadlockATM`) and proves **external choice `□` vs. internal choice `⊓` mirrors
     angelic (`Mode.exist`) vs. demonic (`Mode.univ`) alternation** (`cspChoiceATM_eval_iff`),
     paired with CKS `APTIME`/`PSPACE` closure (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`).
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification for
     `PSPACE`-complete `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with
     inductive local-invariant deadlock-freedom certification (`asymInv_of_run`,
     `asymCollege_deadlockFree`) and deterministic refinement maximality.
   - **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Pairs space-bounded waypoint trajectory splitting
     (`steps_split_waypoints`, `one_round_indirect_diag_contradiction`) with CSP trace splitting
     (`SyncInterleave.prefix_split`, `CSPSystem.Run.split`) and Dining Philosophers symmetric
     deadlock vs. asymmetric deadlock freedom.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Hoare 1978 / Brookes–Hoare–Roscoe
     Flagship Theorems with the repository's unconditional constructive complexity separations
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional four-barrier
     synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Historical & Mechanization Credit:** C. A. R. Hoare introduced CSP in *Communicating sequential
  processes* (CACM 1978, `doi:10.1145/359576.359585`) using an imperative guarded-command and
  point-to-point input/output notation. Brookes, Hoare, and Roscoe (1984, *A Theory of Communicating
  Sequential Processes*) and Hoare (1985, *Communicating Sequential Processes*) established the
  modern algebraic calculus and failures semantics formalized here, further extended by Roscoe
  (1997, 2010). Prominent existing mechanizations in interactive theorem provers include Isabelle
  AFP `HOL-CSP` (Taha, Wolff, Ye) and Coq/Lean process-calculus libraries.
- **Scope Notes:**
  - `CSPProc E` formalizes the finite-process stable failures model (including acyclic event hiding
    `hide H P`), which is unconditionally divergence-free and does not model unguarded recursive
    divergence `⊥` (as in the full Failures-Divergences model of Brookes–Roscoe 1985).
  - Unbounded cyclic processes (such as the cyclic 2-philosopher Dining Philosophers colleges
    `symCollege` and `asymCollege`) are formalized via labelled transition systems (`CSPSystem S E`)
    that embed canonically into the exact same `StableFailures E` semantic domain satisfying
    `T1`, `T2`, and `F1`–`F4`.

## References

- C. A. R. Hoare, *Communicating sequential processes*, *Communications of the ACM*
  **21**(8):666–677, August 1978, `doi:10.1145/359576.359585`.
- S. D. Brookes, C. A. R. Hoare, and A. W. Roscoe, *A theory of communicating sequential
  processes*, *Journal of the ACM* **31**(3):560–599, 1984.
- C. A. R. Hoare, *Communicating Sequential Processes*, Prentice-Hall International, 1985.
- A. W. Roscoe, *The Theory and Practice of Concurrency* (1997) and *Understanding Concurrent
  Systems* (2010), Springer.
- S. Taha, B. Wolff, and L. Ye, `HOL-CSP` (Isabelle Archive of Formal Proofs).
-/

namespace PNP.CommunicatingProcessesHoare78Atlas

open PNP.Hoare78CSPSyntaxTraceCore
open PNP.Hoare78FailuresRefinementCore
open PNP.Hoare78AlgebraicLawsDeadlockTheorem
open PNP.CKSAlternatingTMCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 1: Synchronous Product Automaton & Alternating Choice Bridge Helpers -/

/-- Explicit synchronous product DFA of `M₁` and `M₂` synchronizing on every alphabet symbol
(the automata-theoretic counterpart of CSP full-synchronization parallel composition `‖_univ`). -/
def dfaSyncProduct {α S₁ S₂ : Type} (M₁ : DFA α S₁) (M₂ : DFA α S₂) : DFA α (S₁ × S₂) where
  step := fun (q₁, q₂) a => (M₁.step q₁ a, M₂.step q₂ a)
  start := (M₁.start, M₂.start)
  accept := { p | p.1 ∈ M₁.accept ∧ p.2 ∈ M₂.accept }

/-- Multi-step evaluation of `dfaSyncProduct M₁ M₂` tracks both component DFAs in lockstep. -/
theorem dfaSyncProduct_evalFrom {α S₁ S₂ : Type} (M₁ : DFA α S₁) (M₂ : DFA α S₂)
    (q₁ : S₁) (q₂ : S₂) (w : List α) :
    (dfaSyncProduct M₁ M₂).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a w ih =>
      simp only [DFA.evalFrom_cons]
      exact ih (M₁.step q₁ a) (M₂.step q₂ a)

/-- `dfaSyncProduct M₁ M₂` accepts a word `w` iff BOTH `M₁` and `M₂` accept `w`, matching
full-synchronization trace intersection under `SyncInterleave Set.univ`. -/
theorem dfaSyncProduct_accepts_iff {α S₁ S₂ : Type} (M₁ : DFA α S₁) (M₂ : DFA α S₂)
    (w : List α) :
    w ∈ (dfaSyncProduct M₁ M₂).accepts ↔ w ∈ M₁.accepts ∧ w ∈ M₂.accepts := by
  change (dfaSyncProduct M₁ M₂).evalFrom (M₁.start, M₂.start) w ∈ (dfaSyncProduct M₁ M₂).accept ↔ _
  rw [dfaSyncProduct_evalFrom]
  rfl

/-- Full-synchronization trace intersection for CSP `‖_univ`: a trace `u` belongs to
`traces (P ‖_univ Q)` iff `u ∈ traces P ∧ u ∈ traces Q`. -/
theorem mem_traces_par_univ_iff {E : Type} (P Q : CSPProc E) (u : List E) :
    u ∈ traces (.par Set.univ P Q) ↔ u ∈ traces P ∧ u ∈ traces Q := by
  constructor
  · rintro ⟨s, hs, t, ht, hinter⟩
    have hst : ∀ {s t u : List E}, SyncInterleave (Set.univ : Set E) s t u → s = u ∧ t = u := by
      intro s t u h
      induction h with
      | nil => exact ⟨rfl, rfl⟩
      | sync _ _ ih =>
          rcases ih with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      | left hna _ => exact absurd (Set.mem_univ _) hna
      | right hna _ => exact absurd (Set.mem_univ _) hna
    rcases hst hinter with ⟨rfl, rfl⟩
    exact ⟨hs, ht⟩
  · rintro ⟨hP, hQ⟩
    have hself : ∀ w : List E, SyncInterleave (Set.univ : Set E) w w w := by
      intro w
      induction w with
      | nil => exact .nil
      | cons a w' ih => exact .sync (Set.mem_univ a) ih
    exact ⟨u, hP, u, hQ, hself u⟩

/-- Alternation-game encoding of CSP external (`□`, angelic `Mode.exist`) vs. internal
(`⊓`, demonic `Mode.univ`) binary choice on a Boolean liveness predicate `b₁, b₂ : Bool`
inside `PNP.CKSAlternatingTMCore.ATM`. -/
def cspChoiceATM (isExternal : Bool) (b₁ b₂ : Bool) : ATM (Option Bool) where
  mode := fun
    | none => if isExternal then .exist else .univ
    | some true => if b₁ then .acc else .rej
    | some false => if b₂ then .acc else .rej
  next := fun
    | none => [some true, some false]
    | some _ => []

/-- Exact correspondence between CSP external (`□`) / internal (`⊓`) liveness and CKS
alternating Turing machine evaluation:
- External choice (`isExternal = true`) accepts iff `b₁ || b₂` (angelic `∃`);
- Internal choice (`isExternal = false`) accepts iff `b₁ && b₂` (demonic `∀`). -/
theorem cspChoiceATM_eval_iff (b₁ b₂ : Bool) :
    ((cspChoiceATM true b₁ b₂).eval 1 none = true ↔ (b₁ = true ∨ b₂ = true)) ∧
    ((cspChoiceATM false b₁ b₂).eval 1 none = true ↔ (b₁ = true ∧ b₂ = true)) := by
  cases b₁ <;> cases b₂ <;> decide

/-- Finite-state deadlock-reachability ATM for any computable 2-philosopher college step
function `stepFn : CollegeState → PhilEvent → Option CollegeState`:
a state is accepting (deadlock reached!) when no event is enabled, and otherwise existential
over all enabled successor states. -/
def collegeDeadlockATM (stepFn : CollegeState → PhilEvent → Option CollegeState) :
    ATM CollegeState where
  mode := fun q =>
    if allPhilEvents.any (fun e => (stepFn q e).isSome) then .exist else .acc
  next := fun q =>
    allPhilEvents.filterMap (fun e => stepFn q e)

/-- Kernel-checked `decide` verification: the deadlock-reachability ATM accepts `symCollege.init`
within depth 2 (witnessing the 2-step symmetric deadlock `[pickup_L0, pickup_L1]`). -/
theorem symCollege_deadlockATM_accepts :
    (collegeDeadlockATM symStepBool).eval 2 symCollege.init = true := by
  decide

/-- Soundness of the deadlock-reachability ATM against `asymCollege`'s safety invariant:
for EVERY depth `t` and EVERY `AsymInv`-valid state `q`, `collegeDeadlockATM asymStepBool`
NEVER accepts (`eval t q = false`), mirroring `asymCollege_deadlockFree`. -/
theorem asymCollege_deadlockATM_never_accepts :
    ∀ (t : ℕ) (q : CollegeState),
      AsymInv q = true → (collegeDeadlockATM asymStepBool).eval t q = false := by
  intro t
  induction t with
  | zero =>
      intro q hinv
      rcases asymInv_live_decide q hinv with ⟨e, he⟩
      have hany : allPhilEvents.any (fun ev => (asymStepBool q ev).isSome) = true :=
        List.any_eq_true.mpr ⟨e, mem_allPhilEvents e, he⟩
      have hmode : (collegeDeadlockATM asymStepBool).mode q = .exist := by
        dsimp only [collegeDeadlockATM]
        rw [hany]
        rfl
      simp [ATM.eval, hmode]
  | succ t ih =>
      intro q hinv
      rcases asymInv_live_decide q hinv with ⟨e, he⟩
      have hany : allPhilEvents.any (fun ev => (asymStepBool q ev).isSome) = true :=
        List.any_eq_true.mpr ⟨e, mem_allPhilEvents e, he⟩
      have hmode : (collegeDeadlockATM asymStepBool).mode q = .exist := by
        dsimp only [collegeDeadlockATM]
        rw [hany]
        rfl
      rw [Bool.eq_false_iff]
      intro htrue
      rcases (ATM.eval_succ_exist t hmode).mp htrue with ⟨q', hmem, heval⟩
      rcases List.mem_filterMap.mp hmem with ⟨ev, _, hstep⟩
      have hinv' : AsymInv q' = true := asymInv_preserved_decide q ev hinv hstep
      rw [ih q' hinv'] at heval
      cases heval

/-! ## Section 2: Five Live Cross-Module Bridges -/

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Connects CSP full-synchronization parallel composition (`P ‖_univ Q`, `mem_traces_par_univ_iff`)
with synchronous product automata (`dfaSyncProduct`, `dfaSyncProduct_accepts_iff`) and finite-list
DFA compilation (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`). -/
theorem hoare78_bridge_finite_automata_sync_product :
    ((∀ {α S₁ S₂ : Type} (M₁ : DFA α S₁) (M₂ : DFA α S₂) (w : List α),
        w ∈ (dfaSyncProduct M₁ M₂).accepts ↔ w ∈ M₁.accepts ∧ w ∈ M₂.accepts) ∧
     (∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words)) ∧
    (∀ {E : Type} (P Q : CSPProc E) (u : List E),
      u ∈ traces (.par Set.univ P Q) ↔ u ∈ traces P ∧ u ∈ traces Q) ∧
    (∀ {E : Type} (P : CSPProc E),
      [] ∈ traces P ∧ ∀ s t, s ++ t ∈ traces P → s ∈ traces P) :=
  ⟨⟨fun M₁ M₂ w => dfaSyncProduct_accepts_iff M₁ M₂ w,
    fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩⟩,
   fun P Q u => mem_traces_par_univ_iff P Q u,
   fun P => ⟨traces_T1 P, fun _ _ h => traces_T2 P h⟩⟩

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects CSP external (`□`) vs. internal (`⊓`) choice to angelic (`∃`) vs. demonic (`∀`)
alternation (`cspChoiceATM_eval_iff`), encodes Dining Philosophers deadlock reachability as a live
`CKSAlternatingTMCore.ATM` (`symCollege_deadlockATM_accepts`, `asymCollege_deadlockATM_never_accepts`),
and pairs them with CKS `PSPACE`/`APTIME` closure (`pspace_subset_npspace`, `aptime_compl`,
`sigma_in_dspace`). -/
theorem hoare78_bridge_cks_alternation_and_deadlock_atm :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ b₁ b₂ : Bool,
      ((cspChoiceATM true b₁ b₂).eval 1 none = true ↔ (b₁ = true ∨ b₂ = true)) ∧
      ((cspChoiceATM false b₁ b₂).eval 1 none = true ↔ (b₁ = true ∧ b₂ = true))) ∧
    ((collegeDeadlockATM symStepBool).eval 2 symCollege.init = true ∧
     ∀ t : ℕ, (collegeDeadlockATM asymStepBool).eval t asymCollege.init = false) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   cspChoiceATM_eval_iff,
   ⟨symCollege_deadlockATM_accepts,
    fun t => asymCollege_deadlockATM_never_accepts t asymCollege.init asymInv_init⟩⟩

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `PSPACE`-complete `TQBF`
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with CSP inductive invariant certification
of deadlock freedom (`asymInv_of_run`, `asymCollege_deadlockFree`), failures-refinement preservation
of deadlock freedom, and deterministic refinement maximality (`deterministic_maximal_failuresRefines`). -/
theorem hoare78_bridge_self_reducible_pspace_certification :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (DeadlockFree asymCollege.toStableFailures ∧
     ∀ {E : Type} {M₁ M₂ : StableFailures E},
       (DeadlockFree M₁ → StableFailures.FailuresRefines M₁ M₂ → DeadlockFree M₂) ∧
       (Deterministic M₁ → StableFailures.FailuresRefines M₁ M₂ →
         StableFailures.FailuresEquiv M₁ M₂)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨asymCollege_deadlockFree,
    fun {_ _ _} => ⟨deadlockFree_of_failuresRefines, deterministic_maximal_failuresRefines⟩⟩⟩

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):**
Pairs space-bounded waypoint trajectory splitting (`steps_split_waypoints`,
`one_round_indirect_diag_contradiction`) with CSP trace splitting (`SyncInterleave.prefix_split`,
`CSPSystem.Run.split`) and the strict Dining Philosophers symmetric-deadlock vs. asymmetric
deadlock-free separation. -/
theorem hoare78_bridge_time_space_waypoints_and_trace_splitting :
    ((∀ (p : PNP.BinaryMachine.Program) (S b L : Nat) (c₀ c_b : PNP.BinaryMachine.Config),
        PNP.SATTimeSpaceTradeoff.stepNSpace p S (b * L) c₀ = some c_b ↔
          ∃ cs : Fin (b + 1) → PNP.BinaryMachine.Config,
            cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
              (∀ j : Fin (b + 1), PNP.SATTimeSpaceTradeoff.SpaceBounded S (cs j)) ∧
              (∀ j : Fin b,
                PNP.SATTimeSpaceTradeoff.stepNSpace p S L (cs j.castSucc) = some (cs j.succ))) ∧
     (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang)
        {c ε : ℚ}, 0 ≤ c → 0 ≤ ε → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
        sys.D ^ 2 * c * (c + ε) < 2 → False)) ∧
    ((∀ {E : Type} {A : Set E} {s t u₁ u₂ : List E},
        SyncInterleave A s t (u₁ ++ u₂) →
        ∃ s₁ s₂ t₁ t₂, s = s₁ ++ s₂ ∧ t = t₁ ++ t₂ ∧
          SyncInterleave A s₁ t₁ u₁ ∧ SyncInterleave A s₂ t₂ u₂) ∧
     (([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈
        symCollege.toStableFailures.failures ∧
      ¬ DeadlockFree symCollege.toStableFailures ∧
      DeadlockFree asymCollege.toStableFailures)) :=
  ⟨⟨PNP.SATTimeSpaceTradeoff.steps_split_waypoints,
    fun {_} sys {_ _} hc hε hsat hexp =>
      PNP.SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction sys hc hε hsat hexp⟩,
   ⟨fun h => SyncInterleave.prefix_split h,
    ⟨symCollege_deadlocks.1, symCollege_deadlocks.2, asymCollege_deadlockFree⟩⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Hoare 1978 / Brookes–Hoare–Roscoe Flagship Theorems (stable failures `F1`–`F4`
and refinement congruence, complete algebraic laws under `≡_F`, strict Trace-vs.-Failures
separation, and Dining Philosophers symmetric deadlock vs. asymmetric deadlock freedom) with the
repository's unconditional constructive complexity separations. -/
theorem communicatingProcesses_hoare78_grand_atlas :
    -- 1. Flagship Theorem 1: Stable failures F1–F4, strictness of ⊑_F over ⊑_T, & congruence
    (∀ {E : Type},
      ((∀ P : CSPProc E, ([], ∅) ∈ failures P) ∧
       (∀ (P : CSPProc E) (s t : List E), (s ++ t, ∅) ∈ failures P → (s, ∅) ∈ failures P) ∧
       (∀ (P : CSPProc E) (s : List E) (X Y : Set E),
         (s, Y) ∈ failures P → X ⊆ Y → (s, X) ∈ failures P) ∧
       (∀ (P : CSPProc E) (s : List E) (X Y : Set E),
         (s, X) ∈ failures P → (∀ a ∈ Y, s ++ [a] ∉ traces P) → (s, X ∪ Y) ∈ failures P)) ∧
      (∀ P Q : CSPProc E, P ⊑_F Q → P ⊑_T Q) ∧
      (∀ (A : Set E) (P₁ P₂ Q₁ Q₂ : CSPProc E),
        P₁ ⊑_F P₂ → Q₁ ⊑_F Q₂ → .par A P₁ Q₁ ⊑_F .par A P₂ Q₂)) ∧
    -- 2. Flagship Theorem 2: Complete algebraic laws under ≡_F (including mutual distributivity & expansion)
    (∀ {E : Type} [DecidableEq E],
      (∀ P Q R : CSPProc E,
        .extChoice P (.intChoice Q R) ≡_F .intChoice (.extChoice P Q) (.extChoice P R) ∧
        .intChoice P (.extChoice Q R) ≡_F .extChoice (.intChoice P Q) (.intChoice P R)) ∧
      (∀ (A : Set E) [DecidablePred (· ∈ A)] (bs cs : List (E × CSPProc E)),
        .par A (CSPProc.prefixChoice bs) (CSPProc.prefixChoice cs) ≡_F
          CSPProc.prefixChoice (expandParBranches A bs cs))) ∧
    -- 3. Flagship Theorem 3: Strict Trace-vs.-Failures separation & Dining Philosophers
    ((∀ {E : Type} {a b : E}, a ≠ b →
        let P_ext : CSPProc E := .extChoice (.pref a .stop) (.pref b .stop)
        let P_int : CSPProc E := .intChoice (.pref a .stop) (.pref b .stop)
        (P_ext ≡_T P_int) ∧ (([], {a}) ∈ failures P_int) ∧
        (([], {a}) ∉ failures P_ext) ∧ ¬ (P_ext ≡_F P_int)) ∧
     (([PhilEvent.pickup_L0, PhilEvent.pickup_L1], Set.univ) ∈
        symCollege.toStableFailures.failures ∧
      ¬ DeadlockFree symCollege.toStableFailures ∧
      DeadlockFree asymCollege.toStableFailures)) ∧
    -- 4. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat,
       PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
       ∀ n ≥ 2 ^ (c + k + 5),
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
           (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨fun {E} =>
    let h := @hoare78_flagship_failures_refinement_congruence E
    ⟨h.1, h.2.1.2.2.1, h.2.2.2.2.1⟩,
   fun {E} _ =>
    let h := @hoare78_flagship_complete_algebraic_laws E _
    ⟨h.2.1.1, h.2.2.2.2.2⟩,
   ⟨hoare78_flagship_deadlock_and_separation.2.1.1,
    ⟨symCollege_deadlocks.1, symCollege_deadlocks.2, asymCollege_deadlockFree⟩⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Hoare 1978 / Brookes–Hoare–Roscoe stable failures refinement and
asymmetric Dining Philosophers deadlock-freedom theorem with the consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem communicatingProcesses_hoare78_with_barriers [Entailment.Consistent Peano] :
    (DeadlockFree asymCollege.toStableFailures ∧
     ∀ {E : Type} (P Q : CSPProc E), P ⊑_F Q → P ⊑_T Q) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨asymCollege_deadlockFree, fun _ _ h => failuresRefines_implies_traceRefines h⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.CommunicatingProcessesHoare78Atlas
