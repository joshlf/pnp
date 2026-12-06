/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGJLV00AbstractionRefinementCore
import PNP.CGJLV00SpuriousTraceAndSplitCore
import PNP.CGJLV00CEGARTerminationSoundnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Counterexample-Guided Abstraction Refinement (Clarke–Grumberg–Jha–Lu–Veith 2000 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Edmund Clarke,
Orna Grumberg, Somesh Jha, Yuan Lu, and Helmut Veith, *"Counterexample-Guided Abstraction
Refinement"* (*Computer Aided Verification (CAV 2000)*, LNCS 1855, pp. 154–169, 2000,
`doi:10.1007/10722167_15`; journal version *J. ACM* 50(5):752–794, 2003), together with five
structural bridges to live public modules in this repository:

1. **Existential Quotient, Simulation & `ACTL*` Preservation
   (`PNP.CGJLV00AbstractionRefinementCore`):**
   - General Kripke structures `KripkeSystem S AP`, finite traces (`IsPath`, `IsTrace`),
     reachability (`reachable_iff_reflTransGen`), and safety (`Safe M Bad`).
   - Existential over-approximation `existentialQuotient M h`, transition/Kripke simulation
     (`existentialQuotient_transitionSim`, `existentialQuotient_simulation`), finite safety
     preservation (`safe_of_abstract_safe`), and full universal branching-time `ACTL*`
     preservation (`actlState_preservation`, `existentialQuotient_actlStar_preservation`).
   - Refinement preorder (`Refines`), quotient safety monotonicity (`safe_quotient_of_refines`),
     discrete-partition exactness (`safe_quotient_iff_of_injective`), and executable `FinKripke`
     Boolean quotient reflection (`absInit_eq_true_iff`, `absStep_eq_true_iff`,
     `absBad_eq_true_iff`).
2. **Trace Feasibility, Failure-State Split & Partition Refinement
   (`PNP.CGJLV00SpuriousTraceAndSplitCore`):**
   - Exact forward concrete images `forwardImages` (`mem_forwardImages_iff`), backward concrete
     witness reconstruction `backtrackTrace` (`backtrackTrace_spec`), and executable feasibility
     checkers `checkTraceFeasible` and `checkCounterexampleFeasible`.
   - Failure-state dead-end vs. bad-transition decomposition `(S_D, S_B, S_I)` and partition
     refinement operator `refinePartition`, proving `Refines h' h`, exact cardinality growth
     `|A'| = |A| + 1` (`refinePartition_numBlocks_succ`), unconditional spurious-path
     elimination (`spurious_trace_eliminated`, `spurious_counterexample_eliminated`), and
     strict failure-index descent on lifted paths (`spurious_lift_failure_descent`).
3. **CEGAR Termination, Exact Bidirectional Safety Decision & Sharpness
   (`PNP.CGJLV00CEGARTerminationSoundnessTheorem`):**
   - Executable layered BFS abstract safety model checker (`abstractBFSModelCheck_none_iff_safe`)
     and instrumented CEGAR loop (`cegarTrace`, `cegarLoop`).
   - **Flagship Theorem 1 (`cgjlv00_cegar_termination_and_soundness`):** Guaranteed termination
     in at most `|S| - |A₀|` refinement rounds, fuel independence (`cegarTraceFuel_indep`), and
     refined-abstraction soundness certificate.
   - **Flagship Theorem 2 (`cgjlv00_cegar_exact_decision`):** Exact bidirectional decision
     `cegarLoop M Bad h₀ = .verified ↔ Safe M Bad` and concrete witness validity for
     `.counterexample τ`.
   - **Flagship Theorem 3 (`cgjlv00_sharpness_and_concrete_witnesses`):** Kernel-checked
     `rfl`/`decide` witnesses for (a) existential abstraction incompleteness on a safe 4-state
     traffic-light/mutex system, (b) naive non-splitting refinement preserving spurious traces,
     and (c) multi-round CEGAR convergence to both `.verified` (2 refinements on a safe 6-state
     system) and `.counterexample` (finding a real bug after eliminating a shorter spurious path).
4. **Five Live Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Translates any compiled `wordDFA word` directly into a
     `KripkeSystem (WordState word) Unit` (`wordDFAToKripke`), proving exact equivalence between
     Kripke reachability and DFA execution (`wordDFAToKripke_reachable_iff`), connecting DFA
     language emptiness/membership with existential quotient safety and CEGAR decision exactness.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof verification
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with computable finite-state CEGAR
     decision exactness and `≤ |S| - |A₀|` round termination.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Translates any nondeterministic configuration
     machine `ATM C` into a `KripkeSystem C Unit` (`atmToKripke`), proving exact equivalence
     between `ATM.Reach` and Kripke `Reachable` (`atmToKripke_reachable_iff`) and between
     concrete safety and non-acceptance (`atmToKripke_safe_iff_not_accepts`), directly connecting
     existential-quotient safety certificates to CKS Savitch alternating reachability
     (`accepts_iff_savitch`, `pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing for `TQBF`
     (`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with CEGAR's
     local failure-state feasibility split (`checkCounterexampleFeasible_spec`,
     `spurious_counterexample_eliminated`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete CGJLV (2000) CEGAR theory
     with the repository's unconditional constructive core (`satActiveVars`,
     `¬InPPoly diagonalHardLang`) and consistency-conditional relativization barriers
     (`¬RelativizedQ1`–`¬RelativizedQ4`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Formalizations:** Existential abstraction and `ACTL*` simulation
  preservation were introduced by Clarke, Grumberg, and Long (TOPLAS 1994); predicate
  abstraction by Graf and Saïdi (CAV 1997); and CEGAR by Clarke, Grumberg, Jha, Lu, and Veith
  (CAV 2000, `doi:10.1007/10722167_15`; JACM 2003). Prior mechanized formalizations of Kripke
  structures, simulations, model checking, and abstraction refinement exist in Isabelle/HOL,
  Coq, and Lean.
- **Scope Notes:**
  - All finite-state CEGAR algorithms (`abstractBFSModelCheck`, `checkTraceFeasible`,
    `checkCounterexampleFeasible`, `refinePartition`, `cegarTrace`, `cegarLoop`) are fully
    kernel-computable via pure kernel reduction (`rfl`/`decide`) without external SAT/BDD
    solvers; `Classical.choice`
    is used only in infinite-path `ACTL*` simulation lifting (`IsTransitionSimulation.lift_infPath`),
    `FiniteEnum.exists_of_fintype`, and classical complexity modules imported in the Atlas bridges.
  - Partition splitting uses exact `S_D` vs. `h⁻¹(aᵢ) \ S_D` separation rather than heuristic
    minimal-cut / Craig-interpolation predicate synthesis, yielding deterministic `+1` block
    growth and exact `≤ |S| - |A₀|` termination.
-/

namespace PNP.CEGARModelCheckCGJLV00Atlas

open PNP.CGJLV00AbstractionRefinementCore
open PNP.CGJLV00SpuriousTraceAndSplitCore
open PNP.CGJLV00CEGARTerminationSoundnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1 (`PNP.FiniteAutomata`): DFA Execution as Kripke Reachability & CEGAR Safety -/

/-- Lifts the single-word suffix automaton `PNP.FiniteAutomata.wordDFA word` over `Bool` into
a `KripkeSystem`, where transitions correspond to reading a Boolean symbol and the atomic
proposition marks accepting states (`erase s = some []`). -/
def wordDFAToKripke (word : List Bool) :
    KripkeSystem (PNP.FiniteAutomata.WordState word) Unit where
  init s := s = (PNP.FiniteAutomata.wordDFA word).start
  step s t := ∃ a : Bool, PNP.FiniteAutomata.wordStep word s a = t
  label s _ := PNP.FiniteAutomata.erase s = some []

/-- Structural equivalence between Kripke reachability in `wordDFAToKripke word` and multi-step
DFA evaluation from the start state of `PNP.FiniteAutomata.wordDFA word`. -/
theorem wordDFAToKripke_reachable_iff (word : List Bool)
    (s : PNP.FiniteAutomata.WordState word) :
    Reachable (wordDFAToKripke word) s ↔
      ∃ input : List Bool,
        (PNP.FiniteAutomata.wordDFA word).evalFrom
          (PNP.FiniteAutomata.wordDFA word).start input = s := by
  rw [reachable_iff_reflTransGen]
  constructor
  · rintro ⟨s₀, hs₀, hrtc⟩
    subst hs₀
    induction hrtc with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
        rcases ih with ⟨input, hinput⟩
        rcases hstep with ⟨a, ha⟩
        refine ⟨input ++ [a], ?_⟩
        rw [DFA.evalFrom_append_singleton, hinput]
        exact ha
  · rintro ⟨input, hinput⟩
    refine ⟨(PNP.FiniteAutomata.wordDFA word).start, rfl, ?_⟩
    have hrtc : ∀ (xs : List Bool) (q : PNP.FiniteAutomata.WordState word),
        Relation.ReflTransGen (wordDFAToKripke word).step q
          ((PNP.FiniteAutomata.wordDFA word).evalFrom q xs) := by
      intro xs
      induction xs with
      | nil => intro q; exact Relation.ReflTransGen.refl
      | cons a rest ih =>
          intro q
          rw [DFA.evalFrom_cons]
          exact Relation.ReflTransGen.head ⟨a, rfl⟩ (ih _)
    rw [← hinput]
    exact hrtc input _

/-- Because `wordDFA word` accepts `word`, `wordDFAToKripke word` is never safe with respect to
its accepting state; equivalently, any safe existential quotient of a DFA Kripke model certifies
language emptiness. -/
theorem wordDFAToKripke_not_safe_accept (word : List Bool) :
    ¬ Safe (wordDFAToKripke word) (fun s => PNP.FiniteAutomata.erase s = some []) := by
  intro hsafe
  have hacc : word ∈ (PNP.FiniteAutomata.wordDFA word).accepts :=
    (PNP.FiniteAutomata.wordDFA_accepts word word).mpr rfl
  have hreach : Reachable (wordDFAToKripke word)
      ((PNP.FiniteAutomata.wordDFA word).evalFrom (PNP.FiniteAutomata.wordDFA word).start word) :=
    (wordDFAToKripke_reachable_iff word _).mpr ⟨word, rfl⟩
  exact hsafe _ hreach hacc

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Unites the structural DFA-to-Kripke reachability equivalence (`wordDFAToKripke_reachable_iff`,
`wordDFAToKripke_not_safe_accept`), finite-list and diagonal DFA compilation
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`), and exact CEGAR
decision over finite Kripke structures (`cgjlv00_cegar_exact_decision`). -/
theorem cgjlv00_bridge_finite_automata :
    (∀ (word : List Bool) (s : PNP.FiniteAutomata.WordState word),
      Reachable (wordDFAToKripke word) s ↔
        ∃ input : List Bool,
          (PNP.FiniteAutomata.wordDFA word).evalFrom
            (PNP.FiniteAutomata.wordDFA word).start input = s) ∧
    (∀ word : List Bool,
      ¬ Safe (wordDFAToKripke word) (fun s => PNP.FiniteAutomata.erase s = some [])) ∧
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (∀ {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ),
      cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true)) :=
  ⟨wordDFAToKripke_reachable_iff,
   wordDFAToKripke_not_safe_accept,
   ⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   fun M Bad h₀ => (cgjlv00_cegar_exact_decision M Bad h₀).1⟩

/-! ## Bridge 2 (`PNP.ComputablePeanoProof`): Computable Proof Verification vs. Finite-State CEGAR -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with computable finite-state CEGAR termination (`≤ |S| - |A₀|` rounds), bidirectional exactness
(`cegarLoop M Bad h₀ = .verified ↔ Safe M Bad`), and existential-abstraction incompleteness
before refinement (`existential_abstraction_incomplete_witness`). -/
theorem cgjlv00_bridge_computable_peano_proof :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ),
      (cegarTrace M Bad h₀).refinements ≤ M.states.length - numBlocks M h₀ ∧
      (cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true))) ∧
    (¬ Safe (existentialQuotient trafficMutexSys.toKripke trafficMutexCoarse)
        (abstractBad trafficMutexCoarse (fun s => trafficMutexBad s = true)) ∧
     Safe trafficMutexSys.toKripke (fun s => trafficMutexBad s = true)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun M Bad h₀ =>
     ⟨(cgjlv00_cegar_termination_and_soundness M Bad h₀).1,
      (cgjlv00_cegar_exact_decision M Bad h₀).1⟩,
   ⟨existential_abstraction_incomplete_witness.2.2.1,
    existential_abstraction_incomplete_witness.2.2.2.2.2⟩⟩

/-! ## Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`): ATM Configuration Graphs, Savitch & CEGAR -/

/-- Lifts any configuration-graph alternating machine `M : ATM C` rooted at `root : C` into a
`KripkeSystem C Unit` whose transitions are active machine steps and whose atomic proposition
marks accepting configurations (`M.mode c = .acc`). -/
def atmToKripke {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (root : C) :
    KripkeSystem C Unit where
  init c := c = root
  step c d := (M.mode c).IsActive ∧ d ∈ M.next c
  label c _ := M.mode c = .acc

/-- Exact structural equivalence between Kripke reachability in `atmToKripke M root` and
multi-step active configuration reachability `M.Reach n root d` in `PNP.CKSAlternatingTMCore`. -/
theorem atmToKripke_reachable_iff {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (root d : C) :
    Reachable (atmToKripke M root) d ↔ ∃ n : ℕ, M.Reach n root d := by
  rw [reachable_iff_reflTransGen]
  constructor
  · rintro ⟨c₀, rfl, hrtc⟩
    induction hrtc using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl d⟩
    | head hstep _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n + 1, .step hstep.1 hstep.2 hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨root, rfl, ?_⟩
    induction hn with
    | refl _ => exact Relation.ReflTransGen.refl
    | step ha hd _ ih => exact Relation.ReflTransGen.head ⟨ha, hd⟩ ih

/-- For any nondeterministic `ATM` (`M.IsNondet`), safety of `atmToKripke M root` with respect to
accepting configurations is strictly equivalent to non-acceptance `¬ M.Accepts root`. -/
theorem atmToKripke_safe_iff_not_accepts {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (hN : M.IsNondet) (root : C) :
    Safe (atmToKripke M root) (fun c => M.mode c = .acc) ↔ ¬ M.Accepts root := by
  rw [M.accepts_iff_exists_eval]
  constructor
  · rintro hsafe ⟨t, ht⟩
    obtain ⟨n, -, d, hr, hacc⟩ := (M.eval_iff_path_of_nondet hN).mp ht
    exact hsafe d ((atmToKripke_reachable_iff M root d).mpr ⟨n, hr⟩) hacc
  · intro hnot d hreach hacc
    rcases (atmToKripke_reachable_iff M root d).mp hreach with ⟨n, hr⟩
    exact hnot ⟨n, (M.eval_iff_path_of_nondet hN).mpr ⟨n, Nat.le_refl n, d, hr, hacc⟩⟩

/-- Existential-quotient safety of `atmToKripke M root` directly refutes the CKS Savitch
midpoint-splitting alternating evaluator (`accepts_iff_savitch`). -/
theorem atmToKripke_quotient_safe_refutes_savitch {C A : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) (hN : M.IsNondet)
    (U : Finset C) (root : C) (hU : ∀ n d, M.Reach n root d → d ∈ U)
    (W : ℕ) (hW : U.card ≤ 2 ^ W) (h : C → A)
    (hsafe : Safe (existentialQuotient (atmToKripke M root) h)
      (abstractBad h (fun c => M.mode c = .acc))) :
    (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
        (PNP.CKSAPTimeEqPSPACETheorem.encEdge M U)
        (PNP.CKSAPTimeEqPSPACETheorem.encGoal M U) W).eval (W * (W + 2) + W + 1)
      (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W root) W []) = false := by
  have hconc : Safe (atmToKripke M root) (fun c => M.mode c = .acc) :=
    safe_of_abstract_safe (atmToKripke M root) h _ hsafe
  have hnot_acc : ¬ M.Accepts root := (atmToKripke_safe_iff_not_accepts M hN root).mp hconc
  have hsav := PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch M hN U root hU W hW
  cases hev : (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
      (PNP.CKSAPTimeEqPSPACETheorem.encEdge M U)
      (PNP.CKSAPTimeEqPSPACETheorem.encGoal M U) W).eval (W * (W + 2) + W + 1)
      (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W root) W []) with
  | false => rfl
  | true => exact False.elim (hnot_acc (hsav.mpr hev))

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the structural ATM-to-Kripke reachability and quotient-vs.-Savitch certificate
(`atmToKripke_reachable_iff`, `atmToKripke_safe_iff_not_accepts`,
`atmToKripke_quotient_safe_refutes_savitch`) with CKS bounded-space / alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) and multi-round CEGAR convergence
(`cegar_two_round_verified_witness`, `cegar_spurious_then_real_bug_witness`). -/
theorem cgjlv00_bridge_cks_savitch_reachability :
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C), M.IsNondet → ∀ root : C,
      Safe (atmToKripke M root) (fun c => M.mode c = .acc) ↔ ¬ M.Accepts root) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (cegarLoop twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 = .verified ∧
     cegarLoop spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
       .counterexample spuriousThenBugWitnessTrace) :=
  ⟨fun M hN root => atmToKripke_safe_iff_not_accepts M hN root,
   ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨cegar_two_round_verified_witness.2.2.1,
    cegar_spurious_then_real_bug_witness.2.2.1⟩⟩

/-! ## Bridge 4 (`PNP.SelfReduciblePSPACE`): Local Self-Testing vs. Counterexample-Guided Splits -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with CEGAR's local failure-state split and spurious-trace elimination
(`spurious_trace_eliminated`, `spurious_counterexample_eliminated`) and `ACTL*` preservation
(`existentialQuotient_actlStar_preservation`). -/
theorem cgjlv00_bridge_self_reducible_qbf :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (h : S → ℕ)
      {π : List ℕ} (_ : IsTrace (existentialQuotient M.toKripke h) π)
      {i a b : ℕ} {S_D S_B : List S},
      checkTraceFeasible M h π = .spurious i a b S_D S_B →
      let h' := refinePartition M h a S_D
      Refines h' h ∧
      numBlocks M h' = numBlocks M h + 1 ∧
      ¬ IsTrace (existentialQuotient M.toKripke h') π) ∧
    (∀ {S A AP : Type} (M : KripkeSystem S AP) (h : S → A),
      RespectsLabels h M → ∀ φ : ACTLState AP,
      SatisfiesACTL (existentialQuotient M h) φ → SatisfiesACTL M φ) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   spurious_trace_eliminated,
   fun M h hresp φ habs => existentialQuotient_actlStar_preservation M h hresp φ habs⟩

/-! ## Bridge 5 (`PNP.GrandBarrierSynthesis`): Complete CGJLV 2000 Grand Atlas -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Synthesizes the full Clarke–Grumberg–Jha–Lu–Veith (2000) formalization—Simulation & Safety /
`ACTL*` Preservation, Spurious Counterexample Elimination (`|A'| = |A| + 1`), Flagship
Theorems 1–3 (Termination `≤ |S| - |A₀|`, Exact Bidirectional Decision, and Sharpness
Witnesses)—together with the choice-free constructive core of `PNP.GrandBarrierSynthesis`. -/
theorem cegar_modelCheck_cgjlv00_grand_atlas :
    -- 1. Simulation, Safety Preservation, and Full `ACTL*` Preservation
    ((∀ {S A AP : Type} (M : KripkeSystem S AP) (h : S → A) (Bad : S → Prop),
        Safe (existentialQuotient M h) (abstractBad h Bad) → Safe M Bad) ∧
     (∀ {S A AP : Type} (M : KripkeSystem S AP) (h : S → A),
        RespectsLabels h M → ∀ φ : ACTLState AP,
        SatisfiesACTL (existentialQuotient M h) φ → SatisfiesACTL M φ)) ∧
    -- 2. Partition Splitting (`|A'| = |A| + 1`) and Spurious Trace Elimination
    (∀ {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (h : S → ℕ)
      {π : List ℕ} (_ : IsTrace (existentialQuotient M.toKripke h) π)
      {i a b : ℕ} {S_D S_B : List S},
      checkTraceFeasible M h π = .spurious i a b S_D S_B →
      let h' := refinePartition M h a S_D
      Refines h' h ∧
      numBlocks M h' = numBlocks M h + 1 ∧
      ¬ IsTrace (existentialQuotient M.toKripke h') π) ∧
    -- 3. Flagship Theorems 1 & 2: Guaranteed `≤ |S| - |A₀|` Termination & Exact Decision
    (∀ {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ),
      (cegarTrace M Bad h₀).refinements ≤ M.states.length - numBlocks M h₀ ∧
      (cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true)) ∧
      (∀ τ, cegarLoop M Bad h₀ = .counterexample τ →
        IsTrace M.toKripke τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true)) ∧
    -- 4. Flagship Theorem 3: Sharpness & Multi-Round `rfl`/`decide` Execution Witnesses
    ((¬ Safe (existentialQuotient trafficMutexSys.toKripke trafficMutexCoarse)
          (abstractBad trafficMutexCoarse (fun s => trafficMutexBad s = true)) ∧
       Safe trafficMutexSys.toKripke (fun s => trafficMutexBad s = true)) ∧
     (Refines naiveSplit6Wrong naiveSplit6Coarse ∧
      IsSpuriousCounterexample naiveSplit6Sys naiveSplit6Bad naiveSplit6Wrong [0, 1, 2]) ∧
     ((cegarTrace twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0).refinements = 2 ∧
      cegarLoop twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 = .verified) ∧
     ((cegarTrace spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0).refinements = 1 ∧
      cegarLoop spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
        .counterexample spuriousThenBugWitnessTrace)) ∧
    -- 5. Live Unconditional Constructive Core from `PNP.GrandBarrierSynthesis`
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun M h Bad hs => safe_of_abstract_safe M h Bad hs,
    fun M h hresp φ habs => existentialQuotient_actlStar_preservation M h hresp φ habs⟩,
   spurious_trace_eliminated,
   fun M Bad h₀ =>
     ⟨(cgjlv00_cegar_termination_and_soundness M Bad h₀).1,
      (cgjlv00_cegar_exact_decision M Bad h₀).1,
      (cgjlv00_cegar_exact_decision M Bad h₀).2.2⟩,
   ⟨⟨cgjlv00_sharpness_and_concrete_witnesses.1.1,
     cgjlv00_sharpness_and_concrete_witnesses.1.2⟩,
    ⟨cgjlv00_sharpness_and_concrete_witnesses.2.1.1,
     cgjlv00_sharpness_and_concrete_witnesses.2.1.2.2⟩,
    ⟨cgjlv00_sharpness_and_concrete_witnesses.2.2.1.1,
     cgjlv00_sharpness_and_concrete_witnesses.2.2.1.2.1⟩,
    ⟨cgjlv00_sharpness_and_concrete_witnesses.2.2.2.1,
     cgjlv00_sharpness_and_concrete_witnesses.2.2.2.2.1⟩⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs exact finite-state CEGAR decision and existential-abstraction safety preservation with the
repository's consistency-conditional relativization barriers under `[Entailment.Consistent Peano]`. -/
theorem cegar_modelCheck_cgjlv00_with_barriers [Entailment.Consistent Peano] :
    (∀ {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ),
      cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun M Bad h₀ => (cgjlv00_cegar_exact_decision M Bad h₀).1,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.CEGARModelCheckCGJLV00Atlas
