/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bradley11RelativeInductiveCore
import PNP.Bradley11FramePropagationCore
import PNP.Bradley11IC3SoundnessTerminationTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Property-Directed Reachability & SAT-Based Model Checking without Unrolling (Bradley 2011 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Aaron R. Bradley's
VMCAI 2011 landmark (*SAT-Based Model Checking without Unrolling*, LNCS 6538, pp. 70–87,
`doi:10.1007/978-3-642-18275-4_7`; see also Een–Mishchenko–Brayton FMCAD 2011 PDR and Bradley
SAT 2012 *Understanding IC3*) together with five live structural bridges across the repository's
automata, computability, alternation, self-reducibility, and barrier-synthesis modules:

1. **Relative Inductiveness & Five-Invariant Frame Trace (`PNP.Bradley11RelativeInductiveCore`):**
   - Concrete finite symbolic transition systems `FinTS S`, reachability (`ReachIn`,
     `ReachInAtMost`, `Reachable`), counterexample traces (`ValidCounterexample`), inductive
     invariants (`IndInv`, `IsOneInductive`), relative inductiveness (`RelInd`), and Bradley's
     five frame-trace invariants (`FrameTrace`, `FiveFrameInvariants`).
   - **IC3 Inductive Fixpoint Convergence Lemma (`frameTrace_fixpoint_indInv`):** Adjacent
     containment `F_{i+1} ⊆ F_i` certifies `IndInvBool ts F_i ∧ Safe ts`.
   - **Pigeonhole Convergence Bound (`frameTrace_pigeonhole_fixpoint`,
     `frameTrace_fintype_pigeonhole_fixpoint`):** Any valid trace with more than `|S| + 1` frames
     necessarily reaches a fixpoint.
   - Propositional bitvector states, cubes, and clauses (`BitState m`, `Lit m`, `Cube m`,
     `Clause m`, `blockCubeClause`, `pointCube`, `allBitStates`).
2. **Proof-Obligation Blocking, Inductive Generalization & Clause Propagation
   (`PNP.Bradley11FramePropagationCore`):**
   - Proof obligations (`Oblig`, `ValidOblig`), relative predecessor extraction
     (`findRelPredecessor`, `findRelPredecessor_none_relInd`), CTI extraction (`findCTI`),
     frame strengthening (`strengthenUpTo`, `frameTrace_strengthenUpTo_fiveInvariants`), greedy
     literal-dropping inductive generalization (`generalizeBitClause_subclause`,
     `generalizeBitClause_relInd`), frontier extension (`openFrame`), clause propagation
     (`propagateClauses_preserves`), and fixpoint detection (`findFixpointFrame`).
3. **Executable IC3/PDR Soundness, Completeness, Termination & Sharpness
   (`PNP.Bradley11IC3SoundnessTerminationTheorem`):**
   - **Flagship Theorem 1 (`bradley11_ic3_soundness_completeness_termination`):** Guaranteed
     termination of `ic3Run`, soundness of `.safe inv` (`IndInvBool ts inv ∧ Safe ts`), soundness
     of `.counterexample π` (`ValidCounterexample ts π ∧ ¬ Safe ts`), and exact bidirectional
     equivalence `(∃ inv, ic3Decide states hcomp ts = .safe inv) ↔ Safe ts`.
   - **Flagship Theorem 2 (`bradley11_non_inductive_safety_sharpness`):** Concrete 4-state safe
     system `nonIndSafeTS` where `P` is not 1-inductive (unreachable CTI `2 → 3`) and even `¬2`
     is not globally 1-inductive (`3 → 2`), yet `¬2` is relatively inductive to `F_0` and
     `ic3DecideFin` synthesizes `Inv = {0, 1} ⊊ P`.
   - **Flagship Theorem 3 (`bradley11_concrete_ic3_execution_witnesses`):** Four kernel-checked
     (`decide`) runs covering non-1-inductive safety (`nonIndSafeTS`), 3-step counterexample
     extraction (`chainUnsafeTS ↦ [0, 1, 2, 3]`), recursive 2-step predecessor blocking
     (`multiStepBlockSafeTS`), and bitvector inductive generalization (`nonIndSafeBitTS`).
4. **Five Genuine Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Exact compilation `dfaToFinTS` of any finite-alphabet
     `DFA α Q` into a `FinTS Q`, proving `Safe (dfaToFinTS alph M) ↔ M.accepts = ∅` and
     `(ic3Decide states hstates (dfaToFinTS alph M)).isSafe = true ↔ M.accepts = ∅`, paired with
     regular list-language compilation and diagonal DFA decidability (`list_language_regular`,
     `decideWord_iff`, `diagonal_language_regular`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano arithmetic proof
     checking (`primrecRel_proof_peano`, `primrecPred_badCode`) with complete finite-state IC3
     invariant synthesis and non-1-inductive sharpness.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Exact compilation `nondetATMToFinTS` of any
     nondeterministic configuration-graph `ATM C` into a `FinTS C`, proving
     `(∀ t, M.eval t start = false) ↔ Safe (nondetATMToFinTS M start)` and decidability via
     `ic3Decide` on finite configuration spaces, paired with `pspace_subset_npspace`,
     `aptime_compl`, and `sigma_in_dspace`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts local 3-call Bellman self-testing for
     `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with IC3's
     local 1-step relative-inductiveness certification (`checkRelInd_eq_true_iff`,
     `frameTrace_strengthenUpTo_fiveInvariants`, `frameTrace_fixpoint_indInv`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full Bradley (2011) IC3/PDR theory,
     executable soundness/completeness, sharpness, and structural DFA/ATM reductions with active-
     variable SAT equivalence (`satActiveVars_eq_sat`) and (under `[Entailment.Consistent Peano]`)
     the relativization and white-box non-extensionality barriers
     (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Formalizations:** IC3 was introduced by Aaron R. Bradley (VMCAI 2011,
  `doi:10.1007/978-3-642-18275-4_7`) and refined as PDR by Niklas Een, Alan Mishchenko, and
  Robert Brayton (FMCAD 2011) and Bradley (*Understanding IC3*, SAT 2012). Prior formalizations
  of symbolic transition systems, k-induction, and IC3/PDR invariants exist in Coq, Isabelle/HOL,
  and Lean; this development provides a self-contained Lean 4 mechanization with an executable
  kernel-checked IC3/PDR checker integrated into this repository's automata, alternation, and
  logic modules.
- **Scope Notes:**
  - The executable checker `ic3Decide` enumerates finite state lists `states` directly rather
    than invoking an external CDCL SAT solver; its algorithmic structure (frame traces, relative
    inductiveness, recursive proof-obligation blocking, clause propagation, and fixpoint
    detection) faithfully implements Bradley's IC3 over finite state spaces, and
    `generalizeBitClause` formalizes greedy literal-dropping inductive generalization on
    propositional bitvector clauses.
  - All core executable functions and concrete witnesses (`ic3DecideFin`, `ic3DecideBit`,
    `generalizeBitClause`) reduce directly in the Lean 4 kernel via `decide`.
-/

namespace PNP.PropertyDirectedReachBradley11Atlas

open PNP.Bradley11RelativeInductiveCore
open PNP.Bradley11FramePropagationCore
open PNP.Bradley11IC3SoundnessTerminationTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` — Exact DFA Emptiness Reduction to IC3 Safety -/

/-- Compiles a finite-alphabet `DFA α Q` into a symbolic transition system `FinTS Q` whose
initial state is `M.start`, transitions follow any symbol `a ∈ alph`, and safety forbids
entering `M.accept`. -/
def dfaToFinTS {α Q : Type} [DecidableEq Q] (alph : List α) (M : DFA α Q)
    [DecidablePred (· ∈ M.accept)] : FinTS Q where
  init q := decide (q = M.start)
  trans q q' := alph.any (fun a => decide (M.step q a = q'))
  prop q := decide (q ∉ M.accept)

/-- Exact `k`-step reachability in `dfaToFinTS alph M` coincides with reaching state `q` via
some input word of length `k`. -/
theorem dfaToFinTS_reachIn_iff_evalFrom {α Q : Type} [DecidableEq Q] {alph : List α}
    (halph : CompleteEnum alph) (M : DFA α Q) [DecidablePred (· ∈ M.accept)] :
    ∀ (k : ℕ) (q : Q),
      ReachIn (dfaToFinTS alph M) k q ↔
      ∃ w : List α, w.length = k ∧ M.evalFrom M.start w = q
  | 0, q => by
    constructor
    · intro h
      have hq : q = M.start := by simpa [ReachIn, dfaToFinTS] using h
      exact ⟨[], rfl, hq.symm⟩
    · rintro ⟨w, hlen, hev⟩
      have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw
      have hq : q = M.start := hev.symm
      simpa [ReachIn, dfaToFinTS] using hq
  | k + 1, q' => by
    constructor
    · rintro ⟨q, hr, ht⟩
      rcases (dfaToFinTS_reachIn_iff_evalFrom halph M k q).mp hr with ⟨w, hlen, hev⟩
      simp only [dfaToFinTS, List.any_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨a, _, hstep⟩
      refine ⟨w ++ [a], by simp [hlen], ?_⟩
      rw [DFA.evalFrom_of_append, hev, DFA.evalFrom_singleton, hstep]
    · rintro ⟨w, hlen, hev⟩
      have hne : w ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen
      let pref := w.dropLast
      let a := w.getLast hne
      have hw : pref ++ [a] = w := List.dropLast_append_getLast hne
      have hplen : pref.length = k := by
        have := congrArg List.length hw
        simp only [List.length_append, List.length_singleton] at this
        omega
      let q := M.evalFrom M.start pref
      have hqReach : ReachIn (dfaToFinTS alph M) k q :=
        (dfaToFinTS_reachIn_iff_evalFrom halph M k q).mpr ⟨pref, hplen, rfl⟩
      have hstep : M.step q a = q' := by
        rw [← hw, DFA.evalFrom_of_append, DFA.evalFrom_singleton] at hev
        exact hev
      refine ⟨q, hqReach, ?_⟩
      simp only [dfaToFinTS, List.any_eq_true, decide_eq_true_eq]
      exact ⟨a, halph a, hstep⟩

/-- A `DFA` recognizes the empty language iff its compiled transition system `dfaToFinTS` is
`Safe`. -/
theorem dfaToFinTS_safe_iff_accepts_empty {α Q : Type} [DecidableEq Q] {alph : List α}
    (halph : CompleteEnum alph) (M : DFA α Q) [DecidablePred (· ∈ M.accept)] :
    Safe (dfaToFinTS alph M) ↔ M.accepts = ∅ := by
  constructor
  · intro hsafe
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro w hacc
    have hreach : Reachable (dfaToFinTS alph M) (M.evalFrom M.start w) :=
      ⟨w.length, (dfaToFinTS_reachIn_iff_evalFrom halph M w.length _).mpr ⟨w, rfl, rfl⟩⟩
    have hprop := hsafe _ hreach
    simp only [dfaToFinTS, decide_eq_true_eq] at hprop
    exact hprop hacc
  · intro hempty q ⟨k, hr⟩
    rcases (dfaToFinTS_reachIn_iff_evalFrom halph M k q).mp hr with ⟨w, _, hev⟩
    simp only [dfaToFinTS, decide_eq_true_eq]
    intro hacc
    have hw : w ∈ M.accepts := by
      change M.evalFrom M.start w ∈ M.accept
      rwa [hev]
    rw [hempty] at hw
    exact hw

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Executable IC3/PDR decides DFA language emptiness exactly via `dfaToFinTS`, paired with the
repository's finite-list DFA compiler and diagonal regular-language theorems. -/
theorem bradley11_bridge_finite_automata_emptiness :
    (∀ {α Q : Type} [DecidableEq Q] (alph : List α) (states : List Q),
      CompleteEnum alph → ∀ (hstates : CompleteEnum states)
      (M : DFA α Q) [DecidablePred (· ∈ M.accept)],
      (ic3Decide states hstates (dfaToFinTS alph M)).isSafe = true ↔ M.accepts = ∅) ∧
    (∀ {α : Type} [DecidableEq α] (words : List (List α)),
      Language.IsRegular ({ input | input ∈ words } : Language α) ∧
      ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  refine ⟨?_, fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words⟩, PNP.FiniteAutomata.diagonal_language_regular⟩
  intro α Q _ alph states halph hstates M _
  rw [ic3Decide_isSafe_iff hstates, dfaToFinTS_safe_iff_accepts_empty halph M]

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Proof Checking vs. IC3 Invariants -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof verification (`primrecRel_proof_peano`,
`primrecPred_badCode`) with complete executable IC3/PDR inductive-invariant synthesis and
non-1-inductive safety sharpness (`bradley11_non_inductive_safety_sharpness`). -/
theorem bradley11_bridge_peano_proof_vs_ic3_invariants :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {S : Type} [DecidableEq S] (states : List S) (hcomp : CompleteEnum states) (ts : FinTS S),
      (∃ inv : StatePred S, ic3Decide states hcomp ts = .safe inv ∧ IndInvBool ts inv) ↔
      Safe ts) ∧
    (Safe nonIndSafeTS ∧ ¬ IsOneInductive nonIndSafeTS ∧
      RelInd nonIndSafeTS nonIndSafeTS.init (blockPoint (2 : Fin 4))) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          ?_,
          ⟨bradley11_non_inductive_safety_sharpness.1,
           bradley11_non_inductive_safety_sharpness.2.1,
           bradley11_non_inductive_safety_sharpness.2.2.2.1⟩⟩
  intro S _ states hcomp ts
  constructor
  · rintro ⟨inv, hdec, _⟩
    exact (ic3Decide_sound_safe hcomp hdec).2
  · intro hsafe
    rcases (ic3Decide_exists_safe_iff hcomp ts).mpr hsafe with ⟨inv, hdec⟩
    exact ⟨inv, hdec, (ic3Decide_sound_safe hcomp hdec).1⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Nondeterministic ATM Reachability via IC3 -/

/-- Compiles a configuration-graph `ATM C` starting at `start` into a symbolic transition system
`FinTS C` whose transitions follow existential edges `M.mode c = .exist ∧ c' ∈ M.next c` and
whose safety property forbids accepting configurations `M.mode c = .acc`. -/
def nondetATMToFinTS {C : Type} [DecidableEq C] (M : PNP.CKSAlternatingTMCore.ATM C) (start : C) :
    FinTS C where
  init c := decide (c = start)
  trans c c' := decide (M.mode c = .exist) && decide (c' ∈ M.next c)
  prop c := decide (M.mode c ≠ .acc)

/-- Helper: prepending an existential transition `start → d` shifts `ReachIn` by `+1`. -/
private theorem nondetATM_reachIn_step_left {C : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) {start d : C}
    (hex : M.mode start = .exist) (hd : d ∈ M.next start) :
    ∀ (k : ℕ) (c : C),
      ReachIn (nondetATMToFinTS M d) k c →
      ReachIn (nondetATMToFinTS M start) (k + 1) c
  | 0, c, h => by
    have hcd : c = d := by simpa [ReachIn, nondetATMToFinTS] using h
    subst hcd
    refine ⟨start, ?_, ?_⟩
    · simp [ReachIn, nondetATMToFinTS]
    · simp [nondetATMToFinTS, hex, hd]
  | k + 1, c', ⟨c, hr, ht⟩ =>
    ⟨c, nondetATM_reachIn_step_left M hex hd k c hr, ht⟩

/-- Helper: decomposing a `(k + 1)`-step reachability in `nondetATMToFinTS M start` from the
first step out of `start`. -/
private theorem nondetATM_reachIn_succ_left {C : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) (start : C) :
    ∀ (k : ℕ) (c : C),
      ReachIn (nondetATMToFinTS M start) (k + 1) c →
      ∃ d : C, M.mode start = .exist ∧ d ∈ M.next start ∧
        ReachIn (nondetATMToFinTS M d) k c
  | 0, c, ⟨s, h0, ht⟩ => by
    have hs : s = start := by simpa [ReachIn, nondetATMToFinTS] using h0
    subst hs
    simp only [nondetATMToFinTS, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨c, ht.1, ht.2, by simp [ReachIn, nondetATMToFinTS]⟩
  | k + 1, c', ⟨c, hr, ht⟩ => by
    rcases nondetATM_reachIn_succ_left M start k c hr with ⟨d, hex, hd, hrd⟩
    exact ⟨d, hex, hd, ⟨c, hrd, ht⟩⟩

/-- Exact equivalence for any nondeterministic configuration-graph `ATM` (`∀ c, M.mode c ≠ .univ`):
depth-`t` acceptance `M.eval t start = true` holds iff an accepting configuration is reachable in
at most `t` steps in `nondetATMToFinTS M start`. -/
theorem nondetATM_eval_iff_reachInAtMost_acc {C : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) (hnd : ∀ c : C, M.mode c ≠ .univ) :
    ∀ (t : ℕ) (start : C),
      M.eval t start = true ↔
      ∃ c : C, ReachInAtMost (nondetATMToFinTS M start) t c ∧ M.mode c = .acc
  | 0, start => by
    rw [PNP.CKSAlternatingTMCore.ATM.eval_zero_iff]
    constructor
    · intro hacc
      exact ⟨start, ⟨0, Nat.le_refl 0, by simp [ReachIn, nondetATMToFinTS]⟩, hacc⟩
    · rintro ⟨c, ⟨j, hj0, hr⟩, hacc⟩
      have hj : j = 0 := Nat.eq_zero_of_le_zero hj0
      subst hj
      have hc : c = start := by simpa [ReachIn, nondetATMToFinTS] using hr
      subst hc
      exact hacc
  | t + 1, start => by
    cases hm : M.mode start with
    | acc =>
      simp only [PNP.CKSAlternatingTMCore.ATM.eval_succ_acc t hm, true_iff]
      exact ⟨start, ⟨0, Nat.zero_le _, by simp [ReachIn, nondetATMToFinTS]⟩, hm⟩
    | rej =>
      simp only [PNP.CKSAlternatingTMCore.ATM.eval_succ_rej t hm, Bool.false_eq_true, false_iff]
      rintro ⟨c, ⟨j, _, hr⟩, hacc⟩
      cases j with
      | zero =>
        have hc : c = start := by simpa [ReachIn, nondetATMToFinTS] using hr
        subst hc; rw [hm] at hacc; cases hacc
      | succ j =>
        rcases nondetATM_reachIn_succ_left M start j c hr with ⟨_, hex, _, _⟩
        rw [hm] at hex; cases hex
    | univ =>
      exact absurd hm (hnd start)
    | exist =>
      rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist t hm]
      constructor
      · rintro ⟨d, hd, hevd⟩
        rcases (nondetATM_eval_iff_reachInAtMost_acc M hnd t d).mp hevd with
          ⟨c, ⟨j, hjt, hr⟩, hacc⟩
        exact ⟨c, ⟨j + 1, Nat.succ_le_succ hjt, nondetATM_reachIn_step_left M hm hd j c hr⟩, hacc⟩
      · rintro ⟨c, ⟨j, hjt, hr⟩, hacc⟩
        cases j with
        | zero =>
          have hc : c = start := by simpa [ReachIn, nondetATMToFinTS] using hr
          subst hc; rw [hm] at hacc; cases hacc
        | succ j =>
          rcases nondetATM_reachIn_succ_left M start j c hr with ⟨d, _, hd, hrd⟩
          have hevd : M.eval t d = true :=
            (nondetATM_eval_iff_reachInAtMost_acc M hnd t d).mpr
              ⟨c, ⟨j, Nat.le_of_succ_le_succ hjt, hrd⟩, hacc⟩
          exact ⟨d, hd, hevd⟩

/-- Non-acceptance at all depths of a nondeterministic `ATM` is exact safety of
`nondetATMToFinTS M start`. -/
theorem nondetATM_safe_iff_never_accepts {C : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) (hnd : ∀ c : C, M.mode c ≠ .univ) (start : C) :
    Safe (nondetATMToFinTS M start) ↔ ∀ t : ℕ, M.eval t start = false := by
  constructor
  · intro hsafe t
    cases hev : M.eval t start with
    | false => rfl
    | true =>
      rcases (nondetATM_eval_iff_reachInAtMost_acc M hnd t start).mp hev with ⟨c, hr, hacc⟩
      have hp := hsafe c (reachInAtMost_implies_reachable hr)
      simp only [nondetATMToFinTS, decide_eq_true_eq] at hp
      exact absurd hacc hp
  · intro hno c ⟨k, hr⟩
    simp only [nondetATMToFinTS, decide_eq_true_eq]
    intro hacc
    have hev : M.eval k start = true :=
      (nondetATM_eval_iff_reachInAtMost_acc M hnd k start).mpr
        ⟨c, reachIn_implies_reachInAtMost hr, hacc⟩
    rw [hno k] at hev
    cases hev

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Executable IC3/PDR decides finite-state nondeterministic `ATM` non-acceptance exactly via
`nondetATMToFinTS` (without unrolling to graph diameter), paired with CKS `PSPACE`/`NPSPACE`,
`APTIME` complement closure, and bounded-alternation path replay (`sigma_in_dspace`). -/
theorem bradley11_bridge_cks_atm_reachability :
    (∀ {C : Type} [DecidableEq C] (states : List C) (hcomp : CompleteEnum states)
      (M : PNP.CKSAlternatingTMCore.ATM C), (∀ c : C, M.mode c ≠ .univ) → ∀ start : C,
      (ic3Decide states hcomp (nondetATMToFinTS M start)).isSafe = true ↔
        ∀ t : ℕ, M.eval t start = false) ∧
    (∀ {L : List Bool → Bool},
      PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ {L : List Bool → Bool},
      PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) := by
  refine ⟨?_,
          fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
          fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
          fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩
  intro C _ states hcomp M hnd start
  rw [ic3Decide_isSafe_iff hcomp, nondetATM_safe_iff_never_accepts M hnd start]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Local Bellman vs. Local `RelInd` Certification -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `PSPACE`-complete `TQBF` local downward self-testing (`passesQBFLocalTests_iff_correct`,
`decodeQBF_sound`, `qbfWord_primrec`) with IC3's local one-step relative-inductiveness
certification (`checkRelInd_eq_true_iff`, `frameTrace_strengthenUpTo_fiveInvariants`,
`propagateClauses_preserves`, `frameTrace_fixpoint_indInv`). -/
theorem bradley11_bridge_self_reducible_qbf_local_checks :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {S : Type} [DecidableEq S] {states : List S}, CompleteEnum states →
      ∀ (ts : FinTS S) (frames : List (StatePred S)),
      FiveFrameInvariants ts frames →
      (∀ (j : ℕ) (hj : j + 1 < frames.length) (c : StatePred S),
        checkRelInd states ts (frames[j]'(Nat.lt_of_succ_lt hj)) c = true →
        FiveFrameInvariants ts (strengthenUpTo frames (j + 1) c)) ∧
      FiveFrameInvariants ts (propagateClauses states ts frames) ∧
      (∀ (i : ℕ) (hi : i + 1 < frames.length),
        predSub (frames[i + 1]'hi) (frames[i]'(Nat.lt_of_succ_lt hi)) →
        IndInvBool ts (frames[i]'(Nat.lt_of_succ_lt hi)) ∧ Safe ts)) := by
  refine ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
           PNP.SelfReduciblePSPACE.qbfWord_primrec⟩, ?_⟩
  intro S _ states hcomp ts frames h5
  have htr : FrameTrace ts frames := (frameTrace_iff_fiveInvariants ts frames).mpr h5
  refine ⟨?_, (propagateClauses_preserves hcomp htr).2.2.1,
    fun i hi hsub => frameTrace_fixpoint_indInv htr hi hsub⟩
  intro j hj c hchk
  have hrel := (checkRelInd_eq_true_iff hcomp ts _ c).mp hchk
  exact frameTrace_strengthenUpTo_fiveInvariants h5 hj hrel

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional Capstone & Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Bradley (2011) IC3/PDR Flagship Theorems, the structural DFA-emptiness and
nondeterministic-ATM reductions, and the constructive active-variable SAT equivalence
(`satActiveVars_eq_sat`) from `PNP.GrandBarrierSynthesis`. -/
theorem propertyDirectedReach_bradley11_grand_atlas :
    -- 1. Flagship Theorem 1: Executable IC3/PDR termination, soundness & completeness
    (∀ {S : Type} [DecidableEq S] (states : List S) (hcomp : CompleteEnum states) (ts : FinTS S),
      ic3Run states ts ≠ none ∧
      (∀ inv : StatePred S, ic3Decide states hcomp ts = .safe inv →
        IndInvBool ts inv ∧ Safe ts) ∧
      (∀ π : List S, ic3Decide states hcomp ts = .counterexample π →
        ValidCounterexample ts π ∧ ¬ Safe ts) ∧
      ((ic3Decide states hcomp ts).isSafe = true ↔ Safe ts)) ∧
    -- 2. Flagship Theorem 2: Non-1-inductive safety sharpness (`P` safe yet not 1-inductive)
    (Safe nonIndSafeTS ∧ ¬ IsOneInductive nonIndSafeTS ∧
      ¬ IndInvBool nonIndSafeTS (blockPoint (2 : Fin 4)) ∧
      RelInd nonIndSafeTS nonIndSafeTS.init (blockPoint (2 : Fin 4))) ∧
    -- 3. Flagship Theorem 3: Concrete `decide`-checked IC3 execution traces
    ((nonIndSafeInvTable = (true, true, false, false) ∧ Safe nonIndSafeTS) ∧
      (ic3DecideFin chainUnsafeTS = .counterexample [0, 1, 2, 3] ∧
        ValidCounterexample chainUnsafeTS [0, 1, 2, 3] ∧ ¬ Safe chainUnsafeTS) ∧
      (multiStepBlockInvTable = (true, true, false, false, false) ∧ Safe multiStepBlockSafeTS) ∧
      (generalizeBitClause nonIndSafeBitTS nonIndSafeBitTS.init
        (blockCubeClause (pointCube bitCTIState)) = [⟨0, false⟩] ∧
        Safe nonIndSafeBitTS)) ∧
    -- 4. Structural DFA emptiness & nondeterministic ATM non-acceptance reductions
    ((∀ {α Q : Type} [DecidableEq Q] (alph : List α) (states : List Q),
        CompleteEnum alph → ∀ (hstates : CompleteEnum states)
        (M : DFA α Q) [DecidablePred (· ∈ M.accept)],
        (ic3Decide states hstates (dfaToFinTS alph M)).isSafe = true ↔ M.accepts = ∅) ∧
      (∀ {C : Type} [DecidableEq C] (states : List C) (hcomp : CompleteEnum states)
        (M : PNP.CKSAlternatingTMCore.ATM C), (∀ c : C, M.mode c ≠ .univ) → ∀ start : C,
        (ic3Decide states hcomp (nondetATMToFinTS M start)).isSafe = true ↔
          ∀ t : ℕ, M.eval t start = false)) ∧
    -- 5. Constructive SAT-solving equivalence from `GrandBarrierSynthesis`
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) := by
  refine ⟨?_,
          ⟨bradley11_non_inductive_safety_sharpness.1,
           bradley11_non_inductive_safety_sharpness.2.1,
           bradley11_non_inductive_safety_sharpness.2.2.1,
           bradley11_non_inductive_safety_sharpness.2.2.2.1⟩,
          bradley11_concrete_ic3_execution_witnesses,
          ⟨bradley11_bridge_finite_automata_emptiness.1,
           bradley11_bridge_cks_atm_reachability.1⟩,
          PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1⟩
  intro S _ states hcomp ts
  have h := bradley11_ic3_soundness_completeness_termination states hcomp ts
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs executable IC3/PDR soundness and completeness with the repository's relativization and
white-box non-extensionality barriers under `[Entailment.Consistent Peano]`. -/
theorem propertyDirectedReach_bradley11_with_barriers [Entailment.Consistent Peano] :
    (∀ {S : Type} [DecidableEq S] (states : List S) (hcomp : CompleteEnum states) (ts : FinTS S),
      (ic3Decide states hcomp ts).isSafe = true ↔ Safe ts) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : List Bool) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun states hcomp ts => ic3Decide_isSafe_iff hcomp ts,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
         hbar.1.2⟩

end PNP.PropertyDirectedReachBradley11Atlas
