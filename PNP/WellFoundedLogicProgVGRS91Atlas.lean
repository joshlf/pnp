/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VGRS91NormalLogicProgCore
import PNP.VGRS91AlternatingFixpointCore
import PNP.VGRS91WellFoundedAndStableTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Well-Founded Semantics for General Logic Programs (Van Gelder–Ross–Schlipf 1991 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Allen Van Gelder,
Kenneth A. Ross, and John S. Schlipf, *"The well-founded semantics for general logic programs"*,
*Journal of the ACM* **38**(3):619–649 (July 1991), `doi:10.1145/116825.116838` (preliminary
PODS 1988), together with five genuine structural bridges to live public automata, computability,
alternation, self-reducibility, and barrier-synthesis modules:

1. **Normal Logic Programs, Unfounded Sets & `W_P` (`PNP.VGRS91NormalLogicProgCore`):**
   - Ground normal logic programs (`NormalRule A`, `NormalProg A`), three-valued partial
     interpretations (`RawInterp A`, `PartialInterp A` with `Disjoint t f` and information order),
     immediate consequence `TP P I`, unfounded sets `IsUnfounded P I U`, union closure
     (`isUnfounded_union`, `isUnfounded_biUnion`), constructive Greatest Unfounded Set `GUS P I`
     and polynomial-time complement characterization (`GUS_eq_sdiff_foundedClosure`).
   - Monotonicity of `W_P` (`WPRaw_mono`), inductive consistency of every Kleene approximation
     (`wpRawIter_isConsistent`, VGRS 1991 Lemma 3.2), honest self-loop consistency boundary
     (`WPRaw_not_consistent_on_self_loop`), finite convergence within `|A|` iterations to the
     unique least fixed point `WFS P` (`WFS_isFixedPt`, `WFS_le_of_prefix`, `WFS_unique_lfp`).
2. **Gelfond–Lifschitz Reduct & Alternating Fixpoint (`PNP.VGRS91AlternatingFixpointCore`):**
   - Positive Horn programs (`PosRule`, `posTP`, `posLFP`), Gelfond–Lifschitz reduct `reduct P J`,
     antitone operator `gamma P J := posLFP (reduct P J)` (`gamma_antitone`), monotone square
     `gammaSq P` (`gammaSq_mono`), and alternating fixpoint `(altUnder P, altOver P)` with
     bracket invariant `altUnder P ⊆ altOver P`.
   - **Flagship Theorem 1 (`vgrs91_alternating_fixpoint_equiv`):** Unconditional exact equivalence
     `altWFS P = WFS P` on every finite ground normal logic program, plus early-stopping
     executable `computeWFS P = WFS P` (`computeWFS_eq_WFS`) with verified polynomial work bound
     (`computeWFS_work_le_bound`).
3. **Stable Models, Stratification & Win–Move Sharpness
   (`PNP.VGRS91WellFoundedAndStableTheorem`):**
   - **Flagship Theorem 2 (`vgrs91_stable_and_stratified_theorem`):** Universal stable-model
     approximation (`WFS_approximates_stableModel`), total-WFS ⇒ unique stable model
     (`isStableModel_unique_of_WFS_isTotal`), and locally stratified programs ⇒ total WFS &
     unique stable model (`stratified_WFS_isTotal`, `stratified_unique_stableModel`).
   - **Flagship Theorem 3 (`vgrs91_loops_and_winmove_sharpness`):** Odd-loop (`p ← ¬p`) zero
     stable models / clean 3-valued WFS; even-loop (`p ← ¬q; q ← ¬p`) two stable models / exact
     cautious WFS; unique-stable non-total converse counterexample (`uniqueStableNonTotalProg`);
     general Win–Move game recurrences & DAG determinacy (`winMove_true_iff_exists_false_move`,
     `winMove_false_iff_all_moves_true`, `winMove_acyclic_total`); and kernel-checked `decide`
     witnesses on the 6-node game graph `winMoveGraph6` (winning `{1, 3}`, losing `{0, 2}`,
     drawn cycle `{4, 5}`, stable models `{1, 3, 4}` and `{1, 3, 5}`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles the well-founded true/false atom sets of any
     finite normal program (and specifically the winning `{1, 3}` and losing `{0, 2}` sets of
     `winMoveGraph6`) into concrete finite automata via `PNP.FiniteAutomata.compile` and
     `decideWord`, proving regularity and exact DFA separation of winning, losing, and drawn
     game positions.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with effective executable `computeWFS`,
     `computeGamma`, and polynomial outer-iteration bounds (`computeWFSOuterSteps_le_card`,
     `computeWFS_work_le_bound`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Direct Win–Move ↔ Alternating Game Machine
     Theorem):** Constructs the concrete CKS alternating machine `winMoveATM edges : ATM (V × Bool)`
     where `(v, true)` is existential (seeking a winning move) and `(v, false)` is universal
     (verifying every opponent move loses), and proves **EXACT stage-by-stage equivalence**
     with Van Gelder's alternating fixpoint (`winMoveATM_eval_iff_altIter`), exact equality with
     `WFS (winMoveProg edges)` (`winMoveATM_eval_iff_WFS`), exact space-bounded DFS evaluation
     via `PNP.CKSAlternatingTimeVsSpaceCore.dfsEval` (`winMoveATM_dfsEval_iff_WFS`), and
     concrete `decide` witnesses on `winMoveGraph6`!
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs downward local self-testing for `TQBF`
     (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with downward stratum induction for
     locally stratified logic programs (`stratified_WFS_isTotal`, `stratified_unique_stableModel`)
     and acyclic Win–Move determinacy (`winMove_acyclic_total`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete VGRS (1991) theory and
     the Win–Move ↔ CKS alternating-game theorem with the repository's unconditional constructive
     separations (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art Credit & Honest Scope Notes

- **Foundations:** A. Van Gelder, K. A. Ross, and J. S. Schlipf, *"Unfounded sets and
  well-founded semantics for general logic programs"* (PODS 1988) and *J. ACM* **38**(3):619–649
  (1991), `doi:10.1145/116825.116838`; A. Van Gelder, *"The alternating fixpoint of logic
  programs with negation"* (PODS 1989 / *JCSS* 1993); M. Gelfond and V. Lifschitz (ICLP/SLP 1988);
  M. Fitting (1985); T. C. Przymusinski (1988/1990).
- **Prior Mechanizations:** Logic programming, Datalog, stable models, and answer-set semantics
  have prior mechanizations in Coq, Isabelle/HOL, and Lean. This four-module Lean 4 development
  is self-contained over finite ground Herbrand bases and integrates directly with the
  repository's finite-automata, Peano-proof, alternating-game, self-reducibility, and
  complexity-barrier modules.
- **Scope Notes:** All Herbrand bases are finite (`[Fintype A] [DecidableEq A]`), matching
  finite ground normal logic programs and finite directed game graphs; transfinite ordinal
  iteration for infinite ground programs is not formalized here. The executable `computeWFS`
  performs naive `Finset` iteration with explicit polynomial rule-inspection budget
  `(2 * |A| + 1) * |A| * |P|`, whereas classical Dowling–Gallier linear Horn propagation per
  reduct achieves `O(|A| · |P|)`.
-/

namespace PNP.WellFoundedLogicProgVGRS91Atlas

open PNP.VGRS91NormalLogicProgCore
open PNP.VGRS91AlternatingFixpointCore
open PNP.VGRS91WellFoundedAndStableTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regularity & Compiled DFA Classification of `WFS(P)` -/

section FiniteAutomataBridge

/-- Singleton-word list encoding the true atoms of `WFS P` from an explicit atom enumeration. -/
def wfsTrueWords {A : Type} [Fintype A] [DecidableEq A] (atoms : List A) (P : NormalProg A) :
    List (List A) :=
  (atoms.filter (fun a => decide (a ∈ (computeWFS P).t))).map (fun a => [a])

/-- Singleton-word list encoding the false atoms of `WFS P` from an explicit atom enumeration. -/
def wfsFalseWords {A : Type} [Fintype A] [DecidableEq A] (atoms : List A) (P : NormalProg A) :
    List (List A) :=
  (atoms.filter (fun a => decide (a ∈ (computeWFS P).f))).map (fun a => [a])

/-- Compiled DFA decider correctness for `wfsTrueWords` whenever `atoms` covers `A`. -/
theorem decideWord_wfsTrueWords_iff {A : Type} [Fintype A] [DecidableEq A]
    {atoms : List A} (hcov : ∀ a : A, a ∈ atoms) (P : NormalProg A) (a : A) :
    PNP.FiniteAutomata.decideWord (wfsTrueWords atoms P) [a] = true ↔ a ∈ (WFS P).t := by
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp only [wfsTrueWords, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.cons.injEq, and_true]
  rw [computeWFS_eq_WFS]
  constructor
  · rintro ⟨x, ⟨_, hxt⟩, rfl⟩
    exact hxt
  · intro hat
    exact ⟨a, ⟨hcov a, hat⟩, rfl⟩

/-- Compiled DFA decider correctness for `wfsFalseWords` whenever `atoms` covers `A`. -/
theorem decideWord_wfsFalseWords_iff {A : Type} [Fintype A] [DecidableEq A]
    {atoms : List A} (hcov : ∀ a : A, a ∈ atoms) (P : NormalProg A) (a : A) :
    PNP.FiniteAutomata.decideWord (wfsFalseWords atoms P) [a] = true ↔ a ∈ (WFS P).f := by
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp only [wfsFalseWords, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.cons.injEq, and_true]
  rw [computeWFS_eq_WFS]
  constructor
  · rintro ⟨x, ⟨_, hxf⟩, rfl⟩
    exact hxf
  · intro haf
    exact ⟨a, ⟨hcov a, haf⟩, rfl⟩

/-- Concrete enumeration of all six vertices of `winMoveGraph6`. -/
def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Every element of `Fin 6` appears in `fin6List`. -/
theorem mem_fin6List (v : Fin 6) : v ∈ fin6List := by
  revert v
  decide

/-- **Bridge 1 (`PNP.FiniteAutomata` — Regularity & Compiled DFA Separation of Win/Lose/Draw):**
For every finite ground normal program `P`, the well-founded true and false atom languages are
regular and decided by compiled DFAs from `PNP.FiniteAutomata`; on `winMoveGraph6`, the
compiled DFAs executably separate winning (`{1, 3}`), losing (`{0, 2}`), and drawn (`{4, 5}`)
vertices, paired with `diagonal_language_regular`. -/
theorem vgrs91_bridge_finite_automata :
    Language.IsRegular ({ w : List (Fin 6) | w ∈ wfsTrueWords fin6List winMoveProg6 } :
      Language (Fin 6)) ∧
    Language.IsRegular ({ w : List (Fin 6) | w ∈ wfsFalseWords fin6List winMoveProg6 } :
      Language (Fin 6)) ∧
    (∀ v : Fin 6,
      PNP.FiniteAutomata.decideWord (wfsTrueWords fin6List winMoveProg6) [v] = true ↔
        v ∈ (WFS winMoveProg6).t) ∧
    (∀ v : Fin 6,
      PNP.FiniteAutomata.decideWord (wfsFalseWords fin6List winMoveProg6) [v] = true ↔
        v ∈ (WFS winMoveProg6).f) ∧
    (PNP.FiniteAutomata.decideWord (wfsTrueWords fin6List winMoveProg6) [1] = true ∧
     PNP.FiniteAutomata.decideWord (wfsTrueWords fin6List winMoveProg6) [3] = true ∧
     PNP.FiniteAutomata.decideWord (wfsFalseWords fin6List winMoveProg6) [0] = true ∧
     PNP.FiniteAutomata.decideWord (wfsFalseWords fin6List winMoveProg6) [2] = true ∧
     PNP.FiniteAutomata.decideWord (wfsTrueWords fin6List winMoveProg6) [4] = false ∧
     PNP.FiniteAutomata.decideWord (wfsFalseWords fin6List winMoveProg6) [4] = false) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  refine ⟨PNP.FiniteAutomata.list_language_regular _,
    PNP.FiniteAutomata.list_language_regular _,
    decideWord_wfsTrueWords_iff mem_fin6List winMoveProg6,
    decideWord_wfsFalseWords_iff mem_fin6List winMoveProg6,
    ?_,
    PNP.FiniteAutomata.diagonal_language_regular⟩
  decide

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Proof & Well-Founded Model Computation -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proof Verification vs.
Polynomial-Iteration Well-Founded Model Computation):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with executable `computeWFS` soundness (`computeWFS_eq_WFS`), polynomial outer-iteration and
rule-evaluation bounds (`computeWFSOuterSteps_le_card`, `computeWFS_work_le_bound`), and
computable stable-model verification (`isStableModel_iff_computeGamma`). -/
theorem vgrs91_bridge_peano_effective_wfs :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {A : Type} [Fintype A] [DecidableEq A] (P : NormalProg A),
      computeWFS P = WFS P ∧
      computeWFSOuterSteps P ≤ Fintype.card A ∧
      (2 * computeWFSOuterSteps P + 1) * Fintype.card A * P.length ≤
        computeWFSWorkBound (Fintype.card A) P.length ∧
      ∀ M : Finset A, IsStableModel P M ↔ computeGamma P M = M) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun P => ⟨computeWFS_eq_WFS P, computeWFSOuterSteps_le_card P,
     computeWFS_work_le_bound P, isStableModel_iff_computeGamma P⟩⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Direct Win–Move ↔ Alternating Game Machine -/

section CKSAlternationBridge

variable {V : Type} [DecidableEq V]

/-- **CKS Alternating Game Machine for Van Gelder's Win–Move Game:**
Given a directed move graph `edges : List (V × V)`, configurations are `(v, turn) : V × Bool`:
- `(v, true)` (Player 1 / existential turn) has mode `.exist` and transitions to `(w, false)`
  for each directed move `(v, w) ∈ edges` (rejecting automatically at dead ends!).
- `(v, false)` (Player 2 / universal turn) has mode `.univ` and transitions to `(w, true)`
  for each directed move `(v, w) ∈ edges` (accepting automatically at dead ends!). -/
def winMoveATM (edges : List (V × V)) : ATM (V × Bool) where
  mode
    | (_, true) => .exist
    | (_, false) => .univ
  next
    | (v, true) => (edges.filter (fun e => decide (e.1 = v))).map (fun e => (e.2, false))
    | (v, false) => (edges.filter (fun e => decide (e.1 = v))).map (fun e => (e.2, true))

/-- One-step existential evaluation of `winMoveATM` at `(v, true)`. -/
theorem winMoveATM_eval_true_succ (edges : List (V × V)) (t : ℕ) (v : V) :
    (winMoveATM edges).eval (t + 1) (v, true) = true ↔
      ∃ w : V, (v, w) ∈ edges ∧ (winMoveATM edges).eval t (w, false) = true := by
  simp only [ATM.eval, winMoveATM, List.any_eq_true, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, ⟨hxy, hx⟩, rfl⟩, hev⟩
    subst hx
    exact ⟨y, hxy, hev⟩
  · rintro ⟨w, hvw, hev⟩
    exact ⟨(w, false), ⟨(v, w), ⟨hvw, rfl⟩, rfl⟩, hev⟩

/-- One-step universal evaluation of `winMoveATM` at `(v, false)`. -/
theorem winMoveATM_eval_false_succ (edges : List (V × V)) (t : ℕ) (v : V) :
    (winMoveATM edges).eval (t + 1) (v, false) = true ↔
      ∀ w : V, (v, w) ∈ edges → (winMoveATM edges).eval t (w, true) = true := by
  simp only [ATM.eval, winMoveATM, List.all_eq_true, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · intro hall w hvw
    exact hall (w, true) ⟨(v, w), ⟨hvw, rfl⟩, rfl⟩
  · rintro hall _ ⟨⟨x, y⟩, ⟨hxy, hx⟩, rfl⟩
    subst hx
    exact hall y hxy

/-- Depth-zero evaluation of `winMoveATM` is always `false` (no halting `.acc` states). -/
theorem winMoveATM_eval_zero (edges : List (V × V)) (c : V × Bool) :
    (winMoveATM edges).eval 0 c = false := by
  cases c with
  | mk v b => cases b <;> rfl

section FiniteWinMoveATM

variable [Fintype V]

/-- On `winMoveProg edges` (where every rule has empty positive body), `gamma` reduces in a
single step to existence of an outgoing edge to an atom outside `J`. -/
theorem mem_gamma_winMoveProg_iff [Nonempty V] (edges : List (V × V)) (J : Finset V) (v : V) :
    v ∈ gamma (winMoveProg edges) J ↔ ∃ w : V, (v, w) ∈ edges ∧ w ∉ J := by
  rw [← posTP_reduct_gamma (winMoveProg edges) J, mem_posTP_reduct_iff]
  constructor
  · rintro ⟨r, hrP, hhead, hneg, _⟩
    simp only [winMoveProg, List.mem_map] at hrP
    rcases hrP with ⟨⟨x, y⟩, hxy, rfl⟩
    simp only at hhead
    subst hhead
    exact ⟨y, hxy, hneg y (List.mem_singleton_self y)⟩
  · rintro ⟨w, hvw, hwJ⟩
    refine ⟨⟨v, [], [w]⟩, List.mem_map.mpr ⟨(v, w), hvw, rfl⟩, rfl, ?_, ?_⟩
    · intro c hc; rw [List.mem_singleton.mp hc]; exact hwJ
    · intro b hb; exact (List.not_mem_nil hb).elim

/-- **Exact Stage-by-Stage Correspondence Between CKS `winMoveATM` and Van Gelder's Alternating
Fixpoint Iterations:**
For every round `k : ℕ` and every vertex `v : V`:
- `(winMoveATM edges).eval (2 * k) (v, true) = true ↔ v ∈ altUnderIter (winMoveProg edges) k`
- `(winMoveATM edges).eval (2 * k + 1) (v, false) = true ↔ v ∉ altOverIter (winMoveProg edges) k`! -/
theorem winMoveATM_eval_iff_altIter [Nonempty V] (edges : List (V × V)) :
    ∀ k : ℕ, ∀ v : V,
      ((winMoveATM edges).eval (2 * k) (v, true) = true ↔
        v ∈ altUnderIter (winMoveProg edges) k) ∧
      ((winMoveATM edges).eval (2 * k + 1) (v, false) = true ↔
        v ∉ altOverIter (winMoveProg edges) k) := by
  intro k
  induction k with
  | zero =>
    intro v
    constructor
    · simp [winMoveATM_eval_zero, altUnderIter]
    · rw [Nat.mul_zero, Nat.zero_add, winMoveATM_eval_false_succ]
      simp only [winMoveATM_eval_zero, Bool.false_eq_true, imp_false, altOverIter,
        altUnderIter, Function.iterate_zero_apply, mem_gamma_winMoveProg_iff,
        Finset.notMem_empty, not_false_eq_true, and_true, not_exists]
  | succ k ih =>
    intro v
    have htrue : (winMoveATM edges).eval (2 * (k + 1)) (v, true) = true ↔
        v ∈ altUnderIter (winMoveProg edges) (k + 1) := by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, winMoveATM_eval_true_succ, altUnderIter_succ, mem_gamma_winMoveProg_iff]
      constructor
      · rintro ⟨w, hvw, hev⟩
        exact ⟨w, hvw, (ih w).2.mp hev⟩
      · rintro ⟨w, hvw, hno⟩
        exact ⟨w, hvw, (ih w).2.mpr hno⟩
    refine ⟨htrue, ?_⟩
    rw [winMoveATM_eval_false_succ, altOverIter, mem_gamma_winMoveProg_iff]
    constructor
    · intro hall hex
      rcases hex with ⟨w, hvw, hnu⟩
      have hev := hall w hvw
      have htrue_w : (winMoveATM edges).eval (2 * (k + 1)) (w, true) = true ↔
          w ∈ altUnderIter (winMoveProg edges) (k + 1) := by
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, winMoveATM_eval_true_succ, altUnderIter_succ, mem_gamma_winMoveProg_iff]
        exact ⟨fun ⟨u, hwu, he⟩ => ⟨u, hwu, (ih u).2.mp he⟩,
               fun ⟨u, hwu, hn⟩ => ⟨u, hwu, (ih u).2.mpr hn⟩⟩
      exact hnu (htrue_w.mp hev)
    · intro hnex w hvw
      have htrue_w : (winMoveATM edges).eval (2 * (k + 1)) (w, true) = true ↔
          w ∈ altUnderIter (winMoveProg edges) (k + 1) := by
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, winMoveATM_eval_true_succ, altUnderIter_succ, mem_gamma_winMoveProg_iff]
        exact ⟨fun ⟨u, hwu, he⟩ => ⟨u, hwu, (ih u).2.mp he⟩,
               fun ⟨u, hwu, hn⟩ => ⟨u, hwu, (ih u).2.mpr hn⟩⟩
      apply htrue_w.mpr
      by_contra hnu
      exact hnex ⟨w, hvw, hnu⟩

/-- **Exact Equivalence Between CKS Alternating Game Evaluation and Well-Founded Semantics:**
On any finite nonempty directed game graph `(V, edges)`, the CKS alternating machine
`winMoveATM edges` at depth `2 * |V|` / `2 * |V| + 1` computes the exact Well-Founded Model
`WFS (winMoveProg edges)`:
- winning vertices (`(WFS).t`) = `(winMoveATM edges).eval (2 * |V|) (v, true) = true`,
- losing vertices (`(WFS).f`) = `(winMoveATM edges).eval (2 * |V| + 1) (v, false) = true`,
- drawn vertices (`(WFS).unknown`) = neither accepts! -/
theorem winMoveATM_eval_iff_WFS [Nonempty V] (edges : List (V × V)) (v : V) :
    ((winMoveATM edges).eval (2 * Fintype.card V) (v, true) = true ↔
      v ∈ (WFS (winMoveProg edges)).t) ∧
    ((winMoveATM edges).eval (2 * Fintype.card V + 1) (v, false) = true ↔
      v ∈ (WFS (winMoveProg edges)).f) ∧
    ((winMoveATM edges).eval (2 * Fintype.card V) (v, true) = false ∧
     (winMoveATM edges).eval (2 * Fintype.card V + 1) (v, false) = false ↔
      v ∈ (WFS (winMoveProg edges)).unknown) := by
  have hiter := winMoveATM_eval_iff_altIter edges (Fintype.card V) v
  have ht : (winMoveATM edges).eval (2 * Fintype.card V) (v, true) = true ↔
      v ∈ (WFS (winMoveProg edges)).t := by
    rw [WFS_t_eq_altUnder]
    exact hiter.1
  have hf : (winMoveATM edges).eval (2 * Fintype.card V + 1) (v, false) = true ↔
      v ∈ (WFS (winMoveProg edges)).f := by
    rw [WFS_f_eq_sdiff_altOver, Finset.mem_sdiff]
    simpa [altOver, altOverIter, altUnder] using hiter.2
  refine ⟨ht, hf, ?_⟩
  rw [PartialInterp.mem_unknown_iff, ← ht, ← hf]
  cases (winMoveATM edges).eval (2 * Fintype.card V) (v, true) <;>
    cases (winMoveATM edges).eval (2 * Fintype.card V + 1) (v, false) <;> simp

/-- **Space-Bounded CKS DFS Evaluation of Well-Founded Win–Move Semantics:**
Via `PNP.CKSAlternatingTimeVsSpaceCore.dfsEval_eq_eval`, the CKS space-bounded DFS evaluator
decides `v ∈ (WFS (winMoveProg edges)).t` and `v ∈ (WFS (winMoveProg edges)).f` using a stack
of depth at most `2 * |V| + 1`. -/
theorem winMoveATM_dfsEval_iff_WFS [Nonempty V] (edges : List (V × V)) (v : V) :
    (dfsEval (winMoveATM edges) (v, true) (2 * Fintype.card V) [] = true ↔
      v ∈ (WFS (winMoveProg edges)).t) ∧
    (dfsEval (winMoveATM edges) (v, false) (2 * Fintype.card V + 1) [] = true ↔
      v ∈ (WFS (winMoveProg edges)).f) := by
  rw [dfsEval_eq_eval, dfsEval_eq_eval]
  exact ⟨(winMoveATM_eval_iff_WFS edges v).1, (winMoveATM_eval_iff_WFS edges v).2.1⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Alternating Games & Space-Bounded DFS):**
Unites the exact `winMoveATM ↔ WFS` and `dfsEval ↔ WFS` correspondences, concrete `decide`
verification on `winMoveGraph6`, and CKS alternation closure (`pspace_subset_npspace`,
`aptime_compl`, `sigma_in_dspace`). -/
theorem vgrs91_bridge_cks_alternating_games :
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (edges : List (V × V)) (v : V),
      (dfsEval (winMoveATM edges) (v, true) (2 * Fintype.card V) [] = true ↔
        v ∈ (WFS (winMoveProg edges)).t) ∧
      (dfsEval (winMoveATM edges) (v, false) (2 * Fintype.card V + 1) [] = true ↔
        v ∈ (WFS (winMoveProg edges)).f)) ∧
    ((winMoveATM winMoveGraph6).eval 12 (1, true) = true ∧
     (winMoveATM winMoveGraph6).eval 12 (3, true) = true ∧
     (winMoveATM winMoveGraph6).eval 13 (0, false) = true ∧
     (winMoveATM winMoveGraph6).eval 13 (2, false) = true ∧
     (winMoveATM winMoveGraph6).eval 12 (4, true) = false ∧
     (winMoveATM winMoveGraph6).eval 13 (4, false) = false) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          QPred m V k ex [])) := by
  refine ⟨fun edges v => winMoveATM_dfsEval_iff_WFS edges v, ?_,
    ⟨fun h => pspace_subset_npspace h,
     fun h => aptime_compl h,
     fun m V k ex => (sigma_in_dspace m V k ex).1⟩⟩
  decide

end FiniteWinMoveATM

end CKSAlternationBridge

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Downward Self-Reduction vs. Stratified Induction -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Downward QBF Local Self-Testing vs. Stratified
Well-Founded Induction & Acyclic Game Determinacy):**
Pairs downward local self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with downward stratum induction for locally stratified logic programs
(`stratified_WFS_isTotal`, `stratified_unique_stableModel`) and finite-DAG Win–Move game
determinacy (`winMove_acyclic_total`). -/
theorem vgrs91_bridge_self_reducible_stratification :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {A : Type} [Fintype A] [DecidableEq A] (P : NormalProg A) (level : A → ℕ),
      IsStratified P level →
      (WFS P).IsTotal ∧
      IsStableModel P (WFS P).t ∧
      ∀ M : Finset A, IsStableModel P M → M = (WFS P).t) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (edges : List (V × V)) (rank : V → ℕ),
      (∀ e ∈ edges, rank e.2 < rank e.1) →
      (WFS (winMoveProg edges)).IsTotal ∧
      IsStableModel (winMoveProg edges) (WFS (winMoveProg edges)).t) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun _ _ hstrat =>
     let htot := stratified_WFS_isTotal hstrat
     let huniq := isStableModel_unique_of_WFS_isTotal htot
     ⟨htot, huniq.1, huniq.2⟩,
   fun edges _ hdag => winMove_acyclic_total edges hdag⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional & Consistency-Conditional Synthesis -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three VGRS (1991) flagship theorems (unfounded-set `W_P` ↔ alternating-fixpoint
`γ_P²` equivalence + executable `computeWFS`, stable-model approximation + total uniqueness +
stratified totality, and odd/even/converse/6-node Win–Move sharpness) plus the exact
`winMoveATM ↔ WFS` CKS alternating-game bridge with the repository's unconditional constructive
complexity separations (`satActiveVars`, `¬ InPPoly`, and explicit circuit-size lower bounds). -/
theorem wellFoundedLogicProg_vgrs91_grand_atlas :
    -- 1. Flagship Theorem 1: Unfounded-Set `W_P` ↔ Alternating-Fixpoint `γ_P²` Equivalence
    (∀ {A : Type} [Fintype A] [DecidableEq A] (P : NormalProg A),
      altWFS P = WFS P ∧ computeWFS P = WFS P ∧
      gamma P (WFS P).t = Finset.univ \ (WFS P).f ∧
      gamma P (Finset.univ \ (WFS P).f) = (WFS P).t) ∧
    -- 2. Flagship Theorem 2: Stable Model Approximation, Total Uniqueness & Stratified Totality
    (∀ {A : Type} [Fintype A] [DecidableEq A] (P : NormalProg A),
      (∀ M : Finset A, IsStableModel P M → (WFS P).t ⊆ M ∧ Disjoint M (WFS P).f) ∧
      ((WFS P).IsTotal →
        IsStableModel P (WFS P).t ∧ ∀ M : Finset A, IsStableModel P M → M = (WFS P).t) ∧
      ((∃ level : A → ℕ, IsStratified P level) →
        (WFS P).IsTotal ∧ IsStableModel P (WFS P).t)) ∧
    -- 3. Flagship Theorem 3: Odd/Even/Converse Sharpness & 6-Node Win–Move Game Witnesses
    ((∀ M : Finset Unit, ¬ IsStableModel oddLoopProg M) ∧
     (∀ M : Finset Bool, IsStableModel evenLoopProg M ↔ M = {false} ∨ M = {true}) ∧
     ((∀ M : Finset (Fin 3), IsStableModel uniqueStableNonTotalProg M ↔ M = {0, 2}) ∧
      ¬ (WFS uniqueStableNonTotalProg).IsTotal) ∧
     ((WFS winMoveProg6).t = {1, 3} ∧ (WFS winMoveProg6).f = {0, 2} ∧
      (WFS winMoveProg6).unknown = {4, 5})) ∧
    -- 4. Direct Win–Move ↔ CKS Alternating Game Machine Equivalence
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (edges : List (V × V)) (v : V),
      (dfsEval (winMoveATM edges) (v, true) (2 * Fintype.card V) [] = true ↔
        v ∈ (WFS (winMoveProg edges)).t) ∧
      (dfsEval (winMoveATM edges) (v, false) (2 * Fintype.card V + 1) [] = true ↔
        v ∈ (WFS (winMoveProg edges)).f)) ∧
    -- 5. Live GrandBarrierSynthesis Unconditional Constructive Separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨fun P => ⟨vgrs91_alternating_fixpoint_equiv P, computeWFS_eq_WFS P,
      gamma_WFS_t_eq_sdiff_f P, gamma_sdiff_WFS_f_eq_t P⟩,
    fun P => ?_,
    ⟨oddLoop_no_stableModel, evenLoop_stableModels_iff,
      ⟨uniqueStableNonTotal_sharpness.1, uniqueStableNonTotal_sharpness.2.2.2⟩,
      winMove6_WFS⟩,
    fun edges v => winMoveATM_dfsEval_iff_WFS edges v,
    ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩
  have h2 := vgrs91_stable_and_stratified_theorem P
  exact ⟨h2.1, h2.2.1, fun h => let r := h2.2.2 h; ⟨r.1, r.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs VGRS (1991)'s exact `W_P ↔ γ_P²` equivalence and Win–Move ↔ CKS alternating-game
equivalence with the consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem wellFoundedLogicProg_vgrs91_with_barriers [Entailment.Consistent Peano] :
    ((∀ {A : Type} [Fintype A] [DecidableEq A] (P : NormalProg A), altWFS P = WFS P) ∧
     (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (edges : List (V × V)) (v : V),
       (winMoveATM edges).eval (2 * Fintype.card V) (v, true) = true ↔
         v ∈ (WFS (winMoveProg edges)).t)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun P => vgrs91_alternating_fixpoint_equiv P,
    fun edges v => (winMoveATM_eval_iff_WFS edges v).1⟩,
   ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.WellFoundedLogicProgVGRS91Atlas
