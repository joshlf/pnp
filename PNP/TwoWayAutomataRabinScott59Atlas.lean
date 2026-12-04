/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Sum
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.RS59DecisionAndSeparationTheorem
import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: Rabin–Scott (1959) & Shepherdson (1959) Finite Automata and Decision Problems

This atlas unites the complete formalization of M. O. Rabin and D. Scott,
*"Finite Automata and Their Decision Problems"* (*IBM J. Res. Dev.* 3(2):114–125, April 1959,
`doi:10.1147/rd.32.0114`), and J. C. Shepherdson, *"The Reduction of Two-Way Automata to
One-Way Automata"* (*IBM J. Res. Dev.* 3(2):198–200, April 1959, `doi:10.1147/rd.32.0198`),
across three core modules and five live cross-module bridges in `PNP`:

## Core Pillars (`RS59FiniteAutomataCore`, `RS59TwoWayCrossingTableCore`,
`RS59DecisionAndSeparationTheorem`)

1. **Concrete Automata & Closure (`PNP.RS59FiniteAutomataCore`):**
   - One-way deterministic (`RS59DFA`) and nondeterministic (`RS59NFA`) finite automata,
     exact `2^{|Q|}` subset-construction powerset determinization (`subsetDFA`), full Boolean
     closure (`complementDFA`, `productDFA`, `interDFA`, `unionDFA`, `symmDiffDFA`, `diffDFA`),
     and reversal (`reverseNFA`, `reverseDFA`).
   - Two-way deterministic finite automata (`TwoWayDFA`) on `⊢ w ⊣` with left/right head moves,
     accept/reject/loop trichotomy, and exact `(|w| + 2) · |Q|` bounded-configuration cycle
     detection proving decidability of halting, acceptance, and looping.
   - Two-head deterministic finite automata (`TwoHeadDFA`) with `(|w| + 1)² · |Q|` cycle
     detection and direct embedding of `RS59DFA`.
2. **Shepherdson–Rabin–Scott Crossing Tables (`PNP.RS59TwoWayCrossingTableCore`):**
   - Finite right-boundary crossing tables `CrossingTable Q := Option Q → Option Q` of exact
     cardinality `(|Q| + 1)^{|Q| + 1}`, computable bounded bounce operator `advanceTable`,
     inductive compositionality `crossingTable_append_char`, and the exact two-way-to-one-way
     equivalence `shepherdson_2dfa_to_1dfa`.
3. **Decision Procedures, Exponential Blowup & Two-Head Separation
   (`PNP.RS59DecisionAndSeparationTheorem`):**
   - `2DFA = 1DFA = NFA` (`rs59_two_way_eq_one_way`),
   - Exact `2^n` NFA-vs-DFA state-complexity separation for `L_n`
     (`rs59_nfa_to_dfa_exp_separation`),
   - Verified computable decision procedures for emptiness (`|w| < |Q|`), finiteness
     (`|Q| ≤ |w| < 2·|Q|`), containment, and equivalence (`|Q₁| · |Q₂|`) on both `RS59DFA` and
     `TwoWayDFA` (`rs59_automata_decision_procedures`),
   - Strict separation `1-Head 2DFA ⊊ 2-Head DFA` via `{ a^n b^n }`
     (`rs59_two_head_separation`), plus kernel-checked concrete traces.

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Direct interoperability between `RS59DFA` and `Mathlib`'s `DFA` /
   `Language.IsRegular`, certifying that every finite-word-list automaton from
   `PNP.FiniteAutomata.compile` passes `decideDFAFinite`, satisfies `decideDFAEmpty ↔ words = []`,
   and lifts `FiniteDiagonal` regularity to `TwoWayDFA`.
2. **`PNP.SelfReduciblePSPACE`:** Contrasts short-witness finite-automaton decision problems
   (witness lengths `< |Q|` and `< 2·|Q|`, exact product emptiness) with self-reducible `TQBF`
   (`qbfWord`, `passesQBFLocalTests_iff_correct`, `inP_qbfWord_iff_qbfExists`, and the
   `universal_one_sided_spoofing_barrier`).
3. **`PNP.CKSAPTimeEqPSPACETheorem`:** Explicit compiler `dfaToTapeATM` placing every `RS59DFA`
   and (via Shepherdson) every `TwoWayDFA` directly inside `DTIME (n + 1)`, `DSPACE 1` (`O(1)`
   work space), `ALOGSPACE`, `PSPACE`, and `APTIME`, contrasted with `APTIME = PSPACE` and
   `TQBF ∈ ATIME(n)`.
4. **`PNP.SATTimeSpaceTradeoff`:** Contrasts read-only finite-state `TwoWayDFA` sweeps (collapsing
   to single-pass `O(1)`-space `RS59DFA`) with space-bounded Turing waypoint compression and
   indirect-diagonalization time–space ceilings (`indirect_diag_ceiling_barrier`, `barrierModel`).
5. **`PNP.GrandBarrierSynthesis`:** Integrates the unconditional finite-automaton separations
   (`2^n` NFA-to-DFA blowup, `1-Head 2DFA ⊊ 2-Head DFA`) with the four formal complexity barriers
   and unconditional constructive lower-bound panorama.

## Prior Art & Honest Scope Notes

This formalization builds alongside substantial existing Lean 4 automata libraries and should be
read in that context:
- `Mathlib.Computability.DFA`, `Mathlib.Computability.NFA`, and `Mathlib.Computability.MyhillNerode`
  already formalize one-way DFAs, NFAs, subset determinization, and Myhill–Nerode equivalence.
- `PNP.FiniteAutomata` already provides a concrete executable finite-word-list-to-DFA compiler
  and regularity of `FiniteDiagonal.language`.
- External Lean 4 libraries include `cslib-frontier`'s `DPDA` and `MPDA` pushdown automata
  modules and `PierreSenellart/descriptive-complexity`'s `HeadAutomata.lean` for multi-head
  logspace automata.
- Beyond Lean 4, prior mechanizations in other proof assistants include Coq's `reglang`
  library (covering regular languages and two-way finite automata) and Isabelle/HOL's Archive
  of Formal Proofs (`AFP`) automata formalizations.

**Scope boundary:** Undecidability of two-tape finite-automaton emptiness (Rabin–Scott 1959,
Theorem 19, via Post Correspondence / Turing-machine halting) is a distinct companion result
beyond the `1-Head 2DFA ⊊ 2-Head DFA` language separation formalized here.
-/

namespace PNP.TwoWayAutomataRabinScott59Atlas

open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.RS59DecisionAndSeparationTheorem
open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.RS59DFA
open PNP.RS59FiniteAutomataCore.RS59NFA
open PNP.RS59FiniteAutomataCore.TwoHeadDFA
open PNP.RS59FiniteAutomataCore.TwoWayDFA
open PNP.RS59TwoWayCrossingTableCore
open PNP.SATTimeSpaceTradeoff
open PNP.SelfReduciblePSPACE

/-! ## Bridge 1: `PNP.FiniteAutomata` & `Mathlib.Computability.DFA` -/

/-- Converts an `RS59DFA Q α` into a `Mathlib.Computability.DFA α Q`. -/
def rs59DFAToMathlibDFA {Q α : Type} (A : RS59DFA Q α) : DFA α Q where
  step := A.step
  start := A.start
  accept := { q | A.accept q = true }

/-- Multi-step evaluation of `rs59DFAToMathlibDFA A` coincides verbatim with `A.evalFrom`. -/
theorem rs59DFAToMathlibDFA_evalFrom {Q α : Type} (A : RS59DFA Q α) (q : Q) (w : List α) :
    (rs59DFAToMathlibDFA A).evalFrom q w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      rw [DFA.evalFrom_cons, RS59DFA.evalFrom_cons]
      exact ih (A.step q a)

/-- `rs59DFAToMathlibDFA A` accepts `w` iff `A.accepts w`. -/
theorem rs59DFAToMathlibDFA_accepts {Q α : Type} (A : RS59DFA Q α) (w : List α) :
    w ∈ (rs59DFAToMathlibDFA A).accepts ↔ A.accepts w := by
  change (rs59DFAToMathlibDFA A).evalFrom A.start w ∈ { q | A.accept q = true } ↔ _
  rw [rs59DFAToMathlibDFA_evalFrom]
  rfl

/-- Every `RS59DFA`-recognized language is regular in `Mathlib.Computability.Language`. -/
theorem rs59DFA_isRegular {Q α : Type} [Fintype Q] (A : RS59DFA Q α) :
    Language.IsRegular ({ w : List α | A.accepts w } : Language α) := by
  refine ⟨Q, inferInstance, rs59DFAToMathlibDFA A, ?_⟩
  ext w
  exact rs59DFAToMathlibDFA_accepts A w

/-- Every `TwoWayDFA`-recognized language is regular in `Mathlib.Computability.Language`. -/
theorem twoWayDFA_isRegular {Q α : Type} [Fintype Q] [DecidableEq Q] (M : TwoWayDFA Q α) :
    Language.IsRegular ({ w : List α | M.accepts w } : Language α) := by
  have heq : ({ w : List α | M.accepts w } : Language α) =
      { w : List α | (shepherdsonDFA M).accepts w } := by
    ext w; exact (shepherdson_2dfa_to_1dfa M w).symm
  rw [heq]
  exact rs59DFA_isRegular (shepherdsonDFA M)

/-- Wraps `PNP.FiniteAutomata.compile words` together with its executable acceptance test
`acceptState words` as an `RS59DFA`. -/
def compiledListToRS59DFA {α : Type} [DecidableEq α] (words : List (List α)) :
    RS59DFA (ListState words) α where
  start := (compile words).start
  step := (compile words).step
  accept := acceptState words

private theorem compiledListToRS59DFA_evalFrom {α : Type} [DecidableEq α]
    (words : List (List α)) (s : ListState words) (w : List α) :
    (compiledListToRS59DFA words).evalFrom s w = (compile words).evalFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      rw [RS59DFA.evalFrom_cons, DFA.evalFrom_cons]
      exact ih ((compile words).step s a)

/-- `compiledListToRS59DFA words` accepts `w` iff `w ∈ words`. -/
theorem compiledListToRS59DFA_accepts {α : Type} [DecidableEq α]
    (words : List (List α)) (w : List α) :
    (compiledListToRS59DFA words).accepts w ↔ w ∈ words := by
  unfold RS59DFA.accepts RS59DFA.eval
  rw [compiledListToRS59DFA_evalFrom]
  change acceptState words ((compile words).eval w) = true ↔ w ∈ words
  exact (acceptState_iff words ((compile words).eval w)).trans (compile_accepts words w)

/-- Decidable equality on `PNP.FiniteAutomata.ListState words`. -/
instance listStateDecidableEq {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words => by
      letI : DecidableEq (ListState words) := listStateDecidableEq words
      exact inferInstanceAs (DecidableEq (WordState word × ListState words))

/-- **Live Bridge 1 (`bridge_finiteAutomata_compile`):**
Every finite word list compiled by `PNP.FiniteAutomata.compile` yields an `RS59DFA` that:
1. Recognizes exact membership `w ∈ words` (agreeing with `decideWord`),
2. Is certified finite by Rabin–Scott's computable `decideDFAFinite`,
3. Is certified empty by `decideDFAEmpty` iff `words = []`, and
4. Lifts `PNP.FiniteAutomata.diagonal_language_regular` to a `TwoWayDFA`. -/
theorem bridge_finiteAutomata_compile {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    (∀ w, (compiledListToRS59DFA words).accepts w ↔ w ∈ words) ∧
    decideDFAFinite (compiledListToRS59DFA words) = true ∧
    (decideDFAEmpty (compiledListToRS59DFA words) = true ↔ words = []) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      RecognizedBy2DFA (fun x : List Bool => PNP.FiniteDiagonal.language run p x = true)) := by
  refine ⟨compiledListToRS59DFA_accepts words, ?_, ?_, ?_⟩
  · rw [decideDFAFinite_iff]
    have hset : { w : List α | (compiledListToRS59DFA words).accepts w } =
        { w : List α | w ∈ words } := by
      ext w; exact compiledListToRS59DFA_accepts words w
    rw [hset]
    exact words.finite_toSet
  · rw [decideDFAEmpty_iff]
    constructor
    · intro hempty
      cases words with
      | nil => rfl
      | cons w rest =>
          exfalso
          exact hempty w ((compiledListToRS59DFA_accepts (w :: rest) w).mpr (List.mem_cons_self ..))
    · rintro rfl w hw
      have := (compiledListToRS59DFA_accepts [] w).mp hw
      cases this
  · intro run p
    let ws := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
    refine ⟨ListState ws, inferInstance, inferInstance,
      dfaToTwoWayDFA (compiledListToRS59DFA ws), fun x => ?_⟩
    rw [dfaToTwoWayDFA_accepts, compiledListToRS59DFA_accepts]
    exact (PNP.FiniteDiagonal.language_support run p x).symm

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` (`O(1)`-Space `2DFA = REG` vs `APTIME = PSPACE`) -/

/-- Compiles any binary `RS59DFA Q Bool` into a deterministic `TapeATM (Q ⊕ Bool) Unit` that
scans the read-only input left-to-right in `|x| + 1` steps using strictly `1` work cell. -/
def dfaToTapeATM {Q : Type} (A : RS59DFA Q Bool) : TapeATM (Q ⊕ Bool) Unit where
  mode
    | .inl _ => .exist
    | .inr true => .acc
    | .inr false => .rej
  start := .inl A.start
  blank := ()
  delta
    | .inl q, some b, () => [(.inl (A.step q b), (), .right, .stay)]
    | .inl q, none, () => [(.inr (A.accept q), (), .stay, .stay)]
    | .inr _, _, _ => []

/-- `dfaToTapeATM A` is deterministic. -/
theorem dfaToTapeATM_isDet {Q : Type} (A : RS59DFA Q Bool) :
    (dfaToTapeATM A).IsDet := by
  refine ⟨fun q => ?_, fun q a b => ?_⟩
  · cases q with
    | inl _ => simp [dfaToTapeATM]
    | inr b => cases b <;> simp [dfaToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [dfaToTapeATM]
    | inr _ => simp [dfaToTapeATM]

private theorem dfaToTapeATM_space_reach {Q : Type} (A : RS59DFA Q Bool) (x : List Bool) :
    ∀ {n : ℕ} {c d : TCfg (Q ⊕ Bool) Unit},
      c.whead = 0 → c.tape.length ≤ 1 →
      ((dfaToTapeATM A).toATM x).Reach n c d →
      d.whead = 0 ∧ d.tape.length ≤ 1 := by
  intro n c d hw ht hreach
  induction hreach with
  | refl _ => exact ⟨hw, ht⟩
  | @step c e _ _ _ hd _ ih =>
      simp only [TapeATM.toATM, List.mem_map] at hd
      obtain ⟨tr, htr, rfl⟩ := hd
      have htr' : tr.2.2.2 = .stay := by
        cases hq : c.state with
        | inl q =>
            cases ha : x[c.ihead]? <;> simp [dfaToTapeATM, hq, ha] at htr
            · rcases htr with rfl; rfl
            · rcases htr with rfl; rfl
        | inr b => simp [dfaToTapeATM, hq] at htr
      have hw' : ((dfaToTapeATM A).applyTr x.length c tr).whead = 0 := by
        simp [TapeATM.applyTr, htr', CKSAlternatingTMCore.Dir.move, hw]
      have ht' : ((dfaToTapeATM A).applyTr x.length c tr).tape.length ≤ 1 := by
        simp only [TapeATM.applyTr, writeAt_length, hw]
        omega
      exact ih hw' ht'

/-- `dfaToTapeATM A` uses strictly `1` cell of work space (`O(1)` space) on every input. -/
theorem dfaToTapeATM_spaceBound {Q : Type} (A : RS59DFA Q Bool) (x : List Bool) :
    ((dfaToTapeATM A).toATM x).SpaceBound TCfg.size 1 (dfaToTapeATM A).init := by
  intro n d hreach
  have h0 : (dfaToTapeATM A).init.whead = 0 := rfl
  have h1 : (dfaToTapeATM A).init.tape.length ≤ 1 := by simp [TapeATM.init]
  obtain ⟨hw, ht⟩ := dfaToTapeATM_space_reach A x h0 h1 hreach
  simp only [TCfg.size, hw]
  omega

private theorem dfaToTapeATM_eval_suffix {Q : Type} (A : RS59DFA Q Bool) :
    ∀ (v u : List Bool) (q : Q) (tape : List Unit),
      let c : TCfg (Q ⊕ Bool) Unit := ⟨.inl q, u.length, 0, tape⟩
      ((dfaToTapeATM A).toATM (u ++ v)).HaltsIn (v.length + 1) c ∧
      ((dfaToTapeATM A).toATM (u ++ v)).eval (v.length + 1) c = A.accept (A.evalFrom q v)
  | [], u, q, tape => by
      dsimp only
      have hnext : ((dfaToTapeATM A).toATM (u ++ [])).next ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inr (A.accept q), min (u ++ []).length u.length, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, dfaToTapeATM, TapeATM.applyTr,
          CKSAlternatingTMCore.Dir.move]
      have hmode : ((dfaToTapeATM A).toATM (u ++ [])).mode ⟨.inl q, u.length, 0, tape⟩ = .exist :=
        rfl
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        cases A.accept q
        · exact Or.inr (by simp [TapeATM.toATM, dfaToTapeATM])
        · exact Or.inl (by simp [TapeATM.toATM, dfaToTapeATM])
      · simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          List.length_nil, RS59DFA.evalFrom_nil]
        cases A.accept q <;> simp [TapeATM.toATM, dfaToTapeATM]
  | b :: v, u, q, tape => by
      dsimp only
      have hnext : ((dfaToTapeATM A).toATM (u ++ b :: v)).next ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inl (A.step q b), u.length + 1, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, dfaToTapeATM, TapeATM.applyTr,
          CKSAlternatingTMCore.Dir.move]
      have hmode : ((dfaToTapeATM A).toATM (u ++ b :: v)).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      have hrew : u ++ b :: v = (u ++ [b]) ++ v := by simp [List.append_assoc]
      have hlen : (u ++ [b]).length = u.length + 1 := by simp
      have ih := dfaToTapeATM_eval_suffix A v (u ++ [b]) (A.step q b) (writeAt () tape 0 ())
      dsimp only at ih
      rw [← hrew, hlen] at ih
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        exact ih.1
      · change ((dfaToTapeATM A).toATM (u ++ b :: v)).eval ((v.length + 1) + 1)
            ⟨.inl q, u.length, 0, tape⟩ = _
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          RS59DFA.evalFrom_cons]
        exact ih.2

/-- `dfaToTapeATM A` decides `A.acceptsBool` in linear time `|x| + 1`. -/
theorem dfaToTapeATM_decidesInTime {Q : Type} (A : RS59DFA Q Bool) :
    (dfaToTapeATM A).DecidesInTime (fun n => n + 1) A.acceptsBool := by
  intro x
  simpa [TapeATM.init, RS59DFA.acceptsBool, RS59DFA.eval, dfaToTapeATM] using
    dfaToTapeATM_eval_suffix A x [] A.start []

/-- `dfaToTapeATM A` decides `A.acceptsBool` in constant work space `1`. -/
theorem dfaToTapeATM_decidesInSpace {Q : Type} (A : RS59DFA Q Bool) :
    (dfaToTapeATM A).DecidesInSpace (fun _ => 1) A.acceptsBool := by
  intro x
  have hT := dfaToTapeATM_decidesInTime A x
  exact ⟨⟨x.length + 1, hT.1⟩, dfaToTapeATM_spaceBound A x,
    (dfaToTapeATM_decidesInTime A).accepts_iff x⟩

/-- **Live Bridge 2 (`bridge_cks_2dfa_in_const_space_vs_pspace`):**
Every `TwoWayDFA Q Bool` compiles (via Shepherdson's crossing-table DFA and `dfaToTapeATM`) into
`DTIME (n + 1)`, `DSPACE 1` (`O(1)` work space), `ALOGSPACE`, `PSPACE`, and `APTIME`, placed
directly alongside CKS's `APTIME = PSPACE` and `TQBF ∈ ATIME(n)`. -/
theorem bridge_cks_2dfa_in_const_space_vs_pspace {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : TwoWayDFA Q Bool) :
    let L : List Bool → Bool := fun x => decide (M.accepts x)
    DTIME (fun n => n + 1) L ∧
    DSPACE (fun _ => 1) L ∧
    ALOGSPACE L ∧
    PSPACE L ∧
    APTIME L ∧
    type_of% @aptime_pspace_simulations ∧
    type_of% @qbfATM_eval := by
  intro L
  have hLeq : L = (shepherdsonDFA M).acceptsBool := by
    funext x
    simp only [L, RS59DFA.acceptsBool]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (shepherdson_2dfa_to_1dfa M x).symm)
  rw [hLeq]
  set A := shepherdsonDFA M
  have hDTIME : DTIME (fun n => n + 1) A.acceptsBool :=
    ⟨CrossingTable Q ⊕ Bool, Unit, inferInstance, inferInstance,
      dfaToTapeATM A, dfaToTapeATM_isDet A, dfaToTapeATM_decidesInTime A⟩
  have hDSPACE : DSPACE (fun _ => 1) A.acceptsBool :=
    ⟨CrossingTable Q ⊕ Bool, Unit, inferInstance, inferInstance,
      dfaToTapeATM A, dfaToTapeATM_isDet A, dfaToTapeATM_decidesInSpace A⟩
  have hALOG : ALOGSPACE A.acceptsBool := by
    refine ⟨1, CrossingTable Q ⊕ Bool, Unit, inferInstance, inferInstance, dfaToTapeATM A,
      fun x => ?_⟩
    obtain ⟨hH, hS, hA⟩ := dfaToTapeATM_decidesInSpace A x
    refine ⟨hH, spaceBound_mono (by dsimp only; omega) hS, hA⟩
  have hPSPACE : PSPACE A.acceptsBool :=
    ⟨fun _ => 1, ⟨1, fun _ => by dsimp only; omega⟩, hDSPACE⟩
  have hAPTIME : APTIME A.acceptsBool :=
    ⟨fun n => n + 1, ⟨1, fun n => by simp⟩, dtime_subset_atime hDTIME⟩
  exact ⟨hDTIME, hDSPACE, hALOG, hPSPACE, hAPTIME, @aptime_pspace_simulations, @qbfATM_eval⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` (Short-Witness Decidability vs. `TQBF`) -/

/-- **Live Bridge 3 (`bridge_selfReduciblePSPACE`):**
Contrasts the short-witness decidability of all four Rabin–Scott problems on finite automata
(emptiness `< |Q|`, finiteness `< 2·|Q|`, product containment/equivalence `|Q₁| · |Q₂|`, and
`2DFA ∈ DSPACE(1) ⊆ PSPACE`) with self-reducible `PSPACE` (`PNP.SelfReduciblePSPACE.qbfWord`),
where Bellman local tests characterize exact evaluation, `InP qbfWord ↔ qbfExists`, and universal
quantifier prefixes trigger the one-sided coalition-spoofing barrier. -/
theorem bridge_selfReduciblePSPACE :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : TwoWayDFA Q Bool),
      PSPACE (fun x => decide (M.accepts x)) ∧
      (decide2DFAEmpty M = true ↔ ∀ w, ¬ M.accepts w) ∧
      (decide2DFAFinite M = true ↔ Set.Finite { w | M.accepts w })) ∧
    type_of% @passesQBFLocalTests_iff_correct ∧
    type_of% @inP_qbfWord_iff_qbfExists ∧
    type_of% @universal_one_sided_spoofing_barrier := by
  refine ⟨fun M => ?_, @passesQBFLocalTests_iff_correct, @inP_qbfWord_iff_qbfExists,
    @universal_one_sided_spoofing_barrier⟩
  have hcks := bridge_cks_2dfa_in_const_space_vs_pspace M
  exact ⟨hcks.2.2.2.1, decide2DFAEmpty_iff M, decide2DFAFinite_iff M⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` (Read-Only Sweeps vs. Time–Space Ceilings) -/

/-- **Live Bridge 4 (`bridge_satTimeSpaceTradeoff`):**
Contrasts finite-state two-way read-only sweeps (bounded configuration space `(|w| + 2) · |Q|`,
collapsing completely to `1`-cell constant work space and `|w| + 1` single-pass time) against
space-bounded waypoint splitting and the Fortnow–Lipton indirect-diagonalization exponent ceiling
in `PNP.SATTimeSpaceTradeoff`. -/
theorem bridge_satTimeSpaceTradeoff :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : TwoWayDFA Q Bool),
      (∀ w, M.halts w ↔ M.runBounded w ≠ .loop) ∧
      DSPACE (fun _ => 1) (fun x => decide (M.accepts x)) ∧
      DTIME (fun n => n + 1) (fun x => decide (M.accepts x))) ∧
    type_of% @steps_split_waypoints ∧
    type_of% @indirect_diag_ceiling_barrier ∧
    type_of% @indirect_diag_barrier_model := by
  refine ⟨fun M => ?_, @steps_split_waypoints, @indirect_diag_ceiling_barrier,
    @indirect_diag_barrier_model⟩
  have hcks := bridge_cks_2dfa_in_const_space_vs_pspace M
  exact ⟨M.halts_iff_runBounded, hcks.2.1, hcks.1⟩

/-! ## Bridge 5 & Master Atlas Capstone (`PNP.GrandBarrierSynthesis`) -/

/-- Master theorem bundle uniting all three Rabin–Scott (1959) / Shepherdson (1959) core modules
with all five live cross-module bridges across `PNP`. -/
structure TwoWayAutomataRabinScott59AtlasPackage : Prop where
  -- Pillar 1: Concrete automata, subset determinization, reversal, and bounded cycle detection.
  dfa_complement : type_of% @complementDFA_accepts
  dfa_inter : type_of% @interDFA_accepts
  dfa_union : type_of% @unionDFA_accepts
  dfa_symmDiff : type_of% @symmDiffDFA_accepts
  nfa_subset_equiv : type_of% @subsetDFA_accepts
  nfa_subset_card : type_of% @subsetDFA_card
  dfa_reverse_equiv : type_of% @reverseDFA_accepts
  twoway_halts_bounded : type_of% @halts_iff_runBounded
  twoway_trichotomy : type_of% @outcome_trichotomy
  twohead_accepts_bounded : type_of% @TwoHeadDFA.accepts_iff_bounded
  -- Pillar 2: Shepherdson–Rabin–Scott crossing-table reduction.
  crossing_card : type_of% @crossingTable_card
  crossing_append_char : type_of% @crossingTable_append_char
  shepherdson_equiv : type_of% @shepherdson_2dfa_to_1dfa
  -- Pillar 3: Four flagship theorems and concrete witnesses.
  flagship_2dfa_eq_1dfa : type_of% @rs59_two_way_eq_one_way
  flagship_nfa_dfa_exp_lb : type_of% @rs59_nfa_to_dfa_exp_separation
  flagship_decision_procs : type_of% @rs59_automata_decision_procedures
  flagship_two_head_sep : type_of% @rs59_two_head_separation
  witness_twoway : type_of% @rs59_concrete_twoway_witnesses
  witness_L3 : type_of% @rs59_concrete_L3_witness
  witness_decisions : type_of% @rs59_concrete_decision_traces
  -- Pillar 4: Five live cross-module bridges in `PNP`.
  bridge_finite_automata : type_of% @bridge_finiteAutomata_compile
  bridge_cks_pspace : type_of% @bridge_cks_2dfa_in_const_space_vs_pspace
  bridge_self_reducible_qbf : type_of% @bridge_selfReduciblePSPACE
  bridge_time_space_tradeoff : type_of% @bridge_satTimeSpaceTradeoff
  bridge_grand_barriers_constructive :
    type_of% @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way : type_of% @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way : type_of% @four_barrier_and_escape_route_synthesis

/-- **Grand Atlas Capstone (`two_way_automata_rabin_scott59_atlas`):**
Every field of `TwoWayAutomataRabinScott59AtlasPackage` holds unconditionally. -/
theorem two_way_automata_rabin_scott59_atlas : TwoWayAutomataRabinScott59AtlasPackage where
  dfa_complement := @complementDFA_accepts
  dfa_inter := @interDFA_accepts
  dfa_union := @unionDFA_accepts
  dfa_symmDiff := @symmDiffDFA_accepts
  nfa_subset_equiv := @subsetDFA_accepts
  nfa_subset_card := @subsetDFA_card
  dfa_reverse_equiv := @reverseDFA_accepts
  twoway_halts_bounded := @halts_iff_runBounded
  twoway_trichotomy := @outcome_trichotomy
  twohead_accepts_bounded := @TwoHeadDFA.accepts_iff_bounded
  crossing_card := @crossingTable_card
  crossing_append_char := @crossingTable_append_char
  shepherdson_equiv := @shepherdson_2dfa_to_1dfa
  flagship_2dfa_eq_1dfa := @rs59_two_way_eq_one_way
  flagship_nfa_dfa_exp_lb := @rs59_nfa_to_dfa_exp_separation
  flagship_decision_procs := @rs59_automata_decision_procedures
  flagship_two_head_sep := @rs59_two_head_separation
  witness_twoway := @rs59_concrete_twoway_witnesses
  witness_L3 := @rs59_concrete_L3_witness
  witness_decisions := @rs59_concrete_decision_traces
  bridge_finite_automata := @bridge_finiteAutomata_compile
  bridge_cks_pspace := @bridge_cks_2dfa_in_const_space_vs_pspace
  bridge_self_reducible_qbf := @bridge_selfReduciblePSPACE
  bridge_time_space_tradeoff := @bridge_satTimeSpaceTradeoff
  bridge_grand_barriers_constructive := @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way := @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way := @four_barrier_and_escape_route_synthesis

/-- Concrete instantiation of the `PNP.FiniteAutomata` bridge on `[[true], [true, false]]`:
certified finite and nonempty by Rabin–Scott's decision procedures. -/
theorem rs59_finiteAutomata_concrete_bridge :
    decideDFAFinite (compiledListToRS59DFA [[true], [true, false]]) = true ∧
    decideDFAEmpty (compiledListToRS59DFA [[true], [true, false]]) = false ∧
    decideDFAEmpty (compiledListToRS59DFA ([] : List (List Bool))) = true := by
  refine ⟨(bridge_finiteAutomata_compile [[true], [true, false]]).2.1, ?_, ?_⟩
  · cases h : decideDFAEmpty (compiledListToRS59DFA [[true], [true, false]])
    · rfl
    · exfalso
      have hnil := (bridge_finiteAutomata_compile [[true], [true, false]]).2.2.1.mp h
      cases hnil
  · exact (bridge_finiteAutomata_compile ([] : List (List Bool))).2.2.1.mpr rfl

end PNP.TwoWayAutomataRabinScott59Atlas
