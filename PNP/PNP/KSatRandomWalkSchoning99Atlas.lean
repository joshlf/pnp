/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Schoning99KSatWalkCore
import PNP.Schoning99BinomialModeAndCSPBoundCore
import PNP.Schoning99RestartAmpAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.AKLLR79GraphRandomWalkCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.ComputablePeanoProof
import PNP.AlternationCKS81Atlas
import PNP.GrandBarrierSynthesis

/-!
# Schöning's Random Walk for `k`-SAT and CSPs: Unified Atlas (`KSatRandomWalkSchoning99Atlas`)

Capstone module unifying the four-file formalization of Uwe Schöning, *A probabilistic algorithm
for `k`-SAT and constraint satisfaction problems*, *Proceedings of the 40th Annual IEEE Symposium
on Foundations of Computer Science (FOCS 1999)*, pp. 410–414, `doi:10.1109/sffcs.1999.814612`
(see also Schöning, *Algorithmica* 2002, and Papadimitriou, FOCS 1991 for the `2`-SAT boundary),
across `PNP.Schoning99KSatWalkCore`, `PNP.Schoning99BinomialModeAndCSPBoundCore`, and
`PNP.Schoning99RestartAmpAndSharpnessTheorem`, together with six verified bridges to live
modules of the repository:

1. **Bridge 1 (`PNP.FiniteAutomata` — Deterministic Automaton View & Regular Winning Words):**
   - `schoningStepDFA` realizes the `k`-SAT repair walk from any initial assignment as a finite
     automaton over alphabet `Fin k` with state space `Assign n` (`2 ^ n` states), proved to agree
     with `schoningWalk` step-for-step (`schoningStepDFA_evalFrom_eq_schoningWalk`).
   - `winningWalkWords` and `PNP.FiniteAutomata.compile` compile the exact finite language of
     winning horizon-`s` choice words into a product-union DFA, with `decide`-verified execution
     on `witnessPhi3`.
2. **Bridge 2 (`PNP.AKLLR79GraphRandomWalkCore` — Markov Chain & Boundary-Leakage Maximum
   Principle):**
   - `schoningMarkovChain` equips Schöning's `k`-SAT walk with an exact rational transition
     matrix instantiating `PNP.AKLLR79GraphRandomWalkCore.MarkovChain (Assign n)`.
   - Whenever `φ` is satisfiable, every assignment reaches a satisfying assignment in at most `n`
     positive-probability steps (`schoningMarkovChain_reach_sat`), discharging the leakage
     condition of `PNP.AKLLR79GraphRandomWalkCore.subharmonic_le_zero_of_leak` on the
     unsatisfying region.
3. **Bridge 3 (`PNP.IPZSERFReductionsAndETHSETH` — `k`-CNF Translation & ETH / SETH Frontier):**
   - `ipzCNFToKCNF` translates any nonempty-clause `IsKCNF k` formula of
     `PNP.IPZSparsificationCore.CNF n` into a `k`-slot `KCNF k n` preserving exact truth on every
     assignment (`evalKCNF_ipzCNFToKCNF_iff`).
   - Proves `schoningBase k ^ k < 2 ^ (k - 1)` for every `k ≥ 2` and establishes the exact
     `PNP.IPZSERFReductionsAndETHSETH.ExpBound (kSAT k) (k - 1) k` for Schöning's restart count
     `restartRounds k`, together with `ExpBound (kSAT 3) 5 12` for `3`-SAT (`s_3 ≤ 5 / 12 < 1 / 2`).
   - Proves the matching SETH frontier: for every fixed rational exponent `a / b < 1`,
     `2 ^ a < schoningBase k ^ b` for all `k ≥ 2 ^ b * b + 1` (`schoningBase_exceeds_seth_threshold`),
     showing why Schöning's algorithm beats brute force for every fixed `k` while approaching
     `s_∞ = 1` as `k → ∞` without contradicting `ETH` or `SETH`.
4. **Bridge 4 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proofs vs. One-Sided Witness
   Search):**
   - Pairs `primrecRel_proof_peano` and `primrecPred_badCode` with Schöning's zero-false-positive
     Monte Carlo witness finder (`satisfiable_of_runSucceeds`, `schoning_restart_error_bound`).
5. **Bridge 5 (`PNP.AlternationCKS81Atlas` — Alternation vs. Randomized Local Search):**
   - Pairs `cks81_atlas` and `cks81_identities` with Schöning's `k`-SAT (`k ≥ 3`) and
     Papadimitriou's `2`-SAT (`O(n ^ 2)`) random-walk bounds.
6. **Bridge 6 (`PNP.GrandBarrierSynthesis` — Grand Atlas & Four-Barrier Positioning):**
   - Bundles the complete four-module Schöning (1999) theorem suite (`schoning99_ksat_random_walk_atlas`)
     with `unconditional_constructive_separations_choice_free` and (under
     `[Entailment.Consistent Peano]`) `four_barrier_and_escape_route_synthesis`.

## Scope & Prior-Art Note

All probability statements are exact rational counting ratios on finite sample spaces; uniform
Turing-machine simulation overhead for implementing the walk, `ETH`/`SETH` truth values, and
unrelativized `P` vs. `NP` separations remain outside the finite counting model.
-/

set_option autoImplicit false

namespace PNP.KSatRandomWalkSchoning99Atlas

open Finset
open PNP.Schoning99KSatWalkCore
open PNP.Schoning99BinomialModeAndCSPBoundCore
open PNP.Schoning99RestartAmpAndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Walk Automaton & Compiled Regular Winning Words -/

section FiniteAutomataBridge

variable {k n : ℕ}

/-- On a satisfying assignment `schoningStep` is a self-loop for every choice `c`. -/
theorem schoningStep_of_sat (φ : KCNF k n) (a : Assign n) (h : evalKCNF φ a = true) (c : Fin k) :
    schoningStep φ a c = a := by
  unfold schoningStep
  rw [(pickUnsatClause_eq_none_iff φ a).mpr h]

/-- Direct finite-state automaton for Schöning's walk from initial assignment `a₀`: the states
are all `2 ^ n` Boolean assignments, the input alphabet is `Fin k`, each transition applies
`schoningStep φ`, and the accepting states are the satisfying assignments of `φ`. -/
def schoningStepDFA (φ : KCNF k n) (a₀ : Assign n) : DFA (Fin k) (Assign n) where
  step := schoningStep φ
  start := a₀
  accept := {a | evalKCNF φ a = true}

/-- **Exact step-by-step DFA equivalence.**  Evaluating `schoningStepDFA` from state `a` on the
choice word `(List.finRange s).map w` yields the exact state `schoningWalk φ s w a`. -/
theorem schoningStepDFA_evalFrom_eq_schoningWalk (φ : KCNF k n) (a₀ : Assign n) :
    ∀ (s : ℕ) (w : Fin s → Fin k) (a : Assign n),
      (schoningStepDFA φ a₀).evalFrom a ((List.finRange s).map w) = schoningWalk φ s w a := by
  intro s
  induction s with
  | zero =>
    intro w a
    rfl
  | succ s ih =>
    intro w a
    rw [List.finRange_succ, List.map_cons, List.map_map, DFA.evalFrom_cons]
    have htail : (List.finRange s).map (w ∘ Fin.succ) = (List.finRange s).map (Fin.tail w) := rfl
    rw [htail]
    cases hsat : evalKCNF φ a with
    | true =>
      have hstep : (schoningStepDFA φ a₀).step a (w 0) = a := schoningStep_of_sat φ a hsat (w 0)
      rw [hstep, ih (Fin.tail w) a]
      unfold schoningWalk
      rw [runWalk_of_sat (evalKCNF φ) (schoningStep φ) s _ a hsat,
        runWalk_of_sat (evalKCNF φ) (schoningStep φ) (s + 1) _ a hsat]
    | false =>
      change (schoningStepDFA φ a₀).evalFrom (schoningStep φ a (w 0))
          ((List.finRange s).map (Fin.tail w)) = schoningWalk φ (s + 1) w a
      rw [ih (Fin.tail w) (schoningStep φ a (w 0))]
      unfold schoningWalk
      rw [runWalk_succ_of_unsat (evalKCNF φ) (schoningStep φ) s w a hsat]

/-- A choice sequence `w` leads `schoningWalk` from `a₀` to a satisfying assignment iff the word
`(List.finRange s).map w` is accepted by `schoningStepDFA φ a₀`. -/
theorem schoningStepDFA_accepts_iff (φ : KCNF k n) (a₀ : Assign n) (s : ℕ) (w : Fin s → Fin k) :
    (List.finRange s).map w ∈ (schoningStepDFA φ a₀).accepts ↔
      evalKCNF φ (schoningWalk φ s w a₀) = true := by
  change (schoningStepDFA φ a₀).evalFrom a₀ ((List.finRange s).map w) ∈ {a | evalKCNF φ a = true} ↔
    _
  rw [schoningStepDFA_evalFrom_eq_schoningWalk]
  rfl

/-- All length-`s` words over `Fin k`, enumerated deterministically. -/
def allChoiceWords (k : ℕ) : ℕ → List (List (Fin k))
  | 0 => [[]]
  | s + 1 => (List.finRange k).flatMap fun c => (allChoiceWords k s).map (c :: ·)

/-- Membership in `allChoiceWords k s` characterizes words of length `s`. -/
theorem mem_allChoiceWords_iff (k : ℕ) :
    ∀ (s : ℕ) (u : List (Fin k)), u ∈ allChoiceWords k s ↔ u.length = s := by
  intro s
  induction s with
  | zero =>
    intro u
    cases u <;> simp [allChoiceWords]
  | succ s ih =>
    intro u
    cases u with
    | nil => simp [allChoiceWords]
    | cons c cs =>
      simp only [allChoiceWords, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨c', cs', hcs', rfl, rfl⟩
        exact (ih cs').mp hcs'
      · intro hlen
        exact ⟨c, cs, (ih cs).mpr hlen, rfl, rfl⟩

/-- The finite list of all length-`s` choice words that carry `a₀` to a satisfying assignment of
`φ`. -/
def winningWalkWords (φ : KCNF k n) (s : ℕ) (a₀ : Assign n) : List (List (Fin k)) :=
  (allChoiceWords k s).filter fun u => evalKCNF φ ((schoningStepDFA φ a₀).eval u)

/-- **Bridge 1 (`PNP.FiniteAutomata`).**  For any `k`-CNF `φ`, horizon `s`, and initial
assignment `a₀`, the language of winning length-`s` choice words is regular via
`PNP.FiniteAutomata.list_language_regular` and decided by the compiled DFA
`PNP.FiniteAutomata.compile (winningWalkWords φ s a₀)`; on `witnessPhi3` from `(false, false, false)`
at horizon `s = 3`, the winning word `[0, 1, 2]` is accepted and `[0, 0, 0]` is rejected by
`PNP.FiniteAutomata.decideWord`, paired with `PNP.FiniteAutomata.diagonal_language_regular`. -/
theorem schoning99_finite_automata_bridge :
    (∀ {k n : ℕ} (φ : KCNF k n) (s : ℕ) (a₀ : Assign n),
      Language.IsRegular ({u | u ∈ winningWalkWords φ s a₀} : Language (Fin k)) ∧
      ∀ u : List (Fin k),
        PNP.FiniteAutomata.decideWord (winningWalkWords φ s a₀) u = true ↔
          u.length = s ∧ evalKCNF φ ((schoningStepDFA φ a₀).eval u) = true) ∧
    (PNP.FiniteAutomata.decideWord (winningWalkWords witnessPhi3 3 (fun _ => false))
        [0, 1, 2] = true ∧
     PNP.FiniteAutomata.decideWord (winningWalkWords witnessPhi3 3 (fun _ => false))
        [0, 0, 0] = false) ∧
    (∀ run p, Language.IsRegular
      ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  refine ⟨fun φ s a₀ => ⟨PNP.FiniteAutomata.list_language_regular _, fun u => ?_⟩,
    ⟨by decide, by decide⟩, PNP.FiniteAutomata.diagonal_language_regular⟩
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp [winningWalkWords, mem_allChoiceWords_iff]

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.AKLLR79GraphRandomWalkCore` — Markov Chain & Boundary Leakage -/

section AKLLRMarkovBridge

variable {k n : ℕ}

/-- **Schöning's walk as an exact finite Markov chain.**  Instantiates
`PNP.AKLLR79GraphRandomWalkCore.MarkovChain (Assign n)` with transition probability
`P a b = |{c : Fin k | schoningStep φ a c = b}| / k`. -/
def schoningMarkovChain (hk : 1 ≤ k) (φ : KCNF k n) :
    PNP.AKLLR79GraphRandomWalkCore.MarkovChain (Assign n) where
  P a b := ((univ.filter fun c : Fin k => schoningStep φ a c = b).card : ℚ) / (k : ℚ)
  nonneg a b := by positivity
  row_sum a := by
    rw [← Finset.sum_div]
    have hnat : ∑ b : Assign n, (univ.filter fun c : Fin k => schoningStep φ a c = b).card = k := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ c : Fin k, ∑ b : Assign n, (if schoningStep φ a c = b then 1 else 0) = 1 := by
        intro c
        simp
      simp [hinner]
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hcast : ∑ b : Assign n,
        ((univ.filter fun c : Fin k => schoningStep φ a c = b).card : ℚ) = (k : ℚ) := by
      exact_mod_cast hnat
    rw [hcast, div_self hk0]

/-- Whenever `aStar` satisfies `φ`, every assignment `a` reaches a satisfying assignment in
`schoningMarkovChain hk φ` in at most `hammingDist a aStar` positive-probability steps. -/
theorem schoningMarkovChain_reach_sat (hk : 1 ≤ k) (φ : KCNF k n) (aStar : Assign n)
    (hs : evalKCNF φ aStar = true) :
    ∀ (d : ℕ) (a : Assign n), hammingDist a aStar ≤ d →
      ∃ a' : Assign n, evalKCNF φ a' = true ∧
        PNP.AKLLR79GraphRandomWalkCore.ChainReach (schoningMarkovChain hk φ) a a' := by
  intro d
  induction d with
  | zero =>
    intro a hd
    have heq : a = aStar := (hammingDist_eq_zero_iff a aStar).mp (Nat.le_zero.mp hd)
    subst heq
    exact ⟨a, hs, 0, .refl a⟩
  | succ d ih =>
    intro a hd
    cases hsat : evalKCNF φ a with
    | true => exact ⟨a, hsat, 0, .refl a⟩
    | false =>
      obtain ⟨c₀, hc₀⟩ := schoningStep_dist_decreases φ a aStar hsat hs
      obtain ⟨a', ha', m, hm⟩ := ih (schoningStep φ a c₀) (by omega)
      have hpos : 0 < (schoningMarkovChain hk φ).P a (schoningStep φ a c₀) := by
        change 0 < ((univ.filter fun c : Fin k =>
          schoningStep φ a c = schoningStep φ a c₀).card : ℚ) / (k : ℚ)
        have hcard : 0 < (univ.filter fun c : Fin k =>
            schoningStep φ a c = schoningStep φ a c₀).card :=
          Finset.card_pos.mpr ⟨c₀, by simp⟩
        have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
        exact div_pos (by exact_mod_cast hcard) hk0
      exact ⟨a', ha', m + 1, .step hpos hm⟩

/-- **Bridge 2 (`PNP.AKLLR79GraphRandomWalkCore`).**  On any satisfiable `k`-CNF `φ` (`k ≥ 1`),
every unsatisfying assignment leaks to the satisfying set via positive-probability transitions of
`schoningMarkovChain hk φ`, so the AKLLR discrete maximum principle
`PNP.AKLLR79GraphRandomWalkCore.subharmonic_le_zero_of_leak` forces any subharmonic function
that is nonpositive on satisfying assignments to be nonpositive on all of `Assign n`. -/
theorem schoning99_akllr_markov_bridge (hk : 1 ≤ k) (φ : KCNF k n) (hsat : Satisfiable φ)
    (f : Assign n → ℚ)
    (hbdy : ∀ a, evalKCNF φ a = true → f a ≤ 0)
    (hsub : ∀ a, evalKCNF φ a = false →
      f a ≤ ∑ b : Assign n, (schoningMarkovChain hk φ).P a b * f b) :
    ∀ a : Assign n, f a ≤ 0 := by
  obtain ⟨aStar, hs⟩ := hsat
  refine PNP.AKLLR79GraphRandomWalkCore.subharmonic_le_zero_of_leak
    (schoningMarkovChain hk φ) (univ.filter fun a => evalKCNF φ a = false) ?_ f ?_ ?_
  · intro a _
    obtain ⟨a', ha', hreach⟩ := schoningMarkovChain_reach_sat hk φ aStar hs n a (hammingDist_le a aStar)
    exact ⟨a', by simp [ha'], hreach⟩
  · intro a ha
    have ht : evalKCNF φ a = true := by
      cases h : evalKCNF φ a
      · exfalso; exact ha (by simp [h])
      · rfl
    exact hbdy a ht
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact hsub a ha

end AKLLRMarkovBridge

/-! ## Bridge 3: `PNP.IPZSERFReductionsAndETHSETH` — `k`-CNF Translation & ETH / SETH Frontier -/

section IPZETHSETHBridge

open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH

/-- Convert a literal of `PNP.IPZSparsificationCore` into a `Literal n`. -/
def ofIPZLit {n : ℕ} (l : Lit n) : Literal n := ⟨l.var, l.val⟩

/-- Convert a nonempty `PNP.IPZSparsificationCore.Clause n` into a `k`-slot `KClause k n` by
taking its sorted literal list and repeating its first literal on any surplus slots. -/
def ofIPZClause (k : ℕ) {n : ℕ} (C : Clause n) (d : Lit n) : KClause k n := fun i =>
  ofIPZLit (C.sort.getD i.val d)

/-- Equisatisfiability of `ofIPZClause` on every assignment whenever `C` is nonempty of size
at most `k` and `d ∈ C`. -/
theorem evalClause_ofIPZClause_iff {k n : ℕ} (C : Clause n) (hCk : C.card ≤ k)
    (d : Lit n) (hd : d ∈ C) (a : Assign n) :
    evalClause (ofIPZClause k C d) a = true ↔ clauseHolds a C := by
  rw [evalClause_eq_true_iff]
  unfold clauseHolds
  constructor
  · rintro ⟨i, hi⟩
    have hmem : C.sort.getD i.val d ∈ C := by
      by_cases hlt : i.val < C.sort.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt), Option.getD_none]
        exact hd
    refine ⟨C.sort.getD i.val d, hmem, ?_⟩
    exact hi
  · rintro ⟨l, hlC, hla⟩
    have hmem : l ∈ C.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr hlC
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    have hlen : C.sort.length = C.card := Finset.length_sort (r := (· ≤ ·))
    have hik : idx < k := lt_of_lt_of_le (hlen ▸ hidx) hCk
    refine ⟨⟨idx, hik⟩, ?_⟩
    show a (C.sort.getD idx d).var = (C.sort.getD idx d).val
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact hla

/-- Translate a `PNP.IPZSparsificationCore.CNF n` with no empty clauses into a `k`-slot
`KCNF k n`. -/
def ipzCNFToKCNF (k : ℕ) {n : ℕ} (F : CNF n) : KCNF k n :=
  (clauseList F).filterMap fun C =>
    match C.sort with
    | [] => none
    | d :: _ => some (ofIPZClause k C d)

/-- **Exact semantic equivalence with `IPZ` `k`-CNF.**  For every `IsKCNF k` formula `F` containing
no empty clause, `ipzCNFToKCNF k F` agrees with `cnfHolds` on every assignment `a : Assign n`. -/
theorem evalKCNF_ipzCNFToKCNF_iff {k n : ℕ} (F : CNF n) (hF : IsKCNF k F) (hne : ∅ ∉ F)
    (a : Assign n) :
    evalKCNF (ipzCNFToKCNF k F) a = true ↔ cnfHolds a F := by
  rw [evalKCNF_eq_true_iff]
  unfold cnfHolds ipzCNFToKCNF
  constructor
  · intro hall C hC
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hne (h ▸ hC)
    have hlen : 0 < C.sort.length := by
      rw [Finset.length_sort]
      exact hCne.card_pos
    cases hs : C.sort with
    | nil =>
      rw [hs] at hlen
      cases hlen
    | cons d ds =>
      have hd : d ∈ C := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
      have hmem : ofIPZClause k C d ∈ (clauseList F).filterMap fun C =>
          match C.sort with
          | [] => none
          | d :: _ => some (ofIPZClause k C d) := by
        rw [List.mem_filterMap]
        exact ⟨C, mem_clauseList.mpr hC, by simp [hs]⟩
      exact (evalClause_ofIPZClause_iff C (hF C hC) d hd a).mp (hall _ hmem)
  · intro hall K hK
    rw [List.mem_filterMap] at hK
    obtain ⟨C, hCl, hopt⟩ := hK
    have hC : C ∈ F := mem_clauseList.mp hCl
    cases hs : C.sort with
    | nil => simp [hs] at hopt
    | cons d ds =>
      simp only [hs, Option.some.injEq] at hopt
      subst hopt
      have hd : d ∈ C := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
      exact (evalClause_ofIPZClause_iff C (hF C hC) d hd a).mpr (hall C hC)

/-- **Bernoulli lower bound on `ℕ`.**  For all `m ≥ 1`, `2 * m ^ (m + 1) < (m + 1) ^ (m + 1)`. -/
theorem two_mul_pow_lt_succ_pow (m : ℕ) (hm : 1 ≤ m) :
    2 * m ^ (m + 1) < (m + 1) ^ (m + 1) := by
  have h1 : m ^ m + m ^ m ≤ (m + 1) ^ m := by
    rw [add_pow]
    have hmem1 : m ∈ range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hmem2 : m - 1 ∈ range (m + 1) := Finset.mem_range.mpr (by omega)
    have hne : m - 1 ≠ m := by omega
    have hsub : ({m - 1, m} : Finset ℕ) ⊆ range (m + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ∑ t ∈ ({m - 1, m} : Finset ℕ), m ^ t * 1 ^ (m - t) * m.choose t ≤
        ∑ t ∈ range (m + 1), m ^ t * 1 ^ (m - t) * m.choose t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    rw [Finset.sum_pair hne] at hpair
    simp only [one_pow, mul_one, Nat.choose_self] at hpair
    have hcm : m.choose (m - 1) = m := by
      rw [Nat.choose_symm (by omega : 1 ≤ m), Nat.choose_one_right]
    rw [hcm] at hpair
    have hpow : m ^ (m - 1) * m = m ^ m := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow] at hpair
    simpa only [one_pow, mul_one, Nat.cast_id] using hpair
  have hpos : 0 < m ^ m := pow_pos (by omega) m
  calc 2 * m ^ (m + 1) = 2 * (m * m ^ m) := by ring
    _ < (m + 1) * (m ^ m + m ^ m) := by nlinarith
    _ ≤ (m + 1) * (m + 1) ^ m := Nat.mul_le_mul_left _ h1
    _ = (m + 1) ^ (m + 1) := by ring

/-- For every `k ≥ 2`, `(2 * (k - 1)) ^ k < 2 ^ (k - 1) * k ^ k`, equivalently
`schoningBase k ^ k < 2 ^ (k - 1)`. -/
theorem schoningBase_pow_lt_two_pow (k : ℕ) (hk : 2 ≤ k) :
    (2 * (k - 1)) ^ k < 2 ^ (k - 1) * k ^ k ∧ schoningBase k ^ k < (2 : ℚ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hnat : (2 * m) ^ (m + 1) < 2 ^ m * (m + 1) ^ (m + 1) := by
    have h := two_mul_pow_lt_succ_pow m hm
    calc (2 * m) ^ (m + 1) = 2 ^ m * (2 * m ^ (m + 1)) := by ring
      _ < 2 ^ m * (m + 1) ^ (m + 1) := Nat.mul_lt_mul_of_pos_left h (by positivity)
  refine ⟨by simpa using hnat, ?_⟩
  unfold schoningBase
  rw [div_pow, div_lt_iff₀ (pow_pos (by positivity) _)]
  have hcast : (2 * (m : ℚ)) ^ (m + 1) < (2 : ℚ) ^ m * ((m : ℚ) + 1) ^ (m + 1) := by
    exact_mod_cast hnat
  push_cast
  simpa using hcast

/-- Generic `ExpBound` criterion for `restartRounds k`: whenever
`(2 * (k - 1)) ^ b ≤ 2 ^ a * k ^ b`, the per-halving restart count `restartRounds k` satisfies
`PNP.IPZSERFReductionsAndETHSETH.ExpBound (kSAT k) a b`. -/
theorem expBound_restartRounds_of_pow_le {k a b : ℕ} (hk : 2 ≤ k)
    (hpow : (2 * (k - 1)) ^ b ≤ 2 ^ a * k ^ b) :
    ExpBound (kSAT k) a b (fun x => restartRounds k x.1) := by
  refine ⟨6 ^ b, b, fun x => ?_⟩
  set n := x.1
  have hge : k ^ n ≤ (2 * (k - 1)) ^ n := Nat.pow_le_pow_left (by omega) n
  have hqpos : 1 ≤ (2 * (k - 1)) ^ n / k ^ n := Nat.div_pos hge (pow_pos (by omega) n)
  have hdiv_pow : ((2 * (k - 1)) ^ n / k ^ n) ^ b ≤ 2 ^ (a * n) := by
    have h1 : ((2 * (k - 1)) ^ n / k ^ n) ^ b * (k ^ n) ^ b ≤ 2 ^ (a * n) * (k ^ n) ^ b := by
      calc ((2 * (k - 1)) ^ n / k ^ n) ^ b * (k ^ n) ^ b
          = ((2 * (k - 1)) ^ n / k ^ n * k ^ n) ^ b := (mul_pow _ _ _).symm
        _ ≤ ((2 * (k - 1)) ^ n) ^ b := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) b
        _ = ((2 * (k - 1)) ^ b) ^ n := by rw [← pow_mul, Nat.mul_comm n b, pow_mul]
        _ ≤ (2 ^ a * k ^ b) ^ n := Nat.pow_le_pow_left hpow n
        _ = 2 ^ (a * n) * (k ^ n) ^ b := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 1
            rw [Nat.mul_comm b n, pow_mul]
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos (pow_pos (by omega) n) b)
  have hsz : 3 * n + 1 ≤ 3 * ((kSAT k).size x + 1) := by
    change 3 * n + 1 ≤ 3 * (x.2.1.card + n + 1)
    omega
  have hstep : restartRounds k n ≤ 6 * ((kSAT k).size x + 1) * ((2 * (k - 1)) ^ n / k ^ n) := by
    unfold restartRounds
    calc (3 * n + 1) * ((2 * (k - 1)) ^ n / k ^ n + 1)
        ≤ (3 * ((kSAT k).size x + 1)) * (2 * ((2 * (k - 1)) ^ n / k ^ n)) :=
          Nat.mul_le_mul hsz (by omega)
      _ = 6 * ((kSAT k).size x + 1) * ((2 * (k - 1)) ^ n / k ^ n) := by ring
  calc (restartRounds k n) ^ b
      ≤ (6 * ((kSAT k).size x + 1) * ((2 * (k - 1)) ^ n / k ^ n)) ^ b :=
        Nat.pow_le_pow_left hstep b
    _ = 6 ^ b * ((2 * (k - 1)) ^ n / k ^ n) ^ b * ((kSAT k).size x + 1) ^ b := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ 6 ^ b * 2 ^ (a * n) * ((kSAT k).size x + 1) ^ b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiv_pow)

/-- **Schöning's `k`-SAT restart schedule beats `2 ^ n` in `IPZ`'s `ExpBound` sense** for every
fixed `k ≥ 2`, with explicit sub-unity exponent `(k - 1) / k < 1`. -/
theorem schoning_expBound_kSAT (k : ℕ) (hk : 2 ≤ k) :
    ExpBound (kSAT k) (k - 1) k (fun x => restartRounds k x.1) :=
  expBound_restartRounds_of_pow_le hk (le_of_lt (schoningBase_pow_lt_two_pow k hk).1)

/-- **Quantitative `3`-SAT exponent `s_3 ≤ 5 / 12` (`(4 / 3) ^ 12 < 2 ^ 5`).**  Schöning's
`3`-SAT restart schedule satisfies `ExpBound (kSAT 3) 5 12`. -/
theorem schoning_expBound_threeSAT :
    ExpBound (kSAT 3) 5 12 (fun x => restartRounds 3 x.1) :=
  expBound_restartRounds_of_pow_le (by norm_num) (by norm_num)

/-- Bernoulli lower bound on `ℚ`: for `0 ≤ x ≤ 1`, `1 - b * x ≤ (1 - x) ^ b`. -/
theorem one_sub_mul_le_pow (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (b : ℕ) :
    1 - (b : ℚ) * x ≤ (1 - x) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((b + 1 : ℕ) : ℚ) * x = (1 - (b : ℚ) * x) - x := by push_cast; ring
      _ ≤ (1 - (b : ℚ) * x) * (1 - x) := by
          have : 0 ≤ (b : ℚ) * x * x := by positivity
          linarith
      _ ≤ (1 - x) ^ b * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (b + 1) := by rw [pow_succ]

/-- **Matching the SETH frontier (`s_∞ = 1`).**  For every rational exponent `a / b < 1`
(`1 ≤ b`, `a < b`), every `k ≥ 2 ^ b * b + 1` satisfies `2 ^ a < schoningBase k ^ b < 2 ^ b`.
Thus Schöning's `k`-SAT bound beats brute force for every fixed `k` (`schoning_expBound_kSAT`),
yet approaches `2 ^ n` as `k → ∞` without contradicting `SETH`. -/
theorem schoningBase_exceeds_seth_threshold (a b : ℕ) (hb : 1 ≤ b) (hab : a < b) :
    ∀ k : ℕ, 2 ^ b * b + 1 ≤ k →
      (2 : ℚ) ^ a < schoningBase k ^ b ∧ schoningBase k ^ b < (2 : ℚ) ^ b := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hupper : schoningBase k ^ b < (2 : ℚ) ^ b := by
    have hlt := schoningBase_lt_two k hk1
    have hnn : 0 ≤ schoningBase k := by
      unfold schoningBase
      have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
      positivity
    exact pow_lt_pow_left₀ hlt hnn (by omega)
  refine ⟨?_, hupper⟩
  have hbase : schoningBase k = 2 * (1 - 1 / (k : ℚ)) := by
    rw [schoningBase_eq k hk1]
    ring
  have hbern := one_sub_mul_le_pow (1 / (k : ℚ)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hk1) (le_of_lt hkq)) b
  have hpow2 : (2 : ℚ) ^ a + 1 ≤ (2 : ℚ) ^ b := by
    have hnat : 2 ^ a + 1 ≤ 2 ^ b := by
      have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
      omega
    exact_mod_cast hnat
  have hk_strict : (2 : ℚ) ^ b * (b : ℚ) < (k : ℚ) := by
    have hnat : 2 ^ b * b < k := by omega
    exact_mod_cast hnat
  have hdiv_lt : (2 : ℚ) ^ b * ((b : ℚ) * (1 / (k : ℚ))) < 1 := by
    have hE : (2 : ℚ) ^ b * ((b : ℚ) * (1 / (k : ℚ))) = (2 : ℚ) ^ b * (b : ℚ) / (k : ℚ) := by
      ring
    rw [hE, div_lt_one hkq]
    exact hk_strict
  rw [hbase, mul_pow]
  calc (2 : ℚ) ^ a < (2 : ℚ) ^ b * (1 - (b : ℚ) * (1 / (k : ℚ))) := by linarith
    _ ≤ (2 : ℚ) ^ b * (1 - 1 / (k : ℚ)) ^ b :=
        mul_le_mul_of_nonneg_left hbern (by positivity)

/-- **Bridge 3 (`PNP.IPZSERFReductionsAndETHSETH`).**  Collects the equisatisfiable translation
of `IPZ` `k`-CNF formulas, Schöning's sub-unity `ExpBound` for all `k ≥ 2` and `s_3 ≤ 5 / 12` for
`3`-SAT, the matching SETH frontier as `k → ∞`, and `eth_of_seth`. -/
theorem schoning99_ipz_eth_seth_bridge :
    (∀ {k n : ℕ} (F : CNF n), IsKCNF k F → ∅ ∉ F →
      ∀ a : Assign n, evalKCNF (ipzCNFToKCNF k F) a = true ↔ cnfHolds a F) ∧
    (∀ k : ℕ, 2 ≤ k → ExpBound (kSAT k) (k - 1) k (fun x => restartRounds k x.1)) ∧
    ExpBound (kSAT 3) 5 12 (fun x => restartRounds 3 x.1) ∧
    (∀ a b : ℕ, 1 ≤ b → a < b → ∀ k : ℕ, 2 ^ b * b + 1 ≤ k →
      (2 : ℚ) ^ a < schoningBase k ^ b ∧ schoningBase k ^ b < (2 : ℚ) ^ b) ∧
    (∀ M : TimeModel, (∀ k, (kSATtoThreeSAT k).Efficient M) → SETH M → ETH M) :=
  ⟨fun F hF hne a => evalKCNF_ipzCNFToKCNF_iff F hF hne a,
   schoning_expBound_kSAT, schoning_expBound_threeSAT,
   schoningBase_exceeds_seth_threshold, eth_of_seth⟩

end IPZETHSETHBridge

/-! ## Bridge 4: `PNP.ComputablePeanoProof` — Effective Proof Checking vs. Monte Carlo Search -/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
  FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
/-- **Bridge 4 (`PNP.ComputablePeanoProof`).**  Pairs the primitive-recursive Peano proof
predicate (`primrecRel_proof_peano`, `primrecPred_badCode`) with Schöning's one-sided Monte Carlo
witness finder: every accepting run exhibits a checkable satisfying assignment
(`satisfiable_of_runSucceeds`), unsatisfiable formulas have zero false positives
(`restart_no_false_positive`), and satisfiable `k`-CNF formulas (`k ≥ 3`) are witnessed within
`restartRounds k n * t` restarts except with probability `2 ^ (-t)`. -/
theorem schoning99_computable_peano_bridge :
    (PrimrecRel (Proof (V := ℕ) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {k n : ℕ} (φ : KCNF k n) (s : ℕ) (p : Assign n × (Fin s → Fin k)),
      RunSucceeds φ s p → Satisfiable φ) ∧
    (∀ {k n : ℕ} (φ : KCNF k n), ¬ Satisfiable φ →
      ∀ s T (f : Fin T → Assign n × (Fin s → Fin k)) (t : Fin T), ¬ RunSucceeds φ s (f t)) ∧
    (∀ {k n : ℕ}, 3 ≤ k → ∀ (φ : KCNF k n), Satisfiable φ → ∀ t : ℕ,
      restartFailProb φ (3 * n) (restartRounds k n * t) ≤ 1 / 2 ^ t) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun φ s p h => satisfiable_of_runSucceeds φ s p h,
   fun φ h s T f t => restart_no_false_positive φ h s T f t,
   fun hk φ hsat t => schoning_restart_error_bound hk φ hsat t⟩

/-! ## Bridge 5: `PNP.AlternationCKS81Atlas` — Alternation vs. Randomized Local Search -/

/-- **Bridge 5 (`PNP.AlternationCKS81Atlas`).**  Situates Schöning's exponential `k`-SAT (`k ≥ 3`)
and Papadimitriou's quadratic `2`-SAT random-walk bounds alongside the Chandra–Kozen–Stockmeyer
alternation atlas (`DTIME ⊆ NTIME ⊆ ATIME`, `DSPACE ⊆ NSPACE ⊆ ASPACE`, `APTIME` replay,
`TQBF` evaluation). -/
theorem schoning99_alternation_cks81_bridge :
    (∀ T L, PNP.CKSAlternatingTMCore.DTIME T L → PNP.CKSAlternatingTMCore.NTIME T L) ∧
    (∀ T L, PNP.CKSAlternatingTMCore.NTIME T L → PNP.CKSAlternatingTMCore.ATIME T L) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ {k n : ℕ}, 3 ≤ k → ∀ (φ : KCNF k n), Satisfiable φ →
      (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n ≤
        schoningSuccessProb φ (3 * n)) ∧
    (∀ {n : ℕ} (φ : KCNF 2 n), Satisfiable φ → ∀ a : Assign n,
      2 ^ (2 * (n * (n + 1))) ≤ 2 * walkSuccCount φ (2 * (n * (n + 1))) a) := by
  have hcks := PNP.AlternationCKS81Atlas.cks81_atlas
  exact ⟨hcks.2.2.2.1, hcks.2.2.2.2.1, hcks.2.2.2.2.2.2.2.2.2.2.2.2,
    fun hk φ hsat => schoning_success_prob_lower_bound hk φ hsat,
    fun φ hsat a => papadimitriou_two_sat φ hsat a⟩

/-! ## Bridge 6: Unified Schöning (1999) Atlas & `PNP.GrandBarrierSynthesis` -/

/-- **Unified Schöning (1999) `k`-SAT & `d`-CSP Random-Walk Atlas.**  In one statement:
1. One-step coupling and no-ballot-loss path-count bound (`choose_mul_pow_le_walkSuccCount`);
2. Single-run `k`-SAT (`k ≥ 3`) bound `(1 / (3n + 1)) * (k / (2 (k - 1))) ^ n` and `3`-SAT
   `(3 / 4) ^ n / (3n + 1)` bound (`schoning_success_prob_lower_bound`,
   `schoning_three_sat_success_prob`);
3. General `(k, d)`-CSP `6n`-step bound `(1 / ((6n + 1) (3n + 1))) * (k / (d (k - 1))) ^ n`
   and binary `3`-valued CSP `(2 / 3) ^ n` bound (`csp_success_prob_lower_bound`,
   `three_valued_binary_csp_success_prob`);
4. Independent restart amplification to error `≤ 2 ^ (-t)` with zero false positives
   (`schoning_restart_error_bound`, `restartFailProb_eq_one_of_unsat`);
5. Papadimitriou's `2`-SAT `2 n (n + 1)`-step bound (`papadimitriou_two_sat`) and biased-walk
   gambler's-ruin ceiling (`biased_line_walk_never_exceeds`);
6. Sharpness: zero-step guessing separation (`schoning_beats_zero_step`) and fixed-start
   implication-chain trap (`chain_uniform_vs_fixed_start`);
7. Kernel-checked `3`-SAT (`n = 3, 4`), unsatisfiable `3`-SAT, and `K_3` `3`-colouring witnesses;
8. Unconditional constructive separations from `PNP.GrandBarrierSynthesis`. -/
theorem schoning99_ksat_random_walk_atlas :
    -- (1) Coupling and path-count lower bound:
    (∀ {k n : ℕ}, 1 ≤ k → ∀ (φ : KCNF k n) (aStar : Assign n), evalKCNF φ aStar = true →
      ∀ j r (a : Assign n), hammingDist a aStar ≤ j →
        (j + 2 * r).choose r * (k - 1) ^ r ≤ walkSuccCount φ (j + 2 * r) a) ∧
    -- (2) Schöning k-SAT (k ≥ 3) and 3-SAT single-run bounds:
    (∀ {k n : ℕ}, 3 ≤ k → ∀ (φ : KCNF k n), Satisfiable φ →
      (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n ≤
        schoningSuccessProb φ (3 * n)) ∧
    (∀ {n : ℕ} (φ : KCNF 3 n), Satisfiable φ →
      (1 / (3 * (n : ℚ) + 1)) * ((3 : ℚ) / 4) ^ n ≤ schoningSuccessProb φ (3 * n)) ∧
    -- (3) Schöning (k, d)-CSP and binary 3-valued CSP bounds:
    (∀ {k d n : ℕ}, 1 ≤ k → 2 ≤ d → 2 ≤ (k - 1) * (d - 1) →
      ∀ (ψ : CSP k d n), CSPSatisfiable ψ →
        (1 / ((6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1))) *
          ((k : ℚ) / ((d : ℚ) * ((k : ℚ) - 1))) ^ n ≤ cspSuccessProb ψ (6 * n)) ∧
    (∀ {n : ℕ} (ψ : CSP 2 3 n), CSPSatisfiable ψ →
      (1 / ((6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1))) * ((2 : ℚ) / 3) ^ n ≤
        cspSuccessProb ψ (6 * n)) ∧
    -- (4) One-sided restart amplification & zero false positives:
    (∀ {k n : ℕ}, 3 ≤ k → ∀ (φ : KCNF k n), Satisfiable φ → ∀ t : ℕ,
      restartFailProb φ (3 * n) (restartRounds k n * t) ≤ 1 / 2 ^ t) ∧
    (∀ {k n : ℕ}, 1 ≤ k → ∀ (φ : KCNF k n), ¬ Satisfiable φ → ∀ s T : ℕ,
      restartFailProb φ s T = 1) ∧
    -- (5) 2-SAT boundary & biased-walk ceiling:
    (∀ {n : ℕ} (φ : KCNF 2 n), Satisfiable φ → ∀ a : Assign n,
      2 ^ (2 * (n * (n + 1))) ≤ 2 * walkSuccCount φ (2 * (n * (n + 1))) a) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ s j : ℕ, lineCount 0 (k - 1) s j * (k - 1) ^ j ≤ k ^ s) ∧
    -- (6) Sharpness: zero-step separation & fixed-start chain trap:
    (∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (φ : KCNF k n) (aStar : Assign n),
      (∀ a, evalKCNF φ a = true ↔ a = aStar) →
        schoningSuccessProb φ 0 < (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n ∧
        schoningSuccessProb φ 0 < schoningSuccessProb φ (3 * n)) ∧
    (∀ n : ℕ,
      (1 / (3 * (n : ℚ) + 1)) * ((3 : ℚ) / 4) ^ n ≤
        schoningSuccessProb (chainFormula 3 n) (3 * n) ∧
      walkSuccCount (chainFormula 3 n) (3 * n) (prefixAssign n 0) * 2 ^ n ≤
        3 ^ (3 * n) * (3 * n + 1)) ∧
    -- (7) Kernel-checked 3-SAT (n = 3, 4), UNSAT, and K_3 3-colouring witnesses:
    (schoningSuccessCount witnessPhi3 9 = 114246 ∧
     schoningSuccessCount (chainFormula 3 4) 12 = 4699760 ∧
     schoningSuccessCount witnessUnsat3 9 = 0 ∧
     cspSuccessCount triangleColoringCSP 18 = 1855419580416) ∧
    -- (8) Unconditional constructive lower-bound bridge (GrandBarrierSynthesis):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨fun hk φ aStar hs j r a hj => choose_mul_pow_le_walkSuccCount hk φ aStar hs j r a hj,
    fun hk φ hsat => schoning_success_prob_lower_bound hk φ hsat,
    fun φ hsat => schoning_three_sat_success_prob φ hsat,
    fun hk hd hU ψ hsat => csp_success_prob_lower_bound hk hd hU ψ hsat,
    fun ψ hsat => three_valued_binary_csp_success_prob ψ hsat,
    fun hk φ hsat t => schoning_restart_error_bound hk φ hsat t,
    fun hk φ hunsat s T => restartFailProb_eq_one_of_unsat hk φ hunsat s T,
    fun φ hsat a => papadimitriou_two_sat φ hsat a,
    fun hk s j => biased_line_walk_never_exceeds hk s j,
    schoning_beats_zero_step, chain_uniform_vs_fixed_start,
    ⟨witnessPhi3_exact_counts.2.2.1, witnessChain34_exact_counts.2.2.1,
      witnessUnsat3_zero_accept.2.1, witnessTriangleColoring_exact_counts.2.2.2.2.1⟩,
    hbar.2.1⟩

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Consistency-Conditional Four-Barrier Positioning (`PNP.GrandBarrierSynthesis`).**  Under
`[Entailment.Consistent Peano]`, pairs Schöning's (1999) `k`-SAT / `d`-CSP random-walk bounds and
ETH/SETH frontier characterization with the repository's four-barrier synthesis (relativization,
natural proofs, algebrization, and Williams's CAPP frontier). -/
theorem schoning99_situated_in_four_barriers [Entailment.Consistent Peano] :
    (∀ {k n : ℕ}, 3 ≤ k → ∀ (φ : KCNF k n), Satisfiable φ →
      (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n ≤
        schoningSuccessProb φ (3 * n)) ∧
    PNP.IPZSERFReductionsAndETHSETH.ExpBound
      (PNP.IPZSERFReductionsAndETHSETH.kSAT 3) 5 12 (fun x => restartRounds 3 x.1) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hk φ hsat => schoning_success_prob_lower_bound hk φ hsat,
    schoning_expBound_threeSAT,
    ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.KSatRandomWalkSchoning99Atlas
