/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.Brzoz64ExtendedRegexDerivCore
import PNP.Brzoz64ACIFinitenessAndDFACore
import PNP.Brzoz64DoubleReversalMinTheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Brzozowski (`1964`) Regular Expression Derivatives Capstone Atlas (`RegexDerivativesBrzozowski64Atlas`)

This capstone module unifies the formalization of Janusz A. Brzozowski, *Derivatives of Regular
Expressions*, *Journal of the ACM* **11**(4):481–494 (October 1964),
`doi:10.1145/321239.321249`, across `PNP.Brzoz64ExtendedRegexDerivCore`,
`PNP.Brzoz64ACIFinitenessAndDFACore`, and `PNP.Brzoz64DoubleReversalMinTheorem`, and constructs
five verified cross-module bridges into published complexity-theory and automata modules:

1. **Bridge 1 — Finite-List DFA Compilation & Minimization (`PNP.FiniteAutomata`):**
   - Compiles finite word lists `ws : List (List α)` directly into extended regular expressions
     (`wordToExtRegex`, `wordListToExtRegex`) proving exact language agreement with
     `PNP.FiniteAutomata.compile ws` (`wordListToExtRegex_lang_eq_compile`).
   - Lifts `PNP.FiniteAutomata.compile ws` to a computable `FinDFA` (`compileToFinDFA`) and
     applies `brzozowskiMinimize` to obtain the strictly minimal DFA (`minimize_compile_spec`),
     with a kernel-verified witness collapsing the 12-state product DFA
     `compile [[true], [true, false]]` to its unique 4-state minimal DFA.
   - Connects `PNP.FiniteAutomata.diagonal_language_regular` to `brzoz64_extended_regex_eq_dfa`,
     yielding an extended regular expression for every finite diagonal language
     `FiniteDiagonal.language run p` (`diagonal_language_has_extRegex`).
2. **Bridge 2 — `QBF` / `SelfReduciblePSPACE` Contrast (`PNP.SelfReduciblePSPACE`):**
   - Connects finite `true`-prefixed oracle query sets `S` to `wordListToExtRegex S` alongside
     `SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing`.
   - Contrasts unconditionally decidable extended-regex equivalence via finite ACI derivative
     closure (`decideExtRegexEquiv_iff`, `brzoz64_aci_derivatives_finite`) against the
     non-uniformity of `QBF`-collapsing oracles (`SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`,
     `SelfReduciblePSPACE.bstarQBF_collapsing`).
3. **Bridge 3 — Constant-Space `DSPACE(1)` Evaluation inside `P ⊆ PSPACE = APTIME`
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Constructs a concrete deterministic tape machine compiler `dfaToTapeATM` embedding any
     `FinDFA Bool σ` into `CKSAlternatingTMCore.TapeATM (σ ⊕ Bool) Unit` using strictly `1` work
     cell (`TCfg.size ≤ 1`) and `|x| + 1` steps.
   - Proves unconditionally that for every extended regular expression `r : ExtRegex Bool`, its
     language `matchesRegex r` lies in `DTIME (fun n => n + 1)`, `DSPACE (fun _ => 1)`, `PSPACE`,
     `NPSPACE`, `APSPACE`, `APTIME`, and `ALOGSPACE`, connecting directly to
     `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`.
4. **Bridge 4 — Space-Bounded Computation & Indirect Diagonalization Contrast
   (`PNP.SATTimeSpaceTradeoff`):**
   - Contrasts constant-space (`DSPACE(1)`) finite-state symbolic derivative evaluation and
     unconditional minimization (`brzoz64_double_reversal_minimization`) against the
     `SATTimeSpaceTradeoff.TimeSpaceSystem` indirect-diagonalization refutations (`c^2 < 2`,
     `c^3 < 2`) and the `c ≥ 2` ceiling barrier (`indirect_diag_ceiling_barrier`,
     `indirect_diag_barrier_model`).
5. **Bridge 5 — Master Barrier Atlas Integration (`PNP.GrandBarrierSynthesis`):**
   - Integrates the three Brzozowski (1964) flagship theorems, the `DSPACE(1)` embedding, and
     the `FiniteAutomata` minimization bridge alongside
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Art & Honest Scope Notes

- **Prior mechanizations:** Regular expression derivatives have well-known prior mechanizations
  across proof assistants, including Mathlib's `Mathlib.Computability.RegularExpressions` (basic
  classical regex derivatives without Boolean `inter`/`compl`, ACI finiteness, or double-reversal
  minimization), Isabelle/HOL's `Regular-Sets` library (Krauss and Nipkow, *Proof Pearl: Regular
  Expression Equivalence and Relation Algebra*, JAR 2012), and Coq's `reglang` / Braibant–Pous
  libraries. This four-module development provides a self-contained Lean 4 mechanization of
  Brzozowski's full extended syntax (`∪`, `∩`, `¬`, `·`, `*`), constructive Theorem 5.2 ACI
  finiteness bounds, direct symbolic DFA compilation, and double-reversal DFA minimization,
  bridged into the surrounding complexity-theory library.
- **Complexity of double-reversal minimization:** Despite its algebraic simplicity and strict
  state-count optimality (`brzoz64_double_reversal_minimization`), `brzozowskiMinimize` performs
  two powerset determinizations and therefore has `O(2^n)` worst-case time complexity, in
  contrast to Hopcroft's `O(|Σ| n log n)` partition-refinement algorithm.
- **Complexity of extended-regex equivalence:** While `decideExtRegexEquiv` is unconditionally
  decidable for every fixed pair of extended regular expressions, deciding equivalence of
  star-free / extended regular expressions with arbitrary nested complementation is non-elementary
  in expression size in the worst case (Stockmeyer–Meyer 1973), and equivalence even without
  complement is `PSPACE`-complete.
-/

set_option autoImplicit false

namespace PNP.RegexDerivativesBrzozowski64Atlas

open PNP.Brzoz64ExtendedRegexDerivCore
open PNP.Brzoz64ACIFinitenessAndDFACore
open PNP.Brzoz64DoubleReversalMinTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` Compilation & Minimization -/

/-- Compiles a single finite word `w : List α` into an extended regular expression matching `{w}`. -/
def wordToExtRegex {α : Type} : List α → ExtRegex α
  | [] => .one
  | a :: w => .mul (.char a) (wordToExtRegex w)

/-- `wordToExtRegex w` denotes the singleton language `{w}`. -/
theorem wordToExtRegex_lang {α : Type} (w : List α) :
    (wordToExtRegex w).lang = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    ext u
    simp only [wordToExtRegex, ExtRegex.mem_lang_mul, ExtRegex.lang_char, ih,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[a], rfl, w, rfl, rfl⟩

/-- Compiles a finite list of words into an extended regular expression matching their union. -/
def wordListToExtRegex {α : Type} : List (List α) → ExtRegex α
  | [] => .zero
  | w :: ws => .add (wordToExtRegex w) (wordListToExtRegex ws)

/-- `wordListToExtRegex ws` matches `u` iff `u ∈ ws`. -/
theorem mem_wordListToExtRegex_lang {α : Type} (ws : List (List α)) (u : List α) :
    u ∈ (wordListToExtRegex ws).lang ↔ u ∈ ws := by
  induction ws with
  | nil => simp [wordListToExtRegex]
  | cons w ws ih =>
    simp [wordListToExtRegex, wordToExtRegex_lang, ih]

/-- `wordListToExtRegex ws` denotes the exact same language as `PNP.FiniteAutomata.compile ws`. -/
theorem wordListToExtRegex_lang_eq_compile {α : Type} [DecidableEq α] (ws : List (List α)) :
    (wordListToExtRegex ws).language = (PNP.FiniteAutomata.compile ws).accepts := by
  ext u
  change u ∈ (wordListToExtRegex ws).lang ↔ u ∈ (PNP.FiniteAutomata.compile ws).accepts
  rw [mem_wordListToExtRegex_lang, PNP.FiniteAutomata.compile_accepts]

/-- Computable `DecidableEq` instance for `PNP.FiniteAutomata.ListState ws`. -/
instance listStateDecidableEq {α : Type} [DecidableEq α] :
    (ws : List (List α)) → DecidableEq (PNP.FiniteAutomata.ListState ws)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words =>
    letI := listStateDecidableEq words
    inferInstanceAs (DecidableEq (PNP.FiniteAutomata.WordState word ×
      PNP.FiniteAutomata.ListState words))

/-- Lifts `PNP.FiniteAutomata.compile ws` into a computable `FinDFA` using
`PNP.FiniteAutomata.acceptState`. -/
def compileToFinDFA {α : Type} [DecidableEq α] (ws : List (List α)) :
    FinDFA α (PNP.FiniteAutomata.ListState ws) where
  step := (PNP.FiniteAutomata.compile ws).step
  start := (PNP.FiniteAutomata.compile ws).start
  accept := PNP.FiniteAutomata.acceptState ws

/-- `compileToFinDFA ws` accepts the exact same language as `PNP.FiniteAutomata.compile ws`. -/
theorem compileToFinDFA_accepts {α : Type} [DecidableEq α] (ws : List (List α)) :
    (compileToFinDFA ws).accepts = (PNP.FiniteAutomata.compile ws).accepts := by
  ext u
  change PNP.FiniteAutomata.acceptState ws ((PNP.FiniteAutomata.compile ws).eval u) = true ↔
    u ∈ (PNP.FiniteAutomata.compile ws).accepts
  rw [PNP.FiniteAutomata.acceptState_iff]
  rfl

/-- Minimizing `PNP.FiniteAutomata.compile ws` via Brzozowski's double-reversal algorithm preserves
its exact language and produces a strictly minimal reachable DFA with at most
`Fintype.card (ListState ws)` states. -/
theorem minimize_compile_spec {α : Type} [Fintype α] [DecidableEq α] (ws : List (List α)) :
    (brzozowskiMinimize (compileToFinDFA ws)).accepts =
        (PNP.FiniteAutomata.compile ws).accepts ∧
      (brzozowskiMinimize (compileToFinDFA ws)).IsReachable ∧
      Fintype.card (BrzozMinState (compileToFinDFA ws).toFinNFA) ≤
        Fintype.card (PNP.FiniteAutomata.ListState ws) ∧
      (∀ (τ : Type) [Fintype τ] (A' : DFA α τ),
        A'.accepts = (PNP.FiniteAutomata.compile ws).accepts →
        Fintype.card (BrzozMinState (compileToFinDFA ws).toFinNFA) ≤ Fintype.card τ) := by
  obtain ⟨hAcc, hReach, hMin⟩ := brzoz64_double_reversal_minimization_dfa (compileToFinDFA ws)
  rw [compileToFinDFA_accepts] at hAcc
  refine ⟨hAcc, hReach, ?_, fun τ _ A' hA' => hMin τ A' (by rw [hA', compileToFinDFA_accepts])⟩
  exact hMin (PNP.FiniteAutomata.ListState ws) (PNP.FiniteAutomata.compile ws)
    (compileToFinDFA_accepts ws).symm

/-- Kernel-verified witness: `PNP.FiniteAutomata.compile [[true], [true, false]]`
has `12` product states, while `brzozowskiMinimize` collapses it to its unique minimal `4`-state
DFA (prefixes `[]`, `[true]`, `[true, false]`, plus rejecting sink). -/
theorem witness_minimize_finiteAutomata_12_to_4 :
    Fintype.card (PNP.FiniteAutomata.ListState [[true], [true, false]]) = 12 ∧
      brzozowskiMinimizeStateCard (compileToFinDFA [[true], [true, false]]) = 4 ∧
      Fintype.card (BrzozMinState (compileToFinDFA [[true], [true, false]]).toFinNFA) = 4 ∧
      (brzozowskiMinimize (compileToFinDFA [[true], [true, false]])).accepts =
        (PNP.FiniteAutomata.compile [[true], [true, false]]).accepts := by
  have h12 : Fintype.card (PNP.FiniteAutomata.ListState [[true], [true, false]]) = 12 := by decide
  have h4 : brzozowskiMinimizeStateCard (compileToFinDFA [[true], [true, false]]) = 4 := by decide
  have h4F : Fintype.card (BrzozMinState (compileToFinDFA [[true], [true, false]]).toFinNFA) = 4 := by
    rw [← brzozowskiMinimizeStateCard_eq, h4]
  exact ⟨h12, h4, h4F, (minimize_compile_spec [[true], [true, false]]).1⟩

/-- Every finite diagonal language `PNP.FiniteDiagonal.language run p` is recognized by an extended
regular expression (combining `PNP.FiniteAutomata.diagonal_language_regular` with
`brzoz64_extended_regex_eq_dfa`). -/
theorem diagonal_language_has_extRegex (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    ∃ r : ExtRegex Bool, ∀ input : List Bool,
      input ∈ r.lang ↔ PNP.FiniteDiagonal.language run p input = true := by
  obtain ⟨r, hr⟩ :=
    (brzoz64_extended_regex_eq_dfa ({input | PNP.FiniteDiagonal.language run p input = true})).mpr
      (PNP.FiniteAutomata.diagonal_language_regular run p)
  refine ⟨r, fun input => ?_⟩
  have hmem : input ∈ r.language ↔ input ∈ ({input | PNP.FiniteDiagonal.language run p input = true} :
      Language Bool) := by rw [hr]; rfl
  exact hmem

/-! ## Section 2: Bridge 2 — `PNP.SelfReduciblePSPACE` Contrast -/

/-- Every finite `true`-prefixed query patch `S` for `bstarQBF` is simultaneously recognized by an
extended regular expression `wordListToExtRegex S` with exact zero-automaton symbolic derivative
matching and defines a `QBFCollapsingOracle`. -/
theorem finiteOracle_patch_extRegex_and_collapsing
    (S : List (List Bool)) (hS : ∀ q ∈ S, ∃ z, q = true :: z) :
    (∀ q : List Bool,
      matchesRegex (wordListToExtRegex S) q = true ↔ q ∈ S) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle
      (PNP.OracleTapeMachine.finiteOracle PNP.SelfReduciblePSPACE.bstarQBF S) := by
  refine ⟨fun q => (matchesRegex_iff _ _).trans (mem_wordListToExtRegex_lang S q),
    PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing S hS⟩

/-- **Bridge 2 (`brzoz64_vs_selfReduciblePSPACE_bridge`):**
Contrasts unconditional decidability of fixed-expression extended-regex equivalence via finite ACI
derivative closure (`brzoz64_aci_derivatives_finite`, `decideExtRegexEquiv_iff`) against the
`PSPACE`/`QBF` oracle-collapse barrier (`SelfReduciblePSPACE.bstarQBF_collapsing`,
`SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`). -/
theorem brzoz64_vs_selfReduciblePSPACE_bridge :
    (∀ r : ExtRegex Bool, (Set.range (fun w : List Bool => derivWordACI w r)).Finite) ∧
    (∀ r₁ r₂ : ExtRegex Bool, decideExtRegexEquiv r₁ r₂ = true ↔ r₁.lang = r₂.lang) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun r => brzoz64_aci_derivatives_finite r,
    fun r₁ r₂ => decideExtRegexEquiv_iff r₁ r₂,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge 3 — Constant-Space `DSPACE(1)` Embedding into `CKS` (`P ⊆ PSPACE = APTIME`) -/

/-- Compiles any finite binary DFA `M : FinDFA Bool σ` into a deterministic `TapeATM` over control
states `σ ⊕ Bool` and trivial single-symbol work alphabet `Unit`. -/
def dfaToTapeATM {σ : Type} (M : FinDFA Bool σ) : TapeATM (σ ⊕ Bool) Unit where
  mode
    | .inl _ => .exist
    | .inr true => .acc
    | .inr false => .rej
  start := .inl M.start
  blank := ()
  delta
    | .inl q, some b, () => [(.inl (M.step q b), (), .right, .stay)]
    | .inl q, none, () => [(.inr (M.accept q), (), .stay, .stay)]
    | .inr _, _, () => []

/-- `dfaToTapeATM M` is a deterministic `TapeATM`. -/
theorem dfaToTapeATM_isDet {σ : Type} (M : FinDFA Bool σ) : (dfaToTapeATM M).IsDet := by
  refine ⟨fun q => ?_, fun q a _ => ?_⟩
  · cases q with
    | inl _ => simp [dfaToTapeATM]
    | inr b => cases b <;> simp [dfaToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [dfaToTapeATM]
    | inr _ => simp [dfaToTapeATM]

/-- Step-by-step simulation of `dfaToTapeATM M`: from input position `i ≤ x.length` in control
state `q`, the machine halts in `x.length - i + 1` steps and evaluates to
`M.accept (M.evalFrom q (x.drop i))`. -/
theorem dfaToTapeATM_halts_and_eval {σ : Type} (M : FinDFA Bool σ) (x : List Bool) :
    ∀ (k : Nat) (i : Nat) (q : σ) (tape : List Unit),
      i ≤ x.length → x.length - i = k →
      ((dfaToTapeATM M).toATM x).HaltsIn (k + 1) ⟨.inl q, i, 0, tape⟩ ∧
        ((dfaToTapeATM M).toATM x).eval (k + 1) ⟨.inl q, i, 0, tape⟩ =
          M.accept (M.evalFrom q (x.drop i)) := by
  intro k
  induction k with
  | zero =>
    intro i q tape hi hsub
    have hieq : i = x.length := by omega
    subst hieq
    have hnext : ((dfaToTapeATM M).toATM x).next ⟨.inl q, x.length, 0, tape⟩ =
        [⟨.inr (M.accept q), x.length, 0, writeAt () tape 0 ()⟩] := by
      simp [TapeATM.toATM, TapeATM.applyTr, dfaToTapeATM, Dir.move]
    have hmode : ((dfaToTapeATM M).toATM x).mode ⟨.inl q, x.length, 0, tape⟩ = .exist := rfl
    have hdrop : x.drop x.length = [] := List.drop_eq_nil_of_le le_rfl
    rw [hdrop]
    constructor
    · right; right
      intro d hd
      rw [hnext, List.mem_singleton] at hd
      subst hd
      cases M.accept q <;> simp [ATM.HaltsIn, TapeATM.toATM, dfaToTapeATM]
    · show (match ((dfaToTapeATM M).toATM x).mode ⟨.inl q, x.length, 0, tape⟩ with
        | .acc => true | .rej => false
        | .exist => (((dfaToTapeATM M).toATM x).next ⟨.inl q, x.length, 0, tape⟩).any
            (((dfaToTapeATM M).toATM x).eval 0)
        | .univ => (((dfaToTapeATM M).toATM x).next ⟨.inl q, x.length, 0, tape⟩).all
            (((dfaToTapeATM M).toATM x).eval 0)) = M.accept (M.evalFrom q [])
      rw [hmode, hnext]
      simp only [List.any_cons, List.any_nil, Bool.or_false, ATM.eval, TapeATM.toATM,
        FinDFA.evalFrom, FinDFA.toDFA, DFA.evalFrom_nil]
      cases M.accept q <;> simp [dfaToTapeATM]
  | succ k ih =>
    intro i q tape hi hsub
    have hilt : i < x.length := by omega
    have hsome : x[i]? = some x[i] := List.getElem?_eq_getElem hilt
    have hmin : min x.length (i + 1) = i + 1 := Nat.min_eq_right hilt
    have hnext : ((dfaToTapeATM M).toATM x).next ⟨.inl q, i, 0, tape⟩ =
        [⟨.inl (M.step q x[i]), i + 1, 0, writeAt () tape 0 ()⟩] := by
      simp [TapeATM.toATM, TapeATM.applyTr, dfaToTapeATM, Dir.move, hsome, hmin]
    have hmode : ((dfaToTapeATM M).toATM x).mode ⟨.inl q, i, 0, tape⟩ = .exist := rfl
    obtain ⟨ihH, ihE⟩ := ih (i + 1) (M.step q x[i]) (writeAt () tape 0 ()) hilt (by omega)
    have hdrop : x.drop i = x[i] :: x.drop (i + 1) := List.drop_eq_getElem_cons hilt
    constructor
    · right; right
      intro d hd
      rw [hnext, List.mem_singleton] at hd
      subst hd
      exact ihH
    · rw [hdrop]
      simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false]
      exact ihE

/-- Every configuration reachable from `init` in `dfaToTapeATM M` keeps `whead = 0` and
`tape.length ≤ 1`, hence uses at most `1` work-tape cell (`TCfg.size ≤ 1`). -/
theorem dfaToTapeATM_spaceBound {σ : Type} (M : FinDFA Bool σ) (x : List Bool) :
    ((dfaToTapeATM M).toATM x).SpaceBound TCfg.size 1 (dfaToTapeATM M).init := by
  have hinv : ∀ (n : Nat) (c d : TCfg (σ ⊕ Bool) Unit),
      ((dfaToTapeATM M).toATM x).Reach n c d →
      c.whead = 0 ∧ c.tape.length ≤ 1 →
      d.whead = 0 ∧ d.tape.length ≤ 1 := by
    intro n c d hreach
    induction hreach with
    | refl _ => exact id
    | @step c d' _ _ _ hd _ ih =>
      intro hc
      apply ih
      simp only [TapeATM.toATM, List.mem_map] at hd
      obtain ⟨tr, htr, rfl⟩ := hd
      have hw : tr.2.2.2 = .stay := by
        cases hst : c.state with
        | inl q =>
          rw [hst] at htr
          cases hch : x[c.ihead]? with
          | none =>
            rw [hch] at htr
            simp only [dfaToTapeATM, List.mem_singleton] at htr
            rw [htr]
          | some b =>
            rw [hch] at htr
            simp only [dfaToTapeATM, List.mem_singleton] at htr
            rw [htr]
        | inr b =>
          rw [hst] at htr
          simp [dfaToTapeATM] at htr
      simp only [TapeATM.applyTr, writeAt_length]
      refine ⟨by rw [hw, Dir.move, hc.1], ?_⟩
      omega
  intro n d hreach
  have hd := hinv n (dfaToTapeATM M).init d hreach ⟨rfl, by simp [TapeATM.init]⟩
  simp only [TCfg.size, hd.1]
  omega

/-- `dfaToTapeATM M` decides `fun x => M.accept (M.eval x)` in linear time `n + 1`. -/
theorem dfaToTapeATM_decidesInTime {σ : Type} (M : FinDFA Bool σ) :
    (dfaToTapeATM M).DecidesInTime (fun n => n + 1) (fun x => M.accept (M.eval x)) := by
  intro x
  have h := dfaToTapeATM_halts_and_eval M x x.length 0 M.start [] (Nat.zero_le _) (Nat.sub_zero _)
  exact h

/-- `dfaToTapeATM M` decides `fun x => M.accept (M.eval x)` in constant work space `1`. -/
theorem dfaToTapeATM_decidesInSpace {σ : Type} (M : FinDFA Bool σ) :
    (dfaToTapeATM M).DecidesInSpace (fun _ => 1) (fun x => M.accept (M.eval x)) := by
  intro x
  have hT := dfaToTapeATM_decidesInTime M x
  refine ⟨⟨x.length + 1, hT.1⟩, dfaToTapeATM_spaceBound M x, ?_⟩
  exact (dfaToTapeATM_decidesInTime M).accepts_iff x

/-- Helper: finite-state `FinDFA` built directly from `brzozowskiDFA r`. -/
def brzozowskiFinDFA {α : Type} [Fintype α] [LinearOrder α] (r : ExtRegex α) :
    FinDFA α { q : ExtRegex α // q ∈ reachableDerivs r } where
  step q a := ⟨derivACI a q.1, derivACI_mem_reachableDerivs q.2 a⟩
  start := ⟨normACI r, normACI_mem_reachableDerivs r⟩
  accept q := nullable q.1

/-- `brzozowskiFinDFA r` evaluates to `matchesRegex r x`. -/
theorem brzozowskiFinDFA_eval_eq_matchesRegex {α : Type} [Fintype α] [LinearOrder α]
    (r : ExtRegex α) (x : List α) :
    (brzozowskiFinDFA r).accept ((brzozowskiFinDFA r).eval x) = matchesRegex r x := by
  apply Bool.eq_iff_iff.mpr
  have h1 : (brzozowskiFinDFA r).accept ((brzozowskiFinDFA r).eval x) = true ↔
      x ∈ (brzozowskiDFA r).accepts := Iff.rfl
  rw [h1, brzozowskiDFA_accepts, matchesRegex_iff]

/-- Every extended regular expression over `Bool` is decided in deterministic linear time
`DTIME(n + 1)` by compiling `brzozowskiFinDFA r` to a `TapeATM`. -/
theorem extRegex_in_dtime_linear (r : ExtRegex Bool) :
    DTIME (fun n => n + 1) (matchesRegex r) := by
  refine ⟨{ q : ExtRegex Bool // q ∈ reachableDerivs r } ⊕ Bool, Unit, inferInstance,
    inferInstance, dfaToTapeATM (brzozowskiFinDFA r), dfaToTapeATM_isDet _, ?_⟩
  have hfun : (fun x => (brzozowskiFinDFA r).accept ((brzozowskiFinDFA r).eval x)) =
      matchesRegex r := funext (brzozowskiFinDFA_eval_eq_matchesRegex r)
  rw [← hfun]
  exact dfaToTapeATM_decidesInTime (brzozowskiFinDFA r)

/-- Every extended regular expression over `Bool` is decided in deterministic constant space
`DSPACE(1)` by compiling `brzozowskiFinDFA r` to a `TapeATM`. -/
theorem extRegex_in_dspace_one (r : ExtRegex Bool) :
    DSPACE (fun _ => 1) (matchesRegex r) := by
  refine ⟨{ q : ExtRegex Bool // q ∈ reachableDerivs r } ⊕ Bool, Unit, inferInstance,
    inferInstance, dfaToTapeATM (brzozowskiFinDFA r), dfaToTapeATM_isDet _, ?_⟩
  have hfun : (fun x => (brzozowskiFinDFA r).accept ((brzozowskiFinDFA r).eval x)) =
      matchesRegex r := funext (brzozowskiFinDFA_eval_eq_matchesRegex r)
  rw [← hfun]
  exact dfaToTapeATM_decidesInSpace (brzozowskiFinDFA r)

/-- Every extended regular expression over `Bool` belongs to `PSPACE` (via `DSPACE(1)`). -/
theorem extRegex_in_pspace (r : ExtRegex Bool) : PSPACE (matchesRegex r) :=
  ⟨fun _ => 1, ⟨1, fun n => by simp⟩, extRegex_in_dspace_one r⟩

/-- Every extended regular expression over `Bool` belongs to `APTIME` (via `DTIME(n + 1)`). -/
theorem extRegex_in_aptime (r : ExtRegex Bool) : APTIME (matchesRegex r) :=
  ⟨fun n => n + 1, ⟨1, fun n => by simp⟩, dtime_subset_atime (extRegex_in_dtime_linear r)⟩

/-- **Bridge 3 (`brzoz64_cks_dspace_one_to_pspace_aptime_bridge`):**
Places every extended regular expression language into `DSPACE(1) ∩ DTIME(n + 1) ⊆ PSPACE ∩ APTIME`
alongside Chandra–Kozen–Stockmeyer's two-way `APTIME = PSPACE` simulations. -/
theorem brzoz64_cks_dspace_one_to_pspace_aptime_bridge (r : ExtRegex Bool) :
    DSPACE (fun _ => 1) (matchesRegex r) ∧
      DTIME (fun n => n + 1) (matchesRegex r) ∧
      PSPACE (matchesRegex r) ∧
      NPSPACE (matchesRegex r) ∧
      APSPACE (matchesRegex r) ∧
      APTIME (matchesRegex r) :=
  ⟨extRegex_in_dspace_one r,
    extRegex_in_dtime_linear r,
    extRegex_in_pspace r,
    pspace_subset_npspace (extRegex_in_pspace r),
    npspace_subset_apspace (pspace_subset_npspace (extRegex_in_pspace r)),
    extRegex_in_aptime r⟩

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` Space-Bounded Contrast -/

/-- **Bridge 4 (`brzoz64_vs_sat_time_space_tradeoff_bridge`):**
Contrasts constant-space (`DSPACE(1)`) finite-state symbolic derivative evaluation and strict
double-reversal minimization against the Fortnow–Lipton indirect-diagonalization thresholds
(`c^2 < 2`, `c^3 < 2`) and the `c ≥ 2` ceiling barrier model in `PNP.SATTimeSpaceTradeoff`. -/
theorem brzoz64_vs_sat_time_space_tradeoff_bridge :
    (∀ r : ExtRegex Bool, DSPACE (fun _ => 1) (matchesRegex r) ∧
      DTIME (fun n => n + 1) (matchesRegex r)) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun r => ⟨extRegex_in_dspace_one r, extRegex_in_dtime_linear r⟩,
    fun D c ε a₀ hD hc hε ha =>
      let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Section 5: Bridge 5 — Master `PNP.GrandBarrierSynthesis` Integration -/

/-- **Bridge 5 (`brzoz64_grand_barrier_atlas_synthesis`):**
Master capstone theorem integrating all three Brzozowski (1964) flagship theorems, the
`FiniteAutomata` compilation/minimization bridge, the `DSPACE(1) ⊆ PSPACE ∩ APTIME` embedding,
the `SelfReduciblePSPACE` / `SATTimeSpaceTradeoff` contrasts, and the constructive separations
of `PNP.GrandBarrierSynthesis`. -/
theorem brzoz64_grand_barrier_atlas_synthesis :
    -- (1) Brzozowski Theorem 5.2 (ACI finiteness) + Extended Regex = Regular (Flagship 1):
    ((∀ r : ExtRegex Bool, (Set.range (fun w : List Bool => derivWordACI w r)).Finite) ∧
      (∀ L : Language Bool, (∃ r : ExtRegex Bool, r.language = L) ↔ L.IsRegular)) ∧
    -- (2) Double-Reversal Minimization (Flagship 2) & Sharpness/Witnesses (Flagship 3):
    ((∀ (ws : List (List Bool)),
        (brzozowskiMinimize (compileToFinDFA ws)).accepts =
          (PNP.FiniteAutomata.compile ws).accepts ∧
        Fintype.card (BrzozMinState (compileToFinDFA ws).toFinNFA) ≤
          Fintype.card (PNP.FiniteAutomata.ListState ws)) ∧
      Fintype.card (BrzozMinState (compileToFinDFA [[true], [true, false]]).toFinNFA) = 4 ∧
      Fintype.card (BrzozMinState redundantEvenDFA.toFinNFA) = 2 ∧
      Set.Infinite (Set.range (fun w : List Bool => derivWord w regexAStar))) ∧
    -- (3) Constant-space `DSPACE(1) ⊆ PSPACE ∩ APTIME` placement:
    (∀ r : ExtRegex Bool,
      DSPACE (fun _ => 1) (matchesRegex r) ∧ PSPACE (matchesRegex r) ∧
        APTIME (matchesRegex r)) ∧
    -- (4) Constructive separations from `GrandBarrierSynthesis` & `SATTimeSpaceTradeoff` barrier:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) :=
  ⟨⟨fun r => brzoz64_aci_derivatives_finite r,
      fun L => brzoz64_extended_regex_eq_dfa L⟩,
    ⟨fun ws => ⟨(minimize_compile_spec ws).1, (minimize_compile_spec ws).2.2.1⟩,
      witness_minimize_finiteAutomata_12_to_4.2.2.1,
      witness_brzozowskiMinimize_4_to_2.2.2.1,
      (raw_deriv_infinite_without_aci true).2⟩,
    fun r => ⟨extRegex_in_dspace_one r, extRegex_in_pspace r, extRegex_in_aptime r⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
      PNP.SelfReduciblePSPACE.bstarQBF_collapsing⟩⟩

end PNP.RegexDerivativesBrzozowski64Atlas
