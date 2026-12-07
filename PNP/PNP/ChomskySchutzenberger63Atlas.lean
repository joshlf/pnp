/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CS63ChomskySchutzenbergerTheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Chomsky–Schützenberger (1963) Cross-Module Complexity Atlas

This module connects the Chomsky–Schützenberger (1963) formalization
(`PNP.CS63DyckAndCFGCore`, `PNP.CS63ParseTreeBracketEncodingCore`, and
`PNP.CS63ChomskySchutzenbergerTheorem`) across five live complexity-theoretic bridges in `PNP/`:

1. **Compiled Finite-Word DFAs inside `Dyck_k ∩ R` (`PNP.FiniteAutomata`):**
   Compiles arbitrary finite bracket-word lists via `PNP.FiniteAutomata.compile` into concrete
   regular filters inside `DyckLang k ⊓ R`, builds explicit product DFAs combining
   `treeFilterDFA C` with compiled finite lists (`dfaInter`), and proves that intersecting any
   context-free language over `Bool` with `PNP.FiniteDiagonal.language run p` remains context-free
   and admits a Chomsky–Schützenberger erasing-homomorphism representation.
2. **Computable CYK & Dyck-Filter Decidability vs. `PSPACE`-Complete `QBF`
   (`PNP.SelfReduciblePSPACE`):**
   Constructs an executable bottom-up CYK span recognizer `cykSpan` / `cykDecide` for any
   `CNFGrammar T N` with soundness and completeness (`cykDecide_eq_true_iff`), alongside an
   executable decider `dyckFilterDecide` for `DyckLang k ⊓ M.accepts`, and contrasts uniform
   context-free decidability against `PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct` and
   `PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`.
3. **Alternating Logarithmic-Space Recognition of CNF Grammars
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Constructs an explicit alternating configuration-graph machine `cnfATM C w` over
   `PNP.CKSAlternatingTMCore.ATM` whose configurations record substring endpoints and nonterminals,
   proving exact equivalence with `Generates C.nonemptyCFG` (`cnfATM_eval_iff`), halting depth
   `2 * len` (`cnfATM_haltsIn`), and logarithmic configuration bit-width
   `3 * Nat.size w.length + 1` (`cnfATM_space_bound`), bridging `LogCFL ⊆ ALOGSPACE = P` into
   `alogspace_p_simulations`, `cvpATM_eval`, and `sigma_in_dspace`.
4. **Linear Pushdown Stack-Space Bounds vs. Time–Space Tradeoff Ceilings
   (`PNP.SATTimeSpaceTradeoff`):**
   Proves that deterministic stack reduction `dyckRun` maintains stack height `≤ u.length ≤
   w.length` across every prefix `u` of `w` (`dyckRun_stack_length_le`,
   `dyckReduce_prefix_space_bound`), contrasting linear-space deterministic pushdown recognition of
   `Dyck_k ∩ R` with Fortnow–Lipton midpoint alternation and the indirect-diagonalization ceiling
   (`one_round_c_squared_lt_two`, `two_round_c_cubed_lt_two`, `indirect_diag_ceiling_barrier`,
   `indirect_diag_barrier_model`).
5. **Master Barrier Atlas Integration (`PNP.GrandBarrierSynthesis`):**
   Assembles the Chomsky–Schützenberger representation theorem, universal `Dyck_2` reduction,
   sharpness separations (`Dyck_1` non-regularity and `CFL ∩ CFL ⊄ CFL`), alternating log-space
   recognition, and `PNP.GrandBarrierSynthesis` unconditional separations into
   `chomsky_schutzenberger_63_atlas_master`.

## Prior Art and Scope Notes

- **Prior formalizations:** Formalizations of context-free grammars and Chomsky Normal Form exist
  in Lean 4 (`cslib-frontier`'s `ContextFreeGrammar.lean`, `ChomskyNormalForm.lean`, and
  `DeterministicContextFree.lean`) and in Isabelle/HOL (Isabelle AFP `Context_Free_Grammar`). This
  development builds a self-contained Chomsky–Schützenberger pipeline tailored to the Mathlib
  `DFA` / `Language.IsRegular` interface and the complexity modules in `PNP/`.
- **Scope boundary:** Noam Chomsky and Marcel P. Schützenberger, *The Algebraic Theory of
  Context-Free Languages* (in *Computer Programming and Formal Systems*, North-Holland, 1963,
  pp. 118–161, `doi:10.1016/s0049-237x(08)72023-8`), also develops the algebraic theory of formal
  power series (rational vs. algebraic formal power series and generating functions of unambiguous
  context-free languages). That formal-power-series companion theory is outside the scope of the
  `CFL = h(Dyck_k ∩ REG)` representation and complexity bridges formalized here.
-/

namespace PNP.ChomskySchutzenberger63Atlas

open PNP.CS63DyckAndCFGCore
open PNP.CS63ParseTreeBracketEncodingCore
open PNP.CS63ChomskySchutzenbergerTheorem

/-! ## Section 1: Bridge 1 — Compiled Finite-Word DFAs (`PNP.FiniteAutomata`) -/

/-- Product intersection of two deterministic finite automata over the same alphabet `α`. -/
def dfaInter {α Q₁ Q₂ : Type} (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) : DFA α (Q₁ × Q₂) where
  step q a := (M₁.step q.1 a, M₂.step q.2 a)
  start := (M₁.start, M₂.start)
  accept := {q | q.1 ∈ M₁.accept ∧ q.2 ∈ M₂.accept}

/-- Evaluating `dfaInter M₁ M₂` from `(q₁, q₂)` runs both component automata in lockstep. -/
theorem dfaInter_evalFrom {α Q₁ Q₂ : Type} (M₁ : DFA α Q₁) (M₂ : DFA α Q₂)
    (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    (dfaInter M₁ M₂).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]
    exact ih (M₁.step q₁ a) (M₂.step q₂ a)

/-- `dfaInter M₁ M₂` accepts exactly the intersection `M₁.accepts ⊓ M₂.accepts`. -/
theorem dfaInter_accepts {α Q₁ Q₂ : Type} (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    (dfaInter M₁ M₂).accepts = M₁.accepts ⊓ M₂.accepts := by
  ext w
  change (dfaInter M₁ M₂).evalFrom (M₁.start, M₂.start) w ∈ (dfaInter M₁ M₂).accept ↔
    w ∈ M₁.accepts ∧ w ∈ M₂.accepts
  rw [dfaInter_evalFrom]
  rfl

/-- Executable decider for `DyckLang k ⊓ (PNP.FiniteAutomata.compile words).accepts`. -/
def decideDyckAndCompiled (k : ℕ) (words : List (List (Bracket k))) (u : List (Bracket k)) :
    Bool :=
  decide (dyckReduce u = some []) && PNP.FiniteAutomata.decideWord words u

/-- `decideDyckAndCompiled` accepts `u` iff `u` is balanced in `DyckLang k` and accepted by
`PNP.FiniteAutomata.compile words`. -/
theorem decideDyckAndCompiled_iff (k : ℕ) (words : List (List (Bracket k)))
    (u : List (Bracket k)) :
    decideDyckAndCompiled k words u = true ↔
      u ∈ DyckLang k ⊓ (PNP.FiniteAutomata.compile words).accepts := by
  rw [Language.mem_inf, PNP.FiniteAutomata.compile_accepts]
  simp only [decideDyckAndCompiled, Bool.and_eq_true, decide_eq_true_eq,
    PNP.FiniteAutomata.decideWord_iff, DyckLang, dyck_grammar_iff_stack]
  rfl

/-- Every homomorphic image of `DyckLang k` intersected with a `PNP.FiniteAutomata.compile` DFA is
context-free. -/
theorem hom_dyck_inter_compiled_isCFL {T : Type} (k : ℕ) (words : List (List (Bracket k)))
    (h : Bracket k → List T) :
    IsCFL (homWord h '' (DyckLang k ⊓ (PNP.FiniteAutomata.compile words).accepts)) := by
  have hreg : (PNP.FiniteAutomata.compile words).accepts.IsRegular :=
    ⟨PNP.FiniteAutomata.ListState words, inferInstance, PNP.FiniteAutomata.compile words, rfl⟩
  exact cs63_hom_dyck_inter_reg_isCFL k hreg h

/-- Product DFA intersecting a grammar's local parse-tree filter `treeFilterDFA C` with an explicit
compiled finite bracket-word list from `PNP.FiniteAutomata.compile`. -/
def treeFilterInterCompiled {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (words : List (List (Bracket (bracketCount C)))) :
    DFA (Bracket (bracketCount C))
      (TreeFilterState C × PNP.FiniteAutomata.ListState words) :=
  dfaInter (treeFilterDFA C) (PNP.FiniteAutomata.compile words)

/-- `DyckLang ⊓ (treeFilterInterCompiled C words).accepts` accepts exactly the valid parse-tree
bracket encodings (plus optional empty word) that belong to `words`. -/
theorem dyck_inter_treeFilterInterCompiled_iff {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (words : List (List (Bracket (bracketCount C))))
    (u : List (Bracket (bracketCount C))) :
    u ∈ DyckLang (bracketCount C) ⊓ (treeFilterInterCompiled C words).accepts ↔
      ((u = [] ∧ C.acceptsEmpty = true) ∨ ∃ t : CNFParseTree C C.start, u = bracketWord t) ∧
        u ∈ words := by
  rw [treeFilterInterCompiled, dfaInter_accepts]
  have h1 :
      u ∈ DyckLang (bracketCount C) ⊓ ((treeFilterDFA C).accepts ⊓
        (PNP.FiniteAutomata.compile words).accepts) ↔
      u ∈ DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts ∧
        u ∈ (PNP.FiniteAutomata.compile words).accepts := by
    simp only [Language.mem_inf, and_assoc]
  rw [h1, cs63_dyck_inter_reg_iff_parse_tree C u, PNP.FiniteAutomata.compile_accepts]

/-- **Bridge 1 (`cfl_inter_finite_diagonal_isCFL`):** Intersecting any context-free language over
`Bool` with `PNP.FiniteDiagonal.language run p` (which is regular via
`PNP.FiniteAutomata.diagonal_language_regular`) yields a context-free language with a
Chomsky–Schützenberger erasing-homomorphism representation. -/
theorem cfl_inter_finite_diagonal_isCFL (L : Language Bool) (hL : IsCFL L)
    (run : PNP.FiniteDiagonal.Runs) (p : ℕ) :
    let D : Language Bool := {input | PNP.FiniteDiagonal.language run p input = true}
    IsCFL (L ⊓ D) ∧
      ∃ (k : ℕ) (R : Language (Bracket k)) (h : Bracket k → List Bool),
        R.IsRegular ∧ IsErasingHom h ∧ L ⊓ D = homWord h '' (DyckLang k ⊓ R) := by
  intro D
  have hD : D.IsRegular := PNP.FiniteAutomata.diagonal_language_regular run p
  have hCFL : IsCFL (L ⊓ D) := cs63_cfl_inter_reg hL hD
  exact ⟨hCFL, (cs63_chomsky_schutzenberger_representation (L ⊓ D)).mp hCFL⟩

/-! ## Section 2: Bridge 2 — Computable CYK Recognition vs. `PSPACE`-Complete `QBF` -/

/-- Slice helper: `((w.drop i).take len)` splits cleanly at any `0 < k < len`. -/
private theorem drop_take_split {T : Type} (w : List T) (i k len : ℕ) (hk : k ≤ len) :
    (w.drop i).take len = (w.drop i).take k ++ (w.drop (i + k)).take (len - k) := by
  have hsub : len = k + (len - k) := by omega
  conv_lhs => rw [hsub]
  rw [List.take_add, List.drop_drop]

/-- Length of `(w.drop i).take len` when `i + len ≤ w.length`. -/
private theorem drop_take_length {T : Type} (w : List T) (i len : ℕ) (h : i + len ≤ w.length) :
    ((w.drop i).take len).length = len := by
  rw [List.length_take, List.length_drop]
  omega

/-- Single-element slice `(w.drop i).take 1 = [a]` when `w[i]? = some a`. -/
private theorem drop_take_one_eq_of_getElem? {T : Type} {w : List T} {i : ℕ} {a : T}
    (h : w[i]? = some a) : (w.drop i).take 1 = [a] := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, hget]

/-- Executable bottom-up CYK span recognizer for a `CNFGrammar T N`: checks whether nonterminal
`A` generates the length-`len` substring of `w` starting at index `i`. -/
def cykSpan {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) : ℕ → ℕ → N → Bool
  | 0, _, _ => false
  | 1, i, A =>
    match w[i]? with
    | some a => C.termRules.any (fun r => decide (r.1 = A ∧ r.2 = a))
    | none => false
  | len + 2, i, A =>
    (List.finRange (len + 1)).any fun j =>
      let k := j.val + 1
      C.binRules.any fun r =>
        decide (r.1 = A) &&
          cykSpan C w k i r.2.1 &&
          cykSpan C w (len + 2 - k) (i + k) r.2.2
termination_by len _ _ => len
decreasing_by all_goals (have := j.isLt; omega)

/-- Soundness and completeness of `cykSpan` against `Generates C.nonemptyCFG`. -/
theorem cykSpan_eq_true_iff {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) :
    ∀ (len i : ℕ) (A : N),
      cykSpan C w len i A = true ↔
        0 < len ∧ i + len ≤ w.length ∧ Generates C.nonemptyCFG A ((w.drop i).take len) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro i A
    match len with
    | 0 =>
      simp [cykSpan]
    | 1 =>
      simp only [cykSpan]
      rcases hget : w[i]? with _ | a
      · have hge : w.length ≤ i := List.getElem?_eq_none_iff.mp hget
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ hle
        omega
      · obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
        have hslice : (w.drop i).take 1 = [a] := drop_take_one_eq_of_getElem? hget
        rw [hslice, generates_nonemptyCFG_iff_parseTree]
        simp only [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨X, b⟩, hmem, rfl, rfl⟩
          refine ⟨Nat.zero_lt_one, by omega, ?_⟩
          obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem hmem
          let r : Fin C.termRules.length := ⟨idx, hidx⟩
          have h1 : (C.termRules[r.val]'r.isLt).1 = X := congrArg Prod.fst hidxEq
          have h2 : (C.termRules[r.val]'r.isLt).2 = b := congrArg Prod.snd hidxEq
          refine ⟨h1 ▸ CNFParseTree.leaf r, ?_⟩
          cases h1
          simp [CNFParseTree.yield, h2]
        · rintro ⟨_, _, t, ht⟩
          cases t with
          | leaf r =>
            have ha : (C.termRules[r.val]'r.isLt).2 = a := List.cons.inj ht |>.1
            exact ⟨C.termRules[r.val]'r.isLt, List.getElem_mem r.isLt, rfl, ha⟩
          | branch r tL tR =>
            have hL := List.length_pos_iff_ne_nil.mpr tL.yield_ne_nil
            have hR := List.length_pos_iff_ne_nil.mpr tR.yield_ne_nil
            have hlen := congrArg List.length ht
            simp only [CNFParseTree.yield, List.length_append, List.length_singleton] at hlen
            omega
    | len + 2 =>
      simp only [cykSpan, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨j, ⟨X, B, D⟩, hbin, ⟨rfl, hL⟩, hR⟩
        have hj := j.isLt
        have hkLt : j.val + 1 < len + 2 := by omega
        have hrLt : len + 2 - (j.val + 1) < len + 2 := by omega
        obtain ⟨_, hiL, hgL⟩ := (ih (j.val + 1) hkLt i B).mp hL
        obtain ⟨_, hiR, hgR⟩ := (ih (len + 2 - (j.val + 1)) hrLt (i + (j.val + 1)) D).mp hR
        refine ⟨by omega, by omega, ?_⟩
        rw [drop_take_split w i (j.val + 1) (len + 2) (by omega)]
        refine Generates.rule ?_ (gen_pair_nonterm_iff.mpr ⟨_, _, rfl, hgL, hgR⟩)
        simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
        exact Or.inl ⟨(X, B, D), hbin, rfl⟩
      · rintro ⟨_, hbound, hgen⟩
        obtain ⟨t, ht⟩ := (generates_nonemptyCFG_iff_parseTree C A _).mp hgen
        cases t with
        | leaf r =>
          have hlen := congrArg List.length ht
          rw [drop_take_length w i (len + 2) hbound] at hlen
          simp [CNFParseTree.yield] at hlen
        | branch r tL tR =>
          have hlenEq : tL.yield.length + tR.yield.length = len + 2 := by
            have hlen := congrArg List.length ht
            rw [drop_take_length w i (len + 2) hbound] at hlen
            simpa [CNFParseTree.yield] using hlen
          have hLpos : 0 < tL.yield.length := List.length_pos_iff_ne_nil.mpr tL.yield_ne_nil
          have hRpos : 0 < tR.yield.length := List.length_pos_iff_ne_nil.mpr tR.yield_ne_nil
          let k := tL.yield.length
          have hk1 : 1 ≤ k := hLpos
          have hkLt : k < len + 2 := by omega
          have hsplit : tL.yield ++ tR.yield =
              (w.drop i).take k ++ (w.drop (i + k)).take (len + 2 - k) := by
            simpa [CNFParseTree.yield] using
              ht.trans (drop_take_split w i k (len + 2) (by omega))
          have hlenL : tL.yield.length = ((w.drop i).take k).length := by
            rw [drop_take_length w i k (by omega)]
          obtain ⟨hEqL, hEqR⟩ := List.append_inj hsplit hlenL
          refine ⟨⟨k - 1, by omega⟩, C.binRules[r.val]'r.isLt, List.getElem_mem r.isLt,
            ⟨rfl, ?_⟩, ?_⟩
          · dsimp only
            rw [show k - 1 + 1 = k by omega]
            exact (ih k hkLt i _).mpr ⟨hLpos, by omega, hEqL ▸ tL.generates_yield⟩
          · dsimp only
            rw [show k - 1 + 1 = k by omega]
            exact (ih (len + 2 - k) (by omega) (i + k) _).mpr
              ⟨by omega, by omega, hEqR ▸ tR.generates_yield⟩

/-- Executable CYK membership decider for any start-separated `CNFGrammar T N`. -/
def cykDecide {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) : Bool :=
  if w = [] then C.acceptsEmpty else cykSpan C w w.length 0 C.start

/-- Soundness and completeness of `cykDecide` for every start-separated `CNFGrammar`. -/
theorem cykDecide_eq_true_iff {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (hsep : C.StartSeparated) (w : List T) :
    cykDecide C w = true ↔ w ∈ C.toCFG.lang := by
  rw [mem_lang_iff_generates, C.generates_toCFG_iff_nonempty hsep]
  cases w with
  | nil =>
    simp only [cykDecide, ↓reduceIte]
    exact ⟨fun h => Or.inr ⟨rfl, trivial, h⟩,
      fun h => h.elim (fun hg => False.elim (C.nonemptyCFG_generates_ne_nil hg rfl))
        (fun ⟨_, _, hacc⟩ => hacc)⟩
  | cons a w =>
    have hne : a :: w ≠ [] := List.cons_ne_nil a w
    simp only [cykDecide, hne, ↓reduceIte]
    rw [cykSpan_eq_true_iff]
    have htake : ((a :: w).drop 0).take (a :: w).length = a :: w := by
      rw [List.drop_zero, List.take_length]
    rw [htake]
    exact ⟨fun ⟨_, _, hg⟩ => Or.inl hg,
      fun h => h.elim (fun hg => ⟨by simp, by simp, hg⟩)
        (fun ⟨_, hfalse, _⟩ => False.elim hfalse)⟩

/-- Executable linear-pass decider for `DyckLang k ⊓ M.accepts` given a Boolean acceptance test. -/
def dyckFilterDecide {Q : Type} (k : ℕ) (M : DFA (Bracket k) Q) (acc : Q → Bool)
    (u : List (Bracket k)) : Bool :=
  decide (dyckReduce u = some []) && acc (M.eval u)

/-- `dyckFilterDecide` decides `DyckLang k ⊓ M.accepts` whenever `acc` decides `M.accept`. -/
theorem dyckFilterDecide_iff {Q : Type} (k : ℕ) (M : DFA (Bracket k) Q) (acc : Q → Bool)
    (hacc : ∀ q, acc q = true ↔ q ∈ M.accept) (u : List (Bracket k)) :
    dyckFilterDecide k M acc u = true ↔ u ∈ DyckLang k ⊓ M.accepts := by
  rw [Language.mem_inf]
  simp only [dyckFilterDecide, Bool.and_eq_true, decide_eq_true_eq, hacc, DyckLang,
    dyck_grammar_iff_stack]
  rfl

/-- **Bridge 2 (`cs63_cfl_decidability_vs_qbf_pspace`):** Uniform computable decidability of every
start-separated CNF grammar (`cykDecide`) and every `Dyck_k ∩ L(treeFilterDFA C)` filter,
contrasted against `PNP.SelfReduciblePSPACE`'s Bellman local-test equivalence and uniform
`QBF`-collapsing oracle refutation. -/
theorem cs63_cfl_decidability_vs_qbf_pspace :
    (∀ {T N : Type} [DecidableEq T] [DecidableEq N] (C : CNFGrammar T N),
      C.StartSeparated → ∀ w : List T, cykDecide C w = true ↔ w ∈ C.toCFG.lang) ∧
    (∀ {T N : Type} [DecidableEq T] [DecidableEq N] (C : CNFGrammar T N)
      (u : List (Bracket (bracketCount C))),
      dyckFilterDecide (bracketCount C) (treeFilterDFA C) (treeFilterAcceptBool C) u = true ↔
        u ∈ DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts) ∧
    (∀ r : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest r qs f = true) ↔
        ∀ qs f, r qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (¬∃ e : ℕ, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun C hsep w => cykDecide_eq_true_iff C hsep w,
    fun C u => dyckFilterDecide_iff (bracketCount C) (treeFilterDFA C) (treeFilterAcceptBool C)
      (treeFilterAcceptBool_iff C) u,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge 3 — Alternating Log-Space Recognition (`PNP.CKSAPTimeEqPSPACETheorem`) -/

open PNP.CKSAlternatingTMCore

/-- Configurations of the alternating logarithmic-space CNF recognizer `cnfATM`:
- `goal i len A` existentially claims that nonterminal `A` derives `w[i .. i + len)`,
- `split i len k B D` universally verifies both subgoals `(i, k, B)` and `(i + k, len - k, D)`. -/
inductive CNFATMCfg (N : Type) where
  | goal (i len : ℕ) (A : N)
  | split (i len k : ℕ) (B D : N)
  deriving DecidableEq

/-- Logarithmic configuration bit-size measure for `CNFATMCfg`: stores only the binary indices
`(i, len)` or `(i, len, k)` plus `O(1)` control bits for the finite nonterminal alphabet. -/
def CNFATMCfg.size {N : Type} : CNFATMCfg N → ℕ
  | .goal i len _ => Nat.size i + Nat.size len + 1
  | .split i len k _ _ => Nat.size i + Nat.size len + Nat.size k + 1

/-- Successor list for an existential `goal i (len + 2) A` configuration in `cnfATM`. -/
def cnfATMSplits {T N : Type} [DecidableEq N] (C : CNFGrammar T N) (i len : ℕ) (A : N) :
    List (CNFATMCfg N) :=
  (List.range (len + 1)).flatMap fun j =>
    (C.binRules.filter fun r => decide (r.1 = A)).map fun r =>
      CNFATMCfg.split i (len + 2) (j + 1) r.2.1 r.2.2

/-- Explicit alternating configuration-graph machine recognizing a `CNFGrammar T N` on input `w`.
Existential configurations guess a binary rule and split point; universal configurations branch
to check the left and right sub-derivations simultaneously in `O(log |w|)` configuration space. -/
def cnfATM {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) : ATM (CNFATMCfg N) where
  mode
    | .goal _ 0 _ => .rej
    | .goal i 1 A =>
      match w[i]? with
      | some a => if C.termRules.any (fun r => decide (r.1 = A ∧ r.2 = a)) then .acc else .rej
      | none => .rej
    | .goal _ (_ + 2) _ => .exist
    | .split _ _ _ _ _ => .univ
  next
    | .goal _ 0 _ => []
    | .goal _ 1 _ => []
    | .goal i (len + 2) A => cnfATMSplits C i len A
    | .split i len k B D => [.goal i k B, .goal (i + k) (len - k) D]

/-- Membership characterization for `cnfATMSplits`. -/
private theorem mem_cnfATMSplits_iff {T N : Type} [DecidableEq N]
    (C : CNFGrammar T N) (i len : ℕ) (A : N) (d : CNFATMCfg N) :
    d ∈ cnfATMSplits C i len A ↔
      ∃ j < len + 1, ∃ B D : N, (A, B, D) ∈ C.binRules ∧
        d = CNFATMCfg.split i (len + 2) (j + 1) B D := by
  simp only [cnfATMSplits, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, ⟨X, B, D⟩, ⟨hbin, rfl⟩, rfl⟩
    exact ⟨j, hj, B, D, hbin, rfl⟩
  · rintro ⟨j, hj, B, D, hbin, rfl⟩
    exact ⟨j, hj, (A, B, D), ⟨hbin, rfl⟩, rfl⟩

/-- **Exact alternation correctness (`cnfATM_eval_iff`):** At every depth `t ≥ 2 * len`,
`(cnfATM C w).eval t (.goal i len A) = true` iff `cykSpan C w len i A = true` (equivalently
`0 < len ∧ i + len ≤ w.length ∧ Generates C.nonemptyCFG A ((w.drop i).take len)`). -/
theorem cnfATM_eval_iff {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) :
    ∀ (len i : ℕ) (A : N) (t : ℕ), 2 * len ≤ t →
      ((cnfATM C w).eval t (.goal i len A) = true ↔
        0 < len ∧ i + len ≤ w.length ∧ Generates C.nonemptyCFG A ((w.drop i).take len)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro i A t ht
    rw [← cykSpan_eq_true_iff C w len i A]
    match len with
    | 0 =>
      rw [ATM.eval_rej t (rfl : (cnfATM C w).mode (.goal i 0 A) = .rej)]
      simp [cykSpan]
    | 1 =>
      simp only [cykSpan]
      rcases hget : w[i]? with _ | a
      · have hmode : (cnfATM C w).mode (.goal i 1 A) = .rej := by simp only [cnfATM, hget]
        rw [ATM.eval_rej t hmode]
      · by_cases hmem : C.termRules.any (fun r => decide (r.1 = A ∧ r.2 = a)) = true
        · have hmode : (cnfATM C w).mode (.goal i 1 A) = .acc := by
            simp only [cnfATM, hget, hmem, ↓reduceIte]
          rw [ATM.eval_acc t hmode]
          simp only [hmem]
        · have hfalse : C.termRules.any (fun r => decide (r.1 = A ∧ r.2 = a)) = false :=
            Bool.eq_false_iff.mpr hmem
          have hmode : (cnfATM C w).mode (.goal i 1 A) = .rej := by
            simp only [cnfATM, hget, hfalse, Bool.false_eq_true, ↓reduceIte]
          rw [ATM.eval_rej t hmode]
          simp only [hfalse]
    | len + 2 =>
      obtain ⟨t₁, rfl⟩ : ∃ t₁, t = t₁ + 1 := ⟨t - 1, by omega⟩
      obtain ⟨t₂, rfl⟩ : ∃ t₂, t₁ = t₂ + 1 := ⟨t₁ - 1, by omega⟩
      have hmodeG : (cnfATM C w).mode (.goal i (len + 2) A) = .exist := rfl
      have hnextG : (cnfATM C w).next (.goal i (len + 2) A) = cnfATMSplits C i len A := rfl
      rw [ATM.eval_succ_exist (t₂ + 1) hmodeG, hnextG]
      simp only [mem_cnfATMSplits_iff, cykSpan, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨j, hj, B, D, hbin, rfl⟩, hsp⟩
        have hmodeS : (cnfATM C w).mode (.split i (len + 2) (j + 1) B D) = .univ := rfl
        have hall := (ATM.eval_succ_univ t₂ hmodeS).mp hsp
        have hL := hall (.goal i (j + 1) B) (by simp [cnfATM])
        have hR := hall (.goal (i + (j + 1)) (len + 2 - (j + 1)) D) (by simp [cnfATM])
        have hL' : cykSpan C w (j + 1) i B = true :=
          (cykSpan_eq_true_iff C w (j + 1) i B).mpr
            ((ih (j + 1) (by omega) i B t₂ (by omega)).mp hL)
        have hR' : cykSpan C w (len + 2 - (j + 1)) (i + (j + 1)) D = true :=
          (cykSpan_eq_true_iff C w (len + 2 - (j + 1)) (i + (j + 1)) D).mpr
            ((ih (len + 2 - (j + 1)) (by omega) (i + (j + 1)) D t₂ (by omega)).mp hR)
        exact ⟨⟨j, hj⟩, (A, B, D), hbin, ⟨rfl, hL'⟩, hR'⟩
      · rintro ⟨j, ⟨X, B, D⟩, hbin, ⟨rfl, hL'⟩, hR'⟩
        refine ⟨.split i (len + 2) (j.val + 1) B D, ⟨j.val, j.isLt, B, D, hbin, rfl⟩, ?_⟩
        have hmodeS : (cnfATM C w).mode (.split i (len + 2) (j.val + 1) B D) = .univ := rfl
        rw [ATM.eval_succ_univ t₂ hmodeS]
        intro d hd
        simp only [cnfATM, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl
        · exact (ih (j.val + 1) (by have := j.isLt; omega) i B t₂
            (by have := j.isLt; omega)).mpr
            ((cykSpan_eq_true_iff C w (j.val + 1) i B).mp hL')
        · exact (ih (len + 2 - (j.val + 1)) (by have := j.isLt; omega) (i + (j.val + 1)) D t₂
            (by have := j.isLt; omega)).mpr
            ((cykSpan_eq_true_iff C w (len + 2 - (j.val + 1)) (i + (j.val + 1)) D).mp hR')

/-- **Halting bound (`cnfATM_haltsIn`):** Every computation path from `.goal i len A` halts within
`2 * len` alternating transitions. -/
theorem cnfATM_haltsIn {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) :
    ∀ (len i : ℕ) (A : N), (cnfATM C w).HaltsIn (2 * len) (.goal i len A) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro i A
    match len with
    | 0 =>
      exact Or.inr rfl
    | 1 =>
      simp only [ATM.HaltsIn]
      rcases hget : w[i]? with _ | a
      · exact Or.inr (Or.inl (by simp only [cnfATM, hget]))
      · by_cases hmem : C.termRules.any (fun r => decide (r.1 = A ∧ r.2 = a)) = true
        · exact Or.inl (by simp only [cnfATM, hget, hmem, ↓reduceIte])
        · have hf : C.termRules.any (fun r => decide (r.1 = A ∧ r.2 = a)) = false :=
            Bool.eq_false_iff.mpr hmem
          exact Or.inr (Or.inl (by simp only [cnfATM, hget, hf, Bool.false_eq_true, ↓reduceIte]))
    | len + 2 =>
      rw [show 2 * (len + 2) = (2 * len + 2) + 1 + 1 by omega]
      refine Or.inr (Or.inr fun d hd => ?_)
      obtain ⟨j, hj, B, D, _, rfl⟩ := (mem_cnfATMSplits_iff C i len A d).mp hd
      refine Or.inr (Or.inr fun e he => ?_)
      simp only [cnfATM, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact (cnfATM C w).haltsIn_mono_le (by omega) (ih (j + 1) (by omega) i B)
      · exact (cnfATM C w).haltsIn_mono_le (by omega)
          (ih (len + 2 - (j + 1)) (by omega) (i + (j + 1)) D)

/-- Invariant bounding all coordinates of a `CNFATMCfg` by an input length `n`. -/
private def cfgBounded {N : Type} (n : ℕ) : CNFATMCfg N → Prop
  | .goal i len _ => i + len ≤ n
  | .split i len k _ _ => i + len ≤ n ∧ k ≤ len

/-- Every transition of `cnfATM C w` preserves `cfgBounded n`. -/
private theorem cnfATM_step_bounded {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) (n : ℕ) {c d : CNFATMCfg N}
    (hc : cfgBounded n c) (hd : d ∈ (cnfATM C w).next c) : cfgBounded n d := by
  cases c with
  | goal i len A =>
    match len with
    | 0 => simp [cnfATM] at hd
    | 1 => simp [cnfATM] at hd
    | len + 2 =>
      obtain ⟨j, hj, B, D, _, rfl⟩ := (mem_cnfATMSplits_iff C i len A d).mp hd
      exact ⟨hc, by omega⟩
  | split i len k B D =>
    simp only [cnfATM, List.mem_cons, List.mem_nil_iff, or_false] at hd
    obtain ⟨hsum, hk⟩ := hc
    rcases hd with rfl | rfl
    · dsimp only [cfgBounded]; omega
    · dsimp only [cfgBounded]; omega

/-- **`LogCFL ⊆ ALOGSPACE` space bound (`cnfATM_space_bound`):** Starting from
`.goal 0 w.length C.start`, every reachable configuration of `cnfATM C w` has coordinate indices
at most `w.length`, hence configuration bit-size at most `3 * Nat.size w.length + 1 = O(log |w|)`. -/
theorem cnfATM_space_bound {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (w : List T) :
    (cnfATM C w).SpaceBound CNFATMCfg.size (3 * Nat.size w.length + 1)
      (.goal 0 w.length C.start) := by
  have hreach : ∀ {m : ℕ} {c d : CNFATMCfg N},
      (cnfATM C w).Reach m c d → cfgBounded w.length c → cfgBounded w.length d := by
    intro m c d hr
    induction hr with
    | refl => exact id
    | step _ hd _ ih => exact fun hc => ih (cnfATM_step_bounded C w w.length hc hd)
  intro m d hr
  have hbd := hreach hr (by simp [cfgBounded])
  cases d with
  | goal i len A =>
    dsimp only [cfgBounded] at hbd
    have hi : Nat.size i ≤ Nat.size w.length := Nat.size_le_size (by omega)
    have hl : Nat.size len ≤ Nat.size w.length := Nat.size_le_size (by omega)
    dsimp only [CNFATMCfg.size]
    omega
  | split i len k B D =>
    dsimp only [cfgBounded] at hbd
    have hi : Nat.size i ≤ Nat.size w.length := Nat.size_le_size (by omega)
    have hl : Nat.size len ≤ Nat.size w.length := Nat.size_le_size (by omega)
    have hk : Nat.size k ≤ Nat.size w.length := Nat.size_le_size (by omega)
    dsimp only [CNFATMCfg.size]
    omega

/-- Full-word alternating log-space acceptance equivalence for nonempty strings in any
start-separated `CNFGrammar T N`. -/
theorem cnfATM_accepts_nonempty_iff {T N : Type} [DecidableEq T] [DecidableEq N]
    (C : CNFGrammar T N) (hsep : C.StartSeparated) {w : List T} (hne : w ≠ []) :
    (cnfATM C w).AcceptsSp CNFATMCfg.size (3 * Nat.size w.length + 1)
        (.goal 0 w.length C.start) ↔
      w ∈ C.toCFG.lang := by
  rw [ATM.acceptsSp_iff_of_spaceBound (cnfATM_space_bound C w),
    (cnfATM C w).accepts_iff_eval_of_haltsIn (cnfATM_haltsIn C w w.length 0 C.start),
    cnfATM_eval_iff C w w.length 0 C.start (2 * w.length) (le_refl _)]
  simp only [Nat.zero_add, List.drop_zero, List.take_length, List.length_pos_iff_ne_nil.mpr hne,
    le_refl, true_and]
  rw [mem_lang_iff_generates, C.generates_toCFG_iff_nonempty hsep]
  exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, hnil, _⟩ => False.elim (hne hnil))⟩

/-- **Bridge 3 (`cs63_logcfl_cks_bridge`):** Places every Chomsky–Schützenberger context-free
language explicitly into alternating logarithmic space (`cnfATM_accepts_nonempty_iff` +
`cnfATM_space_bound`) alongside `PNP.CKSAPTimeEqPSPACETheorem`'s `ALOGSPACE = P` simulations,
`CVP ∈ ALOGSPACE`, and `Σ_k ⊆ APTIME ⊆ PSPACE`. -/
theorem cs63_logcfl_cks_bridge :
    (∀ {T : Type} [DecidableEq T] (L : Language T), IsCFL L →
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (C : CNFGrammar T N),
        C.StartSeparated ∧ C.toCFG.lang = L ∧
        ∀ w : List T, w ≠ [] →
          ((cnfATM C w).AcceptsSp CNFATMCfg.size (3 * Nat.size w.length + 1)
              (.goal 0 w.length C.start) ↔ w ∈ L) ∧
          (cnfATM C w).SpaceBound CNFATMCfg.size (3 * Nat.size w.length + 1)
            (.goal 0 w.length C.start)) ∧
    (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs →
      ∀ (g : ℕ), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, b) =
          (PNP.CKSAPTimeEqPSPACETheorem.cval gs g == b)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  refine ⟨?_, PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩
  intro T _ L hL
  obtain ⟨N0, hFin0, hDec0, G, rfl⟩ := hL
  obtain ⟨N, hFinN, hDecN, C, hsep, _, hlang⟩ := cfg_to_cnf G
  refine ⟨N, hFinN, hDecN, C, hsep, hlang, fun w hne => ?_⟩
  rw [← hlang]
  exact ⟨cnfATM_accepts_nonempty_iff C hsep hne, cnfATM_space_bound C w⟩

/-! ## Section 4: Bridge 4 — Linear Pushdown Stack Space vs. `PNP.SATTimeSpaceTradeoff` -/

/-- A single deterministic Dyck pushdown transition `dyckStep` increases the stack height by at
most `1`. -/
theorem dyckStep_stack_length_le {k : ℕ} (s s' : List (Fin k)) (b : Bracket k)
    (h : dyckStep (some s) b = some s') : s'.length ≤ s.length + 1 := by
  cases b with
  | inl i =>
    simp only [dyckStep, Option.some.injEq] at h
    subst h
    simp
  | inr i =>
    cases s with
    | nil => simp [dyckStep] at h
    | cons j rest =>
      simp only [dyckStep] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [List.length_cons]
        omega
      · cases h

/-- After reading any word `u` from initial stack `s`, any surviving stack `s'` of `dyckRun` has
height at most `s.length + u.length`. -/
theorem dyckRun_stack_length_le {k : ℕ} :
    ∀ (u : List (Bracket k)) (s s' : List (Fin k)),
      dyckRun (some s) u = some s' → s'.length ≤ s.length + u.length
  | [], s, s', h => by
    simp only [dyckRun, List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  | b :: u, s, s', h => by
    simp only [dyckRun, List.foldl_cons] at h
    cases hstep : dyckStep (some s) b with
    | none =>
      rw [hstep, foldl_dyckStep_none] at h
      cases h
    | some sm =>
      rw [hstep] at h
      have h1 := dyckStep_stack_length_le s sm b hstep
      have h2 := dyckRun_stack_length_le u sm s' h
      simp only [List.length_cons]
      omega

/-- **Linear deterministic pushdown stack-space bound (`dyckReduce_prefix_space_bound`):**
Along every prefix `u` of an input `w = u ++ v`, `dyckRun (some []) u` either rejects immediately
or maintains a stack of height `≤ u.length ≤ w.length` (`O(n)` deterministic stack space), and a
balanced word `w ∈ DyckLang k` never rejects on any prefix while staying within stack height
`≤ w.length`. -/
theorem dyckReduce_prefix_space_bound {k : ℕ} (w : List (Bracket k)) :
    (∀ u v : List (Bracket k), w = u ++ v → ∀ s : List (Fin k),
      dyckRun (some []) u = some s → s.length ≤ u.length ∧ s.length ≤ w.length) ∧
    (w ∈ DyckLang k → ∀ u v : List (Bracket k), w = u ++ v →
      ∃ s : List (Fin k), dyckRun (some []) u = some s ∧ s.length ≤ w.length) := by
  have hpref : ∀ u v : List (Bracket k), w = u ++ v → ∀ s : List (Fin k),
      dyckRun (some []) u = some s → s.length ≤ u.length ∧ s.length ≤ w.length := by
    intro u v hw s hs
    have h1 := dyckRun_stack_length_le u [] s hs
    simp only [List.length_nil, Nat.zero_add] at h1
    have hlen : u.length ≤ w.length := by
      rw [hw, List.length_append]
      omega
    exact ⟨h1, le_trans h1 hlen⟩
  refine ⟨hpref, fun hw u v hsplit => ?_⟩
  have hred : dyckReduce w = some [] := (dyck_grammar_iff_stack w).mp hw
  unfold dyckReduce at hred
  rw [hsplit, dyckRun_append] at hred
  cases hu : dyckRun (some []) u with
  | none =>
    rw [hu, dyckRun_none] at hred
    cases hred
  | some s =>
    exact ⟨s, rfl, (hpref u v hsplit s hu).2⟩

/-- **Bridge 4 (`cs63_dyck_linear_space_vs_sat_tradeoff`):** Contrasts the explicit `O(n)`
single-pass deterministic stack-space bound for `Dyck_k` (`dyckReduce_prefix_space_bound`) with
`PNP.SATTimeSpaceTradeoff`'s one-round (`c^2 < 2`) and two-round (`c^3 < 2`) Fortnow–Lipton
indirect-diagonalization lower bounds and the `c = 2` ceiling barrier model. -/
theorem cs63_dyck_linear_space_vs_sat_tradeoff :
    (∀ (k : ℕ) (w : List (Bracket k)), w ∈ DyckLang k →
      ∀ u v : List (Bracket k), w = u ++ v →
        ∃ s : List (Fin k), dyckRun (some []) u = some s ∧ s.length ≤ w.length) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun _ w hw => (dyckReduce_prefix_space_bound w).2 hw,
   fun {_} sys hD1 {_} hc hsat hc2 =>
     PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD1 hc hsat hc2,
   fun {_} sys hD1 {_} hc hsat hc3 =>
     PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Section 5: Bridge 5 — Master Atlas Integration (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`chomsky_schutzenberger_63_atlas_master`):** Unified master synthesis combining:
1. The Chomsky–Schützenberger (1963) representation theorem `IsCFL L ↔ ∃ k R h, R.IsRegular ∧
   IsErasingHom h ∧ L = homWord h '' (DyckLang k ⊓ R)`,
2. The universal `Dyck_2` binary-bracket reduction for every context-free language,
3. Sharpness contrasts (`Dyck_1` non-regularity, even binary palindromes via `Dyck_2`, and
   `CFL ∩ CFL ⊄ CFL` via `{ a^n b^n c^n }`),
4. Computable CYK recognition, alternating logarithmic-space recognition (`cnfATM`), linear
   pushdown stack-space bounds (`dyckReduce_prefix_space_bound`), and closure under intersection
   with `PNP.FiniteDiagonal.language`,
5. Unconditional separations from `PNP.GrandBarrierSynthesis`
   (`unconditional_constructive_separations_choice_free` and
   `unconditional_proved_separations_and_conservativity_panorama`). -/
theorem chomsky_schutzenberger_63_atlas_master
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Chomsky–Schützenberger (1963) Representation Theorem:
    (∀ {T : Type} [DecidableEq T] (L : Language T),
      IsCFL L ↔
        ∃ (k : ℕ) (R : Language (Bracket k)) (h : Bracket k → List T),
          R.IsRegular ∧ IsErasingHom h ∧ L = homWord h '' (DyckLang k ⊓ R)) ∧
    -- (2) Universal `Dyck_2` Binary-Bracket Reduction:
    (∀ {T : Type} [DecidableEq T] (L : Language T), IsCFL L →
      ∃ (k : ℕ) (R : Language (Bracket k)) (R' : Language (Bracket 2)) (h : Bracket k → List T),
        R.IsRegular ∧ R'.IsRegular ∧ IsErasingHom h ∧
        L = homWord h '' (encodeKTo2 k ⁻¹' DyckLang 2 ⊓ R) ∧
        (∀ w : List T, w ∈ L ↔
          ∃ u ∈ DyckLang 2 ⊓ R', (decode2ToK k u).map (homWord h) = some w)) ∧
    -- (3) Sharpness Contrasts (`Dyck_1` non-regularity, palindromes, `CFL ∩ CFL ⊄ CFL`):
    (¬(DyckLang 1).IsRegular ∧
      EvenPalindromes = homWord palHom '' (DyckLang 2 ⊓ palFilterDFA.accepts) ∧
      IsCFL EvenPalindromes ∧
      ∃ L₁ L₂ : Language (Fin 3), IsCFL L₁ ∧ IsCFL L₂ ∧ ¬IsCFL (L₁ ⊓ L₂)) ∧
    -- (4) Alternating Log-Space Recognition + `PNP.FiniteAutomata` Diagonal-Regular Closure:
    ((∀ {T N : Type} [DecidableEq T] [DecidableEq N] (C : CNFGrammar T N),
        C.StartSeparated → ∀ w : List T, w ≠ [] →
          ((cnfATM C w).AcceptsSp CNFATMCfg.size (3 * Nat.size w.length + 1)
              (.goal 0 w.length C.start) ↔ w ∈ C.toCFG.lang)) ∧
      (∀ (L : Language Bool), IsCFL L → ∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
        IsCFL (L ⊓ {input | PNP.FiniteDiagonal.language run p input = true}))) ∧
    -- (5) `PNP.GrandBarrierSynthesis` Unconditional Separations & Conservativity Panorama:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬∃ e : ℕ, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : ℕ, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  have hsharp := cs63_sharpness_and_concrete_witnesses
  have hgrand := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  refine ⟨fun L => cs63_chomsky_schutzenberger_representation L,
    fun _ hL => cs63_universal_dyck2_reduction hL,
    ⟨hsharp.1, hsharp.2.1, evenPalindromes_isCFL, hsharp.2.2.1⟩,
    ⟨fun C hsep w hne => cnfATM_accepts_nonempty_iff C hsep hne,
      fun L hL run p => (cfl_inter_finite_diagonal_isCFL L hL run p).1⟩,
    ⟨hgrand.1.1.1, hgrand.2.2.2.2.2⟩⟩

end PNP.ChomskySchutzenberger63Atlas
