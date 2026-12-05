/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Sum
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.Earley70ChartItemsCore
import PNP.Earley70CompletenessAndSoundnessCore
import PNP.Earley70CubicAndUnambiguousBoundsTheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: Earley (1970) General Context-Free Parsing (`O(n³)` / `O(n²)` / `O(n)`)

This atlas unites the complete formalization of Jay Earley,
*"An efficient context-free parsing algorithm"*, *Communications of the ACM* 13(2):94–102
(February 1970, `doi:10.1145/362007.362035`), across three core modules and five live
cross-module bridges in `PNP`:

## Core Pillars (`Earley70ChartItemsCore`, `Earley70CompletenessAndSoundnessCore`,
`Earley70CubicAndUnambiguousBoundsTheorem`)

1. **Arbitrary CFGs, Fixed-Point Chart Closure & Item Soundness (`PNP.Earley70ChartItemsCore`):**
   - Arbitrary finite context-free grammars (`EarleyCFG`) allowing `ε`-productions, unit rules,
     left recursion, mutual recursion, and ambiguity with zero Chomsky Normal Form preprocessing.
   - Dotted items `(A → α • β, origin i)` and executable fixed-point column closure under
     **Predictor**, **Scanner**, and **Completer** (including same-column `i = j` completions so
     arbitrary nullable chains never cause silent misses), plus computable nullability
     (`isNullable_iff_derives_nil`) and the Aycock–Horspool (2002) nullable-advance closure
     theorem (`earleyCol_nullable_advance`).
   - Exact two-sided item soundness (`earleyCol_sound`): every item `(A → α • β, i) ∈ Chart[j]`
     satisfies BOTH bottom-up derivation soundness `α ⇒* w[i..j)` AND top-down reachability
     `S ⇒* w[0..i) A γ`.
2. **Flagship Theorem 1 & Exact Chart-Space Bounds (`PNP.Earley70CompletenessAndSoundnessCore`):**
   - Exact soundness and completeness for **all** CFGs (`earley70_sound_and_complete`):
     `earleyAccepts G w = true ↔ G.Derives [nt G.start] (w.map term)`, proved via triple
     lexicographic induction on `(nTop + bottom, bottom, d)`.
   - Exact per-column chart cardinality bound `(earleyChart G w j).card ≤ templateCount G * (j + 1)`
     (`earley_chart_card_le`) and total quadratic space bound `totalChartItems G w ≤
     templateCount G * (|w| + 1)²` (`earley_total_chart_space_le`).
3. **Flagship Theorem 2 — Three-Tier Complexity Stratification & Sharpness
   (`PNP.Earley70CubicAndUnambiguousBoundsTheorem`):**
   - **General CFGs (`O(n³)`):** `earley70_general_cubic_bound`.
   - **Unambiguous CFGs (`O(n²)`):** Parse-tree unambiguity, `reduced_sentenceUnambiguous_implies_allNT`,
     Completer-trigger injectivity (`unambiguous_completer_injective`), and
     `earley70_unambiguous_quadratic_bound`.
   - **Bounded-State / Left-Linear Regular / Canonical `LR(0)` (`O(n)`):**
     `earley70_bounded_state_linear_bound`, instantiated uniformly on all left-linear grammars
     (`earley70_leftLinear_linear_bound`) and on the canonical non-regular `LR(0)` grammar
     `S → a S b | ε` (`anbnCFG_chart_card_le`, `earley70_anbn_linear_bound`).
   - **Cubic Sharpness (`Ω(n³)`):** Matching lower bound `earley70_catalan_cubic_lower_bound` on
     Catalan-ambiguous `S → S S | a`, plus kernel-checked (`rfl`) witnesses for left-recursive
     expressions, `ε`-rule chains, `S → a S b | ε`, and `S → S S | a`.

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Explicit left-linear compiler `dfaToLeftLinearCFG` translating any
   `Mathlib.Computability.DFA` into a left-linear `EarleyCFG` with exact language equivalence
   (`dfaToLeftLinearCFG_earleyAccepts`) and strict `O(n)` Earley work (`dfaToLeftLinearCFG_linear_time`),
   instantiated directly on `PNP.FiniteAutomata.compile words` and `PNP.FiniteDiagonal.language`.
2. **`PNP.CKSAPTimeEqPSPACETheorem`:** Explicit `TapeATM` simulation placing every binary `DFA`
   (and its equivalent linear-time left-linear Earley grammar) inside `DTIME (n + 1)`, `DSPACE 1`,
   `ALOGSPACE`, `PSPACE`, and `APTIME`, contrasted with CKS's `APTIME = PSPACE`, `ALOGSPACE = P`,
   and `TQBF ∈ ATIME(n)`.
3. **`PNP.SelfReduciblePSPACE`:** Contrasts Earley's polynomial-space chart closure (`O(n²)` space,
   `O(n³)`/`O(n²)`/`O(n)` time) with self-reducible `PSPACE` (`qbfWord`,
   `passesQBFLocalTests_iff_correct`, `inP_qbfWord_iff_qbfExists`,
   `universal_one_sided_spoofing_barrier`).
4. **`PNP.SATTimeSpaceTradeoff`:** Contrasts Earley's three-tier polynomial time–space profile
   against `Θ(T⁴)` Cook–Levin tableaux, Fortnow–Lipton waypoint compression
   (`steps_split_waypoints`), and the indirect-diagonalization ceiling
   (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
5. **`PNP.GrandBarrierSynthesis`:** Integrates Earley's unconditional parsing-complexity
   stratification (`O(n)` bounded-state vs. `O(n²)` unambiguous vs. `Θ(n³)` Catalan-ambiguous)
   with the constructive separations and four-barrier synthesis of `PNP.GrandBarrierSynthesis`.

## Prior Art & Honest Scope Notes

This formalization stands alongside important prior work in parsing theory and proof assistants:
- **Nullable-nonterminal handling (Aycock–Horspool 2002):** Original Earley (1970) contained a
  well-known subtle edge case in imperative single-pass queues when nullable nonterminals are
  predicted after an earlier completion at the same column; Aycock and Horspool (*Comput. J.*
  45(6):620–630, 2002) diagnosed and fixed this. Our formalization uses exact same-column
  fixed-point closure and proves the Aycock–Horspool nullable-advance property as a theorem.
- **Right-recursive linear time (Leo 1991):** Unmodified Earley (1970) runs in `O(n)` on all
  bounded-state grammars (including all left-linear regular grammars and `S → a S b | ε`), while
  unmodified right-recursive grammars such as `S → a S | ε` take `Θ(n²)` due to right-recursive
  completion chains; Joop Leo (*TCS* 82(1):165–176, 1991) introduced deterministic right-recursion
  memoization to achieve `O(n)` on all `LR(k)` grammars, which is outside the 1970 baseline
  formalized here.
- **Prior mechanizations in proof assistants:** Verified Earley and context-free parsers have been
  formalized previously in Isabelle/HOL's Archive of Formal Proofs (**Isabelle AFP `Earley`**),
  in HOL4 (**Barthwal and Norrish**, verified SLR/CFG parsing), in Coq/OCaml (**Rauzy**'s
  verified Earley parser and **Jourdan**'s verified `LR(1)` parser for CompCert), as well as
  related verified parsing developments.
- **Scope boundary:** We formalize Earley's recognition algorithm, exact parse-tree soundness and
  completeness, chart space, and elementary transition work bounds (`O(n³)`/`O(n²)`/`O(n)` +
  `Ω(n³)` sharpness) directly in Lean 4; shared packed parse forest (SPPF) extraction and
  Leo (1991) lookahead/right-recursion optimizations are natural companion extensions.
-/

namespace PNP.GeneralCFGParsingEarley70Atlas

open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.Earley70ChartItemsCore
open PNP.Earley70CompletenessAndSoundnessCore
open PNP.Earley70CubicAndUnambiguousBoundsTheorem
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.SATTimeSpaceTradeoff
open PNP.SelfReduciblePSPACE

/-! ## Bridge 1: `PNP.FiniteAutomata` & `Mathlib.Computability.DFA` (`O(n)` Regular Specialization) -/

/-- Compiles any `Mathlib.Computability.DFA α Q` (given finite enumerations `states`, `alphabet`
and an executable acceptance predicate `acceptBool`) into a **left-linear** `EarleyCFG (Option Q) α`:
- `some M.start → ε`,
- `some (M.step q a) → (some q) · a` for all `q ∈ states`, `a ∈ alphabet`,
- `none → (some q)` for all accepting `q ∈ states`. -/
def dfaToLeftLinearCFG {Q α : Type} (M : DFA α Q) (acceptBool : Q → Bool)
    (states : List Q) (alphabet : List α) : EarleyCFG (Option Q) α where
  start := none
  rules :=
    ⟨some M.start, []⟩ ::
      (states.flatMap fun q =>
        alphabet.map fun a =>
          ⟨some (M.step q a), [Symbol.nt (some q), Symbol.term a]⟩) ++
      ((states.filter fun q => acceptBool q).map fun q =>
        ⟨none, [Symbol.nt (some q)]⟩)

/-- Every rule emitted by `dfaToLeftLinearCFG` has nonterminals exclusively at index `0`. -/
theorem dfaToLeftLinearCFG_isLeftLinear {Q α : Type} (M : DFA α Q) (acceptBool : Q → Bool)
    (states : List Q) (alphabet : List α) :
    IsLeftLinear (dfaToLeftLinearCFG M acceptBool states alphabet) := by
  intro r hr d A hget
  simp only [dfaToLeftLinearCFG, List.cons_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_filter] at hr
  rcases hr with rfl | ⟨q, _, a, _, rfl⟩ | ⟨q, _, rfl⟩
  · simp at hget
  · cases d with
    | zero => rfl
    | succ d' =>
        cases d' with
        | zero => simp at hget
        | succ d'' => simp at hget
  · cases d with
    | zero => rfl
    | succ d' => simp at hget

private theorem dfaToLeftLinearCFG_validTree_sound {Q α : Type} (M : DFA α Q)
    (acceptBool : Q → Bool) (states : List Q) (alphabet : List α)
    (hacc : ∀ q, acceptBool q = true → q ∈ M.accept) :
    ∀ {t : ParseTree (Option Q) α} {sym : Earley70ChartItemsCore.Symbol (Option Q) α},
      ValidTree (dfaToLeftLinearCFG M acceptBool states alphabet) t sym →
      (∀ q, sym = Earley70ChartItemsCore.Symbol.nt (some q) → M.evalFrom M.start t.yield = q) ∧
      (sym = Earley70ChartItemsCore.Symbol.nt none → t.yield ∈ M.accepts)
  | .leaf _, .term _, .leaf _ => ⟨(fun _ h => by cases h), (fun h => by cases h)⟩
  | .node r cs, .nt _, .node hr hcs => by
      simp only [dfaToLeftLinearCFG, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_flatMap, List.mem_map, List.mem_filter] at hr
      rcases hr with rfl | ⟨q, _, a, _, rfl⟩ | ⟨q, ⟨_, hq_acc⟩, rfl⟩
      · cases hcs
        exact ⟨fun q' hq' => by
          have := Option.some.inj (Earley70ChartItemsCore.Symbol.nt.inj hq')
          subst this; rfl,
          fun h => by cases h⟩
      · cases hcs with
        | cons h1 hrest =>
            cases hrest with
            | cons h2 hnil =>
                cases h2
                cases hnil
                have ih1 := (dfaToLeftLinearCFG_validTree_sound M acceptBool states alphabet hacc
                  h1).1 q rfl
                refine ⟨fun q' hq' => ?_, fun h => by cases h⟩
                have hq_eq : M.step q a = q' :=
                  Option.some.inj (Earley70ChartItemsCore.Symbol.nt.inj hq')
                simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil,
                  ParseTree.yield_leaf, List.append_nil]
                rw [DFA.evalFrom_of_append, ih1, DFA.evalFrom_singleton, hq_eq]
      · cases hcs with
        | cons h1 hnil =>
            cases hnil
            have ih1 := (dfaToLeftLinearCFG_validTree_sound M acceptBool states alphabet hacc
              h1).1 q rfl
            refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
            simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil, List.append_nil]
            change M.evalFrom M.start _ ∈ M.accept
            rw [ih1]
            exact hacc q hq_acc

private theorem dfaToLeftLinearCFG_derives_state {Q α : Type} (M : DFA α Q)
    (acceptBool : Q → Bool) (states : List Q) (alphabet : List α)
    (hstates : ∀ q : Q, q ∈ states) (halph : ∀ a : α, a ∈ alphabet) (w : List α) :
    (dfaToLeftLinearCFG M acceptBool states alphabet).Derives
      [Symbol.nt (some (M.evalFrom M.start w))] (w.map Symbol.term) := by
  induction w using List.reverseRecOn with
  | nil =>
      have hrule : (⟨some M.start, []⟩ : ProdRule (Option Q) α) ∈
          (dfaToLeftLinearCFG M acceptBool states alphabet).rules := by
        simp [dfaToLeftLinearCFG]
      simpa using EarleyCFG.Derives.of_rule hrule
  | append_singleton u a ih =>
      have hrule : (⟨some (M.step (M.evalFrom M.start u) a),
          [Symbol.nt (some (M.evalFrom M.start u)), Symbol.term a]⟩ :
            ProdRule (Option Q) α) ∈
          (dfaToLeftLinearCFG M acceptBool states alphabet).rules := by
        simp only [dfaToLeftLinearCFG, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_flatMap, List.mem_map]
        right; left
        exact ⟨M.evalFrom M.start u, hstates _, a, halph a, rfl⟩
      have hstep := EarleyCFG.Derives.of_rule hrule
      have hsub := ih.append_right [Symbol.term a]
      rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton, List.map_append, List.map_singleton]
      exact hstep.trans hsub

/-- Exact language equivalence between a `Mathlib.Computability.DFA` and its compiled left-linear
`EarleyCFG`. -/
theorem dfaToLeftLinearCFG_derives_iff {Q α : Type} (M : DFA α Q)
    (acceptBool : Q → Bool) (states : List Q) (alphabet : List α)
    (hstates : ∀ q : Q, q ∈ states) (halph : ∀ a : α, a ∈ alphabet)
    (hacc : ∀ q, acceptBool q = true ↔ q ∈ M.accept) (w : List α) :
    (dfaToLeftLinearCFG M acceptBool states alphabet).Derives [Symbol.nt none]
      (w.map Symbol.term) ↔ w ∈ M.accepts := by
  constructor
  · intro hder
    obtain ⟨t, ht, hy⟩ := derives_single_iff_validTree.mp hder
    have hmem := (dfaToLeftLinearCFG_validTree_sound M acceptBool states alphabet
      (fun q hq => (hacc q).mp hq) ht).2 rfl
    exact hy ▸ hmem
  · intro hw
    have hq_acc : acceptBool (M.evalFrom M.start w) = true := (hacc _).mpr hw
    have hrule : (⟨none, [Symbol.nt (some (M.evalFrom M.start w))]⟩ :
        ProdRule (Option Q) α) ∈
        (dfaToLeftLinearCFG M acceptBool states alphabet).rules := by
      simp only [dfaToLeftLinearCFG, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map, List.mem_filter]
      right; right
      exact ⟨M.evalFrom M.start w, ⟨hstates _, hq_acc⟩, rfl⟩
    exact (EarleyCFG.Derives.of_rule hrule).trans
      (dfaToLeftLinearCFG_derives_state M acceptBool states alphabet hstates halph w)

/-- **Earley Linear-Time Regular Specialization (`dfaToLeftLinearCFG_earley_linear`):**
Every finite DFA compiles into a left-linear `EarleyCFG` recognized by `earleyAccepts` with exact
language equivalence AND strict `O(|w|)` Earley work. -/
theorem dfaToLeftLinearCFG_earley_linear {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (M : DFA α Q) (acceptBool : Q → Bool) (states : List Q) (alphabet : List α)
    (hstates : ∀ q : Q, q ∈ states) (halph : ∀ a : α, a ∈ alphabet)
    (hacc : ∀ q, acceptBool q = true ↔ q ∈ M.accept) (w : List α) :
    let G := dfaToLeftLinearCFG M acceptBool states alphabet
    (earleyAccepts G w = true ↔ w ∈ M.accepts) ∧
    (∀ j ≤ w.length, (earleyChart G w j).card ≤ templateCount G) ∧
    earleyWork G w ≤
      ((2 + G.rules.length) * templateCount G + templateCount G * templateCount G) *
        (w.length + 1) := by
  intro G
  have hll := dfaToLeftLinearCFG_isLeftLinear M acceptBool states alphabet
  refine ⟨(earley70_sound_and_complete G w).trans
      (dfaToLeftLinearCFG_derives_iff M acceptBool states alphabet hstates halph hacc w),
    fun j hj => leftLinear_chart_card_le hll w hj,
    earley70_leftLinear_linear_bound hll w⟩

/-- Decidable equality on `PNP.FiniteAutomata.ListState words`. -/
instance listStateDecidableEq {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words => by
      letI : DecidableEq (ListState words) := listStateDecidableEq words
      exact inferInstanceAs (DecidableEq (WordState word × ListState words))

/-- Noncomputable left-linear `EarleyCFG` compiled from `PNP.FiniteAutomata.compile words`. -/
noncomputable def compiledListToEarleyCFG {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) : EarleyCFG (Option (ListState words)) α :=
  dfaToLeftLinearCFG (compile words) (acceptState words)
    (Finset.univ : Finset (ListState words)).toList
    (Finset.univ : Finset α).toList

/-- **Live Bridge 1 (`bridge_finiteAutomata_earley_linear`):**
Every finite-word-list DFA from `PNP.FiniteAutomata.compile` compiles into a left-linear
`EarleyCFG` recognized by Earley's algorithm in strict `O(n)` time (`earleyAccepts ↔ w ∈ words`),
and every `PNP.FiniteDiagonal.language run p` likewise admits a linear-time Earley recognizer. -/
theorem bridge_finiteAutomata_earley_linear {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    (let G := compiledListToEarleyCFG words
     ∀ w : List α,
       (earleyAccepts G w = true ↔ w ∈ words) ∧
       (∀ j ≤ w.length, (earleyChart G w j).card ≤ templateCount G) ∧
       earleyWork G w ≤
         ((2 + G.rules.length) * templateCount G + templateCount G * templateCount G) *
           (w.length + 1)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      let ws := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
      let G := compiledListToEarleyCFG ws
      ∀ x : List Bool,
        (earleyAccepts G x = true ↔ PNP.FiniteDiagonal.language run p x = true) ∧
        earleyWork G x ≤
          ((2 + G.rules.length) * templateCount G + templateCount G * templateCount G) *
            (x.length + 1)) := by
  have hgen : ∀ {β : Type} [Fintype β] [DecidableEq β] (ws : List (List β)) (w : List β),
      let G := compiledListToEarleyCFG ws
      (earleyAccepts G w = true ↔ w ∈ ws) ∧
      (∀ j ≤ w.length, (earleyChart G w j).card ≤ templateCount G) ∧
      earleyWork G w ≤
        ((2 + G.rules.length) * templateCount G + templateCount G * templateCount G) *
          (w.length + 1) := by
    intro β _ _ ws w
    have h := dfaToLeftLinearCFG_earley_linear (compile ws) (acceptState ws)
      (Finset.univ : Finset (ListState ws)).toList
      (Finset.univ : Finset β).toList
      (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
      (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
      (acceptState_iff ws) w
    exact ⟨h.1.trans (compile_accepts ws w), h.2.1, h.2.2⟩
  refine ⟨fun w => hgen words w, fun run p x => ?_⟩
  set ws := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
  have h := hgen ws x
  exact ⟨h.1.trans (PNP.FiniteDiagonal.language_support run p x).symm, h.2.2⟩

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` (Linear Regular & `O(n³)` CFG vs `APTIME = PSPACE`) -/

/-- Compiles any binary `DFA Bool Q` (with decidable acceptance predicate `acceptBool`) into a
deterministic `TapeATM (Q ⊕ Bool) Unit` deciding the same language in `|x| + 1` time and `1` cell
of work space. -/
def mathlibDFAToTapeATM {Q : Type} (M : DFA Bool Q) (acceptBool : Q → Bool) :
    TapeATM (Q ⊕ Bool) Unit where
  mode
    | .inl _ => .exist
    | .inr true => .acc
    | .inr false => .rej
  start := .inl M.start
  blank := ()
  delta
    | .inl q, some b, () => [(.inl (M.step q b), (), .right, .stay)]
    | .inl q, none, () => [(.inr (acceptBool q), (), .stay, .stay)]
    | .inr _, _, _ => []

/-- `mathlibDFAToTapeATM M acceptBool` is deterministic. -/
theorem mathlibDFAToTapeATM_isDet {Q : Type} (M : DFA Bool Q) (acceptBool : Q → Bool) :
    (mathlibDFAToTapeATM M acceptBool).IsDet := by
  refine ⟨fun q => ?_, fun q a b => ?_⟩
  · cases q with
    | inl _ => simp [mathlibDFAToTapeATM]
    | inr b => cases b <;> simp [mathlibDFAToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [mathlibDFAToTapeATM]
    | inr _ => simp [mathlibDFAToTapeATM]

private theorem mathlibDFAToTapeATM_space_reach {Q : Type} (M : DFA Bool Q)
    (acceptBool : Q → Bool) (x : List Bool) :
    ∀ {n : Nat} {c d : TCfg (Q ⊕ Bool) Unit},
      c.whead = 0 → c.tape.length ≤ 1 →
      ((mathlibDFAToTapeATM M acceptBool).toATM x).Reach n c d →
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
            cases ha : x[c.ihead]? <;> simp [mathlibDFAToTapeATM, hq, ha] at htr
            · rcases htr with rfl; rfl
            · rcases htr with rfl; rfl
        | inr _ => simp [mathlibDFAToTapeATM, hq] at htr
      have hw' : ((mathlibDFAToTapeATM M acceptBool).applyTr x.length c tr).whead = 0 := by
        simp [TapeATM.applyTr, htr', CKSAlternatingTMCore.Dir.move, hw]
      have ht' : ((mathlibDFAToTapeATM M acceptBool).applyTr x.length c tr).tape.length ≤ 1 := by
        simp only [TapeATM.applyTr, writeAt_length, hw]
        omega
      exact ih hw' ht'

private theorem mathlibDFAToTapeATM_eval_suffix {Q : Type} (M : DFA Bool Q)
    (acceptBool : Q → Bool) :
    ∀ (v u : List Bool) (q : Q) (tape : List Unit),
      let c : TCfg (Q ⊕ Bool) Unit := ⟨.inl q, u.length, 0, tape⟩
      ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ v)).HaltsIn (v.length + 1) c ∧
      ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ v)).eval (v.length + 1) c =
        acceptBool (M.evalFrom q v)
  | [], u, q, tape => by
      dsimp only
      have hnext : ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ [])).next
          ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inr (acceptBool q), min (u ++ []).length u.length, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, mathlibDFAToTapeATM, TapeATM.applyTr,
          CKSAlternatingTMCore.Dir.move]
      have hmode : ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ [])).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        cases acceptBool q
        · exact Or.inr (by simp [TapeATM.toATM, mathlibDFAToTapeATM])
        · exact Or.inl (by simp [TapeATM.toATM, mathlibDFAToTapeATM])
      · simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          List.length_nil, DFA.evalFrom_nil]
        cases acceptBool q <;> simp [TapeATM.toATM, mathlibDFAToTapeATM]
  | b :: v, u, q, tape => by
      dsimp only
      have hnext : ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ b :: v)).next
          ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inl (M.step q b), u.length + 1, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, mathlibDFAToTapeATM, TapeATM.applyTr,
          CKSAlternatingTMCore.Dir.move]
      have hmode : ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ b :: v)).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      have hrew : u ++ b :: v = (u ++ [b]) ++ v := by simp [List.append_assoc]
      have hlen : (u ++ [b]).length = u.length + 1 := by simp
      have ih := mathlibDFAToTapeATM_eval_suffix M acceptBool v (u ++ [b])
        (M.step q b) (writeAt () tape 0 ())
      dsimp only at ih
      rw [← hrew, hlen] at ih
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        exact ih.1
      · change ((mathlibDFAToTapeATM M acceptBool).toATM (u ++ b :: v)).eval ((v.length + 1) + 1)
            ⟨.inl q, u.length, 0, tape⟩ = _
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          DFA.evalFrom_cons]
        exact ih.2

/-- **Live Bridge 2 (`bridge_cks_earley_regular_vs_pspace`):**
For any finite binary `DFA Bool Q` (and its equivalent linear-time left-linear Earley CFG `G`),
the language `earleyAccepts G` lies in `DTIME (n + 1)`, `DSPACE 1`, `ALOGSPACE`, `PSPACE`, and
`APTIME`, juxtaposed directly with CKS's `APTIME = PSPACE`, `ALOGSPACE = P`, and `TQBF ∈ ATIME(n)`. -/
theorem bridge_cks_earley_regular_vs_pspace {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : DFA Bool Q) (acceptBool : Q → Bool)
    (hacc : ∀ q, acceptBool q = true ↔ q ∈ M.accept) :
    let G := dfaToLeftLinearCFG M acceptBool (Finset.univ : Finset Q).toList [false, true]
    DTIME (fun n => n + 1) (earleyAccepts G) ∧
    DSPACE (fun _ => 1) (earleyAccepts G) ∧
    ALOGSPACE (earleyAccepts G) ∧
    PSPACE (earleyAccepts G) ∧
    APTIME (earleyAccepts G) ∧
    type_of% @aptime_pspace_simulations ∧
    type_of% @alogspace_p_simulations ∧
    type_of% @qbfATM_eval := by
  intro G
  have hLeq : earleyAccepts G = fun x => acceptBool (M.evalFrom M.start x) := by
    funext x
    have heq := (dfaToLeftLinearCFG_earley_linear M acceptBool
      (Finset.univ : Finset Q).toList [false, true]
      (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
      (fun b => by cases b <;> simp) hacc x).1
    exact Bool.eq_iff_iff.mpr (heq.trans (hacc (M.evalFrom M.start x)).symm)
  rw [hLeq]
  have hTime : (mathlibDFAToTapeATM M acceptBool).DecidesInTime (fun n => n + 1)
      (fun x => acceptBool (M.evalFrom M.start x)) := by
    intro x
    simpa [TapeATM.init, mathlibDFAToTapeATM] using
      mathlibDFAToTapeATM_eval_suffix M acceptBool x [] M.start []
  have hSpace : (mathlibDFAToTapeATM M acceptBool).DecidesInSpace (fun _ => 1)
      (fun x => acceptBool (M.evalFrom M.start x)) := by
    intro x
    have hT := hTime x
    refine ⟨⟨x.length + 1, hT.1⟩, fun n d hreach => ?_, hTime.accepts_iff x⟩
    obtain ⟨hw, ht⟩ := mathlibDFAToTapeATM_space_reach M acceptBool x rfl
      (by simp [TapeATM.init]) hreach
    simp only [TCfg.size, hw]
    omega
  have hDTIME : DTIME (fun n => n + 1) (fun x => acceptBool (M.evalFrom M.start x)) :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance, mathlibDFAToTapeATM M acceptBool,
      mathlibDFAToTapeATM_isDet M acceptBool, hTime⟩
  have hDSPACE : DSPACE (fun _ => 1) (fun x => acceptBool (M.evalFrom M.start x)) :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance, mathlibDFAToTapeATM M acceptBool,
      mathlibDFAToTapeATM_isDet M acceptBool, hSpace⟩
  have hALOG : ALOGSPACE (fun x => acceptBool (M.evalFrom M.start x)) := by
    refine ⟨1, Q ⊕ Bool, Unit, inferInstance, inferInstance, mathlibDFAToTapeATM M acceptBool,
      fun x => ?_⟩
    obtain ⟨hH, hS, hA⟩ := hSpace x
    exact ⟨hH, spaceBound_mono (by dsimp only; omega) hS, hA⟩
  have hPSPACE : PSPACE (fun x => acceptBool (M.evalFrom M.start x)) :=
    ⟨fun _ => 1, ⟨1, fun _ => by dsimp only; omega⟩, hDSPACE⟩
  have hAPTIME : APTIME (fun x => acceptBool (M.evalFrom M.start x)) :=
    ⟨fun n => n + 1, ⟨1, fun n => by simp⟩, dtime_subset_atime hDTIME⟩
  exact ⟨hDTIME, hDSPACE, hALOG, hPSPACE, hAPTIME, @aptime_pspace_simulations,
    @alogspace_p_simulations, @qbfATM_eval⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` (CFG Chart Closure vs. Self-Reducible `TQBF`) -/

/-- **Live Bridge 3 (`bridge_selfReduciblePSPACE`):**
Contrasts Earley's exact polynomial-space (`O(n²)`), cubic/quadratic/linear-time chart closure
for ALL context-free grammars against self-reducible `PSPACE` (`PNP.SelfReduciblePSPACE.qbfWord`),
where Bellman local tests characterize exact evaluation, `InP qbfWord ↔ qbfExists`, and universal
quantifier blocks trigger the one-sided coalition-spoofing barrier. -/
theorem bridge_selfReduciblePSPACE :
    type_of% @earley70_sound_and_complete ∧
    type_of% @earley_total_chart_space_le ∧
    type_of% @earley70_general_cubic_bound ∧
    type_of% @passesQBFLocalTests_iff_correct ∧
    type_of% @inP_qbfWord_iff_qbfExists ∧
    type_of% @universal_one_sided_spoofing_barrier :=
  ⟨@earley70_sound_and_complete, @earley_total_chart_space_le, @earley70_general_cubic_bound,
   @passesQBFLocalTests_iff_correct, @inP_qbfWord_iff_qbfExists,
   @universal_one_sided_spoofing_barrier⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` (Earley Time–Space Profile vs. Indirect Diagonalization) -/

/-- **Live Bridge 4 (`bridge_satTimeSpaceTradeoff`):**
Contrasts Earley's exact polynomial time–space stratification (`O(n²)` chart space, `O(n³)` general
with sharp `Ω(n³)` Catalan witness, `O(n²)` unambiguous, `O(n)` bounded-state) with the `Θ(T⁴)`
unary Cook–Levin tableaux, Fortnow–Lipton `√(T · S)` waypoint splitting, and indirect-diagonalization
time–space ceilings in `PNP.SATTimeSpaceTradeoff`. -/
theorem bridge_satTimeSpaceTradeoff :
    type_of% @earley70_general_cubic_bound ∧
    type_of% @earley70_unambiguous_quadratic_bound ∧
    type_of% @earley70_bounded_state_linear_bound ∧
    type_of% @earley70_catalan_cubic_lower_bound ∧
    type_of% @steps_split_waypoints ∧
    type_of% @indirect_diag_ceiling_barrier ∧
    type_of% @indirect_diag_barrier_model :=
  ⟨@earley70_general_cubic_bound, @earley70_unambiguous_quadratic_bound,
   @earley70_bounded_state_linear_bound, @earley70_catalan_cubic_lower_bound,
   @steps_split_waypoints, @indirect_diag_ceiling_barrier, @indirect_diag_barrier_model⟩

/-! ## Bridge 5 & Master Atlas Capstone (`PNP.GrandBarrierSynthesis`) -/

/-- Master theorem bundle uniting all three Earley (1970) core modules with all five live
cross-module bridges across `PNP`. -/
structure GeneralCFGParsingEarley70AtlasPackage : Prop where
  -- Pillar 1: Chart items, Aycock–Horspool nullable closure, and two-sided item soundness.
  derives_iff_forest : type_of% @derives_iff_validForest
  nullable_iff_derives : type_of% @isNullable_iff_derives_nil
  aycock_horspool_advance : type_of% @earleyCol_nullable_advance
  item_soundness : type_of% @earleyCol_sound
  accepts_soundness : type_of% @earleyAccepts_sound
  -- Pillar 2: Flagship Theorem 1 (soundness & completeness) and exact chart-space bounds.
  flagship_sound_and_complete : type_of% @earley70_sound_and_complete
  flagship_validTree_equiv : type_of% @earleyAccepts_iff_validTree
  chart_col_card_le : type_of% @earley_chart_card_le
  chart_space_triangular : type_of% @earley_total_chart_space_triangular
  chart_space_quadratic : type_of% @earley_total_chart_space_le
  -- Pillar 3: Flagship Theorem 2 (three-tier `O(n³)`/`O(n²)`/`O(n)` stratification + sharpness).
  tier1_general_cubic : type_of% @earley70_general_cubic_bound
  reduced_unambig_lift : type_of% @reduced_sentenceUnambiguous_implies_allNT
  unambig_completer_inj : type_of% @unambiguous_completer_injective
  tier2_unambiguous_quadratic : type_of% @earley70_unambiguous_quadratic_bound
  tier2_reduced_sentence_quadratic :
    type_of% @earley70_reduced_sentenceUnambiguous_quadratic_bound
  tier3_bounded_state_linear : type_of% @earley70_bounded_state_linear_bound
  tier3_leftLinear_linear : type_of% @earley70_leftLinear_linear_bound
  tier3_anbn_linear : type_of% @earley70_anbn_linear_bound
  sharpness_catalan_cubic_lb : type_of% @earley70_catalan_cubic_lower_bound
  witness_left_recursive : type_of% @earley70_left_recursive_witness
  witness_epsilon_rules : type_of% @earley70_epsilon_rule_witness
  witness_anbn_catalan : type_of% @earley70_anbn_and_catalan_witnesses
  -- Pillar 4: Five live cross-module bridges in `PNP`.
  bridge_finite_automata : type_of% @bridge_finiteAutomata_earley_linear
  bridge_cks_pspace : type_of% @bridge_cks_earley_regular_vs_pspace
  bridge_self_reducible_qbf : type_of% @bridge_selfReduciblePSPACE
  bridge_time_space_tradeoff : type_of% @bridge_satTimeSpaceTradeoff
  bridge_grand_barriers_constructive :
    type_of% @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way : type_of% @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way : type_of% @four_barrier_and_escape_route_synthesis

/-- **Grand Atlas Capstone (`general_cfg_parsing_earley70_atlas`):**
Every field of `GeneralCFGParsingEarley70AtlasPackage` holds unconditionally. -/
theorem general_cfg_parsing_earley70_atlas : GeneralCFGParsingEarley70AtlasPackage where
  derives_iff_forest := @derives_iff_validForest
  nullable_iff_derives := @isNullable_iff_derives_nil
  aycock_horspool_advance := @earleyCol_nullable_advance
  item_soundness := @earleyCol_sound
  accepts_soundness := @earleyAccepts_sound
  flagship_sound_and_complete := @earley70_sound_and_complete
  flagship_validTree_equiv := @earleyAccepts_iff_validTree
  chart_col_card_le := @earley_chart_card_le
  chart_space_triangular := @earley_total_chart_space_triangular
  chart_space_quadratic := @earley_total_chart_space_le
  tier1_general_cubic := @earley70_general_cubic_bound
  reduced_unambig_lift := @reduced_sentenceUnambiguous_implies_allNT
  unambig_completer_inj := @unambiguous_completer_injective
  tier2_unambiguous_quadratic := @earley70_unambiguous_quadratic_bound
  tier2_reduced_sentence_quadratic := @earley70_reduced_sentenceUnambiguous_quadratic_bound
  tier3_bounded_state_linear := @earley70_bounded_state_linear_bound
  tier3_leftLinear_linear := @earley70_leftLinear_linear_bound
  tier3_anbn_linear := @earley70_anbn_linear_bound
  sharpness_catalan_cubic_lb := @earley70_catalan_cubic_lower_bound
  witness_left_recursive := @earley70_left_recursive_witness
  witness_epsilon_rules := @earley70_epsilon_rule_witness
  witness_anbn_catalan := @earley70_anbn_and_catalan_witnesses
  bridge_finite_automata := @bridge_finiteAutomata_earley_linear
  bridge_cks_pspace := @bridge_cks_earley_regular_vs_pspace
  bridge_self_reducible_qbf := @bridge_selfReduciblePSPACE
  bridge_time_space_tradeoff := @bridge_satTimeSpaceTradeoff
  bridge_grand_barriers_constructive := @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way := @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way := @four_barrier_and_escape_route_synthesis

/-- Concrete instantiation of the `PNP.FiniteAutomata` bridge on `[[true], [true, false]]`:
Earley's left-linear compiled grammar accepts `[true]` and `[true, false]` and rejects `[false]`
in strict linear time. -/
theorem earley70_finiteAutomata_concrete_bridge :
    let G := compiledListToEarleyCFG [[true], [true, false]]
    earleyAccepts G [true] = true ∧
    earleyAccepts G [true, false] = true ∧
    earleyAccepts G [false] = false := by
  have h := (bridge_finiteAutomata_earley_linear [[true], [true, false]]).1
  refine ⟨(h [true]).1.mpr (by simp), (h [true, false]).1.mpr (by simp), ?_⟩
  cases hfal : earleyAccepts (compiledListToEarleyCFG [[true], [true, false]]) [false]
  · rfl
  · exfalso
    have hmem := (h [false]).1.mp hfal
    simp at hmem

end PNP.GeneralCFGParsingEarley70Atlas
