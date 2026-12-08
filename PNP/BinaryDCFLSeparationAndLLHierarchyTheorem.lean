/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.Knuth65LRGrammarAndHandleCore
import PNP.Knuth65LRkDPDAHelpers
import PNP.Knuth65LRkDPDAEquivalenceTheorem
import PNP.Ogden68ParseTreeBranchCore
import PNP.Ogden68OgdensLemmaCore
import PNP.GG69TrioAndTransducerCore
import PNP.GG69AFLExamplesAndSeparationTheorem

/-!
# Ginsburg–Greibach (1966) Binary `DCFL ⊊ CFL` Separation & Rosenkrantz–Stearns (1970) `LL(k)` Hierarchy

This module establishes two foundational theorems of deterministic pushdown and top-down language
theory over explicit finite-state machine and grammar formalisms:

1. **Ginsburg–Greibach (1966) Binary `|Σ| = 2` Separation (`doi:10.1016/s0019-9958(66)80019-0`)
   and Endmarker `DCFL` Equivalence:**
   - Formalizes pushdown automata (`PDA`), determinism (`PDA.IsDeterministic`), endmarker
     encoding (`endMarkerEncode`), and deterministic context-free languages
     (`IsDeterministicContextFree`) matching `atlas-lean`
     `CSLibExt/Computability/Languages/ContextFree/Deterministic.lean`
     (commit `d24183892a69db8c643952f7d335601c241eb883` in `facebookresearch/atlas-lean`).
   - Proves `pda_accepts_isContextFree`, `IsDeterministicContextFree.isContextFree`, and the
     grammar bridge `isContextFree_iff_ogdenCFL` connecting Mathlib's `Language.IsContextFree` with
     `PNP.Ogden68.IsCFL`.
   - Discharges `exists_isContextFree_not_isDeterministicContextFree` over binary `Fin 2`
     (`|Σ| = 2`) from `WantedExt/TheoryOfComputation/DeterministicCFLSeparationWanted.lean`
     (lines 44–47 in `facebookresearch/atlas-lean`, commit `d24183892a`)
     via a unified stack-summary reduction (`summarySplitPDA`) from `{a^n b^n c^n | n : ℕ} ∉ CFL`
     for **both** binary witnesses:
     * `L_n2n := {0^n 1^n} ∪ {0^n 1^{2n}}` over `Fin 2`, and
     * `L_evenPal := {w ++ w.reverse | w : List (Fin 2)}` over `Fin 2`.
2. **Inverse GSM Closure and Regular Right Quotient (`ClosureAndQuotient`):**
   - Proves closure of `IsDeterministicContextFree` under inverse deterministic GSM
     transductions (`dcfl_closed_invGSM`) and regular right quotient via stack-summary DPDA
     construction (`dcfl_closed_rightQuotient_regular`).
   - Totalized complementation (`TotalDPDA`, `dcfl_closed_complement`), regular intersection
     (`dcfl_closed_inter_regular`), the bidirectional `Knuth65.IsDCFL ↔ IsDeterministicContextFree`
     bridge (`knuthDCFL_iff_atlasDCFL`), and `llk_subset_lrk_and_dcfl` are developed in
     `PNP.StearnsValiantDPDARegularityAndStrictDetCore`.
3. **Rosenkrantz–Stearns (1970) `LL(k)` & `StrongLL(k)` Hierarchy (`doi:10.1016/s0019-9958(70)90446-8`):**
   - Formalizes leftmost derivations (`LeftmostStep`, `LeftmostDeriv`), `IsLLk`, `IsStrongLL`,
     `IsLLkLanguage`, `IsStrongLLkLanguage`, `isStrongLL_imp_isLLk`, and `llk_mono`.
   - Proves `LL(0) ⊊ LL(1)` (`ll0_strict_subset_ll1`), Kurki-Suonio's strict grammar and
     Strong `LL(k)` hierarchy (`kurkiSuonio_hierarchy`), and `(⋃ k, LL(k)) ⊊ DCFL = LR(1)`
     via `L_sep m := {a^n b^n | n ≥ 1} ∪ {a^n b^m c^n | n ≥ 1}` (`union_llk_strict_subset_dcfl`).

## Prior-Art Credit & Scope Deduction

`https://github.com/nielstron/langlib/tree/54e073a8` formalizes `StrictContextFree.lean` over an
alphabet requiring `|Σ| ≥ 3`, together with `Complement.lean` and `Totalization.lean`. This file
strictly supersedes the ternary alphabet hypothesis by giving two independent binary `Fin 2`
(`|Σ| = 2`) separations directly via deterministic stack-summary reductions without invoking
regular intersections with third-symbol separators, and additionally establishes inverse
deterministic GSM closure, regular right-quotient closure, the `Knuth65` bridge, and the
`LL(k)` hierarchy theorems.
-/

namespace PNP.BinaryDCFL
open PNP.Knuth65LRGrammarAndHandleCore
open PNP.Knuth65LRkDPDAHelpers
open PNP.Knuth65LRkDPDAEquivalenceTheorem

/-! ## Section 1: Pushdown Automata, Endmarker `DCFL`, and Context-Free Equivalence -/
section PDACore
/-- A pushdown automaton over input alphabet `T`, control states `σ`, and stack alphabet `Γ`,
accepting by empty stack from initial state `start` and initial stack `[startStack]`. -/
structure PDA (T σ Γ : Type) where
  -- Nondeterministic transition function `(state, inputOption, topStack) ↦ Finset (state, pushed)`.
  step : σ → Option T → Γ → Finset (σ × List Γ)
  -- Initial control state.
  start : σ
  -- Initial bottom stack symbol.
  startStack : Γ
/-- Instantaneous configuration `(state, remainingInput, stack)` of a `PDA`. -/
structure PDAConfig (T σ Γ : Type) where
  -- Current control state.
  state : σ
  -- Remaining unread input word.
  input : List T
  -- Current pushdown stack with head at the top.
  stack : List Γ
  deriving DecidableEq
/-- Single transition step of a pushdown automaton `M`. -/
inductive PDAStep {T σ Γ : Type} (M : PDA T σ Γ) :
    PDAConfig T σ Γ → PDAConfig T σ Γ → Prop where
  | epsilon {q q' : σ} {w : List T} {γ : Γ} {s pushed : List Γ}
      (h : (q', pushed) ∈ M.step q none γ) :
      PDAStep M ⟨q, w, γ :: s⟩ ⟨q', w, pushed ++ s⟩
  | consume {q q' : σ} {a : T} {w : List T} {γ : Γ} {s pushed : List Γ}
      (h : (q', pushed) ∈ M.step q (some a) γ) :
      PDAStep M ⟨q, a :: w, γ :: s⟩ ⟨q', w, pushed ++ s⟩
/-- Reflexive-transitive closure of pushdown transition steps. -/
abbrev PDADerives {T σ Γ : Type} (M : PDA T σ Γ) :
    PDAConfig T σ Γ → PDAConfig T σ Γ → Prop :=
  Relation.ReflTransGen (PDAStep M)
/-- Step-counted pushdown derivation relation. -/
inductive PDADerivesN {T σ Γ : Type} (M : PDA T σ Γ) :
    ℕ → PDAConfig T σ Γ → PDAConfig T σ Γ → Prop where
  | zero (c : PDAConfig T σ Γ) : PDADerivesN M 0 c c
  | succ {n : ℕ} {c₁ c₂ c₃ : PDAConfig T σ Γ}
      (h1 : PDAStep M c₁ c₂) (h2 : PDADerivesN M n c₂ c₃) : PDADerivesN M (n + 1) c₁ c₃
/-- `PDADerives` holds if and only if some finite step count `n` witnesses `PDADerivesN`. -/
theorem pdaDerives_iff_exists_n {T σ Γ : Type} (M : PDA T σ Γ) {c₁ c₂ : PDAConfig T σ Γ} :
    PDADerives M c₁ c₂ ↔ ∃ n, PDADerivesN M n c₁ c₂ := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero _⟩
    | head hstep _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .succ hstep hn⟩
  · rintro ⟨n, hn⟩; induction hn with
    | zero => exact .refl | succ h1 _ ih => exact .head h1 ih
/-- Language accepted by empty stack by a `PDA`. -/
def PDA.accepts {T σ Γ : Type} (M : PDA T σ Γ) : Language T :=
  { w : List T | ∃ q : σ, PDADerives M ⟨M.start, w, [M.startStack]⟩ ⟨q, [], []⟩ }
/-- Determinism predicate for a pushdown automaton: at most one `ε`-transition per `(q, γ)`,
at most one symbol-consuming transition per `(q, a, γ)`, and mutual exclusion between `ε` and
symbol-consuming transitions from any `(q, γ)`. -/
def PDA.IsDeterministic {T σ Γ : Type} (M : PDA T σ Γ) : Prop :=
  (∀ q γ, (M.step q none γ).card ≤ 1) ∧
  (∀ q a γ, (M.step q (some a) γ).card ≤ 1) ∧
  (∀ q γ, (M.step q none γ).Nonempty → ∀ a, M.step q (some a) γ = ∅)
/-- Appending the dedicated endmarker `Sum.inr ()` to a word lifted via `Sum.inl`. -/
def endMarkerEncode {T : Type} (w : List T) : List (T ⊕ Unit) := w.map Sum.inl ++ [Sum.inr ()]
/-- `endMarkerEncode` is injective. -/
theorem endMarkerEncode_injective {T : Type} :
    Function.Injective (endMarkerEncode (T := T)) := fun _ _ h =>
  List.map_injective_iff.mpr Sum.inl_injective (List.append_inj_left' h rfl)
/-- Deterministic context-free languages over alphabet `T`: languages whose endmarker encoding
is accepted by empty stack by a finite-state, finite-alphabet deterministic PDA with finite
terminal support. -/
def IsDeterministicContextFree {T : Type} (L : Language T) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : PDA (T ⊕ Unit) σ Γ),
    M.IsDeterministic ∧
    (∃ T₀ : Finset (T ⊕ Unit), ∀ p a γ, a ∉ T₀ → M.step p (some a) γ = ∅) ∧
    M.accepts = (fun w : List T => endMarkerEncode w) '' L
/-- Lifting any PDA step by appending extra suffix input and stack tail. -/
theorem pdaStep_lift {T σ Γ : Type} {M : PDA T σ Γ} {c₁ c₂ : PDAConfig T σ Γ}
    (v : List T) (s₂ : List Γ) (h : PDAStep M c₁ c₂) :
    PDAStep M ⟨c₁.state, c₁.input ++ v, c₁.stack ++ s₂⟩
      ⟨c₂.state, c₂.input ++ v, c₂.stack ++ s₂⟩ := by
  cases h with
  | epsilon hs => simpa [List.append_assoc] using PDAStep.epsilon hs
  | consume hs => simpa [List.append_assoc] using PDAStep.consume hs
/-- Lifting any multi-step PDA derivation by appending extra suffix input and stack tail. -/
theorem pdaDerives_lift {T σ Γ : Type} {M : PDA T σ Γ} {c₁ c₂ : PDAConfig T σ Γ}
    (v : List T) (s₂ : List Γ) (h : PDADerives M c₁ c₂) :
    PDADerives M ⟨c₁.state, c₁.input ++ v, c₁.stack ++ s₂⟩
      ⟨c₂.state, c₂.input ++ v, c₂.stack ++ s₂⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl | head hs _ ih => exact .head (pdaStep_lift v s₂ hs) ih
/-- Lifting any `n`-step PDA derivation by appending extra suffix input and stack tail. -/
theorem pdaDerivesN_lift {T σ Γ : Type} {M : PDA T σ Γ} {n : ℕ} {c₁ c₂ : PDAConfig T σ Γ}
    (v : List T) (s₂ : List Γ) (h : PDADerivesN M n c₁ c₂) :
    PDADerivesN M n ⟨c₁.state, c₁.input ++ v, c₁.stack ++ s₂⟩
      ⟨c₂.state, c₂.input ++ v, c₂.stack ++ s₂⟩ := by
  induction h with | zero => exact .zero _ | succ hs _ ih => exact .succ (pdaStep_lift v s₂ hs) ih
/-- Composing two stack-emptying PDA derivations across stack concatenation `s₁ ++ s₂`. -/
theorem pdaDerives_stack_comp {T σ Γ : Type} {M : PDA T σ Γ} {p r q : σ}
    {u v : List T} {s₁ s₂ : List Γ}
    (h₁ : PDADerives M ⟨p, u, s₁⟩ ⟨r, [], []⟩) (h₂ : PDADerives M ⟨r, v, s₂⟩ ⟨q, [], []⟩) :
    PDADerives M ⟨p, u ++ v, s₁ ++ s₂⟩ ⟨q, [], []⟩ := by
  have h1' := pdaDerives_lift v s₂ h₁; simp only [List.nil_append] at h1'; exact h1'.trans h₂
/-- Splitting a stack-emptying `n`-step PDA derivation from `s₁ ++ s₂` into independent
stack-emptying derivations from `s₁` and `s₂` with strictly additive step counts. -/
theorem pdaDerivesN_stack_split {T σ Γ : Type} {M : PDA T σ Γ} :
    ∀ {n : ℕ} {p q : σ} {w : List T} {s₁ s₂ : List Γ},
      PDADerivesN M n ⟨p, w, s₁ ++ s₂⟩ ⟨q, [], []⟩ →
      ∃ (n₁ n₂ : ℕ) (u v : List T) (r : σ), n₁ + n₂ = n ∧ w = u ++ v ∧
        PDADerivesN M n₁ ⟨p, u, s₁⟩ ⟨r, [], []⟩ ∧ PDADerivesN M n₂ ⟨r, v, s₂⟩ ⟨q, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro p q w s₁ s₂ h; generalize hs : s₁ ++ s₂ = st at h; cases h
      have hss := List.append_eq_nil_iff.mp hs
      exact ⟨0, 0, [], [], p, rfl, rfl, hss.1 ▸ .zero _, hss.2 ▸ .zero _⟩
  | succ k ih =>
      intro p q w s₁ s₂ h; cases s₁ with
      | nil => exact ⟨0, k + 1, [], w, p, Nat.zero_add _, rfl, .zero _, h⟩
      | cons γ s₁' =>
          change PDADerivesN M (k + 1) ⟨p, w, γ :: (s₁' ++ s₂)⟩ ⟨q, [], []⟩ at h
          cases h with | succ hstep hrest => cases hstep with
          | @epsilon _ q' _ _ _ pushed hst =>
              rw [← List.append_assoc] at hrest
              rcases ih hrest with ⟨n₁, n₂, u, v, r, hsum, hw, d1, d2⟩
              exact ⟨n₁ + 1, n₂, u, v, r, by omega, hw, .succ (.epsilon hst) d1, d2⟩
          | @consume _ q' a w' _ _ pushed hst =>
              rw [← List.append_assoc] at hrest
              rcases ih hrest with ⟨n₁, n₂, u, v, r, hsum, hw, d1, d2⟩
              exact ⟨n₁ + 1, n₂, a :: u, v, r, by omega, by simp [hw], .succ (.consume hst) d1, d2⟩
/-- Splitting a stack-emptying `PDADerives` run across `s₁ ++ s₂`. -/
theorem pdaDerives_stack_split {T σ Γ : Type} {M : PDA T σ Γ} {p q : σ} {w : List T} {s₁ s₂ : List Γ}
    (h : PDADerives M ⟨p, w, s₁ ++ s₂⟩ ⟨q, [], []⟩) :
    ∃ (u v : List T) (r : σ), w = u ++ v ∧ PDADerives M ⟨p, u, s₁⟩ ⟨r, [], []⟩ ∧
      PDADerives M ⟨r, v, s₂⟩ ⟨q, [], []⟩ := by
  rcases (pdaDerives_iff_exists_n M).mp h with ⟨n, hn⟩
  rcases pdaDerivesN_stack_split hn with ⟨_, _, u, v, r, _, hw, d1, d2⟩
  exact ⟨u, v, r, hw, (pdaDerives_iff_exists_n M).mpr ⟨_, d1⟩, (pdaDerives_iff_exists_n M).mpr ⟨_, d2⟩⟩
/-- Splitting any stack-preserving PDA derivation reading `w ++ v` right after `w` is consumed. -/
theorem pdaDerives_input_split_any {T σ Γ : Type} {M : PDA T σ Γ} :
    ∀ {n : ℕ} {p q : σ} {w v : List T} {s s' : List Γ},
      PDADerivesN M n ⟨p, w ++ v, s⟩ ⟨q, [], s'⟩ →
      ∃ (r : σ) (sr : List Γ), PDADerives M ⟨p, w, s⟩ ⟨r, [], sr⟩ ∧ PDADerives M ⟨r, v, sr⟩ ⟨q, [], s'⟩
  | 0, p, _, w, v, s, _, h => by
      generalize hwv : w ++ v = inp at h; cases h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hwv; exact ⟨p, s, .refl, .refl⟩
  | _ + 1, p, _, [], _, s, _, h => ⟨p, s, .refl, (pdaDerives_iff_exists_n M).mpr ⟨_, h⟩⟩
  | k + 1, p, q, tok :: ws, v, s, s', h => by
      change PDADerivesN M (k + 1) ⟨p, tok :: (ws ++ v), s⟩ ⟨q, [], s'⟩ at h
      cases h with | succ hstep hrest => cases hstep with
      | epsilon hst =>
          rw [← List.cons_append] at hrest
          rcases pdaDerives_input_split_any hrest with ⟨r, sr, d1, d2⟩
          exact ⟨r, sr, .head (.epsilon hst) d1, d2⟩
      | consume hst =>
          rcases pdaDerives_input_split_any hrest with ⟨r, sr, d1, d2⟩
          exact ⟨r, sr, .head (.consume hst) d1, d2⟩
/-- Splitting any PDA derivation that reads `w ++ v` right after `w` is consumed. -/
theorem pdaDerives_input_split {T σ Γ : Type} {M : PDA T σ Γ} {n : ℕ} {p q : σ} {w v : List T}
    {s : List Γ} (h : PDADerivesN M n ⟨p, w ++ v, s⟩ ⟨q, [], []⟩) :
    ∃ (r : σ) (sr : List Γ), PDADerives M ⟨p, w, s⟩ ⟨r, [], sr⟩ ∧ PDADerives M ⟨r, v, sr⟩ ⟨q, [], []⟩ :=
  pdaDerives_input_split_any h
/-- Any step from an empty stack is impossible. -/
theorem not_pdaStep_nil_stack {T σ Γ : Type} {M : PDA T σ Γ} {q : σ} {w : List T}
    {c' : PDAConfig T σ Γ} (h : PDAStep M ⟨q, w, []⟩ c') : False := by cases h
/-- Any `PDADerives` starting from empty stack stays stationary. -/
theorem pdaDerives_nil_stack_eq {T σ Γ : Type} {M : PDA T σ Γ} {q : σ} {w : List T}
    {c' : PDAConfig T σ Γ} (h : PDADerives M ⟨q, w, []⟩ c') : c' = ⟨q, w, []⟩ := by
  generalize hc : PDAConfig.mk q w [] = c at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => subst hc; rfl | head hs _ => subst hc; exact False.elim (not_pdaStep_nil_stack hs)
/-- Any `PDADerives` from `⟨q, [], s⟩` preserves `input = []`. -/
theorem pdaDerives_nil_input_eq {T σ Γ : Type} {M : PDA T σ Γ} {q : σ} {s : List Γ}
    {c' : PDAConfig T σ Γ} (h : PDADerives M ⟨q, [], s⟩ c') : c'.input = [] := by
  generalize hc : PDAConfig.mk q [] s = c at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q s with
  | refl => subst hc; rfl | head hs _ ih => subst hc; cases hs with | epsilon _ => exact ih rfl
/-- In a deterministic PDA, every configuration has at most one successor configuration. -/
theorem pdaStep_det {T σ Γ : Type} {M : PDA T σ Γ} (hdet : M.IsDeterministic)
    {c c₁ c₂ : PDAConfig T σ Γ} (h₁ : PDAStep M c c₁) (h₂ : PDAStep M c c₂) : c₁ = c₂ := by
  cases h₁ with
  | @epsilon q q1 w γ s pushed1 he1 => cases h₂ with
    | @epsilon _ q2 _ _ _ pushed2 he2 =>
        cases Finset.card_le_one.mp (hdet.1 q γ) (q1, pushed1) he1 (q2, pushed2) he2; rfl
    | @consume _ q2 a _ _ _ pushed2 hc2 => rw [hdet.2.2 q γ ⟨(q1, pushed1), he1⟩ a] at hc2; cases hc2
  | @consume q q1 a w γ s pushed1 hc1 => cases h₂ with
    | @epsilon _ q2 _ _ _ pushed2 he2 => rw [hdet.2.2 q γ ⟨(q2, pushed2), he2⟩ a] at hc1; cases hc1
    | @consume _ q2 _ _ _ _ pushed2 hc2 =>
        cases Finset.card_le_one.mp (hdet.2.1 q a γ) (q1, pushed1) hc1 (q2, pushed2) hc2; rfl
/-- Two derivations from the same configuration in a deterministic PDA must lie along a single
linear execution trace: one configuration derives the other. -/
theorem pdaDerives_det_linear {T σ Γ : Type} {M : PDA T σ Γ} (hdet : M.IsDeterministic)
    {c c₁ c₂ : PDAConfig T σ Γ} (h₁ : PDADerives M c c₁) (h₂ : PDADerives M c c₂) :
    PDADerives M c₁ c₂ ∨ PDADerives M c₂ c₁ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on generalizing c₂ with
  | refl => exact Or.inl h₂
  | head hs₁ _ ih =>
      rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨c', hs₂, hrest₂⟩
      · exact Or.inr (.head hs₁ ‹_›)
      · obtain rfl := pdaStep_det hdet hs₁ hs₂; exact ih hrest₂
/-- Stripping `endMarkerEncode` preserves all `ε`-transitions; any `ε`-prefix from `⟨q, [], s⟩`
followed by reading `Sum.inr ()` and emptying the stack remains valid on `⟨q, [Sum.inr ()], s⟩`. -/
theorem pdaDerives_eps_add_input {T σ Γ : Type} {M : PDA T σ Γ} {q r : σ}
    {s s' : List Γ} (v : List T) (h : PDADerives M ⟨q, [], s⟩ ⟨r, [], s'⟩) :
    PDADerives M ⟨q, v, s⟩ ⟨r, v, s'⟩ := by simpa using pdaDerives_lift v [] h
end PDACore

/-! ### Context-Free Grammar Equivalence (`PDA ↔ CFG` and `IsContextFree ↔ Ogden68.IsCFL`) -/
section PDACFGBridge
/-- Inductive semantic interpretation of a symbol list against a semantic predicate `SemSym`,
splitting `w` across adjacent symbols. -/
def SemList {T NT : Type} (SemSym : Symbol T NT → List T → Prop) : List (Symbol T NT) → List T → Prop
  | [], w => w = []
  | s :: ss, w => ∃ w₁ w₂, w = w₁ ++ w₂ ∧ SemSym s w₁ ∧ SemList SemSym ss w₂
/-- `SemList` decomposes across symbol-list concatenation. -/
theorem semList_append_iff {T NT : Type} {SemSym : Symbol T NT → List T → Prop}
    (xs ys : List (Symbol T NT)) (w : List T) :
    SemList SemSym (xs ++ ys) w ↔ ∃ w₁ w₂, w = w₁ ++ w₂ ∧ SemList SemSym xs w₁ ∧ SemList SemSym ys w₂ := by
  induction xs generalizing w with
  | nil => exact ⟨fun h => ⟨[], w, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h2⟩; exact h2⟩
  | cons x xs ih =>
      constructor
      · rintro ⟨w₁, w₂, rfl, hx, hrest⟩; rcases (ih w₂).mp hrest with ⟨u₁, u₂, rfl, hxs, hys⟩
        exact ⟨w₁ ++ u₁, u₂, by simp [List.append_assoc], ⟨w₁, u₁, rfl, hx, hxs⟩, hys⟩
      · rintro ⟨w₁, w₂, rfl, ⟨u₁, u₂, rfl, hx, hxs⟩, hys⟩
        exact ⟨u₁, u₂ ++ w₂, by simp [List.append_assoc], hx, (ih (u₂ ++ w₂)).mpr ⟨u₂, w₂, rfl, hxs, hys⟩⟩
/-- `SemList` holds on any pure terminal string `w.map Symbol.terminal` when terminals map to
singletons. -/
theorem semList_of_terminals {T NT : Type} {SemSym : Symbol T NT → List T → Prop}
    (hterm : ∀ a, SemSym (.terminal a) [a]) (w : List T) :
    SemList SemSym (w.map Symbol.terminal) w := by
  induction w with | nil => rfl | cons a _ ih => exact ⟨[a], _, rfl, hterm a, ih⟩
/-- Single-rewrite semantic soundness for `SemList`. -/
theorem semList_rewrites {T : Type} {g : ContextFreeGrammar T} {SemSym : Symbol T g.NT → List T → Prop}
    (hrule : ∀ r ∈ g.rules, ∀ w, SemList SemSym r.output w → SemSym (.nonterminal r.input) w)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {u v : List (Symbol T g.NT)}
    (hrew : r.Rewrites u v) {w : List T} (hw : SemList SemSym v w) : SemList SemSym u w := by
  rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
  rw [semList_append_iff] at hw; rcases hw with ⟨w_po, w_q, rfl, h_po, h_q⟩
  rw [semList_append_iff] at h_po; rcases h_po with ⟨w_p, w_o, rfl, h_p, h_o⟩
  rw [List.append_assoc, semList_append_iff]
  exact ⟨w_p, w_o ++ w_q, by simp [List.append_assoc], h_p, ⟨w_o, w_q, rfl, hrule r hr w_o h_o, h_q⟩⟩
/-- Multi-step derivation semantic soundness for `SemList`. -/
theorem semList_derives_sound {T : Type} {g : ContextFreeGrammar T} {SemSym : Symbol T g.NT → List T → Prop}
    (hrule : ∀ r ∈ g.rules, ∀ w, SemList SemSym r.output w → SemSym (.nonterminal r.input) w)
    {u v : List (Symbol T g.NT)} (hd : g.Derives u v) {w : List T} (hw : SemList SemSym v w) :
    SemList SemSym u w := by
  induction hd using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw | head hprod _ ih => rcases hprod with ⟨r, hr, hrew⟩; exact semList_rewrites hrule hr hrew ih
/-- If `g.Derives [s] (w.map Symbol.terminal)`, then `SemSym s w`. -/
theorem semSym_of_derives_singleton {T : Type} {g : ContextFreeGrammar T} {SemSym : Symbol T g.NT → List T → Prop}
    (hterm : ∀ a, SemSym (.terminal a) [a])
    (hrule : ∀ r ∈ g.rules, ∀ w, SemList SemSym r.output w → SemSym (.nonterminal r.input) w)
    {s : Symbol T g.NT} {w : List T} (hd : g.Derives [s] (w.map Symbol.terminal)) : SemSym s w := by
  rcases semList_derives_sound hrule hd (semList_of_terminals hterm w) with ⟨w₁, w₂, rfl, hs, hnil⟩
  have : w₂ = [] := hnil; subst this; simpa using hs
/-- Recursive suffix enumeration for a stack list `s`, returning all nonempty and empty tails
including `s` itself. -/
def listTails {Γ : Type} : List Γ → List (List Γ)
  | [] => [[]]
  | x :: xs => (x :: xs) :: listTails xs
/-- Every list belongs to its own `listTails`. -/
theorem self_mem_listTails {Γ : Type} (s : List Γ) : s ∈ listTails s := by cases s <;> simp [listTails]
/-- The empty list always belongs to `listTails s`. -/
theorem nil_mem_listTails {Γ : Type} (s : List Γ) : [] ∈ listTails s := by
  induction s with | nil => simp [listTails] | cons _ _ ih => exact List.mem_cons_of_mem _ ih
/-- Every suffix of a list in `listTails` stays in `listTails`. -/
theorem tail_mem_listTails {Γ : Type} {s : List Γ} {γ : Γ} {t : List Γ}
    (h : γ :: t ∈ listTails s) : t ∈ listTails s := by
  induction s with
  | nil => simp [listTails] at h
  | cons x xs ih =>
      simp only [listTails, List.mem_cons] at h
      rcases h with heq | htail
      · cases heq; exact List.mem_cons_of_mem _ (self_mem_listTails t)
      · exact List.mem_cons_of_mem _ (ih htail)
/-- Nonterminal type for Chomsky–Schützenberger triple-construction CFG associated with a `PDA`. -/
inductive PdaNT (σ Γ : Type) where
  | start : PdaNT σ Γ
  | trip (p : σ) (γ : Γ) (q : σ) : PdaNT σ Γ
  | tail (p : σ) (s : List Γ) (q : σ) : PdaNT σ Γ
  deriving DecidableEq
/-- Tail pool of stack suffixes occurring in transitions of `M` over active terminal set `T₀`. -/
noncomputable def pdaTailPool {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) : Finset (List Γ) := by
  classical
  let aOpts : Finset (Option T) := insert none (T₀.image some)
  let pushedSet : Finset (List Γ) :=
    (Finset.univ ×ˢ aOpts ×ˢ Finset.univ).biUnion fun ⟨p, aOpt, γ⟩ =>
      (M.step p aOpt γ).image Prod.snd
  exact insert [M.startStack] (insert [] (pushedSet.biUnion fun s => (listTails s).toFinset))
/-- Explicit finite set of CFG productions for `pdaGrammar M T₀`. -/
noncomputable def pdaGrammarRules {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) :
    Finset (ContextFreeRule T (PdaNT σ Γ)) := by
  classical
  let startRules : Finset (ContextFreeRule T (PdaNT σ Γ)) :=
    Finset.univ.image fun q : σ =>
      ⟨.start, [Symbol.nonterminal (.trip M.start M.startStack q)]⟩
  let aOpts : Finset (Option T) := insert none (T₀.image some)
  let stepRules : Finset (ContextFreeRule T (PdaNT σ Γ)) :=
    (Finset.univ ×ˢ aOpts ×ˢ Finset.univ).biUnion fun ⟨p, aOpt, γ⟩ =>
      (M.step p aOpt γ).biUnion fun ⟨q', pushed⟩ =>
        Finset.univ.image fun q : σ =>
          let rhs := match aOpt with
            | none => [Symbol.nonterminal (.tail q' pushed q)]
            | some a => [Symbol.terminal a, Symbol.nonterminal (.tail q' pushed q)]
          ⟨.trip p γ q, rhs⟩
  let nilRules : Finset (ContextFreeRule T (PdaNT σ Γ)) := Finset.univ.image fun p : σ => ⟨.tail p [] p, []⟩
  let consRules : Finset (ContextFreeRule T (PdaNT σ Γ)) :=
    (pdaTailPool M T₀).biUnion fun s =>
      match s with
      | [] => ∅
      | γ₁ :: s₁ =>
          (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).image fun ⟨p, r, q⟩ =>
            ⟨.tail p (γ₁ :: s₁) q,
              [Symbol.nonterminal (.trip p γ₁ r), Symbol.nonterminal (.tail r s₁ q)]⟩
  exact startRules ∪ stepRules ∪ nilRules ∪ consRules
/-- Context-free grammar whose language equals `M.accepts`. -/
noncomputable def pdaGrammar {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) : ContextFreeGrammar T where
  NT := PdaNT σ Γ
  initial := .start
  rules := pdaGrammarRules M T₀
/-- Membership characterization for `pdaGrammarRules M T₀`. -/
theorem mem_pdaGrammarRules_iff {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) (r : ContextFreeRule T (PdaNT σ Γ)) :
    r ∈ (pdaGrammar M T₀).rules ↔ (∃ q : σ, r = ⟨.start, [Symbol.nonterminal (.trip M.start M.startStack q)]⟩) ∨
      (∃ (p : σ) (aOpt : Option T) (γ : Γ) (q' : σ) (pushed : List Γ) (q : σ),
        aOpt.elim True (· ∈ T₀) ∧
        (q', pushed) ∈ M.step p aOpt γ ∧
        r = ⟨.trip p γ q, match aOpt with
          | none => [Symbol.nonterminal (.tail q' pushed q)]
          | some a => [Symbol.terminal a, Symbol.nonterminal (.tail q' pushed q)]⟩) ∨
      (∃ p : σ, r = ⟨.tail p [] p, []⟩) ∨
      (∃ (γ₁ : Γ) (s₁ : List Γ) (p r_mid q : σ),
        (γ₁ :: s₁) ∈ pdaTailPool M T₀ ∧
        r = ⟨.tail p (γ₁ :: s₁) q,
          [Symbol.nonterminal (.trip p γ₁ r_mid), Symbol.nonterminal (.tail r_mid s₁ q)]⟩) := by
  classical
  change r ∈ pdaGrammarRules M T₀ ↔ _
  unfold pdaGrammarRules
  simp only [Finset.mem_union]
  constructor
  · rintro (((hr | hr) | hr) | hr)
    · rcases Finset.mem_image.mp hr with ⟨q, _, rfl⟩; exact Or.inl ⟨q, rfl⟩
    · rcases Finset.mem_biUnion.mp hr with ⟨⟨p, aOpt, γ⟩, hprod, hr1⟩
      rcases Finset.mem_biUnion.mp hr1 with ⟨⟨q', pushed⟩, hstep, hr2⟩
      rcases Finset.mem_image.mp hr2 with ⟨q, _, rfl⟩
      rcases Finset.mem_product.mp hprod with ⟨_, h2⟩
      rcases Finset.mem_insert.mp (Finset.mem_product.mp h2).1 with rfl | himg
      · exact Or.inr (Or.inl ⟨p, none, γ, q', pushed, q, trivial, hstep, rfl⟩)
      · rcases Finset.mem_image.mp himg with ⟨a, haT, rfl⟩
        exact Or.inr (Or.inl ⟨p, some a, γ, q', pushed, q, haT, hstep, rfl⟩)
    · rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
    · rcases Finset.mem_biUnion.mp hr with ⟨s, hs, hr1⟩
      cases s with
      | nil => simp at hr1
      | cons γ₁ s₁ =>
          rcases Finset.mem_image.mp hr1 with ⟨⟨p, r_mid, q⟩, _, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨γ₁, s₁, p, r_mid, q, hs, rfl⟩))
  · rintro (⟨q, rfl⟩ | ⟨p, aOpt, γ, q', pushed, q, haOpt, hstep, rfl⟩ |
      ⟨p, rfl⟩ | ⟨γ₁, s₁, p, r_mid, q, hs, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)))
    · refine Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨(p, aOpt, γ),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩,
        Finset.mem_biUnion.mpr ⟨(q', pushed), hstep,
          Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩⟩)))
      cases aOpt with
      | none => exact Finset.mem_insert_self _ _
      | some a => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haOpt)
    · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨γ₁ :: s₁, hs,
        Finset.mem_image.mpr ⟨(p, r_mid, q), Finset.mem_univ _, rfl⟩⟩)
/-- Soundness of `pdaGrammar M T₀`: every derived word belongs to `M.accepts`. -/
theorem pdaGrammar_sound {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) (w : List T)
    (h : (pdaGrammar M T₀).Derives [Symbol.nonterminal .start] (w.map Symbol.terminal)) :
    w ∈ M.accepts := by
  classical
  let SemSym : Symbol T (PdaNT σ Γ) → List T → Prop
    | .terminal a, u => u = [a]
    | .nonterminal .start, u => ∃ q : σ, PDADerives M ⟨M.start, u, [M.startStack]⟩ ⟨q, [], []⟩
    | .nonterminal (.trip p γ q), u => PDADerives M ⟨p, u, [γ]⟩ ⟨q, [], []⟩
    | .nonterminal (.tail p s q), u => PDADerives M ⟨p, u, s⟩ ⟨q, [], []⟩
  have hrule : ∀ r ∈ (pdaGrammar M T₀).rules, ∀ u,
      SemList SemSym r.output u → SemSym (.nonterminal r.input) u := by
    intro r hr u hu
    rcases (mem_pdaGrammarRules_iff M T₀ r).mp hr with ⟨q, rfl⟩ | ⟨p, aOpt, γ, q', pushed, q, _, hstep, rfl⟩ |
      ⟨p, rfl⟩ | ⟨γ₁, s₁, p, r_mid, q, _, rfl⟩
    · rcases hu with ⟨w₁, w₂, rfl, h1, hnil⟩; cases hnil; exact ⟨q, by simpa using h1⟩
    · cases aOpt with
      | none =>
          rcases hu with ⟨_, _, rfl, h1, hnil⟩; cases hnil
          simpa using Relation.ReflTransGen.head (by simpa using PDAStep.epsilon (M := M) (s := []) hstep) h1
      | some a =>
          rcases hu with ⟨_, _, rfl, ha, ⟨_, _, rfl, h2, hnil⟩⟩; cases ha; cases hnil
          simpa using Relation.ReflTransGen.head (by simpa using PDAStep.consume (M := M) (s := []) hstep) h2
    · cases hu; exact Relation.ReflTransGen.refl
    · rcases hu with ⟨w₁, _, rfl, h1, ⟨w₂', _, rfl, h2, hnil⟩⟩; cases hnil
      simpa using pdaDerives_stack_comp (s₁ := [γ₁]) (s₂ := s₁) h1 h2
  exact semSym_of_derives_singleton (fun _ => rfl) hrule h
private theorem pushed_mem_pdaTailPool {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) {p q' : σ} {aOpt : Option T} {γ : Γ} {pushed : List Γ}
    (haOpt : aOpt.elim True (· ∈ T₀)) (hstep : (q', pushed) ∈ M.step p aOpt γ)
    (u : List Γ) (hu : u ∈ listTails pushed) : u ∈ pdaTailPool M T₀ := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨pushed, Finset.mem_biUnion.mpr ⟨(p, aOpt, γ),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩,
      Finset.mem_image.mpr ⟨(q', pushed), hstep, rfl⟩⟩, List.mem_toFinset.mpr hu⟩))
  cases aOpt with
  | none => exact Finset.mem_insert_self _ _
  | some _ => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haOpt)
private theorem pdaGrammar_complete_trip {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) (hsupp : ∀ p a γ, a ∉ T₀ → M.step p (some a) γ = ∅) :
    ∀ (n : ℕ) (p q : σ) (γ : Γ) (w : List T),
      PDADerivesN M n ⟨p, w, [γ]⟩ ⟨q, [], []⟩ →
      (pdaGrammar M T₀).Derives [Symbol.nonterminal (.trip p γ q)] (w.map Symbol.terminal) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro p q γ w hn; cases n with | zero => cases hn | succ m => cases hn with
      | succ hstep hrest =>
          have htail_derives : ∀ (u : List Γ), u ∈ pdaTailPool M T₀ →
              ∀ {k : ℕ}, k ≤ m → ∀ (r : σ) (w' : List T), PDADerivesN M k ⟨r, w', u⟩ ⟨q, [], []⟩ →
              (pdaGrammar M T₀).Derives [Symbol.nonterminal (.tail r u q)] (w'.map Symbol.terminal) := by
            intro u; induction u with
            | nil =>
                intro _ k _ r w' hnil; cases k with
                | zero =>
                    cases hnil
                    exact ContextFreeGrammar.Produces.single ⟨_,
                      (mem_pdaGrammarRules_iff M T₀ _).mpr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))),
                      ContextFreeRule.Rewrites.input_output⟩
                | succ _ => cases hnil with | succ hs _ => exact False.elim (not_pdaStep_nil_stack hs)
            | cons γ₁ s₁ ihu =>
                intro hpool k hk r w' hcons
                have hs₁_pool : s₁ ∈ pdaTailPool M T₀ := by
                  unfold pdaTailPool at hpool ⊢
                  rcases Finset.mem_insert.mp hpool with heq | h1
                  · cases heq; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · rcases Finset.mem_insert.mp h1 with hnil | hbi
                    · cases hnil
                    · rcases Finset.mem_biUnion.mp hbi with ⟨pushed, hpush, hmem⟩
                      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                        ⟨pushed, hpush, List.mem_toFinset.mpr (tail_mem_listTails (List.mem_toFinset.mp hmem))⟩))
                rcases pdaDerivesN_stack_split (s₁ := [γ₁]) (s₂ := s₁) hcons with
                  ⟨k₁, k₂, w₁, w₂, r_mid, hsum, rfl, d1, d2⟩
                have hhead : (pdaGrammar M T₀).Produces [Symbol.nonterminal (.tail r (γ₁ :: s₁) q)]
                    [Symbol.nonterminal (.trip r γ₁ r_mid), Symbol.nonterminal (.tail r_mid s₁ q)] :=
                  ⟨_, (mem_pdaGrammarRules_iff M T₀ _).mpr
                    (Or.inr (Or.inr (Or.inr ⟨γ₁, s₁, r, r_mid, q, hpool, rfl⟩))),
                    ContextFreeRule.Rewrites.input_output⟩
                have hcomb := ((ih k₁ (by omega) r r_mid γ₁ w₁ d1).append_right _).trans
                  ((ihu hs₁_pool (by omega) r_mid w₂ d2).append_left (w₁.map Symbol.terminal))
                rw [← List.map_append] at hcomb; exact hhead.trans_derives hcomb
          cases hstep with
          | @epsilon _ q' _ _ _ pushed heps =>
              have hpool := pushed_mem_pdaTailPool M T₀ (aOpt := none) trivial heps pushed (self_mem_listTails pushed)
              exact ContextFreeGrammar.Produces.trans_derives
                ⟨_, (mem_pdaGrammarRules_iff M T₀ _).mpr
                  (Or.inr (Or.inl ⟨p, none, γ, q', pushed, q, trivial, heps, rfl⟩)),
                  ContextFreeRule.Rewrites.input_output⟩
                (htail_derives pushed hpool le_rfl q' w (by simpa using hrest))
          | @consume _ q' a w_rest _ _ pushed hcon =>
              have haT₀ : a ∈ T₀ := by by_contra hnot; rw [hsupp p a γ hnot] at hcon; cases hcon
              have hpool := pushed_mem_pdaTailPool M T₀ (aOpt := some a) haT₀ hcon pushed (self_mem_listTails pushed)
              have hprod : (pdaGrammar M T₀).Produces [Symbol.nonterminal (.trip p γ q)]
                  [Symbol.terminal a, Symbol.nonterminal (.tail q' pushed q)] :=
                ⟨_, (mem_pdaGrammarRules_iff M T₀ _).mpr
                  (Or.inr (Or.inl ⟨p, some a, γ, q', pushed, q, haT₀, hcon, rfl⟩)),
                  ContextFreeRule.Rewrites.input_output⟩
              simpa using hprod.trans_derives
                ((htail_derives pushed hpool le_rfl q' w_rest (by simpa using hrest)).append_left [Symbol.terminal a])
/-- Completeness of `pdaGrammar M T₀`: every word accepted by `M` belongs to `(pdaGrammar M T₀).language`. -/
theorem pdaGrammar_complete {T σ Γ : Type} [Fintype σ] [Fintype Γ] (M : PDA T σ Γ) (T₀ : Finset T)
    (hsupp : ∀ p a γ, a ∉ T₀ → M.step p (some a) γ = ∅) (w : List T) (hw : w ∈ M.accepts) :
    w ∈ (pdaGrammar M T₀).language := by
  classical
  rcases hw with ⟨q, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨n, hn⟩
  exact ContextFreeGrammar.Produces.trans_derives
    ⟨_, (mem_pdaGrammarRules_iff M T₀ _).mpr (Or.inl ⟨q, rfl⟩), ContextFreeRule.Rewrites.input_output⟩
    (pdaGrammar_complete_trip M T₀ hsupp n M.start q M.startStack w hn)
/-- Every finite-state, finite-stack PDA with finite active terminal support accepts a CFL. -/
theorem pda_accepts_isContextFree {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (hsupp : ∃ T₀ : Finset T, ∀ p a γ, a ∉ T₀ → M.step p (some a) γ = ∅) :
    M.accepts.IsContextFree := by
  rcases hsupp with ⟨T₀, hT₀⟩; refine ⟨pdaGrammar M T₀, ?_⟩; ext w
  rw [ContextFreeGrammar.mem_language_iff]; exact ⟨pdaGrammar_sound M T₀ w, pdaGrammar_complete M T₀ hT₀ w⟩
/-- Every deterministic context-free language (in the endmarker PDA sense) is context-free. -/
theorem IsDeterministicContextFree.isContextFree {T : Type} {L : Language T}
    (hL : IsDeterministicContextFree L) : L.IsContextFree := by
  classical
  rcases hL with ⟨σ, Γ, _, _, M, _, hsupp, hacc⟩
  have hcfl : M.accepts.IsContextFree := pda_accepts_isContextFree M hsupp
  rw [hacc] at hcfl; rcases hcfl with ⟨g, hg⟩
  let dropSym : Symbol (T ⊕ Unit) g.NT → List (Symbol T g.NT)
    | .nonterminal A => [.nonterminal A] | .terminal (.inl a) => [.terminal a] | .terminal (.inr ()) => []
  let projRule (r : ContextFreeRule (T ⊕ Unit) g.NT) : ContextFreeRule T g.NT := ⟨r.input, r.output.flatMap dropSym⟩
  let g' : ContextFreeGrammar T := ⟨g.NT, g.initial, g.rules.image projRule⟩
  refine ⟨g', ?_⟩
  have hfwd : ∀ {u v : List (Symbol (T ⊕ Unit) g.NT)}, g.Derives u v →
      g'.Derives (u.flatMap dropSym) (v.flatMap dropSym) := by
    intro u v hd; induction hd with
    | refl => exact .refl _
    | tail _ hprod ih =>
        rcases hprod with ⟨r, hr, hrew⟩; rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
        have hstep' : g'.Produces (p.flatMap dropSym ++ [Symbol.nonterminal r.input] ++ q.flatMap dropSym)
            (p.flatMap dropSym ++ (projRule r).output ++ q.flatMap dropSym) :=
          ⟨projRule r, Finset.mem_image_of_mem _ hr, ContextFreeRule.rewrites_of_exists_parts _ _ _⟩
        have ih' : g'.Derives (u.flatMap dropSym)
            (p.flatMap dropSym ++ [Symbol.nonterminal r.input] ++ q.flatMap dropSym) := by
          simpa [List.flatMap_append, dropSym] using ih
        simpa [List.flatMap_append, projRule] using ih'.trans_produces hstep'
  let SemSym' : Symbol T g.NT → List T → Prop
    | .terminal a, w => w = [a]
    | .nonterminal A, w => ∃ x : List (T ⊕ Unit),
        g.Derives [Symbol.nonterminal A] (x.map Symbol.terminal) ∧ x.filterMap Sum.getLeft? = w
  have hbwd : ∀ r ∈ g'.rules, ∀ w, SemList SemSym' r.output w → SemSym' (.nonterminal r.input) w := by
    intro r hr w hw; rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
    have haux : ∀ (rhs : List (Symbol (T ⊕ Unit) g.NT)) (u : List T), SemList SemSym' (rhs.flatMap dropSym) u →
        ∃ y : List (T ⊕ Unit), g.Derives rhs (y.map Symbol.terminal) ∧ y.filterMap Sum.getLeft? = u := by
      intro rhs; induction rhs with
      | nil => intro u hu; cases hu; exact ⟨[], .refl _, rfl⟩
      | cons s ss ihs =>
          intro u hu; rw [List.flatMap_cons, semList_append_iff] at hu
          rcases hu with ⟨u₁, u₂, rfl, h1, h2⟩; rcases ihs u₂ h2 with ⟨y₂, hy₂, hfilt₂⟩
          cases s with
          | nonterminal A =>
              rcases h1 with ⟨_, _, rfl, ⟨y₁, hy₁, hfilt₁⟩, hnil⟩; cases hnil
              exact ⟨y₁ ++ y₂, by simpa [List.map_append] using
                (hy₁.append_right ss).trans (hy₂.append_left _), by simp [List.filterMap_append, hfilt₁, hfilt₂]⟩
          | terminal c => cases c with
            | inl a =>
                rcases h1 with ⟨_, _, rfl, ha, hnil⟩; cases ha; cases hnil
                exact ⟨Sum.inl a :: y₂, hy₂.append_left [.terminal (.inl a)], by simp [hfilt₂]⟩
            | inr _ =>
                cases h1; exact ⟨Sum.inr () :: y₂, hy₂.append_left [.terminal (.inr ())],
                  by simp [List.filterMap_cons, Sum.getLeft?, hfilt₂]⟩
    rcases haux r₀.output w hw with ⟨y, hy, hfilt⟩
    exact ⟨y, ContextFreeGrammar.Produces.trans_derives ⟨r₀, hr₀, .input_output⟩ hy, hfilt⟩
  ext w; rw [ContextFreeGrammar.mem_language_iff]; constructor
  · intro hw
    rcases semSym_of_derives_singleton (SemSym := SemSym') (fun _ => rfl) hbwd hw with ⟨x, hx, hfilt⟩
    rcases (hg ▸ hx : x ∈ (fun u : List T => endMarkerEncode u) '' L) with ⟨u, hu, rfl⟩
    have hm : ∀ v : List T, (v.map (@Sum.inl T Unit)).filterMap Sum.getLeft? = v := fun v => by
      induction v with | nil => rfl | cons a vs ihv => simp [ihv]
    have hget : (endMarkerEncode u).filterMap Sum.getLeft? = u := by
      rw [endMarkerEncode, List.filterMap_append, hm u]; simp [Sum.getLeft?]
    exact (hget ▸ hfilt) ▸ hu
  · intro hw
    have hm : ∀ v : List T, (v.map (Symbol.terminal ∘ Sum.inl)).flatMap dropSym = v.map Symbol.terminal := fun v => by
      induction v with | nil => rfl | cons a vs ihv => simp [Function.comp_apply, List.flatMap_cons, ihv, dropSym]
    have hdrop_enc : ((endMarkerEncode w).map Symbol.terminal).flatMap dropSym = w.map Symbol.terminal := by
      rw [endMarkerEncode, List.map_append, List.flatMap_append, List.map_map, hm w]; simp [dropSym]
    simpa [dropSym, hdrop_enc] using hfwd (show endMarkerEncode w ∈ g.language from hg ▸ ⟨w, hw, rfl⟩)
/-- Helper: finite active nonterminal subset of a Mathlib `ContextFreeGrammar`. -/
noncomputable def activeNT {T : Type} (g : ContextFreeGrammar T) : Finset g.NT := by
  classical
  exact insert g.initial (g.rules.biUnion fun r => insert r.input
    (r.output.filterMap fun s => match s with | .nonterminal A => some A | .terminal _ => none).toFinset)
private theorem list_split3 {α : Type} (xs : List α) (a b : ℕ) :
    xs.take a ++ (xs.drop a).take b ++ xs.drop (a + b) = xs := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
private theorem leaf_yield_flatten {N T : Type} (w : List T) :
    ((w.map (Ogden68.RawTree.leaf (N := N))).map Ogden68.RawTree.yield).flatten = w := by
  rw [List.map_map]; induction w with | nil => rfl | cons a ws ih => simp [Ogden68.RawTree.yield, ih]
private theorem rawTree_valid_to_cfg_derives {T N : Type}
    (g : ContextFreeGrammar T) (G : Ogden68.OgdenCFG N T)
    (mapSym : Ogden68.Sym N T → Symbol T g.NT) (hm_tm : ∀ a : T, mapSym (.tm a) = .terminal a)
    (hnode : ∀ (A : N) (cs : List (Ogden68.RawTree N T)), (A, cs.map Ogden68.RawTree.rootSym) ∈ G.rules →
      g.Produces [mapSym (.nt A)] ((cs.map Ogden68.RawTree.rootSym).map mapSym)) :
    ∀ t : Ogden68.RawTree N T, t.Valid G → g.Derives [mapSym t.rootSym] (t.yield.map Symbol.terminal) := by
  intro t ht; refine Ogden68.RawTree.ind (P := fun t => t.Valid G →
      g.Derives [mapSym t.rootSym] (t.yield.map Symbol.terminal)) ?_ ?_ t ht
  · intro a _; simp [Ogden68.RawTree.rootSym, Ogden68.RawTree.yield, hm_tm, ContextFreeGrammar.Derives.refl]
  · intro A cs ih hn; simp only [Ogden68.RawTree.Valid] at hn; rcases hn with ⟨hrule, hcs⟩
    have hchildren : ∀ l : List (Ogden68.RawTree N T),
        (∀ c ∈ l, g.Derives [mapSym c.rootSym] (c.yield.map Symbol.terminal)) →
        g.Derives ((l.map Ogden68.RawTree.rootSym).map mapSym)
          ((l.map Ogden68.RawTree.yield).flatten.map Symbol.terminal) := by
      intro l hl; induction l with | nil => exact .refl _ | cons c _ ihl =>
        simp only [List.map_cons, List.flatten_cons, List.map_append]
        exact ((hl c List.mem_cons_self).append_right _).trans ((ihl fun c' hc' => hl c' (by simp [hc'])).append_left _)
    simpa [Ogden68.RawTree.yield, Ogden68.RawTree.rootSym] using
      (hnode A cs hrule).trans_derives (hchildren cs fun c hc => ih c hc (hcs c hc))
private theorem cfg_derives_to_rawTree_valid {T N : Type}
    (g : ContextFreeGrammar T) (G : Ogden68.OgdenCFG N T)
    (mapSym : Ogden68.Sym N T → Symbol T g.NT) (hm_inj : Function.Injective mapSym)
    (hm_tm : ∀ a : T, mapSym (.tm a) = .terminal a)
    (hlift : ∀ r ∈ g.rules, ∃ A : N, ∃ rhs : List (Ogden68.Sym N T),
      (A, rhs) ∈ G.rules ∧ mapSym (.nt A) = .nonterminal r.input ∧ rhs.map mapSym = r.output)
    (u : List (Symbol T g.NT)) (w : List T) (hd : g.Derives u (w.map Symbol.terminal)) :
    ∃ ts : List (Ogden68.RawTree N T), ts.map (fun t => mapSym t.rootSym) = u ∧
      (∀ t ∈ ts, t.Valid G) ∧ (ts.map Ogden68.RawTree.yield).flatten = w := by
  generalize htarget : w.map Symbol.terminal = target at hd
  induction hd using Relation.ReflTransGen.head_induction_on generalizing w with
  | refl =>
      refine ⟨w.map Ogden68.RawTree.leaf, ?_, ?_, leaf_yield_flatten w⟩
      · rw [← htarget]; simp [Ogden68.RawTree.rootSym, hm_tm]
      · intro t ht; rcases List.mem_map.mp ht with ⟨a, _, rfl⟩; simp [Ogden68.RawTree.Valid]
  | head hprod _ ih =>
      rcases hprod with ⟨r, hr, hrew⟩; rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
      rcases ih w htarget with ⟨ts, hmap_ts, hval_ts, hyield_ts⟩
      rcases hlift r hr with ⟨A, rhs, hrule_G, hA_eq, hrhs_map⟩
      let ts_p := ts.take p.length; let ts_mid := (ts.drop p.length).take r.output.length
      let ts_q := ts.drop (p.length + r.output.length)
      have hts_eq : ts = ts_p ++ ts_mid ++ ts_q := (list_split3 ts p.length r.output.length).symm
      have hmap_mid : ts_mid.map (fun t => mapSym t.rootSym) = r.output := by
        simpa [ts_mid, List.map_drop, List.map_take, List.drop_append_of_le_length,
          List.take_append_of_le_length] using congrArg (fun l => (l.drop p.length).take r.output.length) hmap_ts
      have hroot_mid : ts_mid.map Ogden68.RawTree.rootSym = rhs :=
        List.map_injective_iff.mpr hm_inj (by rw [List.map_map]; exact hmap_mid.trans hrhs_map.symm)
      let node : Ogden68.RawTree N T := .node A ts_mid
      have hval_node : node.Valid G := by
        simp only [node, Ogden68.RawTree.Valid]
        exact ⟨hroot_mid ▸ hrule_G, fun c hc => hval_ts c (by rw [hts_eq]; simp [hc])⟩
      refine ⟨ts_p ++ [node] ++ ts_q, ?_, ?_, ?_⟩
      · rw [hpq]
        have hp_map : ts_p.map (fun t => mapSym t.rootSym) = p := by
          simpa [ts_p, List.map_take] using congrArg (List.take p.length) hmap_ts
        have hq_map : ts_q.map (fun t => mapSym t.rootSym) = q := by
          simpa [ts_q, List.map_drop, List.append_assoc] using congrArg (List.drop (p.length + r.output.length)) hmap_ts
        rw [List.map_append, List.map_append, hp_map, hq_map]; simp [node, Ogden68.RawTree.rootSym, hA_eq]
      · intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with (ht | rfl) | ht <;> [exact hval_ts t (by rw [hts_eq]; simp [ht]);
          exact hval_node; exact hval_ts t (by rw [hts_eq]; simp [ht])]
      · rw [← hyield_ts, hts_eq]; simp [node, Ogden68.RawTree.yield, List.flatten_append]
private theorem ogdenCFG_lang_eq_cfg {T N : Type} (g : ContextFreeGrammar T) (G : Ogden68.OgdenCFG N T)
    (mapSym : Ogden68.Sym N T → Symbol T g.NT) (hm_inj : Function.Injective mapSym)
    (hm_tm : ∀ a : T, mapSym (.tm a) = .terminal a) (hstart : mapSym (.nt G.start) = .nonterminal g.initial)
    (hnode : ∀ (A : N) (cs : List (Ogden68.RawTree N T)), (A, cs.map Ogden68.RawTree.rootSym) ∈ G.rules →
      g.Produces [mapSym (.nt A)] ((cs.map Ogden68.RawTree.rootSym).map mapSym))
    (hlift : ∀ r ∈ g.rules, ∃ A : N, ∃ rhs : List (Ogden68.Sym N T),
      (A, rhs) ∈ G.rules ∧ mapSym (.nt A) = .nonterminal r.input ∧ rhs.map mapSym = r.output) :
    ∀ w : List T, Ogden68.Lang G w ↔ w ∈ g.language := by
  intro w; rw [ContextFreeGrammar.mem_language_iff]; constructor
  · rintro ⟨t, rfl⟩
    simpa [t.root_eq, hstart, Ogden68.ParseTree.yield] using
      rawTree_valid_to_cfg_derives g G mapSym hm_tm hnode t.tree t.valid
  · intro hd
    rcases cfg_derives_to_rawTree_valid g G mapSym hm_inj hm_tm hlift
        [.nonterminal g.initial] w hd with ⟨ts, hmap, hval, hy⟩
    rcases ts with _ | ⟨t, _ | _⟩ <;> simp at hmap
    exact ⟨⟨t, hm_inj (hmap.trans hstart.symm), hval t List.mem_cons_self⟩,
      by simpa [Ogden68.ParseTree.yield] using hy⟩
/-- Bridge between Mathlib's `Language.IsContextFree` and `PNP.Ogden68.IsCFL`. -/
theorem isContextFree_iff_ogdenCFL {T : Type} (L : Language T) : L.IsContextFree ↔ PNP.Ogden68.IsCFL L := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    let N := { A : g.NT // A ∈ activeNT g }; let startN : N := ⟨g.initial, Finset.mem_insert_self _ _⟩
    let toSym : Symbol T g.NT → Ogden68.Sym N T
      | .terminal a => .tm a | .nonterminal A => if h : A ∈ activeNT g then .nt ⟨A, h⟩ else .nt startN
    let liftRule (r : ContextFreeRule T g.NT) : N × List (Ogden68.Sym N T) :=
      (if h : r.input ∈ activeNT g then ⟨r.input, h⟩ else startN, r.output.map toSym)
    let G : Ogden68.OgdenCFG N T := ⟨startN, g.rules.toList.map liftRule⟩
    let mapSym : Ogden68.Sym N T → Symbol T g.NT | .nt A => .nonterminal A.1 | .tm a => .terminal a
    have hm_inj : Function.Injective mapSym := fun x y hxy => by
      cases x <;> cases y <;> simp only [mapSym, Symbol.nonterminal.injEq, Symbol.terminal.injEq] at hxy <;>
        [exact congrArg Ogden68.Sym.nt (Subtype.ext hxy); cases hxy; cases hxy; exact congrArg Ogden68.Sym.tm hxy]
    have hact : ∀ r ∈ g.rules, r.input ∈ activeNT g ∧
        ∀ A, Symbol.nonterminal A ∈ r.output → A ∈ activeNT g := fun r hr =>
      ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩),
        fun A hA => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem
          (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.nonterminal A, hA, rfl⟩))⟩)⟩
    have hmap_to : ∀ {l : List (Symbol T g.NT)},
        (∀ A, Symbol.nonterminal A ∈ l → A ∈ activeNT g) → (l.map toSym).map mapSym = l := by
      intro l hl; rw [List.map_map]; conv_rhs => rw [← List.map_id l]
      refine List.map_congr_left fun s hs => by
        cases s with | terminal _ => rfl | nonterminal A => simp [toSym, hl A hs, mapSym]
    refine ⟨N, inferInstance, inferInstance, G, fun w =>
      ogdenCFG_lang_eq_cfg g G mapSym hm_inj (fun _ => rfl) rfl ?_ ?_ w⟩
    · intro A cs hrule; rcases List.mem_map.mp hrule with ⟨r, hr, heq⟩
      have hrm := Finset.mem_toList.mp hr; rcases hact r hrm with ⟨hin, hout⟩
      have h1 : r.input = A.1 := by simpa [liftRule, hin] using congrArg (Subtype.val ∘ Prod.fst) heq
      have h2 : (cs.map Ogden68.RawTree.rootSym).map mapSym = r.output := by
        have := congrArg (List.map mapSym ∘ Prod.snd) heq
        dsimp only [Function.comp_def, liftRule] at this; rw [← this, hmap_to hout]
      rw [h2]; simp only [mapSym, ← h1]; exact ⟨r, hrm, .input_output⟩
    · intro r hr; rcases hact r hr with ⟨hin, hout⟩
      exact ⟨⟨r.input, hin⟩, r.output.map toSym,
        List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, by simp [liftRule, hin]⟩, rfl, hmap_to hout⟩
  · rintro ⟨N, _, _, G, hG⟩
    let mapSym : Ogden68.Sym N T → Symbol T N | .nt A => .nonterminal A | .tm a => .terminal a
    have hm_inj : Function.Injective mapSym := fun x y hxy => by
      cases x <;> cases y <;> simp [mapSym] at hxy <;> simp [hxy]
    let g : ContextFreeGrammar T := ⟨N, G.start, (G.rules.map fun r => ⟨r.1, r.2.map mapSym⟩).toFinset⟩
    refine ⟨g, ?_⟩
    have heq := ogdenCFG_lang_eq_cfg g G mapSym hm_inj (fun _ => rfl) rfl
      (fun A cs hr => ⟨_, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨(A, cs.map Ogden68.RawTree.rootSym), hr, rfl⟩), .input_output⟩)
      (fun _ hr => by
        obtain ⟨r₀, hrule, heqr⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
        cases heqr; exact ⟨r₀.1, r₀.2, hrule, rfl, rfl⟩)
    ext w; exact (heq w).symm.trans (hG w)
/-- `L_anbncn` is not context-free in Mathlib's `Language.IsContextFree` sense. -/
theorem not_isContextFree_anbncn : ¬ Language.IsContextFree PNP.Ogden68.L_anbncn :=
  fun h => PNP.Ogden68.not_isCFL_anbncn ((isContextFree_iff_ogdenCFL PNP.Ogden68.L_anbncn).mp h)
/-- The singleton empty-word language `1 = {[]}` is context-free over any alphabet `T`. -/
theorem isContextFree_one (T : Type) : (1 : Language T).IsContextFree := by
  let g_one : ContextFreeGrammar T := ⟨Unit, (), {⟨(), []⟩}⟩
  refine ⟨g_one, ?_⟩
  let SemSym : Symbol T Unit → List T → Prop | .terminal a, w => w = [a] | .nonterminal (), w => w = []
  have hrule : ∀ r ∈ g_one.rules, ∀ w, SemList SemSym r.output w → SemSym (.nonterminal r.input) w :=
    fun r hr _ hw => by rcases Finset.mem_singleton.mp hr with rfl; exact hw
  ext w; rw [ContextFreeGrammar.mem_language_iff, Language.mem_one]
  exact ⟨fun hd => semSym_of_derives_singleton (SemSym := SemSym) (fun _ => rfl) hrule hd,
    fun h => h ▸ ContextFreeGrammar.Produces.single ⟨⟨(), []⟩, Finset.mem_singleton_self _, .input_output⟩⟩
/-- Positive-exponent `{a^n b^n c^n | n ≥ 1}` is not context-free. -/
theorem not_isContextFree_anbncn_pos :
    ¬ Language.IsContextFree { w : List PNP.Ogden68.Alpha3 | ∃ n : ℕ, 1 ≤ n ∧ w = PNP.Ogden68.word3 n n n } := by
  let Lpos : Language PNP.Ogden68.Alpha3 := { w | ∃ n : ℕ, 1 ≤ n ∧ w = PNP.Ogden68.word3 n n n }
  change ¬ Language.IsContextFree Lpos; intro h
  have hunion := PNP.GG69AFLExamplesAndSeparationTheorem.cfl_closed_union h (isContextFree_one PNP.Ogden68.Alpha3)
  have heq : Lpos + (1 : Language PNP.Ogden68.Alpha3) = PNP.Ogden68.L_anbncn := by
    ext w; rw [Language.mem_add, Language.mem_one]; constructor
    · rintro (⟨n, _, rfl⟩ | rfl) <;> [exact ⟨n, rfl⟩; exact ⟨0, rfl⟩]
    · rintro ⟨n, rfl⟩; cases n with | zero => exact Or.inr rfl | succ m => exact Or.inl ⟨m + 1, Nat.succ_pos m, rfl⟩
  rw [heq] at hunion; exact not_isContextFree_anbncn hunion
end PDACFGBridge

/-! ## Section 2: Ginsburg–Greibach (1966) Binary `|Σ| = 2` (`Fin 2`) `DCFL ⊊ CFL` Separation -/
section StackSummaries
/-- Determinism split for prefix-shared pushdown runs: if a deterministic PDA accepts both `x ++ y`
and `x ++ z` from `(q, s)`, then both runs pass through the same configuration `(q', [], s')` upon
exhausting `x`. -/
theorem pda_det_prefix_split {T σ Γ : Type} {M : PDA T σ Γ} (hdet : M.IsDeterministic) :
    ∀ (N : ℕ) (n₁ n₂ : ℕ) (q : σ) (s : List Γ) (x y z : List T) (r₁ r₂ : σ),
      n₁ + n₂ ≤ N →
      PDADerivesN M n₁ ⟨q, x ++ y, s⟩ ⟨r₁, [], []⟩ →
      PDADerivesN M n₂ ⟨q, x ++ z, s⟩ ⟨r₂, [], []⟩ →
      ∃ (q' : σ) (s' : List Γ),
        PDADerives M ⟨q, x, s⟩ ⟨q', [], s'⟩ ∧
        PDADerives M ⟨q', y, s'⟩ ⟨r₁, [], []⟩ ∧
        PDADerives M ⟨q', z, s'⟩ ⟨r₂, [], []⟩ := by
  intro N; induction N with
  | zero =>
      intro n₁ n₂ q s x y z r₁ r₂ hle h1 h2; obtain ⟨rfl, rfl⟩ : n₁ = 0 ∧ n₂ = 0 := ⟨by omega, by omega⟩
      generalize hu1 : (⟨q, x ++ y, s⟩ : PDAConfig T σ Γ) = u1 at h1; cases h1
      have hx0 : x = [] := by cases x <;> [rfl; exact absurd (congrArg PDAConfig.input hu1) (by simp)]
      have hy0 : y = [] := by subst hx0; cases y <;> [rfl; exact absurd (congrArg PDAConfig.input hu1) (by simp)]
      subst hx0 hy0; have hs0 : s = [] := congrArg PDAConfig.stack hu1
      have hqr : q = r₁ := congrArg PDAConfig.state hu1; subst hs0 hqr
      exact ⟨q, [], Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, (pdaDerives_iff_exists_n M).mpr ⟨0, h2⟩⟩
  | succ N ih =>
      intro n₁ n₂ q s x y z r₁ r₂ hle h1 h2; cases x with
      | nil => exact ⟨q, s, Relation.ReflTransGen.refl,
          (pdaDerives_iff_exists_n M).mpr ⟨n₁, h1⟩, (pdaDerives_iff_exists_n M).mpr ⟨n₂, h2⟩⟩
      | cons a xs =>
          generalize hu1 : (⟨q, (a :: xs) ++ y, s⟩ : PDAConfig T σ Γ) = u1 at h1; cases h1 with
          | zero => exact absurd (congrArg PDAConfig.input hu1) (by simp)
          | @succ m₁ _ _ _ hst1 hrem1 =>
              generalize hu2 : (⟨q, (a :: xs) ++ z, s⟩ : PDAConfig T σ Γ) = u2 at h2; cases h2 with
              | zero => exact absurd (congrArg PDAConfig.input hu2) (by simp)
              | @succ m₂ _ _ _ hst2 hrem2 =>
                  rcases hdet with ⟨heps, hcons, hexcl⟩; subst hu1 hu2
                  cases hst1 with
                  | @epsilon _ q1 _ γ s1 p1 hs1 => cases hst2 with
                    | @epsilon _ q2 _ _ s2 p2 hs2 =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.card_le_one.mp (heps q γ) _ hs1 _ hs2)
                        rcases ih m₁ m₂ q1 (p1 ++ s1) (a :: xs) y z r₁ r₂ (by omega) hrem1
                            hrem2 with ⟨q', s', hx, hy, hz⟩
                        exact ⟨q', s', Relation.ReflTransGen.head (PDAStep.epsilon hs1) hx, hy, hz⟩
                    | @consume _ _ _ _ _ _ p2 hs2 => rw [hexcl q γ ⟨(q1, p1), hs1⟩ a] at hs2; cases hs2
                  | @consume _ q1 _ _ γ s1 p1 hs1 => cases hst2 with
                    | @epsilon _ q2 _ _ _ p2 hs2 => rw [hexcl q γ ⟨(q2, p2), hs2⟩ a] at hs1; cases hs1
                    | @consume _ q2 _ _ _ _ p2 hs2 =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.card_le_one.mp (hcons q a γ) _ hs1 _ hs2)
                        rcases ih m₁ m₂ q1 (p1 ++ s1) xs y z r₁ r₂ (by omega) hrem1
                            hrem2 with ⟨q', s', hx, hy, hz⟩
                        exact ⟨q', s', Relation.ReflTransGen.head (PDAStep.consume hs1) hx, hy, hz⟩
/-- Splitting an emptying run from `γ :: s` at the first instant `γ` is completely popped. -/
theorem pdaDerives_cons_nil {T σ Γ : Type} {M : PDA T σ Γ} {q r : σ} {w : List T} {γ : Γ} {s : List Γ}
    (h : PDADerives M ⟨q, w, γ :: s⟩ ⟨r, [], []⟩) :
    ∃ (w₁ w₂ : List T) (q' : σ), w = w₁ ++ w₂ ∧ PDADerives M ⟨q, w₁, [γ]⟩ ⟨q', [], []⟩ ∧
      PDADerives M ⟨q', w₂, s⟩ ⟨r, [], []⟩ := pdaDerives_stack_split (s₁ := [γ]) (s₂ := s) h
/-- Finite stack summary tracking empty-input, DFA-coupled word, and end-accept relations. -/
structure QuotSummary (σ Q : Type) where
  -- Pairs `(p, r)` emptying the stack on empty input.
  epsRel : Finset (σ × σ)
  -- Quadruples `(p, d1, r, d2)` emptying the stack while advancing DFA `D` from `d1` to `d2`.
  wordRel : Finset (σ × Q × σ × Q)
  -- Pairs `(p, d1)` where some DFA-accepted suffix empties the stack together with `$`.
  endRel : Finset (σ × Q)
instance instDecidableEqQuotSummary {σ Q : Type} [DecidableEq σ] [DecidableEq Q] : DecidableEq (QuotSummary σ Q)
  | ⟨p1, w1, e1⟩, ⟨p2, w2, e2⟩ => decidable_of_iff (p1 = p2 ∧ w1 = w2 ∧ e1 = e2)
      ⟨fun ⟨rfl, rfl, rfl⟩ => rfl, fun he => by cases he; exact ⟨rfl, rfl, rfl⟩⟩
instance instFintypeQuotSummary {σ Q : Type} [Fintype σ] [DecidableEq σ] [Fintype Q] [DecidableEq Q] :
    Fintype (QuotSummary σ Q) :=
  Fintype.ofEquiv (Finset (σ × σ) × Finset (σ × Q × σ × Q) × Finset (σ × Q))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
/-- Wrapped stack cell bundling symbol, current quotient summary, and strictly-below summary. -/
structure QuotCell (σ Q Γ : Type) where
  -- Pushdown stack symbol.
  sym : Γ
  -- Finite quotient summary of `sym :: tail`.
  cur : QuotSummary σ Q
  -- Finite quotient summary of `tail`.
  below : QuotSummary σ Q
instance instDecidableEqQuotCell {σ Q Γ : Type} [DecidableEq σ] [DecidableEq Q] [DecidableEq Γ] :
    DecidableEq (QuotCell σ Q Γ)
  | ⟨s1, c1, b1⟩, ⟨s2, c2, b2⟩ => decidable_of_iff (s1 = s2 ∧ c1 = c2 ∧ b1 = b2)
      ⟨fun ⟨rfl, rfl, rfl⟩ => rfl, fun he => by cases he; exact ⟨rfl, rfl, rfl⟩⟩
instance instFintypeQuotCell {σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] : Fintype (QuotCell σ Q Γ) :=
  Fintype.ofEquiv (Γ × QuotSummary σ Q × QuotSummary σ Q)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
/-- Quotient summary of the empty stack `[]`. -/
def emptyQuotSummary (σ Q : Type) [Fintype σ] [DecidableEq σ] [Fintype Q] [DecidableEq Q] :
    QuotSummary σ Q where
  epsRel := Finset.univ.filter fun p => p.1 = p.2
  wordRel := Finset.univ.filter fun x => x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2
  endRel := ∅
/-- Extend a quotient summary `S` by pushing `γ`. -/
noncomputable def consQuotSummary {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q)
    (γ : Γ) (S : QuotSummary σ Q) : QuotSummary σ Q := by
  classical
  exact
    { epsRel := Finset.univ.filter fun p => ∃ q', PDADerives M ⟨p.1, [], [γ]⟩ ⟨q', [], []⟩ ∧ (q', p.2) ∈ S.epsRel
      wordRel := Finset.univ.filter fun x => ∃ (q : σ) (d2 : Q),
        (∃ y1 : List T, D.evalFrom x.2.1 y1 = d2 ∧ PDADerives M ⟨x.1, y1.map Sum.inl, [γ]⟩ ⟨q, [], []⟩) ∧
        (q, d2, x.2.2.1, x.2.2.2) ∈ S.wordRel
      endRel := Finset.univ.filter fun x =>
        (∃ (q : σ) (d2 : Q) (r : σ), d2 ∈ D.accept ∧ (∃ y1 : List T, D.evalFrom x.2 y1 = d2 ∧
            PDADerives M ⟨x.1, y1.map Sum.inl ++ [Sum.inr ()], [γ]⟩ ⟨q, [], []⟩) ∧ (q, r) ∈ S.epsRel) ∨
        (∃ (q : σ) (d2 : Q), (∃ y1 : List T, D.evalFrom x.2 y1 = d2 ∧
          PDADerives M ⟨x.1, y1.map Sum.inl, [γ]⟩ ⟨q, [], []⟩) ∧ (q, d2) ∈ S.endRel) }
/-- Recursive quotient summary of stack `s`. -/
noncomputable def quotSummaryOfStack {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) :
    List Γ → QuotSummary σ Q
  | [] => emptyQuotSummary σ Q
  | γ :: s => consQuotSummary M D γ (quotSummaryOfStack M D s)
private theorem split_map_inl {T U : Type} :
    ∀ {y : List T} {w1 w2 : List (T ⊕ U)},
      y.map Sum.inl = w1 ++ w2 →
      ∃ y1 y2 : List T, y = y1 ++ y2 ∧ w1 = y1.map Sum.inl ∧ w2 = y2.map Sum.inl
  | y, [], w2, h => ⟨[], y, rfl, rfl, h.symm⟩
  | [], _ :: _, _, h => by cases h
  | a :: y', x :: w1', w2, h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases split_map_inl htail with ⟨y1, y2, rfl, rfl, rfl⟩
      exact ⟨a :: y1, y2, rfl, rfl, rfl⟩
private theorem split_map_inl_end {T U : Type} :
    ∀ {y : List T} {u : U} {w1 w2 : List (T ⊕ U)},
      y.map Sum.inl ++ [Sum.inr u] = w1 ++ w2 →
      (w1 = y.map Sum.inl ++ [Sum.inr u] ∧ w2 = []) ∨
      ∃ y1 y2 : List T, y = y1 ++ y2 ∧ w1 = y1.map Sum.inl ∧ w2 = y2.map Sum.inl ++ [Sum.inr u]
  | y, u, [], w2, h => Or.inr ⟨[], y, rfl, rfl, by simpa using h.symm⟩
  | [], u, x :: w1', w2, h => by
      simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, hnil⟩ := h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil.symm; exact Or.inl ⟨rfl, rfl⟩
  | a :: y', u, x :: w1', w2, h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases split_map_inl_end htail with ⟨rfl, rfl⟩ | ⟨y1, y2, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨a :: y1, y2, rfl, rfl, rfl⟩
/-- Exact characterization of `quotSummaryOfStack`. -/
theorem quotSummaryOfStack_spec {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) (s : List Γ) :
    (∀ p r, (p, r) ∈ (quotSummaryOfStack M D s).epsRel ↔ PDADerives M ⟨p, [], s⟩ ⟨r, [], []⟩) ∧
    (∀ p d1 r d2, (p, d1, r, d2) ∈ (quotSummaryOfStack M D s).wordRel ↔
      ∃ y : List T, D.evalFrom d1 y = d2 ∧ PDADerives M ⟨p, y.map Sum.inl, s⟩ ⟨r, [], []⟩) ∧
    (∀ p d1, (p, d1) ∈ (quotSummaryOfStack M D s).endRel ↔ ∃ y : List T, D.evalFrom d1 y ∈ D.accept ∧
        ∃ r, PDADerives M ⟨p, y.map Sum.inl ++ [Sum.inr ()], s⟩ ⟨r, [], []⟩) := by
  classical
  induction s with
  | nil =>
      refine ⟨fun p r => ?_, fun p d1 r d2 => ?_, fun p d1 => ?_⟩
      · simp only [quotSummaryOfStack, emptyQuotSummary, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h ▸ Relation.ReflTransGen.refl,
          fun hd => (congrArg PDAConfig.state (pdaDerives_nil_stack_eq hd)).symm⟩
      · simp only [quotSummaryOfStack, emptyQuotSummary, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, Relation.ReflTransGen.refl⟩
        · rintro ⟨y, hy, hd⟩; have h0 := pdaDerives_nil_stack_eq hd
          have hy0 : y = [] := (List.map_eq_nil_iff (f := @Sum.inl T Unit)).mp
            (by simpa using (congrArg PDAConfig.input h0).symm)
          subst hy0; exact ⟨(congrArg PDAConfig.state h0).symm, hy⟩
      · simp only [quotSummaryOfStack, emptyQuotSummary, Finset.notMem_empty, false_iff, not_exists]
        rintro y ⟨_, r, hd⟩; have hi := congrArg PDAConfig.input (pdaDerives_nil_stack_eq hd); simp at hi
  | cons γ t ih =>
      rcases ih with ⟨ihEps, ihW, ihE⟩
      refine ⟨fun p r => ?_, fun p d1 r d3 => ?_, fun p d1 => ?_⟩
      · simp only [quotSummaryOfStack, consQuotSummary, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, h1, h2⟩; exact pdaDerives_stack_comp h1 ((ihEps q r).mp h2)
        · intro h; rcases pdaDerives_cons_nil h with ⟨w₁, w₂, q, hw, h1, h2⟩
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hw.symm; exact ⟨q, h1, (ihEps q r).mpr h2⟩
      · simp only [quotSummaryOfStack, consQuotSummary, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, d2, ⟨y1, hd2, h1⟩, hw⟩; rcases (ihW q d2 r d3).mp hw with ⟨y2, hd3, h2⟩
          exact ⟨y1 ++ y2, by rw [DFA.evalFrom_of_append, hd2, hd3],
            by simpa [List.map_append] using pdaDerives_stack_comp h1 h2⟩
        · rintro ⟨y, hy, h⟩; rcases pdaDerives_cons_nil h with ⟨w1, w2, q, hw, h1, h2⟩
          rcases split_map_inl hw with ⟨y1, y2, rfl, rfl, rfl⟩
          exact ⟨q, D.evalFrom d1 y1, ⟨y1, rfl, h1⟩,
            (ihW q _ r d3).mpr ⟨y2, by simpa [DFA.evalFrom_of_append] using hy, h2⟩⟩
      · simp only [quotSummaryOfStack, consQuotSummary, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨q, d2, r, hacc, ⟨y1, hd2, h1⟩, he⟩ | ⟨q, d2, ⟨y1, hd2, h1⟩, hw⟩)
          · exact ⟨y1, hd2 ▸ hacc, r, by simpa using pdaDerives_stack_comp h1 ((ihEps q r).mp he)⟩
          · rcases (ihE q d2).mp hw with ⟨y2, hd3, r, h2⟩
            exact ⟨y1 ++ y2, by simpa [DFA.evalFrom_of_append, hd2] using hd3, r,
              by simpa [List.map_append, List.append_assoc] using pdaDerives_stack_comp h1 h2⟩
        · rintro ⟨y, hy, r, h⟩; rcases pdaDerives_cons_nil h with ⟨w1, w2, q, hw, h1, h2⟩
          rcases split_map_inl_end hw with ⟨rfl, rfl⟩ | ⟨y1, y2, rfl, rfl, rfl⟩
          · exact Or.inl ⟨q, D.evalFrom d1 y, r, hy, ⟨y, rfl, h1⟩, (ihEps q r).mpr h2⟩
          · exact Or.inr ⟨q, D.evalFrom d1 y1, ⟨y1, rfl, h1⟩,
              (ihE q _).mpr ⟨y2, by simpa [DFA.evalFrom_of_append] using hy, r, h2⟩⟩
/-- Quotient stack invariant matching `Option (QuotCell σ Q Γ)` against `s : List Γ`. -/
inductive QuotTagged {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) :
    List (Option (QuotCell σ Q Γ)) → List Γ → Prop where
  | base : QuotTagged M D [none] []
  | push {γ : Γ} {ts : List (Option (QuotCell σ Q Γ))} {s : List Γ} :
      QuotTagged M D ts s →
      QuotTagged M D (some ⟨γ, quotSummaryOfStack M D (γ :: s), quotSummaryOfStack M D s⟩ :: ts)
        (γ :: s)
/-- Build wrapped stack cells pushing `gs` above `S_below`. -/
noncomputable def buildQuotPushed {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q)
    (S_below : QuotSummary σ Q) : List Γ → List (Option (QuotCell σ Q Γ))
  | [] => []
  | γ :: gs =>
      let tail := buildQuotPushed M D S_below gs
      let sTail := match tail with | some c :: _ => c.cur | _ => S_below
      some ⟨γ, consQuotSummary M D γ sTail, sTail⟩ :: tail
/-- Pushing `buildQuotPushed` onto a `QuotTagged` stack yields a `QuotTagged` stack for `gs ++ s`. -/
theorem quotTagged_buildPushed {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q)
    {ts : List (Option (QuotCell σ Q Γ))} {s : List Γ}
    (hts : QuotTagged M D ts s) (gs : List Γ) :
    QuotTagged M D (buildQuotPushed M D (quotSummaryOfStack M D s) gs ++ ts) (gs ++ s) := by
  have hhd : ∀ ps : List Γ,
      (match buildQuotPushed M D (quotSummaryOfStack M D s) ps with
        | some c :: _ => c.cur
        | _ => quotSummaryOfStack M D s) = quotSummaryOfStack M D (ps ++ s) := by
    intro ps; induction ps with | nil => rfl | cons g _ ih => simp [buildQuotPushed, quotSummaryOfStack, ih]
  induction gs with
  | nil => exact hts
  | cons g gs' ih =>
      simp only [buildQuotPushed, List.cons_append, hhd gs']; exact QuotTagged.push ih
/-- Singleton DFA accepting solely `[]`, used to specialize `QuotSummary.endRel` to zero-word
endmarker acceptance in `summarySplitPDA`. -/
def nilDFA (T : Type) : DFA T Bool where
  step _ _ := false
  start := true
  accept := {true}
private theorem nilDFA_evalFrom_false {T : Type} (zs : List T) :
    (nilDFA T).evalFrom false zs = false := by
  induction zs with | nil => rfl | cons _ _ ih => simpa [DFA.evalFrom, nilDFA] using ih
private theorem nilDFA_eval_eq_true_iff {T : Type} :
    ∀ y : List T, (nilDFA T).evalFrom true y ∈ (nilDFA T).accept ↔ y = []
  | [] => by simp [nilDFA, DFA.evalFrom]
  | _ :: ys => by
      simp only [nilDFA, DFA.evalFrom, Set.mem_singleton_iff, List.cons_ne_nil, iff_false, Bool.not_eq_true]
      exact nilDFA_evalFrom_false ys
end StackSummaries
section BinarySeparation
/-- Binary zero terminal `0 : Fin 2`. -/
abbrev b0 : Fin 2 := 0
/-- Binary one terminal `1 : Fin 2`. -/
abbrev b1 : Fin 2 := 1
/-- Language `{ 0^n 1^n | n ≥ 1 }` over `Fin 2`. -/
def L_n1n : Language (Fin 2) :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n b0 ++ List.replicate n b1 }
/-- Language `{ 0^n 1^{2n} | n ≥ 1 }` over `Fin 2`. -/
def L_n2nOnly : Language (Fin 2) :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n b0 ++ List.replicate (2 * n) b1 }
/-- Ginsburg–Greibach binary separation language `{ 0^n 1^n } ∪ { 0^n 1^{2n} }` (`n ≥ 1`). -/
def L_n2n : Language (Fin 2) := L_n1n + L_n2nOnly
/-- Binary even-length palindrome language `{ u ++ u.reverse | u : List (Fin 2) }`. -/
def L_evenPal : Language (Fin 2) :=
  { w | ∃ u : List (Fin 2), w = u ++ u.reverse }
/-- Helper: `SemList` over `List.replicate k (.terminal c)` forces word equality `w = replicate k c`. -/
private theorem semList_replicate_terminal {T NT : Type}
    {SemSym : Symbol T NT → List T → Prop}
    (hT : ∀ c w, SemSym (.terminal c) w → w = [c]) :
    ∀ (k : ℕ) (c : T) (w : List T),
      SemList SemSym (List.replicate k (.terminal c)) w → w = List.replicate k c
  | 0, _, _, hw => hw
  | k + 1, c, _, ⟨w₁, w₂, rfl, h1, h2⟩ => by
      rw [hT c w₁ h1, semList_replicate_terminal hT k c w₂ h2, List.replicate_succ]; rfl
/-- Parameterized binary CFG witnessing `IsContextFree` for `{ 0^n 1^{k * n} | n ≥ 1 }`. -/
private theorem isContextFree_rep0_rep1_mul (k : ℕ) :
    Language.IsContextFree ({ w : List (Fin 2) |
      ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n b0 ++ List.replicate (k * n) b1 } :
      Language (Fin 2)) := by
  let L : Language (Fin 2) :=
    { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n b0 ++ List.replicate (k * n) b1 }
  let rRec : ContextFreeRule (Fin 2) Unit := ⟨(), [.terminal b0, .nonterminal ()] ++ List.replicate k (.terminal b1)⟩
  let rBase : ContextFreeRule (Fin 2) Unit := ⟨(), [.terminal b0] ++ List.replicate k (.terminal b1)⟩
  let g : ContextFreeGrammar (Fin 2) := ⟨Unit, (), {rRec, rBase}⟩
  refine ⟨g, ?_⟩
  let SemSym : Symbol (Fin 2) Unit → List (Fin 2) → Prop
    | .terminal c, w => w = [c] | .nonterminal (), w => w ∈ L
  have hrule : ∀ r ∈ g.rules, ∀ w, SemList SemSym r.output w → SemSym (.nonterminal r.input) w := by
    intro r hr w hw; simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rcases hw with ⟨_, _, rfl, rfl, _, t2, rfl, ⟨n, hn, rfl⟩, ht2⟩
      rw [semList_replicate_terminal (SemSym := SemSym) (fun _ _ h => h) k b1 t2 ht2]
      have hrepk : List.replicate (k * n) b1 ++ List.replicate k b1 =
          List.replicate (k * (n + 1)) b1 := by rw [mul_add, mul_one, List.replicate_add]
      exact ⟨n + 1, by omega, by simp only [List.append_assoc, List.replicate_succ, hrepk]; rfl⟩
    · rcases hw with ⟨_, _, rfl, rfl, ht1⟩
      rw [semList_replicate_terminal (SemSym := SemSym) (fun _ _ h => h) k b1 _ ht1]
      exact ⟨1, le_refl 1, by simp⟩
  ext w; rw [ContextFreeGrammar.mem_language_iff]; constructor
  · exact semSym_of_derives_singleton (fun _ => rfl) hrule
  · rintro ⟨n, hn, rfl⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hrow : (List.replicate (m + 1) b0 ++ List.replicate (k * (m + 1)) b1).map
        (Symbol.terminal (N := Unit)) =
        List.replicate (m + 1) (.terminal b0) ++ List.replicate (k * (m + 1)) (.terminal b1) := by
      simp [List.map_append]
    rw [hrow]; clear hrow
    induction m with
    | zero =>
        rw [Nat.mul_one]
        exact ContextFreeGrammar.Produces.single ⟨rBase, by simp [g], ContextFreeRule.Rewrites.input_output⟩
    | succ m' ih =>
        have hstep : g.Produces [.nonterminal ()]
            ([.terminal b0, .nonterminal ()] ++ List.replicate k (.terminal b1)) :=
          ⟨rRec, by simp [g], ContextFreeRule.Rewrites.input_output⟩
        have hmid := ((ih (Nat.succ_pos m')).append_left [.terminal b0]).append_right
          (List.replicate k (.terminal b1))
        have hrepk : List.replicate (k * (m' + 1)) (Symbol.terminal (N := Unit) b1) ++
            List.replicate k (.terminal b1) = List.replicate (k * (m' + 2)) (.terminal b1) := by
          rw [show k * (m' + 2) = k * (m' + 1) + k by ring, List.replicate_add]
        exact hstep.trans_derives (by simpa [List.append_assoc, List.replicate_succ, hrepk] using hmid)
/-- `{ 0^n 1^n | n ≥ 1 }` is context-free over `Fin 2`. -/
theorem isContextFree_L_n1n : L_n1n.IsContextFree := by simpa [L_n1n] using isContextFree_rep0_rep1_mul 1
/-- `{ 0^n 1^{2n} | n ≥ 1 }` is context-free over `Fin 2`. -/
theorem isContextFree_L_n2nOnly : L_n2nOnly.IsContextFree := isContextFree_rep0_rep1_mul 2
/-- Binary `L_n2n` is context-free over `Fin 2`. -/
theorem isContextFree_L_n2n : L_n2n.IsContextFree :=
  PNP.GG69AFLExamplesAndSeparationTheorem.cfl_closed_union
    isContextFree_L_n1n isContextFree_L_n2nOnly
/-- Binary even-length palindromes `L_evenPal` are context-free over `Fin 2`. -/
theorem isContextFree_L_evenPal : L_evenPal.IsContextFree := by
  let g : ContextFreeGrammar (Fin 2) :=
    ⟨Unit, (), {⟨(), []⟩, ⟨(), [.terminal b0, .nonterminal (), .terminal b0]⟩,
      ⟨(), [.terminal b1, .nonterminal (), .terminal b1]⟩}⟩
  refine ⟨g, ?_⟩
  let SemSym : Symbol (Fin 2) Unit → List (Fin 2) → Prop
    | .terminal c, w => w = [c] | .nonterminal (), w => w ∈ L_evenPal
  have hrule : ∀ r ∈ g.rules, ∀ w, SemList SemSym r.output w → SemSym (.nonterminal r.input) w := by
    intro r hr w hw; simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · obtain rfl : w = [] := hw; exact ⟨[], rfl⟩
    · rcases hw with ⟨_, _, rfl, rfl, _, t2, rfl, ⟨u, rfl⟩, _, t3, rfl, h2, h3⟩
      cases h3; cases h2; exact ⟨b0 :: u, by simp [List.append_assoc]⟩
    · rcases hw with ⟨_, _, rfl, rfl, _, t2, rfl, ⟨u, rfl⟩, _, t3, rfl, h2, h3⟩
      cases h3; cases h2; exact ⟨b1 :: u, by simp [List.append_assoc]⟩
  ext w; rw [ContextFreeGrammar.mem_language_iff]; constructor
  · exact semSym_of_derives_singleton (fun _ => rfl) hrule
  · rintro ⟨u, rfl⟩; induction u with
    | nil => exact ContextFreeGrammar.Produces.single ⟨⟨(), []⟩, by simp [g], ContextFreeRule.Rewrites.input_output⟩
    | cons x us ih =>
        have hmem : ⟨(), [.terminal x, .nonterminal (), .terminal x]⟩ ∈ g.rules := by
          obtain ⟨v, hv⟩ := x; match v, hv with | 0, _ | 1, _ => simp [g]
        exact ContextFreeGrammar.Produces.trans_derives ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
          (by simpa [List.reverse_cons, List.append_assoc] using
            (ih.append_left [.terminal x]).append_right [.terminal x])
/-- Bounded buffer of length at most `2` over `Fin 2` for unified `summarySplitPDA` chunks. -/
inductive SmallBuf where
  -- Empty buffer `[]`.
  | empty : SmallBuf
  -- Singleton buffer `[x]`.
  | one (x : Fin 2) : SmallBuf
  -- Two-symbol buffer `[x, y]`.
  | two (x y : Fin 2) : SmallBuf
  deriving DecidableEq
instance instFintypeSmallBuf : Fintype SmallBuf :=
  Fintype.ofEquiv (Unit ⊕ Fin 2 ⊕ (Fin 2 × Fin 2))
    { toFun := fun | .inl () => .empty | .inr (.inl x) => .one x | .inr (.inr (x, y)) => .two x y
      invFun := fun | .empty => .inl () | .one x => .inr (.inl x) | .two x y => .inr (.inr (x, y))
      left_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr ⟨_, _⟩) => rfl
      right_inv := fun | .empty => rfl | .one _ => rfl | .two _ _ => rfl }
/-- Decode a `SmallBuf` to its underlying binary list. -/
def SmallBuf.toList : SmallBuf → List (Fin 2)
  | .empty => [] | .one x => [x] | .two x y => [x, y]
/-- Repeat `b.toList` `n` times. -/
def repeatBuf (b : SmallBuf) : ℕ → List (Fin 2)
  | 0 => [] | n + 1 => b.toList ++ repeatBuf b n
/-- Phases of the nondeterministic split PDA reducing `{a^n b^n c^n | n ≥ 1}` to a binary DPDA. -/
inductive SplitPhase where
  -- Initial phase before reading the first `.a`.
  | pA0
  -- Phase after reading at least one `.a`.
  | pA
  -- Gap phase between `.a`s and first `.b`.
  | pG1
  -- Phase after reading at least one `.b`.
  | pB
  -- Gap phase between `.b`s and first `.c` (after passing `endRel` check).
  | pG2
  -- Phase after reading at least one `.c`.
  | pC
  deriving DecidableEq
instance instFintypeSplitPhase : Fintype SplitPhase :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i with
        | ⟨0, _⟩ => .pA0 | ⟨1, _⟩ => .pA | ⟨2, _⟩ => .pG1
        | ⟨3, _⟩ => .pB | ⟨4, _⟩ => .pG2 | ⟨5, _⟩ => .pC
      invFun := fun ph => match ph with
        | .pA0 => 0 | .pA => 1 | .pG1 => 2 | .pB => 3 | .pG2 => 4 | .pC => 5
      left_inv := fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
      right_inv := fun ph => by cases ph <;> rfl }
/-- Control states of the unified `summarySplitPDA`. -/
inductive SplitState (σ : Type) where
  -- Bootstrap state pushing `M.startStack` above the bottom sentinel `none`.
  | startInit
  -- Active simulation state with phase, simulated `M`-state, and pending `SmallBuf`.
  | feed (ph : SplitPhase) (q : σ) (rem : SmallBuf)
  -- Post-endmarker `ε`-popping state draining `M`'s stack and bottom sentinel.
  | finishing (q : σ)
  deriving DecidableEq
instance instFintypeSplitState {σ : Type} [Fintype σ] [DecidableEq σ] : Fintype (SplitState σ) :=
  Fintype.ofEquiv (Unit ⊕ (SplitPhase × σ × SmallBuf) ⊕ σ)
    { toFun := fun x => match x with
        | .inl () => .startInit | .inr (.inl (ph, q, rem)) => .feed ph q rem
        | .inr (.inr q) => .finishing q
      invFun := fun s => match s with
        | .startInit => .inl () | .feed ph q rem => .inr (.inl (ph, q, rem))
        | .finishing q => .inr (.inr q)
      left_inv := fun x => by rcases x with _ | ⟨_, _, _⟩ | _ <;> rfl
      right_inv := fun s => by cases s <;> rfl }
/-- Unified nondeterministic `PDA Ogden68.Alpha3` checking that on `a^i b^j c^k` (`1 ≤ i, j, k`),
a candidate DPDA `M` accepts both `h0^i ++ g1 ++ h1^j` (at the `pB → pG2` boundary via `endRel`)
and `h0^i ++ g1 ++ h1^j ++ g2 ++ h2^k`. -/
noncomputable def summarySplitPDA {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] (M : PDA (Fin 2 ⊕ Unit) σ Γ) (h0 g1 h1 g2 h2 : SmallBuf) :
    PDA PNP.Ogden68.Alpha3 (SplitState σ) (Option (QuotCell σ Bool Γ)) where
  start := .startInit
  startStack := none
  step s aOpt top :=
    match s, aOpt, top with
    | .startInit, none, none =>
        {(.feed .pA0 M.start .empty,
          buildQuotPushed M (nilDFA _) (emptyQuotSummary σ Bool) [M.startStack] ++ [none])}
    | .feed ph q rem, none, some cell =>
        let epsM := (M.step q none cell.sym).image
          fun p => (.feed ph p.1 rem, buildQuotPushed M (nilDFA _) cell.below p.2)
        let bufStep := match rem with
          | .one x => (M.step q (some (.inl x)) cell.sym).image
              fun p => (.feed ph p.1 .empty, buildQuotPushed M (nilDFA _) cell.below p.2)
          | .two x y => (M.step q (some (.inl x)) cell.sym).image
              fun p => (.feed ph p.1 (.one y), buildQuotPushed M (nilDFA _) cell.below p.2)
          | .empty => match ph with
              | .pA => {(.feed .pG1 q g1, [top])}
              | .pB => if (q, true) ∈ cell.cur.endRel then {(.feed .pG2 q g2, [top])} else ∅
              | .pC => (M.step q (some (.inr ())) cell.sym).image
                  fun p => (.finishing p.1, buildQuotPushed M (nilDFA _) cell.below p.2)
              | _ => ∅
        epsM ∪ bufStep
    | .feed ph q .empty, some alpha, some _ =>
        match ph, alpha with
        | .pA0, .a | .pA, .a => {(.feed .pA q h0, [top])}
        | .pG1, .b | .pB, .b => {(.feed .pB q h1, [top])}
        | .pG2, .c | .pC, .c => {(.feed .pC q h2, [top])}
        | _, _ => ∅
    | .finishing q, none, some cell =>
        (M.step q none cell.sym).image
          fun p => (.finishing p.1, buildQuotPushed M (nilDFA _) cell.below p.2)
    | .finishing q, none, none => {(.finishing q, [])}
    | _, _, _ => ∅
private theorem finishing_sound {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] {M : PDA (Fin 2 ⊕ Unit) σ Γ}
    {h0 g1 h1 g2 h2 : SmallBuf} {q : σ} {qf : SplitState σ}
    {w : List PNP.Ogden68.Alpha3} {ts : List (Option (QuotCell σ Bool Γ))} {s : List Γ}
    (hts : QuotTagged M (nilDFA _) ts s)
    (h : PDADerives (summarySplitPDA M h0 g1 h1 g2 h2) ⟨.finishing q, w, ts⟩ ⟨qf, [], []⟩) :
    w = [] ∧ ∃ r : σ, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩ := by
  generalize hc1 : (⟨SplitState.finishing q, w, ts⟩ :
      PDAConfig PNP.Ogden68.Alpha3 (SplitState σ) (Option (QuotCell σ Bool Γ))) = c1 at h
  generalize hc2 : (⟨qf, [], []⟩ :
      PDAConfig PNP.Ogden68.Alpha3 (SplitState σ) (Option (QuotCell σ Bool Γ))) = c2 at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q w ts s with
  | refl => subst hc1; have hts0 : ts = [] := (congrArg PDAConfig.stack hc2).symm; subst hts0; cases hts
  | head hst hder_tail ih =>
      subst hc1; cases hst with
      | @epsilon _ q' _ top _ _ hstep => cases hts with
        | base =>
            simp only [summarySplitPDA, Finset.mem_singleton] at hstep; obtain ⟨rfl, rfl⟩ := hstep
            exact ⟨(congrArg PDAConfig.input (pdaDerives_nil_stack_eq (hc2 ▸ hder_tail))).symm, q, .refl⟩
        | @push γ ts_tail s_tail htail =>
            rcases Finset.mem_image.mp hstep with ⟨⟨q1, pushed1⟩, hm1, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rcases ih (quotTagged_buildPushed M (nilDFA _) htail pushed1) rfl with ⟨hw0, r, hr⟩
            exact ⟨hw0, r, .head (.epsilon hm1) hr⟩
      | consume hstep => cases ‹Option _› <;> simp [summarySplitPDA] at hstep
private def splitTail (h0 g1 h1 g2 h2 : SmallBuf) : SplitPhase → ℕ → ℕ → ℕ → List (Fin 2)
  | .pA0, ia, ib, ic | .pA, ia, ib, ic =>
      repeatBuf h0 ia ++ g1.toList ++ repeatBuf h1 ib ++ g2.toList ++ repeatBuf h2 ic
  | .pG1, _, ib, ic | .pB, _, ib, ic => repeatBuf h1 ib ++ g2.toList ++ repeatBuf h2 ic
  | .pG2, _, _, ic | .pC, _, _, ic => repeatBuf h2 ic
private def splitMid (h0 g1 h1 : SmallBuf) : SplitPhase → ℕ → ℕ → List (Fin 2)
  | .pA0, ia, ib | .pA, ia, ib => repeatBuf h0 ia ++ g1.toList ++ repeatBuf h1 ib
  | .pG1, _, ib | .pB, _, ib => repeatBuf h1 ib
  | .pG2, _, _ | .pC, _, _ => []
private def splitWordShape (ph : SplitPhase) (w : List PNP.Ogden68.Alpha3) (ia ib ic : ℕ) : Prop :=
  match ph with
  | .pA0 => 1 ≤ ia ∧ 1 ≤ ib ∧ 1 ≤ ic ∧ w = PNP.Ogden68.word3 ia ib ic
  | .pA => 1 ≤ ib ∧ 1 ≤ ic ∧ w = List.replicate ia .a ++ List.replicate ib .b ++ List.replicate ic .c
  | .pG1 => 1 ≤ ib ∧ 1 ≤ ic ∧ w = List.replicate ib .b ++ List.replicate ic .c
  | .pB => 1 ≤ ic ∧ w = List.replicate ib .b ++ List.replicate ic .c
  | .pG2 => 1 ≤ ic ∧ w = List.replicate ic .c
  | .pC => w = List.replicate ic .c
private theorem lift_mid_step {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    {ph : SplitPhase} {q q1 : σ} {w1 w2 : List T} {s s' : List Γ}
    (hstep : PDADerives M ⟨q, endMarkerEncode w1, s⟩ ⟨q1, endMarkerEncode w2, s'⟩)
    (hmid : ph = .pG2 ∨ ph = .pC ∨ ∃ r₁ : σ, PDADerives M ⟨q1, endMarkerEncode w2, s'⟩ ⟨r₁, [], []⟩) :
    ph = .pG2 ∨ ph = .pC ∨ ∃ r₁ : σ, PDADerives M ⟨q, endMarkerEncode w1, s⟩ ⟨r₁, [], []⟩ := by
  rcases hmid with h | h | ⟨r₁, hr1⟩ <;>
    [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨r₁, hstep.trans hr1⟩)]
private theorem feed_sound {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] {M : PDA (Fin 2 ⊕ Unit) σ Γ}
    {h0 g1 h1 g2 h2 : SmallBuf} {ph : SplitPhase} {q : σ} {rem : SmallBuf}
    {w : List PNP.Ogden68.Alpha3} {ts : List (Option (QuotCell σ Bool Γ))}
    {s : List Γ} {qf : SplitState σ} (hts : QuotTagged M (nilDFA _) ts s)
    (h : PDADerives (summarySplitPDA M h0 g1 h1 g2 h2) ⟨.feed ph q rem, w, ts⟩ ⟨qf, [], []⟩) :
    ∃ ia ib ic : ℕ, splitWordShape ph w ia ib ic ∧ (∃ r₂ : σ, PDADerives M
        ⟨q, endMarkerEncode (rem.toList ++ splitTail h0 g1 h1 g2 h2 ph ia ib ic), s⟩ ⟨r₂, [], []⟩) ∧
      (ph = .pG2 ∨ ph = .pC ∨ ∃ r₁ : σ, PDADerives M
        ⟨q, endMarkerEncode (rem.toList ++ splitMid h0 g1 h1 ph ia ib), s⟩ ⟨r₁, [], []⟩) := by
  generalize hc1 : (⟨SplitState.feed ph q rem, w, ts⟩ :
      PDAConfig PNP.Ogden68.Alpha3 (SplitState σ) (Option (QuotCell σ Bool Γ))) = c1 at h
  generalize hc2 : (⟨qf, [], []⟩ :
      PDAConfig PNP.Ogden68.Alpha3 (SplitState σ) (Option (QuotCell σ Bool Γ))) = c2 at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing ph q rem w ts s with
  | refl => subst hc1; have hts0 : ts = [] := (congrArg PDAConfig.stack hc2).symm; subst hts0; cases hts
  | head hst hder_tail ih =>
      subst hc1; cases hst with
      | @epsilon _ q' _ top _ _ hstep => cases hts with
        | base => simp [summarySplitPDA] at hstep
        | @push γ ts_tail s_tail htail =>
            simp only [summarySplitPDA, Finset.mem_union] at hstep
            rcases hstep with heps | hbuf
            · rcases Finset.mem_image.mp heps with ⟨⟨q1, p1⟩, hm1, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              rcases ih (quotTagged_buildPushed M (nilDFA _) htail p1) rfl with ⟨ia, ib, ic, hsh, ⟨r₂, hr2⟩, hmid⟩
              exact ⟨ia, ib, ic, hsh, ⟨r₂, .head (.epsilon hm1) hr2⟩,
                lift_mid_step (.single (.epsilon hm1)) hmid⟩
            · cases rem with
              | one x | two x y =>
                  rcases Finset.mem_image.mp hbuf with ⟨⟨q1, p1⟩, hm1, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  rcases ih (quotTagged_buildPushed M (nilDFA _) htail p1) rfl with ⟨ia, ib, ic, hsh, ⟨r₂, hr2⟩, hmid⟩
                  have hs1 : ∀ u, PDAStep M ⟨q, endMarkerEncode (x :: u), γ :: s_tail⟩
                      ⟨q1, endMarkerEncode u, p1 ++ s_tail⟩ := fun _ =>
                    by simpa [endMarkerEncode] using (PDAStep.consume hm1 : PDAStep M _ _)
                  exact ⟨ia, ib, ic, hsh, ⟨r₂, .head (hs1 _) (by simpa [SmallBuf.toList] using hr2)⟩,
                    lift_mid_step (.single (hs1 _)) (by simpa [SmallBuf.toList] using hmid)⟩
              | empty => cases ph with
                | pA0 | pG1 | pG2 => simp at hbuf
                | pA =>
                    obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hbuf
                    rcases ih (QuotTagged.push htail) rfl with ⟨ia, ib, ic, ⟨hib, hic, hw⟩, ⟨r₂, hr2⟩, hmid⟩
                    refine ⟨0, ib, ic, ⟨hib, hic, by simpa using hw⟩, ⟨r₂, by
                      simpa [SmallBuf.toList, splitTail, repeatBuf, List.append_assoc] using hr2⟩, ?_⟩
                    rcases hmid with hbad | hbad | ⟨r₁, hr1⟩ <;> try cases hbad
                    exact Or.inr (Or.inr ⟨r₁, by
                      simpa [SmallBuf.toList, splitMid, repeatBuf, List.append_assoc] using hr1⟩)
                | pB =>
                    dsimp only at hbuf; split_ifs at hbuf with hmem
                    · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hbuf
                      rcases ih (QuotTagged.push htail) rfl with ⟨ia, ib, ic, ⟨hic, hw⟩, ⟨r₂, hr2⟩, _⟩
                      rcases (quotSummaryOfStack_spec M (nilDFA _) (γ :: s_tail)).2.2 q true |>.mp hmem
                        with ⟨y, hy, r₁, hr1⟩
                      rw [nilDFA_eval_eq_true_iff] at hy; subst hy; exact ⟨0, 0, ic, ⟨hic, by simpa using hw⟩,
                        ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf, List.append_assoc] using hr2⟩,
                        Or.inr (Or.inr ⟨r₁, by
                          simpa [SmallBuf.toList, splitMid, repeatBuf, endMarkerEncode] using hr1⟩)⟩
                    · exact False.elim (Finset.notMem_empty _ hbuf)
                | pC =>
                    rcases Finset.mem_image.mp hbuf with ⟨⟨q1, p1⟩, hm1, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                    rcases finishing_sound (quotTagged_buildPushed M (nilDFA _) htail p1) (hc2 ▸ hder_tail)
                      with ⟨hw0, r₂, hr2⟩
                    exact ⟨0, 0, 0, hw0, ⟨r₂, .head (.consume hm1) hr2⟩, Or.inr (Or.inl rfl)⟩
      | @consume _ q' tok w' top _ _ hstep => cases hts with
        | base => simp [summarySplitPDA] at hstep
        | @push γ ts_tail s_tail htail => cases rem with
          | one _ | two _ _ => simp [summarySplitPDA] at hstep
          | empty =>
              cases ph <;> cases tok <;> simp [summarySplitPDA] at hstep <;> obtain ⟨rfl, rfl⟩ := hstep <;>
                rcases ih (QuotTagged.push htail) rfl with ⟨ia, ib, ic, hsh, ⟨r₂, hr2⟩, hmid⟩
              · rcases hsh with ⟨h1, h2, hw⟩; rcases hmid with hbad | hbad | ⟨r₁, hr1⟩ <;> try cases hbad
                exact ⟨ia + 1, ib, ic, ⟨by omega, h1, h2,
                  by simp [PNP.Ogden68.word3, List.replicate_succ, hw, List.append_assoc]⟩,
                  ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf, List.append_assoc] using hr2⟩,
                  Or.inr (Or.inr ⟨r₁, by simpa [SmallBuf.toList, splitMid, repeatBuf] using hr1⟩)⟩
              · rcases hsh with ⟨h1, h2, hw⟩; rcases hmid with hbad | hbad | ⟨r₁, hr1⟩ <;> try cases hbad
                exact ⟨ia + 1, ib, ic, ⟨h1, h2, by simp [List.replicate_succ, hw, List.append_assoc]⟩,
                  ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf, List.append_assoc] using hr2⟩,
                  Or.inr (Or.inr ⟨r₁, by simpa [SmallBuf.toList, splitMid, repeatBuf] using hr1⟩)⟩
              · rcases hsh with ⟨h1, hw⟩; rcases hmid with hbad | hbad | ⟨r₁, hr1⟩ <;> try cases hbad
                exact ⟨ia, ib + 1, ic, ⟨by omega, h1, by simp [List.replicate_succ, hw]⟩,
                  ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf, List.append_assoc] using hr2⟩,
                  Or.inr (Or.inr ⟨r₁, by simpa [SmallBuf.toList, splitMid, repeatBuf] using hr1⟩)⟩
              · rcases hsh with ⟨h1, hw⟩; rcases hmid with hbad | hbad | ⟨r₁, hr1⟩ <;> try cases hbad
                exact ⟨ia, ib + 1, ic, ⟨h1, by simp [List.replicate_succ, hw]⟩,
                  ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf, List.append_assoc] using hr2⟩,
                  Or.inr (Or.inr ⟨r₁, by simpa [SmallBuf.toList, splitMid, repeatBuf] using hr1⟩)⟩
              · exact ⟨ia, ib, ic + 1, ⟨by omega, by rw [hsh]; rfl⟩,
                  ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf] using hr2⟩, Or.inl rfl⟩
              · exact ⟨ia, ib, ic + 1, by rw [hsh]; rfl,
                  ⟨r₂, by simpa [SmallBuf.toList, splitTail, repeatBuf] using hr2⟩, Or.inr (Or.inl rfl)⟩
private theorem sim_smallBuf {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] {M : PDA (Fin 2 ⊕ Unit) σ Γ}
    {h0 g1 h1 g2 h2 : SmallBuf} (ph : SplitPhase) (w : List PNP.Ogden68.Alpha3) :
    ∀ {n : ℕ} {q r : σ} {rem : SmallBuf} {s s' : List Γ} {ts : List (Option (QuotCell σ Bool Γ))},
      QuotTagged M (nilDFA _) ts s → PDADerivesN M n ⟨q, rem.toList.map Sum.inl, s⟩ ⟨r, [], s'⟩ →
      ∃ ts', QuotTagged M (nilDFA _) ts' s' ∧
        PDADerives (summarySplitPDA M h0 g1 h1 g2 h2) ⟨.feed ph q rem, w, ts⟩ ⟨.feed ph r .empty, w, ts'⟩ := by
  intro n; induction n with
  | zero =>
      intro q r rem s s' ts hts hn
      generalize hu : (⟨q, rem.toList.map Sum.inl, s⟩ : PDAConfig (Fin 2 ⊕ Unit) σ Γ) = u at hn; cases hn
      obtain rfl : q = r := congrArg PDAConfig.state hu; obtain rfl : s = s' := congrArg PDAConfig.stack hu
      have hrem0 : rem = .empty := by
        have hi := congrArg PDAConfig.input hu; cases rem <;> simp [SmallBuf.toList] at hi ⊢
      subst hrem0; exact ⟨ts, hts, .refl⟩
  | succ m ih =>
      intro q r rem s s' ts hts hn; cases hts with
      | base =>
          generalize hu : (⟨q, rem.toList.map Sum.inl, []⟩ : PDAConfig (Fin 2 ⊕ Unit) σ Γ) = u at hn
          cases hn with | succ hst _ => subst hu; exact False.elim (not_pdaStep_nil_stack hst)
      | @push γ ts_tail s_tail htail =>
          generalize hinp : rem.toList.map (@Sum.inl (Fin 2) Unit) = inp at hn
          generalize hu : (⟨q, inp, γ :: s_tail⟩ : PDAConfig (Fin 2 ⊕ Unit) σ Γ) = u at hn
          cases hn with | succ hst hrem => subst hu; cases hst with
          | @epsilon _ q1 _ _ _ pushed hs =>
              have hstep : PDAStep (summarySplitPDA M h0 g1 h1 g2 h2)
                  ⟨.feed ph q rem, w, some ⟨γ, quotSummaryOfStack M (nilDFA _) (γ :: s_tail),
                    quotSummaryOfStack M (nilDFA _) s_tail⟩ :: ts_tail⟩
                  ⟨.feed ph q1 rem, w,
                    buildQuotPushed M (nilDFA _) (quotSummaryOfStack M (nilDFA _) s_tail) pushed ++ ts_tail⟩ :=
                .epsilon (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))
              rcases ih (quotTagged_buildPushed M (nilDFA _) htail pushed) (hinp ▸ hrem) with ⟨ts', hts', hd⟩
              exact ⟨ts', hts', .head hstep hd⟩
          | @consume _ q1 tok w' _ _ pushed hs =>
              cases rem with
              | empty => simp [SmallBuf.toList] at hinp
              | one x =>
                  simp only [SmallBuf.toList, List.map_cons, List.map_nil, List.cons.injEq] at hinp
                  rcases tok with t | ⟨⟩
                  · obtain ⟨hx, hw'⟩ := hinp; cases Sum.inl.inj hx; subst hw'
                    rcases ih (rem := .empty) (quotTagged_buildPushed M (nilDFA _) htail pushed)
                      (by simpa [SmallBuf.toList] using hrem) with ⟨ts', hts', hd⟩
                    exact ⟨ts', hts', .head (.epsilon (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))) hd⟩
                  · cases hinp.1
              | two x y =>
                  simp only [SmallBuf.toList, List.map_cons, List.map_nil, List.cons.injEq] at hinp
                  rcases tok with t | ⟨⟩
                  · obtain ⟨hx, hw'⟩ := hinp; cases Sum.inl.inj hx; subst hw'
                    rcases ih (rem := .one y) (quotTagged_buildPushed M (nilDFA _) htail pushed)
                      (by simpa [SmallBuf.toList] using hrem) with ⟨ts', hts', hd⟩
                    exact ⟨ts', hts', .head (.epsilon (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))) hd⟩
                  · cases hinp.1
private theorem sim_repeatBuf {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] {M : PDA (Fin 2 ⊕ Unit) σ Γ}
    {h0 g1 h1 g2 h2 b : SmallBuf} {ph0 ph1 : SplitPhase} {alpha : PNP.Ogden68.Alpha3} (hb : b ≠ .empty)
    (hstep0 : ∀ (q : σ) (top : Option (QuotCell σ Bool Γ)), top ≠ none →
      (.feed ph1 q b, [top]) ∈ (summarySplitPDA M h0 g1 h1 g2 h2).step (.feed ph0 q .empty) (some alpha) top)
    (hstep1 : ∀ (q : σ) (top : Option (QuotCell σ Bool Γ)), top ≠ none →
      (.feed ph1 q b, [top]) ∈ (summarySplitPDA M h0 g1 h1 g2 h2).step (.feed ph1 q .empty) (some alpha) top) :
    ∀ {n : ℕ} (_hn : 1 ≤ n) (suf : List PNP.Ogden68.Alpha3) {q r : σ} {s s' : List Γ}
      {ts : List (Option (QuotCell σ Bool Γ))}, QuotTagged M (nilDFA _) ts s →
      PDADerives M ⟨q, (repeatBuf b n).map Sum.inl, s⟩ ⟨r, [], s'⟩ →
      ∃ ts', QuotTagged M (nilDFA _) ts' s' ∧ PDADerives (summarySplitPDA M h0 g1 h1 g2 h2)
        ⟨.feed ph0 q .empty, List.replicate n alpha ++ suf, ts⟩ ⟨.feed ph1 r .empty, suf, ts'⟩ := by
  have step_once : ∀ (phFrom : SplitPhase) (hs : ∀ (q : σ) (top : Option (QuotCell σ Bool Γ)), top ≠ none →
      (.feed ph1 q b, [top]) ∈ (summarySplitPDA M h0 g1 h1 g2 h2).step (.feed phFrom q .empty) (some alpha) top)
      {k : ℕ} (suf : List PNP.Ogden68.Alpha3) {q r : σ} {s s' : List Γ}
      {ts : List (Option (QuotCell σ Bool Γ))}, QuotTagged M (nilDFA _) ts s →
      PDADerives M ⟨q, (b.toList ++ repeatBuf b k).map Sum.inl, s⟩ ⟨r, [], s'⟩ →
      (∀ {q0 : σ} {s0 : List Γ} {ts0 : List (Option (QuotCell σ Bool Γ))}, QuotTagged M (nilDFA _) ts0 s0 →
        PDADerives M ⟨q0, (repeatBuf b k).map Sum.inl, s0⟩ ⟨r, [], s'⟩ →
        ∃ ts', QuotTagged M (nilDFA _) ts' s' ∧ PDADerives (summarySplitPDA M h0 g1 h1 g2 h2)
          ⟨.feed ph1 q0 .empty, List.replicate k alpha ++ suf, ts0⟩ ⟨.feed ph1 r .empty, suf, ts'⟩) →
      ∃ ts', QuotTagged M (nilDFA _) ts' s' ∧ PDADerives (summarySplitPDA M h0 g1 h1 g2 h2)
        ⟨.feed phFrom q .empty, alpha :: (List.replicate k alpha ++ suf), ts⟩ ⟨.feed ph1 r .empty, suf, ts'⟩ := by
    intro phFrom hs k suf q r s s' ts hts hder hrest
    rcases (pdaDerives_iff_exists_n M).mp hder with ⟨steps, hsteps⟩; rw [List.map_append] at hsteps
    rcases pdaDerives_input_split_any hsteps with ⟨q_mid, s_mid, hb1, hb2⟩
    cases hts with
    | base =>
        exfalso; have hi := congrArg PDAConfig.input (pdaDerives_nil_stack_eq hb1)
        cases b <;> simp [SmallBuf.toList] at hb hi
    | @push γ ts_tail s_tail htail =>
        have hcon := PDAStep.consume (w := List.replicate k alpha ++ suf) (s := ts_tail)
          (hs q (some ⟨γ, quotSummaryOfStack M (nilDFA _) (γ :: s_tail),
            quotSummaryOfStack M (nilDFA _) s_tail⟩) (by simp))
        rcases (pdaDerives_iff_exists_n M).mp hb1 with ⟨n1, hn1⟩
        rcases sim_smallBuf ph1 (List.replicate k alpha ++ suf) (QuotTagged.push htail) hn1 with
          ⟨ts_mid, hts_mid, d_mid⟩
        rcases hrest hts_mid hb2 with ⟨ts', hts', d_rest⟩
        exact ⟨ts', hts', (Relation.ReflTransGen.head hcon d_mid).trans d_rest⟩
  have hstay : ∀ (k : ℕ) (suf : List PNP.Ogden68.Alpha3) {q r : σ} {s s' : List Γ}
      {ts : List (Option (QuotCell σ Bool Γ))}, QuotTagged M (nilDFA _) ts s →
      PDADerives M ⟨q, (repeatBuf b k).map Sum.inl, s⟩ ⟨r, [], s'⟩ →
      ∃ ts', QuotTagged M (nilDFA _) ts' s' ∧ PDADerives (summarySplitPDA M h0 g1 h1 g2 h2)
        ⟨.feed ph1 q .empty, List.replicate k alpha ++ suf, ts⟩ ⟨.feed ph1 r .empty, suf, ts'⟩ := by
    intro k; induction k with
    | zero =>
        intro suf q r s s' ts hts hder; exact sim_smallBuf ph1 suf hts
          (by simpa [repeatBuf, SmallBuf.toList] using (pdaDerives_iff_exists_n M).mp hder |>.choose_spec)
    | succ m ih => exact fun suf q r s s' ts hts hder => step_once ph1 hstep1 suf hts hder (ih suf)
  intro n hn suf q r s s' ts hts hder
  cases n with | zero => omega | succ k => exact step_once ph0 hstep0 suf hts hder (hstay k suf)
private theorem sim_finishing {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] {M : PDA (Fin 2 ⊕ Unit) σ Γ} {h0 g1 h1 g2 h2 : SmallBuf} :
    ∀ {n : ℕ} {q r : σ} {s : List Γ} {ts : List (Option (QuotCell σ Bool Γ))},
      QuotTagged M (nilDFA _) ts s → PDADerivesN M n ⟨q, [], s⟩ ⟨r, [], []⟩ →
      PDADerives (summarySplitPDA M h0 g1 h1 g2 h2) ⟨.finishing q, [], ts⟩ ⟨.finishing r, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro q r s ts hts hn
      generalize hu : (⟨q, [], s⟩ : PDAConfig (Fin 2 ⊕ Unit) σ Γ) = u at hn; cases hn
      obtain rfl : q = r := congrArg PDAConfig.state hu; obtain rfl : s = [] := congrArg PDAConfig.stack hu; cases hts
      exact .single (.epsilon (s := []) (pushed := [])
        (by dsimp only [summarySplitPDA]; exact Finset.mem_singleton_self _))
  | succ m ih =>
      intro q r s ts hts hn; cases hts with
      | base =>
          generalize hu : (⟨q, [], []⟩ : PDAConfig (Fin 2 ⊕ Unit) σ Γ) = u at hn
          cases hn with | succ hst _ => subst hu; exact False.elim (not_pdaStep_nil_stack hst)
      | @push γ ts_tail s_tail htail =>
          generalize hu : (⟨q, [], γ :: s_tail⟩ : PDAConfig (Fin 2 ⊕ Unit) σ Γ) = u at hn
          cases hn with | succ hst hrem => subst hu; cases hst with | @epsilon _ q1 _ _ _ pushed hs =>
            exact .head (.epsilon (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))
              (ih (quotTagged_buildPushed M (nilDFA _) htail pushed) hrem)
private theorem summarySplitPDA_fin_end {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] (M : PDA (Fin 2 ⊕ Unit) σ Γ) (h0 g1 h1 g2 h2 : SmallBuf) (r₂ : σ) :
    ∀ {n : ℕ} {q : σ} {s : List Γ} {ts : List (Option (QuotCell σ Bool Γ))},
      QuotTagged M (nilDFA _) ts s → PDADerivesN M n ⟨q, [Sum.inr ()], s⟩ ⟨r₂, [], []⟩ →
      ∃ qf : σ, PDADerives (summarySplitPDA M h0 g1 h1 g2 h2) ⟨.feed .pC q .empty, [], ts⟩ ⟨.finishing qf, [], []⟩
  | 0, _, _, _, _, h0n => by cases h0n
  | _ + 1, _, _, _, hts, hm => by
      cases hts with
      | base => cases hm with | succ hst _ => exact False.elim (not_pdaStep_nil_stack hst)
      | @push γ ts_tail s_tail htail => cases hm with | succ hst hrem => cases hst with
        | @epsilon _ q1 _ _ _ pushed hs =>
            rcases summarySplitPDA_fin_end M h0 g1 h1 g2 h2 r₂
              (quotTagged_buildPushed M (nilDFA _) htail pushed) hrem with ⟨qf, df⟩
            exact ⟨qf, .head (.epsilon (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))) df⟩
        | @consume _ q1 _ _ _ _ pushed hs =>
            exact ⟨r₂, .head (.epsilon (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩)))
              (sim_finishing (quotTagged_buildPushed M (nilDFA _) htail pushed) hrem)⟩
/-- Exact language accepted by `summarySplitPDA`: words `a^i b^j c^k` (`1 ≤ i, j, k`) such that
the deterministic PDA `M` accepts both `h0^i ++ g1 ++ h1^j` and `h0^i ++ g1 ++ h1^j ++ g2 ++ h2^k`. -/
theorem summarySplitPDA_accepts_iff {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] [DecidableEq Γ] (M : PDA (Fin 2 ⊕ Unit) σ Γ) (hdet : M.IsDeterministic)
    {L : Language (Fin 2)} (hacc : M.accepts = (fun w : List (Fin 2) => endMarkerEncode w) '' L)
    (h0 g1 h1 g2 h2 : SmallBuf) (hh0 : h0 ≠ .empty) (hh1 : h1 ≠ .empty) (hh2 : h2 ≠ .empty)
    (w : List PNP.Ogden68.Alpha3) :
    w ∈ (summarySplitPDA M h0 g1 h1 g2 h2).accepts ↔ ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ w = PNP.Ogden68.word3 i j k ∧
        (repeatBuf h0 i ++ g1.toList ++ repeatBuf h1 j) ∈ L ∧
        (repeatBuf h0 i ++ g1.toList ++ repeatBuf h1 j ++ g2.toList ++ repeatBuf h2 k) ∈ L := by
  let Msplit := summarySplitPDA M h0 g1 h1 g2 h2; constructor
  · rintro ⟨qf, hder⟩; rcases Relation.ReflTransGen.cases_head hder with heq | ⟨cmid, hst, hrem⟩
    · cases heq
    · have hst' : cmid = ⟨.feed .pA0 M.start .empty, w,
          buildQuotPushed M (nilDFA _) (emptyQuotSummary σ Bool) [M.startStack] ++ [none]⟩ := by
        cases hst with
        | epsilon hs => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hs; rfl
        | consume hs => simp [summarySplitPDA] at hs
      subst hst'
      rcases feed_sound (quotTagged_buildPushed M (nilDFA _) QuotTagged.base [M.startStack]) hrem
        with ⟨ia, ib, ic, ⟨hi, hj, hk, rfl⟩, ⟨r₂, hr2⟩, hmid⟩
      rcases hmid with hbad | hbad | ⟨r₁, hr1⟩ <;> try cases hbad
      have hm1 : endMarkerEncode (repeatBuf h0 ia ++ g1.toList ++ repeatBuf h1 ib) ∈ M.accepts :=
        ⟨r₁, by simpa [SmallBuf.toList, splitMid] using hr1⟩
      have hm2 : endMarkerEncode (repeatBuf h0 ia ++ g1.toList ++ repeatBuf h1 ib ++
          g2.toList ++ repeatBuf h2 ic) ∈ M.accepts :=
        ⟨r₂, by simpa [SmallBuf.toList, splitTail, List.append_assoc] using hr2⟩
      rw [hacc] at hm1 hm2
      rcases hm1 with ⟨u1, hu1, heq1⟩; rcases hm2 with ⟨u2, hu2, heq2⟩
      exact ⟨ia, ib, ic, hi, hj, hk, rfl, endMarkerEncode_injective heq1 ▸ hu1,
        endMarkerEncode_injective heq2 ▸ hu2⟩
  · rintro ⟨i, j, k, hi, hj, hk, rfl, hL1, hL2⟩
    obtain ⟨r₁, hr1⟩ : endMarkerEncode (repeatBuf h0 i ++ g1.toList ++ repeatBuf h1 j) ∈ M.accepts :=
      hacc ▸ ⟨_, hL1, rfl⟩
    obtain ⟨r₂, hr2⟩ : endMarkerEncode (repeatBuf h0 i ++ g1.toList ++ repeatBuf h1 j ++
        g2.toList ++ repeatBuf h2 k) ∈ M.accepts := hacc ▸ ⟨_, hL2, rfl⟩
    let x1 := (repeatBuf h0 i ++ (g1.toList ++ repeatBuf h1 j)).map (@Sum.inl (Fin 2) Unit)
    let x2 := (g2.toList ++ repeatBuf h2 k).map (@Sum.inl (Fin 2) Unit)
    rcases (pdaDerives_iff_exists_n M).mp hr1 with ⟨n1, hn1⟩
    rcases (pdaDerives_iff_exists_n M).mp hr2 with ⟨n2, hn2⟩
    rw [show endMarkerEncode (repeatBuf h0 i ++ g1.toList ++ repeatBuf h1 j) = x1 ++ [Sum.inr ()] by
      simp [endMarkerEncode, x1, List.append_assoc]] at hn1
    rw [show endMarkerEncode (repeatBuf h0 i ++ g1.toList ++ repeatBuf h1 j ++ g2.toList ++
        repeatBuf h2 k) = x1 ++ (x2 ++ [Sum.inr ()]) by
      simp [endMarkerEncode, x1, x2, List.map_append, List.append_assoc]] at hn2
    rcases pda_det_prefix_split hdet (n1 + n2) n1 n2 M.start [M.startStack] x1 [Sum.inr ()]
        (x2 ++ [Sum.inr ()]) r₁ r₂ (le_refl _) hn1 hn2 with ⟨q_mid, s_mid, hx1, hend, hx2⟩
    have hne_smid : s_mid ≠ [] := fun hs0 => by
      subst hs0; exact absurd (congrArg PDAConfig.input (pdaDerives_nil_stack_eq hend)) (by simp)
    obtain ⟨γm, tm, rfl⟩ := List.exists_cons_of_ne_nil hne_smid
    have hq_end : (q_mid, true) ∈ (quotSummaryOfStack M (nilDFA _) (γm :: tm)).endRel :=
      (quotSummaryOfStack_spec M (nilDFA _) (γm :: tm)).2.2 q_mid true |>.mpr
        ⟨[], by simp [nilDFA, DFA.evalFrom], r₁, hend⟩
    rcases (pdaDerives_iff_exists_n M).mp hx1 with ⟨nx1, hnx1⟩; simp only [x1, List.map_append] at hnx1
    rcases pdaDerives_input_split_any hnx1 with ⟨qa, sa, ha, hrest1⟩
    rcases (pdaDerives_iff_exists_n M).mp hrest1 with ⟨nr1, hnr1⟩
    rcases pdaDerives_input_split_any hnr1 with ⟨qg1, sg1, hg1d, hb⟩
    have hinit : PDAStep Msplit ⟨.startInit, PNP.Ogden68.word3 i j k, [none]⟩
        ⟨.feed .pA0 M.start .empty, PNP.Ogden68.word3 i j k,
          buildQuotPushed M (nilDFA _) (emptyQuotSummary σ Bool) [M.startStack] ++ [none]⟩ := by
      simpa only [List.append_nil] using (PDAStep.epsilon (M := Msplit) (s := [])
        (pushed := buildQuotPushed M (nilDFA _) (emptyQuotSummary σ Bool) [M.startStack] ++ [none])
        (by dsimp only [Msplit, summarySplitPDA]; exact Finset.mem_singleton_self _))
    have hts0 := quotTagged_buildPushed M (nilDFA _) QuotTagged.base [M.startStack]
    have hmv : ∀ (phFrom phTo : SplitPhase) (b : SmallBuf) (al : PNP.Ogden68.Alpha3),
        ((phFrom = .pA0 ∨ phFrom = .pA) ∧ phTo = .pA ∧ al = .a ∧ b = h0) ∨
        ((phFrom = .pG1 ∨ phFrom = .pB) ∧ phTo = .pB ∧ al = .b ∧ b = h1) ∨
        ((phFrom = .pG2 ∨ phFrom = .pC) ∧ phTo = .pC ∧ al = .c ∧ b = h2) →
        ∀ (q : σ) (top : Option (QuotCell σ Bool Γ)), top ≠ none →
          (.feed phTo q b, [top]) ∈ Msplit.step (.feed phFrom q .empty) (some al) top := by
      rintro _ _ _ _ (⟨rfl | rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩) q top ht <;>
        (cases top <;> [exact False.elim (ht rfl); simp [Msplit, summarySplitPDA]])
    rcases sim_repeatBuf hh0 (hmv .pA0 .pA h0 .a (Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩))
        (hmv .pA .pA h0 .a (Or.inl ⟨Or.inr rfl, rfl, rfl, rfl⟩))
        hi (List.replicate j .b ++ List.replicate k .c) hts0 ha with ⟨tsa, htsa, dA⟩
    have hne_sa : sa ≠ [] := fun hs0 => by
      subst hs0; have hsg : sg1 = [] := congrArg PDAConfig.stack (pdaDerives_nil_stack_eq hg1d)
      rw [hsg] at hb; cases congrArg PDAConfig.stack (pdaDerives_nil_stack_eq hb)
    obtain ⟨γa, ta, rfl⟩ := List.exists_cons_of_ne_nil hne_sa
    cases htsa with
    | @push _ tsa_tail _ htsat =>
        have hsw1 : PDAStep Msplit ⟨.feed .pA qa .empty, List.replicate j .b ++ List.replicate k .c,
            some ⟨γa, quotSummaryOfStack M (nilDFA _) (γa :: ta),
              quotSummaryOfStack M (nilDFA _) ta⟩ :: tsa_tail⟩
            ⟨.feed .pG1 qa g1, List.replicate j .b ++ List.replicate k .c,
            [some ⟨γa, quotSummaryOfStack M (nilDFA _) (γa :: ta),
              quotSummaryOfStack M (nilDFA _) ta⟩] ++ tsa_tail⟩ := PDAStep.epsilon (by simp [Msplit, summarySplitPDA])
        rcases sim_smallBuf .pG1 (List.replicate j .b ++ List.replicate k .c) (QuotTagged.push htsat)
          (pdaDerives_iff_exists_n M |>.mp hg1d).choose_spec with ⟨tsg1, htsg1, dG1⟩
        rcases sim_repeatBuf hh1 (hmv .pG1 .pB h1 .b (Or.inr (Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩)))
            (hmv .pB .pB h1 .b (Or.inr (Or.inl ⟨Or.inr rfl, rfl, rfl, rfl⟩)))
            hj (List.replicate k .c) htsg1 hb with ⟨ts_mid, hts_mid, dB⟩
        cases hts_mid with
        | @push _ tsm_tail _ htsmt =>
            have hsw2 : PDAStep Msplit ⟨.feed .pB q_mid .empty, List.replicate k .c,
                some ⟨γm, quotSummaryOfStack M (nilDFA _) (γm :: tm),
                  quotSummaryOfStack M (nilDFA _) tm⟩ :: tsm_tail⟩
                ⟨.feed .pG2 q_mid g2, List.replicate k .c,
                [some ⟨γm, quotSummaryOfStack M (nilDFA _) (γm :: tm),
                  quotSummaryOfStack M (nilDFA _) tm⟩] ++ tsm_tail⟩ :=
              PDAStep.epsilon (by simp [Msplit, summarySplitPDA, hq_end])
            rcases pdaDerives_input_split_any ((pdaDerives_iff_exists_n M).mp hx2).choose_spec with
              ⟨q2mid, s2mid, hx2pre, hx2end⟩
            rcases (pdaDerives_iff_exists_n M).mp hx2pre with ⟨nx2p, hnx2p⟩
            simp only [x2, List.map_append] at hnx2p
            rcases pdaDerives_input_split_any hnx2p with ⟨qg2, sg2, hg2d, hc⟩
            rcases sim_smallBuf .pG2 (List.replicate k .c) (QuotTagged.push htsmt)
              (pdaDerives_iff_exists_n M |>.mp hg2d).choose_spec with ⟨tsg2, htsg2, dG2⟩
            rcases sim_repeatBuf hh2 (hmv .pG2 .pC h2 .c (Or.inr (Or.inr ⟨Or.inl rfl, rfl, rfl, rfl⟩)))
                (hmv .pC .pC h2 .c (Or.inr (Or.inr ⟨Or.inr rfl, rfl, rfl, rfl⟩)))
                hk [] htsg2 hc with ⟨ts2mid, hts2mid, dC⟩
            simp only [List.append_nil] at dC
            rcases summarySplitPDA_fin_end M h0 g1 h1 g2 h2 r₂ hts2mid
              (pdaDerives_iff_exists_n M |>.mp hx2end).choose_spec with ⟨qf, dfin⟩
            have hword : PNP.Ogden68.word3 i j k =
                List.replicate i .a ++ (List.replicate j .b ++ List.replicate k .c) := by
              simp [PNP.Ogden68.word3, List.append_assoc]
            rw [hword]; rw [hword] at hinit; exact ⟨.finishing qf, Relation.ReflTransGen.head hinit (dA.trans
              (Relation.ReflTransGen.head hsw1 (dG1.trans (dB.trans
              (Relation.ReflTransGen.head hsw2 (dG2.trans (dC.trans dfin)))))))⟩
private theorem rep0_mid_rep0_eq :
    ∀ {i j : ℕ} {mid₁ mid₂ : List (Fin 2)},
      mid₁.head? = some b1 → mid₂.head? = some b1 →
      List.replicate i b0 ++ mid₁ = List.replicate j b0 ++ mid₂ → i = j
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, mid₁, _, hm1, _, h => by
      cases mid₁ with | nil => cases hm1 | cons x _ =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
          List.cons.injEq] at h hm1; cases hm1; cases h.1
  | _ + 1, 0, _, mid₂, _, hm2, h => by
      cases mid₂ with | nil => cases hm2 | cons y _ =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
          List.cons.injEq] at h hm2; cases hm2; cases h.1
  | i + 1, j + 1, _, _, hm1, hm2, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact congrArg (· + 1) (rep0_mid_rep0_eq hm1 hm2 h.2)
/-- `Fintype` instance for the ternary alphabet `PNP.Ogden68.Alpha3`. -/
instance instFintypeAlpha3 : Fintype PNP.Ogden68.Alpha3 :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i with | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c
      invFun := fun x => match x with | .a => 0 | .b => 1 | .c => 2
      left_inv := fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ => rfl
      right_inv := fun x => by cases x <;> rfl }
/-- Helper: `L_n2n` is not deterministic context-free over `Fin 2`. -/
theorem not_isDeterministicContextFree_L_n2n : ¬ IsDeterministicContextFree L_n2n := by
  rintro ⟨σ, Γ, _, _, M, hdet, _, hacc⟩
  let _ : DecidableEq σ := Classical.decEq σ; let _ : DecidableEq Γ := Classical.decEq Γ
  let Msplit := summarySplitPDA M (.one b0) .empty (.one b1) .empty (.one b1)
  have hcf := pda_accepts_isContextFree Msplit ⟨Finset.univ, fun _ x _ hx => False.elim (hx (Finset.mem_univ x))⟩
  have hrep : ∀ c x, repeatBuf (.one c) x = List.replicate x c := fun c x => by
    induction x with | zero => rfl | succ m ih => simp [repeatBuf, SmallBuf.toList, List.replicate_succ, ih]
  have heq : Msplit.accepts = { w : List PNP.Ogden68.Alpha3 | ∃ n : ℕ, 1 ≤ n ∧ w = PNP.Ogden68.word3 n n n } := by
    ext w
    change w ∈ Msplit.accepts ↔ ∃ n : ℕ, 1 ≤ n ∧ w = PNP.Ogden68.word3 n n n
    rw [summarySplitPDA_accepts_iff M hdet hacc (.one b0) .empty (.one b1) .empty (.one b1)
      (by decide) (by decide) (by decide)]
    constructor
    · rintro ⟨i, j, k, hi, hj, hk, rfl, h1, h2⟩
      simp only [hrep, SmallBuf.toList, List.append_nil] at h1 h2
      have hcount : ∀ {n1 n2 m1 m2 : ℕ}, List.replicate n1 b0 ++ List.replicate n2 b1 =
          List.replicate m1 b0 ++ List.replicate m2 b1 → n1 = m1 ∧ n2 = m2 := fun hc =>
        ⟨by simpa [List.count_replicate, show (b1 == b0) = false from rfl] using congrArg (List.count b0) hc,
         by simpa [List.count_replicate, show (b0 == b1) = false from rfl] using congrArg (List.count b1) hc⟩
      have h1' : i = j ∨ j = 2 * i := by
        rcases h1 with ⟨n, _, hn⟩ | ⟨n, _, hn⟩
        · obtain ⟨rfl, rfl⟩ := hcount hn; exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := hcount hn; exact Or.inr rfl
      have h2' : i = j + k ∨ j + k = 2 * i := by
        rw [List.append_assoc, ← List.replicate_add] at h2
        rcases h2 with ⟨n, _, hn⟩ | ⟨n, _, hn⟩
        · obtain ⟨rfl, hjk⟩ := hcount hn; exact Or.inl hjk.symm
        · obtain ⟨rfl, hjk⟩ := hcount hn; exact Or.inr hjk
      have hij : i = j := by omega
      have hik : i = k := by omega
      subst hij hik; exact ⟨i, hi, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨n, n, n, hn, hn, hn, rfl, by simp [hrep, SmallBuf.toList]; exact Or.inl ⟨n, hn, rfl⟩, ?_⟩
      simp only [hrep, SmallBuf.toList, List.append_nil]; rw [List.append_assoc, ← List.replicate_add]
      exact Or.inr ⟨n, hn, by rw [two_mul]⟩
  rw [heq] at hcf; exact not_isContextFree_anbncn_pos hcf
/-- Binary even-length palindromes `L_evenPal` are not deterministic context-free over `Fin 2`. -/
theorem not_isDeterministicContextFree_L_evenPal : ¬ IsDeterministicContextFree L_evenPal := by
  rintro ⟨σ, Γ, _, _, M, hdet, _, hacc⟩
  let _ : DecidableEq σ := Classical.decEq σ; let _ : DecidableEq Γ := Classical.decEq Γ
  let b00 : SmallBuf := .two b0 b0; let b11 : SmallBuf := .two b1 b1
  let Msplit := summarySplitPDA M b00 b11 b00 b11 b00
  have hcf := pda_accepts_isContextFree Msplit ⟨Finset.univ, fun _ x _ hx => False.elim (hx (Finset.mem_univ x))⟩
  have hrep2 : ∀ x : ℕ, repeatBuf b00 x = List.replicate (2 * x) b0 := fun x => by
    induction x with | zero => rfl | succ m ih =>
      rw [repeatBuf, ih, show 2 * (m + 1) = 2 + 2 * m by omega, List.replicate_add]; rfl
  have heq : Msplit.accepts = { w : List PNP.Ogden68.Alpha3 | ∃ n : ℕ, 1 ≤ n ∧ w = PNP.Ogden68.word3 n n n } := by
    ext w
    change w ∈ Msplit.accepts ↔ ∃ n : ℕ, 1 ≤ n ∧ w = PNP.Ogden68.word3 n n n
    rw [summarySplitPDA_accepts_iff M hdet hacc b00 b11 b00 b11 b00 (by decide) (by decide) (by decide)]
    constructor
    · rintro ⟨i, j, k, hi, hj, hk, rfl, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
      simp only [hrep2, b11, SmallBuf.toList] at hu1 hu2
      have hv1 := (show (u1 ++ u1.reverse).reverse = u1 ++ u1.reverse by simp [List.reverse_append])
      rw [← hu1] at hv1
      have hv2 := (show (u2 ++ u2.reverse).reverse = u2 ++ u2.reverse by simp [List.reverse_append])
      rw [← hu2] at hv2
      have hij : i = j := by
        have := rep0_mid_rep0_eq (i := 2 * j) (j := 2 * i) rfl rfl
          (by simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using hv1); omega
      have hik : i = k := by
        have := rep0_mid_rep0_eq (i := 2 * k) (j := 2 * i) rfl rfl
          (by simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using hv2); omega
      subst hij hik; exact ⟨i, hi, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨n, n, n, hn, hn, hn, rfl,
        ⟨List.replicate (2 * n) b0 ++ [b1], by simp [hrep2, b11, SmallBuf.toList, List.append_assoc]⟩,
        ⟨List.replicate (2 * n) b0 ++ [b1, b1] ++ List.replicate n b0, by
          simp only [hrep2, b11, SmallBuf.toList, List.reverse_append, List.reverse_replicate,
            List.reverse_cons, List.nil_append, two_mul, List.replicate_add, List.cons_append,
            List.append_assoc]⟩⟩
  rw [heq] at hcf; exact not_isContextFree_anbncn_pos hcf
/-- **Atlas-Lean Wanted Discharge (`DeterministicCFLSeparationWanted.lean`, L44-L47):**
Over the binary alphabet `Fin 2` (`|Σ| = 2`), there exists a context-free language that is not
deterministic context-free (`DCFL ⊊ CFL`). -/
theorem exists_isContextFree_not_isDeterministicContextFree :
    ∃ L : Language (Fin 2), L.IsContextFree ∧ ¬ IsDeterministicContextFree L :=
  ⟨L_n2n, isContextFree_L_n2n, not_isDeterministicContextFree_L_n2n⟩
/-- **Ginsburg–Greibach (1966) Binary Separation Flagship (`|Σ| = 2`):**
Both binary witnesses `L_n2n = {0^n 1^n} ∪ {0^n 1^{2n}}` and `L_evenPal = {u ++ u.reverse}` lie in
`CFL \ DCFL` over `Fin 2`, strictly improving prior formalizations requiring ternary `|Σ| ≥ 3`. -/
theorem ginsburg_greibach_66_binary_dcfl_separation :
    (∀ {T : Type} (L : Language T), IsDeterministicContextFree L → L.IsContextFree) ∧
    (L_n2n.IsContextFree ∧ ¬ IsDeterministicContextFree L_n2n) ∧
    (L_evenPal.IsContextFree ∧ ¬ IsDeterministicContextFree L_evenPal) :=
  ⟨fun _ h => h.isContextFree,
   ⟨isContextFree_L_n2n, not_isDeterministicContextFree_L_n2n⟩,
   ⟨isContextFree_L_evenPal, not_isDeterministicContextFree_L_evenPal⟩⟩
end BinarySeparation

/-! ## Section 3: Inverse GSM, Regular Right Quotient, and Knuth `DCFL` Bridge -/
section ClosureAndKnuthBridge
/-- Inverse generalized sequential machine (GSM) image `G⁻¹(L)`: input words accepted by `G`
whose emitted output word lies in `L`. -/
def invGSM {α β : Type} (G : PNP.GG69TrioAndTransducerCore.GSM α β) (L : Language β) :
    Language α :=
  { w | G.accept (G.evalState G.start w) = true ∧ G.evalOut G.start w ∈ L }
/-- Equivalence between `w ∈ invGSM G L` and non-empty intersection of `G.transduce {w}` with `L`. -/
theorem mem_invGSM_iff_transduce {α β : Type} (G : PNP.GG69TrioAndTransducerCore.GSM α β)
    (L : Language β) (w : List α) :
    w ∈ invGSM G L ↔ ∃ v ∈ L, v ∈ G.transduce {w} :=
  ⟨fun ⟨ha, ho⟩ => ⟨G.evalOut G.start w, ho, w, rfl, ha, rfl⟩,
   fun ⟨_, hv, _, rfl, ha, rfl⟩ => ⟨ha, hv⟩⟩
/-- Maximum output-word length emitted on a single GSM transition step. -/
def maxGSMOut {α β : Type} [Fintype α] (G : PNP.GG69TrioAndTransducerCore.GSM α β) : ℕ :=
  Finset.univ.sup fun p : G.Q × α => (G.out p.1 p.2).length
/-- Non-dependent buffer position tracking an unemitted suffix of `G.out q0 tok`. -/
structure EmitPos (Q α : Type) (bound : ℕ) where
  -- Control state at which the GSM transition fired.
  q0 : Q
  -- Input symbol consumed on that GSM transition.
  tok : α
  -- Current index into `G.out q0 tok`.
  idx : Fin (bound + 1)
instance instDecidableEqEmitPos {Q α : Type} {bound : ℕ} [DecidableEq Q] [DecidableEq α] :
    DecidableEq (EmitPos Q α bound)
  | ⟨q1, t1, i1⟩, ⟨q2, t2, i2⟩ => decidable_of_iff (q1 = q2 ∧ t1 = t2 ∧ i1 = i2)
      ⟨fun ⟨rfl, rfl, rfl⟩ => rfl, fun he => by cases he; exact ⟨rfl, rfl, rfl⟩⟩
instance instFintypeEmitPos {Q α : Type} {bound : ℕ} [Fintype Q] [Fintype α] :
    Fintype (EmitPos Q α bound) :=
  Fintype.ofEquiv (Q × α × Fin (bound + 1))
    ⟨fun ⟨q, t, i⟩ => ⟨q, t, i⟩, fun ⟨q, t, i⟩ => ⟨q, t, i⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
/-- Remaining output symbols encoded by an optional `EmitPos` buffer. -/
def emitRem {α β : Type} [Fintype α] (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    Option (EmitPos G.Q α (maxGSMOut G)) → List β
  | none => [] | some p => (G.out p.q0 p.tok).drop p.idx.1
/-- Construct the initial output buffer for transition `(qG, a)`. -/
def initBuf {α β : Type} [Fintype α] (G : PNP.GG69TrioAndTransducerCore.GSM α β)
    (qG : G.Q) (a : α) : Option (EmitPos G.Q α (maxGSMOut G)) :=
  if _h : 0 < (G.out qG a).length then some ⟨qG, a, ⟨0, Nat.succ_pos _⟩⟩ else none
private theorem emitRem_initBuf {α β : Type} [Fintype α]
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) (qG : G.Q) (a : α) :
    emitRem G (initBuf G qG a) = G.out qG a := by
  unfold initBuf emitRem; split_ifs with h
  · simp
  · symm; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_not_lt h))
private def stepEmitBuf {α β : Type} [Fintype α]
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) (p : EmitPos G.Q α (maxGSMOut G))
    (hlt : p.idx.1 < (G.out p.q0 p.tok).length) : β × Option (EmitPos G.Q α (maxGSMOut G)) :=
  ((G.out p.q0 p.tok)[p.idx.1]'hlt,
    if h2 : p.idx.1 + 1 < (G.out p.q0 p.tok).length then
      some ⟨p.q0, p.tok, ⟨p.idx.1 + 1, Nat.lt_succ_of_lt
        (lt_of_lt_of_le h2 (Finset.le_sup (f := fun x : G.Q × α =>
          (G.out x.1 x.2).length) (Finset.mem_univ (p.q0, p.tok))))⟩⟩
    else none)
private theorem stepEmitBuf_spec {α β : Type} [Fintype α]
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) (p : EmitPos G.Q α (maxGSMOut G))
    (hlt : p.idx.1 < (G.out p.q0 p.tok).length) :
    emitRem G (some p) = (stepEmitBuf G p hlt).1 :: emitRem G (stepEmitBuf G p hlt).2 ∧
    (∀ p', (stepEmitBuf G p hlt).2 = some p' → p'.idx.1 < (G.out p'.q0 p'.tok).length) := by
  refine ⟨?_, fun p' hp' => ?_⟩
  · dsimp only [emitRem, stepEmitBuf]; conv_lhs => rw [← List.getElem_cons_drop hlt]
    congr 1; split_ifs with h2 <;> [rfl; exact List.drop_eq_nil_of_le (Nat.le_of_not_lt h2)]
  · dsimp only [stepEmitBuf] at hp'; split_ifs at hp' with h2; cases hp'; exact h2
/-- Control states for the inverse-GSM deterministic PDA `invGSMPDA M G`. -/
inductive InvGSMState (σ Q α : Type) (bound : ℕ) where
  | init
  | sim (qM : σ) (qG : Q) (buf : Option (EmitPos Q α bound))
  | afterEnd (qM : σ)
  | done (qM : σ)
  deriving DecidableEq
instance instFintypeInvGSMState {σ Q α : Type} {bound : ℕ}
    [Fintype σ] [Fintype Q] [Fintype α] : Fintype (InvGSMState σ Q α bound) :=
  Fintype.ofEquiv (Unit ⊕ (σ × Q × Option (EmitPos Q α bound)) ⊕ (σ ⊕ σ))
    ⟨fun | .inl () => .init | .inr (.inl (a, b, c)) => .sim a b c
         | .inr (.inr (.inl a)) => .afterEnd a | .inr (.inr (.inr a)) => .done a,
     fun | .init => .inl () | .sim a b c => .inr (.inl (a, b, c))
         | .afterEnd a => .inr (.inr (.inl a)) | .done a => .inr (.inr (.inr a)),
     fun x => by rcases x with _ | ⟨_, _, _⟩ | (_ | _) <;> rfl, fun s => by cases s <;> rfl⟩
/-- Deterministic PDA over `α ⊕ Unit` accepting `endMarkerEncode '' invGSM G L` whenever `M` is
a deterministic PDA accepting `endMarkerEncode '' L`, using `none` as bottom stack sentinel. -/
noncomputable def invGSMPDA {α β σ Γ : Type} [Fintype α] [DecidableEq σ] [DecidableEq α]
    [DecidableEq Γ] (M : PDA (β ⊕ Unit) σ Γ) (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    PDA (α ⊕ Unit) (InvGSMState σ G.Q α (maxGSMOut G)) (Option Γ) where
  start := .init
  startStack := none
  step st inp top := match st, inp, top with
    | .init, none, none => {(.sim M.start G.start none, [some M.startStack, none])}
    | .done qM, none, some γ => (M.step qM none γ).image fun p => (.done p.1, p.2.map some)
    | .done qM, none, none => {(.done qM, [])}
    | .afterEnd qM, none, some γ =>
        if (M.step qM none γ).Nonempty then
          (M.step qM none γ).image fun p => (.afterEnd p.1, p.2.map some)
        else (M.step qM (some (Sum.inr ())) γ).image fun p => (.done p.1, p.2.map some)
    | .sim qM qG buf, none, some γ =>
        if (M.step qM none γ).Nonempty then
          (M.step qM none γ).image fun p => (.sim p.1 qG buf, p.2.map some)
        else match buf with
          | none => ∅
          | some p => if h : p.idx.1 < (G.out p.q0 p.tok).length then
              let step := stepEmitBuf G p h
              (M.step qM (some (Sum.inl step.1)) γ).image fun r => (.sim r.1 qG step.2, r.2.map some)
            else ∅
    | .sim qM qG none, some (Sum.inl a), some γ =>
        if ¬ (M.step qM none γ).Nonempty then {(.sim qM (G.step qG a) (initBuf G qG a), [some γ])} else ∅
    | .sim qM qG none, some (Sum.inr ()), some γ =>
        if ¬ (M.step qM none γ).Nonempty ∧ G.accept qG = true then {(.afterEnd qM, [some γ])} else ∅
    | _, _, _ => ∅
private theorem invGSMPDA_det {α β σ Γ : Type} [Fintype α] [DecidableEq σ] [DecidableEq α]
    [DecidableEq Γ] {M : PDA (β ⊕ Unit) σ Γ} (hdet : M.IsDeterministic)
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) : (invGSMPDA M G).IsDeterministic := by
  refine ⟨fun st top => ?_, fun st a top => ?_, fun st top hne a => ?_⟩
  · cases st <;> cases top <;> simp only [invGSMPDA] <;> try simp
    · split_ifs
      · exact Finset.card_image_le.trans (hdet.1 _ _)
      · rename_i buf _ _; cases buf with
        | none => simp
        | some p => dsimp only; split_ifs; exacts [Finset.card_image_le.trans (hdet.2.1 _ _ _), by simp]
    · split_ifs; exacts [Finset.card_image_le.trans (hdet.1 _ _), Finset.card_image_le.trans (hdet.2.1 _ _ _)]
    · exact Finset.card_image_le.trans (hdet.1 _ _)
  · cases st <;> cases top <;> cases a <;> simp only [invGSMPDA] <;> try simp
    all_goals try (rename_i buf _ _; cases buf <;> (simp; try (split_ifs <;> simp)))
  · cases st with
    | init | done _ | afterEnd _ => cases top <;> cases a <;> simp [invGSMPDA]
    | sim qM qG buf => cases top with | none => cases a <;> simp [invGSMPDA] | some γ =>
        simp only [invGSMPDA] at hne ⊢; split_ifs at hne with h1
        · cases buf <;> cases a <;> simp [h1.ne_empty]
        · cases buf with | none => simp at hne | some _ => cases a <;> simp
private theorem invGSMPDA_done_sound {α β σ Γ : Type} [Fintype α] [DecidableEq σ]
    [DecidableEq α] [DecidableEq Γ] (M : PDA (β ⊕ Unit) σ Γ)
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    ∀ (n : ℕ) (qM : σ) (inp : List (α ⊕ Unit)) (stk : List (Option Γ))
      (qf : InvGSMState σ G.Q α (maxGSMOut G)) (s : List Γ),
      (stk = s.map some ++ [none] ∨ stk = [] ∧ s = []) →
      PDADerivesN (invGSMPDA M G) n ⟨.done qM, inp, stk⟩ ⟨qf, [], []⟩ →
      inp = [] ∧ ∃ r, PDADerives M ⟨qM, [], s⟩ ⟨r, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro qM inp stk qf s hstk h0; cases h0
      rcases hstk with hbad | ⟨_, rfl⟩ <;> [simp at hbad; exact ⟨rfl, qM, .refl⟩]
  | succ m ih =>
      intro qM inp stk qf s hstk hstep; rcases hstk with rfl | ⟨rfl, _⟩
      · cases s with
        | nil => cases hstep with | succ h1 hrem => cases h1 with
          | epsilon hm =>
              dsimp only [invGSMPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
              exact ⟨(ih qM inp [] qf [] (Or.inr ⟨rfl, rfl⟩) hrem).1, qM, .refl⟩
          | consume hm => simp [invGSMPDA] at hm
        | cons γ tail => cases hstep with | succ h1 hrem => cases h1 with
          | epsilon hm =>
              dsimp only [invGSMPDA] at hm
              rcases Finset.mem_image.mp hm with ⟨⟨q', pq⟩, hm', heq⟩; cases heq
              rcases ih q' inp ((pq ++ tail).map some ++ [none]) qf (pq ++ tail) (Or.inl rfl)
                (by simpa [List.map_append, List.append_assoc] using hrem) with ⟨rfl, r, hr⟩
              exact ⟨rfl, r, .head (.epsilon hm') hr⟩
          | consume hm => simp [invGSMPDA] at hm
      · cases hstep with | succ h1 _ => exact False.elim (not_pdaStep_nil_stack h1)
private theorem invGSMPDA_sound {α β σ Γ : Type} [Fintype α] [DecidableEq σ] [DecidableEq α]
    [DecidableEq Γ] (M : PDA (β ⊕ Unit) σ Γ) (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    ∀ (n : ℕ) (st : InvGSMState σ G.Q α (maxGSMOut G)) (inp : List (α ⊕ Unit)) (s : List Γ)
      (qf : InvGSMState σ G.Q α (maxGSMOut G)), st ≠ .init →
      PDADerivesN (invGSMPDA M G) n ⟨st, inp, s.map some ++ [none]⟩ ⟨qf, [], []⟩ →
      match st with
      | .init => True | .done qM => inp = [] ∧ ∃ r, PDADerives M ⟨qM, [], s⟩ ⟨r, [], []⟩
      | .afterEnd qM => inp = [] ∧ ∃ r, PDADerives M ⟨qM, [Sum.inr ()], s⟩ ⟨r, [], []⟩
      | .sim qM qG buf => ∃ u : List α, inp = endMarkerEncode u ∧ G.accept (G.evalState qG u) = true ∧
          ∃ r, PDADerives M ⟨qM, (emitRem G buf ++ G.evalOut qG u).map Sum.inl ++ [Sum.inr ()], s⟩
            ⟨r, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro st inp s qf _ h0
      generalize hc : (⟨st, inp, s.map some ++ [none]⟩ :
          PDAConfig (α ⊕ Unit) (InvGSMState σ G.Q α (maxGSMOut G)) (Option Γ)) = c at h0
      cases h0; exfalso; have hs := congrArg PDAConfig.stack hc; simp at hs
  | succ m ih =>
      intro st inp s qf hni hstep; cases st with
      | init => exact False.elim (hni rfl)
      | done qM => exact invGSMPDA_done_sound M G (m + 1) qM inp _ qf s (Or.inl rfl) hstep
      | afterEnd qM => cases s with
        | nil => cases hstep with | succ h1 _ => cases h1 <;> simp [invGSMPDA] at *
        | cons γ tail => cases hstep with | succ h1 hrem => cases h1 with
          | consume hm => simp [invGSMPDA] at hm
          | epsilon hm =>
              dsimp only [invGSMPDA] at hm; split_ifs at hm <;>
                (rcases Finset.mem_image.mp hm with ⟨⟨q', pq⟩, hm', heq⟩; cases heq)
              · rcases ih (.afterEnd q') inp (pq ++ tail) qf (by simp)
                  (by simpa [List.map_append, List.append_assoc] using hrem) with ⟨rfl, r, hr⟩
                exact ⟨rfl, r, .head (.epsilon hm') hr⟩
              · rcases invGSMPDA_done_sound M G m q' inp _ qf (pq ++ tail) (Or.inl rfl)
                  (by simpa [List.map_append, List.append_assoc] using hrem) with ⟨rfl, r, hr⟩
                exact ⟨rfl, r, .head (.consume hm') hr⟩
      | sim qM qG buf => cases s with
        | nil => cases hstep with | succ h1 _ => cases h1 <;> simp [invGSMPDA] at *
        | cons γ tail => cases hstep with | succ h1 hrem => cases h1 with
          | epsilon hm =>
              dsimp only [invGSMPDA] at hm; split_ifs at hm
              · rcases Finset.mem_image.mp hm with ⟨⟨q', pq⟩, hm', heq⟩; cases heq
                rcases ih (.sim q' qG buf) inp (pq ++ tail) qf (by simp)
                  (by simpa [List.map_append, List.append_assoc] using hrem) with ⟨u, rfl, ha, r, hr⟩
                exact ⟨u, rfl, ha, r, .head (.epsilon hm') hr⟩
              · cases buf with
                | none => exact False.elim (Finset.notMem_empty _ hm)
                | some p =>
                    dsimp only at hm; split_ifs at hm with hlt
                    · rcases Finset.mem_image.mp hm with ⟨⟨q', pq⟩, hm', heq⟩; cases heq
                      rcases ih (.sim q' qG _) inp (pq ++ tail) qf (by simp)
                        (by simpa [List.map_append, List.append_assoc] using hrem) with ⟨u, rfl, ha, r, hr⟩
                      refine ⟨u, rfl, ha, r, ?_⟩
                      rw [(stepEmitBuf_spec G p hlt).1, List.cons_append, List.map_cons, List.cons_append]
                      exact .head (.consume hm') hr
                    · exact False.elim (Finset.notMem_empty _ hm)
          | @consume _ _ tok inp' _ _ _ hm => cases buf with
            | some _ => cases tok <;> simp [invGSMPDA] at hm
            | none => cases tok with
              | inl a =>
                  dsimp only [invGSMPDA] at hm; split_ifs at hm
                  · exact False.elim (Finset.notMem_empty _ hm)
                  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                    rcases ih (.sim qM (G.step qG a) (initBuf G qG a)) inp' (γ :: tail)
                      qf (by simp) (by simpa using hrem) with ⟨u, rfl, ha, r, hr⟩
                    rw [emitRem_initBuf] at hr
                    exact ⟨a :: u, rfl, ha, r, by simpa [emitRem, PNP.GG69TrioAndTransducerCore.GSM.evalOut] using hr⟩
              | inr u0 =>
                  cases u0; dsimp only [invGSMPDA] at hm; split_ifs at hm with hc
                  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                    rcases ih (.afterEnd qM) inp' (γ :: tail) qf (by simp) (by simpa using hrem) with ⟨rfl, r, hr⟩
                    exact ⟨[], rfl, hc.2, r, by simpa [emitRem, PNP.GG69TrioAndTransducerCore.GSM.evalOut] using hr⟩
                  · exact False.elim (Finset.notMem_empty _ hm)
private theorem invGSMPDA_complete_done {α β σ Γ : Type} [Fintype α] [DecidableEq σ]
    [DecidableEq α] [DecidableEq Γ] (M : PDA (β ⊕ Unit) σ Γ)
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    ∀ {n : ℕ} {q r : σ} {s : List Γ}, PDADerivesN M n ⟨q, [], s⟩ ⟨r, [], []⟩ →
      PDADerives (invGSMPDA M G) ⟨.done q, [], s.map some ++ [none]⟩ ⟨.done r, [], []⟩
  | 0, q, _, _, h0 => by
      cases h0; exact .single (by
        simpa using PDAStep.epsilon (M := invGSMPDA M G) (q' := .done q) (s := []) (pushed := [])
          (Finset.mem_singleton_self _))
  | _ + 1, _, _, _, h => by
      cases h with | succ h1 hrem => cases h1 with | @epsilon _ q1 _ γ tail pushed hm =>
        exact .head (.epsilon (s := tail.map some ++ [none]) (Finset.mem_image.mpr ⟨(q1, pushed), hm, rfl⟩))
          (by simpa [List.map_append, List.append_assoc] using invGSMPDA_complete_done M G hrem)
private theorem invGSMPDA_complete_afterEnd {α β σ Γ : Type} [Fintype α] [DecidableEq σ]
    [DecidableEq α] [DecidableEq Γ] {M : PDA (β ⊕ Unit) σ Γ} (hdet : M.IsDeterministic)
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    ∀ (n : ℕ) {q r : σ} {s : List Γ}, PDADerivesN M n ⟨q, [Sum.inr ()], s⟩ ⟨r, [], []⟩ →
      ∃ qf, PDADerives (invGSMPDA M G) ⟨.afterEnd q, [], s.map some ++ [none]⟩ ⟨qf, [], []⟩
  | 0, _, _, _, h0 => by cases h0
  | m + 1, q, r, s, hm => by
      cases hm with | succ h1 hrem => cases h1 with
      | @epsilon _ q1 _ γ tail pushed hs =>
          have hne : (M.step q none γ).Nonempty := ⟨(q1, pushed), hs⟩
          rcases invGSMPDA_complete_afterEnd hdet G m hrem with ⟨qf, hq⟩
          exact ⟨qf, .head (.epsilon (s := tail.map some ++ [none]) (by
            simp only [invGSMPDA, hne, ↓reduceIte]; exact Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))
            (by simpa [List.map_append, List.append_assoc] using hq)⟩
      | @consume _ q1 _ _ γ tail pushed hs =>
          have hne : ¬ (M.step q none γ).Nonempty := fun hne =>
            absurd (hdet.2.2 q γ hne (Sum.inr ())) (Finset.ne_empty_of_mem hs)
          exact ⟨.done r, .head (.epsilon (s := tail.map some ++ [none]) (by
            simp only [invGSMPDA, hne, ↓reduceIte]; exact Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))
            (by simpa [List.map_append, List.append_assoc] using invGSMPDA_complete_done M G hrem)⟩
private theorem invGSMPDA_complete_sim {α β σ Γ : Type} [Fintype α] [DecidableEq σ]
    [DecidableEq α] [DecidableEq Γ] {M : PDA (β ⊕ Unit) σ Γ} (hdet : M.IsDeterministic)
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) :
    ∀ (K : ℕ) (u : List α) (n : ℕ) (qM r : σ) (qG : G.Q)
      (buf : Option (EmitPos G.Q α (maxGSMOut G))) (s : List Γ),
      u.length + n = K → (∀ p, buf = some p → p.idx.1 < (G.out p.q0 p.tok).length) →
      G.accept (G.evalState qG u) = true →
      PDADerivesN M n ⟨qM, (emitRem G buf ++ G.evalOut qG u).map Sum.inl ++ [Sum.inr ()], s⟩ ⟨r, [], []⟩ →
      ∃ qf, PDADerives (invGSMPDA M G) ⟨.sim qM qG buf, endMarkerEncode u, s.map some ++ [none]⟩
        ⟨qf, [], []⟩ := by
  intro K; induction K using Nat.strong_induction_on with | h K ih =>
      intro u n qM r qG buf s hK hwf ha hn
      have hs : s ≠ [] := fun hs0 => by
        subst hs0; generalize hc1 : (⟨qM, (emitRem G buf ++ G.evalOut qG u).map Sum.inl ++
            [Sum.inr ()], []⟩ : PDAConfig (β ⊕ Unit) σ Γ) = c1 at hn
        cases hn with
        | zero => exact absurd (congrArg PDAConfig.input hc1) (by simp)
        | succ h1 _ => subst hc1; exact not_pdaStep_nil_stack h1
      obtain ⟨γ, tail, rfl⟩ := List.exists_cons_of_ne_nil hs
      by_cases hne : (M.step qM none γ).Nonempty
      · generalize hinp : (emitRem G buf ++ G.evalOut qG u).map (@Sum.inl β Unit) ++ [Sum.inr ()] = inp0 at hn
        generalize hc1 : (⟨qM, inp0, γ :: tail⟩ : PDAConfig (β ⊕ Unit) σ Γ) = c1 at hn
        cases hn with
        | zero => cases hc1
        | succ h1 hrem =>
            subst hc1; cases h1 with
            | @epsilon _ q1 _ _ _ pushed hs =>
                rcases ih (u.length + _) (by omega) u _ q1 r qG buf (pushed ++ tail) rfl hwf ha
                  (hinp ▸ hrem) with ⟨qf, df⟩
                exact ⟨qf, .head (.epsilon (s := tail.map some ++ [none]) (by
                  simp only [invGSMPDA, hne, ↓reduceIte]; exact Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))
                  (by simpa [List.map_append, List.append_assoc] using df)⟩
            | @consume _ _ x _ _ _ _ h => exact False.elim (Finset.ne_empty_of_mem h (hdet.2.2 qM γ hne x))
      · cases buf with
        | some p =>
            have hlt := hwf p rfl; have hspec := stepEmitBuf_spec G p hlt; rw [hspec.1] at hn
            generalize hc1 : (⟨qM, Sum.inl (stepEmitBuf G p hlt).1 ::
                ((emitRem G (stepEmitBuf G p hlt).2 ++ G.evalOut qG u).map Sum.inl ++ [Sum.inr ()]),
                γ :: tail⟩ : PDAConfig (β ⊕ Unit) σ Γ) = c1 at hn
            cases hn with | succ h1 hrem => subst hc1; cases h1 with
              | @epsilon _ _ _ _ _ pushed hs => exact False.elim (hne ⟨(_, pushed), hs⟩)
              | @consume _ q1 _ _ _ _ pushed hs =>
                  rcases ih (u.length + _) (by omega) u _ q1 r qG _ (pushed ++ tail) rfl hspec.2 ha hrem
                    with ⟨qf, df⟩
                  exact ⟨qf, .head (.epsilon (s := tail.map some ++ [none]) (by
                    simp only [invGSMPDA, hne, ↓reduceIte, hlt]; exact Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩))
                    (by simpa [List.map_append, List.append_assoc] using df)⟩
        | none => cases u with
          | nil =>
              simp only [PNP.GG69TrioAndTransducerCore.GSM.evalState] at ha
              cases hn with | succ h1 hrem => cases h1 with
                | @epsilon _ _ _ _ _ pushed hs => exact False.elim (hne ⟨(_, pushed), hs⟩)
                | @consume _ q1 _ _ _ _ pushed hs =>
                    have hst : PDAStep (invGSMPDA M G)
                        ⟨.sim qM qG none, endMarkerEncode [], some γ :: (tail.map some ++ [none])⟩
                        ⟨.afterEnd qM, [], [some γ] ++ (tail.map some ++ [none])⟩ :=
                      .consume (by simp only [invGSMPDA, hne, ha, not_false_eq_true, and_self,
                        ↓reduceIte, Finset.mem_singleton])
                    rcases invGSMPDA_complete_afterEnd hdet G _ (.succ (.consume hs) hrem) with ⟨qf, df⟩
                    exact ⟨qf, .head hst df⟩
          | cons a u' =>
              have hst : PDAStep (invGSMPDA M G)
                  ⟨.sim qM qG none, endMarkerEncode (a :: u'), some γ :: (tail.map some ++ [none])⟩
                  ⟨.sim qM (G.step qG a) (initBuf G qG a), endMarkerEncode u',
                    [some γ] ++ (tail.map some ++ [none])⟩ := by
                simpa [endMarkerEncode] using (PDAStep.consume (M := invGSMPDA M G)
                  (w := endMarkerEncode u') (s := tail.map some ++ [none]) (pushed := [some γ])
                  (by simp only [invGSMPDA, hne, not_false_eq_true, ↓reduceIte, Finset.mem_singleton]) :
                  PDAStep (invGSMPDA M G) _ _)
              have hwf' : ∀ p, initBuf G qG a = some p → p.idx.1 < (G.out p.q0 p.tok).length := fun p hp => by
                simp only [initBuf] at hp; split_ifs at hp with hl; cases hp; exact hl
              have hn' : PDADerivesN M n ⟨qM, (emitRem G (initBuf G qG a) ++
                  G.evalOut (G.step qG a) u').map Sum.inl ++ [Sum.inr ()], γ :: tail⟩ ⟨r, [], []⟩ := by
                simp only [emitRem_initBuf G qG a]; simpa [emitRem, PNP.GG69TrioAndTransducerCore.GSM.evalOut] using hn
              rcases ih (u'.length + n) (by simp only [List.length_cons] at hK; omega) u' n qM r
                (G.step qG a) (initBuf G qG a) (γ :: tail) rfl hwf' ha hn' with ⟨qf, df⟩
              exact ⟨qf, .head hst df⟩
/-- Deterministic context-free languages are closed under inverse deterministic GSM images. -/
theorem dcfl_closed_invGSM {α β : Type} [Fintype α] [Fintype β]
    (G : PNP.GG69TrioAndTransducerCore.GSM α β) {L : Language β}
    (hL : IsDeterministicContextFree L) : IsDeterministicContextFree (invGSM G L) := by
  classical
  obtain ⟨σ, Γ, _, _, M, hdet, _, hacc⟩ := hL
  let _ : DecidableEq σ := Classical.decEq σ; let _ : DecidableEq α := Classical.decEq α
  let _ : DecidableEq Γ := Classical.decEq Γ; let M' := invGSMPDA M G
  refine ⟨InvGSMState σ G.Q α (maxGSMOut G), Option Γ, inferInstance, inferInstance, M',
    invGSMPDA_det hdet G, ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
  ext z; change z ∈ M'.accepts ↔ z ∈ (fun w : List α => endMarkerEncode w) '' invGSM G L; constructor
  · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M').mp hder with ⟨n, hn⟩
    cases n with | zero => cases hn | succ m => cases hn with | succ h1 hrem => cases h1 with
      | epsilon hm =>
          dsimp only [M', invGSMPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
          rcases invGSMPDA_sound M G m (.sim M.start G.start none) z [M.startStack] qf (by simp)
            (by simpa using hrem) with ⟨u, rfl, ha, r, hr⟩
          have hmL : endMarkerEncode (G.evalOut G.start u) ∈ M.accepts :=
            ⟨r, by simpa [emitRem, endMarkerEncode] using hr⟩
          rw [hacc] at hmL; rcases hmL with ⟨v, hv, hev⟩
          exact ⟨u, ⟨ha, (endMarkerEncode_injective hev.symm) ▸ hv⟩, rfl⟩
      | consume hm => simp [M', invGSMPDA] at hm
  · rintro ⟨u, ⟨ha, ho⟩, rfl⟩
    have hmL : endMarkerEncode (G.evalOut G.start u) ∈ M.accepts := by rw [hacc]; exact ⟨G.evalOut G.start u, ho, rfl⟩
    rcases hmL with ⟨r, hr⟩; rcases (pdaDerives_iff_exists_n M).mp hr with ⟨n, hn⟩
    have hinit : PDAStep M' ⟨.init, endMarkerEncode u, [none]⟩
        ⟨.sim M.start G.start none, endMarkerEncode u, [M.startStack].map some ++ [none]⟩ := by
      simpa using (PDAStep.epsilon (M := M') (s := [])
        (pushed := [some M.startStack, none]) (by simp [M', invGSMPDA]))
    rcases invGSMPDA_complete_sim hdet G (u.length + n) u n M.start r G.start none [M.startStack]
      rfl (fun _ h => by cases h) ha (by simpa [emitRem, endMarkerEncode] using hn) with ⟨qf, df⟩
    exact ⟨qf, .head hinit df⟩
/-- Right quotient `L / R = { w | ∃ y ∈ R, w ++ y ∈ L }`. -/
def rightQuotient {T : Type} (L R : Language T) : Language T :=
  { w | ∃ y ∈ R, w ++ y ∈ L }
/-- Control states for the right-quotient deterministic PDA `quotPDA M D`. -/
inductive QuotState (σ : Type) where | init | run (q : σ) | done
  deriving DecidableEq
instance instFintypeQuotState {σ : Type} [Fintype σ] : Fintype (QuotState σ) :=
  Fintype.ofEquiv (Unit ⊕ σ ⊕ Unit)
    ⟨fun | .inl () => .init | .inr (.inl q) => .run q | .inr (.inr ()) => .done,
     fun | .init => .inl () | .run q => .inr (.inl q) | .done => .inr (.inr ()),
     fun | .inl () | .inr (.inl _) | .inr (.inr ()) => rfl, fun | .init | .run _ | .done => rfl⟩
/-- Deterministic PDA over `T ⊕ Unit` recognizing `endMarkerEncode '' rightQuotient L D.accepts`. -/
noncomputable def quotPDA {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) :
    PDA (T ⊕ Unit) (QuotState σ) (Option (QuotCell σ Q Γ)) where
  start := .init
  startStack := none
  step st inp top := match st, inp, top with
    | .init, none, none => {(.run M.start, buildQuotPushed M D (emptyQuotSummary σ Q) [M.startStack] ++ [none])}
    | .run q, none, some c => (M.step q none c.sym).image fun p => (.run p.1, buildQuotPushed M D c.below p.2)
    | .run q, some (.inl a), some c =>
        if ¬ (M.step q none c.sym).Nonempty then
          (M.step q (some (.inl a)) c.sym).image fun p => (.run p.1, buildQuotPushed M D c.below p.2)
        else ∅
    | .run q, some (.inr ()), some c =>
        if ¬ (M.step q none c.sym).Nonempty ∧ (q, D.start) ∈ c.cur.endRel then {(.done, [])} else ∅
    | .done, none, _ => {(.done, [])}
    | _, _, _ => ∅
private theorem quotPDA_det {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [DecidableEq Γ] {M : PDA (T ⊕ Unit) σ Γ} (hdet : M.IsDeterministic)
    (D : DFA T Q) : (quotPDA M D).IsDeterministic := by
  refine ⟨fun st top => ?_, fun st a top => ?_, fun st top hne a => ?_⟩
  · cases st <;> cases top <;> simp [quotPDA]; exact Finset.card_image_le.trans (hdet.1 _ _)
  · cases st <;> cases a <;> cases top <;> simp [quotPDA] <;>
      try (split_ifs; simp [Finset.card_image_le.trans (hdet.2.1 _ _ _)]; simp)
  · cases st <;> cases top <;> cases a <;> simp only [quotPDA] at hne ⊢
    · rename_i q c _; simp [(Finset.image_nonempty.mp hne).ne_empty]
    · rename_i q c _; simp [(Finset.image_nonempty.mp hne).ne_empty]
private theorem quotDone_sound {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [DecidableEq Γ] {M : PDA (T ⊕ Unit) σ Γ} {D : DFA T Q} :
    ∀ {n : ℕ} {w : List (T ⊕ Unit)} {ts : List (Option (QuotCell σ Q Γ))} {qf : QuotState σ},
      PDADerivesN (quotPDA M D) n ⟨.done, w, ts⟩ ⟨qf, [], []⟩ → w = []
  | 0, _, _, _, h0 => by cases h0; rfl
  | _ + 1, _, _, _, h => by
      cases h with | succ h1 hrem => cases h1 with
      | epsilon hm => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; exact quotDone_sound hrem
      | consume hm => simp [quotPDA] at hm
private theorem quotRun_sound {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [DecidableEq Γ] {M : PDA (T ⊕ Unit) σ Γ} {D : DFA T Q} :
    ∀ {n : ℕ} {q : σ} {w : List (T ⊕ Unit)} {ts : List (Option (QuotCell σ Q Γ))}
      {s : List Γ} {qf : QuotState σ}, QuotTagged M D ts s →
      PDADerivesN (quotPDA M D) n ⟨.run q, w, ts⟩ ⟨qf, [], []⟩ →
      ∃ u y : List T, w = endMarkerEncode u ∧ D.eval y ∈ D.accept ∧
        ∃ r, PDADerives M ⟨q, u.map Sum.inl ++ y.map Sum.inl ++ [Sum.inr ()], s⟩ ⟨r, [], []⟩
  | 0, _, _, _, _, _, hts, h0 => by cases h0; cases hts
  | _ + 1, q, w, ts, s, qf, hts, h => by
      cases h with | succ h1 hrem => cases hts with
      | base => cases h1 <;> simp [quotPDA] at *
      | @push γ ts_tail s_tail htail => cases h1 with
        | epsilon hm =>
            rcases Finset.mem_image.mp hm with ⟨⟨q1, p1⟩, hm', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rcases quotRun_sound (quotTagged_buildPushed M D htail p1) hrem with ⟨u, y, rfl, hy, r, hr⟩
            exact ⟨u, y, rfl, hy, r, .head (.epsilon hm') hr⟩
        | @consume _ st2 tok inp' _ _ _ hm =>
            rcases tok with a | ⟨⟩
            · dsimp only [quotPDA] at hm; split_ifs at hm
              · exact False.elim (Finset.notMem_empty _ hm)
              · rcases Finset.mem_image.mp hm with ⟨⟨q1, p1⟩, hm', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                rcases quotRun_sound (quotTagged_buildPushed M D htail p1) hrem with ⟨u, y, rfl, hy, r, hr⟩
                exact ⟨a :: u, y, rfl, hy, r, .head (.consume hm') hr⟩
            · dsimp only [quotPDA] at hm; split_ifs at hm with hcond
              · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; have hw0 : inp' = [] := quotDone_sound hrem; subst hw0
                rcases (quotSummaryOfStack_spec M D (γ :: s_tail)).2.2 q D.start |>.mp hcond.2 with ⟨y, hy, r, hr⟩
                exact ⟨[], y, rfl, hy, r, hr⟩
              · exact False.elim (Finset.notMem_empty _ hm)
private theorem quotDone_complete {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) :
    ∀ ts : List (Option (QuotCell σ Q Γ)), PDADerives (quotPDA M D) ⟨.done, [], ts⟩ ⟨.done, [], []⟩
  | [] => .refl
  | t :: ts => .head (.epsilon (Finset.mem_singleton_self _ : (.done, []) ∈ (quotPDA M D).step .done none t))
      (quotDone_complete M D ts)
private theorem quotRun_complete {T σ Q Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Q] [DecidableEq Q] [DecidableEq Γ] {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) (D : DFA T Q) :
    ∀ {n : ℕ} {q r : σ} {u y : List T} {ts : List (Option (QuotCell σ Q Γ))} {s : List Γ},
      QuotTagged M D ts s → D.eval y ∈ D.accept →
      PDADerivesN M n ⟨q, u.map Sum.inl ++ y.map Sum.inl ++ [Sum.inr ()], s⟩ ⟨r, [], []⟩ →
      ∃ qf, PDADerives (quotPDA M D) ⟨.run q, endMarkerEncode u, ts⟩ ⟨qf, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro q r u y ts s hts _ h0
      generalize hc : (⟨q, u.map Sum.inl ++ y.map Sum.inl ++ [Sum.inr ()], s⟩ :
          PDAConfig (T ⊕ Unit) σ Γ) = c at h0
      cases h0; exfalso; have hi := congrArg PDAConfig.input hc; simp at hi
  | succ m ih =>
      intro q r u y ts s hts hy hm; cases hts with
      | base =>
          generalize hc : (⟨q, u.map Sum.inl ++ y.map Sum.inl ++ [Sum.inr ()], []⟩ :
              PDAConfig (T ⊕ Unit) σ Γ) = c at hm
          cases hm with | succ h1 _ => subst hc; exact False.elim (not_pdaStep_nil_stack h1)
      | @push γ ts_tail s_tail htail =>
          generalize hinp : u.map (@Sum.inl T Unit) ++ y.map (@Sum.inl T Unit) ++ [Sum.inr ()] = inp at hm
          generalize hc : (⟨q, inp, γ :: s_tail⟩ : PDAConfig (T ⊕ Unit) σ Γ) = c at hm
          cases hm with | succ h1 hrem => subst hc; cases h1 with
          | @epsilon _ q1 _ _ _ pushed hs =>
              rcases ih (quotTagged_buildPushed M D htail pushed) hy (hinp ▸ hrem) with ⟨qf, df⟩
              exact ⟨qf, .head (.epsilon (Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩)) df⟩
          | @consume _ q1 tok w' _ _ pushed hs =>
              have hne : ¬ (M.step q none γ).Nonempty := fun hne =>
                absurd (hdet.2.2 q γ hne tok) (Finset.ne_empty_of_mem hs)
              cases u with
              | nil =>
                  simp only [List.map_nil, List.nil_append] at hinp
                  have hend : (q, D.start) ∈ (quotSummaryOfStack M D (γ :: s_tail)).endRel :=
                    (quotSummaryOfStack_spec M D (γ :: s_tail)).2.2 q D.start |>.mpr ⟨y, hy, r,
                      (pdaDerives_iff_exists_n M).mpr ⟨m + 1, hinp ▸ .succ (.consume hs) hrem⟩⟩
                  have hst : PDAStep (quotPDA M D) ⟨.run q, endMarkerEncode [],
                      some ⟨γ, quotSummaryOfStack M D (γ :: s_tail), quotSummaryOfStack M D s_tail⟩ :: ts_tail⟩
                      ⟨.done, [], ts_tail⟩ :=
                    PDAStep.consume (M := quotPDA M D) (w := []) (s := ts_tail) (pushed := [])
                      (by simp only [quotPDA, hne, hend, not_false_eq_true, and_self, ↓reduceIte,
                        Finset.mem_singleton])
                  exact ⟨.done, .head hst (quotDone_complete M D ts_tail)⟩
              | cons a u' =>
                  simp only [List.map_cons, List.cons_append, List.cons.injEq] at hinp; obtain ⟨rfl, rfl⟩ := hinp
                  rcases ih (quotTagged_buildPushed M D htail pushed) hy hrem with ⟨qf, df⟩
                  exact ⟨qf, .head (.consume (by
                    simp only [quotPDA, hne, not_false_eq_true, ↓reduceIte]
                    exact Finset.mem_image.mpr ⟨(q1, pushed), hs, rfl⟩)) df⟩
/-- Deterministic context-free languages are closed under right quotient with regular languages. -/
theorem dcfl_closed_rightQuotient_regular {T : Type} [Fintype T]
    (L R : Language T) (hL : IsDeterministicContextFree L) (hR : R.IsRegular) :
    IsDeterministicContextFree (rightQuotient L R) := by
  classical
  obtain ⟨σ, Γ, _, _, M, hdet, _, hacc⟩ := hL; obtain ⟨Q, _, D, hD⟩ := hR
  let _ : DecidableEq T := Classical.decEq T; let _ : DecidableEq σ := Classical.decEq σ
  let _ : DecidableEq Q := Classical.decEq Q; let _ : DecidableEq Γ := Classical.decEq Γ
  let M' := quotPDA M D
  refine ⟨QuotState σ, Option (QuotCell σ Q Γ), inferInstance, inferInstance, M',
    quotPDA_det hdet D, ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
  ext z; change z ∈ M'.accepts ↔ z ∈ (fun w : List T => endMarkerEncode w) '' rightQuotient L R; constructor
  · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M').mp hder with ⟨n, hn⟩
    cases n with | zero => cases hn | succ m => cases hn with | succ h1 hrem => cases h1 with
      | epsilon hm =>
          dsimp only [M', quotPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
          rcases quotRun_sound (quotTagged_buildPushed M D QuotTagged.base [M.startStack]) hrem with
            ⟨u, y, rfl, hy, r, hr⟩
          have hmL : endMarkerEncode (u ++ y) ∈ M.accepts := ⟨r, by simpa [endMarkerEncode, List.append_assoc] using hr⟩
          rw [hacc] at hmL; rcases hmL with ⟨v, hvL, hev⟩
          exact ⟨u, ⟨y, by rw [← hD]; exact hy, (endMarkerEncode_injective hev.symm) ▸ hvL⟩, rfl⟩
      | consume hm => simp [M', quotPDA] at hm
  · rintro ⟨u, ⟨y, hyR, huyL⟩, rfl⟩
    have hyD : D.eval y ∈ D.accept := by rw [← hD] at hyR; exact hyR
    have hmL : endMarkerEncode (u ++ y) ∈ M.accepts := by rw [hacc]; exact ⟨u ++ y, huyL, rfl⟩
    rcases hmL with ⟨r, hr⟩
    rcases (pdaDerives_iff_exists_n M).mp (by simpa [endMarkerEncode, List.append_assoc] using hr) with ⟨n, hn⟩
    have hinit : PDAStep M' ⟨.init, endMarkerEncode u, [none]⟩ ⟨.run M.start, endMarkerEncode u,
        buildQuotPushed M D (emptyQuotSummary σ Q) [M.startStack] ++ [none]⟩ := by
      simpa using (PDAStep.epsilon (M := M') (s := [])
        (pushed := buildQuotPushed M D (emptyQuotSummary σ Q) [M.startStack] ++ [none])
        (by dsimp only [M', quotPDA]; exact Finset.mem_singleton_self _))
    rcases quotRun_complete hdet D (quotTagged_buildPushed M D QuotTagged.base [M.startStack]) hyD
      (by simpa [endMarkerEncode, List.append_assoc] using hn) with ⟨qf, df⟩
    exact ⟨qf, .head hinit df⟩
end ClosureAndKnuthBridge

/-! ## Section 4: Rosenkrantz–Stearns (1970) `LL(k)` & `StrongLL(k)` Hierarchy -/
section LLkHierarchy
open PNP.Ogden68 (Alpha3)
/-- Single leftmost derivation step in `G`: expands the leftmost nonterminal (`pre` terminals). -/
def LeftmostStep {N T : Type} (G : LRGrammar N T) (u v : List (Sym N T)) : Prop :=
  ∃ (pre : List T) (p : ProdRule N T) (suf : List (Sym N T)),
    p ∈ G.prods ∧ u = ofTerminals pre ++ [Sym.nt p.lhs] ++ suf ∧ v = ofTerminals pre ++ p.rhs ++ suf
/-- Leftmost derivation relation `u ⇒*_lm v`. -/
abbrev LeftmostDeriv {N T : Type} (G : LRGrammar N T) :
    List (Sym N T) → List (Sym N T) → Prop :=
  Relation.ReflTransGen (LeftmostStep G)
/-- A grammar `G` is `LL(k)` (Rosenkrantz–Stearns 1970) when any two productions of `A` in a
shared left context `(pre, suf)` whose terminal continuations share `firstK k` coincide. -/
def IsLLk {N T : Type} (G : LRGrammar N T) (k : ℕ) : Prop :=
  ∀ (pre y₁ y₂ : List T) (A : N) (suf : List (Sym N T)) (p₁ p₂ : ProdRule N T),
    LeftmostDeriv G [Sym.nt G.start] (ofTerminals pre ++ [Sym.nt A] ++ suf) →
    p₁ ∈ G.prods → p₁.lhs = A →
    LeftmostDeriv G (ofTerminals pre ++ p₁.rhs ++ suf) (ofTerminals (pre ++ y₁)) →
    p₂ ∈ G.prods → p₂.lhs = A →
    LeftmostDeriv G (ofTerminals pre ++ p₂.rhs ++ suf) (ofTerminals (pre ++ y₂)) →
    firstK k y₁ = firstK k y₂ → p₁ = p₂
/-- A grammar `G` is `StrongLL(k)` when production choice depends only on `A` and `firstK k`. -/
def IsStrongLL {N T : Type} (G : LRGrammar N T) (k : ℕ) : Prop :=
  ∀ (pre₁ pre₂ y₁ y₂ : List T) (A : N) (suf₁ suf₂ : List (Sym N T)) (p₁ p₂ : ProdRule N T),
    LeftmostDeriv G [Sym.nt G.start] (ofTerminals pre₁ ++ [Sym.nt A] ++ suf₁) →
    LeftmostDeriv G [Sym.nt G.start] (ofTerminals pre₂ ++ [Sym.nt A] ++ suf₂) →
    p₁ ∈ G.prods → p₁.lhs = A →
    LeftmostDeriv G (ofTerminals pre₁ ++ p₁.rhs ++ suf₁) (ofTerminals (pre₁ ++ y₁)) →
    p₂ ∈ G.prods → p₂.lhs = A →
    LeftmostDeriv G (ofTerminals pre₂ ++ p₂.rhs ++ suf₂) (ofTerminals (pre₂ ++ y₂)) →
    firstK k y₁ = firstK k y₂ → p₁ = p₂
/-- The `LL(k)` language family `IsLLkLanguage k L`. -/
def IsLLkLanguage {T : Type} (k : ℕ) (L : Set (List T)) : Prop :=
  ∃ (N : Type) (_ : DecidableEq N) (G : LRGrammar N T), IsLLk G k ∧ language G = L
/-- The `StrongLL(k)` language family `IsStrongLLkLanguage k L`. -/
def IsStrongLLkLanguage {T : Type} (k : ℕ) (L : Set (List T)) : Prop :=
  ∃ (N : Type) (_ : DecidableEq N) (G : LRGrammar N T), IsStrongLL G k ∧ language G = L
private theorem leftDeriv_ofTerminals_pre {N T : Type} {G : LRGrammar N T} (pre : List T)
    {u v : List (Sym N T)} (h : LeftmostDeriv G u v) :
    LeftmostDeriv G (ofTerminals pre ++ u) (ofTerminals pre ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
      rcases hst with ⟨p0, r, s, hr, rfl, rfl⟩
      exact ih.tail ⟨pre ++ p0, r, s, hr, by simp [ofTerminals_append], by simp [ofTerminals_append]⟩
private theorem leftDeriv_append_right {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (r : List (Sym N T)) (h : LeftmostDeriv G u v) :
    LeftmostDeriv G (u ++ r) (v ++ r) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
      rcases hst with ⟨p0, p, s, hp, rfl, rfl⟩
      exact ih.tail ⟨p0, p, s ++ r, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩
private theorem split_leftmost_unique {N T : Type} {pre₁ pre₂ : List T} {A₁ A₂ : N}
    {suf₁ suf₂ : List (Sym N T)}
    (h : ofTerminals pre₁ ++ [Sym.nt A₁] ++ suf₁ = ofTerminals pre₂ ++ [Sym.nt A₂] ++ suf₂) :
    pre₁ = pre₂ ∧ A₁ = A₂ ∧ suf₁ = suf₂ := by
  induction pre₁ generalizing pre₂ with
  | nil => cases pre₂ with
    | nil =>
        simp only [ofTerminals_nil, List.nil_append, List.cons_append, List.cons.injEq, Sym.nt.injEq] at h
        exact ⟨rfl, h.1, h.2⟩
    | cons _ _ => simp [ofTerminals_cons] at h
  | cons a₁ t₁ ih => cases pre₂ with
    | nil => simp [ofTerminals_cons] at h
    | cons a₂ t₂ =>
        simp only [ofTerminals_cons, List.cons_append, List.cons.injEq, Sym.tm.injEq] at h
        rcases h with ⟨rfl, hrest⟩; rcases ih hrest with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
private theorem not_leftStep_ofTerminals {N T : Type} {G : LRGrammar N T}
    {w : List T} {v : List (Sym N T)} (h : LeftmostStep G (ofTerminals w) v) : False := by
  rcases h with ⟨_, p, _, _, hEq, _⟩; exact not_nt_mem_ofTerminals p.lhs w (hEq ▸ by simp)
private theorem leftDeriv_ofTerminals_eq {N T : Type} {G : LRGrammar N T}
    {w : List T} {v : List (Sym N T)} (h : LeftmostDeriv G (ofTerminals w) v) : v = ofTerminals w := by
  induction h with | refl => rfl | tail _ hst ih => subst ih; exact False.elim (not_leftStep_ofTerminals hst)
private theorem rightmostDeriv_append_ofTerminals_right {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (t : List T) (h : RightmostDeriv G u v) :
    RightmostDeriv G (u ++ ofTerminals t) (v ++ ofTerminals t) := by
  induction h with
  | refl => exact RightmostDeriv.refl _
  | snoc _ hst ih =>
      rcases hst with ⟨α, p, w, hp, rfl, rfl⟩
      exact ih.snoc ⟨α, p, w ++ t, hp, by simp [ofTerminals_append, List.append_assoc],
        by simp [ofTerminals_append, List.append_assoc]⟩
private theorem leftDeriv_to_rightDeriv {N T : Type} {G : LRGrammar N T} :
    ∀ {u v : List (Sym N T)}, LeftmostDeriv G u v → ∀ (r : List (Sym N T)) (w : List T),
      RightmostDeriv G (v ++ r) (ofTerminals w) → RightmostDeriv G (u ++ r) (ofTerminals w) := by
  intro u v h; induction h with
  | refl => intro _ _ hd; exact hd
  | @tail mid z _ hst ih =>
      intro r w hd; rcases hst with ⟨pre, p, suf, hp, hmid, hz⟩; rw [hz, List.append_assoc] at hd
      rcases rightmostDeriv_append_to_ofTerminals (s₁ := ofTerminals pre ++ p.rhs) (s₂ := suf ++ r)
        (by simpa [List.append_assoc] using hd) with ⟨w₁, w₂, rfl, hd₁, hd₂⟩
      rcases rightmostDeriv_append_to_ofTerminals hd₁ with ⟨wp, wr, hw₁, hdp, hdr⟩
      obtain rfl : wp = pre := ofTerminals_injective (rightmostDeriv_ofTerminals_eq hdp)
      have hmid_der : RightmostDeriv G (mid ++ r) (ofTerminals ((wp ++ wr) ++ w₂)) := by
        rw [hmid, List.append_assoc]
        have h2 : RightmostStep G (ofTerminals wp ++ [Sym.nt p.lhs] ++ ofTerminals w₂)
            (ofTerminals wp ++ p.rhs ++ ofTerminals w₂) :=
          ⟨ofTerminals wp, p, w₂, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩
        have h3 : RightmostDeriv G (ofTerminals wp ++ p.rhs ++ ofTerminals w₂)
            (ofTerminals ((wp ++ wr) ++ w₂)) := by
          simpa [ofTerminals_append, List.append_assoc] using
            (rightmostDeriv_append_ofTerminals_right w₂ hdr).append_left (ofTerminals wp)
        exact by simpa [List.append_assoc] using ((hd₂.append_left (ofTerminals wp ++ [Sym.nt p.lhs])).snoc h2).trans h3
      exact ih r _ (by simpa [← hw₁] using hmid_der)
/-- Every `LeftmostDeriv` terminating at `ofTerminals w` lifts to `RightmostDeriv`. -/
theorem leftmostDeriv_to_rightmostDeriv {N T : Type} {G : LRGrammar N T}
    {w : List T} (h : LeftmostDeriv G [Sym.nt G.start] (ofTerminals w)) :
    RightmostDeriv G [Sym.nt G.start] (ofTerminals w) :=
  leftDeriv_to_rightDeriv h [] w (by simpa using RightmostDeriv.refl (G := G) (ofTerminals w))
/-- Every `StrongLL(k)` grammar is an `LL(k)` grammar. -/
theorem isStrongLL_imp_isLLk {N T : Type} {G : LRGrammar N T} {k : ℕ} (h : IsStrongLL G k) : IsLLk G k :=
  fun pre y₁ y₂ A suf p₁ p₂ hd hp₁ hl₁ hy₁ hp₂ hl₂ hy₂ hfk =>
    h pre pre y₁ y₂ A suf suf p₁ p₂ hd hd hp₁ hl₁ hy₁ hp₂ hl₂ hy₂ hfk
/-- Every `StrongLL(k)` language is an `LL(k)` language. -/
theorem isStrongLLkLanguage_subset_isLLkLanguage {T : Type} {k : ℕ} {L : Set (List T)}
    (h : IsStrongLLkLanguage k L) : IsLLkLanguage k L :=
  let ⟨N, instN, G, hS, hEq⟩ := h; ⟨N, instN, G, isStrongLL_imp_isLLk hS, hEq⟩
/-- Monotonicity of `IsLLk`: `k₁ ≤ k₂ → IsLLk G k₁ → IsLLk G k₂`. -/
theorem llk_of_le {N T : Type} {G : LRGrammar N T} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : IsLLk G k₁) : IsLLk G k₂ :=
  fun pre y₁ y₂ A suf p₁ p₂ hd hp₁ hl₁ hy₁ hp₂ hl₂ hy₂ hfk =>
    h pre y₁ y₂ A suf p₁ p₂ hd hp₁ hl₁ hy₁ hp₂ hl₂ hy₂ (firstK_eq_of_le hle hfk)
/-- Monotonicity `IsLLk G k → IsLLk G (k + 1)`. -/
theorem llk_mono {N T : Type} {G : LRGrammar N T} {k : ℕ} (h : IsLLk G k) : IsLLk G (k + 1) :=
  llk_of_le (Nat.le_succ k) h
/-- Monotonicity `IsLLkLanguage k₁ L → IsLLkLanguage k₂ L` when `k₁ ≤ k₂`. -/
theorem isLLkLanguage_mono {T : Type} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {L : Set (List T)}
    (h : IsLLkLanguage k₁ L) : IsLLkLanguage k₂ L :=
  let ⟨N, instN, G, hL, hEq⟩ := h; ⟨N, instN, G, llk_of_le hle hL, hEq⟩
private inductive ValidLMTrace {N T : Type} (G : LRGrammar N T) :
    List (ProdRule N T) → List (Sym N T) → List (Sym N T) → Prop where
  | nil (u : List (Sym N T)) : ValidLMTrace G [] u u
  | cons (pre : List T) (p : ProdRule N T) (suf : List (Sym N T)) {tr : List (ProdRule N T)}
      {v : List (Sym N T)} :
      p ∈ G.prods → ValidLMTrace G tr (ofTerminals pre ++ p.rhs ++ suf) v →
      ValidLMTrace G (p :: tr) (ofTerminals pre ++ [Sym.nt p.lhs] ++ suf) v
private theorem ValidLMTrace.toDeriv {N T : Type} {G : LRGrammar N T}
    {tr : List (ProdRule N T)} {u v : List (Sym N T)} (h : ValidLMTrace G tr u v) : LeftmostDeriv G u v := by
  induction h with | nil _ => exact .refl | cons pre p suf hp _ ih => exact .head ⟨pre, p, suf, hp, rfl, rfl⟩ ih
private theorem leftDeriv_exists_trace {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (h : LeftmostDeriv G u v) : ∃ tr, ValidLMTrace G tr u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _⟩
  | head hst _ ih =>
      rcases hst with ⟨pre, p, suf, hp, rfl, rfl⟩; rcases ih with ⟨tr, htr⟩
      exact ⟨p :: tr, .cons pre p suf hp htr⟩
private theorem validLMTrace_ofTerminals_pre {N T : Type} {G : LRGrammar N T} {tr : List (ProdRule N T)}
    {u v : List (Sym N T)} (h : ValidLMTrace G tr u v) :
    ∀ (pre : List T) (suf : List (Sym N T)), u = ofTerminals pre ++ suf → ∃ suf', v = ofTerminals pre ++ suf' := by
  induction h with
  | nil _ => intro _ suf hEq; exact ⟨suf, hEq⟩
  | @cons pre0 p0 suf0 tr' v0 _ _ ih =>
      intro pre suf hEq
      have hle : pre.length ≤ pre0.length := by
        by_contra hgt; have hk : pre0.length < pre.length := Nat.lt_of_not_ge hgt
        have hnth := congrArg (·[pre0.length]?) hEq
        rw [List.append_assoc, List.getElem?_append_right (by simp [ofTerminals_length]), ofTerminals_length,
          Nat.sub_self, List.cons_append, List.getElem?_cons_zero,
          List.getElem?_append_left (by simp [ofTerminals_length]; exact hk)] at hnth
        simp [ofTerminals] at hnth
      have htake := congrArg (List.take pre.length) hEq
      rw [List.append_assoc, List.take_append_of_le_length (by simp [ofTerminals_length]; exact hle),
        List.take_append_of_le_length (by simp [ofTerminals_length])] at htake
      have heq := ofTerminals_injective (by simpa [ofTerminals, ← List.map_take] using htake)
      have hd := List.take_append_drop pre.length pre0; rw [heq] at hd
      obtain ⟨pre', hpre0⟩ : pre <+: pre0 := ⟨pre0.drop pre.length, hd⟩; subst hpre0
      rcases ih (pre ++ pre') (p0.rhs ++ suf0) (by simp [ofTerminals_append, List.append_assoc]) with ⟨suf', rfl⟩
      exact ⟨ofTerminals pre' ++ suf', by simp [ofTerminals_append, List.append_assoc]⟩
private theorem validLMTrace_diverge {N T : Type} {G : LRGrammar N T} {K : ℕ} (hLL : IsLLk G K)
    {tr₁ tr₂ : List (ProdRule N T)} {cur tgt₁ tgt₂ : List (Sym N T)} {u₁ u₂ : List T}
    (hc : LeftmostDeriv G [Sym.nt G.start] cur)
    (h₁ : ValidLMTrace G tr₁ cur tgt₁) (ht1 : tgt₁ = ofTerminals u₁)
    (h₂ : ValidLMTrace G tr₂ cur tgt₂) (ht2 : tgt₂ = ofTerminals u₂) (hne : u₁ ≠ u₂) :
    ∃ (pre rem₁ rem₂ : List T) (A : N) (suf : List (Sym N T)) (p₁ p₂ : ProdRule N T),
      u₁ = pre ++ rem₁ ∧ u₂ = pre ++ rem₂ ∧ firstK K rem₁ ≠ firstK K rem₂ ∧
      LeftmostDeriv G [Sym.nt G.start] (ofTerminals pre ++ [Sym.nt A] ++ suf) ∧
      p₁ ∈ G.prods ∧ p₁.lhs = A ∧ p₂ ∈ G.prods ∧ p₂.lhs = A ∧
      LeftmostDeriv G (ofTerminals pre ++ p₁.rhs ++ suf) (ofTerminals u₁) ∧
      LeftmostDeriv G (ofTerminals pre ++ p₂.rhs ++ suf) (ofTerminals u₂) := by
  induction h₁ generalizing tr₂ u₂ with
  | nil _ =>
      rw [ht1] at h₂
      exact False.elim (hne (ofTerminals_injective (leftDeriv_ofTerminals_eq (G := G) (ht2 ▸ h₂.toDeriv)).symm))
  | @cons pre p₁ suf tr₁' _ hp₁ hrem₁ ih =>
      generalize hcur₂ : ofTerminals pre ++ [Sym.nt p₁.lhs] ++ suf = cur₂ at h₂
      cases h₂ with
      | nil =>
          have hd : LeftmostDeriv G (ofTerminals u₂) (ofTerminals u₁) :=
            ht1 ▸ ht2 ▸ hcur₂ ▸ (ValidLMTrace.cons pre p₁ suf hp₁ hrem₁).toDeriv
          exact False.elim (hne (ofTerminals_injective (leftDeriv_ofTerminals_eq (G := G) hd)))
      | cons pre₂ p₂ suf₂ hp₂ hrem₂ =>
          subst ht1 ht2
          rcases split_leftmost_unique (by simpa only [List.append_assoc] using hcur₂)
            with ⟨rfl, hlhs, rfl⟩
          rcases validLMTrace_ofTerminals_pre hrem₁ pre (p₁.rhs ++ suf) (List.append_assoc _ _ _) with ⟨s₁, hs₁⟩
          rcases validLMTrace_ofTerminals_pre hrem₂ pre (p₂.rhs ++ suf) (List.append_assoc _ _ _) with ⟨s₂, hs₂⟩
          rcases split_ofTerminals hs₁.symm with ⟨pre', rem₁, hu₁, rfl, hpre₁⟩
          obtain rfl := ofTerminals_injective hu₁
          rcases split_ofTerminals hs₂.symm with ⟨pre₂', rem₂, hu₂, rfl, hpre₂⟩
          obtain rfl := ofTerminals_injective hu₂
          by_cases heq : p₁ = p₂
          · subst heq; exact ih (hc.tail ⟨pre, p₁, suf, hp₁, rfl, rfl⟩) rfl hrem₂ rfl hne
          · refine ⟨pre, rem₁, rem₂, p₁.lhs, suf, p₁, p₂, hpre₁, hpre₂, ?_,
              hc, hp₁, rfl, hp₂, hlhs.symm, hpre₁.symm ▸ hrem₁.toDeriv, hpre₂.symm ▸ hrem₂.toDeriv⟩
            intro hfk; exact heq (hLL pre rem₁ rem₂ p₁.lhs suf p₁ p₂ hc hp₁ rfl
              (hpre₁.symm ▸ hrem₁.toDeriv) hp₂ hlhs.symm (hpre₂.symm ▸ hrem₂.toDeriv) hfk)
/-- Unrestricted context-free step replacing any nonterminal occurrence. -/
def Step {N T : Type} (G : LRGrammar N T) (u v : List (Sym N T)) : Prop :=
  ∃ (α : List (Sym N T)) (p : ProdRule N T) (β : List (Sym N T)),
    p ∈ G.prods ∧ u = α ++ [Sym.nt p.lhs] ++ β ∧ v = α ++ p.rhs ++ β
/-- Step-counted unrestricted context-free derivation `DerivN G n u v`. -/
inductive DerivN {N T : Type} (G : LRGrammar N T) : ℕ → List (Sym N T) → List (Sym N T) → Prop where
  | zero (u : List (Sym N T)) : DerivN G 0 u u
  | succ {n : ℕ} {u v z : List (Sym N T)} : Step G u v → DerivN G n v z → DerivN G (n + 1) u z
/-- Unrestricted context-free derivation relation `u ⇒* v`. -/
abbrev Deriv {N T : Type} (G : LRGrammar N T) : List (Sym N T) → List (Sym N T) → Prop := Relation.ReflTransGen (Step G)
private theorem Step.append_left {N T : Type} {G : LRGrammar N T} (l : List (Sym N T))
    {u v : List (Sym N T)} (h : Step G u v) : Step G (l ++ u) (l ++ v) := by
  rcases h with ⟨α, p, β, hp, rfl, rfl⟩
  exact ⟨l ++ α, p, β, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩
private theorem Step.append_right {N T : Type} {G : LRGrammar N T} (r : List (Sym N T))
    {u v : List (Sym N T)} (h : Step G u v) : Step G (u ++ r) (v ++ r) := by
  rcases h with ⟨α, p, β, hp, rfl, rfl⟩
  exact ⟨α, p, β ++ r, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩
private theorem Deriv.append_left {N T : Type} {G : LRGrammar N T} (l : List (Sym N T))
    {u v : List (Sym N T)} (h : Deriv G u v) : Deriv G (l ++ u) (l ++ v) := by
  induction h with | refl => exact .refl | tail _ hst ih => exact ih.tail (hst.append_left l)
private theorem Deriv.append_right {N T : Type} {G : LRGrammar N T} (r : List (Sym N T))
    {u v : List (Sym N T)} (h : Deriv G u v) : Deriv G (u ++ r) (v ++ r) := by
  induction h with | refl => exact .refl | tail _ hst ih => exact ih.tail (hst.append_right r)
private theorem derivN_iff_deriv {N T : Type} {G : LRGrammar N T} {u v : List (Sym N T)} :
    Deriv G u v ↔ ∃ n, DerivN G n u v := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero _⟩ | head hst _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .succ hst hn⟩
  · rintro ⟨n, hn⟩; induction hn with | zero => exact .refl | succ hst _ ih => exact .head hst ih
private theorem derivN_add {N T : Type} {G : LRGrammar N T} {n₁ n₂ : ℕ} {u v z : List (Sym N T)}
    (h₁ : DerivN G n₁ u v) (h₂ : DerivN G n₂ v z) : DerivN G (n₁ + n₂) u z := by
  induction h₁ with | zero => simpa using h₂ | succ hst _ ih => rw [Nat.succ_add]; exact .succ hst (ih h₂)
private theorem derivN_append_left {N T : Type} {G : LRGrammar N T} (l : List (Sym N T)) {n : ℕ}
    {u v : List (Sym N T)} (h : DerivN G n u v) : DerivN G n (l ++ u) (l ++ v) := by
  induction h with | zero => exact .zero _ | succ hst _ ih => exact .succ (hst.append_left l) ih
private theorem derivN_append_right {N T : Type} {G : LRGrammar N T} (r : List (Sym N T)) {n : ℕ}
    {u v : List (Sym N T)} (h : DerivN G n u v) : DerivN G n (u ++ r) (v ++ r) := by
  induction h with | zero => exact .zero _ | succ hst _ ih => exact .succ (hst.append_right r) ih
private theorem derivN_ofTerminals_eq {N T : Type} {G : LRGrammar N T} {n : ℕ} {w : List T} :
    ∀ {v : List (Sym N T)}, DerivN G n (ofTerminals w) v → n = 0 ∧ v = ofTerminals w := by
  intro v h; cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ hst _ =>
      rcases hst with ⟨_, p, _, _, hEq, _⟩
      exact False.elim (not_nt_mem_ofTerminals p.lhs w (hEq ▸ by simp))
private theorem derivN_append_to_ofTerminals {N T : Type} {G : LRGrammar N T} :
    ∀ {n : ℕ} {s₁ s₂ : List (Sym N T)} {w : List T}, DerivN G n (s₁ ++ s₂) (ofTerminals w) →
      ∃ n₁ n₂ : ℕ, ∃ w₁ w₂ : List T, n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        DerivN G n₁ s₁ (ofTerminals w₁) ∧ DerivN G n₂ s₂ (ofTerminals w₂) := by
  intro n; induction n with
  | zero =>
      intro s₁ s₂ w h; generalize hu : s₁ ++ s₂ = u at h; cases h
      rcases split_ofTerminals hu with ⟨w₁, w₂, rfl, rfl, hw⟩; exact ⟨0, 0, w₁, w₂, rfl, hw, .zero _, .zero _⟩
  | succ k ih =>
      intro s₁ s₂ w h; cases h with | succ hst hrem =>
        rcases hst with ⟨α, p, β, hp, hEq, rfl⟩
        by_cases hlt : α.length < s₁.length
        · have hle : (α ++ [Sym.nt p.lhs]).length ≤ s₁.length := by simp; omega
          have htake := congrArg (List.take (α ++ [Sym.nt p.lhs]).length) hEq
          rw [List.take_append_of_le_length hle, List.take_left] at htake
          obtain ⟨ρ, hs1⟩ : α ++ [Sym.nt p.lhs] <+: s₁ :=
            ⟨s₁.drop (α ++ [Sym.nt p.lhs]).length,
              by have hd := List.take_append_drop (α ++ [Sym.nt p.lhs]).length s₁; rwa [htake] at hd⟩
          have hβ : ρ ++ s₂ = β := (List.cons.inj (List.append_cancel_left (by
            simpa [← hs1, List.append_assoc] using hEq :
              α ++ ([Sym.nt p.lhs] ++ (ρ ++ s₂)) = α ++ ([Sym.nt p.lhs] ++ β)))).2
          rw [← hβ, show α ++ p.rhs ++ (ρ ++ s₂) = (α ++ p.rhs ++ ρ) ++ s₂ by simp [List.append_assoc]] at hrem
          rcases ih hrem with ⟨n₁, n₂, w₁, w₂, hn, hw, hd₁, hd₂⟩
          exact ⟨n₁ + 1, n₂, w₁, w₂, by omega, hw, .succ ⟨α, p, ρ, hp, by rw [← hs1, List.append_assoc], rfl⟩ hd₁, hd₂⟩
        · have hle : s₁.length ≤ α.length := by omega
          have htake := congrArg (List.take s₁.length) hEq
          rw [List.take_left, List.append_assoc, List.take_append_of_le_length hle] at htake
          obtain ⟨α₂, hα⟩ : s₁ <+: α :=
            ⟨α.drop s₁.length, by have hd := List.take_append_drop s₁.length α; rwa [← htake] at hd⟩
          rw [← hα, List.append_assoc, List.append_assoc] at hEq
          have hs2 : s₂ = α₂ ++ [Sym.nt p.lhs] ++ β := by simpa [List.append_assoc] using List.append_cancel_left hEq
          rw [← hα, show s₁ ++ α₂ ++ p.rhs ++ β = s₁ ++ (α₂ ++ p.rhs ++ β) by simp [List.append_assoc]] at hrem
          rcases ih hrem with ⟨n₁, n₂, w₁, w₂, hn, hw, hd₁, hd₂⟩
          exact ⟨n₁, n₂ + 1, w₁, w₂, by omega, hw, hd₁, .succ ⟨α₂, p, β, hp, hs2, rfl⟩ hd₂⟩
private theorem derivN_single_nt_head {N T : Type} {G : LRGrammar N T} {n : ℕ} {A : N}
    {w : List T} (h : DerivN G n [Sym.nt A] (ofTerminals w)) :
    ∃ (m : ℕ) (p : ProdRule N T), n = m + 1 ∧ p ∈ G.prods ∧ p.lhs = A ∧ DerivN G m p.rhs (ofTerminals w) := by
  generalize hs : ([Sym.nt A] : List (Sym N T)) = s₀ at h
  cases h with
  | zero => exact False.elim (not_nt_mem_ofTerminals A w (hs ▸ by simp))
  | succ hst hrem =>
      rcases hst with ⟨α, p, β, hp, hEq, rfl⟩; rw [← hs] at hEq
      have hlen := congrArg List.length hEq; simp at hlen
      have ha : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : β = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha hb; simp at hEq; exact ⟨_, p, rfl, hp, hEq.symm, by simpa using hrem⟩
private def splitFirstNT {N T : Type} : List (Sym N T) → List T × Option (N × List (Sym N T))
  | [] => ([], none) | .nt A :: rest => ([], some (A, rest))
  | .tm a :: rest => let res := splitFirstNT rest; (a :: res.1, res.2)
private theorem splitFirstNT_none {N T : Type} : ∀ {s : List (Sym N T)},
    (splitFirstNT s).2 = none → s = ofTerminals (splitFirstNT s).1
  | [], _ => rfl | .nt _ :: _, h => by simp [splitFirstNT] at h
  | .tm a :: _, h => by
      simp only [splitFirstNT] at h ⊢; rw [ofTerminals_cons]; exact congrArg (Sym.tm a :: ·) (splitFirstNT_none h)
private theorem splitFirstNT_some {N T : Type} : ∀ {s : List (Sym N T)} {A : N} {suf : List (Sym N T)},
    (splitFirstNT s).2 = some (A, suf) → s = ofTerminals (splitFirstNT s).1 ++ [Sym.nt A] ++ suf
  | [], _, _, h => by simp [splitFirstNT] at h
  | .nt _ :: _, _, _, h => by simp [splitFirstNT] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | .tm a :: _, _, _, h => by
      simp only [splitFirstNT] at h ⊢; rw [ofTerminals_cons, List.cons_append, List.cons_append]
      exact congrArg (Sym.tm a :: ·) (splitFirstNT_some h)
private theorem derivN_to_leftmostDeriv {N T : Type} {G : LRGrammar N T} :
    ∀ {n : ℕ} {s : List (Sym N T)} {w : List T}, DerivN G n s (ofTerminals w) → LeftmostDeriv G s (ofTerminals w) := by
  intro n; induction n with
  | zero => intro s w h; cases h; exact .refl
  | succ k ih =>
      intro s w h; cases hf : (splitFirstNT s).2 with
      | none => rw [splitFirstNT_none hf] at h; exact False.elim (Nat.succ_ne_zero _ (derivN_ofTerminals_eq h).1)
      | some pA =>
          rcases pA with ⟨A, suf⟩; have hsp := splitFirstNT_some hf
          have h' : DerivN G (k + 1) (ofTerminals (splitFirstNT s).1 ++ ([Sym.nt A] ++ suf)) (ofTerminals w) := by
            rw [← List.append_assoc, ← hsp]; exact h
          rcases derivN_append_to_ofTerminals h' with ⟨_, _, _, w₁₂, hsum0, hw0, h0, h12⟩
          rcases derivN_ofTerminals_eq h0 with ⟨rfl, hw0'⟩; obtain rfl := ofTerminals_injective hw0'.symm
          rcases derivN_append_to_ofTerminals h12 with ⟨_, n₂, w₁, w₂, hsum1, hw12, h1, h2⟩
          rcases derivN_single_nt_head h1 with ⟨m, p, rfl, hp, hlhs, hm⟩
          have hs' := hsp; rw [← hlhs] at hs'
          have hstep : LeftmostStep G s (ofTerminals (splitFirstNT s).1 ++ p.rhs ++ suf) :=
            ⟨(splitFirstNT s).1, p, suf, hp, hs', rfl⟩
          have hnext : DerivN G (m + n₂) (ofTerminals (splitFirstNT s).1 ++ p.rhs ++ suf) (ofTerminals w) := by
            rw [hw0, hw12, ofTerminals_append, ofTerminals_append]
            simpa [List.append_assoc] using derivN_append_left (ofTerminals (splitFirstNT s).1)
              (derivN_add (derivN_append_right suf hm) (derivN_append_left (ofTerminals w₁) h2))
          rw [show m + n₂ = k by omega] at hnext; exact .head hstep (ih hnext)
private theorem rightmostDeriv_to_deriv {N T : Type} {G : LRGrammar N T} {u v : List (Sym N T)}
    (h : RightmostDeriv G u v) : Deriv G u v := by
  induction h with
  | refl => exact .refl
  | snoc _ hst ih => rcases hst with ⟨α, p, w, hp, rfl, rfl⟩; exact ih.tail ⟨α, p, ofTerminals w, hp, rfl, rfl⟩
/-- Every rightmost derivation terminating in terminals yields a `LeftmostDeriv`. -/
theorem rightmostDeriv_to_leftmostDeriv {N T : Type} {G : LRGrammar N T}
    {w : List T} (h : RightmostDeriv G [Sym.nt G.start] (ofTerminals w)) :
    LeftmostDeriv G [Sym.nt G.start] (ofTerminals w) :=
  let ⟨_, hn⟩ := derivN_iff_deriv.mp (rightmostDeriv_to_deriv h); derivN_to_leftmostDeriv hn
/-- Every `LL(0)` language contains at most one word. -/
theorem ll0_language_subsingleton {T : Type} {L : Set (List T)} (hL : IsLLkLanguage 0 L) : L.Subsingleton := by
  intro u₁ hu₁ u₂ hu₂; by_contra hne; rcases hL with ⟨N, _, G, hLL0, rfl⟩
  rcases leftDeriv_exists_trace (rightmostDeriv_to_leftmostDeriv hu₁) with ⟨tr₁, h₁⟩
  rcases leftDeriv_exists_trace (rightmostDeriv_to_leftmostDeriv hu₂) with ⟨tr₂, h₂⟩
  rcases validLMTrace_diverge hLL0 .refl h₁ rfl h₂ rfl hne with ⟨_, _, _, _, _, _, _, _, _, hfk, _⟩
  exact hfk (by simp [firstK])
private def twoWordGrammar : LRGrammar Unit Bool := ⟨(), [⟨(), [.tm false]⟩, ⟨(), []⟩]⟩
private theorem twoWordGrammar_language : language twoWordGrammar = {[], [false]} := by
  ext w; change RightmostDeriv twoWordGrammar [Sym.nt ()] (ofTerminals w) ↔ _; constructor
  · intro hw
    have hshape : ∀ {v : List (Sym Unit Bool)}, RightmostDeriv twoWordGrammar [Sym.nt ()] v →
        v = [Sym.nt ()] ∨ v = ofTerminals [false] ∨ v = ofTerminals [] := by
      intro v hd; induction hd with
      | refl => exact Or.inl rfl
      | snoc _ hst ih =>
          rcases hst with ⟨α, p, w0, hp, hEq, rfl⟩
          rcases ih with h0 | h0 | h0
          · rw [h0] at hEq; have hl := congrArg List.length hEq; simp [ofTerminals_length] at hl
            obtain rfl : α = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : w0 = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp only [twoWordGrammar, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
          · exact False.elim (not_nt_mem_ofTerminals p.lhs [false] (by rw [← h0, hEq]; simp))
          · exact False.elim (not_nt_mem_ofTerminals p.lhs [] (by rw [← h0, hEq]; simp))
    rcases hshape hw with h0 | h0 | h0
    · exact False.elim (not_nt_mem_ofTerminals () w (by rw [h0]; simp))
    · exact Or.inr (ofTerminals_injective h0)
    · exact Or.inl (ofTerminals_injective h0)
  · rintro (rfl | rfl)
    · exact .single ⟨[], ⟨(), []⟩, [], by simp [twoWordGrammar], rfl, rfl⟩
    · exact .single ⟨[], ⟨(), [.tm false]⟩, [], by simp [twoWordGrammar], rfl, rfl⟩
/-- `LL(0) ⊊ LL(1)` over `Bool`: `{[], [false]}` is `StrongLL(1)` (hence `LL(1)`) and not `LL(0)`. -/
theorem ll0_strict_subset_ll1 :
    ∃ L : Set (List Bool), IsStrongLLkLanguage 1 L ∧ IsLLkLanguage 1 L ∧ ¬ IsLLkLanguage 0 L := by
  have hS1 : IsStrongLL twoWordGrammar 1 := by
    intro pre₁ pre₂ y₁ y₂ A suf₁ suf₂ p₁ p₂ hd₁ hd₂ hp₁ _ hy₁ hp₂ _ hy₂ hfk
    have hshape : ∀ (pre : List Bool) (suf : List (Sym Unit Bool)) {cur : List (Sym Unit Bool)},
        LeftmostDeriv twoWordGrammar [Sym.nt ()] cur → cur = ofTerminals pre ++ [Sym.nt A] ++ suf →
        pre = [] ∧ suf = [] := by
      intro pre suf cur hd hcur; cases hd using Relation.ReflTransGen.head_induction_on with
      | refl =>
          have hl := congrArg List.length hcur; simp [ofTerminals_length] at hl
          exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      | head hst hrem =>
          exfalso; rcases hst with ⟨p0, r, s, hr, hEq, rfl⟩
          have hl := congrArg List.length hEq; simp [ofTerminals_length] at hl
          have hp0 : p0 = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega); subst hp0 hs0
          simp only [twoWordGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · have h2 := leftDeriv_ofTerminals_eq (w := [false]) (by simpa [ofTerminals] using hrem)
            exact not_nt_mem_ofTerminals A [false] (by rw [← h2, hcur]; simp)
          · have h2 := leftDeriv_ofTerminals_eq (w := []) (by simpa [ofTerminals] using hrem)
            exact not_nt_mem_ofTerminals A [] (by rw [← h2, hcur]; simp)
    obtain ⟨rfl, rfl⟩ := hshape pre₁ suf₁ hd₁ rfl; obtain ⟨rfl, rfl⟩ := hshape pre₂ suf₂ hd₂ rfl
    simp only [twoWordGrammar, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> try rfl
    · simp only [ofTerminals_nil, List.nil_append, List.append_nil] at hy₁ hy₂
      have e1 := ofTerminals_injective (leftDeriv_ofTerminals_eq (w := [false]) (by simpa [ofTerminals] using hy₁)).symm
      have e2 := ofTerminals_injective (leftDeriv_ofTerminals_eq (w := []) (by simpa [ofTerminals] using hy₂)).symm
      rw [← e1, ← e2] at hfk; simp [firstK] at hfk
    · simp only [ofTerminals_nil, List.nil_append, List.append_nil] at hy₁ hy₂
      have e1 := ofTerminals_injective (leftDeriv_ofTerminals_eq (w := []) (by simpa [ofTerminals] using hy₁)).symm
      have e2 := ofTerminals_injective (leftDeriv_ofTerminals_eq (w := [false]) (by simpa [ofTerminals] using hy₂)).symm
      rw [← e1, ← e2] at hfk; simp [firstK] at hfk
  refine ⟨{[], [false]}, ⟨Unit, inferInstance, twoWordGrammar, hS1, twoWordGrammar_language⟩,
    isStrongLLkLanguage_subset_isLLkLanguage ⟨Unit, inferInstance, twoWordGrammar, hS1, twoWordGrammar_language⟩,
    fun h0 => by
      have hsub : ([] : List Bool) = [false] := ll0_language_subsingleton h0 (Or.inl rfl) (Or.inr rfl)
      cases hsub⟩
/-- Kurki-Suonio's grammar `S → a S A | ε, A → a^k b S | c` separating `LL(k)` vs `LL(k + 1)`
and `StrongLL(k)` vs `StrongLL(k + 1)` for every `k : ℕ`. -/
def kurkiSuonio (k : ℕ) : LRGrammar Bool Alpha3 where
  start := false
  prods :=
    [ ⟨false, [.tm .a, .nt false, .nt true]⟩, ⟨false, []⟩
    , ⟨true, List.replicate k (.tm .a) ++ [.tm .b, .nt false]⟩, ⟨true, [.tm .c]⟩ ]
private def NoBLess (k : ℕ) (w : List Alpha3) : Prop := ∀ i < k, w[i]? ≠ some .b
private theorem leftDeriv_kurki_repS (k n : ℕ) :
    LeftmostDeriv (kurkiSuonio k) [Sym.nt false]
      (ofTerminals (List.replicate n .a) ++ [Sym.nt false] ++ List.replicate n (Sym.nt true)) := by
  induction n with
  | zero => exact .refl
  | succ m ih =>
      refine ih.tail ⟨List.replicate m .a, ⟨false, [.tm .a, .nt false, .nt true]⟩,
        List.replicate m (Sym.nt true), by simp [kurkiSuonio], rfl, ?_⟩
      rw [List.replicate_succ', ofTerminals_append, List.append_assoc]
      simp [ofTerminals, List.replicate_succ, List.append_assoc]
/-- For every `k : ℕ`, `kurkiSuonio k` is NOT `LL(k)` (nor `StrongLL(k)`). -/
theorem kurkiSuonio_not_llk (k : ℕ) : ¬ IsLLk (kurkiSuonio k) k := by
  intro hLL
  let rSA : ProdRule Bool Alpha3 := ⟨false, [.tm .a, .nt false, .nt true]⟩
  let rEps : ProdRule Bool Alpha3 := ⟨false, []⟩
  let rAb : ProdRule Bool Alpha3 := ⟨true, List.replicate k (.tm .a) ++ [.tm .b, .nt false]⟩
  let rAc : ProdRule Bool Alpha3 := ⟨true, [.tm .c]⟩
  have hr1 : rSA ∈ (kurkiSuonio k).prods := by simp [kurkiSuonio, rSA]
  have hr2 : rEps ∈ (kurkiSuonio k).prods := by simp [kurkiSuonio, rEps]
  have hstep_A : LeftmostDeriv (kurkiSuonio k) [Sym.nt true] (ofTerminals (List.replicate k .a ++ [.b])) := by
    have s2 : LeftmostStep (kurkiSuonio k) [Sym.nt true]
        (ofTerminals (List.replicate k .a ++ [.b]) ++ [Sym.nt false]) :=
      ⟨[], rAb, [], by simp [kurkiSuonio, rAb], by simp [rAb], by simp [rAb, ofTerminals]⟩
    have s3 : LeftmostStep (kurkiSuonio k) (ofTerminals (List.replicate k .a ++ [.b]) ++ [Sym.nt false])
        (ofTerminals (List.replicate k .a ++ [.b])) :=
      ⟨List.replicate k .a ++ [.b], rEps, [], hr2, by simp [rEps], by simp [rEps]⟩
    exact .head s2 (.single s3)
  have hy2 : LeftmostDeriv (kurkiSuonio k) (ofTerminals [.a] ++ rEps.rhs ++ [Sym.nt true])
      (ofTerminals ([.a] ++ (List.replicate k .a ++ [.b]))) := by
    simpa [rEps, ofTerminals_append, List.append_assoc] using
      leftDeriv_ofTerminals_pre (G := kurkiSuonio k) [.a] hstep_A
  cases k with
  | zero =>
      have s1 : LeftmostStep (kurkiSuonio 0) (ofTerminals [] ++ rSA.rhs ++ [])
          (ofTerminals [.a] ++ [Sym.nt true]) :=
        ⟨[.a], rEps, [Sym.nt true], hr2, by simp [rSA, rEps, ofTerminals], by simp [rEps, ofTerminals]⟩
      have s2 : LeftmostStep (kurkiSuonio 0) (ofTerminals [.a] ++ [Sym.nt true]) (ofTerminals [.a, .c]) :=
        ⟨[.a], rAc, [], by simp [kurkiSuonio, rAc], by simp [rAc, ofTerminals], by simp [rAc, ofTerminals]⟩
      have hbad := hLL [] [.a, .c] [] false [] rSA rEps .refl hr1 rfl (.head s1 (.single s2)) hr2 rfl
        (by simp [rEps]; exact .refl) (by simp [firstK])
      simp [rSA, rEps] at hbad
  | succ k' =>
      have hd_init : LeftmostDeriv (kurkiSuonio (k' + 1)) [Sym.nt false]
          (ofTerminals [.a] ++ [Sym.nt false] ++ [Sym.nt true]) := by
        simpa [ofTerminals] using leftDeriv_kurki_repS (k' + 1) 1
      have hd_mid : LeftmostDeriv (kurkiSuonio (k' + 1)) (ofTerminals [.a] ++ rSA.rhs ++ [Sym.nt true])
          (ofTerminals ([.a] ++ List.replicate (k' + 1) .a) ++ [Sym.nt false] ++
            List.replicate (k' + 2) (Sym.nt true)) := by
        have hpre := leftDeriv_ofTerminals_pre (G := kurkiSuonio (k' + 1)) [.a, .a]
          (leftDeriv_append_right [Sym.nt true, Sym.nt true] (leftDeriv_kurki_repS (k' + 1) k'))
        have hrep : ([Alpha3.a] ++ List.replicate (k' + 1) Alpha3.a) =
            [.a, .a] ++ List.replicate k' .a := by simp [List.replicate_succ]
        have hrepT : List.replicate (k' + 2) (Sym.nt (T := Alpha3) true) =
            List.replicate k' (Sym.nt true) ++ [Sym.nt true, Sym.nt true] := by
          rw [List.replicate_succ', List.replicate_succ', List.append_assoc]; rfl
        rw [hrep, hrepT]; simpa [rSA, ofTerminals_append, ofTerminals, List.append_assoc] using hpre
      have hAc : ∀ (p : List Alpha3) (m : ℕ), LeftmostDeriv (kurkiSuonio (k' + 1))
          (ofTerminals p ++ List.replicate m (Sym.nt true)) (ofTerminals (p ++ List.replicate m .c)) := by
        intro p m; induction m generalizing p with
        | zero => simpa using (@Relation.ReflTransGen.refl _ (LeftmostStep (kurkiSuonio (k' + 1))) (ofTerminals p))
        | succ t ih =>
            have hst : LeftmostStep (kurkiSuonio (k' + 1))
                (ofTerminals p ++ List.replicate (t + 1) (Sym.nt true))
                (ofTerminals (p ++ [.c]) ++ List.replicate t (Sym.nt true)) :=
              ⟨p, rAc, List.replicate t (Sym.nt true), by simp [kurkiSuonio, rAc],
                by simp [rAc, List.replicate_succ], by simp [rAc, ofTerminals]⟩
            have hih := ih (p ++ [.c]); rw [ofTerminals_append] at hih
            exact .head hst (by simpa [ofTerminals, List.replicate_succ, List.append_assoc] using hih)
      have hsε : LeftmostStep (kurkiSuonio (k' + 1))
          (ofTerminals ([.a] ++ List.replicate (k' + 1) .a) ++ [Sym.nt false] ++ List.replicate (k' + 2) (Sym.nt true))
          (ofTerminals ([.a] ++ List.replicate (k' + 1) .a) ++ List.replicate (k' + 2) (Sym.nt true)) :=
        ⟨[.a] ++ List.replicate (k' + 1) .a, rEps, List.replicate (k' + 2) (Sym.nt true),
          hr2, by simp [rEps], by simp [rEps]⟩
      have hy1 : LeftmostDeriv (kurkiSuonio (k' + 1)) (ofTerminals [.a] ++ rSA.rhs ++ [Sym.nt true])
          (ofTerminals ([.a] ++ (List.replicate (k' + 1) .a ++ List.replicate (k' + 2) .c))) := by
        simpa [List.append_assoc] using (hd_mid.tail hsε).trans (hAc _ (k' + 2))
      have hbad := hLL [.a] (List.replicate (k' + 1) .a ++ List.replicate (k' + 2) .c)
        (List.replicate (k' + 1) .a ++ [.b]) false [Sym.nt true] rSA rEps hd_init
        hr1 rfl hy1 hr2 rfl hy2 (by simp [firstK])
      simp [rSA, rEps] at hbad
private theorem kurki_shape_deriv {k : ℕ} {s : List (Sym Bool Alpha3)}
    (hd : LeftmostDeriv (kurkiSuonio k) [Sym.nt false] s) :
    ∃ (pre : List Alpha3) (n : ℕ),
      s = ofTerminals pre ++ List.replicate n (Sym.nt true) ∨
      s = ofTerminals pre ++ [Sym.nt false] ++ List.replicate n (Sym.nt true) := by
  induction hd with
  | refl => exact ⟨[], 0, Or.inr rfl⟩
  | tail _ hst ih =>
      rcases hst with ⟨pre₀, p, suf₀, hp, hEq, rfl⟩; rcases ih with ⟨pre, n, h1 | h2⟩
      · cases n with
        | zero =>
            simp only [List.replicate_zero, List.append_nil] at h1
            exact False.elim (not_nt_mem_ofTerminals p.lhs pre (by rw [← h1, hEq]; simp))
        | succ m =>
            rw [h1, List.replicate_succ, ← List.singleton_append, ← List.append_assoc] at hEq
            rcases split_leftmost_unique hEq with ⟨rfl, hlhs, rfl⟩
            simp only [kurkiSuonio, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> simp at hlhs
            · exact ⟨pre ++ List.replicate k .a ++ [.b], m, Or.inr (by simp [ofTerminals, List.append_assoc])⟩
            · exact ⟨pre ++ [.c], m, Or.inl (by simp [ofTerminals, List.append_assoc])⟩
      · rw [h2] at hEq; rcases split_leftmost_unique hEq with ⟨rfl, hlhs, rfl⟩
        simp only [kurkiSuonio, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp at hlhs
        · exact ⟨pre ++ [.a], n + 1, Or.inr (by simp [ofTerminals, List.replicate_succ, List.append_assoc])⟩
        · exact ⟨pre, n, Or.inl (by simp)⟩
private theorem kurki_repA_head {k : ℕ} :
    ∀ {n m : ℕ} {w : List Alpha3},
      DerivN (kurkiSuonio k) n (List.replicate (m + 1) (Sym.nt true)) (ofTerminals w) →
      NoBLess k w ∧ (w[0]? = some .c ∨ w[k]? = some .b) := by
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
  intro m w h; rw [List.replicate_succ, ← List.singleton_append] at h
  rcases derivN_append_to_ofTerminals h with ⟨_, n₂, w₁, w₂, hsum, rfl, hnt, hrest⟩
  rcases derivN_single_nt_head hnt with ⟨_, p, rfl, hp, hlhs, hm₁⟩
  simp only [kurkiSuonio, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp at hlhs
  · rw [show List.replicate k (Sym.tm (N := Bool) Alpha3.a) ++ [Sym.tm Alpha3.b, Sym.nt false] =
      ofTerminals (List.replicate k Alpha3.a ++ [Alpha3.b]) ++ [Sym.nt false] by
        simp [ofTerminals]] at hm₁
    rcases derivN_append_to_ofTerminals hm₁ with ⟨_, _, w₀, _, _, rfl, h0, _⟩
    obtain ⟨_, hw0⟩ := derivN_ofTerminals_eq h0; obtain rfl := ofTerminals_injective hw0.symm
    refine ⟨fun i hi => ?_, Or.inr ?_⟩
    · simp only [List.append_assoc, List.getElem?_append_left (by simp [hi] : i < (List.replicate k Alpha3.a).length),
        List.getElem?_replicate, hi, ↓reduceIte]; intro hbad; cases hbad
    · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
      simp [List.length_replicate]
  · obtain ⟨_, hw1⟩ := derivN_ofTerminals_eq (w := [Alpha3.c]) (by simpa [ofTerminals] using hm₁)
    obtain rfl : w₁ = [.c] := ofTerminals_injective hw1
    have hw2 : NoBLess k w₂ := by
      cases m with
      | zero =>
          simp only [List.replicate_zero] at hrest
          obtain rfl := ofTerminals_injective (derivN_ofTerminals_eq (w := []) (by simpa using hrest)).2
          intro _ _; simp
      | succ m' => exact (ih n₂ (by omega) hrest).1
    refine ⟨fun i hi => ?_, Or.inl rfl⟩
    cases i with | zero => simp | succ j => simpa using hw2 j (by omega)
private theorem kurki_repS_noBLess {k : ℕ} :
    ∀ {n knt : ℕ} {w : List Alpha3},
      DerivN (kurkiSuonio k) n ([Sym.nt false] ++ List.replicate knt (Sym.nt true)) (ofTerminals w) → NoBLess k w := by
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
  intro knt w h
  rcases derivN_append_to_ofTerminals h with ⟨_, n₂, w₁, w₂, hsum, rfl, hnt, hrest⟩
  rcases derivN_single_nt_head hnt with ⟨_, p, rfl, hp, hlhs, hm₁⟩
  simp only [kurkiSuonio, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp at hlhs
  · rw [show ([Sym.tm Alpha3.a, Sym.nt false, Sym.nt true] : List (Sym Bool Alpha3)) =
      ofTerminals [Alpha3.a] ++ ([Sym.nt false] ++ [Sym.nt true]) by simp [ofTerminals]] at hm₁
    rcases derivN_append_to_ofTerminals hm₁ with ⟨_, nr, wa, wr, _, rfl, ha, hr⟩
    obtain ⟨_, hwa⟩ := derivN_ofTerminals_eq (w := [Alpha3.a]) (by simpa [ofTerminals] using ha)
    obtain rfl : wa = [.a] := ofTerminals_injective hwa
    have hcomb := derivN_add (derivN_append_right (List.replicate knt (Sym.nt true)) hr)
      (derivN_append_left (ofTerminals wr) hrest)
    have hsub : NoBLess k (wr ++ w₂) := ih (nr + n₂) (by omega) (knt := knt + 1)
      (by simpa [List.replicate_succ, List.append_assoc, ← ofTerminals_append] using hcomb)
    intro i hi; cases i with | zero => simp | succ j => simpa using hsub j (by omega)
  · obtain ⟨_, hw1⟩ := derivN_ofTerminals_eq (w := []) (by simpa [ofTerminals] using hm₁)
    obtain rfl : w₁ = [] := ofTerminals_injective hw1
    simp only [List.nil_append]; cases knt with
    | zero =>
        simp only [List.replicate_zero] at hrest
        obtain rfl := ofTerminals_injective (derivN_ofTerminals_eq (w := []) (by simpa using hrest)).2
        intro _ _; simp
    | succ m' => exact (kurki_repA_head hrest).1
/-- `kurkiSuonio k` is `StrongLL(k + 1)` (hence `LL(k + 1)`) for every `k : ℕ`. -/
theorem kurkiSuonio_strongLL (k : ℕ) : IsStrongLL (kurkiSuonio k) (k + 1) := by
  intro pre₁ pre₂ y₁ y₂ A suf₁ suf₂ p₁ p₂ hd₁ hd₂ hp₁ hl₁ hy₁ hp₂ hl₂ hy₂ hfk
  have toDeriv : ∀ {u v : List (Sym Bool Alpha3)}, LeftmostDeriv (kurkiSuonio k) u v → Deriv (kurkiSuonio k) u v := by
    intro u v h; induction h with | refl => exact .refl | tail _ hst ih =>
      rcases hst with ⟨p0, r, s0, hr, rfl, rfl⟩; exact ih.tail ⟨ofTerminals p0, r, s0, hr, rfl, rfl⟩
  have getTail : ∀ (pre : List Alpha3) (suf : List (Sym Bool Alpha3)),
      LeftmostDeriv (kurkiSuonio k) [Sym.nt false] (ofTerminals pre ++ [Sym.nt A] ++ suf) →
      ∃ m : ℕ, suf = List.replicate m (Sym.nt true) := by
    intro pre suf hd; rcases kurki_shape_deriv hd with ⟨p, n, h | h⟩
    · cases n with
      | zero =>
          simp only [List.replicate_zero, List.append_nil] at h
          exact False.elim (not_nt_mem_ofTerminals A p (by rw [← h]; simp))
      | succ m =>
          rcases split_leftmost_unique (by simpa [List.replicate_succ, List.append_assoc] using h) with ⟨_, rfl, rfl⟩
          exact ⟨m, rfl⟩
    · rcases split_leftmost_unique h with ⟨_, rfl, rfl⟩; exact ⟨n, rfl⟩
  rcases getTail pre₁ suf₁ hd₁ with ⟨m₁, rfl⟩; rcases getTail pre₂ suf₂ hd₂ with ⟨m₂, rfl⟩
  have extractY : ∀ (pre y : List Alpha3) (rhs : List (Sym Bool Alpha3)) (m : ℕ),
      LeftmostDeriv (kurkiSuonio k) (ofTerminals pre ++ rhs ++ List.replicate m (Sym.nt true))
        (ofTerminals (pre ++ y)) →
      ∃ n, DerivN (kurkiSuonio k) n (rhs ++ List.replicate m (Sym.nt true)) (ofTerminals y) := by
    intro pre y rhs m hd
    rcases derivN_iff_deriv.mp (toDeriv (by simpa only [List.append_assoc] using hd)) with ⟨n, hn⟩
    rcases derivN_append_to_ofTerminals (s₁ := ofTerminals pre)
        (s₂ := rhs ++ List.replicate m (Sym.nt true)) hn with ⟨_, n₂, w₁, w₂, _, hw, hpre, hrem⟩
    obtain ⟨_, hw₁⟩ := derivN_ofTerminals_eq hpre; obtain rfl := ofTerminals_injective hw₁
    obtain rfl : y = w₂ := List.append_cancel_left hw; exact ⟨n₂, hrem⟩
  have checkSA : ∀ {n₁ n₂ r₁ r₂ : ℕ} {x₁ x₂ : List Alpha3},
      DerivN (kurkiSuonio k) n₁ ([Sym.tm .a, Sym.nt false, Sym.nt true] ++ List.replicate r₁ (Sym.nt true))
        (ofTerminals x₁) →
      DerivN (kurkiSuonio k) n₂ ([] ++ List.replicate r₂ (Sym.nt true)) (ofTerminals x₂) →
      firstK (k + 1) x₁ = firstK (k + 1) x₂ → False := by
    intro n₁ n₂ r₁ r₂ x₁ x₂ hn1 hn2 heqk
    rw [show ([Sym.tm .a, Sym.nt false, Sym.nt true] ++ List.replicate r₁ (Sym.nt true) : List (Sym Bool Alpha3)) =
      ofTerminals [.a] ++ ([Sym.nt false] ++ List.replicate (r₁ + 1) (Sym.nt true)) by
        simp [ofTerminals, List.replicate_succ]] at hn1
    rcases derivN_append_to_ofTerminals hn1 with ⟨_, nb, w0, yr, _, rfl, h0, hb⟩
    obtain ⟨_, hw0⟩ := derivN_ofTerminals_eq (w := [Alpha3.a]) (by simpa [ofTerminals] using h0)
    obtain rfl : w0 = [.a] := ofTerminals_injective hw0
    have hnb1 : NoBLess (k + 1) (.a :: yr) := fun i hi => by
      cases i with | zero => simp | succ j => simpa using kurki_repS_noBLess hb j (by omega)
    cases r₂ with
    | zero =>
        obtain ⟨_, hx2⟩ := derivN_ofTerminals_eq (w := []) (by simpa using hn2)
        obtain rfl : x₂ = [] := ofTerminals_injective hx2; simp [firstK] at heqk
    | succ r₂' =>
        rcases kurki_repA_head (by simpa using hn2) with ⟨_, hc | hb'⟩
        · have h0eq := congrArg (·[0]?) heqk; simp [firstK, hc] at h0eq
        · have hkeq := congrArg (·[k]?) heqk
          rw [firstK, firstK, List.getElem?_take_of_lt (Nat.lt_succ_self k),
            List.getElem?_take_of_lt (Nat.lt_succ_self k)] at hkeq
          exact hnb1 k (Nat.lt_succ_self k) (hkeq.trans hb')
  have checkAbC : ∀ {n₁ n₂ r₁ r₂ : ℕ} {x₁ x₂ : List Alpha3},
      DerivN (kurkiSuonio k) n₁ ((List.replicate k (.tm .a) ++ [.tm .b, Sym.nt false]) ++
        List.replicate r₁ (Sym.nt true)) (ofTerminals x₁) →
      DerivN (kurkiSuonio k) n₂ ([Sym.tm .c] ++ List.replicate r₂ (Sym.nt true)) (ofTerminals x₂) →
      firstK (k + 1) x₁ = firstK (k + 1) x₂ → False := by
    intro n₁ n₂ r₁ r₂ x₁ x₂ hn1 hn2 heqk
    rw [show (List.replicate k (.tm Alpha3.a) ++ [.tm .b, Sym.nt false]) ++ List.replicate r₁ (Sym.nt true) =
      ofTerminals (List.replicate k .a ++ [.b]) ++ ([Sym.nt false] ++ List.replicate r₁ (Sym.nt true)) by
        simp [ofTerminals, List.append_assoc]] at hn1
    rcases derivN_append_to_ofTerminals hn1 with ⟨_, _, w0, _, _, rfl, h0, _⟩
    obtain rfl := ofTerminals_injective (derivN_ofTerminals_eq h0).2.symm
    rw [show ([Sym.tm .c] ++ List.replicate r₂ (Sym.nt true) : List (Sym Bool Alpha3)) =
      ofTerminals [.c] ++ List.replicate r₂ (Sym.nt true) by simp [ofTerminals]] at hn2
    rcases derivN_append_to_ofTerminals hn2 with ⟨_, _, w0', _, _, rfl, h0', _⟩
    obtain rfl := ofTerminals_injective (derivN_ofTerminals_eq h0').2.symm
    have h0eq := congrArg (·[0]?) heqk
    rw [firstK, firstK, List.getElem?_take_of_lt (Nat.zero_lt_succ k),
      List.getElem?_take_of_lt (Nat.zero_lt_succ k)] at h0eq
    cases k <;> simp at h0eq
  cases A <;> simp only [kurkiSuonio, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ <;>
    rcases hp₁ with rfl | rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl | rfl <;> simp at hl₁ hl₂ ⊢
  · exact False.elim (checkSA (extractY pre₁ y₁ _ m₁ hy₁).choose_spec (extractY pre₂ y₂ _ m₂ hy₂).choose_spec hfk)
  · exact False.elim (checkSA (extractY pre₂ y₂ _ m₂ hy₂).choose_spec (extractY pre₁ y₁ _ m₁ hy₁).choose_spec hfk.symm)
  · exact False.elim (checkAbC (extractY pre₁ y₁ _ m₁ hy₁).choose_spec (extractY pre₂ y₂ _ m₂ hy₂).choose_spec hfk)
  · exact False.elim (checkAbC (extractY pre₂ y₂ _ m₂ hy₂).choose_spec (extractY pre₁ y₁ _ m₁ hy₁).choose_spec hfk.symm)
/-- Kurki-Suonio's strict grammar and Strong `LL(k)` hierarchy: for every `k : ℕ`,
`kurkiSuonio k` is `StrongLL(k + 1)` and `LL(k + 1)`, yet neither `LL(k)` nor `StrongLL(k)`. -/
theorem kurkiSuonio_hierarchy (k : ℕ) :
    IsStrongLL (kurkiSuonio k) (k + 1) ∧ IsLLk (kurkiSuonio k) (k + 1) ∧
    ¬ IsLLk (kurkiSuonio k) k ∧ ¬ IsStrongLL (kurkiSuonio k) k :=
  ⟨kurkiSuonio_strongLL k, isStrongLL_imp_isLLk (kurkiSuonio_strongLL k),
   kurkiSuonio_not_llk k, fun h => kurkiSuonio_not_llk k (isStrongLL_imp_isLLk h)⟩
/-- Separation language `L_sep m := {a^n b^n | n ≥ 1} ∪ {a^n b^m c^n | n ≥ 1}` over `Alpha3`. -/
def L_sep (m : ℕ) : Set (List Alpha3) :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ (w = List.replicate n .a ++ List.replicate n .b ∨
     w = List.replicate n .a ++ List.replicate m .b ++ List.replicate n .c) }
/-- Canonical `LR(m + 1)` grammar `gSep m` generating `L_sep m` (`0 = S, 1 = A, 2 = B`). -/
def gSep (m : ℕ) : LRGrammar (Fin 3) Alpha3 where
  start := 0
  prods :=
    [ ⟨0, [.nt 1]⟩, ⟨0, [.nt 2]⟩
    , ⟨1, [.tm .a, .nt 1, .tm .b]⟩, ⟨1, [.tm .a, .tm .b]⟩
    , ⟨2, [.tm .a, .nt 2, .tm .c]⟩, ⟨2, [.tm .a] ++ List.replicate m (.tm .b) ++ [.tm .c]⟩ ]
private theorem split_single_nt {N T : Type} :
    ∀ {α : List (Sym N T)} {l r w : List T} {A B : N},
      α ++ [Sym.nt A] ++ ofTerminals w = ofTerminals l ++ [Sym.nt B] ++ ofTerminals r →
      α = ofTerminals l ∧ A = B ∧ w = r
  | [], [], _, _, _, _, h => by
      simp only [List.nil_append, ofTerminals_nil, List.cons_append, List.cons.injEq, Sym.nt.injEq] at h
      exact ⟨rfl, h.1, ofTerminals_injective h.2⟩
  | [], _ :: _, _, _, _, _, h => by simp [ofTerminals] at h
  | _ :: _, [], _, _, A, _, h => by
      simp only [List.cons_append, ofTerminals_nil, List.nil_append, List.cons.injEq] at h
      exact False.elim (not_nt_mem_ofTerminals A _ (by rw [← h.2]; simp))
  | _ :: _, _ :: _, _, _, _, _, h => by
      simp only [List.cons_append, ofTerminals_cons, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := split_single_nt h.2
      exact ⟨congrArg (· :: _) h.1, rfl, rfl⟩
private theorem rep_append_cons {α : Type} (k : ℕ) (x : α) (ys : List α) :
    List.replicate k x ++ x :: ys = x :: (List.replicate k x ++ ys) := by
  induction k with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
private theorem gSep_augment_shape (m : ℕ) {γ : List (Sym (Option (Fin 3)) Alpha3)}
    (h : RightmostDeriv (augment (gSep m)) [.nt none] γ) :
    γ = [.nt none] ∨ γ = [.nt (some 0)] ∨
    (∃ k : ℕ, γ = ofTerminals (List.replicate k .a) ++ [.nt (some 1)] ++ ofTerminals (List.replicate k .b)) ∨
    (∃ k : ℕ, γ = ofTerminals (List.replicate k .a) ++ [.nt (some 2)] ++ ofTerminals (List.replicate k .c)) ∨
    (∃ k : ℕ, 1 ≤ k ∧ (γ = ofTerminals (List.replicate k .a ++ List.replicate k .b) ∨
      γ = ofTerminals (List.replicate k .a ++ List.replicate m .b ++ List.replicate k .c))) := by
  induction h with
  | refl => exact Or.inl rfl
  | snoc _ hst ih =>
      rcases hst with ⟨α, p, w, hp, hEq, rfl⟩
      rcases ih with rfl | rfl | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, _, hT | hT⟩
      · have hl := congrArg List.length hEq; simp [ofTerminals_length] at hl
        obtain rfl : α = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · simp [liftProd] at hEq
      · have hl := congrArg List.length hEq; simp [ofTerminals_length] at hl
        obtain rfl : α = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · simp at hEq
        · simp only [liftProd] at hEq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hEq ⊢
          · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
      · rcases split_single_nt (hEq.symm.trans hk) with ⟨rfl, hlhs, rfl⟩
        simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩ <;> [simp at hlhs; simp only [liftProd] at hlhs ⊢]
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlhs
        · refine Or.inr (Or.inr (Or.inl ⟨k + 1, ?_⟩))
          simp [liftSyms, liftSym, ofTerminals, List.append_assoc, List.replicate_succ, rep_append_cons]
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, Or.inl ?_⟩)))
          simp [liftSyms, liftSym, ofTerminals, List.append_assoc, List.replicate_succ, rep_append_cons]
      · rcases split_single_nt (hEq.symm.trans hk) with ⟨rfl, hlhs, rfl⟩
        simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩ <;> [simp at hlhs; simp only [liftProd] at hlhs ⊢]
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlhs
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, ?_⟩)))
          simp [liftSyms, liftSym, ofTerminals, List.append_assoc, List.replicate_succ, rep_append_cons]
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, Or.inr ?_⟩)))
          simp [liftSyms, liftSym, ofTerminals, List.append_assoc, List.replicate_succ, rep_append_cons]
      · exact False.elim (not_nt_mem_ofTerminals p.lhs _ (by rw [← hT, hEq]; simp))
      · exact False.elim (not_nt_mem_ofTerminals p.lhs _ (by rw [← hT, hEq]; simp))
private theorem gSep_language (m : ℕ) : language (gSep m) = L_sep m := by
  ext w; rw [← augment_language_eq (gSep m)]; constructor
  · intro hw; rcases gSep_augment_shape m hw with h | h | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk1, hT | hT⟩
    · exact False.elim (not_nt_mem_ofTerminals (none : Option (Fin 3)) w (by rw [h]; simp))
    · exact False.elim (not_nt_mem_ofTerminals (some (0 : Fin 3)) w (by rw [h]; simp))
    · exact False.elim (not_nt_mem_ofTerminals (some (1 : Fin 3)) w (by rw [hk]; simp))
    · exact False.elim (not_nt_mem_ofTerminals (some (2 : Fin 3)) w (by rw [hk]; simp))
    · exact ⟨k, hk1, Or.inl (ofTerminals_injective hT)⟩
    · exact ⟨k, hk1, Or.inr (ofTerminals_injective hT)⟩
  · rintro ⟨n, hn, rfl | rfl⟩ <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    · have d1 : RightmostDeriv (augment (gSep m)) [.nt none] [.nt (some 1)] :=
        .snoc (.single ⟨[], ⟨none, [.nt (some 0)]⟩, [], by simp [augment, gSep], rfl, rfl⟩)
          ⟨[], liftProd ⟨0, [.nt 1]⟩, [], by simp [augment, gSep], rfl, rfl⟩
      have rep1 : ∀ r : ℕ, RightmostDeriv (augment (gSep m)) [.nt (some 1)]
          (ofTerminals (List.replicate r .a) ++ [.nt (some 1)] ++ ofTerminals (List.replicate r .b)) := by
        intro r; induction r with
        | zero => exact RightmostDeriv.refl _
        | succ t ih =>
            exact ih.snoc ⟨ofTerminals (List.replicate t .a), liftProd ⟨1, [.tm .a, .nt 1, .tm .b]⟩,
              List.replicate t .b, by simp [augment, gSep], by simp [liftProd],
              by simp [liftProd, liftSyms, liftSym, ofTerminals, List.append_assoc,
                List.replicate_succ, rep_append_cons]⟩
      exact (d1.trans (rep1 k)).snoc ⟨ofTerminals (List.replicate k .a), liftProd ⟨1, [.tm .a, .tm .b]⟩,
        List.replicate k .b, by simp [augment, gSep], by simp [liftProd],
        by simp [liftProd, liftSyms, liftSym, ofTerminals, List.append_assoc,
          List.replicate_succ, rep_append_cons]⟩
    · have d2 : RightmostDeriv (augment (gSep m)) [.nt none] [.nt (some 2)] :=
        .snoc (.single ⟨[], ⟨none, [.nt (some 0)]⟩, [], by simp [augment, gSep], rfl, rfl⟩)
          ⟨[], liftProd ⟨0, [.nt 2]⟩, [], by simp [augment, gSep], rfl, rfl⟩
      have rep2 : ∀ r : ℕ, RightmostDeriv (augment (gSep m)) [.nt (some 2)]
          (ofTerminals (List.replicate r .a) ++ [.nt (some 2)] ++ ofTerminals (List.replicate r .c)) := by
        intro r; induction r with
        | zero => exact RightmostDeriv.refl _
        | succ t ih =>
            exact ih.snoc ⟨ofTerminals (List.replicate t .a), liftProd ⟨2, [.tm .a, .nt 2, .tm .c]⟩,
              List.replicate t .c, by simp [augment, gSep], by simp [liftProd],
              by simp [liftProd, liftSyms, liftSym, ofTerminals, List.append_assoc,
                List.replicate_succ, rep_append_cons]⟩
      exact (d2.trans (rep2 k)).snoc ⟨ofTerminals (List.replicate k .a),
        liftProd ⟨2, [.tm .a] ++ List.replicate m (.tm .b) ++ [.tm .c]⟩, List.replicate k .c,
        by simp [augment, gSep], by simp [liftProd],
        by simp [liftProd, liftSyms, liftSym, ofTerminals, List.append_assoc,
          List.replicate_succ, rep_append_cons]⟩
private theorem repA_mid_eq : ∀ {i j : ℕ} {m₁ m₂ : List Alpha3},
    m₁.head? ≠ some .a → m₂.head? ≠ some .a →
    List.replicate i .a ++ m₁ = List.replicate j .a ++ m₂ → i = j
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, _, _, h₁, _, h => by simp [List.replicate_succ] at h; exact absurd (by rw [h]; rfl) h₁
  | _ + 1, 0, _, _, _, h₂, h => by simp [List.replicate_succ] at h; exact absurd (by rw [← h]; rfl) h₂
  | _ + 1, _ + 1, _, _, h₁, h₂, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg Nat.succ (repA_mid_eq h₁ h₂ h)
private theorem gSep_isLRk (m : ℕ) : IsLRk (gSep m) (m + 1) := by
  intro α₁ α₂ p₁ p₂ w₁ w₂ y ⟨hp1, hd1⟩ ⟨hp2, hd2⟩ hEq hfk
  have classify : ∀ {α p w}, p ∈ (augment (gSep m)).prods →
      RightmostDeriv (augment (gSep m)) [.nt none] (α ++ [Sym.nt p.lhs] ++ ofTerminals w) →
      (α = [] ∧ p = ⟨none, [.nt (some 0)]⟩ ∧ w = []) ∨
      (α = [] ∧ p = liftProd ⟨0, [.nt 1]⟩ ∧ w = []) ∨ (α = [] ∧ p = liftProd ⟨0, [.nt 2]⟩ ∧ w = []) ∨
      (∃ k : ℕ, α = ofTerminals (List.replicate k .a) ∧ w = List.replicate k .b ∧
        (p = liftProd ⟨1, [.tm .a, .nt 1, .tm .b]⟩ ∨ p = liftProd ⟨1, [.tm .a, .tm .b]⟩)) ∨
      (∃ k : ℕ, α = ofTerminals (List.replicate k .a) ∧ w = List.replicate k .c ∧
        (p = liftProd ⟨2, [.tm .a, .nt 2, .tm .c]⟩ ∨
         p = liftProd ⟨2, [.tm .a] ++ List.replicate m (.tm .b) ++ [.tm .c]⟩)) := by
    intro α p w hp hd; rcases gSep_augment_shape m hd with h | h | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, _, hT | hT⟩
    · have hl := congrArg List.length h; simp [ofTerminals_length] at hl
      obtain rfl : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.nil_append, ofTerminals_nil, List.append_nil, List.cons.injEq, Sym.nt.injEq, and_true] at h
      simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨_, _, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl, rfl⟩; simp [liftProd] at h]
    · have hl := congrArg List.length h; simp [ofTerminals_length] at hl
      obtain rfl : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.nil_append, ofTerminals_nil, List.append_nil, List.cons.injEq, Sym.nt.injEq, and_true] at h
      simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · simp at h
      · simp only [liftProd] at h; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · rcases split_single_nt hk with ⟨rfl, hlhs, rfl⟩
      simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩ <;> [simp at hlhs; simp only [liftProd] at hlhs]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlhs
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, Or.inr rfl⟩)))
    · rcases split_single_nt hk with ⟨rfl, hlhs, rfl⟩
      simp only [augment, gSep, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩ <;> [simp at hlhs; simp only [liftProd] at hlhs]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlhs
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl, Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl, Or.inr rfl⟩)))
    · exact False.elim (not_nt_mem_ofTerminals p.lhs _ (by rw [← hT]; simp))
    · exact False.elim (not_nt_mem_ofTerminals p.lhs _ (by rw [← hT]; simp))
  rcases classify hp1 hd1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨k₁, rfl, rfl, rfl | rfl⟩ | ⟨k₁, rfl, rfl, rfl | rfl⟩ <;>
    rcases classify hp2 hd2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨k₂, rfl, rfl, rfl | rfl⟩ | ⟨k₂, rfl, rfl, rfl | rfl⟩ <;>
    simp only [liftProd, liftSyms, liftSym, List.map_cons, List.map_nil, List.map_append,
      List.map_replicate, List.nil_append, List.cons_append, List.append_assoc] at hEq
  all_goals try exact ⟨rfl, rfl⟩
  all_goals try {
    exfalso; have hn0 := congrArg (fun l => Sym.nt (some (0 : Fin 3)) ∈ l) hEq
    simp [not_nt_mem_ofTerminals, Fin.ext_iff] at hn0; done }
  all_goals try {
    exfalso; have hn1 := congrArg (fun l => Sym.nt (some (1 : Fin 3)) ∈ l) hEq
    simp [not_nt_mem_ofTerminals, Fin.ext_iff] at hn1; done }
  all_goals try {
    exfalso; have hn2 := congrArg (fun l => Sym.nt (some (2 : Fin 3)) ∈ l) hEq
    simp [not_nt_mem_ofTerminals, Fin.ext_iff] at hn2; done }
  all_goals try {
    exfalso; have hh := congrArg List.head? hEq
    first | (cases k₁ <;> simp [ofTerminals, List.replicate_succ] at hh; done)
          | (cases k₂ <;> simp [ofTerminals, List.replicate_succ] at hh; done) }
  · rcases split_leftmost_unique (by simpa [ofTerminals, List.append_assoc] using hEq :
      ofTerminals (N := Option (Fin 3)) (List.replicate k₁ .a ++ [.a]) ++ [.nt (some 1)] ++ ofTerminals (.b :: y) =
      ofTerminals (List.replicate k₂ .a ++ [.a]) ++ [.nt (some 1)] ++ ofTerminals (.b :: List.replicate k₂ .b))
      with ⟨ha, _, _⟩
    have hlen := congrArg List.length ha; simp at hlen; subst hlen; exact ⟨rfl, rfl⟩
  · have hinj := ofTerminals_injective (by
      simpa [ofTerminals, List.append_assoc, rep_append_cons] using hEq :
      ofTerminals (N := Option (Fin 3)) (List.replicate k₁ .a ++ (.b :: y)) =
      ofTerminals (List.replicate k₂ .a ++ (.b :: List.replicate k₂ .b)))
    have hkk := repA_mid_eq (by simp) (by simp) hinj; subst hkk; exact ⟨rfl, rfl⟩
  · exfalso
    have hinj := ofTerminals_injective (by
      simpa [ofTerminals, List.append_assoc, rep_append_cons] using hEq :
      ofTerminals (N := Option (Fin 3)) (List.replicate k₁ .a ++ (.b :: y)) =
      ofTerminals (List.replicate k₂ .a ++ (List.replicate m .b ++ [.c] ++ List.replicate k₂ .c)))
    have hkk := repA_mid_eq (by simp) (by cases m <;> simp [List.replicate_succ]) hinj; subst hkk
    have hc' := List.append_cancel_left hinj
    cases m with
    | zero => simp at hc'
    | succ m' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hc'
        have hyc : y[m']? = some .c := by
          rw [hc', List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self]; rfl
        have hfk' := congrArg (·[m']?) hfk
        rw [firstK, firstK, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hfk'
        have hnc : (List.replicate k₁ Alpha3.b)[m']? ≠ some .c := fun hb => absurd (List.mem_of_getElem? hb) (by simp)
        exact hnc (hfk'.trans hyc)
  · rcases split_leftmost_unique (by simpa [ofTerminals, List.append_assoc] using hEq :
      ofTerminals (N := Option (Fin 3)) (List.replicate k₁ .a ++ [.a]) ++ [.nt (some 2)] ++ ofTerminals (.c :: y) =
      ofTerminals (List.replicate k₂ .a ++ [.a]) ++ [.nt (some 2)] ++ ofTerminals (.c :: List.replicate k₂ .c))
      with ⟨ha, _, _⟩
    have hlen := congrArg List.length ha; simp at hlen; subst hlen; exact ⟨rfl, rfl⟩
  · exfalso
    have hinj := ofTerminals_injective (by
      simpa [ofTerminals, List.append_assoc, rep_append_cons] using hEq :
      ofTerminals (N := Option (Fin 3)) (List.replicate k₁ .a ++ (List.replicate m .b ++ [.c] ++ y)) =
      ofTerminals (List.replicate k₂ .a ++ (.b :: List.replicate k₂ .b)))
    have hkk := repA_mid_eq (by cases m <;> simp [List.replicate_succ]) (by simp) hinj; subst hkk
    have hc' := List.append_cancel_left hinj
    have hmem : Alpha3.c ∈ Alpha3.b :: List.replicate k₁ .b := by rw [← hc']; simp
    simp at hmem
  · have hinj := ofTerminals_injective (by
      simpa [ofTerminals, List.append_assoc, rep_append_cons] using hEq :
      ofTerminals (N := Option (Fin 3)) (List.replicate k₁ .a ++ (List.replicate m .b ++ [.c] ++ y)) =
      ofTerminals (List.replicate k₂ .a ++ (List.replicate m .b ++ [.c] ++ List.replicate k₂ .c)))
    have hkk := repA_mid_eq (by cases m <;> simp [List.replicate_succ])
      (by cases m <;> simp [List.replicate_succ]) hinj; subst hkk; exact ⟨rfl, rfl⟩
/-- `L_sep m` is accepted by an `LR(m + 1)` grammar, hence belongs to `LR(1) = DCFL`. -/
theorem L_sep_isDCFL (m : ℕ) : IsDCFL (L_sep m) ∧ IsLR1Language (L_sep m) :=
  have hLR1 : IsLR1Language (L_sep m) := (knuth65_lrk_collapse (by omega : 1 ≤ m + 1)).mp
    ⟨Fin 3, inferInstance, gSep m, gSep_isLRk m, gSep_language m⟩
  ⟨knuth65_lr1_eq_dcfl.mp hLR1, hLR1⟩
private theorem l_sep_mem_counts {m : ℕ} {w : List Alpha3} (hw : w ∈ L_sep m) :
    (.c ∈ w → w.count .a = w.count .c ∧ w.count .b = m ∧ 1 ≤ w.count .a) ∧
    (.c ∉ w → w.count .a = w.count .b ∧ 1 ≤ w.count .a) := by
  rcases hw with ⟨n, hn, rfl | rfl⟩
  · constructor <;> intro hmem
    · simp at hmem
    · simp [List.count_append, List.count_replicate]; omega
  · constructor <;> intro hmem
    · simp [List.count_append, List.count_replicate]; omega
    · exfalso; apply hmem; simp [Nat.ne_of_gt hn]
private theorem derivN_symList_split {N T : Type} {G : LRGrammar N T} :
    ∀ (s : List (Sym N T)) {n : ℕ} {w : List T}, DerivN G n s (ofTerminals w) →
      ∃ (ns : List ℕ) (ws : List (List T)), ns.length = s.length ∧ ws.length = s.length ∧ w = ws.flatten ∧
        ∀ (i : ℕ) (hi : i < s.length), DerivN G (ns.getD i 0) [s[i]] (ofTerminals (ws.getD i []))
  | [], _, _, h => by
      obtain ⟨_, hw⟩ := derivN_ofTerminals_eq (w := []) (by simpa using h)
      exact ⟨[], [], rfl, rfl, ofTerminals_injective hw, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | _ :: xs, _, _, h => by
      rw [← List.singleton_append] at h
      rcases derivN_append_to_ofTerminals h with ⟨n₁, _, w₁, w₂, _, rfl, hx, hxs⟩
      rcases derivN_symList_split xs hxs with ⟨ns, ws, hn, hwl, rfl, hi⟩
      refine ⟨n₁ :: ns, w₁ :: ws, by simp [hn], by simp [hwl], rfl, fun i hi' => ?_⟩
      cases i with | zero => exact hx | succ j => exact hi j (by simpa using hi')
private theorem derivN_symList_subst {N T : Type} {G : LRGrammar N T} :
    ∀ (s : List (Sym N T)) {ns : List ℕ} {ws : List (List T)},
      ns.length = s.length → ws.length = s.length →
      (∀ (i : ℕ) (hi : i < s.length), DerivN G (ns.getD i 0) [s[i]] (ofTerminals (ws.getD i []))) →
      Deriv G s (ofTerminals ws.flatten)
  | [], _, ws, _, hws, _ => by cases ws with | nil => exact .refl | cons _ _ => simp at hws
  | x :: xs, ns, ws, hns, hws, hi => by
      cases ns with | nil => simp at hns | cons n₀ ns' =>
      cases ws with | nil => simp at hws | cons w₀ ws' =>
      have h0 := derivN_iff_deriv.mpr ⟨n₀, hi 0 (by simp)⟩
      have htail := derivN_symList_subst xs (by simpa using hns) (by simpa using hws)
        (fun j hj => hi (j + 1) (by simpa using hj))
      rw [List.flatten_cons, ofTerminals_append, ← List.singleton_append]
      exact (h0.append_right xs).trans (htail.append_left (ofTerminals w₀))
private theorem le_foldr_max {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], h => by cases h
  | y :: ys, h => by
      simp only [List.mem_cons, List.foldr_cons] at h ⊢
      rcases h with rfl | hy <;> [exact le_max_left _ _; exact (le_foldr_max hy).trans (le_max_right _ _)]
private theorem exists_noC_yield_bound {N : Type} (G : LRGrammar N Alpha3) :
    ∃ C : ℕ, ∀ (A : N) (v : List Alpha3), Deriv G [Sym.nt A] (ofTerminals v) → .c ∉ v →
      ∃ v₀ : List Alpha3, Deriv G [Sym.nt A] (ofTerminals v₀) ∧ .c ∉ v₀ ∧ v₀.length ≤ C := by
  classical
  let nonC (A : N) : Prop := ∃ v : List Alpha3, Deriv G [Sym.nt A] (ofTerminals v) ∧ .c ∉ v
  let boundOf (p : ProdRule N Alpha3) : ℕ := if h : nonC p.lhs then (Classical.choose h).length else 0
  refine ⟨(G.prods.map boundOf).foldr max 0, fun A v hd hnc => ?_⟩
  rcases derivN_single_nt_head (derivN_iff_deriv.mp hd).choose_spec with ⟨_, p, _, hp, rfl, _⟩
  have hncA : nonC p.lhs := ⟨v, hd, hnc⟩
  have hle : boundOf p ≤ (G.prods.map boundOf).foldr max 0 := le_foldr_max (List.mem_map_of_mem hp)
  exact ⟨Classical.choose hncA, (Classical.choose_spec hncA).1, (Classical.choose_spec hncA).2,
    by simpa [boundOf, hncA] using hle⟩
/-- Rosenkrantz–Stearns non-`LL` separation: `L_sep m ∉ IsLLkLanguage K` for all `m, K : ℕ`. -/
theorem not_llk_L_sep (m K : ℕ) : ¬ IsLLkLanguage K (L_sep m) := by
  rintro ⟨N, _, G, hLL, hEq⟩
  rcases exists_noC_yield_bound G with ⟨C, hC⟩
  let n := max (2 * K + 2) (C + m + K + 2); have hn1 : 1 ≤ n := by omega
  let u₁ : List Alpha3 := List.replicate n .a ++ List.replicate n .b
  let u₂ : List Alpha3 := List.replicate n .a ++ List.replicate m .b ++ List.replicate n .c
  have hu₁ : u₁ ∈ language G := by rw [hEq]; exact ⟨n, hn1, Or.inl rfl⟩
  have hu₂ : u₂ ∈ language G := by rw [hEq]; exact ⟨n, hn1, Or.inr rfl⟩
  have hne : u₁ ≠ u₂ := fun h => by
    have : .c ∈ u₁ := h ▸ by simp [u₂, Nat.ne_of_gt hn1]
    simp [u₁] at this
  rcases leftDeriv_exists_trace (rightmostDeriv_to_leftmostDeriv hu₁) with ⟨tr₁, htr1⟩
  rcases leftDeriv_exists_trace (rightmostDeriv_to_leftmostDeriv hu₂) with ⟨tr₂, htr2⟩
  rcases validLMTrace_diverge hLL .refl htr1 rfl htr2 rfl hne with
    ⟨pre, rem₁, rem₂, A, suf, p₁, p₂, hu1eq, hu2eq, hfk, hc, hp₁, hl₁, hp₂, hl₂, hrem1, hrem2⟩
  have hpre_noC : .c ∉ pre := fun hmem => by
    have : .c ∈ u₁ := hu1eq ▸ List.mem_append_left _ hmem; simp [u₁] at this
  have hpre_b : pre.count .b ≤ m := by
    have : pre.length ≤ n + m := by
      by_contra hgt; have hlen : n + m < pre.length := Nat.lt_of_not_ge hgt
      have hnth := congrArg (·[n + m]?) hu2eq; rw [List.getElem?_append_left hlen] at hnth
      have h2m : u₂[n + m]? = some .c := by
        have hlen_ab : (List.replicate n Alpha3.a ++ List.replicate m Alpha3.b).length = n + m := by simp
        rw [show u₂ = (List.replicate n .a ++ List.replicate m .b) ++ List.replicate n .c from rfl,
          List.getElem?_append_right (le_of_eq hlen_ab), hlen_ab, Nat.sub_self, List.getElem?_replicate]
        simp [show 0 < n by omega]
      exact hpre_noC (List.mem_of_getElem? (hnth.symm.trans h2m))
    have hpre_sub : pre = u₂.take pre.length := by
      simpa [List.take_left] using (congrArg (List.take pre.length) hu2eq).symm
    calc pre.count .b = (u₂.take pre.length).count .b := by rw [← hpre_sub]
      _ ≤ u₂.count .b := (List.take_sublist _ _).count_le Alpha3.b
      _ = m := by simp [u₂, List.count_append, List.count_replicate]
  have hpre_len_gt : n + min n m < pre.length + K := by
    by_contra hle; apply hfk; have hle' : pre.length + K ≤ n + min n m := Nat.not_lt.mp hle
    have heq_pre : u₁.take (n + min n m) = u₂.take (n + min n m) := by
      simp [u₁, u₂, List.take_append, List.append_assoc, List.take_replicate]
    have heqK : u₁.take (pre.length + K) = u₂.take (pre.length + K) := by
      simpa [List.take_take, Nat.min_eq_left hle'] using congrArg (List.take (pre.length + K)) heq_pre
    have hdrop : ∀ (rem u : List Alpha3), u = pre ++ rem → (u.take (pre.length + K)).drop pre.length = rem.take K := by
      intro rem u hu; rw [hu, List.take_append, show pre.length + K - pre.length = K by omega,
        List.take_of_length_le (Nat.le_add_right _ _), List.drop_append_of_le_length (le_refl _),
        List.drop_length, List.nil_append]
    exact (hdrop rem₁ u₁ hu1eq).symm.trans ((congrArg (List.drop pre.length) heqK).trans (hdrop rem₂ u₂ hu2eq))
  have hpre_a : n - K ≤ pre.count .a := by
    have hpre_sub : pre = u₁.take pre.length := by
      simpa [List.take_left] using (congrArg (List.take pre.length) hu1eq).symm
    rw [hpre_sub, show u₁ = List.replicate n .a ++ List.replicate n .b from rfl,
      List.take_append, List.length_replicate]
    by_cases hlen : n ≤ pre.length
    · rw [List.take_of_length_le (by simp; exact hlen), List.count_append]; simp; omega
    · have hk' : pre.length ≤ n := Nat.le_of_not_ge hlen
      rw [show pre.length - n = 0 by omega, List.take_zero, List.append_nil, List.take_replicate,
        Nat.min_eq_left hk']; simp; omega
  have toDeriv : ∀ {u v : List (Sym N Alpha3)}, LeftmostDeriv G u v → Deriv G u v := by
    intro u v h; induction h with | refl => exact .refl | tail _ hst ih =>
      rcases hst with ⟨p0, r, s0, hr, rfl, rfl⟩; exact ih.tail ⟨ofTerminals p0, r, s0, hr, rfl, rfl⟩
  let s : List (Sym N Alpha3) := [Sym.nt A] ++ suf
  have toYield : ∀ {rem : List Alpha3} {r0 : List (Sym N Alpha3)},
      LeftmostDeriv G (ofTerminals pre ++ r0) (ofTerminals (pre ++ rem)) → Deriv G r0 (ofTerminals rem) := by
    intro rem r0 h; rcases derivN_iff_deriv.mp (toDeriv h) with ⟨ntot, hntot⟩
    rcases derivN_append_to_ofTerminals hntot with ⟨_, nr, _, wr, _, hw, hp, hr⟩
    obtain rfl := ofTerminals_injective (derivN_ofTerminals_eq hp).2
    obtain rfl := List.append_cancel_left hw; exact derivN_iff_deriv.mpr ⟨nr, hr⟩
  have hs_d1 : Deriv G s (ofTerminals rem₁) :=
    .head ⟨[], p₁, suf, hp₁, by simp [s, hl₁], rfl⟩
      (toYield (by rw [← hu1eq]; simpa only [List.nil_append, List.append_assoc] using hrem1))
  have hs_d2 : Deriv G s (ofTerminals rem₂) :=
    toYield (by
      rw [← hu2eq]; exact Relation.ReflTransGen.head ⟨pre, p₂, suf, hp₂, by simp [s, hl₂], rfl⟩
        (by simpa only [List.append_assoc] using hrem2))
  rcases derivN_symList_split s (derivN_iff_deriv.mp hs_d1).choose_spec with ⟨nvs, vs, hnvs, hvs, hvflat, hvi⟩
  rcases derivN_symList_split s (derivN_iff_deriv.mp hs_d2).choose_spec with ⟨nws, ws, hnws, hws, hwflat, hwi⟩
  have hc_pre : ∀ {i : ℕ} (hi : i < s.length) (xnew : List Alpha3) (nx : ℕ),
      DerivN G nx [s[i]] (ofTerminals xnew) → pre ++ (vs.take i ++ [xnew] ++ vs.drop (i + 1)).flatten ∈ L_sep m := by
    intro i hi xnew nx hnx
    let ns' := nvs.take i ++ [nx] ++ nvs.drop (i + 1); let vs' := vs.take i ++ [xnew] ++ vs.drop (i + 1)
    have hlen_ns : ns'.length = s.length := by simp [ns', hnvs, Nat.min_eq_left (Nat.le_of_lt hi)]; omega
    have hlen_vs : vs'.length = s.length := by simp [vs', hvs, Nat.min_eq_left (Nat.le_of_lt hi)]; omega
    have hsub := derivN_symList_subst s hlen_ns hlen_vs fun j hj => by
      rcases Nat.lt_trichotomy j i with hlt | hEq | hgt
      · have hti : j < (nvs.take i).length := by simp [hnvs]; omega
        have htv : j < (vs.take i).length := by simp [hvs]; omega
        have h1 : ns'[j]? = nvs[j]? := by
          simp only [ns', List.append_assoc, List.getElem?_append_left hti, List.getElem?_take_of_lt hlt]
        have h2 : vs'[j]? = vs[j]? := by
          simp only [vs', List.append_assoc, List.getElem?_append_left htv, List.getElem?_take_of_lt hlt]
        simpa only [List.getD_eq_getElem?_getD, h1, h2] using hvi j hj
      · subst hEq
        have hti : (nvs.take j).length = j := by simp [hnvs, Nat.le_of_lt hi]
        have htv : (vs.take j).length = j := by simp [hvs, Nat.le_of_lt hi]
        have h1 : ns'[j]? = some nx := by
          simp only [ns', List.append_assoc, List.getElem?_append_right (le_of_eq hti), hti, Nat.sub_self,
            List.cons_append, List.getElem?_cons_zero]
        have h2 : vs'[j]? = some xnew := by
          simp only [vs', List.append_assoc, List.getElem?_append_right (le_of_eq htv), htv, Nat.sub_self,
            List.cons_append, List.getElem?_cons_zero]
        simpa only [List.getD_eq_getElem?_getD, h1, h2, Option.getD_some] using hnx
      · have hti : (nvs.take i ++ [nx]).length = i + 1 := by simp [hnvs, Nat.le_of_lt hi]
        have htv : (vs.take i ++ [xnew]).length = i + 1 := by simp [hvs, Nat.le_of_lt hi]
        have h1 : ns'[j]? = nvs[j]? := by
          rw [show ns' = (nvs.take i ++ [nx]) ++ nvs.drop (i + 1) from rfl,
            List.getElem?_append_right (by omega : (nvs.take i ++ [nx]).length ≤ j), hti,
            List.getElem?_drop, Nat.add_sub_cancel' hgt]
        have h2 : vs'[j]? = vs[j]? := by
          rw [show vs' = (vs.take i ++ [xnew]) ++ vs.drop (i + 1) from rfl,
            List.getElem?_append_right (by omega : (vs.take i ++ [xnew]).length ≤ j), htv,
            List.getElem?_drop, Nat.add_sub_cancel' hgt]
        simpa only [List.getD_eq_getElem?_getD, h1, h2] using hvi j hj
    have hd_all : Deriv G [Sym.nt G.start] (ofTerminals (pre ++ vs'.flatten)) := by
      rw [ofTerminals_append]; exact (toDeriv hc).trans (by simpa [s, List.append_assoc] using hsub.append_left _)
    rw [← hEq]; exact leftmostDeriv_to_rightmostDeriv (derivN_to_leftmostDeriv (derivN_iff_deriv.mp hd_all).choose_spec)
  have hrem2_c : rem₂.count .c = n := by
    have := congrArg (List.count Alpha3.c) hu2eq
    have hpc : pre.count .c = 0 := List.count_eq_zero.mpr hpre_noC
    simp [u₂, List.count_append, List.count_replicate] at this; omega
  have hexC : ∃ (i : ℕ) (hi : i < s.length), .c ∈ ws.getD i [] := by
    by_contra hnone; push Not at hnone
    have : ws.flatten.count .c = 0 := List.count_eq_zero.mpr fun hm => by
      rcases List.mem_flatten.mp hm with ⟨w, hw, hc'⟩
      rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
      have hget : ws.getD i [] = ws[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hnone i (by omega) (hget ▸ hc')
    rw [← hwflat, hrem2_c] at this; omega
  rcases hexC with ⟨i, hi, hci⟩
  have hvi_eq : vs.getD i [] = vs[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < vs.length)]
  have hc_vs : ∀ (j : ℕ) (hj : j < vs.length), .c ∉ vs[j] := fun j hj hcj => by
    have : .c ∈ u₁ := hu1eq ▸ List.mem_append_right _ (hvflat ▸ List.mem_flatten.mpr ⟨vs[j], List.getElem_mem hj, hcj⟩)
    simp [u₁] at this
  have hnoC_flat : ∀ (l : List (List Alpha3)), (∀ x ∈ l, .c ∉ x) → l.flatten.count .c = 0 := fun l hl =>
    List.count_eq_zero.mpr fun hm => by rcases List.mem_flatten.mp hm with ⟨w, hw, hc'⟩; exact hl w hw hc'
  let u' := pre ++ (vs.take i ++ [ws.getD i []] ++ vs.drop (i + 1)).flatten
  have hu' : u' ∈ L_sep m := hc_pre hi _ _ (hwi i hi)
  obtain ⟨hac', hbm', _⟩ := (l_sep_mem_counts hu').1 (List.mem_append_right _ (List.mem_flatten.mpr
    ⟨ws.getD i [], by simp, hci⟩))
  have hcnt_sub : ∀ (ch : Alpha3) (x : List Alpha3),
      (pre ++ (vs.take i ++ [x] ++ vs.drop (i + 1)).flatten).count ch =
        pre.count ch + (vs.take i).flatten.count ch + x.count ch + (vs.drop (i + 1)).flatten.count ch := fun ch x => by
    simp [List.count_append, List.flatten_append]; omega
  have hcw_ge : n - K ≤ (ws.getD i []).count .c := by
    have hc_u' : u'.count .c = pre.count .c + (vs.take i).flatten.count .c +
        (ws.getD i []).count .c + (vs.drop (i + 1)).flatten.count .c := hcnt_sub .c (ws.getD i [])
    have hc1 : pre.count .c = 0 := List.count_eq_zero.mpr hpre_noC
    have hc2 := hnoC_flat (vs.take i) fun w hw => by
      rcases List.mem_iff_getElem.mp hw with ⟨j, hj, hwj⟩; rw [← hwj]
      simpa using hc_vs j (by simp [List.length_take] at hj; omega)
    have hc3 := hnoC_flat (vs.drop (i + 1)) fun w hw => by
      rcases List.mem_iff_getElem.mp hw with ⟨j, hj, hwj⟩; rw [← hwj]
      simpa [List.getElem_drop] using hc_vs (i + 1 + j) (by simp [List.length_drop] at hj; omega)
    have ha_u' : pre.count .a ≤ u'.count .a := by simp [u', List.count_append]
    omega
  have hi_nt : ∃ B : N, s[i] = Sym.nt B := by
    cases hsi : s[i] with
    | nt B => exact ⟨B, rfl⟩
    | tm ch =>
        exfalso; have h0 := hwi i hi; rw [hsi] at h0
        have hw0 : ws.getD i [] = [ch] :=
          ofTerminals_injective (derivN_ofTerminals_eq (w := [ch]) (by simpa [ofTerminals] using h0)).2
        rw [hw0] at hcw_ge; have : ([ch] : List Alpha3).count .c ≤ 1 := by cases ch <;> simp
        omega
  rcases hi_nt with ⟨B, hB⟩
  have hdv_B : Deriv G [Sym.nt B] (ofTerminals (vs.getD i [])) := by
    rw [← hB]; exact derivN_iff_deriv.mpr ⟨nvs.getD i 0, hvi i hi⟩
  rcases hC B (vs.getD i []) hdv_B (hvi_eq ▸ hc_vs i (by omega))
    with ⟨v₀, hv0_d, hv0_noC, hv0_len⟩
  let u'' := pre ++ (vs.take i ++ [v₀] ++ vs.drop (i + 1)).flatten
  have hu'' : u'' ∈ L_sep m := by
    obtain ⟨nv₀, hnv₀⟩ := derivN_iff_deriv.mp hv0_d; exact hc_pre hi v₀ nv₀ (by rw [hB]; exact hnv₀)
  have hu''_noC : .c ∉ u'' := by
    simp only [u'', List.mem_append, not_or]; refine ⟨hpre_noC, fun hm => ?_⟩
    rcases List.mem_flatten.mp hm with ⟨w, hw, hcw⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hm1 | rfl) | hm2
    · rcases List.mem_iff_getElem.mp hm1 with ⟨j, hj, hwj⟩; rw [← hwj] at hcw
      exact hc_vs j (by simp [List.length_take] at hj; omega) (by simpa using hcw)
    · exact hv0_noC hcw
    · rcases List.mem_iff_getElem.mp hm2 with ⟨j, hj, hwj⟩; rw [← hwj] at hcw
      exact hc_vs (i + 1 + j) (by simp [List.length_drop] at hj; omega) (by simpa [List.getElem_drop] using hcw)
  have hab'' := ((l_sep_mem_counts hu'').2 hu''_noC).1
  have hvs_eq : vs = vs.take i ++ [vs.getD i []] ++ vs.drop (i + 1) := by
    rw [hvi_eq, List.append_assoc, List.singleton_append, List.getElem_cons_drop (by omega : i < vs.length),
      List.take_append_drop]
  have hcnt_u1 : ∀ ch, u₁.count ch = pre.count ch + (vs.take i).flatten.count ch + (vs.getD i []).count ch +
      (vs.drop (i + 1)).flatten.count ch := fun ch => by
    rw [hu1eq, hvflat]; conv_lhs => rw [hvs_eq]
    simp [List.count_append, List.flatten_append]; omega
  have hu1_a : u₁.count .a = n := by simp [u₁, List.count_append, List.count_replicate]
  have hu1_b : u₁.count .b = n := by simp [u₁, List.count_append, List.count_replicate]
  have hb_u' : u'.count .b = m := hbm'
  have hbu' : u'.count .b = pre.count .b + (vs.take i).flatten.count .b + (ws.getD i []).count .b +
      (vs.drop (i + 1)).flatten.count .b := hcnt_sub .b (ws.getD i [])
  have ha1 := hcnt_u1 .a; have hb1 := hcnt_u1 .b
  have ha2 : u''.count .a = pre.count .a + (vs.take i).flatten.count .a + v₀.count .a +
      (vs.drop (i + 1)).flatten.count .a := hcnt_sub .a v₀
  have hb2 : u''.count .b = pre.count .b + (vs.take i).flatten.count .b + v₀.count .b +
      (vs.drop (i + 1)).flatten.count .b := hcnt_sub .b v₀
  have hv0_le : v₀.count .b ≤ v₀.length := List.count_le_length
  omega
/-- Strict separation `(⋃ k, LL(k)) ⊊ DCFL = LR(1)` via `L_sep m`. -/
theorem union_llk_strict_subset_dcfl (m : ℕ) :
    IsDCFL (L_sep m) ∧ IsLR1Language (L_sep m) ∧ ∀ K : ℕ, ¬ IsLLkLanguage K (L_sep m) :=
  ⟨(L_sep_isDCFL m).1, (L_sep_isDCFL m).2, fun K => not_llk_L_sep m K⟩
/-- **Flagship Theorem (`rosenkrantz_stearns_70_ll_hierarchy`):**
Complete Rosenkrantz–Stearns (1970) `LL(k)` and `StrongLL(k)` hierarchy package: `LL(0) ⊊ LL(1)`
languages, Kurki-Suonio's strict grammar hierarchy across all `k : ℕ`, and `(⋃ k, LL(k)) ⊊ DCFL`. -/
theorem rosenkrantz_stearns_70_ll_hierarchy :
    (∃ L : Set (List Bool), IsLLkLanguage 1 L ∧ ¬ IsLLkLanguage 0 L) ∧
    (∀ k : ℕ, IsStrongLL (kurkiSuonio k) (k + 1) ∧ IsLLk (kurkiSuonio k) (k + 1) ∧
      ¬ IsLLk (kurkiSuonio k) k ∧ ¬ IsStrongLL (kurkiSuonio k) k) ∧
    (∀ m : ℕ, IsDCFL (L_sep m) ∧ IsLR1Language (L_sep m) ∧ ∀ K : ℕ, ¬ IsLLkLanguage K (L_sep m)) :=
  ⟨let ⟨L, _, h1, h0⟩ := ll0_strict_subset_ll1; ⟨L, h1, h0⟩,
   kurkiSuonio_hierarchy, union_llk_strict_subset_dcfl⟩
end LLkHierarchy
end PNP.BinaryDCFL


