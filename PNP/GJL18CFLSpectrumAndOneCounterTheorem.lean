/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import PNP.GJL18SlidingWindowModelCore

/-!
# Context-Free Sliding-Window Space Spectrum and Deterministic One-Counter Languages

This module formalizes Sections 4 and 5 of:

- Moses Ganardi, Artur Jeż, and Markus Lohrey, *"Sliding Windows over Context-Free Languages"*,
  in *43rd International Symposium on Mathematical Foundations of Computer Science (MFCS 2018)*,
  *LIPIcs* Vol. 117, Art. 15, pp. 15:1–15:15 (2018), `doi:10.4230/LIPIcs.MFCS.2018.15`.

## Main Definitions and Results

1. **One-Counter Automata and CFG Equivalence (`Section 1`):** Nondeterministic one-counter
   automata (`OCA`), real-time deterministic `k`-turn one-counter automata (`DetOCA`), closure
   under finite union and regular languages, and a direct two-level CFG conversion proving
   every one-counter language is context-free (`oca_lang_isCFL`).
2. **Deterministic LBAs, Local Transition Oracle, and Core Error Recognizers (`Section 2`):**
   Boundary-sensing deterministic linear bounded automata (`DetLBA`), determinism halting-time
   upper bound (`haltsIn_time_bound`), exact 5-cell local transition characterization
   (`localExpected_of_lbaStep` and `lbaStep_of_localExpected`), computation-trace language
   (`lbaComplLang`), 10-state regular-shape recognizer (`shapeDFA`, `goodShape_compl_isOCALang`),
   maximal-block length-mismatch and non-palindrome suffix one-counter recognizers
   (`lenMismatchOCA_lang`, `nonPalSuffixOCA_lang`, `bool_ne_reverse_iff`), and base constant- and
   linear-time deterministic LBAs (`constTimeLBA_haltsIn`, `linearTimeLBA_haltsIn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GJL18CFLSpectrumAndOneCounterTheorem

open PNP.CS63DyckAndCFGCore
open PNP.GJL18SlidingWindowModelCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: One-Counter Automata, Finite-Turn `DetOCA`, and `OCA → IsCFL` -/

section OneCounterAutomata

/-- Counter update operations of a one-counter automaton. -/
inductive CounterOp : Type
  -- Increment the counter by `1`.
  | inc
  -- Leave the counter unchanged.
  | stay
  -- Decrement a strictly positive counter by `1`.
  | dec
  deriving DecidableEq, Repr

/-- A single transition rule of a nondeterministic one-counter automaton (`OCA`). -/
structure OCARule (Q α : Type) where
  -- Source control state.
  src : Q
  -- Zero-test guard: `false` requires counter `= 0`, `true` requires counter `≥ 1`.
  onPos : Bool
  -- Optional input symbol consumed (`none` for an `ε`-transition).
  sym : Option α
  -- Counter update applied by the rule.
  op : CounterOp
  -- Destination control state.
  dst : Q
  deriving DecidableEq

/-- A nondeterministic one-counter automaton (`OCA`) accepting by final state and empty counter. -/
structure OCA (Q α : Type) where
  -- Initial control state (starting with counter `0`).
  start : Q
  -- Boolean acceptance predicate on control states.
  accept : Q → Bool
  -- Finite list of transition rules.
  rules : List (OCARule Q α)

/-- Single-step relation of a one-counter automaton `A`. -/
def OCAStep {Q α : Type} (A : OCA Q α) (q₁ : Q) (c₁ : ℕ) (w : List α)
    (q₂ : Q) (c₂ : ℕ) : Prop :=
  ∃ r ∈ A.rules,
    r.src = q₁ ∧ r.dst = q₂ ∧
    ((r.onPos = false ∧ c₁ = 0) ∨ (r.onPos = true ∧ 1 ≤ c₁)) ∧
    ((r.op = .inc ∧ c₂ = c₁ + 1) ∨ (r.op = .stay ∧ c₂ = c₁) ∨ (r.op = .dec ∧ c₁ = c₂ + 1)) ∧
    ((r.sym = none ∧ w = []) ∨ (∃ a, r.sym = some a ∧ w = [a]))

/-- Multi-step reachability of `A` in `k` steps with counter never dropping below floor `m`. -/
inductive OCAReachFloor {Q α : Type} (A : OCA Q α) (m : ℕ) :
    ℕ → Q → ℕ → List α → Q → ℕ → Prop where
  -- Zero-step reflexivity (requires `m ≤ c`).
  | refl {q : Q} {c : ℕ} (hm : m ≤ c) : OCAReachFloor A m 0 q c [] q c
  -- Prepending one valid transition while keeping both endpoints `≥ m`.
  | step {k : ℕ} {q₁ q₂ q₃ : Q} {c₁ c₂ c₃ : ℕ} {w₁ w₂ : List α}
      (hm : m ≤ c₁) (hs : OCAStep A q₁ c₁ w₁ q₂ c₂)
      (hrest : OCAReachFloor A m k q₂ c₂ w₂ q₃ c₃) :
      OCAReachFloor A m (k + 1) q₁ c₁ (w₁ ++ w₂) q₃ c₃

/-- Unrestricted reachability (`m = 0`) of a one-counter automaton `A`. -/
def OCAReach {Q α : Type} (A : OCA Q α) (q₁ : Q) (c₁ : ℕ) (w : List α)
    (q₂ : Q) (c₂ : ℕ) : Prop :=
  ∃ k, OCAReachFloor A 0 k q₁ c₁ w q₂ c₂

/-- Language accepted by `A` (starting at `(A.start, 0)` and ending at `(q, 0)` with
`A.accept q = true`). -/
def OCA.lang {Q α : Type} (A : OCA Q α) : Set (List α) :=
  { w | ∃ q, A.accept q = true ∧ OCAReach A A.start 0 w q 0 }

/-- Predicate stating `L` is a one-counter language (accepted by some finite-state `OCA`). -/
def IsOCALang {α : Type} (L : Set (List α)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : OCA Q α), A.lang = L

/-- Floor-bounded runs concatenate cleanly. -/
theorem OCAReachFloor.trans {Q α : Type} {A : OCA Q α} {m k₁ k₂ : ℕ}
    {q₁ q₂ q₃ : Q} {c₁ c₂ c₃ : ℕ} {w₁ w₂ : List α}
    (h₁ : OCAReachFloor A m k₁ q₁ c₁ w₁ q₂ c₂)
    (h₂ : OCAReachFloor A m k₂ q₂ c₂ w₂ q₃ c₃) :
    OCAReachFloor A m (k₁ + k₂) q₁ c₁ (w₁ ++ w₂) q₃ c₃ := by
  induction h₁ with
  | refl _ =>
      simpa using h₂
  | @step k p₁ p₂ p₃ d₁ d₂ d₃ u₁ u₂ hm hs _ ih =>
      rw [Nat.succ_add, List.append_assoc]
      exact .step hm hs (ih h₂)

/-- Unrestricted reachability is reflexive. -/
theorem OCAReach.refl {Q α : Type} {A : OCA Q α} (q : Q) (c : ℕ) :
    OCAReach A q c [] q c :=
  ⟨0, .refl (Nat.zero_le c)⟩

/-- Unrestricted reachability is transitive. -/
theorem OCAReach.trans {Q α : Type} {A : OCA Q α} {q₁ q₂ q₃ : Q} {c₁ c₂ c₃ : ℕ}
    {w₁ w₂ : List α} (h₁ : OCAReach A q₁ c₁ w₁ q₂ c₂) (h₂ : OCAReach A q₂ c₂ w₂ q₃ c₃) :
    OCAReach A q₁ c₁ (w₁ ++ w₂) q₃ c₃ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, h₁.trans h₂⟩

/-- Single step lifts to `OCAReach`. -/
theorem OCAReach.single {Q α : Type} {A : OCA Q α} {q₁ q₂ : Q} {c₁ c₂ : ℕ} {w : List α}
    (hs : OCAStep A q₁ c₁ w q₂ c₂) : OCAReach A q₁ c₁ w q₂ c₂ := by
  refine ⟨1, ?_⟩
  simpa using OCAReachFloor.step (Nat.zero_le c₁) hs (.refl (Nat.zero_le c₂))

/-- Lowering the counter floor preserves `OCAReachFloor`. -/
theorem OCAReachFloor.mono_floor {Q α : Type} {A : OCA Q α} {m₁ m₂ k : ℕ}
    {q₁ q₂ : Q} {c₁ c₂ : ℕ} {w : List α} (hm : m₁ ≤ m₂)
    (h : OCAReachFloor A m₂ k q₁ c₁ w q₂ c₂) : OCAReachFloor A m₁ k q₁ c₁ w q₂ c₂ := by
  induction h with
  | refl hmc => exact .refl (le_trans hm hmc)
  | step hmc hs _ ih => exact .step (le_trans hm hmc) hs ih

/-- Positive-counter runs are shift-invariant: any run staying `≥ m` with `m ≥ 1` shifts by `+ d`
to a run staying `≥ m + d` (and conversely any run staying `≥ m + d` with `m ≥ 1` shifts down by
`- d`). -/
theorem OCAReachFloor.shift_pos {Q α : Type} {A : OCA Q α} {m k : ℕ} (hm : 1 ≤ m)
    {q₁ q₂ : Q} {c₁ c₂ : ℕ} {w : List α} (h : OCAReachFloor A m k q₁ c₁ w q₂ c₂) (d : ℕ) :
    OCAReachFloor A (m + d) k q₁ (c₁ + d) w q₂ (c₂ + d) := by
  induction h with
  | refl hmc => exact .refl (by omega)
  | step hmc hs _ ih =>
      obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
      refine .step (by omega) ⟨r, hr, hsrc, hdst, ?_, ?_, hsym⟩ ih
      · rcases hguard with ⟨_, hc0⟩ | ⟨hpos, _⟩
        · omega
        · exact Or.inr ⟨hpos, by omega⟩
      · rcases hop with ⟨hi, heq⟩ | ⟨hs', heq⟩ | ⟨hd, heq⟩
        · exact Or.inl ⟨hi, by omega⟩
        · exact Or.inr (Or.inl ⟨hs', by omega⟩)
        · exact Or.inr (Or.inr ⟨hd, by omega⟩)

/-- Shifting down a positive-floor run (`m ≥ 1`, floor `m + d → m`) preserves all guards and
transitions. -/
theorem OCAReachFloor.unshift_pos {Q α : Type} {A : OCA Q α} {m d k : ℕ} (hm : 1 ≤ m)
    {q₁ q₂ : Q} {c₁ c₂ : ℕ} {w : List α} (h : OCAReachFloor A (m + d) k q₁ c₁ w q₂ c₂) :
    OCAReachFloor A m k q₁ (c₁ - d) w q₂ (c₂ - d) := by
  induction h with
  | refl hmc => exact .refl (by omega)
  | @step k p₁ p₂ p₃ x₁ x₂ x₃ u₁ u₂ hmc hs hrest ih =>
      have hmc2 : m + d ≤ x₂ := by
        cases hrest with
        | refl h2 => exact h2
        | step h2 _ _ => exact h2
      obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
      refine .step (by omega) ⟨r, hr, hsrc, hdst, ?_, ?_, hsym⟩ ih
      · rcases hguard with ⟨_, hc0⟩ | ⟨hpos, _⟩
        · omega
        · exact Or.inr ⟨hpos, by omega⟩
      · rcases hop with ⟨hi, heq⟩ | ⟨hs', heq⟩ | ⟨hd, heq⟩
        · exact Or.inl ⟨hi, by omega⟩
        · exact Or.inr (Or.inl ⟨hs', by omega⟩)
        · exact Or.inr (Or.inr ⟨hd, by omega⟩)

/-- Every floor-`m` run starting at `c + 1` and ending at `c` (`m ≤ c`) has a FIRST step that
drops from `c + 1` down to `c`, decomposing into a prefix staying `≥ c + 1`, a single `dec` step,
and a suffix staying `≥ m`. -/
theorem OCAReachFloor.first_return {Q α : Type} {A : OCA Q α} {m c : ℕ} (hm : m ≤ c) :
    ∀ {k : ℕ} {q₁ q₃ : Q} {c₁ : ℕ} {w : List α},
      c + 1 ≤ c₁ →
      OCAReachFloor A m k q₁ c₁ w q₃ c →
      ∃ k₁ k₂ q' q'' w₁ w₂ w₃,
        k = k₁ + 1 + k₂ ∧ w = w₁ ++ w₂ ++ w₃ ∧
        OCAReachFloor A (c + 1) k₁ q₁ c₁ w₁ q' (c + 1) ∧
        OCAStep A q' (c + 1) w₂ q'' c ∧
        OCAReachFloor A m k₂ q'' c w₃ q₃ c
  | 0, _, _, _, _, hge, .refl _ => by omega
  | k + 1, q₁, q₃, c₁, _, hge, @OCAReachFloor.step _ _ _ _ _ _ q₂ _ _ c₂ _ w₁ w₂ _ hs hrest => by
      have hc2_ge : c ≤ c₂ := by
        obtain ⟨_, _, _, _, _, hop, _⟩ := hs
        rcases hop with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hdec⟩ <;> omega
      by_cases hhit : c + 1 ≤ c₂
      · obtain ⟨k₁, k₂, q', q'', u₁, u₂, u₃, hk, hw, hpre, hdec, hsuf⟩ :=
          OCAReachFloor.first_return hm hhit hrest
        refine ⟨k₁ + 1, k₂, q', q'', w₁ ++ u₁, u₂, u₃, by omega, by simp [hw, List.append_assoc],
          .step hge hs hpre, hdec, hsuf⟩
      · have hc2_eq : c₂ = c := by omega
        have hc1_eq : c₁ = c + 1 := by
          obtain ⟨_, _, _, _, _, hop, _⟩ := hs
          rcases hop with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, hdec⟩ <;> omega
        subst hc1_eq
        subst hc2_eq
        exact ⟨0, k, q₁, q₂, [], w₁, w₂, by omega, by simp, .refl (le_refl _), hs, hrest⟩

/-- Converts an optional input symbol into a `CS63CFG` symbol list (`none ↦ []`, `some a ↦ [a]`). -/
def optToCS63 {α V : Type} : Option α → List (CS63DyckAndCFGCore.Symbol α V)
  | none => []
  | some a => [Sum.inl a]

/-- Helper: `Gen G (optToCS63 s) w` holds iff `s = none ∧ w = []` or `s = some a ∧ w = [a]`. -/
theorem gen_optToCS63_iff {α V : Type} {G : CS63CFG α V} {s : Option α} {w : List α} :
    Gen G (optToCS63 s) w ↔ (s = none ∧ w = []) ∨ (∃ a, s = some a ∧ w = [a]) := by
  cases s with
  | none =>
      simp only [optToCS63, true_and, reduceCtorEq, false_and, exists_false, or_false]
      constructor
      · intro h; cases h; rfl
      · rintro rfl; exact Gen.nil
  | some a =>
      simp only [optToCS63, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
      constructor
      · intro h
        cases h with
        | cons_term hnil => cases hnil; rfl
      · rintro rfl
        exact Gen.cons_term Gen.nil

/-- Explicit two-level `CS63CFG` recognizing the exact language of a finite-state `OCA`.
Nonterminals are `Option (Bool × Q × Q)`:
- `none`: start symbol `S`
- `some (false, p, q)`: runs from `(p, 0)` to `(q, 0)` staying `≥ 0`
- `some (true, p, q)`: runs from `(p, c)` to `(q, c)` staying `≥ c` for every `c ≥ 1`. -/
noncomputable def ocaToCFG {Q α : Type} [Fintype Q] (A : OCA Q α) :
    CS63CFG α (Option (Bool × Q × Q)) where
  start := none
  rules :=
    let qs : List Q := Finset.univ.toList
    -- Start rules: `S → Z(start, q)` for accepting `q`.
    (qs.filter A.accept).map (fun q => (none, [Sum.inr (some (false, A.start, q))])) ++
    -- Reflexivity: `Z(p, p) → ε` and `P(p, p) → ε`.
    qs.flatMap (fun p =>
      [(some (false, p, p), []), (some (true, p, p), [])]) ++
    -- Transitivity: `Z(p, r) → Z(p, q) Z(q, r)` and `P(p, r) → P(p, q) P(q, r)`.
    qs.flatMap (fun p => qs.flatMap (fun q => qs.flatMap (fun r =>
      [(some (false, p, r), [Sum.inr (some (false, p, q)), Sum.inr (some (false, q, r))]),
       (some (true, p, r), [Sum.inr (some (true, p, q)), Sum.inr (some (true, q, r))])]))) ++
    -- Stay transitions: `Z/P(r.src, r.dst) → optToCS63 r.sym`.
    A.rules.flatMap (fun r =>
      if r.op = .stay then [(some (r.onPos, r.src, r.dst), optToCS63 r.sym)] else []) ++
    -- Matched `inc`/`dec` transitions around a positive subrun `P(r₁.dst, r₂.src)`.
    A.rules.flatMap (fun r₁ => A.rules.flatMap (fun r₂ =>
      if r₁.op = .inc ∧ r₂.op = .dec ∧ r₂.onPos = true then
        [(some (r₁.onPos, r₁.src, r₂.dst),
          optToCS63 r₁.sym ++ [Sum.inr (some (true, r₁.dst, r₂.src))] ++ optToCS63 r₂.sym)]
      else []))

/-- Semantics predicate for nonterminals of `ocaToCFG A`. -/
def ocaNontermSem {Q α : Type} (A : OCA Q α) : Option (Bool × Q × Q) → List α → Prop
  | none, w => w ∈ A.lang
  | some (false, p, q), w => OCAReach A p 0 w q 0
  | some (true, p, q), w => ∀ c, 1 ≤ c → OCAReach A p c w q c

/-- Semantics predicate for grammar symbols of `ocaToCFG A`. -/
def ocaSymSem {Q α : Type} (A : OCA Q α) :
    CS63DyckAndCFGCore.Symbol α (Option (Bool × Q × Q)) → List α → Prop
  | Sum.inl a, w => w = [a]
  | Sum.inr V', w => ocaNontermSem A V' w

/-- Soundness of `ocaToCFG`: every word generated by `Z(p, q)` gives a `0`-to-`0` run, and every
word generated by `P(p, q)` gives a `c`-to-`c` run for every `c ≥ 1`. -/
theorem ocaToCFG_sound {Q α : Type} [Fintype Q] (A : OCA Q α) :
    ∀ {V' : Option (Bool × Q × Q)} {w : List α},
      Generates (ocaToCFG A) V' w → ocaNontermSem A V' w := by
  have hSem : ∀ {γ : List (CS63DyckAndCFGCore.Symbol α (Option (Bool × Q × Q)))} {u : List α},
      Gen (ocaToCFG A) γ u →
      ∃ xs : List (List α), u = xs.flatten ∧ List.Forall₂ (ocaSymSem A) γ xs := by
    intro γ u hg
    induction hg with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons_term _ ih =>
        obtain ⟨xs, rfl, hxs⟩ := ih
        exact ⟨[_] :: xs, rfl, .cons rfl hxs⟩
    | @cons_nonterm v rhs γ' w₁ w₂ hr _ _ ih₁ ih₂ =>
        obtain ⟨xs₁, rfl, hxs₁⟩ := ih₁
        obtain ⟨xs₂, rfl, hxs₂⟩ := ih₂
        have hv : ocaNontermSem A v xs₁.flatten := by
          simp only [ocaToCFG, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
          rcases hr with (((⟨q, ⟨_, hacc⟩, rfl, rfl⟩ | ⟨p, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
              ⟨p, _, q, _, r, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨r, hrA, hrStay⟩) |
              ⟨r₁, hr₁, r₂, hr₂, hrMatch⟩
          · -- Start rule `S → Z(start, q)`.
            cases hxs₁ with
            | cons h1 hnil =>
                cases hnil
                exact ⟨q, hacc, by simpa [ocaSymSem, ocaNontermSem] using h1⟩
          · -- `Z(p, p) → ε`.
            cases hxs₁; exact OCAReach.refl p 0
          · -- `P(p, p) → ε`.
            cases hxs₁; exact fun c _ => OCAReach.refl p c
          · -- `Z(p, r) → Z(p, q) Z(q, r)`.
            cases hxs₁ with
            | cons h1 h2 =>
                cases h2 with
                | cons h2 hnil =>
                    cases hnil
                    simpa [ocaSymSem, ocaNontermSem] using h1.trans h2
          · -- `P(p, r) → P(p, q) P(q, r)`.
            cases hxs₁ with
            | cons h1 h2 =>
                cases h2 with
                | cons h2 hnil =>
                    cases hnil
                    intro c hc
                    simpa [ocaSymSem, ocaNontermSem] using (h1 c hc).trans (h2 c hc)
          · -- `stay` rule.
            split_ifs at hrStay with hop
            · simp only [List.mem_singleton, Prod.mk.injEq] at hrStay
              rcases hrStay with ⟨rfl, rfl⟩
              have hsym : (r.sym = none ∧ xs₁.flatten = []) ∨
                  (∃ a, r.sym = some a ∧ xs₁.flatten = [a]) := by
                cases hs : r.sym with
                | none =>
                    rw [hs] at hxs₁
                    cases hxs₁
                    exact Or.inl ⟨rfl, rfl⟩
                | some a =>
                    rw [hs] at hxs₁
                    cases hxs₁ with
                    | cons h1 hnil =>
                        cases hnil
                        exact Or.inr ⟨a, rfl, by simpa [ocaSymSem] using h1⟩
              cases hpos : r.onPos with
              | false =>
                  exact OCAReach.single ⟨r, hrA, rfl, rfl, Or.inl ⟨hpos, rfl⟩,
                    Or.inr (Or.inl ⟨hop, rfl⟩), hsym⟩
              | true =>
                  intro c hc
                  exact OCAReach.single ⟨r, hrA, rfl, rfl, Or.inr ⟨hpos, hc⟩,
                    Or.inr (Or.inl ⟨hop, rfl⟩), hsym⟩
            · simp at hrStay
          · -- Matched `inc`/`dec` rule.
            split_ifs at hrMatch with hcond
            · rcases hcond with ⟨hop₁, hop₂, hpos₂⟩
              simp only [List.mem_singleton, Prod.mk.injEq] at hrMatch
              rcases hrMatch with ⟨rfl, rfl⟩
              have hdecomp : ∃ w_a w_mid w_b, xs₁.flatten = w_a ++ w_mid ++ w_b ∧
                  ((r₁.sym = none ∧ w_a = []) ∨ (∃ a, r₁.sym = some a ∧ w_a = [a])) ∧
                  (∀ c, 1 ≤ c → OCAReach A r₁.dst c w_mid r₂.src c) ∧
                  ((r₂.sym = none ∧ w_b = []) ∨ (∃ a, r₂.sym = some a ∧ w_b = [a])) := by
                cases hs₁ : r₁.sym <;> cases hs₂ : r₂.sym <;>
                  simp only [hs₁, hs₂, optToCS63, List.nil_append, List.append_nil,
                    List.cons_append] at hxs₁
                · cases hxs₁ with
                  | cons hmid hnil =>
                      cases hnil
                      exact ⟨[], _, [], by simp, Or.inl ⟨rfl, rfl⟩, hmid, Or.inl ⟨rfl, rfl⟩⟩
                · cases hxs₁ with
                  | cons hmid hrest =>
                      cases hrest with
                      | cons hb hnil =>
                          cases hnil
                          exact ⟨[], _, _, by simp, Or.inl ⟨rfl, rfl⟩, hmid,
                            Or.inr ⟨_, rfl, hb⟩⟩
                · cases hxs₁ with
                  | cons ha hrest =>
                      cases hrest with
                      | cons hmid hnil =>
                          cases hnil
                          exact ⟨_, _, [], by simp, Or.inr ⟨_, rfl, ha⟩, hmid,
                            Or.inl ⟨rfl, rfl⟩⟩
                · cases hxs₁ with
                  | cons ha hrest =>
                      cases hrest with
                      | cons hmid hrest2 =>
                          cases hrest2 with
                          | cons hb hnil =>
                              cases hnil
                              exact ⟨_, _, _, by simp,
                                Or.inr ⟨_, rfl, ha⟩, hmid, Or.inr ⟨_, rfl, hb⟩⟩
              obtain ⟨w_a, w_mid, w_b, hflat, hsym₁, hmid, hsym₂⟩ := hdecomp
              rw [hflat]
              cases hpos₁ : r₁.onPos with
              | false =>
                  have hstep1 : OCAReach A r₁.src 0 w_a r₁.dst 1 :=
                    OCAReach.single ⟨r₁, hr₁, rfl, rfl, Or.inl ⟨hpos₁, rfl⟩,
                      Or.inl ⟨hop₁, rfl⟩, hsym₁⟩
                  have hstep2 : OCAReach A r₂.src 1 w_b r₂.dst 0 :=
                    OCAReach.single ⟨r₂, hr₂, rfl, rfl, Or.inr ⟨hpos₂, le_refl 1⟩,
                      Or.inr (Or.inr ⟨hop₂, rfl⟩), hsym₂⟩
                  exact (hstep1.trans (hmid 1 (le_refl 1))).trans hstep2
              | true =>
                  intro c hc
                  have hstep1 : OCAReach A r₁.src c w_a r₁.dst (c + 1) :=
                    OCAReach.single ⟨r₁, hr₁, rfl, rfl, Or.inr ⟨hpos₁, hc⟩,
                      Or.inl ⟨hop₁, rfl⟩, hsym₁⟩
                  have hstep2 : OCAReach A r₂.src (c + 1) w_b r₂.dst c :=
                    OCAReach.single ⟨r₂, hr₂, rfl, rfl, Or.inr ⟨hpos₂, by omega⟩,
                      Or.inr (Or.inr ⟨hop₂, rfl⟩), hsym₂⟩
                  exact (hstep1.trans (hmid (c + 1) (by omega))).trans hstep2
            · simp at hrMatch
        exact ⟨xs₁.flatten :: xs₂, rfl, .cons hv hxs₂⟩
  intro V' w hg
  obtain ⟨xs, rfl, hxs⟩ := hSem hg
  cases hxs with
  | cons h1 hnil =>
      cases hnil
      simpa [ocaSymSem] using h1

/-- Completeness of `ocaToCFG`: every floor-`c` run from `(p, c)` to `(q, c)` is generated by
`Z(p, q)` (when `c = 0`) or `P(p, q)` (when `c ≥ 1`). -/
theorem ocaToCFG_complete_floor {Q α : Type} [Fintype Q] (A : OCA Q α) :
    ∀ k : ℕ, ∀ {p q : Q} {c : ℕ} {w : List α},
      OCAReachFloor A c k p c w q c →
        Generates (ocaToCFG A) (some (decide (1 ≤ c), p, q)) w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro p q c w hrun
      cases hrun with
      | refl _ =>
          have hmem : (some (decide (1 ≤ c), p, p), ([] : List _)) ∈ (ocaToCFG A).rules := by
            simp only [ocaToCFG, List.mem_append, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false]
            left; left; left; right
            refine ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), ?_⟩
            cases decide (1 ≤ c) <;> simp
          exact Generates.rule hmem Gen.nil
      | @step k' p p₁ q c c₁ c w₁ w₂ _ hs hrest =>
          obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
          subst hsrc; subst hdst
          have honPos : r.onPos = decide (1 ≤ c) := by
            rcases hguard with ⟨h0, hc0⟩ | ⟨h1, hc1⟩
            · subst hc0; simp [h0]
            · simp [h1, hc1]
          have htrans : ∀ (m : Q) (u₁ u₂ : List α),
              Generates (ocaToCFG A) (some (decide (1 ≤ c), r.src, m)) u₁ →
              Generates (ocaToCFG A) (some (decide (1 ≤ c), m, q)) u₂ →
              Generates (ocaToCFG A) (some (decide (1 ≤ c), r.src, q)) (u₁ ++ u₂) := by
            intro m u₁ u₂ h₁ h₂
            have hmem : (some (decide (1 ≤ c), r.src, q),
                [Sum.inr (some (decide (1 ≤ c), r.src, m)),
                 Sum.inr (some (decide (1 ≤ c), m, q))]) ∈ (ocaToCFG A).rules := by
              simp only [ocaToCFG, List.mem_append, List.mem_flatMap, List.mem_cons,
                List.not_mem_nil, or_false]
              left; left; right
              refine ⟨r.src, Finset.mem_toList.mpr (Finset.mem_univ _),
                m, Finset.mem_toList.mpr (Finset.mem_univ _),
                q, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
              cases decide (1 ≤ c) <;> simp
            have hgen := CS63DyckAndCFGCore.gen_append_iff.mpr ⟨u₁, u₂, rfl, h₁, h₂⟩
            exact Generates.rule hmem hgen
          rcases hop with ⟨hopInc, hc1eq⟩ | ⟨hopStay, hc1eq⟩ | ⟨_, hdec⟩
          · -- `inc`: `c₁ = c + 1`, apply `first_return` to locate the matching `dec`.
            subst hc1eq
            obtain ⟨k₁, k₂, q', q'', u₁, u₂, u₃, hk', hu, hpre, hdecStep, hsuf⟩ :=
              OCAReachFloor.first_return (le_refl c) (le_refl (c + 1)) hrest
            obtain ⟨r₂, hr₂, hsrc₂, hdst₂, hguard₂, hop₂, hsym₂⟩ := hdecStep
            subst hsrc₂; subst hdst₂
            have hpos₂ : r₂.onPos = true := by
              rcases hguard₂ with ⟨_, h0⟩ | ⟨h1, _⟩
              · omega
              · exact h1
            have hdecOp : r₂.op = .dec := by
              rcases hop₂ with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hd, _⟩
              · omega
              · omega
              · exact hd
            have hmid : Generates (ocaToCFG A) (some (true, r.dst, r₂.src)) u₁ := by
              have h := ih k₁ (by omega) hpre
              simpa [show decide (1 ≤ c + 1) = true by simp] using h
            have htail : Generates (ocaToCFG A) (some (decide (1 ≤ c), r₂.dst, q)) u₃ :=
              ih k₂ (by omega) hsuf
            have hmemMatch : (some (decide (1 ≤ c), r.src, r₂.dst),
                optToCS63 r.sym ++ [Sum.inr (some (true, r.dst, r₂.src))] ++ optToCS63 r₂.sym) ∈
                (ocaToCFG A).rules := by
              simp only [ocaToCFG, List.mem_append, List.mem_flatMap]
              right
              refine ⟨r, hr, r₂, hr₂, ?_⟩
              rw [ite_eq_left_iff.mpr (fun hc => absurd ⟨hopInc, hdecOp, hpos₂⟩ hc)]
              simp [honPos]
            have hpair : Generates (ocaToCFG A) (some (decide (1 ≤ c), r.src, r₂.dst))
                (w₁ ++ u₁ ++ u₂) := by
              refine Generates.rule hmemMatch ?_
              have hg1 : Gen (ocaToCFG A) (optToCS63 r.sym) w₁ := gen_optToCS63_iff.mpr hsym
              have hg2 : Gen (ocaToCFG A) (optToCS63 r₂.sym) u₂ := gen_optToCS63_iff.mpr hsym₂
              have h12 := CS63DyckAndCFGCore.gen_append_iff.mpr ⟨w₁, u₁, rfl, hg1, hmid⟩
              exact CS63DyckAndCFGCore.gen_append_iff.mpr ⟨w₁ ++ u₁, u₂, rfl, h12, hg2⟩
            rw [hu, show w₁ ++ (u₁ ++ u₂ ++ u₃) = (w₁ ++ u₁ ++ u₂) ++ u₃ by simp [List.append_assoc]]
            exact htrans r₂.dst (w₁ ++ u₁ ++ u₂) u₃ hpair htail
          · -- `stay`: `c₁ = c`.
            rw [hc1eq] at hrest
            have hmemStay : (some (decide (1 ≤ c), r.src, r.dst), optToCS63 r.sym) ∈
                (ocaToCFG A).rules := by
              simp only [ocaToCFG, List.mem_append, List.mem_flatMap]
              left; right
              refine ⟨r, hr, ?_⟩
              rw [ite_eq_left_iff.mpr (fun hc => absurd hopStay hc)]
              simp [honPos]
            have hstep1 : Generates (ocaToCFG A) (some (decide (1 ≤ c), r.src, r.dst)) w₁ :=
              Generates.rule hmemStay (gen_optToCS63_iff.mpr hsym)
            have htail : Generates (ocaToCFG A) (some (decide (1 ≤ c), r.dst, q)) w₂ :=
              ih k' (by omega) hrest
            exact htrans r.dst w₁ w₂ hstep1 htail
          · -- `dec` would drop below floor `c`, contradicting `hrest`.
            have hc1_ge : c ≤ c₁ := by
              cases hrest with
              | refl h2 => exact h2
              | step h2 _ _ => exact h2
            omega

/-- **Every one-counter language is context-free (`IsOCALang L → IsCFL L`).** -/
theorem oca_lang_isCFL {α : Type} {L : Set (List α)} (h : IsOCALang L) : IsCFL L := by
  obtain ⟨Q, hFinQ, _, A, rfl⟩ := h
  refine ⟨Option (Bool × Q × Q), inferInstance, inferInstance, ocaToCFG A, ?_⟩
  ext w
  rw [CS63DyckAndCFGCore.mem_lang_iff_generates]
  constructor
  · intro hg
    exact ocaToCFG_sound A hg
  · rintro ⟨q, hacc, k, hrun⟩
    have hZ : Generates (ocaToCFG A) (some (false, A.start, q)) w := by
      simpa using ocaToCFG_complete_floor A k hrun
    have hmem : (none, [Sum.inr (some (false, A.start, q))]) ∈ (ocaToCFG A).rules := by
      simp only [ocaToCFG, List.mem_append, List.mem_map, List.mem_filter]
      left; left; left; left
      exact ⟨q, ⟨Finset.mem_toList.mpr (Finset.mem_univ q), hacc⟩, rfl⟩
    exact Generates.rule hmem hZ

/-- Regular languages (`Language.IsRegular`) are one-counter languages (counter stays `0`). -/
theorem isRegular_isOCALang {α : Type} [Fintype α] {L : Set (List α)}
    (h : Language.IsRegular L) : IsOCALang L := by
  classical
  obtain ⟨Q, hFinQ, M, hM⟩ := h
  let A : OCA Q α := {
    start := M.start
    accept := fun q => @decide (q ∈ M.accept) (Classical.propDecidable _)
    rules := (Finset.univ : Finset Q).toList.flatMap fun q =>
      (Finset.univ : Finset α).toList.map fun a =>
        { src := q, onPos := false, sym := some a, op := .stay, dst := M.step q a }
  }
  have hreach : ∀ (q₁ q₂ : Q) (w : List α),
      OCAReach A q₁ 0 w q₂ 0 ↔ M.evalFrom q₁ w = q₂ := by
    intro q₁ q₂ w
    constructor
    · rintro ⟨k, hrun⟩
      have hgen : ∀ {k q₁ q₂ c₁ c₂ w}, OCAReachFloor A 0 k q₁ c₁ w q₂ c₂ →
          c₁ = 0 → c₂ = 0 ∧ M.evalFrom q₁ w = q₂ := by
        intro k q₁ q₂ c₁ c₂ w hrun hc₁
        induction hrun with
        | refl _ => exact ⟨hc₁, rfl⟩
        | @step k p₁ p₂ p₃ d₁ d₂ d₃ u₁ u₂ _ hs _ ih =>
            obtain ⟨r, hr, hsrc, hdst, _, hop, hsym⟩ := hs
            simp only [A, List.mem_flatMap, List.mem_map] at hr
            obtain ⟨q', _, a, _, rfl⟩ := hr
            subst hsrc; subst hdst
            have hc2 : d₂ = 0 := by
              rcases hop with ⟨h0, _⟩ | ⟨_, hEq⟩ | ⟨h0, _⟩
              · cases h0
              · omega
              · cases h0
            have hw1 : u₁ = [a] := by
              rcases hsym with ⟨h0, _⟩ | ⟨b, hb, hEq⟩
              · cases h0
              · cases hb; exact hEq
            obtain ⟨hc3, hev⟩ := ih hc2
            exact ⟨hc3, by rw [hw1]; simpa [DFA.evalFrom] using hev⟩
      exact (hgen hrun rfl).2
    · intro hev
      induction w generalizing q₁ with
      | nil =>
          simp only [DFA.evalFrom_nil] at hev
          subst hev
          exact OCAReach.refl q₁ 0
      | cons a w ih =>
          have hstep : OCAStep A q₁ 0 [a] (M.step q₁ a) 0 := by
            refine ⟨{ src := q₁, onPos := false, sym := some a, op := .stay, dst := M.step q₁ a },
              ?_, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
              Or.inr ⟨a, rfl, rfl⟩⟩
            simp only [A, List.mem_flatMap, List.mem_map]
            exact ⟨q₁, Finset.mem_toList.mpr (Finset.mem_univ q₁),
              a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
          exact (OCAReach.single hstep).trans (ih (M.step q₁ a) (by simpa [DFA.evalFrom] using hev))
  refine ⟨Q, hFinQ, inferInstance, A, ?_⟩
  ext w
  change (∃ q, (@decide (q ∈ M.accept) (Classical.propDecidable _)) = true ∧
    OCAReach A M.start 0 w q 0) ↔ w ∈ L
  rw [← hM]
  constructor
  · rintro ⟨q, hacc, hr⟩
    rw [decide_eq_true_iff] at hacc
    have hev := (hreach M.start q w).mp hr
    change M.evalFrom M.start w ∈ M.accept
    rwa [hev]
  · intro hw
    refine ⟨M.evalFrom M.start w, decide_eq_true hw, (hreach M.start _ w).mpr rfl⟩

/-- Finite union of two one-counter languages is a one-counter language. -/
theorem isOCALang_union {α : Type} {L₁ L₂ : Set (List α)}
    (h₁ : IsOCALang L₁) (h₂ : IsOCALang L₂) : IsOCALang (L₁ ∪ L₂) := by
  obtain ⟨Q₁, hFin₁, hDec₁, A₁, rfl⟩ := h₁
  obtain ⟨Q₂, hFin₂, hDec₂, A₂, rfl⟩ := h₂
  let Q := Option (Sum Q₁ Q₂)
  let lift₁ : OCARule Q₁ α → OCARule Q α := fun r =>
    { src := some (Sum.inl r.src), onPos := r.onPos, sym := r.sym, op := r.op,
      dst := some (Sum.inl r.dst) }
  let lift₂ : OCARule Q₂ α → OCARule Q α := fun r =>
    { src := some (Sum.inr r.src), onPos := r.onPos, sym := r.sym, op := r.op,
      dst := some (Sum.inr r.dst) }
  let A : OCA Q α := {
    start := none
    accept := fun q => match q with
      | none => false
      | some (Sum.inl q₁) => A₁.accept q₁
      | some (Sum.inr q₂) => A₂.accept q₂
    rules :=
      { src := none, onPos := false, sym := none, op := .stay, dst := some (Sum.inl A₁.start) } ::
      { src := none, onPos := false, sym := none, op := .stay, dst := some (Sum.inr A₂.start) } ::
      (A₁.rules.map lift₁ ++ A₂.rules.map lift₂)
  }
  have hlift1 : ∀ {q₁ q₂ c₁ c₂ w},
      OCAReach A₁ q₁ c₁ w q₂ c₂ → OCAReach A (some (Sum.inl q₁)) c₁ w (some (Sum.inl q₂)) c₂ := by
    rintro q₁ q₂ c₁ c₂ w ⟨k, hrun⟩
    refine ⟨k, ?_⟩
    induction hrun with
    | refl hm => exact .refl hm
    | step hm hs _ ih =>
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        refine .step hm ⟨lift₁ r, ?_, by simp [lift₁, hsrc], by simp [lift₁, hdst],
          hguard, hop, hsym⟩ ih
        simp only [A, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))
  have hlift2 : ∀ {q₁ q₂ c₁ c₂ w},
      OCAReach A₂ q₁ c₁ w q₂ c₂ → OCAReach A (some (Sum.inr q₁)) c₁ w (some (Sum.inr q₂)) c₂ := by
    rintro q₁ q₂ c₁ c₂ w ⟨k, hrun⟩
    refine ⟨k, ?_⟩
    induction hrun with
    | refl hm => exact .refl hm
    | step hm hs _ ih =>
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        refine .step hm ⟨lift₂ r, ?_, by simp [lift₂, hsrc], by simp [lift₂, hdst],
          hguard, hop, hsym⟩ ih
        simp only [A, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
  have hproj1 : ∀ {k q₁ q₂ c₁ c₂ w},
      OCAReachFloor A 0 k (some (Sum.inl q₁)) c₁ w q₂ c₂ →
      ∃ q₂', q₂ = some (Sum.inl q₂') ∧ OCAReach A₁ q₁ c₁ w q₂' c₂ := by
    intro k q₁ q₂ c₁ c₂ w hrun
    generalize hst : (some (Sum.inl q₁) : Q) = s at hrun
    induction hrun generalizing q₁ with
    | refl _ =>
        subst hst
        exact ⟨q₁, rfl, OCAReach.refl q₁ _⟩
    | step _ hs _ ih =>
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        simp only [A, List.mem_cons, List.mem_append, List.mem_map] at hr
        rcases hr with rfl | rfl | ⟨r', hr', rfl⟩ | ⟨r', _, rfl⟩
        · rw [← hst] at hsrc; cases hsrc
        · rw [← hst] at hsrc; cases hsrc
        · rw [← hst] at hsrc; simp only [lift₁, Option.some.injEq, Sum.inl.injEq] at hsrc
          obtain ⟨q₂', hq₂', hrest⟩ := ih (q₁ := r'.dst) hdst
          exact ⟨q₂', hq₂', (OCAReach.single ⟨r', hr', hsrc, rfl, hguard, hop, hsym⟩).trans hrest⟩
        · rw [← hst] at hsrc; simp [lift₂] at hsrc
  have hproj2 : ∀ {k q₁ q₂ c₁ c₂ w},
      OCAReachFloor A 0 k (some (Sum.inr q₁)) c₁ w q₂ c₂ →
      ∃ q₂', q₂ = some (Sum.inr q₂') ∧ OCAReach A₂ q₁ c₁ w q₂' c₂ := by
    intro k q₁ q₂ c₁ c₂ w hrun
    generalize hst : (some (Sum.inr q₁) : Q) = s at hrun
    induction hrun generalizing q₁ with
    | refl _ =>
        subst hst
        exact ⟨q₁, rfl, OCAReach.refl q₁ _⟩
    | step _ hs _ ih =>
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        simp only [A, List.mem_cons, List.mem_append, List.mem_map] at hr
        rcases hr with rfl | rfl | ⟨r', _, rfl⟩ | ⟨r', hr', rfl⟩
        · rw [← hst] at hsrc; cases hsrc
        · rw [← hst] at hsrc; cases hsrc
        · rw [← hst] at hsrc; simp [lift₁] at hsrc
        · rw [← hst] at hsrc; simp only [lift₂, Option.some.injEq, Sum.inr.injEq] at hsrc
          obtain ⟨q₂', hq₂', hrest⟩ := ih (q₁ := r'.dst) hdst
          exact ⟨q₂', hq₂', (OCAReach.single ⟨r', hr', hsrc, rfl, hguard, hop, hsym⟩).trans hrest⟩
  refine ⟨Q, inferInstance, inferInstance, A, ?_⟩
  ext w
  constructor
  · rintro ⟨q, hacc, k, hrun⟩
    cases hrun with
    | refl _ => simp [A] at hacc
    | @step k' _ q₂ _ _ c₂ _ w₁ w₂ _ hs hrest =>
        obtain ⟨r, hr, hsrc, hdst, _, hop, hsym⟩ := hs
        simp only [A, List.mem_cons, List.mem_append, List.mem_map] at hr
        rcases hr with rfl | rfl | ⟨r', _, rfl⟩ | ⟨r', _, rfl⟩
        · have hw1 : w₁ = [] := by
            rcases hsym with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact h
            · cases h
          have hc2 : c₂ = 0 := by
            rcases hop with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · cases h
            · omega
            · cases h
          rw [hw1, List.nil_append]
          rw [← hdst, hc2] at hrest
          obtain ⟨q₁, rfl, hr₁⟩ := hproj1 hrest
          exact Or.inl ⟨q₁, hacc, hr₁⟩
        · have hw1 : w₁ = [] := by
            rcases hsym with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact h
            · cases h
          have hc2 : c₂ = 0 := by
            rcases hop with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · cases h
            · omega
            · cases h
          rw [hw1, List.nil_append]
          rw [← hdst, hc2] at hrest
          obtain ⟨q₂, rfl, hr₂⟩ := hproj2 hrest
          exact Or.inr ⟨q₂, hacc, hr₂⟩
        · simp [lift₁] at hsrc
        · simp [lift₂] at hsrc
  · rintro (⟨q₁, hacc, hr₁⟩ | ⟨q₂, hacc, hr₂⟩)
    · refine ⟨some (Sum.inl q₁), hacc, ?_⟩
      let r0 : OCARule Q α :=
        { src := none, onPos := false, sym := none, op := .stay, dst := some (Sum.inl A₁.start) }
      have h0 : OCAReach A none 0 [] (some (Sum.inl A₁.start)) 0 :=
        OCAReach.single ⟨r0, by simp [A, r0], rfl, rfl, Or.inl ⟨rfl, rfl⟩,
          Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
      simpa using h0.trans (hlift1 hr₁)
    · refine ⟨some (Sum.inr q₂), hacc, ?_⟩
      let r0 : OCARule Q α :=
        { src := none, onPos := false, sym := none, op := .stay, dst := some (Sum.inr A₂.start) }
      have h0 : OCAReach A none 0 [] (some (Sum.inr A₂.start)) 0 :=
        OCAReach.single ⟨r0, by simp [A, r0], rfl, rfl, Or.inl ⟨rfl, rfl⟩,
          Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
      simpa using h0.trans (hlift2 hr₂)

/-- Real-time deterministic one-counter automaton accepting by final state. -/
structure DetOCA (Q α : Type) where
  -- Initial control state (starting with counter `0`).
  start : Q
  -- Boolean acceptance predicate on control states.
  accept : Q → Bool
  -- Deterministic transition `(q, counter > 0, a) ↦ (q', op)`.
  step : Q → Bool → α → Q × CounterOp
  -- Never decrements when the counter is `0`.
  zero_no_dec : ∀ q a, (step q false a).2 ≠ .dec

/-- Applies a `CounterOp` to a natural counter value. -/
def applyCounterOp (c : ℕ) : CounterOp → ℕ
  | .inc => c + 1
  | .stay => c
  | .dec => c - 1

/-- Evaluates a `DetOCA` from configuration `(q, c)` on input word `w`, returning the final
configuration `(q', c')` and the trace of counter operations executed. -/
def DetOCA.runFrom {Q α : Type} (D : DetOCA Q α) :
    Q → ℕ → List α → Q × ℕ × List CounterOp
  | q, c, [] => (q, c, [])
  | q, c, a :: w =>
      let (q', op) := D.step q (decide (1 ≤ c)) a
      let c' := applyCounterOp c op
      let (qf, cf, ops) := D.runFrom q' c' w
      (qf, cf, op :: ops)

/-- Language accepted by a `DetOCA` (by final state). -/
def DetOCA.lang {Q α : Type} (D : DetOCA Q α) : Set (List α) :=
  { w | D.accept (D.runFrom D.start 0 w).1 = true }

/-- Number of alternations (`inc ↔ dec`, ignoring `stay`) in a sequence of counter operations,
tracked given the last non-`stay` direction (`none`, `some true` for `inc`, `some false` for
`dec`). -/
def countTurnsAux : Option Bool → List CounterOp → ℕ
  | _, [] => 0
  | prev, .stay :: rest => countTurnsAux prev rest
  | none, .inc :: rest => countTurnsAux (some true) rest
  | none, .dec :: rest => countTurnsAux (some false) rest
  | some true, .inc :: rest => countTurnsAux (some true) rest
  | some true, .dec :: rest => 1 + countTurnsAux (some false) rest
  | some false, .dec :: rest => countTurnsAux (some false) rest
  | some false, .inc :: rest => 1 + countTurnsAux (some true) rest

/-- Total number of counter turns (alternations between `inc` and `dec`) in an operation trace. -/
def countTurns (ops : List CounterOp) : ℕ :=
  countTurnsAux none ops

/-- Predicate asserting a `DetOCA` is `k`-turn: every accepted word executes at most `k` turns. -/
def DetOCA.IsKTurn {Q α : Type} (D : DetOCA Q α) (k : ℕ) : Prop :=
  ∀ w ∈ D.lang, countTurns (D.runFrom D.start 0 w).2.2 ≤ k

/-- `countTurnsAux` is monotone when replacing `none` by any starting direction (or changing
starting direction costs at most `1`). -/
theorem countTurnsAux_none_le (b : Bool) (ops : List CounterOp) :
    countTurnsAux none ops ≤ countTurnsAux (some b) ops := by
  induction ops with
  | nil => simp [countTurnsAux]
  | cons op rest ih =>
      cases op with
      | stay => exact ih
      | inc =>
          cases b <;> simp [countTurnsAux]
      | dec =>
          cases b <;> simp [countTurnsAux]

/-- Converts any finite-state `DetOCA` into an equivalent nondeterministic `OCA` (with empty
counter acceptance, by adding a draining accepting state `none`). -/
noncomputable def DetOCA.toOCA {Q α : Type} [Fintype Q] [Fintype α] (D : DetOCA Q α) :
    OCA (Option Q) α where
  start := some D.start
  accept := fun q => q.isNone
  rules :=
    let qs : List Q := Finset.univ.toList
    let as : List α := Finset.univ.toList
    -- Simulate deterministic step on `onPos = false` and `onPos = true`.
    (qs.flatMap fun q => as.flatMap fun a =>
      let (q0, op0) := D.step q false a
      let (q1, op1) := D.step q true a
      [{ src := some q, onPos := false, sym := some a, op := op0, dst := some q0 },
       { src := some q, onPos := true, sym := some a, op := op1, dst := some q1 }]) ++
    -- Nondeterministically enter drain state `none` from any accepting state (at `c = 0` or `c > 0`).
    ((qs.filter D.accept).flatMap fun q =>
      [{ src := some q, onPos := false, sym := none, op := .stay, dst := none },
       { src := some q, onPos := true, sym := none, op := .stay, dst := none }]) ++
    -- Drain counter down to `0` inside `none`.
    [{ src := none, onPos := true, sym := none, op := .dec, dst := none }]

/-- `DetOCA.toOCA` recognizes the exact same language as `D`. -/
theorem DetOCA.toOCA_lang {Q α : Type} [Fintype Q] [Fintype α] (D : DetOCA Q α) :
    D.toOCA.lang = D.lang := by
  have hdrain : ∀ c : ℕ, OCAReach D.toOCA none c [] none 0 := by
    intro c
    induction c with
    | zero => exact OCAReach.refl none 0
    | succ c ih =>
        have hstep : OCAStep D.toOCA none (c + 1) [] none c := by
          refine ⟨{ src := none, onPos := true, sym := none, op := .dec, dst := none },
            ?_, rfl, rfl, Or.inr ⟨rfl, by omega⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
          simp [DetOCA.toOCA]
        simpa using (OCAReach.single hstep).trans ih
  have hsim : ∀ (q : Q) (c : ℕ) (w : List α),
      OCAReach D.toOCA (some q) c w (some (D.runFrom q c w).1) (D.runFrom q c w).2.1 := by
    intro q c w
    induction w generalizing q c with
    | nil => exact OCAReach.refl (some q) c
    | cons a w ih =>
        simp only [DetOCA.runFrom]
        have hstep : OCAStep D.toOCA (some q) c [a]
            (some (D.step q (decide (1 ≤ c)) a).1)
            (applyCounterOp c (D.step q (decide (1 ≤ c)) a).2) := by
          let r0 : OCARule (Option Q) α :=
            OCARule.mk (some q) (decide (1 ≤ c)) (some a)
              (D.step q (decide (1 ≤ c)) a).2 (some (D.step q (decide (1 ≤ c)) a).1)
          refine ⟨r0, ?_, rfl, rfl, ?_, ?_, Or.inr ⟨a, rfl, rfl⟩⟩
          · simp only [DetOCA.toOCA, r0, List.mem_append, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false]
            left; left
            refine ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q),
              a, Finset.mem_toList.mpr (Finset.mem_univ a), ?_⟩
            cases hc : decide (1 ≤ c) <;> simp
          · cases hc : decide (1 ≤ c)
            · left; exact ⟨by simp [r0, hc], by simp at hc; omega⟩
            · right; exact ⟨by simp [r0, hc], by simp at hc; omega⟩
          · cases hop : (D.step q (decide (1 ≤ c)) a).2 with
            | inc => exact Or.inl ⟨by simp [r0, hop], rfl⟩
            | stay => exact Or.inr (Or.inl ⟨by simp [r0, hop], rfl⟩)
            | dec =>
                have hpos : 1 ≤ c := by
                  by_contra h0
                  have hdec : decide (1 ≤ c) = false := by simp; omega
                  rw [hdec] at hop
                  exact D.zero_no_dec q a hop
                exact Or.inr (Or.inr ⟨by simp [r0, hop], by simp [applyCounterOp]; omega⟩)
        exact (OCAReach.single hstep).trans (ih _ _)
  have hsound_none : ∀ {k c₁ c₂ w q₁ q₂},
      OCAReachFloor D.toOCA 0 k q₁ c₁ w q₂ c₂ → q₁ = none → w = [] ∧ q₂ = none := by
    intro k c₁ c₂ w q₁ q₂ hrun hst
    induction hrun with
    | refl _ => exact ⟨rfl, hst⟩
    | @step k' p₁ p₂ p₃ d₁ d₂ d₃ u₁ u₂ _ hs _ ih =>
        obtain ⟨r, hr, hsrc, hdst, _, _, hsym⟩ := hs
        simp only [DetOCA.toOCA, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_filter] at hr
        rcases hr with (⟨q, _, a, _, rfl | rfl⟩ | ⟨q, _, rfl | rfl⟩) | rfl
        · rw [hst] at hsrc; cases hsrc
        · rw [hst] at hsrc; cases hsrc
        · rw [hst] at hsrc; cases hsrc
        · rw [hst] at hsrc; cases hsrc
        · have hw1 : u₁ = [] := by
            rcases hsym with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact h
            · cases h
          obtain ⟨hw2, hq2⟩ := ih hdst.symm
          exact ⟨by simp [hw1, hw2], hq2⟩
  have hsound_some : ∀ {k q c w c₂ q₁ q₂},
      OCAReachFloor D.toOCA 0 k q₁ c w q₂ c₂ → q₁ = some q → q₂ = none →
      D.accept (D.runFrom q c w).1 = true := by
    intro k q c w c₂ q₁ q₂ hrun hst hend
    induction hrun generalizing q with
    | refl _ => rw [hst] at hend; cases hend
    | @step k' p₁ p₂ p₃ d₁ d₂ d₃ u₁ u₂ _ hs hrest ih =>
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        simp only [DetOCA.toOCA, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_filter] at hr
        rcases hr with (⟨q', _, a, _, rfl | rfl⟩ | ⟨q', ⟨_, hacc⟩, rfl | rfl⟩) | rfl
        · rw [hst] at hsrc; cases hsrc
          have hc0 : d₁ = 0 := by
            rcases hguard with ⟨_, h0⟩ | ⟨h1, _⟩
            · exact h0
            · cases h1
          have hw1 : u₁ = [a] := by
            rcases hsym with ⟨h, _⟩ | ⟨b, hb, h⟩
            · cases h
            · cases hb; exact h
          have hc2 : d₂ = applyCounterOp 0 (D.step q false a).2 := by
            rcases hop with ⟨ho, heq⟩ | ⟨ho, heq⟩ | ⟨ho, heq⟩
            · dsimp only at ho; rw [ho, heq, hc0]; rfl
            · dsimp only at ho; rw [ho, heq, hc0]; rfl
            · dsimp only at ho; exact absurd ho (D.zero_no_dec q a)
          rw [hw1, hc0]
          simp only [List.singleton_append, DetOCA.runFrom, show decide (1 ≤ 0) = false by rfl]
          rw [← hc2]
          exact ih hdst.symm hend
        · rw [hst] at hsrc; cases hsrc
          have hc1 : 1 ≤ d₁ := by
            rcases hguard with ⟨h0, _⟩ | ⟨_, h1⟩
            · cases h0
            · exact h1
          have hw1 : u₁ = [a] := by
            rcases hsym with ⟨h, _⟩ | ⟨b, hb, h⟩
            · cases h
            · cases hb; exact h
          have hc2 : d₂ = applyCounterOp d₁ (D.step q true a).2 := by
            rcases hop with ⟨ho, heq⟩ | ⟨ho, heq⟩ | ⟨ho, heq⟩
            · dsimp only at ho; rw [ho, heq]; rfl
            · dsimp only at ho; rw [ho, heq]; rfl
            · dsimp only at ho; rw [ho]; simp only [applyCounterOp]; omega
          rw [hw1]
          simp only [List.singleton_append, DetOCA.runFrom,
            show decide (1 ≤ d₁) = true by simp [hc1]]
          rw [← hc2]
          exact ih hdst.symm hend
        · rw [hst] at hsrc; cases hsrc
          have hw1 : u₁ = [] := by
            rcases hsym with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact h
            · cases h
          have ⟨hw2, _⟩ := hsound_none hrest hdst.symm
          rw [hw1, hw2]
          simpa [DetOCA.runFrom] using hacc
        · rw [hst] at hsrc; cases hsrc
          have hw1 : u₁ = [] := by
            rcases hsym with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact h
            · cases h
          have ⟨hw2, _⟩ := hsound_none hrest hdst.symm
          rw [hw1, hw2]
          simpa [DetOCA.runFrom] using hacc
        · rw [hst] at hsrc; cases hsrc
  ext w
  constructor
  · rintro ⟨q, hacc, k, hrun⟩
    cases q with
    | none => exact hsound_some hrun rfl rfl
    | some _ => simp [DetOCA.toOCA] at hacc
  · intro hacc
    refine ⟨none, rfl, ?_⟩
    have h1 := hsim D.start 0 w
    have h2 : OCAReach D.toOCA (some (D.runFrom D.start 0 w).1) (D.runFrom D.start 0 w).2.1 []
        none (D.runFrom D.start 0 w).2.1 := by
      let c := (D.runFrom D.start 0 w).2.1
      let r0 : OCARule (Option Q) α :=
        OCARule.mk (some (D.runFrom D.start 0 w).1) (decide (1 ≤ c)) none .stay none
      refine OCAReach.single ⟨r0, ?_, rfl, rfl, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
      · simp only [DetOCA.toOCA, r0, List.mem_append, List.mem_flatMap, List.mem_filter,
          List.mem_cons, List.not_mem_nil, or_false]
        left; right
        refine ⟨(D.runFrom D.start 0 w).1,
          ⟨Finset.mem_toList.mpr (Finset.mem_univ _), hacc⟩, ?_⟩
        cases decide (1 ≤ c) <;> simp
      · cases hc : decide (1 ≤ c)
        · left; exact ⟨by simp [r0, hc], by simp at hc; omega⟩
        · right; exact ⟨by simp [r0, hc], by simp at hc; omega⟩
    simpa [DetOCA.toOCA] using (h1.trans h2).trans (hdrain _)

/-- Every language recognized by a finite-state `DetOCA` is a one-counter language (hence CFL). -/
theorem DetOCA.lang_isOCALang {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
    (D : DetOCA Q α) : IsOCALang D.lang :=
  ⟨Option Q, inferInstance, inferInstance, D.toOCA, D.toOCA_lang⟩

end OneCounterAutomata

/-! ## Section 2: Deterministic LBAs, One-Counter Trace Complement, and `Theorem 9` -/

section DeterministicLBAAndTheorem9

/-- Head movement directions of a boundary-sensing deterministic linear bounded automaton. -/
inductive LDir : Type
  -- Move head one cell to the left.
  | left
  -- Keep head at the current cell.
  | stay
  -- Move head one cell to the right.
  | right
  deriving DecidableEq, Repr

/-- Boundary-sensing deterministic linear bounded automaton (`DetLBA`) that never leaves the
input tape and never returns to its initial state `q₀`. -/
structure DetLBA (Q Γ : Type) where
  -- Initial control state.
  q₀ : Q
  -- Halting accepting control state.
  qAcc : Q
  -- Input/blank tape symbol (`a` in GJL18 Theorem 9).
  blank : Γ
  -- Transition `(q, γ, atLeft, atRight) ↦ Option (q', γ', dir)`; `none` means halted.
  step : Q → Γ → Bool → Bool → Option (Q × Γ × LDir)
  -- Never steps left off the left boundary.
  no_left_fall : ∀ q γ r q' γ' d, step q γ true r = some (q', γ', d) → d ≠ .left
  -- Never steps right off the right boundary.
  no_right_fall : ∀ q γ l q' γ' d, step q γ l true = some (q', γ', d) → d ≠ .right
  -- Never returns to the initial state `q₀` (ensures unique suffix prefix-match in Theorem 9).
  no_return_q₀ : ∀ q γ l r q' γ' d, step q γ l r = some (q', γ', d) → q' ≠ q₀
  -- Accepting state is halting.
  acc_halts : ∀ γ l r, step qAcc γ l r = none

/-- Configuration alphabet `Δ = Γ ⊕ (Q × Γ)` encoding tape cells and head+state markers. -/
abbrev Delta (Q Γ : Type) : Type := Sum Γ (Q × Γ)

/-- Computation-trace alphabet `Δ ⊕ Δ' ⊕ {0, 1}` of GJL18 Theorem 9. -/
abbrev TraceSym (Q Γ : Type) : Type := Sum (Sum (Delta Q Γ) (Delta Q Γ)) Bool

/-- Symbol kind in `TraceSym Q Γ`: `0` for `Δ`, `1` for `Δ'`, `2` for `{0, 1}`. -/
def traceKind {Q Γ : Type} : TraceSym Q Γ → Fin 3
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr _ => 2

/-- Predicate identifying unprimed configuration symbols (`Δ`). -/
def isDeltaSym {Q Γ : Type} : TraceSym Q Γ → Bool
  | Sum.inl (Sum.inl _) => true
  | _ => false

/-- Predicate identifying primed configuration symbols (`Δ'`). -/
def isPrimeSym {Q Γ : Type} : TraceSym Q Γ → Bool
  | Sum.inl (Sum.inr _) => true
  | _ => false

/-- Predicate identifying trailing bit symbols (`{0, 1}`). -/
def isBitSym {Q Γ : Type} : TraceSym Q Γ → Bool
  | Sum.inr _ => true
  | _ => false

/-- Extracts the `Δ`-symbol from an unprimed trace symbol. -/
def getDeltaSym {Q Γ : Type} : TraceSym Q Γ → Option (Delta Q Γ)
  | Sum.inl (Sum.inl x) => some x
  | _ => none

/-- Extracts the underlying `Δ`-symbol from a primed trace symbol. -/
def getPrimeSym {Q Γ : Type} : TraceSym Q Γ → Option (Delta Q Γ)
  | Sum.inl (Sum.inr x) => some x
  | _ => none

/-- Extracts the Boolean value from a bit trace symbol. -/
def getBitSym {Q Γ : Type} : TraceSym Q Γ → Option Bool
  | Sum.inr b => some b
  | _ => none

/-- Predicate checking that a `Δ`-symbol carries a head+state marker. -/
def isHeadSym {Q Γ : Type} : Delta Q Γ → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- Valid configuration of length `k ≥ 1`: contains exactly one head marker. -/
def IsConfig {Q Γ : Type} (c : List (Delta Q Γ)) : Prop :=
  ∃ (pre suf : List Γ) (q : Q) (γ : Γ),
    c = pre.map Sum.inl ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl

/-- Accepting configuration of `M`: valid configuration whose unique head state is `M.qAcc`. -/
def IsAccConfig {Q Γ : Type} (M : DetLBA Q Γ) (c : List (Delta Q Γ)) : Prop :=
  ∃ (pre suf : List Γ) (γ : Γ),
    c = pre.map Sum.inl ++ [Sum.inr (M.qAcc, γ)] ++ suf.map Sum.inl

/-- Initial configuration of `M` on unary input `a^k` (`k ≥ 1`): `(q₀, blank) blank^(k-1)`. -/
def initConfig {Q Γ : Type} (M : DetLBA Q Γ) (k : ℕ) : List (Delta Q Γ) :=
  Sum.inr (M.q₀, M.blank) :: List.replicate (k - 1) (Sum.inl M.blank)

/-- Length of `initConfig M k` equals `k` for every `k ≥ 1`. -/
@[simp] theorem initConfig_length {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} (hk : 1 ≤ k) :
    (initConfig M k).length = k := by
  simp only [initConfig, List.length_cons, List.length_replicate]
  omega

/-- `initConfig M k` is a valid configuration for every `k ≥ 1`. -/
theorem initConfig_isConfig {Q Γ : Type} (M : DetLBA Q Γ) (k : ℕ) :
    IsConfig (initConfig M k) :=
  ⟨[], List.replicate (k - 1) M.blank, M.q₀, M.blank, by simp [initConfig]⟩

/-- Uniqueness of the head decomposition of a valid configuration. -/
theorem config_decomp_unique {Q Γ : Type} {pre₁ pre₂ suf₁ suf₂ : List Γ} {q₁ q₂ : Q} {γ₁ γ₂ : Γ}
    (h : pre₁.map Sum.inl ++ [Sum.inr (q₁, γ₁)] ++ suf₁.map Sum.inl =
         pre₂.map Sum.inl ++ [Sum.inr (q₂, γ₂)] ++ suf₂.map Sum.inl) :
    pre₁ = pre₂ ∧ q₁ = q₂ ∧ γ₁ = γ₂ ∧ suf₁ = suf₂ := by
  induction pre₁ generalizing pre₂ with
  | nil =>
      cases pre₂ with
      | nil =>
          simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq,
            Sum.inr.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hsuf⟩
          exact ⟨rfl, rfl, rfl, List.map_injective_iff.mpr Sum.inl_injective hsuf⟩
      | cons a pre₂' =>
          simp at h
  | cons a pre₁' ih =>
      cases pre₂ with
      | nil => simp at h
      | cons b pre₂' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
          rcases h with ⟨rfl, hrest⟩
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ih hrest
          exact ⟨rfl, rfl, rfl, rfl⟩

/-- Structured LBA configuration `(tape, head, state)` isomorphic to `IsConfig` lists. -/
structure LBACfg (Q Γ : Type) (k : ℕ) where
  -- Current control state.
  state : Q
  -- Current head index `< k`.
  head : Fin k
  -- Current tape contents of length `k`.
  tape : Fin k → Γ

/-- Encodes a structured `LBACfg Q Γ k` as a list of length `k` over `Delta Q Γ`. -/
def LBACfg.toList {Q Γ : Type} {k : ℕ} (c : LBACfg Q Γ k) : List (Delta Q Γ) :=
  List.ofFn fun i : Fin k =>
    if i = c.head then Sum.inr (c.state, c.tape i) else Sum.inl (c.tape i)

/-- Length of `LBACfg.toList` is always `k`. -/
@[simp] theorem LBACfg.toList_length {Q Γ : Type} {k : ℕ} (c : LBACfg Q Γ k) :
    c.toList.length = k := by
  simp [LBACfg.toList]

/-- `LBACfg.toList` is injective on `LBACfg Q Γ k`. -/
theorem LBACfg.toList_injective {Q Γ : Type} {k : ℕ} :
    Function.Injective (LBACfg.toList (Q := Q) (Γ := Γ) (k := k)) := by
  intro c₁ c₂ h
  have hget : ∀ i : Fin k,
      (if i = c₁.head then Sum.inr (c₁.state, c₁.tape i) else Sum.inl (c₁.tape i)) =
      (if i = c₂.head then Sum.inr (c₂.state, c₂.tape i) else Sum.inl (c₂.tape i)) := by
    intro i
    have := congrArg (fun l => l[i.val]?) h
    simpa [LBACfg.toList, i.isLt] using this
  have hhead : c₁.head = c₂.head := by
    have h1 := hget c₁.head
    simp only [↓reduceIte] at h1
    by_cases heq : c₁.head = c₂.head
    · exact heq
    · simp only [heq, ↓reduceIte] at h1
      cases h1
  have hstate : c₁.state = c₂.state := by
    have h1 := hget c₁.head
    simp only [↓reduceIte, hhead] at h1
    exact (Prod.mk.inj (Sum.inr.inj h1)).1
  have htape : c₁.tape = c₂.tape := by
    funext i
    have hi := hget i
    rw [hhead] at hi
    by_cases h2 : i = c₂.head
    · subst h2
      simp only [↓reduceIte] at hi
      exact (Prod.mk.inj (Sum.inr.inj hi)).2
    · simp only [h2, ↓reduceIte] at hi
      exact Sum.inl.inj hi
  cases c₁; cases c₂
  simp only at hhead hstate htape
  subst hhead; subst hstate; subst htape
  rfl

/-- Initial structured configuration of `M` on `a^k` (`k ≥ 1`). -/
def initLBACfg {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} (hk : 1 ≤ k) : LBACfg Q Γ k where
  state := M.q₀
  head := ⟨0, hk⟩
  tape := fun _ => M.blank

/-- `initLBACfg` encodes to `initConfig M k`. -/
theorem initLBACfg_toList {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} (hk : 1 ≤ k) :
    (initLBACfg M hk).toList = initConfig M k := by
  apply List.ext_getElem
  · simp [initConfig_length M hk]
  · intro i hi1 hi2
    simp only [LBACfg.toList, initLBACfg, List.getElem_ofFn, initConfig]
    cases i with
    | zero => simp
    | succ i' =>
        have hne : (⟨i' + 1, by simpa using hi1⟩ : Fin k) ≠ ⟨0, hk⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this
        simp [hne]

/-- One deterministic transition of `M` on a structured configuration `LBACfg Q Γ k`. -/
def lbaStep {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} (c : LBACfg Q Γ k) :
    Option (LBACfg Q Γ k) :=
  match hst : M.step c.state (c.tape c.head)
      (decide (c.head.val = 0)) (decide (c.head.val + 1 = k)) with
  | none => none
  | some (q', γ', d) =>
      let tape' : Fin k → Γ := fun i => if i = c.head then γ' else c.tape i
      let head' : Fin k :=
        match hd : d with
        | .stay => c.head
        | .left =>
            have hne0 : c.head.val ≠ 0 := by
              intro h0
              have hatL : decide (c.head.val = 0) = true := by simp [h0]
              rw [hatL] at hst
              exact M.no_left_fall _ _ _ _ _ _ hst rfl
            ⟨c.head.val - 1, by have := c.head.isLt; omega⟩
        | .right =>
            have hner : c.head.val + 1 ≠ k := by
              intro hr
              have hatR : decide (c.head.val + 1 = k) = true := by simp [hr]
              rw [hatR] at hst
              exact M.no_right_fall _ _ _ _ _ _ hst rfl
            ⟨c.head.val + 1, by have := c.head.isLt; omega⟩
      some { state := q', head := head', tape := tape' }

/-- `n`-step deterministic execution of `M` from `c : LBACfg Q Γ k`. -/
def lbaStepN {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} :
    ℕ → LBACfg Q Γ k → Option (LBACfg Q Γ k)
  | 0, c => some c
  | n + 1, c => (lbaStep M c).bind (lbaStepN M n)

/-- Step addition lemma for `lbaStepN`. -/
theorem lbaStepN_add {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} (m n : ℕ) (c : LBACfg Q Γ k) :
    lbaStepN M (m + n) c = (lbaStepN M m c).bind (lbaStepN M n) := by
  induction m generalizing c with
  | zero => simp [lbaStepN]
  | succ m ih =>
      rw [Nat.succ_add, lbaStepN, lbaStepN]
      cases h : lbaStep M c with
      | none => rfl
      | some c' => exact ih c'

/-- Every successor produced by `lbaStep M` has control state `≠ M.q₀`. -/
theorem lbaStep_state_ne_q₀ {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} {c c' : LBACfg Q Γ k}
    (h : lbaStep M c = some c') : c'.state ≠ M.q₀ := by
  unfold lbaStep at h
  split at h
  · cases h
  · rename_i q' γ' d hst
    simp only [Option.some.injEq] at h
    subst h
    exact M.no_return_q₀ _ _ _ _ _ _ _ hst

/-- Any configuration in `M.qAcc` halts (`lbaStep M c = none`). -/
theorem lbaStep_of_acc {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} {c : LBACfg Q Γ k}
    (h : c.state = M.qAcc) : lbaStep M c = none := by
  unfold lbaStep
  split
  · rfl
  · rename_i q' γ' d hst
    rw [h, M.acc_halts] at hst
    cases hst

/-- Predicate asserting `M` halts and accepts on unary input `a^k` (`k ≥ 1`) in exactly `t k`
steps (`1 ≤ t k`). -/
def HaltsIn {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, (hk : 1 ≤ k) →
    1 ≤ t k ∧
    ∃ cAcc : LBACfg Q Γ k,
      lbaStepN M (t k) (initLBACfg M hk) = some cAcc ∧ cAcc.state = M.qAcc

/-- Determinism bound: if `M` halts on `a^k` in `t k` steps, then no configuration repeats before
halting, so `t k + 1 ≤ Fintype.card Q * k * (Fintype.card Γ) ^ k`. -/
theorem haltsIn_time_bound {Q Γ : Type} [Fintype Q] [Fintype Γ]
    {M : DetLBA Q Γ} {t : ℕ → ℕ} (hH : HaltsIn M t) {k : ℕ} (hk : 1 ≤ k) :
    t k + 1 ≤ Fintype.card Q * k * (Fintype.card Γ) ^ k := by
  obtain ⟨_, cAcc, hrun, hacc⟩ := hH k hk
  have hex : ∀ i : Fin (t k + 1), ∃ c : LBACfg Q Γ k,
      lbaStepN M i.val (initLBACfg M hk) = some c := by
    intro i
    have hsplit : t k = i.val + (t k - i.val) := by have := i.isLt; omega
    rw [hsplit, lbaStepN_add] at hrun
    cases h : lbaStepN M i.val (initLBACfg M hk) with
    | none => simp [h] at hrun
    | some c => exact ⟨c, rfl⟩
  let cfg : Fin (t k + 1) → LBACfg Q Γ k := fun i => Classical.choose (hex i)
  have hcfg : ∀ i, lbaStepN M i.val (initLBACfg M hk) = some (cfg i) :=
    fun i => Classical.choose_spec (hex i)
  have hinj : Function.Injective cfg := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
    let d := j.val - i.val
    have hd_pos : 1 ≤ d := by omega
    have hloop : lbaStepN M d (cfg i) = some (cfg i) := by
      have h1 : lbaStepN M j.val (initLBACfg M hk) = (lbaStepN M i.val (initLBACfg M hk)).bind
          (lbaStepN M d) := by
        rw [← lbaStepN_add, show i.val + d = j.val by omega]
      rw [hcfg j, hcfg i] at h1
      simpa [hij] using h1.symm
    have hcycle : ∀ m : ℕ, lbaStepN M (m * d) (cfg i) = some (cfg i) := by
      intro m
      induction m with
      | zero => simp [lbaStepN]
      | succ m ih =>
          rw [Nat.succ_mul, lbaStepN_add, ih]
          exact hloop
    -- Since `cfg i` cycles every `d ≥ 1` steps, `lbaStepN M (t k + 1) init` would be `some _`,
    -- contradicting `cAcc` halting at step `t k`.
    let q := (t k + 1 - i.val) / d + 1
    have hge : t k + 1 ≤ i.val + q * d := by
      have hlt' := Nat.lt_div_mul_add (a := t k + 1 - i.val) (by omega : 0 < d)
      have hmul : q * d = ((t k + 1 - i.val) / d) * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsome : lbaStepN M (i.val + q * d) (initLBACfg M hk) = some (cfg i) := by
      rw [lbaStepN_add, hcfg i, Option.bind_some, hcycle q]
    have hnone : lbaStepN M (t k + 1) (initLBACfg M hk) = none := by
      rw [lbaStepN_add, hrun, Option.bind_some, lbaStepN, lbaStep_of_acc M hacc]
      rfl
    have hsplit2 : i.val + q * d = (t k + 1) + (i.val + q * d - (t k + 1)) := by omega
    rw [hsplit2, lbaStepN_add, hnone] at hsome
    simp at hsome
  -- Embed `LBACfg Q Γ k` into `Q × Fin k × (Fin k → Γ)`.
  let toProd : LBACfg Q Γ k → Q × Fin k × (Fin k → Γ) := fun c => (c.state, c.head, c.tape)
  have hprodInj : Function.Injective toProd := by
    intro c₁ c₂ h
    cases c₁; cases c₂
    simp only [toProd, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  have hcard := Fintype.card_le_of_injective (toProd ∘ cfg) (hprodInj.comp hinj)
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, mul_assoc] using hcard

/-- Local 5-cell transition oracle: given `(c[p-2]?, c[p-1]?, c[p], c[p+1]?, c[p+2]?)` in a
valid configuration `c`, returns `some c'[p]` if `c` has a successor `c'`, or `none` if `c`
halts at `p`. -/
def localExpected {Q Γ : Type} (M : DetLBA Q Γ)
    (ll l : Option (Delta Q Γ)) (m : Delta Q Γ)
    (r rr : Option (Delta Q Γ)) : Option (Delta Q Γ) :=
  match m with
  | Sum.inr (q, γ) =>
      match M.step q γ l.isNone r.isNone with
      | none => none
      | some (q', γ', .stay) => some (Sum.inr (q', γ'))
      | some (_, γ', .left) => some (Sum.inl γ')
      | some (_, γ', .right) => some (Sum.inl γ')
  | Sum.inl γ =>
      match l with
      | some (Sum.inr (q, γL)) =>
          match M.step q γL ll.isNone false with
          | some (q', _, .right) => some (Sum.inr (q', γ))
          | _ => some (Sum.inl γ)
      | _ =>
          match r with
          | some (Sum.inr (q, γR)) =>
              match M.step q γR false rr.isNone with
              | some (q', _, .left) => some (Sum.inr (q', γ))
              | _ => some (Sum.inl γ)
          | _ => some (Sum.inl γ)

/-- Helper accessing cell `i` of a list `c` safely (`c[i]?`). -/
def cellOpt {α : Type} (c : List α) (i : ℕ) : Option α := c[i]?

/-- Forward soundness of `localExpected`: if `lbaStep M c = some c'`, then at every position
`p < k`, `localExpected` evaluated on the 5-cell window of `c.toList` around `p` equals
`some (c'.toList[p])`. -/
theorem localExpected_of_lbaStep {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ}
    {c c' : LBACfg Q Γ k} (hstep : lbaStep M c = some c') (p : Fin k) :
    localExpected M
      (if 2 ≤ p.val then c.toList[p.val - 2]? else none)
      (if 1 ≤ p.val then c.toList[p.val - 1]? else none)
      (c.toList[p.val]'(by simp [p.isLt]))
      (c.toList[p.val + 1]?)
      (c.toList[p.val + 2]?) =
    some (c'.toList[p.val]'(by simp [p.isLt])) := by
  have hgetC : ∀ (j : ℕ) (hj : j < k),
      c.toList[j]'(by simp [hj]) =
      if (⟨j, hj⟩ : Fin k) = c.head then Sum.inr (c.state, c.tape ⟨j, hj⟩)
      else Sum.inl (c.tape ⟨j, hj⟩) := by
    intro j hj; simp [LBACfg.toList]
  have hgetC' : ∀ (j : ℕ) (hj : j < k),
      c'.toList[j]'(by simp [hj]) =
      if (⟨j, hj⟩ : Fin k) = c'.head then Sum.inr (c'.state, c'.tape ⟨j, hj⟩)
      else Sum.inl (c'.tape ⟨j, hj⟩) := by
    intro j hj; simp [LBACfg.toList]
  have hgetOpt : ∀ (j : ℕ), c.toList[j]? =
      if hj : j < k then some (if (⟨j, hj⟩ : Fin k) = c.head
        then Sum.inr (c.state, c.tape ⟨j, hj⟩) else Sum.inl (c.tape ⟨j, hj⟩)) else none := by
    intro j
    by_cases hj : j < k
    · simp [hj, LBACfg.toList]
    · simp [hj, LBACfg.toList]
  unfold lbaStep at hstep
  split at hstep
  · cases hstep
  · rename_i q' γ' d hst
    simp only [Option.some.injEq] at hstep
    subst hstep
    rw [hgetC p.val p.isLt, hgetC' p.val p.isLt]
    dsimp only
    by_cases hp : p = c.head
    · -- Case 1: `p = c.head`.
      subst hp
      simp only [↓reduceIte]
      have hlNone : (if 1 ≤ c.head.val then c.toList[c.head.val - 1]? else none).isNone =
          decide (c.head.val = 0) := by
        by_cases h0 : c.head.val = 0
        · simp [h0]
        · have h1 : 1 ≤ c.head.val := by omega
          have hlt : c.head.val - 1 < k := by have := c.head.isLt; omega
          simp [h0, h1, hlt]
      have hrNone : (c.toList[c.head.val + 1]?).isNone = decide (c.head.val + 1 = k) := by
        by_cases hr : c.head.val + 1 = k
        · simp [hr]
        · have hlt : c.head.val + 1 < k := by have := c.head.isLt; omega
          simp [hr, hlt]
      simp only [localExpected, hlNone, hrNone, hst]
      cases d with
      | stay => simp
      | left =>
          have hne0 : c.head.val ≠ 0 := by
            intro h0
            have : decide (c.head.val = 0) = true := by simp [h0]
            rw [this] at hst
            exact M.no_left_fall _ _ _ _ _ _ hst rfl
          have hne : c.head ≠ ⟨c.head.val - 1, by have := c.head.isLt; omega⟩ := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          simp [hne]
      | right =>
          have hner : c.head.val + 1 ≠ k := by
            intro hr
            have : decide (c.head.val + 1 = k) = true := by simp [hr]
            rw [this] at hst
            exact M.no_right_fall _ _ _ _ _ _ hst rfl
          have hne : c.head ≠ ⟨c.head.val + 1, by have := c.head.isLt; omega⟩ := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          simp [hne]
    · -- Case 2: `p ≠ c.head`.
      simp only [hp, ↓reduceIte, localExpected]
      by_cases hpL : p.val = c.head.val + 1
      · -- Subcase 2a: head is immediately to the left (`p = head + 1`).
        have h1 : 1 ≤ p.val := by omega
        have hprev : p.val - 1 = c.head.val := by omega
        have hoptL : (if 1 ≤ p.val then c.toList[p.val - 1]? else none) =
            some (Sum.inr (c.state, c.tape c.head)) := by
          simp only [h1, ↓reduceIte, hprev, hgetOpt, c.head.isLt, ↓reduceDIte, Fin.eta]
        have hllNone : (if 2 ≤ p.val then c.toList[p.val - 2]? else none).isNone =
            decide (c.head.val = 0) := by
          by_cases h0 : c.head.val = 0
          · have : ¬ 2 ≤ p.val := by omega
            simp [h0, this]
          · have h2 : 2 ≤ p.val := by omega
            have hlt : p.val - 2 < k := by have := p.isLt; omega
            simp [h0, h2, hlt]
        have hnotR : decide (c.head.val + 1 = k) = false := by
          have := p.isLt; simp; omega
        rw [hoptL]
        simp only [hllNone]
        rw [hnotR] at hst
        rw [hst]
        cases d with
        | stay => simp [hp]
        | left =>
            have hne : p ≠ ⟨c.head.val - 1, by have := c.head.isLt; omega⟩ := by
              intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
            simp [hne]
        | right =>
            have heq : p = ⟨c.head.val + 1, by have := p.isLt; omega⟩ := Fin.ext hpL
            simp [heq]
      · -- Subcase 2b: head is NOT at `p - 1`.
        have hLnotHead : ∀ q γL,
            (if 1 ≤ p.val then c.toList[p.val - 1]? else none) ≠ some (Sum.inr (q, γL)) := by
          intro q γL heq
          by_cases h1 : 1 ≤ p.val
          · simp only [h1, ↓reduceIte, hgetOpt] at heq
            split_ifs at heq with hlt hhd
            · have hval := congrArg Fin.val hhd; dsimp only at hval; omega
            · cases heq
          · simp only [h1, ↓reduceIte] at heq
            cases heq
        have hskipL : (match (if 1 ≤ p.val then c.toList[p.val - 1]? else none) with
            | some (Sum.inr (q, γL)) =>
                match M.step q γL (if 2 ≤ p.val then c.toList[p.val - 2]? else none).isNone false with
                | some (q', _, .right) => some (Sum.inr (q', c.tape p))
                | _ => some (Sum.inl (c.tape p))
            | _ =>
                match c.toList[p.val + 1]? with
                | some (Sum.inr (q, γR)) =>
                    match M.step q γR false (c.toList[p.val + 2]?).isNone with
                    | some (q', _, .left) => some (Sum.inr (q', c.tape p))
                    | _ => some (Sum.inl (c.tape p))
                | _ => some (Sum.inl (c.tape p))) =
            (match c.toList[p.val + 1]? with
            | some (Sum.inr (q, γR)) =>
                match M.step q γR false (c.toList[p.val + 2]?).isNone with
                | some (q', _, .left) => some (Sum.inr (q', c.tape p))
                | _ => some (Sum.inl (c.tape p))
            | _ => some (Sum.inl (c.tape p))) := by
          cases h : (if 1 ≤ p.val then c.toList[p.val - 1]? else none) with
          | none => rfl
          | some s =>
              cases s with
              | inl _ => rfl
              | inr qg => exact absurd h (hLnotHead qg.1 qg.2)
        rw [hskipL]
        by_cases hpR : p.val + 1 = c.head.val
        · -- Head is immediately to the right (`p + 1 = head`).
          have hoptR : c.toList[p.val + 1]? = some (Sum.inr (c.state, c.tape c.head)) := by
            rw [hpR, hgetOpt]
            simp [c.head.isLt]
          have hrrNone : (c.toList[p.val + 2]?).isNone = decide (c.head.val + 1 = k) := by
            have h2eq : p.val + 2 = c.head.val + 1 := by omega
            rw [h2eq]
            by_cases hr : c.head.val + 1 = k
            · simp [hr]
            · have hlt : c.head.val + 1 < k := by have := c.head.isLt; omega
              simp [hr, hlt]
          have hnotL : decide (c.head.val = 0) = false := by simp; omega
          rw [hoptR]
          simp only [hrrNone]
          rw [hnotL] at hst
          rw [hst]
          cases d with
          | stay => simp [hp]
          | right =>
              have hner : c.head.val + 1 ≠ k := by
                intro hr
                have : decide (c.head.val + 1 = k) = true := by simp [hr]
                rw [this] at hst
                exact M.no_right_fall _ _ _ _ _ _ hst rfl
              have hne : p ≠ ⟨c.head.val + 1, by have := c.head.isLt; omega⟩ := by
                intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
              simp [hne]
          | left =>
              have heq : p = ⟨c.head.val - 1, by have := c.head.isLt; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              simp [heq]
        · -- Head is at distance `≥ 2` from `p`.
          have hRnotHead : ∀ q γR, c.toList[p.val + 1]? ≠ some (Sum.inr (q, γR)) := by
            intro q γR heq
            rw [hgetOpt] at heq
            split_ifs at heq with hlt hhd
            · have hval := congrArg Fin.val hhd; dsimp only at hval; omega
            · cases heq
          have hskipR : (match c.toList[p.val + 1]? with
              | some (Sum.inr (q, γR)) =>
                  match M.step q γR false (c.toList[p.val + 2]?).isNone with
                  | some (q', _, .left) => some (Sum.inr (q', c.tape p))
                  | _ => some (Sum.inl (c.tape p))
              | _ => some (Sum.inl (c.tape p))) = some (Sum.inl (c.tape p)) := by
            cases h : c.toList[p.val + 1]? with
            | none => rfl
            | some s =>
                cases s with
                | inl _ => rfl
                | inr qg => exact absurd h (hRnotHead qg.1 qg.2)
          rw [hskipR]
          cases d with
          | stay => simp [hp]
          | left =>
              have hne0 : c.head.val ≠ 0 := by
                intro h0
                have : decide (c.head.val = 0) = true := by simp [h0]
                rw [this] at hst
                exact M.no_left_fall _ _ _ _ _ _ hst rfl
              have hne : p ≠ ⟨c.head.val - 1, by have := c.head.isLt; omega⟩ := by
                intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
              simp [hne]
          | right =>
              have hner : c.head.val + 1 ≠ k := by
                intro hr
                have : decide (c.head.val + 1 = k) = true := by simp [hr]
                rw [this] at hst
                exact M.no_right_fall _ _ _ _ _ _ hst rfl
              have hne : p ≠ ⟨c.head.val + 1, by have := c.head.isLt; omega⟩ := by
                intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
              simp [hne]

/-- Completeness of `localExpected`: if `c, c' : LBACfg Q Γ k` agree with `localExpected M` at
every cell `p : Fin k`, then `lbaStep M c = some c'`. -/
theorem lbaStep_of_localExpected {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ}
    (c c' : LBACfg Q Γ k)
    (hall : ∀ p : Fin k,
      localExpected M
        (if 2 ≤ p.val then c.toList[p.val - 2]? else none)
        (if 1 ≤ p.val then c.toList[p.val - 1]? else none)
        (c.toList[p.val]'(by simp [p.isLt]))
        (c.toList[p.val + 1]?)
        (c.toList[p.val + 2]?) =
      some (c'.toList[p.val]'(by simp [p.isLt]))) :
    lbaStep M c = some c' := by
  -- First show `lbaStep M c` is not `none` by inspecting `hall c.head`.
  have hsome : ∃ c₂, lbaStep M c = some c₂ := by
    cases hst : lbaStep M c with
    | some c₂ => exact ⟨c₂, rfl⟩
    | none =>
        exfalso
        have hh := hall c.head
        have hm : c.toList[c.head.val]'(by simp [c.head.isLt]) =
            Sum.inr (c.state, c.tape c.head) := by simp [LBACfg.toList]
        have hlNone : (if 1 ≤ c.head.val then c.toList[c.head.val - 1]? else none).isNone =
            decide (c.head.val = 0) := by
          by_cases h0 : c.head.val = 0
          · simp [h0]
          · have h1 : 1 ≤ c.head.val := by omega
            have hlt : c.head.val - 1 < k := by have := c.head.isLt; omega
            simp [h0, h1, LBACfg.toList, hlt]
        have hrNone : (c.toList[c.head.val + 1]?).isNone = decide (c.head.val + 1 = k) := by
          by_cases hr : c.head.val + 1 = k
          · simp [hr, LBACfg.toList]
          · have hlt : c.head.val + 1 < k := by have := c.head.isLt; omega
            simp [hr, LBACfg.toList, hlt]
        have hstepNone : M.step c.state (c.tape c.head)
            (decide (c.head.val = 0)) (decide (c.head.val + 1 = k)) = none := by
          unfold lbaStep at hst
          split at hst
          · assumption
          · cases hst
        rw [hm] at hh
        simp only [localExpected, hlNone, hrNone, hstepNone] at hh
        cases hh
  obtain ⟨c₂, hc₂⟩ := hsome
  have hlist : c₂.toList = c'.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hik : i < k := by simpa using hi1
      have h1 := localExpected_of_lbaStep M hc₂ ⟨i, hik⟩
      have h2 := hall ⟨i, hik⟩
      rw [h1] at h2
      exact Option.some.inj h2
  have heq : c₂ = c' := LBACfg.toList_injective hlist
  rw [← heq]
  exact hc₂

/-- Converts a valid `IsConfig` list of length `k` into its structured `LBACfg Q Γ k`. -/
theorem isConfig_exists_lbaCfg {Q Γ : Type} {c : List (Delta Q Γ)} (h : IsConfig c) :
    ∃ cfg : LBACfg Q Γ c.length, cfg.toList = c := by
  obtain ⟨pre, suf, q, γ, rfl⟩ := h
  let k := (pre.map Sum.inl ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl).length
  have hkeq : k = pre.length + 1 + suf.length := by simp [k]
  let hd : Fin k := ⟨pre.length, by omega⟩
  let tp : Fin k → Γ := fun i =>
    if h1 : i.val < pre.length then pre[i.val]
    else if h2 : i.val = pre.length then γ
    else suf[i.val - pre.length - 1]'(by have := i.isLt; omega)
  refine ⟨{ state := q, head := hd, tape := tp }, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hik : i < k := by rw [LBACfg.toList_length] at hi1; exact hi1
    simp only [LBACfg.toList, List.getElem_ofFn]
    have hsplit : pre.map (Sum.inl (β := Q × Γ)) ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl =
        pre.map Sum.inl ++ (Sum.inr (q, γ) :: suf.map Sum.inl) := by simp [List.append_assoc]
    have hget : (pre.map (Sum.inl (β := Q × Γ)) ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl)[i]'hi2 =
        (pre.map Sum.inl ++ (Sum.inr (q, γ) :: suf.map Sum.inl))[i]'(by rw [← hsplit]; exact hi2) := by
      simp [hsplit]
    rw [hget]
    by_cases h1 : i < pre.length
    · have hne : (⟨i, hik⟩ : Fin k) ≠ hd := by
        intro heq; have := congrArg Fin.val heq; dsimp only [hd] at this; omega
      simp only [hne, ↓reduceIte, tp, h1, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [h1])]
      simp
    · by_cases h2 : i = pre.length
      · subst h2
        have heq : (⟨pre.length, hik⟩ : Fin k) = hd := rfl
        rw [List.getElem_append_right (by simp)]
        simp [heq, tp, hd]
      · have hne : (⟨i, hik⟩ : Fin k) ≠ hd := by
          intro heq; have := congrArg Fin.val heq; dsimp only [hd] at this; omega
        simp only [hne, ↓reduceIte, tp, h1, h2, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega)]
        have hidx : i - (pre.map (Sum.inl (β := Q × Γ))).length = (i - pre.length - 1) + 1 := by
          simp; omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_map]

/-- Encodes configuration `i` (`0 ≤ i ≤ t k`) of `M` on `a^k` as unprimed `c_i` (even `i`) or
primed reversed `rev(c_i)'` (odd `i`). -/
def encodeConfigStep {Q Γ : Type} (i : ℕ) (c : List (Delta Q Γ)) : List (TraceSym Q Γ) :=
  if i % 2 = 0 then c.map (fun x => Sum.inl (Sum.inl x))
  else c.reverse.map (fun x => Sum.inl (Sum.inr x))

/-- Length of `encodeConfigStep i c` equals `c.length`. -/
@[simp] theorem encodeConfigStep_length {Q Γ : Type} (i : ℕ) (c : List (Delta Q Γ)) :
    (encodeConfigStep i c).length = c.length := by
  unfold encodeConfigStep
  split_ifs <;> simp

/-- The deterministic computation trace word `c₀ rev(c₁)' c₂ ... last(c_{t k})` of `M` on `a^k`
(`k ≥ 1`, length `k * (t k + 1)`). -/
def traceWord {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) (k : ℕ) : List (TraceSym Q Γ) :=
  if hk : 1 ≤ k then
    (List.range (t k + 1)).flatMap fun i =>
      match lbaStepN M i (initLBACfg M hk) with
      | some c => encodeConfigStep i c.toList
      | none => []
  else []

/-- Exact length of `traceWord M t k` when `HaltsIn M t` and `k ≥ 1`: `k * (t k + 1)`. -/
theorem traceWord_length {Q Γ : Type} {M : DetLBA Q Γ} {t : ℕ → ℕ}
    (hH : HaltsIn M t) {k : ℕ} (hk : 1 ≤ k) :
    (traceWord M t k).length = k * (t k + 1) := by
  obtain ⟨_, cAcc, hrun, _⟩ := hH k hk
  have hex : ∀ i ∈ List.range (t k + 1),
      (match lbaStepN M i (initLBACfg M hk) with
       | some c => encodeConfigStep i c.toList
       | none => []).length = k := by
    intro i hi
    simp only [List.mem_range] at hi
    have hsplit : t k = i + (t k - i) := by omega
    rw [hsplit, lbaStepN_add] at hrun
    cases h : lbaStepN M i (initLBACfg M hk) with
    | none => simp [h] at hrun
    | some c => simp
  unfold traceWord
  simp only [hk, ↓reduceDIte, List.length_flatMap]
  have hmap : (List.range (t k + 1)).map (fun i =>
      (match lbaStepN M i (initLBACfg M hk) with
       | some c => encodeConfigStep i c.toList
       | none => []).length) = List.replicate (t k + 1) k := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hex i (List.mem_range.mpr (by simpa using hi1))
  rw [hmap, List.sum_replicate, nsmul_eq_mul, Nat.mul_comm]
  rfl

/-- The GJL18 Theorem 9 computation-trace language `K_M`: words of the form
`traceWord M t k ++ s ++ rev(s)` for `k ≥ 1` and `s ∈ {0, 1}^k` (length `k * (t k + 3)`). -/
def lbaTraceLang {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) : Set (List (TraceSym Q Γ)) :=
  { w | ∃ (k : ℕ) (s : List Bool), 1 ≤ k ∧ s.length = k ∧
    w = traceWord M t k ++ (s ++ s.reverse).map Sum.inr }

/-- The Theorem 9 one-counter language `L_M := (K_M)ᶜ`. -/
def lbaComplLang {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) : Set (List (TraceSym Q Γ)) :=
  (lbaTraceLang M t)ᶜ

/-- Encodes a sequence of configurations `cs` with alternating unprimed (`c_i`) and primed
reversed (`rev(c_i)'`) blocks, followed by a trailing bit word `b`. -/
def encodeTraceBlocks {Q Γ : Type} (cs : List (List (Delta Q Γ))) (b : List Bool) :
    List (TraceSym Q Γ) :=
  (cs.zipIdx.flatMap fun p => encodeConfigStep p.2 p.1) ++ b.map Sum.inr

/-- Reversal preserves `IsConfig`. -/
theorem isConfig_reverse {Q Γ : Type} {c : List (Delta Q Γ)} (h : IsConfig c) :
    IsConfig c.reverse := by
  obtain ⟨pre, suf, q, γ, rfl⟩ := h
  refine ⟨suf.reverse, pre.reverse, q, γ, ?_⟩
  simp [List.reverse_append, List.map_reverse, List.append_assoc]

/-- Reversal preserves `IsAccConfig`. -/
theorem isAccConfig_reverse {Q Γ : Type} {M : DetLBA Q Γ} {c : List (Delta Q Γ)}
    (h : IsAccConfig M c) : IsAccConfig M c.reverse := by
  obtain ⟨pre, suf, γ, rfl⟩ := h
  refine ⟨suf.reverse, pre.reverse, γ, ?_⟩
  simp [List.reverse_append, List.map_reverse, List.append_assoc]

/-- Predicate asserting every block in `cs` is a valid configuration, the first block is an initial
configuration `initConfig M k` (`k ≥ 1`), and `cs` has length `≥ 2`. -/
def ValidConfigPref {Q Γ : Type} (M : DetLBA Q Γ) (cs : List (List (Delta Q Γ))) : Prop :=
  ∃ h1 : 1 ≤ cs.length,
    (∃ k ≥ 1, cs[0]'(by omega) = initConfig M k) ∧
    (∀ (i : ℕ) (hi : i < cs.length), IsConfig (cs[i]'hi))

/-- Regular shape predicate (Errors 1–5 combined): `w = encodeTraceBlocks cs b` where `cs` has
at least `2` valid configurations starting from `initConfig M k` and ending in an accepting
configuration, followed by a nonempty bit block `b`. -/
def GoodShape {Q Γ : Type} (M : DetLBA Q Γ) (w : List (TraceSym Q Γ)) : Prop :=
  ∃ (cs : List (List (Delta Q Γ))) (b : List Bool) (h2 : 2 ≤ cs.length),
    ValidConfigPref M cs ∧
    IsAccConfig M (cs[cs.length - 1]'(by omega)) ∧ 1 ≤ b.length ∧
    w = encodeTraceBlocks cs b

/-- 10-state DFA states checking the regular shape `GoodShape M`. -/
inductive ShapeState : Type
  -- Before reading the first symbol.
  | start
  -- Reading the initial block `(q₀, blank) blank*`.
  | firstHead
  -- Reading an unprimed block before its head symbol.
  | deltaNoHead
  -- Reading an unprimed block after a non-accepting head symbol.
  | deltaHead
  -- Reading an unprimed block after an accepting head symbol.
  | deltaAcc
  -- Reading a primed block before its head symbol.
  | primeNoHead
  -- Reading a primed block after a non-accepting head symbol.
  | primeHead
  -- Reading a primed block after an accepting head symbol.
  | primeAcc
  -- Reading the final nonempty `{0, 1}` block.
  | bits
  -- Rejecting sink state.
  | dead
  deriving DecidableEq, Repr

/-- `Fintype` instance on the 10-state `ShapeState` enumeration. -/
instance shapeStateFintype : Fintype ShapeState :=
  Fintype.ofList
    [.start, .firstHead, .deltaNoHead, .deltaHead, .deltaAcc,
     .primeNoHead, .primeHead, .primeAcc, .bits, .dead]
    (by intro x; cases x <;> simp)

/-- Transition function of `shapeDFA M`. -/
def shapeStep {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : DetLBA Q Γ)
    (s : ShapeState) (a : TraceSym Q Γ) : ShapeState :=
  match s, a with
  | .start, Sum.inl (Sum.inl (Sum.inr (q, γ))) =>
      if q = M.q₀ ∧ γ = M.blank then .firstHead else .dead
  | .firstHead, Sum.inl (Sum.inl (Sum.inl γ)) =>
      if γ = M.blank then .firstHead else .dead
  | .firstHead, Sum.inl (Sum.inr (Sum.inl _)) => .primeNoHead
  | .firstHead, Sum.inl (Sum.inr (Sum.inr (q, _))) =>
      if q = M.qAcc then .primeAcc else .primeHead
  | .deltaNoHead, Sum.inl (Sum.inl (Sum.inl _)) => .deltaNoHead
  | .deltaNoHead, Sum.inl (Sum.inl (Sum.inr (q, _))) =>
      if q = M.qAcc then .deltaAcc else .deltaHead
  | .deltaHead, Sum.inl (Sum.inl (Sum.inl _)) => .deltaHead
  | .deltaHead, Sum.inl (Sum.inr (Sum.inl _)) => .primeNoHead
  | .deltaHead, Sum.inl (Sum.inr (Sum.inr (q, _))) =>
      if q = M.qAcc then .primeAcc else .primeHead
  | .deltaAcc, Sum.inl (Sum.inl (Sum.inl _)) => .deltaAcc
  | .deltaAcc, Sum.inl (Sum.inr (Sum.inl _)) => .primeNoHead
  | .deltaAcc, Sum.inl (Sum.inr (Sum.inr (q, _))) =>
      if q = M.qAcc then .primeAcc else .primeHead
  | .deltaAcc, Sum.inr _ => .bits
  | .primeNoHead, Sum.inl (Sum.inr (Sum.inl _)) => .primeNoHead
  | .primeNoHead, Sum.inl (Sum.inr (Sum.inr (q, _))) =>
      if q = M.qAcc then .primeAcc else .primeHead
  | .primeHead, Sum.inl (Sum.inr (Sum.inl _)) => .primeHead
  | .primeHead, Sum.inl (Sum.inl (Sum.inl _)) => .deltaNoHead
  | .primeHead, Sum.inl (Sum.inl (Sum.inr (q, _))) =>
      if q = M.qAcc then .deltaAcc else .deltaHead
  | .primeAcc, Sum.inl (Sum.inr (Sum.inl _)) => .primeAcc
  | .primeAcc, Sum.inl (Sum.inl (Sum.inl _)) => .deltaNoHead
  | .primeAcc, Sum.inl (Sum.inl (Sum.inr (q, _))) =>
      if q = M.qAcc then .deltaAcc else .deltaHead
  | .primeAcc, Sum.inr _ => .bits
  | .bits, Sum.inr _ => .bits
  | _, _ => .dead

/-- 10-state DFA recognizing the exact regular shape `GoodShape M`. -/
def shapeDFA {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : DetLBA Q Γ) :
    RS59DFA ShapeState (TraceSym Q Γ) where
  start := .start
  step := shapeStep M
  accept := fun s => decide (s = .bits)

/-- Helper: `encodeTraceBlocks (cs ++ [c]) [] = encodeTraceBlocks cs [] ++ encodeConfigStep cs.length c`. -/
theorem encodeTraceBlocks_append_one {Q Γ : Type} (cs : List (List (Delta Q Γ)))
    (c : List (Delta Q Γ)) :
    encodeTraceBlocks (cs ++ [c]) [] =
      encodeTraceBlocks cs [] ++ encodeConfigStep cs.length c := by
  simp [encodeTraceBlocks, List.zipIdx_append, List.flatMap_append]

/-- Forward invariant for `shapeDFA M`: characterizes the word `w` for each reachable state. -/
def shapeInv {Q Γ : Type} (M : DetLBA Q Γ) : ShapeState → List (TraceSym Q Γ) → Prop
  | .start, w => w = []
  | .firstHead, w => ∃ k ≥ 1, w = encodeTraceBlocks [initConfig M k] []
  | .deltaNoHead, w =>
      ∃ (cs : List (List (Delta Q Γ))) (pre : List Γ),
        2 ≤ cs.length ∧ cs.length % 2 = 0 ∧ ValidConfigPref M cs ∧
        w = encodeTraceBlocks cs [] ++ pre.map (fun γ => Sum.inl (Sum.inl (Sum.inl γ)))
  | .deltaHead, w =>
      ∃ cs, 3 ≤ cs.length ∧ cs.length % 2 = 1 ∧ ValidConfigPref M cs ∧
        w = encodeTraceBlocks cs []
  | .deltaAcc, w =>
      ∃ (cs : List (List (Delta Q Γ))) (h3 : 3 ≤ cs.length),
        cs.length % 2 = 1 ∧ ValidConfigPref M cs ∧
        IsAccConfig M (cs[cs.length - 1]'(by omega)) ∧ w = encodeTraceBlocks cs []
  | .primeNoHead, w =>
      ∃ (cs : List (List (Delta Q Γ))) (pre : List Γ),
        1 ≤ cs.length ∧ cs.length % 2 = 1 ∧ ValidConfigPref M cs ∧
        w = encodeTraceBlocks cs [] ++ pre.map (fun γ => Sum.inl (Sum.inr (Sum.inl γ)))
  | .primeHead, w =>
      ∃ cs, 2 ≤ cs.length ∧ cs.length % 2 = 0 ∧ ValidConfigPref M cs ∧
        w = encodeTraceBlocks cs []
  | .primeAcc, w =>
      ∃ (cs : List (List (Delta Q Γ))) (h2 : 2 ≤ cs.length),
        cs.length % 2 = 0 ∧ ValidConfigPref M cs ∧
        IsAccConfig M (cs[cs.length - 1]'(by omega)) ∧ w = encodeTraceBlocks cs []
  | .bits, w => GoodShape M w
  | .dead, _ => True

/-- Appending a valid configuration preserves `ValidConfigPref`. -/
theorem validConfigPref_append {Q Γ : Type} {M : DetLBA Q Γ} {cs : List (List (Delta Q Γ))}
    {c : List (Delta Q Γ)} (hcs : ValidConfigPref M cs) (hc : IsConfig c) :
    ValidConfigPref M (cs ++ [c]) := by
  rcases hcs with ⟨h1, ⟨k, hk, h0⟩, hall⟩
  refine ⟨by simp, ⟨k, hk, by rw [List.getElem_append_left h1]; exact h0⟩, ?_⟩
  intro i hi
  by_cases hlt : i < cs.length
  · rw [List.getElem_append_left hlt]; exact hall i hlt
  · have heq : i = cs.length := by simp at hi; omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simpa using hc

/-- Extending the final unprimed block of `cs` (`cs.length` odd, `≥ 3`) by `inl γ` preserves
`ValidConfigPref` and `IsAccConfig`. -/
theorem extend_last_unprimed {Q Γ : Type} {M : DetLBA Q Γ} {cs : List (List (Delta Q Γ))}
    (hlen : 3 ≤ cs.length) (hodd : cs.length % 2 = 1) (hcs : ValidConfigPref M cs)
    (γ : Γ) :
    ∃ (cs' : List (List (Delta Q Γ))) (hlen' : cs'.length = cs.length),
      ValidConfigPref M cs' ∧
      encodeTraceBlocks cs' [] = encodeTraceBlocks cs [] ++ [Sum.inl (Sum.inl (Sum.inl γ))] ∧
      (IsAccConfig M (cs[cs.length - 1]'(by omega)) →
        IsAccConfig M (cs'[cs'.length - 1]'(by omega))) := by
  let cs₀ := cs.dropLast
  let last := cs[cs.length - 1]'(by omega)
  have hsplit : cs = cs₀ ++ [last] := by
    have hne : cs ≠ [] := by intro h; simp [h] at hlen
    have := List.dropLast_append_getLast hne
    simpa [cs₀, last, List.getLast_eq_getElem] using this.symm
  have hlen0 : cs₀.length = cs.length - 1 := by simp [cs₀]
  have hlastCfg : IsConfig last := hcs.2.2 (cs.length - 1) (by omega)
  have hlastExt : IsConfig (last ++ [Sum.inl γ]) := by
    obtain ⟨pre, suf, q, γ0, heq⟩ := hlastCfg
    exact ⟨pre, suf ++ [γ], q, γ0, by simp [heq, List.append_assoc]⟩
  have hcs₀Valid : ValidConfigPref M cs₀ := by
    rcases hcs with ⟨_, ⟨k, hk, h0⟩, hall⟩
    refine ⟨by omega, ⟨k, hk, ?_⟩, fun i hi => ?_⟩
    · simp only [cs₀, List.getElem_dropLast]; exact h0
    · simp only [cs₀, List.getElem_dropLast]; exact hall i (by omega)
  refine ⟨cs₀ ++ [last ++ [Sum.inl γ]], by simp [hlen0]; omega,
    validConfigPref_append hcs₀Valid hlastExt, ?_, ?_⟩
  · conv_rhs => rw [hsplit]
    rw [encodeTraceBlocks_append_one, encodeTraceBlocks_append_one]
    have heven : cs₀.length % 2 = 0 := by omega
    simp [encodeConfigStep, heven, List.append_assoc]
  · intro hacc
    have hget : (cs₀ ++ [last ++ [Sum.inl γ]])[(cs₀ ++ [last ++ [Sum.inl γ]]).length - 1]'(by simp) =
        last ++ [Sum.inl γ] := by
      simp [List.getElem_append_right]
    rw [hget]
    obtain ⟨pre, suf, γ0, heq⟩ := hacc
    exact ⟨pre, suf ++ [γ], γ0, by simp [last, heq, List.append_assoc]⟩

/-- Extending the final primed block of `cs` (`cs.length` even, `≥ 2`) by `inl γ'` prepends
`Sum.inl γ` to the underlying configuration `last`, preserving `ValidConfigPref` and `IsAccConfig`. -/
theorem extend_last_primed {Q Γ : Type} {M : DetLBA Q Γ} {cs : List (List (Delta Q Γ))}
    (hlen : 2 ≤ cs.length) (heven : cs.length % 2 = 0) (hcs : ValidConfigPref M cs)
    (γ : Γ) :
    ∃ (cs' : List (List (Delta Q Γ))) (hlen' : cs'.length = cs.length),
      ValidConfigPref M cs' ∧
      encodeTraceBlocks cs' [] = encodeTraceBlocks cs [] ++ [Sum.inl (Sum.inr (Sum.inl γ))] ∧
      (IsAccConfig M (cs[cs.length - 1]'(by omega)) →
        IsAccConfig M (cs'[cs'.length - 1]'(by omega))) := by
  let cs₀ := cs.dropLast
  let last := cs[cs.length - 1]'(by omega)
  have hsplit : cs = cs₀ ++ [last] := by
    have hne : cs ≠ [] := by intro h; simp [h] at hlen
    have := List.dropLast_append_getLast hne
    simpa [cs₀, last, List.getLast_eq_getElem] using this.symm
  have hlen0 : cs₀.length = cs.length - 1 := by simp [cs₀]
  have hlastCfg : IsConfig last := hcs.2.2 (cs.length - 1) (by omega)
  have hlastExt : IsConfig (Sum.inl γ :: last) := by
    obtain ⟨pre, suf, q, γ0, heq⟩ := hlastCfg
    exact ⟨γ :: pre, suf, q, γ0, by simp [heq]⟩
  have hcs₀Valid : ValidConfigPref M cs₀ := by
    rcases hcs with ⟨_, ⟨k, hk, h0⟩, hall⟩
    refine ⟨by omega, ⟨k, hk, ?_⟩, fun i hi => ?_⟩
    · simp only [cs₀, List.getElem_dropLast]; exact h0
    · simp only [cs₀, List.getElem_dropLast]; exact hall i (by omega)
  refine ⟨cs₀ ++ [Sum.inl γ :: last], by simp [hlen0]; omega,
    validConfigPref_append hcs₀Valid hlastExt, ?_, ?_⟩
  · conv_rhs => rw [hsplit]
    rw [encodeTraceBlocks_append_one, encodeTraceBlocks_append_one]
    have hodd : cs₀.length % 2 = 1 := by omega
    simp [encodeConfigStep, hodd, List.append_assoc]
  · intro hacc
    have hget : (cs₀ ++ [Sum.inl γ :: last])[(cs₀ ++ [Sum.inl γ :: last]).length - 1]'(by simp) =
        Sum.inl γ :: last := by
      simp [List.getElem_append_right]
    rw [hget]
    obtain ⟨pre, suf, γ0, heq⟩ := hacc
    exact ⟨γ :: pre, suf, γ0, by simp [last, heq]⟩

/-- `shapeDFA M` preserves `shapeInv M` on every word `w`. -/
theorem shapeDFA_eval_inv {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : DetLBA Q Γ) (w : List (TraceSym Q Γ)) :
    shapeInv M ((shapeDFA M).eval w) w := by
  have hlast : ∀ (cs : List (List (Delta Q Γ))) (c : List (Delta Q Γ)),
      (cs ++ [c])[(cs ++ [c]).length - 1]'(by simp) = c := fun cs c => by
    simp [List.getElem_append_right (le_refl cs.length)]
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      have hstep : (shapeDFA M).eval (w ++ [a]) = shapeStep M ((shapeDFA M).eval w) a := by
        simp [RS59DFA.eval, shapeDFA]
      rw [hstep]
      cases hs : (shapeDFA M).eval w <;> rw [hs] at ih
      · -- `start`
        subst ih
        rcases a with ((_ | ⟨q, γ⟩) | _) | _ <;> try trivial
        dsimp only [shapeStep]; split_ifs with hq
        · rcases hq with ⟨rfl, rfl⟩
          exact ⟨1, le_refl 1, by simp [encodeTraceBlocks, encodeConfigStep, initConfig]⟩
        · trivial
      · -- `firstHead`
        obtain ⟨k, hk, rfl⟩ := ih
        have hvalid1 : ValidConfigPref M [initConfig M k] :=
          ⟨by simp, ⟨k, hk, rfl⟩, fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact initConfig_isConfig M k⟩
        rcases a with ((γ | _) | (γ | qg)) | _ <;> try trivial
        · dsimp only [shapeStep]; split_ifs with hγ
          · subst hγ; refine ⟨k + 1, by omega, ?_⟩
            simp only [encodeTraceBlocks, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.map_nil, encodeConfigStep, Nat.zero_mod,
              ↓reduceIte, initConfig]
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, List.replicate_succ']; simp
          · trivial
        · exact ⟨[initConfig M k], [γ], by simp, by simp, hvalid1, by simp⟩
        · dsimp only [shapeStep]
          have hcs := validConfigPref_append hvalid1 (c := [Sum.inr (qg.1, qg.2)])
            ⟨[], [], qg.1, qg.2, by simp⟩
          have heq : encodeTraceBlocks ([initConfig M k] ++ [[Sum.inr (qg.1, qg.2)]]) [] =
              encodeTraceBlocks [initConfig M k] [] ++ [Sum.inl (Sum.inr (Sum.inr qg))] := by
            rw [encodeTraceBlocks_append_one]; simp [encodeConfigStep]
          split_ifs with hacc
          · exact ⟨_, by simp, by simp, hcs, ⟨[], [], qg.2, by simp [hacc]⟩, heq.symm⟩
          · exact ⟨_, by simp, by simp, hcs, heq.symm⟩
      · -- `deltaNoHead`
        obtain ⟨cs, pre, hlen, heven, hcs, rfl⟩ := ih
        rcases a with ((γ | ⟨q, γ⟩) | _) | _ <;> try trivial
        · exact ⟨cs, pre ++ [γ], hlen, heven, hcs, by simp [List.append_assoc]⟩
        · dsimp only [shapeStep]
          let c : List (Delta Q Γ) := pre.map Sum.inl ++ [Sum.inr (q, γ)]
          have hcs' := validConfigPref_append hcs (c := c) ⟨pre, [], q, γ, by simp [c]⟩
          have heq : encodeTraceBlocks (cs ++ [c]) [] = encodeTraceBlocks cs [] ++
              pre.map (fun g => Sum.inl (Sum.inl (Sum.inl g))) ++
              [Sum.inl (Sum.inl (Sum.inr (q, γ)))] := by
            rw [encodeTraceBlocks_append_one]
            simp [encodeConfigStep, heven, c, List.map_map, Function.comp_def, List.append_assoc]
          split_ifs with hacc
          · refine ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', ?_, heq.symm⟩
            rw [hlast cs c]; exact ⟨pre, [], γ, by simp [c, hacc]⟩
          · exact ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', heq.symm⟩
      · -- `deltaHead`
        obtain ⟨cs, hlen, hodd, hcs, rfl⟩ := ih
        rcases a with ((γ | _) | (γ | ⟨q, γ⟩)) | _ <;> try trivial
        · obtain ⟨cs', _, hcs', heq, _⟩ := extend_last_unprimed hlen hodd hcs γ
          exact ⟨cs', by omega, by omega, hcs', heq.symm⟩
        · exact ⟨cs, [γ], by omega, hodd, hcs, by simp⟩
        · dsimp only [shapeStep]
          let c : List (Delta Q Γ) := [Sum.inr (q, γ)]
          have hcs' := validConfigPref_append hcs (c := c) ⟨[], [], q, γ, by simp [c]⟩
          have heq : encodeTraceBlocks (cs ++ [c]) [] =
              encodeTraceBlocks cs [] ++ [Sum.inl (Sum.inr (Sum.inr (q, γ)))] := by
            rw [encodeTraceBlocks_append_one]; simp [encodeConfigStep, hodd, c]
          split_ifs with hacc
          · refine ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', ?_, heq.symm⟩
            rw [hlast cs c]; exact ⟨[], [], γ, by simp [c, hacc]⟩
          · exact ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', heq.symm⟩
      · -- `deltaAcc`
        obtain ⟨cs, hlen, hodd, hcs, haccLast, rfl⟩ := ih
        rcases a with ((γ | _) | (γ | ⟨q, γ⟩)) | b <;> try trivial
        · obtain ⟨cs', _, hcs', heq, hacc'⟩ := extend_last_unprimed hlen hodd hcs γ
          exact ⟨cs', by omega, by omega, hcs', hacc' haccLast, heq.symm⟩
        · exact ⟨cs, [γ], by omega, hodd, hcs, by simp⟩
        · dsimp only [shapeStep]
          let c : List (Delta Q Γ) := [Sum.inr (q, γ)]
          have hcs' := validConfigPref_append hcs (c := c) ⟨[], [], q, γ, by simp [c]⟩
          have heq : encodeTraceBlocks (cs ++ [c]) [] =
              encodeTraceBlocks cs [] ++ [Sum.inl (Sum.inr (Sum.inr (q, γ)))] := by
            rw [encodeTraceBlocks_append_one]; simp [encodeConfigStep, hodd, c]
          split_ifs with hacc
          · refine ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', ?_, heq.symm⟩
            rw [hlast cs c]; exact ⟨[], [], γ, by simp [c, hacc]⟩
          · exact ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', heq.symm⟩
        · exact ⟨cs, [b], by omega, hcs, haccLast, by simp, by simp [encodeTraceBlocks]⟩
      · -- `primeNoHead`
        obtain ⟨cs, pre, hlen, hodd, hcs, rfl⟩ := ih
        rcases a with (_ | (γ | ⟨q, γ⟩)) | _ <;> try trivial
        · exact ⟨cs, pre ++ [γ], hlen, hodd, hcs, by simp [List.append_assoc]⟩
        · dsimp only [shapeStep]
          let c : List (Delta Q Γ) := Sum.inr (q, γ) :: pre.reverse.map Sum.inl
          have hcs' := validConfigPref_append hcs (c := c) ⟨[], pre.reverse, q, γ, by simp [c]⟩
          have heq : encodeTraceBlocks (cs ++ [c]) [] = encodeTraceBlocks cs [] ++
              pre.map (fun g => Sum.inl (Sum.inr (Sum.inl g))) ++
              [Sum.inl (Sum.inr (Sum.inr (q, γ)))] := by
            rw [encodeTraceBlocks_append_one]
            simp [encodeConfigStep, hodd, c, List.map_reverse, List.map_map,
              Function.comp_def, List.append_assoc]
          split_ifs with hacc
          · refine ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', ?_, heq.symm⟩
            rw [hlast cs c]; exact ⟨[], pre.reverse, γ, by simp [c, hacc]⟩
          · exact ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', heq.symm⟩
      · -- `primeHead`
        obtain ⟨cs, hlen, heven, hcs, rfl⟩ := ih
        rcases a with ((γ | ⟨q, γ⟩) | (γ | _)) | _ <;> try trivial
        · exact ⟨cs, [γ], hlen, heven, hcs, by simp⟩
        · dsimp only [shapeStep]
          let c : List (Delta Q Γ) := [Sum.inr (q, γ)]
          have hcs' := validConfigPref_append hcs (c := c) ⟨[], [], q, γ, by simp [c]⟩
          have heq : encodeTraceBlocks (cs ++ [c]) [] =
              encodeTraceBlocks cs [] ++ [Sum.inl (Sum.inl (Sum.inr (q, γ)))] := by
            rw [encodeTraceBlocks_append_one]; simp [encodeConfigStep, heven, c]
          split_ifs with hacc
          · refine ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', ?_, heq.symm⟩
            rw [hlast cs c]; exact ⟨[], [], γ, by simp [c, hacc]⟩
          · exact ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', heq.symm⟩
        · obtain ⟨cs', _, hcs', heq, _⟩ := extend_last_primed hlen heven hcs γ
          exact ⟨cs', by omega, by omega, hcs', heq.symm⟩
      · -- `primeAcc`
        obtain ⟨cs, hlen, heven, hcs, haccLast, rfl⟩ := ih
        rcases a with ((γ | ⟨q, γ⟩) | (γ | _)) | b <;> try trivial
        · exact ⟨cs, [γ], hlen, heven, hcs, by simp⟩
        · dsimp only [shapeStep]
          let c : List (Delta Q Γ) := [Sum.inr (q, γ)]
          have hcs' := validConfigPref_append hcs (c := c) ⟨[], [], q, γ, by simp [c]⟩
          have heq : encodeTraceBlocks (cs ++ [c]) [] =
              encodeTraceBlocks cs [] ++ [Sum.inl (Sum.inl (Sum.inr (q, γ)))] := by
            rw [encodeTraceBlocks_append_one]; simp [encodeConfigStep, heven, c]
          split_ifs with hacc
          · refine ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', ?_, heq.symm⟩
            rw [hlast cs c]; exact ⟨[], [], γ, by simp [c, hacc]⟩
          · exact ⟨cs ++ [c], by simp; omega, by simp; omega, hcs', heq.symm⟩
        · obtain ⟨cs', _, hcs', heq, hacc'⟩ := extend_last_primed hlen heven hcs γ
          exact ⟨cs', by omega, by omega, hcs', hacc' haccLast, heq.symm⟩
        · exact ⟨cs, [b], hlen, hcs, haccLast, by simp, by simp [encodeTraceBlocks]⟩
      · -- `bits`
        obtain ⟨cs, b, hlen, hcs, haccLast, _, rfl⟩ := ih
        cases a with
        | inl _ => trivial
        | inr bit =>
            exact ⟨cs, b ++ [bit], hlen, hcs, haccLast, by simp,
              by simp [encodeTraceBlocks, List.append_assoc]⟩
      · -- `dead`
        cases a <;> trivial

/-- Completeness of `shapeDFA M`: every word satisfying `GoodShape M` is accepted by `shapeDFA M`. -/
theorem shapeDFA_accepts_of_goodShape {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : DetLBA Q Γ) {w : List (TraceSym Q Γ)} (h : GoodShape M w) :
    (shapeDFA M).eval w = .bits := by
  classical
  have heval_nil_delta : ∀ (s : ShapeState) (gs : List Γ),
      s = .deltaNoHead ∨ s = .deltaHead ∨ s = .deltaAcc →
      (shapeDFA M).evalFrom s (gs.map fun γ => Sum.inl (Sum.inl (Sum.inl γ))) = s := by
    intro s gs hs
    induction gs with
    | nil => rfl
    | cons γ gs ih =>
        simp only [List.map_cons, RS59DFA.evalFrom]
        have hstep : (shapeDFA M).step s (Sum.inl (Sum.inl (Sum.inl γ))) = s := by
          rcases hs with rfl | rfl | rfl <;> rfl
        rw [hstep]
        exact ih
  have heval_nil_prime : ∀ (s : ShapeState) (gs : List Γ),
      s = .primeNoHead ∨ s = .primeHead ∨ s = .primeAcc →
      (shapeDFA M).evalFrom s (gs.map fun γ => Sum.inl (Sum.inr (Sum.inl γ))) = s := by
    intro s gs hs
    induction gs with
    | nil => rfl
    | cons γ gs ih =>
        simp only [List.map_cons, RS59DFA.evalFrom]
        have hstep : (shapeDFA M).step s (Sum.inl (Sum.inr (Sum.inl γ))) = s := by
          rcases hs with rfl | rfl | rfl <;> rfl
        rw [hstep]
        exact ih
  have heval_cfg_delta : ∀ (s : ShapeState) (c : List (Delta Q Γ)),
      (s = .primeHead ∨ s = .primeAcc) → IsConfig c →
      (shapeDFA M).evalFrom s (c.map fun x => Sum.inl (Sum.inl x)) =
        if IsAccConfig M c then .deltaAcc else .deltaHead := by
    intro s c hs hcfg
    rcases hcfg with ⟨pre, suf, q, γ, rfl⟩
    have hacc_iff : IsAccConfig M (pre.map Sum.inl ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl) ↔
        q = M.qAcc := by
      constructor
      · rintro ⟨_, _, _, heq⟩
        exact (config_decomp_unique heq).2.1
      · rintro rfl
        exact ⟨pre, suf, γ, rfl⟩
    have hmap : (pre.map Sum.inl ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl).map
        (fun x => Sum.inl (Sum.inl x) : Delta Q Γ → TraceSym Q Γ) =
        pre.map (fun g => Sum.inl (Sum.inl (Sum.inl g))) ++
        [Sum.inl (Sum.inl (Sum.inr (q, γ)))] ++
        suf.map (fun g => Sum.inl (Sum.inl (Sum.inl g))) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    simp only [hacc_iff]
    cases pre with
    | nil =>
        have hst : (shapeDFA M).step s (Sum.inl (Sum.inl (Sum.inr (q, γ)))) =
            if q = M.qAcc then .deltaAcc else .deltaHead := by
          rcases hs with rfl | rfl <;> rfl
        simp only [List.map_nil, RS59DFA.evalFrom, hst]
        by_cases hq : q = M.qAcc
        · simp only [hq, ↓reduceIte]
          exact heval_nil_delta .deltaAcc suf (Or.inr (Or.inr rfl))
        · simp only [hq, ↓reduceIte]
          exact heval_nil_delta .deltaHead suf (Or.inr (Or.inl rfl))
    | cons g pre' =>
        have h1 : (shapeDFA M).step s (Sum.inl (Sum.inl (Sum.inl g))) = .deltaNoHead := by
          rcases hs with rfl | rfl <;> rfl
        simp only [List.map_cons, RS59DFA.evalFrom, h1]
        rw [heval_nil_delta .deltaNoHead pre' (Or.inl rfl)]
        change (shapeDFA M).evalFrom (if q = M.qAcc then .deltaAcc else .deltaHead) _ = _
        by_cases hq : q = M.qAcc
        · simp only [hq, ↓reduceIte]
          exact heval_nil_delta .deltaAcc suf (Or.inr (Or.inr rfl))
        · simp only [hq, ↓reduceIte]
          exact heval_nil_delta .deltaHead suf (Or.inr (Or.inl rfl))
  have heval_cfg_prime : ∀ (s : ShapeState) (c : List (Delta Q Γ)),
      (s = .firstHead ∨ s = .deltaHead ∨ s = .deltaAcc) → IsConfig c →
      (shapeDFA M).evalFrom s (c.reverse.map fun x => Sum.inl (Sum.inr x)) =
        if IsAccConfig M c then .primeAcc else .primeHead := by
    intro s c hs hc
    obtain ⟨pre, suf, q, γ, hrev⟩ := isConfig_reverse hc
    have hacc_iff : IsAccConfig M c ↔ q = M.qAcc := by
      constructor
      · intro hacc
        obtain ⟨_, _, _, heq⟩ := isAccConfig_reverse hacc
        rw [hrev] at heq
        exact (config_decomp_unique heq).2.1
      · rintro rfl
        have h1 : IsAccConfig M c.reverse := ⟨pre, suf, γ, hrev⟩
        simpa using isAccConfig_reverse h1
    rw [hrev]
    have hmap : (pre.map Sum.inl ++ [Sum.inr (q, γ)] ++ suf.map Sum.inl).map
        (fun x => Sum.inl (Sum.inr x) : Delta Q Γ → TraceSym Q Γ) =
        pre.map (fun g => Sum.inl (Sum.inr (Sum.inl g))) ++
        [Sum.inl (Sum.inr (Sum.inr (q, γ)))] ++
        suf.map (fun g => Sum.inl (Sum.inr (Sum.inl g))) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    cases pre with
    | nil =>
        have hst : (shapeDFA M).step s (Sum.inl (Sum.inr (Sum.inr (q, γ)))) =
            if q = M.qAcc then .primeAcc else .primeHead := by
          rcases hs with rfl | rfl | rfl <;> rfl
        simp only [List.map_nil, RS59DFA.evalFrom, hst]
        by_cases hq : q = M.qAcc
        · simp only [hq, ↓reduceIte, hacc_iff]
          exact heval_nil_prime .primeAcc suf (Or.inr (Or.inr rfl))
        · simp only [hq, ↓reduceIte, hacc_iff]
          exact heval_nil_prime .primeHead suf (Or.inr (Or.inl rfl))
    | cons g pre' =>
        have h1 : (shapeDFA M).step s (Sum.inl (Sum.inr (Sum.inl g))) = .primeNoHead := by
          rcases hs with rfl | rfl | rfl <;> rfl
        simp only [List.map_cons, RS59DFA.evalFrom, h1]
        rw [heval_nil_prime .primeNoHead pre' (Or.inl rfl)]
        change (shapeDFA M).evalFrom (if q = M.qAcc then .primeAcc else .primeHead) _ = _
        by_cases hq : q = M.qAcc
        · simp only [hq, ↓reduceIte, hacc_iff]
          exact heval_nil_prime .primeAcc suf (Or.inr (Or.inr rfl))
        · simp only [hq, ↓reduceIte, hacc_iff]
          exact heval_nil_prime .primeHead suf (Or.inr (Or.inl rfl))
  -- Prove by induction on `cs` that `eval (encodeTraceBlocks cs [])` lands in the matching `*Head`/`*Acc` state.
  have heval_cs : ∀ (cs : List (List (Delta Q Γ))) (hvalid : ValidConfigPref M cs),
      (shapeDFA M).eval (encodeTraceBlocks cs []) =
        if cs.length = 1 then .firstHead
        else if cs.length % 2 = 0 then
          if IsAccConfig M (cs[cs.length - 1]'(by have := hvalid.1; omega))
            then .primeAcc else .primeHead
        else
          if IsAccConfig M (cs[cs.length - 1]'(by have := hvalid.1; omega))
            then .deltaAcc else .deltaHead := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil => intro h; have := h.1; simp at this
    | append_singleton cs c ih =>
        intro hvalid
        cases cs with
        | nil =>
            obtain ⟨_, ⟨k, hk, h0⟩, _⟩ := hvalid
            simp only [List.nil_append, List.getElem_singleton] at h0
            subst h0
            simp only [List.nil_append, List.length_singleton, ↓reduceIte]
            have hblanks : ∀ m, (shapeDFA M).evalFrom .firstHead
                ((List.replicate m (Sum.inl M.blank : Delta Q Γ)).map
                  fun x => Sum.inl (Sum.inl x)) = .firstHead := by
              intro m
              induction m with
              | zero => rfl
              | succ m ihm =>
                  simp only [List.replicate_succ, List.map_cons, RS59DFA.evalFrom]
                  have hst : (shapeDFA M).step .firstHead (Sum.inl (Sum.inl (Sum.inl M.blank))) =
                      .firstHead := by simp [shapeDFA, shapeStep]
                  rw [hst]; exact ihm
            simp only [encodeTraceBlocks, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.map_nil, encodeConfigStep, Nat.zero_mod,
              ↓reduceIte, initConfig, List.map_cons, RS59DFA.eval, RS59DFA.evalFrom]
            change (shapeDFA M).evalFrom
              ((shapeDFA M).step .start (Sum.inl (Sum.inl (Sum.inr (M.q₀, M.blank))))) _ = _
            have hst0 : (shapeDFA M).step .start
                (Sum.inl (Sum.inl (Sum.inr (M.q₀, M.blank)))) = .firstHead := by
              simp [shapeDFA, shapeStep]
            rw [hst0]
            exact hblanks (k - 1)
        | cons c₀ cs' =>
            let csFull := c₀ :: cs'
            have hpref : ValidConfigPref M csFull := by
              rcases hvalid with ⟨_, ⟨k, hk, h0⟩, hall⟩
              refine ⟨by simp [csFull], ⟨k, hk, ?_⟩, fun i hi => ?_⟩
              · rw [List.getElem_append_left (by simp)] at h0; exact h0
              · have := hall i (by simp [csFull] at hi ⊢; omega)
                rwa [List.getElem_append_left hi] at this
            have hcCfg : IsConfig c := by
              have := hvalid.2.2 csFull.length (by simp [csFull])
              simpa [csFull] using this
            have hih := ih hpref
            rw [encodeTraceBlocks_append_one]
            simp only [RS59DFA.eval, RS59DFA.evalFrom_append]
            change (shapeDFA M).evalFrom ((shapeDFA M).eval (encodeTraceBlocks csFull []))
              (encodeConfigStep csFull.length c) = _
            rw [hih]
            have hne1 : ((c₀ :: cs') ++ [c]).length ≠ 1 := by simp
            simp only [hne1, ↓reduceIte]
            have hlast : ((c₀ :: cs') ++ [c])[((c₀ :: cs') ++ [c]).length - 1]'(by simp) = c := by
              simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
                List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
            rw [hlast]
            by_cases hodd : csFull.length % 2 = 1
            · have hev : ((c₀ :: cs') ++ [c]).length % 2 = 0 := by simp [csFull] at hodd ⊢; omega
              simp only [hev, ↓reduceIte, encodeConfigStep, hodd, show (1 : ℕ) ≠ 0 by omega]
              have hs : (shapeDFA M).eval (encodeTraceBlocks csFull []) = ShapeState.firstHead ∨
                  (shapeDFA M).eval (encodeTraceBlocks csFull []) = ShapeState.deltaHead ∨
                  (shapeDFA M).eval (encodeTraceBlocks csFull []) = ShapeState.deltaAcc := by
                rw [hih]
                split_ifs with h1 h2
                · exact Or.inl rfl
                · dsimp only [csFull] at hodd; omega
                · dsimp only [csFull] at hodd; omega
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)
              rw [← hih]
              exact heval_cfg_prime _ c hs hcCfg
            · have hev : csFull.length % 2 = 0 := by omega
              have hodd2 : ¬ ((c₀ :: cs') ++ [c]).length % 2 = 0 := by
                simp [csFull] at hev ⊢; omega
              simp only [hodd2, ↓reduceIte, encodeConfigStep, hev]
              have hs : (shapeDFA M).eval (encodeTraceBlocks csFull []) = ShapeState.primeHead ∨
                  (shapeDFA M).eval (encodeTraceBlocks csFull []) = ShapeState.primeAcc := by
                rw [hih]
                split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl |
                  (dsimp only [csFull] at hev; omega)
              rw [← hih]
              exact heval_cfg_delta _ c hs hcCfg
  obtain ⟨cs, b, hlen, hcs, haccLast, hb, rfl⟩ := h
  have hbits : ∀ (s : ShapeState) (bs : List Bool),
      (s = .deltaAcc ∨ s = .primeAcc) → 1 ≤ bs.length →
      (shapeDFA M).evalFrom s (bs.map Sum.inr) = .bits := by
    intro s bs hs hbs
    cases bs with
    | nil => simp at hbs
    | cons bit bs' =>
        have h1 : (shapeDFA M).step s (Sum.inr bit) = .bits := by
          rcases hs with rfl | rfl <;> rfl
        simp only [List.map_cons, RS59DFA.evalFrom, h1]
        clear h1 hs hbs
        induction bs' with
        | nil => rfl
        | cons _ rest ih => exact ih
  have hsplit : encodeTraceBlocks cs b = encodeTraceBlocks cs [] ++ b.map Sum.inr := by
    simp [encodeTraceBlocks]
  rw [hsplit]
  simp only [RS59DFA.eval, RS59DFA.evalFrom_append]
  change (shapeDFA M).evalFrom ((shapeDFA M).eval (encodeTraceBlocks cs [])) (b.map Sum.inr) = .bits
  rw [heval_cs cs hcs]
  have hne1 : cs.length ≠ 1 := by omega
  simp only [hne1, ↓reduceIte]
  by_cases hev : cs.length % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun hnot => absurd hev hnot),
      ite_eq_left_iff.mpr (fun hnot => absurd haccLast hnot)]
    exact hbits .primeAcc b (Or.inr rfl) hb
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hev),
      ite_eq_left_iff.mpr (fun hnot => absurd haccLast hnot)]
    exact hbits .deltaAcc b (Or.inl rfl) hb

/-- The complement of `GoodShape M` (Errors 1–5 combined) is regular, hence a one-counter
language. -/
theorem goodShape_compl_isOCALang {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : DetLBA Q Γ) :
    IsOCALang (GoodShape M)ᶜ := by
  apply isRegular_isOCALang
  let D : RS59DFA ShapeState (TraceSym Q Γ) := {
    start := (shapeDFA M).start
    step := (shapeDFA M).step
    accept := fun s => !((shapeDFA M).accept s)
  }
  refine ⟨ShapeState, inferInstance, rs59ToMathlibDFA D, ?_⟩
  ext w
  rw [rs59ToMathlibDFA_accepts]
  have hev : ∀ s u, D.evalFrom s u = (shapeDFA M).evalFrom s u := by
    intro s u
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => exact ih _
  change (!decide ((D.eval w) = .bits)) = true ↔ ¬ GoodShape M w
  rw [show D.eval w = (shapeDFA M).eval w from hev .start w]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_congr ⟨fun h => by
    have hinv := shapeDFA_eval_inv M w
    rw [h] at hinv; exact hinv, shapeDFA_accepts_of_goodShape M⟩

/-- Maximal block pair predicate: `w` contains a maximal `isA`-block `u` immediately followed by
a maximal `isB`-block `v` satisfying `R u v`. -/
def HasMaximalBlockPair {α : Type} (isA isB : α → Bool) (R : List α → List α → Prop)
    (w : List α) : Prop :=
  ∃ pre u v suf : List α,
    w = pre ++ u ++ v ++ suf ∧
    1 ≤ u.length ∧ (∀ x ∈ u, isA x = true) ∧
    (∀ x, pre.getLast? = some x → isA x = false) ∧
    1 ≤ v.length ∧ (∀ x ∈ v, isB x = true) ∧
    (∀ x, suf.head? = some x → isB x = false) ∧
    R u v

/-- States for the generic block-length mismatch one-counter automaton (Errors 6 & 7). -/
inductive LenErrState : Type
  -- Skipping prefix at counter `0`, remembering whether previous symbol satisfied `isA`.
  | skip (prevIsA : Bool)
  -- Reading maximal `isA`-block while incrementing counter.
  | countA
  -- Matching `isB`-block (even count when `double = true`).
  | matchEven
  -- Matching `isB`-block (odd count when `double = true`).
  | matchOdd
  -- `|v| > mult * |u|`: skip to EOF at counter `0` and accept.
  | tooLong
  -- `|v| < mult * |u|` at EOF: drain counter to `0` without reading input and accept.
  | drainEOF
  -- `|v| < mult * |u|` before non-`isB` symbol: drain counter to `0`, skip to EOF, accept.
  | drainSkip
  deriving DecidableEq, Repr

/-- `Fintype` instance on `LenErrState`. -/
instance lenErrStateFintype : Fintype LenErrState :=
  Fintype.ofList
    [.skip false, .skip true, .countA, .matchEven, .matchOdd, .tooLong, .drainEOF, .drainSkip]
    (by intro x; cases x with | skip b => cases b <;> simp | _ => simp)

/-- Generic 1-counter automaton catching any maximal `isA`-block `u` immediately followed by a
maximal `isB`-block `v` with `(if double then 2 * |u| else |u|) ≠ |v|` (Errors 6 & 7). -/
noncomputable def lenMismatchOCA {α : Type} [Fintype α]
    (isA isB : α → Bool) (double : Bool) : OCA LenErrState α where
  start := .skip false
  accept := fun s => decide (s = .tooLong ∨ s = .drainEOF ∨ s = .drainSkip)
  rules :=
    let as : List α := Finset.univ.toList
    -- Prefix skip and entry into `countA` at a maximal `isA`-block start.
    (as.flatMap fun a =>
      [{ src := .skip false, onPos := false, sym := some a, op := .stay, dst := .skip (isA a) },
       { src := .skip true, onPos := false, sym := some a, op := .stay, dst := .skip (isA a) }] ++
      (if isA a = true then
        [{ src := .skip false, onPos := false, sym := some a, op := .inc, dst := .countA },
         { src := .countA, onPos := true, sym := some a, op := .inc, dst := .countA }]
      else []) ++
      (if isB a = true then
        (if double then
          [{ src := .countA, onPos := true, sym := some a, op := .stay, dst := .matchOdd },
           { src := .matchEven, onPos := true, sym := some a, op := .stay, dst := .matchOdd },
           { src := .matchEven, onPos := false, sym := some a, op := .stay, dst := .tooLong },
           { src := .matchOdd, onPos := true, sym := some a, op := .dec, dst := .matchEven }]
        else
          [{ src := .countA, onPos := true, sym := some a, op := .dec, dst := .matchEven },
           { src := .matchEven, onPos := true, sym := some a, op := .dec, dst := .matchEven },
           { src := .matchEven, onPos := false, sym := some a, op := .stay, dst := .tooLong }])
      else
        [{ src := .matchEven, onPos := true, sym := some a, op := .stay, dst := .drainSkip },
         { src := .matchOdd, onPos := true, sym := some a, op := .stay, dst := .drainSkip }]) ++
      [{ src := .tooLong, onPos := false, sym := some a, op := .stay, dst := .tooLong },
       { src := .drainSkip, onPos := false, sym := some a, op := .stay, dst := .drainSkip }]) ++
    -- `ε`-exits at EOF (`drainEOF`) and counter draining.
    [{ src := .matchEven, onPos := true, sym := none, op := .stay, dst := .drainEOF },
     { src := .matchOdd, onPos := true, sym := none, op := .stay, dst := .drainEOF },
     { src := .drainEOF, onPos := true, sym := none, op := .dec, dst := .drainEOF },
     { src := .drainSkip, onPos := true, sym := none, op := .dec, dst := .drainSkip }]

/-- Helper: `takeWhile p (a :: l)` when `p a = true`. -/
theorem takeWhile_cons_of_true {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    (a :: l).takeWhile p = a :: l.takeWhile p := by simp [h]

/-- Helper: `dropWhile p (a :: l)` when `p a = true`. -/
theorem dropWhile_cons_of_true {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    (a :: l).dropWhile p = l.dropWhile p := by simp [h]

/-- Helper: `takeWhile p (a :: l) = []` when `p a = false`. -/
theorem takeWhile_cons_of_false {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = false) :
    (a :: l).takeWhile p = [] := by simp [h]

/-- Helper: `dropWhile p (a :: l) = a :: l` when `p a = false`. -/
theorem dropWhile_cons_of_false {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = false) :
    (a :: l).dropWhile p = a :: l := by simp [h]

/-- Helper: every element of `l.takeWhile p` satisfies `p`. -/
theorem mem_takeWhile_true {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      cases h : p a with
      | true =>
          rw [takeWhile_cons_of_true h, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact h
          · exact ih hx'
      | false =>
          rw [takeWhile_cons_of_false h] at hx
          simp at hx

/-- Helper: `head?` of `dropWhile p l` fails `p`. -/
theorem head?_dropWhile_false {α : Type} (p : α → Bool) (l : List α) {x : α}
    (hx : (l.dropWhile p).head? = some x) : p x = false := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      cases h : p a with
      | true => rw [dropWhile_cons_of_true h] at hx; exact ih hx
      | false => rw [dropWhile_cons_of_false h] at hx; simp at hx; subst hx; exact h

/-- Helper unpacking the consumed word from a symbol-consuming `OCAStep`. -/
theorem ocaStep_elim_some {Q α : Type} {r : OCARule Q α}
    {w : List α} {a : α} (hr : r.sym = some a)
    (hs : (r.sym = none ∧ w = []) ∨ (∃ b, r.sym = some b ∧ w = [b])) : w = [a] := by
  rcases hs with ⟨h0, _⟩ | ⟨b, hb, hw⟩
  · rw [hr] at h0; cases h0
  · rw [hr] at hb; cases hb; exact hw

/-- Single-step `OCAReach` builder for `.stay` at counter `0`. -/
theorem ocaReach_stay0 {Q α : Type} {A : OCA Q α} (q₁ q₂ : Q) (a : α)
    (hr : OCARule.mk q₁ false (some a) .stay q₂ ∈ A.rules) : OCAReach A q₁ 0 [a] q₂ 0 :=
  OCAReach.single ⟨_, hr, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
    Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨a, rfl, rfl⟩⟩

/-- Single-step `OCAReach` builder for `.stay` at counter `c ≥ 1`. -/
theorem ocaReach_stayPos {Q α : Type} {A : OCA Q α} (q₁ q₂ : Q) {c : ℕ} (a : α)
    (hc : 1 ≤ c) (hr : OCARule.mk q₁ true (some a) .stay q₂ ∈ A.rules) : OCAReach A q₁ c [a] q₂ c :=
  OCAReach.single ⟨_, hr, rfl, rfl, Or.inr ⟨rfl, hc⟩,
    Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨a, rfl, rfl⟩⟩

/-- Single-step `OCAReach` builder for `.inc` from counter `0`. -/
theorem ocaReach_inc0 {Q α : Type} {A : OCA Q α} (q₁ q₂ : Q) (a : α)
    (hr : OCARule.mk q₁ false (some a) .inc q₂ ∈ A.rules) : OCAReach A q₁ 0 [a] q₂ 1 :=
  OCAReach.single ⟨_, hr, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨a, rfl, rfl⟩⟩

/-- Single-step `OCAReach` builder for `.inc` from counter `c ≥ 1`. -/
theorem ocaReach_incPos {Q α : Type} {A : OCA Q α} (q₁ q₂ : Q) {c : ℕ} (a : α)
    (hc : 1 ≤ c) (hr : OCARule.mk q₁ true (some a) .inc q₂ ∈ A.rules) :
    OCAReach A q₁ c [a] q₂ (c + 1) :=
  OCAReach.single ⟨_, hr, rfl, rfl, Or.inr ⟨rfl, hc⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨a, rfl, rfl⟩⟩

/-- Single-step `OCAReach` builder for `.dec` from counter `c ≥ 1`. -/
theorem ocaReach_dec {Q α : Type} {A : OCA Q α} (q₁ q₂ : Q) {c : ℕ} (a : α)
    (hc : 1 ≤ c) (hr : OCARule.mk q₁ true (some a) .dec q₂ ∈ A.rules) :
    OCAReach A q₁ c [a] q₂ (c - 1) :=
  OCAReach.single ⟨_, hr, rfl, rfl, Or.inr ⟨rfl, hc⟩,
    Or.inr (Or.inr ⟨rfl, by omega⟩), Or.inr ⟨a, rfl, rfl⟩⟩

/-- Exact characterization of `(lenMismatchOCA isA isB double).lang` (Errors 6 & 7). -/
theorem lenMismatchOCA_lang {α : Type} [Fintype α]
    (isA isB : α → Bool) (hdisj : ∀ x, isB x = true → isA x = false) (double : Bool) :
    (lenMismatchOCA isA isB double).lang =
      HasMaximalBlockPair isA isB
        (fun u v => (if double then 2 * u.length else u.length) ≠ v.length) := by
  let A := lenMismatchOCA isA isB double
  let mult : ℕ → ℕ := fun n => if double then 2 * n else n
  have hmem : ∀ a : α, a ∈ (Finset.univ : Finset α).toList :=
    fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have ruleA : ∀ {r : OCARule LenErrState α} (a : α),
      r ∈ ([OCARule.mk (.skip false) false (some a) .stay (.skip (isA a)),
            OCARule.mk (.skip true) false (some a) .stay (.skip (isA a))] ++
           (if isA a = true then [OCARule.mk (.skip false) false (some a) .inc .countA,
              OCARule.mk .countA true (some a) .inc .countA] else []) ++
           (if isB a = true then
              (if double then
                [OCARule.mk .countA true (some a) .stay .matchOdd,
                 OCARule.mk .matchEven true (some a) .stay .matchOdd,
                 OCARule.mk .matchEven false (some a) .stay .tooLong,
                 OCARule.mk .matchOdd true (some a) .dec .matchEven]
              else
                [OCARule.mk .countA true (some a) .dec .matchEven,
                 OCARule.mk .matchEven true (some a) .dec .matchEven,
                 OCARule.mk .matchEven false (some a) .stay .tooLong])
            else
              [OCARule.mk .matchEven true (some a) .stay .drainSkip,
               OCARule.mk .matchOdd true (some a) .stay .drainSkip]) ++
           [OCARule.mk .tooLong false (some a) .stay .tooLong,
            OCARule.mk .drainSkip false (some a) .stay .drainSkip]) →
      r ∈ A.rules := fun a hr => List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, hmem a, hr⟩)
  have hsound : ∀ {k q₁ c₁ w q₂ c₂}, OCAReachFloor A 0 k q₁ c₁ w q₂ c₂ →
      A.accept q₂ = true → c₂ = 0 →
      match q₁ with
      | .drainEOF => w = []
      | .drainSkip | .tooLong => True
      | .matchEven => (w.takeWhile isB).length ≠ mult c₁
      | .matchOdd => 1 ≤ c₁ ∧ (w.takeWhile isB).length + 1 ≠ 2 * c₁
      | .countA => 1 ≤ c₁ ∧ 1 ≤ ((w.dropWhile isA).takeWhile isB).length ∧
          ((w.dropWhile isA).takeWhile isB).length ≠ mult (c₁ + (w.takeWhile isA).length)
      | .skip prev => c₁ = 0 ∧ ∃ pre u v suf, w = pre ++ u ++ v ++ suf ∧
          1 ≤ u.length ∧ (∀ x ∈ u, isA x = true) ∧ (∀ x, pre.getLast? = some x → isA x = false) ∧
          (pre = [] → prev = false) ∧ 1 ≤ v.length ∧ (∀ x ∈ v, isB x = true) ∧
          (∀ x, suf.head? = some x → isB x = false) ∧ mult u.length ≠ v.length := by
    intro k q₁ c₁ w q₂ c₂ hrun hacc hc₂
    induction hrun with
    | @refl q c _ => subst hc₂; cases q <;> simp [A, lenMismatchOCA] at hacc ⊢
    | @step k' q₁ q₂' q₃ c₁ c₂' c₃ w₁ w₂ _ hs _ ih =>
        have hih := ih hacc hc₂
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        have getNil : r.sym = none → w₁ = [] := fun h0 => by
          rcases hsym with ⟨_, hw⟩ | ⟨_, hb, _⟩ <;> first | exact hw | (rw [h0] at hb; cases hb)
        have getPos : r.onPos = true → 1 ≤ c₁ := fun h1 => by
          rcases hguard with ⟨h0, _⟩ | ⟨_, hc⟩ <;> first | exact hc | (rw [h1] at h0; cases h0)
        have getZero : r.onPos = false → c₁ = 0 := fun h0 => by
          rcases hguard with ⟨_, hc⟩ | ⟨h1, _⟩ <;> first | exact hc | (rw [h0] at h1; cases h1)
        have getInc : r.op = .inc → c₂' = c₁ + 1 := fun hi => by
          rcases hop with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | (rw [hi] at h; cases h)
        have getStay : r.op = .stay → c₂' = c₁ := fun hs' => by
          rcases hop with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | (rw [hs'] at h; cases h)
        have getDec : r.op = .dec → c₁ = c₂' + 1 := fun hd => by
          rcases hop with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | (rw [hd] at h; cases h)
        simp only [A, lenMismatchOCA, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with ⟨a, _, (((rfl | rfl) | hA) | hB) | (rfl | rfl)⟩ | (rfl | rfl | rfl | rfl)
        · dsimp only at hsrc hdst; subst hsrc; subst hdst
          rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
          obtain ⟨_, pre, u, v, suf, hw2, hu1, huA, hpreLast, hpreNil, hv1, hvB, hsuf, hne⟩ := hih
          refine ⟨rfl, a :: pre, u, v, suf, by simp [hw2], hu1, huA, ?_, by simp, hv1, hvB, hsuf, hne⟩
          intro x hx; cases pre with
          | nil => simp at hx; subst hx; exact hpreNil rfl
          | cons b pre' => rw [List.getLast?_cons_cons] at hx; exact hpreLast x hx
        · dsimp only at hsrc hdst; subst hsrc; subst hdst
          rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
          obtain ⟨_, pre, u, v, suf, hw2, hu1, huA, hpreLast, hpreNil, hv1, hvB, hsuf, hne⟩ := hih
          refine ⟨rfl, a :: pre, u, v, suf, by simp [hw2], hu1, huA, ?_, by simp, hv1, hvB, hsuf, hne⟩
          intro x hx; cases pre with
          | nil => simp at hx; subst hx; exact hpreNil rfl
          | cons b pre' => rw [List.getLast?_cons_cons] at hx; exact hpreLast x hx
        · split_ifs at hA with haA
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
            rcases hA with rfl | rfl
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              rw [ocaStep_elim_some rfl hsym, getZero rfl, getInc rfl] at *
              obtain ⟨_, hv1, hne⟩ := hih
              refine ⟨rfl, [], a :: w₂.takeWhile isA, (w₂.dropWhile isA).takeWhile isB,
                (w₂.dropWhile isA).dropWhile isB,
                by simp [List.append_assoc, List.takeWhile_append_dropWhile], by simp, ?_,
                by simp, fun _ => rfl, hv1, fun x hx => mem_takeWhile_true hx,
                fun x hx => head?_dropWhile_false isB _ hx, by simpa [Nat.add_comm] using hne.symm⟩
              intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact haA
              · exact mem_takeWhile_true hx'
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getInc rfl] at *
              obtain ⟨_, hv1, hne⟩ := hih
              refine ⟨hc1, by simpa [dropWhile_cons_of_true haA] using hv1, ?_⟩
              simp only [List.singleton_append, takeWhile_cons_of_true haA,
                dropWhile_cons_of_true haA, List.length_cons]
              simpa [Nat.add_assoc, Nat.add_comm 1] using hne
          · simp at hA
        · split_ifs at hB with haB hdb
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            have haNA := hdisj a haB
            rcases hB with rfl | rfl | rfl | rfl
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getStay rfl] at *
              refine ⟨hc1, by simp [dropWhile_cons_of_false haNA, takeWhile_cons_of_true haB], ?_⟩
              simpa [takeWhile_cons_of_false haNA, dropWhile_cons_of_false haNA,
                takeWhile_cons_of_true haB, mult, hdb] using hih.2
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getStay rfl] at *
              simpa [takeWhile_cons_of_true haB, mult, hdb] using hih.2
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              rw [ocaStep_elim_some rfl hsym, getZero rfl] at *
              simp [takeWhile_cons_of_true haB, mult, hdb]
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; have hdec := getDec rfl; rw [ocaStep_elim_some rfl hsym] at *
              refine ⟨hc1, ?_⟩; simp only [mult, hdb, ↓reduceIte] at hih
              simp only [List.singleton_append, takeWhile_cons_of_true haB, List.length_cons]; omega
          · have hdbf : double = false := Bool.eq_false_iff.mpr hdb
            have haNA := hdisj a haB
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl | rfl
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; have hdec := getDec rfl; rw [ocaStep_elim_some rfl hsym] at *
              refine ⟨hc1, by simp [dropWhile_cons_of_false haNA, takeWhile_cons_of_true haB], ?_⟩
              simp only [mult, hdbf, Bool.false_eq_true, ↓reduceIte] at hih ⊢
              simp only [List.singleton_append, takeWhile_cons_of_false haNA,
                dropWhile_cons_of_false haNA, takeWhile_cons_of_true haB, List.length_nil,
                Nat.add_zero, List.length_cons]; omega
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; have hdec := getDec rfl; rw [ocaStep_elim_some rfl hsym] at *
              simp only [mult, hdbf, Bool.false_eq_true, ↓reduceIte] at hih ⊢
              simp only [List.singleton_append, takeWhile_cons_of_true haB, List.length_cons]; omega
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              rw [ocaStep_elim_some rfl hsym, getZero rfl] at *
              simp [takeWhile_cons_of_true haB, mult, hdbf]
          · have haNB : isB a = false := Bool.eq_false_iff.mpr haB
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym]
              simp only [List.singleton_append, takeWhile_cons_of_false haNB, List.length_nil, mult]
              split_ifs <;> omega
            · dsimp only at hsrc hdst; subst hsrc; subst hdst
              have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym]
              refine ⟨hc1, ?_⟩
              simp only [List.singleton_append, takeWhile_cons_of_false haNB, List.length_nil]; omega
        · dsimp only at hsrc; subst hsrc; trivial
        · dsimp only at hsrc; subst hsrc; trivial
        · dsimp only at hsrc hdst; subst hsrc; subst hdst
          have hc1 := getPos rfl; dsimp only at hih; rw [getNil rfl, hih]
          simp only [List.nil_append, List.takeWhile_nil, List.length_nil, mult]; split_ifs <;> omega
        · dsimp only at hsrc hdst; subst hsrc; subst hdst
          have hc1 := getPos rfl; dsimp only at hih; rw [getNil rfl, hih]; exact ⟨hc1, by simp; omega⟩
        · dsimp only at hsrc hdst; subst hsrc; subst hdst; dsimp only at hih; rw [getNil rfl, hih]; rfl
        · rw [← hsrc]; trivial
  have hskip : ∀ (pre : List α) (prev : Bool),
      OCAReach A (.skip prev) 0 pre
        (.skip (match pre.getLast? with | none => prev | some x => isA x)) 0 := by
    intro pre; induction pre with
    | nil => intro prev; exact OCAReach.refl _ 0
    | cons a rest ih =>
        intro prev
        have h1 := (ocaReach_stay0 (.skip prev) (.skip (isA a)) a
          (ruleA a (by cases prev <;> simp))).trans (ih (isA a))
        cases rest with
        | nil => simpa using h1
        | cons b rest' =>
            cases hg : (b :: rest').getLast? with
            | none => simp at hg
            | some x => rw [hg] at h1; simpa [List.getLast?_cons_cons, hg] using h1
  have hcount : ∀ (u : List α) (c : ℕ), 1 ≤ c → (∀ x ∈ u, isA x = true) →
      OCAReach A .countA c u .countA (c + u.length) := by
    intro u; induction u with
    | nil => intro c _ _; simpa using OCAReach.refl (A := A) LenErrState.countA c
    | cons a u ih =>
        intro c hc hu
        have hst := ocaReach_incPos .countA .countA a hc (ruleA a (by simp [hu a List.mem_cons_self]))
        simpa [Nat.add_assoc, Nat.add_comm 1] using
          hst.trans (ih (c + 1) (by omega) fun x hx => hu x (List.mem_cons_of_mem a hx))
  have hdrainEOF : ∀ c : ℕ, OCAReach A .drainEOF c [] .drainEOF 0 := by
    intro c; induction c with
    | zero => exact OCAReach.refl _ 0
    | succ c ih =>
        have hst : OCAReach A .drainEOF (c + 1) [] .drainEOF c :=
          OCAReach.single ⟨OCARule.mk .drainEOF true none .dec .drainEOF,
            by simp [A, lenMismatchOCA], rfl, rfl, Or.inr ⟨rfl, by omega⟩,
            Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
        simpa using hst.trans ih
  have hdrainSkip : ∀ (c : ℕ) (w : List α), OCAReach A .drainSkip c w .drainSkip 0 := by
    intro c w
    have h0 : ∀ m, OCAReach A .drainSkip m [] .drainSkip 0 := by
      intro m; induction m with
      | zero => exact OCAReach.refl _ 0
      | succ m ih =>
          have hst : OCAReach A .drainSkip (m + 1) [] .drainSkip m :=
            OCAReach.single ⟨OCARule.mk .drainSkip true none .dec .drainSkip,
              by simp [A, lenMismatchOCA], rfl, rfl, Or.inr ⟨rfl, by omega⟩,
              Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
          simpa using hst.trans ih
    have h1 : ∀ u : List α, OCAReach A .drainSkip 0 u .drainSkip 0 := by
      intro u; induction u with
      | nil => exact OCAReach.refl _ 0
      | cons a u ih => exact (ocaReach_stay0 .drainSkip .drainSkip a (ruleA a (by simp))).trans ih
    simpa using (h0 c).trans (h1 w)
  have htooLong : ∀ w : List α, OCAReach A .tooLong 0 w .tooLong 0 := by
    intro w; induction w with
    | nil => exact OCAReach.refl _ 0
    | cons a w ih => exact (ocaReach_stay0 .tooLong .tooLong a (ruleA a (by simp))).trans ih
  have hmatchSingle : ∀ (v : List α) (c : ℕ), double = false → (∀ x ∈ v, isB x = true) →
      v.length ≤ c → OCAReach A .matchEven c v .matchEven (c - v.length) := by
    intro v; induction v with
    | nil => intro c _ _ _; simpa using OCAReach.refl _ c
    | cons b v ih =>
        intro c hdb hv hle
        have hst := ocaReach_dec .matchEven .matchEven (c := c) b (by simp at hle; omega)
          (ruleA b (by simp [hv b List.mem_cons_self, hdb]))
        have hrest := ih (c - 1) hdb (fun x hx => hv x (List.mem_cons_of_mem b hx))
          (by simp at hle; omega)
        simpa [Nat.sub_sub, Nat.add_comm 1] using hst.trans hrest
  have hmatchDouble : ∀ (v : List α) (c : ℕ), double = true → (∀ x ∈ v, isB x = true) →
      v.length ≤ 2 * c →
      OCAReach A .matchEven c v (if v.length % 2 = 0 then .matchEven else .matchOdd)
        (c - v.length / 2) := by
    intro v; generalize hn : v.length = n
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
        intro c hdb hv hle
        cases v with
        | nil => subst hn; simpa using OCAReach.refl (A := A) LenErrState.matchEven c
        | cons b₁ v' =>
            cases v' with
            | nil =>
                subst hn
                simpa using ocaReach_stayPos .matchEven .matchOdd b₁ (by simp at hle; omega)
                  (ruleA b₁ (by simp [hv b₁ List.mem_cons_self, hdb]))
            | cons b₂ v'' =>
                subst hn
                have hc1 : 1 ≤ c := by simp at hle; omega
                have hst1 := ocaReach_stayPos .matchEven .matchOdd b₁ hc1
                  (ruleA b₁ (by simp [hv b₁ List.mem_cons_self, hdb]))
                have hst2 := ocaReach_dec .matchOdd .matchEven b₂ hc1
                  (ruleA b₂ (by simp [hv b₂ (List.mem_cons_of_mem _ List.mem_cons_self), hdb]))
                have hrest := ih v''.length (by simp; omega) v'' rfl (c - 1) hdb
                  (fun x hx => hv x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                  (by simp at hle; omega)
                rw [show (b₁ :: b₂ :: v'').length % 2 = v''.length % 2 by simp; omega,
                    show c - (b₁ :: b₂ :: v'').length / 2 = c - 1 - v''.length / 2 by simp; omega]
                simpa using (hst1.trans hst2).trans hrest
  ext w; constructor
  · rintro ⟨q, hacc, k, hrun⟩
    obtain ⟨_, pre, u, v, suf, hw, hu1, huA, hpre, _, hv1, hvB, hsuf, hne⟩ := hsound hrun hacc rfl
    exact ⟨pre, u, v, suf, hw, hu1, huA, hpre, hv1, hvB, hsuf, hne⟩
  · rintro ⟨pre, u, v, suf, rfl, hu1, huA, hpre, hv1, hvB, hsuf, hne⟩
    have hpreRun : OCAReach A (.skip false) 0 pre (.skip false) 0 := by
      have h := hskip pre false
      cases hg : pre.getLast? with
      | none => simpa [hg] using h
      | some x => simpa [hg, hpre x hg] using h
    cases u with
    | nil => simp at hu1
    | cons a₀ u' =>
        have huStep := ocaReach_inc0 (.skip false) .countA a₀
          (ruleA a₀ (by simp [huA a₀ List.mem_cons_self]))
        have huRun : OCAReach A (.skip false) 0 (a₀ :: u') .countA (a₀ :: u').length := by
          simpa [Nat.add_comm] using
            huStep.trans (hcount u' 1 (le_refl 1) fun x hx => huA x (List.mem_cons_of_mem _ hx))
        have hvEnd : ∀ (q : LenErrState) (c : ℕ), (q = .matchEven ∨ q = .matchOdd) → 1 ≤ c →
            ∃ qf, A.accept qf = true ∧ OCAReach A q c suf qf 0 := by
          intro q c hq hc
          cases suf with
          | nil =>
              refine ⟨.drainEOF, by simp [A, lenMismatchOCA], ?_⟩
              have hst : OCAReach A q c [] .drainEOF c :=
                OCAReach.single ⟨OCARule.mk q true none .stay .drainEOF,
                  by rcases hq with rfl | rfl <;> simp [A, lenMismatchOCA],
                  rfl, rfl, Or.inr ⟨rfl, hc⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
              simpa using hst.trans (hdrainEOF c)
          | cons x suf' =>
              refine ⟨.drainSkip, by simp [A, lenMismatchOCA], ?_⟩
              have hst := ocaReach_stayPos q .drainSkip x hc
                (ruleA x (by have hxNB := hsuf x rfl; rcases hq with rfl | rfl <;> simp [hxNB]))
              exact hst.trans (hdrainSkip c suf')
        cases v with
        | nil => simp at hv1
        | cons b₀ v' =>
            have hb0 : isB b₀ = true := hvB b₀ List.mem_cons_self
            let m := (a₀ :: u').length
            have hm1 : 1 ≤ m := by simp [m]
            by_cases hdb : double = true
            · have hstB0 := ocaReach_stayPos .countA .matchOdd b₀ hm1
                (ruleA b₀ (by simp [hb0, hdb]))
              by_cases hlt : (b₀ :: v').length < 2 * m
              · cases v' with
                | nil =>
                    obtain ⟨qf, hacc, hsufRun⟩ := hvEnd .matchOdd m (Or.inr rfl) hm1
                    exact ⟨qf, hacc, by simpa [A, lenMismatchOCA, List.append_assoc] using
                      ((hpreRun.trans huRun).trans hstB0).trans hsufRun⟩
                | cons b₁ v'' =>
                    have hstB1 := ocaReach_dec .matchOdd .matchEven b₁ hm1
                      (ruleA b₁ (by simp [hvB b₁ (List.mem_cons_of_mem _ List.mem_cons_self), hdb]))
                    have hm2 := hmatchDouble v'' (m - 1) hdb
                      (fun x hx => hvB x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                      (by simp at hlt; omega)
                    obtain ⟨qf, hacc, hsufRun⟩ := hvEnd
                      (if v''.length % 2 = 0 then .matchEven else .matchOdd) (m - 1 - v''.length / 2)
                      (by split_ifs <;> simp) (by simp at hlt; omega)
                    refine ⟨qf, hacc, ?_⟩
                    rw [show pre ++ (a₀ :: u') ++ (b₀ :: b₁ :: v'') ++ suf =
                        pre ++ (a₀ :: u') ++ [b₀] ++ [b₁] ++ v'' ++ suf by simp [List.append_assoc]]
                    simpa [A, lenMismatchOCA, List.append_assoc] using
                      ((((hpreRun.trans huRun).trans hstB0).trans hstB1).trans hm2).trans hsufRun
              · have hgt : 2 * m < (b₀ :: v').length := by
                  simp only [hdb, ↓reduceIte] at hne; omega
                cases v' with
                | nil => simp at hgt
                | cons b₁ v'' =>
                    have hstB1 := ocaReach_dec .matchOdd .matchEven b₁ hm1
                      (ruleA b₁ (by simp [hvB b₁ (List.mem_cons_of_mem _ List.mem_cons_self), hdb]))
                    let v₁ := v''.take (2 * (m - 1))
                    let v₂ := v''.drop (2 * (m - 1))
                    have hvsplit : v'' = v₁ ++ v₂ := (List.take_append_drop _ _).symm
                    have hv1len : v₁.length = 2 * (m - 1) :=
                      List.length_take_of_le (by simp at hgt; omega)
                    cases hv2 : v₂ with
                    | nil =>
                        have := congrArg List.length hvsplit
                        simp [hv1len, hv2] at this hgt; omega
                    | cons bX v₂' =>
                        have hbX : isB bX = true := hvB bX (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (by rw [hvsplit, hv2]; simp)))
                        have h1 := hmatchDouble v₁ (m - 1) hdb
                          (fun x hx => hvB x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_of_mem_take hx)))) (le_of_eq hv1len)
                        rw [ite_eq_left_iff.mpr (fun hc => absurd (by omega : v₁.length % 2 = 0) hc),
                            show m - 1 - v₁.length / 2 = 0 by omega] at h1
                        have h2 := ocaReach_stay0 .matchEven .tooLong bX
                          (ruleA bX (by simp [hbX, hdb]))
                        refine ⟨.tooLong, by simp [lenMismatchOCA], ?_⟩
                        rw [show pre ++ (a₀ :: u') ++ (b₀ :: b₁ :: v'') ++ suf =
                            pre ++ (a₀ :: u') ++ [b₀] ++ [b₁] ++ v₁ ++ ([bX] ++ (v₂' ++ suf)) by
                              rw [hvsplit, hv2]; simp [List.append_assoc]]
                        simpa [A, lenMismatchOCA, List.append_assoc] using
                          (((((hpreRun.trans huRun).trans hstB0).trans hstB1).trans h1).trans
                            (h2.trans (htooLong (v₂' ++ suf))))
            · have hdbf : double = false := Bool.eq_false_iff.mpr hdb
              have hstB0 := ocaReach_dec .countA .matchEven b₀ hm1
                (ruleA b₀ (by simp [hb0, hdbf]))
              by_cases hlt : (b₀ :: v').length < m
              · have hvRun := hstB0.trans (hmatchSingle v' (m - 1) hdbf
                  (fun x hx => hvB x (List.mem_cons_of_mem _ hx)) (by simp at hlt; omega))
                obtain ⟨qf, hacc, hsufRun⟩ := hvEnd .matchEven (m - 1 - v'.length)
                  (Or.inl rfl) (by simp at hlt; omega)
                exact ⟨qf, hacc, by simpa [A, lenMismatchOCA, List.append_assoc] using
                  ((hpreRun.trans huRun).trans hvRun).trans hsufRun⟩
              · have hgt : m < (b₀ :: v').length := by
                  simp only [hdbf, Bool.false_eq_true, ↓reduceIte] at hne; omega
                let v₁ := v'.take (m - 1)
                let v₂ := v'.drop (m - 1)
                have hvsplit : v' = v₁ ++ v₂ := (List.take_append_drop _ _).symm
                have hv1len : v₁.length = m - 1 := List.length_take_of_le (by simp at hgt; omega)
                cases hv2 : v₂ with
                | nil =>
                    have := congrArg List.length hvsplit
                    simp [hv1len, hv2] at this hgt; omega
                | cons bX v₂' =>
                    have hbX : isB bX = true := hvB bX (List.mem_cons_of_mem _ (by
                      rw [hvsplit, hv2]; simp))
                    have h1 := hmatchSingle v₁ (m - 1) hdbf
                      (fun x hx => hvB x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
                      (le_of_eq hv1len)
                    rw [hv1len, Nat.sub_self] at h1
                    have h2 := ocaReach_stay0 .matchEven .tooLong bX
                      (ruleA bX (by simp [hbX, hdbf]))
                    refine ⟨.tooLong, by simp [lenMismatchOCA], ?_⟩
                    rw [show pre ++ (a₀ :: u') ++ (b₀ :: v') ++ suf =
                        pre ++ (a₀ :: u') ++ [b₀] ++ v₁ ++ ([bX] ++ (v₂' ++ suf)) by
                          rw [hvsplit, hv2]; simp [List.append_assoc]]
                    simpa [A, lenMismatchOCA, List.append_assoc] using
                      (((hpreRun.trans huRun).trans hstB0).trans h1).trans
                        (h2.trans (htooLong (v₂' ++ suf)))

/-- Trailing bit-suffix non-palindrome predicate (Error 10 of GJL18 Theorem 9). -/
def HasNonPalBitSuffix {Q Γ : Type} (w : List (TraceSym Q Γ)) : Prop :=
  ∃ (pre : List (TraceSym Q Γ)) (u v r : List Bool) (x : Bool),
    w = pre ++ (u ++ [x] ++ v ++ [!x] ++ r).map Sum.inr ∧
    (∀ a, pre.getLast? = some a → isBitSym a = false) ∧
    u.length = r.length

/-- Control states for the 6-state zero-`ε` non-palindrome bit-suffix OCA (Error 10). -/
inductive NonPalState : Type
  -- Skipping prefix at counter `0`, remembering whether previous symbol was a bit.
  | skip (prevBit : Bool)
  -- Counting prefix `u` inside the trailing bit suffix at counter `≥ 1`.
  | countUp
  -- Remembering bit `x` while skipping `v` at counter `|u|`.
  | mid (x : Bool)
  -- Matching suffix `r` after seeing `!x`, decrementing counter down to `0` at EOF.
  | countDown
  deriving DecidableEq, Repr

/-- `Fintype` instance on `NonPalState`. -/
instance nonPalStateFintype : Fintype NonPalState :=
  Fintype.ofList
    [.skip false, .skip true, .countUp, .mid false, .mid true, .countDown]
    (by intro s; cases s with | skip b => cases b <;> simp | mid b => cases b <;> simp | _ => simp)

/-- Zero-`ε` one-counter automaton recognizing `HasNonPalBitSuffix` (Error 10). -/
noncomputable def nonPalSuffixOCA {Q Γ : Type} [Fintype Q] [Fintype Γ] :
    OCA NonPalState (TraceSym Q Γ) where
  start := .skip false
  accept := fun s => match s with | .countDown => true | _ => false
  rules :=
    let as : List (TraceSym Q Γ) := Finset.univ.toList
    as.flatMap fun a =>
      [{ src := .skip false, onPos := false, sym := some a, op := .stay, dst := .skip (isBitSym a) },
       { src := .skip true, onPos := false, sym := some a, op := .stay, dst := .skip (isBitSym a) }] ++
      (match a with
       | Sum.inr bit =>
          [{ src := .skip false, onPos := false, sym := some (Sum.inr bit), op := .inc, dst := .countUp },
           { src := .skip false, onPos := false, sym := some (Sum.inr bit), op := .stay, dst := .mid bit },
           { src := .countUp, onPos := true, sym := some (Sum.inr bit), op := .inc, dst := .countUp },
           { src := .countUp, onPos := true, sym := some (Sum.inr bit), op := .stay, dst := .mid bit },
           { src := .mid false, onPos := false, sym := some (Sum.inr bit), op := .stay, dst := .mid false },
           { src := .mid false, onPos := true, sym := some (Sum.inr bit), op := .stay, dst := .mid false },
           { src := .mid true, onPos := false, sym := some (Sum.inr bit), op := .stay, dst := .mid true },
           { src := .mid true, onPos := true, sym := some (Sum.inr bit), op := .stay, dst := .mid true },
           { src := .mid (!bit), onPos := false, sym := some (Sum.inr bit), op := .stay, dst := .countDown },
           { src := .mid (!bit), onPos := true, sym := some (Sum.inr bit), op := .stay, dst := .countDown },
           { src := .countDown, onPos := true, sym := some (Sum.inr bit), op := .dec, dst := .countDown }]
       | Sum.inl _ => [])

/-- Exact characterization of `(nonPalSuffixOCA (Q := Q) (Γ := Γ)).lang` (Error 10). -/
theorem nonPalSuffixOCA_lang {Q Γ : Type} [Fintype Q] [Fintype Γ] :
    (nonPalSuffixOCA (Q := Q) (Γ := Γ)).lang = HasNonPalBitSuffix := by
  let A := nonPalSuffixOCA (Q := Q) (Γ := Γ)
  have hmemA : ∀ a : TraceSym Q Γ, a ∈ (Finset.univ : Finset (TraceSym Q Γ)).toList :=
    fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have ruleNP : ∀ {r : OCARule NonPalState (TraceSym Q Γ)} (a : TraceSym Q Γ),
      r ∈ ([OCARule.mk (.skip false) false (some a) .stay (.skip (isBitSym a)),
            OCARule.mk (.skip true) false (some a) .stay (.skip (isBitSym a))] ++
           match a with
           | Sum.inr bit =>
              [OCARule.mk (.skip false) false (some (Sum.inr bit)) .inc .countUp,
               OCARule.mk (.skip false) false (some (Sum.inr bit)) .stay (.mid bit),
               OCARule.mk .countUp true (some (Sum.inr bit)) .inc .countUp,
               OCARule.mk .countUp true (some (Sum.inr bit)) .stay (.mid bit),
               OCARule.mk (.mid false) false (some (Sum.inr bit)) .stay (.mid false),
               OCARule.mk (.mid false) true (some (Sum.inr bit)) .stay (.mid false),
               OCARule.mk (.mid true) false (some (Sum.inr bit)) .stay (.mid true),
               OCARule.mk (.mid true) true (some (Sum.inr bit)) .stay (.mid true),
               OCARule.mk (.mid (!bit)) false (some (Sum.inr bit)) .stay .countDown,
               OCARule.mk (.mid (!bit)) true (some (Sum.inr bit)) .stay .countDown,
               OCARule.mk .countDown true (some (Sum.inr bit)) .dec .countDown]
           | Sum.inl _ => []) →
      r ∈ A.rules := fun a hr => List.mem_flatMap.mpr ⟨a, hmemA a, hr⟩
  have hsound : ∀ {k q₁ c₁ w q₂ c₂}, OCAReachFloor A 0 k q₁ c₁ w q₂ c₂ →
      q₂ = .countDown → c₂ = 0 →
      match q₁ with
      | .countDown => ∃ r : List Bool, w = r.map Sum.inr ∧ r.length = c₁
      | .mid x => ∃ v r : List Bool, w = (v ++ [!x] ++ r).map Sum.inr ∧ r.length = c₁
      | .countUp => 1 ≤ c₁ ∧ ∃ (u' v r : List Bool) (x : Bool),
          w = (u' ++ [x] ++ v ++ [!x] ++ r).map Sum.inr ∧ r.length = c₁ + u'.length
      | .skip prev => c₁ = 0 ∧ ∃ (pre : List (TraceSym Q Γ)) (u v r : List Bool) (x : Bool),
          w = pre ++ (u ++ [x] ++ v ++ [!x] ++ r).map Sum.inr ∧
          (∀ a, pre.getLast? = some a → isBitSym a = false) ∧
          (pre = [] → prev = false) ∧ u.length = r.length := by
    intro k q₁ c₁ w q₂ c₂ hrun hq₂ hc₂
    induction hrun with
    | @refl q c _ => subst hq₂; subst hc₂; exact ⟨[], rfl, rfl⟩
    | @step k' q₁ q₂' q₃ c₁ c₂' c₃ w₁ w₂ _ hs _ ih =>
        have hih := ih hq₂ hc₂
        obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        have getPos : r.onPos = true → 1 ≤ c₁ := fun h1 => by
          rcases hguard with ⟨h0, _⟩ | ⟨_, hc⟩ <;> first | exact hc | (rw [h1] at h0; cases h0)
        have getZero : r.onPos = false → c₁ = 0 := fun h0 => by
          rcases hguard with ⟨_, hc⟩ | ⟨h1, _⟩ <;> first | exact hc | (rw [h0] at h1; cases h1)
        have getInc : r.op = .inc → c₂' = c₁ + 1 := fun hi => by
          rcases hop with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | (rw [hi] at h; cases h)
        have getStay : r.op = .stay → c₂' = c₁ := fun hs' => by
          rcases hop with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | (rw [hs'] at h; cases h)
        have getDec : r.op = .dec → c₁ = c₂' + 1 := fun hd => by
          rcases hop with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | (rw [hd] at h; cases h)
        simp only [A, nonPalSuffixOCA, List.mem_flatMap, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        obtain ⟨a, _, (rfl | rfl) | hbit⟩ := hr
        · dsimp only at hsrc hdst; subst hsrc; subst hdst
          rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
          obtain ⟨_, pre, u, v, r', x, hw2, hpreLast, hpreNil, hlen⟩ := hih
          refine ⟨rfl, a :: pre, u, v, r', x, by simp [hw2], ?_, by simp, hlen⟩
          intro z hz; cases pre with
          | nil => simp at hz; subst hz; exact hpreNil rfl
          | cons b pre' => rw [List.getLast?_cons_cons] at hz; exact hpreLast z hz
        · dsimp only at hsrc hdst; subst hsrc; subst hdst
          rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
          obtain ⟨_, pre, u, v, r', x, hw2, hpreLast, hpreNil, hlen⟩ := hih
          refine ⟨rfl, a :: pre, u, v, r', x, by simp [hw2], ?_, by simp, hlen⟩
          intro z hz; cases pre with
          | nil => simp at hz; subst hz; exact hpreNil rfl
          | cons b pre' => rw [List.getLast?_cons_cons] at hz; exact hpreLast z hz
        · cases a with
          | inl _ => simp at hbit
          | inr bit =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hbit
              rcases hbit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getZero rfl, getInc rfl] at *
                obtain ⟨_, u', v, r', x, hw2, hlen⟩ := hih
                exact ⟨rfl, [], bit :: u', v, r', x, by simp [hw2], by simp, fun _ => rfl,
                  by simp [hlen, Nat.add_comm]⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                obtain ⟨v, r', hw2, hlen⟩ := hih
                exact ⟨rfl, [], [], v, r', bit, by simp [hw2], by simp, fun _ => rfl, by simp [hlen]⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getInc rfl] at *
                obtain ⟨_, u', v, r', x, hw2, hlen⟩ := hih
                exact ⟨hc1, bit :: u', v, r', x, by simp [hw2], by simp [hlen]; omega⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getStay rfl] at *
                obtain ⟨v, r', hw2, hlen⟩ := hih
                exact ⟨hc1, [], v, r', bit, by simp [hw2], by simp [hlen]⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                obtain ⟨v, r', hw2, hlen⟩ := hih; exact ⟨bit :: v, r', by simp [hw2], hlen⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getStay rfl] at *
                obtain ⟨v, r', hw2, hlen⟩ := hih; exact ⟨bit :: v, r', by simp [hw2], hlen⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                obtain ⟨v, r', hw2, hlen⟩ := hih; exact ⟨bit :: v, r', by simp [hw2], hlen⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getStay rfl] at *
                obtain ⟨v, r', hw2, hlen⟩ := hih; exact ⟨bit :: v, r', by simp [hw2], hlen⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                obtain ⟨r', hw2, hlen⟩ := hih; exact ⟨[], r', by simp [hw2, Bool.not_not], hlen⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                rw [ocaStep_elim_some rfl hsym, getStay rfl] at *
                obtain ⟨r', hw2, hlen⟩ := hih; exact ⟨[], r', by simp [hw2, Bool.not_not], hlen⟩
              · dsimp only at hsrc hdst; subst hsrc; subst hdst
                have hdec := getDec rfl; rw [ocaStep_elim_some rfl hsym] at *
                obtain ⟨r', hw2, hlen⟩ := hih; exact ⟨bit :: r', by simp [hw2], by simp [hlen, hdec]⟩
  have hskip : ∀ (pre : List (TraceSym Q Γ)) (prev : Bool),
      OCAReach A (.skip prev) 0 pre
        (.skip (match pre.getLast? with | none => prev | some x => isBitSym x)) 0 := by
    intro pre; induction pre with
    | nil => intro prev; exact OCAReach.refl _ 0
    | cons a rest ih =>
        intro prev
        have h1 := (ocaReach_stay0 (.skip prev) (.skip (isBitSym a)) a
          (ruleNP a (by cases prev <;> simp))).trans (ih (isBitSym a))
        cases rest with
        | nil => simpa using h1
        | cons b rest' =>
            cases hg : (b :: rest').getLast? with
            | none => simp at hg
            | some x => rw [hg] at h1; simpa [List.getLast?_cons_cons, hg] using h1
  have hup : ∀ (u : List Bool) (c : ℕ), 1 ≤ c →
      OCAReach A .countUp c (u.map Sum.inr) .countUp (c + u.length) := by
    intro u; induction u with
    | nil => intro c _; simpa using OCAReach.refl (A := A) NonPalState.countUp c
    | cons b u ih =>
        intro c hc
        have hst := ocaReach_incPos .countUp .countUp (Sum.inr b) hc (ruleNP (Sum.inr b) (by simp))
        simpa [Nat.add_assoc, Nat.add_comm 1] using hst.trans (ih (c + 1) (by omega))
  have hmid : ∀ (v : List Bool) (x : Bool) (c : ℕ),
      OCAReach A (.mid x) c (v.map Sum.inr) (.mid x) c := by
    intro v; induction v with
    | nil => intro x c; exact OCAReach.refl _ c
    | cons b v ih =>
        intro x c
        have hst : OCAReach A (.mid x) c [Sum.inr b] (.mid x) c := by
          by_cases hc : 1 ≤ c
          · exact ocaReach_stayPos (.mid x) (.mid x) (Sum.inr b) hc
              (ruleNP (Sum.inr b) (by cases x <;> simp))
          · rw [show c = 0 by omega]
            exact ocaReach_stay0 (.mid x) (.mid x) (Sum.inr b)
              (ruleNP (Sum.inr b) (by cases x <;> simp))
        exact hst.trans (ih x c)
  have hdown : ∀ (r : List Bool),
      OCAReach A .countDown r.length (r.map Sum.inr) .countDown 0 := by
    intro r; induction r with
    | nil => exact OCAReach.refl _ 0
    | cons b r ih =>
        exact (ocaReach_dec .countDown .countDown (c := (b :: r).length) (Sum.inr b) (by simp)
          (ruleNP (Sum.inr b) (by simp))).trans ih
  ext w; constructor
  · rintro ⟨q, haccQ, k, hrun⟩
    have hqD : q = .countDown := by cases q <;> simp [nonPalSuffixOCA] at haccQ ⊢
    obtain ⟨_, pre, u, v, r, x, hw, hpre, _, hlen⟩ := hsound hrun hqD rfl
    exact ⟨pre, u, v, r, x, hw, hpre, hlen⟩
  · rintro ⟨pre, u, v, r, x, rfl, hpre, hlen⟩
    have hpreRun : OCAReach A (.skip false) 0 pre (.skip false) 0 := by
      have h := hskip pre false
      cases hg : pre.getLast? with
      | none => simpa [hg] using h
      | some a => simpa [hg, hpre a hg] using h
    have huRun : OCAReach A (.skip false) 0 ((u ++ [x]).map Sum.inr) (.mid x) u.length := by
      cases u with
      | nil => exact ocaReach_stay0 (.skip false) (.mid x) (Sum.inr x) (ruleNP (Sum.inr x) (by simp))
      | cons b₀ u' =>
          have hst0 := ocaReach_inc0 (.skip false) .countUp (Sum.inr b₀)
            (ruleNP (Sum.inr b₀) (by simp))
          have hstX := ocaReach_stayPos .countUp (.mid x) (c := 1 + u'.length) (Sum.inr x) (by omega)
            (ruleNP (Sum.inr x) (by simp))
          simpa [List.append_assoc, Nat.add_comm] using (hst0.trans (hup u' 1 (le_refl 1))).trans hstX
    have hsw : OCAReach A (.mid x) u.length [Sum.inr (!x)] .countDown u.length := by
      by_cases hc : 1 ≤ u.length
      · exact ocaReach_stayPos (.mid x) .countDown (Sum.inr (!x)) hc
          (ruleNP (Sum.inr (!x)) (by simp [Bool.not_not]))
      · rw [show u.length = 0 by omega]
        exact ocaReach_stay0 (.mid x) .countDown (Sum.inr (!x))
          (ruleNP (Sum.inr (!x)) (by simp [Bool.not_not]))
    refine ⟨.countDown, rfl, ?_⟩
    simpa [A, nonPalSuffixOCA, List.append_assoc] using
      (((hpreRun.trans huRun).trans (hmid v x u.length)).trans hsw).trans (hlen ▸ hdown r)

/-- Non-palindrome characterization for lists of `Bool`: `b ≠ b.reverse` iff `b` contains a
mirrored mismatch `u ++ [x] ++ v ++ [!x] ++ r` with `u.length = r.length`. -/
theorem bool_ne_reverse_iff (b : List Bool) :
    b ≠ b.reverse ↔ ∃ (u v r : List Bool) (x : Bool),
      b = u ++ [x] ++ v ++ [!x] ++ r ∧ u.length = r.length := by
  constructor
  · intro hne
    have hex : ∃ (p : ℕ) (hp : p < b.length), b[p]'hp ≠ b[b.length - 1 - p]'(by omega) := by
      by_contra hall; push Not at hall; apply hne
      apply List.ext_getElem (by simp); intro i hi1 _; rw [List.getElem_reverse]; exact hall i hi1
    obtain ⟨p, hp, hneq⟩ := hex
    let q := b.length - 1 - p
    have hnepq : p ≠ q := fun h => hneq (by have h' : b.length - 1 - p = p := h.symm; simp only [h'])
    have hltPair : ∃ (p' q' : ℕ) (hp' : p' < b.length) (hq' : q' < b.length),
        p' < q' ∧ q' = b.length - 1 - p' ∧ b[p']'hp' ≠ b[q']'hq' := by
      by_cases hlt : p < q
      · exact ⟨p, q, hp, by omega, hlt, rfl, hneq⟩
      · exact ⟨q, p, by omega, hp, by omega, by omega, Ne.symm hneq⟩
    obtain ⟨p', q', hp', hq', hlt, hqeq, hne'⟩ := hltPair
    let u := b.take p'; let x := b[p']'hp'
    let v := (b.drop (p' + 1)).take (q' - p' - 1); let r := b.drop (q' + 1)
    have hbq : b[q']'hq' = !x := by cases hx : b[p']'hp' <;> cases hy : b[q']'hq' <;> simp_all [x]
    refine ⟨u, v, r, x, ?_, by simp [u, r, List.length_take_of_le (Nat.le_of_lt hp')]; omega⟩
    have h1 : b = b.take p' ++ b.drop p' := (List.take_append_drop p' b).symm
    have h2 : b.drop p' = x :: b.drop (p' + 1) := List.drop_eq_getElem_cons hp'
    have h3 : b.drop (p' + 1) = v ++ (b.drop (p' + 1)).drop (q' - p' - 1) :=
      (List.take_append_drop _ _).symm
    have h4 : (b.drop (p' + 1)).drop (q' - p' - 1) = b.drop q' := by
      rw [List.drop_drop, show (p' + 1) + (q' - p' - 1) = q' by omega]
    have h5 : b.drop q' = (!x) :: r := by rw [← hbq]; exact List.drop_eq_getElem_cons hq'
    rw [h1, h2, h3, h4, h5]; simp [u, v, r, List.append_assoc]
  · rintro ⟨u, v, r, x, rfl, hlen⟩ heq
    have h1 := congrArg (fun l => l[u.length]?) heq
    have hlhs : (u ++ [x] ++ v ++ [!x] ++ r)[u.length]? = some x := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (le_refl u.length)]; simp
    have hrhs : (u ++ [x] ++ v ++ [!x] ++ r).reverse[u.length]? = some (!x) := by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_assoc]
      rw [List.getElem?_append_right (by simp [hlen])]; simp [hlen]
    rw [hlhs, hrhs] at h1; cases x <;> simp at h1

/-- Explicit `1`-step deterministic LBA for `c = 1` (`t(k) = 1`). -/
def constTimeLBA : DetLBA (Fin 2) Unit where
  q₀ := 0
  qAcc := 1
  blank := ()
  step q _ _ _ := if q = 0 then some (1, (), .stay) else none
  no_left_fall q _ _ _ _ d h := by split_ifs at h with h0; simp at h; rcases h with ⟨_, rfl⟩; decide
  no_right_fall q _ _ _ _ d h := by split_ifs at h with h0; simp at h; rcases h with ⟨_, rfl⟩; decide
  no_return_q₀ q _ _ _ q' _ _ h := by split_ifs at h with h0; simp at h; rcases h with ⟨rfl, _⟩; decide
  acc_halts _ _ _ := rfl

/-- Single-step simplification `lbaStepN M 1 c = lbaStep M c`. -/
theorem lbaStepN_one {Q Γ : Type} (M : DetLBA Q Γ) {k : ℕ} (c : LBACfg Q Γ k) :
    lbaStepN M 1 c = lbaStep M c := by
  simp [lbaStepN]

/-- One-step equality criterion for `lbaStep` on `.stay` transitions. -/
theorem lbaStep_stay {Q Γ : Type} {M : DetLBA Q Γ} {k : ℕ} {c c' : LBACfg Q Γ k}
    (h : M.step c.state (c.tape c.head) (decide (c.head.val = 0)) (decide (c.head.val + 1 = k)) =
      some (c'.state, c'.tape c.head, .stay))
    (hhd : c'.head.val = c.head.val)
    (htp : ∀ i, i ≠ c.head → c'.tape i = c.tape i) :
    lbaStep M c = some c' := by
  unfold lbaStep; split
  · rename_i h0; rw [h] at h0; cases h0
  · rename_i q1 g1 d1 h1; rw [h] at h1
    rcases Prod.mk.inj (Option.some.inj h1) with ⟨hq, h2⟩
    rcases Prod.mk.inj h2 with ⟨hg, rfl⟩
    cases c'; simp only [Option.some.injEq, LBACfg.mk.injEq] at hq hg hhd htp ⊢
    refine ⟨hq.symm, Fin.ext hhd.symm, funext fun i => ?_⟩
    by_cases hi : i = c.head
    · subst hi; simp [hg]
    · simp [hi, htp i hi]

/-- One-step equality criterion for `lbaStep` on `.left` transitions. -/
theorem lbaStep_left {Q Γ : Type} {M : DetLBA Q Γ} {k : ℕ} {c c' : LBACfg Q Γ k}
    (h : M.step c.state (c.tape c.head) (decide (c.head.val = 0)) (decide (c.head.val + 1 = k)) =
      some (c'.state, c'.tape c.head, .left))
    (hhd : c'.head.val + 1 = c.head.val)
    (htp : ∀ i, i ≠ c.head → c'.tape i = c.tape i) :
    lbaStep M c = some c' := by
  unfold lbaStep; split
  · rename_i h0; rw [h] at h0; cases h0
  · rename_i q1 g1 d1 h1; rw [h] at h1
    rcases Prod.mk.inj (Option.some.inj h1) with ⟨hq, h2⟩
    rcases Prod.mk.inj h2 with ⟨hg, rfl⟩
    cases c'; simp only [Option.some.injEq, LBACfg.mk.injEq] at hq hg hhd htp ⊢
    refine ⟨hq.symm, Fin.ext (by dsimp only; omega), funext fun i => ?_⟩
    by_cases hi : i = c.head
    · subst hi; simp [hg]
    · simp [hi, htp i hi]

/-- One-step equality criterion for `lbaStep` on `.right` transitions. -/
theorem lbaStep_right {Q Γ : Type} {M : DetLBA Q Γ} {k : ℕ} {c c' : LBACfg Q Γ k}
    (h : M.step c.state (c.tape c.head) (decide (c.head.val = 0)) (decide (c.head.val + 1 = k)) =
      some (c'.state, c'.tape c.head, .right))
    (hhd : c'.head.val = c.head.val + 1)
    (htp : ∀ i, i ≠ c.head → c'.tape i = c.tape i) :
    lbaStep M c = some c' := by
  unfold lbaStep; split
  · rename_i h0; rw [h] at h0; cases h0
  · rename_i q1 g1 d1 h1; rw [h] at h1
    rcases Prod.mk.inj (Option.some.inj h1) with ⟨hq, h2⟩
    rcases Prod.mk.inj h2 with ⟨hg, rfl⟩
    cases c'; simp only [Option.some.injEq, LBACfg.mk.injEq] at hq hg hhd htp ⊢
    refine ⟨hq.symm, Fin.ext (by dsimp only; omega), funext fun i => ?_⟩
    by_cases hi : i = c.head
    · subst hi; simp [hg]
    · simp [hi, htp i hi]

/-- `constTimeLBA` halts on `a^k` in exact time `t(k) = 1`. -/
theorem constTimeLBA_haltsIn : HaltsIn constTimeLBA (fun _ => 1) := by
  intro k hk
  refine ⟨le_rfl, { state := 1, head := ⟨0, hk⟩, tape := fun _ => () }, ?_, rfl⟩
  dsimp only; rw [lbaStepN_one]
  exact lbaStep_stay rfl rfl (fun _ _ => rfl)

/-- Explicit linear-scan deterministic LBA for `c = 2` (`t(k) = k`). -/
def linearTimeLBA : DetLBA (Fin 3) Unit where
  q₀ := 0
  qAcc := 2
  blank := ()
  step q _ _ atR :=
    if q = 0 then if atR then some (2, (), .stay) else some (1, (), .right)
    else if q = 1 then if atR then some (2, (), .stay) else some (1, (), .right)
    else none
  no_left_fall q _ r _ _ d h := by
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> cases r <;>
      simp [h0, h1] at h <;> rcases h with ⟨_, rfl⟩ <;> decide
  no_right_fall q _ _ _ _ d h := by
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;>
      simp [h0, h1] at h <;> rcases h with ⟨_, rfl⟩ <;> decide
  no_return_q₀ q _ _ r q' _ _ h := by
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> cases r <;>
      simp [h0, h1] at h <;> rcases h with ⟨rfl, _⟩ <;> decide
  acc_halts _ _ _ := rfl

/-- `linearTimeLBA` halts on `a^k` in exact time `t(k) = k`. -/
theorem linearTimeLBA_haltsIn : HaltsIn linearTimeLBA (fun k => k) := by
  intro k hk
  let mkCfg (q : Fin 3) (p : ℕ) (hp : p < k) : LBACfg (Fin 3) Unit k :=
    { state := q, head := ⟨p, hp⟩, tape := fun _ => () }
  refine ⟨hk, mkCfg 2 (k - 1) (by omega), ?_, rfl⟩
  dsimp only
  have hscan : ∀ (rem pos : ℕ) (hsum : pos + rem = k - 1),
      lbaStepN linearTimeLBA (rem + 1) (mkCfg 1 pos (by omega)) =
        some (mkCfg 2 (k - 1) (by omega)) := by
    intro rem; induction rem with
    | zero =>
        intro pos hsum
        have hpos : pos = k - 1 := by omega
        subst hpos
        have hatR : decide (k - 1 + 1 = k) = true := decide_eq_true (by omega)
        rw [Nat.zero_add, lbaStepN_one]
        exact lbaStep_stay (by simp [mkCfg, linearTimeLBA, hatR]) rfl (fun _ _ => rfl)
    | succ rem ih =>
        intro pos hsum
        have hatR : decide (pos + 1 = k) = false := decide_eq_false (by omega)
        rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, lbaStepN_add, lbaStepN_one]
        have h1 : lbaStep linearTimeLBA (mkCfg 1 pos (by omega)) =
            some (mkCfg 1 (pos + 1) (by omega)) :=
          lbaStep_right (by simp [mkCfg, linearTimeLBA, hatR]) rfl (fun _ _ => rfl)
        rw [h1, Option.bind_some]; exact ih (pos + 1) (by omega)
  by_cases hk1 : k = 1
  · subst hk1; rw [lbaStepN_one]; exact lbaStep_stay rfl rfl (fun _ _ => rfl)
  · have hatR0 : decide ((0 : ℕ) + 1 = k) = false := decide_eq_false (by omega)
    rw [congrArg (fun m => lbaStepN linearTimeLBA m _) (show k = 1 + ((k - 2) + 1) by omega),
      lbaStepN_add, lbaStepN_one]
    have h0 : lbaStep linearTimeLBA (initLBACfg linearTimeLBA hk) =
        some (mkCfg 1 1 (by omega)) :=
      lbaStep_right (by simp [initLBACfg, mkCfg, linearTimeLBA, hatR0]) rfl (fun _ _ => rfl)
    rw [h0, Option.bind_some]; exact hscan (k - 2) 1 (by omega)

end DeterministicLBAAndTheorem9

end PNP.GJL18CFLSpectrumAndOneCounterTheorem




