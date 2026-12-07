/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Knuth (1965): LR(k) Grammars, Handles, and Canonical Item-Set Automata

This module lays the core formal foundations for Donald E. Knuth's landmark paper
*On the translation of languages from left to right* (Information and Control 8(6):607–639,
1965, `doi:10.1016/s0019-9958(65)90426-2`).

## Main definitions and results

1. **Context-free grammars and rightmost derivations (`LRGrammar`, `RightmostStep`,
   `RightmostDeriv`, `RMStep`, `ValidRMTrace`).** Concrete production-list grammars over
   arbitrary nonterminal and terminal types `N` and `T`, rightmost single-step and
   reflexive-transitive derivations, explicit non-dependent derivation traces, handles
   (`IsHandle`), and viable prefixes (`IsViablePrefix`).
2. **Augmented grammars and Knuth's `LR(k)` condition (`augment`, `IsLRkCore`, `IsLRk`).**
   For general lookahead width `k : ℕ` (specializing cleanly to `LR(0)` and `LR(1)`), a grammar
   is `LR(k)` iff every handle in its augmented grammar is uniquely determined by the viable
   prefix up to its right end together with the `k`-symbol terminal lookahead `firstK k`.
3. **Structural theorems.**
   * `lrk_mono` and `lrk_of_le`: `LR(k) ⊆ LR(k + 1)` monotonicity.
   * `lrk_unambiguous`: every `LR(k)` grammar has a unique rightmost derivation trace for every
     terminal string (unambiguity).
   * `lr0_prefix_free`: every `LR(0)` grammar generates a prefix-free language.
4. **Constructive finite fixed points, productivity, and `FIRST_k` sets (`lfpFinset`,
   `canDeriveTerminalBool`, `firstKSet`).** Exact, computable least fixed points over finite
   production indices proving exact equivalences with `RightmostDeriv`.
5. **Canonical `LR(0)` and `LR(k)` item-set DFAs (`LR0Item`, `closure0`, `goto0`, `lr0Automaton`,
   `LRkItem`, `LR1Item`, `closureK`, `gotoK`, `lrkAutomaton`, `lr1Automaton`).** Finite-state
   deterministic automata whose reachability is characterized in the companion module
   `PNP.Knuth65ViablePrefixAndShiftReduceCore`.
-/

namespace PNP.Knuth65LRGrammarAndHandleCore

/-! ## Section 1: Generic Monotone Least Fixed Point on Finite Sets -/

section LfpFinset

/-- Iterate a monotone inflationary operator `Fintype.card α` times from `∅` to compute its
exact least fixed point over `Finset α`. -/
def lfpFinset {α : Type*} [Fintype α] (f : Finset α → Finset α) : Finset α :=
  f^[Fintype.card α] ∅

private theorem iterate_subset_iterate_succ {α : Type*} (f : Finset α → Finset α)
    (h_infl : ∀ s, s ⊆ f s) (n : ℕ) :
    f^[n] ∅ ⊆ f^[n + 1] ∅ := by
  rw [Function.iterate_succ_apply']
  exact h_infl (f^[n] ∅)

private theorem iterate_fixed_of_eq {α : Type*} (f : Finset α → Finset α)
    {n : ℕ} (h : f^[n + 1] ∅ = f^[n] ∅) :
    ∀ k, f^[n + k] ∅ = f^[n] ∅
  | 0 => rfl
  | k + 1 => by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Function.iterate_succ_apply',
        iterate_fixed_of_eq f h k]
      rw [← Function.iterate_succ_apply' f]
      exact h

private theorem lfpFinset_aux {α : Type*} [DecidableEq α] (f : Finset α → Finset α)
    (h_infl : ∀ s, s ⊆ f s) :
    ∀ n, (∃ i ≤ n, f^[i + 1] ∅ = f^[i] ∅) ∨ n ≤ (f^[n] ∅).card
  | 0 => Or.inr (Nat.zero_le _)
  | n + 1 => by
      rcases lfpFinset_aux f h_infl n with ⟨i, hi, heq⟩ | hcard
      · exact Or.inl ⟨i, by omega, heq⟩
      · by_cases heq : f^[n + 1] ∅ = f^[n] ∅
        · exact Or.inl ⟨n, by omega, heq⟩
        · right
          have hsub : f^[n] ∅ ⊆ f^[n + 1] ∅ := iterate_subset_iterate_succ f h_infl n
          have hssub : f^[n] ∅ ⊂ f^[n + 1] ∅ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩
          have hlt := Finset.card_lt_card hssub
          omega

/-- An inflationary operator on `Finset α` reaches an exact fixed point at `lfpFinset f`. -/
theorem lfpFinset_fixed {α : Type*} [Fintype α] [DecidableEq α] (f : Finset α → Finset α)
    (h_infl : ∀ s, s ⊆ f s) :
    f (lfpFinset f) = lfpFinset f := by
  unfold lfpFinset
  rcases lfpFinset_aux f h_infl (Fintype.card α) with ⟨i, hi, heq⟩ | hcard
  · have h1 : f^[Fintype.card α] ∅ = f^[i] ∅ := by
      have := iterate_fixed_of_eq f heq (Fintype.card α - i)
      rwa [Nat.add_sub_cancel' hi] at this
    rw [h1, ← Function.iterate_succ_apply' f]
    exact heq
  · have huniv : f^[Fintype.card α] ∅ = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
    rw [huniv]
    exact Finset.Subset.antisymm (Finset.subset_univ _) (h_infl Finset.univ)

/-- `lfpFinset f` is contained in every pre-fixed point of a monotone operator `f`. -/
theorem lfpFinset_least {α : Type*} [Fintype α] (f : Finset α → Finset α) (h_mono : Monotone f)
    {s : Finset α} (hs : f s ⊆ s) :
    lfpFinset f ⊆ s := by
  unfold lfpFinset
  suffices ∀ n, f^[n] ∅ ⊆ s from this (Fintype.card α)
  intro n
  induction n with
  | zero => exact Finset.empty_subset s
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (h_mono ih).trans hs

/-- Any subset of `f (lfpFinset f)` is already contained in `lfpFinset f`. -/
theorem subset_lfpFinset_of_subset_apply {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → Finset α) (h_infl : ∀ s, s ⊆ f s)
    {s : Finset α} (h : s ⊆ f (lfpFinset f)) :
    s ⊆ lfpFinset f := by
  rwa [lfpFinset_fixed f h_infl] at h

/-- `lfpFinset` is monotone with respect to pointwise inclusion of operators. -/
theorem lfpFinset_mono {α : Type*} [Fintype α] [DecidableEq α] {f g : Finset α → Finset α}
    (hf_mono : Monotone f) (hg_infl : ∀ s, s ⊆ g s)
    (hfg : ∀ s, f s ⊆ g s) :
    lfpFinset f ⊆ lfpFinset g := by
  apply lfpFinset_least f hf_mono
  calc f (lfpFinset g) ⊆ g (lfpFinset g) := hfg _
    _ = lfpFinset g := lfpFinset_fixed g hg_infl

end LfpFinset

/-! ## Section 2: Symbols, Productions, Grammars, and Rightmost Derivations -/

/-- A grammar symbol is either a nonterminal (`nt`) or a terminal (`tm`). -/
inductive Sym (N T : Type) where
  | nt (A : N)
  | tm (a : T)
  deriving DecidableEq, Repr

/-- A context-free production rule `lhs → rhs`. -/
structure ProdRule (N T : Type) where
  -- Left-hand side nonterminal.
  lhs : N
  -- Right-hand side sentential string.
  rhs : List (Sym N T)
  deriving DecidableEq, Repr

/-- A concrete context-free grammar given by a start nonterminal and an explicit list of
productions. -/
structure LRGrammar (N T : Type) where
  -- Start nonterminal symbol.
  start : N
  -- Finite list of grammar productions.
  prods : List (ProdRule N T)
  deriving DecidableEq, Repr

/-- Embed a terminal word into the grammar symbol alphabet. -/
def ofTerminals {N T : Type} (w : List T) : List (Sym N T) :=
  w.map Sym.tm

/-- `ofTerminals` maps the empty word to the empty symbol list. -/
@[simp]
theorem ofTerminals_nil {N T : Type} : ofTerminals (N := N) (T := T) [] = [] := rfl

/-- `ofTerminals` distributes over `List.cons`. -/
@[simp]
theorem ofTerminals_cons {N T : Type} (a : T) (w : List T) :
    ofTerminals (N := N) (a :: w) = Sym.tm a :: ofTerminals w := rfl

/-- `ofTerminals` distributes over `List.append`. -/
@[simp]
theorem ofTerminals_append {N T : Type} (u v : List T) :
    ofTerminals (N := N) (u ++ v) = ofTerminals u ++ ofTerminals v :=
  List.map_append

/-- `ofTerminals` preserves word length. -/
@[simp]
theorem ofTerminals_length {N T : Type} (w : List T) :
    (ofTerminals (N := N) w).length = w.length := by
  simp [ofTerminals]

/-- `ofTerminals` is injective on terminal words. -/
theorem ofTerminals_injective {N T : Type} :
    Function.Injective (ofTerminals (N := N) (T := T)) := by
  intro u v h
  exact List.map_injective_iff.mpr (fun _ _ h' => Sym.tm.inj h') h

/-- No nonterminal symbol appears inside `ofTerminals w`. -/
theorem not_nt_mem_ofTerminals {N T : Type} (A : N) (w : List T) :
    Sym.nt A ∉ ofTerminals (N := N) w := by
  intro h
  rcases List.mem_map.mp h with ⟨a, _, ha⟩
  cases ha

/-- A symbol list consisting purely of terminals decomposes as `ofTerminals w`. -/
theorem exists_ofTerminals_of_forall_tm {N T : Type} {s : List (Sym N T)}
    (h : ∀ x ∈ s, ∃ a : T, x = Sym.tm a) :
    ∃ w : List T, s = ofTerminals w := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
      rcases h x (by simp) with ⟨a, rfl⟩
      rcases ih (fun y hy => h y (by simp [hy])) with ⟨w, rfl⟩
      exact ⟨a :: w, rfl⟩

/-- If `s₁ ++ s₂ = ofTerminals w`, then `s₁` and `s₂` are each terminal strings whose
concatenation equals `w`. -/
theorem split_ofTerminals {N T : Type} {s₁ s₂ : List (Sym N T)} {w : List T}
    (h : s₁ ++ s₂ = ofTerminals w) :
    ∃ w₁ w₂ : List T, s₁ = ofTerminals w₁ ∧ s₂ = ofTerminals w₂ ∧ w = w₁ ++ w₂ := by
  have h1 : ∀ x ∈ s₁, ∃ a : T, x = Sym.tm a := by
    intro x hx
    have hx' : x ∈ ofTerminals (N := N) w := h ▸ List.mem_append_left s₂ hx
    rcases List.mem_map.mp hx' with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have h2 : ∀ x ∈ s₂, ∃ a : T, x = Sym.tm a := by
    intro x hx
    have hx' : x ∈ ofTerminals (N := N) w := h ▸ List.mem_append_right s₁ hx
    rcases List.mem_map.mp hx' with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  rcases exists_ofTerminals_of_forall_tm h1 with ⟨w₁, rfl⟩
  rcases exists_ofTerminals_of_forall_tm h2 with ⟨w₂, rfl⟩
  rw [← ofTerminals_append] at h
  exact ⟨w₁, w₂, rfl, rfl, (ofTerminals_injective h).symm⟩

/-- A single rightmost derivation step `u ⇒_rm v` expands the rightmost nonterminal of `u`
using a production `p ∈ G.prods`, leaving a purely terminal suffix `ofTerminals w`. -/
def RightmostStep {N T : Type} (G : LRGrammar N T) (u v : List (Sym N T)) : Prop :=
  ∃ (α : List (Sym N T)) (p : ProdRule N T) (w : List T),
    p ∈ G.prods ∧
    u = α ++ [Sym.nt p.lhs] ++ ofTerminals w ∧
    v = α ++ p.rhs ++ ofTerminals w

/-- Reflexive-transitive closure of rightmost derivation steps `u ⇒*_rm v`, inductively built
by appending steps on the right (`snoc`). -/
inductive RightmostDeriv {N T : Type} (G : LRGrammar N T) :
    List (Sym N T) → List (Sym N T) → Prop where
  | refl (u : List (Sym N T)) : RightmostDeriv G u u
  | snoc {u v z : List (Sym N T)} :
      RightmostDeriv G u v → RightmostStep G v z → RightmostDeriv G u z

/-- A single rightmost step yields a one-step rightmost derivation. -/
theorem RightmostDeriv.single {N T : Type} {G : LRGrammar N T} {u v : List (Sym N T)}
    (h : RightmostStep G u v) : RightmostDeriv G u v :=
  RightmostDeriv.snoc (RightmostDeriv.refl u) h

/-- Transitivity of rightmost derivations. -/
theorem RightmostDeriv.trans {N T : Type} {G : LRGrammar N T} {u v z : List (Sym N T)}
    (h₁ : RightmostDeriv G u v) (h₂ : RightmostDeriv G v z) : RightmostDeriv G u z := by
  induction h₂ with
  | refl => exact h₁
  | snoc _ hstep ih => exact RightmostDeriv.snoc ih hstep

/-- Prepending a single rightmost step to a rightmost derivation. -/
theorem RightmostDeriv.head {N T : Type} {G : LRGrammar N T} {u v z : List (Sym N T)}
    (h₁ : RightmostStep G u v) (h₂ : RightmostDeriv G v z) : RightmostDeriv G u z :=
  RightmostDeriv.trans (RightmostDeriv.single h₁) h₂

/-- Prepending any symbol prefix `pre` preserves a rightmost step. -/
theorem RightmostStep.append_left {N T : Type} {G : LRGrammar N T}
    (pre : List (Sym N T)) {u v : List (Sym N T)} (h : RightmostStep G u v) :
    RightmostStep G (pre ++ u) (pre ++ v) := by
  rcases h with ⟨α, p, w, hp, rfl, rfl⟩
  exact ⟨pre ++ α, p, w, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Appending any terminal suffix `ofTerminals suf` preserves a rightmost step. -/
theorem RightmostStep.append_ofTerminals_right {N T : Type} {G : LRGrammar N T}
    (suf : List T) {u v : List (Sym N T)} (h : RightmostStep G u v) :
    RightmostStep G (u ++ ofTerminals suf) (v ++ ofTerminals suf) := by
  rcases h with ⟨α, p, w, hp, rfl, rfl⟩
  exact ⟨α, p, w ++ suf, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Prepending any symbol prefix preserves a rightmost derivation. -/
theorem RightmostDeriv.append_left {N T : Type} {G : LRGrammar N T}
    (pre : List (Sym N T)) {u v : List (Sym N T)} (h : RightmostDeriv G u v) :
    RightmostDeriv G (pre ++ u) (pre ++ v) := by
  induction h with
  | refl => exact RightmostDeriv.refl _
  | snoc _ hstep ih => exact RightmostDeriv.snoc ih (hstep.append_left pre)

/-- Appending any terminal suffix preserves a rightmost derivation. -/
theorem RightmostDeriv.append_ofTerminals_right {N T : Type} {G : LRGrammar N T}
    (suf : List T) {u v : List (Sym N T)} (h : RightmostDeriv G u v) :
    RightmostDeriv G (u ++ ofTerminals suf) (v ++ ofTerminals suf) := by
  induction h with
  | refl => exact RightmostDeriv.refl _
  | snoc _ hstep ih => exact RightmostDeriv.snoc ih (hstep.append_ofTerminals_right suf)

/-- If `s₁ ⇒*_rm ofTerminals w₁` and `s₂ ⇒*_rm ofTerminals w₂`, then
`s₁ ++ s₂ ⇒*_rm ofTerminals (w₁ ++ w₂)`. -/
theorem RightmostDeriv.append_ofTerminals {N T : Type} {G : LRGrammar N T}
    {s₁ s₂ : List (Sym N T)} {w₁ w₂ : List T}
    (h₁ : RightmostDeriv G s₁ (ofTerminals w₁))
    (h₂ : RightmostDeriv G s₂ (ofTerminals w₂)) :
    RightmostDeriv G (s₁ ++ s₂) (ofTerminals (w₁ ++ w₂)) := by
  rw [ofTerminals_append]
  exact (h₂.append_left s₁).trans (h₁.append_ofTerminals_right w₂)

/-- No rightmost step can originate from a purely terminal string. -/
theorem not_rightmostStep_ofTerminals {N T : Type} {G : LRGrammar N T}
    {w : List T} {v : List (Sym N T)} (h : RightmostStep G (ofTerminals w) v) : False := by
  rcases h with ⟨α, p, w', _, hEq, _⟩
  have hmem : Sym.nt p.lhs ∈ ofTerminals (N := N) w := by
    rw [hEq]
    simp
  exact not_nt_mem_ofTerminals p.lhs w hmem

/-- Any rightmost derivation from a purely terminal string is stationary. -/
theorem rightmostDeriv_ofTerminals_eq {N T : Type} {G : LRGrammar N T}
    {w : List T} {v : List (Sym N T)} (h : RightmostDeriv G (ofTerminals w) v) :
    v = ofTerminals w := by
  induction h with
  | refl => rfl
  | snoc _ hstep ih =>
      subst ih
      exact False.elim (not_rightmostStep_ofTerminals hstep)

/-- Step-counted rightmost derivation `u ⇒^n_rm v` (inductively peeling from the front). -/
inductive RightmostDerivN {N T : Type} (G : LRGrammar N T) :
    ℕ → List (Sym N T) → List (Sym N T) → Prop where
  | zero (u : List (Sym N T)) : RightmostDerivN G 0 u u
  | succ {n : ℕ} {u v z : List (Sym N T)} :
      RightmostStep G u v → RightmostDerivN G n v z → RightmostDerivN G (n + 1) u z

private theorem rightmostDerivN_snoc {N T : Type} {G : LRGrammar N T} {n : ℕ}
    {u v z : List (Sym N T)} (h : RightmostDerivN G n u v) (hstep : RightmostStep G v z) :
    RightmostDerivN G (n + 1) u z := by
  induction h with
  | zero => exact RightmostDerivN.succ hstep (RightmostDerivN.zero _)
  | succ h1 _ ih => exact RightmostDerivN.succ h1 (ih hstep)

/-- A rightmost derivation holds iff there exists a finite step count `n` with
`RightmostDerivN G n u v`. -/
theorem rightmostDeriv_iff_exists_derivN {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} :
    RightmostDeriv G u v ↔ ∃ n, RightmostDerivN G n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, RightmostDerivN.zero _⟩
    | snoc _ hstep ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n + 1, rightmostDerivN_snoc hn hstep⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact RightmostDeriv.refl _
    | succ hstep _ ih => exact RightmostDeriv.head hstep ih

/-- A rightmost derivation from `s₁ ++ s₂` to a purely terminal string splits into rightmost
derivations of `s₁` and `s₂` individually. -/
theorem rightmostDeriv_append_to_ofTerminals {N T : Type} {G : LRGrammar N T}
    {s₁ s₂ : List (Sym N T)} {w : List T}
    (h : RightmostDeriv G (s₁ ++ s₂) (ofTerminals w)) :
    ∃ w₁ w₂ : List T,
      w = w₁ ++ w₂ ∧
      RightmostDeriv G s₁ (ofTerminals w₁) ∧
      RightmostDeriv G s₂ (ofTerminals w₂) := by
  rcases rightmostDeriv_iff_exists_derivN.mp h with ⟨n, hn⟩
  clear h
  induction n generalizing s₁ s₂ w with
  | zero =>
      generalize hu : s₁ ++ s₂ = u at hn
      cases hn with
      | zero =>
          rcases split_ofTerminals hu with ⟨w₁, w₂, rfl, rfl, hw⟩
          exact ⟨w₁, w₂, hw, RightmostDeriv.refl _, RightmostDeriv.refl _⟩
  | succ k ih =>
      cases hn with
      | succ hstep hrest =>
          rcases hstep with ⟨α, p, wt, hp, hEq, rfl⟩
          by_cases hlt : α.length < s₁.length
          · have hpre : α ++ [Sym.nt p.lhs] <+: s₁ := by
              have hlen1 : (α ++ [Sym.nt p.lhs]).length ≤ s₁.length := by simp; omega
              have htake := congrArg (List.take (α ++ [Sym.nt p.lhs]).length) hEq
              rw [List.take_append_of_le_length hlen1, List.take_left] at htake
              exact ⟨s₁.drop (α ++ [Sym.nt p.lhs]).length, by
                have hdrop := List.take_append_drop (α ++ [Sym.nt p.lhs]).length s₁
                rwa [htake] at hdrop⟩
            rcases hpre with ⟨ρ, hs1⟩
            have hEq2 : ρ ++ s₂ = ofTerminals wt := by
              have h1 : (α ++ [Sym.nt p.lhs]) ++ (ρ ++ s₂) =
                  (α ++ [Sym.nt p.lhs]) ++ ofTerminals wt := by
                simpa [← hs1, List.append_assoc] using hEq
              exact List.append_cancel_left h1
            rcases split_ofTerminals hEq2 with ⟨wρ, ws2, rfl, rfl, hwt⟩
            have hnext : α ++ p.rhs ++ ofTerminals wt =
                (α ++ p.rhs ++ ofTerminals wρ) ++ ofTerminals ws2 := by
              rw [hwt, ofTerminals_append]
              simp only [List.append_assoc]
            rw [hnext] at hrest
            rcases ih hrest with ⟨w₁, w₂, hw, hd1, hd2⟩
            have hstep1 : RightmostStep G s₁ (α ++ p.rhs ++ ofTerminals wρ) :=
              ⟨α, p, wρ, hp, by rw [← hs1, List.append_assoc], rfl⟩
            exact ⟨w₁, w₂, hw, RightmostDeriv.head hstep1 hd1, hd2⟩
          · have hs1_pre : s₁ <+: α := by
              have hle : s₁.length ≤ α.length := by omega
              have htake := congrArg (List.take s₁.length) hEq
              rw [List.take_left, List.append_assoc,
                  List.take_append_of_le_length hle] at htake
              exact ⟨α.drop s₁.length, by
                have hdrop := List.take_append_drop s₁.length α
                rwa [← htake] at hdrop⟩
            rcases hs1_pre with ⟨α₂, hα⟩
            have hs2 : s₂ = α₂ ++ [Sym.nt p.lhs] ++ ofTerminals wt := by
              have h1 : s₁ ++ s₂ = s₁ ++ (α₂ ++ [Sym.nt p.lhs] ++ ofTerminals wt) := by
                simpa [← hα, List.append_assoc] using hEq
              exact List.append_cancel_left h1
            have hnext : α ++ p.rhs ++ ofTerminals wt =
                s₁ ++ (α₂ ++ p.rhs ++ ofTerminals wt) := by
              rw [← hα]; simp [List.append_assoc]
            rw [hnext] at hrest
            rcases ih hrest with ⟨w₁, w₂, hw, hd1, hd2⟩
            have hstep2 : RightmostStep G s₂ (α₂ ++ p.rhs ++ ofTerminals wt) :=
              ⟨α₂, p, wt, hp, hs2, rfl⟩
            exact ⟨w₁, w₂, hw, hd1, RightmostDeriv.head hstep2 hd2⟩

/-- Explicit non-dependent record of a single rightmost derivation step `(pre, rule, suf)`. -/
structure RMStep (N T : Type) where
  -- Left sentential context before the expanded nonterminal.
  pre : List (Sym N T)
  -- Production applied at this step.
  rule : ProdRule N T
  -- Remaining purely terminal suffix to the right of the expanded nonterminal.
  suf : List T
  deriving DecidableEq, Repr

/-- `ValidRMTrace G steps u v` asserts that `steps` is a valid list of rightmost derivation
steps transforming `u` into `v` (in forward top-down order). -/
inductive ValidRMTrace {N T : Type} (G : LRGrammar N T) :
    List (RMStep N T) → List (Sym N T) → List (Sym N T) → Prop where
  | nil (u : List (Sym N T)) : ValidRMTrace G [] u u
  | snoc {steps : List (RMStep N T)} {u : List (Sym N T)} (s : RMStep N T) :
      s.rule ∈ G.prods →
      ValidRMTrace G steps u (s.pre ++ [Sym.nt s.rule.lhs] ++ ofTerminals s.suf) →
      ValidRMTrace G (steps ++ [s]) u (s.pre ++ s.rule.rhs ++ ofTerminals s.suf)

/-- Every valid rightmost trace induces a `RightmostDeriv`. -/
theorem ValidRMTrace.toDeriv {N T : Type} {G : LRGrammar N T}
    {steps : List (RMStep N T)} {u v : List (Sym N T)}
    (h : ValidRMTrace G steps u v) : RightmostDeriv G u v := by
  induction h with
  | nil u => exact RightmostDeriv.refl u
  | snoc s hs _ ih => exact RightmostDeriv.snoc ih ⟨s.pre, s.rule, s.suf, hs, rfl, rfl⟩

/-- Every `RightmostDeriv` is witnessed by some `ValidRMTrace`. -/
theorem RightmostDeriv.exists_validTrace {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (h : RightmostDeriv G u v) :
    ∃ steps : List (RMStep N T), ValidRMTrace G steps u v := by
  induction h with
  | refl => exact ⟨[], ValidRMTrace.nil _⟩
  | snoc _ hstep ih =>
      rcases ih with ⟨steps, htr⟩
      rcases hstep with ⟨α, p, w, hp, rfl, rfl⟩
      exact ⟨steps ++ [⟨α, p, w⟩], ValidRMTrace.snoc ⟨α, p, w⟩ hp htr⟩

/-- The context-free language generated by `G` via rightmost derivations. -/
def language {N T : Type} (G : LRGrammar N T) : Set (List T) :=
  { w | RightmostDeriv G [Sym.nt G.start] (ofTerminals w) }

/-- A right-sentential form of `G` is any symbol string reachable from `[Sym.nt G.start]` via
a rightmost derivation. -/
def RightSententialForm {N T : Type} (G : LRGrammar N T) (γ : List (Sym N T)) : Prop :=
  RightmostDeriv G [Sym.nt G.start] γ

/-- A handle `(α, p, w)` of `G` consists of a production `p ∈ G.prods`, a left context `α`,
and a terminal lookahead suffix `w` such that `α ++ [p.lhs] ++ ofTerminals w` is a
right-sentential form. -/
def IsHandle {N T : Type} (G : LRGrammar N T) (α : List (Sym N T)) (p : ProdRule N T)
    (w : List T) : Prop :=
  p ∈ G.prods ∧ RightmostDeriv G [Sym.nt G.start] (α ++ [Sym.nt p.lhs] ++ ofTerminals w)

/-- A viable prefix of `G` is a prefix of some right-sentential form that does not extend
past the right end of a handle (`γ <+: α ++ p.rhs`). -/
def IsViablePrefix {N T : Type} (G : LRGrammar N T) (γ : List (Sym N T)) : Prop :=
  ∃ (α : List (Sym N T)) (p : ProdRule N T) (w : List T),
    IsHandle G α p w ∧ γ <+: (α ++ p.rhs)

/-! ## Section 3: Augmented Grammars, Knuth's `LR(k)` Condition, Unambiguity, and Prefix-Freeness -/

/-- Lift a symbol from nonterminal type `N` to the augmented nonterminal type `Option N`. -/
def liftSym {N T : Type} : Sym N T → Sym (Option N) T
  | .nt A => .nt (some A)
  | .tm a => .tm a

/-- Lift a symbol list from `N` to `Option N`. -/
def liftSyms {N T : Type} (s : List (Sym N T)) : List (Sym (Option N) T) :=
  s.map liftSym

/-- Lift a production rule from `N` to `Option N`. -/
def liftProd {N T : Type} (p : ProdRule N T) : ProdRule (Option N) T :=
  ⟨some p.lhs, liftSyms p.rhs⟩

/-- Lift a rightmost step record from `N` to `Option N`. -/
def liftRMStep {N T : Type} (s : RMStep N T) : RMStep (Option N) T :=
  ⟨liftSyms s.pre, liftProd s.rule, s.suf⟩

/-- Knuth's augmented grammar `G'`: adds a fresh start symbol `none` (`S'`) and a unique start
production `none → [Sym.nt (some G.start)]` while lifting all productions of `G`. -/
def augment {N T : Type} (G : LRGrammar N T) : LRGrammar (Option N) T where
  start := none
  prods := ⟨none, [Sym.nt (some G.start)]⟩ :: G.prods.map liftProd

/-- Lifting preserves `ofTerminals`. -/
@[simp]
theorem liftSyms_ofTerminals {N T : Type} (w : List T) :
    liftSyms (N := N) (ofTerminals w) = ofTerminals w := by
  simp [liftSyms, ofTerminals, liftSym]

/-- `liftSym` is injective. -/
theorem liftSym_injective {N T : Type} : Function.Injective (liftSym (N := N) (T := T)) := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

/-- `liftSyms` is injective. -/
theorem liftSyms_injective {N T : Type} : Function.Injective (liftSyms (N := N) (T := T)) :=
  List.map_injective_iff.mpr liftSym_injective

/-- `liftProd` is injective. -/
theorem liftProd_injective {N T : Type} : Function.Injective (liftProd (N := N) (T := T)) := by
  intro p q h
  cases p; cases q
  simp only [liftProd, ProdRule.mk.injEq, Option.some.injEq] at h
  rcases h with ⟨rfl, hr⟩
  rw [liftSyms_injective hr]

/-- `liftRMStep` is injective. -/
theorem liftRMStep_injective {N T : Type} : Function.Injective (liftRMStep (N := N) (T := T)) := by
  intro s₁ s₂ h
  cases s₁; cases s₂
  simp only [liftRMStep, RMStep.mk.injEq] at h
  rcases h with ⟨hpre, hrule, rfl⟩
  rw [liftSyms_injective hpre, liftProd_injective hrule]

/-- The augmented start symbol `none` never appears in any lifted symbol list. -/
theorem not_none_mem_liftSyms {N T : Type} (s : List (Sym N T)) :
    Sym.nt (none : Option N) ∉ liftSyms s := by
  intro h
  rcases List.mem_map.mp h with ⟨x, _, hx⟩
  cases x <;> cases hx

/-- The augmented start symbol `none` never appears on the right-hand side of any production
of `augment G`. -/
theorem augment_start_not_mem_rhs {N T : Type} (G : LRGrammar N T)
    {p : ProdRule (Option N) T} (hp : p ∈ (augment G).prods) :
    Sym.nt (none : Option N) ∉ p.rhs := by
  simp only [augment, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨q, _, rfl⟩
  · simp
  · exact not_none_mem_liftSyms q.rhs

/-- Every non-trivial rightmost derivation in `augment G` starting at `[Sym.nt none]` never
contains `Sym.nt none` in its target sentential form. -/
theorem augment_not_none_mem_of_ne {N T : Type} (G : LRGrammar N T)
    {γ : List (Sym (Option N) T)}
    (h : RightmostDeriv (augment G) [Sym.nt none] γ)
    (hne : γ ≠ [Sym.nt none]) :
    Sym.nt (none : Option N) ∉ γ := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @snoc v z huv hstep ih =>
      rcases hstep with ⟨α, p, w, hp, hv, rfl⟩
      by_cases hv0 : v = [Sym.nt none]
      · subst hv0
        have hlen := congrArg List.length hv
        simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
        have hα : α = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hα; subst hw
        simp only [List.nil_append, ofTerminals_nil, List.append_nil]
        exact augment_start_not_mem_rhs G hp
      · have hnot : Sym.nt (none : Option N) ∉ v := ih hv0
        intro hmem
        simp only [List.mem_append] at hmem
        rcases hmem with (hα | hrhs) | hw
        · exact hnot (hv ▸ List.mem_append_left _ (List.mem_append_left _ hα))
        · exact augment_start_not_mem_rhs G hp hrhs
        · exact not_nt_mem_ofTerminals none w hw

/-- No handle in `augment G` can ever reduce back to `[Sym.nt none]`. -/
theorem augment_handle_ne_start {N T : Type} (G : LRGrammar N T)
    {α : List (Sym (Option N) T)} {p : ProdRule (Option N) T} {w : List T}
    (hh : IsHandle (augment G) α p w) :
    α ++ p.rhs ++ ofTerminals w ≠ [Sym.nt none] := by
  intro hEq
  have hmem : Sym.nt (none : Option N) ∈ α ++ p.rhs ++ ofTerminals w := by
    rw [hEq]; simp
  simp only [List.mem_append] at hmem
  rcases hmem with (hα | hrhs) | hw
  · have hne : α ++ [Sym.nt p.lhs] ++ ofTerminals w ≠ [Sym.nt none] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
      have hα0 : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hα0] at hα; exact List.not_mem_nil hα
    exact augment_not_none_mem_of_ne G hh.2 hne
      (List.mem_append_left _ (List.mem_append_left _ hα))
  · exact augment_start_not_mem_rhs G hh.1 hrhs
  · exact not_nt_mem_ofTerminals none w hw

/-- Every symbol string not containing `Sym.nt none` is the lift of a unique symbol string
over `N`. -/
theorem exists_liftSyms_of_not_none {N T : Type} {s : List (Sym (Option N) T)}
    (h : Sym.nt (none : Option N) ∉ s) :
    ∃ s₀ : List (Sym N T), s = liftSyms s₀ := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
      have hxs : Sym.nt (none : Option N) ∉ xs := fun hm => h (by simp [hm])
      rcases ih hxs with ⟨s₀, rfl⟩
      cases x with
      | tm a => exact ⟨Sym.tm a :: s₀, rfl⟩
      | nt opt =>
          cases opt with
          | none => exact False.elim (h (by simp))
          | some A => exact ⟨Sym.nt A :: s₀, rfl⟩

/-- Lifting a rightmost step in `G` yields a rightmost step in `augment G`. -/
theorem RightmostStep.lift_augment {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (h : RightmostStep G u v) :
    RightmostStep (augment G) (liftSyms u) (liftSyms v) := by
  rcases h with ⟨α, p, w, hp, rfl, rfl⟩
  refine ⟨liftSyms α, liftProd p, w, ?_, ?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hp)
  · simp [liftSyms, liftProd, liftSym, List.map_append, ← liftSyms_ofTerminals (N := N) w]
  · simp [liftSyms, liftProd, List.map_append, ← liftSyms_ofTerminals (N := N) w]

/-- Lifting a rightmost derivation in `G` yields a rightmost derivation in `augment G`. -/
theorem RightmostDeriv.lift_augment {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (h : RightmostDeriv G u v) :
    RightmostDeriv (augment G) (liftSyms u) (liftSyms v) := by
  induction h with
  | refl => exact RightmostDeriv.refl _
  | snoc _ hstep ih => exact RightmostDeriv.snoc ih hstep.lift_augment

/-- Lifting a valid rightmost trace in `G` prepends the augmented start rule
`none → some G.start` and maps every step via `liftRMStep`. -/
theorem ValidRMTrace.lift_augment {N T : Type} {G : LRGrammar N T}
    {steps : List (RMStep N T)} {u : List (Sym N T)}
    (h : ValidRMTrace G steps [Sym.nt G.start] u) :
    ValidRMTrace (augment G)
      (⟨[], ⟨none, [Sym.nt (some G.start)]⟩, []⟩ :: steps.map liftRMStep)
      [Sym.nt none] (liftSyms u) := by
  generalize hstart : [Sym.nt G.start] = s0 at h
  induction h with
  | nil u' =>
      subst hstart
      have h0 :
          ValidRMTrace (augment G) ([] ++ [⟨[], ⟨none, [Sym.nt (some G.start)]⟩, []⟩])
            [Sym.nt none] ([] ++ [Sym.nt (some G.start)] ++ ofTerminals []) :=
        ValidRMTrace.snoc ⟨[], ⟨none, [Sym.nt (some G.start)]⟩, []⟩ (by simp [augment])
          (ValidRMTrace.nil [Sym.nt none])
      simpa [liftSyms, liftSym] using h0
  | @snoc steps' _ s hs hprev ih =>
      have h1 :
          ⟨[], ⟨none, [Sym.nt (some G.start)]⟩, []⟩ :: (steps' ++ [s]).map liftRMStep =
            (⟨[], ⟨none, [Sym.nt (some G.start)]⟩, []⟩ :: steps'.map liftRMStep) ++
              [liftRMStep s] := by
        simp [List.map_append]
      have h2 :
          liftSyms (s.pre ++ [Sym.nt s.rule.lhs] ++ ofTerminals s.suf) =
            (liftRMStep s).pre ++ [Sym.nt (liftRMStep s).rule.lhs] ++
              ofTerminals (liftRMStep s).suf := by
        simp [liftSyms, liftRMStep, liftProd, liftSym, List.map_append,
          ← liftSyms_ofTerminals (N := N) s.suf]
      have h3 :
          liftSyms (s.pre ++ s.rule.rhs ++ ofTerminals s.suf) =
            (liftRMStep s).pre ++ (liftRMStep s).rule.rhs ++
              ofTerminals (liftRMStep s).suf := by
        simp [liftSyms, liftRMStep, liftProd, List.map_append,
          ← liftSyms_ofTerminals (N := N) s.suf]
      rw [h1, h3]
      exact ValidRMTrace.snoc (liftRMStep s)
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)) (h2 ▸ ih hstart)

/-- Unlifting a rightmost step in `augment G` whose source contains no `Sym.nt none` yields
a rightmost step in `G`. -/
theorem unlift_rightmostStep {N T : Type} {G : LRGrammar N T}
    {u : List (Sym N T)} {v : List (Sym (Option N) T)}
    (h : RightmostStep (augment G) (liftSyms u) v) :
    ∃ v₀ : List (Sym N T), v = liftSyms v₀ ∧ RightmostStep G u v₀ := by
  rcases h with ⟨α, p, w, hp, hu, rfl⟩
  have hnotnone : Sym.nt (none : Option N) ∉ liftSyms u := not_none_mem_liftSyms u
  have hp_not_none : p.lhs ≠ none := by
    intro hnone
    apply hnotnone
    rw [hu, hnone]
    simp
  simp only [augment, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨p₀, hp₀, rfl⟩
  · exact False.elim (hp_not_none rfl)
  · have hα_not_none : Sym.nt (none : Option N) ∉ α := by
      intro hm
      exact hnotnone (hu ▸ List.mem_append_left _ (List.mem_append_left _ hm))
    rcases exists_liftSyms_of_not_none hα_not_none with ⟨α₀, rfl⟩
    have hu0 : u = α₀ ++ [Sym.nt p₀.lhs] ++ ofTerminals w := by
      apply liftSyms_injective
      rw [hu]
      simp [liftSyms, liftProd, liftSym, List.map_append, ← liftSyms_ofTerminals (N := N) w]
    refine ⟨α₀ ++ p₀.rhs ++ ofTerminals w, ?_, ⟨α₀, p₀, w, hp₀, hu0, rfl⟩⟩
    simp [liftSyms, liftProd, List.map_append, ← liftSyms_ofTerminals (N := N) w]

/-- Every non-trivial rightmost derivation in `augment G` from `[Sym.nt none]` factors through
a rightmost derivation in `G` from `[Sym.nt G.start]`. -/
theorem unlift_augment_deriv {N T : Type} {G : LRGrammar N T}
    {v : List (Sym (Option N) T)}
    (h : RightmostDeriv (augment G) [Sym.nt none] v)
    (hne : v ≠ [Sym.nt none]) :
    ∃ v₀ : List (Sym N T), v = liftSyms v₀ ∧ RightmostDeriv G [Sym.nt G.start] v₀ := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @snoc u z huv hstep ih =>
      by_cases hu0 : u = [Sym.nt none]
      · subst hu0
        rcases hstep with ⟨α, p, w, hp, hEq, rfl⟩
        have hlen := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
        have hα : α = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hα; subst hw
        simp only [List.nil_append, ofTerminals_nil, List.append_nil, List.cons.injEq,
          Sym.nt.injEq, and_true] at hEq
        simp only [augment, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨q, _, rfl⟩
        · exact ⟨[Sym.nt G.start], by simp [liftSyms, liftSym], RightmostDeriv.refl _⟩
        · simp [liftProd] at hEq
      · rcases ih hu0 with ⟨u₀, rfl, hd0⟩
        rcases unlift_rightmostStep hstep with ⟨z₀, rfl, hstep0⟩
        exact ⟨z₀, rfl, RightmostDeriv.snoc hd0 hstep0⟩

/-- Augmenting `G` preserves the generated terminal language exactly. -/
theorem augment_language_eq {N T : Type} (G : LRGrammar N T) :
    language (augment G) = language G := by
  ext w
  constructor
  · intro hw
    have hne : ofTerminals (N := Option N) w ≠ [Sym.nt none] := by
      intro h
      exact not_nt_mem_ofTerminals (none : Option N) w (by rw [h]; simp)
    rcases unlift_augment_deriv hw hne with ⟨v₀, hv₀, hd⟩
    have hv : v₀ = ofTerminals w := by
      apply liftSyms_injective
      rw [← hv₀, liftSyms_ofTerminals]
    rw [hv] at hd
    exact hd
  · intro hw
    have hstep : RightmostStep (augment G) [Sym.nt none] [Sym.nt (some G.start)] :=
      ⟨[], ⟨none, [Sym.nt (some G.start)]⟩, [], by simp [augment], rfl, rfl⟩
    have hlift := hw.lift_augment
    rw [liftSyms_ofTerminals] at hlift
    exact RightmostDeriv.head hstep hlift

/-- The `k`-symbol terminal lookahead prefix `firstK k w = w.take k`.
Because `List.take k` leaves words of length `< k` unpadded, `firstK k w = firstK k y` holds
if and only if `w` and `y` agree on their first `k` symbols when padded with endmarker `$`. -/
def firstK {T : Type} (k : ℕ) (w : List T) : List T :=
  w.take k

/-- Monotonicity of `firstK` equality: agreeing on `k + 1` symbols implies agreeing on `k`. -/
theorem firstK_eq_of_succ {T : Type} {k : ℕ} {w y : List T}
    (h : firstK (k + 1) w = firstK (k + 1) y) :
    firstK k w = firstK k y := by
  unfold firstK at *
  have := congrArg (List.take k) h
  simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k)] using this

/-- Monotonicity of `firstK` equality for arbitrary `k₁ ≤ k₂`. -/
theorem firstK_eq_of_le {T : Type} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {w y : List T}
    (h : firstK k₂ w = firstK k₂ y) :
    firstK k₁ w = firstK k₁ y := by
  unfold firstK at *
  have := congrArg (List.take k₁) h
  simpa [List.take_take, Nat.min_eq_left hle] using this

/-- Knuth's core `LR(k)` handle-uniqueness property on a grammar `G` directly: whenever two
handles `(α, p₁, w)` and `(γ, p₂, x)` satisfy `α ++ p₁.rhs ++ y = γ ++ p₂.rhs ++ x` with
matching `k`-symbol lookahead `firstK k w = firstK k y`, the handle position and production
must coincide (`α = γ ∧ p₁ = p₂`). -/
def IsLRkCore {N T : Type} (G : LRGrammar N T) (k : ℕ) : Prop :=
  ∀ (α γ : List (Sym N T)) (p₁ p₂ : ProdRule N T) (w x y : List T),
    IsHandle G α p₁ w →
    IsHandle G γ p₂ x →
    α ++ p₁.rhs ++ ofTerminals y = γ ++ p₂.rhs ++ ofTerminals x →
    firstK k w = firstK k y →
    α = γ ∧ p₁ = p₂

/-- Knuth's `LR(k)` grammar property (1965, p. 610): a context-free grammar `G` is `LR(k)` iff
its augmented grammar `augment G` satisfies `IsLRkCore (augment G) k`. -/
def IsLRk {N T : Type} (G : LRGrammar N T) (k : ℕ) : Prop :=
  IsLRkCore (augment G) k

/-- `LR(0)` grammar specialization (`IsLRk G 0`). -/
abbrev IsLR0 {N T : Type} (G : LRGrammar N T) : Prop := IsLRk G 0

/-- `LR(1)` grammar specialization (`IsLRk G 1`). -/
abbrev IsLR1 {N T : Type} (G : LRGrammar N T) : Prop := IsLRk G 1

/-- Monotonicity of `IsLRkCore`: every `LR(k)` core grammar is `LR(k + 1)`. -/
theorem lrkCore_mono {N T : Type} {G : LRGrammar N T} {k : ℕ}
    (h : IsLRkCore G k) : IsLRkCore G (k + 1) :=
  fun α γ p₁ p₂ w x y h₁ h₂ hEq hfk => h α γ p₁ p₂ w x y h₁ h₂ hEq (firstK_eq_of_succ hfk)

/-- Monotonicity `LR(k) ⊆ LR(k + 1)`: every `LR(k)` grammar is `LR(k + 1)`. -/
theorem lrk_mono {N T : Type} {G : LRGrammar N T} {k : ℕ}
    (h : IsLRk G k) : IsLRk G (k + 1) :=
  lrkCore_mono h

/-- Generalized monotonicity: if `k₁ ≤ k₂`, every `LR(k₁)` grammar is `LR(k₂)`. -/
theorem lrk_of_le {N T : Type} {G : LRGrammar N T} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : IsLRk G k₁) : IsLRk G k₂ :=
  fun α γ p₁ p₂ w x y h₁ h₂ hEq hfk => h α γ p₁ p₂ w x y h₁ h₂ hEq (firstK_eq_of_le hle hfk)

/-- Uniqueness of rightmost derivation traces in `augment G` whenever `IsLRk G k` holds. -/
theorem lrk_augment_trace_unique {N T : Type} {G : LRGrammar N T} {k : ℕ}
    (hLR : IsLRk G k) {u : List (Sym (Option N) T)} {steps₁ steps₂ : List (RMStep (Option N) T)}
    (h₁ : ValidRMTrace (augment G) steps₁ [Sym.nt none] u)
    (h₂ : ValidRMTrace (augment G) steps₂ [Sym.nt none] u) :
    steps₁ = steps₂ := by
  generalize hstart : [Sym.nt (none : Option N)] = s0 at h₁ h₂
  induction h₁ generalizing steps₂ with
  | nil u' =>
      have h₂' : ∃ v, v = u' ∧ ValidRMTrace (augment G) steps₂ u' v := ⟨u', rfl, h₂⟩
      rcases h₂' with ⟨v, hv, h₂'⟩
      cases h₂' with
      | nil => rfl
      | snoc s₂ hs₂ hprev₂ =>
          exfalso
          subst hstart
          exact augment_handle_ne_start G ⟨hs₂, hprev₂.toDeriv⟩ hv
  | snoc s₁ hs₁ hprev₁ ih =>
      generalize hu : s₁.pre ++ s₁.rule.rhs ++ ofTerminals s₁.suf = v at h₂
      cases h₂ with
      | nil =>
          exfalso
          subst hstart
          exact augment_handle_ne_start G ⟨hs₁, hprev₁.toDeriv⟩ hu
      | snoc s₂ hs₂ hprev₂ =>
          subst hstart
          have ⟨hpre, hrule⟩ := hLR s₁.pre s₂.pre s₁.rule s₂.rule s₁.suf s₂.suf s₁.suf
            ⟨hs₁, hprev₁.toDeriv⟩ ⟨hs₂, hprev₂.toDeriv⟩ hu rfl
          have hsuf : s₁.suf = s₂.suf := by
            rw [hpre, hrule] at hu
            exact ofTerminals_injective (List.append_cancel_left hu)
          have hs_eq : s₁ = s₂ := by
            cases s₁; cases s₂
            simp only [RMStep.mk.injEq] at *
            exact ⟨hpre, hrule, hsuf⟩
          subst hs_eq
          have hprev_eq := ih rfl hprev₂
          rw [hprev_eq]

/-- **Unambiguity of `LR(k)` Grammars (Knuth 1965):** Every `LR(k)` grammar has at most one
rightmost derivation trace for any sentential form (in particular for every terminal string). -/
theorem lrk_unambiguous {N T : Type} {G : LRGrammar N T} {k : ℕ}
    (hLR : IsLRk G k) {u : List (Sym N T)} {steps₁ steps₂ : List (RMStep N T)}
    (h₁ : ValidRMTrace G steps₁ [Sym.nt G.start] u)
    (h₂ : ValidRMTrace G steps₂ [Sym.nt G.start] u) :
    steps₁ = steps₂ := by
  have hEq := lrk_augment_trace_unique hLR h₁.lift_augment h₂.lift_augment
  have hmap := (List.cons.inj hEq).2
  exact List.map_injective_iff.mpr liftRMStep_injective hmap

/-- **Prefix-Free Property of `LR(0)` Languages (Knuth 1965):** Every `LR(0)` grammar generates
a prefix-free language: if both `w` and `w ++ v` belong to `language G`, then `v = []`. -/
theorem lr0_prefix_free {N T : Type} {G : LRGrammar N T} (hLR0 : IsLR0 G)
    {w v : List T} (hw : w ∈ language G) (hwv : w ++ v ∈ language G) :
    v = [] := by
  by_contra hv
  have h1 : RightmostDeriv (augment G) [Sym.nt none] (ofTerminals w) := by
    change w ∈ language (augment G)
    rwa [augment_language_eq]
  have h2 : RightmostDeriv (augment G) [Sym.nt none] (ofTerminals w ++ ofTerminals v) := by
    rw [← ofTerminals_append]
    change w ++ v ∈ language (augment G)
    rwa [augment_language_eq]
  suffices ∀ {u : List (Sym (Option N) T)},
      RightmostDeriv (augment G) [Sym.nt none] u →
      RightmostDeriv (augment G) [Sym.nt none] (u ++ ofTerminals v) →
      False from this h1 h2
  intro u hu huv
  induction hu with
  | refl =>
      have hne : [Sym.nt (none : Option N)] ++ ofTerminals v ≠ [Sym.nt none] := by
        intro hEq
        have hlen := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
        exact hv (List.eq_nil_of_length_eq_zero (by omega))
      have hnot := augment_not_none_mem_of_ne G huv hne
      exact hnot (by simp)
  | @snoc prev cur hprev hstep ih =>
      rcases hstep with ⟨α₁, p₁, w₁, hp₁, rfl, rfl⟩
      have hne2 : (α₁ ++ p₁.rhs ++ ofTerminals w₁) ++ ofTerminals v ≠ [Sym.nt none] := by
        intro hEq
        have hlen := congrArg List.length hEq
        simp only [List.length_append, ofTerminals_length, List.length_singleton] at hlen
        have h1v : 1 ≤ v.length :=
          Nat.pos_of_ne_zero (fun h0 => hv (List.eq_nil_of_length_eq_zero h0))
        have hnil : α₁ ++ p₁.rhs ++ ofTerminals w₁ = [] :=
          List.eq_nil_of_length_eq_zero (by simp only [List.length_append, ofTerminals_length]; omega)
        rw [hnil, List.nil_append] at hEq
        exact not_nt_mem_ofTerminals (none : Option N) v (by rw [hEq]; simp)
      generalize ht : (α₁ ++ p₁.rhs ++ ofTerminals w₁) ++ ofTerminals v = target at huv
      cases huv with
      | refl => exact hne2 ht
      | snoc hprev2 hstep2 =>
          rcases hstep2 with ⟨α₂, p₂, w₂, hp₂, rfl, hEq⟩
          have hEq' : α₁ ++ p₁.rhs ++ ofTerminals (w₁ ++ v) =
              α₂ ++ p₂.rhs ++ ofTerminals w₂ := by
            simpa [List.append_assoc, ofTerminals_append] using ht.trans hEq
          have ⟨hα, hp⟩ := hLR0 α₁ α₂ p₁ p₂ w₁ w₂ (w₁ ++ v)
            ⟨hp₁, hprev⟩ ⟨hp₂, hprev2⟩ hEq' rfl
          subst hα; subst hp
          have hw2 : w₁ ++ v = w₂ :=
            ofTerminals_injective (List.append_cancel_left hEq')
          subst hw2
          apply ih
          simpa [List.append_assoc, ofTerminals_append] using hprev2

/-! ## Section 4: Decidable Productivity and `FIRST_k` Sets -/

/-- A sentential form `s` can derive some terminal word via rightmost steps. -/
def CanDeriveTerminal {N T : Type} (G : LRGrammar N T) (s : List (Sym N T)) : Prop :=
  ∃ w : List T, RightmostDeriv G s (ofTerminals w)

/-- A sentential form derives a terminal word iff every symbol in it derives a terminal word. -/
theorem canDeriveTerminal_iff_forall_mem {N T : Type} (G : LRGrammar N T)
    (s : List (Sym N T)) :
    CanDeriveTerminal G s ↔ ∀ x ∈ s, CanDeriveTerminal G [x] := by
  induction s with
  | nil =>
      exact ⟨fun _ _ hx => False.elim (List.not_mem_nil hx),
        fun _ => ⟨[], RightmostDeriv.refl []⟩⟩
  | cons x xs ih =>
      constructor
      · rintro ⟨w, hw⟩ y hy
        have hsplit := rightmostDeriv_append_to_ofTerminals (s₁ := [x]) (s₂ := xs) hw
        rcases hsplit with ⟨w₁, w₂, _, h1, h2⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · exact ⟨w₁, h1⟩
        · exact ih.mp ⟨w₂, h2⟩ y hmem
      · intro hall
        rcases hall x (by simp) with ⟨w₁, h1⟩
        rcases ih.mpr (fun y hy => hall y (by simp [hy])) with ⟨w₂, h2⟩
        exact ⟨w₁ ++ w₂, h1.append_ofTerminals h2⟩

/-- One step of the monotone productivity operator over production indices `Fin G.prods.length`. -/
def productiveStep {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    (S : Finset (Fin G.prods.length)) : Finset (Fin G.prods.length) :=
  S ∪ Finset.univ.filter (fun i =>
    (G.prods[i]).rhs.all fun
      | .tm _ => true
      | .nt A => decide (∃ j ∈ S, (G.prods[j]).lhs = A))

/-- Exact set of productive rule indices of `G`, computed as a finite least fixed point. -/
def productiveRuleIdx {N T : Type} [DecidableEq N] (G : LRGrammar N T) :
    Finset (Fin G.prods.length) :=
  lfpFinset (productiveStep G)

/-- Computable test for whether a symbol `x` can derive a terminal string in `G`. -/
def canDeriveSymBool {N T : Type} [DecidableEq N] (G : LRGrammar N T) : Sym N T → Bool
  | .tm _ => true
  | .nt A => decide (∃ j ∈ productiveRuleIdx G, (G.prods[j]).lhs = A)

/-- Computable test for whether a sentential form `s` can derive a terminal string in `G`. -/
def canDeriveTerminalBool {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    (s : List (Sym N T)) : Bool :=
  s.all (canDeriveSymBool G)

private theorem productiveStep_infl {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    (S : Finset (Fin G.prods.length)) :
    S ⊆ productiveStep G S :=
  Finset.subset_union_left

private theorem productiveStep_mono {N T : Type} [DecidableEq N] (G : LRGrammar N T) :
    Monotone (productiveStep G) := by
  intro S₁ S₂ hsub i hi
  simp only [productiveStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    List.all_eq_true] at hi ⊢
  rcases hi with h1 | h2
  · exact Or.inl (hsub h1)
  · right
    intro x hx
    have h2x := h2 x hx
    cases x with
    | tm a => rfl
    | nt A =>
        simp only [decide_eq_true_eq] at h2x ⊢
        rcases h2x with ⟨j, hj, hA⟩
        exact ⟨j, hsub hj, hA⟩

/-- Soundness of `productiveRuleIdx`: every rule index in `productiveRuleIdx G` has a
productive right-hand side (hence its left-hand side derives a terminal string). -/
theorem productiveRuleIdx_sound {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    {i : Fin G.prods.length} (hi : i ∈ productiveRuleIdx G) :
    CanDeriveTerminal G [Sym.nt (G.prods[i]).lhs] := by
  classical
  let target : Finset (Fin G.prods.length) :=
    Finset.univ.filter (fun idx => CanDeriveTerminal G [Sym.nt (G.prods[idx]).lhs])
  have hsub : productiveRuleIdx G ⊆ target := by
    apply lfpFinset_least (productiveStep G) (productiveStep_mono G)
    intro k hk
    simp only [productiveStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      List.all_eq_true] at hk
    rcases hk with h1 | h2
    · exact h1
    · simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrhs : CanDeriveTerminal G (G.prods[k]).rhs := by
        rw [canDeriveTerminal_iff_forall_mem]
        intro x hx
        have h2x := h2 x hx
        cases x with
        | tm a => exact ⟨[a], RightmostDeriv.refl [Sym.tm a]⟩
        | nt A =>
            simp only [decide_eq_true_eq] at h2x
            rcases h2x with ⟨j, hj, hA⟩
            simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rwa [← hA]
      rcases hrhs with ⟨w, hw⟩
      have hstep : RightmostStep G [Sym.nt (G.prods[k]).lhs] (G.prods[k]).rhs :=
        ⟨[], G.prods[k], [], List.getElem_mem k.isLt, rfl, by simp⟩
      exact ⟨w, RightmostDeriv.head hstep hw⟩
  have hmem := hsub hi
  simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

/-- Completeness of `canDeriveTerminalBool`: every sentential form deriving a terminal string
passes `canDeriveTerminalBool G`. -/
theorem canDeriveTerminalBool_complete {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    {s : List (Sym N T)} (h : CanDeriveTerminal G s) :
    canDeriveTerminalBool G s = true := by
  rcases h with ⟨w, hw⟩
  rcases rightmostDeriv_iff_exists_derivN.mp hw with ⟨n, hn⟩
  clear hw
  induction n generalizing s w with
  | zero =>
      generalize hv : ofTerminals (N := N) w = v at hn
      cases hn with
      | zero =>
          subst hv
          simp only [canDeriveTerminalBool, List.all_eq_true]
          intro x hx
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rfl
  | succ k ih =>
      cases hn with
      | succ hstep hrest =>
          have ih' := ih w hrest
          rcases hstep with ⟨α, p, wt, hp, rfl, rfl⟩
          simp only [canDeriveTerminalBool, List.all_append, Bool.and_eq_true] at ih' ⊢
          rcases ih' with ⟨⟨hα, hrhs⟩, hwt⟩
          refine ⟨⟨hα, ?_⟩, hwt⟩
          simp only [List.all_cons, List.all_nil, Bool.and_true, canDeriveSymBool,
            decide_eq_true_eq]
          rcases List.getElem_of_mem hp with ⟨idx, hlt, hidx⟩
          refine ⟨⟨idx, hlt⟩, ?_, hidx ▸ rfl⟩
          rw [productiveRuleIdx, ← lfpFinset_fixed (productiveStep G) (productiveStep_infl G)]
          simp only [productiveStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, List.all_eq_true]
          right
          intro x hx
          have hmem : canDeriveSymBool G x = true := by
            simp only [List.all_eq_true] at hrhs
            exact hrhs x (hidx ▸ hx)
          cases x with
          | tm a => rfl
          | nt A => exact hmem

/-- Exact equivalence between computable `canDeriveTerminalBool G s` and semantic
`CanDeriveTerminal G s`. -/
theorem canDeriveTerminalBool_iff {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    (s : List (Sym N T)) :
    canDeriveTerminalBool G s = true ↔ CanDeriveTerminal G s := by
  constructor
  · intro h
    rw [canDeriveTerminal_iff_forall_mem]
    simp only [canDeriveTerminalBool, List.all_eq_true] at h
    intro x hx
    have hx' := h x hx
    cases x with
    | tm a => exact ⟨[a], RightmostDeriv.refl [Sym.tm a]⟩
    | nt A =>
        simp only [canDeriveSymBool, decide_eq_true_eq] at hx'
        rcases hx' with ⟨j, hj, rfl⟩
        exact productiveRuleIdx_sound G hj
  · exact canDeriveTerminalBool_complete G

/-! ### Bounded `k`-Symbol Lookaheads and Exact `FIRST_k` Sets -/

/-- The finite set of all lists over `T` of length at most `k`. -/
def allListsLe {T : Type} [Fintype T] [DecidableEq T] : ℕ → Finset (List T)
  | 0 => {[]}
  | k + 1 =>
      insert [] ((Finset.univ : Finset T).biUnion fun a =>
        (allListsLe k).image (fun l => a :: l))

/-- Membership characterization for `allListsLe`. -/
theorem mem_allListsLe {T : Type} [Fintype T] [DecidableEq T] :
    ∀ (k : ℕ) (l : List T), l ∈ allListsLe (T := T) k ↔ l.length ≤ k
  | 0, [] => by simp [allListsLe]
  | 0, a :: l => by simp [allListsLe]
  | k + 1, [] => by simp [allListsLe]
  | k + 1, a :: l => by
      simp only [allListsLe, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨b, l', hl', rfl, rfl⟩
        have := (mem_allListsLe k l').mp hl'
        omega
      · intro hlen
        exact ⟨a, l, (mem_allListsLe k l).mpr (by omega), rfl, rfl⟩

/-- A `k`-symbol lookahead word (terminal list of length at most `k`). -/
abbrev Lookahead (k : ℕ) (T : Type) := { l : List T // l.length ≤ k }

/-- Explicit `Fintype` instance on `Lookahead k T` whenever `[Fintype T] [DecidableEq T]`. -/
instance instFintypeLookahead {k : ℕ} {T : Type} [Fintype T] [DecidableEq T] :
    Fintype (Lookahead k T) :=
  Fintype.ofEquiv { l : List T // l ∈ allListsLe (T := T) k }
    { toFun := fun x => ⟨x.1, (mem_allListsLe k x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (mem_allListsLe k x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Truncate any terminal word `w` to a `Lookahead k T`. -/
def toLookahead {T : Type} (k : ℕ) (w : List T) : Lookahead k T :=
  ⟨firstK k w, List.length_take_le k w⟩

/-- The empty `k`-symbol lookahead (representing end-of-input `$` when `k ≥ 1`). -/
def emptyLookahead {T : Type} (k : ℕ) : Lookahead k T :=
  ⟨[], Nat.zero_le k⟩

/-- Bounded `k`-symbol concatenation of two lookaheads: `u ⊕_k v = (u ++ v).take k`. -/
def concatK {T : Type} (k : ℕ) (u v : Lookahead k T) : Lookahead k T :=
  ⟨(u.1 ++ v.1).take k, List.length_take_le k _⟩

/-- `concatK` agrees with `firstK` of concatenated terminal words. -/
theorem concatK_toLookahead {T : Type} (k : ℕ) (w₁ w₂ : List T) :
    concatK k (toLookahead k w₁) (toLookahead k w₂) = toLookahead k (w₁ ++ w₂) := by
  apply Subtype.ext
  change (w₁.take k ++ w₂.take k).take k = (w₁ ++ w₂).take k
  rw [List.take_append, List.take_append, List.take_take, Nat.min_self,
      List.length_take, List.take_take]
  have hmin : min (k - min k w₁.length) k = k - min k w₁.length := Nat.min_eq_left (by omega)
  rw [hmin]
  by_cases h : k ≤ w₁.length
  · rw [Nat.min_eq_left h, Nat.sub_self, Nat.sub_eq_zero_of_le h]
  · have hlt : w₁.length < k := Nat.lt_of_not_ge h
    rw [Nat.min_eq_right (Nat.le_of_lt hlt)]

/-- Associativity of `concatK`. -/
theorem concatK_assoc {T : Type} (k : ℕ) (u v w : Lookahead k T) :
    concatK k (concatK k u v) w = concatK k u (concatK k v w) := by
  have h1 := concatK_toLookahead k u.1 v.1
  have h2 := concatK_toLookahead k (u.1 ++ v.1) w.1
  have h3 := concatK_toLookahead k v.1 w.1
  have h4 := concatK_toLookahead k u.1 (v.1 ++ w.1)
  have hu : toLookahead k u.1 = u := Subtype.ext (List.take_of_length_le u.2)
  have hv : toLookahead k v.1 = v := Subtype.ext (List.take_of_length_le v.2)
  have hw : toLookahead k w.1 = w := Subtype.ext (List.take_of_length_le w.2)
  rw [hu, hv] at h1
  rw [hv, hw] at h3
  rw [← h1, hw] at h2
  rw [hu, ← h3] at h4
  rw [h2, h4, List.append_assoc]

/-- Left identity of `concatK`. -/
theorem concatK_empty_left {T : Type} (k : ℕ) (u : Lookahead k T) :
    concatK k (emptyLookahead k) u = u :=
  Subtype.ext (by simp [concatK, emptyLookahead, List.take_of_length_le u.2])

/-- Right identity of `concatK`. -/
theorem concatK_empty_right {T : Type} (k : ℕ) (u : Lookahead k T) :
    concatK k u (emptyLookahead k) = u :=
  Subtype.ext (by simp [concatK, emptyLookahead, List.take_of_length_le u.2])

/-- Evaluate `FIRST_k` of a sentential form `s` using a current table `F` of `(ruleIdx, lookahead)`
pairs. -/
def firstKOfSyms {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T) (k : ℕ)
    (F : Finset (Fin G.prods.length × Lookahead k T)) :
    List (Sym N T) → Finset (Lookahead k T)
  | [] => {emptyLookahead k}
  | .tm a :: rest =>
      (firstKOfSyms G k F rest).image (concatK k (toLookahead k [a]))
  | .nt A :: rest =>
      let firstA : Finset (Lookahead k T) :=
        (F.filter (fun p => (G.prods[p.1]).lhs = A)).image Prod.snd
      firstA.biUnion fun u => (firstKOfSyms G k F rest).image (concatK k u)

private theorem firstKOfSyms_mono {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) {F₁ F₂ : Finset (Fin G.prods.length × Lookahead k T)}
    (hsub : F₁ ⊆ F₂) :
    ∀ s, firstKOfSyms G k F₁ s ⊆ firstKOfSyms G k F₂ s
  | [] => Finset.Subset.refl _
  | .tm a :: rest => Finset.image_subset_image (firstKOfSyms_mono G k hsub rest)
  | .nt A :: rest => by
      intro x hx
      simp only [firstKOfSyms, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hx ⊢
      rcases hx with ⟨u, ⟨⟨i, u'⟩, ⟨hmem, hA⟩, rfl⟩, v, hv, rfl⟩
      exact ⟨u', ⟨⟨i, u'⟩, ⟨hsub hmem, hA⟩, rfl⟩, v, firstKOfSyms_mono G k hsub rest hv, rfl⟩

/-- One step of the monotone `FIRST_k` table operator over `Fin G.prods.length × Lookahead k T`. -/
def firstKStep {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T) (k : ℕ)
    (F : Finset (Fin G.prods.length × Lookahead k T)) :
    Finset (Fin G.prods.length × Lookahead k T) :=
  F ∪ (Finset.univ : Finset (Fin G.prods.length)).biUnion fun i =>
    (firstKOfSyms G k F (G.prods[i]).rhs).image (fun u => (i, u))

private theorem firstKStep_infl {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (F : Finset (Fin G.prods.length × Lookahead k T)) :
    F ⊆ firstKStep G k F :=
  Finset.subset_union_left

private theorem firstKStep_mono {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    Monotone (firstKStep G k) := by
  intro F₁ F₂ hsub p hp
  simp only [firstKStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hp ⊢
  rcases hp with h1 | ⟨i, u, hu, rfl⟩
  · exact Or.inl (hsub h1)
  · exact Or.inr ⟨i, u, firstKOfSyms_mono G k hsub _ hu, rfl⟩

/-- Exact `FIRST_k` fixed-point table for all productions of `G`. -/
def firstKTable {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    Finset (Fin G.prods.length × Lookahead k T) :=
  lfpFinset (firstKStep G k)

/-- Exact computable `FIRST_k` set of any sentential form `s` in `G`. -/
def firstKSet {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (s : List (Sym N T)) : Finset (Lookahead k T) :=
  firstKOfSyms G k (firstKTable G k) s

private theorem mem_firstKOfSyms_append {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (F : Finset (Fin G.prods.length × Lookahead k T))
    (s₁ s₂ : List (Sym N T)) (z : Lookahead k T) :
    z ∈ firstKOfSyms G k F (s₁ ++ s₂) ↔
      ∃ u ∈ firstKOfSyms G k F s₁, ∃ v ∈ firstKOfSyms G k F s₂, z = concatK k u v := by
  induction s₁ generalizing z with
  | nil =>
      simp only [List.nil_append, firstKOfSyms, Finset.mem_singleton]
      constructor
      · intro hz; exact ⟨emptyLookahead k, rfl, z, hz, (concatK_empty_left k z).symm⟩
      · rintro ⟨_, rfl, v, hv, rfl⟩; rwa [concatK_empty_left]
  | cons x xs ih =>
      cases x with
      | tm a =>
          simp only [List.cons_append, firstKOfSyms, Finset.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases (ih w).mp hw with ⟨u, hu, v, hv, rfl⟩
            exact ⟨concatK k (toLookahead k [a]) u, ⟨u, hu, rfl⟩, v, hv,
              (concatK_assoc k _ u v).symm⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
            exact ⟨concatK k u v, (ih _).mpr ⟨u, hu, v, hv, rfl⟩,
              (concatK_assoc k _ u v).symm⟩
      | nt A =>
          simp only [List.cons_append, firstKOfSyms, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨u₁, hu₁, w, hw, rfl⟩
            rcases (ih w).mp hw with ⟨u₂, hu₂, v, hv, rfl⟩
            exact ⟨concatK k u₁ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, v, hv,
              (concatK_assoc k u₁ u₂ v).symm⟩
          · rintro ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, v, hv, rfl⟩
            exact ⟨u₁, hu₁, concatK k u₂ v, (ih _).mpr ⟨u₂, hu₂, v, hv, rfl⟩,
              (concatK_assoc k u₁ u₂ v).symm⟩

/-- Soundness of `firstKTable`: every `(i, u) ∈ firstKTable G k` is witnessed by a terminal
derivation from `[Sym.nt (G.prods[i]).lhs]` with `k`-prefix `u`. -/
theorem firstKTable_sound {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) {i : Fin G.prods.length} {u : Lookahead k T}
    (hmem : (i, u) ∈ firstKTable G k) :
    ∃ w : List T, RightmostDeriv G [Sym.nt (G.prods[i]).lhs] (ofTerminals w) ∧
      toLookahead k w = u := by
  classical
  let target : Finset (Fin G.prods.length × Lookahead k T) :=
    Finset.univ.filter (fun p =>
      ∃ w : List T, RightmostDeriv G [Sym.nt (G.prods[p.1]).lhs] (ofTerminals w) ∧
        toLookahead k w = p.2)
  have hsyms : ∀ s u', u' ∈ firstKOfSyms G k target s →
      ∃ w : List T, RightmostDeriv G s (ofTerminals w) ∧ toLookahead k w = u' := by
    intro s
    induction s with
    | nil =>
        intro u' hu'
        simp only [firstKOfSyms, Finset.mem_singleton] at hu'
        subst hu'
        exact ⟨[], RightmostDeriv.refl [],
          Subtype.ext (by simp [toLookahead, emptyLookahead, firstK])⟩
    | cons x xs ih =>
        intro u' hu'
        cases x with
        | tm a =>
            simp only [firstKOfSyms, Finset.mem_image] at hu'
            rcases hu' with ⟨v, hv, rfl⟩
            rcases ih v hv with ⟨w, hw, rfl⟩
            exact ⟨a :: w, hw.append_left [Sym.tm a], (concatK_toLookahead k [a] w).symm⟩
        | nt A =>
            simp only [firstKOfSyms, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_filter] at hu'
            rcases hu' with ⟨u₁, ⟨⟨j, u₁'⟩, ⟨hj, hA⟩, rfl⟩, v, hv, rfl⟩
            simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hj with ⟨w₁, hw₁, rfl⟩
            rcases ih v hv with ⟨w₂, hw₂, rfl⟩
            rw [hA] at hw₁
            exact ⟨w₁ ++ w₂, hw₁.append_ofTerminals hw₂, (concatK_toLookahead k w₁ w₂).symm⟩
  have hsub : firstKTable G k ⊆ target := by
    apply lfpFinset_least (firstKStep G k) (firstKStep_mono G k)
    intro p hp
    simp only [firstKStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hp
    rcases hp with h1 | ⟨idx, u', hu', rfl⟩
    · exact h1
    · simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hsyms _ u' hu' with ⟨w, hw, rfl⟩
      have hstep : RightmostStep G [Sym.nt (G.prods[idx]).lhs] (G.prods[idx]).rhs :=
        ⟨[], G.prods[idx], [], List.getElem_mem idx.isLt, rfl, by simp⟩
      exact ⟨w, RightmostDeriv.head hstep hw, rfl⟩
  have ht := hsub hmem
  simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact ht

/-- Exact characterization of `firstKSet G k s`: `u ∈ firstKSet G k s` iff `s` derives some
terminal word `w` with `k`-prefix `u`. -/
theorem mem_firstKSet_iff {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (s : List (Sym N T)) (u : Lookahead k T) :
    u ∈ firstKSet G k s ↔
      ∃ w : List T, RightmostDeriv G s (ofTerminals w) ∧ toLookahead k w = u := by
  constructor
  · intro hu
    induction s generalizing u with
    | nil =>
        simp only [firstKSet, firstKOfSyms, Finset.mem_singleton] at hu
        subst hu
        exact ⟨[], RightmostDeriv.refl [],
          Subtype.ext (by simp [toLookahead, emptyLookahead, firstK])⟩
    | cons x xs ih =>
        cases x with
        | tm a =>
            simp only [firstKSet, firstKOfSyms, Finset.mem_image] at hu
            rcases hu with ⟨v, hv, rfl⟩
            rcases ih v hv with ⟨w, hw, rfl⟩
            exact ⟨a :: w, hw.append_left [Sym.tm a], (concatK_toLookahead k [a] w).symm⟩
        | nt A =>
            simp only [firstKSet, firstKOfSyms, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_filter] at hu
            rcases hu with ⟨u₁, ⟨⟨j, u₁'⟩, ⟨hj, hA⟩, rfl⟩, v, hv, rfl⟩
            rcases firstKTable_sound G k hj with ⟨w₁, hw₁, rfl⟩
            rcases ih v hv with ⟨w₂, hw₂, rfl⟩
            rw [hA] at hw₁
            exact ⟨w₁ ++ w₂, hw₁.append_ofTerminals hw₂, (concatK_toLookahead k w₁ w₂).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rcases rightmostDeriv_iff_exists_derivN.mp hw with ⟨n, hn⟩
    clear hw
    induction n generalizing s w with
    | zero =>
        generalize hs : ofTerminals (N := N) w = v at hn
        cases hn with
        | zero =>
            subst hs
            induction w with
            | nil =>
                simp only [ofTerminals_nil, firstKSet, firstKOfSyms, Finset.mem_singleton]
                exact Subtype.ext (by simp [toLookahead, emptyLookahead, firstK])
            | cons a rest ihw =>
                simp only [ofTerminals_cons, firstKSet, firstKOfSyms, Finset.mem_image]
                exact ⟨toLookahead k rest, ihw, concatK_toLookahead k [a] rest⟩
    | succ m ihm =>
        cases hn with
        | succ hstep hrest =>
            have hmem := ihm _ w hrest
            rcases hstep with ⟨α, p, wt, hp, rfl, rfl⟩
            rw [firstKSet, mem_firstKOfSyms_append] at hmem ⊢
            rcases hmem with ⟨u1, hu1, v1, hv1, hEq1⟩
            rw [mem_firstKOfSyms_append] at hu1
            rcases hu1 with ⟨uα, huα, urhs, hurhs, rfl⟩
            refine ⟨concatK k uα urhs, ?_, v1, hv1, hEq1⟩
            rw [mem_firstKOfSyms_append]
            refine ⟨uα, huα, urhs, ?_, rfl⟩
            simp only [firstKOfSyms, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_singleton]
            refine ⟨urhs, ?_, emptyLookahead k, rfl, concatK_empty_right k urhs⟩
            rcases List.getElem_of_mem hp with ⟨idx, hlt, hidx⟩
            refine ⟨(⟨idx, hlt⟩, urhs), ⟨?_, hidx ▸ rfl⟩, rfl⟩
            rw [firstKTable, ← lfpFinset_fixed (firstKStep G k) (firstKStep_infl G k)]
            simp only [firstKStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
              true_and, Finset.mem_image]
            exact Or.inr ⟨⟨idx, hlt⟩, urhs, hidx ▸ hurhs, rfl⟩

/-- `firstKSet G k s` is nonempty if and only if `CanDeriveTerminal G s`. -/
theorem firstKSet_nonempty_iff {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (s : List (Sym N T)) :
    (firstKSet G k s).Nonempty ↔ CanDeriveTerminal G s := by
  constructor
  · rintro ⟨u, hu⟩
    rcases (mem_firstKSet_iff G k s u).mp hu with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨toLookahead k w, (mem_firstKSet_iff G k s _).mpr ⟨w, hw, rfl⟩⟩

/-! ## Section 5: Canonical `LR(0)` and `LR(k)` Items, Closure, Goto, and DFAs -/

/-- A canonical `LR(0)` item `[ruleIdx, dot]` representing `A → β₁ • β₂` where
`rule = G.prods[ruleIdx]`, `β₁ = rule.rhs.take dot`, and `β₂ = rule.rhs.drop dot`.
Using `Fin` indices yields a constructive `Fintype` instance with zero assumptions on `N` or `T`. -/
structure LR0Item {N T : Type} (G : LRGrammar N T) where
  -- Index of the production in `G.prods`.
  ruleIdx : Fin G.prods.length
  -- Position of the dot (`0 ≤ dot ≤ rhs.length`).
  dot : Fin ((G.prods[ruleIdx]).rhs.length + 1)

instance instDecidableEqLR0Item {N T : Type} (G : LRGrammar N T) :
    DecidableEq (LR0Item G) := by
  intro a b
  cases a with | mk i₁ d₁ =>
  cases b with | mk i₂ d₂ =>
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hd : d₁ = d₂
    · subst hd; exact isTrue rfl
    · exact isFalse fun h => hd (by cases h; rfl)
  · exact isFalse fun h => hi (by cases h; rfl)

/-- Constructive `Fintype` instance for `LR0Item G` via Sigma-type equivalence. -/
instance instFintypeLR0Item {N T : Type} (G : LRGrammar N T) : Fintype (LR0Item G) :=
  Fintype.ofEquiv ((i : Fin G.prods.length) × Fin ((G.prods[i]).rhs.length + 1))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun it => ⟨it.ruleIdx, it.dot⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The production rule referenced by an `LR0Item`. -/
def LR0Item.rule {N T : Type} {G : LRGrammar N T} (it : LR0Item G) : ProdRule N T :=
  G.prods[it.ruleIdx]

/-- Membership of an item's rule in `G.prods`. -/
theorem LR0Item.rule_mem {N T : Type} {G : LRGrammar N T} (it : LR0Item G) :
    it.rule ∈ G.prods :=
  List.getElem_mem it.ruleIdx.isLt

/-- Symbols to the left of the dot (`β₁`). -/
def LR0Item.seen {N T : Type} {G : LRGrammar N T} (it : LR0Item G) : List (Sym N T) :=
  it.rule.rhs.take it.dot.val

/-- Symbols to the right of the dot (`β₂`). -/
def LR0Item.rest {N T : Type} {G : LRGrammar N T} (it : LR0Item G) : List (Sym N T) :=
  it.rule.rhs.drop it.dot.val

/-- Splitting `rule.rhs` at the dot recovers `seen ++ rest = rule.rhs`. -/
theorem LR0Item.seen_append_rest {N T : Type} {G : LRGrammar N T} (it : LR0Item G) :
    it.seen ++ it.rest = it.rule.rhs :=
  List.take_append_drop it.dot.val it.rule.rhs

/-- Length of `it.seen` equals `it.dot.val`. -/
theorem LR0Item.seen_length {N T : Type} {G : LRGrammar N T} (it : LR0Item G) :
    it.seen.length = it.dot.val :=
  List.length_take_of_le (Nat.le_of_lt_succ it.dot.isLt)

/-- The symbol immediately after the dot, if any. -/
def LR0Item.nextSym {N T : Type} {G : LRGrammar N T} (it : LR0Item G) : Option (Sym N T) :=
  it.rest.head?

/-- Whether the dot is at the right end of the production (`rest = []`). -/
def LR0Item.isComplete {N T : Type} {G : LRGrammar N T} (it : LR0Item G) : Bool :=
  decide (it.dot.val = it.rule.rhs.length)

/-- An item is complete iff `it.rest = []`. -/
theorem LR0Item.isComplete_iff_rest_nil {N T : Type} {G : LRGrammar N T} (it : LR0Item G) :
    it.isComplete = true ↔ it.rest = [] := by
  simp only [LR0Item.isComplete, decide_eq_true_eq, LR0Item.rest, List.drop_eq_nil_iff]
  have hle : it.dot.val ≤ it.rule.rhs.length := Nat.le_of_lt_succ it.dot.isLt
  omega

/-- Advance the dot by one position when `it.dot.val < it.rule.rhs.length`. -/
def LR0Item.advance {N T : Type} {G : LRGrammar N T} (it : LR0Item G)
    (h : it.dot.val < it.rule.rhs.length) : LR0Item G :=
  ⟨it.ruleIdx, ⟨it.dot.val + 1, Nat.succ_lt_succ h⟩⟩

/-- Advancing an item whose `rest` starts with `X` appends `[X]` to `seen`. -/
theorem LR0Item.advance_seen {N T : Type} {G : LRGrammar N T} (it : LR0Item G)
    {X : Sym N T} {tail : List (Sym N T)} (hrest : it.rest = X :: tail) :
    ∃ hlt : it.dot.val < it.rule.rhs.length,
      (it.advance hlt).seen = it.seen ++ [X] ∧ (it.advance hlt).rest = tail := by
  have hlt : it.dot.val < it.rule.rhs.length := by
    by_contra hge
    have hnil : it.rest = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
    rw [hnil] at hrest
    cases hrest
  refine ⟨hlt, ?_, ?_⟩
  · have hget : it.rule.rhs[it.dot.val] = X := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [LR0Item.rest] at hrest
      rw [h1] at hrest
      exact (List.cons.inj hrest).1
    change it.rule.rhs.take (it.dot.val + 1) = it.rule.rhs.take it.dot.val ++ [X]
    rw [List.take_succ_eq_append_getElem hlt, hget]
  · have h1 := List.drop_eq_getElem_cons hlt
    rw [LR0Item.rest] at hrest
    rw [h1] at hrest
    exact (List.cons.inj hrest).2

/-- Semantic validity of an `LR(0)` item `[A → β₁ • β₂]` for a symbol prefix `γ` (Knuth 1965):
there exist `α` and terminal suffix `w` such that `S ⇒*_rm α A w` and `γ = α ++ β₁`. -/
def ItemValid {N T : Type} (G : LRGrammar N T) (γ : List (Sym N T)) (it : LR0Item G) : Prop :=
  ∃ (α : List (Sym N T)) (w : List T),
    RightmostDeriv G [Sym.nt G.start] (α ++ [Sym.nt it.rule.lhs] ++ ofTerminals w) ∧
    γ = α ++ it.seen

/-- Initial item `[i, 0]` with dot at index 0. -/
def LR0Item.initial {N T : Type} (G : LRGrammar N T) (i : Fin G.prods.length) : LR0Item G :=
  ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩

/-- One step of the productivity-aware `LR(0)` closure operator: given `I`, add `seed` and
whenever `[A → β₁ • B β₂] ∈ I` with `canDeriveTerminalBool G β₂ = true`, add `[B → • δ]`
for every production of `B`. -/
def closure0Step {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    (seed : Finset (LR0Item G)) (I : Finset (LR0Item G)) : Finset (LR0Item G) :=
  seed ∪ I ∪ I.biUnion fun it =>
    match it.rest with
    | .nt B :: β₂ =>
        if canDeriveTerminalBool G β₂ then
          (Finset.univ.filter fun i : Fin G.prods.length => (G.prods[i]).lhs = B).image
            (LR0Item.initial G)
        else ∅
    | _ => ∅

/-- Canonical `LR(0)` closure of an item set `seed`, computed as a finite least fixed point. -/
def closure0 {N T : Type} [DecidableEq N] (G : LRGrammar N T)
    (seed : Finset (LR0Item G)) : Finset (LR0Item G) :=
  lfpFinset (closure0Step G seed)

/-- Canonical `LR(0)` `goto` transition on grammar symbol `X`. -/
def goto0 {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T)
    (I : Finset (LR0Item G)) (X : Sym N T) : Finset (LR0Item G) :=
  let kernel : Finset (LR0Item G) :=
    I.biUnion fun it =>
      if h : it.dot.val < it.rule.rhs.length then
        if it.rule.rhs[it.dot.val] = X then {it.advance h} else ∅
      else ∅
  closure0 G kernel

/-- Start state of the canonical `LR(0)` viable-prefix automaton for `G`. -/
def lr0StartState {N T : Type} [DecidableEq N] (G : LRGrammar N T) : Finset (LR0Item G) :=
  closure0 G
    ((Finset.univ.filter fun i : Fin G.prods.length => (G.prods[i]).lhs = G.start).image
      (LR0Item.initial G))

/-- Knuth's canonical `LR(0)` viable-prefix DFA over alphabet `Sym N T` with finite state space
`Finset (LR0Item G)` (accepting all nonempty item sets). -/
def lr0Automaton {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T) :
    DFA (Sym N T) (Finset (LR0Item G)) where
  step := goto0 G
  start := lr0StartState G
  accept := { I | I.Nonempty }

/-! ### Canonical `LR(k)` (`LR(1)`) Items, Closure, Goto, and DFAs -/

/-- A canonical `LR(k)` item for `augment G`: an `LR(0)` core item paired with a `k`-symbol
terminal lookahead `Lookahead k T`. -/
structure LRkItem {N T : Type} (G : LRGrammar N T) (k : ℕ) where
  -- Underlying `LR(0)` core item of `augment G`.
  core : LR0Item (augment G)
  -- `k`-symbol lookahead word.
  lookahead : Lookahead k T
  deriving DecidableEq

/-- `LR(1)` item specialization (`LRkItem G 1`). -/
abbrev LR1Item {N T : Type} (G : LRGrammar N T) := LRkItem G 1

/-- Constructive `Fintype` instance for `LRkItem G k`. -/
instance instFintypeLRkItem {N T : Type} [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) : Fintype (LRkItem G k) :=
  Fintype.ofEquiv (LR0Item (augment G) × Lookahead k T)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun it => ⟨it.core, it.lookahead⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Semantic validity of an `LR(k)` item `[A → β₁ • β₂, u]` for prefix `γ` in `augment G`:
there exist `α` and terminal suffix `w` such that `S' ⇒*_rm α A w`, `γ = α ++ β₁`, and
`toLookahead k w = u`. -/
def ItemKValid {N T : Type} (G : LRGrammar N T) (k : ℕ)
    (γ : List (Sym (Option N) T)) (it : LRkItem G k) : Prop :=
  ∃ (α : List (Sym (Option N) T)) (w : List T),
    RightmostDeriv (augment G) [Sym.nt none]
      (α ++ [Sym.nt it.core.rule.lhs] ++ ofTerminals w) ∧
    γ = α ++ it.core.seen ∧
    toLookahead k w = it.lookahead

/-- `LR(1)` item-validity specialization. -/
abbrev Item1Valid {N T : Type} (G : LRGrammar N T) := ItemKValid G 1

/-- One step of the canonical `LR(k)` closure operator on `augment G`. -/
def closureKStep {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ)
    (seed : Finset (LRkItem G k)) (I : Finset (LRkItem G k)) : Finset (LRkItem G k) :=
  seed ∪ I ∪ I.biUnion fun it =>
    match it.core.rest with
    | .nt B :: β₂ =>
        let las : Finset (Lookahead k T) :=
          (firstKSet (augment G) k β₂).image (fun v => concatK k v it.lookahead)
        let rules : Finset (Fin (augment G).prods.length) :=
          Finset.univ.filter fun i => ((augment G).prods[i]).lhs = B
        rules.biUnion fun i => las.image fun la => ⟨LR0Item.initial (augment G) i, la⟩
    | _ => ∅

/-- Canonical `LR(k)` closure of an item set `seed`. -/
def closureK {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (seed : Finset (LRkItem G k)) : Finset (LRkItem G k) :=
  lfpFinset (closureKStep G k seed)

/-- Canonical `LR(k)` `goto` transition on symbol `X` of `augment G`. -/
def gotoK {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ)
    (I : Finset (LRkItem G k)) (X : Sym (Option N) T) : Finset (LRkItem G k) :=
  let kernel : Finset (LRkItem G k) :=
    I.biUnion fun it =>
      if h : it.core.dot.val < it.core.rule.rhs.length then
        if it.core.rule.rhs[it.core.dot.val] = X then
          {⟨it.core.advance h, it.lookahead⟩}
        else ∅
      else ∅
  closureK G k kernel

/-- The distinguished augmented start item `[S' → • S, $]` of `augment G`. -/
def lrkStartItem {N T : Type} (G : LRGrammar N T) (k : ℕ) : LRkItem G k :=
  ⟨LR0Item.initial (augment G) ⟨0, by simp [augment]⟩, emptyLookahead k⟩

/-- Start state of the canonical `LR(k)` item-set automaton for `G`. -/
def lrkStartState {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) : Finset (LRkItem G k) :=
  closureK G k {lrkStartItem G k}

/-- Canonical `LR(k)` item-set DFA for `augment G`. -/
def lrkAutomaton {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    DFA (Sym (Option N) T) (Finset (LRkItem G k)) where
  step := gotoK G k
  start := lrkStartState G k
  accept := { I | I.Nonempty }

/-- Canonical `LR(1)` closure specialization. -/
abbrev closure1 {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) := closureK G 1

/-- Canonical `LR(1)` goto specialization. -/
abbrev goto1 {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) := gotoK G 1

/-- Canonical `LR(1)` item-set DFA specialization. -/
abbrev lr1Automaton {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) := lrkAutomaton G 1

end PNP.Knuth65LRGrammarAndHandleCore
