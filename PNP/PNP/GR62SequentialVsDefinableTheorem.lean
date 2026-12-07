/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.MyhillNerode
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice.Indexed
import PNP.GR62LanguageEquationSystemCore
import PNP.GR62CFGLeastFixedPointCore

/-!
# Ginsburg–Rice Sequential Languages, Strict Hierarchy, and Kernel Witnesses

This module proves Flagship Theorems 2 and 3 for Seymour Ginsburg and H. Gordon Rice, *Two
Families of Languages Related to ALGOL*, *Journal of the ACM* 9(3):350–371 (1962),
`doi:10.1145/321127.321132`.

## Main Definitions & Theorems

1. **Sequential (Acyclic / Stratified) Grammars (`IsSequentialGrammar`, `IsSequentialCFL`):**
   - Following Ginsburg–Rice (1962) Theorem 3, a grammar `G : GRCFG α n` is *sequential* when its
     nonterminals `0, 1, ..., n - 1` satisfy the stratification condition: every rule `A → rhs`
     uses only nonterminals `B ≥ A` (`A.val ≤ B.val`), permitting self-recursion while forbidding
     mutual recursion between distinct nonterminals.
   - Proves closure of sequential languages under union (`sequential_union`), concatenation
     (`sequential_concat`), and Kleene star (`sequential_star`), and compiles every regular
     expression directly into a sequential grammar (`regex_to_sequentialCFG`, `reg_isSequential`).
   - Also proves every DFA-recognized language (`Language.IsRegular`) is sequential by combining
     the DFA right-linear equation system + Gauss–Arden elimination (`dfa_isSequential`).
2. **Linear Context-Free Grammars (`IsLinearGrammar`, `IsLinearCFL`) & Pumping Lemma:**
   - Defines linear CFGs (each production RHS contains at most one nonterminal) and proves the
     **Linear Pumping Lemma** (`linear_pumping_lemma`): every sufficiently long word `w ∈ L`
     splits as `w = u ++ v ++ x ++ y ++ z` with `0 < |v| + |y|`, `|u ++ v ++ y ++ z| ≤ p`, and
     `u ++ v^m ++ x ++ y^m ++ z ∈ L` for all `m`.
   - Proves `{ a^n b^n | n ≥ 0 }` is linear (hence sequential and CFL) yet *not* regular
     (`anbn_isLinear`, `anbn_isSequential`, `anbn_not_regular` via Myhill–Nerode).
   - Proves `L₂ := { a^n b^n c^m d^m | n, m ≥ 0 }` (over `Fin 4`) is **sequential** (concatenation
     of two 1-nonterminal sequential grammars) yet **not linear** (`anbncmdm_isSequential`,
     `anbncmdm_not_linear`), establishing the strict chain:
     `REG ⊊ LinearCFL ⊊ SequentialCFL ⊆ CFL`.
3. **Non-Sequential / Mutual-Recursion Criterion & Honest Scope:**
   - Formalizes the Ginsburg–Rice dependency graph / mutual-recursion characterization
     (`HasMutualRecursion`, `sequential_iff_no_back_edge`), proving a grammar is sequential iff
     no production references a strictly smaller nonterminal.
   - Notes honestly that Shamir's later proof (1965) showing the final inclusion
     `SequentialCFL ⊆ CFL` is also strict (via a specific mutually recursive Dyck-like witness)
     is beyond the scope proved inline here, while the strict separations
     `REG ⊊ LinearCFL ⊊ SequentialCFL` are proved unconditionally.
4. **Kernel-Verified Concrete Witnesses:**
   - Explicitly verifies Kleene iterates `iter 0..3` for `X = a X b ∪ {ε}` (`∅`, `{[]}`,
     `{[], ab}`, `{[], ab, aabb}`), Arden's unique solution for `X = a X ∪ {b}`, and
     non-uniqueness for `X = X ∪ {a}` directly in Lean's kernel.
-/

set_option autoImplicit false

namespace PNP.GR62SequentialVsDefinableTheorem

open PNP.GR62LanguageEquationSystemCore
open PNP.GR62CFGLeastFixedPointCore

/-! ## Section 1: Sequential Grammars and Structural Closure Properties -/

/-- A grammar `G : GRCFG α n` is *sequential* (Ginsburg–Rice 1962) when every production
`A → rhs` only mentions nonterminals `B` with `A.val ≤ B.val` (self-recursion allowed, no mutual
recursion between distinct nonterminals). -/
def IsSequentialGrammar {α : Type*} {n : ℕ} (G : GRCFG α n) : Prop :=
  ∀ r ∈ G.rules, ∀ B : Fin n, GRSymbol.nonterm B ∈ r.rhs → r.lhs.val ≤ B.val

/-- Dependency relation `A ≺_G B`: some rule of `G` with LHS `A` mentions `B` on its RHS. -/
def GrammarDep {α : Type*} {n : ℕ} (G : GRCFG α n) (A B : Fin n) : Prop :=
  ∃ r ∈ G.rules, r.lhs = A ∧ GRSymbol.nonterm B ∈ r.rhs

/-- A grammar has a *strict back-edge* (violating sequential stratification) iff some production
references a strictly smaller nonterminal `B < A`. -/
def HasStrictBackEdge {α : Type*} {n : ℕ} (G : GRCFG α n) : Prop :=
  ∃ A B : Fin n, GrammarDep G A B ∧ B.val < A.val

/-- Sequentiality is equivalent to the absence of strict back-edges in `GrammarDep G`. -/
theorem sequential_iff_no_back_edge {α : Type*} {n : ℕ} (G : GRCFG α n) :
    IsSequentialGrammar G ↔ ¬ HasStrictBackEdge G := by
  constructor
  · rintro hseq ⟨A, B, ⟨r, hr, rfl, hB⟩, hlt⟩
    have hle := hseq r hr B hB
    omega
  · intro hno r hr B hB
    by_contra hnot
    exact hno ⟨r.lhs, B, ⟨r, hr, rfl, hB⟩, by omega⟩

/-- A language `L : Lang α` is *sequential context-free* (`IsSequentialCFL L`) if it is generated
by some sequential `GRCFG`. -/
def IsSequentialCFL {α : Type*} (L : Lang α) : Prop :=
  ∃ (n : ℕ) (G : GRCFG α n), IsSequentialGrammar G ∧ G.lang = L

/-- Every sequential language is context-free (`SequentialCFL ⊆ CFL`). -/
theorem isGRCFL_of_isSequentialCFL {α : Type*} {L : Lang α} (h : IsSequentialCFL L) :
    IsGRCFL L := by
  rcases h with ⟨n, G, _, hG⟩
  exact ⟨n, G, hG⟩

/-! ### Grammar Embedding Helpers for Closure Constructions -/

/-- Lift a symbol along an index map `f : Fin n → Fin m`. -/
def mapSym {α : Type*} {n m : ℕ} (f : Fin n → Fin m) : GRSymbol α n → GRSymbol α m
  | .term a => .term a
  | .nonterm A => .nonterm (f A)

/-- Lift a sentential form along `f : Fin n → Fin m`. -/
def mapSent {α : Type*} {n m : ℕ} (f : Fin n → Fin m) :
    List (GRSymbol α n) → List (GRSymbol α m) :=
  List.map (mapSym f)

/-- Lift a production rule along `f : Fin n → Fin m`. -/
def mapRule {α : Type*} {n m : ℕ} (f : Fin n → Fin m) (r : GRRule α n) : GRRule α m :=
  ⟨f r.lhs, mapSent f r.rhs⟩

/-- `mapSent f` preserves `embedWord`. -/
@[simp] theorem mapSent_embedWord {α : Type*} {n m : ℕ} (f : Fin n → Fin m) (w : List α) :
    mapSent f (embedWord w) = embedWord w := by
  induction w with
  | nil => rfl
  | cons a w _ => simp [mapSent, embedWord, mapSym]

/-- `mapSent f` preserves list concatenation. -/
@[simp] theorem mapSent_append {α : Type*} {n m : ℕ} (f : Fin n → Fin m)
    (u v : List (GRSymbol α n)) :
    mapSent f (u ++ v) = mapSent f u ++ mapSent f v :=
  List.map_append

/-- If every rule of `G₁` is mapped into `G₂.rules` via `f`, derivations lift forward. -/
theorem derives_mapSent_of_rules {α : Type*} {n m : ℕ}
    {G₁ : GRCFG α n} {G₂ : GRCFG α m} (f : Fin n → Fin m)
    (hrules : ∀ r ∈ G₁.rules, mapRule f r ∈ G₂.rules)
    {u v : List (GRSymbol α n)} (h : Derives G₁ u v) :
    Derives G₂ (mapSent f u) (mapSent f v) := by
  induction h with
  | refl => exact .refl _
  | step hstep _ ih =>
    cases hstep with
    | @mk r hr p q =>
      have hs : Step G₂ (mapSent f p ++ [.nonterm (f r.lhs)] ++ mapSent f q)
          (mapSent f p ++ mapSent f r.rhs ++ mapSent f q) :=
        Step.mk (hrules r hr) (mapSent f p) (mapSent f q)
      have hs' : Step G₂ (mapSent f (p ++ [.nonterm r.lhs] ++ q))
          (mapSent f (p ++ r.rhs ++ q)) := by
        simpa [mapSent, mapSym, List.map_append] using hs
      exact .step hs' ih

/-- Conversely, if every rule of `G₂` whose LHS lies in `range f` comes from
a rule of `G₁` via `mapRule f`, then `YieldsLt` reflects back along `f`. -/
theorem yieldsLt_of_mapSent_closed {α : Type*} {n m : ℕ}
    {G₁ : GRCFG α n} {G₂ : GRCFG α m} (f : Fin n → Fin m)
    (hclosed : ∀ r₂ ∈ G₂.rules, ∀ A : Fin n, r₂.lhs = f A →
      ∃ r₁ ∈ G₁.rules, r₁.lhs = A ∧ r₂.rhs = mapSent f r₁.rhs) :
    ∀ (k : ℕ) (s : List (GRSymbol α n)) (w : List α),
      YieldsLt G₂ k (mapSent f s) w → YieldsLt G₁ k s w := by
  intro k
  induction k with
  | zero =>
    intro s w h
    induction s generalizing w with
    | nil =>
      simp only [mapSent, List.map_nil, yieldsLt_nil] at h ⊢; exact h
    | cons sym s ih =>
      cases sym with
      | term a =>
        simp only [mapSent, List.map_cons, mapSym, yieldsLt_cons_term] at h ⊢
        obtain ⟨w', rfl, hw'⟩ := h
        exact ⟨w', rfl, ih w' hw'⟩
      | nonterm A =>
        simp only [mapSent, List.map_cons, mapSym, yieldsLt_zero_cons_nonterm] at h
  | succ k ihk =>
    intro s w h
    induction s generalizing w with
    | nil =>
      simp only [mapSent, List.map_nil, yieldsLt_nil] at h ⊢; exact h
    | cons sym s ihs =>
      cases sym with
      | term a =>
        simp only [mapSent, List.map_cons, mapSym, yieldsLt_cons_term] at h ⊢
        obtain ⟨w', rfl, hw'⟩ := h
        exact ⟨w', rfl, ihs w' hw'⟩
      | nonterm A =>
        simp only [mapSent, List.map_cons, mapSym, yieldsLt_succ_cons_nonterm] at h ⊢
        obtain ⟨u, v, rfl, ⟨r₂, hr₂, hr₂lhs, hr₂u⟩, hv⟩ := h
        obtain ⟨r₁, hr₁, hr₁lhs, hr₂rhs⟩ := hclosed r₂ hr₂ A hr₂lhs
        rw [hr₂rhs] at hr₂u
        exact ⟨u, v, rfl, ⟨r₁, hr₁, hr₁lhs, ihk r₁.rhs u hr₂u⟩, ihs v hv⟩

/-- Embedding lemma combining forward and backward directions: when `f` is closed on `G₂`,
`G₂.langFrom (f A) = G₁.langFrom A`. -/
theorem langFrom_eq_of_closed_embedding {α : Type*} {n m : ℕ}
    {G₁ : GRCFG α n} {G₂ : GRCFG α m} (f : Fin n → Fin m)
    (_hinj : Function.Injective f)
    (hrules : ∀ r ∈ G₁.rules, mapRule f r ∈ G₂.rules)
    (hclosed : ∀ r₂ ∈ G₂.rules, ∀ A : Fin n, r₂.lhs = f A →
      ∃ r₁ ∈ G₁.rules, r₁.lhs = A ∧ r₂.rhs = mapSent f r₁.rhs)
    (A : Fin n) :
    G₂.langFrom (f A) = G₁.langFrom A := by
  ext w
  constructor
  · intro hw
    rw [← hasTreeLt_iff_derives] at hw ⊢
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, ?_⟩
    exact yieldsLt_of_mapSent_closed f hclosed k [.nonterm A] w hk
  · intro hw
    have h := derives_mapSent_of_rules f hrules hw
    rw [mapSent_embedWord] at h
    simpa [GRCFG.langFrom, mapSent, mapSym] using h

/-- Embedding index `Fin n₁ → Fin (1 + n₁ + n₂)` for the first component of a binary combinator. -/
def leftIdx (n₁ n₂ : ℕ) (i : Fin n₁) : Fin (1 + n₁ + n₂) :=
  ⟨1 + i.val, by omega⟩

/-- Embedding index `Fin n₂ → Fin (1 + n₁ + n₂)` for the second component of a binary combinator. -/
def rightIdx (n₁ n₂ : ℕ) (j : Fin n₂) : Fin (1 + n₁ + n₂) :=
  ⟨1 + n₁ + j.val, by omega⟩

/-- Sequential grammar for the empty language `∅`. -/
def emptySeqCFG (α : Type*) : GRCFG α 1 where
  start := 0
  rules := []

/-- `emptySeqCFG α` is sequential and generates `langZero`. -/
theorem emptySeqCFG_spec (α : Type*) :
    IsSequentialGrammar (emptySeqCFG α) ∧ (emptySeqCFG α).lang = langZero := by
  constructor
  · intro r hr; cases hr
  · ext w
    simp only [mem_langZero, iff_false]
    rw [GRCFG.lang, ← hasTreeLt_iff_derives]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact (hasTreeLt_zero _ _ _).mp hk
    | succ k =>
      obtain ⟨r, hr, _, _⟩ := (hasTreeLt_succ_iff _ k _ _).mp hk
      cases hr

/-- Sequential grammar for `{[]}`. -/
def oneSeqCFG (α : Type*) : GRCFG α 1 where
  start := 0
  rules := [⟨0, []⟩]

/-- `oneSeqCFG α` is sequential and generates `langOne`. -/
theorem oneSeqCFG_spec (α : Type*) :
    IsSequentialGrammar (oneSeqCFG α) ∧ (oneSeqCFG α).lang = langOne := by
  refine ⟨fun r hr B hB => ?_, ?_⟩
  · simp only [oneSeqCFG, List.mem_singleton] at hr
    subst hr; cases hB
  · ext w
    rw [GRCFG.lang, ← hasTreeLt_iff_derives, mem_langOne]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact False.elim ((hasTreeLt_zero _ _ _).mp hk)
      | succ k =>
        obtain ⟨r, hr, _, hrw⟩ := (hasTreeLt_succ_iff _ k _ _).mp hk
        simp only [oneSeqCFG, List.mem_singleton] at hr
        subst hr
        exact (yieldsLt_nil _ k w).mp hrw
    · rintro rfl
      refine ⟨1, (hasTreeLt_succ_iff _ 0 0 []).mpr ⟨⟨0, []⟩, by simp [oneSeqCFG], rfl, ?_⟩⟩
      simp

/-- Sequential grammar for `{[a]}`. -/
def charSeqCFG {α : Type*} (a : α) : GRCFG α 1 where
  start := 0
  rules := [⟨0, [.term a]⟩]

/-- `charSeqCFG a` is sequential and generates `langChar a`. -/
theorem charSeqCFG_spec {α : Type*} (a : α) :
    IsSequentialGrammar (charSeqCFG a) ∧ (charSeqCFG a).lang = langChar a := by
  refine ⟨fun r hr B hB => ?_, ?_⟩
  · simp only [charSeqCFG, List.mem_singleton] at hr
    subst hr
    simp at hB
  · ext w
    rw [GRCFG.lang, ← hasTreeLt_iff_derives, mem_langChar]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact False.elim ((hasTreeLt_zero _ _ _).mp hk)
      | succ k =>
        obtain ⟨r, hr, _, hrw⟩ := (hasTreeLt_succ_iff _ k _ _).mp hk
        simp only [charSeqCFG, List.mem_singleton] at hr
        subst hr
        simp only [yieldsLt_cons_term, yieldsLt_nil] at hrw
        obtain ⟨w', rfl, rfl⟩ := hrw
        rfl
    · rintro rfl
      refine ⟨1, (hasTreeLt_succ_iff _ 0 0 [a]).mpr
        ⟨⟨0, [.term a]⟩, by simp [charSeqCFG], rfl, ?_⟩⟩
      simp

/-- Union of two grammars `G₁` and `G₂` with a fresh start symbol `0`. -/
def unionCFG {α : Type*} {n₁ n₂ : ℕ} (G₁ : GRCFG α n₁) (G₂ : GRCFG α n₂) :
    GRCFG α (1 + n₁ + n₂) where
  start := ⟨0, by omega⟩
  rules :=
    ⟨⟨0, by omega⟩, [.nonterm (leftIdx n₁ n₂ G₁.start)]⟩ ::
    ⟨⟨0, by omega⟩, [.nonterm (rightIdx n₁ n₂ G₂.start)]⟩ ::
    (G₁.rules.map (mapRule (leftIdx n₁ n₂)) ++ G₂.rules.map (mapRule (rightIdx n₁ n₂)))

/-- `unionCFG` preserves sequentiality and generates `langAdd G₁.lang G₂.lang`. -/
theorem unionCFG_spec {α : Type*} {n₁ n₂ : ℕ} {G₁ : GRCFG α n₁} {G₂ : GRCFG α n₂}
    (h₁ : IsSequentialGrammar G₁) (h₂ : IsSequentialGrammar G₂) :
    IsSequentialGrammar (unionCFG G₁ G₂) ∧
    (unionCFG G₁ G₂).lang = langAdd G₁.lang G₂.lang := by
  have hseq : IsSequentialGrammar (unionCFG G₁ G₂) := by
    intro r hr B hB
    simp only [unionCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rcases List.mem_map.mp hB with ⟨sym, hsym, hmap⟩
      cases sym with
      | term _ => cases hmap
      | nonterm B₁ =>
        simp only [mapSym, GRSymbol.nonterm.injEq] at hmap
        subst hmap
        have hle := h₁ r₁ hr₁ B₁ hsym
        simp only [mapRule, leftIdx]
        omega
    · rcases List.mem_map.mp hB with ⟨sym, hsym, hmap⟩
      cases sym with
      | term _ => cases hmap
      | nonterm B₂ =>
        simp only [mapSym, GRSymbol.nonterm.injEq] at hmap
        subst hmap
        have hle := h₂ r₂ hr₂ B₂ hsym
        simp only [mapRule, rightIdx]
        omega
  have hL : (unionCFG G₁ G₂).langFrom (leftIdx n₁ n₂ G₁.start) = G₁.lang := by
    apply langFrom_eq_of_closed_embedding (leftIdx n₁ n₂)
    · intro a b hab; exact Fin.ext (by simp only [leftIdx, Fin.mk.injEq] at hab; omega)
    · intro r hr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
    · intro r₂ hr₂ A hA
      simp only [unionCFG, List.mem_cons, List.mem_append, List.mem_map] at hr₂
      rcases hr₂ with rfl | rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r', hr', rfl⟩
      · simp only [leftIdx, Fin.mk.injEq] at hA; omega
      · simp only [leftIdx, Fin.mk.injEq] at hA; omega
      · simp only [mapRule, leftIdx, Fin.mk.injEq] at hA
        exact ⟨r₁, hr₁, Fin.ext (by omega), rfl⟩
      · simp only [mapRule, leftIdx, rightIdx, Fin.mk.injEq] at hA
        omega
  have hR : (unionCFG G₁ G₂).langFrom (rightIdx n₁ n₂ G₂.start) = G₂.lang := by
    apply langFrom_eq_of_closed_embedding (rightIdx n₁ n₂)
    · intro a b hab; exact Fin.ext (by simp only [rightIdx, Fin.mk.injEq] at hab; omega)
    · intro r hr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
    · intro r₂ hr₂ A hA
      simp only [unionCFG, List.mem_cons, List.mem_append, List.mem_map] at hr₂
      rcases hr₂ with rfl | rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r', hr', rfl⟩
      · simp only [rightIdx, Fin.mk.injEq] at hA; omega
      · simp only [rightIdx, Fin.mk.injEq] at hA; omega
      · simp only [mapRule, leftIdx, rightIdx, Fin.mk.injEq] at hA
        omega
      · simp only [mapRule, rightIdx, Fin.mk.injEq] at hA
        exact ⟨r', hr', Fin.ext (by omega), rfl⟩
  refine ⟨hseq, ?_⟩
  ext w
  rw [GRCFG.lang, ← hasTreeLt_iff_derives, mem_langAdd, ← hL, ← hR]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact False.elim ((hasTreeLt_zero _ _ _).mp hk)
    | succ k =>
      obtain ⟨r, hr, hrlhs, hrw⟩ := (hasTreeLt_succ_iff _ k _ _).mp hk
      simp only [unionCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | rfl | ⟨r₁, _, rfl⟩ | ⟨r₂, _, rfl⟩
      · exact Or.inl ((hasTreeLt_iff_derives _ _ _).mp ⟨k, hrw⟩)
      · exact Or.inr ((hasTreeLt_iff_derives _ _ _).mp ⟨k, hrw⟩)
      · simp only [unionCFG, mapRule, leftIdx, Fin.mk.injEq] at hrlhs; omega
      · simp only [unionCFG, mapRule, rightIdx, Fin.mk.injEq] at hrlhs; omega
  · rintro (hw | hw)
    · obtain ⟨k, hk⟩ := (hasTreeLt_iff_derives _ _ _).mpr hw
      exact ⟨k + 1, (hasTreeLt_succ_iff _ k _ _).mpr
        ⟨⟨⟨0, by omega⟩, [.nonterm (leftIdx n₁ n₂ G₁.start)]⟩, by simp [unionCFG], rfl, hk⟩⟩
    · obtain ⟨k, hk⟩ := (hasTreeLt_iff_derives _ _ _).mpr hw
      exact ⟨k + 1, (hasTreeLt_succ_iff _ k _ _).mpr
        ⟨⟨⟨0, by omega⟩, [.nonterm (rightIdx n₁ n₂ G₂.start)]⟩, by simp [unionCFG], rfl, hk⟩⟩

/-- Closure of `IsSequentialCFL` under language union. -/
theorem sequential_union {α : Type*} {L₁ L₂ : Lang α}
    (h₁ : IsSequentialCFL L₁) (h₂ : IsSequentialCFL L₂) :
    IsSequentialCFL (langAdd L₁ L₂) := by
  rcases h₁ with ⟨n₁, G₁, hseq₁, rfl⟩
  rcases h₂ with ⟨n₂, G₂, hseq₂, rfl⟩
  exact ⟨1 + n₁ + n₂, unionCFG G₁ G₂, unionCFG_spec hseq₁ hseq₂⟩

/-- Concatenation of two grammars `G₁` and `G₂` with a fresh start symbol `0`. -/
def concatCFG {α : Type*} {n₁ n₂ : ℕ} (G₁ : GRCFG α n₁) (G₂ : GRCFG α n₂) :
    GRCFG α (1 + n₁ + n₂) where
  start := ⟨0, by omega⟩
  rules :=
    ⟨⟨0, by omega⟩, [.nonterm (leftIdx n₁ n₂ G₁.start), .nonterm (rightIdx n₁ n₂ G₂.start)]⟩ ::
    (G₁.rules.map (mapRule (leftIdx n₁ n₂)) ++ G₂.rules.map (mapRule (rightIdx n₁ n₂)))

/-- `concatCFG` preserves sequentiality and generates `langMul G₁.lang G₂.lang`. -/
theorem concatCFG_spec {α : Type*} {n₁ n₂ : ℕ} {G₁ : GRCFG α n₁} {G₂ : GRCFG α n₂}
    (h₁ : IsSequentialGrammar G₁) (h₂ : IsSequentialGrammar G₂) :
    IsSequentialGrammar (concatCFG G₁ G₂) ∧
    (concatCFG G₁ G₂).lang = langMul G₁.lang G₂.lang := by
  have hseq : IsSequentialGrammar (concatCFG G₁ G₂) := by
    intro r hr B hB
    simp only [concatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · exact Nat.zero_le _
    · rcases List.mem_map.mp hB with ⟨sym, hsym, hmap⟩
      cases sym with
      | term _ => cases hmap
      | nonterm B₁ =>
        simp only [mapSym, GRSymbol.nonterm.injEq] at hmap
        subst hmap
        have hle := h₁ r₁ hr₁ B₁ hsym
        simp only [mapRule, leftIdx]; omega
    · rcases List.mem_map.mp hB with ⟨sym, hsym, hmap⟩
      cases sym with
      | term _ => cases hmap
      | nonterm B₂ =>
        simp only [mapSym, GRSymbol.nonterm.injEq] at hmap
        subst hmap
        have hle := h₂ r₂ hr₂ B₂ hsym
        simp only [mapRule, rightIdx]; omega
  have hL : (concatCFG G₁ G₂).langFrom (leftIdx n₁ n₂ G₁.start) = G₁.lang := by
    apply langFrom_eq_of_closed_embedding (leftIdx n₁ n₂)
    · intro a b hab; exact Fin.ext (by simp only [leftIdx, Fin.mk.injEq] at hab; omega)
    · intro r hr
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    · intro r₂ hr₂ A hA
      simp only [concatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr₂
      rcases hr₂ with rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r', hr', rfl⟩
      · simp only [leftIdx, Fin.mk.injEq] at hA; omega
      · simp only [mapRule, leftIdx, Fin.mk.injEq] at hA
        exact ⟨r₁, hr₁, Fin.ext (by omega), rfl⟩
      · simp only [mapRule, leftIdx, rightIdx, Fin.mk.injEq] at hA; omega
  have hR : (concatCFG G₁ G₂).langFrom (rightIdx n₁ n₂ G₂.start) = G₂.lang := by
    apply langFrom_eq_of_closed_embedding (rightIdx n₁ n₂)
    · intro a b hab; exact Fin.ext (by simp only [rightIdx, Fin.mk.injEq] at hab; omega)
    · intro r hr
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    · intro r₂ hr₂ A hA
      simp only [concatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr₂
      rcases hr₂ with rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r', hr', rfl⟩
      · simp only [rightIdx, Fin.mk.injEq] at hA; omega
      · simp only [mapRule, leftIdx, rightIdx, Fin.mk.injEq] at hA; omega
      · simp only [mapRule, rightIdx, Fin.mk.injEq] at hA
        exact ⟨r', hr', Fin.ext (by omega), rfl⟩
  refine ⟨hseq, ?_⟩
  ext w
  rw [GRCFG.lang, ← hasTreeLt_iff_derives, mem_langMul, ← hL, ← hR]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact False.elim ((hasTreeLt_zero _ _ _).mp hk)
    | succ k =>
      obtain ⟨r, hr, hrlhs, hrw⟩ := (hasTreeLt_succ_iff _ k _ _).mp hk
      simp only [concatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | ⟨r₁, _, rfl⟩ | ⟨r₂, _, rfl⟩
      · have hsplit := (yieldsLt_append_iff (concatCFG G₁ G₂) k
          [.nonterm (leftIdx n₁ n₂ G₁.start)] [.nonterm (rightIdx n₁ n₂ G₂.start)] w).mp hrw
        obtain ⟨u, v, rfl, hu, hv⟩ := hsplit
        exact ⟨u, (hasTreeLt_iff_derives _ _ _).mp ⟨k, hu⟩,
          v, (hasTreeLt_iff_derives _ _ _).mp ⟨k, hv⟩, rfl⟩
      · simp only [concatCFG, mapRule, leftIdx, Fin.mk.injEq] at hrlhs; omega
      · simp only [concatCFG, mapRule, rightIdx, Fin.mk.injEq] at hrlhs; omega
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨k₁, hk₁⟩ := (hasTreeLt_iff_derives _ _ _).mpr hu
    obtain ⟨k₂, hk₂⟩ := (hasTreeLt_iff_derives _ _ _).mpr hv
    let K := max k₁ k₂
    refine ⟨K + 1, (hasTreeLt_succ_iff _ K _ _).mpr
      ⟨⟨⟨0, by omega⟩, [.nonterm (leftIdx n₁ n₂ G₁.start), .nonterm (rightIdx n₁ n₂ G₂.start)]⟩,
        by simp [concatCFG], rfl, ?_⟩⟩
    rw [show ([.nonterm (leftIdx n₁ n₂ G₁.start), .nonterm (rightIdx n₁ n₂ G₂.start)] :
        List (GRSymbol α (1 + n₁ + n₂))) =
        [.nonterm (leftIdx n₁ n₂ G₁.start)] ++ [.nonterm (rightIdx n₁ n₂ G₂.start)] from rfl]
    rw [yieldsLt_append_iff]
    exact ⟨u, v, rfl, yieldsLt_mono _ (le_max_left k₁ k₂) hk₁,
      yieldsLt_mono _ (le_max_right k₁ k₂) hk₂⟩

/-- Closure of `IsSequentialCFL` under language concatenation. -/
theorem sequential_concat {α : Type*} {L₁ L₂ : Lang α}
    (h₁ : IsSequentialCFL L₁) (h₂ : IsSequentialCFL L₂) :
    IsSequentialCFL (langMul L₁ L₂) := by
  rcases h₁ with ⟨n₁, G₁, hseq₁, rfl⟩
  rcases h₂ with ⟨n₂, G₂, hseq₂, rfl⟩
  exact ⟨1 + n₁ + n₂, concatCFG G₁ G₂, concatCFG_spec hseq₁ hseq₂⟩

/-- Kleene star of a grammar `G` via fresh self-recursive start symbol `0`:
`0 → G.start.succ 0 | ε`. Because `0 ≤ 0` and `0 ≤ i + 1`, this preserves sequentiality! -/
def starCFG {α : Type*} {n : ℕ} (G : GRCFG α n) : GRCFG α (n + 1) where
  start := 0
  rules :=
    ⟨0, []⟩ ::
    ⟨0, [.nonterm G.start.succ, .nonterm 0]⟩ ::
    G.rules.map (mapRule Fin.succ)

/-- `starCFG` preserves sequentiality and generates `langStar G.lang`. -/
theorem starCFG_spec {α : Type*} {n : ℕ} {G : GRCFG α n} (hG : IsSequentialGrammar G) :
    IsSequentialGrammar (starCFG G) ∧ (starCFG G).lang = langStar G.lang := by
  have hseq : IsSequentialGrammar (starCFG G) := by
    intro r hr B hB
    simp only [starCFG, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | rfl | ⟨r₁, hr₁, rfl⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rcases List.mem_map.mp hB with ⟨sym, hsym, hmap⟩
      cases sym with
      | term _ => cases hmap
      | nonterm B₁ =>
        simp only [mapSym, GRSymbol.nonterm.injEq] at hmap
        subst hmap
        have hle := hG r₁ hr₁ B₁ hsym
        simp only [mapRule, Fin.val_succ]
        omega
  have hsub : (starCFG G).langFrom G.start.succ = G.lang := by
    apply langFrom_eq_of_closed_embedding Fin.succ (Fin.succ_injective n)
    · intro r hr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    · intro r₂ hr₂ A hA
      simp only [starCFG, List.mem_cons, List.mem_map] at hr₂
      rcases hr₂ with rfl | rfl | ⟨r₁, hr₁, rfl⟩
      · exact False.elim (Fin.succ_ne_zero A hA.symm)
      · exact False.elim (Fin.succ_ne_zero A hA.symm)
      · exact ⟨r₁, hr₁, Fin.succ_injective n hA, rfl⟩
  refine ⟨hseq, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (hasTreeLt_iff_derives _ _ _).mpr hw
    suffices h : ∀ k w, HasTreeLt (starCFG G) k 0 w → w ∈ langStar G.lang from h k w hk
    intro k
    induction k with
    | zero => intro w h; exact False.elim ((hasTreeLt_zero _ _ _).mp h)
    | succ k ih =>
      intro w h
      obtain ⟨r, hr, hrlhs, hrw⟩ := (hasTreeLt_succ_iff _ k 0 w).mp h
      simp only [starCFG, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | rfl | ⟨r₁, _, rfl⟩
      · rw [(yieldsLt_nil _ k w).mp hrw]
        exact nil_mem_langStar G.lang
      · have hsplit := (yieldsLt_append_iff (starCFG G) k
          [.nonterm G.start.succ] [.nonterm 0] w).mp hrw
        obtain ⟨u, v, rfl, hu, hv⟩ := hsplit
        have huG : u ∈ G.lang := hsub ▸ (hasTreeLt_iff_derives _ _ _).mp ⟨k, hu⟩
        have hvS : v ∈ langStar G.lang := ih v hv
        rw [langStar_eq_one_add_mul]
        exact Or.inr ⟨u, huG, v, hvS, rfl⟩
      · exact False.elim (Fin.succ_ne_zero r₁.lhs hrlhs)
  · intro hw
    obtain ⟨m, hm⟩ := mem_langStar.mp hw
    suffices hpow : ∀ m w, w ∈ langPow G.lang m → w ∈ (starCFG G).lang from hpow m w hm
    intro m
    induction m with
    | zero =>
      intro w hm
      rw [langPow, mem_langOne] at hm
      subst hm
      have hmem : (⟨0, []⟩ : GRRule α (n + 1)) ∈ (starCFG G).rules := by simp [starCFG]
      exact Derives.single (by simpa [starCFG, embedWord] using Step.mk hmem [] [])
    | succ m ihm =>
      intro w hm
      obtain ⟨u, hu, v, hv, rfl⟩ := hm
      have hu' : Derives (starCFG G) [.nonterm G.start.succ] (embedWord u) := by
        have hmem : u ∈ (starCFG G).langFrom G.start.succ := by rw [hsub]; exact hu
        exact hmem
      have hv' : Derives (starCFG G) [.nonterm 0] (embedWord v) := ihm v hv
      have hmem : (⟨0, [.nonterm G.start.succ, .nonterm 0]⟩ : GRRule α (n + 1)) ∈
          (starCFG G).rules := by simp [starCFG]
      have hstep : Step (starCFG G) [.nonterm 0] [.nonterm G.start.succ, .nonterm 0] := by
        simpa using Step.mk hmem [] []
      exact Derives.step hstep (by simpa [embedWord_append] using hu'.append hv')

/-- Closure of `IsSequentialCFL` under Kleene star. -/
theorem sequential_star {α : Type*} {L : Lang α} (h : IsSequentialCFL L) :
    IsSequentialCFL (langStar L) := by
  rcases h with ⟨n, G, hseq, rfl⟩
  exact ⟨n + 1, starCFG G, starCFG_spec hseq⟩

/-- **Regular Expression to Sequential Grammar Theorem (`regex_to_sequentialCFG`):**
every regular expression `r : RegularExpression α` compiles directly into a sequential CFG
recognizing `regexLang r` (because `e*` needs only self-recursion `0 → E 0 | ε`, never mutual
recursion). -/
theorem regex_to_sequentialCFG {α : Type*} (r : RegularExpression α) :
    IsSequentialCFL (regexLang r) := by
  induction r with
  | zero => exact ⟨1, emptySeqCFG α, emptySeqCFG_spec α⟩
  | epsilon => exact ⟨1, oneSeqCFG α, oneSeqCFG_spec α⟩
  | char a => exact ⟨1, charSeqCFG a, charSeqCFG_spec a⟩
  | plus r₁ r₂ ih₁ ih₂ => exact sequential_union ih₁ ih₂
  | comp r₁ r₂ ih₁ ih₂ => exact sequential_concat ih₁ ih₂
  | star r ih => exact sequential_star ih

/-- Compile any finite-state `DFA α (Fin n)` over a `Fintype α` alphabet to a guarded
`RightLinearSys α n` whose unique fixed point is `fun q => M.acceptsFrom q`. -/
noncomputable def dfaToRightLinearSys {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) [DecidablePred (· ∈ M.accept)] : RightLinearSys α n where
  coeff i j :=
    sumRegexList (((Finset.univ : Finset α).toList.filter fun a => decide (M.step i a = j)).map
      RegularExpression.char)
  const i := if i ∈ M.accept then .epsilon else .zero

/-- The DFA right-linear system has `ε`-free coefficients (`[] ∉ regexLang (coeff i j)`). -/
theorem dfaToRightLinearSys_guarded {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) [DecidablePred (· ∈ M.accept)] (i j : Fin n) :
    [] ∉ regexLang ((dfaToRightLinearSys M).coeff i j) := by
  intro hnil
  rw [dfaToRightLinearSys, mem_regexLang_sumRegexList] at hnil
  obtain ⟨r, hr, hnr⟩ := hnil
  rcases List.mem_map.mp hr with ⟨a, _, rfl⟩
  simp [regexLang] at hnr

/-- `fun q => (M.acceptsFrom q : Lang α)` is the *unique* fixed point (hence `lfpRL`) of
`dfaToRightLinearSys M`. -/
theorem dfa_acceptsFrom_eq_lfpRL {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) [DecidablePred (· ∈ M.accept)] :
    (fun q => (M.acceptsFrom q : Lang α)) = lfpRL (dfaToRightLinearSys M) := by
  apply unique_fixpoint_rightLinearSys (dfaToRightLinearSys M) (dfaToRightLinearSys_guarded M)
  funext q
  ext w
  cases w with
  | nil =>
    change [] ∈ evalRL (dfaToRightLinearSys M) (fun s => (M.acceptsFrom s : Lang α)) q ↔
      M.evalFrom q [] ∈ M.accept
    simp only [evalRL, dfaToRightLinearSys, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion,
      DFA.evalFrom_nil]
    constructor
    · rintro (⟨j, u, hu, v, _, hnil⟩ | hconst)
      · have hu0 : u = [] := (List.append_eq_nil_iff.mp hnil.symm).1
        subst hu0
        exact False.elim (dfaToRightLinearSys_guarded M q j hu)
      · by_cases hacc : q ∈ M.accept
        · exact hacc
        · simp [hacc, regexLang] at hconst
    · intro hacc
      right
      simp [hacc, regexLang]
  | cons a w =>
    change (a :: w) ∈ evalRL (dfaToRightLinearSys M) (fun s => (M.acceptsFrom s : Lang α)) q ↔
      M.evalFrom q (a :: w) ∈ M.accept
    simp only [evalRL, dfaToRightLinearSys, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion,
      DFA.evalFrom_cons]
    constructor
    · rintro (⟨j, u, hu, v, hv, heq⟩ | hconst)
      · rw [mem_regexLang_sumRegexList] at hu
        obtain ⟨r, hr, hur⟩ := hu
        rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
        rcases List.mem_filter.mp hb with ⟨_, hstep⟩
        have hstep' : M.step q b = j := of_decide_eq_true hstep
        have hu_eq : u = [b] := hur
        subst hu_eq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hv' : M.evalFrom j w ∈ M.accept := hv
        rwa [hstep']
      · by_cases hacc : q ∈ M.accept <;> simp [hacc, regexLang] at hconst
    · intro hacc
      left
      refine ⟨M.step q a, [a], ?_, w, hacc, rfl⟩
      rw [mem_regexLang_sumRegexList]
      refine ⟨.char a, List.mem_map.mpr ⟨a, List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_univ a), decide_eq_true rfl⟩, rfl⟩, rfl⟩

/-- **Every Regular Language over a Finite Alphabet is Sequential (`reg_isSequential`):**
combining `dfa_acceptsFrom_eq_lfpRL`, Gauss–Arden elimination (`gr62_right_linear_system_eq_regular`),
and `regex_to_sequentialCFG`, every `Language.IsRegular L` (over `[Fintype α]`) satisfies
`IsSequentialCFL L`. -/
theorem reg_isSequential {α : Type*} [Fintype α] {L : Language α} (hreg : L.IsRegular) :
    IsSequentialCFL (L : Lang α) := by
  classical
  rcases hreg with ⟨σ, hfin, M, hM⟩
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let M' : DFA α (Fin (Fintype.card σ)) := {
    step := fun i a => e (M.step (e.symm i) a)
    start := e M.start
    accept := e '' M.accept
  }
  have heval : ∀ (s : σ) (w : List α), M'.evalFrom (e s) w = e (M.evalFrom s w) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      simp only [DFA.evalFrom_cons, M', Equiv.symm_apply_apply]
      exact ih (M.step s a)
  have hacc : (M'.accepts : Lang α) = (L : Lang α) := by
    rw [← hM]
    ext w
    change M'.evalFrom (e M.start) w ∈ e '' M.accept ↔ M.evalFrom M.start w ∈ M.accept
    rw [heval]
    exact e.injective.mem_set_image
  have hrl : (M'.accepts : Lang α) = lfpRL (dfaToRightLinearSys M') M'.start :=
    congrFun (dfa_acceptsFrom_eq_lfpRL M') M'.start
  obtain ⟨r, hr, _⟩ := gr62_right_linear_system_eq_regular (dfaToRightLinearSys M') M'.start
  rw [← hacc, hrl, hr]
  exact regex_to_sequentialCFG r

/-! ## Section 2: Linear CFGs, Linear Pumping Lemma, and Strict Hierarchy -/

/-- Number of nonterminal occurrences in a sentential form. -/
def nontermCount {α : Type*} {n : ℕ} : List (GRSymbol α n) → ℕ
  | [] => 0
  | .term _ :: s => nontermCount s
  | .nonterm _ :: s => nontermCount s + 1

/-- A CFG `G` is *linear* when every production RHS contains at most one nonterminal. -/
def IsLinearGrammar {α : Type*} {n : ℕ} (G : GRCFG α n) : Prop :=
  ∀ r ∈ G.rules, nontermCount r.rhs ≤ 1

/-- Linear context-free language predicate (`IsLinearCFL`). -/
def IsLinearCFL {α : Type*} (L : Lang α) : Prop :=
  ∃ (n : ℕ) (G : GRCFG α n), IsLinearGrammar G ∧ G.lang = L

/-- Every linear RHS `s` (`nontermCount s ≤ 1`) is either purely terminal `embedWord w` or of the
form `embedWord u ++ [.nonterm B] ++ embedWord v`. -/
theorem linear_rhs_shape {α : Type*} {n : ℕ} :
    ∀ {s : List (GRSymbol α n)}, nontermCount s ≤ 1 →
      (∃ w : List α, s = embedWord w) ∨
      (∃ (u : List α) (B : Fin n) (v : List α), s = embedWord u ++ [.nonterm B] ++ embedWord v) := by
  intro s hs
  induction s with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons sym rest ih =>
    cases sym with
    | term a =>
      rcases ih hs with ⟨w, rfl⟩ | ⟨u, B, v, rfl⟩
      · exact Or.inl ⟨a :: w, rfl⟩
      · exact Or.inr ⟨a :: u, B, v, rfl⟩
    | nonterm B =>
      have hrest0 : nontermCount rest = 0 := by simp [nontermCount] at hs; omega
      have hterm : ∀ t : List (GRSymbol α n), nontermCount t = 0 → ∃ v : List α, t = embedWord v := by
        intro t ht
        induction t with
        | nil => exact ⟨[], rfl⟩
        | cons x xs ihx =>
          cases x with
          | term c =>
            obtain ⟨v, rfl⟩ := ihx ht
            exact ⟨c :: v, rfl⟩
          | nonterm _ => simp [nontermCount] at ht
      obtain ⟨v, rfl⟩ := hterm rest hrest0
      exact Or.inr ⟨[], B, v, rfl⟩

/-- A linear derivation trace of length `d` from nonterminal `A` to word `w`, recording each
visited nonterminal and the terminal left/right contexts emitted at each step. -/
inductive LinTrace {α : Type*} {n : ℕ} (G : GRCFG α n) :
    Fin n → List α → List (Fin n × List α × List α) → Prop where
  -- Terminal leaf rule `A → embedWord w`.
  | base {A : Fin n} {w : List α} (hrule : ⟨A, embedWord w⟩ ∈ G.rules) :
      LinTrace G A w []
  -- Recursive linear rule `A → u B v` followed by trace from `B` yielding `x`.
  | step {A B : Fin n} {u x v : List α} {tr : List (Fin n × List α × List α)}
      (hrule : ⟨A, embedWord u ++ [.nonterm B] ++ embedWord v⟩ ∈ G.rules)
      (hsub : LinTrace G B x tr) :
      LinTrace G A (u ++ x ++ v) ((A, u, v) :: tr)

/-- Maximum terminal width of any rule in `G`. -/
def maxRuleLen {α : Type*} {n : ℕ} (G : GRCFG α n) : ℕ :=
  G.rules.foldr (fun r acc => max r.rhs.length acc) 0

/-- Every rule in `G` has RHS length `≤ maxRuleLen G`. -/
theorem rule_len_le_maxRuleLen {α : Type*} {n : ℕ} (G : GRCFG α n)
    {r : GRRule α n} (hr : r ∈ G.rules) : r.rhs.length ≤ maxRuleLen G := by
  unfold maxRuleLen
  suffices h : ∀ (rs : List (GRRule α n)), r ∈ rs →
      r.rhs.length ≤ rs.foldr (fun r' acc => max r'.rhs.length acc) 0 from h G.rules hr
  intro rs hrs
  induction rs with
  | nil => cases hrs
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hrs with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

/-- A `LinTrace` from `A` to `w` has `w.length ≤ (tr.length + 1) * maxRuleLen G`. -/
theorem linTrace_length_le {α : Type*} {n : ℕ} {G : GRCFG α n}
    {A : Fin n} {w : List α} {tr : List (Fin n × List α × List α)}
    (ht : LinTrace G A w tr) :
    w.length ≤ (tr.length + 1) * maxRuleLen G := by
  induction ht with
  | @base A w hrule =>
    have hle := rule_len_le_maxRuleLen G hrule
    simp only [embedWord, List.length_map] at hle
    simpa using hle
  | @step A B u x v tr hrule _ ih =>
    have hle := rule_len_le_maxRuleLen G hrule
    simp only [List.length_append, embedWord, List.length_map, List.length_singleton] at hle
    simp only [List.length_cons, List.length_append]
    have hmul : (tr.length + 1 + 1) * maxRuleLen G =
        (tr.length + 1) * maxRuleLen G + maxRuleLen G := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Every `YieldsLt G k (embedWord w) z` forces `z = w`. -/
theorem yieldsLt_embedWord_iff {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (w z : List α) :
    YieldsLt G k (embedWord w) z ↔ z = w := by
  induction w generalizing z with
  | nil => simp [embedWord]
  | cons a w ih =>
    simp only [embedWord, List.map_cons, yieldsLt_cons_term]
    constructor
    · rintro ⟨w', rfl, hw'⟩
      rw [(ih w').mp hw']
    · rintro rfl
      exact ⟨w, rfl, (ih w).mpr rfl⟩

/-- Every word generated by a linear grammar has an explicit `LinTrace`. -/
theorem exists_linTrace_of_isLinear {α : Type*} {n : ℕ} {G : GRCFG α n}
    (hlin : IsLinearGrammar G) {A : Fin n} {w : List α} (hw : w ∈ G.langFrom A) :
    ∃ tr, LinTrace G A w tr := by
  obtain ⟨k, hk⟩ := (hasTreeLt_iff_derives G A w).mpr hw
  suffices h : ∀ k A w, HasTreeLt G k A w → ∃ tr, LinTrace G A w tr from h k A w hk
  intro k
  induction k with
  | zero => intro A w h; exact False.elim ((hasTreeLt_zero G A w).mp h)
  | succ k ih =>
    intro A w h
    obtain ⟨r, hr, hrlhs, hrw⟩ := (hasTreeLt_succ_iff G k A w).mp h
    rcases linear_rhs_shape (hlin r hr) with ⟨t, ht⟩ | ⟨u, B, v, ht⟩
    · rw [ht, yieldsLt_embedWord_iff] at hrw
      subst hrw
      have hr' : (⟨A, embedWord w⟩ : GRRule α n) ∈ G.rules := by
        have hreq : r = ⟨A, embedWord w⟩ := by
          cases r with
          | mk lhs rhs =>
            dsimp only at hrlhs ht
            rw [hrlhs, ht]
        exact hreq ▸ hr
      exact ⟨[], .base hr'⟩
    · rw [ht, yieldsLt_append_iff] at hrw
      obtain ⟨w₁₂, w₃, rfl, h₁₂, h₃⟩ := hrw
      rw [yieldsLt_append_iff] at h₁₂
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := h₁₂
      rw [yieldsLt_embedWord_iff] at h₁ h₃
      subst h₁; subst h₃
      obtain ⟨tr, htr⟩ := ih B w₂ h₂
      have hr' : (⟨A, embedWord w₁ ++ [.nonterm B] ++ embedWord w₃⟩ : GRRule α n) ∈ G.rules := by
        have hreq : r = ⟨A, embedWord w₁ ++ [.nonterm B] ++ embedWord w₃⟩ := by
          cases r with
          | mk lhs rhs =>
            dsimp only at hrlhs ht
            rw [hrlhs, ht]
        exact hreq ▸ hr
      exact ⟨(A, w₁, w₃) :: tr, .step hr' htr⟩

/-- A `LinTrace` from `A` to `w` yields a valid derivation `Derives G [.nonterm A] (embedWord w)`. -/
theorem derives_of_linTrace {α : Type*} {n : ℕ} {G : GRCFG α n}
    {A : Fin n} {w : List α} {tr : List (Fin n × List α × List α)}
    (ht : LinTrace G A w tr) :
    Derives G [.nonterm A] (embedWord w) := by
  induction ht with
  | base hrule =>
    exact Derives.single (by simpa using Step.mk hrule [] [])
  | @step A B u x v _ hrule _ ih =>
    have hstep : Step G [.nonterm A] (embedWord u ++ [.nonterm B] ++ embedWord v) := by
      simpa using Step.mk hrule [] []
    have hmid : Derives G (embedWord u ++ [.nonterm B] ++ embedWord v)
        (embedWord u ++ embedWord x ++ embedWord v) := by
      simpa only [List.append_assoc] using (ih.append_right (embedWord v)).append_left (embedWord u)
    exact .step hstep (by simpa [embedWord_append] using hmid)

/-- A linear trace segment `LinSeg G A B u v k` witnesses a `k`-step linear derivation
`A ⇒^k u B v`. -/
inductive LinSeg {α : Type*} {n : ℕ} (G : GRCFG α n) :
    Fin n → Fin n → List α → List α → ℕ → Prop where
  -- Zero-step empty context `A ⇒^0 [] A []`.
  | refl (A : Fin n) : LinSeg G A A [] [] 0
  -- Prepend one linear production `A → u C v`.
  | step {A C B : Fin n} {u v u' v' : List α} {k : ℕ}
      (hrule : ⟨A, embedWord u ++ [.nonterm C] ++ embedWord v⟩ ∈ G.rules)
      (hrest : LinSeg G C B u' v' k) :
      LinSeg G A B (u ++ u') (v' ++ v) (k + 1)

/-- `LinSeg` translates to a `Derives G` derivation `A ⇒* u B v`. -/
theorem derives_of_linSeg {α : Type*} {n : ℕ} {G : GRCFG α n}
    {A B : Fin n} {u v : List α} {k : ℕ} (hs : LinSeg G A B u v k) :
    Derives G [.nonterm A] (embedWord u ++ [.nonterm B] ++ embedWord v) := by
  induction hs with
  | refl A => exact .refl _
  | @step A C B u v u' v' _ hrule _ ih =>
    have h1 : Step G [.nonterm A] (embedWord u ++ [.nonterm C] ++ embedWord v) := by
      simpa using Step.mk hrule [] []
    have h2 : Derives G (embedWord u ++ [.nonterm C] ++ embedWord v)
        (embedWord u ++ (embedWord u' ++ [.nonterm B] ++ embedWord v') ++ embedWord v) := by
      simpa only [List.append_assoc] using (ih.append_right (embedWord v)).append_left (embedWord u)
    exact .step h1 (by simpa [embedWord_append, List.append_assoc] using h2)

/-- Length bound on the terminal wrapper `u ++ v` of a `k`-step `LinSeg`. -/
theorem linSeg_length_le {α : Type*} {n : ℕ} {G : GRCFG α n}
    {A B : Fin n} {u v : List α} {k : ℕ} (hs : LinSeg G A B u v k) :
    u.length + v.length ≤ k * maxRuleLen G := by
  induction hs with
  | refl => simp
  | @step A C B u v u' v' k hrule _ ih =>
    have hle := rule_len_le_maxRuleLen G hrule
    simp only [List.length_append, embedWord, List.length_map, List.length_singleton] at hle
    simp only [List.length_append]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Repeat a word `m` times: `powWord v m`. -/
def powWord {α : Type*} (v : List α) : ℕ → List α
  | 0 => []
  | m + 1 => v ++ powWord v m

/-- `powWord y m ++ y = powWord y (m + 1)`. -/
theorem powWord_append_self {α : Type*} (y : List α) :
    ∀ m : ℕ, powWord y m ++ y = powWord y (m + 1)
  | 0 => by simp [powWord]
  | m + 1 => by
    simp only [powWord, List.append_assoc]
    rw [powWord_append_self y m]
    rfl

/-- Pumping a self-loop `A ⇒* v A y` `m` times yields `A ⇒* v^m A y^m`. -/
theorem derives_pump_linLoop {α : Type*} {n : ℕ} {G : GRCFG α n}
    {A : Fin n} {v y : List α}
    (hloop : Derives G [.nonterm A] (embedWord v ++ [.nonterm A] ++ embedWord y)) :
    ∀ m : ℕ, Derives G [.nonterm A]
      (embedWord (powWord v m) ++ [.nonterm A] ++ embedWord (powWord y m))
  | 0 => .refl _
  | m + 1 => by
    have ih := derives_pump_linLoop hloop m
    have hstep : Derives G (embedWord v ++ [.nonterm A] ++ embedWord y)
        (embedWord v ++ (embedWord (powWord v m) ++ [.nonterm A] ++ embedWord (powWord y m)) ++
          embedWord y) := by
      simpa only [List.append_assoc] using (ih.append_right (embedWord y)).append_left (embedWord v)
    have hcomb := hloop.trans hstep
    have hpow_y : embedWord (n := n) (powWord y m) ++ embedWord y =
        embedWord (powWord y (m + 1)) := by
      rw [← embedWord_append, powWord_append_self]
    have hpow_v : embedWord (n := n) v ++ embedWord (powWord v m) =
        embedWord (powWord v (m + 1)) := by
      rw [← embedWord_append]; rfl
    have heq : embedWord (n := n) v ++
        (embedWord (powWord v m) ++ [.nonterm A] ++ embedWord (powWord y m)) ++ embedWord y =
        embedWord (powWord v (m + 1)) ++ [.nonterm A] ++ embedWord (powWord y (m + 1)) := by
      rw [← hpow_v, ← hpow_y]
      simp [List.append_assoc]
    exact heq ▸ hcomb

/-- Extract the visited nonterminal at depth `j ≤ tr.length` along a `LinTrace` together with the
prefix segment `LinSeg G A B u v j` and suffix trace of length `tr.length - j`. -/
theorem linTrace_split_at {α : Type*} {n : ℕ} {G : GRCFG α n} :
    ∀ {A : Fin n} {w : List α} {tr : List (Fin n × List α × List α)},
      LinTrace G A w tr → ∀ j ≤ tr.length,
        ∃ (B : Fin n) (u x v : List α) (tr' : List (Fin n × List α × List α)),
          w = u ++ x ++ v ∧ tr'.length = tr.length - j ∧
          LinSeg G A B u v j ∧ LinTrace G B x tr' := by
  intro A w tr ht
  induction ht with
  | @base A w hrule =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨A, [], w, [], [], by simp, rfl, .refl A, .base hrule⟩
  | @step A C u₁ x₁ v₁ tr₁ hrule hsub ih =>
    intro j hj
    cases j with
    | zero =>
      exact ⟨A, [], u₁ ++ x₁ ++ v₁, [], (A, u₁, v₁) :: tr₁, by simp, rfl, .refl A,
        .step hrule hsub⟩
    | succ j =>
      have hj' : j ≤ tr₁.length := by simp only [List.length_cons] at hj; omega
      obtain ⟨B, u₂, x, v₂, tr', hx, hlen, hseg, htr'⟩ := ih j hj'
      refine ⟨B, u₁ ++ u₂, x, v₂ ++ v₁, tr', ?_, ?_, .step hrule hseg, htr'⟩
      · rw [hx]; simp [List.append_assoc]
      · simp only [List.length_cons]; omega

/-- **Linear Pumping Lemma (`linear_pumping_lemma`):**
for every linear grammar `G : GRCFG α n` there is a pumping length `p = (n + 1) * maxRuleLen G`
such that every word `w ∈ G.lang` with `p < w.length` decomposes as
`w = u ++ v ++ x ++ y ++ z` with `|u| + |v| + |y| + |z| ≤ p`, `0 < |v| + |y|` (provided we pump
the *outermost* repeated nonterminal — wait: if a repeated loop happens to have `v = []` and
`y = []`, we take a *minimal-trace-length* derivation of `w` so NO loop can be empty!). -/
theorem linear_pumping_lemma {α : Type*} {n : ℕ} {G : GRCFG α n}
    (hlin : IsLinearGrammar G) :
    ∃ p : ℕ, ∀ w ∈ G.lang, p < w.length →
      ∃ u v x y z : List α,
        w = u ++ v ++ x ++ y ++ z ∧
        u.length + v.length + y.length + z.length ≤ p ∧
        0 < v.length + y.length ∧
        ∀ m : ℕ, u ++ powWord v m ++ x ++ powWord y m ++ z ∈ G.lang := by
  let M := maxRuleLen G
  refine ⟨(n + 1) * M, fun w hw hlen => ?_⟩
  -- Pick a `LinTrace` of `w` with minimal length using `Nat.find`.
  have hex : ∃ d : ℕ, ∃ tr, tr.length = d ∧ LinTrace G G.start w tr := by
    obtain ⟨tr, htr⟩ := exists_linTrace_of_isLinear hlin hw
    exact ⟨tr.length, tr, rfl, htr⟩
  classical
  let d₀ := Nat.find hex
  obtain ⟨tr, htr_len, htr⟩ := Nat.find_spec hex
  have hmin : ∀ tr', LinTrace G G.start w tr' → d₀ ≤ tr'.length :=
    fun tr' htr' => Nat.find_min' hex ⟨tr', rfl, htr'⟩
  -- Because `(n + 1) * M < w.length ≤ (d₀ + 1) * M`, we must have `n < d₀` (so `n + 1 ≤ d₀`).
  have hw_le : w.length ≤ (tr.length + 1) * M := linTrace_length_le htr
  have hd_gt : n < d₀ := by
    by_contra hle
    have hdle : d₀ ≤ n := by omega
    have hmul : (tr.length + 1) * M ≤ (n + 1) * M := by
      rw [htr_len]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  have htr_ge : n + 1 ≤ tr.length := by omega
  let headNT : Fin (n + 1) → Fin n := fun j => (tr[j.val]'(by omega)).1
  obtain ⟨p₁, p₂, hpne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt headNT hcard
  -- Helper: if `tr` has `LinTrace G A w tr`, then for any `j < tr.length`, the `j`-th split's
  -- nonterminal `B` equals `(tr[j]).1`!
  have hsplit_head : ∀ {A : Fin n} {w₀ : List α} {t : List (Fin n × List α × List α)},
      LinTrace G A w₀ t → ∀ (j : ℕ) (hj : j < t.length),
        ∃ (u x v : List α) (t' : List (Fin n × List α × List α)),
          w₀ = u ++ x ++ v ∧ t'.length = t.length - j ∧
          LinSeg G A (t[j]'hj).1 u v j ∧ LinTrace G (t[j]'hj).1 x t' ∧
          ∀ (r : ℕ) (hr : r < t'.length) (hjr : j + r < t.length),
            (t'[r]'hr).1 = (t[j + r]'hjr).1 := by
    intro A w₀ t ht
    induction ht with
    | base _ => intro j hj; cases hj
    | @step A C u₁ x₁ v₁ t₁ hrule hsub ih =>
      intro j hj
      cases j with
      | zero =>
        exact ⟨[], u₁ ++ x₁ ++ v₁, [], (A, u₁, v₁) :: t₁, by simp, rfl, .refl A,
          .step hrule hsub, fun r hr hjr => by simp⟩
      | succ j =>
        have hj' : j < t₁.length := by simp only [List.length_cons] at hj; omega
        obtain ⟨u₂, x, v₂, t', hx, hlen, hseg, htr', hidx⟩ := ih j hj'
        refine ⟨u₁ ++ u₂, x, v₂ ++ v₁, t', ?_, ?_, .step hrule hseg, htr', ?_⟩
        · rw [hx]; simp [List.append_assoc]
        · simp only [List.length_cons]; omega
        · intro r hr hjr
          have hjr' : j + r < t₁.length := by simp only [List.length_cons] at hjr; omega
          have := hidx r hr hjr'
          simpa [Nat.succ_add] using this
  -- Order `p₁, p₂` so `k₁ < k₂ < n + 1`.
  suffices hpair : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < tr.length) (hk₂ : k₂ < tr.length),
      k₁ < k₂ → k₂ ≤ n → (tr[k₁]'hk₁).1 = (tr[k₂]'hk₂).1 →
      ∃ u v x y z : List α,
        w = u ++ v ++ x ++ y ++ z ∧
        u.length + v.length + y.length + z.length ≤ (n + 1) * M ∧
        0 < v.length + y.length ∧
        ∀ m : ℕ, u ++ powWord v m ++ x ++ powWord y m ++ z ∈ G.lang by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpne) with hlt | hgt
    · exact hpair p₁.val p₂.val (by omega) (by omega) hlt (by omega) hpeq
    · exact hpair p₂.val p₁.val (by omega) (by omega) hgt (by omega) hpeq.symm
  intro k₁ k₂ hk₁ hk₂ hlt hk₂_le heqNT
  -- First split `htr` at `k₁`:
  obtain ⟨u, w₁, z, tr₁, hw1, hlen1, hseg1, htr1, hidx1⟩ := hsplit_head htr k₁ hk₁
  -- Now split `htr1` at `k₂ - k₁`:
  have hdiff_lt : k₂ - k₁ < tr₁.length := by omega
  obtain ⟨v, x, y, tr₂, hw2, hlen2, hseg2, htr2, _⟩ := hsplit_head htr1 (k₂ - k₁) hdiff_lt
  have hB_eq : (tr₁[k₂ - k₁]'hdiff_lt).1 = (tr[k₁]'hk₁).1 := by
    have hk_eq : k₁ + (k₂ - k₁) = k₂ := by omega
    have h1 := hidx1 (k₂ - k₁) hdiff_lt (by omega)
    rw [h1]
    simpa [hk_eq] using heqNT.symm
  -- Rewrite `hseg2` and `htr2` using `hB_eq` so the loop starts and ends at `B := (tr[k₁]).1`.
  set B := (tr[k₁]'hk₁).1
  have hseg2' : LinSeg G B B v y (k₂ - k₁) := by
    rw [hB_eq] at hseg2
    exact hseg2
  have htr2' : LinTrace G B x tr₂ := by
    rw [hB_eq] at htr2
    exact htr2
  -- Show `0 < v.length + y.length` by minimality of `d₀ = tr.length`:
  have hpos : 0 < v.length + y.length := by
    by_contra hzero
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hw_short : w = u ++ x ++ z := by
      rw [hw1, hw2, hv0, hy0]; simp
    have hsplice : ∀ {A₁ A₂ : Fin n} {p q mid : List α} {k : ℕ} {t_end : List (Fin n × List α × List α)},
        LinSeg G A₁ A₂ p q k → LinTrace G A₂ mid t_end →
          ∃ t_all, t_all.length = k + t_end.length ∧ LinTrace G A₁ (p ++ mid ++ q) t_all := by
      intro A₁ A₂ p q mid k t_end hs
      induction hs with
      | refl _ =>
        intro ht_end
        exact ⟨t_end, by simp, by simpa using ht_end⟩
      | @step A₁ C A₂ u₀ v₀ u' v' k₀ hrule _ ihs =>
        intro ht_end
        obtain ⟨t_mid, ht_mid_len, ht_mid⟩ := ihs ht_end
        refine ⟨(A₁, u₀, v₀) :: t_mid, by simp [ht_mid_len]; omega, ?_⟩
        simpa [List.append_assoc] using LinTrace.step hrule ht_mid
    obtain ⟨t_all, ht_all_len, ht_all⟩ := hsplice hseg1 htr2'
    rw [← hw_short] at ht_all
    have hge := hmin t_all ht_all
    omega
  -- Length bound: `|u| + |z| ≤ k₁ * M` and `|v| + |y| ≤ (k₂ - k₁) * M`, so sum ≤ `k₂ * M ≤ (n + 1) * M`.
  have hlen_uz : u.length + z.length ≤ k₁ * M := linSeg_length_le hseg1
  have hlen_vy : v.length + y.length ≤ (k₂ - k₁) * M := linSeg_length_le hseg2'
  have hsum_le : u.length + v.length + y.length + z.length ≤ (n + 1) * M := by
    have h1 : k₁ * M + (k₂ - k₁) * M = k₂ * M := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    have h2 : k₂ * M ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
    omega
  refine ⟨u, v, x, y, z, ?_, hsum_le, hpos, fun m => ?_⟩
  · rw [hw1, hw2]; simp [List.append_assoc]
  · have d1 : Derives G [.nonterm G.start] (embedWord u ++ [.nonterm B] ++ embedWord z) :=
      derives_of_linSeg hseg1
    have dloop : Derives G [.nonterm B]
        (embedWord (powWord v m) ++ [.nonterm B] ++ embedWord (powWord y m)) :=
      derives_pump_linLoop (derives_of_linSeg hseg2') m
    have d2 : Derives G [.nonterm B] (embedWord x) := derives_of_linTrace htr2'
    have dmid : Derives G [.nonterm B]
        (embedWord (powWord v m) ++ embedWord x ++ embedWord (powWord y m)) :=
      dloop.trans (by
        simpa only [List.append_assoc] using
          (d2.append_right (embedWord (powWord y m))).append_left (embedWord (powWord v m)))
    have dfull := d1.trans (by
      simpa only [List.append_assoc] using
        (dmid.append_right (embedWord z)).append_left (embedWord u))
    simpa [GRCFG.lang, GRCFG.langFrom, embedWord_append, List.append_assoc] using dfull

/-! ### Witness 1: `{ a^n b^n }` (`REG ⊊ LinearCFL`) -/

/-- The language `anbnLang := { List.replicate n false ++ List.replicate n true | n : ℕ }` over `Bool`. -/
def anbnLang : Lang Bool :=
  { w | ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true }

/-- The 1-nonterminal linear (and sequential) CFG `S → false S true | ε`. -/
def anbnCFG : GRCFG Bool 1 where
  start := 0
  rules := [⟨0, []⟩, ⟨0, [.term false, .nonterm 0, .term true]⟩]

/-- `anbnCFG` is both linear and sequential. -/
theorem anbnCFG_linear_and_sequential :
    IsLinearGrammar anbnCFG ∧ IsSequentialGrammar anbnCFG := by
  constructor
  · intro r hr
    simp only [anbnCFG, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [nontermCount]
  · intro r _ B _
    have h1 : r.lhs.val = 0 := by omega
    omega

/-- `anbnCFG` generates `anbnLang`. -/
theorem anbnCFG_lang_eq : anbnCFG.lang = anbnLang := by
  ext w
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (hasTreeLt_iff_derives anbnCFG 0 w).mpr hw
    suffices h : ∀ k w, HasTreeLt anbnCFG k 0 w → w ∈ anbnLang from h k w hk
    intro k
    induction k with
    | zero => intro w h; exact False.elim ((hasTreeLt_zero _ _ _).mp h)
    | succ k ih =>
      intro w h
      obtain ⟨r, hr, _, hrw⟩ := (hasTreeLt_succ_iff anbnCFG k 0 w).mp h
      simp only [anbnCFG, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [(yieldsLt_nil _ k w).mp hrw]
        exact ⟨0, rfl⟩
      · simp only [yieldsLt_cons_term] at hrw
        obtain ⟨w₁, rfl, hw₁⟩ := hrw
        have hsplit := (yieldsLt_append_iff anbnCFG k [.nonterm 0] [.term true] w₁).mp hw₁
        obtain ⟨u, v, rfl, hu, hv⟩ := hsplit
        simp only [yieldsLt_cons_term, yieldsLt_nil] at hv
        obtain ⟨v', rfl, rfl⟩ := hv
        obtain ⟨m, rfl⟩ := ih u hu
        refine ⟨m + 1, ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
  · rintro ⟨m, rfl⟩
    induction m with
    | zero =>
      have hmem : (⟨0, []⟩ : GRRule Bool 1) ∈ anbnCFG.rules := by simp [anbnCFG]
      exact Derives.single (by simpa [anbnCFG, embedWord] using Step.mk hmem [] [])
    | succ m ih =>
      have hmem : (⟨0, [.term false, .nonterm 0, .term true]⟩ : GRRule Bool 1) ∈
          anbnCFG.rules := by simp [anbnCFG]
      have hstep : Step anbnCFG [.nonterm 0] [.term false, .nonterm 0, .term true] := by
        simpa using Step.mk hmem [] []
      have ih' : Derives anbnCFG [.nonterm 0]
          (embedWord (List.replicate m false ++ List.replicate m true)) := ih
      have hmid : Derives anbnCFG [.term false, .nonterm 0, .term true]
          ([.term false] ++ embedWord (List.replicate m false ++ List.replicate m true) ++ [.term true]) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          (ih'.append_right [.term true]).append_left [.term false]
      have hcomb := Derives.step hstep hmid
      have hrew : List.replicate (m + 1) false ++ List.replicate (m + 1) true =
          [false] ++ (List.replicate m false ++ List.replicate m true) ++ [true] := by
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      rw [hrew]
      change Derives anbnCFG [.nonterm 0]
        (embedWord ([false] ++ (List.replicate m false ++ List.replicate m true) ++ [true]))
      simpa [embedWord, List.map_append] using hcomb

/-- `anbnLang` is linear (and hence sequential and CFL). -/
theorem anbn_isLinear_and_sequential : IsLinearCFL anbnLang ∧ IsSequentialCFL anbnLang :=
  ⟨⟨1, anbnCFG, anbnCFG_linear_and_sequential.1, anbnCFG_lang_eq⟩,
   ⟨1, anbnCFG, anbnCFG_linear_and_sequential.2, anbnCFG_lang_eq⟩⟩

/-- `anbnLang` is NOT regular (proved via Mathlib's Myhill–Nerode theorem: the left quotients
by `List.replicate k false` are pairwise distinct). -/
theorem anbn_not_regular : ¬ Language.IsRegular (anbnLang : Language Bool) := by
  intro hreg
  let L : Language Bool := anbnLang
  have hfin : (Set.range L.leftQuotient).Finite := hreg.finite_range_leftQuotient
  have hinj : Function.Injective (fun k : ℕ => L.leftQuotient (List.replicate k false)) := by
    intro k₁ k₂ h
    dsimp only at h
    have hmem : List.replicate k₁ true ∈ L.leftQuotient (List.replicate k₁ false) := ⟨k₁, rfl⟩
    rw [h] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hcountF := congrArg (List.count false) hm
    have hcountT := congrArg (List.count true) hm
    simp [List.count_append, List.count_replicate] at hcountF hcountT
    omega
  have hinf : Set.Infinite (Set.range (fun k : ℕ => L.leftQuotient (List.replicate k false))) :=
    Set.infinite_range_of_injective hinj
  exact hinf (hfin.subset (by rintro _ ⟨k, rfl⟩; exact ⟨List.replicate k false, rfl⟩))

/-! ### Witness 2: `{ a^n b^n c^m d^m }` (`LinearCFL ⊊ SequentialCFL`) -/

/-- The language `anbncmdmLang := { 0^n 1^n 2^m 3^m | n, m : ℕ }` over `Fin 4`. -/
def anbncmdmLang : Lang (Fin 4) :=
  langMul
    { w | ∃ n : ℕ, w = List.replicate n (0 : Fin 4) ++ List.replicate n (1 : Fin 4) }
    { w | ∃ m : ℕ, w = List.replicate m (2 : Fin 4) ++ List.replicate m (3 : Fin 4) }

/-- Helper 1-nonterminal sequential grammar for `{ a^n b^n }` over any alphabet `α`. -/
def pairAnBnCFG {α : Type*} (a b : α) : GRCFG α 1 where
  start := 0
  rules := [⟨0, []⟩, ⟨0, [.term a, .nonterm 0, .term b]⟩]

/-- `pairAnBnCFG a b` is sequential and generates `{ a^n b^n | n : ℕ }`. -/
theorem pairAnBnCFG_spec {α : Type*} (a b : α) :
    IsSequentialGrammar (pairAnBnCFG a b) ∧
    (pairAnBnCFG a b).lang = { w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b } := by
  refine ⟨fun r _ B _ => ?_, ?_⟩
  · have h1 : r.lhs.val = 0 := by omega
    omega
  · ext w
    constructor
    · intro hw
      obtain ⟨k, hk⟩ := (hasTreeLt_iff_derives (pairAnBnCFG a b) 0 w).mpr hw
      suffices h : ∀ k w, HasTreeLt (pairAnBnCFG a b) k 0 w →
          ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b from h k w hk
      intro k
      induction k with
      | zero => intro w h; exact False.elim ((hasTreeLt_zero _ _ _).mp h)
      | succ k ih =>
        intro w h
        obtain ⟨r, hr, _, hrw⟩ := (hasTreeLt_succ_iff (pairAnBnCFG a b) k 0 w).mp h
        simp only [pairAnBnCFG, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [(yieldsLt_nil _ k w).mp hrw]; exact ⟨0, rfl⟩
        · simp only [yieldsLt_cons_term] at hrw
          obtain ⟨w₁, rfl, hw₁⟩ := hrw
          have hsplit := (yieldsLt_append_iff (pairAnBnCFG a b) k [.nonterm 0] [.term b] w₁).mp hw₁
          obtain ⟨u, v, rfl, hu, hv⟩ := hsplit
          simp only [yieldsLt_cons_term, yieldsLt_nil] at hv
          obtain ⟨v', rfl, rfl⟩ := hv
          obtain ⟨m, rfl⟩ := ih u hu
          refine ⟨m + 1, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simp [List.append_assoc]
    · rintro ⟨m, rfl⟩
      induction m with
      | zero =>
        have hmem : (⟨0, []⟩ : GRRule α 1) ∈ (pairAnBnCFG a b).rules := by simp [pairAnBnCFG]
        exact Derives.single (by simpa [pairAnBnCFG, embedWord] using Step.mk hmem [] [])
      | succ m ih =>
        have hmem : (⟨0, [.term a, .nonterm 0, .term b]⟩ : GRRule α 1) ∈
            (pairAnBnCFG a b).rules := by simp [pairAnBnCFG]
        have hstep : Step (pairAnBnCFG a b) [.nonterm 0] [.term a, .nonterm 0, .term b] := by
          simpa using Step.mk hmem [] []
        have ih' : Derives (pairAnBnCFG a b) [.nonterm 0]
            (embedWord (List.replicate m a ++ List.replicate m b)) := ih
        have hmid : Derives (pairAnBnCFG a b) [.term a, .nonterm 0, .term b]
            ([.term a] ++ embedWord (List.replicate m a ++ List.replicate m b) ++ [.term b]) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            (ih'.append_right [.term b]).append_left [.term a]
        have hrew : List.replicate (m + 1) a ++ List.replicate (m + 1) b =
            [a] ++ (List.replicate m a ++ List.replicate m b) ++ [b] := by
          rw [List.replicate_succ, List.replicate_succ']
          simp [List.append_assoc]
        rw [hrew]
        change Derives (pairAnBnCFG a b) [.nonterm 0]
          (embedWord ([a] ++ (List.replicate m a ++ List.replicate m b) ++ [b]))
        simpa [embedWord, List.map_append] using Derives.step hstep hmid

/-- `anbncmdmLang` is sequential (concatenation of two 1-nonterminal sequential grammars). -/
theorem anbncmdm_isSequential : IsSequentialCFL anbncmdmLang :=
  sequential_concat
    ⟨1, pairAnBnCFG (0 : Fin 4) (1 : Fin 4), pairAnBnCFG_spec 0 1⟩
    ⟨1, pairAnBnCFG (2 : Fin 4) (3 : Fin 4), pairAnBnCFG_spec 2 3⟩

/-- Every word in `anbncmdmLang` has equal counts of `0` and `1`, and equal counts of `2` and `3`. -/
theorem anbncmdm_counts {w : List (Fin 4)} (hw : w ∈ anbncmdmLang) :
    w.count 0 = w.count 1 ∧ w.count 2 = w.count 3 := by
  rcases hw with ⟨u, ⟨n, rfl⟩, v, ⟨m, rfl⟩, rfl⟩
  simp [List.count_append, List.count_replicate]

/-- Count of an element in `powWord v k` equals `k * v.count c`. -/
theorem count_powWord {α : Type*} [DecidableEq α] (v : List α) (c : α) :
    ∀ k : ℕ, (powWord v k).count c = k * v.count c
  | 0 => by simp [powWord]
  | k + 1 => by
    simp only [powWord, List.count_append, count_powWord v c k, Nat.add_mul, Nat.one_mul]
    omega

/-- `anbncmdmLang` is NOT linear (`LinearCFL ⊊ SequentialCFL`), proved via `linear_pumping_lemma`:
pumping `w = 0^q 1^q 2^q 3^q` (`q = p + 1`) forces `u ++ v` to lie inside `0^q` and `y ++ z` to
lie inside `3^q`, so pumping changes `count 0` and `count 3` without changing `count 1` or
`count 2`, contradicting `anbncmdm_counts`! -/
theorem anbncmdm_not_linear : ¬ IsLinearCFL anbncmdmLang := by
  rintro ⟨n, G, hlin, hG⟩
  obtain ⟨p, hpump⟩ := linear_pumping_lemma hlin
  let q := p + 1
  let w : List (Fin 4) :=
    List.replicate q 0 ++ List.replicate q 1 ++ List.replicate q 2 ++ List.replicate q 3
  have hw_mem : w ∈ G.lang := by
    rw [hG]
    exact ⟨List.replicate q 0 ++ List.replicate q 1, ⟨q, rfl⟩,
      List.replicate q 2 ++ List.replicate q 3, ⟨q, rfl⟩, by simp [w, List.append_assoc]⟩
  have hw_len : p < w.length := by
    simp [w, q]; omega
  obtain ⟨u, v, x, y, z, hw_eq, hbound, hpos, hpumped⟩ := hpump w hw_mem hw_len
  -- Since `|u ++ v| ≤ p < q`, every letter in `u ++ v` is `0` (it is a prefix of `0^q ...`).
  have huv_sub : ∀ c ∈ u ++ v, c = (0 : Fin 4) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi_q : i < q := by rw [List.length_append] at hi; omega
    have hw' : w = (u ++ v) ++ (x ++ y ++ z) := by rw [hw_eq]; simp [List.append_assoc]
    have hi_w : i < w.length := by rw [hw', List.length_append]; omega
    have hget : (u ++ v)[i]'hi = w[i]'hi_w := by
      have h := List.getElem_append_left (bs := x ++ y ++ z) hi (h' := by rw [← hw']; exact hi_w)
      simpa only [← hw'] using h.symm
    have hw'' : w = List.replicate q 0 ++ (List.replicate q 1 ++ List.replicate q 2 ++
        List.replicate q 3) := by simp [w, List.append_assoc]
    have hw_get : w[i]'hi_w = 0 := by
      have hi_rep : i < (List.replicate q (0 : Fin 4)).length := by simpa using hi_q
      have h := List.getElem_append_left
        (bs := List.replicate q (1 : Fin 4) ++ List.replicate q 2 ++ List.replicate q 3) hi_rep
        (h' := by rw [← hw'']; exact hi_w)
      rw [List.getElem_replicate] at h
      simpa only [← hw''] using h
    exact hget.trans hw_get
  -- Similarly, since `|y ++ z| ≤ p < q`, every letter in `y ++ z` is `3` (suffix of `... 3^q`).
  have hyz_sub : ∀ c ∈ y ++ z, c = (3 : Fin 4) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlen_yz : (y ++ z).length ≤ p := by rw [List.length_append]; omega
    have hw' : w = (u ++ v ++ x) ++ (y ++ z) := by rw [hw_eq]; simp [List.append_assoc]
    have hpref_len : (u ++ v ++ x).length + (y ++ z).length = w.length := by
      have hlen_app := List.length_append (as := u ++ v ++ x) (bs := y ++ z)
      rw [← hw'] at hlen_app
      exact hlen_app.symm
    have hidx_lt : (u ++ v ++ x).length + i < w.length := by omega
    have hget : (y ++ z)[i]'hi = w[(u ++ v ++ x).length + i]'hidx_lt := by
      have h := List.getElem_append_right (as := u ++ v ++ x) (bs := y ++ z)
        (i := (u ++ v ++ x).length + i) (h₁ := Nat.le_add_right _ _)
        (h₂ := by rw [← hw']; exact hidx_lt)
      simp only [Nat.add_sub_cancel_left] at h
      simpa only [← hw'] using h.symm
    have hw'' : w = (List.replicate q 0 ++ List.replicate q 1 ++ List.replicate q 2) ++
        List.replicate q 3 := by simp [w, List.append_assoc]
    have hw_get : w[(u ++ v ++ x).length + i]'hidx_lt = 3 := by
      have hwlen : w.length = 4 * q := by simp [w]; omega
      have hge : (List.replicate q (0 : Fin 4) ++ List.replicate q 1 ++ List.replicate q 2).length ≤
          (u ++ v ++ x).length + i := by
        have hlen3 : (List.replicate q (0 : Fin 4) ++ List.replicate q 1 ++
            List.replicate q 2).length = 3 * q := by
          simp only [List.length_append, List.length_replicate]; omega
        rw [hlen3]
        omega
      have h := List.getElem_append_right
        (as := List.replicate q (0 : Fin 4) ++ List.replicate q 1 ++ List.replicate q 2)
        (bs := List.replicate q (3 : Fin 4))
        (i := (u ++ v ++ x).length + i) (h₁ := hge) (h₂ := by rw [← hw'']; exact hidx_lt)
      rw [List.getElem_replicate] at h
      simpa only [← hw''] using h
    exact hget.trans hw_get
  -- Hence `v` consists purely of `0`s (`v.count 0 = v.length`, `v.count 1 = 0`, `v.count 2 = 0`,
  -- `v.count 3 = 0`) and `y` consists purely of `3`s.
  have hv_all0 : ∀ c ∈ v, c = (0 : Fin 4) := fun c hc => huv_sub c (List.mem_append_right u hc)
  have hy_all3 : ∀ c ∈ y, c = (3 : Fin 4) := fun c hc => hyz_sub c (List.mem_append_left z hc)
  have hcount_all : ∀ {L : List (Fin 4)} {a : Fin 4}, (∀ c ∈ L, c = a) →
      L.count a = L.length ∧ ∀ b : Fin 4, b ≠ a → L.count b = 0 := by
    intro L a hL
    induction L with
    | nil => simp
    | cons d ds ih =>
      have hd : d = a := hL d List.mem_cons_self
      subst hd
      obtain ⟨h1, h2⟩ := ih (fun c hc => hL c (List.mem_cons_of_mem _ hc))
      refine ⟨by simp [h1], fun b hb => ?_⟩
      simp [hb.symm, h2 b hb]
  obtain ⟨hv0, hv_other⟩ := hcount_all hv_all0
  obtain ⟨hy3, hy_other⟩ := hcount_all hy_all3
  -- Pump with `m = 0`: `w₀ = u ++ x ++ z ∈ anbncmdmLang`.
  have hw0_mem : u ++ powWord v 0 ++ x ++ powWord y 0 ++ z ∈ anbncmdmLang := hG ▸ hpumped 0
  have hw1_mem : u ++ powWord v 1 ++ x ++ powWord y 1 ++ z ∈ anbncmdmLang := hG ▸ hpumped 1
  obtain ⟨hc01_0, hc23_0⟩ := anbncmdm_counts hw0_mem
  obtain ⟨hc01_1, hc23_1⟩ := anbncmdm_counts hw1_mem
  simp only [powWord, List.append_nil, List.count_append] at hc01_0 hc23_0 hc01_1 hc23_1
  have hv1 : v.count 1 = 0 := hv_other 1 (by decide)
  have hv2 : v.count 2 = 0 := hv_other 2 (by decide)
  have hv3 : v.count 3 = 0 := hv_other 3 (by decide)
  have hy0 : y.count 0 = 0 := hy_other 0 (by decide)
  have hy1 : y.count 1 = 0 := hy_other 1 (by decide)
  have hy2 : y.count 2 = 0 := hy_other 2 (by decide)
  omega

/-- **Flagship Theorem 3 — Strict Formal-Language Hierarchy (`gr62_hierarchy_and_witnesses`):**
1. Every regular language over a finite alphabet is sequential (`REG ⊆ SequentialCFL`), and every
   sequential language is context-free (`SequentialCFL ⊆ CFL`).
2. `REG ⊊ LinearCFL` (witnessed by `anbnLang`).
3. `LinearCFL ⊊ SequentialCFL` (witnessed by `anbncmdmLang`). -/
theorem gr62_hierarchy_and_witnesses :
    (∀ {α : Type*} [Fintype α] (L : Language α), L.IsRegular → IsSequentialCFL (L : Lang α)) ∧
    (∀ {α : Type*} (L : Lang α), IsSequentialCFL L → IsGRCFL L) ∧
    (IsLinearCFL anbnLang ∧ IsSequentialCFL anbnLang ∧
      ¬ Language.IsRegular (anbnLang : Language Bool)) ∧
    (IsSequentialCFL anbncmdmLang ∧ IsGRCFL anbncmdmLang ∧ ¬ IsLinearCFL anbncmdmLang) :=
  ⟨fun _ h => reg_isSequential h,
   fun _ h => isGRCFL_of_isSequentialCFL h,
   ⟨anbn_isLinear_and_sequential.1, anbn_isLinear_and_sequential.2, anbn_not_regular⟩,
   ⟨anbncmdm_isSequential, isGRCFL_of_isSequentialCFL anbncmdm_isSequential, anbncmdm_not_linear⟩⟩

/-! ## Section 3: Kernel-Verified Concrete Kleene-Iterate & Arden Witnesses -/

/-- The 1-variable polynomial system `X = false · X · true ∪ {[]}`. -/
def anbnPolySys : LangSys Bool 1 :=
  fun _ => .add (.mul (.term false) (.mul (.var 0) (.term true))) .one

/-- **Kernel-Verified Kleene Iterates `iter 0..3` for `X = a X b ∪ {ε}`:**
- `iter 0 = ∅`
- `iter 1 = {[]}`
- `iter 2 = {[], [false, true]}`
- `iter 3 = {[], [false, true], [false, false, true, true]}` -/
theorem gr62_witness_anbn_iter0_to_3 :
    iterSys anbnPolySys 0 0 = ∅ ∧
    iterSys anbnPolySys 1 0 = {[]} ∧
    iterSys anbnPolySys 2 0 = {[], [false, true]} ∧
    iterSys anbnPolySys 3 0 = {[], [false, true], [false, false, true, true]} := by
  have h0 : iterSys anbnPolySys 0 0 = ∅ := rfl
  have h1 : iterSys anbnPolySys 1 0 = {[]} := by
    ext w
    simp [iterSys, evalSys, anbnPolySys, evalPoly]
  have h2 : iterSys anbnPolySys 2 0 = {[], [false, true]} := by
    ext w
    change w ∈ langAdd (langMul (langChar false)
      (langMul (iterSys anbnPolySys 1 0) (langChar true))) langOne ↔
      w ∈ ({[], [false, true]} : Lang Bool)
    rw [h1]
    simp only [mem_langAdd, mem_langMul, mem_langChar, mem_langOne, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨u, rfl, v, ⟨s, rfl, t, rfl, rfl⟩, rfl⟩ | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl ⟨[false], rfl, [true], ⟨[], rfl, [true], rfl, rfl⟩, rfl⟩
  have h3 : iterSys anbnPolySys 3 0 = {[], [false, true], [false, false, true, true]} := by
    ext w
    change w ∈ langAdd (langMul (langChar false)
      (langMul (iterSys anbnPolySys 2 0) (langChar true))) langOne ↔
      w ∈ ({[], [false, true], [false, false, true, true]} : Lang Bool)
    rw [h2]
    simp only [mem_langAdd, mem_langMul, mem_langChar, mem_langOne, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨u, rfl, v, ⟨s, hs, t, rfl, rfl⟩, rfl⟩ | rfl)
      · rcases hs with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl ⟨[false], rfl, [true], ⟨[], Or.inl rfl, [true], rfl, rfl⟩, rfl⟩
      · exact Or.inl ⟨[false], rfl, [false, true, true],
          ⟨[false, true], Or.inr rfl, [true], rfl, rfl⟩, rfl⟩
  exact ⟨h0, h1, h2, h3⟩

/-- **Kernel-Verified Arden Witness (`X = a X ∪ {b}`):**
`langMul (langStar (langChar false)) (langChar true)` is the *unique* solution of
`X = {[false]} · X ∪ {[true]}`, containing `[true]`, `[false, true]`, and `[false, false, true]`. -/
theorem gr62_witness_arden_ax_add_b :
    let A : Lang Bool := langChar false
    let B : Lang Bool := langChar true
    let L : Lang Bool := langMul (langStar A) B
    (∀ X : Lang Bool, X = langAdd (langMul A X) B → X = L) ∧
    [true] ∈ L ∧ [false, true] ∈ L ∧ [false, false, true] ∈ L ∧ [] ∉ L := by
  refine ⟨fun X hX => (gr62_arden_lemma (langChar false) (langChar true)).2 (by simp) X hX,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨[], nil_mem_langStar _, [true], rfl, rfl⟩
  · exact ⟨[false], subset_langStar _ rfl, [true], rfl, rfl⟩
  · refine ⟨[false, false], ?_, [true], rfl, rfl⟩
    exact mem_langStar.mpr ⟨2, ⟨[false], rfl, [false], ⟨[false], rfl, [], rfl, rfl⟩, rfl⟩⟩
  · rintro ⟨u, _, v, hv, hnil⟩
    have hv0 : v = [] := (List.append_eq_nil_iff.mp hnil.symm).2
    rw [mem_langChar] at hv
    rw [hv0] at hv
    cases hv

/-- **Kernel-Verified Non-Uniqueness Witness (`X = X ∪ {a}`):**
both `{[true]}` (the least fixed point) and `{[true], [false]}` (strictly larger) are fixed points
of `unguardedSelfSys true`. -/
theorem gr62_witness_non_unique_fixpoint :
    let S := unguardedSelfSys true
    lfpSys S 0 = {[true]} ∧
    evalSys S (fun _ => {[true]}) = (fun _ => {[true]}) ∧
    evalSys S (fun _ => {[true], [false]}) = (fun _ => {[true], [false]}) ∧
    ({[true]} : Lang Bool) ⊂ {[true], [false]} := by
  refine ⟨(gr62_non_unique_fixpoint_example true).1,
    (gr62_non_unique_fixpoint_example true).2 _ rfl,
    (gr62_non_unique_fixpoint_example true).2 _ (Or.inl rfl),
    ⟨fun _ hw => Or.inl hw, fun hsub => ?_⟩⟩
  have hmem : [false] ∈ ({[true]} : Lang Bool) := hsub (Or.inr rfl)
  simp at hmem

end PNP.GR62SequentialVsDefinableTheorem
