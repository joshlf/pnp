/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Dyck Languages, Greibach Normal Form, and Inverse Homomorphisms

This module builds the formal-language foundations for Sheila A. Greibach, *The Hardest
Context-Free Language*, SIAM Journal on Computing 2(4):304–310 (1973),
`doi:10.1137/0202025`.

## Prior Art Note

General context-free grammars and normal forms have been mechanized in several interactive theorem
provers, including Isabelle/HOL's Archive of Formal Proofs (`Context_Free_Grammar`) and Lean 4
formal-language libraries (`cslib-frontier`'s `ContextFreeGrammar.lean`). This module provides a
self-contained development tailored to Greibach's universal completeness reduction.

## Main Components

1. **Concrete Context-Free Grammars (`G73CFG`) and Sentential Equivalence:**
   - Parse-forest derivation `DerivesSeq`, single-nonterminal derivation `G73CFG.Derives`, and
     equivalence with textbook one-step sentential-form rewriting `SententialDerives`.
   - Context-free languages `IsCFL` over arbitrary alphabets, reindexing, and homomorphic image
     closure `homImage_preserves_cfl`.
2. **Constructive Greibach Normal Form (`toGNF_nonempty`):**
   - Binarization and terminal lifting (`toBinCFG`), ε- and unit-rule elimination into pure
     Chomsky Normal Form (`binToCNF`), and the 6-rule left-corner transformation (`cnfToGNF`)
     yielding strict 2-Greibach Normal Form (`IsGNF`) for `L(G) \ {[]}`.
3. **2-Pair Dyck Language (`Dyck2`), 6-Symbol Alphabet (`G73Sym`), and Binary Prefix-Free Code:**
   - Inductive `Dyck2` grammar and deterministic stack automaton `dyck2Run`, with exact
     equivalence `dyck2_iff_stack_balanced`.
   - Greibach's 6-symbol alphabet `G73Sym = { (, ), [, ], c, d }`, nondeterministic choice-list
     encoding `encodeChoices`, and injective fixed-width 3-bit binary encoding `binEncodeWord`.
4. **Inverse Homomorphism Closure (`invHom_preserves_cfl`, `invHom_preserves_time_space`):**
   - Transducer-product grammar construction proving `IsCFL` is closed under arbitrary (possibly
     erasing) inverse homomorphisms `invHom h L`.
   - Constant-factor length, time, space, `P`, `L`, `NC`, and linear-time pullback theorems.
-/

namespace PNP.Greib73BinaryDyckAndGNFCore

/-! ## Section 1: Concrete Context-Free Grammars -/

/-- A symbol of a context-free grammar: either a terminal in `Σ` or a nonterminal in `N`. -/
inductive G73Symb (N T : Type) where
  -- A terminal symbol.
  | term (a : T)
  -- A nonterminal symbol.
  | nonterm (A : N)
  deriving DecidableEq, Repr

/-- A concrete context-free grammar with nonterminal type `N` and terminal alphabet `Σ`. -/
structure G73CFG (N T : Type) where
  -- Start nonterminal.
  start : N
  -- Finite list of productions `A → rhs`.
  rules : List (N × List (G73Symb N T))

/-- `DerivesSeq G α w` states that the sentential form `α` derives the terminal word `w`
    via a finite parse forest in `G`. -/
inductive DerivesSeq {N T : Type} (G : G73CFG N T) : List (G73Symb N T) → List T → Prop where
  -- The empty sentential form derives the empty word.
  | nil : DerivesSeq G [] []
  -- A leading terminal contributes itself to the derived word.
  | cons_term {a : T} {rest : List (G73Symb N T)} {w : List T} :
      DerivesSeq G rest w → DerivesSeq G (.term a :: rest) (a :: w)
  -- A leading nonterminal expands by some production in `G.rules`.
  | cons_nonterm {A : N} {rhs rest : List (G73Symb N T)} {u v : List T} :
      (A, rhs) ∈ G.rules → DerivesSeq G rhs u → DerivesSeq G rest v →
      DerivesSeq G (.nonterm A :: rest) (u ++ v)

/-- `G.Derives A w` holds when nonterminal `A` derives terminal word `w`. -/
def G73CFG.Derives {N T : Type} (G : G73CFG N T) (A : N) (w : List T) : Prop :=
  DerivesSeq G [.nonterm A] w

/-- `G.accepts w` holds when the start nonterminal of `G` derives `w`. -/
def G73CFG.accepts {N T : Type} (G : G73CFG N T) (w : List T) : Prop :=
  G.Derives G.start w

/-- Characterization of single-nonterminal derivation via an immediate rule expansion. -/
theorem derives_iff {N T : Type} {G : G73CFG N T} {A : N} {w : List T} :
    G.Derives A w ↔ ∃ rhs, (A, rhs) ∈ G.rules ∧ DerivesSeq G rhs w := by
  constructor
  · intro h
    cases h with
    | cons_nonterm hr h1 h2 =>
      cases h2
      exact ⟨_, hr, by simpa using h1⟩
  · rintro ⟨rhs, hr, h⟩
    have := DerivesSeq.cons_nonterm hr h DerivesSeq.nil
    simpa [G73CFG.Derives] using this

/-- A pure terminal sentential form derives its underlying word. -/
theorem derivesSeq_map_term {N T : Type} (G : G73CFG N T) (w : List T) :
    DerivesSeq G (w.map G73Symb.term) w := by
  induction w with
  | nil => exact DerivesSeq.nil
  | cons a rest ih => exact DerivesSeq.cons_term ih

/-- Concatenation of sentential-form derivations. -/
theorem derivesSeq_append {N T : Type} {G : G73CFG N T}
    {α β : List (G73Symb N T)} {u v : List T}
    (h1 : DerivesSeq G α u) (h2 : DerivesSeq G β v) :
    DerivesSeq G (α ++ β) (u ++ v) := by
  induction h1 with
  | nil => simpa using h2
  | cons_term _ ih => exact DerivesSeq.cons_term ih
  | cons_nonterm hr h1a _ _ ih =>
    simpa [List.append_assoc] using DerivesSeq.cons_nonterm hr h1a ih

/-- Splitting a derivation of a concatenated sentential form `α ++ β`. -/
theorem derivesSeq_append_iff {N T : Type} {G : G73CFG N T}
    {α β : List (G73Symb N T)} {w : List T} :
    DerivesSeq G (α ++ β) w ↔
      ∃ u v, w = u ++ v ∧ DerivesSeq G α u ∧ DerivesSeq G β v := by
  constructor
  · intro h
    induction α generalizing w with
    | nil => exact ⟨[], w, rfl, DerivesSeq.nil, h⟩
    | cons s rest ih =>
      cases s with
      | term a =>
        cases h with
        | cons_term hrest =>
          obtain ⟨u, v, hw, hu, hv⟩ := ih hrest
          exact ⟨a :: u, v, by simp [hw], DerivesSeq.cons_term hu, hv⟩
      | nonterm A =>
        cases h with
        | cons_nonterm hr h1 h2 =>
          obtain ⟨u2, v, hw, hu2, hv⟩ := ih h2
          exact ⟨_ ++ u2, v, by simp [hw, List.append_assoc],
            DerivesSeq.cons_nonterm hr h1 hu2, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact derivesSeq_append hu hv

/-- One-step textbook sentential-form rewriting in `G`. -/
def SententialStep {N T : Type} (G : G73CFG N T)
    (u v : List (G73Symb N T)) : Prop :=
  ∃ pre post A rhs, (A, rhs) ∈ G.rules ∧
    u = pre ++ [.nonterm A] ++ post ∧ v = pre ++ rhs ++ post

/-- Multi-step textbook sentential-form derivation in `G`. -/
def SententialDerives {N T : Type} (G : G73CFG N T)
    (u v : List (G73Symb N T)) : Prop :=
  Relation.ReflTransGen (SententialStep G) u v

/-- Framing a sentential derivation with a left prefix and right suffix. -/
theorem sententialDerives_frame {N T : Type} {G : G73CFG N T}
    (pre post : List (G73Symb N T)) {u v : List (G73Symb N T)}
    (h : SententialDerives G u v) :
    SententialDerives G (pre ++ u ++ post) (pre ++ v ++ post) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨p, q, A, rhs, hr, rfl, rfl⟩
    refine Relation.ReflTransGen.tail ih ⟨pre ++ p, q ++ post, A, rhs, hr, ?_, ?_⟩ <;>
      simp [List.append_assoc]

/-- Concatenation of sentential derivations. -/
theorem sententialDerives_append {N T : Type} {G : G73CFG N T}
    {u1 v1 u2 v2 : List (G73Symb N T)}
    (h1 : SententialDerives G u1 v1) (h2 : SententialDerives G u2 v2) :
    SententialDerives G (u1 ++ u2) (v1 ++ v2) := by
  have ha := sententialDerives_frame [] u2 h1
  have hb := sententialDerives_frame v1 [] h2
  simp only [List.nil_append, List.append_nil] at ha hb
  exact ha.trans hb

/-- Parse-forest derivation `DerivesSeq` is equivalent to multi-step sentential rewriting. -/
theorem sententialDerives_iff_derivesSeq {N T : Type} {G : G73CFG N T}
    {α : List (G73Symb N T)} {w : List T} :
    SententialDerives G α (w.map G73Symb.term) ↔ DerivesSeq G α w := by
  constructor
  · intro h
    suffices ∀ β, SententialDerives G α β → DerivesSeq G β w → DerivesSeq G α w from
      this (w.map G73Symb.term) h (derivesSeq_map_term G w)
    intro β hab
    induction hab with
    | refl => exact id
    | tail _ hstep ih =>
      intro hbw
      apply ih
      rcases hstep with ⟨pre, post, A, rhs, hr, rfl, rfl⟩
      rw [List.append_assoc] at hbw
      obtain ⟨u, v, rfl, hpre, hv⟩ := derivesSeq_append_iff.mp hbw
      obtain ⟨u1, u2, rfl, hrhs, hpost⟩ := derivesSeq_append_iff.mp hv
      rw [List.append_assoc]
      exact derivesSeq_append hpre (DerivesSeq.cons_nonterm hr hrhs hpost)
  · intro h
    induction h with
    | nil => exact Relation.ReflTransGen.refl
    | @cons_term a _ _ _ ih =>
      have := sententialDerives_frame [.term a] [] ih
      simpa using this
    | @cons_nonterm A rhs _ u _ hr _ _ ih1 ih2 =>
      have hstep : SententialStep G [.nonterm A] rhs :=
        ⟨[], [], A, rhs, hr, rfl, by simp⟩
      have h1 : SententialDerives G [.nonterm A] (List.map G73Symb.term u) :=
        Relation.ReflTransGen.head hstep ih1
      have hboth := sententialDerives_append h1 ih2
      simpa [List.map_append] using hboth

/-- Single-nonterminal derivation agrees with sentential rewriting from `[.nonterm A]`. -/
theorem derives_iff_sentential {N T : Type} {G : G73CFG N T} {A : N} {w : List T} :
    G.Derives A w ↔ SententialDerives G [.nonterm A] (w.map G73Symb.term) :=
  sententialDerives_iff_derivesSeq.symm

/-- Reindex the nonterminal type of a CFG along an equivalence `e : N₁ ≃ N₂`. -/
def G73CFG.reindex {N₁ N₂ T : Type} (e : N₁ ≃ N₂) (G : G73CFG N₁ T) : G73CFG N₂ T where
  start := e G.start
  rules := G.rules.map fun (A, rhs) =>
    (e A, rhs.map fun s => match s with
      | .term a => .term a
      | .nonterm B => .nonterm (e B))

/-- Mapping a grammar symbol along `e : N₁ ≃ N₂`. -/
def G73Symb.mapNT {N₁ N₂ T : Type} (f : N₁ → N₂) : G73Symb N₁ T → G73Symb N₂ T
  | .term a => .term a
  | .nonterm A => .nonterm (f A)

/-- Reindexing preserves sentential derivations. -/
theorem derivesSeq_reindex {N₁ N₂ T : Type} (e : N₁ ≃ N₂) (G : G73CFG N₁ T)
    {α : List (G73Symb N₁ T)} {w : List T} :
    DerivesSeq (G.reindex e) (α.map (G73Symb.mapNT e)) w ↔ DerivesSeq G α w := by
  constructor
  · intro h
    have remember_eq :
      ∀ β w, DerivesSeq (G.reindex e) β w →
        ∀ α, β = α.map (G73Symb.mapNT e) → DerivesSeq G α w := by
      intro β w hb
      induction hb with
      | nil =>
        intro α hα
        cases α with
        | nil => exact DerivesSeq.nil
        | cons _ _ => simp at hα
      | cons_term _ ih =>
        intro α hα
        cases α with
        | nil => simp at hα
        | cons s rest =>
          cases s with
          | nonterm _ => simp [G73Symb.mapNT] at hα
          | term a =>
            simp only [List.map_cons, G73Symb.mapNT, List.cons.injEq, G73Symb.term.injEq] at hα
            rcases hα with ⟨rfl, rfl⟩
            exact DerivesSeq.cons_term (ih rest rfl)
      | @cons_nonterm _ rhs _ _ _ hr _ _ ih1 ih2 =>
        intro α hα
        cases α with
        | nil => simp at hα
        | cons s rest =>
          cases s with
          | term _ => simp [G73Symb.mapNT] at hα
          | nonterm A =>
            simp only [List.map_cons, G73Symb.mapNT, List.cons.injEq, G73Symb.nonterm.injEq] at hα
            rcases hα with ⟨hA, rfl⟩
            simp only [G73CFG.reindex, List.mem_map] at hr
            rcases hr with ⟨⟨A', rhs'⟩, hr', heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨hA', hrhs⟩
            have hAA' : A' = A := e.injective (hA'.trans hA)
            subst hAA'
            have hrhs' : rhs = rhs'.map (G73Symb.mapNT e) := by
              rw [← hrhs]
              apply List.map_congr_left
              intro s _; cases s <;> rfl
            exact DerivesSeq.cons_nonterm hr' (ih1 rhs' hrhs') (ih2 rest rfl)
    exact remember_eq _ _ h α rfl
  · intro h
    induction h with
    | nil => exact DerivesSeq.nil
    | cons_term _ ih => exact DerivesSeq.cons_term ih
    | @cons_nonterm A rhs _ _ _ hr _ _ ih1 ih2 =>
      have hr' : (e A, rhs.map (G73Symb.mapNT e)) ∈ (G.reindex e).rules := by
        simp only [G73CFG.reindex, List.mem_map]
        refine ⟨(A, rhs), hr, Prod.ext rfl ?_⟩
        apply List.map_congr_left
        intro s _; cases s <;> rfl
      exact DerivesSeq.cons_nonterm hr' ih1 ih2

/-- Reindexing a CFG preserves its accepted language. -/
theorem reindex_accepts {N₁ N₂ T : Type} (e : N₁ ≃ N₂) (G : G73CFG N₁ T) (w : List T) :
    (G.reindex e).accepts w ↔ G.accepts w := by
  have := derivesSeq_reindex e G (α := [.nonterm G.start]) (w := w)
  simpa [G73CFG.accepts, G73CFG.Derives, G73CFG.reindex, G73Symb.mapNT] using this

/-- A language `L : List T → Prop` is context-free (`IsCFL L`) if it is accepted by a concrete
    CFG over a finite nonterminal index set `Fin k`. -/
def IsCFL {T : Type} (L : List T → Prop) : Prop :=
  ∃ (k : Nat) (G : G73CFG (Fin k) T), ∀ w, G.accepts w ↔ L w

/-- Any CFG over a `Fintype` nonterminal type defines a context-free language. -/
theorem isCFL_of_fintype {N T : Type} [Fintype N] (G : G73CFG N T) :
    IsCFL G.accepts := by
  let e := Fintype.equivFin N
  exact ⟨Fintype.card N, G.reindex e, fun w => reindex_accepts e G w⟩

/-- Extensionality for `IsCFL`. -/
theorem isCFL_congr {T : Type} {L₁ L₂ : List T → Prop}
    (h : ∀ w, L₁ w ↔ L₂ w) (h1 : IsCFL L₁) : IsCFL L₂ := by
  rcases h1 with ⟨k, G, hG⟩
  exact ⟨k, G, fun w => (hG w).trans (h w)⟩

/-! ## Section 2: Strict Greibach Normal Form and Constructive Normalization -/

/-- A CFG rule `(A, rhs)` is in Greibach Normal Form if `rhs` begins with a terminal followed
    exclusively by nonterminals. -/
def RuleIsGNF {N T : Type} (r : N × List (G73Symb N T)) : Prop :=
  ∃ (a : T) (bs : List N), r.2 = .term a :: bs.map .nonterm

/-- A CFG is in strict Greibach Normal Form if every production satisfies `RuleIsGNF`. -/
def IsGNF {N T : Type} (G : G73CFG N T) : Prop :=
  ∀ r ∈ G.rules, RuleIsGNF r

/-- Reindexing preserves Greibach Normal Form. -/
theorem isGNF_reindex {N₁ N₂ T : Type} (e : N₁ ≃ N₂) {G : G73CFG N₁ T}
    (h : IsGNF G) : IsGNF (G.reindex e) := by
  intro r hr
  simp only [G73CFG.reindex, List.mem_map] at hr
  rcases hr with ⟨⟨A, rhs⟩, hr', rfl⟩
  obtain ⟨a, bs, hrhs⟩ := h (A, rhs) hr'
  dsimp only at hrhs
  refine ⟨a, bs.map e, ?_⟩
  simp [hrhs]

/-- Dedicated data structure for a grammar in strict Greibach Normal Form (`A → a B₁ ⋯ Bₜ`). -/
structure GNFGrammar (N T : Type) where
  -- Start nonterminal.
  start : N
  -- Finite list of GNF productions `(A, a, bs)` meaning `A → a bs`.
  rules : List (N × T × List N)

/-- Embed a `GNFGrammar` as a standard `G73CFG`. -/
def GNFGrammar.toCFG {N T : Type} (G : GNFGrammar N T) : G73CFG N T where
  start := G.start
  rules := G.rules.map fun (A, a, bs) => (A, .term a :: bs.map .nonterm)

/-- Every `GNFGrammar.toCFG` is in strict Greibach Normal Form. -/
theorem gnfGrammar_toCFG_isGNF {N T : Type} (G : GNFGrammar N T) :
    IsGNF G.toCFG := by
  intro r hr
  simp only [GNFGrammar.toCFG, List.mem_map] at hr
  rcases hr with ⟨⟨A, a, bs⟩, _, rfl⟩
  exact ⟨a, bs, rfl⟩

/-- Direct derivation relation for a `GNFGrammar`: `A` derives `w` iff some rule `(A, a, bs)`
    matches the head symbol `a` and `bs` derives the tail. -/
inductive GNFDerivesSeq {N T : Type} (G : GNFGrammar N T) : List N → List T → Prop where
  -- The empty stack of nonterminals derives the empty word.
  | nil : GNFDerivesSeq G [] []
  -- Leftmost expansion of `A` via a GNF rule `(A, a, bs)`.
  | cons {A : N} {a : T} {bs rest : List N} {u v : List T} :
      (A, a, bs) ∈ G.rules → GNFDerivesSeq G bs u → GNFDerivesSeq G rest v →
      GNFDerivesSeq G (A :: rest) (a :: (u ++ v))

/-- `G.Derives A w` for a `GNFGrammar`. -/
def GNFGrammar.Derives {N T : Type} (G : GNFGrammar N T) (A : N) (w : List T) : Prop :=
  GNFDerivesSeq G [A] w

/-- `G.accepts w` for a `GNFGrammar`. -/
def GNFGrammar.accepts {N T : Type} (G : GNFGrammar N T) (w : List T) : Prop :=
  G.Derives G.start w

/-- Concatenation of `GNFDerivesSeq` derivations. -/
theorem gnfDerivesSeq_append {N T : Type} {G : GNFGrammar N T}
    {α β : List N} {u v : List T}
    (h1 : GNFDerivesSeq G α u) (h2 : GNFDerivesSeq G β v) :
    GNFDerivesSeq G (α ++ β) (u ++ v) := by
  induction h1 with
  | nil => simpa using h2
  | cons hr h1a _ _ ih =>
    simpa [List.append_assoc] using GNFDerivesSeq.cons hr h1a ih

/-- `GNFDerivesSeq G α w` is equivalent to `DerivesSeq G.toCFG (α.map .nonterm) w`. -/
theorem gnfDerivesSeq_iff_toCFG {N T : Type} {G : GNFGrammar N T}
    {α : List N} {w : List T} :
    GNFDerivesSeq G α w ↔ DerivesSeq G.toCFG (α.map .nonterm) w := by
  constructor
  · intro h
    induction h with
    | nil => exact DerivesSeq.nil
    | @cons A a bs _ _ _ hr _ _ ih1 ih2 =>
      have hr' : (A, .term a :: bs.map .nonterm) ∈ G.toCFG.rules := by
        simp only [GNFGrammar.toCFG, List.mem_map]
        exact ⟨(A, a, bs), hr, rfl⟩
      exact DerivesSeq.cons_nonterm hr' (DerivesSeq.cons_term ih1) ih2
  · intro h
    suffices ∀ β w, DerivesSeq G.toCFG β w →
        (∀ α, β = α.map .nonterm → GNFDerivesSeq G α w) ∧
        (∀ a α, β = .term a :: α.map .nonterm → ∃ w', w = a :: w' ∧ GNFDerivesSeq G α w') from
      (this _ _ h).1 α rfl
    intro β w hb
    induction hb with
    | nil =>
      refine ⟨fun α hα => ?_, fun _ _ hα => by simp at hα⟩
      cases α with
      | nil => exact GNFDerivesSeq.nil
      | cons _ _ => simp at hα
    | @cons_term a0 rest w' hrest ih =>
      refine ⟨fun α hα => by cases α <;> simp at hα, fun a α hα => ?_⟩
      simp only [List.cons.injEq, G73Symb.term.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      exact ⟨w', rfl, ih.1 α rfl⟩
    | @cons_nonterm A0 rhs rest u v hr h1 _ ih1 ih2 =>
      refine ⟨fun α hα => ?_, fun _ _ hα => by simp at hα⟩
      cases α with
      | nil => simp at hα
      | cons A rest' =>
        simp only [List.map_cons, List.cons.injEq, G73Symb.nonterm.injEq] at hα
        rcases hα with ⟨rfl, rfl⟩
        simp only [GNFGrammar.toCFG, List.mem_map] at hr
        rcases hr with ⟨⟨A', a, bs⟩, hr', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨u', rfl, hbs⟩ := ih1.2 a bs rfl
        exact GNFDerivesSeq.cons hr' hbs (ih2.1 rest' rfl)

/-- `GNFGrammar.accepts` agrees with `G.toCFG.accepts`. -/
theorem gnfGrammar_accepts_iff_toCFG {N T : Type} (G : GNFGrammar N T) (w : List T) :
    G.accepts w ↔ G.toCFG.accepts w :=
  gnfDerivesSeq_iff_toCFG

/-- Every word derived by a `GNFGrammar` is nonempty. -/
theorem gnfGrammar_nonempty {N T : Type} {G : GNFGrammar N T} {A : N} {w : List T}
    (h : G.Derives A w) : w ≠ [] := by
  cases h with
  | cons _ _ _ => simp

/-- Step 2A: Intermediate binary grammar with separated ε, terminal, unit, and binary rules. -/
structure BinCFG (N T : Type) where
  -- Start nonterminal.
  start : N
  -- Nullable productions `A → ε`.
  eps : List N
  -- Single-terminal productions `A → a`.
  term : List (N × T)
  -- Unit nonterminal productions `A → B`.
  unit : List (N × N)
  -- Binary nonterminal productions `A → B C`.
  bin : List (N × N × N)

/-- Derivation relation for `BinCFG`. -/
inductive BinDerives {N T : Type} (G : BinCFG N T) : N → List T → Prop where
  -- `A → ε`.
  | eps {A : N} : A ∈ G.eps → BinDerives G A []
  -- `A → a`.
  | term {A : N} {a : T} : (A, a) ∈ G.term → BinDerives G A [a]
  -- `A → B`.
  | unit {A B : N} {w : List T} : (A, B) ∈ G.unit → BinDerives G B w → BinDerives G A w
  -- `A → B C`.
  | bin {A B C : N} {u v : List T} :
      (A, B, C) ∈ G.bin → BinDerives G B u → BinDerives G C v → BinDerives G A (u ++ v)

/-- Nonterminal type for binarizing an arbitrary `G73CFG`. -/
inductive BinNT (N : Type) {T : Type} (G : G73CFG N T) where
  -- An original nonterminal of `G`.
  | orig (A : N)
  -- Suffix `pos` of the right-hand side of rule `idx`.
  | suf (idx : Fin G.rules.length) (pos : Fin ((G.rules[idx]).2.length + 1))
  -- Dedicated preterminal for position `pos` of rule `idx`.
  | termNT (idx : Fin G.rules.length) (pos : Fin (G.rules[idx]).2.length)
  deriving DecidableEq

/-- Equivalence witnessing finiteness of `BinNT N G`. -/
def binNTEquiv {N T : Type} (G : G73CFG N T) :
    BinNT N G ≃
      N ⊕ (Σ i : Fin G.rules.length, Fin ((G.rules[i]).2.length + 1)) ⊕
        (Σ i : Fin G.rules.length, Fin (G.rules[i]).2.length) where
  toFun
    | .orig A => .inl A
    | .suf i j => .inr (.inl ⟨i, j⟩)
    | .termNT i j => .inr (.inr ⟨i, j⟩)
  invFun
    | .inl A => .orig A
    | .inr (.inl ⟨i, j⟩) => .suf i j
    | .inr (.inr ⟨i, j⟩) => .termNT i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨⟨_, _⟩⟩ | ⟨⟨_, _⟩⟩ <;> rfl

instance binNTFintype {N T : Type} [Fintype N] (G : G73CFG N T) : Fintype (BinNT N G) :=
  Fintype.ofEquiv _ (binNTEquiv G).symm

instance binNTDecidableEq {N T : Type} [DecidableEq N] (G : G73CFG N T) :
    DecidableEq (BinNT N G) :=
  Equiv.decidableEq (binNTEquiv G)

/-- Nonterminal representing the single symbol at position `j` of rule `i`. -/
def binSymNT {N T : Type} (G : G73CFG N T)
    (i : Fin G.rules.length) (j : Fin (G.rules[i]).2.length) : BinNT N G :=
  match (G.rules[i]).2[j] with
  | .term _ => .termNT i j
  | .nonterm B => .orig B

/-- Constructive binarization of an arbitrary `G73CFG` into a `BinCFG`. -/
def toBinCFG {N T : Type} (G : G73CFG N T) : BinCFG (BinNT N G) T where
  start := .orig G.start
  eps := (List.finRange G.rules.length).map fun i =>
    .suf i ⟨(G.rules[i]).2.length, Nat.lt_succ_self _⟩
  term := (List.finRange G.rules.length).flatMap fun i =>
    (List.finRange (G.rules[i]).2.length).filterMap fun j =>
      match (G.rules[i]).2[j] with
      | .term a => some (.termNT i j, a)
      | .nonterm _ => none
  unit := (List.finRange G.rules.length).map fun i =>
    (.orig (G.rules[i]).1, .suf i ⟨0, Nat.zero_lt_succ _⟩)
  bin := (List.finRange G.rules.length).flatMap fun i =>
    (List.finRange (G.rules[i]).2.length).map fun j =>
      (.suf i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
       binSymNT G i j,
       .suf i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Semantic invariant of `BinNT N G`: maps each binarized nonterminal back to a sentential
    form of `G`. -/
def binNTMeaning {N T : Type} (G : G73CFG N T) : BinNT N G → List (G73Symb N T)
  | .orig A => [.nonterm A]
  | .suf i j => (G.rules[i]).2.drop j.val
  | .termNT i j => [(G.rules[i]).2[j]]

/-- Soundness of binarization: every `BinDerives` corresponds to a `DerivesSeq` in `G`. -/
theorem toBinCFG_sound {N T : Type} (G : G73CFG N T) {X : BinNT N G} {w : List T}
    (h : BinDerives (toBinCFG G) X w) : DerivesSeq G (binNTMeaning G X) w := by
  induction h with
  | eps heps =>
    simp only [toBinCFG, List.mem_map, List.mem_finRange, true_and] at heps
    rcases heps with ⟨i, rfl⟩
    simp [binNTMeaning, DerivesSeq.nil]
  | term hterm =>
    simp only [toBinCFG, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hterm
    rcases hterm with ⟨i, j, hj⟩
    simp only [Fin.getElem_fin] at hj
    cases hs : (G.rules[i.val]).2[j.val] with
    | nonterm _ => simp [hs] at hj
    | term a =>
      rw [hs] at hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      rw [binNTMeaning]
      change DerivesSeq G [(G.rules[i.val]).2[j.val]] [a]
      rw [hs]
      exact DerivesSeq.cons_term DerivesSeq.nil
  | unit hunit _ ih =>
    simp only [toBinCFG, List.mem_map, List.mem_finRange, true_and] at hunit
    rcases hunit with ⟨i, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [binNTMeaning, List.drop_zero] at ih ⊢
    exact derives_iff.mpr ⟨(G.rules[i]).2, List.getElem_mem i.isLt, ih⟩
  | bin hbin _ _ ih1 ih2 =>
    simp only [toBinCFG, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hbin
    rcases hbin with ⟨i, j, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hdrop : (G.rules[i]).2.drop j.val = (G.rules[i.val]).2[j.val] :: (G.rules[i]).2.drop (j.val + 1) :=
      List.drop_eq_getElem_cons j.isLt
    simp only [binNTMeaning] at ih2 ⊢
    rw [hdrop]
    cases hs : (G.rules[i.val]).2[j.val] with
    | term a =>
      have hsym : binSymNT G i j = .termNT i j := by simp [binSymNT, Fin.getElem_fin, hs]
      rw [hsym] at ih1
      simp only [binNTMeaning, Fin.getElem_fin, hs] at ih1
      cases ih1 with
      | cons_term hnil =>
        cases hnil
        exact DerivesSeq.cons_term ih2
    | nonterm B =>
      have hsym : binSymNT G i j = .orig B := by simp [binSymNT, Fin.getElem_fin, hs]
      rw [hsym] at ih1
      simp only [binNTMeaning] at ih1
      obtain ⟨rhs, hr, hrhs⟩ := derives_iff.mp ih1
      exact DerivesSeq.cons_nonterm hr hrhs ih2

/-- Completeness of binarization: every `DerivesSeq G` lifts to `toBinCFG G`. -/
theorem toBinCFG_complete {N T : Type} (G : G73CFG N T) {A : N} {w : List T}
    (h : G.Derives A w) : BinDerives (toBinCFG G) (.orig A) w := by
  suffices ∀ α w, DerivesSeq G α w →
      ∀ (i : Fin G.rules.length) (j : Nat) (hj : j ≤ (G.rules[i]).2.length),
        α = (G.rules[i]).2.drop j →
        BinDerives (toBinCFG G) (.suf i ⟨j, Nat.lt_succ_of_le hj⟩) w by
    obtain ⟨rhs, hr, hrhs⟩ := derives_iff.mp h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hr
    let iFin : Fin G.rules.length := ⟨i, hi.1⟩
    have hrule : G.rules[iFin] = (A, rhs) := hi.2
    have hunit : (.orig A, .suf iFin ⟨0, Nat.zero_lt_succ _⟩) ∈ (toBinCFG G).unit := by
      simp only [toBinCFG, List.mem_map, List.mem_finRange, true_and]
      exact ⟨iFin, by simp [hrule]⟩
    have hsuf := this rhs w hrhs iFin 0 (Nat.zero_le _) (by simp [hrule])
    exact BinDerives.unit hunit hsuf
  intro α w hseq
  induction hseq with
  | nil =>
    intro i j hj hdrop
    have hjlen : j = (G.rules[i]).2.length := by
      have hlen := congrArg List.length hdrop
      simp only [List.length_nil, List.length_drop] at hlen
      omega
    have hfin : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin ((G.rules[i]).2.length + 1)) =
        ⟨(G.rules[i]).2.length, Nat.lt_succ_self _⟩ := Fin.ext hjlen
    rw [hfin]
    apply BinDerives.eps
    simp only [toBinCFG, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, rfl⟩
  | @cons_term a rest w' hrest ih =>
    intro i j hj hdrop
    have hjlt : j < (G.rules[i]).2.length := by
      by_contra hge
      have : (G.rules[i]).2.drop j = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hdrop
      cases hdrop
    let jFin : Fin (G.rules[i]).2.length := ⟨j, hjlt⟩
    have hcons : (G.rules[i]).2.drop j = (G.rules[i.val]).2[jFin.val] :: (G.rules[i]).2.drop (j + 1) :=
      List.drop_eq_getElem_cons hjlt
    rw [hcons] at hdrop
    simp only [List.cons.injEq] at hdrop
    rcases hdrop with ⟨hsym, hrest_eq⟩
    have hsym' : (G.rules[i.val]).2[jFin.val] = .term a := hsym.symm
    have hterm_rule : (.termNT i jFin, a) ∈ (toBinCFG G).term := by
      simp only [toBinCFG, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      exact ⟨i, jFin, by simp [hsym']⟩
    have hbin_rule :
        (.suf i ⟨j, Nat.lt_succ_of_lt hjlt⟩, .termNT i jFin,
          .suf i ⟨j + 1, Nat.succ_lt_succ hjlt⟩) ∈ (toBinCFG G).bin := by
      simp only [toBinCFG, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨i, jFin, by simp [binSymNT, Fin.getElem_fin, hsym', jFin]⟩
    have hsuf_next := ih i (j + 1) hjlt hrest_eq
    simpa using BinDerives.bin hbin_rule (BinDerives.term hterm_rule) hsuf_next
  | @cons_nonterm B rhs rest u v hr h1 h2 ih1 ih2 =>
    intro i j hj hdrop
    have hjlt : j < (G.rules[i]).2.length := by
      by_contra hge
      have : (G.rules[i]).2.drop j = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hdrop
      cases hdrop
    let jFin : Fin (G.rules[i]).2.length := ⟨j, hjlt⟩
    have hcons : (G.rules[i]).2.drop j = (G.rules[i.val]).2[jFin.val] :: (G.rules[i]).2.drop (j + 1) :=
      List.drop_eq_getElem_cons hjlt
    rw [hcons] at hdrop
    simp only [List.cons.injEq] at hdrop
    rcases hdrop with ⟨hsym, hrest_eq⟩
    have hsym' : (G.rules[i.val]).2[jFin.val] = .nonterm B := hsym.symm
    obtain ⟨rIdx, hrIdx⟩ := List.mem_iff_getElem.mp hr
    let rFin : Fin G.rules.length := ⟨rIdx, hrIdx.1⟩
    have hrule : G.rules[rFin] = (B, rhs) := hrIdx.2
    have hunit : (.orig B, .suf rFin ⟨0, Nat.zero_lt_succ _⟩) ∈ (toBinCFG G).unit := by
      simp only [toBinCFG, List.mem_map, List.mem_finRange, true_and]
      exact ⟨rFin, by simp [hrule]⟩
    have hB : BinDerives (toBinCFG G) (.orig B) u :=
      BinDerives.unit hunit (ih1 rFin 0 (Nat.zero_le _) (by simp [hrule]))
    have hbin_rule :
        (.suf i ⟨j, Nat.lt_succ_of_lt hjlt⟩, .orig B,
          .suf i ⟨j + 1, Nat.succ_lt_succ hjlt⟩) ∈ (toBinCFG G).bin := by
      simp only [toBinCFG, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨i, jFin, by simp [binSymNT, Fin.getElem_fin, hsym', jFin]⟩
    exact BinDerives.bin hbin_rule hB (ih2 i (j + 1) hjlt hrest_eq)

/-- Binarization preserves the accepted language exactly. -/
theorem toBinCFG_iff {N T : Type} (G : G73CFG N T) (A : N) (w : List T) :
    BinDerives (toBinCFG G) (.orig A) w ↔ G.Derives A w :=
  ⟨fun h => toBinCFG_sound G h, toBinCFG_complete G⟩

/-- Step 2B: Pure Chomsky Normal Form grammar (`A → a` or `A → B C`). -/
structure CNFGrammar (N T : Type) where
  -- Start nonterminal.
  start : N
  -- Terminal productions `A → a`.
  term : List (N × T)
  -- Binary nonterminal productions `A → B C`.
  bin : List (N × N × N)

/-- Derivation relation for a pure `CNFGrammar`. -/
inductive CNFDerives {N T : Type} (G : CNFGrammar N T) : N → List T → Prop where
  -- `A → a`.
  | term {A : N} {a : T} : (A, a) ∈ G.term → CNFDerives G A [a]
  -- `A → B C`.
  | bin {A B C : N} {u v : List T} :
      (A, B, C) ∈ G.bin → CNFDerives G B u → CNFDerives G C v → CNFDerives G A (u ++ v)

/-- Single effective unit step in a `BinCFG`, folding nullable siblings from binary rules. -/
def BinUnitStep {N T : Type} (G : BinCFG N T) (X Y : N) : Prop :=
  (X, Y) ∈ G.unit ∨
    (∃ Z, (X, Y, Z) ∈ G.bin ∧ BinDerives G Z []) ∨
    (∃ Z, (X, Z, Y) ∈ G.bin ∧ BinDerives G Z [])

/-- Reflexive-transitive closure of effective unit steps in a `BinCFG`. -/
def BinUnitReach {N T : Type} (G : BinCFG N T) (X Y : N) : Prop :=
  Relation.ReflTransGen (BinUnitStep G) X Y

/-- Effective unit reachability preserves derivations in `BinCFG`. -/
theorem binUnitReach_derives {N T : Type} {G : BinCFG N T} {X Y : N} {w : List T}
    (hxy : BinUnitReach G X Y) (hy : BinDerives G Y w) : BinDerives G X w := by
  induction hxy with
  | refl => exact hy
  | tail _ hstep ih =>
    apply ih
    rcases hstep with hu | ⟨Z, hb, hz⟩ | ⟨Z, hb, hz⟩
    · exact BinDerives.unit hu hy
    · simpa using BinDerives.bin hb hy hz
    · simpa using BinDerives.bin hb hz hy

/-- Convert a `BinCFG` over a finite nonterminal type to pure `CNFGrammar` recognizing
    `L(G) \ {[]}`. -/
noncomputable def binToCNF {N T : Type} [Fintype N] (G : BinCFG N T) : CNFGrammar N T :=
  open Classical in
  let allN : List N := (Finset.univ : Finset N).toList
  { start := G.start
    term := allN.flatMap fun A =>
      (G.term.filter fun p => decide (BinUnitReach G A p.1)).map fun p => (A, p.2)
    bin := allN.flatMap fun A =>
      (G.bin.filter fun p => decide (BinUnitReach G A p.1)).map fun p => (A, p.2.1, p.2.2) }

/-- Characterization of terminal rules in `binToCNF G`. -/
theorem mem_binToCNF_term {N T : Type} [Fintype N] (G : BinCFG N T) (A : N) (a : T) :
    (A, a) ∈ (binToCNF G).term ↔ ∃ B, BinUnitReach G A B ∧ (B, a) ∈ G.term := by
  classical
  simp only [binToCNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨A', ⟨B, a'⟩, ⟨hr, hab⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨B, hab, hr⟩
  · rintro ⟨B, hab, hr⟩
    exact ⟨A, (B, a), ⟨hr, hab⟩, rfl⟩

/-- Characterization of binary rules in `binToCNF G`. -/
theorem mem_binToCNF_bin {N T : Type} [Fintype N] (G : BinCFG N T) (A B C : N) :
    (A, B, C) ∈ (binToCNF G).bin ↔ ∃ D, BinUnitReach G A D ∧ (D, B, C) ∈ G.bin := by
  classical
  simp only [binToCNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨A', ⟨D, B', C'⟩, ⟨hr, had⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨D, had, hr⟩
  · rintro ⟨D, had, hr⟩
    exact ⟨A, (D, B, C), ⟨hr, had⟩, rfl⟩

/-- Left closure of `binToCNF G` under `BinUnitReach`. -/
theorem cnfDerives_of_unitReach {N T : Type} [Fintype N] {G : BinCFG N T}
    {A B : N} {w : List T} (hab : BinUnitReach G A B) (h : CNFDerives (binToCNF G) B w) :
    CNFDerives (binToCNF G) A w := by
  cases h with
  | term ht =>
    obtain ⟨B', hbb', hr⟩ := (mem_binToCNF_term G B _).mp ht
    exact CNFDerives.term ((mem_binToCNF_term G A _).mpr ⟨B', hab.trans hbb', hr⟩)
  | bin hb h1 h2 =>
    obtain ⟨D, hbd, hr⟩ := (mem_binToCNF_bin G B _ _).mp hb
    exact CNFDerives.bin ((mem_binToCNF_bin G A _ _).mpr ⟨D, hab.trans hbd, hr⟩) h1 h2

/-- `binToCNF G` derives exactly the nonempty words derived by `G`. -/
theorem binToCNF_iff {N T : Type} [Fintype N] (G : BinCFG N T) (A : N) (w : List T) :
    CNFDerives (binToCNF G) A w ↔ BinDerives G A w ∧ w ≠ [] := by
  constructor
  · intro h
    induction h with
    | term ht =>
      obtain ⟨B, hab, hr⟩ := (mem_binToCNF_term G _ _).mp ht
      exact ⟨binUnitReach_derives hab (BinDerives.term hr), List.cons_ne_nil _ _⟩
    | bin hb _ _ ih1 ih2 =>
      obtain ⟨D, had, hr⟩ := (mem_binToCNF_bin G _ _ _).mp hb
      refine ⟨binUnitReach_derives had (BinDerives.bin hr ih1.1 ih2.1), ?_⟩
      intro hemp
      exact ih1.2 (List.append_eq_nil_iff.mp hemp).1
  · rintro ⟨h, hw⟩
    induction h with
    | eps _ => exact (hw rfl).elim
    | term hr =>
      exact CNFDerives.term ((mem_binToCNF_term G _ _).mpr ⟨_, Relation.ReflTransGen.refl, hr⟩)
    | unit hu _ ih =>
      exact cnfDerives_of_unitReach (Relation.ReflTransGen.single (Or.inl hu)) (ih hw)
    | @bin X B C u v hb hB hC ihB ihC =>
      by_cases hu : u = []
      · subst hu
        have hv : v ≠ [] := by simpa using hw
        have hstep : BinUnitStep G X C := Or.inr (Or.inr ⟨B, hb, hB⟩)
        simpa using cnfDerives_of_unitReach (Relation.ReflTransGen.single hstep) (ihC hv)
      · by_cases hv : v = []
        · subst hv
          have hstep : BinUnitStep G X B := Or.inr (Or.inl ⟨C, hb, hC⟩)
          simpa using cnfDerives_of_unitReach (Relation.ReflTransGen.single hstep) (ihB hu)
        · exact CNFDerives.bin
            ((mem_binToCNF_bin G X B C).mpr ⟨X, Relation.ReflTransGen.refl, hb⟩)
            (ihB hu) (ihC hv)

/-- Step 2C: Left-corner nonterminals for the 6-rule CNF-to-2-GNF transform. -/
inductive LeftCornerNT (N : Type) where
  -- Original CNF nonterminal `A`.
  | orig (A : N)
  -- Left-corner completion nonterminal `LC(A, B)` climbing from left-corner `B` up to `A`.
  | lc (A B : N)
  deriving DecidableEq

/-- Equivalence witnessing finiteness of `LeftCornerNT N`. -/
def leftCornerNTEquiv (N : Type) : LeftCornerNT N ≃ N ⊕ (N × N) where
  toFun
    | .orig A => .inl A
    | .lc A B => .inr (A, B)
  invFun
    | .inl A => .orig A
    | .inr (A, B) => .lc A B
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

instance leftCornerNTFintype {N : Type} [Fintype N] : Fintype (LeftCornerNT N) :=
  Fintype.ofEquiv _ (leftCornerNTEquiv N).symm

/-- Constructive Blum–Koch left-corner transform converting any pure `CNFGrammar` into a
    strict 2-Greibach Normal Form `GNFGrammar`. -/
noncomputable def cnfToGNF {N T : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar N T) : GNFGrammar (LeftCornerNT N) T :=
  let allN : List N := (Finset.univ : Finset N).toList
  let r1 : List (LeftCornerNT N × T × List (LeftCornerNT N)) :=
    G.term.map fun (A, a) => (.orig A, a, [])
  let r2 : List (LeftCornerNT N × T × List (LeftCornerNT N)) :=
    allN.flatMap fun A => G.term.map fun (B, a) => (.orig A, a, [.lc A B])
  let r3 : List (LeftCornerNT N × T × List (LeftCornerNT N)) :=
    G.bin.flatMap fun (A, B, C) =>
      (G.term.filter fun p => decide (p.1 = C)).map fun (_, a) => (.lc A B, a, [])
  let r4 : List (LeftCornerNT N × T × List (LeftCornerNT N)) :=
    G.bin.flatMap fun (A, B, C) =>
      G.term.map fun (E, a) => (.lc A B, a, [.lc C E])
  let r5 : List (LeftCornerNT N × T × List (LeftCornerNT N)) :=
    allN.flatMap fun A =>
      G.bin.flatMap fun (D, B, C) =>
        (G.term.filter fun p => decide (p.1 = C)).map fun (_, a) => (.lc A B, a, [.lc A D])
  let r6 : List (LeftCornerNT N × T × List (LeftCornerNT N)) :=
    allN.flatMap fun A =>
      G.bin.flatMap fun (D, B, C) =>
        G.term.map fun (E, a) => (.lc A B, a, [.lc C E, .lc A D])
  { start := .orig G.start
    rules := r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 }

/-- Helper membership lemmas for the 6 rule families of `cnfToGNF`. -/
private theorem cnfToGNF_rule1 {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    {A : N} {a : T} (h : (A, a) ∈ G.term) :
    (.orig A, a, []) ∈ (cnfToGNF G).rules := by
  simp only [cnfToGNF, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(A, a), h, rfl⟩))))

private theorem cnfToGNF_rule2 {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    (A : N) {B : N} {a : T} (h : (B, a) ∈ G.term) :
    (.orig A, a, [.lc A B]) ∈ (cnfToGNF G).rules := by
  simp only [cnfToGNF, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨A, (B, a), h, rfl⟩))))

private theorem cnfToGNF_rule3 {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    {A B C : N} {a : T} (hb : (A, B, C) ∈ G.bin) (ht : (C, a) ∈ G.term) :
    (.lc A B, a, []) ∈ (cnfToGNF G).rules := by
  simp only [cnfToGNF, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(A, B, C), hb, (C, a), ⟨ht, rfl⟩, rfl⟩)))

private theorem cnfToGNF_rule4 {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    {A B C E : N} {a : T} (hb : (A, B, C) ∈ G.bin) (ht : (E, a) ∈ G.term) :
    (.lc A B, a, [.lc C E]) ∈ (cnfToGNF G).rules := by
  simp only [cnfToGNF, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨(A, B, C), hb, (E, a), ht, rfl⟩))

private theorem cnfToGNF_rule5 {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    (A : N) {D B C : N} {a : T} (hb : (D, B, C) ∈ G.bin) (ht : (C, a) ∈ G.term) :
    (.lc A B, a, [.lc A D]) ∈ (cnfToGNF G).rules := by
  simp only [cnfToGNF, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨A, (D, B, C), hb, (C, a), ⟨ht, rfl⟩, rfl⟩)

private theorem cnfToGNF_rule6 {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    (A : N) {D B C E : N} {a : T} (hb : (D, B, C) ∈ G.bin) (ht : (E, a) ∈ G.term) :
    (.lc A B, a, [.lc C E, .lc A D]) ∈ (cnfToGNF G).rules := by
  simp only [cnfToGNF, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_map]
  exact Or.inr ⟨A, (D, B, C), hb, (E, a), ht, rfl⟩

/-- Semantic invariant for `LeftCornerNT N`: `orig A` derives `w` in `G`, while `lc A B`
    extends any `B`-derivation `u` to an `A`-derivation `u ++ w`. -/
def lcInvariant {N T : Type} (G : CNFGrammar N T) : LeftCornerNT N → List T → Prop
  | .orig A, w => CNFDerives G A w
  | .lc A B, w => ∀ u, CNFDerives G B u → CNFDerives G A (u ++ w)

/-- Soundness of the left-corner transform `cnfToGNF`. -/
theorem cnfToGNF_sound {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    {X : LeftCornerNT N} {w : List T} (h : (cnfToGNF G).Derives X w) :
    lcInvariant G X w := by
  suffices ∀ α w, GNFDerivesSeq (cnfToGNF G) α w →
      match α with
      | [] => w = []
      | [X] => lcInvariant G X w
      | [X, Y] => ∃ u v, w = u ++ v ∧ lcInvariant G X u ∧ lcInvariant G Y v
      | _ => True by
    exact this [X] w h
  intro α w hseq
  induction hseq with
  | nil => rfl
  | @cons X a bs rest u v hr h1 h2 ih1 ih2 =>
    have hX : lcInvariant G X (a :: u) := by
      simp only [cnfToGNF, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_filter, decide_eq_true_eq] at hr
      rcases hr with (((((⟨⟨A, a'⟩, ht, heq⟩ | ⟨A, ⟨B, a'⟩, ht, heq⟩)
          | ⟨⟨A, B, C⟩, hb, ⟨C', a'⟩, ⟨ht, hcc'⟩, heq⟩)
          | ⟨⟨A, B, C⟩, hb, ⟨E, a'⟩, ht, heq⟩)
          | ⟨A, ⟨D, B, C⟩, hb, ⟨C', a'⟩, ⟨ht, hcc'⟩, heq⟩)
          | ⟨A, ⟨D, B, C⟩, hb, ⟨E, a'⟩, ht, heq⟩)
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rw [ih1]; exact CNFDerives.term ht
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ih1 [a'] (CNFDerives.term ht)
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        subst hcc'
        rw [ih1]
        intro w0 hw0
        exact CNFDerives.bin hb hw0 (CNFDerives.term ht)
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        intro w0 hw0
        exact CNFDerives.bin hb hw0 (ih1 [a'] (CNFDerives.term ht))
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        subst hcc'
        intro w0 hw0
        have hD : CNFDerives G D (w0 ++ [a']) := CNFDerives.bin hb hw0 (CNFDerives.term ht)
        simpa [List.append_assoc] using ih1 (w0 ++ [a']) hD
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rcases ih1 with ⟨u1, u2, rfl, hCE, hAD⟩
        intro w0 hw0
        have hC : CNFDerives G C (a' :: u1) := hCE [a'] (CNFDerives.term ht)
        have hD : CNFDerives G D (w0 ++ (a' :: u1)) := CNFDerives.bin hb hw0 hC
        simpa [List.append_assoc] using hAD (w0 ++ (a' :: u1)) hD
    cases rest with
    | nil =>
      rw [ih2, List.append_nil]
      exact hX
    | cons Y rest2 =>
      cases rest2 with
      | nil => exact ⟨a :: u, v, rfl, hX, ih2⟩
      | cons _ _ => trivial

/-- Transitivity of left-corner derivations: climbing `B → L` then `L → A` climbs `B → A`. -/
theorem lc_trans {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    {A L B : N} {u v : List T}
    (h1 : (cnfToGNF G).Derives (.lc L B) u)
    (h2 : (cnfToGNF G).Derives (.lc A L) v) :
    (cnfToGNF G).Derives (.lc A B) (u ++ v) := by
  suffices ∀ α u, GNFDerivesSeq (cnfToGNF G) α u →
      (∀ L B, α = [.lc L B] →
        (cnfToGNF G).Derives (.lc A L) v →
        (cnfToGNF G).Derives (.lc A B) (u ++ v)) ∧
      (∀ X L D, α = [X, .lc L D] →
        (cnfToGNF G).Derives (.lc A L) v →
        GNFDerivesSeq (cnfToGNF G) [X, .lc A D] (u ++ v)) from
    (this [.lc L B] u h1).1 L B rfl h2
  intro α u hseq
  induction hseq with
  | nil =>
    exact ⟨fun _ _ hα => by simp at hα, fun _ _ _ hα => by simp at hα⟩
  | @cons X a bs rest u1 u2 hr h1' h2' ih1 ih2 =>
    constructor
    · intro L B hα hAL
      simp only [List.cons.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      cases h2'
      rw [List.append_nil]
      simp only [cnfToGNF, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_filter, decide_eq_true_eq] at hr
      rcases hr with (((((⟨⟨_, _⟩, _, heq⟩ | ⟨_, ⟨_, _⟩, _, heq⟩)
          | ⟨⟨L', B', C⟩, hb, ⟨C', a'⟩, ⟨ht, hcc'⟩, heq⟩)
          | ⟨⟨L', B', C⟩, hb, ⟨E, a'⟩, ht, heq⟩)
          | ⟨L', ⟨D, B', C⟩, hb, ⟨C', a'⟩, ⟨ht, hcc'⟩, heq⟩)
          | ⟨L', ⟨D, B', C⟩, hb, ⟨E, a'⟩, ht, heq⟩)
      · simp at heq
      · simp at heq
      · simp only [Prod.mk.injEq, LeftCornerNT.lc.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        subst hcc'
        cases h1'
        have h5 := cnfToGNF_rule5 A hb ht
        simpa [GNFGrammar.Derives] using GNFDerivesSeq.cons h5 hAL GNFDerivesSeq.nil
      · simp only [Prod.mk.injEq, LeftCornerNT.lc.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        have h6 := cnfToGNF_rule6 A hb ht
        have hpair := gnfDerivesSeq_append h1' hAL
        simpa [GNFGrammar.Derives, List.append_assoc] using
          GNFDerivesSeq.cons h6 hpair GNFDerivesSeq.nil
      · simp only [Prod.mk.injEq, LeftCornerNT.lc.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        subst hcc'
        have hAD := ih1.1 L' D rfl hAL
        have h5 := cnfToGNF_rule5 A hb ht
        simpa [GNFGrammar.Derives, List.append_assoc] using
          GNFDerivesSeq.cons h5 hAD GNFDerivesSeq.nil
      · simp only [Prod.mk.injEq, LeftCornerNT.lc.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        have hpair := ih1.2 (.lc C E) L' D rfl hAL
        have h6 := cnfToGNF_rule6 A hb ht
        simpa [GNFGrammar.Derives, List.append_assoc] using
          GNFDerivesSeq.cons h6 hpair GNFDerivesSeq.nil
    · intro X' L D hα hAL
      simp only [List.cons.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      have hAD := ih2.1 L D rfl hAL
      simpa [List.append_assoc] using GNFDerivesSeq.cons hr h1' hAD

/-- Spine decomposition lemma for completeness of `cnfToGNF`. -/
theorem cnfToGNF_spine {N T : Type} [Fintype N] [DecidableEq N] {G : CNFGrammar N T}
    {A : N} {w : List T} (h : CNFDerives G A w) :
    ∃ (B : N) (a : T) (w' : List T),
      w = a :: w' ∧ (B, a) ∈ G.term ∧
        ((A = B ∧ w' = []) ∨ (cnfToGNF G).Derives (.lc A B) w') := by
  induction h with
  | @term A a ht =>
    exact ⟨A, a, [], rfl, ht, Or.inl ⟨rfl, rfl⟩⟩
  | @bin A L R u v hb _ _ ihL ihR =>
    rcases ihL with ⟨B, a, u', rfl, htB, hL⟩
    rcases ihR with ⟨E, b, v', rfl, htE, hR⟩
    have hAL : (cnfToGNF G).Derives (.lc A L) (b :: v') := by
      rcases hR with ⟨rfl, rfl⟩ | hRE
      · exact GNFDerivesSeq.cons (cnfToGNF_rule3 hb htE) GNFDerivesSeq.nil GNFDerivesSeq.nil
      · simpa [GNFGrammar.Derives] using
          GNFDerivesSeq.cons (cnfToGNF_rule4 hb htE) hRE GNFDerivesSeq.nil
    refine ⟨B, a, u' ++ (b :: v'), rfl, htB, Or.inr ?_⟩
    rcases hL with ⟨rfl, rfl⟩ | hLB
    · simpa using hAL
    · exact lc_trans hLB hAL

/-- Exact equivalence between `CNFGrammar` and its 2-GNF left-corner transform `cnfToGNF`. -/
theorem cnfToGNF_iff {N T : Type} [Fintype N] [DecidableEq N] (G : CNFGrammar N T)
    (A : N) (w : List T) :
    (cnfToGNF G).Derives (.orig A) w ↔ CNFDerives G A w := by
  constructor
  · exact fun h => cnfToGNF_sound h
  · intro h
    obtain ⟨B, a, w', rfl, htB, hrest⟩ := cnfToGNF_spine h
    rcases hrest with ⟨rfl, rfl⟩ | hAB
    · exact GNFDerivesSeq.cons (cnfToGNF_rule1 htB) GNFDerivesSeq.nil GNFDerivesSeq.nil
    · simpa [GNFGrammar.Derives] using
        GNFDerivesSeq.cons (cnfToGNF_rule2 A htB) hAB GNFDerivesSeq.nil

/-- Constructive Greibach Normal Form conversion: every CFG `G` over a finite nonterminal type
    admits an explicit strict `GNFGrammar` generating `L(G) \ {[]}`. -/
noncomputable def toGNFGrammar {N T : Type} [Fintype N] [DecidableEq N]
    (G : G73CFG N T) : GNFGrammar (LeftCornerNT (BinNT N G)) T :=
  cnfToGNF (binToCNF (toBinCFG G))

/-- `toGNFGrammar G` recognizes exactly the nonempty words of `G`. -/
theorem toGNFGrammar_accepts_iff {N T : Type} [Fintype N] [DecidableEq N]
    (G : G73CFG N T) (w : List T) :
    (toGNFGrammar G).accepts w ↔ G.accepts w ∧ w ≠ [] := by
  change (cnfToGNF (binToCNF (toBinCFG G))).Derives (.orig (.orig G.start)) w ↔ _
  rw [cnfToGNF_iff, binToCNF_iff, toBinCFG_iff]
  rfl

/-- Every context-free language's nonempty part `L \ {[]}` is accepted by a strict GNF grammar
    over a finite index set `Fin k`. -/
theorem toGNF_nonempty {T : Type} {L : List T → Prop} (hL : IsCFL L) :
    ∃ (k : Nat) (G : GNFGrammar (Fin k) T),
      IsGNF G.toCFG ∧ ∀ w, G.accepts w ↔ L w ∧ w ≠ [] := by
  rcases hL with ⟨m, G0, hG0⟩
  let G1 := toGNFGrammar G0
  let N1 := LeftCornerNT (BinNT (Fin m) G0)
  let e := Fintype.equivFin N1
  let G2 : GNFGrammar (Fin (Fintype.card N1)) T :=
    { start := e G1.start
      rules := G1.rules.map fun (A, a, bs) => (e A, a, bs.map e) }
  refine ⟨Fintype.card N1, G2, gnfGrammar_toCFG_isGNF G2, fun w => ?_⟩
  have hcfg : G2.toCFG = G1.toCFG.reindex e := by
    simp only [G2, GNFGrammar.toCFG, G73CFG.reindex, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨A, a, bs⟩ _
    simp
  rw [gnfGrammar_accepts_iff_toCFG, hcfg, reindex_accepts, ← gnfGrammar_accepts_iff_toCFG,
    toGNFGrammar_accepts_iff]
  exact and_congr_left' (hG0 w)

/-! ## Section 3: 2-Pair Dyck Language (`Dyck2`), 6-Symbol Alphabet (`G73Sym`), Binary Code -/

/-- The two bracket kinds in `Dyck₂`: parentheses `( )` and square brackets `[ ]`. -/
inductive BracketKind where
  -- Round parentheses `( )`.
  | paren
  -- Square brackets `[ ]`.
  | brack
  deriving DecidableEq, Repr

instance : Fintype BracketKind where
  elems := {.paren, .brack}
  complete x := by cases x <;> simp

/-- Symbols of the 2-pair Dyck alphabet `{ (, ), [, ] }`. -/
inductive Dyck2Sym where
  -- Opening bracket of kind `k`.
  | openB (k : BracketKind)
  -- Closing bracket of kind `k`.
  | closeB (k : BracketKind)
  deriving DecidableEq, Repr

/-- Shorthand for `(`. -/
abbrev dLParen : Dyck2Sym := .openB .paren
/-- Shorthand for `)`. -/
abbrev dRParen : Dyck2Sym := .closeB .paren
/-- Shorthand for `[`. -/
abbrev dLBrack : Dyck2Sym := .openB .brack
/-- Shorthand for `]`. -/
abbrev dRBrack : Dyck2Sym := .closeB .brack

/-- Inductive grammar definition of the 2-pair Dyck language `Dyck₂`. -/
inductive Dyck2 : List Dyck2Sym → Prop where
  -- The empty word is balanced.
  | nil : Dyck2 []
  -- Wrapping a balanced word in matching brackets of kind `k` stays balanced.
  | wrap (k : BracketKind) {w : List Dyck2Sym} :
      Dyck2 w → Dyck2 (.openB k :: w ++ [.closeB k])
  -- Concatenation of two balanced words is balanced.
  | append {u v : List Dyck2Sym} : Dyck2 u → Dyck2 v → Dyck2 (u ++ v)

/-- Single step of the deterministic stack recognizer for `Dyck₂`. -/
def dyck2Step (stk : List BracketKind) : Dyck2Sym → Option (List BracketKind)
  | .openB k => some (k :: stk)
  | .closeB k =>
    match stk with
    | k' :: rest => if k = k' then some rest else none
    | [] => none

/-- Deterministic stack recognizer for `Dyck₂`, returning `some stk'` on valid execution. -/
def dyck2Run : List BracketKind → List Dyck2Sym → Option (List BracketKind)
  | stk, [] => some stk
  | stk, s :: rest =>
    match dyck2Step stk s with
    | some stk' => dyck2Run stk' rest
    | none => none

/-- Executable Boolean predicate testing whether `w ∈ Dyck₂`. -/
def dyck2Balanced (w : List Dyck2Sym) : Bool :=
  dyck2Run [] w == some []

/-- Sequential composition of `dyck2Run` over appended words. -/
theorem dyck2Run_append (stk : List BracketKind) (u v : List Dyck2Sym) :
    dyck2Run stk (u ++ v) = (dyck2Run stk u).bind (fun stk' => dyck2Run stk' v) := by
  induction u generalizing stk with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, dyck2Run]
    cases dyck2Step stk s with
    | none => rfl
    | some stk' => exact ih stk'

/-- A `Dyck₂` word acts as the identity on any stack state. -/
theorem dyck2Run_of_dyck2 {w : List Dyck2Sym} (h : Dyck2 w) (stk : List BracketKind) :
    dyck2Run stk w = some stk := by
  induction h generalizing stk with
  | nil => rfl
  | wrap k _ ih =>
    simp only [dyck2Run, dyck2Step, dyck2Run_append, ih, Option.bind_some, ite_true]
  | append _ _ ih1 ih2 =>
    rw [dyck2Run_append, ih1, Option.bind_some, ih2]

/-- Inserting any `Dyck₂` word anywhere inside a `Dyck₂` word preserves `Dyck₂`. -/
theorem dyck2_insert {u v x : List Dyck2Sym} (huv : Dyck2 (u ++ v)) (hx : Dyck2 x) :
    Dyck2 (u ++ x ++ v) := by
  suffices ∀ s, Dyck2 s → ∀ u v, s = u ++ v → Dyck2 (u ++ x ++ v) from
    this (u ++ v) huv u v rfl
  intro s hs
  induction hs with
  | nil =>
    intro u v heq
    rcases List.append_eq_nil_iff.mp heq.symm with ⟨rfl, rfl⟩
    simpa using hx
  | @wrap k w hw ih =>
    intro u v heq
    cases u with
    | nil =>
      simp only [List.nil_append] at heq ⊢
      rw [← heq]
      exact Dyck2.append hx (Dyck2.wrap k hw)
    | cons a u' =>
      cases v with
      | nil =>
        simp only [List.append_nil] at heq ⊢
        rw [← heq]
        exact Dyck2.append (Dyck2.wrap k hw) hx
      | cons b v' =>
        have hhead : a = .openB k := by
          have := congrArg List.head? heq
          simpa using this.symm
        subst hhead
        simp only [List.cons_append, List.cons.injEq, true_and] at heq
        have hv_ne : b :: v' ≠ [] := List.cons_ne_nil _ _
        let vInit := (b :: v').dropLast
        let vLast := (b :: v').getLast hv_ne
        have hvEq : b :: v' = vInit ++ [vLast] := (List.dropLast_concat_getLast hv_ne).symm
        rw [hvEq, ← List.append_assoc] at heq
        have hlast := List.append_inj_right' heq rfl
        have hinit := List.append_inj_left' heq rfl
        simp only [List.cons.injEq, and_true] at hlast
        have hmid := ih u' vInit hinit
        have hwrap := Dyck2.wrap k hmid
        rw [hvEq, ← hlast]
        simpa [List.append_assoc] using hwrap
  | @append s1 s2 h1 h2 ih1 ih2 =>
    intro u v heq
    rcases List.append_eq_append_iff.mp heq with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · have := ih2 t v rfl
      simpa [List.append_assoc] using Dyck2.append h1 this
    · have := ih1 u t rfl
      simpa [List.append_assoc] using Dyck2.append this h2

/-- Open brackets corresponding to a pending stack (bottom-to-top). -/
def openStack (stk : List BracketKind) : List Dyck2Sym :=
  stk.reverse.map Dyck2Sym.openB

/-- Generalized stack soundness: reaching empty stack from `stk` implies `openStack stk ++ w ∈ Dyck₂`. -/
theorem dyck2_of_dyck2Run {stk : List BracketKind} {w : List Dyck2Sym}
    (h : dyck2Run stk w = some []) : Dyck2 (openStack stk ++ w) := by
  induction w generalizing stk with
  | nil =>
    simp only [dyck2Run, Option.some.injEq] at h
    subst h
    exact Dyck2.nil
  | cons s rest ih =>
    cases s with
    | openB k =>
      simp only [dyck2Run, dyck2Step] at h
      have h' := ih h
      simpa [openStack, List.append_assoc] using h'
    | closeB k =>
      cases stk with
      | nil => simp [dyck2Run, dyck2Step] at h
      | cons k' stk' =>
        simp only [dyck2Run, dyck2Step] at h
        by_cases hk : k = k'
        · subst hk
          simp only [ite_true] at h
          have h' := ih h
          have hpair : Dyck2 [.openB k, .closeB k] := by
            simpa using Dyck2.wrap k Dyck2.nil
          have hins := dyck2_insert h' hpair
          simpa [openStack, List.append_assoc] using hins
        · simp [hk] at h

/-- Exact equivalence between inductive `Dyck2` and deterministic stack balance. -/
theorem dyck2_iff_stack_balanced (w : List Dyck2Sym) :
    Dyck2 w ↔ dyck2Run [] w = some [] :=
  ⟨fun h => dyck2Run_of_dyck2 h [], fun h => by simpa [openStack] using dyck2_of_dyck2Run h⟩

/-- Executable `dyck2Balanced` decides `Dyck2`. -/
theorem dyck2Balanced_iff (w : List Dyck2Sym) :
    dyck2Balanced w = true ↔ Dyck2 w := by
  simp [dyck2Balanced, dyck2_iff_stack_balanced]

/-- First-bracket decomposition of a `Dyck₂` word starting with `[`. -/
theorem dyck2_open_brack_iff (s : List Dyck2Sym) :
    Dyck2 (.openB .brack :: s) ↔
      ∃ u v, s = u ++ [.closeB .brack] ++ v ∧ Dyck2 u ∧ Dyck2 v := by
  constructor
  · intro h
    suffices ∀ t, Dyck2 t → ∀ s, t = .openB .brack :: s →
        ∃ u v, s = u ++ [.closeB .brack] ++ v ∧ Dyck2 u ∧ Dyck2 v from
      this _ h s rfl
    intro t ht
    induction ht with
    | nil => intro _ heq; cases heq
    | @wrap k w hw _ =>
      intro s heq
      simp only [List.cons_append, List.cons.injEq, Dyck2Sym.openB.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨w, [], by simp, hw, Dyck2.nil⟩
    | @append s1 s2 h1 h2 ih1 ih2 =>
      intro s heq
      cases s1 with
      | nil => exact ih2 s (by simpa using heq)
      | cons a s1' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨u, v1, hs1, hu, hv1⟩ := ih1 s1' rfl
        exact ⟨u, v1 ++ s2, by simp [hs1, List.append_assoc], hu, Dyck2.append hv1 h2⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    simpa [List.append_assoc] using Dyck2.append (Dyck2.wrap .brack hu) hv

/-- Greibach's 6-symbol alphabet `Σ₀ = { (, ), [, ], c, d }`. -/
inductive G73Sym where
  -- Left parenthesis `(`.
  | lParen
  -- Right parenthesis `)`.
  | rParen
  -- Left square bracket `[`.
  | lBrack
  -- Right square bracket `]`.
  | rBrack
  -- Choice separator `c`.
  | sepC
  -- Block delimiter `d`.
  | delimD
  deriving DecidableEq, Repr

instance : Fintype G73Sym where
  elems := {.lParen, .rParen, .lBrack, .rBrack, .sepC, .delimD}
  complete x := by cases x <;> simp

/-- Cardinality of Greibach's 6-symbol alphabet `G73Sym`. -/
theorem card_g73Sym : Fintype.card G73Sym = 6 := by decide

/-- Embed `Dyck2Sym` into `G73Sym`. -/
def Dyck2Sym.toG73 : Dyck2Sym → G73Sym
  | .openB .paren => .lParen
  | .closeB .paren => .rParen
  | .openB .brack => .lBrack
  | .closeB .brack => .rBrack

/-- Injectivity of `Dyck2Sym.toG73`. -/
theorem dyck2Sym_toG73_injective : Function.Injective Dyck2Sym.toG73 := by
  intro a b h
  cases a with
  | openB ka => cases ka <;> cases b with
    | openB kb => cases kb <;> simp [Dyck2Sym.toG73] at h ⊢
    | closeB kb => cases kb <;> simp [Dyck2Sym.toG73] at h
  | closeB ka => cases ka <;> cases b with
    | openB kb => cases kb <;> simp [Dyck2Sym.toG73] at h
    | closeB kb => cases kb <;> simp [Dyck2Sym.toG73] at h ⊢

/-- A bracket image never equals `sepC`. -/
theorem dyck2Sym_toG73_ne_sepC (b : Dyck2Sym) : b.toG73 ≠ .sepC := by
  cases b with
  | openB k => cases k <;> decide
  | closeB k => cases k <;> decide

/-- A bracket image never equals `delimD`. -/
theorem dyck2Sym_toG73_ne_delimD (b : Dyck2Sym) : b.toG73 ≠ .delimD := by
  cases b with
  | openB k => cases k <;> decide
  | closeB k => cases k <;> decide

/-- Predicate asserting a word over `G73Sym` contains no block delimiter `d`. -/
def NoDelimD (w : List G73Sym) : Prop :=
  ∀ s ∈ w, s ≠ .delimD

/-- Every embedded `Dyck2` word satisfies `NoDelimD`. -/
theorem noDelimD_map_toG73 (y : List Dyck2Sym) : NoDelimD (y.map Dyck2Sym.toG73) := by
  intro s hs
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
  exact dyck2Sym_toG73_ne_delimD b

/-- Encode a finite list of bracket alternatives `[y₁, …, yₘ]` as `c y₁ c y₂ c ⋯ c yₘ c`
    (or `[c]` when empty, which admits no `c y c` choice). -/
def encodeChoices : List (List Dyck2Sym) → List G73Sym
  | [] => [.sepC]
  | y :: rest => .sepC :: y.map Dyck2Sym.toG73 ++ encodeChoices rest

/-- `encodeChoices alts` always begins with `sepC`. -/
theorem encodeChoices_head_sepC (alts : List (List Dyck2Sym)) :
    ∃ tail, encodeChoices alts = .sepC :: tail := by
  cases alts with
  | nil => exact ⟨[], rfl⟩
  | cons y rest => exact ⟨y.map Dyck2Sym.toG73 ++ encodeChoices rest, rfl⟩

/-- `encodeChoices alts` contains no `delimD`. -/
theorem noDelimD_encodeChoices (alts : List (List Dyck2Sym)) :
    NoDelimD (encodeChoices alts) := by
  induction alts with
  | nil =>
    intro s hs
    simp only [encodeChoices, List.mem_singleton] at hs
    subst hs; decide
  | cons y rest ih =>
    intro s hs
    simp only [encodeChoices, List.cons_append, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hy | hrest
    · decide
    · exact noDelimD_map_toG73 y s hy
    · exact ih s hrest

/-- Helper: if two lists starting with `sepC`-free prefixes followed by `sepC` are equal,
    their prefixes coincide. -/
private theorem prefix_eq_before_sepC {a b : List Dyck2Sym} {t1 t2 : List G73Sym}
    (heq : a.map Dyck2Sym.toG73 ++ (.sepC :: t1) = b.map Dyck2Sym.toG73 ++ (.sepC :: t2)) :
    a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x _ =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
        List.cons.injEq] at heq
      exact absurd heq.1.symm (dyck2Sym_toG73_ne_sepC x)
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append,
        List.cons.injEq] at heq
      exact absurd heq.1 (dyck2Sym_toG73_ne_sepC x)
    | cons y ys =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      exact congrArg₂ List.cons (dyck2Sym_toG73_injective heq.1) (ih heq.2)

/-- Exact choice-extraction characterization for `encodeChoices`: a bracket word `y` can be
    selected as `x c y c z` from `encodeChoices alts` iff `y ∈ alts`. -/
theorem choice_mem_encodeChoices_iff (alts : List (List Dyck2Sym)) (y : List Dyck2Sym) :
    (∃ x z : List G73Sym,
      encodeChoices alts = x ++ [.sepC] ++ y.map Dyck2Sym.toG73 ++ [.sepC] ++ z) ↔
      y ∈ alts := by
  induction alts with
  | nil =>
    constructor
    · rintro ⟨x, z, heq⟩
      have hlen := congrArg List.length heq
      simp [encodeChoices] at hlen
      omega
    · intro h; cases h
  | cons a rest ih =>
    constructor
    · rintro ⟨x, z, heq⟩
      simp only [encodeChoices] at heq
      cases x with
      | nil =>
        obtain ⟨rtail, hrtail⟩ := encodeChoices_head_sepC rest
        rw [hrtail] at heq
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at heq
        have hya : a = y := prefix_eq_before_sepC (by simpa [List.append_assoc] using heq)
        exact List.mem_cons.mpr (Or.inl hya.symm)
      | cons s x' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨_, htail⟩
        -- Since `a.map toG73` has no `sepC`, `a.map toG73` must be a prefix of `x'`.
        have hpref : ∃ x'', x' = a.map Dyck2Sym.toG73 ++ x'' := by
          have : a.map Dyck2Sym.toG73 ++ encodeChoices rest =
              x' ++ (.sepC :: (y.map Dyck2Sym.toG73 ++ (.sepC :: z))) := by
            simpa [List.append_assoc] using htail
          rcases List.append_eq_append_iff.mp this with ⟨t, ht1, _⟩ | ⟨t, ht1, ht2⟩
          · exact ⟨t, ht1⟩
          · cases t with
            | nil => exact ⟨[], by simpa using ht1.symm⟩
            | cons c _ =>
              have hmem : c ∈ a.map Dyck2Sym.toG73 := by
                rw [ht1]; simp
              have hc : c = .sepC := by
                have := congrArg List.head? ht2
                simpa using this.symm
              subst hc
              obtain ⟨b, _, hb⟩ := List.mem_map.mp hmem
              exact absurd hb (dyck2Sym_toG73_ne_sepC b)
        rcases hpref with ⟨x'', rfl⟩
        have htail' : encodeChoices rest =
            x'' ++ [.sepC] ++ y.map Dyck2Sym.toG73 ++ [.sepC] ++ z := by
          have h1 : a.map Dyck2Sym.toG73 ++ encodeChoices rest =
              a.map Dyck2Sym.toG73 ++ (x'' ++ [.sepC] ++ y.map Dyck2Sym.toG73 ++ [.sepC] ++ z) := by
            simpa [List.append_assoc] using htail
          exact List.append_cancel_left h1
        exact List.mem_cons.mpr (Or.inr (ih.mp ⟨x'', z, htail'⟩))
    · intro hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · obtain ⟨rtail, hrtail⟩ := encodeChoices_head_sepC rest
        exact ⟨[], rtail, by simp [encodeChoices, hrtail, List.append_assoc]⟩
      · obtain ⟨x, z, heq⟩ := ih.mpr hrest
        exact ⟨.sepC :: a.map Dyck2Sym.toG73 ++ x, z,
          by simp [encodeChoices, heq, List.append_assoc]⟩

/-! ## Section 4: Word Homomorphisms, Binary Prefix-Free Encoding, and Closures -/

/-- Apply a letter-to-word homomorphism `h : T₁ → List T₂` to a word `w : List T₁`. -/
def homWord {T₁ T₂ : Type} (h : T₁ → List T₂) (w : List T₁) : List T₂ :=
  w.flatMap h

/-- `homWord` maps the empty word to the empty word. -/
@[simp] theorem homWord_nil {T₁ T₂ : Type} (h : T₁ → List T₂) :
    homWord h [] = [] := rfl

/-- `homWord` distributes over `cons`. -/
@[simp] theorem homWord_cons {T₁ T₂ : Type} (h : T₁ → List T₂) (a : T₁) (w : List T₁) :
    homWord h (a :: w) = h a ++ homWord h w := rfl

/-- `homWord` is a monoid homomorphism with respect to list append. -/
theorem homWord_append {T₁ T₂ : Type} (h : T₁ → List T₂) (u v : List T₁) :
    homWord h (u ++ v) = homWord h u ++ homWord h v :=
  List.flatMap_append

/-- Composition of two letter-to-word homomorphisms. -/
def compHom {T₁ T₂ T₃ : Type} (g : T₂ → List T₃) (h : T₁ → List T₂) : T₁ → List T₃ :=
  fun a => homWord g (h a)

/-- `homWord` respects homomorphism composition. -/
theorem homWord_comp {T₁ T₂ T₃ : Type} (g : T₂ → List T₃) (h : T₁ → List T₂) (w : List T₁) :
    homWord (compHom g h) w = homWord g (homWord h w) := by
  induction w with
  | nil => rfl
  | cons a rest ih => simp [compHom, homWord_append, ih]

/-- Inverse homomorphic image `h⁻¹(L) := { w | homWord h w ∈ L }`. -/
def invHom {T₁ T₂ : Type} (h : T₁ → List T₂) (L : List T₂ → Prop) : List T₁ → Prop :=
  fun w => L (homWord h w)

/-- Direct homomorphic image `h(L) := { v | ∃ w, L w ∧ homWord h w = v }`. -/
def homImage {T₁ T₂ : Type} (h : T₁ → List T₂) (L : List T₁ → Prop) : List T₂ → Prop :=
  fun v => ∃ w, L w ∧ homWord h w = v

/-- Fixed-width 3-bit prefix-free binary encoding of `G73Sym` into `{false, true}`. -/
def binEncodeSym : G73Sym → List Bool
  | .lParen => [false, false, false]
  | .rParen => [false, false, true]
  | .lBrack => [false, true, false]
  | .rBrack => [false, true, true]
  | .sepC   => [true, false, false]
  | .delimD => [true, false, true]

/-- Word-level binary encoding `G73Sym* → Bool*`. -/
def binEncodeWord (w : List G73Sym) : List Bool :=
  homWord binEncodeSym w

/-- Every encoded symbol has exact length 3. -/
theorem binEncodeSym_length (s : G73Sym) : (binEncodeSym s).length = 3 := by
  cases s <;> rfl

/-- Word-level binary encoding triples word length exactly. -/
theorem binEncodeWord_length (w : List G73Sym) : (binEncodeWord w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp only [binEncodeWord, homWord_cons, List.length_append, binEncodeSym_length, List.length_cons]
    have : (homWord binEncodeSym rest).length = 3 * rest.length := ih
    omega

/-- Partial inverse decoder for the 3-bit code `binEncodeWord`. -/
def binDecodeWord : List Bool → Option (List G73Sym)
  | [] => some []
  | false :: false :: false :: rest => (binDecodeWord rest).map (.lParen :: ·)
  | false :: false :: true  :: rest => (binDecodeWord rest).map (.rParen :: ·)
  | false :: true  :: false :: rest => (binDecodeWord rest).map (.lBrack :: ·)
  | false :: true  :: true  :: rest => (binDecodeWord rest).map (.rBrack :: ·)
  | true  :: false :: false :: rest => (binDecodeWord rest).map (.sepC :: ·)
  | true  :: false :: true  :: rest => (binDecodeWord rest).map (.delimD :: ·)
  | _ => none

/-- `binDecodeWord` is a left inverse to `binEncodeWord`. -/
theorem binDecodeWord_binEncodeWord (w : List G73Sym) :
    binDecodeWord (binEncodeWord w) = some w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [binEncodeWord, binEncodeSym, binDecodeWord] at ih ⊢ <;>
      simpa [binEncodeWord] using ih

/-- `binEncodeWord` is injective (prefix-free code). -/
theorem binEncodeWord_injective : Function.Injective binEncodeWord := by
  intro u v h
  have hdec := congrArg binDecodeWord h
  rw [binDecodeWord_binEncodeWord, binDecodeWord_binEncodeWord] at hdec
  exact Option.some.inj hdec

/-- Homomorphic image of a CFG: replace each terminal `a` by `f a`. -/
def G73CFG.mapHom {N T₁ T₂ : Type} (f : T₁ → List T₂) (G : G73CFG N T₁) : G73CFG N T₂ where
  start := G.start
  rules := G.rules.map fun (A, rhs) =>
    (A, rhs.flatMap fun s => match s with
      | .term a => (f a).map .term
      | .nonterm B => [.nonterm B])

/-- Homomorphic expansion of a sentential form. -/
def mapHomSent {N T₁ T₂ : Type} (f : T₁ → List T₂) (α : List (G73Symb N T₁)) :
    List (G73Symb N T₂) :=
  α.flatMap fun s => match s with
    | .term a => (f a).map .term
    | .nonterm B => [.nonterm B]

/-- `G.mapHom f` derives exactly the homomorphic images of derivations of `G`. -/
theorem derivesSeq_mapHom {N T₁ T₂ : Type} (f : T₁ → List T₂) (G : G73CFG N T₁)
    {α : List (G73Symb N T₁)} {v : List T₂} :
    DerivesSeq (G.mapHom f) (mapHomSent f α) v ↔
      ∃ w, DerivesSeq G α w ∧ homWord f w = v := by
  constructor
  · intro h
    suffices ∀ β v, DerivesSeq (G.mapHom f) β v →
        ∀ (pre : List T₂) (α : List (G73Symb N T₁)),
          β = pre.map .term ++ mapHomSent f α →
          ∃ w, DerivesSeq G α w ∧ v = pre ++ homWord f w by
      obtain ⟨w, hw, hv⟩ := this _ _ h [] α (by simp)
      exact ⟨w, hw, hv.symm⟩
    intro β v hb
    induction hb with
    | nil =>
      intro pre α hβ
      rcases List.append_eq_nil_iff.mp hβ.symm with ⟨hpre, hα⟩
      have hpre' : pre = [] := by simpa using hpre
      subst hpre'
      clear hpre hβ
      induction α with
      | nil => exact ⟨[], DerivesSeq.nil, rfl⟩
      | cons s rest ih =>
        cases s with
        | nonterm B => simp [mapHomSent] at hα
        | term a =>
          simp only [mapHomSent, List.flatMap_cons] at hα
          rcases List.append_eq_nil_iff.mp hα with ⟨hfa, hrest⟩
          have hfa' : f a = [] := by simpa using hfa
          obtain ⟨w', hw', hv'⟩ := ih hrest
          exact ⟨a :: w', DerivesSeq.cons_term hw', by
            simp only [List.nil_append, homWord_cons, hfa'] at hv' ⊢
            exact hv'⟩
    | @cons_term b rest_b v' hrest ih =>
      intro pre α hβ
      cases pre with
      | cons b' pre' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, G73Symb.term.injEq] at hβ
        rcases hβ with ⟨rfl, rfl⟩
        obtain ⟨w, hw, hv⟩ := ih pre' α rfl
        exact ⟨w, hw, by simp [hv]⟩
      | nil =>
        simp only [List.map_nil, List.nil_append] at hβ
        induction α with
        | nil => simp [mapHomSent] at hβ
        | cons s rest ihα =>
          cases s with
          | nonterm B => simp [mapHomSent] at hβ
          | term a =>
            simp only [mapHomSent, List.flatMap_cons] at hβ
            cases hfa : f a with
            | nil =>
              rw [hfa] at hβ
              simp only [List.map_nil, List.nil_append] at hβ
              obtain ⟨w', hw', hv'⟩ := ihα hβ
              exact ⟨a :: w', DerivesSeq.cons_term hw', by simp [hfa, hv']⟩
            | cons b' bs =>
              rw [hfa] at hβ
              simp only [List.map_cons, List.cons_append, List.cons.injEq,
                G73Symb.term.injEq] at hβ
              rcases hβ with ⟨rfl, rfl⟩
              obtain ⟨w', hw', hv'⟩ := ih bs rest rfl
              exact ⟨a :: w', DerivesSeq.cons_term hw', by simp [hfa, hv']⟩
    | @cons_nonterm A rhs' rest_b u1 u2 hr h1 h2 ih1 ih2 =>
      intro pre α hβ
      cases pre with
      | cons _ _ => simp at hβ
      | nil =>
        simp only [List.map_nil, List.nil_append] at hβ
        induction α with
        | nil => simp [mapHomSent] at hβ
        | cons s rest ihα =>
          cases s with
          | term a =>
            simp only [mapHomSent, List.flatMap_cons] at hβ
            cases hfa : f a with
            | nil =>
              rw [hfa] at hβ
              simp only [List.map_nil, List.nil_append] at hβ
              obtain ⟨w', hw', hv'⟩ := ihα hβ
              exact ⟨a :: w', DerivesSeq.cons_term hw', by simp [hfa, hv']⟩
            | cons _ _ =>
              rw [hfa] at hβ
              simp at hβ
          | nonterm A' =>
            simp only [mapHomSent, List.flatMap_cons, List.singleton_append, List.cons.injEq,
              G73Symb.nonterm.injEq] at hβ
            rcases hβ with ⟨rfl, rfl⟩
            simp only [G73CFG.mapHom, List.mem_map] at hr
            rcases hr with ⟨⟨A0, rhs0⟩, hr0, heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            obtain ⟨w1, hw1, hu1⟩ := ih1 [] rhs0 (by simp [mapHomSent])
            obtain ⟨w2, hw2, hu2⟩ := ih2 [] rest (by simp [mapHomSent])
            exact ⟨w1 ++ w2, DerivesSeq.cons_nonterm hr0 hw1 hw2,
              by simp [hu1, hu2, homWord_append]⟩
  · rintro ⟨w, hw, rfl⟩
    induction hw with
    | nil => exact DerivesSeq.nil
    | cons_term _ ih =>
      simp only [mapHomSent, List.flatMap_cons, homWord_cons]
      exact derivesSeq_append (derivesSeq_map_term (G.mapHom f) _) ih
    | @cons_nonterm A rhs _ _ _ hr _ _ ih1 ih2 =>
      have hr' : (A, mapHomSent f rhs) ∈ (G.mapHom f).rules := by
        simp only [G73CFG.mapHom, List.mem_map]
        exact ⟨(A, rhs), hr, rfl⟩
      simp only [mapHomSent, List.flatMap_cons, List.singleton_append, homWord_append]
      exact DerivesSeq.cons_nonterm hr' ih1 ih2

/-- Direct homomorphic image preserves context-free languages. -/
theorem homImage_preserves_cfl {T₁ T₂ : Type} (f : T₁ → List T₂) {L : List T₁ → Prop}
    (hL : IsCFL L) : IsCFL (homImage f L) := by
  rcases hL with ⟨k, G, hG⟩
  refine ⟨k, G.mapHom f, fun v => ?_⟩
  change DerivesSeq (G.mapHom f) (mapHomSent f [.nonterm G.start]) v ↔ _
  rw [derivesSeq_mapHom]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hG w).mp hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hG w).mpr hw, rfl⟩

/-! ## Section 5: Inverse Homomorphism Closure (`CFL`, `P`, `L`, `NC`, Time & Space) -/

/-- Buffer state of the one-symbol-lookahead transducer computing `homWord h`. -/
abbrev InvHomState {T₁ T₂ : Type} (h : T₁ → List T₂) :=
  Option (Σ a : T₁, Fin (h a).length)

/-- Advance to index `j` inside `h a`, returning `none` once the buffer is exhausted. -/
def invHomAdvance {T₁ T₂ : Type} (h : T₁ → List T₂) (a : T₁) (j : Nat) : InvHomState h :=
  if hj : j < (h a).length then some ⟨a, ⟨j, hj⟩⟩ else none

/-- Unconsumed suffix held in buffer state `p`. -/
def invHomRem {T₁ T₂ : Type} (h : T₁ → List T₂) : InvHomState h → List T₂
  | none => []
  | some ⟨a, j⟩ => (h a).drop j.val

/-- Single transducer step for `h`: read an erasing letter, start a nonempty letter, or pop a
    buffered output symbol. -/
inductive InvTransStep {T₁ T₂ : Type} (h : T₁ → List T₂) :
    InvHomState h → List T₁ → Option T₂ → InvHomState h → Prop where
  -- Read an erasing symbol `a` (`h a = []`) with empty buffer.
  | eps_read {a : T₁} (ha : h a = []) :
      InvTransStep h none [a] none none
  -- Read a non-erasing symbol `a` with empty buffer, emitting `(h a)[0]`.
  | sym_read {a : T₁} (hlt : 0 < (h a).length) :
      InvTransStep h none [a] (some ((h a)[0]'hlt)) (invHomAdvance h a 1)
  -- Pop the next symbol from a nonempty buffer without reading input.
  | buf_pop {a : T₁} (j : Fin (h a).length) :
      InvTransStep h (some ⟨a, j⟩) [] (some ((h a)[j])) (invHomAdvance h a (j.val + 1))

/-- Multi-step execution of the homomorphism transducer `InvTransStep h`. -/
inductive InvTransRun {T₁ T₂ : Type} (h : T₁ → List T₂) :
    InvHomState h → List T₁ → List T₂ → InvHomState h → Prop where
  -- Zero steps.
  | refl (p : InvHomState h) : InvTransRun h p [] [] p
  -- Step emitting no output symbol.
  | step_none {p r q : InvHomState h} {w1 w2 : List T₁} {v : List T₂} :
      InvTransStep h p w1 none r → InvTransRun h r w2 v q →
      InvTransRun h p (w1 ++ w2) v q
  -- Step emitting one output symbol `b`.
  | step_some {p r q : InvHomState h} {w1 w2 : List T₁} {b : T₂} {v : List T₂} :
      InvTransStep h p w1 (some b) r → InvTransRun h r w2 v q →
      InvTransRun h p (w1 ++ w2) (b :: v) q

/-- Transitivity of `InvTransRun`. -/
theorem invTransRun_trans {T₁ T₂ : Type} {h : T₁ → List T₂}
    {p r q : InvHomState h} {w1 w2 : List T₁} {v1 v2 : List T₂}
    (h1 : InvTransRun h p w1 v1 r) (h2 : InvTransRun h r w2 v2 q) :
    InvTransRun h p (w1 ++ w2) (v1 ++ v2) q := by
  induction h1 with
  | refl => simpa using h2
  | step_none hst _ ih =>
    simpa [List.append_assoc] using InvTransRun.step_none hst (ih h2)
  | step_some hst _ ih =>
    simpa [List.append_assoc] using InvTransRun.step_some hst (ih h2)

/-- Splitting an `InvTransRun` along any concatenation `v1 ++ v2` of its output. -/
theorem invTransRun_split {T₁ T₂ : Type} {h : T₁ → List T₂}
    {p q : InvHomState h} {w : List T₁} {v1 v2 : List T₂}
    (hrun : InvTransRun h p w (v1 ++ v2) q) :
    ∃ w1 w2 r, w = w1 ++ w2 ∧ InvTransRun h p w1 v1 r ∧ InvTransRun h r w2 v2 q := by
  suffices ∀ p q w v, InvTransRun h p w v q →
      ∀ v1 v2, v = v1 ++ v2 →
        ∃ w1 w2 r, w = w1 ++ w2 ∧ InvTransRun h p w1 v1 r ∧ InvTransRun h r w2 v2 q from
    this p q w (v1 ++ v2) hrun v1 v2 rfl
  intro p q w v hr
  induction hr with
  | refl p0 =>
    intro v1 v2 hv
    rcases List.append_eq_nil_iff.mp hv.symm with ⟨rfl, rfl⟩
    exact ⟨[], [], p0, rfl, InvTransRun.refl p0, InvTransRun.refl p0⟩
  | step_none hst _ ih =>
    intro v1 v2 hv
    obtain ⟨w1', w2', r, hw, h1, h2⟩ := ih v1 v2 hv
    exact ⟨_ ++ w1', w2', r, by simp [hw, List.append_assoc], InvTransRun.step_none hst h1, h2⟩
  | step_some hst hrest ih =>
    intro v1 v2 hv
    cases v1 with
    | nil =>
      simp only [List.nil_append] at hv
      subst hv
      exact ⟨[], _ ++ _, _, rfl, InvTransRun.refl _, InvTransRun.step_some hst hrest⟩
    | cons b1 v1' =>
      simp only [List.cons_append, List.cons.injEq] at hv
      rcases hv with ⟨rfl, hv'⟩
      obtain ⟨w1', w2', r, hw, h1, h2⟩ := ih v1' v2 hv'
      exact ⟨_ ++ w1', w2', r, by simp [hw, List.append_assoc], InvTransRun.step_some hst h1, h2⟩

/-- Soundness of a single `InvTransStep` with respect to buffer remainders. -/
theorem invTransStep_rem {T₁ T₂ : Type} {h : T₁ → List T₂}
    {p q : InvHomState h} {w : List T₁} {o : Option T₂}
    (hst : InvTransStep h p w o q) :
    invHomRem h p ++ homWord h w = o.toList ++ invHomRem h q := by
  cases hst with
  | eps_read ha => simp [invHomRem, ha]
  | @sym_read a hlt =>
    simp only [invHomRem, List.nil_append, homWord_cons, homWord_nil, List.append_nil,
      Option.toList, List.singleton_append, invHomAdvance]
    split_ifs with h1
    · have := List.drop_eq_getElem_cons hlt
      simpa [invHomRem] using this
    · have hdrop := List.drop_eq_getElem_cons hlt
      have hdrop1 : (h a).drop 1 = [] := List.drop_eq_nil_of_le (by omega)
      simpa [invHomRem, hdrop1] using hdrop
  | @buf_pop a j =>
    simp only [invHomRem, homWord_nil, List.append_nil, Option.toList, List.singleton_append,
      invHomAdvance]
    split_ifs with h1
    · exact List.drop_eq_getElem_cons j.isLt
    · have hdrop := List.drop_eq_getElem_cons j.isLt
      have hdrop1 : (h a).drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simpa [invHomRem, hdrop1] using hdrop

/-- Soundness of `InvTransRun`: buffer remainder plus `homWord h w` equals output plus final
    buffer remainder. -/
theorem invTransRun_sound {T₁ T₂ : Type} {h : T₁ → List T₂}
    {p q : InvHomState h} {w : List T₁} {v : List T₂}
    (hrun : InvTransRun h p w v q) :
    invHomRem h p ++ homWord h w = v ++ invHomRem h q := by
  induction hrun with
  | refl => simp
  | step_none hst _ ih =>
    have hs := invTransStep_rem hst
    simp only [Option.toList, List.nil_append] at hs
    rw [homWord_append, ← List.append_assoc, hs, ih]
  | step_some hst _ ih =>
    have hs := invTransStep_rem hst
    simp only [Option.toList, List.singleton_append] at hs
    rw [homWord_append, ← List.append_assoc, hs, List.cons_append, ih, List.cons_append]

/-- Helper draining a buffer suffix `(h a).drop j` down to `none`. -/
private theorem invTransRun_drain {T₁ T₂ : Type} (h : T₁ → List T₂) (a : T₁) :
    ∀ (k : Nat) (_hk : k ≤ (h a).length),
      InvTransRun h (invHomAdvance h a ((h a).length - k)) []
        ((h a).drop ((h a).length - k)) none := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, invHomAdvance, lt_irrefl, dite_false,
      List.drop_eq_nil_of_le (le_refl _)]
    exact InvTransRun.refl none
  | succ k ih =>
    intro hk
    let j := (h a).length - (k + 1)
    have hj : j < (h a).length := by omega
    have hj1 : j + 1 = (h a).length - k := by omega
    have hdrop : (h a).drop j = (h a)[j]'hj :: (h a).drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    change InvTransRun h (invHomAdvance h a j) [] ((h a).drop j) none
    rw [hdrop, hj1]
    simp only [invHomAdvance, hj, dite_true]
    have hstep := InvTransStep.buf_pop (h := h) (a := a) ⟨j, hj⟩
    rw [hj1] at hstep
    simpa using InvTransRun.step_some hstep (ih (by omega))

/-- Completeness of `InvTransRun`: every word `w` executes from `none` to `none` emitting
    `homWord h w`. -/
theorem invTransRun_complete {T₁ T₂ : Type} (h : T₁ → List T₂) (w : List T₁) :
    InvTransRun h none w (homWord h w) none := by
  induction w with
  | nil => exact InvTransRun.refl none
  | cons a rest ih =>
    cases hha : h a with
    | nil =>
      have hst := InvTransStep.eps_read (h := h) hha
      simpa [hha] using InvTransRun.step_none hst ih
    | cons b bs =>
      have hlt : 0 < (h a).length := by simp [hha]
      have hst := InvTransStep.sym_read (h := h) hlt
      have hb : (h a)[0]'hlt = b := by simp [hha]
      rw [hb] at hst
      have hdrain := invTransRun_drain h a ((h a).length - 1) (Nat.sub_le _ _)
      have hsub : (h a).length - ((h a).length - 1) = 1 := by omega
      rw [hsub] at hdrain
      have hdrop1 : (h a).drop 1 = bs := by simp [hha]
      rw [hdrop1] at hdrain
      have hletter : InvTransRun h none [a] (b :: bs) none := by
        simpa using InvTransRun.step_some hst hdrain
      have htot := invTransRun_trans hletter ih
      simpa [hha] using htot

/-- Characterization of zero-output transducer runs. -/
theorem invTransRun_nil_iff {T₁ T₂ : Type} {h : T₁ → List T₂}
    {p q : InvHomState h} {w : List T₁} :
    InvTransRun h p w [] q ↔
      (p = q ∧ w = []) ∨ (p = none ∧ q = none ∧ homWord h w = []) := by
  constructor
  · intro hr
    suffices ∀ p q w v, InvTransRun h p w v q → v = [] →
        (p = q ∧ w = []) ∨ (p = none ∧ q = none ∧ homWord h w = []) from
      this p q w [] hr rfl
    intro p q w v hrun
    induction hrun with
    | refl _ => intro _; exact Or.inl ⟨rfl, rfl⟩
    | step_none hst _ ih =>
      intro hv
      cases hst with
      | eps_read ha =>
        rcases ih hv with ⟨rfl, rfl⟩ | ⟨_, rfl, hw2⟩
        · exact Or.inr ⟨rfl, rfl, by simp [ha]⟩
        · exact Or.inr ⟨rfl, rfl, by simp [ha, hw2]⟩
    | step_some _ _ _ => intro hv; cases hv
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, hw⟩)
    · exact InvTransRun.refl p
    · induction w with
      | nil => exact InvTransRun.refl none
      | cons a rest ih =>
        simp only [homWord_cons, List.append_eq_nil_iff] at hw
        exact InvTransRun.step_none (InvTransStep.eps_read hw.1) (ih hw.2)

/-- Characterization of single-output transducer runs. -/
theorem invTransRun_singleton_iff {T₁ T₂ : Type} {h : T₁ → List T₂}
    {p q : InvHomState h} {w : List T₁} {b : T₂} :
    InvTransRun h p w [b] q ↔
      ∃ p1 r w1 w2 w3, w = w1 ++ w2 ++ w3 ∧
        InvTransRun h p w1 [] p1 ∧ InvTransStep h p1 w2 (some b) r ∧
        InvTransRun h r w3 [] q := by
  constructor
  · intro hr
    suffices ∀ p q w v, InvTransRun h p w v q → v = [b] →
        ∃ p1 r w1 w2 w3, w = w1 ++ w2 ++ w3 ∧
          InvTransRun h p w1 [] p1 ∧ InvTransStep h p1 w2 (some b) r ∧
          InvTransRun h r w3 [] q from
      this p q w [b] hr rfl
    intro p q w v hrun
    induction hrun with
    | refl _ => intro hv; cases hv
    | step_none hst _ ih =>
      intro hv
      obtain ⟨p1, r, w1', w2, w3, hw, h1, hs, h3⟩ := ih hv
      exact ⟨p1, r, _ ++ w1', w2, w3, by simp [hw, List.append_assoc],
        InvTransRun.step_none hst h1, hs, h3⟩
    | step_some hst hrest _ =>
      intro hv
      simp only [List.cons.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨_, _, [], _, _, by simp, InvTransRun.refl _, hst, hrest⟩
  · rintro ⟨p1, r, w1, w2, w3, rfl, h1, hs, h3⟩
    have h23 : InvTransRun h p1 (w2 ++ w3) [b] q := InvTransRun.step_some hs h3
    simpa [List.append_assoc] using invTransRun_trans h1 h23

/-- Nonterminals of the transducer-product CFG for `invHom h L`. -/
inductive InvHomNT (N : Type) {T₁ T₂ : Type} (h : T₁ → List T₂) where
  -- Start nonterminal.
  | start
  -- Generates all erasing words `{ w | homWord h w = [] }`.
  | eps
  -- Triple `(p, A, q)` generating `{ w | ∃ v, CNFDerives C A v ∧ InvTransRun h p w v q }`.
  | triple (p : InvHomState h) (A : N) (q : InvHomState h)
  deriving DecidableEq

/-- Equivalence witnessing finiteness of `InvHomNT N h`. -/
def invHomNTEquiv (N : Type) {T₁ T₂ : Type} (h : T₁ → List T₂) :
    InvHomNT N h ≃ Unit ⊕ Unit ⊕ (InvHomState h × N × InvHomState h) where
  toFun
    | .start => .inl ()
    | .eps => .inr (.inl ())
    | .triple p A q => .inr (.inr (p, A, q))
  invFun
    | .inl () => .start
    | .inr (.inl ()) => .eps
    | .inr (.inr (p, A, q)) => .triple p A q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl

instance invHomNTFintype {N T₁ T₂ : Type} [Fintype N] [Fintype T₁] (h : T₁ → List T₂) :
    Fintype (InvHomNT N h) :=
  Fintype.ofEquiv _ (invHomNTEquiv N h).symm

/-- Constructive CFG for `invHom h L` built from a pure CNF grammar `C` for `L \ {[]}` and a
    flag `hasEps` recording whether `[] ∈ L`. -/
noncomputable def invHomCFG {N T₁ T₂ : Type} [Fintype N] [Fintype T₁] [DecidableEq T₂]
    (h : T₁ → List T₂) (C : CNFGrammar N T₂) (hasEps : Bool) : G73CFG (InvHomNT N h) T₁ :=
  let allA : List T₁ := (Finset.univ : Finset T₁).toList
  let allS : List (InvHomState h) := (Finset.univ : Finset (InvHomState h)).toList
  let startRules : List (InvHomNT N h × List (G73Symb (InvHomNT N h) T₁)) :=
    [(.start, [.nonterm (.triple none C.start none)])] ++
      if hasEps then [(.start, [.nonterm .eps])] else []
  let epsRules : List (InvHomNT N h × List (G73Symb (InvHomNT N h) T₁)) :=
    (.eps, []) ::
      (allA.filter fun a => decide (h a = [])).map fun a => (.eps, [.term a, .nonterm .eps])
  let binRules : List (InvHomNT N h × List (G73Symb (InvHomNT N h) T₁)) :=
    C.bin.flatMap fun (A, B, D) =>
      allS.flatMap fun p => allS.flatMap fun r => allS.map fun q =>
        (.triple p A q, [.nonterm (.triple p B r), .nonterm (.triple r D q)])
  let symReadRules : List (InvHomNT N h × List (G73Symb (InvHomNT N h) T₁)) :=
    C.term.flatMap fun (A, b) =>
      allA.filterMap fun a =>
        if hlt : 0 < (h a).length then
          if (h a)[0]'hlt = b then
            let q' := invHomAdvance h a 1
            match q' with
            | none => some (.triple none A none, [.nonterm .eps, .term a, .nonterm .eps])
            | some s => some (.triple none A (some s), [.nonterm .eps, .term a])
          else none
        else none
  let bufPopRules : List (InvHomNT N h × List (G73Symb (InvHomNT N h) T₁)) :=
    C.term.flatMap fun (A, b) =>
      allA.flatMap fun a =>
        (List.finRange (h a).length).filterMap fun j =>
          if (h a)[j] = b then
            let p := some ⟨a, j⟩
            let q' := invHomAdvance h a (j.val + 1)
            match q' with
            | none => some (.triple p A none, [.nonterm .eps])
            | some s => some (.triple p A (some s), [])
          else none
  { start := .start
    rules := startRules ++ epsRules ++ binRules ++ symReadRules ++ bufPopRules }

/-- Helper characterizing `eps` derivations in `invHomCFG`. -/
theorem invHomCFG_eps_iff {N T₁ T₂ : Type} [Fintype N] [Fintype T₁] [DecidableEq T₂]
    (h : T₁ → List T₂) (C : CNFGrammar N T₂) (hasEps : Bool) (w : List T₁) :
    (invHomCFG h C hasEps).Derives .eps w ↔ homWord h w = [] := by
  constructor
  · intro hd
    suffices ∀ α w, DerivesSeq (invHomCFG h C hasEps) α w →
        (α = [.nonterm .eps] → homWord h w = []) ∧
        (∀ a, h a = [] → α = [.term a, .nonterm .eps] → homWord h w = []) from
      (this [.nonterm .eps] w hd).1 rfl
    intro α w hseq
    induction hseq with
    | nil => exact ⟨fun hα => (by cases hα), fun _ _ hα => (by cases hα)⟩
    | @cons_term a0 rest w' _ ih =>
      constructor
      · intro hα; cases hα
      · intro a ha hα
        simp only [List.cons.injEq, G73Symb.term.injEq] at hα
        rcases hα with ⟨rfl, rfl⟩
        simp [ha, ih.1 rfl]
    | @cons_nonterm X rhs rest u v hr h1 h2 ih1 _ =>
      refine ⟨fun hα => ?_, fun _ _ hα => by simp at hα⟩
      simp only [List.cons.injEq, G73Symb.nonterm.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      cases h2
      rw [List.append_nil]
      simp only [invHomCFG, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq, List.mem_flatMap,
        List.mem_filterMap, List.mem_finRange] at hr
      rcases hr with ((((hstart | heps) | hbin) | hsym) | hbuf)
      · rcases hstart with h1s | h2s
        · simp at h1s
        · split_ifs at h2s <;> simp at h2s
      · rcases heps with heq | ⟨a, ha, heq⟩
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          cases h1; rfl
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          exact ih1.2 a ha rfl
      · rcases hbin with ⟨⟨_, _, _⟩, _, _, _, _, heq⟩; simp at heq
      · rcases hsym with ⟨⟨_, _⟩, _, a, hsome⟩
        split_ifs at hsome
        cases hq : invHomAdvance h a 1 <;> simp [hq] at hsome
      · rcases hbuf with ⟨⟨_, _⟩, _, a, j, hsome⟩
        split_ifs at hsome
        cases hq : invHomAdvance h a (j.val + 1) <;> simp [hq] at hsome
  · intro hw
    induction w with
    | nil =>
      apply derives_iff.mpr
      refine ⟨[], ?_, DerivesSeq.nil⟩
      simp [invHomCFG]
    | cons a rest ih =>
      simp only [homWord_cons, List.append_eq_nil_iff] at hw
      apply derives_iff.mpr
      refine ⟨[.term a, .nonterm .eps], ?_, DerivesSeq.cons_term (ih hw.2)⟩
      simp only [invHomCFG, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨a, hw.1, rfl⟩))))

/-- Semantic invariant for `InvHomNT N h`. -/
def invHomMeaning {N T₁ T₂ : Type} (h : T₁ → List T₂) (C : CNFGrammar N T₂)
    (hasEps : Bool) : InvHomNT N h → List T₁ → Prop
  | .start, w =>
      (∃ v, CNFDerives C C.start v ∧ InvTransRun h none w v none) ∨
        (hasEps = true ∧ homWord h w = [])
  | .eps, w => homWord h w = []
  | .triple p A q, w => ∃ v, CNFDerives C A v ∧ InvTransRun h p w v q

/-- Soundness of `invHomCFG`: every derivation satisfies `invHomMeaning`. -/
theorem invHomCFG_sound {N T₁ T₂ : Type} [Fintype N] [Fintype T₁] [DecidableEq T₂]
    (h : T₁ → List T₂) (C : CNFGrammar N T₂) (hasEps : Bool)
    {X : InvHomNT N h} {w : List T₁} (hd : (invHomCFG h C hasEps).Derives X w) :
    invHomMeaning h C hasEps X w := by
  suffices ∀ α w, DerivesSeq (invHomCFG h C hasEps) α w →
      (∀ X, α = [.nonterm X] → invHomMeaning h C hasEps X w) ∧
      (∀ X Y, α = [.nonterm X, .nonterm Y] →
        ∃ u v, w = u ++ v ∧ invHomMeaning h C hasEps X u ∧ invHomMeaning h C hasEps Y v) ∧
      (∀ a, α = [.nonterm .eps, .term a] →
        ∃ u, w = u ++ [a] ∧ homWord h u = []) ∧
      (∀ a, α = [.nonterm .eps, .term a, .nonterm .eps] →
        ∃ u v, w = u ++ [a] ++ v ∧ homWord h u = [] ∧ homWord h v = []) from
    (this [.nonterm X] w hd).1 X rfl
  intro α w hseq
  induction hseq with
  | nil =>
    exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons_term _ _ =>
    exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  | @cons_nonterm X rhs rest u1 u2 hr h1 h2 ih1 ih2 =>
    have hX : invHomMeaning h C hasEps X u1 := by
      simp only [invHomCFG, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq, List.mem_flatMap,
        List.mem_filterMap, List.mem_finRange] at hr
      rcases hr with ((((hstart | heps) | hbin) | hsym) | hbuf)
      · rcases hstart with h1s | h2s
        · rcases h1s with h1s | h1s
          · simp only [Prod.mk.injEq] at h1s
            rcases h1s with ⟨rfl, rfl⟩
            exact Or.inl (ih1.1 (.triple none C.start none) rfl)
          · cases h1s
        · split_ifs at h2s with he
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2s
            rcases h2s with ⟨rfl, rfl⟩
            exact Or.inr ⟨he, ih1.1 .eps rfl⟩
          · simp at h2s
      · rcases heps with heq | ⟨a, ha, heq⟩
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          cases h1; rfl
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          cases h1 with
          | cons_term hrest =>
            have hrest' : homWord h _ = [] := (invHomCFG_eps_iff h C hasEps _).mp hrest
            simp [invHomMeaning, ha, hrest']
      · rcases hbin with ⟨⟨A, B, D⟩, hb, p, r, q, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨u, v, rfl, ⟨v1, hc1, hr1⟩, ⟨v2, hc2, hr2⟩⟩ :=
          ih1.2.1 (.triple p B r) (.triple r D q) rfl
        exact ⟨v1 ++ v2, CNFDerives.bin hb hc1 hc2, invTransRun_trans hr1 hr2⟩
      · rcases hsym with ⟨⟨A, b⟩, ht, a, hsome⟩
        split_ifs at hsome with hlt hab
        · cases hq : invHomAdvance h a 1 with
          | none =>
            simp only [hq, Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, rfl⟩
            obtain ⟨u, v, rfl, hu, hv⟩ := ih1.2.2.2 a rfl
            have hstep := InvTransStep.sym_read (h := h) hlt
            rw [hab, hq] at hstep
            refine ⟨[b], CNFDerives.term ht, ?_⟩
            exact invTransRun_singleton_iff.mpr ⟨none, none, u, [a], v, rfl,
              invTransRun_nil_iff.mpr (Or.inr ⟨rfl, rfl, hu⟩), hstep,
              invTransRun_nil_iff.mpr (Or.inr ⟨rfl, rfl, hv⟩)⟩
          | some s =>
            simp only [hq, Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, rfl⟩
            obtain ⟨u, rfl, hu⟩ := ih1.2.2.1 a rfl
            have hstep := InvTransStep.sym_read (h := h) hlt
            rw [hab, hq] at hstep
            refine ⟨[b], CNFDerives.term ht, ?_⟩
            exact invTransRun_singleton_iff.mpr ⟨none, some s, u, [a], [], by simp,
              invTransRun_nil_iff.mpr (Or.inr ⟨rfl, rfl, hu⟩), hstep,
              InvTransRun.refl (some s)⟩
      · rcases hbuf with ⟨⟨A, b⟩, ht, a, j, hsome⟩
        split_ifs at hsome with hab
        · cases hq : invHomAdvance h a (j.val + 1) with
          | none =>
            simp only [hq, Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, rfl⟩
            have hu : homWord h u1 = [] := ih1.1 .eps rfl
            have hstep := InvTransStep.buf_pop (h := h) (a := a) j
            rw [hab, hq] at hstep
            refine ⟨[b], CNFDerives.term ht, ?_⟩
            exact invTransRun_singleton_iff.mpr ⟨some ⟨a, j⟩, none, [], [], u1, rfl,
              InvTransRun.refl _, hstep,
              invTransRun_nil_iff.mpr (Or.inr ⟨rfl, rfl, hu⟩)⟩
          | some s =>
            simp only [hq, Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, rfl⟩
            cases h1
            have hstep := InvTransStep.buf_pop (h := h) (a := a) j
            rw [hab, hq] at hstep
            refine ⟨[b], CNFDerives.term ht, ?_⟩
            exact invTransRun_singleton_iff.mpr ⟨some ⟨a, j⟩, some s, [], [], [], rfl,
              InvTransRun.refl _, hstep, InvTransRun.refl _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X0 hα
      simp only [List.cons.injEq, G73Symb.nonterm.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      cases h2
      simpa using hX
    · intro X0 Y0 hα
      simp only [List.cons.injEq, G73Symb.nonterm.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      exact ⟨u1, u2, rfl, hX, ih2.1 Y0 rfl⟩
    · intro a hα
      simp only [List.cons.injEq, G73Symb.nonterm.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      cases h2 with
      | cons_term hnil =>
        cases hnil
        exact ⟨u1, rfl, hX⟩
    · intro a hα
      simp only [List.cons.injEq, G73Symb.nonterm.injEq] at hα
      rcases hα with ⟨rfl, rfl⟩
      cases h2 with
      | cons_term hrest =>
        have hv : homWord h _ = [] := (invHomCFG_eps_iff h C hasEps _).mp hrest
        exact ⟨u1, _, by simp, hX, hv⟩

/-- Completeness of `invHomCFG` on triple nonterminals. -/
theorem invHomCFG_triple_complete {N T₁ T₂ : Type} [Fintype N] [Fintype T₁] [DecidableEq T₂]
    (h : T₁ → List T₂) (C : CNFGrammar N T₂) (hasEps : Bool)
    {A : N} {v : List T₂} (hc : CNFDerives C A v) :
    ∀ {p q : InvHomState h} {w : List T₁}, InvTransRun h p w v q →
      (invHomCFG h C hasEps).Derives (.triple p A q) w := by
  induction hc with
  | @term A b ht =>
    intro p q w hrun
    obtain ⟨p1, r, w1, w2, w3, rfl, h1, hst, h3⟩ := invTransRun_singleton_iff.mp hrun
    cases hst with
    | @sym_read a hlt =>
      have hp : p = none ∧ homWord h w1 = [] := by
        rcases invTransRun_nil_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, _, hw1⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, hw1⟩
      rcases hp with ⟨rfl, hw1⟩
      have heps1 := (invHomCFG_eps_iff h C hasEps w1).mpr hw1
      cases hq' : invHomAdvance h a 1 with
      | none =>
        rw [hq'] at h3
        have hq : q = none ∧ homWord h w3 = [] := by
          rcases invTransRun_nil_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨_, rfl, hw3⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, hw3⟩
        rcases hq with ⟨rfl, hw3⟩
        have heps3 := (invHomCFG_eps_iff h C hasEps w3).mpr hw3
        have hrule : (.triple none A none, [.nonterm .eps, .term a, .nonterm .eps]) ∈
            (invHomCFG h C hasEps).rules := by
          simp only [invHomCFG, List.mem_append, List.mem_flatMap, List.mem_filterMap,
            Finset.mem_toList, Finset.mem_univ, true_and]
          refine Or.inl (Or.inr ⟨(A, (h a)[0]'hlt), ht, a, ?_⟩)
          simp [hlt, hq']
        have hseq := derivesSeq_append heps1 (DerivesSeq.cons_term (a := a) heps3)
        exact derives_iff.mpr ⟨_, hrule, by simpa [List.append_assoc] using hseq⟩
      | some s =>
        rw [hq'] at h3
        have hq : q = some s ∧ w3 = [] := by
          rcases invTransRun_nil_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨habs, _, _⟩
          · exact ⟨rfl, rfl⟩
          · cases habs
        rcases hq with ⟨rfl, rfl⟩
        have hrule : (.triple none A (some s), [.nonterm .eps, .term a]) ∈
            (invHomCFG h C hasEps).rules := by
          simp only [invHomCFG, List.mem_append, List.mem_flatMap, List.mem_filterMap,
            Finset.mem_toList, Finset.mem_univ, true_and]
          refine Or.inl (Or.inr ⟨(A, (h a)[0]'hlt), ht, a, ?_⟩)
          simp [hlt, hq']
        have hseq := derivesSeq_append heps1 (DerivesSeq.cons_term (a := a) DerivesSeq.nil)
        exact derives_iff.mpr ⟨_, hrule, by simpa using hseq⟩
    | @buf_pop a j =>
      have hp : p = some ⟨a, j⟩ ∧ w1 = [] := by
        rcases invTransRun_nil_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨_, habs, _⟩
        · exact ⟨rfl, rfl⟩
        · cases habs
      rcases hp with ⟨rfl, rfl⟩
      cases hq' : invHomAdvance h a (j.val + 1) with
      | none =>
        rw [hq'] at h3
        have hq : q = none ∧ homWord h w3 = [] := by
          rcases invTransRun_nil_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨_, rfl, hw3⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, hw3⟩
        rcases hq with ⟨rfl, hw3⟩
        have heps3 := (invHomCFG_eps_iff h C hasEps w3).mpr hw3
        have hrule : (.triple (some ⟨a, j⟩) A none, [.nonterm .eps]) ∈
            (invHomCFG h C hasEps).rules := by
          simp only [invHomCFG, List.mem_append, List.mem_flatMap, List.mem_filterMap,
            Finset.mem_toList, Finset.mem_univ, true_and, List.mem_finRange]
          refine Or.inr ⟨(A, (h a)[j]), ht, a, j, ?_⟩
          simp [hq']
        exact derives_iff.mpr ⟨_, hrule, by simpa [G73CFG.Derives] using heps3⟩
      | some s =>
        rw [hq'] at h3
        have hq : q = some s ∧ w3 = [] := by
          rcases invTransRun_nil_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨habs, _, _⟩
          · exact ⟨rfl, rfl⟩
          · cases habs
        rcases hq with ⟨rfl, rfl⟩
        have hrule : (.triple (some ⟨a, j⟩) A (some s), []) ∈
            (invHomCFG h C hasEps).rules := by
          simp only [invHomCFG, List.mem_append, List.mem_flatMap, List.mem_filterMap,
            Finset.mem_toList, Finset.mem_univ, true_and, List.mem_finRange]
          refine Or.inr ⟨(A, (h a)[j]), ht, a, j, ?_⟩
          simp [hq']
        exact derives_iff.mpr ⟨_, hrule, DerivesSeq.nil⟩
  | @bin A B D v1 v2 hb _ _ ih1 ih2 =>
    intro p q w hrun
    obtain ⟨w1, w2, r, rfl, h1, h2⟩ := invTransRun_split hrun
    have hrule : (.triple p A q, [.nonterm (.triple p B r), .nonterm (.triple r D q)]) ∈
        (invHomCFG h C hasEps).rules := by
      simp only [invHomCFG, List.mem_append, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨(A, B, D), hb, p, r, q, rfl⟩))
    exact derives_iff.mpr ⟨_, hrule, derivesSeq_append (ih1 h1) (ih2 h2)⟩

/-- Context-free languages are closed under arbitrary (possibly erasing) inverse homomorphisms. -/
theorem invHom_preserves_cfl {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₂]
    (h : T₁ → List T₂) {L : List T₂ → Prop} (hL : IsCFL L) :
    IsCFL (invHom h L) := by
  classical
  rcases hL with ⟨k, G, hG⟩
  let C := binToCNF (toBinCFG G)
  let hasEps : Bool := decide (G.accepts [])
  let Ginv := invHomCFG h C hasEps
  refine isCFL_congr (L₁ := Ginv.accepts) (fun w => ?_) (isCFL_of_fintype Ginv)
  constructor
  · intro hacc
    have hm := invHomCFG_sound h C hasEps hacc
    rcases hm with ⟨v, hcv, hrun⟩ | ⟨he, hw⟩
    · have hv : homWord h w = v := by
        simpa [invHomRem] using invTransRun_sound hrun
      have hg : G.accepts v := by
        have := (binToCNF_iff (toBinCFG G) (.orig G.start) v).mp hcv
        exact (toBinCFG_iff G G.start v).mp this.1
      rw [invHom, hv]
      exact (hG v).mp hg
    · have hg : G.accepts [] := of_decide_eq_true he
      rw [invHom, hw]
      exact (hG []).mp hg
  · intro hmem
    have hg : G.accepts (homWord h w) := (hG (homWord h w)).mpr hmem
    by_cases hw : homWord h w = []
    · have he : hasEps = true := decide_eq_true (by rwa [← hw])
      have hrule : (InvHomNT.start (N := BinNT (Fin k) G) (h := h),
          [.nonterm .eps]) ∈ Ginv.rules := by
        simp [Ginv, invHomCFG, he]
      exact derives_iff.mpr ⟨_, hrule, (invHomCFG_eps_iff h C hasEps w).mpr hw⟩
    · have hcv : CNFDerives C C.start (homWord h w) := by
        exact (binToCNF_iff (toBinCFG G) (.orig G.start) (homWord h w)).mpr
          ⟨(toBinCFG_iff G G.start _).mpr hg, hw⟩
      have htr := invHomCFG_triple_complete h C hasEps hcv (invTransRun_complete h w)
      have hrule : (InvHomNT.start (N := BinNT (Fin k) G) (h := h),
          [.nonterm (.triple none C.start none)]) ∈ Ginv.rules := by
        simp [Ginv, invHomCFG]
      exact derives_iff.mpr ⟨_, hrule, htr⟩

/-- Maximum output image length `max_{a ∈ T₁} |h(a)|` of a homomorphism over a finite alphabet. -/
def homMaxLen {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) : Nat :=
  (Finset.univ : Finset T₁).sup (fun a => (h a).length)

/-- Every letter image has length at most `homMaxLen h`. -/
theorem length_le_homMaxLen {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) (a : T₁) :
    (h a).length ≤ homMaxLen h :=
  Finset.le_sup (f := fun x => (h x).length) (Finset.mem_univ a)

/-- Word-length blowup bound: `|h(w)| ≤ homMaxLen h · |w|`. -/
theorem homWord_length_le {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) (w : List T₁) :
    (homWord h w).length ≤ homMaxLen h * w.length := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [homWord_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have ha := length_le_homMaxLen h a
    omega

/-- Positive linear expansion factor `c_h = max 1 (homMaxLen h)` for complexity pullbacks. -/
def homScale {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) : Nat :=
  max 1 (homMaxLen h)

/-- `homScale h` is always positive. -/
theorem homScale_pos {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) :
    1 ≤ homScale h :=
  Nat.le_max_left 1 _

/-- Word-length bound with strictly positive scale factor `homScale h`. -/
theorem homWord_length_le_scale {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) (w : List T₁) :
    (homWord h w).length ≤ homScale h * w.length :=
  (homWord_length_le h w).trans (Nat.mul_le_mul_right _ (Nat.le_max_right 1 _))

/-- Predicate asserting that every letter image of `h` is nonempty (`|h(a)| ≥ 1`). -/
def NonErasing {T₁ T₂ : Type} (h : T₁ → List T₂) : Prop :=
  ∀ a : T₁, 0 < (h a).length

/-- Head movement direction on a Turing machine tape. -/
inductive HomDir where
  -- Move one cell left (clamped at position `0`).
  | left
  -- Stay on the current cell.
  | stay
  -- Move one cell right.
  | right
  deriving DecidableEq, Repr

/-- Symbol read from the read-only endmarked input tape (`⊢ w ⊣`). -/
inductive InputSym (T : Type) where
  -- Left endmarker `⊢` at position `0`.
  | leftEnd
  -- Input symbol `w[i]` at position `i + 1`.
  | sym (a : T)
  -- Right endmarker `⊣` at position `|w| + 1`.
  | rightEnd
  deriving DecidableEq, Repr

/-- Read position `pos` of the read-only endmarked input tape holding `w`. -/
def readInput {T : Type} (w : List T) (pos : Nat) : InputSym T :=
  match pos with
  | 0 => .leftEnd
  | i + 1 =>
    match w[i]? with
    | some a => .sym a
    | none => .rightEnd

/-- Apply a head movement direction to a tape position clamped to `[0, bound]`. -/
def moveClamped (bound pos : Nat) : HomDir → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) bound

/-- A concrete off-line read-only-input Turing machine with finite control `Q` and work-tape
    alphabet `Γ`. Read-only input access is separated from the read/write work tape so that
    sublinear (`O(log n)`) work-tape space is genuinely measurable. -/
structure HomTM (T Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Blank work-tape symbol.
  blank : Γ
  -- Halting state predicate (`true` halts execution).
  halt : Q → Bool
  -- Accepting state predicate (inspected upon halting).
  accept : Q → Bool
  -- Transition function `(q, inSym, workSym) ↦ (q', writeSym, inDir, workDir)`.
  delta : Q → InputSym T → Γ → Q × Γ × HomDir × HomDir

/-- Full machine configuration of a `HomTM`: control state, read-only input-head index,
    work-head index, and total work-tape contents `Nat → Γ`. -/
structure HomCfg (Q Γ : Type) where
  -- Current finite-control state.
  state : Q
  -- Current position on the read-only input tape (`0 .. |w| + 1`).
  inPos : Nat
  -- Current position on the read/write work tape.
  workPos : Nat
  -- Current work-tape contents.
  workTape : Nat → Γ

/-- Initial configuration of `M` on any input word. -/
def HomTM.initCfg {T Q Γ : Type} (M : HomTM T Q Γ) : HomCfg Q Γ where
  state := M.start
  inPos := 0
  workPos := 0
  workTape := fun _ => M.blank

/-- Single execution step of `M` on read-only input `w`. Halted states remain fixed. -/
def HomTM.step {T Q Γ : Type} (M : HomTM T Q Γ) (w : List T) (cfg : HomCfg Q Γ) : HomCfg Q Γ :=
  if M.halt cfg.state then cfg
  else
    let (q', writeSym, inDir, workDir) :=
      M.delta cfg.state (readInput w cfg.inPos) (cfg.workTape cfg.workPos)
    { state := q'
      inPos := moveClamped (w.length + 1) cfg.inPos inDir
      workPos := match workDir with
        | .left => cfg.workPos - 1
        | .stay => cfg.workPos
        | .right => cfg.workPos + 1
      workTape := fun i => if i = cfg.workPos then writeSym else cfg.workTape i }

/-- Iterate `M.step w` for `t` steps starting from `M.initCfg`. -/
def HomTM.run {T Q Γ : Type} (M : HomTM T Q Γ) (w : List T) : Nat → HomCfg Q Γ
  | 0 => M.initCfg
  | t + 1 => M.step w (M.run w t)

/-- A concrete `HomTM` decides `L` within time `T(|w|)` and work space `S(|w|)` iff for every
    input `w`, `M` halts within `t ≤ T(|w|)` transitions, visits only work-tape cells
    `≤ S(|w|)` throughout execution (`∀ j ≤ t`), and halts with `M.accept = true ↔ L w`. -/
def HomTM.DecidesWithin {T Q Γ : Type} (M : HomTM T Q Γ)
    (L : List T → Prop) (Tbound Sbound : Nat → Nat) : Prop :=
  ∀ w : List T, ∃ t ≤ Tbound w.length,
    M.halt (M.run w t).state = true ∧
    (∀ j ≤ t, (M.run w j).workPos ≤ Sbound w.length) ∧
    (M.accept (M.run w t).state = true ↔ L w)

/-- Reindex the state type of a `HomTM` along an equivalence `e : Q₁ ≃ Q₂`. -/
def HomTM.reindexState {T Q₁ Q₂ Γ : Type} (e : Q₁ ≃ Q₂) (M : HomTM T Q₁ Γ) : HomTM T Q₂ Γ where
  start := e M.start
  blank := M.blank
  halt q := M.halt (e.symm q)
  accept q := M.accept (e.symm q)
  delta q a g :=
    let (q', g', dIn, dW) := M.delta (e.symm q) a g
    (e q', g', dIn, dW)

/-- Reindexing states commutes with `HomTM.run`. -/
theorem homTM_run_reindexState {T Q₁ Q₂ Γ : Type} (e : Q₁ ≃ Q₂) (M : HomTM T Q₁ Γ)
    (w : List T) (t : Nat) :
    (M.reindexState e).run w t =
      { (M.run w t) with state := e (M.run w t).state } := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [HomTM.run, ih, HomTM.step, HomTM.run, HomTM.step]
    change (if M.halt (e.symm (e (M.run w t).state)) then _ else _) = _
    rw [Equiv.symm_apply_apply]
    split_ifs with hh
    · rfl
    · simp [HomTM.reindexState, Equiv.symm_apply_apply]

/-- Reindexing states preserves `HomTM.DecidesWithin`. -/
theorem homTM_decidesWithin_reindexState {T Q₁ Q₂ Γ : Type} (e : Q₁ ≃ Q₂) {M : HomTM T Q₁ Γ}
    {L : List T → Prop} {Tbound Sbound : Nat → Nat}
    (hM : M.DecidesWithin L Tbound Sbound) :
    (M.reindexState e).DecidesWithin L Tbound Sbound := by
  intro w
  obtain ⟨t, ht, hhalt, hsp, hacc⟩ := hM w
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [homTM_run_reindexState]
    simpa [HomTM.reindexState] using hhalt
  · intro j hj
    rw [homTM_run_reindexState]
    exact hsp j hj
  · rw [homTM_run_reindexState]
    simpa [HomTM.reindexState] using hacc

/-- Machine-grounded complexity class `DTIME_SPACE(Tbound, Sbound)` on concrete off-line
    read-only-input Turing machines `HomTM` with finite control `Fin q` and work alphabet `Fin g`. -/
def InTMTimeSpace {T : Type} (L : List T → Prop) (Tbound Sbound : Nat → Nat) : Prop :=
  ∃ (q g : Nat) (M : HomTM T (Fin q) (Fin g)), M.DecidesWithin L Tbound Sbound

/-- Machine-grounded polynomial time (`P`) on concrete off-line Turing machines. -/
def InTMPolyTime {T : Type} (L : List T → Prop) : Prop :=
  ∃ (k C : Nat), InTMTimeSpace L (fun n => C * (n + 1) ^ k) (fun n => C * (n + 1) ^ k)

/-- Machine-grounded deterministic logarithmic space (`L`) on concrete off-line Turing machines. -/
def InTMLogSpace {T : Type} (L : List T → Prop) : Prop :=
  ∃ (C : Nat), InTMTimeSpace L
    (fun n => (n + 2) ^ (C + 1)) (fun n => C * Nat.log 2 (n + 2) + C)

/-- Machine-grounded deterministic linear time (`O(n)`) on concrete off-line Turing machines. -/
def InTMLinearTime {T : Type} (L : List T → Prop) : Prop :=
  ∃ (C : Nat), InTMTimeSpace L (fun n => C * (n + 1)) (fun n => C * (n + 1))

/-- Finite-control virtual-offset tag for `invHomTM`: `some j` denotes offset `j` inside `h a`,
    while `none` denotes the last symbol `(h a).length - 1` (entered when stepping left into a
    previous input block). -/
abbrev HomOff {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) :=
  Option (Fin (homScale h))

/-- Effective offset inside `h a` decoded from a finite-control tag `off`. -/
def effOff {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) (a : T₁) : HomOff h → Nat
  | some j => j.val
  | none => (h a).length - 1

/-- Virtual input symbol of `homWord h w` seen by `M` when the real head reads `inSym` with
    finite-control offset `off`. -/
def virtualSym {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂)
    (inSym : InputSym T₁) (off : HomOff h) : InputSym T₂ :=
  match inSym with
  | .leftEnd => .leftEnd
  | .rightEnd => .rightEnd
  | .sym a =>
    match (h a)[effOff h a off]? with
    | some b => .sym b
    | none => .rightEnd

/-- Real input-head direction and next finite-control offset implementing a virtual move `dIn`
    on `homWord h w` in a single transition. -/
def advanceVirtualHead {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂)
    (inSym : InputSym T₁) (off : HomOff h) (dIn : HomDir) : HomDir × HomOff h :=
  let zeroOff : HomOff h := some ⟨0, homScale_pos h⟩
  match dIn with
  | .stay => (.stay, off)
  | .right =>
    match inSym with
    | .leftEnd => (.right, zeroOff)
    | .rightEnd => (.stay, zeroOff)
    | .sym a =>
      let k := effOff h a off
      if hk : k + 1 < (h a).length then
        have hlt : k + 1 < homScale h :=
          lt_of_lt_of_le hk ((length_le_homMaxLen h a).trans (Nat.le_max_right 1 _))
        (.stay, some ⟨k + 1, hlt⟩)
      else
        (.right, zeroOff)
  | .left =>
    match inSym with
    | .leftEnd => (.stay, zeroOff)
    | .rightEnd => (.left, none)
    | .sym a =>
      let k := effOff h a off
      if _hk : 0 < k then
        if hk' : k - 1 < homScale h then
          (.stay, some ⟨k - 1, hk'⟩)
        else
          (.stay, zeroOff)
      else
        (.left, none)

/-- Concrete lockstep inverse-homomorphism Turing machine `invHomTM h M`: embeds the virtual
    input offset `HomOff h` into finite control (`Q × HomOff h`) and simulates `M` on
    `homWord h w` with exact 1-step-per-step time and identical work-tape usage. -/
def invHomTM {T₁ T₂ Q Γ : Type} [Fintype T₁] (h : T₁ → List T₂) (M : HomTM T₂ Q Γ) :
    HomTM T₁ (Q × HomOff h) Γ where
  start := (M.start, some ⟨0, homScale_pos h⟩)
  blank := M.blank
  halt s := M.halt s.1
  accept s := M.accept s.1
  delta s inSym g :=
    let (q', g', dIn, dW) := M.delta s.1 (virtualSym h inSym s.2) g
    let (realDir, off') := advanceVirtualHead h inSym s.2 dIn
    ((q', off'), g', realDir, dW)

/-- Virtual input-tape coordinate corresponding to real head `(inPos, off)`. -/
def virtPos {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) (w : List T₁)
    (inPos : Nat) (off : HomOff h) : Nat :=
  match inPos with
  | 0 => 0
  | i + 1 =>
    if hi : i < w.length then
      (homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off
    else
      (homWord h w).length + 1

/-- Invariant asserting that `(inPos, off)` is a valid virtual-head encoding for `w`. -/
def ValidVirtHead {T₁ T₂ : Type} [Fintype T₁] (h : T₁ → List T₂) (w : List T₁)
    (inPos : Nat) (off : HomOff h) : Prop :=
  inPos ≤ w.length + 1 ∧
  ∀ (i : Nat) (hi : i < w.length), inPos = i + 1 → effOff h (w[i]'hi) off < (h (w[i]'hi)).length

/-- Helper: `homWord h (w.take (i + 1))` splits as `homWord h (w.take i) ++ h w[i]`. -/
private theorem homWord_take_succ {T₁ T₂ : Type} (h : T₁ → List T₂)
    (w : List T₁) {i : Nat} (hi : i < w.length) :
    homWord h (w.take (i + 1)) = homWord h (w.take i) ++ h (w[i]'hi) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, homWord_append]
  simp [homWord]

/-- Helper: `homWord h w` decomposes around index `i < w.length`. -/
private theorem homWord_split_at {T₁ T₂ : Type} (h : T₁ → List T₂)
    (w : List T₁) {i : Nat} (hi : i < w.length) :
    homWord h w = homWord h (w.take i) ++ h (w[i]'hi) ++ homWord h (w.drop (i + 1)) := by
  have hw : w = w.take i ++ (w[i]'hi :: w.drop (i + 1)) := by
    have h1 := List.take_append_drop i w
    have h2 : w.drop i = (w[i]'hi) :: w.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1.symm
  conv_lhs => rw [hw]
  simp only [homWord, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Helper: `virtPos` agrees with `virtualSym` on every valid head configuration. -/
private theorem readInput_virtPos {T₁ T₂ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (w : List T₁) {inPos : Nat} {off : HomOff h} (hv : ValidVirtHead h w inPos off) :
    readInput (homWord h w) (virtPos h w inPos off) =
      virtualSym h (readInput w inPos) off := by
  cases inPos with
  | zero => rfl
  | succ i =>
    by_cases hi : i < w.length
    · have hk : effOff h (w[i]'hi) off < (h (w[i]'hi)).length := hv.2 i hi rfl
      have hsplit := homWord_split_at h w hi
      have hidx : (homWord h w)[(homWord h (w.take i)).length + effOff h (w[i]'hi) off]? =
          some ((h (w[i]'hi))[effOff h (w[i]'hi) off]'hk) := by
        rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      simp only [virtPos, hi, dite_true, readInput, List.getElem?_eq_getElem hi, virtualSym]
      have hadd : (homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off =
          ((homWord h (w.take i)).length + effOff h (w[i]'hi) off) + 1 := by omega
      rw [hadd]
      simp [hidx, List.getElem?_eq_getElem hk]
    · simp only [virtPos, hi, dite_false, readInput, List.getElem?_eq_none (Nat.le_of_not_lt hi),
        virtualSym]
      simp

/-- Helper: moving the real head by `advanceVirtualHead` moves `virtPos` by `moveClamped`. -/
private theorem advanceVirtualHead_spec {T₁ T₂ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) (w : List T₁) {inPos : Nat} {off : HomOff h}
    (hv : ValidVirtHead h w inPos off) (dIn : HomDir) :
    let (realDir, off') := advanceVirtualHead h (readInput w inPos) off dIn
    let inPos' := moveClamped (w.length + 1) inPos realDir
    ValidVirtHead h w inPos' off' ∧
    virtPos h w inPos' off' = moveClamped ((homWord h w).length + 1) (virtPos h w inPos off) dIn := by
  have hle : inPos ≤ w.length + 1 := hv.1
  cases dIn with
  | stay =>
    simp [advanceVirtualHead, moveClamped, hv]
  | right =>
    cases inPos with
    | zero =>
      simp only [readInput, advanceVirtualHead, moveClamped, virtPos]
      cases hw : w with
      | nil =>
        simp [homWord, ValidVirtHead]
      | cons a rest =>
        have hpos : 0 < (h a).length := hne a
        have hmin1 : min 1 (rest.length + 2) = 1 := by omega
        have hlen_pos : 0 < (homWord h (a :: rest)).length := by
          simp only [homWord_cons, List.length_append]; omega
        have hmin2 : min 1 ((homWord h (a :: rest)).length + 1) = 1 := by omega
        simp only [List.length_cons, hmin1, hmin2]
        refine ⟨⟨by omega, fun i hi h0 => ?_⟩, ?_⟩
        · have hi0 : i = 0 := by omega
          subst hi0
          simpa [effOff] using hpos
        · simp [effOff, homWord]
    | succ i =>
      by_cases hi : i < w.length
      · have hk : effOff h (w[i]'hi) off < (h (w[i]'hi)).length := hv.2 i hi rfl
        have hsp := congrArg List.length (homWord_split_at h w hi)
        simp only [List.length_append] at hsp
        simp only [readInput, List.getElem?_eq_getElem hi, advanceVirtualHead, virtPos, hi, dite_true]
        split_ifs with hnext
        · simp only [moveClamped]
          refine ⟨⟨by omega, fun i' hi' heq => ?_⟩, ?_⟩
          · have : i' = i := by omega
            subst this
            simpa [effOff] using hnext
          · have hmin : min ((homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off + 1)
                ((homWord h w).length + 1) =
                (homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off + 1 := by omega
            simp only [effOff, hi, dite_true] at hmin ⊢
            omega
        · have hkeq : effOff h (w[i]'hi) off + 1 = (h (w[i]'hi)).length := by omega
          have hmin_in : min (i + 1 + 1) (w.length + 1) = i + 2 := by omega
          have hmin_v : min ((homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off + 1)
              ((homWord h w).length + 1) =
              (homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off + 1 := by omega
          simp only [moveClamped, hmin_in, hmin_v]
          have htake := congrArg List.length (homWord_take_succ h w hi)
          simp only [List.length_append] at htake
          by_cases hi1 : i + 1 < w.length
          · have hpos1 : 0 < (h (w[i + 1]'hi1)).length := hne _
            refine ⟨⟨by omega, fun i' hi' heq => ?_⟩, ?_⟩
            · have : i' = i + 1 := by omega
              subst this
              simpa [effOff] using hpos1
            · simp only [hi1, dite_true]
              change (homWord h (w.take (i + 1))).length + 1 + 0 =
                (homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off + 1
              omega
          · have hi_last : i + 1 = w.length := by omega
            have htake_all : w.take (i + 1) = w := by rw [hi_last, List.take_length]
            rw [htake_all] at htake
            refine ⟨⟨by omega, fun i' hi' heq => by omega⟩, ?_⟩
            simp only [hi1, dite_false]
            omega
      · have hi_eq : i = w.length := by omega
        subst hi_eq
        simp only [readInput, List.getElem?_eq_none (le_refl _), advanceVirtualHead, moveClamped,
          virtPos, lt_irrefl, dite_false]
        refine ⟨⟨le_refl _, fun i' hi' heq => by omega⟩, ?_⟩
        omega
  | left =>
    cases inPos with
    | zero =>
      simp [readInput, advanceVirtualHead, moveClamped, virtPos, ValidVirtHead]
    | succ i =>
      by_cases hi : i < w.length
      · have hk : effOff h (w[i]'hi) off < (h (w[i]'hi)).length := hv.2 i hi rfl
        have hk_scale : effOff h (w[i]'hi) off < homScale h :=
          lt_of_lt_of_le hk ((length_le_homMaxLen h _).trans (Nat.le_max_right 1 _))
        simp only [readInput, List.getElem?_eq_getElem hi, advanceVirtualHead, virtPos, hi, dite_true]
        split_ifs with hpos hsc
        · simp only [moveClamped]
          refine ⟨⟨by omega, fun i' hi' heq => ?_⟩, ?_⟩
          · have hi_eq' : i' = i := by omega
            subst hi_eq'
            change effOff h (w[i']'hi') off - 1 < (h (w[i']'hi')).length
            omega
          · simp only [hi, dite_true]
            change (homWord h (w.take i)).length + 1 + (effOff h (w[i]'hi) off - 1) =
              (homWord h (w.take i)).length + 1 + effOff h (w[i]'hi) off - 1
            omega
        · omega
        · have hk0 : effOff h (w[i]'hi) off = 0 := by omega
          simp only [moveClamped, Nat.add_sub_cancel]
          cases i with
          | zero =>
            refine ⟨⟨Nat.zero_le _, fun _ _ heq => by cases heq⟩, ?_⟩
            simp [hk0, homWord]
          | succ i' =>
            have hi' : i' < w.length := by omega
            have hpos' : 0 < (h (w[i']'hi')).length := hne _
            have htake := congrArg List.length (homWord_take_succ h w hi')
            simp only [List.length_append] at htake
            refine ⟨⟨by omega, fun j hj heq => ?_⟩, ?_⟩
            · have hjeq : j = i' := by omega
              subst hjeq
              change (h (w[j]'hj)).length - 1 < (h (w[j]'hj)).length
              omega
            · simp only [hi', dite_true]
              change (homWord h (w.take i')).length + 1 + ((h (w[i']'hi')).length - 1) =
                (homWord h (w.take (i' + 1))).length + 1 + effOff h (w[i' + 1]'hi) off - 1
              omega
      · have hi_eq : i = w.length := by omega
        subst hi_eq
        simp only [readInput, List.getElem?_eq_none (le_refl _), advanceVirtualHead, moveClamped,
          virtPos, lt_irrefl, dite_false, Nat.add_sub_cancel]
        by_cases hw0 : w.length = 0
        · have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hw0
          subst hw_nil
          simp [homWord, ValidVirtHead]
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hw0
          have hm : m < w.length := by omega
          have hposm : 0 < (h (w[m]'hm)).length := hne _
          have htake := congrArg List.length (homWord_take_succ h w hm)
          have htake_all : w.take (m + 1) = w := by
            rw [show m + 1 = w.length from hm_eq.symm, List.take_length]
          rw [htake_all, List.length_append] at htake
          refine ⟨⟨by omega, fun j hj heq => ?_⟩, ?_⟩
          · have hjm : j = m := by omega
            subst hjm
            change (h (w[j]'hj)).length - 1 < (h (w[j]'hj)).length
            omega
          · have hv_end : virtPos h w (m + 1) none = (homWord h w).length := by
              simp only [virtPos, hm, dite_true, effOff]
              omega
            have hv_len : virtPos h w w.length none = (homWord h w).length := by
              rw [hm_eq]; exact hv_end
            change virtPos h w w.length none = (homWord h w).length
            exact hv_len

/-- Lockstep simulation theorem: at every step `t`, `(invHomTM h M).run w t` has the exact same
    control state, virtual input position, work-head position, and work-tape contents as
    `M.run (homWord h w) t`. -/
theorem invHomTM_run_sim {T₁ T₂ Q Γ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) (M : HomTM T₂ Q Γ) (w : List T₁) (t : Nat) :
    let c := (invHomTM h M).run w t
    let cm := M.run (homWord h w) t
    ValidVirtHead h w c.inPos c.state.2 ∧
    c.state.1 = cm.state ∧
    virtPos h w c.inPos c.state.2 = cm.inPos ∧
    c.workPos = cm.workPos ∧
    c.workTape = cm.workTape := by
  induction t with
  | zero =>
    refine ⟨⟨Nat.zero_le _, fun _ _ heq => by cases heq⟩, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    set c := (invHomTM h M).run w t
    set cm := M.run (homWord h w) t
    rcases ih with ⟨hval, hst, hpos, hwp, hwt⟩
    change ValidVirtHead h w ((invHomTM h M).step w c).inPos ((invHomTM h M).step w c).state.2 ∧
      ((invHomTM h M).step w c).state.1 = (M.step (homWord h w) cm).state ∧
      virtPos h w ((invHomTM h M).step w c).inPos ((invHomTM h M).step w c).state.2 =
        (M.step (homWord h w) cm).inPos ∧
      ((invHomTM h M).step w c).workPos = (M.step (homWord h w) cm).workPos ∧
      ((invHomTM h M).step w c).workTape = (M.step (homWord h w) cm).workTape
    simp only [HomTM.step, invHomTM, hst]
    by_cases hhalt : M.halt cm.state = true
    · simp only [hhalt, ite_true]
      exact ⟨hval, hst, hpos, hwp, hwt⟩
    · simp only [hhalt, Bool.false_eq_true, ite_false]
      have hread := readInput_virtPos w hval
      rw [hpos] at hread
      rw [← hread, hwp, hwt]
      have hadv := advanceVirtualHead_spec hne w hval
        (M.delta cm.state (readInput (homWord h w) cm.inPos) (cm.workTape cm.workPos)).2.2.1
      rw [hpos] at hadv
      exact ⟨hadv.1, rfl, hadv.2, rfl, rfl⟩

/-- Exact time-and-space pullback on concrete off-line Turing machines: `invHomTM h M` decides
    `invHom h L` in time `T(homScale h · n)` and work space `S(homScale h · n)` with ZERO
    asymptotic overhead beyond the constant input-length factor `homScale h`. -/
theorem invHomTM_decidesWithin {T₁ T₂ Q Γ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) {M : HomTM T₂ Q Γ} {L : List T₂ → Prop} {Tbound Sbound : Nat → Nat}
    (hT : Monotone Tbound) (hS : Monotone Sbound)
    (hM : M.DecidesWithin L Tbound Sbound) :
    (invHomTM h M).DecidesWithin (invHom h L)
      (fun n => Tbound (homScale h * n))
      (fun n => Sbound (homScale h * n)) := by
  intro w
  obtain ⟨t, ht, hhalt, hsp, hacc⟩ := hM (homWord h w)
  have hlen := homWord_length_le_scale h w
  have hsim := invHomTM_run_sim hne M w t
  refine ⟨t, ht.trans (hT hlen), ?_, ?_, ?_⟩
  · change M.halt ((invHomTM h M).run w t).state.1 = true
    rw [hsim.2.1]
    exact hhalt
  · intro j hj
    have hj_sim := invHomTM_run_sim hne M w j
    rw [hj_sim.2.2.2.1]
    exact (hsp j hj).trans (hS hlen)
  · change M.accept ((invHomTM h M).run w t).state.1 = true ↔ L (homWord h w)
    rw [hsim.2.1]
    exact hacc

/-- Machine-grounded inverse-homomorphism preservation of `InTMTimeSpace` up to the constant
    input-length scaling factor `homScale h = max 1 (max_{a ∈ T₁} |h(a)|)`. -/
theorem invHom_preserves_time_space {T₁ T₂ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) {L : List T₂ → Prop} {Tbound Sbound : Nat → Nat}
    (hT : Monotone Tbound) (hS : Monotone Sbound)
    (hL : InTMTimeSpace L Tbound Sbound) :
    InTMTimeSpace (invHom h L)
      (fun n => Tbound (homScale h * n))
      (fun n => Sbound (homScale h * n)) := by
  rcases hL with ⟨q, g, M, hM⟩
  let Q' := Fin q × HomOff h
  let e : Q' ≃ Fin (Fintype.card Q') := Fintype.equivFin Q'
  exact ⟨Fintype.card Q', g, (invHomTM h M).reindexState e,
    homTM_decidesWithin_reindexState e (invHomTM_decidesWithin hne hT hS hM)⟩

/-- Helper monotonicity bound for `(c * n + 1)^k ≤ c^k * (n + 1)^k`. -/
theorem mul_add_one_pow_le (c n k : Nat) (hc : 1 ≤ c) :
    (c * n + 1) ^ k ≤ c ^ k * (n + 1) ^ k := by
  have hbase : c * n + 1 ≤ c * (n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left hc (c * n)
  calc
    (c * n + 1) ^ k ≤ (c * (n + 1)) ^ k := Nat.pow_le_pow_left hbase k
    _ = c ^ k * (n + 1) ^ k := Nat.mul_pow c (n + 1) k

/-- Helper logarithmic scaling bound: `Nat.log 2 (c * n + 2) ≤ Nat.log 2 (n + 2) + Nat.log 2 c + 1`. -/
theorem log2_mul_add_two_le (c n : Nat) (hc : 1 ≤ c) :
    Nat.log 2 (c * n + 2) ≤ Nat.log 2 (n + 2) + Nat.log 2 c + 1 := by
  have h1 : c * n + 2 ≤ c * (n + 2) := by
    rw [Nat.mul_add]
    have : 2 ≤ c * 2 := Nat.le_mul_of_pos_left 2 (by omega)
    omega
  have h2 : c * (n + 2) < 2 ^ (Nat.log 2 (n + 2) + Nat.log 2 c + 2) := by
    have ha : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    have hb : c < 2 ^ (Nat.log 2 c + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) c
    calc
      c * (n + 2) < 2 ^ (Nat.log 2 c + 1) * 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hb ha
      _ = 2 ^ (Nat.log 2 c + 1 + (Nat.log 2 (n + 2) + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log 2 (n + 2) + Nat.log 2 c + 2) := by ring_nf
  have h3 : Nat.log 2 (c * n + 2) < Nat.log 2 (n + 2) + Nat.log 2 c + 2 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (lt_of_le_of_lt h1 h2)
  omega

/-- Monotonicity of `InTMTimeSpace` in its time and space bounds. -/
theorem inTMTimeSpace_mono {T : Type} {L : List T → Prop} {T1 T2 S1 S2 : Nat → Nat}
    (hT : ∀ n, T1 n ≤ T2 n) (hS : ∀ n, S1 n ≤ S2 n)
    (h : InTMTimeSpace L T1 S1) : InTMTimeSpace L T2 S2 := by
  rcases h with ⟨q, g, M, hM⟩
  refine ⟨q, g, M, fun w => ?_⟩
  obtain ⟨t, ht, hhalt, hsp, hacc⟩ := hM w
  exact ⟨t, ht.trans (hT w.length), hhalt, fun j hj => (hsp j hj).trans (hS w.length), hacc⟩

/-- Non-erasing inverse homomorphisms preserve machine-grounded polynomial time (`P`). -/
theorem invHom_preserves_tmPolyTime {T₁ T₂ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) {L : List T₂ → Prop} (hP : InTMPolyTime L) :
    InTMPolyTime (invHom h L) := by
  rcases hP with ⟨k, C, hTM⟩
  let c := homScale h
  have hc : 1 ≤ c := homScale_pos h
  have hmono : Monotone (fun n => C * (n + 1) ^ k) := fun a b hab =>
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) k)
  have hpull := invHom_preserves_time_space hne hmono hmono hTM
  refine ⟨k, C * c ^ k, inTMTimeSpace_mono (fun n => ?_) (fun n => ?_) hpull⟩
  · calc
      C * (c * n + 1) ^ k ≤ C * (c ^ k * (n + 1) ^ k) :=
        Nat.mul_le_mul_left C (mul_add_one_pow_le c n k hc)
      _ = C * c ^ k * (n + 1) ^ k := (Nat.mul_assoc _ _ _).symm
  · calc
      C * (c * n + 1) ^ k ≤ C * (c ^ k * (n + 1) ^ k) :=
        Nat.mul_le_mul_left C (mul_add_one_pow_le c n k hc)
      _ = C * c ^ k * (n + 1) ^ k := (Nat.mul_assoc _ _ _).symm

/-- Non-erasing inverse homomorphisms preserve machine-grounded logarithmic space (`L`). -/
theorem invHom_preserves_tmLogSpace {T₁ T₂ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) {L : List T₂ → Prop} (hL : InTMLogSpace L) :
    InTMLogSpace (invHom h L) := by
  rcases hL with ⟨C, hTM⟩
  let c := homScale h
  have hc : 1 ≤ c := homScale_pos h
  have hmonoT : Monotone (fun n => (n + 2) ^ (C + 1)) := fun a b hab =>
    Nat.pow_le_pow_left (Nat.add_le_add_right hab 2) (C + 1)
  have hmonoS : Monotone (fun n => C * Nat.log 2 (n + 2) + C) := fun a b hab =>
    Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.log_mono_right (Nat.add_le_add_right hab 2))) C
  have hpull := invHom_preserves_time_space hne hmonoT hmonoS hTM
  let C' := max (C * (Nat.log 2 c + 2)) ((c + 1) * (C + 1))
  refine ⟨C', inTMTimeSpace_mono (fun n => ?_) (fun n => ?_) hpull⟩
  · have hbase : c * n + 2 ≤ c * (n + 2) := by
      rw [Nat.mul_add]
      have : 2 ≤ c * 2 := Nat.le_mul_of_pos_left 2 (by omega)
      omega
    have hc_le : c ≤ (n + 2) ^ c :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) c)
    calc
      (c * n + 2) ^ (C + 1) ≤ (c * (n + 2)) ^ (C + 1) := Nat.pow_le_pow_left hbase (C + 1)
      _ ≤ ((n + 2) ^ c * (n + 2)) ^ (C + 1) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc_le) (C + 1)
      _ = ((n + 2) ^ (c + 1)) ^ (C + 1) := by rw [← Nat.pow_succ]
      _ = (n + 2) ^ ((c + 1) * (C + 1)) := (Nat.pow_mul _ _ _).symm
      _ ≤ (n + 2) ^ (C' + 1) :=
        Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
  · have hlog := log2_mul_add_two_le c n hc
    have hC1 : C ≤ C' := by
      have : C ≤ (c + 1) * (C + 1) :=
        le_trans (Nat.le_succ C) (Nat.le_mul_of_pos_left _ (by omega))
      exact this.trans (Nat.le_max_right _ _)
    have hC2 : C * (Nat.log 2 c + 2) ≤ C' := Nat.le_max_left _ _
    have hmul : C * Nat.log 2 (c * n + 2) ≤ C * Nat.log 2 (n + 2) + C * (Nat.log 2 c + 1) := by
      simpa [Nat.mul_add, Nat.add_assoc] using Nat.mul_le_mul_left C hlog
    calc
      C * Nat.log 2 (c * n + 2) + C
          ≤ C * Nat.log 2 (n + 2) + C * (Nat.log 2 c + 1) + C := Nat.add_le_add_right hmul C
      _ = C * Nat.log 2 (n + 2) + C * (Nat.log 2 c + 2) := by ring
      _ ≤ C' * Nat.log 2 (n + 2) + C' :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hC1) hC2

/-- Non-erasing inverse homomorphisms preserve machine-grounded deterministic linear time (`O(n)`). -/
theorem invHom_preserves_tmLinearTime {T₁ T₂ : Type} [Fintype T₁] {h : T₁ → List T₂}
    (hne : NonErasing h) {L : List T₂ → Prop} (hLin : InTMLinearTime L) :
    InTMLinearTime (invHom h L) := by
  rcases hLin with ⟨C, hTM⟩
  let c := homScale h
  have hc : 1 ≤ c := homScale_pos h
  have hmono : Monotone (fun n => C * (n + 1)) := fun a b hab =>
    Nat.mul_le_mul_left C (Nat.add_le_add_right hab 1)
  have hpull := invHom_preserves_time_space hne hmono hmono hTM
  have hbound : ∀ n, C * (c * n + 1) ≤ C * c * (n + 1) := fun n => by
    have h1 : c * n + 1 ≤ c * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    calc
      C * (c * n + 1) ≤ C * (c * (n + 1)) := Nat.mul_le_mul_left C h1
      _ = C * c * (n + 1) := (Nat.mul_assoc _ _ _).symm
  exact ⟨C * c, inTMTimeSpace_mono hbound hbound hpull⟩

/-- Concrete fan-in-2 Boolean circuit over `n` input wires (tree/formula representation with
    genuine recursive evaluation, depth, and gate count). -/
inductive BoolCircuit (n : Nat) where
  -- Constant Boolean gate (`false` or `true`).
  | const (b : Bool)
  -- Input wire `i : Fin n`.
  | input (i : Fin n)
  -- Unary negation gate.
  | not (c : BoolCircuit n)
  -- Binary conjunction gate.
  | and (c₁ c₂ : BoolCircuit n)
  -- Binary disjunction gate.
  | or (c₁ c₂ : BoolCircuit n)

/-- Evaluate a `BoolCircuit n` on an `n`-bit input assignment. -/
def BoolCircuit.eval {n : Nat} : BoolCircuit n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .input i, x => x i
  | .not c, x => !c.eval x
  | .and c₁ c₂, x => c₁.eval x && c₂.eval x
  | .or c₁ c₂, x => c₁.eval x || c₂.eval x

/-- Genuine circuit depth (longest root-to-leaf path). -/
def BoolCircuit.depth {n : Nat} : BoolCircuit n → Nat
  | .const _ => 0
  | .input _ => 0
  | .not c => c.depth + 1
  | .and c₁ c₂ => max c₁.depth c₂.depth + 1
  | .or c₁ c₂ => max c₁.depth c₂.depth + 1

/-- Genuine circuit gate count. -/
def BoolCircuit.size {n : Nat} : BoolCircuit n → Nat
  | .const _ => 1
  | .input _ => 1
  | .not c => c.size + 1
  | .and c₁ c₂ => c₁.size + c₂.size + 1
  | .or c₁ c₂ => c₁.size + c₂.size + 1

/-- Concrete circuit-grounded `NC` for binary languages `L : List Bool → Prop`: there exists a
    family of actual `BoolCircuit n` circuits whose evaluations decide `L` on every `n`-bit word
    within polylogarithmic depth `≤ C · (log₂(n + 2))^d + C` and polynomial size
    `≤ C · (n + 1)^k + C`. -/
def InCircuitNC (L : List Bool → Prop) : Prop :=
  ∃ (d k C : Nat) (F : ∀ n : Nat, BoolCircuit n),
    (∀ w : List Bool, (F w.length).eval (fun i => w[i]) = true ↔ L w) ∧
    (∀ n : Nat, (F n).depth ≤ C * (Nat.log 2 (n + 2)) ^ d + C) ∧
    (∀ n : Nat, (F n).size ≤ C * (n + 1) ^ k + C)

/-- A 1-input Boolean circuit implementing the single bit function `b ↦ if b then tVal else fVal`
    on wire `i : Fin n` (depth `≤ 1`, size `≤ 2`). -/
def bitLookupCircuit {n : Nat} (i : Fin n) (fVal tVal : Bool) : BoolCircuit n :=
  match fVal, tVal with
  | false, false => .const false
  | true,  true  => .const true
  | false, true  => .input i
  | true,  false => .not (.input i)

/-- Correctness of `bitLookupCircuit`. -/
theorem bitLookupCircuit_eval {n : Nat} (i : Fin n) (fVal tVal : Bool) (x : Fin n → Bool) :
    (bitLookupCircuit i fVal tVal).eval x = if x i then tVal else fVal := by
  cases fVal <;> cases tVal <;> cases hxi : x i <;> simp [bitLookupCircuit, BoolCircuit.eval, hxi]

/-- `bitLookupCircuit` has depth at most 1. -/
theorem bitLookupCircuit_depth_le {n : Nat} (i : Fin n) (fVal tVal : Bool) :
    (bitLookupCircuit i fVal tVal).depth ≤ 1 := by
  cases fVal <;> cases tVal <;> simp [bitLookupCircuit, BoolCircuit.depth]

/-- `bitLookupCircuit` has size at most 2. -/
theorem bitLookupCircuit_size_le {n : Nat} (i : Fin n) (fVal tVal : Bool) :
    (bitLookupCircuit i fVal tVal).size ≤ 2 := by
  cases fVal <;> cases tVal <;> simp [bitLookupCircuit, BoolCircuit.size]

/-- Substitute every input wire `j : Fin m` of `C` with a subcircuit `sub j : BoolCircuit n`. -/
def BoolCircuit.subst {m n : Nat} (sub : Fin m → BoolCircuit n) : BoolCircuit m → BoolCircuit n
  | .const b => .const b
  | .input j => sub j
  | .not c => .not (c.subst sub)
  | .and c₁ c₂ => .and (c₁.subst sub) (c₂.subst sub)
  | .or c₁ c₂ => .or (c₁.subst sub) (c₂.subst sub)

/-- Evaluation of `C.subst sub` composes `C.eval` with `sub`. -/
theorem boolCircuit_subst_eval {m n : Nat} (sub : Fin m → BoolCircuit n)
    (C : BoolCircuit m) (x : Fin n → Bool) :
    (C.subst sub).eval x = C.eval (fun j => (sub j).eval x) := by
  induction C with
  | const _ => rfl
  | input _ => rfl
  | not _ ih => simp [BoolCircuit.subst, BoolCircuit.eval, ih]
  | and _ _ ih1 ih2 => simp [BoolCircuit.subst, BoolCircuit.eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [BoolCircuit.subst, BoolCircuit.eval, ih1, ih2]

/-- Depth bound for circuit substitution: at most `C.depth + maxDepth`. -/
theorem boolCircuit_subst_depth_le {m n : Nat} (sub : Fin m → BoolCircuit n)
    (C : BoolCircuit m) (D : Nat) (hD : ∀ j, (sub j).depth ≤ D) :
    (C.subst sub).depth ≤ C.depth + D := by
  induction C with
  | const _ => simp [BoolCircuit.subst, BoolCircuit.depth]
  | input j => simpa [BoolCircuit.subst, BoolCircuit.depth] using hD j
  | not _ ih => simp only [BoolCircuit.subst, BoolCircuit.depth]; omega
  | and _ _ ih1 ih2 => simp only [BoolCircuit.subst, BoolCircuit.depth]; omega
  | or _ _ ih1 ih2 => simp only [BoolCircuit.subst, BoolCircuit.depth]; omega

/-- Size bound for circuit substitution: at most `S * C.size` when `1 ≤ S`. -/
theorem boolCircuit_subst_size_le {m n : Nat} (sub : Fin m → BoolCircuit n)
    (C : BoolCircuit m) (S : Nat) (hS1 : 1 ≤ S) (hS : ∀ j, (sub j).size ≤ S) :
    (C.subst sub).size ≤ S * C.size := by
  induction C with
  | const _ => simp [BoolCircuit.subst, BoolCircuit.size, hS1]
  | input j => simpa [BoolCircuit.subst, BoolCircuit.size] using hS j
  | not c ih =>
    simp only [BoolCircuit.subst, BoolCircuit.size, Nat.mul_add, Nat.mul_one]
    omega
  | and c₁ c₂ ih1 ih2 =>
    simp only [BoolCircuit.subst, BoolCircuit.size, Nat.mul_add, Nat.mul_one]
    omega
  | or c₁ c₂ ih1 ih2 =>
    simp only [BoolCircuit.subst, BoolCircuit.size, Nat.mul_add, Nat.mul_one]
    omega

/-- Exact length of `homWord h w` when every letter image has fixed width `c`. -/
theorem homWord_length_fixed {T₁ T₂ : Type} {h : T₁ → List T₂} {c : Nat}
    (hc : ∀ a, (h a).length = c) (w : List T₁) :
    (homWord h w).length = c * w.length := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [homWord_cons, List.length_append, hc a, ih, List.length_cons, Nat.mul_succ]
    omega

/-- Indexing into `homWord h w` for a fixed-width homomorphism `∀ a, |h(a)| = c` (`0 < c`). -/
theorem homWord_getElem_fixed {T₁ T₂ : Type} {h : T₁ → List T₂} {c : Nat}
    (hpos : 0 < c) (hc : ∀ a, (h a).length = c) (w : List T₁)
    (j : Nat) (hj : j < c * w.length) :
    (homWord h w)[j]'(by rw [homWord_length_fixed hc w]; exact hj) =
      (h (w[j / c]'(Nat.div_lt_of_lt_mul hj)))[j % c]'(by
        rw [hc]; exact Nat.mod_lt j hpos) := by
  induction w generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    simp only [homWord_cons]
    by_cases hlt : j < c
    · have hlen_a : j < (h a).length := by rw [hc]; exact hlt
      rw [List.getElem_append_left hlen_a]
      have hdiv : j / c = 0 := Nat.div_eq_of_lt hlt
      have hmod : j % c = j := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · have hge : (h a).length ≤ j := by rw [hc]; omega
      rw [List.getElem_append_right hge]
      have hj' : j - c < c * rest.length := by
        simp only [List.length_cons, Nat.mul_succ] at hj; omega
      have hsub : j - (h a).length = j - c := by rw [hc]
      have hdiv : j / c = (j - c) / c + 1 := by
        have := Nat.div_eq_sub_div hpos (Nat.le_of_not_lt hlt)
        omega
      have hmod : j % c = (j - c) % c := by
        have := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)
        omega
      have ih' := ih (j - c) hj'
      simp only [hsub, hdiv, hmod, List.getElem_cons_succ]
      exact ih'

/-- Fixed-width binary inverse homomorphisms preserve concrete circuit-grounded `NC`
    (`depth' ≤ depth(c · n) + 1`, `size' ≤ 2 · size(c · n)`). -/
theorem invHom_preserves_circuitNC {h : Bool → List Bool} {c : Nat}
    (hc_pos : 1 ≤ c) (hc : ∀ b, (h b).length = c)
    {L : List Bool → Prop} (hNC : InCircuitNC L) :
    InCircuitNC (invHom h L) := by
  rcases hNC with ⟨d, k, C, F, hcorr, hdepth, hsize⟩
  let sub : ∀ n : Nat, Fin (c * n) → BoolCircuit n := fun n j =>
    let qIdx : Fin n := ⟨j.val / c, Nat.div_lt_of_lt_mul j.isLt⟩
    let rIdx : Nat := j.val % c
    have hr : rIdx < c := Nat.mod_lt j.val (by omega)
    bitLookupCircuit qIdx
      ((h false)[rIdx]'(by rw [hc false]; exact hr))
      ((h true)[rIdx]'(by rw [hc true]; exact hr))
  let F' : ∀ n : Nat, BoolCircuit n := fun n => (F (c * n)).subst (sub n)
  let Lc := Nat.log 2 c + 1
  let d' := max 1 d
  let C' := max (C * (Lc + 1) ^ d' + C + 1) (2 * C * c ^ k + 2 * C)
  refine ⟨d', k, C', F', ?_, ?_, ?_⟩
  · intro w
    have hlen : (homWord h w).length = c * w.length := homWord_length_fixed hc w
    have hev : (F' w.length).eval (fun i => w[i]) =
        (F (homWord h w).length).eval (fun j => (homWord h w)[j]) := by
      simp only [F', boolCircuit_subst_eval]
      have hsub_eq : ∀ (j : Fin (c * w.length)),
          (sub w.length j).eval (fun i => w[i]) =
            (homWord h w)[j.val]'(by rw [hlen]; exact j.isLt) := by
        intro j
        simp only [sub, bitLookupCircuit_eval]
        rw [homWord_getElem_fixed (by omega) hc w j.val j.isLt]
        cases hwb : w[j.val / c]'(Nat.div_lt_of_lt_mul j.isLt) <;>
          simp
      have hcast : ∀ (m : Nat) (hm : (homWord h w).length = m) (g : Fin m → Bool),
          (∀ j : Fin m, g j = (homWord h w)[j.val]'(by rw [hm]; exact j.isLt)) →
          (F m).eval g = (F (homWord h w).length).eval (fun j => (homWord h w)[j]) := by
        intro m hm g hg
        subst hm
        congr 1
        funext j
        exact hg j
      exact hcast (c * w.length) hlen _ hsub_eq
    rw [hev]
    exact hcorr (homWord h w)
  · intro n
    have h1 := boolCircuit_subst_depth_le (sub n) (F (c * n)) 1 (fun j =>
      bitLookupCircuit_depth_le _ _ _)
    have h2 := hdepth (c * n)
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hlog : Nat.log 2 (c * n + 2) ≤ (Lc + 1) * Nat.log 2 (n + 2) := by
      have hle := log2_mul_add_two_le c n hc_pos
      have hlc : Lc ≤ Lc * Nat.log 2 (n + 2) := Nat.le_mul_of_pos_right Lc (by omega)
      calc
        Nat.log 2 (c * n + 2) ≤ Nat.log 2 (n + 2) + Lc := hle
        _ ≤ Nat.log 2 (n + 2) + Lc * Nat.log 2 (n + 2) := Nat.add_le_add_left hlc _
        _ = (Lc + 1) * Nat.log 2 (n + 2) := by ring
    have hpow : (Nat.log 2 (c * n + 2)) ^ d ≤ (Lc + 1) ^ d' * (Nat.log 2 (n + 2)) ^ d' := by
      calc
        (Nat.log 2 (c * n + 2)) ^ d
            ≤ ((Lc + 1) * Nat.log 2 (n + 2)) ^ d := Nat.pow_le_pow_left hlog d
        _ ≤ ((Lc + 1) * Nat.log 2 (n + 2)) ^ d' :=
          Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (by omega)) (Nat.le_max_right 1 d)
        _ = (Lc + 1) ^ d' * (Nat.log 2 (n + 2)) ^ d' := Nat.mul_pow _ _ _
    have hC1 : C * (Lc + 1) ^ d' ≤ C' := le_trans (by omega) (Nat.le_max_left _ _)
    have hC2 : C + 1 ≤ C' := le_trans (by omega) (Nat.le_max_left _ _)
    calc
      (F' n).depth ≤ (F (c * n)).depth + 1 := h1
      _ ≤ C * (Nat.log 2 (c * n + 2)) ^ d + C + 1 := by omega
      _ ≤ C * ((Lc + 1) ^ d' * (Nat.log 2 (n + 2)) ^ d') + (C + 1) := by
          have := Nat.mul_le_mul_left C hpow
          omega
      _ = (C * (Lc + 1) ^ d') * (Nat.log 2 (n + 2)) ^ d' + (C + 1) := by ring
      _ ≤ C' * (Nat.log 2 (n + 2)) ^ d' + C' :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hC1) hC2
  · intro n
    have h1 := boolCircuit_subst_size_le (sub n) (F (c * n)) 2 (by norm_num) (fun j =>
      bitLookupCircuit_size_le _ _ _)
    have h2 := hsize (c * n)
    have hpow := mul_add_one_pow_le c n k hc_pos
    have hC1 : 2 * C * c ^ k ≤ C' := le_trans (by omega) (Nat.le_max_right _ _)
    have hC2 : 2 * C ≤ C' := le_trans (by omega) (Nat.le_max_right _ _)
    calc
      (F' n).size ≤ 2 * (F (c * n)).size := h1
      _ ≤ 2 * (C * (c * n + 1) ^ k + C) := Nat.mul_le_mul_left 2 h2
      _ ≤ 2 * (C * (c ^ k * (n + 1) ^ k) + C) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left C hpow) C)
      _ = (2 * C * c ^ k) * (n + 1) ^ k + 2 * C := by ring
      _ ≤ C' * (n + 1) ^ k + C' :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hC1) hC2

end PNP.Greib73BinaryDyckAndGNFCore
