/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Data.Set.Basic

/-!
# Context-Free Grammars, Normal Forms, Unfolding, and Left-Recursion Elimination

This module builds the foundational syntax, derivation semantics, and language-preserving
grammar transformations used to formalize Greibach's normal-form theorem:

- S. A. Greibach, *"A New Normal-Form Theorem for Context-Free Phrase Structure Grammars"*,
  *Journal of the ACM* **12**(1):42–52 (January 1965), `doi:10.1145/321250.321254`.

## Main Definitions and Results

1. **Concrete Context-Free Grammars (`GreibCFG N T`):** Finite rule lists over nonterminals
   `N` and terminals `T`, equipped with general derivations (`DerivesN`, `Derives`), leftmost
   derivations (`LeftDerivesN`, `LeftDerives`), and compositional derivation trees (`YieldsN`,
   `Yields`). We prove exact step-count equivalence across all three characterizations
   (`derivesN_iff_yieldsN` and `leftDerivesN_iff_yieldsN`).
2. **Normal-Form Predicates:** `IsEpsFree`, `IsUnitFree`, `IsGNF` (every rule has the form
   `A → a α` for a terminal `a : T` and nonterminal string `α : List N`), and strict
   `2`-GNF `IsGNF2` (`|α| ≤ 2`).
3. **Constructive `ε`-Production Elimination (`elimEps`):** Computes the exact nullable
   nonterminal set via bounded monotone iteration and removes empty productions while
   preserving `lang G \ {[]}` (`lang_elimEps`, `elimEps_isEpsFree`).
4. **Constructive Unit-Production Elimination (`elimUnit`):** Computes exact unit-derivation
   reachability via bounded monotone iteration and eliminates chain rules `A → B` while
   preserving `lang G` and `IsEpsFree` (`lang_elimUnit`, `elimUnit_isUnitFree`).
5. **Leading-Nonterminal Unfolding (`unfoldLeading`):** Simultaneously replaces any selected
   subset of nonterminal-leading rules `A → B β` by all expansions `A → γ β` (`B → γ`),
   preserving the generated language identically without side conditions
   (`lang_unfoldLeading`).
6. **Direct Left-Recursion Elimination (`elimDirectLeftRec`):** Replaces `A → A α_i | β_j`
   by `A → β_j | β_j A'` and `A' → α_i | α_i A'` for a fresh nonterminal `A'`, proved
   unconditionally language-preserving (`lang_elimDirectLeftRec`).
-/

namespace PNP.Greib65CFGAndLeftRecCore

/-! ## Section 1: Grammar Syntax and Normal-Form Predicates -/

/-- A grammar symbol over nonterminal type `N` and terminal type `T`. -/
inductive Sym (N T : Type) where
  -- A nonterminal symbol.
  | nt (A : N)
  -- A terminal symbol.
  | tm (a : T)
  deriving DecidableEq, Repr

/-- A context-free production rule `lhs → rhs`. -/
structure Rule (N T : Type) where
  -- Left-hand-side nonterminal.
  lhs : N
  -- Right-hand-side string of terminals and nonterminals.
  rhs : List (Sym N T)
  deriving DecidableEq, Repr

/-- A finite context-free grammar with start symbol `start` and finite production list `rules`. -/
structure GreibCFG (N T : Type) where
  -- Distinguished start nonterminal.
  start : N
  -- Finite list of context-free production rules.
  rules : List (Rule N T)
  deriving Repr

/-- Extracts the list of nonterminals from a symbol string iff every symbol is a nonterminal. -/
def extractNTs {N T : Type} : List (Sym N T) → Option (List N)
  | [] => some []
  | Sym.tm _ :: _ => none
  | Sym.nt A :: rest => (extractNTs rest).map (A :: ·)

/-- `extractNTs γ = some α` iff `γ = α.map Sym.nt`. -/
theorem extractNTs_eq_some_iff {N T : Type} :
    ∀ (γ : List (Sym N T)) (α : List N),
      extractNTs γ = some α ↔ γ = α.map Sym.nt
  | [], [] => by simp [extractNTs]
  | [], _ :: _ => by simp [extractNTs]
  | Sym.tm _ :: _, [] => by simp [extractNTs]
  | Sym.tm _ :: _, _ :: _ => by simp [extractNTs]
  | Sym.nt A :: rest, [] => by
      simp [extractNTs]
  | Sym.nt A :: rest, B :: α' => by
      simp only [extractNTs, Option.map_eq_some_iff, List.map_cons, List.cons.injEq,
        Sym.nt.injEq]
      constructor
      · rintro ⟨β, hβ, rfl, rfl⟩
        exact ⟨rfl, (extractNTs_eq_some_iff rest β).mp hβ⟩
      · rintro ⟨rfl, hrest⟩
        exact ⟨α', (extractNTs_eq_some_iff rest α').mpr hrest, rfl, rfl⟩

/-- `extractNTs (α.map Sym.nt)` always succeeds and returns `some α`. -/
@[simp] theorem extractNTs_map_nt {N T : Type} (α : List N) :
    extractNTs (α.map (Sym.nt (T := T))) = some α :=
  (extractNTs_eq_some_iff _ _).mpr rfl

/-- A rule is in Greibach Normal Form (`IsGNFRule`) if it has the form `A → a α` where `a : T`
is a single terminal and `α : List N` is a string of nonterminals. -/
def IsGNFRule {N T : Type} (r : Rule N T) : Prop :=
  ∃ (a : T) (α : List N), r.rhs = Sym.tm a :: α.map Sym.nt

/-- A grammar is in Greibach Normal Form (`IsGNF`) if every production rule satisfies `IsGNFRule`. -/
def IsGNF {N T : Type} (G : GreibCFG N T) : Prop :=
  ∀ r ∈ G.rules, IsGNFRule r

/-- A rule is in strict `2`-Greibach Normal Form (`IsGNF2Rule`) if it has the form `A → a α`
with `|α| ≤ 2` (i.e., `A → a`, `A → a B`, or `A → a B C`). -/
def IsGNF2Rule {N T : Type} (r : Rule N T) : Prop :=
  ∃ (a : T) (α : List N), r.rhs = Sym.tm a :: α.map Sym.nt ∧ α.length ≤ 2

/-- A grammar is in strict `2`-GNF (`IsGNF2`) if every rule satisfies `IsGNF2Rule`. -/
def IsGNF2 {N T : Type} (G : GreibCFG N T) : Prop :=
  ∀ r ∈ G.rules, IsGNF2Rule r

/-- Every strict `2`-GNF grammar is in Greibach Normal Form. -/
theorem IsGNF2.toIsGNF {N T : Type} {G : GreibCFG N T} (h : IsGNF2 G) : IsGNF G := by
  intro r hr
  obtain ⟨a, α, hα, _⟩ := h r hr
  exact ⟨a, α, hα⟩

/-- A grammar is `ε`-free if no production has an empty right-hand side. -/
def IsEpsFree {N T : Type} (G : GreibCFG N T) : Prop :=
  ∀ r ∈ G.rules, r.rhs ≠ []

/-- A right-hand side is a unit production RHS if it consists of a single nonterminal. -/
def isUnitRhs {N T : Type} : List (Sym N T) → Bool
  | [Sym.nt _] => true
  | _ => false

/-- `isUnitRhs rhs = true` iff `rhs = [Sym.nt B]` for some nonterminal `B`. -/
theorem isUnitRhs_eq_true_iff {N T : Type} (rhs : List (Sym N T)) :
    isUnitRhs rhs = true ↔ ∃ B : N, rhs = [Sym.nt B] := by
  cases rhs with
  | nil => simp [isUnitRhs]
  | cons s rest =>
      cases s with
      | tm _ => simp [isUnitRhs]
      | nt B =>
          cases rest with
          | nil => simp [isUnitRhs]
          | cons _ _ => simp [isUnitRhs]

/-- A grammar is unit-free if no production has the form `A → B`. -/
def IsUnitFree {N T : Type} (G : GreibCFG N T) : Prop :=
  ∀ r ∈ G.rules, ∀ B : N, r.rhs ≠ [Sym.nt B]

/-- Every GNF grammar is both `ε`-free and unit-free. -/
theorem IsGNF.isEpsFree_and_isUnitFree {N T : Type} {G : GreibCFG N T} (h : IsGNF G) :
    IsEpsFree G ∧ IsUnitFree G := by
  constructor
  · intro r hr
    obtain ⟨a, α, hα⟩ := h r hr
    rw [hα]
    exact List.cons_ne_nil _ _
  · intro r hr B hB
    obtain ⟨a, α, hα⟩ := h r hr
    rw [hα] at hB
    cases hB

/-! ## Section 2: General Derivations, Leftmost Derivations, and Derivation Trees -/

/-- One-step unrestricted context-free derivation: replaces some occurrence of `r.lhs` by `r.rhs`. -/
def Step {N T : Type} (G : GreibCFG N T) (u v : List (Sym N T)) : Prop :=
  ∃ (p s : List (Sym N T)) (r : Rule N T),
    r ∈ G.rules ∧ u = p ++ Sym.nt r.lhs :: s ∧ v = p ++ r.rhs ++ s

/-- Exact `k`-step unrestricted derivation. -/
inductive DerivesN {N T : Type} (G : GreibCFG N T) :
    Nat → List (Sym N T) → List (Sym N T) → Prop where
  -- Zero-step reflexive derivation.
  | zero (u : List (Sym N T)) : DerivesN G 0 u u
  -- Prepending one derivation step.
  | step {k : Nat} {u v w : List (Sym N T)} :
      Step G u v → DerivesN G k v w → DerivesN G (k + 1) u w

/-- Multi-step unrestricted derivation (`∃ k, DerivesN G k u v`). -/
def Derives {N T : Type} (G : GreibCFG N T) (u v : List (Sym N T)) : Prop :=
  ∃ k, DerivesN G k u v

/-- One-step leftmost derivation: replaces the leftmost nonterminal in `u`. -/
def LeftStep {N T : Type} (G : GreibCFG N T) (u v : List (Sym N T)) : Prop :=
  ∃ (p : List T) (s : List (Sym N T)) (r : Rule N T),
    r ∈ G.rules ∧ u = p.map Sym.tm ++ Sym.nt r.lhs :: s ∧ v = p.map Sym.tm ++ r.rhs ++ s

/-- Exact `k`-step leftmost derivation. -/
inductive LeftDerivesN {N T : Type} (G : GreibCFG N T) :
    Nat → List (Sym N T) → List (Sym N T) → Prop where
  -- Zero-step reflexive leftmost derivation.
  | zero (u : List (Sym N T)) : LeftDerivesN G 0 u u
  -- Prepending one leftmost derivation step.
  | step {k : Nat} {u v w : List (Sym N T)} :
      LeftStep G u v → LeftDerivesN G k v w → LeftDerivesN G (k + 1) u w

/-- Multi-step leftmost derivation (`∃ k, LeftDerivesN G k u v`). -/
def LeftDerives {N T : Type} (G : GreibCFG N T) (u v : List (Sym N T)) : Prop :=
  ∃ k, LeftDerivesN G k u v

/-- Compositional `k`-step derivation tree yielding terminal string `w` from sentential form `γ`. -/
inductive YieldsN {N T : Type} (G : GreibCFG N T) :
    Nat → List (Sym N T) → List T → Prop where
  -- The empty sentential form yields the empty terminal word in `0` steps.
  | nil : YieldsN G 0 [] []
  -- A leading terminal symbol is emitted directly without taking a derivation step.
  | cons_tm (a : T) {k : Nat} {γ : List (Sym N T)} {w : List T} :
      YieldsN G k γ w → YieldsN G k (Sym.tm a :: γ) (a :: w)
  -- A leading nonterminal is expanded by a rule `r ∈ G.rules`, costing `1` step plus subtrees.
  | cons_nt {r : Rule N T} (hr : r ∈ G.rules)
      {k₁ k₂ : Nat} {γ : List (Sym N T)} {w₁ w₂ : List T} :
      YieldsN G k₁ r.rhs w₁ → YieldsN G k₂ γ w₂ →
      YieldsN G (k₁ + k₂ + 1) (Sym.nt r.lhs :: γ) (w₁ ++ w₂)

/-- `Yields G γ w` holds when some finite derivation tree yields `w` from `γ`. -/
def Yields {N T : Type} (G : GreibCFG N T) (γ : List (Sym N T)) (w : List T) : Prop :=
  ∃ k, YieldsN G k γ w

/-- The language generated by `G` (defined via leftmost derivations from `[Sym.nt G.start]`). -/
def lang {N T : Type} (G : GreibCFG N T) : Set (List T) :=
  { w | LeftDerives G [Sym.nt G.start] (w.map Sym.tm) }

/-- Every leftmost step is a general derivation step. -/
theorem LeftStep.toStep {N T : Type} {G : GreibCFG N T} {u v : List (Sym N T)}
    (h : LeftStep G u v) : Step G u v := by
  obtain ⟨p, s, r, hr, hu, hv⟩ := h
  exact ⟨p.map Sym.tm, s, r, hr, hu, hv⟩

/-- Every `k`-step leftmost derivation is a `k`-step general derivation. -/
theorem LeftDerivesN.toDerivesN {N T : Type} {G : GreibCFG N T}
    {k : Nat} {u v : List (Sym N T)} (h : LeftDerivesN G k u v) : DerivesN G k u v := by
  induction h with
  | zero u => exact .zero u
  | step hs _ ih => exact .step hs.toStep ih

/-- Transitivity of `LeftDerivesN`, adding step counts. -/
theorem LeftDerivesN.trans {N T : Type} {G : GreibCFG N T}
    {k₁ k₂ : Nat} {u v w : List (Sym N T)}
    (h₁ : LeftDerivesN G k₁ u v) (h₂ : LeftDerivesN G k₂ v w) :
    LeftDerivesN G (k₁ + k₂) u w := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hs _ ih =>
      rw [Nat.add_right_comm]
      exact .step hs (ih h₂)

/-- Appending a suffix `t` preserves `LeftStep`. -/
theorem LeftStep.append_right {N T : Type} {G : GreibCFG N T}
    {u v : List (Sym N T)} (h : LeftStep G u v) (t : List (Sym N T)) :
    LeftStep G (u ++ t) (v ++ t) := by
  obtain ⟨p, s, r, hr, rfl, rfl⟩ := h
  refine ⟨p, s ++ t, r, hr, ?_, ?_⟩ <;> simp [List.append_assoc]

/-- Appending a suffix `t` preserves `LeftDerivesN` with identical step count. -/
theorem LeftDerivesN.append_right {N T : Type} {G : GreibCFG N T}
    {k : Nat} {u v : List (Sym N T)} (h : LeftDerivesN G k u v) (t : List (Sym N T)) :
    LeftDerivesN G k (u ++ t) (v ++ t) := by
  induction h with
  | zero _ => exact .zero _
  | step hs _ ih => exact .step (hs.append_right t) ih

/-- Prepending a terminal prefix `q.map Sym.tm` preserves `LeftStep`. -/
theorem LeftStep.append_left_tm {N T : Type} {G : GreibCFG N T}
    {u v : List (Sym N T)} (h : LeftStep G u v) (q : List T) :
    LeftStep G (q.map Sym.tm ++ u) (q.map Sym.tm ++ v) := by
  obtain ⟨p, s, r, hr, rfl, rfl⟩ := h
  refine ⟨q ++ p, s, r, hr, ?_, ?_⟩ <;> simp [List.map_append, List.append_assoc]

/-- Prepending a terminal prefix `q.map Sym.tm` preserves `LeftDerivesN` with identical step count. -/
theorem LeftDerivesN.append_left_tm {N T : Type} {G : GreibCFG N T}
    {k : Nat} {u v : List (Sym N T)} (h : LeftDerivesN G k u v) (q : List T) :
    LeftDerivesN G k (q.map Sym.tm ++ u) (q.map Sym.tm ++ v) := by
  induction h with
  | zero _ => exact .zero _
  | step hs _ ih => exact .step (hs.append_left_tm q) ih

/-- A terminal string yields itself in `0` steps. -/
theorem yieldsN_tm_self {N T : Type} (G : GreibCFG N T) (w : List T) :
    YieldsN G 0 (w.map Sym.tm) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .cons_tm a ih

/-- Inversion of `YieldsN` on a leading terminal symbol. -/
theorem yieldsN_cons_tm_iff {N T : Type} {G : GreibCFG N T} {k : Nat}
    {a : T} {γ : List (Sym N T)} {w : List T} :
    YieldsN G k (Sym.tm a :: γ) w ↔ ∃ w', w = a :: w' ∧ YieldsN G k γ w' := by
  constructor
  · intro h
    cases h with
    | cons_tm _ h' => exact ⟨_, rfl, h'⟩
  · rintro ⟨w', rfl, h'⟩
    exact .cons_tm a h'

/-- Inversion of `YieldsN` on a leading nonterminal symbol. -/
theorem yieldsN_cons_nt_iff {N T : Type} {G : GreibCFG N T} {k : Nat}
    {A : N} {γ : List (Sym N T)} {w : List T} :
    YieldsN G k (Sym.nt A :: γ) w ↔
      ∃ (r : Rule N T) (k₁ k₂ : Nat) (w₁ w₂ : List T),
        r ∈ G.rules ∧ r.lhs = A ∧ k = k₁ + k₂ + 1 ∧ w = w₁ ++ w₂ ∧
        YieldsN G k₁ r.rhs w₁ ∧ YieldsN G k₂ γ w₂ := by
  constructor
  · intro h
    cases h with
    | @cons_nt r hr k₁ k₂ _ w₁ w₂ h₁ h₂ =>
        exact ⟨r, k₁, k₂, w₁, w₂, hr, rfl, rfl, rfl, h₁, h₂⟩
  · rintro ⟨r, k₁, k₂, w₁, w₂, hr, rfl, rfl, rfl, h₁, h₂⟩
    exact .cons_nt hr h₁ h₂

/-- Inversion of `YieldsN` on the empty sentential form. -/
theorem yieldsN_nil_iff {N T : Type} {G : GreibCFG N T} {k : Nat} {w : List T} :
    YieldsN G k [] w ↔ k = 0 ∧ w = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .nil

/-- Splitting and combining `YieldsN` across list concatenation. -/
theorem yieldsN_append_iff {N T : Type} {G : GreibCFG N T} :
    ∀ {k : Nat} {α β : List (Sym N T)} {w : List T},
      YieldsN G k (α ++ β) w ↔
        ∃ (k₁ k₂ : Nat) (w₁ w₂ : List T),
          k = k₁ + k₂ ∧ w = w₁ ++ w₂ ∧ YieldsN G k₁ α w₁ ∧ YieldsN G k₂ β w₂ := by
  intro k α
  induction α generalizing k with
  | nil =>
      intro β w
      constructor
      · intro h
        exact ⟨0, k, [], w, (Nat.zero_add k).symm, rfl, .nil, h⟩
      · rintro ⟨k₁, k₂, w₁, w₂, rfl, rfl, h₁, h₂⟩
        rcases (yieldsN_nil_iff.mp h₁) with ⟨rfl, rfl⟩
        simpa using h₂
  | cons s α ih =>
      intro β w
      cases s with
      | tm a =>
          rw [List.cons_append, yieldsN_cons_tm_iff]
          constructor
          · rintro ⟨w', rfl, h'⟩
            obtain ⟨k₁, k₂, w₁, w₂, rfl, rfl, h₁, h₂⟩ := (ih (k := k)).mp h'
            exact ⟨k₁, k₂, a :: w₁, w₂, rfl, rfl, .cons_tm a h₁, h₂⟩
          · rintro ⟨k₁, k₂, w₁, w₂, rfl, rfl, h₁, h₂⟩
            obtain ⟨w₁', rfl, h₁'⟩ := yieldsN_cons_tm_iff.mp h₁
            refine ⟨w₁' ++ w₂, rfl, (ih (k := k₁ + k₂)).mpr ⟨k₁, k₂, w₁', w₂, rfl, rfl, h₁', h₂⟩⟩
      | nt A =>
          rw [List.cons_append, yieldsN_cons_nt_iff]
          constructor
          · rintro ⟨r, k₁, k₂, w₁, w₂, hr, hA, rfl, rfl, h₁, h₂⟩
            obtain ⟨k₂a, k₂b, w₂a, w₂b, rfl, rfl, h₂a, h₂b⟩ := (ih (k := k₂)).mp h₂
            refine ⟨k₁ + k₂a + 1, k₂b, w₁ ++ w₂a, w₂b, by omega, by simp [List.append_assoc], ?_, h₂b⟩
            exact yieldsN_cons_nt_iff.mpr ⟨r, k₁, k₂a, w₁, w₂a, hr, hA, rfl, rfl, h₁, h₂a⟩
          · rintro ⟨k₁, k₂, w₁, w₂, rfl, rfl, h₁, h₂⟩
            obtain ⟨r, k₁a, k₁b, w₁a, w₁b, hr, hA, rfl, rfl, h₁a, h₁b⟩ := yieldsN_cons_nt_iff.mp h₁
            refine ⟨r, k₁a, k₁b + k₂, w₁a, w₁b ++ w₂, hr, hA, by omega, by simp [List.append_assoc],
              h₁a, ?_⟩
            exact (ih (k := k₁b + k₂)).mpr ⟨k₁b, k₂, w₁b, w₂, rfl, rfl, h₁b, h₂⟩

/-- Convenience constructor for `YieldsN` over an appended sentential form. -/
theorem YieldsN.append {N T : Type} {G : GreibCFG N T}
    {k₁ k₂ : Nat} {α β : List (Sym N T)} {w₁ w₂ : List T}
    (h₁ : YieldsN G k₁ α w₁) (h₂ : YieldsN G k₂ β w₂) :
    YieldsN G (k₁ + k₂) (α ++ β) (w₁ ++ w₂) :=
  yieldsN_append_iff.mpr ⟨k₁, k₂, w₁, w₂, rfl, rfl, h₁, h₂⟩

/-- Convenience constructor for `Yields` over an appended sentential form. -/
theorem Yields.append {N T : Type} {G : GreibCFG N T}
    {α β : List (Sym N T)} {w₁ w₂ : List T}
    (h₁ : Yields G α w₁) (h₂ : Yields G β w₂) :
    Yields G (α ++ β) (w₁ ++ w₂) := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, h₁.append h₂⟩

/-- Single nonterminal `YieldsN` characterization. -/
theorem yieldsN_single_nt_iff {N T : Type} {G : GreibCFG N T} {k : Nat} {A : N} {w : List T} :
    YieldsN G k [Sym.nt A] w ↔
      ∃ (r : Rule N T) (k' : Nat),
        r ∈ G.rules ∧ r.lhs = A ∧ k = k' + 1 ∧ YieldsN G k' r.rhs w := by
  rw [yieldsN_cons_nt_iff]
  constructor
  · rintro ⟨r, k₁, k₂, w₁, w₂, hr, hA, rfl, rfl, h₁, h₂⟩
    rcases yieldsN_nil_iff.mp h₂ with ⟨rfl, rfl⟩
    exact ⟨r, k₁, hr, hA, by omega, by simpa using h₁⟩
  · rintro ⟨r, k', hr, hA, rfl, h₁⟩
    exact ⟨r, k', 0, w, [], hr, hA, by omega, by simp, h₁, .nil⟩

/-- Every `k`-step `YieldsN` tree yields a `k`-step leftmost derivation. -/
theorem YieldsN.toLeftDerivesN {N T : Type} {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T} (h : YieldsN G k γ w) :
    LeftDerivesN G k γ (w.map Sym.tm) := by
  induction h with
  | nil => exact .zero []
  | cons_tm a _ ih =>
      simpa using ih.append_left_tm [a]
  | @cons_nt r hr k₁ k₂ γ w₁ w₂ _ _ ih₁ ih₂ =>
      have hstep : LeftStep G (Sym.nt r.lhs :: γ) (r.rhs ++ γ) :=
        ⟨[], γ, r, hr, rfl, rfl⟩
      have h1 : LeftDerivesN G k₁ (r.rhs ++ γ) (w₁.map Sym.tm ++ γ) :=
        ih₁.append_right γ
      have h2 : LeftDerivesN G k₂ (w₁.map Sym.tm ++ γ) (w₁.map Sym.tm ++ w₂.map Sym.tm) :=
        ih₂.append_left_tm w₁
      have h12 : LeftDerivesN G (k₁ + k₂) (r.rhs ++ γ) ((w₁ ++ w₂).map Sym.tm) := by
        simpa [List.map_append] using h1.trans h2
      exact .step hstep h12

/-- Every `k`-step general derivation to a terminal string corresponds to a `k`-step `YieldsN` tree. -/
theorem DerivesN.toYieldsN {N T : Type} {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T}
    (h : DerivesN G k γ (w.map Sym.tm)) : YieldsN G k γ w := by
  generalize htarget : w.map Sym.tm = tgt at h
  induction h generalizing w with
  | zero u =>
      subst htarget
      exact yieldsN_tm_self G w
  | @step k u v tgt hs _ ih =>
      have hv : YieldsN G k v w := ih htarget
      obtain ⟨p, s, r, hr, rfl, rfl⟩ := hs
      rw [List.append_assoc] at hv
      obtain ⟨kp, krs, wp, wrs, hk1, hw1, hp, hrs⟩ := yieldsN_append_iff.mp hv
      obtain ⟨kr, ks, wr, ws, hk2, hw2, hr', hs'⟩ := yieldsN_append_iff.mp hrs
      subst hk1 hk2 hw1 hw2
      have hnt : YieldsN G (kr + ks + 1) (Sym.nt r.lhs :: s) (wr ++ ws) :=
        .cons_nt hr hr' hs'
      have hcomb := hp.append hnt
      have hkeq : kp + (kr + ks + 1) = kp + (kr + ks) + 1 := by omega
      rw [hkeq] at hcomb
      exact hcomb

/-- Exact step-count equivalence between general derivations and `YieldsN`. -/
theorem derivesN_iff_yieldsN {N T : Type} {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T} :
    DerivesN G k γ (w.map Sym.tm) ↔ YieldsN G k γ w :=
  ⟨DerivesN.toYieldsN, fun h => h.toLeftDerivesN.toDerivesN⟩

/-- Exact step-count equivalence between leftmost derivations and `YieldsN`. -/
theorem leftDerivesN_iff_yieldsN {N T : Type} {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T} :
    LeftDerivesN G k γ (w.map Sym.tm) ↔ YieldsN G k γ w :=
  ⟨fun h => h.toDerivesN.toYieldsN, YieldsN.toLeftDerivesN⟩

/-- Exact step-count equivalence between general and leftmost derivations of terminal strings. -/
theorem derivesN_iff_leftDerivesN {N T : Type} {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T} :
    DerivesN G k γ (w.map Sym.tm) ↔ LeftDerivesN G k γ (w.map Sym.tm) :=
  derivesN_iff_yieldsN.trans leftDerivesN_iff_yieldsN.symm

/-- Language membership is equivalent to `Yields G [Sym.nt G.start] w`. -/
theorem mem_lang_iff_yields {N T : Type} {G : GreibCFG N T} {w : List T} :
    w ∈ lang G ↔ Yields G [Sym.nt G.start] w :=
  exists_congr fun _ => leftDerivesN_iff_yieldsN

/-- Language membership is equivalent to unrestricted derivability from `[Sym.nt G.start]`. -/
theorem mem_lang_iff_derives {N T : Type} {G : GreibCFG N T} {w : List T} :
    w ∈ lang G ↔ Derives G [Sym.nt G.start] (w.map Sym.tm) :=
  exists_congr fun _ => derivesN_iff_leftDerivesN.symm

/-- Monotonicity of `YieldsN` under rule-list inclusion. -/
theorem YieldsN.mono {N T : Type} {G₁ G₂ : GreibCFG N T}
    (hsub : ∀ r ∈ G₁.rules, r ∈ G₂.rules)
    {k : Nat} {γ : List (Sym N T)} {w : List T} (h : YieldsN G₁ k γ w) :
    YieldsN G₂ k γ w := by
  induction h with
  | nil => exact .nil
  | cons_tm a _ ih => exact .cons_tm a ih
  | cons_nt hr _ _ ih₁ ih₂ => exact .cons_nt (hsub _ hr) ih₁ ih₂

/-- In an `ε`-free grammar, no nonempty sentential form yields the empty word. -/
theorem yieldsN_ne_nil_of_isEpsFree {N T : Type} {G : GreibCFG N T}
    (heps : IsEpsFree G) {k : Nat} {γ : List (Sym N T)} {w : List T}
    (h : YieldsN G k γ w) (hγ : γ ≠ []) : w ≠ [] := by
  induction h with
  | nil => exact absurd rfl hγ
  | cons_tm a _ _ => exact List.cons_ne_nil _ _
  | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ _ =>
      have hw₁ : w₁ ≠ [] := ih₁ (heps r hr)
      intro hnil
      exact hw₁ (List.append_eq_nil_iff.mp hnil).1

/-- An `ε`-free grammar never generates the empty word `[]`. -/
theorem nil_not_mem_lang_of_isEpsFree {N T : Type} {G : GreibCFG N T}
    (heps : IsEpsFree G) : ([] : List T) ∉ lang G := by
  intro hmem
  obtain ⟨k, hk⟩ := mem_lang_iff_yields.mp hmem
  exact yieldsN_ne_nil_of_isEpsFree heps hk (List.cons_ne_nil _ _) rfl

/-! ## Section 3: Bounded Monotone Iteration Helper -/

/-- Generic bounded monotone list iteration on a finite universe `univ`. -/
def iterClosure {α : Type} [DecidableEq α] (step : List α → List α) : Nat → List α → List α
  | 0, acc => acc.dedup
  | n + 1, acc =>
      let acc' := acc.dedup
      iterClosure step n (acc' ++ step acc').dedup

/-- Every element of `acc` remains in `iterClosure step n acc`. -/
theorem subset_iterClosure {α : Type} [DecidableEq α] (step : List α → List α) :
    ∀ (n : Nat) (acc : List α) {x : α}, x ∈ acc → x ∈ iterClosure step n acc
  | 0, acc, x, hx => List.mem_dedup.mpr hx
  | n + 1, acc, x, hx => by
      dsimp only [iterClosure]
      apply subset_iterClosure step n
      exact List.mem_dedup.mpr (List.mem_append_left _ (List.mem_dedup.mpr hx))

/-- `iterClosure step n acc` is always duplicate-free. -/
theorem nodup_iterClosure {α : Type} [DecidableEq α] (step : List α → List α) :
    ∀ (n : Nat) (acc : List α), (iterClosure step n acc).Nodup
  | 0, _ => List.nodup_dedup _
  | n + 1, _ => nodup_iterClosure step n _

/-- If `acc ⊆ univ` and `step` stays inside `univ`, then `iterClosure step n acc ⊆ univ`. -/
theorem iterClosure_subset {α : Type} [DecidableEq α] (step : List α → List α)
    (univ : List α) (hstep : ∀ s, (∀ x ∈ s, x ∈ univ) → ∀ y ∈ step s, y ∈ univ) :
    ∀ (n : Nat) (acc : List α),
      (∀ x ∈ acc, x ∈ univ) → ∀ y ∈ iterClosure step n acc, y ∈ univ
  | 0, acc, hacc, y, hy => hacc y (List.mem_dedup.mp hy)
  | n + 1, acc, hacc, y, hy => by
      dsimp only [iterClosure] at hy
      apply iterClosure_subset step univ hstep n _ _ y hy
      intro z hz
      rcases List.mem_append.mp (List.mem_dedup.mp hz) with hz1 | hz2
      · exact hacc z (List.mem_dedup.mp hz1)
      · exact hstep acc.dedup (fun x hx => hacc x (List.mem_dedup.mp hx)) z hz2

/-- If `step` is monotone and bounded within `univ`, then after `univ.length` iterations
`iterClosure` reaches a fixed point containing `step (iterClosure ...)`. -/
theorem iterClosure_fixed {α : Type} [DecidableEq α] (step : List α → List α)
    (univ : List α)
    (hmono : ∀ s₁ s₂, (∀ x ∈ s₁, x ∈ s₂) → ∀ y ∈ step s₁, y ∈ step s₂)
    (hstep : ∀ s, (∀ x ∈ s, x ∈ univ) → ∀ y ∈ step s, y ∈ univ) :
    ∀ (n : Nat) (acc : List α),
      (∀ x ∈ acc, x ∈ univ) →
      univ.length - acc.dedup.length ≤ n →
      ∀ y ∈ step (iterClosure step n acc), y ∈ iterClosure step n acc := by
  intro n
  induction n with
  | zero =>
      intro acc hacc hlen y hy
      have hcard : acc.dedup.length ≤ univ.length :=
        (List.nodup_dedup acc).length_le_of_subset fun x hx => hacc x (List.mem_dedup.mp hx)
      have heq : acc.dedup.length = univ.length := by omega
      have hyu : y ∈ univ := hstep _ (fun x hx => hacc x (List.mem_dedup.mp hx)) y hy
      -- Every element of `univ` must already be in `acc.dedup`, since adding it would exceed `univ.length`.
      by_contra hnot
      have hnodup : (y :: acc.dedup).Nodup := List.nodup_cons.mpr ⟨hnot, List.nodup_dedup acc⟩
      have hsub : ∀ z ∈ y :: acc.dedup, z ∈ univ := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hyu
        · exact hacc z (List.mem_dedup.mp hz')
      have hle := hnodup.length_le_of_subset hsub
      simp only [List.length_cons] at hle
      omega
  | succ n ih =>
      intro acc hacc hlen y hy
      set s := acc.dedup
      set s' := (s ++ step s).dedup
      have hs_sub : ∀ x ∈ s, x ∈ univ := fun x hx => hacc x (List.mem_dedup.mp hx)
      have hs'_sub : ∀ x ∈ s', x ∈ univ := by
        intro x hx
        rcases List.mem_append.mp (List.mem_dedup.mp hx) with hx1 | hx2
        · exact hs_sub x hx1
        · exact hstep s hs_sub x hx2
      by_cases hclosed : ∀ z ∈ step s, z ∈ s
      · -- Already a fixed point: `s'` has the exact same elements as `s`, so `iterClosure` is stable!
        have heq_mem : ∀ z, z ∈ s' ↔ z ∈ s := by
          intro z
          simp only [s', List.mem_dedup, List.mem_append]
          exact ⟨fun h => h.elim id (hclosed z), Or.inl⟩
        have hstable : ∀ (m : Nat) (t : List α), (∀ z, z ∈ t ↔ z ∈ s) →
            ∀ z, z ∈ iterClosure step m t ↔ z ∈ s := by
          intro m
          induction m with
          | zero =>
              intro t ht z
              simp only [iterClosure, List.mem_dedup, ht]
          | succ m ihm =>
              intro t ht z
              dsimp only [iterClosure]
              apply ihm
              intro w
              simp only [List.mem_dedup, List.mem_append, ht]
              constructor
              · rintro (hw | hw)
                · exact hw
                · exact hclosed w (hmono t.dedup s (fun x hx => (ht x).mp (List.mem_dedup.mp hx)) w hw)
              · exact Or.inl
        dsimp only [iterClosure] at hy ⊢
        have hstep_s : y ∈ step s :=
          hmono (iterClosure step n s') s (fun x hx => (hstable n s' heq_mem x).mp hx) y hy
        exact (hstable n s' heq_mem y).mpr (hclosed y hstep_s)
      · -- Not closed: there exists `z ∈ step s` with `z ∉ s`, so `s'.length > s.length`!
        push Not at hclosed
        obtain ⟨z, hz_step, hz_not⟩ := hclosed
        have hlt : s.length < s'.length := by
          have hnodup_z : (z :: s).Nodup := List.nodup_cons.mpr ⟨hz_not, List.nodup_dedup acc⟩
          have hsub_z : ∀ x ∈ z :: s, x ∈ s' := by
            intro x hx
            simp only [s', List.mem_dedup, List.mem_append]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr hz_step
            · exact Or.inl hx'
          have hle := hnodup_z.length_le_of_subset hsub_z
          simp only [List.length_cons] at hle
          omega
        have hs'_dedup : s'.dedup = s' := List.Nodup.dedup (List.nodup_dedup _)
        dsimp only [iterClosure] at hy ⊢
        apply ih s' hs'_sub
        · rw [hs'_dedup]; omega
        · exact hy

/-! ## Section 4: Constructive `ε`-Production Elimination (`elimEps`) -/

/-- All nonterminals occurring anywhere in `G` (start symbol, rule LHSs, and rule RHSs). -/
def allNTs {N T : Type} [DecidableEq N] (G : GreibCFG N T) : List N :=
  (G.start :: G.rules.flatMap fun r =>
    r.lhs :: r.rhs.filterMap fun s =>
      match s with
      | Sym.nt B => some B
      | Sym.tm _ => none).dedup

/-- `allNTs G` is duplicate-free. -/
theorem nodup_allNTs {N T : Type} [DecidableEq N] (G : GreibCFG N T) : (allNTs G).Nodup :=
  List.nodup_dedup _

/-- The start symbol belongs to `allNTs G`. -/
theorem start_mem_allNTs {N T : Type} [DecidableEq N] (G : GreibCFG N T) :
    G.start ∈ allNTs G :=
  List.mem_dedup.mpr (List.mem_cons_self ..)

/-- Every rule LHS belongs to `allNTs G`. -/
theorem lhs_mem_allNTs {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {r : Rule N T} (hr : r ∈ G.rules) : r.lhs ∈ allNTs G := by
  refine List.mem_dedup.mpr (List.mem_cons_of_mem _ ?_)
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self ..⟩

/-- Every nonterminal appearing in a rule RHS belongs to `allNTs G`. -/
theorem rhs_nt_mem_allNTs {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {r : Rule N T} (hr : r ∈ G.rules) {B : N} (hB : Sym.nt B ∈ r.rhs) : B ∈ allNTs G := by
  refine List.mem_dedup.mpr (List.mem_cons_of_mem _ ?_)
  refine List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ ?_⟩
  exact List.mem_filterMap.mpr ⟨Sym.nt B, hB, rfl⟩

/-- One step of nullable nonterminal discovery: all `r.lhs` whose RHS consists solely of
nonterminals already in `S`. -/
def nullableStep {N T : Type} [DecidableEq N] (G : GreibCFG N T) (S : List N) : List N :=
  (G.rules.filter fun r =>
    r.rhs.all fun s =>
      match s with
      | Sym.tm _ => false
      | Sym.nt B => decide (B ∈ S)).map Rule.lhs

/-- The exact list of nullable nonterminals of `G`, computed by bounded monotone iteration. -/
def nullableSet {N T : Type} [DecidableEq N] (G : GreibCFG N T) : List N :=
  iterClosure (nullableStep G) (allNTs G).length []

/-- Boolean predicate testing membership in `nullableSet G`. -/
def isNullable {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A : N) : Bool :=
  decide (A ∈ nullableSet G)

/-- Soundness of `nullableStep`: if every symbol in `S` derives `[]`, so does every symbol
in `nullableStep G S`. -/
theorem nullableStep_sound {N T : Type} [DecidableEq N] {G : GreibCFG N T} {S : List N}
    (hS : ∀ B ∈ S, Yields G [Sym.nt B] []) {A : N} (hA : A ∈ nullableStep G S) :
    Yields G [Sym.nt A] [] := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
  obtain ⟨hr_mem, hall⟩ := List.mem_filter.mp hr
  have hrhs : Yields G r.rhs [] := by
    have haux : ∀ (γ : List (Sym N T)),
        (∀ s ∈ γ, match s with | Sym.tm _ => False | Sym.nt B => B ∈ S) →
        Yields G γ [] := by
      intro γ
      induction γ with
      | nil => intro _; exact ⟨0, .nil⟩
      | cons s γ ih =>
          intro hγ
          cases s with
          | tm a => exact False.elim (hγ (Sym.tm a) (List.mem_cons_self ..))
          | nt B =>
              have hB : B ∈ S := hγ (Sym.nt B) (List.mem_cons_self ..)
              obtain ⟨k₁, hk₁⟩ := hS B hB
              obtain ⟨k₂, hk₂⟩ := ih fun x hx => hγ x (List.mem_cons_of_mem _ hx)
              exact ⟨k₁ + k₂, by simpa using hk₁.append hk₂⟩
    apply haux
    intro s hs
    have hsb := List.all_eq_true.mp hall s hs
    cases s with
    | tm a => simp at hsb
    | nt B => simpa using hsb
  obtain ⟨k, hk⟩ := hrhs
  exact ⟨k + 1, yieldsN_single_nt_iff.mpr ⟨r, k, hr_mem, rfl, rfl, hk⟩⟩

/-- Soundness of `nullableSet`: every nonterminal in `nullableSet G` derives `[]` in `G`. -/
theorem nullableSet_sound {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {A : N} (hA : A ∈ nullableSet G) : Yields G [Sym.nt A] [] := by
  have hiter : ∀ (n : Nat) (acc : List N),
      (∀ B ∈ acc, Yields G [Sym.nt B] []) →
      ∀ B ∈ iterClosure (nullableStep G) n acc, Yields G [Sym.nt B] [] := by
    intro n
    induction n with
    | zero =>
        intro acc hacc B hB
        exact hacc B (List.mem_dedup.mp hB)
    | succ n ih =>
        intro acc hacc B hB
        dsimp only [iterClosure] at hB
        apply ih _ _ B hB
        intro C hC
        rcases List.mem_append.mp (List.mem_dedup.mp hC) with h1 | h2
        · exact hacc C (List.mem_dedup.mp h1)
        · exact nullableStep_sound (fun D hD => hacc D (List.mem_dedup.mp hD)) h2
  exact hiter _ [] (fun _ h => absurd h (List.not_mem_nil)) A hA

/-- Closure property of `nullableSet G`: if every symbol of `r.rhs` is a nullable nonterminal,
then `r.lhs ∈ nullableSet G`. -/
theorem nullableSet_closed {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {r : Rule N T} (hr : r ∈ G.rules)
    (hall : ∀ s ∈ r.rhs, match s with | Sym.tm _ => False | Sym.nt B => B ∈ nullableSet G) :
    r.lhs ∈ nullableSet G := by
  have hmono : ∀ s₁ s₂, (∀ x ∈ s₁, x ∈ s₂) →
      ∀ y ∈ nullableStep G s₁, y ∈ nullableStep G s₂ := by
    intro s₁ s₂ hsub y hy
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
    obtain ⟨hr'm, hr'a⟩ := List.mem_filter.mp hr'
    refine List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr'm, List.all_eq_true.mpr ?_⟩, rfl⟩
    intro s hs
    have hsb := List.all_eq_true.mp hr'a s hs
    cases s with
    | tm _ => simp at hsb
    | nt B => simp [hsub B (of_decide_eq_true hsb)]
  have hstep : ∀ s, (∀ x ∈ s, x ∈ allNTs G) →
      ∀ y ∈ nullableStep G s, y ∈ allNTs G := by
    intro s _ y hy
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
    exact lhs_mem_allNTs (List.mem_filter.mp hr').1
  have hfix := iterClosure_fixed (nullableStep G) (allNTs G) hmono hstep
    (allNTs G).length [] (fun _ h => absurd h List.not_mem_nil) (by simp)
  apply hfix
  refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, List.all_eq_true.mpr ?_⟩, rfl⟩
  intro s hs
  have h := hall s hs
  cases s with
  | tm _ => exact False.elim h
  | nt B => exact decide_eq_true h

/-- Completeness of `nullableSet`: if a sentential form `γ` yields `[]`, every symbol in `γ`
is a nonterminal in `nullableSet G`. -/
theorem yieldsN_nil_all_nullable {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} (h : YieldsN G k γ []) :
    ∀ s ∈ γ, match s with | Sym.tm _ => False | Sym.nt B => B ∈ nullableSet G := by
  generalize hw : ([] : List T) = w at h
  induction h with
  | nil => intro _ hs; cases hs
  | cons_tm a _ _ => cases hw
  | @cons_nt r hr _ _ γ w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨hw₁, hw₂⟩ := List.append_eq_nil_iff.mp hw.symm
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact nullableSet_closed hr (ih₁ hw₁.symm)
      · exact ih₂ hw₂.symm s hs'

/-- Exact characterization of `nullableSet G`: `A ∈ nullableSet G ↔ Yields G [Sym.nt A] []`. -/
theorem mem_nullableSet_iff {N T : Type} [DecidableEq N] {G : GreibCFG N T} {A : N} :
    A ∈ nullableSet G ↔ Yields G [Sym.nt A] [] := by
  constructor
  · exact nullableSet_sound
  · rintro ⟨k, hk⟩
    exact yieldsN_nil_all_nullable hk (Sym.nt A) (List.mem_cons_self ..)

/-- Enumerates all sub-strings of `γ` obtained by optionally dropping symbols satisfying `p`. -/
def dropNullables {N T : Type} (p : N → Bool) : List (Sym N T) → List (List (Sym N T))
  | [] => [[]]
  | Sym.tm a :: rest => (dropNullables p rest).map (Sym.tm a :: ·)
  | Sym.nt B :: rest =>
      let sub := dropNullables p rest
      sub.map (Sym.nt B :: ·) ++ if p B then sub else []

/-- If every symbol of `γ` is a nullable nonterminal, then `[] ∈ dropNullables p γ`. -/
theorem nil_mem_dropNullables {N T : Type} {p : N → Bool} :
    ∀ {γ : List (Sym N T)},
      (∀ s ∈ γ, match s with | Sym.tm _ => False | Sym.nt B => p B = true) →
      [] ∈ dropNullables p γ
  | [], _ => by simp [dropNullables]
  | Sym.tm a :: _, h => False.elim (h (Sym.tm a) (List.mem_cons_self ..))
  | Sym.nt B :: rest, h => by
      have hB : p B = true := h (Sym.nt B) (List.mem_cons_self ..)
      have hrest : [] ∈ dropNullables p rest :=
        nil_mem_dropNullables fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp [dropNullables, hB, hrest]

/-- If `γ' ∈ dropNullables (isNullable G) γ` and `Yields G γ' w`, then `Yields G γ w`. -/
theorem yields_of_mem_dropNullables {N T : Type} [DecidableEq N] {G : GreibCFG N T} :
    ∀ {γ γ' : List (Sym N T)} {w : List T},
      γ' ∈ dropNullables (isNullable G) γ → Yields G γ' w → Yields G γ w
  | [], γ', w, hmem, hy => by
      simp only [dropNullables, List.mem_singleton] at hmem
      subst hmem
      exact hy
  | Sym.tm a :: rest, γ', w, hmem, hy => by
      obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk⟩ := hy
      obtain ⟨w', rfl, hk'⟩ := yieldsN_cons_tm_iff.mp hk
      obtain ⟨k', hk''⟩ := yields_of_mem_dropNullables hδ ⟨k, hk'⟩
      exact ⟨k', .cons_tm a hk''⟩
  | Sym.nt B :: rest, γ', w, hmem, hy => by
      simp only [dropNullables, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨δ, hδ, rfl⟩ | hdrop
      · obtain ⟨k, hk⟩ := hy
        obtain ⟨k₁, k₂, w₁, w₂, _, rfl, h₁, h₂⟩ :=
          (yieldsN_append_iff (α := [Sym.nt B]) (β := δ)).mp hk
        obtain ⟨k₂', hk₂'⟩ := yields_of_mem_dropNullables hδ ⟨k₂, h₂⟩
        exact ⟨k₁ + k₂', h₁.append hk₂'⟩
      · split_ifs at hdrop with hB
        · have hBnull : Yields G [Sym.nt B] [] :=
            nullableSet_sound (of_decide_eq_true hB)
          obtain ⟨k₁, hk₁⟩ := hBnull
          obtain ⟨k₂, hk₂⟩ := yields_of_mem_dropNullables hdrop hy
          exact ⟨k₁ + k₂, by simpa using hk₁.append hk₂⟩
        · simp at hdrop

/-- Constructive `ε`-production elimination: drops nullable subsets of each RHS and filters
out empty RHSs. -/
def elimEps {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) : GreibCFG N T where
  start := G.start
  rules := (G.rules.flatMap fun r =>
    ((dropNullables (isNullable G) r.rhs).filter fun β => !β.isEmpty).map (Rule.mk r.lhs)).dedup

/-- `elimEps G` is always `ε`-free. -/
theorem elimEps_isEpsFree {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    IsEpsFree (elimEps G) := by
  intro r hr
  simp only [elimEps, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
  obtain ⟨r₀, _, β, ⟨_, hne⟩, rfl⟩ := hr
  simpa using hne

/-- Soundness of `elimEps`: every derivation in `elimEps G` lifts to a derivation in `G`. -/
theorem elimEps_yields_sound {N T : Type} [DecidableEq N] [DecidableEq T] {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T}
    (h : YieldsN (elimEps G) k γ w) : Yields G γ w := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons_tm a _ ih =>
      obtain ⟨k', hk'⟩ := ih
      exact ⟨k', .cons_tm a hk'⟩
  | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
      simp only [elimEps, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
      obtain ⟨r₀, hr₀, β, ⟨hβ, _⟩, rfl⟩ := hr
      obtain ⟨k₁, hk₁⟩ := yields_of_mem_dropNullables hβ ih₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      exact ⟨k₁ + k₂ + 1, .cons_nt hr₀ hk₁ hk₂⟩

/-- Completeness of `elimEps`: every nonempty derivation in `G` has a nonempty reduced form in
`dropNullables (isNullable G) γ` that derives the same word in `elimEps G`. -/
theorem elimEps_yields_complete {N T : Type} [DecidableEq N] [DecidableEq T] {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T}
    (h : YieldsN G k γ w) (hw : w ≠ []) :
    ∃ γ' ∈ dropNullables (isNullable G) γ, γ' ≠ [] ∧ Yields (elimEps G) γ' w := by
  induction h with
  | nil => exact absurd rfl hw
  | @cons_tm a k γ w' hγ ih =>
      by_cases hw' : w' = []
      · subst hw'
        have hnull : ∀ s ∈ γ, match s with | Sym.tm _ => False | Sym.nt B => isNullable G B = true := by
          intro s hs
          have h := yieldsN_nil_all_nullable hγ s hs
          cases s with
          | tm _ => exact False.elim h
          | nt B => exact decide_eq_true h
        refine ⟨[Sym.tm a], ?_, List.cons_ne_nil _ _, ⟨0, .cons_tm a .nil⟩⟩
        exact List.mem_map.mpr ⟨[], nil_mem_dropNullables hnull, rfl⟩
      · obtain ⟨γ', hγ', _, ⟨k', hk'⟩⟩ := ih hw'
        refine ⟨Sym.tm a :: γ', List.mem_map.mpr ⟨γ', hγ', rfl⟩, List.cons_ne_nil _ _,
          ⟨k', .cons_tm a hk'⟩⟩
  | @cons_nt r hr k₁ k₂ γ w₁ w₂ h₁ h₂ ih₁ ih₂ =>
      by_cases hw₁ : w₁ = []
      · subst hw₁
        simp only [List.nil_append] at hw ⊢
        have hr_null : r.lhs ∈ nullableSet G :=
          mem_nullableSet_iff.mpr ⟨k₁ + 1, yieldsN_single_nt_iff.mpr ⟨r, k₁, hr, rfl, rfl, h₁⟩⟩
        obtain ⟨γ', hγ', hγ'_ne, hy'⟩ := ih₂ hw
        refine ⟨γ', ?_, hγ'_ne, hy'⟩
        simp only [dropNullables, isNullable, decide_eq_true hr_null, ↓reduceIte, List.mem_append]
        exact Or.inr hγ'
      · obtain ⟨rhs', hrhs', hrhs'_ne, ⟨k₁', hk₁'⟩⟩ := ih₁ hw₁
        have hrule : Rule.mk r.lhs rhs' ∈ (elimEps G).rules := by
          simp only [elimEps, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter]
          refine ⟨r, hr, rhs', ⟨hrhs', ?_⟩, rfl⟩
          cases rhs' with
          | nil => exact absurd rfl hrhs'_ne
          | cons _ _ => rfl
        by_cases hw₂ : w₂ = []
        · subst hw₂
          simp only [List.append_nil]
          have hnull : ∀ s ∈ γ, match s with
              | Sym.tm _ => False
              | Sym.nt B => isNullable G B = true := by
            intro s hs
            have h := yieldsN_nil_all_nullable h₂ s hs
            cases s with
            | tm _ => exact False.elim h
            | nt B => exact decide_eq_true h
          refine ⟨[Sym.nt r.lhs], ?_, List.cons_ne_nil _ _,
            ⟨k₁' + 1, yieldsN_single_nt_iff.mpr ⟨Rule.mk r.lhs rhs', k₁', hrule, rfl, rfl, hk₁'⟩⟩⟩
          simp only [dropNullables, List.mem_append, List.mem_map]
          exact Or.inl ⟨[], nil_mem_dropNullables hnull, rfl⟩
        · obtain ⟨γ', hγ', _, ⟨k₂', hk₂'⟩⟩ := ih₂ hw₂
          refine ⟨Sym.nt r.lhs :: γ', ?_, List.cons_ne_nil _ _,
            ⟨k₁' + k₂' + 1, .cons_nt hrule hk₁' hk₂'⟩⟩
          simp only [dropNullables, List.mem_append, List.mem_map]
          exact Or.inl ⟨γ', hγ', rfl⟩

/-- `elimEps G` generates `lang G \ {[]}` exactly. -/
theorem lang_elimEps {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (elimEps G) = lang G \ {[]} := by
  ext w
  change w ∈ lang (elimEps G) ↔ w ∈ lang G ∧ w ≠ []
  simp only [mem_lang_iff_yields]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨elimEps_yields_sound hk,
      yieldsN_ne_nil_of_isEpsFree (elimEps_isEpsFree G) hk (List.cons_ne_nil _ _)⟩
  · rintro ⟨⟨k, hk⟩, hw⟩
    obtain ⟨γ', hγ', hγ'_ne, hy'⟩ := elimEps_yields_complete hk hw
    simp only [dropNullables, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hγ'
    rcases hγ' with rfl | hdrop
    · exact hy'
    · split_ifs at hdrop with hnull
      · simp only [List.mem_singleton] at hdrop
        exact absurd hdrop hγ'_ne
      · simp at hdrop

/-! ## Section 5: Constructive Unit-Production Elimination (`elimUnit`) -/

/-- One-step outgoing unit edges from nonterminal `A`: all `B` with a rule `A → B`. -/
def unitAdj {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A : N) : List N :=
  (G.rules.filterMap fun r =>
    if r.lhs = A then
      match r.rhs with
      | [Sym.nt B] => some B
      | _ => none
    else none).dedup

/-- One step of unit-reachability expansion from a set `S` of nonterminals. -/
def unitStep {N T : Type} [DecidableEq N] (G : GreibCFG N T) (S : List N) : List N :=
  S.flatMap (unitAdj G)

/-- All nonterminals reachable from `A` via zero or more unit productions `X → Y`. -/
def unitReach {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A : N) : List N :=
  iterClosure (unitStep G) (allNTs G).length [A]

/-- Reflexive-transitive closure of unit rules `X → Y` in `G`. -/
inductive UnitDerives {N T : Type} (G : GreibCFG N T) (A : N) : N → Prop where
  -- Reflexivity (`0` unit steps).
  | refl : UnitDerives G A A
  -- Extending by one unit rule `B → C`.
  | step {B C : N} :
      UnitDerives G A B → Rule.mk B [Sym.nt C] ∈ G.rules → UnitDerives G A C

/-- Transitivity of `UnitDerives`. -/
theorem UnitDerives.trans {N T : Type} {G : GreibCFG N T} {A B C : N}
    (h₁ : UnitDerives G A B) (h₂ : UnitDerives G B C) : UnitDerives G A C := by
  induction h₂ with
  | refl => exact h₁
  | step _ hr ih => exact .step ih hr

/-- Any unit chain `UnitDerives G A B` lifts a derivation from `B` to a derivation from `A`. -/
theorem UnitDerives.lift_yields {N T : Type} {G : GreibCFG N T} {A B : N} {w : List T}
    (hu : UnitDerives G A B) (hw : Yields G [Sym.nt B] w) : Yields G [Sym.nt A] w := by
  induction hu with
  | refl => exact hw
  | @step X Y _ hr ih =>
      obtain ⟨k, hk⟩ := hw
      apply ih
      exact ⟨k + 1, yieldsN_single_nt_iff.mpr ⟨Rule.mk X [Sym.nt Y], k, hr, rfl, rfl, hk⟩⟩

/-- `C ∈ unitAdj G B` iff `Rule.mk B [Sym.nt C] ∈ G.rules`. -/
theorem mem_unitAdj_iff {N T : Type} [DecidableEq N] {G : GreibCFG N T} {B C : N} :
    C ∈ unitAdj G B ↔ Rule.mk B [Sym.nt C] ∈ G.rules := by
  simp only [unitAdj, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    split_ifs at hmatch with hlhs
    · cases r with
      | mk lhs rhs =>
          dsimp only at hlhs hmatch
          subst hlhs
          cases rhs with
          | nil => simp at hmatch
          | cons s rest =>
              cases s with
              | tm _ => simp at hmatch
              | nt D =>
                  cases rest with
                  | nil =>
                      simp only [Option.some.injEq] at hmatch
                      subst hmatch
                      exact hr
                  | cons _ _ => simp at hmatch
  · intro hr
    exact ⟨Rule.mk B [Sym.nt C], hr, by simp⟩

/-- Soundness of `unitReach`: every `B ∈ unitReach G A` satisfies `UnitDerives G A B`. -/
theorem unitReach_sound {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {A B : N} (hB : B ∈ unitReach G A) : UnitDerives G A B := by
  have hiter : ∀ (n : Nat) (acc : List N),
      (∀ X ∈ acc, UnitDerives G A X) →
      ∀ X ∈ iterClosure (unitStep G) n acc, UnitDerives G A X := by
    intro n
    induction n with
    | zero =>
        intro acc hacc X hX
        exact hacc X (List.mem_dedup.mp hX)
    | succ n ih =>
        intro acc hacc X hX
        dsimp only [iterClosure] at hX
        apply ih _ _ X hX
        intro Y hY
        rcases List.mem_append.mp (List.mem_dedup.mp hY) with h1 | h2
        · exact hacc Y (List.mem_dedup.mp h1)
        · obtain ⟨Z, hZ, hZY⟩ := List.mem_flatMap.mp h2
          exact .step (hacc Z (List.mem_dedup.mp hZ)) (mem_unitAdj_iff.mp hZY)
  exact hiter _ [A] (fun X hX => by cases List.mem_singleton.mp hX; exact .refl) B hB

/-- Completeness of `unitReach`: if `A ∈ allNTs G` and `UnitDerives G A B`, then `B ∈ unitReach G A`. -/
theorem unitReach_complete {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {A B : N} (hA : A ∈ allNTs G) (hu : UnitDerives G A B) : B ∈ unitReach G A := by
  have hmono : ∀ s₁ s₂, (∀ x ∈ s₁, x ∈ s₂) → ∀ y ∈ unitStep G s₁, y ∈ unitStep G s₂ := by
    intro s₁ s₂ hsub y hy
    obtain ⟨z, hz, hzy⟩ := List.mem_flatMap.mp hy
    exact List.mem_flatMap.mpr ⟨z, hsub z hz, hzy⟩
  have hstep : ∀ s, (∀ x ∈ s, x ∈ allNTs G) → ∀ y ∈ unitStep G s, y ∈ allNTs G := by
    intro s _ y hy
    obtain ⟨z, _, hzy⟩ := List.mem_flatMap.mp hy
    exact rhs_nt_mem_allNTs (mem_unitAdj_iff.mp hzy) (List.mem_cons_self ..)
  have hfix := iterClosure_fixed (unitStep G) (allNTs G) hmono hstep
    (allNTs G).length [A] (fun x hx => by cases List.mem_singleton.mp hx; exact hA) (by omega)
  induction hu with
  | refl => exact subset_iterClosure (unitStep G) _ [A] (List.mem_cons_self ..)
  | @step X Y _ hr ih =>
      exact hfix Y (List.mem_flatMap.mpr ⟨X, ih, mem_unitAdj_iff.mpr hr⟩)

/-- Constructive unit-production elimination: replaces unit chains `A →* B → rhs` (with `rhs`
non-unit) by direct rules `A → rhs`. -/
def elimUnit {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) : GreibCFG N T where
  start := G.start
  rules := ((allNTs G).flatMap fun A =>
    (unitReach G A).flatMap fun B =>
      (G.rules.filter fun r => r.lhs = B && !isUnitRhs r.rhs).map fun r =>
        Rule.mk A r.rhs).dedup

/-- `elimUnit G` is always unit-free. -/
theorem elimUnit_isUnitFree {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    IsUnitFree (elimUnit G) := by
  intro r hr B hB
  simp only [elimUnit, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
  obtain ⟨A, _, C, _, r₀, ⟨_, _, hnu⟩, rfl⟩ := hr
  have : isUnitRhs r₀.rhs = true := (isUnitRhs_eq_true_iff r₀.rhs).mpr ⟨B, hB⟩
  rw [this] at hnu
  exact Bool.false_ne_true hnu.symm

/-- `elimUnit` preserves `ε`-freeness. -/
theorem elimUnit_isEpsFree {N T : Type} [DecidableEq N] [DecidableEq T] {G : GreibCFG N T}
    (heps : IsEpsFree G) : IsEpsFree (elimUnit G) := by
  intro r hr
  simp only [elimUnit, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
  obtain ⟨_, _, _, _, r₀, ⟨hr₀, _⟩, rfl⟩ := hr
  exact heps r₀ hr₀

/-- Soundness of `elimUnit`: every derivation in `elimUnit G` lifts to a derivation in `G`. -/
theorem elimUnit_yields_sound {N T : Type} [DecidableEq N] [DecidableEq T] {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T}
    (h : YieldsN (elimUnit G) k γ w) : Yields G γ w := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons_tm a _ ih =>
      obtain ⟨k', hk'⟩ := ih
      exact ⟨k', .cons_tm a hk'⟩
  | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
      simp only [elimUnit, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨A, _, B, hAB, r₀, ⟨hr₀, hBlhs, _⟩, rfl⟩ := hr
      obtain ⟨k₁, hk₁⟩ := ih₁
      have hB : Yields G [Sym.nt B] w₁ :=
        ⟨k₁ + 1, yieldsN_single_nt_iff.mpr ⟨r₀, k₁, hr₀, hBlhs, rfl, hk₁⟩⟩
      obtain ⟨kA, hkA⟩ := (unitReach_sound hAB).lift_yields hB
      obtain ⟨k₂, hk₂⟩ := ih₂
      exact ⟨kA + k₂, by simpa using hkA.append hk₂⟩

/-- Completeness of `elimUnit`: every derivation in `G` is simulated in `elimUnit G`. -/
theorem elimUnit_yields_complete {N T : Type} [DecidableEq N] [DecidableEq T] {G : GreibCFG N T} :
    ∀ (k : Nat) {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w → Yields (elimUnit G) γ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro γ
      induction γ with
      | nil =>
          intro w h
          rcases yieldsN_nil_iff.mp h with ⟨rfl, rfl⟩
          exact ⟨0, .nil⟩
      | cons s γ' ihγ =>
          intro w h
          cases s with
          | tm a =>
              obtain ⟨w', rfl, h'⟩ := yieldsN_cons_tm_iff.mp h
              obtain ⟨k', hk'⟩ := ihγ h'
              exact ⟨k', .cons_tm a hk'⟩
          | nt A =>
              obtain ⟨r, k₁, k₂, w₁, w₂, hr, rfl, rfl, rfl, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp h
              have hγ' : Yields (elimUnit G) γ' w₂ := ih k₂ (by omega) h₂
              have hA : Yields (elimUnit G) [Sym.nt r.lhs] w₁ := by
                by_cases hu : isUnitRhs r.rhs = true
                · obtain ⟨B, hB⟩ := (isUnitRhs_eq_true_iff r.rhs).mp hu
                  rw [hB] at h₁
                  obtain ⟨kB, hkB⟩ := ih k₁ (by omega) h₁
                  obtain ⟨rB, kB', hrB, hBlhs, _, hrB_yields⟩ := yieldsN_single_nt_iff.mp hkB
                  simp only [elimUnit, List.mem_dedup, List.mem_flatMap, List.mem_map,
                    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hrB
                  obtain ⟨A', _, C, hBC, r₀, ⟨hr₀, hClhs, hnu⟩, hrBeq⟩ := hrB
                  have hA'eq : A' = B := by rw [← hBlhs, ← hrBeq]
                  subst hA'eq
                  have hAC : UnitDerives G r.lhs C :=
                    (UnitDerives.step .refl (by rwa [← hB])).trans (unitReach_sound hBC)
                  have hr_mem : Rule.mk r.lhs r₀.rhs ∈ (elimUnit G).rules := by
                    simp only [elimUnit, List.mem_dedup, List.mem_flatMap, List.mem_map,
                      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨r.lhs, lhs_mem_allNTs hr, C, unitReach_complete (lhs_mem_allNTs hr) hAC,
                      r₀, ⟨hr₀, hClhs, hnu⟩, rfl⟩
                  rw [← hrBeq] at hrB_yields
                  exact ⟨kB' + 1, yieldsN_single_nt_iff.mpr
                    ⟨Rule.mk r.lhs r₀.rhs, kB', hr_mem, rfl, rfl, hrB_yields⟩⟩
                · have hnu : (!isUnitRhs r.rhs) = true := by
                    cases h : isUnitRhs r.rhs <;> simp_all
                  have hr_mem : Rule.mk r.lhs r.rhs ∈ (elimUnit G).rules := by
                    simp only [elimUnit, List.mem_dedup, List.mem_flatMap, List.mem_map,
                      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨r.lhs, lhs_mem_allNTs hr, r.lhs,
                      unitReach_complete (lhs_mem_allNTs hr) .refl,
                      r, ⟨hr, rfl, hnu⟩, rfl⟩
                  obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                  exact ⟨k₁' + 1, yieldsN_single_nt_iff.mpr
                    ⟨Rule.mk r.lhs r.rhs, k₁', hr_mem, rfl, rfl, hk₁'⟩⟩
              obtain ⟨kA, hkA⟩ := hA
              obtain ⟨k2, hk2⟩ := hγ'
              exact ⟨kA + k2, by simpa using hkA.append hk2⟩

/-- `elimUnit G` preserves the generated language identically. -/
theorem lang_elimUnit {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (elimUnit G) = lang G := by
  ext w
  simp only [mem_lang_iff_yields]
  constructor
  · rintro ⟨k, hk⟩; exact elimUnit_yields_sound hk
  · rintro ⟨k, hk⟩; exact elimUnit_yields_complete k hk

/-- Combined preprocessing: eliminates `ε`-productions followed by unit productions. -/
def cleanCFG {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) : GreibCFG N T :=
  elimUnit (elimEps G)

/-- `cleanCFG G` is both `ε`-free and unit-free. -/
theorem cleanCFG_isEpsFree_and_isUnitFree {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) : IsEpsFree (cleanCFG G) ∧ IsUnitFree (cleanCFG G) :=
  ⟨elimUnit_isEpsFree (elimEps_isEpsFree G), elimUnit_isUnitFree (elimEps G)⟩

/-- `cleanCFG G` generates `lang G \ {[]}` exactly. -/
theorem lang_cleanCFG {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (cleanCFG G) = lang G \ {[]} := by
  rw [cleanCFG, lang_elimUnit, lang_elimEps]

/-! ## Section 6: Leading-Nonterminal Rule Unfolding (`unfoldLeading`) -/

/-- Unfolds the leading nonterminal `B` of a single rule `A → B β` using all `B`-rules of `G`;
leaves non-nonterminal-leading rules unchanged. -/
def unfoldRule {N T : Type} [DecidableEq N] (G : GreibCFG N T) (r : Rule N T) : List (Rule N T) :=
  match r.rhs with
  | Sym.nt B :: β =>
      (G.rules.filter fun r₂ => r₂.lhs = B).map fun r₂ => Rule.mk r.lhs (r₂.rhs ++ β)
  | _ => [r]

/-- Simultaneously unfolds every rule satisfying predicate `p` in `G` by expanding its leading
nonterminal via all matching rules of `G`. -/
def unfoldLeading {N T : Type} [DecidableEq N] [DecidableEq T]
    (p : Rule N T → Bool) (G : GreibCFG N T) : GreibCFG N T where
  start := G.start
  rules := (G.rules.flatMap fun r => if p r then unfoldRule G r else [r]).dedup

/-- Membership characterization for rules in `unfoldLeading p G`. -/
theorem mem_unfoldLeading_rules_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    {p : Rule N T → Bool} {G : GreibCFG N T} {r' : Rule N T} :
    r' ∈ (unfoldLeading p G).rules ↔
      (∃ r ∈ G.rules, p r = false ∧ r' = r) ∨
      (∃ r ∈ G.rules, p r = true ∧
        ((∀ B β, r.rhs ≠ Sym.nt B :: β) ∧ r' = r ∨
         ∃ B β r₂, r.rhs = Sym.nt B :: β ∧ r₂ ∈ G.rules ∧ r₂.lhs = B ∧
           r' = Rule.mk r.lhs (r₂.rhs ++ β))) := by
  simp only [unfoldLeading, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hmem⟩
    cases hp : p r
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      exact Or.inl ⟨r, hr, hp, hmem⟩
    · simp only [hp, ↓reduceIte, unfoldRule] at hmem
      right
      refine ⟨r, hr, hp, ?_⟩
      cases hrhs : r.rhs with
      | nil =>
          simp only [hrhs, List.mem_singleton] at hmem
          exact Or.inl ⟨fun _ _ h => List.cons_ne_nil _ _ h.symm, hmem⟩
      | cons s β =>
          cases s with
          | tm a =>
              simp only [hrhs, List.mem_singleton] at hmem
              refine Or.inl ⟨fun _ _ h => ?_, hmem⟩
              cases h
          | nt B =>
              simp only [hrhs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
              obtain ⟨r₂, ⟨hr₂, hB⟩, rfl⟩ := hmem
              exact Or.inr ⟨B, β, r₂, rfl, hr₂, hB, rfl⟩
  · rintro (⟨r, hr, hp, hreq⟩ | ⟨r, hr, hp, hcase⟩)
    · subst hreq
      exact ⟨r', hr, by simp [hp]⟩
    · refine ⟨r, hr, ?_⟩
      simp only [hp, ↓reduceIte, unfoldRule]
      rcases hcase with ⟨hnot, hreq⟩ | ⟨B, β, r₂, hrhs, hr₂, hB, hreq⟩
      · subst hreq
        cases hrhs : r'.rhs with
        | nil => simp
        | cons s β =>
            cases s with
            | tm a => simp
            | nt B => exact absurd hrhs (hnot B β)
      · subst hreq
        rw [hrhs]
        exact List.mem_map.mpr ⟨r₂, List.mem_filter.mpr ⟨hr₂, decide_eq_true hB⟩, rfl⟩

/-- `unfoldLeading` preserves `ε`-freeness unconditionally. -/
theorem unfoldLeading_isEpsFree {N T : Type} [DecidableEq N] [DecidableEq T]
    {p : Rule N T → Bool} {G : GreibCFG N T} (heps : IsEpsFree G) :
    IsEpsFree (unfoldLeading p G) := by
  intro r' hr'
  rcases mem_unfoldLeading_rules_iff.mp hr' with
    ⟨r, hr, _, hreq⟩ | ⟨r, hr, _, ⟨_, hreq⟩ | ⟨B, β, r₂, _, hr₂, _, hreq⟩⟩
  · subst hreq; exact heps r' hr
  · subst hreq; exact heps r' hr
  · subst hreq
    intro hnil
    exact heps r₂ hr₂ (List.append_eq_nil_iff.mp hnil).1

/-- Soundness of `unfoldLeading`: every derivation in `unfoldLeading p G` lifts to `G`. -/
theorem unfoldLeading_yields_sound {N T : Type} [DecidableEq N] [DecidableEq T]
    {p : Rule N T → Bool} {G : GreibCFG N T}
    {k : Nat} {γ : List (Sym N T)} {w : List T}
    (h : YieldsN (unfoldLeading p G) k γ w) : Yields G γ w := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons_tm a _ ih =>
      obtain ⟨k', hk'⟩ := ih
      exact ⟨k', .cons_tm a hk'⟩
  | @cons_nt r' hr' _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁⟩ := ih₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      rcases mem_unfoldLeading_rules_iff.mp hr' with
        ⟨r, hr, _, hreq⟩ | ⟨r, hr, _, ⟨_, hreq⟩ | ⟨B, β, r₂, hrhs, hr₂, hB, hreq⟩⟩
      · subst hreq; exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
      · subst hreq; exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
      · subst hreq
        obtain ⟨ka, kb, wa, wb, _, rfl, ha, hb⟩ := yieldsN_append_iff.mp hk₁
        have hB_yields : YieldsN G (ka + kb + 1) (Sym.nt B :: β) (wa ++ wb) := by
          subst hB
          exact .cons_nt hr₂ ha hb
        rw [← hrhs] at hB_yields
        exact ⟨(ka + kb + 1) + k₂ + 1, .cons_nt hr hB_yields hk₂⟩

/-- Completeness of `unfoldLeading`: every derivation in `G` is simulated in `unfoldLeading p G`,
unconditionally for any selection predicate `p`. -/
theorem unfoldLeading_yields_complete {N T : Type} [DecidableEq N] [DecidableEq T]
    {p : Rule N T → Bool} {G : GreibCFG N T} :
    ∀ (k : Nat) {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w → Yields (unfoldLeading p G) γ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro γ
      induction γ with
      | nil =>
          intro w h
          rcases yieldsN_nil_iff.mp h with ⟨rfl, rfl⟩
          exact ⟨0, .nil⟩
      | cons s γ' ihγ =>
          intro w h
          cases s with
          | tm a =>
              obtain ⟨w', rfl, h'⟩ := yieldsN_cons_tm_iff.mp h
              obtain ⟨k', hk'⟩ := ihγ h'
              exact ⟨k', .cons_tm a hk'⟩
          | nt A =>
              obtain ⟨r, k₁, k₂, w₁, w₂, hr, rfl, rfl, rfl, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp h
              obtain ⟨k₂', hk₂'⟩ := ih k₂ (by omega) h₂
              cases hp : p r
              · obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                have hr' : r ∈ (unfoldLeading p G).rules :=
                  mem_unfoldLeading_rules_iff.mpr (Or.inl ⟨r, hr, hp, rfl⟩)
                exact ⟨k₁' + k₂' + 1, .cons_nt hr' hk₁' hk₂'⟩
              · cases hrhs : r.rhs with
                | nil =>
                    rw [hrhs] at h₁
                    obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                    have hr' : r ∈ (unfoldLeading p G).rules :=
                      mem_unfoldLeading_rules_iff.mpr
                        (Or.inr ⟨r, hr, hp,
                          Or.inl ⟨(fun _ _ h => by rw [hrhs] at h; cases h), rfl⟩⟩)
                    rw [← hrhs] at hk₁'
                    exact ⟨k₁' + k₂' + 1, .cons_nt hr' hk₁' hk₂'⟩
                | cons s₀ β =>
                    cases s₀ with
                    | tm a =>
                        obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                        have hr' : r ∈ (unfoldLeading p G).rules :=
                          mem_unfoldLeading_rules_iff.mpr
                            (Or.inr ⟨r, hr, hp,
                              Or.inl ⟨(fun _ _ h => by rw [hrhs] at h; cases h), rfl⟩⟩)
                        exact ⟨k₁' + k₂' + 1, .cons_nt hr' hk₁' hk₂'⟩
                    | nt B =>
                        rw [hrhs] at h₁
                        obtain ⟨r₂, ka, kb, wa, wb, hr₂, hB, rfl, rfl, ha, hb⟩ :=
                          yieldsN_cons_nt_iff.mp h₁
                        obtain ⟨ka', hka'⟩ := ih ka (by omega) ha
                        obtain ⟨kb', hkb'⟩ := ih kb (by omega) hb
                        have hr' : Rule.mk r.lhs (r₂.rhs ++ β) ∈ (unfoldLeading p G).rules :=
                          mem_unfoldLeading_rules_iff.mpr
                            (Or.inr ⟨r, hr, hp, Or.inr ⟨B, β, r₂, hrhs, hr₂, hB, rfl⟩⟩)
                        exact ⟨(ka' + kb') + k₂' + 1, .cons_nt hr' (hka'.append hkb') hk₂'⟩

/-- `unfoldLeading p G` preserves `Yields` for every sentential form `γ` unconditionally. -/
theorem unfoldLeading_yields_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    {p : Rule N T → Bool} {G : GreibCFG N T} {γ : List (Sym N T)} {w : List T} :
    Yields (unfoldLeading p G) γ w ↔ Yields G γ w :=
  ⟨fun ⟨_, h⟩ => unfoldLeading_yields_sound h, fun ⟨k, h⟩ => unfoldLeading_yields_complete k h⟩

/-- `unfoldLeading p G` preserves the generated language identically, without side conditions. -/
theorem lang_unfoldLeading {N T : Type} [DecidableEq N] [DecidableEq T]
    (p : Rule N T → Bool) (G : GreibCFG N T) :
    lang (unfoldLeading p G) = lang G := by
  ext w
  rw [mem_lang_iff_yields, mem_lang_iff_yields]
  exact unfoldLeading_yields_iff

/-! ## Section 7: Direct Left-Recursion Elimination (`elimDirectLeftRec`) -/

/-- Extracts all tails `α` of direct left-recursive rules `A → A α` in `G`. -/
def directLeftRecTails {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A : N) :
    List (List (Sym N T)) :=
  G.rules.filterMap fun r =>
    if r.lhs = A then
      match r.rhs with
      | Sym.nt B :: α => if B = A then some α else none
      | _ => none
    else none

/-- Extracts all right-hand sides `β` of `A`-rules in `G` that do not begin with `Sym.nt A`. -/
def nonDirectLeftRecRhss {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A : N) :
    List (List (Sym N T)) :=
  G.rules.filterMap fun r =>
    if r.lhs = A then
      match r.rhs with
      | Sym.nt B :: _ => if B = A then none else some r.rhs
      | _ => some r.rhs
    else none

/-- Membership characterization for `directLeftRecTails G A`. -/
theorem mem_directLeftRecTails_iff {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {A : N} {α : List (Sym N T)} :
    α ∈ directLeftRecTails G A ↔ Rule.mk A (Sym.nt A :: α) ∈ G.rules := by
  simp only [directLeftRecTails, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    split_ifs at h with hlhs
    · cases r with
      | mk lhs rhs =>
          dsimp only at hlhs h
          subst hlhs
          cases rhs with
          | nil => simp at h
          | cons s rest =>
              cases s with
              | tm _ => simp at h
              | nt B =>
                  dsimp only at h
                  split_ifs at h with hBA
                  · subst hBA
                    simp only [Option.some.injEq] at h
                    subst h
                    exact hr
  · intro hr
    exact ⟨Rule.mk A (Sym.nt A :: α), hr, by simp⟩

/-- Membership characterization for `nonDirectLeftRecRhss G A`. -/
theorem mem_nonDirectLeftRecRhss_iff {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {A : N} {β : List (Sym N T)} :
    β ∈ nonDirectLeftRecRhss G A ↔
      Rule.mk A β ∈ G.rules ∧ ∀ α, β ≠ Sym.nt A :: α := by
  simp only [nonDirectLeftRecRhss, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    split_ifs at h with hlhs
    · cases r with
      | mk lhs rhs =>
          dsimp only at hlhs h
          subst hlhs
          cases rhs with
          | nil =>
              simp only [Option.some.injEq] at h
              subst h
              exact ⟨hr, fun _ h' => List.cons_ne_nil _ _ h'.symm⟩
          | cons s rest =>
              cases s with
              | tm a =>
                  simp only [Option.some.injEq] at h
                  subst h
                  exact ⟨hr, fun _ h' => by cases h'⟩
              | nt B =>
                  dsimp only at h
                  split_ifs at h with hBA
                  · simp only [Option.some.injEq] at h
                    subst h
                    exact ⟨hr, fun _ h' => hBA (Sym.nt.inj (List.cons.inj h').1)⟩
  · rintro ⟨hr, hnot⟩
    refine ⟨Rule.mk A β, hr, ?_⟩
    cases β with
    | nil => simp
    | cons s rest =>
        cases s with
        | tm a => simp
        | nt B =>
            have hne : B ≠ A := fun h => hnot rest (by rw [h])
            simp [hne]

/-- Eliminates direct left recursion on nonterminal `A` using fresh auxiliary nonterminal `A'`:
replaces `A → A α_i | β_j` by `A → β_j | β_j A'` and `A' → α_i | α_i A'`. -/
def elimDirectLeftRec {N T : Type} [DecidableEq N] [DecidableEq T]
    (A A' : N) (G : GreibCFG N T) : GreibCFG N T where
  start := G.start
  rules :=
    let others := G.rules.filter fun r => r.lhs ≠ A
    let alphas := directLeftRecTails G A
    let betas := nonDirectLeftRecRhss G A
    let aRules := betas.flatMap fun β => [Rule.mk A β, Rule.mk A (β ++ [Sym.nt A'])]
    let a'Rules := alphas.flatMap fun α => [Rule.mk A' α, Rule.mk A' (α ++ [Sym.nt A'])]
    (others ++ aRules ++ a'Rules).dedup

/-- Exact membership characterization for rules of `elimDirectLeftRec A A' G`. -/
theorem mem_elimDirectLeftRec_rules_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    {A A' : N} {G : GreibCFG N T} {r : Rule N T} :
    r ∈ (elimDirectLeftRec A A' G).rules ↔
      (r ∈ G.rules ∧ r.lhs ≠ A) ∨
      (∃ β, Rule.mk A β ∈ G.rules ∧ (∀ α, β ≠ Sym.nt A :: α) ∧
        (r = Rule.mk A β ∨ r = Rule.mk A (β ++ [Sym.nt A']))) ∨
      (∃ α, Rule.mk A (Sym.nt A :: α) ∈ G.rules ∧
        (r = Rule.mk A' α ∨ r = Rule.mk A' (α ++ [Sym.nt A']))) := by
  simp only [elimDirectLeftRec, List.mem_dedup, List.mem_append, List.mem_filter,
    decide_eq_true_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    mem_nonDirectLeftRecRhss_iff, mem_directLeftRecTails_iff, and_assoc, or_assoc]

/-- Nonempty chain of direct left-recursive tails `α₁ ++ … ++ α_m` (`m ≥ 1`) for `A` in `G`. -/
inductive TailChain {N T : Type} (G : GreibCFG N T) (A : N) : List T → Prop where
  -- A single direct left-recursive tail `A → A α` yielding `w`.
  | single {α : List (Sym N T)} {w : List T} :
      Rule.mk A (Sym.nt A :: α) ∈ G.rules → Yields G α w → TailChain G A w
  -- Prepending one more tail `A → A α` before an existing tail chain.
  | cons {α : List (Sym N T)} {w₁ w₂ : List T} :
      Rule.mk A (Sym.nt A :: α) ∈ G.rules → Yields G α w₁ →
      TailChain G A w₂ → TailChain G A (w₁ ++ w₂)

/-- Appending any `TailChain G A w₁` to an `A`-derivation of `w₀` yields an `A`-derivation
of `w₀ ++ w₁` in `G`. -/
theorem TailChain.lift_yields {N T : Type} {G : GreibCFG N T} {A : N} {w₀ w₁ : List T}
    (h₀ : Yields G [Sym.nt A] w₀) (hc : TailChain G A w₁) :
    Yields G [Sym.nt A] (w₀ ++ w₁) := by
  induction hc generalizing w₀ with
  | @single α w hr hα =>
      obtain ⟨k₀, hk₀⟩ := h₀
      obtain ⟨kα, hkα⟩ := hα
      have hbody : YieldsN G (k₀ + kα) (Sym.nt A :: α) (w₀ ++ w) := by
        simpa using hk₀.append hkα
      exact ⟨(k₀ + kα) + 1, yieldsN_single_nt_iff.mpr
        ⟨Rule.mk A (Sym.nt A :: α), k₀ + kα, hr, rfl, rfl, hbody⟩⟩
  | @cons α wa wb hr hα _ ih =>
      obtain ⟨k₀, hk₀⟩ := h₀
      obtain ⟨ka, hka⟩ := hα
      have hbody : YieldsN G (k₀ + ka) (Sym.nt A :: α) (w₀ ++ wa) := by
        simpa using hk₀.append hka
      have hstep : Yields G [Sym.nt A] (w₀ ++ wa) :=
        ⟨(k₀ + ka) + 1, yieldsN_single_nt_iff.mpr
          ⟨Rule.mk A (Sym.nt A :: α), k₀ + ka, hr, rfl, rfl, hbody⟩⟩
      simpa [List.append_assoc] using ih hstep

/-- Semantic interpretation of a single symbol in `elimDirectLeftRec A A' G` back into `G`. -/
private def InterpSym {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A A' : N) :
    Sym N T → List T → Prop
  | Sym.tm a, w => w = [a]
  | Sym.nt X, w => if X = A' then TailChain G A w else Yields G [Sym.nt X] w

/-- Semantic interpretation of a sentential form in `elimDirectLeftRec A A' G` back into `G`. -/
private inductive InterpList {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A A' : N) :
    List (Sym N T) → List T → Prop where
  | nil : InterpList G A A' [] []
  | cons {s : Sym N T} {γ : List (Sym N T)} {w₁ w₂ : List T} :
      InterpSym G A A' s w₁ → InterpList G A A' γ w₂ →
      InterpList G A A' (s :: γ) (w₁ ++ w₂)

private theorem interpList_append_iff {N T : Type} [DecidableEq N] {G : GreibCFG N T} {A A' : N} :
    ∀ {γ₁ γ₂ : List (Sym N T)} {w : List T},
      InterpList G A A' (γ₁ ++ γ₂) w ↔
        ∃ w₁ w₂, w = w₁ ++ w₂ ∧ InterpList G A A' γ₁ w₁ ∧ InterpList G A A' γ₂ w₂
  | [], γ₂, w => by
      constructor
      · intro h; exact ⟨[], w, rfl, .nil, h⟩
      · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩; cases h₁; simpa using h₂
  | s :: γ₁, γ₂, w => by
      constructor
      · intro h
        cases h with
        | cons hs hrest =>
            obtain ⟨wa, wb, rfl, h₁, h₂⟩ := (interpList_append_iff (γ₁ := γ₁) (γ₂ := γ₂)).mp hrest
            exact ⟨_ ++ wa, wb, by simp [List.append_assoc], .cons hs h₁, h₂⟩
      · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
        cases h₁ with
        | cons hs h₁' =>
            rw [List.append_assoc]
            exact .cons hs ((interpList_append_iff (γ₁ := γ₁) (γ₂ := γ₂)).mpr
              ⟨_, w₂, rfl, h₁', h₂⟩)

private theorem interpList_to_yields {N T : Type} [DecidableEq N] {G : GreibCFG N T} {A A' : N} :
    ∀ {γ : List (Sym N T)} {w : List T},
      Sym.nt A' ∉ γ → InterpList G A A' γ w → Yields G γ w
  | [], _, _, h => by cases h; exact ⟨0, .nil⟩
  | Sym.tm a :: γ, _, hnot, h => by
      cases h with
      | cons hs hrest =>
          simp only [InterpSym] at hs
          subst hs
          obtain ⟨k, hk⟩ := interpList_to_yields (fun hm => hnot (List.mem_cons_of_mem _ hm)) hrest
          exact ⟨k, .cons_tm a hk⟩
  | Sym.nt X :: γ, _, hnot, h => by
      cases h with
      | cons hs hrest =>
          have hne : X ≠ A' := fun heq => hnot (by rw [heq]; exact List.mem_cons_self ..)
          simp only [InterpSym, hne, ↓reduceIte] at hs
          obtain ⟨k₁, hk₁⟩ := hs
          obtain ⟨k₂, hk₂⟩ := interpList_to_yields (fun hm => hnot (List.mem_cons_of_mem _ hm)) hrest
          exact ⟨k₁ + k₂, by simpa using hk₁.append hk₂⟩

/-- Soundness of `elimDirectLeftRec`: any derivation in `elimDirectLeftRec A A' G` from a
sentential form free of `A'` lifts to a derivation in `G`. -/
theorem elimDirectLeftRec_yields_sound {N T : Type} [DecidableEq N] [DecidableEq T]
    {A A' : N} {G : GreibCFG N T}
    (hfresh : A' ∉ allNTs G) (hne : A' ≠ A)
    {k : Nat} {γ : List (Sym N T)} {w : List T}
    (hγ : Sym.nt A' ∉ γ) (h : YieldsN (elimDirectLeftRec A A' G) k γ w) :
    Yields G γ w := by
  have hmain : ∀ {k : Nat} {δ : List (Sym N T)} {v : List T},
      YieldsN (elimDirectLeftRec A A' G) k δ v → InterpList G A A' δ v := by
    intro k δ v hd
    induction hd with
    | nil => exact .nil
    | cons_tm a _ ih => exact .cons (s := Sym.tm a) rfl ih
    | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
        refine .cons ?_ ih₂
        rcases mem_elimDirectLeftRec_rules_iff.mp hr with
          ⟨hrG, _⟩ | ⟨β, hβG, _, hreq⟩ | ⟨α, hαG, hreq⟩
        · have hlhs : r.lhs ≠ A' := fun heq => hfresh (heq ▸ lhs_mem_allNTs hrG)
          have hnot : Sym.nt A' ∉ r.rhs := fun hm => hfresh (rhs_nt_mem_allNTs hrG hm)
          simp only [InterpSym, hlhs, ↓reduceIte]
          obtain ⟨k₁, hk₁⟩ := interpList_to_yields hnot ih₁
          exact ⟨k₁ + 1, yieldsN_single_nt_iff.mpr ⟨r, k₁, hrG, rfl, rfl, hk₁⟩⟩
        · have hnot : Sym.nt A' ∉ β := fun hm => hfresh (rhs_nt_mem_allNTs hβG hm)
          rcases hreq with rfl | rfl
          · simp only [InterpSym, hne.symm, ↓reduceIte]
            obtain ⟨k₁, hk₁⟩ := interpList_to_yields hnot ih₁
            exact ⟨k₁ + 1, yieldsN_single_nt_iff.mpr ⟨Rule.mk A β, k₁, hβG, rfl, rfl, hk₁⟩⟩
          · simp only [InterpSym, hne.symm, ↓reduceIte]
            obtain ⟨u, v', rfl, hu, hv⟩ := interpList_append_iff.mp ih₁
            obtain ⟨ku, hku⟩ := interpList_to_yields hnot hu
            have hAu : Yields G [Sym.nt A] u :=
              ⟨ku + 1, yieldsN_single_nt_iff.mpr ⟨Rule.mk A β, ku, hβG, rfl, rfl, hku⟩⟩
            cases hv with
            | cons hA' hnil =>
                cases hnil
                simp only [InterpSym, ↓reduceIte] at hA'
                simpa using hA'.lift_yields hAu
        · have hnot : Sym.nt A' ∉ α := fun hm =>
            hfresh (rhs_nt_mem_allNTs hαG (List.mem_cons_of_mem _ hm))
          rcases hreq with rfl | rfl
          · simp only [InterpSym, ↓reduceIte]
            exact .single hαG (interpList_to_yields hnot ih₁)
          · simp only [InterpSym, ↓reduceIte]
            obtain ⟨u, v', rfl, hu, hv⟩ := interpList_append_iff.mp ih₁
            cases hv with
            | cons hA' hnil =>
                cases hnil
                simp only [InterpSym, ↓reduceIte] at hA'
                simpa using TailChain.cons hαG (interpList_to_yields hnot hu) hA'
  exact interpList_to_yields hγ (hmain h)

/-- Helper: appending a left-recursive tail `α` to an `A'`-derivation in `elimDirectLeftRec`. -/
private theorem elimDirectLeftRec_A'_append_tail {N T : Type} [DecidableEq N] [DecidableEq T]
    {A A' : N} {G : GreibCFG N T} (hfresh : A' ∉ allNTs G) (hne : A' ≠ A)
    {α : List (Sym N T)} (hα : Rule.mk A (Sym.nt A :: α) ∈ G.rules) {w₂ : List T}
    (hw₂ : Yields (elimDirectLeftRec A A' G) α w₂) :
    ∀ (m : Nat) {u : List T},
      YieldsN (elimDirectLeftRec A A' G) m [Sym.nt A'] u →
      Yields (elimDirectLeftRec A A' G) [Sym.nt A'] (u ++ w₂) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro u hu
      obtain ⟨r, k', hr, hlhs, rfl, hk'⟩ := yieldsN_single_nt_iff.mp hu
      rcases mem_elimDirectLeftRec_rules_iff.mp hr with
        ⟨hrG, _⟩ | ⟨β, _, _, rfl | rfl⟩ | ⟨α₀, hα₀, rfl | rfl⟩
      · exact absurd (hlhs ▸ lhs_mem_allNTs hrG) hfresh
      · exact absurd hlhs.symm hne
      · exact absurd hlhs.symm hne
      · have hr_ext : Rule.mk A' (α₀ ++ [Sym.nt A']) ∈ (elimDirectLeftRec A A' G).rules :=
          mem_elimDirectLeftRec_rules_iff.mpr (Or.inr (Or.inr ⟨α₀, hα₀, Or.inr rfl⟩))
        have hr_tail : Rule.mk A' α ∈ (elimDirectLeftRec A A' G).rules :=
          mem_elimDirectLeftRec_rules_iff.mpr (Or.inr (Or.inr ⟨α, hα, Or.inl rfl⟩))
        obtain ⟨k₂, hk₂⟩ := hw₂
        have hA'₂ : YieldsN (elimDirectLeftRec A A' G) (k₂ + 1) [Sym.nt A'] w₂ :=
          yieldsN_single_nt_iff.mpr ⟨Rule.mk A' α, k₂, hr_tail, rfl, rfl, hk₂⟩
        exact ⟨(k' + (k₂ + 1)) + 1, yieldsN_single_nt_iff.mpr
          ⟨Rule.mk A' (α₀ ++ [Sym.nt A']), k' + (k₂ + 1), hr_ext, rfl, rfl, hk'.append hA'₂⟩⟩
      · obtain ⟨k₁, k₂, u₁, u₂, rfl, rfl, h₁, h₂⟩ := yieldsN_append_iff.mp hk'
        obtain ⟨k₂', hk₂'⟩ := ih k₂ (by omega) h₂
        rw [List.append_assoc]
        exact ⟨(k₁ + k₂') + 1, yieldsN_single_nt_iff.mpr
          ⟨Rule.mk A' (α₀ ++ [Sym.nt A']), k₁ + k₂', hr, rfl, rfl, h₁.append hk₂'⟩⟩

/-- Helper: appending a left-recursive tail `α` to an `A`-derivation in `elimDirectLeftRec`. -/
private theorem elimDirectLeftRec_A_append_tail {N T : Type} [DecidableEq N] [DecidableEq T]
    {A A' : N} {G : GreibCFG N T} (hfresh : A' ∉ allNTs G) (hne : A' ≠ A)
    {α : List (Sym N T)} (hα : Rule.mk A (Sym.nt A :: α) ∈ G.rules) {w₁ w₂ : List T}
    (hw₁ : Yields (elimDirectLeftRec A A' G) [Sym.nt A] w₁)
    (hw₂ : Yields (elimDirectLeftRec A A' G) α w₂) :
    Yields (elimDirectLeftRec A A' G) [Sym.nt A] (w₁ ++ w₂) := by
  obtain ⟨m, hm⟩ := hw₁
  obtain ⟨r, k', hr, hlhs, rfl, hk'⟩ := yieldsN_single_nt_iff.mp hm
  rcases mem_elimDirectLeftRec_rules_iff.mp hr with
    ⟨_, hneA⟩ | ⟨β, hβG, hβnot, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
  · exact absurd hlhs hneA
  · have hr_ext : Rule.mk A (β ++ [Sym.nt A']) ∈ (elimDirectLeftRec A A' G).rules :=
      mem_elimDirectLeftRec_rules_iff.mpr (Or.inr (Or.inl ⟨β, hβG, hβnot, Or.inr rfl⟩))
    have hr_tail : Rule.mk A' α ∈ (elimDirectLeftRec A A' G).rules :=
      mem_elimDirectLeftRec_rules_iff.mpr (Or.inr (Or.inr ⟨α, hα, Or.inl rfl⟩))
    obtain ⟨k₂, hk₂⟩ := hw₂
    have hA'₂ : YieldsN (elimDirectLeftRec A A' G) (k₂ + 1) [Sym.nt A'] w₂ :=
      yieldsN_single_nt_iff.mpr ⟨Rule.mk A' α, k₂, hr_tail, rfl, rfl, hk₂⟩
    exact ⟨(k' + (k₂ + 1)) + 1, yieldsN_single_nt_iff.mpr
      ⟨Rule.mk A (β ++ [Sym.nt A']), k' + (k₂ + 1), hr_ext, rfl, rfl, hk'.append hA'₂⟩⟩
  · obtain ⟨k₁, k₂, u₁, u₂, rfl, rfl, h₁, h₂⟩ := yieldsN_append_iff.mp hk'
    obtain ⟨k₂', hk₂'⟩ := elimDirectLeftRec_A'_append_tail hfresh hne hα hw₂ k₂ h₂
    rw [List.append_assoc]
    exact ⟨(k₁ + k₂') + 1, yieldsN_single_nt_iff.mpr
      ⟨Rule.mk A (β ++ [Sym.nt A']), k₁ + k₂', hr, rfl, rfl, h₁.append hk₂'⟩⟩
  · exact absurd hlhs hne
  · exact absurd hlhs hne

/-- Completeness of `elimDirectLeftRec`: every derivation in `G` is simulated in
`elimDirectLeftRec A A' G`. -/
theorem elimDirectLeftRec_yields_complete {N T : Type} [DecidableEq N] [DecidableEq T]
    {A A' : N} {G : GreibCFG N T} (hfresh : A' ∉ allNTs G) (hne : A' ≠ A) :
    ∀ (k : Nat) {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w → Yields (elimDirectLeftRec A A' G) γ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro γ
      induction γ with
      | nil =>
          intro w h
          rcases yieldsN_nil_iff.mp h with ⟨rfl, rfl⟩
          exact ⟨0, .nil⟩
      | cons s γ' ihγ =>
          intro w h
          cases s with
          | tm a =>
              obtain ⟨w', rfl, h'⟩ := yieldsN_cons_tm_iff.mp h
              obtain ⟨k', hk'⟩ := ihγ h'
              exact ⟨k', .cons_tm a hk'⟩
          | nt X =>
              obtain ⟨r, k₁, k₂, w₁, w₂, hr, rfl, rfl, rfl, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp h
              obtain ⟨k₂', hk₂'⟩ := ih k₂ (by omega) h₂
              have hX : Yields (elimDirectLeftRec A A' G) [Sym.nt r.lhs] w₁ := by
                by_cases hA : r.lhs = A
                · subst hA
                  cases hrhs : r.rhs with
                  | nil =>
                      obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                      have hr' : Rule.mk r.lhs [] ∈ (elimDirectLeftRec r.lhs A' G).rules :=
                        mem_elimDirectLeftRec_rules_iff.mpr
                          (Or.inr (Or.inl ⟨[], hrhs ▸ hr, fun _ h => List.cons_ne_nil _ _ h.symm,
                            Or.inl rfl⟩))
                      rw [hrhs] at hk₁'
                      exact ⟨k₁' + 1, yieldsN_single_nt_iff.mpr
                        ⟨Rule.mk r.lhs [], k₁', hr', rfl, rfl, hk₁'⟩⟩
                  | cons s₀ α =>
                      cases s₀ with
                      | tm a =>
                          obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                          have hr' : Rule.mk r.lhs (Sym.tm a :: α) ∈
                              (elimDirectLeftRec r.lhs A' G).rules :=
                            mem_elimDirectLeftRec_rules_iff.mpr
                              (Or.inr (Or.inl ⟨Sym.tm a :: α, hrhs ▸ hr,
                                (fun _ h => by injection h with h1; cases h1), Or.inl rfl⟩))
                          rw [hrhs] at hk₁'
                          exact ⟨k₁' + 1, yieldsN_single_nt_iff.mpr
                            ⟨Rule.mk r.lhs (Sym.tm a :: α), k₁', hr', rfl, rfl, hk₁'⟩⟩
                      | nt B =>
                          by_cases hB : B = r.lhs
                          · subst hB
                            rw [hrhs] at h₁
                            obtain ⟨ka, kb, wa, wb, rfl, rfl, ha, hb⟩ :=
                              (yieldsN_append_iff (α := [Sym.nt r.lhs]) (β := α)).mp h₁
                            have hwa := ih ka (by omega) ha
                            have hwb := ih kb (by omega) hb
                            exact elimDirectLeftRec_A_append_tail hfresh hne (hrhs ▸ hr) hwa hwb
                          · obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                            have hr' : Rule.mk r.lhs (Sym.nt B :: α) ∈
                                (elimDirectLeftRec r.lhs A' G).rules :=
                              mem_elimDirectLeftRec_rules_iff.mpr
                                (Or.inr (Or.inl ⟨Sym.nt B :: α, hrhs ▸ hr,
                                  fun _ h => hB (Sym.nt.inj (List.cons.inj h).1), Or.inl rfl⟩))
                            rw [hrhs] at hk₁'
                            exact ⟨k₁' + 1, yieldsN_single_nt_iff.mpr
                              ⟨Rule.mk r.lhs (Sym.nt B :: α), k₁', hr', rfl, rfl, hk₁'⟩⟩
                · obtain ⟨k₁', hk₁'⟩ := ih k₁ (by omega) h₁
                  have hr' : r ∈ (elimDirectLeftRec A A' G).rules :=
                    mem_elimDirectLeftRec_rules_iff.mpr (Or.inl ⟨hr, hA⟩)
                  exact ⟨k₁' + 1, yieldsN_single_nt_iff.mpr ⟨r, k₁', hr', rfl, rfl, hk₁'⟩⟩
              obtain ⟨kX, hkX⟩ := hX
              exact ⟨kX + k₂', by simpa using hkX.append hk₂'⟩

/-- `elimDirectLeftRec A A' G` preserves the generated language identically whenever `A'` is
fresh (`A' ∉ allNTs G` and `A' ≠ A`). -/
theorem lang_elimDirectLeftRec {N T : Type} [DecidableEq N] [DecidableEq T]
    {A A' : N} {G : GreibCFG N T} (hfresh : A' ∉ allNTs G) (hne : A' ≠ A) :
    lang (elimDirectLeftRec A A' G) = lang G := by
  ext w
  simp only [mem_lang_iff_yields]
  have hstart : Sym.nt A' ∉ ([Sym.nt G.start] : List (Sym N T)) := by
    intro hmem
    rcases List.mem_singleton.mp hmem with heq
    exact hfresh (Sym.nt.inj heq ▸ start_mem_allNTs G)
  constructor
  · rintro ⟨k, hk⟩; exact elimDirectLeftRec_yields_sound hfresh hne hstart hk
  · rintro ⟨k, hk⟩; exact elimDirectLeftRec_yields_complete hfresh hne k hk

/-! ## Section 8: Nonterminal Relabeling Functor (`mapNT`) -/

/-- Applies a nonterminal map `f : N₁ → N₂` to a grammar symbol, leaving terminals fixed. -/
def mapSym {N₁ N₂ T : Type} (f : N₁ → N₂) : Sym N₁ T → Sym N₂ T
  | Sym.nt A => Sym.nt (f A)
  | Sym.tm a => Sym.tm a

/-- Applies a nonterminal map `f : N₁ → N₂` to a production rule. -/
def mapRule {N₁ N₂ T : Type} (f : N₁ → N₂) (r : Rule N₁ T) : Rule N₂ T :=
  Rule.mk (f r.lhs) (r.rhs.map (mapSym f))

/-- Relabels all nonterminals in a grammar along `f : N₁ → N₂`. -/
def mapNT {N₁ N₂ T : Type} (f : N₁ → N₂) (G : GreibCFG N₁ T) : GreibCFG N₂ T where
  start := f G.start
  rules := G.rules.map (mapRule f)

/-- Forward simulation of `YieldsN` under any nonterminal map `f`. -/
theorem YieldsN.mapNT {N₁ N₂ T : Type} (f : N₁ → N₂) {G : GreibCFG N₁ T}
    {k : Nat} {γ : List (Sym N₁ T)} {w : List T} (h : YieldsN G k γ w) :
    YieldsN (mapNT f G) k (γ.map (mapSym f)) w := by
  induction h with
  | nil => exact .nil
  | cons_tm a _ ih => exact .cons_tm a ih
  | @cons_nt r hr _ _ _ _ _ _ _ ih₁ ih₂ =>
      exact .cons_nt (r := mapRule f r) (List.mem_map.mpr ⟨r, hr, rfl⟩) ih₁ ih₂

/-- Backward simulation of `YieldsN` under an injective nonterminal map `f`. -/
theorem yieldsN_of_mapNT {N₁ N₂ T : Type} {f : N₁ → N₂} (hf : Function.Injective f)
    {G : GreibCFG N₁ T} {k : Nat} {γ : List (Sym N₁ T)} {w : List T}
    (h : YieldsN (mapNT f G) k (γ.map (mapSym f)) w) : YieldsN G k γ w := by
  generalize hγ : γ.map (mapSym f) = δ at h
  induction h generalizing γ with
  | nil =>
      cases γ with
      | nil => exact .nil
      | cons _ _ => simp at hγ
  | cons_tm a _ ih =>
      cases γ with
      | nil => simp at hγ
      | cons s γ' =>
          cases s with
          | nt _ => simp [mapSym] at hγ
          | tm b =>
              simp only [List.map_cons, mapSym, List.cons.injEq, Sym.tm.injEq] at hγ
              obtain ⟨rfl, hγ'⟩ := hγ
              exact .cons_tm b (ih hγ')
  | @cons_nt r hr _ _ _ _ _ _ _ ih₁ ih₂ =>
      cases γ with
      | nil => simp at hγ
      | cons s γ' =>
          cases s with
          | tm _ => simp [mapSym] at hγ
          | nt A =>
              simp only [List.map_cons, mapSym, List.cons.injEq, Sym.nt.injEq] at hγ
              obtain ⟨hA, hγ'⟩ := hγ
              obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
              have hAeq : A = r₀.lhs := hf hA
              subst hAeq
              exact .cons_nt hr₀ (ih₁ rfl) (ih₂ hγ')

/-- Exact `YieldsN` equivalence under an injective nonterminal relabeling. -/
theorem yieldsN_mapNT_iff {N₁ N₂ T : Type} {f : N₁ → N₂} (hf : Function.Injective f)
    {G : GreibCFG N₁ T} {k : Nat} {γ : List (Sym N₁ T)} {w : List T} :
    YieldsN (mapNT f G) k (γ.map (mapSym f)) w ↔ YieldsN G k γ w :=
  ⟨yieldsN_of_mapNT hf, YieldsN.mapNT f⟩

/-- Injective nonterminal relabeling preserves the generated language identically. -/
theorem lang_mapNT {N₁ N₂ T : Type} {f : N₁ → N₂} (hf : Function.Injective f)
    (G : GreibCFG N₁ T) : lang (mapNT f G) = lang G := by
  ext w
  rw [mem_lang_iff_yields, mem_lang_iff_yields]
  exact exists_congr fun _ => yieldsN_mapNT_iff hf (γ := [Sym.nt G.start])

end PNP.Greib65CFGAndLeftRecCore
