/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice.Indexed
import PNP.GR62LanguageEquationSystemCore

/-!
# Ginsburg–Rice Theorem 1: Context-Free Grammars as Least Fixed Points

This module proves Flagship Theorem 1 of Seymour Ginsburg and H. Gordon Rice, *Two Families of
Languages Related to ALGOL*, *Journal of the ACM* 9(3):350–371 (1962),
`doi:10.1145/321127.321132`, together with fixed-point non-uniqueness vs. guarded uniqueness and
algebraic Gauss–Arden elimination for right-linear systems.

## Main Definitions & Theorems

1. **Concrete Context-Free Grammars (`GRSymbol`, `GRRule`, `GRCFG`, `Derives`, `YieldsLt`):**
   - Models finite CFGs with nonterminals `Fin n`, explicit rule list `rules : List (GRRule α n)`,
     single-step sentential derivation `Step`, reflexive-transitive closure `Derives`, and
     height-bounded parse-tree derivability `YieldsLt G k s w` / `HasTreeLt G k A w`.
   - Proves exact equivalence between height-bounded parse trees and sentential derivations
     (`hasTreeLt_iff_derives`).
2. **Exact Bidirectional Compilation (`cfgToSys`, `sysToCFG`):**
   - Compiles any `GRCFG α n` to a finite polynomial system `cfgToSys G : LangSys α n`.
   - Proves by induction on `k` that the `k`-th Kleene iterate equals the set of words with a
     parse tree of height `< k` (`iterSys_cfgToSys_eq_height_lt`), yielding
     `grcfg_lang_eq_lfpSys : G.lang = lfpSys (cfgToSys G) G.start`.
   - Compiles any `LangSys α n` back to an explicit `GRCFG α _` (`sysToCFG`) whose generated
     language equals `lfpSys S 0`, establishing **Ginsburg–Rice Theorem 1**
     (`gr62_cfl_iff_lfp_poly_system`).
3. **Non-Uniqueness vs. Guarded Uniqueness (`gr62_non_unique_fixpoint_example`,
   `gr62_lfp_unique_of_greibach_or_nonempty`):**
   - Exhibits `X = X ∪ {a}`, where every superset of `{[a]}` is a fixed point, contrasting with
     strictly guarded (Greibach / `ε`-free right-linear) systems where `lfpSys S` is the unique
     fixed point.
4. **Gauss–Arden Elimination for Right-Linear Systems (`RightLinearSys`,
   `gr62_right_linear_system_eq_regular`):**
   - Solves arbitrary `n`-variable right-linear systems `X_i = ∑_j A_{ij} · X_j + B_i` over regular
     coefficients by induction on `n` using Arden's Lemma and substitution, proving that every
     component of `lfpSys` is denoted by a `RegularExpression α` (Kleene's Regular Expression
     Theorem as the linear specialization of Ginsburg–Rice).
-/

set_option autoImplicit false

namespace PNP.GR62CFGLeastFixedPointCore

open PNP.GR62LanguageEquationSystemCore

/-! ## Section 1: Concrete Context-Free Grammars, Derivations, and Parse Trees -/

/-- A grammar symbol over terminal alphabet `α` and `n` nonterminals `Fin n`. -/
inductive GRSymbol (α : Type*) (n : ℕ) : Type _ where
  -- Terminal symbol `a : α`.
  | term (a : α) : GRSymbol α n
  -- Nonterminal symbol `A : Fin n`.
  | nonterm (A : Fin n) : GRSymbol α n
deriving DecidableEq

/-- A production rule `lhs → rhs` in a context-free grammar with `n` nonterminals. -/
structure GRRule (α : Type*) (n : ℕ) : Type _ where
  -- Left-hand side nonterminal.
  lhs : Fin n
  -- Right-hand side sentential form.
  rhs : List (GRSymbol α n)
deriving DecidableEq

/-- A concrete finite context-free grammar with `n` nonterminals `Fin n`. -/
structure GRCFG (α : Type*) (n : ℕ) : Type _ where
  -- Distinguished start nonterminal.
  start : Fin n
  -- Finite list of production rules.
  rules : List (GRRule α n)

/-- Embed a terminal word `w : List α` as a sentential form. -/
def embedWord {α : Type*} {n : ℕ} (w : List α) : List (GRSymbol α n) :=
  w.map GRSymbol.term

/-- `embedWord` preserves list concatenation. -/
@[simp] theorem embedWord_append {α : Type*} {n : ℕ} (u v : List α) :
    embedWord (n := n) (u ++ v) = embedWord u ++ embedWord v :=
  List.map_append

/-- One-step context-free rewrite `u ⇒ v` under `G`. -/
inductive Step {α : Type*} {n : ℕ} (G : GRCFG α n) :
    List (GRSymbol α n) → List (GRSymbol α n) → Prop where
  -- Replace one occurrence of `r.lhs` with `r.rhs` for some `r ∈ G.rules`.
  | mk {r : GRRule α n} (hr : r ∈ G.rules) (p q : List (GRSymbol α n)) :
      Step G (p ++ [.nonterm r.lhs] ++ q) (p ++ r.rhs ++ q)

/-- Reflexive-transitive closure `u ⇒* v` of `Step G`. -/
inductive Derives {α : Type*} {n : ℕ} (G : GRCFG α n) :
    List (GRSymbol α n) → List (GRSymbol α n) → Prop where
  -- Zero derivation steps.
  | refl (u : List (GRSymbol α n)) : Derives G u u
  -- Prepend one rewrite step.
  | step {u v w : List (GRSymbol α n)} (h₁ : Step G u v) (h₂ : Derives G v w) :
      Derives G u w

/-- The context-free language generated from nonterminal `A`. -/
def GRCFG.langFrom {α : Type*} {n : ℕ} (G : GRCFG α n) (A : Fin n) : Lang α :=
  { w | Derives G [.nonterm A] (embedWord w) }

/-- The context-free language generated by `G` from its start symbol `G.start`. -/
def GRCFG.lang {α : Type*} {n : ℕ} (G : GRCFG α n) : Lang α :=
  G.langFrom G.start

/-- Transitivity of `Derives G`. -/
theorem Derives.trans {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u v w : List (GRSymbol α n)} (h₁ : Derives G u v) (h₂ : Derives G v w) :
    Derives G u w := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Single-step derivation lifts to `Derives`. -/
theorem Derives.single {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u v : List (GRSymbol α n)} (h : Step G u v) : Derives G u v :=
  .step h (.refl v)

/-- Left context framing for `Step G`. -/
theorem Step.append_left {α : Type*} {n : ℕ} {G : GRCFG α n}
    (s : List (GRSymbol α n)) {u v : List (GRSymbol α n)} (h : Step G u v) :
    Step G (s ++ u) (s ++ v) := by
  cases h with
  | mk hr p q =>
    simpa only [List.append_assoc] using Step.mk hr (s ++ p) q

/-- Right context framing for `Step G`. -/
theorem Step.append_right {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u v : List (GRSymbol α n)} (h : Step G u v) (s : List (GRSymbol α n)) :
    Step G (u ++ s) (v ++ s) := by
  cases h with
  | mk hr p q =>
    simpa only [List.append_assoc] using Step.mk hr p (q ++ s)

/-- Left context framing for `Derives G`. -/
theorem Derives.append_left {α : Type*} {n : ℕ} {G : GRCFG α n}
    (s : List (GRSymbol α n)) {u v : List (GRSymbol α n)} (h : Derives G u v) :
    Derives G (s ++ u) (s ++ v) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.append_left s) ih

/-- Right context framing for `Derives G`. -/
theorem Derives.append_right {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u v : List (GRSymbol α n)} (h : Derives G u v) (s : List (GRSymbol α n)) :
    Derives G (u ++ s) (v ++ s) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.append_right s) ih

/-- Congruence of `Derives G` under concatenation of sentential forms. -/
theorem Derives.append {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u₁ v₁ u₂ v₂ : List (GRSymbol α n)}
    (h₁ : Derives G u₁ v₁) (h₂ : Derives G u₂ v₂) :
    Derives G (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

/-- Splitting a single rewrite step across a concatenated sentential form `u₁ ++ u₂`. -/
theorem Step.split_append {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u₁ u₂ v : List (GRSymbol α n)} (h : Step G (u₁ ++ u₂) v) :
    (∃ v₁, Step G u₁ v₁ ∧ v = v₁ ++ u₂) ∨ (∃ v₂, Step G u₂ v₂ ∧ v = u₁ ++ v₂) := by
  generalize heq : u₁ ++ u₂ = u at h
  cases h with
  | @mk r hr p q =>
    have hsplit : u₁ ++ u₂ = p ++ ([GRSymbol.nonterm r.lhs] ++ q) := by
      simpa only [List.append_assoc] using heq
    rcases List.append_eq_append_iff.mp hsplit with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
    · -- `p = u₁ ++ s` and `u₂ = s ++ [nonterm r.lhs] ++ q`
      right
      refine ⟨s ++ r.rhs ++ q, ?_, ?_⟩
      · simpa only [hs2, List.append_assoc] using Step.mk hr s q
      · simp [hs1, List.append_assoc]
    · -- `u₁ = p ++ s` and `[nonterm r.lhs] ++ q = s ++ u₂`
      cases s with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hs1 hs2
        subst hs1
        right
        refine ⟨r.rhs ++ q, ?_, by simp [List.append_assoc]⟩
        simpa only [← hs2, List.nil_append] using Step.mk hr [] q
      | cons sym rest =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs2
        obtain ⟨rfl, rfl⟩ := hs2
        left
        refine ⟨p ++ r.rhs ++ rest, ?_, ?_⟩
        · simpa only [hs1, List.append_assoc, List.cons_append, List.nil_append] using
            Step.mk hr p rest
        · simp [List.append_assoc]

/-- Splitting a multi-step derivation `u₁ ++ u₂ ⇒* v` into independent derivations from `u₁` and
`u₂`. -/
theorem Derives.split_append {α : Type*} {n : ℕ} {G : GRCFG α n}
    {u₁ u₂ v : List (GRSymbol α n)} (h : Derives G (u₁ ++ u₂) v) :
    ∃ v₁ v₂, v = v₁ ++ v₂ ∧ Derives G u₁ v₁ ∧ Derives G u₂ v₂ := by
  generalize heq : u₁ ++ u₂ = u at h
  induction h generalizing u₁ u₂ with
  | refl =>
    exact ⟨u₁, u₂, heq.symm, .refl u₁, .refl u₂⟩
  | @step u mid w hstep hrest ih =>
    subst heq
    rcases hstep.split_append with ⟨v₁, hv₁, rfl⟩ | ⟨v₂, hv₂, rfl⟩
    · obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih rfl
      exact ⟨w₁, w₂, rfl, .step hv₁ h₁, h₂⟩
    · obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih rfl
      exact ⟨w₁, w₂, rfl, h₁, .step hv₂ h₂⟩

/-- If `embedWord w = v₁ ++ v₂`, then `v₁` and `v₂` are embedded words whose concatenation is `w`. -/
theorem embedWord_eq_append {α : Type*} {n : ℕ}
    {w : List α} {v₁ v₂ : List (GRSymbol α n)}
    (h : embedWord w = v₁ ++ v₂) :
    ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧ v₁ = embedWord w₁ ∧ v₂ = embedWord w₂ := by
  induction w generalizing v₁ v₂ with
  | nil =>
    cases v₁ with
    | nil =>
      cases v₂ with
      | nil => exact ⟨[], [], rfl, rfl, rfl⟩
      | cons _ _ => cases h
    | cons _ _ => cases h
  | cons a w ih =>
    cases v₁ with
    | nil =>
      exact ⟨[], a :: w, rfl, rfl, h.symm⟩
    | cons s rest =>
      simp only [embedWord, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := ih htail
      exact ⟨a :: w₁, w₂, rfl, rfl, rfl⟩

/-- Height-bounded parse-tree derivability for a single symbol and sentential form:
`YieldsLt G k s w` means `s` derives `w` via a parse tree where every nonterminal expansion has
height strictly less than `k`. -/
def YieldsLt {α : Type*} {n : ℕ} (G : GRCFG α n) :
    ℕ → List (GRSymbol α n) → List α → Prop
  | 0, [], w => w = []
  | 0, .term a :: s, w => ∃ w', w = a :: w' ∧ YieldsLt G 0 s w'
  | 0, .nonterm _ :: _, _ => False
  | _ + 1, [], w => w = []
  | k + 1, .term a :: s, w => ∃ w', w = a :: w' ∧ YieldsLt G (k + 1) s w'
  | k + 1, .nonterm A :: s, w =>
      ∃ u v, w = u ++ v ∧
        (∃ r ∈ G.rules, r.lhs = A ∧ YieldsLt G k r.rhs u) ∧
        YieldsLt G (k + 1) s v

/-- Parse tree of height `< k` from a single nonterminal `A` yielding `w`. -/
def HasTreeLt {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (A : Fin n) (w : List α) : Prop :=
  YieldsLt G k [.nonterm A] w

/-- `YieldsLt` on the empty sentential form reduces to `w = []`. -/
@[simp] theorem yieldsLt_nil {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (w : List α) :
    YieldsLt G k [] w ↔ w = [] := by
  cases k <;> simp [YieldsLt]

/-- `YieldsLt` on a leading terminal symbol. -/
@[simp] theorem yieldsLt_cons_term {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (a : α)
    (s : List (GRSymbol α n)) (w : List α) :
    YieldsLt G k (.term a :: s) w ↔ ∃ w', w = a :: w' ∧ YieldsLt G k s w' := by
  cases k <;> simp [YieldsLt]

/-- `YieldsLt` at height `0` on a leading nonterminal is always false. -/
@[simp] theorem yieldsLt_zero_cons_nonterm {α : Type*} {n : ℕ} (G : GRCFG α n) (A : Fin n)
    (s : List (GRSymbol α n)) (w : List α) :
    YieldsLt G 0 (.nonterm A :: s) w ↔ False := by
  simp [YieldsLt]

/-- `YieldsLt` at height `k + 1` on a leading nonterminal. -/
@[simp] theorem yieldsLt_succ_cons_nonterm {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (A : Fin n)
    (s : List (GRSymbol α n)) (w : List α) :
    YieldsLt G (k + 1) (.nonterm A :: s) w ↔
      ∃ u v, w = u ++ v ∧
        (∃ r ∈ G.rules, r.lhs = A ∧ YieldsLt G k r.rhs u) ∧
        YieldsLt G (k + 1) s v := by
  simp [YieldsLt]

/-- Unfolding `HasTreeLt G (k + 1) A w`: there is a rule `A → r.rhs` whose RHS yields `w` at
height `< k`. -/
theorem hasTreeLt_succ_iff {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (A : Fin n) (w : List α) :
    HasTreeLt G (k + 1) A w ↔ ∃ r ∈ G.rules, r.lhs = A ∧ YieldsLt G k r.rhs w := by
  simp only [HasTreeLt, yieldsLt_succ_cons_nonterm, yieldsLt_nil]
  constructor
  · rintro ⟨u, v, rfl, hr, rfl⟩
    simpa only [List.append_nil] using hr
  · intro hr
    exact ⟨w, [], (List.append_nil w).symm, hr, rfl⟩

/-- `HasTreeLt G 0 A w` is always false (no tree has height `< 0`). -/
@[simp] theorem hasTreeLt_zero {α : Type*} {n : ℕ} (G : GRCFG α n) (A : Fin n) (w : List α) :
    HasTreeLt G 0 A w ↔ False := by
  simp [HasTreeLt]

/-- Height monotonicity of `YieldsLt`. -/
theorem yieldsLt_mono {α : Type*} {n : ℕ} (G : GRCFG α n) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ {s : List (GRSymbol α n)} {w : List α},
      YieldsLt G k₁ s w → YieldsLt G k₂ s w := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ _ s w h
    induction s generalizing w with
    | nil =>
      rw [yieldsLt_nil] at h ⊢; exact h
    | cons sym s ih =>
      cases sym with
      | term a =>
        rw [yieldsLt_cons_term] at h ⊢
        obtain ⟨w', rfl, hw'⟩ := h
        exact ⟨w', rfl, ih hw'⟩
      | nonterm A =>
        rw [yieldsLt_zero_cons_nonterm] at h
        exact False.elim h
  | succ k₁ ihk =>
    intro k₂ hk s w h
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      induction s generalizing w with
      | nil =>
        rw [yieldsLt_nil] at h ⊢; exact h
      | cons sym s ihs =>
        cases sym with
        | term a =>
          rw [yieldsLt_cons_term] at h ⊢
          obtain ⟨w', rfl, hw'⟩ := h
          exact ⟨w', rfl, ihs hw'⟩
        | nonterm A =>
          rw [yieldsLt_succ_cons_nonterm] at h ⊢
          obtain ⟨u, v, rfl, ⟨r, hr, hrlhs, hru⟩, hv⟩ := h
          exact ⟨u, v, rfl, ⟨r, hr, hrlhs, ihk (Nat.le_of_succ_le_succ hk) hru⟩, ihs hv⟩

/-- `YieldsLt` splits across concatenation of sentential forms. -/
theorem yieldsLt_append_iff {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ)
    (s₁ s₂ : List (GRSymbol α n)) (w : List α) :
    YieldsLt G k (s₁ ++ s₂) w ↔ ∃ w₁ w₂, w = w₁ ++ w₂ ∧ YieldsLt G k s₁ w₁ ∧ YieldsLt G k s₂ w₂ := by
  induction s₁ generalizing w with
  | nil =>
    simp only [List.nil_append, yieldsLt_nil]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨_, w₂, rfl, rfl, h⟩; exact h
  | cons sym s₁ ih =>
    cases sym with
    | term a =>
      simp only [List.cons_append, yieldsLt_cons_term]
      constructor
      · rintro ⟨w', rfl, h⟩
        obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := (ih w').mp h
        exact ⟨a :: w₁, w₂, rfl, ⟨w₁, rfl, h₁⟩, h₂⟩
      · rintro ⟨w₁, w₂, rfl, ⟨w₁', rfl, h₁⟩, h₂⟩
        exact ⟨w₁' ++ w₂, rfl, (ih (w₁' ++ w₂)).mpr ⟨w₁', w₂, rfl, h₁, h₂⟩⟩
    | nonterm A =>
      cases k with
      | zero =>
        simp
      | succ k =>
        simp only [List.cons_append, yieldsLt_succ_cons_nonterm]
        constructor
        · rintro ⟨u, v, rfl, hA, hv⟩
          obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := (ih v).mp hv
          exact ⟨u ++ v₁, v₂, (List.append_assoc u v₁ v₂).symm, ⟨u, v₁, rfl, hA, hv₁⟩, hv₂⟩
        · rintro ⟨w₁, w₂, rfl, ⟨u, v₁, rfl, hA, hv₁⟩, h₂⟩
          exact ⟨u, v₁ ++ w₂, List.append_assoc u v₁ w₂, hA,
            (ih (v₁ ++ w₂)).mpr ⟨v₁, w₂, rfl, hv₁, h₂⟩⟩

/-- Soundness of parse trees: `YieldsLt G k s w → Derives G s (embedWord w)`. -/
theorem derives_of_yieldsLt {α : Type*} {n : ℕ} (G : GRCFG α n) :
    ∀ (k : ℕ) (s : List (GRSymbol α n)) (w : List α),
      YieldsLt G k s w → Derives G s (embedWord w) := by
  intro k
  induction k with
  | zero =>
    intro s w h
    induction s generalizing w with
    | nil =>
      rw [yieldsLt_nil] at h
      rw [h]
      exact .refl []
    | cons sym s ih =>
      cases sym with
      | term a =>
        rw [yieldsLt_cons_term] at h
        obtain ⟨w', rfl, hw'⟩ := h
        exact (ih w' hw').append_left [.term a]
      | nonterm A =>
        rw [yieldsLt_zero_cons_nonterm] at h
        exact False.elim h
  | succ k ihk =>
    intro s w h
    induction s generalizing w with
    | nil =>
      rw [yieldsLt_nil] at h
      rw [h]
      exact .refl []
    | cons sym s ihs =>
      cases sym with
      | term a =>
        rw [yieldsLt_cons_term] at h
        obtain ⟨w', rfl, hw'⟩ := h
        exact (ihs w' hw').append_left [.term a]
      | nonterm A =>
        rw [yieldsLt_succ_cons_nonterm] at h
        obtain ⟨u, v, rfl, ⟨r, hr, hrlhs, hru⟩, hv⟩ := h
        have hstepA : Step G [.nonterm A] r.rhs := by
          simpa [hrlhs] using Step.mk hr [] []
        have hA : Derives G [.nonterm A] (embedWord u) :=
          .step hstepA (ihk r.rhs u hru)
        have hs : Derives G s (embedWord v) := ihs v hv
        simpa [embedWord_append] using hA.append hs

/-- One-step lifting of `YieldsLt`: if `Step G u v` and `YieldsLt G k v w`, then
`YieldsLt G (k + 1) u w`. -/
theorem yieldsLt_step_lift {α : Type*} {n : ℕ} (G : GRCFG α n) {k : ℕ}
    {u v : List (GRSymbol α n)} {w : List α}
    (hstep : Step G u v) (hv : YieldsLt G k v w) :
    YieldsLt G (k + 1) u w := by
  cases hstep with
  | @mk r hr p q =>
    rw [yieldsLt_append_iff] at hv
    obtain ⟨w₁₂, w₃, rfl, h₁₂, h₃⟩ := hv
    rw [yieldsLt_append_iff] at h₁₂
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := h₁₂
    rw [yieldsLt_append_iff]
    refine ⟨w₁ ++ w₂, w₃, rfl, ?_, yieldsLt_mono G (Nat.le_succ k) h₃⟩
    rw [yieldsLt_append_iff]
    refine ⟨w₁, w₂, rfl, yieldsLt_mono G (Nat.le_succ k) h₁, ?_⟩
    exact (hasTreeLt_succ_iff G k r.lhs w₂).mpr ⟨r, hr, rfl, h₂⟩

/-- Completeness of parse trees: every sentential derivation `Derives G s (embedWord w)` has some
finite height bound `k` with `YieldsLt G k s w`. -/
theorem exists_yieldsLt_of_derives {α : Type*} {n : ℕ} (G : GRCFG α n)
    {s : List (GRSymbol α n)} {w : List α} (h : Derives G s (embedWord w)) :
    ∃ k : ℕ, YieldsLt G k s w := by
  generalize heq : embedWord (n := n) w = t at h
  induction h generalizing w with
  | refl =>
    refine ⟨0, ?_⟩
    subst heq
    induction w with
    | nil => simp [embedWord]
    | cons a w ih =>
      simp only [embedWord, List.map_cons, yieldsLt_cons_term]
      exact ⟨w, rfl, ih⟩
  | step hstep _ ih =>
    obtain ⟨k, hk⟩ := ih heq
    exact ⟨k + 1, yieldsLt_step_lift G hstep hk⟩

/-- Exact equivalence between sentential derivations and finite-height parse trees. -/
theorem hasTreeLt_iff_derives {α : Type*} {n : ℕ} (G : GRCFG α n) (A : Fin n) (w : List α) :
    (∃ k : ℕ, HasTreeLt G k A w) ↔ w ∈ G.langFrom A := by
  constructor
  · rintro ⟨k, hk⟩
    exact derives_of_yieldsLt G k [.nonterm A] w hk
  · intro h
    exact exists_yieldsLt_of_derives G h

/-! ## Section 2: Bidirectional Compilation (`cfgToSys`, `sysToCFG`) & Theorem 1 -/

/-- Compile a single grammar symbol into a polynomial expression. -/
def symToPoly {α : Type*} {n : ℕ} : GRSymbol α n → LangPoly α n
  | .term a => .term a
  | .nonterm A => .var A

/-- Compile a sentential form (rule RHS) into a monomial polynomial `p₁ · ⋯ · p_m`. -/
def rhsToPoly {α : Type*} {n : ℕ} : List (GRSymbol α n) → LangPoly α n
  | [] => .one
  | sym :: rest => .mul (symToPoly sym) (rhsToPoly rest)

/-- Compile a context-free grammar `G : GRCFG α n` to its finite polynomial equation system
`cfgToSys G : LangSys α n`, summing `rhsToPoly r.rhs` over all rules with `r.lhs = A`. -/
def cfgToSys {α : Type*} {n : ℕ} (G : GRCFG α n) : LangSys α n :=
  fun A => sumPolyList ((G.rules.filter (fun r => decide (r.lhs = A))).map (fun r => rhsToPoly r.rhs))

/-- Evaluating `rhsToPoly s` at `iterSys (cfgToSys G) k` agrees with `YieldsLt G k s`. -/
theorem evalPoly_rhsToPoly_eq_yieldsLt {α : Type*} {n : ℕ} (G : GRCFG α n) :
    ∀ (k : ℕ) (s : List (GRSymbol α n)) (w : List α),
      (∀ A z, z ∈ iterSys (cfgToSys G) k A ↔ HasTreeLt G k A z) →
      (w ∈ evalPoly (rhsToPoly s) (iterSys (cfgToSys G) k) ↔ YieldsLt G k s w) := by
  intro k s
  induction s with
  | nil =>
    intro w _
    simp [rhsToPoly, evalPoly]
  | cons sym rest ih =>
    intro w hIH
    cases sym with
    | term a =>
      simp only [rhsToPoly, symToPoly, evalPoly, mem_langMul, mem_langChar, yieldsLt_cons_term]
      constructor
      · rintro ⟨u, rfl, v, hv, rfl⟩
        exact ⟨v, rfl, (ih v hIH).mp hv⟩
      · rintro ⟨w', rfl, hw'⟩
        exact ⟨[a], rfl, w', (ih w' hIH).mpr hw', rfl⟩
    | nonterm A =>
      cases k with
      | zero =>
        simp only [rhsToPoly, symToPoly, evalPoly, mem_langMul, yieldsLt_zero_cons_nonterm]
        constructor
        · rintro ⟨u, hu, _, _, _⟩
          exact (hasTreeLt_zero G A u).mp ((hIH A u).mp hu)
        · intro h; exact False.elim h
      | succ k =>
        simp only [rhsToPoly, symToPoly, evalPoly, mem_langMul, yieldsLt_succ_cons_nonterm]
        constructor
        · rintro ⟨u, hu, v, hv, rfl⟩
          exact ⟨u, v, rfl, (hasTreeLt_succ_iff G k A u).mp ((hIH A u).mp hu), (ih v hIH).mp hv⟩
        · rintro ⟨u, v, rfl, hA, hv⟩
          exact ⟨u, (hIH A u).mpr ((hasTreeLt_succ_iff G k A u).mpr hA), v, (ih v hIH).mpr hv, rfl⟩

/-- **Exact Height–Iteration Correspondence (`iterSys_cfgToSys_eq_height_lt`):**
for every iteration depth `k` and nonterminal `A`,
`iterSys (cfgToSys G) k A = { w | HasTreeLt G k A w }`. -/
theorem iterSys_cfgToSys_eq_height_lt {α : Type*} {n : ℕ} (G : GRCFG α n) :
    ∀ (k : ℕ) (A : Fin n), iterSys (cfgToSys G) k A = { w | HasTreeLt G k A w } := by
  intro k
  induction k with
  | zero =>
    intro A
    ext w
    simp [iterSys]
  | succ k ih =>
    intro A
    ext w
    have hIH : ∀ B z, z ∈ iterSys (cfgToSys G) k B ↔ HasTreeLt G k B z := fun B z => by
      rw [ih B]; rfl
    change w ∈ evalPoly (cfgToSys G A) (iterSys (cfgToSys G) k) ↔ HasTreeLt G (k + 1) A w
    rw [cfgToSys, mem_evalPoly_sumPolyList, hasTreeLt_succ_iff]
    constructor
    · rintro ⟨p, hp, hwp⟩
      rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
      rcases List.mem_filter.mp hr with ⟨hrG, hrlhs⟩
      have hA : r.lhs = A := of_decide_eq_true hrlhs
      exact ⟨r, hrG, hA, (evalPoly_rhsToPoly_eq_yieldsLt G k r.rhs w hIH).mp hwp⟩
    · rintro ⟨r, hrG, hrlhs, hrw⟩
      refine ⟨rhsToPoly r.rhs, ?_, (evalPoly_rhsToPoly_eq_yieldsLt G k r.rhs w hIH).mpr hrw⟩
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hrG, decide_eq_true hrlhs⟩, rfl⟩

/-- Every component of `lfpSys (cfgToSys G)` equals `G.langFrom A`. -/
theorem grcfg_langFrom_eq_lfpSys {α : Type*} {n : ℕ} (G : GRCFG α n) (A : Fin n) :
    G.langFrom A = lfpSys (cfgToSys G) A := by
  ext w
  rw [mem_lfpSys, ← hasTreeLt_iff_derives]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [iterSys_cfgToSys_eq_height_lt]
    exact hk
  · rintro ⟨k, hk⟩
    rw [iterSys_cfgToSys_eq_height_lt] at hk
    exact ⟨k, hk⟩

/-- The language of any CFG `G` is the start component of `lfpSys (cfgToSys G)`. -/
theorem grcfg_lang_eq_lfpSys {α : Type*} {n : ℕ} (G : GRCFG α n) :
    G.lang = lfpSys (cfgToSys G) G.start :=
  grcfg_langFrom_eq_lfpSys G G.start

/-! ### Reverse Compilation: Arbitrary Polynomial System `LangSys α n` to `GRCFG` -/

/-- Expand a polynomial `p : LangPoly α n` into a finite list of sentential-form monomials
(distributing concatenation over union). -/
def expandPoly {α : Type*} {n : ℕ} : LangPoly α n → List (List (GRSymbol α n))
  | .zero => []
  | .one => [[]]
  | .term a => [[.term a]]
  | .var i => [[.nonterm i]]
  | .add p q => expandPoly p ++ expandPoly q
  | .mul p q => (expandPoly p).flatMap (fun s₁ => (expandPoly q).map (fun s₂ => s₁ ++ s₂))

/-- `rhsToPoly (s₁ ++ s₂)` evaluates to the concatenation of `rhsToPoly s₁` and `rhsToPoly s₂`. -/
theorem evalPoly_rhsToPoly_append {α : Type*} {n : ℕ}
    (s₁ s₂ : List (GRSymbol α n)) (X : Fin n → Lang α) :
    evalPoly (rhsToPoly (s₁ ++ s₂)) X =
      langMul (evalPoly (rhsToPoly s₁) X) (evalPoly (rhsToPoly s₂) X) := by
  induction s₁ with
  | nil =>
    simp [rhsToPoly, evalPoly, langMul_one_left]
  | cons sym rest ih =>
    change langMul (evalPoly (symToPoly sym) X) (evalPoly (rhsToPoly (rest ++ s₂)) X) =
      langMul (langMul (evalPoly (symToPoly sym) X) (evalPoly (rhsToPoly rest) X))
        (evalPoly (rhsToPoly s₂) X)
    rw [ih, langMul_assoc]

/-- Distributing a polynomial via `expandPoly` preserves its semantics exactly on every `X`. -/
theorem evalPoly_expandPoly_eq {α : Type*} {n : ℕ}
    (p : LangPoly α n) (X : Fin n → Lang α) :
    evalPoly (sumPolyList ((expandPoly p).map rhsToPoly)) X = evalPoly p X := by
  induction p with
  | zero =>
    simp [expandPoly, sumPolyList, evalPoly]
  | one =>
    ext w
    simp [expandPoly, sumPolyList, rhsToPoly, evalPoly]
  | term a =>
    ext w
    simp [expandPoly, sumPolyList, rhsToPoly, symToPoly, evalPoly]
  | var i =>
    ext w
    simp [expandPoly, sumPolyList, rhsToPoly, symToPoly, evalPoly]
  | add p q ihp ihq =>
    ext w
    rw [mem_evalPoly_sumPolyList]
    simp only [expandPoly, List.map_append, List.mem_append, evalPoly, mem_langAdd]
    constructor
    · rintro ⟨r, hr | hr, hwr⟩
      · exact Or.inl (ihp ▸ (mem_evalPoly_sumPolyList _ X w).mpr ⟨r, hr, hwr⟩)
      · exact Or.inr (ihq ▸ (mem_evalPoly_sumPolyList _ X w).mpr ⟨r, hr, hwr⟩)
    · rintro (hp | hq)
      · rw [← ihp, mem_evalPoly_sumPolyList] at hp
        obtain ⟨r, hr, hwr⟩ := hp
        exact ⟨r, Or.inl hr, hwr⟩
      · rw [← ihq, mem_evalPoly_sumPolyList] at hq
        obtain ⟨r, hr, hwr⟩ := hq
        exact ⟨r, Or.inr hr, hwr⟩
  | mul p q ihp ihq =>
    ext w
    rw [mem_evalPoly_sumPolyList]
    change (∃ r ∈ ((expandPoly p).flatMap fun s₁ => (expandPoly q).map fun s₂ => s₁ ++ s₂).map
        rhsToPoly, w ∈ evalPoly r X) ↔
      w ∈ langMul (evalPoly p X) (evalPoly q X)
    rw [← ihp, ← ihq]
    constructor
    · rintro ⟨r, hr, hwr⟩
      rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
      rcases List.mem_flatMap.mp hs with ⟨s₁, hs₁, hs₂'⟩
      rcases List.mem_map.mp hs₂' with ⟨s₂, hs₂, rfl⟩
      rw [evalPoly_rhsToPoly_append] at hwr
      obtain ⟨u, hu, v, hv, rfl⟩ := hwr
      exact ⟨u, (mem_evalPoly_sumPolyList _ X u).mpr ⟨rhsToPoly s₁, List.mem_map.mpr ⟨s₁, hs₁, rfl⟩, hu⟩,
        v, (mem_evalPoly_sumPolyList _ X v).mpr ⟨rhsToPoly s₂, List.mem_map.mpr ⟨s₂, hs₂, rfl⟩, hv⟩, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [mem_evalPoly_sumPolyList] at hu hv
      obtain ⟨r₁, hr₁, hur₁⟩ := hu
      obtain ⟨r₂, hr₂, hvr₂⟩ := hv
      rcases List.mem_map.mp hr₁ with ⟨s₁, hs₁, rfl⟩
      rcases List.mem_map.mp hr₂ with ⟨s₂, hs₂, rfl⟩
      refine ⟨rhsToPoly (s₁ ++ s₂), ?_, ?_⟩
      · refine List.mem_map.mpr ⟨s₁ ++ s₂, ?_, rfl⟩
        exact List.mem_flatMap.mpr ⟨s₁, hs₁, List.mem_map.mpr ⟨s₂, hs₂, rfl⟩⟩
      · rw [evalPoly_rhsToPoly_append]
        exact ⟨u, hur₁, v, hvr₂, rfl⟩

/-- Compile any finite polynomial equation system `S : LangSys α n` with distinguished variable
`start : Fin n` into a concrete `GRCFG α n` with the *exact same* one-step operator `evalSys`. -/
def sysToCFG {α : Type*} {n : ℕ} (S : LangSys α n) (start : Fin n) : GRCFG α n where
  start := start
  rules := (List.finRange n).flatMap fun A => (expandPoly (S A)).map fun rhs => ⟨A, rhs⟩

/-- `cfgToSys (sysToCFG S start)` has the exact same semantic operator as `S`. -/
theorem evalSys_cfgToSys_sysToCFG {α : Type*} {n : ℕ} (S : LangSys α n) (start : Fin n) :
    evalSys (cfgToSys (sysToCFG S start)) = evalSys S := by
  funext X A
  ext w
  change w ∈ evalPoly (cfgToSys (sysToCFG S start) A) X ↔ w ∈ evalPoly (S A) X
  rw [cfgToSys, mem_evalPoly_sumPolyList, ← evalPoly_expandPoly_eq (S A) X, mem_evalPoly_sumPolyList]
  constructor
  · rintro ⟨p, hp, hwp⟩
    rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
    rcases List.mem_filter.mp hr with ⟨hrS, hrlhs⟩
    have hA : r.lhs = A := of_decide_eq_true hrlhs
    rcases List.mem_flatMap.mp hrS with ⟨B, _, hrB⟩
    rcases List.mem_map.mp hrB with ⟨rhs, hrhs, rfl⟩
    dsimp only at hA
    subst hA
    exact ⟨rhsToPoly rhs, List.mem_map.mpr ⟨rhs, hrhs, rfl⟩, hwp⟩
  · rintro ⟨p, hp, hwp⟩
    rcases List.mem_map.mp hp with ⟨rhs, hrhs, rfl⟩
    refine ⟨rhsToPoly rhs, ?_, hwp⟩
    refine List.mem_map.mpr ⟨⟨A, rhs⟩, List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩, rfl⟩
    exact List.mem_flatMap.mpr ⟨A, List.mem_finRange A, List.mem_map.mpr ⟨rhs, hrhs, rfl⟩⟩

/-- Consequently `(sysToCFG S start).langFrom A = lfpSys S A` for every variable `A`. -/
theorem sysToCFG_langFrom_eq_lfpSys {α : Type*} {n : ℕ} (S : LangSys α n)
    (start A : Fin n) :
    (sysToCFG S start).langFrom A = lfpSys S A := by
  rw [grcfg_langFrom_eq_lfpSys]
  have hiter : ∀ k : ℕ, iterSys (cfgToSys (sysToCFG S start)) k = iterSys S k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [iterSys, evalSys_cfgToSys_sysToCFG, ih]
  have hlfp : lfpSys (cfgToSys (sysToCFG S start)) = lfpSys S := by
    simp only [lfpSys, hiter]
  rw [hlfp]

/-- Context-free language predicate over alphabet `α`: generated by some finite `GRCFG α n`. -/
def IsGRCFL {α : Type*} (L : Lang α) : Prop :=
  ∃ (n : ℕ) (G : GRCFG α n), G.lang = L

/-- **Ginsburg–Rice Theorem 1 (`gr62_cfl_iff_lfp_poly_system`):**
A language `L : Lang α` is context-free (`IsGRCFL L`) if and only if `L` is the `0`-th component
of the least fixed point `lfpSys S 0` of a finite polynomial language-equation system
`S : LangSys α (n + 1)`. -/
theorem gr62_cfl_iff_lfp_poly_system {α : Type*} (L : Lang α) :
    IsGRCFL L ↔ ∃ (n : ℕ) (S : LangSys α (n + 1)), lfpSys S 0 = L := by
  constructor
  · rintro ⟨n, G, rfl⟩
    cases n with
    | zero => exact Fin.elim0 G.start
    | succ m =>
      -- Swap `G.start` with `0` via an involution `swap0`.
      let swap0 : Fin (m + 1) → Fin (m + 1) :=
        fun i => if i = 0 then G.start else if i = G.start then 0 else i
      have hswap_invol : ∀ i, swap0 (swap0 i) = i := by
        intro i
        dsimp only [swap0]
        by_cases h0 : i = 0
        · subst h0
          by_cases hs : G.start = 0
          · simp [hs]
          · simp [hs]
        · by_cases hs : i = G.start
          · subst hs
            simp [h0]
          · simp [h0, hs]
      let S' : LangSys α (m + 1) := fun i => mapVarsPoly swap0 (cfgToSys G (swap0 i))
      refine ⟨m, S', ?_⟩
      have hiter : ∀ k i, iterSys S' k i = iterSys (cfgToSys G) k (swap0 i) := by
        intro k
        induction k with
        | zero => intro i; rfl
        | succ k ih =>
          intro i
          change evalPoly (mapVarsPoly swap0 (cfgToSys G (swap0 i))) (iterSys S' k) =
            evalPoly (cfgToSys G (swap0 i)) (iterSys (cfgToSys G) k)
          rw [evalPoly_mapVarsPoly]
          congr 1
          funext j
          rw [ih (swap0 j), hswap_invol]
      rw [grcfg_lang_eq_lfpSys]
      ext w
      simp only [mem_lfpSys, hiter]
      have h0 : swap0 0 = G.start := by simp [swap0]
      rw [h0]
  · rintro ⟨n, S, rfl⟩
    exact ⟨n + 1, sysToCFG S 0, sysToCFG_langFrom_eq_lfpSys S 0 0⟩

/-! ## Section 3: Non-Uniqueness of Fixed Points vs. Guarded Uniqueness -/

/-- The 1-variable unguarded system `X = X ∪ {[a]}`. -/
def unguardedSelfSys {α : Type*} (a : α) : LangSys α 1 :=
  fun _ => .add (.var 0) (.term a)

/-- **Non-Uniqueness of Fixed Points:** for `X = X ∪ {[a]}`, the least fixed point is `{[a]}`,
yet *every* language `L` containing `[a]` is a fixed point of `evalSys (unguardedSelfSys a)`. -/
theorem gr62_non_unique_fixpoint_example {α : Type*} (a : α) :
    lfpSys (unguardedSelfSys a) 0 = {[a]} ∧
    ∀ L : Lang α, [a] ∈ L → evalSys (unguardedSelfSys a) (fun _ => L) = (fun _ => L) := by
  constructor
  · have hiter : ∀ k : ℕ, iterSys (unguardedSelfSys a) (k + 1) 0 = {[a]} := by
      intro k
      induction k with
      | zero =>
        ext w
        simp [iterSys, evalSys, unguardedSelfSys, evalPoly]
      | succ k ih =>
        ext w
        change w ∈ langAdd (iterSys (unguardedSelfSys a) (k + 1) 0) (langChar a) ↔ w = [a]
        rw [ih]
        simp
    ext w
    rw [mem_lfpSys]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact False.elim hk
      | succ k => rw [hiter k] at hk; exact hk
    · intro hw
      exact ⟨1, by rw [hiter 0]; exact hw⟩
  · intro L hL
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    ext w
    change w ∈ langAdd L (langChar a) ↔ w ∈ L
    simp only [mem_langAdd, mem_langChar]
    constructor
    · rintro (hw | rfl)
      · exact hw
      · exact hL
    · exact Or.inl

/-- **Guarded Uniqueness vs. Non-Uniqueness Dichotomy (`gr62_lfp_unique_of_greibach_or_nonempty`):**
Every strictly guarded (Greibach / `ε`-free) finite polynomial equation system has `lfpSys S` as
its *unique* fixed point, whereas unguarded systems such as `X = X ∪ {[true]}` possess strictly
larger fixed points (such as `{[true], [false]}`). -/
theorem gr62_lfp_unique_of_greibach_or_nonempty :
    (∀ {α : Type*} {n : ℕ} (S : LangSys α n), StrictlyGuardedSys S →
      ∀ X, evalSys S X = X → X = lfpSys S) ∧
    (∃ (S : LangSys Bool 1) (X : Fin 1 → Lang Bool),
      evalSys S X = X ∧ X ≠ lfpSys S) := by
  refine ⟨fun _ hS _ hX => unique_fixpoint_of_strictlyGuarded hS hX, ?_⟩
  refine ⟨unguardedSelfSys true, fun _ => {[true], [false]}, ?_, ?_⟩
  · exact (gr62_non_unique_fixpoint_example true).2 _ (Or.inl rfl)
  · intro heq
    have h0 := congrFun heq 0
    rw [(gr62_non_unique_fixpoint_example true).1] at h0
    have hmem : [false] ∈ ({[true]} : Lang Bool) := by
      rw [← h0]
      exact Or.inr rfl
    simp at hmem

/-! ## Section 4: Gauss–Arden Elimination for Right-Linear Systems (`REG` Specialization) -/

/-- Semantics of a Mathlib `RegularExpression α` viewed as `Lang α` (`Set (List α)`). -/
def regexLang {α : Type*} : RegularExpression α → Lang α
  | .zero => langZero
  | .epsilon => langOne
  | .char a => langChar a
  | .plus r₁ r₂ => langAdd (regexLang r₁) (regexLang r₂)
  | .comp r₁ r₂ => langMul (regexLang r₁) (regexLang r₂)
  | .star r => langStar (regexLang r)

/-- Exact agreement between `regexLang r` and Mathlib's `RegularExpression.matches' r`. -/
theorem regexLang_eq_matches' {α : Type*} (r : RegularExpression α) :
    regexLang r = (r.matches' : Set (List α)) := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char a => rfl
  | plus r₁ r₂ ih₁ ih₂ =>
    change langAdd (regexLang r₁) (regexLang r₂) = (r₁.matches' ∪ r₂.matches' : Set (List α))
    rw [ih₁, ih₂]; rfl
  | comp r₁ r₂ ih₁ ih₂ =>
    change langMul (regexLang r₁) (regexLang r₂) =
      Set.image2 (· ++ ·) r₁.matches' r₂.matches'
    rw [ih₁, ih₂]
    ext w
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  | star r ih =>
    change langStar (regexLang r) = ((KStar.kstar (α := Language α) r.matches') : Set (List α))
    rw [ih]
    ext w
    change (w ∈ ⋃ k : ℕ, langPow (r.matches' : Lang α) k) ↔
      ∃ L : List (List α), w = L.flatten ∧ ∀ y ∈ L, y ∈ r.matches'
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      induction k generalizing w with
      | zero =>
        change w ∈ langOne at hk
        exact ⟨[], mem_langOne.mp hk, by simp⟩
      | succ k ihk =>
        obtain ⟨u, hu, v, hv, rfl⟩ := hk
        obtain ⟨L, rfl, hL⟩ := ihk v hv
        exact ⟨u :: L, rfl, by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hu
          · exact hL y hy⟩
    · rintro ⟨L, rfl, hL⟩
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons u L ihL =>
        obtain ⟨k, hk⟩ := ihL (fun y hy => hL y (List.mem_cons_of_mem u hy))
        exact ⟨k + 1, ⟨u, hL u List.mem_cons_self, L.flatten, hk, rfl⟩⟩

/-- Finite union of a list of regular expressions. -/
def sumRegexList {α : Type*} : List (RegularExpression α) → RegularExpression α
  | [] => .zero
  | r :: rs => .plus r (sumRegexList rs)

/-- Membership in `regexLang (sumRegexList rs)` is membership in some `r ∈ rs`. -/
theorem mem_regexLang_sumRegexList {α : Type*} (rs : List (RegularExpression α)) (w : List α) :
    w ∈ regexLang (sumRegexList rs) ↔ ∃ r ∈ rs, w ∈ regexLang r := by
  induction rs with
  | nil => simp [sumRegexList, regexLang]
  | cons r rs ih =>
    simp only [sumRegexList, regexLang, mem_langAdd, ih, List.mem_cons, exists_eq_or_imp]

/-- A right-linear language-equation system with regular coefficients:
`X_i = (⋃_{j : Fin n} coeff i j · X_j) ∪ const i`. -/
structure RightLinearSys (α : Type*) (n : ℕ) : Type _ where
  -- Regular coefficient matrix `A_{i, j}`.
  coeff : Fin n → Fin n → RegularExpression α
  -- Regular constant vector `B_i`.
  const : Fin n → RegularExpression α

/-- Semantic one-step operator for a right-linear system `R`. -/
def evalRL {α : Type*} {n : ℕ} (R : RightLinearSys α n) (X : Fin n → Lang α) :
    Fin n → Lang α :=
  fun i => langAdd (⨆ j : Fin n, langMul (regexLang (R.coeff i j)) (X j)) (regexLang (R.const i))

/-- `evalRL R` is monotone. -/
theorem evalRL_mono {α : Type*} {n : ℕ} (R : RightLinearSys α n) :
    Monotone (evalRL R) := by
  intro X Y hXY i
  refine langAdd_mono ?_ Set.Subset.rfl
  exact iSup_mono fun j => langMul_mono Set.Subset.rfl (hXY j)

/-- `evalRL R` is `ω`-continuous on monotone `ℕ`-chains. -/
theorem evalRL_scott_continuous {α : Type*} {n : ℕ} (R : RightLinearSys α n)
    {C : ℕ → Fin n → Lang α} (_hC : Monotone C) :
    evalRL R (⨆ k, C k) = ⨆ k, evalRL R (C k) := by
  funext i
  ext w
  simp only [evalRL, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion, mem_langMul, iSup_apply]
  constructor
  · rintro (⟨j, u, hu, v, ⟨k, hv⟩, rfl⟩ | hconst)
    · exact ⟨k, Or.inl ⟨j, u, hu, v, hv, rfl⟩⟩
    · exact ⟨0, Or.inr hconst⟩
  · rintro ⟨k, ⟨j, u, hu, v, hv, rfl⟩ | hconst⟩
    · exact Or.inl ⟨j, u, hu, v, ⟨k, hv⟩, rfl⟩
    · exact Or.inr hconst

/-- Kleene least fixed point of a right-linear system `R`. -/
def iterRL {α : Type*} {n : ℕ} (R : RightLinearSys α n) : ℕ → (Fin n → Lang α)
  | 0 => ⊥
  | k + 1 => evalRL R (iterRL R k)

/-- Least fixed point `lfpRL R := ⨆ k, iterRL R k`. -/
def lfpRL {α : Type*} {n : ℕ} (R : RightLinearSys α n) : Fin n → Lang α :=
  ⨆ k : ℕ, iterRL R k

/-- `iterRL R` is monotone in `k`. -/
theorem iterRL_mono {α : Type*} {n : ℕ} (R : RightLinearSys α n) :
    Monotone (iterRL R) :=
  monotone_nat_of_le_succ fun k => by
    induction k with
    | zero => exact bot_le
    | succ k ih => exact evalRL_mono R ih

/-- `lfpRL R` is a fixed point of `evalRL R`. -/
theorem evalRL_lfpRL {α : Type*} {n : ℕ} (R : RightLinearSys α n) :
    evalRL R (lfpRL R) = lfpRL R := by
  rw [lfpRL, evalRL_scott_continuous R (iterRL_mono R)]
  apply le_antisymm
  · exact iSup_le fun k => le_iSup (iterRL R) (k + 1)
  · refine iSup_le fun k => ?_
    cases k with
    | zero => exact bot_le
    | succ k => exact le_iSup (fun m => evalRL R (iterRL R m)) k

/-- `lfpRL R` is the least prefixed point of `evalRL R`. -/
theorem lfpRL_le_of_prefix {α : Type*} {n : ℕ} (R : RightLinearSys α n)
    {X : Fin n → Lang α} (hX : evalRL R X ≤ X) :
    lfpRL R ≤ X := by
  refine iSup_le fun k => ?_
  induction k with
  | zero => exact bot_le
  | succ k ih => exact (evalRL_mono R ih).trans hX

/-- Eliminate the last variable `Fin.last n` of an `(n + 1)`-variable right-linear system using
Arden's Lemma (`X_n = A_{n,n}^* · (∑_{j < n} A_{n,j} X_j + B_n)`). -/
def elimLastRL {α : Type*} {n : ℕ} (R : RightLinearSys α (n + 1)) : RightLinearSys α n where
  coeff i j :=
    .plus (R.coeff i.castSucc j.castSucc)
      (.comp (R.coeff i.castSucc (Fin.last n))
        (.comp (.star (R.coeff (Fin.last n) (Fin.last n)))
          (R.coeff (Fin.last n) j.castSucc)))
  const i :=
    .plus (R.const i.castSucc)
      (.comp (R.coeff i.castSucc (Fin.last n))
        (.comp (.star (R.coeff (Fin.last n) (Fin.last n)))
          (R.const (Fin.last n))))

/-- Gauss–Arden elimination solver computing an explicit vector of `RegularExpression α` whose
languages equal `lfpRL R`. -/
def solveRL {α : Type*} : {n : ℕ} → RightLinearSys α n → (Fin n → RegularExpression α)
  | 0, _ => Fin.elim0
  | n + 1, R =>
    let subSol := solveRL (elimLastRL R)
    let lastExpr : RegularExpression α :=
      .comp (.star (R.coeff (Fin.last n) (Fin.last n)))
        (.plus
          (sumRegexList ((List.finRange n).map fun j =>
            .comp (R.coeff (Fin.last n) j.castSucc) (subSol j)))
          (R.const (Fin.last n)))
    Fin.snoc subSol lastExpr

/-- Correctness of Gauss–Arden elimination: `fun i => regexLang (solveRL R i)` is the exact least
fixed point `lfpRL R`. -/
theorem regexLang_solveRL_eq_lfpRL {α : Type*} :
    ∀ {n : ℕ} (R : RightLinearSys α n), (fun i => regexLang (solveRL R i)) = lfpRL R := by
  intro n
  induction n with
  | zero =>
    intro R
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro R
    let R' := elimLastRL R
    let subSol := solveRL R'
    have hsub : (fun j : Fin n => regexLang (subSol j)) = lfpRL R' := ih R'
    let B_last : Lang α :=
      langAdd (⨆ j : Fin n, langMul (regexLang (R.coeff (Fin.last n) j.castSucc)) (lfpRL R' j))
        (regexLang (R.const (Fin.last n)))
    let X_last : Lang α := langMul (langStar (regexLang (R.coeff (Fin.last n) (Fin.last n)))) B_last
    let solVec : Fin (n + 1) → Lang α := Fin.snoc (lfpRL R') X_last
    -- First show `regexLang (solveRL R i) = solVec i`.
    have hsol_eq : (fun i => regexLang (solveRL R i)) = solVec := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [solveRL, solVec, Fin.snoc_last]
        change langMul (langStar (regexLang (R.coeff (Fin.last n) (Fin.last n))))
          (langAdd (regexLang (sumRegexList ((List.finRange n).map fun j =>
            .comp (R.coeff (Fin.last n) j.castSucc) (subSol j))))
            (regexLang (R.const (Fin.last n)))) = X_last
        congr 1
        congr 1
        ext w
        rw [mem_regexLang_sumRegexList]
        simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, hw⟩
          exact ⟨j, by simpa only [regexLang, congrFun hsub j] using hw⟩
        · rintro ⟨j, hw⟩
          exact ⟨.comp (R.coeff (Fin.last n) j.castSucc) (subSol j), ⟨j, rfl⟩,
            by simpa only [regexLang, congrFun hsub j] using hw⟩
      · intro j
        simp only [solveRL, solVec, Fin.snoc_castSucc]
        exact congrFun hsub j
    rw [hsol_eq]
    -- Show `solVec` is a prefixed point of `evalRL R`, hence `lfpRL R ≤ solVec`.
    have hprefix : evalRL R solVec ≤ solVec := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [evalRL, solVec, Fin.snoc_last]
        have hsup : (⨆ j : Fin (n + 1), langMul (regexLang (R.coeff (Fin.last n) j))
            (Fin.snoc (α := fun _ => Lang α) (lfpRL R') X_last j)) =
            langAdd (⨆ j : Fin n, langMul (regexLang (R.coeff (Fin.last n) j.castSucc)) (lfpRL R' j))
              (langMul (regexLang (R.coeff (Fin.last n) (Fin.last n))) X_last) := by
          ext w
          simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, mem_langAdd]
          constructor
          · rintro ⟨j, hj⟩
            refine Fin.lastCases ?_ ?_ j hj
            · intro h; exact Or.inr (by simpa only [Fin.snoc_last] using h)
            · intro j' h; exact Or.inl ⟨j', by simpa only [Fin.snoc_castSucc] using h⟩
          · rintro (⟨j', hj'⟩ | hlast)
            · exact ⟨j'.castSucc, by simpa only [Fin.snoc_castSucc] using hj'⟩
            · exact ⟨Fin.last n, by simpa only [Fin.snoc_last] using hlast⟩
        rw [hsup]
        have hrearr :
            langAdd (langAdd (⨆ j : Fin n, langMul (regexLang (R.coeff (Fin.last n) j.castSucc))
                (lfpRL R' j))
              (langMul (regexLang (R.coeff (Fin.last n) (Fin.last n))) X_last))
              (regexLang (R.const (Fin.last n))) =
            langAdd (langMul (regexLang (R.coeff (Fin.last n) (Fin.last n))) X_last) B_last := by
          ext w
          simp only [B_last, mem_langAdd]
          tauto
        rw [hrearr, arden_is_solution]
      · intro i'
        have hfixed : evalRL R' (lfpRL R') i' = lfpRL R' i' := congrFun (evalRL_lfpRL R') i'
        simp only [solVec, Fin.snoc_castSucc]
        rw [← hfixed]
        intro w hw
        simp only [evalRL, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion] at hw ⊢
        rcases hw with ⟨j, hj⟩ | hconst
        · refine Fin.lastCases ?_ ?_ j hj
          · intro hlast
            simp only [Fin.snoc_last] at hlast
            -- Unpack `A_{i', n} · X_last = A_{i', n} · A_{n,n}^* · B_last`.
            obtain ⟨u, hu, v, ⟨s, hs, t, ht, rfl⟩, rfl⟩ := hlast
            rcases ht with hsum | hbn
            · rcases Set.mem_iUnion.mp hsum with ⟨j', a, ha, b, hb, rfl⟩
              left
              refine ⟨j', u ++ s ++ a, ?_, b, hb, by simp [List.append_assoc]⟩
              right
              exact ⟨u, hu, s ++ a, ⟨s, hs, a, ha, rfl⟩, by simp [List.append_assoc]⟩
            · right
              right
              exact ⟨u, hu, s ++ t, ⟨s, hs, t, hbn, rfl⟩, rfl⟩
          · intro j' hj'
            simp only [Fin.snoc_castSucc] at hj'
            left
            obtain ⟨u, hu, v, hv, rfl⟩ := hj'
            exact ⟨j', u, Or.inl hu, v, hv, rfl⟩
        · exact Or.inr (Or.inl hconst)
    -- Conversely, show `solVec ≤ lfpRL R` using Arden's Lemma + `lfpRL_le_of_prefix R'`.
    have hlfp_fixed : evalRL R (lfpRL R) = lfpRL R := evalRL_lfpRL R
    have hlast_eq : evalRL R (lfpRL R) (Fin.last n) = lfpRL R (Fin.last n) :=
      congrFun hlfp_fixed (Fin.last n)
    have harden_L : langMul (langStar (regexLang (R.coeff (Fin.last n) (Fin.last n))))
        (langAdd (⨆ j : Fin n, langMul (regexLang (R.coeff (Fin.last n) j.castSucc))
          (lfpRL R j.castSucc)) (regexLang (R.const (Fin.last n)))) ≤ lfpRL R (Fin.last n) := by
      apply arden_least
      intro w hw
      rw [← hlast_eq]
      simp only [evalRL, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion] at hw ⊢
      rcases hw with hrec | (⟨j', hj'⟩ | hbn)
      · exact Or.inl ⟨Fin.last n, hrec⟩
      · exact Or.inl ⟨j'.castSucc, hj'⟩
      · exact Or.inr hbn
    have hsub_le : lfpRL R' ≤ fun j => lfpRL R j.castSucc := by
      apply lfpRL_le_of_prefix R'
      intro i' w hw
      change w ∈ lfpRL R i'.castSucc
      have hi_eq := congrFun hlfp_fixed i'.castSucc
      rw [← hi_eq]
      simp only [evalRL, R', elimLastRL, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion,
        regexLang] at hw ⊢
      rcases hw with ⟨j', u, hu, v, hv, rfl⟩ | hconst
      · rcases hu with hu1 | ⟨u₁, hu₁, u₂₃, ⟨u₂, hu₂, u₃, hu₃, rfl⟩, rfl⟩
        · exact Or.inl ⟨j'.castSucc, u, hu1, v, hv, rfl⟩
        · refine Or.inl ⟨Fin.last n, u₁, hu₁, u₂ ++ (u₃ ++ v), ?_, by simp [List.append_assoc]⟩
          exact harden_L ⟨u₂, hu₂, u₃ ++ v,
            Or.inl (Set.mem_iUnion.mpr ⟨j', u₃, hu₃, v, hv, rfl⟩), rfl⟩
      · rcases hconst with hc1 | ⟨u₁, hu₁, u₂₃, ⟨u₂, hu₂, u₃, hu₃, rfl⟩, rfl⟩
        · exact Or.inr hc1
        · refine Or.inl ⟨Fin.last n, u₁, hu₁, u₂ ++ u₃, ?_, rfl⟩
          exact harden_L ⟨u₂, hu₂, u₃, Or.inr hu₃, rfl⟩
    have hlast_le : X_last ≤ lfpRL R (Fin.last n) := by
      apply arden_least
      intro w hw
      rw [← hlast_eq]
      simp only [evalRL, B_last, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion] at hw ⊢
      rcases hw with hrec | (⟨j', u, hu, v, hv, rfl⟩ | hbn)
      · exact Or.inl ⟨Fin.last n, hrec⟩
      · exact Or.inl ⟨j'.castSucc, u, hu, v, hsub_le j' hv, rfl⟩
      · exact Or.inr hbn
    apply le_antisymm
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [solVec, Fin.snoc_last] using hlast_le
      · intro j
        simpa only [solVec, Fin.snoc_castSucc] using hsub_le j
    · exact lfpRL_le_of_prefix R hprefix

/-- **Kleene–Arden Right-Linear Specialization (`gr62_right_linear_system_eq_regular`):**
Every component of the least fixed point of any finite right-linear equation system with regular
coefficients is denoted by an explicit `RegularExpression α` (via Gauss–Arden elimination). -/
theorem gr62_right_linear_system_eq_regular {α : Type*} {n : ℕ}
    (R : RightLinearSys α n) (i : Fin n) :
    ∃ r : RegularExpression α, lfpRL R i = regexLang r ∧ lfpRL R i = (r.matches' : Set (List α)) :=
  ⟨solveRL R i, (congrFun (regexLang_solveRL_eq_lfpRL R) i).symm,
    ((congrFun (regexLang_solveRL_eq_lfpRL R) i).symm).trans (regexLang_eq_matches' _)⟩

/-- Compile a `RightLinearSys α n` whose coefficients are finite-word regular expressions (e.g.
single letters or `0`/`1`) into an equivalent `LangSys α n`, when given a polynomial
representation of each coefficient and constant. -/
def rlPolySys {α : Type*} {n : ℕ}
    (A : Fin n → Fin n → LangPoly α n) (B : Fin n → LangPoly α n) : LangSys α n :=
  fun i => .add (sumPolyList ((List.finRange n).map fun j => .mul (A i j) (.var j))) (B i)

/-- A `RightLinearSys` whose coefficients are `ε`-free (`[] ∉ regexLang (R.coeff i j)`) has `lfpRL R`
as its *unique* fixed point. -/
theorem unique_fixpoint_rightLinearSys {α : Type*} {n : ℕ} (R : RightLinearSys α n)
    (hguard : ∀ i j, [] ∉ regexLang (R.coeff i j))
    {X : Fin n → Lang α} (hX : evalRL R X = X) :
    X = lfpRL R := by
  have hmem : ∀ m : ℕ, ∀ i w, w.length ≤ m → (w ∈ X i ↔ w ∈ lfpRL R i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i w hw
      have hXi := congrFun hX i
      have hLi := congrFun (evalRL_lfpRL R) i
      rw [← hXi, ← hLi]
      simp only [evalRL, mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion, mem_langMul]
      refine or_congr ?_ Iff.rfl
      refine exists_congr fun j => ?_
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        have hu_pos : 1 ≤ u.length := by
          cases u with
          | nil => exact False.elim (hguard i j hu)
          | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hv_lt : v.length < m := by rw [List.length_append] at hw; omega
        exact ⟨u, hu, v, (ih v.length hv_lt j v (Nat.le_refl _)).mp hv, rfl⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        have hu_pos : 1 ≤ u.length := by
          cases u with
          | nil => exact False.elim (hguard i j hu)
          | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hv_lt : v.length < m := by rw [List.length_append] at hw; omega
        exact ⟨u, hu, v, (ih v.length hv_lt j v (Nat.le_refl _)).mpr hv, rfl⟩
  funext i
  ext w
  exact hmem w.length i w (Nat.le_refl _)

end PNP.GR62CFGLeastFixedPointCore
