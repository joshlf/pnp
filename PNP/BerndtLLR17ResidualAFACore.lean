/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore
import PNP.Ang87ObservationTableCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Residual Alternating Finite Automata & Observation-Table Foundations (Berndt et al., 2017)

This module formalizes the foundational definitions, semantic lemmas, and `UL*` / `AL**`
observation-table infrastructure from Sebastian Berndt, Maciej Liśkiewicz, Matthias Lutter, and
Rüdiger Reischuk, *Learning Residual Alternating Automata* (ECCC TR17-046 / AAAI 2017,
`doi:10.1609/aaai.v31i1.10891`):

1. **Positive Boolean Formulas (`PBool Q`) & Alternating Finite Automata (`AFA α Q`):**
   Models positive Boolean formulas over states (`⊤`, `⊥`, `var`, `∧`, `∨`), substitution and
   duality, alternating transition extension `stepWord`, language evaluation `eval`/`lang`,
   NFA/UFA/DFA restrictions, duality (`dual_lang`), and residuality (`IsResidual`,
   `IsInterPrime`, `IsUnionPrime`).
2. **Universal Automata & Canonical RUFA (`UFA α Q`, `UL*` Section 3):**
   Formalizes `canonicalRUFA` (Definition 6), meet-closed observation tables and `⊓`-prime rows
   (Definition 7), the universal hypothesis automaton `tableToUFA`, all four parts of
   **Lemma 1**, and **Theorem 1** (compatibility implies `tableToUFA` is isomorphic to the
   canonical RUFA of its language).
3. **`AL**` Positive Basis Hypothesis Automata (`Definitions 8–10`, `Lemmas 2–5`):**
   Formalizes row generation by positive Boolean bases `P ⊆ Rows_high(T)`, the canonical
   monomial/DNF representation `bP` (proving `r ∈ ⟦F(P)⟧ ↔ ⟦bP(r)⟧ = r`), minimal-basis
   extraction, the alternating hypothesis automaton `tableToAFA`, and **Lemmas 2–5**
   (culminating in `L(A^P_{r_u}(T)) ⊆ u⁻¹ L(A^P(T))` under compatibility).
-/

set_option autoImplicit false

namespace PNP.BerndtLLR17ResidualAFACore

open PNP.Ang87DFAMyhillNerodeCore
open PNP.Ang87ObservationTableCore

/-! ## Section 1: Positive Boolean Formulas (`PBool`) -/

/-- Positive Boolean formulas over atoms `Q` (without negation). -/
inductive PBool (Q : Type) : Type
  | top : PBool Q
  | bot : PBool Q
  | var : Q → PBool Q
  | and : PBool Q → PBool Q → PBool Q
  | or : PBool Q → PBool Q → PBool Q
  deriving DecidableEq, Repr

namespace PBool

/-- Evaluate a positive Boolean formula under atom truth assignment `val : Q → Bool`. -/
def eval {Q : Type} (val : Q → Bool) : PBool Q → Bool
  | .top => true
  | .bot => false
  | .var q => val q
  | .and φ ψ => φ.eval val && ψ.eval val
  | .or φ ψ => φ.eval val || ψ.eval val

/-- Evaluation of `top`. -/
@[simp] theorem eval_top {Q : Type} (val : Q → Bool) : (top : PBool Q).eval val = true := rfl

/-- Evaluation of `bot`. -/
@[simp] theorem eval_bot {Q : Type} (val : Q → Bool) : (bot : PBool Q).eval val = false := rfl

/-- Evaluation of `var q`. -/
@[simp] theorem eval_var {Q : Type} (val : Q → Bool) (q : Q) :
    (var q).eval val = val q := rfl

/-- Evaluation of `and`. -/
@[simp] theorem eval_and {Q : Type} (val : Q → Bool) (φ ψ : PBool Q) :
    (and φ ψ).eval val = (φ.eval val && ψ.eval val) := rfl

/-- Evaluation of `or`. -/
@[simp] theorem eval_or {Q : Type} (val : Q → Bool) (φ ψ : PBool Q) :
    (or φ ψ).eval val = (φ.eval val || ψ.eval val) := rfl

/-- Substitute every atom `q : Q` by a formula `f q : PBool Q'`. -/
def subst {Q Q' : Type} (f : Q → PBool Q') : PBool Q → PBool Q'
  | .top => .top
  | .bot => .bot
  | .var q => f q
  | .and φ ψ => .and (φ.subst f) (ψ.subst f)
  | .or φ ψ => .or (φ.subst f) (ψ.subst f)

/-- Map atoms along `f : Q → Q'`. -/
def map {Q Q' : Type} (f : Q → Q') : PBool Q → PBool Q' :=
  subst (fun q => .var (f q))

/-- Boolean dual of a positive Boolean formula (`⊤ ↔ ⊥`, `∧ ↔ ∨`). -/
def dual {Q : Type} : PBool Q → PBool Q
  | .top => .bot
  | .bot => .top
  | .var q => .var q
  | .and φ ψ => .or φ.dual ψ.dual
  | .or φ ψ => .and φ.dual ψ.dual

/-- Atom occurrence predicate `φ.HasVar q`. -/
def HasVar {Q : Type} (q : Q) : PBool Q → Prop
  | .top => False
  | .bot => False
  | .var q' => q = q'
  | .and φ ψ => φ.HasVar q ∨ ψ.HasVar q
  | .or φ ψ => φ.HasVar q ∨ ψ.HasVar q

/-- Disjunctive fragment `F_∨(Q)` (using only `⊥`, `var`, `∨`). -/
def IsDisjunctive {Q : Type} : PBool Q → Prop
  | .top => False
  | .bot => True
  | .var _ => True
  | .and _ _ => False
  | .or φ ψ => φ.IsDisjunctive ∧ ψ.IsDisjunctive

/-- Conjunctive fragment `F_∧(Q)` (using only `⊤`, `var`, `∧`). -/
def IsConjunctive {Q : Type} : PBool Q → Prop
  | .top => True
  | .bot => False
  | .var _ => True
  | .and φ ψ => φ.IsConjunctive ∧ ψ.IsConjunctive
  | .or _ _ => False

/-- Deterministic fragment (single state `var q`). -/
def IsSingleVar {Q : Type} : PBool Q → Prop
  | .var _ => True
  | _ => False

/-- Semantic equivalence of two formulas over all valuations `Q → Bool`. -/
def Equiv {Q : Type} (φ ψ : PBool Q) : Prop :=
  ∀ val : Q → Bool, φ.eval val = ψ.eval val

/-- Conjunction of a list of atoms (`⊤` when empty). -/
def mkAnd {Q : Type} (qs : List Q) : PBool Q :=
  qs.foldr (fun q acc => .and (.var q) acc) .top

/-- Disjunction of a list of formulas (`⊥` when empty). -/
def mkOr {Q : Type} (fs : List (PBool Q)) : PBool Q :=
  fs.foldr PBool.or .bot

/-- Substitution distributes over `eval`. -/
theorem eval_subst {Q Q' : Type} (val : Q' → Bool) (f : Q → PBool Q') (φ : PBool Q) :
    (φ.subst f).eval val = φ.eval (fun q => (f q).eval val) := by
  induction φ with
  | top => rfl
  | bot => rfl
  | var q => rfl
  | and φ ψ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]

/-- Mapping atoms distributes over `eval`. -/
theorem eval_map {Q Q' : Type} (val : Q' → Bool) (f : Q → Q') (φ : PBool Q) :
    (φ.map f).eval val = φ.eval (fun q => val (f q)) :=
  eval_subst val (fun q => .var (f q)) φ

/-- Positive Boolean evaluation is monotone in the valuation. -/
theorem eval_mono {Q : Type} {val₁ val₂ : Q → Bool}
    (hle : ∀ q : Q, val₁ q = true → val₂ q = true) (φ : PBool Q) :
    φ.eval val₁ = true → φ.eval val₂ = true := by
  induction φ with
  | top => intro; rfl
  | bot => intro h; cases h
  | var q => exact hle q
  | and φ ψ ih₁ ih₂ =>
      simp only [eval_and, Bool.and_eq_true]
      intro h
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ =>
      simp only [eval_or, Bool.or_eq_true]
      rintro (h | h)
      · exact Or.inl (ih₁ h)
      · exact Or.inr (ih₂ h)

/-- Evaluation depends only on the valuation values at variables appearing in `φ`. -/
theorem eval_congr_on {Q : Type} {val₁ val₂ : Q → Bool} (φ : PBool Q)
    (heq : ∀ q : Q, φ.HasVar q → val₁ q = val₂ q) :
    φ.eval val₁ = φ.eval val₂ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | var q => exact heq q rfl
  | and φ ψ ih₁ ih₂ =>
      simp only [eval_and]
      congr 1
      · exact ih₁ (fun q hq => heq q (Or.inl hq))
      · exact ih₂ (fun q hq => heq q (Or.inr hq))
  | or φ ψ ih₁ ih₂ =>
      simp only [eval_or]
      congr 1
      · exact ih₁ (fun q hq => heq q (Or.inl hq))
      · exact ih₂ (fun q hq => heq q (Or.inr hq))

/-- De Morgan duality for `PBool.dual`. -/
theorem eval_dual {Q : Type} (val : Q → Bool) (φ : PBool Q) :
    φ.dual.eval (fun q => !(val q)) = !(φ.eval val) := by
  induction φ with
  | top => rfl
  | bot => rfl
  | var q => rfl
  | and φ ψ ih₁ ih₂ => simp [dual, eval, ih₁, ih₂, Bool.not_and]
  | or φ ψ ih₁ ih₂ => simp [dual, eval, ih₁, ih₂, Bool.not_or]

/-- `dual` maps conjunctive formulas to disjunctive formulas. -/
theorem isDisjunctive_dual {Q : Type} {φ : PBool Q} (h : φ.IsConjunctive) :
    φ.dual.IsDisjunctive := by
  induction φ with
  | top => trivial
  | bot => cases h
  | var _ => trivial
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => cases h

/-- `dual` maps disjunctive formulas to conjunctive formulas. -/
theorem isConjunctive_dual {Q : Type} {φ : PBool Q} (h : φ.IsDisjunctive) :
    φ.dual.IsConjunctive := by
  induction φ with
  | top => cases h
  | bot => trivial
  | var _ => trivial
  | and _ _ => cases h
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Variables of `φ.subst f` satisfy `HasVar` in some image `f q`. -/
theorem hasVar_subst_iff {Q Q' : Type} (f : Q → PBool Q') (φ : PBool Q) (q' : Q') :
    (φ.subst f).HasVar q' ↔ ∃ q : Q, φ.HasVar q ∧ (f q).HasVar q' := by
  induction φ with
  | top => simp [subst, HasVar]
  | bot => simp [subst, HasVar]
  | var q => simp [subst, HasVar]
  | and φ ψ ih₁ ih₂ =>
      simp only [subst, HasVar, ih₁, ih₂]
      constructor
      · rintro (⟨q, h1, h2⟩ | ⟨q, h1, h2⟩)
        · exact ⟨q, Or.inl h1, h2⟩
        · exact ⟨q, Or.inr h1, h2⟩
      · rintro ⟨q, h1 | h1, h2⟩
        · exact Or.inl ⟨q, h1, h2⟩
        · exact Or.inr ⟨q, h1, h2⟩
  | or φ ψ ih₁ ih₂ =>
      simp only [subst, HasVar, ih₁, ih₂]
      constructor
      · rintro (⟨q, h1, h2⟩ | ⟨q, h1, h2⟩)
        · exact ⟨q, Or.inl h1, h2⟩
        · exact ⟨q, Or.inr h1, h2⟩
      · rintro ⟨q, h1 | h1, h2⟩
        · exact Or.inl ⟨q, h1, h2⟩
        · exact Or.inr ⟨q, h1, h2⟩

/-- Evaluation of `mkAnd qs`. -/
@[simp] theorem eval_mkAnd {Q : Type} (val : Q → Bool) (qs : List Q) :
    (mkAnd qs).eval val = qs.all val := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      change (val q && (mkAnd qs).eval val) = (val q && qs.all val)
      rw [ih]

/-- Evaluation of `mkOr fs`. -/
@[simp] theorem eval_mkOr {Q : Type} (val : Q → Bool) (fs : List (PBool Q)) :
    (mkOr fs).eval val = fs.any (fun φ => φ.eval val) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
      change (φ.eval val || (mkOr fs).eval val) = (φ.eval val || fs.any (fun ψ => ψ.eval val))
      rw [ih]

/-- `HasVar` characterization for `mkAnd`. -/
theorem hasVar_mkAnd_iff {Q : Type} (qs : List Q) (q : Q) :
    (mkAnd qs).HasVar q ↔ q ∈ qs := by
  induction qs with
  | nil => simp [mkAnd, HasVar]
  | cons x xs ih =>
      simp only [mkAnd, List.foldr_cons, HasVar, List.mem_cons] at ih ⊢
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h)
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr h)

/-- `HasVar` characterization for `mkOr`. -/
theorem hasVar_mkOr_iff {Q : Type} (fs : List (PBool Q)) (q : Q) :
    (mkOr fs).HasVar q ↔ ∃ φ ∈ fs, φ.HasVar q := by
  induction fs with
  | nil => simp [mkOr, HasVar]
  | cons φ fs ih =>
      simp only [mkOr, List.foldr_cons, HasVar, List.mem_cons] at ih ⊢
      constructor
      · rintro (h | h)
        · exact ⟨φ, Or.inl rfl, h⟩
        · obtain ⟨ψ, hψ, hq⟩ := ih.mp h
          exact ⟨ψ, Or.inr hψ, hq⟩
      · rintro ⟨ψ, rfl | hψ, hq⟩
        · exact Or.inl hq
        · exact Or.inr (ih.mpr ⟨ψ, hψ, hq⟩)

/-- A disjunctive formula evaluates to `true` iff some variable in it evaluates to `true`. -/
theorem disjunctive_eval_true_iff {Q : Type} {φ : PBool Q} (h : φ.IsDisjunctive)
    (val : Q → Bool) :
    φ.eval val = true ↔ ∃ q : Q, φ.HasVar q ∧ val q = true := by
  induction φ with
  | top => cases h
  | bot => simp [eval, HasVar]
  | var q => simp [eval, HasVar]
  | and _ _ => cases h
  | or φ ψ ih₁ ih₂ =>
      simp only [eval_or, Bool.or_eq_true, HasVar, ih₁ h.1, ih₂ h.2]
      constructor
      · rintro (⟨q, hq, hv⟩ | ⟨q, hq, hv⟩)
        · exact ⟨q, Or.inl hq, hv⟩
        · exact ⟨q, Or.inr hq, hv⟩
      · rintro ⟨q, hq | hq, hv⟩
        · exact Or.inl ⟨q, hq, hv⟩
        · exact Or.inr ⟨q, hq, hv⟩

/-- A conjunctive formula evaluates to `false` iff some variable in it evaluates to `false`. -/
theorem conjunctive_eval_false_iff {Q : Type} {φ : PBool Q} (h : φ.IsConjunctive)
    (val : Q → Bool) :
    φ.eval val = false ↔ ∃ q : Q, φ.HasVar q ∧ val q = false := by
  induction φ with
  | top => simp [eval, HasVar]
  | bot => cases h
  | var q => simp [eval, HasVar]
  | and φ ψ ih₁ ih₂ =>
      simp only [eval_and, Bool.and_eq_false_iff, HasVar, ih₁ h.1, ih₂ h.2]
      constructor
      · rintro (⟨q, hq, hv⟩ | ⟨q, hq, hv⟩)
        · exact ⟨q, Or.inl hq, hv⟩
        · exact ⟨q, Or.inr hq, hv⟩
      · rintro ⟨q, hq | hq, hv⟩
        · exact Or.inl ⟨q, hq, hv⟩
        · exact Or.inr ⟨q, hq, hv⟩
  | or _ _ => cases h

/-- Extracting a conjunctive witness list `S` whenever `φ.eval val = true`:
all atoms in `S` hold under `val`, and any valuation satisfying `S` satisfies `φ`. -/
theorem exists_witness_list {Q : Type} {φ : PBool Q} {val : Q → Bool}
    (htrue : φ.eval val = true) :
    ∃ S : List Q, (∀ q ∈ S, val q = true) ∧
      (∀ val' : Q → Bool, (∀ q ∈ S, val' q = true) → φ.eval val' = true) := by
  induction φ with
  | top => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | bot => cases htrue
  | var q =>
      exact ⟨[q], fun q' hq' => by rcases List.mem_singleton.mp hq' with rfl; exact htrue,
        fun val' hval' => hval' q List.mem_cons_self⟩
  | and φ ψ ih₁ ih₂ =>
      simp only [eval_and, Bool.and_eq_true] at htrue
      obtain ⟨S₁, h1a, h1b⟩ := ih₁ htrue.1
      obtain ⟨S₂, h2a, h2b⟩ := ih₂ htrue.2
      refine ⟨S₁ ++ S₂, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq₁ | hq₂
        · exact h1a q hq₁
        · exact h2a q hq₂
      · intro val' hval'
        simp only [eval_and, Bool.and_eq_true]
        exact ⟨h1b val' (fun q hq => hval' q (List.mem_append_left _ hq)),
               h2b val' (fun q hq => hval' q (List.mem_append_right _ hq))⟩
  | or φ ψ ih₁ ih₂ =>
      simp only [eval_or, Bool.or_eq_true] at htrue
      rcases htrue with h1 | h2
      · obtain ⟨S, ha, hb⟩ := ih₁ h1
        exact ⟨S, ha, fun val' hval' => by
          simp only [eval_or, Bool.or_eq_true]; exact Or.inl (hb val' hval')⟩
      · obtain ⟨S, ha, hb⟩ := ih₂ h2
        exact ⟨S, ha, fun val' hval' => by
          simp only [eval_or, Bool.or_eq_true]; exact Or.inr (hb val' hval')⟩

end PBool

/-! ## Section 2: Alternating Finite Automata, Residuality & Duality -/

/-- Alternating finite automaton (Definition 1) over alphabet `α` and state type `Q`. -/
structure AFA (α Q : Type) where
  -- Initial configuration formula over `Q`.
  Q0 : PBool Q
  -- Accepting state indicator (`q ∈ F`).
  F : Q → Bool
  -- Alternating transition formula `δ(q, a) ∈ F(Q)`.
  delta : Q → α → PBool Q

namespace AFA

/-- Single-symbol extension `δ(φ, a)` of the transition function to formulas. -/
def stepFormula {α Q : Type} (A : AFA α Q) (φ : PBool Q) (a : α) : PBool Q :=
  φ.subst (fun q => A.delta q a)

/-- Word extension `δ(φ, w)` of the transition function to `List α`. -/
def stepWord {α Q : Type} (A : AFA α Q) : PBool Q → List α → PBool Q
  | φ, [] => φ
  | φ, a :: w => A.stepWord (A.stepFormula φ a) w

/-- Boolean evaluation of configuration `φ` on input word `w` (Definition 2). -/
def evalConfig {α Q : Type} (A : AFA α Q) (φ : PBool Q) (w : List α) : Bool :=
  (A.stepWord φ w).eval A.F

/-- Acceptance decision of `A` on input word `w`. -/
def eval {α Q : Type} (A : AFA α Q) (w : List α) : Bool :=
  A.evalConfig A.Q0 w

/-- Language accepted by `A` as a Boolean predicate `List α → Bool`. -/
def lang {α Q : Type} (A : AFA α Q) : List α → Bool :=
  A.eval

/-- Automaton `A_φ = (Q, φ, F, δ)` starting from configuration `φ`. -/
def fromConfig {α Q : Type} (A : AFA α Q) (φ : PBool Q) : AFA α Q where
  Q0 := φ
  F := A.F
  delta := A.delta

/-- Automaton `A_q = (Q, q, F, δ)` starting from singleton state `q`. -/
def fromState {α Q : Type} (A : AFA α Q) (q : Q) : AFA α Q :=
  A.fromConfig (.var q)

/-- `stepWord` on empty word returns `φ`. -/
@[simp] theorem stepWord_nil {α Q : Type} (A : AFA α Q) (φ : PBool Q) :
    A.stepWord φ [] = φ := rfl

/-- `stepWord` on `a :: w` steps once and recurses. -/
@[simp] theorem stepWord_cons {α Q : Type} (A : AFA α Q) (φ : PBool Q) (a : α) (w : List α) :
    A.stepWord φ (a :: w) = A.stepWord (A.stepFormula φ a) w := rfl

/-- `stepWord` distributes over concatenation `u ++ v`. -/
theorem stepWord_append {α Q : Type} (A : AFA α Q) (φ : PBool Q) (u v : List α) :
    A.stepWord φ (u ++ v) = A.stepWord (A.stepWord φ u) v := by
  induction u generalizing φ with
  | nil => rfl
  | cons a u ih => simp [stepWord_cons, ih]

/-- `stepWord` on `w ++ [a]` agrees with Definition 1 (`δ(δ(φ, w), a)`). -/
theorem stepWord_snoc {α Q : Type} (A : AFA α Q) (φ : PBool Q) (w : List α) (a : α) :
    A.stepWord φ (w ++ [a]) = A.stepFormula (A.stepWord φ w) a := by
  rw [stepWord_append]; rfl

/-- `evalConfig` on empty word reduces to `φ.eval A.F`. -/
@[simp] theorem evalConfig_nil {α Q : Type} (A : AFA α Q) (φ : PBool Q) :
    A.evalConfig φ [] = φ.eval A.F := rfl

/-- `evalConfig` on `a :: w` reduces to `stepFormula`. -/
@[simp] theorem evalConfig_cons {α Q : Type} (A : AFA α Q) (φ : PBool Q) (a : α) (w : List α) :
    A.evalConfig φ (a :: w) = A.evalConfig (A.stepFormula φ a) w := rfl

/-- Fundamental backward-induction identity: evaluating from `φ` on `w` equals evaluating `φ`
with state acceptance on `w`. -/
theorem evalConfig_eq_eval {α Q : Type} (A : AFA α Q) (φ : PBool Q) (w : List α) :
    A.evalConfig φ w = φ.eval (fun q => A.evalConfig (.var q) w) := by
  induction w generalizing φ with
  | nil => rfl
  | cons a w ih =>
      rw [evalConfig_cons, ih (A.stepFormula φ a)]
      dsimp only [stepFormula]
      rw [PBool.eval_subst]
      congr 1
      funext q
      exact (ih (A.delta q a)).symm

/-- `evalConfig` distributes over concatenation `u ++ v`. -/
theorem evalConfig_append {α Q : Type} (A : AFA α Q) (φ : PBool Q) (u v : List α) :
    A.evalConfig φ (u ++ v) = A.evalConfig (A.stepWord φ u) v := by
  unfold evalConfig
  rw [stepWord_append]

/-- `eval` on `u ++ v` evaluates `stepWord A.Q0 u` against per-state acceptance on `v`. -/
theorem eval_append {α Q : Type} (A : AFA α Q) (u v : List α) :
    A.eval (u ++ v) = (A.stepWord A.Q0 u).eval (fun q => A.evalConfig (.var q) v) := by
  unfold eval
  rw [evalConfig_append, evalConfig_eq_eval]

/-- Semantic equivalence of initial configurations preserves `lang`. -/
theorem evalConfig_congr {α Q : Type} (A : AFA α Q) {φ ψ : PBool Q}
    (heq : φ.Equiv ψ) (w : List α) :
    A.evalConfig φ w = A.evalConfig ψ w := by
  rw [evalConfig_eq_eval, evalConfig_eq_eval, heq]

/-- Changing `Q0` via `fromConfig` leaves `evalConfig` unchanged. -/
@[simp] theorem fromConfig_evalConfig {α Q : Type} (A : AFA α Q) (φ₀ φ : PBool Q) (w : List α) :
    (A.fromConfig φ₀).evalConfig φ w = A.evalConfig φ w := by
  induction w generalizing φ with
  | nil => rfl
  | cons a w ih => exact ih (A.stepFormula φ a)

/-- Nondeterministic restriction (`NFA`): all initial and transition formulas lie in `F_∨(Q)`. -/
def IsNFA {α Q : Type} (A : AFA α Q) : Prop :=
  A.Q0.IsDisjunctive ∧ ∀ q : Q, ∀ a : α, (A.delta q a).IsDisjunctive

/-- Universal restriction (`UFA`): all initial and transition formulas lie in `F_∧(Q)`. -/
def IsUFA {α Q : Type} (A : AFA α Q) : Prop :=
  A.Q0.IsConjunctive ∧ ∀ q : Q, ∀ a : α, (A.delta q a).IsConjunctive

/-- Deterministic restriction (`DFA`): initial and transition formulas are single states. -/
def IsDFA {α Q : Type} (A : AFA α Q) : Prop :=
  A.Q0.IsSingleVar ∧ ∀ q : Q, ∀ a : α, (A.delta q a).IsSingleVar

/-- Boolean complement dual of an AFA. -/
def dual {α Q : Type} (A : AFA α Q) : AFA α Q where
  Q0 := A.Q0.dual
  F q := !(A.F q)
  delta q a := (A.delta q a).dual

/-- `dual` complements `evalConfig` for every configuration and word. -/
theorem dual_evalConfig {α Q : Type} (A : AFA α Q) (φ : PBool Q) (w : List α) :
    A.dual.evalConfig φ.dual w = !(A.evalConfig φ w) := by
  induction w generalizing φ with
  | nil => exact PBool.eval_dual A.F φ
  | cons a w ih =>
      rw [evalConfig_eq_eval, evalConfig_eq_eval]
      have ih_q : ∀ q : Q, A.dual.evalConfig (.var q) (a :: w) =
          !(A.evalConfig (.var q) (a :: w)) := by
        intro q
        change A.dual.evalConfig (A.delta q a).dual w = !(A.evalConfig (A.delta q a) w)
        exact ih (A.delta q a)
      simp only [ih_q]
      exact PBool.eval_dual _ φ

/-- `dual` complements the recognized language. -/
theorem dual_lang {α Q : Type} (A : AFA α Q) :
    A.dual.lang = fun w => !(A.lang w) := by
  funext w
  exact A.dual_evalConfig A.Q0 w

/-- The dual of a UFA is an NFA. -/
theorem dual_isNFA_of_isUFA {α Q : Type} {A : AFA α Q} (h : A.IsUFA) :
    A.dual.IsNFA :=
  ⟨PBool.isDisjunctive_dual h.1, fun q a => PBool.isDisjunctive_dual (h.2 q a)⟩

/-- The dual of an NFA is a UFA. -/
theorem dual_isUFA_of_isNFA {α Q : Type} {A : AFA α Q} (h : A.IsNFA) :
    A.dual.IsUFA :=
  ⟨PBool.isConjunctive_dual h.1, fun q a => PBool.isConjunctive_dual (h.2 q a)⟩

/-- Embed any `AngDFA α Q` as a single-state-transition `AFA α Q`. -/
def ofAngDFA {α Q : Type} (M : AngDFA α Q) : AFA α Q where
  Q0 := .var M.start
  F := M.accept
  delta q a := .var (M.step q a)

/-- `ofAngDFA M` recognizes the exact same language as `M`. -/
theorem ofAngDFA_lang {α Q : Type} (M : AngDFA α Q) :
    (ofAngDFA M).lang = M.lang := by
  funext w
  change (ofAngDFA M).evalConfig (.var M.start) w = M.accept (M.runFrom M.start w)
  suffices h : ∀ (q : Q) (u : List α),
      (ofAngDFA M).evalConfig (.var q) u = M.accept (M.runFrom q u) from h M.start w
  intro q u
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

/-- Reachable state set along word `u` for a disjunctive (NFA) or conjunctive (UFA) transition
structure starting from predicate `S : Q → Prop`. -/
def reachPred {α Q : Type} (A : AFA α Q) : (Q → Prop) → List α → (Q → Prop)
  | S, [] => S
  | S, a :: u => A.reachPred (fun p => ∃ q : Q, S q ∧ (A.delta q a).HasVar p) u

/-- Concatenation law for `reachPred`. -/
theorem reachPred_append {α Q : Type} (A : AFA α Q) (S : Q → Prop) (u₁ u₂ : List α) :
    A.reachPred S (u₁ ++ u₂) = A.reachPred (A.reachPred S u₁) u₂ := by
  induction u₁ generalizing S with
  | nil => rfl
  | cons a u₁ ih => simp [reachPred, ih]

/-- For any NFA `N`, `N.eval (u ++ v) = true` iff some state `q` reachable along `u` accepts `v`. -/
theorem nfa_eval_append_iff {α Q : Type} (N : AFA α Q) (hN : N.IsNFA) (u v : List α) :
    N.eval (u ++ v) = true ↔
      ∃ q : Q, N.reachPred (fun s => N.Q0.HasVar s) u q ∧ N.evalConfig (.var q) v = true := by
  suffices h : ∀ (S : Q → Prop) (φ : PBool Q), φ.IsDisjunctive →
      (∀ q, φ.HasVar q ↔ S q) →
      (N.evalConfig φ (u ++ v) = true ↔
        ∃ q : Q, N.reachPred S u q ∧ N.evalConfig (.var q) v = true) by
    exact h (fun s => N.Q0.HasVar s) N.Q0 hN.1 (fun _ => Iff.rfl)
  intro S φ hφ hS
  induction u generalizing S φ with
  | nil =>
      simp only [List.nil_append, reachPred]
      rw [evalConfig_eq_eval, PBool.disjunctive_eval_true_iff hφ]
      exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, (hS q).mp hq, hv⟩,
             fun ⟨q, hq, hv⟩ => ⟨q, (hS q).mpr hq, hv⟩⟩
  | cons a u ih =>
      simp only [List.cons_append, evalConfig_cons, reachPred]
      have hsub : (N.stepFormula φ a).IsDisjunctive := by
        clear ih hS
        induction φ with
        | top => cases hφ
        | bot => trivial
        | var q => exact hN.2 q a
        | and _ _ => cases hφ
        | or φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
      apply ih (fun p => ∃ q, S q ∧ (N.delta q a).HasVar p) (N.stepFormula φ a) hsub
      intro p
      dsimp only [stepFormula]
      rw [PBool.hasVar_subst_iff]
      exact ⟨fun ⟨q, hq, hp⟩ => ⟨q, (hS q).mp hq, hp⟩,
             fun ⟨q, hq, hp⟩ => ⟨q, (hS q).mpr hq, hp⟩⟩

/-- Dual property for any UFA `U`: `U.eval (u ++ v) = false` iff some state `q` reachable
along `u` rejects `v`. -/
theorem ufa_eval_append_false_iff {α Q : Type} (U : AFA α Q) (hU : U.IsUFA) (u v : List α) :
    U.eval (u ++ v) = false ↔
      ∃ q : Q, U.reachPred (fun s => U.Q0.HasVar s) u q ∧ U.evalConfig (.var q) v = false := by
  have hN : U.dual.IsNFA := dual_isNFA_of_isUFA hU
  have h1 := nfa_eval_append_iff U.dual hN u v
  have hd : U.dual.eval (u ++ v) = !(U.eval (u ++ v)) := U.dual_evalConfig U.Q0 (u ++ v)
  have hdual_has : ∀ (ψ : PBool Q) (p : Q), ψ.dual.HasVar p ↔ ψ.HasVar p := by
    intro ψ p
    induction ψ with
    | top | bot | var _ => simp [PBool.dual, PBool.HasVar]
    | and ψ₁ ψ₂ ih₁ ih₂ => simp [PBool.dual, PBool.HasVar, ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ => simp [PBool.dual, PBool.HasVar, ih₁, ih₂]
  have heq_reach : ∀ (S : Q → Prop) (x : List α),
      U.dual.reachPred S x = U.reachPred S x := by
    intro S x
    induction x generalizing S with
    | nil => rfl
    | cons a x ih =>
        dsimp only [reachPred]
        have hf : (fun p => ∃ q, S q ∧ (U.dual.delta q a).HasVar p) =
            (fun p => ∃ q, S q ∧ (U.delta q a).HasVar p) := by
          funext p
          exact propext (exists_congr fun q => and_congr_right fun _ => hdual_has (U.delta q a) p)
        rw [hf, ih]
  have hQ0 : (fun s => U.dual.Q0.HasVar s) = (fun s => U.Q0.HasVar s) := by
    funext s
    exact propext (hdual_has U.Q0 s)
  rw [hd, Bool.not_eq_true'] at h1
  rw [h1, hQ0, heq_reach]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  have hq : U.dual.evalConfig (.var q) v = !(U.evalConfig (.var q) v) :=
    U.dual_evalConfig (.var q) v
  rw [hq, Bool.not_eq_true']

end AFA

/-! ### Residual Languages and Residual Automata (Definition 3) -/

/-- Left residual language `u⁻¹ L := fun v => L (u ++ v)`. -/
def residualLang {α : Type} (L : List α → Bool) (u : List α) : List α → Bool :=
  fun v => L (u ++ v)

/-- `residualLang L [] = L`. -/
@[simp] theorem residualLang_nil {α : Type} (L : List α → Bool) :
    residualLang L [] = L := rfl

/-- `residualLang` composes along concatenation. -/
theorem residualLang_append {α : Type} (L : List α → Bool) (u₁ u₂ : List α) :
    residualLang L (u₁ ++ u₂) = residualLang (residualLang L u₁) u₂ := by
  funext v
  simp only [residualLang, List.append_assoc]

/-- An AFA `A` is residual (`RAFA`) iff every state `q` accepts some residual `u⁻¹ L(A)`
(Definition 3). -/
def IsResidual {α Q : Type} (A : AFA α Q) : Prop :=
  ∀ q : Q, ∃ u : List α, (A.fromState q).lang = residualLang A.lang u

/-- `R` is a residual language of `L`. -/
def IsResidualLang {α : Type} (L R : List α → Bool) : Prop :=
  ∃ u : List α, residualLang L u = R

/-- `R` is `∩`-composite wrt `L` iff it equals a finite intersection of other residuals of `L`. -/
def IsInterComposite {α : Type} (L R : List α → Bool) : Prop :=
  ∃ S : List (List α), (∀ u ∈ S, residualLang L u ≠ R) ∧
    (∀ w : List α, R w = true ↔ ∀ u ∈ S, L (u ++ w) = true)

/-- `R` is `∩`-prime wrt `L` (Definition 3). -/
def IsInterPrime {α : Type} (L R : List α → Bool) : Prop :=
  IsResidualLang L R ∧ ¬ IsInterComposite L R

/-- `R` is `∪`-composite wrt `L` iff it equals a finite union of other residuals of `L`. -/
def IsUnionComposite {α : Type} (L R : List α → Bool) : Prop :=
  ∃ S : List (List α), (∀ u ∈ S, residualLang L u ≠ R) ∧
    (∀ w : List α, R w = true ↔ ∃ u ∈ S, L (u ++ w) = true)

/-- `R` is `∪`-prime wrt `L` (Definition 3). -/
def IsUnionPrime {α : Type} (L R : List α → Bool) : Prop :=
  IsResidualLang L R ∧ ¬ IsUnionComposite L R

/-! ## Section 3: Universal Automata, Canonical RUFA & `UL*` (Section 3, Lemma 1, Theorem 1) -/

/-- Relational universal finite automaton (`UFA`) over alphabet `α` and state type `Q`. -/
structure UFA (α Q : Type) where
  -- Initial universal state set `Q_0 ⊆ Q`.
  Q0 : Q → Prop
  -- Accepting state set `F ⊆ Q`.
  F : Q → Prop
  -- Transition relation `δ(q₁, a) ⊆ Q`.
  delta : Q → α → Q → Prop

namespace UFA

/-- Set of states reached from state set `S` after reading `w`. -/
def stepSet {α Q : Type} (U : UFA α Q) : (Q → Prop) → List α → (Q → Prop)
  | S, [] => S
  | S, a :: w => U.stepSet (fun q' => ∃ q, S q ∧ U.delta q a q') w

/-- Universal acceptance condition: all reached states lie in `F`. -/
def Accepts {α Q : Type} (U : UFA α Q) (w : List α) : Prop :=
  ∀ q, U.stepSet U.Q0 w q → U.F q

/-- Acceptance starting from a single state `q`. -/
def AcceptsFrom {α Q : Type} (U : UFA α Q) (q : Q) (w : List α) : Prop :=
  ∀ q', U.stepSet (fun x => x = q) w q' → U.F q'

/-- Residuality for `UFA`: every state `q` accepts `u⁻¹ L(U)` for some `u`. -/
def IsResidual {α Q : Type} (U : UFA α Q) : Prop :=
  ∀ q : Q, ∃ u : List α, ∀ w : List α, U.AcceptsFrom q w ↔ U.Accepts (u ++ w)

/-- Isomorphism of UFAs via a state bijection preserving `Q0`, `F`, and `delta`. -/
def Isomorphic {α Q₁ Q₂ : Type} (U₁ : UFA α Q₁) (U₂ : UFA α Q₂) : Prop :=
  ∃ e : Q₁ ≃ Q₂,
    (∀ q, U₁.Q0 q ↔ U₂.Q0 (e q)) ∧
    (∀ q, U₁.F q ↔ U₂.F (e q)) ∧
    (∀ q₁ a q₂, U₁.delta q₁ a q₂ ↔ U₂.delta (e q₁) a (e q₂))

/-- `stepSet` on `[]`. -/
@[simp] theorem stepSet_nil {α Q : Type} (U : UFA α Q) (S : Q → Prop) :
    U.stepSet S [] = S := rfl

/-- `stepSet` distributes over `u ++ v`. -/
theorem stepSet_append {α Q : Type} (U : UFA α Q) (S : Q → Prop) (u v : List α) :
    U.stepSet S (u ++ v) = U.stepSet (U.stepSet S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih => exact ih _

/-- `stepSet` from `S` splits over elements `q ∈ S`. -/
theorem stepSet_mem_iff {α Q : Type} (U : UFA α Q) (S : Q → Prop) (w : List α) (q' : Q) :
    U.stepSet S w q' ↔ ∃ q, S q ∧ U.stepSet (fun x => x = q) w q' := by
  induction w generalizing S with
  | nil =>
      simp only [stepSet_nil]
      exact ⟨fun h => ⟨q', h, rfl⟩, fun ⟨_, hq, heq⟩ => heq ▸ hq⟩
  | cons a w ih =>
      dsimp only [stepSet]
      rw [ih (fun r => ∃ q, S q ∧ U.delta q a r)]
      constructor
      · rintro ⟨r, ⟨q, hq, hqr⟩, hr⟩
        refine ⟨q, hq, ?_⟩
        exact (ih (fun r' => ∃ y, y = q ∧ U.delta y a r')).mpr ⟨r, ⟨q, rfl, hqr⟩, hr⟩
      · rintro ⟨q, hq, hq'⟩
        obtain ⟨r, ⟨y, hy, hyr⟩, hr⟩ :=
          (ih (fun r' => ∃ y, y = q ∧ U.delta y a r')).mp hq'
        subst hy
        exact ⟨r, ⟨y, hq, hyr⟩, hr⟩

/-- `Accepts (u ++ v)` iff every state reached along `u` accepts `v`. -/
theorem accepts_append_iff {α Q : Type} (U : UFA α Q) (u v : List α) :
    U.Accepts (u ++ v) ↔ ∀ q, U.stepSet U.Q0 u q → U.AcceptsFrom q v := by
  unfold Accepts AcceptsFrom
  rw [stepSet_append]
  constructor
  · intro h q hq q' hq'
    exact h q' ((stepSet_mem_iff U _ v q').mpr ⟨q, hq, hq'⟩)
  · intro h q' hq'
    obtain ⟨q, hq, hqq'⟩ := (stepSet_mem_iff U _ v q').mp hq'
    exact h q hq q' hqq'

/-- `AcceptsFrom q (u ++ v)` iff every state reached from `q` along `u` accepts `v`. -/
theorem acceptsFrom_append_iff {α Q : Type} (U : UFA α Q) (q : Q) (u v : List α) :
    U.AcceptsFrom q (u ++ v) ↔
      ∀ q', U.stepSet (fun x => x = q) u q' → U.AcceptsFrom q' v := by
  unfold AcceptsFrom
  rw [stepSet_append]
  constructor
  · intro h q' hq' q'' hq''
    exact h q'' ((stepSet_mem_iff U _ v q'').mpr ⟨q', hq', hq''⟩)
  · intro h q'' hq''
    obtain ⟨q', hq', hqq''⟩ := (stepSet_mem_iff U _ v q'').mp hq''
    exact h q' hq' q'' hqq''

end UFA

/-- Canonical RUFA for language `L` (Definition 6): states are `∩`-prime residuals of `L`. -/
def canonicalRUFA {α : Type} (L : List α → Bool) :
    UFA α { R : List α → Bool // IsInterPrime L R } where
  Q0 R := ∀ w, L w = true → R.1 w = true
  F R := R.1 [] = true
  delta R₁ a R₂ := ∀ w, R₁.1 (a :: w) = true → R₂.1 w = true

/-- Componentwise order `r₁ ≤ r₂` on Boolean row vectors (`- ≤ +`). -/
def rowLe (r₁ r₂ : List Bool) : Prop :=
  r₁.length = r₂.length ∧ ∀ i : Nat, r₁.getD i false = true → r₂.getD i false = true

/-- Computable Boolean decider for `rowLe`. -/
def rowLeBool (r₁ r₂ : List Bool) : Bool :=
  (r₁.length == r₂.length) && (List.zipWith (fun a b => !a || b) r₁ r₂).all id

private theorem getD_eq_getElem_of_lt {α : Type} (l : List α) (d : α) {i : Nat}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- `rowLeBool r₁ r₂ = true ↔ rowLe r₁ r₂`. -/
theorem rowLeBool_eq_true_iff (r₁ r₂ : List Bool) :
    rowLeBool r₁ r₂ = true ↔ rowLe r₁ r₂ := by
  unfold rowLeBool rowLe
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i htrue => ?_⟩
    by_cases hi : i < r₁.length
    · have hi₂ : i < r₂.length := hlen ▸ hi
      have hzip : i < (List.zipWith (fun a b => !a || b) r₁ r₂).length := by
        rw [List.length_zipWith, hlen, min_self]; exact hi₂
      have hmem : (!r₁[i] || r₂[i]) ∈ List.zipWith (fun a b => !a || b) r₁ r₂ := by
        have hget := List.getElem_mem hzip
        rwa [List.getElem_zipWith] at hget
      have hb := hall _ hmem
      rw [getD_eq_getElem_of_lt r₁ false hi] at htrue
      simp only [id_eq, Bool.or_eq_true, Bool.not_eq_true', htrue] at hb
      rw [getD_eq_getElem_of_lt r₂ false hi₂]
      rcases hb with h | h
      · cases h
      · exact h
    · have hf : r₁.getD i false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rw [hf] at htrue; cases htrue
  · rintro ⟨hlen, hle⟩
    refine ⟨hlen, fun b hb => ?_⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
    rw [List.length_zipWith, hlen, min_self] at hi
    rw [List.getElem_zipWith] at hget
    rw [← hget]
    simp only [id_eq, Bool.or_eq_true, Bool.not_eq_true']
    have hi₁ : i < r₁.length := hlen ▸ hi
    by_cases hr1 : r₁[i] = true
    · have h1 := hle i ((getD_eq_getElem_of_lt r₁ false hi₁).trans hr1)
      rw [getD_eq_getElem_of_lt r₂ false hi] at h1
      exact Or.inr h1
    · exact Or.inl (Bool.eq_false_iff.mpr hr1)

/-- `rowLe` is reflexive. -/
theorem rowLe_refl (r : List Bool) : rowLe r r :=
  ⟨rfl, fun _ h => h⟩

/-- `rowLe` is transitive. -/
theorem rowLe_trans {r₁ r₂ r₃ : List Bool} (h₁₂ : rowLe r₁ r₂) (h₂₃ : rowLe r₂ r₃) :
    rowLe r₁ r₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun i h => h₂₃.2 i (h₁₂.2 i h)⟩

/-- `rowLe` is antisymmetric. -/
theorem rowLe_antisymm {r₁ r₂ : List Bool} (h₁₂ : rowLe r₁ r₂) (h₂₁ : rowLe r₂ r₁) :
    r₁ = r₂ := by
  apply List.ext_getElem h₁₂.1
  intro i h₁ h₂
  have hd1 := h₁₂.2 i
  have hd2 := h₂₁.2 i
  rw [getD_eq_getElem_of_lt r₁ false h₁, getD_eq_getElem_of_lt r₂ false h₂] at hd1 hd2
  cases hb1 : r₁[i] with
  | false =>
      cases hb2 : r₂[i] with
      | false => rfl
      | true => exact absurd (hd2 hb2) (by rw [hb1]; decide)
  | true => exact (hd1 hb1).symm

/-- Componentwise meet `r₁ ⊓ r₂` on Boolean vectors. -/
def rowMeet (r₁ r₂ : List Bool) : List Bool :=
  List.zipWith (· && ·) r₁ r₂

/-- Top vector `+^n`. -/
def rowTop (n : Nat) : List Bool :=
  List.replicate n true

/-- Meet `⊓_{r ∈ rs} r` with empty meet `+^n`. -/
def rowMeetList (n : Nat) (rs : List (List Bool)) : List Bool :=
  rs.foldr rowMeet (rowTop n)

/-- Length of `rowMeetList n rs` when all rows in `rs` have length `n`. -/
theorem rowMeetList_length (n : Nat) (rs : List (List Bool)) (hlen : ∀ r ∈ rs, r.length = n) :
    (rowMeetList n rs).length = n := by
  induction rs with
  | nil => simp [rowMeetList, rowTop]
  | cons r rs ih =>
      change (rowMeet r (rowMeetList n rs)).length = n
      simp only [rowMeet, List.length_zipWith]
      rw [hlen r List.mem_cons_self,
          ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx)), min_self]

private theorem rowMeet_getD (r₁ r₂ : List Bool) {i : Nat}
    (h₁ : i < r₁.length) (h₂ : i < r₂.length) :
    (rowMeet r₁ r₂).getD i false = (r₁.getD i false && r₂.getD i false) := by
  have hi : i < (rowMeet r₁ r₂).length := by
    simp [rowMeet, List.length_zipWith, h₁, h₂]
  dsimp only [rowMeet] at hi ⊢
  rw [getD_eq_getElem_of_lt _ false hi, List.getElem_zipWith,
      ← getD_eq_getElem_of_lt r₁ false h₁, ← getD_eq_getElem_of_lt r₂ false h₂]

/-- Entry `i` (`i < n`) of `rowMeetList n rs` is `true` iff every `r ∈ rs` has `r.getD i false = true`. -/
theorem rowMeetList_getD_eq_true (n : Nat) (rs : List (List Bool))
    (hlen : ∀ r ∈ rs, r.length = n) {i : Nat} (hi : i < n) :
    (rowMeetList n rs).getD i false = true ↔ ∀ r ∈ rs, r.getD i false = true := by
  induction rs with
  | nil =>
      simp only [rowMeetList, List.foldr_nil, rowTop]
      rw [getD_eq_getElem_of_lt _ false (by simp; exact hi)]
      simp
  | cons r rs ih =>
      change (rowMeet r (rowMeetList n rs)).getD i false = true ↔ _
      have hlen_rs : ∀ x ∈ rs, x.length = n := fun x hx => hlen x (List.mem_cons_of_mem _ hx)
      have hr_len : r.length = n := hlen r List.mem_cons_self
      have hm_len : (rowMeetList n rs).length = n := rowMeetList_length n rs hlen_rs
      have hi_r : i < r.length := by rw [hr_len]; exact hi
      have hi_m : i < (rowMeetList n rs).length := by rw [hm_len]; exact hi
      rw [rowMeet_getD r (rowMeetList n rs) hi_r hi_m, Bool.and_eq_true, ih hlen_rs,
          List.forall_mem_cons]

/-- `rowLe r (rowMeetList n rs)` holds iff `rowLe r r'` for all `r' ∈ rs`. -/
theorem rowLe_rowMeetList_iff {n : Nat} {r : List Bool} {rs : List (List Bool)}
    (hr : r.length = n) (hrs : ∀ r' ∈ rs, r'.length = n) :
    rowLe r (rowMeetList n rs) ↔ ∀ r' ∈ rs, rowLe r r' := by
  have hm_len : (rowMeetList n rs).length = n := rowMeetList_length n rs hrs
  constructor
  · intro hm r' hr'
    refine ⟨hr.trans (hrs r' hr').symm, fun i htrue => ?_⟩
    by_cases hi : i < n
    · exact (rowMeetList_getD_eq_true n rs hrs hi).mp (hm.2 i htrue) r' hr'
    · have hf : r.getD i false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt (hr ▸ hi))]
      rw [hf] at htrue; cases htrue
  · intro hall
    refine ⟨hr.trans hm_len.symm, fun i htrue => ?_⟩
    by_cases hi : i < n
    · exact (rowMeetList_getD_eq_true n rs hrs hi).mpr (fun r' hr' => (hall r' hr').2 i htrue)
    · have hf : r.getD i false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt (hr ▸ hi))]
      rw [hf] at htrue; cases htrue

/-- Length of `rowSig tbl u` equals `tbl.E.length`. -/
theorem rowSig_length {α : Type} (tbl : ObsTable α) (u : List α) :
    (rowSig tbl u).length = tbl.E.length := by
  simp [rowSig]

/-- Entry `i` of `rowSig tbl u` for `i < tbl.E.length`. -/
theorem rowSig_getD {α : Type} (tbl : ObsTable α) (u : List α) {i : Nat}
    (hi : i < tbl.E.length) :
    (rowSig tbl u).getD i false = tbl.T (u ++ tbl.E[i]) := by
  simp [rowSig, List.getD_eq_getElem?_getD, hi]

/-- Every row in `distinctRowList tbl` has length `tbl.E.length`. -/
theorem mem_distinctRowList_length {α : Type} {tbl : ObsTable α} {r : List Bool}
    (hr : r ∈ distinctRowList tbl) : r.length = tbl.E.length := by
  obtain ⟨s, _, rfl⟩ := (mem_distinctRowList_iff tbl r).mp hr
  exact rowSig_length tbl s

/-- `rowLe` between `rowSig` vectors equals pointwise implication over `e ∈ tbl.E`. -/
theorem rowLe_rowSig_iff {α : Type} (tbl : ObsTable α) (u₁ u₂ : List α) :
    rowLe (rowSig tbl u₁) (rowSig tbl u₂) ↔
      ∀ e ∈ tbl.E, tbl.T (u₁ ++ e) = true → tbl.T (u₂ ++ e) = true := by
  constructor
  · intro h e he ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have h1 : (rowSig tbl u₁).getD i false = true := by rw [rowSig_getD tbl u₁ hi]; exact ht
    have h2 := h.2 i h1
    rwa [rowSig_getD tbl u₂ hi] at h2
  · intro h
    refine ⟨(rowSig_length tbl u₁).trans (rowSig_length tbl u₂).symm, fun i htrue => ?_⟩
    by_cases hi : i < tbl.E.length
    · rw [rowSig_getD tbl u₁ hi] at htrue
      rw [rowSig_getD tbl u₂ hi]
      exact h tbl.E[i] (List.getElem_mem hi) htrue
    · have hf : (rowSig tbl u₁).getD i false = false := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (Nat.le_of_not_lt ((rowSig_length tbl u₁).symm ▸ hi))]
      rw [hf] at htrue; cases htrue

/-- A row `r` is `⊓`-composite wrt `tbl` if it equals the meet of other rows in `Rows_high(T)`
(Definition 7). -/
def IsMeetComposite {α : Type} (tbl : ObsTable α) (r : List Bool) : Prop :=
  ∃ rs : List (List Bool), (∀ r' ∈ rs, r' ∈ distinctRowList tbl ∧ r' ≠ r) ∧
    r = rowMeetList tbl.E.length rs

/-- A row `r ∈ Rows_high(T)` is `⊓`-prime if it is not `⊓`-composite (Definition 7). -/
def IsMeetPrime {α : Type} (tbl : ObsTable α) (r : List Bool) : Prop :=
  r ∈ distinctRowList tbl ∧ ¬ IsMeetComposite tbl r

/-- Computable list of `⊓`-prime rows `Primes_⊓(T)`. -/
def primesMeet {α : Type} (tbl : ObsTable α) : List (List Bool) :=
  (distinctRowList tbl).filter (fun r =>
    !(rowMeetList tbl.E.length
      ((distinctRowList tbl).filter (fun r' => (r' != r) && rowLeBool r r')) == r))

/-- Correctness of `primesMeet`: membership coincides with `IsMeetPrime`. -/
theorem mem_primesMeet_iff {α : Type} (tbl : ObsTable α) (r : List Bool) :
    r ∈ primesMeet tbl ↔ IsMeetPrime tbl r := by
  unfold primesMeet IsMeetPrime IsMeetComposite
  rw [List.mem_filter]
  apply and_congr_right
  intro hr_mem
  have hr_len : r.length = tbl.E.length := mem_distinctRowList_length hr_mem
  let superset := (distinctRowList tbl).filter (fun r' => (r' != r) && rowLeBool r r')
  have hsup_spec : ∀ r' ∈ superset, r' ∈ distinctRowList tbl ∧ r' ≠ r ∧ rowLe r r' := by
    intro r' hr'
    rw [List.mem_filter, Bool.and_eq_true, bne_iff_ne, rowLeBool_eq_true_iff] at hr'
    exact ⟨hr'.1, hr'.2.1, hr'.2.2⟩
  have hsup_len : ∀ r' ∈ superset, r'.length = tbl.E.length := fun r' hr' =>
    mem_distinctRowList_length (hsup_spec r' hr').1
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · intro hne ⟨rs, hrs_spec, hrs_eq⟩
    apply hne
    have hrs_len : ∀ r' ∈ rs, r'.length = tbl.E.length := fun r' hr' =>
      mem_distinctRowList_length (hrs_spec r' hr').1
    have hrs_le : ∀ r' ∈ rs, rowLe r r' := (rowLe_rowMeetList_iff hr_len hrs_len).mp
      (hrs_eq ▸ rowLe_refl r)
    have hsup_le : rowLe r (rowMeetList tbl.E.length superset) :=
      (rowLe_rowMeetList_iff hr_len hsup_len).mpr (fun r' hr' => (hsup_spec r' hr').2.2)
    have hm_le : rowLe (rowMeetList tbl.E.length superset) r := by
      rw [hrs_eq]
      rw [rowLe_rowMeetList_iff (rowMeetList_length _ _ hsup_len) hrs_len]
      intro r' hr'
      have hr'_in : r' ∈ superset := by
        rw [List.mem_filter, Bool.and_eq_true, bne_iff_ne, rowLeBool_eq_true_iff]
        exact ⟨(hrs_spec r' hr').1, (hrs_spec r' hr').2, hrs_le r' hr'⟩
      refine ⟨(rowMeetList_length _ _ hsup_len).trans (hrs_len r' hr').symm, fun i ht => ?_⟩
      by_cases hi : i < tbl.E.length
      · exact (rowMeetList_getD_eq_true _ _ hsup_len hi).mp ht r' hr'_in
      · have hf : (rowMeetList tbl.E.length superset).getD i false = false := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (Nat.le_of_not_lt ((rowMeetList_length _ _ hsup_len).symm ▸ hi))]
        rw [hf] at ht; cases ht
    exact rowLe_antisymm hm_le hsup_le
  · intro hnot heq
    apply hnot
    exact ⟨superset, fun r' hr' => ⟨(hsup_spec r' hr').1, (hsup_spec r' hr').2.1⟩, heq.symm⟩

/-- `primesMeet tbl` is duplicate-free. -/
theorem primesMeet_nodup {α : Type} (tbl : ObsTable α) : (primesMeet tbl).Nodup :=
  (distinctRowList_nodup tbl).filter _

private theorem rowLe_count_false_le :
    ∀ (a b : List Bool), rowLe a b → b.count false ≤ a.count false
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h => by cases h.1
  | _ :: _, [], h => by cases h.1
  | x :: xs, y :: ys, h => by
      have htail : rowLe xs ys := by
        refine ⟨Nat.succ.inj h.1, fun i ht => ?_⟩
        have h1 := h.2 (i + 1)
        simpa [List.getD_eq_getElem?_getD] using h1 (by simpa [List.getD_eq_getElem?_getD] using ht)
      have ih := rowLe_count_false_le xs ys htail
      have h0 : x = true → y = true := fun hx => by
        have h' := h.2 0 (by simp [List.getD_eq_getElem?_getD, hx])
        simpa [List.getD_eq_getElem?_getD] using h'
      cases x <;> cases y <;> simp at ih ⊢ <;> try omega
      exact absurd (h0 rfl) (by decide)

private theorem rowLe_ne_count_false_lt {a b : List Bool} (hle : rowLe a b) (hne : a ≠ b) :
    b.count false < a.count false := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact absurd rfl hne
      | cons _ _ => cases hle.1
  | cons x xs ih =>
      cases b with
      | nil => cases hle.1
      | cons y ys =>
          have htail : rowLe xs ys := by
            refine ⟨Nat.succ.inj hle.1, fun i ht => ?_⟩
            have h1 := hle.2 (i + 1)
            simpa [List.getD_eq_getElem?_getD] using
              h1 (by simpa [List.getD_eq_getElem?_getD] using ht)
          have h0 : x = true → y = true := fun hx => by
            have h' := hle.2 0 (by simp [List.getD_eq_getElem?_getD, hx])
            simpa [List.getD_eq_getElem?_getD] using h'
          by_cases hxy : x = y
          · subst hxy
            have hne_tl : xs ≠ ys := fun h => hne (congrArg (x :: ·) h)
            have hlt := ih htail hne_tl
            cases x <;> simp <;> omega
          · have hle_tl := rowLe_count_false_le xs ys htail
            cases x <;> cases y
            · exact absurd rfl hxy
            · simp; omega
            · exact absurd (h0 rfl) (by decide)
            · exact absurd rfl hxy

private theorem rowMeetList_singleton_eq {n : Nat} {r : List Bool} (hr : r.length = n) :
    r = rowMeetList n [r] := by
  apply rowLe_antisymm
  · exact (rowLe_rowMeetList_iff hr (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl; exact hr)).mpr
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact rowLe_refl _)
  · have hlen := rowMeetList_length n [r] (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl; exact hr)
    refine ⟨hlen.trans hr.symm, fun i htrue => ?_⟩
    by_cases hi : i < n
    · exact (rowMeetList_getD_eq_true n [r] (fun p hp => by
        rcases List.mem_singleton.mp hp with rfl; exact hr) hi).mp htrue r List.mem_cons_self
    · have hf : (rowMeetList n [r]).getD i false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt (hlen.symm ▸ hi))]
      rw [hf] at htrue; cases htrue

/-- Every `r ∈ distinctRowList tbl` is the meet of all `⊓`-prime rows above it. -/
theorem distinctRow_eq_meet_primes {α : Type} (tbl : ObsTable α) :
    ∀ k : Nat, ∀ r ∈ distinctRowList tbl, r.count false ≤ k →
      ∃ ps : List (List Bool), (∀ p ∈ ps, p ∈ primesMeet tbl) ∧ r = rowMeetList tbl.E.length ps := by
  intro k
  induction k with
  | zero =>
      intro r hr hcnt
      by_cases hp : r ∈ primesMeet tbl
      · exact ⟨[r], fun p h => by rcases List.mem_singleton.mp h with rfl; exact hp,
          rowMeetList_singleton_eq (mem_distinctRowList_length hr)⟩
      · have hzero : r.count false = 0 := Nat.le_zero.mp hcnt
        have hall_true : ∀ i (hi : i < r.length), r[i] = true := by
          intro i hi
          cases hb : r[i] with
          | true => rfl
          | false =>
              have hmem : false ∈ r := hb ▸ List.getElem_mem hi
              have hpos := List.count_pos_iff.mpr hmem
              omega
        have htop : r = rowTop tbl.E.length := by
          apply List.ext_getElem ((mem_distinctRowList_length hr).trans (by simp [rowTop]))
          intro i h₁ _
          rw [hall_true i h₁]
          simp [rowTop]
        exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), htop⟩
  | succ k ih =>
      intro r hr hcnt
      by_cases hp : r ∈ primesMeet tbl
      · exact ⟨[r], fun p h => by rcases List.mem_singleton.mp h with rfl; exact hp,
          rowMeetList_singleton_eq (mem_distinctRowList_length hr)⟩
      · obtain ⟨rs, hrs_spec, hrs_eq⟩ : IsMeetComposite tbl r := by
          have hnot := (mem_primesMeet_iff tbl r).not.mp hp
          unfold IsMeetPrime at hnot
          by_contra hnc
          exact hnot ⟨hr, hnc⟩
        have hr_len := mem_distinctRowList_length hr
        have hrs_len : ∀ r' ∈ rs, r'.length = tbl.E.length := fun r' hr' =>
          mem_distinctRowList_length (hrs_spec r' hr').1
        have hrs_le : ∀ r' ∈ rs, rowLe r r' := (rowLe_rowMeetList_iff hr_len hrs_len).mp
          (hrs_eq ▸ rowLe_refl r)
        have hstrict : ∀ r' ∈ rs, r'.count false ≤ k := by
          intro r' hr'
          have hlt := rowLe_ne_count_false_lt (hrs_le r' hr') (hrs_spec r' hr').2.symm
          omega
        have hdecomp : ∀ r' ∈ rs,
            ∃ ps : List (List Bool), (∀ p ∈ ps, p ∈ primesMeet tbl) ∧
              r' = rowMeetList tbl.E.length ps :=
          fun r' hr' => ih r' (hrs_spec r' hr').1 (hstrict r' hr')
        let allPs := (primesMeet tbl).filter (fun p => rowLeBool r p)
        refine ⟨allPs, fun p hp => (List.mem_filter.mp hp).1, ?_⟩
        have hallPs_len : ∀ p ∈ allPs, p.length = tbl.E.length := fun p hp =>
          mem_distinctRowList_length ((mem_primesMeet_iff tbl p).mp (List.mem_filter.mp hp).1).1
        apply rowLe_antisymm
        · exact (rowLe_rowMeetList_iff hr_len hallPs_len).mpr (fun p hp =>
            (rowLeBool_eq_true_iff r p).mp (List.mem_filter.mp hp).2)
        · have hm_len := rowMeetList_length tbl.E.length allPs hallPs_len
          refine ⟨hm_len.trans hr_len.symm, fun i ht => ?_⟩
          by_cases hi : i < tbl.E.length
          · rw [hrs_eq, rowMeetList_getD_eq_true tbl.E.length rs hrs_len hi]
            intro r' hr'
            obtain ⟨ps', hps'_prime, hr'_eq⟩ := hdecomp r' hr'
            have hps'_len : ∀ p ∈ ps', p.length = tbl.E.length := fun p hp =>
              mem_distinctRowList_length ((mem_primesMeet_iff tbl p).mp (hps'_prime p hp)).1
            rw [hr'_eq, rowMeetList_getD_eq_true tbl.E.length ps' hps'_len hi]
            intro p hp_in
            have hp_ge_r : rowLe r p := rowLe_trans (hrs_le r' hr')
              ((rowLe_rowMeetList_iff (hrs_len r' hr') hps'_len).mp (hr'_eq ▸ rowLe_refl r') p hp_in)
            have hp_allPs : p ∈ allPs := by
              rw [List.mem_filter, rowLeBool_eq_true_iff]
              exact ⟨hps'_prime p hp_in, hp_ge_r⟩
            exact (rowMeetList_getD_eq_true tbl.E.length allPs hallPs_len hi).mp ht p hp_allPs
          · have hf : (rowMeetList tbl.E.length allPs).getD i false = false := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (Nat.le_of_not_lt (hm_len.symm ▸ hi))]
            rw [hf] at ht; cases ht

/-- `⊓`-closedness (Definition 7): every lower row is a meet of `⊓`-prime rows. -/
def IsMeetClosed {α : Type} (alpha : List α) (tbl : ObsTable α) : Prop :=
  ∀ s ∈ tbl.S, ∀ a ∈ alpha,
    ∃ ps : List (List Bool), (∀ p ∈ ps, p ∈ primesMeet tbl) ∧
      rowSig tbl (s ++ [a]) = rowMeetList tbl.E.length ps

/-- Every upper row `s ∈ tbl.S` is a meet of `⊓`-prime rows. -/
theorem upper_row_eq_meet_primes {α : Type} (tbl : ObsTable α) {s : List α} (hs : s ∈ tbl.S) :
    ∃ ps : List (List Bool), (∀ p ∈ ps, p ∈ primesMeet tbl) ∧
      rowSig tbl s = rowMeetList tbl.E.length ps :=
  distinctRow_eq_meet_primes tbl ((rowSig tbl s).count false) (rowSig tbl s)
    ((mem_distinctRowList_iff tbl _).mpr ⟨s, hs, rfl⟩) (Nat.le_refl _)

/-- Universal hypothesis automaton `A(T)` over `Q = Primes_⊓(T)` (Section 3). -/
def tableToUFA {α : Type} (tbl : ObsTable α) : UFA α { r : List Bool // r ∈ primesMeet tbl } where
  Q0 q := rowLe (rowSig tbl []) q.1
  F q := tbl.T (rowRep tbl q.1) = true
  delta q₁ a q₂ := rowLe (rowSig tbl (rowRep tbl q₁.1 ++ [a])) q₂.1

/-- Compatibility between a table `T` and a UFA `U` on `W(T) = (U ∪ U Σ) V` (Definition 5). -/
def CompatibleUFA {α Q : Type} (alpha : List α) (tbl : ObsTable α) (U : UFA α Q) : Prop :=
  ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
    (U.Accepts (s ++ e) ↔ tbl.T (s ++ e) = true) ∧
    ∀ a ∈ alpha, (U.Accepts (s ++ [a] ++ e) ↔ tbl.T (s ++ [a] ++ e) = true)

private theorem ufa_prime_witness_of_false {α : Type} (tbl : ObsTable α)
    {r : List Bool} (hr_len : r.length = tbl.E.length)
    (hmeet : ∃ ps : List (List Bool), (∀ p ∈ ps, p ∈ primesMeet tbl) ∧
      r = rowMeetList tbl.E.length ps)
    {i : Nat} (hi : i < tbl.E.length) (hfalse : r.getD i false = false) :
    ∃ (p : { x : List Bool // x ∈ primesMeet tbl }), rowLe r p.1 ∧ p.1.getD i false = false := by
  obtain ⟨ps, hps_prime, hr_eq⟩ := hmeet
  have hps_len : ∀ p ∈ ps, p.length = tbl.E.length := fun p hp =>
    mem_distinctRowList_length ((mem_primesMeet_iff tbl p).mp (hps_prime p hp)).1
  by_contra hnone
  have hall : ∀ p ∈ ps, p.getD i false = true := by
    intro p hp
    have hle : rowLe r p :=
      (rowLe_rowMeetList_iff hr_len hps_len).mp (hr_eq ▸ rowLe_refl r) p hp
    cases hb : p.getD i false with
    | true => rfl
    | false =>
        exfalso
        exact hnone ⟨⟨p, hps_prime p hp⟩, hle, hb⟩
  have hmt : (rowMeetList tbl.E.length ps).getD i false = true :=
    (rowMeetList_getD_eq_true tbl.E.length ps hps_len hi).mpr hall
  rw [← hr_eq, hfalse] at hmt; cases hmt

/-- **Lemma 1 (Part 1 / Lemma 12):** For every `⊓`-prime state `r_u ∈ Q` and `v ∈ V`,
`r_u[v] = + ↔ δ(r_u, v) ⊆ F`. -/
theorem lemma1_part1 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (_hCons : IsConsistent alpha tbl)
    (hClosed : IsMeetClosed alpha tbl) :
    ∀ u ∈ tbl.S, (hu : rowSig tbl u ∈ primesMeet tbl) → ∀ v ∈ tbl.E,
      tbl.T (u ++ v) = true ↔ (tableToUFA tbl).AcceptsFrom ⟨rowSig tbl u, hu⟩ v := by
  intro u hu hprime v hv
  have hrun_gen : ∀ (v : List α), v ∈ tbl.E → ∀ (r : { x : List Bool // x ∈ primesMeet tbl }),
      (∃ u0 ∈ tbl.S, rowSig tbl u0 = r.1) →
      (tbl.T (rowRep tbl r.1 ++ v) = true ↔ (tableToUFA tbl).AcceptsFrom r v) := by
    intro v'
    induction v' with
    | nil =>
        intro _ r _
        constructor
        · intro ht q' hq'
          cases hq'
          dsimp only [tableToUFA]
          simpa only [List.append_nil] using ht
        · intro h
          have hf : (tableToUFA tbl).F r := h r rfl
          dsimp only [tableToUFA] at hf
          simpa only [List.append_nil] using hf
    | cons a v' ih =>
        intro hav' r _
        have hv'_mem : v' ∈ tbl.E := hValid.2.2.2 (a :: v') hav' v' (List.suffix_cons a v')
        have hr_mem : r.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl r.1).mp r.2).1
        have hrep := rowRep_spec tbl hr_mem
        rw [show a :: v' = [a] ++ v' from rfl, UFA.acceptsFrom_append_iff (tableToUFA tbl) r [a] v']
        have hstep_iff : ∀ r', (tableToUFA tbl).stepSet (fun x => x = r) [a] r' ↔
            rowLe (rowSig tbl (rowRep tbl r.1 ++ [a])) r'.1 := by
          intro r'
          change (∃ q, q = r ∧ (tableToUFA tbl).delta q a r') ↔ _
          exact ⟨fun ⟨_, rfl, hq⟩ => hq, fun hle => ⟨r, rfl, hle⟩⟩
        simp only [List.singleton_append, hstep_iff]
        constructor
        · intro ht r' hr'_le
          have hr'_mem : r'.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl r'.1).mp r'.2).1
          have hrep' := rowRep_spec tbl hr'_mem
          rw [← ih hv'_mem r' ⟨rowRep tbl r'.1, hrep'.1, hrep'.2⟩]
          have hT_a : tbl.T ((rowRep tbl r.1 ++ [a]) ++ v') = true := by
            simpa only [List.append_assoc, List.singleton_append] using ht
          exact (rowLe_rowSig_iff tbl _ _).mp (hrep'.2.symm ▸ hr'_le) v' hv'_mem hT_a
        · intro hall
          cases hT : tbl.T (rowRep tbl r.1 ++ a :: v') with
          | true => rfl
          | false =>
              exfalso
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hv'_mem
              have hsig_false : (rowSig tbl (rowRep tbl r.1 ++ [a])).getD idx false = false := by
                rw [rowSig_getD tbl _ hidx_lt, hidx_eq]
                simpa only [List.append_assoc, List.singleton_append] using hT
              obtain ⟨p, hp_le, hp_false⟩ := ufa_prime_witness_of_false tbl
                (rowSig_length tbl _) (hClosed (rowRep tbl r.1) hrep.1 a (halpha a)) hidx_lt hsig_false
              have hp_mem : p.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl p.1).mp p.2).1
              have hp_rep := rowRep_spec tbl hp_mem
              have hp_T : tbl.T (rowRep tbl p.1 ++ v') = true :=
                (ih hv'_mem p ⟨rowRep tbl p.1, hp_rep.1, hp_rep.2⟩).mpr (hall p hp_le)
              have hp_true : p.1.getD idx false = true := by
                rw [← hp_rep.2, rowSig_getD tbl _ hidx_lt, hidx_eq]
                exact hp_T
              rw [hp_true] at hp_false; cases hp_false
  have hmem : rowSig tbl u ∈ distinctRowList tbl :=
    (mem_distinctRowList_iff tbl _).mpr ⟨u, hu, rfl⟩
  have hrep := rowRep_spec tbl hmem
  have heq := (rowSig_eq_iff tbl (rowRep tbl (rowSig tbl u)) u).mp hrep.2 v hv
  rw [← heq]
  exact hrun_gen v hv ⟨rowSig tbl u, hprime⟩ ⟨u, hu, rfl⟩

/-- **Lemma 1 (Part 2):** `r_ε[v] = + ↔ δ(Q_0, v) ⊆ F` for all `v ∈ V`. -/
theorem lemma1_part2 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hClosed : IsMeetClosed alpha tbl) :
    ∀ v ∈ tbl.E, tbl.T v = true ↔ (tableToUFA tbl).Accepts v := by
  intro v hv
  rw [show v = [] ++ v by rfl, UFA.accepts_append_iff, List.nil_append]
  obtain ⟨ps, hps_prime, hε_eq⟩ := upper_row_eq_meet_primes tbl hValid.1
  constructor
  · intro ht q hq
    have hq_mem : q.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl q.1).mp q.2).1
    have hq_rep := rowRep_spec tbl hq_mem
    have hq_T : tbl.T (rowRep tbl q.1 ++ v) = true :=
      (rowLe_rowSig_iff tbl [] (rowRep tbl q.1)).mp (hq_rep.2.symm ▸ hq) v hv ht
    have hq_acc := (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl q.1) hq_rep.1
      (hq_rep.2.symm ▸ q.2) v hv).mp hq_T
    have hq_sub : (⟨rowSig tbl (rowRep tbl q.1), hq_rep.2.symm ▸ q.2⟩ :
        { x : List Bool // x ∈ primesMeet tbl }) = q := Subtype.ext hq_rep.2
    exact hq_sub ▸ hq_acc
  · intro hall
    cases hT : tbl.T v with
    | true => rfl
    | false =>
        exfalso
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hv
        have hsig_false : (rowSig tbl []).getD idx false = false := by
          rw [rowSig_getD tbl [] hidx_lt, hidx_eq, List.nil_append]
          exact hT
        obtain ⟨p, hp_le, hp_false⟩ := ufa_prime_witness_of_false tbl
          (rowSig_length tbl []) ⟨ps, hps_prime, hε_eq⟩ hidx_lt hsig_false
        have hp_mem : p.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl p.1).mp p.2).1
        have hp_rep := rowRep_spec tbl hp_mem
        have hp_T : tbl.T (rowRep tbl p.1 ++ v) = true :=
          (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl p.1) hp_rep.1
            (hp_rep.2.symm ▸ p.2) v hv).mpr (by simpa only [hp_rep.2] using hall p hp_le)
        have hp_true : p.1.getD idx false = true := by
          rw [← hp_rep.2, rowSig_getD tbl _ hidx_lt, hidx_eq]
          exact hp_T
        rw [hp_true] at hp_false; cases hp_false

/-- **Lemma 1 (Part 3):** If `T` and `A(T)` are compatible, then for every `u ∈ U` with `r_u ∈ Q`,
`r_u ∈ δ(Q_0, u)` and for all `r ∈ δ(Q_0, u)`, `r_u ≤ r`. -/
theorem lemma1_part3 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hClosed : IsMeetClosed alpha tbl) (hCompat : CompatibleUFA alpha tbl (tableToUFA tbl)) :
    ∀ u ∈ tbl.S, (hu : rowSig tbl u ∈ primesMeet tbl) →
      (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 u ⟨rowSig tbl u, hu⟩ ∧
      ∀ r, (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 u r → rowLe (rowSig tbl u) r.1 := by
  classical
  have hle_all : ∀ u ∈ tbl.S, ∀ r,
      (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 u r → rowLe (rowSig tbl u) r.1 := by
    intro u hu r hr
    have hr_mem : r.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl r.1).mp r.2).1
    have hr_rep := rowRep_spec tbl hr_mem
    rw [← hr_rep.2, rowLe_rowSig_iff]
    intro v hv hu_true
    have huv_acc : (tableToUFA tbl).Accepts (u ++ v) := (hCompat u hu v hv).1.mpr hu_true
    have hr_acc : (tableToUFA tbl).AcceptsFrom r v :=
      ((tableToUFA tbl).accepts_append_iff u v).mp huv_acc r hr
    exact (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl r.1) hr_rep.1
      (hr_rep.2.symm ▸ r.2) v hv).mpr (by simpa only [hr_rep.2] using hr_acc)
  intro u hu hu_prime
  refine ⟨?_, hle_all u hu⟩
  by_contra hnot_mem
  let reached := (primesMeet tbl).filter (fun p =>
    decide (∃ (hp : p ∈ primesMeet tbl), (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 u ⟨p, hp⟩))
  have h_diff_rs : ∀ p ∈ reached, p ∈ distinctRowList tbl ∧ p ≠ rowSig tbl u := by
    intro p hp
    rw [List.mem_filter] at hp
    obtain ⟨hp_prime, hp_reach⟩ := of_decide_eq_true hp.2
    have hp_mem : p ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl p).mp hp.1).1
    refine ⟨hp_mem, fun heq => hnot_mem ?_⟩
    subst heq
    exact hp_reach
  have hnot_comp : ¬ IsMeetComposite tbl (rowSig tbl u) :=
    ((mem_primesMeet_iff tbl _).mp hu_prime).2
  have hm_ne : rowSig tbl u ≠ rowMeetList tbl.E.length reached := fun heq =>
    hnot_comp ⟨reached, h_diff_rs, heq⟩
  have hreach_len : ∀ p ∈ reached, p.length = tbl.E.length := fun p hp =>
    mem_distinctRowList_length (h_diff_rs p hp).1
  have hu_le_reach : rowLe (rowSig tbl u) (rowMeetList tbl.E.length reached) := by
    rw [rowLe_rowMeetList_iff (rowSig_length tbl u) hreach_len]
    intro p hp
    rw [List.mem_filter] at hp
    obtain ⟨hp_prime, hp_reach⟩ := of_decide_eq_true hp.2
    exact hle_all u hu ⟨p, hp_prime⟩ hp_reach
  have hex_col : ∃ i, i < tbl.E.length ∧
      (rowSig tbl u).getD i false = false ∧
      (rowMeetList tbl.E.length reached).getD i false = true := by
    by_contra hnone
    apply hm_ne
    apply rowLe_antisymm hu_le_reach
    have hm_len := rowMeetList_length tbl.E.length reached hreach_len
    refine ⟨hm_len.trans (rowSig_length tbl u).symm, fun i ht => ?_⟩
    by_cases hi : i < tbl.E.length
    · cases hb : (rowSig tbl u).getD i false with
      | true => rfl
      | false => exact False.elim (hnone ⟨i, hi, hb, ht⟩)
    · have hf : (rowMeetList tbl.E.length reached).getD i false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt (hm_len.symm ▸ hi))]
      rw [hf] at ht; cases ht
  obtain ⟨i, hi, hu_false, hreach_true⟩ := hex_col
  let v := tbl.E[i]
  have hv_mem : v ∈ tbl.E := List.getElem_mem hi
  have hu_T_false : tbl.T (u ++ v) = false := by
    rwa [rowSig_getD tbl u hi] at hu_false
  have hacc_uv : (tableToUFA tbl).Accepts (u ++ v) := by
    rw [UFA.accepts_append_iff]
    intro r hr
    have hr_in_reached : r.1 ∈ reached := by
      rw [List.mem_filter]
      exact ⟨r.2, decide_eq_true ⟨r.2, hr⟩⟩
    have hr_true : r.1.getD i false = true :=
      (rowMeetList_getD_eq_true tbl.E.length reached hreach_len hi).mp hreach_true r.1 hr_in_reached
    have hr_mem : r.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl r.1).mp r.2).1
    have hr_rep := rowRep_spec tbl hr_mem
    have hr_T : tbl.T (rowRep tbl r.1 ++ v) = true := by
      rw [← hr_rep.2, rowSig_getD tbl _ hi] at hr_true
      exact hr_true
    have hr_acc := (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl r.1) hr_rep.1
      (hr_rep.2.symm ▸ r.2) v hv_mem).mp hr_T
    have hr_sub : (⟨rowSig tbl (rowRep tbl r.1), hr_rep.2.symm ▸ r.2⟩ :
        { x : List Bool // x ∈ primesMeet tbl }) = r := Subtype.ext hr_rep.2
    exact hr_sub ▸ hr_acc
  have hu_T_true := (hCompat u hu v hv_mem).1.mp hacc_uv
  rw [hu_T_true] at hu_T_false; cases hu_T_false

/-- **Lemma 1 (Part 4):** Under compatibility, `r_{u'} ≤ r_u` iff `L(A_{r_{u'}}) ⊆ L(A_{r_u})`. -/
theorem lemma1_part4 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hClosed : IsMeetClosed alpha tbl) (hCompat : CompatibleUFA alpha tbl (tableToUFA tbl)) :
    ∀ u' ∈ tbl.S, (hu' : rowSig tbl u' ∈ primesMeet tbl) →
    ∀ u ∈ tbl.S, (hu : rowSig tbl u ∈ primesMeet tbl) →
      (rowLe (rowSig tbl u') (rowSig tbl u) ↔
        ∀ w : List α,
          (tableToUFA tbl).AcceptsFrom ⟨rowSig tbl u', hu'⟩ w →
          (tableToUFA tbl).AcceptsFrom ⟨rowSig tbl u, hu⟩ w) := by
  have hstep_mono : ∀ (q₁ q₂ : { r : List Bool // r ∈ primesMeet tbl }) (a : α),
      rowLe q₁.1 q₂.1 →
      rowLe (rowSig tbl (rowRep tbl q₁.1 ++ [a])) (rowSig tbl (rowRep tbl q₂.1 ++ [a])) := by
    intro q₁ q₂ a hle
    rw [rowLe_rowSig_iff]
    intro v hv hq1_true
    have h1_rep := rowRep_spec tbl (((mem_primesMeet_iff tbl q₁.1).mp q₁.2).1)
    have h2_rep := rowRep_spec tbl (((mem_primesMeet_iff tbl q₂.1).mp q₂.2).1)
    have h1_reach : (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 (rowRep tbl q₁.1) q₁ := by
      simpa only [h1_rep.2] using
        (lemma1_part3 alpha halpha tbl hValid hCons hClosed hCompat (rowRep tbl q₁.1) h1_rep.1
          (h1_rep.2.symm ▸ q₁.2)).1
    have h2_reach : (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 (rowRep tbl q₁.1) q₂ := by
      cases hrep_q1 : rowRep tbl q₁.1 with
      | nil =>
          have hq1_eq := h1_rep.2
          rw [hrep_q1] at hq1_eq
          change rowLe (rowSig tbl []) q₂.1
          exact hq1_eq ▸ hle
      | cons b bs =>
          obtain ⟨u_pref, a_last, hsplit⟩ : ∃ u_pref a_last, rowRep tbl q₁.1 = u_pref ++ [a_last] :=
            ⟨_, _, (List.dropLast_append_getLast (by rw [hrep_q1]; simp)).symm⟩
          have hsplit' : b :: bs = u_pref ++ [a_last] := hrep_q1.symm.trans hsplit
          have hstep1 : (tableToUFA tbl).stepSet (tableToUFA tbl).Q0 (u_pref ++ [a_last]) q₁ :=
            hsplit' ▸ hrep_q1 ▸ h1_reach
          rw [UFA.stepSet_append] at hstep1
          obtain ⟨q_prev, hq_prev, hδ⟩ :=
            (UFA.stepSet_mem_iff (tableToUFA tbl) _ [a_last] q₁).mp hstep1
          obtain ⟨q_prev', rfl, hδ'⟩ := hδ
          have hδ₂ : (tableToUFA tbl).delta q_prev' a_last q₂ := rowLe_trans hδ' hle
          rw [hsplit', UFA.stepSet_append]
          exact (UFA.stepSet_mem_iff (tableToUFA tbl) _ [a_last] q₂).mpr
            ⟨q_prev', hq_prev, ⟨q_prev', rfl, hδ₂⟩⟩
    have h_av_acc : (tableToUFA tbl).Accepts (rowRep tbl q₁.1 ++ [a] ++ v) :=
      (hCompat (rowRep tbl q₁.1) h1_rep.1 v hv).2 a (halpha a) |>.mpr hq1_true
    have hq2_av : (tableToUFA tbl).AcceptsFrom q₂ (a :: v) := by
      have := ((tableToUFA tbl).accepts_append_iff (rowRep tbl q₁.1) (a :: v)).mp
        (by simpa only [List.append_assoc, List.singleton_append] using h_av_acc)
      exact this q₂ h2_reach
    have hq2_a : ∀ q', rowLe (rowSig tbl (rowRep tbl q₂.1 ++ [a])) q'.1 →
        (tableToUFA tbl).AcceptsFrom q' v := by
      intro q' hq'
      have hq'_step : (tableToUFA tbl).stepSet (fun x => x = q₂) [a] q' := ⟨q₂, rfl, hq'⟩
      exact ((tableToUFA tbl).acceptsFrom_append_iff q₂ [a] v).mp hq2_av q' hq'_step
    cases hT2 : tbl.T (rowRep tbl q₂.1 ++ [a] ++ v) with
    | true => rfl
    | false =>
        exfalso
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hv
        have hsig_false : (rowSig tbl (rowRep tbl q₂.1 ++ [a])).getD idx false = false := by
          rw [rowSig_getD tbl _ hidx_lt, hidx_eq]
          simpa only [List.append_assoc, List.singleton_append] using hT2
        obtain ⟨p, hp_le, hp_false⟩ := ufa_prime_witness_of_false tbl (rowSig_length tbl _)
          (hClosed (rowRep tbl q₂.1) h2_rep.1 a (halpha a)) hidx_lt hsig_false
        have hp_mem : p.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl p.1).mp p.2).1
        have hp_rep := rowRep_spec tbl hp_mem
        have hp_T : tbl.T (rowRep tbl p.1 ++ v) = true :=
          (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl p.1) hp_rep.1
            (hp_rep.2.symm ▸ p.2) v hv).mpr (by simpa only [hp_rep.2] using hq2_a p hp_le)
        have hp_true : p.1.getD idx false = true := by
          rw [← hp_rep.2, rowSig_getD tbl _ hidx_lt, hidx_eq]
          exact hp_T
        rw [hp_true] at hp_false; cases hp_false
  intro u' hu' hu'_p u hu hu_p
  constructor
  · intro hle w
    cases w with
    | nil =>
        intro hacc q hq
        cases hq
        have h1_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl _).mp hu'_p).1
        have h2_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl _).mp hu_p).1
        have h1_F : (tableToUFA tbl).F ⟨rowSig tbl u', hu'_p⟩ := hacc ⟨rowSig tbl u', hu'_p⟩ rfl
        dsimp only [tableToUFA] at h1_F
        have h1_T : tbl.T (rowRep tbl (rowSig tbl u') ++ []) = true := by
          simpa only [List.append_nil] using h1_F
        have h2_T : tbl.T (rowRep tbl (rowSig tbl u) ++ []) = true :=
          (rowLe_rowSig_iff tbl _ _).mp (h1_rep.2.symm ▸ h2_rep.2.symm ▸ hle) [] hValid.2.1 h1_T
        dsimp only [tableToUFA]
        simpa only [List.append_nil] using h2_T
    | cons a w =>
        intro hacc
        rw [show a :: w = [a] ++ w from rfl,
            UFA.acceptsFrom_append_iff (tableToUFA tbl) ⟨rowSig tbl u, hu_p⟩ [a] w]
        intro q hq
        obtain ⟨q0, hq0_eq, hq_le⟩ := (UFA.stepSet_mem_iff (tableToUFA tbl) _ [a] q).mp hq
        cases hq0_eq
        obtain ⟨q0', hq0'_eq, hq_le'⟩ := hq_le
        cases hq0'_eq
        have hδ_le : rowLe (rowSig tbl (rowRep tbl (rowSig tbl u') ++ [a])) q.1 :=
          rowLe_trans (hstep_mono ⟨rowSig tbl u', hu'_p⟩ ⟨rowSig tbl u, hu_p⟩ a hle) hq_le'
        have hstep_u' : (tableToUFA tbl).stepSet (fun x => x = ⟨rowSig tbl u', hu'_p⟩) [a] q :=
          ⟨⟨rowSig tbl u', hu'_p⟩, rfl, hδ_le⟩
        exact ((tableToUFA tbl).acceptsFrom_append_iff ⟨rowSig tbl u', hu'_p⟩ [a] w).mp hacc q hstep_u'
  · intro hsub
    rw [rowLe_rowSig_iff]
    intro v hv hu'_true
    have h1_acc : (tableToUFA tbl).AcceptsFrom ⟨rowSig tbl u', hu'_p⟩ v :=
      (lemma1_part1 alpha halpha tbl hValid hCons hClosed u' hu' hu'_p v hv).mp hu'_true
    have h2_acc : (tableToUFA tbl).AcceptsFrom ⟨rowSig tbl u, hu_p⟩ v := hsub v h1_acc
    exact (lemma1_part1 alpha halpha tbl hValid hCons hClosed u hu hu_p v hv).mpr h2_acc

/-- **Theorem 1 (`UL*` Canonical RUFA Theorem):** If `T` and `A(T)` are compatible, then `A(T)`
is residual, every state represents an `∩`-prime residual of `L(A(T))`, and `A(T)` is isomorphic
to `canonicalRUFA L(A(T))`. -/
theorem theorem1_tableToUFA_is_canonical_rufa {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hClosed : IsMeetClosed alpha tbl) (hCompat : CompatibleUFA alpha tbl (tableToUFA tbl)) :
    let A := tableToUFA tbl
    let L : List α → Bool := @fun w => @decide (A.Accepts w) (Classical.propDecidable _)
    A.IsResidual ∧
    (∀ q : { r : List Bool // r ∈ primesMeet tbl },
      ∃ u : List α, (∀ w, A.AcceptsFrom q w ↔ L (u ++ w) = true) ∧
        IsInterPrime L (residualLang L u)) ∧
    A.Isomorphic (canonicalRUFA L) := by
  classical
  intro A L
  have hstate_res : ∀ q : { r : List Bool // r ∈ primesMeet tbl },
      ∀ w : List α, A.AcceptsFrom q w ↔ A.Accepts (rowRep tbl q.1 ++ w) := by
    intro q w
    have hq_mem : q.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl q.1).mp q.2).1
    have hq_rep := rowRep_spec tbl hq_mem
    have hq_reach := lemma1_part3 alpha halpha tbl hValid hCons hClosed hCompat
      (rowRep tbl q.1) hq_rep.1 (hq_rep.2.symm ▸ q.2)
    constructor
    · intro hacc
      rw [UFA.accepts_append_iff]
      intro r hr
      have hle : rowLe q.1 r.1 := hq_rep.2 ▸ hq_reach.2 r hr
      have hr_mem : r.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl r.1).mp r.2).1
      have hr_rep := rowRep_spec tbl hr_mem
      exact (lemma1_part4 alpha halpha tbl hValid hCons hClosed hCompat
        (rowRep tbl q.1) hq_rep.1 (hq_rep.2.symm ▸ q.2)
        (rowRep tbl r.1) hr_rep.1 (hr_rep.2.symm ▸ r.2)).mp
        (by simpa only [hq_rep.2, hr_rep.2] using hle) w (by simpa only [hq_rep.2] using hacc)
        |> fun h => by simpa only [hr_rep.2] using h
    · intro hacc
      exact ((A.accepts_append_iff (rowRep tbl q.1) w).mp hacc) q (by
        simpa only [hq_rep.2] using hq_reach.1)
  have hL_iff : ∀ w, L w = true ↔ A.Accepts w := fun w => decide_eq_true_iff
  have hstate_prime : ∀ q : { r : List Bool // r ∈ primesMeet tbl },
      IsInterPrime L (residualLang L (rowRep tbl q.1)) := by
    intro q
    refine ⟨⟨rowRep tbl q.1, rfl⟩, ?_⟩
    rintro ⟨S, hS_ne, hS_inter⟩
    have hq_mem : q.1 ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl q.1).mp q.2).1
    have hq_rep := rowRep_spec tbl hq_mem
    have hprime_q : ¬ IsMeetComposite tbl q.1 := ((mem_primesMeet_iff tbl q.1).mp q.2).2
    let allReach := (primesMeet tbl).filter (fun p =>
      decide (∃ (hp : p ∈ primesMeet tbl), ∃ u ∈ S, A.stepSet A.Q0 u ⟨p, hp⟩))
    have hallReach_diff : ∀ p ∈ allReach, p ∈ distinctRowList tbl ∧ p ≠ q.1 := by
      intro p hp
      rw [List.mem_filter] at hp
      obtain ⟨hp_prime, u, hu_S, hu_reach⟩ := of_decide_eq_true hp.2
      refine ⟨((mem_primesMeet_iff tbl p).mp hp.1).1, ?_⟩
      intro heq
      subst heq
      apply hS_ne u hu_S
      funext w
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hLu
        have h1 : A.AcceptsFrom q w :=
          ((A.accepts_append_iff u w).mp ((hL_iff _).mp hLu)) q hu_reach
        exact (hL_iff _).mpr ((hstate_res q w).mp h1)
      · intro hLq
        exact (hS_inter w).mp hLq u hu_S
    have hq_le_reach : ∀ p ∈ allReach, rowLe q.1 p := by
      intro p hp
      rw [List.mem_filter] at hp
      obtain ⟨hp_prime, u, hu_S, hu_reach⟩ := of_decide_eq_true hp.2
      have hp_mem : p ∈ distinctRowList tbl := ((mem_primesMeet_iff tbl p).mp hp.1).1
      have hp_rep := rowRep_spec tbl hp_mem
      have hsub : ∀ w, A.AcceptsFrom q w → A.AcceptsFrom ⟨p, hp_prime⟩ w := by
        intro w hqw
        have hLq : residualLang L (rowRep tbl q.1) w = true :=
          (hL_iff _).mpr ((hstate_res q w).mp hqw)
        have hAu : A.Accepts (u ++ w) := (hL_iff _).mp ((hS_inter w).mp hLq u hu_S)
        exact ((A.accepts_append_iff u w).mp hAu) ⟨p, hp_prime⟩ hu_reach
      rw [← hq_rep.2, ← hp_rep.2]
      exact (lemma1_part4 alpha halpha tbl hValid hCons hClosed hCompat
        (rowRep tbl q.1) hq_rep.1 (hq_rep.2.symm ▸ q.2)
        (rowRep tbl p) hp_rep.1 (hp_rep.2.symm ▸ hp_prime)).mpr
        (fun w hw => hsub w (by simpa only [hq_rep.2] using hw) |> fun h => by
          simpa only [hp_rep.2] using h)
    have hreach_len : ∀ p ∈ allReach, p.length = tbl.E.length := fun p hp =>
      mem_distinctRowList_length (hallReach_diff p hp).1
    have hq_len : q.1.length = tbl.E.length := mem_distinctRowList_length hq_mem
    have hm_le : rowLe q.1 (rowMeetList tbl.E.length allReach) :=
      (rowLe_rowMeetList_iff hq_len hreach_len).mpr hq_le_reach
    have hm_ge : rowLe (rowMeetList tbl.E.length allReach) q.1 := by
      have hml := rowMeetList_length tbl.E.length allReach hreach_len
      refine ⟨hml.trans hq_len.symm, fun i ht => ?_⟩
      by_cases hi : i < tbl.E.length
      · let e := tbl.E[i]
        have he_mem : e ∈ tbl.E := List.getElem_mem hi
        have hall_S : ∀ u ∈ S, L (u ++ e) = true := by
          intro u hu_S
          rw [hL_iff, A.accepts_append_iff]
          intro r hr
          have hr_in : r.1 ∈ allReach := by
            rw [List.mem_filter]
            exact ⟨r.2, decide_eq_true ⟨r.2, u, hu_S, hr⟩⟩
          have hr_true : r.1.getD i false = true :=
            (rowMeetList_getD_eq_true tbl.E.length allReach hreach_len hi).mp ht r.1 hr_in
          have hr_rep := rowRep_spec tbl (((mem_primesMeet_iff tbl r.1).mp r.2).1)
          have hr_T : tbl.T (rowRep tbl r.1 ++ e) = true := by
            rw [← hr_rep.2, rowSig_getD tbl _ hi] at hr_true
            exact hr_true
          exact (hstate_res r e).mpr ((hCompat _ hr_rep.1 e he_mem).1.mpr hr_T)
        have hLq : residualLang L (rowRep tbl q.1) e = true := (hS_inter e).mpr hall_S
        have hTq : tbl.T (rowRep tbl q.1 ++ e) = true := (hCompat _ hq_rep.1 e he_mem).1.mp
          ((hL_iff _).mp hLq)
        rw [← hq_rep.2, rowSig_getD tbl _ hi]
        exact hTq
      · have hf : (rowMeetList tbl.E.length allReach).getD i false = false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt (hml.symm ▸ hi))]
        rw [hf] at ht; cases ht
    exact hprime_q ⟨allReach, hallReach_diff, rowLe_antisymm hm_le hm_ge⟩
  refine ⟨fun q => ⟨rowRep tbl q.1, hstate_res q⟩,
    fun q => ⟨rowRep tbl q.1, fun w => (hstate_res q w).trans (hL_iff _).symm, hstate_prime q⟩, ?_⟩
  let f : { r : List Bool // r ∈ primesMeet tbl } → { R : List α → Bool // IsInterPrime L R } :=
    fun q => ⟨residualLang L (rowRep tbl q.1), hstate_prime q⟩
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ heq
    have hlang : ∀ w, A.AcceptsFrom q₁ w ↔ A.AcceptsFrom q₂ w := by
      intro w
      have h1 := (hstate_res q₁ w).trans (hL_iff _).symm
      have h2 := (hstate_res q₂ w).trans (hL_iff _).symm
      have hreq := congrArg (fun x => x.1 w) heq
      dsimp only [f, residualLang] at hreq
      rw [h1, h2, hreq]
    have hq1_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl q₁.1).mp q₁.2).1
    have hq2_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl q₂.1).mp q₂.2).1
    have hle12 : rowLe q₁.1 q₂.1 := by
      rw [← hq1_rep.2, ← hq2_rep.2]
      exact (lemma1_part4 alpha halpha tbl hValid hCons hClosed hCompat
        (rowRep tbl q₁.1) hq1_rep.1 (hq1_rep.2.symm ▸ q₁.2)
        (rowRep tbl q₂.1) hq2_rep.1 (hq2_rep.2.symm ▸ q₂.2)).mpr
        (fun w hw => (hlang w).mp (by simpa only [hq1_rep.2] using hw) |> fun h => by
          simpa only [hq2_rep.2] using h)
    have hle21 : rowLe q₂.1 q₁.1 := by
      rw [← hq1_rep.2, ← hq2_rep.2]
      exact (lemma1_part4 alpha halpha tbl hValid hCons hClosed hCompat
        (rowRep tbl q₂.1) hq2_rep.1 (hq2_rep.2.symm ▸ q₂.2)
        (rowRep tbl q₁.1) hq1_rep.1 (hq1_rep.2.symm ▸ q₁.2)).mpr
        (fun w hw => (hlang w).mpr (by simpa only [hq2_rep.2] using hw) |> fun h => by
          simpa only [hq1_rep.2] using h)
    exact Subtype.ext (rowLe_antisymm hle12 hle21)
  have hf_surj : Function.Surjective f := by
    rintro ⟨R, ⟨u, rfl⟩, hR_prime⟩
    let reached := (primesMeet tbl).filter (fun p =>
      decide (∃ (hp : p ∈ primesMeet tbl), A.stepSet A.Q0 u ⟨p, hp⟩))
    let S_u := reached.map (fun p => rowRep tbl p)
    have h_eq : ∀ w, residualLang L u w = true ↔ ∀ x ∈ S_u, L (x ++ w) = true := by
      intro w
      simp only [residualLang, hL_iff, A.accepts_append_iff, S_u, List.mem_map]
      constructor
      · rintro h x ⟨p, hp, rfl⟩
        rw [List.mem_filter] at hp
        obtain ⟨hp_prime, hp_reach⟩ := of_decide_eq_true hp.2
        exact (A.accepts_append_iff (rowRep tbl p) w).mp
          ((hstate_res ⟨p, hp_prime⟩ w).mp (h ⟨p, hp_prime⟩ hp_reach))
      · intro h q hq
        have hq_in : q.1 ∈ reached := by
          rw [List.mem_filter]
          exact ⟨q.2, decide_eq_true ⟨q.2, hq⟩⟩
        exact (hstate_res q w).mpr
          ((A.accepts_append_iff (rowRep tbl q.1) w).mpr (h (rowRep tbl q.1) ⟨q.1, hq_in, rfl⟩))
    by_cases h_exists : ∃ x ∈ S_u, residualLang L x = residualLang L u
    · obtain ⟨x, hx_mem, hx_eq⟩ := h_exists
      simp only [S_u, List.mem_map] at hx_mem
      obtain ⟨p, hp, rfl⟩ := hx_mem
      rw [List.mem_filter] at hp
      exact ⟨⟨p, hp.1⟩, Subtype.ext hx_eq⟩
    · exfalso
      exact hR_prime ⟨S_u, fun x hx heq => h_exists ⟨x, hx, heq⟩, h_eq⟩
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro q
    have hq_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl q.1).mp q.2).1
    constructor
    · intro hQ0 w hLw
      have hAw : A.Accepts w := (hL_iff w).mp hLw
      have hqw : A.AcceptsFrom q w := ((A.accepts_append_iff [] w).mp hAw) q hQ0
      exact (hL_iff _).mpr ((hstate_res q w).mp hqw)
    · intro hsub
      change rowLe (rowSig tbl []) q.1
      rw [← hq_rep.2, rowLe_rowSig_iff]
      intro v hv hε_v
      have hLv : L v = true :=
        (hL_iff v).mpr ((lemma1_part2 alpha halpha tbl hValid hCons hClosed v hv).mp hε_v)
      have hAqv : A.AcceptsFrom q v := (hstate_res q v).mpr ((hL_iff _).mp (hsub v hLv))
      exact (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl q.1) hq_rep.1
        (hq_rep.2.symm ▸ q.2) v hv).mpr (by simpa only [hq_rep.2] using hAqv)
  · intro q
    have hq_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl q.1).mp q.2).1
    have hL0 : L (rowRep tbl q.1 ++ []) = true ↔ A.AcceptsFrom q [] :=
      (hL_iff _).trans (hstate_res q []).symm
    change tbl.T (rowRep tbl q.1) = true ↔ L (rowRep tbl q.1 ++ []) = true
    rw [hL0]
    exact ⟨fun ht q' hq' => by cases hq'; exact ht, fun h => h q rfl⟩
  · intro q₁ a q₂
    have h1_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl q₁.1).mp q₁.2).1
    have h2_rep := rowRep_spec tbl ((mem_primesMeet_iff tbl q₂.1).mp q₂.2).1
    constructor
    · intro hδ w hw
      have hAw : A.AcceptsFrom q₁ (a :: w) := (hstate_res q₁ (a :: w)).mpr ((hL_iff _).mp hw)
      have hq2_w : A.AcceptsFrom q₂ w :=
        ((A.acceptsFrom_append_iff q₁ [a] w).mp hAw) q₂ ⟨q₁, rfl, hδ⟩
      exact (hL_iff _).mpr ((hstate_res q₂ w).mp hq2_w)
    · intro hsub
      change rowLe (rowSig tbl (rowRep tbl q₁.1 ++ [a])) q₂.1
      rw [← h2_rep.2, rowLe_rowSig_iff]
      intro v hv ht1
      have h_av : A.Accepts (rowRep tbl q₁.1 ++ [a] ++ v) :=
        (hCompat (rowRep tbl q₁.1) h1_rep.1 v hv).2 a (halpha a) |>.mpr ht1
      have hq1_av : A.AcceptsFrom q₁ (a :: v) :=
        (hstate_res q₁ (a :: v)).mpr (by simpa only [List.append_assoc, List.singleton_append] using h_av)
      have hLq1 : L (rowRep tbl q₁.1 ++ a :: v) = true :=
        (hL_iff _).mpr ((hstate_res q₁ (a :: v)).mp hq1_av)
      have hAq2 : A.AcceptsFrom q₂ v := (hstate_res q₂ v).mpr ((hL_iff _).mp (hsub v hLq1))
      exact (lemma1_part1 alpha halpha tbl hValid hCons hClosed (rowRep tbl q₂.1) h2_rep.1
        (h2_rep.2.symm ▸ q₂.2) v hv).mpr (by simpa only [h2_rep.2] using hAq2)

/-! ## Section 4: Positive Basis Automata `A^P(T)` & Lemmas 2–5 (`AL**` Definitions 8–10) -/

/-- Evaluate a formula over row vectors on column index `i`. -/
def evalRowAt (i : Nat) (φ : PBool (List Bool)) : Bool :=
  φ.eval (fun r => r.getD i false)

/-- Vector evaluation `⟦φ⟧` of a formula over rows (length `tbl.E.length`). -/
def evalRows {α : Type} (tbl : ObsTable α) (φ : PBool (List Bool)) : List Bool :=
  (List.range tbl.E.length).map (fun i => evalRowAt i φ)

/-- Maximal monomial `M^P(v)` for column index `i` (Definition 8). -/
def monomialP (P : List (List Bool)) (i : Nat) : PBool (List Bool) :=
  PBool.mkAnd (P.filter (fun p => p.getD i false))

/-- Canonical DNF formula `b_P(r)` representing row `r` over basis `P` (Definition 8). -/
def bP {α : Type} (tbl : ObsTable α) (P : List (List Bool)) (r : List Bool) :
    PBool (List Bool) :=
  PBool.mkOr ((List.range tbl.E.length).filterMap (fun i =>
    if r.getD i false then some (monomialP P i) else none))

/-- Length of `evalRows tbl φ` equals `tbl.E.length`. -/
theorem evalRows_length {α : Type} (tbl : ObsTable α) (φ : PBool (List Bool)) :
    (evalRows tbl φ).length = tbl.E.length := by
  simp [evalRows]

/-- Entry `i` of `evalRows tbl φ` equals `evalRowAt i φ`. -/
theorem evalRows_getD {α : Type} (tbl : ObsTable α) (φ : PBool (List Bool))
    {i : Nat} (hi : i < tbl.E.length) :
    (evalRows tbl φ).getD i false = evalRowAt i φ := by
  simp [evalRows, List.getD_eq_getElem?_getD, hi]

/-- Every variable appearing in `monomialP P i` belongs to `P`. -/
theorem hasVar_monomialP_mem (P : List (List Bool)) (i : Nat) {p : List Bool}
    (hp : (monomialP P i).HasVar p) : p ∈ P := by
  unfold monomialP at hp
  rw [PBool.hasVar_mkAnd_iff, List.mem_filter] at hp
  exact hp.1

/-- Every variable appearing in `bP tbl P r` belongs to `P`. -/
theorem hasVar_bP_mem {α : Type} (tbl : ObsTable α) (P : List (List Bool)) (r : List Bool)
    {p : List Bool} (hp : (bP tbl P r).HasVar p) : p ∈ P := by
  unfold bP at hp
  rw [PBool.hasVar_mkOr_iff] at hp
  obtain ⟨φ, hφ_mem, hφ_var⟩ := hp
  rw [List.mem_filterMap] at hφ_mem
  obtain ⟨i, _, hi⟩ := hφ_mem
  split_ifs at hi
  cases hi
  exact hasVar_monomialP_mem P i hφ_var

/-- Evaluation of `monomialP P i` at column `j`. -/
theorem evalRowAt_monomialP_iff (P : List (List Bool)) (i j : Nat) :
    evalRowAt j (monomialP P i) = true ↔
      ∀ p ∈ P, p.getD i false = true → p.getD j false = true := by
  simp only [evalRowAt, monomialP, PBool.eval_mkAnd, List.all_eq_true, List.mem_filter]
  exact ⟨fun h p hp hi => h p ⟨hp, hi⟩, fun h p ⟨hp, hi⟩ => h p hp hi⟩

/-- Characterization of `evalRowAt j (bP tbl P r)`. -/
theorem evalRowAt_bP_iff {α : Type} (tbl : ObsTable α) (P : List (List Bool)) (r : List Bool)
    (j : Nat) :
    evalRowAt j (bP tbl P r) = true ↔
      ∃ i < tbl.E.length, r.getD i false = true ∧
        ∀ p ∈ P, p.getD i false = true → p.getD j false = true := by
  simp only [evalRowAt, bP, PBool.eval_mkOr, List.any_eq_true, List.mem_filterMap,
    List.mem_range]
  constructor
  · rintro ⟨φ, ⟨i, hi, hif⟩, hφ⟩
    split_ifs at hif with hri
    cases hif
    exact ⟨i, hi, hri, (evalRowAt_monomialP_iff P i j).mp hφ⟩
  · rintro ⟨i, hi, hri, hall⟩
    refine ⟨monomialP P i, ⟨i, hi, ?_⟩, (evalRowAt_monomialP_iff P i j).mpr hall⟩
    simp only [hri, ↓reduceIte]

/-- **Canonical Basis Representation (`isGenByBasis_iff_bP`):**
A length-`tbl.E.length` vector `r` lies in `⟦F(P)⟧` iff `evalRows tbl (bP tbl P r) = r`. -/
theorem isGenByBasis_iff_bP {α : Type} (tbl : ObsTable α) (P : List (List Bool)) (r : List Bool)
    (hr : r.length = tbl.E.length) :
    (∃ φ : PBool (List Bool), (∀ p, φ.HasVar p → p ∈ P) ∧ evalRows tbl φ = r) ↔
      evalRows tbl (bP tbl P r) = r := by
  constructor
  · rintro ⟨φ, hvars, hφ⟩
    apply List.ext_getElem (by rw [evalRows_length, hr])
    intro j hj1 hj2
    rw [evalRows_length] at hj1
    simp only [evalRows, List.getElem_map, List.getElem_range]
    cases hb : r[j] with
    | true =>
        have hr_getD : r.getD j false = true := by
          simp [List.getD_eq_getElem?_getD, hj2, hb]
        exact (evalRowAt_bP_iff tbl P r j).mpr ⟨j, hj1, hr_getD, fun _ _ h => h⟩
    | false =>
        by_contra hnot
        have htrue : evalRowAt j (bP tbl P r) = true := Bool.eq_true_of_not_eq_false hnot
        obtain ⟨i, hi, hri, hall⟩ := (evalRowAt_bP_iff tbl P r j).mp htrue
        have hφi : evalRowAt i φ = true := by
          have := congrArg (fun l => l.getD i false) hφ
          rwa [evalRows_getD tbl φ hi, hri] at this
        have hφj : evalRowAt j φ = true := by
          unfold evalRowAt at hφi ⊢
          have hcongr : φ.eval (fun p => p.getD i false) =
              φ.eval (fun p => if p ∈ P then p.getD i false else false) :=
            PBool.eval_congr_on φ (fun p hp => by simp [hvars p hp])
          have hcongr2 : φ.eval (fun p => p.getD j false) =
              φ.eval (fun p => if p ∈ P then p.getD j false else false) :=
            PBool.eval_congr_on φ (fun p hp => by simp [hvars p hp])
          rw [hcongr2]
          apply PBool.eval_mono (val₁ := fun p => if p ∈ P then p.getD i false else false)
          · intro p hp_if
            split_ifs at hp_if with hpP
            simp only [hpP, ↓reduceIte]
            exact hall p hpP hp_if
          · rwa [← hcongr]
        have hrj : r.getD j false = true := by
          have := congrArg (fun l => l.getD j false) hφ
          rw [evalRows_getD tbl φ hj1, hφj] at this
          exact this.symm
        have hrj' : r.getD j false = false := by simp [List.getD_eq_getElem?_getD, hj2, hb]
        rw [hrj] at hrj'; cases hrj'
  · intro hbP
    exact ⟨bP tbl P r, fun p hp => hasVar_bP_mem tbl P r hp, hbP⟩

/-- Decidable check whether vector `r` is generated by `P` on `tbl`. -/
def isGenCheck {α : Type} (tbl : ObsTable α) (P : List (List Bool)) (r : List Bool) : Bool :=
  evalRows tbl (bP tbl P r) == r

/-- `P ⊆ Rows_high(T)` is a positive Boolean basis for `tbl` (Definition 8). -/
def IsBasis {α : Type} (alpha : List α) (tbl : ObsTable α) (P : List (List Bool)) : Prop :=
  (∀ p ∈ P, p ∈ distinctRowList tbl) ∧
  (∀ s ∈ tbl.S, evalRows tbl (bP tbl P (rowSig tbl s)) = rowSig tbl s) ∧
  (∀ s ∈ tbl.S, ∀ a ∈ alpha, evalRows tbl (bP tbl P (rowSig tbl (s ++ [a]))) = rowSig tbl (s ++ [a]))

/-- Decidable check for `IsBasis`. -/
def isBasisCheck {α : Type} (alpha : List α) (tbl : ObsTable α) (P : List (List Bool)) : Bool :=
  P.all (fun p => (distinctRowList tbl).contains p) &&
  tbl.S.all (fun s => isGenCheck tbl P (rowSig tbl s)) &&
  tbl.S.all (fun s => alpha.all (fun a => isGenCheck tbl P (rowSig tbl (s ++ [a]))))

/-- `isBasisCheck` coincides with `IsBasis`. -/
theorem isBasisCheck_eq_true_iff {α : Type} (alpha : List α) (tbl : ObsTable α)
    (P : List (List Bool)) :
    isBasisCheck alpha tbl P = true ↔ IsBasis alpha tbl P := by
  simp only [isBasisCheck, isGenCheck, IsBasis, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq]
  tauto

/-- `P` is a minimal basis for `tbl` iff it is duplicate-free, a basis, and no proper subset is
a basis (Definition 8). -/
def IsMinimalBasis {α : Type} (alpha : List α) (tbl : ObsTable α) (P : List (List Bool)) : Prop :=
  P.Nodup ∧ IsBasis alpha tbl P ∧ ∀ p ∈ P, ¬ IsBasis alpha tbl (P.erase p)

/-- Translate a formula over row vectors `PBool (List Bool)` to `PBool (Fin P.length)`. -/
def toFinPBool (P : List (List Bool)) (φ : PBool (List Bool)) : PBool (Fin P.length) :=
  φ.subst (fun r =>
    let i := P.idxOf r
    if h : i < P.length then .var ⟨i, h⟩ else .bot)

/-- Evaluation of `toFinPBool P φ` agrees with `φ.eval` when every variable of `φ` lies in `P`. -/
theorem eval_toFinPBool {P : List (List Bool)} {φ : PBool (List Bool)}
    (_hvars : ∀ p, φ.HasVar p → p ∈ P) (val : Fin P.length → Bool) :
    (toFinPBool P φ).eval val =
      φ.eval (fun p => if h : P.idxOf p < P.length then val ⟨P.idxOf p, h⟩ else false) := by
  unfold toFinPBool
  rw [PBool.eval_subst]
  apply PBool.eval_congr_on
  intro p _
  dsimp only
  split_ifs <;> rfl

/-- Evaluation of `toFinPBool P φ` against a row-indexed valuation `fun i => g P[i]`. -/
theorem eval_toFinPBool_getElem {P : List (List Bool)} {φ : PBool (List Bool)}
    (hvars : ∀ p, φ.HasVar p → p ∈ P) (g : List Bool → Bool) :
    (toFinPBool P φ).eval (fun i : Fin P.length => g P[i.val]) = φ.eval g := by
  rw [eval_toFinPBool hvars]
  apply PBool.eval_congr_on
  intro p hp
  have hp_mem : p ∈ P := hvars p hp
  have hlt : P.idxOf p < P.length := List.idxOf_lt_length_of_mem hp_mem
  simp only [hlt, ↓reduceDIte, List.getElem_idxOf hlt]

/-- Alternating hypothesis automaton `A^P(T)` over state set `Fin P.length` (Definition 10). -/
def tableToAFA {α : Type} (tbl : ObsTable α) (P : List (List Bool)) :
    AFA α (Fin P.length) where
  Q0 := toFinPBool P (bP tbl P (rowSig tbl []))
  F i := tbl.T (rowRep tbl P[i.val])
  delta i a := toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a])))

/-- Compatibility between a table `T` and an `AFA` `A` on `W(T)` (Definition 5). -/
def CompatibleAFA {α Q : Type} (alpha : List α) (tbl : ObsTable α) (A : AFA α Q) : Prop :=
  ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
    A.eval (s ++ e) = tbl.T (s ++ e) ∧
    ∀ a ∈ alpha, A.eval (s ++ [a] ++ e) = tbl.T (s ++ [a] ++ e)

/-- **Lemma 2 (`tableToAFA_lemma2`):** For any formula `φ` over `P` and `tbl.E[i₀] = []`,
`(toFinPBool P φ).eval (tableToAFA tbl P).F = evalRowAt i₀ φ`. -/
theorem tableToAFA_lemma2 {α : Type} (tbl : ObsTable α) (P : List (List Bool))
    (hP : ∀ p ∈ P, p ∈ distinctRowList tbl) {i₀ : Nat} (hi₀ : i₀ < tbl.E.length)
    (hE0 : tbl.E[i₀] = []) {φ : PBool (List Bool)} (hvars : ∀ p, φ.HasVar p → p ∈ P) :
    (toFinPBool P φ).eval (tableToAFA tbl P).F = evalRowAt i₀ φ := by
  rw [eval_toFinPBool hvars]
  apply PBool.eval_congr_on
  intro p hp
  have hp_mem : p ∈ P := hvars p hp
  have hlt : P.idxOf p < P.length := List.idxOf_lt_length_of_mem hp_mem
  simp only [hlt, ↓reduceDIte, tableToAFA]
  have hget : P[P.idxOf p] = p := List.getElem_idxOf hlt
  have hrep := rowRep_spec tbl (hP p hp_mem)
  have hT_eq : tbl.T (rowRep tbl P[P.idxOf p]) = (rowSig tbl (rowRep tbl p)).getD i₀ false := by
    rw [hget]
    simp only [rowSig, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi₀, hE0, List.append_nil, Option.map_some, Option.getD_some]
  rw [hT_eq, hrep.2]

/-- **Lemma 3 (`tableToAFA_lemma3`):** For every `r ∈ P` and `v ∈ tbl.E` (at index `j`),
`Lδ(r, v)M = r[v]`. -/
theorem tableToAFA_lemma3 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (P : List (List Bool))
    (hValid : ValidTable tbl) (hBasis : IsBasis alpha tbl P) :
    ∀ (v : List α), v ∈ tbl.E → ∀ (j : Nat) (hj : j < tbl.E.length), tbl.E[j] = v →
      ∀ i : Fin P.length,
        (tableToAFA tbl P).evalConfig (.var i) v = P[i.val].getD j false := by
  intro v
  induction v with
  | nil =>
      intro hv j hj hEj i
      have hi_dist : P[i.val] ∈ distinctRowList tbl := hBasis.1 P[i.val] (List.getElem_mem i.isLt)
      have hrep := rowRep_spec tbl hi_dist
      have hT : tbl.T (rowRep tbl P[i.val]) = (rowSig tbl (rowRep tbl P[i.val])).getD j false := by
        simp only [rowSig, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hj, hEj, List.append_nil, Option.map_some, Option.getD_some]
      change tbl.T (rowRep tbl P[i.val]) = P[i.val].getD j false
      rw [hT, hrep.2]
  | cons a v' ih =>
      intro hav' j hj hEj i
      have hv' : v' ∈ tbl.E := hValid.2.2.2 (a :: v') hav' v' (List.suffix_cons a v')
      obtain ⟨j', hj', hEj'⟩ := List.getElem_of_mem hv'
      rw [AFA.evalConfig_cons]
      change (tableToAFA tbl P).evalConfig
        (toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a])))) v' =
        P[i.val].getD j false
      rw [AFA.evalConfig_eq_eval]
      have hvars : ∀ p, (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))).HasVar p → p ∈ P :=
        fun p hp => hasVar_bP_mem tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a])) hp
      have hcongr : (toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a])))).eval
          (fun i' => (tableToAFA tbl P).evalConfig (.var i') v') =
          (toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a])))).eval
          (fun i' => P[i'.val].getD j' false) := by
        apply PBool.eval_congr_on
        intro i' _
        exact ih hv' j' hj' hEj' i'
      rw [hcongr, eval_toFinPBool_getElem hvars (fun p => p.getD j' false)]
      change evalRowAt j' (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))) =
        P[i.val].getD j false
      rw [← evalRows_getD tbl _ hj']
      have hi_dist : P[i.val] ∈ distinctRowList tbl := hBasis.1 P[i.val] (List.getElem_mem i.isLt)
      have hrep := rowRep_spec tbl hi_dist
      rw [hBasis.2.2 (rowRep tbl P[i.val]) hrep.1 a (halpha a)]
      have hT_eq : (rowSig tbl (rowRep tbl P[i.val] ++ [a])).getD j' false =
          (rowSig tbl (rowRep tbl P[i.val])).getD j false := by
        rw [rowSig_getD tbl _ hj', rowSig_getD tbl _ hj, hEj', hEj,
            List.append_assoc, List.singleton_append]
      rw [hT_eq, hrep.2]

/-- **Lemma 4 (`tableToAFA_lemma4`):** For every formula `φ` over `P` and `v ∈ tbl.E` (at index
`j`), `(tableToAFA tbl P).evalConfig (toFinPBool P φ) v = evalRowAt j φ`. -/
theorem tableToAFA_lemma4 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (P : List (List Bool))
    (hValid : ValidTable tbl) (hBasis : IsBasis alpha tbl P)
    {φ : PBool (List Bool)} (hvars : ∀ p, φ.HasVar p → p ∈ P)
    {j : Nat} (hj : j < tbl.E.length) :
    (tableToAFA tbl P).evalConfig (toFinPBool P φ) tbl.E[j] = evalRowAt j φ := by
  rw [AFA.evalConfig_eq_eval]
  have hcongr : (toFinPBool P φ).eval (fun i => (tableToAFA tbl P).evalConfig (.var i) tbl.E[j]) =
      (toFinPBool P φ).eval (fun i => P[i.val].getD j false) := by
    apply PBool.eval_congr_on
    intro i _
    exact tableToAFA_lemma3 alpha halpha tbl P hValid hBasis tbl.E[j]
      (List.getElem_mem hj) j hj rfl i
  rw [hcongr]
  exact eval_toFinPBool_getElem hvars (fun p => p.getD j false)

/-- Evaluating `A^P(T)` from `Q0` on any `v ∈ tbl.E` matches `tbl.T v`. -/
theorem tableToAFA_eval_col {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (P : List (List Bool))
    (hValid : ValidTable tbl) (hBasis : IsBasis alpha tbl P)
    {v : List α} (hv : v ∈ tbl.E) :
    (tableToAFA tbl P).eval v = tbl.T v := by
  obtain ⟨j, hj, hEj⟩ := List.getElem_of_mem hv
  have hvars : ∀ p, (bP tbl P (rowSig tbl [])).HasVar p → p ∈ P :=
    fun p hp => hasVar_bP_mem tbl P (rowSig tbl []) hp
  change (tableToAFA tbl P).evalConfig (toFinPBool P (bP tbl P (rowSig tbl []))) v = tbl.T v
  rw [← hEj, tableToAFA_lemma4 alpha halpha tbl P hValid hBasis hvars hj]
  rw [← evalRows_getD tbl _ hj, hBasis.2.1 [] hValid.1, rowSig_getD tbl [] hj, hEj, List.nil_append]

/-- **Lemma 5 (`tableToAFA_lemma5`):** If `T` and `A^P(T)` are compatible, then for every `u ∈ U`
with `r_u ∈ P`, `L(A^P_{r_u}(T)) ⊆ u⁻¹ L(A^P(T))`. -/
theorem tableToAFA_lemma5 {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (P : List (List Bool))
    (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl) (hBasis : IsBasis alpha tbl P)
    (hCompat : CompatibleAFA alpha tbl (tableToAFA tbl P))
    {u : List α} (hu : u ∈ tbl.S) {i : Fin P.length} (hi : P[i.val] = rowSig tbl u)
    (w : List α) :
    ((tableToAFA tbl P).fromState i).eval w = true →
    (tableToAFA tbl P).eval (u ++ w) = true := by
  intro hw
  let A := tableToAFA tbl P
  cases w with
  | nil =>
      have h1 : tbl.T (rowRep tbl P[i.val]) = true := hw
      have hmem : rowSig tbl u ∈ distinctRowList tbl :=
        (mem_distinctRowList_iff tbl _).mpr ⟨u, hu, rfl⟩
      have hrep := rowRep_spec tbl (hi ▸ hmem)
      have hT_u : tbl.T (u ++ []) = true := by
        have h1' : tbl.T (rowRep tbl P[i.val] ++ []) = true := by
          simpa only [List.append_nil] using h1
        have := (rowSig_eq_iff tbl (rowRep tbl P[i.val]) u).mp (hrep.2.trans hi) [] hValid.2.1
        exact this.symm.trans h1'
      exact (hCompat u hu [] hValid.2.1).1.trans hT_u
  | cons a w' =>
      have h_step_w' : A.evalConfig (A.delta i a) w' = true := by
        have hw' : A.evalConfig (.var i) (a :: w') = true := by
          dsimp only [AFA.eval, AFA.fromState] at hw
          rw [AFA.fromConfig_evalConfig] at hw
          exact hw
        rwa [AFA.evalConfig_cons] at hw'
      have hi_mem : rowSig tbl u ∈ distinctRowList tbl :=
        (mem_distinctRowList_iff tbl _).mpr ⟨u, hu, rfl⟩
      have hi_rep := rowRep_spec tbl (hi ▸ hi_mem)
      have hcons_ua : rowSig tbl (rowRep tbl P[i.val] ++ [a]) = rowSig tbl (u ++ [a]) :=
        hCons (rowRep tbl P[i.val]) hi_rep.1 u hu (hi_rep.2.trans hi) a (halpha a)
      have h_bP : A.evalConfig (toFinPBool P (bP tbl P (rowSig tbl (u ++ [a])))) w' = true := by
        dsimp only [A, tableToAFA] at h_step_w' ⊢
        rwa [← hcons_ua]
      rw [AFA.evalConfig_eq_eval] at h_bP
      have hvars_ua : ∀ p, (bP tbl P (rowSig tbl (u ++ [a]))).HasVar p → p ∈ P :=
        fun p hp => hasVar_bP_mem tbl P (rowSig tbl (u ++ [a])) hp
      rw [eval_toFinPBool hvars_ua] at h_bP
      have h_exists_mon : ∃ j < tbl.E.length, (rowSig tbl (u ++ [a])).getD j false = true ∧
          ∀ p ∈ P, p.getD j false = true →
            (if h : P.idxOf p < P.length then
              A.evalConfig (.var ⟨P.idxOf p, h⟩) w' else false) = true := by
        have h_mon : ∀ (fs : List (PBool (List Bool))) (val : List Bool → Bool),
            (PBool.mkOr fs).eval val = true → ∃ φ ∈ fs, φ.eval val = true := by
          intro fs val hfs
          rw [PBool.eval_mkOr, List.any_eq_true] at hfs
          exact hfs
        obtain ⟨φ, hφ_mem, hφ_val⟩ := h_mon _ _ h_bP
        rw [List.mem_filterMap] at hφ_mem
        obtain ⟨j, hj_range, hj_if⟩ := hφ_mem
        rw [List.mem_range] at hj_range
        split_ifs at hj_if with hgetD
        cases hj_if
        refine ⟨j, hj_range, hgetD, fun p hpP hpj => ?_⟩
        simp only [monomialP, PBool.eval_mkAnd, List.all_eq_true, List.mem_filter] at hφ_val
        exact hφ_val p ⟨hpP, hpj⟩
      obtain ⟨j, hj, hT_uaj, h_all_p⟩ := h_exists_mon
      let v := tbl.E[j]
      have hv_mem : v ∈ tbl.E := List.getElem_mem hj
      have hT_uav : tbl.T (u ++ [a] ++ v) = true := by
        simpa only [rowSig_getD tbl (u ++ [a]) hj] using hT_uaj
      have hA_uav : A.eval (u ++ [a] ++ v) = true :=
        (hCompat u hu v hv_mem).2 a (halpha a) |>.trans hT_uav
      have hA_uav' :
          (A.stepWord A.Q0 u).eval (fun q : Fin P.length => A.evalConfig (A.delta q a) v) = true := by
        rw [List.append_assoc, List.singleton_append] at hA_uav
        rw [AFA.eval_append] at hA_uav
        exact hA_uav
      rw [AFA.eval_append]
      apply PBool.eval_mono _ (A.stepWord A.Q0 u) hA_uav'
      intro q hq_v
      change A.evalConfig (.var q) (a :: w') = true
      rw [AFA.evalConfig_cons, AFA.evalConfig_eq_eval]
      have hq_mem : P[q.val] ∈ distinctRowList tbl := hBasis.1 P[q.val] (List.getElem_mem q.isLt)
      have hq_rep := rowRep_spec tbl hq_mem
      have hq_vars : ∀ p, (bP tbl P (rowSig tbl (rowRep tbl P[q.val] ++ [a]))).HasVar p → p ∈ P :=
        fun p hp => hasVar_bP_mem tbl P _ hp
      have hq_v_val : evalRowAt j (bP tbl P (rowSig tbl (rowRep tbl P[q.val] ++ [a]))) = true := by
        rw [← tableToAFA_lemma4 alpha halpha tbl P hValid hBasis hq_vars hj]
        exact hq_v
      have hq_row_j : (rowSig tbl (rowRep tbl P[q.val] ++ [a])).getD j false = true := by
        rw [← evalRows_getD tbl _ hj, hBasis.2.2 (rowRep tbl P[q.val]) hq_rep.1 a (halpha a)] at hq_v_val
        exact hq_v_val
      have hmon_true : (monomialP P j).eval (fun p =>
          if h : P.idxOf p < P.length then
            A.evalConfig (.var ⟨P.idxOf p, h⟩) w' else false) = true := by
        simp only [monomialP, PBool.eval_mkAnd, List.all_eq_true, List.mem_filter]
        intro p ⟨hpP, hpj⟩
        exact h_all_p p hpP hpj
      have h_bP_q : (bP tbl P (rowSig tbl (rowRep tbl P[q.val] ++ [a]))).eval (fun p =>
          if h : P.idxOf p < P.length then
            A.evalConfig (.var ⟨P.idxOf p, h⟩) w' else false) = true := by
        simp only [bP, PBool.eval_mkOr, List.any_eq_true, List.mem_filterMap, List.mem_range]
        exact ⟨monomialP P j, ⟨j, hj, by simp only [hq_row_j, ↓reduceIte]⟩, hmon_true⟩
      change (toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[q.val] ++ [a])))).eval
        (fun q' => A.evalConfig (.var q') w') = true
      rw [eval_toFinPBool hq_vars]
      exact h_bP_q

end PNP.BerndtLLR17ResidualAFACore
