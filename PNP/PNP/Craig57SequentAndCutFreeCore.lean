/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import PNP.Craig57PropSequentCore

/-!
# Craig (1957): First-Order Relational Sequent Calculus `LK⁻`, Cut-Free Completeness, & Propositional Interpolation

This module formalizes the syntactic, semantic, and proof-theoretic foundations for William Craig,
*"Linear reasoning. A new form of the Herbrand–Gentzen theorem"*, *Journal of Symbolic Logic*
**22**(3):250–268 (September 1957), `doi:10.2307/2963593`.

## Contents

1. **Locally Nameless First-Order Relational Language (`Term`, `FOLFormula`):**
   - Terms distinguish de Bruijn bound variables (`Term.bvar`) from named free parameters
     (`Term.fvar`), following Gentzen's original two-sorted variable discipline so opening
     (`openAt`), closing (`closeAt`), and parameter renaming (`renameFVar`) are capture-free.
   - Explicit relation-symbol vocabulary (`vocab`) and signed Lyndon polarity sets (`posVocab`,
     `negVocab`), plus local closedness (`LCAt`, `LC`) and sentencehood (`IsSentence`).
2. **Tarski Semantics (`FOLModel`, `eval`, `ValidSeq`, `SemEntails`):**
   - Non-empty relational structures with exact congruence lemmas on free variables and relation
     vocabulary, plus opening and parameter/predicate renaming transport lemmas.
3. **Cut-Free Gentzen Sequent Calculus `LK⁻` (`LKCutFree`) & `LKWithCut`:**
   - G3c-style cut-free sequent calculus with atomic axioms (`ax`), `botL`, propositional left/right
     rules, and quantifier rules (`allL`, `allR`, `exL`, `exR`).
   - Structurally recursive constructive parameter-renaming and weakening (`lk_rename_weak`),
     soundness (`lkCutFree_sound`), and cut-admitting calculus `LKWithCut`.
4. **Schütte–Tait Systematic Proof-Search Completeness (`fol_compactness_and_completeness`):**
   - Fair enumeration and systematic decomposition of unprovable sequents over even-shifted
     parameters yields a Hintikka pair and Herbrand term countermodel, proving:
     - Infinitary completeness and compactness (`fol_compactness_and_completeness`,
       `fol_compactness`),
     - Finite-sequent cut-free completeness (`lkCutFree_complete`),
     - Semantic Gentzen cut-elimination (`gentzen_cut_elimination`).
5. **Computable Propositional Sub-Calculus (`PropFormula`, `PropLKCutFree`, `propSearch`,
   `propMaeharaInterp`):**
   - Formula-consuming cut-free propositional sequent calculus with computable decision and proof
     search (`propSearch`, `propSearch_complete`), plus linear-size Maehara–Lyndon propositional
     interpolant extraction (`propMaeharaInterp`, `propMaeharaInterp_size_le`,
     `propMaeharaInterp_spec`).
-/

namespace PNP.Craig57SequentAndCutFreeCore

/-! ## Section 1: Locally Nameless First-Order Relational Syntax -/

/-- Terms in a pure relational first-order language: bound de Bruijn indices (`bvar`) and
named free parameters (`fvar`). -/
inductive Term : Type
  | bvar (idx : Nat)
  | fvar (name : Nat)
  deriving DecidableEq, Repr

/-- First-order relational formulas over predicate symbols indexed by `Nat`. -/
inductive FOLFormula : Type
  | atom (rel : Nat) (args : List Term)
  | bot
  | neg (φ : FOLFormula)
  | and (φ ψ : FOLFormula)
  | or (φ ψ : FOLFormula)
  | imp (φ ψ : FOLFormula)
  | all (φ : FOLFormula)
  | ex (φ : FOLFormula)
  deriving DecidableEq, Repr

/-- Derived truth constant `⊤ := ¬⊥`. -/
def FOLFormula.top : FOLFormula := .neg .bot

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def FOLFormula.iff (φ ψ : FOLFormula) : FOLFormula := .and (.imp φ ψ) (.imp ψ φ)

/-- Structural size of a first-order formula (invariant under opening and closing terms). -/
def FOLFormula.size : FOLFormula → Nat
  | .atom _ _ => 1
  | .bot => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .all φ => φ.size + 1
  | .ex φ => φ.size + 1

/-- Signed relation-symbol occurrences in a first-order formula (`true` = positive,
`false` = negative), used to define Lyndon polarity without mutual recursion. -/
def FOLFormula.signedVocab (pol : Bool) : FOLFormula → List Nat
  | .atom r _ => if pol then [r] else []
  | .bot => []
  | .neg φ => φ.signedVocab (!pol)
  | .and φ ψ => φ.signedVocab pol ++ ψ.signedVocab pol
  | .or φ ψ => φ.signedVocab pol ++ ψ.signedVocab pol
  | .imp φ ψ => φ.signedVocab (!pol) ++ ψ.signedVocab pol
  | .all φ => φ.signedVocab pol
  | .ex φ => φ.signedVocab pol

/-- Positive relation-symbol occurrences in a first-order formula (for Lyndon polarity). -/
def FOLFormula.posVocab (φ : FOLFormula) : List Nat := φ.signedVocab true

/-- Negative relation-symbol occurrences in a first-order formula (for Lyndon polarity). -/
def FOLFormula.negVocab (φ : FOLFormula) : List Nat := φ.signedVocab false

/-- All relation symbols occurring (positively or negatively) in a first-order formula. -/
def FOLFormula.vocab : FOLFormula → List Nat
  | .atom r _ => [r]
  | .bot => []
  | .neg φ => φ.vocab
  | .and φ ψ => φ.vocab ++ ψ.vocab
  | .or φ ψ => φ.vocab ++ ψ.vocab
  | .imp φ ψ => φ.vocab ++ ψ.vocab
  | .all φ => φ.vocab
  | .ex φ => φ.vocab

/-- Membership in `vocab` is equivalent to occurring either positively or negatively. -/
theorem FOLFormula.mem_vocab_iff (φ : FOLFormula) (r : Nat) :
    r ∈ φ.vocab ↔ r ∈ φ.posVocab ∨ r ∈ φ.negVocab := by
  induction φ with
  | atom r' ts => simp [vocab, posVocab, negVocab, signedVocab]
  | bot => simp [vocab, posVocab, negVocab, signedVocab]
  | neg φ ih => simp [vocab, posVocab, negVocab, signedVocab, ih, or_comm]
  | and φ ψ ih1 ih2 =>
      simp only [vocab, posVocab, negVocab, signedVocab, List.mem_append] at ih1 ih2 ⊢; tauto
  | or φ ψ ih1 ih2 =>
      simp only [vocab, posVocab, negVocab, signedVocab, List.mem_append] at ih1 ih2 ⊢; tauto
  | imp φ ψ ih1 ih2 =>
      simp only [vocab, posVocab, negVocab, signedVocab, Bool.not_true, Bool.not_false,
        List.mem_append] at ih1 ih2 ⊢; tauto
  | all φ ih => exact ih
  | ex φ ih => exact ih

/-- Free parameter names occurring in a single term. -/
def Term.fvars : Term → List Nat
  | .bvar _ => []
  | .fvar a => [a]

/-- Free parameter names occurring in a list of terms. -/
def termsFVars (ts : List Term) : List Nat :=
  ts.flatMap Term.fvars

/-- Free parameter names occurring in a first-order formula. -/
def FOLFormula.fvars : FOLFormula → List Nat
  | .atom _ ts => termsFVars ts
  | .bot => []
  | .neg φ => φ.fvars
  | .and φ ψ => φ.fvars ++ ψ.fvars
  | .or φ ψ => φ.fvars ++ ψ.fvars
  | .imp φ ψ => φ.fvars ++ ψ.fvars
  | .all φ => φ.fvars
  | .ex φ => φ.fvars

/-- Aggregate relation vocabulary of a list of formulas. -/
def listVocab (Γ : List FOLFormula) : List Nat :=
  Γ.flatMap FOLFormula.vocab

/-- Aggregate positive relation occurrences of a list of formulas. -/
def listPosVocab (Γ : List FOLFormula) : List Nat :=
  Γ.flatMap FOLFormula.posVocab

/-- Aggregate negative relation occurrences of a list of formulas. -/
def listNegVocab (Γ : List FOLFormula) : List Nat :=
  Γ.flatMap FOLFormula.negVocab

/-- Aggregate free parameter names of a list of formulas. -/
def listFVars (Γ : List FOLFormula) : List Nat :=
  Γ.flatMap FOLFormula.fvars

/-- Maximum element of a list of natural numbers (0 on the empty list). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Every member of a list of natural numbers is bounded by `listMaxNat`. -/
theorem le_listMaxNat {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ listMaxNat xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [listMaxNat]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Strictly fresh natural number exceeding all entries in two lists of formulas. -/
def freshParam (Γ Δ : List FOLFormula) : Nat :=
  max (listMaxNat (listFVars Γ)) (listMaxNat (listFVars Δ)) + 1

/-- `freshParam Γ Δ` does not appear free in `Γ`. -/
theorem freshParam_not_mem_left (Γ Δ : List FOLFormula) :
    freshParam Γ Δ ∉ listFVars Γ := by
  intro h
  have hle := le_listMaxNat h
  dsimp only [freshParam] at hle
  omega

/-- `freshParam Γ Δ` does not appear free in `Δ`. -/
theorem freshParam_not_mem_right (Γ Δ : List FOLFormula) :
    freshParam Γ Δ ∉ listFVars Δ := by
  intro h
  have hle := le_listMaxNat h
  dsimp only [freshParam] at hle
  omega

/-- Local closedness at binder depth `k` for a term: every bound variable index is `< k`. -/
def Term.LCAt (k : Nat) : Term → Prop
  | .bvar j => j < k
  | .fvar _ => True

/-- Local closedness at binder depth `k` for a first-order formula. -/
def FOLFormula.LCAt (k : Nat) : FOLFormula → Prop
  | .atom _ ts => ∀ t ∈ ts, t.LCAt k
  | .bot => True
  | .neg φ => φ.LCAt k
  | .and φ ψ => φ.LCAt k ∧ ψ.LCAt k
  | .or φ ψ => φ.LCAt k ∧ ψ.LCAt k
  | .imp φ ψ => φ.LCAt k ∧ ψ.LCAt k
  | .all φ => φ.LCAt (k + 1)
  | .ex φ => φ.LCAt (k + 1)

/-- A locally closed formula has no dangling bound variables (`LCAt 0`). -/
def FOLFormula.LC (φ : FOLFormula) : Prop := φ.LCAt 0

/-- A first-order sentence is a locally closed formula with no free parameters. -/
def FOLFormula.IsSentence (φ : FOLFormula) : Prop := φ.LC ∧ φ.fvars = []

/-- Opening a single term at binder depth `k` by substituting free parameter `a` for `bvar k`. -/
def openTerm (k a : Nat) : Term → Term
  | .bvar j => if j == k then .fvar a else .bvar j
  | .fvar b => .fvar b

/-- Opening a formula at binder depth `k` by substituting free parameter `a` for `bvar k`. -/
def openAt (k a : Nat) : FOLFormula → FOLFormula
  | .atom r ts => .atom r (ts.map (openTerm k a))
  | .bot => .bot
  | .neg φ => .neg (openAt k a φ)
  | .and φ ψ => .and (openAt k a φ) (openAt k a ψ)
  | .or φ ψ => .or (openAt k a φ) (openAt k a ψ)
  | .imp φ ψ => .imp (openAt k a φ) (openAt k a ψ)
  | .all φ => .all (openAt (k + 1) a φ)
  | .ex φ => .ex (openAt (k + 1) a φ)

/-- Closing a single term at binder depth `k` by replacing free parameter `a` with `bvar k`. -/
def closeTerm (k a : Nat) : Term → Term
  | .bvar j => .bvar j
  | .fvar b => if b == a then .bvar k else .fvar b

/-- Closing a formula at binder depth `k` by binding free parameter `a` as `bvar k`. -/
def closeAt (k a : Nat) : FOLFormula → FOLFormula
  | .atom r ts => .atom r (ts.map (closeTerm k a))
  | .bot => .bot
  | .neg φ => .neg (closeAt k a φ)
  | .and φ ψ => .and (closeAt k a φ) (closeAt k a ψ)
  | .or φ ψ => .or (closeAt k a φ) (closeAt k a ψ)
  | .imp φ ψ => .imp (closeAt k a φ) (closeAt k a ψ)
  | .all φ => .all (closeAt (k + 1) a φ)
  | .ex φ => .ex (closeAt (k + 1) a φ)

/-- Renaming free parameters in a term via `f : Nat → Nat`. -/
def renameTerm (f : Nat → Nat) : Term → Term
  | .bvar j => .bvar j
  | .fvar a => .fvar (f a)

/-- Renaming free parameters in a formula via `f : Nat → Nat`. -/
def renameFVar (f : Nat → Nat) : FOLFormula → FOLFormula
  | .atom r ts => .atom r (ts.map (renameTerm f))
  | .bot => .bot
  | .neg φ => .neg (renameFVar f φ)
  | .and φ ψ => .and (renameFVar f φ) (renameFVar f ψ)
  | .or φ ψ => .or (renameFVar f φ) (renameFVar f ψ)
  | .imp φ ψ => .imp (renameFVar f φ) (renameFVar f ψ)
  | .all φ => .all (renameFVar f φ)
  | .ex φ => .ex (renameFVar f φ)

/-- Renaming relation symbols in a formula via `f : Nat → Nat`. -/
def renamePred (f : Nat → Nat) : FOLFormula → FOLFormula
  | .atom r ts => .atom (f r) ts
  | .bot => .bot
  | .neg φ => .neg (renamePred f φ)
  | .and φ ψ => .and (renamePred f φ) (renamePred f ψ)
  | .or φ ψ => .or (renamePred f φ) (renamePred f ψ)
  | .imp φ ψ => .imp (renamePred f φ) (renamePred f ψ)
  | .all φ => .all (renamePred f φ)
  | .ex φ => .ex (renamePred f φ)

/-- Shift all free parameters to even indices (`a ↦ 2 * a`). -/
def shiftEven (φ : FOLFormula) : FOLFormula := renameFVar (fun a => 2 * a) φ

/-- Opening preserves formula size. -/
@[simp] theorem size_openAt (k a : Nat) (φ : FOLFormula) : (openAt k a φ).size = φ.size := by
  induction φ generalizing k with
  | atom _ _ | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => simp [openAt, FOLFormula.size, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [openAt, FOLFormula.size, ih1, ih2]

/-- Opening preserves signed relation vocabulary. -/
@[simp] theorem signedVocab_openAt (pol : Bool) (k a : Nat) (φ : FOLFormula) :
    (openAt k a φ).signedVocab pol = φ.signedVocab pol := by
  induction φ generalizing pol k with
  | atom _ _ | bot => rfl
  | neg _ ih => exact ih (!pol) k
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [openAt, FOLFormula.signedVocab, ih1, ih2]
  | imp _ _ ih1 ih2 =>
      simp [openAt, FOLFormula.signedVocab, ih1 (!pol) k, ih2 pol k]
  | all _ ih | ex _ ih => exact ih pol (k + 1)

/-- Opening preserves positive relation vocabulary. -/
@[simp] theorem posVocab_openAt (k a : Nat) (φ : FOLFormula) :
    (openAt k a φ).posVocab = φ.posVocab :=
  signedVocab_openAt true k a φ

/-- Opening preserves negative relation vocabulary. -/
@[simp] theorem negVocab_openAt (k a : Nat) (φ : FOLFormula) :
    (openAt k a φ).negVocab = φ.negVocab :=
  signedVocab_openAt false k a φ

/-- Opening preserves relation vocabulary. -/
@[simp] theorem vocab_openAt (k a : Nat) (φ : FOLFormula) :
    (openAt k a φ).vocab = φ.vocab := by
  induction φ generalizing k with
  | atom _ _ | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => exact ih _
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [openAt, FOLFormula.vocab, ih1, ih2]

/-- Closing preserves signed relation vocabulary. -/
@[simp] theorem signedVocab_closeAt (pol : Bool) (k a : Nat) (φ : FOLFormula) :
    (closeAt k a φ).signedVocab pol = φ.signedVocab pol := by
  induction φ generalizing pol k with
  | atom _ _ | bot => rfl
  | neg _ ih => exact ih (!pol) k
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [closeAt, FOLFormula.signedVocab, ih1, ih2]
  | imp _ _ ih1 ih2 =>
      simp [closeAt, FOLFormula.signedVocab, ih1 (!pol) k, ih2 pol k]
  | all _ ih | ex _ ih => exact ih pol (k + 1)

/-- Closing preserves positive relation vocabulary. -/
@[simp] theorem posVocab_closeAt (k a : Nat) (φ : FOLFormula) :
    (closeAt k a φ).posVocab = φ.posVocab :=
  signedVocab_closeAt true k a φ

/-- Closing preserves negative relation vocabulary. -/
@[simp] theorem negVocab_closeAt (k a : Nat) (φ : FOLFormula) :
    (closeAt k a φ).negVocab = φ.negVocab :=
  signedVocab_closeAt false k a φ

/-- Closing preserves relation vocabulary. -/
@[simp] theorem vocab_closeAt (k a : Nat) (φ : FOLFormula) :
    (closeAt k a φ).vocab = φ.vocab := by
  induction φ generalizing k with
  | atom _ _ | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => exact ih _
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [closeAt, FOLFormula.vocab, ih1, ih2]

/-- Opening at depth `k` lowers local-closedness depth from `k + 1` to `k`. -/
theorem lcAt_openAt {k a : Nat} {φ : FOLFormula} (h : φ.LCAt (k + 1)) :
    (openAt k a φ).LCAt k := by
  induction φ generalizing k with
  | atom r ts =>
      intro t ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hlu := h u hu
      cases u with
      | fvar b => trivial
      | bvar j =>
          dsimp only [openTerm]
          by_cases hjk : j = k
          · simp [hjk, Term.LCAt]
          · have hbeq : (j == k) = false := beq_false_of_ne hjk
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Term.LCAt]
            dsimp only [Term.LCAt] at hlu
            omega
  | bot => trivial
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ ih | ex _ ih => exact ih h

/-- Closing at depth `k` raises local-closedness depth from `k` to `k + 1`. -/
theorem lcAt_closeAt {k a : Nat} {φ : FOLFormula} (h : φ.LCAt k) :
    (closeAt k a φ).LCAt (k + 1) := by
  induction φ generalizing k with
  | atom r ts =>
      intro t ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hlu := h u hu
      cases u with
      | bvar j =>
          dsimp only [closeTerm, Term.LCAt] at hlu ⊢
          omega
      | fvar b =>
          dsimp only [closeTerm]
          by_cases hba : b = a
          · simp [hba, Term.LCAt]
          · have hbeq : (b == a) = false := beq_false_of_ne hba
            simp [hbeq, Term.LCAt]
  | bot => trivial
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ ih | ex _ ih => exact ih h

/-- Opening a closed formula at the same depth and parameter is an exact inverse to `closeAt`
for locally closed formulas. -/
theorem openAt_closeAt {k a : Nat} {φ : FOLFormula} (h : φ.LCAt k) :
    openAt k a (closeAt k a φ) = φ := by
  induction φ generalizing k with
  | atom r ts =>
      simp only [closeAt, openAt, List.map_map]
      congr 1
      have hcongr : ts.map (openTerm k a ∘ closeTerm k a) = ts.map id := by
        apply List.map_congr_left
        intro t ht
        have hlt := h t ht
        cases t with
        | bvar j =>
            dsimp only [Term.LCAt] at hlt
            have hne : (j == k) = false := beq_false_of_ne (by omega)
            simp [Function.comp, closeTerm, openTerm, hne]
        | fvar b =>
            dsimp only [Function.comp, closeTerm]
            by_cases hba : b = a
            · subst hba; simp [openTerm]
            · have hne : (b == a) = false := beq_false_of_ne hba
              simp [hne, openTerm]
      simpa using hcongr
  | bot => rfl
  | neg _ ih => simp [closeAt, openAt, ih h]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [closeAt, openAt, ih1 h.1, ih2 h.2]
  | all _ ih | ex _ ih => simp [closeAt, openAt, ih h]

/-- Free variables of `openAt k a φ` are contained in `{a} ∪ fvars φ`. -/
theorem mem_fvars_openAt {k a b : Nat} {φ : FOLFormula} (hb : b ∈ (openAt k a φ).fvars) :
    b = a ∨ b ∈ φ.fvars := by
  induction φ generalizing k with
  | atom r ts =>
      simp only [openAt, FOLFormula.fvars, termsFVars, List.mem_flatMap, List.mem_map] at hb ⊢
      rcases hb with ⟨_, ⟨t, ht, rfl⟩, hbt⟩
      cases t with
      | fvar c =>
          simp only [openTerm, Term.fvars, List.mem_singleton] at hbt
          exact Or.inr ⟨.fvar c, ht, by simp [Term.fvars, hbt]⟩
      | bvar j =>
          dsimp only [openTerm] at hbt
          by_cases hjk : j = k
          · simp only [hjk, beq_self_eq_true, ↓reduceIte, Term.fvars, List.mem_singleton] at hbt
            exact Or.inl hbt
          · have hne : (j == k) = false := beq_false_of_ne hjk
            simp [hne, Term.fvars] at hbt
  | bot => cases hb
  | neg _ ih => exact ih hb
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [openAt, FOLFormula.fvars, List.mem_append] at hb ⊢
      rcases hb with h1 | h2
      · rcases ih1 h1 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h)
      · rcases ih2 h2 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)
  | all _ ih | ex _ ih => exact ih hb

/-- Free variables of `closeAt k a φ` are precisely `fvars φ \ {a}`. -/
theorem mem_fvars_closeAt {k a b : Nat} {φ : FOLFormula} :
    b ∈ (closeAt k a φ).fvars ↔ b ∈ φ.fvars ∧ b ≠ a := by
  induction φ generalizing k with
  | atom r ts =>
      simp only [closeAt, FOLFormula.fvars, termsFVars, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hbt⟩
        cases t with
        | bvar j => simp [closeTerm, Term.fvars] at hbt
        | fvar c =>
            dsimp only [closeTerm] at hbt
            by_cases hca : c = a
            · simp [hca, Term.fvars] at hbt
            · have hne : (c == a) = false := beq_false_of_ne hca
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Term.fvars, List.mem_singleton] at hbt
              rcases hbt with rfl
              exact ⟨⟨.fvar b, ht, by simp [Term.fvars]⟩, hca⟩
      · rintro ⟨⟨t, ht, hbt⟩, hba⟩
        cases t with
        | bvar j => simp [Term.fvars] at hbt
        | fvar c =>
            simp only [Term.fvars, List.mem_singleton] at hbt
            rcases hbt with rfl
            have hne : (b == a) = false := beq_false_of_ne hba
            exact ⟨.fvar b, ⟨.fvar b, ht, by simp [closeTerm, hne]⟩, by simp [Term.fvars]⟩
  | bot => simp [closeAt, FOLFormula.fvars]
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [closeAt, FOLFormula.fvars, List.mem_append, ih1, ih2]; tauto
  | all _ ih | ex _ ih => exact ih

/-- Identity renaming fixes every formula. -/
@[simp] theorem renameFVar_id (φ : FOLFormula) : renameFVar id φ = φ := by
  induction φ with
  | atom r ts =>
      simp only [renameFVar]
      congr 1
      have hcongr : ts.map (renameTerm id) = ts.map id := by
        apply List.map_congr_left
        intro t _; cases t <;> rfl
      simpa using hcongr
  | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => simp [renameFVar, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [renameFVar, ih1, ih2]

/-- Composition of parameter renamings. -/
theorem renameFVar_comp (g f : Nat → Nat) (φ : FOLFormula) :
    renameFVar g (renameFVar f φ) = renameFVar (g ∘ f) φ := by
  induction φ with
  | atom r ts =>
      simp only [renameFVar, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _; cases t <;> rfl
  | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => simp [renameFVar, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [renameFVar, ih1, ih2]

/-- Congruence of parameter renaming on the free variables of `φ`. -/
theorem renameFVar_congr {f g : Nat → Nat} {φ : FOLFormula}
    (h : ∀ a ∈ φ.fvars, f a = g a) : renameFVar f φ = renameFVar g φ := by
  induction φ with
  | atom r ts =>
      simp only [renameFVar]
      congr 1
      apply List.map_congr_left
      intro t ht
      cases t with
      | bvar _ => rfl
      | fvar a =>
          simp only [renameTerm]
          congr 1
          exact h a (by
            simp only [FOLFormula.fvars, termsFVars, List.mem_flatMap]
            exact ⟨.fvar a, ht, by simp [Term.fvars]⟩)
  | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => simp [renameFVar, ih h]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [renameFVar]
      congr 1
      · exact ih1 (fun a ha => h a (List.mem_append_left _ ha))
      · exact ih2 (fun a ha => h a (List.mem_append_right _ ha))

/-- Parameter renaming commutes with opening at depth `k`. -/
theorem renameFVar_openAt (f : Nat → Nat) (k a : Nat) (φ : FOLFormula) :
    renameFVar f (openAt k a φ) = openAt k (f a) (renameFVar f φ) := by
  induction φ generalizing k with
  | atom r ts =>
      simp only [openAt, renameFVar, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      cases t with
      | fvar c => rfl
      | bvar j =>
          dsimp only [Function.comp, openTerm, renameTerm]
          by_cases hjk : j = k
          · simp [hjk]
          · have hne : (j == k) = false := beq_false_of_ne hjk
            simp [hne]
  | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => simp [openAt, renameFVar, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [openAt, renameFVar, ih1, ih2]

/-- Parameter renaming preserves local closedness. -/
theorem lcAt_renameFVar {f : Nat → Nat} {k : Nat} {φ : FOLFormula} (h : φ.LCAt k) :
    (renameFVar f φ).LCAt k := by
  induction φ generalizing k with
  | atom r ts =>
      intro t ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hlu := h u hu
      cases u with
      | bvar _ => exact hlu
      | fvar _ => trivial
  | bot => trivial
  | neg _ ih | all _ ih | ex _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

/-- Free variables of `renameFVar f φ` are the image of `fvars φ` under `f`. -/
theorem mem_fvars_renameFVar {f : Nat → Nat} {b : Nat} {φ : FOLFormula} :
    b ∈ (renameFVar f φ).fvars ↔ ∃ a ∈ φ.fvars, f a = b := by
  induction φ with
  | atom r ts =>
      simp only [renameFVar, FOLFormula.fvars, termsFVars, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hbt⟩
        cases t with
        | bvar _ => simp [renameTerm, Term.fvars] at hbt
        | fvar a =>
            simp only [renameTerm, Term.fvars, List.mem_singleton] at hbt
            exact ⟨a, ⟨.fvar a, ht, by simp [Term.fvars]⟩, hbt.symm⟩
      · rintro ⟨a, ⟨t, ht, hat⟩, rfl⟩
        cases t with
        | bvar _ => simp [Term.fvars] at hat
        | fvar c =>
            simp only [Term.fvars, List.mem_singleton] at hat
            rcases hat with rfl
            exact ⟨.fvar (f a), ⟨.fvar a, ht, rfl⟩, by simp [Term.fvars]⟩
  | bot => simp [renameFVar, FOLFormula.fvars]
  | neg _ ih | all _ ih | ex _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [renameFVar, FOLFormula.fvars, List.mem_append, ih1, ih2]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, ha | ha, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩

/-- Halving recovers any formula shifted by `shiftEven`. -/
theorem renameFVar_half_shiftEven (φ : FOLFormula) :
    renameFVar (fun a => a / 2) (shiftEven φ) = φ := by
  dsimp only [shiftEven]
  rw [renameFVar_comp]
  have hid : ((fun a => a / 2) ∘ fun a => 2 * a) = id := by
    funext a; simp [Function.comp]
  rw [hid, renameFVar_id]

/-- Relation vocabulary of `renamePred f φ` is the image of `vocab φ` under `f`. -/
theorem mem_vocab_renamePred {f : Nat → Nat} {r : Nat} {φ : FOLFormula} :
    r ∈ (renamePred f φ).vocab ↔ ∃ r' ∈ φ.vocab, f r' = r := by
  induction φ with
  | atom r0 ts =>
      simp only [renamePred, FOLFormula.vocab, List.mem_singleton]
      exact ⟨fun h => ⟨r0, rfl, h.symm⟩, fun ⟨r', h1, h2⟩ => (h1 ▸ h2).symm⟩
  | bot => simp [renamePred, FOLFormula.vocab]
  | neg _ ih | all _ ih | ex _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [renamePred, FOLFormula.vocab, List.mem_append, ih1, ih2]
      constructor
      · rintro (⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩)
        · exact ⟨r', Or.inl hr, rfl⟩
        · exact ⟨r', Or.inr hr, rfl⟩
      · rintro ⟨r', hr | hr, rfl⟩
        · exact Or.inl ⟨r', hr, rfl⟩
        · exact Or.inr ⟨r', hr, rfl⟩

/-- Predicate renaming preserves local closedness. -/
theorem lcAt_renamePred {f : Nat → Nat} {k : Nat} {φ : FOLFormula} (h : φ.LCAt k) :
    (renamePred f φ).LCAt k := by
  induction φ generalizing k with
  | atom _ _ | bot => exact h
  | neg _ ih | all _ ih | ex _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

/-- Predicate renaming preserves free parameter lists identically. -/
@[simp] theorem fvars_renamePred (f : Nat → Nat) (φ : FOLFormula) :
    (renamePred f φ).fvars = φ.fvars := by
  induction φ with
  | atom _ _ | bot => rfl
  | neg _ ih | all _ ih | ex _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [renamePred, FOLFormula.fvars, ih1, ih2]

/-! ## Section 2: Tarski Semantics for First-Order Relational Logic -/

/-- A first-order relational structure with a non-empty domain and predicate interpretations. -/
structure FOLModel : Type 1 where
  -- Underlying non-empty domain of discourse.
  Domain : Type
  -- Witness that the domain is non-empty.
  nonempty : Nonempty Domain
  -- Interpretation of predicate symbol `r` on argument tuples `List Domain`.
  interp : Nat → List Domain → Prop

/-- Evaluate a term under free-variable assignment `env` and bound-variable stack `benv`. -/
noncomputable def evalTerm (M : FOLModel) (env : Nat → M.Domain)
    (benv : List M.Domain) : Term → M.Domain
  | .fvar a => env a
  | .bvar j => benv.getD j (Classical.choice M.nonempty)

/-- Tarski satisfaction of a first-order formula in `M` under `(env, benv)`. -/
noncomputable def eval (M : FOLModel) (env : Nat → M.Domain)
    (benv : List M.Domain) : FOLFormula → Prop
  | .atom r ts => M.interp r (ts.map (evalTerm M env benv))
  | .bot => False
  | .neg φ => ¬ eval M env benv φ
  | .and φ ψ => eval M env benv φ ∧ eval M env benv ψ
  | .or φ ψ => eval M env benv φ ∨ eval M env benv ψ
  | .imp φ ψ => eval M env benv φ → eval M env benv ψ
  | .all φ => ∀ d : M.Domain, eval M env (d :: benv) φ
  | .ex φ => ∃ d : M.Domain, eval M env (d :: benv) φ

/-- Semantic validity of a finite sequent `Γ ⊢ Δ`: every `(M, env)` satisfying all `Γ` satisfies
some formula in `Δ`. -/
def ValidSeq (Γ Δ : List FOLFormula) : Prop :=
  ∀ (M : FOLModel) (env : Nat → M.Domain),
    (∀ φ ∈ Γ, eval M env [] φ) → ∃ ψ ∈ Δ, eval M env [] ψ

/-- Semantic entailment between arbitrary sets of formulas `T ⊨ U`. -/
def SemEntails (T U : Set FOLFormula) : Prop :=
  ∀ (M : FOLModel) (env : Nat → M.Domain),
    (∀ φ ∈ T, eval M env [] φ) → ∃ ψ ∈ U, eval M env [] ψ

/-- Evaluation depends only on the values of `env` at free parameters occurring in `φ`. -/
theorem eval_congr_fvar {M : FOLModel} {env₁ env₂ : Nat → M.Domain}
    {benv : List M.Domain} {φ : FOLFormula}
    (h : ∀ a ∈ φ.fvars, env₁ a = env₂ a) :
    eval M env₁ benv φ ↔ eval M env₂ benv φ := by
  induction φ generalizing benv with
  | atom r ts =>
      suffices hmap : ts.map (evalTerm M env₁ benv) = ts.map (evalTerm M env₂ benv) by
        simp [eval, hmap]
      apply List.map_congr_left
      intro t ht
      cases t with
      | bvar _ => rfl
      | fvar a =>
          exact h a (by
            simp only [FOLFormula.fvars, termsFVars, List.mem_flatMap]
            exact ⟨.fvar a, ht, by simp [Term.fvars]⟩)
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih h)
  | and _ _ ih1 ih2 =>
      exact and_congr (ih1 fun a ha => h a (List.mem_append_left _ ha))
        (ih2 fun a ha => h a (List.mem_append_right _ ha))
  | or _ _ ih1 ih2 =>
      exact or_congr (ih1 fun a ha => h a (List.mem_append_left _ ha))
        (ih2 fun a ha => h a (List.mem_append_right _ ha))
  | imp _ _ ih1 ih2 =>
      exact imp_congr (ih1 fun a ha => h a (List.mem_append_left _ ha))
        (ih2 fun a ha => h a (List.mem_append_right _ ha))
  | all _ ih => exact forall_congr' fun d => ih h
  | ex _ ih => exact exists_congr fun d => ih h

/-- Evaluation depends only on the model's interpretation of predicates in `vocab φ`. -/
theorem eval_congr_vocab {M₁ M₂ : FOLModel} (hD : M₁.Domain = M₂.Domain)
    {env : Nat → M₁.Domain} {benv : List M₁.Domain} {φ : FOLFormula}
    (hI : ∀ r ∈ φ.vocab, M₁.interp r = (hD ▸ M₂.interp r)) :
    eval M₁ env benv φ ↔
      eval M₂ (fun a => hD ▸ env a) (benv.map (fun d => hD ▸ d)) φ := by
  cases M₁ with
  | mk D₁ ne₁ I₁ =>
      cases M₂ with
      | mk D₂ ne₂ I₂ =>
          dsimp only at hD
          subst hD
          have hne : ne₁ = ne₂ := Subsingleton.elim _ _
          subst hne
          dsimp only
          change eval ⟨D₁, ne₁, I₁⟩ env benv φ ↔ eval ⟨D₁, ne₁, I₂⟩ env (benv.map id) φ
          rw [List.map_id]
          induction φ generalizing benv with
          | atom r ts =>
              have hr : I₁ r = I₂ r := hI r (by simp [FOLFormula.vocab])
              have hterm : ∀ t ∈ ts, evalTerm ⟨D₁, ne₁, I₁⟩ env benv t =
                  evalTerm ⟨D₁, ne₁, I₂⟩ env benv t := by
                intro t _; cases t <;> rfl
              simp only [eval, hr, List.map_congr_left hterm]
          | bot => exact Iff.rfl
          | neg _ ih => exact not_congr (ih hI)
          | and _ _ ih1 ih2 =>
              exact and_congr (ih1 fun r hr => hI r (List.mem_append_left _ hr))
                (ih2 fun r hr => hI r (List.mem_append_right _ hr))
          | or _ _ ih1 ih2 =>
              exact or_congr (ih1 fun r hr => hI r (List.mem_append_left _ hr))
                (ih2 fun r hr => hI r (List.mem_append_right _ hr))
          | imp _ _ ih1 ih2 =>
              exact imp_congr (ih1 fun r hr => hI r (List.mem_append_left _ hr))
                (ih2 fun r hr => hI r (List.mem_append_right _ hr))
          | all _ ih => exact forall_congr' fun d => ih hI
          | ex _ ih => exact exists_congr fun d => ih hI

/-- Opening at depth `pre.length` with parameter `a` (where `env a = d`) agrees with appending
`d` at the end of `pre` for locally closed formulas of depth `pre.length + 1`. -/
theorem eval_openAt {M : FOLModel} {env : Nat → M.Domain} {a : Nat} {d : M.Domain}
    (ha : env a = d) {pre : List M.Domain} {φ : FOLFormula}
    (hlc : φ.LCAt (pre.length + 1)) :
    eval M env (pre ++ [d]) φ ↔ eval M env pre (openAt pre.length a φ) := by
  induction φ generalizing pre with
  | atom r ts =>
      simp only [eval, openAt, List.map_map]
      suffices hmap : ts.map (evalTerm M env (pre ++ [d])) =
          ts.map (evalTerm M env pre ∘ openTerm pre.length a) by
        rw [hmap]
      apply List.map_congr_left
      intro t ht
      have hlt := hlc t ht
      cases t with
      | fvar b => rfl
      | bvar j =>
          dsimp only [Term.LCAt] at hlt
          dsimp only [Function.comp, openTerm, evalTerm]
          by_cases hjeq : j = pre.length
          · subst hjeq
            simp only [beq_self_eq_true, ↓reduceIte, ha]
            simp [List.getD_eq_getElem?_getD]
          · have hlt' : j < pre.length := by omega
            have hne : (j == pre.length) = false := beq_false_of_ne hjeq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih hlc)
  | and _ _ ih1 ih2 => exact and_congr (ih1 hlc.1) (ih2 hlc.2)
  | or _ _ ih1 ih2 => exact or_congr (ih1 hlc.1) (ih2 hlc.2)
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 hlc.1) (ih2 hlc.2)
  | all _ ih =>
      exact forall_congr' fun x => by
        dsimp only [FOLFormula.LCAt] at hlc
        have h := ih (pre := x :: pre) (by simpa [List.length_cons] using hlc)
        simpa [List.length_cons, List.cons_append, openAt] using h
  | ex _ ih =>
      exact exists_congr fun x => by
        dsimp only [FOLFormula.LCAt] at hlc
        have h := ih (pre := x :: pre) (by simpa [List.length_cons] using hlc)
        simpa [List.length_cons, List.cons_append, openAt] using h

/-- Top-level specialization of `eval_openAt` for quantifier rules. -/
theorem eval_openAt_zero {M : FOLModel} {env : Nat → M.Domain} {a : Nat} {φ : FOLFormula}
    (hlc : φ.LCAt 1) :
    eval M env [env a] φ ↔ eval M env [] (openAt 0 a φ) :=
  eval_openAt (pre := []) rfl hlc

/-- Evaluation of a parameter-renamed formula equals evaluation under the composed environment. -/
theorem eval_renameFVar (M : FOLModel) (env : Nat → M.Domain) (benv : List M.Domain)
    (f : Nat → Nat) (φ : FOLFormula) :
    eval M env benv (renameFVar f φ) ↔ eval M (env ∘ f) benv φ := by
  induction φ generalizing benv with
  | atom r ts =>
      simp only [renameFVar, eval, List.map_map]
      suffices h : ts.map (evalTerm M env benv ∘ renameTerm f) =
          ts.map (evalTerm M (env ∘ f) benv) by rw [h]
      apply List.map_congr_left
      intro t _; cases t <;> rfl
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih benv)
  | and _ _ ih1 ih2 => exact and_congr (ih1 benv) (ih2 benv)
  | or _ _ ih1 ih2 => exact or_congr (ih1 benv) (ih2 benv)
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 benv) (ih2 benv)
  | all _ ih => exact forall_congr' fun d => ih (d :: benv)
  | ex _ ih => exact exists_congr fun d => ih (d :: benv)

/-- Evaluation of a predicate-renamed formula equals evaluation in the pulled-back model. -/
theorem eval_renamePred (M : FOLModel) (env : Nat → M.Domain) (benv : List M.Domain)
    (f : Nat → Nat) (φ : FOLFormula) :
    eval M env benv (renamePred f φ) ↔
      eval ⟨M.Domain, M.nonempty, fun r => M.interp (f r)⟩ env benv φ := by
  induction φ generalizing benv with
  | atom r ts =>
      simp only [renamePred, eval]
      have hmap : ts.map (evalTerm M env benv) =
          ts.map (evalTerm ⟨M.Domain, M.nonempty, fun r => M.interp (f r)⟩ env benv) := by
        apply List.map_congr_left
        intro t _; cases t <;> rfl
      rw [hmap]
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih benv)
  | and _ _ ih1 ih2 => exact and_congr (ih1 benv) (ih2 benv)
  | or _ _ ih1 ih2 => exact or_congr (ih1 benv) (ih2 benv)
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 benv) (ih2 benv)
  | all _ ih => exact forall_congr' fun d => ih (d :: benv)
  | ex _ ih => exact exists_congr fun d => ih (d :: benv)

/-! ## Section 3: Cut-Free Gentzen Sequent Calculus `LK⁻` and `LKWithCut` -/

/-- Cut-free first-order Gentzen sequent calculus `LK⁻` (G3c presentation with atomic axioms and
explicit eigenvariable freshness on `allR` and `exL`). Lives in `Type` to support constructive
recursive interpolant extraction. -/
inductive LKCutFree : List FOLFormula → List FOLFormula → Type
  | ax {Γ Δ : List FOLFormula} (r : Nat) (ts : List Term)
      (hL : FOLFormula.atom r ts ∈ Γ) (hR : FOLFormula.atom r ts ∈ Δ) :
      LKCutFree Γ Δ
  | botL {Γ Δ : List FOLFormula} (hL : FOLFormula.bot ∈ Γ) :
      LKCutFree Γ Δ
  | negL {Γ Δ : List FOLFormula} {φ : FOLFormula}
      (hL : FOLFormula.neg φ ∈ Γ) (π : LKCutFree Γ (φ :: Δ)) :
      LKCutFree Γ Δ
  | negR {Γ Δ : List FOLFormula} {φ : FOLFormula}
      (hR : FOLFormula.neg φ ∈ Δ) (π : LKCutFree (φ :: Γ) Δ) :
      LKCutFree Γ Δ
  | andL {Γ Δ : List FOLFormula} {φ ψ : FOLFormula}
      (hL : FOLFormula.and φ ψ ∈ Γ) (π : LKCutFree (φ :: ψ :: Γ) Δ) :
      LKCutFree Γ Δ
  | andR {Γ Δ : List FOLFormula} {φ ψ : FOLFormula}
      (hR : FOLFormula.and φ ψ ∈ Δ)
      (π₁ : LKCutFree Γ (φ :: Δ)) (π₂ : LKCutFree Γ (ψ :: Δ)) :
      LKCutFree Γ Δ
  | orL {Γ Δ : List FOLFormula} {φ ψ : FOLFormula}
      (hL : FOLFormula.or φ ψ ∈ Γ)
      (π₁ : LKCutFree (φ :: Γ) Δ) (π₂ : LKCutFree (ψ :: Γ) Δ) :
      LKCutFree Γ Δ
  | orR {Γ Δ : List FOLFormula} {φ ψ : FOLFormula}
      (hR : FOLFormula.or φ ψ ∈ Δ) (π : LKCutFree Γ (φ :: ψ :: Δ)) :
      LKCutFree Γ Δ
  | impL {Γ Δ : List FOLFormula} {φ ψ : FOLFormula}
      (hL : FOLFormula.imp φ ψ ∈ Γ)
      (π₁ : LKCutFree Γ (φ :: Δ)) (π₂ : LKCutFree (ψ :: Γ) Δ) :
      LKCutFree Γ Δ
  | impR {Γ Δ : List FOLFormula} {φ ψ : FOLFormula}
      (hR : FOLFormula.imp φ ψ ∈ Δ) (π : LKCutFree (φ :: Γ) (ψ :: Δ)) :
      LKCutFree Γ Δ
  | allL {Γ Δ : List FOLFormula} {φ : FOLFormula} (a : Nat)
      (hL : FOLFormula.all φ ∈ Γ) (π : LKCutFree (openAt 0 a φ :: Γ) Δ) :
      LKCutFree Γ Δ
  | allR {Γ Δ : List FOLFormula} {φ : FOLFormula} (a : Nat)
      (hR : FOLFormula.all φ ∈ Δ)
      (hfreshL : a ∉ listFVars Γ) (hfreshR : a ∉ listFVars Δ)
      (π : LKCutFree Γ (openAt 0 a φ :: Δ)) :
      LKCutFree Γ Δ
  | exL {Γ Δ : List FOLFormula} {φ : FOLFormula} (a : Nat)
      (hL : FOLFormula.ex φ ∈ Γ)
      (hfreshL : a ∉ listFVars Γ) (hfreshR : a ∉ listFVars Δ)
      (π : LKCutFree (openAt 0 a φ :: Γ) Δ) :
      LKCutFree Γ Δ
  | exR {Γ Δ : List FOLFormula} {φ : FOLFormula} (a : Nat)
      (hR : FOLFormula.ex φ ∈ Δ) (π : LKCutFree Γ (openAt 0 a φ :: Δ)) :
      LKCutFree Γ Δ

/-- First-order Gentzen sequent calculus `LK` extending `LK⁻` with the cut rule. -/
inductive LKWithCut : List FOLFormula → List FOLFormula → Type
  | ofCutFree {Γ Δ : List FOLFormula} (π : LKCutFree Γ Δ) : LKWithCut Γ Δ
  | cut {Γ Δ : List FOLFormula} (φ : FOLFormula) (hlc : φ.LC)
      (π₁ : LKWithCut Γ (φ :: Δ)) (π₂ : LKWithCut (φ :: Γ) Δ) :
      LKWithCut Γ Δ

/-- Simultaneous constructive parameter renaming and admissible weakening/contraction/exchange
for `LKCutFree`, defined by direct structural recursion on the proof tree. -/
def lk_rename_weak {Γ Δ Γ' Δ' : List FOLFormula} (f : Nat → Nat)
    (hΓ : ∀ φ ∈ Γ, renameFVar f φ ∈ Γ') (hΔ : ∀ ψ ∈ Δ, renameFVar f ψ ∈ Δ') :
    LKCutFree Γ Δ → LKCutFree Γ' Δ'
  | .ax r ts hL hR =>
      .ax r (ts.map (renameTerm f)) (hΓ _ hL) (hΔ _ hR)
  | .botL hL =>
      .botL (hΓ _ hL)
  | .negL hL π =>
      .negL (hΓ _ hL) (lk_rename_weak f hΓ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π)
  | .negR hR π =>
      .negR (hΔ _ hR) (lk_rename_weak f (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΓ φ hmem)) hΔ π)
  | .andL hL π =>
      .andL (hΓ _ hL) (lk_rename_weak f (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hmem
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hmem with rfl | hmem2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ φ hmem2))) hΔ π)
  | .andR hR π₁ π₂ =>
      .andR (hΔ _ hR)
        (lk_rename_weak f hΓ (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π₁)
        (lk_rename_weak f hΓ (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π₂)
  | .orL hL π₁ π₂ =>
      .orL (hΓ _ hL)
        (lk_rename_weak f (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΓ φ hmem)) hΔ π₁)
        (lk_rename_weak f (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΓ φ hmem)) hΔ π₂)
  | .orR hR π =>
      .orR (hΔ _ hR) (lk_rename_weak f hΓ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hmem with rfl | hmem2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ ψ hmem2))) π)
  | .impL hL π₁ π₂ =>
      .impL (hΓ _ hL)
        (lk_rename_weak f hΓ (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π₁)
        (lk_rename_weak f (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΓ φ hmem)) hΔ π₂)
  | .impR hR π =>
      .impR (hΔ _ hR) (lk_rename_weak f
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΓ φ hmem))
        (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π)
  | .allL a hL π =>
      .allL (f a) (hΓ _ hL) (lk_rename_weak f (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hmem
        · rw [renameFVar_openAt]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΓ φ hmem)) hΔ π)
  | .allR (φ := φ) a hR hfreshL hfreshR π =>
      let b := freshParam Γ' Δ'
      let g := Function.update f a b
      .allR b (hΔ _ hR) (freshParam_not_mem_left Γ' Δ') (freshParam_not_mem_right Γ' Δ')
        (lk_rename_weak g
          (fun χ hχ => by
            have hna : a ∉ χ.fvars := fun ha =>
              hfreshL (List.mem_flatMap.mpr ⟨χ, hχ, ha⟩)
            have hcg : renameFVar g χ = renameFVar f χ :=
              renameFVar_congr (fun c hc =>
                Function.update_of_ne (fun heq => hna (by simpa [heq] using hc)) b f)
            rw [hcg]; exact hΓ χ hχ)
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hmem
            · rw [renameFVar_openAt]
              have hgb : g a = b := Function.update_self a b f
              have hna : a ∉ φ.fvars := fun ha =>
                hfreshR (List.mem_flatMap.mpr ⟨.all φ, hR, ha⟩)
              have hcg : renameFVar g φ = renameFVar f φ :=
                renameFVar_congr (fun c hc =>
                  Function.update_of_ne (fun heq => hna (by simpa [heq] using hc)) b f)
              rw [hgb, hcg]; exact List.mem_cons_self
            · have hna : a ∉ ψ.fvars := fun ha =>
                hfreshR (List.mem_flatMap.mpr ⟨ψ, hmem, ha⟩)
              have hcg : renameFVar g ψ = renameFVar f ψ :=
                renameFVar_congr (fun c hc =>
                  Function.update_of_ne (fun heq => hna (by simpa [heq] using hc)) b f)
              rw [hcg]; exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π)
  | .exL (φ := φ) a hL hfreshL hfreshR π =>
      let b := freshParam Γ' Δ'
      let g := Function.update f a b
      .exL b (hΓ _ hL) (freshParam_not_mem_left Γ' Δ') (freshParam_not_mem_right Γ' Δ')
        (lk_rename_weak g
          (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hmem
            · rw [renameFVar_openAt]
              have hgb : g a = b := Function.update_self a b f
              have hna : a ∉ φ.fvars := fun ha =>
                hfreshL (List.mem_flatMap.mpr ⟨.ex φ, hL, ha⟩)
              have hcg : renameFVar g φ = renameFVar f φ :=
                renameFVar_congr (fun c hc =>
                  Function.update_of_ne (fun heq => hna (by simpa [heq] using hc)) b f)
              rw [hgb, hcg]; exact List.mem_cons_self
            · have hna : a ∉ χ.fvars := fun ha =>
                hfreshL (List.mem_flatMap.mpr ⟨χ, hmem, ha⟩)
              have hcg : renameFVar g χ = renameFVar f χ :=
                renameFVar_congr (fun c hc =>
                  Function.update_of_ne (fun heq => hna (by simpa [heq] using hc)) b f)
              rw [hcg]; exact List.mem_cons_of_mem _ (hΓ χ hmem))
          (fun ψ hψ => by
            have hna : a ∉ ψ.fvars := fun ha =>
              hfreshR (List.mem_flatMap.mpr ⟨ψ, hψ, ha⟩)
            have hcg : renameFVar g ψ = renameFVar f ψ :=
              renameFVar_congr (fun c hc =>
                Function.update_of_ne (fun heq => hna (by simpa [heq] using hc)) b f)
            rw [hcg]; exact hΔ ψ hψ) π)
  | .exR a hR π =>
      .exR (f a) (hΔ _ hR) (lk_rename_weak f hΓ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hmem
        · rw [renameFVar_openAt]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΔ ψ hmem)) π)

/-- Constructive admissible weakening, contraction, and permutation for `LKCutFree`. -/
def lk_weak {Γ Δ Γ' Δ' : List FOLFormula}
    (hΓ : ∀ φ ∈ Γ, φ ∈ Γ') (hΔ : ∀ ψ ∈ Δ, ψ ∈ Δ') (π : LKCutFree Γ Δ) :
    LKCutFree Γ' Δ' :=
  lk_rename_weak id (fun φ hφ => by simpa using hΓ φ hφ) (fun ψ hψ => by simpa using hΔ ψ hψ) π

/-- Constructive parameter renaming for `LKCutFree`. -/
def lk_rename {Γ Δ : List FOLFormula} (f : Nat → Nat) (π : LKCutFree Γ Δ) :
    LKCutFree (Γ.map (renameFVar f)) (Δ.map (renameFVar f)) :=
  lk_rename_weak f (fun _ hφ => List.mem_map_of_mem hφ) (fun _ hψ => List.mem_map_of_mem hψ) π

/-- **Soundness of Cut-Free `LK⁻`:** Every cut-free derivation of a locally closed sequent `Γ ⊢ Δ`
is semantically valid in every Tarski model. -/
theorem lkCutFree_sound {Γ Δ : List FOLFormula} (π : LKCutFree Γ Δ)
    (hLCΓ : ∀ φ ∈ Γ, φ.LC) (hLCΔ : ∀ ψ ∈ Δ, ψ.LC) : ValidSeq Γ Δ := by
  induction π with
  | ax r ts hL hR =>
      intro M env hΓ
      exact ⟨.atom r ts, hR, hΓ _ hL⟩
  | botL hL =>
      intro M env hΓ
      exact False.elim (hΓ _ hL)
  | @negL Γ' Δ' φ hL _ ih =>
      intro M env hΓ
      have hlcφ : φ.LC := hLCΓ (.neg φ) hL
      have hih := ih hLCΓ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hm; exact hlcφ; exact hLCΔ ψ hm) M env hΓ
      rcases hih with ⟨ψ, hψ, hsat⟩
      rcases List.mem_cons.mp hψ with heq | hm
      · rw [heq] at hsat; exact False.elim ((hΓ (.neg φ) hL) hsat)
      · exact ⟨ψ, hm, hsat⟩
  | @negR Γ' Δ' φ hR _ ih =>
      intro M env hΓ
      by_cases hφ : eval M env [] φ
      · have hlcφ : φ.LC := hLCΔ (.neg φ) hR
        exact ih (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hlcφ; exact hLCΓ χ hm)
          hLCΔ M env (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm; exact hφ; exact hΓ χ hm)
      · exact ⟨.neg φ, hR, hφ⟩
  | @andL Γ' Δ' φ ψ hL _ ih =>
      intro M env hΓ
      have hlc : φ.LC ∧ ψ.LC := hLCΓ (.and φ ψ) hL
      have hsat : eval M env [] φ ∧ eval M env [] ψ := hΓ (.and φ ψ) hL
      exact ih (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm1
        · exact hlc.1
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hlc.2
          · exact hLCΓ χ hm2) hLCΔ M env (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm1
        · exact hsat.1
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hsat.2
          · exact hΓ χ hm2)
  | @andR Γ' Δ' φ ψ hR _ _ ih1 ih2 =>
      intro M env hΓ
      have hlc : φ.LC ∧ ψ.LC := hLCΔ (.and φ ψ) hR
      rcases ih1 hLCΓ (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLCΔ χ hm) M env hΓ with
        ⟨ψ₁, hψ₁, hs1⟩
      rcases List.mem_cons.mp hψ₁ with heq1 | hm1
      · rw [heq1] at hs1
        rcases ih2 hLCΓ (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLCΔ χ hm) M env hΓ with
          ⟨ψ₂, hψ₂, hs2⟩
        rcases List.mem_cons.mp hψ₂ with heq2 | hm2
        · rw [heq2] at hs2; exact ⟨.and φ ψ, hR, ⟨hs1, hs2⟩⟩
        · exact ⟨ψ₂, hm2, hs2⟩
      · exact ⟨ψ₁, hm1, hs1⟩
  | @orL Γ' Δ' φ ψ hL _ _ ih1 ih2 =>
      intro M env hΓ
      have hlc : φ.LC ∧ ψ.LC := hLCΓ (.or φ ψ) hL
      rcases hΓ (.or φ ψ) hL with hs1 | hs2
      · exact ih1 (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLCΓ χ hm)
          hLCΔ M env (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm; exact hs1; exact hΓ χ hm)
      · exact ih2 (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLCΓ χ hm)
          hLCΔ M env (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm; exact hs2; exact hΓ χ hm)
  | @orR Γ' Δ' φ ψ hR _ ih =>
      intro M env hΓ
      have hlc : φ.LC ∧ ψ.LC := hLCΔ (.or φ ψ) hR
      rcases ih hLCΓ (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm1
        · exact hlc.1
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hlc.2
          · exact hLCΔ χ hm2) M env hΓ with ⟨χ, hχ, hs⟩
      rcases List.mem_cons.mp hχ with heq1 | hm1
      · rw [heq1] at hs; exact ⟨.or φ ψ, hR, Or.inl hs⟩
      · rcases List.mem_cons.mp hm1 with heq2 | hm2
        · rw [heq2] at hs; exact ⟨.or φ ψ, hR, Or.inr hs⟩
        · exact ⟨χ, hm2, hs⟩
  | @impL Γ' Δ' φ ψ hL _ _ ih1 ih2 =>
      intro M env hΓ
      have hlc : φ.LC ∧ ψ.LC := hLCΓ (.imp φ ψ) hL
      rcases ih1 hLCΓ (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLCΔ χ hm) M env hΓ with
        ⟨ψ₁, hψ₁, hs1⟩
      rcases List.mem_cons.mp hψ₁ with heq1 | hm1
      · rw [heq1] at hs1
        exact ih2 (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLCΓ χ hm)
          hLCΔ M env (fun χ hχ => by
            rcases List.mem_cons.mp hχ with heq2 | hm
            · rw [heq2]; exact (hΓ (.imp φ ψ) hL) hs1
            · exact hΓ χ hm)
      · exact ⟨ψ₁, hm1, hs1⟩
  | @impR Γ' Δ' φ ψ hR _ ih =>
      intro M env hΓ
      have hlc : φ.LC ∧ ψ.LC := hLCΔ (.imp φ ψ) hR
      by_cases hφ : eval M env [] φ
      · rcases ih (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLCΓ χ hm)
          (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLCΔ χ hm)
          M env (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm; exact hφ; exact hΓ χ hm) with
          ⟨χ, hχ, hs⟩
        rcases List.mem_cons.mp hχ with heq | hm
        · rw [heq] at hs; exact ⟨.imp φ ψ, hR, fun _ => hs⟩
        · exact ⟨χ, hm, hs⟩
      · exact ⟨.imp φ ψ, hR, fun h => False.elim (hφ h)⟩
  | @allL Γ' Δ' φ a hL _ ih =>
      intro M env hΓ
      have hlc : φ.LCAt 1 := hLCΓ (.all φ) hL
      have hsat : eval M env [] (openAt 0 a φ) :=
        (eval_openAt_zero hlc).mp ((hΓ (.all φ) hL) (env a))
      exact ih (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm
        · exact lcAt_openAt hlc
        · exact hLCΓ χ hm) hLCΔ M env (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hsat; exact hΓ χ hm)
  | @allR Γ' Δ' φ a hR hfreshL hfreshR _ ih =>
      intro M env hΓ
      have hlc : φ.LCAt 1 := hLCΔ (.all φ) hR
      by_cases hall : ∀ d : M.Domain, eval M env [d] φ
      · exact ⟨.all φ, hR, hall⟩
      · rcases Classical.not_forall.mp hall with ⟨d, hd⟩
        let env' : Nat → M.Domain := Function.update env a d
        have hΓ' : ∀ χ ∈ Γ', eval M env' [] χ := fun χ hχ => by
          have hna : a ∉ χ.fvars := fun ha => hfreshL (List.mem_flatMap.mpr ⟨χ, hχ, ha⟩)
          have hupd : ∀ c ∈ χ.fvars, env' c = env c := fun c hc => by
            have hne : c ≠ a := fun heq => hna (heq ▸ hc)
            simp [env', hne]
          exact (eval_congr_fvar hupd).mpr (hΓ χ hχ)
        rcases ih hLCΓ (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hm
          · exact lcAt_openAt hlc
          · exact hLCΔ ψ hm) M env' hΓ' with ⟨ψ, hψ, hs⟩
        rcases List.mem_cons.mp hψ with heq | hm
        · rw [heq] at hs
          have hna : a ∉ φ.fvars := fun ha =>
            hfreshR (List.mem_flatMap.mpr ⟨.all φ, hR, ha⟩)
          have h1 : eval M env' [env' a] φ := (eval_openAt_zero hlc).mpr hs
          have h2 : eval M env' [d] φ := by simpa [env', Function.update_self] using h1
          have hupd : ∀ c ∈ φ.fvars, env' c = env c := fun c hc => by
            have hne : c ≠ a := fun heq' => hna (heq' ▸ hc)
            simp [env', hne]
          exact False.elim (hd ((eval_congr_fvar hupd).mp h2))
        · have hna : a ∉ ψ.fvars := fun ha => hfreshR (List.mem_flatMap.mpr ⟨ψ, hm, ha⟩)
          have hupd : ∀ c ∈ ψ.fvars, env' c = env c := fun c hc => by
            have hne : c ≠ a := fun heq' => hna (heq' ▸ hc)
            simp [env', hne]
          exact ⟨ψ, hm, (eval_congr_fvar hupd).mp hs⟩
  | @exL Γ' Δ' φ a hL hfreshL hfreshR _ ih =>
      intro M env hΓ
      have hlc : φ.LCAt 1 := hLCΓ (.ex φ) hL
      rcases hΓ (.ex φ) hL with ⟨d, hd⟩
      let env' : Nat → M.Domain := Function.update env a d
      have hnaφ : a ∉ φ.fvars := fun ha => hfreshL (List.mem_flatMap.mpr ⟨.ex φ, hL, ha⟩)
      have hsat : eval M env' [] (openAt 0 a φ) := by
        have hupd : ∀ c ∈ φ.fvars, env' c = env c := fun c hc => by
          have hne : c ≠ a := fun heq' => hnaφ (heq' ▸ hc)
          simp [env', hne]
        have h1 : eval M env' [d] φ := (eval_congr_fvar hupd).mpr hd
        have h2 : eval M env' [env' a] φ := by simpa [env', Function.update_self] using h1
        exact (eval_openAt_zero hlc).mp h2
      rcases ih (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm
        · exact lcAt_openAt hlc
        · exact hLCΓ χ hm) hLCΔ M env' (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm
        · exact hsat
        · have hna : a ∉ χ.fvars := fun ha => hfreshL (List.mem_flatMap.mpr ⟨χ, hm, ha⟩)
          have hupd : ∀ c ∈ χ.fvars, env' c = env c := fun c hc => by
            have hne : c ≠ a := fun heq' => hna (heq' ▸ hc)
            simp [env', hne]
          exact (eval_congr_fvar hupd).mpr (hΓ χ hm)) with ⟨ψ, hψ, hs⟩
      have hna : a ∉ ψ.fvars := fun ha => hfreshR (List.mem_flatMap.mpr ⟨ψ, hψ, ha⟩)
      have hupd : ∀ c ∈ ψ.fvars, env' c = env c := fun c hc => by
        have hne : c ≠ a := fun heq' => hna (heq' ▸ hc)
        simp [env', hne]
      exact ⟨ψ, hψ, (eval_congr_fvar hupd).mp hs⟩
  | @exR Γ' Δ' φ a hR _ ih =>
      intro M env hΓ
      have hlc : φ.LCAt 1 := hLCΔ (.ex φ) hR
      rcases ih hLCΓ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hm
        · exact lcAt_openAt hlc
        · exact hLCΔ ψ hm) M env hΓ with ⟨ψ, hψ, hs⟩
      rcases List.mem_cons.mp hψ with heq | hm
      · rw [heq] at hs; exact ⟨.ex φ, hR, ⟨env a, (eval_openAt_zero hlc).mpr hs⟩⟩
      · exact ⟨ψ, hm, hs⟩

/-- Soundness of `LKWithCut` (including the cut rule). -/
theorem lkWithCut_sound {Γ Δ : List FOLFormula} (π : LKWithCut Γ Δ)
    (hLCΓ : ∀ φ ∈ Γ, φ.LC) (hLCΔ : ∀ ψ ∈ Δ, ψ.LC) : ValidSeq Γ Δ := by
  induction π with
  | ofCutFree π₀ => exact lkCutFree_sound π₀ hLCΓ hLCΔ
  | cut φ hlc _ _ ih1 ih2 =>
      intro M env hΓ
      rcases ih1 hLCΓ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hm; exact hlc; exact hLCΔ ψ hm) M env hΓ with
        ⟨ψ, hψ, hs⟩
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact ih2 (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm'; exact hlc; exact hLCΓ χ hm')
          hLCΔ M env (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm'; exact hs; exact hΓ χ hm')
      · exact ⟨ψ, hm, hs⟩

/-! ## Section 4: Countable Enumeration & Schütte–Tait Cut-Free Completeness -/

/-- Gödel encoding of a `Term` into `Nat`. -/
def encodeTerm : Term → Nat
  | .bvar j => 2 * j
  | .fvar a => 2 * a + 1

/-- Exact inverse decoder for `encodeTerm`. -/
def decodeTerm (n : Nat) : Term :=
  if n % 2 == 0 then .bvar (n / 2) else .fvar (n / 2)

/-- `decodeTerm` is a left inverse to `encodeTerm`. -/
@[simp] theorem decodeTerm_encodeTerm (t : Term) : decodeTerm (encodeTerm t) = t := by
  cases t with
  | bvar j => simp [encodeTerm, decodeTerm]
  | fvar a => simp [encodeTerm, decodeTerm]; omega

/-- Gödel encoding of a `List Term` into `Nat`. -/
def encodeTermList : List Term → Nat
  | [] => 0
  | t :: ts => Nat.pair (encodeTerm t) (encodeTermList ts) + 1

/-- Exact inverse decoder for `encodeTermList`. -/
def decodeTermList : Nat → List Term
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      have : p.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      decodeTerm p.1 :: decodeTermList p.2

/-- `decodeTermList` is a left inverse to `encodeTermList`. -/
@[simp] theorem decodeTermList_encodeTermList (ts : List Term) :
    decodeTermList (encodeTermList ts) = ts := by
  induction ts with
  | nil => simp [encodeTermList, decodeTermList]
  | cons t ts ih => simp [encodeTermList, decodeTermList, ih]

/-- Gödel encoding of a `FOLFormula` into `Nat`. -/
def encodeFormula : FOLFormula → Nat
  | .bot => 0
  | .atom r ts => 8 * Nat.pair r (encodeTermList ts) + 1
  | .neg φ => 8 * encodeFormula φ + 2
  | .and φ ψ => 8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 3
  | .or φ ψ => 8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 4
  | .imp φ ψ => 8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 5
  | .all φ => 8 * encodeFormula φ + 6
  | .ex φ => 8 * encodeFormula φ + 7

/-- Exact inverse decoder for `encodeFormula` (using strong recursion on `n`). -/
def decodeFormula (n : Nat) : FOLFormula :=
  if h0 : n == 0 then .bot
  else
    let q := n / 8
    have hq : q < n := by
      have hpos : 0 < n := Nat.pos_of_ne_zero (by simpa using h0)
      omega
    match n % 8 with
    | 1 =>
        let p := Nat.unpair q
        .atom p.1 (decodeTermList p.2)
    | 2 => .neg (decodeFormula q)
    | 3 =>
        let p := Nat.unpair q
        have : p.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have : p.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .and (decodeFormula p.1) (decodeFormula p.2)
    | 4 =>
        let p := Nat.unpair q
        have : p.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have : p.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .or (decodeFormula p.1) (decodeFormula p.2)
    | 5 =>
        let p := Nat.unpair q
        have : p.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have : p.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .imp (decodeFormula p.1) (decodeFormula p.2)
    | 6 => .all (decodeFormula q)
    | 7 => .ex (decodeFormula q)
    | _ => .bot

/-- `decodeFormula` is a left inverse to `encodeFormula`, witnessing surjectivity onto `FOLFormula`. -/
@[simp] theorem decodeFormula_encodeFormula (φ : FOLFormula) :
    decodeFormula (encodeFormula φ) = φ := by
  induction φ with
  | bot => simp [encodeFormula, decodeFormula]
  | atom r ts =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * Nat.pair r (encodeTermList ts) + 1 == 0) = false := by
        apply beq_false_of_ne; omega
      have hdiv : (8 * Nat.pair r (encodeTermList ts) + 1) / 8 = Nat.pair r (encodeTermList ts) := by omega
      have hmod : (8 * Nat.pair r (encodeTermList ts) + 1) % 8 = 1 := by omega
      simp [hne, hdiv, hmod]
  | neg φ ih =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * encodeFormula φ + 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : (8 * encodeFormula φ + 2) / 8 = encodeFormula φ := by omega
      have hmod : (8 * encodeFormula φ + 2) % 8 = 2 := by omega
      simp [hne, hdiv, hmod, ih]
  | and φ ψ ih1 ih2 =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 3 == 0) = false :=
        beq_false_of_ne (by omega)
      have hdiv : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 3) / 8 =
          Nat.pair (encodeFormula φ) (encodeFormula ψ) := by omega
      have hmod : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 3) % 8 = 3 := by omega
      simp [hne, hdiv, hmod, ih1, ih2]
  | or φ ψ ih1 ih2 =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 4 == 0) = false :=
        beq_false_of_ne (by omega)
      have hdiv : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 4) / 8 =
          Nat.pair (encodeFormula φ) (encodeFormula ψ) := by omega
      have hmod : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 4) % 8 = 4 := by omega
      simp [hne, hdiv, hmod, ih1, ih2]
  | imp φ ψ ih1 ih2 =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 5 == 0) = false :=
        beq_false_of_ne (by omega)
      have hdiv : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 5) / 8 =
          Nat.pair (encodeFormula φ) (encodeFormula ψ) := by omega
      have hmod : (8 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 5) % 8 = 5 := by omega
      simp [hne, hdiv, hmod, ih1, ih2]
  | all φ ih =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * encodeFormula φ + 6 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : (8 * encodeFormula φ + 6) / 8 = encodeFormula φ := by omega
      have hmod : (8 * encodeFormula φ + 6) % 8 = 6 := by omega
      simp [hne, hdiv, hmod, ih]
  | ex φ ih =>
      rw [encodeFormula, decodeFormula]
      have hne : (8 * encodeFormula φ + 7 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : (8 * encodeFormula φ + 7) / 8 = encodeFormula φ := by omega
      have hmod : (8 * encodeFormula φ + 7) % 8 = 7 := by omega
      simp [hne, hdiv, hmod, ih]

/-- Finite-extension cut-free unprovability invariant relative to background formula sets `T, U`. -/
def FinitelyUnprovable (T U : Set FOLFormula) (Γ Δ : List FOLFormula) : Prop :=
  ∀ (Γ' Δ' : List FOLFormula),
    (∀ φ ∈ Γ', φ ∈ T) → (∀ ψ ∈ Δ', ψ ∈ U) → IsEmpty (LKCutFree (Γ ++ Γ') (Δ ++ Δ'))

/-- Odd strictly fresh parameter exceeding every free variable in `Γ` and `Δ`. -/
def freshOddParam (Γ Δ : List FOLFormula) : Nat :=
  2 * freshParam Γ Δ + 1

private theorem freshOddParam_odd (Γ Δ : List FOLFormula) : freshOddParam Γ Δ % 2 = 1 := by
  dsimp only [freshOddParam]; omega

private theorem freshOddParam_not_mem_left (Γ Δ : List FOLFormula) :
    freshOddParam Γ Δ ∉ listFVars Γ := by
  intro h
  have hle := le_listMaxNat h
  dsimp only [freshOddParam, freshParam] at hle
  omega

private theorem freshOddParam_not_mem_right (Γ Δ : List FOLFormula) :
    freshOddParam Γ Δ ∉ listFVars Δ := by
  intro h
  have hle := le_listMaxNat h
  dsimp only [freshOddParam, freshParam] at hle
  omega

/-- One fair Schütte–Tait expansion step on a finite unprovable sequent `(Γ, Δ)` relative to
even-parameter background sets `(T', U')`. -/
noncomputable def schutteStep (T' U' : Set FOLFormula) (n : Nat)
    (st : List FOLFormula × List FOLFormula) : List FOLFormula × List FOLFormula :=
  letI := Classical.propDecidable
  let Γ := st.1
  let Δ := st.2
  let tag := n % 4
  let rest := n / 4
  let k := (Nat.unpair rest).1
  let param := (Nat.unpair (Nat.unpair rest).2).1
  let φ := decodeFormula k
  if tag = 0 then
    if φ ∈ T' then (φ :: Γ, Δ) else (Γ, Δ)
  else if tag = 1 then
    if φ ∈ U' then (Γ, φ :: Δ) else (Γ, Δ)
  else if tag = 2 then
    if φ ∈ Γ then
      match φ with
      | .atom _ _ | .bot => (Γ, Δ)
      | .neg α => (Γ, α :: Δ)
      | .and α β => (α :: β :: Γ, Δ)
      | .or α β =>
          if FinitelyUnprovable T' U' (α :: Γ) Δ then (α :: Γ, Δ) else (β :: Γ, Δ)
      | .imp α β =>
          if FinitelyUnprovable T' U' Γ (α :: Δ) then (Γ, α :: Δ) else (β :: Γ, Δ)
      | .all α => (openAt 0 param α :: Γ, Δ)
      | .ex α => (openAt 0 (freshOddParam Γ Δ) α :: Γ, Δ)
    else (Γ, Δ)
  else
    if φ ∈ Δ then
      match φ with
      | .atom _ _ | .bot => (Γ, Δ)
      | .neg α => (α :: Γ, Δ)
      | .and α β =>
          if FinitelyUnprovable T' U' Γ (α :: Δ) then (Γ, α :: Δ) else (Γ, β :: Δ)
      | .or α β => (Γ, α :: β :: Δ)
      | .imp α β => (α :: Γ, β :: Δ)
      | .all α => (Γ, openAt 0 (freshOddParam Γ Δ) α :: Δ)
      | .ex α => (Γ, openAt 0 param α :: Δ)
    else (Γ, Δ)

/-- Iterated Schütte–Tait branch sequence starting from the empty sequent. -/
noncomputable def schutteSeq (T' U' : Set FOLFormula) : Nat → List FOLFormula × List FOLFormula
  | 0 => ([], [])
  | n + 1 => schutteStep T' U' n (schutteSeq T' U' n)

private theorem schutteStep_mono (T' U' : Set FOLFormula) (n : Nat)
    (st : List FOLFormula × List FOLFormula) :
    (∀ φ ∈ st.1, φ ∈ (schutteStep T' U' n st).1) ∧
    (∀ ψ ∈ st.2, ψ ∈ (schutteStep T' U' n st).2) := by
  dsimp only [schutteStep]
  by_cases h0 : n % 4 = 0
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  · simp only [h0, ↓reduceIte]
    by_cases h1 : n % 4 = 1
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
      · exact ⟨fun _ h => h, fun _ h => h⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n % 4 = 2
      · simp only [h2, ↓reduceIte]
        by_cases hm : decodeFormula (Nat.unpair (n / 4)).1 ∈ st.1
        · simp only [hm, ↓reduceIte]
          cases decodeFormula (Nat.unpair (n / 4)).1 with
          | atom _ _ | bot => exact ⟨fun _ h => h, fun _ h => h⟩
          | neg _ => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
          | and _ _ =>
              exact ⟨fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun _ h => h⟩
          | or _ _ =>
              dsimp only; split_ifs <;> exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
          | imp _ _ =>
              dsimp only; split_ifs
              · exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
              · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
          | all _ | ex _ => exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
        · simp only [hm, ↓reduceIte]; exact ⟨fun _ h => h, fun _ h => h⟩
      · simp only [h2, ↓reduceIte]
        by_cases hm : decodeFormula (Nat.unpair (n / 4)).1 ∈ st.2
        · simp only [hm, ↓reduceIte]
          cases decodeFormula (Nat.unpair (n / 4)).1 with
          | atom _ _ | bot => exact ⟨fun _ h => h, fun _ h => h⟩
          | neg _ => exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
          | and _ _ =>
              dsimp only; split_ifs <;> exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
          | or _ _ =>
              exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩
          | imp _ _ =>
              exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩
          | all _ | ex _ => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
        · simp only [hm, ↓reduceIte]; exact ⟨fun _ h => h, fun _ h => h⟩

private theorem schutteSeq_mono (T' U' : Set FOLFormula) {m n : Nat} (hmn : m ≤ n) :
    (∀ φ ∈ (schutteSeq T' U' m).1, φ ∈ (schutteSeq T' U' n).1) ∧
    (∀ ψ ∈ (schutteSeq T' U' m).2, ψ ∈ (schutteSeq T' U' n).2) := by
  induction hmn with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | @step k _ ih =>
      have hs := schutteStep_mono T' U' k (schutteSeq T' U' k)
      exact ⟨fun φ h => hs.1 φ (ih.1 φ h), fun ψ h => hs.2 ψ (ih.2 ψ h)⟩

private theorem not_finitelyUnprovable_iff {T' U' : Set FOLFormula} {Γ Δ : List FOLFormula} :
    ¬ FinitelyUnprovable T' U' Γ Δ ↔
      ∃ Γ' Δ', (∀ φ ∈ Γ', φ ∈ T') ∧ (∀ ψ ∈ Δ', ψ ∈ U') ∧ Nonempty (LKCutFree (Γ ++ Γ') (Δ ++ Δ')) := by
  simp only [FinitelyUnprovable, not_forall, not_isEmpty_iff, exists_prop]

private theorem schutteStep_preserves (T' U' : Set FOLFormula)
    (hLCT : ∀ φ ∈ T', φ.LC) (hLCU : ∀ ψ ∈ U', ψ.LC)
    (hEvenT : ∀ φ ∈ T', ∀ a ∈ φ.fvars, a % 2 = 0)
    (hEvenU : ∀ ψ ∈ U', ∀ a ∈ ψ.fvars, a % 2 = 0)
    (n : Nat) (st : List FOLFormula × List FOLFormula)
    (hU : FinitelyUnprovable T' U' st.1 st.2)
    (hLC1 : ∀ φ ∈ st.1, φ.LC) (hLC2 : ∀ ψ ∈ st.2, ψ.LC) :
    FinitelyUnprovable T' U' (schutteStep T' U' n st).1 (schutteStep T' U' n st).2 ∧
    (∀ φ ∈ (schutteStep T' U' n st).1, φ.LC) ∧
    (∀ ψ ∈ (schutteStep T' U' n st).2, ψ.LC) := by
  rcases st with ⟨Γ, Δ⟩
  dsimp only [schutteStep]
  by_cases h0 : n % 4 = 0
  · simp only [h0, ↓reduceIte]
    split_ifs with hmem
    · refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => ?_⟩, ?_, hLC2⟩
      · refine (hU (decodeFormula (Nat.unpair (n / 4)).1 :: Γ') Δ'
          (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hm; exact hmem; exact hΓ' χ hm)
          hΔ').false ?_
        exact lk_weak (fun χ hχ => by
          simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto) (fun _ h => h) π
      · intro φ hφ; rcases List.mem_cons.mp hφ with rfl | hm; exact hLCT _ hmem; exact hLC1 φ hm
    · exact ⟨hU, hLC1, hLC2⟩
  · simp only [h0, ↓reduceIte]
    by_cases h1 : n % 4 = 1
    · simp only [h1, ↓reduceIte]
      split_ifs with hmem
      · refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => ?_⟩, hLC1, ?_⟩
        · refine (hU Γ' (decodeFormula (Nat.unpair (n / 4)).1 :: Δ') hΓ'
            (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hm; exact hmem; exact hΔ' χ hm)).false ?_
          exact lk_weak (fun _ h => h) (fun χ hχ => by
            simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto) π
        · intro ψ hψ; rcases List.mem_cons.mp hψ with rfl | hm; exact hLCU _ hmem; exact hLC2 ψ hm
      · exact ⟨hU, hLC1, hLC2⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n % 4 = 2
      · simp only [h2, ↓reduceIte]
        split_ifs with h5
        · generalize hφeq : decodeFormula (Nat.unpair (n / 4)).1 = φ at h5 ⊢
          cases φ with
          | atom _ _ | bot => exact ⟨hU, hLC1, hLC2⟩
          | neg α =>
              have hlcα : α.LC := hLC1 (.neg α) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.negL (List.mem_append_left Γ' h5) π)⟩, hLC1, ?_⟩
              intro ψ hψ; rcases List.mem_cons.mp hψ with rfl | hm; exact hlcα; exact hLC2 ψ hm
          | and α β =>
              have hlc : α.LC ∧ β.LC := hLC1 (.and α β) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.andL (List.mem_append_left Γ' h5) π)⟩, ?_, hLC2⟩
              intro χ hχ
              rcases List.mem_cons.mp hχ with rfl | hm1; exact hlc.1
              rcases List.mem_cons.mp hm1 with rfl | hm2; exact hlc.2; exact hLC1 χ hm2
          | or α β =>
              have hlc : α.LC ∧ β.LC := hLC1 (.or α β) h5
              dsimp only
              split_ifs with hA
              · refine ⟨hA, ?_, hLC2⟩
                intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLC1 χ hm
              · refine ⟨fun Γ₂ Δ₂ hΓ₂ hΔ₂ => ⟨fun π₂ => ?_⟩, ?_, hLC2⟩
                · rcases not_finitelyUnprovable_iff.mp hA with ⟨Γ₁, Δ₁, hΓ₁, hΔ₁, ⟨π₁⟩⟩
                  refine (hU (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)
                    (fun χ hχ => by rcases List.mem_append.mp hχ with h | h; exact hΓ₁ χ h; exact hΓ₂ χ h)
                    (fun χ hχ => by rcases List.mem_append.mp hχ with h | h; exact hΔ₁ χ h; exact hΔ₂ χ h)).false ?_
                  exact .orL (List.mem_append_left _ h5)
                    (lk_weak (fun χ hχ => by simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto)
                      (fun χ hχ => by simp only [List.mem_append] at hχ ⊢; tauto) π₁)
                    (lk_weak (fun χ hχ => by simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto)
                      (fun χ hχ => by simp only [List.mem_append] at hχ ⊢; tauto) π₂)
                · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLC1 χ hm
          | imp α β =>
              have hlc : α.LC ∧ β.LC := hLC1 (.imp α β) h5
              dsimp only
              split_ifs with hA
              · refine ⟨hA, hLC1, ?_⟩
                intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLC2 χ hm
              · refine ⟨fun Γ₂ Δ₂ hΓ₂ hΔ₂ => ⟨fun π₂ => ?_⟩, ?_, hLC2⟩
                · rcases not_finitelyUnprovable_iff.mp hA with ⟨Γ₁, Δ₁, hΓ₁, hΔ₁, ⟨π₁⟩⟩
                  refine (hU (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)
                    (fun χ hχ => by rcases List.mem_append.mp hχ with h | h; exact hΓ₁ χ h; exact hΓ₂ χ h)
                    (fun χ hχ => by rcases List.mem_append.mp hχ with h | h; exact hΔ₁ χ h; exact hΔ₂ χ h)).false ?_
                  exact .impL (List.mem_append_left _ h5)
                    (lk_weak (fun χ hχ => by simp only [List.mem_append] at hχ ⊢; tauto)
                      (fun χ hχ => by simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto) π₁)
                    (lk_weak (fun χ hχ => by simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto)
                      (fun χ hχ => by simp only [List.mem_append] at hχ ⊢; tauto) π₂)
                · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLC1 χ hm
          | all α =>
              have hlc : α.LCAt 1 := hLC1 (.all α) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.allL _ (List.mem_append_left Γ' h5) π)⟩, ?_, hLC2⟩
              intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm
              · exact lcAt_openAt hlc
              · exact hLC1 χ hm
          | ex α =>
              have hlc : α.LCAt 1 := hLC1 (.ex α) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => ?_⟩, ?_, hLC2⟩
              · have hfL : freshOddParam Γ Δ ∉ listFVars (Γ ++ Γ') := by
                  intro hmem
                  rcases List.mem_flatMap.mp hmem with ⟨χ, hχ, ha⟩
                  rcases List.mem_append.mp hχ with h1 | h2
                  · exact freshOddParam_not_mem_left Γ Δ (List.mem_flatMap.mpr ⟨χ, h1, ha⟩)
                  · have hev := hEvenT χ (hΓ' χ h2) _ ha
                    have hodd := freshOddParam_odd Γ Δ
                    omega
                have hfR : freshOddParam Γ Δ ∉ listFVars (Δ ++ Δ') := by
                  intro hmem
                  rcases List.mem_flatMap.mp hmem with ⟨χ, hχ, ha⟩
                  rcases List.mem_append.mp hχ with h1 | h2
                  · exact freshOddParam_not_mem_right Γ Δ (List.mem_flatMap.mpr ⟨χ, h1, ha⟩)
                  · have hev := hEvenU χ (hΔ' χ h2) _ ha
                    have hodd := freshOddParam_odd Γ Δ
                    omega
                exact (hU Γ' Δ' hΓ' hΔ').false
                  (.exL (freshOddParam Γ Δ) (List.mem_append_left Γ' h5) hfL hfR π)
              · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm
                · exact lcAt_openAt hlc
                · exact hLC1 χ hm
        · exact ⟨hU, hLC1, hLC2⟩
      · simp only [h2, ↓reduceIte]
        split_ifs with h5
        · generalize hφeq : decodeFormula (Nat.unpair (n / 4)).1 = φ at h5 ⊢
          cases φ with
          | atom _ _ | bot => exact ⟨hU, hLC1, hLC2⟩
          | neg α =>
              have hlcα : α.LC := hLC2 (.neg α) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.negR (List.mem_append_left Δ' h5) π)⟩, ?_, hLC2⟩
              intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlcα; exact hLC1 χ hm
          | and α β =>
              have hlc : α.LC ∧ β.LC := hLC2 (.and α β) h5
              dsimp only
              split_ifs with hA
              · refine ⟨hA, hLC1, ?_⟩
                intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLC2 χ hm
              · refine ⟨fun Γ₂ Δ₂ hΓ₂ hΔ₂ => ⟨fun π₂ => ?_⟩, hLC1, ?_⟩
                · rcases not_finitelyUnprovable_iff.mp hA with ⟨Γ₁, Δ₁, hΓ₁, hΔ₁, ⟨π₁⟩⟩
                  refine (hU (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)
                    (fun χ hχ => by rcases List.mem_append.mp hχ with h | h; exact hΓ₁ χ h; exact hΓ₂ χ h)
                    (fun χ hχ => by rcases List.mem_append.mp hχ with h | h; exact hΔ₁ χ h; exact hΔ₂ χ h)).false ?_
                  exact .andR (List.mem_append_left _ h5)
                    (lk_weak (fun χ hχ => by simp only [List.mem_append] at hχ ⊢; tauto)
                      (fun χ hχ => by simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto) π₁)
                    (lk_weak (fun χ hχ => by simp only [List.mem_append] at hχ ⊢; tauto)
                      (fun χ hχ => by simp only [List.mem_cons, List.mem_append] at hχ ⊢; tauto) π₂)
                · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLC2 χ hm
          | or α β =>
              have hlc : α.LC ∧ β.LC := hLC2 (.or α β) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.orR (List.mem_append_left Δ' h5) π)⟩, hLC1, ?_⟩
              intro χ hχ
              rcases List.mem_cons.mp hχ with rfl | hm1; exact hlc.1
              rcases List.mem_cons.mp hm1 with rfl | hm2; exact hlc.2; exact hLC2 χ hm2
          | imp α β =>
              have hlc : α.LC ∧ β.LC := hLC2 (.imp α β) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.impR (List.mem_append_left Δ' h5) π)⟩, ?_, ?_⟩
              · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.1; exact hLC1 χ hm
              · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm; exact hlc.2; exact hLC2 χ hm
          | all α =>
              have hlc : α.LCAt 1 := hLC2 (.all α) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => ?_⟩, hLC1, ?_⟩
              · have hfL : freshOddParam Γ Δ ∉ listFVars (Γ ++ Γ') := by
                  intro hmem
                  rcases List.mem_flatMap.mp hmem with ⟨χ, hχ, ha⟩
                  rcases List.mem_append.mp hχ with h1 | h2
                  · exact freshOddParam_not_mem_left Γ Δ (List.mem_flatMap.mpr ⟨χ, h1, ha⟩)
                  · have hev := hEvenT χ (hΓ' χ h2) _ ha
                    have hodd := freshOddParam_odd Γ Δ
                    omega
                have hfR : freshOddParam Γ Δ ∉ listFVars (Δ ++ Δ') := by
                  intro hmem
                  rcases List.mem_flatMap.mp hmem with ⟨χ, hχ, ha⟩
                  rcases List.mem_append.mp hχ with h1 | h2
                  · exact freshOddParam_not_mem_right Γ Δ (List.mem_flatMap.mpr ⟨χ, h1, ha⟩)
                  · have hev := hEvenU χ (hΔ' χ h2) _ ha
                    have hodd := freshOddParam_odd Γ Δ
                    omega
                exact (hU Γ' Δ' hΓ' hΔ').false
                  (.allR (freshOddParam Γ Δ) (List.mem_append_left Δ' h5) hfL hfR π)
              · intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm
                · exact lcAt_openAt hlc
                · exact hLC2 χ hm
          | ex α =>
              have hlc : α.LCAt 1 := hLC2 (.ex α) h5
              refine ⟨fun Γ' Δ' hΓ' hΔ' => ⟨fun π => (hU Γ' Δ' hΓ' hΔ').false
                (.exR _ (List.mem_append_left Δ' h5) π)⟩, hLC1, ?_⟩
              intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hm
              · exact lcAt_openAt hlc
              · exact hLC2 χ hm
        · exact ⟨hU, hLC1, hLC2⟩

private theorem schutteSeq_inv (T' U' : Set FOLFormula)
    (hLCT : ∀ φ ∈ T', φ.LC) (hLCU : ∀ ψ ∈ U', ψ.LC)
    (hEvenT : ∀ φ ∈ T', ∀ a ∈ φ.fvars, a % 2 = 0)
    (hEvenU : ∀ ψ ∈ U', ∀ a ∈ ψ.fvars, a % 2 = 0)
    (h0 : FinitelyUnprovable T' U' [] []) (n : Nat) :
    FinitelyUnprovable T' U' (schutteSeq T' U' n).1 (schutteSeq T' U' n).2 ∧
    (∀ φ ∈ (schutteSeq T' U' n).1, φ.LC) ∧
    (∀ ψ ∈ (schutteSeq T' U' n).2, ψ.LC) := by
  induction n with
  | zero => exact ⟨h0, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ n ih =>
      exact schutteStep_preserves T' U' hLCT hLCU hEvenT hEvenU n _ ih.1 ih.2.1 ih.2.2

private theorem exists_fair_step (m tag k param : Nat) (htag : tag < 4) :
    ∃ n ≥ m, n % 4 = tag ∧
      (Nat.unpair (n / 4)).1 = k ∧
      (Nat.unpair (Nat.unpair (n / 4)).2).1 = param := by
  let rest := Nat.pair k (Nat.pair param m)
  refine ⟨4 * rest + tag, ?_, ?_, ?_, ?_⟩
  · have h1 : m ≤ Nat.pair param m := Nat.right_le_pair param m
    have h2 : Nat.pair param m ≤ rest := Nat.right_le_pair k _
    omega
  · omega
  · have hdiv : (4 * rest + tag) / 4 = rest := by omega
    rw [hdiv]; simp [rest]
  · have hdiv : (4 * rest + tag) / 4 = rest := by omega
    rw [hdiv]; simp [rest]

private theorem schutte_truth_lemma (T' U' : Set FOLFormula)
    (hLCT : ∀ φ ∈ T', φ.LC) (hLCU : ∀ ψ ∈ U', ψ.LC)
    (hEvenT : ∀ φ ∈ T', ∀ a ∈ φ.fvars, a % 2 = 0)
    (hEvenU : ∀ ψ ∈ U', ∀ a ∈ ψ.fvars, a % 2 = 0)
    (h0 : FinitelyUnprovable T' U' [] []) :
    let Γinf : Set FOLFormula := { φ | ∃ n, φ ∈ (schutteSeq T' U' n).1 }
    let Δinf : Set FOLFormula := { ψ | ∃ n, ψ ∈ (schutteSeq T' U' n).2 }
    let M : FOLModel :=
      { Domain := Nat
        nonempty := ⟨0⟩
        interp := fun r ds => FOLFormula.atom r (ds.map Term.fvar) ∈ Γinf }
    ∀ (s : Nat) (φ : FOLFormula), φ.size ≤ s → φ.LC →
      (φ ∈ Γinf → eval M id [] φ) ∧ (φ ∈ Δinf → ¬ eval M id [] φ) := by
  intro Γinf Δinf M s
  induction s with
  | zero =>
      intro φ hsz; cases φ <;> simp [FOLFormula.size] at hsz
  | succ s ih =>
      intro φ hsz hlc
      cases φ with
      | atom r ts =>
          have hterms : (ts.map (evalTerm M id [])).map Term.fvar = ts := by
            rw [List.map_map]
            have hcongr : ts.map (Term.fvar ∘ evalTerm M id []) = ts.map id := by
              apply List.map_congr_left
              intro t ht
              have hlt := hlc t ht
              cases t with
              | bvar j => simp [Term.LCAt] at hlt
              | fvar a => rfl
            simpa using hcongr
          have heval : eval M id [] (.atom r ts) ↔ FOLFormula.atom r ts ∈ Γinf := by
            simp only [eval, M, hterms]
          refine ⟨fun h => heval.mpr h, fun hΔ hev => ?_⟩
          have hΓ := heval.mp hev
          rcases hΓ with ⟨n₁, hn₁⟩
          rcases hΔ with ⟨n₂, hn₂⟩
          let n := max n₁ n₂
          have h1 : FOLFormula.atom r ts ∈ (schutteSeq T' U' n).1 :=
            (schutteSeq_mono T' U' (Nat.le_max_left n₁ n₂)).1 _ hn₁
          have h2 : FOLFormula.atom r ts ∈ (schutteSeq T' U' n).2 :=
            (schutteSeq_mono T' U' (Nat.le_max_right n₁ n₂)).2 _ hn₂
          have hinv := (schutteSeq_inv T' U' hLCT hLCU hEvenT hEvenU h0 n).1 [] []
            (fun _ h => by cases h) (fun _ h => by cases h)
          exact hinv.false (.ax r ts (by simpa using h1) (by simpa using h2))
      | bot =>
          refine ⟨fun hΓ => ?_, fun _ h => h⟩
          rcases hΓ with ⟨n, hn⟩
          have hinv := (schutteSeq_inv T' U' hLCT hLCU hEvenT hEvenU h0 n).1 [] []
            (fun _ h => by cases h) (fun _ h => by cases h)
          exact hinv.false (.botL (by simpa using hn))
      | neg α =>
          have hszα : α.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hα := ih α hszα hlc
          refine ⟨fun hΓ => ?_, fun hΔ => ?_⟩
          · rcases hΓ with ⟨m, hm⟩
            rcases exists_fair_step m 2 (encodeFormula (.neg α)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.neg α ∈ (schutteSeq T' U' n).1 :=
              (schutteSeq_mono T' U' hmn).1 _ hm
            have hαΔ : α ∈ (schutteSeq T' U' (n + 1)).2 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem]
            exact hα.2 ⟨n + 1, hαΔ⟩
          · rcases hΔ with ⟨m, hm⟩
            rcases exists_fair_step m 3 (encodeFormula (.neg α)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.neg α ∈ (schutteSeq T' U' n).2 :=
              (schutteSeq_mono T' U' hmn).2 _ hm
            have hαΓ : α ∈ (schutteSeq T' U' (n + 1)).1 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem]
            exact not_not.mpr (hα.1 ⟨n + 1, hαΓ⟩)
      | and α β =>
          have hszα : α.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hszβ : β.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hα := ih α hszα hlc.1
          have hβ := ih β hszβ hlc.2
          refine ⟨fun hΓ => ?_, fun hΔ => ?_⟩
          · rcases hΓ with ⟨m, hm⟩
            rcases exists_fair_step m 2 (encodeFormula (.and α β)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.and α β ∈ (schutteSeq T' U' n).1 :=
              (schutteSeq_mono T' U' hmn).1 _ hm
            have hstep : α ∈ (schutteSeq T' U' (n + 1)).1 ∧ β ∈ (schutteSeq T' U' (n + 1)).1 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem]
            exact ⟨hα.1 ⟨n + 1, hstep.1⟩, hβ.1 ⟨n + 1, hstep.2⟩⟩
          · rcases hΔ with ⟨m, hm⟩
            rcases exists_fair_step m 3 (encodeFormula (.and α β)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.and α β ∈ (schutteSeq T' U' n).2 :=
              (schutteSeq_mono T' U' hmn).2 _ hm
            have hstep : α ∈ (schutteSeq T' U' (n + 1)).2 ∨ β ∈ (schutteSeq T' U' (n + 1)).2 := by
              simp only [schutteSeq, schutteStep, htag, hk, decodeFormula_encodeFormula, hmem,
                ↓reduceIte, Nat.reduceEqDiff]
              split_ifs
              · exact Or.inl List.mem_cons_self
              · exact Or.inr List.mem_cons_self
            rintro ⟨ha, hb⟩
            rcases hstep with h1 | h2
            · exact hα.2 ⟨n + 1, h1⟩ ha
            · exact hβ.2 ⟨n + 1, h2⟩ hb
      | or α β =>
          have hszα : α.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hszβ : β.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hα := ih α hszα hlc.1
          have hβ := ih β hszβ hlc.2
          refine ⟨fun hΓ => ?_, fun hΔ => ?_⟩
          · rcases hΓ with ⟨m, hm⟩
            rcases exists_fair_step m 2 (encodeFormula (.or α β)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.or α β ∈ (schutteSeq T' U' n).1 :=
              (schutteSeq_mono T' U' hmn).1 _ hm
            have hstep : α ∈ (schutteSeq T' U' (n + 1)).1 ∨ β ∈ (schutteSeq T' U' (n + 1)).1 := by
              simp only [schutteSeq, schutteStep, htag, hk, decodeFormula_encodeFormula, hmem,
                ↓reduceIte, Nat.reduceEqDiff]
              split_ifs
              · exact Or.inl List.mem_cons_self
              · exact Or.inr List.mem_cons_self
            rcases hstep with h1 | h2
            · exact Or.inl (hα.1 ⟨n + 1, h1⟩)
            · exact Or.inr (hβ.1 ⟨n + 1, h2⟩)
          · rcases hΔ with ⟨m, hm⟩
            rcases exists_fair_step m 3 (encodeFormula (.or α β)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.or α β ∈ (schutteSeq T' U' n).2 :=
              (schutteSeq_mono T' U' hmn).2 _ hm
            have hstep : α ∈ (schutteSeq T' U' (n + 1)).2 ∧ β ∈ (schutteSeq T' U' (n + 1)).2 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem]
            rintro (ha | hb)
            · exact hα.2 ⟨n + 1, hstep.1⟩ ha
            · exact hβ.2 ⟨n + 1, hstep.2⟩ hb
      | imp α β =>
          have hszα : α.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hszβ : β.size ≤ s := by simp [FOLFormula.size] at hsz; omega
          have hα := ih α hszα hlc.1
          have hβ := ih β hszβ hlc.2
          refine ⟨fun hΓ => ?_, fun hΔ => ?_⟩
          · rcases hΓ with ⟨m, hm⟩
            rcases exists_fair_step m 2 (encodeFormula (.imp α β)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.imp α β ∈ (schutteSeq T' U' n).1 :=
              (schutteSeq_mono T' U' hmn).1 _ hm
            have hstep : α ∈ (schutteSeq T' U' (n + 1)).2 ∨ β ∈ (schutteSeq T' U' (n + 1)).1 := by
              simp only [schutteSeq, schutteStep, htag, hk, decodeFormula_encodeFormula, hmem,
                ↓reduceIte, Nat.reduceEqDiff]
              split_ifs
              · exact Or.inl List.mem_cons_self
              · exact Or.inr List.mem_cons_self
            intro ha
            rcases hstep with h1 | h2
            · exact False.elim (hα.2 ⟨n + 1, h1⟩ ha)
            · exact hβ.1 ⟨n + 1, h2⟩
          · rcases hΔ with ⟨m, hm⟩
            rcases exists_fair_step m 3 (encodeFormula (.imp α β)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.imp α β ∈ (schutteSeq T' U' n).2 :=
              (schutteSeq_mono T' U' hmn).2 _ hm
            have hstep : α ∈ (schutteSeq T' U' (n + 1)).1 ∧ β ∈ (schutteSeq T' U' (n + 1)).2 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem]
            intro himp
            exact hβ.2 ⟨n + 1, hstep.2⟩ (himp (hα.1 ⟨n + 1, hstep.1⟩))
      | all α =>
          have hszα : ∀ a, (openAt 0 a α).size ≤ s := fun a => by
            simp [FOLFormula.size] at hsz ⊢; omega
          refine ⟨fun hΓ => ?_, fun hΔ => ?_⟩
          · intro d
            rcases hΓ with ⟨m, hm⟩
            rcases exists_fair_step m 2 (encodeFormula (.all α)) d (by omega) with
              ⟨n, hmn, htag, hk, hp⟩
            have hmem : FOLFormula.all α ∈ (schutteSeq T' U' n).1 :=
              (schutteSeq_mono T' U' hmn).1 _ hm
            have hstep : openAt 0 d α ∈ (schutteSeq T' U' (n + 1)).1 := by
              simp [schutteSeq, schutteStep, htag, hk, hp, hmem]
            have hev := (ih (openAt 0 d α) (hszα d) (lcAt_openAt hlc)).1 ⟨n + 1, hstep⟩
            exact (eval_openAt_zero (M := M) (env := id) (a := d) hlc).mpr hev
          · rcases hΔ with ⟨m, hm⟩
            rcases exists_fair_step m 3 (encodeFormula (.all α)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.all α ∈ (schutteSeq T' U' n).2 :=
              (schutteSeq_mono T' U' hmn).2 _ hm
            let a := freshOddParam (schutteSeq T' U' n).1 (schutteSeq T' U' n).2
            have hstep : openAt 0 a α ∈ (schutteSeq T' U' (n + 1)).2 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem, a]
            intro hall
            have hna := (ih (openAt 0 a α) (hszα a) (lcAt_openAt hlc)).2 ⟨n + 1, hstep⟩
            exact hna ((eval_openAt_zero (M := M) (env := id) (a := a) hlc).mp (hall a))
      | ex α =>
          have hszα : ∀ a, (openAt 0 a α).size ≤ s := fun a => by
            simp [FOLFormula.size] at hsz ⊢; omega
          refine ⟨fun hΓ => ?_, fun hΔ => ?_⟩
          · rcases hΓ with ⟨m, hm⟩
            rcases exists_fair_step m 2 (encodeFormula (.ex α)) 0 (by omega) with
              ⟨n, hmn, htag, hk, _⟩
            have hmem : FOLFormula.ex α ∈ (schutteSeq T' U' n).1 :=
              (schutteSeq_mono T' U' hmn).1 _ hm
            let a := freshOddParam (schutteSeq T' U' n).1 (schutteSeq T' U' n).2
            have hstep : openAt 0 a α ∈ (schutteSeq T' U' (n + 1)).1 := by
              simp [schutteSeq, schutteStep, htag, hk, hmem, a]
            have hev := (ih (openAt 0 a α) (hszα a) (lcAt_openAt hlc)).1 ⟨n + 1, hstep⟩
            exact ⟨a, (eval_openAt_zero (M := M) (env := id) (a := a) hlc).mpr hev⟩
          · rintro ⟨d, hd⟩
            rcases hΔ with ⟨m, hm⟩
            rcases exists_fair_step m 3 (encodeFormula (.ex α)) d (by omega) with
              ⟨n, hmn, htag, hk, hp⟩
            have hmem : FOLFormula.ex α ∈ (schutteSeq T' U' n).2 :=
              (schutteSeq_mono T' U' hmn).2 _ hm
            have hstep : openAt 0 d α ∈ (schutteSeq T' U' (n + 1)).2 := by
              simp [schutteSeq, schutteStep, htag, hk, hp, hmem]
            have hna := (ih (openAt 0 d α) (hszα d) (lcAt_openAt hlc)).2 ⟨n + 1, hstep⟩
            exact hna ((eval_openAt_zero (M := M) (env := id) (a := d) hlc).mp hd)

/-- **Master Schütte–Tait Completeness & Compactness Theorem for Cut-Free `LK⁻`:**
If `T ⊨ U` for any sets `T, U` of locally closed first-order formulas, then there exist finite
lists `Γ ⊆ T` and `Δ ⊆ U` admitting a cut-free `LK⁻` derivation `LKCutFree Γ Δ`. -/
theorem fol_compactness_and_completeness {T U : Set FOLFormula}
    (hLCT : ∀ φ ∈ T, φ.LC) (hLCU : ∀ ψ ∈ U, ψ.LC)
    (hent : SemEntails T U) :
    ∃ (Γ Δ : List FOLFormula),
      (∀ φ ∈ Γ, φ ∈ T) ∧ (∀ ψ ∈ Δ, ψ ∈ U) ∧ Nonempty (LKCutFree Γ Δ) := by
  by_contra hno
  simp only [not_exists, not_and, not_nonempty_iff] at hno
  let T' : Set FOLFormula := { χ | ∃ φ ∈ T, shiftEven φ = χ }
  let U' : Set FOLFormula := { χ | ∃ ψ ∈ U, shiftEven ψ = χ }
  have hLCT' : ∀ χ ∈ T', χ.LC := by
    rintro χ ⟨φ, hφ, rfl⟩; exact lcAt_renameFVar (hLCT φ hφ)
  have hLCU' : ∀ χ ∈ U', χ.LC := by
    rintro χ ⟨ψ, hψ, rfl⟩; exact lcAt_renameFVar (hLCU ψ hψ)
  have hEvenT' : ∀ χ ∈ T', ∀ a ∈ χ.fvars, a % 2 = 0 := by
    rintro χ ⟨φ, _, rfl⟩ a ha
    rcases mem_fvars_renameFVar.mp ha with ⟨b, _, rfl⟩
    omega
  have hEvenU' : ∀ χ ∈ U', ∀ a ∈ χ.fvars, a % 2 = 0 := by
    rintro χ ⟨ψ, _, rfl⟩ a ha
    rcases mem_fvars_renameFVar.mp ha with ⟨b, _, rfl⟩
    omega
  have h0 : FinitelyUnprovable T' U' [] [] := by
    intro Γ' Δ' hΓ' hΔ'
    refine ⟨fun π => ?_⟩
    have π' : LKCutFree (Γ'.map (renameFVar (fun a => a / 2)))
        (Δ'.map (renameFVar (fun a => a / 2))) := lk_rename (fun a => a / 2) π
    have hΓsub : ∀ φ ∈ Γ'.map (renameFVar (fun a => a / 2)), φ ∈ T := by
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨χ, hχ, rfl⟩
      rcases hΓ' χ hχ with ⟨φ₀, hφ₀, rfl⟩
      rw [renameFVar_half_shiftEven]; exact hφ₀
    have hΔsub : ∀ ψ ∈ Δ'.map (renameFVar (fun a => a / 2)), ψ ∈ U := by
      intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      rcases hΔ' χ hχ with ⟨ψ₀, hψ₀, rfl⟩
      rw [renameFVar_half_shiftEven]; exact hψ₀
    exact (hno _ _ hΓsub hΔsub).false π'
  have htruth := schutte_truth_lemma T' U' hLCT' hLCU' hEvenT' hEvenU' h0
  let Γinf : Set FOLFormula := { φ | ∃ n, φ ∈ (schutteSeq T' U' n).1 }
  let M : FOLModel :=
    { Domain := Nat
      nonempty := ⟨0⟩
      interp := fun r ds => FOLFormula.atom r (ds.map Term.fvar) ∈ Γinf }
  have hsatT : ∀ φ ∈ T, eval M (fun a => 2 * a) [] φ := by
    intro φ hφ
    have hmem' : shiftEven φ ∈ T' := ⟨φ, hφ, rfl⟩
    rcases exists_fair_step 0 0 (encodeFormula (shiftEven φ)) 0 (by omega) with
      ⟨n, _, htag, hk, _⟩
    have hstep : shiftEven φ ∈ (schutteSeq T' U' (n + 1)).1 := by
      simp [schutteSeq, schutteStep, htag, hk, hmem']
    have hev := (htruth (shiftEven φ).size (shiftEven φ) (Nat.le_refl _)
      (hLCT' _ hmem')).1 ⟨n + 1, hstep⟩
    exact (eval_renameFVar M id [] (fun a => 2 * a) φ).mp hev
  rcases hent M (fun a => 2 * a) hsatT with ⟨ψ, hψ, hsatψ⟩
  have hmem' : shiftEven ψ ∈ U' := ⟨ψ, hψ, rfl⟩
  rcases exists_fair_step 0 1 (encodeFormula (shiftEven ψ)) 0 (by omega) with
    ⟨n, _, htag, hk, _⟩
  have hstep : shiftEven ψ ∈ (schutteSeq T' U' (n + 1)).2 := by
    simp [schutteSeq, schutteStep, htag, hk, hmem']
  have hnsat := (htruth (shiftEven ψ).size (shiftEven ψ) (Nat.le_refl _)
    (hLCU' _ hmem')).2 ⟨n + 1, hstep⟩
  exact hnsat ((eval_renameFVar M id [] (fun a => 2 * a) ψ).mpr hsatψ)

/-- **Cut-Free Completeness of First-Order `LK⁻`:** Every semantically valid finite locally closed
sequent `Γ ⊨ Δ` admits a cut-free `LK⁻` derivation. -/
theorem lkCutFree_complete {Γ Δ : List FOLFormula}
    (hLCΓ : ∀ φ ∈ Γ, φ.LC) (hLCΔ : ∀ ψ ∈ Δ, ψ.LC)
    (hval : ValidSeq Γ Δ) : Nonempty (LKCutFree Γ Δ) := by
  have hent : SemEntails { φ | φ ∈ Γ } { ψ | ψ ∈ Δ } := fun M env h => hval M env h
  rcases fol_compactness_and_completeness hLCΓ hLCΔ hent with ⟨Γ', Δ', hΓ', hΔ', ⟨π⟩⟩
  exact ⟨lk_weak hΓ' hΔ' π⟩

/-- **Semantic Gentzen Cut-Elimination (`LK` → `LK⁻`):** Every derivation in `LKWithCut` of a
locally closed sequent has an equivalent cut-free derivation in `LKCutFree`. -/
theorem gentzen_cut_elimination {Γ Δ : List FOLFormula}
    (hLCΓ : ∀ φ ∈ Γ, φ.LC) (hLCΔ : ∀ ψ ∈ Δ, ψ.LC)
    (π : LKWithCut Γ Δ) : Nonempty (LKCutFree Γ Δ) :=
  lkCutFree_complete hLCΓ hLCΔ (lkWithCut_sound π hLCΓ hLCΔ)

/-- **First-Order Compactness Theorem:** If a set `T` of locally closed formulas has no model,
then some finite list `Γ ⊆ T` has a cut-free refutation `LKCutFree Γ []` (and is unsatisfiable). -/
theorem fol_compactness {T : Set FOLFormula} (hLCT : ∀ φ ∈ T, φ.LC)
    (hunsat : ∀ (M : FOLModel) (env : Nat → M.Domain), ¬ ∀ φ ∈ T, eval M env [] φ) :
    ∃ (Γ : List FOLFormula), (∀ φ ∈ Γ, φ ∈ T) ∧ Nonempty (LKCutFree Γ []) := by
  have hent : SemEntails T ∅ := fun M env h => False.elim (hunsat M env h)
  rcases fol_compactness_and_completeness hLCT (fun _ h => False.elim h) hent with
    ⟨Γ, Δ, hΓ, hΔ, ⟨π⟩⟩
  have hΔnil : Δ = [] := by
    cases Δ with
    | nil => rfl
    | cons ψ _ => exact False.elim (hΔ ψ List.mem_cons_self)
  subst hΔnil
  exact ⟨Γ, hΓ, ⟨π⟩⟩

/-! ## Section 5: Re-Export of the Computable Propositional Sub-Calculus -/

export PNP.Craig57PropSequentCore (
  PropFormula
  propEval
  PropValidSeq
  propEval_congr
  PropLKCutFree
  propLKCutFree_sound
  listPropWeight
  findCompound
  findSplit
  findSharedVarAux
  propSearch
  propSearch_none_countermodel
  propSearch_complete
  filterBySide
  propMaeharaInterp
  propMaeharaInterp_size_le
  propListPosVocab
  propListNegVocab
  propListVocab
  propListSignedVocab
  propMaeharaInterp_spec
  propCraigInterp
  propCraigInterp_spec
)

end PNP.Craig57SequentAndCutFreeCore
