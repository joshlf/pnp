/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CW85SubtypingAndRecordsCore

/-!
# Bounded Quantification, Existential Types, and Type Soundness (Cardelli & Wegner 1985)

This module builds the dynamic semantics, static typing discipline, substitution and narrowing
metatheory, and complete **Progress & Preservation** type soundness proof for **Kernel `F_<:`**
with structural records and bounded existential types, continuing the formalization of Luca
Cardelli and Peter Wegner, *"On understanding types, data abstraction, and polymorphism"*,
*ACM Computing Surveys* **17**(4):471–523 (December 1985), `doi:10.1145/6041.6042`.

## Contents

1. **Term-Level Renaming & Substitution**: Parallel renaming and substitution of type variables
   inside terms (`renameTyInTerm`, `shiftTyInTerm`, `substTyInTerm`, `substTyInTerm0`) and of
   term variables inside terms (`renameTerm`, `shiftTerm`, `substTerm`, `substTerm0`), properly
   handling the simultaneous type-and-term binder of `unpack`.
2. **Call-by-Value Small-Step Semantics (`isVal`, `IsVal`, `Step`, `StepStar`, `Stuck`)**:
   - Deterministic CBV evaluation including arithmetic/Boolean primitives, function `β`, bounded
     type-application `β_T`, left-to-right record evaluation and field projection `projBeta`,
     and existential elimination `unpack (pack {W, v}) ↦ t₂[W/α, v/x]` (`unpackBeta`).
   - Computable CBV stepper `stepCBV?` and fuel-bounded evaluator `evalCBV` proved sound against
     `Step` and `StepStar` (`stepCBV?_sound`, `evalCBV_sound`) for kernel-checked execution
     traces, plus `isVal_no_step`.
3. **Typing Relation (`HasType Δ Γ t T`)**:
   - Explicitly typed Kernel `F_<:` rules with subsumption (`T-Sub`), structural record typing
     (`T-Record`, `T-Proj`), bounded abstraction/instantiation (`T-TLam`, `T-TApp`), existential
     packing (`T-Pack`), and existential unpacking (`T-Unpack`) enforcing the de Bruijn
     **scope-escape side condition** `shiftTy 1 0 R` (`α ∉ FTV(R)`).
4. **Weakening, Substitution, and Narrowing Lemmas**:
   - Term renaming & weakening (`hasType_renameTerm`, `hasType_shiftTerm1`), type renaming &
     weakening (`hasType_renameTy`, `hasType_shiftTy1`).
   - Parallel & single type substitution (`hasType_substTy`, `hasType_substTy0`).
   - **Narrowing Lemma (`hasType_narrow`)**: strengthening a type-variable bound `α <: Q` to
     `α <: P` (when `Sub Δ₂ P Q`) preserves all typing derivations.
   - Parallel & single term substitution (`hasType_substTerm`, `hasType_substTerm0`).
5. **Typing Inversion & Canonical Forms**:
   - Complete inversion lemmas for every term form across arbitrary chains of `T-Sub`.
   - Canonical Forms for closed values of `Nat`, `Bool`, function, record, bounded universal,
     and bounded existential types.
6. **Flagship Theorem 2 (Type Soundness — Progress & Preservation)**:
   - **`cw85_progress`**: Every closed well-typed term is a value or takes a `Step`.
   - **`cw85_preservation`** & **`cw85_preservation_star`**: One-step and multi-step subject
     reduction.
   - **`cw85_type_soundness`**: Well-typed closed programs never reach a `Stuck` state.

## Prior Art Credit

Bounded quantification, structural records, and existential data abstraction are due to
Cardelli & Wegner (1985, `doi:10.1145/6041.6042`) and Mitchell & Plotkin (1988); see also
Curien & Ghelli (1992), Pierce (1994), and Pierce (*Types and Programming Languages*, Chapters
24, 26, and 28). Mechanized `F_<:` type soundness proofs are classic benchmarks from the
POPLmark Challenge (Aydemir et al., 2005) and appear across Coq/Rocq, Isabelle/HOL, Twelf,
Agda, and Lean — including `leanprover/cslib`'s `Fsub/*` formalizations of bounded quantification
in Lean 4.
-/

namespace PNP.CW85BoundedQuantAndExistentialsCore

open PNP.CW85SubtypingAndRecordsCore

/-! ## Section 1: Term-Level Type and Term Renaming & Substitution -/

/-- Parallel type-variable renaming inside a term `t`. -/
def renameTyInTerm (r : Nat → Nat) : Term → Term
  | .var x          => .var x
  | .natLit n       => .natLit n
  | .boolLit b      => .boolLit b
  | .succ t         => .succ (renameTyInTerm r t)
  | .isZero t       => .isZero (renameTyInTerm r t)
  | .ifThen c t₁ t₂ => .ifThen (renameTyInTerm r c) (renameTyInTerm r t₁) (renameTyInTerm r t₂)
  | .lam S t        => .lam (renameTy r S) (renameTyInTerm r t)
  | .app t₁ t₂      => .app (renameTyInTerm r t₁) (renameTyInTerm r t₂)
  | .tlam U t       => .tlam (renameTy r U) (renameTyInTerm (upRen r) t)
  | .tapp t S       => .tapp (renameTyInTerm r t) (renameTy r S)
  | .recTerm es     =>
      let rec go : List (Label × Term) → List (Label × Term)
        | [] => []
        | (l, e) :: rest => (l, renameTyInTerm r e) :: go rest
      .recTerm (go es)
  | .proj t l       => .proj (renameTyInTerm r t) l
  | .pack S t E     => .pack (renameTy r S) (renameTyInTerm r t) (renameTy r E)
  | .unpack t₁ t₂   => .unpack (renameTyInTerm r t₁) (renameTyInTerm (upRen r) t₂)

/-- Equation lemma rewriting `renameTyInTerm r (.recTerm es)` to `mapFields`. -/
@[simp] theorem renameTyInTerm_recTerm (r : Nat → Nat) (es : List (Label × Term)) :
    renameTyInTerm r (.recTerm es) = .recTerm (mapFields (renameTyInTerm r) es) := by
  have hgo : ∀ gs, renameTyInTerm.go r gs = mapFields (renameTyInTerm r) gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, e⟩
        simp [renameTyInTerm.go, mapFields, ih]
  simp [renameTyInTerm, hgo]

/-- Shift all free type variables inside term `t` at or above cutoff `c` upward by `d`. -/
def shiftTyInTerm (d c : Nat) (t : Term) : Term :=
  renameTyInTerm (shiftRen d c) t

/-- Parallel type-variable substitution inside a term `t`. -/
def substTyInTerm (ξ : Nat → Ty) : Term → Term
  | .var x          => .var x
  | .natLit n       => .natLit n
  | .boolLit b      => .boolLit b
  | .succ t         => .succ (substTyInTerm ξ t)
  | .isZero t       => .isZero (substTyInTerm ξ t)
  | .ifThen c t₁ t₂ => .ifThen (substTyInTerm ξ c) (substTyInTerm ξ t₁) (substTyInTerm ξ t₂)
  | .lam S t        => .lam (substTy ξ S) (substTyInTerm ξ t)
  | .app t₁ t₂      => .app (substTyInTerm ξ t₁) (substTyInTerm ξ t₂)
  | .tlam U t       => .tlam (substTy ξ U) (substTyInTerm (upTySubst ξ) t)
  | .tapp t S       => .tapp (substTyInTerm ξ t) (substTy ξ S)
  | .recTerm es     =>
      let rec go : List (Label × Term) → List (Label × Term)
        | [] => []
        | (l, e) :: rest => (l, substTyInTerm ξ e) :: go rest
      .recTerm (go es)
  | .proj t l       => .proj (substTyInTerm ξ t) l
  | .pack S t E     => .pack (substTy ξ S) (substTyInTerm ξ t) (substTy ξ E)
  | .unpack t₁ t₂   => .unpack (substTyInTerm ξ t₁) (substTyInTerm (upTySubst ξ) t₂)

/-- Equation lemma rewriting `substTyInTerm ξ (.recTerm es)` to `mapFields`. -/
@[simp] theorem substTyInTerm_recTerm (ξ : Nat → Ty) (es : List (Label × Term)) :
    substTyInTerm ξ (.recTerm es) = .recTerm (mapFields (substTyInTerm ξ) es) := by
  have hgo : ∀ gs, substTyInTerm.go ξ gs = mapFields (substTyInTerm ξ) gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, e⟩
        simp [substTyInTerm.go, mapFields, ih]
  simp [substTyInTerm, hgo]

/-- Single-variable type substitution `t[S/0]` inside term `t`. -/
def substTyInTerm0 (S : Ty) (t : Term) : Term :=
  substTyInTerm (consEnv S Ty.tvar) t

/-- Identity type substitution `Ty.tvar` leaves every term unchanged. -/
theorem substTyInTerm_id (t : Term) : substTyInTerm Ty.tvar t = t := by
  match t with
  | .var _ | .natLit _ | .boolLit _ => rfl
  | .succ a => simp [substTyInTerm, substTyInTerm_id a]
  | .isZero a => simp [substTyInTerm, substTyInTerm_id a]
  | .ifThen c a b =>
      simp [substTyInTerm, substTyInTerm_id c, substTyInTerm_id a, substTyInTerm_id b]
  | .lam S a => simp [substTyInTerm, substTy_id, substTyInTerm_id a]
  | .app a b => simp [substTyInTerm, substTyInTerm_id a, substTyInTerm_id b]
  | .tlam U a => simp [substTyInTerm, substTy_id, upTySubst_id, substTyInTerm_id a]
  | .tapp a S => simp [substTyInTerm, substTy_id, substTyInTerm_id a]
  | .recTerm es =>
      simp only [substTyInTerm_recTerm, Term.recTerm.injEq]
      have hrec : ∀ (gs : List (Label × Term)),
          (∀ p ∈ gs, substTyInTerm Ty.tvar p.2 = p.2) →
          mapFields (substTyInTerm Ty.tvar) gs = gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, e⟩
            simp only [mapFields, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, e) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec es (fun p _ => substTyInTerm_id p.2)
  | .proj a _ => simp [substTyInTerm, substTyInTerm_id a]
  | .pack S a E => simp [substTyInTerm, substTy_id, substTyInTerm_id a]
  | .unpack a b => simp [substTyInTerm, upTySubst_id, substTyInTerm_id a, substTyInTerm_id b]
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Parallel term-variable renaming inside a term `t`. -/
def renameTerm (r : Nat → Nat) : Term → Term
  | .var x          => .var (r x)
  | .natLit n       => .natLit n
  | .boolLit b      => .boolLit b
  | .succ t         => .succ (renameTerm r t)
  | .isZero t       => .isZero (renameTerm r t)
  | .ifThen c t₁ t₂ => .ifThen (renameTerm r c) (renameTerm r t₁) (renameTerm r t₂)
  | .lam S t        => .lam S (renameTerm (upRen r) t)
  | .app t₁ t₂      => .app (renameTerm r t₁) (renameTerm r t₂)
  | .tlam U t       => .tlam U (renameTerm r t)
  | .tapp t S       => .tapp (renameTerm r t) S
  | .recTerm es     =>
      let rec go : List (Label × Term) → List (Label × Term)
        | [] => []
        | (l, e) :: rest => (l, renameTerm r e) :: go rest
      .recTerm (go es)
  | .proj t l       => .proj (renameTerm r t) l
  | .pack S t E     => .pack S (renameTerm r t) E
  | .unpack t₁ t₂   => .unpack (renameTerm r t₁) (renameTerm (upRen r) t₂)

/-- Equation lemma rewriting `renameTerm r (.recTerm es)` to `mapFields`. -/
@[simp] theorem renameTerm_recTerm (r : Nat → Nat) (es : List (Label × Term)) :
    renameTerm r (.recTerm es) = .recTerm (mapFields (renameTerm r) es) := by
  have hgo : ∀ gs, renameTerm.go r gs = mapFields (renameTerm r) gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, e⟩
        simp [renameTerm.go, mapFields, ih]
  simp [renameTerm, hgo]

/-- Shift all free term variables at or above cutoff `c` upward by `d`. -/
def shiftTerm (d c : Nat) (t : Term) : Term :=
  renameTerm (shiftRen d c) t

/-- Lift a parallel term substitution `σ` under one term binder (`λ` / `unpack`). -/
def upTermSubst (σ : Nat → Term) : Nat → Term
  | 0     => .var 0
  | n + 1 => shiftTerm 1 0 (σ n)

/-- Lift a parallel term substitution `σ` under one type binder (`Λ` / `unpack`) by shifting all
free type variables in each substituted term upward by `1`. -/
def upTyInTermSubst (σ : Nat → Term) : Nat → Term :=
  fun n => shiftTyInTerm 1 0 (σ n)

/-- Parallel term-variable substitution on `Term`. -/
def substTerm (σ : Nat → Term) : Term → Term
  | .var x          => σ x
  | .natLit n       => .natLit n
  | .boolLit b      => .boolLit b
  | .succ t         => .succ (substTerm σ t)
  | .isZero t       => .isZero (substTerm σ t)
  | .ifThen c t₁ t₂ => .ifThen (substTerm σ c) (substTerm σ t₁) (substTerm σ t₂)
  | .lam S t        => .lam S (substTerm (upTermSubst σ) t)
  | .app t₁ t₂      => .app (substTerm σ t₁) (substTerm σ t₂)
  | .tlam U t       => .tlam U (substTerm (upTyInTermSubst σ) t)
  | .tapp t S       => .tapp (substTerm σ t) S
  | .recTerm es     =>
      let rec go : List (Label × Term) → List (Label × Term)
        | [] => []
        | (l, e) :: rest => (l, substTerm σ e) :: go rest
      .recTerm (go es)
  | .proj t l       => .proj (substTerm σ t) l
  | .pack S t E     => .pack S (substTerm σ t) E
  | .unpack t₁ t₂   => .unpack (substTerm σ t₁) (substTerm (upTermSubst (upTyInTermSubst σ)) t₂)

/-- Equation lemma rewriting `substTerm σ (.recTerm es)` to `mapFields`. -/
@[simp] theorem substTerm_recTerm (σ : Nat → Term) (es : List (Label × Term)) :
    substTerm σ (.recTerm es) = .recTerm (mapFields (substTerm σ) es) := by
  have hgo : ∀ gs, substTerm.go σ gs = mapFields (substTerm σ) gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, e⟩
        simp [substTerm.go, mapFields, ih]
  simp [substTerm, hgo]

/-- Single-variable term substitution `t[s/0]` replacing `var 0` by `s` and decrementing higher
term variables. -/
def substTerm0 (s t : Term) : Term :=
  substTerm (consEnv s Term.var) t

/-- Parallel type renaming distributes over `substTy0`. -/
theorem renameTy_substTy0 (r : Nat → Nat) (S T : Ty) :
    renameTy r (substTy0 S T) = substTy0 (renameTy r S) (renameTy (upRen r) T) := by
  simp only [substTy0, renameTy_substTy, substTy_renameTy]
  apply substTy_ext
  intro n
  cases n <;> rfl

/-- `mapFields` preserves field labels (`Prod.fst`). -/
theorem mapFields_fst {α β : Type} (f : α → β) (fs : List (Label × α)) :
    (mapFields f fs).map Prod.fst = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, x⟩
      simp [mapFields, ih]

/-- Indexing `mapFields f fs` commutes with `Option.map f` on field payloads (`Prod.snd`). -/
theorem mapFields_getElem?_snd {α β : Type} (f : α → β) (fs : List (Label × α)) (i : Nat) :
    ((mapFields f fs)[i]?).map Prod.snd = ((fs[i]?).map Prod.snd).map f := by
  induction fs generalizing i with
  | nil => simp [mapFields]
  | cons p rest ih =>
      rcases p with ⟨l, x⟩
      cases i with
      | zero => rfl
      | succ k => simpa [mapFields] using ih k

/-! ## Section 2: Call-by-Value Small-Step Semantics (`isVal`, `Step`, `StepStar`, `evalCBV`) -/

/-- Computable Boolean value predicate for call-by-value Kernel `F_<:` with records and
existential packages. -/
def isVal : Term → Bool
  | .natLit _     => true
  | .boolLit _    => true
  | .lam _ _      => true
  | .tlam _ _     => true
  | .recTerm es   =>
      let rec go : List (Label × Term) → Bool
        | [] => true
        | (_, e) :: rest => isVal e && go rest
      go es
  | .pack _ v _   => isVal v
  | _             => false

/-- Propositional value predicate `IsVal t := isVal t = true`. -/
abbrev IsVal (t : Term) : Prop := isVal t = true

/-- Characterization of `IsVal (.recTerm es)` in terms of pointwise field values. -/
theorem isVal_recTerm_iff (es : List (Label × Term)) :
    IsVal (.recTerm es) ↔ ∀ p ∈ es, IsVal p.2 := by
  have hgo : ∀ gs, isVal.go gs = true ↔ ∀ p ∈ gs, IsVal p.2 := by
    intro gs
    induction gs with
    | nil => simp [isVal.go]
    | cons p rest ih =>
        rcases p with ⟨l, e⟩
        simp only [isVal.go, Bool.and_eq_true, ih]
        constructor
        · intro ⟨he, hrest⟩ q hq
          cases hq with
          | head => exact he
          | tail _ hmem => exact hrest q hmem
        · intro hall
          exact ⟨hall (l, e) (List.Mem.head rest), fun q hq => hall q (List.Mem.tail _ hq)⟩
  simpa [IsVal, isVal] using hgo es

/-- Call-by-value small-step operational semantics `Step t t'` for Kernel `F_<:` with structural
records, arithmetic/Boolean primitives, and bounded existential packages. -/
inductive Step : Term → Term → Prop where
  | succCong {t t' : Term} :
      Step t t' → Step (.succ t) (.succ t')
  | succLit {n : Nat} :
      Step (.succ (.natLit n)) (.natLit (n + 1))
  | isZeroCong {t t' : Term} :
      Step t t' → Step (.isZero t) (.isZero t')
  | isZeroLit {n : Nat} :
      Step (.isZero (.natLit n)) (.boolLit (n == 0))
  | ifCong {c c' t₁ t₂ : Term} :
      Step c c' → Step (.ifThen c t₁ t₂) (.ifThen c' t₁ t₂)
  | ifTrue {t₁ t₂ : Term} :
      Step (.ifThen (.boolLit true) t₁ t₂) t₁
  | ifFalse {t₁ t₂ : Term} :
      Step (.ifThen (.boolLit false) t₁ t₂) t₂
  | appLeft {t₁ t₁' t₂ : Term} :
      Step t₁ t₁' → Step (.app t₁ t₂) (.app t₁' t₂)
  | appRight {v₁ t₂ t₂' : Term} :
      IsVal v₁ → Step t₂ t₂' → Step (.app v₁ t₂) (.app v₁ t₂')
  | appBeta {S : Ty} {t v : Term} :
      IsVal v → Step (.app (.lam S t) v) (substTerm0 v t)
  | tappCong {t t' : Term} {S : Ty} :
      Step t t' → Step (.tapp t S) (.tapp t' S)
  | tappBeta {U S : Ty} {t : Term} :
      Step (.tapp (.tlam U t) S) (substTyInTerm0 S t)
  | recStep {pre post : List (Label × Term)} {l : Label} {e e' : Term} :
      (∀ p ∈ pre, IsVal p.2) → Step e e' →
      Step (.recTerm (pre ++ (l, e) :: post)) (.recTerm (pre ++ (l, e') :: post))
  | projCong {t t' : Term} {l : Label} :
      Step t t' → Step (.proj t l) (.proj t' l)
  | projBeta {es : List (Label × Term)} {l : Label} {v : Term} :
      IsVal (.recTerm es) → lookupTerm es l = some v → Step (.proj (.recTerm es) l) v
  | packCong {S E : Ty} {t t' : Term} :
      Step t t' → Step (.pack S t E) (.pack S t' E)
  | unpackCong {t₁ t₁' t₂ : Term} :
      Step t₁ t₁' → Step (.unpack t₁ t₂) (.unpack t₁' t₂)
  | unpackBeta {W E : Ty} {v t₂ : Term} :
      IsVal v → Step (.unpack (.pack W v E) t₂) (substTerm0 v (substTyInTerm0 W t₂))

/-- Multi-step reflexive-transitive closure `StepStar` of `Step`. -/
inductive StepStar : Term → Term → Prop where
  | refl (t : Term) : StepStar t t
  | step {t₁ t₂ t₃ : Term} : Step t₁ t₂ → StepStar t₂ t₃ → StepStar t₁ t₃

/-- Single step embeds into `StepStar`. -/
theorem stepStar_single {t₁ t₂ : Term} (h : Step t₁ t₂) : StepStar t₁ t₂ :=
  StepStar.step h (StepStar.refl t₂)

/-- Transitivity of `StepStar`. -/
theorem stepStar_trans {t₁ t₂ t₃ : Term} (h₁ : StepStar t₁ t₂) (h₂ : StepStar t₂ t₃) :
    StepStar t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact StepStar.step hs (ih h₂)

/-- A term is `Stuck` if it is neither a value nor able to take a small step. -/
def Stuck (t : Term) : Prop :=
  ¬ IsVal t ∧ ¬ ∃ t', Step t t'

/-- Values never take a small step. -/
theorem isVal_no_step {v t' : Term} (hv : IsVal v) (hs : Step v t') : False := by
  induction hs with
  | @recStep pre post l e e' _ _ ih =>
      have hall := (isVal_recTerm_iff (pre ++ (l, e) :: post)).mp hv
      have he : IsVal e := hall (l, e) (List.mem_append_right pre (List.Mem.head post))
      exact ih he
  | packCong _ ih =>
      exact ih hv
  | succCong _ | succLit | isZeroCong _ | isZeroLit | ifCong _ | ifTrue | ifFalse
  | appLeft _ | appRight _ _ | appBeta _ | tappCong _ | tappBeta | projCong _ | projBeta _ _
  | unpackCong _ | unpackBeta _ =>
      simp [IsVal, isVal] at hv

/-- Computable single-step CBV evaluator for kernel-verified concrete execution traces. -/
def stepCBV? : Term → Option Term
  | .succ t =>
      if isVal t then
        match t with
        | .natLit n => some (.natLit (n + 1))
        | _ => none
      else
        (stepCBV? t).map Term.succ
  | .isZero t =>
      if isVal t then
        match t with
        | .natLit n => some (.boolLit (n == 0))
        | _ => none
      else
        (stepCBV? t).map Term.isZero
  | .ifThen c t₁ t₂ =>
      if isVal c then
        match c with
        | .boolLit true => some t₁
        | .boolLit false => some t₂
        | _ => none
      else
        (stepCBV? c).map (fun c' => .ifThen c' t₁ t₂)
  | .app t₁ t₂ =>
      if isVal t₁ then
        if isVal t₂ then
          match t₁ with
          | .lam _ body => some (substTerm0 t₂ body)
          | _ => none
        else
          (stepCBV? t₂).map (Term.app t₁)
      else
        (stepCBV? t₁).map (fun t₁' => .app t₁' t₂)
  | .tapp t S =>
      if isVal t then
        match t with
        | .tlam _ body => some (substTyInTerm0 S body)
        | _ => none
      else
        (stepCBV? t).map (fun t' => .tapp t' S)
  | .recTerm es =>
      let rec go : List (Label × Term) → Option (List (Label × Term))
        | [] => none
        | (l, e) :: rest =>
            if isVal e then
              (go rest).map (fun rest' => (l, e) :: rest')
            else
              (stepCBV? e).map (fun e' => (l, e') :: rest)
      (go es).map Term.recTerm
  | .proj t l =>
      if isVal t then
        match t with
        | .recTerm es => lookupTerm es l
        | _ => none
      else
        (stepCBV? t).map (fun t' => .proj t' l)
  | .pack S t E =>
      if isVal t then none
      else (stepCBV? t).map (fun t' => .pack S t' E)
  | .unpack t₁ t₂ =>
      if isVal t₁ then
        match t₁ with
        | .pack W v _ => some (substTerm0 v (substTyInTerm0 W t₂))
        | _ => none
      else
        (stepCBV? t₁).map (fun t₁' => .unpack t₁' t₂)
  | _ => none

/-- Fuel-bounded computable CBV evaluator iterating `stepCBV?` until a normal form is reached or
fuel expires. -/
def evalCBV : Nat → Term → Term
  | 0, t => t
  | fuel + 1, t =>
      match stepCBV? t with
      | some t' => evalCBV fuel t'
      | none => t

/-- Soundness of `stepCBV?`: every computed step corresponds to a valid `Step` derivation. -/
theorem stepCBV?_sound (t t' : Term) (h : stepCBV? t = some t') : Step t t' := by
  match t with
  | .var _ | .natLit _ | .boolLit _ | .lam _ _ | .tlam _ _ =>
      simp [stepCBV?] at h
  | .succ a =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp only [ha, ↓reduceIte] at h
        cases a with
        | natLit n =>
            simp only [Option.some.injEq] at h
            subst h
            exact Step.succLit
        | _ => simp at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.succCong (stepCBV?_sound a a' hs)
  | .isZero a =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp only [ha, ↓reduceIte] at h
        cases a with
        | natLit n =>
            simp only [Option.some.injEq] at h
            subst h
            exact Step.isZeroLit
        | _ => simp at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.isZeroCong (stepCBV?_sound a a' hs)
  | .ifThen c a b =>
      simp only [stepCBV?] at h
      by_cases hc : isVal c = true
      · simp only [hc, ↓reduceIte] at h
        cases c with
        | boolLit bv =>
            cases bv with
            | true =>
                simp only [Option.some.injEq] at h
                subst h
                exact Step.ifTrue
            | false =>
                simp only [Option.some.injEq] at h
                subst h
                exact Step.ifFalse
        | _ => simp at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? c with
        | none => rw [hs] at h; cases h
        | some c' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.ifCong (stepCBV?_sound c c' hs)
  | .app a b =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp only [ha, ↓reduceIte] at h
        by_cases hb : isVal b = true
        · simp only [hb, ↓reduceIte] at h
          cases a with
          | lam S body =>
              simp only [Option.some.injEq] at h
              subst h
              exact Step.appBeta hb
          | _ => simp at h
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          cases hs : stepCBV? b with
          | none => rw [hs] at h; cases h
          | some b' =>
              rw [hs] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              exact Step.appRight ha (stepCBV?_sound b b' hs)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.appLeft (stepCBV?_sound a a' hs)
  | .tapp a S =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp only [ha, ↓reduceIte] at h
        cases a with
        | tlam U body =>
            simp only [Option.some.injEq] at h
            subst h
            exact Step.tappBeta
        | _ => simp at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.tappCong (stepCBV?_sound a a' hs)
  | .recTerm es =>
      simp only [stepCBV?] at h
      cases hgo : stepCBV?.go es with
      | none => rw [hgo] at h; cases h
      | some es' =>
          rw [hgo] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have hrec : ∀ (gs gs' : List (Label × Term)),
              (∀ p ∈ gs, ∀ e', stepCBV? p.2 = some e' → Step p.2 e') →
              stepCBV?.go gs = some gs' →
              ∃ pre l e e' post,
                gs = pre ++ (l, e) :: post ∧
                gs' = pre ++ (l, e') :: post ∧
                (∀ p ∈ pre, IsVal p.2) ∧
                Step e e' := by
            intro gs
            induction gs with
            | nil => intro _ _ h0; simp [stepCBV?.go] at h0
            | cons p rest ih =>
                intro gs' hsub h0
                rcases p with ⟨l, e⟩
                simp only [stepCBV?.go] at h0
                by_cases he : isVal e = true
                · simp only [he, ↓reduceIte] at h0
                  cases hr : stepCBV?.go rest with
                  | none => rw [hr] at h0; cases h0
                  | some rest' =>
                      rw [hr] at h0
                      simp only [Option.map_some, Option.some.injEq] at h0
                      subst h0
                      obtain ⟨pre, l', e₀, e₀', post, h1, h2, hval, hstep⟩ :=
                        ih rest' (fun q hq => hsub q (List.Mem.tail _ hq)) hr
                      refine ⟨(l, e) :: pre, l', e₀, e₀', post, by simp [h1], by simp [h2], ?_, hstep⟩
                      intro q hq
                      cases hq with
                      | head => exact he
                      | tail _ hm => exact hval q hm
                · simp only [he, Bool.false_eq_true, ↓reduceIte] at h0
                  cases hs : stepCBV? e with
                  | none => rw [hs] at h0; cases h0
                  | some e' =>
                      rw [hs] at h0
                      simp only [Option.map_some, Option.some.injEq] at h0
                      subst h0
                      exact ⟨[], l, e, e', rest, rfl, rfl, (fun _ hm => by cases hm),
                        hsub (l, e) (List.Mem.head rest) e' hs⟩
          obtain ⟨pre, l, e, e', post, h1, h2, hval, hstep⟩ :=
            hrec es es' (fun p _ e' hs => stepCBV?_sound p.2 e' hs) hgo
          rw [h1, h2]
          exact Step.recStep hval hstep
  | .proj a l =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp only [ha, ↓reduceIte] at h
        cases a with
        | recTerm es => exact Step.projBeta ha h
        | _ => simp at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.projCong (stepCBV?_sound a a' hs)
  | .pack S a E =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp [ha] at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.packCong (stepCBV?_sound a a' hs)
  | .unpack a b =>
      simp only [stepCBV?] at h
      by_cases ha : isVal a = true
      · simp only [ha, ↓reduceIte] at h
        cases a with
        | pack W v E =>
            simp only [Option.some.injEq] at h
            subst h
            exact Step.unpackBeta ha
        | _ => simp at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepCBV? a with
        | none => rw [hs] at h; cases h
        | some a' =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact Step.unpackCong (stepCBV?_sound a a' hs)
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Soundness of `evalCBV`: `evalCBV fuel t` is always reachable from `t` via `StepStar`. -/
theorem evalCBV_sound (fuel : Nat) (t : Term) : StepStar t (evalCBV fuel t) := by
  induction fuel generalizing t with
  | zero => exact StepStar.refl t
  | succ k ih =>
      simp only [evalCBV]
      cases hs : stepCBV? t with
      | none => exact StepStar.refl t
      | some t' => exact StepStar.step (stepCBV?_sound t t' hs) (ih t')

/-! ## Section 3: Kernel `F_<:` Typing Relation (`HasType Δ Γ t T`) -/

/-- Term-variable typing context `Γ = [T₀, T₁, ...]`. -/
abbrev TermCtx := List Ty

/-- **Typing Relation (`HasType Δ Γ t T`)** for Kernel `F_<:` with structural records,
arithmetic/Boolean primitives, subsumption (`T-Sub`), and bounded existential types with the
de Bruijn **scope-escape side condition** (`shiftTy 1 0 R`, encoding `α ∉ FTV(R)`) on `unpack`. -/
inductive HasType : TyCtx → TermCtx → Term → Ty → Prop where
  | var {Δ : TyCtx} {Γ : TermCtx} {x : Nat} {T : Ty} :
      Γ[x]? = some T → HasType Δ Γ (.var x) T
  | natLit {Δ : TyCtx} {Γ : TermCtx} {n : Nat} :
      HasType Δ Γ (.natLit n) .nat
  | boolLit {Δ : TyCtx} {Γ : TermCtx} {b : Bool} :
      HasType Δ Γ (.boolLit b) .bool
  | succ {Δ : TyCtx} {Γ : TermCtx} {t : Term} :
      HasType Δ Γ t .nat → HasType Δ Γ (.succ t) .nat
  | isZero {Δ : TyCtx} {Γ : TermCtx} {t : Term} :
      HasType Δ Γ t .nat → HasType Δ Γ (.isZero t) .bool
  | ifThen {Δ : TyCtx} {Γ : TermCtx} {c t₁ t₂ : Term} {T : Ty} :
      HasType Δ Γ c .bool → HasType Δ Γ t₁ T → HasType Δ Γ t₂ T →
      HasType Δ Γ (.ifThen c t₁ t₂) T
  | lam {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t : Term} :
      HasType Δ (S :: Γ) t T → HasType Δ Γ (.lam S t) (.arr S T)
  | app {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t₁ t₂ : Term} :
      HasType Δ Γ t₁ (.arr S T) → HasType Δ Γ t₂ S → HasType Δ Γ (.app t₁ t₂) T
  | tlam {Δ : TyCtx} {Γ : TermCtx} {U T : Ty} {t : Term} :
      HasType (U :: Δ) (Γ.map (shiftTy 1 0)) t T →
      HasType Δ Γ (.tlam U t) (.allBound U T)
  | tapp {Δ : TyCtx} {Γ : TermCtx} {U S T : Ty} {t : Term} :
      HasType Δ Γ t (.allBound U T) → Sub Δ S U →
      HasType Δ Γ (.tapp t S) (substTy0 S T)
  | recTerm {Δ : TyCtx} {Γ : TermCtx} {es : List (Label × Term)} {fs : List (Label × Ty)} :
      es.map Prod.fst = fs.map Prod.fst →
      (∀ (i : Nat) (e : Term) (T : Ty),
        (es[i]?).map Prod.snd = some e → (fs[i]?).map Prod.snd = some T → HasType Δ Γ e T) →
      HasType Δ Γ (.recTerm es) (.record fs)
  | proj {Δ : TyCtx} {Γ : TermCtx} {t : Term} {fs : List (Label × Ty)} {l : Label} {T : Ty} :
      HasType Δ Γ t (.record fs) → lookupTy fs l = some T →
      HasType Δ Γ (.proj t l) T
  | pack {Δ : TyCtx} {Γ : TermCtx} {W U B : Ty} {t : Term} :
      Sub Δ W U → HasType Δ Γ t (substTy0 W B) →
      HasType Δ Γ (.pack W t (.existsBound U B)) (.existsBound U B)
  | unpack {Δ : TyCtx} {Γ : TermCtx} {U B R : Ty} {t₁ t₂ : Term} :
      HasType Δ Γ t₁ (.existsBound U B) →
      HasType (U :: Δ) (B :: Γ.map (shiftTy 1 0)) t₂ (shiftTy 1 0 R) →
      HasType Δ Γ (.unpack t₁ t₂) R
  | sub {Δ : TyCtx} {Γ : TermCtx} {t : Term} {S T : Ty} :
      HasType Δ Γ t S → Sub Δ S T → HasType Δ Γ t T

/-- Lockstep lookup lemma for matching-label record term and type lists: if `es` and `fs` have
identical labels and `lookupTy fs l = some T`, then there is an index `i` and term `e` matching
both `lookupTerm es l = some e` and the `i`-th entries of `es` and `fs`. -/
theorem record_lookup_sync {es : List (Label × Term)} {fs : List (Label × Ty)}
    (hlbls : es.map Prod.fst = fs.map Prod.fst) {l : Label} {T : Ty}
    (hlook : lookupTy fs l = some T) :
    ∃ (i : Nat) (e : Term), (es[i]?).map Prod.snd = some e ∧ (fs[i]?).map Prod.snd = some T ∧
      lookupTerm es l = some e := by
  induction es generalizing fs with
  | nil =>
      cases fs with
      | nil => simp [lookupTy] at hlook
      | cons _ _ => simp at hlbls
  | cons pe erest ih =>
      cases fs with
      | nil => simp at hlbls
      | cons pf frest =>
          rcases pe with ⟨le, e⟩
          rcases pf with ⟨lf, T₀⟩
          simp only [List.map_cons, List.cons.injEq] at hlbls
          rcases hlbls with ⟨hl, hrest⟩
          subst hl
          simp only [lookupTy] at hlook
          by_cases hkl : (le == l) = true
          · simp only [hkl, ↓reduceIte, Option.some.injEq] at hlook
            subst hlook
            exact ⟨0, e, rfl, rfl, by simp [lookupTerm, hkl]⟩
          · simp only [hkl, Bool.false_eq_true, ↓reduceIte] at hlook
            obtain ⟨i, e', he', hf', hlt⟩ := ih hrest hlook
            exact ⟨i + 1, e', he', hf', by simp [lookupTerm, hkl, hlt]⟩

/-! ## Section 4: Weakening, Type & Term Substitution, and Narrowing (`hasType_narrow`) -/

/-- Term-variable renaming preserves typing derivations. -/
theorem hasType_renameTerm {Δ : TyCtx} {Γ Γ' : TermCtx} {r : Nat → Nat} {t : Term} {T : Ty}
    (hr : ∀ x S, Γ[x]? = some S → Γ'[r x]? = some S) (h : HasType Δ Γ t T) :
    HasType Δ Γ' (renameTerm r t) T := by
  induction h generalizing Γ' r with
  | var hget => exact HasType.var (hr _ _ hget)
  | natLit => exact HasType.natLit
  | boolLit => exact HasType.boolLit
  | succ _ ih => exact HasType.succ (ih hr)
  | isZero _ ih => exact HasType.isZero (ih hr)
  | ifThen _ _ _ ihc ih₁ ih₂ => exact HasType.ifThen (ihc hr) (ih₁ hr) (ih₂ hr)
  | lam _ ih =>
      apply HasType.lam
      apply ih
      intro x S hget
      cases x with
      | zero => exact hget
      | succ k => exact hr k S hget
  | app _ _ ih₁ ih₂ => exact HasType.app (ih₁ hr) (ih₂ hr)
  | @tlam _ Γ₀ _ _ _ _ ih =>
      apply HasType.tlam
      apply ih
      intro x S hget
      rw [List.getElem?_map] at hget ⊢
      cases hx : Γ₀[x]? with
      | none => rw [hx] at hget; cases hget
      | some S₀ =>
          rw [hx] at hget
          rw [hr x S₀ hx]
          exact hget
  | tapp _ hsub ih => exact HasType.tapp (ih hr) hsub
  | @recTerm _ _ es₀ _ hlbls _ ih =>
      simp only [renameTerm_recTerm]
      apply HasType.recTerm (by rw [mapFields_fst]; exact hlbls)
      intro i e' T' he' hT'
      rw [mapFields_getElem?_snd] at he'
      cases hget : (es₀[i]?).map Prod.snd with
      | none => rw [hget] at he'; cases he'
      | some e₀ =>
          rw [hget] at he'
          simp only [Option.map_some, Option.some.injEq] at he'
          subst he'
          exact ih i e₀ T' hget hT' hr
  | proj _ hlook ih => exact HasType.proj (ih hr) hlook
  | pack hsub _ ih => exact HasType.pack hsub (ih hr)
  | @unpack _ Γ₀ _ _ _ _ _ _ _ ih₁ ih₂ =>
      apply HasType.unpack (ih₁ hr)
      apply ih₂
      intro x S hget
      cases x with
      | zero => exact hget
      | succ k =>
          simp only [List.getElem?_cons_succ, List.getElem?_map, upRen] at hget ⊢
          cases hk : Γ₀[k]? with
          | none => rw [hk] at hget; cases hget
          | some S₀ =>
              rw [hk] at hget
              rw [hr k S₀ hk]
              exact hget
  | sub _ hsub ih => exact HasType.sub (ih hr) hsub

/-- One-step term-context weakening (`shiftTerm 1 0`). -/
theorem hasType_shiftTerm1 {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t : Term}
    (h : HasType Δ Γ t T) : HasType Δ (S :: Γ) (shiftTerm 1 0 t) T := by
  apply hasType_renameTerm _ h
  intro x U hget
  simpa [shiftRen] using hget

/-- Helper: mapping `renameTy (upRen r) ∘ shiftTy 1 0` over a term context commutes with
`shiftTy 1 0 ∘ renameTy r`. -/
private theorem map_renameTy_up_shiftTy1 (r : Nat → Nat) (Γ : TermCtx) :
    (Γ.map (shiftTy 1 0)).map (renameTy (upRen r)) = (Γ.map (renameTy r)).map (shiftTy 1 0) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro T _
  exact renameTy_up_shiftTy1 r T

/-- Helper: mapping `substTy (upTySubst ξ) ∘ shiftTy 1 0` over a term context commutes with
`shiftTy 1 0 ∘ substTy ξ`. -/
private theorem map_substTy_up_shiftTy1 (ξ : Nat → Ty) (Γ : TermCtx) :
    (Γ.map (shiftTy 1 0)).map (substTy (upTySubst ξ)) = (Γ.map (substTy ξ)).map (shiftTy 1 0) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro T _
  exact substTy_up_shiftTy1 ξ T

/-- Type-variable renaming preserves typing derivations. -/
theorem hasType_renameTy {Δ Δ' : TyCtx} {Γ : TermCtx} {r : Nat → Nat} {t : Term} {T : Ty}
    (hr : RenBoundEq Δ Δ' r) (h : HasType Δ Γ t T) :
    HasType Δ' (Γ.map (renameTy r)) (renameTyInTerm r t) (renameTy r T) := by
  induction h generalizing Δ' r with
  | var hget => exact HasType.var (by rw [List.getElem?_map, hget]; rfl)
  | natLit => exact HasType.natLit
  | boolLit => exact HasType.boolLit
  | succ _ ih => exact HasType.succ (ih hr)
  | isZero _ ih => exact HasType.isZero (ih hr)
  | ifThen _ _ _ ihc ih₁ ih₂ => exact HasType.ifThen (ihc hr) (ih₁ hr) (ih₂ hr)
  | lam _ ih => exact HasType.lam (ih hr)
  | app _ _ ih₁ ih₂ => exact HasType.app (ih₁ hr) (ih₂ hr)
  | tlam _ ih =>
      apply HasType.tlam
      rw [← map_renameTy_up_shiftTy1]
      exact ih (renBoundEq_up hr _)
  | @tapp _ _ U S T₀ _ _ hsub ih =>
      rw [renameTy_substTy0]
      exact HasType.tapp (ih hr) (sub_rename hr hsub)
  | @recTerm _ _ es₀ fs₀ hlbls _ ih =>
      simp only [renameTyInTerm_recTerm, renameTy_record]
      apply HasType.recTerm (by rw [mapFields_fst, mapFields_fst]; exact hlbls)
      intro i e' T' he' hT'
      rw [mapFields_getElem?_snd] at he' hT'
      cases hge : (es₀[i]?).map Prod.snd with
      | none => rw [hge] at he'; cases he'
      | some e₀ =>
          rw [hge] at he'
          simp only [Option.map_some, Option.some.injEq] at he'
          subst he'
          cases hgT : (fs₀[i]?).map Prod.snd with
          | none => rw [hgT] at hT'; cases hT'
          | some T₀ =>
              rw [hgT] at hT'
              simp only [Option.map_some, Option.some.injEq] at hT'
              subst hT'
              exact ih i e₀ T₀ hge hgT hr
  | proj _ hlook ih =>
      have hrec := ih hr
      simp only [renameTy_record] at hrec
      apply HasType.proj hrec
      rw [lookupTy_mapFields, hlook]
      rfl
  | @pack _ _ W U B _ hsub _ ih =>
      have hbody := ih hr
      rw [renameTy_substTy0] at hbody
      exact HasType.pack (sub_rename hr hsub) hbody
  | @unpack _ _ U B R _ _ _ _ ih₁ ih₂ =>
      apply HasType.unpack (ih₁ hr)
      have h2 := ih₂ (renBoundEq_up hr U)
      simp only [List.map_cons, map_renameTy_up_shiftTy1, renameTy_up_shiftTy1] at h2
      exact h2
  | sub _ hsub ih => exact HasType.sub (ih hr) (sub_rename hr hsub)

/-- One-step type-context weakening (`shiftTyInTerm 1 0`). -/
theorem hasType_shiftTy1 {Δ : TyCtx} {Γ : TermCtx} {B T : Ty} {t : Term}
    (h : HasType Δ Γ t T) :
    HasType (B :: Δ) (Γ.map (shiftTy 1 0)) (shiftTyInTerm 1 0 t) (shiftTy 1 0 T) := by
  have hren : RenBoundEq Δ (B :: Δ) (shiftRen 1 0) := by
    intro x U hlook
    rw [shiftRen_one_zero, lookupBound_cons_succ, hlook]
    simp [shiftTy_one_zero]
  exact hasType_renameTy hren h

/-- **Parallel Type Substitution for Typing (`hasType_substTy`):** Any bound-respecting parallel
type substitution `ξ` preserves typing derivations. -/
theorem hasType_substTy {Δ Δ' : TyCtx} {Γ : TermCtx} {ξ : Nat → Ty} {t : Term} {T : Ty}
    (hξ : SubstBound Δ Δ' ξ) (h : HasType Δ Γ t T) :
    HasType Δ' (Γ.map (substTy ξ)) (substTyInTerm ξ t) (substTy ξ T) := by
  induction h generalizing Δ' ξ with
  | var hget => exact HasType.var (by rw [List.getElem?_map, hget]; rfl)
  | natLit => exact HasType.natLit
  | boolLit => exact HasType.boolLit
  | succ _ ih => exact HasType.succ (ih hξ)
  | isZero _ ih => exact HasType.isZero (ih hξ)
  | ifThen _ _ _ ihc ih₁ ih₂ => exact HasType.ifThen (ihc hξ) (ih₁ hξ) (ih₂ hξ)
  | lam _ ih => exact HasType.lam (ih hξ)
  | app _ _ ih₁ ih₂ => exact HasType.app (ih₁ hξ) (ih₂ hξ)
  | tlam _ ih =>
      apply HasType.tlam
      rw [← map_substTy_up_shiftTy1]
      exact ih (substBound_up hξ _)
  | @tapp _ _ U S T₀ _ _ hsub ih =>
      rw [substTy_substTy0]
      exact HasType.tapp (ih hξ) (sub_subst hξ hsub)
  | @recTerm _ _ es₀ fs₀ hlbls _ ih =>
      simp only [substTyInTerm_recTerm, substTy_record]
      apply HasType.recTerm (by rw [mapFields_fst, mapFields_fst]; exact hlbls)
      intro i e' T' he' hT'
      rw [mapFields_getElem?_snd] at he' hT'
      cases hge : (es₀[i]?).map Prod.snd with
      | none => rw [hge] at he'; cases he'
      | some e₀ =>
          rw [hge] at he'
          simp only [Option.map_some, Option.some.injEq] at he'
          subst he'
          cases hgT : (fs₀[i]?).map Prod.snd with
          | none => rw [hgT] at hT'; cases hT'
          | some T₀ =>
              rw [hgT] at hT'
              simp only [Option.map_some, Option.some.injEq] at hT'
              subst hT'
              exact ih i e₀ T₀ hge hgT hξ
  | proj _ hlook ih =>
      have hrec := ih hξ
      simp only [substTy_record] at hrec
      apply HasType.proj hrec
      rw [lookupTy_mapFields, hlook]
      rfl
  | @pack _ _ W U B _ hsub _ ih =>
      have hbody := ih hξ
      rw [substTy_substTy0] at hbody
      exact HasType.pack (sub_subst hξ hsub) hbody
  | @unpack _ _ U B R _ _ _ _ ih₁ ih₂ =>
      apply HasType.unpack (ih₁ hξ)
      have h2 := ih₂ (substBound_up hξ U)
      simp only [List.map_cons, map_substTy_up_shiftTy1, substTy_up_shiftTy1] at h2
      exact h2
  | sub _ hsub ih => exact HasType.sub (ih hξ) (sub_subst hξ hsub)

/-- **Single-Variable Type Substitution for Typing (`hasType_substTy0`):** Substituting a type `P`
satisfying `Sub Δ P B` for the innermost type variable `0` preserves typing. -/
theorem hasType_substTy0 {Δ : TyCtx} {Γ : TermCtx} {P B T : Ty} {t : Term}
    (hP : Sub Δ P B) (h : HasType (B :: Δ) Γ t T) :
    HasType Δ (Γ.map (substTy0 P)) (substTyInTerm0 P t) (substTy0 P T) :=
  hasType_substTy (substBound_cons0 hP) h

/-- Helper: mapping `substTy Ty.tvar` over a term context leaves it unchanged. -/
private theorem map_substTy_id (Γ : TermCtx) : Γ.map (substTy Ty.tvar) = Γ := by
  induction Γ with
  | nil => rfl
  | cons S rest ih => simp [substTy_id, ih]

/-- **Complete Narrowing Lemma for Typing (`hasType_narrow`):** Strengthening a type-variable
upper bound `α <: Q` to `α <: P` (where `Sub Δ₂ P Q`) preserves all typing derivations in
`Δ₁ ++ Q :: Δ₂`. -/
theorem hasType_narrow (Δ₁ : TyCtx) {Δ₂ : TyCtx} {Γ : TermCtx} {P Q T : Ty} {t : Term}
    (hPQ : Sub Δ₂ P Q) (h : HasType (Δ₁ ++ Q :: Δ₂) Γ t T) :
    HasType (Δ₁ ++ P :: Δ₂) Γ t T := by
  have hs := hasType_substTy (substBound_narrow Δ₁ hPQ) h
  rw [map_substTy_id Γ, substTyInTerm_id, substTy_id] at hs
  exact hs

/-- **Parallel Term Substitution for Typing (`hasType_substTerm`):** Replacing each term variable
`x : S` in `Γ` by a term `σ x` typed at `S` in `(Δ, Γ')` preserves typing. -/
theorem hasType_substTerm {Δ : TyCtx} {Γ Γ' : TermCtx} {σ : Nat → Term} {t : Term} {T : Ty}
    (hσ : ∀ x S, Γ[x]? = some S → HasType Δ Γ' (σ x) S) (h : HasType Δ Γ t T) :
    HasType Δ Γ' (substTerm σ t) T := by
  induction h generalizing Γ' σ with
  | var hget => exact hσ _ _ hget
  | natLit => exact HasType.natLit
  | boolLit => exact HasType.boolLit
  | succ _ ih => exact HasType.succ (ih hσ)
  | isZero _ ih => exact HasType.isZero (ih hσ)
  | ifThen _ _ _ ihc ih₁ ih₂ => exact HasType.ifThen (ihc hσ) (ih₁ hσ) (ih₂ hσ)
  | lam _ ih =>
      apply HasType.lam
      apply ih
      intro x S hget
      cases x with
      | zero => exact HasType.var hget
      | succ k => exact hasType_shiftTerm1 (hσ k S hget)
  | app _ _ ih₁ ih₂ => exact HasType.app (ih₁ hσ) (ih₂ hσ)
  | @tlam _ Γ₀ _ _ _ _ ih =>
      apply HasType.tlam
      apply ih
      intro x S hget
      rw [List.getElem?_map] at hget
      cases hx : Γ₀[x]? with
      | none => rw [hx] at hget; cases hget
      | some S₀ =>
          rw [hx] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          exact hasType_shiftTy1 (hσ x S₀ hx)
  | tapp _ hsub ih => exact HasType.tapp (ih hσ) hsub
  | @recTerm _ _ es₀ _ hlbls _ ih =>
      simp only [substTerm_recTerm]
      apply HasType.recTerm (by rw [mapFields_fst]; exact hlbls)
      intro i e' T' he' hT'
      rw [mapFields_getElem?_snd] at he'
      cases hget : (es₀[i]?).map Prod.snd with
      | none => rw [hget] at he'; cases he'
      | some e₀ =>
          rw [hget] at he'
          simp only [Option.map_some, Option.some.injEq] at he'
          subst he'
          exact ih i e₀ T' hget hT' hσ
  | proj _ hlook ih => exact HasType.proj (ih hσ) hlook
  | pack hsub _ ih => exact HasType.pack hsub (ih hσ)
  | @unpack _ Γ₀ _ _ _ _ _ _ _ ih₁ ih₂ =>
      apply HasType.unpack (ih₁ hσ)
      apply ih₂
      intro x S hget
      cases x with
      | zero => exact HasType.var hget
      | succ k =>
          simp only [List.getElem?_cons_succ, List.getElem?_map] at hget
          cases hk : Γ₀[k]? with
          | none => rw [hk] at hget; cases hget
          | some S₀ =>
              rw [hk] at hget
              simp only [Option.map_some, Option.some.injEq] at hget
              subst hget
              exact hasType_shiftTerm1 (hasType_shiftTy1 (hσ k S₀ hk))
  | sub _ hsub ih => exact HasType.sub (ih hσ) hsub

/-- **Single-Variable Term Substitution for Typing (`hasType_substTerm0`):** Substituting a term
`s : S` for `var 0` in `t` typed under `S :: Γ` preserves its type `T`. -/
theorem hasType_substTerm0 {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {s t : Term}
    (hs : HasType Δ Γ s S) (ht : HasType Δ (S :: Γ) t T) :
    HasType Δ Γ (substTerm0 s t) T := by
  apply hasType_substTerm _ ht
  intro x U hget
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact hs
  | succ k =>
      exact HasType.var hget

/-! ## Section 5: Typing Inversion Lemmas & Canonical Forms -/

/-- Typing inversion for `natLit n` across arbitrary chains of `T-Sub`. -/
theorem hasType_natLit_inv {Δ : TyCtx} {Γ : TermCtx} {n : Nat} {T : Ty}
    (h : HasType Δ Γ (.natLit n) T) : Sub Δ .nat T := by
  generalize heq : Term.natLit n = t at h
  induction h with
  | natLit => exact Sub.refl
  | sub _ hsub ih => exact Sub.trans (ih heq) hsub
  | var _ | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _ | tlam _
  | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `boolLit b` across arbitrary chains of `T-Sub`. -/
theorem hasType_boolLit_inv {Δ : TyCtx} {Γ : TermCtx} {b : Bool} {T : Ty}
    (h : HasType Δ Γ (.boolLit b) T) : Sub Δ .bool T := by
  generalize heq : Term.boolLit b = t at h
  induction h with
  | boolLit => exact Sub.refl
  | sub _ hsub ih => exact Sub.trans (ih heq) hsub
  | var _ | natLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _ | tlam _
  | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `lam S₁ t` across arbitrary chains of `T-Sub`. -/
theorem hasType_lam_inv {Δ : TyCtx} {Γ : TermCtx} {S₁ : Ty} {body : Term} {T : Ty}
    (h : HasType Δ Γ (.lam S₁ body) T) :
    ∃ S₂, HasType Δ (S₁ :: Γ) body S₂ ∧ Sub Δ (.arr S₁ S₂) T := by
  generalize heq : Term.lam S₁ body = t at h
  induction h with
  | lam hbody =>
      cases heq
      exact ⟨_, hbody, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨S₂, hbody, hsub'⟩ := ih heq
      exact ⟨S₂, hbody, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tlam _
  | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `tlam U body` across arbitrary chains of `T-Sub`. -/
theorem hasType_tlam_inv {Δ : TyCtx} {Γ : TermCtx} {U : Ty} {body : Term} {T : Ty}
    (h : HasType Δ Γ (.tlam U body) T) :
    ∃ S₂, HasType (U :: Δ) (Γ.map (shiftTy 1 0)) body S₂ ∧ Sub Δ (.allBound U S₂) T := by
  generalize heq : Term.tlam U body = t at h
  induction h with
  | tlam hbody =>
      cases heq
      exact ⟨_, hbody, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨S₂, hbody, hsub'⟩ := ih heq
      exact ⟨S₂, hbody, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `recTerm es` across arbitrary chains of `T-Sub`. -/
theorem hasType_recTerm_inv {Δ : TyCtx} {Γ : TermCtx} {es : List (Label × Term)} {T : Ty}
    (h : HasType Δ Γ (.recTerm es) T) :
    ∃ fs, es.map Prod.fst = fs.map Prod.fst ∧
      (∀ (i : Nat) (e : Term) (R : Ty),
        (es[i]?).map Prod.snd = some e → (fs[i]?).map Prod.snd = some R → HasType Δ Γ e R) ∧
      Sub Δ (.record fs) T := by
  generalize heq : Term.recTerm es = t at h
  induction h with
  | recTerm hlbls hfields =>
      cases heq
      exact ⟨_, hlbls, hfields, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨fs, hlbls, hfields, hsub'⟩ := ih heq
      exact ⟨fs, hlbls, hfields, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | tapp _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `pack W v E` across arbitrary chains of `T-Sub`. -/
theorem hasType_pack_inv {Δ : TyCtx} {Γ : TermCtx} {W E : Ty} {v : Term} {T : Ty}
    (h : HasType Δ Γ (.pack W v E) T) :
    ∃ U B, E = .existsBound U B ∧ Sub Δ W U ∧ HasType Δ Γ v (substTy0 W B) ∧
      Sub Δ (.existsBound U B) T := by
  generalize heq : Term.pack W v E = t at h
  induction h with
  | pack hsub hv =>
      cases heq
      exact ⟨_, _, rfl, hsub, hv, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨U, B, hE, hWU, hv, hsub'⟩ := ih heq
      exact ⟨U, B, hE, hWU, hv, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | tapp _ _ | recTerm _ _ | proj _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `succ t`. -/
theorem hasType_succ_inv {Δ : TyCtx} {Γ : TermCtx} {a : Term} {T : Ty}
    (h : HasType Δ Γ (.succ a) T) : HasType Δ Γ a .nat ∧ Sub Δ .nat T := by
  generalize heq : Term.succ a = t at h
  induction h with
  | succ ha =>
      cases heq
      exact ⟨ha, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨ha, hsub'⟩ := ih heq
      exact ⟨ha, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `isZero t`. -/
theorem hasType_isZero_inv {Δ : TyCtx} {Γ : TermCtx} {a : Term} {T : Ty}
    (h : HasType Δ Γ (.isZero a) T) : HasType Δ Γ a .nat ∧ Sub Δ .bool T := by
  generalize heq : Term.isZero a = t at h
  induction h with
  | isZero ha =>
      cases heq
      exact ⟨ha, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨ha, hsub'⟩ := ih heq
      exact ⟨ha, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `ifThen c t₁ t₂`. -/
theorem hasType_ifThen_inv {Δ : TyCtx} {Γ : TermCtx} {c t₁ t₂ : Term} {T : Ty}
    (h : HasType Δ Γ (.ifThen c t₁ t₂) T) :
    ∃ R, HasType Δ Γ c .bool ∧ HasType Δ Γ t₁ R ∧ HasType Δ Γ t₂ R ∧ Sub Δ R T := by
  generalize heq : Term.ifThen c t₁ t₂ = t at h
  induction h with
  | ifThen hc h1 h2 =>
      cases heq
      exact ⟨_, hc, h1, h2, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨R, hc, h1, h2, hsub'⟩ := ih heq
      exact ⟨R, hc, h1, h2, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | lam _ | app _ _
  | tlam _ | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `app t₁ t₂`. -/
theorem hasType_app_inv {Δ : TyCtx} {Γ : TermCtx} {t₁ t₂ : Term} {T : Ty}
    (h : HasType Δ Γ (.app t₁ t₂) T) :
    ∃ S R, HasType Δ Γ t₁ (.arr S R) ∧ HasType Δ Γ t₂ S ∧ Sub Δ R T := by
  generalize heq : Term.app t₁ t₂ = t at h
  induction h with
  | app h1 h2 =>
      cases heq
      exact ⟨_, _, h1, h2, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨S, R, h1, h2, hsub'⟩ := ih heq
      exact ⟨S, R, h1, h2, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _
  | tlam _ | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `tapp a S`. -/
theorem hasType_tapp_inv {Δ : TyCtx} {Γ : TermCtx} {a : Term} {S T : Ty}
    (h : HasType Δ Γ (.tapp a S) T) :
    ∃ U R, HasType Δ Γ a (.allBound U R) ∧ Sub Δ S U ∧ Sub Δ (substTy0 S R) T := by
  generalize heq : Term.tapp a S = t at h
  induction h with
  | tapp ha hsub =>
      cases heq
      exact ⟨_, _, ha, hsub, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨U, R, ha, hSU, hsub'⟩ := ih heq
      exact ⟨U, R, ha, hSU, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | recTerm _ _ | proj _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `proj a l`. -/
theorem hasType_proj_inv {Δ : TyCtx} {Γ : TermCtx} {a : Term} {l : Label} {T : Ty}
    (h : HasType Δ Γ (.proj a l) T) :
    ∃ fs R, HasType Δ Γ a (.record fs) ∧ lookupTy fs l = some R ∧ Sub Δ R T := by
  generalize heq : Term.proj a l = t at h
  induction h with
  | proj ha hlook =>
      cases heq
      exact ⟨_, _, ha, hlook, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨fs, R, ha, hlook, hsub'⟩ := ih heq
      exact ⟨fs, R, ha, hlook, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | tapp _ _ | recTerm _ _ | pack _ _ | unpack _ _ =>
      cases heq

/-- Typing inversion for `unpack t₁ t₂`. -/
theorem hasType_unpack_inv {Δ : TyCtx} {Γ : TermCtx} {t₁ t₂ : Term} {T : Ty}
    (h : HasType Δ Γ (.unpack t₁ t₂) T) :
    ∃ U B R, HasType Δ Γ t₁ (.existsBound U B) ∧
      HasType (U :: Δ) (B :: Γ.map (shiftTy 1 0)) t₂ (shiftTy 1 0 R) ∧
      Sub Δ R T := by
  generalize heq : Term.unpack t₁ t₂ = t at h
  induction h with
  | unpack h1 h2 =>
      cases heq
      exact ⟨_, _, _, h1, h2, Sub.refl⟩
  | sub _ hsub ih =>
      obtain ⟨U, B, R, h1, h2, hsub'⟩ := ih heq
      exact ⟨U, B, R, h1, h2, Sub.trans hsub' hsub⟩
  | var _ | natLit | boolLit | succ _ | isZero _ | ifThen _ _ _ | lam _ | app _ _
  | tlam _ | tapp _ _ | recTerm _ _ | proj _ _ | pack _ _ =>
      cases heq

/-! ### Canonical Forms Lemmas -/

/-- **Canonical Forms (`Nat`):** Every closed value of type `Nat` is a literal `natLit n`. -/
theorem canonical_nat {v : Term} (hv : IsVal v) (ht : HasType [] [] v .nat) :
    ∃ n, v = .natLit n := by
  cases v with
  | natLit n => exact ⟨n, rfl⟩
  | boolLit _ =>
      have hsub := hasType_boolLit_inv ht
      rcases sub_nat_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | lam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_lam_inv ht
      rcases sub_nat_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | tlam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_tlam_inv ht
      rcases sub_nat_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | recTerm _ =>
      obtain ⟨_, _, _, hsub⟩ := hasType_recTerm_inv ht
      rcases sub_nat_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | pack _ _ _ =>
      obtain ⟨_, _, _, _, _, hsub⟩ := hasType_pack_inv ht
      rcases sub_nat_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | var _ | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tapp _ _ | proj _ _ | unpack _ _ =>
      simp [IsVal, isVal] at hv

/-- **Canonical Forms (`Bool`):** Every closed value of type `Bool` is a literal `boolLit b`. -/
theorem canonical_bool {v : Term} (hv : IsVal v) (ht : HasType [] [] v .bool) :
    ∃ b, v = .boolLit b := by
  cases v with
  | boolLit b => exact ⟨b, rfl⟩
  | natLit _ =>
      have hsub := hasType_natLit_inv ht
      rcases sub_bool_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | lam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_lam_inv ht
      rcases sub_bool_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | tlam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_tlam_inv ht
      rcases sub_bool_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | recTerm _ =>
      obtain ⟨_, _, _, hsub⟩ := hasType_recTerm_inv ht
      rcases sub_bool_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | pack _ _ _ =>
      obtain ⟨_, _, _, _, _, hsub⟩ := hasType_pack_inv ht
      rcases sub_bool_head_inv hsub with h | ⟨_, h⟩ <;> cases h
  | var _ | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tapp _ _ | proj _ _ | unpack _ _ =>
      simp [IsVal, isVal] at hv

/-- **Canonical Forms (Function Arrow):** Every closed value of type `T₁ → T₂` is a `lam S body`. -/
theorem canonical_arr {v : Term} {T₁ T₂ : Ty} (hv : IsVal v) (ht : HasType [] [] v (.arr T₁ T₂)) :
    ∃ S body, v = .lam S body := by
  cases v with
  | lam S body => exact ⟨S, body, rfl⟩
  | natLit _ =>
      have hsub := hasType_natLit_inv ht
      rcases sub_arr_head_inv hsub with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | boolLit _ =>
      have hsub := hasType_boolLit_inv ht
      rcases sub_arr_head_inv hsub with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | tlam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_tlam_inv ht
      rcases sub_arr_head_inv hsub with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | recTerm _ =>
      obtain ⟨_, _, _, hsub⟩ := hasType_recTerm_inv ht
      rcases sub_arr_head_inv hsub with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | pack _ _ _ =>
      obtain ⟨_, _, _, _, _, hsub⟩ := hasType_pack_inv ht
      rcases sub_arr_head_inv hsub with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | var _ | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tapp _ _ | proj _ _ | unpack _ _ =>
      simp [IsVal, isVal] at hv

/-- **Canonical Forms (Bounded Universal):** Every closed value of type `∀α <: U. T` is a type
abstraction `tlam U' body`. -/
theorem canonical_all {v : Term} {U T : Ty} (hv : IsVal v) (ht : HasType [] [] v (.allBound U T)) :
    ∃ U' body, v = .tlam U' body := by
  cases v with
  | tlam U' body => exact ⟨U', body, rfl⟩
  | natLit _ =>
      have hsub := hasType_natLit_inv ht
      rcases sub_all_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | boolLit _ =>
      have hsub := hasType_boolLit_inv ht
      rcases sub_all_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | lam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_lam_inv ht
      rcases sub_all_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | recTerm _ =>
      obtain ⟨_, _, _, hsub⟩ := hasType_recTerm_inv ht
      rcases sub_all_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | pack _ _ _ =>
      obtain ⟨_, _, _, _, _, hsub⟩ := hasType_pack_inv ht
      rcases sub_all_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | var _ | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tapp _ _ | proj _ _ | unpack _ _ =>
      simp [IsVal, isVal] at hv

/-- **Canonical Forms (Structural Record):** Every closed value of record type `{fs}` is a record
value `recTerm es` whose fields satisfy `lookupTerm es l = some e` for every label `l` present
in `fs`. -/
theorem canonical_record {v : Term} {fs : List (Label × Ty)} (hv : IsVal v)
    (ht : HasType [] [] v (.record fs)) :
    ∃ es, v = .recTerm es ∧ IsVal (.recTerm es) ∧
      ∀ l T, lookupTy fs l = some T → ∃ e, lookupTerm es l = some e := by
  cases v with
  | recTerm es =>
      obtain ⟨fs₁, hlbls, _, hsub⟩ := hasType_recTerm_inv ht
      refine ⟨es, rfl, hv, ?_⟩
      intro l T hlook
      obtain ⟨S, hS, _⟩ := sub_record_inv hsub l T hlook
      obtain ⟨_, e, _, _, he⟩ := record_lookup_sync hlbls hS
      exact ⟨e, he⟩
  | natLit _ =>
      have hsub := hasType_natLit_inv ht
      rcases sub_record_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | boolLit _ =>
      have hsub := hasType_boolLit_inv ht
      rcases sub_record_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | lam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_lam_inv ht
      rcases sub_record_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | tlam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_tlam_inv ht
      rcases sub_record_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | pack _ _ _ =>
      obtain ⟨_, _, _, _, _, hsub⟩ := hasType_pack_inv ht
      rcases sub_record_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | var _ | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tapp _ _ | proj _ _ | unpack _ _ =>
      simp [IsVal, isVal] at hv

/-- **Canonical Forms (Bounded Existential):** Every closed value of existential type `∃α <: U. B`
is a package `pack W v₀ E` with `IsVal v₀`. -/
theorem canonical_exists {v : Term} {U B : Ty} (hv : IsVal v)
    (ht : HasType [] [] v (.existsBound U B)) :
    ∃ W v₀ E, v = .pack W v₀ E ∧ IsVal v₀ := by
  cases v with
  | pack W v₀ E => exact ⟨W, v₀, E, rfl, hv⟩
  | natLit _ =>
      have hsub := hasType_natLit_inv ht
      rcases sub_exists_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | boolLit _ =>
      have hsub := hasType_boolLit_inv ht
      rcases sub_exists_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | lam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_lam_inv ht
      rcases sub_exists_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | tlam _ _ =>
      obtain ⟨_, _, hsub⟩ := hasType_tlam_inv ht
      rcases sub_exists_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | recTerm _ =>
      obtain ⟨_, _, _, hsub⟩ := hasType_recTerm_inv ht
      rcases sub_exists_head_inv hsub with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | var _ | succ _ | isZero _ | ifThen _ _ _ | app _ _ | tapp _ _ | proj _ _ | unpack _ _ =>
      simp [IsVal, isVal] at hv

/-! ## Section 6: Flagship Theorem 2 — Progress, Preservation, and Type Soundness -/

/-- Helper for record progress: if every field of `es` is either a value or can take a `Step`,
then `recTerm es` is either a record value or takes a `Step.recStep`. -/
private theorem progress_recFields (es : List (Label × Term))
    (ih : ∀ (i : Nat) (e : Term), (es[i]?).map Prod.snd = some e → IsVal e ∨ ∃ e', Step e e') :
    IsVal (.recTerm es) ∨ ∃ t', Step (.recTerm es) t' := by
  induction es with
  | nil => exact Or.inl rfl
  | cons p rest ihrest =>
      rcases p with ⟨l, e⟩
      rcases ih 0 e rfl with hval | ⟨e', hstep⟩
      · rcases ihrest (fun i e₀ hget => ih (i + 1) e₀ hget) with hrestVal | ⟨t', hrestStep⟩
        · apply Or.inl
          rw [isVal_recTerm_iff]
          intro q hq
          cases hq with
          | head => exact hval
          | tail _ hm => exact (isVal_recTerm_iff rest).mp hrestVal q hm
        · cases hrestStep with
          | @recStep pre post l' e₀ e₀' hpre hstep₀ =>
              refine Or.inr ⟨.recTerm (((l, e) :: pre) ++ (l', e₀') :: post), ?_⟩
              change Step (.recTerm (((l, e) :: pre) ++ (l', e₀) :: post)) _
              apply Step.recStep _ hstep₀
              intro q hq
              cases hq with
              | head => exact hval
              | tail _ hm => exact hpre q hm
      · refine Or.inr ⟨.recTerm ([] ++ (l, e') :: rest), ?_⟩
        exact @Step.recStep [] rest l e e' (fun _ hm => by cases hm) hstep

/-- Helper for `cw85_progress` with explicit context equalities to avoid generalization
collision between `TyCtx` and `TermCtx`. -/
private theorem cw85_progress_aux {Δ : TyCtx} {Γ : TermCtx} {t : Term} {T : Ty}
    (ht : HasType Δ Γ t T) (hΔ : Δ = []) (hΓ : Γ = []) :
    IsVal t ∨ ∃ t', Step t t' := by
  induction ht with
  | var hget =>
      subst hΓ
      simp at hget
  | natLit => exact Or.inl rfl
  | boolLit => exact Or.inl rfl
  | succ ha ih =>
      subst hΔ; subst hΓ
      rcases ih rfl rfl with hval | ⟨a', hstep⟩
      · obtain ⟨n, rfl⟩ := canonical_nat hval ha
        exact Or.inr ⟨.natLit (n + 1), Step.succLit⟩
      · exact Or.inr ⟨.succ a', Step.succCong hstep⟩
  | isZero ha ih =>
      subst hΔ; subst hΓ
      rcases ih rfl rfl with hval | ⟨a', hstep⟩
      · obtain ⟨n, rfl⟩ := canonical_nat hval ha
        exact Or.inr ⟨.boolLit (n == 0), Step.isZeroLit⟩
      · exact Or.inr ⟨.isZero a', Step.isZeroCong hstep⟩
  | ifThen hc _ _ ihc _ _ =>
      subst hΔ; subst hΓ
      rcases ihc rfl rfl with hval | ⟨c', hstep⟩
      · obtain ⟨b, rfl⟩ := canonical_bool hval hc
        cases b with
        | true => exact Or.inr ⟨_, Step.ifTrue⟩
        | false => exact Or.inr ⟨_, Step.ifFalse⟩
      · exact Or.inr ⟨.ifThen c' _ _, Step.ifCong hstep⟩
  | lam _ => exact Or.inl rfl
  | app h1 _ ih₁ ih₂ =>
      subst hΔ; subst hΓ
      rcases ih₁ rfl rfl with hv₁ | ⟨t₁', hs₁⟩
      · rcases ih₂ rfl rfl with hv₂ | ⟨t₂', hs₂⟩
        · obtain ⟨S, body, rfl⟩ := canonical_arr hv₁ h1
          exact Or.inr ⟨substTerm0 _ body, Step.appBeta hv₂⟩
        · exact Or.inr ⟨.app _ t₂', Step.appRight hv₁ hs₂⟩
      · exact Or.inr ⟨.app t₁' _, Step.appLeft hs₁⟩
  | tlam _ => exact Or.inl rfl
  | tapp ha _ ih =>
      subst hΔ; subst hΓ
      rcases ih rfl rfl with hv | ⟨a', hs⟩
      · obtain ⟨U', body, rfl⟩ := canonical_all hv ha
        exact Or.inr ⟨substTyInTerm0 _ body, Step.tappBeta⟩
      · exact Or.inr ⟨.tapp a' _, Step.tappCong hs⟩
  | @recTerm _ _ es fs hlbls _ ih =>
      subst hΔ; subst hΓ
      apply progress_recFields es
      intro i e he
      have hlen : es.length = fs.length := by
        have h1 := congrArg List.length hlbls
        simp only [List.length_map] at h1
        exact h1
      have hi : i < es.length :=
        match Nat.lt_or_ge i es.length with
        | Or.inl hlt => hlt
        | Or.inr hge => by rw [List.getElem?_eq_none hge] at he; cases he
      have hif : i < fs.length := by omega
      cases hfs : fs[i]? with
      | none =>
          rw [List.getElem?_eq_some_iff.mpr ⟨hif, rfl⟩] at hfs
          cases hfs
      | some p =>
          exact ih i e p.2 he (by rw [hfs]; rfl) rfl rfl
  | proj ha hlook ih =>
      subst hΔ; subst hΓ
      rcases ih rfl rfl with hv | ⟨a', hs⟩
      · obtain ⟨es, rfl, hrecVal, hhas⟩ := canonical_record hv ha
        obtain ⟨e, hterm⟩ := hhas _ _ hlook
        exact Or.inr ⟨e, Step.projBeta hrecVal hterm⟩
      · exact Or.inr ⟨.proj a' _, Step.projCong hs⟩
  | pack _ _ ih =>
      subst hΔ; subst hΓ
      rcases ih rfl rfl with hv | ⟨a', hs⟩
      · exact Or.inl hv
      · exact Or.inr ⟨.pack _ a' _, Step.packCong hs⟩
  | unpack h1 _ ih₁ _ =>
      subst hΔ; subst hΓ
      rcases ih₁ rfl rfl with hv₁ | ⟨t₁', hs₁⟩
      · obtain ⟨W, v₀, E, rfl, hv₀⟩ := canonical_exists hv₁ h1
        exact Or.inr ⟨substTerm0 v₀ (substTyInTerm0 W _), Step.unpackBeta hv₀⟩
      · exact Or.inr ⟨.unpack t₁' _, Step.unpackCong hs₁⟩
  | sub _ _ ih =>
      exact ih hΔ hΓ

/-- **Flagship Theorem 2a — Progress (`cw85_progress`):** Every closed well-typed Kernel `F_<:`
term (`HasType [] [] t T`) is either a value (`IsVal t`) or can take a small step (`∃ t', Step t t'`). -/
theorem cw85_progress {t : Term} {T : Ty} (ht : HasType [] [] t T) :
    IsVal t ∨ ∃ t', Step t t' :=
  cw85_progress_aux ht rfl rfl

/-- Helper for record-field step preservation: replacing the `pre.length`-th field `(l, e)` by
`(l, e')` where `e'` preserves `e`'s type preserves `HasType Δ Γ (.recTerm _) (.record fs)`. -/
private theorem preservation_recStep {Δ : TyCtx} {Γ : TermCtx}
    {pre post : List (Label × Term)} {l : Label} {e e' : Term} {fs : List (Label × Ty)}
    (hlbls : (pre ++ (l, e) :: post).map Prod.fst = fs.map Prod.fst)
    (hfields : ∀ (i : Nat) (a : Term) (R : Ty),
      ((pre ++ (l, e) :: post)[i]?).map Prod.snd = some a →
      (fs[i]?).map Prod.snd = some R → HasType Δ Γ a R)
    (hpres : ∀ R, HasType Δ Γ e R → HasType Δ Γ e' R) :
    HasType Δ Γ (.recTerm (pre ++ (l, e') :: post)) (.record fs) := by
  apply HasType.recTerm
  · simpa [List.map_append] using hlbls
  · intro i a R ha hR
    by_cases heq : i = pre.length
    · subst heq
      have ha' : a = e' := by
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at ha
        exact ha.symm
      subst ha'
      have he : ((pre ++ (l, e) :: post)[pre.length]?).map Prod.snd = some e := by
        simp
      exact hpres R (hfields pre.length e R he hR)
    · have hget : (pre ++ (l, e') :: post)[i]? = (pre ++ (l, e) :: post)[i]? := by
        rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · have hge : pre.length ≤ i := Nat.le_of_lt hgt
          have hsub : i - pre.length = (i - pre.length - 1) + 1 := by omega
          rw [List.getElem?_append_right hge, List.getElem?_append_right hge, hsub]
          simp
      rw [hget] at ha
      exact hfields i a R ha hR

/-- Helper: substituting `substTy0 S` across a `shiftTy 1 0`-shifted term context recovers `Γ`. -/
private theorem map_substTy0_shiftTy1 (S : Ty) (Γ : TermCtx) :
    (Γ.map (shiftTy 1 0)).map (substTy0 S) = Γ := by
  induction Γ with
  | nil => rfl
  | cons Q rest ih => simp [substTy0_shiftTy1, ih]

/-- **Flagship Theorem 2b — Subject Reduction / Preservation (`cw85_preservation`):**
If `HasType Δ Γ t T` and `Step t t'`, then `HasType Δ Γ t' T`. -/
theorem cw85_preservation {Δ : TyCtx} {Γ : TermCtx} {t t' : Term} {T : Ty}
    (ht : HasType Δ Γ t T) (hs : Step t t') : HasType Δ Γ t' T := by
  induction hs generalizing T with
  | succCong _ ih =>
      obtain ⟨ha, hsub⟩ := hasType_succ_inv ht
      exact HasType.sub (HasType.succ (ih ha)) hsub
  | succLit =>
      obtain ⟨_, hsub⟩ := hasType_succ_inv ht
      exact HasType.sub HasType.natLit hsub
  | isZeroCong _ ih =>
      obtain ⟨ha, hsub⟩ := hasType_isZero_inv ht
      exact HasType.sub (HasType.isZero (ih ha)) hsub
  | isZeroLit =>
      obtain ⟨_, hsub⟩ := hasType_isZero_inv ht
      exact HasType.sub HasType.boolLit hsub
  | ifCong _ ih =>
      obtain ⟨R, hc, h1, h2, hsub⟩ := hasType_ifThen_inv ht
      exact HasType.sub (HasType.ifThen (ih hc) h1 h2) hsub
  | ifTrue =>
      obtain ⟨_, _, h1, _, hsub⟩ := hasType_ifThen_inv ht
      exact HasType.sub h1 hsub
  | ifFalse =>
      obtain ⟨_, _, _, h2, hsub⟩ := hasType_ifThen_inv ht
      exact HasType.sub h2 hsub
  | appLeft _ ih =>
      obtain ⟨S, R, h1, h2, hsub⟩ := hasType_app_inv ht
      exact HasType.sub (HasType.app (ih h1) h2) hsub
  | appRight _ _ ih =>
      obtain ⟨S, R, h1, h2, hsub⟩ := hasType_app_inv ht
      exact HasType.sub (HasType.app h1 (ih h2)) hsub
  | appBeta _ =>
      obtain ⟨S₂, R₂, h1, h2, hsubR⟩ := hasType_app_inv ht
      obtain ⟨R₁, hbody, hsubArr⟩ := hasType_lam_inv h1
      obtain ⟨hS, hR⟩ := sub_arr_inv hsubArr
      have hv : HasType Δ Γ _ _ := HasType.sub h2 hS
      exact HasType.sub (hasType_substTerm0 hv hbody) (Sub.trans hR hsubR)
  | tappCong _ ih =>
      obtain ⟨U, R, ha, hSU, hsub⟩ := hasType_tapp_inv ht
      exact HasType.sub (HasType.tapp (ih ha) hSU) hsub
  | @tappBeta U₁ S _ =>
      obtain ⟨U₂, R₂, ha, hSU, hsubT⟩ := hasType_tapp_inv ht
      obtain ⟨R₁, hbody, hsubAll⟩ := hasType_tlam_inv ha
      obtain ⟨hU, hR⟩ := sub_all_inv hsubAll
      subst hU
      have hbody2 : HasType (U₁ :: Δ) (Γ.map (shiftTy 1 0)) _ R₂ := HasType.sub hbody hR
      have hinst := hasType_substTy0 hSU hbody2
      rw [map_substTy0_shiftTy1 S Γ] at hinst
      exact HasType.sub hinst hsubT
  | recStep _ _ ih =>
      obtain ⟨fs, hlbls, hfields, hsub⟩ := hasType_recTerm_inv ht
      exact HasType.sub (preservation_recStep hlbls hfields (fun R he => ih he)) hsub
  | projCong _ ih =>
      obtain ⟨fs, R, ha, hlook, hsub⟩ := hasType_proj_inv ht
      exact HasType.sub (HasType.proj (ih ha) hlook) hsub
  | projBeta _ hterm =>
      obtain ⟨fs₂, R₂, ha, hlook₂, hsubT⟩ := hasType_proj_inv ht
      obtain ⟨fs₁, hlbls, hfields, hsubRec⟩ := hasType_recTerm_inv ha
      obtain ⟨R₁, hlook₁, hsubR⟩ := sub_record_inv hsubRec _ _ hlook₂
      obtain ⟨i, e, he, hR₁, hterm'⟩ := record_lookup_sync hlbls hlook₁
      rw [hterm, Option.some.injEq] at hterm'
      subst hterm'
      exact HasType.sub (hfields i _ R₁ he hR₁) (Sub.trans hsubR hsubT)
  | packCong _ ih =>
      obtain ⟨U, B, hE, hWU, hv, hsub⟩ := hasType_pack_inv ht
      subst hE
      exact HasType.sub (HasType.pack hWU (ih hv)) hsub
  | unpackCong _ ih =>
      obtain ⟨U, B, R, h1, h2, hsub⟩ := hasType_unpack_inv ht
      exact HasType.sub (HasType.unpack (ih h1) h2) hsub
  | @unpackBeta W _ _ _ _ =>
      obtain ⟨U, B, R, h1, h2, hsubT⟩ := hasType_unpack_inv ht
      obtain ⟨U', B', hE, hWU', hv, hsubEx⟩ := hasType_pack_inv h1
      subst hE
      obtain ⟨hU, hB⟩ := sub_exists_inv hsubEx
      subst hU
      have hsubB := sub_substTy0 hWU' hB
      have hv' : HasType Δ Γ _ (substTy0 W B) := HasType.sub hv hsubB
      have h2' := hasType_substTy0 hWU' h2
      simp only [List.map_cons, map_substTy0_shiftTy1 W Γ, substTy0_shiftTy1] at h2'
      exact HasType.sub (hasType_substTerm0 hv' h2') hsubT

/-- Multi-step Subject Reduction / Preservation (`cw85_preservation_star`). -/
theorem cw85_preservation_star {Δ : TyCtx} {Γ : TermCtx} {t t' : Term} {T : Ty}
    (ht : HasType Δ Γ t T) (hs : StepStar t t') : HasType Δ Γ t' T := by
  induction hs with
  | refl _ => exact ht
  | step h1 _ ih => exact ih (cw85_preservation ht h1)

/-- **Flagship Theorem 2c — Multi-Step Type Soundness (`cw85_type_soundness`):**
No closed well-typed Kernel `F_<:` program (`HasType [] [] t T`) can ever reduce to a `Stuck`
state (`¬ IsVal t' ∧ ¬ ∃ t'', Step t' t''`). -/
theorem cw85_type_soundness {t t' : Term} {T : Ty}
    (ht : HasType [] [] t T) (hs : StepStar t t') : ¬ Stuck t' := by
  intro ⟨hnotval, hnostep⟩
  have ht' : HasType [] [] t' T := cw85_preservation_star ht hs
  rcases cw85_progress ht' with hv | hstep
  · exact hnotval hv
  · exact hnostep hstep

end PNP.CW85BoundedQuantAndExistentialsCore
