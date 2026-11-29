/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# First-Order Sequent Calculus `LK` and Syntactic Herbrand Witness Extraction

This module formalizes classical first-order predicate sequent calculus (`FOLKProof allowCut`)
over arbitrary first-order functional and relational signatures (`FOSig`), equips it with
both Tarski model semantics (`FOStruct`, `evalFOTerm`, `satFOForm`, `satClassical`) and
truth-table propositional atom semantics (`FOAtom`, `evalPropAtoms`, `isPropTautology`), and
proves **Syntactic Herbrand's Theorem** (`cutFreeLK_extracts_herbrand_disjunction`) completely
constructively over `[propext, Quot.sound]` without `Classical.choice`.

## Architecture

1. **Section 1 — First-Order Signatures and Locally-Nameless Syntax (`FOSig`, `FOTerm`, `FOForm`):**
   - Defines arbitrary multi-arity functional/relational signatures `FOSig`, locally-nameless
     first-order terms `FOTerm` (separating bound de Bruijn indices `bvar` from free parameters /
     eigenvariables `fvar`), and first-order formulas `FOForm` with computable `DecidableEq`.
   - Defines syntactic complexity measures (`FOTerm.size`, `FOForm.size`, `sequentSize`,
     `FOForm.rank`), local closure (`lcAt`, `isLC`), capture-free quantifier opening (`openFOTerm`,
     `FOForm.openRec`, `FOForm.inst`), free-variable collection (`freeVars`), and prenex formula
     classifications (`isQF`, `isUnivPrenex`, `isExPrenex`).
2. **Section 2 — Classical First-Order Sequent Calculus `FOLKProof (allowCut : Bool)`:**
   - Formalizes Gentzen's multi-succedent sequent calculus `LK` with propositional left/right
     rules (`botL`, `topR`, `negL/R`, `conjL/R`, `disjL/R`, `implL/R`), explicit structural rules
     (`ax`, `weakL/R`, `contrL/R`, `permL/R`), quantifier rules (`allL` instantiating `t`, `allR`
     with fresh eigenvariable `y ∉ freeVars`, `exL` with fresh eigenvariable, `exR` instantiating
     `t`), and `cut` gated by `allowCut = true`.
   - Defines exact syntactic proof-complexity measures (`proofLines`, `proofSize`, `cutRank`)
     together with structural list-exchange combinators (`pullL`, `sinkLeft`, `copyFromL`) with
     exact line-count and symbol-size equations.
3. **Section 3 — Tarski Semantics, Propositional Atom Valuations, and `LK` Soundness:**
   - Defines first-order structures `FOStruct`, term evaluation `evalFOTerm`, standard Tarski
     satisfaction `satFOForm`, Gödel–Gentzen classical Tarski satisfaction `satClassical`
     (coinciding with `satFOForm` on all quantifier-free and universal-prenex formulas), and
     full `LK` soundness (`lk_sound_classical`, `lk_sound_univ_qf`, `lk_consistent`).
   - Defines propositional valuations over syntactic atoms (`FOAtom`, `evalPropAtoms`,
     `isPropTautology`) and proves that every quantifier-free propositional tautology holds in
     every `FOStruct` (`satFOForm_of_isPropTautology`).
4. **Section 4 — Syntactic Herbrand's Theorem (`cutFreeLK_extracts_herbrand_disjunction`):**
   - Defines explicit quantifier-instantiation chains `HerbrandInst` and certificates
     `HerbrandCertificate Γ Δ`.
   - Constructively extracts from any cut-free derivation `π : FOLKProof false Γ Δ` of a
     universal-to-existential sequent (`AllUnivPrenex Γ`, `AllExPrenex Δ`) finite lists of
     instantiated matrices (`extractHerbrand π`) and witness terms (`herbrandTerms π`) of length
     `≤ π.proofLines` (`≤ π.proofSize`) whose quantifier-free Herbrand implication
     `(⋀ instΓ) → (⋁ instΔ)` is both a truth-table propositional tautology and valid in every
     `FOStruct`.
   - Demonstrates non-vacuity on the classical two-witness disjunction
     `∀x (P(x) → Q(f(x))), ∀x (¬P(x) → Q(g(x))) ⊢ ∃y Q(y)` (`concrete_herbrand_two_witness_example`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HerbrandAndCutFreeLKCore

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  subst h₁; subst h₂; rfl

/-! ## Section 1: First-Order Signatures, Locally-Nameless Terms (`FOTerm`), and Formulas (`FOForm`) -/

/-- A first-order functional and relational signature with decidable symbol equality. Constants are
represented as function symbols of arity `0`. -/
structure FOSig where
  -- Type of function symbols.
  Func : Type
  -- Type of relation (predicate) symbols.
  Rel : Type
  -- Arity of each function symbol.
  funcArity : Func → Nat
  -- Arity of each relation symbol.
  relArity : Rel → Nat
  -- Decidable equality on function symbols.
  decEqFunc : DecidableEq Func
  -- Decidable equality on relation symbols.
  decEqRel : DecidableEq Rel

attribute [instance] FOSig.decEqFunc FOSig.decEqRel

/-- Locally-nameless first-order terms over `sig`: `bvar` indexes bound quantifier variables
(innermost binder = `0`), while `fvar` names free parameters / eigenvariables. -/
inductive FOTerm (sig : FOSig) : Type
  | bvar (idx : Nat) : FOTerm sig
  | fvar (name : Nat) : FOTerm sig
  | func (f : sig.Func) (args : List (FOTerm sig)) : FOTerm sig

mutual
  /-- Structural decidable equality on `FOTerm sig`. -/
  def foTermDecEq {sig : FOSig} : (t₁ t₂ : FOTerm sig) → Decidable (t₁ = t₂)
    | .bvar i, .bvar j =>
        if h : i = j then isTrue (congrArg FOTerm.bvar h)
        else isFalse (fun e => h (FOTerm.bvar.inj e))
    | .fvar x, .fvar y =>
        if h : x = y then isTrue (congrArg FOTerm.fvar h)
        else isFalse (fun e => h (FOTerm.fvar.inj e))
    | .func f₁ a₁, .func f₂ a₂ =>
        if hf : f₁ = f₂ then
          match foTermListDecEq a₁ a₂ with
          | isTrue ha => isTrue (by rw [hf, ha])
          | isFalse ha => isFalse (fun e => ha (FOTerm.func.inj e).2)
        else
          isFalse (fun e => hf (FOTerm.func.inj e).1)
    | .bvar _, .fvar _ | .bvar _, .func _ _
    | .fvar _, .bvar _ | .fvar _, .func _ _
    | .func _ _, .bvar _ | .func _ _, .fvar _ => isFalse (fun e => nomatch e)

  /-- Structural decidable equality on lists of `FOTerm sig`. -/
  def foTermListDecEq {sig : FOSig} : (l₁ l₂ : List (FOTerm sig)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | t₁ :: ts₁, t₂ :: ts₂ =>
        match foTermDecEq t₁ t₂, foTermListDecEq ts₁ ts₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
        | isFalse h₁, _ => isFalse (fun e => h₁ (List.cons.inj e).1)
        | _, isFalse h₂ => isFalse (fun e => h₂ (List.cons.inj e).2)
    | [], _ :: _ | _ :: _, [] => isFalse (fun e => nomatch e)
end

instance instDecidableEqFOTerm {sig : FOSig} : DecidableEq (FOTerm sig) := foTermDecEq

/-- Locally-nameless first-order formulas over `sig`. Quantifiers `all` and `ex` bind `bvar 0`. -/
inductive FOForm (sig : FOSig) : Type
  | bot : FOForm sig
  | top : FOForm sig
  | rel (r : sig.Rel) (args : List (FOTerm sig)) : FOForm sig
  | neg (φ : FOForm sig) : FOForm sig
  | conj (φ ψ : FOForm sig) : FOForm sig
  | disj (φ ψ : FOForm sig) : FOForm sig
  | impl (φ ψ : FOForm sig) : FOForm sig
  | all (φ : FOForm sig) : FOForm sig
  | ex (φ : FOForm sig) : FOForm sig
  deriving DecidableEq

mutual
  /-- Syntactic symbol size of a `FOTerm`. -/
  def FOTerm.size {sig : FOSig} : FOTerm sig → Nat
    | .bvar _ => 1
    | .fvar _ => 1
    | .func _ args => 1 + termListSize args

  /-- Total syntactic symbol size of a list of `FOTerm`s. -/
  def termListSize {sig : FOSig} : List (FOTerm sig) → Nat
    | [] => 0
    | t :: ts => t.size + termListSize ts
end

/-- Every first-order term has positive syntactic size (`1 ≤ t.size`). -/
theorem foTerm_size_pos {sig : FOSig} : ∀ t : FOTerm sig, 1 ≤ t.size
  | .bvar _ => Nat.le_refl 1
  | .fvar _ => Nat.le_refl 1
  | .func _ _ => Nat.le_add_right 1 _

/-- Syntactic symbol size of a `FOForm`. -/
def FOForm.size {sig : FOSig} : FOForm sig → Nat
  | .bot | .top => 1
  | .rel _ args => 1 + termListSize args
  | .neg φ => 1 + φ.size
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => 1 + φ.size + ψ.size
  | .all φ | .ex φ => 1 + φ.size

/-- Every first-order formula has positive syntactic size (`1 ≤ φ.size`). -/
theorem foForm_size_pos {sig : FOSig} : ∀ φ : FOForm sig, 1 ≤ φ.size
  | .bot | .top => Nat.le_refl 1
  | .rel _ _ => Nat.le_add_right 1 _
  | .neg _ | .all _ | .ex _ => Nat.le_add_right 1 _
  | .conj _ _ | .disj _ _ | .impl _ _ => by
      simp only [FOForm.size]; omega

/-- Total syntactic symbol size of a list of formulas. -/
def formListSize {sig : FOSig} : List (FOForm sig) → Nat
  | [] => 0
  | φ :: φs => φ.size + formListSize φs

/-- `formListSize` distributes additively over list concatenation. -/
@[simp] theorem formListSize_append {sig : FOSig} (l₁ l₂ : List (FOForm sig)) :
    formListSize (l₁ ++ l₂) = formListSize l₁ + formListSize l₂ := by
  induction l₁ with
  | nil => simp [formListSize]
  | cons φ l₁ ih =>
      simp only [List.cons_append, formListSize, ih]
      omega

/-- Total syntactic symbol size of a sequent `Γ ⊢ Δ`. -/
def sequentSize {sig : FOSig} (Γ Δ : List (FOForm sig)) : Nat :=
  formListSize Γ + formListSize Δ

/-- Logical complexity degree (`rank`) of a `FOForm`, used to define Gentzen `cutRank`. -/
def FOForm.rank {sig : FOSig} : FOForm sig → Nat
  | .bot | .top | .rel _ _ => 0
  | .neg φ | .all φ | .ex φ => φ.rank + 1
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => Nat.max φ.rank ψ.rank + 1

mutual
  /-- Checks whether all bound variables in `t` have index strictly below `k`. -/
  def FOTerm.lcAt {sig : FOSig} (k : Nat) : FOTerm sig → Bool
    | .bvar i => decide (i < k)
    | .fvar _ => true
    | .func _ args => termListLcAt k args

  /-- Checks whether all terms in a list satisfy `lcAt k`. -/
  def termListLcAt {sig : FOSig} (k : Nat) : List (FOTerm sig) → Bool
    | [] => true
    | t :: ts => t.lcAt k && termListLcAt k ts
end

/-- A term is locally closed (`isLC`) when it contains no unbound de Bruijn indices (`lcAt 0`). -/
def FOTerm.isLC {sig : FOSig} (t : FOTerm sig) : Bool := t.lcAt 0

/-- Checks whether all bound variables in a formula are bound within binder depth `k`. -/
def FOForm.lcAt {sig : FOSig} (k : Nat) : FOForm sig → Bool
  | .bot | .top => true
  | .rel _ args => termListLcAt k args
  | .neg φ => φ.lcAt k
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => φ.lcAt k && ψ.lcAt k
  | .all φ | .ex φ => φ.lcAt (k + 1)

/-- A formula is locally closed (`isLC`) when it contains no dangling bound indices (`lcAt 0`). -/
def FOForm.isLC {sig : FOSig} (φ : FOForm sig) : Bool := φ.lcAt 0

mutual
  /-- Monotonicity of `FOTerm.lcAt` in the binder depth bound. -/
  theorem foTerm_lcAt_mono {sig : FOSig} {k m : Nat} (hkm : k ≤ m) :
      (t : FOTerm sig) → t.lcAt k = true → t.lcAt m = true
    | .bvar i, h => by
        simp only [FOTerm.lcAt, decide_eq_true_eq] at h ⊢
        omega
    | .fvar _, _ => rfl
    | .func _ args, h => termList_lcAt_mono hkm args h

  /-- Monotonicity of `termListLcAt` in the binder depth bound. -/
  theorem termList_lcAt_mono {sig : FOSig} {k m : Nat} (hkm : k ≤ m) :
      (ts : List (FOTerm sig)) → termListLcAt k ts = true → termListLcAt m ts = true
    | [], _ => rfl
    | t :: ts, h => by
        simp only [termListLcAt, Bool.and_eq_true] at h ⊢
        exact ⟨foTerm_lcAt_mono hkm t h.1, termList_lcAt_mono hkm ts h.2⟩
end

/-- Monotonicity of `FOForm.lcAt` in the binder depth bound. -/
theorem foForm_lcAt_mono {sig : FOSig} :
    ∀ (φ : FOForm sig) {k m : Nat}, k ≤ m → φ.lcAt k = true → φ.lcAt m = true
  | .bot, _, _, _, _ | .top, _, _, _, _ => rfl
  | .rel _ args, _, _, hkm, h => termList_lcAt_mono hkm args h
  | .neg φ, _, _, hkm, h => foForm_lcAt_mono φ hkm h
  | .conj φ ψ, _, _, hkm, h | .disj φ ψ, _, _, hkm, h | .impl φ ψ, _, _, hkm, h => by
      simp only [FOForm.lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨foForm_lcAt_mono φ hkm h.1, foForm_lcAt_mono ψ hkm h.2⟩
  | .all φ, _, _, hkm, h | .ex φ, _, _, hkm, h =>
      foForm_lcAt_mono φ (Nat.add_le_add_right hkm 1) h

mutual
  /-- Opens bound variable `k` in a `FOTerm` with term `u`, decrementing indices `> k`. -/
  def openFOTerm {sig : FOSig} (k : Nat) (u : FOTerm sig) : FOTerm sig → FOTerm sig
    | .bvar i =>
        if i < k then .bvar i
        else if i = k then u
        else .bvar (i - 1)
    | .fvar x => .fvar x
    | .func f args => .func f (openRecTermList k u args)

  /-- Opens bound variable `k` across a list of `FOTerm`s. -/
  def openRecTermList {sig : FOSig} (k : Nat) (u : FOTerm sig) :
      List (FOTerm sig) → List (FOTerm sig)
    | [] => []
    | t :: ts => openFOTerm k u t :: openRecTermList k u ts
end

/-- Dot-notation wrapper `t.openRec k u` for `openFOTerm k u t`. -/
abbrev FOTerm.openRec {sig : FOSig} (t : FOTerm sig) (k : Nat) (u : FOTerm sig) : FOTerm sig :=
  openFOTerm k u t

/-- Opens bound variable `k` in a `FOForm` with term `u`, incrementing `k` under quantifiers. -/
def FOForm.openRec {sig : FOSig} (φ : FOForm sig) (k : Nat) (u : FOTerm sig) : FOForm sig :=
  match φ with
  | .bot => .bot
  | .top => .top
  | .rel r args => .rel r (openRecTermList k u args)
  | .neg ψ => .neg (ψ.openRec k u)
  | .conj ψ χ => .conj (ψ.openRec k u) (χ.openRec k u)
  | .disj ψ χ => .disj (ψ.openRec k u) (χ.openRec k u)
  | .impl ψ χ => .impl (ψ.openRec k u) (χ.openRec k u)
  | .all ψ => .all (ψ.openRec (k + 1) u)
  | .ex ψ => .ex (ψ.openRec (k + 1) u)

/-- Instantiates outermost bound variable `bvar 0` of `φ` with term `u`. -/
def FOForm.inst {sig : FOSig} (u : FOTerm sig) (φ : FOForm sig) : FOForm sig :=
  φ.openRec 0 u

/-- Logical `rank` is invariant under `openRec` (since terms live inside atomic `rel` nodes). -/
@[simp] theorem foForm_rank_openRec {sig : FOSig} :
    ∀ (φ : FOForm sig) (k : Nat) (u : FOTerm sig), (φ.openRec k u).rank = φ.rank
  | .bot, _, _ | .top, _, _ | .rel _ _, _, _ => rfl
  | .neg φ, k, u => congrArg (· + 1) (foForm_rank_openRec φ k u)
  | .all φ, k, u | .ex φ, k, u => congrArg (· + 1) (foForm_rank_openRec φ (k + 1) u)
  | .conj φ ψ, k, u | .disj φ ψ, k, u | .impl φ ψ, k, u => by
      simp only [FOForm.openRec, FOForm.rank, foForm_rank_openRec φ k u, foForm_rank_openRec ψ k u]

mutual
  /-- Opening at binder depth `k ≥ m` leaves any `m`-locally-closed `FOTerm` unchanged. -/
  theorem foTerm_openRec_of_lcAt {sig : FOSig} (u : FOTerm sig) {m k : Nat} (hmk : m ≤ k) :
      (t : FOTerm sig) → t.lcAt m = true → openFOTerm k u t = t
    | .bvar i, h => by
        simp only [FOTerm.lcAt, decide_eq_true_eq] at h
        have hik : i < k := Nat.lt_of_lt_of_le h hmk
        simp only [openFOTerm, hik, ↓reduceIte]
    | .fvar _, _ => rfl
    | .func f args, h => congrArg (FOTerm.func f) (termList_openRec_of_lcAt u hmk args h)

  /-- Opening at binder depth `k ≥ m` leaves any `m`-locally-closed term list unchanged. -/
  theorem termList_openRec_of_lcAt {sig : FOSig} (u : FOTerm sig) {m k : Nat} (hmk : m ≤ k) :
      (ts : List (FOTerm sig)) → termListLcAt m ts = true → openRecTermList k u ts = ts
    | [], _ => rfl
    | t :: ts, h => by
        simp only [termListLcAt, Bool.and_eq_true] at h
        simp only [openRecTermList, foTerm_openRec_of_lcAt u hmk t h.1,
          termList_openRec_of_lcAt u hmk ts h.2]
end

/-- Opening at binder depth `k ≥ m` leaves any `m`-locally-closed `FOForm` unchanged. -/
theorem foForm_openRec_of_lcAt {sig : FOSig} (u : FOTerm sig) :
    ∀ (φ : FOForm sig) {m k : Nat}, m ≤ k → φ.lcAt m = true → φ.openRec k u = φ
  | .bot, _, _, _, _ | .top, _, _, _, _ => rfl
  | .rel r args, _, _, hmk, h =>
      congrArg (FOForm.rel r) (termList_openRec_of_lcAt u hmk args h)
  | .neg φ, _, _, hmk, h => congrArg FOForm.neg (foForm_openRec_of_lcAt u φ hmk h)
  | .conj φ ψ, _, _, hmk, h => by
      simp only [FOForm.lcAt, Bool.and_eq_true] at h
      exact congr2 FOForm.conj
        (foForm_openRec_of_lcAt u φ hmk h.1) (foForm_openRec_of_lcAt u ψ hmk h.2)
  | .disj φ ψ, _, _, hmk, h => by
      simp only [FOForm.lcAt, Bool.and_eq_true] at h
      exact congr2 FOForm.disj
        (foForm_openRec_of_lcAt u φ hmk h.1) (foForm_openRec_of_lcAt u ψ hmk h.2)
  | .impl φ ψ, _, _, hmk, h => by
      simp only [FOForm.lcAt, Bool.and_eq_true] at h
      exact congr2 FOForm.impl
        (foForm_openRec_of_lcAt u φ hmk h.1) (foForm_openRec_of_lcAt u ψ hmk h.2)
  | .all φ, _, _, hmk, h =>
      congrArg FOForm.all (foForm_openRec_of_lcAt u φ (Nat.add_le_add_right hmk 1) h)
  | .ex φ, _, _, hmk, h =>
      congrArg FOForm.ex (foForm_openRec_of_lcAt u φ (Nat.add_le_add_right hmk 1) h)

mutual
  /-- Opening `bvar k` with a `k`-locally-closed term reduces `lcAt (k + 1)` to `lcAt k` on terms. -/
  theorem foTerm_lcAt_openRec {sig : FOSig} (k : Nat) {u : FOTerm sig} (hu : u.lcAt k = true) :
      (t : FOTerm sig) → t.lcAt (k + 1) = true → (openFOTerm k u t).lcAt k = true
    | .bvar i, h => by
        simp only [FOTerm.lcAt, decide_eq_true_eq] at h
        simp only [openFOTerm]
        rcases Decidable.em (i < k) with hlt | hnlt
        · simp only [hlt, ↓reduceIte, FOTerm.lcAt, decide_eq_true_eq]
        · rcases Decidable.em (i = k) with heq | hne'
          · simp only [hnlt, heq, Nat.lt_irrefl, ↓reduceIte, hu]
          · simp only [hnlt, hne', ↓reduceIte, FOTerm.lcAt, decide_eq_true_eq]
            omega
    | .fvar _, _ => rfl
    | .func _ args, h => termList_lcAt_openRec k hu args h

  /-- Opening `bvar k` reduces `lcAt (k + 1)` to `lcAt k` on term lists. -/
  theorem termList_lcAt_openRec {sig : FOSig} (k : Nat) {u : FOTerm sig} (hu : u.lcAt k = true) :
      (ts : List (FOTerm sig)) →
        termListLcAt (k + 1) ts = true → termListLcAt k (openRecTermList k u ts) = true
    | [], _ => rfl
    | t :: ts, h => by
        simp only [termListLcAt, Bool.and_eq_true] at h
        simp only [openRecTermList, termListLcAt, Bool.and_eq_true]
        exact ⟨foTerm_lcAt_openRec k hu t h.1, termList_lcAt_openRec k hu ts h.2⟩
end

/-- Opening `bvar k` with a `k`-locally-closed term reduces `lcAt (k + 1)` to `lcAt k` on formulas. -/
theorem foForm_lcAt_openRec {sig : FOSig} :
    ∀ (φ : FOForm sig) (k : Nat) {u : FOTerm sig},
      u.lcAt k = true → φ.lcAt (k + 1) = true → (φ.openRec k u).lcAt k = true
  | .bot, _, _, _, _ | .top, _, _, _, _ => rfl
  | .rel _ args, k, _, hu, h => termList_lcAt_openRec k hu args h
  | .neg φ, k, _, hu, h => foForm_lcAt_openRec φ k hu h
  | .conj φ ψ, k, _, hu, h | .disj φ ψ, k, _, hu, h | .impl φ ψ, k, _, hu, h => by
      simp only [FOForm.lcAt, Bool.and_eq_true] at h
      simp only [FOForm.openRec, FOForm.lcAt, Bool.and_eq_true]
      exact ⟨foForm_lcAt_openRec φ k hu h.1, foForm_lcAt_openRec ψ k hu h.2⟩
  | .all φ, k, _, hu, h | .ex φ, k, _, hu, h =>
      foForm_lcAt_openRec φ (k + 1) (foTerm_lcAt_mono (Nat.le_succ k) _ hu) h

mutual
  /-- Collects all free variable names (`fvar x`) occurring in a `FOTerm`. -/
  def FOTerm.freeVars {sig : FOSig} : FOTerm sig → List Nat
    | .bvar _ => []
    | .fvar x => [x]
    | .func _ args => termListFreeVars args

  /-- Collects all free variable names occurring in a list of `FOTerm`s. -/
  def termListFreeVars {sig : FOSig} : List (FOTerm sig) → List Nat
    | [] => []
    | t :: ts => t.freeVars ++ termListFreeVars ts
end

/-- Collects all free variable names (`fvar x`) occurring in a `FOForm`. -/
def FOForm.freeVars {sig : FOSig} : FOForm sig → List Nat
  | .bot | .top => []
  | .rel _ args => termListFreeVars args
  | .neg φ | .all φ | .ex φ => φ.freeVars
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => φ.freeVars ++ ψ.freeVars

mutual
  /-- Free variables of `openFOTerm k u t` come from `t.freeVars` or `u.freeVars`. -/
  theorem mem_foTerm_freeVars_openRec {sig : FOSig} (k : Nat) (u : FOTerm sig) {x : Nat} :
      ∀ (t : FOTerm sig), x ∈ (openFOTerm k u t).freeVars → x ∈ t.freeVars ∨ x ∈ u.freeVars
    | .bvar i, h => by
        simp only [openFOTerm] at h
        rcases Decidable.em (i < k) with hlt | hnlt
        · simp only [hlt, ↓reduceIte] at h; cases h
        · rcases Decidable.em (i = k) with heq | hne
          · simp only [hnlt, heq, Nat.lt_irrefl, ↓reduceIte] at h
            exact Or.inr h
          · simp only [hnlt, hne, ↓reduceIte] at h
            cases h
    | .fvar _, h => Or.inl h
    | .func _ args, h => mem_termList_freeVars_openRec k u args h

  /-- Free variables of `openRecTermList k u ts` come from `ts` or `u`. -/
  theorem mem_termList_freeVars_openRec {sig : FOSig} (k : Nat) (u : FOTerm sig) {x : Nat} :
      ∀ (ts : List (FOTerm sig)),
        x ∈ termListFreeVars (openRecTermList k u ts) →
        x ∈ termListFreeVars ts ∨ x ∈ u.freeVars
    | [], h => nomatch h
    | t :: ts, h => by
        simp only [openRecTermList, termListFreeVars, List.mem_append] at h ⊢
        rcases h with h₁ | h₂
        · exact (mem_foTerm_freeVars_openRec k u t h₁).elim (Or.inl ∘ Or.inl) Or.inr
        · exact (mem_termList_freeVars_openRec k u ts h₂).elim (Or.inl ∘ Or.inr) Or.inr
end

/-- Free variables of `φ.openRec k u` come from `φ.freeVars` or `u.freeVars`. -/
theorem mem_foForm_freeVars_openRec {sig : FOSig} {x : Nat} :
    ∀ (φ : FOForm sig) (k : Nat) (u : FOTerm sig),
      x ∈ (φ.openRec k u).freeVars → x ∈ φ.freeVars ∨ x ∈ u.freeVars
  | .bot, _, _, h | .top, _, _, h => nomatch h
  | .rel _ args, k, u, h => mem_termList_freeVars_openRec k u args h
  | .neg φ, k, u, h => mem_foForm_freeVars_openRec φ k u h
  | .conj φ ψ, k, u, h | .disj φ ψ, k, u, h | .impl φ ψ, k, u, h => by
      simp only [FOForm.openRec, FOForm.freeVars, List.mem_append] at h ⊢
      rcases h with h₁ | h₂
      · exact (mem_foForm_freeVars_openRec φ k u h₁).elim (Or.inl ∘ Or.inl) Or.inr
      · exact (mem_foForm_freeVars_openRec ψ k u h₂).elim (Or.inl ∘ Or.inr) Or.inr
  | .all φ, k, u, h | .ex φ, k, u, h =>
      mem_foForm_freeVars_openRec φ (k + 1) u h

/-- Checks whether a `FOForm` is quantifier-free (`all`- and `ex`-free). -/
def FOForm.isQF {sig : FOSig} : FOForm sig → Bool
  | .bot | .top | .rel _ _ => true
  | .neg φ => φ.isQF
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => φ.isQF && ψ.isQF
  | .all _ | .ex _ => false

/-- Checks whether a `FOForm` is prenex universal (`∀ x₁ ... ∀ x_k, θ` with quantifier-free `θ`,
including `k = 0`). -/
def FOForm.isUnivPrenex {sig : FOSig} : FOForm sig → Bool
  | .all φ => φ.isUnivPrenex
  | φ => φ.isQF

/-- Checks whether a `FOForm` is prenex existential (`∃ y₁ ... ∃ y_m, ψ` with quantifier-free `ψ`,
including `m = 0`). -/
def FOForm.isExPrenex {sig : FOSig} : FOForm sig → Bool
  | .ex φ => φ.isExPrenex
  | φ => φ.isQF

/-- Every quantifier-free formula is prenex universal. -/
theorem isUnivPrenex_of_isQF {sig : FOSig} {φ : FOForm sig} (h : φ.isQF = true) :
    φ.isUnivPrenex = true := by
  cases φ <;> simp_all [FOForm.isQF, FOForm.isUnivPrenex]

/-- Every quantifier-free formula is prenex existential. -/
theorem isExPrenex_of_isQF {sig : FOSig} {φ : FOForm sig} (h : φ.isQF = true) :
    φ.isExPrenex = true := by
  cases φ <;> simp_all [FOForm.isQF, FOForm.isExPrenex]

/-- Any formula that is simultaneously prenex universal and prenex existential is quantifier-free. -/
theorem isQF_of_univ_and_ex {sig : FOSig} {φ : FOForm sig}
    (hu : φ.isUnivPrenex = true) (he : φ.isExPrenex = true) : φ.isQF = true := by
  cases φ <;> simp_all [FOForm.isQF, FOForm.isUnivPrenex, FOForm.isExPrenex]

/-- Quantifier opening preserves `isQF`. -/
@[simp] theorem isQF_openRec {sig : FOSig} :
    ∀ (φ : FOForm sig) (k : Nat) (u : FOTerm sig), (φ.openRec k u).isQF = φ.isQF
  | .bot, _, _ | .top, _, _ | .rel _ _, _, _ | .all _, _, _ | .ex _, _, _ => rfl
  | .neg φ, k, u => isQF_openRec φ k u
  | .conj φ ψ, k, u | .disj φ ψ, k, u | .impl φ ψ, k, u => by
      simp only [FOForm.openRec, FOForm.isQF, isQF_openRec φ k u, isQF_openRec ψ k u]

/-- Quantifier opening preserves `isUnivPrenex`. -/
@[simp] theorem isUnivPrenex_openRec {sig : FOSig} :
    ∀ (φ : FOForm sig) (k : Nat) (u : FOTerm sig), (φ.openRec k u).isUnivPrenex = φ.isUnivPrenex
  | .all φ, k, u => isUnivPrenex_openRec φ (k + 1) u
  | .bot, _, _ | .top, _, _ | .rel _ _, _, _ | .ex _, _, _ => rfl
  | .neg φ, k, u => isQF_openRec φ k u
  | .conj φ ψ, k, u | .disj φ ψ, k, u | .impl φ ψ, k, u => by
      simp only [FOForm.openRec, FOForm.isUnivPrenex, FOForm.isQF,
        isQF_openRec φ k u, isQF_openRec ψ k u]

/-- Quantifier opening preserves `isExPrenex`. -/
@[simp] theorem isExPrenex_openRec {sig : FOSig} :
    ∀ (φ : FOForm sig) (k : Nat) (u : FOTerm sig), (φ.openRec k u).isExPrenex = φ.isExPrenex
  | .ex φ, k, u => isExPrenex_openRec φ (k + 1) u
  | .bot, _, _ | .top, _, _ | .rel _ _, _, _ | .all _, _, _ => rfl
  | .neg φ, k, u => isQF_openRec φ k u
  | .conj φ ψ, k, u | .disj φ ψ, k, u | .impl φ ψ, k, u => by
      simp only [FOForm.openRec, FOForm.isExPrenex, FOForm.isQF,
        isQF_openRec φ k u, isQF_openRec ψ k u]

/-- Predicate asserting that every formula in a list is prenex universal. -/
def AllUnivPrenex {sig : FOSig} (Γ : List (FOForm sig)) : Prop :=
  ∀ φ ∈ Γ, φ.isUnivPrenex = true

/-- Predicate asserting that every formula in a list is prenex existential. -/
def AllExPrenex {sig : FOSig} (Δ : List (FOForm sig)) : Prop :=
  ∀ ψ ∈ Δ, ψ.isExPrenex = true

/-! ## Section 2: First-Order Sequent Calculus `FOLKProof (allowCut : Bool)` and Metrics -/

/-- Gentzen's classical first-order sequent calculus `LK`, parameterized by `allowCut : Bool`.
When `allowCut = false`, the `cut` rule is uninhabited (strictly cut-free `LK`). -/
inductive FOLKProof {sig : FOSig} (allowCut : Bool) :
    List (FOForm sig) → List (FOForm sig) → Type
  | ax {Γ Δ : List (FOForm sig)} (i : Fin Γ.length) (j : Fin Δ.length)
      (heq : Γ.get i = Δ.get j) : FOLKProof allowCut Γ Δ
  | botL {Γ Δ : List (FOForm sig)} (i : Fin Γ.length)
      (hbot : Γ.get i = .bot) : FOLKProof allowCut Γ Δ
  | topR {Γ Δ : List (FOForm sig)} (j : Fin Δ.length)
      (htop : Δ.get j = .top) : FOLKProof allowCut Γ Δ
  | weakL {Γ Δ : List (FOForm sig)} (φ : FOForm sig)
      (d : FOLKProof allowCut Γ Δ) : FOLKProof allowCut (φ :: Γ) Δ
  | weakR {Γ Δ : List (FOForm sig)} (φ : FOForm sig)
      (d : FOLKProof allowCut Γ Δ) : FOLKProof allowCut Γ (φ :: Δ)
  | contrL {Γ Δ : List (FOForm sig)} (φ : FOForm sig)
      (d : FOLKProof allowCut (φ :: φ :: Γ) Δ) : FOLKProof allowCut (φ :: Γ) Δ
  | contrR {Γ Δ : List (FOForm sig)} (φ : FOForm sig)
      (d : FOLKProof allowCut Γ (φ :: φ :: Δ)) : FOLKProof allowCut Γ (φ :: Δ)
  | permL {Δ : List (FOForm sig)} (Γ₁ : List (FOForm sig)) (φ ψ : FOForm sig)
      (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (Γ₁ ++ φ :: ψ :: Γ₂) Δ) :
      FOLKProof allowCut (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | permR {Γ : List (FOForm sig)} (Δ₁ : List (FOForm sig)) (φ ψ : FOForm sig)
      (Δ₂ : List (FOForm sig))
      (d : FOLKProof allowCut Γ (Δ₁ ++ φ :: ψ :: Δ₂)) :
      FOLKProof allowCut Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | negL {Γ Δ : List (FOForm sig)} (φ : FOForm sig)
      (d : FOLKProof allowCut Γ (φ :: Δ)) : FOLKProof allowCut (.neg φ :: Γ) Δ
  | negR {Γ Δ : List (FOForm sig)} (φ : FOForm sig)
      (d : FOLKProof allowCut (φ :: Γ) Δ) : FOLKProof allowCut Γ (.neg φ :: Δ)
  | conjL {Γ Δ : List (FOForm sig)} (φ ψ : FOForm sig)
      (d : FOLKProof allowCut (φ :: ψ :: Γ) Δ) : FOLKProof allowCut (.conj φ ψ :: Γ) Δ
  | conjR {Γ Δ : List (FOForm sig)} (φ ψ : FOForm sig)
      (d₁ : FOLKProof allowCut Γ (φ :: Δ))
      (d₂ : FOLKProof allowCut Γ (ψ :: Δ)) : FOLKProof allowCut Γ (.conj φ ψ :: Δ)
  | disjL {Γ Δ : List (FOForm sig)} (φ ψ : FOForm sig)
      (d₁ : FOLKProof allowCut (φ :: Γ) Δ)
      (d₂ : FOLKProof allowCut (ψ :: Γ) Δ) : FOLKProof allowCut (.disj φ ψ :: Γ) Δ
  | disjR {Γ Δ : List (FOForm sig)} (φ ψ : FOForm sig)
      (d : FOLKProof allowCut Γ (φ :: ψ :: Δ)) : FOLKProof allowCut Γ (.disj φ ψ :: Δ)
  | implL {Γ Δ : List (FOForm sig)} (φ ψ : FOForm sig)
      (d₁ : FOLKProof allowCut Γ (φ :: Δ))
      (d₂ : FOLKProof allowCut (ψ :: Γ) Δ) : FOLKProof allowCut (.impl φ ψ :: Γ) Δ
  | implR {Γ Δ : List (FOForm sig)} (φ ψ : FOForm sig)
      (d : FOLKProof allowCut (φ :: Γ) (ψ :: Δ)) : FOLKProof allowCut Γ (.impl φ ψ :: Δ)
  | allL {Γ Δ : List (FOForm sig)} (φ : FOForm sig) (t : FOTerm sig) (ht : t.isLC = true)
      (d : FOLKProof allowCut (φ.inst t :: Γ) Δ) : FOLKProof allowCut (.all φ :: Γ) Δ
  | allR {Γ Δ : List (FOForm sig)} (φ : FOForm sig) (y : Nat)
      (hyΓ : ∀ γ ∈ Γ, y ∉ γ.freeVars) (hyΔ : ∀ δ ∈ Δ, y ∉ δ.freeVars)
      (hyφ : y ∉ φ.freeVars)
      (d : FOLKProof allowCut Γ (φ.inst (.fvar y) :: Δ)) : FOLKProof allowCut Γ (.all φ :: Δ)
  | exL {Γ Δ : List (FOForm sig)} (φ : FOForm sig) (y : Nat)
      (hyΓ : ∀ γ ∈ Γ, y ∉ γ.freeVars) (hyΔ : ∀ δ ∈ Δ, y ∉ δ.freeVars)
      (hyφ : y ∉ φ.freeVars)
      (d : FOLKProof allowCut (φ.inst (.fvar y) :: Γ) Δ) : FOLKProof allowCut (.ex φ :: Γ) Δ
  | exR {Γ Δ : List (FOForm sig)} (φ : FOForm sig) (t : FOTerm sig) (ht : t.isLC = true)
      (d : FOLKProof allowCut Γ (φ.inst t :: Δ)) : FOLKProof allowCut Γ (.ex φ :: Δ)
  | cut {Γ Δ : List (FOForm sig)} (hcut : allowCut = true) (A : FOForm sig)
      (d₁ : FOLKProof allowCut Γ (A :: Δ))
      (d₂ : FOLKProof allowCut (A :: Γ) Δ) : FOLKProof allowCut Γ Δ

/-- Number of inference lines (sequent nodes) in an `FOLKProof` tree. -/
def FOLKProof.proofLines {sig : FOSig} {allowCut : Bool} :
    {Γ Δ : List (FOForm sig)} → FOLKProof allowCut Γ Δ → Nat
  | _, _, .ax _ _ _ | _, _, .botL _ _ | _, _, .topR _ _ => 1
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .permL _ _ _ _ d | _, _, .permR _ _ _ _ d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .conjL _ _ d | _, _, .disjR _ _ d
  | _, _, .implR _ _ d | _, _, .allL _ _ _ d | _, _, .allR _ _ _ _ _ d
  | _, _, .exL _ _ _ _ _ d | _, _, .exR _ _ _ d => d.proofLines + 1
  | _, _, .conjR _ _ d₁ d₂ | _, _, .disjL _ _ d₁ d₂
  | _, _, .implL _ _ d₁ d₂ | _, _, .cut _ _ d₁ d₂ => d₁.proofLines + d₂.proofLines + 1

/-- Total syntactic symbol size of an `FOLKProof` tree, summing `1 + sequentSize Γ' Δ'` across
every sequent node in the derivation. -/
def FOLKProof.proofSize {sig : FOSig} {allowCut : Bool} {Γ Δ : List (FOForm sig)}
    (π : FOLKProof allowCut Γ Δ) : Nat :=
  match π with
  | .ax _ _ _ | .botL _ _ | .topR _ _ => 1 + sequentSize Γ Δ
  | .weakL _ d | .weakR _ d | .contrL _ d | .contrR _ d
  | .permL _ _ _ _ d | .permR _ _ _ _ d
  | .negL _ d | .negR _ d | .conjL _ _ d | .disjR _ _ d
  | .implR _ _ d | .allL _ _ _ d | .allR _ _ _ _ _ d
  | .exL _ _ _ _ _ d | .exR _ _ _ d =>
      1 + sequentSize Γ Δ + d.proofSize
  | .conjR _ _ d₁ d₂ | .disjL _ _ d₁ d₂
  | .implL _ _ d₁ d₂ | .cut _ _ d₁ d₂ =>
      1 + sequentSize Γ Δ + d₁.proofSize + d₂.proofSize

/-- Maximum single-node sequent symbol weight `1 + sequentSize Γ' Δ'` across all nodes in `π`. -/
def FOLKProof.maxSeqNode {sig : FOSig} {allowCut : Bool} {Γ Δ : List (FOForm sig)}
    (π : FOLKProof allowCut Γ Δ) : Nat :=
  match π with
  | .ax _ _ _ | .botL _ _ | .topR _ _ => 1 + sequentSize Γ Δ
  | .weakL _ d | .weakR _ d | .contrL _ d | .contrR _ d
  | .permL _ _ _ _ d | .permR _ _ _ _ d
  | .negL _ d | .negR _ d | .conjL _ _ d | .disjR _ _ d
  | .implR _ _ d | .allL _ _ _ d | .allR _ _ _ _ _ d
  | .exL _ _ _ _ _ d | .exR _ _ _ d =>
      Nat.max (1 + sequentSize Γ Δ) d.maxSeqNode
  | .conjR _ _ d₁ d₂ | .disjL _ _ d₁ d₂
  | .implL _ _ d₁ d₂ | .cut _ _ d₁ d₂ =>
      Nat.max (1 + sequentSize Γ Δ) (Nat.max d₁.maxSeqNode d₂.maxSeqNode)

/-- Bounding `maxSeqNode` by `B` yields `π.proofSize ≤ π.proofLines * B`. -/
theorem FOLKProof.proofSize_le_proofLines_mul {sig : FOSig} {allowCut : Bool} {B : Nat} :
    ∀ {Γ Δ : List (FOForm sig)} (π : FOLKProof allowCut Γ Δ),
      π.maxSeqNode ≤ B → π.proofSize ≤ π.proofLines * B
  | _, _, .ax _ _ _, h | _, _, .botL _ _, h | _, _, .topR _ _, h => by
      simp only [FOLKProof.proofSize, FOLKProof.proofLines, Nat.one_mul]; exact h
  | _, _, .weakL _ d, h | _, _, .weakR _ d, h | _, _, .contrL _ d, h | _, _, .contrR _ d, h
  | _, _, .permL _ _ _ _ d, h | _, _, .permR _ _ _ _ d, h
  | _, _, .negL _ d, h | _, _, .negR _ d, h | _, _, .conjL _ _ d, h | _, _, .disjR _ _ d, h
  | _, _, .implR _ _ d, h | _, _, .allL _ _ _ d, h | _, _, .allR _ _ _ _ _ d, h
  | _, _, .exL _ _ _ _ _ d, h | _, _, .exR _ _ _ d, h => by
      simp only [FOLKProof.maxSeqNode, Nat.max_le] at h
      have ih := d.proofSize_le_proofLines_mul h.2
      simp only [FOLKProof.proofSize, FOLKProof.proofLines, Nat.add_mul, Nat.one_mul]
      omega
  | _, _, .conjR _ _ d₁ d₂, h | _, _, .disjL _ _ d₁ d₂, h
  | _, _, .implL _ _ d₁ d₂, h | _, _, .cut _ _ d₁ d₂, h => by
      simp only [FOLKProof.maxSeqNode, Nat.max_le] at h
      have ih₁ := d₁.proofSize_le_proofLines_mul h.2.1
      have ih₂ := d₂.proofSize_le_proofLines_mul h.2.2
      simp only [FOLKProof.proofSize, FOLKProof.proofLines, Nat.add_mul, Nat.one_mul]
      omega

/-- Gentzen `cutRank` of an `FOLKProof` (`0` if no cuts occur; otherwise `max (A.rank + 1)` over
all cut formulas `A` in the derivation). -/
def FOLKProof.cutRank {sig : FOSig} {allowCut : Bool} :
    {Γ Δ : List (FOForm sig)} → FOLKProof allowCut Γ Δ → Nat
  | _, _, .ax _ _ _ | _, _, .botL _ _ | _, _, .topR _ _ => 0
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .permL _ _ _ _ d | _, _, .permR _ _ _ _ d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .conjL _ _ d | _, _, .disjR _ _ d
  | _, _, .implR _ _ d | _, _, .allL _ _ _ d | _, _, .allR _ _ _ _ _ d
  | _, _, .exL _ _ _ _ _ d | _, _, .exR _ _ _ d => d.cutRank
  | _, _, .conjR _ _ d₁ d₂ | _, _, .disjL _ _ d₁ d₂ | _, _, .implL _ _ d₁ d₂ =>
      Nat.max d₁.cutRank d₂.cutRank
  | _, _, .cut _ A d₁ d₂ => Nat.max (A.rank + 1) (Nat.max d₁.cutRank d₂.cutRank)

/-- Every `FOLKProof` has at least one inference line (`1 ≤ π.proofLines`). -/
theorem FOLKProof.proofLines_pos {sig : FOSig} {allowCut : Bool} {Γ Δ : List (FOForm sig)}
    (π : FOLKProof allowCut Γ Δ) : 1 ≤ π.proofLines := by
  cases π <;> simp only [FOLKProof.proofLines] <;> omega

/-- Inference line count never exceeds full syntactic symbol size (`π.proofLines ≤ π.proofSize`). -/
theorem FOLKProof.proofLines_le_proofSize {sig : FOSig} {allowCut : Bool} :
    ∀ {Γ Δ : List (FOForm sig)} (π : FOLKProof allowCut Γ Δ), π.proofLines ≤ π.proofSize
  | _, _, .ax _ _ _ | _, _, .botL _ _ | _, _, .topR _ _ => by
      simp only [FOLKProof.proofLines, FOLKProof.proofSize]; omega
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .permL _ _ _ _ d | _, _, .permR _ _ _ _ d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .conjL _ _ d | _, _, .disjR _ _ d
  | _, _, .implR _ _ d | _, _, .allL _ _ _ d | _, _, .allR _ _ _ _ _ d
  | _, _, .exL _ _ _ _ _ d | _, _, .exR _ _ _ d => by
      have ih := d.proofLines_le_proofSize
      simp only [FOLKProof.proofLines, FOLKProof.proofSize]
      omega
  | _, _, .conjR _ _ d₁ d₂ | _, _, .disjL _ _ d₁ d₂
  | _, _, .implL _ _ d₁ d₂ | _, _, .cut _ _ d₁ d₂ => by
      have ih₁ := d₁.proofLines_le_proofSize
      have ih₂ := d₂.proofLines_le_proofSize
      simp only [FOLKProof.proofLines, FOLKProof.proofSize]
      omega

/-- Every cut-free `FOLKProof false` has `cutRank = 0`. -/
@[simp] theorem FOLKProof.cutRank_eq_zero_of_cutFree {sig : FOSig} :
    ∀ {Γ Δ : List (FOForm sig)} (π : FOLKProof false Γ Δ), π.cutRank = 0
  | _, _, .ax _ _ _ | _, _, .botL _ _ | _, _, .topR _ _ => rfl
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .permL _ _ _ _ d | _, _, .permR _ _ _ _ d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .conjL _ _ d | _, _, .disjR _ _ d
  | _, _, .implR _ _ d | _, _, .allL _ _ _ d | _, _, .allR _ _ _ _ _ d
  | _, _, .exL _ _ _ _ _ d | _, _, .exR _ _ _ d => d.cutRank_eq_zero_of_cutFree
  | _, _, .conjR _ _ d₁ d₂ | _, _, .disjL _ _ d₁ d₂ | _, _, .implL _ _ d₁ d₂ => by
      simp only [FOLKProof.cutRank, d₁.cutRank_eq_zero_of_cutFree, d₂.cutRank_eq_zero_of_cutFree]
      rfl
  | _, _, .cut hcut _ _ _ => nomatch hcut

/-- Embeds a cut-free `FOLKProof false` into `FOLKProof true` preserving `proofLines` and `proofSize`. -/
def FOLKProof.toAllowCut {sig : FOSig} :
    {Γ Δ : List (FOForm sig)} → FOLKProof false Γ Δ → FOLKProof true Γ Δ
  | _, _, .ax i j h => .ax i j h
  | _, _, .botL i h => .botL i h
  | _, _, .topR j h => .topR j h
  | _, _, .weakL φ d => .weakL φ d.toAllowCut
  | _, _, .weakR φ d => .weakR φ d.toAllowCut
  | _, _, .contrL φ d => .contrL φ d.toAllowCut
  | _, _, .contrR φ d => .contrR φ d.toAllowCut
  | _, _, .permL Γ₁ φ ψ Γ₂ d => .permL Γ₁ φ ψ Γ₂ d.toAllowCut
  | _, _, .permR Δ₁ φ ψ Δ₂ d => .permR Δ₁ φ ψ Δ₂ d.toAllowCut
  | _, _, .negL φ d => .negL φ d.toAllowCut
  | _, _, .negR φ d => .negR φ d.toAllowCut
  | _, _, .conjL φ ψ d => .conjL φ ψ d.toAllowCut
  | _, _, .conjR φ ψ d₁ d₂ => .conjR φ ψ d₁.toAllowCut d₂.toAllowCut
  | _, _, .disjL φ ψ d₁ d₂ => .disjL φ ψ d₁.toAllowCut d₂.toAllowCut
  | _, _, .disjR φ ψ d => .disjR φ ψ d.toAllowCut
  | _, _, .implL φ ψ d₁ d₂ => .implL φ ψ d₁.toAllowCut d₂.toAllowCut
  | _, _, .implR φ ψ d => .implR φ ψ d.toAllowCut
  | _, _, .allL φ t ht d => .allL φ t ht d.toAllowCut
  | _, _, .allR φ y h₁ h₂ h₃ d => .allR φ y h₁ h₂ h₃ d.toAllowCut
  | _, _, .exL φ y h₁ h₂ h₃ d => .exL φ y h₁ h₂ h₃ d.toAllowCut
  | _, _, .exR φ t ht d => .exR φ t ht d.toAllowCut
  | _, _, .cut hcut _ _ _ => nomatch hcut

/-- Immediate identity axiom on matching head formulas `φ :: Γ ⊢ φ :: Δ`. -/
def FOLKProof.axHead {sig : FOSig} {allowCut : Bool} (φ : FOForm sig)
    (Γ Δ : List (FOForm sig)) : FOLKProof allowCut (φ :: Γ) (φ :: Δ) :=
  .ax ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ rfl

/-- Casts the antecedent of an `FOLKProof` along a definitional/propositional list equality. -/
def FOLKProof.castL {sig : FOSig} {allowCut : Bool} {Γ₁ Γ₂ Δ : List (FOForm sig)}
    (h : Γ₁ = Γ₂) (d : FOLKProof allowCut Γ₁ Δ) : FOLKProof allowCut Γ₂ Δ :=
  h ▸ d

/-- `castL` preserves `proofLines`. -/
@[simp] theorem FOLKProof.proofLines_castL {sig : FOSig} {allowCut : Bool}
    {Γ₁ Γ₂ Δ : List (FOForm sig)} (h : Γ₁ = Γ₂) (d : FOLKProof allowCut Γ₁ Δ) :
    (d.castL h).proofLines = d.proofLines := by
  subst h; rfl

/-- `castL` preserves `proofSize`. -/
@[simp] theorem FOLKProof.proofSize_castL {sig : FOSig} {allowCut : Bool}
    {Γ₁ Γ₂ Δ : List (FOForm sig)} (h : Γ₁ = Γ₂) (d : FOLKProof allowCut Γ₁ Δ) :
    (d.castL h).proofSize = d.proofSize := by
  subst h; rfl

/-- `castL` preserves `cutRank`. -/
@[simp] theorem FOLKProof.cutRank_castL {sig : FOSig} {allowCut : Bool}
    {Γ₁ Γ₂ Δ : List (FOForm sig)} (h : Γ₁ = Γ₂) (d : FOLKProof allowCut Γ₁ Δ) :
    (d.castL h).cutRank = d.cutRank := by
  subst h; rfl

/-- Bubbles a formula `φ` from `pre ++ φ :: (Γ₁ ++ Γ₂)` to `pre ++ (Γ₁ ++ φ :: Γ₂)` via `permL`. -/
def FOLKProof.bubbleLeft {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)}
    (pre : List (FOForm sig)) :
    (Γ₁ : List (FOForm sig)) → (φ : FOForm sig) → (Γ₂ : List (FOForm sig)) →
    FOLKProof allowCut (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ →
    FOLKProof allowCut (pre ++ (Γ₁ ++ φ :: Γ₂)) Δ
  | [], _, _, d => d
  | ψ :: Γ₁, φ, Γ₂, d =>
      let d₁ : FOLKProof allowCut (pre ++ ψ :: φ :: (Γ₁ ++ Γ₂)) Δ :=
        .permL pre φ ψ (Γ₁ ++ Γ₂) d
      let d₂ : FOLKProof allowCut ((pre ++ [ψ]) ++ φ :: (Γ₁ ++ Γ₂)) Δ :=
        d₁.castL (by simp [List.append_assoc])
      (FOLKProof.bubbleLeft (pre ++ [ψ]) Γ₁ φ Γ₂ d₂).castL (by simp [List.append_assoc])

/-- Sinks a formula `φ` from `pre ++ (Γ₁ ++ φ :: Γ₂)` back to `pre ++ φ :: (Γ₁ ++ Γ₂)` via `permL`. -/
def FOLKProof.sinkLeft {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)}
    (pre : List (FOForm sig)) :
    (Γ₁ : List (FOForm sig)) → (φ : FOForm sig) → (Γ₂ : List (FOForm sig)) →
    FOLKProof allowCut (pre ++ (Γ₁ ++ φ :: Γ₂)) Δ →
    FOLKProof allowCut (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ
  | [], _, _, d => d
  | ψ :: Γ₁, φ, Γ₂, d =>
      let d₁ : FOLKProof allowCut ((pre ++ [ψ]) ++ (Γ₁ ++ φ :: Γ₂)) Δ :=
        d.castL (by simp [List.append_assoc])
      let d₂ := FOLKProof.sinkLeft (pre ++ [ψ]) Γ₁ φ Γ₂ d₁
      let d₃ : FOLKProof allowCut (pre ++ ψ :: φ :: (Γ₁ ++ Γ₂)) Δ :=
        d₂.castL (by simp [List.append_assoc])
      .permL pre ψ φ (Γ₁ ++ Γ₂) d₃

/-- Pulls `φ` from `Γ₁ ++ φ :: Γ₂` to the head `φ :: (Γ₁ ++ Γ₂)` in `Γ₁.length` `permL` steps. -/
def FOLKProof.pullL {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)}
    (Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
    (d : FOLKProof allowCut (φ :: (Γ₁ ++ Γ₂)) Δ) :
    FOLKProof allowCut (Γ₁ ++ φ :: Γ₂) Δ :=
  FOLKProof.bubbleLeft [] Γ₁ φ Γ₂ d

/-- Exact line-count equation for `bubbleLeft`. -/
theorem FOLKProof.proofLines_bubbleLeft {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ),
      (FOLKProof.bubbleLeft pre Γ₁ φ Γ₂ d).proofLines = d.proofLines + Γ₁.length
  | _, [], _, _, _ => rfl
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.bubbleLeft, FOLKProof.proofLines_castL,
        FOLKProof.proofLines_bubbleLeft, FOLKProof.proofLines, List.length_cons]
      omega

/-- Exact line-count equation for `sinkLeft`. -/
theorem FOLKProof.proofLines_sinkLeft {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ (Γ₁ ++ φ :: Γ₂)) Δ),
      (FOLKProof.sinkLeft pre Γ₁ φ Γ₂ d).proofLines = d.proofLines + Γ₁.length
  | _, [], _, _, _ => rfl
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.sinkLeft, FOLKProof.proofLines, FOLKProof.proofLines_castL,
        FOLKProof.proofLines_sinkLeft, List.length_cons]
      omega

/-- `castL` preserves `maxSeqNode`. -/
@[simp] theorem FOLKProof.maxSeqNode_castL {sig : FOSig} {allowCut : Bool}
    {Γ₁ Γ₂ Δ : List (FOForm sig)} (h : Γ₁ = Γ₂) (d : FOLKProof allowCut Γ₁ Δ) :
    (d.castL h).maxSeqNode = d.maxSeqNode := by
  subst h; rfl

/-- Exact symbol-size equation for `bubbleLeft`. -/
theorem FOLKProof.proofSize_bubbleLeft {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ),
      (FOLKProof.bubbleLeft pre Γ₁ φ Γ₂ d).proofSize =
        d.proofSize + Γ₁.length * (1 + sequentSize (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ)
  | _, [], _, _, _ => by simp [FOLKProof.bubbleLeft]
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.bubbleLeft, FOLKProof.proofSize_castL,
        FOLKProof.proofSize_bubbleLeft, FOLKProof.proofSize]
      have hseq₁ : sequentSize ((pre ++ [ψ]) ++ φ :: (Γ₁ ++ Γ₂)) Δ =
          sequentSize (pre ++ φ :: (ψ :: Γ₁ ++ Γ₂)) Δ := by
        simp only [sequentSize, List.cons_append, formListSize_append, formListSize]; omega
      have hseq₂ : sequentSize (pre ++ ψ :: φ :: (Γ₁ ++ Γ₂)) Δ =
          sequentSize (pre ++ φ :: (ψ :: Γ₁ ++ Γ₂)) Δ := by
        simp only [sequentSize, List.cons_append, formListSize_append, formListSize]; omega
      rw [hseq₁, hseq₂]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Exact symbol-size equation for `sinkLeft`. -/
theorem FOLKProof.proofSize_sinkLeft {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ (Γ₁ ++ φ :: Γ₂)) Δ),
      (FOLKProof.sinkLeft pre Γ₁ φ Γ₂ d).proofSize =
        d.proofSize + Γ₁.length * (1 + sequentSize (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ)
  | _, [], _, _, _ => by simp [FOLKProof.sinkLeft]
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.sinkLeft, FOLKProof.proofSize, FOLKProof.proofSize_castL,
        FOLKProof.proofSize_sinkLeft]
      have hseq₁ : sequentSize ((pre ++ [ψ]) ++ φ :: (Γ₁ ++ Γ₂)) Δ =
          sequentSize (pre ++ φ :: (ψ :: Γ₁ ++ Γ₂)) Δ := by
        simp only [sequentSize, List.cons_append, formListSize_append, formListSize]; omega
      rw [hseq₁]
      simp only [List.cons_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- `maxSeqNode` bound for `bubbleLeft`. -/
theorem FOLKProof.maxSeqNode_bubbleLeft_le {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ),
      (FOLKProof.bubbleLeft pre Γ₁ φ Γ₂ d).maxSeqNode ≤
        Nat.max (1 + sequentSize (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ) d.maxSeqNode
  | _, [], _, _, _ => Nat.le_max_right _ _
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.bubbleLeft, FOLKProof.maxSeqNode_castL]
      have ih := FOLKProof.maxSeqNode_bubbleLeft_le (pre ++ [ψ]) Γ₁ φ Γ₂
        ((FOLKProof.permL pre φ ψ (Γ₁ ++ Γ₂) d).castL (by simp [List.append_assoc]))
      simp only [FOLKProof.maxSeqNode_castL, FOLKProof.maxSeqNode] at ih
      have hseq₁ : sequentSize ((pre ++ [ψ]) ++ φ :: (Γ₁ ++ Γ₂)) Δ =
          sequentSize (pre ++ φ :: (ψ :: Γ₁ ++ Γ₂)) Δ := by
        simp only [sequentSize, List.cons_append, formListSize_append, formListSize]; omega
      have hseq₂ : sequentSize (pre ++ ψ :: φ :: (Γ₁ ++ Γ₂)) Δ =
          sequentSize (pre ++ φ :: (ψ :: Γ₁ ++ Γ₂)) Δ := by
        simp only [sequentSize, List.cons_append, formListSize_append, formListSize]; omega
      rw [hseq₁, hseq₂] at ih
      refine Nat.le_trans ih (Nat.max_le.mpr ⟨Nat.le_max_left _ _, ?_⟩)
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- `maxSeqNode` bound for `sinkLeft`. -/
theorem FOLKProof.maxSeqNode_sinkLeft_le {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ (Γ₁ ++ φ :: Γ₂)) Δ),
      (FOLKProof.sinkLeft pre Γ₁ φ Γ₂ d).maxSeqNode ≤
        Nat.max (1 + sequentSize (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ) d.maxSeqNode
  | _, [], _, _, _ => Nat.le_max_right _ _
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.sinkLeft, FOLKProof.maxSeqNode, FOLKProof.maxSeqNode_castL]
      have ih := FOLKProof.maxSeqNode_sinkLeft_le (pre ++ [ψ]) Γ₁ φ Γ₂
        (d.castL (by simp [List.append_assoc]))
      simp only [FOLKProof.maxSeqNode_castL] at ih
      have hseq₁ : sequentSize ((pre ++ [ψ]) ++ φ :: (Γ₁ ++ Γ₂)) Δ =
          sequentSize (pre ++ φ :: (ψ :: Γ₁ ++ Γ₂)) Δ := by
        simp only [sequentSize, List.cons_append, formListSize_append, formListSize]; omega
      rw [hseq₁] at ih
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, ih⟩

/-- `bubbleLeft` preserves `cutRank`. -/
@[simp] theorem FOLKProof.cutRank_bubbleLeft {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ φ :: (Γ₁ ++ Γ₂)) Δ),
      (FOLKProof.bubbleLeft pre Γ₁ φ Γ₂ d).cutRank = d.cutRank
  | _, [], _, _, _ => rfl
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.bubbleLeft, FOLKProof.cutRank_castL,
        FOLKProof.cutRank_bubbleLeft, FOLKProof.cutRank]

/-- `sinkLeft` preserves `cutRank`. -/
@[simp] theorem FOLKProof.cutRank_sinkLeft {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)} :
    ∀ (pre Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
      (d : FOLKProof allowCut (pre ++ (Γ₁ ++ φ :: Γ₂)) Δ),
      (FOLKProof.sinkLeft pre Γ₁ φ Γ₂ d).cutRank = d.cutRank
  | _, [], _, _, _ => rfl
  | pre, ψ :: Γ₁, φ, Γ₂, d => by
      simp only [FOLKProof.sinkLeft, FOLKProof.cutRank, FOLKProof.cutRank_castL,
        FOLKProof.cutRank_sinkLeft]

/-- Duplicates `φ` from `Γ₁ ++ φ :: Γ₂` to the head `φ :: (Γ₁ ++ φ :: Γ₂)` without consuming
its original occurrence in `Γ₁ ++ φ :: Γ₂`. -/
def FOLKProof.copyFromL {sig : FOSig} {allowCut : Bool} {Δ : List (FOForm sig)}
    (Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
    (d : FOLKProof allowCut (φ :: (Γ₁ ++ φ :: Γ₂)) Δ) :
    FOLKProof allowCut (Γ₁ ++ φ :: Γ₂) Δ :=
  let d₁ : FOLKProof allowCut ([φ] ++ (Γ₁ ++ φ :: Γ₂)) Δ := d
  let d₂ : FOLKProof allowCut (φ :: φ :: (Γ₁ ++ Γ₂)) Δ :=
    FOLKProof.sinkLeft [φ] Γ₁ φ Γ₂ d₁
  FOLKProof.pullL Γ₁ φ Γ₂ (.contrL φ d₂)

/-- Exact line-count equation for `copyFromL`. -/
@[simp] theorem FOLKProof.proofLines_copyFromL {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)}
    (Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
    (d : FOLKProof allowCut (φ :: (Γ₁ ++ φ :: Γ₂)) Δ) :
    (FOLKProof.copyFromL Γ₁ φ Γ₂ d).proofLines = d.proofLines + 2 * Γ₁.length + 1 := by
  simp only [FOLKProof.copyFromL, FOLKProof.pullL, FOLKProof.proofLines_bubbleLeft,
    FOLKProof.proofLines, FOLKProof.proofLines_sinkLeft]
  omega

/-- Exact symbol-size equation for `copyFromL`. -/
theorem FOLKProof.proofSize_copyFromL {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)}
    (Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
    (d : FOLKProof allowCut (φ :: (Γ₁ ++ φ :: Γ₂)) Δ) :
    (FOLKProof.copyFromL Γ₁ φ Γ₂ d).proofSize =
      d.proofSize +
        Γ₁.length * (1 + sequentSize (φ :: φ :: (Γ₁ ++ Γ₂)) Δ) +
        (1 + sequentSize (φ :: (Γ₁ ++ Γ₂)) Δ) +
        Γ₁.length * (1 + sequentSize (φ :: (Γ₁ ++ Γ₂)) Δ) := by
  simp only [FOLKProof.copyFromL, FOLKProof.pullL, FOLKProof.proofSize_bubbleLeft,
    FOLKProof.proofSize, FOLKProof.proofSize_sinkLeft, List.nil_append, List.singleton_append]
  omega

/-- `maxSeqNode` bound for `copyFromL`. -/
theorem FOLKProof.maxSeqNode_copyFromL_le {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)}
    (Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
    (d : FOLKProof allowCut (φ :: (Γ₁ ++ φ :: Γ₂)) Δ) :
    (FOLKProof.copyFromL Γ₁ φ Γ₂ d).maxSeqNode ≤
      Nat.max (1 + sequentSize (φ :: φ :: (Γ₁ ++ Γ₂)) Δ) d.maxSeqNode := by
  have hb := FOLKProof.maxSeqNode_bubbleLeft_le [] Γ₁ φ Γ₂
    (.contrL φ (FOLKProof.sinkLeft [φ] Γ₁ φ Γ₂ d))
  have hs := FOLKProof.maxSeqNode_sinkLeft_le [φ] Γ₁ φ Γ₂ d
  simp only [FOLKProof.maxSeqNode, List.nil_append, List.singleton_append] at hb hs
  have hle : 1 + sequentSize (φ :: (Γ₁ ++ Γ₂)) Δ ≤ 1 + sequentSize (φ :: φ :: (Γ₁ ++ Γ₂)) Δ := by
    simp only [sequentSize, formListSize]; omega
  refine Nat.le_trans hb (Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), ?_⟩)
  exact Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), hs⟩

/-- `copyFromL` preserves `cutRank`. -/
@[simp] theorem FOLKProof.cutRank_copyFromL {sig : FOSig} {allowCut : Bool}
    {Δ : List (FOForm sig)}
    (Γ₁ : List (FOForm sig)) (φ : FOForm sig) (Γ₂ : List (FOForm sig))
    (d : FOLKProof allowCut (φ :: (Γ₁ ++ φ :: Γ₂)) Δ) :
    (FOLKProof.copyFromL Γ₁ φ Γ₂ d).cutRank = d.cutRank := by
  simp only [FOLKProof.copyFromL, FOLKProof.pullL, FOLKProof.cutRank_bubbleLeft,
    FOLKProof.cutRank, FOLKProof.cutRank_sinkLeft]

/-! ## Section 3: Tarski Model Semantics, Propositional Atom Valuations, and `LK` Soundness -/

/-- A non-empty first-order Tarski structure over signature `sig`, with boolean-valued atomic
relations so quantifier-free truth is decidable without `Classical.choice`. -/
structure FOStruct (sig : FOSig) where
  -- Non-empty carrier domain of the structure.
  Dom : Type
  -- Witness element showing the carrier domain is inhabited.
  defaultElem : Dom
  -- Interpretation of each function symbol on argument lists.
  interpFunc : sig.Func → List Dom → Dom
  -- Decidable interpretation of each relation symbol on argument lists.
  interpRel : sig.Rel → List Dom → Bool

/-- Pushes a new bound-variable value `v` onto de Bruijn environment `β` at index `0`. -/
def consBEnv {D : Type} (v : D) (β : Nat → D) : Nat → D
  | 0 => v
  | i + 1 => β i

/-- Inserts value `v` at binder depth `k` in bound-variable environment `β`. -/
def insertBEnv {D : Type} (k : Nat) (v : D) (β : Nat → D) : Nat → D :=
  fun i => if i < k then β i else if i = k then v else β (i - 1)

/-- Updates free-variable assignment `ρ` at variable name `y` to `v`. -/
def updateFEnv {D : Type} (ρ : Nat → D) (y : Nat) (v : D) : Nat → D :=
  fun x => if x = y then v else ρ x

/-- Inserting at depth `0` equals `consBEnv`. -/
@[simp] theorem insertBEnv_zero {D : Type} (v : D) (β : Nat → D) :
    insertBEnv 0 v β = consBEnv v β := by
  funext i
  cases i <;> rfl

/-- Commuting `consBEnv` past `insertBEnv`. -/
theorem consBEnv_insertBEnv {D : Type} (w v : D) (k : Nat) (β : Nat → D) :
    consBEnv w (insertBEnv k v β) = insertBEnv (k + 1) v (consBEnv w β) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
      simp only [consBEnv, insertBEnv]
      rcases Decidable.em (j < k) with hlt | hlt
      · have hlt' : j + 1 < k + 1 := Nat.add_lt_add_right hlt 1
        simp only [hlt, hlt', ↓reduceIte, consBEnv]
      · have hnlt' : ¬ (j + 1 < k + 1) := fun h => hlt (Nat.lt_of_add_lt_add_right h)
        simp only [hlt, hnlt', ↓reduceIte]
        rcases Decidable.em (j = k) with heq | heq
        · subst heq
          simp only [↓reduceIte]
        · have hne₂ : j + 1 ≠ k + 1 := fun h => heq (Nat.succ.inj h)
          simp only [heq, hne₂, ↓reduceIte]
          cases j with
          | zero => exact False.elim (by omega)
          | succ m => rfl

mutual
  /-- Evaluates a `FOTerm` in structure `M` under free-variable valuation `ρ` and bound
  environment `β`. -/
  def evalFOTerm {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom) :
      FOTerm sig → M.Dom
    | .bvar i => β i
    | .fvar x => ρ x
    | .func f args => M.interpFunc f (evalFOTermList M ρ β args)

  /-- Evaluates a list of `FOTerm`s in structure `M`. -/
  def evalFOTermList {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom) :
      List (FOTerm sig) → List M.Dom
    | [] => []
    | t :: ts => evalFOTerm M ρ β t :: evalFOTermList M ρ β ts
end

/-- Evaluates a locally-closed `FOTerm` in structure `M` under free-variable valuation `ρ`. -/
def evalTerm {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (t : FOTerm sig) : M.Dom :=
  evalFOTerm M ρ (fun _ => M.defaultElem) t

/-- Standard Tarski satisfaction of `FOForm` with explicit bound-variable environment `β`. -/
def satFOFormAux {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom) :
    FOForm sig → Prop
  | .bot => False
  | .top => True
  | .rel r args => M.interpRel r (evalFOTermList M ρ β args) = true
  | .neg φ => ¬ satFOFormAux M ρ β φ
  | .conj φ ψ => satFOFormAux M ρ β φ ∧ satFOFormAux M ρ β ψ
  | .disj φ ψ => satFOFormAux M ρ β φ ∨ satFOFormAux M ρ β ψ
  | .impl φ ψ => satFOFormAux M ρ β φ → satFOFormAux M ρ β ψ
  | .all φ => ∀ v : M.Dom, satFOFormAux M ρ (consBEnv v β) φ
  | .ex φ => ∃ v : M.Dom, satFOFormAux M ρ (consBEnv v β) φ

/-- Standard Tarski satisfaction `M, ρ ⊨ φ` for locally-closed formulas. -/
def satFOForm {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (φ : FOForm sig) : Prop :=
  satFOFormAux M ρ (fun _ => M.defaultElem) φ

/-- Gödel–Gentzen double-negation classical Tarski satisfaction, agreeing with `satFOFormAux`
on all quantifier-free and universal-prenex formulas while validating full classical `LK` over
arbitrary domains without `Classical.choice`. -/
def satClassicalAux {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom) :
    FOForm sig → Prop
  | .bot => False
  | .top => True
  | .rel r args => M.interpRel r (evalFOTermList M ρ β args) = true
  | .neg φ => ¬ satClassicalAux M ρ β φ
  | .conj φ ψ => satClassicalAux M ρ β φ ∧ satClassicalAux M ρ β ψ
  | .disj φ ψ => ¬ (¬ satClassicalAux M ρ β φ ∧ ¬ satClassicalAux M ρ β ψ)
  | .impl φ ψ => satClassicalAux M ρ β φ → satClassicalAux M ρ β ψ
  | .all φ => ∀ v : M.Dom, satClassicalAux M ρ (consBEnv v β) φ
  | .ex φ => ¬ ∀ v : M.Dom, ¬ satClassicalAux M ρ (consBEnv v β) φ

/-- Classical Tarski satisfaction `satClassical M ρ φ` at the default bound environment. -/
def satClassical {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (φ : FOForm sig) : Prop :=
  satClassicalAux M ρ (fun _ => M.defaultElem) φ

/-- Every `satClassicalAux` proposition is double-negation stable (`¬ ¬ P → P`) constructively. -/
theorem satClassicalAux_dn {sig : FOSig} (M : FOStruct sig) :
    ∀ (φ : FOForm sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom),
      ¬ ¬ satClassicalAux M ρ β φ → satClassicalAux M ρ β φ
  | .bot, _, _, h => False.elim (h id)
  | .top, _, _, _ => trivial
  | .rel r args, ρ, β, h => by
      simp only [satClassicalAux] at h ⊢
      cases hb : M.interpRel r (evalFOTermList M ρ β args) with
      | true => rfl
      | false => exact False.elim (h (by rw [hb]; exact Bool.false_ne_true))
  | .neg _, _, _, h => fun hp => h (fun hnp => hnp hp)
  | .conj φ ψ, ρ, β, h =>
      ⟨satClassicalAux_dn M φ ρ β (fun hna => h (fun hp => hna hp.1)),
       satClassicalAux_dn M ψ ρ β (fun hnb => h (fun hp => hnb hp.2))⟩
  | .disj _ _, _, _, h => fun hnab => h (fun hnn => hnn hnab)
  | .impl _ ψ, ρ, β, h => fun hp =>
      satClassicalAux_dn M ψ ρ β (fun hnq => h (fun himp => hnq (himp hp)))
  | .all φ, ρ, β, h => fun v =>
      satClassicalAux_dn M φ ρ (consBEnv v β) (fun hnv => h (fun hall => hnv (hall v)))
  | .ex _, _, _, h => fun hall => h (fun hnex => hnex hall)

/-- Computable boolean evaluator for quantifier-free formulas in a Tarski structure `M`. -/
def evalQFBool {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom) :
    FOForm sig → Bool
  | .bot => false
  | .top => true
  | .rel r args => M.interpRel r (evalFOTermList M ρ β args)
  | .neg φ => !(evalQFBool M ρ β φ)
  | .conj φ ψ => evalQFBool M ρ β φ && evalQFBool M ρ β ψ
  | .disj φ ψ => evalQFBool M ρ β φ || evalQFBool M ρ β ψ
  | .impl φ ψ => !(evalQFBool M ρ β φ) || evalQFBool M ρ β ψ
  | .all _ | .ex _ => false

/-- On quantifier-free formulas, `satFOFormAux` coincides with `evalQFBool = true`. -/
theorem satFOFormAux_iff_evalQFBool {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
    (β : Nat → M.Dom) :
    ∀ (φ : FOForm sig), φ.isQF = true → (satFOFormAux M ρ β φ ↔ evalQFBool M ρ β φ = true)
  | .bot, _ => ⟨False.elim, fun h => Bool.noConfusion h⟩
  | .top, _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | .rel _ _, _ => Iff.rfl
  | .neg φ, hqf => by
      have ih := satFOFormAux_iff_evalQFBool M ρ β φ hqf
      simp only [satFOFormAux, evalQFBool]
      rw [ih]
      cases evalQFBool M ρ β φ <;> decide
  | .conj φ ψ, hqf => by
      simp only [FOForm.isQF, Bool.and_eq_true] at hqf
      simp only [satFOFormAux, evalQFBool, Bool.and_eq_true,
        satFOFormAux_iff_evalQFBool M ρ β φ hqf.1, satFOFormAux_iff_evalQFBool M ρ β ψ hqf.2]
  | .disj φ ψ, hqf => by
      simp only [FOForm.isQF, Bool.and_eq_true] at hqf
      simp only [satFOFormAux, evalQFBool, Bool.or_eq_true,
        satFOFormAux_iff_evalQFBool M ρ β φ hqf.1, satFOFormAux_iff_evalQFBool M ρ β ψ hqf.2]
  | .impl φ ψ, hqf => by
      simp only [FOForm.isQF, Bool.and_eq_true] at hqf
      have ih₁ := satFOFormAux_iff_evalQFBool M ρ β φ hqf.1
      have ih₂ := satFOFormAux_iff_evalQFBool M ρ β ψ hqf.2
      simp only [satFOFormAux, evalQFBool]
      rw [ih₁, ih₂]
      cases evalQFBool M ρ β φ <;> cases evalQFBool M ρ β ψ <;> decide
  | .all _, hqf | .ex _, hqf => Bool.noConfusion hqf

/-- On quantifier-free formulas, `satClassicalAux` also coincides with `evalQFBool = true`. -/
theorem satClassicalAux_iff_evalQFBool {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
    (β : Nat → M.Dom) :
    ∀ (φ : FOForm sig), φ.isQF = true → (satClassicalAux M ρ β φ ↔ evalQFBool M ρ β φ = true)
  | .bot, _ => ⟨False.elim, fun h => Bool.noConfusion h⟩
  | .top, _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | .rel _ _, _ => Iff.rfl
  | .neg φ, hqf => by
      have ih := satClassicalAux_iff_evalQFBool M ρ β φ hqf
      simp only [satClassicalAux, evalQFBool]
      rw [ih]
      cases evalQFBool M ρ β φ <;> decide
  | .conj φ ψ, hqf => by
      simp only [FOForm.isQF, Bool.and_eq_true] at hqf
      simp only [satClassicalAux, evalQFBool, Bool.and_eq_true,
        satClassicalAux_iff_evalQFBool M ρ β φ hqf.1, satClassicalAux_iff_evalQFBool M ρ β ψ hqf.2]
  | .disj φ ψ, hqf => by
      simp only [FOForm.isQF, Bool.and_eq_true] at hqf
      have ih₁ := satClassicalAux_iff_evalQFBool M ρ β φ hqf.1
      have ih₂ := satClassicalAux_iff_evalQFBool M ρ β ψ hqf.2
      simp only [satClassicalAux, evalQFBool]
      rw [ih₁, ih₂]
      cases evalQFBool M ρ β φ <;> cases evalQFBool M ρ β ψ <;> decide
  | .impl φ ψ, hqf => by
      simp only [FOForm.isQF, Bool.and_eq_true] at hqf
      have ih₁ := satClassicalAux_iff_evalQFBool M ρ β φ hqf.1
      have ih₂ := satClassicalAux_iff_evalQFBool M ρ β ψ hqf.2
      simp only [satClassicalAux, evalQFBool]
      rw [ih₁, ih₂]
      cases evalQFBool M ρ β φ <;> cases evalQFBool M ρ β ψ <;> decide
  | .all _, hqf | .ex _, hqf => Bool.noConfusion hqf

/-- On all prenex-universal formulas (including quantifier-free formulas), `satClassicalAux` and
direct Tarski `satFOFormAux` are constructively equivalent without `Classical.choice`. -/
theorem satClassicalAux_iff_satFOFormAux_of_isUnivPrenex {sig : FOSig} (M : FOStruct sig)
    (ρ : Nat → M.Dom) :
    ∀ (φ : FOForm sig) (β : Nat → M.Dom),
      φ.isUnivPrenex = true → (satClassicalAux M ρ β φ ↔ satFOFormAux M ρ β φ)
  | .all φ, β, h =>
      forall_congr' (fun v =>
        satClassicalAux_iff_satFOFormAux_of_isUnivPrenex M ρ φ (consBEnv v β) h)
  | .bot, β, h | .top, β, h | .rel _ _, β, h | .neg _, β, h
  | .conj _ _, β, h | .disj _ _, β, h | .impl _ _, β, h =>
      (satClassicalAux_iff_evalQFBool M ρ β _ h).trans
        (satFOFormAux_iff_evalQFBool M ρ β _ h).symm
  | .ex _, _, h => Bool.noConfusion h

mutual
  /-- Evaluating an `m`-locally-closed `FOTerm` is independent of bound indices `≥ m`. -/
  theorem evalFOTerm_congr_lcAt {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
      {β₁ β₂ : Nat → M.Dom} {m : Nat} (hβ : ∀ i < m, β₁ i = β₂ i) :
      (t : FOTerm sig) → t.lcAt m = true → evalFOTerm M ρ β₁ t = evalFOTerm M ρ β₂ t
    | .bvar i, h => by
        simp only [FOTerm.lcAt, decide_eq_true_eq] at h
        exact hβ i h
    | .fvar _, _ => rfl
    | .func f args, h =>
        congrArg (M.interpFunc f) (evalFOTermList_congr_lcAt M ρ hβ args h)

  /-- Evaluating an `m`-locally-closed term list is independent of bound indices `≥ m`. -/
  theorem evalFOTermList_congr_lcAt {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
      {β₁ β₂ : Nat → M.Dom} {m : Nat} (hβ : ∀ i < m, β₁ i = β₂ i) :
      (ts : List (FOTerm sig)) → termListLcAt m ts = true →
        evalFOTermList M ρ β₁ ts = evalFOTermList M ρ β₂ ts
    | [], _ => rfl
    | t :: ts, h => by
        simp only [termListLcAt, Bool.and_eq_true] at h
        exact congr2 List.cons
          (evalFOTerm_congr_lcAt M ρ hβ t h.1)
          (evalFOTermList_congr_lcAt M ρ hβ ts h.2)
end

/-- Evaluating a locally-closed `FOTerm` is completely independent of the bound environment `β`. -/
theorem evalFOTerm_eq_evalTerm_of_isLC {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
    (β : Nat → M.Dom) {t : FOTerm sig} (ht : t.isLC = true) :
    evalFOTerm M ρ β t = evalTerm M ρ t :=
  evalFOTerm_congr_lcAt M ρ (fun _ hi => absurd hi (Nat.not_lt_zero _)) t ht

mutual
  /-- Term substitution lemma for `openFOTerm k u` when `u.isLC = true`. -/
  theorem evalFOTerm_openRec {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
      (β : Nat → M.Dom) (k : Nat) {u : FOTerm sig} (hu : u.isLC = true) :
      (t : FOTerm sig) →
        evalFOTerm M ρ β (openFOTerm k u t) =
          evalFOTerm M ρ (insertBEnv k (evalTerm M ρ u) β) t
    | .bvar i => by
        simp only [openFOTerm, evalFOTerm, insertBEnv]
        rcases Decidable.em (i < k) with hlt | hnlt
        · simp only [hlt, ↓reduceIte, evalFOTerm]
        · rcases Decidable.em (i = k) with heq | hne
          · simp only [hnlt, heq, Nat.lt_irrefl, ↓reduceIte]
            exact evalFOTerm_eq_evalTerm_of_isLC M ρ β hu
          · simp only [hnlt, hne, ↓reduceIte, evalFOTerm]
    | .fvar _ => rfl
    | .func f args =>
        congrArg (M.interpFunc f) (evalFOTermList_openRec M ρ β k hu args)

  /-- Term-list substitution lemma for `openRecTermList k u` when `u.isLC = true`. -/
  theorem evalFOTermList_openRec {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
      (β : Nat → M.Dom) (k : Nat) {u : FOTerm sig} (hu : u.isLC = true) :
      (ts : List (FOTerm sig)) →
        evalFOTermList M ρ β (openRecTermList k u ts) =
          evalFOTermList M ρ (insertBEnv k (evalTerm M ρ u) β) ts
    | [] => rfl
    | t :: ts =>
        congr2 List.cons
          (evalFOTerm_openRec M ρ β k hu t)
          (evalFOTermList_openRec M ρ β k hu ts)
end

/-- Formula substitution lemma for standard Tarski `satFOFormAux` under `openRec k u`. -/
theorem satFOFormAux_openRec {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
    {u : FOTerm sig} (hu : u.isLC = true) :
    ∀ (φ : FOForm sig) (k : Nat) (β : Nat → M.Dom),
      satFOFormAux M ρ β (φ.openRec k u) ↔
        satFOFormAux M ρ (insertBEnv k (evalTerm M ρ u) β) φ
  | .bot, _, _ | .top, _, _ => Iff.rfl
  | .rel r args, k, β => by
      simp only [FOForm.openRec, satFOFormAux, evalFOTermList_openRec M ρ β k hu args]
  | .neg φ, k, β => not_congr (satFOFormAux_openRec M ρ hu φ k β)
  | .conj φ ψ, k, β =>
      and_congr (satFOFormAux_openRec M ρ hu φ k β) (satFOFormAux_openRec M ρ hu ψ k β)
  | .disj φ ψ, k, β =>
      or_congr (satFOFormAux_openRec M ρ hu φ k β) (satFOFormAux_openRec M ρ hu ψ k β)
  | .impl φ ψ, k, β =>
      imp_congr (satFOFormAux_openRec M ρ hu φ k β) (satFOFormAux_openRec M ρ hu ψ k β)
  | .all φ, k, β =>
      forall_congr' fun v => by
        rw [satFOFormAux_openRec M ρ hu φ (k + 1) (consBEnv v β), ← consBEnv_insertBEnv]
  | .ex φ, k, β =>
      exists_congr fun v => by
        rw [satFOFormAux_openRec M ρ hu φ (k + 1) (consBEnv v β), ← consBEnv_insertBEnv]

/-- Formula substitution lemma for classical Tarski `satClassicalAux` under `openRec k u`. -/
theorem satClassicalAux_openRec {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
    {u : FOTerm sig} (hu : u.isLC = true) :
    ∀ (φ : FOForm sig) (k : Nat) (β : Nat → M.Dom),
      satClassicalAux M ρ β (φ.openRec k u) ↔
        satClassicalAux M ρ (insertBEnv k (evalTerm M ρ u) β) φ
  | .bot, _, _ | .top, _, _ => Iff.rfl
  | .rel r args, k, β => by
      simp only [FOForm.openRec, satClassicalAux, evalFOTermList_openRec M ρ β k hu args]
  | .neg φ, k, β => not_congr (satClassicalAux_openRec M ρ hu φ k β)
  | .conj φ ψ, k, β =>
      and_congr (satClassicalAux_openRec M ρ hu φ k β) (satClassicalAux_openRec M ρ hu ψ k β)
  | .disj φ ψ, k, β =>
      not_congr (and_congr
        (not_congr (satClassicalAux_openRec M ρ hu φ k β))
        (not_congr (satClassicalAux_openRec M ρ hu ψ k β)))
  | .impl φ ψ, k, β =>
      imp_congr (satClassicalAux_openRec M ρ hu φ k β) (satClassicalAux_openRec M ρ hu ψ k β)
  | .all φ, k, β =>
      forall_congr' fun v => by
        rw [satClassicalAux_openRec M ρ hu φ (k + 1) (consBEnv v β), ← consBEnv_insertBEnv]
  | .ex φ, k, β =>
      not_congr (forall_congr' fun v => not_congr (by
        rw [satClassicalAux_openRec M ρ hu φ (k + 1) (consBEnv v β), ← consBEnv_insertBEnv]))

mutual
  /-- Term evaluation depends only on free variables actually occurring in `t.freeVars`. -/
  theorem evalFOTerm_congr_freeVars {sig : FOSig} (M : FOStruct sig) (β : Nat → M.Dom)
      {ρ₁ ρ₂ : Nat → M.Dom} :
      (t : FOTerm sig) → (∀ x ∈ t.freeVars, ρ₁ x = ρ₂ x) →
        evalFOTerm M ρ₁ β t = evalFOTerm M ρ₂ β t
    | .bvar _, _ => rfl
    | .fvar x, h => h x List.mem_cons_self
    | .func f args, h =>
        congrArg (M.interpFunc f) (evalFOTermList_congr_freeVars M β args h)

  /-- Term-list evaluation depends only on free variables occurring in `termListFreeVars ts`. -/
  theorem evalFOTermList_congr_freeVars {sig : FOSig} (M : FOStruct sig) (β : Nat → M.Dom)
      {ρ₁ ρ₂ : Nat → M.Dom} :
      (ts : List (FOTerm sig)) → (∀ x ∈ termListFreeVars ts, ρ₁ x = ρ₂ x) →
        evalFOTermList M ρ₁ β ts = evalFOTermList M ρ₂ β ts
    | [], _ => rfl
    | t :: ts, h =>
        congr2 List.cons
          (evalFOTerm_congr_freeVars M β t (fun x hx => h x (List.mem_append_left _ hx)))
          (evalFOTermList_congr_freeVars M β ts (fun x hx => h x (List.mem_append_right _ hx)))
end

/-- `satClassicalAux` depends only on free variables occurring in `φ.freeVars`. -/
theorem satClassicalAux_congr_freeVars {sig : FOSig} (M : FOStruct sig) :
    ∀ (φ : FOForm sig) {ρ₁ ρ₂ : Nat → M.Dom} (β : Nat → M.Dom),
      (∀ x ∈ φ.freeVars, ρ₁ x = ρ₂ x) →
      (satClassicalAux M ρ₁ β φ ↔ satClassicalAux M ρ₂ β φ)
  | .bot, _, _, _, _ | .top, _, _, _, _ => Iff.rfl
  | .rel r args, _, _, β, h => by
      simp only [satClassicalAux, evalFOTermList_congr_freeVars M β args h]
  | .neg φ, _, _, β, h => not_congr (satClassicalAux_congr_freeVars M φ β h)
  | .conj φ ψ, _, _, β, h =>
      and_congr
        (satClassicalAux_congr_freeVars M φ β (fun x hx => h x (List.mem_append_left _ hx)))
        (satClassicalAux_congr_freeVars M ψ β (fun x hx => h x (List.mem_append_right _ hx)))
  | .disj φ ψ, _, _, β, h =>
      not_congr (and_congr
        (not_congr (satClassicalAux_congr_freeVars M φ β
          (fun x hx => h x (List.mem_append_left _ hx))))
        (not_congr (satClassicalAux_congr_freeVars M ψ β
          (fun x hx => h x (List.mem_append_right _ hx)))))
  | .impl φ ψ, _, _, β, h =>
      imp_congr
        (satClassicalAux_congr_freeVars M φ β (fun x hx => h x (List.mem_append_left _ hx)))
        (satClassicalAux_congr_freeVars M ψ β (fun x hx => h x (List.mem_append_right _ hx)))
  | .all φ, _, _, β, h =>
      forall_congr' (fun v => satClassicalAux_congr_freeVars M φ (consBEnv v β) h)
  | .ex φ, _, _, β, h =>
      not_congr (forall_congr' (fun v =>
        not_congr (satClassicalAux_congr_freeVars M φ (consBEnv v β) h)))

/-- Classical sequent validity in structure `M`: no valuation `(ρ, β)` can simultaneously satisfy
every formula in `Γ` while falsifying every formula in `Δ`. -/
def SequentValidAux {sig : FOSig} (M : FOStruct sig) (Γ Δ : List (FOForm sig)) : Prop :=
  ∀ (ρ : Nat → M.Dom) (β : Nat → M.Dom),
    (∀ γ ∈ Γ, satClassicalAux M ρ β γ) →
    (∀ δ ∈ Δ, ¬ satClassicalAux M ρ β δ) →
    False

/-- **Soundness of Full Classical `LK` (`lk_sound_classical`, `[propext, Quot.sound]`):**
Every derivation `π : FOLKProof allowCut Γ Δ` (with or without `cut`) is sound in every first-order
Tarski structure `M : FOStruct sig`. -/
theorem lk_sound_classical {sig : FOSig} {allowCut : Bool} (M : FOStruct sig) :
    ∀ {Γ Δ : List (FOForm sig)}, FOLKProof allowCut Γ Δ → SequentValidAux M Γ Δ
  | Γ, Δ, .ax i j heq => fun ρ β hΓ hΔ => by
      have h₁ := hΓ (Γ.get i) (List.get_mem Γ i)
      have h₂ := hΔ (Δ.get j) (List.get_mem Δ j)
      rw [← heq] at h₂
      exact h₂ h₁
  | Γ, _, .botL i hbot => fun ρ β hΓ _ => by
      have h := hΓ (Γ.get i) (List.get_mem Γ i)
      rw [hbot] at h
      exact h
  | _, Δ, .topR j htop => fun ρ β _ hΔ => by
      have h := hΔ (Δ.get j) (List.get_mem Δ j)
      rw [htop] at h
      exact h trivial
  | _, _, .weakL _ d => fun ρ β hΓ hΔ =>
      lk_sound_classical M d ρ β (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) hΔ
  | _, _, .weakR _ d => fun ρ β hΓ hΔ =>
      lk_sound_classical M d ρ β hΓ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ))
  | _, _, .contrL _ d => fun ρ β hΓ hΔ =>
      lk_sound_classical M d ρ β (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hm
        · exact hΓ _ List.mem_cons_self
        · exact hΓ γ hm) hΔ
  | _, _, .contrR _ d => fun ρ β hΓ hΔ =>
      lk_sound_classical M d ρ β hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact hΔ _ List.mem_cons_self
        · exact hΔ δ hm)
  | _, _, .permL Γ₁ φ ψ Γ₂ d => fun ρ β hΓ hΔ =>
      lk_sound_classical M d ρ β (fun γ hγ => by
        simp only [List.mem_append, List.mem_cons] at hγ
        apply hΓ γ
        simp only [List.mem_append, List.mem_cons]
        rcases hγ with h₁ | rfl | rfl | h₂
        · exact Or.inl h₁
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr h₂))) hΔ
  | _, _, .permR Δ₁ φ ψ Δ₂ d => fun ρ β hΓ hΔ =>
      lk_sound_classical M d ρ β hΓ (fun δ hδ => by
        simp only [List.mem_append, List.mem_cons] at hδ
        apply hΔ δ
        simp only [List.mem_append, List.mem_cons]
        rcases hδ with h₁ | rfl | rfl | h₂
        · exact Or.inl h₁
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr h₂)))
  | _, _, .negL φ d => fun ρ β hΓ hΔ => by
      have hnp : ¬ satClassicalAux M ρ β φ := hΓ (.neg φ) List.mem_cons_self
      exact lk_sound_classical M d ρ β
        (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnp) (hΔ δ))
  | _, _, .negR φ d => fun ρ β hΓ hΔ => by
      have hnnp : ¬ ¬ satClassicalAux M ρ β φ := hΔ (.neg φ) List.mem_cons_self
      apply hnnp; intro hp
      exact lk_sound_classical M d ρ β
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hp) (hΓ γ))
        (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ))
  | _, _, .conjL φ ψ d => fun ρ β hΓ hΔ => by
      obtain ⟨hp, hq⟩ := hΓ (.conj φ ψ) List.mem_cons_self
      exact lk_sound_classical M d ρ β (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hm
        · exact hp
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact hq
          · exact hΓ γ (List.mem_cons_of_mem _ hm')) hΔ
  | _, _, .conjR φ ψ d₁ d₂ => fun ρ β hΓ hΔ => by
      have hnc : ¬ (satClassicalAux M ρ β φ ∧ satClassicalAux M ρ β ψ) :=
        hΔ (.conj φ ψ) List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hnp : ¬ satClassicalAux M ρ β φ := fun hp => by
        have hnq : ¬ satClassicalAux M ρ β ψ := fun hq => hnc ⟨hp, hq⟩
        exact lk_sound_classical M d₂ ρ β hΓ
          (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnq) (hΔ' δ))
      exact lk_sound_classical M d₁ ρ β hΓ
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnp) (hΔ' δ))
  | _, _, .disjL φ ψ d₁ d₂ => fun ρ β hΓ hΔ => by
      have hd : ¬ (¬ satClassicalAux M ρ β φ ∧ ¬ satClassicalAux M ρ β ψ) :=
        hΓ (.disj φ ψ) List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply hd
      exact ⟨fun hp => lk_sound_classical M d₁ ρ β
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hp) (hΓ' γ)) hΔ,
        fun hq => lk_sound_classical M d₂ ρ β
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hq) (hΓ' γ)) hΔ⟩
  | _, _, .disjR φ ψ d => fun ρ β hΓ hΔ => by
      have hnd : ¬ ¬ (¬ satClassicalAux M ρ β φ ∧ ¬ satClassicalAux M ρ β ψ) :=
        hΔ (.disj φ ψ) List.mem_cons_self
      apply hnd; rintro ⟨hnp, hnq⟩
      exact lk_sound_classical M d ρ β hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact hnp
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact hnq
          · exact hΔ δ (List.mem_cons_of_mem _ hm'))
  | _, _, .implL φ ψ d₁ d₂ => fun ρ β hΓ hΔ => by
      have himp : satClassicalAux M ρ β φ → satClassicalAux M ρ β ψ :=
        hΓ (.impl φ ψ) List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hnp : ¬ satClassicalAux M ρ β φ := fun hp =>
        lk_sound_classical M d₂ ρ β
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ himp hp) (hΓ' γ)) hΔ
      exact lk_sound_classical M d₁ ρ β hΓ'
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnp) (hΔ δ))
  | _, _, .implR φ ψ d => fun ρ β hΓ hΔ => by
      have hnimp : ¬ (satClassicalAux M ρ β φ → satClassicalAux M ρ β ψ) :=
        hΔ (.impl φ ψ) List.mem_cons_self
      have hnq : ¬ satClassicalAux M ρ β ψ := fun hq => hnimp (fun _ => hq)
      have hnp : ¬ satClassicalAux M ρ β φ := fun hp =>
        lk_sound_classical M d ρ β
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hp) (hΓ γ))
          (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnq)
            (fun m => hΔ δ (List.mem_cons_of_mem _ m)))
      exact hnimp (fun hp => False.elim (hnp hp))
  | _, _, .allL φ t ht d => fun ρ β hΓ hΔ => by
      have hall := hΓ (.all φ) List.mem_cons_self (evalTerm M ρ t)
      have hinst : satClassicalAux M ρ β (φ.inst t) := by
        rw [FOForm.inst, satClassicalAux_openRec M ρ ht φ 0 β, insertBEnv_zero]
        exact hall
      exact lk_sound_classical M d ρ β
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hinst)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))) hΔ
  | _, _, .allR φ y hyΓ hyΔ hyφ d => fun ρ β hΓ hΔ => by
      have hnall : ¬ ∀ v : M.Dom, satClassicalAux M ρ (consBEnv v β) φ :=
        hΔ (.all φ) List.mem_cons_self
      apply hnall; intro v
      apply satClassicalAux_dn M φ ρ (consBEnv v β)
      intro hnv
      let ρ' := updateFEnv ρ y v
      have hagree : ∀ (χ : FOForm sig), y ∉ χ.freeVars →
          (satClassicalAux M ρ' β χ ↔ satClassicalAux M ρ β χ) := fun χ hny =>
        satClassicalAux_congr_freeVars M χ β (fun x hx => by
          have hne : x ≠ y := fun e => hny (e ▸ hx)
          simp only [ρ', updateFEnv, hne, ↓reduceIte])
      have hnfv : ¬ satClassicalAux M ρ' β (φ.inst (.fvar y)) := by
        rw [FOForm.inst, satClassicalAux_openRec M ρ' (u := .fvar y) rfl φ 0 β, insertBEnv_zero]
        have hyval : evalTerm M ρ' (.fvar y) = v := by
          simp only [evalTerm, evalFOTerm, ρ', updateFEnv, ↓reduceIte]
        rw [hyval]
        intro hsat'
        have hsat := (satClassicalAux_congr_freeVars M φ (ρ₁ := ρ') (ρ₂ := ρ) (consBEnv v β)
          (fun x hx => by
            have hne : x ≠ y := fun e => hyφ (e ▸ hx)
            simp only [ρ', updateFEnv, hne, ↓reduceIte])).mp hsat'
        exact hnv hsat
      exact lk_sound_classical M d ρ' β
        (fun γ hγ => (hagree γ (hyΓ γ hγ)).mpr (hΓ γ hγ))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnfv)
          (fun hm => fun hs => hΔ δ (List.mem_cons_of_mem _ hm) ((hagree δ (hyΔ δ hm)).mp hs)))
  | _, _, .exL φ y hyΓ hyΔ hyφ d => fun ρ β hΓ hΔ => by
      have hex : ¬ ∀ v : M.Dom, ¬ satClassicalAux M ρ (consBEnv v β) φ :=
        hΓ (.ex φ) List.mem_cons_self
      apply hex; intro v hv
      let ρ' := updateFEnv ρ y v
      have hagree : ∀ (χ : FOForm sig), y ∉ χ.freeVars →
          (satClassicalAux M ρ' β χ ↔ satClassicalAux M ρ β χ) := fun χ hny =>
        satClassicalAux_congr_freeVars M χ β (fun x hx => by
          have hne : x ≠ y := fun e => hny (e ▸ hx)
          simp only [ρ', updateFEnv, hne, ↓reduceIte])
      have hfv : satClassicalAux M ρ' β (φ.inst (.fvar y)) := by
        rw [FOForm.inst, satClassicalAux_openRec M ρ' (u := .fvar y) rfl φ 0 β, insertBEnv_zero]
        have hyval : evalTerm M ρ' (.fvar y) = v := by
          simp only [evalTerm, evalFOTerm, ρ', updateFEnv, ↓reduceIte]
        rw [hyval]
        exact (satClassicalAux_congr_freeVars M φ (ρ₁ := ρ') (ρ₂ := ρ) (consBEnv v β)
          (fun x hx => by
            have hne : x ≠ y := fun e => hyφ (e ▸ hx)
            simp only [ρ', updateFEnv, hne, ↓reduceIte])).mpr hv
      exact lk_sound_classical M d ρ' β
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hfv)
          (fun hm => (hagree γ (hyΓ γ hm)).mpr (hΓ γ (List.mem_cons_of_mem _ hm))))
        (fun δ hδ => fun hs => hΔ δ hδ ((hagree δ (hyΔ δ hδ)).mp hs))
  | _, _, .exR φ t ht d => fun ρ β hΓ hΔ => by
      have hnex : ¬ ¬ ∀ v : M.Dom, ¬ satClassicalAux M ρ (consBEnv v β) φ :=
        hΔ (.ex φ) List.mem_cons_self
      apply hnex; intro hall
      have hnt : ¬ satClassicalAux M ρ β (φ.inst t) := by
        rw [FOForm.inst, satClassicalAux_openRec M ρ ht φ 0 β, insertBEnv_zero]
        exact hall (evalTerm M ρ t)
      exact lk_sound_classical M d ρ β hΓ
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnt)
          (fun hm => hΔ δ (List.mem_cons_of_mem _ hm)))
  | _, _, .cut _ A d₁ d₂ => fun ρ β hΓ hΔ => by
      have hnA : ¬ satClassicalAux M ρ β A := fun hA =>
        lk_sound_classical M d₂ ρ β
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hA) (hΓ γ)) hΔ
      exact lk_sound_classical M d₁ ρ β hΓ
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnA) (hΔ δ))

/-- Direct Tarski soundness (`satFOForm`) for derivations (including `cut`!) from universal-prenex
hypotheses `Γ` to a quantifier-free conclusion `δ`, completely choice-free (`[propext, Quot.sound]`). -/
theorem lk_sound_univ_qf {sig : FOSig} {allowCut : Bool} {Γ : List (FOForm sig)} {δ : FOForm sig}
    (hΓ : AllUnivPrenex Γ) (hδ : δ.isQF = true)
    (π : FOLKProof allowCut Γ [δ])
    (M : FOStruct sig) (ρ : Nat → M.Dom)
    (hSatΓ : ∀ γ ∈ Γ, satFOForm M ρ γ) :
    satFOForm M ρ δ := by
  have hcl : satClassical M ρ δ := by
    apply satClassicalAux_dn M δ ρ _
    intro hnδ
    exact lk_sound_classical M π ρ (fun _ => M.defaultElem)
      (fun γ hγ => (satClassicalAux_iff_satFOFormAux_of_isUnivPrenex M ρ γ _ (hΓ γ hγ)).mpr
        (hSatΓ γ hγ))
      (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hnδ)
  exact (satClassicalAux_iff_satFOFormAux_of_isUnivPrenex M ρ δ _
    (isUnivPrenex_of_isQF hδ)).mp hcl

/-- Consistency of full first-order `LK` with cut (`⊢ ⊥` is uninhabited). -/
theorem lk_consistent {sig : FOSig} {allowCut : Bool}
    (π : FOLKProof allowCut ([] : List (FOForm sig)) [.bot]) : False := by
  let M : FOStruct sig := {
    Dom := Unit
    defaultElem := ()
    interpFunc := fun _ _ => ()
    interpRel := fun _ _ => false
  }
  exact lk_sound_univ_qf (fun _ h => by cases h) rfl π M (fun _ => ()) (fun _ h => by cases h)

/-- Syntactic atomic predicate application `r(t₁, ..., t_k)`, used for truth-table propositional
evaluations of quantifier-free formulas. -/
structure FOAtom (sig : FOSig) where
  -- Predicate symbol.
  rel : sig.Rel
  -- Argument term list.
  args : List (FOTerm sig)
  deriving DecidableEq

/-- Evaluates a quantifier-free `FOForm` as a pure boolean formula under an arbitrary truth-value
assignment `v : FOAtom sig → Bool` to syntactic atomic formulas. -/
def evalPropAtoms {sig : FOSig} (v : FOAtom sig → Bool) : FOForm sig → Bool
  | .bot => false
  | .top => true
  | .rel r args => v ⟨r, args⟩
  | .neg φ => !(evalPropAtoms v φ)
  | .conj φ ψ => evalPropAtoms v φ && evalPropAtoms v ψ
  | .disj φ ψ => evalPropAtoms v φ || evalPropAtoms v ψ
  | .impl φ ψ => !(evalPropAtoms v φ) || evalPropAtoms v ψ
  | .all _ | .ex _ => false

/-- A quantifier-free formula `φ` is a **propositional tautology** when `evalPropAtoms v φ = true`
for every boolean valuation `v : FOAtom sig → Bool` of its atomic subformulas. -/
def isPropTautology {sig : FOSig} (φ : FOForm sig) : Prop :=
  ∀ v : FOAtom sig → Bool, evalPropAtoms v φ = true

/-- Canonical propositional atom valuation induced by a first-order structure `(M, ρ, β)`. -/
def tarskiAtomValuation {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) (β : Nat → M.Dom) :
    FOAtom sig → Bool :=
  fun a => M.interpRel a.rel (evalFOTermList M ρ β a.args)

/-- On every quantifier-free formula, `evalQFBool M ρ β` agrees identically with `evalPropAtoms`
under `tarskiAtomValuation M ρ β`. -/
theorem evalQFBool_eq_evalPropAtoms {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom)
    (β : Nat → M.Dom) :
    ∀ φ : FOForm sig, evalQFBool M ρ β φ = evalPropAtoms (tarskiAtomValuation M ρ β) φ
  | .bot | .top | .rel _ _ | .all _ | .ex _ => rfl
  | .neg φ => congrArg Bool.not (evalQFBool_eq_evalPropAtoms M ρ β φ)
  | .conj φ ψ =>
      congr2 Bool.and
        (evalQFBool_eq_evalPropAtoms M ρ β φ) (evalQFBool_eq_evalPropAtoms M ρ β ψ)
  | .disj φ ψ =>
      congr2 Bool.or
        (evalQFBool_eq_evalPropAtoms M ρ β φ) (evalQFBool_eq_evalPropAtoms M ρ β ψ)
  | .impl φ ψ =>
      congr2 (fun a b => (!a) || b)
        (evalQFBool_eq_evalPropAtoms M ρ β φ) (evalQFBool_eq_evalPropAtoms M ρ β ψ)

/-- Every quantifier-free propositional tautology holds in every first-order Tarski structure `M`
under every variable valuation `ρ`. -/
theorem satFOForm_of_isPropTautology {sig : FOSig} {φ : FOForm sig}
    (hqf : φ.isQF = true) (htaut : isPropTautology φ)
    (M : FOStruct sig) (ρ : Nat → M.Dom) :
    satFOForm M ρ φ := by
  rw [satFOForm, satFOFormAux_iff_evalQFBool M ρ _ φ hqf, evalQFBool_eq_evalPropAtoms]
  exact htaut (tarskiAtomValuation M ρ _)

/-! ## Section 4: Syntactic Herbrand's Theorem & Witness Extraction from Cut-Free `LK` -/

/-- Explicit quantifier-instantiation chain transforming a prenex formula `φ` via locally-closed
witness terms down to a quantifier-free matrix `matrix`. -/
inductive HerbrandInst {sig : FOSig} : FOForm sig → Type
  | qf (θ : FOForm sig) (hqf : θ.isQF = true) : HerbrandInst θ
  | stepAll {α : FOForm sig} (t : FOTerm sig) (ht : t.isLC = true)
      (rest : HerbrandInst (α.inst t)) : HerbrandInst (.all α)
  | stepEx {α : FOForm sig} (u : FOTerm sig) (hu : u.isLC = true)
      (rest : HerbrandInst (α.inst u)) : HerbrandInst (.ex α)

/-- Underlying quantifier-free matrix produced by a `HerbrandInst`. -/
def HerbrandInst.matrix {sig : FOSig} : {φ : FOForm sig} → HerbrandInst φ → FOForm sig
  | _, .qf θ _ => θ
  | _, .stepAll _ _ rest => rest.matrix
  | _, .stepEx _ _ rest => rest.matrix

/-- Tuple of instantiating witness terms recorded along a `HerbrandInst`. -/
def HerbrandInst.terms {sig : FOSig} : {φ : FOForm sig} → HerbrandInst φ → List (FOTerm sig)
  | _, .qf _ _ => []
  | _, .stepAll t _ rest => t :: rest.terms
  | _, .stepEx u _ rest => u :: rest.terms

/-- Every `HerbrandInst.matrix` is quantifier-free. -/
theorem HerbrandInst.matrix_isQF {sig : FOSig} :
    {φ : FOForm sig} → (inst : HerbrandInst φ) → inst.matrix.isQF = true
  | _, .qf _ hqf => hqf
  | _, .stepAll _ _ rest => rest.matrix_isQF
  | _, .stepEx _ _ rest => rest.matrix_isQF

/-- Every term recorded in `inst.terms` is locally closed (`isLC = true`). -/
theorem HerbrandInst.terms_isLC {sig : FOSig} :
    {φ : FOForm sig} → (inst : HerbrandInst φ) → ∀ t ∈ inst.terms, t.isLC = true
  | _, .qf _ _, _, h => nomatch h
  | _, .stepAll _ ht rest, _, h =>
      (List.mem_cons.mp h).elim (fun e => e ▸ ht) (rest.terms_isLC _)
  | _, .stepEx _ hu rest, _, h =>
      (List.mem_cons.mp h).elim (fun e => e ▸ hu) (rest.terms_isLC _)

/-- On a quantifier-free formula `φ`, every `HerbrandInst φ` has `inst.matrix = φ`. -/
theorem HerbrandInst.matrix_eq_of_isQF {sig : FOSig} {φ : FOForm sig}
    (hqf : φ.isQF = true) (inst : HerbrandInst φ) : inst.matrix = φ := by
  cases inst with
  | qf _ _ => rfl
  | stepAll _ _ _ => cases hqf
  | stepEx _ _ _ => cases hqf

/-- Cast invariance of `HerbrandInst.matrix` along formula equalities. -/
@[simp] theorem HerbrandInst.matrix_cast {sig : FOSig} {φ₁ φ₂ : FOForm sig}
    (h : φ₁ = φ₂) (inst : HerbrandInst φ₁) :
    (h ▸ inst : HerbrandInst φ₂).matrix = inst.matrix := by
  subst h; rfl

/-- Cast invariance of `HerbrandInst.terms` along formula equalities. -/
@[simp] theorem HerbrandInst.terms_cast {sig : FOSig} {φ₁ φ₂ : FOForm sig}
    (h : φ₁ = φ₂) (inst : HerbrandInst φ₁) :
    (h ▸ inst : HerbrandInst φ₂).terms = inst.terms := by
  subst h; rfl

/-- Soundness of universal instantiation chains: if `φ` is prenex universal and `M, ρ ⊨ φ`, then
`M, ρ ⊨ inst.matrix`. -/
theorem HerbrandInst.sat_matrix_of_univ {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) :
    ∀ {φ : FOForm sig} (inst : HerbrandInst φ), φ.isUnivPrenex = true →
      satFOForm M ρ φ → satFOForm M ρ inst.matrix
  | _, .qf _ _, _, h => h
  | .all α, .stepAll t ht rest, huniv, hsat => by
      have hinst : satFOForm M ρ (α.inst t) := by
        rw [satFOForm, FOForm.inst, satFOFormAux_openRec M ρ ht α 0 _, insertBEnv_zero]
        exact hsat (evalTerm M ρ t)
      have huniv' : (α.inst t).isUnivPrenex = true := by
        rw [FOForm.inst, isUnivPrenex_openRec]; exact huniv
      exact rest.sat_matrix_of_univ M ρ huniv' hinst
  | _, .stepEx _ _ _, huniv, _ => Bool.noConfusion huniv

/-- Soundness of existential instantiation chains: if `ψ` is prenex existential and
`M, ρ ⊨ inst.matrix`, then `M, ρ ⊨ ψ`. -/
theorem HerbrandInst.sat_ex_of_matrix {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) :
    ∀ {ψ : FOForm sig} (inst : HerbrandInst ψ), ψ.isExPrenex = true →
      satFOForm M ρ inst.matrix → satFOForm M ρ ψ
  | _, .qf _ _, _, h => h
  | _, .stepAll _ _ _, hex, _ => Bool.noConfusion hex
  | .ex α, .stepEx u hu rest, hex, hmat => by
      have hex' : (α.inst u).isExPrenex = true := by
        rw [FOForm.inst, isExPrenex_openRec]; exact hex
      have hinst := rest.sat_ex_of_matrix M ρ hex' hmat
      refine ⟨evalTerm M ρ u, ?_⟩
      rw [satFOForm, FOForm.inst, satFOFormAux_openRec M ρ hu α 0 _, insertBEnv_zero] at hinst
      exact hinst

/-- An instantiated antecedent entry pointing to a specific formula `Γ.get idx` in `Γ`. -/
structure AntecedentInst {sig : FOSig} (Γ : List (FOForm sig)) where
  -- Position in antecedent list `Γ`.
  idx : Fin Γ.length
  -- Quantifier-instantiation chain for `Γ.get idx`.
  inst : HerbrandInst (Γ.get idx)

/-- An instantiated succedent entry pointing to a specific formula `Δ.get idx` in `Δ`. -/
structure SuccedentInst {sig : FOSig} (Δ : List (FOForm sig)) where
  -- Position in succedent list `Δ`.
  idx : Fin Δ.length
  -- Quantifier-instantiation chain for `Δ.get idx`.
  inst : HerbrandInst (Δ.get idx)

/-- Syntactic Herbrand certificate extracted from a cut-free derivation of `Γ ⊢ Δ`. -/
structure HerbrandCertificate {sig : FOSig} (Γ Δ : List (FOForm sig)) where
  -- Finite list of instantiated universal antecedent formulas.
  instΓ : List (AntecedentInst Γ)
  -- Finite list of instantiated existential succedent formulas.
  instΔ : List (SuccedentInst Δ)

/-- Iterated syntactic conjunction `φ₁ ∧ ... ∧ φ_k` (`⊤` when empty). -/
def bigConj {sig : FOSig} : List (FOForm sig) → FOForm sig
  | [] => .top
  | φ :: φs => .conj φ (bigConj φs)

/-- Iterated syntactic disjunction `ψ₁ ∨ ... ∨ ψ_m` (`⊥` when empty). -/
def bigDisj {sig : FOSig} : List (FOForm sig) → FOForm sig
  | [] => .bot
  | ψ :: ψs => .disj ψ (bigDisj ψs)

/-- Quantifier-free conjunction `⋀_{(i, t⃗) ∈ instΓ} θ_i(t⃗)` of a `HerbrandCertificate`. -/
def HerbrandCertificate.antecedentConj {sig : FOSig} {Γ Δ : List (FOForm sig)}
    (c : HerbrandCertificate Γ Δ) : FOForm sig :=
  bigConj (c.instΓ.map (fun e => e.inst.matrix))

/-- Quantifier-free disjunction `⋁_{(j, u⃗) ∈ instΔ} ψ_j(u⃗)` of a `HerbrandCertificate`. -/
def HerbrandCertificate.succedentDisj {sig : FOSig} {Γ Δ : List (FOForm sig)}
    (c : HerbrandCertificate Γ Δ) : FOForm sig :=
  bigDisj (c.instΔ.map (fun e => e.inst.matrix))

/-- Quantifier-free Herbrand implication `(⋀ instΓ) → (⋁ instΔ)`. -/
def HerbrandCertificate.implication {sig : FOSig} {Γ Δ : List (FOForm sig)}
    (c : HerbrandCertificate Γ Δ) : FOForm sig :=
  .impl c.antecedentConj c.succedentDisj

/-- `bigConj` preserves `isQF`. -/
theorem isQF_bigConj {sig : FOSig} :
    ∀ {l : List (FOForm sig)}, (∀ φ ∈ l, φ.isQF = true) → (bigConj l).isQF = true
  | [], _ => rfl
  | φ :: φs, h => by
      simp only [bigConj, FOForm.isQF, Bool.and_eq_true]
      exact ⟨h φ List.mem_cons_self, isQF_bigConj (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

/-- `bigDisj` preserves `isQF`. -/
theorem isQF_bigDisj {sig : FOSig} :
    ∀ {l : List (FOForm sig)}, (∀ ψ ∈ l, ψ.isQF = true) → (bigDisj l).isQF = true
  | [], _ => rfl
  | ψ :: ψs, h => by
      simp only [bigDisj, FOForm.isQF, Bool.and_eq_true]
      exact ⟨h ψ List.mem_cons_self, isQF_bigDisj (fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))⟩

/-- The Herbrand implication of any `HerbrandCertificate` is quantifier-free. -/
theorem HerbrandCertificate.implication_isQF {sig : FOSig} {Γ Δ : List (FOForm sig)}
    (c : HerbrandCertificate Γ Δ) : c.implication.isQF = true := by
  simp only [HerbrandCertificate.implication, HerbrandCertificate.antecedentConj,
    HerbrandCertificate.succedentDisj, FOForm.isQF, Bool.and_eq_true]
  refine ⟨isQF_bigConj (fun φ hφ => ?_), isQF_bigDisj (fun ψ hψ => ?_)⟩
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hφ; exact e.inst.matrix_isQF
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hψ; exact e.inst.matrix_isQF

/-- Propositional evaluation of `bigConj` equals universal quantification over list members. -/
theorem evalPropAtoms_bigConj {sig : FOSig} (v : FOAtom sig → Bool) :
    ∀ (l : List (FOForm sig)),
      (evalPropAtoms v (bigConj l) = true) ↔ (∀ φ ∈ l, evalPropAtoms v φ = true)
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => rfl)⟩
  | φ :: φs => by
      simp only [bigConj, evalPropAtoms, Bool.and_eq_true, evalPropAtoms_bigConj v φs,
        List.mem_cons, forall_eq_or_imp]

/-- Propositional evaluation of `bigDisj` equals existential quantification over list members. -/
theorem evalPropAtoms_bigDisj {sig : FOSig} (v : FOAtom sig → Bool) :
    ∀ (l : List (FOForm sig)),
      (evalPropAtoms v (bigDisj l) = true) ↔ (∃ ψ ∈ l, evalPropAtoms v ψ = true)
  | [] => ⟨(fun h => Bool.noConfusion h), (fun ⟨_, h, _⟩ => nomatch h)⟩
  | ψ :: ψs => by
      simp only [bigDisj, evalPropAtoms, Bool.or_eq_true, evalPropAtoms_bigDisj v ψs,
        List.mem_cons, exists_eq_or_imp]

/-- Direct Tarski satisfaction of `bigConj`. -/
theorem satFOForm_bigConj {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) :
    ∀ (l : List (FOForm sig)),
      satFOForm M ρ (bigConj l) ↔ (∀ φ ∈ l, satFOForm M ρ φ)
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => trivial)⟩
  | φ :: φs => by
      simp only [bigConj, satFOForm, satFOFormAux, List.mem_cons, forall_eq_or_imp]
      exact and_congr Iff.rfl (satFOForm_bigConj M ρ φs)

/-- Direct Tarski satisfaction of `bigDisj`. -/
theorem satFOForm_bigDisj {sig : FOSig} (M : FOStruct sig) (ρ : Nat → M.Dom) :
    ∀ (l : List (FOForm sig)),
      satFOForm M ρ (bigDisj l) ↔ (∃ ψ ∈ l, satFOForm M ρ ψ)
  | [] => ⟨False.elim, (fun ⟨_, h, _⟩ => nomatch h)⟩
  | ψ :: ψs => by
      simp only [bigDisj, satFOForm, satFOFormAux, List.mem_cons, exists_eq_or_imp]
      exact or_congr Iff.rfl (satFOForm_bigDisj M ρ ψs)

private def reindexAnt {sig : FOSig} {Γ₁ Γ₂ : List (FOForm sig)}
    (f : Fin Γ₁.length → Fin Γ₂.length) (hf : ∀ i, Γ₂.get (f i) = Γ₁.get i)
    (e : AntecedentInst Γ₁) : AntecedentInst Γ₂ :=
  ⟨f e.idx, (hf e.idx).symm ▸ e.inst⟩

private def reindexSuc {sig : FOSig} {Δ₁ Δ₂ : List (FOForm sig)}
    (f : Fin Δ₁.length → Fin Δ₂.length) (hf : ∀ j, Δ₂.get (f j) = Δ₁.get j)
    (e : SuccedentInst Δ₁) : SuccedentInst Δ₂ :=
  ⟨f e.idx, (hf e.idx).symm ▸ e.inst⟩

private def contrIdx {sig : FOSig} (φ : FOForm sig) (Γ : List (FOForm sig)) :
    Fin (φ :: φ :: Γ).length → Fin (φ :: Γ).length
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | ⟨1, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | ⟨k + 2, hk⟩ => ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩

private theorem get_contrIdx {sig : FOSig} (φ : FOForm sig) (Γ : List (FOForm sig))
    (i : Fin (φ :: φ :: Γ).length) :
    (φ :: Γ).get (contrIdx φ Γ i) = (φ :: φ :: Γ).get i := by
  rcases i with ⟨_ | _ | k, hk⟩ <;> rfl

private def permSwapIdx {sig : FOSig} :
    (pre : List (FOForm sig)) → (φ ψ : FOForm sig) → (Γ₂ : List (FOForm sig)) →
    Fin (pre ++ φ :: ψ :: Γ₂).length → Fin (pre ++ ψ :: φ :: Γ₂).length
  | [], _, _, _, ⟨0, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  | [], _, _, _, ⟨1, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | [], _, _, _, ⟨k + 2, hk⟩ => ⟨k + 2, hk⟩
  | _ :: _, _, _, _, ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | _ :: pre, φ, ψ, Γ₂, ⟨k + 1, hk⟩ =>
      (permSwapIdx pre φ ψ Γ₂ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

private theorem get_permSwapIdx {sig : FOSig} :
    ∀ (pre : List (FOForm sig)) (φ ψ : FOForm sig) (Γ₂ : List (FOForm sig))
      (i : Fin (pre ++ φ :: ψ :: Γ₂).length),
      (pre ++ ψ :: φ :: Γ₂).get (permSwapIdx pre φ ψ Γ₂ i) = (pre ++ φ :: ψ :: Γ₂).get i
  | [], _, _, _, ⟨0, _⟩ | [], _, _, _, ⟨1, _⟩ | [], _, _, _, ⟨_ + 2, _⟩ => rfl
  | _ :: _, _, _, _, ⟨0, _⟩ => rfl
  | _ :: pre, φ, ψ, Γ₂, ⟨k + 1, hk⟩ =>
      get_permSwapIdx pre φ ψ Γ₂ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def dropHeadAnt {sig : FOSig} {α : FOForm sig} {Γ : List (FOForm sig)} :
    List (AntecedentInst (α :: Γ)) → List (AntecedentInst Γ)
  | [] => []
  | ⟨⟨0, _⟩, _⟩ :: es => dropHeadAnt es
  | ⟨⟨k + 1, hk⟩, inst⟩ :: es => ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, inst⟩ :: dropHeadAnt es

private def dropHeadSuc {sig : FOSig} {α : FOForm sig} {Δ : List (FOForm sig)} :
    List (SuccedentInst (α :: Δ)) → List (SuccedentInst Δ)
  | [] => []
  | ⟨⟨0, _⟩, _⟩ :: es => dropHeadSuc es
  | ⟨⟨k + 1, hk⟩, inst⟩ :: es => ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, inst⟩ :: dropHeadSuc es

private theorem length_dropHeadAnt_le {sig : FOSig} {α : FOForm sig} {Γ : List (FOForm sig)} :
    ∀ (l : List (AntecedentInst (α :: Γ))), (dropHeadAnt l).length ≤ l.length
  | [] => Nat.le_refl 0
  | ⟨⟨0, _⟩, _⟩ :: es => Nat.le_trans (length_dropHeadAnt_le es) (Nat.le_succ _)
  | ⟨⟨_ + 1, _⟩, _⟩ :: es => Nat.succ_le_succ (length_dropHeadAnt_le es)

private theorem length_dropHeadSuc_le {sig : FOSig} {α : FOForm sig} {Δ : List (FOForm sig)} :
    ∀ (l : List (SuccedentInst (α :: Δ))), (dropHeadSuc l).length ≤ l.length
  | [] => Nat.le_refl 0
  | ⟨⟨0, _⟩, _⟩ :: es => Nat.le_trans (length_dropHeadSuc_le es) (Nat.le_succ _)
  | ⟨⟨_ + 1, _⟩, _⟩ :: es => Nat.succ_le_succ (length_dropHeadSuc_le es)

private theorem allAnt_of_dropHeadAnt {sig : FOSig} (v : FOAtom sig → Bool)
    {α : FOForm sig} {Γ : List (FOForm sig)} (hqf : α.isQF = true)
    (hα : evalPropAtoms v α = true) :
    ∀ (l : List (AntecedentInst (α :: Γ))),
      (∀ e ∈ dropHeadAnt l, evalPropAtoms v e.inst.matrix = true) →
      (∀ e ∈ l, evalPropAtoms v e.inst.matrix = true)
  | [], _, _, he => nomatch he
  | ⟨⟨0, _⟩, inst⟩ :: es, htail, e, he => by
      rcases List.mem_cons.mp he with rfl | hm
      · rw [inst.matrix_eq_of_isQF hqf]; exact hα
      · exact allAnt_of_dropHeadAnt v hqf hα es htail e hm
  | ⟨⟨k + 1, hk⟩, inst⟩ :: es, htail, e, he => by
      rcases List.mem_cons.mp he with rfl | hm
      · exact htail ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, inst⟩ List.mem_cons_self
      · exact allAnt_of_dropHeadAnt v hqf hα es
          (fun e' he' => htail e' (List.mem_cons_of_mem _ he')) e hm

private theorem anySuc_dropHeadSuc {sig : FOSig} (v : FOAtom sig → Bool)
    {α : FOForm sig} {Δ : List (FOForm sig)} (hqf : α.isQF = true) :
    ∀ (l : List (SuccedentInst (α :: Δ))),
      (∃ e ∈ l, evalPropAtoms v e.inst.matrix = true) →
      evalPropAtoms v α = true ∨ ∃ e ∈ dropHeadSuc l, evalPropAtoms v e.inst.matrix = true
  | [], ⟨_, h, _⟩ => nomatch h
  | ⟨⟨0, _⟩, inst⟩ :: es, ⟨e, he, hv⟩ => by
      rcases List.mem_cons.mp he with rfl | hm
      · rw [inst.matrix_eq_of_isQF hqf] at hv; exact Or.inl hv
      · exact anySuc_dropHeadSuc v hqf es ⟨e, hm, hv⟩
  | ⟨⟨k + 1, hk⟩, inst⟩ :: es, ⟨e, he, hv⟩ => by
      rcases List.mem_cons.mp he with rfl | hm
      · exact Or.inr ⟨⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, inst⟩, List.mem_cons_self, hv⟩
      · rcases anySuc_dropHeadSuc v hqf es ⟨e, hm, hv⟩ with hα | ⟨e', he', hv'⟩
        · exact Or.inl hα
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hv'⟩

private def liftAllLInst {sig : FOSig} (φ : FOForm sig) (t : FOTerm sig) (ht : t.isLC = true)
    (Γ : List (FOForm sig)) : AntecedentInst (φ.inst t :: Γ) → AntecedentInst (.all φ :: Γ)
  | ⟨⟨0, _⟩, inst⟩ => ⟨⟨0, Nat.zero_lt_succ _⟩, .stepAll t ht inst⟩
  | ⟨⟨k + 1, hk⟩, inst⟩ => ⟨⟨k + 1, hk⟩, inst⟩

private def liftExRInst {sig : FOSig} (φ : FOForm sig) (u : FOTerm sig) (hu : u.isLC = true)
    (Δ : List (FOForm sig)) : SuccedentInst (φ.inst u :: Δ) → SuccedentInst (.ex φ :: Δ)
  | ⟨⟨0, _⟩, inst⟩ => ⟨⟨0, Nat.zero_lt_succ _⟩, .stepEx u hu inst⟩
  | ⟨⟨k + 1, hk⟩, inst⟩ => ⟨⟨k + 1, hk⟩, inst⟩

/-- Collects all explicit quantifier-instantiation witness terms (`allL` and `exR` terms)
occurring in a cut-free `FOLKProof false` tree. -/
def herbrandTerms {sig : FOSig} :
    {Γ Δ : List (FOForm sig)} → FOLKProof false Γ Δ → List (FOTerm sig)
  | _, _, .ax _ _ _ | _, _, .botL _ _ | _, _, .topR _ _ => []
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .permL _ _ _ _ d | _, _, .permR _ _ _ _ d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .conjL _ _ d | _, _, .disjR _ _ d
  | _, _, .implR _ _ d | _, _, .allR _ _ _ _ _ d | _, _, .exL _ _ _ _ _ d => herbrandTerms d
  | _, _, .allL _ t _ d => t :: herbrandTerms d
  | _, _, .exR _ u _ d => u :: herbrandTerms d
  | _, _, .conjR _ _ d₁ d₂ | _, _, .disjL _ _ d₁ d₂ | _, _, .implL _ _ d₁ d₂ =>
      herbrandTerms d₁ ++ herbrandTerms d₂
  | _, _, .cut hcut _ _ _ => nomatch hcut

/-- The number of quantifier witness terms extracted from any cut-free proof is bounded above by
`π.proofLines` (and hence `≤ π.proofSize`). -/
theorem herbrandTerms_length_le_proofLines {sig : FOSig} :
    ∀ {Γ Δ : List (FOForm sig)} (π : FOLKProof false Γ Δ), (herbrandTerms π).length ≤ π.proofLines
  | _, _, .ax _ _ _ | _, _, .botL _ _ | _, _, .topR _ _ => Nat.zero_le 1
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .permL _ _ _ _ d | _, _, .permR _ _ _ _ d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .conjL _ _ d | _, _, .disjR _ _ d
  | _, _, .implR _ _ d | _, _, .allR _ _ _ _ _ d | _, _, .exL _ _ _ _ _ d =>
      Nat.le_trans (herbrandTerms_length_le_proofLines d) (Nat.le_succ _)
  | _, _, .allL _ _ _ d | _, _, .exR _ _ _ d =>
      Nat.succ_le_succ (herbrandTerms_length_le_proofLines d)
  | _, _, .conjR _ _ d₁ d₂ | _, _, .disjL _ _ d₁ d₂ | _, _, .implL _ _ d₁ d₂ => by
      have ih₁ := herbrandTerms_length_le_proofLines d₁
      have ih₂ := herbrandTerms_length_le_proofLines d₂
      simp only [herbrandTerms, List.length_append, FOLKProof.proofLines]
      omega
  | _, _, .cut hcut _ _ _ => nomatch hcut

private def boolCasesEq {α : Type} (b : Bool) (t : b = true → α) (f : α) : α :=
  match b with
  | true => t rfl
  | false => f

private theorem boolCasesEq_true {α : Type} {b : Bool} (hb : b = true)
    (t : b = true → α) (f : α) : boolCasesEq b t f = t hb := by
  subst hb; rfl

private theorem boolCasesEq_split {α : Type} (b : Bool) (t : b = true → α) (f : α)
    (P : α → Prop) (ht : ∀ h, P (t h)) (hf : P f) :
    P (boolCasesEq b t f) := by
  cases b with
  | true => exact ht rfl
  | false => exact hf

/-- Constructively extracts a `HerbrandCertificate Γ Δ` by pure structural recursion on any
cut-free derivation `π : FOLKProof false Γ Δ`. -/
def extractHerbrand {sig : FOSig} :
    {Γ Δ : List (FOForm sig)} → FOLKProof false Γ Δ → HerbrandCertificate Γ Δ
  | Γ, Δ, .ax i j heq =>
      boolCasesEq (Γ.get i).isQF
        (fun hqf =>
          { instΓ := [⟨i, .qf (Γ.get i) hqf⟩]
            instΔ := [⟨j, .qf (Δ.get j) (heq ▸ hqf)⟩] })
        { instΓ := [], instΔ := [] }
  | _, _, .botL i hbot =>
      { instΓ := [⟨i, hbot ▸ .qf .bot rfl⟩]
        instΔ := [] }
  | _, _, .topR j htop =>
      { instΓ := []
        instΔ := [⟨j, htop ▸ .qf .top rfl⟩] }
  | _, _, .weakL _ d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ.map (reindexAnt Fin.succ (fun _ => rfl))
        instΔ := c.instΔ }
  | _, _, .weakR _ d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ
        instΔ := c.instΔ.map (reindexSuc Fin.succ (fun _ => rfl)) }
  | _, _, .contrL φ d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ.map (reindexAnt (contrIdx φ _) (get_contrIdx φ _))
        instΔ := c.instΔ }
  | _, _, .contrR φ d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ
        instΔ := c.instΔ.map (reindexSuc (contrIdx φ _) (get_contrIdx φ _)) }
  | _, _, .permL Γ₁ φ ψ Γ₂ d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ.map (reindexAnt (permSwapIdx Γ₁ φ ψ Γ₂) (get_permSwapIdx Γ₁ φ ψ Γ₂))
        instΔ := c.instΔ }
  | _, _, .permR Δ₁ φ ψ Δ₂ d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ
        instΔ := c.instΔ.map (reindexSuc (permSwapIdx Δ₁ φ ψ Δ₂) (get_permSwapIdx Δ₁ φ ψ Δ₂)) }
  | _, _, .negL φ d =>
      boolCasesEq φ.isQF
        (fun hqf =>
          let c := extractHerbrand d
          { instΓ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.neg φ) hqf⟩ ::
                c.instΓ.map (reindexAnt Fin.succ (fun _ => rfl))
            instΔ := dropHeadSuc c.instΔ })
        { instΓ := [], instΔ := [] }
  | _, _, .negR φ d =>
      boolCasesEq φ.isQF
        (fun hqf =>
          let c := extractHerbrand d
          { instΓ := dropHeadAnt c.instΓ
            instΔ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.neg φ) hqf⟩ ::
                c.instΔ.map (reindexSuc Fin.succ (fun _ => rfl)) })
        { instΓ := [], instΔ := [] }
  | _, _, .conjL φ ψ d =>
      boolCasesEq (FOForm.conj φ ψ).isQF
        (fun hqf =>
          let c := extractHerbrand d
          { instΓ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.conj φ ψ) hqf⟩ ::
                (dropHeadAnt (dropHeadAnt c.instΓ)).map (reindexAnt Fin.succ (fun _ => rfl))
            instΔ := c.instΔ })
        { instΓ := [], instΔ := [] }
  | _, _, .conjR φ ψ d₁ d₂ =>
      boolCasesEq (FOForm.conj φ ψ).isQF
        (fun hqf =>
          let c₁ := extractHerbrand d₁
          let c₂ := extractHerbrand d₂
          { instΓ := c₁.instΓ ++ c₂.instΓ
            instΔ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.conj φ ψ) hqf⟩ ::
                ((dropHeadSuc c₁.instΔ ++ dropHeadSuc c₂.instΔ).map
                  (reindexSuc Fin.succ (fun _ => rfl))) })
        { instΓ := [], instΔ := [] }
  | _, _, .disjL φ ψ d₁ d₂ =>
      boolCasesEq (FOForm.disj φ ψ).isQF
        (fun hqf =>
          let c₁ := extractHerbrand d₁
          let c₂ := extractHerbrand d₂
          { instΓ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.disj φ ψ) hqf⟩ ::
                ((dropHeadAnt c₁.instΓ ++ dropHeadAnt c₂.instΓ).map
                  (reindexAnt Fin.succ (fun _ => rfl)))
            instΔ := c₁.instΔ ++ c₂.instΔ })
        { instΓ := [], instΔ := [] }
  | _, _, .disjR φ ψ d =>
      boolCasesEq (FOForm.disj φ ψ).isQF
        (fun hqf =>
          let c := extractHerbrand d
          { instΓ := c.instΓ
            instΔ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.disj φ ψ) hqf⟩ ::
                (dropHeadSuc (dropHeadSuc c.instΔ)).map (reindexSuc Fin.succ (fun _ => rfl)) })
        { instΓ := [], instΔ := [] }
  | _, _, .implL φ ψ d₁ d₂ =>
      boolCasesEq (FOForm.impl φ ψ).isQF
        (fun hqf =>
          let c₁ := extractHerbrand d₁
          let c₂ := extractHerbrand d₂
          { instΓ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.impl φ ψ) hqf⟩ ::
                ((c₁.instΓ ++ dropHeadAnt c₂.instΓ).map (reindexAnt Fin.succ (fun _ => rfl)))
            instΔ := dropHeadSuc c₁.instΔ ++ c₂.instΔ })
        { instΓ := [], instΔ := [] }
  | _, _, .implR φ ψ d =>
      boolCasesEq (FOForm.impl φ ψ).isQF
        (fun hqf =>
          let c := extractHerbrand d
          { instΓ := dropHeadAnt c.instΓ
            instΔ := ⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.impl φ ψ) hqf⟩ ::
                (dropHeadSuc c.instΔ).map (reindexSuc Fin.succ (fun _ => rfl)) })
        { instΓ := [], instΔ := [] }
  | _, _, .allL φ t ht d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ.map (liftAllLInst φ t ht _)
        instΔ := c.instΔ }
  | _, _, .allR _ _ _ _ _ _ => { instΓ := [], instΔ := [] }
  | _, _, .exL _ _ _ _ _ _ => { instΓ := [], instΔ := [] }
  | _, _, .exR φ u hu d =>
      let c := extractHerbrand d
      { instΓ := c.instΓ
        instΔ := c.instΔ.map (liftExRInst φ u hu _) }
  | _, _, .cut hcut _ _ _ => nomatch hcut

/-- **Herbrand Instance Bound (`herbrand_instances_le_proofLines`):**
Both extracted instance lists `(extractHerbrand π).instΓ` and `(extractHerbrand π).instΔ` have
length at most `π.proofLines` (and hence `≤ π.proofSize`). -/
theorem herbrand_instances_le_proofLines {sig : FOSig} :
    ∀ {Γ Δ : List (FOForm sig)} (π : FOLKProof false Γ Δ),
      (extractHerbrand π).instΓ.length ≤ π.proofLines ∧
      (extractHerbrand π).instΔ.length ≤ π.proofLines
  | Γ, Δ, .ax i _ _ => by
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      exact boolCasesEq_split (Γ.get i).isQF _ _
        (fun c : HerbrandCertificate Γ Δ => c.instΓ.length ≤ 1 ∧ c.instΔ.length ≤ 1)
        (fun _ => ⟨Nat.le_refl 1, Nat.le_refl 1⟩)
        ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  | _, _, .botL _ _ => ⟨Nat.le_refl 1, Nat.zero_le 1⟩
  | _, _, .topR _ _ => ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  | _, _, .weakL _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .weakR _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .contrL _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .contrR _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .permL _ _ _ _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .permR _ _ _ _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .negL φ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      have hd := length_dropHeadSuc_le (extractHerbrand d).instΔ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split φ.isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d.proofLines + 1 ∧ c.instΔ.length ≤ d.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map]; constructor <;> omega
  | _, _, .negR φ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      have hd := length_dropHeadAnt_le (extractHerbrand d).instΓ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split φ.isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d.proofLines + 1 ∧ c.instΔ.length ≤ d.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map]; constructor <;> omega
  | _, _, .conjL φ ψ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      have hd₁ := length_dropHeadAnt_le (dropHeadAnt (extractHerbrand d).instΓ)
      have hd₂ := length_dropHeadAnt_le (extractHerbrand d).instΓ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split (FOForm.conj φ ψ).isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d.proofLines + 1 ∧ c.instΔ.length ≤ d.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map]; constructor <;> omega
  | _, _, .conjR φ ψ d₁ d₂ => by
      obtain ⟨ih₁L, ih₁R⟩ := herbrand_instances_le_proofLines d₁
      obtain ⟨ih₂L, ih₂R⟩ := herbrand_instances_le_proofLines d₂
      have hd₁ := length_dropHeadSuc_le (extractHerbrand d₁).instΔ
      have hd₂ := length_dropHeadSuc_le (extractHerbrand d₂).instΔ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split (FOForm.conj φ ψ).isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d₁.proofLines + d₂.proofLines + 1 ∧
          c.instΔ.length ≤ d₁.proofLines + d₂.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map, List.length_append]; constructor <;> omega
  | _, _, .disjL φ ψ d₁ d₂ => by
      obtain ⟨ih₁L, ih₁R⟩ := herbrand_instances_le_proofLines d₁
      obtain ⟨ih₂L, ih₂R⟩ := herbrand_instances_le_proofLines d₂
      have hd₁ := length_dropHeadAnt_le (extractHerbrand d₁).instΓ
      have hd₂ := length_dropHeadAnt_le (extractHerbrand d₂).instΓ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split (FOForm.disj φ ψ).isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d₁.proofLines + d₂.proofLines + 1 ∧
          c.instΔ.length ≤ d₁.proofLines + d₂.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map, List.length_append]; constructor <;> omega
  | _, _, .disjR φ ψ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      have hd₁ := length_dropHeadSuc_le (dropHeadSuc (extractHerbrand d).instΔ)
      have hd₂ := length_dropHeadSuc_le (extractHerbrand d).instΔ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split (FOForm.disj φ ψ).isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d.proofLines + 1 ∧ c.instΔ.length ≤ d.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map]; constructor <;> omega
  | _, _, .implL φ ψ d₁ d₂ => by
      obtain ⟨ih₁L, ih₁R⟩ := herbrand_instances_le_proofLines d₁
      obtain ⟨ih₂L, ih₂R⟩ := herbrand_instances_le_proofLines d₂
      have hd₁ := length_dropHeadSuc_le (extractHerbrand d₁).instΔ
      have hd₂ := length_dropHeadAnt_le (extractHerbrand d₂).instΓ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split (FOForm.impl φ ψ).isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d₁.proofLines + d₂.proofLines + 1 ∧
          c.instΔ.length ≤ d₁.proofLines + d₂.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map, List.length_append]; constructor <;> omega
  | _, _, .implR φ ψ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      have hd₁ := length_dropHeadAnt_le (extractHerbrand d).instΓ
      have hd₂ := length_dropHeadSuc_le (extractHerbrand d).instΔ
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      refine boolCasesEq_split (FOForm.impl φ ψ).isQF _ _
        (fun c : HerbrandCertificate _ _ =>
          c.instΓ.length ≤ d.proofLines + 1 ∧ c.instΔ.length ≤ d.proofLines + 1)
        (fun _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩
      simp only [List.length_cons, List.length_map]; constructor <;> omega
  | _, _, .allL _ _ _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .allR _ _ _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | _, _, .exL _ _ _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | _, _, .exR _ _ _ d => by
      obtain ⟨ih₁, ih₂⟩ := herbrand_instances_le_proofLines d
      dsimp only [extractHerbrand, FOLKProof.proofLines]
      simp only [List.length_map]; constructor <;> omega
  | _, _, .cut hcut _ _ _ => nomatch hcut

private theorem liftAllLInst_matrix {sig : FOSig} (φ : FOForm sig) (t : FOTerm sig)
    (ht : t.isLC = true) (Γ : List (FOForm sig)) (e : AntecedentInst (φ.inst t :: Γ)) :
    (liftAllLInst φ t ht Γ e).inst.matrix = e.inst.matrix := by
  rcases e with ⟨⟨_ | k, hk⟩, inst⟩ <;> rfl

private theorem liftExRInst_matrix {sig : FOSig} (φ : FOForm sig) (u : FOTerm sig)
    (hu : u.isLC = true) (Δ : List (FOForm sig)) (e : SuccedentInst (φ.inst u :: Δ)) :
    (liftExRInst φ u hu Δ e).inst.matrix = e.inst.matrix := by
  rcases e with ⟨⟨_ | k, hk⟩, inst⟩ <;> rfl

private theorem extractHerbrand_prop_valid {sig : FOSig} (v : FOAtom sig → Bool) :
    ∀ {Γ Δ : List (FOForm sig)} (π : FOLKProof false Γ Δ),
      AllUnivPrenex Γ → AllExPrenex Δ →
      (∀ e ∈ (extractHerbrand π).instΓ, evalPropAtoms v e.inst.matrix = true) →
      (∃ e ∈ (extractHerbrand π).instΔ, evalPropAtoms v e.inst.matrix = true)
  | Γ, Δ, .ax i j heq, hΓ, hΔ, hall => by
      have hqf : (Γ.get i).isQF = true :=
        isQF_of_univ_and_ex (hΓ _ (List.get_mem Γ i)) (heq ▸ hΔ _ (List.get_mem Δ j))
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hv := hall _ List.mem_cons_self
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [HerbrandInst.matrix] at hv ⊢
      rwa [← heq]
  | Γ, _, .botL i hbot, _, _, hall => by
      have hv := hall _ List.mem_cons_self
      have hmat : ((hbot ▸ HerbrandInst.qf .bot rfl : HerbrandInst (Γ.get i))).matrix = .bot := by
        rw [HerbrandInst.matrix_cast]; rfl
      rw [hmat] at hv
      exact Bool.noConfusion hv
  | _, _, .topR j htop, _, _, _ => by
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [HerbrandInst.matrix_cast]
      rfl
  | _, _, .weakL _ d, hΓ, hΔ, hall =>
      extractHerbrand_prop_valid v d (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) hΔ
        (fun e he => by
          have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e) (List.mem_map_of_mem he)
          simpa [reindexAnt] using hm)
  | _, _, .weakR _ d, hΓ, hΔ, hall => by
      obtain ⟨e, he, hv⟩ := extractHerbrand_prop_valid v d hΓ
        (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) hall
      exact ⟨reindexSuc Fin.succ (fun _ => rfl) e, List.mem_map_of_mem he,
        by simpa [reindexSuc] using hv⟩
  | _, _, .contrL φ d, hΓ, hΔ, hall =>
      extractHerbrand_prop_valid v d (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hm
        · exact hΓ _ List.mem_cons_self
        · exact hΓ γ hm) hΔ (fun e he => by
        have hm := hall (reindexAnt (contrIdx φ _) (get_contrIdx φ _) e) (List.mem_map_of_mem he)
        simpa [reindexAnt] using hm)
  | _, _, .contrR φ d, hΓ, hΔ, hall => by
      obtain ⟨e, he, hv⟩ := extractHerbrand_prop_valid v d hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact hΔ _ List.mem_cons_self
        · exact hΔ δ hm) hall
      exact ⟨reindexSuc (contrIdx φ _) (get_contrIdx φ _) e, List.mem_map_of_mem he,
        by simpa [reindexSuc] using hv⟩
  | _, _, .permL Γ₁ φ ψ Γ₂ d, hΓ, hΔ, hall =>
      extractHerbrand_prop_valid v d (fun γ hγ => by
        simp only [List.mem_append, List.mem_cons] at hγ
        apply hΓ γ; simp only [List.mem_append, List.mem_cons]
        rcases hγ with h₁ | rfl | rfl | h₂
        · exact Or.inl h₁
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr h₂))) hΔ (fun e he => by
        have hm := hall (reindexAnt (permSwapIdx Γ₁ φ ψ Γ₂) (get_permSwapIdx Γ₁ φ ψ Γ₂) e)
          (List.mem_map_of_mem he)
        simpa [reindexAnt] using hm)
  | _, _, .permR Δ₁ φ ψ Δ₂ d, hΓ, hΔ, hall => by
      obtain ⟨e, he, hv⟩ := extractHerbrand_prop_valid v d hΓ (fun δ hδ => by
        simp only [List.mem_append, List.mem_cons] at hδ
        apply hΔ δ; simp only [List.mem_append, List.mem_cons]
        rcases hδ with h₁ | rfl | rfl | h₂
        · exact Or.inl h₁
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr h₂))) hall
      exact ⟨reindexSuc (permSwapIdx Δ₁ φ ψ Δ₂) (get_permSwapIdx Δ₁ φ ψ Δ₂) e,
        List.mem_map_of_mem he, by simpa [reindexSuc] using hv⟩
  | _, _, .negL φ d, hΓ, hΔ, hall => by
      have hqf : φ.isQF = true := hΓ (.neg φ) List.mem_cons_self
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hneg : evalPropAtoms v (.neg φ) = true := hall _ List.mem_cons_self
      have hvφ : evalPropAtoms v φ = false := by
        simp only [evalPropAtoms, Bool.not_eq_true'] at hneg; exact hneg
      have hsub := extractHerbrand_prop_valid v d
        (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isExPrenex_of_isQF hqf) (hΔ δ))
        (fun e he => by
          have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e)
            (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
          simpa [reindexAnt] using hm)
      rcases anySuc_dropHeadSuc v hqf _ hsub with ht | htail
      · rw [hvφ] at ht; exact Bool.noConfusion ht
      · exact htail
  | _, _, .negR φ d, hΓ, hΔ, hall => by
      have hqf : φ.isQF = true := hΔ (.neg φ) List.mem_cons_self
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      cases hvφ : evalPropAtoms v φ with
      | false =>
          refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.neg φ) hqf⟩, List.mem_cons_self, ?_⟩
          simp [HerbrandInst.matrix, evalPropAtoms, hvφ]
      | true =>
          have hsub := extractHerbrand_prop_valid v d
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isUnivPrenex_of_isQF hqf) (hΓ γ))
            (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ))
            (allAnt_of_dropHeadAnt v hqf hvφ _ hall)
          obtain ⟨e, he, hv⟩ := hsub
          exact ⟨reindexSuc Fin.succ (fun _ => rfl) e,
            List.mem_cons_of_mem _ (List.mem_map_of_mem he), by simpa [reindexSuc] using hv⟩
  | _, _, .conjL φ ψ d, hΓ, hΔ, hall => by
      have hqf : (FOForm.conj φ ψ).isQF = true := hΓ (.conj φ ψ) List.mem_cons_self
      have hqfBoth : φ.isQF = true ∧ ψ.isQF = true := Bool.and_eq_true _ _ |>.mp hqf
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hconj : evalPropAtoms v (.conj φ ψ) = true := hall _ List.mem_cons_self
      simp only [evalPropAtoms, Bool.and_eq_true] at hconj
      have htail₂ : ∀ e ∈ dropHeadAnt (dropHeadAnt (extractHerbrand d).instΓ),
          evalPropAtoms v e.inst.matrix = true := fun e he => by
        have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
        simpa [reindexAnt] using hm
      have htail₁ := allAnt_of_dropHeadAnt v hqfBoth.2 hconj.2 _ htail₂
      have hfull := allAnt_of_dropHeadAnt v hqfBoth.1 hconj.1 _ htail₁
      exact extractHerbrand_prop_valid v d (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hm
        · exact isUnivPrenex_of_isQF hqfBoth.1
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact isUnivPrenex_of_isQF hqfBoth.2
          · exact hΓ γ (List.mem_cons_of_mem _ hm')) hΔ hfull
  | _, _, .conjR φ ψ d₁ d₂, hΓ, hΔ, hall => by
      have hqf : (FOForm.conj φ ψ).isQF = true := hΔ (.conj φ ψ) List.mem_cons_self
      have hqfBoth : φ.isQF = true ∧ ψ.isQF = true := Bool.and_eq_true _ _ |>.mp hqf
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hΔ' : AllExPrenex _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hs₁ := extractHerbrand_prop_valid v d₁ hΓ
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isExPrenex_of_isQF hqfBoth.1) (hΔ' δ))
        (fun e he => hall e (List.mem_append_left _ he))
      have hs₂ := extractHerbrand_prop_valid v d₂ hΓ
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isExPrenex_of_isQF hqfBoth.2) (hΔ' δ))
        (fun e he => hall e (List.mem_append_right _ he))
      rcases anySuc_dropHeadSuc v hqfBoth.1 _ hs₁ with hφ | ⟨e₁, he₁, hv₁⟩
      · rcases anySuc_dropHeadSuc v hqfBoth.2 _ hs₂ with hψ | ⟨e₂, he₂, hv₂⟩
        · refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.conj φ ψ) hqf⟩, List.mem_cons_self, ?_⟩
          simp [HerbrandInst.matrix, evalPropAtoms, hφ, hψ]
        · exact ⟨reindexSuc Fin.succ (fun _ => rfl) e₂,
            List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ he₂)),
            by simpa [reindexSuc] using hv₂⟩
      · exact ⟨reindexSuc Fin.succ (fun _ => rfl) e₁,
          List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ he₁)),
          by simpa [reindexSuc] using hv₁⟩
  | _, _, .disjL φ ψ d₁ d₂, hΓ, hΔ, hall => by
      have hqf : (FOForm.disj φ ψ).isQF = true := hΓ (.disj φ ψ) List.mem_cons_self
      have hqfBoth : φ.isQF = true ∧ ψ.isQF = true := Bool.and_eq_true _ _ |>.mp hqf
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hΓ' : AllUnivPrenex _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hdisj : evalPropAtoms v (.disj φ ψ) = true := hall _ List.mem_cons_self
      simp only [evalPropAtoms, Bool.or_eq_true] at hdisj
      rcases hdisj with hφ | hψ
      · have htail₁ : ∀ e ∈ dropHeadAnt (extractHerbrand d₁).instΓ,
            evalPropAtoms v e.inst.matrix = true := fun e he => by
          have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e)
            (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ he)))
          simpa [reindexAnt] using hm
        obtain ⟨e, he, hv⟩ := extractHerbrand_prop_valid v d₁
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isUnivPrenex_of_isQF hqfBoth.1) (hΓ' γ))
          hΔ (allAnt_of_dropHeadAnt v hqfBoth.1 hφ _ htail₁)
        exact ⟨e, List.mem_append_left _ he, hv⟩
      · have htail₂ : ∀ e ∈ dropHeadAnt (extractHerbrand d₂).instΓ,
            evalPropAtoms v e.inst.matrix = true := fun e he => by
          have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e)
            (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ he)))
          simpa [reindexAnt] using hm
        obtain ⟨e, he, hv⟩ := extractHerbrand_prop_valid v d₂
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isUnivPrenex_of_isQF hqfBoth.2) (hΓ' γ))
          hΔ (allAnt_of_dropHeadAnt v hqfBoth.2 hψ _ htail₂)
        exact ⟨e, List.mem_append_right _ he, hv⟩
  | _, _, .disjR φ ψ d, hΓ, hΔ, hall => by
      have hqf : (FOForm.disj φ ψ).isQF = true := hΔ (.disj φ ψ) List.mem_cons_self
      have hqfBoth : φ.isQF = true ∧ ψ.isQF = true := Bool.and_eq_true _ _ |>.mp hqf
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hs := extractHerbrand_prop_valid v d hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact isExPrenex_of_isQF hqfBoth.1
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact isExPrenex_of_isQF hqfBoth.2
          · exact hΔ δ (List.mem_cons_of_mem _ hm')) hall
      rcases anySuc_dropHeadSuc v hqfBoth.1 _ hs with hφ | hs₁
      · refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.disj φ ψ) hqf⟩, List.mem_cons_self, ?_⟩
        simp [HerbrandInst.matrix, evalPropAtoms, hφ]
      · rcases anySuc_dropHeadSuc v hqfBoth.2 _ hs₁ with hψ | ⟨e, he, hv⟩
        · refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.disj φ ψ) hqf⟩, List.mem_cons_self, ?_⟩
          simp [HerbrandInst.matrix, evalPropAtoms, hψ]
        · exact ⟨reindexSuc Fin.succ (fun _ => rfl) e,
            List.mem_cons_of_mem _ (List.mem_map_of_mem he), by simpa [reindexSuc] using hv⟩
  | _, _, .implL φ ψ d₁ d₂, hΓ, hΔ, hall => by
      have hqf : (FOForm.impl φ ψ).isQF = true := hΓ (.impl φ ψ) List.mem_cons_self
      have hqfBoth : φ.isQF = true ∧ ψ.isQF = true := Bool.and_eq_true _ _ |>.mp hqf
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      have hΓ' : AllUnivPrenex _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have himp : evalPropAtoms v (.impl φ ψ) = true := hall _ List.mem_cons_self
      have hs₁ := extractHerbrand_prop_valid v d₁ hΓ'
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isExPrenex_of_isQF hqfBoth.1) (hΔ δ))
        (fun e he => by
          have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e)
            (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ he)))
          simpa [reindexAnt] using hm)
      rcases anySuc_dropHeadSuc v hqfBoth.1 _ hs₁ with hφ | ⟨e₁, he₁, hv₁⟩
      · have hψ : evalPropAtoms v ψ = true := by
          simp only [evalPropAtoms, hφ] at himp; exact himp
        have htail₂ : ∀ e ∈ dropHeadAnt (extractHerbrand d₂).instΓ,
            evalPropAtoms v e.inst.matrix = true := fun e he => by
          have hm := hall (reindexAnt Fin.succ (fun _ => rfl) e)
            (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ he)))
          simpa [reindexAnt] using hm
        obtain ⟨e₂, he₂, hv₂⟩ := extractHerbrand_prop_valid v d₂
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isUnivPrenex_of_isQF hqfBoth.2) (hΓ' γ))
          hΔ (allAnt_of_dropHeadAnt v hqfBoth.2 hψ _ htail₂)
        exact ⟨e₂, List.mem_append_right _ he₂, hv₂⟩
      · exact ⟨e₁, List.mem_append_left _ he₁, hv₁⟩
  | _, _, .implR φ ψ d, hΓ, hΔ, hall => by
      have hqf : (FOForm.impl φ ψ).isQF = true := hΔ (.impl φ ψ) List.mem_cons_self
      have hqfBoth : φ.isQF = true ∧ ψ.isQF = true := Bool.and_eq_true _ _ |>.mp hqf
      simp only [extractHerbrand, boolCasesEq_true hqf] at hall ⊢
      cases hvφ : evalPropAtoms v φ with
      | false =>
          refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.impl φ ψ) hqf⟩, List.mem_cons_self, ?_⟩
          simp [HerbrandInst.matrix, evalPropAtoms, hvφ]
      | true =>
          have hs := extractHerbrand_prop_valid v d
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isUnivPrenex_of_isQF hqfBoth.1) (hΓ γ))
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isExPrenex_of_isQF hqfBoth.2)
              (fun m => hΔ δ (List.mem_cons_of_mem _ m)))
            (allAnt_of_dropHeadAnt v hqfBoth.1 hvφ _ hall)
          rcases anySuc_dropHeadSuc v hqfBoth.2 _ hs with hψ | ⟨e, he, hv⟩
          · refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, .qf (.impl φ ψ) hqf⟩, List.mem_cons_self, ?_⟩
            simp [HerbrandInst.matrix, evalPropAtoms, hψ]
          · exact ⟨reindexSuc Fin.succ (fun _ => rfl) e,
              List.mem_cons_of_mem _ (List.mem_map_of_mem he), by simpa [reindexSuc] using hv⟩
  | _, _, .allL φ t ht d, hΓ, hΔ, hall => by
      have hφ : (φ.inst t).isUnivPrenex = true := by
        rw [FOForm.inst, isUnivPrenex_openRec]; exact hΓ (.all φ) List.mem_cons_self
      exact extractHerbrand_prop_valid v d
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))) hΔ
        (fun e he => by
          have hm := hall (liftAllLInst φ t ht _ e) (List.mem_map_of_mem he)
          rwa [liftAllLInst_matrix] at hm)
  | _, _, .allR _ _ _ _ _ _, _, hΔ, _ =>
      Bool.noConfusion (hΔ _ List.mem_cons_self)
  | _, _, .exL _ _ _ _ _ _, hΓ, _, _ =>
      Bool.noConfusion (hΓ _ List.mem_cons_self)
  | _, _, .exR φ u hu d, hΓ, hΔ, hall => by
      have hφ : (φ.inst u).isExPrenex = true := by
        rw [FOForm.inst, isExPrenex_openRec]; exact hΔ (.ex φ) List.mem_cons_self
      obtain ⟨e, he, hv⟩ := extractHerbrand_prop_valid v d hΓ
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hφ)
          (fun m => hΔ δ (List.mem_cons_of_mem _ m))) hall
      refine ⟨liftExRInst φ u hu _ e, List.mem_map_of_mem he, ?_⟩
      rwa [liftExRInst_matrix]
  | _, _, .cut hcut _ _ _, _, _, _ => nomatch hcut

/-- **Theorem 1 — Syntactic Herbrand's Theorem for Cut-Free `LK`
(`cutFreeLK_extracts_herbrand_disjunction`, `100%` `[propext, Quot.sound]`):**
Given any cut-free derivation `π : FOLKProof false Γ Δ` where `Γ` consists of prenex-universal
formulas `∀ x⃗, θ_i(x⃗)` and `Δ` consists of prenex-existential formulas `∃ y⃗, ψ_j(y⃗)`, the
constructively extracted `c := extractHerbrand π` satisfies:
1. `c.implication` is quantifier-free (`c.implication.isQF = true`);
2. `c.instΓ.length ≤ π.proofLines` and `c.instΔ.length ≤ π.proofLines` (with `π.proofLines ≤ π.proofSize`),
   and `(herbrandTerms π).length ≤ π.proofLines`;
3. `c.implication` (`(⋀_{(i, t⃗) ∈ instΓ} θ_i(t⃗)) → (⋁_{(j, u⃗) ∈ instΔ} ψ_j(u⃗))`) is a
   **truth-table propositional tautology** (`isPropTautology c.implication`);
4. `c.implication` holds in **every** first-order Tarski structure `M : FOStruct sig` and
   valuation `ρ : Nat → M.Dom` (`satFOForm M ρ c.implication`);
5. Consequently, `(∀ γ ∈ Γ, satFOForm M ρ γ) → (∃ δ ∈ Δ, satFOForm M ρ δ)` holds in every
   Tarski structure `M` without `Classical.choice`. -/
theorem cutFreeLK_extracts_herbrand_disjunction {sig : FOSig} {Γ Δ : List (FOForm sig)}
    (π : FOLKProof false Γ Δ) (hΓ : AllUnivPrenex Γ) (hΔ : AllExPrenex Δ) :
    let c := extractHerbrand π
    c.implication.isQF = true ∧
    c.instΓ.length ≤ π.proofLines ∧
    c.instΔ.length ≤ π.proofLines ∧
    (herbrandTerms π).length ≤ π.proofLines ∧
    π.proofLines ≤ π.proofSize ∧
    isPropTautology c.implication ∧
    (∀ (M : FOStruct sig) (ρ : Nat → M.Dom), satFOForm M ρ c.implication) ∧
    (∀ (M : FOStruct sig) (ρ : Nat → M.Dom),
      (∀ γ ∈ Γ, satFOForm M ρ γ) → (∃ δ ∈ Δ, satFOForm M ρ δ)) := by
  dsimp only
  let c := extractHerbrand π
  have hqf : c.implication.isQF = true := c.implication_isQF
  obtain ⟨hlenL, hlenR⟩ := herbrand_instances_le_proofLines π
  have htaut : isPropTautology c.implication := by
    intro v
    simp only [HerbrandCertificate.implication, HerbrandCertificate.antecedentConj,
      HerbrandCertificate.succedentDisj, evalPropAtoms]
    cases hv : evalPropAtoms v (bigConj (c.instΓ.map (fun e => e.inst.matrix))) with
    | false => rfl
    | true =>
        simp only [Bool.not_true, Bool.false_or]
        rw [evalPropAtoms_bigConj] at hv
        rw [evalPropAtoms_bigDisj]
        obtain ⟨e, he, hve⟩ := extractHerbrand_prop_valid v π hΓ hΔ
          (fun e he => hv e.inst.matrix (List.mem_map_of_mem he))
        exact ⟨e.inst.matrix, List.mem_map_of_mem he, hve⟩
  have hMod : ∀ (M : FOStruct sig) (ρ : Nat → M.Dom), satFOForm M ρ c.implication :=
    fun M ρ => satFOForm_of_isPropTautology hqf htaut M ρ
  have hSeq : ∀ (M : FOStruct sig) (ρ : Nat → M.Dom),
      (∀ γ ∈ Γ, satFOForm M ρ γ) → (∃ δ ∈ Δ, satFOForm M ρ δ) := by
    intro M ρ hSatΓ
    have himp := hMod M ρ
    have hant : satFOForm M ρ c.antecedentConj := by
      rw [HerbrandCertificate.antecedentConj, satFOForm_bigConj]
      intro θ hθ
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hθ
      exact e.inst.sat_matrix_of_univ M ρ (hΓ _ (List.get_mem Γ e.idx))
        (hSatΓ _ (List.get_mem Γ e.idx))
    have hdisj : satFOForm M ρ c.succedentDisj := himp hant
    rw [HerbrandCertificate.succedentDisj, satFOForm_bigDisj] at hdisj
    obtain ⟨ψ, hψ, hsatψ⟩ := hdisj
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hψ
    exact ⟨Δ.get e.idx, List.get_mem Δ e.idx,
      e.inst.sat_ex_of_matrix M ρ (hΔ _ (List.get_mem Δ e.idx)) hsatψ⟩
  exact ⟨hqf, hlenL, hlenR, herbrandTerms_length_le_proofLines π,
    π.proofLines_le_proofSize, htaut, hMod, hSeq⟩

/-! ### Non-Vacuity Demonstration: Classical Two-Witness Herbrand Disjunction -/

/-- Function symbols for the classical two-witness Herbrand example (`c`, `f`, `g`). -/
inductive TwoWitnessFunc : Type
  | constC : TwoWitnessFunc
  | funcF : TwoWitnessFunc
  | funcG : TwoWitnessFunc
  deriving DecidableEq

/-- Relation symbols for the classical two-witness Herbrand example (`P`, `Q`). -/
inductive TwoWitnessRel : Type
  | predP : TwoWitnessRel
  | predQ : TwoWitnessRel
  deriving DecidableEq

/-- Signature `{c, f, g; P, Q}` for the classical two-witness Herbrand disjunction example. -/
def twoWitnessSig : FOSig where
  Func := TwoWitnessFunc
  Rel := TwoWitnessRel
  funcArity
    | .constC => 0
    | .funcF | .funcG => 1
  relArity _ := 1
  decEqFunc := inferInstance
  decEqRel := inferInstance

/-- Concrete non-vacuous demonstration of `cutFreeLK_extracts_herbrand_disjunction` on
`∀x (P(x) → Q(f(x))), ∀x (¬P(x) → Q(g(x))) ⊢ ∃y Q(y)`: no single term uniformly witnesses
`∃y Q(y)` across all structures, whereas cut-free `LK` constructively extracts a 2-disjunct
propositional tautology over the witness terms `f(c)` and `g(c)`. -/
theorem concrete_herbrand_two_witness_example :
    let cTerm : FOTerm twoWitnessSig := .func .constC []
    let fcTerm : FOTerm twoWitnessSig := .func .funcF [cTerm]
    let gcTerm : FOTerm twoWitnessSig := .func .funcG [cTerm]
    let axPos : FOForm twoWitnessSig :=
      .all (.impl (.rel TwoWitnessRel.predP [.bvar 0])
        (.rel TwoWitnessRel.predQ [.func TwoWitnessFunc.funcF [.bvar 0]]))
    let axNeg : FOForm twoWitnessSig :=
      .all (.impl (.neg (.rel TwoWitnessRel.predP [.bvar 0]))
        (.rel TwoWitnessRel.predQ [.func TwoWitnessFunc.funcG [.bvar 0]]))
    let goalEx : FOForm twoWitnessSig := .ex (.rel TwoWitnessRel.predQ [.bvar 0])
    ∃ π : FOLKProof false [axPos, axNeg] [goalEx],
      herbrandTerms π = [cTerm, cTerm, gcTerm, fcTerm] ∧
      (extractHerbrand π).instΔ.length = 2 ∧
      isPropTautology (extractHerbrand π).implication := by
  dsimp only
  let cTerm : FOTerm twoWitnessSig := .func TwoWitnessFunc.constC []
  let fcTerm : FOTerm twoWitnessSig := .func TwoWitnessFunc.funcF [cTerm]
  let gcTerm : FOTerm twoWitnessSig := .func TwoWitnessFunc.funcG [cTerm]
  let pc : FOForm twoWitnessSig := .rel TwoWitnessRel.predP [cTerm]
  let qfc : FOForm twoWitnessSig := .rel TwoWitnessRel.predQ [fcTerm]
  let qgc : FOForm twoWitnessSig := .rel TwoWitnessRel.predQ [gcTerm]
  let qBody : FOForm twoWitnessSig := .rel TwoWitnessRel.predQ [.bvar 0]
  let axPosBody : FOForm twoWitnessSig :=
    .impl (.rel TwoWitnessRel.predP [.bvar 0])
      (.rel TwoWitnessRel.predQ [.func TwoWitnessFunc.funcF [.bvar 0]])
  let axNegBody : FOForm twoWitnessSig :=
    .impl (.neg (.rel TwoWitnessRel.predP [.bvar 0]))
      (.rel TwoWitnessRel.predQ [.func TwoWitnessFunc.funcG [.bvar 0]])
  let axPos : FOForm twoWitnessSig := .all axPosBody
  let axNeg : FOForm twoWitnessSig := .all axNegBody
  let goalEx : FOForm twoWitnessSig := .ex qBody
  let dQfc : FOLKProof false [qfc, axNeg] [goalEx] :=
    .exR qBody fcTerm rfl (.ax ⟨0, by decide⟩ ⟨0, by decide⟩ rfl)
  let dQgc : FOLKProof false [qgc] [pc, goalEx] :=
    .permR [] goalEx pc [] (.exR qBody gcTerm rfl (.ax ⟨0, by decide⟩ ⟨0, by decide⟩ rfl))
  let dNeedPc : FOLKProof false [axNeg] [pc, goalEx] :=
    .allL axNegBody cTerm rfl
      (.implL (.neg pc) qgc (.negR pc (.ax ⟨0, by decide⟩ ⟨0, by decide⟩ rfl)) dQgc)
  let π : FOLKProof false [axPos, axNeg] [goalEx] :=
    .allL axPosBody cTerm rfl (.implL pc qfc dNeedPc dQfc)
  have hΓ : AllUnivPrenex [axPos, axNeg] := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | hm
    · rfl
    · rw [List.mem_singleton.mp hm]; rfl
  have hΔ : AllExPrenex [goalEx] := fun δ hδ => by
    rw [List.mem_singleton.mp hδ]; rfl
  exact ⟨π, rfl, by decide, (cutFreeLK_extracts_herbrand_disjunction π hΓ hΔ).2.2.2.2.2.1⟩

end PNP.HerbrandAndCutFreeLKCore
