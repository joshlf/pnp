/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussMintsLocalSearchDPAlgorithm
import PNP.ClassicalFregeCore

/-!
# The Buss–Mints Feasible Existential Property and the Classical Contrast

This module extends the feasible disjunction property of `PNP.BussMintsLocalSearchDPAlgorithm` to
a first-order intuitionistic Hilbert calculus with function symbols, following the slash-based
method of Buss and Mints (*The Complexity of the Disjunction and Existential Properties in
Intuitionistic Logic*, *Ann. Pure Appl. Logic* 99(1–3):93–104, 1999,
`doi:10.1016/S0168-0072(99)00002-0`), and records the contrast with classical Frege.

## The first-order calculus

Terms are built from bound variables (de Bruijn indices), free variables, constants, and binary
function applications; atoms are binary relation symbols applied to terms. The calculus
`FOProof Γ φ` consists of the nine propositional schemas, the quantifier axioms
`∀x A → A(t)` and `A(t) → ∃x A`, and modus ponens. A derivation declares the finite list of terms
`terms` used to instantiate quantifier axioms; this list is the term universe of the derivation.
The calculus has no generalization rule, so derivations are Herbrand-style reasoning from
quantified hypotheses: universal Harrop theories (for example equality axioms and Horn clauses
with function symbols) together with instantiation and existential introduction.

## The witnessing algorithm

The saturation engine of `PNP.BussMintsLocalSearchDPAlgorithm` is instantiated with the
first-order signature `foSig terms`. The slash `FSlash` treats `∀x A` as slashed when derived and
`∃x A` as slashed when derived and either `⊥` or some instance `A(t)` with `t` among the declared
terms is derived. For a derivation all of whose universally quantified subformulas have Harrop
bodies (`UnivHarrop`), from Harrop hypotheses, every line is slashed at the saturation fixed point.

## Main Results

- `bussMints_fep_witness`: from a derivation of `∃x A` one computes a term `t` drawn from the
  declared terms (or a default constant when the term list is empty, in which case the
  hypotheses are inconsistent) and a derivation of `A(t)` with at most
  `lines + |Γ| + 3 * size + 2` lines, using the same term list.
- `bussMints_fo_fdp`: the first-order feasible disjunction property.
- `eqAxioms_harrop`: the equality axioms with function-symbol congruence are universal Harrop
  formulas, so both results apply over equational Harrop theories.
- `classicalFrege_fails_dp`, `no_classical_disjunction_selector`, and
  `intuitionistic_vs_classical_disjunction_contrast`: classical Frege proves `p ∨ ¬p` in one line
  although neither disjunct is provable, so no disjunct selector exists for classical Frege,
  whereas `IPC-Frege` has the polynomial selector `bussMintsProof` and does not prove `p ∨ ¬p`.

## Scope

The witnessing bounds count lines and saturation rounds (a combinatorial cost model); they are not
machine-level running-time theorems. The calculus omits the generalization and existential
elimination rules; extending the method to those rules requires instantiating derived lines by
substitutions over the term universe, which is not formalized here.
-/

namespace PNP.BussMintsExistentialPropertyAndPLS

open PNP.IntuitionisticFrege PNP.IntuitionisticSequentLJ PNP.BussMintsLocalSearchDPAlgorithm

/-! ## Section 1: First-Order Terms and Formulas -/

/-- First-order terms: de Bruijn bound variables, free variables, constants, and binary function
applications. -/
inductive FTerm where
  | bvar (i : Nat)
  | fvar (x : Nat)
  | const (c : Nat)
  | app (f : Nat) (t u : FTerm)
  deriving DecidableEq, Repr

/-- Symbol size of a term. -/
def FTerm.size : FTerm → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .const _ => 1
  | .app _ t u => 1 + t.size + u.size

/-- Replace the bound variable with index `k` by the term `s`. -/
def FTerm.instAt (k : Nat) (s : FTerm) : FTerm → FTerm
  | .bvar i => if i = k then s else .bvar i
  | .fvar x => .fvar x
  | .const c => .const c
  | .app f t u => .app f (FTerm.instAt k s t) (FTerm.instAt k s u)

/-- First-order formulas over binary relation symbols with `⊥`, `→`, `∧`, `∨`, `∀`, `∃`. -/
inductive FForm where
  | rel (r : Nat) (t u : FTerm)
  | bot
  | imp (A B : FForm)
  | conj (A B : FForm)
  | disj (A B : FForm)
  | all (A : FForm)
  | ex (A : FForm)
  deriving DecidableEq, Repr

namespace FForm

/-- Symbol size of a formula. -/
def size : FForm → Nat
  | .rel _ t u => 1 + t.size + u.size
  | .bot => 1
  | .imp A B => 1 + A.size + B.size
  | .conj A B => 1 + A.size + B.size
  | .disj A B => 1 + A.size + B.size
  | .all A => 1 + A.size
  | .ex A => 1 + A.size

/-- Every formula has positive size. -/
theorem size_pos (φ : FForm) : 1 ≤ φ.size := by
  cases φ <;> simp [size] <;> omega

/-- Replace the bound variable with index `k` (shifted under binders) by the term `s`. -/
def instAt (k : Nat) (s : FTerm) : FForm → FForm
  | .rel r t u => .rel r (FTerm.instAt k s t) (FTerm.instAt k s u)
  | .bot => .bot
  | .imp A B => .imp (A.instAt k s) (B.instAt k s)
  | .conj A B => .conj (A.instAt k s) (B.instAt k s)
  | .disj A B => .disj (A.instAt k s) (B.instAt k s)
  | .all A => .all (A.instAt (k + 1) s)
  | .ex A => .ex (A.instAt (k + 1) s)

/-- Instantiate the outermost bound variable of a quantifier body `A` by `t`, giving `A(t)`. -/
def inst (A : FForm) (t : FTerm) : FForm :=
  A.instAt 0 t

/-- Total symbol size of a list of formulas. -/
def listSize (L : List FForm) : Nat :=
  (L.map size).sum

end FForm

/-! ## Section 2: The First-Order Hilbert Calculus -/

/-- Axiom schemas of the first-order calculus: the nine propositional schemas of `IPCAxiom`
over `FForm`, universal instantiation, and existential introduction. -/
inductive FAxiom where
  | k (α β : FForm)
  | s (α β γ : FForm)
  | conjI (α β : FForm)
  | conjEL (α β : FForm)
  | conjER (α β : FForm)
  | disjIL (α β : FForm)
  | disjIR (α β : FForm)
  | disjE (α β γ : FForm)
  | efq (α : FForm)
  | allE (A : FForm) (t : FTerm)
  | exI (A : FForm) (t : FTerm)
  deriving DecidableEq, Repr

/-- Formula denoted by an `FAxiom`. -/
def FAxiom.formula : FAxiom → FForm
  | .k α β => .imp α (.imp β α)
  | .s α β γ => .imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))
  | .conjI α β => .imp α (.imp β (.conj α β))
  | .conjEL α β => .imp (.conj α β) α
  | .conjER α β => .imp (.conj α β) β
  | .disjIL α β => .imp α (.disj α β)
  | .disjIR α β => .imp β (.disj α β)
  | .disjE α β γ => .imp (.imp α γ) (.imp (.imp β γ) (.imp (.disj α β) γ))
  | .efq α => .imp .bot α
  | .allE A t => .imp (.all A) (A.inst t)
  | .exI A t => .imp (A.inst t) (.ex A)

/-- The instantiation term of a quantifier axiom. -/
def FAxiom.term? : FAxiom → Option FTerm
  | .allE _ t => some t
  | .exI _ t => some t
  | _ => none

/-- An axiom uses only instantiation terms from `T`. -/
def FAxiom.TermsIn (T : List FTerm) (a : FAxiom) : Prop :=
  ∀ t, a.term? = some t → t ∈ T

/-- Candidate axioms whose formula could equal `φ`, with instantiation terms drawn from `T`. -/
def candFAx (T : List FTerm) : FForm → List FAxiom
  | .imp α β =>
      (match β with
        | .imp b _ => [FAxiom.k α b, FAxiom.conjI α b]
        | _ => []) ++
      (match α with
        | .imp a (.imp b c) => [FAxiom.s a b c]
        | _ => []) ++
      (match α with
        | .conj a b => [FAxiom.conjEL a b, FAxiom.conjER a b]
        | _ => []) ++
      (match β with
        | .disj a b => [FAxiom.disjIL α b, FAxiom.disjIR a α]
        | _ => []) ++
      (match α, β with
        | .imp a c, .imp (.imp b _) _ => [FAxiom.disjE a b c]
        | _, _ => []) ++
      (match α with
        | .bot => [FAxiom.efq β]
        | _ => []) ++
      (match α with
        | .all A => T.map (FAxiom.allE A)
        | _ => []) ++
      (match β with
        | .ex A => T.map (FAxiom.exI A)
        | _ => [])
  | _ => []

/-- Every axiom with terms in `T` is among the candidates read off from its formula. -/
theorem mem_candFAx {T : List FTerm} (a : FAxiom) (ha : a.TermsIn T) : a ∈ candFAx T a.formula := by
  cases a with
  | allE A t =>
      have ht : t ∈ T := ha t rfl
      simp [candFAx, FAxiom.formula, ht]
  | exI A t =>
      have ht : t ∈ T := ha t rfl
      simp [candFAx, FAxiom.formula, ht]
  | _ => simp [candFAx, FAxiom.formula]

/-- Every candidate uses only terms from `T`. -/
theorem candFAx_termsIn {T : List FTerm} {φ : FForm} {a : FAxiom} (h : a ∈ candFAx T φ) :
    a.TermsIn T := by
  intro t ht
  cases φ with
  | imp α β =>
      simp only [candFAx, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
      all_goals (split at h <;> simp at h)
      all_goals first
        | (obtain ⟨t', ht', rfl⟩ := h
           simp only [FAxiom.term?, Option.some.injEq] at ht
           exact ht ▸ ht')
        | (rcases h with rfl | rfl <;> simp [FAxiom.term?] at ht)
  | _ => simp [candFAx] at h

/-- Decidable recognizer of axiom instances with terms in `T`. -/
def matchFAx (T : List FTerm) (φ : FForm) : Option FAxiom :=
  (candFAx T φ).find? (fun a => decide (a.formula = φ))

/-- The first-order Hilbert signature with term universe `T`. -/
def foSig (T : List FTerm) : HilbertSig FForm :=
  ⟨FForm.imp, fun φ => (matchFAx T φ).isSome⟩

/-- The implication constructor of `foSig T` is `FForm.imp`. -/
@[simp] theorem foSig_imp (T : List FTerm) : (foSig T).imp = FForm.imp := rfl

/-- Axiom instances of `foSig T` are exactly the formulas of axioms with terms in `T`. -/
theorem foSig_isAx_iff (T : List FTerm) (φ : FForm) :
    (foSig T).isAx φ = true ↔ ∃ a : FAxiom, a.TermsIn T ∧ a.formula = φ := by
  constructor
  · intro h
    change (matchFAx T φ).isSome = true at h
    cases hm : matchFAx T φ with
    | none => rw [hm] at h; cases h
    | some a =>
        have hp := List.find?_some hm
        exact ⟨a, candFAx_termsIn (List.mem_of_find?_eq_some hm), of_decide_eq_true hp⟩
  · rintro ⟨a, ha, rfl⟩
    exact List.find?_isSome.2 ⟨a, mem_candFAx a ha, decide_eq_true rfl⟩

/-- A first-order derivation of `φ` from `Γ`: a declared term universe and a valid list of lines
containing `φ`. -/
structure FOProof (Γ : List FForm) (φ : FForm) where
  -- Instantiation terms available to quantifier axioms.
  terms : List FTerm
  -- The lines of the derivation.
  lines : List FForm
  -- Every line is justified.
  valid : (foSig terms).Valid Γ lines
  -- The conclusion occurs among the lines.
  mem : φ ∈ lines

/-- Total symbol size of a first-order derivation (lines and declared terms). -/
def FOProof.symbolSize {Γ : List FForm} {φ : FForm} (π : FOProof Γ φ) : Nat :=
  FForm.listSize π.lines + (π.terms.map FTerm.size).sum

/-! ## Section 3: Harrop Formulas and the First-Order Slash -/

/-- First-order Harrop formulas: no strictly positive disjunction or existential quantifier. -/
def IsHarropF : FForm → Bool
  | .rel _ _ _ => true
  | .bot => true
  | .imp _ B => IsHarropF B
  | .conj A B => IsHarropF A && IsHarropF B
  | .disj _ _ => false
  | .all A => IsHarropF A
  | .ex _ => false

/-- Every universally quantified subformula has a Harrop body. -/
def UnivHarrop : FForm → Bool
  | .rel _ _ _ => true
  | .bot => true
  | .imp A B => UnivHarrop A && UnivHarrop B
  | .conj A B => UnivHarrop A && UnivHarrop B
  | .disj A B => UnivHarrop A && UnivHarrop B
  | .all A => IsHarropF A && UnivHarrop A
  | .ex A => UnivHarrop A

/-- Instantiation preserves the Harrop property. -/
theorem isHarropF_instAt : ∀ (A : FForm) (k : Nat) (s : FTerm),
    IsHarropF (A.instAt k s) = IsHarropF A
  | .rel _ _ _, _, _ => rfl
  | .bot, _, _ => rfl
  | .imp _ B, k, s => isHarropF_instAt B k s
  | .conj A B, k, s => by
      simp only [FForm.instAt, IsHarropF, isHarropF_instAt A k s, isHarropF_instAt B k s]
  | .disj _ _, _, _ => rfl
  | .all A, k, s => isHarropF_instAt A (k + 1) s
  | .ex _, _, _ => rfl

/-- The first-order slash relative to a provability predicate `P` and a term universe `T`. -/
def FSlash (P : FForm → Prop) (T : List FTerm) : FForm → Prop
  | .rel r t u => P (.rel r t u)
  | .bot => P .bot
  | .imp A B => P (.imp A B) ∧ (FSlash P T A → FSlash P T B)
  | .conj A B => FSlash P T A ∧ FSlash P T B
  | .disj A B => FSlash P T A ∨ FSlash P T B
  | .all A => P (.all A)
  | .ex A => P (.ex A) ∧ (P .bot ∨ ∃ t ∈ T, P (A.inst t))

/-- Closure conditions on `P` over a region `F` (closed under propositional immediate
subformulas) and a term universe `T` that suffice for the soundness of `FSlash P T`. -/
structure FSlashClosed (P F : FForm → Prop) (T : List FTerm) : Prop where
  -- Closure of `F` under immediate subformulas of implications.
  subImp : ∀ {A B : FForm}, F (.imp A B) → F A ∧ F B
  -- Closure of `F` under immediate subformulas of conjunctions.
  subConj : ∀ {A B : FForm}, F (.conj A B) → F A ∧ F B
  -- Closure of `F` under immediate subformulas of disjunctions.
  subDisj : ∀ {A B : FForm}, F (.disj A B) → F A ∧ F B
  -- Closure under modus ponens.
  mp : ∀ {X Y : FForm}, F Y → F X → P X → P (.imp X Y) → P Y
  -- Closure under one-premise axiom applications.
  ax1 : ∀ {X Y : FForm} (a : FAxiom), a.TermsIn T → F Y → F X → P X → a.formula = .imp X Y → P Y
  -- Closure under two-premise axiom applications.
  ax2 : ∀ {X X' Y : FForm} (a : FAxiom), a.TermsIn T → F Y → F X → F X' → P X → P X' →
    a.formula = .imp X (.imp X' Y) → P Y

/-- Propositional axioms use no instantiation terms. -/
theorem termsIn_of_none {T : List FTerm} {a : FAxiom} (h : a.term? = none) : a.TermsIn T := by
  intro t ht; rw [h] at ht; cases ht

namespace FSlashClosed

variable {P F : FForm → Prop} {T : List FTerm} (hc : FSlashClosed P F T)
include hc

/-- Slashed formulas in `F` are `P`-provable. -/
theorem slash_to_P : ∀ X : FForm, F X → FSlash P T X → P X
  | .rel _ _ _, _, h => h
  | .bot, _, h => h
  | .imp _ _, _, h => h.1
  | .conj A B, hF, h =>
      hc.ax2 (.conjI A B) (termsIn_of_none rfl) hF (hc.subConj hF).1 (hc.subConj hF).2
        (slash_to_P A (hc.subConj hF).1 h.1) (slash_to_P B (hc.subConj hF).2 h.2) rfl
  | .disj A B, hF, h => by
      rcases h with h | h
      · exact hc.ax1 (.disjIL A B) (termsIn_of_none rfl) hF (hc.subDisj hF).1
          (slash_to_P A (hc.subDisj hF).1 h) rfl
      · exact hc.ax1 (.disjIR A B) (termsIn_of_none rfl) hF (hc.subDisj hF).2
          (slash_to_P B (hc.subDisj hF).2 h) rfl
  | .all _, _, h => h
  | .ex _, _, h => h.1

/-- If `⊥ ∈ F` is `P`-provable then every formula of `F` is slashed. -/
theorem slash_of_bot (hFb : F .bot) (hb : P .bot) : ∀ X : FForm, F X → FSlash P T X
  | .rel r t u, hF => hc.ax1 (.efq (.rel r t u)) (termsIn_of_none rfl) hF hFb hb rfl
  | .bot, _ => hb
  | .imp A B, hF =>
      ⟨hc.ax1 (.efq (.imp A B)) (termsIn_of_none rfl) hF hFb hb rfl,
        fun _ => slash_of_bot hFb hb B (hc.subImp hF).2⟩
  | .conj A B, hF =>
      ⟨slash_of_bot hFb hb A (hc.subConj hF).1, slash_of_bot hFb hb B (hc.subConj hF).2⟩
  | .disj A _, hF => Or.inl (slash_of_bot hFb hb A (hc.subDisj hF).1)
  | .all A, hF => hc.ax1 (.efq (.all A)) (termsIn_of_none rfl) hF hFb hb rfl
  | .ex A, hF => ⟨hc.ax1 (.efq (.ex A)) (termsIn_of_none rfl) hF hFb hb rfl, Or.inl hb⟩

/-- **Harrop lemma**: a `P`-provable Harrop formula of `F` is slashed. -/
theorem slash_harrop : ∀ H : FForm, IsHarropF H = true → F H → P H → FSlash P T H
  | .rel _ _ _, _, _, h => h
  | .bot, _, _, h => h
  | .imp A B, hH, hF, h =>
      ⟨h, fun hA => slash_harrop B hH (hc.subImp hF).2
        (hc.mp (hc.subImp hF).2 (hc.subImp hF).1 (hc.slash_to_P A (hc.subImp hF).1 hA) h)⟩
  | .conj A B, hH, hF, h => by
      simp only [IsHarropF, Bool.and_eq_true] at hH
      exact ⟨slash_harrop A hH.1 (hc.subConj hF).1
          (hc.ax1 (.conjEL A B) (termsIn_of_none rfl) (hc.subConj hF).1 hF h rfl),
        slash_harrop B hH.2 (hc.subConj hF).2
          (hc.ax1 (.conjER A B) (termsIn_of_none rfl) (hc.subConj hF).2 hF h rfl)⟩
  | .disj _ _, hH, _, _ => by simp [IsHarropF] at hH
  | .all _, _, _, h => h
  | .ex _, hH, _, _ => by simp [IsHarropF] at hH

/-- Every `P`-provable axiom instance of `F` with terms in `T` and universally Harrop formula is
slashed. -/
theorem slash_axiom (a : FAxiom) (hT : a.TermsIn T) (hF : F a.formula) (hP : P a.formula)
    (hU : UnivHarrop a.formula = true) : FSlash P T a.formula := by
  cases a with
  | k α β =>
      have h1 := hc.subImp hF
      exact ⟨hP, fun hα => ⟨hc.ax1 (.k α β) hT h1.2 h1.1 (hc.slash_to_P α h1.1 hα) rfl,
        fun _ => hα⟩⟩
  | s α β γ =>
      have h1 := hc.subImp hF
      have h2 := hc.subImp h1.2
      refine ⟨hP, fun S1 => ⟨hc.ax1 (.s α β γ) hT h1.2 h1.1 S1.1 rfl, fun S2 => ?_⟩⟩
      exact ⟨hc.ax2 (.s α β γ) hT h2.2 h1.1 h2.1 S1.1 S2.1 rfl, fun hα => (S1.2 hα).2 (S2.2 hα)⟩
  | conjI α β =>
      have h1 := hc.subImp hF
      exact ⟨hP, fun hα => ⟨hc.ax1 (.conjI α β) hT h1.2 h1.1 (hc.slash_to_P α h1.1 hα) rfl,
        fun hβ => ⟨hα, hβ⟩⟩⟩
  | conjEL α β => exact ⟨hP, fun h => h.1⟩
  | conjER α β => exact ⟨hP, fun h => h.2⟩
  | disjIL α β => exact ⟨hP, fun h => Or.inl h⟩
  | disjIR α β => exact ⟨hP, fun h => Or.inr h⟩
  | disjE α β γ =>
      have h1 := hc.subImp hF
      have h2 := hc.subImp h1.2
      refine ⟨hP, fun S1 => ⟨hc.ax1 (.disjE α β γ) hT h1.2 h1.1 S1.1 rfl, fun S2 =>
        ⟨hc.ax2 (.disjE α β γ) hT h2.2 h1.1 h2.1 S1.1 S2.1 rfl, fun hd => ?_⟩⟩⟩
      rcases hd with hα | hβ
      · exact S1.2 hα
      · exact S2.2 hβ
  | efq α =>
      have h1 := hc.subImp hF
      exact ⟨hP, fun hb => hc.slash_of_bot h1.1 hb α h1.2⟩
  | allE A t =>
      have h1 := hc.subImp hF
      have hHarrop : IsHarropF (A.inst t) = true := by
        simp only [FAxiom.formula, UnivHarrop, Bool.and_eq_true] at hU
        rw [FForm.inst, isHarropF_instAt]
        exact hU.1.1
      refine ⟨hP, fun hall => ?_⟩
      exact hc.slash_harrop _ hHarrop h1.2 (hc.ax1 (.allE A t) hT h1.2 h1.1 hall rfl)
  | exI A t =>
      have h1 := hc.subImp hF
      refine ⟨hP, fun hAt => ?_⟩
      have hPA := hc.slash_to_P _ h1.1 hAt
      exact ⟨hc.ax1 (.exI A t) hT h1.2 h1.1 hPA rfl, Or.inr ⟨t, hT t rfl, hPA⟩⟩

end FSlashClosed

/-- Induction over a valid derivation of a generic Hilbert calculus whose lines lie in `U`. -/
theorem linesOK_induct_within' {α : Type} [DecidableEq α] (H : HilbertSig α) {Γ : List α}
    (U : List α) (Q : α → Prop)
    (step : ∀ (prev : List α) (φ : α), (∀ x ∈ prev, x ∈ U) → φ ∈ U →
      (∀ x ∈ prev, Q x) → H.lineOK Γ prev φ = true → Q φ) :
    ∀ (L prev : List α), H.linesOK Γ prev L = true → (∀ x ∈ prev ++ L, x ∈ U) →
      (∀ x ∈ prev, Q x) → ∀ x ∈ prev ++ L, Q x
  | [], prev, _, _, hprev => by simpa using hprev
  | φ :: L, prev, h, hU, hprev => by
      rw [HilbertSig.linesOK, Bool.and_eq_true] at h
      have hφ : Q φ := step prev φ (fun x hx => hU x (List.mem_append_left _ hx))
        (hU φ (by simp)) hprev h.1
      have hall := linesOK_induct_within' H U Q step L (prev ++ [φ]) h.2
        (fun x hx => hU x (by simpa using hx)) (by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hprev x hx
          · rw [List.mem_singleton.1 hx]; exact hφ)
      intro x hx
      exact hall x (by simpa using hx)

/-- **First-order slash soundness for valid lines.** -/
theorem fslash_sound_lines {P F : FForm → Prop} {T : List FTerm} (hc : FSlashClosed P F T)
    {Γ L : List FForm} (hv : (foSig T).Valid Γ L) (hP : ∀ x ∈ L, P x) (hF : ∀ x ∈ L, F x)
    (hU : ∀ x ∈ L, UnivHarrop x = true) (hΓ : ∀ γ ∈ Γ, FSlash P T γ) :
    ∀ x ∈ L, FSlash P T x := by
  have := linesOK_induct_within' (foSig T) L (FSlash P T) (fun prev φ _ hφU hprev hok => by
    rcases ((foSig T).lineOK_iff Γ prev φ).1 hok with h | h | ⟨ψ, h₁, h₂⟩
    · exact hΓ φ h
    · obtain ⟨a, ha, rfl⟩ := (foSig_isAx_iff T _).1 h
      exact hc.slash_axiom a ha (hF _ hφU) (hP _ hφU) (hU _ hφU)
    · exact (hprev _ h₂).2 (hprev ψ h₁)) L [] hv (by simp)
    (fun _ h => absurd h List.not_mem_nil)
  intro x hx
  exact this x (by simpa using hx)

/-! ## Section 4: Propositional Regions and Saturation -/

/-- Propositional subformula occurrences: quantified formulas and atoms are leaves. -/
def fsubformulas : FForm → List FForm
  | .imp A B => .imp A B :: (fsubformulas A ++ fsubformulas B)
  | .conj A B => .conj A B :: (fsubformulas A ++ fsubformulas B)
  | .disj A B => .disj A B :: (fsubformulas A ++ fsubformulas B)
  | .rel r t u => [.rel r t u]
  | .bot => [.bot]
  | .all A => [.all A]
  | .ex A => [.ex A]

/-- The number of propositional subformula occurrences is at most the symbol size. -/
theorem fsubformulas_length : ∀ φ : FForm, (fsubformulas φ).length ≤ φ.size
  | .imp A B => by
      have := fsubformulas_length A; have := fsubformulas_length B
      simp [fsubformulas, FForm.size]; omega
  | .conj A B => by
      have := fsubformulas_length A; have := fsubformulas_length B
      simp [fsubformulas, FForm.size]; omega
  | .disj A B => by
      have := fsubformulas_length A; have := fsubformulas_length B
      simp [fsubformulas, FForm.size]; omega
  | .rel _ _ _ => by simp [fsubformulas, FForm.size]; omega
  | .bot => by simp [fsubformulas, FForm.size]
  | .all _ => by simp [fsubformulas, FForm.size]
  | .ex _ => by simp [fsubformulas, FForm.size]

/-- Every formula is among its own propositional subformulas. -/
theorem self_mem_fsubformulas (φ : FForm) : φ ∈ fsubformulas φ := by
  cases φ <;> simp [fsubformulas]

/-- Propositional subformula lists are closed under immediate propositional subformulas. -/
theorem fsubformulas_closed : ∀ (φ ψ : FForm), ψ ∈ fsubformulas φ →
    ∀ A B, (ψ = .imp A B ∨ ψ = .conj A B ∨ ψ = .disj A B) →
      A ∈ fsubformulas φ ∧ B ∈ fsubformulas φ := by
  intro φ
  induction φ with
  | imp C D ihC ihD =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · rcases hψ with h | h | h <;> cases h
        exact ⟨Or.inr (Or.inl (self_mem_fsubformulas _)), Or.inr (Or.inr (self_mem_fsubformulas _))⟩
      · have := ihC ψ h A B hψ; exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := ihD ψ h A B hψ; exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩
  | conj C D ihC ihD =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · rcases hψ with h | h | h <;> cases h
        exact ⟨Or.inr (Or.inl (self_mem_fsubformulas _)), Or.inr (Or.inr (self_mem_fsubformulas _))⟩
      · have := ihC ψ h A B hψ; exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := ihD ψ h A B hψ; exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩
  | disj C D ihC ihD =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · rcases hψ with h | h | h <;> cases h
        exact ⟨Or.inr (Or.inl (self_mem_fsubformulas _)), Or.inr (Or.inr (self_mem_fsubformulas _))⟩
      · have := ihC ψ h A B hψ; exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
      · have := ihD ψ h A B hψ; exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩
  | rel r t u =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_singleton] at h
      subst h; rcases hψ with h | h | h <;> cases h
  | bot =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_singleton] at h
      subst h; rcases hψ with h | h | h <;> cases h
  | all C _ =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_singleton] at h
      subst h; rcases hψ with h | h | h <;> cases h
  | ex C _ =>
      intro ψ h A B hψ
      simp only [fsubformulas, List.mem_singleton] at h
      subst h; rcases hψ with h | h | h <;> cases h

/-- The propositional region of a list of formulas. -/
def fRegion (L : List FForm) : List FForm :=
  L.flatMap fsubformulas

/-- The region has at most `listSize L` entries. -/
theorem fRegion_length (L : List FForm) : (fRegion L).length ≤ FForm.listSize L := by
  induction L with
  | nil => simp [fRegion, FForm.listSize]
  | cons φ L ih =>
      have := fsubformulas_length φ
      simp only [fRegion, List.flatMap_cons, List.length_append, FForm.listSize, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

/-- Every member of `L` lies in its region. -/
theorem mem_fRegion {L : List FForm} {φ : FForm} (h : φ ∈ L) : φ ∈ fRegion L :=
  List.mem_flatMap.2 ⟨φ, h, self_mem_fsubformulas φ⟩

/-- The region is closed under immediate propositional subformulas. -/
theorem fRegion_closed {L : List FForm} {ψ : FForm} (h : ψ ∈ fRegion L) (A B : FForm)
    (hψ : ψ = .imp A B ∨ ψ = .conj A B ∨ ψ = .disj A B) : A ∈ fRegion L ∧ B ∈ fRegion L := by
  obtain ⟨φ, hφ, hψφ⟩ := List.mem_flatMap.1 h
  have := fsubformulas_closed φ ψ hψφ A B hψ
  exact ⟨List.mem_flatMap.2 ⟨φ, hφ, this.1⟩, List.mem_flatMap.2 ⟨φ, hφ, this.2⟩⟩

/-- At a saturation fixed point over a propositional region, membership satisfies the
first-order slash closure conditions. -/
theorem fixed_fslashClosed {T : List FTerm} {R D : List FForm}
    (hfix : findNew (foSig T) (fRegion R) D = none) :
    FSlashClosed (fun Y => Y ∈ D) (fun Y => Y ∈ fRegion R) T where
  subImp := fun h => fRegion_closed h _ _ (Or.inl rfl)
  subConj := fun h => fRegion_closed h _ _ (Or.inr (Or.inl rfl))
  subDisj := fun h => fRegion_closed h _ _ (Or.inr (Or.inr rfl))
  mp := fun hY hXF hX hXY => by
    rcases findNew_none (foSig T) hfix hY with h | h
    · exact h
    · have := justify_mp (foSig T) hXF hX hXY; rw [h] at this; cases this
  ax1 := fun {X Y} a ha hY hXF hX he => by
    rcases findNew_none (foSig T) hfix hY with h | h
    · exact h
    · have := justify_ax1 (foSig T) (Y := Y) hXF hX
        ((foSig_isAx_iff T (X.imp Y)).2 ⟨a, ha, he⟩)
      rw [h] at this; cases this
  ax2 := fun {X X' Y} a ha hY hXF hX'F hX hX' he => by
    rcases findNew_none (foSig T) hfix hY with h | h
    · exact h
    · have := justify_ax2 (foSig T) (Y := Y) hXF hX'F hX hX'
        ((foSig_isAx_iff T (X.imp (X'.imp Y))).2 ⟨a, ha, he⟩)
      rw [h] at this; cases this

/-- A list of hypothesis lines is valid. -/
theorem fo_linesOK_hyps (T : List FTerm) (Γ : List FForm) :
    ∀ (prev Δ : List FForm), (∀ x ∈ Δ, x ∈ Γ) → (foSig T).linesOK Γ prev Δ = true
  | _, [], _ => rfl
  | prev, x :: Δ, h => by
      rw [HilbertSig.linesOK, Bool.and_eq_true]
      exact ⟨(foSig T).lineOK_hyp prev (h x (by simp)),
        fo_linesOK_hyps T Γ _ Δ (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- The first-order Buss–Mints saturation of the lines `L` followed by the hypotheses `Γ`. -/
def foSaturate (Γ : List FForm) (T : List FTerm) (L : List FForm) : List FForm :=
  saturate (foSig T) (fRegion (Γ ++ L)) (fRegion (Γ ++ L)).length (L ++ Γ)

/-- Specification of `foSaturate`. -/
theorem foSaturate_spec {Γ : List FForm} {T : List FTerm} {L : List FForm}
    (hv : (foSig T).Valid Γ L) :
    (foSig T).Valid Γ (foSaturate Γ T L) ∧ (∀ x ∈ L ++ Γ, x ∈ foSaturate Γ T L) ∧
      (foSaturate Γ T L).length ≤ L.length + Γ.length + 3 * FForm.listSize (Γ ++ L) ∧
      findNew (foSig T) (fRegion (Γ ++ L)) (foSaturate Γ T L) = none := by
  have hseed : (foSig T).Valid Γ (L ++ Γ) :=
    (foSig T).valid_append hv (fo_linesOK_hyps T Γ [] Γ (fun _ h => h))
  have g := saturate_grows (foSig T) Γ (fRegion (Γ ++ L)) (fRegion (Γ ++ L)).length (L ++ Γ)
  refine ⟨g.1 hseed, fun x hx => (foSig T).mem_of_grows g hx, ?_, ?_⟩
  · have h₁ := g.2.2
    have h₂ := fRegion_length (Γ ++ L)
    rw [List.length_append] at h₁
    unfold foSaturate
    omega
  · exact saturate_fixed (foSig T) _ _ _ (missing_le _ _)

/-- **First-order slash at the fixed point**: every line of a universally Harrop valid derivation
from Harrop hypotheses is slashed relative to the saturation. -/
theorem fo_slash {Γ : List FForm} {T : List FTerm} {L : List FForm} (hv : (foSig T).Valid Γ L)
    (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true) (hU : ∀ x ∈ L, UnivHarrop x = true) :
    ∀ x ∈ L, FSlash (fun Y => Y ∈ foSaturate Γ T L) T x := by
  have hs := foSaturate_spec hv
  have hc := fixed_fslashClosed hs.2.2.2
  have hhyp : ∀ γ ∈ Γ, FSlash (fun Y => Y ∈ foSaturate Γ T L) T γ := fun γ hγ =>
    hc.slash_harrop γ (hΓ γ hγ) (mem_fRegion (List.mem_append_left _ hγ))
      (hs.2.1 γ (List.mem_append_right _ hγ))
  exact fslash_sound_lines hc hv (fun x hx => hs.2.1 x (List.mem_append_left _ hx))
    (fun x hx => mem_fRegion (List.mem_append_right _ hx)) hU hhyp

/-! ## Section 5: The Feasible Existential Property -/

/-- Witness selection: the first declared term `t` with `A(t)` derived, or the first declared term
(a default constant if none is declared) when no instance is derived. -/
def fepTerm (T : List FTerm) (D : List FForm) (A : FForm) : FTerm :=
  match T.find? (fun t => decide (A.inst t ∈ D)) with
  | some t => t
  | none => T.headD (.const 0)

/-- The witness is a declared term whenever some term is declared. -/
theorem fepTerm_mem (T : List FTerm) (D : List FForm) (A : FForm) :
    fepTerm T D A ∈ T ∨ T = [] := by
  unfold fepTerm
  cases hf : T.find? (fun t => decide (A.inst t ∈ D)) with
  | some t => exact Or.inl (List.mem_of_find?_eq_some hf)
  | none =>
      cases T with
      | nil => exact Or.inr rfl
      | cons x T => exact Or.inl (by simp)

/-- Lines of the witness derivation: the saturation itself if it contains `A(t)`, otherwise the
saturation extended by `⊥ → A(t)` and `A(t)`. -/
def fepLines (T : List FTerm) (D : List FForm) (A : FForm) : List FForm :=
  if A.inst (fepTerm T D A) ∈ D then D
  else D ++ [(FAxiom.efq (A.inst (fepTerm T D A))).formula, A.inst (fepTerm T D A)]

/-- Specification of `fepLines`. -/
theorem fepLines_spec {Γ : List FForm} {T : List FTerm} {D : List FForm} {A : FForm}
    (hv : (foSig T).Valid Γ D) (h : FForm.bot ∈ D ∨ ∃ t ∈ T, A.inst t ∈ D) :
    (foSig T).Valid Γ (fepLines T D A) ∧ A.inst (fepTerm T D A) ∈ fepLines T D A ∧
      (fepLines T D A).length ≤ D.length + 2 := by
  unfold fepLines
  split
  · rename_i hin
    exact ⟨hv, hin, by omega⟩
  · rename_i hn
    have hb : FForm.bot ∈ D := by
      rcases h with hb | ⟨t, ht, hAt⟩
      · exact hb
      · exfalso
        apply hn
        unfold fepTerm
        have hfs : (T.find? (fun t => decide (A.inst t ∈ D))).isSome = true :=
          List.find?_isSome.2 ⟨t, ht, decide_eq_true hAt⟩
        cases hf : T.find? (fun t => decide (A.inst t ∈ D)) with
        | none => rw [hf] at hfs; cases hfs
        | some t' =>
            have hp := List.find?_some hf
            exact of_decide_eq_true hp
    have hl : (foSig T).linesOK Γ D
        [(FAxiom.efq (A.inst (fepTerm T D A))).formula, A.inst (fepTerm T D A)] = true := by
      simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
      refine ⟨(foSig T).lineOK_ax Γ D ((foSig_isAx_iff T _).2 ⟨_, termsIn_of_none rfl, rfl⟩), ?_⟩
      exact (foSig T).lineOK_mp Γ (ψ := .bot) (by simp [hb]) (by simp [FAxiom.formula])
    exact ⟨(grows_lines' (foSig T) hl).1 hv, by simp, by simp⟩

/-- The saturation contains `⊥` or a declared instance of the existential conclusion. -/
theorem fep_core {Γ : List FForm} {A : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
    (π : FOProof Γ (.ex A)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true) :
    FForm.bot ∈ foSaturate Γ π.terms π.lines ∨
      ∃ t ∈ π.terms, A.inst t ∈ foSaturate Γ π.terms π.lines :=
  (fo_slash π.valid hΓ hU _ π.mem).2

/-- **The Buss–Mints witnessing algorithm for existential conclusions.** From a universally Harrop
derivation of `∃x A` from Harrop hypotheses, compute a term `t` and a derivation of `A(t)` over the
same term universe. -/
def bussMintsFEP {Γ : List FForm} {A : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
    (π : FOProof Γ (.ex A)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true) :
    (t : FTerm) × FOProof Γ (A.inst t) :=
  ⟨fepTerm π.terms (foSaturate Γ π.terms π.lines) A,
    { terms := π.terms
      lines := fepLines π.terms (foSaturate Γ π.terms π.lines) A
      valid := (fepLines_spec (foSaturate_spec π.valid).1 (fep_core hΓ π hU)).1
      mem := (fepLines_spec (foSaturate_spec π.valid).1 (fep_core hΓ π hU)).2.1 }⟩

/-- **Exact witness extraction (`bussMints_fep_witness`).** The witness is drawn from the declared
terms of `π` (if `π` declares no terms, the hypotheses derive `⊥` within the saturation and the
default constant is returned), the output reuses the term universe of `π`, and it has at most
`π.lines.length + Γ.length + 3 * listSize (Γ ++ π.lines) + 2` lines. -/
theorem bussMints_fep_witness {Γ : List FForm} {A : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
    (π : FOProof Γ (.ex A)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true) :
    ((bussMintsFEP hΓ π hU).1 ∈ π.terms ∨
        (π.terms = [] ∧ FForm.bot ∈ foSaturate Γ π.terms π.lines)) ∧
      (bussMintsFEP hΓ π hU).2.terms = π.terms ∧
      (bussMintsFEP hΓ π hU).2.lines.length ≤
        π.lines.length + Γ.length + 3 * FForm.listSize (Γ ++ π.lines) + 2 := by
  refine ⟨?_, rfl, ?_⟩
  · rcases fepTerm_mem π.terms (foSaturate Γ π.terms π.lines) A with h | h
    · exact Or.inl h
    · right
      refine ⟨h, ?_⟩
      rcases fep_core hΓ π hU with hb | ⟨t, ht, _⟩
      · exact hb
      · rw [h] at ht; cases ht
  · have h₁ := (fepLines_spec (A := A) (foSaturate_spec π.valid).1 (fep_core hΓ π hU)).2.2
    have h₂ := (foSaturate_spec π.valid).2.2.1
    exact Nat.le_trans h₁ (by omega)

/-- Cost bound for the first-order saturation: at most `listSize (Γ ++ π.lines)` rounds. -/
theorem bussMints_fep_rounds_le {Γ : List FForm} {φ : FForm} (π : FOProof Γ φ) :
    roundsUsed (foSig π.terms) (fRegion (Γ ++ π.lines)) (fRegion (Γ ++ π.lines)).length
      (π.lines ++ Γ) ≤ FForm.listSize (Γ ++ π.lines) :=
  Nat.le_trans (roundsUsed_le _ _ _ _) (Nat.le_trans (missing_le _ _) (fRegion_length _))

/-! ## Section 6: The First-Order Feasible Disjunction Property -/

/-- One of the disjuncts of a derived disjunction lies in the saturation. -/
theorem fo_fdp_core {Γ : List FForm} {A B : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
    (π : FOProof Γ (.disj A B)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true) :
    A ∈ foSaturate Γ π.terms π.lines ∨ B ∈ foSaturate Γ π.terms π.lines := by
  have hs := foSaturate_spec π.valid
  have hc := fixed_fslashClosed hs.2.2.2
  have hreg : FForm.disj A B ∈ fRegion (Γ ++ π.lines) := mem_fRegion (List.mem_append_right _ π.mem)
  have hsub := fRegion_closed hreg A B (Or.inr (Or.inr rfl))
  rcases fo_slash π.valid hΓ hU _ π.mem with h | h
  · exact Or.inl (hc.slash_to_P A hsub.1 h)
  · exact Or.inr (hc.slash_to_P B hsub.2 h)

/-- **First-order feasible disjunction algorithm**: select `A` if it lies in the saturation and
`B` otherwise. -/
def bussMintsFOFDP {Γ : List FForm} {A B : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
    (π : FOProof Γ (.disj A B)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true) :
    FOProof Γ A ⊕ FOProof Γ B :=
  if h : A ∈ foSaturate Γ π.terms π.lines then
    .inl ⟨π.terms, _, (foSaturate_spec π.valid).1, h⟩
  else
    .inr ⟨π.terms, _, (foSaturate_spec π.valid).1, (fo_fdp_core hΓ π hU).resolve_left h⟩

/-- **First-order feasible disjunction property (`bussMints_fo_fdp`)**: the output reuses the term
universe and has at most `π.lines.length + Γ.length + 3 * listSize (Γ ++ π.lines)` lines. -/
theorem bussMints_fo_fdp {Γ : List FForm} {A B : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
    (π : FOProof Γ (.disj A B)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true) :
    (match bussMintsFOFDP hΓ π hU with
      | .inl π' => π'.terms = π.terms ∧
          π'.lines.length ≤ π.lines.length + Γ.length + 3 * FForm.listSize (Γ ++ π.lines)
      | .inr π' => π'.terms = π.terms ∧
          π'.lines.length ≤ π.lines.length + Γ.length + 3 * FForm.listSize (Γ ++ π.lines)) := by
  have h := (foSaturate_spec π.valid).2.2.1
  unfold bussMintsFOFDP
  by_cases hA : A ∈ foSaturate Γ π.terms π.lines
  · simp only [hA, ↓reduceDIte]
    exact ⟨by trivial, h⟩
  · simp only [hA, ↓reduceDIte]
    exact ⟨by trivial, h⟩

/-! ## Section 7: Equational Harrop Theories -/

/-- The equality atom `t = u`, using relation symbol `0`. -/
def eqRel (t u : FTerm) : FForm :=
  .rel 0 t u

/-- Equality axioms: reflexivity, symmetry, transitivity, congruence for each binary function
symbol in `fs`, and substitutivity for each binary relation symbol in `rs`. -/
def eqAxioms (fs rs : List Nat) : List FForm :=
  [.all (eqRel (.bvar 0) (.bvar 0)),
    .all (.all (.imp (eqRel (.bvar 1) (.bvar 0)) (eqRel (.bvar 0) (.bvar 1)))),
    .all (.all (.all (.imp (eqRel (.bvar 2) (.bvar 1))
      (.imp (eqRel (.bvar 1) (.bvar 0)) (eqRel (.bvar 2) (.bvar 0))))))] ++
  fs.map (fun f => .all (.all (.all (.all (.imp (eqRel (.bvar 3) (.bvar 2))
    (.imp (eqRel (.bvar 1) (.bvar 0))
      (eqRel (.app f (.bvar 3) (.bvar 1)) (.app f (.bvar 2) (.bvar 0))))))))) ++
  rs.map (fun r => .all (.all (.all (.all (.imp (eqRel (.bvar 3) (.bvar 2))
    (.imp (eqRel (.bvar 1) (.bvar 0)) (.imp (.rel r (.bvar 3) (.bvar 1)) (.rel r (.bvar 2) (.bvar 0)))))))))

/-- **The equality axioms are universal Harrop formulas** (`eqAxioms_harrop`). -/
theorem eqAxioms_harrop (fs rs : List Nat) :
    ∀ γ ∈ eqAxioms fs rs, IsHarropF γ = true ∧ UnivHarrop γ = true := by
  intro γ hγ
  simp only [eqAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hγ
  rcases hγ with ((rfl | rfl | rfl) | ⟨f, _, rfl⟩) | ⟨r, _, rfl⟩ <;>
    simp [IsHarropF, UnivHarrop, eqRel]

/-- Hypotheses consisting of the equality axioms and further Harrop formulas are Harrop, so the
feasible existential and disjunction properties apply to equational Harrop theories. -/
theorem eqTheory_harrop (fs rs : List Nat) {Γ : List FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true) :
    ∀ γ ∈ eqAxioms fs rs ++ Γ, IsHarropF γ = true := by
  intro γ hγ
  rcases List.mem_append.1 hγ with h | h
  · exact (eqAxioms_harrop fs rs γ h).1
  · exact hΓ γ h

/-! ### A Worked Horn-Clause Example -/

/-- Hypotheses `P(c, c)` and `∀x (P(x, x) → Q(f(x, x), c))`. -/
def exHyps : List FForm :=
  [.rel 1 (.const 0) (.const 0),
    .all (.imp (.rel 1 (.bvar 0) (.bvar 0)) (.rel 2 (.app 0 (.bvar 0) (.bvar 0)) (.const 0)))]

/-- Declared terms `c` and `f(c, c)`. -/
def exTerms : List FTerm :=
  [.const 0, .app 0 (.const 0) (.const 0)]

/-- A seven-line derivation of `∃y Q(y, c)`. -/
def exLines : List FForm :=
  [.all (.imp (.rel 1 (.bvar 0) (.bvar 0)) (.rel 2 (.app 0 (.bvar 0) (.bvar 0)) (.const 0))),
    (FAxiom.allE (.imp (.rel 1 (.bvar 0) (.bvar 0)) (.rel 2 (.app 0 (.bvar 0) (.bvar 0)) (.const 0)))
      (.const 0)).formula,
    .imp (.rel 1 (.const 0) (.const 0)) (.rel 2 (.app 0 (.const 0) (.const 0)) (.const 0)),
    .rel 1 (.const 0) (.const 0),
    .rel 2 (.app 0 (.const 0) (.const 0)) (.const 0),
    (FAxiom.exI (.rel 2 (.bvar 0) (.const 0)) (.app 0 (.const 0) (.const 0))).formula,
    .ex (.rel 2 (.bvar 0) (.const 0))]

/-- The example derivation is valid (checked by evaluation). -/
theorem exLines_valid : (foSig exTerms).Valid exHyps exLines :=
  rfl

/-- The example as an `FOProof`. -/
def exProof : FOProof exHyps (.ex (.rel 2 (.bvar 0) (.const 0))) :=
  ⟨exTerms, exLines, exLines_valid, by simp [exLines]⟩

/-- The example satisfies the hypotheses of `bussMints_fep_witness`, so the extracted witness is a
declared term and the output has at most `7 + 2 + 3 * listSize + 2` lines. -/
theorem example_fep :
    (bussMintsFEP (by decide) exProof (by decide)).1 ∈ exTerms := by
  rcases (bussMints_fep_witness (by decide) exProof (by decide)).1 with h | ⟨h, _⟩
  · exact h
  · cases h

/-! ## Section 8: The Classical Contrast -/

/-- The excluded-middle instance `p ∨ ¬p` for the propositional variable `p = var 0`. -/
def lemForm : IPCForm :=
  .disj (.var 0) (.imp (.var 0) .bot)

/-- Classical Frege proves `p ∨ ¬p` in one line. -/
theorem classicalFrege_lem_one_line : (cfAxiom [] (.lem (.var 0))).lines = 1 :=
  rfl

/-- Classical Frege does not prove `p`. -/
theorem classicalFrege_not_var (π : ClassicalFrege [] (.var 0)) : False := by
  have := classicalFrege_sound π (fun _ => false) (fun _ h => absurd h List.not_mem_nil)
  simp [IPCForm.eval] at this

/-- Classical Frege does not prove `¬p`. -/
theorem classicalFrege_not_negvar (π : ClassicalFrege [] (.imp (.var 0) .bot)) : False := by
  have := classicalFrege_sound π (fun _ => true) (fun _ h => absurd h List.not_mem_nil)
  simp [IPCForm.eval] at this

/-- **Classical Frege fails the disjunction property (`classicalFrege_fails_dp`)**: `p ∨ ¬p` has a
one-line proof while neither disjunct has any proof. -/
theorem classicalFrege_fails_dp :
    (∃ π : ClassicalFrege [] lemForm, π.lines = 1) ∧
      IsEmpty (ClassicalFrege [] (.var 0)) ∧ IsEmpty (ClassicalFrege [] (.imp (.var 0) .bot)) :=
  ⟨⟨cfAxiom [] (.lem (.var 0)), rfl⟩, ⟨classicalFrege_not_var⟩, ⟨classicalFrege_not_negvar⟩⟩

/-- **No disjunct selector exists for classical Frege**, of any complexity. -/
theorem no_classical_disjunction_selector :
    ¬ Nonempty (∀ {A B : IPCForm}, ClassicalFrege [] (.disj A B) →
      ClassicalFrege [] A ⊕ ClassicalFrege [] B) := by
  rintro ⟨sel⟩
  rcases sel (cfAxiom [] (.lem (.var 0))) with π | π
  · exact classicalFrege_not_var π
  · exact classicalFrege_not_negvar π

/-- `IPC-Frege` does not prove `p ∨ ¬p`, by the disjunction property and classical soundness. -/
theorem ipcFrege_not_lem (π : IPCFrege [] lemForm) : False := by
  rcases ipcFrege_harrop_disjunction_property (fun _ h => absurd h List.not_mem_nil) π with h | h
  · obtain ⟨π'⟩ := h
    have := ipcFrege_classical_sound π' (fun _ => false) (fun _ h => absurd h List.not_mem_nil)
    simp [IPCForm.eval] at this
  · obtain ⟨π'⟩ := h
    have := ipcFrege_classical_sound π' (fun _ => true) (fun _ h => absurd h List.not_mem_nil)
    simp [IPCForm.eval] at this

/-- **Intuitionistic versus classical disjunction (`intuitionistic_vs_classical_disjunction_contrast`).**
`IPC-Frege` has an explicit disjunct selector with output length at most
`π.lines + 3 * π.symbolSize`, and does not prove `p ∨ ¬p`; classical Frege proves `p ∨ ¬p` in one
line, neither disjunct is provable, and so no selector exists. -/
theorem intuitionistic_vs_classical_disjunction_contrast :
    (∀ {A B : IPCForm} (π : IPCFrege [] (.disj A B)),
      sumLines (bussMintsProof (fun _ h => absurd h List.not_mem_nil) π) ≤
        π.lines + 3 * π.symbolSize) ∧
      (IPCFrege [] lemForm → False) ∧
      (∃ π : ClassicalFrege [] lemForm, π.lines = 1) ∧
      ¬ Nonempty (∀ {A B : IPCForm}, ClassicalFrege [] (.disj A B) →
        ClassicalFrege [] A ⊕ ClassicalFrege [] B) :=
  ⟨fun π => (bussMints_fdp π).2.1, ipcFrege_not_lem, classicalFrege_fails_dp.1,
    no_classical_disjunction_selector⟩

end PNP.BussMintsExistentialPropertyAndPLS
