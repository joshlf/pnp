/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook78WhileSemanticsCore
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook (1978) Hoare Logic Soundness, Relative Completeness, and Arithmetic Expressiveness

This module formalizes the core deductive and expressiveness theorems of Stephen A. Cook,
*"Soundness and Completeness of an Axiom System for Program Verification"* (*SIAM Journal on
Computing* 7(1):70–90, February 1978, `doi:10.1137/0207005`):

1. **Assertion-Language-Parameterized Hoare Logic (`HoareProvable ℒ P c Q`):**
   Explicit closure conditions (`IsAssertionLang ℒ`, `IsFOClosed ℒ`) and the six-rule Hoare
   deductive system (`skip`, `assign`, `seq`, `ifElse`, `whileLoop`, and the semantic
   oracle Rule of Consequence `conseq` drawing from `Th(ℕ)`), together with structural
   inversion lemmas (`hoareProvable_seq_inv`, `hoareProvable_while_inv`).
2. **Flagship Theorem 1 — Soundness of Hoare Logic (`cook78_hoare_sound`):**
   Every derivable triple `HoareProvable ℒ P c Q` is semantically valid (`ValidTriple P c Q`).
3. **Cook's Expressiveness Condition (`IsExpressive`, `IsSPExpressive`) and Equivalence:**
   Proves that for any finite-support first-order-closed assertion language `ℒ`,
   weakest-liberal-precondition expressiveness and strongest-postcondition expressiveness are
   exact equivalents (`isExpressive_iff_isSPExpressive`).
4. **Flagship Theorem 2 — Cook's Relative Completeness Theorem (`cook78_relative_completeness`):**
   Whenever `ℒ` is expressive, every semantically valid partial-correctness Hoare triple with
   pre/postconditions in `ℒ` is derivable in `HoareProvable ℒ` (proved under both `wlp` and
   `sp` expressiveness: `cook78_relative_completeness`, `cook78_relative_completeness_sp`).
5. **Expressiveness of First-Order Arithmetic (`ℒ_FO`) via Gödel's β-Function:**
   Concrete syntax and semantics of first-order arithmetic (`FOTerm`, `FOFormula`, `ℒ_FO`),
   Cantor sequence packing (`pairNat`, `packList`), Gödel's β-function sequence-coding theorem
   (`godel_beta_lemma` via `Nat.chineseRemainderOfList`), and structural proofs that `ℒ_FO` is
   expressive for `wlp` (`cook78_fo_arithmetic_isExpressive`), `sp`
   (`cook78_fo_arithmetic_isSPExpressive`), and total-correctness variants
   (`cook78_fo_arithmetic_isTotalExpressive`).
6. **Total-Correctness Hoare Logic (`HoareTotalProvable`):**
   Well-founded natural-number variant rule `whileTotal`, soundness (`cook78_hoare_total_sound`),
   and relative completeness (`cook78_total_relative_completeness`).
-/

namespace PNP.Cook78HoareSoundnessAndWPCore

open PNP.Cook78WhileSemanticsCore

/-! ## Section 1: Assertion Languages and Parameterized Hoare Logic -/

/-- Closure conditions for a Cook assertion sublanguage `ℒ ⊆ (State → Prop)`: closure under
Boolean connectives, program guards `bAssn`, and assignment substitution `substAssn`. -/
structure IsAssertionLang (ℒ : Set Assertion) : Prop where
  -- `trueAssn` belongs to `ℒ`.
  mem_true : trueAssn ∈ ℒ
  -- `falseAssn` belongs to `ℒ`.
  mem_false : falseAssn ∈ ℒ
  -- Every Boolean expression guard belongs to `ℒ`.
  mem_bAssn : ∀ b : BExpr, bAssn b ∈ ℒ
  -- Closure under pointwise negation.
  mem_not : ∀ {P : Assertion}, P ∈ ℒ → notAssn P ∈ ℒ
  -- Closure under pointwise conjunction.
  mem_and : ∀ {P Q : Assertion}, P ∈ ℒ → Q ∈ ℒ → andAssn P Q ∈ ℒ
  -- Closure under pointwise disjunction.
  mem_or : ∀ {P Q : Assertion}, P ∈ ℒ → Q ∈ ℒ → orAssn P Q ∈ ℒ
  -- Closure under assignment substitution `Q[x := a]`.
  mem_subst : ∀ {Q : Assertion}, Q ∈ ℒ → ∀ (x : Var) (a : AExpr), substAssn Q x a ∈ ℒ

/-- An assertion `P` has finite variable support if its truth value depends only on a finite set
of program variables. -/
def HasFiniteSupport (P : Assertion) : Prop :=
  ∃ S : Finset Var, ∀ s₁ s₂ : State, (∀ x ∈ S, s₁ x = s₂ x) → (P s₁ ↔ P s₂)

/-- First-order closure of an assertion language: `IsAssertionLang`, closure under single-variable
existential quantification `existsVar`, and finite variable support for every assertion. -/
structure IsFOClosed (ℒ : Set Assertion) : Prop extends IsAssertionLang ℒ where
  -- Closure under existential quantification over any variable `x`.
  mem_existsVar : ∀ (x : Var) {P : Assertion}, P ∈ ℒ → existsVar x P ∈ ℒ
  -- Every assertion in `ℒ` depends only on finitely many variables.
  finite_support : ∀ {P : Assertion}, P ∈ ℒ → HasFiniteSupport P

/-- Every assertion language is closed under pointwise implication `impAssn`. -/
theorem IsAssertionLang.mem_imp {ℒ : Set Assertion} (hℒ : IsAssertionLang ℒ)
    {P Q : Assertion} (hP : P ∈ ℒ) (hQ : Q ∈ ℒ) : impAssn P Q ∈ ℒ := by
  have heq : impAssn P Q = orAssn (notAssn P) Q := by
    funext s
    exact propext imp_iff_not_or
  rw [heq]
  exact hℒ.mem_or (hℒ.mem_not hP) hQ

/-- Every first-order-closed assertion language is closed under universal quantification. -/
theorem IsFOClosed.mem_forallVar {ℒ : Set Assertion} (hFO : IsFOClosed ℒ)
    (x : Var) {P : Assertion} (hP : P ∈ ℒ) : forallVar x P ∈ ℒ := by
  have heq : forallVar x P = notAssn (existsVar x (notAssn P)) := by
    funext s
    exact propext (by simp [forallVar, notAssn, existsVar])
  rw [heq]
  exact hFO.mem_not (hFO.mem_existsVar x (hFO.mem_not hP))

/-- Assertion-language-parameterized Hoare Logic `HoareProvable ℒ P c Q` with Cook's semantic
consequence oracle `ValidImpl` (representing `Th(ℕ)`). Every intermediate assertion in a
derivation must lie in `ℒ`. -/
inductive HoareProvable (ℒ : Set Assertion) : Assertion → Stmt → Assertion → Prop where
  | skip {P : Assertion} (hP : P ∈ ℒ) :
      HoareProvable ℒ P .skip P
  | assign {Q : Assertion} (x : Var) (a : AExpr) (hQ : Q ∈ ℒ) (hSub : substAssn Q x a ∈ ℒ) :
      HoareProvable ℒ (substAssn Q x a) (.assign x a) Q
  | seq {P R Q : Assertion} {c₁ c₂ : Stmt}
      (h₁ : HoareProvable ℒ P c₁ R) (h₂ : HoareProvable ℒ R c₂ Q) :
      HoareProvable ℒ P (.seq c₁ c₂) Q
  | ifElse {P Q : Assertion} {b : BExpr} {c₁ c₂ : Stmt}
      (hP : P ∈ ℒ)
      (h₁ : HoareProvable ℒ (andAssn P (bAssn b)) c₁ Q)
      (h₂ : HoareProvable ℒ (andAssn P (notAssn (bAssn b))) c₂ Q) :
      HoareProvable ℒ P (.ifElse b c₁ c₂) Q
  | whileLoop {I : Assertion} {b : BExpr} {c : Stmt}
      (hI : I ∈ ℒ)
      (hBody : HoareProvable ℒ (andAssn I (bAssn b)) c I)
      (hPost : andAssn I (notAssn (bAssn b)) ∈ ℒ) :
      HoareProvable ℒ I (.whileLoop b c) (andAssn I (notAssn (bAssn b)))
  | conseq {P' P Q Q' : Assertion} {c : Stmt}
      (hP' : P' ∈ ℒ) (hQ' : Q' ∈ ℒ)
      (hPre : ValidImpl P' P) (hDer : HoareProvable ℒ P c Q) (hPost : ValidImpl Q Q') :
      HoareProvable ℒ P' c Q'

/-- Every derivable triple has its precondition in `ℒ`. -/
theorem hoareProvable_mem_left {ℒ : Set Assertion} {P Q : Assertion} {c : Stmt}
    (h : HoareProvable ℒ P c Q) : P ∈ ℒ := by
  induction h with
  | skip hP => exact hP
  | assign _ _ _ hSub => exact hSub
  | seq _ _ ih₁ _ => exact ih₁
  | ifElse hP _ _ _ _ => exact hP
  | whileLoop hI _ _ _ => exact hI
  | conseq hP' _ _ _ _ _ => exact hP'

/-- Every derivable triple has its postcondition in `ℒ`. -/
theorem hoareProvable_mem_right {ℒ : Set Assertion} {P Q : Assertion} {c : Stmt}
    (h : HoareProvable ℒ P c Q) : Q ∈ ℒ := by
  induction h with
  | skip hP => exact hP
  | assign _ _ hQ _ => exact hQ
  | seq _ _ _ ih₂ => exact ih₂
  | ifElse _ _ _ ih₁ _ => exact ih₁
  | whileLoop _ _ hPost _ => exact hPost
  | conseq _ hQ' _ _ _ _ => exact hQ'

/-- Monotonicity of Hoare derivability under enlargement of the assertion language. -/
theorem hoareProvable_mono {ℒ₁ ℒ₂ : Set Assertion} (hSub : ℒ₁ ⊆ ℒ₂)
    {P Q : Assertion} {c : Stmt} (h : HoareProvable ℒ₁ P c Q) :
    HoareProvable ℒ₂ P c Q := by
  induction h with
  | skip hP => exact .skip (hSub hP)
  | assign x a hQ hS => exact .assign x a (hSub hQ) (hSub hS)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifElse hP _ _ ih₁ ih₂ => exact .ifElse (hSub hP) ih₁ ih₂
  | whileLoop hI _ hPost ih => exact .whileLoop (hSub hI) ih (hSub hPost)
  | conseq hP' hQ' hPre _ hPost ih => exact .conseq (hSub hP') (hSub hQ') hPre ih hPost

/-- Structural inversion for sequential composition in `HoareProvable`: any derivation of
`{P} c₁; c₂ {Q}` factors through an intermediate assertion `R ∈ ℒ`. -/
theorem hoareProvable_seq_inv {ℒ : Set Assertion} {P Q : Assertion} {c₁ c₂ : Stmt}
    (h : HoareProvable ℒ P (.seq c₁ c₂) Q) :
    ∃ R ∈ ℒ, HoareProvable ℒ P c₁ R ∧ HoareProvable ℒ R c₂ Q := by
  generalize hc : Stmt.seq c₁ c₂ = c at h
  induction h with
  | skip _ => cases hc
  | assign _ _ _ _ => cases hc
  | seq h₁ h₂ _ _ =>
    cases hc
    exact ⟨_, hoareProvable_mem_right h₁, h₁, h₂⟩
  | ifElse _ _ _ _ _ => cases hc
  | whileLoop _ _ _ _ => cases hc
  | conseq hP' hQ' hPre _ hPost ih =>
    obtain ⟨R, hR, h₁, h₂⟩ := ih hc
    exact ⟨R, hR,
      .conseq hP' hR hPre h₁ (fun _ h => h),
      .conseq hR hQ' (fun _ h => h) h₂ hPost⟩

/-- Structural inversion for `whileLoop` in `HoareProvable`: any derivation of
`{P} while b c {Q}` witnesses an inductive loop invariant `I ∈ ℒ`. -/
theorem hoareProvable_while_inv {ℒ : Set Assertion} {P Q : Assertion} {b : BExpr} {c : Stmt}
    (h : HoareProvable ℒ P (.whileLoop b c) Q) :
    ∃ I ∈ ℒ, ValidImpl P I ∧ HoareProvable ℒ (andAssn I (bAssn b)) c I ∧
      ValidImpl (andAssn I (notAssn (bAssn b))) Q := by
  generalize hw : Stmt.whileLoop b c = w at h
  induction h with
  | skip _ => cases hw
  | assign _ _ _ _ => cases hw
  | seq _ _ _ _ => cases hw
  | ifElse _ _ _ _ _ => cases hw
  | whileLoop hI hBody _ _ =>
    cases hw
    exact ⟨_, hI, fun _ h => h, hBody, fun _ h => h⟩
  | conseq _ _ hPre _ hPost ih =>
    obtain ⟨I, hI, hPI, hBody, hIQ⟩ := ih hw
    exact ⟨I, hI, fun s hs => hPI s (hPre s hs), hBody, fun s hs => hPost s (hIQ s hs)⟩

/-! ## Section 2: Flagship Theorem 1 — Soundness of Hoare Logic -/

/-- **Flagship Theorem 1 (Soundness of Hoare Logic, Hoare 1969 / Cook 1978):**
Every Hoare triple derivable in `HoareProvable ℒ` is semantically valid for partial correctness. -/
theorem cook78_hoare_sound {ℒ : Set Assertion} {P Q : Assertion} {c : Stmt}
    (h : HoareProvable ℒ P c Q) : ValidTriple P c Q := by
  induction h with
  | skip _ =>
    intro s t hP hStep
    cases hStep
    exact hP
  | assign _ _ _ _ =>
    intro s t hSub hStep
    cases hStep
    exact hSub
  | seq _ _ ih₁ ih₂ =>
    intro s t hP hStep
    cases hStep with
    | seq h₁ h₂ => exact ih₂ _ t (ih₁ s _ hP h₁) h₂
  | @ifElse _ _ b _ _ _ _ _ ih₁ ih₂ =>
    intro s t hP hStep
    cases hStep with
    | ifTrue hb h₁ => exact ih₁ s t ⟨hP, hb⟩ h₁
    | ifFalse hb h₂ =>
      have hnb : notAssn (bAssn b) s := by simp [notAssn, bAssn, hb]
      exact ih₂ s t ⟨hP, hnb⟩ h₂
  | @whileLoop I b body _ _ _ ihBody =>
    intro s t hI hStep
    obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hStep
    have hgen : ∀ k s t, WhileIter b body k s t → I s → andAssn I (notAssn (bAssn b)) t := by
      intro k s t hIter
      induction hIter with
      | zero hb =>
        intro hIs
        exact ⟨hIs, by simp [notAssn, bAssn, hb]⟩
      | succ hb hBody _ ih =>
        intro hIs
        exact ih (ihBody _ _ ⟨hIs, hb⟩ hBody)
    exact hgen k s t hk hI
  | conseq _ _ hPre _ hPost ih =>
    intro s t hP' hStep
    exact hPost t (ih s t (hPre s hP') hStep)

/-! ## Section 3: Cook's Expressiveness and Flagship Theorem 2 (Relative Completeness) -/

/-- Weakest-liberal-precondition expressiveness (Dijkstra / Clarke / Cook 1978):
for every statement `c` and postcondition `Q ∈ ℒ`, `wlp c Q ∈ ℒ`. -/
def IsExpressive (ℒ : Set Assertion) : Prop :=
  ∀ (c : Stmt) (Q : Assertion), Q ∈ ℒ → wlp c Q ∈ ℒ

/-- Strongest-postcondition expressiveness (Cook 1978, Section 2):
for every precondition `P ∈ ℒ` and statement `c`, `sp P c ∈ ℒ`. -/
def IsSPExpressive (ℒ : Set Assertion) : Prop :=
  ∀ (P : Assertion) (c : Stmt), P ∈ ℒ → sp P c ∈ ℒ

/-- **Flagship Theorem 2 (Cook's Relative Completeness Theorem, 1978, Theorem 1):**
If the assertion language `ℒ` satisfies `IsAssertionLang ℒ` and is expressive (`IsExpressive ℒ`),
then every semantically valid partial-correctness triple `{P} c {Q}` with `P, Q ∈ ℒ` is derivable
in `HoareProvable ℒ` using `Th(ℕ)` as consequence oracle. -/
theorem cook78_relative_completeness {ℒ : Set Assertion}
    (hℒ : IsAssertionLang ℒ) (hExp : IsExpressive ℒ)
    {P Q : Assertion} {c : Stmt}
    (hP : P ∈ ℒ) (hQ : Q ∈ ℒ) (hVal : ValidTriple P c Q) :
    HoareProvable ℒ P c Q := by
  induction c generalizing P Q with
  | skip =>
    have hImp : ValidImpl P Q := fun s hPs => hVal s s hPs (.skip s)
    exact .conseq hP hQ hImp (.skip hQ) (fun _ h => h)
  | assign x a =>
    have hImp : ValidImpl P (substAssn Q x a) :=
      fun s hPs => hVal s _ hPs (.assign x a s)
    exact .conseq hP hQ hImp (.assign x a hQ (hℒ.mem_subst hQ x a)) (fun _ h => h)
  | seq c₁ c₂ ih₁ ih₂ =>
    let R : Assertion := wlp c₂ Q
    have hR : R ∈ ℒ := hExp c₂ Q hQ
    have hVal₁ : ValidTriple P c₁ R := fun s m hPs h₁ t h₂ => hVal s t hPs (.seq h₁ h₂)
    have hVal₂ : ValidTriple R c₂ Q := fun m t hRm h₂ => hRm t h₂
    exact .seq (ih₁ hP hR hVal₁) (ih₂ hR hQ hVal₂)
  | ifElse b c₁ c₂ ih₁ ih₂ =>
    have hPb : andAssn P (bAssn b) ∈ ℒ := hℒ.mem_and hP (hℒ.mem_bAssn b)
    have hPnb : andAssn P (notAssn (bAssn b)) ∈ ℒ :=
      hℒ.mem_and hP (hℒ.mem_not (hℒ.mem_bAssn b))
    have hVal₁ : ValidTriple (andAssn P (bAssn b)) c₁ Q :=
      fun s t ⟨hPs, hb⟩ h₁ => hVal s t hPs (.ifTrue hb h₁)
    have hVal₂ : ValidTriple (andAssn P (notAssn (bAssn b))) c₂ Q :=
      fun s t ⟨hPs, hnb⟩ h₂ => hVal s t hPs (.ifFalse (Bool.eq_false_iff.mpr hnb) h₂)
    exact .ifElse hP (ih₁ hPb hQ hVal₁) (ih₂ hPnb hQ hVal₂)
  | whileLoop b body ih =>
    let I : Assertion := wlp (.whileLoop b body) Q
    have hI : I ∈ ℒ := hExp (.whileLoop b body) Q hQ
    have hIb : andAssn I (bAssn b) ∈ ℒ := hℒ.mem_and hI (hℒ.mem_bAssn b)
    have hInb : andAssn I (notAssn (bAssn b)) ∈ ℒ :=
      hℒ.mem_and hI (hℒ.mem_not (hℒ.mem_bAssn b))
    have hBodyVal : ValidTriple (andAssn I (bAssn b)) body I :=
      fun s m ⟨hIs, hb⟩ hBody => (wlp_while_unfold b body Q s).mp hIs |>.1 hb m hBody
    have hBodyDer : HoareProvable ℒ (andAssn I (bAssn b)) body I :=
      ih hIb hI hBodyVal
    have hPre : ValidImpl P I := (validTriple_iff_subset_wlp P (.whileLoop b body) Q).mp hVal
    have hPost : ValidImpl (andAssn I (notAssn (bAssn b))) Q :=
      fun s ⟨hIs, hnb⟩ =>
        ((wlp_while_unfold b body Q s).mp hIs).2 (Bool.eq_false_iff.mpr hnb)
    exact .conseq hP hQ hPre (.whileLoop hI hBodyDer hInb) hPost

/-- Combined Soundness and Relative Completeness biconditional for an expressive assertion
language `ℒ`. -/
theorem cook78_sound_and_complete {ℒ : Set Assertion}
    (hℒ : IsAssertionLang ℒ) (hExp : IsExpressive ℒ)
    {P Q : Assertion} {c : Stmt} (hP : P ∈ ℒ) (hQ : Q ∈ ℒ) :
    HoareProvable ℒ P c Q ↔ ValidTriple P c Q :=
  ⟨cook78_hoare_sound, cook78_relative_completeness hℒ hExp hP hQ⟩

/-! ## Section 4: Multi-Variable Store Updates and Equivalence `IsExpressive ↔ IsSPExpressive` -/

/-- Update a store `s` along a list of variables `xs` with corresponding values `vs`. -/
def updateList (s : State) : List Var → List ℕ → State
  | [], _ => s
  | _, [] => s
  | x :: xs, v :: vs => updateList (s.update x v) xs vs

/-- Updating along `xs` leaves variables outside `xs` unchanged. -/
theorem updateList_of_not_mem (s : State) (xs : List Var) (vs : List ℕ) {y : Var}
    (hy : y ∉ xs) : updateList s xs vs y = s y := by
  induction xs generalizing s vs with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have hne : y ≠ x := fun h => hy (h ▸ List.mem_cons_self)
      have hnot : y ∉ xs := fun h => hy (List.mem_cons_of_mem x h)
      rw [updateList, ih (s.update x v) vs hnot, State.update_ne s hne v]

/-- Updating along a duplicate-free list `xs` sets `xs[i]` to `vs[i]`. -/
theorem updateList_getElem (s : State) {xs : List Var} {vs : List ℕ}
    (hNodup : xs.Nodup) (hLen : vs.length = xs.length)
    (i : ℕ) (hi : i < xs.length) :
    updateList s xs vs xs[i] = vs[i]'(by omega) := by
  induction xs generalizing s vs i with
  | nil => simp at hi
  | cons x xs ih =>
    cases vs with
    | nil => simp at hLen
    | cons v vs =>
      have hnd := List.nodup_cons.mp hNodup
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, updateList]
        rw [updateList_of_not_mem _ xs vs hnd.1, State.update_eq]
      | succ i =>
        simp only [List.getElem_cons_succ, updateList]
        exact ih (s.update x v) hnd.2 (by simpa using hLen) i (Nat.lt_of_succ_lt_succ hi)

/-- Re-updating `s` along `xs` with `xs.map t` agrees with `t` on `xs` and with `s` outside `xs`. -/
theorem updateList_map_eq (s t : State) {xs : List Var} (hNodup : xs.Nodup)
    (hOut : ∀ y, y ∉ xs → t y = s y) :
    updateList s xs (xs.map t) = t := by
  funext y
  by_cases hy : y ∈ xs
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [updateList_getElem s hNodup (List.length_map t) i hi]
    simp
  · rw [updateList_of_not_mem s xs (xs.map t) hy, hOut y hy]

/-- Iterated existential quantification over a list of variables. -/
def existsVarList : List Var → Assertion → Assertion
  | [], P => P
  | x :: xs, P => existsVar x (existsVarList xs P)

/-- Iterated universal quantification over a list of variables. -/
def forallVarList : List Var → Assertion → Assertion
  | [], P => P
  | x :: xs, P => forallVar x (forallVarList xs P)

/-- Pointwise characterization of `existsVarList` via `updateList`. -/
theorem existsVarList_iff (xs : List Var) (P : Assertion) (s : State) :
    existsVarList xs P s ↔ ∃ vs : List ℕ, vs.length = xs.length ∧ P (updateList s xs vs) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨vs, hlen, hP⟩ => by
      cases vs with | nil => exact hP | cons _ _ => simp at hlen⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨v, h⟩
      obtain ⟨vs, hlen, hP⟩ := (ih (s.update x v)).mp h
      exact ⟨v :: vs, by simpa using hlen, hP⟩
    · rintro ⟨vs, hlen, hP⟩
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
        exact ⟨v, (ih (s.update x v)).mpr ⟨vs, by simpa using hlen, hP⟩⟩

/-- Pointwise characterization of `forallVarList` via `updateList`. -/
theorem forallVarList_iff (xs : List Var) (P : Assertion) (s : State) :
    forallVarList xs P s ↔ ∀ vs : List ℕ, vs.length = xs.length → P (updateList s xs vs) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h vs hlen => by cases vs with | nil => exact h | cons _ _ => simp at hlen,
           fun h => h [] rfl⟩
  | cons x xs ih =>
    constructor
    · intro h vs hlen
      cases vs with
      | nil => simp at hlen
      | cons v vs => exact (ih (s.update x v)).mp (h v) vs (by simpa using hlen)
    · intro h v
      exact (ih (s.update x v)).mpr (fun vs hlen => h (v :: vs) (by simpa using hlen))

/-- `IsFOClosed` preserves `existsVarList`. -/
theorem IsFOClosed.mem_existsVarList {ℒ : Set Assertion} (hFO : IsFOClosed ℒ)
    (xs : List Var) {P : Assertion} (hP : P ∈ ℒ) : existsVarList xs P ∈ ℒ := by
  induction xs with
  | nil => exact hP
  | cons x xs ih => exact hFO.mem_existsVar x ih

/-- `IsFOClosed` preserves `forallVarList`. -/
theorem IsFOClosed.mem_forallVarList {ℒ : Set Assertion} (hFO : IsFOClosed ℒ)
    (xs : List Var) {P : Assertion} (hP : P ∈ ℒ) : forallVarList xs P ∈ ℒ := by
  induction xs with
  | nil => exact hP
  | cons x xs ih => exact hFO.mem_forallVar x ih

/-- Iterated variable-to-variable substitution `substVarList [(x₀, y₀), ...] Q`. -/
def substVarList : List (Var × Var) → Assertion → Assertion
  | [], Q => Q
  | (x, y) :: rest, Q => substAssn (substVarList rest Q) x (.var y)

/-- `IsAssertionLang` preserves `substVarList`. -/
theorem IsAssertionLang.mem_substVarList {ℒ : Set Assertion} (hℒ : IsAssertionLang ℒ)
    (pairs : List (Var × Var)) {Q : Assertion} (hQ : Q ∈ ℒ) :
    substVarList pairs Q ∈ ℒ := by
  induction pairs with
  | nil => exact hQ
  | cons p rest ih => exact hℒ.mem_subst ih p.1 (.var p.2)

/-- Evaluating `substVarList (List.zip lhs rhs) Q s` when every `lhs` variable is disjoint from
every `rhs` variable equals `Q (updateList s lhs (rhs.map s))`. -/
theorem substVarList_zip_eval (lhs rhs : List Var) (Q : Assertion) (s : State)
    (hLen : lhs.length = rhs.length)
    (hDisj : ∀ x ∈ lhs, ∀ y ∈ rhs, x ≠ y) :
    substVarList (List.zip lhs rhs) Q s = Q (updateList s lhs (rhs.map s)) := by
  induction lhs generalizing rhs s with
  | nil =>
    cases rhs with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons x xs ih =>
    cases rhs with
    | nil => simp at hLen
    | cons y ys =>
      have hLen' : xs.length = ys.length := by simpa using hLen
      have hDisj' : ∀ u ∈ xs, ∀ v ∈ ys, u ≠ v :=
        fun u hu v hv => hDisj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem y hv)
      have hMapEq : ys.map (s.update x (s y)) = ys.map s := by
        apply List.map_congr_left
        intro v hv
        have hne : v ≠ x := (hDisj x List.mem_cons_self v (List.mem_cons_of_mem y hv)).symm
        exact State.update_ne s hne (s y)
      simp only [List.zip_cons_cons, substVarList, substAssn, aEval, List.map_cons, updateList]
      rw [ih ys (s.update x (s y)) hLen' hDisj', hMapEq]

/-- Finite conjunction asserting pointwise equality `s (xs[i]) = s (ys[i])` for paired lists. -/
def eqVarList : List (Var × Var) → Assertion
  | [] => trueAssn
  | (x, y) :: rest => andAssn (bAssn (.eq (.var x) (.var y))) (eqVarList rest)

/-- `eqVarList pairs` belongs to any `IsAssertionLang ℒ`. -/
theorem IsAssertionLang.mem_eqVarList {ℒ : Set Assertion} (hℒ : IsAssertionLang ℒ)
    (pairs : List (Var × Var)) : eqVarList pairs ∈ ℒ := by
  induction pairs with
  | nil => exact hℒ.mem_true
  | cons p rest ih => exact hℒ.mem_and (hℒ.mem_bAssn (.eq (.var p.1) (.var p.2))) ih

/-- Pointwise characterization of `eqVarList (List.zip xs ys)`. -/
theorem eqVarList_zip_iff (xs ys : List Var) (hLen : xs.length = ys.length) (s : State) :
    eqVarList (List.zip xs ys) s ↔ ∀ i (hi : i < xs.length), s xs[i] = s (ys[i]'(by omega)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [eqVarList, trueAssn]
    | cons _ _ => simp at hLen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLen
    | cons y ys =>
      have hLen' : xs.length = ys.length := by simpa using hLen
      simp only [List.zip_cons_cons, eqVarList, andAssn, bAssn, bEval, aEval]
      rw [ih ys hLen']
      constructor
      · rintro ⟨hxy, hrest⟩ i hi
        cases i with
        | zero => exact of_decide_eq_true hxy
        | succ i => exact hrest i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact ⟨decide_eq_true (h 0 (Nat.zero_lt_succ _)), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

/-- Helper producing `m` fresh variables starting at `base`: `[base, base + 1, ..., base + m - 1]`. -/
def freshVars (base m : ℕ) : List Var :=
  (List.range m).map (fun i => base + i)

/-- Length of `freshVars base m`. -/
@[simp] theorem freshVars_length (base m : ℕ) : (freshVars base m).length = m := by
  simp [freshVars]

/-- Element lookup for `freshVars base m`. -/
@[simp] theorem freshVars_getElem (base m i : ℕ) (hi : i < (freshVars base m).length) :
    (freshVars base m)[i] = base + i := by
  simp [freshVars]

/-- Every variable in `freshVars base m` is at least `base`. -/
theorem freshVars_ge (base m : ℕ) {v : ℕ} (hv : v ∈ freshVars base m) : base ≤ v := by
  simp only [freshVars, List.mem_map, List.mem_range] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact Nat.le_add_right base i

/-- `freshVars base m` has no duplicates. -/
theorem freshVars_nodup (base m : ℕ) : (freshVars base m).Nodup := by
  unfold freshVars
  exact List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range

/-- Strict upper bound for all variables in a finite set `S`: every `x ∈ S` satisfies `x < bound`. -/
def freshBase (S : Finset Var) : ℕ :=
  S.sup id + 1

/-- Every element of `S` is strictly below `freshBase S`. -/
theorem lt_freshBase {S : Finset Var} {x : ℕ} (hx : x ∈ S) : x < freshBase S :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)

/-- Any variable `v ≥ freshBase S` does not belong to `S`. -/
theorem not_mem_of_freshBase_le {S : Finset Var} {v : ℕ} (hv : freshBase S ≤ v) : v ∉ S :=
  fun h => Nat.not_lt_of_ge hv (lt_freshBase h)

/-- Any variable `v ≥ freshBase S` is distinct from every `x ∈ S`. -/
theorem ne_of_freshBase_le {S : Finset Var} {x v : ℕ} (hx : x ∈ S) (hv : freshBase S ≤ v) :
    v ≠ x :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_freshBase hx) hv)

/-- Mapping `State.update s z v` over a list `xs` not containing `z` equals `xs.map s`. -/
private theorem map_update_of_not_mem (s : State) (xs : List Var) {z : Var}
    (hz : z ∉ xs) (v : ℕ) : xs.map (State.update s z v) = xs.map s := by
  apply List.map_congr_left
  intro y hy
  have hne : y ≠ z := fun e => hz (e ▸ hy)
  exact State.update_ne s hne v

/-- Updating a store at `z ∉ S` leaves every `x ∈ S` unchanged. -/
private theorem state_update_ne_of_not_mem (s : State) {S : Finset Var} {z x : Var}
    (hz : z ∉ S) (hx : x ∈ S) (v : ℕ) : State.update s z v x = s x := by
  have hne : x ≠ z := fun e => hz (e ▸ hx)
  exact State.update_ne s hne v

/-- **Equivalence of Cook's `wlp`-Expressiveness and `sp`-Expressiveness:**
For any first-order-closed assertion language `ℒ`, `IsExpressive ℒ` holds if and only if
`IsSPExpressive ℒ` holds. -/
theorem isExpressive_iff_isSPExpressive {ℒ : Set Assertion} (hFO : IsFOClosed ℒ) :
    IsExpressive ℒ ↔ IsSPExpressive ℒ := by
  constructor
  · intro hWlp P c hP
    obtain ⟨SP, hSP⟩ := hFO.finite_support hP
    let A : List Var := (assignedVars c).toList
    let base : ℕ := freshBase (SP ∪ varsS c)
    let sh : List Var := freshVars base A.length
    have hANodup : A.Nodup := Finset.nodup_toList _
    have hShLen : sh.length = A.length := freshVars_length base A.length
    have hShNotIn : ∀ v ∈ sh, v ∉ SP ∧ v ∉ varsS c := by
      intro v hv
      have hge : freshBase (SP ∪ varsS c) ≤ v := freshVars_ge base A.length hv
      have hnu : v ∉ SP ∪ varsS c := not_mem_of_freshBase_le hge
      exact ⟨fun h => hnu (Finset.mem_union_left _ h), fun h => hnu (Finset.mem_union_right _ h)⟩
    have hDisj : ∀ x ∈ sh, ∀ y ∈ A, x ≠ y := by
      intro x hx y hy
      have hnot := (hShNotIn x hx).2
      have hyV : y ∈ varsS c := assignedVars_subset_varsS c (Finset.mem_toList.mp hy)
      intro heq; subst heq; exact hnot hyV
    let Rsh : Assertion := eqVarList (List.zip A sh)
    have hRsh : Rsh ∈ ℒ := hFO.toIsAssertionLang.mem_eqVarList (List.zip A sh)
    let inner : Assertion := andAssn P (notAssn (wlp c (notAssn Rsh)))
    have hInner : inner ∈ ℒ :=
      hFO.mem_and hP (hFO.mem_not (hWlp c (notAssn Rsh) (hFO.mem_not hRsh)))
    let Ψ : Assertion := substVarList (List.zip sh A) (existsVarList A inner)
    have hΨ : Ψ ∈ ℒ :=
      hFO.toIsAssertionLang.mem_substVarList (List.zip sh A) (hFO.mem_existsVarList A hInner)
    have hEq : sp P c = Ψ := by
      funext t
      refine propext ?_
      change sp P c t ↔ substVarList (List.zip sh A) (existsVarList A inner) t
      rw [substVarList_zip_eval sh A (existsVarList A inner) t hShLen hDisj,
          existsVarList_iff]
      set t₁ : State := updateList t sh (A.map t)
      have ht₁_sh : ∀ i (hi : i < A.length), t₁ (sh[i]'(by omega)) = t A[i] := by
        intro i hi
        have hlenM : (A.map t).length = sh.length := by rw [List.length_map, hShLen]
        have hiSh : i < sh.length := by rw [hShLen]; exact hi
        have h1 := updateList_getElem t (freshVars_nodup base A.length) hlenM i hiSh
        simpa [t₁, sh] using h1
      have ht₁_out : ∀ y, y ∉ sh → t₁ y = t y :=
        fun y hy => updateList_of_not_mem t sh (A.map t) hy
      constructor
      · rintro ⟨s, hPs, hStep⟩
        refine ⟨A.map s, List.length_map s, ?_⟩
        set s₁ : State := updateList t₁ A (A.map s)
        have hs₁_agree : ∀ y, y ∉ sh → s₁ y = s y := by
          intro y hy
          dsimp only [s₁]
          by_cases hyA : y ∈ A
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
            rw [updateList_getElem t₁ hANodup (List.length_map s) i hi]
            simp
          · rw [updateList_of_not_mem t₁ A (A.map s) hyA, ht₁_out y hy]
            exact bigStep_frame hStep y (fun ha => hyA (Finset.mem_toList.mpr ha))
        have hPs₁ : P s₁ := (hSP s₁ s (fun x hx => hs₁_agree x (fun hs => (hShNotIn x hs).1 hx))).mpr hPs
        refine ⟨hPs₁, ?_⟩
        obtain ⟨t', ht'Step, ht'Eq⟩ :=
          bigStep_coincidence hStep (fun x hx => (hs₁_agree x (fun hs => (hShNotIn x hs).2 hx)).symm)
        intro hW
        apply hW t' ht'Step
        dsimp only [Rsh]
        rw [eqVarList_zip_iff A sh hShLen.symm]
        intro i hi
        have hAiV : A[i] ∈ varsS c := assignedVars_subset_varsS c (Finset.mem_toList.mp (List.getElem_mem hi))
        have hShNotA : sh[i]'(by omega) ∉ assignedVars c :=
          fun ha => (hShNotIn _ (List.getElem_mem (by omega))).2 (assignedVars_subset_varsS c ha)
        have hShNotMemA : sh[i]'(by omega) ∉ A :=
          fun ha => hShNotA (Finset.mem_toList.mp ha)
        rw [← ht'Eq A[i] hAiV, bigStep_frame ht'Step _ hShNotA]
        dsimp only [s₁]
        rw [updateList_of_not_mem t₁ A (A.map s) hShNotMemA, ht₁_sh i hi]
      · rintro ⟨vs, hLen, hPs₁, hNotW⟩
        set s₁ : State := updateList t₁ A vs
        set s : State := updateList t A vs
        have hs_agree : ∀ y, y ∉ sh → s₁ y = s y := by
          intro y hy
          dsimp only [s₁, s]
          by_cases hyA : y ∈ A
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
            rw [updateList_getElem t₁ hANodup hLen i hi,
                updateList_getElem t hANodup hLen i hi]
          · rw [updateList_of_not_mem t₁ A vs hyA,
                updateList_of_not_mem t A vs hyA, ht₁_out y hy]
        have hPs : P s := (hSP s₁ s (fun x hx => hs_agree x (fun hs => (hShNotIn x hs).1 hx))).mp hPs₁
        have hex : ∃ t', BigStep c s₁ t' ∧ Rsh t' := by
          by_contra hno
          apply hNotW
          intro t' ht' hR
          exact hno ⟨t', ht', hR⟩
        obtain ⟨t', ht'Step, hR'⟩ := hex
        obtain ⟨t₂, ht₂Step, ht₂Eq⟩ :=
          bigStep_coincidence ht'Step (fun x hx => hs_agree x (fun hs => (hShNotIn x hs).2 hx))
        have ht₂_eq : t₂ = t := by
          funext y
          by_cases hyA : y ∈ A
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
            have hAiV : A[i] ∈ varsS c :=
              assignedVars_subset_varsS c (Finset.mem_toList.mp (List.getElem_mem hi))
            have hShNotA : sh[i]'(by omega) ∉ assignedVars c :=
              fun ha => (hShNotIn _ (List.getElem_mem (by omega))).2 (assignedVars_subset_varsS c ha)
            have hShNotMemA : sh[i]'(by omega) ∉ A :=
              fun ha => hShNotA (Finset.mem_toList.mp ha)
            have hReq := (eqVarList_zip_iff A sh hShLen.symm t').mp hR' i hi
            rw [← ht₂Eq A[i] hAiV, hReq, bigStep_frame ht'Step _ hShNotA]
            dsimp only [s₁]
            rw [updateList_of_not_mem t₁ A vs hShNotMemA, ht₁_sh i hi]
          · have hnotA : y ∉ assignedVars c := fun ha => hyA (Finset.mem_toList.mpr ha)
            rw [bigStep_frame ht₂Step y hnotA]
            dsimp only [s]
            rw [updateList_of_not_mem t A vs hyA]
        exact ⟨s, hPs, ht₂_eq ▸ ht₂Step⟩
    rw [hEq]
    exact hΨ
  · intro hSp c Q hQ
    obtain ⟨SQ, hSQ⟩ := hFO.finite_support hQ
    let A : List Var := (assignedVars c).toList
    let base : ℕ := freshBase (SQ ∪ varsS c)
    let sh : List Var := freshVars base A.length
    have hANodup : A.Nodup := Finset.nodup_toList _
    have hShLen : sh.length = A.length := freshVars_length base A.length
    have hShNotIn : ∀ v ∈ sh, v ∉ SQ ∧ v ∉ varsS c := by
      intro v hv
      have hge : freshBase (SQ ∪ varsS c) ≤ v := freshVars_ge base A.length hv
      have hnu : v ∉ SQ ∪ varsS c := not_mem_of_freshBase_le hge
      exact ⟨fun h => hnu (Finset.mem_union_left _ h), fun h => hnu (Finset.mem_union_right _ h)⟩
    have hDisj : ∀ x ∈ sh, ∀ y ∈ A, x ≠ y := by
      intro x hx y hy
      have hnot := (hShNotIn x hx).2
      have hyV : y ∈ varsS c := assignedVars_subset_varsS c (Finset.mem_toList.mp hy)
      intro heq; subst heq; exact hnot hyV
    let Rsh : Assertion := eqVarList (List.zip A sh)
    have hRsh : Rsh ∈ ℒ := hFO.toIsAssertionLang.mem_eqVarList (List.zip A sh)
    let inner : Assertion := impAssn (sp Rsh c) Q
    have hInner : inner ∈ ℒ := hFO.toIsAssertionLang.mem_imp (hSp Rsh c hRsh) hQ
    let Φ : Assertion := substVarList (List.zip sh A) (forallVarList A inner)
    have hΦ : Φ ∈ ℒ :=
      hFO.toIsAssertionLang.mem_substVarList (List.zip sh A) (hFO.mem_forallVarList A hInner)
    have hEq : wlp c Q = Φ := by
      funext s
      refine propext ?_
      change wlp c Q s ↔ substVarList (List.zip sh A) (forallVarList A inner) s
      rw [substVarList_zip_eval sh A (forallVarList A inner) s hShLen hDisj,
          forallVarList_iff]
      set s₁ : State := updateList s sh (A.map s)
      have hs₁_sh : ∀ i (hi : i < A.length), s₁ (sh[i]'(by omega)) = s A[i] := by
        intro i hi
        have hlenM : (A.map s).length = sh.length := by rw [List.length_map, hShLen]
        have hiSh : i < sh.length := by rw [hShLen]; exact hi
        have h1 := updateList_getElem s (freshVars_nodup base A.length) hlenM i hiSh
        simpa [s₁, sh] using h1
      have hs₁_out : ∀ y, y ∉ sh → s₁ y = s y :=
        fun y hy => updateList_of_not_mem s sh (A.map s) hy
      constructor
      · intro hW vs hLen ⟨s', hR', hStep'⟩
        set t₁ : State := updateList s₁ A vs
        have hs'_agree : ∀ x ∈ varsS c, s' x = s x := by
          intro x hx
          by_cases hxA : x ∈ A
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
            have hShNotA : sh[i]'(by omega) ∉ assignedVars c :=
              fun ha => (hShNotIn _ (List.getElem_mem (by omega))).2 (assignedVars_subset_varsS c ha)
            have hShNotMemA : sh[i]'(by omega) ∉ A :=
              fun ha => hShNotA (Finset.mem_toList.mp ha)
            have hReq := (eqVarList_zip_iff A sh hShLen.symm s').mp hR' i hi
            rw [hReq, ← bigStep_frame hStep' _ hShNotA]
            dsimp only [t₁]
            rw [updateList_of_not_mem s₁ A vs hShNotMemA, hs₁_sh i hi]
          · have hnotA : x ∉ assignedVars c := fun ha => hxA (Finset.mem_toList.mpr ha)
            have hxNotSh : x ∉ sh := fun hs => (hShNotIn x hs).2 hx
            rw [← bigStep_frame hStep' x hnotA]
            dsimp only [t₁]
            rw [updateList_of_not_mem s₁ A vs hxA, hs₁_out x hxNotSh]
        obtain ⟨t, htStep, htEq⟩ := bigStep_coincidence hStep' hs'_agree
        have ht_agree_Q : ∀ x ∈ SQ, t x = t₁ x := by
          intro x hx
          have hxNotSh : x ∉ sh := fun hs => (hShNotIn x hs).1 hx
          by_cases hxA : x ∈ A
          · have hxV : x ∈ varsS c := assignedVars_subset_varsS c (Finset.mem_toList.mp hxA)
            exact (htEq x hxV).symm
          · have hnotA : x ∉ assignedVars c := fun ha => hxA (Finset.mem_toList.mpr ha)
            rw [bigStep_frame htStep x hnotA]
            dsimp only [t₁]
            rw [updateList_of_not_mem s₁ A vs hxA, hs₁_out x hxNotSh]
        exact (hSQ t t₁ ht_agree_Q).mp (hW t htStep)
      · intro hAll t hStep
        have hvs := hAll (A.map t) (List.length_map t)
        set t₁ : State := updateList s₁ A (A.map t)
        have ht₁_agree : ∀ y, y ∉ sh → t₁ y = t y := by
          intro y hy
          dsimp only [t₁]
          by_cases hyA : y ∈ A
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
            rw [updateList_getElem s₁ hANodup (List.length_map t) i hi]
            simp
          · have hnotA : y ∉ assignedVars c := fun ha => hyA (Finset.mem_toList.mpr ha)
            rw [updateList_of_not_mem s₁ A (A.map t) hyA, hs₁_out y hy,
                bigStep_frame hStep y hnotA]
        obtain ⟨t', ht'Step, ht'Eq⟩ :=
          bigStep_coincidence hStep (fun x hx => (hs₁_out x (fun hs => (hShNotIn x hs).2 hx)).symm)
        have ht'_eq : t' = t₁ := by
          funext y
          by_cases hyA : y ∈ A
          · have hyV : y ∈ varsS c := assignedVars_subset_varsS c (Finset.mem_toList.mp hyA)
            have hyNotSh : y ∉ sh := fun hs => (hShNotIn y hs).2 hyV
            rw [← ht'Eq y hyV, ht₁_agree y hyNotSh]
          · have hnotA : y ∉ assignedVars c := fun ha => hyA (Finset.mem_toList.mpr ha)
            rw [bigStep_frame ht'Step y hnotA]
            dsimp only [t₁]
            rw [updateList_of_not_mem s₁ A (A.map t) hyA]
        have hRs₁ : Rsh s₁ := by
          dsimp only [Rsh]
          rw [eqVarList_zip_iff A sh hShLen.symm]
          intro i hi
          have hAiNotSh : A[i] ∉ sh :=
            fun hs => (hShNotIn _ hs).2
              (assignedVars_subset_varsS c (Finset.mem_toList.mp (List.getElem_mem hi)))
          rw [hs₁_out _ hAiNotSh, hs₁_sh i hi]
        have hQt₁ : Q t₁ := hvs ⟨s₁, hRs₁, ht'_eq ▸ ht'Step⟩
        exact (hSQ t₁ t (fun x hx => ht₁_agree x (fun hs => (hShNotIn x hs).1 hx))).mp hQt₁
    rw [hEq]
    exact hΦ

/-- **Cook's Original 1978 Relative Completeness Formulation (via `sp`-Expressiveness):**
Any first-order-closed assertion language `ℒ` satisfying `IsSPExpressive ℒ` is relatively complete
for partial correctness. -/
theorem cook78_relative_completeness_sp {ℒ : Set Assertion}
    (hFO : IsFOClosed ℒ) (hSP : IsSPExpressive ℒ)
    {P Q : Assertion} {c : Stmt}
    (hP : P ∈ ℒ) (hQ : Q ∈ ℒ) (hVal : ValidTriple P c Q) :
    HoareProvable ℒ P c Q :=
  cook78_relative_completeness hFO.toIsAssertionLang
    ((isExpressive_iff_isSPExpressive hFO).mpr hSP) hP hQ hVal

/-! ## Section 5: Concrete First-Order Arithmetic (`ℒ_FO`) and Gödel Sequence Coding -/

/-- First-order arithmetic terms over `ℕ` (`0`, `1`, variables, `+`, `*`). -/
inductive FOTerm : Type where
  | zero : FOTerm
  | one : FOTerm
  | var (x : Var) : FOTerm
  | add (t₁ t₂ : FOTerm) : FOTerm
  | mul (t₁ t₂ : FOTerm) : FOTerm
  deriving DecidableEq, Repr

/-- Standard evaluation of a first-order arithmetic term in store `s`. -/
@[simp] def FOTerm.eval : FOTerm → State → ℕ
  | .zero, _ => 0
  | .one, _ => 1
  | .var x, s => s x
  | .add t₁ t₂, s => t₁.eval s + t₂.eval s
  | .mul t₁ t₂, s => t₁.eval s * t₂.eval s

/-- Finite set of free variables in a first-order term. -/
def FOTerm.freeVars : FOTerm → Finset Var
  | .zero => ∅
  | .one => ∅
  | .var x => {x}
  | .add t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .mul t₁ t₂ => t₁.freeVars ∪ t₂.freeVars

/-- Term evaluation depends only on its free variables. -/
theorem FOTerm.eval_agree {t : FOTerm} {s₁ s₂ : State}
    (h : ∀ x ∈ t.freeVars, s₁ x = s₂ x) : t.eval s₁ = t.eval s₂ := by
  induction t with
  | zero => rfl
  | one => rfl
  | var x => exact h x (by simp [FOTerm.freeVars])
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [FOTerm.eval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [FOTerm.eval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]

/-- First-order arithmetic numeral term for a natural number `n`. -/
def FOTerm.numeral : ℕ → FOTerm
  | 0 => .zero
  | n + 1 => .add (FOTerm.numeral n) .one

/-- Numeral terms evaluate to their natural-number value independently of the store. -/
@[simp] theorem FOTerm.eval_numeral (n : ℕ) (s : State) :
    (FOTerm.numeral n).eval s = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [FOTerm.numeral, ih]

/-- First-order arithmetic formulas over `ℕ` (`=`, `¬`, `∧`, `∃`). -/
inductive FOFormula : Type where
  | eq (t₁ t₂ : FOTerm) : FOFormula
  | not (φ : FOFormula) : FOFormula
  | and (φ₁ φ₂ : FOFormula) : FOFormula
  | ex (x : Var) (φ : FOFormula) : FOFormula
  deriving DecidableEq, Repr

/-- Standard satisfaction semantics of first-order arithmetic over `ℕ`. -/
@[simp] def FOFormula.eval : FOFormula → State → Prop
  | .eq t₁ t₂, s => t₁.eval s = t₂.eval s
  | .not φ, s => ¬ φ.eval s
  | .and φ₁ φ₂, s => φ₁.eval s ∧ φ₂.eval s
  | .ex x φ, s => ∃ v : ℕ, φ.eval (s.update x v)

/-- Finite set of free variables in a first-order formula. -/
def FOFormula.freeVars : FOFormula → Finset Var
  | .eq t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .not φ => φ.freeVars
  | .and φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars
  | .ex x φ => φ.freeVars.erase x

/-- Formula truth depends only on its free variables. -/
theorem FOFormula.eval_agree {φ : FOFormula} {s₁ s₂ : State}
    (h : ∀ x ∈ φ.freeVars, s₁ x = s₂ x) : φ.eval s₁ ↔ φ.eval s₂ := by
  induction φ generalizing s₁ s₂ with
  | eq t₁ t₂ =>
    simp only [FOFormula.eval]
    rw [FOTerm.eval_agree (fun x hx => h x (Finset.mem_union_left _ hx)),
        FOTerm.eval_agree (fun x hx => h x (Finset.mem_union_right _ hx))]
  | not φ ih =>
    simp only [FOFormula.eval]
    exact not_congr (ih h)
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [FOFormula.eval]
    exact and_congr
      (ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)))
      (ih₂ (fun x hx => h x (Finset.mem_union_right _ hx)))
  | ex x φ ih =>
    simp only [FOFormula.eval]
    apply exists_congr
    intro v
    apply ih
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [State.update_ne _ hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

/-- The set `ℒ_FO` of all first-order arithmetically definable assertions over `ℕ`. -/
def ℒ_FO : Set Assertion := Set.range FOFormula.eval

/-- Helper: `trueAssn ∈ ℒ_FO`. -/
theorem fo_mem_true : trueAssn ∈ ℒ_FO :=
  ⟨.eq .zero .zero, by funext s; simp [trueAssn]⟩

/-- Helper: `falseAssn ∈ ℒ_FO`. -/
theorem fo_mem_false : falseAssn ∈ ℒ_FO :=
  ⟨.not (.eq .zero .zero), by funext s; simp [falseAssn]⟩

/-- Helper: `ℒ_FO` is closed under negation. -/
theorem fo_mem_not {P : Assertion} (hP : P ∈ ℒ_FO) : notAssn P ∈ ℒ_FO := by
  obtain ⟨φ, rfl⟩ := hP
  exact ⟨.not φ, rfl⟩

/-- Helper: `ℒ_FO` is closed under conjunction. -/
theorem fo_mem_and {P Q : Assertion} (hP : P ∈ ℒ_FO) (hQ : Q ∈ ℒ_FO) : andAssn P Q ∈ ℒ_FO := by
  obtain ⟨φ, rfl⟩ := hP
  obtain ⟨ψ, rfl⟩ := hQ
  exact ⟨.and φ ψ, rfl⟩

/-- Helper: `ℒ_FO` is closed under disjunction. -/
theorem fo_mem_or {P Q : Assertion} (hP : P ∈ ℒ_FO) (hQ : Q ∈ ℒ_FO) : orAssn P Q ∈ ℒ_FO := by
  have heq : orAssn P Q = notAssn (andAssn (notAssn P) (notAssn Q)) := by
    funext s
    exact propext (by simp [orAssn, notAssn, andAssn]; tauto)
  rw [heq]
  exact fo_mem_not (fo_mem_and (fo_mem_not hP) (fo_mem_not hQ))

/-- Helper: `ℒ_FO` is closed under implication. -/
theorem fo_mem_imp {P Q : Assertion} (hP : P ∈ ℒ_FO) (hQ : Q ∈ ℒ_FO) : impAssn P Q ∈ ℒ_FO := by
  have heq : impAssn P Q = orAssn (notAssn P) Q := by
    funext s; exact propext imp_iff_not_or
  rw [heq]
  exact fo_mem_or (fo_mem_not hP) hQ

/-- Helper: `ℒ_FO` is closed under existential quantification over any variable `x`. -/
theorem fo_mem_existsVar (x : Var) {P : Assertion} (hP : P ∈ ℒ_FO) : existsVar x P ∈ ℒ_FO := by
  obtain ⟨φ, rfl⟩ := hP
  exact ⟨.ex x φ, rfl⟩

/-- Helper: `ℒ_FO` is closed under universal quantification over any variable `x`. -/
theorem fo_mem_forallVar (x : Var) {P : Assertion} (hP : P ∈ ℒ_FO) : forallVar x P ∈ ℒ_FO := by
  have heq : forallVar x P = notAssn (existsVar x (notAssn P)) := by
    funext s; exact propext (by simp [forallVar, notAssn, existsVar])
  rw [heq]
  exact fo_mem_not (fo_mem_existsVar x (fo_mem_not hP))

/-- Term equality `t₁ = t₂` belongs to `ℒ_FO`. -/
theorem fo_mem_term_eq (t₁ t₂ : FOTerm) : (fun s => t₁.eval s = t₂.eval s) ∈ ℒ_FO :=
  ⟨.eq t₁ t₂, rfl⟩

/-- Term inequality `t₁ ≤ t₂` belongs to `ℒ_FO` (`∃ z, t₁ + z = t₂`). -/
theorem fo_mem_term_le (t₁ t₂ : FOTerm) : (fun s => t₁.eval s ≤ t₂.eval s) ∈ ℒ_FO := by
  let z : ℕ := freshBase (t₁.freeVars ∪ t₂.freeVars)
  have hz₁ : z ∉ t₁.freeVars := fun h =>
    not_mem_of_freshBase_le (Nat.le_refl z) (Finset.mem_union_left t₂.freeVars h)
  have hz₂ : z ∉ t₂.freeVars := fun h =>
    not_mem_of_freshBase_le (Nat.le_refl z) (Finset.mem_union_right t₁.freeVars h)
  refine ⟨.ex z (.eq (.add t₁ (.var z)) t₂), ?_⟩
  funext s
  apply propext
  simp only [FOFormula.eval, FOTerm.eval, State.update_eq]
  have h1 : ∀ v, t₁.eval (s.update z v) = t₁.eval s :=
    fun v => FOTerm.eval_agree (fun x hx => State.update_ne s (fun h => by subst h; exact hz₁ hx) v)
  have h2 : ∀ v, t₂.eval (s.update z v) = t₂.eval s :=
    fun v => FOTerm.eval_agree (fun x hx => State.update_ne s (fun h => by subst h; exact hz₂ hx) v)
  simp only [h1, h2]
  exact ⟨fun ⟨v, hv⟩ => by omega, fun hle => ⟨t₂.eval s - t₁.eval s, by omega⟩⟩

/-- Strict term inequality `t₁ < t₂` belongs to `ℒ_FO` (`t₁ + 1 ≤ t₂`). -/
theorem fo_mem_term_lt (t₁ t₂ : FOTerm) : (fun s => t₁.eval s < t₂.eval s) ∈ ℒ_FO := by
  have heq : (fun s => t₁.eval s < t₂.eval s) = (fun s => (FOTerm.add t₁ .one).eval s ≤ t₂.eval s) := by
    funext s; exact propext (by simp [FOTerm.eval]; omega)
  rw [heq]
  exact fo_mem_term_le (.add t₁ .one) t₂

/-- Combinator lifting a first-order relation on `(aEval a₁ s, aEval a₂ s)` into `ℒ_FO` given
graphs of `a₁` and `a₂`. -/
private theorem fo_mem_aExpr_pair_rel {a₁ a₂ : AExpr}
    (h₁ : ∀ u, (fun s => aEval a₁ s = s u) ∈ ℒ_FO)
    (h₂ : ∀ v, (fun s => aEval a₂ s = s v) ∈ ℒ_FO)
    (extra : Finset Var)
    (R : Var → Var → Assertion)
    (hR_fo : ∀ u v, u ∉ extra → v ∉ extra → u ≠ v → R u v ∈ ℒ_FO)
    (P : Assertion)
    (hEquiv : ∀ s u v, u ∉ extra → v ∉ extra → u ∉ varsA a₁ → u ∉ varsA a₂ →
      v ∉ varsA a₁ → v ∉ varsA a₂ → u ≠ v →
      (P s ↔ R u v ((s.update u (aEval a₁ s)).update v (aEval a₂ s)))) :
    P ∈ ℒ_FO := by
  let u : ℕ := freshBase (extra ∪ (varsA a₁ ∪ varsA a₂))
  let v : ℕ := u + 1
  have huv : u ≠ v := Nat.ne_of_lt (Nat.lt_succ_self u)
  have hu_all : u ∉ extra ∪ (varsA a₁ ∪ varsA a₂) := not_mem_of_freshBase_le (Nat.le_refl u)
  have hv_all : v ∉ extra ∪ (varsA a₁ ∪ varsA a₂) := not_mem_of_freshBase_le (Nat.le_succ u)
  have hu_ex : u ∉ extra := fun h => hu_all (Finset.mem_union_left _ h)
  have hv_ex : v ∉ extra := fun h => hv_all (Finset.mem_union_left _ h)
  have hu1 : u ∉ varsA a₁ := fun h => hu_all (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hu2 : u ∉ varsA a₂ := fun h => hu_all (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hv1 : v ∉ varsA a₁ := fun h => hv_all (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hv2 : v ∉ varsA a₂ := fun h => hv_all (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hEq : P =
      existsVar u (existsVar v (andAssn (andAssn (fun s => aEval a₁ s = s u)
        (fun s => aEval a₂ s = s v)) (R u v))) := by
    funext s
    apply propext
    rw [hEquiv s u v hu_ex hv_ex hu1 hu2 hv1 hv2 huv]
    simp only [existsVar, andAssn, State.update_eq, State.update_ne _ huv]
    have ha1 : ∀ vu vv, aEval a₁ ((s.update u vu).update v vv) = aEval a₁ s := fun vu vv =>
      aEval_agree (fun x hx => by
        rw [State.update_ne _ (fun e => by subst e; exact hv1 hx),
            State.update_ne _ (fun e => by subst e; exact hu1 hx)])
    have ha2 : ∀ vu vv, aEval a₂ ((s.update u vu).update v vv) = aEval a₂ s := fun vu vv =>
      aEval_agree (fun x hx => by
        rw [State.update_ne _ (fun e => by subst e; exact hv2 hx),
            State.update_ne _ (fun e => by subst e; exact hu2 hx)])
    simp only [ha1, ha2]
    exact ⟨fun hR => ⟨aEval a₁ s, aEval a₂ s, ⟨rfl, rfl⟩, hR⟩,
           fun ⟨vu, vv, ⟨h1, h2⟩, hR⟩ => h1 ▸ h2 ▸ hR⟩
  rw [hEq]
  exact fo_mem_existsVar u (fo_mem_existsVar v
    (fo_mem_and (fo_mem_and (h₁ u) (h₂ v)) (hR_fo u v hu_ex hv_ex huv)))

/-- Every `AExpr` evaluation graph `aEval a s = s z` belongs to `ℒ_FO`. -/
theorem fo_mem_aExpr_graph (a : AExpr) (z : Var) :
    (fun s => aEval a s = s z) ∈ ℒ_FO := by
  induction a generalizing z with
  | const n =>
    have heq : (fun s : State => aEval (.const n) s = s z) =
        (fun s => (FOTerm.numeral n).eval s = (FOTerm.var z).eval s) := by
      funext s; simp
    rw [heq]
    exact fo_mem_term_eq (FOTerm.numeral n) (.var z)
  | var x =>
    exact fo_mem_term_eq (.var x) (.var z)
  | add a₁ a₂ ih₁ ih₂ =>
    refine fo_mem_aExpr_pair_rel ih₁ ih₂ {z}
      (fun u v s => (FOTerm.add (.var u) (.var v)).eval s = (FOTerm.var z).eval s)
      (fun u v _ _ _ => fo_mem_term_eq (.add (.var u) (.var v)) (.var z))
      (fun s => aEval (.add a₁ a₂) s = s z) ?_
    intro s u v huz hvz _ _ _ _ huv
    have hzu : z ≠ u := fun h => huz (h ▸ Finset.mem_singleton_self z)
    have hzv : z ≠ v := fun h => hvz (h ▸ Finset.mem_singleton_self z)
    simp [aEval, FOTerm.eval, State.update_ne _ huv, State.update_ne _ hzu, State.update_ne _ hzv]
  | sub a₁ a₂ ih₁ ih₂ =>
    let subRel : Var → Var → Assertion := fun u v =>
      orAssn
        (fun s => (FOTerm.add (.var v) (.var z)).eval s = (FOTerm.var u).eval s)
        (andAssn (fun s => (FOTerm.var u).eval s < (FOTerm.var v).eval s)
                 (fun s => (FOTerm.var z).eval s = FOTerm.zero.eval s))
    refine fo_mem_aExpr_pair_rel ih₁ ih₂ {z} subRel
      (fun u v _ _ _ =>
        fo_mem_or (fo_mem_term_eq (.add (.var v) (.var z)) (.var u))
          (fo_mem_and (fo_mem_term_lt (.var u) (.var v)) (fo_mem_term_eq (.var z) .zero)))
      (fun s => aEval (.sub a₁ a₂) s = s z) ?_
    intro s u v huz hvz _ _ _ _ huv
    have hzu : z ≠ u := fun h => huz (h ▸ Finset.mem_singleton_self z)
    have hzv : z ≠ v := fun h => hvz (h ▸ Finset.mem_singleton_self z)
    simp only [subRel, orAssn, andAssn, aEval, FOTerm.eval, State.update_eq,
      State.update_ne _ huv, State.update_ne _ hzu, State.update_ne _ hzv]
    omega
  | mul a₁ a₂ ih₁ ih₂ =>
    refine fo_mem_aExpr_pair_rel ih₁ ih₂ {z}
      (fun u v s => (FOTerm.mul (.var u) (.var v)).eval s = (FOTerm.var z).eval s)
      (fun u v _ _ _ => fo_mem_term_eq (.mul (.var u) (.var v)) (.var z))
      (fun s => aEval (.mul a₁ a₂) s = s z) ?_
    intro s u v huz hvz _ _ _ _ huv
    have hzu : z ≠ u := fun h => huz (h ▸ Finset.mem_singleton_self z)
    have hzv : z ≠ v := fun h => hvz (h ▸ Finset.mem_singleton_self z)
    simp [aEval, FOTerm.eval, State.update_ne _ huv, State.update_ne _ hzu, State.update_ne _ hzv]

/-- Every `BExpr` guard assertion `bAssn b` belongs to `ℒ_FO`. -/
theorem fo_mem_bAssn (b : BExpr) : bAssn b ∈ ℒ_FO := by
  induction b with
  | tt =>
    have heq : bAssn .tt = trueAssn := by funext s; simp [bAssn, trueAssn]
    rw [heq]; exact fo_mem_true
  | ff =>
    have heq : bAssn .ff = falseAssn := by funext s; simp [bAssn, falseAssn]
    rw [heq]; exact fo_mem_false
  | eq a₁ a₂ =>
    refine fo_mem_aExpr_pair_rel (fo_mem_aExpr_graph a₁) (fo_mem_aExpr_graph a₂) ∅
      (fun u v s => (FOTerm.var u).eval s = (FOTerm.var v).eval s)
      (fun u v _ _ _ => fo_mem_term_eq (.var u) (.var v))
      (bAssn (.eq a₁ a₂)) ?_
    intro s u v _ _ _ _ _ _ huv
    simp [bAssn, bEval, FOTerm.eval, State.update_ne _ huv]
  | le a₁ a₂ =>
    refine fo_mem_aExpr_pair_rel (fo_mem_aExpr_graph a₁) (fo_mem_aExpr_graph a₂) ∅
      (fun u v s => (FOTerm.var u).eval s ≤ (FOTerm.var v).eval s)
      (fun u v _ _ _ => fo_mem_term_le (.var u) (.var v))
      (bAssn (.le a₁ a₂)) ?_
    intro s u v _ _ _ _ _ _ huv
    simp [bAssn, bEval, FOTerm.eval, State.update_ne _ huv]
  | lt a₁ a₂ =>
    refine fo_mem_aExpr_pair_rel (fo_mem_aExpr_graph a₁) (fo_mem_aExpr_graph a₂) ∅
      (fun u v s => (FOTerm.var u).eval s < (FOTerm.var v).eval s)
      (fun u v _ _ _ => fo_mem_term_lt (.var u) (.var v))
      (bAssn (.lt a₁ a₂)) ?_
    intro s u v _ _ _ _ _ _ huv
    simp [bAssn, bEval, FOTerm.eval, State.update_ne _ huv]
  | not b ih =>
    have heq : bAssn (.not b) = notAssn (bAssn b) := by funext s; simp [bAssn, notAssn]
    rw [heq]; exact fo_mem_not ih
  | and b₁ b₂ ih₁ ih₂ =>
    have heq : bAssn (.and b₁ b₂) = andAssn (bAssn b₁) (bAssn b₂) := by
      funext s; simp [bAssn, andAssn]
    rw [heq]; exact fo_mem_and ih₁ ih₂
  | or b₁ b₂ ih₁ ih₂ =>
    have heq : bAssn (.or b₁ b₂) = orAssn (bAssn b₁) (bAssn b₂) := by
      funext s; simp [bAssn, orAssn]
    rw [heq]; exact fo_mem_or ih₁ ih₂

/-- Closure of `ℒ_FO` under assignment substitution `substAssn Q x a` via fresh-variable binding
`∃ z, aEval a = z ∧ ∃ x, x = z ∧ Q`. -/
theorem fo_mem_substAssn {Q : Assertion} (hQ : Q ∈ ℒ_FO) (x : Var) (a : AExpr) :
    substAssn Q x a ∈ ℒ_FO := by
  obtain ⟨φ, rfl⟩ := hQ
  let z : ℕ := freshBase (insert x (φ.freeVars ∪ varsA a))
  have hzAll : z ∉ insert x (φ.freeVars ∪ varsA a) := not_mem_of_freshBase_le (Nat.le_refl z)
  have hzx : z ≠ x := ne_of_freshBase_le (Finset.mem_insert_self x _) (Nat.le_refl z)
  have hzφ : z ∉ φ.freeVars := fun h =>
    hzAll (Finset.mem_insert_of_mem (Finset.mem_union_left (varsA a) h))
  have hza : z ∉ varsA a := fun h =>
    hzAll (Finset.mem_insert_of_mem (Finset.mem_union_right φ.freeVars h))
  have hEq : substAssn φ.eval x a =
      existsVar z (andAssn (fun s => aEval a s = s z)
        (existsVar x (andAssn (fun s => (FOTerm.var x).eval s = (FOTerm.var z).eval s) φ.eval))) := by
    funext s
    apply propext
    simp only [substAssn, existsVar, andAssn, FOTerm.eval, State.update_eq, State.update_ne _ hzx]
    constructor
    · intro h
      refine ⟨aEval a s, ?_, aEval a s, rfl, ?_⟩
      · exact aEval_agree (fun y hy => State.update_ne s (fun e => by subst e; exact hza hy) _)
      · refine (FOFormula.eval_agree ?_).mpr h
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · have hyz : y ≠ z := fun e => by subst e; exact hzφ hy
          simp [State.update_ne, hyx, hyz]
    · rintro ⟨vz, ha, vx, hvx, hφ⟩
      have hvz : vz = aEval a s := by
        rw [← ha]
        exact aEval_agree (fun y hy => by
          have hyz : y ≠ z := fun e => hza (e ▸ hy)
          exact State.update_ne s hyz vz)
      subst hvx; subst hvz
      refine (FOFormula.eval_agree ?_).mp hφ
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · have hyz : y ≠ z := fun e => by subst e; exact hzφ hy
        simp [State.update_ne, hyx, hyz]
  rw [hEq]
  exact fo_mem_existsVar z (fo_mem_and (fo_mem_aExpr_graph a z)
    (fo_mem_existsVar x (fo_mem_and (fo_mem_term_eq (.var x) (.var z)) ⟨φ, rfl⟩)))

/-- First-order arithmetic `ℒ_FO` is a first-order-closed assertion language (`IsFOClosed ℒ_FO`). -/
theorem fo_isFOClosed : IsFOClosed ℒ_FO where
  mem_true := fo_mem_true
  mem_false := fo_mem_false
  mem_bAssn := fo_mem_bAssn
  mem_not := fo_mem_not
  mem_and := fo_mem_and
  mem_or := fo_mem_or
  mem_subst := fun hQ x a => fo_mem_substAssn hQ x a
  mem_existsVar := fun x _ hP => fo_mem_existsVar x hP
  finite_support := fun ⟨φ, hφ⟩ => ⟨φ.freeVars, fun _ _ h => hφ ▸ FOFormula.eval_agree h⟩

/-! ## Section 6: Cantor Pairing, Gödel's β-Function, and Arithmetic Expressiveness -/

/-- Cantor pairing function `pairNat a b = (a + b) * (a + b + 1) / 2 + b`. -/
def pairNat (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + b

/-- Exact polynomial graph of `pairNat`: `pairNat a b = p ↔ 2 * p = (a + b) * (a + b + 1) + 2 * b`. -/
theorem pairNat_eq_iff (a b p : ℕ) :
    pairNat a b = p ↔ 2 * p = (a + b) * (a + b + 1) + 2 * b := by
  unfold pairNat
  have hEven : 2 ∣ (a + b) * (a + b + 1) := by
    rcases Nat.even_or_odd (a + b) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (a + b + 1), ?_⟩
      have : a + b = 2 * k := by omega
      nlinarith
    · refine ⟨(a + b) * (k + 1), ?_⟩
      nlinarith
  have hDiv : 2 * ((a + b) * (a + b + 1) / 2) = (a + b) * (a + b + 1) :=
    Nat.mul_div_cancel' hEven
  omega

/-- Injectivity of Cantor pairing `pairNat`. -/
theorem pairNat_injective {a₁ b₁ a₂ b₂ : ℕ} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := (pairNat_eq_iff a₁ b₁ (pairNat a₁ b₁)).mp rfl
  have h2 := (pairNat_eq_iff a₂ b₂ (pairNat a₁ b₁)).mp h.symm
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      nlinarith
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      nlinarith
  have hb : b₁ = b₂ := by nlinarith
  exact ⟨by omega, hb⟩

/-- Pack a finite list of natural numbers into a single natural number using `pairNat`. -/
def packList : List ℕ → ℕ
  | [] => 0
  | x :: xs => pairNat x (packList xs)

/-- Injectivity of `packList` on lists of equal length. -/
theorem packList_injective {xs ys : List ℕ} (hLen : xs.length = ys.length)
    (hEq : packList xs = packList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLen
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := pairNat_injective hEq
      rw [hxy, ih (by simpa using hLen) hrest]

/-- The Cantor pairing relation `pairNat (s x) (s y) = s p` belongs to `ℒ_FO`. -/
theorem fo_mem_pairNat (x y p : Var) :
    (fun s => pairNat (s x) (s y) = s p) ∈ ℒ_FO := by
  let t2 : FOTerm := FOTerm.numeral 2
  let tSum : FOTerm := .add (.var x) (.var y)
  let tLhs : FOTerm := .mul t2 (.var p)
  let tRhs : FOTerm := .add (.mul tSum (.add tSum .one)) (.mul t2 (.var y))
  have hEq : (fun s => pairNat (s x) (s y) = s p) = (fun s => tLhs.eval s = tRhs.eval s) := by
    funext s
    exact propext (by
      rw [pairNat_eq_iff]
      simp [tLhs, tRhs, tSum, t2, FOTerm.eval])
  rw [hEq]
  exact fo_mem_term_eq tLhs tRhs

/-- The tuple-packing relation `packList (xs.map s) = s p` belongs to `ℒ_FO`. -/
theorem fo_mem_packList (xs : List Var) (p : Var) :
    (fun s => packList (xs.map s) = s p) ∈ ℒ_FO := by
  induction xs generalizing p with
  | nil =>
    have hEq : (fun s : State => packList (([] : List Var).map s) = s p) =
        (fun s => FOTerm.zero.eval s = (FOTerm.var p).eval s) := by
      funext s; simp [packList]
    rw [hEq]
    exact fo_mem_term_eq .zero (.var p)
  | cons x xs ih =>
    let S : Finset Var := insert p (insert x xs.toFinset)
    let q : ℕ := freshBase S
    have hqAll : q ∉ S := not_mem_of_freshBase_le (Nat.le_refl q)
    have hqp : q ≠ p := ne_of_freshBase_le (Finset.mem_insert_self p _) (Nat.le_refl q)
    have hqx : q ≠ x :=
      ne_of_freshBase_le (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) (Nat.le_refl q)
    have hqxs : q ∉ xs := fun h =>
      hqAll (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
    have hEq : (fun s => packList ((x :: xs).map s) = s p) =
        existsVar q (andAssn (fun s => packList (xs.map s) = s q)
          (fun s => pairNat (s x) (s q) = s p)) := by
      funext s
      apply propext
      simp only [List.map_cons, packList, existsVar, andAssn, State.update_eq,
        State.update_ne _ hqp.symm, State.update_ne _ hqx.symm]
      have hmap : ∀ v : ℕ, xs.map (State.update s q v) = xs.map s :=
        fun v => map_update_of_not_mem s xs hqxs v
      simp only [hmap]
      exact ⟨fun h => ⟨packList (xs.map s), rfl, h⟩, fun ⟨v, hv, hp⟩ => hv ▸ hp⟩
    rw [hEq]
    exact fo_mem_existsVar q (fo_mem_and (ih q) (fo_mem_pairNat x q p))

/-- Gödel's β-function: `godelBeta c d i = c % (1 + (i + 1) * d)`. -/
def godelBeta (c d i : ℕ) : ℕ :=
  c % (1 + (i + 1) * d)

/-- Exact arithmetic characterization of Gödel's β-function using one quotient quantifier. -/
theorem godelBeta_eq_iff (c d i r : ℕ) :
    godelBeta c d i = r ↔
      (∃ q : ℕ, c = (1 + (i + 1) * d) * q + r) ∧ r < 1 + (i + 1) * d := by
  unfold godelBeta
  set m := 1 + (i + 1) * d
  have hm : 0 < m := by omega
  constructor
  · intro h
    refine ⟨⟨c / m, ?_⟩, h ▸ Nat.mod_lt c hm⟩
    rw [← h, Nat.div_add_mod]
  · rintro ⟨⟨q, hq⟩, hlt⟩
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Every element of a list of natural numbers is bounded above by the list sum. -/
private theorem le_list_sum_of_mem : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_list_sum_of_mem hmem) (Nat.le_add_left _ _)

/-- **Gödel's β-Function Sequence Coding Lemma:**
For every finite list `L : List ℕ`, there exist `c d : ℕ` such that
`godelBeta c d i = L[i]` for every `i < L.length`. -/
theorem godel_beta_lemma (L : List ℕ) :
    ∃ c d : ℕ, ∀ (i : ℕ) (hi : i < L.length), godelBeta c d i = L[i] := by
  let M : ℕ := L.length + L.sum + 1
  let d : ℕ := Nat.factorial M
  let modFn : ℕ → ℕ := fun i => 1 + (i + 1) * d
  let valFn : ℕ → ℕ := fun i => L.getD i 0
  have hPairwise : (List.range L.length).Pairwise (Function.onFun Nat.Coprime modFn) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hlt : a < b := hab
    have hblen : b < L.length := by simpa using hb
    have haRange : (List.range L.length)[a] = a := List.getElem_range ha
    have hbRange : (List.range L.length)[b] = b := List.getElem_range hb
    change Nat.Coprime (modFn (List.range L.length)[a]) (modFn (List.range L.length)[b])
    rw [haRange, hbRange]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ modFn a := Nat.dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ modFn b := Nat.dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hpNotD : ¬ p ∣ d := by
      intro hdvd
      have hmul : p ∣ (a + 1) * d := dvd_mul_of_dvd_right hdvd (a + 1)
      have h1 : p ∣ 1 := (Nat.dvd_add_left hmul).mp (by simpa [modFn, Nat.add_comm] using hpa)
      exact hp.not_dvd_one h1
    have hdiff : modFn a + (b - a) * d = modFn b := by
      simp only [modFn]
      have hba : a + (b - a) = b := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
      calc
        1 + (a + 1) * d + (b - a) * d = 1 + (a + (b - a) + 1) * d := by ring
        _ = 1 + (b + 1) * d := by rw [hba]
    have hpDiff : p ∣ (b - a) * d := (Nat.dvd_add_right hpa).mp (hdiff ▸ hpb)
    rcases hp.dvd_mul.mp hpDiff with hpBA | hpD
    · have hbaPos : 0 < b - a := Nat.sub_pos_of_lt hlt
      have hpLeBA : p ≤ b - a := Nat.le_of_dvd hbaPos hpBA
      have hpLeM : p ≤ M := by omega
      exact hpNotD (Nat.dvd_factorial hp.pos hpLeM)
    · exact hpNotD hpD
  let crt := Nat.chineseRemainderOfList valFn modFn (List.range L.length) hPairwise
  refine ⟨crt.val, d, ?_⟩
  intro i hi
  have hMod : crt.val ≡ valFn i [MOD modFn i] :=
    crt.property i (List.mem_range.mpr hi)
  have hElemLeSum : L[i] ≤ L.sum := le_list_sum_of_mem (List.getElem_mem hi)
  have hMleD : M ≤ d := Nat.self_le_factorial M
  have hLtMod : L[i] < modFn i := by
    simp only [modFn]
    have h1 : d ≤ (i + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos i)
    omega
  have hVal : valFn i = L[i] := by simp [valFn, hi]
  unfold godelBeta
  change crt.val % modFn i = L[i]
  rw [Nat.ModEq] at hMod
  rw [hMod, hVal, Nat.mod_eq_of_lt hLtMod]

/-- The Gödel β-function graph `godelBeta (s c) (s d) (s i) = s r` belongs to `ℒ_FO`. -/
theorem fo_mem_godelBeta (c d i r : Var) :
    (fun s => godelBeta (s c) (s d) (s i) = s r) ∈ ℒ_FO := by
  let S : Finset Var := {c, d, i, r}
  let q : ℕ := freshBase S
  have hqc : q ≠ c := ne_of_freshBase_le (by simp [S]) (Nat.le_refl q)
  have hqd : q ≠ d := ne_of_freshBase_le (by simp [S]) (Nat.le_refl q)
  have hqi : q ≠ i := ne_of_freshBase_le (by simp [S]) (Nat.le_refl q)
  have hqr : q ≠ r := ne_of_freshBase_le (by simp [S]) (Nat.le_refl q)
  let tMod : FOTerm := .add .one (.mul (.add (.var i) .one) (.var d))
  have hEq : (fun s => godelBeta (s c) (s d) (s i) = s r) =
      andAssn
        (existsVar q (fun s => (FOTerm.var c).eval s =
          (FOTerm.add (.mul tMod (.var q)) (.var r)).eval s))
        (fun s => (FOTerm.var r).eval s < tMod.eval s) := by
    funext s
    apply propext
    rw [godelBeta_eq_iff]
    simp only [andAssn, existsVar, tMod, FOTerm.eval, State.update_eq,
      State.update_ne _ hqc.symm, State.update_ne _ hqd.symm,
      State.update_ne _ hqi.symm, State.update_ne _ hqr.symm]
  rw [hEq]
  exact fo_mem_and
    (fo_mem_existsVar q (fo_mem_term_eq (.var c) (.add (.mul tMod (.var q)) (.var r))))
    (fo_mem_term_lt (.var r) tMod)

/-- The relation `packList (xs.map s) = godelBeta (s c) (s d) (s i)` belongs to `ℒ_FO`. -/
theorem fo_mem_pack_eq_beta (xs : List Var) (c d i : Var) :
    (fun s => packList (xs.map s) = godelBeta (s c) (s d) (s i)) ∈ ℒ_FO := by
  let S : Finset Var := insert c (insert d (insert i xs.toFinset))
  let r : ℕ := freshBase S
  have hrAll : r ∉ S := not_mem_of_freshBase_le (Nat.le_refl r)
  have hrc : r ≠ c := ne_of_freshBase_le (by simp [S]) (Nat.le_refl r)
  have hrd : r ≠ d := ne_of_freshBase_le (by simp [S]) (Nat.le_refl r)
  have hri : r ≠ i := ne_of_freshBase_le (by simp [S]) (Nat.le_refl r)
  have hrxs : r ∉ xs := fun h => hrAll (by simp [S, h])
  have hEq : (fun s => packList (xs.map s) = godelBeta (s c) (s d) (s i)) =
      existsVar r (andAssn (fun s => packList (xs.map s) = s r)
        (fun s => godelBeta (s c) (s d) (s i) = s r)) := by
    funext s
    apply propext
    simp only [existsVar, andAssn, State.update_eq,
      State.update_ne _ hrc.symm, State.update_ne _ hrd.symm, State.update_ne _ hri.symm]
    have hmap : ∀ v : ℕ, xs.map (State.update s r v) = xs.map s :=
      fun v => map_update_of_not_mem s xs hrxs v
    simp only [hmap]
    exact ⟨fun h => ⟨godelBeta (s c) (s d) (s i), h, rfl⟩,
           fun ⟨v, h1, h2⟩ => h2 ▸ h1⟩
  rw [hEq]
  exact fo_mem_existsVar r (fo_mem_and (fo_mem_packList xs r) (fo_mem_godelBeta c d i r))

/-- The relation `packList (xs.map s) = godelBeta (s c) (s d) (s i + 1)` belongs to `ℒ_FO`. -/
theorem fo_mem_pack_eq_beta_succ (xs : List Var) (c d i : Var) :
    (fun s => packList (xs.map s) = godelBeta (s c) (s d) (s i + 1)) ∈ ℒ_FO := by
  let S : Finset Var := insert c (insert d (insert i xs.toFinset))
  let j : ℕ := freshBase S
  have hjAll : j ∉ S := not_mem_of_freshBase_le (Nat.le_refl j)
  have hjc : j ≠ c := ne_of_freshBase_le (by simp [S]) (Nat.le_refl j)
  have hjd : j ≠ d := ne_of_freshBase_le (by simp [S]) (Nat.le_refl j)
  have hji : j ≠ i := ne_of_freshBase_le (by simp [S]) (Nat.le_refl j)
  have hjxs : j ∉ xs := fun h => hjAll (by simp [S, h])
  have hEq : (fun s => packList (xs.map s) = godelBeta (s c) (s d) (s i + 1)) =
      existsVar j (andAssn
        (fun s => (FOTerm.var j).eval s = (FOTerm.add (.var i) .one).eval s)
        (fun s => packList (xs.map s) = godelBeta (s c) (s d) (s j))) := by
    funext s
    apply propext
    simp only [existsVar, andAssn, FOTerm.eval, State.update_eq,
      State.update_ne _ hjc.symm, State.update_ne _ hjd.symm, State.update_ne _ hji.symm]
    have hmap : ∀ v : ℕ, xs.map (State.update s j v) = xs.map s :=
      fun v => map_update_of_not_mem s xs hjxs v
    simp only [hmap]
    exact ⟨fun h => ⟨s i + 1, rfl, h⟩, fun ⟨v, hv, hp⟩ => hv ▸ hp⟩
  rw [hEq]
  exact fo_mem_existsVar j (fo_mem_and
    (fo_mem_term_eq (.var j) (.add (.var i) .one))
    (fo_mem_pack_eq_beta xs c d j))

/-- The relation `packList (xs.map s) = godelBeta (s c) (s d) 0` belongs to `ℒ_FO`. -/
theorem fo_mem_pack_eq_beta_zero (xs : List Var) (c d : Var) :
    (fun s => packList (xs.map s) = godelBeta (s c) (s d) 0) ∈ ℒ_FO := by
  let S : Finset Var := insert c (insert d xs.toFinset)
  let j : ℕ := freshBase S
  have hjAll : j ∉ S := not_mem_of_freshBase_le (Nat.le_refl j)
  have hjc : j ≠ c := ne_of_freshBase_le (by simp [S]) (Nat.le_refl j)
  have hjd : j ≠ d := ne_of_freshBase_le (by simp [S]) (Nat.le_refl j)
  have hjxs : j ∉ xs := fun h => hjAll (by simp [S, h])
  have hEq : (fun s => packList (xs.map s) = godelBeta (s c) (s d) 0) =
      existsVar j (andAssn
        (fun s => (FOTerm.var j).eval s = FOTerm.zero.eval s)
        (fun s => packList (xs.map s) = godelBeta (s c) (s d) (s j))) := by
    funext s
    apply propext
    simp only [existsVar, andAssn, FOTerm.eval, State.update_eq,
      State.update_ne _ hjc.symm, State.update_ne _ hjd.symm]
    have hmap : ∀ v : ℕ, xs.map (State.update s j v) = xs.map s :=
      fun v => map_update_of_not_mem s xs hjxs v
    simp only [hmap]
    exact ⟨fun h => ⟨0, rfl, h⟩, fun ⟨v, hv, hp⟩ => hv ▸ hp⟩
  rw [hEq]
  exact fo_mem_existsVar j (fo_mem_and
    (fo_mem_term_eq (.var j) .zero)
    (fo_mem_pack_eq_beta xs c d j))

/-- Auxiliary lemma: given a loop `whileLoop b body` whose body satisfies `∀ R ∈ ℒ_FO, wlp body R ∈ ℒ_FO`
and a postcondition `Q ∈ ℒ_FO`, the exact `k`-iteration predicate
`fun s => ∃ t, WhileIter b body (s vT) s t ∧ Q t` (for a fresh variable `vT`) belongs to `ℒ_FO`,
and so does the universal partial-correctness variant `fun s => ∀ t, WhileIter b body (s vT) s t → Q t`. -/
theorem fo_whileIter_definable {b : BExpr} {body : Stmt}
    (hBody : ∀ R ∈ ℒ_FO, wlp body R ∈ ℒ_FO)
    {Q : Assertion} (hQ : Q ∈ ℒ_FO) :
    ∀ (vT : Var),
      (∃ SQ : Finset Var, (∀ s₁ s₂, (∀ x ∈ SQ, s₁ x = s₂ x) → (Q s₁ ↔ Q s₂)) ∧
        vT ∉ SQ ∧ vT ∉ varsS (.whileLoop b body)) →
      (fun s => ∃ t, WhileIter b body (s vT) s t ∧ Q t) ∈ ℒ_FO ∧
      (fun s => ∀ t, WhileIter b body (s vT) s t → Q t) ∈ ℒ_FO := by
  intro vT ⟨SQ, hSQ, hvT_SQ, hvT_W⟩
  let V : List Var := (varsS (.whileLoop b body)).toList
  have hVNodup : V.Nodup := Finset.nodup_toList _
  let k : ℕ := V.length
  let base : ℕ := freshBase (insert vT (SQ ∪ varsS (.whileLoop b body)))
  let vC : ℕ := base
  let vD : ℕ := base + 1
  let vI : ℕ := base + 2
  let vU : List Var := freshVars (base + 3) k
  let vW : List Var := freshVars (base + 3 + k) k
  have hFresh : ∀ v : ℕ, base ≤ v → v ≠ vT ∧ v ∉ SQ ∧ v ∉ varsS (.whileLoop b body) := by
    intro v hv
    have hall : v ∉ insert vT (SQ ∪ varsS (.whileLoop b body)) := not_mem_of_freshBase_le hv
    refine ⟨ne_of_freshBase_le (Finset.mem_insert_self vT _) hv,
      fun h => hall (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)),
      fun h => hall (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩
  have hV_lt_base : ∀ x ∈ V, x < base := fun x hx =>
    lt_freshBase (Finset.mem_insert_of_mem (Finset.mem_union_right SQ (Finset.mem_toList.mp hx)))
  have hU_len : vU.length = k := freshVars_length _ _
  have hW_len : vW.length = k := freshVars_length _ _
  have hDisjVU : ∀ x ∈ V, ∀ y ∈ vU, x ≠ y := fun x hx y hy =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (hV_lt_base x hx)
      (Nat.le_trans (Nat.le_add_right base 3) (freshVars_ge _ _ hy)))
  have hDisjVW : ∀ x ∈ V, ∀ y ∈ vW, x ≠ y := fun x hx y hy =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (hV_lt_base x hx)
      (Nat.le_trans (Nat.le_add_right base (3 + k)) (by
        have := freshVars_ge (base + 3 + k) k hy; omega)))
  have hDisjUW : ∀ x ∈ vU, ∀ y ∈ vW, x ≠ y := fun x hx y hy => by
    simp only [vU, freshVars, List.mem_map, List.mem_range] at hx
    obtain ⟨ix, hix, rfl⟩ := hx
    have h2 : base + 3 + k ≤ y := freshVars_ge (base + 3 + k) k hy
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hix (base + 3)) h2)
  -- Single-step body transition on `(V, vW)`
  let eqVW : Assertion := eqVarList (List.zip V vW)
  have hEqVW : eqVW ∈ ℒ_FO := fo_isFOClosed.toIsAssertionLang.mem_eqVarList (List.zip V vW)
  let rawStep : Assertion := notAssn (wlp body (notAssn eqVW))
  have hRawStep : rawStep ∈ ℒ_FO := fo_mem_not (hBody _ (fo_mem_not hEqVW))
  let stepUV : Assertion := substVarList (List.zip V vU) rawStep
  have hStepUV : stepUV ∈ ℒ_FO :=
    fo_isFOClosed.toIsAssertionLang.mem_substVarList (List.zip V vU) hRawStep
  -- Guard `b` evaluated on `vU`
  let guardU : Assertion := substVarList (List.zip V vU) (bAssn b)
  have hGuardU : guardU ∈ ℒ_FO :=
    fo_isFOClosed.toIsAssertionLang.mem_substVarList (List.zip V vU) (fo_mem_bAssn b)
  -- Postcondition `Q` evaluated on `vU`
  let postU : Assertion := substVarList (List.zip V vU) Q
  have hPostU : postU ∈ ℒ_FO :=
    fo_isFOClosed.toIsAssertionLang.mem_substVarList (List.zip V vU) hQ
  -- One trace step at index `vI`
  let stepAtI : Assertion :=
    existsVarList vU (existsVarList vW
      (andAssn
        (andAssn (fun s => packList (vU.map s) = godelBeta (s vC) (s vD) (s vI))
                 (fun s => packList (vW.map s) = godelBeta (s vC) (s vD) (s vI + 1)))
        (andAssn guardU stepUV)))
  have hStepAtI : stepAtI ∈ ℒ_FO :=
    fo_isFOClosed.mem_existsVarList vU (fo_isFOClosed.mem_existsVarList vW
      (fo_mem_and
        (fo_mem_and (fo_mem_pack_eq_beta vU vC vD vI) (fo_mem_pack_eq_beta_succ vW vC vD vI))
        (fo_mem_and hGuardU hStepUV)))
  let allSteps : Assertion :=
    forallVar vI (impAssn (fun s => (FOTerm.var vI).eval s < (FOTerm.var vT).eval s) stepAtI)
  have hAllSteps : allSteps ∈ ℒ_FO :=
    fo_mem_forallVar vI (fo_mem_imp (fo_mem_term_lt (.var vI) (.var vT)) hStepAtI)
  -- Exit state at index `vT`
  let exitGood : Assertion :=
    existsVarList vU
      (andAssn (fun s => packList (vU.map s) = godelBeta (s vC) (s vD) (s vT))
        (andAssn (notAssn guardU) postU))
  have hExitGood : exitGood ∈ ℒ_FO :=
    fo_isFOClosed.mem_existsVarList vU
      (fo_mem_and (fo_mem_pack_eq_beta vU vC vD vT) (fo_mem_and (fo_mem_not hGuardU) hPostU))
  let exitOnly : Assertion :=
    existsVarList vU
      (andAssn (fun s => packList (vU.map s) = godelBeta (s vC) (s vD) (s vT))
        (notAssn guardU))
  have hExitOnly : exitOnly ∈ ℒ_FO :=
    fo_isFOClosed.mem_existsVarList vU
      (fo_mem_and (fo_mem_pack_eq_beta vU vC vD vT) (fo_mem_not hGuardU))
  let traceStart : Assertion := fun s => packList (V.map s) = godelBeta (s vC) (s vD) 0
  have hTraceStart : traceStart ∈ ℒ_FO := fo_mem_pack_eq_beta_zero V vC vD
  let exFormula : Assertion :=
    existsVar vC (existsVar vD (andAssn (andAssn traceStart allSteps) exitGood))
  have hExFO : exFormula ∈ ℒ_FO :=
    fo_mem_existsVar vC (fo_mem_existsVar vD
      (fo_mem_and (fo_mem_and hTraceStart hAllSteps) hExitGood))
  let allFormula : Assertion :=
    forallVar vC (forallVar vD (impAssn (andAssn (andAssn traceStart allSteps) exitOnly) exitGood))
  have hAllFO : allFormula ∈ ℒ_FO :=
    fo_mem_forallVar vC (fo_mem_forallVar vD
      (fo_mem_imp (fo_mem_and (fo_mem_and hTraceStart hAllSteps) hExitOnly) hExitGood))
  -- Helper 1 (Soundness of trace): any `(c, d)` satisfying `traceStart ∧ allSteps` determines
  -- a store `uEnd` such that `bEval b uEnd = false → WhileIter b body (s vT) s uEnd`.
  have hTraceSound :
      ∀ (s : State) (c d : ℕ),
        let sCD := (s.update vC c).update vD d
        traceStart sCD → allSteps sCD →
          ∃ uEnd,
            (bEval b uEnd = false → WhileIter b body (s vT) s uEnd) ∧
            (exitOnly sCD → bEval b uEnd = false) ∧
            (exitGood sCD → bEval b uEnd = false ∧ Q uEnd) ∧
            (bEval b uEnd = false → Q uEnd → exitGood sCD) := by
    intro s c d
    dsimp only
    intro hStart hAll
    have hChain : ∀ n ≤ s vT,
        ∃ u : State,
          (∀ x, x ∉ varsS (.whileLoop b body) → u x = s x) ∧
          packList (V.map u) = godelBeta c d n ∧
          (∀ t, WhileIter b body (s vT - n) u t → WhileIter b body (s vT) s t) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨s, fun _ _ => rfl, ?_, fun _ h => by simpa using h⟩
        have hVmap : V.map ((s.update vC c).update vD d) = V.map s :=
          List.map_congr_left (fun x hx => by
            have hxlt : x < base := hV_lt_base x hx
            have hxD : x ≠ vD := Nat.ne_of_lt (Nat.lt_of_lt_of_le hxlt (Nat.le_succ base))
            have hxC : x ≠ vC := Nat.ne_of_lt hxlt
            rw [State.update_ne _ hxD, State.update_ne _ hxC])
        have hStart' : packList (V.map ((s.update vC c).update vD d)) =
            godelBeta (((s.update vC c).update vD d) vC) (((s.update vC c).update vD d) vD) 0 := hStart
        rw [hVmap, State.update_ne _ (by omega : vC ≠ vD), State.update_eq, State.update_eq] at hStart'
        exact hStart'
      | succ n ih =>
        intro hle
        obtain ⟨u, huOut, huPack, huPrepend⟩ := ih (Nat.le_of_succ_le hle)
        have hlt : n < s vT := hle
        have hStepN := hAll n (by
          simp only [FOTerm.eval, State.update_eq]
          have hTneI : vT ≠ vI := (hFresh vI (by omega)).1.symm
          have hTneD : vT ≠ vD := (hFresh vD (by omega)).1.symm
          have hTneC : vT ≠ vC := (hFresh vC (by omega)).1.symm
          rw [State.update_ne _ hTneI, State.update_ne _ hTneD, State.update_ne _ hTneC]
          exact hlt)
        dsimp only [stepAtI] at hStepN
        rw [existsVarList_iff] at hStepN
        obtain ⟨us, husLen, hStepN⟩ := hStepN
        rw [existsVarList_iff] at hStepN
        obtain ⟨ws, hwsLen, ⟨⟨hPackU, hPackW⟩, hGuard, hBodyStep⟩⟩ := hStepN
        set st0 : State := ((s.update vC c).update vD d).update vI n
        set st1 : State := updateList st0 vU us
        set st2 : State := updateList st1 vW ws
        have hUmap : vU.map st2 = us := by
          apply List.ext_getElem (by rw [List.length_map, husLen])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjU : j < vU.length := by simpa using hj₁
          have hUjNotW : vU[j]'hjU ∉ vW := fun hw => hDisjUW _ (List.getElem_mem hjU) _ hw rfl
          dsimp only [st2, st1]
          rw [updateList_of_not_mem (updateList st0 vU us) vW ws hUjNotW,
              updateList_getElem st0 (freshVars_nodup _ _) husLen j hjU]
        have hWmap : vW.map st2 = ws := by
          apply List.ext_getElem (by rw [List.length_map, hwsLen])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjW : j < vW.length := by simpa using hj₁
          dsimp only [st2]
          exact updateList_getElem st1 (freshVars_nodup _ _) hwsLen j hjW
        have hst2_cdi : st2 vC = c ∧ st2 vD = d ∧ st2 vI = n := by
          have hCnotW : vC ∉ vW := fun h => by have := freshVars_ge _ _ h; omega
          have hCnotU : vC ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
          have hDnotW : vD ∉ vW := fun h => by have := freshVars_ge _ _ h; omega
          have hDnotU : vD ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
          have hInotW : vI ∉ vW := fun h => by have := freshVars_ge _ _ h; omega
          have hInotU : vI ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
          dsimp only [st2, st1]
          refine ⟨?_, ?_, ?_⟩
          · rw [updateList_of_not_mem _ _ _ hCnotW, updateList_of_not_mem _ _ _ hCnotU]
            simp [st0, vC, vD, vI]
          · rw [updateList_of_not_mem _ _ _ hDnotW, updateList_of_not_mem _ _ _ hDnotU]
            simp [st0, vD, vI]
          · rw [updateList_of_not_mem _ _ _ hInotW, updateList_of_not_mem _ _ _ hInotU]
            simp [st0]
        rw [hUmap, hst2_cdi.1, hst2_cdi.2.1, hst2_cdi.2.2] at hPackU
        rw [hWmap, hst2_cdi.1, hst2_cdi.2.1, hst2_cdi.2.2] at hPackW
        have husEq : us = V.map u :=
          packList_injective (by rw [husLen, hU_len, List.length_map]) (hPackU.trans huPack.symm)
        have hSubU : ∀ x ∈ V, updateList st2 V (vU.map st2) x = u x := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hlenU : (vU.map st2).length = V.length := by rw [List.length_map, hU_len]
          rw [updateList_getElem st2 hVNodup hlenU j hj]
          have hElem : (vU.map st2)[j]'(by omega) = (V.map u)[j]'(by simp [hj]) := by
            simp [hUmap, husEq]
          simpa using hElem
        have hGuardU_eval : bEval b u = true := by
          change substVarList (List.zip V vU) (bAssn b) st2 at hGuard
          rw [substVarList_zip_eval V vU (bAssn b) st2 hU_len.symm hDisjVU] at hGuard
          rw [← bEval_agree (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_left _ hx)))]
          exact hGuard
        change substVarList (List.zip V vU) rawStep st2 at hBodyStep
        rw [substVarList_zip_eval V vU rawStep st2 hU_len.symm hDisjVU] at hBodyStep
        have hExStep : ∃ t', BigStep body (updateList st2 V (vU.map st2)) t' ∧ eqVW t' := by
          by_contra hno
          apply hBodyStep
          intro t' ht' hE
          exact hno ⟨t', ht', hE⟩
        obtain ⟨t', ht'Step, ht'EqVW⟩ := hExStep
        obtain ⟨u', hu'Step, hu'EqV⟩ :=
          bigStep_coincidence ht'Step (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_right _ hx)))
        have hu'Out : ∀ x, x ∉ varsS (.whileLoop b body) → u' x = s x := by
          intro x hx
          have hna : x ∉ assignedVars body := fun ha =>
            hx (Finset.mem_union_right _ (assignedVars_subset_varsS body ha))
          rw [bigStep_frame hu'Step x hna, huOut x hx]
        have hu'Map : V.map u' = ws := by
          apply List.ext_getElem (by rw [List.length_map, hwsLen, hW_len])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjV : j < V.length := by simpa using hj₁
          have hjW : j < vW.length := by rw [hW_len]; exact hjV
          have hReq := (eqVarList_zip_iff V vW hW_len.symm t').mp ht'EqVW j hjV
          have hWjNotBody : vW[j]'hjW ∉ assignedVars body := fun ha =>
            (hFresh _ (freshVars_ge _ _ (List.getElem_mem hjW) |> fun h => by omega)).2.2
              (Finset.mem_union_right _ (assignedVars_subset_varsS body ha))
          have hWjNotV : vW[j]'hjW ∉ V := fun hv =>
            hDisjVW _ hv _ (List.getElem_mem hjW) rfl
          have ht'Wj : t' (vW[j]'hjW) = ws[j]'hj₂ := by
            rw [bigStep_frame ht'Step _ hWjNotBody,
                updateList_of_not_mem st2 V (vU.map st2) hWjNotV]
            dsimp only [st2]
            exact updateList_getElem st1 (freshVars_nodup _ _) hwsLen j hjW
          have hu'Vj : u' (V[j]'hjV) = t' (V[j]'hjV) := by
            by_cases hInBody : V[j]'hjV ∈ varsS body
            · exact (hu'EqV _ hInBody).symm
            · have hna : V[j]'hjV ∉ assignedVars body :=
                fun ha => hInBody (assignedVars_subset_varsS body ha)
              rw [bigStep_frame hu'Step _ hna, bigStep_frame ht'Step _ hna, hSubU _ (List.getElem_mem hjV)]
          rw [hu'Vj, hReq, ht'Wj]
        refine ⟨u', hu'Out, hu'Map ▸ hPackW, ?_⟩
        intro t ht
        apply huPrepend
        have hSub : s vT - n = (s vT - (n + 1)) + 1 := by omega
        rw [hSub]
        exact .succ hGuardU_eval hu'Step ht
    obtain ⟨uEnd, huEndOut, huEndPack, huEndPrepend⟩ := hChain (s vT) (Nat.le_refl _)
    refine ⟨uEnd, fun hbF => huEndPrepend uEnd (by rw [Nat.sub_self]; exact .zero hbF), ?_, ?_, ?_⟩
    · intro hEx
      dsimp only [exitOnly] at hEx
      rw [existsVarList_iff] at hEx
      obtain ⟨us, husLen, hPackEnd, hNotG⟩ := hEx
      set st0 := (s.update vC c).update vD d
      set st1 := updateList st0 vU us
      have hUmap : vU.map st1 = us := by
        apply List.ext_getElem (by rw [List.length_map, husLen])
        intro j hj₁ hj₂
        simp only [List.getElem_map]
        have hjU : j < vU.length := by simpa using hj₁
        dsimp only [st1]
        exact updateList_getElem st0 (freshVars_nodup _ _) husLen j hjU
      have hst1_cdt : st1 vC = c ∧ st1 vD = d ∧ st1 vT = s vT := by
        have hCnU : vC ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hDnU : vD ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hTnU : vT ∉ vU := fun h => by
          have := freshVars_ge _ _ h; exact (hFresh _ (by omega)).1 rfl
        have hTneD : vT ≠ vD := (hFresh vD (by omega)).1.symm
        have hTneC : vT ≠ vC := (hFresh vC (by omega)).1.symm
        dsimp only [st1]
        refine ⟨?_, ?_, ?_⟩
        · rw [updateList_of_not_mem _ _ _ hCnU]; simp [st0, vC, vD]
        · rw [updateList_of_not_mem _ _ _ hDnU]; simp [st0]
        · rw [updateList_of_not_mem _ _ _ hTnU]
          dsimp only [st0]
          rw [State.update_ne _ hTneD, State.update_ne _ hTneC]
      rw [hUmap, hst1_cdt.1, hst1_cdt.2.1, hst1_cdt.2.2] at hPackEnd
      have husEq : us = V.map uEnd :=
        packList_injective (by rw [husLen, hU_len, List.length_map]) (hPackEnd.trans huEndPack.symm)
      have hSubU : ∀ x ∈ V, updateList st1 V (vU.map st1) x = uEnd x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hlenU : (vU.map st1).length = V.length := by rw [List.length_map, hU_len]
        rw [updateList_getElem st1 hVNodup hlenU j hj]
        have hElem : (vU.map st1)[j]'(by omega) = (V.map uEnd)[j]'(by simp [hj]) := by
          simp [hUmap, husEq]
        simpa using hElem
      change ¬ substVarList (List.zip V vU) (bAssn b) st1 at hNotG
      rw [substVarList_zip_eval V vU (bAssn b) st1 hU_len.symm hDisjVU] at hNotG
      rw [← bEval_agree (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_left _ hx)))]
      exact Bool.eq_false_iff.mpr hNotG
    · intro hEx
      dsimp only [exitGood] at hEx
      rw [existsVarList_iff] at hEx
      obtain ⟨us, husLen, hPackEnd, hNotG, hPost⟩ := hEx
      set st0 := (s.update vC c).update vD d
      set st1 := updateList st0 vU us
      have hUmap : vU.map st1 = us := by
        apply List.ext_getElem (by rw [List.length_map, husLen])
        intro j hj₁ hj₂
        simp only [List.getElem_map]
        have hjU : j < vU.length := by simpa using hj₁
        dsimp only [st1]
        exact updateList_getElem st0 (freshVars_nodup _ _) husLen j hjU
      have hst1_cdt : st1 vC = c ∧ st1 vD = d ∧ st1 vT = s vT := by
        have hCnU : vC ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hDnU : vD ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hTnU : vT ∉ vU := fun h => by
          have := freshVars_ge _ _ h; exact (hFresh _ (by omega)).1 rfl
        have hTneD : vT ≠ vD := (hFresh vD (by omega)).1.symm
        have hTneC : vT ≠ vC := (hFresh vC (by omega)).1.symm
        dsimp only [st1]
        refine ⟨?_, ?_, ?_⟩
        · rw [updateList_of_not_mem _ _ _ hCnU]; simp [st0, vC, vD]
        · rw [updateList_of_not_mem _ _ _ hDnU]; simp [st0]
        · rw [updateList_of_not_mem _ _ _ hTnU]
          dsimp only [st0]
          rw [State.update_ne _ hTneD, State.update_ne _ hTneC]
      rw [hUmap, hst1_cdt.1, hst1_cdt.2.1, hst1_cdt.2.2] at hPackEnd
      have husEq : us = V.map uEnd :=
        packList_injective (by rw [husLen, hU_len, List.length_map]) (hPackEnd.trans huEndPack.symm)
      have hSubU : ∀ x ∈ V, updateList st1 V (vU.map st1) x = uEnd x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hlenU : (vU.map st1).length = V.length := by rw [List.length_map, hU_len]
        rw [updateList_getElem st1 hVNodup hlenU j hj]
        have hElem : (vU.map st1)[j]'(by omega) = (V.map uEnd)[j]'(by simp [hj]) := by
          simp [hUmap, husEq]
        simpa using hElem
      have hbF : bEval b uEnd = false := by
        change ¬ substVarList (List.zip V vU) (bAssn b) st1 at hNotG
        rw [substVarList_zip_eval V vU (bAssn b) st1 hU_len.symm hDisjVU] at hNotG
        rw [← bEval_agree (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_left _ hx)))]
        exact Bool.eq_false_iff.mpr hNotG
      have hQu : Q uEnd := by
        change substVarList (List.zip V vU) Q st1 at hPost
        rw [substVarList_zip_eval V vU Q st1 hU_len.symm hDisjVU] at hPost
        refine (hSQ _ uEnd ?_).mp hPost
        intro x hx
        by_cases hxV : x ∈ V
        · exact hSubU x hxV
        · have hxNotU : x ∉ vU := fun hu =>
            (hFresh _ (freshVars_ge _ _ hu |> fun h => by omega)).2.1 hx
          have hxNotW : x ∉ varsS (.whileLoop b body) := fun hw => hxV (Finset.mem_toList.mpr hw)
          have hxneD : x ≠ vD := fun e => (hFresh vD (by omega)).2.1 (e ▸ hx)
          have hxneC : x ≠ vC := fun e => (hFresh vC (by omega)).2.1 (e ▸ hx)
          rw [updateList_of_not_mem st1 V (vU.map st1) hxV]
          dsimp only [st1, st0]
          rw [updateList_of_not_mem _ vU us hxNotU,
              State.update_ne _ hxneD, State.update_ne _ hxneC, huEndOut x hxNotW]
      exact ⟨hbF, hQu⟩
    · intro hbF hQu
      dsimp only [exitGood]
      rw [existsVarList_iff]
      have hLenVU : (V.map uEnd).length = vU.length := by rw [List.length_map, hU_len]
      refine ⟨V.map uEnd, hLenVU, ?_, ?_, ?_⟩
      · set st0 := (s.update vC c).update vD d
        set st1 := updateList st0 vU (V.map uEnd)
        have hUmap : vU.map st1 = V.map uEnd := by
          apply List.ext_getElem (by rw [List.length_map, hLenVU])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjU : j < vU.length := by simpa using hj₁
          dsimp only [st1]
          simpa [vU] using updateList_getElem st0 (freshVars_nodup _ _) hLenVU j hjU
        have hCnU : vC ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hDnU : vD ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hTnU : vT ∉ vU := fun h => by
          have := freshVars_ge _ _ h; exact (hFresh _ (by omega)).1 rfl
        have hTneD : vT ≠ vD := (hFresh vD (by omega)).1.symm
        have hTneC : vT ≠ vC := (hFresh vC (by omega)).1.symm
        have hC : st1 vC = c := by dsimp only [st1]; rw [updateList_of_not_mem _ _ _ hCnU]; simp [st0, vC, vD]
        have hD : st1 vD = d := by dsimp only [st1]; rw [updateList_of_not_mem _ _ _ hDnU]; simp [st0]
        have hT : st1 vT = s vT := by
          dsimp only [st1]
          rw [updateList_of_not_mem _ _ _ hTnU]
          dsimp only [st0]
          rw [State.update_ne _ hTneD, State.update_ne _ hTneC]
        rw [hUmap, hC, hD, hT]
        exact huEndPack
      · set st0 := (s.update vC c).update vD d
        set st1 := updateList st0 vU (V.map uEnd)
        have hUmap : vU.map st1 = V.map uEnd := by
          apply List.ext_getElem (by rw [List.length_map, hLenVU])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjU : j < vU.length := by simpa using hj₁
          dsimp only [st1]
          simpa [vU] using updateList_getElem st0 (freshVars_nodup _ _) hLenVU j hjU
        have hSubU : ∀ x ∈ V, updateList st1 V (vU.map st1) x = uEnd x := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hlenU : (vU.map st1).length = V.length := by rw [List.length_map, hU_len]
          rw [updateList_getElem st1 hVNodup hlenU j hj]
          have hElem : (vU.map st1)[j]'(by omega) = (V.map uEnd)[j]'(by simp [hj]) := by
            simp [hUmap]
          simpa using hElem
        change ¬ substVarList (List.zip V vU) (bAssn b) st1
        rw [substVarList_zip_eval V vU (bAssn b) st1 hU_len.symm hDisjVU]
        change ¬ (bEval b (updateList st1 V (vU.map st1)) = true)
        rw [bEval_agree (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_left _ hx))), hbF]
        simp
      · set st0 := (s.update vC c).update vD d
        set st1 := updateList st0 vU (V.map uEnd)
        have hUmap : vU.map st1 = V.map uEnd := by
          apply List.ext_getElem (by rw [List.length_map, hLenVU])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjU : j < vU.length := by simpa using hj₁
          dsimp only [st1]
          simpa [vU] using updateList_getElem st0 (freshVars_nodup _ _) hLenVU j hjU
        have hSubU : ∀ x ∈ V, updateList st1 V (vU.map st1) x = uEnd x := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hlenU : (vU.map st1).length = V.length := by rw [List.length_map, hU_len]
          rw [updateList_getElem st1 hVNodup hlenU j hj]
          have hElem : (vU.map st1)[j]'(by omega) = (V.map uEnd)[j]'(by simp [hj]) := by
            simp [hUmap]
          simpa using hElem
        change substVarList (List.zip V vU) Q st1
        rw [substVarList_zip_eval V vU Q st1 hU_len.symm hDisjVU]
        refine (hSQ _ uEnd ?_).mpr hQu
        intro x hx
        by_cases hxV : x ∈ V
        · exact hSubU x hxV
        · have hxNotU : x ∉ vU := fun hu =>
            (hFresh _ (freshVars_ge _ _ hu |> fun h => by omega)).2.1 hx
          have hxNotW : x ∉ varsS (.whileLoop b body) := fun hw => hxV (Finset.mem_toList.mpr hw)
          have hxneD : x ≠ vD := fun e => (hFresh vD (by omega)).2.1 (e ▸ hx)
          have hxneC : x ≠ vC := fun e => (hFresh vC (by omega)).2.1 (e ▸ hx)
          rw [updateList_of_not_mem st1 V (vU.map st1) hxV]
          dsimp only [st1, st0]
          rw [updateList_of_not_mem _ vU (V.map uEnd) hxNotU,
              State.update_ne _ hxneD, State.update_ne _ hxneC, huEndOut x hxNotW]
  -- Helper 2 (Completeness of trace): every `WhileIter b body n s t` yields a Gödel-coded trace
  have hTraceComplete :
      ∀ (s t : State), WhileIter b body (s vT) s t →
        ∃ c d : ℕ,
          let sCD := (s.update vC c).update vD d
          traceStart sCD ∧ allSteps sCD ∧ exitOnly sCD ∧ (Q t → exitGood sCD) := by
    -- Extract the full list of intermediate states of length `n + 1`
    have hStates : ∀ (n : ℕ) (s₀ t₀ : State), WhileIter b body n s₀ t₀ →
        ∃ (tr : List State) (hLen : tr.length = n + 1),
          tr[0]'(hLen ▸ Nat.zero_lt_succ n) = s₀ ∧
          tr[n]'(hLen ▸ Nat.lt_succ_self n) = t₀ ∧
          bEval b t₀ = false ∧
          (∀ i (hi : i < n),
            bEval b (tr[i]'(hLen ▸ Nat.lt_succ_of_lt hi)) = true ∧
            BigStep body (tr[i]'(hLen ▸ Nat.lt_succ_of_lt hi))
              (tr[i + 1]'(hLen ▸ Nat.succ_lt_succ hi))) := by
      intro n
      induction n with
      | zero =>
        intro s₀ t₀ hIter
        cases hIter with
        | zero hb => exact ⟨[s₀], rfl, rfl, rfl, hb, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ n ih =>
        intro s₀ t₀ hIter
        cases hIter with
        | succ hb hBody hRest =>
          obtain ⟨tr, hLen, h0, hLast, hbEnd, hSteps⟩ := ih _ _ hRest
          refine ⟨s₀ :: tr, by simpa using hLen, rfl, ?_, hbEnd, ?_⟩
          · simpa using hLast
          · intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨hb, h0 ▸ hBody⟩
            | succ i =>
              simp only [List.getElem_cons_succ]
              exact hSteps i (Nat.lt_of_succ_lt_succ hi)
    intro s t hIter
    obtain ⟨tr, hLen, h0, hLast, hbEnd, hSteps⟩ := hStates (s vT) s t hIter
    let codes : List ℕ := tr.map (fun st => packList (V.map st))
    obtain ⟨c, d, hBeta⟩ := godel_beta_lemma codes
    have hCodeAt : ∀ i (hi : i < s vT + 1),
        godelBeta c d i = packList (V.map (tr[i]'(by omega))) := by
      intro i hi
      have hlenC : i < codes.length := by simpa [codes, hLen] using hi
      simpa [codes] using hBeta i hlenC
    set sCD : State := (s.update vC c).update vD d
    have hStart : traceStart sCD := by
      change packList (V.map sCD) = godelBeta (sCD vC) (sCD vD) 0
      have hVmap : V.map sCD = V.map s :=
        List.map_congr_left (fun x hx => by
          have hxlt : x < base := hV_lt_base x hx
          have hxD : x ≠ vD := Nat.ne_of_lt (Nat.lt_of_lt_of_le hxlt (Nat.le_succ base))
          have hxC : x ≠ vC := Nat.ne_of_lt hxlt
          dsimp only [sCD]
          rw [State.update_ne _ hxD, State.update_ne _ hxC])
      have hCD_C : sCD vC = c := by
        dsimp only [sCD]; rw [State.update_ne _ (by omega : vC ≠ vD), State.update_eq]
      have hCD_D : sCD vD = d := by dsimp only [sCD]; exact State.update_eq _ _ _
      rw [hVmap, hCD_C, hCD_D, hCodeAt 0 (Nat.zero_lt_succ _), h0]
    have hAll : allSteps sCD := by
      intro i hi
      have hi' : i < s vT := by
        simp only [FOTerm.eval, State.update_eq] at hi
        have hTneI : vT ≠ vI := (hFresh vI (by omega)).1.symm
        have hTneD : vT ≠ vD := (hFresh vD (by omega)).1.symm
        have hTneC : vT ≠ vC := (hFresh vC (by omega)).1.symm
        rw [State.update_ne _ hTneI] at hi
        dsimp only [sCD] at hi
        rwa [State.update_ne _ hTneD, State.update_ne _ hTneC] at hi
      obtain ⟨hbI, hBodyI⟩ := hSteps i hi'
      let ui : State := tr[i]'(by omega)
      let wi : State := tr[i + 1]'(by omega)
      dsimp only [stepAtI]
      rw [existsVarList_iff]
      have hLenUi : (V.map ui).length = vU.length := by rw [List.length_map, hU_len]
      have hLenWi : (V.map wi).length = vW.length := by rw [List.length_map, hW_len]
      refine ⟨V.map ui, hLenUi, ?_⟩
      rw [existsVarList_iff]
      refine ⟨V.map wi, hLenWi, ?_⟩
      set st0 := sCD.update vI i
      set st1 := updateList st0 vU (V.map ui)
      set st2 := updateList st1 vW (V.map wi)
      have hUmap : vU.map st2 = V.map ui := by
        apply List.ext_getElem (by rw [List.length_map, hLenUi])
        intro j hj₁ hj₂
        simp only [List.getElem_map]
        have hjU : j < vU.length := by simpa using hj₁
        have hUjNotW : vU[j]'hjU ∉ vW := fun hw => hDisjUW _ (List.getElem_mem hjU) _ hw rfl
        dsimp only [st2, st1]
        rw [updateList_of_not_mem (updateList st0 vU (V.map ui)) vW (V.map wi) hUjNotW,
            updateList_getElem st0 (freshVars_nodup _ _) hLenUi j hjU]
        simp
      have hWmap : vW.map st2 = V.map wi := by
        apply List.ext_getElem (by rw [List.length_map, hLenWi])
        intro j hj₁ hj₂
        simp only [List.getElem_map]
        have hjW : j < vW.length := by simpa using hj₁
        dsimp only [st2]
        simpa [vW] using updateList_getElem st1 (freshVars_nodup _ _) hLenWi j hjW
      have hst2_cdi : st2 vC = c ∧ st2 vD = d ∧ st2 vI = i := by
        have hCnotW : vC ∉ vW := fun h => by have := freshVars_ge _ _ h; omega
        have hCnotU : vC ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hDnotW : vD ∉ vW := fun h => by have := freshVars_ge _ _ h; omega
        have hDnotU : vD ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hInotW : vI ∉ vW := fun h => by have := freshVars_ge _ _ h; omega
        have hInotU : vI ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        dsimp only [st2, st1]
        refine ⟨?_, ?_, ?_⟩
        · rw [updateList_of_not_mem _ _ _ hCnotW, updateList_of_not_mem _ _ _ hCnotU]
          simp [st0, sCD, vC, vD, vI]
        · rw [updateList_of_not_mem _ _ _ hDnotW, updateList_of_not_mem _ _ _ hDnotU]
          simp [st0, sCD, vD, vI]
        · rw [updateList_of_not_mem _ _ _ hInotW, updateList_of_not_mem _ _ _ hInotU]
          simp [st0]
      have hSubU : ∀ x ∈ V, updateList st2 V (vU.map st2) x = ui x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hlenU : (vU.map st2).length = V.length := by rw [List.length_map, hU_len]
        rw [updateList_getElem st2 hVNodup hlenU j hj]
        have hElem : (vU.map st2)[j]'(by omega) = (V.map ui)[j]'(by simp [hj]) := by
          simp [hUmap]
        simpa using hElem
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change packList (vU.map st2) = godelBeta (st2 vC) (st2 vD) (st2 vI)
        rw [hUmap, hst2_cdi.1, hst2_cdi.2.1, hst2_cdi.2.2, hCodeAt i (by omega)]
      · change packList (vW.map st2) = godelBeta (st2 vC) (st2 vD) (st2 vI + 1)
        rw [hWmap, hst2_cdi.1, hst2_cdi.2.1, hst2_cdi.2.2, hCodeAt (i + 1) (by omega)]
      · change substVarList (List.zip V vU) (bAssn b) st2
        rw [substVarList_zip_eval V vU (bAssn b) st2 hU_len.symm hDisjVU]
        change bEval b (updateList st2 V (vU.map st2)) = true
        rw [bEval_agree (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_left _ hx)))]
        exact hbI
      · change substVarList (List.zip V vU) rawStep st2
        rw [substVarList_zip_eval V vU rawStep st2 hU_len.symm hDisjVU]
        obtain ⟨t', ht'Step, ht'Eq⟩ :=
          bigStep_coincidence hBodyI
            (fun x hx => (hSubU x (Finset.mem_toList.mpr (Finset.mem_union_right _ hx))).symm)
        intro hW
        apply hW t' ht'Step
        dsimp only [eqVW]
        rw [eqVarList_zip_iff V vW hW_len.symm]
        intro j hj
        have hjW : j < vW.length := by rw [hW_len]; exact hj
        have hWjNotBody : vW[j]'hjW ∉ assignedVars body := fun ha =>
          (hFresh _ (freshVars_ge _ _ (List.getElem_mem hjW) |> fun h => by omega)).2.2
            (Finset.mem_union_right _ (assignedVars_subset_varsS body ha))
        have hWjNotV : vW[j]'hjW ∉ V := fun hv =>
          hDisjVW _ hv _ (List.getElem_mem hjW) rfl
        have ht'Wj : t' (vW[j]'hjW) = wi V[j] := by
          rw [bigStep_frame ht'Step _ hWjNotBody,
              updateList_of_not_mem st2 V (vU.map st2) hWjNotV]
          dsimp only [st2]
          rw [updateList_getElem st1 (freshVars_nodup _ _) hLenWi j hjW]
          simp
        have ht'Vj : t' V[j] = wi V[j] := by
          by_cases hInBody : V[j] ∈ varsS body
          · exact (ht'Eq _ hInBody).symm
          · have hna : V[j] ∉ assignedVars body :=
              fun ha => hInBody (assignedVars_subset_varsS body ha)
            rw [bigStep_frame ht'Step _ hna, hSubU _ (List.getElem_mem hj)]
            exact (bigStep_frame hBodyI _ hna).symm
        rw [ht'Vj, ht'Wj]
    have hExOnly : exitOnly sCD := by
      dsimp only [exitOnly]
      rw [existsVarList_iff]
      have hLenT : (V.map t).length = vU.length := by rw [List.length_map, hU_len]
      refine ⟨V.map t, hLenT, ?_, ?_⟩
      · set st1 := updateList sCD vU (V.map t)
        have hUmap : vU.map st1 = V.map t := by
          apply List.ext_getElem (by rw [List.length_map, hLenT])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjU : j < vU.length := by simpa using hj₁
          dsimp only [st1]
          simpa [vU] using updateList_getElem sCD (freshVars_nodup _ _) hLenT j hjU
        have hCnU : vC ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hDnU : vD ∉ vU := fun h => by have := freshVars_ge _ _ h; omega
        have hTnU : vT ∉ vU := fun h => by
          have := freshVars_ge _ _ h; exact (hFresh _ (by omega)).1 rfl
        have hTneD : vT ≠ vD := (hFresh vD (by omega)).1.symm
        have hTneC : vT ≠ vC := (hFresh vC (by omega)).1.symm
        have hC : st1 vC = c := by dsimp only [st1]; rw [updateList_of_not_mem _ _ _ hCnU]; simp [sCD, vC, vD]
        have hD : st1 vD = d := by dsimp only [st1]; rw [updateList_of_not_mem _ _ _ hDnU]; simp [sCD]
        have hT : st1 vT = s vT := by
          dsimp only [st1]
          rw [updateList_of_not_mem _ _ _ hTnU]
          dsimp only [sCD]
          rw [State.update_ne _ hTneD, State.update_ne _ hTneC]
        change packList (vU.map st1) = godelBeta (st1 vC) (st1 vD) (st1 vT)
        rw [hUmap, hC, hD, hT, hCodeAt (s vT) (Nat.lt_succ_self _), hLast]
      · set st1 := updateList sCD vU (V.map t)
        have hUmap : vU.map st1 = V.map t := by
          apply List.ext_getElem (by rw [List.length_map, hLenT])
          intro j hj₁ hj₂
          simp only [List.getElem_map]
          have hjU : j < vU.length := by simpa using hj₁
          dsimp only [st1]
          simpa [vU] using updateList_getElem sCD (freshVars_nodup _ _) hLenT j hjU
        have hSubU : ∀ x ∈ V, updateList st1 V (vU.map st1) x = t x := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hlenU : (vU.map st1).length = V.length := by rw [List.length_map, hU_len]
          rw [updateList_getElem st1 hVNodup hlenU j hj]
          have hElem : (vU.map st1)[j]'(by omega) = (V.map t)[j]'(by simp [hj]) := by
            simp [hUmap]
          simpa using hElem
        change ¬ substVarList (List.zip V vU) (bAssn b) st1
        rw [substVarList_zip_eval V vU (bAssn b) st1 hU_len.symm hDisjVU]
        change ¬ (bEval b (updateList st1 V (vU.map st1)) = true)
        rw [bEval_agree (fun x hx => hSubU x (Finset.mem_toList.mpr (Finset.mem_union_left _ hx))), hbEnd]
        simp
    refine ⟨c, d, hStart, hAll, hExOnly, ?_⟩
    intro hQt
    obtain ⟨uEnd, hmkIter, hExF, _, hMkGood⟩ := hTraceSound s c d hStart hAll
    have hbF := hExF hExOnly
    have hIter' := hmkIter hbF
    have hEqEnd : uEnd = t := (whileIter_unique hIter' hIter).2
    exact hMkGood hbF (hEqEnd ▸ hQt)
  -- Conclude both `exFormula` and `allFormula` equalities!
  constructor
  · have hEq : (fun s => ∃ t, WhileIter b body (s vT) s t ∧ Q t) = exFormula := by
      funext s
      apply propext
      constructor
      · rintro ⟨t, hIter, hQt⟩
        obtain ⟨c, d, hStart, hAll, _, hGood⟩ := hTraceComplete s t hIter
        exact ⟨c, d, ⟨hStart, hAll⟩, hGood hQt⟩
      · rintro ⟨c, d, ⟨hStart, hAll⟩, hGood⟩
        obtain ⟨uEnd, hmkIter, _, hGoodSound, _⟩ := hTraceSound s c d hStart hAll
        obtain ⟨hbF, hQu⟩ := hGoodSound hGood
        exact ⟨uEnd, hmkIter hbF, hQu⟩
    rw [hEq]
    exact hExFO
  · have hEq : (fun s => ∀ t, WhileIter b body (s vT) s t → Q t) = allFormula := by
      funext s
      apply propext
      constructor
      · intro hAllT c d ⟨⟨hStart, hAll⟩, hExO⟩
        obtain ⟨uEnd, hmkIter, hExF, _, hMkGood⟩ := hTraceSound s c d hStart hAll
        have hbF := hExF hExO
        exact hMkGood hbF (hAllT uEnd (hmkIter hbF))
      · intro hAllF t hIter
        obtain ⟨c, d, hStart, hAll, hExO, _⟩ := hTraceComplete s t hIter
        have hGood := hAllF c d ⟨⟨hStart, hAll⟩, hExO⟩
        obtain ⟨uEnd, hmkIter, _, hGoodSound, _⟩ := hTraceSound s c d hStart hAll
        obtain ⟨hbF, hQu⟩ := hGoodSound hGood
        have hEqEnd : uEnd = t := (whileIter_unique (hmkIter hbF) hIter).2
        exact hEqEnd ▸ hQu
    rw [hEq]
    exact hAllFO

/-- Finite-variable coincidence lemma for iteration-indexed loops `WhileIter b body k`. -/
theorem whileIter_coincidence {b : BExpr} {body : Stmt} {k : ℕ} {s₁ s₂ t₁ : State}
    (h : WhileIter b body k s₁ t₁)
    (hEq : ∀ x ∈ varsS (.whileLoop b body), s₁ x = s₂ x) :
    ∃ t₂, WhileIter b body k s₂ t₂ ∧ (∀ x ∈ varsS (.whileLoop b body), t₁ x = t₂ x) := by
  induction h generalizing s₂ with
  | zero hb =>
    have hb₂ : bEval b s₂ = false := by
      rw [← bEval_agree (fun x hx => hEq x (Finset.mem_union_left _ hx))]; exact hb
    exact ⟨s₂, .zero hb₂, hEq⟩
  | @succ _ _ m _ hb hBody _ ih =>
    have hb₂ : bEval b s₂ = true := by
      rw [← bEval_agree (fun x hx => hEq x (Finset.mem_union_left _ hx))]; exact hb
    obtain ⟨m₂, hm₂, hmEq⟩ :=
      bigStep_coincidence hBody (fun x hx => hEq x (Finset.mem_union_right _ hx))
    have hmEqW : ∀ x ∈ varsS (.whileLoop b body), m x = m₂ x := by
      intro x hx
      by_cases hxc : x ∈ varsS body
      · exact hmEq x hxc
      · have hna : x ∉ assignedVars body := fun ha => hxc (assignedVars_subset_varsS _ ha)
        rw [bigStep_frame hBody x hna, bigStep_frame hm₂ x hna, hEq x hx]
    obtain ⟨t₂, ht₂, ht₂Eq⟩ := ih hmEqW
    exact ⟨t₂, .succ hb₂ hm₂ ht₂, ht₂Eq⟩

/-- **Cook's Arithmetic Expressiveness Theorem (`IsExpressive ℒ_FO`):**
First-order arithmetic over `ℕ` (`ℒ_FO`) is expressive for the imperative `While` language:
for every statement `c` and first-order assertion `Q ∈ ℒ_FO`, `wlp c Q ∈ ℒ_FO`. -/
theorem cook78_fo_arithmetic_isExpressive : IsExpressive ℒ_FO := by
  intro c
  induction c with
  | skip =>
    intro Q hQ
    rw [wlp_skip]; exact hQ
  | assign x a =>
    intro Q hQ
    rw [wlp_assign]; exact fo_mem_substAssn hQ x a
  | seq c₁ c₂ ih₁ ih₂ =>
    intro Q hQ
    rw [wlp_seq]; exact ih₁ _ (ih₂ Q hQ)
  | ifElse b c₁ c₂ ih₁ ih₂ =>
    intro Q hQ
    rw [wlp_ifElse]
    exact fo_mem_and
      (fo_mem_imp (fo_mem_bAssn b) (ih₁ Q hQ))
      (fo_mem_imp (fo_mem_not (fo_mem_bAssn b)) (ih₂ Q hQ))
  | whileLoop b body ih =>
    intro Q hQ
    obtain ⟨SQ, hSQ⟩ := fo_isFOClosed.finite_support hQ
    let vT : ℕ := freshBase (SQ ∪ varsS (.whileLoop b body))
    have hvT_all : vT ∉ SQ ∪ varsS (.whileLoop b body) := not_mem_of_freshBase_le (Nat.le_refl vT)
    have hvT_SQ : vT ∉ SQ := fun h => hvT_all (Finset.mem_union_left _ h)
    have hvT_W : vT ∉ varsS (.whileLoop b body) := fun h => hvT_all (Finset.mem_union_right _ h)
    have hAllIter := (fo_whileIter_definable ih hQ vT ⟨SQ, hSQ, hvT_SQ, hvT_W⟩).2
    have hEq : wlp (.whileLoop b body) Q =
        forallVar vT (fun s => ∀ t, WhileIter b body (s vT) s t → Q t) := by
      funext s
      apply propext
      simp only [wlp, forallVar, State.update_eq]
      constructor
      · intro hW k t hIter
        obtain ⟨t', ht'Iter, ht'Eq⟩ :=
          whileIter_coincidence hIter
            (fun x hx => State.update_ne s (fun e => by subst e; exact hvT_W hx) k)
        have hBig : BigStep (.whileLoop b body) (s.update vT k) t :=
          bigStep_while_iff_exists_iter.mpr ⟨k, hIter⟩
        have hBig' : BigStep (.whileLoop b body) s t' :=
          bigStep_while_iff_exists_iter.mpr ⟨k, ht'Iter⟩
        have htAgree : ∀ x ∈ SQ, t' x = t x := by
          intro x hx
          by_cases hxW : x ∈ varsS (.whileLoop b body)
          · exact (ht'Eq x hxW).symm
          · have hna : x ∉ assignedVars (.whileLoop b body) :=
              fun ha => hxW (assignedVars_subset_varsS _ ha)
            rw [bigStep_frame hBig' x hna, bigStep_frame hBig x hna,
                State.update_ne s (fun e => by subst e; exact hvT_SQ hx) k]
        exact (hSQ t' t htAgree).mp (hW t' hBig')
      · intro hAll t hBig
        obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hBig
        obtain ⟨t', ht'Iter, ht'Eq⟩ :=
          whileIter_coincidence hk
            (fun x hx => (state_update_ne_of_not_mem s hvT_W hx k).symm)
        have hBig' : BigStep (.whileLoop b body) (s.update vT k) t' :=
          bigStep_while_iff_exists_iter.mpr ⟨k, ht'Iter⟩
        have htAgree : ∀ x ∈ SQ, t' x = t x := by
          intro x hx
          by_cases hxW : x ∈ varsS (.whileLoop b body)
          · exact (ht'Eq x hxW).symm
          · have hna : x ∉ assignedVars (.whileLoop b body) :=
              fun ha => hxW (assignedVars_subset_varsS _ ha)
            rw [bigStep_frame hBig' x hna, bigStep_frame hBig x hna,
                state_update_ne_of_not_mem s hvT_SQ hx k]
        exact (hSQ t' t htAgree).mp (hAll k t' ht'Iter)
    rw [hEq]
    exact fo_mem_forallVar vT hAllIter

/-- Corollary: `ℒ_FO` is also `sp`-expressive (`IsSPExpressive ℒ_FO`). -/
theorem cook78_fo_arithmetic_isSPExpressive : IsSPExpressive ℒ_FO :=
  (isExpressive_iff_isSPExpressive fo_isFOClosed).mp cook78_fo_arithmetic_isExpressive

/-- Corollary: Hoare Logic over first-order arithmetic `ℒ_FO` with oracle `Th(ℕ)` is both
sound and complete for all valid partial-correctness triples with first-order assertions. -/
theorem cook78_fo_arithmetic_complete {P Q : Assertion} {c : Stmt}
    (hP : P ∈ ℒ_FO) (hQ : Q ∈ ℒ_FO) :
    HoareProvable ℒ_FO P c Q ↔ ValidTriple P c Q :=
  cook78_sound_and_complete fo_isFOClosed.toIsAssertionLang cook78_fo_arithmetic_isExpressive hP hQ

/-! ## Section 7: Total-Correctness Hoare Logic (Soundness & Relative Completeness) -/

/-- Total-correctness Hoare Logic `HoareTotalProvable ℒ P c Q` with a well-founded
natural-number loop variant `V : State → ℕ` in the `whileTotal` rule. -/
inductive HoareTotalProvable (ℒ : Set Assertion) : Assertion → Stmt → Assertion → Prop where
  | skip {P : Assertion} (hP : P ∈ ℒ) :
      HoareTotalProvable ℒ P .skip P
  | assign {Q : Assertion} (x : Var) (a : AExpr) (hQ : Q ∈ ℒ) (hSub : substAssn Q x a ∈ ℒ) :
      HoareTotalProvable ℒ (substAssn Q x a) (.assign x a) Q
  | seq {P R Q : Assertion} {c₁ c₂ : Stmt}
      (h₁ : HoareTotalProvable ℒ P c₁ R) (h₂ : HoareTotalProvable ℒ R c₂ Q) :
      HoareTotalProvable ℒ P (.seq c₁ c₂) Q
  | ifElse {P Q : Assertion} {b : BExpr} {c₁ c₂ : Stmt}
      (hP : P ∈ ℒ)
      (h₁ : HoareTotalProvable ℒ (andAssn P (bAssn b)) c₁ Q)
      (h₂ : HoareTotalProvable ℒ (andAssn P (notAssn (bAssn b))) c₂ Q) :
      HoareTotalProvable ℒ P (.ifElse b c₁ c₂) Q
  | whileTotal {I : Assertion} {b : BExpr} {c : Stmt} (V : State → ℕ)
      (hI : I ∈ ℒ)
      (hPreV : ∀ n : ℕ, (fun s => I s ∧ bEval b s = true ∧ V s = n) ∈ ℒ)
      (hPostV : ∀ n : ℕ, (fun s => I s ∧ V s < n) ∈ ℒ)
      (hBody : ∀ n : ℕ,
        HoareTotalProvable ℒ (fun s => I s ∧ bEval b s = true ∧ V s = n) c
          (fun s => I s ∧ V s < n))
      (hPost : andAssn I (notAssn (bAssn b)) ∈ ℒ) :
      HoareTotalProvable ℒ I (.whileLoop b c) (andAssn I (notAssn (bAssn b)))
  | conseq {P' P Q Q' : Assertion} {c : Stmt}
      (hP' : P' ∈ ℒ) (hQ' : Q' ∈ ℒ)
      (hPre : ValidImpl P' P) (hDer : HoareTotalProvable ℒ P c Q) (hPost : ValidImpl Q Q') :
      HoareTotalProvable ℒ P' c Q'

/-- **Soundness of Total-Correctness Hoare Logic:**
Every derivable total-correctness triple `HoareTotalProvable ℒ P c Q` is semantically valid
(`ValidTotal P c Q`), guaranteeing both termination and postcondition satisfaction. -/
theorem cook78_hoare_total_sound {ℒ : Set Assertion} {P Q : Assertion} {c : Stmt}
    (h : HoareTotalProvable ℒ P c Q) : ValidTotal P c Q := by
  induction h with
  | skip _ => intro s hP; exact ⟨s, .skip s, hP⟩
  | assign x a _ _ => intro s hSub; exact ⟨s.update x (aEval a s), .assign x a s, hSub⟩
  | seq _ _ ih₁ ih₂ =>
    intro s hP
    obtain ⟨m, h₁, hR⟩ := ih₁ s hP
    obtain ⟨t, h₂, hQ⟩ := ih₂ m hR
    exact ⟨t, .seq h₁ h₂, hQ⟩
  | @ifElse _ _ b _ _ _ _ _ ih₁ ih₂ =>
    intro s hP
    cases hb : bEval b s with
    | true =>
      obtain ⟨t, h₁, hQ⟩ := ih₁ s ⟨hP, hb⟩
      exact ⟨t, .ifTrue hb h₁, hQ⟩
    | false =>
      have hnb : notAssn (bAssn b) s := by simp [notAssn, bAssn, hb]
      obtain ⟨t, h₂, hQ⟩ := ih₂ s ⟨hP, hnb⟩
      exact ⟨t, .ifFalse hb h₂, hQ⟩
  | @whileTotal I b body V _ _ _ _ _ ihBody =>
    intro s hI
    have hStrong : ∀ n s, I s → V s = n →
        ∃ t, BigStep (.whileLoop b body) s t ∧ andAssn I (notAssn (bAssn b)) t := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hIs hVn
        cases hb : bEval b s with
        | false =>
          exact ⟨s, .whileFalse hb, hIs, by simp [notAssn, bAssn, hb]⟩
        | true =>
          obtain ⟨m, hBody, hIm, hVmLt⟩ := ihBody n s ⟨hIs, hb, hVn⟩
          obtain ⟨t, hRest, hPost⟩ := ih (V m) hVmLt m hIm rfl
          exact ⟨t, .whileTrue hb hBody hRest, hPost⟩
    exact hStrong (V s) s hI rfl
  | conseq _ _ hPre _ hPost ih =>
    intro s hP'
    obtain ⟨t, hStep, hQ⟩ := ih s (hPre s hP')
    exact ⟨t, hStep, hPost t hQ⟩

/-- Exact remaining iteration count of `whileLoop b c` from store `s` (returns `0` when the loop
diverges from `s`). -/
noncomputable def exactWhileIters (b : BExpr) (c : Stmt) (s : State) : ℕ :=
  open Classical in
  if h : ∃ k t, WhileIter b c k s t then Nat.find h else 0

/-- Characterization of `exactWhileIters` on any terminating loop execution. -/
theorem exactWhileIters_eq_of_iter {b : BExpr} {c : Stmt} {k : ℕ} {s t : State}
    (h : WhileIter b c k s t) : exactWhileIters b c s = k := by
  classical
  unfold exactWhileIters
  have hex : ∃ k' t', WhileIter b c k' s t' := ⟨k, t, h⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨t', ht'⟩ := Nat.find_spec hex
  exact (whileIter_unique ht' h).1

/-- Total-correctness expressiveness: `ℒ` contains `wp c Q` for all `c` and `Q ∈ ℒ`, as well as
the exact iteration-count variant predicates for `whileLoop`. -/
def IsTotalExpressive (ℒ : Set Assertion) : Prop :=
  (∀ c Q, Q ∈ ℒ → wp c Q ∈ ℒ) ∧
  (∀ b c Q, Q ∈ ℒ → ∀ n : ℕ,
    (fun s => wp (.whileLoop b c) Q s ∧ bEval b s = true ∧ exactWhileIters b c s = n) ∈ ℒ ∧
    (fun s => wp (.whileLoop b c) Q s ∧ exactWhileIters b c s < n) ∈ ℒ)

/-- **Relative Completeness of Total-Correctness Hoare Logic:**
Whenever `ℒ` is total-expressive, every valid total-correctness triple `[P] c [Q]` with
`P, Q ∈ ℒ` is derivable in `HoareTotalProvable ℒ`. -/
theorem cook78_total_relative_completeness {ℒ : Set Assertion}
    (hℒ : IsAssertionLang ℒ) (hTExp : IsTotalExpressive ℒ)
    {P Q : Assertion} {c : Stmt}
    (hP : P ∈ ℒ) (hQ : Q ∈ ℒ) (hVal : ValidTotal P c Q) :
    HoareTotalProvable ℒ P c Q := by
  induction c generalizing P Q with
  | skip =>
    have hImp : ValidImpl P Q := fun s hPs => by
      obtain ⟨t, hStep, hQt⟩ := hVal s hPs; cases hStep; exact hQt
    exact .conseq hP hQ hImp (.skip hQ) (fun _ h => h)
  | assign x a =>
    have hImp : ValidImpl P (substAssn Q x a) := fun s hPs => by
      obtain ⟨t, hStep, hQt⟩ := hVal s hPs; cases hStep; exact hQt
    exact .conseq hP hQ hImp (.assign x a hQ (hℒ.mem_subst hQ x a)) (fun _ h => h)
  | seq c₁ c₂ ih₁ ih₂ =>
    let R : Assertion := wp c₂ Q
    have hR : R ∈ ℒ := hTExp.1 c₂ Q hQ
    have hVal₁ : ValidTotal P c₁ R := fun s hPs => by
      obtain ⟨t, hSeq, hQt⟩ := hVal s hPs
      cases hSeq with | seq h₁ h₂ => exact ⟨_, h₁, t, h₂, hQt⟩
    have hVal₂ : ValidTotal R c₂ Q := fun m hRm => hRm
    exact .seq (ih₁ hP hR hVal₁) (ih₂ hR hQ hVal₂)
  | ifElse b c₁ c₂ ih₁ ih₂ =>
    have hPb : andAssn P (bAssn b) ∈ ℒ := hℒ.mem_and hP (hℒ.mem_bAssn b)
    have hPnb : andAssn P (notAssn (bAssn b)) ∈ ℒ :=
      hℒ.mem_and hP (hℒ.mem_not (hℒ.mem_bAssn b))
    have hVal₁ : ValidTotal (andAssn P (bAssn b)) c₁ Q := fun s ⟨hPs, hb⟩ => by
      obtain ⟨t, hIf, hQt⟩ := hVal s hPs
      cases hIf with
      | ifTrue _ h₁ => exact ⟨t, h₁, hQt⟩
      | ifFalse hb' _ => rw [hb] at hb'; cases hb'
    have hVal₂ : ValidTotal (andAssn P (notAssn (bAssn b))) c₂ Q := fun s ⟨hPs, hnb⟩ => by
      have hbF : bEval b s = false := Bool.eq_false_iff.mpr hnb
      obtain ⟨t, hIf, hQt⟩ := hVal s hPs
      cases hIf with
      | ifTrue hb' _ => rw [hbF] at hb'; cases hb'
      | ifFalse _ h₂ => exact ⟨t, h₂, hQt⟩
    exact .ifElse hP (ih₁ hPb hQ hVal₁) (ih₂ hPnb hQ hVal₂)
  | whileLoop b body ih =>
    let I : Assertion := wp (.whileLoop b body) Q
    let V : State → ℕ := exactWhileIters b body
    have hI : I ∈ ℒ := hTExp.1 (.whileLoop b body) Q hQ
    have hInb : andAssn I (notAssn (bAssn b)) ∈ ℒ :=
      hℒ.mem_and hI (hℒ.mem_not (hℒ.mem_bAssn b))
    have hBodyDer : ∀ n : ℕ,
        HoareTotalProvable ℒ (fun s => I s ∧ bEval b s = true ∧ V s = n) body
          (fun s => I s ∧ V s < n) := by
      intro n
      have hPreN := (hTExp.2 b body Q hQ n).1
      have hPostN := (hTExp.2 b body Q hQ n).2
      refine ih hPreN hPostN ?_
      intro s ⟨⟨t, hBig, hQt⟩, hbT, hVn⟩
      obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hBig
      have hkeq : k = n := (exactWhileIters_eq_of_iter hk).symm.trans hVn
      subst hkeq
      cases hk with
      | zero hbF => rw [hbT] at hbF; cases hbF
      | @succ m _ mid _ _ hBody hRest =>
        refine ⟨mid, hBody, ⟨t, bigStep_while_iff_exists_iter.mpr ⟨m, hRest⟩, hQt⟩, ?_⟩
        dsimp only [V]
        rw [exactWhileIters_eq_of_iter hRest]
        exact Nat.lt_succ_self m
    have hPre : ValidImpl P I := hVal
    have hPost : ValidImpl (andAssn I (notAssn (bAssn b))) Q := by
      intro s ⟨⟨t, hBig, hQt⟩, hnb⟩
      have hbF : bEval b s = false := Bool.eq_false_iff.mpr hnb
      cases hBig with
      | whileFalse _ => exact hQt
      | whileTrue hbT _ _ => rw [hbF] at hbT; cases hbT
    exact .conseq hP hQ hPre
      (.whileTotal V hI (fun n => (hTExp.2 b body Q hQ n).1)
        (fun n => (hTExp.2 b body Q hQ n).2) hBodyDer hInb)
      hPost

/-- First-order arithmetic `ℒ_FO` is total-expressive (`IsTotalExpressive ℒ_FO`), yielding
soundness and relative completeness of total-correctness Hoare Logic over `ℒ_FO`. -/
theorem cook78_fo_arithmetic_isTotalExpressive : IsTotalExpressive ℒ_FO := by
  have hWp : ∀ c Q, Q ∈ ℒ_FO → wp c Q ∈ ℒ_FO := by
    intro c Q hQ
    have heq : wp c Q = notAssn (wlp c (notAssn Q)) := by
      funext s; exact propext (wp_iff_not_wlp_not c Q s)
    rw [heq]
    exact fo_mem_not (cook78_fo_arithmetic_isExpressive c (notAssn Q) (fo_mem_not hQ))
  refine ⟨hWp, ?_⟩
  intro b body Q hQ n
  obtain ⟨SQ, hSQ⟩ := fo_isFOClosed.finite_support hQ
  let vT : ℕ := freshBase (SQ ∪ varsS (.whileLoop b body))
  have hvT_all : vT ∉ SQ ∪ varsS (.whileLoop b body) := not_mem_of_freshBase_le (Nat.le_refl vT)
  have hvT_SQ : vT ∉ SQ := fun h => hvT_all (Finset.mem_union_left _ h)
  have hvT_W : vT ∉ varsS (.whileLoop b body) := fun h => hvT_all (Finset.mem_union_right _ h)
  have hExIter := (fo_whileIter_definable (cook78_fo_arithmetic_isExpressive body) hQ vT
    ⟨SQ, hSQ, hvT_SQ, hvT_W⟩).1
  have hIterEquiv : ∀ (k : ℕ) (s : State),
      (∃ t, WhileIter b body k (s.update vT k) t ∧ Q t) ↔
      (wp (.whileLoop b body) Q s ∧ exactWhileIters b body s = k) := by
    intro k s
    constructor
    · rintro ⟨t, hIter, hQt⟩
      obtain ⟨t', ht'Iter, ht'Eq⟩ :=
        whileIter_coincidence hIter
          (fun x hx => State.update_ne s (fun e => by subst e; exact hvT_W hx) k)
      have hBig : BigStep (.whileLoop b body) (s.update vT k) t :=
        bigStep_while_iff_exists_iter.mpr ⟨k, hIter⟩
      have hBig' : BigStep (.whileLoop b body) s t' :=
        bigStep_while_iff_exists_iter.mpr ⟨k, ht'Iter⟩
      have hQt' : Q t' := by
        refine (hSQ t' t ?_).mpr hQt
        intro x hx
        by_cases hxW : x ∈ varsS (.whileLoop b body)
        · exact (ht'Eq x hxW).symm
        · have hna : x ∉ assignedVars (.whileLoop b body) :=
            fun ha => hxW (assignedVars_subset_varsS _ ha)
          rw [bigStep_frame hBig' x hna, bigStep_frame hBig x hna,
              State.update_ne s (fun e => by subst e; exact hvT_SQ hx) k]
      exact ⟨⟨t', hBig', hQt'⟩, exactWhileIters_eq_of_iter ht'Iter⟩
    · rintro ⟨⟨t, hBig, hQt⟩, hk⟩
      obtain ⟨k', hk'⟩ := bigStep_while_iff_exists_iter.mp hBig
      have hkeq : k' = k := (exactWhileIters_eq_of_iter hk').symm.trans hk
      subst hkeq
      obtain ⟨t₂, ht₂, ht₂Eq⟩ :=
        whileIter_coincidence hk'
          (fun x hx => (state_update_ne_of_not_mem s hvT_W hx k').symm)
      refine ⟨t₂, ht₂, (hSQ t t₂ ?_).mp hQt⟩
      intro x hx
      by_cases hxW : x ∈ varsS (.whileLoop b body)
      · exact ht₂Eq x hxW
      · have hna : x ∉ assignedVars (.whileLoop b body) :=
          fun ha => hxW (assignedVars_subset_varsS _ ha)
        rw [bigStep_frame hBig x hna,
            bigStep_frame (bigStep_while_iff_exists_iter.mpr ⟨k', ht₂⟩) x hna,
            state_update_ne_of_not_mem s hvT_SQ hx k']
  constructor
  · have hEq1 : (fun s => wp (.whileLoop b body) Q s ∧ bEval b s = true ∧ exactWhileIters b body s = n) =
        andAssn (bAssn b)
          (existsVar vT (andAssn (fun s => (FOTerm.var vT).eval s = (FOTerm.numeral n).eval s)
            (fun s => ∃ t, WhileIter b body (s vT) s t ∧ Q t))) := by
      funext s
      apply propext
      simp only [andAssn, bAssn, existsVar, FOTerm.eval, FOTerm.eval_numeral, State.update_eq]
      constructor
      · rintro ⟨hWpS, hbT, hEqN⟩
        exact ⟨hbT, n, rfl, (hIterEquiv n s).mpr ⟨hWpS, hEqN⟩⟩
      · rintro ⟨hbT, k, rfl, hEx⟩
        obtain ⟨hWpS, hEqK⟩ := (hIterEquiv k s).mp hEx
        exact ⟨hWpS, hbT, hEqK⟩
    rw [hEq1]
    exact fo_mem_and (fo_mem_bAssn b)
      (fo_mem_existsVar vT (fo_mem_and (fo_mem_term_eq (.var vT) (FOTerm.numeral n)) hExIter))
  · have hEq2 : (fun s => wp (.whileLoop b body) Q s ∧ exactWhileIters b body s < n) =
        existsVar vT (andAssn (fun s => (FOTerm.var vT).eval s < (FOTerm.numeral n).eval s)
          (fun s => ∃ t, WhileIter b body (s vT) s t ∧ Q t)) := by
      funext s
      apply propext
      simp only [existsVar, andAssn, FOTerm.eval, FOTerm.eval_numeral, State.update_eq]
      constructor
      · rintro ⟨hWpS, hLt⟩
        exact ⟨exactWhileIters b body s, hLt, (hIterEquiv _ s).mpr ⟨hWpS, rfl⟩⟩
      · rintro ⟨k, hLt, hEx⟩
        obtain ⟨hWpS, hEqK⟩ := (hIterEquiv k s).mp hEx
        exact ⟨hWpS, hEqK ▸ hLt⟩
    rw [hEq2]
    exact fo_mem_existsVar vT (fo_mem_and (fo_mem_term_lt (.var vT) (FOTerm.numeral n)) hExIter)

end PNP.Cook78HoareSoundnessAndWPCore

