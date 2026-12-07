/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Reynolds74SystemFSyntaxCore
import PNP.Reynolds74ReducibilitySNCore

/-!
# Relational Parametricity, Free Theorems, and Impredicative Expressiveness of System `F`

This module formalizes **Reynolds' Binary Relational Parametricity** (John C. Reynolds,
*"Towards a theory of type structure"*, *LNCS* **19**:408–425, 1974,
`doi:10.1007/3-540-06859-7_148`; Reynolds 1983, *"Types, Abstraction and Parametric
Polymorphism"*; Philip Wadler 1989, *"Theorems for Free!"*) directly over the syntax and
operational semantics of System `F` (`PNP.Reynolds74SystemFSyntaxCore` and
`PNP.Reynolds74ReducibilitySNCore`), together with strict expressiveness separations against
simply typed `λ`-calculus (`STLC`) and rank-1 Hindley–Milner `λ`-typing.

## Main Results

1. **Syntactic Binary Parametricity (`ParamRel`) & Abstraction / Parametricity Theorem
   (`parametricity_fundamental_theorem`, `parametricity_closed`)**:
   - A `ParamRel` is any binary relation `rel : Term → Term → Prop` closed under backward
     one-step `β`-expansion on the left (`expandL`) and right (`expandR`).
   - Arrow (`arrowParamRel`) and impredicative universal (`allParamRel`, quantifying over *all*
     `R : ParamRel`) preserve backward expansion directly via `Step.appL` and `Step.tappCong`.
   - The **Parametricity / Abstraction Theorem** proves that every well-typed System `F` term
     `HasType Δ Γ t τ` preserves arbitrary binary relations across all type and term
     substitutions; specializing to closed terms yields `(t, t) ∈ interpRelTy ρ τ` for every
     relational environment `ρ : Nat → ParamRel`.
   - Immediate 3-line corollary (`parametricity_consistency`): instantiating `∀α. α` with the
     empty relation `emptyParamRel` gives an independent parametricity proof of System `F`
     logical consistency (`¬ HasType 0 [] t VoidF`).
2. **Flagship Theorem 2 — Syntactic Operational Free Theorems**:
   - **Uniqueness of Polymorphic Identity (`free_theorem_id`, `free_theorem_id_betaConv`)**: Every
     closed inhabitant `f : ∀α. α → α` satisfies `StepStar (.app (.tapp f A) x) x` (and hence
     `BetaConv (.app (.tapp f A) x) (.app (.tapp idF A) x)`) for *all* types `A` and terms `x`.
   - **Exact Classification of Polymorphic Booleans (`free_theorem_bool`,
     `free_theorem_bool_exclusive`)**: Every closed inhabitant `b : ∀α. α → α → α` satisfies
     either `∀ A x y, StepStar (b [A] x y) x` (extensionally `trueF`) or
     `∀ A x y, StepStar (b [A] x y) y` (extensionally `falseF`), and never both.
   - **Naturality / Map-Fusion & Exact Classification of Church Numerals
     (`free_theorem_nat_rel`, `free_theorem_nat_map_fusion`, `free_theorem_nat_classification`)**:
     - *Relational naturality*: every closed `n : NatF` preserves any `ParamRel` respected by the
       step functions and seed values.
     - *Wadler Map-Fusion*: if `∀ u, BetaConv (h (f u)) (g (h u))`, then
       `BetaConv (h (n [A] f x)) (n [B] g (h x))`.
     - *Exact Classification*: every closed `n : NatF` has a **unique** `k : Nat` such that
       `∀ A f x, StepStar (n [A] f x) (iterApp k f x)` (`∃! k, RepresentsNat n k`).
   - **Polymorphic Application Free Theorem (`free_theorem_apply`)**: every closed
     `t : ∀α β. (α → β) → α → β` satisfies `∀ A B g x, StepStar (t [A] [B] g x) (g x)`.
3. **Flagship Theorem 3 — Strict Impredicative Expressiveness & Sharpness Separations**:
   - **Impredicative Self-Application (`selfAppF`)**: `λ(f : ∀α. α → α). f [∀α. α → α] f` has
     System `F` type `IdF → IdF` (`hasType_selfAppF`), and `selfAppF idF →* idF`.
   - **Impredicative Church-Numeral Exponentiation (`expF`)**:
     `λ(m : NatF). λ(n : NatF). n [NatF] (mulF m) oneF` typechecks in System `F` (`hasType_expF`)
     and computes `m ^ n` (`expF_represents`).
   - **Non-Primitive-Recursive Ackermann Function (`ackF`)**:
     `λ(m : NatF). m [NatF → NatF] stepAckF succF` instantiates a Church numeral at the rank-2
     impredicative type `NatF → NatF`, typechecks in System `F` (`hasType_ackF`), computes
     `ackermann m n` (`ackF_represents`), and is strongly normalizing by Flagship Theorem 1.
   - **Strict Separation from `STLC` and Rank-1 Hindley–Milner (`stlc_embeds_into_systemF`,
     `stlc_rejects_selfApp`, `rank1_rejects_selfApp`, `rank1Let_rejects_selfApp`,
     `systemF_impredicative_separation`)**: every `STLC`-typable untyped `λ`-term embeds into
     System `F` preserving erasure, while the erasure `λf. f f` of `selfAppF` admits neither a
     simple type nor a rank-1 Hindley–Milner type (even with `let`-polymorphism).
   - **Kernel-Verified `rfl` Reduction Witnesses (`reynolds74_kernel_witnesses`)**: concrete `rfl`
     traces for `idF`, `trueF`, `falseF`, `addF 2 3 = 5`, `mulF 2 3 = 6`, `expF 2 3 = 8`,
     `ackF 2 2 = 7`, and rank-2 self-application `selfAppF idF = idF`.

## Honest Scope Note

- All parametricity and Free Theorem proofs operate directly on System `F` syntax with full
  `β`-reduction (`StepStar` / `BetaConv`), without relying on an external set-theoretic semantics.
- The rank-1 separation targets rank-2 / impredicative `λ`-parameter polymorphism (`λf. f f`);
  `let`-bound occurrences such as `let f = λx. x in f f` are typable in Hindley–Milner rank-1
  `let`-polymorphism (Milner 1978).
-/

namespace PNP.Reynolds74ParametricityFreeTheorem

open PNP.Reynolds74SystemFSyntaxCore
open PNP.Reynolds74ReducibilitySNCore

/-! ## Section 1: Binary Relational Parametricity (`ParamRel`) -/

/-- Congruence of `BetaConv` on the left of `app`. -/
theorem betaConv_appL {t₁ t₁' t₂ : Term} (h : BetaConv t₁ t₁') :
    BetaConv (.app t₁ t₂) (.app t₁' t₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hs => exact .step (.appL hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Congruence of `BetaConv` on the right of `app`. -/
theorem betaConv_appR {t₁ t₂ t₂' : Term} (h : BetaConv t₂ t₂') :
    BetaConv (.app t₁ t₂) (.app t₁ t₂') := by
  induction h with
  | refl _ => exact .refl _
  | step hs => exact .step (.appR hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- A **syntactic parametric relation** (`ParamRel`) on System `F` terms: a binary relation
`rel : Term → Term → Prop` closed under backward one-step `β`-expansion on both sides. -/
structure ParamRel where
  rel     : Term → Term → Prop
  expandL : ∀ {t₁ t₁' t₂}, Step t₁ t₁' → rel t₁' t₂ → rel t₁ t₂
  expandR : ∀ {t₁ t₂ t₂'}, Step t₂ t₂' → rel t₁ t₂' → rel t₁ t₂

/-- Extensionality for `ParamRel`: two parametric relations with equivalent predicates are equal. -/
@[ext] theorem ParamRel.ext {A B : ParamRel} (h : ∀ t₁ t₂, A.rel t₁ t₂ ↔ B.rel t₁ t₂) : A = B := by
  cases A with
  | mk rA _ _ =>
    cases B with
    | mk rB _ _ =>
      have hr : rA = rB := funext (fun t₁ => funext (fun t₂ => propext (h t₁ t₂)))
      subst hr
      rfl

/-- Backward multi-step expansion on both sides of a `ParamRel`. -/
theorem ParamRel.expandStar (R : ParamRel) {t₁ t₁' t₂ t₂' : Term}
    (h₁ : StepStar t₁ t₁') (h₂ : StepStar t₂ t₂') (h : R.rel t₁' t₂') : R.rel t₁ t₂ := by
  have hR : R.rel t₁' t₂ := by
    induction h₂ with
    | refl _ => exact h
    | step hs _ ih => exact R.expandR hs (ih h)
  clear h₂ h
  induction h₁ with
  | refl _ => exact hR
  | step hs _ ih => exact R.expandL hs (ih hR)

/-- Empty parametric relation (`False`), used for direct parametricity-based consistency. -/
def emptyParamRel : ParamRel where
  rel _ _ := False
  expandL _ h := h
  expandR _ h := h

/-- Binary function-space parametric relation `arrowParamRel A B`. -/
def arrowParamRel (A B : ParamRel) : ParamRel where
  rel t₁ t₂ := ∀ u₁ u₂, A.rel u₁ u₂ → B.rel (.app t₁ u₁) (.app t₂ u₂)
  expandL hs h u₁ u₂ hu := B.expandL (.appL hs) (h u₁ u₂ hu)
  expandR hs h u₁ u₂ hu := B.expandR (.appL hs) (h u₁ u₂ hu)

/-- Impredicative universal parametric relation `allParamRel F`, quantifying over *all*
parametric relations `R : ParamRel` and pairs of types `σ₁, σ₂ : Ty`. -/
def allParamRel (F : ParamRel → ParamRel) : ParamRel where
  rel t₁ t₂ := ∀ (R : ParamRel) (σ₁ σ₂ : Ty), (F R).rel (.tapp t₁ σ₁) (.tapp t₂ σ₂)
  expandL hs h R σ₁ σ₂ := (F R).expandL (.tappCong hs) (h R σ₁ σ₂)
  expandR hs h R σ₁ σ₂ := (F R).expandR (.tappCong hs) (h R σ₁ σ₂)

/-- Relational interpretation `interpRelTy ρ τ` of System `F` types under a relational environment
`ρ : Nat → ParamRel`. -/
def interpRelTy (ρ : Nat → ParamRel) : Ty → ParamRel
  | .tvar n    => ρ n
  | .arr τ₁ τ₂ => arrowParamRel (interpRelTy ρ τ₁) (interpRelTy ρ τ₂)
  | .all τ     => allParamRel (fun R => interpRelTy (consEnv R ρ) τ)

/-- Pointwise extensionality of `interpRelTy`. -/
theorem interpRelTy_ext {ρ₁ ρ₂ : Nat → ParamRel} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ τ : Ty, interpRelTy ρ₁ τ = interpRelTy ρ₂ τ
  | .tvar n    => h n
  | .arr τ₁ τ₂ => by simp [interpRelTy, interpRelTy_ext h τ₁, interpRelTy_ext h τ₂]
  | .all τ     => by
      simp only [interpRelTy]
      congr 1
      funext R
      apply interpRelTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k => exact h k

/-- Renaming lemma for `interpRelTy`. -/
theorem interpRelTy_renameTy (ρ : Nat → ParamRel) (r : Nat → Nat) :
    ∀ τ : Ty, interpRelTy ρ (renameTy r τ) = interpRelTy (fun n => ρ (r n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by
      simp [renameTy, interpRelTy, interpRelTy_renameTy ρ r τ₁, interpRelTy_renameTy ρ r τ₂]
  | .all τ     => by
      simp only [renameTy, interpRelTy]
      congr 1
      funext R
      rw [interpRelTy_renameTy (consEnv R ρ) (upRen r) τ]
      apply interpRelTy_ext
      intro n; cases n <;> rfl

/-- Single-shift weakening lemma for `interpRelTy`. -/
theorem interpRelTy_renameTy_succ (R : ParamRel) (ρ : Nat → ParamRel) (τ : Ty) :
    interpRelTy (consEnv R ρ) (renameTy Nat.succ τ) = interpRelTy ρ τ := by
  rw [interpRelTy_renameTy]
  apply interpRelTy_ext
  intro n; rfl

/-- Parallel substitution lemma for `interpRelTy`. -/
theorem interpRelTy_substTy (ρ : Nat → ParamRel) (ξ : Nat → Ty) :
    ∀ τ : Ty, interpRelTy ρ (substTy ξ τ) = interpRelTy (fun n => interpRelTy ρ (ξ n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by
      simp [substTy, interpRelTy, interpRelTy_substTy ρ ξ τ₁, interpRelTy_substTy ρ ξ τ₂]
  | .all τ     => by
      simp only [substTy, interpRelTy]
      congr 1
      funext R
      rw [interpRelTy_substTy (consEnv R ρ) (upTySubst ξ) τ]
      apply interpRelTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k => exact interpRelTy_renameTy_succ R ρ (ξ k)

/-- **Semantic Substitution Lemma for Relational Parametricity**:
`interpRelTy ρ (substTy0 σ τ) = interpRelTy (consEnv (interpRelTy ρ σ) ρ) τ`. -/
theorem interpRelTy_substTy0 (ρ : Nat → ParamRel) (σ τ : Ty) :
    interpRelTy ρ (substTy0 σ τ) = interpRelTy (consEnv (interpRelTy ρ σ) ρ) τ := by
  unfold substTy0
  rw [interpRelTy_substTy]
  apply interpRelTy_ext
  intro n; cases n <;> rfl

/-- **Reynolds' Abstraction / Parametricity Theorem (`parametricity_fundamental_theorem`)**:
Every well-typed System `F` term `HasType Δ Γ t τ` preserves arbitrary binary parametric
relations across all pairs of type substitutions `(ξ₁, ξ₂)` and related term environments
`(γ₁, γ₂)`. -/
theorem parametricity_fundamental_theorem {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) :
    ∀ (ρ : Nat → ParamRel) (ξ₁ ξ₂ : Nat → Ty) (γ₁ γ₂ : Nat → Term),
      (∀ i σ, Γ[i]? = some σ → (interpRelTy ρ σ).rel (γ₁ i) (γ₂ i)) →
      (interpRelTy ρ τ).rel
        (substTerm γ₁ (substTyInTerm ξ₁ t))
        (substTerm γ₂ (substTyInTerm ξ₂ t)) := by
  induction ht with
  | var hi _ =>
      intro ρ ξ₁ ξ₂ γ₁ γ₂ hγ
      exact hγ _ _ hi
  | lam _ _ ih =>
      intro ρ ξ₁ ξ₂ γ₁ γ₂ hγ
      simp only [substTyInTerm, substTerm, interpRelTy]
      intro u₁ u₂ hu
      refine (interpRelTy ρ _).expandL .beta ((interpRelTy ρ _).expandR .beta ?_)
      rw [substTerm0_upTermSubst, substTerm0_upTermSubst]
      refine ih ρ ξ₁ ξ₂ (consEnv u₁ γ₁) (consEnv u₂ γ₂) ?_
      intro i σ hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact hu
      | succ k => exact hγ k σ hi
  | app _ _ ih₁ ih₂ =>
      intro ρ ξ₁ ξ₂ γ₁ γ₂ hγ
      simp only [substTyInTerm, substTerm]
      exact ih₁ ρ ξ₁ ξ₂ γ₁ γ₂ hγ _ _ (ih₂ ρ ξ₁ ξ₂ γ₁ γ₂ hγ)
  | @tlam Δ₁ Γ₁ body τ₁ _ ih =>
      intro ρ ξ₁ ξ₂ γ₁ γ₂ hγ
      simp only [substTyInTerm, substTerm, interpRelTy]
      intro R σ₁ σ₂
      refine (interpRelTy (consEnv R ρ) τ₁).expandL .tbeta
        ((interpRelTy (consEnv R ρ) τ₁).expandR .tbeta ?_)
      rw [substTyInTerm0_substTerm_shift_up, substTyInTerm0_substTerm_shift_up]
      refine ih (consEnv R ρ) (consEnv σ₁ ξ₁) (consEnv σ₂ ξ₂) γ₁ γ₂ ?_
      intro i τ' hi
      have hmap : ∀ (xs : List Ty) (j : Nat),
          (xs.map (renameTy Nat.succ))[j]? = (xs[j]?).map (renameTy Nat.succ) := by
        intro xs
        induction xs with
        | nil => intro j; simp
        | cons a tl ihtl =>
            intro j; cases j with
            | zero => rfl
            | succ k => exact ihtl k
      rw [hmap] at hi
      cases hΓ : Γ₁[i]? with
      | none => simp [hΓ] at hi
      | some τ₀ =>
          simp only [hΓ, Option.map_some, Option.some.injEq] at hi
          subst hi
          rw [interpRelTy_renameTy_succ]
          exact hγ i τ₀ hΓ
  | tapp _ _ ih =>
      intro ρ ξ₁ ξ₂ γ₁ γ₂ hγ
      simp only [substTyInTerm, substTerm]
      rw [interpRelTy_substTy0]
      exact ih ρ ξ₁ ξ₂ γ₁ γ₂ hγ (interpRelTy ρ _) (substTy ξ₁ _) (substTy ξ₂ _)

/-- **Closed Parametricity Corollary (`parametricity_closed`)**: every closed well-typed
System `F` term `HasType 0 [] t τ` is related to itself under every relational environment `ρ`. -/
theorem parametricity_closed {t : Term} {τ : Ty} (ht : HasType 0 [] t τ)
    (ρ : Nat → ParamRel) : (interpRelTy ρ τ).rel t t := by
  have h := parametricity_fundamental_theorem ht ρ Ty.tvar Ty.tvar Term.var Term.var
    (fun _ _ hi => by simp at hi)
  rw [substTyInTerm_id, substTerm_id] at h
  exact h

/-- Direct 3-line parametricity proof of **System `F` Logical Consistency**: instantiating
`∀α. α` with `emptyParamRel` yields `False`. -/
theorem parametricity_consistency {t : Term} (ht : HasType 0 [] t VoidF) : False :=
  parametricity_closed ht (fun _ => emptyParamRel) emptyParamRel (.tvar 0) (.tvar 0)

/-! ## Section 2: Flagship Theorem 2 — Free Theorems & Representation Independence -/

/-- Singleton target relation: both terms multi-step `β`-reduce to `x`. -/
def redToParamRel (x : Term) : ParamRel where
  rel t₁ t₂ := StepStar t₁ x ∧ StepStar t₂ x
  expandL hs h := ⟨.step hs h.1, h.2⟩
  expandR hs h := ⟨h.1, .step hs h.2⟩

/-- **Flagship Theorem 2a (Uniqueness of Polymorphic Identity, `∀α. α → α`)**:
Every closed System `F` inhabitant `f` of `IdF = ∀α. α → α` reduces `f [A] x` to `x` via
`StepStar` for every type `A` and every term `x`. -/
theorem free_theorem_id {f : Term} (hf : HasType 0 [] f IdF) (A : Ty) (x : Term) :
    StepStar (.app (.tapp f A) x) x := by
  have hpar := parametricity_closed hf (fun _ => emptyParamRel) (redToParamRel x) A A x x
    ⟨.refl x, .refl x⟩
  exact hpar.1

/-- Extensional `β`-equivalence form of polymorphic identity uniqueness: every closed `f : IdF`
is extensionally `β`-equivalent to `idF`. -/
theorem free_theorem_id_betaConv {f : Term} (hf : HasType 0 [] f IdF) (A : Ty) (x : Term) :
    BetaConv (.app (.tapp f A) x) (.app (.tapp idF A) x) :=
  .trans (.ofStepStar (free_theorem_id hf A x)) (.symm (.ofStepStar (idF_beta A x)))

/-- Two-point relational correspondence linking `(a₁, a₂)` and `(b₁, b₂)` under `StepStar`. -/
def pairGraphParamRel (a₁ a₂ b₁ b₂ : Term) : ParamRel where
  rel t₁ t₂ := (StepStar t₁ a₁ ∧ StepStar t₂ a₂) ∨ (StepStar t₁ b₁ ∧ StepStar t₂ b₂)
  expandL hs h := h.elim (fun ⟨h₁, h₂⟩ => Or.inl ⟨.step hs h₁, h₂⟩)
                         (fun ⟨h₁, h₂⟩ => Or.inr ⟨.step hs h₁, h₂⟩)
  expandR hs h := h.elim (fun ⟨h₁, h₂⟩ => Or.inl ⟨h₁, .step hs h₂⟩)
                         (fun ⟨h₁, h₂⟩ => Or.inr ⟨h₁, .step hs h₂⟩)

/-- **Flagship Theorem 2b (Exact Classification of Polymorphic Booleans, `∀α. α → α → α`)**:
Every closed System `F` inhabitant `b` of `BoolF = ∀α. α → α → α` is uniformly either the first
projection (`∀ A x y, StepStar (b [A] x y) x`, extensionally `trueF`) or the second projection
(`∀ A x y, StepStar (b [A] x y) y`, extensionally `falseF`). -/
theorem free_theorem_bool {b : Term} (hb : HasType 0 [] b BoolF) :
    (∀ (A : Ty) (x y : Term), StepStar (.app (.app (.tapp b A) x) y) x) ∨
    (∀ (A : Ty) (x y : Term), StepStar (.app (.app (.tapp b A) x) y) y) := by
  have hprobe := parametricity_closed hb (fun _ => emptyParamRel)
    (pairGraphParamRel (.var 0) (.var 0) (.var 1) (.var 1))
    (.tvar 0) (.tvar 0)
    (.var 0) (.var 0) (Or.inl ⟨.refl _, .refl _⟩)
    (.var 1) (.var 1) (Or.inr ⟨.refl _, .refl _⟩)
  rcases hprobe with ⟨h0, _⟩ | ⟨h1, _⟩
  · left
    intro A x y
    have hcross := parametricity_closed hb (fun _ => emptyParamRel)
      (pairGraphParamRel (.var 0) x (.var 1) y)
      (.tvar 0) A
      (.var 0) x (Or.inl ⟨.refl _, .refl _⟩)
      (.var 1) y (Or.inr ⟨.refl _, .refl _⟩)
    rcases hcross with ⟨_, hres⟩ | ⟨hbad, _⟩
    · exact hres
    · have hne : Term.var 0 = Term.var 1 :=
        normal_form_unique h0 hbad (normal_var 0) (normal_var 1)
      cases hne
  · right
    intro A x y
    have hcross := parametricity_closed hb (fun _ => emptyParamRel)
      (pairGraphParamRel (.var 0) x (.var 1) y)
      (.tvar 0) A
      (.var 0) x (Or.inl ⟨.refl _, .refl _⟩)
      (.var 1) y (Or.inr ⟨.refl _, .refl _⟩)
    rcases hcross with ⟨hbad, _⟩ | ⟨_, hres⟩
    · have hne : Term.var 1 = Term.var 0 :=
        normal_form_unique h1 hbad (normal_var 1) (normal_var 0)
      cases hne
    · exact hres

/-- Mutual exclusivity of the two Boolean branches in `free_theorem_bool`: no closed term can
uniformly reduce to both `x` and `y`. -/
theorem free_theorem_bool_exclusive (b : Term) :
    ¬ ((∀ (A : Ty) (x y : Term), StepStar (.app (.app (.tapp b A) x) y) x) ∧
       (∀ (A : Ty) (x y : Term), StepStar (.app (.app (.tapp b A) x) y) y)) := by
  rintro ⟨hL, hR⟩
  have heq : Term.var 0 = Term.var 1 :=
    normal_form_unique (hL (.tvar 0) (.var 0) (.var 1)) (hR (.tvar 0) (.var 0) (.var 1))
      (normal_var 0) (normal_var 1)
  cases heq

/-- **Relational Naturality Free Theorem for Church Numerals (`∀α. (α → α) → α → α`)**:
Every closed `n : NatF` preserves any parametric relation `R : ParamRel` respected by step
functions `(f, g)` and seeds `(x, y)`. -/
theorem free_theorem_nat_rel {n : Term} (hn : HasType 0 [] n NatF)
    (R : ParamRel) (A B : Ty) (f g x y : Term)
    (hstep : ∀ u v, R.rel u v → R.rel (.app f u) (.app g v))
    (hbase : R.rel x y) :
    R.rel (.app (.app (.tapp n A) f) x) (.app (.app (.tapp n B) g) y) :=
  parametricity_closed hn (fun _ => emptyParamRel) R A B f g hstep x y hbase

/-- Functional graph relation `u ~ v :↔ h u =β v`, forming a `ParamRel` for any term `h`. -/
def funGraphParamRel (h : Term) : ParamRel where
  rel u v := BetaConv (.app h u) v
  expandL hs hc := .trans (.step (.appR hs)) hc
  expandR hs hc := .trans hc (.symm (.step hs))

/-- **Flagship Theorem 2c (Wadler Map-Fusion / Naturality Free Theorem for `NatF`)**:
For every closed `n : NatF`, any types `A, B`, and any terms `h, f, g, x`, if `h` intertwines
`f` and `g` (`∀ u, BetaConv (h (f u)) (g (h u))`), then
`BetaConv (h (n [A] f x)) (n [B] g (h x))`. -/
theorem free_theorem_nat_map_fusion {n : Term} (hn : HasType 0 [] n NatF)
    (A B : Ty) (h f g x : Term)
    (hcomm : ∀ u, BetaConv (.app h (.app f u)) (.app g (.app h u))) :
    BetaConv (.app h (.app (.app (.tapp n A) f) x))
             (.app (.app (.tapp n B) g) (.app h x)) := by
  refine free_theorem_nat_rel hn (funGraphParamRel h) A B f g x (.app h x) ?_ (.refl _)
  intro u v huv
  exact .trans (hcomm u) (betaConv_appR huv)

/-- Synchronized `k`-fold iteration relation relating `iterApp k f₁ x₁` and `iterApp k f₂ x₂`. -/
def iterGraphParamRel (f₁ x₁ f₂ x₂ : Term) : ParamRel where
  rel t₁ t₂ := ∃ k : Nat, StepStar t₁ (iterApp k f₁ x₁) ∧ StepStar t₂ (iterApp k f₂ x₂)
  expandL hs := fun ⟨k, h₁, h₂⟩ => ⟨k, .step hs h₁, h₂⟩
  expandR hs := fun ⟨k, h₁, h₂⟩ => ⟨k, h₁, .step hs h₂⟩

/-- Every canonical iteration `iterApp k (.var 1) (.var 0)` is a `β`-normal form. -/
theorem normal_iterApp_vars : ∀ k : Nat, Normal (iterApp k (.var 1) (.var 0))
  | 0 => normal_var 0
  | k + 1 => by
      intro w hw
      cases hw with
      | appL h1 => exact normal_var 1 _ h1
      | appR h2 => exact normal_iterApp_vars k _ h2

/-- Canonical iterations `iterApp k (.var 1) (.var 0)` are injective in `k`. -/
theorem iterApp_vars_inj :
    ∀ {m n : Nat}, iterApp m (.var 1) (.var 0) = iterApp n (.var 1) (.var 0) → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
      simp only [iterApp, Term.app.injEq] at h
      exact congrArg Nat.succ (iterApp_vars_inj h.2)

/-- **Flagship Theorem 2d (Exact Classification of Closed Church Numerals `∀α. (α → α) → α → α`)**:
Every closed System `F` term `n : NatF` represents a **unique** natural number `k : Nat`, i.e.,
`∀ A f x, StepStar (n [A] f x) (iterApp k f x)`. -/
theorem free_theorem_nat_classification {n : Term} (hn : HasType 0 [] n NatF) :
    ∃ k : Nat, RepresentsNat n k ∧ ∀ k', RepresentsNat n k' → k' = k := by
  have hprobe : (iterGraphParamRel (.var 1) (.var 0) (.var 1) (.var 0)).rel
      (obsNat n) (obsNat n) := by
    refine free_theorem_nat_rel hn (iterGraphParamRel (.var 1) (.var 0) (.var 1) (.var 0))
      (.tvar 0) (.tvar 0) (.var 1) (.var 1) (.var 0) (.var 0) ?_ ⟨0, .refl _, .refl _⟩
    rintro u v ⟨k, hu, hv⟩
    exact ⟨k + 1, StepStar.appR hu, StepStar.appR hv⟩
  obtain ⟨k, hk, _⟩ := hprobe
  refine ⟨k, ?_, ?_⟩
  · intro A f x
    have hcross : (iterGraphParamRel (.var 1) (.var 0) f x).rel
        (obsNat n) (.app (.app (.tapp n A) f) x) := by
      refine free_theorem_nat_rel hn (iterGraphParamRel (.var 1) (.var 0) f x)
        (.tvar 0) A (.var 1) f (.var 0) x ?_ ⟨0, .refl _, .refl _⟩
      rintro u v ⟨m, hu, hv⟩
      exact ⟨m + 1, StepStar.appR hu, StepStar.appR hv⟩
    obtain ⟨m, hm₁, hm₂⟩ := hcross
    have heq : iterApp m (.var 1) (.var 0) = iterApp k (.var 1) (.var 0) :=
      normal_form_unique hm₁ hk (normal_iterApp_vars m) (normal_iterApp_vars k)
    have hmk : m = k := iterApp_vars_inj heq
    subst hmk
    exact hm₂
  · intro k' hk'
    have h1 := hk' (.tvar 0) (.var 1) (.var 0)
    have heq : iterApp k' (.var 1) (.var 0) = iterApp k (.var 1) (.var 0) :=
      normal_form_unique h1 hk (normal_iterApp_vars k') (normal_iterApp_vars k)
    exact iterApp_vars_inj heq

/-- Polymorphic application type `∀α β. (α → β) → α → β`. -/
def ApplyF : Ty :=
  .all (.all (.arr (.arr (.tvar 1) (.tvar 0)) (.arr (.tvar 1) (.tvar 0))))

/-- **Free Theorem for `∀α β. (α → β) → α → β`**: every closed inhabitant applies `g` once to `x`. -/
theorem free_theorem_apply {t : Term} (ht : HasType 0 [] t ApplyF)
    (A B : Ty) (g x : Term) :
    StepStar (.app (.app (.tapp (.tapp t A) B) g) x) (.app g x) := by
  have hpar := parametricity_closed ht (fun _ => emptyParamRel)
    (redToParamRel x) A A
    (redToParamRel (.app g x)) B B
    g g (fun u₁ u₂ hu => ⟨StepStar.appR hu.1, StepStar.appR hu.2⟩)
    x x ⟨.refl x, .refl x⟩
  exact hpar.1

/-! ## Section 3: Flagship Theorem 3 — Impredicative Expressiveness & Separations -/

/-- Impredicative rank-2 self-application `λ(f : ∀α. α → α). f [∀α. α → α] f`. -/
def selfAppF : Term :=
  .lam IdF (.app (.tapp (.var 0) IdF) (.var 0))

/-- Typing derivation for `selfAppF : IdF → IdF` in System `F`. -/
theorem hasType_selfAppF : HasType 0 [] selfAppF (.arr IdF IdF) := by
  refine .lam tyWF_idF ?_
  have hv0 : HasType 0 [IdF] (.var 0) IdF := .var rfl tyWF_idF
  have htapp : HasType 0 [IdF] (.tapp (.var 0) IdF) (.arr IdF IdF) :=
    HasType.tapp hv0 tyWF_idF
  exact .app htapp hv0

/-- Operational reduction: `selfAppF idF →* idF`. -/
theorem selfAppF_idF_reduces : StepStar (.app selfAppF idF) idF := by
  refine .step .beta ?_
  exact idF_beta IdF idF

/-- Impredicative Church-numeral exponentiation `expF : NatF → NatF → NatF` instantiating the
exponent `n : NatF` at the polymorphic type `NatF` itself:
`λ(m : NatF). λ(n : NatF). n [NatF] (mulF m) oneF`. -/
def expF : Term :=
  .lam NatF (.lam NatF (.app (.app (.tapp (.var 0) NatF) (.app mulF (.var 1))) oneF))

/-- Typing derivation for `expF : NatF → NatF → NatF` in System `F`. -/
theorem hasType_expF : HasType 0 [] expF (.arr NatF (.arr NatF NatF)) := by
  refine .lam tyWF_natF (.lam tyWF_natF ?_)
  have hv0 : HasType 0 [NatF, NatF] (.var 0) NatF := .var rfl tyWF_natF
  have hv1 : HasType 0 [NatF, NatF] (.var 1) NatF := .var rfl tyWF_natF
  have htapp : HasType 0 [NatF, NatF] (.tapp (.var 0) NatF)
      (.arr (.arr NatF NatF) (.arr NatF NatF)) := HasType.tapp hv0 tyWF_natF
  have hmul : HasType 0 [NatF, NatF] mulF (.arr NatF (.arr NatF NatF)) :=
    hasType_weakenTerm (hasType_weakenTerm hasType_mulF)
  have hone : HasType 0 [NatF, NatF] oneF NatF :=
    hasType_weakenTerm (hasType_weakenTerm hasType_oneF)
  exact .app (.app htapp (.app hmul hv1)) hone

/-- Semantic correctness of `expF`: `expF m n` represents `m ^ n` on closed Church numerals. -/
theorem expF_represents (m n : Nat) :
    RepresentsNat (.app (.app expF (churchNat m)) (churchNat n)) (m ^ n) := by
  have hmTy : ∀ ξ, substTyInTerm ξ (churchNat m) = churchNat m :=
    substTyInTerm_closed (hasType_churchNat m)
  have hmTm : ∀ γ, substTerm γ (churchNat m) = churchNat m :=
    substTerm_closed (hasType_churchNat m)
  have hnTy : ∀ ξ, substTyInTerm ξ (churchNat n) = churchNat n :=
    substTyInTerm_closed (hasType_churchNat n)
  have hnTm : ∀ γ, substTerm γ (churchNat n) = churchNat n :=
    substTerm_closed (hasType_churchNat n)
  have hmulTm : ∀ γ, substTerm γ mulF = mulF := substTerm_closed hasType_mulF
  have honeTm : ∀ γ, substTerm γ oneF = oneF := substTerm_closed hasType_oneF
  have hrm : renameTerm Nat.succ (churchNat m) = churchNat m := by
    rw [← substTerm_var_comp]; exact hmTm _
  have hred : StepStar (.app (.app expF (churchNat m)) (churchNat n))
      (iterApp n (.app mulF (churchNat m)) oneF) := by
    refine .step (.appL .beta) ?_
    have h1 : substTerm0 (churchNat m) (.lam NatF
        (.app (.app (.tapp (.var 0) NatF) (.app mulF (.var 1))) oneF)) =
        .lam NatF (.app (.app (.tapp (.var 0) NatF) (.app mulF (churchNat m))) oneF) := by
      simp [substTerm0, substTerm, upTermSubst, consEnv, hrm, hmulTm, honeTm]
    rw [h1]
    refine .step .beta ?_
    have h2 : substTerm0 (churchNat n)
        (.app (.app (.tapp (.var 0) NatF) (.app mulF (churchNat m))) oneF) =
        .app (.app (.tapp (churchNat n) NatF) (.app mulF (churchNat m))) oneF := by
      simp [substTerm0, substTerm, consEnv, hmTm, hmulTm, honeTm]
    rw [h2]
    exact churchNat_represents n NatF (.app mulF (churchNat m)) oneF
  have hiter : ∀ k : Nat,
      RepresentsNat (iterApp k (.app mulF (churchNat m)) oneF) (m ^ k) ∧
      (∀ ξ, substTyInTerm ξ (iterApp k (.app mulF (churchNat m)) oneF) =
        iterApp k (.app mulF (churchNat m)) oneF) ∧
      (∀ γ, substTerm γ (iterApp k (.app mulF (churchNat m)) oneF) =
        iterApp k (.app mulF (churchNat m)) oneF) := by
    intro k
    induction k with
    | zero =>
        exact ⟨churchNat_represents 1,
          substTyInTerm_closed hasType_oneF, substTerm_closed hasType_oneF⟩
    | succ k ih =>
        have hmulTy : ∀ ξ, substTyInTerm ξ mulF = mulF := substTyInTerm_closed hasType_mulF
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_comm]
          exact mulF_represents (churchNat_represents m) ih.1 hmTy hmTm ih.2.1 ih.2.2
        · intro ξ; simp [iterApp, substTyInTerm, hmulTy, hmTy, ih.2.1]
        · intro γ; simp [iterApp, substTerm, hmulTm, hmTm, ih.2.2]
  intro A f x
  exact (StepStar.appL (StepStar.appL (StepStar.tappCong hred))).trans ((hiter n).1 A f x)

/-- Standard non-primitive-recursive **Ackermann function** `ackermann m n`. -/
def ackermann : Nat → Nat → Nat
  | 0,     n     => n + 1
  | m + 1, 0     => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)

/-- Iterated application helper on `Nat` matching `stepAckF`. -/
def iterFun {α : Type} : Nat → (α → α) → α → α
  | 0,     _, x => x
  | k + 1, f, x => f (iterFun k f x)

/-- Relation between `ackermann (m + 1)` and `iterFun` of `ackermann m`. -/
theorem ackermann_succ_eq_iterFun (m : Nat) :
    ∀ n : Nat, ackermann (m + 1) n = iterFun n (ackermann m) (ackermann m 1)
  | 0     => by simp [ackermann, iterFun]
  | n + 1 => by
      simp only [ackermann, iterFun]
      rw [ackermann_succ_eq_iterFun m n]

/-- System `F` Ackermann step functional
`stepAckF := λ(g : NatF → NatF). λ(n : NatF). n [NatF] g (g oneF)`. -/
def stepAckF : Term :=
  .lam (.arr NatF NatF) (.lam NatF
    (.app (.app (.tapp (.var 0) NatF) (.var 1)) (.app (.var 1) oneF)))

/-- System `F` Ackermann function `ackF := λ(m : NatF). m [NatF → NatF] stepAckF succF`,
instantiating a Church numeral at the impredicative higher-order type `NatF → NatF`. -/
def ackF : Term :=
  .lam NatF (.app (.app (.tapp (.var 0) (.arr NatF NatF)) stepAckF) succF)

/-- Typing derivation for `stepAckF : (NatF → NatF) → (NatF → NatF)`. -/
theorem hasType_stepAckF :
    HasType 0 [] stepAckF (.arr (.arr NatF NatF) (.arr NatF NatF)) := by
  refine .lam ⟨tyWF_natF, tyWF_natF⟩ (.lam tyWF_natF ?_)
  have hv0 : HasType 0 [NatF, .arr NatF NatF] (.var 0) NatF := .var rfl tyWF_natF
  have hv1 : HasType 0 [NatF, .arr NatF NatF] (.var 1) (.arr NatF NatF) :=
    .var rfl ⟨tyWF_natF, tyWF_natF⟩
  have htapp : HasType 0 [NatF, .arr NatF NatF] (.tapp (.var 0) NatF)
      (.arr (.arr NatF NatF) (.arr NatF NatF)) := HasType.tapp hv0 tyWF_natF
  have hone : HasType 0 [NatF, .arr NatF NatF] oneF NatF :=
    hasType_weakenTerm (hasType_weakenTerm hasType_oneF)
  exact .app (.app htapp hv1) (.app hv1 hone)

/-- Typing derivation for `ackF : NatF → NatF → NatF` in System `F`. -/
theorem hasType_ackF : HasType 0 [] ackF (.arr NatF (.arr NatF NatF)) := by
  refine .lam tyWF_natF ?_
  have hv0 : HasType 0 [NatF] (.var 0) NatF := .var rfl tyWF_natF
  have htapp : HasType 0 [NatF] (.tapp (.var 0) (.arr NatF NatF))
      (.arr (.arr (.arr NatF NatF) (.arr NatF NatF)) (.arr (.arr NatF NatF) (.arr NatF NatF))) :=
    HasType.tapp hv0 ⟨tyWF_natF, tyWF_natF⟩
  have hstep : HasType 0 [NatF] stepAckF (.arr (.arr NatF NatF) (.arr NatF NatF)) :=
    hasType_weakenTerm hasType_stepAckF
  have hsucc : HasType 0 [NatF] succF (.arr NatF NatF) :=
    hasType_weakenTerm hasType_succF
  exact .app (.app htapp hstep) hsucc

/-- Semantic representation predicate for closed unary arithmetic functions on Church numerals. -/
def RepresentsFun (g : Term) (φ : Nat → Nat) : Prop :=
  (∀ ξ, substTyInTerm ξ g = g) ∧
  (∀ γ, substTerm γ g = g) ∧
  ∀ t n, RepresentsNat t n →
    (∀ ξ, substTyInTerm ξ t = t) → (∀ γ, substTerm γ t = t) →
    RepresentsNat (.app g t) (φ n)

/-- `succF` represents `n ↦ n + 1`. -/
theorem succF_representsFun : RepresentsFun succF (· + 1) :=
  ⟨substTyInTerm_closed hasType_succF, substTerm_closed hasType_succF,
   fun _ _ ht hTy hTm => succF_represents ht hTy hTm⟩

/-- `stepAckF` lifts any represented function `φ` to `n ↦ iterFun n φ (φ 1)`. -/
theorem stepAckF_representsFun {g : Term} {φ : Nat → Nat} (hg : RepresentsFun g φ) :
    RepresentsFun (.app stepAckF g) (fun n => iterFun n φ (φ 1)) := by
  have hstTy : ∀ ξ, substTyInTerm ξ stepAckF = stepAckF := substTyInTerm_closed hasType_stepAckF
  have hstTm : ∀ γ, substTerm γ stepAckF = stepAckF := substTerm_closed hasType_stepAckF
  have honeTy : ∀ ξ, substTyInTerm ξ oneF = oneF := substTyInTerm_closed hasType_oneF
  have honeTm : ∀ γ, substTerm γ oneF = oneF := substTerm_closed hasType_oneF
  have hrg : renameTerm Nat.succ g = g := by rw [← substTerm_var_comp]; exact hg.2.1 _
  refine ⟨fun ξ => by simp [substTyInTerm, hstTy, hg.1],
          fun γ => by simp [substTerm, hstTm, hg.2.1], ?_⟩
  intro t n ht htTy htTm
  have hred : StepStar (.app (.app stepAckF g) t) (iterApp n g (.app g oneF)) := by
    refine .step (.appL .beta) ?_
    have h1 : substTerm0 g (.lam NatF
        (.app (.app (.tapp (.var 0) NatF) (.var 1)) (.app (.var 1) oneF))) =
        .lam NatF (.app (.app (.tapp (.var 0) NatF) g) (.app g oneF)) := by
      simp [substTerm0, substTerm, upTermSubst, consEnv, hrg, honeTm]
    rw [h1]
    refine .step .beta ?_
    have h2 : substTerm0 t (.app (.app (.tapp (.var 0) NatF) g) (.app g oneF)) =
        .app (.app (.tapp t NatF) g) (.app g oneF) := by
      simp [substTerm0, substTerm, consEnv, hg.2.1, honeTm]
    rw [h2]
    exact ht NatF g (.app g oneF)
  have hiter : ∀ k : Nat,
      RepresentsNat (iterApp k g (.app g oneF)) (iterFun k φ (φ 1)) ∧
      (∀ ξ, substTyInTerm ξ (iterApp k g (.app g oneF)) = iterApp k g (.app g oneF)) ∧
      (∀ γ, substTerm γ (iterApp k g (.app g oneF)) = iterApp k g (.app g oneF)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨hg.2.2 oneF 1 (churchNat_represents 1) honeTy honeTm,
          fun ξ => by simp [iterApp, substTyInTerm, hg.1, honeTy],
          fun γ => by simp [iterApp, substTerm, hg.2.1, honeTm]⟩
    | succ k ih =>
        refine ⟨hg.2.2 _ _ ih.1 ih.2.1 ih.2.2,
          fun ξ => by simp [iterApp, substTyInTerm, hg.1, ih.2.1],
          fun γ => by simp [iterApp, substTerm, hg.2.1, ih.2.2]⟩
  intro A f x
  exact (StepStar.appL (StepStar.appL (StepStar.tappCong hred))).trans ((hiter n).1 A f x)

/-- **Semantic Correctness of the System `F` Ackermann Function (`ackF_represents`)**:
`ackF (churchNat m) (churchNat n)` represents `ackermann m n`, and is strongly normalizing. -/
theorem ackF_represents (m n : Nat) :
    RepresentsNat (.app (.app ackF (churchNat m)) (churchNat n)) (ackermann m n) ∧
    SN (.app (.app ackF (churchNat m)) (churchNat n)) := by
  have hstTm : ∀ γ, substTerm γ stepAckF = stepAckF := substTerm_closed hasType_stepAckF
  have hsuTm : ∀ γ, substTerm γ succF = succF := substTerm_closed hasType_succF
  have hred : StepStar (.app ackF (churchNat m)) (iterApp m stepAckF succF) := by
    refine .step .beta ?_
    have h1 : substTerm0 (churchNat m)
        (.app (.app (.tapp (.var 0) (.arr NatF NatF)) stepAckF) succF) =
        .app (.app (.tapp (churchNat m) (.arr NatF NatF)) stepAckF) succF := by
      simp [substTerm0, substTerm, consEnv, hstTm, hsuTm]
    rw [h1]
    exact churchNat_represents m (.arr NatF NatF) stepAckF succF
  have hfun : ∀ k : Nat, RepresentsFun (iterApp k stepAckF succF) (ackermann k) := by
    intro k
    induction k with
    | zero =>
        have h0 : ackermann 0 = (· + 1) := by funext x; simp [ackermann]
        rw [h0]
        exact succF_representsFun
    | succ k ih =>
        have hstep := stepAckF_representsFun ih
        refine ⟨hstep.1, hstep.2.1, ?_⟩
        intro t r ht htTy htTm
        rw [ackermann_succ_eq_iterFun]
        exact hstep.2.2 t r ht htTy htTm
  have htype : HasType 0 [] (.app (.app ackF (churchNat m)) (churchNat n)) NatF :=
    .app (.app hasType_ackF (hasType_churchNat m)) (hasType_churchNat n)
  refine ⟨?_, systemF_strong_normalization htype⟩
  intro A f x
  have h1 : StepStar (.app (.app ackF (churchNat m)) (churchNat n))
      (.app (iterApp m stepAckF succF) (churchNat n)) := StepStar.appL hred
  exact (StepStar.appL (StepStar.appL (StepStar.tappCong h1))).trans
    ((hfun m).2.2 (churchNat n) n (churchNat_represents n)
      (substTyInTerm_closed (hasType_churchNat n))
      (substTerm_closed (hasType_churchNat n)) A f x)

/-! ## Section 4: Type Erasure and Strict Separation from `STLC` & Rank-1 Polymorphism -/

/-- Untyped `λ`-calculus terms in de Bruijn representation, target of System `F` type erasure. -/
inductive UTerm where
  | var : Nat → UTerm
  | lam : UTerm → UTerm
  | app : UTerm → UTerm → UTerm
  deriving DecidableEq, Repr

/-- Type erasure from Church-style System `F` terms to untyped `λ`-terms. -/
def erase : Term → UTerm
  | .var x     => .var x
  | .lam _ t   => .lam (erase t)
  | .app t₁ t₂ => .app (erase t₁) (erase t₂)
  | .tlam t    => erase t
  | .tapp t _  => erase t

/-- The erasure of `selfAppF` is the classical self-application term `ω = λf. f f`. -/
theorem erase_selfAppF : erase selfAppF = .lam (.app (.var 0) (.var 0)) := rfl

/-- Simple types (`STLC`): a base type and function arrows. -/
inductive SimpleTy where
  | base : SimpleTy
  | arr  : SimpleTy → SimpleTy → SimpleTy
  deriving DecidableEq, Repr

/-- Syntactic node size of a simple type (strictly increasing under `arr`). -/
def simpleTySize : SimpleTy → Nat
  | .base      => 1
  | .arr σ₁ σ₂ => 1 + simpleTySize σ₁ + simpleTySize σ₂

/-- Simply typed `λ`-calculus typing judgment `STLCHasType Γ e τ`. -/
inductive STLCHasType : List SimpleTy → UTerm → SimpleTy → Prop where
  | var {Γ i τ} : Γ[i]? = some τ → STLCHasType Γ (.var i) τ
  | lam {Γ σ e τ} : STLCHasType (σ :: Γ) e τ → STLCHasType Γ (.lam e) (.arr σ τ)
  | app {Γ e₁ e₂ σ τ} :
      STLCHasType Γ e₁ (.arr σ τ) → STLCHasType Γ e₂ σ → STLCHasType Γ (.app e₁ e₂) τ

/-- Embed simple types into closed System `F` types (interpreting `.base` as `BoolF`). -/
def embedSimpleTy : SimpleTy → Ty
  | .base      => BoolF
  | .arr σ₁ σ₂ => .arr (embedSimpleTy σ₁) (embedSimpleTy σ₂)

/-- Every embedded simple type is closed (`TyWF 0`). -/
theorem tyWF_embedSimpleTy : ∀ σ : SimpleTy, TyWF 0 (embedSimpleTy σ)
  | .base      => tyWF_boolF
  | .arr σ₁ σ₂ => ⟨tyWF_embedSimpleTy σ₁, tyWF_embedSimpleTy σ₂⟩

/-- Every `STLC`-typable untyped `λ`-term lifts to a System `F` term with identical erasure. -/
theorem stlc_embeds_into_systemF {Γ : List SimpleTy} {e : UTerm} {τ : SimpleTy}
    (h : STLCHasType Γ e τ) :
    ∃ t : Term, erase t = e ∧ HasType 0 (Γ.map embedSimpleTy) t (embedSimpleTy τ) := by
  induction h with
  | @var Γ₁ i τ₁ hi =>
      refine ⟨.var i, rfl, .var ?_ (tyWF_embedSimpleTy τ₁)⟩
      have hmap : ∀ (xs : List SimpleTy) (j : Nat),
          (xs.map embedSimpleTy)[j]? = (xs[j]?).map embedSimpleTy := by
        intro xs; induction xs with
        | nil => intro j; simp
        | cons a tl ihtl => intro j; cases j with | zero => rfl | succ k => exact ihtl k
      rw [hmap, hi]; rfl
  | lam _ ih =>
      obtain ⟨t, her, ht⟩ := ih
      exact ⟨.lam (embedSimpleTy _) t, by simp [erase, her], .lam (tyWF_embedSimpleTy _) ht⟩
  | app _ _ ih₁ ih₂ =>
      obtain ⟨t₁, her₁, ht₁⟩ := ih₁
      obtain ⟨t₂, her₂, ht₂⟩ := ih₂
      exact ⟨.app t₁ t₂, by simp [erase, her₁, her₂], .app ht₁ ht₂⟩

/-- **STLC Rejection of Self-Application (`stlc_rejects_selfApp`)**: the untyped erasure
`λf. f f` of `selfAppF` has no simple type in `STLC`. -/
theorem stlc_rejects_selfApp : ¬ ∃ τ : SimpleTy, STLCHasType [] (erase selfAppF) τ := by
  rintro ⟨τ, h⟩
  rw [erase_selfAppF] at h
  cases h with
  | lam hbody =>
      cases hbody with
      | app h₁ h₂ =>
          cases h₁ with
          | var hi₁ =>
              cases h₂ with
              | var hi₂ =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi₁ hi₂
                  have heq : _ = SimpleTy.arr _ _ := hi₂.symm.trans hi₁
                  have hsize := congrArg simpleTySize heq
                  simp only [simpleTySize] at hsize
                  omega

/-- Monotypes for rank-1 Hindley–Milner typing (with type variables and function arrows). -/
inductive MonoTy where
  | tvar : Nat → MonoTy
  | arr  : MonoTy → MonoTy → MonoTy
  deriving DecidableEq, Repr

/-- Syntactic node size of a rank-1 monotype. -/
def monoTySize : MonoTy → Nat
  | .tvar _    => 1
  | .arr σ₁ σ₂ => 1 + monoTySize σ₁ + monoTySize σ₂

/-- Prenex rank-1 type scheme `∀α₀…α_{k-1}. body` (no nested quantifiers inside arrows). -/
structure Rank1Scheme where
  quant : Nat
  body  : MonoTy
  deriving DecidableEq, Repr

/-- Instantiate generic type variables `< quant` in a rank-1 monotype via `θ : Nat → MonoTy`. -/
def instMono (θ : Nat → MonoTy) : MonoTy → MonoTy
  | .tvar n    => θ n
  | .arr σ₁ σ₂ => .arr (instMono θ σ₁) (instMono θ σ₂)

/-- Monomorphic scheme wrapping a monotype with `0` universally quantified variables. -/
def monoScheme (σ : MonoTy) : Rank1Scheme := ⟨0, σ⟩

/-- Untyped `λ`-terms extended with Hindley–Milner `let`-bindings. -/
inductive UTermLet where
  | var   : Nat → UTermLet
  | lam   : UTermLet → UTermLet
  | app   : UTermLet → UTermLet → UTermLet
  | letIn : UTermLet → UTermLet → UTermLet
  deriving DecidableEq, Repr

/-- Embed pure `UTerm` into `UTermLet`. -/
def UTerm.toLet : UTerm → UTermLet
  | .var x     => .var x
  | .lam e     => .lam e.toLet
  | .app e₁ e₂ => .app e₁.toLet e₂.toLet

/-- Rank-1 Hindley–Milner typing judgment `Rank1LetHasType Γ e τ`: `let`-bindings may generalize
over arbitrary prenex schemes (`Rank1Scheme`), while `λ`-parameters must be monomorphic
(`monoScheme σ`), and `var` instantiates only the quantified indices `< sc.quant`. -/
inductive Rank1LetHasType : List Rank1Scheme → UTermLet → MonoTy → Prop where
  | var {Γ i sc θ} :
      Γ[i]? = some sc →
      (∀ n, sc.quant ≤ n → θ n = .tvar n) →
      Rank1LetHasType Γ (.var i) (instMono θ sc.body)
  | lam {Γ σ e τ} :
      Rank1LetHasType (monoScheme σ :: Γ) e τ →
      Rank1LetHasType Γ (.lam e) (.arr σ τ)
  | app {Γ e₁ e₂ σ τ} :
      Rank1LetHasType Γ e₁ (.arr σ τ) →
      Rank1LetHasType Γ e₂ σ →
      Rank1LetHasType Γ (.app e₁ e₂) τ
  | letIn {Γ e₁ e₂ sc τ} :
      (∀ θ, (∀ n, sc.quant ≤ n → θ n = .tvar n) →
        Rank1LetHasType Γ e₁ (instMono θ sc.body)) →
      Rank1LetHasType (sc :: Γ) e₂ τ →
      Rank1LetHasType Γ (.letIn e₁ e₂) τ

/-- Substituting `θ` that fixes all variables `≥ 0` is the identity on `MonoTy`. -/
private theorem instMono_id_of_fix {θ : Nat → MonoTy} (h : ∀ n, 0 ≤ n → θ n = .tvar n) :
    ∀ σ : MonoTy, instMono θ σ = σ
  | .tvar n    => h n (Nat.zero_le n)
  | .arr σ₁ σ₂ => by simp [instMono, instMono_id_of_fix h σ₁, instMono_id_of_fix h σ₂]

/-- Inversion helper for `Rank1LetHasType` on a term variable. -/
private theorem rank1Let_inv_var {Γ : List Rank1Scheme} {i : Nat} {τ : MonoTy}
    (h : Rank1LetHasType Γ (.var i) τ) :
    ∃ sc θ, Γ[i]? = some sc ∧ (∀ n, sc.quant ≤ n → θ n = .tvar n) ∧ τ = instMono θ sc.body := by
  generalize he : UTermLet.var i = e at h
  cases h with
  | var hi hθ =>
      cases he
      exact ⟨_, _, hi, hθ, rfl⟩
  | lam _ => cases he
  | app _ _ => cases he
  | letIn _ _ => cases he

/-- **Rank-1 Hindley–Milner Rejection of Impredicative Self-Application
(`rank1Let_rejects_selfApp`)**: even with polymorphic `let`-bindings, the rank-2 `λ`-term
`λf. f f` (erasure of `selfAppF`) has no rank-1 Hindley–Milner type. -/
theorem rank1Let_rejects_selfApp :
    ¬ ∃ τ : MonoTy, Rank1LetHasType [] (erase selfAppF).toLet τ := by
  rintro ⟨τ, h⟩
  rw [erase_selfAppF] at h
  simp only [UTerm.toLet] at h
  cases h with
  | @lam _ σ _ τ' hbody =>
      cases hbody with
      | @app _ _ _ σarg _ h₁ h₂ =>
          obtain ⟨sc₁, θ₁, hi₁, hθ₁, heq₁⟩ := rank1Let_inv_var h₁
          obtain ⟨sc₂, θ₂, hi₂, hθ₂, heq₂⟩ := rank1Let_inv_var h₂
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi₁ hi₂
          subst hi₁; subst hi₂
          have h1 : instMono θ₁ σ = σ := instMono_id_of_fix hθ₁ σ
          have h2 : instMono θ₂ σ = σ := instMono_id_of_fix hθ₂ σ
          simp only [monoScheme] at heq₁ heq₂
          rw [h1] at heq₁
          rw [h2] at heq₂
          subst heq₂
          have hsize := congrArg monoTySize heq₁
          simp only [monoTySize] at hsize
          omega

/-- **Flagship Theorem 3 (Strict Impredicative Expressiveness & Sharpness Separation)**:
Unites (1) System `F` typability of impredicative self-application `selfAppF`, exponentiation
`expF`, and non-primitive-recursive Ackermann `ackF`, (2) faithful embedding of `STLC` into
System `F`, and (3) strict rejection of `erase selfAppF = λf. f f` by both `STLC` and rank-1
Hindley–Milner `let`-polymorphism. -/
theorem systemF_impredicative_separation :
    HasType 0 [] selfAppF (.arr IdF IdF) ∧
    StepStar (.app selfAppF idF) idF ∧
    HasType 0 [] expF (.arr NatF (.arr NatF NatF)) ∧
    (∀ m n, RepresentsNat (.app (.app expF (churchNat m)) (churchNat n)) (m ^ n)) ∧
    HasType 0 [] ackF (.arr NatF (.arr NatF NatF)) ∧
    (∀ m n, RepresentsNat (.app (.app ackF (churchNat m)) (churchNat n)) (ackermann m n)) ∧
    (∀ {Γ e τ}, STLCHasType Γ e τ →
      ∃ t, erase t = e ∧ HasType 0 (Γ.map embedSimpleTy) t (embedSimpleTy τ)) ∧
    (¬ ∃ τ, STLCHasType [] (erase selfAppF) τ) ∧
    (¬ ∃ τ, Rank1LetHasType [] (erase selfAppF).toLet τ) :=
  ⟨hasType_selfAppF, selfAppF_idF_reduces, hasType_expF, expF_represents,
   hasType_ackF, fun m n => (ackF_represents m n).1,
   fun h => stlc_embeds_into_systemF h,
   stlc_rejects_selfApp, rank1Let_rejects_selfApp⟩

/-! ## Section 5: Kernel-Verified Concrete Reduction Witnesses (`rfl`) -/

/-- Kernel-verified concrete trace: rank-2 self-application `selfAppF idF` reduces to `idF`. -/
theorem witness_selfAppF_idF_eval :
    evalFuel 20 (.app selfAppF idF) = idF := rfl

/-- Kernel-verified concrete trace: `expF 2 3` reduces to `iterApp 8 (.var 1) (.var 0)`. -/
theorem witness_expF_2_3_eval :
    evalFuel 250 (obsNat (.app (.app expF (churchNat 2)) (churchNat 3))) =
      iterApp 8 (.var 1) (.var 0) := rfl

/-- Kernel-verified concrete trace: `ackF 2 2` reduces to `iterApp 7 (.var 1) (.var 0)`. -/
theorem witness_ackF_2_2_eval :
    evalFuel 500 (obsNat (.app (.app ackF (churchNat 2)) (churchNat 2))) =
      iterApp 7 (.var 1) (.var 0) := rfl

/-- Bundled kernel-verified `rfl` witness suite across identity, Booleans, Church arithmetic
(`addF`, `mulF`, `expF`, `ackF`), pairs, sums, and rank-2 self-application. -/
theorem reynolds74_kernel_witnesses :
    evalFuel 10 (.app (.tapp idF BoolF) trueF) = trueF ∧
    evalFuel 10 (.app (.app (.tapp trueF NatF) zeroF) oneF) = zeroF ∧
    evalFuel 10 (.app (.app (.tapp falseF NatF) zeroF) oneF) = oneF ∧
    evalFuel 60 (obsNat (.app (.app addF (churchNat 2)) (churchNat 3))) =
      iterApp 5 (.var 1) (.var 0) ∧
    evalFuel 80 (obsNat (.app (.app mulF (churchNat 2)) (churchNat 3))) =
      iterApp 6 (.var 1) (.var 0) ∧
    evalFuel 250 (obsNat (.app (.app expF (churchNat 2)) (churchNat 3))) =
      iterApp 8 (.var 1) (.var 0) ∧
    evalFuel 500 (obsNat (.app (.app ackF (churchNat 2)) (churchNat 2))) =
      iterApp 7 (.var 1) (.var 0) ∧
    evalFuel 20 (.app selfAppF idF) = idF :=
  ⟨witness_idF_eval, witness_trueF_eval, witness_falseF_eval,
   witness_addF_2_3_eval, witness_mulF_2_3_eval, witness_expF_2_3_eval,
   witness_ackF_2_2_eval, witness_selfAppF_idF_eval⟩

end PNP.Reynolds74ParametricityFreeTheorem
