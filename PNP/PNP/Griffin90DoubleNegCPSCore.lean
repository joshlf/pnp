/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Griffin90ClassicalControlCore

/-!
# Kolmogorov–Plotkin–Griffin Double-Negation CPS Translation & Consistency of `λ_C`

This module formalizes the pure intuitionistic simply-typed lambda calculus (`STLC`) without
control operators and constructs the call-by-value double-negation continuation-passing-style
(CPS) translation from classical `λ_C` into pure `STLC`, following Timothy G. Griffin,
*"A formulae-as-type notion of control"* (POPL '90, pp. 47–58, `doi:10.1145/96709.96714`),
Plotkin (1975), Kolmogorov (1925), Murthy (1991), and Sørensen & Urzyczyn (2006):

1. **Pure Intuitionistic `STLC` (`STy`, `SExpr`, `SHasType`, `SRed`, `SRedStar`, `SConv`):**
   - Types `STy` match `CTy` (`bot`, `nat`, `atom`, `arr`, `sum`, `prod`) with `toSTy : CTy → STy`.
   - Terms `SExpr` are Curry-typed and contain **no** control primitives (`abort`, `ctrlC`,
     `callcc`, `topAbort`).
   - Full contextual β/structural reduction `SRed`, its reflexive-transitive closure `SRedStar`,
     β-convertibility `SConv`, subject reduction (`sRed_preservation`), and constructive
     semantic soundness (`sHasType_truth`) proving `STLC` consistency (`stlc_consistent`) and
     embedding into `λ_C` (`stlc_embeds_into_lambdaC`).
2. **Double-Negation CPS Translation (`cpsTy`, `cpsExprWith`, `cpsExpr`, `cpsValWith`):**
   - Translates function types by Plotkin's CBV double-negation scheme
     `cpsTy (A → B) = cpsTy A → ¬¬(cpsTy B)` and terms by `cpsExpr : CExpr → SExpr`.
   - **Type Preservation (`cpsExpr_type_preservation`):**
     `HasType Γ e A → SHasType (cpsCtx Γ) (cpsExpr e) (cpsTy A).dneg`, plus the runtime
     extension `cpsExprWith_runtime_type_preservation` for `RHasType R Γ e A` with a single
     top-level continuation variable `k_top : ¬(cpsTy R)`.
3. **Classical-to-Intuitionistic Operational Simulation (`cps_simulates_cstep`,
   `cps_simulates_cstepStar`):**
   - Proves that every single `λ_C` reduction `CStep R e₁ e₂`—including `β_v`, `callcc`
     continuation capture, `ctrlC` control capture, and `topAbort` context discard—is
     simulated by pure intuitionistic `STLC` reduction: `app (cpsExprWith k_top e₁) k_top`
     and `app (cpsExprWith k_top e₂) k_top` have a common `SRedStar` reduct (`SJoin`),
     hence `SConv` across arbitrary multi-step `CStepStar` traces.
4. **Consistency of `λ_C` (`griffin90_lambdaC_consistent`):**
   - Combines `cpsExpr_type_preservation` at `A = ⊥`, the intuitionistic tautology
     `¬¬⊥ → ⊥` (applying `cpsExpr e` to `λx. x`), and `stlc_consistent` to prove
     `¬ ∃ e, HasType [] e .bot`: adding classical control (`callcc`, `ctrlC`, `abort`)
     preserves logical consistency!

## Prior Art & Scope Note

Double-negation CPS translations for classical control calculi have been extensively studied
and mechanized in Coq, Agda, and Lean (Griffin 1990; Murthy 1991; Plotkin 1975; Sabry &
Felleisen 1992; Sørensen & Urzyczyn 2006). Here `SRed` is full contextual reduction in pure
`STLC` and simulation is stated via common `SRedStar` reducts (`SJoin`) for single steps and
`SConv` for multi-step traces.
-/

namespace PNP.Griffin90DoubleNegCPSCore

open PNP.Griffin90ClassicalControlCore

/-! ## Section 1: Pure Intuitionistic `STLC` (Types, Terms, Renaming, Substitution) -/

/-- Simple types of the pure intuitionistic target calculus `STLC`. -/
inductive STy : Type
  | bot : STy
  | nat : STy
  | atom : Nat → STy
  | arr : STy → STy → STy
  | sum : STy → STy → STy
  | prod : STy → STy → STy
  deriving DecidableEq, Repr

/-- Logical negation `¬A := A → ⊥` in `STLC`. -/
def STy.neg (A : STy) : STy := .arr A .bot

/-- Double negation `¬¬A := (A → ⊥) → ⊥` in `STLC`. -/
def STy.dneg (A : STy) : STy := A.neg.neg

/-- Peirce's law type `((A → B) → A) → A` in `STLC`. -/
def STy.peirce (A B : STy) : STy := .arr (.arr (.arr A B) A) A

/-- Double-negation elimination type `¬¬A → A` in `STLC`. -/
def STy.dne (A : STy) : STy := .arr A.dneg A

/-- Law of Excluded Middle type `A + ¬A` in `STLC`. -/
def STy.lem (A : STy) : STy := .sum A A.neg

/-- Classical De Morgan type `¬(A × B) → ¬A + ¬B` in `STLC`. -/
def STy.deMorgan (A B : STy) : STy := .arr (STy.prod A B).neg (.sum A.neg B.neg)

/-- Identity embedding of `CTy` into `STy` (preserving type structure verbatim). -/
def toSTy : CTy → STy
  | .bot => .bot
  | .nat => .nat
  | .atom a => .atom a
  | .arr A B => .arr (toSTy A) (toSTy B)
  | .sum A B => .sum (toSTy A) (toSTy B)
  | .prod A B => .prod (toSTy A) (toSTy B)

/-- Inverse bijection mapping `STy` back to `CTy`. -/
def ofSTy : STy → CTy
  | .bot => .bot
  | .nat => .nat
  | .atom a => .atom a
  | .arr A B => .arr (ofSTy A) (ofSTy B)
  | .sum A B => .sum (ofSTy A) (ofSTy B)
  | .prod A B => .prod (ofSTy A) (ofSTy B)

/-- `ofSTy` is a left inverse of `toSTy`. -/
theorem ofSTy_toSTy (A : CTy) : ofSTy (toSTy A) = A := by
  induction A with
  | bot | nat | atom _ => rfl
  | arr _ _ ih₁ ih₂ | sum _ _ ih₁ ih₂ | prod _ _ ih₁ ih₂ => simp [toSTy, ofSTy, ih₁, ih₂]

/-- `toSTy` is a left inverse of `ofSTy`. -/
theorem toSTy_ofSTy (A : STy) : toSTy (ofSTy A) = A := by
  induction A with
  | bot | nat | atom _ => rfl
  | arr _ _ ih₁ ih₂ | sum _ _ ih₁ ih₂ | prod _ _ ih₁ ih₂ => simp [toSTy, ofSTy, ih₁, ih₂]

/-- Typing context for pure `STLC`. -/
abbrev SCtx := List STy

/-- Curry-typed terms of pure intuitionistic `STLC` (strictly without `abort`, `ctrlC`,
`callcc`, or `topAbort`). -/
inductive SExpr : Type
  | var : Nat → SExpr
  | natLit : Nat → SExpr
  | add : SExpr → SExpr → SExpr
  | mul : SExpr → SExpr → SExpr
  | ifZero : SExpr → SExpr → SExpr → SExpr
  | lam : SExpr → SExpr
  | app : SExpr → SExpr → SExpr
  | pair : SExpr → SExpr → SExpr
  | fst : SExpr → SExpr
  | snd : SExpr → SExpr
  | inl : SExpr → SExpr
  | inr : SExpr → SExpr
  | case : SExpr → SExpr → SExpr → SExpr
  deriving DecidableEq, Repr

/-- Parallel De Bruijn renaming on `SExpr`. -/
def sRename (ρ : Nat → Nat) : SExpr → SExpr
  | .var n => .var (ρ n)
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (sRename ρ e₁) (sRename ρ e₂)
  | .mul e₁ e₂ => .mul (sRename ρ e₁) (sRename ρ e₂)
  | .ifZero e₀ e₁ e₂ => .ifZero (sRename ρ e₀) (sRename ρ e₁) (sRename ρ e₂)
  | .lam body => .lam (sRename (liftRen ρ) body)
  | .app e₁ e₂ => .app (sRename ρ e₁) (sRename ρ e₂)
  | .pair e₁ e₂ => .pair (sRename ρ e₁) (sRename ρ e₂)
  | .fst e => .fst (sRename ρ e)
  | .snd e => .snd (sRename ρ e)
  | .inl e => .inl (sRename ρ e)
  | .inr e => .inr (sRename ρ e)
  | .case e e₁ e₂ => .case (sRename ρ e) (sRename (liftRen ρ) e₁) (sRename (liftRen ρ) e₂)

/-- Renaming by `id` is the identity on `SExpr`. -/
theorem sRename_id (e : SExpr) : sRename id e = e := by
  induction e with
  | var _ | natLit _ => rfl
  | lam _ ih => simp [sRename, liftRen_id, ih]
  | case _ _ _ ih ih₁ ih₂ => simp [sRename, liftRen_id, ih, ih₁, ih₂]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [sRename, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [sRename, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp [sRename, ih]

/-- Functorial composition of `sRename`. -/
theorem sRename_comp (ρ₁ ρ₂ : Nat → Nat) (e : SExpr) :
    sRename ρ₁ (sRename ρ₂ e) = sRename (ρ₁ ∘ ρ₂) e := by
  induction e generalizing ρ₁ ρ₂ with
  | var _ | natLit _ => rfl
  | lam _ ih => simp [sRename, ih, liftRen_comp]
  | case _ _ _ ih ih₁ ih₂ => simp [sRename, ih, ih₁, ih₂, liftRen_comp]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [sRename, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [sRename, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp [sRename, ih]

/-- Extensionality for `sRename`. -/
theorem sRename_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) (e : SExpr) :
    sRename ρ₁ e = sRename ρ₂ e := by
  have heq : ρ₁ = ρ₂ := funext h
  rw [heq]

/-- Lifts a parallel `SExpr` substitution under one binder. -/
def sLiftSub (σ : Nat → SExpr) : Nat → SExpr
  | 0 => .var 0
  | n + 1 => sRename (· + 1) (σ n)

/-- Parallel substitution on `SExpr`. -/
def sSubst (σ : Nat → SExpr) : SExpr → SExpr
  | .var n => σ n
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (sSubst σ e₁) (sSubst σ e₂)
  | .mul e₁ e₂ => .mul (sSubst σ e₁) (sSubst σ e₂)
  | .ifZero e₀ e₁ e₂ => .ifZero (sSubst σ e₀) (sSubst σ e₁) (sSubst σ e₂)
  | .lam body => .lam (sSubst (sLiftSub σ) body)
  | .app e₁ e₂ => .app (sSubst σ e₁) (sSubst σ e₂)
  | .pair e₁ e₂ => .pair (sSubst σ e₁) (sSubst σ e₂)
  | .fst e => .fst (sSubst σ e)
  | .snd e => .snd (sSubst σ e)
  | .inl e => .inl (sSubst σ e)
  | .inr e => .inr (sSubst σ e)
  | .case e e₁ e₂ => .case (sSubst σ e) (sSubst (sLiftSub σ) e₁) (sSubst (sLiftSub σ) e₂)

/-- Single-variable substitution for De Bruijn index `0` in `SExpr`. -/
def sSubst0 (s : SExpr) : Nat → SExpr
  | 0 => s
  | n + 1 => .var n

/-- Extensionality for `sSubst`. -/
theorem sSubst_ext {σ₁ σ₂ : Nat → SExpr} (h : ∀ n, σ₁ n = σ₂ n) (e : SExpr) :
    sSubst σ₁ e = sSubst σ₂ e := by
  have heq : σ₁ = σ₂ := funext h
  rw [heq]

/-- `sLiftSub` of `SExpr.var` is `SExpr.var`. -/
theorem sLiftSub_var : sLiftSub SExpr.var = SExpr.var := by
  funext n; cases n <;> rfl

/-- Substituting `SExpr.var` is the identity on `SExpr`. -/
theorem sSubst_var (e : SExpr) : sSubst SExpr.var e = e := by
  induction e with
  | var _ | natLit _ => rfl
  | lam _ ih => simp [sSubst, sLiftSub_var, ih]
  | case _ _ _ ih ih₁ ih₂ => simp [sSubst, sLiftSub_var, ih, ih₁, ih₂]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [sSubst, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [sSubst, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp [sSubst, ih]

/-- Substituting after renaming fuses into a single substitution. -/
theorem sSubst_sRename (σ : Nat → SExpr) (ρ : Nat → Nat) (e : SExpr) :
    sSubst σ (sRename ρ e) = sSubst (σ ∘ ρ) e := by
  induction e generalizing σ ρ with
  | var _ | natLit _ => rfl
  | lam _ ih =>
      simp only [sRename, sSubst]
      congr 1; rw [ih]; apply sSubst_ext
      intro n; cases n <;> rfl
  | case _ _ _ ih ih₁ ih₂ =>
      simp only [sRename, sSubst]
      congr 1
      · exact ih σ ρ
      · rw [ih₁]; apply sSubst_ext; intro n; cases n <;> rfl
      · rw [ih₂]; apply sSubst_ext; intro n; cases n <;> rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [sRename, sSubst, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [sRename, sSubst, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp [sRename, sSubst, ih]

/-- Renaming after substituting fuses into a single substitution. -/
theorem sRename_sSubst (ρ : Nat → Nat) (σ : Nat → SExpr) (e : SExpr) :
    sRename ρ (sSubst σ e) = sSubst (fun n => sRename ρ (σ n)) e := by
  induction e generalizing ρ σ with
  | var _ | natLit _ => rfl
  | lam _ ih =>
      simp only [sSubst, sRename]
      congr 1; rw [ih]; apply sSubst_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [sLiftSub, sRename_comp]
          apply sRename_ext; intro m; rfl
  | case _ _ _ ih ih₁ ih₂ =>
      simp only [sSubst, sRename]
      congr 1
      · exact ih ρ σ
      · rw [ih₁]; apply sSubst_ext
        intro n; cases n with
        | zero => rfl
        | succ k =>
            simp only [sLiftSub, sRename_comp]
            apply sRename_ext; intro m; rfl
      · rw [ih₂]; apply sSubst_ext
        intro n; cases n with
        | zero => rfl
        | succ k =>
            simp only [sLiftSub, sRename_comp]
            apply sRename_ext; intro m; rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [sSubst, sRename, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [sSubst, sRename, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp [sSubst, sRename, ih]

/-- Parallel substitution composes associatively. -/
theorem sSubst_comp (σ₁ σ₂ : Nat → SExpr) (e : SExpr) :
    sSubst σ₁ (sSubst σ₂ e) = sSubst (fun n => sSubst σ₁ (σ₂ n)) e := by
  induction e generalizing σ₁ σ₂ with
  | var _ | natLit _ => rfl
  | lam _ ih =>
      simp only [sSubst]
      congr 1; rw [ih]; apply sSubst_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [sLiftSub, sSubst_sRename, sRename_sSubst]
          apply sSubst_ext; intro m; rfl
  | case _ _ _ ih ih₁ ih₂ =>
      simp only [sSubst]
      congr 1
      · exact ih σ₁ σ₂
      · rw [ih₁]; apply sSubst_ext
        intro n; cases n with
        | zero => rfl
        | succ k =>
            simp only [sLiftSub, sSubst_sRename, sRename_sSubst]
            apply sSubst_ext; intro m; rfl
      · rw [ih₂]; apply sSubst_ext
        intro n; cases n with
        | zero => rfl
        | succ k =>
            simp only [sLiftSub, sSubst_sRename, sRename_sSubst]
            apply sSubst_ext; intro m; rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [sSubst, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [sSubst, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp [sSubst, ih]

/-- Shifting up by 1 and substituting `s` for index `0` cancels cleanly. -/
theorem sSubst0_shift1 (s e : SExpr) : sSubst (sSubst0 s) (sRename (· + 1) e) = e := by
  rw [sSubst_sRename]
  have h : (sSubst0 s ∘ (· + 1)) = SExpr.var := by funext n; rfl
  rw [h, sSubst_var]

/-- Shifting up by 2 and substituting `s` under 1 binder leaves index `0` shifted by 1. -/
theorem sLiftSub_sSubst0_shift2 (s e : SExpr) :
    sSubst (sLiftSub (sSubst0 s)) (sRename (· + 2) e) = sRename (· + 1) e := by
  rw [sSubst_sRename]
  have h : (sLiftSub (sSubst0 s) ∘ (· + 2)) = (SExpr.var ∘ (· + 1)) := by
    funext n; rfl
  rw [h, ← sSubst_sRename, sSubst_var]

/-- Shifting up by 3 and substituting `s` under 2 binders leaves indices shifted by 2. -/
theorem sLiftSub2_sSubst0_shift3 (s e : SExpr) :
    sSubst (sLiftSub (sLiftSub (sSubst0 s))) (sRename (· + 3) e) = sRename (· + 2) e := by
  rw [sSubst_sRename]
  have h : (sLiftSub (sLiftSub (sSubst0 s)) ∘ (· + 3)) = (SExpr.var ∘ (· + 2)) := by
    funext n; rfl
  rw [h, ← sSubst_sRename, sSubst_var]

/-- Shifting up by 4 and substituting `s` under 3 binders leaves indices shifted by 3. -/
theorem sLiftSub3_sSubst0_shift4 (s e : SExpr) :
    sSubst (sLiftSub (sLiftSub (sLiftSub (sSubst0 s)))) (sRename (· + 4) e) =
      sRename (· + 3) e := by
  rw [sSubst_sRename]
  have h : (sLiftSub (sLiftSub (sLiftSub (sSubst0 s))) ∘ (· + 4)) = (SExpr.var ∘ (· + 3)) := by
    funext n; rfl
  rw [h, ← sSubst_sRename, sSubst_var]

/-- Closedness predicate for an `SExpr`: invariant under every renaming and substitution. -/
def ClosedSExpr (k : SExpr) : Prop :=
  (∀ ρ, sRename ρ k = k) ∧ (∀ σ, sSubst σ k = k)

/-- The identity continuation `λx. x` is closed. -/
theorem closedSExpr_id : ClosedSExpr (.lam (.var 0)) := by
  constructor
  · intro ρ; rfl
  · intro σ; rfl

/-! ## Section 2: Pure Intuitionistic `STLC` Typing, Consistency, and Embedding into `λ_C` -/

/-- Pure intuitionistic Curry-style typing judgment `Γ ⊢_I e : A` for `STLC`. -/
inductive SHasType : SCtx → SExpr → STy → Prop
  | var {Γ : SCtx} {x : Nat} {A : STy} :
      Γ[x]? = some A → SHasType Γ (.var x) A
  | natLit {Γ : SCtx} (n : Nat) :
      SHasType Γ (.natLit n) .nat
  | add {Γ : SCtx} {e₁ e₂ : SExpr} :
      SHasType Γ e₁ .nat → SHasType Γ e₂ .nat → SHasType Γ (.add e₁ e₂) .nat
  | mul {Γ : SCtx} {e₁ e₂ : SExpr} :
      SHasType Γ e₁ .nat → SHasType Γ e₂ .nat → SHasType Γ (.mul e₁ e₂) .nat
  | ifZero {Γ : SCtx} {e₀ e₁ e₂ : SExpr} {A : STy} :
      SHasType Γ e₀ .nat → SHasType Γ e₁ A → SHasType Γ e₂ A → SHasType Γ (.ifZero e₀ e₁ e₂) A
  | lam {Γ : SCtx} {A B : STy} {body : SExpr} :
      SHasType (A :: Γ) body B → SHasType Γ (.lam body) (.arr A B)
  | app {Γ : SCtx} {A B : STy} {e₁ e₂ : SExpr} :
      SHasType Γ e₁ (.arr A B) → SHasType Γ e₂ A → SHasType Γ (.app e₁ e₂) B
  | pair {Γ : SCtx} {A B : STy} {e₁ e₂ : SExpr} :
      SHasType Γ e₁ A → SHasType Γ e₂ B → SHasType Γ (.pair e₁ e₂) (.prod A B)
  | fst {Γ : SCtx} {A B : STy} {e : SExpr} :
      SHasType Γ e (.prod A B) → SHasType Γ (.fst e) A
  | snd {Γ : SCtx} {A B : STy} {e : SExpr} :
      SHasType Γ e (.prod A B) → SHasType Γ (.snd e) B
  | inl {Γ : SCtx} {A B : STy} {e : SExpr} :
      SHasType Γ e A → SHasType Γ (.inl e) (.sum A B)
  | inr {Γ : SCtx} {A B : STy} {e : SExpr} :
      SHasType Γ e B → SHasType Γ (.inr e) (.sum A B)
  | case {Γ : SCtx} {A B C : STy} {e e₁ e₂ : SExpr} :
      SHasType Γ e (.sum A B) → SHasType (A :: Γ) e₁ C → SHasType (B :: Γ) e₂ C →
      SHasType Γ (.case e e₁ e₂) C

/-- Lifting a context-preserving renaming in `STLC`. -/
theorem sLiftRen_ctx_ok {Γ Δ : SCtx} {ρ : Nat → Nat} {T : STy}
    (hρ : ∀ x A, Γ[x]? = some A → Δ[ρ x]? = some A) :
    ∀ x A, (T :: Γ)[x]? = some A → (T :: Δ)[liftRen ρ x]? = some A := by
  intro x A hx
  cases x with
  | zero => simpa [liftRen] using hx
  | succ n => simpa [liftRen] using hρ n A hx

/-- `STLC` typing is preserved by context-preserving renaming. -/
theorem sHasType_rename {Γ Δ : SCtx} {ρ : Nat → Nat} {e : SExpr} {A : STy}
    (hρ : ∀ x T, Γ[x]? = some T → Δ[ρ x]? = some T) (h : SHasType Γ e A) :
    SHasType Δ (sRename ρ e) A := by
  induction h generalizing Δ ρ with
  | var hx => exact SHasType.var (hρ _ _ hx)
  | natLit n => exact SHasType.natLit n
  | add _ _ ih₁ ih₂ => exact SHasType.add (ih₁ hρ) (ih₂ hρ)
  | mul _ _ ih₁ ih₂ => exact SHasType.mul (ih₁ hρ) (ih₂ hρ)
  | ifZero _ _ _ ih₀ ih₁ ih₂ => exact SHasType.ifZero (ih₀ hρ) (ih₁ hρ) (ih₂ hρ)
  | lam _ ih => exact SHasType.lam (ih (sLiftRen_ctx_ok hρ))
  | app _ _ ih₁ ih₂ => exact SHasType.app (ih₁ hρ) (ih₂ hρ)
  | pair _ _ ih₁ ih₂ => exact SHasType.pair (ih₁ hρ) (ih₂ hρ)
  | fst _ ih => exact SHasType.fst (ih hρ)
  | snd _ ih => exact SHasType.snd (ih hρ)
  | inl _ ih => exact SHasType.inl (ih hρ)
  | inr _ ih => exact SHasType.inr (ih hρ)
  | case _ _ _ ih ih₁ ih₂ =>
      exact SHasType.case (ih hρ) (ih₁ (sLiftRen_ctx_ok hρ)) (ih₂ (sLiftRen_ctx_ok hρ))

/-- Weakening `STLC` typing by prepending one type. -/
theorem sHasType_weaken {Γ : SCtx} {e : SExpr} {A T : STy} (h : SHasType Γ e A) :
    SHasType (T :: Γ) (sRename (· + 1) e) A :=
  sHasType_rename (ρ := (· + 1)) (fun _ _ hx => hx) h

/-- Weakening `STLC` typing by prepending two types. -/
theorem sHasType_weaken2 {Γ : SCtx} {e : SExpr} {A T₁ T₂ : STy} (h : SHasType Γ e A) :
    SHasType (T₁ :: T₂ :: Γ) (sRename (· + 2) e) A :=
  sHasType_rename (ρ := (· + 2)) (fun _ _ hx => hx) h

/-- Lifting a well-typed `STLC` substitution under one binder. -/
theorem sLiftSub_ctx_ok {Γ Δ : SCtx} {σ : Nat → SExpr} {T : STy}
    (hσ : ∀ x A, Γ[x]? = some A → SHasType Δ (σ x) A) :
    ∀ x A, (T :: Γ)[x]? = some A → SHasType (T :: Δ) (sLiftSub σ x) A := by
  intro x A hx
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; exact SHasType.var rfl
  | succ n => exact sHasType_weaken (hσ n A hx)

/-- `STLC` typing is preserved by parallel substitution. -/
theorem sHasType_psubst {Γ Δ : SCtx} {σ : Nat → SExpr} {e : SExpr} {A : STy}
    (hσ : ∀ x T, Γ[x]? = some T → SHasType Δ (σ x) T) (h : SHasType Γ e A) :
    SHasType Δ (sSubst σ e) A := by
  induction h generalizing Δ σ with
  | var hx => exact hσ _ _ hx
  | natLit n => exact SHasType.natLit n
  | add _ _ ih₁ ih₂ => exact SHasType.add (ih₁ hσ) (ih₂ hσ)
  | mul _ _ ih₁ ih₂ => exact SHasType.mul (ih₁ hσ) (ih₂ hσ)
  | ifZero _ _ _ ih₀ ih₁ ih₂ => exact SHasType.ifZero (ih₀ hσ) (ih₁ hσ) (ih₂ hσ)
  | lam _ ih => exact SHasType.lam (ih (sLiftSub_ctx_ok hσ))
  | app _ _ ih₁ ih₂ => exact SHasType.app (ih₁ hσ) (ih₂ hσ)
  | pair _ _ ih₁ ih₂ => exact SHasType.pair (ih₁ hσ) (ih₂ hσ)
  | fst _ ih => exact SHasType.fst (ih hσ)
  | snd _ ih => exact SHasType.snd (ih hσ)
  | inl _ ih => exact SHasType.inl (ih hσ)
  | inr _ ih => exact SHasType.inr (ih hσ)
  | case _ _ _ ih ih₁ ih₂ =>
      exact SHasType.case (ih hσ) (ih₁ (sLiftSub_ctx_ok hσ)) (ih₂ (sLiftSub_ctx_ok hσ))

/-- Single-variable substitution lemma for `STLC`. -/
theorem sHasType_subst0 {Γ : SCtx} {body s : SExpr} {A B : STy}
    (hbody : SHasType (A :: Γ) body B) (hs : SHasType Γ s A) :
    SHasType Γ (sSubst (sSubst0 s) body) B := by
  refine sHasType_psubst (σ := sSubst0 s) ?_ hbody
  intro x T hx
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; exact hs
  | succ n => exact SHasType.var hx

/-- Constructive propositional denotation of `STLC` types into `Prop` (`bot ↦ False`). -/
def STy.truth : STy → Prop
  | .bot => False
  | .nat => True
  | .atom _ => True
  | .arr A B => A.truth → B.truth
  | .sum A B => A.truth ∨ B.truth
  | .prod A B => A.truth ∧ B.truth

/-- Semantic soundness of pure `STLC` in `STy.truth` (completely constructive, zero choice). -/
theorem sHasType_truth {Γ : SCtx} {e : SExpr} {A : STy}
    (h : SHasType Γ e A) (hΓ : ∀ (x : Nat) (T : STy), Γ[x]? = some T → T.truth) : A.truth := by
  induction h with
  | var hx => exact hΓ _ _ hx
  | natLit _ => trivial
  | add _ _ _ _ => trivial
  | mul _ _ _ _ => trivial
  | ifZero _ _ _ _ ih₁ _ => exact ih₁ hΓ
  | lam _ ih =>
      intro ha
      refine ih fun x T hx => ?_
      cases x with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx; exact ha
      | succ n => exact hΓ n T hx
  | app _ _ ih₁ ih₂ => exact ih₁ hΓ (ih₂ hΓ)
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ, ih₂ hΓ⟩
  | fst _ ih => exact (ih hΓ).1
  | snd _ ih => exact (ih hΓ).2
  | inl _ ih => exact Or.inl (ih hΓ)
  | inr _ ih => exact Or.inr (ih hΓ)
  | case _ _ _ ih ih₁ ih₂ =>
      rcases ih hΓ with ha | hb
      · refine ih₁ fun x T hx => ?_
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx; exact ha
        | succ n => exact hΓ n T hx
      · refine ih₂ fun x T hx => ?_
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx; exact hb
        | succ n => exact hΓ n T hx

/-- Consistency of pure `STLC`: falsum `⊥` is uninhabited in the empty context. -/
theorem stlc_consistent : ¬ ∃ t : SExpr, SHasType [] t .bot := by
  rintro ⟨t, ht⟩
  exact sHasType_truth ht (fun _ _ hx => nomatch hx)

/-- Every `STLC`-inhabited typing judgment is also inhabited in `λ_C` (embedding `STLC ⊆ λ_C`). -/
theorem stlc_embeds_into_lambdaC {Γ : SCtx} {t : SExpr} {A : STy}
    (h : SHasType Γ t A) : ∃ e : CExpr, HasType (Γ.map ofSTy) e (ofSTy A) := by
  induction h with
  | @var Γ x A hx =>
      refine ⟨.var x, HasType.var ?_⟩
      simp [hx]
  | natLit n => exact ⟨.natLit n, HasType.natLit n⟩
  | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, h₁⟩; rcases ih₂ with ⟨e₂, h₂⟩
      exact ⟨.add e₁ e₂, HasType.add h₁ h₂⟩
  | mul _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, h₁⟩; rcases ih₂ with ⟨e₂, h₂⟩
      exact ⟨.mul e₁ e₂, HasType.mul h₁ h₂⟩
  | ifZero _ _ _ ih₀ ih₁ ih₂ =>
      rcases ih₀ with ⟨e₀, h₀⟩; rcases ih₁ with ⟨e₁, h₁⟩; rcases ih₂ with ⟨e₂, h₂⟩
      exact ⟨.ifZero e₀ e₁ e₂, HasType.ifZero h₀ h₁ h₂⟩
  | @lam Γ A B _ _ ih =>
      rcases ih with ⟨e, he⟩
      exact ⟨.lam (ofSTy A) e, HasType.lam he⟩
  | app _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, h₁⟩; rcases ih₂ with ⟨e₂, h₂⟩
      exact ⟨.app e₁ e₂, HasType.app h₁ h₂⟩
  | pair _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, h₁⟩; rcases ih₂ with ⟨e₂, h₂⟩
      exact ⟨.pair e₁ e₂, HasType.pair h₁ h₂⟩
  | fst _ ih =>
      rcases ih with ⟨e, he⟩; exact ⟨.fst e, HasType.fst he⟩
  | snd _ ih =>
      rcases ih with ⟨e, he⟩; exact ⟨.snd e, HasType.snd he⟩
  | @inl Γ A B _ _ ih =>
      rcases ih with ⟨e, he⟩; exact ⟨.inl (ofSTy B) e, HasType.inl (ofSTy B) he⟩
  | @inr Γ A B _ _ ih =>
      rcases ih with ⟨e, he⟩; exact ⟨.inr (ofSTy A) e, HasType.inr (ofSTy A) he⟩
  | case _ _ _ ih ih₁ ih₂ =>
      rcases ih with ⟨e, he⟩; rcases ih₁ with ⟨e₁, h₁⟩; rcases ih₂ with ⟨e₂, h₂⟩
      exact ⟨.case e e₁ e₂, HasType.case he h₁ h₂⟩

/-! ## Section 3: Full Contextual Reduction (`SRed`, `SRedStar`, `SConv`) and Subject Reduction -/

/-- Full contextual single-step reduction on pure `STLC` terms. -/
inductive SRed : SExpr → SExpr → Prop
  | beta (body arg : SExpr) : SRed (.app (.lam body) arg) (sSubst (sSubst0 arg) body)
  | add (m n : Nat) : SRed (.add (.natLit m) (.natLit n)) (.natLit (m + n))
  | mul (m n : Nat) : SRed (.mul (.natLit m) (.natLit n)) (.natLit (m * n))
  | ifZeroZ (e₁ e₂ : SExpr) : SRed (.ifZero (.natLit 0) e₁ e₂) e₁
  | ifZeroS (n : Nat) (e₁ e₂ : SExpr) : SRed (.ifZero (.natLit (n + 1)) e₁ e₂) e₂
  | fst (e₁ e₂ : SExpr) : SRed (.fst (.pair e₁ e₂)) e₁
  | snd (e₁ e₂ : SExpr) : SRed (.snd (.pair e₁ e₂)) e₂
  | caseInl (v e₁ e₂ : SExpr) : SRed (.case (.inl v) e₁ e₂) (sSubst (sSubst0 v) e₁)
  | caseInr (v e₁ e₂ : SExpr) : SRed (.case (.inr v) e₁ e₂) (sSubst (sSubst0 v) e₂)
  | lamC {e e' : SExpr} : SRed e e' → SRed (.lam e) (.lam e')
  | appL {e₁ e₁' e₂ : SExpr} : SRed e₁ e₁' → SRed (.app e₁ e₂) (.app e₁' e₂)
  | appR {e₁ e₂ e₂' : SExpr} : SRed e₂ e₂' → SRed (.app e₁ e₂) (.app e₁ e₂')
  | addL {e₁ e₁' e₂ : SExpr} : SRed e₁ e₁' → SRed (.add e₁ e₂) (.add e₁' e₂)
  | addR {e₁ e₂ e₂' : SExpr} : SRed e₂ e₂' → SRed (.add e₁ e₂) (.add e₁ e₂')
  | mulL {e₁ e₁' e₂ : SExpr} : SRed e₁ e₁' → SRed (.mul e₁ e₂) (.mul e₁' e₂)
  | mulR {e₁ e₂ e₂' : SExpr} : SRed e₂ e₂' → SRed (.mul e₁ e₂) (.mul e₁ e₂')
  | ifZero0 {e₀ e₀' e₁ e₂ : SExpr} : SRed e₀ e₀' → SRed (.ifZero e₀ e₁ e₂) (.ifZero e₀' e₁ e₂)
  | ifZero1 {e₀ e₁ e₁' e₂ : SExpr} : SRed e₁ e₁' → SRed (.ifZero e₀ e₁ e₂) (.ifZero e₀ e₁' e₂)
  | ifZero2 {e₀ e₁ e₂ e₂' : SExpr} : SRed e₂ e₂' → SRed (.ifZero e₀ e₁ e₂) (.ifZero e₀ e₁ e₂')
  | pairL {e₁ e₁' e₂ : SExpr} : SRed e₁ e₁' → SRed (.pair e₁ e₂) (.pair e₁' e₂)
  | pairR {e₁ e₂ e₂' : SExpr} : SRed e₂ e₂' → SRed (.pair e₁ e₂) (.pair e₁ e₂')
  | fstC {e e' : SExpr} : SRed e e' → SRed (.fst e) (.fst e')
  | sndC {e e' : SExpr} : SRed e e' → SRed (.snd e) (.snd e')
  | inlC {e e' : SExpr} : SRed e e' → SRed (.inl e) (.inl e')
  | inrC {e e' : SExpr} : SRed e e' → SRed (.inr e) (.inr e')
  | case0 {e e' e₁ e₂ : SExpr} : SRed e e' → SRed (.case e e₁ e₂) (.case e' e₁ e₂)
  | case1 {e e₁ e₁' e₂ : SExpr} : SRed e₁ e₁' → SRed (.case e e₁ e₂) (.case e e₁' e₂)
  | case2 {e e₁ e₂ e₂' : SExpr} : SRed e₂ e₂' → SRed (.case e e₁ e₂) (.case e e₁ e₂')

/-- Reflexive-transitive closure of `SRed`. -/
inductive SRedStar : SExpr → SExpr → Prop
  | refl (e : SExpr) : SRedStar e e
  | step {e₁ e₂ e₃ : SExpr} : SRed e₁ e₂ → SRedStar e₂ e₃ → SRedStar e₁ e₃

/-- Common-reduct joinability in `STLC`. -/
def SJoin (e₁ e₂ : SExpr) : Prop :=
  ∃ u, SRedStar e₁ u ∧ SRedStar e₂ u

/-- Full `β`-convertibility (equivalence closure of `SRed`) in `STLC`. -/
inductive SConv : SExpr → SExpr → Prop
  | refl (e : SExpr) : SConv e e
  | step {e₁ e₂ : SExpr} : SRed e₁ e₂ → SConv e₁ e₂
  | symm {e₁ e₂ : SExpr} : SConv e₁ e₂ → SConv e₂ e₁
  | trans {e₁ e₂ e₃ : SExpr} : SConv e₁ e₂ → SConv e₂ e₃ → SConv e₁ e₃

/-- Transitivity of `SRedStar`. -/
theorem SRedStar.trans {e₁ e₂ e₃ : SExpr}
    (h₁ : SRedStar e₁ e₂) (h₂ : SRedStar e₂ e₃) : SRedStar e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact SRedStar.step hs (ih h₂)

/-- Lifts a single `SRed` step into `SRedStar`. -/
theorem SRedStar.single {e₁ e₂ : SExpr} (h : SRed e₁ e₂) : SRedStar e₁ e₂ :=
  SRedStar.step h (SRedStar.refl e₂)

/-- Every `SRedStar` derivation embeds into `SConv`. -/
theorem SRedStar.toSConv {e₁ e₂ : SExpr} (h : SRedStar e₁ e₂) : SConv e₁ e₂ := by
  induction h with
  | refl e => exact SConv.refl e
  | step hs _ ih => exact SConv.trans (SConv.step hs) ih

/-- Common-reduct joinability implies `SConv`. -/
theorem SJoin.toSConv {e₁ e₂ : SExpr} (h : SJoin e₁ e₂) : SConv e₁ e₂ := by
  rcases h with ⟨_, h₁, h₂⟩
  exact SConv.trans h₁.toSConv (SConv.symm h₂.toSConv)

/-- `SRed` commutes with `sRename`. -/
theorem sRed_rename (ρ : Nat → Nat) {e e' : SExpr} (h : SRed e e') :
    SRed (sRename ρ e) (sRename ρ e') := by
  induction h generalizing ρ with
  | beta body arg =>
      simp only [sRename]
      have hsub : sRename ρ (sSubst (sSubst0 arg) body) =
          sSubst (sSubst0 (sRename ρ arg)) (sRename (liftRen ρ) body) := by
        rw [sRename_sSubst, sSubst_sRename]
        apply sSubst_ext; intro n; cases n <;> rfl
      rw [hsub]; exact SRed.beta _ _
  | add m n => exact SRed.add m n
  | mul m n => exact SRed.mul m n
  | ifZeroZ _ _ => exact SRed.ifZeroZ _ _
  | ifZeroS n _ _ => exact SRed.ifZeroS n _ _
  | fst _ _ => exact SRed.fst _ _
  | snd _ _ => exact SRed.snd _ _
  | caseInl v e₁ e₂ =>
      simp only [sRename]
      have hsub : sRename ρ (sSubst (sSubst0 v) e₁) =
          sSubst (sSubst0 (sRename ρ v)) (sRename (liftRen ρ) e₁) := by
        rw [sRename_sSubst, sSubst_sRename]
        apply sSubst_ext; intro n; cases n <;> rfl
      rw [hsub]; exact SRed.caseInl _ _ _
  | caseInr v e₁ e₂ =>
      simp only [sRename]
      have hsub : sRename ρ (sSubst (sSubst0 v) e₂) =
          sSubst (sSubst0 (sRename ρ v)) (sRename (liftRen ρ) e₂) := by
        rw [sRename_sSubst, sSubst_sRename]
        apply sSubst_ext; intro n; cases n <;> rfl
      rw [hsub]; exact SRed.caseInr _ _ _
  | lamC _ ih => exact SRed.lamC (ih (liftRen ρ))
  | appL _ ih => exact SRed.appL (ih ρ)
  | appR _ ih => exact SRed.appR (ih ρ)
  | addL _ ih => exact SRed.addL (ih ρ)
  | addR _ ih => exact SRed.addR (ih ρ)
  | mulL _ ih => exact SRed.mulL (ih ρ)
  | mulR _ ih => exact SRed.mulR (ih ρ)
  | ifZero0 _ ih => exact SRed.ifZero0 (ih ρ)
  | ifZero1 _ ih => exact SRed.ifZero1 (ih ρ)
  | ifZero2 _ ih => exact SRed.ifZero2 (ih ρ)
  | pairL _ ih => exact SRed.pairL (ih ρ)
  | pairR _ ih => exact SRed.pairR (ih ρ)
  | fstC _ ih => exact SRed.fstC (ih ρ)
  | sndC _ ih => exact SRed.sndC (ih ρ)
  | inlC _ ih => exact SRed.inlC (ih ρ)
  | inrC _ ih => exact SRed.inrC (ih ρ)
  | case0 _ ih => exact SRed.case0 (ih ρ)
  | case1 _ ih => exact SRed.case1 (ih (liftRen ρ))
  | case2 _ ih => exact SRed.case2 (ih (liftRen ρ))

/-- `SRedStar` commutes with `sRename`. -/
theorem sRedStar_rename (ρ : Nat → Nat) {e e' : SExpr} (h : SRedStar e e') :
    SRedStar (sRename ρ e) (sRename ρ e') := by
  induction h with
  | refl e => exact SRedStar.refl _
  | step hs _ ih => exact SRedStar.step (sRed_rename ρ hs) ih

/-- Congruence of `SRedStar` under `lam`. -/
theorem sRedStar_lam {e e' : SExpr} (h : SRedStar e e') : SRedStar (.lam e) (.lam e') := by
  induction h with
  | refl _ => exact SRedStar.refl _
  | step hs _ ih => exact SRedStar.step (SRed.lamC hs) ih

/-- Congruence of `SRedStar` in the function position of `app`. -/
theorem sRedStar_appL {e₁ e₁' e₂ : SExpr} (h : SRedStar e₁ e₁') :
    SRedStar (.app e₁ e₂) (.app e₁' e₂) := by
  induction h with
  | refl _ => exact SRedStar.refl _
  | step hs _ ih => exact SRedStar.step (SRed.appL hs) ih

/-- Congruence of `SRedStar` in the argument position of `app`. -/
theorem sRedStar_appR {e₁ e₂ e₂' : SExpr} (h : SRedStar e₂ e₂') :
    SRedStar (.app e₁ e₂) (.app e₁ e₂') := by
  induction h with
  | refl _ => exact SRedStar.refl _
  | step hs _ ih => exact SRedStar.step (SRed.appR hs) ih

/-- Two-sided congruence of `SRedStar` under `app`. -/
theorem sRedStar_app {e₁ e₁' e₂ e₂' : SExpr}
    (h₁ : SRedStar e₁ e₁') (h₂ : SRedStar e₂ e₂') :
    SRedStar (.app e₁ e₂) (.app e₁' e₂') :=
  (sRedStar_appL h₁).trans (sRedStar_appR h₂)

/-- Two-sided congruence of `SRedStar` under `ifZero`. -/
theorem sRedStar_ifZero {e₀ e₀' e₁ e₁' e₂ e₂' : SExpr}
    (h₀ : SRedStar e₀ e₀') (h₁ : SRedStar e₁ e₁') (h₂ : SRedStar e₂ e₂') :
    SRedStar (.ifZero e₀ e₁ e₂) (.ifZero e₀' e₁' e₂') := by
  have p₀ : SRedStar (.ifZero e₀ e₁ e₂) (.ifZero e₀' e₁ e₂) := by
    induction h₀ with
    | refl _ => exact SRedStar.refl _
    | step hs _ ih => exact SRedStar.step (SRed.ifZero0 hs) ih
  have p₁ : SRedStar (.ifZero e₀' e₁ e₂) (.ifZero e₀' e₁' e₂) := by
    clear p₀ h₀
    induction h₁ with
    | refl _ => exact SRedStar.refl _
    | step hs _ ih => exact SRedStar.step (SRed.ifZero1 hs) ih
  have p₂ : SRedStar (.ifZero e₀' e₁' e₂) (.ifZero e₀' e₁' e₂') := by
    clear p₀ p₁ h₀ h₁
    induction h₂ with
    | refl _ => exact SRedStar.refl _
    | step hs _ ih => exact SRedStar.step (SRed.ifZero2 hs) ih
  exact p₀.trans (p₁.trans p₂)

/-- Three-sided congruence of `SRedStar` under `case`. -/
theorem sRedStar_case {e e' e₁ e₁' e₂ e₂' : SExpr}
    (h : SRedStar e e') (h₁ : SRedStar e₁ e₁') (h₂ : SRedStar e₂ e₂') :
    SRedStar (.case e e₁ e₂) (.case e' e₁' e₂') := by
  have p₀ : SRedStar (.case e e₁ e₂) (.case e' e₁ e₂) := by
    induction h with
    | refl _ => exact SRedStar.refl _
    | step hs _ ih => exact SRedStar.step (SRed.case0 hs) ih
  have p₁ : SRedStar (.case e' e₁ e₂) (.case e' e₁' e₂) := by
    clear p₀ h
    induction h₁ with
    | refl _ => exact SRedStar.refl _
    | step hs _ ih => exact SRedStar.step (SRed.case1 hs) ih
  have p₂ : SRedStar (.case e' e₁' e₂) (.case e' e₁' e₂') := by
    clear p₀ p₁ h h₁
    induction h₂ with
    | refl _ => exact SRedStar.refl _
    | step hs _ ih => exact SRedStar.step (SRed.case2 hs) ih
  exact p₀.trans (p₁.trans p₂)

/-- Subject reduction for pure `STLC`: `SRed` preserves `SHasType`. -/
theorem sRed_preservation {Γ : SCtx} {e e' : SExpr} {A : STy}
    (ht : SHasType Γ e A) (hr : SRed e e') : SHasType Γ e' A := by
  induction hr generalizing Γ A with
  | beta body arg =>
      cases ht with
      | app hlam harg =>
          cases hlam with
          | lam hbody => exact sHasType_subst0 hbody harg
  | add m n => cases ht; exact SHasType.natLit (m + n)
  | mul m n => cases ht; exact SHasType.natLit (m * n)
  | ifZeroZ _ _ => cases ht with | ifZero _ h₁ _ => exact h₁
  | ifZeroS _ _ _ => cases ht with | ifZero _ _ h₂ => exact h₂
  | fst _ _ =>
      cases ht with
      | fst hp => cases hp with | pair h₁ _ => exact h₁
  | snd _ _ =>
      cases ht with
      | snd hp => cases hp with | pair _ h₂ => exact h₂
  | caseInl _ _ _ =>
      cases ht with
      | case hs h₁ _ => cases hs with | inl hv => exact sHasType_subst0 h₁ hv
  | caseInr _ _ _ =>
      cases ht with
      | case hs _ h₂ => cases hs with | inr hv => exact sHasType_subst0 h₂ hv
  | lamC _ ih => cases ht with | lam hb => exact SHasType.lam (ih hb)
  | appL _ ih => cases ht with | app h₁ h₂ => exact SHasType.app (ih h₁) h₂
  | appR _ ih => cases ht with | app h₁ h₂ => exact SHasType.app h₁ (ih h₂)
  | addL _ ih => cases ht with | add h₁ h₂ => exact SHasType.add (ih h₁) h₂
  | addR _ ih => cases ht with | add h₁ h₂ => exact SHasType.add h₁ (ih h₂)
  | mulL _ ih => cases ht with | mul h₁ h₂ => exact SHasType.mul (ih h₁) h₂
  | mulR _ ih => cases ht with | mul h₁ h₂ => exact SHasType.mul h₁ (ih h₂)
  | ifZero0 _ ih => cases ht with | ifZero h₀ h₁ h₂ => exact SHasType.ifZero (ih h₀) h₁ h₂
  | ifZero1 _ ih => cases ht with | ifZero h₀ h₁ h₂ => exact SHasType.ifZero h₀ (ih h₁) h₂
  | ifZero2 _ ih => cases ht with | ifZero h₀ h₁ h₂ => exact SHasType.ifZero h₀ h₁ (ih h₂)
  | pairL _ ih => cases ht with | pair h₁ h₂ => exact SHasType.pair (ih h₁) h₂
  | pairR _ ih => cases ht with | pair h₁ h₂ => exact SHasType.pair h₁ (ih h₂)
  | fstC _ ih => cases ht with | fst hp => exact SHasType.fst (ih hp)
  | sndC _ ih => cases ht with | snd hp => exact SHasType.snd (ih hp)
  | inlC _ ih => cases ht with | inl hv => exact SHasType.inl (ih hv)
  | inrC _ ih => cases ht with | inr hv => exact SHasType.inr (ih hv)
  | case0 _ ih => cases ht with | case hs h₁ h₂ => exact SHasType.case (ih hs) h₁ h₂
  | case1 _ ih => cases ht with | case hs h₁ h₂ => exact SHasType.case hs (ih h₁) h₂
  | case2 _ ih => cases ht with | case hs h₁ h₂ => exact SHasType.case hs h₁ (ih h₂)

/-! ## Section 4: Griffin / Kolmogorov–Plotkin Double-Negation CPS Translation -/

/-- Plotkin–Griffin call-by-value value-type translation `A*`: arrows map to
`A* → ¬¬(B*)`, while base types, sums, and products translate structurally. -/
def cpsTy : CTy → STy
  | .bot => .bot
  | .nat => .nat
  | .atom a => .atom a
  | .arr A B => .arr (cpsTy A) (cpsTy B).dneg
  | .sum A B => .sum (cpsTy A) (cpsTy B)
  | .prod A B => .prod (cpsTy A) (cpsTy B)

/-- Pointwise CPS translation of a typing context. -/
def cpsCtx (Γ : Ctx) : SCtx :=
  Γ.map cpsTy

/-- Renaming used inside `case` branches of `cpsExprWith`: keeps the branch variable `0`
and shifts outer context variables past `s` and `k`. -/
def shiftCase : Nat → Nat
  | 0 => 0
  | n + 1 => n + 3

/-- Renaming used inside `case` evaluation-frame continuations: keeps the branch variable `0`
and shifts outer context variables past `s`. -/
def swap1 : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- Plotkin–Griffin CBV double-negation CPS translation parameterized by a top-level prompt
continuation `k_top` (used only by runtime `topAbort`; ignored by every source `λ_C` term). -/
def cpsExprWith (k_top : SExpr) : CExpr → SExpr
  | .var x => .lam (.app (.var 0) (.var (x + 1)))
  | .natLit n => .lam (.app (.var 0) (.natLit n))
  | .add e₁ e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₁))
        (.lam (.app (sRename (· + 2) (cpsExprWith k_top e₂))
          (.lam (.app (.var 2) (.add (.var 1) (.var 0)))))))
  | .mul e₁ e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₁))
        (.lam (.app (sRename (· + 2) (cpsExprWith k_top e₂))
          (.lam (.app (.var 2) (.mul (.var 1) (.var 0)))))))
  | .ifZero e₀ e₁ e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₀))
        (.lam (.ifZero (.var 0)
          (.app (sRename (· + 2) (cpsExprWith k_top e₁)) (.var 1))
          (.app (sRename (· + 2) (cpsExprWith k_top e₂)) (.var 1)))))
  | .lam _ body =>
      .lam (.app (.var 0) (sRename (· + 1) (.lam (cpsExprWith (sRename (· + 1) k_top) body))))
  | .app e₁ e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₁))
        (.lam (.app (sRename (· + 2) (cpsExprWith k_top e₂))
          (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))))
  | .pair e₁ e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₁))
        (.lam (.app (sRename (· + 2) (cpsExprWith k_top e₂))
          (.lam (.app (.var 2) (.pair (.var 1) (.var 0)))))))
  | .fst e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.app (.var 1) (.fst (.var 0)))))
  | .snd e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.app (.var 1) (.snd (.var 0)))))
  | .inl _ e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.app (.var 1) (.inl (.var 0)))))
  | .inr _ e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.app (.var 1) (.inr (.var 0)))))
  | .case e e₁ e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.case (.var 0)
          (.app (sRename shiftCase (cpsExprWith (sRename (· + 1) k_top) e₁)) (.var 2))
          (.app (sRename shiftCase (cpsExprWith (sRename (· + 1) k_top) e₂)) (.var 2)))))
  | .abort _ e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e)) (.lam (.var 0)))
  | .ctrlC _ e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.app (.app (.var 0) (.lam (.lam (.app (.var 3) (.var 1))))) (.lam (.var 0)))))
  | .callcc _ _ e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e))
        (.lam (.app (.app (.var 0) (.lam (.lam (.app (.var 3) (.var 1))))) (.var 1))))
  | .topAbort _ e =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e)) (sRename (· + 1) k_top))

/-- Canonical source-language double-negation CPS translation `cpsExpr : CExpr → SExpr`. -/
def cpsExpr (e : CExpr) : SExpr :=
  cpsExprWith (.lam (.var 0)) e

/-- Value translation `v*` paired with `cpsExprWith k_top`. -/
def cpsValWith (k_top : SExpr) : CExpr → SExpr
  | .natLit n => .natLit n
  | .lam _ body => .lam (cpsExprWith (sRename (· + 1) k_top) body)
  | .pair v₁ v₂ => .pair (cpsValWith k_top v₁) (cpsValWith k_top v₂)
  | .inl _ v => .inl (cpsValWith k_top v)
  | .inr _ v => .inr (cpsValWith k_top v)
  | _ => .natLit 0

/-- Canonical source-language value CPS translation. -/
def cpsVal (v : CExpr) : SExpr :=
  cpsValWith (.lam (.var 0)) v

/-! ## Section 5: Type Preservation of CPS Translation and Consistency of `λ_C` -/

/-- **Type Preservation of Griffin's Double-Negation CPS Translation:**
Every well-typed classical `λ_C` term `Γ ⊢ e : A` translates to a pure intuitionistic `STLC`
term `cpsCtx Γ ⊢_I cpsExprWith k_top e : ¬¬(cpsTy A)` (independent of `k_top`). -/
theorem cpsExprWith_type_preservation (k_top : SExpr) {Γ : Ctx} {e : CExpr} {A : CTy}
    (h : HasType Γ e A) :
    SHasType (cpsCtx Γ) (cpsExprWith k_top e) (cpsTy A).dneg := by
  induction h generalizing k_top with
  | @var Γ x A hx =>
      refine SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.var ?_))
      simp [cpsCtx, hx]
  | natLit n =>
      exact SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.natLit n))
  | add _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih₁ k_top)) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 (ih₂ k_top)) (SHasType.lam ?_)
      exact SHasType.app (SHasType.var rfl) (SHasType.add (SHasType.var rfl) (SHasType.var rfl))
  | mul _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih₁ k_top)) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 (ih₂ k_top)) (SHasType.lam ?_)
      exact SHasType.app (SHasType.var rfl) (SHasType.mul (SHasType.var rfl) (SHasType.var rfl))
  | ifZero _ _ _ ih₀ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih₀ k_top)) (SHasType.lam ?_))
      exact SHasType.ifZero (SHasType.var rfl)
        (SHasType.app (sHasType_weaken2 (ih₁ k_top)) (SHasType.var rfl))
        (SHasType.app (sHasType_weaken2 (ih₂ k_top)) (SHasType.var rfl))
  | lam _ ih =>
      exact SHasType.lam
        (SHasType.app (SHasType.var rfl)
          (sHasType_weaken (SHasType.lam (ih (sRename (· + 1) k_top)))))
  | app _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih₁ k_top)) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 (ih₂ k_top)) (SHasType.lam ?_)
      exact SHasType.app (SHasType.app (SHasType.var rfl) (SHasType.var rfl)) (SHasType.var rfl)
  | pair _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih₁ k_top)) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 (ih₂ k_top)) (SHasType.lam ?_)
      exact SHasType.app (SHasType.var rfl) (SHasType.pair (SHasType.var rfl) (SHasType.var rfl))
  | fst _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.fst (SHasType.var rfl))
  | snd _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.snd (SHasType.var rfl))
  | inl _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.inl (SHasType.var rfl))
  | inr _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.inr (SHasType.var rfl))
  | case _ _ _ ih ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      have hsc : ∀ (T₁ T₂ T₃ : STy) (Δ : SCtx),
          ∀ x U, (T₁ :: Δ)[x]? = some U → (T₁ :: T₂ :: T₃ :: Δ)[shiftCase x]? = some U := by
        intro T₁ T₂ T₃ Δ x U hx
        cases x with
        | zero => simpa [shiftCase] using hx
        | succ n => simpa [shiftCase] using hx
      exact SHasType.case (SHasType.var rfl)
        (SHasType.app
          (sHasType_rename (hsc _ _ _ _) (ih₁ (sRename (· + 1) k_top)))
          (SHasType.var rfl))
        (SHasType.app
          (sHasType_rename (hsc _ _ _ _) (ih₂ (sRename (· + 1) k_top)))
          (SHasType.var rfl))
  | abort _ _ ih =>
      exact SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam (SHasType.var rfl)))
  | ctrlC _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      exact SHasType.app
        (SHasType.app (SHasType.var rfl)
          (SHasType.lam (SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.var rfl)))))
        (SHasType.lam (SHasType.var rfl))
  | callcc _ _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken (ih k_top)) (SHasType.lam ?_))
      exact SHasType.app
        (SHasType.app (SHasType.var rfl)
          (SHasType.lam (SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.var rfl)))))
        (SHasType.var rfl)

/-- Source-language CPS type preservation for `cpsExpr`. -/
theorem cpsExpr_type_preservation {Γ : Ctx} {e : CExpr} {A : CTy} (h : HasType Γ e A) :
    SHasType (cpsCtx Γ) (cpsExpr e) (cpsTy A).dneg :=
  cpsExprWith_type_preservation (.lam (.var 0)) h

/-- Runtime CPS type preservation: every `RHasType R Γ e A` (including `topAbort`) translates
into pure `STLC` in context `cpsCtx Γ ++ [¬(cpsTy R)]` with `k_top = .var Γ.length`. -/
theorem cpsExprWith_runtime_type_preservation {R : CTy} {Γ : Ctx} {e : CExpr} {A : CTy}
    (h : RHasType R Γ e A) :
    SHasType (cpsCtx Γ ++ [STy.neg (cpsTy R)])
      (cpsExprWith (.var Γ.length) e) (cpsTy A).dneg := by
  induction h with
  | @var Γ x A hx =>
      refine SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.var ?_))
      have hlt : x < (cpsCtx Γ).length := by
        have hlen : x < Γ.length := (List.getElem?_eq_some_iff.mp hx).1
        simpa [cpsCtx] using hlen
      rw [List.getElem?_cons_succ, List.getElem?_append_left hlt]
      simp [cpsCtx, hx]
  | natLit n =>
      exact SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.natLit n))
  | add _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih₁) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 ih₂) (SHasType.lam ?_)
      exact SHasType.app (SHasType.var rfl) (SHasType.add (SHasType.var rfl) (SHasType.var rfl))
  | mul _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih₁) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 ih₂) (SHasType.lam ?_)
      exact SHasType.app (SHasType.var rfl) (SHasType.mul (SHasType.var rfl) (SHasType.var rfl))
  | ifZero _ _ _ ih₀ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih₀) (SHasType.lam ?_))
      exact SHasType.ifZero (SHasType.var rfl)
        (SHasType.app (sHasType_weaken2 ih₁) (SHasType.var rfl))
        (SHasType.app (sHasType_weaken2 ih₂) (SHasType.var rfl))
  | lam _ ih =>
      exact SHasType.lam
        (SHasType.app (SHasType.var rfl) (sHasType_weaken (SHasType.lam ih)))
  | app _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih₁) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 ih₂) (SHasType.lam ?_)
      exact SHasType.app (SHasType.app (SHasType.var rfl) (SHasType.var rfl)) (SHasType.var rfl)
  | pair _ _ ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih₁) (SHasType.lam ?_))
      refine SHasType.app (sHasType_weaken2 ih₂) (SHasType.lam ?_)
      exact SHasType.app (SHasType.var rfl) (SHasType.pair (SHasType.var rfl) (SHasType.var rfl))
  | fst _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.fst (SHasType.var rfl))
  | snd _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.snd (SHasType.var rfl))
  | inl _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.inl (SHasType.var rfl))
  | inr _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      exact SHasType.app (SHasType.var rfl) (SHasType.inr (SHasType.var rfl))
  | case _ _ _ ih ih₁ ih₂ =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      have hsc : ∀ (T₁ T₂ T₃ : STy) (Δ : SCtx),
          ∀ x U, (T₁ :: Δ)[x]? = some U → (T₁ :: T₂ :: T₃ :: Δ)[shiftCase x]? = some U := by
        intro T₁ T₂ T₃ Δ x U hx
        cases x with
        | zero => simpa [shiftCase] using hx
        | succ n => simpa [shiftCase] using hx
      exact SHasType.case (SHasType.var rfl)
        (SHasType.app (sHasType_rename (hsc _ _ _ _) ih₁) (SHasType.var rfl))
        (SHasType.app (sHasType_rename (hsc _ _ _ _) ih₂) (SHasType.var rfl))
  | abort _ _ ih =>
      exact SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam (SHasType.var rfl)))
  | ctrlC _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      exact SHasType.app
        (SHasType.app (SHasType.var rfl)
          (SHasType.lam (SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.var rfl)))))
        (SHasType.lam (SHasType.var rfl))
  | callcc _ _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.lam ?_))
      exact SHasType.app
        (SHasType.app (SHasType.var rfl)
          (SHasType.lam (SHasType.lam (SHasType.app (SHasType.var rfl) (SHasType.var rfl)))))
        (SHasType.var rfl)
  | @topAbort Γ B _ _ ih =>
      refine SHasType.lam (SHasType.app (sHasType_weaken ih) (SHasType.var ?_))
      have hlen : (cpsCtx Γ).length = Γ.length := List.length_map _
      rw [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_of_eq hlen)]
      simp [hlen]

/-- **Consistency of `λ_C` via Griffin's Double-Negation CPS Translation:**
No closed `λ_C` source program has type `⊥` (`¬ ∃ e, HasType [] e .bot`). Proof: translate
`e : ⊥` to `cpsExpr e : ¬¬⊥` in pure `STLC`, apply to `λx. x : ⊥ → ⊥` to inhabit `⊥` in
`STLC`, contradicting `stlc_consistent`. -/
theorem griffin90_lambdaC_consistent : ¬ ∃ e : CExpr, HasType [] e .bot := by
  rintro ⟨e, he⟩
  have hcps : SHasType [] (cpsExpr e) (STy.dneg .bot) := cpsExpr_type_preservation he
  have hbot : SHasType [] (.app (cpsExpr e) (.lam (.var 0))) .bot :=
    SHasType.app hcps (SHasType.lam (SHasType.var rfl))
  exact stlc_consistent ⟨_, hbot⟩

/-! ## Section 6: Classical-to-Intuitionistic Operational Simulation (`cps_simulates_cstep`) -/

/-- Renaming commutes with `cpsExprWith`. -/
theorem sRename_cpsExprWith (ρ : Nat → Nat) (k_top : SExpr) (e : CExpr) :
    sRename ρ (cpsExprWith k_top e) = cpsExprWith (sRename ρ k_top) (rename ρ e) := by
  induction e generalizing ρ k_top with
  | var x => rfl
  | natLit n => rfl
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have h2 : liftRen (liftRen ρ) ∘ (· + 2) = (· + 2) ∘ ρ := by funext n; rfl
      rw [h1, h2, ← sRename_comp, ← sRename_comp, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have h2 : liftRen (liftRen ρ) ∘ (· + 2) = (· + 2) ∘ ρ := by funext n; rfl
      rw [h1, h2, ← sRename_comp, ← sRename_comp, ih₁, ih₂]
  | ifZero e₀ e₁ e₂ ih₀ ih₁ ih₂ =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have h2 : liftRen (liftRen ρ) ∘ (· + 2) = (· + 2) ∘ ρ := by funext n; rfl
      rw [h1, h2, ← sRename_comp, ← sRename_comp, ← sRename_comp, ih₀, ih₁, ih₂]
  | lam A body ih =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have h2 : liftRen (liftRen ρ) ∘ liftRen (· + 1) = liftRen (· + 1) ∘ liftRen ρ := by
        funext n; cases n <;> rfl
      congr 1; congr 1; congr 1
      rw [h2, ← sRename_comp, ih (liftRen ρ) (sRename (· + 1) k_top),
        sRename_comp, h1, ← sRename_comp]
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have h2 : liftRen (liftRen ρ) ∘ (· + 2) = (· + 2) ∘ ρ := by funext n; rfl
      rw [h1, h2, ← sRename_comp, ← sRename_comp, ih₁, ih₂]
  | pair e₁ e₂ ih₁ ih₂ =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have h2 : liftRen (liftRen ρ) ∘ (· + 2) = (· + 2) ∘ ρ := by funext n; rfl
      rw [h1, h2, ← sRename_comp, ← sRename_comp, ih₁, ih₂]
  | fst e ih | snd e ih | inl _ e ih | inr _ e ih | abort _ e ih | ctrlC _ e ih | callcc _ _ e ih =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      rw [h1, ← sRename_comp, ih]
  | case e e₁ e₂ ih ih₁ ih₂ =>
      simp only [cpsExprWith, rename, sRename, sRename_comp, liftRen]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      have hc : liftRen (liftRen (liftRen ρ)) ∘ shiftCase = shiftCase ∘ liftRen ρ := by
        funext n; cases n <;> rfl
      rw [h1, hc, ← sRename_comp, ← sRename_comp, ← sRename_comp, ih,
        ih₁ (liftRen ρ), ih₂ (liftRen ρ), sRename_comp, h1, ← sRename_comp]
  | topAbort _ e ih =>
      simp only [cpsExprWith, rename, sRename, sRename_comp]
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      rw [h1, ← sRename_comp, ← sRename_comp, ih]

/-- Renaming commutes with `cpsValWith` on values. -/
theorem sRename_cpsValWith (ρ : Nat → Nat) (k_top : SExpr) {v : CExpr} (hv : IsVal v) :
    sRename ρ (cpsValWith k_top v) = cpsValWith (sRename ρ k_top) (rename ρ v) := by
  induction hv generalizing ρ k_top with
  | natLit _ => rfl
  | lam A body =>
      simp only [cpsValWith, rename, sRename]
      congr 1
      have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
      rw [sRename_cpsExprWith, sRename_comp, h1, ← sRename_comp]
  | pair _ _ ih₁ ih₂ => simp [cpsValWith, rename, sRename, ih₁, ih₂]
  | inl _ _ ih => simp [cpsValWith, rename, sRename, ih]
  | inr _ _ ih => simp [cpsValWith, rename, sRename, ih]

/-- Value-reduction lemma: applying the CPS translation of any value `v` to any continuation
`k` reduces in pure `STLC` to `app k (cpsValWith k_top v)`. -/
theorem cpsExprWith_val_red (k_top : SExpr) {v : CExpr} (hv : IsVal v) (k : SExpr) :
    SRedStar (.app (cpsExprWith k_top v) k) (.app k (cpsValWith k_top v)) := by
  induction hv generalizing k with
  | natLit n =>
      exact SRedStar.single (SRed.beta _ _)
  | lam A body =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1]
      exact SRedStar.refl _
  | @pair v₁ v₂ hv₁ hv₂ ih₁ ih₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
      have h2k : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2k]
      have h1 := ih₁ (.lam (.app (sRename (· + 1) (cpsExprWith k_top v₂))
        (.lam (.app (sRename (· + 2) k) (.pair (.var 1) (.var 0))))))
      have hstep1 : SRedStar
          (.app (cpsExprWith k_top v₁)
            (.lam (.app (sRename (· + 1) (cpsExprWith k_top v₂))
              (.lam (.app (sRename (· + 2) k) (.pair (.var 1) (.var 0)))))))
          (.app (cpsExprWith k_top v₂)
            (.lam (.app (sRename (· + 1) k) (.pair (sRename (· + 1) (cpsValWith k_top v₁)) (.var 0))))) := by
        refine h1.trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        exact SRedStar.refl _
      refine hstep1.trans ?_
      have h2 := ih₂ (.lam (.app (sRename (· + 1) k)
        (.pair (sRename (· + 1) (cpsValWith k_top v₁)) (.var 0))))
      refine h2.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0, sSubst0_shift1]
      exact SRedStar.refl _
  | inl B hv ih =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub]
      have h1 := ih (.lam (.app (sRename (· + 1) k) (.inl (.var 0))))
      refine h1.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0, sSubst0_shift1]
      exact SRedStar.refl _
  | inr A hv ih =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub]
      have h1 := ih (.lam (.app (sRename (· + 1) k) (.inr (.var 0))))
      refine h1.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0, sSubst0_shift1]
      exact SRedStar.refl _

/-- Every value's CPS translation reduces under `λk` to `λk. k (sRename (·+1) v*)`. -/
theorem cpsExprWith_val_eta (k_top : SExpr) {v : CExpr} (hv : IsVal v) :
    SRedStar (cpsExprWith k_top v)
      (.lam (.app (.var 0) (sRename (· + 1) (cpsValWith k_top v)))) := by
  induction hv with
  | natLit n => exact SRedStar.refl _
  | lam A body => exact SRedStar.refl _
  | @pair v₁ v₂ hv₁ hv₂ _ _ =>
      refine sRedStar_lam ?_
      have h1 := cpsExprWith_val_red (sRename (· + 1) k_top) (isVal_rename (· + 1) hv₁)
        (.lam (.app (sRename (· + 2) (cpsExprWith k_top v₂))
          (.lam (.app (.var 2) (.pair (.var 1) (.var 0))))))
      rw [← sRename_cpsExprWith, ← sRename_cpsValWith _ _ hv₁] at h1
      refine h1.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0, sLiftSub]
      have hshift : sSubst (sSubst0 (sRename (· + 1) (cpsValWith k_top v₁)))
          (sRename (· + 2) (cpsExprWith k_top v₂)) =
          sRename (· + 1) (cpsExprWith k_top v₂) := by
        rw [sSubst_sRename]
        have hf : (sSubst0 (sRename (· + 1) (cpsValWith k_top v₁)) ∘ (· + 2)) =
            (SExpr.var ∘ (· + 1)) := by funext n; rfl
        rw [hf, ← sSubst_sRename, sSubst_var]
      rw [hshift]
      have h2 := cpsExprWith_val_red (sRename (· + 1) k_top) (isVal_rename (· + 1) hv₂)
        (.lam (.app (.var 1) (.pair (sRename (· + 1) (sRename (· + 1) (cpsValWith k_top v₁))) (.var 0))))
      rw [← sRename_cpsExprWith, ← sRename_cpsValWith _ _ hv₂] at h2
      refine h2.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0, sSubst0_shift1]
      exact SRedStar.refl _
  | inl B hv _ =>
      refine sRedStar_lam ?_
      have h1 := cpsExprWith_val_red (sRename (· + 1) k_top) (isVal_rename (· + 1) hv)
        (.lam (.app (.var 1) (.inl (.var 0))))
      rw [← sRename_cpsExprWith, ← sRename_cpsValWith _ _ hv] at h1
      refine h1.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0]
      exact SRedStar.refl _
  | inr A hv _ =>
      refine sRedStar_lam ?_
      have h1 := cpsExprWith_val_red (sRename (· + 1) k_top) (isVal_rename (· + 1) hv)
        (.lam (.app (.var 1) (.inr (.var 0))))
      rw [← sRename_cpsExprWith, ← sRename_cpsValWith _ _ hv] at h1
      refine h1.trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0]
      exact SRedStar.refl _

/-- Maps a value-or-variable substitution entry to its CPS value target. -/
def cpsSubEntry (k_top : SExpr) : CExpr → SExpr
  | .var y => .var y
  | v => cpsValWith k_top v

/-- Predicate characterizing substitutions whose images are values or variables (satisfied by
`subst0 v` whenever `IsVal v`, and closed under `liftSub`). -/
def ValOrVarSub (σ : Nat → CExpr) : Prop :=
  ∀ n, IsVal (σ n) ∨ ∃ y, σ n = .var y

/-- `subst0 v` is a `ValOrVarSub` whenever `IsVal v`. -/
theorem valOrVarSub_subst0 {v : CExpr} (hv : IsVal v) : ValOrVarSub (subst0 v) := by
  intro n; cases n with
  | zero => exact Or.inl hv
  | succ k => exact Or.inr ⟨k, rfl⟩

/-- `liftSub` preserves `ValOrVarSub`. -/
theorem valOrVarSub_liftSub {σ : Nat → CExpr} (hσ : ValOrVarSub σ) : ValOrVarSub (liftSub σ) := by
  intro n; cases n with
  | zero => exact Or.inr ⟨0, rfl⟩
  | succ k =>
      rcases hσ k with hv | ⟨y, hy⟩
      · exact Or.inl (isVal_rename (· + 1) hv)
      · exact Or.inr ⟨y + 1, by simp [liftSub, hy, rename]⟩

/-- Translating `liftSub σ` agrees with `sLiftSub` of the translated substitution. -/
theorem cpsSubEntry_liftSub {k_top : SExpr} (hk : ClosedSExpr k_top)
    {σ : Nat → CExpr} (hσ : ValOrVarSub σ) (n : Nat) :
    cpsSubEntry k_top (liftSub σ n) = sLiftSub (fun m => cpsSubEntry k_top (σ m)) n := by
  cases n with
  | zero => rfl
  | succ k =>
      rcases hσ k with hv | ⟨y, hy⟩
      · have hren := sRename_cpsValWith (· + 1) k_top hv
        rw [hk.1] at hren
        generalize hsk : σ k = w at hv hren
        simp only [liftSub, sLiftSub, hsk]
        cases hv with
        | natLit _ | lam _ _ | pair _ _ | inl _ _ | inr _ _ =>
            simpa [cpsSubEntry, rename] using hren.symm
      · simp [liftSub, hy, rename, cpsSubEntry, sLiftSub, sRename]

/-- **CPS Substitution Lemma:** for any closed `k_top` and any value-or-variable substitution
`σ`, `cpsExprWith k_top (psubst σ e)` reduces in pure `STLC` to
`sSubst (cpsSubEntry k_top ∘ σ) (cpsExprWith k_top e)`. -/
theorem cpsExprWith_psubst {k_top : SExpr} (hk : ClosedSExpr k_top)
    {σ : Nat → CExpr} (hσ : ValOrVarSub σ) (e : CExpr) :
    SRedStar (cpsExprWith k_top (psubst σ e))
      (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e)) := by
  induction e generalizing σ with
  | var n =>
      rcases hσ n with hv | ⟨y, hy⟩
      · generalize hsn : σ n = w at hv
        simp only [psubst, cpsExprWith, sSubst, sLiftSub, hsn]
        cases hv with
        | natLit _ | lam _ _ | pair _ _ | inl _ _ | inr _ _ =>
            exact cpsExprWith_val_eta k_top (by constructor <;> assumption)
      · simp [psubst, hy, cpsExprWith, sSubst, sLiftSub, cpsSubEntry, sRename]
        exact SRedStar.refl _
  | natLit _ => exact SRedStar.refl _
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [psubst, cpsExprWith, sSubst]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e₁)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₁)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      have h2 : sSubst (sLiftSub (sLiftSub (fun n => cpsSubEntry k_top (σ n))))
          (sRename (· + 2) (cpsExprWith k_top e₂)) =
          sRename (· + 2) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₂)) := by
        rw [sSubst_sRename, sRename_sSubst]
        apply sSubst_ext; intro n; simp [sLiftSub, sRename_comp]; rfl
      rw [h1, h2]
      exact sRedStar_lam (sRedStar_app (sRedStar_rename _ (ih₁ hσ))
        (sRedStar_lam (sRedStar_appL (sRedStar_rename _ (ih₂ hσ)))))
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [psubst, cpsExprWith, sSubst]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e₁)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₁)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      have h2 : sSubst (sLiftSub (sLiftSub (fun n => cpsSubEntry k_top (σ n))))
          (sRename (· + 2) (cpsExprWith k_top e₂)) =
          sRename (· + 2) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₂)) := by
        rw [sSubst_sRename, sRename_sSubst]
        apply sSubst_ext; intro n; simp [sLiftSub, sRename_comp]; rfl
      rw [h1, h2]
      exact sRedStar_lam (sRedStar_app (sRedStar_rename _ (ih₁ hσ))
        (sRedStar_lam (sRedStar_appL (sRedStar_rename _ (ih₂ hσ)))))
  | ifZero e₀ e₁ e₂ ih₀ ih₁ ih₂ =>
      simp only [psubst, cpsExprWith, sSubst]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e₀)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₀)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      have h2 : ∀ t, sSubst (sLiftSub (sLiftSub (fun n => cpsSubEntry k_top (σ n))))
          (sRename (· + 2) t) =
          sRename (· + 2) (sSubst (fun n => cpsSubEntry k_top (σ n)) t) := by
        intro t; rw [sSubst_sRename, sRename_sSubst]
        apply sSubst_ext; intro n; simp [sLiftSub, sRename_comp]; rfl
      rw [h1, h2, h2]
      exact sRedStar_lam (sRedStar_app (sRedStar_rename _ (ih₀ hσ))
        (sRedStar_lam (sRedStar_ifZero (SRedStar.refl _)
          (sRedStar_appL (sRedStar_rename _ (ih₁ hσ)))
          (sRedStar_appL (sRedStar_rename _ (ih₂ hσ))))))
  | lam A body ih =>
      simp only [psubst, cpsExprWith, sSubst, hk.1]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (.lam (cpsExprWith k_top body))) =
          sRename (· + 1) (.lam (sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
            (cpsExprWith k_top body))) := by
        rw [sSubst_sRename]
        change sSubst (fun n => sRename (· + 1) (cpsSubEntry k_top (σ n)))
            (.lam (cpsExprWith k_top body)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n))
            (.lam (cpsExprWith k_top body)))
        exact (sRename_sSubst (· + 1) (fun n => cpsSubEntry k_top (σ n))
          (.lam (cpsExprWith k_top body))).symm
      rw [h1]
      have hlift : (fun n => cpsSubEntry k_top (liftSub σ n)) =
          sLiftSub (fun n => cpsSubEntry k_top (σ n)) :=
        funext (cpsSubEntry_liftSub hk hσ)
      have hbody := ih (valOrVarSub_liftSub hσ)
      rw [hlift] at hbody
      exact sRedStar_lam (sRedStar_appR (sRedStar_rename _ (sRedStar_lam hbody)))
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [psubst, cpsExprWith, sSubst]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e₁)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₁)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      have h2 : sSubst (sLiftSub (sLiftSub (fun n => cpsSubEntry k_top (σ n))))
          (sRename (· + 2) (cpsExprWith k_top e₂)) =
          sRename (· + 2) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₂)) := by
        rw [sSubst_sRename, sRename_sSubst]
        apply sSubst_ext; intro n; simp [sLiftSub, sRename_comp]; rfl
      rw [h1, h2]
      exact sRedStar_lam (sRedStar_app (sRedStar_rename _ (ih₁ hσ))
        (sRedStar_lam (sRedStar_appL (sRedStar_rename _ (ih₂ hσ)))))
  | pair e₁ e₂ ih₁ ih₂ =>
      simp only [psubst, cpsExprWith, sSubst]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e₁)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₁)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      have h2 : sSubst (sLiftSub (sLiftSub (fun n => cpsSubEntry k_top (σ n))))
          (sRename (· + 2) (cpsExprWith k_top e₂)) =
          sRename (· + 2) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e₂)) := by
        rw [sSubst_sRename, sRename_sSubst]
        apply sSubst_ext; intro n; simp [sLiftSub, sRename_comp]; rfl
      rw [h1, h2]
      exact sRedStar_lam (sRedStar_app (sRedStar_rename _ (ih₁ hσ))
        (sRedStar_lam (sRedStar_appL (sRedStar_rename _ (ih₂ hσ)))))
  | fst e ih | snd e ih | inl _ e ih | inr _ e ih | abort _ e ih | ctrlC _ e ih | callcc _ _ e ih =>
      simp only [psubst, cpsExprWith, sSubst]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      rw [h1]
      exact sRedStar_lam (sRedStar_appL (sRedStar_rename _ (ih hσ)))
  | case e e₁ e₂ ih ih₁ ih₂ =>
      simp only [psubst, cpsExprWith, sSubst, hk.1]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      have hbr : ∀ t,
          sSubst (sLiftSub (sLiftSub (sLiftSub (fun n => cpsSubEntry k_top (σ n)))))
            (sRename shiftCase t) =
          sRename shiftCase (sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n))) t) := by
        intro t; rw [sSubst_sRename, sRename_sSubst]
        apply sSubst_ext; intro n
        cases n with
        | zero => rfl
        | succ k =>
            simp only [Function.comp_apply, shiftCase, sLiftSub, sRename_comp]
            apply sRename_ext; intro m; rfl
      rw [h1, hbr, hbr]
      have hlift : (fun n => cpsSubEntry k_top (liftSub σ n)) =
          sLiftSub (fun n => cpsSubEntry k_top (σ n)) :=
        funext (cpsSubEntry_liftSub hk hσ)
      have hb1 := ih₁ (valOrVarSub_liftSub hσ)
      have hb2 := ih₂ (valOrVarSub_liftSub hσ)
      rw [hlift] at hb1 hb2
      exact sRedStar_lam (sRedStar_app (sRedStar_rename _ (ih hσ))
        (sRedStar_lam (sRedStar_case (SRedStar.refl _)
          (sRedStar_appL (sRedStar_rename _ hb1))
          (sRedStar_appL (sRedStar_rename _ hb2)))))
  | topAbort _ e ih =>
      simp only [psubst, cpsExprWith, sSubst, hk.1, hk.2]
      have h1 : sSubst (sLiftSub (fun n => cpsSubEntry k_top (σ n)))
          (sRename (· + 1) (cpsExprWith k_top e)) =
          sRename (· + 1) (sSubst (fun n => cpsSubEntry k_top (σ n)) (cpsExprWith k_top e)) := by
        rw [sSubst_sRename, sRename_sSubst]; apply sSubst_ext; intro n; rfl
      rw [h1]
      exact sRedStar_lam (sRedStar_appL (sRedStar_rename _ (ih hσ)))

/-- Single-variable value substitution specialization of `cpsExprWith_psubst`. -/
theorem cpsExprWith_subst0 {k_top : SExpr} (hk : ClosedSExpr k_top)
    {v : CExpr} (hv : IsVal v) (body : CExpr) :
    SRedStar (cpsExprWith k_top (psubst (subst0 v) body))
      (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top body)) := by
  have h := cpsExprWith_psubst hk (valOrVarSub_subst0 hv) body
  have heq : (fun n => cpsSubEntry k_top (subst0 v n)) = sSubst0 (cpsValWith k_top v) := by
    funext n; cases n with
    | zero =>
        cases hv with
        | natLit _ | lam _ _ | pair _ _ | inl _ _ | inr _ _ => rfl
    | succ k => rfl
  rw [heq] at h
  exact h

/-- Translates a single evaluation frame `f` into a continuation transformer wrapping `k`. -/
def cpsFrame (k_top : SExpr) (f : EvalFrame) (k : SExpr) : SExpr :=
  match f with
  | .addL e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₂))
        (.lam (.app (sRename (· + 2) k) (.add (.var 1) (.var 0)))))
  | .addR v₁ =>
      .lam (.app (sRename (· + 1) k) (.add (sRename (· + 1) (cpsValWith k_top v₁)) (.var 0)))
  | .mulL e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₂))
        (.lam (.app (sRename (· + 2) k) (.mul (.var 1) (.var 0)))))
  | .mulR v₁ =>
      .lam (.app (sRename (· + 1) k) (.mul (sRename (· + 1) (cpsValWith k_top v₁)) (.var 0)))
  | .ifZero e₁ e₂ =>
      .lam (.ifZero (.var 0)
        (.app (sRename (· + 1) (cpsExprWith k_top e₁)) (sRename (· + 1) k))
        (.app (sRename (· + 1) (cpsExprWith k_top e₂)) (sRename (· + 1) k)))
  | .appL e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₂))
        (.lam (.app (.app (.var 1) (.var 0)) (sRename (· + 2) k))))
  | .appR v₁ =>
      .lam (.app (.app (sRename (· + 1) (cpsValWith k_top v₁)) (.var 0)) (sRename (· + 1) k))
  | .pairL e₂ =>
      .lam (.app (sRename (· + 1) (cpsExprWith k_top e₂))
        (.lam (.app (sRename (· + 2) k) (.pair (.var 1) (.var 0)))))
  | .pairR v₁ =>
      .lam (.app (sRename (· + 1) k) (.pair (sRename (· + 1) (cpsValWith k_top v₁)) (.var 0)))
  | .fst => .lam (.app (sRename (· + 1) k) (.fst (.var 0)))
  | .snd => .lam (.app (sRename (· + 1) k) (.snd (.var 0)))
  | .inl _ => .lam (.app (sRename (· + 1) k) (.inl (.var 0)))
  | .inr _ => .lam (.app (sRename (· + 1) k) (.inr (.var 0)))
  | .case e₁ e₂ =>
      .lam (.case (.var 0)
        (.app (sRename swap1 (cpsExprWith (sRename (· + 1) k_top) e₁)) (sRename (· + 2) k))
        (.app (sRename swap1 (cpsExprWith (sRename (· + 1) k_top) e₂)) (sRename (· + 2) k)))
  | .abort _ => .lam (.var 0)
  | .ctrlC _ =>
      .lam (.app (.app (.var 0)
        (.lam (.lam (.app (sRename (· + 3) k) (.var 1))))) (.lam (.var 0)))
  | .callcc _ _ =>
      .lam (.app (.app (.var 0)
        (.lam (.lam (.app (sRename (· + 3) k) (.var 1))))) (sRename (· + 1) k))

/-- Translates a full continuation stack `E` into an `STLC` continuation. -/
def cpsCtxEval (k_top : SExpr) : EvalCtx → SExpr → SExpr
  | [], k => k
  | f :: E, k => cpsFrame k_top f (cpsCtxEval k_top E k)

/-- Renaming commutes with `cpsFrame` on valid frames. -/
theorem sRename_cpsFrame (ρ : Nat → Nat) (k_top : SExpr) {f : EvalFrame}
    (hf : ValidFrame f) (k : SExpr) :
    sRename ρ (cpsFrame k_top f k) =
      cpsFrame (sRename ρ k_top) (renameFrame ρ f) (sRename ρ k) := by
  have h1 : liftRen ρ ∘ (· + 1) = (· + 1) ∘ ρ := by funext n; rfl
  have h2 : liftRen (liftRen ρ) ∘ (· + 2) = (· + 2) ∘ ρ := by funext n; rfl
  have h3 : liftRen (liftRen (liftRen ρ)) ∘ (· + 3) = (· + 3) ∘ ρ := by funext n; rfl
  have hsw : liftRen (liftRen ρ) ∘ swap1 = swap1 ∘ liftRen ρ := by
    funext n; cases n <;> rfl
  cases f with
  | addL e₂ | mulL e₂ | appL e₂ | pairL e₂ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [h1, h2, ← sRename_comp, ← sRename_comp, sRename_cpsExprWith]
  | addR v₁ | mulR v₁ | appR v₁ | pairR v₁ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [h1, ← sRename_comp, ← sRename_comp, sRename_cpsValWith _ _ hf]
  | ifZero e₁ e₂ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [h1, ← sRename_comp, ← sRename_comp, ← sRename_comp,
        sRename_cpsExprWith ρ k_top e₁, sRename_cpsExprWith ρ k_top e₂]
  | fst | snd | inl _ | inr _ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [h1, ← sRename_comp]
  | case e₁ e₂ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [hsw, h2]
      have hsub : ∀ e',
          sRename (swap1 ∘ liftRen ρ) (cpsExprWith (sRename (· + 1) k_top) e') =
          sRename swap1 (cpsExprWith (sRename (· + 1) (sRename ρ k_top)) (rename (liftRen ρ) e')) := by
        intro e'
        rw [← sRename_comp, sRename_cpsExprWith, sRename_comp, h1, ← sRename_comp]
      rw [hsub e₁, hsub e₂, ← sRename_comp, ← sRename_comp]
  | abort _ => rfl
  | ctrlC _ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [h3, ← sRename_comp]
  | callcc _ _ =>
      simp only [cpsFrame, renameFrame, sRename, sRename_comp, liftRen]
      rw [h3, h1, ← sRename_comp, ← sRename_comp]

/-- Renaming commutes with `cpsCtxEval` on valid evaluation contexts. -/
theorem sRename_cpsCtxEval (ρ : Nat → Nat) (k_top : SExpr) {E : EvalCtx}
    (hE : ValidCtx E) (k : SExpr) :
    sRename ρ (cpsCtxEval k_top E k) =
      cpsCtxEval (sRename ρ k_top) (renameCtx ρ E) (sRename ρ k) := by
  induction E with
  | nil => rfl
  | cons f E ih =>
      have hf : ValidFrame f := hE f (List.mem_cons_self ..)
      have hE' : ValidCtx E := fun g hg => hE g (List.mem_cons_of_mem f hg)
      simp only [cpsCtxEval, renameCtx, List.map_cons]
      rw [sRename_cpsFrame ρ k_top hf, ih hE']
      rfl

/-- Single-frame CPS administrative reduction: `[[plugFrame f e]] k ⟶* [[e]] (cpsFrame f k)`. -/
theorem cps_plugFrame_red (k_top : SExpr) {f : EvalFrame} (hf : ValidFrame f)
    (e : CExpr) (k : SExpr) :
    SRedStar (.app (cpsExprWith k_top (plugFrame f e)) k)
      (.app (cpsExprWith k_top e) (cpsFrame k_top f k)) := by
  cases f with
  | addL e₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]; exact SRedStar.refl _
  | addR v₁ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]
      refine (cpsExprWith_val_red k_top hf _).trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | mulL e₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]; exact SRedStar.refl _
  | mulR v₁ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]
      refine (cpsExprWith_val_red k_top hf _).trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | ifZero e₁ e₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | appL e₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]; exact SRedStar.refl _
  | appR v₁ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]
      refine (cpsExprWith_val_red k_top hf _).trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | pairL e₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]; exact SRedStar.refl _
  | pairR v₁ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      rw [h2]
      refine (cpsExprWith_val_red k_top hf _).trans (SRedStar.step (SRed.beta _ _) ?_)
      simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | fst | snd | inl _ | inr _ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | case e₁ e₂ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub, cpsFrame]
      have h2 : sRename (· + 1) (sRename (· + 1) k) = sRename (· + 2) k := by
        rw [sRename_comp]; rfl
      have hsc : ∀ t, sSubst (sLiftSub (sLiftSub (sSubst0 k))) (sRename shiftCase t) =
          sRename swap1 t := by
        intro t; rw [sSubst_sRename]
        have hfun : (sLiftSub (sLiftSub (sSubst0 k)) ∘ shiftCase) = (SExpr.var ∘ swap1) := by
          funext n; cases n <;> rfl
        rw [hfun, ← sSubst_sRename, sSubst_var]
      rw [h2, hsc, hsc]
      exact SRedStar.refl _
  | abort _ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0_shift1, sLiftSub, cpsFrame]
      exact SRedStar.refl _
  | ctrlC _ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub, cpsFrame]
      have h3 : sRename (· + 1) (sRename (· + 1) (sRename (· + 1) k)) = sRename (· + 3) k := by
        rw [sRename_comp, sRename_comp]; rfl
      rw [h3]; exact SRedStar.refl _
  | callcc _ _ =>
      refine SRedStar.step (SRed.beta _ _) ?_
      simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub, cpsFrame]
      have h3 : sRename (· + 1) (sRename (· + 1) (sRename (· + 1) k)) = sRename (· + 3) k := by
        rw [sRename_comp, sRename_comp]; rfl
      rw [h3]; exact SRedStar.refl _

/-- Multi-frame CPS decomposition lemma: `[[fill E e]] k ⟶* [[e]] (cpsCtxEval E k)`. -/
theorem cps_fill_red (k_top : SExpr) {E : EvalCtx} (hE : ValidCtx E) (e : CExpr) (k : SExpr) :
    SRedStar (.app (cpsExprWith k_top (fill E e)) k)
      (.app (cpsExprWith k_top e) (cpsCtxEval k_top E k)) := by
  induction E generalizing e with
  | nil => exact SRedStar.refl _
  | cons f E ih =>
      have hf : ValidFrame f := hE f (List.mem_cons_self ..)
      have hE' : ValidCtx E := fun g hg => hE g (List.mem_cons_of_mem f hg)
      exact (ih hE' (plugFrame f e)).trans (cps_plugFrame_red k_top hf e _)

/-- Composing two `(· + 1)` renamings on an evaluation context equals `(· + 2)`. -/
private theorem renameCtx_shift1_shift1 (E : EvalCtx) :
    renameCtx (· + 1) (renameCtx (· + 1) E) = renameCtx (· + 2) E := by
  have h12 : ((· + 1) ∘ (· + 1)) = (· + 2) := by funext n; rfl
  have hl12 : (liftRen (· + 1) ∘ liftRen (· + 1)) = liftRen (· + 2) := by
    funext n; cases n <;> rfl
  induction E with
  | nil => rfl
  | cons f E ih =>
      simp only [renameCtx, List.map_cons]
      congr 1
      cases f <;> simp [renameFrame, rename_comp, h12, hl12]

/-- **Plotkin–Griffin Classical-to-Intuitionistic Simulation (Single Step):**
For every closed top-level continuation `k_top`, every `λ_C` reduction `CStep R e₁ e₂`
(including `β_v`, `callcc`, `ctrlC`, and `topAbort`) is faithfully simulated in pure
intuitionistic `STLC`: `app (cpsExprWith k_top e₁) k_top` and `app (cpsExprWith k_top e₂) k_top`
share a common `SRedStar` reduct (`SJoin`). -/
theorem cps_simulates_cstep {R : CTy} {k_top : SExpr} (hk : ClosedSExpr k_top)
    {e₁ e₂ : CExpr} (h : CStep R e₁ e₂) :
    SJoin (.app (cpsExprWith k_top e₁) k_top) (.app (cpsExprWith k_top e₂) k_top) := by
  have hsc : ∀ (K' t : SExpr),
      sSubst (sLiftSub (sLiftSub (sSubst0 K'))) (sRename shiftCase t) = sRename swap1 t := by
    intro K' t; rw [sSubst_sRename]
    have hfun : (sLiftSub (sLiftSub (sSubst0 K')) ∘ shiftCase) = (SExpr.var ∘ swap1) := by
      funext n; cases n <;> rfl
    rw [hfun, ← sSubst_sRename, sSubst_var]
  have hsw : ∀ (u t : SExpr),
      sSubst (sLiftSub (sSubst0 u)) (sRename swap1 t) = t := by
    intro u t; rw [sSubst_sRename]
    have hfun : (sLiftSub (sSubst0 u) ∘ swap1) = SExpr.var := by
      funext n; cases n <;> rfl
    rw [hfun, sSubst_var]
  cases h with
  | @beta E A body v hE hv =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.app (.lam A body) v))) k_top)
          (.app (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top body)) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans ?_
        refine SRedStar.step (SRed.beta _ _) ?_
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        have h2 : sRename (· + 1) (sRename (· + 1) K) = sRename (· + 2) K := by
          rw [sRename_comp]; rfl
        rw [h2]
        refine (cpsExprWith_val_red k_top (IsVal.lam A body) _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, sRename, cpsValWith, hk.1]
        refine (cpsExprWith_val_red k_top hv _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1]
        exact SRedStar.single (SRed.appL (SRed.beta _ _))
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E (psubst (subst0 v) body))) k_top)
          (.app (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top body)) K) :=
        (cps_fill_red k_top hE _ k_top).trans (sRedStar_appL (cpsExprWith_subst0 hk hv body))
      exact ⟨_, hlhs, hrhs⟩
  | @add E m n hE =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.add (.natLit m) (.natLit n)))) k_top)
          (.app K (.natLit (m + n))) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        have h2 : sRename (· + 1) (sRename (· + 1) K) = sRename (· + 2) K := by
          rw [sRename_comp]; rfl
        rw [h2]
        refine (cpsExprWith_val_red k_top (IsVal.natLit m) _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, sRename, cpsValWith]
        refine (cpsExprWith_val_red k_top (IsVal.natLit n) _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith]
        exact SRedStar.single (SRed.appR (SRed.add m n))
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E (.natLit (m + n)))) k_top)
          (.app K (.natLit (m + n))) :=
        (cps_fill_red k_top hE _ k_top).trans (cpsExprWith_val_red k_top (IsVal.natLit (m + n)) K)
      exact ⟨_, hlhs, hrhs⟩
  | @mul E m n hE =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.mul (.natLit m) (.natLit n)))) k_top)
          (.app K (.natLit (m * n))) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        have h2 : sRename (· + 1) (sRename (· + 1) K) = sRename (· + 2) K := by
          rw [sRename_comp]; rfl
        rw [h2]
        refine (cpsExprWith_val_red k_top (IsVal.natLit m) _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, sRename, cpsValWith]
        refine (cpsExprWith_val_red k_top (IsVal.natLit n) _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith]
        exact SRedStar.single (SRed.appR (SRed.mul m n))
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E (.natLit (m * n)))) k_top)
          (.app K (.natLit (m * n))) :=
        (cps_fill_red k_top hE _ k_top).trans (cpsExprWith_val_red k_top (IsVal.natLit (m * n)) K)
      exact ⟨_, hlhs, hrhs⟩
  | @ifZeroZ E t₁ t₂ hE =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.ifZero (.natLit 0) t₁ t₂))) k_top)
          (.app (cpsExprWith k_top t₁) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        refine (cpsExprWith_val_red k_top (IsVal.natLit 0) _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith]
        exact SRedStar.single (SRed.ifZeroZ _ _)
      have hrhs := cps_fill_red k_top hE t₁ k_top
      exact ⟨_, hlhs, hrhs⟩
  | @ifZeroS E n t₁ t₂ hE =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.ifZero (.natLit (n + 1)) t₁ t₂))) k_top)
          (.app (cpsExprWith k_top t₂) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        refine (cpsExprWith_val_red k_top (IsVal.natLit (n + 1)) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith]
        exact SRedStar.single (SRed.ifZeroS n _ _)
      have hrhs := cps_fill_red k_top hE t₂ k_top
      exact ⟨_, hlhs, hrhs⟩
  | @fst E v₁ v₂ hE hv₁ hv₂ =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.fst (.pair v₁ v₂)))) k_top)
          (.app K (cpsValWith k_top v₁)) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub]
        refine (cpsExprWith_val_red k_top (IsVal.pair hv₁ hv₂) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith]
        exact SRedStar.single (SRed.appR (SRed.fst _ _))
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E v₁)) k_top)
          (.app K (cpsValWith k_top v₁)) :=
        (cps_fill_red k_top hE v₁ k_top).trans (cpsExprWith_val_red k_top hv₁ K)
      exact ⟨_, hlhs, hrhs⟩
  | @snd E v₁ v₂ hE hv₁ hv₂ =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.snd (.pair v₁ v₂)))) k_top)
          (.app K (cpsValWith k_top v₂)) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub]
        refine (cpsExprWith_val_red k_top (IsVal.pair hv₁ hv₂) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith]
        exact SRedStar.single (SRed.appR (SRed.snd _ _))
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E v₂)) k_top)
          (.app K (cpsValWith k_top v₂)) :=
        (cps_fill_red k_top hE v₂ k_top).trans (cpsExprWith_val_red k_top hv₂ K)
      exact ⟨_, hlhs, hrhs⟩
  | @caseInl E B v t₁ t₂ hE hv =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.case (.inl B v) t₁ t₂))) k_top)
          (.app (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top t₁)) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub, hk.1, hsc]
        have h2 : sRename (· + 1) (sRename (· + 1) K) = sRename (· + 2) K := by
          rw [sRename_comp]; rfl
        rw [h2]
        refine (cpsExprWith_val_red k_top (IsVal.inl B hv) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sLiftSub_sSubst0_shift2, cpsValWith, hsw]
        refine SRedStar.step (SRed.caseInl _ _ _) ?_
        simp only [sSubst, sSubst0_shift1]
        exact SRedStar.refl _
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E (psubst (subst0 v) t₁))) k_top)
          (.app (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top t₁)) K) :=
        (cps_fill_red k_top hE _ k_top).trans (sRedStar_appL (cpsExprWith_subst0 hk hv t₁))
      exact ⟨_, hlhs, hrhs⟩
  | @caseInr E A v t₁ t₂ hE hv =>
      let K := cpsCtxEval k_top E k_top
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.case (.inr A v) t₁ t₂))) k_top)
          (.app (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top t₂)) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub, hk.1, hsc]
        have h2 : sRename (· + 1) (sRename (· + 1) K) = sRename (· + 2) K := by
          rw [sRename_comp]; rfl
        rw [h2]
        refine (cpsExprWith_val_red k_top (IsVal.inr A hv) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sLiftSub_sSubst0_shift2, cpsValWith, hsw]
        refine SRedStar.step (SRed.caseInr _ _ _) ?_
        simp only [sSubst, sSubst0_shift1]
        exact SRedStar.refl _
      have hrhs : SRedStar (.app (cpsExprWith k_top (fill E (psubst (subst0 v) t₂))) k_top)
          (.app (sSubst (sSubst0 (cpsValWith k_top v)) (cpsExprWith k_top t₂)) K) :=
        (cps_fill_red k_top hE _ k_top).trans (sRedStar_appL (cpsExprWith_subst0 hk hv t₂))
      exact ⟨_, hlhs, hrhs⟩
  | @callcc E A B v hE hv =>
      let K := cpsCtxEval k_top E k_top
      let kcap := SExpr.lam (.lam (.app (sRename (· + 2) K) (.var 1)))
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.callcc A B v))) k_top)
          (.app (.app (cpsValWith k_top v) kcap) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub]
        have h3 : sRename (· + 1) (sRename (· + 1) (sRename (· + 1) K)) = sRename (· + 3) K := by
          rw [sRename_comp, sRename_comp]; rfl
        rw [h3]
        refine (cpsExprWith_val_red k_top hv _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub2_sSubst0_shift3, kcap]
        exact SRedStar.refl _
      have hbody : SRedStar
          (cpsExprWith k_top (.topAbort B (fill (renameCtx (· + 1) E) (.var 0))))
          (.lam (.app (sRename (· + 2) K) (.var 1))) := by
        simp only [cpsExprWith, hk.1]
        refine sRedStar_lam ?_
        have hr1 : sRename (· + 1) (cpsExprWith k_top (fill (renameCtx (· + 1) E) (.var 0))) =
            cpsExprWith k_top (fill (renameCtx (· + 2) E) (.var 1)) := by
          rw [sRename_cpsExprWith, hk.1, rename_fill, renameCtx_shift1_shift1]; rfl
        rw [hr1]
        have hE2 : ValidCtx (renameCtx (· + 2) E) := validCtx_rename (· + 2) hE
        refine (cps_fill_red k_top hE2 (.var 1) k_top).trans ?_
        have hK2 : cpsCtxEval k_top (renameCtx (· + 2) E) k_top = sRename (· + 2) K := by
          have hs := sRename_cpsCtxEval (· + 2) k_top hE k_top
          rw [hk.1] at hs
          exact hs.symm
        rw [hK2]
        refine SRedStar.step (SRed.beta _ _) ?_
        exact SRedStar.refl _
      have hrhs : SRedStar
          (.app (cpsExprWith k_top
            (fill E (.app v (.lam A (.topAbort B (fill (renameCtx (· + 1) E) (.var 0))))))) k_top)
          (.app (.app (cpsValWith k_top v) kcap) K) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        have h2 : sRename (· + 1) (sRename (· + 1) K) = sRename (· + 2) K := by
          rw [sRename_comp]; rfl
        rw [h2]
        refine (cpsExprWith_val_red k_top hv _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub, sRename]
        refine (cpsExprWith_val_red k_top (IsVal.lam A _) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, cpsValWith, hk.1, kcap]
        exact sRedStar_appL (sRedStar_appR (sRedStar_lam hbody))
      exact ⟨_, hlhs, hrhs⟩
  | @ctrlC E A v hE hv =>
      let K := cpsCtxEval k_top E k_top
      let kcap := SExpr.lam (.lam (.app (sRename (· + 2) K) (.var 1)))
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.ctrlC A v))) k_top)
          (.app (.app (cpsValWith k_top v) kcap) (.lam (.var 0))) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub]
        have h3 : sRename (· + 1) (sRename (· + 1) (sRename (· + 1) K)) = sRename (· + 3) K := by
          rw [sRename_comp, sRename_comp]; rfl
        rw [h3]
        refine (cpsExprWith_val_red k_top hv _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sLiftSub2_sSubst0_shift3, sLiftSub, kcap]
        exact SRedStar.refl _
      have hbody : SRedStar
          (cpsExprWith k_top (.topAbort .bot (fill (renameCtx (· + 1) E) (.var 0))))
          (.lam (.app (sRename (· + 2) K) (.var 1))) := by
        simp only [cpsExprWith, hk.1]
        refine sRedStar_lam ?_
        have hr1 : sRename (· + 1) (cpsExprWith k_top (fill (renameCtx (· + 1) E) (.var 0))) =
            cpsExprWith k_top (fill (renameCtx (· + 2) E) (.var 1)) := by
          rw [sRename_cpsExprWith, hk.1, rename_fill, renameCtx_shift1_shift1]; rfl
        rw [hr1]
        have hE2 : ValidCtx (renameCtx (· + 2) E) := validCtx_rename (· + 2) hE
        refine (cps_fill_red k_top hE2 (.var 1) k_top).trans ?_
        have hK2 : cpsCtxEval k_top (renameCtx (· + 2) E) k_top = sRename (· + 2) K := by
          have hs := sRename_cpsCtxEval (· + 2) k_top hE k_top
          rw [hk.1] at hs
          exact hs.symm
        rw [hK2]
        refine SRedStar.step (SRed.beta _ _) ?_
        exact SRedStar.refl _
      have hrhs : SRedStar
          (.app (cpsExprWith k_top
            (.abort R (.app v (.lam A (.topAbort .bot (fill (renameCtx (· + 1) E) (.var 0))))))) k_top)
          (.app (.app (cpsValWith k_top v) kcap) (.lam (.var 0))) := by
        refine SRedStar.step (SRed.beta _ _) ?_
        simp only [sSubst, sSubst0_shift1, sLiftSub]
        refine SRedStar.step (SRed.beta _ _) ?_
        simp only [sSubst, sSubst0, sSubst0_shift1, sLiftSub_sSubst0_shift2, sLiftSub]
        refine (cpsExprWith_val_red k_top hv _).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0_shift1, sLiftSub, sRename]
        refine (cpsExprWith_val_red k_top (IsVal.lam A _) _).trans
          (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0, sSubst0_shift1, liftRen, cpsValWith, hk.1, kcap]
        exact sRedStar_appL (sRedStar_appR (sRedStar_lam hbody))
      exact ⟨_, hlhs, hrhs⟩
  | @topAbort E B _ hE =>
      have hlhs : SRedStar (.app (cpsExprWith k_top (fill E (.topAbort B e₂))) k_top)
          (.app (cpsExprWith k_top e₂) k_top) := by
        refine (cps_fill_red k_top hE _ k_top).trans (SRedStar.step (SRed.beta _ _) ?_)
        simp only [sSubst, sSubst0_shift1]
        exact SRedStar.refl _
      exact ⟨_, hlhs, SRedStar.refl _⟩

/-- **Multi-Step Classical-to-Intuitionistic Simulation (`SConv`):**
Every multi-step `λ_C` reduction `CStepStar R e₁ e₂` is preserved as `STLC` `β`-convertibility
under the double-negation CPS translation. -/
theorem cps_simulates_cstepStar {R : CTy} {k_top : SExpr} (hk : ClosedSExpr k_top)
    {e₁ e₂ : CExpr} (h : CStepStar R e₁ e₂) :
    SConv (.app (cpsExprWith k_top e₁) k_top) (.app (cpsExprWith k_top e₂) k_top) := by
  induction h with
  | refl _ => exact SConv.refl _
  | step hs _ ih => exact SConv.trans (cps_simulates_cstep hk hs).toSConv ih

/-- Value-result corollary: if a `λ_C` program reduces to a value `v`, its CPS translation
applied to any closed continuation `k_top` is `STLC`-convertible to `k_top v*`. -/
theorem cps_simulates_to_val {R : CTy} {k_top : SExpr} (hk : ClosedSExpr k_top)
    {e v : CExpr} (h : CStepStar R e v) (hv : IsVal v) :
    SConv (.app (cpsExprWith k_top e) k_top) (.app k_top (cpsValWith k_top v)) :=
  SConv.trans (cps_simulates_cstepStar hk h) (cpsExprWith_val_red k_top hv k_top).toSConv

/-- Summary theorem uniting CPS type preservation, operational simulation, and consistency of
`λ_C` via pure intuitionistic `STLC`. -/
theorem griffin90_cps_soundness_and_consistency :
    (∀ {Γ : Ctx} {e : CExpr} {A : CTy},
      HasType Γ e A → SHasType (cpsCtx Γ) (cpsExpr e) (cpsTy A).dneg) ∧
    (∀ {R : CTy} {k_top : SExpr}, ClosedSExpr k_top →
      ∀ {e₁ e₂ : CExpr}, CStep R e₁ e₂ →
        SJoin (.app (cpsExprWith k_top e₁) k_top) (.app (cpsExprWith k_top e₂) k_top)) ∧
    (¬ ∃ e : CExpr, HasType [] e .bot) :=
  ⟨fun h => cpsExpr_type_preservation h,
   fun hk _ _ h => cps_simulates_cstep hk h,
   griffin90_lambdaC_consistent⟩

end PNP.Griffin90DoubleNegCPSCore
