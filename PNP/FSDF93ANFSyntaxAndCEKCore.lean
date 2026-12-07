/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic

/-!
# Source CBV `λ`-Calculus, Stratified A-Normal Form (`ANF`), and the ANF `CEK` Machine

This module lays the syntactic and operational foundations for our four-module formalization of
Cormac Flanagan, Amr Sabry, Bruce F. Duba, and Matthias Felleisen, *"The essence of compiling with
continuations"* (PLDI '93, pp. 237–247, June 1993, `doi:10.1145/155090.155113`).

## Main Components

1. **Source CBV `λ`-Calculus (`SrcExpr`):**
   - De Bruijn indexed call-by-value `λ`-calculus equipped with natural-number literals (`natLit`),
     binary arithmetic (`binOp` with `add`, `sub`, `mul`), zero-branching (`if0`), and `let`-binding
     (`letE`), together with total de Bruijn renaming (`rename`), shifting (`shift`), and parallel
     substitution (`subst`, `subst0`).
   - Deterministic CBV evaluation contexts (`EvalCtx`), head reductions (`SrcHeadStep`), small-step
     reduction (`SrcStep`, `SrcStepStar`, `srcStep_det`), big-step value evaluation (`SrcEval`,
     `SrcEvalNat`), and the exact small-step / big-step equivalence (`srcEval_iff_srcStepStar`).
   - Environment-based closure big-step semantics (`SrcClos`, `SrcEnvEval`) proved equivalent to
     substitution-based `SrcEval` on closed terms (`srcEvalNat_iff_srcEnvEval`).
2. **Stratified A-Normal Form Grammar (`ANFVal`, `ANFComp`, `ANFExpr`):**
   - Three-level stratified syntax separating atomic values (`var`, `nat`, `lam`), simple
     computations (`val`, `app`, `binOp`), and ANF control expressions (`ret`, `letC`, `if0`,
     `tailApp`), ensuring every argument of `app`, `binOp`, and `if0` is syntactically atomic.
   - Structural embedding back into source syntax (`anfValToSrc`, `anfCompToSrc`, `anfToSrc`) and
     de Bruijn renaming/shifting/value-substitution (`anfRename`, `anfShift`, `anfSubst`,
     `anfSubst0`) with full composition laws.
3. **ANF `CEK` Abstract Machine (`CEKVal`, `CEKFrame`, `CEKState`, `cekStep`, `ANFEval`):**
   - Deterministic environment-and-continuation-stack abstract machine matching Flanagan et al.
     (1993), with executable fuel-bounded runner (`cekRun`, `cekEvalFuel`), determinism
     (`cekStep_det`, `anfEval_unique`), tail-call constant-stack step invariance
     (`cekStep_tailApp_stack_eq`), and a lockstep value-substitution bisimulation (`CEKValSim`,
     `CEKStateSim`, `cekStateSim_reachesIn_iff`) that unifies de Bruijn weakening/renaming, copy
     propagation, dead-binding elimination, and constant folding.

## Prior Art

A-Normal Form and the ANF `CEK` machine were introduced by Flanagan, Sabry, Duba, and Felleisen
(PLDI '93, `doi:10.1145/155090.155113`), building on Sabry and Felleisen (1993). Subsequent
compiler intermediate representations and analyses include Kennedy (ICFP '07, *Compiling with
Continuations, Continued*) and Maurer, Downen, Ariola, and Peyton Jones (PLDI '17, *Compiling
without Continuations*). Prior mechanized ANF developments exist in Coq/Rocq (including CertiCoq),
Isabelle/HOL, and Lean.
-/

set_option autoImplicit false

namespace PNP.FSDF93ANFSyntaxAndCEKCore

/-! ## Section 1: Binary Arithmetic Primitives -/

/-- Binary natural-number arithmetic primitives supported in both source and ANF languages. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Evaluates a `BinOp` on two natural numbers (`sub` uses truncated natural-number subtraction). -/
def BinOp.eval : BinOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-! ## Section 2: De Bruijn Renaming & Shifting Utilities -/

/-- Lifts a variable renaming `ρ : Nat → Nat` under one binder (`0 ↦ 0`, `i + 1 ↦ ρ i + 1`). -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Iterates `liftRen` `k` times, leaving indices `< k` fixed and shifting `k + i ↦ k + ρ i`. -/
def liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | k + 1, ρ => liftRen (liftRenN k ρ)

/-- Shift renaming adding `d` to every variable index `≥ c`. -/
def shiftRen (d c : Nat) : Nat → Nat :=
  fun i => if i < c then i else i + d

/-- Lifting the identity renaming yields the identity renaming. -/
@[simp] theorem liftRen_id (i : Nat) : liftRen id i = id i := by
  cases i <;> rfl

/-- Lifting commutes with function composition. -/
theorem liftRen_comp (ρ₂ ρ₁ : Nat → Nat) (i : Nat) :
    liftRen ρ₂ (liftRen ρ₁ i) = liftRen (ρ₂ ∘ ρ₁) i := by
  cases i <;> rfl

/-- Zero shift is the identity renaming. -/
@[simp] theorem shiftRen_zero (c i : Nat) : shiftRen 0 c i = id i := by
  simp [shiftRen]

/-- Lifting `shiftRen d c` under a binder yields `shiftRen d (c + 1)`. -/
@[simp] theorem liftRen_shiftRen (d c i : Nat) :
    liftRen (shiftRen d c) i = shiftRen d (c + 1) i := by
  cases i with
  | zero => simp [liftRen, shiftRen]
  | succ k =>
      simp only [liftRen, shiftRen]
      by_cases h : k < c
      · have h' : k + 1 < c + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ (k + 1 < c + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp [h, h']
        omega

/-- `shiftRen d 0` simply adds `d`. -/
@[simp] theorem shiftRen_zero_cutoff (d i : Nat) : shiftRen d 0 i = i + d := by
  simp [shiftRen]

/-! ## Section 3: Source CBV `λ`-Calculus Syntax & Substitution -/

/-- Source call-by-value `λ`-calculus with natural-number literals, binary arithmetic, `if0`, and
`let`-bindings using de Bruijn indices. -/
inductive SrcExpr where
  | var (idx : Nat)
  | natLit (n : Nat)
  | lam (body : SrcExpr)
  | app (fn arg : SrcExpr)
  | binOp (op : BinOp) (lhs rhs : SrcExpr)
  | if0 (cond eZero eNonZero : SrcExpr)
  | letE (rhs body : SrcExpr)
  deriving DecidableEq, Repr

/-- Shorthand for source addition (`SrcExpr.binOp .add`). -/
abbrev SrcExpr.add (e₁ e₂ : SrcExpr) : SrcExpr := .binOp .add e₁ e₂

/-- Shorthand for source truncated subtraction (`SrcExpr.binOp .sub`). -/
abbrev SrcExpr.sub (e₁ e₂ : SrcExpr) : SrcExpr := .binOp .sub e₁ e₂

/-- Shorthand for source multiplication (`SrcExpr.binOp .mul`). -/
abbrev SrcExpr.mul (e₁ e₂ : SrcExpr) : SrcExpr := .binOp .mul e₁ e₂

/-- Syntactic value predicate for the CBV source language (`var`, `natLit`, `lam`). -/
inductive IsSrcVal : SrcExpr → Prop where
  | var (i : Nat) : IsSrcVal (.var i)
  | natLit (n : Nat) : IsSrcVal (.natLit n)
  | lam (body : SrcExpr) : IsSrcVal (.lam body)

/-- Boolean decision procedure for `IsSrcVal`. -/
def isSrcVal : SrcExpr → Bool
  | .var _ => true
  | .natLit _ => true
  | .lam _ => true
  | _ => false

/-- `isSrcVal e = true` holds if and only if `IsSrcVal e`. -/
theorem isSrcVal_iff (e : SrcExpr) : isSrcVal e = true ↔ IsSrcVal e := by
  cases e with
  | var _ => exact ⟨fun _ => .var _, fun _ => rfl⟩
  | natLit _ => exact ⟨fun _ => .natLit _, fun _ => rfl⟩
  | lam _ => exact ⟨fun _ => .lam _, fun _ => rfl⟩
  | app _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | binOp _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | if0 _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | letE _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-- Atomic source value predicate (`var` or `natLit`, excluding `lam`). -/
inductive IsSrcAtom : SrcExpr → Prop where
  | var (i : Nat) : IsSrcAtom (.var i)
  | natLit (n : Nat) : IsSrcAtom (.natLit n)

/-- Every atomic source expression is a source value. -/
theorem IsSrcAtom.toVal {e : SrcExpr} (h : IsSrcAtom e) : IsSrcVal e := by
  cases h with
  | var i => exact .var i
  | natLit n => exact .natLit n

/-- Structural AST size of a source expression (strictly positive on every term). -/
def srcSize : SrcExpr → Nat
  | .var _ => 1
  | .natLit _ => 1
  | .lam b => srcSize b + 1
  | .app e₁ e₂ => srcSize e₁ + srcSize e₂ + 1
  | .binOp _ e₁ e₂ => srcSize e₁ + srcSize e₂ + 1
  | .if0 c e₁ e₂ => srcSize c + srcSize e₁ + srcSize e₂ + 1
  | .letE r b => srcSize r + srcSize b + 1

/-- Every source expression has size at least `1`. -/
theorem srcSize_pos (e : SrcExpr) : 1 ≤ srcSize e := by
  cases e <;> simp only [srcSize] <;> omega

/-- Applies a de Bruijn renaming `ρ` to a source expression. -/
def SrcExpr.rename (ρ : Nat → Nat) : SrcExpr → SrcExpr
  | .var i => .var (ρ i)
  | .natLit n => .natLit n
  | .lam b => .lam (b.rename (liftRen ρ))
  | .app e₁ e₂ => .app (e₁.rename ρ) (e₂.rename ρ)
  | .binOp op e₁ e₂ => .binOp op (e₁.rename ρ) (e₂.rename ρ)
  | .if0 c e₁ e₂ => .if0 (c.rename ρ) (e₁.rename ρ) (e₂.rename ρ)
  | .letE r b => .letE (r.rename ρ) (b.rename (liftRen ρ))

/-- Shifts all free de Bruijn indices `≥ c` in `e` upward by `d`. -/
def SrcExpr.shift (d c : Nat) (e : SrcExpr) : SrcExpr :=
  e.rename (shiftRen d c)

/-- Extensionality for `SrcExpr.rename`. -/
theorem SrcExpr.rename_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) (e : SrcExpr) :
    e.rename ρ₁ = e.rename ρ₂ := by
  induction e generalizing ρ₁ ρ₂ with
  | var i => simp [SrcExpr.rename, h]
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.rename]
      congr 1
      apply ih
      intro i; cases i <;> simp [liftRen, h]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁ h, ih₂ h]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁ h, ih₂ h]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, ihc h, ih₁ h, ih₂ h]
  | letE r b ihr ihb =>
      simp only [SrcExpr.rename]
      congr 1
      · exact ihr h
      · apply ihb
        intro i; cases i <;> simp [liftRen, h]

/-- Renaming by `id` leaves any source expression unchanged. -/
@[simp] theorem SrcExpr.rename_id (e : SrcExpr) : e.rename id = e := by
  induction e with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.rename]
      rw [b.rename_congr liftRen_id, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.rename, ihr]
      rw [b.rename_congr liftRen_id, ihb]

/-- Composing two source renamings equals renaming by their composition. -/
theorem SrcExpr.rename_comp (ρ₂ ρ₁ : Nat → Nat) (e : SrcExpr) :
    (e.rename ρ₁).rename ρ₂ = e.rename (ρ₂ ∘ ρ₁) := by
  induction e generalizing ρ₁ ρ₂ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.rename, ih]
      congr 1
      exact b.rename_congr (liftRen_comp ρ₂ ρ₁)
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.rename, ihr, ihb]
      congr 1
      exact b.rename_congr (liftRen_comp ρ₂ ρ₁)

/-- Shifting by `0` leaves a source expression unchanged. -/
@[simp] theorem SrcExpr.shift_zero (c : Nat) (e : SrcExpr) : e.shift 0 c = e := by
  simp only [SrcExpr.shift]
  rw [e.rename_congr (shiftRen_zero c)]
  exact e.rename_id

/-- Renaming preserves source AST size exactly. -/
@[simp] theorem srcSize_rename (ρ : Nat → Nat) (e : SrcExpr) : srcSize (e.rename ρ) = srcSize e := by
  induction e generalizing ρ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih => simp [SrcExpr.rename, srcSize, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, srcSize, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, srcSize, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, srcSize, ihc, ih₁, ih₂]
  | letE r b ihr ihb => simp [SrcExpr.rename, srcSize, ihr, ihb]

/-- Shifting preserves source AST size exactly. -/
@[simp] theorem srcSize_shift (d c : Nat) (e : SrcExpr) : srcSize (e.shift d c) = srcSize e :=
  srcSize_rename _ e

/-- Renaming preserves `IsSrcVal`. -/
theorem IsSrcVal.rename {e : SrcExpr} (ρ : Nat → Nat) (h : IsSrcVal e) : IsSrcVal (e.rename ρ) := by
  cases h with
  | var i => exact .var (ρ i)
  | natLit n => exact .natLit n
  | lam b => exact .lam (b.rename (liftRen ρ))

/-- Shifting preserves `IsSrcVal`. -/
theorem IsSrcVal.shift {e : SrcExpr} (d c : Nat) (h : IsSrcVal e) : IsSrcVal (e.shift d c) :=
  h.rename _

/-- Lifts a parallel source substitution `σ : Nat → SrcExpr` under one binder. -/
def liftSrcSubst (σ : Nat → SrcExpr) : Nat → SrcExpr
  | 0 => .var 0
  | i + 1 => (σ i).shift 1 0

/-- Applies a parallel substitution `σ : Nat → SrcExpr` to a source expression. -/
def SrcExpr.subst (σ : Nat → SrcExpr) : SrcExpr → SrcExpr
  | .var i => σ i
  | .natLit n => .natLit n
  | .lam b => .lam (b.subst (liftSrcSubst σ))
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .binOp op e₁ e₂ => .binOp op (e₁.subst σ) (e₂.subst σ)
  | .if0 c e₁ e₂ => .if0 (c.subst σ) (e₁.subst σ) (e₂.subst σ)
  | .letE r b => .letE (r.subst σ) (b.subst (liftSrcSubst σ))

/-- Single-variable substitution environment replacing de Bruijn index `0` with `s` and decrementing
all higher indices. -/
def subst0Env (s : SrcExpr) : Nat → SrcExpr
  | 0 => s
  | i + 1 => .var i

/-- Substitutes `s` for de Bruijn index `0` in `e`, lowering all higher indices by `1`. -/
def SrcExpr.subst0 (e s : SrcExpr) : SrcExpr :=
  e.subst (subst0Env s)

/-- Extensionality for `SrcExpr.subst`. -/
theorem SrcExpr.subst_congr {σ₁ σ₂ : Nat → SrcExpr} (h : ∀ i, σ₁ i = σ₂ i) (e : SrcExpr) :
    e.subst σ₁ = e.subst σ₂ := by
  induction e generalizing σ₁ σ₂ with
  | var i => exact h i
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.subst]
      congr 1
      apply ih
      intro i; cases i <;> simp [liftSrcSubst, h]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁ h, ih₂ h]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁ h, ih₂ h]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.subst, ihc h, ih₁ h, ih₂ h]
  | letE r b ihr ihb =>
      simp only [SrcExpr.subst]
      congr 1
      · exact ihr h
      · apply ihb
        intro i; cases i <;> simp [liftSrcSubst, h]

/-- Lifting the identity substitution `SrcExpr.var` yields `SrcExpr.var`. -/
@[simp] theorem liftSrcSubst_var (i : Nat) : liftSrcSubst SrcExpr.var i = .var i := by
  cases i with
  | zero => rfl
  | succ k => simp [liftSrcSubst, SrcExpr.shift, SrcExpr.rename, shiftRen]

/-- Substituting variables by themselves is the identity. -/
@[simp] theorem SrcExpr.subst_var (e : SrcExpr) : e.subst SrcExpr.var = e := by
  induction e with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.subst]
      rw [b.subst_congr liftSrcSubst_var, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.subst, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.subst, ihr]
      rw [b.subst_congr liftSrcSubst_var, ihb]

/-- Renaming a source expression equals substituting via `SrcExpr.var ∘ ρ`. -/
theorem SrcExpr.rename_eq_subst (ρ : Nat → Nat) (e : SrcExpr) :
    e.rename ρ = e.subst (fun i => .var (ρ i)) := by
  induction e generalizing ρ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.rename, SrcExpr.subst, ih]
      congr 1
      apply b.subst_congr
      intro i; cases i <;> simp [liftRen, liftSrcSubst, SrcExpr.shift, SrcExpr.rename, shiftRen]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, SrcExpr.subst, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, SrcExpr.subst, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, SrcExpr.subst, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.rename, SrcExpr.subst, ihr, ihb]
      congr 1
      apply b.subst_congr
      intro i; cases i <;> simp [liftRen, liftSrcSubst, SrcExpr.shift, SrcExpr.rename, shiftRen]

/-- Substitution after renaming simplifies to substituting along `σ ∘ ρ`. -/
theorem SrcExpr.subst_rename (σ : Nat → SrcExpr) (ρ : Nat → Nat) (e : SrcExpr) :
    (e.rename ρ).subst σ = e.subst (σ ∘ ρ) := by
  induction e generalizing σ ρ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.rename, SrcExpr.subst, ih]
      congr 1
      apply b.subst_congr
      intro i; cases i <;> rfl
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, SrcExpr.subst, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, SrcExpr.subst, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, SrcExpr.subst, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.rename, SrcExpr.subst, ihr, ihb]
      congr 1
      apply b.subst_congr
      intro i; cases i <;> rfl

/-- Renaming after substitution commutes by renaming the substituted terms. -/
theorem SrcExpr.rename_subst (ρ : Nat → Nat) (σ : Nat → SrcExpr) (e : SrcExpr) :
    (e.subst σ).rename ρ = e.subst (fun i => (σ i).rename ρ) := by
  induction e generalizing ρ σ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.subst, SrcExpr.rename, ih]
      congr 1
      apply b.subst_congr
      intro i
      cases i with
      | zero => rfl
      | succ k =>
          simp only [liftSrcSubst, SrcExpr.shift, SrcExpr.rename_comp]
          apply (σ k).rename_congr
          intro j; simp [Function.comp, shiftRen, liftRen]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, SrcExpr.rename, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, SrcExpr.rename, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.subst, SrcExpr.rename, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.subst, SrcExpr.rename, ihr, ihb]
      congr 1
      apply b.subst_congr
      intro i
      cases i with
      | zero => rfl
      | succ k =>
          simp only [liftSrcSubst, SrcExpr.shift, SrcExpr.rename_comp]
          apply (σ k).rename_congr
          intro j; simp [Function.comp, shiftRen, liftRen]

/-- Composition of two parallel source substitutions. -/
theorem SrcExpr.subst_comp (σ₂ σ₁ : Nat → SrcExpr) (e : SrcExpr) :
    (e.subst σ₁).subst σ₂ = e.subst (fun i => (σ₁ i).subst σ₂) := by
  induction e generalizing σ₁ σ₂ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.subst, ih]
      congr 1
      apply b.subst_congr
      intro i
      cases i with
      | zero => rfl
      | succ k =>
          simp only [liftSrcSubst, SrcExpr.shift, SrcExpr.subst_rename, SrcExpr.rename_subst]
          apply (σ₁ k).subst_congr
          intro j; rfl
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁, ih₂]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁, ih₂]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.subst, ihc, ih₁, ih₂]
  | letE r b ihr ihb =>
      simp only [SrcExpr.subst, ihr, ihb]
      congr 1
      apply b.subst_congr
      intro i
      cases i with
      | zero => rfl
      | succ k =>
          simp only [liftSrcSubst, SrcExpr.shift, SrcExpr.subst_rename, SrcExpr.rename_subst]
          apply (σ₁ k).subst_congr
          intro j; rfl

/-- Substituting for index `0` after shifting upward by `1` cancels out. -/
@[simp] theorem SrcExpr.subst0_shift1 (s e : SrcExpr) : (e.shift 1 0).subst0 s = e := by
  simp only [SrcExpr.subst0, SrcExpr.shift, SrcExpr.subst_rename]
  have h : subst0Env s ∘ shiftRen 1 0 = SrcExpr.var := by
    funext i; simp [Function.comp, shiftRen, subst0Env]
  rw [h, SrcExpr.subst_var]

/-- Substituting under a lifted binder commutes with `shift 1 1` and cancels index `1`. -/
theorem SrcExpr.subst_lift_shift11 (s e : SrcExpr) :
    (e.shift 1 1).subst (liftSrcSubst (subst0Env s)) = e := by
  simp only [SrcExpr.shift, SrcExpr.subst_rename]
  have h : liftSrcSubst (subst0Env s) ∘ shiftRen 1 1 = SrcExpr.var := by
    funext i
    cases i with
    | zero => rfl
    | succ k =>
        simp [Function.comp, shiftRen, liftSrcSubst, subst0Env, SrcExpr.shift, SrcExpr.rename]
  rw [h, SrcExpr.subst_var]

/-- Parallel substitution with a value-producing map preserves `IsSrcVal`. -/
theorem IsSrcVal.subst {σ : Nat → SrcExpr} (hσ : ∀ i, IsSrcVal (σ i))
    {e : SrcExpr} (h : IsSrcVal e) : IsSrcVal (e.subst σ) := by
  cases h with
  | var i => exact hσ i
  | natLit n => exact .natLit n
  | lam b => exact .lam (b.subst (liftSrcSubst σ))

/-! ## Section 4: CBV Evaluation Contexts, Small-Step, Big-Step, and Closure Semantics -/

/-- Left-to-right call-by-value evaluation contexts for `SrcExpr`. -/
inductive EvalCtx where
  | hole
  | appL (E : EvalCtx) (arg : SrcExpr)
  | appR (fn : SrcExpr) (hVal : IsSrcVal fn) (E : EvalCtx)
  | binOpL (op : BinOp) (E : EvalCtx) (rhs : SrcExpr)
  | binOpR (op : BinOp) (lhs : SrcExpr) (hVal : IsSrcVal lhs) (E : EvalCtx)
  | if0C (E : EvalCtx) (eZero eNonZero : SrcExpr)
  | letC (E : EvalCtx) (body : SrcExpr)

/-- Plugs an expression into the hole of a CBV evaluation context. -/
def EvalCtx.plug : EvalCtx → SrcExpr → SrcExpr
  | .hole, e => e
  | .appL E arg, e => .app (E.plug e) arg
  | .appR fn _ E, e => .app fn (E.plug e)
  | .binOpL op E rhs, e => .binOp op (E.plug e) rhs
  | .binOpR op lhs _ E, e => .binOp op lhs (E.plug e)
  | .if0C E e₁ e₂, e => .if0 (E.plug e) e₁ e₂
  | .letC E body, e => .letE (E.plug e) body

/-- Composes two evaluation contexts `E₁[E₂[·]]`. -/
def EvalCtx.comp : EvalCtx → EvalCtx → EvalCtx
  | .hole, E₂ => E₂
  | .appL E₁ arg, E₂ => .appL (E₁.comp E₂) arg
  | .appR fn hv E₁, E₂ => .appR fn hv (E₁.comp E₂)
  | .binOpL op E₁ rhs, E₂ => .binOpL op (E₁.comp E₂) rhs
  | .binOpR op lhs hv E₁, E₂ => .binOpR op lhs hv (E₁.comp E₂)
  | .if0C E₁ e₁ e₂, E₂ => .if0C (E₁.comp E₂) e₁ e₂
  | .letC E₁ body, E₂ => .letC (E₁.comp E₂) body

/-- Context composition corresponds to nested plugging. -/
@[simp] theorem EvalCtx.plug_comp (E₁ E₂ : EvalCtx) (e : SrcExpr) :
    (E₁.comp E₂).plug e = E₁.plug (E₂.plug e) := by
  induction E₁ with
  | hole => rfl
  | appL E arg ih => simp [EvalCtx.comp, EvalCtx.plug, ih]
  | appR fn hv E ih => simp [EvalCtx.comp, EvalCtx.plug, ih]
  | binOpL op E rhs ih => simp [EvalCtx.comp, EvalCtx.plug, ih]
  | binOpR op lhs hv E ih => simp [EvalCtx.comp, EvalCtx.plug, ih]
  | if0C E e₁ e₂ ih => simp [EvalCtx.comp, EvalCtx.plug, ih]
  | letC E body ih => simp [EvalCtx.comp, EvalCtx.plug, ih]

/-- CBV head reduction rules (redex contractions at the root). -/
inductive SrcHeadStep : SrcExpr → SrcExpr → Prop where
  | betaV (body v : SrcExpr) (hv : IsSrcVal v) :
      SrcHeadStep (.app (.lam body) v) (body.subst0 v)
  | binOp (op : BinOp) (n₁ n₂ : Nat) :
      SrcHeadStep (.binOp op (.natLit n₁) (.natLit n₂)) (.natLit (op.eval n₁ n₂))
  | if0Zero (e₁ e₂ : SrcExpr) :
      SrcHeadStep (.if0 (.natLit 0) e₁ e₂) e₁
  | if0Succ (n : Nat) (e₁ e₂ : SrcExpr) :
      SrcHeadStep (.if0 (.natLit (n + 1)) e₁ e₂) e₂
  | letV (v body : SrcExpr) (hv : IsSrcVal v) :
      SrcHeadStep (.letE v body) (body.subst0 v)

/-- A head redex is never a syntactic value. -/
theorem srcHeadStep_not_val {r r' : SrcExpr} (h : SrcHeadStep r r') : ¬ IsSrcVal r := by
  cases h <;> intro hv <;> cases hv

/-- Head reduction is deterministic. -/
theorem srcHeadStep_det {r r₁ r₂ : SrcExpr} (h₁ : SrcHeadStep r r₁) (h₂ : SrcHeadStep r r₂) :
    r₁ = r₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- If `E.plug r` is a value, then `E` must be `.hole` and `r` is a value. -/
theorem evalCtx_plug_val {E : EvalCtx} {r : SrcExpr} (hv : IsSrcVal (E.plug r)) :
    E = .hole ∧ IsSrcVal r := by
  cases E with
  | hole => exact ⟨rfl, hv⟩
  | appL _ _ => cases hv
  | appR _ _ _ => cases hv
  | binOpL _ _ _ => cases hv
  | binOpR _ _ _ _ => cases hv
  | if0C _ _ _ => cases hv
  | letC _ _ => cases hv

/-- Small-step CBV reduction: contracting a head redex inside an evaluation context. -/
inductive SrcStep : SrcExpr → SrcExpr → Prop where
  | ctx (E : EvalCtx) {r r' : SrcExpr} (h : SrcHeadStep r r') :
      SrcStep (E.plug r) (E.plug r')

/-- No value can take a small step. -/
theorem srcStep_not_val {e e' : SrcExpr} (hs : SrcStep e e') : ¬ IsSrcVal e := by
  rcases hs with ⟨E, h⟩
  intro hv
  obtain ⟨_, hr⟩ := evalCtx_plug_val hv
  exact srcHeadStep_not_val h hr

/-- Unique decomposition of a term into an evaluation context and a head redex. -/
theorem evalCtx_unique_decomp {E₁ E₂ : EvalCtx} {r₁ r₁' r₂ r₂' : SrcExpr}
    (h₁ : SrcHeadStep r₁ r₁') (h₂ : SrcHeadStep r₂ r₂')
    (heq : E₁.plug r₁ = E₂.plug r₂) :
    E₁ = E₂ ∧ r₁ = r₂ := by
  induction E₁ generalizing E₂ with
  | hole =>
      cases E₂ with
      | hole => exact ⟨rfl, heq⟩
      | appL E₂' arg =>
          cases h₁ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          injection heq with hL _
          have hval : IsSrcVal (E₂'.plug r₂) := hL ▸ IsSrcVal.lam _
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
      | appR fn hv₂ E₂' =>
          cases h₁ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          rename_i hv
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hv).2)
      | binOpL op E₂' rhs =>
          cases h₁ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          injection heq with _ hL _
          have hval : IsSrcVal (E₂'.plug r₂) := hL ▸ IsSrcVal.natLit _
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
      | binOpR op lhs hv₂ E₂' =>
          cases h₁ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          injection heq with _ _ hR
          have hval : IsSrcVal (E₂'.plug r₂) := hR ▸ IsSrcVal.natLit _
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
      | if0C E₂' e₁ e₂ =>
          cases h₁ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          · injection heq with hC _ _
            have hval : IsSrcVal (E₂'.plug r₂) := hC ▸ IsSrcVal.natLit 0
            exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
          · injection heq with hC _ _
            have hval : IsSrcVal (E₂'.plug r₂) := hC ▸ IsSrcVal.natLit (_ + 1)
            exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
      | letC E₂' body =>
          cases h₁ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          rename_i hv
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hv).2)
  | appL E₁' arg ih =>
      cases E₂ with
      | hole =>
          cases h₂ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          injection heq with hL _
          have hval : IsSrcVal (E₁'.plug r₁) := hL.symm ▸ IsSrcVal.lam _
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
      | appL E₂' arg₂ =>
          simp only [EvalCtx.plug, SrcExpr.app.injEq] at heq
          rcases heq with ⟨hL, rfl⟩
          obtain ⟨rfl, hr⟩ := ih hL
          exact ⟨rfl, hr⟩
      | appR fn hv₂ E₂' =>
          simp only [EvalCtx.plug, SrcExpr.app.injEq] at heq
          have hval : IsSrcVal (E₁'.plug r₁) := heq.1.symm ▸ hv₂
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
      | binOpL _ _ _ => cases heq
      | binOpR _ _ _ _ => cases heq
      | if0C _ _ _ => cases heq
      | letC _ _ => cases heq
  | appR fn hv₁ E₁' ih =>
      cases E₂ with
      | hole =>
          cases h₂ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          rename_i hv
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hv).2)
      | appL E₂' arg₂ =>
          simp only [EvalCtx.plug, SrcExpr.app.injEq] at heq
          have hval : IsSrcVal (E₂'.plug r₂) := heq.1 ▸ hv₁
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
      | appR fn₂ hv₂ E₂' =>
          simp only [EvalCtx.plug, SrcExpr.app.injEq] at heq
          rcases heq with ⟨rfl, hR⟩
          obtain ⟨rfl, hr⟩ := ih hR
          exact ⟨rfl, hr⟩
      | binOpL _ _ _ => cases heq
      | binOpR _ _ _ _ => cases heq
      | if0C _ _ _ => cases heq
      | letC _ _ => cases heq
  | binOpL op E₁' rhs ih =>
      cases E₂ with
      | hole =>
          cases h₂ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          injection heq with _ hL _
          have hval : IsSrcVal (E₁'.plug r₁) := hL.symm ▸ IsSrcVal.natLit _
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
      | binOpL op₂ E₂' rhs₂ =>
          simp only [EvalCtx.plug, SrcExpr.binOp.injEq] at heq
          rcases heq with ⟨rfl, hL, rfl⟩
          obtain ⟨rfl, hr⟩ := ih hL
          exact ⟨rfl, hr⟩
      | binOpR op₂ lhs₂ hv₂ E₂' =>
          simp only [EvalCtx.plug, SrcExpr.binOp.injEq] at heq
          have hval : IsSrcVal (E₁'.plug r₁) := heq.2.1.symm ▸ hv₂
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
      | appL _ _ => cases heq
      | appR _ _ _ => cases heq
      | if0C _ _ _ => cases heq
      | letC _ _ => cases heq
  | binOpR op lhs hv₁ E₁' ih =>
      cases E₂ with
      | hole =>
          cases h₂ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          injection heq with _ _ hR
          have hval : IsSrcVal (E₁'.plug r₁) := hR.symm ▸ IsSrcVal.natLit _
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
      | binOpL op₂ E₂' rhs₂ =>
          simp only [EvalCtx.plug, SrcExpr.binOp.injEq] at heq
          have hval : IsSrcVal (E₂'.plug r₂) := heq.2.1 ▸ hv₁
          exact False.elim (srcHeadStep_not_val h₂ (evalCtx_plug_val hval).2)
      | binOpR op₂ lhs₂ hv₂ E₂' =>
          simp only [EvalCtx.plug, SrcExpr.binOp.injEq] at heq
          rcases heq with ⟨rfl, rfl, hR⟩
          obtain ⟨rfl, hr⟩ := ih hR
          exact ⟨rfl, hr⟩
      | appL _ _ => cases heq
      | appR _ _ _ => cases heq
      | if0C _ _ _ => cases heq
      | letC _ _ => cases heq
  | if0C E₁' e₁ e₂ ih =>
      cases E₂ with
      | hole =>
          cases h₂ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          · injection heq with hC _ _
            have hval : IsSrcVal (E₁'.plug r₁) := hC.symm ▸ IsSrcVal.natLit 0
            exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
          · injection heq with hC _ _
            have hval : IsSrcVal (E₁'.plug r₁) := hC.symm ▸ IsSrcVal.natLit (_ + 1)
            exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hval).2)
      | if0C E₂' e₁' e₂' =>
          simp only [EvalCtx.plug, SrcExpr.if0.injEq] at heq
          rcases heq with ⟨hC, rfl, rfl⟩
          obtain ⟨rfl, hr⟩ := ih hC
          exact ⟨rfl, hr⟩
      | appL _ _ => cases heq
      | appR _ _ _ => cases heq
      | binOpL _ _ _ => cases heq
      | binOpR _ _ _ _ => cases heq
      | letC _ _ => cases heq
  | letC E₁' body ih =>
      cases E₂ with
      | hole =>
          cases h₂ <;> simp only [EvalCtx.plug] at heq <;> try cases heq
          rename_i hv
          exact False.elim (srcHeadStep_not_val h₁ (evalCtx_plug_val hv).2)
      | letC E₂' body₂ =>
          simp only [EvalCtx.plug, SrcExpr.letE.injEq] at heq
          rcases heq with ⟨hR, rfl⟩
          obtain ⟨rfl, hr⟩ := ih hR
          exact ⟨rfl, hr⟩
      | appL _ _ => cases heq
      | appR _ _ _ => cases heq
      | binOpL _ _ _ => cases heq
      | binOpR _ _ _ _ => cases heq
      | if0C _ _ _ => cases heq

/-- Small-step CBV reduction `SrcStep` is deterministic. -/
theorem srcStep_det {e e₁ e₂ : SrcExpr} (h₁ : SrcStep e e₁) (h₂ : SrcStep e e₂) : e₁ = e₂ := by
  rcases h₁ with ⟨E₁, hr₁⟩
  generalize hEq : E₁.plug _ = e₀ at h₂
  cases h₂ with
  | ctx E₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := evalCtx_unique_decomp hr₁ hr₂ hEq
      rw [srcHeadStep_det hr₁ hr₂]

/-- Reflexive-transitive closure of `SrcStep`. -/
inductive SrcStepStar : SrcExpr → SrcExpr → Prop where
  | refl (e : SrcExpr) : SrcStepStar e e
  | step {e₁ e₂ e₃ : SrcExpr} (h : SrcStep e₁ e₂) (hs : SrcStepStar e₂ e₃) : SrcStepStar e₁ e₃

/-- Transitivity of `SrcStepStar`. -/
theorem SrcStepStar.trans {e₁ e₂ e₃ : SrcExpr} (h₁ : SrcStepStar e₁ e₂) (h₂ : SrcStepStar e₂ e₃) :
    SrcStepStar e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- Congruence of `SrcStep` under any CBV evaluation context. -/
theorem SrcStep.inCtx (E : EvalCtx) {e₁ e₂ : SrcExpr} (h : SrcStep e₁ e₂) :
    SrcStep (E.plug e₁) (E.plug e₂) := by
  rcases h with ⟨E', hr⟩
  rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
  exact .ctx (E.comp E') hr

/-- Congruence of `SrcStepStar` under any CBV evaluation context. -/
theorem SrcStepStar.inCtx (E : EvalCtx) {e₁ e₂ : SrcExpr} (h : SrcStepStar e₁ e₂) :
    SrcStepStar (E.plug e₁) (E.plug e₂) := by
  induction h with
  | refl e => exact .refl (E.plug e)
  | step hs _ ih => exact .step (hs.inCtx E) ih

/-- Values are unique normal forms under `SrcStepStar`. -/
theorem srcStepStar_val_unique {e v₁ v₂ : SrcExpr}
    (h₁ : SrcStepStar e v₁) (hv₁ : IsSrcVal v₁)
    (h₂ : SrcStepStar e v₂) (hv₂ : IsSrcVal v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | refl _ =>
      cases h₂ with
      | refl _ => rfl
      | step hs _ => exact False.elim (srcStep_not_val hs hv₁)
  | step hs₁ _ ih =>
      cases h₂ with
      | refl _ => exact False.elim (srcStep_not_val hs₁ hv₂)
      | step hs₂ h₂' =>
          have heq := srcStep_det hs₁ hs₂
          subst heq
          exact ih hv₁ h₂' hv₂

/-- Big-step call-by-value evaluation relation `SrcEval e v`. -/
inductive SrcEval : SrcExpr → SrcExpr → Prop where
  | val {v : SrcExpr} (hv : IsSrcVal v) : SrcEval v v
  | app {e₁ e₂ body v₂ v : SrcExpr}
      (h₁ : SrcEval e₁ (.lam body))
      (h₂ : SrcEval e₂ v₂)
      (h₃ : SrcEval (body.subst0 v₂) v) :
      SrcEval (.app e₁ e₂) v
  | binOp {op : BinOp} {e₁ e₂ : SrcExpr} {n₁ n₂ : Nat}
      (h₁ : SrcEval e₁ (.natLit n₁))
      (h₂ : SrcEval e₂ (.natLit n₂)) :
      SrcEval (.binOp op e₁ e₂) (.natLit (op.eval n₁ n₂))
  | if0Zero {c e₁ e₂ v : SrcExpr}
      (hc : SrcEval c (.natLit 0))
      (h₁ : SrcEval e₁ v) :
      SrcEval (.if0 c e₁ e₂) v
  | if0Succ {c e₁ e₂ v : SrcExpr} {n : Nat}
      (hc : SrcEval c (.natLit (n + 1)))
      (h₂ : SrcEval e₂ v) :
      SrcEval (.if0 c e₁ e₂) v
  | letE {r b vr v : SrcExpr}
      (hr : SrcEval r vr)
      (hb : SrcEval (b.subst0 vr) v) :
      SrcEval (.letE r b) v

/-- Observable natural-number big-step evaluation `SrcEvalNat e n`. -/
def SrcEvalNat (e : SrcExpr) (n : Nat) : Prop :=
  SrcEval e (.natLit n)

/-- Every result of `SrcEval` is a syntactic value. -/
theorem SrcEval.isVal {e v : SrcExpr} (h : SrcEval e v) : IsSrcVal v := by
  induction h with
  | val hv => exact hv
  | app _ _ _ _ _ ih₃ => exact ih₃
  | binOp _ _ => exact .natLit _
  | if0Zero _ _ _ ih => exact ih
  | if0Succ _ _ _ ih => exact ih
  | letE _ _ _ ih => exact ih

/-- Forward direction: big-step `SrcEval e v` implies small-step `SrcStepStar e v`. -/
theorem srcEval_to_srcStepStar {e v : SrcExpr} (h : SrcEval e v) :
    SrcStepStar e v := by
  induction h with
  | val _ => exact .refl _
  | @app e₁ e₂ body v₂ v h₁ h₂ _ ih₁ ih₂ ih₃ =>
      have s₁ : SrcStepStar (.app e₁ e₂) (.app (.lam body) e₂) :=
        ih₁.inCtx (.appL .hole e₂)
      have s₂ : SrcStepStar (.app (.lam body) e₂) (.app (.lam body) v₂) :=
        ih₂.inCtx (.appR (.lam body) (.lam body) .hole)
      have s₃ : SrcStep (.app (.lam body) v₂) (body.subst0 v₂) :=
        .ctx .hole (.betaV body v₂ h₂.isVal)
      exact (s₁.trans s₂).trans (.step s₃ ih₃)
  | @binOp op e₁ e₂ n₁ n₂ _ _ ih₁ ih₂ =>
      have s₁ : SrcStepStar (.binOp op e₁ e₂) (.binOp op (.natLit n₁) e₂) :=
        ih₁.inCtx (.binOpL op .hole e₂)
      have s₂ : SrcStepStar (.binOp op (.natLit n₁) e₂) (.binOp op (.natLit n₁) (.natLit n₂)) :=
        ih₂.inCtx (.binOpR op (.natLit n₁) (.natLit n₁) .hole)
      have s₃ : SrcStep (.binOp op (.natLit n₁) (.natLit n₂)) (.natLit (op.eval n₁ n₂)) :=
        .ctx .hole (.binOp op n₁ n₂)
      exact (s₁.trans s₂).trans (.step s₃ (.refl _))
  | @if0Zero c e₁ e₂ _ _ _ ihc ih₁ =>
      have sc : SrcStepStar (.if0 c e₁ e₂) (.if0 (.natLit 0) e₁ e₂) :=
        ihc.inCtx (.if0C .hole e₁ e₂)
      have s₂ : SrcStep (.if0 (.natLit 0) e₁ e₂) e₁ := .ctx .hole (.if0Zero e₁ e₂)
      exact sc.trans (.step s₂ ih₁)
  | @if0Succ c e₁ e₂ _ n _ _ ihc ih₂ =>
      have sc : SrcStepStar (.if0 c e₁ e₂) (.if0 (.natLit (n + 1)) e₁ e₂) :=
        ihc.inCtx (.if0C .hole e₁ e₂)
      have s₂ : SrcStep (.if0 (.natLit (n + 1)) e₁ e₂) e₂ := .ctx .hole (.if0Succ n e₁ e₂)
      exact sc.trans (.step s₂ ih₂)
  | @letE r b vr _ hr _ ihr ihb =>
      have sr : SrcStepStar (.letE r b) (.letE vr b) := ihr.inCtx (.letC .hole b)
      have s₂ : SrcStep (.letE vr b) (b.subst0 vr) := .ctx .hole (.letV vr b hr.isVal)
      exact sr.trans (.step s₂ ihb)

/-- Backward expansion lemma: one small-step head reduction prepended to `SrcEval` yields `SrcEval`. -/
theorem srcHeadStep_prepend_eval {r r' v : SrcExpr} (h : SrcHeadStep r r') (he : SrcEval r' v) :
    SrcEval r v := by
  cases h with
  | betaV body arg hv => exact .app (.val (.lam body)) (.val hv) he
  | binOp op n₁ n₂ =>
      cases he with
      | val _ => exact .binOp (.val (.natLit n₁)) (.val (.natLit n₂))
  | if0Zero e₁ e₂ => exact .if0Zero (.val (.natLit 0)) he
  | if0Succ n e₁ e₂ => exact .if0Succ (.val (.natLit (n + 1))) he
  | letV arg body hv => exact .letE (.val hv) he

/-- Backward expansion lemma under an arbitrary evaluation context. -/
theorem srcStep_prepend_eval {e₁ e₂ v : SrcExpr} (hs : SrcStep e₁ e₂) (he : SrcEval e₂ v) :
    SrcEval e₁ v := by
  rcases hs with ⟨E, hr⟩
  induction E generalizing v with
  | hole => exact srcHeadStep_prepend_eval hr he
  | appL E' arg ih =>
      cases he with
      | val hv => cases hv
      | app h₁ h₂ h₃ => exact .app (ih h₁) h₂ h₃
  | appR fn hv E' ih =>
      cases he with
      | val hv' => cases hv'
      | app h₁ h₂ h₃ => exact .app h₁ (ih h₂) h₃
  | binOpL op E' rhs ih =>
      cases he with
      | val hv => cases hv
      | binOp h₁ h₂ => exact .binOp (ih h₁) h₂
  | binOpR op lhs hv E' ih =>
      cases he with
      | val hv' => cases hv'
      | binOp h₁ h₂ => exact .binOp h₁ (ih h₂)
  | if0C E' e₁ e₂ ih =>
      cases he with
      | val hv => cases hv
      | if0Zero hc h₁ => exact .if0Zero (ih hc) h₁
      | if0Succ hc h₂ => exact .if0Succ (ih hc) h₂
  | letC E' body ih =>
      cases he with
      | val hv => cases hv
      | letE hr' hb => exact .letE (ih hr') hb

/-- Exact equivalence between big-step CBV evaluation (`SrcEval`) and small-step reduction to a
value (`SrcStepStar`). -/
theorem srcEval_iff_srcStepStar (e v : SrcExpr) :
    SrcEval e v ↔ SrcStepStar e v ∧ IsSrcVal v := by
  constructor
  · intro h; exact ⟨srcEval_to_srcStepStar h, h.isVal⟩
  · rintro ⟨hs, hv⟩
    induction hs with
    | refl _ => exact .val hv
    | step h _ ih => exact srcStep_prepend_eval h (ih hv)

/-- Big-step evaluation `SrcEval` is deterministic. -/
theorem srcEval_det {e v₁ v₂ : SrcExpr} (h₁ : SrcEval e v₁) (h₂ : SrcEval e v₂) : v₁ = v₂ :=
  srcStepStar_val_unique (srcEval_to_srcStepStar h₁) h₁.isVal (srcEval_to_srcStepStar h₂) h₂.isVal

/-! ### Environment / Closure Big-Step Semantics for `SrcExpr` -/

/-- Runtime closure values for the environment-based big-step source evaluator. -/
inductive SrcClos where
  | nat (n : Nat)
  | clo (body : SrcExpr) (env : List SrcClos)
  deriving Repr

/-- Environment-based big-step CBV evaluation for `SrcExpr`. -/
inductive SrcEnvEval : List SrcClos → SrcExpr → SrcClos → Prop where
  | var {env : List SrcClos} {i : Nat} {w : SrcClos}
      (h : env[i]? = some w) :
      SrcEnvEval env (.var i) w
  | natLit (env : List SrcClos) (n : Nat) :
      SrcEnvEval env (.natLit n) (.nat n)
  | lam (env : List SrcClos) (body : SrcExpr) :
      SrcEnvEval env (.lam body) (.clo body env)
  | app {env fnEnv : List SrcClos} {e₁ e₂ fnBody : SrcExpr} {w₂ w : SrcClos}
      (h₁ : SrcEnvEval env e₁ (.clo fnBody fnEnv))
      (h₂ : SrcEnvEval env e₂ w₂)
      (h₃ : SrcEnvEval (w₂ :: fnEnv) fnBody w) :
      SrcEnvEval env (.app e₁ e₂) w
  | binOp {env : List SrcClos} {op : BinOp} {e₁ e₂ : SrcExpr} {n₁ n₂ : Nat}
      (h₁ : SrcEnvEval env e₁ (.nat n₁))
      (h₂ : SrcEnvEval env e₂ (.nat n₂)) :
      SrcEnvEval env (.binOp op e₁ e₂) (.nat (op.eval n₁ n₂))
  | if0Zero {env : List SrcClos} {c e₁ e₂ : SrcExpr} {w : SrcClos}
      (hc : SrcEnvEval env c (.nat 0))
      (h₁ : SrcEnvEval env e₁ w) :
      SrcEnvEval env (.if0 c e₁ e₂) w
  | if0Succ {env : List SrcClos} {c e₁ e₂ : SrcExpr} {n : Nat} {w : SrcClos}
      (hc : SrcEnvEval env c (.nat (n + 1)))
      (h₂ : SrcEnvEval env e₂ w) :
      SrcEnvEval env (.if0 c e₁ e₂) w
  | letE {env : List SrcClos} {r b : SrcExpr} {wr w : SrcClos}
      (hr : SrcEnvEval env r wr)
      (hb : SrcEnvEval (wr :: env) b w) :
      SrcEnvEval env (.letE r b) w

/-- Substitution environment backed by a list of closed source expressions. -/
def listSrcSubst (vals : List SrcExpr) : Nat → SrcExpr :=
  fun i => match vals[i]? with | some e => e | none => .var (i - vals.length)

/-- Structural size of a `SrcClos` (used for termination of `closeVal`). -/
def srcClosSize : SrcClos → Nat
  | .nat _ => 1
  | .clo _ env => 1 + env.foldr (fun w acc => srcClosSize w + acc) 0

/-- Closes a `SrcClos` into a closed `SrcExpr` value by substituting its captured environment. -/
def closeVal : SrcClos → SrcExpr
  | .nat n => .natLit n
  | .clo body env =>
      .lam (body.subst (liftSrcSubst (listSrcSubst (env.attach.map fun ⟨w, _⟩ => closeVal w))))
termination_by w => srcClosSize w
decreasing_by
  rename_i hw
  have hmem : ∀ (l : List SrcClos), w ∈ l →
      srcClosSize w ≤ l.foldr (fun x acc => srcClosSize x + acc) 0 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
        intro h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | hxs
        · omega
        · have := ih hxs; omega
  have := hmem env hw
  simp only [srcClosSize]; omega

/-- Unfolding equation for `closeVal (.nat n)`. -/
@[simp] theorem closeVal_nat (n : Nat) : closeVal (.nat n) = .natLit n := by
  rw [closeVal]

/-- Unfolding equation for `closeVal (.clo body env)` using `List.map`. -/
theorem closeVal_clo (body : SrcExpr) (env : List SrcClos) :
    closeVal (.clo body env) = .lam (body.subst (liftSrcSubst (listSrcSubst (env.map closeVal)))) := by
  rw [closeVal]
  have h : (env.attach.map fun ⟨w, _⟩ => closeVal w) = env.map closeVal := by
    induction env with
    | nil => rfl
    | cons x xs _ => simp [List.attach_cons]
  rw [h]

/-- Closes a source expression `e` using a runtime closure environment `env`. -/
def closeExpr (env : List SrcClos) (e : SrcExpr) : SrcExpr :=
  e.subst (listSrcSubst (env.map closeVal))

/-- Every closed value `closeVal w` is a syntactic source value. -/
theorem isSrcVal_closeVal (w : SrcClos) : IsSrcVal (closeVal w) := by
  cases w with
  | nat n => rw [closeVal_nat]; exact .natLit n
  | clo b env => rw [closeVal_clo]; exact .lam _

/-- Closing a `SrcExpr` under an empty environment is the identity. -/
@[simp] theorem closeExpr_nil (e : SrcExpr) : closeExpr [] e = e := by
  simp only [closeExpr, List.map_nil]
  have h : listSrcSubst [] = SrcExpr.var := by
    funext i; simp [listSrcSubst]
  rw [h, SrcExpr.subst_var]

/-- A source expression has all free variables `< k`. -/
def SrcClosedAt (k : Nat) : SrcExpr → Prop
  | .var i => i < k
  | .natLit _ => True
  | .lam b => SrcClosedAt (k + 1) b
  | .app e₁ e₂ => SrcClosedAt k e₁ ∧ SrcClosedAt k e₂
  | .binOp _ e₁ e₂ => SrcClosedAt k e₁ ∧ SrcClosedAt k e₂
  | .if0 c e₁ e₂ => SrcClosedAt k c ∧ SrcClosedAt k e₁ ∧ SrcClosedAt k e₂
  | .letE r b => SrcClosedAt k r ∧ SrcClosedAt (k + 1) b

/-- Shifting a closed (`k = 0`) source expression has no effect. -/
theorem SrcExpr.rename_of_closedAt {k : Nat} {e : SrcExpr} (hc : SrcClosedAt k e)
    {ρ : Nat → Nat} (hρ : ∀ i, i < k → ρ i = i) : e.rename ρ = e := by
  induction e generalizing k ρ with
  | var i => simp [SrcExpr.rename, hρ i hc]
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.rename]
      congr 1
      apply ih hc
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp [liftRen, hρ j (Nat.lt_of_succ_lt_succ hi)]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁ hc.1 hρ, ih₂ hc.2 hρ]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, ih₁ hc.1 hρ, ih₂ hc.2 hρ]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.rename, ihc hc.1 hρ, ih₁ hc.2.1 hρ, ih₂ hc.2.2 hρ]
  | letE r b ihr ihb =>
      simp only [SrcExpr.rename]
      congr 1
      · exact ihr hc.1 hρ
      · apply ihb hc.2
        intro i hi
        cases i with
        | zero => rfl
        | succ j => simp [liftRen, hρ j (Nat.lt_of_succ_lt_succ hi)]

/-- Substituting into a closed (`k = 0`) source expression has no effect. -/
theorem SrcExpr.subst_of_closedAt {k : Nat} {e : SrcExpr} (hc : SrcClosedAt k e)
    {σ : Nat → SrcExpr} (hσ : ∀ i, i < k → σ i = .var i) : e.subst σ = e := by
  induction e generalizing k σ with
  | var i => exact hσ i hc
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.subst]
      congr 1
      apply ih hc
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
          simp only [liftSrcSubst, hσ j (Nat.lt_of_succ_lt_succ hi)]
          rfl
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁ hc.1 hσ, ih₂ hc.2 hσ]
  | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁ hc.1 hσ, ih₂ hc.2 hσ]
  | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.subst, ihc hc.1 hσ, ih₁ hc.2.1 hσ, ih₂ hc.2.2 hσ]
  | letE r b ihr ihb =>
      simp only [SrcExpr.subst]
      congr 1
      · exact ihr hc.1 hσ
      · apply ihb hc.2
        intro i hi
        cases i with
        | zero => rfl
        | succ j =>
            simp only [liftSrcSubst, hσ j (Nat.lt_of_succ_lt_succ hi)]
            rfl

/-- Well-scopedness of a runtime closure: every captured value and lambda body is closed under its
captured environment. -/
inductive SrcClosClosed : SrcClos → Prop where
  | nat (n : Nat) : SrcClosClosed (.nat n)
  | clo {body : SrcExpr} {env : List SrcClos}
      (hb : SrcClosedAt (env.length + 1) body)
      (henv : ∀ w ∈ env, SrcClosClosed w) :
      SrcClosClosed (.clo body env)

/-- Substitution preserves `SrcClosedAt` when all mapped variables are closed. -/
theorem srcClosedAt_subst {k m : Nat} {e : SrcExpr} (he : SrcClosedAt k e)
    {σ : Nat → SrcExpr} (hσ : ∀ i, i < k → SrcClosedAt m (σ i)) :
    SrcClosedAt m (e.subst σ) := by
  induction e generalizing k m σ with
  | var i => exact hσ i he
  | natLit _ => trivial
  | lam b ih =>
      apply ih he
      intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ m
      | succ j =>
          have hj := hσ j (Nat.lt_of_succ_lt_succ hi)
          have hsh : ∀ {n : Nat} {t : SrcExpr}, SrcClosedAt n t → SrcClosedAt (n + 1) (t.shift 1 0) := by
            intro n t ht
            have hren : ∀ {a b : Nat} {u : SrcExpr} {ρ : Nat → Nat},
                SrcClosedAt a u → (∀ x, x < a → ρ x < b) → SrcClosedAt b (u.rename ρ) := by
              intro a b u ρ hu hρ
              induction u generalizing a b ρ with
              | var x => exact hρ x hu
              | natLit _ => trivial
              | lam u' ihu =>
                  apply ihu hu
                  intro x hx
                  cases x with
                  | zero => exact Nat.zero_lt_succ b
                  | succ y => exact Nat.succ_lt_succ (hρ y (Nat.lt_of_succ_lt_succ hx))
              | app u₁ u₂ ih₁ ih₂ => exact ⟨ih₁ hu.1 hρ, ih₂ hu.2 hρ⟩
              | binOp _ u₁ u₂ ih₁ ih₂ => exact ⟨ih₁ hu.1 hρ, ih₂ hu.2 hρ⟩
              | if0 c u₁ u₂ ihc ih₁ ih₂ => exact ⟨ihc hu.1 hρ, ih₁ hu.2.1 hρ, ih₂ hu.2.2 hρ⟩
              | letE r u' ihr ihu =>
                  refine ⟨ihr hu.1 hρ, ihu hu.2 ?_⟩
                  intro x hx
                  cases x with
                  | zero => exact Nat.zero_lt_succ b
                  | succ y => exact Nat.succ_lt_succ (hρ y (Nat.lt_of_succ_lt_succ hx))
            exact hren ht (fun x hx => by simp [shiftRen]; omega)
          exact hsh hj
  | app e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ he.1 hσ, ih₂ he.2 hσ⟩
  | binOp _ e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ he.1 hσ, ih₂ he.2 hσ⟩
  | if0 c e₁ e₂ ihc ih₁ ih₂ => exact ⟨ihc he.1 hσ, ih₁ he.2.1 hσ, ih₂ he.2.2 hσ⟩
  | letE r b ihr ihb =>
      refine ⟨ihr he.1 hσ, ihb he.2 ?_⟩
      intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ m
      | succ j =>
          have hj := hσ j (Nat.lt_of_succ_lt_succ hi)
          have hren : ∀ {a b : Nat} {u : SrcExpr} {ρ : Nat → Nat},
              SrcClosedAt a u → (∀ x, x < a → ρ x < b) → SrcClosedAt b (u.rename ρ) := by
            intro a b u ρ hu hρ
            induction u generalizing a b ρ with
            | var x => exact hρ x hu
            | natLit _ => trivial
            | lam u' ihu =>
                apply ihu hu
                intro x hx
                cases x with
                | zero => exact Nat.zero_lt_succ b
                | succ y => exact Nat.succ_lt_succ (hρ y (Nat.lt_of_succ_lt_succ hx))
            | app u₁ u₂ ih₁ ih₂ => exact ⟨ih₁ hu.1 hρ, ih₂ hu.2 hρ⟩
            | binOp _ u₁ u₂ ih₁ ih₂ => exact ⟨ih₁ hu.1 hρ, ih₂ hu.2 hρ⟩
            | if0 c u₁ u₂ ihc ih₁ ih₂ => exact ⟨ihc hu.1 hρ, ih₁ hu.2.1 hρ, ih₂ hu.2.2 hρ⟩
            | letE r u' ihr ihu =>
                refine ⟨ihr hu.1 hρ, ihu hu.2 ?_⟩
                intro x hx
                cases x with
                | zero => exact Nat.zero_lt_succ b
                | succ y => exact Nat.succ_lt_succ (hρ y (Nat.lt_of_succ_lt_succ hx))
          exact hren hj (fun x hx => by simp [shiftRen]; omega)

/-- Monotonicity of `SrcClosedAt` in the scope bound. -/
theorem srcClosedAt_mono {a b : Nat} {e : SrcExpr} (hab : a ≤ b) (h : SrcClosedAt a e) :
    SrcClosedAt b e := by
  induction e generalizing a b with
  | var i => exact Nat.lt_of_lt_of_le h hab
  | natLit _ => trivial
  | lam body ih => exact ih (Nat.succ_le_succ hab) h
  | app e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ hab h.1, ih₂ hab h.2⟩
  | binOp _ e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ hab h.1, ih₂ hab h.2⟩
  | if0 c e₁ e₂ ihc ih₁ ih₂ => exact ⟨ihc hab h.1, ih₁ hab h.2.1, ih₂ hab h.2.2⟩
  | letE r body ihr ihb => exact ⟨ihr hab h.1, ihb (Nat.succ_le_succ hab) h.2⟩

/-- Every closed `SrcClos` maps via `closeVal` to a `0`-closed `SrcExpr`. -/
theorem srcClosedAt_closeVal {w : SrcClos} (hw : SrcClosClosed w) :
    SrcClosedAt 0 (closeVal w) := by
  induction hw with
  | nat n => rw [closeVal_nat]; trivial
  | @clo body env hb henv ih =>
      rw [closeVal_clo]
      apply srcClosedAt_subst hb
      intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ 0
      | succ j =>
          have hj : j < env.length := Nat.lt_of_succ_lt_succ hi
          have hget : (env.map closeVal)[j]? = some (closeVal env[j]) := by
            simp [hj]
          simp only [liftSrcSubst, listSrcSubst, hget]
          have hcl0 : SrcClosedAt 0 (closeVal env[j]) := ih _ (List.getElem_mem hj)
          have hsh : (closeVal env[j]).shift 1 0 = closeVal env[j] :=
            SrcExpr.rename_of_closedAt hcl0 (fun _ hx => by omega)
          rw [hsh]
          exact srcClosedAt_mono (Nat.zero_le 1) hcl0

/-- Key substitution identity connecting `closeVal (.clo body env)` beta-reduction with
`closeExpr (w :: env) body`. -/
theorem subst0_closeVal_clo {body : SrcExpr} {env : List SrcClos} {w : SrcClos}
    (hb : SrcClosedAt (env.length + 1) body)
    (henv : ∀ x ∈ env, SrcClosClosed x) :
    (body.subst (liftSrcSubst (listSrcSubst (env.map closeVal)))).subst0 (closeVal w) =
      closeExpr (w :: env) body := by
  simp only [SrcExpr.subst0, SrcExpr.subst_comp, closeExpr]
  have hagree : ∀ i, i < env.length + 1 →
      (liftSrcSubst (listSrcSubst (env.map closeVal)) i).subst (subst0Env (closeVal w)) =
        listSrcSubst ((w :: env).map closeVal) i := by
    intro i hi
    cases i with
    | zero => simp [liftSrcSubst, SrcExpr.subst, subst0Env, listSrcSubst]
    | succ j =>
        have hj : j < env.length := Nat.lt_of_succ_lt_succ hi
        have hmem : env[j] ∈ env := List.getElem_mem hj
        have hcl : SrcClosedAt 0 (closeVal env[j]) := srcClosedAt_closeVal (henv _ hmem)
        simp only [liftSrcSubst, listSrcSubst, List.map_cons, List.getElem?_cons_succ,
          List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
        have hsh : (closeVal env[j]).shift 1 0 = closeVal env[j] :=
          SrcExpr.rename_of_closedAt hcl (fun _ hx => by omega)
        rw [hsh]
        exact SrcExpr.subst_of_closedAt hcl (fun _ hx => by omega)
  have hcongr : ∀ {k : Nat} {e : SrcExpr} {σ₁ σ₂ : Nat → SrcExpr},
      SrcClosedAt k e → (∀ i, i < k → σ₁ i = σ₂ i) → e.subst σ₁ = e.subst σ₂ := by
    intro k e σ₁ σ₂ he h
    induction e generalizing k σ₁ σ₂ with
    | var i => exact h i he
    | natLit _ => rfl
    | lam b ih =>
        simp only [SrcExpr.subst]
        congr 1
        apply ih he
        intro i hi
        cases i with
        | zero => rfl
        | succ j => simp [liftSrcSubst, h j (Nat.lt_of_succ_lt_succ hi)]
    | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁ he.1 h, ih₂ he.2 h]
    | binOp op e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, ih₁ he.1 h, ih₂ he.2 h]
    | if0 c e₁ e₂ ihc ih₁ ih₂ => simp [SrcExpr.subst, ihc he.1 h, ih₁ he.2.1 h, ih₂ he.2.2 h]
    | letE r b ihr ihb =>
        simp only [SrcExpr.subst]
        congr 1
        · exact ihr he.1 h
        · apply ihb he.2
          intro i hi
          cases i with
          | zero => rfl
          | succ j => simp [liftSrcSubst, h j (Nat.lt_of_succ_lt_succ hi)]
  exact hcongr hb hagree

/-- `SrcEnvEval` preserves closure well-scopedness. -/
theorem SrcEnvEval.closed {env : List SrcClos} {e : SrcExpr} {w : SrcClos}
    (heval : SrcEnvEval env e w)
    (he : SrcClosedAt env.length e)
    (henv : ∀ x ∈ env, SrcClosClosed x) :
    SrcClosClosed w := by
  induction heval with
  | var h =>
      exact henv _ (List.mem_of_getElem? h)
  | natLit _ n => exact .nat n
  | lam _ body => exact .clo he henv
  | app h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      have hc₁ := ih₁ he.1 henv
      have hc₂ := ih₂ he.2 henv
      cases hc₁ with
      | clo hb hfnEnv =>
          apply ih₃ hb
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc₂
          · exact hfnEnv x hx'
  | binOp _ _ => exact .nat _
  | if0Zero _ _ _ ih₁ => exact ih₁ he.2.1 henv
  | if0Succ _ _ _ ih₂ => exact ih₂ he.2.2 henv
  | letE hr hb ihr ihb =>
      have hcr := ihr he.1 henv
      apply ihb he.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcr
      · exact henv x hx'

/-- Forward direction: `SrcEnvEval env e w` implies `SrcEval (closeExpr env e) (closeVal w)`. -/
theorem srcEnvEval_to_srcEval {env : List SrcClos} {e : SrcExpr} {w : SrcClos}
    (heval : SrcEnvEval env e w)
    (he : SrcClosedAt env.length e)
    (henv : ∀ x ∈ env, SrcClosClosed x) :
    SrcEval (closeExpr env e) (closeVal w) := by
  induction heval with
  | var h =>
      simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map, h, Option.map_some]
      exact .val (isSrcVal_closeVal _)
  | natLit _ n => rw [closeVal_nat]; exact .val (.natLit n)
  | lam _ body =>
      simp only [closeExpr, SrcExpr.subst]
      rw [closeVal_clo]
      exact .val (.lam _)
  | app h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      have hc₁ := h₁.closed he.1 henv
      have hc₂ := h₂.closed he.2 henv
      cases hc₁ with
      | clo hb hfnEnv =>
          have he₁ := ih₁ he.1 henv
          rw [closeVal_clo] at he₁
          have he₂ := ih₂ he.2 henv
          have he₃ := ih₃ hb (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hc₂
            · exact hfnEnv x hx')
          simp only [closeExpr, SrcExpr.subst]
          refine .app he₁ he₂ ?_
          rw [subst0_closeVal_clo hb hfnEnv]
          exact he₃
  | binOp h₁ h₂ ih₁ ih₂ =>
      have h1 := ih₁ he.1 henv; rw [closeVal_nat] at h1
      have h2 := ih₂ he.2 henv; rw [closeVal_nat] at h2
      rw [closeVal_nat]
      exact .binOp h1 h2
  | if0Zero hc h₁ ihc ih₁ =>
      have hc' := ihc he.1 henv; rw [closeVal_nat] at hc'
      exact .if0Zero hc' (ih₁ he.2.1 henv)
  | if0Succ hc h₂ ihc ih₂ =>
      have hc' := ihc he.1 henv; rw [closeVal_nat] at hc'
      exact .if0Succ hc' (ih₂ he.2.2 henv)
  | letE hr hb ihr ihb =>
      have hcr := hr.closed he.1 henv
      have her := ihr he.1 henv
      have heb := ihb he.2 (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcr
        · exact henv x hx')
      simp only [closeExpr, SrcExpr.subst]
      refine .letE her ?_
      rw [subst0_closeVal_clo he.2 henv]
      exact heb

/-- Backward direction: `SrcEval (closeExpr env e) v` implies there is `w` with
`SrcEnvEval env e w` and `v = closeVal w`. -/
theorem srcEval_to_srcEnvEval {e' v : SrcExpr} (heval : SrcEval e' v) :
    ∀ {env : List SrcClos} {e : SrcExpr},
      e' = closeExpr env e →
      SrcClosedAt env.length e →
      (∀ x ∈ env, SrcClosClosed x) →
      ∃ w, SrcEnvEval env e w ∧ v = closeVal w := by
  induction heval with
  | val hv =>
      intro env e heq he henv
      cases e with
      | var i =>
          have hi : i < env.length := he
          refine ⟨env[i], .var (List.getElem?_eq_getElem hi), ?_⟩
          simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at heq
          exact heq
      | natLit n =>
          refine ⟨.nat n, .natLit env n, ?_⟩
          simpa [closeExpr, SrcExpr.subst, closeVal] using heq
      | lam body =>
          refine ⟨.clo body env, .lam env body, ?_⟩
          rw [closeVal_clo]
          simpa [closeExpr, SrcExpr.subst] using heq
      | app _ _ => simp [closeExpr, SrcExpr.subst] at heq; subst heq; cases hv
      | binOp _ _ _ => simp [closeExpr, SrcExpr.subst] at heq; subst heq; cases hv
      | if0 _ _ _ => simp [closeExpr, SrcExpr.subst] at heq; subst heq; cases hv
      | letE _ _ => simp [closeExpr, SrcExpr.subst] at heq; subst heq; cases hv
  | @app _ _ body v₂ _ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      intro env e heq he henv
      cases e with
      | var i =>
          have hi : i < env.length := he
          simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at heq
          have hv : IsSrcVal (closeVal env[i]) := isSrcVal_closeVal _
          rw [← heq] at hv; cases hv
      | natLit _ => simp [closeExpr, SrcExpr.subst] at heq
      | lam _ => simp [closeExpr, SrcExpr.subst] at heq
      | app e₁ e₂ =>
          simp only [closeExpr, SrcExpr.subst, SrcExpr.app.injEq] at heq
          obtain ⟨w₁, hw₁, hcl₁⟩ := ih₁ heq.1 he.1 henv
          obtain ⟨w₂, hw₂, hcl₂⟩ := ih₂ heq.2 he.2 henv
          have hwc₁ := hw₁.closed he.1 henv
          have hwc₂ := hw₂.closed he.2 henv
          cases w₁ with
          | nat n => simp at hcl₁
          | clo fnBody fnEnv =>
              cases hwc₁ with
              | clo hfb hfnEnv =>
                  rw [closeVal_clo] at hcl₁
                  injection hcl₁ with hbodyEq
                  have hsub : body.subst0 v₂ = closeExpr (w₂ :: fnEnv) fnBody := by
                    rw [hbodyEq, hcl₂]
                    exact subst0_closeVal_clo hfb hfnEnv
                  obtain ⟨w, hw, hcl⟩ := ih₃ hsub hfb (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hwc₂
                    · exact hfnEnv x hx')
                  exact ⟨w, .app hw₁ hw₂ hw, hcl⟩
      | binOp _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | if0 _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | letE _ _ => simp [closeExpr, SrcExpr.subst] at heq
  | @binOp op _ _ _ _ h₁ h₂ ih₁ ih₂ =>
      intro env e heq he henv
      cases e with
      | var i =>
          have hi : i < env.length := he
          simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at heq
          have hv : IsSrcVal (closeVal env[i]) := isSrcVal_closeVal _
          rw [← heq] at hv; cases hv
      | natLit _ => simp [closeExpr, SrcExpr.subst] at heq
      | lam _ => simp [closeExpr, SrcExpr.subst] at heq
      | app _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | binOp op' e₁ e₂ =>
          simp only [closeExpr, SrcExpr.subst, SrcExpr.binOp.injEq] at heq
          obtain ⟨rfl, h1eq, h2eq⟩ := heq
          obtain ⟨w₁, hw₁, hcl₁⟩ := ih₁ h1eq he.1 henv
          obtain ⟨w₂, hw₂, hcl₂⟩ := ih₂ h2eq he.2 henv
          cases w₁ with
          | clo b fe => rw [closeVal_clo] at hcl₁; cases hcl₁
          | nat m₁ =>
              cases w₂ with
              | clo b fe => rw [closeVal_clo] at hcl₂; cases hcl₂
              | nat m₂ =>
                  simp only [closeVal_nat, SrcExpr.natLit.injEq] at hcl₁ hcl₂
                  subst hcl₁; subst hcl₂
                  exact ⟨.nat (op.eval _ _), .binOp hw₁ hw₂, by rw [closeVal_nat]⟩
      | if0 _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | letE _ _ => simp [closeExpr, SrcExpr.subst] at heq
  | if0Zero hc h₁ ihc ih₁ =>
      intro env e heq he henv
      cases e with
      | var i =>
          have hi : i < env.length := he
          simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at heq
          have hv : IsSrcVal (closeVal env[i]) := isSrcVal_closeVal _
          rw [← heq] at hv; cases hv
      | natLit _ => simp [closeExpr, SrcExpr.subst] at heq
      | lam _ => simp [closeExpr, SrcExpr.subst] at heq
      | app _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | binOp _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | if0 c e₁ e₂ =>
          simp only [closeExpr, SrcExpr.subst, SrcExpr.if0.injEq] at heq
          obtain ⟨wc, hwc, hclc⟩ := ihc heq.1 he.1 henv
          cases wc with
          | clo b fe => rw [closeVal_clo] at hclc; cases hclc
          | nat m =>
              simp only [closeVal, SrcExpr.natLit.injEq] at hclc
              subst hclc
              obtain ⟨w, hw, hcl⟩ := ih₁ heq.2.1 he.2.1 henv
              exact ⟨w, .if0Zero hwc hw, hcl⟩
      | letE _ _ => simp [closeExpr, SrcExpr.subst] at heq
  | if0Succ hc h₂ ihc ih₂ =>
      intro env e heq he henv
      cases e with
      | var i =>
          have hi : i < env.length := he
          simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at heq
          have hv : IsSrcVal (closeVal env[i]) := isSrcVal_closeVal _
          rw [← heq] at hv; cases hv
      | natLit _ => simp [closeExpr, SrcExpr.subst] at heq
      | lam _ => simp [closeExpr, SrcExpr.subst] at heq
      | app _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | binOp _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | if0 c e₁ e₂ =>
          simp only [closeExpr, SrcExpr.subst, SrcExpr.if0.injEq] at heq
          obtain ⟨wc, hwc, hclc⟩ := ihc heq.1 he.1 henv
          cases wc with
          | clo b fe => rw [closeVal_clo] at hclc; cases hclc
          | nat m =>
              simp only [closeVal, SrcExpr.natLit.injEq] at hclc
              subst hclc
              obtain ⟨w, hw, hcl⟩ := ih₂ heq.2.2 he.2.2 henv
              exact ⟨w, .if0Succ hwc hw, hcl⟩
      | letE _ _ => simp [closeExpr, SrcExpr.subst] at heq
  | @letE _ b' vr _ hr hb ihr ihb =>
      intro env e heq he henv
      cases e with
      | var i =>
          have hi : i < env.length := he
          simp only [closeExpr, SrcExpr.subst, listSrcSubst, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at heq
          have hv : IsSrcVal (closeVal env[i]) := isSrcVal_closeVal _
          rw [← heq] at hv; cases hv
      | natLit _ => simp [closeExpr, SrcExpr.subst] at heq
      | lam _ => simp [closeExpr, SrcExpr.subst] at heq
      | app _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | binOp _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | if0 _ _ _ => simp [closeExpr, SrcExpr.subst] at heq
      | letE r b =>
          simp only [closeExpr, SrcExpr.subst, SrcExpr.letE.injEq] at heq
          obtain ⟨wr, hwr, hclr⟩ := ihr heq.1 he.1 henv
          have hwcr := hwr.closed he.1 henv
          have hsub : b'.subst0 vr = closeExpr (wr :: env) b := by
            rw [heq.2, hclr]
            exact subst0_closeVal_clo he.2 henv
          obtain ⟨w, hw, hcl⟩ := ihb hsub he.2 (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hwcr
            · exact henv x hx')
          exact ⟨w, .letE hwr hw, hcl⟩

/-- Exact equivalence between substitution-based `SrcEvalNat` and closure-based `SrcEnvEval` on
closed source expressions. -/
theorem srcEvalNat_iff_srcEnvEval {e : SrcExpr} (hc : SrcClosedAt 0 e) (n : Nat) :
    SrcEvalNat e n ↔ SrcEnvEval [] e (.nat n) := by
  constructor
  · intro h
    obtain ⟨w, hw, hcl⟩ := srcEval_to_srcEnvEval h (closeExpr_nil e).symm hc (fun _ hm => by cases hm)
    cases w with
    | nat m =>
        simp only [closeVal, SrcExpr.natLit.injEq] at hcl
        subst hcl; exact hw
    | clo b fe => rw [closeVal_clo] at hcl; cases hcl
  · intro h
    simpa [SrcEvalNat, closeExpr_nil, closeVal] using
      srcEnvEval_to_srcEval h hc (fun _ hm => by cases hm)

/-! ## Section 5: Stratified A-Normal Form (`ANF`) Grammar & Substitution -/

mutual
  /-- Atomic values in A-Normal Form (`var`, `nat`, `lam`). -/
  inductive ANFVal where
    | var (idx : Nat)
    | nat (n : Nat)
    | lam (body : ANFExpr)
    deriving DecidableEq, Repr

  /-- Simple computations bound by `let` in A-Normal Form: atomic value copy, atomic application,
  or atomic binary arithmetic. -/
  inductive ANFComp where
    | val (v : ANFVal)
    | app (fn arg : ANFVal)
    | binOp (op : BinOp) (lhs rhs : ANFVal)
    deriving DecidableEq, Repr

  /-- A-Normal Form control expressions: value return, sequential `let`-binding of a simple
  computation, atomic-scrutinee `if0`, and tail application `tailApp`. -/
  inductive ANFExpr where
    | ret (v : ANFVal)
    | letC (comp : ANFComp) (body : ANFExpr)
    | if0 (cond : ANFVal) (eZero eNonZero : ANFExpr)
    | tailApp (fn arg : ANFVal)
    deriving DecidableEq, Repr
end

/-- Shorthand for ANF addition computation (`ANFComp.binOp .add`). -/
abbrev ANFComp.add (v₁ v₂ : ANFVal) : ANFComp := .binOp .add v₁ v₂

/-- Shorthand for ANF subtraction computation (`ANFComp.binOp .sub`). -/
abbrev ANFComp.sub (v₁ v₂ : ANFVal) : ANFComp := .binOp .sub v₁ v₂

/-- Shorthand for ANF multiplication computation (`ANFComp.binOp .mul`). -/
abbrev ANFComp.mul (v₁ v₂ : ANFVal) : ANFComp := .binOp .mul v₁ v₂

mutual
  /-- AST size of an `ANFVal`. -/
  def anfValSize : ANFVal → Nat
    | .var _ => 1
    | .nat _ => 1
    | .lam b => anfSize b + 1

  /-- AST size of an `ANFComp`. -/
  def anfCompSize : ANFComp → Nat
    | .val v => anfValSize v + 1
    | .app v₁ v₂ => anfValSize v₁ + anfValSize v₂ + 1
    | .binOp _ v₁ v₂ => anfValSize v₁ + anfValSize v₂ + 1

  /-- AST size of an `ANFExpr`. -/
  def anfSize : ANFExpr → Nat
    | .ret v => anfValSize v + 1
    | .letC c b => anfCompSize c + anfSize b + 1
    | .if0 v e₁ e₂ => anfValSize v + anfSize e₁ + anfSize e₂ + 1
    | .tailApp v₁ v₂ => anfValSize v₁ + anfValSize v₂ + 1
end

mutual
  /-- Embeds an `ANFVal` back into `SrcExpr`. -/
  def anfValToSrc : ANFVal → SrcExpr
    | .var i => .var i
    | .nat n => .natLit n
    | .lam b => .lam (anfToSrc b)

  /-- Embeds an `ANFComp` back into `SrcExpr`. -/
  def anfCompToSrc : ANFComp → SrcExpr
    | .val v => anfValToSrc v
    | .app v₁ v₂ => .app (anfValToSrc v₁) (anfValToSrc v₂)
    | .binOp op v₁ v₂ => .binOp op (anfValToSrc v₁) (anfValToSrc v₂)

  /-- Embeds an `ANFExpr` back into `SrcExpr`. -/
  def anfToSrc : ANFExpr → SrcExpr
    | .ret v => anfValToSrc v
    | .letC c b => .letE (anfCompToSrc c) (anfToSrc b)
    | .if0 v e₁ e₂ => .if0 (anfValToSrc v) (anfToSrc e₁) (anfToSrc e₂)
    | .tailApp v₁ v₂ => .app (anfValToSrc v₁) (anfValToSrc v₂)
end

/-- Every embedded `ANFVal` is a syntactic source value (`IsSrcVal`). -/
theorem isSrcVal_anfValToSrc (v : ANFVal) : IsSrcVal (anfValToSrc v) := by
  cases v with
  | var i => exact .var i
  | nat n => exact .natLit n
  | lam b => exact .lam (anfToSrc b)

mutual
  /-- Applies a de Bruijn variable renaming `ρ` to an `ANFVal`. -/
  def anfValRename (ρ : Nat → Nat) : ANFVal → ANFVal
    | .var i => .var (ρ i)
    | .nat n => .nat n
    | .lam b => .lam (anfRename (liftRen ρ) b)

  /-- Applies a de Bruijn variable renaming `ρ` to an `ANFComp`. -/
  def anfCompRename (ρ : Nat → Nat) : ANFComp → ANFComp
    | .val v => .val (anfValRename ρ v)
    | .app v₁ v₂ => .app (anfValRename ρ v₁) (anfValRename ρ v₂)
    | .binOp op v₁ v₂ => .binOp op (anfValRename ρ v₁) (anfValRename ρ v₂)

  /-- Applies a de Bruijn variable renaming `ρ` to an `ANFExpr`. -/
  def anfRename (ρ : Nat → Nat) : ANFExpr → ANFExpr
    | .ret v => .ret (anfValRename ρ v)
    | .letC c b => .letC (anfCompRename ρ c) (anfRename (liftRen ρ) b)
    | .if0 v e₁ e₂ => .if0 (anfValRename ρ v) (anfRename ρ e₁) (anfRename ρ e₂)
    | .tailApp v₁ v₂ => .tailApp (anfValRename ρ v₁) (anfValRename ρ v₂)
end

/-- Shifts free de Bruijn indices `≥ c` in an `ANFVal` upward by `d`. -/
def anfValShift (d c : Nat) (v : ANFVal) : ANFVal :=
  anfValRename (shiftRen d c) v

/-- Shifts free de Bruijn indices `≥ c` in an `ANFComp` upward by `d`. -/
def anfCompShift (d c : Nat) (c' : ANFComp) : ANFComp :=
  anfCompRename (shiftRen d c) c'

/-- Shifts free de Bruijn indices `≥ c` in an `ANFExpr` upward by `d`. -/
def anfShift (d c : Nat) (e : ANFExpr) : ANFExpr :=
  anfRename (shiftRen d c) e

mutual
  /-- Renaming preserves the AST size of an `ANFVal`. -/
  theorem anfValSize_rename (ρ : Nat → Nat) : (v : ANFVal) →
      anfValSize (anfValRename ρ v) = anfValSize v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by simp [anfValRename, anfValSize, anfSize_rename (liftRen ρ) b]

  /-- Renaming preserves the AST size of an `ANFComp`. -/
  theorem anfCompSize_rename (ρ : Nat → Nat) : (c : ANFComp) →
      anfCompSize (anfCompRename ρ c) = anfCompSize c
    | .val v => by simp [anfCompRename, anfCompSize, anfValSize_rename ρ v]
    | .app v₁ v₂ => by
        simp [anfCompRename, anfCompSize, anfValSize_rename ρ v₁, anfValSize_rename ρ v₂]
    | .binOp _ v₁ v₂ => by
        simp [anfCompRename, anfCompSize, anfValSize_rename ρ v₁, anfValSize_rename ρ v₂]

  /-- Renaming preserves the AST size of an `ANFExpr`. -/
  theorem anfSize_rename (ρ : Nat → Nat) : (e : ANFExpr) →
      anfSize (anfRename ρ e) = anfSize e
    | .ret v => by simp [anfRename, anfSize, anfValSize_rename ρ v]
    | .letC c b => by
        simp [anfRename, anfSize, anfCompSize_rename ρ c, anfSize_rename (liftRen ρ) b]
    | .if0 v e₁ e₂ => by
        simp [anfRename, anfSize, anfValSize_rename ρ v, anfSize_rename ρ e₁, anfSize_rename ρ e₂]
    | .tailApp v₁ v₂ => by
        simp [anfRename, anfSize, anfValSize_rename ρ v₁, anfValSize_rename ρ v₂]
end

/-- Shifting preserves the AST size of an `ANFVal`. -/
@[simp] theorem anfValSize_shift (d c : Nat) (v : ANFVal) :
    anfValSize (anfValShift d c v) = anfValSize v :=
  anfValSize_rename _ v

/-- Shifting preserves the AST size of an `ANFExpr`. -/
@[simp] theorem anfSize_shift (d c : Nat) (e : ANFExpr) :
    anfSize (anfShift d c e) = anfSize e :=
  anfSize_rename _ e

mutual
  /-- Extensionality for `anfValRename`. -/
  theorem anfValRename_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) : (v : ANFVal) →
      anfValRename ρ₁ v = anfValRename ρ₂ v
    | .var i => by simp [anfValRename, h]
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValRename]
        congr 1
        exact anfRename_congr (fun i => by cases i <;> simp [liftRen, h]) b

  /-- Extensionality for `anfCompRename`. -/
  theorem anfCompRename_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) : (c : ANFComp) →
      anfCompRename ρ₁ c = anfCompRename ρ₂ c
    | .val v => by simp [anfCompRename, anfValRename_congr h v]
    | .app v₁ v₂ => by simp [anfCompRename, anfValRename_congr h v₁, anfValRename_congr h v₂]
    | .binOp _ v₁ v₂ => by simp [anfCompRename, anfValRename_congr h v₁, anfValRename_congr h v₂]

  /-- Extensionality for `anfRename`. -/
  theorem anfRename_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) : (e : ANFExpr) →
      anfRename ρ₁ e = anfRename ρ₂ e
    | .ret v => by simp [anfRename, anfValRename_congr h v]
    | .letC c b => by
        simp only [anfRename]
        congr 1
        · exact anfCompRename_congr h c
        · exact anfRename_congr (fun i => by cases i <;> simp [liftRen, h]) b
    | .if0 v e₁ e₂ => by
        simp [anfRename, anfValRename_congr h v, anfRename_congr h e₁, anfRename_congr h e₂]
    | .tailApp v₁ v₂ => by simp [anfRename, anfValRename_congr h v₁, anfValRename_congr h v₂]
end

mutual
  /-- Renaming an `ANFVal` by `id` is the identity. -/
  theorem anfValRename_id : (v : ANFVal) → anfValRename id v = v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValRename]
        rw [anfRename_congr liftRen_id, anfRename_id b]

  /-- Renaming an `ANFComp` by `id` is the identity. -/
  theorem anfCompRename_id : (c : ANFComp) → anfCompRename id c = c
    | .val v => by simp [anfCompRename, anfValRename_id v]
    | .app v₁ v₂ => by simp [anfCompRename, anfValRename_id v₁, anfValRename_id v₂]
    | .binOp _ v₁ v₂ => by simp [anfCompRename, anfValRename_id v₁, anfValRename_id v₂]

  /-- Renaming an `ANFExpr` by `id` is the identity. -/
  theorem anfRename_id : (e : ANFExpr) → anfRename id e = e
    | .ret v => by simp [anfRename, anfValRename_id v]
    | .letC c b => by
        simp only [anfRename, anfCompRename_id c]
        rw [anfRename_congr liftRen_id, anfRename_id b]
    | .if0 v e₁ e₂ => by simp [anfRename, anfValRename_id v, anfRename_id e₁, anfRename_id e₂]
    | .tailApp v₁ v₂ => by simp [anfRename, anfValRename_id v₁, anfValRename_id v₂]
end

/-- Shifting an `ANFVal` by `0` is the identity. -/
@[simp] theorem anfValShift_zero (c : Nat) (v : ANFVal) : anfValShift 0 c v = v := by
  simp only [anfValShift]
  rw [anfValRename_congr (shiftRen_zero c), anfValRename_id]

/-- Shifting an `ANFExpr` by `0` is the identity. -/
@[simp] theorem anfShift_zero (c : Nat) (e : ANFExpr) : anfShift 0 c e = e := by
  simp only [anfShift]
  rw [anfRename_congr (shiftRen_zero c), anfRename_id]

mutual
  /-- Composition of two `ANFVal` renamings. -/
  theorem anfValRename_comp (ρ₂ ρ₁ : Nat → Nat) : (v : ANFVal) →
      anfValRename ρ₂ (anfValRename ρ₁ v) = anfValRename (ρ₂ ∘ ρ₁) v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValRename, anfRename_comp (liftRen ρ₂) (liftRen ρ₁) b]
        congr 1
        exact anfRename_congr (liftRen_comp ρ₂ ρ₁) b

  /-- Composition of two `ANFComp` renamings. -/
  theorem anfCompRename_comp (ρ₂ ρ₁ : Nat → Nat) : (c : ANFComp) →
      anfCompRename ρ₂ (anfCompRename ρ₁ c) = anfCompRename (ρ₂ ∘ ρ₁) c
    | .val v => by simp [anfCompRename, anfValRename_comp ρ₂ ρ₁ v]
    | .app v₁ v₂ => by
        simp [anfCompRename, anfValRename_comp ρ₂ ρ₁ v₁, anfValRename_comp ρ₂ ρ₁ v₂]
    | .binOp _ v₁ v₂ => by
        simp [anfCompRename, anfValRename_comp ρ₂ ρ₁ v₁, anfValRename_comp ρ₂ ρ₁ v₂]

  /-- Composition of two `ANFExpr` renamings. -/
  theorem anfRename_comp (ρ₂ ρ₁ : Nat → Nat) : (e : ANFExpr) →
      anfRename ρ₂ (anfRename ρ₁ e) = anfRename (ρ₂ ∘ ρ₁) e
    | .ret v => by simp [anfRename, anfValRename_comp ρ₂ ρ₁ v]
    | .letC c b => by
        simp only [anfRename, anfCompRename_comp ρ₂ ρ₁ c,
          anfRename_comp (liftRen ρ₂) (liftRen ρ₁) b]
        congr 1
        exact anfRename_congr (liftRen_comp ρ₂ ρ₁) b
    | .if0 v e₁ e₂ => by
        simp [anfRename, anfValRename_comp ρ₂ ρ₁ v,
          anfRename_comp ρ₂ ρ₁ e₁, anfRename_comp ρ₂ ρ₁ e₂]
    | .tailApp v₁ v₂ => by
        simp [anfRename, anfValRename_comp ρ₂ ρ₁ v₁, anfValRename_comp ρ₂ ρ₁ v₂]
end

/-- Lifts a parallel ANF value substitution `σ : Nat → ANFVal` under one binder. -/
def liftANFSubst (σ : Nat → ANFVal) : Nat → ANFVal
  | 0 => .var 0
  | i + 1 => anfValShift 1 0 (σ i)

mutual
  /-- Applies a parallel value substitution `σ : Nat → ANFVal` to an `ANFVal`. -/
  def anfValSubst (σ : Nat → ANFVal) : ANFVal → ANFVal
    | .var i => σ i
    | .nat n => .nat n
    | .lam b => .lam (anfSubst (liftANFSubst σ) b)

  /-- Applies a parallel value substitution `σ : Nat → ANFVal` to an `ANFComp`. -/
  def anfCompSubst (σ : Nat → ANFVal) : ANFComp → ANFComp
    | .val v => .val (anfValSubst σ v)
    | .app v₁ v₂ => .app (anfValSubst σ v₁) (anfValSubst σ v₂)
    | .binOp op v₁ v₂ => .binOp op (anfValSubst σ v₁) (anfValSubst σ v₂)

  /-- Applies a parallel value substitution `σ : Nat → ANFVal` to an `ANFExpr`. -/
  def anfSubst (σ : Nat → ANFVal) : ANFExpr → ANFExpr
    | .ret v => .ret (anfValSubst σ v)
    | .letC c b => .letC (anfCompSubst σ c) (anfSubst (liftANFSubst σ) b)
    | .if0 v e₁ e₂ => .if0 (anfValSubst σ v) (anfSubst σ e₁) (anfSubst σ e₂)
    | .tailApp v₁ v₂ => .tailApp (anfValSubst σ v₁) (anfValSubst σ v₂)
end

/-- Single-variable ANF value substitution environment replacing index `0` with `v`. -/
def anfSubst0Env (v : ANFVal) : Nat → ANFVal
  | 0 => v
  | i + 1 => .var i

/-- Substitutes atomic value `v` for de Bruijn index `0` in `e`. -/
def anfSubst0 (v : ANFVal) (e : ANFExpr) : ANFExpr :=
  anfSubst (anfSubst0Env v) e

mutual
  /-- Extensionality for `anfValSubst`. -/
  theorem anfValSubst_congr {σ₁ σ₂ : Nat → ANFVal} (h : ∀ i, σ₁ i = σ₂ i) : (v : ANFVal) →
      anfValSubst σ₁ v = anfValSubst σ₂ v
    | .var i => h i
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValSubst]
        congr 1
        exact anfSubst_congr (fun i => by cases i <;> simp [liftANFSubst, h]) b

  /-- Extensionality for `anfCompSubst`. -/
  theorem anfCompSubst_congr {σ₁ σ₂ : Nat → ANFVal} (h : ∀ i, σ₁ i = σ₂ i) : (c : ANFComp) →
      anfCompSubst σ₁ c = anfCompSubst σ₂ c
    | .val v => by simp [anfCompSubst, anfValSubst_congr h v]
    | .app v₁ v₂ => by simp [anfCompSubst, anfValSubst_congr h v₁, anfValSubst_congr h v₂]
    | .binOp _ v₁ v₂ => by simp [anfCompSubst, anfValSubst_congr h v₁, anfValSubst_congr h v₂]

  /-- Extensionality for `anfSubst`. -/
  theorem anfSubst_congr {σ₁ σ₂ : Nat → ANFVal} (h : ∀ i, σ₁ i = σ₂ i) : (e : ANFExpr) →
      anfSubst σ₁ e = anfSubst σ₂ e
    | .ret v => by simp [anfSubst, anfValSubst_congr h v]
    | .letC c b => by
        simp only [anfSubst]
        congr 1
        · exact anfCompSubst_congr h c
        · exact anfSubst_congr (fun i => by cases i <;> simp [liftANFSubst, h]) b
    | .if0 v e₁ e₂ => by
        simp [anfSubst, anfValSubst_congr h v, anfSubst_congr h e₁, anfSubst_congr h e₂]
    | .tailApp v₁ v₂ => by simp [anfSubst, anfValSubst_congr h v₁, anfValSubst_congr h v₂]
end

/-- Lifting the identity ANF substitution `ANFVal.var` yields `ANFVal.var`. -/
@[simp] theorem liftANFSubst_var (i : Nat) : liftANFSubst ANFVal.var i = .var i := by
  cases i with
  | zero => rfl
  | succ k => simp [liftANFSubst, anfValShift, anfValRename, shiftRen]

mutual
  /-- Substituting variables by themselves leaves any `ANFVal` unchanged. -/
  theorem anfValSubst_var : (v : ANFVal) → anfValSubst ANFVal.var v = v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValSubst]
        rw [anfSubst_congr liftANFSubst_var, anfSubst_var b]

  /-- Substituting variables by themselves leaves any `ANFComp` unchanged. -/
  theorem anfCompSubst_var : (c : ANFComp) → anfCompSubst ANFVal.var c = c
    | .val v => by simp [anfCompSubst, anfValSubst_var v]
    | .app v₁ v₂ => by simp [anfCompSubst, anfValSubst_var v₁, anfValSubst_var v₂]
    | .binOp _ v₁ v₂ => by simp [anfCompSubst, anfValSubst_var v₁, anfValSubst_var v₂]

  /-- Substituting variables by themselves leaves any `ANFExpr` unchanged. -/
  theorem anfSubst_var : (e : ANFExpr) → anfSubst ANFVal.var e = e
    | .ret v => by simp [anfSubst, anfValSubst_var v]
    | .letC c b => by
        simp only [anfSubst, anfCompSubst_var c]
        rw [anfSubst_congr liftANFSubst_var, anfSubst_var b]
    | .if0 v e₁ e₂ => by simp [anfSubst, anfValSubst_var v, anfSubst_var e₁, anfSubst_var e₂]
    | .tailApp v₁ v₂ => by simp [anfSubst, anfValSubst_var v₁, anfValSubst_var v₂]
end

mutual
  /-- Renaming an `ANFVal` equals substituting via `ANFVal.var ∘ ρ`. -/
  theorem anfValRename_eq_subst (ρ : Nat → Nat) : (v : ANFVal) →
      anfValRename ρ v = anfValSubst (fun i => .var (ρ i)) v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValRename, anfValSubst, anfRename_eq_subst (liftRen ρ) b]
        congr 1
        apply anfSubst_congr
        intro i; cases i <;> simp [liftRen, liftANFSubst, anfValShift, anfValRename, shiftRen]

  /-- Renaming an `ANFComp` equals substituting via `ANFVal.var ∘ ρ`. -/
  theorem anfCompRename_eq_subst (ρ : Nat → Nat) : (c : ANFComp) →
      anfCompRename ρ c = anfCompSubst (fun i => .var (ρ i)) c
    | .val v => by simp [anfCompRename, anfCompSubst, anfValRename_eq_subst ρ v]
    | .app v₁ v₂ => by
        simp [anfCompRename, anfCompSubst, anfValRename_eq_subst ρ v₁, anfValRename_eq_subst ρ v₂]
    | .binOp _ v₁ v₂ => by
        simp [anfCompRename, anfCompSubst, anfValRename_eq_subst ρ v₁, anfValRename_eq_subst ρ v₂]

  /-- Renaming an `ANFExpr` equals substituting via `ANFVal.var ∘ ρ`. -/
  theorem anfRename_eq_subst (ρ : Nat → Nat) : (e : ANFExpr) →
      anfRename ρ e = anfSubst (fun i => .var (ρ i)) e
    | .ret v => by simp [anfRename, anfSubst, anfValRename_eq_subst ρ v]
    | .letC c b => by
        simp only [anfRename, anfSubst, anfCompRename_eq_subst ρ c,
          anfRename_eq_subst (liftRen ρ) b]
        congr 1
        apply anfSubst_congr
        intro i; cases i <;> simp [liftRen, liftANFSubst, anfValShift, anfValRename, shiftRen]
    | .if0 v e₁ e₂ => by
        simp [anfRename, anfSubst, anfValRename_eq_subst ρ v,
          anfRename_eq_subst ρ e₁, anfRename_eq_subst ρ e₂]
    | .tailApp v₁ v₂ => by
        simp [anfRename, anfSubst, anfValRename_eq_subst ρ v₁, anfValRename_eq_subst ρ v₂]
end

mutual
  /-- ANF value substitution after renaming collapses to `σ ∘ ρ`. -/
  theorem anfValSubst_rename (σ : Nat → ANFVal) (ρ : Nat → Nat) : (v : ANFVal) →
      anfValSubst σ (anfValRename ρ v) = anfValSubst (σ ∘ ρ) v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValRename, anfValSubst, anfSubst_rename (liftANFSubst σ) (liftRen ρ) b]
        congr 1
        apply anfSubst_congr
        intro i; cases i <;> rfl

  /-- ANF computation substitution after renaming collapses to `σ ∘ ρ`. -/
  theorem anfCompSubst_rename (σ : Nat → ANFVal) (ρ : Nat → Nat) : (c : ANFComp) →
      anfCompSubst σ (anfCompRename ρ c) = anfCompSubst (σ ∘ ρ) c
    | .val v => by simp [anfCompRename, anfCompSubst, anfValSubst_rename σ ρ v]
    | .app v₁ v₂ => by
        simp [anfCompRename, anfCompSubst, anfValSubst_rename σ ρ v₁, anfValSubst_rename σ ρ v₂]
    | .binOp _ v₁ v₂ => by
        simp [anfCompRename, anfCompSubst, anfValSubst_rename σ ρ v₁, anfValSubst_rename σ ρ v₂]

  /-- ANF expression substitution after renaming collapses to `σ ∘ ρ`. -/
  theorem anfSubst_rename (σ : Nat → ANFVal) (ρ : Nat → Nat) : (e : ANFExpr) →
      anfSubst σ (anfRename ρ e) = anfSubst (σ ∘ ρ) e
    | .ret v => by simp [anfRename, anfSubst, anfValSubst_rename σ ρ v]
    | .letC c b => by
        simp only [anfRename, anfSubst, anfCompSubst_rename σ ρ c,
          anfSubst_rename (liftANFSubst σ) (liftRen ρ) b]
        congr 1
        apply anfSubst_congr
        intro i; cases i <;> rfl
    | .if0 v e₁ e₂ => by
        simp [anfRename, anfSubst, anfValSubst_rename σ ρ v,
          anfSubst_rename σ ρ e₁, anfSubst_rename σ ρ e₂]
    | .tailApp v₁ v₂ => by
        simp [anfRename, anfSubst, anfValSubst_rename σ ρ v₁, anfValSubst_rename σ ρ v₂]
end

mutual
  /-- Renaming after ANF value substitution commutes by renaming substituted values. -/
  theorem anfValRename_subst (ρ : Nat → Nat) (σ : Nat → ANFVal) : (v : ANFVal) →
      anfValRename ρ (anfValSubst σ v) = anfValSubst (fun i => anfValRename ρ (σ i)) v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValSubst, anfValRename, anfRename_subst (liftRen ρ) (liftANFSubst σ) b]
        congr 1
        apply anfSubst_congr
        intro i
        cases i with
        | zero => rfl
        | succ k =>
            simp only [liftANFSubst, anfValShift, anfValRename_comp]
            apply anfValRename_congr
            intro j; simp [Function.comp, shiftRen, liftRen]

  /-- Renaming after ANF computation substitution commutes by renaming substituted values. -/
  theorem anfCompRename_subst (ρ : Nat → Nat) (σ : Nat → ANFVal) : (c : ANFComp) →
      anfCompRename ρ (anfCompSubst σ c) = anfCompSubst (fun i => anfValRename ρ (σ i)) c
    | .val v => by simp [anfCompSubst, anfCompRename, anfValRename_subst ρ σ v]
    | .app v₁ v₂ => by
        simp [anfCompSubst, anfCompRename, anfValRename_subst ρ σ v₁, anfValRename_subst ρ σ v₂]
    | .binOp _ v₁ v₂ => by
        simp [anfCompSubst, anfCompRename, anfValRename_subst ρ σ v₁, anfValRename_subst ρ σ v₂]

  /-- Renaming after ANF expression substitution commutes by renaming substituted values. -/
  theorem anfRename_subst (ρ : Nat → Nat) (σ : Nat → ANFVal) : (e : ANFExpr) →
      anfRename ρ (anfSubst σ e) = anfSubst (fun i => anfValRename ρ (σ i)) e
    | .ret v => by simp [anfSubst, anfRename, anfValRename_subst ρ σ v]
    | .letC c b => by
        simp only [anfSubst, anfRename, anfCompRename_subst ρ σ c,
          anfRename_subst (liftRen ρ) (liftANFSubst σ) b]
        congr 1
        apply anfSubst_congr
        intro i
        cases i with
        | zero => rfl
        | succ k =>
            simp only [liftANFSubst, anfValShift, anfValRename_comp]
            apply anfValRename_congr
            intro j; simp [Function.comp, shiftRen, liftRen]
    | .if0 v e₁ e₂ => by
        simp [anfSubst, anfRename, anfValRename_subst ρ σ v,
          anfRename_subst ρ σ e₁, anfRename_subst ρ σ e₂]
    | .tailApp v₁ v₂ => by
        simp [anfSubst, anfRename, anfValRename_subst ρ σ v₁, anfValRename_subst ρ σ v₂]
end

mutual
  /-- Composition of two parallel ANF value substitutions on `ANFVal`. -/
  theorem anfValSubst_comp (σ₂ σ₁ : Nat → ANFVal) : (v : ANFVal) →
      anfValSubst σ₂ (anfValSubst σ₁ v) = anfValSubst (fun i => anfValSubst σ₂ (σ₁ i)) v
    | .var _ => rfl
    | .nat _ => rfl
    | .lam b => by
        simp only [anfValSubst, anfSubst_comp (liftANFSubst σ₂) (liftANFSubst σ₁) b]
        congr 1
        apply anfSubst_congr
        intro i
        cases i with
        | zero => rfl
        | succ k =>
            simp only [liftANFSubst, anfValShift, anfValSubst_rename, anfValRename_subst]
            apply anfValSubst_congr
            intro j; rfl

  /-- Composition of two parallel ANF value substitutions on `ANFComp`. -/
  theorem anfCompSubst_comp (σ₂ σ₁ : Nat → ANFVal) : (c : ANFComp) →
      anfCompSubst σ₂ (anfCompSubst σ₁ c) = anfCompSubst (fun i => anfValSubst σ₂ (σ₁ i)) c
    | .val v => by simp [anfCompSubst, anfValSubst_comp σ₂ σ₁ v]
    | .app v₁ v₂ => by
        simp [anfCompSubst, anfValSubst_comp σ₂ σ₁ v₁, anfValSubst_comp σ₂ σ₁ v₂]
    | .binOp _ v₁ v₂ => by
        simp [anfCompSubst, anfValSubst_comp σ₂ σ₁ v₁, anfValSubst_comp σ₂ σ₁ v₂]

  /-- Composition of two parallel ANF value substitutions on `ANFExpr`. -/
  theorem anfSubst_comp (σ₂ σ₁ : Nat → ANFVal) : (e : ANFExpr) →
      anfSubst σ₂ (anfSubst σ₁ e) = anfSubst (fun i => anfValSubst σ₂ (σ₁ i)) e
    | .ret v => by simp [anfSubst, anfValSubst_comp σ₂ σ₁ v]
    | .letC c b => by
        simp only [anfSubst, anfCompSubst_comp σ₂ σ₁ c,
          anfSubst_comp (liftANFSubst σ₂) (liftANFSubst σ₁) b]
        congr 1
        apply anfSubst_congr
        intro i
        cases i with
        | zero => rfl
        | succ k =>
            simp only [liftANFSubst, anfValShift, anfValSubst_rename, anfValRename_subst]
            apply anfValSubst_congr
            intro j; rfl
    | .if0 v e₁ e₂ => by
        simp [anfSubst, anfValSubst_comp σ₂ σ₁ v,
          anfSubst_comp σ₂ σ₁ e₁, anfSubst_comp σ₂ σ₁ e₂]
    | .tailApp v₁ v₂ => by
        simp [anfSubst, anfValSubst_comp σ₂ σ₁ v₁, anfValSubst_comp σ₂ σ₁ v₂]
end

/-! ## Section 6: ANF `CEK` Abstract Machine & Lockstep Value-Substitution Bisimulation -/

/-- Runtime values of the ANF `CEK` abstract machine: natural numbers and ANF closures. -/
inductive CEKVal where
  | nat (n : Nat)
  | clo (body : ANFExpr) (env : List CEKVal)
  deriving Repr

/-- Evaluates an atomic `ANFVal` in an environment `env` in `O(1)` lookup steps (never diverging). -/
def evalVal (env : List CEKVal) : ANFVal → Option CEKVal
  | .var i => env[i]?
  | .nat n => some (.nat n)
  | .lam body => some (.clo body env)

/-- A single continuation frame on the `CEK` stack: the remaining `let`-body and its saved
environment. -/
structure CEKFrame where
  body : ANFExpr
  env : List CEKVal
  deriving Repr

/-- Complete state `(C, E, K)` of the ANF `CEK` abstract machine. -/
structure CEKState where
  ctrl : ANFExpr
  env : List CEKVal
  stack : List CEKFrame
  deriving Repr

/-- Initial `CEK` machine state for executing a closed ANF expression `e`. -/
def cekInit (e : ANFExpr) : CEKState :=
  ⟨e, [], []⟩

/-- Single deterministic transition function of the ANF `CEK` machine (Flanagan et al. 1993).
Notice that `tailApp` reuses the existing stack `K` directly without pushing a frame. -/
def cekStep (s : CEKState) : Option CEKState :=
  match s.ctrl with
  | .ret v =>
      match s.stack with
      | [] => none
      | fr :: rest =>
          match evalVal s.env v with
          | some w => some ⟨fr.body, w :: fr.env, rest⟩
          | none => none
  | .letC (.val v) body =>
      match evalVal s.env v with
      | some w => some ⟨body, w :: s.env, s.stack⟩
      | none => none
  | .letC (.binOp op v₁ v₂) body =>
      match evalVal s.env v₁, evalVal s.env v₂ with
      | some (.nat n₁), some (.nat n₂) =>
          some ⟨body, .nat (op.eval n₁ n₂) :: s.env, s.stack⟩
      | _, _ => none
  | .letC (.app v₁ v₂) body =>
      match evalVal s.env v₁, evalVal s.env v₂ with
      | some (.clo fnBody fnEnv), some w =>
          some ⟨fnBody, w :: fnEnv, ⟨body, s.env⟩ :: s.stack⟩
      | _, _ => none
  | .if0 v e₁ e₂ =>
      match evalVal s.env v with
      | some (.nat 0) => some ⟨e₁, s.env, s.stack⟩
      | some (.nat (_ + 1)) => some ⟨e₂, s.env, s.stack⟩
      | _ => none
  | .tailApp v₁ v₂ =>
      match evalVal s.env v₁, evalVal s.env v₂ with
      | some (.clo fnBody fnEnv), some w =>
          some ⟨fnBody, w :: fnEnv, s.stack⟩
      | _, _ => none

/-- Halting natural-number observable readout from a terminal `CEKState`. -/
def cekObservable (s : CEKState) : Option Nat :=
  match s.ctrl, s.stack with
  | .ret v, [] =>
      match evalVal s.env v with
      | some (.nat n) => some n
      | _ => none
  | _, _ => none

/-- Executes `cekStep` for at most `fuel` steps, stopping early if the machine halts. -/
def cekRun : Nat → CEKState → CEKState
  | 0, s => s
  | fuel + 1, s =>
      match cekStep s with
      | some s' => cekRun fuel s'
      | none => s

/-- Computes the maximum `CEK` continuation stack depth observed across a fuel-bounded execution. -/
def cekMaxStack : Nat → CEKState → Nat
  | 0, s => s.stack.length
  | fuel + 1, s =>
      match cekStep s with
      | some s' => max s.stack.length (cekMaxStack fuel s')
      | none => s.stack.length

/-- Fuel-bounded computable ANF evaluator returning `some n` iff the machine halts on observable
`n` within `fuel` steps. -/
def cekEvalFuel (fuel : Nat) (e : ANFExpr) : Option Nat :=
  cekObservable (cekRun fuel (cekInit e))

/-- Relational single-step `CEK` transition. -/
def CEKStep (s₁ s₂ : CEKState) : Prop :=
  cekStep s₁ = some s₂

/-- Exact `k`-step `CEK` execution relation. -/
inductive CEKStepN : Nat → CEKState → CEKState → Prop where
  | zero (s : CEKState) : CEKStepN 0 s s
  | succ {k : Nat} {s₁ s₂ s₃ : CEKState}
      (h : CEKStep s₁ s₂) (hs : CEKStepN k s₂ s₃) :
      CEKStepN (k + 1) s₁ s₃

/-- Reflexive-transitive closure of `CEKStep`. -/
def CEKStepStar (s₁ s₂ : CEKState) : Prop :=
  ∃ k, CEKStepN k s₁ s₂

/-- A `CEKState` reaches observable natural number `n` in exactly `k` steps. -/
def CEKReachesIn (k : Nat) (s : CEKState) (n : Nat) : Prop :=
  ∃ s', CEKStepN k s s' ∧ cekObservable s' = some n

/-- A `CEKState` reaches observable natural number `n` in finitely many steps. -/
def CEKReaches (s : CEKState) (n : Nat) : Prop :=
  ∃ k, CEKReachesIn k s n

/-- Top-level ANF evaluation predicate: `ANFEval e n` holds iff `cekInit e` reaches observable `n`. -/
def ANFEval (e : ANFExpr) (n : Nat) : Prop :=
  CEKReaches (cekInit e) n

/-- Single-step `CEK` evaluation is deterministic. -/
theorem cekStep_det {s s₁ s₂ : CEKState} (h₁ : CEKStep s s₁) (h₂ : CEKStep s s₂) : s₁ = s₂ := by
  have h : some s₁ = some s₂ := h₁.symm.trans h₂
  exact Option.some.inj h

/-- A terminal observable state cannot take any further `CEK` step. -/
theorem cekObservable_none_step {s : CEKState} {n : Nat} (h : cekObservable s = some n) :
    cekStep s = none := by
  rcases s with ⟨ctrl, env, stack⟩
  cases ctrl with
  | ret v =>
      cases stack with
      | nil => rfl
      | cons _ _ => simp [cekObservable] at h
  | letC _ _ => simp [cekObservable] at h
  | if0 _ _ _ => simp [cekObservable] at h
  | tailApp _ _ => simp [cekObservable] at h

/-- `CEKStepN` composition adds step counts. -/
theorem CEKStepN.trans {k₁ k₂ : Nat} {s₁ s₂ s₃ : CEKState}
    (h₁ : CEKStepN k₁ s₁ s₂) (h₂ : CEKStepN k₂ s₂ s₃) :
    CEKStepN (k₁ + k₂) s₁ s₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hs _ ih =>
      rw [Nat.succ_add]
      exact .succ hs (ih h₂)

/-- Observable outcomes of `CEKReaches` are unique (full determinism of the ANF `CEK` machine). -/
theorem cekReaches_unique {s : CEKState} {n₁ n₂ : Nat}
    (h₁ : CEKReaches s n₁) (h₂ : CEKReaches s n₂) : n₁ = n₂ := by
  rcases h₁ with ⟨k₁, s₁, hs₁, ho₁⟩
  rcases h₂ with ⟨k₂, s₂, hs₂, ho₂⟩
  induction hs₁ generalizing k₂ s₂ with
  | zero s =>
      cases hs₂ with
      | zero _ =>
          have h : some n₁ = some n₂ := ho₁.symm.trans ho₂
          exact Option.some.inj h
      | succ hstep _ =>
          rw [CEKStep, cekObservable_none_step ho₁] at hstep
          cases hstep
  | succ hstep₁ _ ih =>
      cases hs₂ with
      | zero _ =>
          rw [CEKStep, cekObservable_none_step ho₂] at hstep₁
          cases hstep₁
      | succ hstep₂ hs₂' =>
          have heq := cekStep_det hstep₁ hstep₂
          subst heq
          exact ih ho₁ _ _ hs₂' ho₂

/-- `ANFEval` is deterministic: every ANF expression evaluates to at most one natural number. -/
theorem anfEval_unique {e : ANFExpr} {n₁ n₂ : Nat}
    (h₁ : ANFEval e n₁) (h₂ : ANFEval e n₂) : n₁ = n₂ :=
  cekReaches_unique h₁ h₂

/-- `cekRun` stays fixed once the machine reaches a halting state. -/
theorem cekRun_of_none (fuel : Nat) {s : CEKState} (h : cekStep s = none) :
    cekRun fuel s = s := by
  cases fuel with
  | zero => rfl
  | succ k => simp [cekRun, h]

/-- Soundness of fuel-bounded execution: `cekRun fuel s` is always reachable from `s`. -/
theorem cekRun_reaches (fuel : Nat) (s : CEKState) :
    ∃ k, k ≤ fuel ∧ CEKStepN k s (cekRun fuel s) := by
  induction fuel generalizing s with
  | zero => exact ⟨0, Nat.le_refl 0, .zero s⟩
  | succ fuel ih =>
      simp only [cekRun]
      cases hs : cekStep s with
      | none => exact ⟨0, Nat.zero_le _, .zero s⟩
      | some s' =>
          obtain ⟨k, hle, hsteps⟩ := ih s'
          exact ⟨k + 1, Nat.succ_le_succ hle, .succ hs hsteps⟩

/-- Soundness of `cekEvalFuel`: if `cekEvalFuel fuel e = some n`, then `ANFEval e n`. -/
theorem cekEvalFuel_sound {fuel : Nat} {e : ANFExpr} {n : Nat}
    (h : cekEvalFuel fuel e = some n) : ANFEval e n := by
  obtain ⟨k, _, hsteps⟩ := cekRun_reaches fuel (cekInit e)
  exact ⟨k, cekRun fuel (cekInit e), hsteps, h⟩

/-- Exact step-count agreement with `cekRun`: reaching a halting state in `k` steps implies
`cekRun fuel s = s'` for every `fuel ≥ k`. -/
theorem cekRun_of_stepN {k fuel : Nat} {s s' : CEKState}
    (hs : CEKStepN k s s') (hnone : cekStep s' = none) (hle : k ≤ fuel) :
    cekRun fuel s = s' := by
  induction hs generalizing fuel with
  | zero s => exact cekRun_of_none fuel hnone
  | succ hstep _ ih =>
      cases fuel with
      | zero => omega
      | succ fuel' =>
          simp only [cekRun, show cekStep _ = some _ from hstep]
          exact ih hnone (Nat.le_of_succ_le_succ hle)

/-- Completeness of `cekEvalFuel`: if `ANFEval e n`, there exists `fuel` with
`cekEvalFuel fuel e = some n`. -/
theorem cekEvalFuel_complete {e : ANFExpr} {n : Nat} (h : ANFEval e n) :
    ∃ fuel, cekEvalFuel fuel e = some n := by
  rcases h with ⟨k, s', hsteps, hobs⟩
  refine ⟨k, ?_⟩
  simp only [cekEvalFuel]
  rw [cekRun_of_stepN hsteps (cekObservable_none_step hobs) (Nat.le_refl k)]
  exact hobs

/-- Tail-call single-step stack-depth invariance: executing `tailApp` never modifies stack depth. -/
theorem cekStep_tailApp_stack_eq {v₁ v₂ : ANFVal} {env : List CEKVal} {K : List CEKFrame}
    {s' : CEKState} (h : CEKStep ⟨.tailApp v₁ v₂, env, K⟩ s') :
    s'.stack = K := by
  simp only [CEKStep, cekStep] at h
  cases hv₁ : evalVal env v₁ with
  | none => simp [hv₁] at h
  | some w₁ =>
      cases w₁ with
      | nat _ => simp [hv₁] at h
      | clo fb fe =>
          cases hv₂ : evalVal env v₂ with
          | none => simp [hv₁, hv₂] at h
          | some w₂ =>
              simp [hv₁, hv₂] at h
              subst h; rfl

/-! ### Lockstep Value-Substitution Bisimulation on the ANF `CEK` Machine -/

/-- Structural size of a `CEKVal` (used for well-founded recursion on closure environments). -/
def cekValSize : CEKVal → Nat
  | .nat _ => 1
  | .clo _ env => 1 + env.foldr (fun x acc => cekValSize x + acc) 0

/-- Helper bound: every element of a `List CEKVal` has `cekValSize` bounded by its foldr sum. -/
theorem cekValSize_le_foldr (l : List CEKVal) {w : CEKVal} (h : w ∈ l) :
    cekValSize w ≤ l.foldr (fun x acc => cekValSize x + acc) 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · omega
      · have := ih hxs; omega

/-- Structural value-substitution simulation between `CEKVal`s: relates `v₁` to `v₂` when every
closure in `v₁` corresponds to a substituted closure `anfSubst (liftANFSubst σ) body` in `v₂`
whose substituted environment simulates the original captured environment. -/
def CEKValSim : CEKVal → CEKVal → Prop
  | .nat n₁, .nat n₂ => n₁ = n₂
  | .clo body₁ env₁, .clo body₂ env₂ =>
      ∃ σ : Nat → ANFVal,
        body₂ = anfSubst (liftANFSubst σ) body₁ ∧
        (∀ i (v : CEKVal) (_ : env₁[i]? = some v),
          ∃ w, evalVal env₂ (σ i) = some w ∧ CEKValSim v w) ∧
        (∀ i, env₁[i]? = none → evalVal env₂ (σ i) = none)
  | _, _ => False
termination_by v₁ _ => cekValSize v₁
decreasing_by
  rename_i hi
  have hle := cekValSize_le_foldr env₁ (List.mem_of_getElem? hi)
  simp only [cekValSize]; omega

/-- Environment simulation along a parallel ANF value substitution `σ`. -/
def EnvSim (σ : Nat → ANFVal) (env₁ env₂ : List CEKVal) : Prop :=
  (∀ i v, env₁[i]? = some v → ∃ w, evalVal env₂ (σ i) = some w ∧ CEKValSim v w) ∧
  (∀ i, env₁[i]? = none → evalVal env₂ (σ i) = none)

/-- Unfolding equation for `CEKValSim` on natural numbers. -/
@[simp] theorem cekValSim_nat (n₁ n₂ : Nat) : CEKValSim (.nat n₁) (.nat n₂) ↔ n₁ = n₂ := by
  rw [CEKValSim]

/-- Unfolding equation for `CEKValSim` between a natural number and a closure. -/
@[simp] theorem cekValSim_nat_clo (n : Nat) (b : ANFExpr) (env : List CEKVal) :
    CEKValSim (.nat n) (.clo b env) ↔ False := by
  rw [CEKValSim]; simp; intro _ _ _ _ h; cases h

/-- Unfolding equation for `CEKValSim` between a closure and a natural number. -/
@[simp] theorem cekValSim_clo_nat (b : ANFExpr) (env : List CEKVal) (n : Nat) :
    CEKValSim (.clo b env) (.nat n) ↔ False := by
  rw [CEKValSim]; simp; intro _ _ _ _ _ h; cases h

/-- Unfolding equation for `CEKValSim` on closures. -/
theorem cekValSim_clo (body₁ body₂ : ANFExpr) (env₁ env₂ : List CEKVal) :
    CEKValSim (.clo body₁ env₁) (.clo body₂ env₂) ↔
      ∃ σ : Nat → ANFVal,
        body₂ = anfSubst (liftANFSubst σ) body₁ ∧ EnvSim σ env₁ env₂ := by
  rw [CEKValSim]; rfl

/-- `CEKValSim` is reflexive (via the identity substitution `ANFVal.var`). -/
theorem CEKValSim.refl (v : CEKVal) : CEKValSim v v := by
  cases v with
  | nat n => rw [cekValSim_nat]
  | clo body env =>
      rw [cekValSim_clo]
      refine ⟨ANFVal.var, ?_, ?_, ?_⟩
      · rw [anfSubst_congr liftANFSubst_var, anfSubst_var]
      · intro i w hi
        exact ⟨w, hi, CEKValSim.refl w⟩
      · intro i hi; exact hi
termination_by cekValSize v
decreasing_by
  have hle := cekValSize_le_foldr env (List.mem_of_getElem? hi)
  simp only [cekValSize]; omega

/-- `EnvSim` relates `evalVal` across any atomic `ANFVal` and its substituted image. -/
theorem evalVal_subst_sim {σ : Nat → ANFVal} {env₁ env₂ : List CEKVal}
    (hEnv : EnvSim σ env₁ env₂) (v : ANFVal) :
    (∀ w₁, evalVal env₁ v = some w₁ →
      ∃ w₂, evalVal env₂ (anfValSubst σ v) = some w₂ ∧ CEKValSim w₁ w₂) ∧
    (evalVal env₁ v = none → evalVal env₂ (anfValSubst σ v) = none) := by
  cases v with
  | var i => exact ⟨hEnv.1 i, hEnv.2 i⟩
  | nat n =>
      exact ⟨fun w₁ h => by injection h with h; subst h; exact ⟨.nat n, rfl, by simp⟩,
             fun h => by cases h⟩
  | lam body =>
      refine ⟨fun w₁ h => ?_, fun h => by cases h⟩
      injection h with h; subst h
      refine ⟨.clo (anfSubst (liftANFSubst σ) body) env₂, rfl, ?_⟩
      rw [cekValSim_clo]
      exact ⟨σ, rfl, hEnv⟩

/-- `CEKValSim` is transitive. -/
theorem CEKValSim.trans {v₁ v₂ v₃ : CEKVal}
    (h₁₂ : CEKValSim v₁ v₂) (h₂₃ : CEKValSim v₂ v₃) : CEKValSim v₁ v₃ := by
  match v₁, v₂, v₃ with
  | .nat n₁, .nat n₂, .nat n₃ =>
      simp at h₁₂ h₂₃; simp [h₁₂, h₂₃]
  | .nat _, .clo _ _, _ => simp at h₁₂
  | .nat _, .nat _, .clo _ _ => simp at h₂₃
  | .clo _ _, .nat _, _ => simp at h₁₂
  | .clo _ _, .clo _ _, .nat _ => simp at h₂₃
  | .clo body₁ env₁, .clo body₂ env₂, .clo body₃ env₃ =>
      rw [cekValSim_clo] at h₁₂ h₂₃ ⊢
      rcases h₁₂ with ⟨σ₁, rfl, hEnv₁⟩
      rcases h₂₃ with ⟨σ₂, rfl, hEnv₂⟩
      refine ⟨fun i => anfValSubst σ₂ (σ₁ i), ?_, ?_, ?_⟩
      · rw [anfSubst_comp]
        apply anfSubst_congr
        intro i
        cases i with
        | zero => rfl
        | succ k =>
            simp only [liftANFSubst, anfValShift, anfValSubst_rename, anfValRename_subst]
            apply anfValSubst_congr
            intro j; rfl
      · intro i v hi
        obtain ⟨w₂, hw₂, hs₁₂⟩ := hEnv₁.1 i v hi
        obtain ⟨w₃, hw₃, hs₂₃⟩ := (evalVal_subst_sim hEnv₂ (σ₁ i)).1 w₂ hw₂
        exact ⟨w₃, hw₃, CEKValSim.trans hs₁₂ hs₂₃⟩
      · intro i hi
        exact (evalVal_subst_sim hEnv₂ (σ₁ i)).2 (hEnv₁.2 i hi)
termination_by cekValSize v₁
decreasing_by
  have hle := cekValSize_le_foldr env₁ (List.mem_of_getElem? hi)
  simp only [cekValSize]; omega

/-- Shifting an `ANFVal` upward by `1` in a cons-extended environment preserves `evalVal` up to
`CEKValSim`. -/
theorem evalVal_shift1_sim (w : CEKVal) (env : List CEKVal) (v : ANFVal) :
    (∀ u, evalVal env v = some u →
      ∃ u', evalVal (w :: env) (anfValShift 1 0 v) = some u' ∧ CEKValSim u u') ∧
    (evalVal env v = none → evalVal (w :: env) (anfValShift 1 0 v) = none) := by
  have hEnv : EnvSim (fun i => .var (i + 1)) env (w :: env) := by
    refine ⟨?_, ?_⟩
    · intro i u hi
      exact ⟨u, by simpa [evalVal] using hi, CEKValSim.refl u⟩
    · intro i hi
      simpa [evalVal] using hi
  have heq : anfValShift 1 0 v = anfValSubst (fun i => .var (i + 1)) v := by
    simp only [anfValShift]
    rw [anfValRename_eq_subst]
    apply anfValSubst_congr
    intro i; simp [shiftRen]
  rw [heq]
  exact evalVal_subst_sim hEnv v

/-- Extending both environments with `CEKValSim`-related values lifts `EnvSim σ` to
`EnvSim (liftANFSubst σ)`. -/
theorem EnvSim.cons {σ : Nat → ANFVal} {env₁ env₂ : List CEKVal} {w₁ w₂ : CEKVal}
    (hEnv : EnvSim σ env₁ env₂) (hw : CEKValSim w₁ w₂) :
    EnvSim (liftANFSubst σ) (w₁ :: env₁) (w₂ :: env₂) := by
  refine ⟨?_, ?_⟩
  · intro i v hi
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨w₂, rfl, hw⟩
    | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨u, hu, hsim⟩ := hEnv.1 k v hi
        obtain ⟨u', hu', hsim'⟩ := (evalVal_shift1_sim w₂ env₂ (σ k)).1 u hu
        exact ⟨u', hu', hsim.trans hsim'⟩
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        exact (evalVal_shift1_sim w₂ env₂ (σ k)).2 (hEnv.2 k hi)

/-- Simulation between two `CEKFrame`s. -/
inductive FrameSim : CEKFrame → CEKFrame → Prop where
  | mk (σ : Nat → ANFVal) (body : ANFExpr) (env₁ env₂ : List CEKVal)
      (hEnv : EnvSim σ env₁ env₂) :
      FrameSim ⟨body, env₁⟩ ⟨anfSubst (liftANFSubst σ) body, env₂⟩

/-- Simulation between two `CEK` continuation stacks (pointwise `FrameSim`). -/
abbrev StackSim : List CEKFrame → List CEKFrame → Prop :=
  List.Forall₂ FrameSim

/-- Lockstep state simulation between two `CEKState`s. -/
inductive CEKStateSim : CEKState → CEKState → Prop where
  | mk (σ : Nat → ANFVal) (e : ANFExpr) (env₁ env₂ : List CEKVal) (K₁ K₂ : List CEKFrame)
      (hEnv : EnvSim σ env₁ env₂)
      (hK : StackSim K₁ K₂) :
      CEKStateSim ⟨e, env₁, K₁⟩ ⟨anfSubst σ e, env₂, K₂⟩

/-- Simulated `CEKState`s expose the exact same halting observable. -/
theorem cekStateSim_observable {s₁ s₂ : CEKState} (h : CEKStateSim s₁ s₂) :
    cekObservable s₁ = cekObservable s₂ := by
  cases h with
  | mk σ e env₁ env₂ K₁ K₂ hEnv hK =>
      cases e with
      | ret v =>
          cases hK with
          | nil =>
              simp only [anfSubst, cekObservable]
              have hv := evalVal_subst_sim hEnv v
              cases h1 : evalVal env₁ v with
              | none => simp [hv.2 h1]
              | some w₁ =>
                  obtain ⟨w₂, h2, hsim⟩ := hv.1 w₁ h1
                  rw [h2]
                  cases w₁ with
                  | nat m₁ =>
                      cases w₂ with
                      | nat m₂ => simp at hsim; subst hsim; rfl
                      | clo _ _ => simp at hsim
                  | clo _ _ =>
                      cases w₂ with
                      | nat _ => simp at hsim
                      | clo _ _ => rfl
          | cons _ _ => simp [anfSubst, cekObservable]
      | letC _ _ => rfl
      | if0 _ _ _ => rfl
      | tailApp _ _ => rfl

/-- Forward lockstep simulation: if `s₁ ~ s₂` and `s₁` steps to `s₁'`, then `s₂` steps in 1 step
to some `s₂'` with `s₁' ~ s₂'`. -/
theorem cekStateSim_step_fwd {s₁ s₂ s₁' : CEKState}
    (h : CEKStateSim s₁ s₂) (hs : CEKStep s₁ s₁') :
    ∃ s₂', CEKStep s₂ s₂' ∧ CEKStateSim s₁' s₂' := by
  cases h with
  | mk σ e env₁ env₂ K₁ K₂ hEnv hK =>
      simp only [CEKStep, cekStep] at hs
      cases e with
      | ret v =>
          cases hK with
          | nil => simp at hs
          | @cons fr₁ fr₂ rest₁ rest₂ hfr hK' =>
              cases hfr with
              | mk σf bf ef₁ ef₂ hEnvf =>
                  simp only at hs
                  cases hv : evalVal env₁ v with
                  | none => simp [hv] at hs
                  | some w₁ =>
                      simp only [hv, Option.some.injEq] at hs
                      subst hs
                      obtain ⟨w₂, hv₂, hsim⟩ := (evalVal_subst_sim hEnv v).1 w₁ hv
                      refine ⟨⟨anfSubst (liftANFSubst σf) bf, w₂ :: ef₂, rest₂⟩, ?_, ?_⟩
                      · simp [CEKStep, cekStep, anfSubst, hv₂]
                      · exact .mk (liftANFSubst σf) bf (w₁ :: ef₁) (w₂ :: ef₂) rest₁ rest₂
                          (hEnvf.cons hsim) hK'
      | letC c body =>
          cases c with
          | val v =>
              cases hv : evalVal env₁ v with
              | none => simp [hv] at hs
              | some w₁ =>
                  simp only [hv, Option.some.injEq] at hs
                  subst hs
                  obtain ⟨w₂, hv₂, hsim⟩ := (evalVal_subst_sim hEnv v).1 w₁ hv
                  refine ⟨⟨anfSubst (liftANFSubst σ) body, w₂ :: env₂, K₂⟩, ?_, ?_⟩
                  · simp [CEKStep, cekStep, anfSubst, anfCompSubst, hv₂]
                  · exact .mk (liftANFSubst σ) body (w₁ :: env₁) (w₂ :: env₂) K₁ K₂
                      (hEnv.cons hsim) hK
          | binOp op v₁ v₂ =>
              cases hv₁ : evalVal env₁ v₁ with
              | none => simp [hv₁] at hs
              | some w₁ =>
                  cases w₁ with
                  | clo _ _ => simp [hv₁] at hs
                  | nat n₁ =>
                      cases hv₂ : evalVal env₁ v₂ with
                      | none => simp [hv₁, hv₂] at hs
                      | some w₂ =>
                          cases w₂ with
                          | clo _ _ => simp [hv₁, hv₂] at hs
                          | nat n₂ =>
                              simp only [hv₁, hv₂, Option.some.injEq] at hs
                              subst hs
                              obtain ⟨w₁', hv₁', hs₁⟩ := (evalVal_subst_sim hEnv v₁).1 _ hv₁
                              obtain ⟨w₂', hv₂', hs₂⟩ := (evalVal_subst_sim hEnv v₂).1 _ hv₂
                              cases w₁' with
                              | clo _ _ => simp at hs₁
                              | nat m₁ =>
                                  cases w₂' with
                                  | clo _ _ => simp at hs₂
                                  | nat m₂ =>
                                      simp at hs₁ hs₂
                                      subst hs₁; subst hs₂
                                      refine ⟨⟨anfSubst (liftANFSubst σ) body,
                                        .nat (op.eval n₁ n₂) :: env₂, K₂⟩, ?_, ?_⟩
                                      · simp [CEKStep, cekStep, anfSubst, anfCompSubst, hv₁', hv₂']
                                      · exact .mk (liftANFSubst σ) body
                                          (.nat (op.eval n₁ n₂) :: env₁)
                                          (.nat (op.eval n₁ n₂) :: env₂) K₁ K₂
                                          (hEnv.cons (by simp)) hK
          | app v₁ v₂ =>
              cases hv₁ : evalVal env₁ v₁ with
              | none => simp [hv₁] at hs
              | some w₁ =>
                  cases w₁ with
                  | nat _ => simp [hv₁] at hs
                  | clo fb fe₁ =>
                      cases hv₂ : evalVal env₁ v₂ with
                      | none => simp [hv₁, hv₂] at hs
                      | some w₂ =>
                          simp only [hv₁, hv₂, Option.some.injEq] at hs
                          subst hs
                          obtain ⟨w₁', hv₁', hs₁⟩ := (evalVal_subst_sim hEnv v₁).1 _ hv₁
                          obtain ⟨w₂', hv₂', hs₂⟩ := (evalVal_subst_sim hEnv v₂).1 _ hv₂
                          cases w₁' with
                          | nat _ => simp at hs₁
                          | clo fb' fe₂ =>
                              rw [cekValSim_clo] at hs₁
                              rcases hs₁ with ⟨σf, rfl, hEnvf⟩
                              refine ⟨⟨anfSubst (liftANFSubst σf) fb, w₂' :: fe₂,
                                ⟨anfSubst (liftANFSubst σ) body, env₂⟩ :: K₂⟩, ?_, ?_⟩
                              · simp [CEKStep, cekStep, anfSubst, anfCompSubst, hv₁', hv₂']
                              · exact .mk (liftANFSubst σf) fb (w₂ :: fe₁) (w₂' :: fe₂)
                                  (⟨body, env₁⟩ :: K₁)
                                  (⟨anfSubst (liftANFSubst σ) body, env₂⟩ :: K₂)
                                  (hEnvf.cons hs₂)
                                  (List.Forall₂.cons (.mk σ body env₁ env₂ hEnv) hK)
      | if0 v e₁ e₂ =>
          cases hv : evalVal env₁ v with
          | none => simp [hv] at hs
          | some w =>
              cases w with
              | clo _ _ => simp [hv] at hs
              | nat m =>
                  obtain ⟨w', hv', hsim⟩ := (evalVal_subst_sim hEnv v).1 _ hv
                  cases w' with
                  | clo _ _ => simp at hsim
                  | nat m' =>
                      simp at hsim; subst hsim
                      cases m with
                      | zero =>
                          simp only [hv, Option.some.injEq] at hs
                          subst hs
                          exact ⟨⟨anfSubst σ e₁, env₂, K₂⟩,
                                 by simp [CEKStep, cekStep, anfSubst, hv'],
                                 .mk σ e₁ env₁ env₂ K₁ K₂ hEnv hK⟩
                      | succ k =>
                          simp only [hv, Option.some.injEq] at hs
                          subst hs
                          exact ⟨⟨anfSubst σ e₂, env₂, K₂⟩,
                                 by simp [CEKStep, cekStep, anfSubst, hv'],
                                 .mk σ e₂ env₁ env₂ K₁ K₂ hEnv hK⟩
      | tailApp v₁ v₂ =>
          cases hv₁ : evalVal env₁ v₁ with
          | none => simp [hv₁] at hs
          | some w₁ =>
              cases w₁ with
              | nat _ => simp [hv₁] at hs
              | clo fb fe₁ =>
                  cases hv₂ : evalVal env₁ v₂ with
                  | none => simp [hv₁, hv₂] at hs
                  | some w₂ =>
                      simp only [hv₁, hv₂, Option.some.injEq] at hs
                      subst hs
                      obtain ⟨w₁', hv₁', hs₁⟩ := (evalVal_subst_sim hEnv v₁).1 _ hv₁
                      obtain ⟨w₂', hv₂', hs₂⟩ := (evalVal_subst_sim hEnv v₂).1 _ hv₂
                      cases w₁' with
                      | nat _ => simp at hs₁
                      | clo fb' fe₂ =>
                          rw [cekValSim_clo] at hs₁
                          rcases hs₁ with ⟨σf, rfl, hEnvf⟩
                          refine ⟨⟨anfSubst (liftANFSubst σf) fb, w₂' :: fe₂, K₂⟩, ?_, ?_⟩
                          · simp [CEKStep, cekStep, anfSubst, hv₁', hv₂']
                          · exact .mk (liftANFSubst σf) fb (w₂ :: fe₁) (w₂' :: fe₂) K₁ K₂
                              (hEnvf.cons hs₂) hK

/-- Backward lockstep simulation: if `s₁ ~ s₂` and `s₂` steps to `s₂'`, then `s₁` steps in 1 step
to some `s₁'` with `s₁' ~ s₂'`. -/
theorem cekStateSim_step_bwd {s₁ s₂ s₂' : CEKState}
    (h : CEKStateSim s₁ s₂) (hs : CEKStep s₂ s₂') :
    ∃ s₁', CEKStep s₁ s₁' ∧ CEKStateSim s₁' s₂' := by
  have hStep : ∃ s₁', CEKStep s₁ s₁' := by
    cases h with
    | mk σ e env₁ env₂ K₁ K₂ hEnv hK =>
        cases e with
        | ret v =>
            cases hK with
            | nil => simp [CEKStep, cekStep, anfSubst] at hs
            | @cons fr₁ fr₂ rest₁ rest₂ hfr _ =>
                cases hfr with
                | mk σf bf ef₁ ef₂ _ =>
                    cases hv₁ : evalVal env₁ v with
                    | none =>
                        have hv₂ := (evalVal_subst_sim hEnv v).2 hv₁
                        simp [CEKStep, cekStep, anfSubst, hv₂] at hs
                    | some w₁ => exact ⟨⟨bf, w₁ :: ef₁, rest₁⟩, by simp [CEKStep, cekStep, hv₁]⟩
        | letC c body =>
            cases c with
            | val v =>
                cases hv₁ : evalVal env₁ v with
                | none =>
                    have hv₂ := (evalVal_subst_sim hEnv v).2 hv₁
                    simp [CEKStep, cekStep, anfSubst, anfCompSubst, hv₂] at hs
                | some w₁ => exact ⟨⟨body, w₁ :: env₁, K₁⟩, by simp [CEKStep, cekStep, hv₁]⟩
            | binOp op v₁ v₂ =>
                cases hv₁ : evalVal env₁ v₁ with
                | none =>
                    have h' := (evalVal_subst_sim hEnv v₁).2 hv₁
                    simp [CEKStep, cekStep, anfSubst, anfCompSubst, h'] at hs
                | some w₁ =>
                    obtain ⟨w₁', hw₁', hs₁⟩ := (evalVal_subst_sim hEnv v₁).1 w₁ hv₁
                    cases w₁ with
                    | clo _ _ =>
                        cases w₁' with
                        | nat _ => simp at hs₁
                        | clo _ _ => simp [CEKStep, cekStep, anfSubst, anfCompSubst, hw₁'] at hs
                    | nat n₁ =>
                        cases w₁' with
                        | clo _ _ => simp at hs₁
                        | nat m₁ =>
                            cases hv₂ : evalVal env₁ v₂ with
                            | none =>
                                have h' := (evalVal_subst_sim hEnv v₂).2 hv₂
                                simp [CEKStep, cekStep, anfSubst, anfCompSubst, hw₁', h'] at hs
                            | some w₂ =>
                                obtain ⟨w₂', hw₂', hs₂⟩ := (evalVal_subst_sim hEnv v₂).1 w₂ hv₂
                                cases w₂ with
                                | clo _ _ =>
                                    cases w₂' with
                                    | nat _ => simp at hs₂
                                    | clo _ _ =>
                                        simp [CEKStep, cekStep, anfSubst, anfCompSubst,
                                          hw₁', hw₂'] at hs
                                | nat n₂ =>
                                    exact ⟨⟨body, .nat (op.eval n₁ n₂) :: env₁, K₁⟩,
                                           by simp [CEKStep, cekStep, hv₁, hv₂]⟩
            | app v₁ v₂ =>
                cases hv₁ : evalVal env₁ v₁ with
                | none =>
                    have h' := (evalVal_subst_sim hEnv v₁).2 hv₁
                    simp [CEKStep, cekStep, anfSubst, anfCompSubst, h'] at hs
                | some w₁ =>
                    obtain ⟨w₁', hw₁', hs₁⟩ := (evalVal_subst_sim hEnv v₁).1 w₁ hv₁
                    cases w₁ with
                    | nat _ =>
                        cases w₁' with
                        | clo _ _ => simp at hs₁
                        | nat _ => simp [CEKStep, cekStep, anfSubst, anfCompSubst, hw₁'] at hs
                    | clo fb fe₁ =>
                        cases w₁' with
                        | nat _ => simp at hs₁
                        | clo _ _ =>
                            cases hv₂ : evalVal env₁ v₂ with
                            | none =>
                                have h' := (evalVal_subst_sim hEnv v₂).2 hv₂
                                simp [CEKStep, cekStep, anfSubst, anfCompSubst, hw₁', h'] at hs
                            | some w₂ =>
                                exact ⟨⟨fb, w₂ :: fe₁, ⟨body, env₁⟩ :: K₁⟩,
                                       by simp [CEKStep, cekStep, hv₁, hv₂]⟩
        | if0 v e₁ e₂ =>
            cases hv₁ : evalVal env₁ v with
            | none =>
                have h' := (evalVal_subst_sim hEnv v).2 hv₁
                simp [CEKStep, cekStep, anfSubst, h'] at hs
            | some w₁ =>
                obtain ⟨w₁', hw₁', hs₁⟩ := (evalVal_subst_sim hEnv v).1 w₁ hv₁
                cases w₁ with
                | clo _ _ =>
                    cases w₁' with
                    | nat _ => simp at hs₁
                    | clo _ _ => simp [CEKStep, cekStep, anfSubst, hw₁'] at hs
                | nat m =>
                    cases m with
                    | zero => exact ⟨⟨e₁, env₁, K₁⟩, by simp [CEKStep, cekStep, hv₁]⟩
                    | succ k => exact ⟨⟨e₂, env₁, K₁⟩, by simp [CEKStep, cekStep, hv₁]⟩
        | tailApp v₁ v₂ =>
            cases hv₁ : evalVal env₁ v₁ with
            | none =>
                have h' := (evalVal_subst_sim hEnv v₁).2 hv₁
                simp [CEKStep, cekStep, anfSubst, h'] at hs
            | some w₁ =>
                obtain ⟨w₁', hw₁', hs₁⟩ := (evalVal_subst_sim hEnv v₁).1 w₁ hv₁
                cases w₁ with
                | nat _ =>
                    cases w₁' with
                    | clo _ _ => simp at hs₁
                    | nat _ => simp [CEKStep, cekStep, anfSubst, hw₁'] at hs
                | clo fb fe₁ =>
                    cases w₁' with
                    | nat _ => simp at hs₁
                    | clo _ _ =>
                        cases hv₂ : evalVal env₁ v₂ with
                        | none =>
                            have h' := (evalVal_subst_sim hEnv v₂).2 hv₂
                            simp [CEKStep, cekStep, anfSubst, hw₁', h'] at hs
                        | some w₂ =>
                            exact ⟨⟨fb, w₂ :: fe₁, K₁⟩, by simp [CEKStep, cekStep, hv₁, hv₂]⟩
  obtain ⟨s₁', hs₁'⟩ := hStep
  obtain ⟨s₂'', hs₂'', hsim'⟩ := cekStateSim_step_fwd h hs₁'
  have heq := cekStep_det hs hs₂''
  subst heq
  exact ⟨s₁', hs₁', hsim'⟩

/-- Lockstep `k`-step observable equivalence under `CEKStateSim`: simulated states reach the exact
same observable in the exact same number of steps. -/
theorem cekStateSim_reachesIn_iff {k : Nat} {s₁ s₂ : CEKState} {n : Nat}
    (h : CEKStateSim s₁ s₂) :
    CEKReachesIn k s₁ n ↔ CEKReachesIn k s₂ n := by
  induction k generalizing s₁ s₂ with
  | zero =>
      constructor
      · rintro ⟨s₁', hs₁', ho⟩
        cases hs₁'
        exact ⟨s₂, .zero s₂, (cekStateSim_observable h).symm.trans ho⟩
      · rintro ⟨s₂', hs₂', ho⟩
        cases hs₂'
        exact ⟨s₁, .zero s₁, (cekStateSim_observable h).trans ho⟩
  | succ k ih =>
      constructor
      · rintro ⟨s₁f, hs₁, ho⟩
        cases hs₁ with
        | succ hstep hs₁' =>
            obtain ⟨s₂', hstep₂, hsim'⟩ := cekStateSim_step_fwd h hstep
            obtain ⟨s₂f, hs₂', ho₂⟩ := (ih hsim').mp ⟨s₁f, hs₁', ho⟩
            exact ⟨s₂f, .succ hstep₂ hs₂', ho₂⟩
      · rintro ⟨s₂f, hs₂, ho⟩
        cases hs₂ with
        | succ hstep hs₂' =>
            obtain ⟨s₁', hstep₁, hsim'⟩ := cekStateSim_step_bwd h hstep
            obtain ⟨s₁f, hs₁', ho₁⟩ := (ih hsim').mpr ⟨s₂f, hs₂', ho⟩
            exact ⟨s₁f, .succ hstep₁ hs₁', ho₁⟩

/-- Stack reflexivity under `StackSim`. -/
theorem stackSim_refl (K : List CEKFrame) : StackSim K K := by
  induction K with
  | nil => exact .nil
  | cons fr rest ih =>
      refine List.Forall₂.cons ?_ ih
      rcases fr with ⟨b, env⟩
      have heq : anfSubst (liftANFSubst ANFVal.var) b = b := by
        rw [anfSubst_congr liftANFSubst_var, anfSubst_var]
      have hEnv : EnvSim ANFVal.var env env :=
        ⟨fun i v hi => ⟨v, hi, CEKValSim.refl v⟩, fun _ hi => hi⟩
      have hfr := FrameSim.mk ANFVal.var b env env hEnv
      rwa [heq] at hfr

/-- Environment weakening corollary for `CEK`: shifting `e` by `shiftRen d c` when inserting `extra`
values (of length `d`) at offset `c` preserves exact `k`-step reachability. -/
theorem cek_shift_reachesIn_iff {k d : Nat} {e : ANFExpr}
    {pre extra post : List CEKVal} {K : List CEKFrame} {n : Nat}
    (hd : extra.length = d) :
    CEKReachesIn k ⟨e, pre ++ post, K⟩ n ↔
      CEKReachesIn k ⟨anfShift d pre.length e, pre ++ extra ++ post, K⟩ n := by
  have hsh : anfShift d pre.length e = anfSubst (fun i => .var (shiftRen d pre.length i)) e := by
    simp only [anfShift, anfRename_eq_subst]
  rw [hsh]
  have hEnv : EnvSim (fun i => .var (shiftRen d pre.length i))
      (pre ++ post) (pre ++ extra ++ post) := by
    have hlookup : ∀ i, (pre ++ extra ++ post)[shiftRen d pre.length i]? = (pre ++ post)[i]? := by
      intro i
      simp only [shiftRen]
      by_cases hlt : i < pre.length
      · simp only [hlt, ↓reduceIte]
        rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · simp only [hlt, ↓reduceIte]
        have hge : pre.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge]
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)]
        congr 1; omega
    refine ⟨?_, ?_⟩
    · intro i v hi
      refine ⟨v, ?_, CEKValSim.refl v⟩
      change (pre ++ extra ++ post)[shiftRen d pre.length i]? = some v
      rw [hlookup]; exact hi
    · intro i hi
      change (pre ++ extra ++ post)[shiftRen d pre.length i]? = none
      rw [hlookup]; exact hi
  exact cekStateSim_reachesIn_iff
    (.mk _ e (pre ++ post) (pre ++ extra ++ post) K K hEnv (stackSim_refl K))

end PNP.FSDF93ANFSyntaxAndCEKCore

