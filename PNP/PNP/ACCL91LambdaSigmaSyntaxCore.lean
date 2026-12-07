/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

set_option autoImplicit false

/-!
# Abadi–Cardelli–Curien–Lévy (1991) `λσ`-Calculus Syntax, Rewrite Systems, & Evaluator

This module formalizes the mutually inductive syntax, rewrite systems (`σ`, `σ_SP`, and `λσ`),
pure de Bruijn `λ`-term embedding, and canonical meta-level substitution evaluator of Martín Abadi,
Luca Cardelli, Pierre-Louis Curien, and Jean-Jacques Lévy, *"Explicit substitutions"*, *Journal of
Functional Programming* **1**(4):375–416 (October 1991), `doi:10.1017/s0956796800000186`
(preliminary version POPL 1990).

## Main Definitions and Results

1. **Mutually Inductive `λσ`-Calculus (`LTerm`, `LSubst`):**
   - Terms `LTerm`: `one` (`1`, de Bruijn index `0`), `app a b` (`a b`), `lam a` (`λ a`), and
     explicit closure `clos a s` (`a[s]`).
   - Explicit substitutions `LSubst`: `id`, `shift` (`↑`), `cons a s` (`a · s`), and
     `comp s t` (`s ∘ t`).
   - Exact structural size (`termSize`, `substSize`) and right-associated shift chains
     (`shiftChain`, `shiftPow`, `embedVar`).
2. **Pure de Bruijn `λ`-Terms (`PureTerm`) & Capture-Avoiding Substitution:**
   - Standard de Bruijn `λ`-terms (`var`, `app`, `lam`), renaming (`renPure`), simultaneous
     capture-avoiding substitution (`substPure`), single-variable substitution (`subst0`),
     algebraic composition laws (`renPure_comp`, `substPure_renPure`, `renPure_substPure`,
     `substPure_comp`), and injective embedding `embedPure : PureTerm → LTerm` (`embedPure_inj`).
3. **Exact ACCL (1991) Rewrite Systems (`σ`, `σ_SP`, and `λσ`):**
   - Core 10-rule `σ`-calculus (`SigmaStepT`, `SigmaStepS`):
     - Term rules: `VarId` (`1[id] → 1`), `VarCons` (`1[a · s] → a`), `App`
       (`(a b)[s] → (a[s]) (b[s])`), `Abs` (`(λ a)[s] → λ (a[1 · (s ∘ ↑)])`), and `Clos`
       (`(a[s])[t] → a[s ∘ t]`).
     - Substitution rules: `IdL` (`id ∘ s → s`), `ShiftId` (`↑ ∘ id → ↑`), `ShiftCons`
       (`↑ ∘ (a · s) → s`), `Map` (`(a · s) ∘ t → (a[t]) · (s ∘ t)`), and `Ass`
       (`(s ∘ t) ∘ u → s ∘ (t ∘ u)`).
   - Extended `σ_SP`-calculus (`SigmaSPStepT`, `SigmaSPStepS`) adding `IdR` (`s ∘ id → s`),
     `VarShift` (`1 · ↑ → id`), and `SCons` (`1[s] · (↑ ∘ s) → s`), with an explicit separation
     witness (`sigma_vs_sigmaSP_separation`: `1 · ↑` is `σ`-normal yet reduces to `id` in `σ_SP`).
   - Full 11-rule `λσ`-calculus (`LambdaSigmaStepT`, `LambdaSigmaStepS`) adding `Beta`
     (`(λ a) b → a[b · id]`) to `σ`.
   - Exact structural characterization of `σ`-normal forms on ground terms:
     `sigmaNormalT_iff_isPureTerm : SigmaNormalT t ↔ IsPureTerm t`.
4. **Canonical Meta-Level Evaluator (`evalSigma`, `evalSubst`, `nfSigma`):**
   - Evaluates any `LTerm` (resp. `LSubst`) under a `PureTerm` environment `Nat → PureTerm`,
     yielding `nfSigma t := evalSigma t envId`.
   - Proves `evalSigma_embedPure`, `nfSigma_embedPure`, `evalSigma_substPure`, and full semantic
     invariance under both `σ` (`evalSigma_invariant_sigma`) and `σ_SP`
     (`evalSigma_invariant_sigmaSP`).

## Prior Art Credit

Explicit substitutions and the `λσ`-calculus were introduced by M. Abadi, L. Cardelli,
P.-L. Curien, and J.-J. Lévy (POPL 1990; *JFP* **1**(4):375–416, 1991,
`doi:10.1017/s0956796800000186`), with confluence on closed vs. open terms analyzed by
P.-L. Curien, T. Hardin, and J.-J. Lévy (*JACM* 1996), non-preservation of strong normalization
demonstrated by P.-A. Melliès (TLCA 1995), and broad surveys by D. Kesner (CSL 2007). Explicit
substitution algebras have been extensively mechanized in Coq, Agda, Isabelle/HOL, and Lean
(including the `Autosubst` / `Autosubst 2` frameworks of Schäfer, Tebbi, Smolka, and Stark).
-/

namespace PNP.ACCL91LambdaSigmaSyntaxCore

/-! ## Section 1: Mutually Inductive `λσ`-Calculus Syntax -/

mutual
  /-- Terms of the Abadi–Cardelli–Curien–Lévy `λσ`-calculus:
  de Bruijn variable `1` (`one`), application (`app`), abstraction (`lam`), and explicit closure
  `a[s]` (`clos`). -/
  inductive LTerm : Type
    | one : LTerm
    | app : LTerm → LTerm → LTerm
    | lam : LTerm → LTerm
    | clos : LTerm → LSubst → LTerm
    deriving Repr, DecidableEq

  /-- Explicit substitutions of the `λσ`-calculus:
  identity (`id`), shift `↑` (`shift`), cons `a · s` (`cons`), and composition `s ∘ t`
  (`comp`). -/
  inductive LSubst : Type
    | id : LSubst
    | shift : LSubst
    | cons : LTerm → LSubst → LSubst
    | comp : LSubst → LSubst → LSubst
    deriving Repr, DecidableEq
end

mutual
  /-- Structural AST node count of a `λσ`-term (always `≥ 1`). -/
  def termSize : LTerm → Nat
    | .one => 1
    | .app a b => termSize a + termSize b + 1
    | .lam a => termSize a + 1
    | .clos a s => termSize a + substSize s + 1

  /-- Structural AST node count of an explicit substitution (always `≥ 1`). -/
  def substSize : LSubst → Nat
    | .id => 1
    | .shift => 1
    | .cons a s => termSize a + substSize s + 1
    | .comp s t => substSize s + substSize t + 1
end

/-- Every `LTerm` has positive structural size. -/
theorem termSize_pos (a : LTerm) : 0 < termSize a := by
  cases a <;> simp [termSize]

/-- Every `LSubst` has positive structural size. -/
theorem substSize_pos (s : LSubst) : 0 < substSize s := by
  cases s <;> simp [substSize]

/-- Right-associated non-empty shift chain `↑^{n+1}`:
`shiftChain 0 = ↑` and `shiftChain (n + 1) = ↑ ∘ shiftChain n`. -/
def shiftChain : Nat → LSubst
  | 0 => .shift
  | n + 1 => .comp .shift (shiftChain n)

/-- Right-associated shift power `↑^n`:
`shiftPow 0 = id` and `shiftPow (n + 1) = shiftChain n`. -/
def shiftPow : Nat → LSubst
  | 0 => .id
  | n + 1 => shiftChain n

/-- Canonical encoding of de Bruijn index `n` inside `LTerm`:
index `0` is `1` (`one`), and index `n + 1` is `1[↑^{n+1}]` (`clos one (shiftChain n)`). -/
def embedVar : Nat → LTerm
  | 0 => .one
  | n + 1 => .clos .one (shiftChain n)

/-- `shiftChain` is injective on shift counts. -/
theorem shiftChain_inj {m n : Nat} (h : shiftChain m = shiftChain n) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ k => simp [shiftChain] at h
  | succ m ih =>
      cases n with
      | zero => simp [shiftChain] at h
      | succ k =>
          simp only [shiftChain, LSubst.comp.injEq, true_and] at h
          exact congrArg Nat.succ (ih h)

/-- `embedVar` is injective on de Bruijn indices. -/
theorem embedVar_inj {m n : Nat} (h : embedVar m = embedVar n) : m = n := by
  cases m with
  | zero =>
      cases n with
      | zero => rfl
      | succ k => simp [embedVar] at h
  | succ m =>
      cases n with
      | zero => simp [embedVar] at h
      | succ k =>
          simp only [embedVar, LTerm.clos.injEq, true_and] at h
          exact congrArg Nat.succ (shiftChain_inj h)

/-! ## Section 2: Pure de Bruijn `λ`-Terms & Capture-Avoiding Substitution -/

/-- Standard pure de Bruijn `λ`-terms without explicit substitutions. -/
inductive PureTerm : Type
  | var : Nat → PureTerm
  | app : PureTerm → PureTerm → PureTerm
  | lam : PureTerm → PureTerm
  deriving Repr, DecidableEq

/-- Lift a variable renaming `ξ : Nat → Nat` under one `λ`-binder:
`0 ↦ 0` and `(n + 1) ↦ ξ n + 1`. -/
def liftRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

/-- Apply a de Bruijn variable renaming `ξ : Nat → Nat` to a pure `λ`-term. -/
def renPure (ξ : Nat → Nat) : PureTerm → PureTerm
  | .var n => .var (ξ n)
  | .app M N => .app (renPure ξ M) (renPure ξ N)
  | .lam M => .lam (renPure (liftRen ξ) M)

/-- Pointwise extensionality of `liftRen`. -/
theorem liftRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ n, liftRen ξ₁ n = liftRen ξ₂ n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

/-- Pointwise extensionality of `renPure`. -/
theorem renPure_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ n, ξ₁ n = ξ₂ n) (M : PureTerm) :
    renPure ξ₁ M = renPure ξ₂ M := by
  induction M generalizing ξ₁ ξ₂ with
  | var n => simp [renPure, h n]
  | app M N ihM ihN => simp [renPure, ihM h, ihN h]
  | lam M ih => simp [renPure, ih (liftRen_ext h)]

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id : ∀ n, liftRen id n = n
  | 0 => rfl
  | _ + 1 => rfl

/-- Renaming by the identity function leaves every pure term unchanged. -/
theorem renPure_id (M : PureTerm) : renPure id M = M := by
  induction M with
  | var n => rfl
  | app M N ihM ihN => simp [renPure, ihM, ihN]
  | lam M ih =>
      simp only [renPure]
      have h1 : renPure (liftRen id) M = renPure id M := renPure_ext liftRen_id M
      rw [h1, ih]

/-- Lifting commutes with renaming composition. -/
theorem liftRen_comp (ξ₁ ξ₂ : Nat → Nat) :
    ∀ n, liftRen (fun k => ξ₁ (ξ₂ k)) n = liftRen ξ₁ (liftRen ξ₂ n)
  | 0 => rfl
  | _ + 1 => rfl

/-- Composition law for pure term renamings. -/
theorem renPure_comp (ξ₁ ξ₂ : Nat → Nat) (M : PureTerm) :
    renPure ξ₁ (renPure ξ₂ M) = renPure (fun k => ξ₁ (ξ₂ k)) M := by
  induction M generalizing ξ₁ ξ₂ with
  | var n => rfl
  | app M N ihM ihN => simp [renPure, ihM, ihN]
  | lam M ih =>
      simp only [renPure]
      rw [ih]
      exact congrArg PureTerm.lam (renPure_ext (fun k => (liftRen_comp ξ₁ ξ₂ k).symm) M)

/-- Identity substitution environment mapping each de Bruijn index `n` to `PureTerm.var n`. -/
def envId : Nat → PureTerm := PureTerm.var

/-- Cons a pure term `M` onto the head of a substitution environment `ρ`. -/
def envCons (M : PureTerm) (ρ : Nat → PureTerm) : Nat → PureTerm
  | 0 => M
  | n + 1 => ρ n

/-- Shift a substitution environment `ρ` by one index (`n ↦ ρ (n + 1)`). -/
def envShift (ρ : Nat → PureTerm) : Nat → PureTerm := fun n => ρ (n + 1)

/-- Lift a substitution environment `ρ` under one `λ`-binder:
`0 ↦ var 0` and `(n + 1) ↦ renPure (· + 1) (ρ n)`. -/
def liftEnv (ρ : Nat → PureTerm) : Nat → PureTerm :=
  envCons (.var 0) (fun n => renPure (· + 1) (ρ n))

/-- Simultaneous capture-avoiding substitution on pure de Bruijn `λ`-terms. -/
def substPure (ρ : Nat → PureTerm) : PureTerm → PureTerm
  | .var n => ρ n
  | .app M N => .app (substPure ρ M) (substPure ρ N)
  | .lam M => .lam (substPure (liftEnv ρ) M)

/-- Standard single-variable de Bruijn substitution `M[0 := N]`. -/
def subst0 (M N : PureTerm) : PureTerm :=
  substPure (envCons N envId) M

/-- Pointwise extensionality of `liftEnv`. -/
theorem liftEnv_ext {ρ₁ ρ₂ : Nat → PureTerm} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, liftEnv ρ₁ n = liftEnv ρ₂ n
  | 0 => rfl
  | n + 1 => by simp [liftEnv, envCons, h n]

/-- Pointwise extensionality of `substPure`. -/
theorem substPure_ext {ρ₁ ρ₂ : Nat → PureTerm} (h : ∀ n, ρ₁ n = ρ₂ n) (M : PureTerm) :
    substPure ρ₁ M = substPure ρ₂ M := by
  induction M generalizing ρ₁ ρ₂ with
  | var n => exact h n
  | app M N ihM ihN => simp [substPure, ihM h, ihN h]
  | lam M ih => simp [substPure, ih (liftEnv_ext h)]

/-- Lifting the identity environment yields the identity environment. -/
theorem liftEnv_id : ∀ n, liftEnv envId n = envId n
  | 0 => rfl
  | _ + 1 => rfl

/-- Substituting with the identity environment leaves every pure term unchanged. -/
theorem substPure_id (M : PureTerm) : substPure envId M = M := by
  induction M with
  | var n => rfl
  | app M N ihM ihN => simp [substPure, ihM, ihN]
  | lam M ih =>
      simp only [substPure]
      rw [substPure_ext liftEnv_id, ih]

/-- Substituting after renaming collapses into a single substitution. -/
theorem substPure_renPure (ρ : Nat → PureTerm) (ξ : Nat → Nat) (M : PureTerm) :
    substPure ρ (renPure ξ M) = substPure (fun n => ρ (ξ n)) M := by
  induction M generalizing ρ ξ with
  | var n => rfl
  | app M N ihM ihN => simp [renPure, substPure, ihM, ihN]
  | lam M ih =>
      simp only [renPure, substPure]
      rw [ih]
      apply congrArg PureTerm.lam
      apply substPure_ext
      intro k
      cases k with
      | zero => rfl
      | succ n => rfl

/-- Renaming after substituting pushes the renaming pointwise into the environment. -/
theorem renPure_substPure (ξ : Nat → Nat) (ρ : Nat → PureTerm) (M : PureTerm) :
    renPure ξ (substPure ρ M) = substPure (fun n => renPure ξ (ρ n)) M := by
  induction M generalizing ξ ρ with
  | var n => rfl
  | app M N ihM ihN => simp [renPure, substPure, ihM, ihN]
  | lam M ih =>
      simp only [renPure, substPure]
      rw [ih]
      apply congrArg PureTerm.lam
      apply substPure_ext
      intro k
      cases k with
      | zero => rfl
      | succ n =>
          simp only [liftEnv, envCons]
          rw [renPure_comp, renPure_comp]
          exact renPure_ext (fun _ => rfl) (ρ n)

/-- Composition law for simultaneous capture-avoiding substitution on pure `λ`-terms. -/
theorem substPure_comp (τ ρ : Nat → PureTerm) (M : PureTerm) :
    substPure τ (substPure ρ M) = substPure (fun n => substPure τ (ρ n)) M := by
  induction M generalizing τ ρ with
  | var n => rfl
  | app M N ihM ihN => simp [substPure, ihM, ihN]
  | lam M ih =>
      simp only [substPure]
      rw [ih]
      apply congrArg PureTerm.lam
      apply substPure_ext
      intro k
      cases k with
      | zero => rfl
      | succ n =>
          simp only [liftEnv, envCons]
          rw [substPure_renPure, renPure_substPure]
          exact substPure_ext (fun _ => rfl) (ρ n)

/-- Substituting a single argument `N` into a lifted environment `liftEnv ρ` yields
`envCons N ρ`. -/
theorem subst0_liftEnv (ρ : Nat → PureTerm) (M N : PureTerm) :
    subst0 (substPure (liftEnv ρ) M) N = substPure (envCons N ρ) M := by
  unfold subst0
  rw [substPure_comp]
  apply substPure_ext
  intro k
  cases k with
  | zero => rfl
  | succ n =>
      simp only [liftEnv, envCons]
      rw [substPure_renPure]
      exact substPure_id (ρ n)

/-- Canonical embedding of pure de Bruijn `λ`-terms into `λσ`-terms. -/
def embedPure : PureTerm → LTerm
  | .var n => embedVar n
  | .app M N => .app (embedPure M) (embedPure N)
  | .lam M => .lam (embedPure M)

/-- `embedPure` is injective: distinct pure de Bruijn `λ`-terms embed to distinct `LTerm`s. -/
theorem embedPure_inj {M N : PureTerm} (h : embedPure M = embedPure N) : M = N := by
  induction M generalizing N with
  | var m =>
      cases N with
      | var n => exact congrArg PureTerm.var (embedVar_inj h)
      | app _ _ => cases m <;> simp [embedPure, embedVar] at h
      | lam _ => cases m <;> simp [embedPure, embedVar] at h
  | app M₁ M₂ ih₁ ih₂ =>
      cases N with
      | var n => cases n <;> simp [embedPure, embedVar] at h
      | app N₁ N₂ =>
          simp only [embedPure, LTerm.app.injEq] at h
          rw [ih₁ h.1, ih₂ h.2]
      | lam _ => simp [embedPure] at h
  | lam M ih =>
      cases N with
      | var n => cases n <;> simp [embedPure, embedVar] at h
      | app _ _ => simp [embedPure] at h
      | lam N =>
          simp only [embedPure, LTerm.lam.injEq] at h
          rw [ih h]

/-- Predicate characterizing right-associated non-empty shift chains `↑^{k+1}`. -/
def IsShiftChain (s : LSubst) : Prop :=
  ∃ k : Nat, s = shiftChain k

/-- Computable Boolean recognizer for right-associated shift chains `↑^{k+1}`. -/
def isShiftChain : LSubst → Bool
  | .shift => true
  | .comp .shift s => isShiftChain s
  | _ => false

/-- `isShiftChain s = true` iff `IsShiftChain s`. -/
theorem isShiftChain_iff (s : LSubst) : isShiftChain s = true ↔ IsShiftChain s := by
  cases s with
  | id =>
      constructor
      · intro h; simp [isShiftChain] at h
      · rintro ⟨k, hk⟩; cases k <;> simp [shiftChain] at hk
  | shift =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; rfl
  | cons a s =>
      constructor
      · intro h; simp [isShiftChain] at h
      · rintro ⟨k, hk⟩; cases k <;> simp [shiftChain] at hk
  | comp s t =>
      cases s with
      | shift =>
          simp only [isShiftChain]
          rw [isShiftChain_iff t]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp [shiftChain] at hk
            | succ k =>
                simp only [shiftChain, LSubst.comp.injEq, true_and] at hk
                exact ⟨k, hk⟩
      | id =>
          constructor
          · intro h; simp [isShiftChain] at h
          · rintro ⟨k, hk⟩; cases k <;> simp [shiftChain] at hk
      | cons _ _ =>
          constructor
          · intro h; simp [isShiftChain] at h
          · rintro ⟨k, hk⟩; cases k <;> simp [shiftChain] at hk
      | comp _ _ =>
          constructor
          · intro h; simp [isShiftChain] at h
          · rintro ⟨k, hk⟩; cases k <;> simp [shiftChain] at hk

/-- Predicate characterizing pure de Bruijn `λ`-terms embedded inside `LTerm`. -/
def IsPureTerm (t : LTerm) : Prop :=
  ∃ M : PureTerm, t = embedPure M

/-- Computable Boolean recognizer for pure de Bruijn `λ`-terms inside `LTerm`. -/
def isPureTerm : LTerm → Bool
  | .one => true
  | .app a b => isPureTerm a && isPureTerm b
  | .lam a => isPureTerm a
  | .clos .one s => isShiftChain s
  | .clos _ _ => false

/-- `isPureTerm t = true` iff `IsPureTerm t`. -/
theorem isPureTerm_iff (t : LTerm) : isPureTerm t = true ↔ IsPureTerm t := by
  cases t with
  | one =>
      constructor
      · intro _; exact ⟨.var 0, rfl⟩
      · intro _; rfl
  | app a b =>
      simp only [isPureTerm, Bool.and_eq_true]
      rw [isPureTerm_iff a, isPureTerm_iff b]
      constructor
      · rintro ⟨⟨M, rfl⟩, ⟨N, rfl⟩⟩; exact ⟨.app M N, rfl⟩
      · rintro ⟨P, hP⟩
        cases P with
        | var n => cases n <;> simp [embedPure, embedVar] at hP
        | app M N =>
            simp only [embedPure, LTerm.app.injEq] at hP
            exact ⟨⟨M, hP.1⟩, ⟨N, hP.2⟩⟩
        | lam _ => simp [embedPure] at hP
  | lam a =>
      simp only [isPureTerm]
      rw [isPureTerm_iff a]
      constructor
      · rintro ⟨M, rfl⟩; exact ⟨.lam M, rfl⟩
      · rintro ⟨P, hP⟩
        cases P with
        | var n => cases n <;> simp [embedPure, embedVar] at hP
        | app _ _ => simp [embedPure] at hP
        | lam M =>
            simp only [embedPure, LTerm.lam.injEq] at hP
            exact ⟨M, hP⟩
  | clos a s =>
      cases a with
      | one =>
          simp only [isPureTerm]
          rw [isShiftChain_iff]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨.var (k + 1), rfl⟩
          · rintro ⟨P, hP⟩
            cases P with
            | var n =>
                cases n with
                | zero => simp [embedPure, embedVar] at hP
                | succ k =>
                    simp only [embedPure, embedVar, LTerm.clos.injEq, true_and] at hP
                    exact ⟨k, hP⟩
            | app _ _ => simp [embedPure] at hP
            | lam _ => simp [embedPure] at hP
      | app _ _ =>
          constructor
          · intro h; simp [isPureTerm] at h
          · rintro ⟨P, hP⟩
            cases P with
            | var n => cases n <;> simp [embedPure, embedVar] at hP
            | app _ _ => simp [embedPure] at hP
            | lam _ => simp [embedPure] at hP
      | lam _ =>
          constructor
          · intro h; simp [isPureTerm] at h
          · rintro ⟨P, hP⟩
            cases P with
            | var n => cases n <;> simp [embedPure, embedVar] at hP
            | app _ _ => simp [embedPure] at hP
            | lam _ => simp [embedPure] at hP
      | clos _ _ =>
          constructor
          · intro h; simp [isPureTerm] at h
          · rintro ⟨P, hP⟩
            cases P with
            | var n => cases n <;> simp [embedPure, embedVar] at hP
            | app _ _ => simp [embedPure] at hP
            | lam _ => simp [embedPure] at hP

/-- Every `embedPure M` satisfies `IsPureTerm`. -/
theorem isPureTerm_embedPure (M : PureTerm) : IsPureTerm (embedPure M) :=
  ⟨M, rfl⟩

/-! ## Section 3: Exact ACCL (1991) Rewrite Systems (`σ`, `σ_SP`, and `λσ`) -/

mutual
  /-- One-step reduction in the 10-rule `σ`-calculus on `LTerm`:
  rules `VarId`, `VarCons`, `App`, `Abs`, `Clos`, plus contextual congruence rules. -/
  inductive SigmaStepT : LTerm → LTerm → Prop
    | varId : SigmaStepT (.clos .one .id) .one
    | varCons (a : LTerm) (s : LSubst) : SigmaStepT (.clos .one (.cons a s)) a
    | appDist (a b : LTerm) (s : LSubst) :
        SigmaStepT (.clos (.app a b) s) (.app (.clos a s) (.clos b s))
    | absDist (a : LTerm) (s : LSubst) :
        SigmaStepT (.clos (.lam a) s) (.lam (.clos a (.cons .one (.comp s .shift))))
    | closComp (a : LTerm) (s t : LSubst) :
        SigmaStepT (.clos (.clos a s) t) (.clos a (.comp s t))
    | appL {a a' : LTerm} (b : LTerm) : SigmaStepT a a' → SigmaStepT (.app a b) (.app a' b)
    | appR (a : LTerm) {b b' : LTerm} : SigmaStepT b b' → SigmaStepT (.app a b) (.app a b')
    | lam {a a' : LTerm} : SigmaStepT a a' → SigmaStepT (.lam a) (.lam a')
    | closL {a a' : LTerm} (s : LSubst) : SigmaStepT a a' → SigmaStepT (.clos a s) (.clos a' s)
    | closR (a : LTerm) {s s' : LSubst} : SigmaStepS s s' → SigmaStepT (.clos a s) (.clos a s')

  /-- One-step reduction in the 10-rule `σ`-calculus on `LSubst`:
  rules `IdL`, `ShiftId`, `ShiftCons`, `Map`, `Ass`, plus contextual congruence rules. -/
  inductive SigmaStepS : LSubst → LSubst → Prop
    | idL (s : LSubst) : SigmaStepS (.comp .id s) s
    | shiftId : SigmaStepS (.comp .shift .id) .shift
    | shiftCons (a : LTerm) (s : LSubst) : SigmaStepS (.comp .shift (.cons a s)) s
    | mapCons (a : LTerm) (s t : LSubst) :
        SigmaStepS (.comp (.cons a s) t) (.cons (.clos a t) (.comp s t))
    | assComp (s t u : LSubst) :
        SigmaStepS (.comp (.comp s t) u) (.comp s (.comp t u))
    | consL {a a' : LTerm} (s : LSubst) : SigmaStepT a a' → SigmaStepS (.cons a s) (.cons a' s)
    | consR (a : LTerm) {s s' : LSubst} : SigmaStepS s s' → SigmaStepS (.cons a s) (.cons a s')
    | compL {s s' : LSubst} (t : LSubst) : SigmaStepS s s' → SigmaStepS (.comp s t) (.comp s' t)
    | compR (s : LSubst) {t t' : LSubst} : SigmaStepS t t' → SigmaStepS (.comp s t) (.comp s t')
end

/-- Reflexive-transitive closure of `SigmaStepT` (`→_σ*` on terms). -/
inductive SigmaStarT : LTerm → LTerm → Prop
  | refl (a : LTerm) : SigmaStarT a a
  | head {a b c : LTerm} : SigmaStepT a b → SigmaStarT b c → SigmaStarT a c

/-- Reflexive-transitive closure of `SigmaStepS` (`→_σ*` on substitutions). -/
inductive SigmaStarS : LSubst → LSubst → Prop
  | refl (s : LSubst) : SigmaStarS s s
  | head {s t u : LSubst} : SigmaStepS s t → SigmaStarS t u → SigmaStarS s u

/-- Single-step lift into `SigmaStarT`. -/
theorem SigmaStarT.single {a b : LTerm} (h : SigmaStepT a b) : SigmaStarT a b :=
  .head h (.refl b)

/-- Single-step lift into `SigmaStarS`. -/
theorem SigmaStarS.single {s t : LSubst} (h : SigmaStepS s t) : SigmaStarS s t :=
  .head h (.refl t)

/-- Transitivity of `SigmaStarT`. -/
theorem SigmaStarT.trans {a b c : LTerm} (h₁ : SigmaStarT a b) (h₂ : SigmaStarT b c) :
    SigmaStarT a c := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

/-- Transitivity of `SigmaStarS`. -/
theorem SigmaStarS.trans {s t u : LSubst} (h₁ : SigmaStarS s t) (h₂ : SigmaStarS t u) :
    SigmaStarS s u := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

/-- Congruence of `SigmaStarT` in the left argument of `app`. -/
theorem sigmaStarT_appL {a a' : LTerm} (b : LTerm) (h : SigmaStarT a a') :
    SigmaStarT (.app a b) (.app a' b) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appL b step) ih

/-- Congruence of `SigmaStarT` in the right argument of `app`. -/
theorem sigmaStarT_appR (a : LTerm) {b b' : LTerm} (h : SigmaStarT b b') :
    SigmaStarT (.app a b) (.app a b') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appR a step) ih

/-- Combined congruence of `SigmaStarT` in both arguments of `app`. -/
theorem sigmaStarT_app {a a' b b' : LTerm} (ha : SigmaStarT a a') (hb : SigmaStarT b b') :
    SigmaStarT (.app a b) (.app a' b') :=
  (sigmaStarT_appL b ha).trans (sigmaStarT_appR a' hb)

/-- Congruence of `SigmaStarT` under `lam`. -/
theorem sigmaStarT_lam {a a' : LTerm} (h : SigmaStarT a a') :
    SigmaStarT (.lam a) (.lam a') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.lam step) ih

/-- Congruence of `SigmaStarT` in the term argument of `clos`. -/
theorem sigmaStarT_closL {a a' : LTerm} (s : LSubst) (h : SigmaStarT a a') :
    SigmaStarT (.clos a s) (.clos a' s) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.closL s step) ih

/-- Congruence of `SigmaStarT` in the substitution argument of `clos`. -/
theorem sigmaStarT_closR (a : LTerm) {s s' : LSubst} (h : SigmaStarS s s') :
    SigmaStarT (.clos a s) (.clos a s') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.closR a step) ih

/-- Combined congruence of `SigmaStarT` in both arguments of `clos`. -/
theorem sigmaStarT_clos {a a' : LTerm} {s s' : LSubst}
    (ha : SigmaStarT a a') (hs : SigmaStarS s s') :
    SigmaStarT (.clos a s) (.clos a' s') :=
  (sigmaStarT_closL s ha).trans (sigmaStarT_closR a' hs)

/-- Congruence of `SigmaStarS` in the head term of `cons`. -/
theorem sigmaStarS_consL {a a' : LTerm} (s : LSubst) (h : SigmaStarT a a') :
    SigmaStarS (.cons a s) (.cons a' s) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.consL s step) ih

/-- Congruence of `SigmaStarS` in the tail substitution of `cons`. -/
theorem sigmaStarS_consR (a : LTerm) {s s' : LSubst} (h : SigmaStarS s s') :
    SigmaStarS (.cons a s) (.cons a s') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.consR a step) ih

/-- Combined congruence of `SigmaStarS` in both arguments of `cons`. -/
theorem sigmaStarS_cons {a a' : LTerm} {s s' : LSubst}
    (ha : SigmaStarT a a') (hs : SigmaStarS s s') :
    SigmaStarS (.cons a s) (.cons a' s') :=
  (sigmaStarS_consL s ha).trans (sigmaStarS_consR a' hs)

/-- Congruence of `SigmaStarS` in the left argument of `comp`. -/
theorem sigmaStarS_compL {s s' : LSubst} (t : LSubst) (h : SigmaStarS s s') :
    SigmaStarS (.comp s t) (.comp s' t) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.compL t step) ih

/-- Congruence of `SigmaStarS` in the right argument of `comp`. -/
theorem sigmaStarS_compR (s : LSubst) {t t' : LSubst} (h : SigmaStarS t t') :
    SigmaStarS (.comp s t) (.comp s t') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.compR s step) ih

/-- Combined congruence of `SigmaStarS` in both arguments of `comp`. -/
theorem sigmaStarS_comp {s s' t t' : LSubst}
    (hs : SigmaStarS s s') (ht : SigmaStarS t t') :
    SigmaStarS (.comp s t) (.comp s' t') :=
  (sigmaStarS_compL t hs).trans (sigmaStarS_compR s' ht)

/-- A term `a` is `σ`-normal if no `SigmaStepT` applies to it. -/
def SigmaNormalT (a : LTerm) : Prop :=
  ∀ a', ¬ SigmaStepT a a'

/-- A substitution `s` is `σ`-normal if no `SigmaStepS` applies to it. -/
def SigmaNormalS (s : LSubst) : Prop :=
  ∀ s', ¬ SigmaStepS s s'

/-- Every right-associated shift chain `↑^{k+1}` is `σ`-normal. -/
theorem shiftChain_normalS (k : Nat) : SigmaNormalS (shiftChain k) := by
  induction k with
  | zero =>
      intro s' h
      cases h
  | succ k ih =>
      intro s' h
      cases k with
      | zero =>
          cases h with
          | compL _ hL => cases hL
          | compR _ hR => cases hR
      | succ k =>
          cases h with
          | compL _ hL => cases hL
          | compR _ hR => exact ih _ hR

/-- Every embedded pure de Bruijn `λ`-term is `σ`-normal. -/
theorem embedPure_normalT (M : PureTerm) : SigmaNormalT (embedPure M) := by
  induction M with
  | var n =>
      cases n with
      | zero =>
          intro a' h; cases h
      | succ k =>
          intro a' h
          cases k with
          | zero =>
              cases h with
              | closL _ hL => cases hL
              | closR _ hR => cases hR
          | succ k =>
              cases h with
              | closL _ hL => cases hL
              | closR _ hR => exact shiftChain_normalS (k + 1) _ hR
  | app M N ihM ihN =>
      intro a' h
      cases h with
      | appL _ hL => exact ihM _ hL
      | appR _ hR => exact ihN _ hR
  | lam M ih =>
      intro a' h
      cases h with
      | lam hM => exact ih _ hM

/-- Structural classification of `σ`-normal explicit substitutions:
every `σ`-normal ground `LSubst` is either `id`, a right-associated shift chain `shiftChain k`,
or `cons a s` with both `a` and `s` `σ`-normal. -/
theorem sigmaNormalS_structure {s : LSubst} (hn : SigmaNormalS s) :
    s = .id ∨ IsShiftChain s ∨ (∃ a s', s = .cons a s' ∧ SigmaNormalT a ∧ SigmaNormalS s') := by
  cases s with
  | id => exact Or.inl rfl
  | shift => exact Or.inr (Or.inl ⟨0, rfl⟩)
  | cons a s =>
      refine Or.inr (Or.inr ⟨a, s, rfl, ?_, ?_⟩)
      · intro a' h; exact hn _ (.consL s h)
      · intro s' h; exact hn _ (.consR a h)
  | comp s t =>
      cases s with
      | id => exact False.elim (hn t (.idL t))
      | cons a s₁ => exact False.elim (hn _ (.mapCons a s₁ t))
      | comp s₁ s₂ => exact False.elim (hn _ (.assComp s₁ s₂ t))
      | shift =>
          have hnt : SigmaNormalS t := fun t' h => hn _ (.compR .shift h)
          rcases sigmaNormalS_structure hnt with rfl | ⟨k, rfl⟩ | ⟨a, t', rfl, _, _⟩
          · exact False.elim (hn .shift .shiftId)
          · exact Or.inr (Or.inl ⟨k + 1, rfl⟩)
          · exact False.elim (hn t' (.shiftCons a t'))

/-- **ACCL (1991) Pure Normal Form Characterization (`sigmaNormalT_iff_isPureTerm`):**
A ground `λσ`-term is `σ`-normal if and only if it is an embedded pure de Bruijn `λ`-term. -/
theorem sigmaNormalT_iff_isPureTerm (t : LTerm) : SigmaNormalT t ↔ IsPureTerm t := by
  constructor
  · intro hn
    cases t with
    | one => exact ⟨.var 0, rfl⟩
    | app a b =>
        obtain ⟨M, rfl⟩ := (sigmaNormalT_iff_isPureTerm a).mp (fun a' h => hn _ (.appL b h))
        obtain ⟨N, rfl⟩ := (sigmaNormalT_iff_isPureTerm b).mp (fun b' h => hn _ (.appR _ h))
        exact ⟨.app M N, rfl⟩
    | lam a =>
        obtain ⟨M, rfl⟩ := (sigmaNormalT_iff_isPureTerm a).mp (fun a' h => hn _ (.lam h))
        exact ⟨.lam M, rfl⟩
    | clos a s =>
        cases a with
        | app a₁ a₂ => exact False.elim (hn _ (.appDist a₁ a₂ s))
        | lam a₁ => exact False.elim (hn _ (.absDist a₁ s))
        | clos a₁ s₁ => exact False.elim (hn _ (.closComp a₁ s₁ s))
        | one =>
            have hns : SigmaNormalS s := fun s' h => hn _ (.closR .one h)
            rcases sigmaNormalS_structure hns with rfl | ⟨k, rfl⟩ | ⟨b, s', rfl, _, _⟩
            · exact False.elim (hn .one .varId)
            · exact ⟨.var (k + 1), rfl⟩
            · exact False.elim (hn b (.varCons b s'))
  · rintro ⟨M, rfl⟩
    exact embedPure_normalT M

/-! ### Extended `σ_SP`-Calculus (`IdR`, `VarShift`, `SCons`) vs. Core `σ` -/

mutual
  /-- One-step reduction in the extended `σ_SP`-calculus on `LTerm`
  (adding `IdR`, `VarShift`, `SCons` on the substitution sort). -/
  inductive SigmaSPStepT : LTerm → LTerm → Prop
    | varId : SigmaSPStepT (.clos .one .id) .one
    | varCons (a : LTerm) (s : LSubst) : SigmaSPStepT (.clos .one (.cons a s)) a
    | appDist (a b : LTerm) (s : LSubst) :
        SigmaSPStepT (.clos (.app a b) s) (.app (.clos a s) (.clos b s))
    | absDist (a : LTerm) (s : LSubst) :
        SigmaSPStepT (.clos (.lam a) s) (.lam (.clos a (.cons .one (.comp s .shift))))
    | closComp (a : LTerm) (s t : LSubst) :
        SigmaSPStepT (.clos (.clos a s) t) (.clos a (.comp s t))
    | appL {a a' : LTerm} (b : LTerm) : SigmaSPStepT a a' → SigmaSPStepT (.app a b) (.app a' b)
    | appR (a : LTerm) {b b' : LTerm} : SigmaSPStepT b b' → SigmaSPStepT (.app a b) (.app a b')
    | lam {a a' : LTerm} : SigmaSPStepT a a' → SigmaSPStepT (.lam a) (.lam a')
    | closL {a a' : LTerm} (s : LSubst) :
        SigmaSPStepT a a' → SigmaSPStepT (.clos a s) (.clos a' s)
    | closR (a : LTerm) {s s' : LSubst} :
        SigmaSPStepS s s' → SigmaSPStepT (.clos a s) (.clos a s')

  /-- One-step reduction in the extended `σ_SP`-calculus on `LSubst`:
  all 5 core `σ` substitution rules plus `IdR` (`s ∘ id → s`), `VarShift` (`1 · ↑ → id`),
  and `SCons` (`1[s] · (↑ ∘ s) → s`). -/
  inductive SigmaSPStepS : LSubst → LSubst → Prop
    | idL (s : LSubst) : SigmaSPStepS (.comp .id s) s
    | shiftId : SigmaSPStepS (.comp .shift .id) .shift
    | shiftCons (a : LTerm) (s : LSubst) : SigmaSPStepS (.comp .shift (.cons a s)) s
    | mapCons (a : LTerm) (s t : LSubst) :
        SigmaSPStepS (.comp (.cons a s) t) (.cons (.clos a t) (.comp s t))
    | assComp (s t u : LSubst) :
        SigmaSPStepS (.comp (.comp s t) u) (.comp s (.comp t u))
    | idR (s : LSubst) : SigmaSPStepS (.comp s .id) s
    | varShift : SigmaSPStepS (.cons .one .shift) .id
    | sCons (s : LSubst) : SigmaSPStepS (.cons (.clos .one s) (.comp .shift s)) s
    | consL {a a' : LTerm} (s : LSubst) :
        SigmaSPStepT a a' → SigmaSPStepS (.cons a s) (.cons a' s)
    | consR (a : LTerm) {s s' : LSubst} :
        SigmaSPStepS s s' → SigmaSPStepS (.cons a s) (.cons a s')
    | compL {s s' : LSubst} (t : LSubst) :
        SigmaSPStepS s s' → SigmaSPStepS (.comp s t) (.comp s' t)
    | compR (s : LSubst) {t t' : LSubst} :
        SigmaSPStepS t t' → SigmaSPStepS (.comp s t) (.comp s t')
end

mutual
  /-- Every core `σ`-step on terms is also a `σ_SP`-step. -/
  theorem sigmaStepT_to_sigmaSP {a b : LTerm} (h : SigmaStepT a b) : SigmaSPStepT a b := by
    cases h with
    | varId => exact .varId
    | varCons _ _ => exact .varCons _ _
    | appDist _ _ _ => exact .appDist _ _ _
    | absDist _ _ => exact .absDist _ _
    | closComp _ _ _ => exact .closComp _ _ _
    | appL _ h => exact .appL _ (sigmaStepT_to_sigmaSP h)
    | appR _ h => exact .appR _ (sigmaStepT_to_sigmaSP h)
    | lam h => exact .lam (sigmaStepT_to_sigmaSP h)
    | closL _ h => exact .closL _ (sigmaStepT_to_sigmaSP h)
    | closR _ h => exact .closR _ (sigmaStepS_to_sigmaSP h)

  /-- Every core `σ`-step on substitutions is also a `σ_SP`-step. -/
  theorem sigmaStepS_to_sigmaSP {s t : LSubst} (h : SigmaStepS s t) : SigmaSPStepS s t := by
    cases h with
    | idL _ => exact .idL _
    | shiftId => exact .shiftId
    | shiftCons _ _ => exact .shiftCons _ _
    | mapCons _ _ _ => exact .mapCons _ _ _
    | assComp _ _ _ => exact .assComp _ _ _
    | consL _ h => exact .consL _ (sigmaStepT_to_sigmaSP h)
    | consR _ h => exact .consR _ (sigmaStepS_to_sigmaSP h)
    | compL _ h => exact .compL _ (sigmaStepS_to_sigmaSP h)
    | compR _ h => exact .compR _ (sigmaStepS_to_sigmaSP h)
end

/-- Explicit separation between core `σ` and surjective-pairing `σ_SP`:
the substitution `1 · ↑` is `σ`-normal yet reduces to `id` in one `σ_SP`-step (`VarShift`). -/
theorem sigma_vs_sigmaSP_separation :
    SigmaNormalS (.cons .one .shift) ∧ SigmaSPStepS (.cons .one .shift) .id := by
  refine ⟨?_, .varShift⟩
  intro s' h
  cases h with
  | consL _ hL => cases hL
  | consR _ hR => cases hR

/-! ### Full 11-Rule `λσ`-Calculus (`Beta` + `σ`) -/

mutual
  /-- One-step reduction in the full 11-rule `λσ`-calculus on `LTerm`:
  `Beta` (`(λ a) b → a[b · id]`), all 5 `σ`-term rules, and contextual congruences. -/
  inductive LambdaSigmaStepT : LTerm → LTerm → Prop
    | beta (a b : LTerm) : LambdaSigmaStepT (.app (.lam a) b) (.clos a (.cons b .id))
    | varId : LambdaSigmaStepT (.clos .one .id) .one
    | varCons (a : LTerm) (s : LSubst) : LambdaSigmaStepT (.clos .one (.cons a s)) a
    | appDist (a b : LTerm) (s : LSubst) :
        LambdaSigmaStepT (.clos (.app a b) s) (.app (.clos a s) (.clos b s))
    | absDist (a : LTerm) (s : LSubst) :
        LambdaSigmaStepT (.clos (.lam a) s) (.lam (.clos a (.cons .one (.comp s .shift))))
    | closComp (a : LTerm) (s t : LSubst) :
        LambdaSigmaStepT (.clos (.clos a s) t) (.clos a (.comp s t))
    | appL {a a' : LTerm} (b : LTerm) :
        LambdaSigmaStepT a a' → LambdaSigmaStepT (.app a b) (.app a' b)
    | appR (a : LTerm) {b b' : LTerm} :
        LambdaSigmaStepT b b' → LambdaSigmaStepT (.app a b) (.app a b')
    | lam {a a' : LTerm} : LambdaSigmaStepT a a' → LambdaSigmaStepT (.lam a) (.lam a')
    | closL {a a' : LTerm} (s : LSubst) :
        LambdaSigmaStepT a a' → LambdaSigmaStepT (.clos a s) (.clos a' s)
    | closR (a : LTerm) {s s' : LSubst} :
        LambdaSigmaStepS s s' → LambdaSigmaStepT (.clos a s) (.clos a s')

  /-- One-step reduction in the full 11-rule `λσ`-calculus on `LSubst`:
  all 5 `σ`-substitution rules and contextual congruences (including `Beta` under `cons`). -/
  inductive LambdaSigmaStepS : LSubst → LSubst → Prop
    | idL (s : LSubst) : LambdaSigmaStepS (.comp .id s) s
    | shiftId : LambdaSigmaStepS (.comp .shift .id) .shift
    | shiftCons (a : LTerm) (s : LSubst) : LambdaSigmaStepS (.comp .shift (.cons a s)) s
    | mapCons (a : LTerm) (s t : LSubst) :
        LambdaSigmaStepS (.comp (.cons a s) t) (.cons (.clos a t) (.comp s t))
    | assComp (s t u : LSubst) :
        LambdaSigmaStepS (.comp (.comp s t) u) (.comp s (.comp t u))
    | consL {a a' : LTerm} (s : LSubst) :
        LambdaSigmaStepT a a' → LambdaSigmaStepS (.cons a s) (.cons a' s)
    | consR (a : LTerm) {s s' : LSubst} :
        LambdaSigmaStepS s s' → LambdaSigmaStepS (.cons a s) (.cons a s')
    | compL {s s' : LSubst} (t : LSubst) :
        LambdaSigmaStepS s s' → LambdaSigmaStepS (.comp s t) (.comp s' t)
    | compR (s : LSubst) {t t' : LSubst} :
        LambdaSigmaStepS t t' → LambdaSigmaStepS (.comp s t) (.comp s t')
end

/-- Reflexive-transitive closure of `LambdaSigmaStepT` (`→_{λσ}*` on terms). -/
inductive LambdaSigmaStarT : LTerm → LTerm → Prop
  | refl (a : LTerm) : LambdaSigmaStarT a a
  | head {a b c : LTerm} : LambdaSigmaStepT a b → LambdaSigmaStarT b c → LambdaSigmaStarT a c

/-- Reflexive-transitive closure of `LambdaSigmaStepS` (`→_{λσ}*` on substitutions). -/
inductive LambdaSigmaStarS : LSubst → LSubst → Prop
  | refl (s : LSubst) : LambdaSigmaStarS s s
  | head {s t u : LSubst} : LambdaSigmaStepS s t → LambdaSigmaStarS t u → LambdaSigmaStarS s u

/-- Single-step lift into `LambdaSigmaStarT`. -/
theorem LambdaSigmaStarT.single {a b : LTerm} (h : LambdaSigmaStepT a b) :
    LambdaSigmaStarT a b :=
  .head h (.refl b)

/-- Single-step lift into `LambdaSigmaStarS`. -/
theorem LambdaSigmaStarS.single {s t : LSubst} (h : LambdaSigmaStepS s t) :
    LambdaSigmaStarS s t :=
  .head h (.refl t)

/-- Transitivity of `LambdaSigmaStarT`. -/
theorem LambdaSigmaStarT.trans {a b c : LTerm}
    (h₁ : LambdaSigmaStarT a b) (h₂ : LambdaSigmaStarT b c) : LambdaSigmaStarT a c := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

/-- Transitivity of `LambdaSigmaStarS`. -/
theorem LambdaSigmaStarS.trans {s t u : LSubst}
    (h₁ : LambdaSigmaStarS s t) (h₂ : LambdaSigmaStarS t u) : LambdaSigmaStarS s u := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

mutual
  /-- Every `σ`-step on terms is a `λσ`-step. -/
  theorem sigmaStepT_to_lambdaSigma {a b : LTerm} (h : SigmaStepT a b) :
      LambdaSigmaStepT a b := by
    cases h with
    | varId => exact .varId
    | varCons _ _ => exact .varCons _ _
    | appDist _ _ _ => exact .appDist _ _ _
    | absDist _ _ => exact .absDist _ _
    | closComp _ _ _ => exact .closComp _ _ _
    | appL _ h => exact .appL _ (sigmaStepT_to_lambdaSigma h)
    | appR _ h => exact .appR _ (sigmaStepT_to_lambdaSigma h)
    | lam h => exact .lam (sigmaStepT_to_lambdaSigma h)
    | closL _ h => exact .closL _ (sigmaStepT_to_lambdaSigma h)
    | closR _ h => exact .closR _ (sigmaStepS_to_lambdaSigma h)

  /-- Every `σ`-step on substitutions is a `λσ`-step. -/
  theorem sigmaStepS_to_lambdaSigma {s t : LSubst} (h : SigmaStepS s t) :
      LambdaSigmaStepS s t := by
    cases h with
    | idL _ => exact .idL _
    | shiftId => exact .shiftId
    | shiftCons _ _ => exact .shiftCons _ _
    | mapCons _ _ _ => exact .mapCons _ _ _
    | assComp _ _ _ => exact .assComp _ _ _
    | consL _ h => exact .consL _ (sigmaStepT_to_lambdaSigma h)
    | consR _ h => exact .consR _ (sigmaStepS_to_lambdaSigma h)
    | compL _ h => exact .compL _ (sigmaStepS_to_lambdaSigma h)
    | compR _ h => exact .compR _ (sigmaStepS_to_lambdaSigma h)
end

/-- Every multi-step `σ`-reduction on terms embeds into `λσ`. -/
theorem sigmaStarT_to_lambdaSigma {a b : LTerm} (h : SigmaStarT a b) :
    LambdaSigmaStarT a b := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (sigmaStepT_to_lambdaSigma step) ih

/-- Every multi-step `σ`-reduction on substitutions embeds into `λσ`. -/
theorem sigmaStarS_to_lambdaSigma {s t : LSubst} (h : SigmaStarS s t) :
    LambdaSigmaStarS s t := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (sigmaStepS_to_lambdaSigma step) ih

/-- Congruence of `LambdaSigmaStarT` in the left argument of `app`. -/
theorem lambdaSigmaStarT_appL {a a' : LTerm} (b : LTerm) (h : LambdaSigmaStarT a a') :
    LambdaSigmaStarT (.app a b) (.app a' b) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appL b step) ih

/-- Congruence of `LambdaSigmaStarT` in the right argument of `app`. -/
theorem lambdaSigmaStarT_appR (a : LTerm) {b b' : LTerm} (h : LambdaSigmaStarT b b') :
    LambdaSigmaStarT (.app a b) (.app a b') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appR a step) ih

/-- Congruence of `LambdaSigmaStarT` under `lam`. -/
theorem lambdaSigmaStarT_lam {a a' : LTerm} (h : LambdaSigmaStarT a a') :
    LambdaSigmaStarT (.lam a) (.lam a') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.lam step) ih

/-- Congruence of `LambdaSigmaStarT` in the term argument of `clos`. -/
theorem lambdaSigmaStarT_closL {a a' : LTerm} (s : LSubst) (h : LambdaSigmaStarT a a') :
    LambdaSigmaStarT (.clos a s) (.clos a' s) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.closL s step) ih

/-- Congruence of `LambdaSigmaStarT` in the substitution argument of `clos`. -/
theorem lambdaSigmaStarT_closR (a : LTerm) {s s' : LSubst} (h : LambdaSigmaStarS s s') :
    LambdaSigmaStarT (.clos a s) (.clos a s') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.closR a step) ih

/-- Congruence of `LambdaSigmaStarS` in the head term of `cons`. -/
theorem lambdaSigmaStarS_consL {a a' : LTerm} (s : LSubst) (h : LambdaSigmaStarT a a') :
    LambdaSigmaStarS (.cons a s) (.cons a' s) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.consL s step) ih

/-- Congruence of `LambdaSigmaStarS` in the tail substitution of `cons`. -/
theorem lambdaSigmaStarS_consR (a : LTerm) {s s' : LSubst} (h : LambdaSigmaStarS s s') :
    LambdaSigmaStarS (.cons a s) (.cons a s') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.consR a step) ih

/-- Congruence of `LambdaSigmaStarS` in the left argument of `comp`. -/
theorem lambdaSigmaStarS_compL {s s' : LSubst} (t : LSubst) (h : LambdaSigmaStarS s s') :
    LambdaSigmaStarS (.comp s t) (.comp s' t) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.compL t step) ih

/-- Congruence of `LambdaSigmaStarS` in the right argument of `comp`. -/
theorem lambdaSigmaStarS_compR (s : LSubst) {t t' : LSubst} (h : LambdaSigmaStarS t t') :
    LambdaSigmaStarS (.comp s t) (.comp s t') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.compR s step) ih

/-! ## Section 4: Canonical Meta-Level Evaluator (`evalSigma`, `evalSubst`, `nfSigma`) -/

mutual
  /-- Canonical meta-level evaluator mapping any `λσ`-term under a `PureTerm` environment
  `ρ : Nat → PureTerm` to its capture-avoiding `PureTerm` denotation. -/
  def evalSigma : LTerm → (Nat → PureTerm) → PureTerm
    | .one, ρ => ρ 0
    | .app a b, ρ => .app (evalSigma a ρ) (evalSigma b ρ)
    | .lam a, ρ => .lam (evalSigma a (liftEnv ρ))
    | .clos a s, ρ => evalSigma a (evalSubst s ρ)

  /-- Canonical meta-level evaluator mapping an explicit substitution `s : LSubst` to an
  environment transformer `(Nat → PureTerm) → (Nat → PureTerm)`. -/
  def evalSubst : LSubst → (Nat → PureTerm) → (Nat → PureTerm)
    | .id, ρ => ρ
    | .shift, ρ => envShift ρ
    | .cons a s, ρ => envCons (evalSigma a ρ) (evalSubst s ρ)
    | .comp s t, ρ => evalSubst s (evalSubst t ρ)
end

/-- Canonical computable `σ`-normal form projection `LTerm → PureTerm` (evaluated in `envId`). -/
def nfSigma (a : LTerm) : PureTerm :=
  evalSigma a envId

mutual
  /-- Pointwise environment extensionality of `evalSigma`. -/
  theorem evalSigma_ext (a : LTerm) {ρ₁ ρ₂ : Nat → PureTerm} (h : ∀ n, ρ₁ n = ρ₂ n) :
      evalSigma a ρ₁ = evalSigma a ρ₂ := by
    cases a with
    | one => exact h 0
    | app a b => simp [evalSigma, evalSigma_ext a h, evalSigma_ext b h]
    | lam a => simp [evalSigma, evalSigma_ext a (liftEnv_ext h)]
    | clos a s =>
        simp only [evalSigma]
        exact evalSigma_ext a (fun n => evalSubst_ext s h n)

  /-- Pointwise environment extensionality of `evalSubst`. -/
  theorem evalSubst_ext (s : LSubst) {ρ₁ ρ₂ : Nat → PureTerm} (h : ∀ n, ρ₁ n = ρ₂ n) (n : Nat) :
      evalSubst s ρ₁ n = evalSubst s ρ₂ n := by
    cases s with
    | id => exact h n
    | shift => exact h (n + 1)
    | cons a s =>
        cases n with
        | zero => exact evalSigma_ext a h
        | succ k => exact evalSubst_ext s h k
    | comp s t =>
        exact evalSubst_ext s (fun k => evalSubst_ext t h k) n
end

/-- Evaluating a right-associated shift chain `shiftChain k` shifts environment lookups by `k + 1`. -/
theorem evalSubst_shiftChain (k : Nat) (ρ : Nat → PureTerm) (n : Nat) :
    evalSubst (shiftChain k) ρ n = ρ (n + k + 1) := by
  induction k generalizing ρ n with
  | zero => rfl
  | succ k ih =>
      simp only [shiftChain, evalSubst, envShift]
      rw [ih]
      congr 1
      omega

/-- Evaluating an embedded pure de Bruijn `λ`-term under `ρ` equals meta-level simultaneous
capture-avoiding substitution `substPure ρ`. -/
theorem evalSigma_embedPure (M : PureTerm) (ρ : Nat → PureTerm) :
    evalSigma (embedPure M) ρ = substPure ρ M := by
  induction M generalizing ρ with
  | var n =>
      cases n with
      | zero => rfl
      | succ k =>
          simp only [embedPure, embedVar, evalSigma, substPure]
          rw [evalSubst_shiftChain]
          simp
  | app M N ihM ihN => simp [embedPure, evalSigma, substPure, ihM, ihN]
  | lam M ih => simp [embedPure, evalSigma, substPure, ih]

/-- `nfSigma` is a left inverse to `embedPure`: every pure `λ`-term evaluates to itself. -/
theorem nfSigma_embedPure (M : PureTerm) : nfSigma (embedPure M) = M := by
  unfold nfSigma
  rw [evalSigma_embedPure, substPure_id]

mutual
  /-- Post-composing `evalSigma` with any meta-level capture-avoiding substitution `substPure τ`
  pushes `substPure τ` pointwise into the environment. -/
  theorem evalSigma_substPure (a : LTerm) (τ ρ : Nat → PureTerm) :
      substPure τ (evalSigma a ρ) = evalSigma a (fun n => substPure τ (ρ n)) := by
    cases a with
    | one => rfl
    | app a b =>
        simp [evalSigma, substPure, evalSigma_substPure a τ ρ, evalSigma_substPure b τ ρ]
    | lam a =>
        simp only [evalSigma, substPure]
        rw [evalSigma_substPure a (liftEnv τ) (liftEnv ρ)]
        apply congrArg PureTerm.lam
        apply evalSigma_ext
        intro k
        cases k with
        | zero => rfl
        | succ n =>
            simp only [liftEnv, envCons]
            rw [substPure_renPure, renPure_substPure]
            exact substPure_ext (fun _ => rfl) (ρ n)
    | clos a s =>
        simp only [evalSigma]
        rw [evalSigma_substPure a τ (evalSubst s ρ)]
        exact evalSigma_ext a (fun n => evalSubst_substPure s τ ρ n)

  /-- Post-composing `evalSubst` with `substPure τ` pushes `substPure τ` pointwise into the
  environment. -/
  theorem evalSubst_substPure (s : LSubst) (τ ρ : Nat → PureTerm) (n : Nat) :
      substPure τ (evalSubst s ρ n) = evalSubst s (fun k => substPure τ (ρ k)) n := by
    cases s with
    | id => rfl
    | shift => rfl
    | cons a s =>
        cases n with
        | zero => exact evalSigma_substPure a τ ρ
        | succ k => exact evalSubst_substPure s τ ρ k
    | comp s t =>
        simp only [evalSubst]
        rw [evalSubst_substPure s τ (evalSubst t ρ) n]
        exact evalSubst_ext s (fun k => evalSubst_substPure t τ ρ k) n
end

/-- Renaming corollary of `evalSigma_substPure` specialized to `renPure (· + 1)`. -/
theorem evalSubst_renShift (s : LSubst) (ρ : Nat → PureTerm) (n : Nat) :
    renPure (· + 1) (evalSubst s ρ n) = evalSubst s (fun k => renPure (· + 1) (ρ k)) n := by
  have hren : ∀ M : PureTerm, renPure (· + 1) M = substPure (fun k => .var (k + 1)) M := by
    intro M
    have h1 := substPure_renPure envId (· + 1) M
    rw [substPure_id] at h1
    exact h1
  rw [hren]
  rw [evalSubst_substPure s (fun k => .var (k + 1)) ρ n]
  exact evalSubst_ext s (fun k => (hren (ρ k)).symm) n

mutual
  /-- Every single `σ_SP`-step on terms (hence every `σ`-step) preserves `evalSigma` identically
  for every environment `ρ`. -/
  theorem evalSigma_invariant_sigmaSP {a b : LTerm} (h : SigmaSPStepT a b) (ρ : Nat → PureTerm) :
      evalSigma a ρ = evalSigma b ρ := by
    cases h with
    | varId => rfl
    | varCons a s => rfl
    | appDist a b s => rfl
    | absDist a s =>
        simp only [evalSigma]
        apply congrArg PureTerm.lam
        apply evalSigma_ext
        intro k
        cases k with
        | zero => rfl
        | succ n =>
            simp only [evalSubst, liftEnv, envCons]
            exact evalSubst_renShift s ρ n
    | closComp a s t => rfl
    | appL b h => simp [evalSigma, evalSigma_invariant_sigmaSP h ρ]
    | appR a h => simp [evalSigma, evalSigma_invariant_sigmaSP h ρ]
    | lam h => simp [evalSigma, evalSigma_invariant_sigmaSP h (liftEnv ρ)]
    | closL s h => simp [evalSigma, evalSigma_invariant_sigmaSP h (evalSubst s ρ)]
    | closR a h =>
        simp only [evalSigma]
        exact evalSigma_ext a (fun n => evalSubst_invariant_sigmaSP h ρ n)

  /-- Every single `σ_SP`-step on substitutions (hence every `σ`-step) preserves `evalSubst`
  pointwise for every environment `ρ`. -/
  theorem evalSubst_invariant_sigmaSP {s t : LSubst} (h : SigmaSPStepS s t)
      (ρ : Nat → PureTerm) (n : Nat) : evalSubst s ρ n = evalSubst t ρ n := by
    cases h with
    | idL s => rfl
    | shiftId => rfl
    | shiftCons a s => rfl
    | mapCons a s t =>
        cases n <;> rfl
    | assComp s t u => rfl
    | idR s => rfl
    | varShift =>
        cases n <;> rfl
    | sCons s =>
        cases n <;> rfl
    | consL s h =>
        cases n with
        | zero => exact evalSigma_invariant_sigmaSP h ρ
        | succ k => rfl
    | consR a h =>
        cases n with
        | zero => rfl
        | succ k => exact evalSubst_invariant_sigmaSP h ρ k
    | compL t h => exact evalSubst_invariant_sigmaSP h (evalSubst t ρ) n
    | compR s h => exact evalSubst_ext s (fun k => evalSubst_invariant_sigmaSP h ρ k) n
end

/-- Every single core `σ`-step on terms preserves `evalSigma` identically. -/
theorem evalSigma_invariant_sigma {a b : LTerm} (h : SigmaStepT a b) (ρ : Nat → PureTerm) :
    evalSigma a ρ = evalSigma b ρ :=
  evalSigma_invariant_sigmaSP (sigmaStepT_to_sigmaSP h) ρ

/-- Every single core `σ`-step on substitutions preserves `evalSubst` pointwise. -/
theorem evalSubst_invariant_sigma {s t : LSubst} (h : SigmaStepS s t)
    (ρ : Nat → PureTerm) (n : Nat) : evalSubst s ρ n = evalSubst t ρ n :=
  evalSubst_invariant_sigmaSP (sigmaStepS_to_sigmaSP h) ρ n

/-- Multi-step `σ`-reduction preserves `nfSigma` identically. -/
theorem nfSigma_invariant_sigmaStar {a b : LTerm} (h : SigmaStarT a b) :
    nfSigma a = nfSigma b := by
  induction h with
  | refl => rfl
  | head step _ ih => exact (evalSigma_invariant_sigma step envId).trans ih

end PNP.ACCL91LambdaSigmaSyntaxCore
