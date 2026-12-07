/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Parigot's `λμ`-Calculus: Dual-Binder Syntax, Multi-Conclusion Typing, and Structural Substitution

This module establishes the syntactic, typing, substitution, and operational foundations for
Michel Parigot's classical `λμ`-calculus, *"λμ-Calculus: An algorithmic interpretation of
classical natural deduction"*, *Logic Programming and Automated Reasoning (LPAR '92)*, LNCS 624,
pp. 190–201 (1992), `doi:10.1007/bfb0013061`.

## Contents

1. **Types, Contexts, and Fragments (`Ty`, `Ty.neg`, `Ctx`, `CoCtx`, `IsImplicationalTy`):**
   - Propositional types with atomic propositions `atom n`, falsity `bot` (`⊥`), function arrows
     `arr A B` (`A → B`), and disjunctions `sum A B` (`A ∨ B`), with negation `Ty.neg A := A → ⊥`.
   - Separate intuitionistic hypothesis contexts `Γ : Ctx` and classical continuation contexts
     `Δ : CoCtx`, plus predicates characterizing the pure implicational fragment (`NK_→`) and
     the `μ`-free intuitionistic fragment.
2. **Dual-Binder Syntax & Application Spines (`LMTerm`, `LMCmd`, `applySpine`, `decomposeApp`):**
   - Mutually inductive terms `LMTerm` (`var`, `lam`, `app`, `mu`, `inl`, `inr`, `case`) and
     commands `LMCmd` (`cmd α t` for `[α] t`, and `bot t` for the distinguished top-level
     `⊥`-command `[⊥] t`), maintaining two disjoint de Bruijn binder namespaces: `λ`-variables
     and `μ`-continuation names.
   - Left-associated spine constructors `applySpine` and exact head/spine decomposition
     `decomposeApp`, plus computable free `μ`-name occurrence predicates (`hasFreeM`,
     `hasFreeMCmd`).
3. **Dual Renamings, Standard `λ`-Substitution, and Parigot's Structural `μ`-Substitution:**
   - Complete `λ`-renaming (`renLTerm`, `renLCmd`) and `μ`-renaming (`renMTerm`, `renMCmd`)
     algebra with all identity, composition, shifting, unshifting, and cross-commutation laws.
   - Parallel and single-variable `λ`-substitution (`substLTerm`, `substLCmd`, `substLAt`,
     `substL0`) with full fusion and commutation identities.
   - **Parigot's Structural `μ`-Substitution** (`substStructTerm`, `substStructCmd`,
     `substStruct1`), which replaces every named subterm `[α] v` with `[α] (v u₁ … u_k)`,
     together with complete fusion and commutation laws:
     - spine fusion (`substStruct_spine_fusion`),
     - structural–renaming fusion (`substStruct_renM0_fusion`),
     - distinct-name structural commutation (`substStruct_comm_succ`),
     - structural–`λ`-substitution commutation (`substStruct_substLAt`).
4. **Classical Multi-Conclusion Typing (`HasType`, `HasTypeCmd`) and Parigot Reductions:**
   - Multi-conclusion typing judgments `Γ ⊢ t : A | Δ` (`HasType`) and `Γ ⊢ c | Δ`
     (`HasTypeCmd`), with free-name-aware `μ`-renaming admissibility (`hasType_renM_free`)
     simultaneously yielding weakening, renaming, and unshifting for simplification.
   - Core Parigot reduction `StepCoreT`/`StepCoreC` (`β`-arrow, `β`-sum, structural `μ`,
     renaming `ρ`, plus congruences) and full Parigot reduction `StepFullT`/`StepFullC`
     extending the core with simplification `θ` (`μ α. [α] t → t` when `α ∉ fn(t)`), together
     with their reflexive-transitive closures (`StepCoreStarT`, `StepFullStarT`).

## Prior Art Credit

The `λμ`-calculus was introduced by Michel Parigot (LPAR '92, `doi:10.1007/bfb0013061`) and
proved strongly normalizing in Parigot (LICS '93). Subsequent foundational developments include
Philippe de Groote's CPS translation (1994), C.-H. L. Ong and C. A. Stewart's call-by-value
`λμ`-calculus (POPL '97), Walter Py's confluence analysis (1998), and Kensuke Baba, Sachio
Hirokawa, and Ken-etsu Fujita's parallel-reduction confluence proof (2001). Prior mechanized
formalizations of variants of the `λμ`-calculus exist in Coq, Agda, and Lean.
-/

namespace PNP.Parigot92LambdaMuSyntaxCore

/-! ## Section 1: Types, Contexts, and Fragments -/

/-- Propositional types of Parigot's `λμ`-calculus: atomic propositions (`atom`), falsity (`bot`),
function arrows (`arr`), and disjunctions (`sum`). -/
inductive Ty where
  -- Atomic propositional variable `X_n`.
  | atom : Nat → Ty
  -- Falsity `⊥`.
  | bot : Ty
  -- Function arrow `A → B`.
  | arr : Ty → Ty → Ty
  -- Disjunction / sum type `A ∨ B`.
  | sum : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Propositional negation `¬A := A → ⊥`. -/
abbrev Ty.neg (A : Ty) : Ty := Ty.arr A Ty.bot

/-- Intuitionistic hypothesis context `Γ`, indexed by de Bruijn `λ`-variables. -/
abbrev Ctx := List Ty

/-- Classical continuation (multi-conclusion) context `Δ`, indexed by de Bruijn `μ`-names. -/
abbrev CoCtx := List Ty

/-- Predicate identifying types in the pure implicational (`→`, `⊥`) fragment `NK_→`. -/
def IsImplicationalTy : Ty → Prop
  | .atom _ => True
  | .bot => True
  | .arr A B => IsImplicationalTy A ∧ IsImplicationalTy B
  | .sum _ _ => False

/-! ## Section 2: Dual-Binder `λμ` Syntax and Application Spines -/

mutual
  /-- Parigot `λμ`-calculus terms with disjoint de Bruijn namespaces for `λ`-variables (`var`,
  bound by `lam` and `case`) and `μ`-continuation names (bound by `mu` and named in `LMCmd.cmd`). -/
  inductive LMTerm where
    -- `λ`-variable `x`.
    | var : Nat → LMTerm
    -- `λ`-abstraction `λ. t` binding `λ`-index `0`.
    | lam : LMTerm → LMTerm
    -- Application `t u`.
    | app : LMTerm → LMTerm → LMTerm
    -- Classical `μ`-abstraction `μ. c` binding `μ`-name `0`.
    | mu : LMCmd → LMTerm
    -- Left injection `inl t : A ∨ B`.
    | inl : LMTerm → LMTerm
    -- Right injection `inr t : A ∨ B`.
    | inr : LMTerm → LMTerm
    -- Sum elimination `case s of inl. t₁ | inr. t₂` binding `λ`-index `0` in each branch.
    | case : LMTerm → LMTerm → LMTerm → LMTerm
    deriving DecidableEq, Repr

  /-- Parigot `λμ`-calculus commands: named terms `[α] t` targeting continuation `α ∈ Δ`, and
  distinguished top-level `⊥`-commands `[⊥] t` witnessing falsity directly. -/
  inductive LMCmd where
    -- Named command `[α] t` passing term `t` to continuation name `α`.
    | cmd : Nat → LMTerm → LMCmd
    -- Top-level `⊥`-command `[⊥] t` embedding a proof of `⊥` as a command.
    | bot : LMTerm → LMCmd
    deriving DecidableEq, Repr
end

mutual
  /-- Predicate characterizing terms in the pure implicational (`var`, `lam`, `app`, `mu`) fragment. -/
  def IsImplicationalTerm : LMTerm → Prop
    | .var _ => True
    | .lam t => IsImplicationalTerm t
    | .app t u => IsImplicationalTerm t ∧ IsImplicationalTerm u
    | .mu c => IsImplicationalCmd c
    | .inl _ => False
    | .inr _ => False
    | .case _ _ _ => False

  /-- Predicate characterizing commands in the pure implicational fragment. -/
  def IsImplicationalCmd : LMCmd → Prop
    | .cmd _ t => IsImplicationalTerm t
    | .bot t => IsImplicationalTerm t
end

/-- Predicate characterizing `μ`-free (purely intuitionistic) terms. -/
def IsMuFree : LMTerm → Prop
  | .var _ => True
  | .lam t => IsMuFree t
  | .app t u => IsMuFree t ∧ IsMuFree u
  | .mu _ => False
  | .inl t => IsMuFree t
  | .inr t => IsMuFree t
  | .case s t₁ t₂ => IsMuFree s ∧ IsMuFree t₁ ∧ IsMuFree t₂

/-- Left-associated iterated application `applySpine f [u₁, …, u_k] = (((f u₁) u₂) … u_k)`. -/
def applySpine : LMTerm → List LMTerm → LMTerm
  | f, [] => f
  | f, u :: us => applySpine (.app f u) us

/-- `applySpine` distributes over list concatenation `++`. -/
@[simp] theorem applySpine_append (f : LMTerm) (us vs : List LMTerm) :
    applySpine f (us ++ vs) = applySpine (applySpine f us) vs := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih => exact ih (.app f u)

/-- `applySpine` with a singleton suffix `[u]` is a single application. -/
@[simp] theorem applySpine_singleton (f u : LMTerm) :
    applySpine f [u] = .app f u := rfl

/-- `applySpine` with a trailing element equals `.app` of the prefix spine. -/
theorem applySpine_concat (f : LMTerm) (us : List LMTerm) (u : LMTerm) :
    applySpine f (us ++ [u]) = .app (applySpine f us) u := by
  rw [applySpine_append]; rfl

/-- Decomposes a term `t` into its non-application head and left-to-right argument spine. -/
def decomposeApp : LMTerm → LMTerm × List LMTerm
  | .app t u =>
      let (hd, args) := decomposeApp t
      (hd, args ++ [u])
  | t => (t, [])

/-- Re-applying the spine returned by `decomposeApp` reconstructs the original term. -/
theorem applySpine_decomposeApp (t : LMTerm) :
    applySpine (decomposeApp t).1 (decomposeApp t).2 = t := by
  cases t with
  | app t u =>
      simp only [decomposeApp]
      rw [applySpine_concat, applySpine_decomposeApp t]
  | _ => rfl

/-- The head returned by `decomposeApp` is never an application node. -/
theorem decomposeApp_head_not_app (t : LMTerm) :
    ∀ f u, (decomposeApp t).1 ≠ .app f u := by
  cases t with
  | app t u =>
      intro f a
      simp only [decomposeApp]
      exact decomposeApp_head_not_app t f a
  | _ =>
      intro f a h
      simp only [decomposeApp] at h
      cases h

/-- Generalized `decomposeApp` on `applySpine hd us` when `hd` is not an application. -/
private theorem decomposeApp_applySpine_aux (hd : LMTerm) (hnd : ∀ f u, hd ≠ .app f u)
    (us : List LMTerm) :
    decomposeApp (applySpine hd us) = (hd, us) := by
  induction us generalizing hd with
  | nil =>
      cases hd with
      | app f u => exact False.elim (hnd f u rfl)
      | _ => rfl
  | cons u us ih =>
      simp only [applySpine]
      have hdecomp : ∀ (t : LMTerm) (ws : List LMTerm),
          decomposeApp (applySpine t ws) = ((decomposeApp t).1, (decomposeApp t).2 ++ ws) := by
        intro t ws
        induction ws generalizing t with
        | nil => simp [applySpine]
        | cons w ws ihw =>
            simp only [applySpine, ihw (.app t w), decomposeApp, List.append_assoc,
              List.singleton_append]
      rw [hdecomp (.app hd u) us]
      have hhd : decomposeApp hd = (hd, []) := by
        cases hd with
        | app f a => exact False.elim (hnd f a rfl)
        | _ => rfl
      simp [decomposeApp, hhd]

/-- `decomposeApp` of `applySpine (.mu c) us` recovers `(.mu c, us)`. -/
@[simp] theorem decomposeApp_applySpine_mu (c : LMCmd) (us : List LMTerm) :
    decomposeApp (applySpine (.mu c) us) = (.mu c, us) :=
  decomposeApp_applySpine_aux (.mu c) (fun _ _ h => by cases h) us

/-- Injectivity of `applySpine (.mu c) us` in both the `μ`-body and argument spine. -/
theorem applySpine_mu_inj {c₁ c₂ : LMCmd} {us₁ us₂ : List LMTerm}
    (h : applySpine (.mu c₁) us₁ = applySpine (.mu c₂) us₂) :
    c₁ = c₂ ∧ us₁ = us₂ := by
  have hd := congrArg decomposeApp h
  simp only [decomposeApp_applySpine_mu, Prod.mk.injEq, LMTerm.mu.injEq] at hd
  exact hd

/-- An application of a `λ`-abstraction cannot equal `applySpine (.mu c) us`. -/
theorem app_lam_ne_applySpine_mu (t u : LMTerm) (c : LMCmd) (us : List LMTerm) :
    LMTerm.app (.lam t) u ≠ applySpine (.mu c) us := by
  intro h
  have hd := congrArg (fun x => (decomposeApp x).1) h
  simp only [decomposeApp, decomposeApp_applySpine_mu] at hd
  cases hd

mutual
  /-- Computes whether `μ`-continuation name `α` occurs free in term `t`. -/
  def hasFreeM (α : Nat) : LMTerm → Bool
    | .var _ => false
    | .lam t => hasFreeM α t
    | .app t u => hasFreeM α t || hasFreeM α u
    | .mu c => hasFreeMCmd (α + 1) c
    | .inl t => hasFreeM α t
    | .inr t => hasFreeM α t
    | .case s t₁ t₂ => hasFreeM α s || hasFreeM α t₁ || hasFreeM α t₂

  /-- Computes whether `μ`-continuation name `α` occurs free in command `c`. -/
  def hasFreeMCmd (α : Nat) : LMCmd → Bool
    | .cmd β t => decide (β = α) || hasFreeM α t
    | .bot t => hasFreeM α t
end

/-! ## Section 3: Dual Renamings (`λ`-Variables and `μ`-Names) -/

/-- Standard de Bruijn binder lifting for index renamings: fixes `0` and increments `n + 1`. -/
def liftRen (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => σ n + 1

/-- Uniform de Bruijn shift by `k` (`n ↦ n + k`). -/
def shiftFn (k : Nat) : Nat → Nat := fun n => n + k

/-- Cutoff de Bruijn shift: fixes indices `< c` and shifts indices `≥ c` up by `k`. -/
def shiftAtFn (c k : Nat) : Nat → Nat := fun n => if n < c then n else n + k

/-- Cutoff de Bruijn unshift: fixes indices `≤ c` and decrements indices `> c` by `1`. -/
def unshiftAtFn (c : Nat) : Nat → Nat := fun n => if n ≤ c then n else n - 1

/-- Renaming function for Parigot's renaming rule (`[α] (μ. c) → c[0 := α]`):
maps `0 ↦ α` and `n + 1 ↦ n`. -/
def renM0Fn (α : Nat) : Nat → Nat
  | 0 => α
  | n + 1 => n

/-- `liftRen id = id`. -/
@[simp] theorem liftRen_id : liftRen id = id := by
  funext n; cases n <;> rfl

/-- `liftRen` distributes over function composition. -/
theorem liftRen_comp (σ τ : Nat → Nat) :
    liftRen (σ ∘ τ) = liftRen σ ∘ liftRen τ := by
  funext n; cases n <;> rfl

/-- `shiftAtFn 0 k = shiftFn k`. -/
@[simp] theorem shiftAtFn_zero (k : Nat) : shiftAtFn 0 k = shiftFn k := by
  funext n; simp [shiftAtFn, shiftFn]

/-- Lifting `shiftAtFn c k` yields `shiftAtFn (c + 1) k`. -/
@[simp] theorem liftRen_shiftAtFn (c k : Nat) :
    liftRen (shiftAtFn c k) = shiftAtFn (c + 1) k := by
  funext n
  cases n with
  | zero => simp [liftRen, shiftAtFn]
  | succ n =>
      simp only [liftRen, shiftAtFn]
      by_cases h : n < c <;> simp [h] <;> omega

/-- Lifting `unshiftAtFn c` yields `unshiftAtFn (c + 1)`. -/
@[simp] theorem liftRen_unshiftAtFn (c : Nat) :
    liftRen (unshiftAtFn c) = unshiftAtFn (c + 1) := by
  funext n
  cases n with
  | zero => simp [liftRen, unshiftAtFn]
  | succ n =>
      simp only [liftRen, unshiftAtFn]
      by_cases h : n ≤ c <;> simp [h] <;> omega

/-- `renM0Fn α` is a left inverse to `shiftFn 1`. -/
@[simp] theorem renM0Fn_comp_shiftFn1 (α : Nat) :
    renM0Fn α ∘ shiftFn 1 = id := by
  funext n; rfl

/-- `unshiftAtFn 0` is a left inverse to `shiftFn 1`. -/
@[simp] theorem unshiftAtFn0_comp_shiftFn1 :
    unshiftAtFn 0 ∘ shiftFn 1 = id := by
  funext n; simp [unshiftAtFn, shiftFn]

/-- Shifting by `1` at `0` followed by `liftRen σ` equals `σ` followed by shifting by `1`. -/
theorem liftRen_comp_shiftFn1 (σ : Nat → Nat) :
    liftRen σ ∘ shiftFn 1 = shiftFn 1 ∘ σ := by
  funext n; rfl

/-- Commuting `shiftFn 1` past `shiftAtFn c 1`. -/
theorem shiftFn1_comp_shiftAtFn (c : Nat) :
    shiftFn 1 ∘ shiftAtFn c 1 = shiftAtFn (c + 1) 1 ∘ shiftFn 1 := by
  funext n
  simp only [Function.comp_apply, shiftFn, shiftAtFn]
  by_cases h : n < c <;> simp [h] <;> omega

mutual
  /-- Renames `λ`-variables in a term according to `σ : Nat → Nat`, leaving `μ`-names untouched. -/
  def renLTerm (σ : Nat → Nat) : LMTerm → LMTerm
    | .var x => .var (σ x)
    | .lam t => .lam (renLTerm (liftRen σ) t)
    | .app t u => .app (renLTerm σ t) (renLTerm σ u)
    | .mu c => .mu (renLCmd σ c)
    | .inl t => .inl (renLTerm σ t)
    | .inr t => .inr (renLTerm σ t)
    | .case s t₁ t₂ =>
        .case (renLTerm σ s) (renLTerm (liftRen σ) t₁) (renLTerm (liftRen σ) t₂)

  /-- Renames `λ`-variables in a command according to `σ : Nat → Nat`. -/
  def renLCmd (σ : Nat → Nat) : LMCmd → LMCmd
    | .cmd α t => .cmd α (renLTerm σ t)
    | .bot t => .bot (renLTerm σ t)
end

/-- Shifts all free `λ`-variables in a term up by `k`. -/
abbrev shiftLTerm (k : Nat) (t : LMTerm) : LMTerm := renLTerm (shiftFn k) t

/-- Shifts all free `λ`-variables in a command up by `k`. -/
abbrev shiftLCmd (k : Nat) (c : LMCmd) : LMCmd := renLCmd (shiftFn k) c

/-- Shifts `λ`-variables `≥ c` in a term up by `k`. -/
abbrev shiftLTermAt (c k : Nat) (t : LMTerm) : LMTerm := renLTerm (shiftAtFn c k) t

mutual
  /-- Renames `μ`-continuation names in a term according to `σ : Nat → Nat`, leaving
  `λ`-variables untouched. -/
  def renMTerm (σ : Nat → Nat) : LMTerm → LMTerm
    | .var x => .var x
    | .lam t => .lam (renMTerm σ t)
    | .app t u => .app (renMTerm σ t) (renMTerm σ u)
    | .mu c => .mu (renMCmd (liftRen σ) c)
    | .inl t => .inl (renMTerm σ t)
    | .inr t => .inr (renMTerm σ t)
    | .case s t₁ t₂ => .case (renMTerm σ s) (renMTerm σ t₁) (renMTerm σ t₂)

  /-- Renames `μ`-continuation names in a command according to `σ : Nat → Nat`. -/
  def renMCmd (σ : Nat → Nat) : LMCmd → LMCmd
    | .cmd α t => .cmd (σ α) (renMTerm σ t)
    | .bot t => .bot (renMTerm σ t)
end

/-- Shifts all free `μ`-names in a term up by `k`. -/
abbrev shiftMTerm (k : Nat) (t : LMTerm) : LMTerm := renMTerm (shiftFn k) t

/-- Shifts all free `μ`-names in a command up by `k`. -/
abbrev shiftMCmd (k : Nat) (c : LMCmd) : LMCmd := renMCmd (shiftFn k) c

/-- Unshifts free `μ`-names `> 0` down by `1` (used in Parigot's simplification rule `θ`). -/
abbrev unshiftMTerm (t : LMTerm) : LMTerm := renMTerm (unshiftAtFn 0) t

/-- Renames `μ`-name `0` to `α` and unshifts all `μ`-names `> 0` in a command (Parigot's `ρ`). -/
abbrev renM0Cmd (α : Nat) (c : LMCmd) : LMCmd := renMCmd (renM0Fn α) c

/-- `renLTerm` distributes over `applySpine`. -/
theorem renLTerm_applySpine (σ : Nat → Nat) (f : LMTerm) (us : List LMTerm) :
    renLTerm σ (applySpine f us) = applySpine (renLTerm σ f) (us.map (renLTerm σ)) := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih => exact ih (.app f u)

/-- `renMTerm` distributes over `applySpine`. -/
theorem renMTerm_applySpine (σ : Nat → Nat) (f : LMTerm) (us : List LMTerm) :
    renMTerm σ (applySpine f us) = applySpine (renMTerm σ f) (us.map (renMTerm σ)) := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih => exact ih (.app f u)

mutual
  /-- Identity law for `λ`-renaming on terms. -/
  @[simp] theorem renLTerm_id (t : LMTerm) : renLTerm id t = t := by
    cases t with
    | var _ => rfl
    | lam t => simp [renLTerm, renLTerm_id t]
    | app t u => simp [renLTerm, renLTerm_id t, renLTerm_id u]
    | mu c => simp [renLTerm, renLCmd_id c]
    | inl t => simp [renLTerm, renLTerm_id t]
    | inr t => simp [renLTerm, renLTerm_id t]
    | case s t₁ t₂ => simp [renLTerm, renLTerm_id s, renLTerm_id t₁, renLTerm_id t₂]

  /-- Identity law for `λ`-renaming on commands. -/
  @[simp] theorem renLCmd_id (c : LMCmd) : renLCmd id c = c := by
    cases c with
    | cmd _ t => simp [renLCmd, renLTerm_id t]
    | bot t => simp [renLCmd, renLTerm_id t]
end

mutual
  /-- Composition law for `λ`-renaming on terms. -/
  theorem renLTerm_comp (σ τ : Nat → Nat) (t : LMTerm) :
      renLTerm σ (renLTerm τ t) = renLTerm (σ ∘ τ) t := by
    cases t with
    | var _ => rfl
    | lam t => simp [renLTerm, renLTerm_comp, liftRen_comp]
    | app t u => simp [renLTerm, renLTerm_comp]
    | mu c => simp [renLTerm, renLCmd_comp]
    | inl t => simp [renLTerm, renLTerm_comp]
    | inr t => simp [renLTerm, renLTerm_comp]
    | case s t₁ t₂ => simp [renLTerm, renLTerm_comp, liftRen_comp]

  /-- Composition law for `λ`-renaming on commands. -/
  theorem renLCmd_comp (σ τ : Nat → Nat) (c : LMCmd) :
      renLCmd σ (renLCmd τ c) = renLCmd (σ ∘ τ) c := by
    cases c with
    | cmd _ t => simp [renLCmd, renLTerm_comp]
    | bot t => simp [renLCmd, renLTerm_comp]
end

mutual
  /-- Identity law for `μ`-renaming on terms. -/
  @[simp] theorem renMTerm_id (t : LMTerm) : renMTerm id t = t := by
    cases t with
    | var _ => rfl
    | lam t => simp [renMTerm, renMTerm_id t]
    | app t u => simp [renMTerm, renMTerm_id t, renMTerm_id u]
    | mu c => simp [renMTerm, renMCmd_id c]
    | inl t => simp [renMTerm, renMTerm_id t]
    | inr t => simp [renMTerm, renMTerm_id t]
    | case s t₁ t₂ => simp [renMTerm, renMTerm_id s, renMTerm_id t₁, renMTerm_id t₂]

  /-- Identity law for `μ`-renaming on commands. -/
  @[simp] theorem renMCmd_id (c : LMCmd) : renMCmd id c = c := by
    cases c with
    | cmd _ t => simp [renMCmd, renMTerm_id t]
    | bot t => simp [renMCmd, renMTerm_id t]
end

mutual
  /-- Composition law for `μ`-renaming on terms. -/
  theorem renMTerm_comp (σ τ : Nat → Nat) (t : LMTerm) :
      renMTerm σ (renMTerm τ t) = renMTerm (σ ∘ τ) t := by
    cases t with
    | var _ => rfl
    | lam t => simp [renMTerm, renMTerm_comp]
    | app t u => simp [renMTerm, renMTerm_comp]
    | mu c => simp [renMTerm, renMCmd_comp, liftRen_comp]
    | inl t => simp [renMTerm, renMTerm_comp]
    | inr t => simp [renMTerm, renMTerm_comp]
    | case s t₁ t₂ => simp [renMTerm, renMTerm_comp]

  /-- Composition law for `μ`-renaming on commands. -/
  theorem renMCmd_comp (σ τ : Nat → Nat) (c : LMCmd) :
      renMCmd σ (renMCmd τ c) = renMCmd (σ ∘ τ) c := by
    cases c with
    | cmd _ t => simp [renMCmd, renMTerm_comp]
    | bot t => simp [renMCmd, renMTerm_comp]
end

mutual
  /-- `λ`-renamings and `μ`-renamings commute unconditionally on terms. -/
  theorem renLTerm_renMTerm (σ τ : Nat → Nat) (t : LMTerm) :
      renLTerm σ (renMTerm τ t) = renMTerm τ (renLTerm σ t) := by
    cases t with
    | var _ => rfl
    | lam t => simp [renLTerm, renMTerm, renLTerm_renMTerm]
    | app t u => simp [renLTerm, renMTerm, renLTerm_renMTerm]
    | mu c => simp [renLTerm, renMTerm, renLCmd_renMCmd]
    | inl t => simp [renLTerm, renMTerm, renLTerm_renMTerm]
    | inr t => simp [renLTerm, renMTerm, renLTerm_renMTerm]
    | case s t₁ t₂ => simp [renLTerm, renMTerm, renLTerm_renMTerm]

  /-- `λ`-renamings and `μ`-renamings commute unconditionally on commands. -/
  theorem renLCmd_renMCmd (σ τ : Nat → Nat) (c : LMCmd) :
      renLCmd σ (renMCmd τ c) = renMCmd τ (renLCmd σ c) := by
    cases c with
    | cmd _ t => simp [renLCmd, renMCmd, renLTerm_renMTerm]
    | bot t => simp [renLCmd, renMCmd, renLTerm_renMTerm]
end

mutual
  /-- `λ`-renaming preserves free `μ`-name occurrences in terms. -/
  @[simp] theorem hasFreeM_renLTerm (α : Nat) (σ : Nat → Nat) (t : LMTerm) :
      hasFreeM α (renLTerm σ t) = hasFreeM α t := by
    cases t with
    | var _ => rfl
    | lam t => exact hasFreeM_renLTerm α (liftRen σ) t
    | app t u => simp [renLTerm, hasFreeM, hasFreeM_renLTerm]
    | mu c => exact hasFreeMCmd_renLCmd (α + 1) σ c
    | inl t => exact hasFreeM_renLTerm α σ t
    | inr t => exact hasFreeM_renLTerm α σ t
    | case s t₁ t₂ => simp [renLTerm, hasFreeM, hasFreeM_renLTerm]

  /-- `λ`-renaming preserves free `μ`-name occurrences in commands. -/
  @[simp] theorem hasFreeMCmd_renLCmd (α : Nat) (σ : Nat → Nat) (c : LMCmd) :
      hasFreeMCmd α (renLCmd σ c) = hasFreeMCmd α c := by
    cases c with
    | cmd β t => simp [renLCmd, hasFreeMCmd, hasFreeM_renLTerm]
    | bot t => exact hasFreeM_renLTerm α σ t
end

mutual
  /-- Shifting `μ`-names at cutoff `c` ensures `c` does not occur free in the result term. -/
  theorem hasFreeM_shiftAt_false (c : Nat) (t : LMTerm) :
      hasFreeM c (renMTerm (shiftAtFn c 1) t) = false := by
    cases t with
    | var _ => rfl
    | lam t => exact hasFreeM_shiftAt_false c t
    | app t u =>
        simp [renMTerm, hasFreeM, hasFreeM_shiftAt_false c t, hasFreeM_shiftAt_false c u]
    | mu d =>
        simp only [renMTerm, hasFreeM, liftRen_shiftAtFn]
        exact hasFreeMCmd_shiftAt_false (c + 1) d
    | inl t => exact hasFreeM_shiftAt_false c t
    | inr t => exact hasFreeM_shiftAt_false c t
    | case s t₁ t₂ =>
        simp [renMTerm, hasFreeM, hasFreeM_shiftAt_false c s,
          hasFreeM_shiftAt_false c t₁, hasFreeM_shiftAt_false c t₂]

  /-- Shifting `μ`-names at cutoff `c` ensures `c` does not occur free in the result command. -/
  theorem hasFreeMCmd_shiftAt_false (c : Nat) (d : LMCmd) :
      hasFreeMCmd c (renMCmd (shiftAtFn c 1) d) = false := by
    cases d with
    | cmd β t =>
        simp only [renMCmd, hasFreeMCmd, hasFreeM_shiftAt_false c t, Bool.or_false,
          decide_eq_false_iff_not, shiftAtFn]
        by_cases h : β < c <;> simp [h] <;> omega
    | bot t => exact hasFreeM_shiftAt_false c t
end

/-- `μ`-name `0` never occurs free in `shiftMTerm 1 t`. -/
@[simp] theorem hasFreeM_shiftMTerm1_zero (t : LMTerm) :
    hasFreeM 0 (shiftMTerm 1 t) = false := by
  have h := hasFreeM_shiftAt_false 0 t
  simpa [shiftAtFn_zero] using h

/-- `renM0Fn α` cancels `shiftMTerm 1` on terms. -/
@[simp] theorem renMTerm_renM0Fn_shiftMTerm1 (α : Nat) (t : LMTerm) :
    renMTerm (renM0Fn α) (shiftMTerm 1 t) = t := by
  rw [renMTerm_comp, renM0Fn_comp_shiftFn1, renMTerm_id]

/-- `unshiftMTerm` cancels `shiftMTerm 1` on terms. -/
@[simp] theorem unshiftMTerm_shiftMTerm1 (t : LMTerm) :
    unshiftMTerm (shiftMTerm 1 t) = t := by
  simp only [unshiftMTerm, shiftMTerm]
  rw [renMTerm_comp, unshiftAtFn0_comp_shiftFn1, renMTerm_id]

/-! ## Section 4: Standard Parallel and Single `λ`-Substitution -/

/-- Lifts a `λ`-substitution under a `λ`-binder (or `case` branch binder). -/
def liftSubstL (σ : Nat → LMTerm) : Nat → LMTerm
  | 0 => .var 0
  | n + 1 => shiftLTerm 1 (σ n)

/-- Shifts all free `μ`-names in the codomain of a `λ`-substitution by `1`. -/
def shiftMSubstL (σ : Nat → LMTerm) : Nat → LMTerm :=
  fun n => shiftMTerm 1 (σ n)

/-- Single-variable `λ`-substitution map at de Bruijn cutoff `k`: maps `k ↦ u`, fixes `< k`,
and decrements `> k` by `1`. -/
def substLAtFn (k : Nat) (u : LMTerm) : Nat → LMTerm :=
  fun n => if n < k then .var n else if n = k then u else .var (n - 1)

/-- Lifting `substLAtFn k u` shifts `k` to `k + 1` and shifts `u` by `1` in `λ`-space. -/
theorem liftSubstL_substLAtFn (k : Nat) (u : LMTerm) :
    liftSubstL (substLAtFn k u) = substLAtFn (k + 1) (shiftLTerm 1 u) := by
  funext n
  cases n with
  | zero => simp [liftSubstL, substLAtFn]
  | succ n =>
      simp only [liftSubstL, substLAtFn]
      by_cases h1 : n < k
      · have h1' : n + 1 < k + 1 := by omega
        simp [h1, h1', renLTerm, shiftFn]
      · by_cases h2 : n = k
        · subst h2
          simp [h1]
        · have h1' : ¬ (n + 1 < k + 1) := by omega
          have hn : n - 1 + 1 = n := by omega
          simp [h1, h2, h1', renLTerm, shiftFn, hn]

/-- Shifting `μ`-names in `substLAtFn k u` shifts `u` by `1` in `μ`-space. -/
theorem shiftMSubstL_substLAtFn (k : Nat) (u : LMTerm) :
    shiftMSubstL (substLAtFn k u) = substLAtFn k (shiftMTerm 1 u) := by
  funext n
  simp only [shiftMSubstL, substLAtFn]
  by_cases h1 : n < k
  · simp [h1, renMTerm]
  · by_cases h2 : n = k
    · simp [h2]
    · simp [h1, h2, renMTerm]

/-- `liftSubstL` and `shiftMSubstL` commute. -/
theorem liftSubstL_shiftMSubstL (σ : Nat → LMTerm) :
    liftSubstL (shiftMSubstL σ) = shiftMSubstL (liftSubstL σ) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [liftSubstL, shiftMSubstL, renLTerm_renMTerm]

mutual
  /-- Parallel `λ`-substitution `substLTerm σ t`, leaving `μ`-names unchanged. -/
  def substLTerm (σ : Nat → LMTerm) : LMTerm → LMTerm
    | .var x => σ x
    | .lam t => .lam (substLTerm (liftSubstL σ) t)
    | .app t u => .app (substLTerm σ t) (substLTerm σ u)
    | .mu c => .mu (substLCmd (shiftMSubstL σ) c)
    | .inl t => .inl (substLTerm σ t)
    | .inr t => .inr (substLTerm σ t)
    | .case s t₁ t₂ =>
        .case (substLTerm σ s)
          (substLTerm (liftSubstL σ) t₁)
          (substLTerm (liftSubstL σ) t₂)

  /-- Parallel `λ`-substitution on commands. -/
  def substLCmd (σ : Nat → LMTerm) : LMCmd → LMCmd
    | .cmd α t => .cmd α (substLTerm σ t)
    | .bot t => .bot (substLTerm σ t)
end

/-- Single-variable `λ`-substitution at cutoff `k`. -/
abbrev substLAt (k : Nat) (t u : LMTerm) : LMTerm := substLTerm (substLAtFn k u) t

/-- Single-variable `λ`-substitution at cutoff `k` on commands. -/
abbrev substLCmdAt (k : Nat) (c : LMCmd) (u : LMTerm) : LMCmd := substLCmd (substLAtFn k u) c

/-- Standard `β`-substitution `t[0 := u]` for terms. -/
abbrev substL0 (t u : LMTerm) : LMTerm := substLAt 0 t u

/-- Standard `β`-substitution `c[0 := u]` for commands. -/
abbrev substLCmd0 (c : LMCmd) (u : LMTerm) : LMCmd := substLCmdAt 0 c u

/-- `substLTerm` distributes over `applySpine`. -/
theorem substLTerm_applySpine (σ : Nat → LMTerm) (f : LMTerm) (us : List LMTerm) :
    substLTerm σ (applySpine f us) = applySpine (substLTerm σ f) (us.map (substLTerm σ)) := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih => exact ih (.app f u)

/-- `liftSubstL LMTerm.var = LMTerm.var`. -/
@[simp] theorem liftSubstL_var : liftSubstL LMTerm.var = LMTerm.var := by
  funext n; cases n <;> rfl

/-- `shiftMSubstL LMTerm.var = LMTerm.var`. -/
@[simp] theorem shiftMSubstL_var : shiftMSubstL LMTerm.var = LMTerm.var := by
  funext n; rfl

mutual
  /-- Identity law for parallel `λ`-substitution on terms. -/
  @[simp] theorem substLTerm_var (t : LMTerm) : substLTerm LMTerm.var t = t := by
    cases t with
    | var _ => rfl
    | lam t => simp [substLTerm, substLTerm_var t]
    | app t u => simp [substLTerm, substLTerm_var t, substLTerm_var u]
    | mu c => simp [substLTerm, substLCmd_var c]
    | inl t => simp [substLTerm, substLTerm_var t]
    | inr t => simp [substLTerm, substLTerm_var t]
    | case s t₁ t₂ => simp [substLTerm, substLTerm_var s, substLTerm_var t₁, substLTerm_var t₂]

  /-- Identity law for parallel `λ`-substitution on commands. -/
  @[simp] theorem substLCmd_var (c : LMCmd) : substLCmd LMTerm.var c = c := by
    cases c with
    | cmd _ t => simp [substLCmd, substLTerm_var t]
    | bot t => simp [substLCmd, substLTerm_var t]
end

/-- Lifting a `λ`-substitution composed with a `λ`-renaming. -/
theorem liftSubstL_comp_ren (σ : Nat → LMTerm) (ρ : Nat → Nat) :
    liftSubstL (σ ∘ ρ) = liftSubstL σ ∘ liftRen ρ := by
  funext n; cases n <;> rfl

mutual
  /-- Fusion of `λ`-substitution after `λ`-renaming on terms. -/
  theorem substLTerm_renLTerm (σ : Nat → LMTerm) (ρ : Nat → Nat) (t : LMTerm) :
      substLTerm σ (renLTerm ρ t) = substLTerm (σ ∘ ρ) t := by
    cases t with
    | var _ => rfl
    | lam t => simp [renLTerm, substLTerm, substLTerm_renLTerm, liftSubstL_comp_ren]
    | app t u => simp [renLTerm, substLTerm, substLTerm_renLTerm]
    | mu c => simp [renLTerm, substLTerm, substLCmd_renLCmd]; rfl
    | inl t => simp [renLTerm, substLTerm, substLTerm_renLTerm]
    | inr t => simp [renLTerm, substLTerm, substLTerm_renLTerm]
    | case s t₁ t₂ => simp [renLTerm, substLTerm, substLTerm_renLTerm, liftSubstL_comp_ren]

  /-- Fusion of `λ`-substitution after `λ`-renaming on commands. -/
  theorem substLCmd_renLCmd (σ : Nat → LMTerm) (ρ : Nat → Nat) (c : LMCmd) :
      substLCmd σ (renLCmd ρ c) = substLCmd (σ ∘ ρ) c := by
    cases c with
    | cmd _ t => simp [renLCmd, substLCmd, substLTerm_renLTerm]
    | bot t => simp [renLCmd, substLCmd, substLTerm_renLTerm]
end

/-- Helper for lifting `renLTerm ρ ∘ σ`. -/
theorem liftSubstL_renL (ρ : Nat → Nat) (σ : Nat → LMTerm) :
    liftSubstL (fun n => renLTerm ρ (σ n)) = fun n => renLTerm (liftRen ρ) (liftSubstL σ n) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [liftSubstL, renLTerm_comp, liftRen_comp_shiftFn1]

mutual
  /-- Fusion of `λ`-renaming after `λ`-substitution on terms. -/
  theorem renLTerm_substLTerm (ρ : Nat → Nat) (σ : Nat → LMTerm) (t : LMTerm) :
      renLTerm ρ (substLTerm σ t) = substLTerm (fun n => renLTerm ρ (σ n)) t := by
    cases t with
    | var _ => rfl
    | lam t => simp [renLTerm, substLTerm, renLTerm_substLTerm, liftSubstL_renL]
    | app t u => simp [renLTerm, substLTerm, renLTerm_substLTerm]
    | mu c =>
        simp only [renLTerm, substLTerm, renLCmd_substLCmd]
        congr 1; congr 1; funext n
        exact renLTerm_renMTerm ρ (shiftFn 1) (σ n)
    | inl t => simp [renLTerm, substLTerm, renLTerm_substLTerm]
    | inr t => simp [renLTerm, substLTerm, renLTerm_substLTerm]
    | case s t₁ t₂ => simp [renLTerm, substLTerm, renLTerm_substLTerm, liftSubstL_renL]

  /-- Fusion of `λ`-renaming after `λ`-substitution on commands. -/
  theorem renLCmd_substLCmd (ρ : Nat → Nat) (σ : Nat → LMTerm) (c : LMCmd) :
      renLCmd ρ (substLCmd σ c) = substLCmd (fun n => renLTerm ρ (σ n)) c := by
    cases c with
    | cmd _ t => simp [renLCmd, substLCmd, renLTerm_substLTerm]
    | bot t => simp [renLCmd, substLCmd, renLTerm_substLTerm]
end

/-- Helper for lifting `renMTerm ρ ∘ σ`. -/
theorem liftSubstL_renM (ρ : Nat → Nat) (σ : Nat → LMTerm) :
    liftSubstL (fun n => renMTerm ρ (σ n)) = fun n => renMTerm ρ (liftSubstL σ n) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [liftSubstL, renLTerm_renMTerm]

/-- Helper for shifting `renMTerm ρ ∘ σ` in `μ`-space. -/
theorem shiftMSubstL_renM (ρ : Nat → Nat) (σ : Nat → LMTerm) :
    shiftMSubstL (fun n => renMTerm ρ (σ n)) =
      fun n => renMTerm (liftRen ρ) (shiftMSubstL σ n) := by
  funext n
  simp only [shiftMSubstL, renMTerm_comp, liftRen_comp_shiftFn1]

mutual
  /-- Commutation of `μ`-renaming with `λ`-substitution on terms. -/
  theorem renMTerm_substLTerm (ρ : Nat → Nat) (σ : Nat → LMTerm) (t : LMTerm) :
      renMTerm ρ (substLTerm σ t) = substLTerm (fun n => renMTerm ρ (σ n)) (renMTerm ρ t) := by
    cases t with
    | var _ => rfl
    | lam t => simp [renMTerm, substLTerm, renMTerm_substLTerm, liftSubstL_renM]
    | app t u => simp [renMTerm, substLTerm, renMTerm_substLTerm]
    | mu c => simp [renMTerm, substLTerm, renMCmd_substLCmd, shiftMSubstL_renM]
    | inl t => simp [renMTerm, substLTerm, renMTerm_substLTerm]
    | inr t => simp [renMTerm, substLTerm, renMTerm_substLTerm]
    | case s t₁ t₂ => simp [renMTerm, substLTerm, renMTerm_substLTerm, liftSubstL_renM]

  /-- Commutation of `μ`-renaming with `λ`-substitution on commands. -/
  theorem renMCmd_substLCmd (ρ : Nat → Nat) (σ : Nat → LMTerm) (c : LMCmd) :
      renMCmd ρ (substLCmd σ c) = substLCmd (fun n => renMTerm ρ (σ n)) (renMCmd ρ c) := by
    cases c with
    | cmd _ t => simp [renMCmd, substLCmd, renMTerm_substLTerm]
    | bot t => simp [renMCmd, substLCmd, renMTerm_substLTerm]
end

/-- Helper for lifting the composition of two parallel `λ`-substitutions. -/
theorem liftSubstL_comp (σ τ : Nat → LMTerm) :
    liftSubstL (fun n => substLTerm σ (τ n)) =
      fun n => substLTerm (liftSubstL σ) (liftSubstL τ n) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [liftSubstL, renLTerm_substLTerm, substLTerm_renLTerm]
      rfl

/-- Helper for `μ`-shifting the composition of two parallel `λ`-substitutions. -/
theorem shiftMSubstL_comp (σ τ : Nat → LMTerm) :
    shiftMSubstL (fun n => substLTerm σ (τ n)) =
      fun n => substLTerm (shiftMSubstL σ) (shiftMSubstL τ n) := by
  funext n
  simp only [shiftMSubstL, shiftMTerm, renMTerm_substLTerm]
  rfl

mutual
  /-- Composition law for parallel `λ`-substitution on terms. -/
  theorem substLTerm_comp (σ τ : Nat → LMTerm) (t : LMTerm) :
      substLTerm σ (substLTerm τ t) = substLTerm (fun n => substLTerm σ (τ n)) t := by
    cases t with
    | var _ => rfl
    | lam t => simp [substLTerm, substLTerm_comp, liftSubstL_comp]
    | app t u => simp [substLTerm, substLTerm_comp]
    | mu c => simp [substLTerm, substLCmd_comp, shiftMSubstL_comp]
    | inl t => simp [substLTerm, substLTerm_comp]
    | inr t => simp [substLTerm, substLTerm_comp]
    | case s t₁ t₂ => simp [substLTerm, substLTerm_comp, liftSubstL_comp]

  /-- Composition law for parallel `λ`-substitution on commands. -/
  theorem substLCmd_comp (σ τ : Nat → LMTerm) (c : LMCmd) :
      substLCmd σ (substLCmd τ c) = substLCmd (fun n => substLTerm σ (τ n)) c := by
    cases c with
    | cmd _ t => simp [substLCmd, substLTerm_comp]
    | bot t => simp [substLCmd, substLTerm_comp]
end

/-- `substLAt k` cancels `shiftLTermAt k 1`. -/
@[simp] theorem substLAt_shiftLTermAt (k : Nat) (t u : LMTerm) :
    substLAt k (shiftLTermAt k 1 t) u = t := by
  simp only [substLAt, shiftLTermAt]
  rw [substLTerm_renLTerm]
  have hfn : substLAtFn k u ∘ shiftAtFn k 1 = LMTerm.var := by
    funext n
    simp only [Function.comp_apply, substLAtFn, shiftAtFn]
    by_cases h : n < k
    · simp [h]
    · have h1 : ¬ (n + 1 < k) := by omega
      have h2 : ¬ (n + 1 = k) := by omega
      simp [h, h1, h2]
  rw [hfn, substLTerm_var]

/-- `substL0` cancels `shiftLTerm 1`. -/
@[simp] theorem substL0_shiftLTerm1 (t u : LMTerm) :
    substL0 (shiftLTerm 1 t) u = t := by
  simpa [substL0, shiftLTermAt, shiftAtFn_zero] using substLAt_shiftLTermAt 0 t u

/-- Substitution lemma for single-variable `λ`-substitution (`t[0 := u][k := v]`). -/
theorem substLAt_substL0 (k : Nat) (t u v : LMTerm) :
    substLAt k (substL0 t u) v = substL0 (substLAt (k + 1) t (shiftLTerm 1 v)) (substLAt k u v) := by
  simp only [substLAt, substL0]
  rw [substLTerm_comp, substLTerm_comp]
  congr 1
  funext n
  cases n with
  | zero => simp [substLAtFn, substLTerm]
  | succ n =>
      simp only [substLAtFn]
      by_cases h1 : n < k
      · have h1' : n + 1 < k + 1 := by omega
        simp [h1, h1', substLTerm, substLAtFn]
      · by_cases h2 : n = k
        · subst h2
          simp [substLTerm, substLAtFn]
        · have h1' : ¬ (n + 1 < k + 1) := by omega
          have hneq : n ≠ 0 := by omega
          simp [h1, h2, h1', substLTerm, substLAtFn, hneq]

/-- `substLAt k` commutes with `renMTerm ρ`. -/
theorem renMTerm_substLAt (ρ : Nat → Nat) (k : Nat) (t u : LMTerm) :
    renMTerm ρ (substLAt k t u) = substLAt k (renMTerm ρ t) (renMTerm ρ u) := by
  rw [renMTerm_substLTerm]
  congr 1
  funext n
  simp only [substLAtFn]
  by_cases h1 : n < k
  · simp [h1, renMTerm]
  · by_cases h2 : n = k
    · simp [h2]
    · simp [h1, h2, renMTerm]

/-- `substLCmdAt k` commutes with `renMCmd ρ`. -/
theorem renMCmd_substLCmdAt (ρ : Nat → Nat) (k : Nat) (c : LMCmd) (u : LMTerm) :
    renMCmd ρ (substLCmdAt k c u) = substLCmdAt k (renMCmd ρ c) (renMTerm ρ u) := by
  rw [renMCmd_substLCmd]
  congr 1
  funext n
  simp only [substLAtFn]
  by_cases h1 : n < k
  · simp [h1, renMTerm]
  · by_cases h2 : n = k
    · simp [h2]
    · simp [h1, h2, renMTerm]

/-! ## Section 5: Parigot's Structural `μ`-Substitution and Commutation/Fusion Algebra -/

mutual
  /-- Parigot's structural `μ`-substitution on terms: replaces every free command `[α] v` inside
  `t` with `[α] (applySpine v' us)`, shifting `us` appropriately under `λ`- and `μ`-binders. -/
  def substStructTerm (α : Nat) (us : List LMTerm) : LMTerm → LMTerm
    | .var x => .var x
    | .lam t => .lam (substStructTerm α (us.map (shiftLTerm 1)) t)
    | .app t u => .app (substStructTerm α us t) (substStructTerm α us u)
    | .mu c => .mu (substStructCmd (α + 1) (us.map (shiftMTerm 1)) c)
    | .inl t => .inl (substStructTerm α us t)
    | .inr t => .inr (substStructTerm α us t)
    | .case s t₁ t₂ =>
        .case (substStructTerm α us s)
          (substStructTerm α (us.map (shiftLTerm 1)) t₁)
          (substStructTerm α (us.map (shiftLTerm 1)) t₂)

  /-- Parigot's structural `μ`-substitution on commands: replaces `[α] v` with
  `[α] (applySpine v' us)` and recurses structurally on all other commands. -/
  def substStructCmd (α : Nat) (us : List LMTerm) : LMCmd → LMCmd
    | .cmd β t =>
        let t' := substStructTerm α us t
        if β = α then .cmd β (applySpine t' us) else .cmd β t'
    | .bot t => .bot (substStructTerm α us t)
end

/-- Single-argument Parigot structural `μ`-substitution `t[α ⇐ · u]`. -/
abbrev substStruct1Term (α : Nat) (u : LMTerm) (t : LMTerm) : LMTerm :=
  substStructTerm α [u] t

/-- Single-argument Parigot structural `μ`-substitution `c[α ⇐ · u]` on commands. -/
abbrev substStruct1Cmd (α : Nat) (u : LMTerm) (c : LMCmd) : LMCmd :=
  substStructCmd α [u] c

/-- `substStructTerm` distributes over `applySpine`. -/
theorem substStructTerm_applySpine (α : Nat) (us : List LMTerm) (f : LMTerm) (vs : List LMTerm) :
    substStructTerm α us (applySpine f vs) =
      applySpine (substStructTerm α us f) (vs.map (substStructTerm α us)) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih => exact ih (.app f v)

mutual
  /-- Structural substitution with an empty spine is the identity on terms. -/
  @[simp] theorem substStructTerm_nil (α : Nat) (t : LMTerm) :
      substStructTerm α [] t = t := by
    cases t with
    | var _ => rfl
    | lam t => simp [substStructTerm, substStructTerm_nil α t]
    | app t u => simp [substStructTerm, substStructTerm_nil α t, substStructTerm_nil α u]
    | mu c => simp [substStructTerm, substStructCmd_nil (α + 1) c]
    | inl t => simp [substStructTerm, substStructTerm_nil α t]
    | inr t => simp [substStructTerm, substStructTerm_nil α t]
    | case s t₁ t₂ =>
        simp [substStructTerm, substStructTerm_nil α s,
          substStructTerm_nil α t₁, substStructTerm_nil α t₂]

  /-- Structural substitution with an empty spine is the identity on commands. -/
  @[simp] theorem substStructCmd_nil (α : Nat) (c : LMCmd) :
      substStructCmd α [] c = c := by
    cases c with
    | cmd β t =>
        simp only [substStructCmd, substStructTerm_nil α t, applySpine]
        split <;> rfl
    | bot t => simp [substStructCmd, substStructTerm_nil α t]
end

mutual
  /-- Structural substitution on a name `α` that does not occur free in `t` is the identity. -/
  theorem substStructTerm_of_not_free (α : Nat) (us : List LMTerm) (t : LMTerm)
      (h : hasFreeM α t = false) :
      substStructTerm α us t = t := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [substStructTerm]
        exact congrArg LMTerm.lam (substStructTerm_of_not_free α _ t h)
    | app t u =>
        simp only [hasFreeM, Bool.or_eq_false_iff] at h
        simp [substStructTerm, substStructTerm_of_not_free α us t h.1,
          substStructTerm_of_not_free α us u h.2]
    | mu c =>
        simp only [substStructTerm]
        exact congrArg LMTerm.mu (substStructCmd_of_not_free (α + 1) _ c h)
    | inl t =>
        simp only [substStructTerm]
        exact congrArg LMTerm.inl (substStructTerm_of_not_free α us t h)
    | inr t =>
        simp only [substStructTerm]
        exact congrArg LMTerm.inr (substStructTerm_of_not_free α us t h)
    | case s t₁ t₂ =>
        simp only [hasFreeM, Bool.or_eq_false_iff] at h
        simp [substStructTerm, substStructTerm_of_not_free α us s h.1.1,
          substStructTerm_of_not_free α _ t₁ h.1.2,
          substStructTerm_of_not_free α _ t₂ h.2]

  /-- Structural substitution on a name `α` that does not occur free in `c` is the identity. -/
  theorem substStructCmd_of_not_free (α : Nat) (us : List LMTerm) (c : LMCmd)
      (h : hasFreeMCmd α c = false) :
      substStructCmd α us c = c := by
    cases c with
    | cmd β t =>
        simp only [hasFreeMCmd, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
        simp [substStructCmd, h.1, substStructTerm_of_not_free α us t h.2]
    | bot t =>
        simp only [substStructCmd]
        exact congrArg LMCmd.bot (substStructTerm_of_not_free α us t h)
end

/-- Structural substitution at `0` leaves `shiftMTerm 1 t` unchanged because `0 ∉ fn(shiftMTerm 1 t)`. -/
@[simp] theorem substStructTerm_zero_shiftMTerm1 (us : List LMTerm) (t : LMTerm) :
    substStructTerm 0 us (shiftMTerm 1 t) = shiftMTerm 1 t :=
  substStructTerm_of_not_free 0 us (shiftMTerm 1 t) (hasFreeM_shiftMTerm1_zero t)

mutual
  /-- `λ`-renaming commutes with Parigot's structural `μ`-substitution on terms. -/
  theorem renLTerm_substStructTerm (ρ : Nat → Nat) (α : Nat) (us : List LMTerm) (t : LMTerm) :
      renLTerm ρ (substStructTerm α us t) =
        substStructTerm α (us.map (renLTerm ρ)) (renLTerm ρ t) := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [renLTerm, substStructTerm, renLTerm_substStructTerm, List.map_map]
        congr 1
        have hmap :
            (us.map (renLTerm (liftRen ρ) ∘ shiftLTerm 1)) =
              (us.map (shiftLTerm 1 ∘ renLTerm ρ)) := by
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_comp, liftRen_comp_shiftFn1]
        rw [hmap]
    | app t u =>
        simp [renLTerm, substStructTerm, renLTerm_substStructTerm]
    | mu c =>
        simp only [renLTerm, substStructTerm, renLCmd_substStructCmd, List.map_map]
        congr 1
        have hmap :
            (us.map (renLTerm ρ ∘ shiftMTerm 1)) =
              (us.map (shiftMTerm 1 ∘ renLTerm ρ)) := by
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]
    | inl t => simp [renLTerm, substStructTerm, renLTerm_substStructTerm]
    | inr t => simp [renLTerm, substStructTerm, renLTerm_substStructTerm]
    | case s t₁ t₂ =>
        simp only [renLTerm, substStructTerm, renLTerm_substStructTerm, List.map_map]
        have hmap :
            (us.map (renLTerm (liftRen ρ) ∘ shiftLTerm 1)) =
              (us.map (shiftLTerm 1 ∘ renLTerm ρ)) := by
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_comp, liftRen_comp_shiftFn1]
        rw [hmap]

  /-- `λ`-renaming commutes with Parigot's structural `μ`-substitution on commands. -/
  theorem renLCmd_substStructCmd (ρ : Nat → Nat) (α : Nat) (us : List LMTerm) (c : LMCmd) :
      renLCmd ρ (substStructCmd α us c) =
        substStructCmd α (us.map (renLTerm ρ)) (renLCmd ρ c) := by
    cases c with
    | cmd β t =>
        simp only [renLCmd, substStructCmd]
        split
        · simp [renLCmd, renLTerm_applySpine, renLTerm_substStructTerm]
        · simp [renLCmd, renLTerm_substStructTerm]
    | bot t => simp [renLCmd, substStructCmd, renLTerm_substStructTerm]
end

mutual
  /-- Injective `μ`-renaming commutes with Parigot's structural `μ`-substitution on terms. -/
  theorem renMTerm_substStructTerm_inj (ρ : Nat → Nat) (hinj : Function.Injective ρ)
      (α : Nat) (us : List LMTerm) (t : LMTerm) :
      renMTerm ρ (substStructTerm α us t) =
        substStructTerm (ρ α) (us.map (renMTerm ρ)) (renMTerm ρ t) := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [renMTerm, substStructTerm, renMTerm_substStructTerm_inj ρ hinj, List.map_map]
        congr 1
        have hmap :
            (us.map (renMTerm ρ ∘ shiftLTerm 1)) =
              (us.map (shiftLTerm 1 ∘ renMTerm ρ)) := by
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]
    | app t u =>
        simp [renMTerm, substStructTerm, renMTerm_substStructTerm_inj ρ hinj]
    | mu c =>
        have hinj' : Function.Injective (liftRen ρ) := by
          intro a b h
          cases a <;> cases b <;> simp [liftRen] at h
          · rfl
          · exact congrArg Nat.succ (hinj h)
        simp only [renMTerm, substStructTerm, renMCmd_substStructCmd_inj (liftRen ρ) hinj',
          List.map_map, liftRen]
        congr 1
        have hmap :
            (us.map (renMTerm (liftRen ρ) ∘ shiftMTerm 1)) =
              (us.map (shiftMTerm 1 ∘ renMTerm ρ)) := by
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, shiftMTerm, renMTerm_comp, liftRen_comp_shiftFn1]
        rw [hmap]
    | inl t => simp [renMTerm, substStructTerm, renMTerm_substStructTerm_inj ρ hinj]
    | inr t => simp [renMTerm, substStructTerm, renMTerm_substStructTerm_inj ρ hinj]
    | case s t₁ t₂ =>
        simp only [renMTerm, substStructTerm, renMTerm_substStructTerm_inj ρ hinj, List.map_map]
        have hmap :
            (us.map (renMTerm ρ ∘ shiftLTerm 1)) =
              (us.map (shiftLTerm 1 ∘ renMTerm ρ)) := by
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]

  /-- Injective `μ`-renaming commutes with Parigot's structural `μ`-substitution on commands. -/
  theorem renMCmd_substStructCmd_inj (ρ : Nat → Nat) (hinj : Function.Injective ρ)
      (α : Nat) (us : List LMTerm) (c : LMCmd) :
      renMCmd ρ (substStructCmd α us c) =
        substStructCmd (ρ α) (us.map (renMTerm ρ)) (renMCmd ρ c) := by
    cases c with
    | cmd β t =>
        simp only [renMCmd, substStructCmd]
        by_cases h : β = α
        · subst h
          simp [renMCmd, renMTerm_applySpine, renMTerm_substStructTerm_inj ρ hinj]
        · have h' : ρ β ≠ ρ α := fun heq => h (hinj heq)
          simp [h, h', renMCmd, renMTerm_substStructTerm_inj ρ hinj]
    | bot t => simp [renMCmd, substStructCmd, renMTerm_substStructTerm_inj ρ hinj]
end

/-- `shiftMTerm 1` commutes with `substStructTerm` (shifting target name `α` to `α + 1`). -/
theorem shiftMTerm1_substStructTerm (α : Nat) (us : List LMTerm) (t : LMTerm) :
    shiftMTerm 1 (substStructTerm α us t) =
      substStructTerm (α + 1) (us.map (shiftMTerm 1)) (shiftMTerm 1 t) :=
  renMTerm_substStructTerm_inj (shiftFn 1) (fun _ _ h => by simpa [shiftFn] using h) α us t

/-- `shiftMCmd 1` commutes with `substStructCmd` (shifting target name `α` to `α + 1`). -/
theorem shiftMCmd1_substStructCmd (α : Nat) (us : List LMTerm) (c : LMCmd) :
    shiftMCmd 1 (substStructCmd α us c) =
      substStructCmd (α + 1) (us.map (shiftMTerm 1)) (shiftMCmd 1 c) :=
  renMCmd_substStructCmd_inj (shiftFn 1) (fun _ _ h => by simpa [shiftFn] using h) α us c

/-- Mapping a function that fixes every element of `l` returns `l` unchanged. -/
private theorem list_map_eq_self {α : Type} {l : List α} {f : α → α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

mutual
  /-- **Structural Spine Fusion (Terms):** Two consecutive structural substitutions on the same
  name `α`, when `α` does not occur free in `us`, fuse into a single substitution with `us ++ vs`. -/
  theorem substStructTerm_spine_fusion (α : Nat) (us vs : List LMTerm) (t : LMTerm)
      (hfree : ∀ u ∈ us, hasFreeM α u = false) :
      substStructTerm α vs (substStructTerm α us t) = substStructTerm α (us ++ vs) t := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [substStructTerm, List.map_append]
        congr 1
        apply substStructTerm_spine_fusion α (us.map (shiftLTerm 1)) (vs.map (shiftLTerm 1)) t
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        simpa using hfree u hu
    | app t u =>
        simp [substStructTerm, substStructTerm_spine_fusion α us vs t hfree,
          substStructTerm_spine_fusion α us vs u hfree]
    | mu c =>
        simp only [substStructTerm, List.map_append]
        congr 1
        apply substStructCmd_spine_fusion (α + 1) (us.map (shiftMTerm 1)) (vs.map (shiftMTerm 1)) c
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        -- Since `α ∉ fn(u)`, `α + 1 ∉ fn(shiftMTerm 1 u)`
        exact hasFreeM_shiftMTerm1_succ α u (hfree u hu)
    | inl t =>
        simp [substStructTerm, substStructTerm_spine_fusion α us vs t hfree]
    | inr t =>
        simp [substStructTerm, substStructTerm_spine_fusion α us vs t hfree]
    | case s t₁ t₂ =>
        simp only [substStructTerm, List.map_append]
        have hfL : ∀ w ∈ us.map (shiftLTerm 1), hasFreeM α w = false := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
          simpa using hfree u hu
        rw [substStructTerm_spine_fusion α us vs s hfree,
          substStructTerm_spine_fusion α _ _ t₁ hfL,
          substStructTerm_spine_fusion α _ _ t₂ hfL]

  /-- **Structural Spine Fusion (Commands):** Fuses consecutive structural substitutions on `α`
  when `α` is not free in `us`. -/
  theorem substStructCmd_spine_fusion (α : Nat) (us vs : List LMTerm) (c : LMCmd)
      (hfree : ∀ u ∈ us, hasFreeM α u = false) :
      substStructCmd α vs (substStructCmd α us c) = substStructCmd α (us ++ vs) c := by
    cases c with
    | cmd β t =>
        simp only [substStructCmd]
        by_cases h : β = α
        · subst h
          simp only [↓reduceIte, substStructCmd, substStructTerm_applySpine,
            substStructTerm_spine_fusion β us vs t hfree]
          have hmap : us.map (substStructTerm β vs) = us :=
            list_map_eq_self (fun u hu => substStructTerm_of_not_free β vs u (hfree u hu))
          rw [hmap, applySpine_append]
        · simp [h, substStructCmd, substStructTerm_spine_fusion α us vs t hfree]
    | bot t =>
        simp [substStructCmd, substStructTerm_spine_fusion α us vs t hfree]

  /-- Helper: `hasFreeM (α + 1) (shiftMTerm 1 t) = hasFreeM α t`. -/
  theorem hasFreeM_shiftMTerm1_succ (α : Nat) (t : LMTerm) (h : hasFreeM α t = false) :
      hasFreeM (α + 1) (shiftMTerm 1 t) = false := by
    have heq := hasFreeM_renMTerm_shiftFn1 α t
    rw [heq]; exact h

  /-- `hasFreeM (α + 1) (shiftMTerm 1 t) = hasFreeM α t` (generalized to `shiftAtFn c 1`). -/
  theorem hasFreeM_renMTerm_shiftFn1 (α : Nat) (t : LMTerm) :
      hasFreeM (α + 1) (shiftMTerm 1 t) = hasFreeM α t := by
    have h := hasFreeM_renMTerm_shiftAtFn 0 α t
    simpa [shiftAtFn, shiftMTerm, shiftFn] using h

  /-- Generalized free-name preservation under `shiftAtFn c 1` on terms. -/
  theorem hasFreeM_renMTerm_shiftAtFn (c α : Nat) (t : LMTerm) :
      hasFreeM (shiftAtFn c 1 α) (renMTerm (shiftAtFn c 1) t) = hasFreeM α t := by
    cases t with
    | var _ => rfl
    | lam t => exact hasFreeM_renMTerm_shiftAtFn c α t
    | app t u =>
        simp [renMTerm, hasFreeM, hasFreeM_renMTerm_shiftAtFn c α t,
          hasFreeM_renMTerm_shiftAtFn c α u]
    | mu d =>
        simp only [renMTerm, hasFreeM, liftRen_shiftAtFn]
        have hstep : shiftAtFn c 1 α + 1 = shiftAtFn (c + 1) 1 (α + 1) := by
          simp only [shiftAtFn]
          by_cases h : α < c <;> simp [h] <;> omega
        rw [hstep]
        exact hasFreeMCmd_renMCmd_shiftAtFn (c + 1) (α + 1) d
    | inl t => exact hasFreeM_renMTerm_shiftAtFn c α t
    | inr t => exact hasFreeM_renMTerm_shiftAtFn c α t
    | case s t₁ t₂ =>
        simp [renMTerm, hasFreeM, hasFreeM_renMTerm_shiftAtFn c α s,
          hasFreeM_renMTerm_shiftAtFn c α t₁, hasFreeM_renMTerm_shiftAtFn c α t₂]

  /-- Generalized free-name preservation under `shiftAtFn c 1` on commands. -/
  theorem hasFreeMCmd_renMCmd_shiftAtFn (c α : Nat) (d : LMCmd) :
      hasFreeMCmd (shiftAtFn c 1 α) (renMCmd (shiftAtFn c 1) d) = hasFreeMCmd α d := by
    cases d with
    | cmd β t =>
        simp only [renMCmd, hasFreeMCmd, hasFreeM_renMTerm_shiftAtFn c α t]
        have hinj : (shiftAtFn c 1 β = shiftAtFn c 1 α) ↔ (β = α) := by
          constructor
          · intro h
            simp only [shiftAtFn] at h
            by_cases h1 : β < c <;> by_cases h2 : α < c <;> simp [h1, h2] at h <;> omega
          · intro h; rw [h]
        simp [hinj]
    | bot t => exact hasFreeM_renMTerm_shiftAtFn c α t
end

/-- Specialized structural spine fusion at `μ`-index `0` for `shiftMTerm 1`-lifted spines. -/
theorem substStructCmd_zero_fusion (c : LMCmd) (us vs : List LMTerm) :
    substStructCmd 0 (vs.map (shiftMTerm 1)) (substStructCmd 0 (us.map (shiftMTerm 1)) c) =
      substStructCmd 0 ((us ++ vs).map (shiftMTerm 1)) c := by
  rw [List.map_append]
  apply substStructCmd_spine_fusion 0 (us.map (shiftMTerm 1)) (vs.map (shiftMTerm 1)) c
  intro w hw
  rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
  exact hasFreeM_shiftMTerm1_zero u

/-- Cutoff-generalized renaming map `renMAtFn c α`: maps `c ↦ α`, fixes `< c`, decrements `> c`. -/
def renMAtFn (c α : Nat) (n : Nat) : Nat :=
  if n < c then n else if n = c then α else n - 1

/-- `renMAtFn 0 α = renM0Fn α`. -/
@[simp] theorem renMAtFn_zero (α : Nat) : renMAtFn 0 α = renM0Fn α := by
  funext n; cases n <;> simp [renMAtFn, renM0Fn]

/-- `liftRen (renMAtFn c α) = renMAtFn (c + 1) (α + 1)`. -/
@[simp] theorem liftRen_renMAtFn (c α : Nat) :
    liftRen (renMAtFn c α) = renMAtFn (c + 1) (α + 1) := by
  funext n
  cases n with
  | zero => simp [liftRen, renMAtFn]
  | succ n =>
      simp only [liftRen, renMAtFn]
      by_cases h1 : n < c
      · have h1' : n + 1 < c + 1 := by omega
        simp [h1, h1']
      · by_cases h2 : n = c
        · subst h2; simp [h1]
        · have h1' : ¬ (n + 1 < c + 1) := by omega
          have hn : n - 1 + 1 = n := by omega
          simp [h1, h2, h1', hn]

/-- `renMAtFn c α ∘ shiftAtFn c 1 = id` unconditionally. -/
@[simp] theorem renMAtFn_comp_shiftAtFn (c α : Nat) :
    renMAtFn c α ∘ shiftAtFn c 1 = id := by
  funext n
  simp only [Function.comp_apply, renMAtFn, shiftAtFn, id_eq]
  by_cases h : n < c
  · simp [h]
  · have h1 : ¬ (n + 1 < c) := by omega
    have h2 : ¬ (n + 1 = c) := by omega
    simp [h, h1, h2]

/-- `shiftAtFn c 1 α` maps to `α` under `renMAtFn c α`. -/
@[simp] theorem renMAtFn_shiftAtFn_self (c α : Nat) :
    renMAtFn c α (shiftAtFn c 1 α) = α := by
  have h := congrFun (renMAtFn_comp_shiftAtFn c α) α
  simpa using h

/-- `renMTerm (renMAtFn c α)` cancels `renMTerm (shiftAtFn c 1)` on terms. -/
@[simp] theorem renMTerm_renMAtFn_shiftAtFn (c α : Nat) (t : LMTerm) :
    renMTerm (renMAtFn c α) (renMTerm (shiftAtFn c 1) t) = t := by
  rw [renMTerm_comp, renMAtFn_comp_shiftAtFn, renMTerm_id]

mutual
  /-- **Structural–Renaming Fusion (Terms, general cutoff `c`):**
  Commutes `substStructTerm α ws` past `renMTerm (renMAtFn c α)` (merging names `c` and
  `shiftAtFn c 1 α` into `α`). -/
  theorem substStructTerm_renMAt_fusion (c α : Nat) (ws : List LMTerm) (t : LMTerm) :
      substStructTerm α ws (renMTerm (renMAtFn c α) t) =
        renMTerm (renMAtFn c α)
          (substStructTerm c (ws.map (renMTerm (shiftAtFn c 1)))
            (substStructTerm (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1))) t)) := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [renMTerm, substStructTerm, substStructTerm_renMAt_fusion c α, List.map_map]
        have hmap :
            (ws.map (renMTerm (shiftAtFn c 1) ∘ shiftLTerm 1)) =
              (ws.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1))) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]
    | app t u =>
        simp [renMTerm, substStructTerm, substStructTerm_renMAt_fusion c α]
    | mu d =>
        simp only [renMTerm, substStructTerm, liftRen_renMAtFn,
          substStructCmd_renMAt_fusion (c + 1) (α + 1), List.map_map]
        have hshift : shiftAtFn c 1 α + 1 = shiftAtFn (c + 1) 1 (α + 1) := by
          simp only [shiftAtFn]
          by_cases h : α < c <;> simp [h] <;> omega
        have hmap :
            (ws.map (renMTerm (shiftAtFn (c + 1) 1) ∘ shiftMTerm 1)) =
              (ws.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn c 1))) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, renMTerm_comp]
          rw [← shiftFn1_comp_shiftAtFn c]
        rw [hshift, hmap]
    | inl t => simp [renMTerm, substStructTerm, substStructTerm_renMAt_fusion c α]
    | inr t => simp [renMTerm, substStructTerm, substStructTerm_renMAt_fusion c α]
    | case s t₁ t₂ =>
        simp only [renMTerm, substStructTerm, substStructTerm_renMAt_fusion c α, List.map_map]
        have hmap :
            (ws.map (renMTerm (shiftAtFn c 1) ∘ shiftLTerm 1)) =
              (ws.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1))) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]

  /-- **Structural–Renaming Fusion (Commands, general cutoff `c`):**
  Commutes `substStructCmd α ws` past `renMCmd (renMAtFn c α)`. -/
  theorem substStructCmd_renMAt_fusion (c α : Nat) (ws : List LMTerm) (d : LMCmd) :
      substStructCmd α ws (renMCmd (renMAtFn c α) d) =
        renMCmd (renMAtFn c α)
          (substStructCmd c (ws.map (renMTerm (shiftAtFn c 1)))
            (substStructCmd (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1))) d)) := by
    cases d with
    | cmd β t =>
        simp only [renMCmd, substStructCmd]
        have hne_c : shiftAtFn c 1 α ≠ c := by
          simp only [shiftAtFn]
          by_cases h : α < c <;> simp [h] <;> omega
        by_cases hβc : β = c
        · subst hβc
          have hβne : β ≠ shiftAtFn β 1 α := Ne.symm hne_c
          have hren : renMAtFn β α β = α := by simp [renMAtFn]
          simp only [hren, hβne, ↓reduceIte, substStructCmd, renMCmd,
            renMTerm_applySpine, List.map_map]
          have hmap : ws.map (renMTerm (renMAtFn β α) ∘ renMTerm (shiftAtFn β 1)) = ws :=
            list_map_eq_self (fun w _ => by
              simp only [Function.comp_apply, renMTerm_renMAtFn_shiftAtFn])
          rw [hmap, substStructTerm_renMAt_fusion β α ws t]
        · by_cases hβα : β = shiftAtFn c 1 α
          · subst hβα
            have hren : renMAtFn c α (shiftAtFn c 1 α) = α := renMAtFn_shiftAtFn_self c α
            simp only [hren, ↓reduceIte, substStructCmd, hβc, renMCmd,
              substStructTerm_applySpine, renMTerm_applySpine, List.map_map]
            have hmap1 :
                ws.map (renMTerm (renMAtFn c α) ∘
                    substStructTerm c (ws.map (renMTerm (shiftAtFn c 1))) ∘
                    renMTerm (shiftAtFn c 1)) = ws :=
              list_map_eq_self (fun w _ => by
                simp only [Function.comp_apply]
                rw [substStructTerm_of_not_free c _ _ (hasFreeM_shiftAt_false c w),
                  renMTerm_renMAtFn_shiftAtFn])
            rw [hmap1, substStructTerm_renMAt_fusion c α ws t]
          · have hren_ne : renMAtFn c α β ≠ α := by
              simp only [renMAtFn]
              simp only [shiftAtFn] at hβα
              by_cases h1 : β < c
              · simp [h1]
                by_cases h2 : α < c <;> simp [h2] at hβα <;> omega
              · simp [h1, hβc]
                by_cases h2 : α < c <;> simp [h2] at hβα <;> omega
            simp only [hren_ne, hβα, ↓reduceIte, substStructCmd, hβc, renMCmd]
            rw [substStructTerm_renMAt_fusion c α ws t]
    | bot t =>
        simp [renMCmd, substStructCmd, substStructTerm_renMAt_fusion c α]
end

mutual
  /-- **Distinct-Name Structural Commutation (Terms, general cutoff `c` and `α`):**
  Structural substitutions on `c` (with `shiftAtFn c 1`-lifted spine `vs`) and on `shiftAtFn c 1 α`
  (with `shiftAtFn c 1`-lifted spine `ws`) commute up to structurally substituting into `vs`. -/
  theorem substStructTerm_comm_distinct (c α : Nat) (vs ws : List LMTerm) (t : LMTerm) :
      substStructTerm (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1)))
          (substStructTerm c (vs.map (renMTerm (shiftAtFn c 1))) t) =
        substStructTerm c ((vs.map (substStructTerm α ws)).map (renMTerm (shiftAtFn c 1)))
          (substStructTerm (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1))) t) := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [substStructTerm, List.map_map]
        have hmap_w :
            ws.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1)) =
              (ws.map (shiftLTerm 1)).map (renMTerm (shiftAtFn c 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro w _; simp only [Function.comp_apply, renLTerm_renMTerm]
        have hmap_v :
            vs.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1)) =
              (vs.map (shiftLTerm 1)).map (renMTerm (shiftAtFn c 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v _; simp only [Function.comp_apply, renLTerm_renMTerm]
        have hmap_sv :
            vs.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1) ∘ substStructTerm α ws) =
              ((vs.map (shiftLTerm 1)).map (substStructTerm α (ws.map (shiftLTerm 1)))).map
                (renMTerm (shiftAtFn c 1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro v _
          simp only [Function.comp_apply, renLTerm_renMTerm, renLTerm_substStructTerm]
        rw [hmap_w, hmap_v, substStructTerm_comm_distinct c α (vs.map (shiftLTerm 1))
          (ws.map (shiftLTerm 1)) t, ← hmap_sv]
    | app t u =>
        simp [substStructTerm, substStructTerm_comm_distinct c α vs ws t,
          substStructTerm_comm_distinct c α vs ws u]
    | mu d =>
        simp only [substStructTerm, List.map_map]
        have hshift : shiftAtFn c 1 α + 1 = shiftAtFn (c + 1) 1 (α + 1) := by
          simp only [shiftAtFn]
          by_cases h : α < c <;> simp [h] <;> omega
        have hmap_w :
            ws.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn c 1)) =
              (ws.map (shiftMTerm 1)).map (renMTerm (shiftAtFn (c + 1) 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, shiftMTerm, renMTerm_comp, shiftFn1_comp_shiftAtFn]
        have hmap_v :
            vs.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn c 1)) =
              (vs.map (shiftMTerm 1)).map (renMTerm (shiftAtFn (c + 1) 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v _
          simp only [Function.comp_apply, shiftMTerm, renMTerm_comp, shiftFn1_comp_shiftAtFn]
        have hmap_sv :
            vs.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn c 1) ∘ substStructTerm α ws) =
              ((vs.map (shiftMTerm 1)).map (substStructTerm (α + 1) (ws.map (shiftMTerm 1)))).map
                (renMTerm (shiftAtFn (c + 1) 1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro v _
          simp only [Function.comp_apply, shiftMTerm]
          rw [renMTerm_comp, shiftFn1_comp_shiftAtFn, ← renMTerm_comp]
          exact congrArg (renMTerm (shiftAtFn (c + 1) 1)) (shiftMTerm1_substStructTerm α ws v)
        rw [hshift, hmap_w, hmap_v,
          substStructCmd_comm_distinct (c + 1) (α + 1) (vs.map (shiftMTerm 1))
            (ws.map (shiftMTerm 1)) d,
          ← hmap_sv]
    | inl t => simp [substStructTerm, substStructTerm_comm_distinct c α vs ws t]
    | inr t => simp [substStructTerm, substStructTerm_comm_distinct c α vs ws t]
    | case s t₁ t₂ =>
        simp only [substStructTerm, List.map_map]
        have hmap_w :
            ws.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1)) =
              (ws.map (shiftLTerm 1)).map (renMTerm (shiftAtFn c 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro w _; simp only [Function.comp_apply, renLTerm_renMTerm]
        have hmap_v :
            vs.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1)) =
              (vs.map (shiftLTerm 1)).map (renMTerm (shiftAtFn c 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v _; simp only [Function.comp_apply, renLTerm_renMTerm]
        have hmap_sv :
            vs.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1) ∘ substStructTerm α ws) =
              ((vs.map (shiftLTerm 1)).map (substStructTerm α (ws.map (shiftLTerm 1)))).map
                (renMTerm (shiftAtFn c 1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro v _
          simp only [Function.comp_apply, renLTerm_renMTerm, renLTerm_substStructTerm]
        rw [substStructTerm_comm_distinct c α vs ws s, hmap_w, hmap_v,
          substStructTerm_comm_distinct c α (vs.map (shiftLTerm 1)) (ws.map (shiftLTerm 1)) t₁,
          substStructTerm_comm_distinct c α (vs.map (shiftLTerm 1)) (ws.map (shiftLTerm 1)) t₂,
          ← hmap_sv]
        simp only [List.map_map]

  /-- **Distinct-Name Structural Commutation (Commands):** -/
  theorem substStructCmd_comm_distinct (c α : Nat) (vs ws : List LMTerm) (d : LMCmd) :
      substStructCmd (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1)))
          (substStructCmd c (vs.map (renMTerm (shiftAtFn c 1))) d) =
        substStructCmd c ((vs.map (substStructTerm α ws)).map (renMTerm (shiftAtFn c 1)))
          (substStructCmd (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1))) d) := by
    cases d with
    | cmd β t =>
        simp only [substStructCmd]
        have hne_c : shiftAtFn c 1 α ≠ c := by
          simp only [shiftAtFn]
          by_cases h : α < c <;> simp [h] <;> omega
        have hinj : Function.Injective (shiftAtFn c 1) := by
          intro a b h
          simp only [shiftAtFn] at h
          by_cases h1 : a < c <;> by_cases h2 : b < c <;> simp [h1, h2] at h <;> omega
        by_cases hβc : β = c
        · subst hβc
          have hβne : β ≠ shiftAtFn β 1 α := Ne.symm hne_c
          simp only [↓reduceIte, substStructCmd, hβne, substStructTerm_applySpine, List.map_map]
          rw [substStructTerm_comm_distinct β α vs ws t]
          have hmap :
              vs.map (substStructTerm (shiftAtFn β 1 α) (ws.map (renMTerm (shiftAtFn β 1))) ∘
                  renMTerm (shiftAtFn β 1)) =
                vs.map (renMTerm (shiftAtFn β 1) ∘ substStructTerm α ws) := by
            apply List.map_congr_left
            intro v _
            simp only [Function.comp_apply]
            exact (renMTerm_substStructTerm_inj (shiftAtFn β 1) hinj α ws v).symm
          rw [hmap]
          simp only [List.map_map]
        · by_cases hβα : β = shiftAtFn c 1 α
          · subst hβα
            simp only [hβc, ↓reduceIte, substStructCmd, substStructTerm_applySpine]
            rw [substStructTerm_comm_distinct c α vs ws t]
            have hmap :
                (ws.map (renMTerm (shiftAtFn c 1))).map
                    (substStructTerm c
                      ((vs.map (substStructTerm α ws)).map (renMTerm (shiftAtFn c 1)))) =
                  ws.map (renMTerm (shiftAtFn c 1)) :=
              list_map_eq_self (fun w hw => by
                rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
                exact substStructTerm_of_not_free c _ _ (hasFreeM_shiftAt_false c u))
            rw [hmap]
          simp only [List.map_map]
          · simp [hβc, hβα, substStructCmd, substStructTerm_comm_distinct c α vs ws t]
    | bot t =>
        simp [substStructCmd, substStructTerm_comm_distinct c α vs ws t]
end

/-- Specialized distinct-name structural commutation at `0` vs `α + 1` (used in `ParTerm.par_mu_spine`). -/
theorem substStructCmd_comm_zero_succ (α : Nat) (vs ws : List LMTerm) (c : LMCmd) :
    substStructCmd (α + 1) (ws.map (shiftMTerm 1))
        (substStructCmd 0 (vs.map (shiftMTerm 1)) c) =
      substStructCmd 0 ((vs.map (substStructTerm α ws)).map (shiftMTerm 1))
        (substStructCmd (α + 1) (ws.map (shiftMTerm 1)) c) := by
  simpa [shiftAtFn_zero, shiftFn] using substStructCmd_comm_distinct 0 α vs ws c

/-- **Parigot Structural–Renaming–Spine Fusion (used in `ParCmd.par_rho_spine`):**
Applying `substStructCmd α ws` after `renM0Cmd α (substStructCmd 0 (vs.map (shiftMTerm 1)) d)`
equals structurally substituting `ws` on `α + 1`, then substituting `(vs[α ⇐ ws] ++ ws)` on `0`,
and then renaming `0 := α`. -/
theorem substStructCmd_renM0_spine_fusion (α : Nat) (vs ws : List LMTerm) (d : LMCmd) :
    substStructCmd α ws (renM0Cmd α (substStructCmd 0 (vs.map (shiftMTerm 1)) d)) =
      renM0Cmd α
        (substStructCmd 0 (((vs.map (substStructTerm α ws)) ++ ws).map (shiftMTerm 1))
          (substStructCmd (α + 1) (ws.map (shiftMTerm 1)) d)) := by
  have h1 := substStructCmd_renMAt_fusion 0 α ws (substStructCmd 0 (vs.map (shiftMTerm 1)) d)
  simp only [renMAtFn_zero, shiftAtFn_zero, shiftFn] at h1
  rw [h1, substStructCmd_comm_zero_succ α vs ws d, substStructCmd_zero_fusion]

/-- Helper: `shiftLTerm 1 ∘ shiftLTermAt k 1 = shiftLTermAt (k + 1) 1 ∘ shiftLTerm 1`. -/
theorem shiftLTerm1_shiftLTermAt (k : Nat) (t : LMTerm) :
    shiftLTerm 1 (shiftLTermAt k 1 t) = shiftLTermAt (k + 1) 1 (shiftLTerm 1 t) := by
  simp only [shiftLTerm, shiftLTermAt]
  rw [renLTerm_comp, renLTerm_comp]
  congr 1
  exact shiftFn1_comp_shiftAtFn k

mutual
  /-- **Structural–`λ`-Substitution Commutation (Terms):**
  Parigot's structural `μ`-substitution commutes with single-variable `λ`-substitution `substLAt k`. -/
  theorem substStructTerm_substLAt (α k : Nat) (ws : List LMTerm) (t u : LMTerm) :
      substStructTerm α ws (substLAt k t u) =
        substLAt k (substStructTerm α (ws.map (shiftLTermAt k 1)) t) (substStructTerm α ws u) := by
    cases t with
    | var x =>
        simp only [substStructTerm, substLTerm, substLAtFn]
        by_cases h1 : x < k
        · simp [h1, substStructTerm]
        · by_cases h2 : x = k
          · simp [h2]
          · simp [h1, h2, substStructTerm]
    | lam t =>
        simp only [substStructTerm, substLTerm, liftSubstL_substLAtFn,
          substStructTerm_substLAt α (k + 1), List.map_map]
        congr 1
        have hmap :
            ws.map (shiftLTermAt (k + 1) 1 ∘ shiftLTerm 1) =
              ws.map (shiftLTerm 1 ∘ shiftLTermAt k 1) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, shiftLTerm1_shiftLTermAt]
        rw [hmap]
        simp only [shiftLTerm, renLTerm_substStructTerm]
    | app t₁ t₂ =>
        simp [substStructTerm, substLTerm, substStructTerm_substLAt α k]
    | mu c =>
        simp only [substStructTerm, substLTerm, shiftMSubstL_substLAtFn,
          substStructCmd_substLCmdAt (α + 1) k, List.map_map]
        congr 1
        have hmap :
            ws.map (shiftLTermAt k 1 ∘ shiftMTerm 1) =
              ws.map (shiftMTerm 1 ∘ shiftLTermAt k 1) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap, shiftMTerm1_substStructTerm]
    | inl t => simp [substStructTerm, substLTerm, substStructTerm_substLAt α k]
    | inr t => simp [substStructTerm, substLTerm, substStructTerm_substLAt α k]
    | case s t₁ t₂ =>
        simp only [substStructTerm, substLTerm, liftSubstL_substLAtFn,
          substStructTerm_substLAt α k, substStructTerm_substLAt α (k + 1), List.map_map]
        have hmap :
            ws.map (shiftLTermAt (k + 1) 1 ∘ shiftLTerm 1) =
              ws.map (shiftLTerm 1 ∘ shiftLTermAt k 1) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, shiftLTerm1_shiftLTermAt]
        rw [hmap]
        simp only [shiftLTerm, renLTerm_substStructTerm]

  /-- **Structural–`λ`-Substitution Commutation (Commands):** -/
  theorem substStructCmd_substLCmdAt (α k : Nat) (ws : List LMTerm) (c : LMCmd) (u : LMTerm) :
      substStructCmd α ws (substLCmdAt k c u) =
        substLCmdAt k (substStructCmd α (ws.map (shiftLTermAt k 1)) c) (substStructTerm α ws u) := by
    cases c with
    | cmd β t =>
        simp only [substLCmd, substStructCmd]
        split
        · simp only [substLCmd, substLTerm_applySpine, List.map_map]
          have hmap :
              ws.map (substLTerm (substLAtFn k (substStructTerm α ws u)) ∘ shiftLTermAt k 1) = ws := by
            apply List.map_id''
            intro w
            exact substLAt_shiftLTermAt k w _
          rw [hmap, substStructTerm_substLAt α k ws t u]
        · simp [substLCmd, substStructTerm_substLAt α k]
    | bot t =>
        simp [substLCmd, substStructCmd, substStructTerm_substLAt α k]
end

/-- Specialized structural–`β`-substitution commutation at `λ`-index `0`. -/
theorem substStructTerm_substL0 (α : Nat) (ws : List LMTerm) (t u : LMTerm) :
    substStructTerm α ws (substL0 t u) =
      substL0 (substStructTerm α (ws.map (shiftLTerm 1)) t) (substStructTerm α ws u) := by
  have h := substStructTerm_substLAt α 0 ws t u
  have hmap : ws.map (shiftLTermAt 0 1) = ws.map (shiftLTerm 1) := by
    apply List.map_congr_left
    intro w _
    simp [shiftLTermAt, shiftLTerm, shiftAtFn_zero]
  simpa [substL0, hmap] using h

/-! ## Section 6: Classical Multi-Conclusion Typing (`Γ ⊢ t : A | Δ`) -/

mutual
  /-- Classical multi-conclusion typing judgment `Γ ⊢ t : A | Δ` of Parigot's `λμ`-calculus.
  `Γ` binds intuitionistic hypotheses (`λ`-variables) and `Δ` binds classical continuation types
  (`μ`-names). -/
  inductive HasType : Ctx → LMTerm → Ty → CoCtx → Prop where
    -- Variable lookup in `Γ`.
    | var {Γ : Ctx} {Δ : CoCtx} {x : Nat} {A : Ty} :
        Γ[x]? = some A → HasType Γ (.var x) A Δ
    -- Function introduction (`→I`).
    | lam {Γ : Ctx} {Δ : CoCtx} {t : LMTerm} {A B : Ty} :
        HasType (A :: Γ) t B Δ → HasType Γ (.lam t) (.arr A B) Δ
    -- Function elimination (`→E`).
    | app {Γ : Ctx} {Δ : CoCtx} {t u : LMTerm} {A B : Ty} :
        HasType Γ t (.arr A B) Δ → HasType Γ u A Δ → HasType Γ (.app t u) B Δ
    -- Classical `μ`-abstraction: activates continuation `A` on the right-hand side `Δ`.
    | mu {Γ : Ctx} {Δ : CoCtx} {c : LMCmd} {A : Ty} :
        HasTypeCmd Γ c (A :: Δ) → HasType Γ (.mu c) A Δ
    -- Left disjunction introduction (`∨I₁`).
    | inl {Γ : Ctx} {Δ : CoCtx} {t : LMTerm} {A B : Ty} :
        HasType Γ t A Δ → HasType Γ (.inl t) (.sum A B) Δ
    -- Right disjunction introduction (`∨I₂`).
    | inr {Γ : Ctx} {Δ : CoCtx} {t : LMTerm} {A B : Ty} :
        HasType Γ t B Δ → HasType Γ (.inr t) (.sum A B) Δ
    -- Disjunction elimination (`∨E`).
    | case {Γ : Ctx} {Δ : CoCtx} {s t₁ t₂ : LMTerm} {A B C : Ty} :
        HasType Γ s (.sum A B) Δ →
        HasType (A :: Γ) t₁ C Δ →
        HasType (B :: Γ) t₂ C Δ →
        HasType Γ (.case s t₁ t₂) C Δ

  /-- Command typing judgment `Γ ⊢ c | Δ` deriving a contradiction/continuation invocation. -/
  inductive HasTypeCmd : Ctx → LMCmd → CoCtx → Prop where
    -- Continuation naming `[α] t`: passes a term of type `Δ[α]` to continuation `α`.
    | cmd {Γ : Ctx} {Δ : CoCtx} {α : Nat} {t : LMTerm} {A : Ty} :
        Δ[α]? = some A → HasType Γ t A Δ → HasTypeCmd Γ (.cmd α t) Δ
    -- Top-level `⊥`-command `[⊥] t` witnessing falsity directly.
    | bot {Γ : Ctx} {Δ : CoCtx} {t : LMTerm} :
        HasType Γ t .bot Δ → HasTypeCmd Γ (.bot t) Δ
end

/-- Lifting a `λ`-context renaming preserves context lookup agreement. -/
theorem liftRen_ctx_agree {Γ Γ' : Ctx} {σ : Nat → Nat} (T : Ty)
    (hσ : ∀ x A, Γ[x]? = some A → Γ'[σ x]? = some A) :
    ∀ x A, (T :: Γ)[x]? = some A → (T :: Γ')[liftRen σ x]? = some A := by
  intro x A hx
  cases x with
  | zero => exact hx
  | succ x => exact hσ x A hx

mutual
  /-- Admissibility of `λ`-context renaming (including weakening and exchange) for terms. -/
  theorem hasType_renL {Γ Γ' : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx} {σ : Nat → Nat}
      (ht : HasType Γ t A Δ)
      (hσ : ∀ x T, Γ[x]? = some T → Γ'[σ x]? = some T) :
      HasType Γ' (renLTerm σ t) A Δ := by
    cases ht with
    | var hx => exact .var (hσ _ _ hx)
    | lam ht => exact .lam (hasType_renL ht (liftRen_ctx_agree _ hσ))
    | app ht hu => exact .app (hasType_renL ht hσ) (hasType_renL hu hσ)
    | mu hc => exact .mu (hasTypeCmd_renL hc hσ)
    | inl ht => exact .inl (hasType_renL ht hσ)
    | inr ht => exact .inr (hasType_renL ht hσ)
    | case hs ht₁ ht₂ =>
        exact .case (hasType_renL hs hσ)
          (hasType_renL ht₁ (liftRen_ctx_agree _ hσ))
          (hasType_renL ht₂ (liftRen_ctx_agree _ hσ))

  /-- Admissibility of `λ`-context renaming for commands. -/
  theorem hasTypeCmd_renL {Γ Γ' : Ctx} {c : LMCmd} {Δ : CoCtx} {σ : Nat → Nat}
      (hc : HasTypeCmd Γ c Δ)
      (hσ : ∀ x T, Γ[x]? = some T → Γ'[σ x]? = some T) :
      HasTypeCmd Γ' (renLCmd σ c) Δ := by
    cases hc with
    | cmd hα ht => exact .cmd hα (hasType_renL ht hσ)
    | bot ht => exact .bot (hasType_renL ht hσ)
end

/-- Single-step `λ`-context weakening (`Γ ⊢ t : A | Δ → B :: Γ ⊢ shiftLTerm 1 t : A | Δ`). -/
theorem hasType_shiftL1 {Γ : Ctx} {t : LMTerm} {A B : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A Δ) :
    HasType (B :: Γ) (shiftLTerm 1 t) A Δ :=
  hasType_renL ht (fun _ _ hx => hx)

mutual
  /-- Free-name-aware `μ`-context renaming admissibility on terms: simultaneously yields
  `μ`-weakening, renaming (`ρ`), and unshifting for simplification (`θ`). -/
  theorem hasType_renM_free {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ Δ' : CoCtx} {σ : Nat → Nat}
      (ht : HasType Γ t A Δ)
      (hσ : ∀ α T, hasFreeM α t = true → Δ[α]? = some T → Δ'[σ α]? = some T) :
      HasType Γ (renMTerm σ t) A Δ' := by
    cases ht with
    | var hx => exact .var hx
    | lam ht => exact .lam (hasType_renM_free ht hσ)
    | app ht hu =>
        refine .app (hasType_renM_free ht ?_) (hasType_renM_free hu ?_)
        · intro α T hα; exact hσ α T (by simp [hasFreeM, hα])
        · intro α T hα; exact hσ α T (by simp [hasFreeM, hα])
    | mu hc =>
        refine .mu (hasTypeCmd_renM_free hc ?_)
        intro α T hα hΔ
        cases α with
        | zero => exact hΔ
        | succ α => exact hσ α T hα hΔ
    | inl ht => exact .inl (hasType_renM_free ht hσ)
    | inr ht => exact .inr (hasType_renM_free ht hσ)
    | case hs ht₁ ht₂ =>
        refine .case (hasType_renM_free hs ?_) (hasType_renM_free ht₁ ?_) (hasType_renM_free ht₂ ?_)
        · intro α T hα; exact hσ α T (by simp [hasFreeM, hα])
        · intro α T hα; exact hσ α T (by simp [hasFreeM, hα])
        · intro α T hα; exact hσ α T (by simp [hasFreeM, hα])

  /-- Free-name-aware `μ`-context renaming admissibility on commands. -/
  theorem hasTypeCmd_renM_free {Γ : Ctx} {c : LMCmd} {Δ Δ' : CoCtx} {σ : Nat → Nat}
      (hc : HasTypeCmd Γ c Δ)
      (hσ : ∀ α T, hasFreeMCmd α c = true → Δ[α]? = some T → Δ'[σ α]? = some T) :
      HasTypeCmd Γ (renMCmd σ c) Δ' := by
    cases hc with
    | cmd hα ht =>
        refine .cmd (hσ _ _ (by simp [hasFreeMCmd]) hα) (hasType_renM_free ht ?_)
        intro β T hβ
        exact hσ β T (by simp [hasFreeMCmd, hβ])
    | bot ht => exact .bot (hasType_renM_free ht hσ)
end

/-- Single-step `μ`-context weakening (`Γ ⊢ t : A | Δ → Γ ⊢ shiftMTerm 1 t : A | B :: Δ`). -/
theorem hasType_shiftM1 {Γ : Ctx} {t : LMTerm} {A B : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A Δ) :
    HasType Γ (shiftMTerm 1 t) A (B :: Δ) :=
  hasType_renM_free ht (fun _ _ _ h => h)

/-- Typing preservation for Parigot's renaming rule `ρ` (`[α] (μ. c) → c[0 := α]`). -/
theorem hasTypeCmd_renM0 {Γ : Ctx} {c : LMCmd} {A : Ty} {Δ : CoCtx} {α : Nat}
    (hc : HasTypeCmd Γ c (A :: Δ)) (hα : Δ[α]? = some A) :
    HasTypeCmd Γ (renM0Cmd α c) Δ := by
  refine hasTypeCmd_renM_free hc ?_
  intro β T _ hβ
  cases β with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hβ
      subst hβ
      exact hα
  | succ β => exact hβ

/-- Typing preservation for Parigot's simplification unshift when `0 ∉ fn(t)`. -/
theorem hasType_unshiftM {Γ : Ctx} {t : LMTerm} {A B : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A (B :: Δ)) (hfree : hasFreeM 0 t = false) :
    HasType Γ (unshiftMTerm t) A Δ := by
  refine hasType_renM_free ht ?_
  intro α T hα hΔ
  cases α with
  | zero => simp [hfree] at hα
  | succ α =>
      simpa [unshiftAtFn] using hΔ

/-! ## Section 7: Parigot's Reduction Relations (`StepCore` and `StepFull`) -/

mutual
  /-- Core one-step Parigot reduction on terms (`β`-arrow, `β`-sum, structural `μ`, renaming `ρ`,
  and full contextual closure). This is the confluent core targeted by Takahashi's parallel
  reduction. -/
  inductive StepCoreT : LMTerm → LMTerm → Prop where
    -- Arrow `β`-reduction: `(λ. t) u → t[0 := u]`.
    | beta (t u : LMTerm) : StepCoreT (.app (.lam t) u) (substL0 t u)
    -- Left sum `β`-reduction: `case (inl v) t₁ t₂ → t₁[0 := v]`.
    | caseInl (v t₁ t₂ : LMTerm) : StepCoreT (.case (.inl v) t₁ t₂) (substL0 t₁ v)
    -- Right sum `β`-reduction: `case (inr v) t₁ t₂ → t₂[0 := v]`.
    | caseInr (v t₁ t₂ : LMTerm) : StepCoreT (.case (.inr v) t₁ t₂) (substL0 t₂ v)
    -- Parigot's structural `μ`-reduction: `(μ. c) u → μ. c[0 ⇐ · (shiftM 1 u)]`.
    | muApp (c : LMCmd) (u : LMTerm) :
        StepCoreT (.app (.mu c) u) (.mu (substStruct1Cmd 0 (shiftMTerm 1 u) c))
    -- Congruence under `λ`.
    | lam {t t' : LMTerm} : StepCoreT t t' → StepCoreT (.lam t) (.lam t')
    -- Congruence in application function position.
    | appL {t t' u : LMTerm} : StepCoreT t t' → StepCoreT (.app t u) (.app t' u)
    -- Congruence in application argument position.
    | appR {t u u' : LMTerm} : StepCoreT u u' → StepCoreT (.app t u) (.app t u')
    -- Congruence under `μ`.
    | mu {c c' : LMCmd} : StepCoreC c c' → StepCoreT (.mu c) (.mu c')
    -- Congruence under `inl`.
    | inl {t t' : LMTerm} : StepCoreT t t' → StepCoreT (.inl t) (.inl t')
    -- Congruence under `inr`.
    | inr {t t' : LMTerm} : StepCoreT t t' → StepCoreT (.inr t) (.inr t')
    -- Congruence in `case` scrutinee position.
    | caseS {s s' t₁ t₂ : LMTerm} : StepCoreT s s' → StepCoreT (.case s t₁ t₂) (.case s' t₁ t₂)
    -- Congruence in `case` left branch.
    | caseL {s t₁ t₁' t₂ : LMTerm} : StepCoreT t₁ t₁' → StepCoreT (.case s t₁ t₂) (.case s t₁' t₂)
    -- Congruence in `case` right branch.
    | caseR {s t₁ t₂ t₂' : LMTerm} : StepCoreT t₂ t₂' → StepCoreT (.case s t₁ t₂) (.case s t₁ t₂')

  /-- Core one-step Parigot reduction on commands (renaming `ρ` and contextual closure). -/
  inductive StepCoreC : LMCmd → LMCmd → Prop where
    -- Parigot's renaming rule `ρ`: `[α] (μ. c) → c[0 := α]`.
    | rho (α : Nat) (c : LMCmd) : StepCoreC (.cmd α (.mu c)) (renM0Cmd α c)
    -- Congruence inside `[α] t`.
    | cmd {α : Nat} {t t' : LMTerm} : StepCoreT t t' → StepCoreC (.cmd α t) (.cmd α t')
    -- Congruence inside `[⊥] t`.
    | bot {t t' : LMTerm} : StepCoreT t t' → StepCoreC (.bot t) (.bot t')
end

mutual
  /-- Full one-step Parigot reduction on terms, extending `StepCoreT` with Parigot's
  simplification (`η_μ` / `θ`) rule `μ. ([0] t) → unshiftM t` when `0 ∉ fn(t)`. -/
  inductive StepFullT : LMTerm → LMTerm → Prop where
    -- Arrow `β`-reduction.
    | beta (t u : LMTerm) : StepFullT (.app (.lam t) u) (substL0 t u)
    -- Left sum `β`-reduction.
    | caseInl (v t₁ t₂ : LMTerm) : StepFullT (.case (.inl v) t₁ t₂) (substL0 t₁ v)
    -- Right sum `β`-reduction.
    | caseInr (v t₁ t₂ : LMTerm) : StepFullT (.case (.inr v) t₁ t₂) (substL0 t₂ v)
    -- Structural `μ`-reduction.
    | muApp (c : LMCmd) (u : LMTerm) :
        StepFullT (.app (.mu c) u) (.mu (substStruct1Cmd 0 (shiftMTerm 1 u) c))
    -- Parigot's simplification (`θ`) rule: `μ. ([0] t) → unshiftM t` when `0 ∉ fn(t)`.
    | simpMu (t : LMTerm) :
        hasFreeM 0 t = false → StepFullT (.mu (.cmd 0 t)) (unshiftMTerm t)
    -- Congruence under `λ`.
    | lam {t t' : LMTerm} : StepFullT t t' → StepFullT (.lam t) (.lam t')
    -- Congruence in application function position.
    | appL {t t' u : LMTerm} : StepFullT t t' → StepFullT (.app t u) (.app t' u)
    -- Congruence in application argument position.
    | appR {t u u' : LMTerm} : StepFullT u u' → StepFullT (.app t u) (.app t u')
    -- Congruence under `μ`.
    | mu {c c' : LMCmd} : StepFullC c c' → StepFullT (.mu c) (.mu c')
    -- Congruence under `inl`.
    | inl {t t' : LMTerm} : StepFullT t t' → StepFullT (.inl t) (.inl t')
    -- Congruence under `inr`.
    | inr {t t' : LMTerm} : StepFullT t t' → StepFullT (.inr t) (.inr t')
    -- Congruence in `case` scrutinee position.
    | caseS {s s' t₁ t₂ : LMTerm} : StepFullT s s' → StepFullT (.case s t₁ t₂) (.case s' t₁ t₂)
    -- Congruence in `case` left branch.
    | caseL {s t₁ t₁' t₂ : LMTerm} : StepFullT t₁ t₁' → StepFullT (.case s t₁ t₂) (.case s t₁' t₂)
    -- Congruence in `case` right branch.
    | caseR {s t₁ t₂ t₂' : LMTerm} : StepFullT t₂ t₂' → StepFullT (.case s t₁ t₂) (.case s t₁ t₂')

  /-- Full one-step Parigot reduction on commands. -/
  inductive StepFullC : LMCmd → LMCmd → Prop where
    -- Renaming rule `ρ`.
    | rho (α : Nat) (c : LMCmd) : StepFullC (.cmd α (.mu c)) (renM0Cmd α c)
    -- Congruence inside `[α] t`.
    | cmd {α : Nat} {t t' : LMTerm} : StepFullT t t' → StepFullC (.cmd α t) (.cmd α t')
    -- Congruence inside `[⊥] t`.
    | bot {t t' : LMTerm} : StepFullT t t' → StepFullC (.bot t) (.bot t')
end

mutual
  /-- Every core one-step term reduction is a full one-step term reduction. -/
  theorem stepCoreT_to_stepFullT {t t' : LMTerm} (h : StepCoreT t t') : StepFullT t t' := by
    cases h with
    | beta t u => exact .beta t u
    | caseInl v t₁ t₂ => exact .caseInl v t₁ t₂
    | caseInr v t₁ t₂ => exact .caseInr v t₁ t₂
    | muApp c u => exact .muApp c u
    | lam h => exact .lam (stepCoreT_to_stepFullT h)
    | appL h => exact .appL (stepCoreT_to_stepFullT h)
    | appR h => exact .appR (stepCoreT_to_stepFullT h)
    | mu h => exact .mu (stepCoreC_to_stepFullC h)
    | inl h => exact .inl (stepCoreT_to_stepFullT h)
    | inr h => exact .inr (stepCoreT_to_stepFullT h)
    | caseS h => exact .caseS (stepCoreT_to_stepFullT h)
    | caseL h => exact .caseL (stepCoreT_to_stepFullT h)
    | caseR h => exact .caseR (stepCoreT_to_stepFullT h)

  /-- Every core one-step command reduction is a full one-step command reduction. -/
  theorem stepCoreC_to_stepFullC {c c' : LMCmd} (h : StepCoreC c c') : StepFullC c c' := by
    cases h with
    | rho α c => exact .rho α c
    | cmd h => exact .cmd (stepCoreT_to_stepFullT h)
    | bot h => exact .bot (stepCoreT_to_stepFullT h)
end

/-- Generic reflexive-transitive closure of a binary relation `R` on `α`. -/
inductive RTC {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Zero reduction steps.
  | refl (a : α) : RTC R a a
  -- Prepends one step `R a b` to a multi-step sequence `RTC R b c`.
  | head {a b c : α} : R a b → RTC R b c → RTC R a c

/-- Single step embeds into `RTC`. -/
theorem RTC.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) : RTC R a b :=
  .head h (.refl b)

/-- Transitivity of `RTC`. -/
theorem RTC.trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h₁ : RTC R a b) (h₂ : RTC R b c) : RTC R a c := by
  induction h₁ with
  | refl => exact h₂
  | head hab _ ih => exact .head hab (ih h₂)

/-- Lifting `RTC` across a function `f` that preserves single steps. -/
theorem RTC.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ {x y}, R x y → S (f x) (f y)) {a b : α} (h : RTC R a b) :
    RTC S (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | head hab _ ih => exact .head (hf hab) ih

/-- Multi-step core reduction on terms (`β + μ + ρ`). -/
abbrev StepCoreStarT := RTC StepCoreT

/-- Multi-step core reduction on commands (`β + μ + ρ`). -/
abbrev StepCoreStarC := RTC StepCoreC

/-- Multi-step full reduction on terms (`β + μ + ρ + θ`). -/
abbrev StepFullStarT := RTC StepFullT

/-- Multi-step full reduction on commands (`β + μ + ρ + θ`). -/
abbrev StepFullStarC := RTC StepFullC

/-- Multi-step core reduction embeds into multi-step full reduction on terms. -/
theorem stepCoreStarT_to_stepFullStarT {t t' : LMTerm} (h : StepCoreStarT t t') :
    StepFullStarT t t' :=
  RTC.map id (fun hstep => stepCoreT_to_stepFullT hstep) h

/-- Multi-step core reduction embeds into multi-step full reduction on commands. -/
theorem stepCoreStarC_to_stepFullStarC {c c' : LMCmd} (h : StepCoreStarC c c') :
    StepFullStarC c c' :=
  RTC.map id (fun hstep => stepCoreC_to_stepFullC hstep) h

end PNP.Parigot92LambdaMuSyntaxCore
