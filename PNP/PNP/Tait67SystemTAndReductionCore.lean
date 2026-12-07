/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Gödel's System `T`: Syntax, Substitution, Small-Step Reduction, and Confluence

This module establishes the intrinsically-typed syntax, capture-avoiding renaming and
simultaneous substitution calculus, full non-deterministic small-step `β`+`ι` reduction,
and Church–Rosser confluence for Gödel's System `T` (finite-type higher-order primitive
recursion), serving as the syntactic and rewriting foundation for W. W. Tait's 1967
strong-normalization proof (*Intensional interpretations of functionals of finite type I*,
*Journal of Symbolic Logic* **32**(2):198–212, `doi:10.2307/2271658`).

## Main Definitions

1. **Finite Types and Intrinsically-Typed Terms:**
   - `Ty`: finite types generated from base type `nat` and function arrow `arr`.
   - `Ctx`, `Var Γ τ`, `Term Γ τ`: de Bruijn contexts, typed variable indices, and
     intrinsically-typed System `T` terms (`var`, `lam`, `app`, `zero`, `succ`, and
     higher-order primitive recursor `natRec : τ → (nat → τ → τ) → nat → τ`).
   - `numeral`: canonical Church-free Peano numerals `succ^k zero`.
2. **Capture-Avoiding Renaming and Simultaneous Substitution:**
   - `Ren`, `renId`, `renComp`, `renLift`, `renWk`, `ren`, `wk`.
   - `Subst`, `substId`, `substLift`, `subst`, `substCons`, `substSingle`, `subst0`,
     `substComp`, together with the complete Autosubst-style composition and commutation
     identities (`ren_id`, `ren_comp`, `subst_id`, `ren_subst`, `subst_ren`, `subst_comp`,
     `subst0_ren`, `subst0_subst`, `subst0_wk`, `subst_substCons`).
3. **Full Non-Deterministic Reduction (`Step`, `MultiStep`) and Deterministic Stepper (`stepDet`):**
   - `Step`: full small-step `β` + `ι` (`iotaZero`, `iotaSucc`) reduction allowing redex
     contraction under `λ`, inside `app`, inside `succ`, and inside every argument of
     `natRec` — essential for strong normalization (termination along EVERY path).
   - `MultiStep`: reflexive-transitive closure of `Step`.
   - `IsNormal`: irreducibility predicate (`∀ t', ¬ Step t t'`).
   - `stepDet` and `evalSteps`: executable leftmost-outermost single-step and fuel-bounded
     evaluators for kernel-checked reduction traces.
4. **Parallel Reduction and Takahashi's Complete Development:**
   - `ParStep`: simultaneous parallel `β`+`ι` reduction.
   - `completeDev`: Takahashi's complete development contracting all existing redexes in
     one pass.

## Main Theorems

- **Renaming and Substitution Stability:** `step_ren`, `step_subst`, `step_ren_inv`,
  `multiStep_ren`, `multiStep_subst`, `parStep_ren`, `parStep_subst`, `parStep_subst0`.
- **Takahashi's Triangle & Diamond Property (`parStep_completeDev`, `parStep_diamond`):**
  Every parallel reduction `ParStep t t'` is completed by `ParStep t' (completeDev t)`.
- **Church–Rosser Confluence (`tait67_systemT_confluent`):** Full small-step `β`+`ι`
  reduction on Gödel's System `T` is confluent.
- **Uniqueness of Normal Forms (`tait67_unique_normal_form`, `multiStep_numeral_unique`):**
  Every System `T` term has at most one normal form, and distinct numerals are
  inconvertible.
-/

namespace PNP.Tait67SystemTAndReductionCore

/-! ## Section 1: Finite Types, Contexts, Variables, and System `T` Terms -/

/-- Simple finite types of Gödel's System `T`: base natural-number type `nat` and
function types `arr σ τ` (written `σ → τ`). -/
inductive Ty : Type where
  | nat : Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Typing contexts represented as lists of types ordered from innermost (de Bruijn index `0`)
to outermost binder. -/
abbrev Ctx : Type := List Ty

/-- Intrinsically-typed de Bruijn variable indices `Var Γ τ`, witnessing that position `x`
in context `Γ` has type `τ`. -/
inductive Var : Ctx → Ty → Type where
  | vz {Γ : Ctx} {τ : Ty} : Var (τ :: Γ) τ
  | vs {Γ : Ctx} {σ τ : Ty} : Var Γ τ → Var (σ :: Γ) τ
  deriving DecidableEq

/-- Intrinsically-typed terms of Gödel's System `T` in context `Γ` of finite type `τ`.
The constructor `natRec z s n` encodes Gödel's higher-order primitive recursor
`rec : τ → (nat → τ → τ) → nat → τ` available at every finite type `τ`. -/
inductive Term : Ctx → Ty → Type where
  | var {Γ : Ctx} {τ : Ty} : Var Γ τ → Term Γ τ
  | lam {Γ : Ctx} {σ τ : Ty} : Term (σ :: Γ) τ → Term Γ (.arr σ τ)
  | app {Γ : Ctx} {σ τ : Ty} : Term Γ (.arr σ τ) → Term Γ σ → Term Γ τ
  | zero {Γ : Ctx} : Term Γ .nat
  | succ {Γ : Ctx} : Term Γ .nat → Term Γ .nat
  | natRec {Γ : Ctx} {τ : Ty} :
      Term Γ τ → Term Γ (.arr .nat (.arr τ τ)) → Term Γ .nat → Term Γ τ
  deriving DecidableEq

/-- Canonical numeral `succ^k zero` of type `nat` in any typing context `Γ`. -/
def numeral {Γ : Ctx} : Nat → Term Γ .nat
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Injectivity of the numeral embedding `k ↦ succ^k zero`. -/
theorem numeral_injective {Γ : Ctx} : ∀ {m n : Nat}, numeral (Γ := Γ) m = numeral n → m = n
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg Nat.succ (numeral_injective (Term.succ.inj h))

/-- A finite type `σ` cannot equal a function type `arr σ τ` with itself as domain
(used later to prove untypability of self-application `λ x. x x`). -/
theorem ty_ne_arr_left : ∀ (σ τ : Ty), σ ≠ .arr σ τ
  | .nat, _, h => Ty.noConfusion h
  | .arr α β, τ, h => by
      injection h with h₁ _
      exact ty_ne_arr_left α β h₁

/-! ## Section 2: Capture-Avoiding Renaming -/

/-- Type-preserving variable renaming from context `Γ` to context `Δ`. -/
abbrev Ren (Γ Δ : Ctx) : Type := ∀ {τ : Ty}, Var Γ τ → Var Δ τ

/-- Identity renaming on context `Γ`. -/
def renId {Γ : Ctx} : Ren Γ Γ := fun x => x

/-- Composition of renamings `ρ₂ ∘ ρ₁`. -/
def renComp {Γ Δ Ξ : Ctx} (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) : Ren Γ Ξ :=
  fun x => ρ₂ (ρ₁ x)

/-- Lifting a renaming `ρ : Ren Γ Δ` under a binder of type `σ`. -/
def renLift {Γ Δ : Ctx} {σ : Ty} (ρ : Ren Γ Δ) : Ren (σ :: Γ) (σ :: Δ)
  | _, .vz => .vz
  | _, .vs x => .vs (ρ x)

/-- Simplification of `renLift` on de Bruijn index `0`. -/
@[simp] theorem renLift_vz {Γ Δ : Ctx} {σ : Ty} (ρ : Ren Γ Δ) :
    renLift (σ := σ) ρ .vz = .vz := rfl

/-- Simplification of `renLift` on a shifted variable `.vs x`. -/
@[simp] theorem renLift_vs {Γ Δ : Ctx} {σ τ : Ty} (ρ : Ren Γ Δ) (x : Var Γ τ) :
    renLift (σ := σ) ρ (.vs x) = .vs (ρ x) := rfl

/-- Single-binder weakening renaming shifting every variable by one binder. -/
def renWk {Γ : Ctx} {σ : Ty} : Ren Γ (σ :: Γ) := fun x => .vs x

/-- Capture-avoiding renaming of a System `T` term along `ρ : Ren Γ Δ`. -/
def ren {Γ Δ : Ctx} (ρ : Ren Γ Δ) : ∀ {τ : Ty}, Term Γ τ → Term Δ τ
  | _, .var x => .var (ρ x)
  | _, .lam t => .lam (ren (renLift ρ) t)
  | _, .app t₁ t₂ => .app (ren ρ t₁) (ren ρ t₂)
  | _, .zero => .zero
  | _, .succ t => .succ (ren ρ t)
  | _, .natRec z s n => .natRec (ren ρ z) (ren ρ s) (ren ρ n)

/-- Weakening a term `t : Term Γ τ` into an extended context `σ :: Γ`. -/
def wk {Γ : Ctx} {σ τ : Ty} (t : Term Γ τ) : Term (σ :: Γ) τ :=
  ren renWk t

/-- Lifting the identity renaming yields the identity renaming pointwise. -/
theorem renLift_id {Γ : Ctx} {σ τ : Ty} :
    ∀ (x : Var (σ :: Γ) τ), renLift (renId (Γ := Γ)) x = x
  | .vz => rfl
  | .vs _ => rfl

/-- Lifting respects renaming composition pointwise. -/
theorem renLift_comp {Γ Δ Ξ : Ctx} {σ τ : Ty} (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) :
    ∀ (x : Var (σ :: Γ) τ), renLift (renComp ρ₂ ρ₁) x = renComp (renLift ρ₂) (renLift ρ₁) x
  | .vz => rfl
  | .vs _ => rfl

/-- Functional extensionality for term renaming. -/
theorem ren_ext {Γ Δ : Ctx} {ρ₁ ρ₂ : Ren Γ Δ}
    (h : ∀ {σ : Ty} (x : Var Γ σ), ρ₁ x = ρ₂ x) :
    ∀ {τ : Ty} (t : Term Γ τ), ren ρ₁ t = ren ρ₂ t
  | _, .var x => congrArg Term.var (h x)
  | _, .lam t => by
      apply congrArg Term.lam
      apply ren_ext
      intro σ x
      cases x with
      | vz => rfl
      | vs y => exact congrArg Var.vs (h y)
  | _, .app t₁ t₂ => by dsimp [ren]; rw [ren_ext h t₁, ren_ext h t₂]
  | _, .zero => rfl
  | _, .succ t => congrArg Term.succ (ren_ext h t)
  | _, .natRec z s n => by
      dsimp [ren]
      rw [ren_ext h z, ren_ext h s, ren_ext h n]

/-- Renaming by the identity renaming leaves every term unchanged. -/
theorem ren_id {Γ : Ctx} : ∀ {τ : Ty} (t : Term Γ τ), ren renId t = t
  | _, .var _ => rfl
  | _, .lam t => by
      dsimp [ren]
      rw [ren_ext (ρ₂ := renId) (fun x => renLift_id x), ren_id]
  | _, .app t₁ t₂ => by dsimp [ren]; rw [ren_id t₁, ren_id t₂]
  | _, .zero => rfl
  | _, .succ t => by dsimp [ren]; rw [ren_id t]
  | _, .natRec z s n => by dsimp [ren]; rw [ren_id z, ren_id s, ren_id n]

/-- Composition law for renaming: `ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t`. -/
theorem ren_comp {Γ Δ Ξ : Ctx} (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) :
    ∀ {τ : Ty} (t : Term Γ τ), ren ρ₂ (ren ρ₁ t) = ren (renComp ρ₂ ρ₁) t
  | _, .var _ => rfl
  | _, .lam t => by
      dsimp [ren]
      rw [ren_comp, ren_ext (fun x => (renLift_comp ρ₂ ρ₁ x).symm)]
  | _, .app t₁ t₂ => by dsimp [ren]; rw [ren_comp ρ₂ ρ₁ t₁, ren_comp ρ₂ ρ₁ t₂]
  | _, .zero => rfl
  | _, .succ t => by dsimp [ren]; rw [ren_comp ρ₂ ρ₁ t]
  | _, .natRec z s n => by
      dsimp [ren]
      rw [ren_comp ρ₂ ρ₁ z, ren_comp ρ₂ ρ₁ s, ren_comp ρ₂ ρ₁ n]

/-- Renaming preserves canonical numerals identically. -/
theorem ren_numeral {Γ Δ : Ctx} (ρ : Ren Γ Δ) :
    ∀ (k : Nat), ren ρ (numeral k) = numeral k
  | 0 => rfl
  | k + 1 => congrArg Term.succ (ren_numeral ρ k)

/-! ## Section 3: Simultaneous Capture-Avoiding Substitution -/

/-- Type-preserving simultaneous substitution mapping variables of `Γ` to terms in `Δ`. -/
abbrev Subst (Γ Δ : Ctx) : Type := ∀ {τ : Ty}, Var Γ τ → Term Δ τ

/-- Identity substitution sending each variable `x` to `Term.var x`. -/
def substId {Γ : Ctx} : Subst Γ Γ := fun x => .var x

/-- Lifting a substitution `θ : Subst Γ Δ` under a binder of type `σ`. -/
def substLift {Γ Δ : Ctx} {σ : Ty} (θ : Subst Γ Δ) : Subst (σ :: Γ) (σ :: Δ)
  | _, .vz => .var .vz
  | _, .vs x => wk (θ x)

/-- Simplification of `substLift` on de Bruijn index `0`. -/
@[simp] theorem substLift_vz {Γ Δ : Ctx} {σ : Ty} (θ : Subst Γ Δ) :
    substLift (σ := σ) θ .vz = .var .vz := rfl

/-- Simplification of `substLift` on a shifted variable `.vs x`. -/
@[simp] theorem substLift_vs {Γ Δ : Ctx} {σ τ : Ty} (θ : Subst Γ Δ) (x : Var Γ τ) :
    substLift (σ := σ) θ (.vs x) = wk (θ x) := rfl

/-- Simultaneous capture-avoiding substitution on System `T` terms. -/
def subst {Γ Δ : Ctx} (θ : Subst Γ Δ) : ∀ {τ : Ty}, Term Γ τ → Term Δ τ
  | _, .var x => θ x
  | _, .lam t => .lam (subst (substLift θ) t)
  | _, .app t₁ t₂ => .app (subst θ t₁) (subst θ t₂)
  | _, .zero => .zero
  | _, .succ t => .succ (subst θ t)
  | _, .natRec z s n => .natRec (subst θ z) (subst θ s) (subst θ n)

/-- Extending a substitution `θ : Subst Γ Δ` by mapping de Bruijn index `0` to `u : Term Δ σ`. -/
def substCons {Γ Δ : Ctx} {σ : Ty} (u : Term Δ σ) (θ : Subst Γ Δ) : Subst (σ :: Γ) Δ
  | _, .vz => u
  | _, .vs x => θ x

/-- Simplification of `substCons` on de Bruijn index `0`. -/
@[simp] theorem substCons_vz {Γ Δ : Ctx} {σ : Ty} (u : Term Δ σ) (θ : Subst Γ Δ) :
    substCons u θ .vz = u := rfl

/-- Simplification of `substCons` on a shifted variable `.vs x`. -/
@[simp] theorem substCons_vs {Γ Δ : Ctx} {σ τ : Ty} (u : Term Δ σ) (θ : Subst Γ Δ)
    (x : Var Γ τ) : substCons u θ (.vs x) = θ x := rfl

/-- Single-variable substitution replacing de Bruijn index `0` with `u` and shifting all
remaining variables down by one. -/
def substSingle {Γ : Ctx} {σ : Ty} (u : Term Γ σ) : Subst (σ :: Γ) Γ :=
  substCons u substId

/-- Substituting `u : Term Γ σ` for de Bruijn index `0` in `t : Term (σ :: Γ) τ`. -/
def subst0 {Γ : Ctx} {σ τ : Ty} (t : Term (σ :: Γ) τ) (u : Term Γ σ) : Term Γ τ :=
  subst (substSingle u) t

/-- Composition of simultaneous substitutions `θ₂ ∘ θ₁`. -/
def substComp {Γ Δ Ξ : Ctx} (θ₂ : Subst Δ Ξ) (θ₁ : Subst Γ Δ) : Subst Γ Ξ :=
  fun x => subst θ₂ (θ₁ x)

/-- Functional extensionality for simultaneous substitution. -/
theorem subst_ext {Γ Δ : Ctx} {θ₁ θ₂ : Subst Γ Δ}
    (h : ∀ {σ : Ty} (x : Var Γ σ), θ₁ x = θ₂ x) :
    ∀ {τ : Ty} (t : Term Γ τ), subst θ₁ t = subst θ₂ t
  | _, .var x => h x
  | _, .lam t => by
      apply congrArg Term.lam
      apply subst_ext
      intro σ x
      cases x with
      | vz => rfl
      | vs y => exact congrArg wk (h y)
  | _, .app t₁ t₂ => by dsimp [subst]; rw [subst_ext h t₁, subst_ext h t₂]
  | _, .zero => rfl
  | _, .succ t => congrArg Term.succ (subst_ext h t)
  | _, .natRec z s n => by
      dsimp [subst]
      rw [subst_ext h z, subst_ext h s, subst_ext h n]

/-- Lifting the identity substitution yields the identity substitution pointwise. -/
theorem substLift_id {Γ : Ctx} {σ τ : Ty} :
    ∀ (x : Var (σ :: Γ) τ), substLift (substId (Γ := Γ)) x = substId x
  | .vz => rfl
  | .vs _ => rfl

/-- Applying the identity substitution leaves every term unchanged. -/
theorem subst_id {Γ : Ctx} : ∀ {τ : Ty} (t : Term Γ τ), subst substId t = t
  | _, .var _ => rfl
  | _, .lam t => by
      dsimp [subst]
      rw [subst_ext (θ₂ := substId) (fun x => substLift_id x), subst_id]
  | _, .app t₁ t₂ => by dsimp [subst]; rw [subst_id t₁, subst_id t₂]
  | _, .zero => rfl
  | _, .succ t => by dsimp [subst]; rw [subst_id t]
  | _, .natRec z s n => by dsimp [subst]; rw [subst_id z, subst_id s, subst_id n]

/-- Renaming a substituted term fuses into a single substitution. -/
theorem ren_subst {Γ Δ Ξ : Ctx} (ρ : Ren Δ Ξ) (θ : Subst Γ Δ) :
    ∀ {τ : Ty} (t : Term Γ τ), ren ρ (subst θ t) = subst (fun x => ren ρ (θ x)) t
  | _, .var _ => rfl
  | _, .lam t => by
      dsimp [ren, subst]
      rw [ren_subst]
      apply congrArg Term.lam
      apply subst_ext
      intro σ x
      cases x with
      | vz => rfl
      | vs y =>
          rw [substLift_vs, substLift_vs]
          dsimp [wk]
          rw [ren_comp, ren_comp]
          rfl
  | _, .app t₁ t₂ => by dsimp [ren, subst]; rw [ren_subst ρ θ t₁, ren_subst ρ θ t₂]
  | _, .zero => rfl
  | _, .succ t => by dsimp [ren, subst]; rw [ren_subst ρ θ t]
  | _, .natRec z s n => by
      dsimp [ren, subst]
      rw [ren_subst ρ θ z, ren_subst ρ θ s, ren_subst ρ θ n]

/-- Substituting into a renamed term fuses into a single substitution. -/
theorem subst_ren {Γ Δ Ξ : Ctx} (θ : Subst Δ Ξ) (ρ : Ren Γ Δ) :
    ∀ {τ : Ty} (t : Term Γ τ), subst θ (ren ρ t) = subst (fun x => θ (ρ x)) t
  | _, .var _ => rfl
  | _, .lam t => by
      dsimp [ren, subst]
      rw [subst_ren]
      apply congrArg Term.lam
      apply subst_ext
      intro σ x
      cases x with
      | vz => rfl
      | vs y => rfl
  | _, .app t₁ t₂ => by dsimp [ren, subst]; rw [subst_ren θ ρ t₁, subst_ren θ ρ t₂]
  | _, .zero => rfl
  | _, .succ t => by dsimp [ren, subst]; rw [subst_ren θ ρ t]
  | _, .natRec z s n => by
      dsimp [ren, subst]
      rw [subst_ren θ ρ z, subst_ren θ ρ s, subst_ren θ ρ n]

/-- Composition law for simultaneous substitutions. -/
theorem subst_comp {Γ Δ Ξ : Ctx} (θ₂ : Subst Δ Ξ) (θ₁ : Subst Γ Δ) :
    ∀ {τ : Ty} (t : Term Γ τ), subst θ₂ (subst θ₁ t) = subst (substComp θ₂ θ₁) t
  | _, .var _ => rfl
  | _, .lam t => by
      dsimp [subst]
      rw [subst_comp]
      apply congrArg Term.lam
      apply subst_ext
      intro σ x
      cases x with
      | vz => rfl
      | vs y =>
          dsimp [substComp, wk]
          rw [subst_ren, ren_subst]
          rfl
  | _, .app t₁ t₂ => by dsimp [subst]; rw [subst_comp θ₂ θ₁ t₁, subst_comp θ₂ θ₁ t₂]
  | _, .zero => rfl
  | _, .succ t => by dsimp [subst]; rw [subst_comp θ₂ θ₁ t]
  | _, .natRec z s n => by
      dsimp [subst]
      rw [subst_comp θ₂ θ₁ z, subst_comp θ₂ θ₁ s, subst_comp θ₂ θ₁ n]

/-- Renaming commutes with single-variable substitution `subst0`. -/
theorem subst0_ren {Γ Δ : Ctx} {σ τ : Ty} (ρ : Ren Γ Δ)
    (t : Term (σ :: Γ) τ) (u : Term Γ σ) :
    ren ρ (subst0 t u) = subst0 (ren (renLift ρ) t) (ren ρ u) := by
  dsimp [subst0]
  rw [ren_subst, subst_ren]
  apply subst_ext
  intro α x
  cases x with
  | vz => rfl
  | vs y => rfl

/-- Simultaneous substitution commutes with single-variable substitution `subst0`. -/
theorem subst0_subst {Γ Δ : Ctx} {σ τ : Ty} (θ : Subst Γ Δ)
    (t : Term (σ :: Γ) τ) (u : Term Γ σ) :
    subst θ (subst0 t u) = subst0 (subst (substLift θ) t) (subst θ u) := by
  dsimp [subst0]
  rw [subst_comp, subst_comp]
  apply subst_ext
  intro α x
  cases x with
  | vz => rfl
  | vs y =>
      dsimp [substComp, substSingle, substId, wk]
      rw [subst_ren]
      exact (subst_id (θ y)).symm

/-- Substituting for a freshly weakened binder cancels weakening: `subst0 (wk t) u = t`. -/
theorem subst0_wk {Γ : Ctx} {σ τ : Ty} (t : Term Γ τ) (u : Term Γ σ) :
    subst0 (wk t) u = t := by
  dsimp [subst0, wk]
  rw [subst_ren]
  exact subst_id t

/-- Fundamental beta-substitution identity: applying `substCons u θ` equals lifting `θ`
and then substituting `u` at de Bruijn index `0`. -/
theorem subst_substCons {Γ Δ : Ctx} {σ τ : Ty} (u : Term Δ σ) (θ : Subst Γ Δ)
    (t : Term (σ :: Γ) τ) :
    subst (substCons u θ) t = subst0 (subst (substLift θ) t) u := by
  dsimp [subst0]
  rw [subst_comp]
  apply subst_ext
  intro α x
  cases x with
  | vz => rfl
  | vs y =>
      dsimp [substComp, substLift, substCons]
      exact (subst0_wk (θ y) u).symm

/-- Simultaneous substitution preserves canonical numerals identically. -/
theorem subst_numeral {Γ Δ : Ctx} (θ : Subst Γ Δ) :
    ∀ (k : Nat), subst θ (numeral k) = numeral k
  | 0 => rfl
  | k + 1 => congrArg Term.succ (subst_numeral θ k)

/-- Renaming is a special case of simultaneous substitution via variable embedding. -/
theorem subst_var_ren {Γ Δ : Ctx} (ρ : Ren Γ Δ) :
    ∀ {τ : Ty} (t : Term Γ τ), subst (fun x => .var (ρ x)) t = ren ρ t := by
  intro τ t
  have h := subst_ren (θ := substId (Γ := Δ)) (ρ := ρ) t
  rw [subst_id] at h
  exact h.symm

/-! ## Section 4: Full Non-Deterministic Small-Step `β` + `ι` Reduction -/

/-- Full non-deterministic small-step `β` + `ι` reduction relation on System `T` terms.
Allows contracting any redex anywhere in a term (including under `λ`, inside `app`,
inside `succ`, and inside every subterm of `natRec`), matching the full reduction system
for which Tait (1967) proves strong normalization. -/
inductive Step : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Term Γ τ → Prop where
  | beta {Γ : Ctx} {σ τ : Ty} (t : Term (σ :: Γ) τ) (u : Term Γ σ) :
      Step (.app (.lam t) u) (subst0 t u)
  | iotaZero {Γ : Ctx} {τ : Ty} (z : Term Γ τ) (s : Term Γ (.arr .nat (.arr τ τ))) :
      Step (.natRec z s .zero) z
  | iotaSucc {Γ : Ctx} {τ : Ty} (z : Term Γ τ) (s : Term Γ (.arr .nat (.arr τ τ)))
      (n : Term Γ .nat) :
      Step (.natRec z s (.succ n)) (.app (.app s n) (.natRec z s n))
  | lam {Γ : Ctx} {σ τ : Ty} {t t' : Term (σ :: Γ) τ} :
      Step t t' → Step (.lam t) (.lam t')
  | appL {Γ : Ctx} {σ τ : Ty} {t₁ t₁' : Term Γ (.arr σ τ)} (t₂ : Term Γ σ) :
      Step t₁ t₁' → Step (.app t₁ t₂) (.app t₁' t₂)
  | appR {Γ : Ctx} {σ τ : Ty} (t₁ : Term Γ (.arr σ τ)) {t₂ t₂' : Term Γ σ} :
      Step t₂ t₂' → Step (.app t₁ t₂) (.app t₁ t₂')
  | succ {Γ : Ctx} {t t' : Term Γ .nat} :
      Step t t' → Step (.succ t) (.succ t')
  | natRecZ {Γ : Ctx} {τ : Ty} {z z' : Term Γ τ} (s : Term Γ (.arr .nat (.arr τ τ)))
      (n : Term Γ .nat) :
      Step z z' → Step (.natRec z s n) (.natRec z' s n)
  | natRecS {Γ : Ctx} {τ : Ty} (z : Term Γ τ) {s s' : Term Γ (.arr .nat (.arr τ τ))}
      (n : Term Γ .nat) :
      Step s s' → Step (.natRec z s n) (.natRec z s' n)
  | natRecN {Γ : Ctx} {τ : Ty} (z : Term Γ τ) (s : Term Γ (.arr .nat (.arr τ τ)))
      {n n' : Term Γ .nat} :
      Step n n' → Step (.natRec z s n) (.natRec z s n')

/-- Small-step reduction is stable under arbitrary capture-avoiding renaming. -/
theorem step_ren {Γ Δ : Ctx} {τ : Ty} (ρ : Ren Γ Δ) {t t' : Term Γ τ}
    (h : Step t t') : Step (ren ρ t) (ren ρ t') := by
  induction h generalizing Δ with
  | beta b u =>
      dsimp [ren]
      rw [subst0_ren]
      exact .beta _ _
  | iotaZero z s => exact .iotaZero _ _
  | iotaSucc z s n => exact .iotaSucc _ _ _
  | lam _ ih => exact .lam (ih (renLift ρ))
  | appL _ _ ih => exact .appL _ (ih ρ)
  | appR _ _ ih => exact .appR _ (ih ρ)
  | succ _ ih => exact .succ (ih ρ)
  | natRecZ _ _ _ ih => exact .natRecZ _ _ (ih ρ)
  | natRecS _ _ _ ih => exact .natRecS _ _ (ih ρ)
  | natRecN _ _ _ ih => exact .natRecN _ _ (ih ρ)

/-- Small-step reduction is stable under arbitrary simultaneous substitution. -/
theorem step_subst {Γ Δ : Ctx} {τ : Ty} (θ : Subst Γ Δ) {t t' : Term Γ τ}
    (h : Step t t') : Step (subst θ t) (subst θ t') := by
  induction h generalizing Δ with
  | beta b u =>
      dsimp [subst]
      rw [subst0_subst]
      exact .beta _ _
  | iotaZero z s => exact .iotaZero _ _
  | iotaSucc z s n => exact .iotaSucc _ _ _
  | lam _ ih => exact .lam (ih (substLift θ))
  | appL _ _ ih => exact .appL _ (ih θ)
  | appR _ _ ih => exact .appR _ (ih θ)
  | succ _ ih => exact .succ (ih θ)
  | natRecZ _ _ _ ih => exact .natRecZ _ _ (ih θ)
  | natRecS _ _ _ ih => exact .natRecS _ _ (ih θ)
  | natRecN _ _ _ ih => exact .natRecN _ _ (ih θ)

/-- Any small-step reduction from a renamed term `ren ρ t` lifts back to a reduction
from `t` itself, because renaming never creates head constructors `lam`, `zero`, or `succ`
from variables. -/
theorem step_ren_inv {Γ Δ : Ctx} {τ : Ty} (ρ : Ren Γ Δ) :
    ∀ {t : Term Γ τ} {u : Term Δ τ}, Step (ren ρ t) u → ∃ t' : Term Γ τ, Step t t' ∧ u = ren ρ t'
  | .var _, _, h => nomatch h
  | .zero, _, h => nomatch h
  | .lam b, _, h => by
      cases h with
      | lam h' =>
          obtain ⟨b', hb', rfl⟩ := step_ren_inv (renLift ρ) h'
          exact ⟨.lam b', .lam hb', rfl⟩
  | .succ n, _, h => by
      cases h with
      | succ h' =>
          obtain ⟨n', hn', rfl⟩ := step_ren_inv ρ h'
          exact ⟨.succ n', .succ hn', rfl⟩
  | .app t₁ t₂, _, h => by
      cases t₁ with
      | lam b =>
          cases h with
          | beta _ _ =>
              exact ⟨subst0 b t₂, .beta b t₂, (subst0_ren ρ b t₂).symm⟩
          | appL _ h₁ =>
              obtain ⟨t₁', ht₁', rfl⟩ := step_ren_inv ρ h₁
              exact ⟨.app t₁' t₂, .appL t₂ ht₁', rfl⟩
          | appR _ h₂ =>
              obtain ⟨t₂', ht₂', rfl⟩ := step_ren_inv ρ h₂
              exact ⟨.app (.lam b) t₂', .appR (.lam b) ht₂', rfl⟩
      | var x =>
          cases h with
          | appL _ h₁ => exact nomatch h₁
          | appR _ h₂ =>
              obtain ⟨t₂', ht₂', rfl⟩ := step_ren_inv ρ h₂
              exact ⟨.app (.var x) t₂', .appR (.var x) ht₂', rfl⟩
      | app a b =>
          cases h with
          | appL _ h₁ =>
              obtain ⟨t₁', ht₁', rfl⟩ := step_ren_inv ρ h₁
              exact ⟨.app t₁' t₂, .appL t₂ ht₁', rfl⟩
          | appR _ h₂ =>
              obtain ⟨t₂', ht₂', rfl⟩ := step_ren_inv ρ h₂
              exact ⟨.app (.app a b) t₂', .appR (.app a b) ht₂', rfl⟩
      | natRec z s n =>
          cases h with
          | appL _ h₁ =>
              obtain ⟨t₁', ht₁', rfl⟩ := step_ren_inv ρ h₁
              exact ⟨.app t₁' t₂, .appL t₂ ht₁', rfl⟩
          | appR _ h₂ =>
              obtain ⟨t₂', ht₂', rfl⟩ := step_ren_inv ρ h₂
              exact ⟨.app (.natRec z s n) t₂', .appR (.natRec z s n) ht₂', rfl⟩
  | .natRec z s n, _, h => by
      cases n with
      | zero =>
          cases h with
          | iotaZero _ _ => exact ⟨z, .iotaZero z s, rfl⟩
          | natRecZ _ _ hz =>
              obtain ⟨z', hz', rfl⟩ := step_ren_inv ρ hz
              exact ⟨.natRec z' s .zero, .natRecZ s .zero hz', rfl⟩
          | natRecS _ _ hs =>
              obtain ⟨s', hs', rfl⟩ := step_ren_inv ρ hs
              exact ⟨.natRec z s' .zero, .natRecS z .zero hs', rfl⟩
          | natRecN _ _ hn => exact nomatch hn
      | succ m =>
          cases h with
          | iotaSucc _ _ _ =>
              exact ⟨.app (.app s m) (.natRec z s m), .iotaSucc z s m, rfl⟩
          | natRecZ _ _ hz =>
              obtain ⟨z', hz', rfl⟩ := step_ren_inv ρ hz
              exact ⟨.natRec z' s (.succ m), .natRecZ s (.succ m) hz', rfl⟩
          | natRecS _ _ hs =>
              obtain ⟨s', hs', rfl⟩ := step_ren_inv ρ hs
              exact ⟨.natRec z s' (.succ m), .natRecS z (.succ m) hs', rfl⟩
          | natRecN _ _ hn =>
              obtain ⟨n', hn', rfl⟩ := step_ren_inv ρ hn
              exact ⟨.natRec z s n', .natRecN z s hn', rfl⟩
      | var x =>
          cases h with
          | natRecZ _ _ hz =>
              obtain ⟨z', hz', rfl⟩ := step_ren_inv ρ hz
              exact ⟨.natRec z' s (.var x), .natRecZ s (.var x) hz', rfl⟩
          | natRecS _ _ hs =>
              obtain ⟨s', hs', rfl⟩ := step_ren_inv ρ hs
              exact ⟨.natRec z s' (.var x), .natRecS z (.var x) hs', rfl⟩
          | natRecN _ _ hn => exact nomatch hn
      | app a b =>
          cases h with
          | natRecZ _ _ hz =>
              obtain ⟨z', hz', rfl⟩ := step_ren_inv ρ hz
              exact ⟨.natRec z' s (.app a b), .natRecZ s (.app a b) hz', rfl⟩
          | natRecS _ _ hs =>
              obtain ⟨s', hs', rfl⟩ := step_ren_inv ρ hs
              exact ⟨.natRec z s' (.app a b), .natRecS z (.app a b) hs', rfl⟩
          | natRecN _ _ hn =>
              obtain ⟨n', hn', rfl⟩ := step_ren_inv ρ hn
              exact ⟨.natRec z s n', .natRecN z s hn', rfl⟩
      | natRec z₀ s₀ n₀ =>
          cases h with
          | natRecZ _ _ hz =>
              obtain ⟨z', hz', rfl⟩ := step_ren_inv ρ hz
              exact ⟨.natRec z' s (.natRec z₀ s₀ n₀), .natRecZ s (.natRec z₀ s₀ n₀) hz', rfl⟩
          | natRecS _ _ hs =>
              obtain ⟨s', hs', rfl⟩ := step_ren_inv ρ hs
              exact ⟨.natRec z s' (.natRec z₀ s₀ n₀), .natRecS z (.natRec z₀ s₀ n₀) hs', rfl⟩
          | natRecN _ _ hn =>
              obtain ⟨n', hn', rfl⟩ := step_ren_inv ρ hn
              exact ⟨.natRec z s n', .natRecN z s hn', rfl⟩

/-- Reflexive-transitive closure of small-step `β` + `ι` reduction. -/
inductive MultiStep : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Term Γ τ → Prop where
  | refl {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : MultiStep t t
  | step {Γ : Ctx} {τ : Ty} {t₁ t₂ t₃ : Term Γ τ} :
      Step t₁ t₂ → MultiStep t₂ t₃ → MultiStep t₁ t₃

/-- Single-step inclusion into `MultiStep`. -/
theorem MultiStep.single {Γ : Ctx} {τ : Ty} {t₁ t₂ : Term Γ τ}
    (h : Step t₁ t₂) : MultiStep t₁ t₂ :=
  .step h (.refl t₂)

/-- Transitivity of `MultiStep`. -/
theorem MultiStep.trans {Γ : Ctx} {τ : Ty} {t₁ t₂ t₃ : Term Γ τ}
    (h₁₂ : MultiStep t₁ t₂) (h₂₃ : MultiStep t₂ t₃) : MultiStep t₁ t₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | step hst _ ih => exact .step hst (ih h₂₃)

/-- Congruence of `MultiStep` under `lam`. -/
theorem MultiStep.lam {Γ : Ctx} {σ τ : Ty} {t t' : Term (σ :: Γ) τ}
    (h : MultiStep t t') : MultiStep (.lam t) (.lam t') := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.lam hst) ih

/-- Left congruence of `MultiStep` under `app`. -/
theorem MultiStep.appL {Γ : Ctx} {σ τ : Ty} {t₁ t₁' : Term Γ (.arr σ τ)} (t₂ : Term Γ σ)
    (h : MultiStep t₁ t₁') : MultiStep (.app t₁ t₂) (.app t₁' t₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.appL t₂ hst) ih

/-- Right congruence of `MultiStep` under `app`. -/
theorem MultiStep.appR {Γ : Ctx} {σ τ : Ty} (t₁ : Term Γ (.arr σ τ)) {t₂ t₂' : Term Γ σ}
    (h : MultiStep t₂ t₂') : MultiStep (.app t₁ t₂) (.app t₁ t₂') := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.appR t₁ hst) ih

/-- Combined congruence of `MultiStep` under `app`. -/
theorem MultiStep.app {Γ : Ctx} {σ τ : Ty} {t₁ t₁' : Term Γ (.arr σ τ)} {t₂ t₂' : Term Γ σ}
    (h₁ : MultiStep t₁ t₁') (h₂ : MultiStep t₂ t₂') :
    MultiStep (.app t₁ t₂) (.app t₁' t₂') :=
  (MultiStep.appL t₂ h₁).trans (MultiStep.appR t₁' h₂)

/-- Congruence of `MultiStep` under `succ`. -/
theorem MultiStep.succ {Γ : Ctx} {t t' : Term Γ .nat}
    (h : MultiStep t t') : MultiStep (.succ t) (.succ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.succ hst) ih

/-- Zero-branch congruence of `MultiStep` under `natRec`. -/
theorem MultiStep.natRecZ {Γ : Ctx} {τ : Ty} {z z' : Term Γ τ}
    (s : Term Γ (.arr .nat (.arr τ τ))) (n : Term Γ .nat) (hz : MultiStep z z') :
    MultiStep (.natRec z s n) (.natRec z' s n) := by
  induction hz with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.natRecZ s n hst) ih

/-- Successor-branch congruence of `MultiStep` under `natRec`. -/
theorem MultiStep.natRecS {Γ : Ctx} {τ : Ty} (z : Term Γ τ)
    {s s' : Term Γ (.arr .nat (.arr τ τ))} (n : Term Γ .nat) (hs : MultiStep s s') :
    MultiStep (.natRec z s n) (.natRec z s' n) := by
  induction hs with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.natRecS z n hst) ih

/-- Target-numeral congruence of `MultiStep` under `natRec`. -/
theorem MultiStep.natRecN {Γ : Ctx} {τ : Ty} (z : Term Γ τ)
    (s : Term Γ (.arr .nat (.arr τ τ))) {n n' : Term Γ .nat} (hn : MultiStep n n') :
    MultiStep (.natRec z s n) (.natRec z s n') := by
  induction hn with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (.natRecN z s hst) ih

/-- Congruence of `MultiStep` under `natRec` in all three arguments. -/
theorem MultiStep.natRec {Γ : Ctx} {τ : Ty} {z z' : Term Γ τ}
    {s s' : Term Γ (.arr .nat (.arr τ τ))} {n n' : Term Γ .nat}
    (hz : MultiStep z z') (hs : MultiStep s s') (hn : MultiStep n n') :
    MultiStep (.natRec z s n) (.natRec z' s' n') :=
  ((MultiStep.natRecZ s n hz).trans (MultiStep.natRecS z' n hs)).trans
    (MultiStep.natRecN z' s' hn)

/-- Multi-step reduction is stable under renaming. -/
theorem multiStep_ren {Γ Δ : Ctx} {τ : Ty} (ρ : Ren Γ Δ) {t t' : Term Γ τ}
    (h : MultiStep t t') : MultiStep (ren ρ t) (ren ρ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (step_ren ρ hst) ih

/-- Multi-step reduction is stable under simultaneous substitution. -/
theorem multiStep_subst {Γ Δ : Ctx} {τ : Ty} (θ : Subst Γ Δ) {t t' : Term Γ τ}
    (h : MultiStep t t') : MultiStep (subst θ t) (subst θ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact .step (step_subst θ hst) ih

/-- Multi-step substitution in the substituted argument `u` of `subst0 t u`. -/
theorem multiStep_subst0_right {Γ : Ctx} {σ τ : Ty} (t : Term (σ :: Γ) τ)
    {u u' : Term Γ σ} (h : MultiStep u u') :
    MultiStep (subst0 t u) (subst0 t u') := by
  suffices ∀ {Γ' Δ : Ctx} {α : Ty} (t : Term Γ' α) (θ₁ θ₂ : Subst Γ' Δ),
      (∀ {β : Ty} (x : Var Γ' β), MultiStep (θ₁ x) (θ₂ x)) →
      MultiStep (subst θ₁ t) (subst θ₂ t) by
    apply this t (substSingle u) (substSingle u')
    intro β x
    cases x with
    | vz => exact h
    | vs y => exact .refl (.var y)
  intro Γ' Δ α t
  induction t generalizing Δ with
  | var x => intro θ₁ θ₂ hθ; exact hθ x
  | zero => intro _ _ _; exact .refl .zero
  | succ n ih => intro θ₁ θ₂ hθ; exact .succ (ih θ₁ θ₂ hθ)
  | app t₁ t₂ ih₁ ih₂ => intro θ₁ θ₂ hθ; exact .app (ih₁ θ₁ θ₂ hθ) (ih₂ θ₁ θ₂ hθ)
  | lam b ih =>
      intro θ₁ θ₂ hθ
      apply MultiStep.lam
      apply ih (substLift θ₁) (substLift θ₂)
      intro β x
      cases x with
      | vz => exact .refl (.var .vz)
      | vs y => exact multiStep_ren renWk (hθ y)
  | natRec z s n ihz ihs ihn =>
      intro θ₁ θ₂ hθ
      exact .natRec (ihz θ₁ θ₂ hθ) (ihs θ₁ θ₂ hθ) (ihn θ₁ θ₂ hθ)

/-- A term is in normal form (`IsNormal t`) iff no small-step `β` or `ι` reduction applies. -/
def IsNormal {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : Prop :=
  ∀ t' : Term Γ τ, ¬ Step t t'

/-- Every variable is in normal form. -/
theorem isNormal_var {Γ : Ctx} {τ : Ty} (x : Var Γ τ) : IsNormal (.var x) :=
  fun _ h => nomatch h

/-- `zero` is in normal form. -/
theorem isNormal_zero {Γ : Ctx} : IsNormal (.zero (Γ := Γ)) :=
  fun _ h => nomatch h

/-- `succ n` is normal whenever `n` is normal. -/
theorem isNormal_succ {Γ : Ctx} {n : Term Γ .nat} (h : IsNormal n) : IsNormal (.succ n) := by
  intro t' hst
  cases hst with
  | succ hn => exact h _ hn

/-- Every canonical numeral `numeral k` is in normal form. -/
theorem isNormal_numeral {Γ : Ctx} : ∀ (k : Nat), IsNormal (numeral (Γ := Γ) k)
  | 0 => isNormal_zero
  | k + 1 => isNormal_succ (isNormal_numeral k)

/-- A normal form reduces only to itself under `MultiStep`. -/
theorem multiStep_of_isNormal {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (hn : IsNormal t) (hm : MultiStep t t') : t' = t := by
  cases hm with
  | refl _ => rfl
  | step hst _ => exact False.elim (hn _ hst)

/-! ## Section 5: Executable Deterministic Stepper for Kernel-Verified Traces -/

/-- Executable deterministic leftmost-outermost single-step reducer for System `T`.
Returns `none` iff the term is in normal form. -/
def stepDet : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Option (Term Γ τ)
  | _, _, .var _ => none
  | _, _, .zero => none
  | _, _, .lam t => (stepDet t).map .lam
  | _, _, .succ t => (stepDet t).map .succ
  | _, _, .app (.lam t) u => some (subst0 t u)
  | _, _, .app t₁ t₂ =>
      match stepDet t₁ with
      | some t₁' => some (.app t₁' t₂)
      | none => (stepDet t₂).map (.app t₁)
  | _, _, .natRec z _ .zero => some z
  | _, _, .natRec z s (.succ n) => some (.app (.app s n) (.natRec z s n))
  | _, _, .natRec z s n =>
      match stepDet n with
      | some n' => some (.natRec z s n')
      | none =>
          match stepDet z with
          | some z' => some (.natRec z' s n)
          | none => (stepDet s).map (fun s' => .natRec z s' n)

/-- Soundness of `stepDet`: every step produced by `stepDet` is a valid `Step`. -/
theorem stepDet_sound :
    ∀ {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}, stepDet t = some t' → Step t t'
  | _, _, .var _, _, h => nomatch h
  | _, _, .zero, _, h => nomatch h
  | _, _, .lam b, _, h => by
      dsimp [stepDet] at h
      cases hb : stepDet b with
      | none => rw [hb] at h; exact nomatch h
      | some b' =>
          rw [hb] at h
          injection h with h'
          subst h'
          exact .lam (stepDet_sound hb)
  | _, _, .succ n, _, h => by
      dsimp [stepDet] at h
      cases hn : stepDet n with
      | none => rw [hn] at h; exact nomatch h
      | some n' =>
          rw [hn] at h
          injection h with h'
          subst h'
          exact .succ (stepDet_sound hn)
  | _, _, .app (.lam b) u, _, h => by
      injection h with h'
      subst h'
      exact .beta b u
  | _, _, .app (.var x) t₂, _, h => by
      dsimp [stepDet] at h
      cases h₂ : stepDet t₂ with
      | none => rw [h₂] at h; exact nomatch h
      | some t₂' =>
          rw [h₂] at h
          injection h with h'
          subst h'
          exact .appR (.var x) (stepDet_sound h₂)
  | _, _, .app (.app a b) t₂, _, h => by
      dsimp [stepDet] at h
      cases h₁ : stepDet (.app a b) with
      | some t₁' =>
          rw [h₁] at h
          injection h with h'
          subst h'
          exact .appL t₂ (stepDet_sound h₁)
      | none =>
          rw [h₁] at h
          cases h₂ : stepDet t₂ with
          | none => rw [h₂] at h; exact nomatch h
          | some t₂' =>
              rw [h₂] at h
              injection h with h'
              subst h'
              exact .appR (.app a b) (stepDet_sound h₂)
  | _, _, .app (.natRec z s n) t₂, _, h => by
      dsimp [stepDet] at h
      cases h₁ : stepDet (.natRec z s n) with
      | some t₁' =>
          rw [h₁] at h
          injection h with h'
          subst h'
          exact .appL t₂ (stepDet_sound h₁)
      | none =>
          rw [h₁] at h
          cases h₂ : stepDet t₂ with
          | none => rw [h₂] at h; exact nomatch h
          | some t₂' =>
              rw [h₂] at h
              injection h with h'
              subst h'
              exact .appR (.natRec z s n) (stepDet_sound h₂)
  | _, _, .natRec z s .zero, _, h => by
      dsimp [stepDet] at h
      injection h with h'
      subst h'
      exact .iotaZero z s
  | _, _, .natRec z s (.succ n), _, h => by
      dsimp [stepDet] at h
      injection h with h'
      subst h'
      exact .iotaSucc z s n
  | _, _, .natRec z s (.var x), _, h => by
      dsimp [stepDet] at h
      cases hz : stepDet z with
      | some z' =>
          rw [hz] at h
          injection h with h'
          subst h'
          exact .natRecZ s (.var x) (stepDet_sound hz)
      | none =>
          rw [hz] at h
          cases hs : stepDet s with
          | none => rw [hs] at h; exact nomatch h
          | some s' =>
              rw [hs] at h
              injection h with h'
              subst h'
              exact .natRecS z (.var x) (stepDet_sound hs)
  | _, _, .natRec z s (.app a b), _, h => by
      dsimp [stepDet] at h
      cases hn : stepDet (.app a b) with
      | some n' =>
          rw [hn] at h
          injection h with h'
          subst h'
          exact .natRecN z s (stepDet_sound hn)
      | none =>
          rw [hn] at h
          cases hz : stepDet z with
          | some z' =>
              rw [hz] at h
              injection h with h'
              subst h'
              exact .natRecZ s (.app a b) (stepDet_sound hz)
          | none =>
              rw [hz] at h
              cases hs : stepDet s with
              | none => rw [hs] at h; exact nomatch h
              | some s' =>
                  rw [hs] at h
                  injection h with h'
                  subst h'
                  exact .natRecS z (.app a b) (stepDet_sound hs)
  | _, _, .natRec z s (.natRec z₀ s₀ n₀), _, h => by
      dsimp [stepDet] at h
      cases hn : stepDet (.natRec z₀ s₀ n₀) with
      | some n' =>
          rw [hn] at h
          injection h with h'
          subst h'
          exact .natRecN z s (stepDet_sound hn)
      | none =>
          rw [hn] at h
          cases hz : stepDet z with
          | some z' =>
              rw [hz] at h
              injection h with h'
              subst h'
              exact .natRecZ s (.natRec z₀ s₀ n₀) (stepDet_sound hz)
          | none =>
              rw [hz] at h
              cases hs : stepDet s with
              | none => rw [hs] at h; exact nomatch h
              | some s' =>
                  rw [hs] at h
                  injection h with h'
                  subst h'
                  exact .natRecS z (.natRec z₀ s₀ n₀) (stepDet_sound hs)

/-- Completeness of `stepDet`: if `stepDet t = none`, then `t` is in normal form. -/
theorem isNormal_of_stepDet_none :
    ∀ {Γ : Ctx} {τ : Ty} {t : Term Γ τ}, stepDet t = none → IsNormal t
  | _, _, .var x, _ => isNormal_var x
  | _, _, .zero, _ => isNormal_zero
  | _, _, .lam b, h => by
      dsimp [stepDet] at h
      cases hb : stepDet b with
      | some _ => rw [hb] at h; exact nomatch h
      | none =>
          intro t' hst
          cases hst with
          | lam h' => exact isNormal_of_stepDet_none hb _ h'
  | _, _, .succ n, h => by
      dsimp [stepDet] at h
      cases hn : stepDet n with
      | some _ => rw [hn] at h; exact nomatch h
      | none => exact isNormal_succ (isNormal_of_stepDet_none hn)
  | _, _, .app (.lam _) _, h => nomatch h
  | _, _, .app (.var x) t₂, h => by
      dsimp [stepDet] at h
      cases h₂ : stepDet t₂ with
      | some _ => rw [h₂] at h; exact nomatch h
      | none =>
          intro t' hst
          cases hst with
          | appL _ h₁ => exact nomatch h₁
          | appR _ h' => exact isNormal_of_stepDet_none h₂ _ h'
  | _, _, .app (.app a b) t₂, h => by
      dsimp [stepDet] at h
      cases h₁ : stepDet (.app a b) with
      | some _ => rw [h₁] at h; exact nomatch h
      | none =>
          rw [h₁] at h
          cases h₂ : stepDet t₂ with
          | some _ => rw [h₂] at h; exact nomatch h
          | none =>
              intro t' hst
              cases hst with
              | appL _ h' => exact isNormal_of_stepDet_none h₁ _ h'
              | appR _ h' => exact isNormal_of_stepDet_none h₂ _ h'
  | _, _, .app (.natRec z s n) t₂, h => by
      dsimp [stepDet] at h
      cases h₁ : stepDet (.natRec z s n) with
      | some _ => rw [h₁] at h; exact nomatch h
      | none =>
          rw [h₁] at h
          cases h₂ : stepDet t₂ with
          | some _ => rw [h₂] at h; exact nomatch h
          | none =>
              intro t' hst
              cases hst with
              | appL _ h' => exact isNormal_of_stepDet_none h₁ _ h'
              | appR _ h' => exact isNormal_of_stepDet_none h₂ _ h'
  | _, _, .natRec _ _ .zero, h => nomatch h
  | _, _, .natRec _ _ (.succ _), h => nomatch h
  | _, _, .natRec z s (.var x), h => by
      dsimp [stepDet] at h
      cases hz : stepDet z with
      | some _ => rw [hz] at h; exact nomatch h
      | none =>
          rw [hz] at h
          cases hs : stepDet s with
          | some _ => rw [hs] at h; exact nomatch h
          | none =>
              intro t' hst
              cases hst with
              | natRecZ _ _ h' => exact isNormal_of_stepDet_none hz _ h'
              | natRecS _ _ h' => exact isNormal_of_stepDet_none hs _ h'
              | natRecN _ _ h' => exact nomatch h'
  | _, _, .natRec z s (.app a b), h => by
      dsimp [stepDet] at h
      cases hn : stepDet (.app a b) with
      | some _ => rw [hn] at h; exact nomatch h
      | none =>
          rw [hn] at h
          cases hz : stepDet z with
          | some _ => rw [hz] at h; exact nomatch h
          | none =>
              rw [hz] at h
              cases hs : stepDet s with
              | some _ => rw [hs] at h; exact nomatch h
              | none =>
                  intro t' hst
                  cases hst with
                  | natRecZ _ _ h' => exact isNormal_of_stepDet_none hz _ h'
                  | natRecS _ _ h' => exact isNormal_of_stepDet_none hs _ h'
                  | natRecN _ _ h' => exact isNormal_of_stepDet_none hn _ h'
  | _, _, .natRec z s (.natRec z₀ s₀ n₀), h => by
      dsimp [stepDet] at h
      cases hn : stepDet (.natRec z₀ s₀ n₀) with
      | some _ => rw [hn] at h; exact nomatch h
      | none =>
          rw [hn] at h
          cases hz : stepDet z with
          | some _ => rw [hz] at h; exact nomatch h
          | none =>
              rw [hz] at h
              cases hs : stepDet s with
              | some _ => rw [hs] at h; exact nomatch h
              | none =>
                  intro t' hst
                  cases hst with
                  | natRecZ _ _ h' => exact isNormal_of_stepDet_none hz _ h'
                  | natRecS _ _ h' => exact isNormal_of_stepDet_none hs _ h'
                  | natRecN _ _ h' => exact isNormal_of_stepDet_none hn _ h'

/-- Exact characterization: `stepDet t = none` iff `t` is in normal form. -/
theorem stepDet_none_iff_isNormal {Γ : Ctx} {τ : Ty} (t : Term Γ τ) :
    stepDet t = none ↔ IsNormal t := by
  constructor
  · exact isNormal_of_stepDet_none
  · intro hn
    cases h : stepDet t with
    | none => rfl
    | some t' => exact False.elim (hn t' (stepDet_sound h))

/-- Fuel-bounded executable evaluator iterating `stepDet` up to `fuel` times. -/
def evalSteps {Γ : Ctx} {τ : Ty} : Nat → Term Γ τ → Term Γ τ
  | 0, t => t
  | fuel + 1, t =>
      match stepDet t with
      | some t' => evalSteps fuel t'
      | none => t

/-- Every fuel-bounded evaluation `evalSteps fuel t` is a sound multi-step reduction. -/
theorem evalSteps_multiStep {Γ : Ctx} {τ : Ty} :
    ∀ (fuel : Nat) (t : Term Γ τ), MultiStep t (evalSteps fuel t)
  | 0, t => .refl t
  | fuel + 1, t => by
      dsimp [evalSteps]
      cases h : stepDet t with
      | none => exact .refl t
      | some t' => exact .step (stepDet_sound h) (evalSteps_multiStep fuel t')

/-! ## Section 6: Parallel Reduction, Takahashi's Triangle, and Confluence -/

/-- Simultaneous parallel `β` + `ι` reduction (`ParStep`), contracting any subset of
existing redexes in parallel in a single step. -/
inductive ParStep : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Term Γ τ → Prop where
  | var {Γ : Ctx} {τ : Ty} (x : Var Γ τ) : ParStep (.var x) (.var x)
  | zero {Γ : Ctx} : ParStep (.zero (Γ := Γ)) .zero
  | lam {Γ : Ctx} {σ τ : Ty} {t t' : Term (σ :: Γ) τ} :
      ParStep t t' → ParStep (.lam t) (.lam t')
  | app {Γ : Ctx} {σ τ : Ty} {t₁ t₁' : Term Γ (.arr σ τ)} {t₂ t₂' : Term Γ σ} :
      ParStep t₁ t₁' → ParStep t₂ t₂' → ParStep (.app t₁ t₂) (.app t₁' t₂')
  | succ {Γ : Ctx} {t t' : Term Γ .nat} :
      ParStep t t' → ParStep (.succ t) (.succ t')
  | natRec {Γ : Ctx} {τ : Ty} {z z' : Term Γ τ}
      {s s' : Term Γ (.arr .nat (.arr τ τ))} {n n' : Term Γ .nat} :
      ParStep z z' → ParStep s s' → ParStep n n' →
      ParStep (.natRec z s n) (.natRec z' s' n')
  | beta {Γ : Ctx} {σ τ : Ty} {t t' : Term (σ :: Γ) τ} {u u' : Term Γ σ} :
      ParStep t t' → ParStep u u' →
      ParStep (.app (.lam t) u) (subst0 t' u')
  | iotaZero {Γ : Ctx} {τ : Ty} {z z' : Term Γ τ} (s : Term Γ (.arr .nat (.arr τ τ))) :
      ParStep z z' → ParStep (.natRec z s .zero) z'
  | iotaSucc {Γ : Ctx} {τ : Ty} {z z' : Term Γ τ}
      {s s' : Term Γ (.arr .nat (.arr τ τ))} {n n' : Term Γ .nat} :
      ParStep z z' → ParStep s s' → ParStep n n' →
      ParStep (.natRec z s (.succ n)) (.app (.app s' n') (.natRec z' s' n'))

/-- Reflexivity of parallel reduction. -/
theorem ParStep.refl : ∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), ParStep t t
  | _, _, .var x => .var x
  | _, _, .zero => .zero
  | _, _, .lam t => .lam (ParStep.refl t)
  | _, _, .app t₁ t₂ => .app (ParStep.refl t₁) (ParStep.refl t₂)
  | _, _, .succ t => .succ (ParStep.refl t)
  | _, _, .natRec z s n => .natRec (ParStep.refl z) (ParStep.refl s) (ParStep.refl n)

/-- Every single-step reduction `Step` is a parallel reduction `ParStep`. -/
theorem Step.toParStep {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (h : Step t t') : ParStep t t' := by
  induction h with
  | beta b u => exact .beta (ParStep.refl b) (ParStep.refl u)
  | iotaZero z s => exact .iotaZero s (ParStep.refl z)
  | iotaSucc z s n => exact .iotaSucc (ParStep.refl z) (ParStep.refl s) (ParStep.refl n)
  | lam _ ih => exact .lam ih
  | appL t₂ _ ih => exact .app ih (ParStep.refl t₂)
  | appR t₁ _ ih => exact .app (ParStep.refl t₁) ih
  | succ _ ih => exact .succ ih
  | natRecZ s n _ ih => exact .natRec ih (ParStep.refl s) (ParStep.refl n)
  | natRecS z n _ ih => exact .natRec (ParStep.refl z) ih (ParStep.refl n)
  | natRecN z s _ ih => exact .natRec (ParStep.refl z) (ParStep.refl s) ih

/-- Every parallel reduction `ParStep` decomposes into a sequence of small steps `MultiStep`. -/
theorem ParStep.toMultiStep {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (h : ParStep t t') : MultiStep t t' := by
  induction h with
  | var x => exact .refl (.var x)
  | zero => exact .refl .zero
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | succ _ ih => exact .succ ih
  | natRec _ _ _ ihz ihs ihn => exact .natRec ihz ihs ihn
  | beta _ _ iht ihu =>
      exact (MultiStep.app (.lam iht) ihu).trans (.single (.beta _ _))
  | iotaZero s _ ihz =>
      exact (MultiStep.natRec ihz (.refl s) (.refl .zero)).trans (.single (.iotaZero _ _))
  | iotaSucc _ _ _ ihz ihs ihn =>
      exact (MultiStep.natRec ihz ihs (.succ ihn)).trans (.single (.iotaSucc _ _ _))

/-- Parallel reduction is stable under renaming. -/
theorem parStep_ren {Γ Δ : Ctx} {τ : Ty} (ρ : Ren Γ Δ) {t t' : Term Γ τ}
    (h : ParStep t t') : ParStep (ren ρ t) (ren ρ t') := by
  induction h generalizing Δ with
  | var x => exact .var (ρ x)
  | zero => exact .zero
  | lam _ ih => exact .lam (ih (renLift ρ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ ρ) (ih₂ ρ)
  | succ _ ih => exact .succ (ih ρ)
  | natRec _ _ _ ihz ihs ihn => exact .natRec (ihz ρ) (ihs ρ) (ihn ρ)
  | beta _ _ iht ihu =>
      dsimp [ren]
      rw [subst0_ren]
      exact .beta (iht (renLift ρ)) (ihu ρ)
  | iotaZero _ _ ihz => exact .iotaZero _ (ihz ρ)
  | iotaSucc _ _ _ ihz ihs ihn => exact .iotaSucc (ihz ρ) (ihs ρ) (ihn ρ)

/-- Parallel substitution lemma: parallel reduction is simultaneously stable in both
the term and the substitution mapping. -/
theorem parStep_subst {Γ Δ : Ctx} {τ : Ty} {θ₁ θ₂ : Subst Γ Δ} {t t' : Term Γ τ}
    (hθ : ∀ {σ : Ty} (x : Var Γ σ), ParStep (θ₁ x) (θ₂ x))
    (ht : ParStep t t') : ParStep (subst θ₁ t) (subst θ₂ t') := by
  induction ht generalizing Δ with
  | var x => exact hθ x
  | zero => exact .zero
  | lam _ ih =>
      apply ParStep.lam
      apply ih
      intro σ x
      cases x with
      | vz => exact .var .vz
      | vs y => exact parStep_ren renWk (hθ y)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hθ) (ih₂ hθ)
  | succ _ ih => exact .succ (ih hθ)
  | natRec _ _ _ ihz ihs ihn => exact .natRec (ihz hθ) (ihs hθ) (ihn hθ)
  | beta _ _ iht ihu =>
      dsimp [subst]
      rw [subst0_subst]
      apply ParStep.beta
      · apply iht
        intro σ x
        cases x with
        | vz => exact .var .vz
        | vs y => exact parStep_ren renWk (hθ y)
      · exact ihu hθ
  | iotaZero _ _ ihz => exact .iotaZero _ (ihz hθ)
  | iotaSucc _ _ _ ihz ihs ihn => exact .iotaSucc (ihz hθ) (ihs hθ) (ihn hθ)

/-- Single-variable substitution preserves parallel reduction in both arguments. -/
theorem parStep_subst0 {Γ : Ctx} {σ τ : Ty} {t t' : Term (σ :: Γ) τ} {u u' : Term Γ σ}
    (ht : ParStep t t') (hu : ParStep u u') :
    ParStep (subst0 t u) (subst0 t' u') := by
  apply parStep_subst _ ht
  intro α x
  cases x with
  | vz => exact hu
  | vs y => exact .var y

/-- Takahashi's complete development `completeDev t`: simultaneously contracts every
`β` and `ι` redex present in `t` in a single bottom-up pass. -/
def completeDev : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Term Γ τ
  | _, _, .var x => .var x
  | _, _, .zero => .zero
  | _, _, .lam t => .lam (completeDev t)
  | _, _, .succ t => .succ (completeDev t)
  | _, _, .app (.lam b) u => subst0 (completeDev b) (completeDev u)
  | _, _, .app t₁ t₂ => .app (completeDev t₁) (completeDev t₂)
  | _, _, .natRec z _ .zero => completeDev z
  | _, _, .natRec z s (.succ n) =>
      .app (.app (completeDev s) (completeDev n))
        (.natRec (completeDev z) (completeDev s) (completeDev n))
  | _, _, .natRec z s n => .natRec (completeDev z) (completeDev s) (completeDev n)

/-- Takahashi's Triangle Lemma: every parallel reduct `t'` of `t` parallel-reduces in
one step to the complete development `completeDev t`. -/
theorem parStep_completeDev {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (h : ParStep t t') : ParStep t' (completeDev t) := by
  induction h with
  | var x => exact .var x
  | zero => exact .zero
  | lam _ ih => exact .lam ih
  | succ _ ih => exact .succ ih
  | beta _ _ ihb ihu => exact parStep_subst0 ihb ihu
  | iotaZero _ _ ihz => exact ihz
  | iotaSucc _ _ _ ihz ihs ihn =>
      exact .app (.app ihs ihn) (.natRec ihz ihs ihn)
  | @app _ _ _ t₁ t₁' t₂ t₂' h₁ _ ih₁ ih₂ =>
      cases t₁ with
      | lam b =>
          cases h₁ with
          | lam hb =>
              cases ih₁ with
              | lam ihb =>
                  exact .beta ihb ih₂
      | var _ | app _ _ | natRec _ _ _ =>
          exact .app ih₁ ih₂
  | @natRec _ _ z z' s s' n n' _ _ hn ihz ihs ihn =>
      cases n with
      | zero =>
          cases hn with
          | zero => exact .iotaZero s' ihz
      | succ m =>
          cases hn with
          | succ hm =>
              cases ihn with
              | succ ihm => exact .iotaSucc ihz ihs ihm
      | var _ | app _ _ | natRec _ _ _ =>
          exact .natRec ihz ihs ihn

/-- Diamond property of parallel reduction (`ParStep`), witnessed constructively by
Takahashi's complete development `completeDev t`. -/
theorem parStep_diamond {Γ : Ctx} {τ : Ty} {t t₁ t₂ : Term Γ τ}
    (h₁ : ParStep t t₁) (h₂ : ParStep t t₂) :
    ∃ u : Term Γ τ, ParStep t₁ u ∧ ParStep t₂ u :=
  ⟨completeDev t, parStep_completeDev h₁, parStep_completeDev h₂⟩

/-- Reflexive-transitive closure of parallel reduction. -/
inductive ParMultiStep : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Term Γ τ → Prop where
  | refl {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : ParMultiStep t t
  | step {Γ : Ctx} {τ : Ty} {t₁ t₂ t₃ : Term Γ τ} :
      ParStep t₁ t₂ → ParMultiStep t₂ t₃ → ParMultiStep t₁ t₃

/-- Equivalence between multi-step small-step reduction `MultiStep` and multi-step
parallel reduction `ParMultiStep`. -/
theorem multiStep_iff_parMultiStep {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ} :
    MultiStep t t' ↔ ParMultiStep t t' := by
  constructor
  · intro h
    induction h with
    | refl _ => exact .refl _
    | step hst _ ih => exact .step (Step.toParStep hst) ih
  · intro h
    induction h with
    | refl _ => exact .refl _
    | step hp _ ih => exact (ParStep.toMultiStep hp).trans ih

/-- Strip lemma for parallel reduction: a single `ParStep` commutes with `ParMultiStep`. -/
theorem parStep_strip {Γ : Ctx} {τ : Ty} {t t₁ t₂ : Term Γ τ}
    (h₁ : ParStep t t₁) (h₂ : ParMultiStep t t₂) :
    ∃ u : Term Γ τ, ParMultiStep t₁ u ∧ ParStep t₂ u := by
  induction h₂ generalizing t₁ with
  | refl _ => exact ⟨t₁, .refl t₁, h₁⟩
  | step hp _ ih =>
      obtain ⟨w, h₁w, h₂w⟩ := parStep_diamond h₁ hp
      obtain ⟨u, hwu, h₂u⟩ := ih h₂w
      exact ⟨u, .step h₁w hwu, h₂u⟩

/-- Confluence of `ParMultiStep`. -/
theorem parMultiStep_confluent {Γ : Ctx} {τ : Ty} {t t₁ t₂ : Term Γ τ}
    (h₁ : ParMultiStep t t₁) (h₂ : ParMultiStep t t₂) :
    ∃ u : Term Γ τ, ParMultiStep t₁ u ∧ ParMultiStep t₂ u := by
  induction h₁ generalizing t₂ with
  | refl _ => exact ⟨t₂, h₂, .refl t₂⟩
  | step hp _ ih =>
      obtain ⟨w, hmw, h₂w⟩ := parStep_strip hp h₂
      obtain ⟨u, h₁u, hwu⟩ := ih hmw
      exact ⟨u, h₁u, .step h₂w hwu⟩

/-- **Church–Rosser Confluence for Gödel's System `T` (`tait67_systemT_confluent`):**
If a well-typed System `T` term `t` multi-step reduces to both `t₁` and `t₂` under full
non-deterministic `β`+`ι` reduction, then there exists a common reduct `u` such that
`MultiStep t₁ u` and `MultiStep t₂ u`. -/
theorem tait67_systemT_confluent {Γ : Ctx} {τ : Ty} {t t₁ t₂ : Term Γ τ}
    (h₁ : MultiStep t t₁) (h₂ : MultiStep t t₂) :
    ∃ u : Term Γ τ, MultiStep t₁ u ∧ MultiStep t₂ u := by
  obtain ⟨u, hu₁, hu₂⟩ :=
    parMultiStep_confluent (multiStep_iff_parMultiStep.mp h₁) (multiStep_iff_parMultiStep.mp h₂)
  exact ⟨u, multiStep_iff_parMultiStep.mpr hu₁, multiStep_iff_parMultiStep.mpr hu₂⟩

/-- **Uniqueness of Normal Forms (`tait67_unique_normal_form`):**
If a System `T` term `t` reduces to two normal forms `u₁` and `u₂`, then `u₁ = u₂`. -/
theorem tait67_unique_normal_form {Γ : Ctx} {τ : Ty} {t u₁ u₂ : Term Γ τ}
    (h₁ : MultiStep t u₁) (h₂ : MultiStep t u₂)
    (hn₁ : IsNormal u₁) (hn₂ : IsNormal u₂) : u₁ = u₂ := by
  obtain ⟨w, hw₁, hw₂⟩ := tait67_systemT_confluent h₁ h₂
  have e₁ : w = u₁ := multiStep_of_isNormal hn₁ hw₁
  have e₂ : w = u₂ := multiStep_of_isNormal hn₂ hw₂
  exact e₁.symm.trans e₂

/-- Uniqueness of numeral normal forms: if `t` reduces to both `numeral k` and
`numeral m`, then `k = m`. -/
theorem multiStep_numeral_unique {Γ : Ctx} {t : Term Γ .nat} {k m : Nat}
    (hk : MultiStep t (numeral k)) (hm : MultiStep t (numeral m)) : k = m :=
  numeral_injective (tait67_unique_normal_form hk hm (isNormal_numeral k) (isNormal_numeral m))

end PNP.Tait67SystemTAndReductionCore
