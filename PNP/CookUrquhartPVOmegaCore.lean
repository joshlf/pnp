import PNP.PV1BoundedArithmetic
import PNP.KPTStudentTeacherCore

/-!
# Cook–Urquhart Higher-Type Feasible Functionals `PV^ω` and `IPV^ω` Core

Formalizes the higher-type feasible lambda calculus `PV^ω` and the intuitionistic higher-type
bounded arithmetic `IPV^ω` of Cook and Urquhart (1993, *Functional Interpretations of Feasibly
Constructive Arithmetic*, Annals of Pure and Applied Logic 63(2), pp. 103–200).

## Contents

1. **Section 1 — Simple Finite Types (`SimpleType`), Environments (`TyEnv`), & Denotations:**
   - Defines finite types `unit`, `nat`, `prod`, and `arrow`, their standard set-theoretic
     denotations `Denote`, default inhabitants `defaultVal`, pointwise conditionals `condVal`,
     typed de Bruijn variables `TyVar`, and heterogeneous environments `TyEnv`.
2. **Section 2 — Higher-Type Feasible Lambda Calculus `PV^ω` (`PVOmegaTerm`):**
   - Defines intrinsically-typed `PV^ω` terms extending pure Cobham `PV₁` functions
     (`PV1Func false k`) with unit, pairing/projections, lambda abstraction/application,
     higher-type conditionals `condTy`, and higher-context base-type limited recursion on binary
     notation `lrnTerm`.
   - Develops typed renaming, weakening, simultaneous substitution, single-variable substitution,
     denotational semantics `evalPVOmega`, and the faithful embedding of first-order `PV₁` terms.
3. **Section 3 — Kripke Normalization-by-Evaluation & Exact First-Order Conservativity:**
   - Interprets `PV^ω` terms into a Kripke-monotone family of syntactic `PV₁` terms
     (`SymDenote ctx σ`, `symEval`) and proves the Fundamental Lemma of Logical Relations
     (`eval_symEval`), constructively (`[propext, Quot.sound]`, choice-free).
   - Extracts explicit Cobham `PV₁` functions from closed unary and multi-argument `PV^ω`
     terms (`pvOmega_first_order_extracts_pv1`, `pvOmega_multi_arg_extracts_pv1`) and compiles
     them directly into clocked `BinaryMachine` polynomial-time transducers
     (`pvOmega_first_order_compiles_to_bm_fp`) via `KPTStudentTeacherCore.pv1_to_bmPolyTimeFn`.
4. **Section 4 — Higher-Type Intuitionistic Bounded Arithmetic `IPV^ω` (`IPVForm`, `IPVProof`):**
   - Defines higher-type formulas `IPVForm` with finite-type quantifiers `∃x^σ`, `∀x^σ`,
     bounded `NP` (`Σ^b_1`) formulas `npForm`, quantifier-free / existential-free fragments
     (`IsEF`), defining equations `PVOmegaConv`, arithmetic axioms `PV1ArithAx`, and the
     proof-relevant intuitionistic natural-deduction calculus `IPVProof ext Γ Δ φ` with
     higher-type `NP`-`PIND` (`np_pind`) and optional Dialectica extensions (`MP`, `IP_ef`, `AC`).
   - Proves constructive standard-model soundness (`ipvOmega_sound`) for `IPV^ω` (`ext = false`).
-/

namespace PNP.CookUrquhartPVOmega

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice (Word pairWord)
open PNP.ClockedSearch

/-! ## Section 1: Simple Finite Types, Contexts, & Standard Denotations -/

/-- Finite simple types for Cook–Urquhart's higher-type feasible lambda calculus `PV^ω`. -/
inductive SimpleType : Type
  | unit : SimpleType
  | nat : SimpleType
  | prod (σ τ : SimpleType) : SimpleType
  | arrow (σ τ : SimpleType) : SimpleType
  deriving DecidableEq, Repr

/-- Standard set-theoretic denotation of a finite simple type. -/
@[reducible] def Denote : SimpleType → Type
  | .unit => PUnit
  | .nat => Nat
  | .prod σ τ => Denote σ × Denote τ
  | .arrow σ τ => Denote σ → Denote τ

/-- Canonical default inhabitant of every finite simple type. -/
def defaultVal : (σ : SimpleType) → Denote σ
  | .unit => PUnit.unit
  | .nat => (0 : Nat)
  | .prod σ τ => (defaultVal σ, defaultVal τ)
  | .arrow _ τ => fun _ => defaultVal τ

/-- Higher-type conditional matching Cobham `PV1Func.cond`: returns `e` when `c = 0`, else `t`. -/
def condVal : (σ : SimpleType) → Nat → Denote σ → Denote σ → Denote σ
  | .unit, _, _, _ => PUnit.unit
  | .nat, c, t, e => if c = 0 then e else t
  | .prod σ τ, c, t, e => (condVal σ c t.1 e.1, condVal τ c t.2 e.2)
  | .arrow _ τ, c, f, g => fun x => condVal τ c (f x) (g x)

/-- Pointwise evaluation of `condVal` when the condition is `0`. -/
@[simp] theorem condVal_zero : ∀ (σ : SimpleType) (t e : Denote σ),
    condVal σ 0 t e = e
  | .unit, _, _ => rfl
  | .nat, _, _ => rfl
  | .prod σ τ, t, e => Prod.ext (condVal_zero σ t.1 e.1) (condVal_zero τ t.2 e.2)
  | .arrow _ τ, f, g => funext fun x => condVal_zero τ (f x) (g x)

/-- Pointwise evaluation of `condVal` when the condition is nonzero. -/
theorem condVal_ne_zero : ∀ (σ : SimpleType) {c : Nat} (_ : c ≠ 0) (t e : Denote σ),
    condVal σ c t e = t
  | .unit, _, _, _, _ => rfl
  | .nat, _, hc, _, _ => by simp only [condVal, hc, ↓reduceIte]
  | .prod σ τ, _, hc, t, e =>
      Prod.ext (condVal_ne_zero σ hc t.1 e.1) (condVal_ne_zero τ hc t.2 e.2)
  | .arrow _ τ, _, hc, f, g => funext fun x => condVal_ne_zero τ hc (f x) (g x)

/-- `condVal` agrees with a single top-level `if c = 0 then e else t` at every simple type. -/
theorem condVal_eq_ite (σ : SimpleType) (c : Nat) (t e : Denote σ) :
    condVal σ c t e = if c = 0 then e else t := by
  cases c with
  | zero => simp [condVal_zero]
  | succ m => simp [condVal_ne_zero σ (Nat.succ_ne_zero m)]

/-- Typing context listing the simple types of bound variables from innermost (`0`) outward. -/
abbrev TyCtx := List SimpleType

/-- Intrinsically-typed de Bruijn variable index into a typing context `Γ`. -/
inductive TyVar : TyCtx → SimpleType → Type
  | vz {Γ : TyCtx} {σ : SimpleType} : TyVar (σ :: Γ) σ
  | vs {Γ : TyCtx} {σ τ : SimpleType} (v : TyVar Γ σ) : TyVar (τ :: Γ) σ

/-- Heterogeneous valuation environment assigning a `Denote σ` value to every entry of `Γ`. -/
inductive TyEnv : TyCtx → Type
  | nil : TyEnv []
  | cons {Γ : TyCtx} {σ : SimpleType} (v : Denote σ) (ρ : TyEnv Γ) : TyEnv (σ :: Γ)

/-- Look up the value of a typed de Bruijn variable in `TyEnv Γ`. -/
def TyEnv.lookup : ∀ {Γ : TyCtx} {σ : SimpleType}, TyEnv Γ → TyVar Γ σ → Denote σ
  | _ :: _, _, .cons v _, .vz => v
  | _ :: _, _, .cons _ ρ, .vs i => ρ.lookup i

/-- Concatenate two heterogeneous valuation environments. -/
def TyEnv.append : ∀ {Γ₁ Γ₂ : TyCtx}, TyEnv Γ₁ → TyEnv Γ₂ → TyEnv (Γ₁ ++ Γ₂)
  | [], _, .nil, ρ₂ => ρ₂
  | _ :: _, _, .cons v ρ₁, ρ₂ => .cons v (ρ₁.append ρ₂)

/-- First-order `k`-variable typing context consisting of `k` copies of `.nat`. -/
def natCtx : Nat → TyCtx
  | 0 => []
  | k + 1 => .nat :: natCtx k

/-- Convert a `Fin k` variable index to a typed variable in `natCtx k`. -/
def finToTyVar : ∀ {k : Nat}, Fin k → TyVar (natCtx k) .nat
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases .vz (fun j => .vs (finToTyVar j)) i

/-- Convert a first-order natural-number tuple `Fin k → Nat` into a `TyEnv (natCtx k)`. -/
def vecToTyEnv : ∀ {k : Nat}, (Fin k → Nat) → TyEnv (natCtx k)
  | 0, _ => .nil
  | _ + 1, xs => .cons (xs 0) (vecToTyEnv (tailEnv xs))

/-- Looking up `finToTyVar i` in `vecToTyEnv xs` recovers `xs i`. -/
@[simp] theorem lookup_vecToTyEnv : ∀ {k : Nat} (xs : Fin k → Nat) (i : Fin k),
    (vecToTyEnv xs).lookup (finToTyVar i) = xs i
  | 0, _, i => Fin.elim0 i
  | _ + 1, xs, i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact lookup_vecToTyEnv (tailEnv xs) j

/-- Proof-relevant membership index into a list (for hypothesis lookup without choice). -/
inductive MemIdx {α : Type} : α → List α → Type
  | here {x : α} {xs : List α} : MemIdx x (x :: xs)
  | there {x y : α} {xs : List α} (h : MemIdx x xs) : MemIdx x (y :: xs)

/-- Map a `MemIdx` along `List.map f`. -/
def MemIdx.map {α β : Type} (f : α → β) : ∀ {x : α} {xs : List α}, MemIdx x xs → MemIdx (f x) (xs.map f)
  | _, _, .here => .here
  | _, _, .there h => .there (h.map f)

/-- Map a `MemIdx` in a mapped list into a `TyVar` in the appended typing context. -/
def memIdxToTyVar {α : Type} (f : α → SimpleType) :
    ∀ {x : α} {xs : List α} {Γ : TyCtx}, MemIdx x xs → TyVar (xs.map f ++ Γ) (f x)
  | _, _, _, .here => .vz
  | _, _, _, .there h => .vs (memIdxToTyVar f h)

/-- Check whether two membership indices into the same list point to the same position. -/
def MemIdx.samePos {α : Type} : ∀ {x y : α} {xs : List α}, MemIdx x xs → MemIdx y xs → Bool
  | _, _, _, .here, .here => true
  | _, _, _, .there h₁, .there h₂ => h₁.samePos h₂
  | _, _, _, .here, .there _ => false
  | _, _, _, .there _, .here => false

/-- Equal-position `MemIdx` indices guarantee equal target elements. -/
theorem MemIdx.eq_of_samePos {α : Type} :
    ∀ {x y : α} {xs : List α} (h₁ : MemIdx x xs) (h₂ : MemIdx y xs),
      h₁.samePos h₂ = true → x = y
  | _, _, _, .here, .here, _ => rfl
  | _, _, _, .there h₁, .there h₂, h => MemIdx.eq_of_samePos h₁ h₂ h
  | _, _, _, .here, .there _, h => by cases h
  | _, _, _, .there _, .here, h => by cases h

/-- Reflexivity of `MemIdx.samePos`. -/
@[simp] theorem MemIdx.samePos_refl {α : Type} :
    ∀ {x : α} {xs : List α} (h : MemIdx x xs), h.samePos h = true
  | _, _, .here => rfl
  | _, _, .there h => MemIdx.samePos_refl h

/-- Context renaming mapping variables in `Γ` to variables of the same type in `Δ`. -/
abbrev TyRen (Γ Δ : TyCtx) := ∀ {σ : SimpleType}, TyVar Γ σ → TyVar Δ σ

/-- Identity context renaming. -/
def TyRen.id {Γ : TyCtx} : TyRen Γ Γ := fun v => v

/-- Composition of context renamings (`r₂ ∘ r₁`). -/
def TyRen.comp {Γ Δ Ξ : TyCtx} (r₂ : TyRen Δ Ξ) (r₁ : TyRen Γ Δ) : TyRen Γ Ξ :=
  fun v => r₂ (r₁ v)

/-- Weakening renaming shifting all variables in `Γ` under a new head variable of type `τ`. -/
def TyRen.wk {Γ : TyCtx} {τ : SimpleType} : TyRen Γ (τ :: Γ) := fun v => .vs v

/-- Lift a context renaming under one bound variable of type `α`. -/
def TyRen.lift {Γ Δ : TyCtx} {α : SimpleType} (r : TyRen Γ Δ) : TyRen (α :: Γ) (α :: Δ)
  | _, .vz => .vz
  | _, .vs v => .vs (r v)

/-- Lift a context renaming under two bound variables of types `α` and `β`. -/
def TyRen.lift2 {Γ Δ : TyCtx} {α β : SimpleType} (r : TyRen Γ Δ) :
    TyRen (α :: β :: Γ) (α :: β :: Δ) :=
  TyRen.lift (α := α) (TyRen.lift (α := β) r)

/-- Two environments with identical variable lookups are equal. -/
theorem TyEnv.ext : ∀ {Γ : TyCtx} {ρ₁ ρ₂ : TyEnv Γ},
    (∀ {σ : SimpleType} (v : TyVar Γ σ), ρ₁.lookup v = ρ₂.lookup v) → ρ₁ = ρ₂
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons a ρ₁, .cons b ρ₂, h => by
      have hab : a = b := h .vz
      subst hab
      exact congrArg (TyEnv.cons a) (TyEnv.ext fun v => h (.vs v))

/-- Insert an unused variable of type `α` directly behind the head variable `σ`. -/
def liftSecond {σ α : SimpleType} {Γ : TyCtx} : TyRen (σ :: Γ) (σ :: α :: Γ)
  | _, .vz => .vz
  | _, .vs u => .vs (.vs u)

/-- Move a variable sitting after prefix `L` (`L ++ σ :: Γ`) to the front (`σ :: (L ++ Γ)`). -/
def swapToFront : ∀ (L : TyCtx) (σ : SimpleType) (Γ : TyCtx), TyRen (L ++ σ :: Γ) (σ :: (L ++ Γ))
  | [], _, _, _, v => v
  | _ :: _, _, _, _, .vz => .vs .vz
  | _ :: L, σ, Γ, _, .vs v => liftSecond (swapToFront L σ Γ v)

/-- Inverse of `swapToFront`: insert the head variable `σ` right after prefix `L`. -/
def insertAfter : ∀ (L : TyCtx) (σ : SimpleType) (Γ : TyCtx), TyRen (σ :: (L ++ Γ)) (L ++ σ :: Γ)
  | [], _, _, _, v => v
  | _ :: L, σ, Γ, _, .vz => .vs (insertAfter L σ Γ .vz)
  | _ :: _, _, _, _, .vs .vz => .vz
  | _ :: L, σ, Γ, _, .vs (.vs v) => .vs (insertAfter L σ Γ (.vs v))

/-- Looking up `liftSecond u` ignores the inserted second environment entry. -/
@[simp] theorem lookup_liftSecond {σ α τ : SimpleType} {Γ : TyCtx}
    (x : Denote σ) (w : Denote α) (ρ : TyEnv Γ) (u : TyVar (σ :: Γ) τ) :
    (TyEnv.cons x (TyEnv.cons w ρ)).lookup (liftSecond u) = (TyEnv.cons x ρ).lookup u := by
  cases u <;> rfl

/-- Lookup along `swapToFront` moves the middle `σ` value to the head of the environment. -/
theorem lookup_swapToFront :
    ∀ {L Γ : TyCtx} {σ τ : SimpleType} (ws : TyEnv L) (x : Denote σ) (ρ : TyEnv Γ)
      (v : TyVar (L ++ σ :: Γ) τ),
      (TyEnv.cons x (ws.append ρ)).lookup (swapToFront L σ Γ v) =
        (ws.append (TyEnv.cons x ρ)).lookup v
  | [], _, _, _, .nil, _, _, _ => rfl
  | _ :: _, _, _, _, .cons _ _, _, _, .vz => rfl
  | _ :: L, Γ, σ, _, .cons w ws, x, ρ, .vs v => by
      change (TyEnv.cons x (TyEnv.cons w (ws.append ρ))).lookup
        (liftSecond (swapToFront L σ Γ v)) = (ws.append (TyEnv.cons x ρ)).lookup v
      rw [lookup_liftSecond]
      exact lookup_swapToFront ws x ρ v

/-- Lookup along `insertAfter` recovers the head `σ` value from behind prefix `L`. -/
theorem lookup_insertAfter :
    ∀ {L Γ : TyCtx} {σ τ : SimpleType} (ws : TyEnv L) (x : Denote σ) (ρ : TyEnv Γ)
      (v : TyVar (σ :: (L ++ Γ)) τ),
      (ws.append (TyEnv.cons x ρ)).lookup (insertAfter L σ Γ v) =
        (TyEnv.cons x (ws.append ρ)).lookup v
  | [], _, _, _, .nil, _, _, _ => rfl
  | _ :: _, _, _, _, .cons _ ws, x, ρ, .vz => lookup_insertAfter ws x ρ .vz
  | _ :: _, _, _, _, .cons _ _, _, _, .vs .vz => rfl
  | _ :: _, _, _, _, .cons _ ws, x, ρ, .vs (.vs v) => lookup_insertAfter ws x ρ (.vs v)

/-! ## Section 2: Cook–Urquhart Higher-Type Feasible Lambda Calculus `PV^ω` -/

/-- Intrinsically-typed terms of Cook–Urquhart's higher-type feasible lambda calculus `PV^ω`.
Extends the pure Cobham `PV₁` function algebra (`pv1`) with unit, products, higher-type
functions, higher-type conditionals (`condTy`), and base-type limited recursion on binary
notation (`lrnTerm`) with arbitrary higher-type parameters in `Γ`. -/
inductive PVOmegaTerm : TyCtx → SimpleType → Type
  | var {Γ : TyCtx} {σ : SimpleType} (v : TyVar Γ σ) : PVOmegaTerm Γ σ
  | tt {Γ : TyCtx} : PVOmegaTerm Γ .unit
  | pv1 {Γ : TyCtx} {k : Nat} (f : PV1Func false k)
      (args : Fin k → PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat
  | pair {Γ : TyCtx} {σ τ : SimpleType}
      (a : PVOmegaTerm Γ σ) (b : PVOmegaTerm Γ τ) : PVOmegaTerm Γ (.prod σ τ)
  | fst {Γ : TyCtx} {σ τ : SimpleType} (p : PVOmegaTerm Γ (.prod σ τ)) : PVOmegaTerm Γ σ
  | snd {Γ : TyCtx} {σ τ : SimpleType} (p : PVOmegaTerm Γ (.prod σ τ)) : PVOmegaTerm Γ τ
  | lam {Γ : TyCtx} {σ τ : SimpleType} (body : PVOmegaTerm (σ :: Γ) τ) :
      PVOmegaTerm Γ (.arrow σ τ)
  | app {Γ : TyCtx} {σ τ : SimpleType}
      (f : PVOmegaTerm Γ (.arrow σ τ)) (a : PVOmegaTerm Γ σ) : PVOmegaTerm Γ τ
  | condTy {Γ : TyCtx} {σ : SimpleType}
      (c : PVOmegaTerm Γ .nat) (t e : PVOmegaTerm Γ σ) : PVOmegaTerm Γ σ
  | lrnTerm {Γ : TyCtx}
      (base : PVOmegaTerm Γ .nat)
      (step0 step1 : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
      (bound : PVOmegaTerm (.nat :: Γ) .nat)
      (x : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat

/-- Transport the type index of a `PVOmegaTerm` along an equality of simple types. -/
def PVOmegaTerm.castTy {Γ : TyCtx} {σ τ : SimpleType} (h : σ = τ) (t : PVOmegaTerm Γ σ) :
    PVOmegaTerm Γ τ :=
  h ▸ t

/-- Transport the context index of a `PVOmegaTerm` along an equality of typing contexts. -/
def PVOmegaTerm.castCtx {Γ Δ : TyCtx} {σ : SimpleType} (h : Γ = Δ) (t : PVOmegaTerm Γ σ) :
    PVOmegaTerm Δ σ :=
  h ▸ t

/-- Standard denotational evaluation of `PV^ω` terms into `Denote σ`. -/
def evalPVOmega : ∀ {Γ : TyCtx} {σ : SimpleType}, TyEnv Γ → PVOmegaTerm Γ σ → Denote σ
  | _, _, ρ, .var v => ρ.lookup v
  | _, _, _, .tt => PUnit.unit
  | _, _, ρ, .pv1 f args => evalPV1Pure f (fun j => evalPVOmega ρ (args j))
  | _, _, ρ, .pair a b => (evalPVOmega ρ a, evalPVOmega ρ b)
  | _, _, ρ, .fst p => (evalPVOmega ρ p).1
  | _, _, ρ, .snd p => (evalPVOmega ρ p).2
  | _, _, ρ, .lam body => fun x => evalPVOmega (.cons x ρ) body
  | _, _, ρ, .app f a => (evalPVOmega ρ f) (evalPVOmega ρ a)
  | _, σ, ρ, .condTy c t e => condVal σ (evalPVOmega ρ c) (evalPVOmega ρ t) (evalPVOmega ρ e)
  | _, _, ρ, .lrnTerm base step0 step1 bound x =>
      evalLRN
        (evalPVOmega ρ base)
        (fun cur prev => evalPVOmega (.cons cur (.cons prev ρ)) step0)
        (fun cur prev => evalPVOmega (.cons cur (.cons prev ρ)) step1)
        (fun cur => evalPVOmega (.cons cur ρ) bound)
        (evalPVOmega ρ x)

/-- Rename free variables in a `PV^ω` term along `r : TyRen Γ Δ`. -/
def PVOmegaTerm.rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ {σ : SimpleType}, PVOmegaTerm Γ σ → PVOmegaTerm Δ σ
  | _, .var v => .var (r v)
  | _, .tt => .tt
  | _, .pv1 f args => .pv1 f (fun j => (args j).rename r)
  | _, .pair a b => .pair (a.rename r) (b.rename r)
  | _, .fst p => .fst (p.rename r)
  | _, .snd p => .snd (p.rename r)
  | _, .lam body => .lam (body.rename (TyRen.lift r))
  | _, .app f a => .app (f.rename r) (a.rename r)
  | _, .condTy c t e => .condTy (c.rename r) (t.rename r) (e.rename r)
  | _, .lrnTerm base s0 s1 bd x =>
      .lrnTerm (base.rename r) (s0.rename (TyRen.lift2 r)) (s1.rename (TyRen.lift2 r))
        (bd.rename (TyRen.lift r)) (x.rename r)

/-- Weaken a `PV^ω` term by prepending one unused variable of type `τ` to the context. -/
def PVOmegaTerm.weaken {Γ : TyCtx} {σ τ : SimpleType} (t : PVOmegaTerm Γ σ) :
    PVOmegaTerm (τ :: Γ) σ :=
  t.rename TyRen.wk

/-- Simultaneous typed substitution mapping variables in `Γ` to `PV^ω` terms in `Δ`. -/
abbrev TySubst (Γ Δ : TyCtx) := ∀ {σ : SimpleType}, TyVar Γ σ → PVOmegaTerm Δ σ

/-- Identity typed substitution. -/
def TySubst.id {Γ : TyCtx} : TySubst Γ Γ := fun v => .var v

/-- Lift a typed substitution under one bound variable of type `α`. -/
def TySubst.lift {Γ Δ : TyCtx} {α : SimpleType} (θ : TySubst Γ Δ) : TySubst (α :: Γ) (α :: Δ)
  | _, .vz => .var .vz
  | _, .vs v => (θ v).weaken

/-- Lift a typed substitution under two bound variables of types `α` and `β`. -/
def TySubst.lift2 {Γ Δ : TyCtx} {α β : SimpleType} (θ : TySubst Γ Δ) :
    TySubst (α :: β :: Γ) (α :: β :: Δ) :=
  TySubst.lift (α := α) (TySubst.lift (α := β) θ)

/-- Single-variable substitution replacing variable `0` by `s` and shifting remaining variables. -/
def TySubst.one {Γ : TyCtx} {α : SimpleType} (s : PVOmegaTerm Γ α) : TySubst (α :: Γ) Γ
  | _, .vz => s
  | _, .vs v => .var v

/-- Two-variable substitution replacing variables `0` and `1` by `s₀` and `s₁`. -/
def TySubst.two {Γ : TyCtx} {α β : SimpleType}
    (s₀ : PVOmegaTerm Γ α) (s₁ : PVOmegaTerm Γ β) : TySubst (α :: β :: Γ) Γ
  | _, .vz => s₀
  | _, .vs .vz => s₁
  | _, .vs (.vs v) => .var v

/-- Apply a simultaneous typed substitution `θ` to a `PV^ω` term. -/
def PVOmegaTerm.subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ {σ : SimpleType}, PVOmegaTerm Γ σ → PVOmegaTerm Δ σ
  | _, .var v => θ v
  | _, .tt => .tt
  | _, .pv1 f args => .pv1 f (fun j => (args j).subst θ)
  | _, .pair a b => .pair (a.subst θ) (b.subst θ)
  | _, .fst p => .fst (p.subst θ)
  | _, .snd p => .snd (p.subst θ)
  | _, .lam body => .lam (body.subst (TySubst.lift θ))
  | _, .app f a => .app (f.subst θ) (a.subst θ)
  | _, .condTy c t e => .condTy (c.subst θ) (t.subst θ) (e.subst θ)
  | _, .lrnTerm base s0 s1 bd x =>
      .lrnTerm (base.subst θ) (s0.subst (TySubst.lift2 θ)) (s1.subst (TySubst.lift2 θ))
        (bd.subst (TySubst.lift θ)) (x.subst θ)

/-- Single-variable substitution `t[0 := s]` on a `PV^ω` term. -/
def PVOmegaTerm.substOne {Γ : TyCtx} {α σ : SimpleType}
    (t : PVOmegaTerm (α :: Γ) σ) (s : PVOmegaTerm Γ α) : PVOmegaTerm Γ σ :=
  t.subst (TySubst.one s)

/-- Pull back a `TyEnv Δ` along a renaming `r : TyRen Γ Δ`. -/
def TyEnv.pullback : ∀ {Γ Δ : TyCtx}, TyRen Γ Δ → TyEnv Δ → TyEnv Γ
  | [], _, _, _ => .nil
  | _ :: _, _, r, ρ => .cons (ρ.lookup (r .vz)) (ρ.pullback (fun v => r (.vs v)))

/-- Looking up a variable in `ρ.pullback r` equals looking up `r v` in `ρ`. -/
@[simp] theorem lookup_pullback :
    ∀ {Γ Δ : TyCtx} {σ : SimpleType} (r : TyRen Γ Δ) (ρ : TyEnv Δ) (v : TyVar Γ σ),
      (ρ.pullback r).lookup v = ρ.lookup (r v)
  | _ :: _, _, _, _, _, .vz => rfl
  | _ :: _, _, _, r, ρ, .vs v => lookup_pullback (fun w => r (.vs w)) ρ v

/-- Pullback of a lifted renaming under `.cons x ρ` equals `.cons x (ρ.pullback r)`. -/
theorem pullback_lift {Γ Δ : TyCtx} {α : SimpleType} (r : TyRen Γ Δ) (ρ : TyEnv Δ) (x : Denote α) :
    (TyEnv.cons x ρ).pullback (TyRen.lift r) = TyEnv.cons x (ρ.pullback r) :=
  TyEnv.ext fun v => by cases v <;> simp [TyRen.lift, TyEnv.lookup]

/-- Pullback of `TyRen.wk` under `.cons x ρ` recovers `ρ`. -/
theorem pullback_wk {Γ : TyCtx} {τ : SimpleType} (x : Denote τ) (ρ : TyEnv Γ) :
    (TyEnv.cons x ρ).pullback TyRen.wk = ρ :=
  TyEnv.ext fun v => by simp [TyRen.wk, TyEnv.lookup]

/-- Pullback of `TyRen.id` is the identity on environments. -/
theorem pullback_id {Γ : TyCtx} (ρ : TyEnv Γ) : ρ.pullback TyRen.id = ρ :=
  TyEnv.ext fun v => by simp [TyRen.id]

/-- Evaluating a renamed `PV^ω` term equals evaluating in the pulled-back environment. -/
theorem evalPVOmega_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ),
      evalPVOmega ρ (t.rename r) = evalPVOmega (ρ.pullback r) t
  | _, .var v => (lookup_pullback r ρ v).symm
  | _, .tt => rfl
  | _, .pv1 f args => by
      simp only [PVOmegaTerm.rename, evalPVOmega]
      exact congrArg (evalPV1Pure f) (funext fun j => evalPVOmega_rename r ρ (args j))
  | _, .pair a b => Prod.ext (evalPVOmega_rename r ρ a) (evalPVOmega_rename r ρ b)
  | _, .fst p => congrArg Prod.fst (evalPVOmega_rename r ρ p)
  | _, .snd p => congrArg Prod.snd (evalPVOmega_rename r ρ p)
  | _, .lam body => funext fun x => by
      simp only [PVOmegaTerm.rename, evalPVOmega]
      rw [evalPVOmega_rename (TyRen.lift r) (.cons x ρ) body, pullback_lift]
  | _, .app f a => by
      simp only [PVOmegaTerm.rename, evalPVOmega]
      rw [evalPVOmega_rename r ρ f, evalPVOmega_rename r ρ a]
  | _, .condTy c t e => by
      simp only [PVOmegaTerm.rename, evalPVOmega]
      rw [evalPVOmega_rename r ρ c, evalPVOmega_rename r ρ t, evalPVOmega_rename r ρ e]
  | _, .lrnTerm base s0 s1 bd x => by
      simp only [PVOmegaTerm.rename, evalPVOmega]
      congr 1
      · exact evalPVOmega_rename r ρ base
      · funext cur prev
        rw [evalPVOmega_rename (TyRen.lift2 r) (.cons cur (.cons prev ρ)) s0]
        dsimp only [TyRen.lift2]
        rw [pullback_lift, pullback_lift]
      · funext cur prev
        rw [evalPVOmega_rename (TyRen.lift2 r) (.cons cur (.cons prev ρ)) s1]
        dsimp only [TyRen.lift2]
        rw [pullback_lift, pullback_lift]
      · funext cur
        rw [evalPVOmega_rename (TyRen.lift r) (.cons cur ρ) bd, pullback_lift]
      · exact evalPVOmega_rename r ρ x

/-- Weakening a `PV^ω` term ignores the newly prepended environment entry. -/
@[simp] theorem evalPVOmega_weaken {Γ : TyCtx} {σ τ : SimpleType}
    (x : Denote τ) (ρ : TyEnv Γ) (t : PVOmegaTerm Γ σ) :
    evalPVOmega (.cons x ρ) t.weaken = evalPVOmega ρ t := by
  rw [PVOmegaTerm.weaken, evalPVOmega_rename, pullback_wk]

/-- Evaluate a simultaneous substitution `θ : TySubst Γ Δ` into a `TyEnv Γ`. -/
def evalSubst : ∀ {Γ Δ : TyCtx}, TySubst Γ Δ → TyEnv Δ → TyEnv Γ
  | [], _, _, _ => .nil
  | _ :: _, _, θ, ρ => .cons (evalPVOmega ρ (θ .vz)) (evalSubst (fun v => θ (.vs v)) ρ)

/-- Looking up `v` in `evalSubst θ ρ` equals evaluating `θ v` in `ρ`. -/
@[simp] theorem lookup_evalSubst :
    ∀ {Γ Δ : TyCtx} {σ : SimpleType} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) (v : TyVar Γ σ),
      (evalSubst θ ρ).lookup v = evalPVOmega ρ (θ v)
  | _ :: _, _, _, _, _, .vz => rfl
  | _ :: _, _, _, θ, ρ, .vs v => lookup_evalSubst (fun w => θ (.vs w)) ρ v

/-- Evaluating a lifted substitution under `.cons x ρ` prepends `x` to `evalSubst θ ρ`. -/
theorem evalSubst_lift {Γ Δ : TyCtx} {α : SimpleType} (θ : TySubst Γ Δ) (ρ : TyEnv Δ)
    (x : Denote α) :
    evalSubst (TySubst.lift θ) (.cons x ρ) = .cons x (evalSubst θ ρ) :=
  TyEnv.ext fun v => by cases v <;> simp [TySubst.lift, evalPVOmega, TyEnv.lookup]

/-- Evaluating `TySubst.id` recovers the environment `ρ`. -/
theorem evalSubst_id {Γ : TyCtx} (ρ : TyEnv Γ) : evalSubst TySubst.id ρ = ρ :=
  TyEnv.ext fun v => by simp [TySubst.id, evalPVOmega]

/-- Evaluating a substituted `PV^ω` term equals evaluating in `evalSubst θ ρ`. -/
theorem evalPVOmega_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ),
      evalPVOmega ρ (t.subst θ) = evalPVOmega (evalSubst θ ρ) t
  | _, .var v => (lookup_evalSubst θ ρ v).symm
  | _, .tt => rfl
  | _, .pv1 f args => by
      simp only [PVOmegaTerm.subst, evalPVOmega]
      exact congrArg (evalPV1Pure f) (funext fun j => evalPVOmega_subst θ ρ (args j))
  | _, .pair a b => Prod.ext (evalPVOmega_subst θ ρ a) (evalPVOmega_subst θ ρ b)
  | _, .fst p => congrArg Prod.fst (evalPVOmega_subst θ ρ p)
  | _, .snd p => congrArg Prod.snd (evalPVOmega_subst θ ρ p)
  | _, .lam body => funext fun x => by
      simp only [PVOmegaTerm.subst, evalPVOmega]
      rw [evalPVOmega_subst (TySubst.lift θ) (.cons x ρ) body, evalSubst_lift]
  | _, .app f a => by
      simp only [PVOmegaTerm.subst, evalPVOmega]
      rw [evalPVOmega_subst θ ρ f, evalPVOmega_subst θ ρ a]
  | _, .condTy c t e => by
      simp only [PVOmegaTerm.subst, evalPVOmega]
      rw [evalPVOmega_subst θ ρ c, evalPVOmega_subst θ ρ t, evalPVOmega_subst θ ρ e]
  | _, .lrnTerm base s0 s1 bd x => by
      simp only [PVOmegaTerm.subst, evalPVOmega]
      congr 1
      · exact evalPVOmega_subst θ ρ base
      · funext cur prev
        rw [evalPVOmega_subst (TySubst.lift2 θ) (.cons cur (.cons prev ρ)) s0]
        dsimp only [TySubst.lift2]
        rw [evalSubst_lift, evalSubst_lift]
      · funext cur prev
        rw [evalPVOmega_subst (TySubst.lift2 θ) (.cons cur (.cons prev ρ)) s1]
        dsimp only [TySubst.lift2]
        rw [evalSubst_lift, evalSubst_lift]
      · funext cur
        rw [evalPVOmega_subst (TySubst.lift θ) (.cons cur ρ) bd, evalSubst_lift]
      · exact evalPVOmega_subst θ ρ x

/-- Evaluating `evalSubst (TySubst.one s) ρ` prepends `evalPVOmega ρ s` to `ρ`. -/
theorem evalSubst_one {Γ : TyCtx} {α : SimpleType} (s : PVOmegaTerm Γ α) (ρ : TyEnv Γ) :
    evalSubst (TySubst.one s) ρ = .cons (evalPVOmega ρ s) ρ := by
  simp only [evalSubst, TySubst.one]
  exact congrArg (TyEnv.cons _) (evalSubst_id ρ)

/-- Evaluating `evalSubst (TySubst.two s₀ s₁) ρ` prepends both evaluated terms to `ρ`. -/
theorem evalSubst_two {Γ : TyCtx} {α β : SimpleType}
    (s₀ : PVOmegaTerm Γ α) (s₁ : PVOmegaTerm Γ β) (ρ : TyEnv Γ) :
    evalSubst (TySubst.two s₀ s₁) ρ = .cons (evalPVOmega ρ s₀) (.cons (evalPVOmega ρ s₁) ρ) := by
  simp only [evalSubst, TySubst.two]
  exact congrArg (TyEnv.cons _) (congrArg (TyEnv.cons _) (evalSubst_id ρ))

/-- Evaluating single-variable substitution `t.substOne s`. -/
@[simp] theorem evalPVOmega_substOne {Γ : TyCtx} {α σ : SimpleType}
    (ρ : TyEnv Γ) (t : PVOmegaTerm (α :: Γ) σ) (s : PVOmegaTerm Γ α) :
    evalPVOmega ρ (t.substOne s) = evalPVOmega (.cons (evalPVOmega ρ s) ρ) t := by
  rw [PVOmegaTerm.substOne, evalPVOmega_subst, evalSubst_one]

/-- Evaluating `swapToFront`-renamed terms moves the middle value to the head. -/
theorem evalPVOmega_swapToFront {L Γ : TyCtx} {σ τ : SimpleType}
    (ws : TyEnv L) (x : Denote σ) (ρ : TyEnv Γ) (t : PVOmegaTerm (L ++ σ :: Γ) τ) :
    evalPVOmega (.cons x (ws.append ρ)) (t.rename (swapToFront L σ Γ)) =
      evalPVOmega (ws.append (.cons x ρ)) t := by
  rw [evalPVOmega_rename]
  congr 1
  exact TyEnv.ext fun v => by rw [lookup_pullback, lookup_swapToFront]

/-- Evaluating `insertAfter`-renamed terms moves the head value behind prefix `L`. -/
theorem evalPVOmega_insertAfter {L Γ : TyCtx} {σ τ : SimpleType}
    (ws : TyEnv L) (x : Denote σ) (ρ : TyEnv Γ) (t : PVOmegaTerm (σ :: (L ++ Γ)) τ) :
    evalPVOmega (ws.append (.cons x ρ)) (t.rename (insertAfter L σ Γ)) =
      evalPVOmega (.cons x (ws.append ρ)) t := by
  rw [evalPVOmega_rename]
  congr 1
  exact TyEnv.ext fun v => by rw [lookup_pullback, lookup_insertAfter]

/-! ### Base `PV₁` Term Combinators & Embedding inside `PV^ω` -/

/-- Constant `0` in `PV^ω`. -/
def zeroT {Γ : TyCtx} : PVOmegaTerm Γ .nat := .pv1 (.zero 0) Fin.elim0

/-- Constant `1` in `PV^ω`. -/
def oneT {Γ : TyCtx} : PVOmegaTerm Γ .nat := .pv1 (oneFunc 0) Fin.elim0

/-- Append `0` bit (`x ↦ 2 * x`) in `PV^ω`. -/
def s0T {Γ : TyCtx} (t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := .pv1 .s0 (vec1 t)

/-- Append `1` bit (`x ↦ 2 * x + 1`) in `PV^ω`. -/
def s1T {Γ : TyCtx} (t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := .pv1 .s1 (vec1 t)

/-- Binary halving (`x ↦ x / 2`) in `PV^ω`. -/
def halfT {Γ : TyCtx} (t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := .pv1 .half (vec1 t)

/-- Cobham smash (`(x, y) ↦ 2 ^ (|x| · |y|)`) in `PV^ω`. -/
def smashT {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := .pv1 .smash (vec2 s t)

/-- Base-type conditional (`c = 0 → e`, `c ≠ 0 → t`) in `PV^ω`. -/
def condT {Γ : TyCtx} (c t e : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat :=
  .pv1 .cond (vec3 c t e)

/-- Decidable `0 / 1` equality indicator in `PV^ω`. -/
def eqBT {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := .pv1 .eqB (vec2 s t)

/-- Decidable `0 / 1` inequality indicator (`s ≤ t`) in `PV^ω`. -/
def leBT {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := .pv1 .leB (vec2 s t)

/-- Boolean conjunction on `0 / 1` indicators in `PV^ω`. -/
def andBT {Γ : TyCtx} (a b : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := condT a b zeroT

/-- Boolean implication on `0 / 1` indicators in `PV^ω`. -/
def implBT {Γ : TyCtx} (a b : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := condT a b oneT

/-- Boolean negation on `0 / 1` indicators in `PV^ω`. -/
def notBT {Γ : TyCtx} (a : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := condT a zeroT oneT

/-- Minimum of two base-type terms in `PV^ω`. -/
def minT {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat := condT (leBT s t) s t

/-- Canonical default closed term of every finite simple type `σ`. -/
def defaultTerm {Γ : TyCtx} : (σ : SimpleType) → PVOmegaTerm Γ σ
  | .unit => .tt
  | .nat => zeroT
  | .prod σ τ => .pair (defaultTerm σ) (defaultTerm τ)
  | .arrow _ τ => .lam (defaultTerm τ)

/-- `zeroT` evaluates to `0`. -/
@[simp] theorem evalPVOmega_zeroT {Γ : TyCtx} (ρ : TyEnv Γ) :
    evalPVOmega ρ (zeroT (Γ := Γ)) = 0 := rfl

/-- `oneT` evaluates to `1`. -/
@[simp] theorem evalPVOmega_oneT {Γ : TyCtx} (ρ : TyEnv Γ) :
    evalPVOmega ρ (oneT (Γ := Γ)) = 1 := rfl

/-- `s0T` evaluates to `2 * eval t`. -/
@[simp] theorem evalPVOmega_s0T {Γ : TyCtx} (ρ : TyEnv Γ) (t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (s0T t) = 2 * evalPVOmega ρ t := rfl

/-- `s1T` evaluates to `2 * eval t + 1`. -/
@[simp] theorem evalPVOmega_s1T {Γ : TyCtx} (ρ : TyEnv Γ) (t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (s1T t) = 2 * evalPVOmega ρ t + 1 := rfl

/-- `halfT` evaluates to `eval t / 2`. -/
@[simp] theorem evalPVOmega_halfT {Γ : TyCtx} (ρ : TyEnv Γ) (t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (halfT t) = evalPVOmega ρ t / 2 := rfl

/-- `smashT` evaluates to `smash (eval s) (eval t)`. -/
@[simp] theorem evalPVOmega_smashT {Γ : TyCtx} (ρ : TyEnv Γ) (s t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (smashT s t) = smash (evalPVOmega ρ s) (evalPVOmega ρ t) := by
  simp only [smashT, evalPVOmega, evalPV1Pure, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]

/-- `condT` evaluates to `if eval c = 0 then eval e else eval t`. -/
@[simp] theorem evalPVOmega_condT {Γ : TyCtx} (ρ : TyEnv Γ) (c t e : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (condT c t e) = if evalPVOmega ρ c = 0 then evalPVOmega ρ e else evalPVOmega ρ t := by
  simp only [condT, evalPVOmega, evalPV1Pure, evalPV1, vec3, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]

/-- `eqBT` evaluates to `if eval s = eval t then 1 else 0`. -/
@[simp] theorem evalPVOmega_eqBT {Γ : TyCtx} (ρ : TyEnv Γ) (s t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (eqBT s t) = if evalPVOmega ρ s = evalPVOmega ρ t then 1 else 0 := by
  simp only [eqBT, evalPVOmega, evalPV1Pure, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]

/-- `leBT` evaluates to `if eval s ≤ eval t then 1 else 0`. -/
@[simp] theorem evalPVOmega_leBT {Γ : TyCtx} (ρ : TyEnv Γ) (s t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (leBT s t) = if evalPVOmega ρ s ≤ evalPVOmega ρ t then 1 else 0 := by
  simp only [leBT, evalPVOmega, evalPV1Pure, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]

/-- `andBT` evaluates to `if eval a = 0 then 0 else eval b`. -/
@[simp] theorem evalPVOmega_andBT {Γ : TyCtx} (ρ : TyEnv Γ) (a b : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (andBT a b) = if evalPVOmega ρ a = 0 then 0 else evalPVOmega ρ b := by
  simp only [andBT, evalPVOmega_condT, evalPVOmega_zeroT]

/-- `implBT` evaluates to `if eval a = 0 then 1 else eval b`. -/
@[simp] theorem evalPVOmega_implBT {Γ : TyCtx} (ρ : TyEnv Γ) (a b : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (implBT a b) = if evalPVOmega ρ a = 0 then 1 else evalPVOmega ρ b := by
  simp only [implBT, evalPVOmega_condT, evalPVOmega_oneT]

/-- `notBT` evaluates to `if eval a = 0 then 1 else 0`. -/
@[simp] theorem evalPVOmega_notBT {Γ : TyCtx} (ρ : TyEnv Γ) (a : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (notBT a) = if evalPVOmega ρ a = 0 then 1 else 0 := by
  simp only [notBT, evalPVOmega_condT, evalPVOmega_zeroT, evalPVOmega_oneT]

/-- `minT` evaluates to `Nat.min (eval s) (eval t)`. -/
@[simp] theorem evalPVOmega_minT {Γ : TyCtx} (ρ : TyEnv Γ) (s t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (minT s t) = Nat.min (evalPVOmega ρ s) (evalPVOmega ρ t) := by
  simp only [minT, evalPVOmega_condT, evalPVOmega_leBT]
  by_cases h : evalPVOmega ρ s ≤ evalPVOmega ρ t
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]; exact (Nat.min_eq_left h).symm
  · simp only [h, ↓reduceIte]; exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

/-- `defaultTerm σ` evaluates to `defaultVal σ`. -/
@[simp] theorem evalPVOmega_defaultTerm : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) (σ : SimpleType),
    evalPVOmega ρ (defaultTerm (Γ := Γ) σ) = defaultVal σ
  | _, _, .unit => rfl
  | _, _, .nat => rfl
  | _, ρ, .prod σ τ => Prod.ext (evalPVOmega_defaultTerm ρ σ) (evalPVOmega_defaultTerm ρ τ)
  | _, ρ, .arrow _ τ => funext fun x => evalPVOmega_defaultTerm (.cons x ρ) τ

/-- Faithfully embed a pure first-order `PV₁` term into `PV^ω`. -/
def pv1TermToPVOmega {ctx : Nat} : PV1Term false ctx → PVOmegaTerm (natCtx ctx) .nat
  | .var i => .var (finToTyVar i)
  | .app f args => .pv1 f (fun j => pv1TermToPVOmega (args j))

/-- Embedding a `PV1Term false ctx` into `PV^ω` preserves evaluation identically. -/
theorem evalPVOmega_pv1TermToPVOmega {ctx : Nat} (xs : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx,
      evalPVOmega (vecToTyEnv xs) (pv1TermToPVOmega t) = evalTermPure xs t
  | .var i => lookup_vecToTyEnv xs i
  | .app f args => by
      simp only [pv1TermToPVOmega, evalPVOmega, evalTermPure, evalTerm, evalPV1Pure]
      exact congrArg (evalPV1 defaultOracleFamily f)
        (funext fun j => evalPVOmega_pv1TermToPVOmega xs (args j))

/-- Embed a pure `PV1Func false k` directly as a `PV^ω` term in context `natCtx k`. -/
def pv1FuncToPVOmega {k : Nat} (f : PV1Func false k) : PVOmegaTerm (natCtx k) .nat :=
  .pv1 f (fun j => .var (finToTyVar j))

/-- `pv1FuncToPVOmega f` evaluates identically to `evalPV1Pure f`. -/
@[simp] theorem evalPVOmega_pv1FuncToPVOmega {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPVOmega (vecToTyEnv xs) (pv1FuncToPVOmega f) = evalPV1Pure f xs := by
  simp only [pv1FuncToPVOmega, evalPVOmega]
  exact congrArg (evalPV1Pure f) (funext fun j => lookup_vecToTyEnv xs j)

/-- Embed a pure `PV1QFFormula false ctx` as its `0 / 1` indicator term in `PV^ω`. -/
def pv1QFToPVOmegaTerm {ctx : Nat} (q : PV1QFFormula false ctx) : PVOmegaTerm (natCtx ctx) .nat :=
  pv1FuncToPVOmega q.toFunc

/-- `pv1QFToPVOmegaTerm q` evaluates to `1` iff `evalQFPure xs q = true`, and `0` otherwise. -/
@[simp] theorem evalPVOmega_pv1QFToPVOmegaTerm {ctx : Nat} (q : PV1QFFormula false ctx)
    (xs : Fin ctx → Nat) :
    evalPVOmega (vecToTyEnv xs) (pv1QFToPVOmegaTerm q) = if evalQFPure xs q then 1 else 0 := by
  rw [pv1QFToPVOmegaTerm, evalPVOmega_pv1FuncToPVOmega, evalPV1Pure, evalPV1_qfToFunc]
  rfl

/-! ## Section 3: Kripke Normalization-by-Evaluation & First-Order `PV₁` / `BMPolyTimeFn` Extraction -/

/-- Kripke-monotone symbolic `PV₁`-term denotation of a finite simple type `σ` at `ctx` base
variables. Base-type values are genuine syntactic `PV1Term false ctx` terms; arrow values are
Kripke-monotone transformations stable under `PV₁` term substitution. -/
@[reducible] def SymDenote (ctx : Nat) : SimpleType → Type
  | .unit => PUnit
  | .nat => PV1Term false ctx
  | .prod σ τ => SymDenote ctx σ × SymDenote ctx τ
  | .arrow σ τ =>
      ∀ {ctx' : Nat}, (Fin ctx → PV1Term false ctx') → SymDenote ctx' σ → SymDenote ctx' τ

/-- Push a symbolic denotation forward along a `PV₁` term substitution `θ`. -/
def symSubst {ctx₁ ctx₂ : Nat} (θ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ {σ : SimpleType}, SymDenote ctx₁ σ → SymDenote ctx₂ σ
  | .unit, _ => PUnit.unit
  | .nat, t => t.subst θ
  | .prod _ _, (a, b) => (symSubst θ a, symSubst θ b)
  | .arrow _ _, f => fun θ' x => f (fun i => (θ i).subst θ') x

/-- Symbolic pointwise higher-type conditional on `SymDenote ctx σ`. -/
def symCond {ctx : Nat} :
    (σ : SimpleType) → PV1Term false ctx → SymDenote ctx σ → SymDenote ctx σ → SymDenote ctx σ
  | .unit, _, _, _ => PUnit.unit
  | .nat, c, t, e => .app .cond (vec3 c t e)
  | .prod σ τ, c, t, e => (symCond σ c t.1 e.1, symCond τ c t.2 e.2)
  | .arrow _ τ, c, f, g => fun θ x => symCond τ (c.subst θ) (f θ x) (g θ x)

/-- Symbolic environment assigning a `SymDenote ctx σ` value to every variable in `Γ`. -/
inductive SymEnv (ctx : Nat) : TyCtx → Type
  | nil : SymEnv ctx []
  | cons {Γ : TyCtx} {σ : SimpleType} (s : SymDenote ctx σ) (E : SymEnv ctx Γ) :
      SymEnv ctx (σ :: Γ)

/-- Look up a typed variable in a symbolic environment `SymEnv ctx Γ`. -/
def SymEnv.lookup {ctx : Nat} : ∀ {Γ : TyCtx} {σ : SimpleType},
    SymEnv ctx Γ → TyVar Γ σ → SymDenote ctx σ
  | _ :: _, _, .cons s _, .vz => s
  | _ :: _, _, .cons _ E, .vs v => E.lookup v

/-- Push an entire symbolic environment forward along a `PV₁` term substitution `θ`. -/
def SymEnv.subst {ctx₁ ctx₂ : Nat} (θ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ {Γ : TyCtx}, SymEnv ctx₁ Γ → SymEnv ctx₂ Γ
  | [], .nil => .nil
  | _ :: _, .cons s E => .cons (symSubst θ s) (E.subst θ)

/-- Symbolic evaluation of any `PV^ω` term into `SymDenote ctx σ` (Kripke NbE). -/
def symEval : ∀ {ctx : Nat} {Γ : TyCtx} {σ : SimpleType},
    PVOmegaTerm Γ σ → SymEnv ctx Γ → SymDenote ctx σ
  | _, _, _, .var v, E => E.lookup v
  | _, _, _, .tt, _ => PUnit.unit
  | _, _, _, .pv1 f args, E => .app f (fun j => symEval (args j) E)
  | _, _, _, .pair a b, E => (symEval a E, symEval b E)
  | _, _, _, .fst p, E => (symEval p E).1
  | _, _, _, .snd p, E => (symEval p E).2
  | _, _, _, .lam body, E => fun θ x => symEval body (.cons x (E.subst θ))
  | _, _, _, .app f a, E => (symEval f E) PV1Term.var (symEval a E)
  | _, _, σ, .condTy c t e, E => symCond σ (symEval c E) (symEval t E) (symEval e E)
  | ctx, _, _, .lrnTerm base s0 s1 bd x, E =>
      let bT : PV1Term false ctx := symEval base E
      let E1 := E.subst (fun i : Fin ctx => PV1Term.var i.succ)
      let E2 := E.subst (fun i : Fin ctx => PV1Term.var i.succ.succ)
      let s0T : PV1Term false (ctx + 2) := symEval s0 (.cons (.var 0) (.cons (.var 1) E2))
      let s1T : PV1Term false (ctx + 2) := symEval s1 (.cons (.var 0) (.cons (.var 1) E2))
      let bdT : PV1Term false (ctx + 1) := symEval bd (.cons (.var 0) E1)
      let xT : PV1Term false ctx := symEval x E
      .app (.lrn bT.toFunc s0T.toFunc s1T.toFunc bdT.toFunc) (Fin.cases xT PV1Term.var)

/-- Kripke logical relation linking symbolic `PV₁`-term denotations `SymDenote ctx σ` with
standard set-theoretic values `Denote σ` under a valuation `ρ : Fin ctx → Nat`. -/
def SymRel {ctx : Nat} (ρ : Fin ctx → Nat) :
    (σ : SimpleType) → SymDenote ctx σ → Denote σ → Prop
  | .unit, _, _ => True
  | .nat, t, n => evalTermPure ρ t = n
  | .prod σ τ, s, v => SymRel ρ σ s.1 v.1 ∧ SymRel ρ τ s.2 v.2
  | .arrow σ τ, f, g =>
      ∀ {ctx' : Nat} (θ : Fin ctx → PV1Term false ctx') (ρ' : Fin ctx' → Nat),
        (∀ i : Fin ctx, evalTermPure ρ' (θ i) = ρ i) →
        ∀ {s : SymDenote ctx' σ} {v : Denote σ},
          SymRel ρ' σ s v → SymRel ρ' τ (f θ s) (g v)

/-- Pointwise lifting of `SymRel` to symbolic and standard typing environments. -/
inductive EnvSymRel {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ {Γ : TyCtx}, SymEnv ctx Γ → TyEnv Γ → Prop
  | nil : EnvSymRel ρ .nil .nil
  | cons {Γ : TyCtx} {σ : SimpleType} {s : SymDenote ctx σ} {v : Denote σ}
      {E : SymEnv ctx Γ} {ρv : TyEnv Γ} :
      SymRel ρ σ s v → EnvSymRel ρ E ρv → EnvSymRel ρ (.cons s E) (.cons v ρv)

/-- Looking up a variable in related environments produces related values. -/
theorem symRel_lookup {ctx : Nat} {ρ : Fin ctx → Nat} :
    ∀ {Γ : TyCtx} {σ : SimpleType} {E : SymEnv ctx Γ} {ρv : TyEnv Γ},
      EnvSymRel ρ E ρv → (v : TyVar Γ σ) → SymRel ρ σ (E.lookup v) (ρv.lookup v)
  | _ :: _, _, _, _, .cons hs _, .vz => hs
  | _ :: _, _, _, _, .cons _ hE, .vs i => symRel_lookup hE i

/-- Kripke monotonicity of `SymRel` under `PV₁` term substitution `symSubst`. -/
theorem symRel_subst {ctx₁ ctx₂ : Nat} (θ : Fin ctx₁ → PV1Term false ctx₂)
    {ρ₁ : Fin ctx₁ → Nat} {ρ₂ : Fin ctx₂ → Nat}
    (hθ : ∀ i : Fin ctx₁, evalTermPure ρ₂ (θ i) = ρ₁ i) :
    ∀ {σ : SimpleType} {s : SymDenote ctx₁ σ} {v : Denote σ},
      SymRel ρ₁ σ s v → SymRel ρ₂ σ (symSubst θ s) v
  | .unit, _, _, _ => trivial
  | .nat, t, n, h => by
      simp only [SymRel, symSubst, evalTermPure] at h ⊢
      rw [evalTerm_subst]
      have henv : (fun i => evalTerm defaultOracleFamily ρ₂ (θ i)) = ρ₁ := funext hθ
      rw [henv]
      exact h
  | .prod _ _, _, _, ⟨h1, h2⟩ => ⟨symRel_subst θ hθ h1, symRel_subst θ hθ h2⟩
  | .arrow _ _, f, g, h => fun θ' ρ₃ hθ' {_ _} hs => by
      apply h (fun i => (θ i).subst θ') ρ₃ _ hs
      intro i
      simp only [evalTermPure]
      rw [evalTerm_subst]
      have henv : (fun j => evalTerm defaultOracleFamily ρ₃ (θ' j)) = ρ₂ := funext hθ'
      rw [henv]
      exact hθ i

/-- Kripke monotonicity of `EnvSymRel` under `SymEnv.subst`. -/
theorem envSymRel_subst {ctx₁ ctx₂ : Nat} (θ : Fin ctx₁ → PV1Term false ctx₂)
    {ρ₁ : Fin ctx₁ → Nat} {ρ₂ : Fin ctx₂ → Nat}
    (hθ : ∀ i : Fin ctx₁, evalTermPure ρ₂ (θ i) = ρ₁ i) :
    ∀ {Γ : TyCtx} {E : SymEnv ctx₁ Γ} {ρv : TyEnv Γ},
      EnvSymRel ρ₁ E ρv → EnvSymRel ρ₂ (E.subst θ) ρv
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons hs hE => .cons (symRel_subst θ hθ hs) (envSymRel_subst θ hθ hE)

/-- `symCond` preserves `SymRel` with respect to `condVal` at every finite simple type. -/
theorem symRel_symCond {ctx : Nat} {ρ : Fin ctx → Nat} :
    ∀ (σ : SimpleType) {cT : PV1Term false ctx} {c : Nat}
      {s₁ s₂ : SymDenote ctx σ} {v₁ v₂ : Denote σ},
      evalTermPure ρ cT = c →
      SymRel ρ σ s₁ v₁ → SymRel ρ σ s₂ v₂ →
      SymRel ρ σ (symCond σ cT s₁ s₂) (condVal σ c v₁ v₂)
  | .unit, _, _, _, _, _, _, _, _, _ => trivial
  | .nat, cT, c, tT, eT, tv, ev, hc, ht, he => by
      simp only [SymRel, evalTermPure] at hc ht he
      simp only [SymRel, symCond, condVal, evalTermPure, evalTerm, evalPV1, vec3,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
      rw [hc, ht, he]
  | .prod σ τ, _, _, _, _, _, _, hc, ⟨ht1, ht2⟩, ⟨he1, he2⟩ =>
      ⟨symRel_symCond σ hc ht1 he1, symRel_symCond τ hc ht2 he2⟩
  | .arrow _ τ, cT, c, f, g, fv, gv, hc, hf, hg => fun θ ρ' hθ {_ _} hx => by
      have hc' : evalTermPure ρ' (cT.subst θ) = c := by
        simp only [evalTermPure]
        rw [evalTerm_subst]
        have henv : (fun i => evalTerm defaultOracleFamily ρ' (θ i)) = ρ := funext hθ
        rw [henv]
        exact hc
      exact symRel_symCond τ hc' (hf θ ρ' hθ hx) (hg θ ρ' hθ hx)

/-- **Fundamental Lemma of Logical Relations for `PV^ω` (`eval_symEval`, `[propext, Quot.sound]`):**
Every `PV^ω` term `t` evaluated symbolically via `symEval` is logically related to its standard
denotation `evalPVOmega ρv t` at every finite simple type `σ`. -/
theorem eval_symEval {ctx : Nat} {ρ : Fin ctx → Nat} {Γ : TyCtx}
    {E : SymEnv ctx Γ} {ρv : TyEnv Γ} (hE : EnvSymRel ρ E ρv) :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ),
      SymRel ρ σ (symEval t E) (evalPVOmega ρv t)
  | _, .var v => symRel_lookup hE v
  | _, .tt => trivial
  | _, .pv1 f args => by
      simp only [SymRel, symEval, evalPVOmega, evalTermPure, evalTerm, evalPV1Pure]
      exact congrArg (evalPV1 defaultOracleFamily f)
        (funext fun j => eval_symEval hE (args j))
  | _, .pair a b => ⟨eval_symEval hE a, eval_symEval hE b⟩
  | _, .fst p => (eval_symEval hE p).1
  | _, .snd p => (eval_symEval hE p).2
  | _, .lam body => fun θ ρ' hθ {_ _} hs =>
      eval_symEval (.cons hs (envSymRel_subst θ hθ hE)) body
  | _, .app f a =>
      (eval_symEval hE f) PV1Term.var ρ (fun _ => rfl) (eval_symEval hE a)
  | _, .condTy c t e =>
      symRel_symCond _ (eval_symEval hE c) (eval_symEval hE t) (eval_symEval hE e)
  | _, .lrnTerm base s0 s1 bd x => by
      simp only [SymRel, symEval, evalPVOmega, evalTermPure, evalTerm, evalPV1]
      have harg0 : evalTerm defaultOracleFamily ρ (Fin.cases (symEval x E) PV1Term.var 0) =
          evalPVOmega ρv x := eval_symEval hE x
      have htail : tailEnv (fun j => evalTerm defaultOracleFamily ρ
          (Fin.cases (symEval x E) PV1Term.var j)) = ρ := by
        funext i; rfl
      rw [harg0, htail]
      congr 1
      · rw [evalPV1_termToFunc]
        exact eval_symEval hE base
      · funext cur prev
        rw [evalPV1_termToFunc]
        have hE2 : EnvSymRel (consEnv cur (consEnv prev ρ))
            (E.subst (fun i : Fin ctx => PV1Term.var i.succ.succ)) ρv :=
          envSymRel_subst _ (fun _ => rfl) hE
        exact eval_symEval (.cons (σ := .nat) rfl (.cons (σ := .nat) rfl hE2)) s0
      · funext cur prev
        rw [evalPV1_termToFunc]
        have hE2 : EnvSymRel (consEnv cur (consEnv prev ρ))
            (E.subst (fun i : Fin ctx => PV1Term.var i.succ.succ)) ρv :=
          envSymRel_subst _ (fun _ => rfl) hE
        exact eval_symEval (.cons (σ := .nat) rfl (.cons (σ := .nat) rfl hE2)) s1
      · funext cur
        rw [evalPV1_termToFunc]
        have hE1 : EnvSymRel (consEnv cur ρ)
            (E.subst (fun i : Fin ctx => PV1Term.var i.succ)) ρv :=
          envSymRel_subst _ (fun _ => rfl) hE
        exact eval_symEval (.cons (σ := .nat) rfl hE1) bd

/-- Canonical symbolic environment of base variables `.var 0, ..., .var (k - 1)` for `natCtx k`. -/
def baseSymEnv : ∀ {k : Nat} {ctx : Nat}, (Fin k → Fin ctx) → SymEnv ctx (natCtx k)
  | 0, _, _ => .nil
  | _ + 1, _, f => .cons (.var (f 0)) (baseSymEnv (fun j => f j.succ))

/-- `baseSymEnv` relates to `vecToTyEnv` at the pulled-back valuation. -/
theorem envSymRel_baseSymEnv :
    ∀ {k ctx : Nat} (f : Fin k → Fin ctx) (ρ : Fin ctx → Nat),
      EnvSymRel ρ (baseSymEnv f) (vecToTyEnv (fun i => ρ (f i)))
  | 0, _, _, _ => .nil
  | _ + 1, _, f, ρ => .cons rfl (envSymRel_baseSymEnv (fun j => f j.succ) ρ)

/-- Extract an explicit pure Cobham `PV1Func false k` from any `PV^ω` term in `natCtx k`. -/
def extractPV1Multi {k : Nat} (t : PVOmegaTerm (natCtx k) .nat) : PV1Func false k :=
  (symEval t (baseSymEnv id)).toFunc

/-- **Exact Multi-Argument Conservativity of `PV^ω` over `PV₁` (`pvOmega_multi_arg_extracts_pv1`):**
Every `PV^ω` term `t : PVOmegaTerm (natCtx k) .nat` (arbitrary higher-type internals!) computes the
exact same function as the extracted pure Cobham `PV1Func false k` (`extractPV1Multi t`). -/
theorem pvOmega_multi_arg_extracts_pv1 {k : Nat} (t : PVOmegaTerm (natCtx k) .nat) :
    ∀ xs : Fin k → Nat,
      evalPV1Pure (extractPV1Multi t) xs = evalPVOmega (vecToTyEnv xs) t := by
  intro xs
  unfold extractPV1Multi evalPV1Pure
  rw [evalPV1_termToFunc]
  exact eval_symEval (envSymRel_baseSymEnv id xs) t

/-- Extract an explicit pure unary Cobham `PV1Func false 1` from any closed `PV^ω` term
`t : PVOmegaTerm [] (.arrow .nat .nat)`. -/
def extractPV1Unary (t : PVOmegaTerm [] (.arrow .nat .nat)) : PV1Func false 1 :=
  (symEval t .nil (ctx' := 1) Fin.elim0 (.var 0)).toFunc

/-- **Exact Type-1 Conservativity of `PV^ω` over `PV₁` (`pvOmega_first_order_extracts_pv1`):**
Every closed `PV^ω` term `t : PVOmegaTerm [] (.arrow .nat .nat)` denotes a pure Cobham `PV₁`
polynomial-time function (`extractPV1Unary t`). -/
theorem pvOmega_first_order_extracts_pv1 (t : PVOmegaTerm [] (.arrow .nat .nat)) :
    ∀ x : Nat, evalPV1Pure (extractPV1Unary t) (vec1 x) = evalPVOmega .nil t x := by
  intro x
  unfold extractPV1Unary evalPV1Pure
  rw [evalPV1_termToFunc]
  have hfn : SymRel (Fin.elim0 : Fin 0 → Nat) (.arrow .nat .nat)
      (symEval t .nil) (evalPVOmega .nil t) :=
    eval_symEval EnvSymRel.nil t
  exact hfn (ctx' := 1) Fin.elim0 (vec1 x) (fun i => Fin.elim0 i)
    (rfl : evalTermPure (vec1 x) (.var 0) = x)

/-- Compile any unary `PV1Func false 1` to a direct raw-word `BMPolyTimeFn` without pair wrappers. -/
theorem pv1_unary_to_bmPolyTimeFn (f : PV1Func false 1) :
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) := by
  have hpair : BMPolyTimeFn (fun w : Word => pairWord w []) :=
    bmPolyTimeFn_pair bmPolyTimeFn_id (bmPolyTimeFn_const [])
  have hcomp := bmPolyTimeFn_comp (pv1_to_bmPolyTimeFn f) hpair
  have heq : (fun w : Word => natToBits (evalPV1Pure f (decodeNatVec (pairWord w [])))) =
      (fun w : Word => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) := by
    funext w
    congr 2
    funext i
    fin_cases i
    simp [decodeNatVec, consEnv, vec1]
  rw [← heq]
  exact hcomp

/-- **Constructive `PV^ω` → Clocked `BinaryMachine` Compilation
(`pvOmega_first_order_compiles_to_bm_fp`):**
Every closed first-order `PV^ω` term `t : PVOmegaTerm [] (.arrow .nat .nat)` compiles directly
into a polynomial-time clocked `BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem pvOmega_first_order_compiles_to_bm_fp (t : PVOmegaTerm [] (.arrow .nat .nat)) :
    BMPolyTimeFn (fun w => natToBits (evalPVOmega .nil t (bitsToNat w))) := by
  have heq : (fun w : Word => natToBits (evalPV1Pure (extractPV1Unary t) (vec1 (bitsToNat w)))) =
      (fun w : Word => natToBits (evalPVOmega .nil t (bitsToNat w))) := by
    funext w
    rw [pvOmega_first_order_extracts_pv1 t (bitsToNat w)]
  rw [← heq]
  exact pv1_unary_to_bmPolyTimeFn (extractPV1Unary t)

/-- Multi-argument `PV^ω` terms compile directly into clocked `BinaryMachine` transducers. -/
theorem pvOmega_multi_arg_compiles_to_bm_fp {k : Nat} (t : PVOmegaTerm (natCtx k) .nat) :
    BMPolyTimeFn (fun w => natToBits (evalPVOmega (vecToTyEnv (decodeNatVec (k := k) w)) t)) := by
  have heq : (fun w : Word => natToBits (evalPV1Pure (extractPV1Multi t) (decodeNatVec (k := k) w))) =
      (fun w : Word => natToBits (evalPVOmega (vecToTyEnv (decodeNatVec (k := k) w)) t)) := by
    funext w
    rw [pvOmega_multi_arg_extracts_pv1 t (decodeNatVec (k := k) w)]
  rw [← heq]
  exact pv1_to_bmPolyTimeFn (extractPV1Multi t)

/-! ## Section 4: Higher-Type Intuitionistic Bounded Arithmetic `IPV^ω` -/

/-- Higher-type formulas of Cook–Urquhart's intuitionistic bounded arithmetic `IPV^ω`,
allowing arbitrary finite-type quantifiers `∃x^σ` and `∀x^σ` over `PV^ω` terms. -/
inductive IPVForm : TyCtx → Type
  | eq {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : IPVForm Γ
  | bot {Γ : TyCtx} : IPVForm Γ
  | and {Γ : TyCtx} (φ ψ : IPVForm Γ) : IPVForm Γ
  | or {Γ : TyCtx} (φ ψ : IPVForm Γ) : IPVForm Γ
  | impl {Γ : TyCtx} (φ ψ : IPVForm Γ) : IPVForm Γ
  | ex {Γ : TyCtx} (σ : SimpleType) (φ : IPVForm (σ :: Γ)) : IPVForm Γ
  | all {Γ : TyCtx} (σ : SimpleType) (φ : IPVForm (σ :: Γ)) : IPVForm Γ

/-- Intuitionistic negation `¬φ := φ → ⊥`. -/
def IPVForm.neg {Γ : TyCtx} (φ : IPVForm Γ) : IPVForm Γ := .impl φ .bot

/-- Canonical truth `⊤ := (0 = 0)`. -/
def IPVForm.top {Γ : TyCtx} : IPVForm Γ := .eq zeroT zeroT

/-- Base-type inequality formula `s ≤ t`, encoded natively as `leB(s, t) = 1`. -/
def IPVForm.le {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : IPVForm Γ := .eq (leBT s t) oneT

/-- Bounded existential (`NP` / `Σ^b_1`) formula `∃y ≤ b(x, γ), r₁(y, x, γ) = r₂(y, x, γ)`
in context `.nat :: Γ` (with induction variable `x` at index `0`). -/
def npForm {Γ : TyCtx} (b : PVOmegaTerm (.nat :: Γ) .nat)
    (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat) : IPVForm (.nat :: Γ) :=
  .ex .nat (.and (.le (.var .vz) b.weaken) (.eq r₁ r₂))

/-- Embed a pure quantifier-free `PV₁` formula into `IPV^ω` as `indicator(q) = 1`. -/
def pv1QFToIPVForm {ctx : Nat} (q : PV1QFFormula false ctx) : IPVForm (natCtx ctx) :=
  .eq (pv1QFToPVOmegaTerm q) oneT

/-- Rename free variables in an `IPV^ω` formula along `r : TyRen Γ Δ`. -/
def IPVForm.rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) : IPVForm Γ → IPVForm Δ
  | .eq s t => .eq (s.rename r) (t.rename r)
  | .bot => .bot
  | .and φ ψ => .and (φ.rename r) (ψ.rename r)
  | .or φ ψ => .or (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .ex σ φ => .ex σ (φ.rename (TyRen.lift r))
  | .all σ φ => .all σ (φ.rename (TyRen.lift r))

/-- Weaken an `IPV^ω` formula by prepending one unused variable of type `τ`. -/
def IPVForm.weaken {Γ : TyCtx} {τ : SimpleType} (φ : IPVForm Γ) : IPVForm (τ :: Γ) :=
  φ.rename TyRen.wk

/-- Apply a simultaneous typed substitution `θ : TySubst Γ Δ` to an `IPV^ω` formula. -/
def IPVForm.subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) : IPVForm Γ → IPVForm Δ
  | .eq s t => .eq (s.subst θ) (t.subst θ)
  | .bot => .bot
  | .and φ ψ => .and (φ.subst θ) (ψ.subst θ)
  | .or φ ψ => .or (φ.subst θ) (ψ.subst θ)
  | .impl φ ψ => .impl (φ.subst θ) (ψ.subst θ)
  | .ex σ φ => .ex σ (φ.subst (TySubst.lift θ))
  | .all σ φ => .all σ (φ.subst (TySubst.lift θ))

/-- Single-variable substitution `φ[0 := s]` on an `IPV^ω` formula. -/
def IPVForm.substOne {Γ : TyCtx} {α : SimpleType}
    (φ : IPVForm (α :: Γ)) (s : PVOmegaTerm Γ α) : IPVForm Γ :=
  φ.subst (TySubst.one s)

/-- Substitution replacing variable `0` (`x : .nat`) with `halfT (.var .vz)` for `PIND`. -/
def substHalf (Γ : TyCtx) : TySubst (.nat :: Γ) (.nat :: Γ)
  | _, .vz => halfT (.var .vz)
  | _, .vs v => .var (.vs v)

/-- Substitution instantiating `A(y, x, γ)` as `A(f x, x, γ)` for the finite-type choice schema. -/
def acSubst (Γ : TyCtx) (σ τ : SimpleType) :
    TySubst (τ :: σ :: Γ) (σ :: (.arrow σ τ) :: Γ)
  | _, .vz => .app (.var (.vs .vz)) (.var .vz)
  | _, .vs .vz => .var .vz
  | _, .vs (.vs v) => .var (.vs (.vs v))

/-- Standard-model satisfaction `Sat ρ φ` of an `IPV^ω` formula in `TyEnv Γ`. -/
def Sat : ∀ {Γ : TyCtx}, TyEnv Γ → IPVForm Γ → Prop
  | _, ρ, .eq s t => evalPVOmega ρ s = evalPVOmega ρ t
  | _, _, .bot => False
  | _, ρ, .and φ ψ => Sat ρ φ ∧ Sat ρ ψ
  | _, ρ, .or φ ψ => Sat ρ φ ∨ Sat ρ ψ
  | _, ρ, .impl φ ψ => Sat ρ φ → Sat ρ ψ
  | _, ρ, .ex σ φ => ∃ x : Denote σ, Sat (.cons x ρ) φ
  | _, ρ, .all σ φ => ∀ x : Denote σ, Sat (.cons x ρ) φ

/-- Standard-model satisfaction of `.le s t` is equivalent to `eval s ≤ eval t`. -/
@[simp] theorem sat_le {Γ : TyCtx} (ρ : TyEnv Γ) (s t : PVOmegaTerm Γ .nat) :
    Sat ρ (.le s t) ↔ evalPVOmega ρ s ≤ evalPVOmega ρ t := by
  simp only [IPVForm.le, Sat, evalPVOmega_leBT, evalPVOmega_oneT]
  by_cases h : evalPVOmega ρ s ≤ evalPVOmega ρ t <;> simp [h]

/-- Standard-model satisfaction of `pv1QFToIPVForm q` is equivalent to `evalQFPure xs q = true`. -/
@[simp] theorem sat_pv1QFToIPVForm {ctx : Nat} (xs : Fin ctx → Nat) (q : PV1QFFormula false ctx) :
    Sat (vecToTyEnv xs) (pv1QFToIPVForm q) ↔ evalQFPure xs q = true := by
  simp only [pv1QFToIPVForm, Sat, evalPVOmega_pv1QFToPVOmegaTerm, evalPVOmega_oneT]
  cases evalQFPure xs q <;> simp

/-- Satisfaction of a renamed `IPV^ω` formula equals satisfaction in the pulled-back environment. -/
theorem sat_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ φ : IPVForm Γ, Sat ρ (φ.rename r) ↔ Sat (ρ.pullback r) φ
  | .eq s t => by simp only [IPVForm.rename, Sat, evalPVOmega_rename]
  | .bot => Iff.rfl
  | .and φ ψ => and_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)
  | .or φ ψ => or_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)
  | .impl φ ψ => imp_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)
  | .ex _ φ => exists_congr fun x => by
      simpa only [pullback_lift] using sat_rename (TyRen.lift r) (.cons x ρ) φ
  | .all _ φ => forall_congr' fun x => by
      simpa only [pullback_lift] using sat_rename (TyRen.lift r) (.cons x ρ) φ

/-- Satisfaction of a weakened `IPV^ω` formula ignores the head environment entry. -/
@[simp] theorem sat_weaken {Γ : TyCtx} {τ : SimpleType}
    (x : Denote τ) (ρ : TyEnv Γ) (φ : IPVForm Γ) :
    Sat (.cons x ρ) φ.weaken ↔ Sat ρ φ := by
  rw [IPVForm.weaken, sat_rename, pullback_wk]

/-- Satisfaction of a substituted `IPV^ω` formula equals satisfaction in `evalSubst θ ρ`. -/
theorem sat_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ φ : IPVForm Γ, Sat ρ (φ.subst θ) ↔ Sat (evalSubst θ ρ) φ
  | .eq s t => by simp only [IPVForm.subst, Sat, evalPVOmega_subst]
  | .bot => Iff.rfl
  | .and φ ψ => and_congr (sat_subst θ ρ φ) (sat_subst θ ρ ψ)
  | .or φ ψ => or_congr (sat_subst θ ρ φ) (sat_subst θ ρ ψ)
  | .impl φ ψ => imp_congr (sat_subst θ ρ φ) (sat_subst θ ρ ψ)
  | .ex _ φ => exists_congr fun x => by
      simpa only [evalSubst_lift] using sat_subst (TySubst.lift θ) (.cons x ρ) φ
  | .all _ φ => forall_congr' fun x => by
      simpa only [evalSubst_lift] using sat_subst (TySubst.lift θ) (.cons x ρ) φ

/-- Satisfaction of single-variable substitution `φ.substOne s`. -/
@[simp] theorem sat_substOne {Γ : TyCtx} {α : SimpleType}
    (ρ : TyEnv Γ) (φ : IPVForm (α :: Γ)) (s : PVOmegaTerm Γ α) :
    Sat ρ (φ.substOne s) ↔ Sat (.cons (evalPVOmega ρ s) ρ) φ := by
  rw [IPVForm.substOne, sat_subst, evalSubst_one]

/-- Satisfaction of `φ.subst (substHalf Γ)` evaluates the head variable at `x / 2`. -/
theorem sat_substHalf {Γ : TyCtx} (x : Nat) (ρ : TyEnv Γ) (φ : IPVForm (.nat :: Γ)) :
    Sat (.cons x ρ) (φ.subst (substHalf Γ)) ↔ Sat (.cons (x / 2) ρ) φ := by
  rw [sat_subst]
  have heq : evalSubst (substHalf Γ) (.cons x ρ) = .cons (x / 2) ρ := by
    apply TyEnv.ext
    intro σ v
    cases v with
    | vz => rfl
    | vs w =>
        rw [lookup_evalSubst]
        rfl
  rw [heq]

/-- Satisfaction of `A.subst (acSubst Γ σ τ)` evaluates `y` at `f x` and `x` at `x`. -/
theorem sat_acSubst {Γ : TyCtx} {σ τ : SimpleType}
    (x : Denote σ) (f : Denote σ → Denote τ) (ρ : TyEnv Γ)
    (A : IPVForm (τ :: σ :: Γ)) :
    Sat (.cons x (.cons f ρ)) (A.subst (acSubst Γ σ τ)) ↔ Sat (.cons (f x) (.cons x ρ)) A := by
  rw [sat_subst]
  have heq : evalSubst (acSubst Γ σ τ) (.cons x (.cons f ρ)) = .cons (f x) (.cons x ρ) := by
    apply TyEnv.ext
    intro α v
    cases v with
    | vz => rfl
    | vs v =>
        cases v with
        | vz => rfl
        | vs w =>
            rw [lookup_evalSubst]
            rfl
  rw [heq]

/-- Existential-free (`IsEF`) fragment of `IPV^ω` formulas permitted as premises in Cook–Urquhart's
Independence of Premise schema (`IP_ef`): atomic equations, `⊥`, conjunctions, universal
quantifiers at arbitrary finite types, and implications with atomic antecedents. -/
inductive IsEF : {Γ : TyCtx} → IPVForm Γ → Prop
  | eq {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : IsEF (.eq s t)
  | bot {Γ : TyCtx} : IsEF .bot
  | and {Γ : TyCtx} {φ ψ : IPVForm Γ} : IsEF φ → IsEF ψ → IsEF (.and φ ψ)
  | implEq {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) {ψ : IPVForm Γ} :
      IsEF ψ → IsEF (.impl (.eq s t) ψ)
  | all {Γ : TyCtx} {σ : SimpleType} {φ : IPVForm (σ :: Γ)} : IsEF φ → IsEF (.all σ φ)

/-- Syntactic definitional equality `PVOmegaConv` of `PV^ω` terms: β/η for arrows and pairs,
`condTy` reduction, Cobham `PV₁` defining equations, `lrnTerm` recursion equations, and
congruence. -/
inductive PVOmegaConv : {Γ : TyCtx} → {σ : SimpleType} →
    PVOmegaTerm Γ σ → PVOmegaTerm Γ σ → Prop
  | refl {Γ σ} (t : PVOmegaTerm Γ σ) : PVOmegaConv t t
  | symm {Γ σ} {s t : PVOmegaTerm Γ σ} : PVOmegaConv s t → PVOmegaConv t s
  | trans {Γ σ} {r s t : PVOmegaTerm Γ σ} :
      PVOmegaConv r s → PVOmegaConv s t → PVOmegaConv r t
  | beta {Γ σ τ} (body : PVOmegaTerm (σ :: Γ) τ) (a : PVOmegaTerm Γ σ) :
      PVOmegaConv (.app (.lam body) a) (body.substOne a)
  | eta {Γ σ τ} (f : PVOmegaTerm Γ (.arrow σ τ)) :
      PVOmegaConv (.lam (.app f.weaken (.var .vz))) f
  | fstPair {Γ σ τ} (a : PVOmegaTerm Γ σ) (b : PVOmegaTerm Γ τ) :
      PVOmegaConv (.fst (.pair a b)) a
  | sndPair {Γ σ τ} (a : PVOmegaTerm Γ σ) (b : PVOmegaTerm Γ τ) :
      PVOmegaConv (.snd (.pair a b)) b
  | pairEta {Γ σ τ} (p : PVOmegaTerm Γ (.prod σ τ)) :
      PVOmegaConv (.pair (.fst p) (.snd p)) p
  | unitEta {Γ} (u : PVOmegaTerm Γ .unit) :
      PVOmegaConv u .tt
  | condZero {Γ σ} (t e : PVOmegaTerm Γ σ) :
      PVOmegaConv (.condTy zeroT t e) e
  | condOne {Γ σ} (t e : PVOmegaTerm Γ σ) :
      PVOmegaConv (.condTy oneT t e) t
  | halfZero {Γ} :
      PVOmegaConv (halfT (Γ := Γ) zeroT) zeroT
  | halfS0 {Γ} (t : PVOmegaTerm Γ .nat) :
      PVOmegaConv (halfT (s0T t)) t
  | halfS1 {Γ} (t : PVOmegaTerm Γ .nat) :
      PVOmegaConv (halfT (s1T t)) t
  | s0Zero {Γ} :
      PVOmegaConv (s0T (Γ := Γ) zeroT) zeroT
  | s1Zero {Γ} :
      PVOmegaConv (s1T (Γ := Γ) zeroT) oneT
  | lrnZero {Γ} (base : PVOmegaTerm Γ .nat)
      (s0 s1 : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
      (bd : PVOmegaTerm (.nat :: Γ) .nat) :
      PVOmegaConv (.lrnTerm base s0 s1 bd zeroT) base
  | lrnS1 {Γ} (base : PVOmegaTerm Γ .nat)
      (s0 s1 : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
      (bd : PVOmegaTerm (.nat :: Γ) .nat)
      (x : PVOmegaTerm Γ .nat) :
      PVOmegaConv (.lrnTerm base s0 s1 bd (s1T x))
        (minT (s1.subst (TySubst.two (s1T x) (.lrnTerm base s0 s1 bd x))) (bd.substOne (s1T x)))
  | congPV1 {Γ k} (f : PV1Func false k) {a b : Fin k → PVOmegaTerm Γ .nat} :
      (∀ j, PVOmegaConv (a j) (b j)) → PVOmegaConv (.pv1 f a) (.pv1 f b)
  | congPair {Γ σ τ} {a₁ a₂ : PVOmegaTerm Γ σ} {b₁ b₂ : PVOmegaTerm Γ τ} :
      PVOmegaConv a₁ a₂ → PVOmegaConv b₁ b₂ → PVOmegaConv (.pair a₁ b₁) (.pair a₂ b₂)
  | congFst {Γ σ τ} {p₁ p₂ : PVOmegaTerm Γ (.prod σ τ)} :
      PVOmegaConv p₁ p₂ → PVOmegaConv (.fst p₁) (.fst p₂)
  | congSnd {Γ σ τ} {p₁ p₂ : PVOmegaTerm Γ (.prod σ τ)} :
      PVOmegaConv p₁ p₂ → PVOmegaConv (.snd p₁) (.snd p₂)
  | congLam {Γ σ τ} {b₁ b₂ : PVOmegaTerm (σ :: Γ) τ} :
      PVOmegaConv b₁ b₂ → PVOmegaConv (.lam b₁) (.lam b₂)
  | congApp {Γ σ τ} {f₁ f₂ : PVOmegaTerm Γ (.arrow σ τ)} {a₁ a₂ : PVOmegaTerm Γ σ} :
      PVOmegaConv f₁ f₂ → PVOmegaConv a₁ a₂ → PVOmegaConv (.app f₁ a₁) (.app f₂ a₂)
  | congCondTy {Γ σ} {c₁ c₂ : PVOmegaTerm Γ .nat} {t₁ t₂ e₁ e₂ : PVOmegaTerm Γ σ} :
      PVOmegaConv c₁ c₂ → PVOmegaConv t₁ t₂ → PVOmegaConv e₁ e₂ →
      PVOmegaConv (.condTy c₁ t₁ e₁) (.condTy c₂ t₂ e₂)

/-- Every syntactic `PVOmegaConv` equivalence is sound in the standard denotational model. -/
theorem evalPVOmega_conv {Γ : TyCtx} {σ : SimpleType} {s t : PVOmegaTerm Γ σ}
    (h : PVOmegaConv s t) : ∀ ρ : TyEnv Γ, evalPVOmega ρ s = evalPVOmega ρ t := by
  induction h with
  | refl _ => intro _; rfl
  | symm _ ih => intro ρ; exact (ih ρ).symm
  | trans _ _ ih1 ih2 => intro ρ; exact (ih1 ρ).trans (ih2 ρ)
  | beta body a => intro ρ; exact (evalPVOmega_substOne ρ body a).symm
  | eta f => intro ρ; funext x; simp only [evalPVOmega, evalPVOmega_weaken, TyEnv.lookup]
  | fstPair _ _ => intro _; rfl
  | sndPair _ _ => intro _; rfl
  | pairEta _ => intro _; rfl
  | unitEta _ => intro _; rfl
  | condZero t e => intro ρ; simp only [evalPVOmega, evalPVOmega_zeroT, condVal_zero]
  | condOne t e =>
      intro ρ
      simp only [evalPVOmega, evalPVOmega_oneT]
      exact condVal_ne_zero _ Nat.one_ne_zero _ _
  | halfZero => intro ρ; simp only [evalPVOmega_halfT, evalPVOmega_zeroT]
  | halfS0 t =>
      intro ρ
      simp only [evalPVOmega_halfT, evalPVOmega_s0T]
      let n : Nat := evalPVOmega ρ t
      show 2 * n / 2 = n
      omega
  | halfS1 t =>
      intro ρ
      simp only [evalPVOmega_halfT, evalPVOmega_s1T]
      let n : Nat := evalPVOmega ρ t
      show (2 * n + 1) / 2 = n
      omega
  | s0Zero => intro ρ; simp only [evalPVOmega_s0T, evalPVOmega_zeroT]
  | s1Zero => intro ρ; simp only [evalPVOmega_s1T, evalPVOmega_zeroT, evalPVOmega_oneT]
  | lrnZero _ _ _ _ => intro ρ; simp only [evalPVOmega, evalPVOmega_zeroT]; rw [evalLRN.eq_def]
  | lrnS1 base s0 s1 bd x =>
      intro ρ
      simp only [evalPVOmega, evalPVOmega_s1T, evalPVOmega_minT, evalPVOmega_subst,
        evalSubst_two, evalPVOmega_substOne]
      rw [evalLRN_succ]
      have hmod : (2 * evalPVOmega ρ x + 1) % 2 ≠ 0 :=
        (fun k : Nat => (by omega : (2 * k + 1) % 2 ≠ 0)) (evalPVOmega ρ x)
      have hdiv : (2 * evalPVOmega ρ x + 1) / 2 = evalPVOmega ρ x :=
        (fun k : Nat => (by omega : (2 * k + 1) / 2 = k)) (evalPVOmega ρ x)
      simp only [hmod, ↓reduceIte, hdiv]
  | congPV1 f _ ih =>
      intro ρ; simp only [evalPVOmega]; exact congrArg (evalPV1Pure f) (funext fun j => ih j ρ)
  | congPair _ _ ih1 ih2 => intro ρ; exact Prod.ext (ih1 ρ) (ih2 ρ)
  | congFst _ ih => intro ρ; exact congrArg Prod.fst (ih ρ)
  | congSnd _ ih => intro ρ; exact congrArg Prod.snd (ih ρ)
  | congLam _ ih => intro ρ; funext x; exact ih (.cons x ρ)
  | congApp _ _ ih1 ih2 => intro ρ; simp only [evalPVOmega]; rw [ih1 ρ, ih2 ρ]
  | congCondTy _ _ _ ih1 ih2 ih3 =>
      intro ρ; simp only [evalPVOmega]; rw [ih1 ρ, ih2 ρ, ih3 ρ]

/-- Basic arithmetic axioms of `PV₁` inside `IPV^ω` (non-degeneracy `0 ≠ 1`, `eqB`/`leB`
reflection, and order axioms). Every axiom has trivial unit/constant realizers and holds
constructively in the standard model. -/
inductive PV1ArithAx {Γ : TyCtx} : IPVForm Γ → Type
  | zero_ne_one : PV1ArithAx (.impl (.eq zeroT oneT) .bot)
  | eqB_of_eq (s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.impl (.eq s t) (.eq (eqBT s t) oneT))
  | eq_of_eqB_one (s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.impl (.eq (eqBT s t) oneT) (.eq s t))
  | ne_of_eqB_zero (s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.impl (.eq (eqBT s t) zeroT) (.impl (.eq s t) .bot))
  | le_zero (t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.le zeroT t)
  | le_refl (t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.le t t)
  | le_trans (r s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.impl (.le r s) (.impl (.le s t) (.le r t)))
  | le_antisymm (s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.impl (.le s t) (.impl (.le t s) (.eq s t)))
  | le_half (t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.le (halfT t) t)
  | le_min_left (s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.le (minT s t) s)
  | le_min_right (s t : PVOmegaTerm Γ .nat) :
      PV1ArithAx (.le (minT s t) t)

/-- Every `PV1ArithAx` axiom holds constructively in the standard model `Sat`. -/
theorem sat_pv1ArithAx {Γ : TyCtx} {φ : IPVForm Γ} (ax : PV1ArithAx φ) (ρ : TyEnv Γ) :
    Sat ρ φ := by
  cases ax with
  | zero_ne_one => intro h; exact Nat.zero_ne_one h
  | eqB_of_eq s t =>
      intro h
      change evalPVOmega ρ (eqBT s t) = 1
      rw [evalPVOmega_eqBT]
      have h' : evalPVOmega ρ s = evalPVOmega ρ t := h
      simp only [h', ↓reduceIte]
  | eq_of_eqB_one s t =>
      intro h
      change evalPVOmega ρ (eqBT s t) = 1 at h
      rw [evalPVOmega_eqBT] at h
      by_cases heq : evalPVOmega ρ s = evalPVOmega ρ t
      · exact heq
      · simp only [heq, ↓reduceIte] at h
        exact absurd h Nat.zero_ne_one
  | ne_of_eqB_zero s t =>
      intro h heq
      change evalPVOmega ρ (eqBT s t) = 0 at h
      rw [evalPVOmega_eqBT] at h
      have heq' : evalPVOmega ρ s = evalPVOmega ρ t := heq
      simp only [heq', ↓reduceIte] at h
      exact Nat.one_ne_zero h
  | le_zero t => rw [sat_le]; exact Nat.zero_le _
  | le_refl t => rw [sat_le]
  | le_trans r s t =>
      intro h1 h2
      rw [sat_le] at h1 h2 ⊢
      exact Nat.le_trans h1 h2
  | le_antisymm s t =>
      intro h1 h2
      rw [sat_le] at h1 h2
      exact Nat.le_antisymm h1 h2
  | le_half t => rw [sat_le, evalPVOmega_halfT]; exact Nat.div_le_self _ 2
  | le_min_left s t => rw [sat_le, evalPVOmega_minT]; exact Nat.min_le_left _ _
  | le_min_right s t => rw [sat_le, evalPVOmega_minT]; exact Nat.min_le_right _ _

/-- Proof-relevant intuitionistic natural-deduction calculus for Cook–Urquhart's higher-type
bounded arithmetic:
- `ext = false`: pure `IPV^ω` (intuitionistic higher-type logic + `PV^ω` defining equations +
  `PV₁` arithmetic + atomic decidability + higher-type `NP`-`PIND`).
- `ext = true`: `IPV^ω + MP + IP_ef + AC-FT` (adding Markov's principle for atomic equations,
  independence of premise for existential-free formulas, and finite-type choice, all realized
  constructively by Gödel's Dialectica `D`-interpretation). -/
inductive IPVProof (ext : Bool) : (Γ : TyCtx) → List (IPVForm Γ) → IPVForm Γ → Type
  | hyp {Γ Δ φ} (h : MemIdx φ Δ) : IPVProof ext Γ Δ φ
  | botE {Γ Δ φ} (d : IPVProof ext Γ Δ .bot) : IPVProof ext Γ Δ φ
  | andI {Γ Δ φ ψ} (d₁ : IPVProof ext Γ Δ φ) (d₂ : IPVProof ext Γ Δ ψ) :
      IPVProof ext Γ Δ (.and φ ψ)
  | andEL {Γ Δ φ ψ} (d : IPVProof ext Γ Δ (.and φ ψ)) : IPVProof ext Γ Δ φ
  | andER {Γ Δ φ ψ} (d : IPVProof ext Γ Δ (.and φ ψ)) : IPVProof ext Γ Δ ψ
  | orIL {Γ Δ φ ψ} (d : IPVProof ext Γ Δ φ) : IPVProof ext Γ Δ (.or φ ψ)
  | orIR {Γ Δ φ ψ} (d : IPVProof ext Γ Δ ψ) : IPVProof ext Γ Δ (.or φ ψ)
  | orE {Γ Δ φ ψ χ} (d : IPVProof ext Γ Δ (.or φ ψ))
      (d₁ : IPVProof ext Γ (φ :: Δ) χ) (d₂ : IPVProof ext Γ (ψ :: Δ) χ) :
      IPVProof ext Γ Δ χ
  | impI {Γ Δ φ ψ} (d : IPVProof ext Γ (φ :: Δ) ψ) : IPVProof ext Γ Δ (.impl φ ψ)
  | impE {Γ Δ φ ψ} (d₁ : IPVProof ext Γ Δ (.impl φ ψ)) (d₂ : IPVProof ext Γ Δ φ) :
      IPVProof ext Γ Δ ψ
  | allI {Γ Δ σ φ} (d : IPVProof ext (σ :: Γ) (Δ.map IPVForm.weaken) φ) :
      IPVProof ext Γ Δ (.all σ φ)
  | allE {Γ Δ σ φ} (d : IPVProof ext Γ Δ (.all σ φ)) (t : PVOmegaTerm Γ σ) :
      IPVProof ext Γ Δ (φ.substOne t)
  | exI {Γ Δ σ φ} (t : PVOmegaTerm Γ σ) (d : IPVProof ext Γ Δ (φ.substOne t)) :
      IPVProof ext Γ Δ (.ex σ φ)
  | exE {Γ Δ σ φ χ} (d₁ : IPVProof ext Γ Δ (.ex σ φ))
      (d₂ : IPVProof ext (σ :: Γ) (φ :: Δ.map IPVForm.weaken) χ.weaken) :
      IPVProof ext Γ Δ χ
  | eqConv {Γ Δ} {s t : PVOmegaTerm Γ .nat} (h : PVOmegaConv s t) :
      IPVProof ext Γ Δ (.eq s t)
  | eqSubst {Γ Δ} (φ : IPVForm (.nat :: Γ)) (s t : PVOmegaTerm Γ .nat)
      (heq : IPVProof ext Γ Δ (.eq s t))
      (hφ : IPVProof ext Γ Δ (φ.substOne s)) :
      IPVProof ext Γ Δ (φ.substOne t)
  | eqDec {Γ Δ} (s t : PVOmegaTerm Γ .nat) :
      IPVProof ext Γ Δ (.or (.eq s t) (.impl (.eq s t) .bot))
  | arithAx {Γ Δ φ} (ax : PV1ArithAx φ) : IPVProof ext Γ Δ φ
  | np_pind {Γ Δ} (b : PVOmegaTerm (.nat :: Γ) .nat)
      (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
      (hbase : IPVProof ext Γ Δ ((npForm b r₁ r₂).substOne zeroT))
      (hstep : IPVProof ext (.nat :: Γ)
        ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken)
        (npForm b r₁ r₂)) :
      IPVProof ext Γ Δ (.all .nat (npForm b r₁ r₂))
  | mp_ax (hext : ext = true) {Γ Δ} (α : SimpleType) (s t : PVOmegaTerm (α :: Γ) .nat) :
      IPVProof ext Γ Δ (.impl (.impl (.impl (.ex α (.eq s t)) .bot) .bot) (.ex α (.eq s t)))
  | ip_ef_ax (hext : ext = true) {Γ Δ} {A : IPVForm Γ} (hEF : IsEF A)
      (α : SimpleType) (B : IPVForm (α :: Γ)) :
      IPVProof ext Γ Δ (.impl (.impl A (.ex α B)) (.ex α (.impl A.weaken B)))
  | ac_ft_ax (hext : ext = true) {Γ Δ} (σ τ : SimpleType) (A : IPVForm (τ :: σ :: Γ)) :
      IPVProof ext Γ Δ
        (.impl (.all σ (.ex τ A)) (.ex (.arrow σ τ) (.all σ (A.subst (acSubst Γ σ τ)))))

/-- Lift any pure `IPV^ω` derivation (`ext = false`) into the Dialectica-extended calculus
(`ext = true`). -/
def IPVProof.liftExt : ∀ {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ},
    IPVProof false Γ Δ φ → IPVProof true Γ Δ φ
  | _, _, _, .hyp h => .hyp h
  | _, _, _, .botE d => .botE d.liftExt
  | _, _, _, .andI d₁ d₂ => .andI d₁.liftExt d₂.liftExt
  | _, _, _, .andEL d => .andEL d.liftExt
  | _, _, _, .andER d => .andER d.liftExt
  | _, _, _, .orIL d => .orIL d.liftExt
  | _, _, _, .orIR d => .orIR d.liftExt
  | _, _, _, .orE d d₁ d₂ => .orE d.liftExt d₁.liftExt d₂.liftExt
  | _, _, _, .impI d => .impI d.liftExt
  | _, _, _, .impE d₁ d₂ => .impE d₁.liftExt d₂.liftExt
  | _, _, _, .allI d => .allI d.liftExt
  | _, _, _, .allE d t => .allE d.liftExt t
  | _, _, _, .exI t d => .exI t d.liftExt
  | _, _, _, .exE d₁ d₂ => .exE d₁.liftExt d₂.liftExt
  | _, _, _, .eqConv h => .eqConv h
  | _, _, _, .eqSubst φ s t heq hφ => .eqSubst φ s t heq.liftExt hφ.liftExt
  | _, _, _, .eqDec s t => .eqDec s t
  | _, _, _, .arithAx ax => .arithAx ax
  | _, _, _, .np_pind b r₁ r₂ hb hs => .np_pind b r₁ r₂ hb.liftExt hs.liftExt
  | _, _, _, .mp_ax h _ _ _ => by cases h
  | _, _, _, .ip_ef_ax h _ _ _ => by cases h
  | _, _, _, .ac_ft_ax h _ _ _ => by cases h

/-- Satisfaction of every hypothesis in a context list `Δ`. -/
def SatCtx {Γ : TyCtx} (ρ : TyEnv Γ) (Δ : List (IPVForm Γ)) : Prop :=
  ∀ {ψ : IPVForm Γ}, MemIdx ψ Δ → Sat ρ ψ

/-- Weakening a context list preserves `SatCtx` under `.cons x ρ`. -/
theorem satCtx_map_weaken {Γ : TyCtx} {τ : SimpleType} {Δ : List (IPVForm Γ)}
    {ρ : TyEnv Γ} (x : Denote τ) (hΔ : SatCtx ρ Δ) :
    SatCtx (.cons x ρ) (Δ.map IPVForm.weaken) := by
  intro ψ hψ
  induction Δ with
  | nil => cases hψ
  | cons χ Δ' ih =>
      cases hψ with
      | here => exact (sat_weaken x ρ χ).mpr (hΔ .here)
      | there h => exact ih (fun hm => hΔ (.there hm)) h

/-- **Constructive Standard-Model Soundness of `IPV^ω` (`ipvOmega_sound`, `[propext, Quot.sound]`):**
Every derivation in pure `IPV^ω` (`IPVProof false Γ Δ φ`) is valid in the standard set-theoretic
hierarchy `Denote`, proved without `Classical.choice`. -/
theorem ipvOmega_sound {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (π : IPVProof false Γ Δ φ) :
    ∀ ρ : TyEnv Γ, SatCtx ρ Δ → Sat ρ φ := by
  induction π with
  | hyp h => intro ρ hΔ; exact hΔ h
  | botE _ ih => intro ρ hΔ; exact False.elim (ih ρ hΔ)
  | andI _ _ ih1 ih2 => intro ρ hΔ; exact ⟨ih1 ρ hΔ, ih2 ρ hΔ⟩
  | andEL _ ih => intro ρ hΔ; exact (ih ρ hΔ).1
  | andER _ ih => intro ρ hΔ; exact (ih ρ hΔ).2
  | orIL _ ih => intro ρ hΔ; exact Or.inl (ih ρ hΔ)
  | orIR _ ih => intro ρ hΔ; exact Or.inr (ih ρ hΔ)
  | orE _ _ _ ih ih1 ih2 =>
      intro ρ hΔ
      rcases ih ρ hΔ with hL | hR
      · exact ih1 ρ fun hm => by cases hm with | here => exact hL | there h => exact hΔ h
      · exact ih2 ρ fun hm => by cases hm with | here => exact hR | there h => exact hΔ h
  | impI _ ih =>
      intro ρ hΔ hφ
      exact ih ρ fun hm => by cases hm with | here => exact hφ | there h => exact hΔ h
  | impE _ _ ih1 ih2 => intro ρ hΔ; exact ih1 ρ hΔ (ih2 ρ hΔ)
  | allI _ ih => intro ρ hΔ x; exact ih (.cons x ρ) (satCtx_map_weaken x hΔ)
  | allE _ t ih => intro ρ hΔ; exact (sat_substOne ρ _ t).mpr (ih ρ hΔ (evalPVOmega ρ t))
  | exI t _ ih => intro ρ hΔ; exact ⟨evalPVOmega ρ t, (sat_substOne ρ _ t).mp (ih ρ hΔ)⟩
  | exE _ _ ih1 ih2 =>
      intro ρ hΔ
      rcases ih1 ρ hΔ with ⟨x, hx⟩
      have hχ := ih2 (.cons x ρ) fun hm => by
        cases hm with
        | here => exact hx
        | there h => exact satCtx_map_weaken x hΔ h
      exact (sat_weaken x ρ _).mp hχ
  | eqConv h => intro ρ _; exact evalPVOmega_conv h ρ
  | eqSubst φ s t _ _ iheq ihφ =>
      intro ρ hΔ
      have heq : evalPVOmega ρ s = evalPVOmega ρ t := iheq ρ hΔ
      have hsat : Sat (.cons (evalPVOmega ρ s) ρ) φ := (sat_substOne ρ φ s).mp (ihφ ρ hΔ)
      rw [heq] at hsat
      exact (sat_substOne ρ φ t).mpr hsat
  | eqDec s t =>
      intro ρ _
      by_cases h : evalPVOmega ρ s = evalPVOmega ρ t
      · exact Or.inl h
      · exact Or.inr h
  | arithAx ax => intro ρ _; exact sat_pv1ArithAx ax ρ
  | np_pind b r₁ r₂ _ _ ihb ihs =>
      intro ρ hΔ x
      induction x using Nat.strongRecOn with
      | ind x ih =>
          cases x with
          | zero =>
              have hb := ihb ρ hΔ
              exact (sat_substOne ρ (npForm b r₁ r₂) zeroT).mp hb
          | succ m =>
              have hhalf : Sat (.cons ((m + 1) / 2) ρ) (npForm b r₁ r₂) :=
                ih ((m + 1) / 2) (by omega)
              have hhalf' : Sat (.cons (m + 1) ρ) ((npForm b r₁ r₂).subst (substHalf _)) :=
                (sat_substHalf (m + 1) ρ (npForm b r₁ r₂)).mpr hhalf
              exact ihs (.cons (m + 1) ρ) fun hm => by
                cases hm with
                | here => exact hhalf'
                | there h => exact satCtx_map_weaken (m + 1) hΔ h
  | mp_ax h _ _ _ => cases h
  | ip_ef_ax h _ _ _ => cases h
  | ac_ft_ax h _ _ _ => cases h

/-- Constructive consistency of `IPV^ω`: `IPV^ω ⊬ ⊥`. -/
theorem ipvOmega_consistent : IPVProof false [] [] .bot → False :=
  fun π => ipvOmega_sound π .nil (fun h => nomatch h)

end PNP.CookUrquhartPVOmega
