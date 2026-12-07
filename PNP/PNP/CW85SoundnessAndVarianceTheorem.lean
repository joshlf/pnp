/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CW85BoundedQuantAndExistentialsCore

/-!
# Bounded Record Polymorphism, Existential ADTs, and Variance/Escape Sharpness (Cardelli & Wegner 1985)

This module establishes **Flagship Theorem 3** of our Kernel `F_<:` formalization following
Luca Cardelli and Peter Wegner, *"On understanding types, data abstraction, and polymorphism"*,
*ACM Computing Surveys* **17**(4):471–523 (December 1985), `doi:10.1145/6041.6042`, together with
Mitchell & Plotkin (1988) on existential abstract data types:

1. **Bounded Record Polymorphism (`checkAndKeep`, `keepRecord`, `getFieldX`):**
   - Constructs `checkAndKeep : ∀α <: {x : Nat}. α → α` which accesses the required `x : Nat`
     field via the upper bound `α <: {x : Nat}` and returns its argument at the **exact subtype
     `α`** without discarding extra fields (such as `y : Bool`), contrasting directly with simple
     monomorphic subtyping where upcasting to `{x : Nat}` permanently loses `y`
     (`simpleSubtyping_loses_field`).
2. **Existential Abstract Data Types (Counter ADT Information Hiding):**
   - Defines `CounterADT = ∃α <: ⊤. { init : α, inc : α → α, get : α → Nat }` and constructs
     three representation-incompatible implementations (`natCounterPkg` backed by `Nat`,
     `boolCounterPkg` backed by `Bool`, and `offsetCounterPkg` backed by `{x : Nat}`) having the
     **exact same existential interface type** `CounterADT`.
   - Proves that client code `counterClient` typechecks uniformly against any `CounterADT`
     package (`counterClient_hasType`) and evaluates to `natLit 1` on all three implementations.
3. **Sharpness Counterexample 1 — Covariant Function-Domain Unsoundness (`cw85_covariant_arrow_unsound`):**
   - Defines `SubCov` / `HasTypeCov` replacing contravariant `S-Arrow` with a covariant domain
     rule (`S₁ <: T₁ ∧ S₂ <: T₂ → (S₁ → S₂) <: (T₁ → T₂)`).
   - Exhibits a concrete closed program `covCrashTerm` well-typed at `Bool` under `HasTypeCov`
     that reduces in one CBV step to a **stuck** missing-field record projection
     `.proj {x = 42} y`, whereas sound contravariant Kernel `F_<:` rejects the upcast.
4. **Sharpness Counterexample 2 — Existential Scope-Escape Unsoundness:**
   - **Raw Unshifted Escape (`HasTypeNoEscape`, `cw85_scope_escape_unsound`):** Dropping the
     `shiftTy 1 0` (`α ∉ FTV(R)`) side condition on `unpack` lets an abstract `Bool` escape as an
     outer `Nat`-bounded variable and step to the **stuck** term `succ true`.
   - **Bound-Substitution Escape (`HasTypeBoundEscape`, `cw85_bound_escape_unsound`):** Even
     substituting the existential upper bound `U` for escaped `α` (`substTy0 U S`) breaks type
     soundness in contravariant positions, letting an `α → Nat` consumer escape as `⊤ → Nat` and
     step on `natLit 0` to the **stuck** term `if 0 then 1 else 0`.
5. **Kernel-Verified `decide` / `rfl` Witnesses & Unified Flagship Theorem 3:**
   - Complete kernel-verified `rfl` witnesses for subtyping decisions, bounded-polymorphic
     execution, Counter ADT traces, and all three crash traces, bundled in
     `cw85_soundness_variance_and_abstraction_theorem`.

## Prior Art Credit

Bounded quantification, structural record polymorphism, and existential packages follow
Cardelli & Wegner (1985, `doi:10.1145/6041.6042`), Mitchell & Plotkin (1988), Curien & Ghelli
(1992), Pierce (1994), POPLmark (Aydemir et al., 2005), Pierce (*TAPL*), and existing Lean 4
bounded-quantification formalizations such as `leanprover/cslib`'s `Fsub/*`.
-/

namespace PNP.CW85SoundnessAndVarianceTheorem

open PNP.CW85SubtypingAndRecordsCore
open PNP.CW85BoundedQuantAndExistentialsCore

/-! ## Section 1: Symbolic Record Labels and Bounded Record Polymorphism -/

/-- Symbolic label for record field `x`. -/
abbrev lblX : Label := 0

/-- Symbolic label for record field `y`. -/
abbrev lblY : Label := 1

/-- Symbolic label for Counter ADT field `init`. -/
abbrev lblInit : Label := 0

/-- Symbolic label for Counter ADT field `inc`. -/
abbrev lblInc : Label := 1

/-- Symbolic label for Counter ADT field `get`. -/
abbrev lblGet : Label := 2

/-- 1D record type `{ x : Nat }`. -/
def Point1DTy : Ty :=
  .record [(lblX, .nat)]

/-- 2D record type `{ x : Nat, y : Bool }`, a width subtype of `Point1DTy`. -/
def Point2DTy : Ty :=
  .record [(lblX, .nat), (lblY, .bool)]

/-- `Point2DTy` is a structural width subtype of `Point1DTy`. -/
theorem point2D_sub_point1D : Sub [] Point2DTy Point1DTy :=
  (decideSub_iff_sub [] Point2DTy Point1DTy).mp rfl

/-- Simple monomorphic subtyping loses extra fields: `Point1DTy` is NOT a subtype of `Point2DTy`. -/
theorem simpleSubtyping_loses_field : ¬ Sub [] Point1DTy Point2DTy := by
  intro h
  have hdec := (decideSub_iff_sub [] Point1DTy Point2DTy).mpr h
  cases hdec

/-- Bounded-polymorphic identity on `{ x : Nat }` subtypes: `Λα <: {x : Nat}. λr : α. r`. -/
def keepRecord : Term :=
  .tlam Point1DTy (.lam (.tvar 0) (.var 0))

/-- Bounded-polymorphic type `∀α <: {x : Nat}. α → α`. -/
def keepRecordTy : Ty :=
  .allBound Point1DTy (.arr (.tvar 0) (.tvar 0))

/-- Bounded-polymorphic field projection `Λα <: {x : Nat}. λr : α. r.x`. -/
def getFieldX : Term :=
  .tlam Point1DTy (.lam (.tvar 0) (.proj (.var 0) lblX))

/-- Bounded-polymorphic record inspector `Λα <: {x : Nat}. λr : α. if isZero (r.x) then r else r`:
genuinely uses the bound `α <: {x : Nat}` to project `r.x : Nat` while preserving the **exact
subtype `α`** in its return type. -/
def checkAndKeep : Term :=
  .tlam Point1DTy
    (.lam (.tvar 0)
      (.ifThen (.isZero (.proj (.var 0) lblX)) (.var 0) (.var 0)))

/-- `keepRecord` has type `∀α <: {x : Nat}. α → α`. -/
theorem keepRecord_hasType : HasType [] [] keepRecord keepRecordTy :=
  HasType.tlam (HasType.lam (HasType.var rfl))

/-- `getFieldX` has type `∀α <: {x : Nat}. α → Nat`. -/
theorem getFieldX_hasType :
    HasType [] [] getFieldX (.allBound Point1DTy (.arr (.tvar 0) .nat)) := by
  apply HasType.tlam
  apply HasType.lam
  have hsub : Sub [Point1DTy] (.tvar 0) Point1DTy :=
    Sub.tvar (by rfl)
  exact HasType.proj (HasType.sub (HasType.var rfl) hsub) rfl

/-- `checkAndKeep` has type `∀α <: {x : Nat}. α → α`, accessing `r.x` via the upper bound while
preserving every extra field of `α`. -/
theorem checkAndKeep_hasType : HasType [] [] checkAndKeep keepRecordTy := by
  apply HasType.tlam
  apply HasType.lam
  have hsub : Sub [Point1DTy] (.tvar 0) Point1DTy :=
    Sub.tvar (by rfl)
  have hproj : HasType [Point1DTy] [.tvar 0] (.proj (.var 0) lblX) .nat :=
    HasType.proj (HasType.sub (HasType.var rfl) hsub) rfl
  exact HasType.ifThen (HasType.isZero hproj) (HasType.var rfl) (HasType.var rfl)

/-- Concrete 2D record value `{ x = 7, y = true }`. -/
def samplePoint2D : Term :=
  .recTerm [(lblX, .natLit 7), (lblY, .boolLit true)]

/-- `samplePoint2D` has type `Point2DTy = { x : Nat, y : Bool }`. -/
theorem samplePoint2D_hasType : HasType [] [] samplePoint2D Point2DTy := by
  apply HasType.recTerm rfl
  intro i e T he hT
  match i with
  | 0 =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.natLit
  | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.boolLit
  | _ + 2 =>
      simp at he

/-- Concrete bounded-polymorphic call `(checkAndKeep [Point2DTy] { x = 7, y = true }).y`,
recovering the extra `y : Bool` field that simple subtyping would discard. -/
def boundedPolyCall : Term :=
  .proj (.app (.tapp checkAndKeep Point2DTy) samplePoint2D) lblY

/-- `boundedPolyCall` is well-typed at `Bool` in the empty context. -/
theorem boundedPolyCall_hasType : HasType [] [] boundedPolyCall .bool := by
  have htapp : HasType [] [] (.tapp checkAndKeep Point2DTy) (.arr Point2DTy Point2DTy) := by
    simpa [substTy0, substTy, consEnv, Point2DTy] using
      HasType.tapp checkAndKeep_hasType point2D_sub_point1D
  have happ : HasType [] [] (.app (.tapp checkAndKeep Point2DTy) samplePoint2D) Point2DTy :=
    HasType.app htapp samplePoint2D_hasType
  exact HasType.proj happ rfl

/-- `boundedPolyCall` evaluates under CBV small-step semantics to `boolLit true`. -/
theorem boundedPolyCall_eval : StepStar boundedPolyCall (.boolLit true) := by
  have h : evalCBV 10 boundedPolyCall = .boolLit true := rfl
  rw [← h]
  exact evalCBV_sound 10 boundedPolyCall

/-! ## Section 2: Existential Abstract Data Types (Counter ADT & Representation Hiding) -/

/-- Body record type `{ init : α, inc : α → α, get : α → Nat }` inside `CounterADT` (with
`α = tvar 0`). -/
def CounterBodyTy : Ty :=
  .record [
    (lblInit, .tvar 0),
    (lblInc,  .arr (.tvar 0) (.tvar 0)),
    (lblGet,  .arr (.tvar 0) .nat)
  ]

/-- Existential Abstract Data Type interface for a Counter:
`CounterADT = ∃α <: ⊤. { init : α, inc : α → α, get : α → Nat }`. -/
def CounterADT : Ty :=
  .existsBound .top CounterBodyTy

/-- Implementation 1 (`Nat`-backed Counter ADT): `init = 0`, `inc = λx:Nat. succ x`,
`get = λx:Nat. x`. -/
def natCounterPkg : Term :=
  .pack .nat
    (.recTerm [
      (lblInit, .natLit 0),
      (lblInc,  .lam .nat (.succ (.var 0))),
      (lblGet,  .lam .nat (.var 0))
    ])
    CounterADT

/-- Implementation 2 (`Bool`-backed Counter ADT): `init = false`, `inc = λb:Bool. true`,
`get = λb:Bool. if b then 1 else 0`. Uses a completely incompatible representation type (`Bool`
vs. `Nat`) behind the exact same `CounterADT` interface. -/
def boolCounterPkg : Term :=
  .pack .bool
    (.recTerm [
      (lblInit, .boolLit false),
      (lblInc,  .lam .bool (.boolLit true)),
      (lblGet,  .lam .bool (.ifThen (.var 0) (.natLit 1) (.natLit 0)))
    ])
    CounterADT

/-- Implementation 3 (record-backed Counter ADT with representation `{ x : Nat }`):
`init = {x = 0}`, `inc = λr:{x:Nat}. {x = succ r.x}`, `get = λr:{x:Nat}. r.x`. -/
def recordCounterPkg : Term :=
  .pack Point1DTy
    (.recTerm [
      (lblInit, .recTerm [(lblX, .natLit 0)]),
      (lblInc,  .lam Point1DTy (.recTerm [(lblX, .succ (.proj (.var 0) lblX))])),
      (lblGet,  .lam Point1DTy (.proj (.var 0) lblX))
    ])
    CounterADT

/-- `natCounterPkg` has existential interface type `CounterADT`. -/
theorem natCounterPkg_hasType : HasType [] [] natCounterPkg CounterADT := by
  apply HasType.pack Sub.top
  change HasType [] [] _ (.record [(lblInit, .nat), (lblInc, .arr .nat .nat), (lblGet, .arr .nat .nat)])
  apply HasType.recTerm rfl
  intro i e T he hT
  match i with
  | 0 =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.natLit
  | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.lam (HasType.succ (HasType.var rfl))
  | 2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.lam (HasType.var rfl)
  | _ + 3 => simp at he

/-- `boolCounterPkg` has the exact same existential interface type `CounterADT`. -/
theorem boolCounterPkg_hasType : HasType [] [] boolCounterPkg CounterADT := by
  apply HasType.pack Sub.top
  change HasType [] [] _ (.record [(lblInit, .bool), (lblInc, .arr .bool .bool), (lblGet, .arr .bool .nat)])
  apply HasType.recTerm rfl
  intro i e T he hT
  match i with
  | 0 =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.boolLit
  | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.lam HasType.boolLit
  | 2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.lam (HasType.ifThen (HasType.var rfl) HasType.natLit HasType.natLit)
  | _ + 3 => simp at he

/-- `recordCounterPkg` also has the exact same existential interface type `CounterADT`. -/
theorem recordCounterPkg_hasType : HasType [] [] recordCounterPkg CounterADT := by
  apply HasType.pack Sub.top
  change HasType [] [] _
    (.record [(lblInit, Point1DTy), (lblInc, .arr Point1DTy Point1DTy), (lblGet, .arr Point1DTy .nat)])
  apply HasType.recTerm rfl
  intro i e T he hT
  match i with
  | 0 =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      apply HasType.recTerm rfl
      intro j e' T' he' hT'
      match j with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he' hT'
          subst he'; subst hT'
          exact HasType.natLit
      | _ + 1 => simp at he'
  | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      apply HasType.lam
      apply HasType.recTerm rfl
      intro j e' T' he' hT'
      match j with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he' hT'
          subst he'; subst hT'
          exact HasType.succ (HasType.proj (HasType.var rfl) rfl)
      | _ + 1 => simp at he'
  | 2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at he hT
      subst he; subst hT
      exact HasType.lam (HasType.proj (HasType.var rfl) rfl)
  | _ + 3 => simp at he

/-- The two hidden representation types `Nat` and `Bool` are mutually incomparable under subtyping. -/
theorem nat_bool_incomparable : ¬ Sub [] .nat .bool ∧ ¬ Sub [] .bool .nat := by
  constructor
  · intro h
    have hd := (decideSub_iff_sub [] .nat .bool).mpr h
    cases hd
  · intro h
    have hd := (decideSub_iff_sub [] .bool .nat).mpr h
    cases hd

/-- Representation-independent Counter ADT client body `c.get (c.inc c.init)` (where `c = var 0`). -/
def counterClientBody : Term :=
  .app (.proj (.var 0) lblGet) (.app (.proj (.var 0) lblInc) (.proj (.var 0) lblInit))

/-- Counter ADT client unpacking any `CounterADT` package and computing `c.get (c.inc c.init)`. -/
def counterClient (pkg : Term) : Term :=
  .unpack pkg counterClientBody

/-- **Uniform Client Typing (`counterClient_hasType`):** Any package `pkg` of type `CounterADT`
can be passed to `counterClient` to produce a `Nat` without knowing its hidden representation. -/
theorem counterClient_hasType {pkg : Term} (hpkg : HasType [] [] pkg CounterADT) :
    HasType [] [] (counterClient pkg) .nat := by
  apply HasType.unpack hpkg
  have hinit : HasType [.top] [CounterBodyTy] (.proj (.var 0) lblInit) (.tvar 0) :=
    HasType.proj (HasType.var rfl) rfl
  have hinc : HasType [.top] [CounterBodyTy] (.proj (.var 0) lblInc) (.arr (.tvar 0) (.tvar 0)) :=
    HasType.proj (HasType.var rfl) rfl
  have hget : HasType [.top] [CounterBodyTy] (.proj (.var 0) lblGet) (.arr (.tvar 0) .nat) :=
    HasType.proj (HasType.var rfl) rfl
  exact HasType.app hget (HasType.app hinc hinit)

/-- `counterClient natCounterPkg` evaluates to `natLit 1`. -/
theorem natCounter_client_eval : StepStar (counterClient natCounterPkg) (.natLit 1) := by
  have h : evalCBV 20 (counterClient natCounterPkg) = .natLit 1 := rfl
  rw [← h]
  exact evalCBV_sound 20 (counterClient natCounterPkg)

/-- `counterClient boolCounterPkg` evaluates to `natLit 1`. -/
theorem boolCounter_client_eval : StepStar (counterClient boolCounterPkg) (.natLit 1) := by
  have h : evalCBV 20 (counterClient boolCounterPkg) = .natLit 1 := rfl
  rw [← h]
  exact evalCBV_sound 20 (counterClient boolCounterPkg)

/-- `counterClient recordCounterPkg` evaluates to `natLit 1`. -/
theorem recordCounter_client_eval : StepStar (counterClient recordCounterPkg) (.natLit 1) := by
  have h : evalCBV 20 (counterClient recordCounterPkg) = .natLit 1 := rfl
  rw [← h]
  exact evalCBV_sound 20 (counterClient recordCounterPkg)

/-! ## Section 3: Sharpness Counterexample 1 — Covariant Function-Domain Unsoundness -/

/-- Broken subtyping relation `SubCov` identical to Kernel `F_<:` `Sub` EXCEPT that function
domains are **covariant** (`SubCov Δ S₁ T₁ → SubCov Δ S₂ T₂ → SubCov Δ (S₁ → S₂) (T₁ → T₂)`). -/
inductive SubCov : TyCtx → Ty → Ty → Prop where
  | top {Δ : TyCtx} {S : Ty} :
      SubCov Δ S .top
  | refl {Δ : TyCtx} {S : Ty} :
      SubCov Δ S S
  | trans {Δ : TyCtx} {S Q T : Ty} :
      SubCov Δ S Q → SubCov Δ Q T → SubCov Δ S T
  | tvar {Δ : TyCtx} {x : Nat} {U : Ty} :
      lookupBound Δ x = some U → SubCov Δ (.tvar x) U
  | arrCov {Δ : TyCtx} {S₁ S₂ T₁ T₂ : Ty} :
      SubCov Δ S₁ T₁ → SubCov Δ S₂ T₂ → SubCov Δ (.arr S₁ S₂) (.arr T₁ T₂)
  | record {Δ : TyCtx} {fs₁ fs₂ : List (Label × Ty)} :
      (∀ l T, lookupTy fs₂ l = some T → ∃ S, lookupTy fs₁ l = some S) →
      (∀ l S T, lookupTy fs₁ l = some S → lookupTy fs₂ l = some T → SubCov Δ S T) →
      SubCov Δ (.record fs₁) (.record fs₂)
  | allBound {Δ : TyCtx} {U S₂ T₂ : Ty} :
      SubCov (U :: Δ) S₂ T₂ → SubCov Δ (.allBound U S₂) (.allBound U T₂)
  | existsBound {Δ : TyCtx} {U S₂ T₂ : Ty} :
      SubCov (U :: Δ) S₂ T₂ → SubCov Δ (.existsBound U S₂) (.existsBound U T₂)

/-- Typing relation `HasTypeCov` obtained from `HasType` by substituting covariant-domain
subtyping `SubCov` for `Sub`. -/
inductive HasTypeCov : TyCtx → TermCtx → Term → Ty → Prop where
  | var {Δ : TyCtx} {Γ : TermCtx} {x : Nat} {T : Ty} :
      Γ[x]? = some T → HasTypeCov Δ Γ (.var x) T
  | natLit {Δ : TyCtx} {Γ : TermCtx} {n : Nat} :
      HasTypeCov Δ Γ (.natLit n) .nat
  | boolLit {Δ : TyCtx} {Γ : TermCtx} {b : Bool} :
      HasTypeCov Δ Γ (.boolLit b) .bool
  | lam {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t : Term} :
      HasTypeCov Δ (S :: Γ) t T → HasTypeCov Δ Γ (.lam S t) (.arr S T)
  | app {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t₁ t₂ : Term} :
      HasTypeCov Δ Γ t₁ (.arr S T) → HasTypeCov Δ Γ t₂ S → HasTypeCov Δ Γ (.app t₁ t₂) T
  | recTerm {Δ : TyCtx} {Γ : TermCtx} {es : List (Label × Term)} {fs : List (Label × Ty)} :
      es.map Prod.fst = fs.map Prod.fst →
      (∀ (i : Nat) (e : Term) (T : Ty),
        (es[i]?).map Prod.snd = some e → (fs[i]?).map Prod.snd = some T → HasTypeCov Δ Γ e T) →
      HasTypeCov Δ Γ (.recTerm es) (.record fs)
  | proj {Δ : TyCtx} {Γ : TermCtx} {t : Term} {fs : List (Label × Ty)} {l : Label} {T : Ty} :
      HasTypeCov Δ Γ t (.record fs) → lookupTy fs l = some T →
      HasTypeCov Δ Γ (.proj t l) T
  | sub {Δ : TyCtx} {Γ : TermCtx} {t : Term} {S T : Ty} :
      HasTypeCov Δ Γ t S → SubCov Δ S T → HasTypeCov Δ Γ t T

/-- Function `λr : {x : Nat, y : Bool}. r.y` expecting a 2D record with field `y`. -/
def projYFn : Term :=
  .lam Point2DTy (.proj (.var 0) lblY)

/-- 1D record `{ x = 42 }` lacking field `y`. -/
def recOnlyX : Term :=
  .recTerm [(lblX, .natLit 42)]

/-- Crash program `(λr : {x : Nat, y : Bool}. r.y) { x = 42 }` exploiting covariant arrow domains. -/
def covCrashTerm : Term :=
  .app projYFn recOnlyX

/-- Under covariant arrow domains, `{x : Nat, y : Bool} → Bool <: {x : Nat} → Bool`. -/
theorem cov_arrow_sub_unsound_step :
    SubCov [] (.arr Point2DTy .bool) (.arr Point1DTy .bool) := by
  apply SubCov.arrCov _ SubCov.refl
  apply SubCov.record
  · intro l T hlook
    exact ⟨T, lookupTy_append_left (fs₁ := [(lblX, .nat)]) (fs₂ := [(lblY, .bool)]) hlook⟩
  · intro l S T hS hT
    have hS' : lookupTy [(lblX, .nat), (lblY, .bool)] l = some T :=
      lookupTy_append_left (fs₁ := [(lblX, .nat)]) (fs₂ := [(lblY, .bool)]) hT
    rw [hS, Option.some.injEq] at hS'
    subst hS'
    exact SubCov.refl

/-- Sound contravariant Kernel `F_<:` strictly rejects `{x : Nat, y : Bool} → Bool <: {x : Nat} → Bool`. -/
theorem sound_sub_rejects_cov_arrow :
    ¬ Sub [] (.arr Point2DTy .bool) (.arr Point1DTy .bool) := by
  intro h
  have hd := (decideSub_iff_sub [] (.arr Point2DTy .bool) (.arr Point1DTy .bool)).mpr h
  cases hd

/-- `covCrashTerm` is well-typed at `Bool` under `HasTypeCov`. -/
theorem covCrashTerm_hasTypeCov : HasTypeCov [] [] covCrashTerm .bool := by
  have hfn : HasTypeCov [] [] projYFn (.arr Point2DTy .bool) :=
    HasTypeCov.lam (HasTypeCov.proj (HasTypeCov.var rfl) rfl)
  have hfnUp : HasTypeCov [] [] projYFn (.arr Point1DTy .bool) :=
    HasTypeCov.sub hfn cov_arrow_sub_unsound_step
  have harg : HasTypeCov [] [] recOnlyX Point1DTy := by
    apply HasTypeCov.recTerm rfl
    intro i e T he hT
    match i with
    | 0 =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
        subst he; subst hT
        exact HasTypeCov.natLit
    | _ + 1 => simp at he
  exact HasTypeCov.app hfnUp harg

/-- `covCrashTerm` reduces in one CBV step to `.proj recOnlyX lblY`. -/
theorem covCrashTerm_step : Step covCrashTerm (.proj recOnlyX lblY) :=
  Step.appBeta (by rfl)

/-- The resulting missing-field projection `.proj recOnlyX lblY` is **stuck** at runtime. -/
theorem covCrashResult_stuck : Stuck (.proj recOnlyX lblY) := by
  refine ⟨by simp [IsVal, isVal], ?_⟩
  rintro ⟨t', hs⟩
  cases hs with
  | projCong hinner =>
      exact isVal_no_step (v := recOnlyX) rfl hinner
  | projBeta _ hlook =>
      simp [lookupTerm, lblX, lblY] at hlook

/-- **Sharpness Counterexample 1 (`cw85_covariant_arrow_unsound`):** Replacing contravariant
domain subtyping in `S-Arrow` with covariant domain subtyping immediately breaks type soundness:
`covCrashTerm` is well-typed at `Bool` under `HasTypeCov`, yet reduces to the stuck missing-field
projection `.proj {x = 42} y`. -/
theorem cw85_covariant_arrow_unsound :
    ∃ t t' T, HasTypeCov [] [] t T ∧ StepStar t t' ∧ Stuck t' :=
  ⟨covCrashTerm, .proj recOnlyX lblY, .bool,
   covCrashTerm_hasTypeCov, stepStar_single covCrashTerm_step, covCrashResult_stuck⟩

/-! ## Section 4: Sharpness Counterexample 2 — Existential Scope-Escape Unsoundness -/

/-- Broken typing relation `HasTypeNoEscape` identical to `HasType` EXCEPT that `unpack` omits
the `shiftTy 1 0` (`α ∉ FTV(R)`) scope-escape side condition, allowing the existential type
variable `tvar 0` to escape unshifted into the outer context `Δ`. -/
inductive HasTypeNoEscape : TyCtx → TermCtx → Term → Ty → Prop where
  | var {Δ : TyCtx} {Γ : TermCtx} {x : Nat} {T : Ty} :
      Γ[x]? = some T → HasTypeNoEscape Δ Γ (.var x) T
  | natLit {Δ : TyCtx} {Γ : TermCtx} {n : Nat} :
      HasTypeNoEscape Δ Γ (.natLit n) .nat
  | boolLit {Δ : TyCtx} {Γ : TermCtx} {b : Bool} :
      HasTypeNoEscape Δ Γ (.boolLit b) .bool
  | succ {Δ : TyCtx} {Γ : TermCtx} {t : Term} :
      HasTypeNoEscape Δ Γ t .nat → HasTypeNoEscape Δ Γ (.succ t) .nat
  | tlam {Δ : TyCtx} {Γ : TermCtx} {U T : Ty} {t : Term} :
      HasTypeNoEscape (U :: Δ) (Γ.map (shiftTy 1 0)) t T →
      HasTypeNoEscape Δ Γ (.tlam U t) (.allBound U T)
  | tapp {Δ : TyCtx} {Γ : TermCtx} {U S T : Ty} {t : Term} :
      HasTypeNoEscape Δ Γ t (.allBound U T) → Sub Δ S U →
      HasTypeNoEscape Δ Γ (.tapp t S) (substTy0 S T)
  | pack {Δ : TyCtx} {Γ : TermCtx} {W U B : Ty} {t : Term} :
      Sub Δ W U → HasTypeNoEscape Δ Γ t (substTy0 W B) →
      HasTypeNoEscape Δ Γ (.pack W t (.existsBound U B)) (.existsBound U B)
  | unpackNoEscape {Δ : TyCtx} {Γ : TermCtx} {U B R : Ty} {t₁ t₂ : Term} :
      HasTypeNoEscape Δ Γ t₁ (.existsBound U B) →
      HasTypeNoEscape (U :: Δ) (B :: Γ.map (shiftTy 1 0)) t₂ R →
      HasTypeNoEscape Δ Γ (.unpack t₁ t₂) R
  | sub {Δ : TyCtx} {Γ : TermCtx} {t : Term} {S T : Ty} :
      HasTypeNoEscape Δ Γ t S → Sub Δ S T → HasTypeNoEscape Δ Γ t T

/-- Existential package `{*Bool, true} as ∃α <: ⊤. α`. -/
def escapedBoolPkg : Term :=
  .pack .bool (.boolLit true) (.existsBound .top (.tvar 0))

/-- Closed scope-escape crash program
`(Λβ <: Nat. succ (open ({*Bool, true} as ∃α <: ⊤. α) as {α, x} in x)) [Nat]`:
dropping `α ∉ FTV(R)` confuses the escaped existential witness `α` (`tvar 0`) with the outer
`Nat`-bounded type variable `β` (`tvar 0`), passing `true` to `succ`. -/
def escapeCrashTerm : Term :=
  .tapp (.tlam .nat (.succ (.unpack escapedBoolPkg (.var 0)))) .nat

/-- `escapeCrashTerm` is well-typed at `Nat` under `HasTypeNoEscape`. -/
theorem escapeCrashTerm_hasTypeNoEscape : HasTypeNoEscape [] [] escapeCrashTerm .nat := by
  have hpkg : HasTypeNoEscape [.nat] [] escapedBoolPkg (.existsBound .top (.tvar 0)) :=
    HasTypeNoEscape.pack Sub.top HasTypeNoEscape.boolLit
  have hunpack : HasTypeNoEscape [.nat] [] (.unpack escapedBoolPkg (.var 0)) (.tvar 0) :=
    HasTypeNoEscape.unpackNoEscape hpkg (HasTypeNoEscape.var rfl)
  have hsub : Sub [.nat] (.tvar 0) .nat := Sub.tvar (by rfl)
  have hsucc : HasTypeNoEscape [.nat] [] (.succ (.unpack escapedBoolPkg (.var 0))) .nat :=
    HasTypeNoEscape.succ (HasTypeNoEscape.sub hunpack hsub)
  have htlam : HasTypeNoEscape [] []
      (.tlam .nat (.succ (.unpack escapedBoolPkg (.var 0)))) (.allBound .nat .nat) :=
    HasTypeNoEscape.tlam hsucc
  exact HasTypeNoEscape.tapp htlam Sub.refl

/-- `escapeCrashTerm` reduces in two CBV steps to `.succ (.boolLit true)`. -/
theorem escapeCrashTerm_eval : StepStar escapeCrashTerm (.succ (.boolLit true)) := by
  have h : evalCBV 5 escapeCrashTerm = .succ (.boolLit true) := rfl
  rw [← h]
  exact evalCBV_sound 5 escapeCrashTerm

/-- `.succ (.boolLit true)` is **stuck** at runtime (applying `succ` to a `Bool`). -/
theorem succBool_stuck : Stuck (.succ (.boolLit true)) := by
  refine ⟨by simp [IsVal, isVal], ?_⟩
  rintro ⟨t', hs⟩
  cases hs with
  | succCong hinner => exact isVal_no_step (v := .boolLit true) rfl hinner

/-- **Sharpness Counterexample 2a (`cw85_scope_escape_unsound`):** Omitting the existential
scope-escape side condition (`α ∉ FTV(R)`) on `unpack` breaks type soundness immediately:
`escapeCrashTerm` is well-typed at `Nat` under `HasTypeNoEscape` yet steps to the stuck state
`succ true`. -/
theorem cw85_scope_escape_unsound :
    ∃ t t' T, HasTypeNoEscape [] [] t T ∧ StepStar t t' ∧ Stuck t' :=
  ⟨escapeCrashTerm, .succ (.boolLit true), .nat,
   escapeCrashTerm_hasTypeNoEscape, escapeCrashTerm_eval, succBool_stuck⟩

/-- Second broken typing relation `HasTypeBoundEscape` attempting to "repair" existential scope
escape by substituting the existential's upper bound `U` for escaped occurrences of `α`
(`substTy0 U S`) — which STILL fails unsoundly when `α` appears contravariantly in `S`! -/
inductive HasTypeBoundEscape : TyCtx → TermCtx → Term → Ty → Prop where
  | var {Δ : TyCtx} {Γ : TermCtx} {x : Nat} {T : Ty} :
      Γ[x]? = some T → HasTypeBoundEscape Δ Γ (.var x) T
  | natLit {Δ : TyCtx} {Γ : TermCtx} {n : Nat} :
      HasTypeBoundEscape Δ Γ (.natLit n) .nat
  | boolLit {Δ : TyCtx} {Γ : TermCtx} {b : Bool} :
      HasTypeBoundEscape Δ Γ (.boolLit b) .bool
  | ifThen {Δ : TyCtx} {Γ : TermCtx} {c t₁ t₂ : Term} {T : Ty} :
      HasTypeBoundEscape Δ Γ c .bool → HasTypeBoundEscape Δ Γ t₁ T →
      HasTypeBoundEscape Δ Γ t₂ T → HasTypeBoundEscape Δ Γ (.ifThen c t₁ t₂) T
  | lam {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t : Term} :
      HasTypeBoundEscape Δ (S :: Γ) t T → HasTypeBoundEscape Δ Γ (.lam S t) (.arr S T)
  | app {Δ : TyCtx} {Γ : TermCtx} {S T : Ty} {t₁ t₂ : Term} :
      HasTypeBoundEscape Δ Γ t₁ (.arr S T) → HasTypeBoundEscape Δ Γ t₂ S →
      HasTypeBoundEscape Δ Γ (.app t₁ t₂) T
  | pack {Δ : TyCtx} {Γ : TermCtx} {W U B : Ty} {t : Term} :
      Sub Δ W U → HasTypeBoundEscape Δ Γ t (substTy0 W B) →
      HasTypeBoundEscape Δ Γ (.pack W t (.existsBound U B)) (.existsBound U B)
  | unpackBoundEscape {Δ : TyCtx} {Γ : TermCtx} {U B S : Ty} {t₁ t₂ : Term} :
      HasTypeBoundEscape Δ Γ t₁ (.existsBound U B) →
      HasTypeBoundEscape (U :: Δ) (B :: Γ.map (shiftTy 1 0)) t₂ S →
      HasTypeBoundEscape Δ Γ (.unpack t₁ t₂) (substTy0 U S)
  | sub {Δ : TyCtx} {Γ : TermCtx} {t : Term} {S T : Ty} :
      HasTypeBoundEscape Δ Γ t S → Sub Δ S T → HasTypeBoundEscape Δ Γ t T

/-- Existential consumer package `{*Bool, λb:Bool. if b then 1 else 0} as ∃α <: ⊤. (α → Nat)`. -/
def boolConsumerPkg : Term :=
  .pack .bool
    (.lam .bool (.ifThen (.var 0) (.natLit 1) (.natLit 0)))
    (.existsBound .top (.arr (.tvar 0) .nat))

/-- Crash program `(open boolConsumerPkg as {α, f} in f) 0`: substituting the upper bound `⊤` for
contravariant `α` types `f` as `⊤ → Nat`, letting `0 : Nat <: ⊤` flow into `if b then 1 else 0`. -/
def boundEscapeCrashTerm : Term :=
  .app (.unpack boolConsumerPkg (.var 0)) (.natLit 0)

/-- `boundEscapeCrashTerm` is well-typed at `Nat` under `HasTypeBoundEscape`. -/
theorem boundEscapeCrashTerm_hasTypeBoundEscape :
    HasTypeBoundEscape [] [] boundEscapeCrashTerm .nat := by
  have hpkg : HasTypeBoundEscape [] [] boolConsumerPkg (.existsBound .top (.arr (.tvar 0) .nat)) :=
    HasTypeBoundEscape.pack Sub.top
      (HasTypeBoundEscape.lam
        (HasTypeBoundEscape.ifThen (HasTypeBoundEscape.var rfl)
          HasTypeBoundEscape.natLit HasTypeBoundEscape.natLit))
  have hunpack :
      HasTypeBoundEscape [] [] (.unpack boolConsumerPkg (.var 0))
        (substTy0 .top (.arr (.tvar 0) .nat)) :=
    HasTypeBoundEscape.unpackBoundEscape hpkg (HasTypeBoundEscape.var rfl)
  change HasTypeBoundEscape [] [] (.unpack boolConsumerPkg (.var 0)) (.arr .top .nat) at hunpack
  exact HasTypeBoundEscape.app hunpack (HasTypeBoundEscape.sub HasTypeBoundEscape.natLit Sub.top)

/-- `boundEscapeCrashTerm` evaluates in two CBV steps to `.ifThen (.natLit 0) (.natLit 1) (.natLit 0)`. -/
theorem boundEscapeCrashTerm_eval :
    StepStar boundEscapeCrashTerm (.ifThen (.natLit 0) (.natLit 1) (.natLit 0)) := by
  have h : evalCBV 5 boundEscapeCrashTerm = .ifThen (.natLit 0) (.natLit 1) (.natLit 0) := rfl
  rw [← h]
  exact evalCBV_sound 5 boundEscapeCrashTerm

/-- Branching on `natLit 0` (`if 0 then 1 else 0`) is **stuck** at runtime. -/
theorem ifNat_stuck : Stuck (.ifThen (.natLit 0) (.natLit 1) (.natLit 0)) := by
  refine ⟨by simp [IsVal, isVal], ?_⟩
  rintro ⟨t', hs⟩
  cases hs with
  | ifCong hinner => exact isVal_no_step (v := .natLit 0) rfl hinner

/-- **Sharpness Counterexample 2b (`cw85_bound_escape_unsound`):** Even replacing an escaped
existential variable `α` by its upper bound `U` (`substTy0 U S`) breaks type soundness due to
contravariance in `α → Nat`: `boundEscapeCrashTerm` is well-typed at `Nat` under
`HasTypeBoundEscape` yet steps to the stuck state `if 0 then 1 else 0`. -/
theorem cw85_bound_escape_unsound :
    ∃ t t' T, HasTypeBoundEscape [] [] t T ∧ StepStar t t' ∧ Stuck t' :=
  ⟨boundEscapeCrashTerm, .ifThen (.natLit 0) (.natLit 1) (.natLit 0), .nat,
   boundEscapeCrashTerm_hasTypeBoundEscape, boundEscapeCrashTerm_eval, ifNat_stuck⟩

/-! ## Section 5: Kernel-Verified `decide` / `rfl` Witnesses & Unified Flagship Theorem 3 -/

/-- Kernel-verified `rfl` witness suite for Cardelli–Wegner subtyping decisions (width, depth,
permutation, arrow contravariance, rejection of covariant arrow domain, bounded type-variable
promotion, Kernel `F_<:` universal and existential covariance) and concrete CBV execution traces
(bounded-polymorphic record call, Counter ADT traces, and all three crash traces). -/
theorem cw85_kernel_verified_witnesses :
    (decideSub [] Point2DTy Point1DTy = true) ∧
    (decideSub [] (.record [(lblX, Point2DTy)]) (.record [(lblX, Point1DTy)]) = true) ∧
    (decideSub [] (.record [(lblY, .bool), (lblX, .nat)]) Point2DTy = true) ∧
    (decideSub [] (.arr Point1DTy Point2DTy) (.arr Point2DTy Point1DTy) = true) ∧
    (decideSub [] (.arr Point2DTy .bool) (.arr Point1DTy .bool) = false) ∧
    (decideSub [Point1DTy] (.tvar 0) Point1DTy = true) ∧
    (decideSub [] (.allBound Point1DTy Point2DTy) (.allBound Point1DTy Point1DTy) = true) ∧
    (decideSub [] (.existsBound .top Point2DTy) (.existsBound .top Point1DTy) = true) ∧
    (evalCBV 10 boundedPolyCall = .boolLit true) ∧
    (evalCBV 20 (counterClient natCounterPkg) = .natLit 1) ∧
    (evalCBV 20 (counterClient boolCounterPkg) = .natLit 1) ∧
    (evalCBV 20 (counterClient recordCounterPkg) = .natLit 1) ∧
    (evalCBV 5 covCrashTerm = .proj recOnlyX lblY) ∧
    (evalCBV 5 escapeCrashTerm = .succ (.boolLit true)) ∧
    (evalCBV 5 boundEscapeCrashTerm = .ifThen (.natLit 0) (.natLit 1) (.natLit 0)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Flagship Theorem 3 (`cw85_soundness_variance_and_abstraction_theorem`):**
Unified capstone for Cardelli & Wegner (1985) Kernel `F_<:` with structural records and bounded
existentials, combining:
1. Decidable algorithmic subtyping (`algSub_iff_sub`, `decideSub_iff_sub`) and type soundness
   (`cw85_progress`, `cw85_preservation`, `cw85_type_soundness`).
2. Bounded record polymorphism preserving exact subtypes (`checkAndKeep_hasType`,
   `boundedPolyCall_hasType`, `boundedPolyCall_eval`) vs. field loss under simple subtyping
   (`simpleSubtyping_loses_field`).
3. Existential Counter ADT representation hiding (`natCounterPkg_hasType`, `boolCounterPkg_hasType`,
   `recordCounterPkg_hasType`, `counterClient_hasType`) across incomparable hidden representations
   (`nat_bool_incomparable`).
4. Exact sharpness counterexamples proving that BOTH contravariant arrow domains
   (`cw85_covariant_arrow_unsound`) and the existential scope-escape side condition
   (`cw85_scope_escape_unsound`, `cw85_bound_escape_unsound`) are strictly necessary for type
   soundness. -/
theorem cw85_soundness_variance_and_abstraction_theorem :
    (∀ Δ S T, AlgSub Δ S T ↔ Sub Δ S T) ∧
    (∀ Δ S T, decideSub Δ S T = true ↔ Sub Δ S T) ∧
    (∀ t t' T, HasType [] [] t T → StepStar t t' → ¬ Stuck t') ∧
    (HasType [] [] checkAndKeep keepRecordTy ∧
      HasType [] [] boundedPolyCall .bool ∧
      StepStar boundedPolyCall (.boolLit true) ∧
      ¬ Sub [] Point1DTy Point2DTy) ∧
    (HasType [] [] natCounterPkg CounterADT ∧
      HasType [] [] boolCounterPkg CounterADT ∧
      HasType [] [] recordCounterPkg CounterADT ∧
      (∀ pkg, HasType [] [] pkg CounterADT → HasType [] [] (counterClient pkg) .nat) ∧
      StepStar (counterClient natCounterPkg) (.natLit 1) ∧
      StepStar (counterClient boolCounterPkg) (.natLit 1) ∧
      ¬ Sub [] .nat .bool ∧ ¬ Sub [] .bool .nat) ∧
    (∃ t t' T, HasTypeCov [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
    (∃ t t' T, HasTypeNoEscape [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
    (∃ t t' T, HasTypeBoundEscape [] [] t T ∧ StepStar t t' ∧ Stuck t') :=
  ⟨algSub_iff_sub,
   decideSub_iff_sub,
   fun _ _ _ ht hs => cw85_type_soundness ht hs,
   ⟨checkAndKeep_hasType, boundedPolyCall_hasType, boundedPolyCall_eval,
    simpleSubtyping_loses_field⟩,
   ⟨natCounterPkg_hasType, boolCounterPkg_hasType, recordCounterPkg_hasType,
    fun _ h => counterClient_hasType h, natCounter_client_eval, boolCounter_client_eval,
    nat_bool_incomparable.1, nat_bool_incomparable.2⟩,
   cw85_covariant_arrow_unsound,
   cw85_scope_escape_unsound,
   cw85_bound_escape_unsound⟩

end PNP.CW85SoundnessAndVarianceTheorem
