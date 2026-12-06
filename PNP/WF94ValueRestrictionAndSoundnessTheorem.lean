/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WF94RefStoreAndSyntaxCore
import PNP.WF94ProgressPreservationCore

/-!
# Multi-Step Syntactic Type Soundness, Landin's Knot, and Value-Restriction Sharpness

This module establishes the flagship soundness, non-termination, and sharpness theorems for
Andrew K. Wright and Matthias Felleisen, *"A Syntactic Approach to Type Soundness"*,
*Information and Computation* **115**(1):38–94 (November 1994),
`doi:10.1006/inco.1994.1093`.

## Contents

1. **Flagship Theorem 2 — Multi-Step Syntactic Type Soundness (`wf94_preservation_star`,
   `wf94_type_soundness`, `wf94_type_soundness_full`):**
   - Multi-step preservation with monotonic store-typing extension `StoreTyExt st st'`.
   - *"Well-typed programs cannot go wrong"*: every configuration `(e', μ')` reachable from a
     closed well-typed configuration `(e, μ)` satisfies `¬ IsStuck e' μ'` and `¬ IsFaulty e' μ'`,
     and any value outcome inhabits the canonical form of its static type.
   - Positive polymorphic examples (`polyIdUse`, `polyRefClient`) demonstrating that the
     Value Restriction retains full `let`-polymorphism for syntactic values alongside mutable
     reference cells.
2. **Landin's Knot — Failure of Strong and Weak Normalization in Monomorphic STLC+Ref:**
   - Explicit monomorphic typing fragment `HasMonoType` (embedding into `HasType` via
     `hasMonoType_implies_hasType`).
   - Concrete encoding of **Landin's Knot** (`landinKnot := let r = ref (λ x. x) in
     (r := (λ x. (!r) x); (!r) ())`), proved well-typed in monomorphic STLC+Ref
     (`hasMonoType_landinKnot`, `hasType_landinKnot`) yet reaching an exact 2-step reduction
     cycle (`landinLoop_two_step_cycle`), hence failing both strong normalization
     (`landinKnot_not_sn`) and termination (`landinKnot_diverges`) while remaining forever
     fault-free (`landinKnot_never_stuck`).
3. **Flagship Theorem 3 — Sharpness (Unsoundness of Unrestricted Polymorphic `let` With
   Mutable References):**
   - Unrestricted-`let` typing relation `HasTypeUnrestricted` dropping the `IsSyntacticVal`
     side-condition on polymorphic generalization (with `hasType_implies_unrestricted`).
   - Wright & Felleisen's classic **Polymorphic Reference Counterexample**
     `wf94Counterexample := let r = ref (λ x. x) in (r := (λ b. if b then false else true); (!r) 0)`,
     plus the companion `succ`-on-`true` crash `wf94SuccBoolCounterexample`:
     - Both are well-typed under `HasTypeUnrestricted` (`wf94Counterexample_unrestricted_typed`,
       `wf94SuccBoolCounterexample_unrestricted_typed`),
     - Both reduce in finitely many steps to stuck runtime type-error configurations
       (`wf94Counterexample_reaches_stuck`, `wf94SuccBoolCounterexample_reaches_stuck`), proving
       `unrestricted_let_unsound`,
     - Both are cleanly rejected at **every** type `τ` by Value-Restricted `HasType`
       (`wf94Counterexample_rejected_by_value_restriction`,
       `wf94SuccBoolCounterexample_rejected_by_value_restriction`).
4. **Kernel-Verified Concrete Small-Step Traces (`wf94_kernel_verified_traces`):**
   - Exact `rfl`-checked execution traces via `evalFuel` and `evalSteps?` for polymorphic value
     instantiation, heap allocation/mutation/dereference, Landin's knot self-loop, and both
     unrestricted-`let` runtime crashes.

## Prior Art Credit

The syntactic type-soundness theorem, the polymorphic reference counterexample demonstrating
the unsoundness of naive Hindley–Milner `let`-generalization with mutable references, and the
Value Restriction fix are due to Wright and Felleisen (1994, `doi:10.1006/inco.1994.1093`) and
Wright (1995), building on Milner (1978) and Tofte (1990). Landin's knot (encoding general
recursion via backpatching a mutable reference cell) is due to Peter Landin (1964) and appears
in standard accounts such as Pierce (*Types and Programming Languages*). Prior mechanizations
exist in Coq (*Software Foundations*), Isabelle/HOL, and Lean.
-/

namespace PNP.WF94ValueRestrictionAndSoundnessTheorem

open PNP.WF94RefStoreAndSyntaxCore
open PNP.WF94ProgressPreservationCore

/-! ## Section 1: Flagship Theorem 2 — Multi-Step Syntactic Type Soundness -/

/-- **Multi-Step Subject Reduction / Preservation (`wf94_preservation_star`):**
Along any finite small-step trace `(e, μ) ↦* (e', μ')`, closed typing and `StoreWellTyped`
are preserved under a monotonically extended store typing `StoreTyExt st st'`. -/
theorem wf94_preservation_star {st : StoreTy} {e e' : Expr} {μ μ' : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ)
    (hsteps : StepStar (e, μ) (e', μ')) :
    ∃ st' : StoreTy, StoreTyExt st st' ∧ HasType [] st' e' τ ∧ StoreWellTyped st' μ' := by
  generalize hc₁ : (e, μ) = c₁ at hsteps
  generalize hc₂ : (e', μ') = c₂ at hsteps
  induction hsteps generalizing st e μ with
  | refl _ =>
    subst hc₁
    rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
    exact ⟨st, storeTyExt_refl st, ht, hwt⟩
  | @step _ cmid _ hstep _ ih =>
    subst hc₁
    cases cmid with
    | mk em μm =>
      obtain ⟨stm, hext₁, htm, hwtm⟩ := wf94_preservation ht hwt hstep
      obtain ⟨st', hext₂, ht', hwt'⟩ := ih htm hwtm rfl hc₂
      exact ⟨st', storeTyExt_trans hext₁ hext₂, ht', hwt'⟩

/-- **Flagship Theorem 2 — Wright–Felleisen Syntactic Type Soundness (`wf94_type_soundness`):**
*"Well-typed programs cannot go wrong."* If `HasType [] st e τ`, `StoreWellTyped st μ`, and
`(e, μ) ↦* (e', μ')`, then `(e', μ')` is never stuck (`¬ IsStuck e' μ'`). -/
theorem wf94_type_soundness {st : StoreTy} {e e' : Expr} {μ μ' : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ)
    (hsteps : StepStar (e, μ) (e', μ')) : ¬ IsStuck e' μ' := by
  obtain ⟨st', _, ht', hwt'⟩ := wf94_preservation_star ht hwt hsteps
  exact wf94_not_stuck ht' hwt'

/-- **Full Syntactic Type Soundness (`wf94_type_soundness_full`):**
Every configuration reachable from a closed well-typed configuration `(e, μ)` retains a
monotonic store typing `st' ⊇ st`, well-typed expression and store, freedom from stuck and
faulty states, and either is a runtime value or can take a further small step. -/
theorem wf94_type_soundness_full {st : StoreTy} {e e' : Expr} {μ μ' : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ)
    (hsteps : StepStar (e, μ) (e', μ')) :
    ∃ st' : StoreTy,
      StoreTyExt st st' ∧
      HasType [] st' e' τ ∧
      StoreWellTyped st' μ' ∧
      ¬ IsStuck e' μ' ∧
      ¬ IsFaulty e' μ' ∧
      (IsVal e' ∨ CanStep (e', μ')) := by
  obtain ⟨st', hext, ht', hwt'⟩ := wf94_preservation_star ht hwt hsteps
  have hns : ¬ IsStuck e' μ' := wf94_not_stuck ht' hwt'
  have hnf : ¬ IsFaulty e' μ' := fun hf => hns ((isStuck_iff_isFaulty e' μ').mpr hf)
  have hprog : IsVal e' ∨ CanStep (e', μ') := by
    rcases wf94_progress ht' hwt' with hv | ⟨e'', μ'', hs⟩
    · exact Or.inl hv
    · exact Or.inr ⟨(e'', μ''), hs⟩
  exact ⟨st', hext, ht', hwt', hns, hnf, hprog⟩

/-- Closed programs starting from the empty store `[]` never go wrong. -/
theorem wf94_soundness_closed_empty {e e' : Expr} {μ' : Store} {τ : Ty}
    (ht : HasType [] [] e τ) (hsteps : StepStar (e, []) (e', μ')) : ¬ IsStuck e' μ' :=
  wf94_type_soundness ht storeWellTyped_nil hsteps

/-- If a closed well-typed `Nat` program evaluates to a value `v`, then `v` is a `natLit`. -/
theorem wf94_eval_nat_canonical {st : StoreTy} {e v : Expr} {μ μ' : Store}
    (ht : HasType [] st e .nat) (hwt : StoreWellTyped st μ)
    (hsteps : StepStar (e, μ) (v, μ')) (hv : IsVal v) :
    ∃ n : Nat, v = .natLit n := by
  obtain ⟨_, _, htv, _⟩ := wf94_preservation_star ht hwt hsteps
  exact canonical_nat hv htv

/-- If a closed well-typed `Bool` program evaluates to a value `v`, then `v` is a `boolLit`. -/
theorem wf94_eval_bool_canonical {st : StoreTy} {e v : Expr} {μ μ' : Store}
    (ht : HasType [] st e .bool) (hwt : StoreWellTyped st μ)
    (hsteps : StepStar (e, μ) (v, μ')) (hv : IsVal v) :
    ∃ b : Bool, v = .boolLit b := by
  obtain ⟨_, _, htv, _⟩ := wf94_preservation_star ht hwt hsteps
  exact canonical_bool hv htv

/-- If a closed well-typed `Unit` program evaluates to a value `v`, then `v = .unitLit`. -/
theorem wf94_eval_unit_canonical {st : StoreTy} {e v : Expr} {μ μ' : Store}
    (ht : HasType [] st e .unit) (hwt : StoreWellTyped st μ)
    (hsteps : StepStar (e, μ) (v, μ')) (hv : IsVal v) :
    v = .unitLit := by
  obtain ⟨_, _, htv, _⟩ := wf94_preservation_star ht hwt hsteps
  exact canonical_unit hv htv

/-! ### Positive Examples Under the Value Restriction -/

/-- Polymorphic identity function `λ x. x`. -/
def idFn : Expr := .lam (.var 0)

/-- Polymorphic value-restriction test: `let id = λ x. x in (id true; id 0)`, instantiating
`id` at both `Bool` and `Nat`. -/
def polyIdUse : Expr :=
  .letE idFn (seqE (.app (.var 0) (.boolLit true)) (.app (.var 0) (.natLit 0)))

/-- Polymorphic identity combined with a mutable cell:
`let id = λ x. x in let r = ref 0 in (r := succ (id (!r)); id (!r))`. -/
def polyRefClient : Expr :=
  .letE idFn
    (.letE (.ref (.natLit 0))
      (seqE
        (.assign (.var 0) (.succ (.app (.var 1) (.deref (.var 0)))))
        (.app (.var 1) (.deref (.var 0)))))

/-- `idFn = λ x. x` has type `τ → τ` in any context and store typing. -/
theorem hasType_idFn (Γ : Ctx) (st : StoreTy) (τ : Ty) :
    HasType Γ st idFn (.arr τ τ) := by
  apply HasType.lam
  have h := HasType.var (Γ := TyScheme.mono τ :: Γ) (st := st) (x := 0)
    (sc := TyScheme.mono τ) (ts := []) rfl rfl
  simpa [instScheme_mono] using h

/-- `polyIdUse` is well-typed at `Nat` under Value-Restricted `HasType`. -/
theorem hasType_polyIdUse : HasType [] [] polyIdUse .nat := by
  unfold polyIdUse
  apply HasType.letVal (k := 1) (τ₁ := .arr (.tvar 0) (.tvar 0)) rfl
  · exact hasType_idFn _ _ (.tvar 0)
  · apply hasType_seqE
    · have hidBool : HasType [⟨1, .arr (.tvar 0) (.tvar 0)⟩] [] (.var 0) (.arr .bool .bool) := by
        exact HasType.var (x := 0) (sc := ⟨1, .arr (.tvar 0) (.tvar 0)⟩) (ts := [.bool]) rfl rfl
      exact .app hidBool (.boolLit true)
    · have hidNat : HasType [⟨1, .arr (.tvar 0) (.tvar 0)⟩] [] (.var 0) (.arr .nat .nat) := by
        exact HasType.var (x := 0) (sc := ⟨1, .arr (.tvar 0) (.tvar 0)⟩) (ts := [.nat]) rfl rfl
      exact .app hidNat (.natLit 0)

/-- `polyRefClient` is well-typed at `Nat` under Value-Restricted `HasType`. -/
theorem hasType_polyRefClient : HasType [] [] polyRefClient .nat := by
  unfold polyRefClient
  apply HasType.letVal (k := 1) (τ₁ := .arr (.tvar 0) (.tvar 0)) rfl
  · exact hasType_idFn _ _ (.tvar 0)
  · apply HasType.letMono (τ₁ := .ref .nat) (.ref (.natLit 0))
    have hr : HasType [TyScheme.mono (.ref .nat), ⟨1, .arr (.tvar 0) (.tvar 0)⟩] []
        (.var 0) (.ref .nat) := by
      have h := HasType.var
        (Γ := [TyScheme.mono (.ref .nat), ⟨1, .arr (.tvar 0) (.tvar 0)⟩])
        (st := []) (x := 0) (sc := TyScheme.mono (.ref .nat)) (ts := []) rfl rfl
      simpa [instScheme_mono] using h
    have hidNat : HasType [TyScheme.mono (.ref .nat), ⟨1, .arr (.tvar 0) (.tvar 0)⟩] []
        (.var 1) (.arr .nat .nat) :=
      HasType.var (x := 1) (sc := ⟨1, .arr (.tvar 0) (.tvar 0)⟩) (ts := [.nat]) rfl rfl
    apply hasType_seqE
    · exact .assign hr (.succ (.app hidNat (.deref hr)))
    · exact .app hidNat (.deref hr)

/-! ## Section 2: Landin's Knot — Non-Termination in Monomorphic STLC+Ref -/

/-- Purely monomorphic STLC+References typing judgment `HasMonoType Γ st e τ` (no polymorphic
`let`-generalization; contexts store plain monotypes `List Ty`). -/
inductive HasMonoType : List Ty → StoreTy → Expr → Ty → Prop where
  -- Monomorphic variable lookup.
  | var {Γ : List Ty} {st : StoreTy} {x : Nat} {τ : Ty} :
      Γ[x]? = some τ →
      HasMonoType Γ st (.var x) τ
  -- Unit literal.
  | unitLit {Γ : List Ty} {st : StoreTy} :
      HasMonoType Γ st .unitLit .unit
  -- Boolean literal.
  | boolLit {Γ : List Ty} {st : StoreTy} (b : Bool) :
      HasMonoType Γ st (.boolLit b) .bool
  -- Natural literal.
  | natLit {Γ : List Ty} {st : StoreTy} (n : Nat) :
      HasMonoType Γ st (.natLit n) .nat
  -- Successor.
  | succ {Γ : List Ty} {st : StoreTy} {e : Expr} :
      HasMonoType Γ st e .nat →
      HasMonoType Γ st (.succ e) .nat
  -- Abstraction.
  | lam {Γ : List Ty} {st : StoreTy} {body : Expr} {τ₁ τ₂ : Ty} :
      HasMonoType (τ₁ :: Γ) st body τ₂ →
      HasMonoType Γ st (.lam body) (.arr τ₁ τ₂)
  -- Application.
  | app {Γ : List Ty} {st : StoreTy} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasMonoType Γ st e₁ (.arr τ₁ τ₂) →
      HasMonoType Γ st e₂ τ₁ →
      HasMonoType Γ st (.app e₁ e₂) τ₂
  -- Conditional.
  | ifE {Γ : List Ty} {st : StoreTy} {c t f : Expr} {τ : Ty} :
      HasMonoType Γ st c .bool →
      HasMonoType Γ st t τ →
      HasMonoType Γ st f τ →
      HasMonoType Γ st (.ifE c t f) τ
  -- Allocation.
  | ref {Γ : List Ty} {st : StoreTy} {e : Expr} {τ : Ty} :
      HasMonoType Γ st e τ →
      HasMonoType Γ st (.ref e) (.ref τ)
  -- Dereference.
  | deref {Γ : List Ty} {st : StoreTy} {e : Expr} {τ : Ty} :
      HasMonoType Γ st e (.ref τ) →
      HasMonoType Γ st (.deref e) τ
  -- Assignment.
  | assign {Γ : List Ty} {st : StoreTy} {e₁ e₂ : Expr} {τ : Ty} :
      HasMonoType Γ st e₁ (.ref τ) →
      HasMonoType Γ st e₂ τ →
      HasMonoType Γ st (.assign e₁ e₂) .unit
  -- Store location.
  | loc {Γ : List Ty} {st : StoreTy} {ℓ : Nat} {τ : Ty} :
      st[ℓ]? = some τ →
      HasMonoType Γ st (.loc ℓ) (.ref τ)
  -- Monomorphic `let`.
  | letMono {Γ : List Ty} {st : StoreTy} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasMonoType Γ st e₁ τ₁ →
      HasMonoType (τ₁ :: Γ) st e₂ τ₂ →
      HasMonoType Γ st (.letE e₁ e₂) τ₂

/-- Every monomorphic STLC+Ref derivation embeds faithfully into Value-Restricted `HasType`. -/
theorem hasMonoType_implies_hasType {Γ : List Ty} {st : StoreTy} {e : Expr} {τ : Ty}
    (ht : HasMonoType Γ st e τ) : HasType (Γ.map TyScheme.mono) st e τ := by
  induction ht with
  | @var Γ st x τ hx =>
    have hx' : (Γ.map TyScheme.mono)[x]? = some (TyScheme.mono τ) := by
      simp [hx]
    have hv := HasType.var (st := st) hx' (ts := []) rfl
    simpa [instScheme_mono] using hv
  | unitLit => exact .unitLit
  | boolLit b => exact .boolLit b
  | natLit n => exact .natLit n
  | succ _ ih => exact .succ ih
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | ifE _ _ _ ihc iht ihf => exact .ifE ihc iht ihf
  | ref _ ih => exact .ref ih
  | deref _ ih => exact .deref ih
  | assign _ _ ih₁ ih₂ => exact .assign ih₁ ih₂
  | loc hℓ => exact .loc hℓ
  | letMono _ _ ih₁ ih₂ => exact .letMono ih₁ ih₂

/-- Strong normalization predicate on configurations via well-founded accessibility under
reverse small-step reduction. -/
def SNConfig (c : Config) : Prop :=
  Acc (fun c' c => Step c c') c

/-- Weak normalization / termination predicate: `c` evaluates in finitely many steps to some
runtime value `(v, μ')`. -/
def Terminates (c : Config) : Prop :=
  ∃ (v : Expr) (μ' : Store), IsVal v ∧ StepStar c (v, μ')

/-- Strong normalization is preserved forward along multi-step reduction `StepStar`. -/
theorem snConfig_stepStar {c₁ c₂ : Config} (hsn : SNConfig c₁) (hs : StepStar c₁ c₂) :
    SNConfig c₂ := by
  induction hs with
  | refl _ => exact hsn
  | step hstep _ ih =>
    cases hsn with
    | intro _ hnext => exact ih (hnext _ hstep)

/-- Any 2-step reduction cycle fails strong normalization (`¬ SNConfig`). -/
theorem not_snConfig_of_cycle {c₁ c₂ : Config} (h₁ : Step c₁ c₂) (h₂ : Step c₂ c₁) :
    ¬ SNConfig c₁ := by
  have aux : ∀ c : Config, SNConfig c → c ≠ c₁ ∧ c ≠ c₂ := by
    intro c hacc
    induction hacc with
    | intro c _ ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        exact (ih c₂ h₁).2 rfl
      · subst h
        exact (ih c₁ h₂).1 rfl
  intro h
  exact (aux c₁ h).1 rfl

/-- Any 2-step reduction cycle on non-value expressions fails termination (`¬ Terminates`). -/
theorem not_terminates_of_cycle {c₁ c₂ : Config}
    (h₁ : Step c₁ c₂) (h₂ : Step c₂ c₁)
    (hnv₁ : ¬ IsVal c₁.1) (hnv₂ : ¬ IsVal c₂.1) :
    ¬ Terminates c₁ := by
  rintro ⟨v, μ', hv, hstar⟩
  have aux : ∀ (c c_end : Config), StepStar c c_end →
      c_end = (v, μ') → (c = c₁ ∨ c = c₂) → False := by
    intro c c_end hs
    induction hs with
    | refl _ =>
      rintro rfl (rfl | rfl)
      · exact hnv₁ hv
      · exact hnv₂ hv
    | step hstep _ ih =>
      rintro rfl (rfl | rfl)
      · have heq := step_deterministic hstep h₁
        exact ih rfl (Or.inr heq)
      · have heq := step_deterministic hstep h₂
        exact ih rfl (Or.inl heq)
  exact aux c₁ (v, μ') hstar rfl (Or.inl rfl)

/-- Deterministic prefix forwarding: if `c₁` reaches `c₂` in `n` steps and also reaches a value
`(v, μ')`, then `c₂` must also reach `(v, μ')`. -/
theorem stepStar_after_stepN {n : Nat} {c₁ c₂ : Config} {v : Expr} {μ' : Store}
    (hn : StepN n c₁ c₂) (hv : IsVal v) (hstar : StepStar c₁ (v, μ')) :
    StepStar c₂ (v, μ') := by
  induction hn with
  | zero _ => exact hstar
  | succ hstep _ ih =>
    cases hstar with
    | refl _ => exact False.elim (value_no_step hv hstep)
    | step hstep' hrest =>
      have heq := step_deterministic hstep hstep'
      subst heq
      exact ih hrest

/-- Body of Landin's knot with `r` bound at de Bruijn index `0`:
`(r := (λ x. (!r) x); (!r) ())`. -/
def landinKnotBody : Expr :=
  seqE (.assign (.var 0) (.lam (.app (.deref (.var 1)) (.var 0))))
       (.app (.deref (.var 0)) .unitLit)

/-- **Landin's Knot (`landinKnot`):**
`let r = ref (λ x. x) in (r := (λ x. (!r) x); (!r) ())`.
Encodes non-terminating recursion purely via mutable reference backpatching. -/
def landinKnot : Expr :=
  .letE (.ref idFn) landinKnotBody

/-- Self-referential closure stored at location `0` after backpatching: `λ x. (!(loc 0)) x`. -/
def landinKnotFn : Expr :=
  .lam (.app (.deref (.loc 0)) (.var 0))

/-- Looping call expression `(!(loc 0)) ()`. -/
def landinLoopExpr : Expr :=
  .app (.deref (.loc 0)) .unitLit

/-- Intermediate application expression `(λ x. (!(loc 0)) x) ()`. -/
def landinMidExpr : Expr :=
  .app landinKnotFn .unitLit

/-- Heap containing the backpatched closure `[λ x. (!(loc 0)) x]`. -/
def landinLoopStore : Store :=
  [landinKnotFn]

/-- `landinKnot` is well-typed at `Unit` even in purely monomorphic STLC+Ref (`HasMonoType`). -/
theorem hasMonoType_landinKnot : HasMonoType [] [] landinKnot .unit := by
  unfold landinKnot landinKnotBody seqE idFn
  apply HasMonoType.letMono (τ₁ := .ref (.arr .unit .unit))
  · exact .ref (.lam (.var rfl))
  · apply HasMonoType.letMono (τ₁ := .unit)
    · apply HasMonoType.assign (τ := .arr .unit .unit) (.var rfl)
      exact .lam (.app (.deref (.var rfl)) (.var rfl))
    · exact .app (.deref (.var rfl)) .unitLit

/-- `landinKnot` is well-typed at `Unit` under Value-Restricted `HasType`. -/
theorem hasType_landinKnot : HasType [] [] landinKnot .unit :=
  hasMonoType_implies_hasType hasMonoType_landinKnot

/-- Kernel-checked 4-step trace from `(landinKnot, [])` to `(landinLoopExpr, landinLoopStore)`. -/
theorem trace_landinKnot_reach :
    evalSteps? 4 (landinKnot, []) = some (landinLoopExpr, landinLoopStore) := by decide

/-- Kernel-checked step 1 of the Landin's knot loop: `(!(loc 0)) () ↦ (λ x. (!(loc 0)) x) ()`. -/
theorem trace_landinLoop_step1 :
    stepDet? (landinLoopExpr, landinLoopStore) = some (landinMidExpr, landinLoopStore) := by decide

/-- Kernel-checked step 2 of the Landin's knot loop: `(λ x. (!(loc 0)) x) () ↦ (!(loc 0)) ()`. -/
theorem trace_landinLoop_step2 :
    stepDet? (landinMidExpr, landinLoopStore) = some (landinLoopExpr, landinLoopStore) := by decide

/-- Kernel-checked 2-step cycle `evalSteps? 2 landinLoop = some landinLoop`. -/
theorem trace_landinLoop_cycle :
    evalSteps? 2 (landinLoopExpr, landinLoopStore) = some (landinLoopExpr, landinLoopStore) := by
  decide

/-- `(landinKnot, [])` reaches `(landinLoopExpr, landinLoopStore)` in exactly 4 small steps. -/
theorem landinKnot_reaches_loop_stepN :
    StepN 4 (landinKnot, []) (landinLoopExpr, landinLoopStore) :=
  evalSteps?_sound trace_landinKnot_reach

/-- `(landinKnot, [])` reaches `(landinLoopExpr, landinLoopStore)` under `StepStar`. -/
theorem landinKnot_reaches_loop :
    StepStar (landinKnot, []) (landinLoopExpr, landinLoopStore) :=
  stepN_implies_stepStar landinKnot_reaches_loop_stepN

/-- `(landinLoopExpr, landinLoopStore)` executes an exact 2-step cycle back to itself. -/
theorem landinLoop_two_step_cycle :
    StepN 2 (landinLoopExpr, landinLoopStore) (landinLoopExpr, landinLoopStore) :=
  evalSteps?_sound trace_landinLoop_cycle

/-- **Failure of Strong Normalization with Mutable References (`landinKnot_not_sn`):**
Even though `landinKnot` is well-typed in monomorphic STLC+Ref, `(landinKnot, [])` is NOT
strongly normalizing. -/
theorem landinKnot_not_sn : ¬ SNConfig (landinKnot, []) := by
  intro hsn
  have hloopSN : SNConfig (landinLoopExpr, landinLoopStore) :=
    snConfig_stepStar hsn landinKnot_reaches_loop
  have hs1 : Step (landinLoopExpr, landinLoopStore) (landinMidExpr, landinLoopStore) :=
    (stepDet?_eq_some_iff _ _).mp trace_landinLoop_step1
  have hs2 : Step (landinMidExpr, landinLoopStore) (landinLoopExpr, landinLoopStore) :=
    (stepDet?_eq_some_iff _ _).mp trace_landinLoop_step2
  exact not_snConfig_of_cycle hs1 hs2 hloopSN

/-- **Divergence / Failure of Weak Normalization (`landinKnot_diverges`):**
`(landinKnot, [])` never evaluates to any runtime value. -/
theorem landinKnot_diverges : ¬ Terminates (landinKnot, []) := by
  rintro ⟨v, μ', hv, hstar⟩
  have hloopTerm : Terminates (landinLoopExpr, landinLoopStore) :=
    ⟨v, μ', hv, stepStar_after_stepN landinKnot_reaches_loop_stepN hv hstar⟩
  have hs1 : Step (landinLoopExpr, landinLoopStore) (landinMidExpr, landinLoopStore) :=
    (stepDet?_eq_some_iff _ _).mp trace_landinLoop_step1
  have hs2 : Step (landinMidExpr, landinLoopStore) (landinLoopExpr, landinLoopStore) :=
    (stepDet?_eq_some_iff _ _).mp trace_landinLoop_step2
  exact not_terminates_of_cycle hs1 hs2 (by simp [IsVal, isVal, landinLoopExpr])
    (by simp [IsVal, isVal, landinMidExpr]) hloopTerm

/-- Despite diverging, Landin's knot never gets stuck: syntactic type soundness holds cleanly
even when normalization fails. -/
theorem landinKnot_never_stuck {e' : Expr} {μ' : Store}
    (hsteps : StepStar (landinKnot, []) (e', μ')) : ¬ IsStuck e' μ' :=
  wf94_soundness_closed_empty hasType_landinKnot hsteps

/-! ## Section 3: Flagship Theorem 3 — Sharpness (Unsoundness Without Value Restriction) -/

/-- Unrestricted polymorphic-`let` typing relation `HasTypeUnrestricted Γ st e τ`: identical to
`HasType` except `letPoly` drops the `IsSyntacticVal e₁` side-condition, permitting
generalization of effectful expressions such as `ref (λ x. x)`. -/
inductive HasTypeUnrestricted : Ctx → StoreTy → Expr → Ty → Prop where
  -- Polymorphic variable lookup with scheme instantiation.
  | var {Γ : Ctx} {st : StoreTy} {x : Nat} {sc : TyScheme} {ts : List Ty} :
      Γ[x]? = some sc →
      ts.length = sc.quant →
      HasTypeUnrestricted Γ st (.var x) (instScheme sc ts)
  -- Unit literal.
  | unitLit {Γ : Ctx} {st : StoreTy} :
      HasTypeUnrestricted Γ st .unitLit .unit
  -- Boolean literal.
  | boolLit {Γ : Ctx} {st : StoreTy} (b : Bool) :
      HasTypeUnrestricted Γ st (.boolLit b) .bool
  -- Natural literal.
  | natLit {Γ : Ctx} {st : StoreTy} (n : Nat) :
      HasTypeUnrestricted Γ st (.natLit n) .nat
  -- Successor.
  | succ {Γ : Ctx} {st : StoreTy} {e : Expr} :
      HasTypeUnrestricted Γ st e .nat →
      HasTypeUnrestricted Γ st (.succ e) .nat
  -- Abstraction.
  | lam {Γ : Ctx} {st : StoreTy} {body : Expr} {τ₁ τ₂ : Ty} :
      HasTypeUnrestricted (TyScheme.mono τ₁ :: Γ) st body τ₂ →
      HasTypeUnrestricted Γ st (.lam body) (.arr τ₁ τ₂)
  -- Application.
  | app {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeUnrestricted Γ st e₁ (.arr τ₁ τ₂) →
      HasTypeUnrestricted Γ st e₂ τ₁ →
      HasTypeUnrestricted Γ st (.app e₁ e₂) τ₂
  -- Conditional.
  | ifE {Γ : Ctx} {st : StoreTy} {c t f : Expr} {τ : Ty} :
      HasTypeUnrestricted Γ st c .bool →
      HasTypeUnrestricted Γ st t τ →
      HasTypeUnrestricted Γ st f τ →
      HasTypeUnrestricted Γ st (.ifE c t f) τ
  -- Allocation.
  | ref {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty} :
      HasTypeUnrestricted Γ st e τ →
      HasTypeUnrestricted Γ st (.ref e) (.ref τ)
  -- Dereference.
  | deref {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty} :
      HasTypeUnrestricted Γ st e (.ref τ) →
      HasTypeUnrestricted Γ st (.deref e) τ
  -- Assignment.
  | assign {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {τ : Ty} :
      HasTypeUnrestricted Γ st e₁ (.ref τ) →
      HasTypeUnrestricted Γ st e₂ τ →
      HasTypeUnrestricted Γ st (.assign e₁ e₂) .unit
  -- Store location.
  | loc {Γ : Ctx} {st : StoreTy} {ℓ : Nat} {τ : Ty} :
      st[ℓ]? = some τ →
      HasTypeUnrestricted Γ st (.loc ℓ) (.ref τ)
  -- Unrestricted polymorphic `let` WITHOUT the `IsSyntacticVal e₁` Value Restriction.
  | letPoly {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {k : Nat} {τ₁ τ₂ : Ty} :
      HasTypeUnrestricted (shiftCtx k Γ) (shiftStoreTy k st) e₁ τ₁ →
      HasTypeUnrestricted (⟨k, τ₁⟩ :: Γ) st e₂ τ₂ →
      HasTypeUnrestricted Γ st (.letE e₁ e₂) τ₂

/-- Every Value-Restricted `HasType` derivation is valid in `HasTypeUnrestricted`. -/
theorem hasType_implies_unrestricted {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty}
    (ht : HasType Γ st e τ) : HasTypeUnrestricted Γ st e τ := by
  induction ht with
  | var hx hlen => exact .var hx hlen
  | unitLit => exact .unitLit
  | boolLit b => exact .boolLit b
  | natLit n => exact .natLit n
  | succ _ ih => exact .succ ih
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | ifE _ _ _ ihc iht ihf => exact .ifE ihc iht ihf
  | ref _ ih => exact .ref ih
  | deref _ ih => exact .deref ih
  | assign _ _ ih₁ ih₂ => exact .assign ih₁ ih₂
  | loc hℓ => exact .loc hℓ
  | letVal _ _ _ ih₁ ih₂ => exact .letPoly ih₁ ih₂
  | @letMono Γ' st' e₁ _ τ₁ _ _ _ ih₁ ih₂ =>
    have ih₁' : HasTypeUnrestricted (shiftCtx 0 Γ') (shiftStoreTy 0 st') e₁ τ₁ := by
      simpa using ih₁
    exact .letPoly ih₁' ih₂

/-- Boolean negation function `λ b. if b then false else true`. -/
def wf94NotFn : Expr :=
  .lam (.ifE (.var 0) (.boolLit false) (.boolLit true))

/-- **Wright & Felleisen (1994) Polymorphic Reference Counterexample (`wf94Counterexample`):**
`let r = ref (λ x. x) in (r := (λ b. if b then false else true); (!r) 0)`.
Under unrestricted `let`-generalization, `r` gets type `∀ α. Ref (α → α)`, allowing a `Bool → Bool`
function to be written into `r` and subsequently called on `0 : Nat`, crashing on `if 0 then ...`. -/
def wf94Counterexample : Expr :=
  .letE (.ref idFn)
    (seqE (.assign (.var 0) wf94NotFn)
          (.app (.deref (.var 0)) (.natLit 0)))

/-- The stuck runtime-error expression reached by `wf94Counterexample`: `if 0 then false else true`. -/
def wf94StuckExpr : Expr :=
  .ifE (.natLit 0) (.boolLit false) (.boolLit true)

/-- **Counterexample Part 1 (`wf94Counterexample_unrestricted_typed`):**
Without the Value Restriction, `wf94Counterexample` is well-typed at `Nat`. -/
theorem wf94Counterexample_unrestricted_typed :
    HasTypeUnrestricted [] [] wf94Counterexample .nat := by
  unfold wf94Counterexample seqE idFn wf94NotFn
  apply HasTypeUnrestricted.letPoly (k := 1) (τ₁ := .ref (.arr (.tvar 0) (.tvar 0)))
  · apply HasTypeUnrestricted.ref
    apply HasTypeUnrestricted.lam
    have h := HasTypeUnrestricted.var
      (Γ := TyScheme.mono (.tvar 0) :: shiftCtx 1 []) (st := shiftStoreTy 1 [])
      (x := 0) (sc := TyScheme.mono (.tvar 0)) (ts := []) rfl rfl
    simpa [instScheme_mono] using h
  · apply HasTypeUnrestricted.letPoly (k := 0) (τ₁ := .unit)
    · simp only [shiftCtx_zero, shiftStoreTy_zero]
      have hrBool : HasTypeUnrestricted [⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
          (.var 0) (.ref (.arr .bool .bool)) :=
        HasTypeUnrestricted.var (x := 0) (sc := ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩)
          (ts := [.bool]) rfl rfl
      have hnot : HasTypeUnrestricted [⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
          (.lam (.ifE (.var 0) (.boolLit false) (.boolLit true))) (.arr .bool .bool) := by
        apply HasTypeUnrestricted.lam
        have hb : HasTypeUnrestricted
            [TyScheme.mono .bool, ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
            (.var 0) .bool := by
          have h := HasTypeUnrestricted.var
            (Γ := [TyScheme.mono .bool, ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩])
            (st := []) (x := 0) (sc := TyScheme.mono .bool) (ts := []) rfl rfl
          simpa [instScheme_mono] using h
        exact .ifE hb (.boolLit false) (.boolLit true)
      exact .assign hrBool hnot
    · have hrNat : HasTypeUnrestricted
          [TyScheme.mono .unit, ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
          (.var 1) (.ref (.arr .nat .nat)) :=
        HasTypeUnrestricted.var (x := 1) (sc := ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩)
          (ts := [.nat]) rfl rfl
      exact .app (.deref hrNat) (.natLit 0)

/-- Kernel-verified crash trace for `wf94Counterexample` reaching `(wf94StuckExpr, [wf94NotFn])`. -/
theorem trace_wf94Counterexample_crash :
    evalFuel 10 (wf94Counterexample, []) = (wf94StuckExpr, [wf94NotFn]) ∧
    stepDet? (wf94StuckExpr, [wf94NotFn]) = none ∧
    isVal wf94StuckExpr = false :=
  ⟨by decide, rfl, rfl⟩

/-- **Counterexample Part 2 (`wf94Counterexample_reaches_stuck`):**
`(wf94Counterexample, [])` reduces in finitely many small steps to the faulty stuck state
`(if 0 then false else true, [wf94NotFn])`, witnessing a genuine runtime type crash! -/
theorem wf94Counterexample_reaches_stuck :
    StepStar (wf94Counterexample, []) (wf94StuckExpr, [wf94NotFn]) ∧
    IsStuck wf94StuckExpr [wf94NotFn] ∧
    IsFaulty wf94StuckExpr [wf94NotFn] := by
  have hstar : StepStar (wf94Counterexample, []) (wf94StuckExpr, [wf94NotFn]) := by
    have h := evalFuel_sound 10 (wf94Counterexample, [])
    rw [trace_wf94Counterexample_crash.1] at h
    exact h
  have hfault : IsFaulty wf94StuckExpr [wf94NotFn] :=
    ⟨.hole, wf94StuckExpr, rfl, rfl, .badIf rfl (fun _ h => by cases h)⟩
  have hstuck : IsStuck wf94StuckExpr [wf94NotFn] :=
    (isStuck_iff_isFaulty _ _).mpr hfault
  exact ⟨hstar, hstuck, hfault⟩

/-- Helper inversion for a `HasType` variable lookup at index `0` or `1` with monomorphic schemes. -/
private theorem hasType_var_inv {Γ : Ctx} {st : StoreTy} {x : Nat} {τ : Ty}
    (ht : HasType Γ st (.var x) τ) :
    ∃ (sc : TyScheme) (ts : List Ty),
      Γ[x]? = some sc ∧ ts.length = sc.quant ∧ instScheme sc ts = τ := by
  generalize he : Expr.var x = e at ht
  cases ht with
  | var hx hlen =>
    cases he
    exact ⟨_, _, hx, hlen, rfl⟩
  | _ => cases he

/-- **Counterexample Part 3 (`wf94Counterexample_rejected_by_value_restriction`):**
Under Value-Restricted `HasType`, `wf94Counterexample` is **untypable at every type `τ`**
(in particular `¬ HasType [] [] wf94Counterexample .nat`). -/
theorem wf94Counterexample_rejected_by_value_restriction (τ : Ty) :
    ¬ HasType [] [] wf94Counterexample τ := by
  intro ht
  unfold wf94Counterexample seqE wf94NotFn at ht
  cases ht with
  | letVal hv _ _ => cases hv
  | @letMono _ _ _ _ τ₁ _ _ hbody =>
    cases hbody with
    | letVal hv _ _ => cases hv
    | @letMono _ _ _ _ τu _ hAssign hApp =>
      cases hAssign with
      | @assign _ _ _ _ τcell hvar0 hnot =>
        obtain ⟨sc0, ts0, hx0, hlen0, heq0⟩ := hasType_var_inv hvar0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx0
        subst hx0
        cases ts0 with
        | cons _ _ => simp at hlen0
        | nil =>
          simp only [instScheme_mono] at heq0
          cases hnot with
          | @lam _ _ _ τb τc hif =>
            cases hif with
            | ifE hc hfalse _ =>
              cases hfalse
              obtain ⟨scb, tsb, hxb, hlenb, heqb⟩ := hasType_var_inv hc
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hxb
              subst hxb
              cases tsb with
              | cons _ _ => simp at hlenb
              | nil =>
                simp only [instScheme_mono] at heqb
                subst heqb
                cases hApp with
                | @app _ _ _ _ τarg _ hderef hzero =>
                  cases hzero
                  cases hderef with
                  | deref hvar1 =>
                    obtain ⟨sc1, ts1, hx1, hlen1, heq1⟩ := hasType_var_inv hvar1
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.some.injEq] at hx1
                    subst hx1
                    cases ts1 with
                    | cons _ _ => simp at hlen1
                    | nil =>
                      simp only [instScheme_mono] at heq1
                      rw [heq0] at heq1
                      cases heq1

/-- Companion successor function `λ n. succ n`. -/
def wf94SuccFn : Expr :=
  .lam (.succ (.var 0))

/-- Companion polymorphic reference counterexample crashing on `succ true`:
`let r = ref (λ x. x) in (r := (λ n. succ n); (!r) true)`. -/
def wf94SuccBoolCounterexample : Expr :=
  .letE (.ref idFn)
    (seqE (.assign (.var 0) wf94SuccFn)
          (.app (.deref (.var 0)) (.boolLit true)))

/-- Stuck expression `succ true` reached by `wf94SuccBoolCounterexample`. -/
def wf94SuccBoolStuckExpr : Expr :=
  .succ (.boolLit true)

/-- Without the Value Restriction, `wf94SuccBoolCounterexample` is well-typed at `Bool`. -/
theorem wf94SuccBoolCounterexample_unrestricted_typed :
    HasTypeUnrestricted [] [] wf94SuccBoolCounterexample .bool := by
  unfold wf94SuccBoolCounterexample seqE idFn wf94SuccFn
  apply HasTypeUnrestricted.letPoly (k := 1) (τ₁ := .ref (.arr (.tvar 0) (.tvar 0)))
  · apply HasTypeUnrestricted.ref
    apply HasTypeUnrestricted.lam
    have h := HasTypeUnrestricted.var
      (Γ := TyScheme.mono (.tvar 0) :: shiftCtx 1 []) (st := shiftStoreTy 1 [])
      (x := 0) (sc := TyScheme.mono (.tvar 0)) (ts := []) rfl rfl
    simpa [instScheme_mono] using h
  · apply HasTypeUnrestricted.letPoly (k := 0) (τ₁ := .unit)
    · simp only [shiftCtx_zero, shiftStoreTy_zero]
      have hrNat : HasTypeUnrestricted [⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
          (.var 0) (.ref (.arr .nat .nat)) :=
        HasTypeUnrestricted.var (x := 0) (sc := ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩)
          (ts := [.nat]) rfl rfl
      have hsucc : HasTypeUnrestricted [⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
          (.lam (.succ (.var 0))) (.arr .nat .nat) := by
        apply HasTypeUnrestricted.lam
        have hn : HasTypeUnrestricted
            [TyScheme.mono .nat, ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
            (.var 0) .nat := by
          have h := HasTypeUnrestricted.var
            (Γ := [TyScheme.mono .nat, ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩])
            (st := []) (x := 0) (sc := TyScheme.mono .nat) (ts := []) rfl rfl
          simpa [instScheme_mono] using h
        exact .succ hn
      exact .assign hrNat hsucc
    · have hrBool : HasTypeUnrestricted
          [TyScheme.mono .unit, ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩] []
          (.var 1) (.ref (.arr .bool .bool)) :=
        HasTypeUnrestricted.var (x := 1) (sc := ⟨1, .ref (.arr (.tvar 0) (.tvar 0))⟩)
          (ts := [.bool]) rfl rfl
      exact .app (.deref hrBool) (.boolLit true)

/-- Kernel-verified crash trace for `wf94SuccBoolCounterexample` reaching `succ true`. -/
theorem trace_wf94SuccBool_crash :
    evalFuel 10 (wf94SuccBoolCounterexample, []) = (wf94SuccBoolStuckExpr, [wf94SuccFn]) ∧
    stepDet? (wf94SuccBoolStuckExpr, [wf94SuccFn]) = none ∧
    isVal wf94SuccBoolStuckExpr = false :=
  ⟨by decide, rfl, rfl⟩

/-- `(wf94SuccBoolCounterexample, [])` reduces to the stuck state `(succ true, [wf94SuccFn])`. -/
theorem wf94SuccBoolCounterexample_reaches_stuck :
    StepStar (wf94SuccBoolCounterexample, []) (wf94SuccBoolStuckExpr, [wf94SuccFn]) ∧
    IsStuck wf94SuccBoolStuckExpr [wf94SuccFn] := by
  have hstar : StepStar (wf94SuccBoolCounterexample, []) (wf94SuccBoolStuckExpr, [wf94SuccFn]) := by
    have h := evalFuel_sound 10 (wf94SuccBoolCounterexample, [])
    rw [trace_wf94SuccBool_crash.1] at h
    exact h
  have hfault : IsFaulty wf94SuccBoolStuckExpr [wf94SuccFn] :=
    ⟨.hole, wf94SuccBoolStuckExpr, rfl, rfl, .badSucc rfl (fun _ h => by cases h)⟩
  exact ⟨hstar, (isStuck_iff_isFaulty _ _).mpr hfault⟩

/-- Under Value-Restricted `HasType`, `wf94SuccBoolCounterexample` is untypable at every `τ`. -/
theorem wf94SuccBoolCounterexample_rejected_by_value_restriction (τ : Ty) :
    ¬ HasType [] [] wf94SuccBoolCounterexample τ := by
  intro ht
  unfold wf94SuccBoolCounterexample seqE wf94SuccFn at ht
  cases ht with
  | letVal hv _ _ => cases hv
  | @letMono _ _ _ _ τ₁ _ _ hbody =>
    cases hbody with
    | letVal hv _ _ => cases hv
    | @letMono _ _ _ _ τu _ hAssign hApp =>
      cases hAssign with
      | @assign _ _ _ _ τcell hvar0 hsucc =>
        obtain ⟨sc0, ts0, hx0, hlen0, heq0⟩ := hasType_var_inv hvar0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx0
        subst hx0
        cases ts0 with
        | cons _ _ => simp at hlen0
        | nil =>
          simp only [instScheme_mono] at heq0
          cases hsucc with
          | @lam _ _ _ τa τb hs =>
            cases hs with
            | succ hvarN =>
              obtain ⟨scn, tsn, hxn, hlenn, heqn⟩ := hasType_var_inv hvarN
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hxn
              subst hxn
              cases tsn with
              | cons _ _ => simp at hlenn
              | nil =>
                simp only [instScheme_mono] at heqn
                subst heqn
                cases hApp with
                | @app _ _ _ _ τarg _ hderef htrue =>
                  cases htrue
                  cases hderef with
                  | deref hvar1 =>
                    obtain ⟨sc1, ts1, hx1, hlen1, heq1⟩ := hasType_var_inv hvar1
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.some.injEq] at hx1
                    subst hx1
                    cases ts1 with
                    | cons _ _ => simp at hlen1
                    | nil =>
                      simp only [instScheme_mono] at heq1
                      rw [heq0] at heq1
                      cases heq1

/-- **Flagship Theorem 3 — Unsoundness of Unrestricted Polymorphic `let` With References
(`unrestricted_let_unsound`):**
Dropping the Value Restriction makes polymorphic ML+References unsound: there exists a closed
expression well-typed under `HasTypeUnrestricted` that reduces to a stuck runtime type error
and is rejected by Value-Restricted `HasType`. -/
theorem unrestricted_let_unsound :
    ∃ (e : Expr) (τ : Ty) (e' : Expr) (μ' : Store),
      HasTypeUnrestricted [] [] e τ ∧
      StepStar (e, []) (e', μ') ∧
      IsStuck e' μ' ∧
      ∀ τ' : Ty, ¬ HasType [] [] e τ' :=
  ⟨wf94Counterexample, .nat, wf94StuckExpr, [wf94NotFn],
   wf94Counterexample_unrestricted_typed,
   wf94Counterexample_reaches_stuck.1,
   wf94Counterexample_reaches_stuck.2.1,
   wf94Counterexample_rejected_by_value_restriction⟩

/-! ## Section 4: Kernel-Verified Concrete Execution Traces -/

/-- Kernel-verified trace: polymorphic identity `polyIdUse` evaluates to `0` with empty heap. -/
theorem trace_polyIdUse : evalFuel 10 (polyIdUse, []) = (.natLit 0, []) := by decide

/-- Kernel-verified trace: allocating, incrementing via polymorphic `id`, updating, and
dereferencing a mutable cell in `polyRefClient` yields `(1, [1])`. -/
theorem trace_polyRefClient : evalFuel 20 (polyRefClient, []) = (.natLit 1, [.natLit 1]) := by
  decide

/-- Bundled kernel-verified `rfl` witness suite covering polymorphic value usage, mutable-cell
allocation/mutation/dereference, Landin's-knot self-loop, and both unrestricted-`let` crashes. -/
theorem wf94_kernel_verified_traces :
    evalFuel 10 (polyIdUse, []) = (.natLit 0, []) ∧
    evalFuel 20 (polyRefClient, []) = (.natLit 1, [.natLit 1]) ∧
    evalSteps? 4 (landinKnot, []) = some (landinLoopExpr, landinLoopStore) ∧
    evalSteps? 2 (landinLoopExpr, landinLoopStore) = some (landinLoopExpr, landinLoopStore) ∧
    evalFuel 10 (wf94Counterexample, []) = (wf94StuckExpr, [wf94NotFn]) ∧
    stepDet? (wf94StuckExpr, [wf94NotFn]) = none ∧
    evalFuel 10 (wf94SuccBoolCounterexample, []) = (wf94SuccBoolStuckExpr, [wf94SuccFn]) ∧
    stepDet? (wf94SuccBoolStuckExpr, [wf94SuccFn]) = none :=
  ⟨trace_polyIdUse, trace_polyRefClient, trace_landinKnot_reach, trace_landinLoop_cycle,
   trace_wf94Counterexample_crash.1, trace_wf94Counterexample_crash.2.1,
   trace_wf94SuccBool_crash.1, trace_wf94SuccBool_crash.2.1⟩

end PNP.WF94ValueRestrictionAndSoundnessTheorem
