/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Pure Type Systems, Confluence, and Barendregt's `λ`-Cube (Coquand & Huet 1988)

This module establishes the syntactic, operational, and typing foundations for Thierry Coquand
and Gérard Huet's Calculus of Constructions (*The calculus of constructions*, *Information and
Computation* **76**(2–3):95–120, 1988, `doi:10.1016/0890-5401(88)90005-3`) within the unified
Pure Type System (`PTS`) framework of Berardi (1988), Terlouw (1989), and Barendregt (1991,
1992):

1. **Unified PTS Syntax & Simultaneous Substitution Algebra (`PTerm`, `ren`, `subst`, `subst0`):**
   - De Bruijn terms `PTerm S` (`sort`, `var`, `app`, `lam`, `pi`) parameterized by an arbitrary
     sort type `S` and specification `PTSSpec S := (axiomRel, ruleRel)`.
   - Complete capture-avoiding renaming (`ren`) and simultaneous substitution (`subst`, `subst0`)
     with all Autosubst composition and commutation laws (`ren_comp`, `subst_ren`, `ren_subst`,
     `subst_comp`, `subst0_shift1`, `ren_subst0`, `subst_subst0`).
2. **Full `β`-Reduction, Takahashi Parallel Reduction, and Church–Rosser Confluence:**
   - One-step `β`-reduction (`BetaStep`), multi-step reduction (`BetaStar`), and `β`-conversion
     (`BetaConv`), together with a computable single-step/path checker (`BetaLoc`, `stepAt`,
     `runBetaPath`, `runBetaPath_sound`) for kernel-checked reduction witnesses.
   - Takahashi parallel reduction (`ParStep`) and complete development (`compDev`), proving the
     triangle property (`parStep_compDev`), diamond property (`parStep_diamond`), **Church–Rosser
     Confluence** (`ch88_pts_confluent`), **Joinability of `β`-Conversion**
     (`ch88_betaConv_joinable`), **`Π`-Injectivity** (`ch88_pi_injective`), **Sort-Distinction**
     (`ch88_sort_injective`), and **Sort-vs-Product Disjointness** (`ch88_sort_ne_pi`).
3. **PTS Typing Judgment & All 8 Vertices of Barendregt's `λ`-Cube:**
   - Context lookup (`CtxLookup`), context reduction (`CtxStep`), well-formed contexts
     (`ValidCtx`), and the PTS typing judgment (`HasType spec Γ t A`) with Start, Weakening
     (derived in `CH88LambdaCubeSubjectRedCore`), Axiom, Product, Application, Abstraction, and
     Conversion rules, plus monotonicity under specification inclusion (`pts_subSpec_embedding`).
   - Concrete two-sort `CubeSort := {star, box}` specifications defining all 8 vertices of
     Barendregt's `λ`-Cube: `stlcSpec` (`λ→`), `sysFSpec` (`λ2`), `lfSpec` (`λP`),
     `lamOmegaWeakSpec` (`λ<u>ω</u>`), `sysFOmegaSpec` (`λω` / `F_ω`), `lamP2Spec` (`λP2`),
     `lamPOmegaSpec` (`λP<u>ω</u>`), and `cocSpec` (`λC` / `CoC`), plus the non-stratified
     `Type : Type` specification `lambdaStarSpec` (`λ*`).

## Prior Art & Credit

Pure Type Systems and the `λ`-Cube synthesize Coquand & Huet (1988), Berardi (1988), Terlouw
(1989), and Barendregt (1991/1992). Takahashi's complete-development confluence proof follows
Takahashi (1995). Influential prior mechanizations include Barras's *Coq-in-Coq* development,
Siles & Herbelin's Coq PTS formalizations, and community Agda/Coq/Lean de Bruijn PTS libraries.

## References

- T. Coquand and G. Huet, *The calculus of constructions*, Information and Computation
  **76**(2–3):95–120, 1988, `doi:10.1016/0890-5401(88)90005-3`.
- H. P. Barendregt, *Lambda Calculi with Types*, Handbook of Logic in Computer Science, Vol. 2,
  Oxford University Press, 1992.
- M. Takahashi, *Parallel reductions in λ-calculus*, Information and Computation
  **118**(1):120–127, 1995.
-/

namespace PNP.CH88PureTypeSystemCore

/-! ## 1. Pure Type System Specifications and Syntax -/

/-- A Pure Type System (PTS) specification over a sort alphabet `S`, given by an axiom relation
`axiomRel s₁ s₂` (`s₁ : s₂`) and a product formation rule relation `ruleRel s₁ s₂ s₃`
(`(s₁, s₂, s₃)`). -/
structure PTSSpec (S : Type) where
  -- Axiom pairs `(s₁, s₂)` licensing `Γ ⊢ sort s₁ : sort s₂`.
  axiomRel : S → S → Prop
  -- Product formation triples `(s₁, s₂, s₃)` licensing `Π x : A. B : s₃` when `A : s₁`,
  -- `B : s₂`.
  ruleRel : S → S → S → Prop

/-- A PTS specification is functional when both `axiomRel` and `ruleRel` are single-valued.
Every vertex of Barendregt's `λ`-Cube is functional. -/
def PTSSpec.Functional {S : Type} (spec : PTSSpec S) : Prop :=
  (∀ s s₁ s₂, spec.axiomRel s s₁ → spec.axiomRel s s₂ → s₁ = s₂) ∧
  (∀ s₁ s₂ s₃ s₃', spec.ruleRel s₁ s₂ s₃ → spec.ruleRel s₁ s₂ s₃' → s₃ = s₃')

/-- Specification inclusion: every axiom and rule of `spec₁` is also permitted by `spec₂`. -/
def PTSSpec.SubSpec {S : Type} (spec₁ spec₂ : PTSSpec S) : Prop :=
  (∀ s₁ s₂, spec₁.axiomRel s₁ s₂ → spec₂.axiomRel s₁ s₂) ∧
  (∀ s₁ s₂ s₃, spec₁.ruleRel s₁ s₂ s₃ → spec₂.ruleRel s₁ s₂ s₃)

/-- Unified de Bruijn term syntax for a Pure Type System with sort alphabet `S`. Terms, types,
and kinds share a single syntactic category. -/
inductive PTerm (S : Type) : Type
  -- A universe / sort constant `s ∈ S`.
  | sort : S → PTerm S
  -- A de Bruijn variable index `k` (`0` is the nearest enclosing binder).
  | var : Nat → PTerm S
  -- Function application `t u`.
  | app : PTerm S → PTerm S → PTerm S
  -- Explicitly typed `λ`-abstraction `λ (_ : A). t`.
  | lam : PTerm S → PTerm S → PTerm S
  -- Dependent product `Π (_ : A). B`.
  | pi : PTerm S → PTerm S → PTerm S
  deriving DecidableEq, Repr

/-! ## 2. Capture-Avoiding Renaming and Simultaneous Substitution Algebra -/

/-- Lift a variable renaming `ρ : Nat → Nat` under one binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Capture-avoiding renaming of free de Bruijn variables in a PTS term. -/
def ren {S : Type} (ρ : Nat → Nat) : PTerm S → PTerm S
  | .sort s => .sort s
  | .var k => .var (ρ k)
  | .app t u => .app (ren ρ t) (ren ρ u)
  | .lam A t => .lam (ren ρ A) (ren (upRen ρ) t)
  | .pi A B => .pi (ren ρ A) (ren (upRen ρ) B)

/-- Shift all free de Bruijn variables upward by `1` (weakening by one binder). -/
abbrev shift1 {S : Type} (t : PTerm S) : PTerm S := ren Nat.succ t

/-- Shift all free de Bruijn variables upward by `k`. -/
abbrev shift {S : Type} (k : Nat) (t : PTerm S) : PTerm S := ren (fun n => n + k) t

/-- Non-dependent function space `A → B := Π (_ : A). shift1 B`. -/
abbrev arrow {S : Type} (A B : PTerm S) : PTerm S := .pi A (shift1 B)

/-- Lift a simultaneous substitution `σ : Nat → PTerm S` under one binder. -/
def upSub {S : Type} (σ : Nat → PTerm S) : Nat → PTerm S
  | 0 => .var 0
  | n + 1 => shift1 (σ n)

/-- Capture-avoiding simultaneous substitution in a PTS term. -/
def subst {S : Type} (σ : Nat → PTerm S) : PTerm S → PTerm S
  | .sort s => .sort s
  | .var k => σ k
  | .app t u => .app (subst σ t) (subst σ u)
  | .lam A t => .lam (subst σ A) (subst (upSub σ) t)
  | .pi A B => .pi (subst σ A) (subst (upSub σ) B)

/-- Prepend a single term `u` for variable `0` onto a substitution `σ`. -/
def consSub {S : Type} (u : PTerm S) (σ : Nat → PTerm S) : Nat → PTerm S
  | 0 => u
  | n + 1 => σ n

/-- Single-variable `β`-substitution `t[0 := u]`, shifting all variables `k + 1` down to `k`. -/
abbrev subst0 {S : Type} (u t : PTerm S) : PTerm S := subst (consSub u PTerm.var) t

/-- Lifting the identity renaming yields the identity renaming. -/
@[simp] theorem upRen_id : upRen id = id := by
  funext k; cases k <;> rfl

/-- Lifting distributes over renaming composition. -/
theorem upRen_comp (ρ₂ ρ₁ : Nat → Nat) : upRen (ρ₂ ∘ ρ₁) = upRen ρ₂ ∘ upRen ρ₁ := by
  funext k; cases k <;> rfl

/-- Extensionality for `ren`: pointwise-equal renamings act identically. -/
theorem ren_ext {S : Type} {ρ₁ ρ₂ : Nat → Nat} (h : ∀ k, ρ₁ k = ρ₂ k) (t : PTerm S) :
    ren ρ₁ t = ren ρ₂ t := by
  have heq : ρ₁ = ρ₂ := funext h
  rw [heq]

/-- Renaming by the identity function is the identity on terms. -/
@[simp] theorem ren_id {S : Type} (t : PTerm S) : ren id t = t := by
  induction t with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [ren, iht, ihu]
  | lam A t ihA iht => simp [ren, ihA, iht]
  | pi A B ihA ihB => simp [ren, ihA, ihB]

/-- Composition law for renaming: `ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t`. -/
theorem ren_comp {S : Type} (ρ₂ ρ₁ : Nat → Nat) (t : PTerm S) :
    ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t := by
  induction t generalizing ρ₁ ρ₂ with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [ren, iht, ihu]
  | lam A t ihA iht => simp [ren, ihA, iht, upRen_comp]
  | pi A B ihA ihB => simp [ren, ihA, ihB, upRen_comp]

/-- Commutation of `shift1` with a lifted renaming: `ren (upRen ρ) (shift1 t) = shift1 (ren ρ t)`. -/
theorem ren_upRen_shift1 {S : Type} (ρ : Nat → Nat) (t : PTerm S) :
    ren (upRen ρ) (shift1 t) = shift1 (ren ρ t) := by
  simp only [shift1]
  rw [ren_comp, ren_comp]
  rfl

/-- Shifting by `0` is the identity. -/
@[simp] theorem shift_zero {S : Type} (t : PTerm S) : shift 0 t = t := by
  change ren (fun n => n + 0) t = t
  rw [ren_ext (fun _ => rfl)]
  exact ren_id t

/-- Shifting by `1` coincides with `shift1`. -/
theorem shift_one {S : Type} (t : PTerm S) : shift 1 t = shift1 t := rfl

/-- Composition of `shift1` with `shift k` equals `shift (k + 1)`. -/
theorem shift1_shift {S : Type} (k : Nat) (t : PTerm S) :
    shift1 (shift k t) = shift (k + 1) t := by
  simp only [shift1, shift]
  rw [ren_comp]
  rfl

/-- Lifting the variable substitution `PTerm.var` yields `PTerm.var`. -/
@[simp] theorem upSub_var {S : Type} : upSub (S := S) PTerm.var = PTerm.var := by
  funext k; cases k <;> rfl

/-- Extensionality for `subst`: pointwise-equal substitutions act identically. -/
theorem subst_ext {S : Type} {σ₁ σ₂ : Nat → PTerm S} (h : ∀ k, σ₁ k = σ₂ k) (t : PTerm S) :
    subst σ₁ t = subst σ₂ t := by
  have heq : σ₁ = σ₂ := funext h
  rw [heq]

/-- Substituting the identity variable map is the identity on terms. -/
@[simp] theorem subst_var {S : Type} (t : PTerm S) : subst PTerm.var t = t := by
  induction t with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [subst, iht, ihu]
  | lam A t ihA iht => simp [subst, ihA, iht]
  | pi A B ihA ihB => simp [subst, ihA, ihB]

/-- Every renaming is a special case of simultaneous substitution. -/
theorem ren_eq_subst {S : Type} (ρ : Nat → Nat) (t : PTerm S) :
    ren ρ t = subst (PTerm.var ∘ ρ) t := by
  induction t generalizing ρ with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [ren, subst, iht, ihu]
  | lam A t ihA iht =>
    have hup : PTerm.var (S := S) ∘ upRen ρ = upSub (PTerm.var ∘ ρ) := by
      funext k; cases k <;> rfl
    simp [ren, subst, ihA, iht, hup]
  | pi A B ihA ihB =>
    have hup : PTerm.var (S := S) ∘ upRen ρ = upSub (PTerm.var ∘ ρ) := by
      funext k; cases k <;> rfl
    simp [ren, subst, ihA, ihB, hup]

/-- Lifting commutes with right-composition by a renaming. -/
theorem upSub_comp_ren {S : Type} (σ : Nat → PTerm S) (ρ : Nat → Nat) :
    upSub (σ ∘ ρ) = upSub σ ∘ upRen ρ := by
  funext k; cases k <;> rfl

/-- Substitution after renaming fuses into a single substitution:
`subst σ (ren ρ t) = subst (σ ∘ ρ) t`. -/
theorem subst_ren {S : Type} (σ : Nat → PTerm S) (ρ : Nat → Nat) (t : PTerm S) :
    subst σ (ren ρ t) = subst (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [ren, subst, iht, ihu]
  | lam A t ihA iht => simp [ren, subst, ihA, iht, upSub_comp_ren]
  | pi A B ihA ihB => simp [ren, subst, ihA, ihB, upSub_comp_ren]

/-- Renaming a lifted substitution matches lifting the renamed substitution. -/
theorem ren_upRen_comp_upSub {S : Type} (ρ : Nat → Nat) (σ : Nat → PTerm S) :
    ren (upRen ρ) ∘ upSub σ = upSub (ren ρ ∘ σ) := by
  funext k
  cases k with
  | zero => rfl
  | succ n => exact ren_upRen_shift1 ρ (σ n)

/-- Renaming after substitution fuses into a single substitution:
`ren ρ (subst σ t) = subst (ren ρ ∘ σ) t`. -/
theorem ren_subst {S : Type} (ρ : Nat → Nat) (σ : Nat → PTerm S) (t : PTerm S) :
    ren ρ (subst σ t) = subst (ren ρ ∘ σ) t := by
  induction t generalizing ρ σ with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [ren, subst, iht, ihu]
  | lam A t ihA iht => simp [ren, subst, ihA, iht, ren_upRen_comp_upSub]
  | pi A B ihA ihB => simp [ren, subst, ihA, ihB, ren_upRen_comp_upSub]

/-- Substituting a lifted substitution into `shift1 t` equals shifting the substituted term. -/
theorem subst_upSub_shift1 {S : Type} (σ : Nat → PTerm S) (t : PTerm S) :
    subst (upSub σ) (shift1 t) = shift1 (subst σ t) := by
  simp only [shift1]
  rw [subst_ren, ren_subst]
  rfl

/-- Composition of lifted substitutions equals lifting the composed substitution. -/
theorem upSub_comp {S : Type} (τ σ : Nat → PTerm S) :
    subst (upSub τ) ∘ upSub σ = upSub (subst τ ∘ σ) := by
  funext k
  cases k with
  | zero => rfl
  | succ n => exact subst_upSub_shift1 τ (σ n)

/-- General substitution composition law: `subst τ (subst σ t) = subst (subst τ ∘ σ) t`. -/
theorem subst_comp {S : Type} (τ σ : Nat → PTerm S) (t : PTerm S) :
    subst τ (subst σ t) = subst (subst τ ∘ σ) t := by
  induction t generalizing τ σ with
  | sort _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [subst, iht, ihu]
  | lam A t ihA iht => simp [subst, ihA, iht, upSub_comp]
  | pi A B ihA ihB => simp [subst, ihA, ihB, upSub_comp]

/-- Substituting for variable `0` after shifting cancels the shift: `subst0 u (shift1 t) = t`. -/
@[simp] theorem subst0_shift1 {S : Type} (u t : PTerm S) :
    subst0 u (shift1 t) = t := by
  simp only [subst0, shift1]
  rw [subst_ren]
  have h : consSub u PTerm.var ∘ Nat.succ = PTerm.var := by funext k; rfl
  rw [h, subst_var]

/-- Renaming distributes over single-variable `β`-substitution. -/
theorem ren_subst0 {S : Type} (ρ : Nat → Nat) (u t : PTerm S) :
    ren ρ (subst0 u t) = subst0 (ren ρ u) (ren (upRen ρ) t) := by
  simp only [subst0]
  rw [ren_subst, subst_ren]
  apply subst_ext
  intro k
  cases k <;> rfl

/-- Simultaneous substitution distributes over single-variable `β`-substitution. -/
theorem subst_subst0 {S : Type} (σ : Nat → PTerm S) (u t : PTerm S) :
    subst σ (subst0 u t) = subst0 (subst σ u) (subst (upSub σ) t) := by
  simp only [subst0]
  rw [subst_comp, subst_comp]
  apply subst_ext
  intro k
  cases k with
  | zero => rfl
  | succ n =>
    change σ n = subst0 (subst σ u) (shift1 (σ n))
    rw [subst0_shift1]

/-- Renaming preserves non-dependent arrow types. -/
@[simp] theorem ren_arrow {S : Type} (ρ : Nat → Nat) (A B : PTerm S) :
    ren ρ (arrow A B) = arrow (ren ρ A) (ren ρ B) := by
  simp [arrow, ren, ren_upRen_shift1]

/-- Substitution preserves non-dependent arrow types. -/
@[simp] theorem subst_arrow {S : Type} (σ : Nat → PTerm S) (A B : PTerm S) :
    subst σ (arrow A B) = arrow (subst σ A) (subst σ B) := by
  simp [arrow, subst, subst_upSub_shift1]

/-! ## 3. Full `β`-Reduction, Conversion, and Computable Trace Verification -/

/-- One-step full (non-deterministic, under-binder) `β`-reduction on PTS terms. -/
inductive BetaStep {S : Type} : PTerm S → PTerm S → Prop
  -- Top-level `β`-contraction `(λ x : A. t) u ↦_β t[0 := u]`.
  | beta {A t u} : BetaStep (.app (.lam A t) u) (subst0 u t)
  -- Congruence in function position.
  | appL {t t' u} : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  -- Congruence in argument position.
  | appR {t u u'} : BetaStep u u' → BetaStep (.app t u) (.app t u')
  -- Congruence in `λ`-domain annotation.
  | lamTy {A A' t} : BetaStep A A' → BetaStep (.lam A t) (.lam A' t)
  -- Congruence in `λ`-body.
  | lamBody {A t t'} : BetaStep t t' → BetaStep (.lam A t) (.lam A t')
  -- Congruence in `Π`-domain type.
  | piTy {A A' B} : BetaStep A A' → BetaStep (.pi A B) (.pi A' B)
  -- Congruence in `Π`-codomain type.
  | piBody {A B B'} : BetaStep B B' → BetaStep (.pi A B) (.pi A B')

/-- Reflexive-transitive closure of `BetaStep` (`t ↦*_β u`). -/
inductive BetaStar {S : Type} : PTerm S → PTerm S → Prop
  -- Zero steps.
  | refl (t) : BetaStar t t
  -- One step followed by zero or more steps.
  | head {t u v} : BetaStep t u → BetaStar u v → BetaStar t v

/-- Reflexive-symmetric-transitive closure of `BetaStep` (`t ≡_β u`). -/
inductive BetaConv {S : Type} : PTerm S → PTerm S → Prop
  -- Reflexivity of `β`-conversion.
  | refl (t) : BetaConv t t
  -- Single forward `β`-step.
  | step {t u} : BetaStep t u → BetaConv t u
  -- Symmetry of `β`-conversion.
  | symm {t u} : BetaConv t u → BetaConv u t
  -- Transitivity of `β`-conversion.
  | trans {t u v} : BetaConv t u → BetaConv u v → BetaConv t v

/-- Lift a single `BetaStep` into `BetaStar`. -/
theorem BetaStep.toStar {S : Type} {t u : PTerm S} (h : BetaStep t u) : BetaStar t u :=
  .head h (.refl u)

/-- Lift a single `BetaStep` into `BetaConv`. -/
theorem BetaStep.toConv {S : Type} {t u : PTerm S} (h : BetaStep t u) : BetaConv t u :=
  .step h

/-- Transitivity of `BetaStar`. -/
theorem BetaStar.trans {S : Type} {t u v : PTerm S}
    (h₁ : BetaStar t u) (h₂ : BetaStar u v) : BetaStar t v := by
  induction h₁ with
  | refl _ => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

/-- Every multi-step `β`-reduction yields a `β`-conversion. -/
theorem BetaStar.toConv {S : Type} {t u : PTerm S} (h : BetaStar t u) : BetaConv t u := by
  induction h with
  | refl t => exact .refl t
  | head hstep _ ih => exact .trans (.step hstep) ih

/-- `BetaStep` is stable under arbitrary renaming. -/
theorem BetaStep.ren {S : Type} {t u : PTerm S} (h : BetaStep t u) (ρ : Nat → Nat) :
    BetaStep (CH88PureTypeSystemCore.ren ρ t) (CH88PureTypeSystemCore.ren ρ u) := by
  induction h generalizing ρ with
  | beta =>
    rw [ren_subst0]
    exact .beta
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)
  | lamTy _ ih => exact .lamTy (ih ρ)
  | lamBody _ ih => exact .lamBody (ih (upRen ρ))
  | piTy _ ih => exact .piTy (ih ρ)
  | piBody _ ih => exact .piBody (ih (upRen ρ))

/-- `BetaStar` is stable under arbitrary renaming. -/
theorem BetaStar.ren {S : Type} {t u : PTerm S} (h : BetaStar t u) (ρ : Nat → Nat) :
    BetaStar (CH88PureTypeSystemCore.ren ρ t) (CH88PureTypeSystemCore.ren ρ u) := by
  induction h with
  | refl t => exact .refl _
  | head hstep _ ih => exact .head (hstep.ren ρ) ih

/-- `BetaConv` is stable under arbitrary renaming. -/
theorem BetaConv.ren {S : Type} {t u : PTerm S} (h : BetaConv t u) (ρ : Nat → Nat) :
    BetaConv (CH88PureTypeSystemCore.ren ρ t) (CH88PureTypeSystemCore.ren ρ u) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep => exact .step (hstep.ren ρ)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- `BetaStep` is stable under simultaneous substitution on the reduced term. -/
theorem BetaStep.subst {S : Type} {t u : PTerm S} (h : BetaStep t u) (σ : Nat → PTerm S) :
    BetaStep (CH88PureTypeSystemCore.subst σ t) (CH88PureTypeSystemCore.subst σ u) := by
  induction h generalizing σ with
  | beta =>
    rw [subst_subst0]
    exact .beta
  | appL _ ih => exact .appL (ih σ)
  | appR _ ih => exact .appR (ih σ)
  | lamTy _ ih => exact .lamTy (ih σ)
  | lamBody _ ih => exact .lamBody (ih (upSub σ))
  | piTy _ ih => exact .piTy (ih σ)
  | piBody _ ih => exact .piBody (ih (upSub σ))

/-- `BetaStar` is stable under simultaneous substitution on the reduced term. -/
theorem BetaStar.subst {S : Type} {t u : PTerm S} (h : BetaStar t u) (σ : Nat → PTerm S) :
    BetaStar (CH88PureTypeSystemCore.subst σ t) (CH88PureTypeSystemCore.subst σ u) := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact .head (hstep.subst σ) ih

/-- `BetaConv` is stable under simultaneous substitution on the converted term. -/
theorem BetaConv.subst {S : Type} {t u : PTerm S} (h : BetaConv t u) (σ : Nat → PTerm S) :
    BetaConv (CH88PureTypeSystemCore.subst σ t) (CH88PureTypeSystemCore.subst σ u) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep => exact .step (hstep.subst σ)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Congruence of `BetaStar` for application. -/
theorem BetaStar.app {S : Type} {t t' u u' : PTerm S}
    (ht : BetaStar t t') (hu : BetaStar u u') : BetaStar (.app t u) (.app t' u') := by
  have h1 : BetaStar (.app t u) (.app t' u) := by
    induction ht with
    | refl _ => exact .refl _
    | head hstep _ ih => exact .head (.appL hstep) ih
  have h2 : BetaStar (.app t' u) (.app t' u') := by
    clear h1 ht
    induction hu with
    | refl _ => exact .refl _
    | head hstep _ ih => exact .head (.appR hstep) ih
  exact h1.trans h2

/-- Congruence of `BetaStar` for `λ`-abstraction. -/
theorem BetaStar.lam {S : Type} {A A' t t' : PTerm S}
    (hA : BetaStar A A') (ht : BetaStar t t') : BetaStar (.lam A t) (.lam A' t') := by
  have h1 : BetaStar (.lam A t) (.lam A' t) := by
    induction hA with
    | refl _ => exact .refl _
    | head hstep _ ih => exact .head (.lamTy hstep) ih
  have h2 : BetaStar (.lam A' t) (.lam A' t') := by
    clear h1 hA
    induction ht with
    | refl _ => exact .refl _
    | head hstep _ ih => exact .head (.lamBody hstep) ih
  exact h1.trans h2

/-- Congruence of `BetaStar` for `Π`-types. -/
theorem BetaStar.pi {S : Type} {A A' B B' : PTerm S}
    (hA : BetaStar A A') (hB : BetaStar B B') : BetaStar (.pi A B) (.pi A' B') := by
  have h1 : BetaStar (.pi A B) (.pi A' B) := by
    induction hA with
    | refl _ => exact .refl _
    | head hstep _ ih => exact .head (.piTy hstep) ih
  have h2 : BetaStar (.pi A' B) (.pi A' B') := by
    clear h1 hA
    induction hB with
    | refl _ => exact .refl _
    | head hstep _ ih => exact .head (.piBody hstep) ih
  exact h1.trans h2

/-- Congruence of `BetaConv` for application. -/
theorem BetaConv.app {S : Type} {t t' u u' : PTerm S}
    (ht : BetaConv t t') (hu : BetaConv u u') : BetaConv (.app t u) (.app t' u') := by
  have h1 : BetaConv (.app t u) (.app t' u) := by
    induction ht with
    | refl _ => exact .refl _
    | step h => exact .step (.appL h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  have h2 : BetaConv (.app t' u) (.app t' u') := by
    clear h1 ht
    induction hu with
    | refl _ => exact .refl _
    | step h => exact .step (.appR h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  exact .trans h1 h2

/-- Congruence of `BetaConv` for `λ`-abstraction. -/
theorem BetaConv.lam {S : Type} {A A' t t' : PTerm S}
    (hA : BetaConv A A') (ht : BetaConv t t') : BetaConv (.lam A t) (.lam A' t') := by
  have h1 : BetaConv (.lam A t) (.lam A' t) := by
    induction hA with
    | refl _ => exact .refl _
    | step h => exact .step (.lamTy h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  have h2 : BetaConv (.lam A' t) (.lam A' t') := by
    clear h1 hA
    induction ht with
    | refl _ => exact .refl _
    | step h => exact .step (.lamBody h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  exact .trans h1 h2

/-- Congruence of `BetaConv` for `Π`-types. -/
theorem BetaConv.pi {S : Type} {A A' B B' : PTerm S}
    (hA : BetaConv A A') (hB : BetaConv B B') : BetaConv (.pi A B) (.pi A' B') := by
  have h1 : BetaConv (.pi A B) (.pi A' B) := by
    induction hA with
    | refl _ => exact .refl _
    | step h => exact .step (.piTy h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  have h2 : BetaConv (.pi A' B) (.pi A' B') := by
    clear h1 hA
    induction hB with
    | refl _ => exact .refl _
    | step h => exact .step (.piBody h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  exact .trans h1 h2

/-- Congruence of `BetaConv` in the argument of `subst0`: if `u ≡_β u'` then
`subst0 u t ≡_β subst0 u' t`. -/
theorem BetaConv.subst0_arg {S : Type} {u u' : PTerm S} (hu : BetaConv u u') (t : PTerm S) :
    BetaConv (subst0 u t) (subst0 u' t) := by
  have hsub : ∀ {σ τ : Nat → PTerm S}, (∀ k, BetaConv (σ k) (τ k)) →
      ∀ s : PTerm S, BetaConv (CH88PureTypeSystemCore.subst σ s)
        (CH88PureTypeSystemCore.subst τ s) := by
    intro σ τ hst s
    induction s generalizing σ τ with
    | sort _ => exact .refl _
    | var k => exact hst k
    | app s₁ s₂ ih₁ ih₂ => exact .app (ih₁ hst) (ih₂ hst)
    | lam A body ihA ihb =>
      refine .lam (ihA hst) (ihb ?_)
      intro k
      cases k with
      | zero => exact .refl _
      | succ n => exact (hst n).ren Nat.succ
    | pi A B ihA ihB =>
      refine .pi (ihA hst) (ihB ?_)
      intro k
      cases k with
      | zero => exact .refl _
      | succ n => exact (hst n).ren Nat.succ
  refine hsub ?_ t
  intro k
  cases k with
  | zero => exact hu
  | succ _ => exact .refl _

/-- Simultaneous congruence of `BetaConv` in both arguments of `subst0`. -/
theorem BetaConv.subst0 {S : Type} {u u' t t' : PTerm S}
    (hu : BetaConv u u') (ht : BetaConv t t') :
    BetaConv (CH88PureTypeSystemCore.subst0 u t) (CH88PureTypeSystemCore.subst0 u' t') :=
  .trans (ht.subst (consSub u PTerm.var)) (hu.subst0_arg t')

/-- Path address to a single `β`-redex inside a PTS term, enabling computable trace verification. -/
inductive BetaLoc : Type
  -- Contract the top-level redex `(λ _ : A. t) u`.
  | here
  -- Descend into the function of an application.
  | appL (l : BetaLoc)
  -- Descend into the argument of an application.
  | appR (l : BetaLoc)
  -- Descend into the domain type of a `λ`-abstraction.
  | lamTy (l : BetaLoc)
  -- Descend into the body of a `λ`-abstraction.
  | lamBody (l : BetaLoc)
  -- Descend into the domain type of a `Π`-type.
  | piTy (l : BetaLoc)
  -- Descend into the codomain type of a `Π`-type.
  | piBody (l : BetaLoc)
  deriving DecidableEq, Repr

/-- Computably apply one `β`-step at location `l`, returning `none` if no redex matches. -/
def stepAt {S : Type} : BetaLoc → PTerm S → Option (PTerm S)
  | .here, .app (.lam _ t) u => some (subst0 u t)
  | .appL l, .app t u => (stepAt l t).map (fun t' => .app t' u)
  | .appR l, .app t u => (stepAt l u).map (fun u' => .app t u')
  | .lamTy l, .lam A t => (stepAt l A).map (fun A' => .lam A' t)
  | .lamBody l, .lam A t => (stepAt l t).map (fun t' => .lam A t')
  | .piTy l, .pi A B => (stepAt l A).map (fun A' => .pi A' B)
  | .piBody l, .pi A B => (stepAt l B).map (fun B' => .pi A B')
  | _, _ => none

/-- Soundness of `stepAt`: any successful computable step witnesses a genuine `BetaStep`. -/
theorem stepAt_sound {S : Type} {l : BetaLoc} {t u : PTerm S}
    (h : stepAt l t = some u) : BetaStep t u := by
  induction l generalizing t u with
  | here =>
    cases t with
    | app f a =>
      cases f with
      | lam A body =>
        simp [stepAt] at h
        subst h
        exact .beta
      | _ => simp [stepAt] at h
    | _ => simp [stepAt] at h
  | appL l ih =>
    cases t with
    | app f a =>
      simp only [stepAt, Option.map_eq_some_iff] at h
      rcases h with ⟨f', hf', rfl⟩
      exact .appL (ih hf')
    | _ => simp [stepAt] at h
  | appR l ih =>
    cases t with
    | app f a =>
      simp only [stepAt, Option.map_eq_some_iff] at h
      rcases h with ⟨a', ha', rfl⟩
      exact .appR (ih ha')
    | _ => simp [stepAt] at h
  | lamTy l ih =>
    cases t with
    | lam A body =>
      simp only [stepAt, Option.map_eq_some_iff] at h
      rcases h with ⟨A', hA', rfl⟩
      exact .lamTy (ih hA')
    | _ => simp [stepAt] at h
  | lamBody l ih =>
    cases t with
    | lam A body =>
      simp only [stepAt, Option.map_eq_some_iff] at h
      rcases h with ⟨b', hb', rfl⟩
      exact .lamBody (ih hb')
    | _ => simp [stepAt] at h
  | piTy l ih =>
    cases t with
    | pi A B =>
      simp only [stepAt, Option.map_eq_some_iff] at h
      rcases h with ⟨A', hA', rfl⟩
      exact .piTy (ih hA')
    | _ => simp [stepAt] at h
  | piBody l ih =>
    cases t with
    | pi A B =>
      simp only [stepAt, Option.map_eq_some_iff] at h
      rcases h with ⟨B', hB', rfl⟩
      exact .piBody (ih hB')
    | _ => simp [stepAt] at h

/-- Execute a list of `β`-step locations sequentially on a term. -/
def runBetaPath {S : Type} : List BetaLoc → PTerm S → Option (PTerm S)
  | [], t => some t
  | l :: ls, t => (stepAt l t).bind (runBetaPath ls)

/-- Soundness of `runBetaPath`: a successful computable reduction trace witnesses `BetaStar`. -/
theorem runBetaPath_sound {S : Type} {ls : List BetaLoc} {t u : PTerm S}
    (h : runBetaPath ls t = some u) : BetaStar t u := by
  induction ls generalizing t with
  | nil =>
    simp [runBetaPath] at h
    subst h
    exact .refl _
  | cons l ls ih =>
    simp only [runBetaPath, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, hstep, hrest⟩
    exact .head (stepAt_sound hstep) (ih hrest)

/-- One step of leftmost-outermost `β`-reduction (computable normal-order stepper). -/
def stepLO {S : Type} : PTerm S → Option (PTerm S)
  | .sort _ => none
  | .var _ => none
  | .app (.lam _ t) u => some (subst0 u t)
  | .app t u =>
    match stepLO t with
    | some t' => some (.app t' u)
    | none => (stepLO u).map (fun u' => .app t u')
  | .lam A t =>
    match stepLO A with
    | some A' => some (.lam A' t)
    | none => (stepLO t).map (fun t' => .lam A t')
  | .pi A B =>
    match stepLO A with
    | some A' => some (.pi A' B)
    | none => (stepLO B).map (fun B' => .pi A B')

/-- Soundness of leftmost-outermost reduction `stepLO`. -/
theorem stepLO_sound {S : Type} {t u : PTerm S} (h : stepLO t = some u) : BetaStep t u := by
  induction t generalizing u with
  | sort _ => simp [stepLO] at h
  | var _ => simp [stepLO] at h
  | app f a ihf iha =>
    cases f with
    | lam A body =>
      simp [stepLO] at h
      subst h
      exact .beta
    | sort s =>
      simp only [stepLO, Option.map_eq_some_iff] at h
      rcases h with ⟨a', ha', rfl⟩
      exact .appR (iha ha')
    | var k =>
      simp only [stepLO, Option.map_eq_some_iff] at h
      rcases h with ⟨a', ha', rfl⟩
      exact .appR (iha ha')
    | app f₁ f₂ =>
      simp only [stepLO] at h
      cases hlo : stepLO (PTerm.app f₁ f₂) with
      | some f' =>
        simp only [hlo, Option.some.injEq] at h
        subst h
        exact .appL (ihf hlo)
      | none =>
        simp only [hlo, Option.map_eq_some_iff] at h
        rcases h with ⟨a', ha', rfl⟩
        exact .appR (iha ha')
    | pi A B =>
      change (match stepLO (PTerm.pi A B) with
        | some t' => some (PTerm.app t' a)
        | none => (stepLO a).map (fun u' => PTerm.app (PTerm.pi A B) u')) = some u at h
      cases hlo : stepLO (PTerm.pi A B) with
      | some f' =>
        simp only [hlo, Option.some.injEq] at h
        subst h
        exact .appL (ihf hlo)
      | none =>
        simp only [hlo, Option.map_eq_some_iff] at h
        rcases h with ⟨a', ha', rfl⟩
        exact .appR (iha ha')
  | lam A body ihA ihb =>
    simp only [stepLO] at h
    cases hlo : stepLO A with
    | some A' =>
      simp only [hlo, Option.some.injEq] at h
      subst h
      exact .lamTy (ihA hlo)
    | none =>
      simp only [hlo, Option.map_eq_some_iff] at h
      rcases h with ⟨b', hb', rfl⟩
      exact .lamBody (ihb hb')
  | pi A B ihA ihB =>
    simp only [stepLO] at h
    cases hlo : stepLO A with
    | some A' =>
      simp only [hlo, Option.some.injEq] at h
      subst h
      exact .piTy (ihA hlo)
    | none =>
      simp only [hlo, Option.map_eq_some_iff] at h
      rcases h with ⟨B', hB', rfl⟩
      exact .piBody (ihB hB')

/-- Fuel-bounded leftmost-outermost `β`-normalizer. -/
def normalizeLO {S : Type} : Nat → PTerm S → PTerm S
  | 0, t => t
  | n + 1, t =>
    match stepLO t with
    | some t' => normalizeLO n t'
    | none => t

/-- Soundness of `normalizeLO`: every output of `normalizeLO n t` is reachable from `t` via
`BetaStar`. -/
theorem normalizeLO_sound {S : Type} (n : Nat) (t : PTerm S) :
    BetaStar t (normalizeLO n t) := by
  induction n generalizing t with
  | zero => exact .refl t
  | succ n ih =>
    simp only [normalizeLO]
    cases hlo : stepLO t with
    | none => exact .refl t
    | some t' => exact .head (stepLO_sound hlo) (ih t')

/-- Helper proving `BetaConv t u` whenever both sides normalize to the same term under
`normalizeLO`. -/
theorem betaConv_of_normalizeLO {S : Type} (n₁ n₂ : Nat) {t u : PTerm S}
    (h : normalizeLO n₁ t = normalizeLO n₂ u) : BetaConv t u := by
  have h1 : BetaConv t (normalizeLO n₁ t) := (normalizeLO_sound n₁ t).toConv
  have h2 : BetaConv u (normalizeLO n₂ u) := (normalizeLO_sound n₂ u).toConv
  rw [h] at h1
  exact .trans h1 (.symm h2)

/-! ## 4. Takahashi Parallel Reduction, Complete Development, and Church–Rosser Confluence -/

/-- Takahashi parallel `β`-reduction (`t ⇒ t'`): simultaneously contracts any subset of currently
visible `β`-redexes. -/
inductive ParStep {S : Type} : PTerm S → PTerm S → Prop
  -- Sorts reduce to themselves.
  | sort (s) : ParStep (.sort s) (.sort s)
  -- Variables reduce to themselves.
  | var (k) : ParStep (.var k) (.var k)
  -- Parallel reduction in both halves of an application.
  | app {t t' u u'} : ParStep t t' → ParStep u u' → ParStep (.app t u) (.app t' u')
  -- Parallel reduction in both domain and body of a `λ`-abstraction.
  | lam {A A' t t'} : ParStep A A' → ParStep t t' → ParStep (.lam A t) (.lam A' t')
  -- Parallel reduction in both domain and codomain of a `Π`-type.
  | pi {A A' B B'} : ParStep A A' → ParStep B B' → ParStep (.pi A B) (.pi A' B')
  -- Parallel `β`-contraction of a redex with simultaneously reduced body and argument.
  | beta {A t t' u u'} : ParStep t t' → ParStep u u' →
      ParStep (.app (.lam A t) u) (subst0 u' t')

/-- Multi-step parallel reduction (`t ⇒* u`). -/
inductive ParStar {S : Type} : PTerm S → PTerm S → Prop
  -- Zero parallel steps.
  | refl (t) : ParStar t t
  -- One parallel step followed by zero or more parallel steps.
  | head {t u v} : ParStep t u → ParStar u v → ParStar t v

/-- Complete development `compDev t` (Takahashi 1995): simultaneously contracts every `β`-redex
present in `t`. -/
def compDev {S : Type} : PTerm S → PTerm S
  | .sort s => .sort s
  | .var k => .var k
  | .app (.lam _ t) u => subst0 (compDev u) (compDev t)
  | .app t u => .app (compDev t) (compDev u)
  | .lam A t => .lam (compDev A) (compDev t)
  | .pi A B => .pi (compDev A) (compDev B)

/-- Reflexivity of parallel reduction. -/
theorem ParStep.refl {S : Type} (t : PTerm S) : ParStep t t := by
  induction t with
  | sort s => exact .sort s
  | var k => exact .var k
  | app _ _ iht ihu => exact .app iht ihu
  | lam _ _ ihA iht => exact .lam ihA iht
  | pi _ _ ihA ihB => exact .pi ihA ihB

/-- Every one-step `β`-reduction is a parallel reduction step. -/
theorem BetaStep.toParStep {S : Type} {t u : PTerm S} (h : BetaStep t u) : ParStep t u := by
  induction h with
  | beta => exact .beta (.refl _) (.refl _)
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih
  | lamTy _ ih => exact .lam ih (.refl _)
  | lamBody _ ih => exact .lam (.refl _) ih
  | piTy _ ih => exact .pi ih (.refl _)
  | piBody _ ih => exact .pi (.refl _) ih

/-- Every parallel reduction step decomposes into a multi-step `β`-reduction. -/
theorem ParStep.toBetaStar {S : Type} {t u : PTerm S} (h : ParStep t u) : BetaStar t u := by
  induction h with
  | sort _ => exact .refl _
  | var _ => exact .refl _
  | app _ _ iht ihu => exact BetaStar.app iht ihu
  | lam _ _ ihA iht => exact BetaStar.lam ihA iht
  | pi _ _ ihA ihB => exact BetaStar.pi ihA ihB
  | @beta A t₀ t₀' u₀ u₀' _ _ iht ihu =>
    have h1 : BetaStar (.app (.lam A t₀) u₀) (.app (.lam A t₀') u₀') :=
      BetaStar.app (BetaStar.lam (.refl A) iht) ihu
    exact h1.trans (BetaStep.beta.toStar)

/-- Transitivity of `ParStar`. -/
theorem ParStar.trans {S : Type} {t u v : PTerm S}
    (h₁ : ParStar t u) (h₂ : ParStar u v) : ParStar t v := by
  induction h₁ with
  | refl _ => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

/-- `BetaStar` embeds into `ParStar`. -/
theorem BetaStar.toParStar {S : Type} {t u : PTerm S} (h : BetaStar t u) : ParStar t u := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact .head hstep.toParStep ih

/-- `ParStar` embeds into `BetaStar`. -/
theorem ParStar.toBetaStar {S : Type} {t u : PTerm S} (h : ParStar t u) : BetaStar t u := by
  induction h with
  | refl _ => exact .refl _
  | head hstep _ ih => exact hstep.toBetaStar.trans ih

/-- Parallel reduction is stable under arbitrary variable renaming. -/
theorem ParStep.ren {S : Type} {t u : PTerm S} (h : ParStep t u) (ρ : Nat → Nat) :
    ParStep (CH88PureTypeSystemCore.ren ρ t) (CH88PureTypeSystemCore.ren ρ u) := by
  induction h generalizing ρ with
  | sort s => exact .sort s
  | var k => exact .var (ρ k)
  | app _ _ iht ihu => exact .app (iht ρ) (ihu ρ)
  | lam _ _ ihA iht => exact .lam (ihA ρ) (iht (upRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (upRen ρ))
  | beta _ _ iht ihu =>
    rw [ren_subst0]
    exact .beta (iht (upRen ρ)) (ihu ρ)

/-- Parallel reduction is stable under simultaneous parallel substitution. -/
theorem ParStep.subst {S : Type} {t t' : PTerm S} {σ τ : Nat → PTerm S}
    (ht : ParStep t t') (hσ : ∀ k, ParStep (σ k) (τ k)) :
    ParStep (CH88PureTypeSystemCore.subst σ t) (CH88PureTypeSystemCore.subst τ t') := by
  induction ht generalizing σ τ with
  | sort s => exact .sort s
  | var k => exact hσ k
  | app _ _ iht ihu => exact .app (iht hσ) (ihu hσ)
  | lam _ _ ihA iht =>
    refine .lam (ihA hσ) (iht ?_)
    intro k
    cases k with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren Nat.succ
  | pi _ _ ihA ihB =>
    refine .pi (ihA hσ) (ihB ?_)
    intro k
    cases k with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren Nat.succ
  | beta _ _ iht ihu =>
    rw [subst_subst0]
    refine .beta (iht ?_) (ihu hσ)
    intro k
    cases k with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren Nat.succ

/-- Parallel reduction is compatible with single-variable `β`-substitution. -/
theorem ParStep.subst0 {S : Type} {t t' u u' : PTerm S}
    (ht : ParStep t t') (hu : ParStep u u') :
    ParStep (CH88PureTypeSystemCore.subst0 u t) (CH88PureTypeSystemCore.subst0 u' t') := by
  refine ht.subst ?_
  intro k
  cases k with
  | zero => exact hu
  | succ n => exact .var n

/-- **Takahashi Triangle Property (`parStep_compDev`):**
Every parallel reduct `u` of `t` reduces in one parallel step to the complete development
`compDev t`. -/
theorem parStep_compDev {S : Type} {t u : PTerm S} (h : ParStep t u) :
    ParStep u (compDev t) := by
  induction h with
  | sort s => exact .sort s
  | var k => exact .var k
  | lam _ _ ihA iht => exact .lam ihA iht
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | beta _ _ iht ihu => exact iht.subst0 ihu
  | @app f f' a a' hf ha ihf iha =>
    cases hf with
    | lam hA hbody =>
      cases ihf with
      | lam _ ihbody => exact .beta ihbody iha
    | sort _ => exact .app ihf iha
    | var _ => exact .app ihf iha
    | app _ _ => exact .app ihf iha
    | pi _ _ => exact .app ihf iha
    | beta _ _ => exact .app ihf iha

/-- **Diamond Property for Parallel Reduction (`parStep_diamond`):**
Any diverging pair of parallel steps closes in a single parallel step at `compDev t`. -/
theorem parStep_diamond {S : Type} {t u₁ u₂ : PTerm S}
    (h₁ : ParStep t u₁) (h₂ : ParStep t u₂) :
    ∃ w, ParStep u₁ w ∧ ParStep u₂ w :=
  ⟨compDev t, parStep_compDev h₁, parStep_compDev h₂⟩

/-- Strip lemma for parallel reduction: a single parallel step and a multi-step parallel
reduction join via one parallel step and a multi-step parallel reduction. -/
theorem parStar_strip {S : Type} {t u₁ u₂ : PTerm S}
    (h₁ : ParStep t u₁) (h₂ : ParStar t u₂) :
    ∃ w, ParStar u₁ w ∧ ParStep u₂ w := by
  induction h₂ generalizing u₁ with
  | refl _ => exact ⟨u₁, .refl u₁, h₁⟩
  | head hstep _ ih =>
    rcases parStep_diamond h₁ hstep with ⟨m, hm₁, hm₂⟩
    rcases ih hm₂ with ⟨w, hw₁, hw₂⟩
    exact ⟨w, .head hm₁ hw₁, hw₂⟩

/-- Confluence of multi-step parallel reduction `ParStar`. -/
theorem parStar_confluent {S : Type} {t u₁ u₂ : PTerm S}
    (h₁ : ParStar t u₁) (h₂ : ParStar t u₂) :
    ∃ w, ParStar u₁ w ∧ ParStar u₂ w := by
  induction h₁ generalizing u₂ with
  | refl _ => exact ⟨u₂, h₂, .refl u₂⟩
  | head hstep _ ih =>
    rcases parStar_strip hstep h₂ with ⟨m, hm₁, hm₂⟩
    rcases ih hm₁ with ⟨w, hw₁, hw₂⟩
    exact ⟨w, hw₁, .head hm₂ hw₂⟩

/-- **Church–Rosser Confluence (`ch88_pts_confluent`):**
For every Pure Type System sort alphabet `S`, full `β`-reduction `BetaStar` is confluent. -/
theorem ch88_pts_confluent {S : Type} {t u₁ u₂ : PTerm S}
    (h₁ : BetaStar t u₁) (h₂ : BetaStar t u₂) :
    ∃ w, BetaStar u₁ w ∧ BetaStar u₂ w := by
  rcases parStar_confluent h₁.toParStar h₂.toParStar with ⟨w, hw₁, hw₂⟩
  exact ⟨w, hw₁.toBetaStar, hw₂.toBetaStar⟩

/-- **Church–Rosser Characterization of `β`-Conversion (`ch88_betaConv_joinable`):**
Two PTS terms are `β`-convertible if and only if they share a common `β`-reduct. -/
theorem ch88_betaConv_joinable {S : Type} {t u : PTerm S} :
    BetaConv t u ↔ ∃ w, BetaStar t w ∧ BetaStar u w := by
  constructor
  · intro h
    induction h with
    | refl t => exact ⟨t, .refl t, .refl t⟩
    | step hstep => exact ⟨_, hstep.toStar, .refl _⟩
    | symm _ ih =>
      rcases ih with ⟨w, h₁, h₂⟩
      exact ⟨w, h₂, h₁⟩
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, ht₁, hu₁⟩
      rcases ih₂ with ⟨w₂, hu₂, hv₂⟩
      rcases ch88_pts_confluent hu₁ hu₂ with ⟨w, hw₁, hw₂⟩
      exact ⟨w, ht₁.trans hw₁, hv₂.trans hw₂⟩
  · rintro ⟨w, ht, hu⟩
    exact .trans ht.toConv (.symm hu.toConv)

/-- A sort has no `β`-reducts other than itself. -/
theorem betaStar_sort_inv {S : Type} {s : S} {t : PTerm S}
    (h : BetaStar (.sort s) t) : t = .sort s := by
  generalize heq : PTerm.sort s = a at h
  induction h with
  | refl _ => subst heq; rfl
  | head hstep _ _ =>
    subst heq
    cases hstep

/-- A variable has no `β`-reducts other than itself. -/
theorem betaStar_var_inv {S : Type} {k : Nat} {t : PTerm S}
    (h : BetaStar (.var k) t) : t = .var k := by
  generalize heq : PTerm.var (S := S) k = a at h
  induction h with
  | refl _ => subst heq; rfl
  | head hstep _ _ =>
    subst heq
    cases hstep

/-- Every `β`-reduct of a `Π`-type is a `Π`-type whose domain and codomain are `β`-reducts. -/
theorem betaStar_pi_inv {S : Type} {A B t : PTerm S}
    (h : BetaStar (.pi A B) t) :
    ∃ A' B', t = .pi A' B' ∧ BetaStar A A' ∧ BetaStar B B' := by
  generalize heq : PTerm.pi A B = a at h
  induction h generalizing A B with
  | refl _ =>
    subst heq
    exact ⟨A, B, rfl, .refl A, .refl B⟩
  | head hstep _ ih =>
    subst heq
    cases hstep with
    | piTy hA =>
      rcases ih rfl with ⟨A', B', rfl, hAA', hBB'⟩
      exact ⟨A', B', rfl, .head hA hAA', hBB'⟩
    | piBody hB =>
      rcases ih rfl with ⟨A', B', rfl, hAA', hBB'⟩
      exact ⟨A', B', rfl, hAA', .head hB hBB'⟩

/-- **Sort Distinction (`ch88_sort_injective`):**
`β`-convertible sorts are syntactically identical. -/
theorem ch88_sort_injective {S : Type} {s₁ s₂ : S}
    (h : BetaConv (.sort s₁) (.sort s₂)) : s₁ = s₂ := by
  rcases ch88_betaConv_joinable.mp h with ⟨w, h₁, h₂⟩
  have hw₁ := betaStar_sort_inv h₁
  have hw₂ := betaStar_sort_inv h₂
  rw [hw₁] at hw₂
  cases hw₂
  rfl

/-- **`Π`-Injectivity (`ch88_pi_injective`):**
`β`-convertible `Π`-types have `β`-convertible domains and codomains. -/
theorem ch88_pi_injective {S : Type} {A₁ B₁ A₂ B₂ : PTerm S}
    (h : BetaConv (.pi A₁ B₁) (.pi A₂ B₂)) :
    BetaConv A₁ A₂ ∧ BetaConv B₁ B₂ := by
  rcases ch88_betaConv_joinable.mp h with ⟨w, h₁, h₂⟩
  rcases betaStar_pi_inv h₁ with ⟨A₁', B₁', rfl, hA₁, hB₁⟩
  rcases betaStar_pi_inv h₂ with ⟨A₂', B₂', heq, hA₂, hB₂⟩
  cases heq
  exact ⟨ch88_betaConv_joinable.mpr ⟨A₁', hA₁, hA₂⟩,
         ch88_betaConv_joinable.mpr ⟨B₁', hB₁, hB₂⟩⟩

/-- No sort is `β`-convertible to a `Π`-type. -/
theorem ch88_sort_ne_pi {S : Type} {s : S} {A B : PTerm S}
    (h : BetaConv (.sort s) (.pi A B)) : False := by
  rcases ch88_betaConv_joinable.mp h with ⟨w, h₁, h₂⟩
  have hw₁ := betaStar_sort_inv h₁
  rcases betaStar_pi_inv h₂ with ⟨A', B', hw₂, _, _⟩
  rw [hw₁] at hw₂
  cases hw₂

/-- No sort is `β`-convertible to a variable. -/
theorem ch88_sort_ne_var {S : Type} {s : S} {k : Nat}
    (h : BetaConv (.sort s) (.var k)) : False := by
  rcases ch88_betaConv_joinable.mp h with ⟨w, h₁, h₂⟩
  have hw₁ := betaStar_sort_inv h₁
  have hw₂ := betaStar_var_inv h₂
  rw [hw₁] at hw₂
  cases hw₂

/-- No variable is `β`-convertible to a `Π`-type. -/
theorem ch88_var_ne_pi {S : Type} {k : Nat} {A B : PTerm S}
    (h : BetaConv (.var k) (.pi A B)) : False := by
  rcases ch88_betaConv_joinable.mp h with ⟨w, h₁, h₂⟩
  have hw₁ := betaStar_var_inv h₁
  rcases betaStar_pi_inv h₂ with ⟨A', B', hw₂, _, _⟩
  rw [hw₁] at hw₂
  cases hw₂

/-! ## 5. Typing Contexts, Context Reduction, and the PTS Typing Judgment -/

/-- A de Bruijn typing context `Γ`: index `0` is the head of the list. -/
abbrev Ctx (S : Type) := List (PTerm S)

/-- Context lookup with de Bruijn shifting: `CtxLookup Γ k T` holds when variable `k` is bound in
`Γ` and its shifted type in `Γ` is `T`. -/
inductive CtxLookup {S : Type} : Ctx S → Nat → PTerm S → Prop
  -- Variable `0` in `A :: Γ` has type `shift1 A`.
  | zero {Γ A} : CtxLookup (A :: Γ) 0 (shift1 A)
  -- Variable `k + 1` in `A :: Γ` has type `shift1 B` when `k` has type `B` in `Γ`.
  | succ {Γ A B k} : CtxLookup Γ k B → CtxLookup (A :: Γ) (k + 1) (shift1 B)

/-- Context lookup is single-valued. -/
theorem CtxLookup.unique {S : Type} {Γ : Ctx S} {k : Nat} {A B : PTerm S}
    (h₁ : CtxLookup Γ k A) (h₂ : CtxLookup Γ k B) : A = B := by
  induction h₁ generalizing B with
  | zero =>
    cases h₂
    rfl
  | succ _ ih =>
    cases h₂ with
    | succ h₂' => rw [ih h₂']

/-- One-step `β`-reduction inside a single entry of a typing context. -/
inductive CtxStep {S : Type} : Ctx S → Ctx S → Prop
  -- Reduce the head binding type.
  | head {Γ A A'} : BetaStep A A' → CtxStep (A :: Γ) (A' :: Γ)
  -- Reduce an entry deeper in the context.
  | tail {Γ Γ' A} : CtxStep Γ Γ' → CtxStep (A :: Γ) (A :: Γ')

mutual
  /-- Well-formedness of a PTS typing context `Γ`. -/
  inductive ValidCtx {S : Type} (spec : PTSSpec S) : Ctx S → Prop
    -- The empty context is valid.
    | nil : ValidCtx spec []
    -- Extending a valid context `Γ` with a type `A` sorted in `Γ` yields a valid context.
    | cons {Γ A s} : ValidCtx spec Γ → HasType spec Γ A (.sort s) → ValidCtx spec (A :: Γ)

  /-- The Pure Type System typing judgment `Γ ⊢ t : A` under specification `spec`.
  Covers axioms, variables (subsuming Barendregt's Start & Weakening rules), dependent products,
  application, abstraction, and `β`-conversion. -/
  inductive HasType {S : Type} (spec : PTSSpec S) : Ctx S → PTerm S → PTerm S → Prop
    -- Axiom rule: `Γ ⊢ sort s₁ : sort s₂` for `(s₁, s₂) ∈ A` in any valid context `Γ`.
    | ax {Γ s₁ s₂} : ValidCtx spec Γ → spec.axiomRel s₁ s₂ →
        HasType spec Γ (.sort s₁) (.sort s₂)
    -- Variable rule: `Γ ⊢ var k : A` when `Γ` is valid and `CtxLookup Γ k A`.
    | var {Γ k A} : ValidCtx spec Γ → CtxLookup Γ k A →
        HasType spec Γ (.var k) A
    -- Dependent product rule `(s₁, s₂, s₃) ∈ R`: `Γ ⊢ Π x:A. B : sort s₃`.
    | pi {Γ A B s₁ s₂ s₃} :
        spec.ruleRel s₁ s₂ s₃ →
        HasType spec Γ A (.sort s₁) →
        HasType spec (A :: Γ) B (.sort s₂) →
        HasType spec Γ (.pi A B) (.sort s₃)
    -- Dependent application rule: `Γ ⊢ t u : B[0 := u]`.
    | app {Γ t u A B} :
        HasType spec Γ t (.pi A B) →
        HasType spec Γ u A →
        HasType spec Γ (.app t u) (subst0 u B)
    -- Abstraction rule: `Γ ⊢ λ x:A. t : Π x:A. B` when `Π x:A. B` is sorted.
    | lam {Γ A t B s} :
        HasType spec (A :: Γ) t B →
        HasType spec Γ (.pi A B) (.sort s) →
        HasType spec Γ (.lam A t) (.pi A B)
    -- Conversion rule: types may be replaced by `β`-convertible well-sorted types.
    | conv {Γ t A B s} :
        HasType spec Γ t A →
        HasType spec Γ B (.sort s) →
        BetaConv A B →
        HasType spec Γ t B
end

mutual
  /-- Specification inclusion preserves well-formed PTS contexts. -/
  theorem validCtx_subSpec {S : Type} {spec₁ spec₂ : PTSSpec S}
      (hsub : spec₁.SubSpec spec₂) {Γ : Ctx S} :
      ValidCtx spec₁ Γ → ValidCtx spec₂ Γ
    | .nil => .nil
    | .cons hΓ hA => .cons (validCtx_subSpec hsub hΓ) (pts_subSpec_embedding hsub hA)

  /-- Specification inclusion preserves PTS typing derivations: `SubSpec spec₁ spec₂ →
  HasType spec₁ Γ t A → HasType spec₂ Γ t A`. -/
  theorem pts_subSpec_embedding {S : Type} {spec₁ spec₂ : PTSSpec S}
      (hsub : spec₁.SubSpec spec₂) {Γ : Ctx S} {t A : PTerm S} :
      HasType spec₁ Γ t A → HasType spec₂ Γ t A
    | .ax hΓ hax => .ax (validCtx_subSpec hsub hΓ) (hsub.1 _ _ hax)
    | .var hΓ hlook => .var (validCtx_subSpec hsub hΓ) hlook
    | .pi hr hA hB =>
      .pi (hsub.2 _ _ _ hr) (pts_subSpec_embedding hsub hA) (pts_subSpec_embedding hsub hB)
    | .app ht hu => .app (pts_subSpec_embedding hsub ht) (pts_subSpec_embedding hsub hu)
    | .lam ht hpi => .lam (pts_subSpec_embedding hsub ht) (pts_subSpec_embedding hsub hpi)
    | .conv ht hB hc =>
      .conv (pts_subSpec_embedding hsub ht) (pts_subSpec_embedding hsub hB) hc
end

/-! ## 6. Barendregt's `λ`-Cube (All 8 Vertices) and `Type : Type` (`λ*`) -/

/-- The two sorts of Barendregt's `λ`-Cube: `star` (`⋆`, types/propositions) and `box` (`□`,
kinds). -/
inductive CubeSort : Type
  -- The sort `⋆` of types / propositions.
  | star
  -- The sort `□` of kinds (`⋆ : □`).
  | box
  deriving DecidableEq, Repr

/-- Parametric specification of Barendregt's `λ`-Cube:
- `rBoxStar = true` enables `(□, ⋆, ⋆)` (terms depending on types: polymorphism / System `F`),
- `rStarBox = true` enables `(⋆, □, □)` (types depending on terms: dependent types / `LF`),
- `rBoxBox = true` enables `(□, □, □)` (types depending on types: type operators / `λ<u>ω</u>`).
The base rule `(⋆, ⋆, ⋆)` and axiom `⋆ : □` are always present. -/
def cubeSpec (rBoxStar rStarBox rBoxBox : Bool) : PTSSpec CubeSort where
  axiomRel s₁ s₂ := s₁ = .star ∧ s₂ = .box
  ruleRel s₁ s₂ s₃ :=
    s₃ = s₂ ∧
      ((s₁ = .star ∧ s₂ = .star) ∨
       (rBoxStar = true ∧ s₁ = .box ∧ s₂ = .star) ∨
       (rStarBox = true ∧ s₁ = .star ∧ s₂ = .box) ∨
       (rBoxBox = true ∧ s₁ = .box ∧ s₂ = .box))

/-- Vertex 1 of the `λ`-Cube: Simply Typed Lambda Calculus `STLC` (`λ→`). -/
abbrev stlcSpec : PTSSpec CubeSort := cubeSpec false false false

/-- Vertex 2 of the `λ`-Cube: Girard–Reynolds System `F` (`λ2`, adds `(□, ⋆)`). -/
abbrev sysFSpec : PTSSpec CubeSort := cubeSpec true false false

/-- Vertex 3 of the `λ`-Cube: Edinburgh Logical Framework `LF` (`λP`, adds `(⋆, □)`). -/
abbrev lfSpec : PTSSpec CubeSort := cubeSpec false true false

/-- Vertex 4 of the `λ`-Cube: Weak higher-order `λ<u>ω</u>` (adds `(□, □)`). -/
abbrev lamOmegaWeakSpec : PTSSpec CubeSort := cubeSpec false false true

/-- Vertex 5 of the `λ`-Cube: Higher-order polymorphic System `F_ω` (`λω`, adds `(□, ⋆)` and
`(□, □)`). -/
abbrev sysFOmegaSpec : PTSSpec CubeSort := cubeSpec true false true

/-- Vertex 6 of the `λ`-Cube: Dependent polymorphic `λP2` (adds `(□, ⋆)` and `(⋆, □)`). -/
abbrev lamP2Spec : PTSSpec CubeSort := cubeSpec true true false

/-- Vertex 7 of the `λ`-Cube: Dependent type-operator `λP<u>ω</u>` (adds `(⋆, □)` and
`(□, □)`). -/
abbrev lamPOmegaSpec : PTSSpec CubeSort := cubeSpec false true true

/-- Vertex 8 (top) of the `λ`-Cube: Coquand–Huet Calculus of Constructions `CoC` (`λC`, all 4
rules `(⋆, ⋆)`, `(□, ⋆)`, `(⋆, □)`, `(□, □)`). -/
abbrev cocSpec : PTSSpec CubeSort := cubeSpec true true true

/-- Every vertex of Barendregt's `λ`-Cube is a functional PTS. -/
theorem cubeSpec_functional (rBoxStar rStarBox rBoxBox : Bool) :
    (cubeSpec rBoxStar rStarBox rBoxBox).Functional := by
  constructor
  · intro s s₁ s₂ ⟨_, h₁⟩ ⟨_, h₂⟩
    exact h₁.trans h₂.symm
  · intro s₁ s₂ s₃ s₃' ⟨h₁, _⟩ ⟨h₂, _⟩
    exact h₁.trans h₂.symm

/-- Monotonicity of `λ`-Cube specifications along the 3 Boolean axes. -/
theorem cubeSpec_subSpec {a₁ b₁ c₁ a₂ b₂ c₂ : Bool}
    (ha : a₁ = true → a₂ = true) (hb : b₁ = true → b₂ = true) (hc : c₁ = true → c₂ = true) :
    (cubeSpec a₁ b₁ c₁).SubSpec (cubeSpec a₂ b₂ c₂) := by
  constructor
  · intro s₁ s₂ h; exact h
  · intro s₁ s₂ s₃ ⟨heq, hdisj⟩
    refine ⟨heq, ?_⟩
    rcases hdisj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨ha h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hb h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hc h1, h2⟩))

/-- Every `λ`-Cube vertex embeds into `CoC` (`cocSpec`). -/
theorem cubeSpec_subSpec_coc (a b c : Bool) : (cubeSpec a b c).SubSpec cocSpec :=
  cubeSpec_subSpec (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Single sort of the impredicative `Type : Type` calculus `λ*`. -/
inductive StarSort : Type
  -- The unique self-typed sort `⋆ : ⋆`.
  | star
  deriving DecidableEq, Repr

/-- The non-stratified PTS `λ*` (`Type : Type`), where `⋆ : ⋆` and `(⋆, ⋆, ⋆)` holds. -/
def lambdaStarSpec : PTSSpec StarSort where
  axiomRel _ _ := True
  ruleRel _ _ _ := True

/-- `lambdaStarSpec` is also a functional PTS (its unique sort is a singleton). -/
theorem lambdaStarSpec_functional : lambdaStarSpec.Functional := by
  constructor
  · intro _ s₁ s₂ _ _; cases s₁; cases s₂; rfl
  · intro _ _ s₃ s₃' _ _; cases s₃; cases s₃'; rfl

end PNP.CH88PureTypeSystemCore
