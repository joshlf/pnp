/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Light Linear / Light Affine Logic (`LLL2`): Core Syntax, Typing, and Reduction

This module formalizes second-order intuitionistic Light Linear / Light Affine Logic (`LLL2`, also
known as `ILAL2`), following Jean-Yves Girard (1998, *Information & Computation* 143(2):175–204)
and Andrea Asperti & Luca Roversi (2002, *ACM TOCL* 3(1):137–175), using an explicit de Bruijn
term calculus with bounded-depth modalities. Compare Olivier Laurent's Coq `Yalla` library for
standard linear logic cut-elimination without light/polynomial-time stratification bounds.

## Modality Discipline and Linear Typing

- Types (`LLLTy`) extend intuitionistic multiplicative-additive linear types (`one`, `lolli`,
  `tensor`, `oplus`, `forallTy`) with two unary modalities: the exponential `!A` (`bang`) and the
  neutral paragraph modality `§A` (`para`).
- Exponential promotion (`lightProm`) admits **at most one** open `!`-premise (`arg? : Option
  LLLTerm`), enforcing Girard's light stratification constraint (`!`-boxes cannot merge multiple
  exponential premises without passing through `§`).
- Paragraph promotion (`paraProm`) takes an ordered list of premises of mixed `!` and `§` types
  (`Bs : List (Bool × LLLTy)`) and introduces `§C`, acting as a neutral functorial box that never
  admits contraction.
- Weakening (`weakenBang`) and binary contraction (`contractBang`) operate exclusively on `!A`.
  Base variable, unit, empty-`lightProm`, and empty-`paraProm` introductions permit unused affine
  assumptions (`occCount x t ≤ 1`), while context splitting (`CtxSplit`) remains strictly disjoint.
- `LLLStep` defines confluent single-step cut elimination and `weakenBang`/`contractBang`
  commuting conversions at elimination heads, preserving both typing
  (`lllStep_preserves_typing`) and modal box depth (`lllStep_preserves_depth`).
-/

namespace PNP.LightLinearLogic

/-! ## Section 1: Types, Type Renaming, and Type Substitution -/

/-- Second-order Light Linear / Light Affine Logic formulas (`LLLTy`) in de Bruijn representation. -/
inductive LLLTy where
  | tvar (idx : Nat)
  | one
  | lolli (dom cod : LLLTy)
  | tensor (left right : LLLTy)
  | oplus (left right : LLLTy)
  | bang (inner : LLLTy)
  | para (inner : LLLTy)
  | forallTy (body : LLLTy)
  deriving DecidableEq, Repr

/-- Structural AST size of an `LLLTy` formula. -/
def tySize : LLLTy → Nat
  | .tvar _ => 1
  | .one => 1
  | .lolli A B => 1 + tySize A + tySize B
  | .tensor A B => 1 + tySize A + tySize B
  | .oplus A B => 1 + tySize A + tySize B
  | .bang A => 1 + tySize A
  | .para A => 1 + tySize A
  | .forallTy A => 1 + tySize A

/-- Lift a type-variable renaming `ρ` under one `forallTy` binder. -/
def liftTyRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Apply type-variable renaming `ρ` to an `LLLTy` formula. -/
def tyRename (ρ : Nat → Nat) : LLLTy → LLLTy
  | .tvar x => .tvar (ρ x)
  | .one => .one
  | .lolli A B => .lolli (tyRename ρ A) (tyRename ρ B)
  | .tensor A B => .tensor (tyRename ρ A) (tyRename ρ B)
  | .oplus A B => .oplus (tyRename ρ A) (tyRename ρ B)
  | .bang A => .bang (tyRename ρ A)
  | .para A => .para (tyRename ρ A)
  | .forallTy A => .forallTy (tyRename (liftTyRen ρ) A)

/-- Shift all free type variables up by `1` under binders. -/
def tyShift (A : LLLTy) : LLLTy :=
  tyRename Nat.succ A

/-- Lift a type substitution `σ` under one `forallTy` binder. -/
def liftTySubst (σ : Nat → LLLTy) : Nat → LLLTy
  | 0 => .tvar 0
  | n + 1 => tyShift (σ n)

/-- Apply simultaneous type substitution `σ` to an `LLLTy` formula. -/
def tySubst (σ : Nat → LLLTy) : LLLTy → LLLTy
  | .tvar x => σ x
  | .one => .one
  | .lolli A B => .lolli (tySubst σ A) (tySubst σ B)
  | .tensor A B => .tensor (tySubst σ A) (tySubst σ B)
  | .oplus A B => .oplus (tySubst σ A) (tySubst σ B)
  | .bang A => .bang (tySubst σ A)
  | .para A => .para (tySubst σ A)
  | .forallTy A => .forallTy (tySubst (liftTySubst σ) A)

/-- Substitute `B` for type variable `0` in `A`, shifting free variables down by `1`. -/
def tySubstTop (A B : LLLTy) : LLLTy :=
  tySubst (fun | 0 => B | n + 1 => .tvar n) A

/-- Iterate `.bang` `d` times around `A`. -/
def bangIter : Nat → LLLTy → LLLTy
  | 0, A => A
  | d + 1, A => .bang (bangIter d A)

/-- Iterate `.para` `d` times around `A`. -/
def paraIter : Nat → LLLTy → LLLTy
  | 0, A => A
  | d + 1, A => .para (paraIter d A)

/-- Map a type-variable renaming across an optional type context. -/
def ctxTyRename (ρ : Nat → Nat) (Γ : List (Option LLLTy)) : List (Option LLLTy) :=
  Γ.map (Option.map (tyRename ρ))

/-- Map a type substitution across an optional type context. -/
def ctxTySubst (σ : Nat → LLLTy) (Γ : List (Option LLLTy)) : List (Option LLLTy) :=
  Γ.map (Option.map (tySubst σ))

/-- Congruence lemma for `liftTyRen`. -/
theorem liftTyRen_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ x, liftTyRen ρ₁ x = liftTyRen ρ₂ x
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

/-- Congruence lemma for `tyRename`. -/
theorem tyRename_congr {ρ₁ ρ₂ : Nat → Nat} (A : LLLTy) (h : ∀ x, ρ₁ x = ρ₂ x) :
    tyRename ρ₁ A = tyRename ρ₂ A := by
  induction A generalizing ρ₁ ρ₂ with
  | tvar x => simp [tyRename, h x]
  | one => rfl
  | lolli A B ihA ihB => simp [tyRename, ihA h, ihB h]
  | tensor A B ihA ihB => simp [tyRename, ihA h, ihB h]
  | oplus A B ihA ihB => simp [tyRename, ihA h, ihB h]
  | bang A ih => simp [tyRename, ih h]
  | para A ih => simp [tyRename, ih h]
  | forallTy A ih => simp [tyRename, ih (liftTyRen_congr h)]

/-- Identity law for `tyRename`. -/
theorem tyRename_id (A : LLLTy) : tyRename id A = A := by
  induction A with
  | tvar _ => rfl
  | one => rfl
  | lolli A B ihA ihB => simp [tyRename, ihA, ihB]
  | tensor A B ihA ihB => simp [tyRename, ihA, ihB]
  | oplus A B ihA ihB => simp [tyRename, ihA, ihB]
  | bang A ih => simp [tyRename, ih]
  | para A ih => simp [tyRename, ih]
  | forallTy A ih =>
      simp only [tyRename]
      have h : tyRename (liftTyRen id) A = tyRename id A :=
        tyRename_congr A fun | 0 => rfl | _ + 1 => rfl
      rw [h, ih]

/-- Composition law for `tyRename`. -/
theorem tyRename_comp (ρ₁ ρ₂ : Nat → Nat) (A : LLLTy) :
    tyRename ρ₁ (tyRename ρ₂ A) = tyRename (ρ₁ ∘ ρ₂) A := by
  induction A generalizing ρ₁ ρ₂ with
  | tvar _ => rfl
  | one => rfl
  | lolli A B ihA ihB => simp [tyRename, ihA, ihB]
  | tensor A B ihA ihB => simp [tyRename, ihA, ihB]
  | oplus A B ihA ihB => simp [tyRename, ihA, ihB]
  | bang A ih => simp [tyRename, ih]
  | para A ih => simp [tyRename, ih]
  | forallTy A ih =>
      simp only [tyRename, ih]
      exact congrArg LLLTy.forallTy (tyRename_congr A fun | 0 => rfl | _ + 1 => rfl)

/-- Congruence lemma for `liftTySubst`. -/
theorem liftTySubst_congr {σ₁ σ₂ : Nat → LLLTy} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, liftTySubst σ₁ x = liftTySubst σ₂ x
  | 0 => rfl
  | n + 1 => congrArg tyShift (h n)

/-- Congruence lemma for `tySubst`. -/
theorem tySubst_congr {σ₁ σ₂ : Nat → LLLTy} (A : LLLTy) (h : ∀ x, σ₁ x = σ₂ x) :
    tySubst σ₁ A = tySubst σ₂ A := by
  induction A generalizing σ₁ σ₂ with
  | tvar x => exact h x
  | one => rfl
  | lolli A B ihA ihB => simp [tySubst, ihA h, ihB h]
  | tensor A B ihA ihB => simp [tySubst, ihA h, ihB h]
  | oplus A B ihA ihB => simp [tySubst, ihA h, ihB h]
  | bang A ih => simp [tySubst, ih h]
  | para A ih => simp [tySubst, ih h]
  | forallTy A ih => simp [tySubst, ih (liftTySubst_congr h)]

/-- Renaming expressed as a variable-valued type substitution. -/
theorem tyRename_eq_tySubst (ρ : Nat → Nat) (A : LLLTy) :
    tyRename ρ A = tySubst (fun x => .tvar (ρ x)) A := by
  induction A generalizing ρ with
  | tvar _ => rfl
  | one => rfl
  | lolli A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | tensor A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | oplus A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | bang A ih => simp [tyRename, tySubst, ih]
  | para A ih => simp [tyRename, tySubst, ih]
  | forallTy A ih =>
      simp only [tyRename, tySubst, ih]
      exact congrArg LLLTy.forallTy (tySubst_congr A fun | 0 => rfl | _ + 1 => rfl)

/-- Identity law for `tySubst`. -/
theorem tySubst_id (A : LLLTy) : tySubst LLLTy.tvar A = A := by
  have h1 : tySubst LLLTy.tvar A = tySubst (fun x => .tvar (id x)) A := rfl
  rw [h1, ← tyRename_eq_tySubst id A]
  exact tyRename_id A

/-- Commuting `tySubst` followed by `tyRename`. -/
theorem tyRename_tySubst (ρ : Nat → Nat) (σ : Nat → LLLTy) (A : LLLTy) :
    tyRename ρ (tySubst σ A) = tySubst (fun x => tyRename ρ (σ x)) A := by
  induction A generalizing ρ σ with
  | tvar _ => rfl
  | one => rfl
  | lolli A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | tensor A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | oplus A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | bang A ih => simp [tyRename, tySubst, ih]
  | para A ih => simp [tyRename, tySubst, ih]
  | forallTy A ih =>
      simp only [tyRename, tySubst, ih]
      apply congrArg LLLTy.forallTy
      apply tySubst_congr
      intro x
      cases x with
      | zero => rfl
      | succ n =>
          simp only [liftTySubst, tyShift, tyRename_comp]
          exact tyRename_congr (σ n) fun _ => rfl

/-- Commuting `tyRename` inside `tySubst`. -/
theorem tySubst_tyRename (σ : Nat → LLLTy) (ρ : Nat → Nat) (A : LLLTy) :
    tySubst σ (tyRename ρ A) = tySubst (fun x => σ (ρ x)) A := by
  induction A generalizing σ ρ with
  | tvar _ => rfl
  | one => rfl
  | lolli A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | tensor A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | oplus A B ihA ihB => simp [tyRename, tySubst, ihA, ihB]
  | bang A ih => simp [tyRename, tySubst, ih]
  | para A ih => simp [tyRename, tySubst, ih]
  | forallTy A ih =>
      simp only [tyRename, tySubst, ih]
      exact congrArg LLLTy.forallTy (tySubst_congr A fun | 0 => rfl | _ + 1 => rfl)

/-- Composition law for `tySubst`. -/
theorem tySubst_comp (σ₁ σ₂ : Nat → LLLTy) (A : LLLTy) :
    tySubst σ₁ (tySubst σ₂ A) = tySubst (fun x => tySubst σ₁ (σ₂ x)) A := by
  induction A generalizing σ₁ σ₂ with
  | tvar _ => rfl
  | one => rfl
  | lolli A B ihA ihB => simp [tySubst, ihA, ihB]
  | tensor A B ihA ihB => simp [tySubst, ihA, ihB]
  | oplus A B ihA ihB => simp [tySubst, ihA, ihB]
  | bang A ih => simp [tySubst, ih]
  | para A ih => simp [tySubst, ih]
  | forallTy A ih =>
      simp only [tySubst, ih]
      apply congrArg LLLTy.forallTy
      apply tySubst_congr
      intro x
      cases x with
      | zero => rfl
      | succ n =>
          simp only [liftTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]
          try exact tySubst_congr (σ₂ n) fun _ => rfl

/-- Commuting `tyRename` over `tySubstTop`. -/
theorem tyRename_tySubstTop (ρ : Nat → Nat) (A B : LLLTy) :
    tyRename ρ (tySubstTop A B) = tySubstTop (tyRename (liftTyRen ρ) A) (tyRename ρ B) := by
  simp only [tySubstTop, tyRename_tySubst, tySubst_tyRename]
  apply tySubst_congr
  intro x
  cases x <;> rfl

/-- Commuting `tySubst` over `tySubstTop`. -/
theorem tySubst_tySubstTop (σ : Nat → LLLTy) (A B : LLLTy) :
    tySubst σ (tySubstTop A B) = tySubstTop (tySubst (liftTySubst σ) A) (tySubst σ B) := by
  simp only [tySubstTop, tySubst_comp]
  apply tySubst_congr
  intro x
  cases x with
  | zero => rfl
  | succ n =>
      simp only [liftTySubst, tyShift, tySubst_tyRename, tySubst]
      exact ((tySubst_congr (σ n) fun _ => rfl).trans (tySubst_id (σ n))).symm

/-- Cancellation law `tySubstTop (tyShift A) B = A`. -/
theorem tySubstTop_tyShift (A B : LLLTy) : tySubstTop (tyShift A) B = A := by
  simp only [tySubstTop, tyShift, tySubst_tyRename]
  exact (tySubst_congr A fun _ => rfl).trans (tySubst_id A)

/-- `tyRename` distributes over `bangIter`. -/
theorem tyRename_bangIter (ρ : Nat → Nat) :
    ∀ d A, tyRename ρ (bangIter d A) = bangIter d (tyRename ρ A)
  | 0, _ => rfl
  | d + 1, A => congrArg LLLTy.bang (tyRename_bangIter ρ d A)

/-- `tyRename` distributes over `paraIter`. -/
theorem tyRename_paraIter (ρ : Nat → Nat) :
    ∀ d A, tyRename ρ (paraIter d A) = paraIter d (tyRename ρ A)
  | 0, _ => rfl
  | d + 1, A => congrArg LLLTy.para (tyRename_paraIter ρ d A)

/-- `tySubst` distributes over `bangIter`. -/
theorem tySubst_bangIter (σ : Nat → LLLTy) :
    ∀ d A, tySubst σ (bangIter d A) = bangIter d (tySubst σ A)
  | 0, _ => rfl
  | d + 1, A => congrArg LLLTy.bang (tySubst_bangIter σ d A)

/-- `tySubst` distributes over `paraIter`. -/
theorem tySubst_paraIter (σ : Nat → LLLTy) :
    ∀ d A, tySubst σ (paraIter d A) = paraIter d (tySubst σ A)
  | 0, _ => rfl
  | d + 1, A => congrArg LLLTy.para (tySubst_paraIter σ d A)

/-! ## Section 2: Pre-Terms, Metrics, Occurrence Counts, Renaming, and Substitution -/

/-- Pre-terms of second-order Light Linear / Light Affine Logic (`LLL2`). -/
inductive LLLTerm where
  | var (idx : Nat)
  | unitVal
  | letUnit (scrut body : LLLTerm)
  | lam (ty : LLLTy) (body : LLLTerm)
  | app (fn arg : LLLTerm)
  | pair (fst snd : LLLTerm)
  | letPair (scrut body : LLLTerm)
  | inl (rightTy : LLLTy) (val : LLLTerm)
  | inr (leftTy : LLLTy) (val : LLLTerm)
  | caseSum (env : List LLLTerm) (scrut inlBody inrBody : LLLTerm)
  | tLam (body : LLLTerm)
  | tApp (fn : LLLTerm) (argTy : LLLTy)
  | lightProm (arg? : Option LLLTerm) (body : LLLTerm)
  | paraProm (args : List LLLTerm) (body : LLLTerm)
  | weakenBang (scrut body : LLLTerm)
  | contractBang (scrut body : LLLTerm)
  deriving Repr

/-- Custom mutual structural induction principle for `LLLTerm`, `Option LLLTerm`, and
`List LLLTerm`. -/
theorem lllTerm_inductWithList {P : LLLTerm → Prop}
    {Popt : Option LLLTerm → Prop} {Plist : List LLLTerm → Prop}
    (hvar : ∀ x, P (.var x))
    (hunit : P .unitVal)
    (hletUnit : ∀ s b, P s → P b → P (.letUnit s b))
    (hlam : ∀ ty b, P b → P (.lam ty b))
    (happ : ∀ f a, P f → P a → P (.app f a))
    (hpair : ∀ a b, P a → P b → P (.pair a b))
    (hletPair : ∀ s b, P s → P b → P (.letPair s b))
    (hinl : ∀ ty v, P v → P (.inl ty v))
    (hinr : ∀ ty v, P v → P (.inr ty v))
    (hcase : ∀ env s u₁ u₂, Plist env → P s → P u₁ → P u₂ → P (.caseSum env s u₁ u₂))
    (htLam : ∀ b, P b → P (.tLam b))
    (htApp : ∀ f ty, P f → P (.tApp f ty))
    (hlight : ∀ arg? b, Popt arg? → P b → P (.lightProm arg? b))
    (hpara : ∀ args b, Plist args → P b → P (.paraProm args b))
    (hweak : ∀ s b, P s → P b → P (.weakenBang s b))
    (hcont : ∀ s b, P s → P b → P (.contractBang s b))
    (hnone : Popt none)
    (hsome : ∀ t, P t → Popt (some t))
    (hnil : Plist [])
    (hcons : ∀ t ts, P t → Plist ts → Plist (t :: ts)) :
    (∀ t, P t) ∧ (∀ o, Popt o) ∧ (∀ ts, Plist ts) := by
  have go : ∀ t, P t := fun t => by
    refine LLLTerm.recOn (motive_1 := P) (motive_2 := Plist) (motive_3 := Popt) t
      hvar hunit (fun s b ihs ihb => hletUnit s b ihs ihb)
      (fun ty b ihb => hlam ty b ihb)
      (fun f a ihf iha => happ f a ihf iha)
      (fun a b iha ihb => hpair a b iha ihb)
      (fun s b ihs ihb => hletPair s b ihs ihb)
      (fun ty v ihv => hinl ty v ihv)
      (fun ty v ihv => hinr ty v ihv)
      (fun env s u₁ u₂ ihe ihs ih₁ ih₂ => hcase env s u₁ u₂ ihe ihs ih₁ ih₂)
      (fun b ihb => htLam b ihb)
      (fun f ty ihf => htApp f ty ihf)
      (fun arg? b iho ihb => hlight arg? b iho ihb)
      (fun args b iha ihb => hpara args b iha ihb)
      (fun s b ihs ihb => hweak s b ihs ihb)
      (fun s b ihs ihb => hcont s b ihs ihb)
      hnil (fun t ts iht ihts => hcons t ts iht ihts)
      hnone (fun t iht => hsome t iht)
  refine ⟨go, ?_, ?_⟩
  · intro o; cases o with | none => exact hnone | some t => exact hsome t (go t)
  · intro ts; induction ts with | nil => exact hnil | cons t ts ih => exact hcons t ts (go t) ih

mutual
  private def beqTerm : LLLTerm → LLLTerm → Bool
    | .var x, .var y => x == y
    | .unitVal, .unitVal => true
    | .letUnit s₁ b₁, .letUnit s₂ b₂ => beqTerm s₁ s₂ && beqTerm b₁ b₂
    | .lam A₁ b₁, .lam A₂ b₂ => (A₁ == A₂) && beqTerm b₁ b₂
    | .app f₁ a₁, .app f₂ a₂ => beqTerm f₁ f₂ && beqTerm a₁ a₂
    | .pair a₁ b₁, .pair a₂ b₂ => beqTerm a₁ a₂ && beqTerm b₁ b₂
    | .letPair s₁ b₁, .letPair s₂ b₂ => beqTerm s₁ s₂ && beqTerm b₁ b₂
    | .inl A₁ v₁, .inl A₂ v₂ => (A₁ == A₂) && beqTerm v₁ v₂
    | .inr A₁ v₁, .inr A₂ v₂ => (A₁ == A₂) && beqTerm v₁ v₂
    | .caseSum e₁ s₁ u₁ v₁, .caseSum e₂ s₂ u₂ v₂ =>
        beqTermList e₁ e₂ && beqTerm s₁ s₂ && beqTerm u₁ u₂ && beqTerm v₁ v₂
    | .tLam b₁, .tLam b₂ => beqTerm b₁ b₂
    | .tApp f₁ A₁, .tApp f₂ A₂ => beqTerm f₁ f₂ && (A₁ == A₂)
    | .lightProm o₁ b₁, .lightProm o₂ b₂ => beqTermOpt o₁ o₂ && beqTerm b₁ b₂
    | .paraProm a₁ b₁, .paraProm a₂ b₂ => beqTermList a₁ a₂ && beqTerm b₁ b₂
    | .weakenBang s₁ b₁, .weakenBang s₂ b₂ => beqTerm s₁ s₂ && beqTerm b₁ b₂
    | .contractBang s₁ b₁, .contractBang s₂ b₂ => beqTerm s₁ s₂ && beqTerm b₁ b₂
    | _, _ => false

  private def beqTermOpt : Option LLLTerm → Option LLLTerm → Bool
    | none, none => true
    | some t₁, some t₂ => beqTerm t₁ t₂
    | _, _ => false

  private def beqTermList : List LLLTerm → List LLLTerm → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqTerm x y && beqTermList xs ys
    | _, _ => false
end

private theorem beqTerm_iff_all :
    (∀ a b, beqTerm a b = true ↔ a = b) ∧
    (∀ o₁ o₂, beqTermOpt o₁ o₂ = true ↔ o₁ = o₂) ∧
    (∀ xs ys, beqTermList xs ys = true ↔ xs = ys) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x b; cases b <;> simp [beqTerm]
  · intro b; cases b <;> simp [beqTerm]
  · intro s b ihs ihb b₂; cases b₂ <;> simp [beqTerm, ihs, ihb]
  · intro A b ihb b₂; cases b₂ <;> simp [beqTerm, ihb]
  · intro f a ihf iha b₂; cases b₂ <;> simp [beqTerm, ihf, iha]
  · intro a b iha ihb b₂; cases b₂ <;> simp [beqTerm, iha, ihb]
  · intro s b ihs ihb b₂; cases b₂ <;> simp [beqTerm, ihs, ihb]
  · intro A v ihv b₂; cases b₂ <;> simp [beqTerm, ihv]
  · intro A v ihv b₂; cases b₂ <;> simp [beqTerm, ihv]
  · intro env s u₁ u₂ ihe ihs ih1 ih2 b₂
    cases b₂ <;> simp [beqTerm, ihe, ihs, ih1, ih2, and_assoc]
  · intro b ihb b₂; cases b₂ <;> simp [beqTerm, ihb]
  · intro f A ihf b₂; cases b₂ <;> simp [beqTerm, ihf]
  · intro o b iho ihb b₂; cases b₂ <;> simp [beqTerm, iho, ihb]
  · intro args b iha ihb b₂; cases b₂ <;> simp [beqTerm, iha, ihb]
  · intro s b ihs ihb b₂; cases b₂ <;> simp [beqTerm, ihs, ihb]
  · intro s b ihs ihb b₂; cases b₂ <;> simp [beqTerm, ihs, ihb]
  · intro o₂; cases o₂ <;> simp [beqTermOpt]
  · intro t iht o₂; cases o₂ <;> simp [beqTermOpt, iht]
  · intro ys; cases ys <;> simp [beqTermList]
  · intro t ts iht ihts ys; cases ys <;> simp [beqTermList, iht, ihts]

instance : DecidableEq LLLTerm := fun a b =>
  if h : beqTerm a b = true then isTrue ((beqTerm_iff_all.1 a b).mp h)
  else isFalse fun he => h ((beqTerm_iff_all.1 a b).mpr he)

mutual
  /-- Structural AST size of an `LLLTerm` (`>= 1`). -/
  def termSize : LLLTerm → Nat
    | .var _ => 1
    | .unitVal => 1
    | .letUnit s b => 1 + termSize s + termSize b
    | .lam _ b => 1 + termSize b
    | .app f a => 1 + termSize f + termSize a
    | .pair a b => 1 + termSize a + termSize b
    | .letPair s b => 1 + termSize s + termSize b
    | .inl _ v => 1 + termSize v
    | .inr _ v => 1 + termSize v
    | .caseSum env s u₁ u₂ => 1 + termSizeList env + termSize s + termSize u₁ + termSize u₂
    | .tLam b => 1 + termSize b
    | .tApp f _ => 1 + termSize f
    | .lightProm arg? b => 1 + termSizeOpt arg? + termSize b
    | .paraProm args b => 1 + termSizeList args + termSize b
    | .weakenBang s b => 1 + termSize s + termSize b
    | .contractBang s b => 1 + termSize s + termSize b

  /-- Sum of `termSize` across an optional term argument. -/
  def termSizeOpt : Option LLLTerm → Nat
    | none => 0
    | some t => termSize t

  /-- Sum of `termSize` across a list of subterms. -/
  def termSizeList : List LLLTerm → Nat
    | [] => 0
    | t :: ts => termSize t + termSizeList ts
end

/-- `termSize` is strictly positive for every term. -/
theorem termSize_pos (t : LLLTerm) : 1 ≤ termSize t := by
  cases t <;> simp [termSize] <;> omega

/-- `termSizeList` decomposes over list append. -/
theorem termSizeList_append (xs ys : List LLLTerm) :
    termSizeList (xs ++ ys) = termSizeList xs + termSizeList ys := by
  induction xs with
  | nil => simp [termSizeList]
  | cons x xs ih => simp [termSizeList, ih, Nat.add_assoc]

mutual
  /-- Modal box nesting depth (`lightProm` and `paraProm` both increment depth by `1`). -/
  def boxDepth : LLLTerm → Nat
    | .var _ => 0
    | .unitVal => 0
    | .letUnit s b => max (boxDepth s) (boxDepth b)
    | .lam _ b => boxDepth b
    | .app f a => max (boxDepth f) (boxDepth a)
    | .pair a b => max (boxDepth a) (boxDepth b)
    | .letPair s b => max (boxDepth s) (boxDepth b)
    | .inl _ v => boxDepth v
    | .inr _ v => boxDepth v
    | .caseSum env s u₁ u₂ =>
        max (max (boxDepthList env) (boxDepth s)) (max (boxDepth u₁) (boxDepth u₂))
    | .tLam b => boxDepth b
    | .tApp f _ => boxDepth f
    | .lightProm arg? b => max (boxDepthOpt arg?) (boxDepth b + 1)
    | .paraProm args b => max (boxDepthList args) (boxDepth b + 1)
    | .weakenBang s b => max (boxDepth s) (boxDepth b)
    | .contractBang s b => max (boxDepth s) (boxDepth b)

  /-- Maximum modal box depth across an optional term argument. -/
  def boxDepthOpt : Option LLLTerm → Nat
    | none => 0
    | some t => boxDepth t

  /-- Maximum modal box depth across a list of subterms. -/
  def boxDepthList : List LLLTerm → Nat
    | [] => 0
    | t :: ts => max (boxDepth t) (boxDepthList ts)
end

/-- `boxDepthList` distributes over list append via `max`. -/
theorem boxDepthList_append (xs ys : List LLLTerm) :
    boxDepthList (xs ++ ys) = max (boxDepthList xs) (boxDepthList ys) := by
  induction xs with
  | nil => simp [boxDepthList]
  | cons x xs ih => simp [boxDepthList, ih, Nat.max_assoc]

mutual
  /-- Count free occurrences of term variable `x` in `t`. Sealed box bodies (`lightProm`,
  `paraProm`, `caseSum` branches) bind their own local contexts and do not capture outer variables. -/
  def occCount (x : Nat) : LLLTerm → Nat
    | .var y => if x == y then 1 else 0
    | .unitVal => 0
    | .letUnit s b => occCount x s + occCount x b
    | .lam _ b => occCount (x + 1) b
    | .app f a => occCount x f + occCount x a
    | .pair a b => occCount x a + occCount x b
    | .letPair s b => occCount x s + occCount (x + 2) b
    | .inl _ v => occCount x v
    | .inr _ v => occCount x v
    | .caseSum env s _ _ => occCountList x env + occCount x s
    | .tLam b => occCount x b
    | .tApp f _ => occCount x f
    | .lightProm arg? _ => occCountOpt x arg?
    | .paraProm args _ => occCountList x args
    | .weakenBang s b => occCount x s + occCount x b
    | .contractBang s b => occCount x s + occCount (x + 2) b

  /-- Occurrence count of `x` in an optional term. -/
  def occCountOpt (x : Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => occCount x t

  /-- Sum of occurrence counts of `x` across a term list. -/
  def occCountList (x : Nat) : List LLLTerm → Nat
    | [] => 0
    | t :: ts => occCount x t + occCountList x ts
end

/-- `occCountList` is additive over list append. -/
theorem occCountList_append (x : Nat) (xs ys : List LLLTerm) :
    occCountList x (xs ++ ys) = occCountList x xs + occCountList x ys := by
  induction xs with
  | nil => simp [occCountList]
  | cons a xs ih => simp [occCountList, ih, Nat.add_assoc]

mutual
  /-- Boolean check that all free term variables in `t` lie strictly below `k`. -/
  def closedAt (k : Nat) : LLLTerm → Bool
    | .var y => decide (y < k)
    | .unitVal => true
    | .letUnit s b => closedAt k s && closedAt k b
    | .lam _ b => closedAt (k + 1) b
    | .app f a => closedAt k f && closedAt k a
    | .pair a b => closedAt k a && closedAt k b
    | .letPair s b => closedAt k s && closedAt (k + 2) b
    | .inl _ v => closedAt k v
    | .inr _ v => closedAt k v
    | .caseSum env s _ _ => closedAtList k env && closedAt k s
    | .tLam b => closedAt k b
    | .tApp f _ => closedAt k f
    | .lightProm arg? _ => closedAtOpt k arg?
    | .paraProm args _ => closedAtList k args
    | .weakenBang s b => closedAt k s && closedAt k b
    | .contractBang s b => closedAt k s && closedAt (k + 2) b

  /-- `closedAt` for an optional term. -/
  def closedAtOpt (k : Nat) : Option LLLTerm → Bool
    | none => true
    | some t => closedAt k t

  /-- `closedAt` for a list of terms. -/
  def closedAtList (k : Nat) : List LLLTerm → Bool
    | [] => true
    | t :: ts => closedAt k t && closedAtList k ts
end

/-- `closedAtList` distributes over list append via `&&`. -/
theorem closedAtList_append (k : Nat) (xs ys : List LLLTerm) :
    closedAtList k (xs ++ ys) = (closedAtList k xs && closedAtList k ys) := by
  induction xs with
  | nil => simp [closedAtList]
  | cons a xs ih => simp [closedAtList, ih, Bool.and_assoc]

/-- Lift a term-variable renaming `ρ` across `k` bound term variables. -/
def liftRen (k : Nat) (ρ : Nat → Nat) : Nat → Nat :=
  fun x => if x < k then x else ρ (x - k) + k

mutual
  /-- Apply term-variable renaming `ρ` to `t`, preserving sealed `lightProm`/`paraProm`/`caseSum`
  inner bodies. -/
  def rename (ρ : Nat → Nat) : LLLTerm → LLLTerm
    | .var x => .var (ρ x)
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (rename ρ s) (rename ρ b)
    | .lam ty b => .lam ty (rename (liftRen 1 ρ) b)
    | .app f a => .app (rename ρ f) (rename ρ a)
    | .pair a b => .pair (rename ρ a) (rename ρ b)
    | .letPair s b => .letPair (rename ρ s) (rename (liftRen 2 ρ) b)
    | .inl ty v => .inl ty (rename ρ v)
    | .inr ty v => .inr ty (rename ρ v)
    | .caseSum env s u₁ u₂ => .caseSum (renameList ρ env) (rename ρ s) u₁ u₂
    | .tLam b => .tLam (rename ρ b)
    | .tApp f ty => .tApp (rename ρ f) ty
    | .lightProm arg? b => .lightProm (renameOpt ρ arg?) b
    | .paraProm args b => .paraProm (renameList ρ args) b
    | .weakenBang s b => .weakenBang (rename ρ s) (rename ρ b)
    | .contractBang s b => .contractBang (rename ρ s) (rename (liftRen 2 ρ) b)

  /-- Apply `rename ρ` to an optional term. -/
  def renameOpt (ρ : Nat → Nat) : Option LLLTerm → Option LLLTerm
    | none => none
    | some t => some (rename ρ t)

  /-- Map `rename ρ` across a list of terms. -/
  def renameList (ρ : Nat → Nat) : List LLLTerm → List LLLTerm
    | [] => []
    | t :: ts => rename ρ t :: renameList ρ ts
end

/-- `renameList` maps cleanly across list append. -/
theorem renameList_append (ρ : Nat → Nat) (xs ys : List LLLTerm) :
    renameList ρ (xs ++ ys) = renameList ρ xs ++ renameList ρ ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [renameList, ih]

mutual
  /-- Apply simultaneous type substitution `σ` to every type annotation inside an `LLLTerm`. -/
  def tySubstTerm (σ : Nat → LLLTy) : LLLTerm → LLLTerm
    | .var x => .var x
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (tySubstTerm σ s) (tySubstTerm σ b)
    | .lam ty b => .lam (tySubst σ ty) (tySubstTerm σ b)
    | .app f a => .app (tySubstTerm σ f) (tySubstTerm σ a)
    | .pair a b => .pair (tySubstTerm σ a) (tySubstTerm σ b)
    | .letPair s b => .letPair (tySubstTerm σ s) (tySubstTerm σ b)
    | .inl ty v => .inl (tySubst σ ty) (tySubstTerm σ v)
    | .inr ty v => .inr (tySubst σ ty) (tySubstTerm σ v)
    | .caseSum env s u₁ u₂ =>
        .caseSum (tySubstTermList σ env) (tySubstTerm σ s)
          (tySubstTerm σ u₁) (tySubstTerm σ u₂)
    | .tLam b => .tLam (tySubstTerm (liftTySubst σ) b)
    | .tApp f ty => .tApp (tySubstTerm σ f) (tySubst σ ty)
    | .lightProm arg? b => .lightProm (tySubstTermOpt σ arg?) (tySubstTerm σ b)
    | .paraProm args b => .paraProm (tySubstTermList σ args) (tySubstTerm σ b)
    | .weakenBang s b => .weakenBang (tySubstTerm σ s) (tySubstTerm σ b)
    | .contractBang s b => .contractBang (tySubstTerm σ s) (tySubstTerm σ b)

  /-- Apply `tySubstTerm σ` to an optional term. -/
  def tySubstTermOpt (σ : Nat → LLLTy) : Option LLLTerm → Option LLLTerm
    | none => none
    | some t => some (tySubstTerm σ t)

  /-- Map `tySubstTerm σ` across a list of terms. -/
  def tySubstTermList (σ : Nat → LLLTy) : List LLLTerm → List LLLTerm
    | [] => []
    | t :: ts => tySubstTerm σ t :: tySubstTermList σ ts
end

/-- `tySubstTermList` distributes over list append. -/
theorem tySubstTermList_append (σ : Nat → LLLTy) (xs ys : List LLLTerm) :
    tySubstTermList σ (xs ++ ys) = tySubstTermList σ xs ++ tySubstTermList σ ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [tySubstTermList, ih]

/-- Apply type-variable renaming `ρ` across every type annotation inside `t`. -/
def tyRenameTerm (ρ : Nat → Nat) (t : LLLTerm) : LLLTerm :=
  tySubstTerm (fun x => .tvar (ρ x)) t

/-- Apply `tyRenameTerm ρ` to an optional term. -/
def tyRenameTermOpt (ρ : Nat → Nat) (o : Option LLLTerm) : Option LLLTerm :=
  tySubstTermOpt (fun x => .tvar (ρ x)) o

/-- Map `tyRenameTerm ρ` across a list of terms. -/
def tyRenameTermList (ρ : Nat → Nat) (ts : List LLLTerm) : List LLLTerm :=
  tySubstTermList (fun x => .tvar (ρ x)) ts

/-- Shift all free type annotations in `t` up by `1`. -/
def tyShiftTerm (t : LLLTerm) : LLLTerm :=
  tySubstTerm (fun x => .tvar (x + 1)) t

/-- Instantiate the outermost type abstraction binder in `body` with `argTy`. -/
def tySubstTermTop (body : LLLTerm) (argTy : LLLTy) : LLLTerm :=
  tySubstTerm (fun | 0 => argTy | n + 1 => .tvar n) body

/-- Lift a parallel term substitution `σ` across `k` bound term variables. -/
def liftSubst (k : Nat) (σ : Nat → LLLTerm) : Nat → LLLTerm :=
  fun x => if x < k then .var x else rename (· + k) (σ (x - k))

mutual
  /-- Apply simultaneous term substitution `σ` to `t`. Sealed `lightProm`, `paraProm`, and
  `caseSum` branches keep their own local variable scopes. -/
  def subst (σ : Nat → LLLTerm) : LLLTerm → LLLTerm
    | .var x => σ x
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (subst σ s) (subst σ b)
    | .lam ty b => .lam ty (subst (liftSubst 1 σ) b)
    | .app f a => .app (subst σ f) (subst σ a)
    | .pair a b => .pair (subst σ a) (subst σ b)
    | .letPair s b => .letPair (subst σ s) (subst (liftSubst 2 σ) b)
    | .inl ty v => .inl ty (subst σ v)
    | .inr ty v => .inr ty (subst σ v)
    | .caseSum env s u₁ u₂ => .caseSum (substList σ env) (subst σ s) u₁ u₂
    | .tLam b => .tLam (subst (fun x => tyShiftTerm (σ x)) b)
    | .tApp f ty => .tApp (subst σ f) ty
    | .lightProm arg? b => .lightProm (substOpt σ arg?) b
    | .paraProm args b => .paraProm (substList σ args) b
    | .weakenBang s b => .weakenBang (subst σ s) (subst σ b)
    | .contractBang s b => .contractBang (subst σ s) (subst (liftSubst 2 σ) b)

  /-- Apply `subst σ` to an optional term. -/
  def substOpt (σ : Nat → LLLTerm) : Option LLLTerm → Option LLLTerm
    | none => none
    | some t => some (subst σ t)

  /-- Map `subst σ` across a list of terms. -/
  def substList (σ : Nat → LLLTerm) : List LLLTerm → List LLLTerm
    | [] => []
    | t :: ts => subst σ t :: substList σ ts
end

/-- `substList` distributes across list append. -/
theorem substList_append (σ : Nat → LLLTerm) (xs ys : List LLLTerm) :
    substList σ (xs ++ ys) = substList σ xs ++ substList σ ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [substList, ih]

/-- Substitute a single term `v` for variable `0`, shifting other variables down by `1`. -/
def substTop (v body : LLLTerm) : LLLTerm :=
  subst (fun | 0 => v | x + 1 => .var x) body

/-- Substitute two terms `(v₀, v₁)` for variables `(0, 1)`, shifting variables `>= 2` down by `2`. -/
def substPair (v₀ v₁ body : LLLTerm) : LLLTerm :=
  subst (fun | 0 => v₀ | 1 => v₁ | x + 2 => .var x) body

/-- Substitute two terms `(v₀, v₁)` for `(0, 1)` while preserving outer variables `x + 2` in place
(used by `betaContract1`). -/
def substContract1 (v₀ v₁ body : LLLTerm) : LLLTerm :=
  subst (fun | 0 => v₀ | 1 => v₁ | x + 2 => .var (x + 2)) body

/-- Substitute a list prefix `vs` (`0 ↦ vs[0], ..., n-1 ↦ vs[n-1]`), shifting `>= vs.length` down. -/
def substPrefix (vs : List LLLTerm) (body : LLLTerm) : LLLTerm :=
  subst (fun x => if h : x < vs.length then vs[x]'h else .var (x - vs.length)) body

/-- Splice payload `v` (using `m` local assumptions at indices `0..m-1`) at index `i` inside a
`paraProm` body, shifting variables `< i` intact and `> i` by `m - 1`. -/
def substSplice (i m : Nat) (v body : LLLTerm) : LLLTerm :=
  subst (fun x =>
    if x < i then .var x
    else if x == i then rename (· + i) v
    else .var (x - 1 + m)) body

private theorem liftRen_congr (k : Nat) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ x, liftRen k ρ₁ x = liftRen k ρ₂ x := by
  intro x
  simp only [liftRen]
  by_cases hx : x < k
  · simp [hx]
  · simp [hx, h (x - k)]

private theorem liftRen_id (k : Nat) : ∀ x, liftRen k id x = id x := by
  intro x
  simp only [liftRen, id]
  by_cases hx : x < k
  · simp [hx]
  · simp [hx]; omega

private theorem liftRen_comp (k : Nat) (ρ₁ ρ₂ : Nat → Nat) :
    ∀ x, liftRen k ρ₁ (liftRen k ρ₂ x) = liftRen k (ρ₁ ∘ ρ₂) x := by
  intro x
  simp only [liftRen, Function.comp_apply]
  by_cases hx : x < k
  · simp [hx]
  · simp [hx]
    have hge : ¬ ρ₂ (x - k) + k < k := by omega
    simp [hge]

/-- Congruence lemma for `rename`, `renameOpt`, and `renameList`. -/
theorem rename_congr_all :
    (∀ t {ρ₁ ρ₂}, (∀ x, ρ₁ x = ρ₂ x) → rename ρ₁ t = rename ρ₂ t) ∧
    (∀ o {ρ₁ ρ₂}, (∀ x, ρ₁ x = ρ₂ x) → renameOpt ρ₁ o = renameOpt ρ₂ o) ∧
    (∀ ts {ρ₁ ρ₂}, (∀ x, ρ₁ x = ρ₂ x) → renameList ρ₁ ts = renameList ρ₂ ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ₁ ρ₂ h; simp [rename, h x]
  · intro ρ₁ ρ₂ _; rfl
  · intro s b ihs ihb ρ₁ ρ₂ h; simp [rename, ihs h, ihb h]
  · intro ty b ihb ρ₁ ρ₂ h; simp [rename, ihb (liftRen_congr 1 h)]
  · intro f a ihf iha ρ₁ ρ₂ h; simp [rename, ihf h, iha h]
  · intro a b iha ihb ρ₁ ρ₂ h; simp [rename, iha h, ihb h]
  · intro s b ihs ihb ρ₁ ρ₂ h; simp [rename, ihs h, ihb (liftRen_congr 2 h)]
  · intro ty v ihv ρ₁ ρ₂ h; simp [rename, ihv h]
  · intro ty v ihv ρ₁ ρ₂ h; simp [rename, ihv h]
  · intro env s u₁ u₂ ihe ihs _ _ ρ₁ ρ₂ h; simp [rename, ihe h, ihs h]
  · intro b ihb ρ₁ ρ₂ h; simp [rename, ihb h]
  · intro f ty ihf ρ₁ ρ₂ h; simp [rename, ihf h]
  · intro arg? b iho _ ρ₁ ρ₂ h; simp [rename, iho h]
  · intro args b iha _ ρ₁ ρ₂ h; simp [rename, iha h]
  · intro s b ihs ihb ρ₁ ρ₂ h; simp [rename, ihs h, ihb h]
  · intro s b ihs ihb ρ₁ ρ₂ h; simp [rename, ihs h, ihb (liftRen_congr 2 h)]
  · intro ρ₁ ρ₂ _; rfl
  · intro t iht ρ₁ ρ₂ h; simp [renameOpt, iht h]
  · intro ρ₁ ρ₂ _; rfl
  · intro t ts iht ihts ρ₁ ρ₂ h; simp [renameList, iht h, ihts h]

/-- Identity law for `rename`, `renameOpt`, and `renameList`. -/
theorem rename_id_all :
    (∀ t, rename id t = t) ∧ (∀ o, renameOpt id o = o) ∧ (∀ ts, renameList id ts = ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; rfl
  · rfl
  · intro s b ihs ihb; simp [rename, ihs, ihb]
  · intro ty b ihb; simp only [rename, rename_congr_all.1 b (liftRen_id 1), ihb]
  · intro f a ihf iha; simp only [rename, ihf, iha]
  · intro a b iha ihb; simp only [rename, iha, ihb]
  · intro s b ihs ihb; simp only [rename, ihs, rename_congr_all.1 b (liftRen_id 2), ihb]
  · intro ty v ihv; simp only [rename, ihv]
  · intro ty v ihv; simp only [rename, ihv]
  · intro env s _ _ ihe ihs _ _; simp only [rename, ihe, ihs]
  · intro b ihb; simp only [rename, ihb]
  · intro f ty ihf; simp only [rename, ihf]
  · intro arg? b iho _; simp only [rename, iho]
  · intro args b iha _; simp only [rename, iha]
  · intro s b ihs ihb; simp only [rename, ihs, ihb]
  · intro s b ihs ihb; simp only [rename, ihs, rename_congr_all.1 b (liftRen_id 2), ihb]
  · rfl
  · intro t iht; simp [renameOpt, iht]
  · rfl
  · intro t ts iht ihts; simp [renameList, iht, ihts]

/-- Composition law for `rename`, `renameOpt`, and `renameList`. -/
theorem rename_comp_all :
    (∀ t ρ₁ ρ₂, rename ρ₁ (rename ρ₂ t) = rename (ρ₁ ∘ ρ₂) t) ∧
    (∀ o ρ₁ ρ₂, renameOpt ρ₁ (renameOpt ρ₂ o) = renameOpt (ρ₁ ∘ ρ₂) o) ∧
    (∀ ts ρ₁ ρ₂, renameList ρ₁ (renameList ρ₂ ts) = renameList (ρ₁ ∘ ρ₂) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ₁ ρ₂; rfl
  · intro ρ₁ ρ₂; rfl
  · intro s b ihs ihb ρ₁ ρ₂; simp [rename, ihs, ihb]
  · intro ty b ihb ρ₁ ρ₂
    simp only [rename, ihb]
    exact congrArg (LLLTerm.lam ty) (rename_congr_all.1 b (liftRen_comp 1 ρ₁ ρ₂))
  · intro f a ihf iha ρ₁ ρ₂; simp [rename, ihf, iha]
  · intro a b iha ihb ρ₁ ρ₂; simp [rename, iha, ihb]
  · intro s b ihs ihb ρ₁ ρ₂
    simp only [rename, ihs, ihb]
    exact congrArg (LLLTerm.letPair (rename (ρ₁ ∘ ρ₂) s))
      (rename_congr_all.1 b (liftRen_comp 2 ρ₁ ρ₂))
  · intro ty v ihv ρ₁ ρ₂; simp [rename, ihv]
  · intro ty v ihv ρ₁ ρ₂; simp [rename, ihv]
  · intro env s _ _ ihe ihs _ _ ρ₁ ρ₂; simp [rename, ihe, ihs]
  · intro b ihb ρ₁ ρ₂; simp [rename, ihb]
  · intro f ty ihf ρ₁ ρ₂; simp [rename, ihf]
  · intro arg? b iho _ ρ₁ ρ₂; simp [rename, iho]
  · intro args b iha _ ρ₁ ρ₂; simp [rename, iha]
  · intro s b ihs ihb ρ₁ ρ₂; simp [rename, ihs, ihb]
  · intro s b ihs ihb ρ₁ ρ₂
    simp only [rename, ihs, ihb]
    exact congrArg (LLLTerm.contractBang (rename (ρ₁ ∘ ρ₂) s))
      (rename_congr_all.1 b (liftRen_comp 2 ρ₁ ρ₂))
  · intro ρ₁ ρ₂; rfl
  · intro t iht ρ₁ ρ₂; simp [renameOpt, iht]
  · intro ρ₁ ρ₂; rfl
  · intro t ts iht ihts ρ₁ ρ₂; simp [renameList, iht, ihts]

private theorem liftSubst_congr (k : Nat) {σ₁ σ₂ : Nat → LLLTerm} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ x, liftSubst k σ₁ x = liftSubst k σ₂ x := by
  intro x
  simp only [liftSubst]
  by_cases hx : x < k
  · simp [hx]
  · simp [hx, h (x - k)]

/-- Congruence lemma for `subst`, `substOpt`, and `substList`. -/
theorem subst_congr_all :
    (∀ t {σ₁ σ₂}, (∀ x, σ₁ x = σ₂ x) → subst σ₁ t = subst σ₂ t) ∧
    (∀ o {σ₁ σ₂}, (∀ x, σ₁ x = σ₂ x) → substOpt σ₁ o = substOpt σ₂ o) ∧
    (∀ ts {σ₁ σ₂}, (∀ x, σ₁ x = σ₂ x) → substList σ₁ ts = substList σ₂ ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ₁ σ₂ h; exact h x
  · intro σ₁ σ₂ _; rfl
  · intro s b ihs ihb σ₁ σ₂ h; simp [subst, ihs h, ihb h]
  · intro ty b ihb σ₁ σ₂ h; simp [subst, ihb (liftSubst_congr 1 h)]
  · intro f a ihf iha σ₁ σ₂ h; simp [subst, ihf h, iha h]
  · intro a b iha ihb σ₁ σ₂ h; simp [subst, iha h, ihb h]
  · intro s b ihs ihb σ₁ σ₂ h; simp [subst, ihs h, ihb (liftSubst_congr 2 h)]
  · intro ty v ihv σ₁ σ₂ h; simp [subst, ihv h]
  · intro ty v ihv σ₁ σ₂ h; simp [subst, ihv h]
  · intro env s _ _ ihe ihs _ _ σ₁ σ₂ h; simp [subst, ihe h, ihs h]
  · intro b ihb σ₁ σ₂ h; simp [subst, ihb fun x => congrArg tyShiftTerm (h x)]
  · intro f ty ihf σ₁ σ₂ h; simp [subst, ihf h]
  · intro arg? b iho _ σ₁ σ₂ h; simp [subst, iho h]
  · intro args b iha _ σ₁ σ₂ h; simp [subst, iha h]
  · intro s b ihs ihb σ₁ σ₂ h; simp [subst, ihs h, ihb h]
  · intro s b ihs ihb σ₁ σ₂ h; simp [subst, ihs h, ihb (liftSubst_congr 2 h)]
  · intro σ₁ σ₂ _; rfl
  · intro t iht σ₁ σ₂ h; simp [substOpt, iht h]
  · intro σ₁ σ₂ _; rfl
  · intro t ts iht ihts σ₁ σ₂ h; simp [substList, iht h, ihts h]

/-- Express `rename ρ` as variable substitution `subst (fun x => .var (ρ x))`. -/
theorem rename_eq_subst_all :
    (∀ t ρ, rename ρ t = subst (fun x => .var (ρ x)) t) ∧
    (∀ o ρ, renameOpt ρ o = substOpt (fun x => .var (ρ x)) o) ∧
    (∀ ts ρ, renameList ρ ts = substList (fun x => .var (ρ x)) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ; rfl
  · intro ρ; rfl
  · intro s b ihs ihb ρ; simp [rename, subst, ihs, ihb]
  · intro ty b ihb ρ
    simp only [rename, subst, ihb]
    refine congrArg (LLLTerm.lam ty) (subst_congr_all.1 b fun x => ?_)
    simp only [liftRen, liftSubst]
    by_cases hx : x < 1 <;> simp [hx, rename]
  · intro f a ihf iha ρ; simp [rename, subst, ihf, iha]
  · intro a b iha ihb ρ; simp [rename, subst, iha, ihb]
  · intro s b ihs ihb ρ
    simp only [rename, subst, ihs, ihb]
    refine congrArg (LLLTerm.letPair (subst (fun x => .var (ρ x)) s))
      (subst_congr_all.1 b fun x => ?_)
    simp only [liftRen, liftSubst]
    by_cases hx : x < 2 <;> simp [hx, rename]
  · intro ty v ihv ρ; simp [rename, subst, ihv]
  · intro ty v ihv ρ; simp [rename, subst, ihv]
  · intro env s _ _ ihe ihs _ _ ρ; simp [rename, subst, ihe, ihs]
  · intro b ihb ρ
    simp only [rename, subst, ihb]
    exact congrArg LLLTerm.tLam (subst_congr_all.1 b fun _ => rfl)
  · intro f ty ihf ρ; simp [rename, subst, ihf]
  · intro arg? b iho _ ρ; simp [rename, subst, iho]
  · intro args b iha _ ρ; simp [rename, subst, iha]
  · intro s b ihs ihb ρ; simp [rename, subst, ihs, ihb]
  · intro s b ihs ihb ρ
    simp only [rename, subst, ihs, ihb]
    refine congrArg (LLLTerm.contractBang (subst (fun x => .var (ρ x)) s))
      (subst_congr_all.1 b fun x => ?_)
    simp only [liftRen, liftSubst]
    by_cases hx : x < 2 <;> simp [hx, rename]
  · intro ρ; rfl
  · intro t iht ρ; simp [renameOpt, substOpt, iht]
  · intro ρ; rfl
  · intro t ts iht ihts ρ; simp [renameList, substList, iht, ihts]

/-- Identity law for `subst`. -/
theorem subst_id_all :
    (∀ t, subst LLLTerm.var t = t) ∧
    (∀ o, substOpt LLLTerm.var o = o) ∧
    (∀ ts, substList LLLTerm.var ts = ts) := by
  refine ⟨fun t => ?_, fun o => ?_, fun ts => ?_⟩
  · have h : subst LLLTerm.var t = rename id t := (rename_eq_subst_all.1 t id).symm
    rw [h]; exact rename_id_all.1 t
  · have h : substOpt LLLTerm.var o = renameOpt id o := (rename_eq_subst_all.2.1 o id).symm
    rw [h]; exact rename_id_all.2.1 o
  · have h : substList LLLTerm.var ts = renameList id ts := (rename_eq_subst_all.2.2 ts id).symm
    rw [h]; exact rename_id_all.2.2 ts

/-- Commuting `subst` over `rename` (`subst σ (rename ρ t) = subst (σ ∘ ρ) t`). -/
theorem subst_rename_all :
    (∀ t σ ρ, subst σ (rename ρ t) = subst (fun x => σ (ρ x)) t) ∧
    (∀ o σ ρ, substOpt σ (renameOpt ρ o) = substOpt (fun x => σ (ρ x)) o) ∧
    (∀ ts σ ρ, substList σ (renameList ρ ts) = substList (fun x => σ (ρ x)) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ ρ; rfl
  · intro σ ρ; rfl
  · intro s b ihs ihb σ ρ; simp [rename, subst, ihs, ihb]
  · intro ty b ihb σ ρ
    simp only [rename, subst, ihb]
    refine congrArg (LLLTerm.lam ty) (subst_congr_all.1 b fun x => ?_)
    simp only [liftRen, liftSubst]
    by_cases hx : x < 1
    · simp [hx]
    · have hge : ¬ ρ (x - 1) + 1 < 1 := by omega
      simp [hx, hge]
  · intro f a ihf iha σ ρ; simp [rename, subst, ihf, iha]
  · intro a b iha ihb σ ρ; simp [rename, subst, iha, ihb]
  · intro s b ihs ihb σ ρ
    simp only [rename, subst, ihs, ihb]
    refine congrArg (LLLTerm.letPair (subst (fun x => σ (ρ x)) s))
      (subst_congr_all.1 b fun x => ?_)
    simp only [liftRen, liftSubst]
    by_cases hx : x < 2
    · simp [hx]
    · have hge : ¬ ρ (x - 2) + 2 < 2 := by omega
      simp [hx, hge]
  · intro ty v ihv σ ρ; simp [rename, subst, ihv]
  · intro ty v ihv σ ρ; simp [rename, subst, ihv]
  · intro env s _ _ ihe ihs _ _ σ ρ; simp [rename, subst, ihe, ihs]
  · intro b ihb σ ρ; simp [rename, subst, ihb]
  · intro f ty ihf σ ρ; simp [rename, subst, ihf]
  · intro arg? b iho _ σ ρ; simp [rename, subst, iho]
  · intro args b iha _ σ ρ; simp [rename, subst, iha]
  · intro s b ihs ihb σ ρ; simp [rename, subst, ihs, ihb]
  · intro s b ihs ihb σ ρ
    simp only [rename, subst, ihs, ihb]
    refine congrArg (LLLTerm.contractBang (subst (fun x => σ (ρ x)) s))
      (subst_congr_all.1 b fun x => ?_)
    simp only [liftRen, liftSubst]
    by_cases hx : x < 2
    · simp [hx]
    · have hge : ¬ ρ (x - 2) + 2 < 2 := by omega
      simp [hx, hge]
  · intro σ ρ; rfl
  · intro t iht σ ρ; simp [renameOpt, substOpt, iht]
  · intro σ ρ; rfl
  · intro t ts iht ihts σ ρ; simp [renameList, substList, iht, ihts]

/-- Commuting `tySubstTerm` and term `rename`. -/
theorem tySubstTerm_rename_all :
    (∀ t σ ρ_tm, tySubstTerm σ (rename ρ_tm t) = rename ρ_tm (tySubstTerm σ t)) ∧
    (∀ o σ ρ_tm, tySubstTermOpt σ (renameOpt ρ_tm o) = renameOpt ρ_tm (tySubstTermOpt σ o)) ∧
    (∀ ts σ ρ_tm,
      tySubstTermList σ (renameList ρ_tm ts) = renameList ρ_tm (tySubstTermList σ ts)) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [tySubstTerm, tySubstTermOpt, tySubstTermList,
    rename, renameOpt, renameList]

/-- Commuting `tyRenameTerm` and term `rename`. -/
theorem tyRenameTerm_rename_all :
    (∀ t ρ_ty ρ_tm, tyRenameTerm ρ_ty (rename ρ_tm t) = rename ρ_tm (tyRenameTerm ρ_ty t)) ∧
    (∀ o ρ_ty ρ_tm,
      tyRenameTermOpt ρ_ty (renameOpt ρ_tm o) = renameOpt ρ_tm (tyRenameTermOpt ρ_ty o)) ∧
    (∀ ts ρ_ty ρ_tm,
      tyRenameTermList ρ_ty (renameList ρ_tm ts) = renameList ρ_tm (tyRenameTermList ρ_ty ts)) :=
  ⟨fun t ρ_ty ρ_tm => tySubstTerm_rename_all.1 t (fun x => .tvar (ρ_ty x)) ρ_tm,
   fun o ρ_ty ρ_tm => tySubstTerm_rename_all.2.1 o (fun x => .tvar (ρ_ty x)) ρ_tm,
   fun ts ρ_ty ρ_tm => tySubstTerm_rename_all.2.2 ts (fun x => .tvar (ρ_ty x)) ρ_tm⟩

/-- Commuting `rename` over `subst` (`rename ρ (subst σ t) = subst (rename ρ ∘ σ) t`). -/
theorem rename_subst_all :
    (∀ t ρ σ, rename ρ (subst σ t) = subst (fun x => rename ρ (σ x)) t) ∧
    (∀ o ρ σ, renameOpt ρ (substOpt σ o) = substOpt (fun x => rename ρ (σ x)) o) ∧
    (∀ ts ρ σ, renameList ρ (substList σ ts) = substList (fun x => rename ρ (σ x)) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ σ; rfl
  · intro ρ σ; rfl
  · intro s b ihs ihb ρ σ; simp [rename, subst, ihs, ihb]
  · intro ty b ihb ρ σ
    simp only [rename, subst, ihb]
    refine congrArg (LLLTerm.lam ty) (subst_congr_all.1 b fun x => ?_)
    simp only [liftSubst]
    by_cases hx : x < 1
    · simp [hx, liftRen, rename]
    · simp only [hx, ↓reduceIte, rename_comp_all.1]
      exact rename_congr_all.1 (σ (x - 1)) fun y => by simp [liftRen]
  · intro f a ihf iha ρ σ; simp [rename, subst, ihf, iha]
  · intro a b iha ihb ρ σ; simp [rename, subst, iha, ihb]
  · intro s b ihs ihb ρ σ
    simp only [rename, subst, ihs, ihb]
    refine congrArg (LLLTerm.letPair (subst (fun x => rename ρ (σ x)) s))
      (subst_congr_all.1 b fun x => ?_)
    simp only [liftSubst]
    by_cases hx : x < 2
    · simp [hx, liftRen, rename]
    · simp only [hx, ↓reduceIte, rename_comp_all.1]
      exact rename_congr_all.1 (σ (x - 2)) fun y => by
        simp only [Function.comp_apply, liftRen]
        have h : ¬ y + 2 < 2 := by omega
        simp [h]
  · intro ty v ihv ρ σ; simp [rename, subst, ihv]
  · intro ty v ihv ρ σ; simp [rename, subst, ihv]
  · intro env s _ _ ihe ihs _ _ ρ σ; simp [rename, subst, ihe, ihs]
  · intro b ihb ρ σ
    simp only [rename, subst, ihb]
    refine congrArg LLLTerm.tLam (subst_congr_all.1 b fun x => ?_)
    exact (tySubstTerm_rename_all.1 (σ x) (fun y => .tvar (y + 1)) ρ).symm
  · intro f ty ihf ρ σ; simp [rename, subst, ihf]
  · intro arg? b iho _ ρ σ; simp [rename, subst, iho]
  · intro args b iha _ ρ σ; simp [rename, subst, iha]
  · intro s b ihs ihb ρ σ; simp [rename, subst, ihs, ihb]
  · intro s b ihs ihb ρ σ
    simp only [rename, subst, ihs, ihb]
    refine congrArg (LLLTerm.contractBang (subst (fun x => rename ρ (σ x)) s))
      (subst_congr_all.1 b fun x => ?_)
    simp only [liftSubst]
    by_cases hx : x < 2
    · simp [hx, liftRen, rename]
    · simp only [hx, ↓reduceIte, rename_comp_all.1]
      exact rename_congr_all.1 (σ (x - 2)) fun y => by
        simp only [Function.comp_apply, liftRen]
        have h : ¬ y + 2 < 2 := by omega
        simp [h]
  · intro ρ σ; rfl
  · intro t iht ρ σ; simp [renameOpt, substOpt, iht]
  · intro ρ σ; rfl
  · intro t ts iht ihts ρ σ; simp [renameList, substList, iht, ihts]

/-- Renaming a term preserves `termSize`, `termSizeOpt`, and `termSizeList`. -/
theorem termSize_rename_all :
    (∀ t ρ, termSize (rename ρ t) = termSize t) ∧
    (∀ o ρ, termSizeOpt (renameOpt ρ o) = termSizeOpt o) ∧
    (∀ ts ρ, termSizeList (renameList ρ ts) = termSizeList ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [rename, renameOpt, renameList, termSize, termSizeOpt, termSizeList]

/-- Renaming a term preserves `boxDepth`, `boxDepthOpt`, and `boxDepthList`. -/
theorem boxDepth_rename_all :
    (∀ t ρ, boxDepth (rename ρ t) = boxDepth t) ∧
    (∀ o ρ, boxDepthOpt (renameOpt ρ o) = boxDepthOpt o) ∧
    (∀ ts ρ, boxDepthList (renameList ρ ts) = boxDepthList ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [rename, renameOpt, renameList, boxDepth, boxDepthOpt, boxDepthList]

/-- Type substitution on terms preserves `termSize`, `termSizeOpt`, and `termSizeList`. -/
theorem termSize_tySubstTerm_all :
    (∀ t σ, termSize (tySubstTerm σ t) = termSize t) ∧
    (∀ o σ, termSizeOpt (tySubstTermOpt σ o) = termSizeOpt o) ∧
    (∀ ts σ, termSizeList (tySubstTermList σ ts) = termSizeList ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [tySubstTerm, tySubstTermOpt, tySubstTermList,
    termSize, termSizeOpt, termSizeList]

/-- Type substitution on terms preserves `boxDepth`, `boxDepthOpt`, and `boxDepthList`. -/
theorem boxDepth_tySubstTerm_all :
    (∀ t σ, boxDepth (tySubstTerm σ t) = boxDepth t) ∧
    (∀ o σ, boxDepthOpt (tySubstTermOpt σ o) = boxDepthOpt o) ∧
    (∀ ts σ, boxDepthList (tySubstTermList σ ts) = boxDepthList ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [tySubstTerm, tySubstTermOpt, tySubstTermList,
    boxDepth, boxDepthOpt, boxDepthList]

/-- Type substitution on terms preserves `occCount`. -/
theorem occCount_tySubstTerm_all :
    (∀ t x σ, occCount x (tySubstTerm σ t) = occCount x t) ∧
    (∀ o x σ, occCountOpt x (tySubstTermOpt σ o) = occCountOpt x o) ∧
    (∀ ts x σ, occCountList x (tySubstTermList σ ts) = occCountList x ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [tySubstTerm, tySubstTermOpt, tySubstTermList,
    occCount, occCountOpt, occCountList]

/-- Type substitution on terms preserves `closedAt`. -/
theorem closedAt_tySubstTerm_all :
    (∀ t k σ, closedAt k (tySubstTerm σ t) = closedAt k t) ∧
    (∀ o k σ, closedAtOpt k (tySubstTermOpt σ o) = closedAtOpt k o) ∧
    (∀ ts k σ, closedAtList k (tySubstTermList σ ts) = closedAtList k ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [tySubstTerm, tySubstTermOpt, tySubstTermList,
    closedAt, closedAtOpt, closedAtList]

/-- Congruence lemma for `tySubstTerm`. -/
theorem tySubstTerm_congr_all :
    (∀ t {σ₁ σ₂}, (∀ x, σ₁ x = σ₂ x) → tySubstTerm σ₁ t = tySubstTerm σ₂ t) ∧
    (∀ o {σ₁ σ₂}, (∀ x, σ₁ x = σ₂ x) → tySubstTermOpt σ₁ o = tySubstTermOpt σ₂ o) ∧
    (∀ ts {σ₁ σ₂}, (∀ x, σ₁ x = σ₂ x) → tySubstTermList σ₁ ts = tySubstTermList σ₂ ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro _ _ _; rfl
  · intro s b ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ih1 h, ih2 h]
  · intro ty b ih σ₁ σ₂ h; simp [tySubstTerm, tySubst_congr ty h, ih h]
  · intro f a ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ih1 h, ih2 h]
  · intro a b ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ih1 h, ih2 h]
  · intro s b ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ih1 h, ih2 h]
  · intro ty v ih σ₁ σ₂ h; simp [tySubstTerm, tySubst_congr ty h, ih h]
  · intro ty v ih σ₁ σ₂ h; simp [tySubstTerm, tySubst_congr ty h, ih h]
  · intro env s u₁ u₂ ihe ihs ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ihe h, ihs h, ih1 h, ih2 h]
  · intro b ih σ₁ σ₂ h; simp [tySubstTerm, ih (liftTySubst_congr h)]
  · intro f ty ih σ₁ σ₂ h; simp [tySubstTerm, tySubst_congr ty h, ih h]
  · intro arg? b iho ihb σ₁ σ₂ h; simp [tySubstTerm, iho h, ihb h]
  · intro args b iha ihb σ₁ σ₂ h; simp [tySubstTerm, iha h, ihb h]
  · intro s b ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ih1 h, ih2 h]
  · intro s b ih1 ih2 σ₁ σ₂ h; simp [tySubstTerm, ih1 h, ih2 h]
  · intro _ _ _; rfl
  · intro t ih σ₁ σ₂ h; simp [tySubstTermOpt, ih h]
  · intro _ _ _; rfl
  · intro t ts iht ihts σ₁ σ₂ h; simp [tySubstTermList, iht h, ihts h]

/-- Congruence lemma for `tyRenameTerm`. -/
theorem tyRenameTerm_congr_all :
    (∀ t {ρ₁ ρ₂}, (∀ x, ρ₁ x = ρ₂ x) → tyRenameTerm ρ₁ t = tyRenameTerm ρ₂ t) ∧
    (∀ o {ρ₁ ρ₂}, (∀ x, ρ₁ x = ρ₂ x) → tyRenameTermOpt ρ₁ o = tyRenameTermOpt ρ₂ o) ∧
    (∀ ts {ρ₁ ρ₂}, (∀ x, ρ₁ x = ρ₂ x) → tyRenameTermList ρ₁ ts = tyRenameTermList ρ₂ ts) :=
  ⟨fun t {_ _} h => tySubstTerm_congr_all.1 t fun x => congrArg LLLTy.tvar (h x),
   fun o {_ _} h => tySubstTerm_congr_all.2.1 o fun x => congrArg LLLTy.tvar (h x),
   fun ts {_ _} h => tySubstTerm_congr_all.2.2 ts fun x => congrArg LLLTy.tvar (h x)⟩

/-- Identity law for `tySubstTerm`. -/
theorem tySubstTerm_id_all :
    (∀ t, tySubstTerm LLLTy.tvar t = t) ∧
    (∀ o, tySubstTermOpt LLLTy.tvar o = o) ∧
    (∀ ts, tySubstTermList LLLTy.tvar ts = ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; rfl
  · rfl
  · intro s b ih1 ih2; simp [tySubstTerm, ih1, ih2]
  · intro ty b ih; simp [tySubstTerm, tySubst_id, ih]
  · intro f a ih1 ih2; simp [tySubstTerm, ih1, ih2]
  · intro a b ih1 ih2; simp [tySubstTerm, ih1, ih2]
  · intro s b ih1 ih2; simp [tySubstTerm, ih1, ih2]
  · intro ty v ih; simp [tySubstTerm, tySubst_id, ih]
  · intro ty v ih; simp [tySubstTerm, tySubst_id, ih]
  · intro env s u₁ u₂ ihe ihs ih1 ih2; simp [tySubstTerm, ihe, ihs, ih1, ih2]
  · intro b ih
    simp only [tySubstTerm]
    have h : tySubstTerm (liftTySubst LLLTy.tvar) b = tySubstTerm LLLTy.tvar b :=
      tySubstTerm_congr_all.1 b fun | 0 => rfl | _ + 1 => rfl
    rw [h, ih]
  · intro f ty ih; simp [tySubstTerm, tySubst_id, ih]
  · intro arg? b iho ihb; simp [tySubstTerm, iho, ihb]
  · intro args b iha ihb; simp [tySubstTerm, iha, ihb]
  · intro s b ih1 ih2; simp [tySubstTerm, ih1, ih2]
  · intro s b ih1 ih2; simp [tySubstTerm, ih1, ih2]
  · rfl
  · intro t ih; simp [tySubstTermOpt, ih]
  · rfl
  · intro t ts iht ihts; simp [tySubstTermList, iht, ihts]

/-- Composition law for `tySubstTerm`. -/
theorem tySubstTerm_comp_all :
    (∀ t σ₁ σ₂,
      tySubstTerm σ₁ (tySubstTerm σ₂ t) = tySubstTerm (fun x => tySubst σ₁ (σ₂ x)) t) ∧
    (∀ o σ₁ σ₂,
      tySubstTermOpt σ₁ (tySubstTermOpt σ₂ o) = tySubstTermOpt (fun x => tySubst σ₁ (σ₂ x)) o) ∧
    (∀ ts σ₁ σ₂,
      tySubstTermList σ₁ (tySubstTermList σ₂ ts) =
        tySubstTermList (fun x => tySubst σ₁ (σ₂ x)) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ₁ σ₂; rfl
  · intro σ₁ σ₂; rfl
  · intro s b ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ih1, ih2]
  · intro ty b ih σ₁ σ₂; simp [tySubstTerm, tySubst_comp, ih]
  · intro f a ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ih1, ih2]
  · intro a b ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ih1, ih2]
  · intro s b ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ih1, ih2]
  · intro ty v ih σ₁ σ₂; simp [tySubstTerm, tySubst_comp, ih]
  · intro ty v ih σ₁ σ₂; simp [tySubstTerm, tySubst_comp, ih]
  · intro env s u₁ u₂ ihe ihs ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ihe, ihs, ih1, ih2]
  · intro b ih σ₁ σ₂
    simp only [tySubstTerm, ih]
    refine congrArg LLLTerm.tLam (tySubstTerm_congr_all.1 b fun | 0 => rfl | n + 1 => ?_)
    simp only [liftTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]
  · intro f ty ih σ₁ σ₂; simp [tySubstTerm, tySubst_comp, ih]
  · intro arg? b iho ihb σ₁ σ₂; simp [tySubstTerm, iho, ihb]
  · intro args b iha ihb σ₁ σ₂; simp [tySubstTerm, iha, ihb]
  · intro s b ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ih1, ih2]
  · intro s b ih1 ih2 σ₁ σ₂; simp [tySubstTerm, ih1, ih2]
  · intro σ₁ σ₂; rfl
  · intro t ih σ₁ σ₂; simp [tySubstTermOpt, ih]
  · intro σ₁ σ₂; rfl
  · intro t ts iht ihts σ₁ σ₂; simp [tySubstTermList, iht, ihts]

/-- Composition law for `tyRenameTerm`. -/
theorem tyRenameTerm_comp_all :
    (∀ t ρ₁ ρ₂, tyRenameTerm ρ₁ (tyRenameTerm ρ₂ t) = tyRenameTerm (ρ₁ ∘ ρ₂) t) ∧
    (∀ o ρ₁ ρ₂, tyRenameTermOpt ρ₁ (tyRenameTermOpt ρ₂ o) = tyRenameTermOpt (ρ₁ ∘ ρ₂) o) ∧
    (∀ ts ρ₁ ρ₂, tyRenameTermList ρ₁ (tyRenameTermList ρ₂ ts) = tyRenameTermList (ρ₁ ∘ ρ₂) ts) :=
  ⟨fun t ρ₁ ρ₂ => tySubstTerm_comp_all.1 t (fun x => .tvar (ρ₁ x)) (fun x => .tvar (ρ₂ x)),
   fun o ρ₁ ρ₂ => tySubstTerm_comp_all.2.1 o (fun x => .tvar (ρ₁ x)) (fun x => .tvar (ρ₂ x)),
   fun ts ρ₁ ρ₂ => tySubstTerm_comp_all.2.2 ts (fun x => .tvar (ρ₁ x)) (fun x => .tvar (ρ₂ x))⟩

/-- Commuting `tySubstTerm` over `tyRenameTerm`. -/
theorem tySubstTerm_tyRenameTerm_all :
    (∀ t σ ρ, tySubstTerm σ (tyRenameTerm ρ t) = tySubstTerm (fun x => σ (ρ x)) t) ∧
    (∀ o σ ρ, tySubstTermOpt σ (tyRenameTermOpt ρ o) = tySubstTermOpt (fun x => σ (ρ x)) o) ∧
    (∀ ts σ ρ, tySubstTermList σ (tyRenameTermList ρ ts) = tySubstTermList (fun x => σ (ρ x)) ts) :=
  ⟨fun t σ ρ => tySubstTerm_comp_all.1 t σ (fun x => .tvar (ρ x)),
   fun o σ ρ => tySubstTerm_comp_all.2.1 o σ (fun x => .tvar (ρ x)),
   fun ts σ ρ => tySubstTerm_comp_all.2.2 ts σ (fun x => .tvar (ρ x))⟩

/-- Commuting `tyRenameTerm` over `tySubstTerm`. -/
theorem tyRenameTerm_tySubstTerm_all :
    (∀ t ρ σ, tyRenameTerm ρ (tySubstTerm σ t) = tySubstTerm (fun x => tyRename ρ (σ x)) t) ∧
    (∀ o ρ σ,
      tyRenameTermOpt ρ (tySubstTermOpt σ o) = tySubstTermOpt (fun x => tyRename ρ (σ x)) o) ∧
    (∀ ts ρ σ,
      tyRenameTermList ρ (tySubstTermList σ ts) = tySubstTermList (fun x => tyRename ρ (σ x)) ts) :=
  ⟨fun t ρ σ => (tySubstTerm_comp_all.1 t _ σ).trans
      (tySubstTerm_congr_all.1 t fun x => (tyRename_eq_tySubst ρ (σ x)).symm),
   fun o ρ σ => (tySubstTerm_comp_all.2.1 o _ σ).trans
      (tySubstTerm_congr_all.2.1 o fun x => (tyRename_eq_tySubst ρ (σ x)).symm),
   fun ts ρ σ => (tySubstTerm_comp_all.2.2 ts _ σ).trans
      (tySubstTerm_congr_all.2.2 ts fun x => (tyRename_eq_tySubst ρ (σ x)).symm)⟩

/-- Commuting `tySubstTerm` and term `subst`. -/
theorem tySubstTerm_subst_all :
    (∀ t σ_ty σ_tm,
      tySubstTerm σ_ty (subst σ_tm t) =
        subst (fun x => tySubstTerm σ_ty (σ_tm x)) (tySubstTerm σ_ty t)) ∧
    (∀ o σ_ty σ_tm,
      tySubstTermOpt σ_ty (substOpt σ_tm o) =
        substOpt (fun x => tySubstTerm σ_ty (σ_tm x)) (tySubstTermOpt σ_ty o)) ∧
    (∀ ts σ_ty σ_tm,
      tySubstTermList σ_ty (substList σ_tm ts) =
        substList (fun x => tySubstTerm σ_ty (σ_tm x)) (tySubstTermList σ_ty ts)) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ_ty σ_tm; rfl
  · intro σ_ty σ_tm; rfl
  · intro s b ihs ihb σ_ty σ_tm; simp [tySubstTerm, subst, ihs, ihb]
  · intro ty b ihb σ_ty σ_tm
    simp only [tySubstTerm, subst, ihb]
    refine congrArg (LLLTerm.lam (tySubst σ_ty ty))
      (subst_congr_all.1 (tySubstTerm σ_ty b) fun x => ?_)
    simp only [liftSubst]
    by_cases hx : x < 1
    · simp [hx, tySubstTerm]
    · simp [hx, tySubstTerm_rename_all.1]
  · intro f a ihf iha σ_ty σ_tm; simp [tySubstTerm, subst, ihf, iha]
  · intro a b iha ihb σ_ty σ_tm; simp [tySubstTerm, subst, iha, ihb]
  · intro s b ihs ihb σ_ty σ_tm
    simp only [tySubstTerm, subst, ihs, ihb]
    refine congrArg
      (LLLTerm.letPair (subst (fun x => tySubstTerm σ_ty (σ_tm x)) (tySubstTerm σ_ty s)))
      (subst_congr_all.1 (tySubstTerm σ_ty b) fun x => ?_)
    simp only [liftSubst]
    by_cases hx : x < 2
    · simp [hx, tySubstTerm]
    · simp [hx, tySubstTerm_rename_all.1]
  · intro ty v ihv σ_ty σ_tm; simp [tySubstTerm, subst, ihv]
  · intro ty v ihv σ_ty σ_tm; simp [tySubstTerm, subst, ihv]
  · intro env s _ _ ihe ihs _ _ σ_ty σ_tm; simp [tySubstTerm, subst, ihe, ihs]
  · intro b ihb σ_ty σ_tm
    simp only [tySubstTerm, subst, ihb]
    refine congrArg LLLTerm.tLam (subst_congr_all.1 (tySubstTerm (liftTySubst σ_ty) b) fun x => ?_)
    simp only [tyShiftTerm, tySubstTerm_comp_all.1]
    refine tySubstTerm_congr_all.1 (σ_tm x) fun y => ?_
    simp only [tySubst, liftTySubst, tyShift, tyRename_eq_tySubst]
  · intro f ty ihf σ_ty σ_tm; simp [tySubstTerm, subst, ihf]
  · intro arg? b iho _ σ_ty σ_tm; simp [tySubstTerm, subst, iho]
  · intro args b iha _ σ_ty σ_tm; simp [tySubstTerm, subst, iha]
  · intro s b ihs ihb σ_ty σ_tm; simp [tySubstTerm, subst, ihs, ihb]
  · intro s b ihs ihb σ_ty σ_tm
    simp only [tySubstTerm, subst, ihs, ihb]
    refine congrArg
      (LLLTerm.contractBang (subst (fun x => tySubstTerm σ_ty (σ_tm x)) (tySubstTerm σ_ty s)))
      (subst_congr_all.1 (tySubstTerm σ_ty b) fun x => ?_)
    simp only [liftSubst]
    by_cases hx : x < 2
    · simp [hx, tySubstTerm]
    · simp [hx, tySubstTerm_rename_all.1]
  · intro σ_ty σ_tm; rfl
  · intro t iht σ_ty σ_tm; simp [tySubstTermOpt, substOpt, iht]
  · intro σ_ty σ_tm; rfl
  · intro t ts iht ihts σ_ty σ_tm; simp [tySubstTermList, substList, iht, ihts]

/-- Commuting `tyRenameTerm` and term `subst`. -/
theorem tyRenameTerm_subst_all :
    (∀ t ρ σ, tyRenameTerm ρ (subst σ t) = subst (fun x => tyRenameTerm ρ (σ x)) (tyRenameTerm ρ t)) ∧
    (∀ o ρ σ,
      tyRenameTermOpt ρ (substOpt σ o) = substOpt (fun x => tyRenameTerm ρ (σ x)) (tyRenameTermOpt ρ o)) ∧
    (∀ ts ρ σ,
      tyRenameTermList ρ (substList σ ts) =
        substList (fun x => tyRenameTerm ρ (σ x)) (tyRenameTermList ρ ts)) :=
  ⟨fun t ρ σ => tySubstTerm_subst_all.1 t (fun x => .tvar (ρ x)) σ,
   fun o ρ σ => tySubstTerm_subst_all.2.1 o (fun x => .tvar (ρ x)) σ,
   fun ts ρ σ => tySubstTerm_subst_all.2.2 ts (fun x => .tvar (ρ x)) σ⟩

private theorem subst_liftSubst_helper (k : Nat) (σ₁ σ₂ : Nat → LLLTerm) (x : Nat) :
    subst (liftSubst k σ₁) (liftSubst k σ₂ x) = liftSubst k (fun y => subst σ₁ (σ₂ y)) x := by
  simp only [liftSubst]
  by_cases hx : x < k
  · simp [liftSubst, hx, subst]
  · simp only [hx, ↓reduceIte, subst_rename_all.1, rename_subst_all.1]
    refine subst_congr_all.1 (σ₂ (x - k)) fun z => ?_
    have hz : ¬ z + k < k := by omega
    simp only [liftSubst, hz, ↓reduceIte]
    have hsub : z + k - k = z := Nat.add_sub_cancel z k
    rw [hsub]

/-- Composition law for `subst`. -/
theorem subst_comp_all :
    (∀ t σ₁ σ₂, subst σ₁ (subst σ₂ t) = subst (fun x => subst σ₁ (σ₂ x)) t) ∧
    (∀ o σ₁ σ₂, substOpt σ₁ (substOpt σ₂ o) = substOpt (fun x => subst σ₁ (σ₂ x)) o) ∧
    (∀ ts σ₁ σ₂, substList σ₁ (substList σ₂ ts) = substList (fun x => subst σ₁ (σ₂ x)) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ₁ σ₂; rfl
  · intro σ₁ σ₂; rfl
  · intro s b ihs ihb σ₁ σ₂; simp [subst, ihs, ihb]
  · intro ty b ihb σ₁ σ₂
    simp only [subst, ihb]
    exact congrArg (LLLTerm.lam ty) (subst_congr_all.1 b (subst_liftSubst_helper 1 σ₁ σ₂))
  · intro f a ihf iha σ₁ σ₂; simp [subst, ihf, iha]
  · intro a b iha ihb σ₁ σ₂; simp [subst, iha, ihb]
  · intro s b ihs ihb σ₁ σ₂
    simp only [subst, ihs, ihb]
    exact congrArg (LLLTerm.letPair (subst (fun x => subst σ₁ (σ₂ x)) s))
      (subst_congr_all.1 b (subst_liftSubst_helper 2 σ₁ σ₂))
  · intro ty v ihv σ₁ σ₂; simp [subst, ihv]
  · intro ty v ihv σ₁ σ₂; simp [subst, ihv]
  · intro env s _ _ ihe ihs _ _ σ₁ σ₂; simp [subst, ihe, ihs]
  · intro b ihb σ₁ σ₂
    simp only [subst, ihb]
    refine congrArg LLLTerm.tLam (subst_congr_all.1 b fun x => ?_)
    exact (tySubstTerm_subst_all.1 (σ₂ x) (fun y => .tvar (y + 1)) σ₁).symm
  · intro f ty ihf σ₁ σ₂; simp [subst, ihf]
  · intro arg? b iho _ σ₁ σ₂; simp [subst, iho]
  · intro args b iha _ σ₁ σ₂; simp [subst, iha]
  · intro s b ihs ihb σ₁ σ₂; simp [subst, ihs, ihb]
  · intro s b ihs ihb σ₁ σ₂
    simp only [subst, ihs, ihb]
    exact congrArg (LLLTerm.contractBang (subst (fun x => subst σ₁ (σ₂ x)) s))
      (subst_congr_all.1 b (subst_liftSubst_helper 2 σ₁ σ₂))
  · intro σ₁ σ₂; rfl
  · intro t iht σ₁ σ₂; simp [substOpt, iht]
  · intro σ₁ σ₂; rfl
  · intro t ts iht ihts σ₁ σ₂; simp [substList, iht, ihts]

private theorem subst_closedAt_zero_all :
    (∀ t (k : Nat) (σ : Nat → LLLTerm), closedAt k t = true →
      subst (fun x => if x < k then .var x else σ (x - k)) t = t) ∧
    (∀ o (k : Nat) (σ : Nat → LLLTerm), closedAtOpt k o = true →
      substOpt (fun x => if x < k then .var x else σ (x - k)) o = o) ∧
    (∀ ts (k : Nat) (σ : Nat → LLLTerm), closedAtList k ts = true →
      substList (fun x => if x < k then .var x else σ (x - k)) ts = ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k σ hk
    simp only [closedAt, decide_eq_true_eq] at hk
    simp [subst, hk]
  · intro k σ _; rfl
  · intro s b ihs ihb k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihs k σ hk.1, ihb k σ hk.2]
  · intro ty b ihb k σ hk
    simp only [closedAt] at hk
    simp only [subst]
    refine congrArg (LLLTerm.lam ty) ?_
    have h1 := ihb (k + 1) (fun y => rename (· + 1) (σ y)) hk
    refine (subst_congr_all.1 b fun x => ?_).trans h1
    simp only [liftSubst]
    by_cases hx1 : x < 1
    · have hxk : x < k + 1 := by omega
      simp [hx1, hxk]
    · by_cases hxk : x - 1 < k
      · have hxk1 : x < k + 1 := by omega
        have hval : x - 1 + 1 = x := by omega
        simp [hx1, hxk, hxk1, rename, hval]
      · have hxk1 : ¬ x < k + 1 := by omega
        have hsub : x - 1 - k = x - (k + 1) := by omega
        simp only [hx1, hxk, hxk1, ↓reduceIte]
        rw [hsub]
  · intro f a ihf iha k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihf k σ hk.1, iha k σ hk.2]
  · intro a b iha ihb k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, iha k σ hk.1, ihb k σ hk.2]
  · intro s b ihs ihb k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, ihs k σ hk.1]
    refine congrArg (LLLTerm.letPair s) ?_
    have h1 := ihb (k + 2) (fun y => rename (· + 2) (σ y)) hk.2
    refine (subst_congr_all.1 b fun x => ?_).trans h1
    simp only [liftSubst]
    by_cases hx2 : x < 2
    · have hxk : x < k + 2 := by omega
      simp [hx2, hxk]
    · by_cases hxk : x - 2 < k
      · have hxk2 : x < k + 2 := by omega
        have hval : x - 2 + 2 = x := by omega
        simp [hx2, hxk, hxk2, rename, hval]
      · have hxk2 : ¬ x < k + 2 := by omega
        have hsub : x - 2 - k = x - (k + 2) := by omega
        simp only [hx2, hxk, hxk2, ↓reduceIte]
        rw [hsub]
  · intro ty v ihv k σ hk; simp [subst, ihv k σ hk]
  · intro ty v ihv k σ hk; simp [subst, ihv k σ hk]
  · intro env s _ _ ihe ihs _ _ k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, ihe k σ hk.1, ihs k σ hk.2]
  · intro b ihb k σ hk
    simp only [closedAt] at hk
    simp only [subst]
    refine congrArg LLLTerm.tLam ?_
    have h1 := ihb k (fun y => tyShiftTerm (σ y)) hk
    refine (subst_congr_all.1 b fun x => ?_).trans h1
    by_cases hx : x < k <;> simp [hx, tyShiftTerm, tySubstTerm]
  · intro f ty ihf k σ hk; simp [subst, ihf k σ hk]
  · intro arg? b iho _ k σ hk; simp [subst, iho k σ hk]
  · intro args b iha _ k σ hk; simp [subst, iha k σ hk]
  · intro s b ihs ihb k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihs k σ hk.1, ihb k σ hk.2]
  · intro s b ihs ihb k σ hk
    simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, ihs k σ hk.1]
    refine congrArg (LLLTerm.contractBang s) ?_
    have h1 := ihb (k + 2) (fun y => rename (· + 2) (σ y)) hk.2
    refine (subst_congr_all.1 b fun x => ?_).trans h1
    simp only [liftSubst]
    by_cases hx2 : x < 2
    · have hxk : x < k + 2 := by omega
      simp [hx2, hxk]
    · by_cases hxk : x - 2 < k
      · have hxk2 : x < k + 2 := by omega
        have hval : x - 2 + 2 = x := by omega
        simp [hx2, hxk, hxk2, rename, hval]
      · have hxk2 : ¬ x < k + 2 := by omega
        have hsub : x - 2 - k = x - (k + 2) := by omega
        simp only [hx2, hxk, hxk2, ↓reduceIte]
        rw [hsub]
  · intro k σ _; rfl
  · intro t iht k σ hk; simp [substOpt, iht k σ hk]
  · intro k σ _; rfl
  · intro t ts iht ihts k σ hk
    simp only [closedAtList, Bool.and_eq_true] at hk
    simp [substList, iht k σ hk.1, ihts k σ hk.2]

/-- A closed term (`closedAt 0 t = true`) is invariant under any `subst σ`. -/
theorem subst_closed0 {t : LLLTerm} (h : closedAt 0 t = true) (σ : Nat → LLLTerm) :
    subst σ t = t := by
  have h1 := subst_closedAt_zero_all.1 t 0 σ h
  refine (subst_congr_all.1 t fun x => ?_).trans h1
  simp [Nat.not_lt_zero]

/-- A closed term (`closedAt 0 t = true`) is invariant under any `rename ρ`. -/
theorem rename_closed0 {t : LLLTerm} (h : closedAt 0 t = true) (ρ : Nat → Nat) :
    rename ρ t = t := by
  rw [rename_eq_subst_all.1]; exact subst_closed0 h _

/-- Bound `boxDepth (subst σ t)` by `max (boxDepth t) d` when active substitutes satisfy
`boxDepth (σ x) ≤ d`. -/
theorem boxDepth_subst_le_all :
    (∀ t σ d, (∀ x, 0 < occCount x t → boxDepth (σ x) ≤ d) →
      boxDepth (subst σ t) ≤ max (boxDepth t) d) ∧
    (∀ o σ d, (∀ x, 0 < occCountOpt x o → boxDepth (σ x) ≤ d) →
      boxDepthOpt (substOpt σ o) ≤ max (boxDepthOpt o) d) ∧
    (∀ ts σ d, (∀ x, 0 < occCountList x ts → boxDepth (σ x) ≤ d) →
      boxDepthList (substList σ ts) ≤ max (boxDepthList ts) d) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ d h
    have hx := h x (by simp [occCount])
    simp only [subst, boxDepth]; omega
  · intro σ d _; simp [subst, boxDepth]
  · intro s b ihs ihb σ d h
    have hs := ihs σ d fun x hx => h x (by simp [occCount]; omega)
    have hb := ihb σ d fun x hx => h x (by simp [occCount]; omega)
    simp only [subst, boxDepth]; omega
  · intro ty b ihb σ d h
    have hb := ihb (liftSubst 1 σ) d fun x hx => by
      simp only [liftSubst]
      by_cases hx1 : x < 1
      · simp [hx1, boxDepth]
      · simp only [hx1, ↓reduceIte, boxDepth_rename_all.1]
        exact h (x - 1) (by
          have hsub : x - 1 + 1 = x := by omega
          simpa [occCount, hsub] using hx)
    simpa [subst, boxDepth] using hb
  · intro f a ihf iha σ d h
    have hf := ihf σ d fun x hx => h x (by simp [occCount]; omega)
    have ha := iha σ d fun x hx => h x (by simp [occCount]; omega)
    simp only [subst, boxDepth]; omega
  · intro a b iha ihb σ d h
    have ha := iha σ d fun x hx => h x (by simp [occCount]; omega)
    have hb := ihb σ d fun x hx => h x (by simp [occCount]; omega)
    simp only [subst, boxDepth]; omega
  · intro s b ihs ihb σ d h
    have hs := ihs σ d fun x hx => h x (by simp [occCount]; omega)
    have hb := ihb (liftSubst 2 σ) d fun x hx => by
      simp only [liftSubst]
      by_cases hx2 : x < 2
      · simp [hx2, boxDepth]
      · simp only [hx2, ↓reduceIte, boxDepth_rename_all.1]
        exact h (x - 2) (by
          have hsub : x - 2 + 2 = x := by omega
          simp [occCount, hsub]; omega)
    simp only [subst, boxDepth]; omega
  · intro ty v ihv σ d h; simpa [subst, boxDepth] using ihv σ d h
  · intro ty v ihv σ d h; simpa [subst, boxDepth] using ihv σ d h
  · intro env s u₁ u₂ ihe ihs _ _ σ d h
    have he := ihe σ d fun x hx => h x (by simp [occCount]; omega)
    have hs := ihs σ d fun x hx => h x (by simp [occCount]; omega)
    simp only [subst, boxDepth]; omega
  · intro b ihb σ d h
    have hb := ihb (fun x => tyShiftTerm (σ x)) d fun x hx => by
      simp only [tyShiftTerm, boxDepth_tySubstTerm_all.1]
      exact h x hx
    simpa [subst, boxDepth] using hb
  · intro f ty ihf σ d h; simpa [subst, boxDepth] using ihf σ d h
  · intro arg? b iho _ σ d h
    have ho := iho σ d h
    simp only [subst, boxDepth]; omega
  · intro args b iha _ σ d h
    have ha := iha σ d h
    simp only [subst, boxDepth]; omega
  · intro s b ihs ihb σ d h
    have hs := ihs σ d fun x hx => h x (by simp [occCount]; omega)
    have hb := ihb σ d fun x hx => h x (by simp [occCount]; omega)
    simp only [subst, boxDepth]; omega
  · intro s b ihs ihb σ d h
    have hs := ihs σ d fun x hx => h x (by simp [occCount]; omega)
    have hb := ihb (liftSubst 2 σ) d fun x hx => by
      simp only [liftSubst]
      by_cases hx2 : x < 2
      · simp [hx2, boxDepth]
      · simp only [hx2, ↓reduceIte, boxDepth_rename_all.1]
        exact h (x - 2) (by
          have hsub : x - 2 + 2 = x := by omega
          simp [occCount, hsub]; omega)
    simp only [subst, boxDepth]; omega
  · intro σ d _; simp [substOpt, boxDepthOpt]
  · intro t iht σ d h; exact iht σ d h
  · intro σ d _; simp [substList, boxDepthList]
  · intro t ts iht ihts σ d h
    have ht := iht σ d fun x hx => h x (by simp [occCountList]; omega)
    have hts := ihts σ d fun x hx => h x (by simp [occCountList]; omega)
    simp only [substList, boxDepthList]; omega

private theorem liftRen_preimage (shift : Nat) (ρ : Nat → Nat) (y : Nat) (k? : Option Nat)
    (hk : ∀ x, ρ x = y → k? = some x) :
    ∀ x, liftRen shift ρ x = y + shift → Option.map (· + shift) k? = some x := by
  intro x hx
  simp only [liftRen] at hx
  by_cases hx_lt : x < shift
  · simp only [hx_lt, ↓reduceIte] at hx; omega
  · simp only [hx_lt, ↓reduceIte] at hx
    have hxy : ρ (x - shift) = y := by omega
    rw [hk (x - shift) hxy]
    simp only [Option.map_some]
    congr 1; omega

/-- Upper bound `occCount y (rename ρ t)` when `y` has at most one preimage `k?` under `ρ`. -/
theorem occCount_rename_le_opt :
    (∀ t ρ y (k? : Option Nat), (∀ x, ρ x = y → k? = some x) →
      occCount y (rename ρ t) ≤ match k? with | none => 0 | some k => occCount k t) ∧
    (∀ o ρ y (k? : Option Nat), (∀ x, ρ x = y → k? = some x) →
      occCountOpt y (renameOpt ρ o) ≤ match k? with | none => 0 | some k => occCountOpt k o) ∧
    (∀ ts ρ y (k? : Option Nat), (∀ x, ρ x = y → k? = some x) →
      occCountList y (renameList ρ ts) ≤ match k? with | none => 0 | some k => occCountList k ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ y k? hk
    simp only [rename, occCount]
    by_cases hxy : y = ρ x
    · rw [hk x hxy.symm]; simp [hxy]
    · simp [beq_false_of_ne hxy]
  · intro ρ y k? _; cases k? <;> simp [rename, occCount]
  · intro s b ihs ihb ρ y k? hk
    have hs := ihs ρ y k? hk; have hb := ihb ρ y k? hk
    cases k? <;> simp only [rename, occCount] at * <;> omega
  · intro ty b ihb ρ y k? hk
    have hb := ihb (liftRen 1 ρ) (y + 1) (Option.map (· + 1) k?) (liftRen_preimage 1 ρ y k? hk)
    cases k? <;> simpa [rename, occCount] using hb
  · intro f a ihf iha ρ y k? hk
    have hf := ihf ρ y k? hk; have ha := iha ρ y k? hk
    cases k? <;> simp only [rename, occCount] at * <;> omega
  · intro a b iha ihb ρ y k? hk
    have ha := iha ρ y k? hk; have hb := ihb ρ y k? hk
    cases k? <;> simp only [rename, occCount] at * <;> omega
  · intro s b ihs ihb ρ y k? hk
    have hs := ihs ρ y k? hk
    have hb := ihb (liftRen 2 ρ) (y + 2) (Option.map (· + 2) k?) (liftRen_preimage 2 ρ y k? hk)
    cases k? <;> simpa [rename, occCount, Option.map_none, Option.map_some] using Nat.add_le_add hs hb
  · intro ty v ihv ρ y k? hk
    cases k? <;> simpa [rename, occCount] using ihv ρ y _ hk
  · intro ty v ihv ρ y k? hk
    cases k? <;> simpa [rename, occCount] using ihv ρ y _ hk
  · intro env s _ _ ihe ihs _ _ ρ y k? hk
    have he := ihe ρ y k? hk; have hs := ihs ρ y k? hk
    cases k? <;> simp only [rename, occCount] at * <;> omega
  · intro b ihb ρ y k? hk
    cases k? <;> simpa [rename, occCount] using ihb ρ y _ hk
  · intro f ty ihf ρ y k? hk
    cases k? <;> simpa [rename, occCount] using ihf ρ y _ hk
  · intro arg? b iho _ ρ y k? hk
    cases k? <;> simpa [rename, occCount] using iho ρ y _ hk
  · intro args b iha _ ρ y k? hk
    cases k? <;> simpa [rename, occCount] using iha ρ y _ hk
  · intro s b ihs ihb ρ y k? hk
    have hs := ihs ρ y k? hk; have hb := ihb ρ y k? hk
    cases k? <;> simp only [rename, occCount] at * <;> omega
  · intro s b ihs ihb ρ y k? hk
    have hs := ihs ρ y k? hk
    have hb := ihb (liftRen 2 ρ) (y + 2) (Option.map (· + 2) k?) (liftRen_preimage 2 ρ y k? hk)
    cases k? <;> simpa [rename, occCount, Option.map_none, Option.map_some] using Nat.add_le_add hs hb
  · intro ρ y k? _; cases k? <;> simp [renameOpt, occCountOpt]
  · intro t iht ρ y k? hk; exact iht ρ y k? hk
  · intro ρ y k? _; cases k? <;> simp [renameList, occCountList]
  · intro t ts iht ihts ρ y k? hk
    have ht := iht ρ y k? hk; have hts := ihts ρ y k? hk
    cases k? <;> simp only [renameList, occCountList] at * <;> omega

/-! ## Section 3: Contexts, Disjoint Splitting, Affine-Weakened Light Linear Typing -/

/-- A linear/affine context assigns optional types (`none` = weakened slot, `some A` = active). -/
abbrev LinCtx := List (Option LLLTy)

/-- Predicate holding when every entry in `Γ` is inactive (`none`). -/
def AllNone : LinCtx → Prop
  | [] => True
  | none :: Γ => AllNone Γ
  | some _ :: _ => False

/-- `List.replicate n none` satisfies `AllNone`. -/
theorem allNone_replicate : ∀ n, AllNone (List.replicate n none)
  | 0 => trivial
  | n + 1 => allNone_replicate n

/-- `AllNone` is preserved under appending `AllNone` lists. -/
theorem allNone_append {Γ Δ : LinCtx} (h₁ : AllNone Γ) (h₂ : AllNone Δ) : AllNone (Γ ++ Δ) := by
  induction Γ with
  | nil => exact h₂
  | cons o Γ ih => cases o with | none => exact ih h₁ | some _ => cases h₁

/-- `AllNone` is preserved under `Option.map`. -/
theorem allNone_mapCtx (f : LLLTy → LLLTy) {Γ : LinCtx} (h : AllNone Γ) :
    AllNone (Γ.map (Option.map f)) := by
  induction Γ with
  | nil => trivial
  | cons o Γ ih => cases o with | none => exact ih h | some _ => cases h

/-- Single-slot context splitting: an active resource `some A` goes exclusively left or right. -/
inductive EntrySplit : Option LLLTy → Option LLLTy → Option LLLTy → Prop where
  | none : EntrySplit none none none
  | left (A : LLLTy) : EntrySplit (some A) none (some A)
  | right (A : LLLTy) : EntrySplit none (some A) (some A)

/-- Disjoint context splitting relation `CtxSplit Γ₁ Γ₂ Γ`. -/
inductive CtxSplit : LinCtx → LinCtx → LinCtx → Prop where
  | nil : CtxSplit [] [] []
  | cons {e₁ e₂ e : Option LLLTy} {Γ₁ Γ₂ Γ : LinCtx} :
      EntrySplit e₁ e₂ e → CtxSplit Γ₁ Γ₂ Γ → CtxSplit (e₁ :: Γ₁) (e₂ :: Γ₂) (e :: Γ)

/-- Symmetry of `CtxSplit`. -/
theorem CtxSplit.symm {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ) : CtxSplit Γ₂ Γ₁ Γ := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.right A) ih
      | right A => exact .cons (.left A) ih

/-- Associativity of `CtxSplit` to the right. -/
theorem CtxSplit.assoc_right {Γ₁ Γ₂ Γ₁₂ Γ₃ Γ : LinCtx}
    (h₁ : CtxSplit Γ₁ Γ₂ Γ₁₂) (h₂ : CtxSplit Γ₁₂ Γ₃ Γ) :
    ∃ Γ₂₃, CtxSplit Γ₂ Γ₃ Γ₂₃ ∧ CtxSplit Γ₁ Γ₂₃ Γ := by
  induction h₁ generalizing Γ₃ Γ with
  | nil =>
      cases h₂
      exact ⟨[], .nil, .nil⟩
  | cons he₁ hsp₁ ih =>
      cases h₂ with
      | cons he₂ hsp₂ =>
          obtain ⟨Γ₂₃, ha, hb⟩ := ih hsp₂
          cases he₁ with
          | none =>
              cases he₂ with
              | none => exact ⟨none :: Γ₂₃, .cons .none ha, .cons .none hb⟩
              | right B => exact ⟨some B :: Γ₂₃, .cons (.right B) ha, .cons (.right B) hb⟩
          | left A =>
              cases he₂ with
              | left _ => exact ⟨none :: Γ₂₃, .cons .none ha, .cons (.left A) hb⟩
          | right A =>
              cases he₂ with
              | left _ => exact ⟨some A :: Γ₂₃, .cons (.left A) ha, .cons (.right A) hb⟩

/-- All three contexts in `CtxSplit` have equal length. -/
theorem CtxSplit.length_eq {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- Splitting `Γ` with all-none on the left. -/
theorem ctxSplit_none_left : ∀ Γ : LinCtx, CtxSplit (List.replicate Γ.length none) Γ Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_left Γ)
  | some A :: Γ => .cons (.right A) (ctxSplit_none_left Γ)

/-- Splitting `Γ` with all-none on the right. -/
theorem ctxSplit_none_right (Γ : LinCtx) : CtxSplit Γ (List.replicate Γ.length none) Γ :=
  (ctxSplit_none_left Γ).symm

/-- Context splitting distributes over list append. -/
theorem ctxSplit_append {Γ₁ Γ₂ Γ Δ₁ Δ₂ Δ : LinCtx}
    (h₁ : CtxSplit Γ₁ Γ₂ Γ) (h₂ : CtxSplit Δ₁ Δ₂ Δ) :
    CtxSplit (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) (Γ ++ Δ) := by
  induction h₁ with
  | nil => exact h₂
  | cons he _ ih => exact .cons he ih

/-- Mapping any type function preserves `CtxSplit`. -/
theorem ctxSplit_mapCtx (f : LLLTy → LLLTy) {Γ₁ Γ₂ Γ : LinCtx}
    (h : CtxSplit Γ₁ Γ₂ Γ) :
    CtxSplit (Γ₁.map (Option.map f)) (Γ₂.map (Option.map f)) (Γ.map (Option.map f)) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (f A)) ih
      | right A => exact .cons (.right (f A)) ih

/-- Lookup property across `CtxSplit`. -/
theorem CtxSplit.getElem?_left {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    ∀ {i : Nat} {A : LLLTy}, Γ₁[i]? = some (some A) → Γ[i]? = some (some A) := by
  induction h with
  | nil => intro i A hi; simp at hi
  | cons he _ ih =>
      intro i A hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at hi ⊢
          cases he with
          | none => cases hi
          | left _ => exact hi
          | right _ => cases hi
      | succ n =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact ih hi

/-- Lookup property across `CtxSplit` from the right slice. -/
theorem CtxSplit.getElem?_right {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    {i : Nat} {A : LLLTy} (hi : Γ₂[i]? = some (some A)) : Γ[i]? = some (some A) :=
  h.symm.getElem?_left hi

/-- Singleton context predicate: `some A` at index `i` and `none` elsewhere. -/
inductive IsSingletonCtx : LinCtx → Nat → LLLTy → Prop where
  | head {Γ : LinCtx} {A : LLLTy} : AllNone Γ → IsSingletonCtx (some A :: Γ) 0 A
  | tail {o : Option LLLTy} {Γ : LinCtx} {i : Nat} {A : LLLTy} :
      IsSingletonCtx Γ i A → IsSingletonCtx (o :: Γ) (i + 1) A

/-- `IsSingletonCtx` implies lookup at `i` is `some (some A)`. -/
theorem IsSingletonCtx.getElem? {Γ : LinCtx} {i : Nat} {A : LLLTy}
    (h : IsSingletonCtx Γ i A) : Γ[i]? = some (some A) := by
  induction h with
  | head _ => simp
  | tail _ ih => simpa using ih

/-- Build a singleton context of length `n` with `some A` at `i < n`. -/
def mkSingletonCtx : Nat → Nat → LLLTy → LinCtx
  | 0, _, _ => []
  | n + 1, 0, A => some A :: List.replicate n none
  | n + 1, i + 1, A => none :: mkSingletonCtx n i A

/-- `mkSingletonCtx` has length `n`. -/
theorem mkSingletonCtx_length : ∀ n i A, (mkSingletonCtx n i A).length = n
  | 0, _, _ => rfl
  | n + 1, 0, _ => by simp [mkSingletonCtx]
  | n + 1, i + 1, A => congrArg Nat.succ (mkSingletonCtx_length n i A)

/-- `mkSingletonCtx n i A` satisfies `IsSingletonCtx` whenever `i < n`. -/
theorem mkSingletonCtx_isSingleton : ∀ {n i : Nat} (A : LLLTy), i < n →
    IsSingletonCtx (mkSingletonCtx n i A) i A
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, 0, _, _ => .head (allNone_replicate n)
  | _ + 1, _ + 1, A, hi => .tail (mkSingletonCtx_isSingleton A (Nat.lt_of_succ_lt_succ hi))

/-- Extract a singleton slice for a variable lookup `Γ[i]? = some (some A)`. -/
theorem ctxSplit_extract_singleton : ∀ {Γ : LinCtx} {i : Nat} {A : LLLTy},
    Γ[i]? = some (some A) →
    ∃ Γ₁ Γ₂, CtxSplit Γ₁ Γ₂ Γ ∧ IsSingletonCtx Γ₁ i A
  | [], _, _, h => by simp at h
  | o :: Γ, 0, A, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨some A :: List.replicate Γ.length none, none :: Γ,
        .cons (.left A) (ctxSplit_none_left Γ), .head (allNone_replicate Γ.length)⟩
  | o :: Γ, i + 1, A, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨Γ₁, Γ₂, hsp, hs⟩ := ctxSplit_extract_singleton h
      cases o with
      | none =>
          exact ⟨none :: Γ₁, none :: Γ₂, .cons .none hsp, .tail hs⟩
      | some B =>
          exact ⟨none :: Γ₁, some B :: Γ₂, .cons (.right B) hsp, .tail hs⟩

/-- Outer type of a `paraProm` premise tagged by `(isBang, innerTy)`: `(true, A) ↦ !A`,
`(false, B) ↦ §B`. -/
def paraOuterTy : Bool × LLLTy → LLLTy
  | (true, A) => .bang A
  | (false, B) => .para B

/-- `tyRename` commutes with `paraOuterTy`. -/
theorem tyRename_paraOuterTy (ρ : Nat → Nat) (p : Bool × LLLTy) :
    tyRename ρ (paraOuterTy p) = paraOuterTy (p.1, tyRename ρ p.2) := by
  cases p with
  | mk b A => cases b <;> rfl

/-- `tySubst` commutes with `paraOuterTy`. -/
theorem tySubst_paraOuterTy (σ : Nat → LLLTy) (p : Bool × LLLTy) :
    tySubst σ (paraOuterTy p) = paraOuterTy (p.1, tySubst σ p.2) := by
  cases p with
  | mk b A => cases b <;> rfl

mutual
  /-- Affine-weakened second-order Light Linear / Light Affine Logic typing (`HasLLLType Γ t A`):
  - `CtxSplit` partitions active resources strictly disjointly (`occCount x t ≤ 1`).
  - `lightProm` accepts **at most one** open `!`-premise (`none` or `some s : !B`).
  - `paraProm` accepts an ordered list of `!` and `§` premises (`Bs : List (Bool × LLLTy)`).
  - `weakenBang` and binary `contractBang` operate strictly on `!A`. -/
  inductive HasLLLType : LinCtx → LLLTerm → LLLTy → Prop where
    | var {Γ : LinCtx} {i : Nat} {A : LLLTy} :
        Γ[i]? = some (some A) →
        HasLLLType Γ (.var i) A
    | unitI {Γ : LinCtx} :
        HasLLLType Γ .unitVal .one
    | unitE {Γ₁ Γ₂ Γ : LinCtx} {s b : LLLTerm} {C : LLLTy} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ s .one →
        HasLLLType Γ₂ b C →
        HasLLLType Γ (.letUnit s b) C
    | lolliI {Γ : LinCtx} {A B : LLLTy} {b : LLLTerm} :
        HasLLLType (some A :: Γ) b B →
        HasLLLType Γ (.lam A b) (.lolli A B)
    | lolliE {Γ₁ Γ₂ Γ : LinCtx} {A B : LLLTy} {f a : LLLTerm} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ f (.lolli A B) →
        HasLLLType Γ₂ a A →
        HasLLLType Γ (.app f a) B
    | tensorI {Γ₁ Γ₂ Γ : LinCtx} {A B : LLLTy} {a b : LLLTerm} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ a A →
        HasLLLType Γ₂ b B →
        HasLLLType Γ (.pair a b) (.tensor A B)
    | tensorE {Γ₁ Γ₂ Γ : LinCtx} {A B C : LLLTy} {s b : LLLTerm} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ s (.tensor A B) →
        HasLLLType (some A :: some B :: Γ₂) b C →
        HasLLLType Γ (.letPair s b) C
    | oplusIL {Γ : LinCtx} {A B : LLLTy} {v : LLLTerm} :
        HasLLLType Γ v A →
        HasLLLType Γ (.inl B v) (.oplus A B)
    | oplusIR {Γ : LinCtx} {A B : LLLTy} {v : LLLTerm} :
        HasLLLType Γ v B →
        HasLLLType Γ (.inr A v) (.oplus A B)
    | oplusE {Γ₁ Γ₂ Γ : LinCtx} {Bs : List LLLTy} {A B C : LLLTy}
        {env : List LLLTerm} {s u₁ u₂ : LLLTerm} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLTypeList Γ₂ env Bs →
        HasLLLType Γ₁ s (.oplus A B) →
        HasLLLType (some A :: Bs.map some) u₁ C →
        HasLLLType (some B :: Bs.map some) u₂ C →
        HasLLLType Γ (.caseSum env s u₁ u₂) C
    | forallI {Γ : LinCtx} {A : LLLTy} {b : LLLTerm} :
        HasLLLType (ctxTyRename Nat.succ Γ) b A →
        HasLLLType Γ (.tLam b) (.forallTy A)
    | forallE {Γ : LinCtx} {A B : LLLTy} {f : LLLTerm} :
        HasLLLType Γ f (.forallTy A) →
        HasLLLType Γ (.tApp f B) (tySubstTop A B)
    | lightProm0 {Γ : LinCtx} {A : LLLTy} {b : LLLTerm} :
        HasLLLType [] b A →
        HasLLLType Γ (.lightProm none b) (.bang A)
    | lightProm1 {Γ : LinCtx} {A B : LLLTy} {s b : LLLTerm} :
        HasLLLType Γ s (.bang B) →
        HasLLLType [some B] b A →
        HasLLLType Γ (.lightProm (some s) b) (.bang A)
    | paraProm {Γ : LinCtx} {Bs : List (Bool × LLLTy)} {C : LLLTy}
        {args : List LLLTerm} {b : LLLTerm} :
        HasLLLTypeList Γ args (Bs.map paraOuterTy) →
        HasLLLType (Bs.map (fun p => some p.2)) b C →
        HasLLLType Γ (.paraProm args b) (.para C)
    | weaken {Γ₁ Γ₂ Γ : LinCtx} {A C : LLLTy} {s b : LLLTerm} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ s (.bang A) →
        HasLLLType Γ₂ b C →
        HasLLLType Γ (.weakenBang s b) C
    | contract {Γ₁ Γ₂ Γ : LinCtx} {A C : LLLTy} {s b : LLLTerm} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ s (.bang A) →
        HasLLLType (some (.bang A) :: some (.bang A) :: Γ₂) b C →
        HasLLLType Γ (.contractBang s b) C

  /-- List-wise typing judgment `HasLLLTypeList Γ ts As` partitioning `Γ` disjointly across `ts`. -/
  inductive HasLLLTypeList : LinCtx → List LLLTerm → List LLLTy → Prop where
    | nil {Γ : LinCtx} :
        HasLLLTypeList Γ [] []
    | cons {Γ₁ Γ₂ Γ : LinCtx} {t : LLLTerm} {ts : List LLLTerm} {A : LLLTy} {As : List LLLTy} :
        CtxSplit Γ₁ Γ₂ Γ →
        HasLLLType Γ₁ t A →
        HasLLLTypeList Γ₂ ts As →
        HasLLLTypeList Γ (t :: ts) (A :: As)
end

/-- Combined mutual induction principle for `HasLLLType` and `HasLLLTypeList`. -/
theorem HasLLLType.inductWithList
    {P : ∀ Γ t A, HasLLLType Γ t A → Prop}
    {Plist : ∀ Γ ts As, HasLLLTypeList Γ ts As → Prop}
    (hvar : ∀ {Γ i A} (hi : Γ[i]? = some (some A)), P Γ (.var i) A (.var hi))
    (hunitI : ∀ {Γ}, P Γ .unitVal .one .unitI)
    (hunitE : ∀ {Γ₁ Γ₂ Γ s b C} (hsp : CtxSplit Γ₁ Γ₂ Γ) (hs : HasLLLType Γ₁ s .one)
      (hb : HasLLLType Γ₂ b C), P _ _ _ hs → P _ _ _ hb → P Γ (.letUnit s b) C (.unitE hsp hs hb))
    (hlolliI : ∀ {Γ A B b} (hb : HasLLLType (some A :: Γ) b B),
      P _ _ _ hb → P Γ (.lam A b) (.lolli A B) (.lolliI hb))
    (hlolliE : ∀ {Γ₁ Γ₂ Γ A B f a} (hsp : CtxSplit Γ₁ Γ₂ Γ) (hf : HasLLLType Γ₁ f (.lolli A B))
      (ha : HasLLLType Γ₂ a A), P _ _ _ hf → P _ _ _ ha → P Γ (.app f a) B (.lolliE hsp hf ha))
    (htensorI : ∀ {Γ₁ Γ₂ Γ A B a b} (hsp : CtxSplit Γ₁ Γ₂ Γ) (ha : HasLLLType Γ₁ a A)
      (hb : HasLLLType Γ₂ b B), P _ _ _ ha → P _ _ _ hb →
      P Γ (.pair a b) (.tensor A B) (.tensorI hsp ha hb))
    (htensorE : ∀ {Γ₁ Γ₂ Γ A B C s b} (hsp : CtxSplit Γ₁ Γ₂ Γ)
      (hs : HasLLLType Γ₁ s (.tensor A B)) (hb : HasLLLType (some A :: some B :: Γ₂) b C),
      P _ _ _ hs → P _ _ _ hb → P Γ (.letPair s b) C (.tensorE hsp hs hb))
    (hoplusIL : ∀ {Γ A B v} (hv : HasLLLType Γ v A),
      P _ _ _ hv → P Γ (.inl B v) (.oplus A B) (.oplusIL hv))
    (hoplusIR : ∀ {Γ A B v} (hv : HasLLLType Γ v B),
      P _ _ _ hv → P Γ (.inr A v) (.oplus A B) (.oplusIR hv))
    (hoplusE : ∀ {Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂} (hsp : CtxSplit Γ₁ Γ₂ Γ)
      (henv : HasLLLTypeList Γ₂ env Bs) (hs : HasLLLType Γ₁ s (.oplus A B))
      (hu₁ : HasLLLType (some A :: Bs.map some) u₁ C)
      (hu₂ : HasLLLType (some B :: Bs.map some) u₂ C),
      Plist _ _ _ henv → P _ _ _ hs → P _ _ _ hu₁ → P _ _ _ hu₂ →
      P Γ (.caseSum env s u₁ u₂) C (.oplusE hsp henv hs hu₁ hu₂))
    (hforallI : ∀ {Γ A b} (hb : HasLLLType (ctxTyRename Nat.succ Γ) b A),
      P _ _ _ hb → P Γ (.tLam b) (.forallTy A) (.forallI hb))
    (hforallE : ∀ {Γ A B f} (hf : HasLLLType Γ f (.forallTy A)),
      P _ _ _ hf → P Γ (.tApp f B) (tySubstTop A B) (.forallE hf))
    (hlight0 : ∀ {Γ A b} (hb : HasLLLType [] b A),
      P _ _ _ hb → P Γ (.lightProm none b) (.bang A) (.lightProm0 hb))
    (hlight1 : ∀ {Γ A B s b} (hs : HasLLLType Γ s (.bang B)) (hb : HasLLLType [some B] b A),
      P _ _ _ hs → P _ _ _ hb → P Γ (.lightProm (some s) b) (.bang A) (.lightProm1 hs hb))
    (hpara : ∀ {Γ} {Bs : List (Bool × LLLTy)} {C args b} (hargs : HasLLLTypeList Γ args (Bs.map paraOuterTy))
      (hb : HasLLLType (Bs.map (fun p => some p.2)) b C),
      Plist _ _ _ hargs → P _ _ _ hb → P Γ (.paraProm args b) (.para C) (.paraProm hargs hb))
    (hweak : ∀ {Γ₁ Γ₂ Γ A C s b} (hsp : CtxSplit Γ₁ Γ₂ Γ) (hs : HasLLLType Γ₁ s (.bang A))
      (hb : HasLLLType Γ₂ b C), P _ _ _ hs → P _ _ _ hb → P Γ (.weakenBang s b) C (.weaken hsp hs hb))
    (hcont : ∀ {Γ₁ Γ₂ Γ A C s b} (hsp : CtxSplit Γ₁ Γ₂ Γ) (hs : HasLLLType Γ₁ s (.bang A))
      (hb : HasLLLType (some (.bang A) :: some (.bang A) :: Γ₂) b C),
      P _ _ _ hs → P _ _ _ hb → P Γ (.contractBang s b) C (.contract hsp hs hb))
    (hnil : ∀ {Γ}, Plist Γ [] [] .nil)
    (hcons : ∀ {Γ₁ Γ₂ Γ t ts A As} (hsp : CtxSplit Γ₁ Γ₂ Γ) (ht : HasLLLType Γ₁ t A)
      (hts : HasLLLTypeList Γ₂ ts As),
      P _ _ _ ht → Plist _ _ _ hts → Plist Γ (t :: ts) (A :: As) (.cons hsp ht hts)) :
    (∀ {Γ t A} (h : HasLLLType Γ t A), P Γ t A h) ∧
    (∀ {Γ ts As} (h : HasLLLTypeList Γ ts As), Plist Γ ts As h) := by
  exact ⟨HasLLLType.rec (motive_1 := P) (motive_2 := Plist) hvar hunitI hunitE hlolliI hlolliE
      htensorI htensorE hoplusIL hoplusIR hoplusE hforallI hforallE hlight0 hlight1 hpara hweak
      hcont hnil hcons,
    HasLLLTypeList.rec (motive_1 := P) (motive_2 := Plist) hvar hunitI hunitE hlolliI hlolliE
      htensorI htensorE hoplusIL hoplusIR hoplusE hforallI hforallE hlight0 hlight1 hpara hweak
      hcont hnil hcons⟩

/-- `HasLLLTypeList` implies matching lengths of terms and types. -/
theorem HasLLLTypeList.length_eq : ∀ {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy},
    HasLLLTypeList Γ ts As → ts.length = As.length
  | _, _, _, .nil => rfl
  | _, _ :: _, _ :: _, .cons _ _ hts => by simp [HasLLLTypeList.length_eq hts]

/-- Splitting a list typing derivation over `xs ++ ys` (for `HasLLLTypeList`). -/
theorem HasLLLTypeList.append_inv {Γ : LinCtx} {xs ys : List LLLTerm} {Zs : List LLLTy}
    (h : HasLLLTypeList Γ (xs ++ ys) Zs) :
    ∃ (Γ₁ Γ₂ : LinCtx) (Xs Ys : List LLLTy),
      Zs = Xs ++ Ys ∧ CtxSplit Γ₁ Γ₂ Γ ∧
      HasLLLTypeList Γ₁ xs Xs ∧ HasLLLTypeList Γ₂ ys Ys := by
  induction xs generalizing Γ Zs with
  | nil =>
      exact ⟨List.replicate Γ.length none, Γ, [], Zs, rfl, ctxSplit_none_left Γ, .nil, h⟩
  | cons x xs ih =>
      cases h with
      | @cons Γ_x Γ_rest _ _ _ A As hsp hx hrest =>
          obtain ⟨Γ_xs, Γ_ys, Xs, Ys, rfl, hsp2, hxs, hys⟩ := ih hrest
          obtain ⟨Γ₁, hsp_x, hsp_top⟩ := hsp2.symm.assoc_right hsp.symm
          exact ⟨Γ₁, Γ_ys, A :: Xs, Ys, rfl, hsp_top.symm,
            .cons hsp_x.symm hx hxs, hys⟩

/-- Affine weakening along `CtxSplit Γ₁ Γ₂ Γ` preserves typing (`HasLLLType` and `HasLLLTypeList`). -/
theorem HasLLLType.weakenSplit_all :
    (∀ {Γ₁ t A}, HasLLLType Γ₁ t A → ∀ {Γ₂ Γ}, CtxSplit Γ₁ Γ₂ Γ → HasLLLType Γ t A) ∧
    (∀ {Γ₁ ts As}, HasLLLTypeList Γ₁ ts As → ∀ {Γ₂ Γ}, CtxSplit Γ₁ Γ₂ Γ → HasLLLTypeList Γ ts As) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ₁ i A hi Γ₂ Γ hsp; exact .var (hsp.getElem?_left hi)
  · intro Γ₁ Γ₂ Γ hsp; exact .unitI
  · intro Γ₁₁ Γ₁₂ Γ₁ s b C hsp₁ hs hb ihs ihb Γ₂ Γ hsp
    obtain ⟨Γ_rest, ha, hb'⟩ := hsp₁.assoc_right hsp
    exact .unitE hb' hs (ihb ha)
  · intro Γ₁ A B b hb ihb Γ₂ Γ hsp
    exact .lolliI (ihb (.cons (.left A) hsp))
  · intro Γ₁₁ Γ₁₂ Γ₁ A B f a hsp₁ hf ha ihf iha Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_a, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .lolliE hsp_top hf (iha hsp_a)
  · intro Γ₁₁ Γ₁₂ Γ₁ A B a b hsp₁ ha hb iha ihb Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_b, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .tensorI hsp_top ha (ihb hsp_b)
  · intro Γ₁₁ Γ₁₂ Γ₁ A B C s b hsp₁ hs hb ihs ihb Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_b, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .tensorE hsp_top hs (ihb (.cons (.left A) (.cons (.left B) hsp_b)))
  · intro Γ₁ A B v hv ihv Γ₂ Γ hsp; exact .oplusIL (ihv hsp)
  · intro Γ₁ A B v hv ihv Γ₂ Γ hsp; exact .oplusIR (ihv hsp)
  · intro Γ₁₁ Γ₁₂ Γ₁ Bs A B C env s u₁ u₂ hsp₁ henv hs hu₁ hu₂ ihe ihs _ _ Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_env, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .oplusE hsp_top (ihe hsp_env) hs hu₁ hu₂
  · intro Γ₁ A b hb ihb Γ₂ Γ hsp
    exact .forallI (ihb (ctxSplit_mapCtx (tyRename Nat.succ) hsp))
  · intro Γ₁ A B f hf ihf Γ₂ Γ hsp; exact .forallE (ihf hsp)
  · intro Γ₁ A b hb _ Γ₂ Γ _; exact .lightProm0 hb
  · intro Γ₁ A B s b hs hb ihs _ Γ₂ Γ hsp; exact .lightProm1 (ihs hsp) hb
  · intro Γ₁ Bs C args b hargs hb iha _ Γ₂ Γ hsp; exact .paraProm (iha hsp) hb
  · intro Γ₁₁ Γ₁₂ Γ₁ A C s b hsp₁ hs hb ihs ihb Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_b, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .weaken hsp_top hs (ihb hsp_b)
  · intro Γ₁₁ Γ₁₂ Γ₁ A C s b hsp₁ hs hb ihs ihb Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_b, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .contract hsp_top hs (ihb (.cons (.left (.bang A)) (.cons (.left (.bang A)) hsp_b)))
  · intro Γ₁ Γ₂ Γ _; exact .nil
  · intro Γ₁₁ Γ₁₂ Γ₁ t ts A As hsp₁ ht hts iht ihts Γ₂ Γ hsp
    obtain ⟨Γ_rest, hsp_ts, hsp_top⟩ := hsp₁.assoc_right hsp
    exact .cons hsp_top ht (ihts hsp_ts)

/-- Concatenation of `HasLLLTypeList` derivations along `CtxSplit`. -/
theorem HasLLLTypeList.append : ∀ {Γ₁ Γ₂ Γ : LinCtx} {xs ys : List LLLTerm} {Xs Ys : List LLLTy},
    CtxSplit Γ₁ Γ₂ Γ → HasLLLTypeList Γ₁ xs Xs → HasLLLTypeList Γ₂ ys Ys →
    HasLLLTypeList Γ (xs ++ ys) (Xs ++ Ys)
  | _, _, _, _, _, _, _, hsp, .nil, hys => HasLLLType.weakenSplit_all.2 hys hsp.symm
  | _, _, _, _ :: _, _, _ :: _, _, hsp, .cons hsp₁ hx hrest, hys => by
      obtain ⟨Γ_rest, hsp_rest, hsp_top⟩ := hsp₁.assoc_right hsp
      exact .cons hsp_top hx (HasLLLTypeList.append hsp_rest hrest hys)

private def slotWt : Option (Option LLLTy) → Nat
  | some (some _) => 1
  | _ => 0

private theorem slotWt_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) (x : Nat) :
    slotWt (Γ₁[x]?) + slotWt (Γ₂[x]?) = slotWt (Γ[x]?) := by
  induction hsp generalizing x with
  | nil => simp [slotWt]
  | cons he _ ih =>
      cases x with
      | zero => cases he <;> simp [slotWt]
      | succ n => simpa using ih n

private theorem getElem?_some_lt {α : Type _} :
    ∀ {xs : List α} {i : Nat} {a : α}, xs[i]? = some a → i < xs.length
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (getElem?_some_lt (xs := xs) h)

/-- `hasLLLType_occCount_and_closed`: Every well-typed term uses each variable at most once
(`occCount x t ≤ 1`, `0` at `none` slots) and has all free variables strictly below `Γ.length`. -/
theorem hasLLLType_occCount_and_closed :
    (∀ {Γ t A}, HasLLLType Γ t A →
      (∀ x, occCount x t ≤ slotWt (Γ[x]?)) ∧
        closedAt Γ.length t = true) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As →
      (∀ x, occCountList x ts ≤ slotWt (Γ[x]?)) ∧
        closedAtList Γ.length ts = true) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi
    have hlt : i < Γ.length := getElem?_some_lt hi
    refine ⟨fun x => ?_, ?_⟩
    · by_cases hx : x = i
      · subst hx; simp [occCount, hi, slotWt]
      · simp [occCount, beq_false_of_ne hx]
    · simp [closedAt, hlt]
  · intro Γ; refine ⟨fun _ => by simp [occCount], rfl⟩
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := ihs₁ x; have := ihb₁ x; have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs₂, hl.2 ▸ ihb₂⟩
  · intro Γ A B b _ ⟨ihb₁, ihb₂⟩
    refine ⟨fun x => ?_, by simpa [closedAt] using ihb₂⟩
    simpa [occCount, slotWt] using ihb₁ (x + 1)
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ⟨ihf₁, ihf₂⟩ ⟨iha₁, iha₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := ihf₁ x; have := iha₁ x; have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihf₂, hl.2 ▸ iha₂⟩
  · intro Γ₁ Γ₂ Γ A B a b hsp _ _ ⟨iha₁, iha₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := iha₁ x; have := ihb₁ x; have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ iha₂, hl.2 ▸ ihb₂⟩
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := ihs₁ x; have hb := ihb₁ (x + 2); simp only [List.getElem?_cons_succ] at hb
      have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs₂, by simpa [hl.2] using ihb₂⟩
  · intro Γ A B v _ ⟨ihv₁, ihv₂⟩; exact ⟨ihv₁, ihv₂⟩
  · intro Γ A B v _ ⟨ihv₁, ihv₂⟩; exact ⟨ihv₁, ihv₂⟩
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp _ _ _ _ ⟨ihe₁, ihe₂⟩ ⟨ihs₁, ihs₂⟩ _ _
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := ihe₁ x; have := ihs₁ x; have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.2 ▸ ihe₂, hl.1 ▸ ihs₂⟩
  · intro Γ A b _ ⟨ihb₁, ihb₂⟩
    refine ⟨fun x => ?_, ?_⟩
    · have h := ihb₁ x
      simp only [ctxTyRename, List.getElem?_map, slotWt] at h ⊢
      cases hΓ : Γ[x]? with
      | none => simpa [occCount, hΓ] using h
      | some o => cases o <;> simpa [occCount, hΓ] using h
    · simpa [closedAt, ctxTyRename] using ihb₂
  · intro Γ A B f _ ⟨ihf₁, ihf₂⟩; exact ⟨ihf₁, ihf₂⟩
  · intro Γ A b _ _; refine ⟨fun _ => by simp [occCount, occCountOpt], rfl⟩
  · intro Γ A B s b _ _ ⟨ihs₁, ihs₂⟩ _; exact ⟨ihs₁, ihs₂⟩
  · intro Γ Bs C args b _ _ ⟨iha₁, iha₂⟩ _; exact ⟨iha₁, iha₂⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := ihs₁ x; have := ihb₁ x; have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs₂, hl.2 ▸ ihb₂⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := ihs₁ x; have hb := ihb₁ (x + 2); simp only [List.getElem?_cons_succ] at hb
      have := slotWt_split hsp x; simp [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs₂, by simpa [hl.2] using ihb₂⟩
  · intro Γ; refine ⟨fun _ => by simp [occCountList], rfl⟩
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ ⟨iht₁, iht₂⟩ ⟨ihts₁, ihts₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have := iht₁ x; have := ihts₁ x; have := slotWt_split hsp x; simp [occCountList]; omega
    · simp only [closedAtList, Bool.and_eq_true]; exact ⟨hl.1 ▸ iht₂, hl.2 ▸ ihts₂⟩

/-- `ctxTyRename` expressed as `ctxTySubst`. -/
theorem ctxTyRename_eq_ctxTySubst (ρ : Nat → Nat) (Γ : LinCtx) :
    ctxTyRename ρ Γ = ctxTySubst (fun x => .tvar (ρ x)) Γ := by
  simp only [ctxTyRename, ctxTySubst]
  congr 1; funext o; cases o with | none => rfl | some T => simp [tyRename_eq_tySubst]

/-- Type substitution preserves `HasLLLType` and `HasLLLTypeList`. -/
theorem HasLLLType.tySubst_all :
    (∀ {Γ t A}, HasLLLType Γ t A → ∀ σ, HasLLLType (ctxTySubst σ Γ) (tySubstTerm σ t) (tySubst σ A)) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As →
      ∀ σ, HasLLLTypeList (ctxTySubst σ Γ) (tySubstTermList σ ts) (As.map (tySubst σ))) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi σ
    refine .var ?_
    simp only [ctxTySubst, List.getElem?_map, hi, Option.map_some]
  · intro Γ σ; exact .unitI
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ihs ihb σ
    exact .unitE (ctxSplit_mapCtx (tySubst σ) hsp) (ihs σ) (ihb σ)
  · intro Γ A B b _ ihb σ
    exact .lolliI (ihb σ)
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ihf iha σ
    exact .lolliE (ctxSplit_mapCtx (tySubst σ) hsp) (ihf σ) (iha σ)
  · intro Γ₁ Γ₂ Γ A B a b hsp _ _ iha ihb σ
    exact .tensorI (ctxSplit_mapCtx (tySubst σ) hsp) (iha σ) (ihb σ)
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ _ ihs ihb σ
    exact .tensorE (ctxSplit_mapCtx (tySubst σ) hsp) (ihs σ) (ihb σ)
  · intro Γ A B v _ ihv σ; exact .oplusIL (ihv σ)
  · intro Γ A B v _ ihv σ; exact .oplusIR (ihv σ)
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp _ _ _ _ ihe ihs ihu₁ ihu₂ σ
    refine .oplusE (ctxSplit_mapCtx (tySubst σ) hsp) (ihe σ) (ihs σ) ?_ ?_
    · simpa [ctxTySubst, List.map_map, Function.comp_def] using ihu₁ σ
    · simpa [ctxTySubst, List.map_map, Function.comp_def] using ihu₂ σ
  · intro Γ A b _ ihb σ
    refine .forallI ?_
    have hctx : ctxTySubst (liftTySubst σ) (ctxTyRename Nat.succ Γ) =
        ctxTyRename Nat.succ (ctxTySubst σ Γ) := by
      simp only [ctxTySubst, ctxTyRename, List.map_map]
      congr 1; funext o
      cases o with
      | none => rfl
      | some T =>
          simp only [Option.map_some, Function.comp_apply, tySubst_tyRename, tyRename_tySubst]
          rfl
    rw [← hctx]; exact ihb (liftTySubst σ)
  · intro Γ A B f _ ihf σ
    rw [tySubst_tySubstTop]; exact .forallE (ihf σ)
  · intro Γ A b _ ihb σ; exact .lightProm0 (ihb σ)
  · intro Γ A B s b _ _ ihs ihb σ; exact .lightProm1 (ihs σ) (ihb σ)
  · intro Γ Bs C args b _ _ iha ihb σ
    refine .paraProm (Bs := Bs.map (fun p => (p.1, tySubst σ p.2))) ?_ ?_
    · simpa [List.map_map, Function.comp_def, tySubst_paraOuterTy] using iha σ
    · simpa [ctxTySubst, List.map_map, Function.comp_def] using ihb σ
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb σ
    exact .weaken (ctxSplit_mapCtx (tySubst σ) hsp) (ihs σ) (ihb σ)
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb σ
    exact .contract (ctxSplit_mapCtx (tySubst σ) hsp) (ihs σ) (ihb σ)
  · intro Γ σ; exact .nil
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts σ
    exact .cons (ctxSplit_mapCtx (tySubst σ) hsp) (iht σ) (ihts σ)

/-- Type renaming preserves `HasLLLType` and `HasLLLTypeList`. -/
theorem HasLLLType.tyRename_all :
    (∀ {Γ t A}, HasLLLType Γ t A → ∀ ρ, HasLLLType (ctxTyRename ρ Γ) (tyRenameTerm ρ t) (tyRename ρ A)) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As →
      ∀ ρ, HasLLLTypeList (ctxTyRename ρ Γ) (tyRenameTermList ρ ts) (As.map (tyRename ρ))) :=
  ⟨fun {Γ t A} h ρ => by
    rw [ctxTyRename_eq_ctxTySubst, tyRename_eq_tySubst]
    exact HasLLLType.tySubst_all.1 h _,
   fun {Γ ts As} h ρ => by
    rw [ctxTyRename_eq_ctxTySubst]
    have hmap : As.map (tyRename ρ) = As.map (tySubst (fun x => .tvar (ρ x))) := by
      congr 1; funext T; exact tyRename_eq_tySubst ρ T
    rw [hmap]
    exact HasLLLType.tySubst_all.2 h _⟩

/-- Linear renaming witness `RenameCtx Γ Δ ρ`: active assumptions in `Γ` map injectively to
disjoint slices of `Δ`, with unused entries affine-weakenable at `nil`. -/
inductive RenameCtx : LinCtx → LinCtx → (Nat → Nat) → Prop where
  | nil {Δ : LinCtx} {ρ : Nat → Nat} : RenameCtx [] Δ ρ
  | consNone {Γ Δ : LinCtx} {ρ : Nat → Nat} :
      RenameCtx Γ Δ (fun x => ρ (x + 1)) → RenameCtx (none :: Γ) Δ ρ
  | consSome {A : LLLTy} {Γ Δ₁ Δ₂ Δ : LinCtx} {ρ : Nat → Nat} :
      CtxSplit Δ₁ Δ₂ Δ →
      IsSingletonCtx Δ₁ (ρ 0) A →
      RenameCtx Γ Δ₂ (fun x => ρ (x + 1)) →
      RenameCtx (some A :: Γ) Δ ρ

private theorem RenameCtx.congr {Γ Δ : LinCtx} {ρ₁ ρ₂ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ₁) (heq : ∀ x, ρ₁ x = ρ₂ x) : RenameCtx Γ Δ ρ₂ := by
  induction h generalizing ρ₂ with
  | nil => exact .nil
  | consNone _ ih => exact .consNone (ih fun x => heq (x + 1))
  | consSome hsp hs _ ih => exact .consSome hsp (heq 0 ▸ hs) (ih fun x => heq (x + 1))

private theorem RenameCtx.lookup {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : ∀ {i A}, Γ[i]? = some (some A) → Δ[ρ i]? = some (some A) := by
  induction h with
  | nil => intro i A hi; simp at hi
  | consNone _ ih =>
      intro i A hi
      cases i with
      | zero => simp at hi
      | succ n => exact ih hi
  | consSome hsp hs _ ih =>
      intro i A hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact hsp.getElem?_left hs.getElem?
      | succ n => exact hsp.getElem?_right (ih hi)

private theorem RenameCtx.split {Γ₁ Γ₂ Γ Δ : LinCtx} {ρ : Nat → Nat}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hren : RenameCtx Γ Δ ρ) :
    ∃ Δ₁ Δ₂, CtxSplit Δ₁ Δ₂ Δ ∧ RenameCtx Γ₁ Δ₁ ρ ∧ RenameCtx Γ₂ Δ₂ ρ := by
  induction hsp generalizing Δ ρ with
  | nil =>
      exact ⟨Δ, List.replicate Δ.length none, ctxSplit_none_right Δ, .nil, .nil⟩
  | cons he _ ih =>
      cases he with
      | none =>
          cases hren with
          | consNone hrest =>
              obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := ih hrest
              exact ⟨Δ₁, Δ₂, hdsp, .consNone hr₁, .consNone hr₂⟩
      | left A =>
          cases hren with
          | consSome hd0 hs hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hr₁, hr₂⟩ := ih hrest
              obtain ⟨Δ₁, hd_left, hd_top⟩ := hdr.symm.assoc_right hd0.symm
              exact ⟨Δ₁, Δ_r2, hd_top.symm, .consSome hd_left.symm hs hr₁, .consNone hr₂⟩
      | right A =>
          cases hren with
          | consSome hd0 hs hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hr₁, hr₂⟩ := ih hrest
              obtain ⟨Δ₂, hd_right, hd_top⟩ := hdr.assoc_right hd0.symm
              exact ⟨Δ_r1, Δ₂, hd_top, .consNone hr₁, .consSome hd_right.symm hs hr₂⟩

private theorem RenameCtx.padOne {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx Γ (none :: Δ) (fun x => ρ x + 1) := by
  induction h with
  | nil => exact .nil
  | consNone _ ih => exact .consNone ih
  | consSome hsp hs _ ih => exact .consSome (.cons .none hsp) (.tail hs) ih

private theorem RenameCtx.liftOne (B : LLLTy) {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx (some B :: Γ) (some B :: Δ) (liftRen 1 ρ) := by
  have hsp : CtxSplit (some B :: List.replicate Δ.length none) (none :: Δ) (some B :: Δ) :=
    .cons (.left B) (ctxSplit_none_left Δ)
  have hs₀ : IsSingletonCtx (some B :: List.replicate Δ.length none) (liftRen 1 ρ 0) B := by
    simp only [liftRen, show (0 : Nat) < 1 by omega, ↓reduceIte]
    exact .head (allNone_replicate Δ.length)
  have hrest : RenameCtx Γ (none :: Δ) (fun x => liftRen 1 ρ (x + 1)) :=
    h.padOne.congr fun x => by simp [liftRen]
  exact .consSome hsp hs₀ hrest

private theorem RenameCtx.liftTwo (A B : LLLTy) {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) :
    RenameCtx (some A :: some B :: Γ) (some A :: some B :: Δ) (liftRen 2 ρ) := by
  refine ((h.liftOne B).liftOne A).congr fun x => ?_
  simp only [liftRen]
  by_cases hx0 : x < 1
  · have hx2 : x < 2 := by omega
    simp [hx0, hx2]
  · by_cases hx1 : x - 1 < 1
    · have hx2 : x < 2 := by omega
      simp [hx0, hx1, hx2]; omega
    · have hx2 : ¬ x < 2 := by omega
      have hsub : x - 1 - 1 = x - 2 := by omega
      simp only [hx0, hx1, hx2, ↓reduceIte, hsub]

private theorem IsSingletonCtx.tyRename (f : Nat → Nat) {Γ : LinCtx} {i : Nat} {A : LLLTy}
    (h : IsSingletonCtx Γ i A) : IsSingletonCtx (ctxTyRename f Γ) i (LightLinearLogic.tyRename f A) := by
  induction h with
  | head hn => exact .head (allNone_mapCtx (LightLinearLogic.tyRename f) hn)
  | tail _ ih => exact .tail ih

private theorem RenameCtx.tyRename (f : Nat → Nat) {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx (ctxTyRename f Γ) (ctxTyRename f Δ) ρ := by
  induction h with
  | nil => exact .nil
  | consNone _ ih => exact .consNone ih
  | consSome hsp hs _ ih =>
      exact .consSome (ctxSplit_mapCtx (LightLinearLogic.tyRename f) hsp) (hs.tyRename f) ih

/-- Master Variable Renaming Theorem for `HasLLLType` and `HasLLLTypeList`. -/
theorem HasLLLType.rename_all :
    (∀ {Γ t A}, HasLLLType Γ t A → ∀ {Δ ρ}, RenameCtx Γ Δ ρ → HasLLLType Δ (rename ρ t) A) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As →
      ∀ {Δ ρ}, RenameCtx Γ Δ ρ → HasLLLTypeList Δ (renameList ρ ts) As) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi Δ ρ hr; exact .var (hr.lookup hi)
  · intro Γ Δ ρ _; exact .unitI
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ihs ihb Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .unitE hdsp (ihs hr₁) (ihb hr₂)
  · intro Γ A B b _ ihb Δ ρ hr; exact .lolliI (ihb (hr.liftOne A))
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ihf iha Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .lolliE hdsp (ihf hr₁) (iha hr₂)
  · intro Γ₁ Γ₂ Γ A B a b hsp _ _ iha ihb Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .tensorI hdsp (iha hr₁) (ihb hr₂)
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ _ ihs ihb Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .tensorE hdsp (ihs hr₁) (ihb (hr₂.liftTwo A B))
  · intro Γ A B v _ ihv Δ ρ hr; exact .oplusIL (ihv hr)
  · intro Γ A B v _ ihv Δ ρ hr; exact .oplusIR (ihv hr)
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp _ _ hu₁ hu₂ ihe ihs _ _ Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .oplusE hdsp (ihe hr₂) (ihs hr₁) hu₁ hu₂
  · intro Γ A b _ ihb Δ ρ hr; exact .forallI (ihb (hr.tyRename Nat.succ))
  · intro Γ A B f _ ihf Δ ρ hr; exact .forallE (ihf hr)
  · intro Γ A b hb _ Δ ρ _; exact .lightProm0 hb
  · intro Γ A B s b _ hb ihs _ Δ ρ hr; exact .lightProm1 (ihs hr) hb
  · intro Γ Bs C args b _ hb iha _ Δ ρ hr; exact .paraProm (iha hr) hb
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .weaken hdsp (ihs hr₁) (ihb hr₂)
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .contract hdsp (ihs hr₁) (ihb (hr₂.liftTwo (.bang A) (.bang A)))
  · intro Γ Δ ρ _; exact .nil
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .cons hdsp (iht hr₁) (ihts hr₂)

private theorem isSingleton_replicate_append (A : LLLTy) (n : Nat) :
    ∀ Pre : LinCtx,
      IsSingletonCtx (List.replicate Pre.length none ++ some A :: List.replicate n none) Pre.length A
  | [] => .head (allNone_replicate n)
  | _ :: Pre => .tail (isSingleton_replicate_append A n Pre)

private theorem renameCtx_add_pad : ∀ Γ Pre : LinCtx,
    RenameCtx Γ (Pre ++ Γ) (· + Pre.length)
  | [], _ => .nil
  | none :: Γ, Pre => by
      have h0 := renameCtx_add_pad Γ (Pre ++ [none])
      have h1 : (Pre ++ [none]) ++ Γ = Pre ++ (none :: Γ) := by simp [List.append_assoc]
      rw [h1] at h0
      have ih : RenameCtx Γ (Pre ++ (none :: Γ)) (fun x => x + 1 + Pre.length) :=
        h0.congr fun x => by simp [List.length_append]; omega
      exact .consNone ih
  | some A :: Γ, Pre => by
      have h0 := renameCtx_add_pad Γ (Pre ++ [none])
      have h1 : (Pre ++ [none]) ++ Γ = Pre ++ (none :: Γ) := by simp [List.append_assoc]
      rw [h1] at h0
      have ih : RenameCtx Γ (Pre ++ (none :: Γ)) (fun x => x + 1 + Pre.length) :=
        h0.congr fun x => by simp [List.length_append]; omega
      let Δ₁ : LinCtx := List.replicate Pre.length none ++ (some A :: List.replicate Γ.length none)
      let Δ₂ : LinCtx := Pre ++ (none :: Γ)
      have hsp : CtxSplit Δ₁ Δ₂ (Pre ++ (some A :: Γ)) :=
        ctxSplit_append (ctxSplit_none_left Pre) (.cons (.left A) (ctxSplit_none_left Γ))
      have hs : IsSingletonCtx Δ₁ (0 + Pre.length) A := by
        simpa [Nat.zero_add] using isSingleton_replicate_append A Γ.length Pre
      exact .consSome hsp hs ih

/-- Prepending any context `Pre` corresponds to shifting free variables by `Pre.length`. -/
theorem HasLLLType.padPrefix {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (h : HasLLLType Γ t A) (Pre : LinCtx) :
    HasLLLType (Pre ++ Γ) (rename (· + Pre.length) t) A :=
  HasLLLType.rename_all.1 h (renameCtx_add_pad Γ Pre)

/-- `HasLLLTypeList` variant of `padPrefix`. -/
theorem HasLLLTypeList.padPrefix {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy}
    (h : HasLLLTypeList Γ ts As) (Pre : LinCtx) :
    HasLLLTypeList (Pre ++ Γ) (renameList (· + Pre.length) ts) As :=
  HasLLLType.rename_all.2 h (renameCtx_add_pad Γ Pre)

/-- Inserting two `none` slots after `2` leading variables via `rename (liftRen 2 (· + 2))`. -/
theorem HasLLLType.insertTwoAfterTwo {A B : LLLTy} {Γ : LinCtx} {t : LLLTerm} {C : LLLTy}
    (h : HasLLLType (some A :: some B :: Γ) t C) :
    HasLLLType (some A :: some B :: none :: none :: Γ) (rename (liftRen 2 (· + 2)) t) C := by
  have h1 := renameCtx_add_pad Γ [none, none]
  have h2 := h1.liftTwo A B
  refine HasLLLType.rename_all.1 h ?_
  simpa using h2

/-- Parallel substitution typing witness `SubstCtx Γ Δ σ`. -/
inductive SubstCtx : LinCtx → LinCtx → (Nat → LLLTerm) → Prop where
  | nil {Δ : LinCtx} {σ : Nat → LLLTerm} : SubstCtx [] Δ σ
  | consNone {Γ Δ : LinCtx} {σ : Nat → LLLTerm} :
      SubstCtx Γ Δ (fun x => σ (x + 1)) → SubstCtx (none :: Γ) Δ σ
  | consSome {A : LLLTy} {Γ Δ₁ Δ₂ Δ : LinCtx} {σ : Nat → LLLTerm} :
      CtxSplit Δ₁ Δ₂ Δ →
      HasLLLType Δ₁ (σ 0) A →
      SubstCtx Γ Δ₂ (fun x => σ (x + 1)) →
      SubstCtx (some A :: Γ) Δ σ

private theorem SubstCtx.congr {Γ Δ : LinCtx} {σ₁ σ₂ : Nat → LLLTerm}
    (h : SubstCtx Γ Δ σ₁) (heq : ∀ x, σ₁ x = σ₂ x) : SubstCtx Γ Δ σ₂ := by
  induction h generalizing σ₂ with
  | nil => exact .nil
  | consNone _ ih => exact .consNone (ih fun x => heq (x + 1))
  | consSome hsp ht _ ih => exact .consSome hsp (heq 0 ▸ ht) (ih fun x => heq (x + 1))

private theorem SubstCtx.lookup {Γ Δ : LinCtx} {σ : Nat → LLLTerm}
    (h : SubstCtx Γ Δ σ) : ∀ {i A}, Γ[i]? = some (some A) → HasLLLType Δ (σ i) A := by
  induction h with
  | nil => intro i A hi; simp at hi
  | consNone _ ih =>
      intro i A hi
      cases i with
      | zero => simp at hi
      | succ n => exact ih hi
  | consSome hsp ht _ ih =>
      intro i A hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact HasLLLType.weakenSplit_all.1 ht hsp
      | succ n => exact HasLLLType.weakenSplit_all.1 (ih hi) hsp.symm

private theorem SubstCtx.split {Γ₁ Γ₂ Γ Δ : LinCtx} {σ : Nat → LLLTerm}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hsub : SubstCtx Γ Δ σ) :
    ∃ Δ₁ Δ₂, CtxSplit Δ₁ Δ₂ Δ ∧ SubstCtx Γ₁ Δ₁ σ ∧ SubstCtx Γ₂ Δ₂ σ := by
  induction hsp generalizing Δ σ with
  | nil =>
      exact ⟨Δ, List.replicate Δ.length none, ctxSplit_none_right Δ, .nil, .nil⟩
  | cons he _ ih =>
      cases he with
      | none =>
          cases hsub with
          | consNone hrest =>
              obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := ih hrest
              exact ⟨Δ₁, Δ₂, hdsp, .consNone hs₁, .consNone hs₂⟩
      | left A =>
          cases hsub with
          | consSome hd0 ht hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hs₁, hs₂⟩ := ih hrest
              obtain ⟨Δ₁, hd_left, hd_top⟩ := hdr.symm.assoc_right hd0.symm
              exact ⟨Δ₁, Δ_r2, hd_top.symm, .consSome hd_left.symm ht hs₁, .consNone hs₂⟩
      | right A =>
          cases hsub with
          | consSome hd0 ht hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hs₁, hs₂⟩ := ih hrest
              obtain ⟨Δ₂, hd_right, hd_top⟩ := hdr.assoc_right hd0.symm
              exact ⟨Δ_r1, Δ₂, hd_top, .consNone hs₁, .consSome hd_right.symm ht hs₂⟩

private theorem SubstCtx.padOne {Γ Δ : LinCtx} {σ : Nat → LLLTerm}
    (h : SubstCtx Γ Δ σ) : SubstCtx Γ (none :: Δ) (fun x => rename (· + 1) (σ x)) := by
  induction h with
  | nil => exact .nil
  | consNone _ ih => exact .consNone ih
  | consSome hsp ht _ ih => exact .consSome (.cons .none hsp) (ht.padPrefix [none]) ih

private theorem SubstCtx.liftOne (B : LLLTy) {Γ Δ : LinCtx} {σ : Nat → LLLTerm}
    (h : SubstCtx Γ Δ σ) : SubstCtx (some B :: Γ) (some B :: Δ) (liftSubst 1 σ) := by
  have hsp : CtxSplit (some B :: List.replicate Δ.length none) (none :: Δ) (some B :: Δ) :=
    .cons (.left B) (ctxSplit_none_left Δ)
  have ht₀ : HasLLLType (some B :: List.replicate Δ.length none) (liftSubst 1 σ 0) B := by
    simp [liftSubst]; exact .var (by simp)
  have hrest : SubstCtx Γ (none :: Δ) (fun x => liftSubst 1 σ (x + 1)) :=
    h.padOne.congr fun x => by simp [liftSubst]
  exact .consSome hsp ht₀ hrest

private theorem SubstCtx.liftTwo (A B : LLLTy) {Γ Δ : LinCtx} {σ : Nat → LLLTerm}
    (h : SubstCtx Γ Δ σ) :
    SubstCtx (some A :: some B :: Γ) (some A :: some B :: Δ) (liftSubst 2 σ) := by
  refine ((h.liftOne B).liftOne A).congr fun x => ?_
  simp only [liftSubst]
  by_cases hx0 : x < 1
  · have hx2 : x < 2 := by omega
    simp [hx0, hx2]
  · by_cases hx1 : x - 1 < 1
    · have hx2 : x < 2 := by omega
      have hval : x = 1 := by omega
      subst hval; rfl
    · have hx2 : ¬ x < 2 := by omega
      have hsub : x - 1 - 1 = x - 2 := by omega
      simp only [hx0, hx1, hx2, ↓reduceIte, hsub, rename_comp_all.1]
      exact rename_congr_all.1 _ fun y => by simp

private theorem SubstCtx.tyShift {Γ Δ : LinCtx} {σ : Nat → LLLTerm}
    (h : SubstCtx Γ Δ σ) :
    SubstCtx (ctxTyRename Nat.succ Γ) (ctxTyRename Nat.succ Δ) (fun x => tyShiftTerm (σ x)) := by
  induction h with
  | nil => exact .nil
  | consNone _ ih => exact .consNone ih
  | consSome hsp ht _ ih =>
      exact .consSome (ctxSplit_mapCtx (tyRename Nat.succ) hsp)
        (HasLLLType.tyRename_all.1 ht Nat.succ) ih

private theorem SubstCtx.id : ∀ Γ : LinCtx, SubstCtx Γ Γ LLLTerm.var
  | [] => .nil
  | none :: Γ => .consNone ((SubstCtx.id Γ).padOne.congr fun _ => rfl)
  | some A :: Γ =>
      ((SubstCtx.id Γ).liftOne A).congr fun | 0 => rfl | _ + 1 => rfl

/-- Master Parallel Substitution Typing Theorem for `HasLLLType` and `HasLLLTypeList`. -/
theorem HasLLLType.subst_all :
    (∀ {Γ t A}, HasLLLType Γ t A → ∀ {Δ σ}, SubstCtx Γ Δ σ → HasLLLType Δ (subst σ t) A) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As →
      ∀ {Δ σ}, SubstCtx Γ Δ σ → HasLLLTypeList Δ (substList σ ts) As) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi Δ σ hsub; exact hsub.lookup hi
  · intro Γ Δ σ _; exact .unitI
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ihs ihb Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .unitE hdsp (ihs hs₁) (ihb hs₂)
  · intro Γ A B b _ ihb Δ σ hsub; exact .lolliI (ihb (hsub.liftOne A))
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ihf iha Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .lolliE hdsp (ihf hs₁) (iha hs₂)
  · intro Γ₁ Γ₂ Γ A B a b hsp _ _ iha ihb Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .tensorI hdsp (iha hs₁) (ihb hs₂)
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ _ ihs ihb Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .tensorE hdsp (ihs hs₁) (ihb (hs₂.liftTwo A B))
  · intro Γ A B v _ ihv Δ σ hsub; exact .oplusIL (ihv hsub)
  · intro Γ A B v _ ihv Δ σ hsub; exact .oplusIR (ihv hsub)
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp _ _ hu₁ hu₂ ihe ihs _ _ Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .oplusE hdsp (ihe hs₂) (ihs hs₁) hu₁ hu₂
  · intro Γ A b _ ihb Δ σ hsub; exact .forallI (ihb hsub.tyShift)
  · intro Γ A B f _ ihf Δ σ hsub; exact .forallE (ihf hsub)
  · intro Γ A b hb _ Δ σ _; exact .lightProm0 hb
  · intro Γ A B s b _ hb ihs _ Δ σ hsub; exact .lightProm1 (ihs hsub) hb
  · intro Γ Bs C args b _ hb iha _ Δ σ hsub; exact .paraProm (iha hsub) hb
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .weaken hdsp (ihs hs₁) (ihb hs₂)
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .contract hdsp (ihs hs₁) (ihb (hs₂.liftTwo (.bang A) (.bang A)))
  · intro Γ Δ σ _; exact .nil
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .cons hdsp (iht hs₁) (ihts hs₂)

/-- Single-variable top substitution preserves `HasLLLType`. -/
theorem HasLLLType.substTop {Γ₁ Γ₂ Γ : LinCtx} {A C : LLLTy} {v b : LLLTerm}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hv : HasLLLType Γ₁ v A) (hb : HasLLLType (some A :: Γ₂) b C) :
    HasLLLType Γ (substTop v b) C :=
  HasLLLType.subst_all.1 hb (.consSome hsp hv (SubstCtx.id Γ₂))

/-- Pair substitution `(v₀, v₁)` preserves `HasLLLType`. -/
theorem HasLLLType.substPair {Γ₁ Γ₂ Γ₃ Γ₁₂ Γ : LinCtx} {A B C : LLLTy} {v₀ v₁ b : LLLTerm}
    (hsp₁ : CtxSplit Γ₁ Γ₂ Γ₁₂) (hsp : CtxSplit Γ₁₂ Γ₃ Γ)
    (hv₀ : HasLLLType Γ₁ v₀ A) (hv₁ : HasLLLType Γ₂ v₁ B)
    (hb : HasLLLType (some A :: some B :: Γ₃) b C) :
    HasLLLType Γ (substPair v₀ v₁ b) C := by
  obtain ⟨Γ₂₃, hsp₂₃, hsp_top⟩ := hsp₁.assoc_right hsp
  exact HasLLLType.subst_all.1 hb (.consSome hsp_top hv₀ (.consSome hsp₂₃ hv₁ (SubstCtx.id Γ₃)))

/-- Contraction substitution `substContract1` for `betaContract1` preserves `HasLLLType`. -/
theorem HasLLLType.substContract1 {Γ₂ : LinCtx} {A D C : LLLTy} {b₀ u : LLLTerm}
    (hb₀ : HasLLLType [some D] b₀ A)
    (hu : HasLLLType (some (.bang A) :: some (.bang A) :: Γ₂) u C) :
    HasLLLType (some (.bang D) :: some (.bang D) :: Γ₂)
      (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) C := by
  let Δ₁ : LinCtx := some (.bang D) :: none :: List.replicate Γ₂.length none
  let Δ₂ : LinCtx := none :: some (.bang D) :: Γ₂
  let Δ₂₁ : LinCtx := none :: some (.bang D) :: List.replicate Γ₂.length none
  let Δ₂₂ : LinCtx := none :: none :: Γ₂
  have hsp₁ : CtxSplit Δ₁ Δ₂ (some (.bang D) :: some (.bang D) :: Γ₂) :=
    .cons (.left (.bang D)) (.cons (.right (.bang D)) (ctxSplit_none_left Γ₂))
  have hsp₂ : CtxSplit Δ₂₁ Δ₂₂ Δ₂ :=
    .cons .none (.cons (.left (.bang D)) (ctxSplit_none_left Γ₂))
  have ht₀ : HasLLLType Δ₁ (.lightProm (some (.var 0)) b₀) (.bang A) :=
    .lightProm1 (.var (by simp [Δ₁])) hb₀
  have ht₁ : HasLLLType Δ₂₁ (.lightProm (some (.var 1)) b₀) (.bang A) :=
    .lightProm1 (.var (by simp [Δ₂₁])) hb₀
  have hrest : SubstCtx Γ₂ Δ₂₂ (fun x => .var (x + 2)) :=
    (SubstCtx.id Γ₂).padOne.padOne
  exact HasLLLType.subst_all.1 hu (.consSome hsp₁ ht₀ (.consSome hsp₂ ht₁ hrest))

private theorem SubstCtx.weakenSplit {Γ Δ₁ Δ₂ Δ : LinCtx} {σ : Nat → LLLTerm}
    (hsub : SubstCtx Γ Δ₁ σ) (hsp : CtxSplit Δ₁ Δ₂ Δ) : SubstCtx Γ Δ σ := by
  induction hsub generalizing Δ₂ Δ with
  | nil => exact .nil
  | consNone _ ih => exact .consNone (ih hsp)
  | consSome hd hs _ ih =>
      obtain ⟨Δ_mid, hsp_mid, hsp_top⟩ := hd.assoc_right hsp
      exact .consSome hsp_top hs (ih hsp_mid)

private theorem substCtx_prefix : ∀ {As : List LLLTy} {vs : List LLLTerm} {Γ_vs Γ_u Γ : LinCtx},
    CtxSplit Γ_vs Γ_u Γ →
    HasLLLTypeList Γ_vs vs As →
    SubstCtx (As.map some ++ Γ_u) Γ
      (fun x => if h : x < vs.length then vs[x]'h else .var (x - vs.length))
  | [], [], _, _, _, hsp, .nil => by
      refine ((SubstCtx.id _).weakenSplit hsp.symm).congr fun x => ?_
      simp [Nat.not_lt_zero]
  | _ :: _, _ :: xs, _, Γ_u, Γ, hsp, .cons hsp_x hx hxs => by
      obtain ⟨Γ_mid, hsp_rest, hsp_top⟩ := hsp_x.assoc_right hsp
      have hlen := hxs.length_eq
      refine .consSome hsp_top (by simp [hx]) ((substCtx_prefix hsp_rest hxs).congr fun y => ?_)
      simp only [List.length_cons]
      by_cases hy : y < xs.length
      · have hy1 : y + 1 < xs.length + 1 := by omega
        simp [hy, hy1]
      · have hy1 : ¬ y + 1 < xs.length + 1 := by omega
        simp [hy, hy1]

private theorem renameCtx_appendNone (Post : LinCtx) :
    ∀ Γ : LinCtx, RenameCtx Γ (Γ ++ List.replicate Post.length none) id
  | [] => .nil
  | none :: Γ => .consNone ((renameCtx_appendNone Post Γ).padOne.congr fun _ => rfl)
  | some B :: Γ => by
      have hspB : CtxSplit (some B :: List.replicate (Γ ++ List.replicate Post.length none).length none)
          (none :: (Γ ++ List.replicate Post.length none))
          (some B :: (Γ ++ List.replicate Post.length none)) :=
        .cons (.left B) (ctxSplit_none_left _)
      exact .consSome hspB (.head (allNone_replicate _))
        ((renameCtx_appendNone Post Γ).padOne.congr fun _ => rfl)

private theorem HasLLLType.appendNone {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (h : HasLLLType Γ t A) (Post : LinCtx) : HasLLLType (Γ ++ Post) t A := by
  have hsp : CtxSplit (Γ ++ List.replicate Post.length none)
      (List.replicate Γ.length none ++ Post) (Γ ++ Post) :=
    ctxSplit_append (ctxSplit_none_right Γ) (ctxSplit_none_left Post)
  have h1 := HasLLLType.weakenSplit_all.1 (HasLLLType.rename_all.1 h (renameCtx_appendNone Post Γ)) hsp
  rwa [rename_id_all.1] at h1

/-- Prefix substitution `substPrefix vs body` preserves `HasLLLType`. -/
theorem HasLLLType.substPrefix {As : List LLLTy} {vs : List LLLTerm} {Γ_vs : LinCtx}
    {body : LLLTerm} {C : LLLTy}
    (hvs : HasLLLTypeList Γ_vs vs As) (hbody : HasLLLType (As.map some) body C) :
    HasLLLType Γ_vs (substPrefix vs body) C := by
  have hsub := substCtx_prefix (ctxSplit_none_right Γ_vs) hvs
  have hbody' := hbody.appendNone (List.replicate Γ_vs.length none)
  exact HasLLLType.subst_all.1 hbody' hsub

private theorem SubstCtx.padRep : ∀ (n : Nat) {Γ Δ : LinCtx} {σ : Nat → LLLTerm},
    SubstCtx Γ Δ σ →
    SubstCtx Γ (List.replicate n none ++ Δ) (fun x => rename (· + n) (σ x))
  | 0, _, _, _, h => h.congr fun x =>
      ((rename_congr_all.1 _ fun _ => rfl).trans (rename_id_all.1 _)).symm
  | n + 1, _, _, σ, h => by
      have ih := (SubstCtx.padRep n h).padOne
      refine ih.congr fun x => ?_
      simp only [rename_comp_all.1]
      exact rename_congr_all.1 (σ x) fun y => by simp; omega

/-- Splice substitution `substSplice As₁.length Mid.length v body` preserves `HasLLLType`. -/
theorem HasLLLType.substSplice {As₁ As₂ Mid : LinCtx} {A C : LLLTy} {v body : LLLTerm}
    (hbody : HasLLLType (As₁ ++ [some A] ++ As₂) body C)
    (hv : HasLLLType Mid v A) :
    HasLLLType (As₁ ++ Mid ++ As₂) (substSplice As₁.length Mid.length v body) C := by
  suffices hsub : SubstCtx (As₁ ++ [some A] ++ As₂) (As₁ ++ Mid ++ As₂)
      (fun x => if x < As₁.length then .var x
        else if x == As₁.length then rename (· + As₁.length) v
        else .var (x - 1 + Mid.length)) from
    HasLLLType.subst_all.1 hbody hsub
  clear hbody
  induction As₁ with
  | nil =>
      simp only [List.nil_append, List.length_nil]
      have hsp : CtxSplit (Mid ++ List.replicate As₂.length none)
          (List.replicate Mid.length none ++ As₂) (Mid ++ As₂) :=
        ctxSplit_append (ctxSplit_none_right Mid) (ctxSplit_none_left As₂)
      have hv0 : rename (· + 0) v = v :=
        (rename_congr_all.1 v fun _ => rfl).trans (rename_id_all.1 v)
      have hv_ext : HasLLLType (Mid ++ List.replicate As₂.length none) (rename (· + 0) v) A := by
        rw [hv0]; exact hv.appendNone (List.replicate As₂.length none)
      have hrest : SubstCtx As₂ (List.replicate Mid.length none ++ As₂)
          (fun x => .var (x + Mid.length)) := by
        simpa [rename] using (SubstCtx.id As₂).padRep Mid.length
      refine .consSome hsp hv_ext (hrest.congr fun x => ?_)
      simp
  | cons o As₁ ih =>
      have hsub_pad := ih.padOne
      cases o with
      | none =>
          refine .consNone (hsub_pad.congr fun x => ?_)
          simp only [List.length_cons]
          by_cases hx1 : x < As₁.length
          · have hx2 : x + 1 < As₁.length + 1 := by omega
            simp [hx1, hx2, rename]
          · by_cases hxeq : x = As₁.length
            · subst hxeq
              have hx2 : ¬ As₁.length + 1 < As₁.length + 1 := by omega
              simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, hx2, rename_comp_all.1]
              exact rename_congr_all.1 v fun y => by simp; omega
            · have hx2 : ¬ x + 1 < As₁.length + 1 := by omega
              have hne1 : (x == As₁.length) = false := beq_false_of_ne hxeq
              have hne2 : (x + 1 == As₁.length + 1) = false := beq_false_of_ne (by omega)
              simp only [hx1, hne1, hx2, hne2, Bool.false_eq_true, ↓reduceIte, rename]
              congr 1; omega
      | some B =>
          have hsp : CtxSplit (some B :: List.replicate (As₁ ++ Mid ++ As₂).length none)
              (none :: (As₁ ++ Mid ++ As₂)) (some B :: (As₁ ++ Mid ++ As₂)) :=
            .cons (.left B) (ctxSplit_none_left _)
          have hrest : SubstCtx (As₁ ++ [some A] ++ As₂) (none :: (As₁ ++ Mid ++ As₂))
              (fun x => if x + 1 < As₁.length + 1 then .var (x + 1)
                else if x + 1 == As₁.length + 1 then rename (· + (As₁.length + 1)) v
                else .var (x + 1 - 1 + Mid.length)) := by
            refine hsub_pad.congr fun x => ?_
            by_cases hx1 : x < As₁.length
            · have hx2 : x + 1 < As₁.length + 1 := by omega
              simp [hx1, hx2, rename]
            · by_cases hxeq : x = As₁.length
              · subst hxeq
                have hx2 : ¬ As₁.length + 1 < As₁.length + 1 := by omega
                simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, hx2, rename_comp_all.1]
                exact rename_congr_all.1 v fun y => by simp; omega
              · have hx2 : ¬ x + 1 < As₁.length + 1 := by omega
                have hne1 : (x == As₁.length) = false := beq_false_of_ne hxeq
                have hne2 : (x + 1 == As₁.length + 1) = false := beq_false_of_ne (by omega)
                simp only [hx1, hne1, hx2, hne2, Bool.false_eq_true, ↓reduceIte, rename]
                congr 1; omega
          exact SubstCtx.consSome (A := B) hsp (.var (by simp)) hrest

/-! ## Section 4: `LLLStep` Reduction, Subject Reduction, Depth, Renaming, and Substitution -/

mutual
  /-- Small-step reduction `LLLStep` for `LLL2`, covering linear/polymorphic β-rules,
  `!`-weakening/`!`-contraction/`!`–`!` and neutral `§`-promotion cut elimination, commutative
  conversions out of single-scrutinee positions, and full structural congruences. -/
  inductive LLLStep : LLLTerm → LLLTerm → Prop where
    | betaUnit (b : LLLTerm) :
        LLLStep (.letUnit .unitVal b) b
    | betaLolli (ty : LLLTy) (b a : LLLTerm) :
        occCount 0 b ≤ 1 →
        LLLStep (.app (.lam ty b) a) (substTop a b)
    | betaTensor (a b u : LLLTerm) :
        occCount 0 u ≤ 1 → occCount 1 u ≤ 1 →
        LLLStep (.letPair (.pair a b) u) (substPair a b u)
    | betaOplusL (env : List LLLTerm) (ty : LLLTy) (v u₁ u₂ : LLLTerm) :
        occCount 0 u₁ ≤ 1 →
        (∀ i, i < env.length → occCount (i + 1) u₁ ≤ 1) →
        closedAt (env.length + 1) u₁ = true →
        LLLStep (.caseSum env (.inl ty v) u₁ u₂) (substPrefix (v :: env) u₁)
    | betaOplusR (env : List LLLTerm) (ty : LLLTy) (v u₁ u₂ : LLLTerm) :
        occCount 0 u₂ ≤ 1 →
        (∀ i, i < env.length → occCount (i + 1) u₂ ≤ 1) →
        closedAt (env.length + 1) u₂ = true →
        LLLStep (.caseSum env (.inr ty v) u₁ u₂) (substPrefix (v :: env) u₂)
    | betaForall (b : LLLTerm) (ty : LLLTy) :
        LLLStep (.tApp (.tLam b) ty) (tySubstTermTop b ty)
    | betaWeaken0 (b₀ u : LLLTerm) :
        LLLStep (.weakenBang (.lightProm none b₀) u) u
    | betaWeaken1 (s b₀ u : LLLTerm) :
        LLLStep (.weakenBang (.lightProm (some s) b₀) u) (.weakenBang s u)
    | betaContract0 (b₀ u : LLLTerm) :
        occCount 0 u ≤ 1 → occCount 1 u ≤ 1 → closedAt 0 b₀ = true →
        LLLStep (.contractBang (.lightProm none b₀) u)
          (substPair (.lightProm none b₀) (.lightProm none b₀) u)
    | betaContract1 (s b₀ u : LLLTerm) :
        occCount 0 u ≤ 1 → occCount 1 u ≤ 1 → occCount 0 b₀ ≤ 1 → closedAt 1 b₀ = true →
        LLLStep (.contractBang (.lightProm (some s) b₀) u)
          (.contractBang s
            (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u))
    | betaLightLight0 (b₀ b : LLLTerm) :
        occCount 0 b ≤ 1 → closedAt 1 b = true → closedAt 0 b₀ = true →
        LLLStep (.lightProm (some (.lightProm none b₀)) b) (.lightProm none (substTop b₀ b))
    | betaLightLight1 (s b₀ b : LLLTerm) :
        occCount 0 b ≤ 1 → closedAt 1 b = true → occCount 0 b₀ ≤ 1 → closedAt 1 b₀ = true →
        LLLStep (.lightProm (some (.lightProm (some s) b₀)) b) (.lightProm (some s) (substTop b₀ b))
    | betaParaLight0 (vs₁ vs₂ : List LLLTerm) (b₀ b : LLLTerm) :
        occCount vs₁.length b ≤ 1 → closedAt 0 b₀ = true →
        LLLStep (.paraProm (vs₁ ++ [.lightProm none b₀] ++ vs₂) b)
          (.paraProm (vs₁ ++ vs₂) (substSplice vs₁.length 0 b₀ b))
    | betaParaLight1 (vs₁ vs₂ : List LLLTerm) (s b₀ b : LLLTerm) :
        occCount vs₁.length b ≤ 1 → occCount 0 b₀ ≤ 1 → closedAt 1 b₀ = true →
        LLLStep (.paraProm (vs₁ ++ [.lightProm (some s) b₀] ++ vs₂) b)
          (.paraProm (vs₁ ++ [s] ++ vs₂) (substSplice vs₁.length 1 b₀ b))
    | betaParaPara (vs₁ vs₂ innerArgs : List LLLTerm) (b₀ b : LLLTerm) :
        occCount vs₁.length b ≤ 1 →
        (∀ i, i < innerArgs.length → occCount i b₀ ≤ 1) →
        closedAt innerArgs.length b₀ = true →
        LLLStep (.paraProm (vs₁ ++ [.paraProm innerArgs b₀] ++ vs₂) b)
          (.paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b))
    | commLetUnitWeak (s a b : LLLTerm) :
        LLLStep (.letUnit (.weakenBang s a) b) (.weakenBang s (.letUnit a b))
    | commLetUnitCont (s a b : LLLTerm) :
        LLLStep (.letUnit (.contractBang s a) b) (.contractBang s (.letUnit a (rename (· + 2) b)))
    | commAppWeak (s f a : LLLTerm) :
        LLLStep (.app (.weakenBang s f) a) (.weakenBang s (.app f a))
    | commAppCont (s f a : LLLTerm) :
        LLLStep (.app (.contractBang s f) a) (.contractBang s (.app f (rename (· + 2) a)))
    | commLetPairWeak (s p b : LLLTerm) :
        LLLStep (.letPair (.weakenBang s p) b) (.weakenBang s (.letPair p b))
    | commLetPairCont (s p b : LLLTerm) :
        LLLStep (.letPair (.contractBang s p) b)
          (.contractBang s (.letPair p (rename (liftRen 2 (· + 2)) b)))
    | commCaseSumWeak (env : List LLLTerm) (s scrut u₁ u₂ : LLLTerm) :
        LLLStep (.caseSum env (.weakenBang s scrut) u₁ u₂) (.weakenBang s (.caseSum env scrut u₁ u₂))
    | commCaseSumCont (env : List LLLTerm) (s scrut u₁ u₂ : LLLTerm) :
        LLLStep (.caseSum env (.contractBang s scrut) u₁ u₂)
          (.contractBang s (.caseSum (renameList (· + 2) env) scrut u₁ u₂))
    | commTAppWeak (s f : LLLTerm) (ty : LLLTy) :
        LLLStep (.tApp (.weakenBang s f) ty) (.weakenBang s (.tApp f ty))
    | commTAppCont (s f : LLLTerm) (ty : LLLTy) :
        LLLStep (.tApp (.contractBang s f) ty) (.contractBang s (.tApp f ty))
    | commWeakWeak (s s₁ u : LLLTerm) :
        LLLStep (.weakenBang (.weakenBang s s₁) u) (.weakenBang s (.weakenBang s₁ u))
    | commWeakCont (s s₁ u : LLLTerm) :
        LLLStep (.weakenBang (.contractBang s s₁) u)
          (.contractBang s (.weakenBang s₁ (rename (· + 2) u)))
    | commContWeak (s s₁ u : LLLTerm) :
        LLLStep (.contractBang (.weakenBang s s₁) u) (.weakenBang s (.contractBang s₁ u))
    | commContCont (s s₁ u : LLLTerm) :
        LLLStep (.contractBang (.contractBang s s₁) u)
          (.contractBang s (.contractBang s₁ (rename (liftRen 2 (· + 2)) u)))
    | stepLetUnitL {s s' b : LLLTerm} : LLLStep s s' → LLLStep (.letUnit s b) (.letUnit s' b)
    | stepLetUnitR {s b b' : LLLTerm} : LLLStep b b' → LLLStep (.letUnit s b) (.letUnit s b')
    | stepLam {ty : LLLTy} {b b' : LLLTerm} : LLLStep b b' → LLLStep (.lam ty b) (.lam ty b')
    | stepAppL {f f' a : LLLTerm} : LLLStep f f' → LLLStep (.app f a) (.app f' a)
    | stepAppR {f a a' : LLLTerm} : LLLStep a a' → LLLStep (.app f a) (.app f a')
    | stepPairL {a a' b : LLLTerm} : LLLStep a a' → LLLStep (.pair a b) (.pair a' b)
    | stepPairR {a b b' : LLLTerm} : LLLStep b b' → LLLStep (.pair a b) (.pair a b')
    | stepLetPairL {s s' b : LLLTerm} : LLLStep s s' → LLLStep (.letPair s b) (.letPair s' b)
    | stepLetPairR {s b b' : LLLTerm} : LLLStep b b' → LLLStep (.letPair s b) (.letPair s b')
    | stepInl {ty : LLLTy} {v v' : LLLTerm} : LLLStep v v' → LLLStep (.inl ty v) (.inl ty v')
    | stepInr {ty : LLLTy} {v v' : LLLTerm} : LLLStep v v' → LLLStep (.inr ty v) (.inr ty v')
    | stepCaseEnv {env env' : List LLLTerm} {s u₁ u₂ : LLLTerm} :
        LLLStepList env env' → LLLStep (.caseSum env s u₁ u₂) (.caseSum env' s u₁ u₂)
    | stepCaseScrut {env : List LLLTerm} {s s' u₁ u₂ : LLLTerm} :
        LLLStep s s' → LLLStep (.caseSum env s u₁ u₂) (.caseSum env s' u₁ u₂)
    | stepCaseL {env : List LLLTerm} {s u₁ u₁' u₂ : LLLTerm} :
        LLLStep u₁ u₁' → LLLStep (.caseSum env s u₁ u₂) (.caseSum env s u₁' u₂)
    | stepCaseR {env : List LLLTerm} {s u₁ u₂ u₂' : LLLTerm} :
        LLLStep u₂ u₂' → LLLStep (.caseSum env s u₁ u₂) (.caseSum env s u₁ u₂')
    | stepTLam {b b' : LLLTerm} : LLLStep b b' → LLLStep (.tLam b) (.tLam b')
    | stepTApp {f f' : LLLTerm} {ty : LLLTy} : LLLStep f f' → LLLStep (.tApp f ty) (.tApp f' ty)
    | stepLightPromArg {s s' b : LLLTerm} :
        LLLStep s s' → LLLStep (.lightProm (some s) b) (.lightProm (some s') b)
    | stepLightPromBody {arg? : Option LLLTerm} {b b' : LLLTerm} :
        LLLStep b b' → LLLStep (.lightProm arg? b) (.lightProm arg? b')
    | stepParaPromArgs {args args' : List LLLTerm} {b : LLLTerm} :
        LLLStepList args args' → LLLStep (.paraProm args b) (.paraProm args' b)
    | stepParaPromBody {args : List LLLTerm} {b b' : LLLTerm} :
        LLLStep b b' → LLLStep (.paraProm args b) (.paraProm args b')
    | stepWeakenScrut {s s' b : LLLTerm} :
        LLLStep s s' → LLLStep (.weakenBang s b) (.weakenBang s' b)
    | stepWeakenBody {s b b' : LLLTerm} :
        LLLStep b b' → LLLStep (.weakenBang s b) (.weakenBang s b')
    | stepContractScrut {s s' b : LLLTerm} :
        LLLStep s s' → LLLStep (.contractBang s b) (.contractBang s' b)
    | stepContractBody {s b b' : LLLTerm} :
        LLLStep b b' → LLLStep (.contractBang s b) (.contractBang s b')

  /-- Element-wise `LLLStep` along a premise/environment list. -/
  inductive LLLStepList : List LLLTerm → List LLLTerm → Prop where
    | head {t t' : LLLTerm} {ts : List LLLTerm} : LLLStep t t' → LLLStepList (t :: ts) (t' :: ts)
    | tail {t : LLLTerm} {ts ts' : List LLLTerm} : LLLStepList ts ts' → LLLStepList (t :: ts) (t :: ts')
end

/-- Multi-step reduction `LLLSteps t n t'` taking exactly `n` `LLLStep` transitions. -/
inductive LLLSteps : LLLTerm → Nat → LLLTerm → Prop where
  | refl (t : LLLTerm) : LLLSteps t 0 t
  | step {t₁ t₂ t₃ : LLLTerm} {n : Nat} : LLLStep t₁ t₂ → LLLSteps t₂ n t₃ → LLLSteps t₁ (n + 1) t₃

/-- A term `t` is in `LLL2` normal form when no `LLLStep` applies to it. -/
def IsNormal (t : LLLTerm) : Prop :=
  ∀ t', ¬ LLLStep t t'

/-- Existential multi-step reachability `ReducesTo t t'`. -/
def ReducesTo (t t' : LLLTerm) : Prop :=
  ∃ n, LLLSteps t n t'

/-- Concatenation of multi-step reductions `LLLSteps`. -/
theorem lllSteps_trans {t₁ t₂ t₃ : LLLTerm} {m n : Nat}
    (h₁ : LLLSteps t₁ m t₂) (h₂ : LLLSteps t₂ n t₃) : LLLSteps t₁ (m + n) t₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
      rw [Nat.succ_add]
      exact .step hs (ih h₂)

/-- Embed a single `LLLStep` into a 1-step `LLLSteps`. -/
theorem lllSteps_single {t t' : LLLTerm} (h : LLLStep t t') : LLLSteps t 1 t' :=
  .step h (.refl t')

/-- Combined mutual induction principle for `LLLStep` and `LLLStepList`. -/
theorem LLLStep.inductWithList
    {P : ∀ t t', LLLStep t t' → Prop}
    {Plist : ∀ ts ts', LLLStepList ts ts' → Prop}
    (hbetaUnit : ∀ b, P _ _ (.betaUnit b))
    (hbetaLolli : ∀ ty b a hb, P _ _ (.betaLolli ty b a hb))
    (hbetaTensor : ∀ a b u h0 h1, P _ _ (.betaTensor a b u h0 h1))
    (hbetaOplusL : ∀ env ty v u₁ u₂ h0 he hc, P _ _ (.betaOplusL env ty v u₁ u₂ h0 he hc))
    (hbetaOplusR : ∀ env ty v u₁ u₂ h0 he hc, P _ _ (.betaOplusR env ty v u₁ u₂ h0 he hc))
    (hbetaForall : ∀ b ty, P _ _ (.betaForall b ty))
    (hbetaWeaken0 : ∀ b₀ u, P _ _ (.betaWeaken0 b₀ u))
    (hbetaWeaken1 : ∀ s b₀ u, P _ _ (.betaWeaken1 s b₀ u))
    (hbetaContract0 : ∀ b₀ u h0 h1 hc, P _ _ (.betaContract0 b₀ u h0 h1 hc))
    (hbetaContract1 : ∀ s b₀ u h0 h1 hb hc, P _ _ (.betaContract1 s b₀ u h0 h1 hb hc))
    (hbetaLight0 : ∀ b₀ b h0 hc hc0, P _ _ (.betaLightLight0 b₀ b h0 hc hc0))
    (hbetaLight1 : ∀ s b₀ b h0 hc hb hc0, P _ _ (.betaLightLight1 s b₀ b h0 hc hb hc0))
    (hbetaPara0 : ∀ vs₁ vs₂ b₀ b ho hc, P _ _ (.betaParaLight0 vs₁ vs₂ b₀ b ho hc))
    (hbetaPara1 : ∀ vs₁ vs₂ s b₀ b ho hb hc, P _ _ (.betaParaLight1 vs₁ vs₂ s b₀ b ho hb hc))
    (hbetaParaPara : ∀ vs₁ vs₂ args b₀ b ho hi hc, P _ _ (.betaParaPara vs₁ vs₂ args b₀ b ho hi hc))
    (hcommLetUnitW : ∀ s a b, P _ _ (.commLetUnitWeak s a b))
    (hcommLetUnitC : ∀ s a b, P _ _ (.commLetUnitCont s a b))
    (hcommAppW : ∀ s f a, P _ _ (.commAppWeak s f a))
    (hcommAppC : ∀ s f a, P _ _ (.commAppCont s f a))
    (hcommLetPairW : ∀ s p b, P _ _ (.commLetPairWeak s p b))
    (hcommLetPairC : ∀ s p b, P _ _ (.commLetPairCont s p b))
    (hcommCaseW : ∀ env s scrut u₁ u₂, P _ _ (.commCaseSumWeak env s scrut u₁ u₂))
    (hcommCaseC : ∀ env s scrut u₁ u₂, P _ _ (.commCaseSumCont env s scrut u₁ u₂))
    (hcommTAppW : ∀ s f ty, P _ _ (.commTAppWeak s f ty))
    (hcommTAppC : ∀ s f ty, P _ _ (.commTAppCont s f ty))
    (hcommWW : ∀ s s₁ u, P _ _ (.commWeakWeak s s₁ u))
    (hcommWC : ∀ s s₁ u, P _ _ (.commWeakCont s s₁ u))
    (hcommCW : ∀ s s₁ u, P _ _ (.commContWeak s s₁ u))
    (hcommCC : ∀ s s₁ u, P _ _ (.commContCont s s₁ u))
    (hletUnitL : ∀ {s s' b : LLLTerm} (h : LLLStep s s'),
      P s s' h → P (.letUnit s b) (.letUnit s' b) (.stepLetUnitL h))
    (hletUnitR : ∀ {s b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.letUnit s b) (.letUnit s b') (.stepLetUnitR h))
    (hlam : ∀ {ty : LLLTy} {b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.lam ty b) (.lam ty b') (.stepLam h))
    (happL : ∀ {f f' a : LLLTerm} (h : LLLStep f f'),
      P f f' h → P (.app f a) (.app f' a) (.stepAppL h))
    (happR : ∀ {f a a' : LLLTerm} (h : LLLStep a a'),
      P a a' h → P (.app f a) (.app f a') (.stepAppR h))
    (hpairL : ∀ {a a' b : LLLTerm} (h : LLLStep a a'),
      P a a' h → P (.pair a b) (.pair a' b) (.stepPairL h))
    (hpairR : ∀ {a b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.pair a b) (.pair a b') (.stepPairR h))
    (hletPairL : ∀ {s s' b : LLLTerm} (h : LLLStep s s'),
      P s s' h → P (.letPair s b) (.letPair s' b) (.stepLetPairL h))
    (hletPairR : ∀ {s b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.letPair s b) (.letPair s b') (.stepLetPairR h))
    (hinl : ∀ {ty : LLLTy} {v v' : LLLTerm} (h : LLLStep v v'),
      P v v' h → P (.inl ty v) (.inl ty v') (.stepInl h))
    (hinr : ∀ {ty : LLLTy} {v v' : LLLTerm} (h : LLLStep v v'),
      P v v' h → P (.inr ty v) (.inr ty v') (.stepInr h))
    (hcaseEnv : ∀ {env env' : List LLLTerm} {s u₁ u₂ : LLLTerm} (h : LLLStepList env env'),
      Plist env env' h → P (.caseSum env s u₁ u₂) (.caseSum env' s u₁ u₂) (.stepCaseEnv h))
    (hcaseScrut : ∀ {env : List LLLTerm} {s s' u₁ u₂ : LLLTerm} (h : LLLStep s s'),
      P s s' h → P (.caseSum env s u₁ u₂) (.caseSum env s' u₁ u₂) (.stepCaseScrut h))
    (hcaseL : ∀ {env : List LLLTerm} {s u₁ u₁' u₂ : LLLTerm} (h : LLLStep u₁ u₁'),
      P u₁ u₁' h → P (.caseSum env s u₁ u₂) (.caseSum env s u₁' u₂) (.stepCaseL h))
    (hcaseR : ∀ {env : List LLLTerm} {s u₁ u₂ u₂' : LLLTerm} (h : LLLStep u₂ u₂'),
      P u₂ u₂' h → P (.caseSum env s u₁ u₂) (.caseSum env s u₁ u₂') (.stepCaseR h))
    (htLam : ∀ {b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.tLam b) (.tLam b') (.stepTLam h))
    (htApp : ∀ {f f' : LLLTerm} {ty : LLLTy} (h : LLLStep f f'),
      P f f' h → P (.tApp f ty) (.tApp f' ty) (.stepTApp h))
    (hlightArg : ∀ {s s' b : LLLTerm} (h : LLLStep s s'),
      P s s' h → P (.lightProm (some s) b) (.lightProm (some s') b) (.stepLightPromArg h))
    (hlightBody : ∀ {arg? : Option LLLTerm} {b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.lightProm arg? b) (.lightProm arg? b') (.stepLightPromBody h))
    (hparaArgs : ∀ {args args' : List LLLTerm} {b : LLLTerm} (h : LLLStepList args args'),
      Plist args args' h → P (.paraProm args b) (.paraProm args' b) (.stepParaPromArgs h))
    (hparaBody : ∀ {args : List LLLTerm} {b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.paraProm args b) (.paraProm args b') (.stepParaPromBody h))
    (hweakS : ∀ {s s' b : LLLTerm} (h : LLLStep s s'),
      P s s' h → P (.weakenBang s b) (.weakenBang s' b) (.stepWeakenScrut h))
    (hweakB : ∀ {s b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.weakenBang s b) (.weakenBang s b') (.stepWeakenBody h))
    (hcontS : ∀ {s s' b : LLLTerm} (h : LLLStep s s'),
      P s s' h → P (.contractBang s b) (.contractBang s' b) (.stepContractScrut h))
    (hcontB : ∀ {s b b' : LLLTerm} (h : LLLStep b b'),
      P b b' h → P (.contractBang s b) (.contractBang s b') (.stepContractBody h))
    (hhead : ∀ {t t' : LLLTerm} {ts : List LLLTerm} (h : LLLStep t t'),
      P t t' h → Plist (t :: ts) (t' :: ts) (.head h))
    (htail : ∀ {t : LLLTerm} {ts ts' : List LLLTerm} (h : LLLStepList ts ts'),
      Plist ts ts' h → Plist (t :: ts) (t :: ts') (.tail h)) :
    (∀ {t t'} (h : LLLStep t t'), P t t' h) ∧
    (∀ {ts ts'} (h : LLLStepList ts ts'), Plist ts ts' h) :=
  ⟨LLLStep.rec (motive_1 := P) (motive_2 := Plist) hbetaUnit hbetaLolli hbetaTensor hbetaOplusL
      hbetaOplusR hbetaForall hbetaWeaken0 hbetaWeaken1 hbetaContract0 hbetaContract1 hbetaLight0
      hbetaLight1 hbetaPara0 hbetaPara1 hbetaParaPara hcommLetUnitW hcommLetUnitC hcommAppW hcommAppC
      hcommLetPairW hcommLetPairC hcommCaseW hcommCaseC hcommTAppW hcommTAppC
      hcommWW hcommWC hcommCW hcommCC hletUnitL hletUnitR hlam happL happR hpairL hpairR hletPairL
      hletPairR hinl hinr hcaseEnv hcaseScrut hcaseL hcaseR htLam htApp hlightArg hlightBody
      hparaArgs hparaBody hweakS hweakB hcontS hcontB hhead htail,
   LLLStepList.rec (motive_1 := P) (motive_2 := Plist) hbetaUnit hbetaLolli hbetaTensor hbetaOplusL
      hbetaOplusR hbetaForall hbetaWeaken0 hbetaWeaken1 hbetaContract0 hbetaContract1 hbetaLight0
      hbetaLight1 hbetaPara0 hbetaPara1 hbetaParaPara hcommLetUnitW hcommLetUnitC hcommAppW hcommAppC
      hcommLetPairW hcommLetPairC hcommCaseW hcommCaseC hcommTAppW hcommTAppC
      hcommWW hcommWC hcommCW hcommCC hletUnitL hletUnitR hlam happL happR hpairL hpairR hletPairL
      hletPairR hinl hinr hcaseEnv hcaseScrut hcaseL hcaseR htLam htApp hlightArg hlightBody
      hparaArgs hparaBody hweakS hweakB hcontS hcontB hhead htail⟩

private theorem boxDepth_getElem_le_boxDepthList :
    ∀ {xs : List LLLTerm} {i : Nat} (hi : i < xs.length), boxDepth (xs[i]'hi) ≤ boxDepthList xs
  | _ :: _, 0, _ => by simp only [List.getElem_cons_zero, boxDepthList]; exact Nat.le_max_left _ _
  | _ :: xs, i + 1, hi =>
      Nat.le_trans (boxDepth_getElem_le_boxDepthList (xs := xs) (Nat.lt_of_succ_lt_succ hi))
        (by simp only [boxDepthList]; exact Nat.le_max_right _ _)

private theorem boxDepth_substTop_le (v b : LLLTerm) :
    boxDepth (substTop v b) ≤ max (boxDepth b) (boxDepth v) :=
  boxDepth_subst_le_all.1 b _ (boxDepth v) fun
    | 0, _ => Nat.le_refl _
    | _ + 1, _ => by simp [boxDepth]

private theorem boxDepth_substPair_le (v₀ v₁ u : LLLTerm) :
    boxDepth (substPair v₀ v₁ u) ≤ max (boxDepth u) (max (boxDepth v₀) (boxDepth v₁)) :=
  boxDepth_subst_le_all.1 u _ _ fun
    | 0, _ => Nat.le_max_left _ _
    | 1, _ => Nat.le_max_right _ _
    | _ + 2, _ => by simp [boxDepth]

private theorem boxDepth_substPrefix_le (vs : List LLLTerm) (u : LLLTerm) :
    boxDepth (substPrefix vs u) ≤ max (boxDepth u) (boxDepthList vs) :=
  boxDepth_subst_le_all.1 u _ _ fun x _ => by
    by_cases hx : x < vs.length
    · simp only [hx, ↓reduceDIte]
      exact boxDepth_getElem_le_boxDepthList hx
    · simp [hx, boxDepth]

private theorem boxDepth_substSplice_le (i m : Nat) (b₀ b : LLLTerm) :
    boxDepth (substSplice i m b₀ b) ≤ max (boxDepth b) (boxDepth b₀) :=
  boxDepth_subst_le_all.1 b _ _ fun x _ => by
    by_cases hx : x < i
    · simp [hx, boxDepth]
    · by_cases hxeq : x == i
      · simp [hx, hxeq, boxDepth_rename_all.1]
      · simp [hx, hxeq, boxDepth]

/-- Stratified Depth Preservation (`lllStep_preserves_depth`): no `LLLStep` increases `boxDepth`. -/
theorem lllStep_preserves_depth :
    (∀ {t t'}, LLLStep t t' → boxDepth t' ≤ boxDepth t) ∧
    (∀ {ts ts'}, LLLStepList ts ts' → boxDepthList ts' ≤ boxDepthList ts) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b; simp [boxDepth]
  · intro ty b a _; have h := boxDepth_substTop_le a b; simp only [boxDepth] at h ⊢; omega
  · intro a b u _ _; have h := boxDepth_substPair_le a b u; simp only [boxDepth] at h ⊢; omega
  · intro env ty v u₁ u₂ _ _ _
    have h := boxDepth_substPrefix_le (v :: env) u₁; simp only [boxDepth, boxDepthList] at h ⊢; omega
  · intro env ty v u₁ u₂ _ _ _
    have h := boxDepth_substPrefix_le (v :: env) u₂; simp only [boxDepth, boxDepthList] at h ⊢; omega
  · intro b ty; simp only [tySubstTermTop, boxDepth, boxDepth_tySubstTerm_all.1]; omega
  · intro b₀ u; simp only [boxDepth, boxDepthOpt]; omega
  · intro s b₀ u; simp only [boxDepth, boxDepthOpt]; omega
  · intro b₀ u _ _ _
    have h := boxDepth_substPair_le (.lightProm none b₀) (.lightProm none b₀) u
    simp only [boxDepth, boxDepthOpt] at h ⊢; omega
  · intro s b₀ u _ _ _ _
    have h := boxDepth_subst_le_all.1 u
      (fun | 0 => .lightProm (some (.var 0)) b₀ | 1 => .lightProm (some (.var 1)) b₀ | x + 2 => .var (x + 2))
      (boxDepth b₀ + 1) fun
      | 0, _ => by simp [boxDepth, boxDepthOpt]
      | 1, _ => by simp [boxDepth, boxDepthOpt]
      | _ + 2, _ => by simp [boxDepth]
    simp only [substContract1, boxDepth, boxDepthOpt] at h ⊢; omega
  · intro b₀ b _ _ _; have h := boxDepth_substTop_le b₀ b; simp only [boxDepth, boxDepthOpt] at h ⊢; omega
  · intro s b₀ b _ _ _ _; have h := boxDepth_substTop_le b₀ b; simp only [boxDepth, boxDepthOpt] at h ⊢; omega
  · intro vs₁ vs₂ b₀ b _ _
    have h := boxDepth_substSplice_le vs₁.length 0 b₀ b
    simp only [boxDepth, boxDepthList_append, boxDepthList, boxDepthOpt] at h ⊢; omega
  · intro vs₁ vs₂ s b₀ b _ _ _
    have h := boxDepth_substSplice_le vs₁.length 1 b₀ b
    simp only [boxDepth, boxDepthList_append, boxDepthList, boxDepthOpt] at h ⊢; omega
  · intro vs₁ vs₂ args b₀ b _ _ _
    have h := boxDepth_substSplice_le vs₁.length args.length b₀ b
    simp only [boxDepth, boxDepthList_append, boxDepthList] at h ⊢; omega
  · intro s a b; simp only [boxDepth]; omega
  · intro s a b; simp only [boxDepth, boxDepth_rename_all.1]; omega
  · intro s f a; simp only [boxDepth]; omega
  · intro s f a; simp only [boxDepth, boxDepth_rename_all.1]; omega
  · intro s p b; simp only [boxDepth]; omega
  · intro s p b; simp only [boxDepth, boxDepth_rename_all.1]; omega
  · intro env s scrut u₁ u₂; simp only [boxDepth]; omega
  · intro env s scrut u₁ u₂; simp only [boxDepth, boxDepth_rename_all.2.2]; omega
  · intro s f ty; simp only [boxDepth]; omega
  · intro s f ty; simp only [boxDepth]; omega
  · intro s s₁ u; simp only [boxDepth]; omega
  · intro s s₁ u; simp only [boxDepth, boxDepth_rename_all.1]; omega
  · intro s s₁ u; simp only [boxDepth]; omega
  · intro s s₁ u; simp only [boxDepth, boxDepth_rename_all.1]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth, boxDepthOpt]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepth]; omega
  · intro _ _ _ _ ih; simp only [boxDepthList]; omega
  · intro _ _ _ _ ih; simp only [boxDepthList]; omega

private theorem ctxTySubst_top_shift (ty : LLLTy) :
    ∀ Γ : LinCtx, ctxTySubst (fun | 0 => ty | n + 1 => .tvar n) (ctxTyRename Nat.succ Γ) = Γ
  | [] => rfl
  | none :: Γ => congrArg (none :: ·) (ctxTySubst_top_shift ty Γ)
  | some T :: Γ => by
      have hT : tySubst (fun | 0 => ty | n + 1 => .tvar n) (tyRename Nat.succ T) = T := by
        rw [tySubst_tyRename]; exact tySubst_id T
      show some (tySubst (fun | 0 => ty | n + 1 => .tvar n) (tyRename Nat.succ T)) ::
          ctxTySubst (fun | 0 => ty | n + 1 => .tvar n) (ctxTyRename Nat.succ Γ) = some T :: Γ
      rw [hT, ctxTySubst_top_shift]

private theorem list_map_eq_append_cons {α β : Type _} (f : α → β) :
    ∀ {xs : List α} {ys₁ ys₂ : List β} {y : β},
    xs.map f = ys₁ ++ y :: ys₂ →
    ∃ xs₁ x xs₂, xs = xs₁ ++ x :: xs₂ ∧ xs₁.map f = ys₁ ∧ f x = y ∧ xs₂.map f = ys₂
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs, [], _, _, h => by
      simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
      exact ⟨[], x, xs, rfl, rfl, h.1, h.2⟩
  | x :: xs, _ :: _, _, _, h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨xs₁, x', xs₂, rfl, h1, hfx, h2⟩ := list_map_eq_append_cons f h.2
      exact ⟨x :: xs₁, x', xs₂, rfl, by simp [h.1, h1], hfx, h2⟩

/-- Subject Reduction (`lllStep_preserves_typing`): every `LLLStep` preserves linear typing
`HasLLLType` and list typing `HasLLLTypeList`. -/
theorem lllStep_preserves_typing :
    (∀ {t t'}, LLLStep t t' → ∀ {Γ A}, HasLLLType Γ t A → HasLLLType Γ t' A) ∧
    (∀ {ts ts'}, LLLStepList ts ts' → ∀ {Γ As}, HasLLLTypeList Γ ts As → HasLLLTypeList Γ ts' As) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b Γ C ht
    cases ht with | unitE hsp _ hb => exact HasLLLType.weakenSplit_all.1 hb hsp.symm
  · intro ty b a _ Γ C ht
    cases ht with | lolliE hsp hfn ha => cases hfn with | lolliI hb => exact HasLLLType.substTop hsp.symm ha hb
  · intro a b u _ _ Γ C ht
    cases ht with | tensorE hsp hp hu => cases hp with
      | tensorI hsp_p ha hb => exact HasLLLType.substPair hsp_p hsp ha hb hu
  · intro env ty v u₁ u₂ _ _ _ Γ C ht
    cases ht with | oplusE hsp henv hs hu₁ _ => cases hs with
      | oplusIL hv => exact HasLLLType.substPrefix (.cons hsp hv henv) hu₁
  · intro env ty v u₁ u₂ _ _ _ Γ C ht
    cases ht with | oplusE hsp henv hs _ hu₂ => cases hs with
      | oplusIR hv => exact HasLLLType.substPrefix (.cons hsp hv henv) hu₂
  · intro b ty Γ C ht
    cases ht with | forallE hf => cases hf with
      | forallI hb =>
          simpa only [tySubstTermTop, tySubstTop, ctxTySubst_top_shift] using
            HasLLLType.tySubst_all.1 hb (fun | 0 => ty | n + 1 => .tvar n)
  · intro b₀ u Γ C ht
    cases ht with | weaken hsp _ hu => exact HasLLLType.weakenSplit_all.1 hu hsp.symm
  · intro s b₀ u Γ C ht
    cases ht with | weaken hsp hs hu => cases hs with | lightProm1 hs₀ _ => exact .weaken hsp hs₀ hu
  · intro b₀ u _ _ _ Γ C ht
    cases ht with | contract hsp hs hu => cases hs with
      | lightProm0 hb₀ =>
          exact HasLLLType.substPair (ctxSplit_none_right _) hsp (.lightProm0 hb₀) (.lightProm0 hb₀) hu
  · intro s b₀ u _ _ _ _ Γ C ht
    cases ht with | contract hsp hs hu => cases hs with
      | lightProm1 hs₀ hb₀ => exact .contract hsp hs₀ (HasLLLType.substContract1 hb₀ hu)
  · intro b₀ b _ _ _ Γ C ht
    cases ht with | lightProm1 hs hb => cases hs with
      | lightProm0 hb₀ => exact .lightProm0 (HasLLLType.substTop .nil hb₀ hb)
  · intro s b₀ b _ _ _ _ Γ C ht
    cases ht with | lightProm1 hs hb => cases hs with
      | lightProm1 hs₀ hb₀ =>
          exact .lightProm1 hs₀ (HasLLLType.substTop (ctxSplit_none_right [_]) hb₀ (hb.appendNone [none]))
  · intro vs₁ vs₂ b₀ b _ _ Γ _ ht
    cases ht with | @paraProm _ Bs C_out _ _ hargs hb =>
      obtain ⟨Γ₁, Γ₂₃, Xs₁, Zs, hEq₁, hsp₁, hvs₁, ha_vs₂⟩ :=
        HasLLLTypeList.append_inv (xs := vs₁) (ys := .lightProm none b₀ :: vs₂)
          (by simpa only [List.append_assoc, List.singleton_append] using hargs)
      cases ha_vs₂ with | cons hsp₂ ha hvs₂ =>
      obtain ⟨Bs₁, p, Bs₂, hBs, hXs₁, hp, hXs₂⟩ := list_map_eq_append_cons paraOuterTy hEq₁
      subst hBs; subst hXs₁; subst hXs₂
      cases ha with | lightProm0 hb₀ =>
      rcases p with ⟨_ | _, T⟩ <;> simp [paraOuterTy] at hp
      subst hp
      obtain ⟨Γ₁₂, hsp₁₂, hsp_top⟩ := hsp₂.assoc_right hsp₁.symm
      have hlen1 : Bs₁.length = vs₁.length := by
        simpa using (HasLLLTypeList.length_eq hvs₁).symm
      refine .paraProm (Bs := Bs₁ ++ Bs₂) ?_ ?_
      · simpa only [List.map_append] using HasLLLType.weakenSplit_all.2 (hvs₁.append hsp₁₂.symm hvs₂) hsp_top.symm
      · have hbs' : HasLLLType
            (Bs₁.map (fun q => some q.2) ++ [some T] ++ Bs₂.map (fun q => some q.2)) b C_out := by
          simpa only [List.map_append, List.map_cons, List.singleton_append, List.append_assoc] using hb
        have hres := HasLLLType.substSplice (Mid := []) hbs' hb₀
        simpa only [List.map_append, List.length_map, hlen1, List.length_nil, List.append_nil] using hres
  · intro vs₁ vs₂ s b₀ b _ _ _ Γ _ ht
    cases ht with | @paraProm _ Bs C_out _ _ hargs hb =>
      obtain ⟨Γ₁, Γ₂₃, Xs₁, Zs, hEq₁, hsp₁, hvs₁, ha_vs₂⟩ :=
        HasLLLTypeList.append_inv (xs := vs₁) (ys := .lightProm (some s) b₀ :: vs₂)
          (by simpa only [List.append_assoc, List.singleton_append] using hargs)
      cases ha_vs₂ with | cons hsp₂ ha hvs₂ =>
      obtain ⟨Bs₁, p, Bs₂, hBs, hXs₁, hp, hXs₂⟩ := list_map_eq_append_cons paraOuterTy hEq₁
      subst hBs; subst hXs₁; subst hXs₂
      cases ha with | @lightProm1 _ B D _ _ hs hb₀ =>
      rcases p with ⟨_ | _, T⟩ <;> simp [paraOuterTy] at hp
      subst hp
      have hlen1 : Bs₁.length = vs₁.length := by
        simpa using (HasLLLTypeList.length_eq hvs₁).symm
      refine .paraProm (Bs := Bs₁ ++ [(true, D)] ++ Bs₂) ?_ ?_
      · simpa only [List.map_append, List.map_cons, List.map_nil, List.nil_append,
            List.singleton_append, paraOuterTy, List.append_assoc] using
          HasLLLTypeList.append hsp₁ hvs₁ (.cons hsp₂ hs hvs₂)
      · have hbs' : HasLLLType
            (Bs₁.map (fun q => some q.2) ++ [some T] ++ Bs₂.map (fun q => some q.2)) b C_out := by
          simpa only [List.map_append, List.map_cons, List.singleton_append, List.append_assoc] using hb
        have hres := HasLLLType.substSplice (Mid := [some D]) hbs' hb₀
        simpa only [List.map_append, List.map_cons, List.map_nil, List.nil_append,
          List.singleton_append, List.length_map, hlen1, List.length_cons, List.length_nil,
          Nat.zero_add, List.append_assoc] using hres
  · intro vs₁ vs₂ innerArgs b₀ b _ _ _ Γ _ ht
    cases ht with | @paraProm _ Bs C_out _ _ hargs hb =>
      obtain ⟨Γ₁, Γ₂₃, Xs₁, Zs, hEq₁, hsp₁, hvs₁, ha_vs₂⟩ :=
        HasLLLTypeList.append_inv (xs := vs₁) (ys := .paraProm innerArgs b₀ :: vs₂)
          (by simpa only [List.append_assoc, List.singleton_append] using hargs)
      cases ha_vs₂ with | cons hsp₂ ha hvs₂ =>
      obtain ⟨Bs₁, p, Bs₂, hBs, hXs₁, hp, hXs₂⟩ := list_map_eq_append_cons paraOuterTy hEq₁
      subst hBs; subst hXs₁; subst hXs₂
      cases ha with | @paraProm _ Bs₀ B _ _ hinner hb₀ =>
      rcases p with ⟨_ | _, T⟩ <;> simp [paraOuterTy] at hp
      subst hp
      have hlen1 : Bs₁.length = vs₁.length := by
        simpa using (HasLLLTypeList.length_eq hvs₁).symm
      have hlen0 : Bs₀.length = innerArgs.length := by
        simpa using (HasLLLTypeList.length_eq hinner).symm
      refine .paraProm (Bs := Bs₁ ++ Bs₀ ++ Bs₂) ?_ ?_
      · simpa only [List.map_append, List.append_assoc] using
          HasLLLTypeList.append hsp₁ hvs₁ (HasLLLTypeList.append hsp₂ hinner hvs₂)
      · have hbs' : HasLLLType
            (Bs₁.map (fun q => some q.2) ++ [some T] ++ Bs₂.map (fun q => some q.2)) b C_out := by
          simpa only [List.map_append, List.map_cons, List.singleton_append, List.append_assoc] using hb
        have hres := HasLLLType.substSplice (Mid := Bs₀.map (fun q => some q.2)) hbs' hb₀
        simpa only [List.map_append, List.length_map, hlen1, hlen0, List.append_assoc] using hres
  · intro s a b Γ C ht
    cases ht with | unitE hsp hs hb => cases hs with | weaken hsp_s hs₀ ha =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .weaken hsp₂ hs₀ (.unitE hsp₁ ha hb)
  · intro s a b Γ C ht
    cases ht with | unitE hsp hs hb => cases hs with | contract hsp_s hs₀ ha =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .contract hsp₂ hs₀ (.unitE (.cons (.left _) (.cons (.left _) hsp₁)) ha (hb.padPrefix [_, _]))
  · intro s f a Γ C ht
    cases ht with | lolliE hsp hf ha => cases hf with | weaken hsp_s hs₀ hf₀ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .weaken hsp₂ hs₀ (.lolliE hsp₁ hf₀ ha)
  · intro s f a Γ C ht
    cases ht with | lolliE hsp hf ha => cases hf with | contract hsp_s hs₀ hf₀ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .contract hsp₂ hs₀ (.lolliE (.cons (.left _) (.cons (.left _) hsp₁)) hf₀ (ha.padPrefix [_, _]))
  · intro s p b Γ C ht
    cases ht with | tensorE hsp hp hb => cases hp with | weaken hsp_s hs₀ hp₀ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .weaken hsp₂ hs₀ (.tensorE hsp₁ hp₀ hb)
  · intro s p b Γ C ht
    cases ht with | tensorE hsp hp hb => cases hp with | contract hsp_s hs₀ hp₀ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .contract hsp₂ hs₀
        (.tensorE (.cons (.left _) (.cons (.left _) hsp₁)) hp₀ hb.insertTwoAfterTwo)
  · intro env s scrut u₁ u₂ Γ C ht
    cases ht with | oplusE hsp henv hs hu₁ hu₂ => cases hs with | weaken hsp_s hs₀ hsc =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .weaken hsp₂ hs₀ (.oplusE hsp₁ henv hsc hu₁ hu₂)
  · intro env s scrut u₁ u₂ Γ C ht
    cases ht with | oplusE hsp henv hs hu₁ hu₂ => cases hs with | contract hsp_s hs₀ hsc =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .contract hsp₂ hs₀
        (.oplusE (.cons (.left _) (.cons (.left _) hsp₁)) (henv.padPrefix [_, _]) hsc hu₁ hu₂)
  · intro s f ty Γ C ht
    cases ht with | forallE hf => cases hf with | weaken hsp_s hs₀ hf₀ =>
      exact .weaken hsp_s hs₀ (.forallE hf₀)
  · intro s f ty Γ C ht
    cases ht with | forallE hf => cases hf with | contract hsp_s hs₀ hf₀ =>
      exact .contract hsp_s hs₀ (.forallE hf₀)
  · intro s s₁ u Γ C ht
    cases ht with | weaken hsp hs hu => cases hs with | weaken hsp_s hs₀ hs₁ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .weaken hsp₂ hs₀ (.weaken hsp₁ hs₁ hu)
  · intro s s₁ u Γ C ht
    cases ht with | weaken hsp hs hu => cases hs with | contract hsp_s hs₀ hs₁ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .contract hsp₂ hs₀ (.weaken (.cons (.left _) (.cons (.left _) hsp₁)) hs₁ (hu.padPrefix [_, _]))
  · intro s s₁ u Γ C ht
    cases ht with | contract hsp hs hu => cases hs with | weaken hsp_s hs₀ hs₁ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .weaken hsp₂ hs₀ (.contract hsp₁ hs₁ hu)
  · intro s s₁ u Γ C ht
    cases ht with | contract hsp hs hu => cases hs with | contract hsp_s hs₀ hs₁ =>
      obtain ⟨Γ_mid, hsp₁, hsp₂⟩ := hsp_s.assoc_right hsp
      exact .contract hsp₂ hs₀
        (.contract (.cons (.left _) (.cons (.left _) hsp₁)) hs₁ hu.insertTwoAfterTwo)
  · intro _ _ _ _ ih Γ C ht; cases ht with | unitE hsp h1 h2 => exact .unitE hsp (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | unitE hsp h1 h2 => exact .unitE hsp h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | lolliI h1 => exact .lolliI (ih h1)
  · intro _ _ _ _ ih Γ C ht; cases ht with | lolliE hsp h1 h2 => exact .lolliE hsp (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | lolliE hsp h1 h2 => exact .lolliE hsp h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | tensorI hsp h1 h2 => exact .tensorI hsp (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | tensorI hsp h1 h2 => exact .tensorI hsp h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | tensorE hsp h1 h2 => exact .tensorE hsp (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | tensorE hsp h1 h2 => exact .tensorE hsp h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | oplusIL h1 => exact .oplusIL (ih h1)
  · intro _ _ _ _ ih Γ C ht; cases ht with | oplusIR h1 => exact .oplusIR (ih h1)
  · intro _ _ _ _ _ _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp (ih h1) h2 h3 h4
  · intro _ _ _ _ _ _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp h1 (ih h2) h3 h4
  · intro _ _ _ _ _ _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp h1 h2 (ih h3) h4
  · intro _ _ _ _ _ _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp h1 h2 h3 (ih h4)
  · intro _ _ _ ih Γ C ht; cases ht with | forallI h1 => exact .forallI (ih h1)
  · intro _ _ _ _ ih Γ C ht; cases ht with | forallE h1 => exact .forallE (ih h1)
  · intro _ _ _ _ ih Γ C ht; cases ht with | lightProm1 h1 h2 => exact .lightProm1 (ih h1) h2
  · intro arg? _ _ _ ih Γ C ht
    cases ht with
    | lightProm0 h1 => exact .lightProm0 (ih h1)
    | lightProm1 h1 h2 => exact .lightProm1 h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | paraProm h1 h2 => exact .paraProm (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | paraProm h1 h2 => exact .paraProm h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | weaken hsp h1 h2 => exact .weaken hsp (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | weaken hsp h1 h2 => exact .weaken hsp h1 (ih h2)
  · intro _ _ _ _ ih Γ C ht; cases ht with | contract hsp h1 h2 => exact .contract hsp (ih h1) h2
  · intro _ _ _ _ ih Γ C ht; cases ht with | contract hsp h1 h2 => exact .contract hsp h1 (ih h2)
  · intro _ _ _ _ ih Γ As hts; cases hts with | cons hsp h1 h2 => exact .cons hsp (ih h1) h2
  · intro _ _ _ _ ih Γ As hts; cases hts with | cons hsp h1 h2 => exact .cons hsp h1 (ih h2)

/-- Multi-step reduction `LLLSteps` preserves `HasLLLType`. -/
theorem lllSteps_preserves_typing {Γ : LinCtx} {t t' : LLLTerm} {n : Nat} {A : LLLTy}
    (hs : LLLSteps t n t') (ht : HasLLLType Γ t A) : HasLLLType Γ t' A := by
  induction hs with
  | refl => exact ht
  | step h _ ih => exact ih (lllStep_preserves_typing.1 h ht)

/-- Multi-step reduction `LLLSteps` preserves `boxDepth`. -/
theorem lllSteps_preserves_depth {t t' : LLLTerm} {n : Nat}
    (hs : LLLSteps t n t') : boxDepth t' ≤ boxDepth t := by
  induction hs with
  | refl => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_trans ih (lllStep_preserves_depth.1 h)

end PNP.LightLinearLogic

