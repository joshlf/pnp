/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

set_option autoImplicit false

/-!
# Abadi–Cardelli (1996) `ς`-Object Calculus: Syntax, Substitution, and Operational Semantics

This module formalizes the untyped core of the first-order object calculus (`Ob_{1<:}`)
from Martín Abadi and Luca Cardelli, *"A Theory of Objects"*, Monographs in Computer
Science, Springer (1996), `doi:10.1007/978-1-4419-8598-9` (Chapters 6–8).

## Main Definitions and Results

1. **Concrete de Bruijn `ς`-Calculus Syntax (`OTerm`):**
   - Variables (`var`), natural-number literals (`natLit`), arithmetic (`add`, `pred`, `mul`),
     zero-branching (`ifZero`), objects `obj (List (Label × OTerm))` whose method bodies bind
     `self` at de Bruijn index `0`, method invocation `invoke a l`, and functional method
     override `override a l b` whose replacement body `b` binds `self` at de Bruijn index `0`.
   - First-match method lookup (`lookupMethod`) and functional method update (`updateMethod`),
     with exact lookup-after-update laws (`lookupMethod_updateMethod_same`,
     `lookupMethod_updateMethod_ne`).
2. **Capture-Avoiding Renaming and Substitution Algebra:**
   - Autosubst-style parallel renaming (`ren`, `renMethods`, `liftRen`, `shift1`) and parallel
     substitution (`subst`, `substMethods`, `liftSubst`, `subst0`).
   - Complete `σ`-fusion laws: `ren_id`, `ren_comp`, `ren_ext`, `subst_var`, `subst_ext`,
     `ren_subst`, `subst_ren`, `subst_comp`, `subst0_shift1`, `ren_subst0`, `subst_subst0`.
   - Exact commutation of renaming and substitution with `lookupMethod` and `updateMethod`.
3. **Deterministic Small-Step Operational Semantics (`OStep`, `OStepStar`):**
   - Call-by-value / weak-head small-step semantics with self-passing invocation
     (`[l_i = ς(x_i) b_i].l_j ↦ b_j[self := obj]`) and functional method override
     (`[l_i = ς(x_i) b_i].l_j ⇐ ς(x) b ↦ [..., l_j = ς(x) b, ...]`), proved deterministic
     (`osStep_det`) and matched by a sound, complete computable stepper (`stepDet?`,
     `stepDet?_eq_some_iff`, `evalFuel`, `evalFuel_sound`).
   - Stuck states (`Stuck`) explicitly capturing message-not-understood (`invoke` / `override`
     on a missing label) and runtime type mismatches.
4. **Untyped `ς`-Calculus Fixpoints, Divergence, and `λ`-Encoding:**
   - Abadi–Cardelli's self-invoking diverging object `omegaObj = [l = ς(x) x.l]` and
     `omegaTerm = omegaObj.l`, proved to step to itself in one step (`omega_self_step`) and
     never reach a value (`omega_diverges`).
   - Self-referential fixpoint unfolding (`fixObj`, `fixTerm_unfold`) and the Abadi–Cardelli
     object encoding of `λ`-abstraction and application (`lamObj`, `appObj`, `appObj_step_beta`)
     without any built-in `fix` or `λ` primitive.

## Prior Art Credit

The `ς`-calculus was introduced by Martín Abadi and Luca Cardelli (TACS 1994; *A Theory of
Objects*, Springer 1996, `doi:10.1007/978-1-4419-8598-9`), with textbook treatments in
Benjamin C. Pierce (*Types and Programming Languages*). Prior interactive theorem-prover
mechanizations of `ς`-calculi include Ciaffaglione, Liquori, and Miculan (Coq), Nipkow
(Isabelle/HOL), and POPLmark-adjacent subtyping developments.
-/

namespace PNP.AC96ObjectCalculusCore

/-! ## Section 1: Labels and Concrete de Bruijn `ς`-Calculus Terms -/

/-- Method labels represented concretely as natural numbers. -/
abbrev Label := Nat

/-- Concrete de Bruijn terms of the Abadi–Cardelli `ς`-object calculus enriched with
natural-number arithmetic (`natLit`, `add`, `pred`, `mul`, `ifZero`).
Every method body inside `obj ms` and the replacement body `b` inside `override a l b`
binds the `self` parameter at de Bruijn index `0`. -/
inductive OTerm : Type
  | var (n : Nat) : OTerm
  | natLit (k : Nat) : OTerm
  | add (a b : OTerm) : OTerm
  | pred (a : OTerm) : OTerm
  | mul (a b : OTerm) : OTerm
  | ifZero (c t e : OTerm) : OTerm
  | obj (methods : List (Label × OTerm)) : OTerm
  | invoke (a : OTerm) (l : Label) : OTerm
  | override (a : OTerm) (l : Label) (b : OTerm) : OTerm
  deriving Repr

mutual
  /-- Structural Boolean equality for `OTerm`. -/
  def beqOTerm : OTerm → OTerm → Bool
    | .var m, .var n => m == n
    | .natLit m, .natLit n => m == n
    | .add a₁ b₁, .add a₂ b₂ => beqOTerm a₁ a₂ && beqOTerm b₁ b₂
    | .pred a₁, .pred a₂ => beqOTerm a₁ a₂
    | .mul a₁ b₁, .mul a₂ b₂ => beqOTerm a₁ a₂ && beqOTerm b₁ b₂
    | .ifZero c₁ t₁ e₁, .ifZero c₂ t₂ e₂ =>
        beqOTerm c₁ c₂ && beqOTerm t₁ t₂ && beqOTerm e₁ e₂
    | .obj ms₁, .obj ms₂ => beqMethods ms₁ ms₂
    | .invoke a₁ l₁, .invoke a₂ l₂ => beqOTerm a₁ a₂ && (l₁ == l₂)
    | .override a₁ l₁ b₁, .override a₂ l₂ b₂ =>
        beqOTerm a₁ a₂ && (l₁ == l₂) && beqOTerm b₁ b₂
    | _, _ => false

  /-- Structural Boolean equality for method lists `List (Label × OTerm)`. -/
  def beqMethods : List (Label × OTerm) → List (Label × OTerm) → Bool
    | [], [] => true
    | (l₁, b₁) :: ms₁, (l₂, b₂) :: ms₂ =>
        (l₁ == l₂) && beqOTerm b₁ b₂ && beqMethods ms₁ ms₂
    | _, _ => false
end

mutual
  /-- Soundness and completeness of `beqOTerm` with respect to propositional equality. -/
  theorem beqOTerm_iff : ∀ a b : OTerm, beqOTerm a b = true ↔ a = b
    | .var m, .var n => by simp [beqOTerm]
    | .natLit m, .natLit n => by simp [beqOTerm]
    | .add a₁ b₁, .add a₂ b₂ => by
        simp [beqOTerm, beqOTerm_iff a₁ a₂, beqOTerm_iff b₁ b₂]
    | .pred a₁, .pred a₂ => by simp [beqOTerm, beqOTerm_iff a₁ a₂]
    | .mul a₁ b₁, .mul a₂ b₂ => by
        simp [beqOTerm, beqOTerm_iff a₁ a₂, beqOTerm_iff b₁ b₂]
    | .ifZero c₁ t₁ e₁, .ifZero c₂ t₂ e₂ => by
        simp [beqOTerm, beqOTerm_iff c₁ c₂, beqOTerm_iff t₁ t₂, beqOTerm_iff e₁ e₂, and_assoc]
    | .obj ms₁, .obj ms₂ => by simp [beqOTerm, beqMethods_iff ms₁ ms₂]
    | .invoke a₁ l₁, .invoke a₂ l₂ => by simp [beqOTerm, beqOTerm_iff a₁ a₂]
    | .override a₁ l₁ b₁, .override a₂ l₂ b₂ => by
        simp [beqOTerm, beqOTerm_iff a₁ a₂, beqOTerm_iff b₁ b₂, and_assoc]
    | .var _, .natLit _ | .var _, .add _ _ | .var _, .pred _ | .var _, .mul _ _
    | .var _, .ifZero _ _ _ | .var _, .obj _ | .var _, .invoke _ _ | .var _, .override _ _ _
    | .natLit _, .var _ | .natLit _, .add _ _ | .natLit _, .pred _ | .natLit _, .mul _ _
    | .natLit _, .ifZero _ _ _ | .natLit _, .obj _ | .natLit _, .invoke _ _
    | .natLit _, .override _ _ _
    | .add _ _, .var _ | .add _ _, .natLit _ | .add _ _, .pred _ | .add _ _, .mul _ _
    | .add _ _, .ifZero _ _ _ | .add _ _, .obj _ | .add _ _, .invoke _ _
    | .add _ _, .override _ _ _
    | .pred _, .var _ | .pred _, .natLit _ | .pred _, .add _ _ | .pred _, .mul _ _
    | .pred _, .ifZero _ _ _ | .pred _, .obj _ | .pred _, .invoke _ _
    | .pred _, .override _ _ _
    | .mul _ _, .var _ | .mul _ _, .natLit _ | .mul _ _, .add _ _ | .mul _ _, .pred _
    | .mul _ _, .ifZero _ _ _ | .mul _ _, .obj _ | .mul _ _, .invoke _ _
    | .mul _ _, .override _ _ _
    | .ifZero _ _ _, .var _ | .ifZero _ _ _, .natLit _ | .ifZero _ _ _, .add _ _
    | .ifZero _ _ _, .pred _ | .ifZero _ _ _, .mul _ _ | .ifZero _ _ _, .obj _
    | .ifZero _ _ _, .invoke _ _ | .ifZero _ _ _, .override _ _ _
    | .obj _, .var _ | .obj _, .natLit _ | .obj _, .add _ _ | .obj _, .pred _
    | .obj _, .mul _ _ | .obj _, .ifZero _ _ _ | .obj _, .invoke _ _ | .obj _, .override _ _ _
    | .invoke _ _, .var _ | .invoke _ _, .natLit _ | .invoke _ _, .add _ _
    | .invoke _ _, .pred _ | .invoke _ _, .mul _ _ | .invoke _ _, .ifZero _ _ _
    | .invoke _ _, .obj _ | .invoke _ _, .override _ _ _
    | .override _ _ _, .var _ | .override _ _ _, .natLit _ | .override _ _ _, .add _ _
    | .override _ _ _, .pred _ | .override _ _ _, .mul _ _ | .override _ _ _, .ifZero _ _ _
    | .override _ _ _, .obj _ | .override _ _ _, .invoke _ _ => by
        simp [beqOTerm]

  /-- Soundness and completeness of `beqMethods` with respect to propositional equality. -/
  theorem beqMethods_iff : ∀ ms₁ ms₂ : List (Label × OTerm),
      beqMethods ms₁ ms₂ = true ↔ ms₁ = ms₂
    | [], [] => by simp [beqMethods]
    | [], _ :: _ => by simp [beqMethods]
    | _ :: _, [] => by simp [beqMethods]
    | (l₁, b₁) :: ms₁, (l₂, b₂) :: ms₂ => by
        simp [beqMethods, beqOTerm_iff b₁ b₂, beqMethods_iff ms₁ ms₂]
end

/-- Decidable propositional equality for `OTerm`. -/
instance instDecidableEqOTerm : DecidableEq OTerm := fun a b =>
  if h : beqOTerm a b = true then
    isTrue ((beqOTerm_iff a b).mp h)
  else
    isFalse (fun heq => h ((beqOTerm_iff a b).mpr heq))

/-! ## Section 2: Method Lookup and Functional Override -/

/-- First-match lookup of method label `l` in a method list. -/
def lookupMethod : List (Label × OTerm) → Label → Option OTerm
  | [], _ => none
  | (l', b) :: ms, l => if l' = l then some b else lookupMethod ms l

/-- Functional override replacing the first entry with label `l` by `(l, bNew)`.
Leaves the list unchanged if `l` does not appear. -/
def updateMethod : List (Label × OTerm) → Label → OTerm → List (Label × OTerm)
  | [], _, _ => []
  | (l', b) :: ms, l, bNew =>
      if l' = l then (l', bNew) :: ms else (l', b) :: updateMethod ms l bNew

/-- Updating an existing label `l` makes subsequent lookup of `l` return `some bNew`. -/
theorem lookupMethod_updateMethod_same (ms : List (Label × OTerm)) (l : Label)
    (bOld bNew : OTerm) (h : lookupMethod ms l = some bOld) :
    lookupMethod (updateMethod ms l bNew) l = some bNew := by
  induction ms with
  | nil => simp [lookupMethod] at h
  | cons hd tl ih =>
      rcases hd with ⟨l', b⟩
      by_cases hl : l' = l
      · simp [updateMethod, lookupMethod, hl]
      · simp only [lookupMethod, hl, ↓reduceIte] at h
        simp [updateMethod, lookupMethod, hl, ih h]

/-- Updating label `l` does not affect lookup of any distinct label `l' ≠ l`. -/
theorem lookupMethod_updateMethod_ne (ms : List (Label × OTerm)) (l l' : Label)
    (bNew : OTerm) (hne : l' ≠ l) :
    lookupMethod (updateMethod ms l bNew) l' = lookupMethod ms l' := by
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      by_cases hkl : k = l
      · subst hkl
        have hkl' : k ≠ l' := Ne.symm hne
        simp [updateMethod, lookupMethod, hkl']
      · by_cases hkl' : k = l'
        · subst hkl'
          simp [updateMethod, lookupMethod, hne]
        · simp [updateMethod, lookupMethod, hkl, hkl', ih]

/-- Updating preserves whether a label is present in the method list. -/
theorem lookupMethod_updateMethod_isSome (ms : List (Label × OTerm)) (l l' : Label)
    (bNew : OTerm) :
    (lookupMethod (updateMethod ms l bNew) l').isSome = (lookupMethod ms l').isSome := by
  by_cases h : l' = l
  · subst h
    cases hlook : lookupMethod ms l' with
    | none =>
        have hnone : lookupMethod (updateMethod ms l' bNew) l' = none := by
          induction ms with
          | nil => rfl
          | cons hd tl ih =>
              rcases hd with ⟨k, b⟩
              by_cases hk : k = l'
              · simp [lookupMethod, hk] at hlook
              · simp only [lookupMethod, hk, ↓reduceIte] at hlook
                simp [updateMethod, lookupMethod, hk, ih hlook]
        simp [hnone]
    | some bOld =>
        rw [lookupMethod_updateMethod_same ms l' bOld bNew hlook]
        rfl
  · rw [lookupMethod_updateMethod_ne ms l l' bNew h]

/-- If `lookupMethod ms l = some b`, then `(l, b)` is a member of `ms`. -/
theorem mem_of_lookupMethod {ms : List (Label × OTerm)} {l : Label} {b : OTerm}
    (h : lookupMethod ms l = some b) : (l, b) ∈ ms := by
  induction ms with
  | nil => simp [lookupMethod] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, b'⟩
      by_cases hk : k = l
      · subst hk
        simp only [lookupMethod, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.Mem.head _
      · simp only [lookupMethod, hk, ↓reduceIte] at h
        exact List.Mem.tail _ (ih h)

/-- If `(l, b) ∈ ms`, then `lookupMethod ms l` returns `some b'` for some method body `b'`. -/
theorem lookupMethod_isSome_of_mem {ms : List (Label × OTerm)} {l : Label} {b : OTerm}
    (h : (l, b) ∈ ms) : (lookupMethod ms l).isSome = true := by
  induction ms with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨k, b'⟩
      by_cases hk : k = l
      · simp [lookupMethod, hk]
      · simp only [lookupMethod, hk, ↓reduceIte]
        cases h with
        | head => exact False.elim (hk rfl)
        | tail _ htl => exact ih htl

/-- Every entry in `updateMethod ms l bNew` is either the replacement `(l, bNew)` or an
existing entry of `ms`. -/
theorem mem_updateMethod {ms : List (Label × OTerm)} {l k : Label} {bNew b : OTerm}
    (h : (k, b) ∈ updateMethod ms l bNew) : (k = l ∧ b = bNew) ∨ (k, b) ∈ ms := by
  induction ms with
  | nil => simp [updateMethod] at h
  | cons hd tl ih =>
      rcases hd with ⟨l', b'⟩
      by_cases hl : l' = l
      · subst hl
        simp only [updateMethod, ↓reduceIte] at h
        cases h with
        | head => exact Or.inl ⟨rfl, rfl⟩
        | tail _ htl => exact Or.inr (List.Mem.tail _ htl)
      · simp only [updateMethod, hl, ↓reduceIte] at h
        cases h with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ htl =>
            rcases ih htl with hnew | hold
            · exact Or.inl hnew
            · exact Or.inr (List.Mem.tail _ hold)

/-! ## Section 3: Capture-Avoiding Renaming and Substitution Algebra -/

/-- Lift a variable renaming `ρ : Nat → Nat` across a single `ς(self)` binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id : ∀ n, liftRen id n = id n
  | 0 => rfl
  | _ + 1 => rfl

/-- Lifting commutes with renaming composition. -/
theorem liftRen_comp (ρ₂ ρ₁ : Nat → Nat) :
    ∀ n, liftRen ρ₂ (liftRen ρ₁ n) = liftRen (ρ₂ ∘ ρ₁) n
  | 0 => rfl
  | _ + 1 => rfl

/-- Lifting preserves pointwise equality of renamings. -/
theorem liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, liftRen ρ₁ n = liftRen ρ₂ n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (h n)

mutual
  /-- Parallel capture-avoiding renaming of free de Bruijn variables in an `OTerm`. -/
  def ren (ρ : Nat → Nat) : OTerm → OTerm
    | .var n => .var (ρ n)
    | .natLit k => .natLit k
    | .add a b => .add (ren ρ a) (ren ρ b)
    | .pred a => .pred (ren ρ a)
    | .mul a b => .mul (ren ρ a) (ren ρ b)
    | .ifZero c t e => .ifZero (ren ρ c) (ren ρ t) (ren ρ e)
    | .obj ms => .obj (renMethods (liftRen ρ) ms)
    | .invoke a l => .invoke (ren ρ a) l
    | .override a l b => .override (ren ρ a) l (ren (liftRen ρ) b)

  /-- Parallel renaming applied to every method body in a method list. -/
  def renMethods (ρ : Nat → Nat) : List (Label × OTerm) → List (Label × OTerm)
    | [] => []
    | (l, b) :: ms => (l, ren ρ b) :: renMethods ρ ms
end

/-- Shift all free de Bruijn indices upward by `1` (weakening by one binder). -/
def shift1 (t : OTerm) : OTerm := ren Nat.succ t

/-- Lift a parallel substitution `σ : Nat → OTerm` across a single `ς(self)` binder. -/
def liftSubst (σ : Nat → OTerm) : Nat → OTerm
  | 0 => .var 0
  | n + 1 => ren Nat.succ (σ n)

/-- Substitution map sending de Bruijn index `0` (`self`) to `u` and decrementing all other
variables by `1`. -/
def subst0Map (u : OTerm) : Nat → OTerm
  | 0 => u
  | n + 1 => .var n

mutual
  /-- Parallel capture-avoiding substitution on `OTerm`. -/
  def subst (σ : Nat → OTerm) : OTerm → OTerm
    | .var n => σ n
    | .natLit k => .natLit k
    | .add a b => .add (subst σ a) (subst σ b)
    | .pred a => .pred (subst σ a)
    | .mul a b => .mul (subst σ a) (subst σ b)
    | .ifZero c t e => .ifZero (subst σ c) (subst σ t) (subst σ e)
    | .obj ms => .obj (substMethods (liftSubst σ) ms)
    | .invoke a l => .invoke (subst σ a) l
    | .override a l b => .override (subst σ a) l (subst (liftSubst σ) b)

  /-- Parallel substitution applied to every method body in a method list. -/
  def substMethods (σ : Nat → OTerm) : List (Label × OTerm) → List (Label × OTerm)
    | [] => []
    | (l, b) :: ms => (l, subst σ b) :: substMethods σ ms
end

/-- Substitute term `u` for de Bruijn index `0` (`self`) inside `t`. -/
def subst0 (u : OTerm) (t : OTerm) : OTerm := subst (subst0Map u) t

/-! ### Renaming and Substitution `σ`-Fusion Laws -/

private theorem congrArg₂ {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  subst ha; subst hb; rfl

private theorem congrArg₃ {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

mutual
  /-- Extensionality of renaming on terms. -/
  theorem ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ t : OTerm, ren ρ₁ t = ren ρ₂ t
    | .var n => congrArg OTerm.var (h n)
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (ren_ext h a) (ren_ext h b)
    | .pred a => congrArg OTerm.pred (ren_ext h a)
    | .mul a b => congrArg₂ OTerm.mul (ren_ext h a) (ren_ext h b)
    | .ifZero c t e =>
        congrArg₃ OTerm.ifZero (ren_ext h c) (ren_ext h t) (ren_ext h e)
    | .obj ms => congrArg OTerm.obj (renMethods_ext (liftRen_ext h) ms)
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (ren_ext h a)
    | .override a l b =>
        congrArg₂ (fun x y => OTerm.override x l y)
          (ren_ext h a) (ren_ext (liftRen_ext h) b)

  /-- Extensionality of renaming on method lists. -/
  theorem renMethods_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ ms : List (Label × OTerm), renMethods ρ₁ ms = renMethods ρ₂ ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons
          (congrArg (Prod.mk l) (ren_ext h b))
          (renMethods_ext h ms)
end

mutual
  /-- Identity renaming is the identity on terms. -/
  theorem ren_id : ∀ t : OTerm, ren id t = t
    | .var _ => rfl
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (ren_id a) (ren_id b)
    | .pred a => congrArg OTerm.pred (ren_id a)
    | .mul a b => congrArg₂ OTerm.mul (ren_id a) (ren_id b)
    | .ifZero c t e => congrArg₃ OTerm.ifZero (ren_id c) (ren_id t) (ren_id e)
    | .obj ms => by
        simp only [ren]
        rw [renMethods_ext liftRen_id ms, renMethods_id ms]
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (ren_id a)
    | .override a l b => by
        simp only [ren]
        rw [ren_id a, ren_ext liftRen_id b, ren_id b]

  /-- Identity renaming is the identity on method lists. -/
  theorem renMethods_id : ∀ ms : List (Label × OTerm), renMethods id ms = ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons (congrArg (Prod.mk l) (ren_id b)) (renMethods_id ms)
end

mutual
  /-- Composition law for renaming on terms. -/
  theorem ren_comp (ρ₂ ρ₁ : Nat → Nat) :
      ∀ t : OTerm, ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t
    | .var _ => rfl
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (ren_comp ρ₂ ρ₁ a) (ren_comp ρ₂ ρ₁ b)
    | .pred a => congrArg OTerm.pred (ren_comp ρ₂ ρ₁ a)
    | .mul a b => congrArg₂ OTerm.mul (ren_comp ρ₂ ρ₁ a) (ren_comp ρ₂ ρ₁ b)
    | .ifZero c t e =>
        congrArg₃ OTerm.ifZero (ren_comp ρ₂ ρ₁ c) (ren_comp ρ₂ ρ₁ t) (ren_comp ρ₂ ρ₁ e)
    | .obj ms => by
        simp only [ren]
        rw [renMethods_comp (liftRen ρ₂) (liftRen ρ₁) ms]
        exact congrArg OTerm.obj (renMethods_ext (liftRen_comp ρ₂ ρ₁) ms)
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (ren_comp ρ₂ ρ₁ a)
    | .override a l b => by
        simp only [ren]
        rw [ren_comp ρ₂ ρ₁ a, ren_comp (liftRen ρ₂) (liftRen ρ₁) b]
        exact congrArg (OTerm.override _ l) (ren_ext (liftRen_comp ρ₂ ρ₁) b)

  /-- Composition law for renaming on method lists. -/
  theorem renMethods_comp (ρ₂ ρ₁ : Nat → Nat) :
      ∀ ms : List (Label × OTerm),
        renMethods ρ₂ (renMethods ρ₁ ms) = renMethods (ρ₂ ∘ ρ₁) ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons
          (congrArg (Prod.mk l) (ren_comp ρ₂ ρ₁ b))
          (renMethods_comp ρ₂ ρ₁ ms)
end

/-- Lifting preserves pointwise equality of substitutions. -/
theorem liftSubst_ext {σ₁ σ₂ : Nat → OTerm} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ n, liftSubst σ₁ n = liftSubst σ₂ n
  | 0 => rfl
  | n + 1 => congrArg (ren Nat.succ) (h n)

/-- Lifting the identity variable substitution yields the identity substitution. -/
theorem liftSubst_var : ∀ n, liftSubst OTerm.var n = OTerm.var n
  | 0 => rfl
  | _ + 1 => rfl

mutual
  /-- Extensionality of parallel substitution on terms. -/
  theorem subst_ext {σ₁ σ₂ : Nat → OTerm} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ t : OTerm, subst σ₁ t = subst σ₂ t
    | .var n => h n
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (subst_ext h a) (subst_ext h b)
    | .pred a => congrArg OTerm.pred (subst_ext h a)
    | .mul a b => congrArg₂ OTerm.mul (subst_ext h a) (subst_ext h b)
    | .ifZero c t e =>
        congrArg₃ OTerm.ifZero (subst_ext h c) (subst_ext h t) (subst_ext h e)
    | .obj ms => congrArg OTerm.obj (substMethods_ext (liftSubst_ext h) ms)
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (subst_ext h a)
    | .override a l b =>
        congrArg₂ (fun x y => OTerm.override x l y)
          (subst_ext h a) (subst_ext (liftSubst_ext h) b)

  /-- Extensionality of parallel substitution on method lists. -/
  theorem substMethods_ext {σ₁ σ₂ : Nat → OTerm} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ ms : List (Label × OTerm), substMethods σ₁ ms = substMethods σ₂ ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons
          (congrArg (Prod.mk l) (subst_ext h b))
          (substMethods_ext h ms)
end

mutual
  /-- Substituting `OTerm.var` is the identity on terms. -/
  theorem subst_var : ∀ t : OTerm, subst OTerm.var t = t
    | .var _ => rfl
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (subst_var a) (subst_var b)
    | .pred a => congrArg OTerm.pred (subst_var a)
    | .mul a b => congrArg₂ OTerm.mul (subst_var a) (subst_var b)
    | .ifZero c t e => congrArg₃ OTerm.ifZero (subst_var c) (subst_var t) (subst_var e)
    | .obj ms => by
        simp only [subst]
        rw [substMethods_ext liftSubst_var ms, substMethods_var ms]
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (subst_var a)
    | .override a l b => by
        simp only [subst]
        rw [subst_var a, subst_ext liftSubst_var b, subst_var b]

  /-- Substituting `OTerm.var` is the identity on method lists. -/
  theorem substMethods_var : ∀ ms : List (Label × OTerm), substMethods OTerm.var ms = ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons (congrArg (Prod.mk l) (subst_var b)) (substMethods_var ms)
end

/-- Interaction of `liftSubst` and `liftRen`. -/
theorem liftSubst_comp_liftRen (σ : Nat → OTerm) (ρ : Nat → Nat) :
    ∀ n, liftSubst σ (liftRen ρ n) = liftSubst (fun k => σ (ρ k)) n
  | 0 => rfl
  | _ + 1 => rfl

/-- Interaction of `ren (liftRen ρ)` and `liftSubst σ`. -/
theorem ren_liftRen_liftSubst (ρ : Nat → Nat) (σ : Nat → OTerm) :
    ∀ n, ren (liftRen ρ) (liftSubst σ n) = liftSubst (fun k => ren ρ (σ k)) n
  | 0 => rfl
  | n + 1 => by
      simp only [liftSubst]
      rw [ren_comp, ren_comp]
      exact ren_ext (fun _ => rfl) (σ n)

mutual
  /-- Fusion of substitution followed by renaming (`subst σ (ren ρ t)`). -/
  theorem subst_ren (σ : Nat → OTerm) (ρ : Nat → Nat) :
      ∀ t : OTerm, subst σ (ren ρ t) = subst (fun n => σ (ρ n)) t
    | .var _ => rfl
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (subst_ren σ ρ a) (subst_ren σ ρ b)
    | .pred a => congrArg OTerm.pred (subst_ren σ ρ a)
    | .mul a b => congrArg₂ OTerm.mul (subst_ren σ ρ a) (subst_ren σ ρ b)
    | .ifZero c t e =>
        congrArg₃ OTerm.ifZero (subst_ren σ ρ c) (subst_ren σ ρ t) (subst_ren σ ρ e)
    | .obj ms => by
        simp only [ren, subst]
        rw [substMethods_ren (liftSubst σ) (liftRen ρ) ms]
        exact congrArg OTerm.obj (substMethods_ext (liftSubst_comp_liftRen σ ρ) ms)
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (subst_ren σ ρ a)
    | .override a l b => by
        simp only [ren, subst]
        rw [subst_ren σ ρ a, subst_ren (liftSubst σ) (liftRen ρ) b,
            subst_ext (liftSubst_comp_liftRen σ ρ) b]

  /-- Fusion of substitution after renaming on method lists. -/
  theorem substMethods_ren (σ : Nat → OTerm) (ρ : Nat → Nat) :
      ∀ ms : List (Label × OTerm),
        substMethods σ (renMethods ρ ms) = substMethods (fun n => σ (ρ n)) ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons
          (congrArg (Prod.mk l) (subst_ren σ ρ b))
          (substMethods_ren σ ρ ms)
end

mutual
  /-- Fusion of renaming after substitution (`ren ρ (subst σ t)`). -/
  theorem ren_subst (ρ : Nat → Nat) (σ : Nat → OTerm) :
      ∀ t : OTerm, ren ρ (subst σ t) = subst (fun n => ren ρ (σ n)) t
    | .var _ => rfl
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (ren_subst ρ σ a) (ren_subst ρ σ b)
    | .pred a => congrArg OTerm.pred (ren_subst ρ σ a)
    | .mul a b => congrArg₂ OTerm.mul (ren_subst ρ σ a) (ren_subst ρ σ b)
    | .ifZero c t e =>
        congrArg₃ OTerm.ifZero (ren_subst ρ σ c) (ren_subst ρ σ t) (ren_subst ρ σ e)
    | .obj ms => by
        simp only [ren, subst]
        rw [renMethods_subst (liftRen ρ) (liftSubst σ) ms]
        exact congrArg OTerm.obj (substMethods_ext (ren_liftRen_liftSubst ρ σ) ms)
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (ren_subst ρ σ a)
    | .override a l b => by
        simp only [ren, subst]
        rw [ren_subst ρ σ a, ren_subst (liftRen ρ) (liftSubst σ) b,
            subst_ext (ren_liftRen_liftSubst ρ σ) b]

  /-- Fusion of renaming after substitution on method lists. -/
  theorem renMethods_subst (ρ : Nat → Nat) (σ : Nat → OTerm) :
      ∀ ms : List (Label × OTerm),
        renMethods ρ (substMethods σ ms) = substMethods (fun n => ren ρ (σ n)) ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons
          (congrArg (Prod.mk l) (ren_subst ρ σ b))
          (renMethods_subst ρ σ ms)
end

/-- Composition law for lifted substitutions. -/
theorem subst_liftSubst_comp (σ₂ σ₁ : Nat → OTerm) :
    ∀ n, subst (liftSubst σ₂) (liftSubst σ₁ n) =
      liftSubst (fun k => subst σ₂ (σ₁ k)) n
  | 0 => rfl
  | n + 1 => by
      simp only [liftSubst]
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) (σ₁ n)

mutual
  /-- Full substitution composition law (`σ`-fusion on terms). -/
  theorem subst_comp (σ₂ σ₁ : Nat → OTerm) :
      ∀ t : OTerm, subst σ₂ (subst σ₁ t) = subst (fun n => subst σ₂ (σ₁ n)) t
    | .var _ => rfl
    | .natLit _ => rfl
    | .add a b => congrArg₂ OTerm.add (subst_comp σ₂ σ₁ a) (subst_comp σ₂ σ₁ b)
    | .pred a => congrArg OTerm.pred (subst_comp σ₂ σ₁ a)
    | .mul a b => congrArg₂ OTerm.mul (subst_comp σ₂ σ₁ a) (subst_comp σ₂ σ₁ b)
    | .ifZero c t e =>
        congrArg₃ OTerm.ifZero
          (subst_comp σ₂ σ₁ c) (subst_comp σ₂ σ₁ t) (subst_comp σ₂ σ₁ e)
    | .obj ms => by
        simp only [subst]
        rw [substMethods_comp (liftSubst σ₂) (liftSubst σ₁) ms]
        exact congrArg OTerm.obj (substMethods_ext (subst_liftSubst_comp σ₂ σ₁) ms)
    | .invoke a l => congrArg (fun x => OTerm.invoke x l) (subst_comp σ₂ σ₁ a)
    | .override a l b => by
        simp only [subst]
        rw [subst_comp σ₂ σ₁ a, subst_comp (liftSubst σ₂) (liftSubst σ₁) b,
            subst_ext (subst_liftSubst_comp σ₂ σ₁) b]

  /-- Full substitution composition law on method lists. -/
  theorem substMethods_comp (σ₂ σ₁ : Nat → OTerm) :
      ∀ ms : List (Label × OTerm),
        substMethods σ₂ (substMethods σ₁ ms) =
          substMethods (fun n => subst σ₂ (σ₁ n)) ms
    | [] => rfl
    | (l, b) :: ms =>
        congrArg₂ List.cons
          (congrArg (Prod.mk l) (subst_comp σ₂ σ₁ b))
          (substMethods_comp σ₂ σ₁ ms)
end

/-- Substituting into a shifted term cancels the shift (`(shift1 t)[0 := u] = t`). -/
theorem subst0_shift1 (u t : OTerm) : subst0 u (shift1 t) = t := by
  unfold subst0 shift1
  rw [subst_ren]
  exact subst_var t

/-- Commutation of renaming with `subst0`. -/
theorem ren_subst0 (ρ : Nat → Nat) (u t : OTerm) :
    ren ρ (subst0 u t) = subst0 (ren ρ u) (ren (liftRen ρ) t) := by
  unfold subst0
  rw [ren_subst, subst_ren]
  refine subst_ext ?_ t
  intro n
  cases n <;> rfl

/-- Commutation of parallel substitution with `subst0`. -/
theorem subst_subst0 (σ : Nat → OTerm) (u t : OTerm) :
    subst σ (subst0 u t) = subst0 (subst σ u) (subst (liftSubst σ) t) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  refine subst_ext ?_ t
  intro n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [subst0Map, liftSubst]
      rw [subst_ren]
      exact (subst_var (σ k)).symm

/-- Lookup commutes with `renMethods`. -/
theorem lookupMethod_renMethods (ρ : Nat → Nat) (ms : List (Label × OTerm)) (l : Label) :
    lookupMethod (renMethods ρ ms) l = (lookupMethod ms l).map (ren ρ) := by
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨l', b⟩
      by_cases hl : l' = l
      · simp [renMethods, lookupMethod, hl]
      · simp [renMethods, lookupMethod, hl, ih]

/-- Lookup commutes with `substMethods`. -/
theorem lookupMethod_substMethods (σ : Nat → OTerm) (ms : List (Label × OTerm)) (l : Label) :
    lookupMethod (substMethods σ ms) l = (lookupMethod ms l).map (subst σ) := by
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨l', b⟩
      by_cases hl : l' = l
      · simp [substMethods, lookupMethod, hl]
      · simp [substMethods, lookupMethod, hl, ih]

/-! ## Section 4: Values and Deterministic Small-Step Operational Semantics -/

/-- Computable value predicate: literals `natLit k` and objects `obj ms` are values.
Method bodies inside `obj ms` are suspended under `ς(self)` until invoked. -/
def isVal : OTerm → Bool
  | .natLit _ => true
  | .obj _ => true
  | _ => false

/-- Propositional value predicate `IsVal v`. -/
def IsVal (v : OTerm) : Prop := isVal v = true

/-- `natLit k` is always a value. -/
theorem isVal_natLit (k : Nat) : IsVal (.natLit k) := rfl

/-- `obj ms` is always a value. -/
theorem isVal_obj (ms : List (Label × OTerm)) : IsVal (.obj ms) := rfl

/-- Deterministic call-by-value / weak-head small-step operational semantics for `OTerm`.
- `invokeBeta` passes the receiver object itself as `self` (`[l_i = ς(x_i) b_i].l_j ↦ b_j[self := obj]`).
- `overrideBeta` functionally replaces an existing method body without mutating prior copies;
  attempting to invoke or override a missing label gets stuck (message-not-understood). -/
inductive OStep : OTerm → OTerm → Prop
  | addL {a a' b : OTerm} : OStep a a' → OStep (.add a b) (.add a' b)
  | addR {v b b' : OTerm} : IsVal v → OStep b b' → OStep (.add v b) (.add v b')
  | addBeta (m n : Nat) : OStep (.add (.natLit m) (.natLit n)) (.natLit (m + n))
  | predArg {a a' : OTerm} : OStep a a' → OStep (.pred a) (.pred a')
  | predBeta (n : Nat) : OStep (.pred (.natLit n)) (.natLit (n - 1))
  | mulL {a a' b : OTerm} : OStep a a' → OStep (.mul a b) (.mul a' b)
  | mulR {v b b' : OTerm} : IsVal v → OStep b b' → OStep (.mul v b) (.mul v b')
  | mulBeta (m n : Nat) : OStep (.mul (.natLit m) (.natLit n)) (.natLit (m * n))
  | ifZeroCond {c c' t e : OTerm} :
      OStep c c' → OStep (.ifZero c t e) (.ifZero c' t e)
  | ifZeroZ (t e : OTerm) : OStep (.ifZero (.natLit 0) t e) t
  | ifZeroS (n : Nat) (t e : OTerm) : OStep (.ifZero (.natLit (n + 1)) t e) e
  | invokeArg {a a' : OTerm} {l : Label} :
      OStep a a' → OStep (.invoke a l) (.invoke a' l)
  | invokeBeta {ms : List (Label × OTerm)} {l : Label} {b : OTerm} :
      lookupMethod ms l = some b →
      OStep (.invoke (.obj ms) l) (subst0 (.obj ms) b)
  | overrideArg {a a' b : OTerm} {l : Label} :
      OStep a a' → OStep (.override a l b) (.override a' l b)
  | overrideBeta {ms : List (Label × OTerm)} {l : Label} {b : OTerm} :
      (lookupMethod ms l).isSome = true →
      OStep (.override (.obj ms) l b) (.obj (updateMethod ms l b))

/-- Reflexive-transitive closure of `OStep`. -/
inductive OStepStar : OTerm → OTerm → Prop
  | refl (t : OTerm) : OStepStar t t
  | step {a b c : OTerm} : OStep a b → OStepStar b c → OStepStar a c

/-- Single step embeds into `OStepStar`. -/
theorem OStepStar.single {a b : OTerm} (h : OStep a b) : OStepStar a b :=
  .step h (.refl b)

/-- Transitivity of `OStepStar`. -/
theorem OStepStar.trans {a b c : OTerm} (h₁ : OStepStar a b) (h₂ : OStepStar b c) :
    OStepStar a c := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Values never take a small step. -/
theorem val_no_step {v t : OTerm} (hv : IsVal v) (hs : OStep v t) : False := by
  cases hs <;> simp [IsVal, isVal] at hv

/-- Determinism of the `ς`-calculus small-step operational semantics. -/
theorem osStep_det {a b c : OTerm} (h₁ : OStep a b) (h₂ : OStep a c) : b = c := by
  induction h₁ generalizing c with
  | addL hstep ih =>
      cases h₂ with
      | addL hstep' => exact congrArg (fun x => OTerm.add x _) (ih hstep')
      | addR hv _ => exact False.elim (val_no_step hv hstep)
      | addBeta _ _ => exact False.elim (val_no_step (isVal_natLit _) hstep)
  | addR hv hstep ih =>
      cases h₂ with
      | addL hstep' => exact False.elim (val_no_step hv hstep')
      | addR _ hstep' => exact congrArg (OTerm.add _) (ih hstep')
      | addBeta _ _ => exact False.elim (val_no_step (isVal_natLit _) hstep)
  | addBeta m n =>
      cases h₂ with
      | addL hstep => exact False.elim (val_no_step (isVal_natLit m) hstep)
      | addR _ hstep => exact False.elim (val_no_step (isVal_natLit n) hstep)
      | addBeta _ _ => rfl
  | predArg hstep ih =>
      cases h₂ with
      | predArg hstep' => exact congrArg OTerm.pred (ih hstep')
      | predBeta _ => exact False.elim (val_no_step (isVal_natLit _) hstep)
  | predBeta n =>
      cases h₂ with
      | predArg hstep => exact False.elim (val_no_step (isVal_natLit n) hstep)
      | predBeta _ => rfl
  | mulL hstep ih =>
      cases h₂ with
      | mulL hstep' => exact congrArg (fun x => OTerm.mul x _) (ih hstep')
      | mulR hv _ => exact False.elim (val_no_step hv hstep)
      | mulBeta _ _ => exact False.elim (val_no_step (isVal_natLit _) hstep)
  | mulR hv hstep ih =>
      cases h₂ with
      | mulL hstep' => exact False.elim (val_no_step hv hstep')
      | mulR _ hstep' => exact congrArg (OTerm.mul _) (ih hstep')
      | mulBeta _ _ => exact False.elim (val_no_step (isVal_natLit _) hstep)
  | mulBeta m n =>
      cases h₂ with
      | mulL hstep => exact False.elim (val_no_step (isVal_natLit m) hstep)
      | mulR _ hstep => exact False.elim (val_no_step (isVal_natLit n) hstep)
      | mulBeta _ _ => rfl
  | ifZeroCond hstep ih =>
      cases h₂ with
      | ifZeroCond hstep' => exact congrArg (fun x => OTerm.ifZero x _ _) (ih hstep')
      | ifZeroZ _ _ => exact False.elim (val_no_step (isVal_natLit 0) hstep)
      | ifZeroS n _ _ => exact False.elim (val_no_step (isVal_natLit (n + 1)) hstep)
  | ifZeroZ _ _ =>
      cases h₂ with
      | ifZeroCond hstep => exact False.elim (val_no_step (isVal_natLit 0) hstep)
      | ifZeroZ _ _ => rfl
  | ifZeroS n _ _ =>
      cases h₂ with
      | ifZeroCond hstep => exact False.elim (val_no_step (isVal_natLit (n + 1)) hstep)
      | ifZeroS _ _ _ => rfl
  | invokeArg hstep ih =>
      cases h₂ with
      | invokeArg hstep' => exact congrArg (fun x => OTerm.invoke x _) (ih hstep')
      | invokeBeta _ => exact False.elim (val_no_step (isVal_obj _) hstep)
  | invokeBeta hlook =>
      cases h₂ with
      | invokeArg hstep => exact False.elim (val_no_step (isVal_obj _) hstep)
      | invokeBeta hlook' =>
          rw [hlook] at hlook'
          cases hlook'
          rfl
  | overrideArg hstep ih =>
      cases h₂ with
      | overrideArg hstep' => exact congrArg (fun x => OTerm.override x _ _) (ih hstep')
      | overrideBeta _ => exact False.elim (val_no_step (isVal_obj _) hstep)
  | overrideBeta _ =>
      cases h₂ with
      | overrideArg hstep => exact False.elim (val_no_step (isVal_obj _) hstep)
      | overrideBeta _ => rfl

/-- A term is stuck if it is not a value yet cannot take any operational step
(for example, invoking or overriding a nonexistent label, or adding an object to a number). -/
def Stuck (t : OTerm) : Prop := ¬ IsVal t ∧ ∀ t', ¬ OStep t t'

/-- Invoking a label absent from an object is a concrete message-not-understood stuck state. -/
theorem stuck_invoke_missing (ms : List (Label × OTerm)) (l : Label)
    (hmiss : lookupMethod ms l = none) : Stuck (.invoke (.obj ms) l) := by
  refine ⟨by simp [IsVal, isVal], fun t' hs => ?_⟩
  cases hs with
  | invokeArg h => exact val_no_step (isVal_obj ms) h
  | invokeBeta hlook => rw [hmiss] at hlook; cases hlook

/-- Overriding a label absent from an object is a concrete stuck state. -/
theorem stuck_override_missing (ms : List (Label × OTerm)) (l : Label) (b : OTerm)
    (hmiss : lookupMethod ms l = none) : Stuck (.override (.obj ms) l b) := by
  refine ⟨by simp [IsVal, isVal], fun t' hs => ?_⟩
  cases hs with
  | overrideArg h => exact val_no_step (isVal_obj ms) h
  | overrideBeta hsome => simp [hmiss] at hsome

/-! ## Section 5: Computable Deterministic Stepper and Fuel Evaluator -/

/-- Executable one-step reducer matching `OStep` exactly. -/
def stepDet? : OTerm → Option OTerm
  | .var _ => none
  | .natLit _ => none
  | .obj _ => none
  | .add a b =>
      match stepDet? a with
      | some a' => some (.add a' b)
      | none =>
          if isVal a then
            match stepDet? b with
            | some b' => some (.add a b')
            | none =>
                match a, b with
                | .natLit m, .natLit n => some (.natLit (m + n))
                | _, _ => none
          else none
  | .pred a =>
      match stepDet? a with
      | some a' => some (.pred a')
      | none =>
          match a with
          | .natLit n => some (.natLit (n - 1))
          | _ => none
  | .mul a b =>
      match stepDet? a with
      | some a' => some (.mul a' b)
      | none =>
          if isVal a then
            match stepDet? b with
            | some b' => some (.mul a b')
            | none =>
                match a, b with
                | .natLit m, .natLit n => some (.natLit (m * n))
                | _, _ => none
          else none
  | .ifZero c t e =>
      match stepDet? c with
      | some c' => some (.ifZero c' t e)
      | none =>
          match c with
          | .natLit 0 => some t
          | .natLit (_ + 1) => some e
          | _ => none
  | .invoke a l =>
      match stepDet? a with
      | some a' => some (.invoke a' l)
      | none =>
          match a with
          | .obj ms => (lookupMethod ms l).map (subst0 (.obj ms))
          | _ => none
  | .override a l b =>
      match stepDet? a with
      | some a' => some (.override a' l b)
      | none =>
          match a with
          | .obj ms =>
              if (lookupMethod ms l).isSome then
                some (.obj (updateMethod ms l b))
              else none
          | _ => none

/-- Soundness of `stepDet?`: every `some t'` is a valid `OStep`. -/
theorem stepDet?_sound : ∀ {t t' : OTerm}, stepDet? t = some t' → OStep t t'
  | .var _, _, h => by simp [stepDet?] at h
  | .natLit _, _, h => by simp [stepDet?] at h
  | .obj _, _, h => by simp [stepDet?] at h
  | .add a b, t', h => by
      simp only [stepDet?] at h
      cases ha : stepDet? a with
      | some a' =>
          rw [ha] at h
          cases h
          exact .addL (stepDet?_sound ha)
      | none =>
          rw [ha] at h
          by_cases hva : isVal a = true
          · rw [hva] at h
            simp only [↓reduceIte] at h
            cases hb : stepDet? b with
            | some b' =>
                rw [hb] at h
                cases h
                exact .addR hva (stepDet?_sound hb)
            | none =>
                rw [hb] at h
                cases a <;> cases b <;> simp at h
                subst h
                exact .addBeta _ _
          · simp [hva] at h
  | .pred a, t', h => by
      simp only [stepDet?] at h
      cases ha : stepDet? a with
      | some a' =>
          rw [ha] at h
          cases h
          exact .predArg (stepDet?_sound ha)
      | none =>
          rw [ha] at h
          cases a <;> simp at h
          subst h
          exact .predBeta _
  | .mul a b, t', h => by
      simp only [stepDet?] at h
      cases ha : stepDet? a with
      | some a' =>
          rw [ha] at h
          cases h
          exact .mulL (stepDet?_sound ha)
      | none =>
          rw [ha] at h
          by_cases hva : isVal a = true
          · rw [hva] at h
            simp only [↓reduceIte] at h
            cases hb : stepDet? b with
            | some b' =>
                rw [hb] at h
                cases h
                exact .mulR hva (stepDet?_sound hb)
            | none =>
                rw [hb] at h
                cases a <;> cases b <;> simp at h
                subst h
                exact .mulBeta _ _
          · simp [hva] at h
  | .ifZero c t e, t', h => by
      simp only [stepDet?] at h
      cases hc : stepDet? c with
      | some c' =>
          rw [hc] at h
          cases h
          exact .ifZeroCond (stepDet?_sound hc)
      | none =>
          rw [hc] at h
          cases c with
          | natLit k =>
              cases k with
              | zero => cases h; exact .ifZeroZ t e
              | succ n => cases h; exact .ifZeroS n t e
          | _ => simp at h
  | .invoke a l, t', h => by
      simp only [stepDet?] at h
      cases ha : stepDet? a with
      | some a' =>
          rw [ha] at h
          cases h
          exact .invokeArg (stepDet?_sound ha)
      | none =>
          rw [ha] at h
          cases a with
          | obj ms =>
              cases hlook : lookupMethod ms l with
              | none => simp [hlook] at h
              | some body =>
                  simp [hlook] at h
                  subst h
                  exact .invokeBeta hlook
          | _ => simp at h
  | .override a l b, t', h => by
      simp only [stepDet?] at h
      cases ha : stepDet? a with
      | some a' =>
          rw [ha] at h
          cases h
          exact .overrideArg (stepDet?_sound ha)
      | none =>
          rw [ha] at h
          cases a with
          | obj ms =>
              by_cases hsome : (lookupMethod ms l).isSome = true
              · simp [hsome] at h
                subst h
                exact .overrideBeta hsome
              · simp [hsome] at h
          | _ => simp at h

/-- Values have `stepDet? v = none`. -/
theorem stepDet?_none_of_val {v : OTerm} (hv : IsVal v) : stepDet? v = none := by
  cases v <;> simp [IsVal, isVal, stepDet?] at hv ⊢

/-- Completeness of `stepDet?`: every `OStep t t'` is computed by `stepDet? t = some t'`. -/
theorem stepDet?_complete {t t' : OTerm} (hs : OStep t t') : stepDet? t = some t' := by
  induction hs with
  | addL _ ih => simp [stepDet?, ih]
  | addR hv _ ih =>
      have hv' : isVal _ = true := hv
      simp [stepDet?, stepDet?_none_of_val hv, hv', ih]
  | addBeta m n => rfl
  | predArg _ ih => simp [stepDet?, ih]
  | predBeta n => rfl
  | mulL _ ih => simp [stepDet?, ih]
  | mulR hv _ ih =>
      have hv' : isVal _ = true := hv
      simp [stepDet?, stepDet?_none_of_val hv, hv', ih]
  | mulBeta m n => rfl
  | ifZeroCond _ ih => simp [stepDet?, ih]
  | ifZeroZ _ _ => rfl
  | ifZeroS _ _ _ => rfl
  | invokeArg _ ih => simp [stepDet?, ih]
  | invokeBeta hlook => simp [stepDet?, hlook]
  | overrideArg _ ih => simp [stepDet?, ih]
  | overrideBeta hsome => simp [stepDet?, hsome]

/-- Exact equivalence between the executable stepper `stepDet?` and `OStep`. -/
theorem stepDet?_eq_some_iff (t t' : OTerm) : stepDet? t = some t' ↔ OStep t t' :=
  ⟨stepDet?_sound, stepDet?_complete⟩

/-- Exact characterization of `Stuck t` using `isVal` and `stepDet?`. -/
theorem stuck_iff_stepDet?_none (t : OTerm) :
    Stuck t ↔ isVal t = false ∧ stepDet? t = none := by
  constructor
  · intro ⟨hnv, hns⟩
    refine ⟨?_, ?_⟩
    · cases hv : isVal t
      · rfl
      · exact False.elim (hnv hv)
    · cases hs : stepDet? t with
      | none => rfl
      | some t' => exact False.elim (hns t' (stepDet?_sound hs))
  · intro ⟨hvf, hsn⟩
    refine ⟨?_, fun t' hs => ?_⟩
    · intro hv
      rw [IsVal, hvf] at hv
      cases hv
    · have := stepDet?_complete hs
      rw [hsn] at this
      cases this

/-- Fuel-bounded deterministic multi-step evaluator for `OTerm`. -/
def evalFuel : Nat → OTerm → OTerm
  | 0, t => t
  | fuel + 1, t =>
      match stepDet? t with
      | some t' => evalFuel fuel t'
      | none => t

/-- Every fuel-bounded evaluation produces a valid `OStepStar` reduction sequence. -/
theorem evalFuel_sound : ∀ (fuel : Nat) (t : OTerm), OStepStar t (evalFuel fuel t)
  | 0, t => .refl t
  | fuel + 1, t => by
      simp only [evalFuel]
      cases hs : stepDet? t with
      | none => exact .refl t
      | some t' => exact .step (stepDet?_sound hs) (evalFuel_sound fuel t')

/-! ## Section 6: Untyped `ς`-Calculus Divergence (`Ω`), Fixpoints, and `λ`-Encoding -/

/-- Abadi–Cardelli's self-invoking diverging object `Ω_obj = [0 = ς(self) self.0]`. -/
def omegaObj : OTerm := .obj [(0, .invoke (.var 0) 0)]

/-- Abadi–Cardelli's self-invoking diverging term `Ω = [0 = ς(self) self.0].0`. -/
def omegaTerm : OTerm := .invoke omegaObj 0

/-- `omegaTerm` reduces to itself in exactly one small step (`Ω ↦ Ω`). -/
theorem omega_self_step : OStep omegaTerm omegaTerm := by
  have h : subst0 omegaObj (.invoke (.var 0) 0) = omegaTerm := rfl
  rw [← h]
  exact .invokeBeta (by rfl)

/-- Every term reachable from `omegaTerm` equals `omegaTerm` and is never a value
(divergence purely via `self`-invocation, without any built-in `fix` combinator). -/
theorem omega_diverges {t : OTerm} (h : OStepStar omegaTerm t) :
    t = omegaTerm ∧ ¬ IsVal t := by
  have haux : ∀ s u, OStepStar s u → s = omegaTerm → u = omegaTerm := by
    intro s u hstar
    induction hstar with
    | refl => intro hs; exact hs
    | step hs _ ih =>
        intro hEq
        subst hEq
        exact ih (osStep_det hs omega_self_step)
  have heq : t = omegaTerm := haux omegaTerm t h rfl
  subst heq
  exact ⟨rfl, by simp [IsVal, isVal, omegaTerm]⟩

/-- Generic self-referential fixpoint object `[0 = ς(self) body]` invoked at label `0`.
Inside `body`, de Bruijn index `0` denotes the object itself, so `.invoke (.var 0) 0`
performs a recursive self-call without any built-in `fix` construct. -/
def fixTerm (body : OTerm) : OTerm := .invoke (.obj [(0, body)]) 0

/-- Exact one-step unfolding of `fixTerm body` substituting the self-referential object
for `self` (index `0`). -/
theorem fixTerm_unfold (body : OTerm) :
    OStep (fixTerm body) (subst0 (.obj [(0, body)]) body) :=
  .invokeBeta (by rfl)

/-- Abadi–Cardelli object encoding of a `λ`-abstraction `λx. body` (Section 6.3):
uses label `0` for `arg` (defaulting to diverging `self.0`) and label `1` for `val`,
replacing `x` (index `0` in `body`) by `self.0` (`arg`). -/
def lamObj (body : OTerm) : OTerm :=
  .obj [(0, .invoke (.var 0) 0), (1, subst (subst0Map (.invoke (.var 0) 0)) (ren (liftRen Nat.succ) body))]

/-- Abadi–Cardelli object encoding of function application `f a` as `(f.arg ⇐ ς(_) a).val`. -/
def appObj (f a : OTerm) : OTerm :=
  .invoke (.override f 0 (shift1 a)) 1

/-- Two-step `ς`-calculus reduction of `appObj (lamObj body) a`: overrides `arg` with
`shift1 a` and invokes `val`, yielding the body with every occurrence of `arg` invoking
the overridden object (call-by-name `β`-reduction in the `ς`-calculus). -/
theorem appObj_lamObj_steps (body a : OTerm) :
    OStepStar (appObj (lamObj body) a)
      (subst0 (.obj [(0, shift1 a),
          (1, subst (subst0Map (.invoke (.var 0) 0)) (ren (liftRen Nat.succ) body))])
        (subst (subst0Map (.invoke (.var 0) 0)) (ren (liftRen Nat.succ) body))) := by
  refine .step (.invokeArg (.overrideBeta rfl)) ?_
  exact .single (.invokeBeta rfl)

/-- Helper: invoking `arg` (label `0`) on an overridden `lamObj` returns `a` in one step. -/
theorem overridden_lamObj_arg_step (a body : OTerm) :
    OStep (.invoke (.obj [(0, shift1 a), (1, body)]) 0) a := by
  have h : subst0 (.obj [(0, shift1 a), (1, body)]) (shift1 a) = a :=
    subst0_shift1 _ a
  have hstep :
      OStep (.invoke (.obj [(0, shift1 a), (1, body)]) 0)
        (subst0 (.obj [(0, shift1 a), (1, body)]) (shift1 a)) :=
    .invokeBeta rfl
  rwa [h] at hstep

/-- Abadi–Cardelli untyped fixpoint combinator `fixFunObj F` for an encoded function object `F`
(using `arg = 0`, `val = 1`): `[0 = ς(s) (F.0 ⇐ ς(_) s.0).1]`. Inside the `override` body,
index `0` is the inner `self` of `F` and index `1` is the outer `self` (`s`). -/
def fixFunObj (F : OTerm) : OTerm :=
  .obj [(0, .invoke (.override (shift1 F) 0 (.invoke (.var 1) 0)) 1)]

/-- Invoking `fixFunObj F` at label `0` unfolds in one step to `appObj F (.invoke (fixFunObj F) 0)`,
passing the recursive self-invocation as `F`'s `arg` without any built-in `fix` primitive. -/
theorem fixFunObj_unfold (F : OTerm) :
    OStep (.invoke (fixFunObj F) 0) (appObj F (.invoke (fixFunObj F) 0)) := by
  have hsub :
      subst0 (fixFunObj F) (.invoke (.override (shift1 F) 0 (.invoke (.var 1) 0)) 1) =
        appObj F (.invoke (fixFunObj F) 0) := by
    simp only [subst0, subst, appObj, shift1]
    have hF : subst (subst0Map (fixFunObj F)) (ren Nat.succ F) = F := subst0_shift1 _ F
    rw [hF]
    rfl
  rw [← hsub]
  exact .invokeBeta rfl

/-- Concrete kernel-verified trace: applying `lamObj (add (var 0) (natLit 5))` to `natLit 7`
evaluates to `natLit 12` in four small steps. -/
theorem lamObj_add5_eval :
    evalFuel 10 (appObj (lamObj (.add (.var 0) (.natLit 5))) (.natLit 7)) = .natLit 12 := rfl

end PNP.AC96ObjectCalculusCore
