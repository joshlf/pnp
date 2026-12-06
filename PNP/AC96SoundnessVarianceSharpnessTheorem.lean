/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AC96ObjectCalculusCore
import PNP.AC96FirstOrderSubtypingCore

set_option autoImplicit false

/-!
# Abadi–Cardelli (1996) `Ob_{1<:}` Type Soundness, Variance Sharpness, and Verified Object Patterns

This module proves the three flagship theorems of our formalization of Martín Abadi and Luca
Cardelli, *"A Theory of Objects"*, Monographs in Computer Science, Springer (1996),
`doi:10.1007/978-1-4419-8598-9` (Chapter 8):

1. **Flagship Theorem 1 — `Ob_{1<:}` Type Soundness (Progress, Preservation, Multi-Step Safety):**
   - Typing judgment `HasType Γ a A` with Subsumption (`sub`), Object Formation (`obj`),
     variance-checked Invocation (`invoke`, requiring `v.allowsRead = true`), and
     variance-checked Functional Override (`override`, requiring `v.allowsWrite = true`).
   - Combined renaming + context narrowing (`hasType_ren_sub`, `hasType_narrow`), parallel
     and `self`-substitution (`hasType_subst`, `hasType_subst0`), subsumption inversion /
     minimum-type characterization (`hasType_obj_inv`, `hasType_invoke_inv`,
     `hasType_override_inv`), and Canonical Forms (`canonical_nat`, `canonical_obj`).
   - **Preservation** (`ac96_preservation`, `ac96_preservation_star`), **Progress**
     (`ac96_progress`), and **Multi-Step Type Soundness** (`ac96_type_soundness`): well-typed
     closed programs never reach message-not-understood or runtime type-error stuck states,
     even though `Ob_{1<:}` admits diverging self-invoking terms (`omega_hasType`).
2. **Flagship Theorem 2 — Variance Sharpness (Why Overridable Objects Must Be Invariant):**
   - **Covariant-Override Unsoundness (`ac96_covariant_override_unsound`):** Relaxing `inv`
     depth subtyping to permit covariant refinement (`SubCovInv` / `HasTypeCovInv`) allows
     subsuming `Box2DTy = [p :° Point2DTy, getY :° Nat]` to `Box1DTy`, overriding `p` with a
     1D point lacking `y`, and invoking `getY`—yielding a well-typed program that steps to
     the concrete message-not-understood crash `Stuck (.invoke p1Val 1)`, whereas genuine
     `Ob_{1<:}` rejects the program at every type.
   - **Read/Write Variance Guard Sharpness (`ac96_cov_write_unsound`,
     `ac96_contra_read_unsound`):** Proves that relaxing either the write prohibition on `cov`
     (`+`) or the read prohibition on `contra` (`-`) likewise produces concrete well-typed
     programs reducing to `Stuck (.invoke p1Val 1)`.
3. **Flagship Theorem 3 — Verified Object Patterns (`rfl`/`decide` + `HasType`):**
   - 1D/2D `Point` subtyping (`Point2DTy <: Point1DTy`), functional `Counter` with `val`/`next`,
     dynamic dispatch after method override (`rectObj`), and well-typed first-order
     self-referential `Doubler` and `Factorial` objects (`(factObj.0 ⇐ ς(_) 5).1 ↦* 120`).

## Prior Art Credit

Syntactic type soundness for `Ob_{1<:}` and the variance-invariance sharpness analysis
appear in Abadi & Cardelli (1996, `doi:10.1007/978-1-4419-8598-9`, Chapter 8), with
related presentations in Pierce (*Types and Programming Languages*) and prior Coq/Isabelle
mechanizations of `ς`-calculi (Ciaffaglione–Liquori–Miculan, Nipkow).
-/

namespace PNP.AC96SoundnessVarianceSharpnessTheorem

open PNP.AC96ObjectCalculusCore
open PNP.AC96FirstOrderSubtypingCore

/-! ## Section 1: `Ob_{1<:}` Typing Judgment -/

/-- Typing contexts mapping de Bruijn indices to first-order object types. -/
abbrev Ctx := List OTy

mutual
  /-- First-order object calculus typing judgment `Γ ⊢ a : A` (`Ob_{1<:}`):
  - `obj` checks every declared method body under `self : .objTy sig :: Γ`;
  - `invoke` requires a readable variance (`inv` or `cov`);
  - `override` requires a writable variance (`inv` or `contra`) and checks the replacement body
    under `self : .objTy sig :: Γ`;
  - `sub` is subsumption along `Sub A B`. -/
  inductive HasType : Ctx → OTerm → OTy → Prop
    | var {Γ : Ctx} {n : Nat} {A : OTy} :
        Γ[n]? = some A → HasType Γ (.var n) A
    | natLit (Γ : Ctx) (k : Nat) : HasType Γ (.natLit k) .nat
    | add {Γ : Ctx} {a b : OTerm} :
        HasType Γ a .nat → HasType Γ b .nat → HasType Γ (.add a b) .nat
    | pred {Γ : Ctx} {a : OTerm} :
        HasType Γ a .nat → HasType Γ (.pred a) .nat
    | mul {Γ : Ctx} {a b : OTerm} :
        HasType Γ a .nat → HasType Γ b .nat → HasType Γ (.mul a b) .nat
    | ifZero {Γ : Ctx} {c t e : OTerm} {A : OTy} :
        HasType Γ c .nat → HasType Γ t A → HasType Γ e A →
        HasType Γ (.ifZero c t e) A
    | obj {Γ : Ctx} {sig : List (Label × Variance × OTy)}
        {ms : List (Label × OTerm)} :
        (∀ l v U, lookupField sig l = some (v, U) →
          HasTypedMethod Γ sig ms l U) →
        HasType Γ (.obj ms) (.objTy sig)
    | invoke {Γ : Ctx} {a : OTerm} {sig : List (Label × Variance × OTy)}
        {l : Label} {v : Variance} {T : OTy} :
        HasType Γ a (.objTy sig) →
        lookupField sig l = some (v, T) →
        v.allowsRead = true →
        HasType Γ (.invoke a l) T
    | override {Γ : Ctx} {a b : OTerm} {sig : List (Label × Variance × OTy)}
        {l : Label} {v : Variance} {T : OTy} :
        HasType Γ a (.objTy sig) →
        lookupField sig l = some (v, T) →
        v.allowsWrite = true →
        HasType (.objTy sig :: Γ) b T →
        HasType Γ (.override a l b) (.objTy sig)
    | sub {Γ : Ctx} {a : OTerm} {A B : OTy} :
        HasType Γ a A → Sub A B → HasType Γ a B

  /-- Witness that object `ms` implements label `l` with a method body typed at `U` under
  `self : .objTy sig :: Γ`. -/
  inductive HasTypedMethod :
      Ctx → List (Label × Variance × OTy) → List (Label × OTerm) → Label → OTy → Prop
    | mk {Γ : Ctx} {sig : List (Label × Variance × OTy)}
        {ms : List (Label × OTerm)} {l : Label} {b : OTerm} {U : OTy} :
        lookupMethod ms l = some b →
        HasType (.objTy sig :: Γ) b U →
        HasTypedMethod Γ sig ms l U
end

/-- Existential introduction helper for `HasType.obj`. -/
theorem hasType_obj_intro {Γ : Ctx} {sig : List (Label × Variance × OTy)}
    {ms : List (Label × OTerm)}
    (h : ∀ l v U, lookupField sig l = some (v, U) →
      ∃ b, lookupMethod ms l = some b ∧ HasType (.objTy sig :: Γ) b U) :
    HasType Γ (.obj ms) (.objTy sig) := by
  apply HasType.obj
  intro l v U hl
  obtain ⟨b, hm, hb⟩ := h l v U hl
  exact .mk hm hb

/-! ## Section 2: Renaming, Context Narrowing, and Substitution -/

/-- Context subtyping / renaming map: every entry `Γ[n]? = some A` maps via `ρ` to a subtype
entry `Δ[ρ n]? = some A'` with `Sub A' A`. -/
def RenSub (ρ : Nat → Nat) (Γ Δ : Ctx) : Prop :=
  ∀ n A, Γ[n]? = some A → ∃ A', Δ[ρ n]? = some A' ∧ Sub A' A

/-- Extending both contexts by the same binder type preserves `RenSub` under `liftRen`. -/
theorem renSub_lift {ρ : Nat → Nat} {Γ Δ : Ctx} (h : RenSub ρ Γ Δ) (S : OTy) :
    RenSub (liftRen ρ) (S :: Γ) (S :: Δ) := by
  intro n A hn
  cases n with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨S, rfl, .refl S⟩
  | succ k =>
      simp only [List.getElem?_cons_succ] at hn
      obtain ⟨A', hΔ, hsub⟩ := h k A hn
      exact ⟨A', by simp [liftRen, hΔ], hsub⟩

/-- Combined renaming, weakening, and contravariant context narrowing for `HasType`. -/
theorem hasType_ren_sub {Γ Δ : Ctx} {ρ : Nat → Nat} {a : OTerm} {T : OTy}
    (hρ : RenSub ρ Γ Δ) (ht : HasType Γ a T) : HasType Δ (ren ρ a) T := by
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ (D : Ctx) (r : Nat → Nat), RenSub r G D → HasType D (ren r term) ty)
    (motive_2 := fun G sig ms l U _ =>
      ∀ (D : Ctx) (r : Nat → Nat), RenSub r G D →
        HasTypedMethod D sig (renMethods (liftRen r) ms) l U)
    (fun hvar D r hr => by
      obtain ⟨A', hD, hsub⟩ := hr _ _ hvar
      exact .sub (.var hD) hsub)
    (fun _ k D _ _ => .natLit D k)
    (fun _ _ iha ihb D r hr => .add (iha D r hr) (ihb D r hr))
    (fun _ iha D r hr => .pred (iha D r hr))
    (fun _ _ iha ihb D r hr => .mul (iha D r hr) (ihb D r hr))
    (fun _ _ _ ihc iht ihe D r hr => .ifZero (ihc D r hr) (iht D r hr) (ihe D r hr))
    (fun _ ih D r hr => .obj (fun l v U hl => ih l v U hl D r hr))
    (fun _ hl hread iha D r hr => .invoke (iha D r hr) hl hread)
    (fun _ hl hwrite _ iha ihb D r hr =>
      .override (iha D r hr) hl hwrite (ihb (_ :: D) (liftRen r) (renSub_lift hr _)))
    (fun _ hsub iha D r hr => .sub (iha D r hr) hsub)
    (fun hlook _ ihb D r hr => by
      refine .mk ?_ (ihb (_ :: D) (liftRen r) (renSub_lift hr _))
      rw [lookupMethod_renMethods, hlook]
      rfl)
    Γ a T ht Δ ρ hρ

/-- Contravariant context narrowing: replacing context entries with subtypes preserves typing. -/
theorem hasType_narrow {Γ Γ' : Ctx} {a : OTerm} {T : OTy}
    (hsub : ∀ (n : Nat) (A : OTy), Γ[n]? = some A → ∃ A', Γ'[n]? = some A' ∧ Sub A' A)
    (ht : HasType Γ a T) : HasType Γ' a T := by
  have hren := hasType_ren_sub (ρ := id) hsub ht
  rwa [ren_id] at hren

/-- Narrowing the head (`self`) binder type along `Sub A' A`. -/
theorem hasType_narrow_head {Γ : Ctx} {A' A T : OTy} {b : OTerm}
    (hsub : Sub A' A) (ht : HasType (A :: Γ) b T) : HasType (A' :: Γ) b T := by
  apply hasType_narrow ?_ ht
  intro n B hn
  cases n with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨A', rfl, hsub⟩
  | succ k =>
      simp only [List.getElem?_cons_succ] at hn
      exact ⟨B, by simp [hn], .refl B⟩

/-- Weakening by prepending a single binder type to the context (`shift1`). -/
theorem hasType_shift1 {Γ : Ctx} {a : OTerm} {T S : OTy}
    (ht : HasType Γ a T) : HasType (S :: Γ) (shift1 a) T := by
  apply hasType_ren_sub (ρ := Nat.succ) ?_ ht
  intro n A hn
  exact ⟨A, by simp [hn], .refl A⟩

/-- Well-typed parallel substitution `σ : Nat → OTerm` from `Γ` into `Δ`. -/
def SubstTyped (σ : Nat → OTerm) (Γ Δ : Ctx) : Prop :=
  ∀ n A, Γ[n]? = some A → HasType Δ (σ n) A

/-- Lifting a well-typed substitution across a single `self` binder preserves well-typedness. -/
theorem substTyped_lift {σ : Nat → OTerm} {Γ Δ : Ctx} (h : SubstTyped σ Γ Δ) (S : OTy) :
    SubstTyped (liftSubst σ) (S :: Γ) (S :: Δ) := by
  intro n A hn
  cases n with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact .var rfl
  | succ k =>
      simp only [List.getElem?_cons_succ] at hn
      exact hasType_shift1 (h k A hn)

/-- Parallel substitution preserves `Ob_{1<:}` typing. -/
theorem hasType_subst {Γ Δ : Ctx} {σ : Nat → OTerm} {a : OTerm} {T : OTy}
    (hσ : SubstTyped σ Γ Δ) (ht : HasType Γ a T) : HasType Δ (subst σ a) T := by
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ (D : Ctx) (s : Nat → OTerm), SubstTyped s G D → HasType D (subst s term) ty)
    (motive_2 := fun G sig ms l U _ =>
      ∀ (D : Ctx) (s : Nat → OTerm), SubstTyped s G D →
        HasTypedMethod D sig (substMethods (liftSubst s) ms) l U)
    (fun hvar D s hs => hs _ _ hvar)
    (fun _ k D _ _ => .natLit D k)
    (fun _ _ iha ihb D s hs => .add (iha D s hs) (ihb D s hs))
    (fun _ iha D s hs => .pred (iha D s hs))
    (fun _ _ iha ihb D s hs => .mul (iha D s hs) (ihb D s hs))
    (fun _ _ _ ihc iht ihe D s hs => .ifZero (ihc D s hs) (iht D s hs) (ihe D s hs))
    (fun _ ih D s hs => .obj (fun l v U hl => ih l v U hl D s hs))
    (fun _ hl hread iha D s hs => .invoke (iha D s hs) hl hread)
    (fun _ hl hwrite _ iha ihb D s hs =>
      .override (iha D s hs) hl hwrite (ihb (_ :: D) (liftSubst s) (substTyped_lift hs _)))
    (fun _ hsub iha D s hs => .sub (iha D s hs) hsub)
    (fun hlook _ ihb D s hs => by
      refine .mk ?_ (ihb (_ :: D) (liftSubst s) (substTyped_lift hs _))
      rw [lookupMethod_substMethods, hlook]
      rfl)
    Γ a T ht Δ σ hσ

/-- Single-variable `self`-substitution preserves `Ob_{1<:}` typing. -/
theorem hasType_subst0 {Γ : Ctx} {A B : OTy} {b u : OTerm}
    (hb : HasType (A :: Γ) b B) (hu : HasType Γ u A) :
    HasType Γ (subst0 u b) B := by
  apply hasType_subst ?_ hb
  intro n T hn
  cases n with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact hu
  | succ k =>
      simp only [List.getElem?_cons_succ] at hn
      exact .var hn

/-! ## Section 3: Subsumption Inversion and Canonical Forms -/

/-- Inversion for natural-number literals under subsumption. -/
theorem hasType_natLit_inv {Γ : Ctx} {k : Nat} {A : OTy} (h : HasType Γ (.natLit k) A) :
    Sub .nat A := by
  suffices ∀ G t ty, HasType G t ty → ∀ k', t = .natLit k' → Sub .nat ty from
    this Γ (.natLit k) A h k rfl
  intro G t ty ht
  exact @HasType.rec
    (motive_1 := fun _ term ty _ => ∀ k', term = .natLit k' → Sub .nat ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ heq => by cases heq)
    (fun _ _ _ _ => .refl .nat)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih k' heq => .trans (ih k' heq) hsub)
    (fun _ _ _ => trivial)
    G t ty ht

/-- Inversion for `add` under subsumption. -/
theorem hasType_add_inv {Γ : Ctx} {a b : OTerm} {A : OTy} (h : HasType Γ (.add a b) A) :
    HasType Γ a .nat ∧ HasType Γ b .nat ∧ Sub .nat A := by
  suffices ∀ G t ty, HasType G t ty →
      ∀ a' b', t = .add a' b' → HasType G a' .nat ∧ HasType G b' .nat ∧ Sub .nat ty from
    this Γ (.add a b) A h a b rfl
  intro G t ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ a' b', term = .add a' b' → HasType G a' .nat ∧ HasType G b' .nat ∧ Sub .nat ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun ha hb _ _ _ _ heq => by cases heq; exact ⟨ha, hb, .refl .nat⟩)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih a' b' heq => by
      obtain ⟨ha, hb, hs⟩ := ih a' b' heq
      exact ⟨ha, hb, .trans hs hsub⟩)
    (fun _ _ _ => trivial)
    G t ty ht

/-- Inversion for `pred` under subsumption. -/
theorem hasType_pred_inv {Γ : Ctx} {a : OTerm} {A : OTy} (h : HasType Γ (.pred a) A) :
    HasType Γ a .nat ∧ Sub .nat A := by
  suffices ∀ G t ty, HasType G t ty →
      ∀ a', t = .pred a' → HasType G a' .nat ∧ Sub .nat ty from
    this Γ (.pred a) A h a rfl
  intro G t ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ a', term = .pred a' → HasType G a' .nat ∧ Sub .nat ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ heq => by cases heq)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun ha _ _ heq => by cases heq; exact ⟨ha, .refl .nat⟩)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih a' heq => by
      obtain ⟨ha, hs⟩ := ih a' heq
      exact ⟨ha, .trans hs hsub⟩)
    (fun _ _ _ => trivial)
    G t ty ht

/-- Inversion for `mul` under subsumption. -/
theorem hasType_mul_inv {Γ : Ctx} {a b : OTerm} {A : OTy} (h : HasType Γ (.mul a b) A) :
    HasType Γ a .nat ∧ HasType Γ b .nat ∧ Sub .nat A := by
  suffices ∀ G t ty, HasType G t ty →
      ∀ a' b', t = .mul a' b' → HasType G a' .nat ∧ HasType G b' .nat ∧ Sub .nat ty from
    this Γ (.mul a b) A h a b rfl
  intro G t ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ a' b', term = .mul a' b' → HasType G a' .nat ∧ HasType G b' .nat ∧ Sub .nat ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun ha hb _ _ _ _ heq => by cases heq; exact ⟨ha, hb, .refl .nat⟩)
    (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih a' b' heq => by
      obtain ⟨ha, hb, hs⟩ := ih a' b' heq
      exact ⟨ha, hb, .trans hs hsub⟩)
    (fun _ _ _ => trivial)
    G t ty ht

/-- Inversion for `ifZero` under subsumption. -/
theorem hasType_ifZero_inv {Γ : Ctx} {c t e : OTerm} {A : OTy}
    (h : HasType Γ (.ifZero c t e) A) :
    HasType Γ c .nat ∧ HasType Γ t A ∧ HasType Γ e A := by
  suffices ∀ G term ty, HasType G term ty →
      ∀ c' t' e', term = .ifZero c' t' e' →
        HasType G c' .nat ∧ HasType G t' ty ∧ HasType G e' ty from
    this Γ (.ifZero c t e) A h c t e rfl
  intro G term ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ c' t' e', term = .ifZero c' t' e' →
        HasType G c' .nat ∧ HasType G t' ty ∧ HasType G e' ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun hc ht' he' _ _ _ _ _ _ heq => by cases heq; exact ⟨hc, ht', he'⟩)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih c' t' e' heq => by
      obtain ⟨hc, ht', he'⟩ := ih c' t' e' heq
      exact ⟨hc, .sub ht' hsub, .sub he' hsub⟩)
    (fun _ _ _ => trivial)
    G term ty ht

/-- **Object-Creation Inversion (Minimum Creation Type under Subsumption):**
If `Γ ⊢ .obj ms : A`, then `ms` was formed at some creation signature `sig` with
`Sub (.objTy sig) A` such that every method `(l, v, U)` in `sig` is implemented in `ms`
and well-typed under `self : .objTy sig :: Γ`. -/
theorem hasType_obj_inv {Γ : Ctx} {ms : List (Label × OTerm)} {A : OTy}
    (h : HasType Γ (.obj ms) A) :
    ∃ sig, Sub (.objTy sig) A ∧
      (∀ l v U, lookupField sig l = some (v, U) →
        ∃ b, lookupMethod ms l = some b ∧ HasType (.objTy sig :: Γ) b U) := by
  suffices ∀ G term ty, HasType G term ty →
      ∀ ms', term = .obj ms' →
        ∃ sig, Sub (.objTy sig) ty ∧
          (∀ l v U, lookupField sig l = some (v, U) →
            ∃ b, lookupMethod ms' l = some b ∧ HasType (.objTy sig :: G) b U) from
    this Γ (.obj ms) A h ms rfl
  intro G term ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ ms', term = .obj ms' →
        ∃ sig, Sub (.objTy sig) ty ∧
          (∀ l v U, lookupField sig l = some (v, U) →
            ∃ b, lookupMethod ms' l = some b ∧ HasType (.objTy sig :: G) b U))
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ heq => by cases heq)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun hmethods _ ms' heq => by
      cases heq
      refine ⟨_, .refl _, fun l v U hl => ?_⟩
      cases hmethods l v U hl with
      | mk hm hb => exact ⟨_, hm, hb⟩)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih ms' heq => by
      obtain ⟨sig, hs, hms⟩ := ih ms' heq
      exact ⟨sig, .trans hs hsub, hms⟩)
    (fun _ _ _ => trivial)
    G term ty ht

/-- Inversion for method invocation `Γ ⊢ .invoke a l : A` under subsumption. -/
theorem hasType_invoke_inv {Γ : Ctx} {a : OTerm} {l : Label} {A : OTy}
    (h : HasType Γ (.invoke a l) A) :
    ∃ sig v T, HasType Γ a (.objTy sig) ∧
      lookupField sig l = some (v, T) ∧ v.allowsRead = true ∧ Sub T A := by
  suffices ∀ G term ty, HasType G term ty →
      ∀ a' l', term = .invoke a' l' →
        ∃ sig v T, HasType G a' (.objTy sig) ∧
          lookupField sig l' = some (v, T) ∧ v.allowsRead = true ∧ Sub T ty from
    this Γ (.invoke a l) A h a l rfl
  intro G term ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ a' l', term = .invoke a' l' →
        ∃ sig v T, HasType G a' (.objTy sig) ∧
          lookupField sig l' = some (v, T) ∧ v.allowsRead = true ∧ Sub T ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ heq => by cases heq)
    (fun ha hl hread _ _ _ heq => by
      cases heq
      exact ⟨_, _, _, ha, hl, hread, .refl _⟩)
    (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ hsub ih a' l' heq => by
      obtain ⟨sig, v, T, ha, hl, hread, hs⟩ := ih a' l' heq
      exact ⟨sig, v, T, ha, hl, hread, .trans hs hsub⟩)
    (fun _ _ _ => trivial)
    G term ty ht

/-- Inversion for functional method override `Γ ⊢ .override a l b : A` under subsumption. -/
theorem hasType_override_inv {Γ : Ctx} {a b : OTerm} {l : Label} {A : OTy}
    (h : HasType Γ (.override a l b) A) :
    ∃ sig v T, HasType Γ a (.objTy sig) ∧
      lookupField sig l = some (v, T) ∧ v.allowsWrite = true ∧
      HasType (.objTy sig :: Γ) b T ∧ Sub (.objTy sig) A := by
  suffices ∀ G term ty, HasType G term ty →
      ∀ a' l' b', term = .override a' l' b' →
        ∃ sig v T, HasType G a' (.objTy sig) ∧
          lookupField sig l' = some (v, T) ∧ v.allowsWrite = true ∧
          HasType (.objTy sig :: G) b' T ∧ Sub (.objTy sig) ty from
    this Γ (.override a l b) A h a l b rfl
  intro G term ty ht
  exact @HasType.rec
    (motive_1 := fun G term ty _ =>
      ∀ a' l' b', term = .override a' l' b' →
        ∃ sig v T, HasType G a' (.objTy sig) ∧
          lookupField sig l' = some (v, T) ∧ v.allowsWrite = true ∧
          HasType (.objTy sig :: G) b' T ∧ Sub (.objTy sig) ty)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ heq => by cases heq)
    (fun ha hl hwrite hb _ _ _ _ _ heq => by
      cases heq
      exact ⟨_, _, _, ha, hl, hwrite, hb, .refl _⟩)
    (fun _ hsub ih a' l' b' heq => by
      obtain ⟨sig, v, T, ha, hl, hwrite, hb, hs⟩ := ih a' l' b' heq
      exact ⟨sig, v, T, ha, hl, hwrite, hb, .trans hs hsub⟩)
    (fun _ _ _ => trivial)
    G term ty ht

/-- **Canonical Forms (`Nat`):** Any closed value of type `Nat` is a literal `natLit k`. -/
theorem canonical_nat {v : OTerm} (ht : HasType [] v .nat) (hv : IsVal v) :
    ∃ k, v = .natLit k := by
  cases v with
  | natLit k => exact ⟨k, rfl⟩
  | obj ms =>
      obtain ⟨sig, hsub, _⟩ := hasType_obj_inv ht
      have heq := (sub_nat_right_iff (.objTy sig)).mp hsub
      cases heq
  | _ => simp [IsVal, isVal] at hv

/-- **Canonical Forms (`objTy`):** Any closed value of object type `objTy sig` is an object
`obj ms` implementing every label declared in `sig`. -/
theorem canonical_obj {v : OTerm} {sig : List (Label × Variance × OTy)}
    (ht : HasType [] v (.objTy sig)) (hv : IsVal v) :
    ∃ ms, v = .obj ms ∧
      (∀ l vB TB, lookupField sig l = some (vB, TB) → ∃ b, lookupMethod ms l = some b) := by
  cases v with
  | natLit k =>
      have hsub := hasType_natLit_inv ht
      obtain ⟨sigA, heq, _⟩ := sub_obj_right_inv hsub
      cases heq
  | obj ms =>
      obtain ⟨sigA, hsub, hmethods⟩ := hasType_obj_inv ht
      have hfields := (sub_obj_inv sigA sig).mp hsub
      refine ⟨ms, rfl, fun l vB TB hlB => ?_⟩
      obtain ⟨vA, TA, hlA, _⟩ := hfields l vB TB hlB
      obtain ⟨b, hm, _⟩ := hmethods l vA TA hlA
      exact ⟨b, hm⟩
  | _ => simp [IsVal, isVal] at hv

/-! ## Section 4: Flagship Theorem 1 — `Ob_{1<:}` Progress, Preservation, and Soundness -/

/-- **Flagship Theorem 1a (Subject Reduction / Preservation):**
If `Γ ⊢ a : A` and `a ↦ a'`, then `Γ ⊢ a' : A`.
In `invokeBeta`, readable variance guarantees covariant output subtyping (`UA <: TB`);
in `overrideBeta`, writable variance guarantees contravariant input subtyping (`TB <: UA`)
combined with contravariant `self`-context narrowing (`objTy sigA <: objTy sigB`). -/
theorem ac96_preservation {Γ : Ctx} {a a' : OTerm} {A : OTy}
    (ht : HasType Γ a A) (hs : OStep a a') : HasType Γ a' A := by
  induction hs generalizing A with
  | addL _ ih =>
      obtain ⟨ha, hb, hsub⟩ := hasType_add_inv ht
      exact .sub (.add (ih ha) hb) hsub
  | addR _ _ ih =>
      obtain ⟨ha, hb, hsub⟩ := hasType_add_inv ht
      exact .sub (.add ha (ih hb)) hsub
  | addBeta m n =>
      obtain ⟨_, _, hsub⟩ := hasType_add_inv ht
      exact .sub (.natLit Γ (m + n)) hsub
  | predArg _ ih =>
      obtain ⟨ha, hsub⟩ := hasType_pred_inv ht
      exact .sub (.pred (ih ha)) hsub
  | predBeta n =>
      obtain ⟨_, hsub⟩ := hasType_pred_inv ht
      exact .sub (.natLit Γ (n - 1)) hsub
  | mulL _ ih =>
      obtain ⟨ha, hb, hsub⟩ := hasType_mul_inv ht
      exact .sub (.mul (ih ha) hb) hsub
  | mulR _ _ ih =>
      obtain ⟨ha, hb, hsub⟩ := hasType_mul_inv ht
      exact .sub (.mul ha (ih hb)) hsub
  | mulBeta m n =>
      obtain ⟨_, _, hsub⟩ := hasType_mul_inv ht
      exact .sub (.natLit Γ (m * n)) hsub
  | ifZeroCond _ ih =>
      obtain ⟨hc, ht1, he1⟩ := hasType_ifZero_inv ht
      exact .ifZero (ih hc) ht1 he1
  | ifZeroZ _ _ =>
      exact (hasType_ifZero_inv ht).2.1
  | ifZeroS _ _ _ =>
      exact (hasType_ifZero_inv ht).2.2
  | invokeArg _ ih =>
      obtain ⟨sig, v, T, ha, hl, hread, hsub⟩ := hasType_invoke_inv ht
      exact .sub (.invoke (ih ha) hl hread) hsub
  | @invokeBeta ms l b hlook =>
      obtain ⟨sigB, vB, TB, ha, hlB, hread, hsubTA⟩ := hasType_invoke_inv ht
      obtain ⟨sigA, hsubAB, hmethods⟩ := hasType_obj_inv ha
      obtain ⟨vA, UA, hlA, hf⟩ := (sub_obj_inv sigA sigB).mp hsubAB l vB TB hlB
      have hsubUA_TB : Sub UA TB := (fieldSub_read_preserve hf hread).2
      obtain ⟨b', hlook', hb'⟩ := hmethods l vA UA hlA
      rw [hlook] at hlook'
      cases hlook'
      have hself : HasType Γ (.obj ms) (.objTy sigA) := hasType_obj_intro hmethods
      have hres : HasType Γ (subst0 (.obj ms) b) UA := hasType_subst0 hb' hself
      exact .sub hres (.trans hsubUA_TB hsubTA)
  | overrideArg _ ih =>
      obtain ⟨sig, v, T, ha, hl, hwrite, hb, hsub⟩ := hasType_override_inv ht
      exact .sub (.override (ih ha) hl hwrite hb) hsub
  | @overrideBeta ms l bNew _ =>
      obtain ⟨sigB, vB, TB, ha, hlB, hwrite, hbNew, hsubBA⟩ := hasType_override_inv ht
      obtain ⟨sigA, hsubAB, hmethods⟩ := hasType_obj_inv ha
      obtain ⟨vA, UA, hlA, hf⟩ := (sub_obj_inv sigA sigB).mp hsubAB l vB TB hlB
      have hsubTB_UA : Sub TB UA := (fieldSub_write_preserve hf hwrite).2
      have hupd : HasType Γ (.obj (updateMethod ms l bNew)) (.objTy sigA) := by
        apply hasType_obj_intro
        intro l' v' U' hl'
        by_cases heq : l' = l
        · subst heq
          rw [hlA] at hl'
          cases hl'
          obtain ⟨bOld, hlookOld, _⟩ := hmethods l' vA UA hlA
          refine ⟨bNew, lookupMethod_updateMethod_same ms l' bOld bNew hlookOld, ?_⟩
          have hbNarrow : HasType (.objTy sigA :: Γ) bNew TB :=
            hasType_narrow_head hsubAB hbNew
          exact .sub hbNarrow hsubTB_UA
        · obtain ⟨bOld, hlookOld, hbOld⟩ := hmethods l' v' U' hl'
          refine ⟨bOld, ?_, hbOld⟩
          rw [lookupMethod_updateMethod_ne ms l l' bNew heq]
          exact hlookOld
      exact .sub hupd (.trans hsubAB hsubBA)

/-- Multi-step Preservation for `Ob_{1<:}`. -/
theorem ac96_preservation_star {Γ : Ctx} {a a' : OTerm} {A : OTy}
    (ht : HasType Γ a A) (hs : OStepStar a a') : HasType Γ a' A := by
  induction hs with
  | refl => exact ht
  | step h1 _ ih => exact ih (ac96_preservation ht h1)

/-- **Flagship Theorem 1b (Progress):**
Every closed well-typed `Ob_{1<:}` term is either a value (`natLit` or `obj`) or can take a
deterministic small step. -/
theorem ac96_progress {a : OTerm} {A : OTy} (ht : HasType [] a A) :
    IsVal a ∨ ∃ a', OStep a a' := by
  suffices ∀ G t ty, HasType G t ty → G = [] → IsVal t ∨ ∃ t', OStep t t' from
    this [] a A ht rfl
  intro G t ty h
  exact @HasType.rec
    (motive_1 := fun G term _ _ => G = [] → IsVal term ∨ ∃ t', OStep term t')
    (motive_2 := fun _ _ _ _ _ _ => True)
    (fun hvar hG => by subst hG; simp at hvar)
    (fun _ k _ => Or.inl (isVal_natLit k))
    (fun ha hb iha ihb hG => by
      subst hG
      rcases iha rfl with hva | ⟨a', hsa⟩
      · rcases ihb rfl with hvb | ⟨b', hsb⟩
        · obtain ⟨m, rfl⟩ := canonical_nat ha hva
          obtain ⟨n, rfl⟩ := canonical_nat hb hvb
          exact Or.inr ⟨.natLit (m + n), .addBeta m n⟩
        · exact Or.inr ⟨.add _ b', .addR hva hsb⟩
      · exact Or.inr ⟨.add a' _, .addL hsa⟩)
    (fun ha iha hG => by
      subst hG
      rcases iha rfl with hva | ⟨a', hsa⟩
      · obtain ⟨n, rfl⟩ := canonical_nat ha hva
        exact Or.inr ⟨.natLit (n - 1), .predBeta n⟩
      · exact Or.inr ⟨.pred a', .predArg hsa⟩)
    (fun ha hb iha ihb hG => by
      subst hG
      rcases iha rfl with hva | ⟨a', hsa⟩
      · rcases ihb rfl with hvb | ⟨b', hsb⟩
        · obtain ⟨m, rfl⟩ := canonical_nat ha hva
          obtain ⟨n, rfl⟩ := canonical_nat hb hvb
          exact Or.inr ⟨.natLit (m * n), .mulBeta m n⟩
        · exact Or.inr ⟨.mul _ b', .mulR hva hsb⟩
      · exact Or.inr ⟨.mul a' _, .mulL hsa⟩)
    (fun hc _ _ ihc _ _ hG => by
      subst hG
      rcases ihc rfl with hvc | ⟨c', hsc⟩
      · obtain ⟨k, rfl⟩ := canonical_nat hc hvc
        cases k with
        | zero => exact Or.inr ⟨_, .ifZeroZ _ _⟩
        | succ n => exact Or.inr ⟨_, .ifZeroS n _ _⟩
      · exact Or.inr ⟨.ifZero c' _ _, .ifZeroCond hsc⟩)
    (fun _ _ _ => Or.inl (isVal_obj _))
    (fun ha hl _ iha hG => by
      subst hG
      rcases iha rfl with hva | ⟨a', hsa⟩
      · obtain ⟨ms, rfl, hms⟩ := canonical_obj ha hva
        obtain ⟨b, hlook⟩ := hms _ _ _ hl
        exact Or.inr ⟨subst0 (.obj ms) b, .invokeBeta hlook⟩
      · exact Or.inr ⟨.invoke a' _, .invokeArg hsa⟩)
    (fun ha hl _ _ iha _ hG => by
      subst hG
      rcases iha rfl with hva | ⟨a', hsa⟩
      · obtain ⟨ms, rfl, hms⟩ := canonical_obj ha hva
        obtain ⟨b, hlook⟩ := hms _ _ _ hl
        exact Or.inr ⟨.obj (updateMethod ms _ _), .overrideBeta (by simp [hlook])⟩
      · exact Or.inr ⟨.override a' _ _, .overrideArg hsa⟩)
    (fun _ _ iha hG => iha hG)
    (fun _ _ _ => trivial)
    G t ty h

/-- **Flagship Theorem 1c (`Ob_{1<:}` Multi-Step Type Soundness):**
No closed well-typed `Ob_{1<:}` program can ever step to a stuck state (including
message-not-understood invocations, missing-method overrides, or arithmetic type errors). -/
theorem ac96_type_soundness {a : OTerm} {A : OTy} (ht : HasType [] a A) :
    ∀ a', OStepStar a a' → ¬ Stuck a' := by
  intro a' hstar hstuck
  have ht' : HasType [] a' A := ac96_preservation_star ht hstar
  rcases ac96_progress ht' with hv | ⟨a'', hstep⟩
  · exact hstuck.1 hv
  · exact hstuck.2 a'' hstep

/-- Even though `Ob_{1<:}` is type-safe, it is non-normalizing: Abadi–Cardelli's self-invoking
diverging term `Ω = [0 = ς(self) self.0].0` has EVERY first-order type `A` in `Ob_{1<:}`! -/
theorem omega_hasType (A : OTy) : HasType [] omegaTerm A := by
  have hobj : HasType [] omegaObj (.objTy [(0, .inv, A)]) := by
    apply hasType_obj_intro
    intro l v U hl
    by_cases h0 : l = 0
    · subst h0
      cases hl
      refine ⟨.invoke (.var 0) 0, rfl, ?_⟩
      exact .invoke (v := .inv) (.var rfl) rfl rfl
    · simp [lookupField, Ne.symm h0] at hl
  exact .invoke (v := .inv) hobj rfl rfl

/-! ## Section 5: Flagship Theorem 2 — Variance & Invariance Sharpness Counterexamples -/

/-- Concrete 1D point value `[0 = ς(_) 1]` lacking label `1` (`y`). -/
def p1Val : OTerm := .obj [(0, .natLit 1)]

/-- Concrete 2D point value `[0 = ς(_) 1, 1 = ς(_) 2]`. -/
def p2Val : OTerm := .obj [(0, .natLit 1), (1, .natLit 2)]

/-- Container object type with an overridable (`inv`) 2D point and a `getY` method:
`[0 :° Point2DTy, 1 :° Nat]`. -/
def Box2DTy : OTy := .objTy [(0, .inv, Point2DTy), (1, .inv, .nat)]

/-- Container object type with an overridable (`inv`) 1D point and a `getY` method:
`[0 :° Point1DTy, 1 :° Nat]`. -/
def Box1DTy : OTy := .objTy [(0, .inv, Point1DTy), (1, .inv, .nat)]

/-- Read-only (`cov`) variant of `Box2DTy`: `[0 :+ Point2DTy, 1 :° Nat]`. -/
def Box2DCovTy : OTy := .objTy [(0, .cov, Point2DTy), (1, .inv, .nat)]

/-- Read-only (`cov`) variant of `Box1DTy`: `[0 :+ Point1DTy, 1 :° Nat]`. -/
def Box1DCovTy : OTy := .objTy [(0, .cov, Point1DTy), (1, .inv, .nat)]

/-- Write-only (`contra`) sink accepting 1D points: `[0 :- Point1DTy]`. -/
def Sink1DTy : OTy := .objTy [(0, .contra, Point1DTy)]

/-- Write-only (`contra`) sink accepting 2D points: `[0 :- Point2DTy]`. -/
def Sink2DTy : OTy := .objTy [(0, .contra, Point2DTy)]

/-- Two-method container object `[0 = ς(_) p2Val, 1 = ς(self) (self.0).1]`.
Method `1` (`getY`) relies on method `0` (`p`) returning a 2D point supporting label `1`. -/
def boxObj2D : OTerm :=
  .obj [(0, p2Val), (1, .invoke (.invoke (.var 0) 0) 1)]

/-- Abadi–Cardelli covariant-override attack program `(boxObj2D.0 ⇐ ς(_) p1Val).1`:
overrides `p` with a 1D point lacking `y`, then invokes `getY` (`1`). -/
def covInvBadProg : OTerm :=
  .invoke (.override boxObj2D 0 (shift1 p1Val)) 1

/-- `p1Val` has type `Point1DTy` in `Ob_{1<:}`. -/
theorem p1Val_hasType (Γ : Ctx) : HasType Γ p1Val Point1DTy := by
  apply hasType_obj_intro
  intro l v U hl
  by_cases h0 : l = 0
  · subst h0
    cases hl
    exact ⟨.natLit 1, rfl, .natLit _ 1⟩
  · simp [lookupField, Ne.symm h0] at hl

/-- `p2Val` has type `Point2DTy` in `Ob_{1<:}`. -/
theorem p2Val_hasType (Γ : Ctx) : HasType Γ p2Val Point2DTy := by
  apply hasType_obj_intro
  intro l v U hl
  by_cases h0 : l = 0
  · subst h0
    cases hl
    exact ⟨.natLit 1, rfl, .natLit _ 1⟩
  · by_cases h1 : l = 1
    · subst h1
      cases hl
      exact ⟨.natLit 2, rfl, .natLit _ 2⟩
    · simp [lookupField, Ne.symm h0, Ne.symm h1] at hl

/-- `boxObj2D` has type `Box2DTy` in genuine `Ob_{1<:}`. -/
theorem boxObj2D_hasType : HasType [] boxObj2D Box2DTy := by
  apply hasType_obj_intro
  intro l v U hl
  by_cases h0 : l = 0
  · subst h0
    cases hl
    exact ⟨p2Val, rfl, p2Val_hasType _⟩
  · by_cases h1 : l = 1
    · subst h1
      cases hl
      refine ⟨.invoke (.invoke (.var 0) 0) 1, rfl, ?_⟩
      have hp : HasType [Box2DTy] (.invoke (.var 0) 0) Point2DTy :=
        .invoke (v := .inv) (.var rfl) rfl rfl
      exact .invoke (v := .inv) hp rfl rfl
    · simp [lookupField, Ne.symm h0, Ne.symm h1] at hl

/-- Operational crash trace of `covInvBadProg`: reduces in 3 deterministic steps to
`.invoke p1Val 1`, which is a genuine Message-Not-Understood `Stuck` state. -/
theorem covInvBadProg_steps_to_stuck :
    OStepStar covInvBadProg (.invoke p1Val 1) ∧ Stuck (.invoke p1Val 1) := by
  have heval : evalFuel 3 covInvBadProg = .invoke p1Val 1 := rfl
  refine ⟨?_, stuck_invoke_missing [(0, .natLit 1)] 1 rfl⟩
  rw [← heval]
  exact evalFuel_sound 3 covInvBadProg

/-- In genuine `Ob_{1<:}`, `covInvBadProg` is untypable at EVERY type `A` (immediate
consequence of `ac96_type_soundness`). -/
theorem covInvBadProg_untypable_in_ac96 : ∀ A, ¬ HasType [] covInvBadProg A := by
  intro A ht
  exact ac96_type_soundness ht (.invoke p1Val 1) covInvBadProg_steps_to_stuck.1
    covInvBadProg_steps_to_stuck.2

/-- Genuine `Ob_{1<:}` rejects `Box2DTy <: Box1DTy` because method `0` is invariant (`°`),
while permitting read-only `Box2DCovTy <: Box1DCovTy` and write-only `Sink1DTy <: Sink2DTy`. -/
theorem ac96_box_variance_decisions :
    ¬ Sub Box2DTy Box1DTy ∧
    Sub Box2DTy Box2DCovTy ∧
    Sub Box2DCovTy Box1DCovTy ∧
    Sub Sink1DTy Sink2DTy := by
  decide

/-! ### Unsafe Variant 1: Allowing Covariant Depth Subtyping on Invariant (`inv`) Methods -/

mutual
  /-- Unsound subtyping variant allowing covariant depth subtyping on `inv` (`°`) fields
  (dropping the reverse `Sub B A` obligation from `invInv`). -/
  inductive SubCovInv : OTy → OTy → Prop
    | top (A : OTy) : SubCovInv A .top
    | refl (A : OTy) : SubCovInv A A
    | trans {A B C : OTy} : SubCovInv A B → SubCovInv B C → SubCovInv A C
    | obj {sigA sigB : List (Label × Variance × OTy)} :
        (∀ l vB TB, lookupField sigB l = some (vB, TB) →
          HasMatchingFieldCovInv sigA l vB TB) →
        SubCovInv (.objTy sigA) (.objTy sigB)

  /-- Matching-field witness for `SubCovInv`. -/
  inductive HasMatchingFieldCovInv :
      List (Label × Variance × OTy) → Label → Variance → OTy → Prop
    | mk {sigA : List (Label × Variance × OTy)} {l : Label}
        {vA vB : Variance} {TA TB : OTy} :
        lookupField sigA l = some (vA, TA) →
        FieldSubCovInv vA TA vB TB →
        HasMatchingFieldCovInv sigA l vB TB

  /-- Field subtyping with unsound covariant `inv` (`invCovUnsafe : SubCovInv A B →
  FieldSubCovInv .inv A .inv B`). -/
  inductive FieldSubCovInv : Variance → OTy → Variance → OTy → Prop
    | invCovUnsafe {A B : OTy} : SubCovInv A B → FieldSubCovInv .inv A .inv B
    | invCov {A B : OTy} : SubCovInv A B → FieldSubCovInv .inv A .cov B
    | invContra {A B : OTy} : SubCovInv B A → FieldSubCovInv .inv A .contra B
    | covCov {A B : OTy} : SubCovInv A B → FieldSubCovInv .cov A .cov B
    | contraContra {A B : OTy} : SubCovInv B A → FieldSubCovInv .contra A .contra B
end

/-- Every sound `Sub` judgment embeds into `SubCovInv`. -/
theorem sub_to_subCovInv {A B : OTy} (h : Sub A B) : SubCovInv A B := by
  exact @AC96FirstOrderSubtypingCore.Sub.rec
    (motive_1 := fun X Y _ => SubCovInv X Y)
    (motive_2 := fun sigA l vB TB _ => HasMatchingFieldCovInv sigA l vB TB)
    (motive_3 := fun vA TA vB TB _ => FieldSubCovInv vA TA vB TB)
    (fun X => .top X)
    (fun X => .refl X)
    (fun _ _ ih1 ih2 => .trans ih1 ih2)
    (fun _ ih => .obj ih)
    (fun hlA _ ih => .mk hlA ih)
    (fun _ _ ih1 _ => .invCovUnsafe ih1)
    (fun _ ih => .invCov ih)
    (fun _ ih => .invContra ih)
    (fun _ ih => .covCov ih)
    (fun _ ih => .contraContra ih)
    A B h

mutual
  /-- Typing judgment using the unsound `SubCovInv` subtyping relation. -/
  inductive HasTypeCovInv : Ctx → OTerm → OTy → Prop
    | var {Γ : Ctx} {n : Nat} {A : OTy} :
        Γ[n]? = some A → HasTypeCovInv Γ (.var n) A
    | natLit (Γ : Ctx) (k : Nat) : HasTypeCovInv Γ (.natLit k) .nat
    | add {Γ : Ctx} {a b : OTerm} :
        HasTypeCovInv Γ a .nat → HasTypeCovInv Γ b .nat → HasTypeCovInv Γ (.add a b) .nat
    | pred {Γ : Ctx} {a : OTerm} :
        HasTypeCovInv Γ a .nat → HasTypeCovInv Γ (.pred a) .nat
    | mul {Γ : Ctx} {a b : OTerm} :
        HasTypeCovInv Γ a .nat → HasTypeCovInv Γ b .nat → HasTypeCovInv Γ (.mul a b) .nat
    | ifZero {Γ : Ctx} {c t e : OTerm} {A : OTy} :
        HasTypeCovInv Γ c .nat → HasTypeCovInv Γ t A → HasTypeCovInv Γ e A →
        HasTypeCovInv Γ (.ifZero c t e) A
    | obj {Γ : Ctx} {sig : List (Label × Variance × OTy)}
        {ms : List (Label × OTerm)} :
        (∀ l v U, lookupField sig l = some (v, U) →
          HasTypedMethodCovInv Γ sig ms l U) →
        HasTypeCovInv Γ (.obj ms) (.objTy sig)
    | invoke {Γ : Ctx} {a : OTerm} {sig : List (Label × Variance × OTy)}
        {l : Label} {v : Variance} {T : OTy} :
        HasTypeCovInv Γ a (.objTy sig) →
        lookupField sig l = some (v, T) →
        v.allowsRead = true →
        HasTypeCovInv Γ (.invoke a l) T
    | override {Γ : Ctx} {a b : OTerm} {sig : List (Label × Variance × OTy)}
        {l : Label} {v : Variance} {T : OTy} :
        HasTypeCovInv Γ a (.objTy sig) →
        lookupField sig l = some (v, T) →
        v.allowsWrite = true →
        HasTypeCovInv (.objTy sig :: Γ) b T →
        HasTypeCovInv Γ (.override a l b) (.objTy sig)
    | sub {Γ : Ctx} {a : OTerm} {A B : OTy} :
        HasTypeCovInv Γ a A → SubCovInv A B → HasTypeCovInv Γ a B

  /-- Method-typing helper for `HasTypeCovInv`. -/
  inductive HasTypedMethodCovInv :
      Ctx → List (Label × Variance × OTy) → List (Label × OTerm) → Label → OTy → Prop
    | mk {Γ : Ctx} {sig : List (Label × Variance × OTy)}
        {ms : List (Label × OTerm)} {l : Label} {b : OTerm} {U : OTy} :
        lookupMethod ms l = some b →
        HasTypeCovInv (.objTy sig :: Γ) b U →
        HasTypedMethodCovInv Γ sig ms l U
end

/-- Every sound `HasType` derivation embeds into `HasTypeCovInv`. -/
theorem hasType_to_hasTypeCovInv {Γ : Ctx} {a : OTerm} {A : OTy} (h : HasType Γ a A) :
    HasTypeCovInv Γ a A := by
  exact @HasType.rec
    (motive_1 := fun G t T _ => HasTypeCovInv G t T)
    (motive_2 := fun G sig ms l U _ => HasTypedMethodCovInv G sig ms l U)
    (fun hv => .var hv)
    (fun G k => .natLit G k)
    (fun _ _ iha ihb => .add iha ihb)
    (fun _ iha => .pred iha)
    (fun _ _ iha ihb => .mul iha ihb)
    (fun _ _ _ ihc iht ihe => .ifZero ihc iht ihe)
    (fun _ ih => .obj ih)
    (fun _ hl hr iha => .invoke iha hl hr)
    (fun _ hl hw _ iha ihb => .override iha hl hw ihb)
    (fun _ hsub iha => .sub iha (sub_to_subCovInv hsub))
    (fun hm _ ihb => .mk hm ihb)
    Γ a A h

/-- Under `SubCovInv`, `Box2DTy` becomes an unsound subtype of `Box1DTy`. -/
theorem subCovInv_box2D_box1D : SubCovInv Box2DTy Box1DTy := by
  apply SubCovInv.obj
  intro l vB TB hlB
  by_cases h0 : l = 0
  · subst h0
    cases hlB
    refine .mk (vA := .inv) (TA := Point2DTy) rfl ?_
    exact .invCovUnsafe (sub_to_subCovInv (by decide : Sub Point2DTy Point1DTy))
  · by_cases h1 : l = 1
    · subst h1
      cases hlB
      exact .mk (vA := .inv) (TA := .nat) rfl (.invCovUnsafe (.refl .nat))
    · simp [lookupField, Ne.symm h0, Ne.symm h1] at hlB

/-- **Flagship Theorem 2a (Abadi–Cardelli Covariant-Override Unsoundness Sharpness):**
Allowing covariant depth subtyping on overridable (`inv`) methods renders `Ob_{1<:}` unsound:
`covInvBadProg` is closed and well-typed at `Nat` under `HasTypeCovInv`, yet steps in 3 steps
to the Message-Not-Understood stuck state `.invoke p1Val 1`, while genuine `Ob_{1<:}` rejects
`covInvBadProg` at every type. -/
theorem ac96_covariant_override_unsound :
    HasTypeCovInv [] covInvBadProg .nat ∧
    OStepStar covInvBadProg (.invoke p1Val 1) ∧
    Stuck (.invoke p1Val 1) ∧
    (∀ A, ¬ HasType [] covInvBadProg A) := by
  have hbox1 : HasTypeCovInv [] boxObj2D Box1DTy :=
    .sub (hasType_to_hasTypeCovInv boxObj2D_hasType) subCovInv_box2D_box1D
  have hp1Shift : HasTypeCovInv [Box1DTy] (shift1 p1Val) Point1DTy :=
    hasType_to_hasTypeCovInv (hasType_shift1 (p1Val_hasType []))
  have hov : HasTypeCovInv [] (.override boxObj2D 0 (shift1 p1Val)) Box1DTy :=
    .override (v := .inv) hbox1 rfl rfl hp1Shift
  have hprog : HasTypeCovInv [] covInvBadProg .nat :=
    .invoke (v := .inv) hov rfl rfl
  exact ⟨hprog, covInvBadProg_steps_to_stuck.1, covInvBadProg_steps_to_stuck.2,
    covInvBadProg_untypable_in_ac96⟩

/-! ### Unsafe Variant 2: Relaxing Read/Write Guards on `cov` (`+`) and `contra` (`-`) -/

/-- Unsound typing rule lifting `HasType` with one extra rule permitting override on `cov` (`+`)
fields (`overrideCovUnsafe`). -/
inductive HasTypeCovWrite : Ctx → OTerm → OTy → Prop
  | ofSound {Γ : Ctx} {a : OTerm} {A : OTy} :
      HasType Γ a A → HasTypeCovWrite Γ a A
  | overrideCovUnsafe {Γ : Ctx} {a b : OTerm} {sig : List (Label × Variance × OTy)}
      {l : Label} {T : OTy} :
      HasTypeCovWrite Γ a (.objTy sig) →
      lookupField sig l = some (.cov, T) →
      HasTypeCovWrite (.objTy sig :: Γ) b T →
      HasTypeCovWrite Γ (.override a l b) (.objTy sig)
  | invoke {Γ : Ctx} {a : OTerm} {sig : List (Label × Variance × OTy)}
      {l : Label} {v : Variance} {T : OTy} :
      HasTypeCovWrite Γ a (.objTy sig) →
      lookupField sig l = some (v, T) →
      v.allowsRead = true →
      HasTypeCovWrite Γ (.invoke a l) T

/-- **Flagship Theorem 2b (Covariant Write-Prohibition Sharpness):**
Permitting override on covariant (`+`) fields breaks soundness via the same `covInvBadProg`
using the completely valid `Ob_{1<:}` subtyping `Box2DTy <: Box1DCovTy`. -/
theorem ac96_cov_write_unsound :
    HasTypeCovWrite [] covInvBadProg .nat ∧
    OStepStar covInvBadProg (.invoke p1Val 1) ∧
    Stuck (.invoke p1Val 1) ∧
    (∀ A, ¬ HasType [] covInvBadProg A) := by
  have hsub : Sub Box2DTy Box1DCovTy := by decide
  have hboxCov : HasTypeCovWrite [] boxObj2D Box1DCovTy :=
    .ofSound (.sub boxObj2D_hasType hsub)
  have hp1 : HasTypeCovWrite [Box1DCovTy] (shift1 p1Val) Point1DTy :=
    .ofSound (hasType_shift1 (p1Val_hasType []))
  have hov : HasTypeCovWrite [] (.override boxObj2D 0 (shift1 p1Val)) Box1DCovTy :=
    .overrideCovUnsafe hboxCov rfl hp1
  have hprog : HasTypeCovWrite [] covInvBadProg .nat :=
    .invoke (v := .inv) hov rfl rfl
  exact ⟨hprog, covInvBadProg_steps_to_stuck.1, covInvBadProg_steps_to_stuck.2,
    covInvBadProg_untypable_in_ac96⟩

/-- Unsound typing rule lifting `HasType` with one extra rule permitting invocation on `contra`
(`-`) fields (`invokeContraUnsafe`). -/
inductive HasTypeContraRead : Ctx → OTerm → OTy → Prop
  | ofSound {Γ : Ctx} {a : OTerm} {A : OTy} :
      HasType Γ a A → HasTypeContraRead Γ a A
  | invokeContraUnsafe {Γ : Ctx} {a : OTerm} {sig : List (Label × Variance × OTy)}
      {l : Label} {T : OTy} :
      HasTypeContraRead Γ a (.objTy sig) →
      lookupField sig l = some (.contra, T) →
      HasTypeContraRead Γ (.invoke a l) T
  | invoke {Γ : Ctx} {a : OTerm} {sig : List (Label × Variance × OTy)}
      {l : Label} {v : Variance} {T : OTy} :
      HasTypeContraRead Γ a (.objTy sig) →
      lookupField sig l = some (v, T) →
      v.allowsRead = true →
      HasTypeContraRead Γ (.invoke a l) T

/-- Contravariant-read attack program: stores `p1Val` in a `[0 :- Point1DTy]` sink, subsumes
the sink to `[0 :- Point2DTy]`, illegally invokes `0` expecting `Point2DTy`, and invokes `1`. -/
def contraReadBadProg : OTerm :=
  .invoke (.invoke (.obj [(0, p1Val)]) 0) 1

/-- Operational crash trace of `contraReadBadProg`: steps in 1 step to `.invoke p1Val 1`. -/
theorem contraReadBadProg_steps_to_stuck :
    OStepStar contraReadBadProg (.invoke p1Val 1) ∧ Stuck (.invoke p1Val 1) := by
  have heval : evalFuel 1 contraReadBadProg = .invoke p1Val 1 := rfl
  refine ⟨?_, stuck_invoke_missing [(0, .natLit 1)] 1 rfl⟩
  rw [← heval]
  exact evalFuel_sound 1 contraReadBadProg

/-- **Flagship Theorem 2c (Contravariant Read-Prohibition Sharpness):**
Permitting invocation on contravariant (`-`) fields breaks soundness: `contraReadBadProg`
is well-typed at `Nat` under `HasTypeContraRead`, steps to `Stuck (.invoke p1Val 1)`, and
is rejected at every type in genuine `Ob_{1<:}`. -/
theorem ac96_contra_read_unsound :
    HasTypeContraRead [] contraReadBadProg .nat ∧
    OStepStar contraReadBadProg (.invoke p1Val 1) ∧
    Stuck (.invoke p1Val 1) ∧
    (∀ A, ¬ HasType [] contraReadBadProg A) := by
  have hsink1 : HasType [] (.obj [(0, p1Val)]) Sink1DTy := by
    apply hasType_obj_intro
    intro l v U hl
    by_cases h0 : l = 0
    · subst h0
      cases hl
      exact ⟨p1Val, rfl, p1Val_hasType _⟩
    · simp [lookupField, Ne.symm h0] at hl
  have hsink2 : HasType [] (.obj [(0, p1Val)]) Sink2DTy :=
    .sub hsink1 (by decide : Sub Sink1DTy Sink2DTy)
  have hbadP2 : HasTypeContraRead [] (.invoke (.obj [(0, p1Val)]) 0) Point2DTy :=
    .invokeContraUnsafe (.ofSound hsink2) rfl
  have hprog : HasTypeContraRead [] contraReadBadProg .nat :=
    .invoke (v := .inv) hbadP2 rfl rfl
  refine ⟨hprog, contraReadBadProg_steps_to_stuck.1, contraReadBadProg_steps_to_stuck.2, ?_⟩
  intro A ht
  exact ac96_type_soundness ht (.invoke p1Val 1) contraReadBadProg_steps_to_stuck.1
    contraReadBadProg_steps_to_stuck.2

/-! ## Section 6: Flagship Theorem 3 — Concrete Verified Object Patterns -/

/-- 2D point type with a computed coordinate-sum method `[0 :° Nat, 1 :° Nat, 2 :° Nat]`. -/
def Point2DSumTy : OTy := .objTy [(0, .inv, .nat), (1, .inv, .nat), (2, .inv, .nat)]

/-- Concrete 2D point object `[x = 3, y = 4, sum = self.x + self.y]`. -/
def point2DSumObj : OTerm :=
  .obj [(0, .natLit 3), (1, .natLit 4),
        (2, .add (.invoke (.var 0) 0) (.invoke (.var 0) 1))]

/-- `point2DSumObj` has type `Point2DSumTy` and (by width subtyping) `Point1DTy`. -/
theorem point2DSumObj_hasType :
    HasType [] point2DSumObj Point2DSumTy ∧ HasType [] point2DSumObj Point1DTy := by
  have h : HasType [] point2DSumObj Point2DSumTy := by
    apply hasType_obj_intro
    intro l v U hl
    by_cases h0 : l = 0
    · subst h0
      cases hl
      exact ⟨.natLit 3, rfl, .natLit _ 3⟩
    · by_cases h1 : l = 1
      · subst h1
        cases hl
        exact ⟨.natLit 4, rfl, .natLit _ 4⟩
      · by_cases h2 : l = 2
        · subst h2
          cases hl
          refine ⟨.add (.invoke (.var 0) 0) (.invoke (.var 0) 1), rfl, ?_⟩
          exact .add
            (.invoke (v := .inv) (.var rfl) rfl rfl)
            (.invoke (v := .inv) (.var rfl) rfl rfl)
        · simp [lookupField, Ne.symm h0, Ne.symm h1, Ne.symm h2] at hl
  exact ⟨h, .sub h (by decide : Sub Point2DSumTy Point1DTy)⟩

/-- First-order functional counter type `[val :° Nat, next :° Nat]`. -/
def CounterTy : OTy := .objTy [(0, .inv, .nat), (1, .inv, .nat)]

/-- Initial functional counter `[val = 0, next = self.val + 1]`. -/
def counter0 : OTerm :=
  .obj [(0, .natLit 0), (1, .add (.invoke (.var 0) 0) (.natLit 1))]

/-- Functional increment combinator overriding `val` with `c.next` (`c.0 ⇐ ς(_) c.1`). -/
def incCounter (c : OTerm) : OTerm :=
  .override c 0 (shift1 (.invoke c 1))

/-- `counter0` has type `CounterTy`, and `incCounter` preserves `CounterTy`. -/
theorem counter_hasType :
    HasType [] counter0 CounterTy ∧
    (∀ c, HasType [] c CounterTy → HasType [] (incCounter c) CounterTy) := by
  refine ⟨?_, ?_⟩
  · apply hasType_obj_intro
    intro l v U hl
    by_cases h0 : l = 0
    · subst h0
      cases hl
      exact ⟨.natLit 0, rfl, .natLit _ 0⟩
    · by_cases h1 : l = 1
      · subst h1
        cases hl
        refine ⟨.add (.invoke (.var 0) 0) (.natLit 1), rfl, ?_⟩
        exact .add (.invoke (v := .inv) (.var rfl) rfl rfl) (.natLit _ 1)
      · simp [lookupField, Ne.symm h0, Ne.symm h1] at hl
  · intro c hc
    have hnext : HasType [] (.invoke c 1) .nat :=
      .invoke (v := .inv) hc rfl rfl
    exact .override (v := .inv) hc rfl rfl (hasType_shift1 hnext)

/-- Untyped self-returning counter `[val = 0, inc = ς(s) (s.val ⇐ ς(_) (s.val + 1))]`
(demonstrating self-returning methods in the untyped `ς`-calculus). -/
def untypedCounter : OTerm :=
  .obj [(0, .natLit 0),
        (1, .override (.var 0) 0 (.add (.invoke (.var 1) 0) (.natLit 1)))]

/-- Rectangle object type `[w :° Nat, h :° Nat, area :° Nat]` showcasing dynamic dispatch. -/
def RectTy : OTy := .objTy [(0, .inv, .nat), (1, .inv, .nat), (2, .inv, .nat)]

/-- Concrete rectangle `[w = 3, h = 4, area = self.w * self.h]`. -/
def rectObj : OTerm :=
  .obj [(0, .natLit 3), (1, .natLit 4),
        (2, .mul (.invoke (.var 0) 0) (.invoke (.var 0) 1))]

/-- `rectObj` has type `RectTy`. -/
theorem rectObj_hasType : HasType [] rectObj RectTy := by
  apply hasType_obj_intro
  intro l v U hl
  by_cases h0 : l = 0
  · subst h0
    cases hl
    exact ⟨.natLit 3, rfl, .natLit _ 3⟩
  · by_cases h1 : l = 1
    · subst h1
      cases hl
      exact ⟨.natLit 4, rfl, .natLit _ 4⟩
    · by_cases h2 : l = 2
      · subst h2
        cases hl
        refine ⟨.mul (.invoke (.var 0) 0) (.invoke (.var 0) 1), rfl, ?_⟩
        exact .mul
          (.invoke (v := .inv) (.var rfl) rfl rfl)
          (.invoke (v := .inv) (.var rfl) rfl rfl)
      · simp [lookupField, Ne.symm h0, Ne.symm h1, Ne.symm h2] at hl

/-- First-order object type `[n :° Nat, rec :° Nat]` for self-referential recursive objects
such as `doubleObj` and `factObj` (requires NO recursive types `μ(X)`). -/
def RecNatObjTy : OTy := .objTy [(0, .inv, .nat), (1, .inv, .nat)]

/-- Self-referential doubling object `[n = 0, dbl = ς(s) ifZero s.n then 0 else 2 + (s.n ⇐ pred s.n).dbl]`. -/
def doubleObj : OTerm :=
  .obj [(0, .natLit 0),
        (1, .ifZero (.invoke (.var 0) 0)
              (.natLit 0)
              (.add (.natLit 2)
                (.invoke (.override (.var 0) 0 (.pred (.invoke (.var 1) 0))) 1)))]

/-- Self-referential factorial object `[n = 0, fact = ς(s) ifZero s.n then 1 else s.n * (s.n ⇐ pred s.n).fact]`. -/
def factObj : OTerm :=
  .obj [(0, .natLit 0),
        (1, .ifZero (.invoke (.var 0) 0)
              (.natLit 1)
              (.mul (.invoke (.var 0) 0)
                (.invoke (.override (.var 0) 0 (.pred (.invoke (.var 1) 0))) 1)))]

/-- Both `doubleObj` and `factObj` are well-typed at the finite first-order type
`RecNatObjTy = [0 :° Nat, 1 :° Nat]` in `Ob_{1<:}`. -/
theorem doubleObj_and_factObj_hasType :
    HasType [] doubleObj RecNatObjTy ∧ HasType [] factObj RecNatObjTy := by
  have hrecStep : HasType [RecNatObjTy]
      (.invoke (.override (.var 0) 0 (.pred (.invoke (.var 1) 0))) 1) .nat := by
    have hpred : HasType [RecNatObjTy, RecNatObjTy] (.pred (.invoke (.var 1) 0)) .nat :=
      .pred (.invoke (v := .inv) (.var rfl) rfl rfl)
    have hov : HasType [RecNatObjTy]
        (.override (.var 0) 0 (.pred (.invoke (.var 1) 0))) RecNatObjTy :=
      .override (v := .inv) (.var rfl) rfl rfl hpred
    exact .invoke (v := .inv) hov rfl rfl
  refine ⟨?_, ?_⟩
  · apply hasType_obj_intro
    intro l v U hl
    by_cases h0 : l = 0
    · subst h0
      cases hl
      exact ⟨.natLit 0, rfl, .natLit _ 0⟩
    · by_cases h1 : l = 1
      · subst h1
        cases hl
        refine ⟨_, rfl, ?_⟩
        exact .ifZero
          (.invoke (v := .inv) (.var rfl) rfl rfl)
          (.natLit _ 0)
          (.add (.natLit _ 2) hrecStep)
      · simp [lookupField, Ne.symm h0, Ne.symm h1] at hl
  · apply hasType_obj_intro
    intro l v U hl
    by_cases h0 : l = 0
    · subst h0
      cases hl
      exact ⟨.natLit 0, rfl, .natLit _ 0⟩
    · by_cases h1 : l = 1
      · subst h1
        cases hl
        refine ⟨_, rfl, ?_⟩
        exact .ifZero
          (.invoke (v := .inv) (.var rfl) rfl rfl)
          (.natLit _ 1)
          (.mul (.invoke (v := .inv) (.var rfl) rfl rfl) hrecStep)
      · simp [lookupField, Ne.symm h0, Ne.symm h1] at hl

/-- **Flagship Theorem 3 (Kernel-Verified Object Execution Traces):**
Verified `rfl`/`decide` witnesses for 1D/2D `Point` dynamic dispatch, functional `Counter`,
untyped self-returning counter, `Rect` dynamic dispatch after field and method override,
and self-referential `Doubler(6) = 12` and `Factorial(5) = 120`, together with their
corresponding `OStepStar` reduction proofs. -/
theorem ac96_verified_object_patterns :
    evalFuel 20 (.invoke point2DSumObj 2) = .natLit 7 ∧
    evalFuel 20 (.invoke (.override point2DSumObj 0 (.natLit 10)) 2) = .natLit 14 ∧
    evalFuel 30 (.invoke (incCounter (incCounter counter0)) 0) = .natLit 2 ∧
    evalFuel 30 (.invoke (.invoke (.invoke untypedCounter 1) 1) 0) = .natLit 2 ∧
    evalFuel 20 (.invoke rectObj 2) = .natLit 12 ∧
    evalFuel 20 (.invoke (.override rectObj 0 (.natLit 10)) 2) = .natLit 40 ∧
    evalFuel 20 (.invoke (.override rectObj 2 (.add (.invoke (.var 0) 0) (.invoke (.var 0) 1))) 2) =
      .natLit 7 ∧
    evalFuel 120 (.invoke (.override doubleObj 0 (.natLit 6)) 1) = .natLit 12 ∧
    evalFuel 160 (.invoke (.override factObj 0 (.natLit 5)) 1) = .natLit 120 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Multi-step `OStepStar` lifting of the verified factorial trace:
`(factObj.0 ⇐ ς(_) 5).1 ↦* 120`, well-typed at `Nat` in `Ob_{1<:}`. -/
theorem factObj_five_eval_and_typed :
    HasType [] (.invoke (.override factObj 0 (.natLit 5)) 1) .nat ∧
    OStepStar (.invoke (.override factObj 0 (.natLit 5)) 1) (.natLit 120) := by
  refine ⟨?_, ?_⟩
  · have hov : HasType [] (.override factObj 0 (.natLit 5)) RecNatObjTy :=
      .override (v := .inv) doubleObj_and_factObj_hasType.2 rfl rfl (.natLit _ 5)
    exact .invoke (v := .inv) hov rfl rfl
  · have h := ac96_verified_object_patterns.2.2.2.2.2.2.2.2
    rw [← h]
    exact evalFuel_sound 160 (.invoke (.override factObj 0 (.natLit 5)) 1)

end PNP.AC96SoundnessVarianceSharpnessTheorem
