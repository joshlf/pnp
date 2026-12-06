/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PP03AlgebraicOpAndGenericEffectCore

set_option autoImplicit false

/-!
# Equational Effect Theories, Free Models, Combinations, and Deep Handlers

This module builds on `PNP.PP03AlgebraicOpAndGenericEffectCore` to formalize equational
effect theories (Plotkin & Power 2003, `doi:10.1023/a:1023064908962`), their free-model
quotient monads, combinations of effect theories via sum and tensor (Hyland, Plotkin, &
Power 2006), and deep effect handlers (Plotkin & Pretnar 2009, 2013).

## Contents

1. **Equational Effect Theories & Free-Model Quotient Monad (`EffTheory`, `FreeTheory`):**
   Represents equations `EffEq Sig` with arbitrary (possibly infinite) variable contexts
   `Var : Type`, takes the congruence closure `TheoryEq T` under substitution and operation
   contexts, proves `FreeTheory T` is a lawful strong monad (`PPMonad`), and proves both
   the `Sig`-algebra universal property (`freeTheory_evalModel_unique`,
   `freeTheory_algHom_equiv`) and the monad-morphism universal property
   (`freeTheory_monadHom_unique`).
2. **Combining Effects — Sum & Tensor of Theories (`EffSig.sum`, `EffTheory.sum`,
   `EffTheory.tensor`):**
   Defines disjoint signature sums with injective monad embeddings `inL`, `inR`, proves
   the coproduct universal property `free_sum_coproduct`, constructs the sum (non-interacting)
   and tensor (commuting) of equational theories, proves the tensor commutation law
   (`tensor_commutes`), and establishes exact model characterizations for both sum
   (`sum_model_equiv`) and tensor (`tensor_model_equiv`).
3. **Deep Effect Handlers (`Handler`, `TheoryHandler`):**
   Defines deep handlers with return and operation clauses, proves their exact bijection
   with `Sig`-algebras plus return maps (`pp03_handler_equiv_algebra`), and proves the
   **Handler Fusion / Homomorphism Theorem** (`pp03_handler_homomorphism`,
   `pp03_theoryHandler_homomorphism`) showing how deep handlers commute with monadic `bind`
   by fusing continuations into the return clause.

## Historical Credit and Prior Art

- **Plotkin & Power (2001, 2002, 2003, `doi:10.1023/a:1023064908962`):** Equational
  presentations of computational effects and free-model monads.
- **Hyland, Plotkin, & Power (2006):** Combining algebraic effects via the sum and tensor
  of Lawvere theories.
- **Plotkin & Pretnar (2009, 2013), Bauer & Pretnar (Eff):** Deep algebraic effect handlers
  interpreted as `Sig`-algebra homomorphisms from free models.
-/

namespace PNP.PP03FreeModelAndHandlerCore

open PNP.PP03AlgebraicOpAndGenericEffectCore

/-! ## Section 1: Equational Effect Theories and Congruence Closure -/

/-- A single equational axiom over signature `Sig`: two open operation trees over a variable
context `Var : Type` (which may be infinite, as in `get-get` for global state). -/
structure EffEq (Sig : EffSig) where
  /- Context of free variables appearing in the equation. -/
  Var : Type
  /- Left-hand side term. -/
  lhs : Free Sig Var
  /- Right-hand side term. -/
  rhs : Free Sig Var

/-- An **equational effect theory** over signature `Sig`: an indexed family of equations. -/
structure EffTheory (Sig : EffSig) where
  /- Index type for the axioms of the theory. -/
  Idx : Type
  /- Axiom family. -/
  eqs : Idx → EffEq Sig

/-- Congruence closure of an equational effect theory `T` on `Free Sig X` under reflexivity,
symmetry, transitivity, arbitrary substitution instances, and operation contexts. -/
inductive TheoryEq {Sig : EffSig} (T : EffTheory Sig) {X : Type} :
    Free Sig X → Free Sig X → Prop where
  /- Reflexivity. -/
  | refl (t : Free Sig X) : TheoryEq T t t
  /- Symmetry. -/
  | symm {t₁ t₂ : Free Sig X} : TheoryEq T t₁ t₂ → TheoryEq T t₂ t₁
  /- Transitivity. -/
  | trans {t₁ t₂ t₃ : Free Sig X} : TheoryEq T t₁ t₂ → TheoryEq T t₂ t₃ → TheoryEq T t₁ t₃
  /- Substitution instance of an axiom of `T`. -/
  | axiom_inst (i : T.Idx) (ρ : (T.eqs i).Var → Free Sig X) :
      TheoryEq T ((T.eqs i).lhs.bind ρ) ((T.eqs i).rhs.bind ρ)
  /- Congruence under every signature operation `σ`. -/
  | cong (σ : Sig.Op) (p : Sig.Param σ) {k₁ k₂ : Sig.Arity σ → Free Sig X} :
      (∀ a : Sig.Arity σ, TheoryEq T (k₁ a) (k₂ a)) →
      TheoryEq T (.op σ p k₁) (.op σ p k₂)

/-- Substitution (`Free.bind`) preserves `TheoryEq` in its left argument. -/
theorem theoryEq_bind_left {Sig : EffSig} {T : EffTheory Sig} {X Y : Type}
    {t₁ t₂ : Free Sig X} (h : TheoryEq T t₁ t₂) (f : X → Free Sig Y) :
    TheoryEq T (t₁.bind f) (t₂.bind f) := by
  induction h with
  | refl t => exact TheoryEq.refl (t.bind f)
  | symm _ ih => exact TheoryEq.symm ih
  | trans _ _ ih₁ ih₂ => exact TheoryEq.trans ih₁ ih₂
  | axiom_inst i ρ =>
    rw [Free.bind_assoc, Free.bind_assoc]
    exact TheoryEq.axiom_inst i (fun v => (ρ v).bind f)
  | cong σ p _ ih =>
    exact TheoryEq.cong σ p ih

/-- Substitution (`Free.bind`) preserves `TheoryEq` in its right argument. -/
theorem theoryEq_bind_right {Sig : EffSig} {T : EffTheory Sig} {X Y : Type}
    (t : Free Sig X) {f₁ f₂ : X → Free Sig Y} (h : ∀ x, TheoryEq T (f₁ x) (f₂ x)) :
    TheoryEq T (t.bind f₁) (t.bind f₂) := by
  induction t with
  | pure x => exact h x
  | op σ p k ih => exact TheoryEq.cong σ p ih

/-- The setoid on `Free Sig X` induced by the equational congruence `TheoryEq T`. -/
def theorySetoid {Sig : EffSig} (T : EffTheory Sig) (X : Type) : Setoid (Free Sig X) where
  r := TheoryEq T
  iseqv := ⟨TheoryEq.refl, TheoryEq.symm, TheoryEq.trans⟩

/-- The **free model** (quotient monad carrier) `FreeTheory T X := Free Sig X / TheoryEq T`. -/
def FreeTheory {Sig : EffSig} (T : EffTheory Sig) (X : Type) : Type :=
  Quotient (theorySetoid T X)

namespace FreeTheory

variable {Sig : EffSig}

/-- Quotient projection from `Free Sig X` to `FreeTheory T X`. -/
def mk (T : EffTheory Sig) {X : Type} (t : Free Sig X) : FreeTheory T X :=
  Quotient.mk (theorySetoid T X) t

/-- Two terms become equal in `FreeTheory T X` iff they are related by `TheoryEq T`. -/
theorem mk_eq_iff {T : EffTheory Sig} {X : Type} {t₁ t₂ : Free Sig X} :
    mk T t₁ = mk T t₂ ↔ TheoryEq T t₁ t₂ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Re-projecting a chosen representative `Quotient.out q` recovers `q`. -/
theorem mk_out (T : EffTheory Sig) {X : Type} (q : FreeTheory T X) :
    mk T (Quotient.out q) = q :=
  Quotient.out_eq q

/-- Pure return element in `FreeTheory T X`. -/
def qPure (T : EffTheory Sig) {X : Type} (x : X) : FreeTheory T X :=
  mk T (.pure x)

/-- Signature operation lifted to the quotient `FreeTheory T X`. -/
noncomputable def qOp (T : EffTheory Sig) {X : Type}
    (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → FreeTheory T X) : FreeTheory T X :=
  mk T (.op σ p (fun a => Quotient.out (k a)))

/-- `qOp` agrees with `mk` on operation nodes. -/
theorem qOp_mk (T : EffTheory Sig) {X : Type}
    (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → Free Sig X) :
    qOp T σ p (fun a => mk T (k a)) = mk T (.op σ p k) := by
  apply Quotient.sound
  apply TheoryEq.cong
  intro a
  exact Quotient.exact (Quotient.out_eq (mk T (k a)))

/-- Monadic bind on the quotient `FreeTheory T`. -/
noncomputable def qBind (T : EffTheory Sig) {X Y : Type}
    (m : FreeTheory T X) (f : X → FreeTheory T Y) : FreeTheory T Y :=
  Quotient.liftOn m
    (fun t => mk T (t.bind (fun x => Quotient.out (f x))))
    (fun _ _ h => Quotient.sound (theoryEq_bind_left h _))

/-- `qBind` agrees with `Free.bind` on quotient representatives. -/
theorem qBind_mk (T : EffTheory Sig) {X Y : Type}
    (t : Free Sig X) (f : X → Free Sig Y) :
    qBind T (mk T t) (fun x => mk T (f x)) = mk T (t.bind f) := by
  apply Quotient.sound
  apply theoryEq_bind_right
  intro x
  exact Quotient.exact (Quotient.out_eq (mk T (f x)))

/-- Left unit law for `FreeTheory.qBind`. -/
theorem qPure_bind (T : EffTheory Sig) {X Y : Type}
    (x : X) (f : X → FreeTheory T Y) :
    qBind T (qPure T x) f = f x := by
  exact Quotient.out_eq (f x)

/-- Right unit law for `FreeTheory.qBind`. -/
theorem qBind_pure (T : EffTheory Sig) {X : Type} (m : FreeTheory T X) :
    qBind T m (qPure T) = m := by
  refine Quotient.inductionOn m (fun t => ?_)
  change mk T (t.bind (fun x => Quotient.out (mk T (.pure x)))) = mk T t
  apply Quotient.sound
  have h1 : TheoryEq T (t.bind (fun x => Quotient.out (mk T (.pure x)))) (t.bind .pure) :=
    theoryEq_bind_right t (fun x => Quotient.exact (Quotient.out_eq (mk T (.pure x))))
  rw [Free.bind_pure] at h1
  exact h1

/-- Associativity of `FreeTheory.qBind`. -/
theorem qBind_assoc (T : EffTheory Sig) {X Y Z : Type}
    (m : FreeTheory T X) (f : X → FreeTheory T Y) (g : Y → FreeTheory T Z) :
    qBind T (qBind T m f) g = qBind T m (fun x => qBind T (f x) g) := by
  refine Quotient.inductionOn m (fun t => ?_)
  change mk T ((t.bind (fun x => Quotient.out (f x))).bind (fun y => Quotient.out (g y))) =
    mk T (t.bind (fun x => Quotient.out (qBind T (f x) g)))
  rw [Free.bind_assoc]
  apply Quotient.sound
  apply theoryEq_bind_right
  intro x
  have hq : mk T ((Quotient.out (f x)).bind (fun y => Quotient.out (g y))) = qBind T (f x) g := by
    have h1 : qBind T (mk T (Quotient.out (f x))) g =
        mk T ((Quotient.out (f x)).bind (fun y => Quotient.out (g y))) := rfl
    rw [mk_out T (f x)] at h1
    exact h1.symm
  exact Quotient.exact (hq.trans (mk_out T (qBind T (f x) g)).symm)

-- Strong monad instance for `FreeTheory T`.
noncomputable instance (T : EffTheory Sig) : PPMonad (FreeTheory T) where
  pure := qPure T
  bind := qBind T
  pure_bind := qPure_bind T
  bind_pure := qBind_pure T
  bind_assoc := qBind_assoc T

/-- Canonical quotient monad morphism `Free Sig → FreeTheory T`. -/
def toFreeTheory (T : EffTheory Sig) : PPMonadHom (Free Sig) (FreeTheory T) where
  toFun := mk T
  map_pure := fun _ => rfl
  map_bind := fun m f => (qBind_mk T m f).symm

/-- Algebraicity of `qOp`: sequencing after `qOp` pushes `f` into the continuation. -/
theorem qOp_bind (T : EffTheory Sig) {X Y : Type}
    (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → FreeTheory T X) (f : X → FreeTheory T Y) :
    qBind T (qOp T σ p k) f = qOp T σ p (fun a => qBind T (k a) f) := by
  change mk T ((Free.op σ p (fun a => Quotient.out (k a))).bind (fun x => Quotient.out (f x))) =
    mk T (.op σ p (fun a => Quotient.out (qBind T (k a) f)))
  apply Quotient.sound
  apply TheoryEq.cong
  intro a
  have hq : mk T ((Quotient.out (k a)).bind (fun x => Quotient.out (f x))) = qBind T (k a) f := by
    have h1 : qBind T (mk T (Quotient.out (k a))) f =
        mk T ((Quotient.out (k a)).bind (fun x => Quotient.out (f x))) := rfl
    rw [mk_out T (k a)] at h1
    exact h1.symm
  exact Quotient.exact (hq.trans (mk_out T (qBind T (k a) f)).symm)

/-- Every signature symbol `σ : Sig.Op` induces a canonical algebraic operation on
`FreeTheory T`. -/
noncomputable def algOp (T : EffTheory Sig) (σ : Sig.Op) :
    AlgOp (FreeTheory T) (Sig.Param σ) (Sig.Arity σ) where
  op := fun p k => qOp T σ p k
  algebraic := fun p k f => qOp_bind T σ p k f

/-- Generic effect on `FreeTheory T` corresponding to `σ : Sig.Op`. -/
def genEff (T : EffTheory Sig) (σ : Sig.Op) :
    GenEff (FreeTheory T) (Sig.Param σ) (Sig.Arity σ) :=
  fun p => mk T (Free.genEff σ p)

/-- Plotkin–Power Theorem 1 sends `FreeTheory.algOp T σ` to `FreeTheory.genEff T σ`. -/
theorem algOpToGenEff_freeTheory (T : EffTheory Sig) (σ : Sig.Op) :
    algOpToGenEff (algOp T σ) = genEff T σ := by
  funext p
  exact qOp_mk T σ p Free.pure

end FreeTheory

/-! ## Section 2: Models of Equational Effect Theories and Universal Property -/

/-- A **model** of an equational effect theory `T` on carrier `A`: a `Sig`-algebra whose
interpretation satisfies every equation of `T` under every variable assignment `ρ`. -/
structure TheoryModel {Sig : EffSig} (T : EffTheory Sig) (A : Type) extends EffAlgebra Sig A where
  /- Every axiom of `T` holds identically in `A`. -/
  satisfies : ∀ (i : T.Idx) (ρ : (T.eqs i).Var → A),
    Free.fold toEffAlgebra ρ (T.eqs i).lhs = Free.fold toEffAlgebra ρ (T.eqs i).rhs

/-- Extensionality for `TheoryModel`s sharing the same carrier. -/
theorem TheoryModel.ext {Sig : EffSig} {T : EffTheory Sig} {A : Type}
    {M₁ M₂ : TheoryModel T A}
    (h : ∀ σ p k, M₁.alg σ p k = M₂.alg σ p k) : M₁ = M₂ := by
  cases M₁ with
  | mk alg₁ sat₁ =>
    cases M₂ with
    | mk alg₂ sat₂ =>
      cases alg₁ with
      | mk f₁ =>
        cases alg₂ with
        | mk f₂ =>
          have hf : f₁ = f₂ := by
            funext σ p k
            exact h σ p k
          subst hf
          rfl

/-- **Soundness of Equational Reasoning (`fold_respects_theoryEq`):**
Every model `M` of `T` maps `TheoryEq T`-equivalent terms to equal elements of `A`. -/
theorem fold_respects_theoryEq {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    (M : TheoryModel T A) (gen : X → A) {t₁ t₂ : Free Sig X} (h : TheoryEq T t₁ t₂) :
    Free.fold M.toEffAlgebra gen t₁ = Free.fold M.toEffAlgebra gen t₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | axiom_inst i ρ =>
    rw [Free.fold_bind, Free.fold_bind]
    exact M.satisfies i (fun v => Free.fold M.toEffAlgebra gen (ρ v))
  | cong σ p _ ih =>
    simp only [Free.fold]
    congr 1
    funext a
    exact ih a

/-- The `Sig`-algebra structure on the quotient `FreeTheory T X`. -/
noncomputable def freeTheoryAlgebra {Sig : EffSig} (T : EffTheory Sig) (X : Type) :
    EffAlgebra Sig (FreeTheory T X) where
  alg := fun σ p k => FreeTheory.qOp T σ p k

/-- Folding any tree `t` into `freeTheoryAlgebra T X` coincides with quotiented
substitution `mk T (t.bind (out ∘ gen))`. -/
theorem fold_freeTheoryAlgebra {Sig : EffSig} (T : EffTheory Sig) {V X : Type}
    (gen : V → FreeTheory T X) (t : Free Sig V) :
    Free.fold (freeTheoryAlgebra T X) gen t =
      FreeTheory.mk T (t.bind (fun v => Quotient.out (gen v))) := by
  induction t with
  | pure v =>
    exact (Quotient.out_eq (gen v)).symm
  | op σ p k ih =>
    simp only [Free.fold, Free.bind]
    change FreeTheory.qOp T σ p (fun a => Free.fold (freeTheoryAlgebra T X) gen (k a)) = _
    have hfun : (fun a => Free.fold (freeTheoryAlgebra T X) gen (k a)) =
        (fun a => FreeTheory.mk T ((k a).bind (fun v => Quotient.out (gen v)))) :=
      funext ih
    rw [hfun]
    exact FreeTheory.qOp_mk T σ p (fun a => (k a).bind (fun v => Quotient.out (gen v)))

/-- The quotient `FreeTheory T X` is itself a model of `T` (the free `T`-model on `X`). -/
noncomputable def freeTheoryModel {Sig : EffSig} (T : EffTheory Sig) (X : Type) :
    TheoryModel T (FreeTheory T X) where
  toEffAlgebra := freeTheoryAlgebra T X
  satisfies := fun i ρ => by
    rw [fold_freeTheoryAlgebra, fold_freeTheoryAlgebra]
    exact Quotient.sound (TheoryEq.axiom_inst i (fun v => Quotient.out (ρ v)))

/-- Canonical interpretation of the free `T`-model `FreeTheory T X` into any `T`-model `M`
extending a generator map `gen : X → A`. -/
def FreeTheory.evalModel {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    (M : TheoryModel T A) (gen : X → A) : FreeTheory T X → A :=
  Quotient.lift (Free.fold M.toEffAlgebra gen)
    (fun _ _ h => fold_respects_theoryEq M gen h)

/-- Computation rule for `FreeTheory.evalModel` on quotient representatives. -/
@[simp] theorem FreeTheory.evalModel_mk {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    (M : TheoryModel T A) (gen : X → A) (t : Free Sig X) :
    FreeTheory.evalModel M gen (FreeTheory.mk T t) = Free.fold M.toEffAlgebra gen t := rfl

/-- Computation rule for `FreeTheory.evalModel` on `qPure`. -/
@[simp] theorem FreeTheory.evalModel_qPure {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    (M : TheoryModel T A) (gen : X → A) (x : X) :
    FreeTheory.evalModel M gen (FreeTheory.qPure T x) = gen x := rfl

/-- `FreeTheory.evalModel` commutes with `qOp`. -/
theorem FreeTheory.evalModel_qOp {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    (M : TheoryModel T A) (gen : X → A)
    (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → FreeTheory T X) :
    FreeTheory.evalModel M gen (FreeTheory.qOp T σ p k) =
      M.alg σ p (fun a => FreeTheory.evalModel M gen (k a)) := by
  change M.alg σ p (fun a => Free.fold M.toEffAlgebra gen (Quotient.out (k a))) =
    M.alg σ p (fun a => FreeTheory.evalModel M gen (k a))
  congr 1
  funext a
  change FreeTheory.evalModel M gen (FreeTheory.mk T (Quotient.out (k a))) = _
  rw [FreeTheory.mk_out]

/-- Substitution / fusion law for `FreeTheory.evalModel` over `qBind`. -/
theorem FreeTheory.evalModel_qBind {Sig : EffSig} {T : EffTheory Sig} {X Y A : Type}
    (M : TheoryModel T A) (gen : Y → A)
    (m : FreeTheory T X) (f : X → FreeTheory T Y) :
    FreeTheory.evalModel M gen (FreeTheory.qBind T m f) =
      FreeTheory.evalModel M (fun x => FreeTheory.evalModel M gen (f x)) m := by
  refine Quotient.inductionOn m (fun t => ?_)
  change Free.fold M.toEffAlgebra gen (t.bind (fun x => Quotient.out (f x))) =
    Free.fold M.toEffAlgebra (fun x => FreeTheory.evalModel M gen (f x)) t
  rw [Free.fold_bind]
  congr 1
  funext x
  change FreeTheory.evalModel M gen (FreeTheory.mk T (Quotient.out (f x))) = _
  rw [FreeTheory.mk_out]

/-- `FreeTheory.evalModel M gen` packaged as a `Sig`-algebra homomorphism from
`freeTheoryModel T X` to `M`. -/
def FreeTheory.evalModelHom {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    (M : TheoryModel T A) (gen : X → A) :
    AlgHom (freeTheoryModel T X).toEffAlgebra M.toEffAlgebra where
  toFun := FreeTheory.evalModel M gen
  map_op := fun σ p k => FreeTheory.evalModel_qOp M gen σ p k

/-- **Universal Property of Free Models (Uniqueness):**
Every `Sig`-algebra homomorphism from the free `T`-model `FreeTheory T X` to a `T`-model `M`
is uniquely determined by its values on generators `qPure T x`. -/
theorem freeTheory_evalModel_unique {Sig : EffSig} {T : EffTheory Sig} {X A : Type}
    {M : TheoryModel T A}
    (h : AlgHom (freeTheoryModel T X).toEffAlgebra M.toEffAlgebra)
    (q : FreeTheory T X) :
    h.toFun q = FreeTheory.evalModel M (fun x => h.toFun (FreeTheory.qPure T x)) q := by
  refine Quotient.inductionOn q (fun t => ?_)
  change h.toFun (FreeTheory.mk T t) =
    Free.fold M.toEffAlgebra (fun x => h.toFun (FreeTheory.qPure T x)) t
  induction t with
  | pure x => rfl
  | op σ p k ih =>
    rw [← FreeTheory.qOp_mk T σ p k]
    change h.toFun ((freeTheoryModel T X).alg σ p (fun a => FreeTheory.mk T (k a))) = _
    rw [h.map_op]
    simp only [Free.fold]
    congr 1
    funext a
    exact ih a

/-- Exact universal-property equivalence for free `T`-models:
`AlgHom (freeTheoryModel T X) M ≃ (X → A)`. -/
def freeTheory_algHom_equiv {Sig : EffSig} (T : EffTheory Sig) (X A : Type)
    (M : TheoryModel T A) :
    AlgHom (freeTheoryModel T X).toEffAlgebra M.toEffAlgebra ≃ (X → A) where
  toFun := fun h x => h.toFun (FreeTheory.qPure T x)
  invFun := fun gen => FreeTheory.evalModelHom M gen
  left_inv := fun h => by
    apply AlgHom.ext
    intro q
    exact (freeTheory_evalModel_unique h q).symm
  right_inv := fun _ => rfl

/-- Given a strong monad `M` and a family of generic effects `g` satisfying all equations
of `T`, construct the induced monad morphism `FreeTheory T → M`. -/
def FreeTheory.interpretMonad {Sig : EffSig} (T : EffTheory Sig)
    {M : Type → Type} [PPMonad M]
    (g : ∀ σ : Sig.Op, GenEff M (Sig.Param σ) (Sig.Arity σ))
    (hsat : ∀ (X : Type) (i : T.Idx) (ρ : (T.eqs i).Var → M X),
      Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ ρ (T.eqs i).lhs =
      Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ ρ (T.eqs i).rhs) :
    PPMonadHom (FreeTheory T) M where
  toFun := fun {X} =>
    FreeTheory.evalModel
      { alg := fun σ p k => PPMonad.bind (g σ p) k
        satisfies := hsat X }
      PPMonad.pure
  map_pure := fun _ => rfl
  map_bind := fun {X Y} m f => by
    refine Quotient.inductionOn m (fun t => ?_)
    let modelY : TheoryModel T (M Y) :=
      { alg := fun σ p k => PPMonad.bind (g σ p) k
        satisfies := hsat Y }
    change FreeTheory.evalModel modelY PPMonad.pure
        (FreeTheory.qBind T (FreeTheory.mk T t) f) =
      PPMonad.bind (Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure t)
        (fun x => FreeTheory.evalModel modelY PPMonad.pure (f x))
    rw [FreeTheory.evalModel_qBind]
    change Free.fold modelY.toEffAlgebra
        (fun x => FreeTheory.evalModel modelY PPMonad.pure (f x)) t = _
    induction t with
    | pure x =>
      exact (PPMonad.pure_bind (T := M) x
        (fun y => FreeTheory.evalModel modelY PPMonad.pure (f y))).symm
    | op σ p k ih =>
      change PPMonad.bind (g σ p) (fun a =>
          Free.fold modelY.toEffAlgebra (fun x => FreeTheory.evalModel modelY PPMonad.pure (f x)) (k a)) =
        PPMonad.bind (PPMonad.bind (g σ p) (fun a =>
          Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure (k a)))
          (fun x => FreeTheory.evalModel modelY PPMonad.pure (f x))
      rw [PPMonad.bind_assoc]
      congr 1
      funext a
      exact ih a

/-- **Uniqueness of Monad Morphisms Out of `FreeTheory T`:**
Any two monad morphisms `η₁, η₂ : FreeTheory T → M` agreeing on every generic effect
`FreeTheory.genEff T σ p` are equal. -/
theorem freeTheory_monadHom_unique {Sig : EffSig} {T : EffTheory Sig}
    {M : Type → Type} [PPMonad M]
    {η₁ η₂ : PPMonadHom (FreeTheory T) M}
    (h : ∀ (σ : Sig.Op) (p : Sig.Param σ),
      η₁.toFun (FreeTheory.genEff T σ p) = η₂.toFun (FreeTheory.genEff T σ p)) :
    η₁ = η₂ := by
  apply PPMonadHom.ext
  intro X q
  refine Quotient.inductionOn q (fun t => ?_)
  induction t with
  | pure x =>
    exact (η₁.map_pure x).trans (η₂.map_pure x).symm
  | op σ p k ih =>
    have htree : FreeTheory.mk T (.op σ p k) =
        PPMonad.bind (T := FreeTheory T) (FreeTheory.genEff T σ p)
          (fun a => FreeTheory.mk T (k a)) := by
      show FreeTheory.mk T (.op σ p k) =
        FreeTheory.qBind T (FreeTheory.mk T (.op σ p .pure)) (fun a => FreeTheory.mk T (k a))
      rw [FreeTheory.qBind_mk]
      rfl
    change η₁.toFun (FreeTheory.mk T (.op σ p k)) = η₂.toFun (FreeTheory.mk T (.op σ p k))
    rw [htree, η₁.map_bind, η₂.map_bind, h σ p]
    congr 1
    funext a
    exact ih a

/-! ## Section 3: Sum and Tensor Product of Effect Theories (Hyland–Plotkin–Power) -/

/-- Disjoint sum (coproduct) of two effect signatures `Sig₁` and `Sig₂`. -/
def sumSig (Sig₁ Sig₂ : EffSig) : EffSig where
  Op := Sig₁.Op ⊕ Sig₂.Op
  Param := Sum.elim Sig₁.Param Sig₂.Param
  Arity := Sum.elim Sig₁.Arity Sig₂.Arity

/-- Left embedding of free operation trees `Free Sig₁ → Free (sumSig Sig₁ Sig₂)`. -/
def freeMapInL {Sig₁ Sig₂ : EffSig} {X : Type} : Free Sig₁ X → Free (sumSig Sig₁ Sig₂) X
  | .pure x => .pure x
  | .op σ p k => .op (.inl σ) p (fun a => freeMapInL (k a))

/-- Right embedding of free operation trees `Free Sig₂ → Free (sumSig Sig₁ Sig₂)`. -/
def freeMapInR {Sig₁ Sig₂ : EffSig} {X : Type} : Free Sig₂ X → Free (sumSig Sig₁ Sig₂) X
  | .pure x => .pure x
  | .op σ p k => .op (.inr σ) p (fun a => freeMapInR (k a))

/-- `freeMapInL` commutes with `Free.bind`. -/
theorem freeMapInL_bind {Sig₁ Sig₂ : EffSig} {X Y : Type}
    (m : Free Sig₁ X) (f : X → Free Sig₁ Y) :
    freeMapInL (Sig₂ := Sig₂) (m.bind f) = (freeMapInL m).bind (fun x => freeMapInL (f x)) := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    simp only [Free.bind, freeMapInL]
    congr 1
    funext a
    exact ih a

/-- `freeMapInR` commutes with `Free.bind`. -/
theorem freeMapInR_bind {Sig₁ Sig₂ : EffSig} {X Y : Type}
    (m : Free Sig₂ X) (f : X → Free Sig₂ Y) :
    freeMapInR (Sig₁ := Sig₁) (m.bind f) = (freeMapInR m).bind (fun x => freeMapInR (f x)) := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    simp only [Free.bind, freeMapInR]
    congr 1
    funext a
    exact ih a

/-- Left monad embedding `inL : Free Sig₁ → Free (sumSig Sig₁ Sig₂)`. -/
def inL (Sig₁ Sig₂ : EffSig) : PPMonadHom (Free Sig₁) (Free (sumSig Sig₁ Sig₂)) where
  toFun := freeMapInL
  map_pure := fun _ => rfl
  map_bind := freeMapInL_bind

/-- Right monad embedding `inR : Free Sig₂ → Free (sumSig Sig₁ Sig₂)`. -/
def inR (Sig₁ Sig₂ : EffSig) : PPMonadHom (Free Sig₂) (Free (sumSig Sig₁ Sig₂)) where
  toFun := freeMapInR
  map_pure := fun _ => rfl
  map_bind := freeMapInR_bind

/-- Left embedding `inL` is injective. -/
theorem inL_injective {Sig₁ Sig₂ : EffSig} {X : Type} :
    Function.Injective (fun t : Free Sig₁ X => (inL Sig₁ Sig₂).toFun t) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | pure x =>
    cases t₂ with
    | pure y =>
      change Free.pure x = Free.pure y at h
      injection h with hxy
      rw [hxy]
    | op _ _ _ => cases h
  | op σ₁ p₁ k₁ ih =>
    cases t₂ with
    | pure _ => cases h
    | op σ₂ p₂ k₂ =>
      change Free.op (Sig := sumSig Sig₁ Sig₂) (Sum.inl σ₁) p₁ (fun a => freeMapInL (k₁ a)) =
        Free.op (Sig := sumSig Sig₁ Sig₂) (Sum.inl σ₂) p₂ (fun a => freeMapInL (k₂ a)) at h
      injection h with hσ hp hk
      injection hσ with hσ'
      subst hσ'
      cases eq_of_heq hp
      have hk' : (fun a => freeMapInL (Sig₂ := Sig₂) (k₁ a)) =
          (fun a => freeMapInL (Sig₂ := Sig₂) (k₂ a)) := eq_of_heq hk
      congr 1
      funext a
      exact ih a (congrFun hk' a)

/-- Right embedding `inR` is injective. -/
theorem inR_injective {Sig₁ Sig₂ : EffSig} {X : Type} :
    Function.Injective (fun t : Free Sig₂ X => (inR Sig₁ Sig₂).toFun t) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | pure x =>
    cases t₂ with
    | pure y =>
      change Free.pure x = Free.pure y at h
      injection h with hxy
      rw [hxy]
    | op _ _ _ => cases h
  | op σ₁ p₁ k₁ ih =>
    cases t₂ with
    | pure _ => cases h
    | op σ₂ p₂ k₂ =>
      change Free.op (Sig := sumSig Sig₁ Sig₂) (Sum.inr σ₁) p₁ (fun a => freeMapInR (k₁ a)) =
        Free.op (Sig := sumSig Sig₁ Sig₂) (Sum.inr σ₂) p₂ (fun a => freeMapInR (k₂ a)) at h
      injection h with hσ hp hk
      injection hσ with hσ'
      subst hσ'
      cases eq_of_heq hp
      have hk' : (fun a => freeMapInR (Sig₁ := Sig₁) (k₁ a)) =
          (fun a => freeMapInR (Sig₁ := Sig₁) (k₂ a)) := eq_of_heq hk
      congr 1
      funext a
      exact ih a (congrFun hk' a)

/-- **Coproduct Universal Property of Signature Sum (`free_sum_coproduct`):**
Monad morphisms `Free (sumSig Sig₁ Sig₂) → T` are in exact bijection with pairs of monad
morphisms `(Free Sig₁ → T, Free Sig₂ → T)`. -/
def free_sum_coproduct (Sig₁ Sig₂ : EffSig) (T : Type → Type) [PPMonad T] :
    PPMonadHom (Free (sumSig Sig₁ Sig₂)) T ≃
      PPMonadHom (Free Sig₁) T × PPMonadHom (Free Sig₂) T where
  toFun := fun η => (η.comp (inL Sig₁ Sig₂), η.comp (inR Sig₁ Sig₂))
  invFun := fun pair =>
    Free.interpretGenEff fun σ =>
      match σ with
      | .inl σ₁ => fun p => pair.1.toFun (Free.genEff σ₁ p)
      | .inr σ₂ => fun p => pair.2.toFun (Free.genEff σ₂ p)
  left_inv := fun η => by
    apply (free_monadHom_equiv_genEff (sumSig Sig₁ Sig₂) T).injective
    funext σ p
    cases σ with
    | inl σ₁ =>
      show PPMonad.bind (η.toFun (Free.genEff (Sum.inl σ₁) p)) PPMonad.pure =
        η.toFun (Free.genEff (Sum.inl σ₁) p)
      exact PPMonad.bind_pure _
    | inr σ₂ =>
      show PPMonad.bind (η.toFun (Free.genEff (Sum.inr σ₂) p)) PPMonad.pure =
        η.toFun (Free.genEff (Sum.inr σ₂) p)
      exact PPMonad.bind_pure _
  right_inv := fun pair => by
    rcases pair with ⟨η₁, η₂⟩
    apply Prod.ext
    · apply (free_monadHom_equiv_genEff Sig₁ T).injective
      funext σ₁ p
      show PPMonad.bind (η₁.toFun (Free.genEff σ₁ p)) PPMonad.pure =
        η₁.toFun (Free.genEff σ₁ p)
      exact PPMonad.bind_pure _
    · apply (free_monadHom_equiv_genEff Sig₂ T).injective
      funext σ₂ p
      show PPMonad.bind (η₂.toFun (Free.genEff σ₂ p)) PPMonad.pure =
        η₂.toFun (Free.genEff σ₂ p)
      exact PPMonad.bind_pure _

/-- Lift an equation of `Sig₁` into the sum signature `sumSig Sig₁ Sig₂`. -/
def EffEq.mapInL {Sig₁ Sig₂ : EffSig} (e : EffEq Sig₁) : EffEq (sumSig Sig₁ Sig₂) where
  Var := e.Var
  lhs := freeMapInL e.lhs
  rhs := freeMapInL e.rhs

/-- Lift an equation of `Sig₂` into the sum signature `sumSig Sig₁ Sig₂`. -/
def EffEq.mapInR {Sig₁ Sig₂ : EffSig} (e : EffEq Sig₂) : EffEq (sumSig Sig₁ Sig₂) where
  Var := e.Var
  lhs := freeMapInR e.lhs
  rhs := freeMapInR e.rhs

/-- **Sum of Equational Effect Theories (`EffTheory.sum`):**
Combines `T₁` and `T₂` over `sumSig Sig₁ Sig₂` with no cross-theory interaction equations. -/
def EffTheory.sum {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) :
    EffTheory (sumSig Sig₁ Sig₂) where
  Idx := T₁.Idx ⊕ T₂.Idx
  eqs := Sum.elim (fun i => (T₁.eqs i).mapInL) (fun j => (T₂.eqs j).mapInR)

/-- Folding over `freeMapInL t` in a sum algebra agrees with folding over `t` in the left
projection algebra. -/
theorem fold_mapInL {Sig₁ Sig₂ : EffSig} {X A : Type}
    (alg : EffAlgebra (sumSig Sig₁ Sig₂) A) (gen : X → A) (t : Free Sig₁ X) :
    Free.fold alg gen (freeMapInL t) =
      Free.fold ⟨fun σ₁ p k => alg.alg (.inl σ₁) p k⟩ gen t := by
  induction t with
  | pure x => rfl
  | op σ p k ih =>
    simp only [freeMapInL, Free.fold]
    congr 1
    funext a
    exact ih a

/-- Folding over `freeMapInR t` in a sum algebra agrees with folding over `t` in the right
projection algebra. -/
theorem fold_mapInR {Sig₁ Sig₂ : EffSig} {X A : Type}
    (alg : EffAlgebra (sumSig Sig₁ Sig₂) A) (gen : X → A) (t : Free Sig₂ X) :
    Free.fold alg gen (freeMapInR t) =
      Free.fold ⟨fun σ₂ p k => alg.alg (.inr σ₂) p k⟩ gen t := by
  induction t with
  | pure x => rfl
  | op σ p k ih =>
    simp only [freeMapInR, Free.fold]
    congr 1
    funext a
    exact ih a

/-- `freeMapInL` preserves equational provability into `EffTheory.sum T₁ T₂`. -/
theorem theoryEq_mapInL_sum {Sig₁ Sig₂ : EffSig} {T₁ : EffTheory Sig₁} {T₂ : EffTheory Sig₂}
    {X : Type} {t₁ t₂ : Free Sig₁ X} (h : TheoryEq T₁ t₁ t₂) :
    TheoryEq (T₁.sum T₂) (freeMapInL t₁) (freeMapInL t₂) := by
  induction h with
  | refl t => exact TheoryEq.refl _
  | symm _ ih => exact TheoryEq.symm ih
  | trans _ _ ih₁ ih₂ => exact TheoryEq.trans ih₁ ih₂
  | axiom_inst i ρ =>
    rw [freeMapInL_bind, freeMapInL_bind]
    exact TheoryEq.axiom_inst (T := T₁.sum T₂) (Sum.inl i) (fun v => freeMapInL (ρ v))
  | cong σ p _ ih =>
    exact TheoryEq.cong (T := T₁.sum T₂) (Sum.inl σ) p ih

/-- `freeMapInR` preserves equational provability into `EffTheory.sum T₁ T₂`. -/
theorem theoryEq_mapInR_sum {Sig₁ Sig₂ : EffSig} {T₁ : EffTheory Sig₁} {T₂ : EffTheory Sig₂}
    {X : Type} {t₁ t₂ : Free Sig₂ X} (h : TheoryEq T₂ t₁ t₂) :
    TheoryEq (T₁.sum T₂) (freeMapInR t₁) (freeMapInR t₂) := by
  induction h with
  | refl t => exact TheoryEq.refl _
  | symm _ ih => exact TheoryEq.symm ih
  | trans _ _ ih₁ ih₂ => exact TheoryEq.trans ih₁ ih₂
  | axiom_inst j ρ =>
    rw [freeMapInR_bind, freeMapInR_bind]
    exact TheoryEq.axiom_inst (T := T₁.sum T₂) (Sum.inr j) (fun v => freeMapInR (ρ v))
  | cong σ p _ ih =>
    exact TheoryEq.cong (T := T₁.sum T₂) (Sum.inr σ) p ih

/-- Left monad morphism into the free model of a sum of theories. -/
def inLTheory {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) :
    PPMonadHom (FreeTheory T₁) (FreeTheory (T₁.sum T₂)) where
  toFun := fun {X} =>
    Quotient.lift (fun t => FreeTheory.mk (T₁.sum T₂) (freeMapInL t))
      (fun _ _ h => Quotient.sound (theoryEq_mapInL_sum h))
  map_pure := fun _ => rfl
  map_bind := fun m f => by
    refine Quotient.inductionOn m (fun t => ?_)
    change FreeTheory.mk (T₁.sum T₂) (freeMapInL (t.bind (fun x => Quotient.out (f x)))) =
      FreeTheory.mk (T₁.sum T₂)
        ((freeMapInL t).bind (fun x => Quotient.out
          (Quotient.lift (fun u => FreeTheory.mk (T₁.sum T₂) (freeMapInL u))
            (fun _ _ h => Quotient.sound (theoryEq_mapInL_sum h)) (f x))))
    rw [freeMapInL_bind]
    apply Quotient.sound
    apply theoryEq_bind_right
    intro x
    have hq : FreeTheory.mk (T₁.sum T₂) (freeMapInL (Quotient.out (f x))) =
        Quotient.lift (fun u => FreeTheory.mk (T₁.sum T₂) (freeMapInL u))
          (fun _ _ h => Quotient.sound (theoryEq_mapInL_sum h)) (f x) := by
      have h1 : Quotient.lift (fun u => FreeTheory.mk (T₁.sum T₂) (freeMapInL u))
          (fun _ _ h => Quotient.sound (theoryEq_mapInL_sum h))
          (FreeTheory.mk T₁ (Quotient.out (f x))) =
          FreeTheory.mk (T₁.sum T₂) (freeMapInL (Quotient.out (f x))) := rfl
      rw [FreeTheory.mk_out T₁ (f x)] at h1
      exact h1.symm
    exact Quotient.exact (hq.trans (FreeTheory.mk_out (T₁.sum T₂) _).symm)

/-- Right monad morphism into the free model of a sum of theories. -/
def inRTheory {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) :
    PPMonadHom (FreeTheory T₂) (FreeTheory (T₁.sum T₂)) where
  toFun := fun {X} =>
    Quotient.lift (fun t => FreeTheory.mk (T₁.sum T₂) (freeMapInR t))
      (fun _ _ h => Quotient.sound (theoryEq_mapInR_sum h))
  map_pure := fun _ => rfl
  map_bind := fun m f => by
    refine Quotient.inductionOn m (fun t => ?_)
    change FreeTheory.mk (T₁.sum T₂) (freeMapInR (t.bind (fun x => Quotient.out (f x)))) =
      FreeTheory.mk (T₁.sum T₂)
        ((freeMapInR t).bind (fun x => Quotient.out
          (Quotient.lift (fun u => FreeTheory.mk (T₁.sum T₂) (freeMapInR u))
            (fun _ _ h => Quotient.sound (theoryEq_mapInR_sum h)) (f x))))
    rw [freeMapInR_bind]
    apply Quotient.sound
    apply theoryEq_bind_right
    intro x
    have hq : FreeTheory.mk (T₁.sum T₂) (freeMapInR (Quotient.out (f x))) =
        Quotient.lift (fun u => FreeTheory.mk (T₁.sum T₂) (freeMapInR u))
          (fun _ _ h => Quotient.sound (theoryEq_mapInR_sum h)) (f x) := by
      have h1 : Quotient.lift (fun u => FreeTheory.mk (T₁.sum T₂) (freeMapInR u))
          (fun _ _ h => Quotient.sound (theoryEq_mapInR_sum h))
          (FreeTheory.mk T₂ (Quotient.out (f x))) =
          FreeTheory.mk (T₁.sum T₂) (freeMapInR (Quotient.out (f x))) := rfl
      rw [FreeTheory.mk_out T₂ (f x)] at h1
      exact h1.symm
    exact Quotient.exact (hq.trans (FreeTheory.mk_out (T₁.sum T₂) _).symm)

/-- Combine a `Sig₁`-algebra and a `Sig₂`-algebra on carrier `A` into a
`sumSig Sig₁ Sig₂`-algebra. -/
def sumEffAlgebra {Sig₁ Sig₂ : EffSig} {A : Type}
    (alg₁ : EffAlgebra Sig₁ A) (alg₂ : EffAlgebra Sig₂ A) :
    EffAlgebra (sumSig Sig₁ Sig₂) A where
  alg := fun σ =>
    match σ with
    | .inl σ₁ => alg₁.alg σ₁
    | .inr σ₂ => alg₂.alg σ₂

/-- **Universal Property of Sum of Theories for Models (`sum_model_equiv`):**
A model of `T₁.sum T₂` on `A` is equivalent to an independent pair of a `T₁`-model and a
`T₂`-model on the same carrier `A`. -/
def sum_model_equiv {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) (A : Type) :
    TheoryModel (T₁.sum T₂) A ≃ TheoryModel T₁ A × TheoryModel T₂ A where
  toFun := fun M =>
    ( { alg := fun σ₁ p k => M.alg (.inl σ₁) p k
        satisfies := fun i ρ => by
          have h := M.satisfies (.inl i) ρ
          change Free.fold M.toEffAlgebra ρ (freeMapInL (T₁.eqs i).lhs) =
            Free.fold M.toEffAlgebra ρ (freeMapInL (T₁.eqs i).rhs) at h
          rw [fold_mapInL, fold_mapInL] at h
          exact h },
      { alg := fun σ₂ p k => M.alg (.inr σ₂) p k
        satisfies := fun j ρ => by
          have h := M.satisfies (.inr j) ρ
          change Free.fold M.toEffAlgebra ρ (freeMapInR (T₂.eqs j).lhs) =
            Free.fold M.toEffAlgebra ρ (freeMapInR (T₂.eqs j).rhs) at h
          rw [fold_mapInR, fold_mapInR] at h
          exact h } )
  invFun := fun pair =>
    { toEffAlgebra := sumEffAlgebra pair.1.toEffAlgebra pair.2.toEffAlgebra
      satisfies := fun idx =>
        match idx with
        | .inl i => fun ρ =>
          (fold_mapInL (sumEffAlgebra pair.1.toEffAlgebra pair.2.toEffAlgebra) ρ (T₁.eqs i).lhs).trans
            ((pair.1.satisfies i ρ).trans
              (fold_mapInL (sumEffAlgebra pair.1.toEffAlgebra pair.2.toEffAlgebra) ρ (T₁.eqs i).rhs).symm)
        | .inr j => fun ρ =>
          (fold_mapInR (sumEffAlgebra pair.1.toEffAlgebra pair.2.toEffAlgebra) ρ (T₂.eqs j).lhs).trans
            ((pair.2.satisfies j ρ).trans
              (fold_mapInR (sumEffAlgebra pair.1.toEffAlgebra pair.2.toEffAlgebra) ρ (T₂.eqs j).rhs).symm) }
  left_inv := fun M => by
    apply TheoryModel.ext
    intro σ p k
    cases σ <;> rfl
  right_inv := fun pair => by
    rcases pair with ⟨M₁, M₂⟩
    apply Prod.ext <;> (apply TheoryModel.ext; intro σ p k; rfl)

/-- Commutation index for the tensor product of signatures `Sig₁` and `Sig₂`. -/
abbrev TensorCommIdx (Sig₁ Sig₂ : EffSig) : Type :=
  (σ₁ : Sig₁.Op) × Sig₁.Param σ₁ × (σ₂ : Sig₂.Op) × Sig₂.Param σ₂

/-- Single commutation axiom asserting that `σ₁` (with parameter `p₁`) and `σ₂` (with
parameter `p₂`) commute:
`op₁ p₁ (fun a => op₂ p₂ (fun b => pure (a, b))) = op₂ p₂ (fun b => op₁ p₁ (fun a => pure (a, b)))`. -/
def tensorCommEq {Sig₁ Sig₂ : EffSig} (c : TensorCommIdx Sig₁ Sig₂) : EffEq (sumSig Sig₁ Sig₂) where
  Var := Sig₁.Arity c.1 × Sig₂.Arity c.2.2.1
  lhs := .op (.inl c.1) c.2.1 (fun a => .op (.inr c.2.2.1) c.2.2.2 (fun b => .pure (a, b)))
  rhs := .op (.inr c.2.2.1) c.2.2.2 (fun b => .op (.inl c.1) c.2.1 (fun a => .pure (a, b)))

/-- **Tensor Product of Equational Effect Theories (`EffTheory.tensor`):**
Combines `T₁` and `T₂` over `sumSig Sig₁ Sig₂` together with all pairwise commutation equations
between operations of `Sig₁` and `Sig₂` (Hyland–Plotkin–Power 2006). -/
def EffTheory.tensor {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) :
    EffTheory (sumSig Sig₁ Sig₂) where
  Idx := (T₁.Idx ⊕ T₂.Idx) ⊕ TensorCommIdx Sig₁ Sig₂
  eqs := Sum.elim
    (Sum.elim (fun i => (T₁.eqs i).mapInL) (fun j => (T₂.eqs j).mapInR))
    tensorCommEq

/-- Commutation predicate for a `Sig₁`-algebra and a `Sig₂`-algebra on the same carrier `A`. -/
def AlgebrasCommute {Sig₁ Sig₂ : EffSig} {A : Type}
    (alg₁ : EffAlgebra Sig₁ A) (alg₂ : EffAlgebra Sig₂ A) : Prop :=
  ∀ (σ₁ : Sig₁.Op) (p₁ : Sig₁.Param σ₁) (σ₂ : Sig₂.Op) (p₂ : Sig₂.Param σ₂)
    (k : Sig₁.Arity σ₁ → Sig₂.Arity σ₂ → A),
    alg₁.alg σ₁ p₁ (fun a => alg₂.alg σ₂ p₂ (fun b => k a b)) =
      alg₂.alg σ₂ p₂ (fun b => alg₁.alg σ₁ p₁ (fun a => k a b))

/-- **Tensor Commutation Theorem (`tensor_commutes`):**
In the free model `FreeTheory (T₁.tensor T₂) X`, every operation of `Sig₁` commutes with
every operation of `Sig₂`. -/
theorem tensor_commutes {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) {X : Type}
    (σ₁ : Sig₁.Op) (p₁ : Sig₁.Param σ₁) (σ₂ : Sig₂.Op) (p₂ : Sig₂.Param σ₂)
    (k : Sig₁.Arity σ₁ → Sig₂.Arity σ₂ → FreeTheory (T₁.tensor T₂) X) :
    FreeTheory.qOp (T₁.tensor T₂) (.inl σ₁) p₁
        (fun a => FreeTheory.qOp (T₁.tensor T₂) (.inr σ₂) p₂ (fun b => k a b)) =
      FreeTheory.qOp (T₁.tensor T₂) (.inr σ₂) p₂
        (fun b => FreeTheory.qOp (T₁.tensor T₂) (.inl σ₁) p₁ (fun a => k a b)) := by
  exact (freeTheoryModel (T₁.tensor T₂) X).satisfies (.inr ⟨σ₁, p₁, σ₂, p₂⟩) (fun ab => k ab.1 ab.2)

/-- **Universal Property of Tensor Product of Theories (`tensor_model_equiv`):**
A model of `T₁.tensor T₂` on `A` is equivalent to a pair `(M₁, M₂)` of a `T₁`-model and a
`T₂`-model on `A` whose operations pairwise commute. -/
def tensor_model_equiv {Sig₁ Sig₂ : EffSig} (T₁ : EffTheory Sig₁) (T₂ : EffTheory Sig₂) (A : Type) :
    TheoryModel (T₁.tensor T₂) A ≃
      { pair : TheoryModel T₁ A × TheoryModel T₂ A //
        AlgebrasCommute pair.1.toEffAlgebra pair.2.toEffAlgebra } where
  toFun := fun M =>
    ⟨( { alg := fun σ₁ p k => M.alg (.inl σ₁) p k
         satisfies := fun i ρ => by
           have h := M.satisfies (.inl (.inl i)) ρ
           change Free.fold M.toEffAlgebra ρ (freeMapInL (T₁.eqs i).lhs) =
             Free.fold M.toEffAlgebra ρ (freeMapInL (T₁.eqs i).rhs) at h
           rw [fold_mapInL, fold_mapInL] at h
           exact h },
       { alg := fun σ₂ p k => M.alg (.inr σ₂) p k
         satisfies := fun j ρ => by
           have h := M.satisfies (.inl (.inr j)) ρ
           change Free.fold M.toEffAlgebra ρ (freeMapInR (T₂.eqs j).lhs) =
             Free.fold M.toEffAlgebra ρ (freeMapInR (T₂.eqs j).rhs) at h
           rw [fold_mapInR, fold_mapInR] at h
           exact h } ),
     fun σ₁ p₁ σ₂ p₂ k =>
       M.satisfies (.inr ⟨σ₁, p₁, σ₂, p₂⟩) (fun ab => k ab.1 ab.2)⟩
  invFun := fun s =>
    { toEffAlgebra := sumEffAlgebra s.val.1.toEffAlgebra s.val.2.toEffAlgebra
      satisfies := fun idx =>
        match idx with
        | .inl (.inl i) => fun ρ =>
          (fold_mapInL (sumEffAlgebra s.val.1.toEffAlgebra s.val.2.toEffAlgebra) ρ (T₁.eqs i).lhs).trans
            ((s.val.1.satisfies i ρ).trans
              (fold_mapInL (sumEffAlgebra s.val.1.toEffAlgebra s.val.2.toEffAlgebra) ρ (T₁.eqs i).rhs).symm)
        | .inl (.inr j) => fun ρ =>
          (fold_mapInR (sumEffAlgebra s.val.1.toEffAlgebra s.val.2.toEffAlgebra) ρ (T₂.eqs j).lhs).trans
            ((s.val.2.satisfies j ρ).trans
              (fold_mapInR (sumEffAlgebra s.val.1.toEffAlgebra s.val.2.toEffAlgebra) ρ (T₂.eqs j).rhs).symm)
        | .inr ⟨σ₁, p₁, σ₂, p₂⟩ => fun ρ =>
          s.property σ₁ p₁ σ₂ p₂ (fun a b => ρ (a, b)) }
  left_inv := fun M => by
    apply TheoryModel.ext
    intro σ p k
    cases σ <;> rfl
  right_inv := fun s => by
    rcases s with ⟨⟨M₁, M₂⟩, hcomm⟩
    apply Subtype.ext
    apply Prod.ext <;> (apply TheoryModel.ext; intro σ p k; rfl)

/-! ## Section 4: Deep Effect Handlers and Handler Fusion / Homomorphism Theorem -/

/-- A **deep effect handler** (Plotkin & Pretnar 2009, 2013) handling `Free Sig R` into
carrier `B`: a return clause `ret : R → B` and operation clauses `hdl`. -/
structure Handler (Sig : EffSig) (R B : Type) where
  /- Clause handling pure return values. -/
  ret : R → B
  /- Clause handling each operation call with its already-handled continuation. -/
  hdl : (σ : Sig.Op) → Sig.Param σ → (Sig.Arity σ → B) → B

/-- Extract the underlying `Sig`-algebra of a deep effect handler. -/
def Handler.toAlgebra {Sig : EffSig} {R B : Type} (H : Handler Sig R B) : EffAlgebra Sig B where
  alg := H.hdl

/-- Replace the return clause of a deep handler while keeping its operation clauses fixed. -/
def Handler.withRet {Sig : EffSig} {R R' B : Type} (H : Handler Sig R B) (ret' : R' → B) :
    Handler Sig R' B where
  ret := ret'
  hdl := H.hdl

/-- Deep interpretation of an effectful computation `Free Sig R` under handler `H`. -/
def handle {Sig : EffSig} {R B : Type} (H : Handler Sig R B) : Free Sig R → B
  | .pure x => H.ret x
  | .op σ p k => H.hdl σ p (fun a => handle H (k a))

/-- `handle H` coincides identically with `Free.fold H.toAlgebra H.ret`. -/
theorem handle_eq_fold {Sig : EffSig} {R B : Type} (H : Handler Sig R B) (m : Free Sig R) :
    handle H m = Free.fold H.toAlgebra H.ret m := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    simp only [handle, Free.fold, Handler.toAlgebra]
    congr 1
    funext a
    exact ih a

/-- **Exact Correspondence Between Deep Handlers and `Sig`-Algebras
(`pp03_handler_equiv_algebra`):**
Deep handlers `Handler Sig R B` are in exact bijection with pairs `(R → B) × EffAlgebra Sig B`. -/
def pp03_handler_equiv_algebra (Sig : EffSig) (R B : Type) :
    Handler Sig R B ≃ (R → B) × EffAlgebra Sig B where
  toFun := fun H => (H.ret, H.toAlgebra)
  invFun := fun pair => ⟨pair.1, pair.2.alg⟩
  left_inv := fun H => by cases H; rfl
  right_inv := fun pair => by rcases pair with ⟨r, ⟨a⟩⟩; rfl

/-- **Handler Fusion / Homomorphism Theorem (`pp03_handler_homomorphism`):**
For any deep handler `H : Handler Sig R B`:
1. **Sequencing Fusion:** handling `m.bind f` fuses `f` into `H`'s return clause;
2. **Homomorphism Law:** `handle H` is a `Sig`-algebra homomorphism from `freeAlgebra Sig R`
   to `H.toAlgebra`;
3. **Uniqueness:** any `Sig`-algebra homomorphism `h : Free Sig R → B` agreeing with `H.ret`
   on pure values equals `handle H`. -/
theorem pp03_handler_homomorphism {Sig : EffSig} {R B : Type} (H : Handler Sig R B) :
    (∀ {X : Type} (m : Free Sig X) (f : X → Free Sig R),
      handle H (m.bind f) = handle (H.withRet (fun x => handle H (f x))) m) ∧
    (∀ (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → Free Sig R),
      handle H (.op σ p k) = H.hdl σ p (fun a => handle H (k a))) ∧
    (∀ (h : AlgHom (freeAlgebra Sig R) H.toAlgebra),
      (∀ x : R, h.toFun (.pure x) = H.ret x) →
      ∀ m : Free Sig R, h.toFun m = handle H m) := by
  refine ⟨?_, fun _ _ _ => rfl, ?_⟩
  · intro X m f
    rw [handle_eq_fold, Free.fold_bind, handle_eq_fold]
    change Free.fold H.toAlgebra (fun x => Free.fold H.toAlgebra H.ret (f x)) m =
      Free.fold H.toAlgebra (fun x => handle H (f x)) m
    congr 1
    funext x
    exact (handle_eq_fold H (f x)).symm
  · intro h hret m
    rw [free_fold_unique h m, handle_eq_fold]
    congr 1
    funext x
    exact hret x

/-- A **theory-respecting deep handler** for an equational effect theory `T`: a return
clause together with a `T`-model on the result carrier `B`. -/
structure TheoryHandler {Sig : EffSig} (T : EffTheory Sig) (R B : Type) where
  /- Clause handling pure return values. -/
  ret : R → B
  /- `T`-model providing the operation clauses and guaranteeing equation soundness. -/
  model : TheoryModel T B

/-- Replace the return clause of a theory-respecting deep handler. -/
def TheoryHandler.withRet {Sig : EffSig} {T : EffTheory Sig} {R R' B : Type}
    (H : TheoryHandler T R B) (ret' : R' → B) : TheoryHandler T R' B where
  ret := ret'
  model := H.model

/-- Deep interpretation of a quotiented computation `FreeTheory T R` under a
theory-respecting handler `H`. -/
def handleTheory {Sig : EffSig} {T : EffTheory Sig} {R B : Type}
    (H : TheoryHandler T R B) : FreeTheory T R → B :=
  FreeTheory.evalModel H.model H.ret

/-- **Quotient Handler Fusion / Homomorphism Theorem (`pp03_theoryHandler_homomorphism`):**
For any theory-respecting handler `H : TheoryHandler T R B`, `handleTheory H` satisfies
sequencing fusion over `FreeTheory.qBind`, commutes with `FreeTheory.qOp`, and is the
unique `Sig`-algebra homomorphism out of `freeTheoryModel T R` extending `H.ret`. -/
theorem pp03_theoryHandler_homomorphism {Sig : EffSig} {T : EffTheory Sig} {R B : Type}
    (H : TheoryHandler T R B) :
    (∀ {X : Type} (m : FreeTheory T X) (f : X → FreeTheory T R),
      handleTheory H (FreeTheory.qBind T m f) =
        handleTheory (H.withRet (fun x => handleTheory H (f x))) m) ∧
    (∀ (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → FreeTheory T R),
      handleTheory H (FreeTheory.qOp T σ p k) =
        H.model.alg σ p (fun a => handleTheory H (k a))) ∧
    (∀ (h : AlgHom (freeTheoryModel T R).toEffAlgebra H.model.toEffAlgebra),
      (∀ x : R, h.toFun (FreeTheory.qPure T x) = H.ret x) →
      ∀ q : FreeTheory T R, h.toFun q = handleTheory H q) := by
  refine ⟨?_, fun σ p k => FreeTheory.evalModel_qOp H.model H.ret σ p k, ?_⟩
  · intro X m f
    exact FreeTheory.evalModel_qBind H.model H.ret m f
  · intro h hret q
    rw [freeTheory_evalModel_unique h q]
    unfold handleTheory
    congr 1
    funext x
    exact hret x

end PNP.PP03FreeModelAndHandlerCore
