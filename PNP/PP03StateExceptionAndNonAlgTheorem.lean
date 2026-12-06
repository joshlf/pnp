/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PP03AlgebraicOpAndGenericEffectCore
import PNP.PP03FreeModelAndHandlerCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Set.Basic

set_option autoImplicit false

/-!
# Algebraic Characterizations of Canonical Effects and Non-Algebraicity Sharpness

This module formalizes Flagship Theorem 2 (exact algebraic characterizations of canonical
computational effects) and Flagship Theorem 3 (sharpness: non-algebraicity of exception
handling `catch`, reader scoping `local`, and control operators `callCC` / `reset`) from
Gordon Plotkin and John Power, *"Algebraic Operations and Generic Effects"*, *Applied
Categorical Structures* **11**(1):69–94 (February 2003), `doi:10.1023/a:1023064908962`
(together with Plotkin & Power 2002 and Hyland, Plotkin, & Power 2006).

## Contents

1. **Global State Theory (`StateTheory S`):**
   Operations `get` and `put` with Plotkin–Power's four state axioms (`get-get`, `get-put`,
   `put-get`, `put-put`), deriving `get-const` from `get-get` + `get-put` and proving the
   exact monad isomorphism `pp03_state_theory_iso : FreeTheory (StateTheory S) ≃ StateM' S`
   for arbitrary (possibly infinite) state spaces `S`.
2. **Exceptions Theory (`ExcTheory E`):**
   Nullary operation `raise : E → (Empty → X) → X` with zero equations, proving exact monad
   isomorphisms `pp03_exc_free_iso : Free (ExcSig E) ≃ Except E` and
   `pp03_exc_theory_iso : FreeTheory (ExcTheory E) ≃ Except E`.
3. **Nondeterminism / Bounded Semilattice Theory (`ChoiceTheory`):**
   Binary `or` (associative, commutative, idempotent) and nullary `fail` (identity),
   proving `Finset` and `Set` model soundness (`choiceFinsetModel`, `choiceSetModel`) and
   the exact finite-powerset free-model equivalence
   `pp03_choice_finset_iso : FreeTheory ChoiceTheory X ≃ Finset X`.
4. **Writer / Output Theory (`WriterTheory W`):**
   Monoid-action equations `tell 1 = id` and `tell w₁ ; tell w₂ = tell (w₁ * w₂)`, proving
   the exact monad isomorphism `pp03_writer_theory_iso : FreeTheory (WriterTheory W) ≃ WriterM W`.
5. **Sum vs. Tensor Separation (`pp03_state_exc_sum_vs_tensor_separation`):**
   Demonstrates the Hyland–Plotkin–Power distinction on `State + Except`: rollback state
   `S → Except E (X × S)` models the tensor product `StateTheory S ⊗ ExcTheory E`, whereas
   persistent state `S → Except E X × S` models the sum `StateTheory S ⊕ ExcTheory E` while
   strictly violating the tensor commutation law.
6. **Flagship Theorem 3 — Non-Algebraicity Sharpness:**
   - `pp03_catch_not_algebraic`: `catch` on `Except E` (for any `[Nonempty E]`) cannot be an
     algebraic operation because it intercepts errors in its body only, not in subsequent
     continuations `f`.
   - `pp03_local_algebraic_iff_id` & `pp03_local_not_algebraic`: `Reader.local g` is
     algebraic on `ReaderM R` if and only if `g = id`.
   - `pp03_callCC_not_algebraic` & `pp03_reset_not_algebraic`: `callCC` and delimited
     `reset` on `ContM R` (for any nontrivial `R`) violate Kleisli naturality.
7. **Kernel-Verified Concrete Witnesses:**
   Executable `rfl`/`decide` witnesses for state normalization, exception handling traces,
   and `catch`/`local`/`callCC` non-algebraicity separations.
-/

namespace PNP.PP03StateExceptionAndNonAlgTheorem

open PNP.PP03AlgebraicOpAndGenericEffectCore
open PNP.PP03FreeModelAndHandlerCore

/-! ## Section 1: Global State Theory (`StateTheory S ≃ StateM' S`) -/

/-- Operation symbols for the theory of global state: `get` (lookup) and `put` (update). -/
inductive StateOp : Type where
  /- Read the current state. -/
  | get : StateOp
  /- Overwrite the current state. -/
  | put : StateOp
  deriving DecidableEq

/-- Effect signature for global state over an arbitrary state type `S`. -/
def StateSig (S : Type) : EffSig where
  Op := StateOp
  Param := fun
    | .get => Unit
    | .put => S
  Arity := fun
    | .get => S
    | .put => Unit

/-- Smart constructor for a `get` node in `Free (StateSig S) X`. -/
def freeGet {S X : Type} (k : S → Free (StateSig S) X) : Free (StateSig S) X :=
  .op .get () k

/-- Smart constructor for a `put` node in `Free (StateSig S) X`. -/
def freePut {S X : Type} (s : S) (t : Free (StateSig S) X) : Free (StateSig S) X :=
  .op .put s (fun _ => t)

/-- Index type for Plotkin–Power's four equational axioms of global state. -/
inductive StateEqIdx (S : Type) : Type where
  /- `get (fun s => get (fun s' => k s s')) = get (fun s => k s s)`. -/
  | getGet : StateEqIdx S
  /- `get (fun s => put s t) = t`. -/
  | getPut : StateEqIdx S
  /- `put s (get k) = put s (k s)`. -/
  | putGet : S → StateEqIdx S
  /- `put s₁ (put s₂ t) = put s₂ t`. -/
  | putPut : S → S → StateEqIdx S

/-- Plotkin–Power's equational theory of global state over an arbitrary state space `S`. -/
def StateTheory (S : Type) : EffTheory (StateSig S) where
  Idx := StateEqIdx S
  eqs := fun
    | .getGet =>
      { Var := S × S
        lhs := freeGet (fun s => freeGet (fun s' => .pure (s, s')))
        rhs := freeGet (fun s => .pure (s, s)) }
    | .getPut =>
      { Var := Unit
        lhs := freeGet (fun s => freePut s (.pure ()))
        rhs := .pure () }
    | .putGet s =>
      { Var := S
        lhs := freePut s (freeGet .pure)
        rhs := freePut s (.pure s) }
    | .putPut s₁ s₂ =>
      { Var := Unit
        lhs := freePut s₁ (freePut s₂ (.pure ()))
        rhs := freePut s₂ (.pure ()) }

/-- Generic effect for `get` on `StateM' S`: `() ↦ fun s => (s, s)`. -/
def stateGetGenEff (S : Type) : GenEff (StateM' S) Unit S :=
  fun _ s => (s, s)

/-- Generic effect for `put` on `StateM' S`: `s ↦ fun _ => ((), s)`. -/
def statePutGenEff (S : Type) : GenEff (StateM' S) S Unit :=
  fun s _ => ((), s)

/-- Algebraic operation for `get` on `StateM' S` produced by Plotkin–Power Theorem 1. -/
def stateGetAlgOp (S : Type) : AlgOp (StateM' S) Unit S :=
  genEffToAlgOp (stateGetGenEff S)

/-- Algebraic operation for `put` on `StateM' S` produced by Plotkin–Power Theorem 1. -/
def statePutAlgOp (S : Type) : AlgOp (StateM' S) S Unit :=
  genEffToAlgOp (statePutGenEff S)

/-- Plotkin–Power Theorem 1 recovers the exact `get` and `put` generic effects on `StateM' S`. -/
theorem state_algOp_genEff_correspondence (S : Type) :
    algOpToGenEff (stateGetAlgOp S) = stateGetGenEff S ∧
    algOpToGenEff (statePutAlgOp S) = statePutGenEff S :=
  ⟨algOpToGenEff_genEffToAlgOp (stateGetGenEff S),
   algOpToGenEff_genEffToAlgOp (statePutGenEff S)⟩

/-- Generic-effect family interpreting `StateSig S` inside `StateM' S`. -/
def stateGenEffFamily (S : Type) :
    ∀ σ : (StateSig S).Op, GenEff (StateM' S) ((StateSig S).Param σ) ((StateSig S).Arity σ)
  | .get => stateGetGenEff S
  | .put => statePutGenEff S

/-- Every `StateM' S X` carries a canonical `StateTheory S`-model. -/
def stateTheoryModel (S X : Type) : TheoryModel (StateTheory S) (StateM' S X) where
  alg := fun σ p k => PPMonad.bind (stateGenEffFamily S σ p) k
  satisfies := fun i ρ => by
    cases i with
    | getGet => rfl
    | getPut => rfl
    | putGet s => rfl
    | putPut s₁ s₂ => rfl

/-- Canonical monad morphism `evalStateHom : FreeTheory (StateTheory S) → StateM' S`. -/
def evalStateHom (S : Type) : PPMonadHom (FreeTheory (StateTheory S)) (StateM' S) :=
  FreeTheory.interpretMonad (StateTheory S) (stateGenEffFamily S) (fun X i ρ =>
    (stateTheoryModel S X).satisfies i ρ)

/-- Direct evaluation of a free state tree `Free (StateSig S) X` in `StateM' S X`. -/
def evalStateTree {S X : Type} : Free (StateSig S) X → StateM' S X
  | .pure x => fun s => (x, s)
  | .op .get () k => fun s => evalStateTree (k s) s
  | .op .put s₀ k => fun _ => evalStateTree (k ()) s₀

/-- `evalStateHom` agrees with `evalStateTree` on representatives. -/
theorem evalStateHom_mk {S X : Type} (t : Free (StateSig S) X) :
    (evalStateHom S).toFun (FreeTheory.mk (StateTheory S) t) = evalStateTree t := by
  induction t with
  | pure x => rfl
  | op σ p k ih =>
    cases σ with
    | get =>
      cases p
      funext s
      exact congrFun (ih s) s
    | put =>
      funext s
      exact congrFun (ih ()) p

/-- Normal-form state tree encoding any state transformer `f : S → X × S`: read `s`, write
`(f s).2`, and return `(f s).1`. Works for arbitrary (even infinite) `S`. -/
def stateToFree {S X : Type} (f : StateM' S X) : Free (StateSig S) X :=
  freeGet (fun s => freePut (f s).2 (.pure (f s).1))

/-- Derived state equation `get-get` on `Free (StateSig S) X`. -/
theorem stateEq_getGet {S X : Type} (k : S → S → Free (StateSig S) X) :
    TheoryEq (StateTheory S)
      (freeGet (fun s => freeGet (fun s' => k s s')))
      (freeGet (fun s => k s s)) :=
  TheoryEq.axiom_inst (T := StateTheory S) StateEqIdx.getGet (fun (p : S × S) => k p.1 p.2)

/-- Derived state equation `get-put` on `Free (StateSig S) X`. -/
theorem stateEq_getPut {S X : Type} (t : Free (StateSig S) X) :
    TheoryEq (StateTheory S) (freeGet (fun s => freePut s t)) t :=
  TheoryEq.axiom_inst (T := StateTheory S) StateEqIdx.getPut (fun _ => t)

/-- Derived state equation `put-get` on `Free (StateSig S) X`. -/
theorem stateEq_putGet {S X : Type} (s : S) (k : S → Free (StateSig S) X) :
    TheoryEq (StateTheory S) (freePut s (freeGet k)) (freePut s (k s)) :=
  TheoryEq.axiom_inst (T := StateTheory S) (StateEqIdx.putGet s) k

/-- Derived state equation `put-put` on `Free (StateSig S) X`. -/
theorem stateEq_putPut {S X : Type} (s₁ s₂ : S) (t : Free (StateSig S) X) :
    TheoryEq (StateTheory S) (freePut s₁ (freePut s₂ t)) (freePut s₂ t) :=
  TheoryEq.axiom_inst (T := StateTheory S) (StateEqIdx.putPut s₁ s₂) (fun _ => t)

/-- Derived law `get-const`: discarding a state read is a no-op, derived purely from
`get-get` and `get-put`. -/
theorem stateEq_getConst {S X : Type} (t : Free (StateSig S) X) :
    TheoryEq (StateTheory S) (freeGet (fun _ => t)) t := by
  have h1 : TheoryEq (StateTheory S)
      (freeGet (fun _ => t))
      (freeGet (fun _ => freeGet (fun s' => freePut s' t))) :=
    TheoryEq.cong (T := StateTheory S) StateOp.get () (fun _ => TheoryEq.symm (stateEq_getPut t))
  have h2 : TheoryEq (StateTheory S)
      (freeGet (fun _ => freeGet (fun s' => freePut s' t)))
      (freeGet (fun s => freePut s t)) :=
    stateEq_getGet (fun _ s' => freePut s' t)
  exact TheoryEq.trans h1 (TheoryEq.trans h2 (stateEq_getPut t))

/-- Every state tree is provably equivalent in `StateTheory S` to the normal form
`stateToFree (evalStateTree t)`. -/
theorem stateToFree_evalStateTree {S X : Type} (t : Free (StateSig S) X) :
    TheoryEq (StateTheory S) (stateToFree (evalStateTree t)) t := by
  induction t with
  | pure x =>
    exact stateEq_getPut (.pure x)
  | op σ p k ih =>
    cases σ with
    | get =>
      cases p
      have hcong : TheoryEq (StateTheory S)
          (freeGet (fun s => stateToFree (evalStateTree (k s))))
          (freeGet k) :=
        TheoryEq.cong (T := StateTheory S) StateOp.get () ih
      have hgg : TheoryEq (StateTheory S)
          (freeGet (fun s => stateToFree (evalStateTree (k s))))
          (stateToFree (evalStateTree (freeGet k))) :=
        stateEq_getGet (fun s s' => freePut (evalStateTree (k s) s').2 (.pure (evalStateTree (k s) s').1))
      exact TheoryEq.trans (TheoryEq.symm hgg) hcong
    | put =>
      have hk : k = fun _ => k () := by
        funext u
        cases u
        rfl
      rw [hk]
      let p' : S := p
      have hstep1 : TheoryEq (StateTheory S)
          (stateToFree (evalStateTree (freePut p' (k ()))))
          (freePut (evalStateTree (k ()) p').2 (.pure (evalStateTree (k ()) p').1)) :=
        stateEq_getConst (freePut (evalStateTree (k ()) p').2 (.pure (evalStateTree (k ()) p').1))
      have hstep2 : TheoryEq (StateTheory S)
          (freePut p' (freePut (evalStateTree (k ()) p').2 (.pure (evalStateTree (k ()) p').1)))
          (freePut (evalStateTree (k ()) p').2 (.pure (evalStateTree (k ()) p').1)) :=
        stateEq_putPut p' _ _
      have hstep3 : TheoryEq (StateTheory S)
          (freePut p' (stateToFree (evalStateTree (k ()))))
          (freePut p' (freePut (evalStateTree (k ()) p').2 (.pure (evalStateTree (k ()) p').1))) :=
        stateEq_putGet p' (fun s => freePut (evalStateTree (k ()) s).2 (.pure (evalStateTree (k ()) s).1))
      have hstep4 : TheoryEq (StateTheory S)
          (freePut p' (stateToFree (evalStateTree (k ()))))
          (freePut p' (k ())) :=
        TheoryEq.cong (T := StateTheory S) StateOp.put p' (fun _ => ih ())
      exact TheoryEq.trans hstep1
        (TheoryEq.trans (TheoryEq.symm hstep2)
          (TheoryEq.trans (TheoryEq.symm hstep3) hstep4))

/-- **Flagship Theorem 2a (Plotkin–Power 2002/2003 Global State Characterization):**
For EVERY state type `S` (finite or infinite), the free-model monad
`FreeTheory (StateTheory S)` is isomorphic as a strong monad to `StateM' S` (`S → X × S`). -/
noncomputable def pp03_state_theory_iso (S : Type) :
    PPMonadIso (FreeTheory (StateTheory S)) (StateM' S) :=
  PPMonadIso.ofInv
    (evalStateHom S)
    (fun f => FreeTheory.mk (StateTheory S) (stateToFree f))
    (fun q => by
      refine Quotient.inductionOn q (fun t => ?_)
      change FreeTheory.mk (StateTheory S)
          (stateToFree ((evalStateHom S).toFun (FreeTheory.mk (StateTheory S) t))) =
        FreeTheory.mk (StateTheory S) t
      rw [evalStateHom_mk]
      exact Quotient.sound (stateToFree_evalStateTree t))
    (fun f => by
      rw [evalStateHom_mk]
      funext s
      rfl)

/-! ## Section 2: Exceptions Theory (`Free (ExcSig E) ≃ FreeTheory (ExcTheory E) ≃ Except E`) -/

/-- Operation symbol for the theory of exceptions: `raise`. -/
inductive ExcOp : Type where
  /- Abort with an exception value. -/
  | raise : ExcOp
  deriving DecidableEq

/-- Effect signature for exceptions over exception type `E` (nullary arity `Empty`). -/
def ExcSig (E : Type) : EffSig where
  Op := ExcOp
  Param := fun _ => E
  Arity := fun _ => Empty

/-- Empty equational theory for exceptions (Plotkin–Power 2003: exceptions have zero axioms). -/
def ExcTheory (E : Type) : EffTheory (ExcSig E) where
  Idx := Empty
  eqs := Empty.elim

/-- Generic effect for `raise` on `Except E`. -/
def excRaiseGenEff (E : Type) : GenEff (Except E) E Empty :=
  fun e => Except.error e

/-- Algebraic operation for `raise` on `Except E` produced by Theorem 1. -/
def excRaiseAlgOp (E : Type) : AlgOp (Except E) E Empty :=
  genEffToAlgOp (excRaiseGenEff E)

/-- Direct evaluation of a free exception tree into `Except E X`. -/
def evalExcTree {E X : Type} : Free (ExcSig E) X → Except E X
  | .pure x => .ok x
  | .op .raise e _ => .error e

/-- Backward embedding `Except E X → Free (ExcSig E) X`. -/
def excToFree {E X : Type} : Except E X → Free (ExcSig E) X
  | .ok x => .pure x
  | .error e => .op .raise e Empty.elim

/-- Monad morphism `Free (ExcSig E) → Except E`. -/
def evalExcFreeHom (E : Type) : PPMonadHom (Free (ExcSig E)) (Except E) where
  toFun := evalExcTree
  map_pure := fun _ => rfl
  map_bind := fun m f => by
    cases m with
    | pure x => rfl
    | op σ e k =>
      cases σ
      rfl

/-- **Flagship Theorem 2b (Exceptions Free-Monad Characterization):**
`Free (ExcSig E)` is isomorphic as a strong monad to `Except E`. -/
def pp03_exc_free_iso (E : Type) : PPMonadIso (Free (ExcSig E)) (Except E) :=
  PPMonadIso.ofInv
    (evalExcFreeHom E)
    excToFree
    (fun m => by
      cases m with
      | pure x => rfl
      | op σ e k =>
        cases σ
        show Free.op (Sig := ExcSig E) ExcOp.raise e Empty.elim =
          Free.op (Sig := ExcSig E) ExcOp.raise e k
        congr 1
        funext a
        exact Empty.elim a)
    (fun r => by cases r <;> rfl)

/-- Every `TheoryEq (ExcTheory E)` relation collapses to propositional equality. -/
theorem excTheoryEq_iff_eq {E X : Type} {t₁ t₂ : Free (ExcSig E) X} :
    TheoryEq (ExcTheory E) t₁ t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | axiom_inst i _ => exact Empty.elim i
    | cong σ p _ ih =>
      congr 1
      funext a
      exact ih a
  · intro h
    rw [h]
    exact TheoryEq.refl t₂

/-- Generic-effect family interpreting `ExcSig E` inside `Except E`. -/
def excGenEffFamily (E : Type) :
    ∀ σ : (ExcSig E).Op, GenEff (Except E) ((ExcSig E).Param σ) ((ExcSig E).Arity σ)
  | .raise => excRaiseGenEff E

/-- **Flagship Theorem 2b' (Exceptions Quotient-Theory Characterization):**
`FreeTheory (ExcTheory E)` is isomorphic as a strong monad to `Except E`. -/
noncomputable def pp03_exc_theory_iso (E : Type) :
    PPMonadIso (FreeTheory (ExcTheory E)) (Except E) :=
  PPMonadIso.ofInv
    (FreeTheory.interpretMonad (ExcTheory E) (excGenEffFamily E) (fun _ i _ => Empty.elim i))
    (fun r => FreeTheory.mk (ExcTheory E) (excToFree r))
    (fun q => by
      refine Quotient.inductionOn q (fun t => ?_)
      cases t with
      | pure x => rfl
      | op σ e k =>
        cases σ
        change FreeTheory.mk (ExcTheory E) (Free.op (Sig := ExcSig E) ExcOp.raise e Empty.elim) =
          FreeTheory.mk (ExcTheory E) (Free.op (Sig := ExcSig E) ExcOp.raise e k)
        apply Quotient.sound
        change TheoryEq (ExcTheory E) _ _
        rw [excTheoryEq_iff_eq]
        congr 1
        funext a
        exact Empty.elim a)
    (fun r => by cases r <;> rfl)

/-! ## Section 3: Nondeterminism / Semilattice Theory (`ChoiceTheory ≃ Finset`) -/

/-- Operation symbols for finite nondeterminism: binary `or` and nullary `fail`. -/
inductive ChoiceOp : Type where
  /- Nondeterministic binary choice. -/
  | or : ChoiceOp
  /- Nondeterministic failure (empty choice). -/
  | fail : ChoiceOp
  deriving DecidableEq

/-- Effect signature for nondeterminism with failure. -/
def ChoiceSig : EffSig where
  Op := ChoiceOp
  Param := fun _ => Unit
  Arity := fun
    | .or => Bool
    | .fail => Empty

/-- Smart constructor for binary choice in `Free ChoiceSig X`. -/
def freeOr {X : Type} (t₁ t₂ : Free ChoiceSig X) : Free ChoiceSig X :=
  .op .or () (fun b : Bool => match b with | true => t₁ | false => t₂)

/-- Smart constructor for failure in `Free ChoiceSig X`. -/
def freeFail {X : Type} : Free ChoiceSig X :=
  .op .fail () Empty.elim

/-- Index type for bounded join-semilattice equations (ACI + unit). -/
inductive ChoiceEqIdx : Type where
  /- Associativity of `or`. -/
  | assoc : ChoiceEqIdx
  /- Commutativity of `or`. -/
  | comm : ChoiceEqIdx
  /- Idempotence of `or`. -/
  | idem : ChoiceEqIdx
  /- Left unit law `or fail t = t`. -/
  | failLeft : ChoiceEqIdx
  /- Right unit law `or t fail = t`. -/
  | failRight : ChoiceEqIdx

/-- Equational theory of finite nondeterminism (bounded join-semilattice). -/
def ChoiceTheory : EffTheory ChoiceSig where
  Idx := ChoiceEqIdx
  eqs := fun
    | .assoc =>
      { Var := Fin 3
        lhs := freeOr (freeOr (.pure 0) (.pure 1)) (.pure 2)
        rhs := freeOr (.pure 0) (freeOr (.pure 1) (.pure 2)) }
    | .comm =>
      { Var := Fin 2
        lhs := freeOr (.pure 0) (.pure 1)
        rhs := freeOr (.pure 1) (.pure 0) }
    | .idem =>
      { Var := Unit
        lhs := freeOr (.pure ()) (.pure ())
        rhs := .pure () }
    | .failLeft =>
      { Var := Unit
        lhs := freeOr freeFail (.pure ())
        rhs := .pure () }
    | .failRight =>
      { Var := Unit
        lhs := freeOr (.pure ()) freeFail
        rhs := .pure () }

/-- `Finset X` is a sound model of `ChoiceTheory` via `(∪, ∅)`. -/
def choiceFinsetModel (X : Type) [DecidableEq X] :
    TheoryModel ChoiceTheory (Finset X) where
  alg := fun
    | .or, (), k => k true ∪ k false
    | .fail, (), _ => ∅
  satisfies := fun i ρ => by
    cases i with
    | assoc => exact Finset.union_assoc (ρ (0 : Fin 3)) (ρ (1 : Fin 3)) (ρ (2 : Fin 3))
    | comm => exact Finset.union_comm (ρ (0 : Fin 2)) (ρ (1 : Fin 2))
    | idem => exact Finset.union_idempotent (ρ ())
    | failLeft => exact Finset.empty_union (ρ ())
    | failRight => exact Finset.union_empty (ρ ())

/-- `Set X` is also a sound model of `ChoiceTheory` (requiring no `DecidableEq`). -/
def choiceSetModel (X : Type) : TheoryModel ChoiceTheory (Set X) where
  alg := fun
    | .or, (), k => k true ∪ k false
    | .fail, (), _ => ∅
  satisfies := fun i ρ => by
    cases i with
    | assoc => exact Set.union_assoc (ρ (0 : Fin 3)) (ρ (1 : Fin 3)) (ρ (2 : Fin 3))
    | comm => exact Set.union_comm (ρ (0 : Fin 2)) (ρ (1 : Fin 2))
    | idem => exact Set.union_self (ρ ())
    | failLeft => exact Set.empty_union (ρ ())
    | failRight => exact Set.union_empty (ρ ())

/-- Quotient binary choice operation on `FreeTheory ChoiceTheory X`. -/
noncomputable def qOr {X : Type} (a b : FreeTheory ChoiceTheory X) :
    FreeTheory ChoiceTheory X :=
  FreeTheory.qOp ChoiceTheory ChoiceOp.or () (fun c : Bool => match c with | true => a | false => b)

/-- Quotient failure element in `FreeTheory ChoiceTheory X`. -/
def qFail {X : Type} : FreeTheory ChoiceTheory X :=
  FreeTheory.mk ChoiceTheory freeFail

/-- `qOr` on quotient representatives equals `mk (freeOr t₁ t₂)`. -/
theorem qOr_mk {X : Type} (t₁ t₂ : Free ChoiceSig X) :
    qOr (FreeTheory.mk ChoiceTheory t₁) (FreeTheory.mk ChoiceTheory t₂) =
      FreeTheory.mk ChoiceTheory (freeOr t₁ t₂) := by
  have hfn : (fun c : Bool => match c with
        | true => FreeTheory.mk ChoiceTheory t₁
        | false => FreeTheory.mk ChoiceTheory t₂) =
      (fun c : Bool => FreeTheory.mk ChoiceTheory (match c with | true => t₁ | false => t₂)) := by
    funext c
    cases c <;> rfl
  unfold qOr
  rw [hfn]
  exact FreeTheory.qOp_mk ChoiceTheory ChoiceOp.or ()
    (fun c : Bool => match c with | true => t₁ | false => t₂)

/-- Helper: folding `freeOr t₁ t₂` in `freeTheoryModel ChoiceTheory X` gives `qOr` of the folds. -/
theorem fold_freeOr_freeTheory {V X : Type}
    (ρ : V → FreeTheory ChoiceTheory X) (t₁ t₂ : Free ChoiceSig V) :
    Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ (freeOr t₁ t₂) =
      qOr (Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ t₁)
        (Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ t₂) := by
  apply congrArg (FreeTheory.qOp ChoiceTheory (ChoiceOp.or : ChoiceSig.Op) ())
  funext b
  cases b <;> rfl

/-- Helper: folding `freeFail` in `freeTheoryModel ChoiceTheory X` gives `qFail`. -/
theorem fold_freeFail_freeTheory {V X : Type} (ρ : V → FreeTheory ChoiceTheory X) :
    Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ (freeFail (X := V)) =
      qFail (X := X) := by
  have hfun : (fun e : Empty =>
        Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ (Empty.elim e : Free ChoiceSig V)) =
      (fun e : Empty => FreeTheory.mk ChoiceTheory (Empty.elim e : Free ChoiceSig X)) := by
    funext e
    exact Empty.elim e
  exact (congrArg (FreeTheory.qOp ChoiceTheory (ChoiceOp.fail : ChoiceSig.Op) ()) hfun).trans
    (FreeTheory.qOp_mk ChoiceTheory ChoiceOp.fail () Empty.elim)

/-- Associativity of `qOr` in `FreeTheory ChoiceTheory X`. -/
theorem qOr_assoc {X : Type} (a b c : FreeTheory ChoiceTheory X) :
    qOr (qOr a b) c = qOr a (qOr b c) := by
  let ρ : Fin 3 → FreeTheory ChoiceTheory X
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  have h := (freeTheoryModel ChoiceTheory X).satisfies ChoiceEqIdx.assoc ρ
  change Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ
      (freeOr (freeOr (.pure 0) (.pure 1)) (.pure 2)) =
    Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ
      (freeOr (.pure 0) (freeOr (.pure 1) (.pure 2))) at h
  rw [fold_freeOr_freeTheory, fold_freeOr_freeTheory, fold_freeOr_freeTheory,
    fold_freeOr_freeTheory] at h
  exact h

/-- Commutativity of `qOr` in `FreeTheory ChoiceTheory X`. -/
theorem qOr_comm {X : Type} (a b : FreeTheory ChoiceTheory X) :
    qOr a b = qOr b a := by
  let ρ : Fin 2 → FreeTheory ChoiceTheory X
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
  have h := (freeTheoryModel ChoiceTheory X).satisfies ChoiceEqIdx.comm ρ
  change Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ (freeOr (.pure 0) (.pure 1)) =
    Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra ρ (freeOr (.pure 1) (.pure 0)) at h
  rw [fold_freeOr_freeTheory, fold_freeOr_freeTheory] at h
  exact h

/-- Idempotence of `qOr` in `FreeTheory ChoiceTheory X`. -/
theorem qOr_idem {X : Type} (a : FreeTheory ChoiceTheory X) :
    qOr a a = a := by
  have h := (freeTheoryModel ChoiceTheory X).satisfies ChoiceEqIdx.idem (fun _ => a)
  change Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra (fun _ => a)
      (freeOr (.pure ()) (.pure ())) = a at h
  rw [fold_freeOr_freeTheory] at h
  exact h

/-- Left identity law for `qFail` and `qOr`. -/
theorem qOr_fail_left {X : Type} (a : FreeTheory ChoiceTheory X) :
    qOr qFail a = a := by
  have h := (freeTheoryModel ChoiceTheory X).satisfies ChoiceEqIdx.failLeft (fun _ => a)
  change Free.fold (freeTheoryModel ChoiceTheory X).toEffAlgebra (fun _ => a)
      (freeOr freeFail (.pure ())) = a at h
  rw [fold_freeOr_freeTheory, fold_freeFail_freeTheory] at h
  exact h

/-- Right identity law for `qFail` and `qOr`. -/
theorem qOr_fail_right {X : Type} (a : FreeTheory ChoiceTheory X) :
    qOr a qFail = a := by
  rw [qOr_comm]
  exact qOr_fail_left a

noncomputable instance {X : Type} : Std.Commutative (qOr (X := X)) := ⟨qOr_comm⟩
noncomputable instance {X : Type} : Std.Associative (qOr (X := X)) := ⟨qOr_assoc⟩

/-- Forward map `FreeTheory ChoiceTheory X → Finset X` induced by the universal property
applied to `choiceFinsetModel X`. -/
def evalChoiceFinset {X : Type} [DecidableEq X] :
    FreeTheory ChoiceTheory X → Finset X :=
  FreeTheory.evalModel (choiceFinsetModel X) (fun x => {x})

/-- Backward map `Finset X → FreeTheory ChoiceTheory X` folding `qOr` over the finite set. -/
noncomputable def finsetToChoice {X : Type} [DecidableEq X] (s : Finset X) :
    FreeTheory ChoiceTheory X :=
  s.fold qOr qFail (FreeTheory.qPure ChoiceTheory)

/-- `finsetToChoice` absorbs an element already in `s` via idempotence. -/
theorem qOr_pure_finsetToChoice_of_mem {X : Type} [DecidableEq X]
    {a : X} {s : Finset X} (ha : a ∈ s) :
    qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice s) = finsetToChoice s := by
  have hsplit : insert a (s.erase a) = s := Finset.insert_erase ha
  have hnotmem : a ∉ s.erase a := Finset.notMem_erase a s
  calc
    qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice s)
        = qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice (insert a (s.erase a))) := by
          rw [hsplit]
    _ = qOr (FreeTheory.qPure ChoiceTheory a)
          (qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice (s.erase a))) := by
          simp only [finsetToChoice, Finset.fold_insert hnotmem]
    _ = qOr (qOr (FreeTheory.qPure ChoiceTheory a) (FreeTheory.qPure ChoiceTheory a))
          (finsetToChoice (s.erase a)) := by
          rw [qOr_assoc]
    _ = qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice (s.erase a)) := by
          rw [qOr_idem]
    _ = finsetToChoice (insert a (s.erase a)) := by
          simp only [finsetToChoice, Finset.fold_insert hnotmem]
    _ = finsetToChoice s := by rw [hsplit]

/-- `finsetToChoice` maps `Finset` union to `qOr`. -/
theorem finsetToChoice_union {X : Type} [DecidableEq X] (s₁ s₂ : Finset X) :
    finsetToChoice (s₁ ∪ s₂) = qOr (finsetToChoice s₁) (finsetToChoice s₂) := by
  induction s₁ using Finset.induction_on with
  | empty =>
    simp only [Finset.empty_union, finsetToChoice, Finset.fold_empty]
    exact (qOr_fail_left _).symm
  | @insert a s₁ ha ih =>
    rw [Finset.insert_union]
    have hfold : finsetToChoice (insert a s₁) =
        qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice s₁) := by
      simp only [finsetToChoice, Finset.fold_insert ha]
    rw [hfold, qOr_assoc, ← ih]
    by_cases hmem : a ∈ s₁ ∪ s₂
    · rw [Finset.insert_eq_of_mem hmem]
      exact (qOr_pure_finsetToChoice_of_mem hmem).symm
    · simp only [finsetToChoice, Finset.fold_insert hmem]

/-- **Flagship Theorem 2c (Nondeterminism / Semilattice Free-Model Isomorphism):**
For every `[DecidableEq X]`, the free bounded-semilattice model `FreeTheory ChoiceTheory X`
is in exact bijection with `Finset X`. -/
noncomputable def pp03_choice_finset_iso (X : Type) [DecidableEq X] :
    FreeTheory ChoiceTheory X ≃ Finset X where
  toFun := evalChoiceFinset
  invFun := finsetToChoice
  left_inv := fun q => by
    refine Quotient.inductionOn q (fun t => ?_)
    change finsetToChoice (evalChoiceFinset (FreeTheory.mk ChoiceTheory t)) =
      FreeTheory.mk ChoiceTheory t
    induction t with
    | pure x =>
      show finsetToChoice ({x} : Finset X) = FreeTheory.qPure ChoiceTheory x
      simp only [finsetToChoice, Finset.fold_singleton]
      exact qOr_fail_right _
    | op σ p k ih =>
      cases σ with
      | or =>
        cases p
        have hnode : FreeTheory.mk ChoiceTheory (Free.op (Sig := ChoiceSig) ChoiceOp.or () k) =
            qOr (FreeTheory.mk ChoiceTheory (k true)) (FreeTheory.mk ChoiceTheory (k false)) := by
          rw [qOr_mk]
          congr 1
          unfold freeOr
          congr 1
          funext b
          cases b <;> rfl
        have heval : evalChoiceFinset (FreeTheory.mk ChoiceTheory
              (Free.op (Sig := ChoiceSig) ChoiceOp.or () k)) =
            evalChoiceFinset (FreeTheory.mk ChoiceTheory (k true)) ∪
              evalChoiceFinset (FreeTheory.mk ChoiceTheory (k false)) := rfl
        rw [heval, finsetToChoice_union, ih true, ih false, ← hnode]
      | fail =>
        cases p
        have heval : evalChoiceFinset (FreeTheory.mk ChoiceTheory
            (Free.op (Sig := ChoiceSig) ChoiceOp.fail () k)) = ∅ := rfl
        rw [heval]
        show qFail = FreeTheory.mk ChoiceTheory (Free.op (Sig := ChoiceSig) ChoiceOp.fail () k)
        unfold qFail freeFail
        congr 1
        congr 1
        funext a
        exact Empty.elim a
  right_inv := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      have hfold : finsetToChoice (insert a s) =
          qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice s) := by
        simp only [finsetToChoice, Finset.fold_insert ha]
      rw [hfold]
      have heval : evalChoiceFinset (qOr (FreeTheory.qPure ChoiceTheory a) (finsetToChoice s)) =
          {a} ∪ evalChoiceFinset (finsetToChoice s) :=
        FreeTheory.evalModel_qOp (choiceFinsetModel X) (fun x => {x}) ChoiceOp.or ()
          (fun c : Bool => match c with | true => FreeTheory.qPure ChoiceTheory a | false => finsetToChoice s)
      rw [heval, ih]
      exact (Finset.insert_eq a s).symm

/-! ## Section 4: Writer / Output Theory (`WriterTheory W ≃ WriterM W`) -/

/-- Operation symbol for the writer (output) theory: `tell`. -/
inductive WriterOp : Type where
  /- Emit an output element `w : W`. -/
  | tell : WriterOp
  deriving DecidableEq

/-- Effect signature for monoid output over `W`. -/
def WriterSig (W : Type) : EffSig where
  Op := WriterOp
  Param := fun _ => W
  Arity := fun _ => Unit

/-- Smart constructor for a `tell` node in `Free (WriterSig W) X`. -/
def freeTell {W X : Type} (w : W) (t : Free (WriterSig W) X) : Free (WriterSig W) X :=
  .op .tell w (fun _ => t)

/-- Index type for the two monoid-action axioms of `WriterTheory W`. -/
inductive WriterEqIdx (W : Type) : Type where
  /- `tell 1 t = t`. -/
  | tellOne : WriterEqIdx W
  /- `tell w₁ (tell w₂ t) = tell (w₁ * w₂) t`. -/
  | tellMul : W → W → WriterEqIdx W

/-- Equational theory of writer / output effects for any monoid `W`. -/
def WriterTheory (W : Type) [Monoid W] : EffTheory (WriterSig W) where
  Idx := WriterEqIdx W
  eqs := fun
    | .tellOne =>
      { Var := Unit
        lhs := freeTell 1 (.pure ())
        rhs := .pure () }
    | .tellMul w₁ w₂ =>
      { Var := Unit
        lhs := freeTell w₁ (freeTell w₂ (.pure ()))
        rhs := freeTell (w₁ * w₂) (.pure ()) }

/-- Generic effect for `tell` on `WriterM W`: `w ↦ ((), w)`. -/
def writerTellGenEff (W : Type) : GenEff (WriterM W) W Unit :=
  fun w => ((), w)

/-- Every `WriterM W X` carries a canonical `WriterTheory W`-model. -/
def writerTheoryModel (W X : Type) [Monoid W] :
    TheoryModel (WriterTheory W) (WriterM W X) where
  alg := fun .tell w k => PPMonad.bind (writerTellGenEff W w) k
  satisfies := fun i ρ => by
    cases i with
    | tellOne =>
      show (let r := ρ (); (r.1, 1 * r.2)) = ρ ()
      rcases ρ () with ⟨x, w⟩
      simp
    | tellMul w₁ w₂ =>
      show (let r := (let r' := ρ (); (r'.1, w₂ * r'.2)); (r.1, w₁ * r.2)) =
        (let r := ρ (); (r.1, (w₁ * w₂) * r.2))
      rcases ρ () with ⟨x, w⟩
      simp [mul_assoc]

/-- Canonical monad morphism `evalWriterHom : FreeTheory (WriterTheory W) → WriterM W`. -/
def evalWriterHom (W : Type) [Monoid W] :
    PPMonadHom (FreeTheory (WriterTheory W)) (WriterM W) :=
  FreeTheory.interpretMonad (WriterTheory W) (fun _ => writerTellGenEff W)
    (fun X i ρ => (writerTheoryModel W X).satisfies i ρ)

/-- Direct evaluation of a free writer tree in `WriterM W X`. -/
def evalWriterTree {W X : Type} [Monoid W] : Free (WriterSig W) X → WriterM W X
  | .pure x => (x, 1)
  | .op .tell (w : W) k =>
    let r := evalWriterTree (k ())
    (r.1, w * r.2)

/-- `evalWriterHom` agrees with `evalWriterTree` on representatives. -/
theorem evalWriterHom_mk {W X : Type} [Monoid W] (t : Free (WriterSig W) X) :
    (evalWriterHom W).toFun (FreeTheory.mk (WriterTheory W) t) = evalWriterTree t := by
  induction t with
  | pure x => rfl
  | op σ w k ih =>
    cases σ
    let w' : W := w
    change (let r := (evalWriterHom W).toFun (FreeTheory.mk (WriterTheory W) (k ())); (r.1, w' * r.2)) = _
    rw [ih ()]
    rfl

/-- Normal-form writer tree `writerToFree (x, w) = tell w (pure x)`. -/
def writerToFree {W X : Type} (p : WriterM W X) : Free (WriterSig W) X :=
  freeTell p.2 (.pure p.1)

/-- Every writer tree is provably equivalent in `WriterTheory W` to
`writerToFree (evalWriterTree t)`. -/
theorem writerToFree_evalWriterTree {W X : Type} [Monoid W] (t : Free (WriterSig W) X) :
    TheoryEq (WriterTheory W) (writerToFree (evalWriterTree t)) t := by
  induction t with
  | pure x =>
    exact TheoryEq.axiom_inst (T := WriterTheory W) WriterEqIdx.tellOne (fun _ => .pure x)
  | op σ w k ih =>
    cases σ
    have hk : k = fun _ => k () := by
      funext u
      cases u
      rfl
    rw [hk]
    let w' : W := w
    have hmul : TheoryEq (WriterTheory W)
        (freeTell w' (writerToFree (evalWriterTree (k ()))))
        (writerToFree (evalWriterTree (freeTell w' (k ())))) :=
      TheoryEq.axiom_inst (T := WriterTheory W) (WriterEqIdx.tellMul w' (evalWriterTree (k ())).2)
        (fun _ => .pure (evalWriterTree (k ())).1)
    have hcong : TheoryEq (WriterTheory W)
        (freeTell w' (writerToFree (evalWriterTree (k ()))))
        (freeTell w' (k ())) :=
      TheoryEq.cong (T := WriterTheory W) WriterOp.tell w' (fun _ => ih ())
    exact TheoryEq.trans (TheoryEq.symm hmul) hcong

/-- **Flagship Theorem 2d (Writer / Output Free-Model Isomorphism):**
For every monoid `W`, `FreeTheory (WriterTheory W)` is isomorphic as a strong monad to
`WriterM W` (`X × W`). -/
noncomputable def pp03_writer_theory_iso (W : Type) [Monoid W] :
    PPMonadIso (FreeTheory (WriterTheory W)) (WriterM W) :=
  PPMonadIso.ofInv
    (evalWriterHom W)
    (fun p => FreeTheory.mk (WriterTheory W) (writerToFree p))
    (fun q => by
      refine Quotient.inductionOn q (fun t => ?_)
      change FreeTheory.mk (WriterTheory W)
          (writerToFree ((evalWriterHom W).toFun (FreeTheory.mk (WriterTheory W) t))) =
        FreeTheory.mk (WriterTheory W) t
      rw [evalWriterHom_mk]
      exact Quotient.sound (writerToFree_evalWriterTree t))
    (fun p => by
      rw [evalWriterHom_mk]
      rcases p with ⟨x, w⟩
      simp [evalWriterTree, writerToFree, freeTell])

/-! ## Section 5: Hyland–Plotkin–Power Sum vs. Tensor Separation (`State + Except`) -/

/-- Transactional (rollback) `State + Except` carrier `S → Except E (X × S)`: raising an
exception discards state updates, so `State` and `Except` commute and form a tensor model. -/
def rollbackStateExcModel (S E X : Type) :
    TheoryModel (EffTheory.tensor (StateTheory S) (ExcTheory E)) (S → Except E (X × S)) :=
  (tensor_model_equiv (StateTheory S) (ExcTheory E) (S → Except E (X × S))).symm
    ⟨( { alg := fun
           | .get, (), k => fun s => k s s
           | .put, s₀, k => fun _ => k () s₀
         satisfies := fun i ρ => by cases i <;> rfl },
       { alg := fun .raise e _ => fun _ => .error e
         satisfies := fun i _ => Empty.elim i } ),
     fun σ₁ p₁ σ₂ p₂ k => by
       cases σ₁ <;> cases σ₂ <;> rfl⟩

/-- Persistent-state `State + Except` carrier `S → Except E X × S`: raising an exception
preserves the state written prior to `raise`. It models the sum `StateTheory S ⊕ ExcTheory E`. -/
def persistentStateModel (S E X : Type) : TheoryModel (StateTheory S) (S → Except E X × S) where
  alg := fun
    | .get, (), k => fun s => k s s
    | .put, s₀, k => fun _ => k () s₀
  satisfies := fun i ρ => by cases i <;> rfl

/-- Persistent-state `Except E` algebra on `S → Except E X × S`. -/
def persistentExcModel (S E X : Type) : TheoryModel (ExcTheory E) (S → Except E X × S) where
  alg := fun .raise e _ => fun s => (.error e, s)
  satisfies := fun i _ => Empty.elim i

/-- Combined sum-of-theories model on persistent `State + Except`. -/
def persistentStateExcSumModel (S E X : Type) :
    TheoryModel (EffTheory.sum (StateTheory S) (ExcTheory E)) (S → Except E X × S) :=
  (sum_model_equiv (StateTheory S) (ExcTheory E) (S → Except E X × S)).symm
    (persistentStateModel S E X, persistentExcModel S E X)

/-- **Sum vs. Tensor Separation (`pp03_state_exc_sum_vs_tensor_separation`):**
Whenever `S` has two distinct states `s₁ ≠ s₂` and `E` is nonempty, persistent `State + Except`
models the sum theory `StateTheory S ⊕ ExcTheory E`, whereas its `State` and `Except`
algebras strictly violate the tensor commutation law (`put s₂ (raise e) ≠ raise e`). -/
theorem pp03_state_exc_sum_vs_tensor_separation {S E X : Type}
    (s₁ s₂ : S) (hne : s₁ ≠ s₂) (e : E) :
    ¬ AlgebrasCommute
      (persistentStateModel S E X).toEffAlgebra
      (persistentExcModel S E X).toEffAlgebra := by
  intro hcomm
  have h := hcomm .put s₂ .raise e (fun _ a => Empty.elim a)
  have hval := congrFun h s₁
  simp only [persistentStateModel, persistentExcModel, Prod.mk.injEq] at hval
  exact hne hval.2.symm

/-! ## Section 6: Flagship Theorem 3 — Non-Algebraicity of `catch`, `local`, `callCC`, `reset` -/

/-- Exception handler `catch m h` on `Except E`: returns `m` on success, or recovers from
`Except.error e` via `h e`. -/
def exceptCatch {E X : Type} (m : Except E X) (h : E → Except E X) : Except E X :=
  match m with
  | .ok x => .ok x
  | .error e => h e

/-- **Direct Kleisli-Naturality Violation for `catch` (`pp03_catch_violates_algebraicity`):**
For ANY `e : E`, `catch` recovers errors in its first argument only and does NOT intercept
errors raised later by the continuation `f`, directly violating Kleisli sequencing
naturality `bind (catch m h) f = catch (bind m f) (fun e' => bind (h e') f)`. -/
theorem pp03_catch_violates_algebraicity {E : Type} (e : E) :
    let m : Except E Nat := .ok 0
    let h : E → Except E Nat := fun _ => .ok 1
    let f : Nat → Except E Nat := fun n => if n = 0 then .error e else .ok 1
    PPMonad.bind (exceptCatch m h) f = Except.error e ∧
    exceptCatch (PPMonad.bind m f) (fun e' => PPMonad.bind (h e') f) = Except.ok 1 ∧
    PPMonad.bind (exceptCatch m h) f ≠
      exceptCatch (PPMonad.bind m f) (fun e' => PPMonad.bind (h e') f) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h

/-- Two-error separation witness for `catch`: when `m = error e`, `h e = ok 0`, and
`f _ = error e'` (`e' ≠ e`), `catch` handles `m`'s error `e` while leaving `f`'s error `e'`
uncaught (`error e'`), whereas pushing `f` inside `catch` with a handler distinguishing `e'`
produces a strictly distinct result. -/
theorem pp03_catch_two_error_witness {E : Type} [DecidableEq E] {e e' : E} (hne : e ≠ e') :
    let m : Except E Nat := .error e
    let h : E → Except E Nat := fun err => if err = e then .ok 0 else .ok 1
    let f : Nat → Except E Nat := fun n => if n = 0 then .error e' else .ok 2
    PPMonad.bind (exceptCatch m h) f = Except.error e' ∧
    exceptCatch (PPMonad.bind (exceptCatch m h) f) (fun err => if err = e' then .ok 9 else .error err) =
      Except.ok 9 ∧
    (PPMonad.bind (exceptCatch (.ok 0) h) (fun n => if n = 0 then .error e' else .ok 2) ≠
      exceptCatch (PPMonad.bind (.ok 0) (fun n => if n = 0 then .error e' else .ok 2))
        (fun err => PPMonad.bind (h err) (fun n => if n = 0 then .error e' else .ok 2))) := by
  have h1 : PPMonad.bind (exceptCatch (Except.error e) (fun err => if err = e then Except.ok 0 else Except.ok 1))
      (fun n => if n = 0 then Except.error e' else Except.ok 2) = Except.error e' := by
    simp [exceptCatch, PPMonad.bind]
  have h2 : exceptCatch (Except.error e') (fun err => if err = e' then Except.ok 9 else Except.error err) =
      Except.ok 9 := by
    simp [exceptCatch]
  refine ⟨h1, by rw [h1]; exact h2, ?_⟩
  simp [exceptCatch, PPMonad.bind, hne.symm]

/-- Package a `catch` body `m` and handler `h` as an `(Option E)`-indexed family of
computations (`none ↦ m`, `some e ↦ h e`). -/
def catchArgs {E X : Type} (m : Except E X) (h : E → Except E X) : Option E → Except E X
  | none => m
  | some e => h e

/-- **Flagship Theorem 3a (Plotkin–Power 2003 Non-Algebraicity of `catch`):**
For ANY nonempty exception type `E`, `exceptCatch` CANNOT be represented as an algebraic
operation `AlgOp (Except E) Unit (Option E)` (taking body `k none` and handler
`fun e => k (some e)`), nor even as a constant-recovery binary algebraic operation
`AlgOp (Except E) Unit Bool`. -/
theorem pp03_catch_not_algebraic {E : Type} (hE : Nonempty E) :
    (¬ ∃ α : AlgOp (Except E) Unit (Option E),
      ∀ {X : Type} (m : Except E X) (h : E → Except E X),
        α.op () (catchArgs m h) = exceptCatch m h) ∧
    (¬ ∃ α : AlgOp (Except E) Unit Bool,
      ∀ {X : Type} (m h : Except E X),
        α.op () (fun b => if b then m else h) = exceptCatch m (fun _ => h)) := by
  rcases hE with ⟨e⟩
  constructor
  · rintro ⟨α, hα⟩
    let m : Except E Nat := .ok 0
    let h : E → Except E Nat := fun _ => .ok 1
    let f : Nat → Except E Nat := fun n => if n = 0 then .error e else .ok 1
    have halg := α.algebraic () (catchArgs m h) f
    have hfun : (fun a => PPMonad.bind (catchArgs m h a) f) =
        catchArgs (PPMonad.bind m f) (fun e' => PPMonad.bind (h e') f) := by
      funext a
      cases a <;> rfl
    rw [hα m h, hfun, hα] at halg
    exact (pp03_catch_violates_algebraicity e).2.2 halg
  · rintro ⟨α, hα⟩
    let m : Except E Nat := .ok 0
    let h : Except E Nat := .ok 1
    let f : Nat → Except E Nat := fun n => if n = 0 then .error e else .ok 1
    have halg := α.algebraic () (fun b : Bool => if b then m else h) f
    have hfun : (fun b : Bool => PPMonad.bind (if b then m else h) f) =
        (fun b : Bool => if b then PPMonad.bind m f else PPMonad.bind h f) := by
      funext b
      cases b <;> rfl
    rw [hα m h, hfun, hα] at halg
    exact (pp03_catch_violates_algebraicity e).2.2 halg

/-- Reader environment-scoping combinator `local g m r = m (g r)`. -/
def readerLocal {R X : Type} (g : R → R)
    (m : PP03AlgebraicOpAndGenericEffectCore.ReaderM R X) :
    PP03AlgebraicOpAndGenericEffectCore.ReaderM R X :=
  fun r => m (g r)

/-- Reader generic effect `ask : R → R` returning the current environment. -/
def readerAsk {R : Type} : PP03AlgebraicOpAndGenericEffectCore.ReaderM R R :=
  fun r => r

/-- **Exact Characterization of `Reader.local` Algebraicity (`pp03_local_algebraic_iff_id`):**
`readerLocal g` is an algebraic operation on `ReaderM R` if and only if `g = id`. -/
theorem pp03_local_algebraic_iff_id {R : Type} (g : R → R) :
    (∃ α : AlgOp (PP03AlgebraicOpAndGenericEffectCore.ReaderM R) Unit Unit,
      ∀ {X : Type} (m : PP03AlgebraicOpAndGenericEffectCore.ReaderM R X),
        α.op () (fun _ => m) = readerLocal g m) ↔
    g = id := by
  constructor
  · rintro ⟨α, hα⟩
    funext r₀
    have halg := α.algebraic ()
      (fun _ : Unit => (PPMonad.pure () : PP03AlgebraicOpAndGenericEffectCore.ReaderM R Unit))
      (fun _ => readerAsk (R := R))
    have hfun : (fun _ : Unit => PPMonad.bind
          (PPMonad.pure () : PP03AlgebraicOpAndGenericEffectCore.ReaderM R Unit)
          (fun _ => readerAsk (R := R))) =
        (fun _ : Unit => readerAsk (R := R)) := rfl
    rw [hα, hfun, hα] at halg
    have hpt := congrFun halg r₀
    exact hpt.symm
  · intro hg
    subst hg
    refine ⟨{ op := fun _ k => k ()
              algebraic := fun _ _ _ => rfl }, ?_⟩
    intro X m
    rfl

/-- **Flagship Theorem 3b (Non-Algebraicity of `Reader.local`):**
For any non-identity environment modifier `g ≠ id`, `readerLocal g` violates Kleisli
naturality and cannot be an algebraic operation on `ReaderM R`. -/
theorem pp03_local_not_algebraic {R : Type} {g : R → R} (hg : g ≠ id) :
    ¬ ∃ α : AlgOp (PP03AlgebraicOpAndGenericEffectCore.ReaderM R) Unit Unit,
      ∀ {X : Type} (m : PP03AlgebraicOpAndGenericEffectCore.ReaderM R X),
        α.op () (fun _ => m) = readerLocal g m := by
  rw [pp03_local_algebraic_iff_id]
  exact hg

/-- Call-with-current-continuation (`callCC`) on `ContM R`. -/
def contCallCC {R X : Type} (body : (X → ContM R X) → ContM R X) : ContM R X :=
  fun c => body (fun x _ => c x) c

/-- Delimited control operator `reset` on `ContM R R`: runs `m` with the identity
continuation and passes the result to the outer continuation `c`. -/
def contReset {R : Type} (m : ContM R R) : ContM R R :=
  fun c => c (m id)

/-- Aborting continuation `abort r` on `ContM R`, which IS algebraic. -/
def contAbort {R X : Type} (r : R) : ContM R X :=
  fun _ => r

/-- **Flagship Theorem 3c (Non-Algebraicity of `Cont.callCC`):**
Whenever `R` has two distinct answer values `r₀ ≠ r₁`, `contCallCC` violates Kleisli
naturality: sequencing `f` after `callCC` runs `f` on values passed to the captured
continuation `k`, whereas pushing `f` inside `callCC` lets `k` abort past `f`. -/
theorem pp03_callCC_not_algebraic {R : Type} {r₀ r₁ : R} (hne : r₀ ≠ r₁) :
    let body : (R → ContM R R) → ContM R R := fun k => k r₀
    let f : R → ContM R R := fun _ => PPMonad.pure r₁
    PPMonad.bind (contCallCC body) f id = r₁ ∧
    contCallCC (fun k => PPMonad.bind (body k) f) id = r₀ ∧
    PPMonad.bind (contCallCC body) f ≠ contCallCC (fun k => PPMonad.bind (body k) f) := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  exact hne (congrFun heq id).symm

/-- **Non-Algebraicity of Delimited `reset` (`pp03_reset_not_algebraic`):**
Whenever `r₀ ≠ r₁`, `contReset` violates Kleisli naturality on `ContM R` (even though
`contAbort r₀` itself is algebraic). -/
theorem pp03_reset_not_algebraic {R : Type} {r₀ r₁ : R} (hne : r₀ ≠ r₁) :
    let m : ContM R R := contAbort r₀
    let f : R → ContM R R := fun _ => contAbort r₁
    PPMonad.bind (contReset m) f id = r₁ ∧
    contReset (PPMonad.bind m f) id = r₀ ∧
    (¬ ∃ α : AlgOp (ContM R) Unit Unit,
      ∀ m' : ContM R R, α.op () (fun _ => m') = contReset m') := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨α, hα⟩
  have halg := α.algebraic () (fun _ : Unit => contAbort (X := R) r₀)
    (fun _ => contAbort (X := R) r₁)
  rw [hα, hα] at halg
  exact hne (congrFun halg id).symm

/-! ## Section 7: Kernel-Verified Concrete Witnesses -/

/-- Concrete state program: write `7`, read `s`, write `s + 3`, read again and return it. -/
def witnessStateProg : Free (StateSig Nat) Nat :=
  freePut 7 (freeGet (fun s => freePut (s + 3) (freeGet .pure)))

/-- Concrete `rfl`-verified witness: `witnessStateProg` evaluates to `(10, 10)` from initial
state `0` and normalizes identically via `stateToFree`. -/
theorem witness_state_normalization :
    evalStateTree witnessStateProg 0 = (10, 10) ∧
    evalStateTree (stateToFree (evalStateTree witnessStateProg)) 42 = (10, 10) :=
  ⟨rfl, rfl⟩

/-- Concrete deep exception handler mapping `Except Bool Nat` trees to `Nat` with default `99`. -/
def witnessExcHandler : Handler (ExcSig Bool) Nat Nat where
  ret := fun n => n
  hdl := fun .raise _ _ => 99

/-- Concrete `rfl`-verified witness: raising an exception inside a sequenced computation
short-circuits to the handler default `99`, whereas a pure computation returns `42`. -/
theorem witness_exc_handler_trace :
    handle witnessExcHandler
      (Free.bind (.op .raise true Empty.elim) (fun n : Nat => .pure (n + 1))) = 99 ∧
    handle witnessExcHandler (Free.bind (.pure 41) (fun n => .pure (n + 1))) = 42 :=
  ⟨rfl, rfl⟩

/-- Concrete `decide`-verified non-algebraicity witness for `catch` on `Except Bool Nat`,
`Reader.local (!·)` on `ReaderM Bool`, and `Cont.callCC` on `ContM Bool`. -/
theorem witness_non_algebraicity_concrete :
    (PPMonad.bind (exceptCatch (E := Bool) (.ok 0) (fun _ => .ok 1))
        (fun n => if n = 0 then .error true else .ok 1) = Except.error true) ∧
    (exceptCatch (E := Bool)
        (PPMonad.bind (.ok 0) (fun n => if n = 0 then .error true else .ok 1))
        (fun _ => PPMonad.bind (.ok 1) (fun n => if n = 0 then .error true else .ok 1)) =
      Except.ok 1) ∧
    (PPMonad.bind (readerLocal (R := Bool) (!·) (PPMonad.pure ())) (fun _ => readerAsk) false =
      false) ∧
    (readerLocal (R := Bool) (!·) (PPMonad.bind (PPMonad.pure ()) (fun _ => readerAsk)) false =
      true) ∧
    (PPMonad.bind (contCallCC (R := Bool) (fun k => k false)) (fun _ => PPMonad.pure true) id =
      true) ∧
    (contCallCC (R := Bool) (fun k => PPMonad.bind (k false) (fun _ => PPMonad.pure true)) id =
      false) := by
  decide

end PNP.PP03StateExceptionAndNonAlgTheorem
