/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moggi91StrongMonadKleisliCore
import PNP.Moggi91CompLambdaSemanticsCore

/-!
# Moggi's Six Computational Monads, Monad Transformers, and Separation Theorems

This module completes the effect-algebra and separation half of Eugenio Moggi's landmark paper
*"Notions of computation and monads"* (*Information and Computation* **93**(1):55–92, July 1991,
`doi:10.1016/0890-5401(91)90052-4`), building on `Moggi91StrongMonadKleisliCore` and
`Moggi91CompLambdaSemanticsCore` to establish:

1. **Moggi's Six Canonical Notions of Computation (Moggi 1991, §1 & §4):**
   Each constructed as a verified `KleisliTriple` and lifted to a `StrongMonad` satisfying all
   functor, monad, and tensorial-strength laws, together with algebraic effect operations:
   - Partiality (`optionStrongMonad`) and Exceptions (`exceptStrongMonad E`), plus the exact
     monad isomorphism `Option ≃ Except Unit`;
   - Side-Effects / Mutable State (`stateStrongMonad S`) with `get`/`put`/`modify` laws;
   - Environment / Reader (`readerStrongMonad R`) with `ask`/`local` laws;
   - Output / Writer (`writerStrongMonad W`) parameterized by any concrete `MonoidData` `W`;
   - Nondeterminism (`listStrongMonad`) with failure/choice laws;
   - Continuations / CPS (`contStrongMonad R`) with `callCC`/`abort` laws;
   - Plus the baseline Identity monad (`idStrongMonad`).
2. **Verified Monad Transformers and Stacking Non-Commutativity (Moggi 1991, §4):**
   `exceptT E`, `stateT S`, `readerT R`, and `contT R`, each proved to be a `MonadTransformer`
   with a lawful `MonadMorphism` `lift` preserving `η` and `bind`. We prove strict
   non-commutativity of transformer composition: `StateT S (Except E)` (rollback on error) vs.
   `ExceptT E (State S)` (preserved state on error), both operationally and via a cardinality
   no-isomorphism proof at `Empty`.
3. **Commutativity Hierarchy & Effect-Order Separation Sharpness (Flagship Theorem 3):**
   - `idStrongMonad`, `readerStrongMonad R`, `optionStrongMonad`, subsingleton `exceptStrongMonad`,
     and `writerStrongMonad W` for commutative `W` (exact iff!) are **commutative strong monads**
     (`IsCommutative`, i.e., `dstL = dstR`), and `readerT R` preserves commutativity.
   - `stateStrongMonad S` (`|S| ≥ 2`), `exceptStrongMonad E` (`|E| ≥ 2`), non-commutative
     `writerStrongMonad W`, `listStrongMonad`, and `contStrongMonad R` (`|R| ≥ 2`) are **strictly
     non-commutative**, separating Moggi's `λ_ml` terms `commLR` and `commRL` and proving
     `∀ A B : Ty, ¬ MLCEq (commLR A B) (commRL A B)`.
4. **Strict Call-by-Value vs. Call-by-Name Separations:**
   Using `cbvTrans`, `cbnTrans`, and `cbn_beta_n`, we separate CBV from CBN on both discarding an
   erroring argument in `Option` and duplicating a stateful counter in `State Nat`, proving
   unrestricted `β` fails for `cbvTrans` on both while holding unconditionally for `cbnTrans`.
5. **Kernel-Checked Concrete Witnesses:**
   Concrete `rfl` / `decide` witnesses across all six computational monads, transformer stacking
   orders, `dstL ≠ dstR`, and CBV vs. CBN evaluations.

## Prior-Art Credit

Lean 4's core library provides `Option`, `Except`, `StateT`, `ReaderT`, `ExceptT`, and `List` with
`LawfulMonad` instances, Mathlib provides categorical monads, and prior formalizations in Coq,
Agda, and Isabelle/HOL have studied computational monads and CBV/CBN translations. This module
unifies all six of Moggi's 1991 notions of computation, four monad transformers, exact
commutativity-vs.-noncommutativity boundaries, transformer stacking non-commutativity, and
syntactic `λ_ml` / CBV-vs.-CBN separation theorems under one self-contained strong-monad interface.
-/

namespace PNP.Moggi91

/-! ## Section 0: Kleisli-Bind and Monad-Morphism Helpers -/

/-- For any `KleisliTriple` `K`, `(kleisliToStrong K).bind m f` simplifies to `K.ext f m`. -/
theorem kleisliToStrong_bind (K : KleisliTriple) {A B : Type} (m : K.T A) (f : A → K.T B) :
    (kleisliToStrong K).bind m f = K.ext f m := by
  change K.ext id (K.ext (fun a => K.eta (f a)) m) = K.ext f m
  rw [K.ext_comp]
  have h : (fun a => K.ext id (K.eta (f a))) = f := by
    funext a
    exact K.ext_comp_eta id (f a)
  rw [h]

/-- Extensionality for `MonadMorphism`: two morphisms with pointwise equal `app` components are
equal. -/
theorem monadMorphism_ext {M₁ M₂ : StrongMonad} {σ τ : MonadMorphism M₁ M₂}
    (h : ∀ {A : Type} (m : M₁.T A), σ.app m = τ.app m) : σ = τ := by
  cases σ with
  | mk app₁ _ _ =>
    cases τ with
    | mk app₂ _ _ =>
      have happ : @app₁ = @app₂ := by
        funext A m
        exact h m
      cases happ
      rfl

/-! ## Section 1: Moggi's Six Canonical Notions of Computation (Moggi 1991, §1 & §4) -/

/-! ### 1.0 Identity Monad (Baseline) -/

/-- Identity Kleisli triple (`T A = A`, `η a = a`, `f^* a = f a`). -/
def idKleisli : KleisliTriple where
  T A := A
  eta a := a
  ext f a := f a
  ext_eta _ := rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ _ := rfl

/-- Identity strong monad on `Type`. -/
def idStrongMonad : StrongMonad :=
  kleisliToStrong idKleisli

/-- Evaluation of `idStrongMonad.bind`. -/
theorem idStrongMonad_bind {A B : Type} (a : A) (f : A → B) :
    idStrongMonad.bind a f = f a := rfl

/-! ### 1.1 Partiality (`Option`) and Exceptions (`Except E`) -/

/-- Partiality Kleisli triple (`T A = Option A`, Moggi 1991 §1 Example 1). -/
def optionKleisli : KleisliTriple where
  T := Option
  eta := Option.some
  ext f m := match m with
    | none => none
    | some a => f a
  ext_eta m := by cases m <;> rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ m := by cases m <;> rfl

/-- Partiality strong monad `Option` on `Type`. -/
def optionStrongMonad : StrongMonad :=
  kleisliToStrong optionKleisli

/-- Evaluation of `optionStrongMonad.bind` on `none`. -/
theorem optionStrongMonad_bind_none {A B : Type} (f : A → Option B) :
    optionStrongMonad.bind none f = none := rfl

/-- Evaluation of `optionStrongMonad.bind` on `some a`. -/
theorem optionStrongMonad_bind_some {A B : Type} (a : A) (f : A → Option B) :
    optionStrongMonad.bind (some a) f = f a := rfl

/-- Exceptions Kleisli triple (`T A = Except E A`, Moggi 1991 §1 Example 3). -/
def exceptKleisli (E : Type) : KleisliTriple where
  T := Except E
  eta := Except.ok
  ext f m := match m with
    | .error e => .error e
    | .ok a => f a
  ext_eta m := by cases m <;> rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ m := by cases m <;> rfl

/-- Exceptions strong monad `Except E` on `Type`. -/
def exceptStrongMonad (E : Type) : StrongMonad :=
  kleisliToStrong (exceptKleisli E)

/-- Raise an exception `e : E` in `exceptStrongMonad E`. -/
def exceptThrow {E A : Type} (e : E) : Except E A :=
  .error e

/-- Catch an exception in `exceptStrongMonad E` using handler `h : E → Except E A`. -/
def exceptCatch {E A : Type} (m : Except E A) (h : E → Except E A) : Except E A :=
  match m with
  | .ok a => .ok a
  | .error e => h e

/-- Left-zero law for exceptions: binding after `exceptThrow e` aborts with `.error e`. -/
theorem exceptThrow_bind {E A B : Type} (e : E) (f : A → Except E B) :
    (exceptStrongMonad E).bind (exceptThrow e) f = exceptThrow e := rfl

/-- Catching a pure value ignores the exception handler. -/
theorem exceptCatch_ok {E A : Type} (a : A) (h : E → Except E A) :
    exceptCatch ((exceptStrongMonad E).eta a) h = .ok a := rfl

/-- Catching a thrown exception invokes the handler on the raised payload. -/
theorem exceptCatch_throw {E A : Type} (e : E) (h : E → Except E A) :
    exceptCatch (exceptThrow e) h = h e := rfl

/-- Monad morphism embedding `Option` into `Except Unit` (`none ↦ .error ()`, `some a ↦ .ok a`). -/
def optionToExceptUnit : MonadMorphism optionStrongMonad (exceptStrongMonad Unit) where
  app m := match m with
    | none => .error ()
    | some a => .ok a
  map_eta _ := rfl
  map_bind m f := by cases m <;> rfl

/-- Inverse monad morphism from `Except Unit` to `Option` (`.error () ↦ none`, `.ok a ↦ some a`). -/
def exceptUnitToOption : MonadMorphism (exceptStrongMonad Unit) optionStrongMonad where
  app m := match m with
    | .error _ => none
    | .ok a => some a
  map_eta _ := rfl
  map_bind m f := by cases m <;> rfl

/-- Exact monad isomorphism `Option ≃ Except Unit` witnessed by inverse `MonadMorphism`s. -/
theorem option_exceptUnit_iso :
    MonadMorphism.comp exceptUnitToOption optionToExceptUnit = MonadMorphism.id optionStrongMonad ∧
    MonadMorphism.comp optionToExceptUnit exceptUnitToOption =
      MonadMorphism.id (exceptStrongMonad Unit) := by
  constructor
  · apply monadMorphism_ext
    intro A m
    cases m <;> rfl
  · apply monadMorphism_ext
    intro A m
    cases m with
    | error e => cases e; rfl
    | ok a => rfl

/-! ### 1.2 Side-Effects / Mutable State (`State S`) -/

/-- State-passing computation type `S → A × S` (Moggi 1991 §1 Example 2). -/
abbrev MoggiState (S A : Type) : Type :=
  S → A × S

/-- Mutable-state Kleisli triple (`T A = S → A × S`). -/
def stateKleisli (S : Type) : KleisliTriple where
  T := MoggiState S
  eta a s := (a, s)
  ext f m s :=
    let p := m s
    f p.1 p.2
  ext_eta _ := rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ _ := rfl

/-- Mutable-state strong monad `State S` on `Type`. -/
def stateStrongMonad (S : Type) : StrongMonad :=
  kleisliToStrong (stateKleisli S)

/-- Read the current state without modifying it. -/
def stateGet {S : Type} : MoggiState S S :=
  fun s => (s, s)

/-- Overwrite the current state with `s'`. -/
def statePut {S : Type} (s' : S) : MoggiState S Unit :=
  fun _ => ((), s')

/-- Update the current state by applying `f : S → S`. -/
def stateModify {S : Type} (f : S → S) : MoggiState S Unit :=
  fun s => ((), f s)

/-- Plotkin–Power state law 1 (`put-put`): a second `put` overwrites the first. -/
theorem state_put_put {S : Type} (s₁ s₂ : S) :
    (stateStrongMonad S).bind (statePut s₁) (fun _ => statePut s₂) = statePut s₂ := rfl

/-- Plotkin–Power state law 2 (`put-get`): reading immediately after `put s` returns `s`. -/
theorem state_put_get {S : Type} (s : S) :
    (stateStrongMonad S).bind (statePut s) (fun _ => stateGet) =
      (stateStrongMonad S).bind (statePut s) (fun _ => (stateStrongMonad S).eta s) := rfl

/-- Plotkin–Power state law 3 (`get-put`): writing back the read state is a no-op. -/
theorem state_get_put {S : Type} :
    (stateStrongMonad S).bind (stateGet (S := S)) statePut = (stateStrongMonad S).eta () := rfl

/-- Plotkin–Power state law 4 (`get-get`): consecutive reads return the same state. -/
theorem state_get_get {S A : Type} (k : S → S → MoggiState S A) :
    (stateStrongMonad S).bind stateGet (fun s₁ =>
      (stateStrongMonad S).bind stateGet (fun s₂ => k s₁ s₂)) =
    (stateStrongMonad S).bind stateGet (fun s => k s s) := rfl

/-! ### 1.3 Environment / Reader (`Reader R`) -/

/-- Environment-reading computation type `R → A` (Moggi 1991 §1 & §4.1.2). -/
abbrev MoggiReader (R A : Type) : Type :=
  R → A

/-- Environment / Reader Kleisli triple (`T A = R → A`). -/
def readerKleisli (R : Type) : KleisliTriple where
  T := MoggiReader R
  eta a _ := a
  ext f m r := f (m r) r
  ext_eta _ := rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ _ := rfl

/-- Environment / Reader strong monad `Reader R` on `Type`. -/
def readerStrongMonad (R : Type) : StrongMonad :=
  kleisliToStrong (readerKleisli R)

/-- Read the ambient environment `r : R`. -/
def readerAsk {R : Type} : MoggiReader R R :=
  fun r => r

/-- Execute a reader computation under a locally transformed environment `f r`. -/
def readerLocal {R A : Type} (f : R → R) (m : MoggiReader R A) : MoggiReader R A :=
  fun r => m (f r)

/-- Local environment transformation with `id` is the identity. -/
theorem reader_local_id {R A : Type} (m : MoggiReader R A) :
    readerLocal id m = m := rfl

/-- Local environment transformations compose contravariantly. -/
theorem reader_local_comp {R A : Type} (f g : R → R) (m : MoggiReader R A) :
    readerLocal f (readerLocal g m) = readerLocal (g ∘ f) m := rfl

/-- Reading `ask` inside `local f` returns `f`. -/
theorem reader_local_ask {R : Type} (f : R → R) :
    readerLocal f readerAsk = f := rfl

/-! ### 1.4 Output / Writer (`Writer W`) -/

/-- Self-contained concrete monoid `(Carrier, empty, op)` for Moggi's writer/output monad. -/
structure MonoidData where
  -- Underlying carrier type of output/log values.
  Carrier : Type
  -- Identity element `ε : Carrier`.
  empty : Carrier
  -- Associative binary monoid operation `· : Carrier → Carrier → Carrier`.
  op : Carrier → Carrier → Carrier
  -- Left identity law `ε · x = x`.
  empty_op : ∀ x : Carrier, op empty x = x
  -- Right identity law `x · ε = x`.
  op_empty : ∀ x : Carrier, op x empty = x
  -- Associativity law `(x · y) · z = x · (y · z)`.
  op_assoc : ∀ x y z : Carrier, op (op x y) z = op x (op y z)

/-- Predicate asserting that a `MonoidData` has a commutative multiplication. -/
def IsCommMonoid (W : MonoidData) : Prop :=
  ∀ x y : W.Carrier, W.op x y = W.op y x

/-- Additive monoid `(Nat, 0, +)`, which is commutative. -/
def natAddMonoid : MonoidData where
  Carrier := Nat
  empty := 0
  op := Nat.add
  empty_op := Nat.zero_add
  op_empty := Nat.add_zero
  op_assoc := Nat.add_assoc

/-- `(Nat, 0, +)` is a commutative monoid. -/
theorem natAddMonoid_comm : IsCommMonoid natAddMonoid :=
  Nat.add_comm

/-- Free list monoid `(List α, [], ++)` (non-commutative whenever `|α| ≥ 2`). -/
def listMonoid (α : Type) : MonoidData where
  Carrier := List α
  empty := []
  op := List.append
  empty_op _ := rfl
  op_empty := List.append_nil
  op_assoc := List.append_assoc

/-- Output / Writer computation type `A × W` (Moggi 1991 §4). -/
abbrev MoggiWriter (W : MonoidData) (A : Type) : Type :=
  A × W.Carrier

/-- Output / Writer Kleisli triple (`T A = A × W`). -/
def writerKleisli (W : MonoidData) : KleisliTriple where
  T := MoggiWriter W
  eta a := (a, W.empty)
  ext f m :=
    let p := f m.1
    (p.1, W.op m.2 p.2)
  ext_eta m := by
    cases m with
    | mk a w =>
      dsimp
      rw [W.op_empty]
  ext_comp_eta f a := by
    dsimp
    cases h : f a with
    | mk b w =>
      dsimp
      rw [W.empty_op]
  ext_comp f g m := by
    cases m with
    | mk a w₁ =>
      dsimp
      cases hf : f a with
      | mk b w₂ =>
        dsimp
        cases hg : g b with
        | mk c w₃ =>
          dsimp
          rw [W.op_assoc]

/-- Output / Writer strong monad `Writer W` on `Type`. -/
def writerStrongMonad (W : MonoidData) : StrongMonad :=
  kleisliToStrong (writerKleisli W)

/-- Evaluation of `writerStrongMonad.bind`. -/
theorem writerStrongMonad_bind (W : MonoidData) {A B : Type} (m : MoggiWriter W A)
    (f : A → MoggiWriter W B) :
    (writerStrongMonad W).bind m f = ((f m.1).1, W.op m.2 (f m.1).2) :=
  kleisliToStrong_bind (writerKleisli W) m f

/-- Emit a single log/output entry `w : W.Carrier`. -/
def writerTell {W : MonoidData} (w : W.Carrier) : MoggiWriter W Unit :=
  ((), w)

/-- Emitting `W.empty` equals pure `()`. -/
theorem writer_tell_empty (W : MonoidData) :
    writerTell (W := W) W.empty = (writerStrongMonad W).eta () := rfl

/-- Sequencing two `tell` calls combines their outputs via `W.op`. -/
theorem writer_tell_op (W : MonoidData) (w₁ w₂ : W.Carrier) :
    (writerStrongMonad W).bind (writerTell (W := W) w₁) (fun _ => writerTell (W := W) w₂) =
      writerTell (W := W) (W.op w₁ w₂) :=
  kleisliToStrong_bind (writerKleisli W) (writerTell w₁) (fun _ => writerTell w₂)

/-! ### 1.5 Nondeterminism (`List`) -/

/-- Self-contained list monadic bind (`flatMap`) for Moggi's nondeterminism monad. -/
def listBind {A B : Type} : List A → (A → List B) → List B
  | [], _ => []
  | a :: xs, f => f a ++ listBind xs f

/-- `listBind` distributes over list concatenation on the left. -/
theorem listBind_append {A B : Type} (xs ys : List A) (f : A → List B) :
    listBind (xs ++ ys) f = listBind xs f ++ listBind ys f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, listBind, ih, List.append_assoc]

/-- Right unit law for `listBind`: `listBind xs (fun a => [a]) = xs`. -/
theorem listBind_pure {A : Type} (xs : List A) :
    listBind xs (fun a => [a]) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [listBind, List.singleton_append, ih]

/-- Left unit law for `listBind`: `listBind [a] f = f a`. -/
theorem listBind_singleton {A B : Type} (a : A) (f : A → List B) :
    listBind [a] f = f a := by
  simp only [listBind, List.append_nil]

/-- Associativity law for `listBind`. -/
theorem listBind_assoc {A B C : Type} (xs : List A) (f : A → List B) (g : B → List C) :
    listBind (listBind xs f) g = listBind xs (fun a => listBind (f a) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [listBind, listBind_append, ih]

/-- Nondeterminism Kleisli triple (`T A = List A`, ordered finite nondeterminism; Moggi 1991 §1). -/
def listKleisli : KleisliTriple where
  T := List
  eta a := [a]
  ext f xs := listBind xs f
  ext_eta := listBind_pure
  ext_comp_eta f a := listBind_singleton a f
  ext_comp f g xs := listBind_assoc xs f g

/-- Nondeterminism strong monad `List` on `Type`. -/
def listStrongMonad : StrongMonad :=
  kleisliToStrong listKleisli

/-- Evaluation of `listStrongMonad.bind`. -/
theorem listStrongMonad_bind {A B : Type} (xs : List A) (f : A → List B) :
    listStrongMonad.bind xs f = listBind xs f :=
  kleisliToStrong_bind listKleisli xs f

/-- Nondeterministic failure (`[]`). -/
def listFail {A : Type} : List A := []

/-- Binary nondeterministic choice (`xs ++ ys`). -/
def listChoice {A : Type} (xs ys : List A) : List A := xs ++ ys

/-- Left-zero law for nondeterministic failure. -/
theorem list_bind_fail_left {A B : Type} (f : A → List B) :
    listStrongMonad.bind listFail f = listFail := rfl

/-- Right-zero law for nondeterministic failure. -/
theorem list_bind_fail_right {A B : Type} (xs : List A) :
    listStrongMonad.bind xs (fun _ => (listFail : List B)) = listFail := by
  rw [listStrongMonad_bind]
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

/-- Left-distributivity of `bind` over binary nondeterministic choice. -/
theorem list_bind_choice_left {A B : Type} (xs ys : List A) (f : A → List B) :
    listStrongMonad.bind (listChoice xs ys) f =
      listChoice (listStrongMonad.bind xs f) (listStrongMonad.bind ys f) := by
  rw [listStrongMonad_bind, listStrongMonad_bind, listStrongMonad_bind]
  exact listBind_append xs ys f

/-! ### 1.6 Continuations / CPS (`Cont R`) -/

/-- Continuation-passing computation type `(A → R) → R` (Moggi 1991 §1 Example 5). -/
abbrev MoggiCont (R A : Type) : Type :=
  (A → R) → R

/-- Continuations / CPS Kleisli triple (`T A = (A → R) → R`). -/
def contKleisli (R : Type) : KleisliTriple where
  T := MoggiCont R
  eta a k := k a
  ext f m k := m (fun a => f a k)
  ext_eta _ := rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ _ := rfl

/-- Continuations / CPS strong monad `Cont R` on `Type`. -/
def contStrongMonad (R : Type) : StrongMonad :=
  kleisliToStrong (contKleisli R)

/-- Call-with-current-continuation (`callCC`) in `contStrongMonad R`. -/
def contCallCC {R A B : Type} (f : (A → MoggiCont R B) → MoggiCont R A) : MoggiCont R A :=
  fun k => f (fun a _ => k a) k

/-- Abort the current continuation and return final answer `r : R` directly. -/
def contAbort {R A : Type} (r : R) : MoggiCont R A :=
  fun _ => r

/-- Aborting ignores any subsequent monadic continuation. -/
theorem cont_abort_bind {R A B : Type} (r : R) (f : A → MoggiCont R B) :
    (contStrongMonad R).bind (contAbort r) f = contAbort r := rfl

/-- Invoking the captured escape continuation inside `callCC` exits immediately with `a`. -/
theorem cont_callCC_escape {R A B : Type} (a : A) (g : B → MoggiCont R A) :
    contCallCC (fun exit : A → MoggiCont R B => (contStrongMonad R).bind (exit a) g) =
      (contStrongMonad R).eta a := rfl

/-! ## Section 2: Verified Monad Transformers & Non-Commutativity of Stacking (Moggi 1991, §4) -/

/-! ### 2.1 Exception Monad Transformer `ExceptT E` -/

/-- Kleisli triple for the exception monad transformer `ExceptT E M` (`T A = M.T (Except E A)`). -/
def exceptTKleisli (E : Type) (M : StrongMonad) : KleisliTriple where
  T A := M.T (Except E A)
  eta a := M.eta (.ok a)
  ext f m := M.bind m (fun r => match r with
    | .error e => M.eta (.error e)
    | .ok a => f a)
  ext_eta {A} m := by
    have h : (fun r : Except E A => match r with
        | Except.error e => M.eta (Except.error e)
        | Except.ok a => M.eta (Except.ok a)) = M.eta := by
      funext r
      cases r <;> rfl
    rw [h]
    exact M.eta_bind m
  ext_comp_eta f a := by
    rw [M.bind_eta]
  ext_comp {A B C} f g m := by
    rw [M.bind_assoc]
    congr 1
    funext r
    cases r with
    | error e => exact M.bind_eta (Except.error (α := B) e) _
    | ok a => rfl

/-- Strong monad produced by `ExceptT E` on a base strong monad `M`. -/
def exceptTStrongMonad (E : Type) (M : StrongMonad) : StrongMonad :=
  kleisliToStrong (exceptTKleisli E M)

/-- Evaluation of `(exceptTStrongMonad E M).bind`. -/
theorem exceptTStrongMonad_bind (E : Type) (M : StrongMonad) {A B : Type}
    (m : M.T (Except E A)) (f : A → M.T (Except E B)) :
    (exceptTStrongMonad E M).bind m f =
      M.bind m (fun r => match r with
        | .error e => M.eta (.error e)
        | .ok a => f a) :=
  kleisliToStrong_bind (exceptTKleisli E M) m f

/-- Lawful `lift : M → ExceptT E M` monad morphism (`lift m = map Except.ok m`). -/
def exceptTLift (E : Type) (M : StrongMonad) : MonadMorphism M (exceptTStrongMonad E M) where
  app m := M.map Except.ok m
  map_eta a := M.eta_nat Except.ok a
  map_bind {A B} m f := by
    rw [exceptTStrongMonad_bind]
    rw [M.map_eq_bind, M.map_eq_bind, M.bind_assoc, M.bind_assoc]
    congr 1
    funext a
    rw [M.bind_eta]
    exact (M.map_eq_bind Except.ok (f a)).symm

/-- Verified exception monad transformer `ExceptT E` (Moggi 1991, §4.1.1). -/
def exceptT (E : Type) : MonadTransformer where
  transform := exceptTStrongMonad E
  lift := exceptTLift E

/-- Throw an exception `e : E` inside `ExceptT E M`. -/
def exceptTThrow {E A : Type} (M : StrongMonad) (e : E) : (exceptTStrongMonad E M).T A :=
  M.eta (.error e)

/-! ### 2.2 State Monad Transformer `StateT S` -/

/-- Kleisli triple for the state monad transformer `StateT S M` (`T A = S → M.T (A × S)`). -/
def stateTKleisli (S : Type) (M : StrongMonad) : KleisliTriple where
  T A := S → M.T (A × S)
  eta a s := M.eta (a, s)
  ext f m s := M.bind (m s) (fun p => f p.1 p.2)
  ext_eta m := by
    funext s
    exact M.eta_bind (m s)
  ext_comp_eta f a := by
    funext s
    exact M.bind_eta (a, s) (fun p => f p.1 p.2)
  ext_comp f g m := by
    funext s
    exact M.bind_assoc (m s) (fun p => f p.1 p.2) (fun q => g q.1 q.2)

/-- Strong monad produced by `StateT S` on a base strong monad `M`. -/
def stateTStrongMonad (S : Type) (M : StrongMonad) : StrongMonad :=
  kleisliToStrong (stateTKleisli S M)

/-- Evaluation of `(stateTStrongMonad S M).bind`. -/
theorem stateTStrongMonad_bind (S : Type) (M : StrongMonad) {A B : Type}
    (m : S → M.T (A × S)) (f : A → S → M.T (B × S)) :
    (stateTStrongMonad S M).bind m f = fun s => M.bind (m s) (fun p => f p.1 p.2) :=
  kleisliToStrong_bind (stateTKleisli S M) m f

/-- Lawful `lift : M → StateT S M` monad morphism (`lift m s = map (·, s) m`). -/
def stateTLift (S : Type) (M : StrongMonad) : MonadMorphism M (stateTStrongMonad S M) where
  app m s := M.map (fun a => (a, s)) m
  map_eta a := by
    funext s
    exact M.eta_nat (fun x => (x, s)) a
  map_bind m f := by
    rw [stateTStrongMonad_bind]
    funext s
    rw [M.map_eq_bind, M.map_eq_bind, M.bind_assoc, M.bind_assoc]
    congr 1
    funext a
    rw [M.bind_eta]
    exact (M.map_eq_bind (fun b => (b, s)) (f a)).symm

/-- Verified state monad transformer `StateT S` (Moggi 1991, §4.1.2). -/
def stateT (S : Type) : MonadTransformer where
  transform := stateTStrongMonad S
  lift := stateTLift S

/-- Overwrite the state with `s' : S` inside `StateT S M`. -/
def stateTPut {S : Type} (M : StrongMonad) (s' : S) : (stateTStrongMonad S M).T Unit :=
  fun _ => M.eta ((), s')

/-- Read the current state inside `StateT S M`. -/
def stateTGet {S : Type} (M : StrongMonad) : (stateTStrongMonad S M).T S :=
  fun s => M.eta (s, s)

/-! ### 2.3 Reader Monad Transformer `ReaderT R` -/

/-- Kleisli triple for the reader monad transformer `ReaderT R M` (`T A = R → M.T A`). -/
def readerTKleisli (R : Type) (M : StrongMonad) : KleisliTriple where
  T A := R → M.T A
  eta a _ := M.eta a
  ext f m r := M.bind (m r) (fun a => f a r)
  ext_eta m := by
    funext r
    exact M.eta_bind (m r)
  ext_comp_eta f a := by
    funext r
    exact M.bind_eta a (fun x => f x r)
  ext_comp f g m := by
    funext r
    exact M.bind_assoc (m r) (fun a => f a r) (fun b => g b r)

/-- Strong monad produced by `ReaderT R` on a base strong monad `M`. -/
def readerTStrongMonad (R : Type) (M : StrongMonad) : StrongMonad :=
  kleisliToStrong (readerTKleisli R M)

/-- Evaluation of `(readerTStrongMonad R M).bind`. -/
theorem readerTStrongMonad_bind (R : Type) (M : StrongMonad) {A B : Type}
    (m : R → M.T A) (f : A → R → M.T B) :
    (readerTStrongMonad R M).bind m f = fun r => M.bind (m r) (fun a => f a r) :=
  kleisliToStrong_bind (readerTKleisli R M) m f

/-- Lawful `lift : M → ReaderT R M` monad morphism (`lift m _ = m`). -/
def readerTLift (R : Type) (M : StrongMonad) : MonadMorphism M (readerTStrongMonad R M) where
  app m _ := m
  map_eta _ := rfl
  map_bind m f := by
    rw [readerTStrongMonad_bind]

/-- Verified reader monad transformer `ReaderT R` (Moggi 1991, §4.1.2). -/
def readerT (R : Type) : MonadTransformer where
  transform := readerTStrongMonad R
  lift := readerTLift R

/-- `ReaderT R` preserves commutativity of the base strong monad. -/
theorem readerT_preserves_commutative (R : Type) {M : StrongMonad} (hcomm : IsCommutative M) :
    IsCommutative ((readerT R).transform M) := by
  rw [isCommutative_iff_dst_bind]
  intro A B m₁ m₂
  have hL := readerTStrongMonad_bind R M m₁
    (fun (a : A) => (readerTStrongMonad R M).bind m₂
      (fun (b : B) => (readerTStrongMonad R M).eta (a, b)))
  have hR := readerTStrongMonad_bind R M m₂
    (fun (b : B) => (readerTStrongMonad R M).bind m₁
      (fun (a : A) => (readerTStrongMonad R M).eta (a, b)))
  refine hL.trans (Eq.trans ?_ hR.symm)
  funext r
  have hl : (fun (a : A) => (readerTStrongMonad R M).bind m₂
      (fun (b : B) => (readerTStrongMonad R M).eta (a, b)) r) =
      (fun (a : A) => M.bind (m₂ r) (fun (b : B) => M.eta (a, b))) := by
    funext a
    exact congrFun (readerTStrongMonad_bind R M m₂ (fun (b : B) _ => M.eta (a, b))) r
  have hr : (fun (b : B) => (readerTStrongMonad R M).bind m₁
      (fun (a : A) => (readerTStrongMonad R M).eta (a, b)) r) =
      (fun (b : B) => M.bind (m₁ r) (fun (a : A) => M.eta (a, b))) := by
    funext b
    exact congrFun (readerTStrongMonad_bind R M m₁ (fun (a : A) _ => M.eta (a, b))) r
  rw [hl, hr]
  exact (isCommutative_iff_dst_bind M).mp hcomm (m₁ r) (m₂ r)

/-! ### 2.4 Continuation Monad Transformer `ContT R` -/

/-- Kleisli triple for the continuation monad transformer `ContT R M` (`(A → M.T R) → M.T R`). -/
def contTKleisli (R : Type) (M : StrongMonad) : KleisliTriple where
  T A := (A → M.T R) → M.T R
  eta a k := k a
  ext f m k := m (fun a => f a k)
  ext_eta _ := rfl
  ext_comp_eta _ _ := rfl
  ext_comp _ _ _ := rfl

/-- Strong monad produced by `ContT R` on a base strong monad `M`. -/
def contTStrongMonad (R : Type) (M : StrongMonad) : StrongMonad :=
  kleisliToStrong (contTKleisli R M)

/-- Lawful `lift : M → ContT R M` monad morphism (`lift m k = M.bind m k`). -/
def contTLift (R : Type) (M : StrongMonad) : MonadMorphism M (contTStrongMonad R M) where
  app m k := M.bind m k
  map_eta a := by
    funext k
    exact M.bind_eta a k
  map_bind m f := by
    funext k
    exact M.bind_assoc m f k

/-- Verified continuation monad transformer `ContT R` (Moggi 1991, §4). -/
def contT (R : Type) : MonadTransformer where
  transform := contTStrongMonad R
  lift := contTLift R

/-! ### 2.5 Non-Commutativity of Transformer Stacking (`StateT ∘ Except` vs. `ExceptT ∘ State`) -/

/-- Rollback stack `StateT S (Except E)`: `T A = S → Except E (A × S)`. -/
def stateOverExcept (S E : Type) : StrongMonad :=
  (stateT S).transform (exceptStrongMonad E)

/-- Preserved-state stack `ExceptT E (State S)`: `T A = S → Except E A × S`. -/
def exceptOverState (S E : Type) : StrongMonad :=
  (exceptT E).transform (stateStrongMonad S)

/-- Program `put s₁; throw e` in `StateT S (Except E)` (state modification then lifted error). -/
def stateOverExceptPutThrow {S E A : Type} (s₁ : S) (e : E) : (stateOverExcept S E).T A :=
  (stateOverExcept S E).bind
    (stateTPut (exceptStrongMonad E) s₁)
    (fun _ => (stateT S).lift (exceptStrongMonad E) |>.app (exceptThrow e))

/-- Program `put s₁; throw e` in `ExceptT E (State S)` (lifted state modification then error). -/
def exceptOverStatePutThrow {S E A : Type} (s₁ : S) (e : E) : (exceptOverState S E).T A :=
  (exceptOverState S E).bind
    ((exceptT E).lift (stateStrongMonad S) |>.app (statePut s₁))
    (fun _ => exceptTThrow (stateStrongMonad S) e)

/-- In `StateT S (Except E)`, throwing after `put s₁` discards the state update (`Except.error e`),
so two different state writes `s₁` and `s₂` before `throw e` produce identical results (rollback). -/
theorem stateOverExcept_put_throw_rollback {S E A : Type} (s₀ s₁ s₂ : S) (e : E) :
    stateOverExceptPutThrow (A := A) s₁ e s₀ = .error e ∧
    stateOverExceptPutThrow (A := A) s₁ e s₀ = stateOverExceptPutThrow (A := A) s₂ e s₀ :=
  ⟨rfl, rfl⟩

/-- In `ExceptT E (State S)`, throwing after `put s₁` preserves the updated state `s₁` alongside
the error `(.error e, s₁)`, strictly distinguishing distinct state writes `s₁ ≠ s₂`. -/
theorem exceptOverState_put_throw_preserves {S E A : Type} (s₀ s₁ s₂ : S) (e : E) (hne : s₁ ≠ s₂) :
    exceptOverStatePutThrow (A := A) s₁ e s₀ = (.error e, s₁) ∧
    exceptOverStatePutThrow (A := A) s₁ e s₀ ≠ exceptOverStatePutThrow (A := A) s₂ e s₀ := by
  refine ⟨rfl, ?_⟩
  intro h
  have hs : s₁ = s₂ := congrArg Prod.snd h
  exact hne hs

/-- Structural no-isomorphism theorem: `StateT Bool (Except Unit)` and `ExceptT Unit (State Bool)`
cannot be naturally isomorphic (not even bijective at `Empty`), because the rollback monad has a
unique computation of type `T Empty` while the preserved-state monad has distinct computations
recording distinct final states. -/
theorem stateOverExcept_not_iso_exceptOverState :
    ¬ ∃ (toFun : (stateOverExcept Bool Unit).T Empty → (exceptOverState Bool Unit).T Empty)
        (invFun : (exceptOverState Bool Unit).T Empty → (stateOverExcept Bool Unit).T Empty),
        ∀ y, toFun (invFun y) = y := by
  rintro ⟨toFun, invFun, hright⟩
  let y₀ : (exceptOverState Bool Unit).T Empty := fun _ => (.error (), false)
  let y₁ : (exceptOverState Bool Unit).T Empty := fun _ => (.error (), true)
  have huniq : ∀ x₁ x₂ : (stateOverExcept Bool Unit).T Empty, x₁ = x₂ := by
    intro x₁ x₂
    funext s
    cases h1 : x₁ s with
    | error u1 =>
      cases h2 : x₂ s with
      | error u2 => cases u1; cases u2; rfl
      | ok p2 => exact Empty.elim p2.1
    | ok p1 => exact Empty.elim p1.1
  have hinv : invFun y₀ = invFun y₁ := huniq (invFun y₀) (invFun y₁)
  have heq : y₀ = y₁ := by
    calc
      y₀ = toFun (invFun y₀) := (hright y₀).symm
      _ = toFun (invFun y₁) := congrArg toFun hinv
      _ = y₁ := hright y₁
  have hfalse : false = true := congrArg (fun f => (f false).2) heq
  exact Bool.false_ne_true hfalse

/-! ## Section 3: Commutativity Hierarchy & Effect-Order Separation Sharpness -/

/-! ### 3.1 Commutative Strong Monads -/

/-- The identity strong monad is commutative. -/
theorem idStrongMonad_commutative : IsCommutative idStrongMonad := by
  rw [isCommutative_iff_dst_bind]
  intro A B m₁ m₂
  rfl

/-- `Reader R` is a commutative strong monad for every environment type `R`. -/
theorem readerStrongMonad_commutative (R : Type) : IsCommutative (readerStrongMonad R) := by
  rw [isCommutative_iff_dst_bind]
  intro A B m₁ m₂
  rfl

/-- `Option` (partiality) is a commutative strong monad: failing either side yields `none`. -/
theorem optionStrongMonad_commutative : IsCommutative optionStrongMonad := by
  rw [isCommutative_iff_dst_bind]
  intro A B m₁ m₂
  cases m₁ <;> cases m₂ <;> rfl

/-- `Except E` is commutative whenever `E` has at most one error value (`Subsingleton`). -/
theorem exceptStrongMonad_commutative_of_subsingleton {E : Type} (hsub : ∀ e₁ e₂ : E, e₁ = e₂) :
    IsCommutative (exceptStrongMonad E) := by
  rw [isCommutative_iff_dst_bind]
  intro A B m₁ m₂
  cases m₁ with
  | error e₁ =>
    cases m₂ with
    | error e₂ => exact congrArg Except.error (hsub e₁ e₂)
    | ok _ => rfl
  | ok _ =>
    cases m₂ <;> rfl

/-- Exact characterization: `Writer W` is a commutative strong monad iff `W` is a commutative
monoid. -/
theorem writerStrongMonad_commutative_iff (W : MonoidData) :
    IsCommutative (writerStrongMonad W) ↔ IsCommMonoid W := by
  have hdstL : ∀ {A B : Type} (a : A) (w₁ : W.Carrier) (b : B) (w₂ : W.Carrier),
      (writerStrongMonad W).bind (a, w₁)
        (fun x => (writerStrongMonad W).bind (b, w₂) (fun y => (writerStrongMonad W).eta (x, y))) =
      ((a, b), W.op w₁ w₂) := by
    intro A B a w₁ b w₂
    have houter := writerStrongMonad_bind W (a, w₁)
      (fun x => (writerStrongMonad W).bind (b, w₂) (fun y => (writerStrongMonad W).eta (x, y)))
    have hinner := writerStrongMonad_bind W (b, w₂) (fun y => (writerStrongMonad W).eta (a, y))
    refine houter.trans ?_
    dsimp only
    rw [hinner]
    change ((a, b), W.op w₁ (W.op w₂ W.empty)) = ((a, b), W.op w₁ w₂)
    rw [W.op_empty]
  have hdstR : ∀ {A B : Type} (a : A) (w₁ : W.Carrier) (b : B) (w₂ : W.Carrier),
      (writerStrongMonad W).bind (b, w₂)
        (fun y => (writerStrongMonad W).bind (a, w₁) (fun x => (writerStrongMonad W).eta (x, y))) =
      ((a, b), W.op w₂ w₁) := by
    intro A B a w₁ b w₂
    have houter := writerStrongMonad_bind W (b, w₂)
      (fun y => (writerStrongMonad W).bind (a, w₁) (fun x => (writerStrongMonad W).eta (x, y)))
    have hinner := writerStrongMonad_bind W (a, w₁) (fun x => (writerStrongMonad W).eta (x, b))
    refine houter.trans ?_
    dsimp only
    rw [hinner]
    change ((a, b), W.op w₂ (W.op w₁ W.empty)) = ((a, b), W.op w₂ w₁)
    rw [W.op_empty]
  rw [isCommutative_iff_dst_bind]
  constructor
  · intro hcomm w₁ w₂
    have h := hcomm (A := Unit) (B := Unit) ((), w₁) ((), w₂)
    rw [hdstL () w₁ () w₂, hdstR () w₁ () w₂] at h
    exact congrArg Prod.snd h
  · intro hcomm A B m₁ m₂
    cases m₁ with
    | mk a w₁ =>
      cases m₂ with
      | mk b w₂ =>
        rw [hdstL a w₁ b w₂, hdstR a w₁ b w₂, hcomm w₁ w₂]

/-- `Writer (Nat, 0, +)` is a commutative strong monad. -/
theorem natAddWriter_commutative : IsCommutative (writerStrongMonad natAddMonoid) :=
  (writerStrongMonad_commutative_iff natAddMonoid).mpr natAddMonoid_comm

/-! ### 3.2 Strict Non-Commutativity of State, Exceptions, Writer, List, and Continuations -/

/-- `State S` is strictly non-commutative whenever `|S| ≥ 2` (`∃ s₀ s₁, s₀ ≠ s₁`). -/
theorem stateStrongMonad_not_commutative {S : Type} {s₀ s₁ : S} (hne : s₀ ≠ s₁) :
    ¬ IsCommutative (stateStrongMonad S) := by
  intro hcomm
  have h := (isCommutative_iff_dst_bind (stateStrongMonad S)).mp hcomm (statePut s₀) (statePut s₁)
  have hs : s₁ = s₀ := congrArg (fun f => (f s₀).2) h
  exact hne hs.symm

/-- `Except E` is strictly non-commutative whenever `|E| ≥ 2` (`∃ e₀ e₁, e₀ ≠ e₁`). -/
theorem exceptStrongMonad_not_commutative {E : Type} {e₀ e₁ : E} (hne : e₀ ≠ e₁) :
    ¬ IsCommutative (exceptStrongMonad E) := by
  intro hcomm
  have h := (isCommutative_iff_dst_bind (exceptStrongMonad E)).mp hcomm
    (exceptThrow (A := Unit) e₀) (exceptThrow (A := Unit) e₁)
  have he : e₀ = e₁ := by
    injection h
  exact hne he

/-- `Writer (List Bool)` is strictly non-commutative (log append order matters). -/
theorem listWriter_not_commutative : ¬ IsCommutative (writerStrongMonad (listMonoid Bool)) := by
  rw [writerStrongMonad_commutative_iff]
  intro hcomm
  have h := hcomm [false] [true]
  exact Bool.false_ne_true (List.head_eq_of_cons_eq h)

/-- `List` (ordered nondeterminism) is strictly non-commutative: Cartesian product enumeration
order flips between `dstL` and `dstR`. -/
theorem listStrongMonad_not_commutative : ¬ IsCommutative listStrongMonad := by
  intro hcomm
  have h := (isCommutative_iff_dst_bind listStrongMonad).mp hcomm [false, true] [false, true]
  change [(false, false), (false, true), (true, false), (true, true)] =
    [(false, false), (true, false), (false, true), (true, true)] at h
  have h2 : (false, true) = (true, false) := by
    injection h with _ htail
    injection htail with hhead _
  exact Bool.false_ne_true (congrArg Prod.fst h2)

/-- `Cont R` is strictly non-commutative whenever `|R| ≥ 2` (`∃ r₀ r₁, r₀ ≠ r₁`):
the first abort wins, so swapping evaluation order flips the final answer. -/
theorem contStrongMonad_not_commutative {R : Type} {r₀ r₁ : R} (hne : r₀ ≠ r₁) :
    ¬ IsCommutative (contStrongMonad R) := by
  intro hcomm
  have h := (isCommutative_iff_dst_bind (contStrongMonad R)).mp hcomm
    (contAbort (A := Unit) r₀) (contAbort (A := Unit) r₁)
  have hr : r₀ = r₁ := congrFun h (fun _ => r₀)
  exact hne hr

/-! ### 3.3 Explicit `λ_ml` Program Separation (`commLR` vs. `commRL`) and Unprovability in `MLCEq` -/

/-- In every commutative strong monad (`Reader R`, `Option`, commutative `Writer W`), Moggi's
left-to-right and right-to-left `let`-sequencing programs `commLR` and `commRL` have identical
denotations across all types and environments. -/
theorem commLR_eq_commRL_in_commutative_monads (R : Type) (W : MonoidData) (hW : IsCommMonoid W)
    (I : Nat → Type) (A B : Ty) :
    (∀ ρ, denoteType (readerStrongMonad R) I ρ (commLR A B) =
          denoteType (readerStrongMonad R) I ρ (commRL A B)) ∧
    (∀ ρ, denoteType optionStrongMonad I ρ (commLR A B) =
          denoteType optionStrongMonad I ρ (commRL A B)) ∧
    (∀ ρ, denoteType (writerStrongMonad W) I ρ (commLR A B) =
          denoteType (writerStrongMonad W) I ρ (commRL A B)) :=
  ⟨(isCommutative_iff_denoteType_comm (readerStrongMonad R)).mp
      (readerStrongMonad_commutative R) I A B,
   (isCommutative_iff_denoteType_comm optionStrongMonad).mp
      optionStrongMonad_commutative I A B,
   (isCommutative_iff_denoteType_comm (writerStrongMonad W)).mp
      ((writerStrongMonad_commutative_iff W).mpr hW) I A B⟩

/-- Explicit `λ_ml` separation witness for `commLR` vs. `commRL` in `State S` (`|S| ≥ 2`). -/
theorem commLR_ne_commRL_in_state {S : Type} {s₀ s₁ : S} (hne : s₀ ≠ s₁) :
    ∃ (I : Nat → Type) (ρ : Env (stateStrongMonad S) I [.comp (.base 1), .comp (.base 0)]),
      denoteType (stateStrongMonad S) I ρ (commLR (.base 0) (.base 1)) ≠
      denoteType (stateStrongMonad S) I ρ (commRL (.base 0) (.base 1)) := by
  let I : Nat → Type := fun _ => Unit
  let m₁ : (stateStrongMonad S).T (tyDenote (stateStrongMonad S) I (.base 0)) := statePut s₀
  let m₂ : (stateStrongMonad S).T (tyDenote (stateStrongMonad S) I (.base 1)) := statePut s₁
  refine ⟨I, .cons (A := .comp (.base 1)) m₂ (.cons (A := .comp (.base 0)) m₁ .nil), ?_⟩
  intro h
  have h1 := denoteType_commLR (stateStrongMonad S) I (.base 0) (.base 1) m₁ m₂
  have h2 := denoteType_commRL (stateStrongMonad S) I (.base 0) (.base 1) m₁ m₂
  have hdst : (stateStrongMonad S).dstL (m₁, m₂) = (stateStrongMonad S).dstR (m₁, m₂) :=
    h1.symm.trans (h.trans h2)
  have hs : s₁ = s₀ := congrArg (fun f => (f s₀).2) hdst
  exact hne hs.symm

/-- Explicit `λ_ml` separation witness for `commLR` vs. `commRL` in `Except E` (`|E| ≥ 2`). -/
theorem commLR_ne_commRL_in_except {E : Type} {e₀ e₁ : E} (hne : e₀ ≠ e₁) :
    ∃ (I : Nat → Type) (ρ : Env (exceptStrongMonad E) I [.comp (.base 1), .comp (.base 0)]),
      denoteType (exceptStrongMonad E) I ρ (commLR (.base 0) (.base 1)) ≠
      denoteType (exceptStrongMonad E) I ρ (commRL (.base 0) (.base 1)) := by
  let I : Nat → Type := fun _ => Unit
  let m₁ : (exceptStrongMonad E).T (tyDenote (exceptStrongMonad E) I (.base 0)) := exceptThrow e₀
  let m₂ : (exceptStrongMonad E).T (tyDenote (exceptStrongMonad E) I (.base 1)) := exceptThrow e₁
  refine ⟨I, .cons (A := .comp (.base 1)) m₂ (.cons (A := .comp (.base 0)) m₁ .nil), ?_⟩
  intro h
  have h1 := denoteType_commLR (exceptStrongMonad E) I (.base 0) (.base 1) m₁ m₂
  have h2 := denoteType_commRL (exceptStrongMonad E) I (.base 0) (.base 1) m₁ m₂
  have hdst : (exceptStrongMonad E).dstL (m₁, m₂) = (exceptStrongMonad E).dstR (m₁, m₂) :=
    h1.symm.trans (h.trans h2)
  have he : e₀ = e₁ := by
    change (Except.error e₀ : Except E (Unit × Unit)) = Except.error e₁ at hdst
    injection hdst
  exact hne he

/-- Explicit `λ_ml` separation witness for `commLR` vs. `commRL` in `List`. -/
theorem commLR_ne_commRL_in_list :
    ∃ (I : Nat → Type) (ρ : Env listStrongMonad I [.comp (.base 1), .comp (.base 0)]),
      denoteType listStrongMonad I ρ (commLR (.base 0) (.base 1)) ≠
      denoteType listStrongMonad I ρ (commRL (.base 0) (.base 1)) := by
  let I : Nat → Type := fun _ => Bool
  let m₁ : listStrongMonad.T (tyDenote listStrongMonad I (.base 0)) := [false, true]
  let m₂ : listStrongMonad.T (tyDenote listStrongMonad I (.base 1)) := [false, true]
  refine ⟨I, .cons (A := .comp (.base 1)) m₂ (.cons (A := .comp (.base 0)) m₁ .nil), ?_⟩
  intro h
  have h1 := denoteType_commLR listStrongMonad I (.base 0) (.base 1) m₁ m₂
  have h2 := denoteType_commRL listStrongMonad I (.base 0) (.base 1) m₁ m₂
  have hdst : listStrongMonad.dstL (m₁, m₂) = listStrongMonad.dstR (m₁, m₂) :=
    h1.symm.trans (h.trans h2)
  change [(false, false), (false, true), (true, false), (true, true)] =
    [(false, false), (true, false), (false, true), (true, true)] at hdst
  have h2' : (false, true) = (true, false) := by
    injection hdst with _ htail
    injection htail with hhead _
  exact Bool.false_ne_true (congrArg Prod.fst h2')

/-- Explicit `λ_ml` separation witness for `commLR` vs. `commRL` in `Cont R` (`|R| ≥ 2`). -/
theorem commLR_ne_commRL_in_cont {R : Type} {r₀ r₁ : R} (hne : r₀ ≠ r₁) :
    ∃ (I : Nat → Type) (ρ : Env (contStrongMonad R) I [.comp (.base 1), .comp (.base 0)]),
      denoteType (contStrongMonad R) I ρ (commLR (.base 0) (.base 1)) ≠
      denoteType (contStrongMonad R) I ρ (commRL (.base 0) (.base 1)) := by
  let I : Nat → Type := fun _ => Unit
  let m₁ : (contStrongMonad R).T (tyDenote (contStrongMonad R) I (.base 0)) := contAbort r₀
  let m₂ : (contStrongMonad R).T (tyDenote (contStrongMonad R) I (.base 1)) := contAbort r₁
  refine ⟨I, .cons (A := .comp (.base 1)) m₂ (.cons (A := .comp (.base 0)) m₁ .nil), ?_⟩
  intro h
  have h1 := denoteType_commLR (contStrongMonad R) I (.base 0) (.base 1) m₁ m₂
  have h2 := denoteType_commRL (contStrongMonad R) I (.base 0) (.base 1) m₁ m₂
  have hdst : (contStrongMonad R).dstL (m₁, m₂) = (contStrongMonad R).dstR (m₁, m₂) :=
    h1.symm.trans (h.trans h2)
  have hr : r₀ = r₁ := congrFun hdst (fun _ => r₀)
  exact hne hr

/-- Canonical default value inhabiting `tyDenote (stateStrongMonad Bool) (fun _ => Unit) A` for
every `λ_ml` type `A`. -/
def stateBoolDefault : (A : Ty) → tyDenote (stateStrongMonad Bool) (fun _ => Unit) A
  | .base _ => ()
  | .unit => ()
  | .prod A B => (stateBoolDefault A, stateBoolDefault B)
  | .arr _ B => fun _ => stateBoolDefault B
  | .comp A => fun s => (stateBoolDefault A, s)

/-- **Unprovability of `let`-Commutativity in General `λ_ml`:**
For EVERY pair of types `A, B : Ty`, Moggi's equational theory `MLCEq` does **not** equate
`commLR A B` and `commRL A B` (proved by `moggi91_type_soundness` against `stateStrongMonad Bool`). -/
theorem not_MLCEq_commLR_commRL (A B : Ty) :
    ¬ MLCEq (commLR A B) (commRL A B) := by
  intro heq
  let I : Nat → Type := fun _ => Unit
  let m₁ : (stateStrongMonad Bool).T (tyDenote (stateStrongMonad Bool) I A) :=
    fun _ => (stateBoolDefault A, false)
  let m₂ : (stateStrongMonad Bool).T (tyDenote (stateStrongMonad Bool) I B) :=
    fun _ => (stateBoolDefault B, true)
  let ρ : Env (stateStrongMonad Bool) I [.comp B, .comp A] :=
    .cons (A := .comp B) m₂ (.cons (A := .comp A) m₁ .nil)
  have hden := moggi91_type_soundness (stateStrongMonad Bool) I heq ρ
  have h1 := denoteType_commLR (stateStrongMonad Bool) I A B m₁ m₂
  have h2 := denoteType_commRL (stateStrongMonad Bool) I A B m₁ m₂
  have hdst : (stateStrongMonad Bool).dstL (m₁, m₂) = (stateStrongMonad Bool).dstR (m₁, m₂) :=
    h1.symm.trans (hden.trans h2)
  have hf : true = false := congrArg (fun f => (f false).2) hdst
  exact Bool.false_ne_true hf.symm

/-! ## Section 4: Strict Call-by-Value vs. Call-by-Name Separations -/

/-! ### 4.1 Discarding an Erroring Argument in `Option` -/

/-- `STLC` term `(λx. ()) (f ())` in context `[1 → base 0]`, testing whether an unused effectful
argument is evaluated. -/
def stlcDiscardApp : STerm [.arr .unit (.base 0)] .unit :=
  .app (.lam .unitVal) (.app (.var .vz) .unitVal)

/-- Base-type interpretation sending every base type to `Nat`. -/
abbrev natBaseInterp : Nat → Type :=
  fun _ => Nat

/-- CBV environment binding `f : 1 → Option Nat` to the always-diverging thunk `fun () => none`. -/
def cbvErrorEnv : Env optionStrongMonad natBaseInterp (cbvCtx [.arr .unit (.base 0)]) :=
  .cons (A := cbvTy (.arr .unit (.base 0))) (fun _ => none) .nil

/-- CBN environment binding `f : Option (Option Unit → Option Nat)` to a pure function returning
`none`. -/
def cbnErrorEnv : Env optionStrongMonad natBaseInterp (cbnCtx [.arr .unit (.base 0)]) :=
  .cons (A := .comp (cbnTy (.arr .unit (.base 0)))) (some (fun _ => none)) .nil

/-- Under CBV in `Option`, `(λx. ()) (err ())` evaluates `err ()` eagerly and diverges (`none`). -/
theorem cbv_discard_option_diverges :
    denoteType optionStrongMonad natBaseInterp cbvErrorEnv (cbvTrans stlcDiscardApp) = none := rfl

/-- Under CBN in `Option`, `(λx. ()) (err ())` discards the unevaluated thunk and returns `some ()`. -/
theorem cbn_discard_option_converges :
    denoteType optionStrongMonad natBaseInterp cbnErrorEnv (cbnTrans stlcDiscardApp) = some () := rfl

/-- **CBV vs. CBN Partiality Separation (`Option`):**
On `(λx. ()) (err ())`, CBV returns `none` while CBN returns `some ()`; consequently unrestricted
`β`-reduction holds under `cbnTrans` (`cbn_beta_n`) yet is **unsound** under `cbvTrans`. -/
theorem cbv_vs_cbn_option_separation :
    denoteType optionStrongMonad natBaseInterp cbvErrorEnv (cbvTrans stlcDiscardApp) ≠
      denoteType optionStrongMonad natBaseInterp cbnErrorEnv (cbnTrans stlcDiscardApp) ∧
    MLCEq (cbnTrans stlcDiscardApp) (cbnTrans (ssubst0 .unitVal (.app (.var .vz) .unitVal))) ∧
    ¬ MLCEq (cbvTrans stlcDiscardApp) (cbvTrans (ssubst0 .unitVal (.app (.var .vz) .unitVal))) := by
  refine ⟨?_, cbn_beta_n .unitVal (.app (.var .vz) .unitVal), ?_⟩
  · intro h
    rw [cbv_discard_option_diverges, cbn_discard_option_converges] at h
    cases h
  · intro heq
    have hden := moggi91_type_soundness optionStrongMonad natBaseInterp heq cbvErrorEnv
    have hnone : (none : Option Unit) = some () := hden
    cases hnone

/-! ### 4.2 Duplicating a Stateful Counter in `State Nat` -/

/-- `STLC` context `[1 → Nat, Nat → Nat → Nat]` holding a counter thunk `inc` and binary adder
`add`. -/
abbrev dupCtx : SCtx :=
  [.arr .unit (.base 0), .arr (.base 0) (.arr (.base 0) (.base 0))]

/-- Body `add x x` in context `[Nat, 1 → Nat, Nat → Nat → Nat]`. -/
def stlcDupBody : STerm (.base 0 :: dupCtx) (.base 0) :=
  .app (.app (.var (.vs (.vs .vz))) (.var .vz)) (.var .vz)

/-- Effectful argument `inc ()` in context `dupCtx`. -/
def stlcDupArg : STerm dupCtx (.base 0) :=
  .app (.var .vz) .unitVal

/-- `STLC` term `(λx. add x x) (inc ())` testing single vs. double evaluation of a stateful argument. -/
def stlcDupApp : STerm dupCtx (.base 0) :=
  .app (.lam stlcDupBody) stlcDupArg

/-- Stateful counter thunk `inc () s = (s, s + 1)` returning the current state and incrementing it. -/
def stateInc : Unit → MoggiState Nat Nat :=
  fun _ s => (s, s + 1)

/-- CBV environment for `stlcDupApp` with `inc` and pure curried addition `add`. -/
def cbvDupEnv : Env (stateStrongMonad Nat) natBaseInterp (cbvCtx dupCtx) :=
  .cons (A := cbvTy (.arr .unit (.base 0))) stateInc
    (.cons (A := cbvTy (.arr (.base 0) (.arr (.base 0) (.base 0))))
      (fun (a : Nat) s => (fun (b : Nat) s' => (a + b, s'), s)) .nil)

/-- CBN environment for `stlcDupApp` with `inc` (evaluating its unit thunk then incrementing) and
strict curried addition `add` (forcing both argument computations left-to-right). -/
def cbnDupEnv : Env (stateStrongMonad Nat) natBaseInterp (cbnCtx dupCtx) :=
  .cons (A := .comp (cbnTy (.arr .unit (.base 0))))
    (fun s => (fun mu s₁ => let p := mu s₁; (p.2, p.2 + 1), s))
    (.cons (A := .comp (cbnTy (.arr (.base 0) (.arr (.base 0) (.base 0)))))
      (fun s =>
        (fun (mx : MoggiState Nat Nat) s₁ =>
          (fun (my : MoggiState Nat Nat) s₂ =>
            let p₁ := mx s₂
            let p₂ := my p₁.2
            (p₁.1 + p₂.1, p₂.2), s₁), s)) .nil)

/-- Under CBV in `State Nat`, `(λx. add x x) (inc ())` increments once (`0 → 1`) and returns
`(0 + 0, 1) = (0, 1)`. -/
theorem cbv_dup_state_once :
    denoteType (stateStrongMonad Nat) natBaseInterp cbvDupEnv (cbvTrans stlcDupApp) 0 =
      ((0 : Nat), (1 : Nat)) :=
  rfl

/-- Under CBN in `State Nat`, `(λx. add x x) (inc ())` runs `inc ()` twice (`0 → 1 → 2`) and
returns `(0 + 1, 2) = (1, 2)`. -/
theorem cbn_dup_state_twice :
    denoteType (stateStrongMonad Nat) natBaseInterp cbnDupEnv (cbnTrans stlcDupApp) 0 =
      ((1 : Nat), (2 : Nat)) :=
  rfl

/-- Under CBV in `State Nat`, the β-reduced term `add (inc ()) (inc ())` runs `inc ()` twice and
returns `(1, 2)`. -/
theorem cbv_dup_reduced_twice :
    denoteType (stateStrongMonad Nat) natBaseInterp cbvDupEnv
      (cbvTrans (ssubst0 stlcDupBody stlcDupArg)) 0 = ((1 : Nat), (2 : Nat)) :=
  rfl

/-- **CBV vs. CBN Stateful Duplication Separation (`State Nat`):**
Starting from state `0`, `(λx. add x x) (inc ())` yields `(0, 1)` under CBV (1 increment) vs.
`(1, 2)` under CBN (2 increments); unrestricted `β` holds under `cbnTrans` (`cbn_beta_n`) yet
fails under `cbvTrans`. -/
theorem cbv_vs_cbn_state_separation :
    denoteType (stateStrongMonad Nat) natBaseInterp cbvDupEnv (cbvTrans stlcDupApp) 0 ≠
      denoteType (stateStrongMonad Nat) natBaseInterp cbnDupEnv (cbnTrans stlcDupApp) 0 ∧
    MLCEq (cbnTrans stlcDupApp) (cbnTrans (ssubst0 stlcDupBody stlcDupArg)) ∧
    ¬ MLCEq (cbvTrans stlcDupApp) (cbvTrans (ssubst0 stlcDupBody stlcDupArg)) := by
  refine ⟨?_, cbn_beta_n stlcDupBody stlcDupArg, ?_⟩
  · intro h
    rw [cbv_dup_state_once, cbn_dup_state_twice] at h
    exact Nat.zero_ne_one (congrArg Prod.fst h)
  · intro heq
    have hden := moggi91_type_soundness (stateStrongMonad Nat) natBaseInterp heq cbvDupEnv
    have h0 := congrFun hden 0
    rw [cbv_dup_state_once, cbv_dup_reduced_twice] at h0
    exact Nat.zero_ne_one (congrArg Prod.fst h0)

/-! ## Section 5: Kernel-Checked Concrete Witnesses & Flagship Theorem 3 -/

/-- Concrete kernel-checked `rfl` witnesses exercising all six canonical Moggi monads
(`Option`, `Except`, `State`, `Reader`, `Writer`, `List`, `Cont`), transformer stacking order,
double-strength agreement vs. divergence, and CBV vs. CBN evaluation. -/
theorem moggi91_six_monads_concrete_witnesses :
    optionStrongMonad.dstL (some (2 : Nat), some (3 : Nat)) = some (2, 3) ∧
    (exceptStrongMonad Nat).dstL (exceptThrow (A := Unit) 1, exceptThrow (A := Unit) 2) =
      .error 1 ∧
    (exceptStrongMonad Nat).dstR (exceptThrow (A := Unit) 1, exceptThrow (A := Unit) 2) =
      .error 2 ∧
    (stateStrongMonad Nat).dstL (statePut 10, statePut 20) 0 = (((), ()), 20) ∧
    (stateStrongMonad Nat).dstR (statePut 10, statePut 20) 0 = (((), ()), 10) ∧
    (readerStrongMonad Nat).dstL (fun r => r + 1, fun r => r * 2) 5 = (6, 10) ∧
    (readerStrongMonad Nat).dstR (fun r => r + 1, fun r => r * 2) 5 = (6, 10) ∧
    (writerStrongMonad natAddMonoid).dstL (((1 : Nat), (4 : Nat)), ((2 : Nat), (7 : Nat))) =
      (((1 : Nat), (2 : Nat)), (11 : Nat)) ∧
    (writerStrongMonad (listMonoid Bool)).dstL (((), [false]), ((), [true])) =
      (((), ()), [false, true]) ∧
    (writerStrongMonad (listMonoid Bool)).dstR (((), [false]), ((), [true])) =
      (((), ()), [true, false]) ∧
    listStrongMonad.dstL ([1, 2], [3, 4]) = [(1, 3), (1, 4), (2, 3), (2, 4)] ∧
    listStrongMonad.dstR ([1, 2], [3, 4]) = [(1, 3), (2, 3), (1, 4), (2, 4)] ∧
    (contStrongMonad Nat).dstL (contAbort (A := Unit) 7, contAbort (A := Unit) 9) (fun _ => 0) =
      7 ∧
    (contStrongMonad Nat).dstR (contAbort (A := Unit) 7, contAbort (A := Unit) 9) (fun _ => 0) =
      9 ∧
    stateOverExceptPutThrow (A := Unit) (42 : Nat) "err" 0 = .error "err" ∧
    exceptOverStatePutThrow (A := Unit) (42 : Nat) "err" 0 = (.error "err", 42) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Flagship Theorem 3 (Moggi 1991 Commutativity Hierarchy, Transformer Non-Commutativity, and
Effect-Order / CBV-vs.-CBN Separation Sharpness):**
Synthesizes the complete effect-algebra separation picture of Moggi's 1991 framework:
1. `Reader R`, `Option`, and commutative `Writer W` are commutative strong monads (`dstL = dstR`).
2. `State S` (`|S| ≥ 2`), `Except E` (`|E| ≥ 2`), non-commutative `Writer`, `List`, and `Cont R`
   (`|R| ≥ 2`) are strictly non-commutative (`dstL ≠ dstR`).
3. Unrestricted `let`-commutativity (`commLR = commRL`) is unprovable in Moggi's general equational
   calculus `MLCEq` for every pair of types `A, B`.
4. Monad transformer stacking is strictly non-commutative (`StateT Bool (Except Unit)` vs.
   `ExceptT Unit (State Bool)` differ in rollback vs. preserved state and have no bijection at
   `Empty`).
5. CBV and CBN are strictly separated in both `Option` (discarding an error) and `State Nat`
   (duplicating a state increment), with unrestricted `β` sound in CBN yet unsound in CBV. -/
theorem moggi91_effect_monads_and_separation_theorem :
    (∀ R : Type, IsCommutative (readerStrongMonad R)) ∧
    IsCommutative optionStrongMonad ∧
    (∀ W : MonoidData, IsCommutative (writerStrongMonad W) ↔ IsCommMonoid W) ∧
    (∀ {S : Type} {s₀ s₁ : S}, s₀ ≠ s₁ → ¬ IsCommutative (stateStrongMonad S)) ∧
    (∀ {E : Type} {e₀ e₁ : E}, e₀ ≠ e₁ → ¬ IsCommutative (exceptStrongMonad E)) ∧
    ¬ IsCommutative listStrongMonad ∧
    (∀ {R : Type} {r₀ r₁ : R}, r₀ ≠ r₁ → ¬ IsCommutative (contStrongMonad R)) ∧
    (∀ A B : Ty, ¬ MLCEq (commLR A B) (commRL A B)) ∧
    (¬ ∃ (toFun : (stateOverExcept Bool Unit).T Empty → (exceptOverState Bool Unit).T Empty)
        (invFun : (exceptOverState Bool Unit).T Empty → (stateOverExcept Bool Unit).T Empty),
        ∀ y, toFun (invFun y) = y) ∧
    (denoteType optionStrongMonad natBaseInterp cbvErrorEnv (cbvTrans stlcDiscardApp) ≠
      denoteType optionStrongMonad natBaseInterp cbnErrorEnv (cbnTrans stlcDiscardApp)) ∧
    (denoteType (stateStrongMonad Nat) natBaseInterp cbvDupEnv (cbvTrans stlcDupApp) 0 ≠
      denoteType (stateStrongMonad Nat) natBaseInterp cbnDupEnv (cbnTrans stlcDupApp) 0) :=
  ⟨readerStrongMonad_commutative,
   optionStrongMonad_commutative,
   writerStrongMonad_commutative_iff,
   fun hne => stateStrongMonad_not_commutative hne,
   fun hne => exceptStrongMonad_not_commutative hne,
   listStrongMonad_not_commutative,
   fun hne => contStrongMonad_not_commutative hne,
   not_MLCEq_commLR_commRL,
   stateOverExcept_not_iso_exceptOverState,
   cbv_vs_cbn_option_separation.1,
   cbv_vs_cbn_state_separation.1⟩

end PNP.Moggi91
