/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Group.Defs

set_option autoImplicit false

/-!
# Algebraic Operations, Generic Effects, and Free Monads (Plotkin–Power 2003 Core)

This module formalizes the core definitions and Flagship Theorem 1 of Gordon Plotkin and
John Power, *"Algebraic Operations and Generic Effects"*, *Applied Categorical Structures*
**11**(1):69–94 (February 2003), `doi:10.1023/a:1023064908962`.

## Contents

1. **Concrete Strong Monads (`PPMonad`):** Lawful monads on `Type` equipped with their
   canonical tensorial strength `strength : X × T Y → T (X × Y)` satisfying all four
   Kock–Moggi strength axioms (`strength_id`, `strength_assoc`, `strength_pure`,
   `strength_bind`), together with monad morphisms (`PPMonadHom`), monad isomorphisms
   (`PPMonadIso`), and canonical computational monads (`Id`, `StateM'`, `Except`,
   `WriterM`, `ReaderM`, `ContM`, `List`).
2. **Algebraic Operations & Generic Effects (`AlgOp`, `GenEff`):**
   An algebraic operation `α : AlgOp T P A` of parameter type `P` and arity `A` on a strong
   monad `T` is a family `op : ∀ {X}, P → (A → T X) → T X` commuting with Kleisli sequencing:
   `bind (op p k) f = op p (fun a => bind (k a) f)`. A generic effect is a Kleisli arrow
   `g : P → T A`.
3. **Flagship Theorem 1 (`pp03_algOp_equiv_genEff`):**
   Establishes the exact bijection `AlgOp T P A ≃ GenEff T P A` for every strong monad `T`,
   parameter type `P`, and arity `A`, together with functorial naturality along monad
   morphisms (`pp03_algOp_equiv_genEff_natural`) and strength-naturality corollaries.
4. **Effect Signatures, Free Monads, and `Σ`-Algebras (`EffSig`, `Free`, `EffAlgebra`):**
   Constructs the free operation-tree monad `Free Σ X`, proves all three monad laws,
   exhibits each signature symbol `σ : Σ.Op` as both a canonical algebraic operation and
   generic effect on `Free Σ`, and proves the **Universal Property of the Free Monad** for
   both `Σ`-algebras (`free_fold_unique`, `free_algHom_equiv`) and monad morphisms
   (`free_monadHom_equiv_genEff`, `free_monadHom_equiv_algOp`).

## Historical Credit and Prior Art

- **Moggi (1991):** Strong monads as models of computational effects.
- **Plotkin & Power (2001, 2002, 2003, `doi:10.1023/a:1023064908962`):** Introduced
  algebraic operations, generic effects, and Theorem 1 (`AlgOp ≃ GenEff`), launching the
  algebraic theory of computational effects.
- **Plotkin & Pretnar (2009, 2013), Bauer & Pretnar (Eff), Hyland–Plotkin–Power (2006):**
  Extended algebraic operations with effect handlers and combinations of effect theories.
- **Prior Mechanizations:** Free monads, algebraic effect signatures, and the
  algebraic-operation / generic-effect correspondence have been mechanized in prior Coq,
  Agda, and Lean formalizations.
-/

namespace PNP.PP03AlgebraicOpAndGenericEffectCore

/-! ## Section 1: Concrete Strong Monads, Morphisms, and Isomorphisms -/

/-- A lawful monad on `Type` (in `Set`, every monad is canonically strong; see `strength`
and its four Kock–Moggi laws below). -/
class PPMonad (T : Type → Type) where
  /- Unit (return) of the monad. -/
  pure : ∀ {X : Type}, X → T X
  /- Kleisli extension (bind) of the monad. -/
  bind : ∀ {X Y : Type}, T X → (X → T Y) → T Y
  /- Left unit law: `bind (pure x) f = f x`. -/
  pure_bind : ∀ {X Y : Type} (x : X) (f : X → T Y), bind (pure x) f = f x
  /- Right unit law: `bind m pure = m`. -/
  bind_pure : ∀ {X : Type} (m : T X), bind m pure = m
  /- Associativity of Kleisli composition. -/
  bind_assoc : ∀ {X Y Z : Type} (m : T X) (f : X → T Y) (g : Y → T Z),
    bind (bind m f) g = bind m (fun x => bind (f x) g)

namespace PPMonad

variable {T : Type → Type} [PPMonad T]

/-- Functorial action `map f m = bind m (pure ∘ f)` induced by a `PPMonad`. -/
def map {X Y : Type} (f : X → Y) (m : T X) : T Y :=
  bind m (fun x => pure (f x))

/-- Functor identity law for `PPMonad.map`. -/
@[simp] theorem map_id {X : Type} (m : T X) : map (fun x => x) m = m :=
  bind_pure m

/-- Functor composition law for `PPMonad.map`. -/
theorem map_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) (m : T X) :
    map (fun x => g (f x)) m = map g (map f m) := by
  unfold map
  rw [bind_assoc]
  congr 1
  funext x
  rw [pure_bind]

/-- Interaction of `map` with `pure`. -/
@[simp] theorem map_pure {X Y : Type} (f : X → Y) (x : X) :
    map f (pure x) = pure (T := T) (f x) :=
  pure_bind x (fun y => pure (f y))

/-- Interaction of `bind` after `map`. -/
theorem bind_map {X Y Z : Type} (f : X → Y) (m : T X) (g : Y → T Z) :
    bind (map f m) g = bind m (fun x => g (f x)) := by
  unfold map
  rw [bind_assoc]
  congr 1
  funext x
  rw [pure_bind]

/-- Interaction of `map` after `bind`. -/
theorem map_bind {X Y Z : Type} (f : Y → Z) (m : T X) (g : X → T Y) :
    map f (bind m g) = bind m (fun x => map f (g x)) :=
  bind_assoc m g (fun y => pure (f y))

/-- Monadic multiplication `join m = bind m id`. -/
def join {X : Type} (m : T (T X)) : T X :=
  bind m (fun x => x)

/-- Left unit law for `join`: `join (pure m) = m`. -/
@[simp] theorem join_pure {X : Type} (m : T X) : join (pure m) = m :=
  pure_bind m (fun x => x)

/-- Right unit law for `join`: `join (map pure m) = m`. -/
@[simp] theorem join_map_pure {X : Type} (m : T X) : join (map pure m) = m := by
  unfold join
  rw [bind_map]
  exact bind_pure m

/-- Associativity of `join`: `join (join m) = join (map join m)`. -/
theorem join_assoc {X : Type} (m : T (T (T X))) :
    join (join m) = join (map join m) := by
  unfold join
  rw [bind_assoc, bind_map]

/-- Canonical tensorial strength `t_{X,Y} : X × T Y → T (X × Y)` making every `PPMonad`
a strong monad on `Type` in the sense of Moggi (1991) and Plotkin–Power (2003). -/
def strength {X Y : Type} (p : X × T Y) : T (X × Y) :=
  bind p.2 (fun y => pure (p.1, y))

/-- First Kock–Moggi strength law (left unitor coherence). -/
theorem strength_id {X : Type} (m : T X) :
    map Prod.snd (strength ((), m)) = m := by
  unfold strength
  rw [map_bind]
  have hfun : (fun x : X => map Prod.snd (pure (T := T) ((), x))) = pure := by
    funext x
    exact map_pure Prod.snd ((), x)
  change bind m (fun x : X => map Prod.snd (pure (T := T) ((), x))) = m
  rw [hfun]
  exact bind_pure m

/-- Second Kock–Moggi strength law (associator coherence). -/
theorem strength_assoc {X Y Z : Type} (x : X) (y : Y) (m : T Z) :
    map (fun p : (X × Y) × Z => (p.1.1, (p.1.2, p.2))) (strength ((x, y), m)) =
      strength (x, strength (y, m)) := by
  unfold strength
  rw [map_bind, bind_assoc]
  congr 1
  funext z
  rw [map_pure, pure_bind]

/-- Third Kock–Moggi strength law (unit coherence). -/
theorem strength_pure {X Y : Type} (x : X) (y : Y) :
    strength (T := T) (x, pure y) = pure (x, y) := by
  unfold strength
  exact pure_bind y (fun z => pure (x, z))

/-- Fourth Kock–Moggi strength law (multiplication / `bind` coherence). -/
theorem strength_bind {X Y Z : Type} (x : X) (m : T Y) (f : Y → T Z) :
    strength (x, bind m f) = bind (strength (x, m)) (fun p => strength (p.1, f p.2)) := by
  unfold strength
  rw [bind_assoc, bind_assoc]
  congr 1
  funext y
  rw [pure_bind]

end PPMonad

/-- A monad morphism `η : T₁ → T₂` preserving `pure` and `bind`. -/
structure PPMonadHom (T₁ T₂ : Type → Type) [PPMonad T₁] [PPMonad T₂] where
  /- Component at each type `X`. -/
  toFun : ∀ {X : Type}, T₁ X → T₂ X
  /- Preservation of `pure`. -/
  map_pure : ∀ {X : Type} (x : X), toFun (PPMonad.pure x) = PPMonad.pure x
  /- Preservation of `bind`. -/
  map_bind : ∀ {X Y : Type} (m : T₁ X) (f : X → T₁ Y),
    toFun (PPMonad.bind m f) = PPMonad.bind (toFun m) (fun x => toFun (f x))

/-- Extensionality for monad morphisms. -/
theorem PPMonadHom.ext {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    {η₁ η₂ : PPMonadHom T₁ T₂}
    (h : ∀ {X : Type} (m : T₁ X), η₁.toFun m = η₂.toFun m) : η₁ = η₂ := by
  cases η₁ with
  | mk f₁ hp₁ hb₁ =>
    cases η₂ with
    | mk f₂ hp₂ hb₂ =>
      have hf : @f₁ = @f₂ := by
        funext X m
        exact h m
      subst hf
      rfl

/-- Every monad morphism automatically preserves `PPMonad.map`. -/
theorem PPMonadHom.map_map {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    (η : PPMonadHom T₁ T₂) {X Y : Type} (f : X → Y) (m : T₁ X) :
    η.toFun (PPMonad.map f m) = PPMonad.map f (η.toFun m) := by
  unfold PPMonad.map
  rw [η.map_bind]
  congr 1
  funext x
  exact η.map_pure (f x)

/-- Every monad morphism automatically preserves the canonical tensorial strength. -/
theorem PPMonadHom.map_strength {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    (η : PPMonadHom T₁ T₂) {X Y : Type} (x : X) (m : T₁ Y) :
    η.toFun (PPMonad.strength (x, m)) = PPMonad.strength (x, η.toFun m) := by
  unfold PPMonad.strength
  rw [η.map_bind]
  congr 1
  funext y
  exact η.map_pure (x, y)

/-- Identity monad morphism. -/
def PPMonadHom.id (T : Type → Type) [PPMonad T] : PPMonadHom T T where
  toFun := fun m => m
  map_pure := fun _ => rfl
  map_bind := fun _ _ => rfl

/-- Composition of monad morphisms. -/
def PPMonadHom.comp {T₁ T₂ T₃ : Type → Type} [PPMonad T₁] [PPMonad T₂] [PPMonad T₃]
    (η₂ : PPMonadHom T₂ T₃) (η₁ : PPMonadHom T₁ T₂) : PPMonadHom T₁ T₃ where
  toFun := fun m => η₂.toFun (η₁.toFun m)
  map_pure := fun x => by rw [η₁.map_pure, η₂.map_pure]
  map_bind := fun m f => by rw [η₁.map_bind, η₂.map_bind]

/-- A monad isomorphism: mutually inverse monad morphisms between `T₁` and `T₂`. -/
structure PPMonadIso (T₁ T₂ : Type → Type) [PPMonad T₁] [PPMonad T₂] where
  /- Forward monad morphism. -/
  toHom : PPMonadHom T₁ T₂
  /- Inverse monad morphism. -/
  invHom : PPMonadHom T₂ T₁
  /- Left round-trip identity. -/
  left_inv : ∀ {X : Type} (m : T₁ X), invHom.toFun (toHom.toFun m) = m
  /- Right round-trip identity. -/
  right_inv : ∀ {X : Type} (m : T₂ X), toHom.toFun (invHom.toFun m) = m

/-- Componentwise type equivalence extracted from a monad isomorphism. -/
def PPMonadIso.equivAt {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    (e : PPMonadIso T₁ T₂) (X : Type) : T₁ X ≃ T₂ X where
  toFun := e.toHom.toFun
  invFun := e.invHom.toFun
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Symmetry of monad isomorphisms. -/
def PPMonadIso.symm {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    (e : PPMonadIso T₁ T₂) : PPMonadIso T₂ T₁ where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Build a `PPMonadIso` from a forward monad morphism and a componentwise two-sided
inverse (the inverse automatically preserves `pure` and `bind`). -/
def PPMonadIso.ofInv {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    (toHom : PPMonadHom T₁ T₂)
    (invFun : ∀ {X : Type}, T₂ X → T₁ X)
    (left_inv : ∀ {X : Type} (m : T₁ X), invFun (toHom.toFun m) = m)
    (right_inv : ∀ {X : Type} (m : T₂ X), toHom.toFun (invFun m) = m) :
    PPMonadIso T₁ T₂ where
  toHom := toHom
  invHom :=
    { toFun := invFun
      map_pure := fun x => by
        calc
          invFun (PPMonad.pure x) = invFun (toHom.toFun (PPMonad.pure x)) := by
            rw [toHom.map_pure]
          _ = PPMonad.pure x := left_inv (PPMonad.pure x)
      map_bind := fun m f => by
        have hfn : (fun x => toHom.toFun (invFun (f x))) = f := by
          funext x
          exact right_inv (f x)
        calc
          invFun (PPMonad.bind m f)
              = invFun (PPMonad.bind (toHom.toFun (invFun m))
                  (fun x => toHom.toFun (invFun (f x)))) := by
                rw [right_inv m, hfn]
          _ = invFun (toHom.toFun (PPMonad.bind (invFun m) (fun x => invFun (f x)))) := by
                rw [toHom.map_bind]
          _ = PPMonad.bind (invFun m) (fun x => invFun (f x)) := left_inv _ }
  left_inv := left_inv
  right_inv := right_inv

/-! ## Section 2: Canonical Computational Monads -/

/-- State monad carrier `S → X × S`. -/
abbrev StateM' (S : Type) (X : Type) : Type := S → X × S

/-- Writer (output) monad carrier `X × W`. -/
abbrev WriterM (W : Type) (X : Type) : Type := X × W

/-- Reader (environment) monad carrier `R → X`. -/
abbrev ReaderM (R : Type) (X : Type) : Type := R → X

/-- Continuation monad carrier `(X → R) → R`. -/
abbrev ContM (R : Type) (X : Type) : Type := (X → R) → R

instance : PPMonad Id where
  pure := fun x => x
  bind := fun m f => f m
  pure_bind := fun _ _ => rfl
  bind_pure := fun _ => rfl
  bind_assoc := fun _ _ _ => rfl

instance (S : Type) : PPMonad (StateM' S) where
  pure := fun x s => (x, s)
  bind := fun m f s => let p := m s; f p.1 p.2
  pure_bind := fun _ _ => rfl
  bind_pure := fun _ => rfl
  bind_assoc := fun _ _ _ => rfl

instance (E : Type) : PPMonad (Except E) where
  pure := Except.ok
  bind := fun m f => match m with | .ok x => f x | .error e => .error e
  pure_bind := fun _ _ => rfl
  bind_pure := fun m => by cases m <;> rfl
  bind_assoc := fun m _ _ => by cases m <;> rfl

instance (W : Type) [Monoid W] : PPMonad (WriterM W) where
  pure := fun x => (x, 1)
  bind := fun m f => let r := f m.1; (r.1, m.2 * r.2)
  pure_bind := fun x f => by
    dsimp only
    rcases f x with ⟨y, w⟩
    simp
  bind_pure := fun m => by
    rcases m with ⟨x, w⟩
    simp
  bind_assoc := fun m f g => by
    rcases m with ⟨x, w₁⟩
    dsimp only
    rcases f x with ⟨y, w₂⟩
    dsimp only
    rcases g y with ⟨z, w₃⟩
    simp [mul_assoc]

instance (R : Type) : PPMonad (ReaderM R) where
  pure := fun x _ => x
  bind := fun m f r => f (m r) r
  pure_bind := fun _ _ => rfl
  bind_pure := fun _ => rfl
  bind_assoc := fun _ _ _ => rfl

instance (R : Type) : PPMonad (ContM R) where
  pure := fun x k => k x
  bind := fun m f k => m (fun x => f x k)
  pure_bind := fun _ _ => rfl
  bind_pure := fun _ => rfl
  bind_assoc := fun _ _ _ => rfl

instance : PPMonad List where
  pure := fun x => [x]
  bind := fun m f => m.flatMap f
  pure_bind := fun x f => by simp
  bind_pure := fun m => by simp
  bind_assoc := fun m f g => by
    induction m with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

/-! ## Section 3: Algebraic Operations, Generic Effects, and Theorem 1 -/

/-- An **algebraic operation** on a strong monad `T` with parameter type `P` and arity `A`
(Plotkin & Power 2003, Definition 1): a family `op_X : P → (A → T X) → T X` that commutes
with Kleisli sequencing `bind`. -/
structure AlgOp (T : Type → Type) [PPMonad T] (P A : Type) where
  /- Operation family indexed by the result type `X`. -/
  op : ∀ {X : Type}, P → (A → T X) → T X
  /- Algebraicity (naturality with respect to free `T`-algebra homomorphisms / Kleisli
  sequencing). -/
  algebraic : ∀ {X Y : Type} (p : P) (k : A → T X) (f : X → T Y),
    PPMonad.bind (op p k) f = op p (fun a => PPMonad.bind (k a) f)

/-- Extensionality for algebraic operations. -/
theorem AlgOp.ext {T : Type → Type} [PPMonad T] {P A : Type}
    {α β : AlgOp T P A}
    (h : ∀ {X : Type} (p : P) (k : A → T X), α.op p k = β.op p k) : α = β := by
  cases α with
  | mk op₁ alg₁ =>
    cases β with
    | mk op₂ alg₂ =>
      have hop : @op₁ = @op₂ := by
        funext X p k
        exact h p k
      subst hop
      rfl

/-- Every algebraic operation is automatically natural with respect to `PPMonad.map`. -/
theorem AlgOp.map_natural {T : Type → Type} [PPMonad T] {P A X Y : Type}
    (α : AlgOp T P A) (p : P) (k : A → T X) (f : X → Y) :
    PPMonad.map f (α.op p k) = α.op p (fun a => PPMonad.map f (k a)) :=
  α.algebraic p k (fun x => PPMonad.pure (f x))

/-- Every algebraic operation commutes with the canonical tensorial strength. -/
theorem AlgOp.strength_natural {T : Type → Type} [PPMonad T] {P A X Y : Type}
    (α : AlgOp T P A) (x : X) (p : P) (k : A → T Y) :
    PPMonad.strength (x, α.op p k) = α.op p (fun a => PPMonad.strength (x, k a)) :=
  α.algebraic p k (fun y => PPMonad.pure (x, y))

/-- A **generic effect** on `T` of parameter type `P` and result (arity) type `A`
(Plotkin & Power 2003, Section 2): a Kleisli map `P → T A`. -/
abbrev GenEff (T : Type → Type) (P A : Type) : Type := P → T A

/-- Forward direction of Plotkin–Power Theorem 1: extract a generic effect from an
algebraic operation by applying it to `PPMonad.pure`. -/
def algOpToGenEff {T : Type → Type} [PPMonad T] {P A : Type}
    (α : AlgOp T P A) : GenEff T P A :=
  fun p => α.op p PPMonad.pure

/-- Inverse direction of Plotkin–Power Theorem 1: construct an algebraic operation from
a generic effect `g : P → T A` via Kleisli sequencing `p, k ↦ bind (g p) k`. -/
def genEffToAlgOp {T : Type → Type} [PPMonad T] {P A : Type}
    (g : GenEff T P A) : AlgOp T P A where
  op := fun p k => PPMonad.bind (g p) k
  algebraic := fun p k f => PPMonad.bind_assoc (g p) k f

/-- First round-trip of Plotkin–Power Theorem 1: `genEffToAlgOp (algOpToGenEff α) = α`. -/
theorem genEffToAlgOp_algOpToGenEff {T : Type → Type} [PPMonad T] {P A : Type}
    (α : AlgOp T P A) : genEffToAlgOp (algOpToGenEff α) = α := by
  apply AlgOp.ext
  intro X p k
  show PPMonad.bind (α.op p PPMonad.pure) k = α.op p k
  rw [α.algebraic]
  congr 1
  funext a
  exact PPMonad.pure_bind a k

/-- Second round-trip of Plotkin–Power Theorem 1: `algOpToGenEff (genEffToAlgOp g) = g`. -/
theorem algOpToGenEff_genEffToAlgOp {T : Type → Type} [PPMonad T] {P A : Type}
    (g : GenEff T P A) : algOpToGenEff (genEffToAlgOp g) = g := by
  funext p
  exact PPMonad.bind_pure (g p)

/-- **Flagship Theorem 1 (Plotkin & Power 2003, Theorem 1):**
For every strong monad `T`, parameter type `P`, and arity type `A`, algebraic operations
`AlgOp T P A` are in exact bijection with generic effects `GenEff T P A = (P → T A)`. -/
def pp03_algOp_equiv_genEff (T : Type → Type) [PPMonad T] (P A : Type) :
    AlgOp T P A ≃ GenEff T P A where
  toFun := algOpToGenEff
  invFun := genEffToAlgOp
  left_inv := genEffToAlgOp_algOpToGenEff
  right_inv := algOpToGenEff_genEffToAlgOp

/-- Transport a generic effect along a monad morphism `η : T₁ → T₂`. -/
def transportGenEff {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂] {P A : Type}
    (η : PPMonadHom T₁ T₂) (g : GenEff T₁ P A) : GenEff T₂ P A :=
  fun p => η.toFun (g p)

/-- Transport an algebraic operation along a monad morphism `η : T₁ → T₂` via Theorem 1. -/
def transportAlgOp {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂] {P A : Type}
    (η : PPMonadHom T₁ T₂) (α : AlgOp T₁ P A) : AlgOp T₂ P A :=
  genEffToAlgOp (transportGenEff η (algOpToGenEff α))

/-- **Naturality of Plotkin–Power Theorem 1 along monad morphisms:** transporting an
algebraic operation along `η : T₁ → T₂` commutes with `pp03_algOp_equiv_genEff`, and the
transported operation agrees with `η` on every `T₁`-continuation. -/
theorem pp03_algOp_equiv_genEff_natural {T₁ T₂ : Type → Type} [PPMonad T₁] [PPMonad T₂]
    {P A : Type} (η : PPMonadHom T₁ T₂) (α : AlgOp T₁ P A) :
    algOpToGenEff (transportAlgOp η α) = transportGenEff η (algOpToGenEff α) ∧
    ∀ {X : Type} (p : P) (k : A → T₁ X),
      (transportAlgOp η α).op p (fun a => η.toFun (k a)) = η.toFun (α.op p k) := by
  refine ⟨algOpToGenEff_genEffToAlgOp _, ?_⟩
  intro X p k
  show PPMonad.bind (η.toFun (α.op p PPMonad.pure)) (fun a => η.toFun (k a)) = η.toFun (α.op p k)
  rw [← η.map_bind, α.algebraic]
  congr 2
  funext a
  exact PPMonad.pure_bind a k

/-- An algebraic operation on `T` is uniquely determined by its action on `PPMonad.pure`. -/
theorem algOp_eq_iff_genEff_eq {T : Type → Type} [PPMonad T] {P A : Type}
    (α β : AlgOp T P A) :
    α = β ↔ ∀ p : P, α.op p PPMonad.pure = β.op p PPMonad.pure := by
  constructor
  · intro h p
    rw [h]
  · intro h
    have hg : algOpToGenEff α = algOpToGenEff β := funext h
    exact (pp03_algOp_equiv_genEff T P A).injective hg

/-! ## Section 4: Effect Signatures, Free Monads, and Universal Property -/

/-- An **algebraic effect signature**: a type of operation symbols `Op`, each with a
parameter type `Param σ` and an arity (continuation input) type `Arity σ`. -/
structure EffSig where
  /- Operation symbols in the signature. -/
  Op : Type
  /- Parameter type passed into each operation call. -/
  Param : Op → Type
  /- Arity (return-value / branching) type of each operation call. -/
  Arity : Op → Type

/-- The **free monad** (operation tree type) `Free Sig X` generated by an effect signature
`Sig` over a carrier of return values `X`. -/
inductive Free (Sig : EffSig) (X : Type) : Type where
  /- Pure return value leaf. -/
  | pure : X → Free Sig X
  /- Operation node parameterized by `p : Sig.Param σ` with continuation `k`. -/
  | op : (σ : Sig.Op) → Sig.Param σ → (Sig.Arity σ → Free Sig X) → Free Sig X

namespace Free

variable {Sig : EffSig}

/-- Monadic substitution (`bind`) on free operation trees `Free Sig`. -/
def bind {X Y : Type} : Free Sig X → (X → Free Sig Y) → Free Sig Y
  | .pure x, f => f x
  | .op σ p k, f => .op σ p (fun a => bind (k a) f)

/-- Left unit law for `Free.bind`. -/
@[simp] theorem pure_bind {X Y : Type} (x : X) (f : X → Free Sig Y) :
    bind (.pure x) f = f x := rfl

/-- Reduction of `Free.bind` on an operation node. -/
@[simp] theorem op_bind {X Y : Type} (σ : Sig.Op) (p : Sig.Param σ)
    (k : Sig.Arity σ → Free Sig X) (f : X → Free Sig Y) :
    bind (.op σ p k) f = .op σ p (fun a => bind (k a) f) := rfl

/-- Right unit law for `Free.bind`. -/
theorem bind_pure {X : Type} (m : Free Sig X) : bind m .pure = m := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    simp only [bind]
    congr 1
    funext a
    exact ih a

/-- Associativity of `Free.bind`. -/
theorem bind_assoc {X Y Z : Type} (m : Free Sig X) (f : X → Free Sig Y) (g : Y → Free Sig Z) :
    bind (bind m f) g = bind m (fun x => bind (f x) g) := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    simp only [bind]
    congr 1
    funext a
    exact ih a

instance (Sig : EffSig) : PPMonad (Free Sig) where
  pure := Free.pure
  bind := Free.bind
  pure_bind := Free.pure_bind
  bind_pure := Free.bind_pure
  bind_assoc := Free.bind_assoc

/-- Every signature symbol `σ : Sig.Op` defines a canonical algebraic operation on `Free Sig`. -/
def algOp (σ : Sig.Op) : AlgOp (Free Sig) (Sig.Param σ) (Sig.Arity σ) where
  op := fun p k => .op σ p k
  algebraic := fun _ _ _ => rfl

/-- Generic effect `p ↦ op σ p pure` on `Free Sig` corresponding to `σ : Sig.Op`. -/
def genEff (σ : Sig.Op) : GenEff (Free Sig) (Sig.Param σ) (Sig.Arity σ) :=
  fun p => .op σ p .pure

/-- Theorem 1 maps `Free.algOp σ` directly to `Free.genEff σ`. -/
theorem algOpToGenEff_free (σ : Sig.Op) :
    algOpToGenEff (algOp (Sig := Sig) σ) = genEff σ := rfl

end Free

/-- A **`Sig`-algebra** on carrier type `A`: an interpretation of every operation symbol
`σ : Sig.Op` as a map `Sig.Param σ → (Sig.Arity σ → A) → A`. -/
structure EffAlgebra (Sig : EffSig) (A : Type) where
  /- Algebraic interpretation of each signature operation. -/
  alg : (σ : Sig.Op) → Sig.Param σ → (Sig.Arity σ → A) → A

/-- A homomorphism of `Sig`-algebras from `algA` to `algB`. -/
structure AlgHom {Sig : EffSig} {A B : Type}
    (algA : EffAlgebra Sig A) (algB : EffAlgebra Sig B) where
  /- Underlying carrier function. -/
  toFun : A → B
  /- Preservation of every `Sig`-operation. -/
  map_op : ∀ (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → A),
    toFun (algA.alg σ p k) = algB.alg σ p (fun a => toFun (k a))

/-- Extensionality for `Sig`-algebra homomorphisms. -/
theorem AlgHom.ext {Sig : EffSig} {A B : Type}
    {algA : EffAlgebra Sig A} {algB : EffAlgebra Sig B}
    {h₁ h₂ : AlgHom algA algB} (h : ∀ a, h₁.toFun a = h₂.toFun a) : h₁ = h₂ := by
  cases h₁ with
  | mk f₁ m₁ =>
    cases h₂ with
    | mk f₂ m₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      rfl

/-- The free `Sig`-algebra structure on `Free Sig X`. -/
def freeAlgebra (Sig : EffSig) (X : Type) : EffAlgebra Sig (Free Sig X) where
  alg := fun σ p k => .op σ p k

/-- Catamorphism (`fold`) interpreting `Free Sig X` into any `Sig`-algebra `algA` given a
generator assignment `gen : X → A`. -/
def Free.fold {Sig : EffSig} {X A : Type} (algA : EffAlgebra Sig A) (gen : X → A) :
    Free Sig X → A
  | .pure x => gen x
  | .op σ p k => algA.alg σ p (fun a => Free.fold algA gen (k a))

/-- Reduction of `Free.fold` on `pure`. -/
@[simp] theorem Free.fold_pure {Sig : EffSig} {X A : Type}
    (algA : EffAlgebra Sig A) (gen : X → A) (x : X) :
    Free.fold algA gen (.pure x) = gen x := rfl

/-- Reduction of `Free.fold` on `op`. -/
@[simp] theorem Free.fold_op {Sig : EffSig} {X A : Type}
    (algA : EffAlgebra Sig A) (gen : X → A)
    (σ : Sig.Op) (p : Sig.Param σ) (k : Sig.Arity σ → Free Sig X) :
    Free.fold algA gen (.op σ p k) = algA.alg σ p (fun a => Free.fold algA gen (k a)) := rfl

/-- Substitution law for `Free.fold`: folding after `Free.bind` fuses into a single fold. -/
theorem Free.fold_bind {Sig : EffSig} {X Y A : Type}
    (algA : EffAlgebra Sig A) (gen : Y → A) (m : Free Sig X) (f : X → Free Sig Y) :
    Free.fold algA gen (m.bind f) = Free.fold algA (fun x => Free.fold algA gen (f x)) m := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    simp only [Free.bind, Free.fold]
    congr 1
    funext a
    exact ih a

/-- `Free.fold algA gen` packaged as a `Sig`-algebra homomorphism from `freeAlgebra Sig X`. -/
def Free.foldHom {Sig : EffSig} {X A : Type}
    (algA : EffAlgebra Sig A) (gen : X → A) : AlgHom (freeAlgebra Sig X) algA where
  toFun := Free.fold algA gen
  map_op := fun _ _ _ => rfl

/-- **Universal Property of the Free Monad (Uniqueness):** Every `Sig`-algebra homomorphism
`h : Free Sig X → A` is uniquely determined by its restriction `h ∘ Free.pure` to generators. -/
theorem free_fold_unique {Sig : EffSig} {X A : Type}
    {algA : EffAlgebra Sig A} (h : AlgHom (freeAlgebra Sig X) algA) (m : Free Sig X) :
    h.toFun m = Free.fold algA (fun x => h.toFun (.pure x)) m := by
  induction m with
  | pure x => rfl
  | op σ p k ih =>
    rw [show Free.op σ p k = (freeAlgebra Sig X).alg σ p k from rfl, h.map_op]
    change algA.alg σ p (fun a => h.toFun (k a)) =
      algA.alg σ p (fun a => Free.fold algA (fun x => h.toFun (.pure x)) (k a))
    congr 1
    funext a
    exact ih a

/-- Exact universal-property equivalence `AlgHom (freeAlgebra Sig X) algA ≃ (X → A)`. -/
def free_algHom_equiv (Sig : EffSig) (X A : Type) (algA : EffAlgebra Sig A) :
    AlgHom (freeAlgebra Sig X) algA ≃ (X → A) where
  toFun := fun h x => h.toFun (.pure x)
  invFun := fun gen => Free.foldHom algA gen
  left_inv := fun h => by
    apply AlgHom.ext
    intro m
    exact (free_fold_unique h m).symm
  right_inv := fun _ => rfl

/-! ## Section 5: Universal Property for Monad Morphisms (Linking Free Monads & Theorem 1) -/

/-- Interpret `Free Sig` into any strong monad `T` from a family of generic effects
`g : ∀ σ, GenEff T (Sig.Param σ) (Sig.Arity σ)`. -/
def Free.interpretGenEff {Sig : EffSig} {T : Type → Type} [PPMonad T]
    (g : ∀ σ : Sig.Op, GenEff T (Sig.Param σ) (Sig.Arity σ)) : PPMonadHom (Free Sig) T where
  toFun := fun {X} =>
    Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure
  map_pure := fun _ => rfl
  map_bind := fun m f => by
    induction m with
    | pure x =>
      exact (PPMonad.pure_bind (T := T) x
        (fun y => Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure (f y))).symm
    | op σ p k ih =>
      change PPMonad.bind (g σ p) (fun a =>
          Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure (Free.bind (k a) f)) =
        PPMonad.bind (PPMonad.bind (g σ p) (fun a =>
          Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure (k a)))
          (fun x => Free.fold ⟨fun σ p k => PPMonad.bind (g σ p) k⟩ PPMonad.pure (f x))
      rw [PPMonad.bind_assoc]
      congr 1
      funext a
      exact ih a

/-- **Monad-Morphism Universal Property (Generic Effects Form):**
Monad morphisms `Free Sig → T` are in exact bijection with families of generic effects
`∀ σ : Sig.Op, GenEff T (Sig.Param σ) (Sig.Arity σ)`. -/
def free_monadHom_equiv_genEff (Sig : EffSig) (T : Type → Type) [PPMonad T] :
    PPMonadHom (Free Sig) T ≃ (∀ σ : Sig.Op, GenEff T (Sig.Param σ) (Sig.Arity σ)) where
  toFun := fun η σ p => η.toFun (Free.genEff σ p)
  invFun := Free.interpretGenEff
  left_inv := fun η => by
    apply PPMonadHom.ext
    intro X m
    induction m with
    | pure x =>
      exact (η.map_pure x).symm
    | op σ p k ih =>
      have htree : Free.op σ p k = PPMonad.bind (T := Free Sig) (Free.genEff σ p) k := rfl
      show PPMonad.bind (η.toFun (Free.genEff σ p))
        (fun a => (Free.interpretGenEff (fun σ p => η.toFun (Free.genEff σ p))).toFun (k a)) =
        η.toFun (Free.op σ p k)
      rw [htree, η.map_bind]
      congr 1
      funext a
      exact ih a
  right_inv := fun g => by
    funext σ p
    show PPMonad.bind (g σ p) PPMonad.pure = g σ p
    exact PPMonad.bind_pure (g σ p)

/-- **Monad-Morphism Universal Property (Algebraic Operations Form):**
Combining `free_monadHom_equiv_genEff` with Plotkin–Power Theorem 1
(`pp03_algOp_equiv_genEff`), monad morphisms `Free Sig → T` are in exact bijection with
families of algebraic operations `∀ σ : Sig.Op, AlgOp T (Sig.Param σ) (Sig.Arity σ)`. -/
def free_monadHom_equiv_algOp (Sig : EffSig) (T : Type → Type) [PPMonad T] :
    PPMonadHom (Free Sig) T ≃ (∀ σ : Sig.Op, AlgOp T (Sig.Param σ) (Sig.Arity σ)) where
  toFun := fun η σ => genEffToAlgOp ((free_monadHom_equiv_genEff Sig T) η σ)
  invFun := fun α => (free_monadHom_equiv_genEff Sig T).symm (fun σ => algOpToGenEff (α σ))
  left_inv := fun η => by
    dsimp only
    have h : (fun σ => algOpToGenEff (genEffToAlgOp ((free_monadHom_equiv_genEff Sig T) η σ))) =
        (free_monadHom_equiv_genEff Sig T) η := by
      funext σ
      exact algOpToGenEff_genEffToAlgOp _
    rw [h]
    exact (free_monadHom_equiv_genEff Sig T).left_inv η
  right_inv := fun α => by
    dsimp only
    funext σ
    rw [Equiv.apply_symm_apply]
    exact genEffToAlgOp_algOpToGenEff (α σ)

end PNP.PP03AlgebraicOpAndGenericEffectCore
