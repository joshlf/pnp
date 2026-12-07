/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Categorical Combinatory Logic Core (Curien 1986)

This module formalizes the syntax, typing judgments, equational theories (`CCL_β` and `CCL_βη`),
Cartesian Closed Category (`CCC`) semantics, and de Bruijn environment projections of Pierre-Louis
Curien's *Categorical Combinatory Logic* (`CCL`), introduced in *"Categorical combinators"*,
*Information and Control* **69**(1–3):188–254 (1986), `doi:10.1016/s0019-9958(86)80047-x`.

## Main Definitions & Theorems

1. **Simple Types & Contexts (`Ty`, `Ctx`, `ctxTy`, `Member`):**
   - Types consist of the terminal object `Ty.unit`, indexed base types `Ty.base k` (with
     `Ty.nat := Ty.base 0`), binary products `Ty.prod A B`, and exponentials `Ty.arr A B`.
   - Contexts `Ctx := List Ty` map to left-nested product types via `ctxTy [] = .unit` and
     `ctxTy (A :: Γ) = .prod (ctxTy Γ) A`, matching Curien's de Bruijn environment convention.
2. **Typed & Raw `CCL` Syntax (`CCL`, `RawCCL`, `CCLHasType`):**
   - Intrinsically typed categorical combinators `CCL A B` with `id`, `comp`, `term`, `fst`,
     `snd`, `pair`, `app`, `lam`, and `quote` (natural-number global constants).
   - Untyped syntax `RawCCL`, explicit typing judgment `CCLHasType`, and type-erasure soundness
     (`CCL.erase_typed`).
3. **Complete Curien Equational Theories (`CCLBetaEq` and `CCLEq`):**
   - Weak theory `CCLBetaEq` (`CCL_β`): `Ass`, `IdL`, `IdR`, `Fst`, `Snd`, `DPair`, `Beta`,
     `DA`, `TermComp`, `QuoteComp`, plus equivalence and congruence rules.
   - Strong extensional theory `CCLEq` (`CCL_βη`): all rules of `CCL_β` together with
     surjective pairing `SPair` (`⟨Fst, Snd⟩ = Id`), extensional abstraction `SA` (`Λ(App) = Id`),
     and terminal uniqueness `UnitEta` (`f = Term`).
   - Derived `Eta` law (`cclEq_eta`: `Λ(App ∘ ⟨f ∘ Fst, Snd⟩) = f`) from `DA` and `SA`, and
     embedding `cclBetaEq_to_cclEq : CCLBetaEq c d → CCLEq c d`.
4. **General `CCC` Semantics & Computable `Set`-Valued Semantics (`CCCModel`, `evalCCC`, `evalCCL`):**
   - Universe-polymorphic `CCCModel` packaging an arbitrary Cartesian Closed Category with
     indexed base objects and natural-number global constants.
   - Soundness of `CCL_βη` in every `CCCModel` (`cclEq_sound_ccc`) and in the computable
     `Set`-valued model `evalCCL` (`cclEq_sound`, `cclBetaEq_sound`), together with exact
     coincidence (`evalCCC_setCCC_eq_evalCCL`).
5. **De Bruijn Environment Projections (`proj`, `fstPow`, `envLookup`, `evalCCL_proj`):**
   - Concrete de Bruijn projections `proj v : CCL (ctxTy Γ) A` representing `Snd ∘ Fst^n`,
     iterated left-projection `fstPow`, and exact environment-lookup semantics (`evalCCL_proj`).

## References

- P.-L. Curien, *Categorical combinators*, Information and Control 69(1–3):188–254, 1986,
  `doi:10.1016/s0019-9958(86)80047-x`.
- P.-L. Curien, *Categorical Combinators, Sequential Algorithms and Functional Programming*,
  Pitman / Wiley, 1986.
- J. Lambek and P. J. Scott, *Introduction to Higher-Order Categorical Logic*, Cambridge
  University Press, 1986.
-/

namespace PNP.Curien86CatCombinatorCore

/-! ## 1. Simple Types, Contexts, and Typed De Bruijn Indices -/

/-- Simple types for Categorical Combinatory Logic (`CCL`) and Simply Typed λ-Calculus (`STLC`):
terminal type `unit`, indexed base types `base k`, binary products `prod`, and arrows `arr`. -/
inductive Ty : Type where
  | unit : Ty
  | base : Nat → Ty
  | prod : Ty → Ty → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Distinguished natural-number base type `Ty.nat := Ty.base 0`. -/
abbrev Ty.nat : Ty := .base 0

/-- Typing contexts represented as lists of types, head = de Bruijn index `0` (most recent binder). -/
abbrev Ctx : Type := List Ty

/-- Left-nested product type interpreting a typing context `Γ`:
`ctxTy [] = .unit` and `ctxTy (A :: Γ) = .prod (ctxTy Γ) A`. -/
def ctxTy : Ctx → Ty
  | [] => .unit
  | A :: Γ => .prod (ctxTy Γ) A

/-- Typed de Bruijn index witnessing that type `A` occurs in context `Γ`. -/
inductive Member : Ty → Ctx → Type where
  | zero {A : Ty} {Γ : Ctx} : Member A (A :: Γ)
  | succ {A B : Ty} {Γ : Ctx} : Member A Γ → Member A (B :: Γ)
  deriving DecidableEq, Repr

/-- Underlying natural-number de Bruijn index of a typed variable `Member A Γ`. -/
def Member.toNat {A : Ty} {Γ : Ctx} : Member A Γ → Nat
  | .zero => 0
  | .succ v => v.toNat + 1

/-! ## 2. Typed and Raw Categorical Combinatory Logic Syntax -/

/-- Intrinsically typed Categorical Combinatory Logic (`CCL`) morphism from domain `A` to
codomain `B`, following Curien (1986). -/
inductive CCL : Ty → Ty → Type where
  | id {A : Ty} : CCL A A
  | comp {A B C : Ty} : CCL B C → CCL A B → CCL A C
  | term {A : Ty} : CCL A .unit
  | fst {A B : Ty} : CCL (.prod A B) A
  | snd {A B : Ty} : CCL (.prod A B) B
  | pair {A B C : Ty} : CCL A B → CCL A C → CCL A (.prod B C)
  | app {A B : Ty} : CCL (.prod (.arr A B) A) B
  | lam {A B C : Ty} : CCL (.prod A B) C → CCL A (.arr B C)
  | quote {A : Ty} : Nat → CCL A .nat
  deriving DecidableEq, Repr

/-- Raw (untyped) `CCL` combinator syntax for explicit typing judgments and erasure. -/
inductive RawCCL : Type where
  | id : RawCCL
  | comp : RawCCL → RawCCL → RawCCL
  | term : RawCCL
  | fst : RawCCL
  | snd : RawCCL
  | pair : RawCCL → RawCCL → RawCCL
  | app : RawCCL
  | lam : RawCCL → RawCCL
  | quote : Nat → RawCCL
  deriving DecidableEq, Repr

/-- Explicit `CCL` typing judgment `CCLHasType r A B` (`⊢ r : A → B`). -/
inductive CCLHasType : RawCCL → Ty → Ty → Prop where
  | id (A : Ty) : CCLHasType .id A A
  | comp {A B C : Ty} {g f : RawCCL} :
      CCLHasType g B C → CCLHasType f A B → CCLHasType (.comp g f) A C
  | term (A : Ty) : CCLHasType .term A .unit
  | fst (A B : Ty) : CCLHasType .fst (.prod A B) A
  | snd (A B : Ty) : CCLHasType .snd (.prod A B) B
  | pair {A B C : Ty} {f g : RawCCL} :
      CCLHasType f A B → CCLHasType g A C → CCLHasType (.pair f g) A (.prod B C)
  | app (A B : Ty) : CCLHasType .app (.prod (.arr A B) A) B
  | lam {A B C : Ty} {f : RawCCL} :
      CCLHasType f (.prod A B) C → CCLHasType (.lam f) A (.arr B C)
  | quote (A : Ty) (n : Nat) : CCLHasType (.quote n) A .nat

/-- Erase type indices from an intrinsically typed combinator `CCL A B`. -/
def CCL.erase {A B : Ty} : CCL A B → RawCCL
  | .id => .id
  | .comp g f => .comp g.erase f.erase
  | .term => .term
  | .fst => .fst
  | .snd => .snd
  | .pair f g => .pair f.erase g.erase
  | .app => .app
  | .lam f => .lam f.erase
  | .quote n => .quote n

/-- Every intrinsically typed combinator erases to a well-typed raw combinator of the same type. -/
theorem CCL.erase_typed : ∀ {A B : Ty} (c : CCL A B), CCLHasType c.erase A B
  | A, _, .id => .id A
  | _, _, .comp g f => .comp g.erase_typed f.erase_typed
  | A, _, .term => .term A
  | _, _, .fst => .fst _ _
  | _, _, .snd => .snd _ _
  | _, _, .pair f g => .pair f.erase_typed g.erase_typed
  | _, _, .app => .app _ _
  | _, _, .lam f => .lam f.erase_typed
  | A, _, .quote n => .quote A n

/-! ## 3. Curien's `CCL_β` (Weak) and `CCL_βη` (Strong) Equational Theories -/

/-- Curien's weak Categorical Combinatory Logic equational theory `CCL_β` (without surjective
pairing `SPair`, extensional abstraction `SA`, or terminal uniqueness `UnitEta`). -/
inductive CCLBetaEq : {A B : Ty} → CCL A B → CCL A B → Prop where
  | refl {A B : Ty} (f : CCL A B) : CCLBetaEq f f
  | symm {A B : Ty} {f g : CCL A B} : CCLBetaEq f g → CCLBetaEq g f
  | trans {A B : Ty} {f g h : CCL A B} : CCLBetaEq f g → CCLBetaEq g h → CCLBetaEq f h
  | compCong {A B C : Ty} {g1 g2 : CCL B C} {f1 f2 : CCL A B} :
      CCLBetaEq g1 g2 → CCLBetaEq f1 f2 → CCLBetaEq (.comp g1 f1) (.comp g2 f2)
  | pairCong {A B C : Ty} {f1 f2 : CCL A B} {g1 g2 : CCL A C} :
      CCLBetaEq f1 f2 → CCLBetaEq g1 g2 → CCLBetaEq (.pair f1 g1) (.pair f2 g2)
  | lamCong {A B C : Ty} {f1 f2 : CCL (.prod A B) C} :
      CCLBetaEq f1 f2 → CCLBetaEq (.lam f1) (.lam f2)
  | ass {A B C D : Ty} (h : CCL C D) (g : CCL B C) (f : CCL A B) :
      CCLBetaEq (.comp (.comp h g) f) (.comp h (.comp g f))
  | idL {A B : Ty} (f : CCL A B) :
      CCLBetaEq (.comp .id f) f
  | idR {A B : Ty} (f : CCL A B) :
      CCLBetaEq (.comp f .id) f
  | fstPair {A B C : Ty} (f : CCL A B) (g : CCL A C) :
      CCLBetaEq (.comp .fst (.pair f g)) f
  | sndPair {A B C : Ty} (f : CCL A B) (g : CCL A C) :
      CCLBetaEq (.comp .snd (.pair f g)) g
  | dpair {A B C D : Ty} (f : CCL B C) (g : CCL B D) (h : CCL A B) :
      CCLBetaEq (.comp (.pair f g) h) (.pair (.comp f h) (.comp g h))
  | beta {A B C : Ty} (f : CCL (.prod A B) C) (g : CCL A B) :
      CCLBetaEq (.comp .app (.pair (.lam f) g)) (.comp f (.pair .id g))
  | da {A B C D : Ty} (f : CCL (.prod B C) D) (g : CCL A B) :
      CCLBetaEq (.comp (.lam f) g) (.lam (.comp f (.pair (.comp g .fst) .snd)))
  | termComp {A B : Ty} (f : CCL A B) :
      CCLBetaEq (.comp .term f) .term
  | quoteComp {A B : Ty} (n : Nat) (f : CCL A B) :
      CCLBetaEq (.comp (.quote n) f) (.quote n)

/-- Curien's strong extensional Categorical Combinatory Logic equational theory `CCL_βη`,
extending `CCL_β` with surjective pairing (`spair`), extensional abstraction (`sa`), and
terminal uniqueness (`unitEta`). -/
inductive CCLEq : {A B : Ty} → CCL A B → CCL A B → Prop where
  | refl {A B : Ty} (f : CCL A B) : CCLEq f f
  | symm {A B : Ty} {f g : CCL A B} : CCLEq f g → CCLEq g f
  | trans {A B : Ty} {f g h : CCL A B} : CCLEq f g → CCLEq g h → CCLEq f h
  | compCong {A B C : Ty} {g1 g2 : CCL B C} {f1 f2 : CCL A B} :
      CCLEq g1 g2 → CCLEq f1 f2 → CCLEq (.comp g1 f1) (.comp g2 f2)
  | pairCong {A B C : Ty} {f1 f2 : CCL A B} {g1 g2 : CCL A C} :
      CCLEq f1 f2 → CCLEq g1 g2 → CCLEq (.pair f1 g1) (.pair f2 g2)
  | lamCong {A B C : Ty} {f1 f2 : CCL (.prod A B) C} :
      CCLEq f1 f2 → CCLEq (.lam f1) (.lam f2)
  | ass {A B C D : Ty} (h : CCL C D) (g : CCL B C) (f : CCL A B) :
      CCLEq (.comp (.comp h g) f) (.comp h (.comp g f))
  | idL {A B : Ty} (f : CCL A B) :
      CCLEq (.comp .id f) f
  | idR {A B : Ty} (f : CCL A B) :
      CCLEq (.comp f .id) f
  | fstPair {A B C : Ty} (f : CCL A B) (g : CCL A C) :
      CCLEq (.comp .fst (.pair f g)) f
  | sndPair {A B C : Ty} (f : CCL A B) (g : CCL A C) :
      CCLEq (.comp .snd (.pair f g)) g
  | dpair {A B C D : Ty} (f : CCL B C) (g : CCL B D) (h : CCL A B) :
      CCLEq (.comp (.pair f g) h) (.pair (.comp f h) (.comp g h))
  | spair {A B : Ty} :
      CCLEq (.pair (.fst : CCL (.prod A B) A) .snd) .id
  | beta {A B C : Ty} (f : CCL (.prod A B) C) (g : CCL A B) :
      CCLEq (.comp .app (.pair (.lam f) g)) (.comp f (.pair .id g))
  | da {A B C D : Ty} (f : CCL (.prod B C) D) (g : CCL A B) :
      CCLEq (.comp (.lam f) g) (.lam (.comp f (.pair (.comp g .fst) .snd)))
  | sa {A B : Ty} :
      CCLEq (.lam (.app : CCL (.prod (.arr A B) A) B)) .id
  | unitEta {A : Ty} (f : CCL A .unit) :
      CCLEq f .term
  | quoteComp {A B : Ty} (n : Nat) (f : CCL A B) :
      CCLEq (.comp (.quote n) f) (.quote n)

/-- Every equation provable in weak `CCL_β` is provable in strong `CCL_βη`. -/
theorem cclBetaEq_to_cclEq {A B : Ty} {f g : CCL A B} (h : CCLBetaEq f g) : CCLEq f g := by
  induction h with
  | refl f => exact .refl f
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | compCong _ _ ih1 ih2 => exact .compCong ih1 ih2
  | pairCong _ _ ih1 ih2 => exact .pairCong ih1 ih2
  | lamCong _ ih => exact .lamCong ih
  | ass h g f => exact .ass h g f
  | idL f => exact .idL f
  | idR f => exact .idR f
  | fstPair f g => exact .fstPair f g
  | sndPair f g => exact .sndPair f g
  | dpair f g h => exact .dpair f g h
  | beta f g => exact .beta f g
  | da f g => exact .da f g
  | termComp f => exact .unitEta (.comp .term f)
  | quoteComp n f => exact .quoteComp n f

/-- Derived `η`-law in `CCL_βη`: `Λ(App ∘ ⟨f ∘ Fst, Snd⟩) = f` follows from `DA`, `SA`, and `IdL`. -/
theorem cclEq_eta {A B C : Ty} (f : CCL A (.arr B C)) :
    CCLEq (.lam (.comp .app (.pair (.comp f .fst) .snd))) f :=
  .trans (.symm (.da .app f)) (.trans (.compCong .sa (.refl f)) (.idL f))

/-- Derived surjective pairing for arbitrary morphisms `h : A → B × C`: `⟨Fst ∘ h, Snd ∘ h⟩ = h`. -/
theorem cclEq_pair_eta {A B C : Ty} (h : CCL A (.prod B C)) :
    CCLEq (.pair (.comp .fst h) (.comp .snd h)) h :=
  .trans (.symm (.dpair .fst .snd h)) (.trans (.compCong .spair (.refl h)) (.idL h))

/-- Derived arrow-uniqueness (`η`-uniqueness): if `App ∘ ⟨g ∘ Fst, Snd⟩ = f`, then `g = Λ(f)`. -/
theorem cclEq_lam_unique {A B C : Ty} {f : CCL (.prod A B) C} {g : CCL A (.arr B C)}
    (h : CCLEq (.comp .app (.pair (.comp g .fst) .snd)) f) :
    CCLEq g (.lam f) :=
  .trans (.symm (cclEq_eta g)) (.lamCong h)

/-- Derived `App ∘ ⟨Λ(f) ∘ Fst, Snd⟩ = f` (the β-counit identity in `CCL_βη`). -/
theorem cclEq_beta_counit {A B C : Ty} (f : CCL (.prod A B) C) :
    CCLEq (.comp .app (.pair (.comp (.lam f) .fst) .snd)) f := by
  refine .trans (.compCong (.refl .app) (.pairCong (.da f (.fst (B := B))) (.refl .snd))) ?_
  refine .trans (.beta _ .snd) ?_
  refine .trans (.ass f _ _) ?_
  refine .trans (.compCong (.refl f) ?_) (.idR f)
  refine .trans (.dpair _ _ _) ?_
  refine .trans (.pairCong ?_ (.sndPair .id .snd)) .spair
  exact .trans (.ass .fst .fst (.pair .id .snd))
    (.trans (.compCong (.refl .fst) (.fstPair .id .snd)) (.idR .fst))

/-! ## 4. General Cartesian Closed Category (`CCC`) Semantics & `Set`-Valued Model -/

universe u v

/-- A general Cartesian Closed Category (`CCC`) model equipped with indexed base objects and
global natural-number constants (`quoteHom`). -/
structure CCCModel where
  -- Objects of the category.
  Obj : Type u
  -- Morphisms between objects.
  Hom : Obj → Obj → Type v
  -- Identity morphism.
  id : ∀ A, Hom A A
  -- Morphism composition.
  comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C
  -- Associativity of composition.
  ass : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  -- Left identity law.
  idL : ∀ {A B} (f : Hom A B), comp (id B) f = f
  -- Right identity law.
  idR : ∀ {A B} (f : Hom A B), comp f (id A) = f
  -- Terminal object `1`.
  terminal : Obj
  -- Unique morphism into `terminal`.
  bang : ∀ A, Hom A terminal
  -- Uniqueness of morphisms into `terminal`.
  bang_unique : ∀ {A} (f : Hom A terminal), f = bang A
  -- Binary categorical product.
  prod : Obj → Obj → Obj
  -- First product projection.
  fst : ∀ {A B}, Hom (prod A B) A
  -- Second product projection.
  snd : ∀ {A B}, Hom (prod A B) B
  -- Universal pairing morphism.
  pair : ∀ {A B C}, Hom A B → Hom A C → Hom A (prod B C)
  -- First projection beta law.
  fst_pair : ∀ {A B C} (f : Hom A B) (g : Hom A C), comp fst (pair f g) = f
  -- Second projection beta law.
  snd_pair : ∀ {A B C} (f : Hom A B) (g : Hom A C), comp snd (pair f g) = g
  -- Uniqueness of pairing morphisms (universal property of products).
  pair_unique : ∀ {A B C} {f : Hom A B} {g : Hom A C} (h : Hom A (prod B C)),
    comp fst h = f → comp snd h = g → h = pair f g
  -- Exponential (internal hom) object `B^A`.
  exp : Obj → Obj → Obj
  -- Evaluation morphism `ev : B^A × A → B`.
  ev : ∀ {A B}, Hom (prod (exp A B) A) B
  -- Currying (exponential transpose).
  curry : ∀ {A B C}, Hom (prod A B) C → Hom A (exp B C)
  -- Evaluation-curry beta law.
  ev_curry : ∀ {A B C} (f : Hom (prod A B) C),
    comp ev (pair (comp (curry f) fst) snd) = f
  -- Uniqueness of currying (universal property of exponentials).
  curry_unique : ∀ {A B C} {f : Hom (prod A B) C} (g : Hom A (exp B C)),
    comp ev (pair (comp g fst) snd) = f → g = curry f
  -- Interpretation of indexed base types `Ty.base k`.
  baseObj : Nat → Obj
  -- Global natural-number constant morphism `A → baseObj 0`.
  quoteHom : ∀ A, Nat → Hom A (baseObj 0)
  -- Naturality of global constants under precomposition.
  quoteHom_comp : ∀ {A B} (n : Nat) (f : Hom A B), comp (quoteHom B n) f = quoteHom A n

namespace CCCModel

/-- Distributivity of composition over pairing (`DPair`) in any `CCCModel`. -/
theorem dpair_eq (M : CCCModel.{u, v}) {A B C D : M.Obj}
    (f : M.Hom B C) (g : M.Hom B D) (h : M.Hom A B) :
    M.comp (M.pair f g) h = M.pair (M.comp f h) (M.comp g h) := by
  apply M.pair_unique
  · rw [← M.ass, M.fst_pair]
  · rw [← M.ass, M.snd_pair]

/-- Surjective pairing (`SPair`) in any `CCCModel`. -/
theorem spair_eq (M : CCCModel.{u, v}) {A B : M.Obj} :
    M.pair (M.fst (A := A) (B := B)) M.snd = M.id (M.prod A B) :=
  (M.pair_unique (M.id (M.prod A B)) (M.idR M.fst) (M.idR M.snd)).symm

/-- `Beta` law `ev ∘ ⟨curry f, g⟩ = f ∘ ⟨id, g⟩` in any `CCCModel`. -/
theorem beta_eq (M : CCCModel.{u, v}) {A B C : M.Obj}
    (f : M.Hom (M.prod A B) C) (g : M.Hom A B) :
    M.comp M.ev (M.pair (M.curry f) g) = M.comp f (M.pair (M.id A) g) := by
  have h1 : M.pair (M.curry f) g =
      M.comp (M.pair (M.comp (M.curry f) M.fst) M.snd) (M.pair (M.id A) g) := by
    rw [M.dpair_eq, M.ass, M.fst_pair, M.idR, M.snd_pair]
  rw [h1, ← M.ass, M.ev_curry]

/-- Distributivity of currying (`DA`) in any `CCCModel`. -/
theorem da_eq (M : CCCModel.{u, v}) {A B C D : M.Obj}
    (f : M.Hom (M.prod B C) D) (g : M.Hom A B) :
    M.comp (M.curry f) g = M.curry (M.comp f (M.pair (M.comp g M.fst) M.snd)) := by
  apply M.curry_unique
  have h1 : M.pair (M.comp (M.comp (M.curry f) g) (M.fst (B := C))) M.snd =
      M.comp (M.pair (M.comp (M.curry f) (M.fst (B := C))) M.snd)
        (M.pair (M.comp g (M.fst (B := C))) M.snd) := by
    rw [M.dpair_eq, M.ass (M.curry f) M.fst, M.fst_pair, M.snd_pair, M.ass]
  rw [h1, ← M.ass, M.ev_curry]

/-- Surjective abstraction (`SA`: `curry ev = id`) in any `CCCModel`. -/
theorem sa_eq (M : CCCModel.{u, v}) {A B : M.Obj} :
    M.curry (M.ev (A := A) (B := B)) = M.id (M.exp A B) := by
  symm
  apply M.curry_unique
  rw [M.idL, M.spair_eq, M.idR]

end CCCModel

/-- Interpret simple types `Ty` as objects in an arbitrary `CCCModel`. -/
def evalTyCCC (M : CCCModel.{u, v}) : Ty → M.Obj
  | .unit => M.terminal
  | .base k => M.baseObj k
  | .prod A B => M.prod (evalTyCCC M A) (evalTyCCC M B)
  | .arr A B => M.exp (evalTyCCC M A) (evalTyCCC M B)

/-- Interpret typed `CCL` combinators as morphisms in an arbitrary `CCCModel`. -/
def evalCCC (M : CCCModel.{u, v}) : {A B : Ty} → CCL A B → M.Hom (evalTyCCC M A) (evalTyCCC M B)
  | _, _, .id => M.id _
  | _, _, .comp g f => M.comp (evalCCC M g) (evalCCC M f)
  | _, _, .term => M.bang _
  | _, _, .fst => M.fst
  | _, _, .snd => M.snd
  | _, _, .pair f g => M.pair (evalCCC M f) (evalCCC M g)
  | _, _, .app => M.ev
  | _, _, .lam f => M.curry (evalCCC M f)
  | _, _, .quote n => M.quoteHom _ n

/-- **General `CCC` Soundness of `CCL_βη`:** Every `CCL_βη` equation holds identically in
every Cartesian Closed Category `M`. -/
theorem cclEq_sound_ccc (M : CCCModel.{u, v}) {A B : Ty} {f g : CCL A B}
    (h : CCLEq f g) : evalCCC M f = evalCCC M g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | compCong _ _ ih1 ih2 => rw [evalCCC, evalCCC, ih1, ih2]
  | pairCong _ _ ih1 ih2 => rw [evalCCC, evalCCC, ih1, ih2]
  | lamCong _ ih => rw [evalCCC, evalCCC, ih]
  | ass _ _ _ => exact M.ass _ _ _
  | idL _ => exact M.idL _
  | idR _ => exact M.idR _
  | fstPair _ _ => exact M.fst_pair _ _
  | sndPair _ _ => exact M.snd_pair _ _
  | dpair _ _ _ => exact M.dpair_eq _ _ _
  | spair => exact M.spair_eq
  | beta _ _ => exact M.beta_eq _ _
  | da _ _ => exact M.da_eq _ _
  | sa => exact M.sa_eq
  | unitEta _ => exact M.bang_unique _
  | quoteComp _ _ => exact M.quoteHom_comp _ _

/-- The standard `Set`-valued Cartesian Closed Category (`Type` with functions, `Unit`, products,
and `Nat` base objects). -/
def setCCC : CCCModel.{1, 0} where
  Obj := Type
  Hom A B := A → B
  id _ x := x
  comp g f x := g (f x)
  ass _ _ _ := rfl
  idL _ := rfl
  idR _ := rfl
  terminal := Unit
  bang _ _ := ()
  bang_unique _ := funext fun _ => rfl
  prod A B := A × B
  fst p := p.1
  snd p := p.2
  pair f g x := (f x, g x)
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_unique _ hf hg := funext fun x => Prod.ext (congrFun hf x) (congrFun hg x)
  exp A B := A → B
  ev p := p.1 p.2
  curry f a b := f (a, b)
  ev_curry _ := rfl
  curry_unique _ h := funext fun a => funext fun b => congrFun h (a, b)
  baseObj _ := Nat
  quoteHom _ n _ := n
  quoteHom_comp _ _ := rfl

/-- Direct computable `Set`-valued type denotation `tyDenote : Ty → Type`. -/
def tyDenote : Ty → Type
  | .unit => Unit
  | .base _ => Nat
  | .prod A B => tyDenote A × tyDenote B
  | .arr A B => tyDenote A → tyDenote B

/-- Direct computable `Set`-valued interpretation `evalCCL` of typed `CCL` combinators. -/
def evalCCL : {A B : Ty} → CCL A B → tyDenote A → tyDenote B
  | _, _, .id => fun x => x
  | _, _, .comp g f => fun x => evalCCL g (evalCCL f x)
  | _, _, .term => fun _ => ()
  | _, _, .fst => fun p => p.1
  | _, _, .snd => fun p => p.2
  | _, _, .pair f g => fun x => (evalCCL f x, evalCCL g x)
  | _, _, .app => fun p => p.1 p.2
  | _, _, .lam f => fun a b => evalCCL f (a, b)
  | _, _, .quote n => fun _ => n

/-- `evalTyCCC setCCC` agrees with `tyDenote` on every simple type. -/
theorem evalTyCCC_setCCC_eq_tyDenote (A : Ty) : evalTyCCC setCCC A = tyDenote A := by
  induction A with
  | unit => rfl
  | base _ => rfl
  | prod A B ihA ihB =>
      show (evalTyCCC setCCC A × evalTyCCC setCCC B) = (tyDenote A × tyDenote B)
      rw [ihA, ihB]
  | arr A B ihA ihB =>
      show (evalTyCCC setCCC A → evalTyCCC setCCC B) = (tyDenote A → tyDenote B)
      rw [ihA, ihB]

/-- `Set`-valued soundness of `CCL_βη`: equal combinators denote equal functions. -/
theorem cclEq_sound {A B : Ty} {f g : CCL A B} (h : CCLEq f g) :
    evalCCL f = evalCCL g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | compCong _ _ ih1 ih2 => rw [evalCCL, evalCCL, ih1, ih2]
  | pairCong _ _ ih1 ih2 => rw [evalCCL, evalCCL, ih1, ih2]
  | lamCong _ ih => rw [evalCCL, evalCCL, ih]
  | ass _ _ _ => rfl
  | idL _ => rfl
  | idR _ => rfl
  | fstPair _ _ => rfl
  | sndPair _ _ => rfl
  | dpair _ _ _ => rfl
  | spair => rfl
  | beta _ _ => rfl
  | da _ _ => rfl
  | sa => rfl
  | unitEta _ => funext _; rfl
  | quoteComp _ _ => rfl

/-- `Set`-valued soundness of weak `CCL_β`. -/
theorem cclBetaEq_sound {A B : Ty} {f g : CCL A B} (h : CCLBetaEq f g) :
    evalCCL f = evalCCL g :=
  cclEq_sound (cclBetaEq_to_cclEq h)

/-! ## 5. De Bruijn Environment Projections (`proj`, `fstPow`, `envLookup`) -/

/-- De Bruijn environment projection `proj v : CCL (ctxTy Γ) A` representing Curien's
`Snd ∘ Fst^n` variable combinator. -/
def proj : {Γ : Ctx} → {A : Ty} → Member A Γ → CCL (ctxTy Γ) A
  | _, _, .zero => .snd
  | _, _, .succ v => .comp (proj v) .fst

/-- Iterated `fst` combinator dropping a prefix `Δ` from context `Δ ++ Γ` (`Fst^{|Δ|}`). -/
def fstPow : (Δ : Ctx) → (Γ : Ctx) → CCL (ctxTy (Δ ++ Γ)) (ctxTy Γ)
  | [], _ => .id
  | _ :: Δ, Γ => .comp (fstPow Δ Γ) .fst

/-- Semantic lookup of a typed de Bruijn variable `Member A Γ` in a `Set`-valued environment
`tyDenote (ctxTy Γ)`. -/
def envLookup : {Γ : Ctx} → {A : Ty} → Member A Γ → tyDenote (ctxTy Γ) → tyDenote A
  | _, _, .zero, (_, a) => a
  | _, _, .succ v, (ρ, _) => envLookup v ρ

/-- Evaluating the de Bruijn projection combinator `proj v` computes exact environment lookup. -/
theorem evalCCL_proj : ∀ {Γ : Ctx} {A : Ty} (v : Member A Γ) (ρ : tyDenote (ctxTy Γ)),
    evalCCL (proj v) ρ = envLookup v ρ
  | _, _, .zero, (_, _) => rfl
  | _, _, .succ v, (ρ, _) => evalCCL_proj v ρ

/-- `proj` at index `0` is definitionally `.snd`. -/
theorem proj_zero (A : Ty) (Γ : Ctx) :
    proj (.zero : Member A (A :: Γ)) = .snd := rfl

/-- `proj` at `succ v` is definitionally `proj v ∘ Fst`. -/
theorem proj_succ {A B : Ty} {Γ : Ctx} (v : Member A Γ) :
    proj (.succ v : Member A (B :: Γ)) = .comp (proj v) .fst := rfl

/-- Composing `proj v` with a context-extension pair `⟨σ, a⟩` selects `a` at index `0` and
composes with `σ` at `succ v` in `CCL_β`. -/
theorem proj_zero_pair {Γ : Ctx} {A B : Ty} (σ : CCL B (ctxTy Γ)) (a : CCL B A) :
    CCLBetaEq (.comp (proj (.zero : Member A (A :: Γ))) (.pair σ a)) a :=
  .sndPair σ a

/-- Composing `proj (.succ v)` with `⟨σ, a⟩` reduces in `CCL_β` to `proj v ∘ σ`. -/
theorem proj_succ_pair {Γ : Ctx} {A B C : Ty} (v : Member A Γ)
    (σ : CCL C (ctxTy Γ)) (a : CCL C B) :
    CCLBetaEq (.comp (proj (.succ v : Member A (B :: Γ))) (.pair σ a)) (.comp (proj v) σ) :=
  .trans (.ass (proj v) .fst (.pair σ a)) (.compCong (.refl (proj v)) (.fstPair σ a))

/-- `fstPow Δ Γ` drops the first `|Δ|` bindings in `Set`-valued semantics. -/
theorem evalCCL_fstPow_cons (A : Ty) (Δ Γ : Ctx) (ρ : tyDenote (ctxTy (Δ ++ Γ))) (a : tyDenote A) :
    evalCCL (fstPow (A :: Δ) Γ) (ρ, a) = evalCCL (fstPow Δ Γ) ρ := rfl

/-- `proj` factors through `fstPow` when weakening by a prefix `Δ`:
lifting a variable `v : Member A Γ` past `Δ` equals `proj v ∘ fstPow Δ Γ` in `CCL_β`. -/
def Member.weakenPrefix {A : Ty} {Γ : Ctx} : (Δ : Ctx) → Member A Γ → Member A (Δ ++ Γ)
  | [], v => v
  | _ :: Δ, v => .succ (Member.weakenPrefix Δ v)

/-- `CCL_β` identity relating prefix-weakened variable projections to `fstPow`. -/
theorem proj_weakenPrefix {Γ : Ctx} {A : Ty} (Δ : Ctx) (v : Member A Γ) :
    CCLBetaEq (proj (Member.weakenPrefix Δ v)) (.comp (proj v) (fstPow Δ Γ)) := by
  induction Δ with
  | nil => exact .symm (.idR (proj v))
  | cons _ Δ ih =>
      exact .trans (.compCong ih (.refl .fst)) (.ass (proj v) (fstPow Δ Γ) .fst)

end PNP.Curien86CatCombinatorCore
