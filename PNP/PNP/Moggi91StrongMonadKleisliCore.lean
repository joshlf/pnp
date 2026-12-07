/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Strong Monads, Kleisli Triples, Commutativity, and Monad Transformers (Moggi 1991)

This module formalizes the categorical and algebraic foundations of Eugenio Moggi's landmark paper
*"Notions of computation and monads"* (*Information and Computation* **93**(1):55–92, July 1991,
`doi:10.1016/0890-5401(91)90052-4`), providing a self-contained Lean 4 mechanization of:

1. **Kleisli Triples (`KleisliTriple`, Moggi Definition 1.2):**
   `(T, η, (-)^*)` satisfying the three extension laws (`η^* = id`, `f^* ∘ η = f`,
   `g^* ∘ f^* = (g^* ∘ f)^*`), with derived `bind`, `map`, `join`, and bidirectional bridges to
   Lean 4's core `Monad` and `LawfulMonad`.
2. **Concrete Monads and Strong Monads (`TypeMonad`, `StrongMonad`, Moggi Definition 3.2):**
   Endofunctors `(T, map, η, μ)` equipped with tensorial strength `t_{A,B} : A × T B → T (A × B)`
   satisfying naturality and Moggi's four strength coherence laws (projection/unit-object,
   associativity, monad-unit compatibility, and monad-multiplication compatibility).
   - **Flagship Theorem 1a (`monadToKleisli_kleisliToMonad`, `kleisliToMonad_monadToKleisli`,
     `strongMonad_strength_unique`, `kleisliToStrong_strongToKleisli`):** Constructive round-trip
     equivalences between `KleisliTriple`, `TypeMonad`, and `StrongMonad` in `Type`, together with
     uniqueness of tensorial strength on `Type` (Moggi Proposition 3.4).
3. **Kleisli Category and Canonical Adjunction (`KleisliCat`, `KleisliAdjunction`):**
   Verified Kleisli category `(Type, A → T B, η, >=>)` and canonical adjunction `F_T ⊣ U_T`
   satisfying functoriality, natural hom-set bijection, both triangle identities, and exact
   recovery of the induced monad `U_T ∘ F_T`.
4. **Costrength, Double Strengths (`dstL`, `dstR`), and Commutative Monads (`IsCommutative`):**
   Kock/Moggi double strengths `dstL` and `dstR`, exact bind characterizations (`dstL_eq_bind`,
   `dstR_eq_bind`), and the equivalence between `dstL = dstR` and unrestricted `bind`-commutativity
   (`isCommutative_iff_bind_comm`).
5. **Monad Morphisms and Monad Transformers (`MonadMorphism`, `MonadTransformer`):**
   Structure-preserving morphisms preserving `η`, `bind`, `map`, `μ`, `strength`, `dstL`, and
   `dstR`, category of strong monads, preservation of commutativity along surjective morphisms,
   and composable monad transformers with lawful `lift`.

## Prior-Art Credit

Lean 4's standard library provides `Monad` and `LawfulMonad`, Mathlib provides general category
theory (`CategoryTheory.Monad`, Kleisli categories, and adjunctions), and prior formalizations in
Coq, Agda, and Isabelle/HOL have mechanized aspects of Moggi's computational `λ_c`-calculus and
monadic metalanguage. This module series builds a self-contained, theorem-complete Lean 4
mechanization uniting Moggi's 1991 Kleisli-triple / strong-monad equivalence, monadic metalanguage
soundness and quotient term-model completeness, all six canonical computational monads and
transformers, and sharp commutative-vs.-noncommutative and CBV-vs.-CBN separations.
-/

namespace PNP.Moggi91

/-! ## Section 1: Concrete Kleisli Triples (Moggi 1991, Definition 1.2) -/

/-- A concrete Kleisli triple `(T, η, (-)^*)` on `Type` (Moggi 1991, Definition 1.2).

- `T A` is the type of computations returning values of type `A`.
- `eta a` embeds a pure value `a : A` into `T A`.
- `ext f` extends a Kleisli map `f : A → T B` to a map `T A → T B`. -/
structure KleisliTriple where
  -- Type constructor mapping value types to computation types.
  T : Type → Type
  -- Unit embedding pure values into computations (`η_A : A → T A`).
  eta : {A : Type} → A → T A
  -- Kleisli extension (`f^* : T A → T B` for `f : A → T B`).
  ext : {A B : Type} → (A → T B) → T A → T B
  -- Right identity / unit extension law: `η_A^* = id_{T A}`.
  ext_eta : ∀ {A : Type} (m : T A), ext eta m = m
  -- Left identity law: `f^* ∘ η_A = f`.
  ext_comp_eta : ∀ {A B : Type} (f : A → T B) (a : A), ext f (eta a) = f a
  -- Associativity / extension composition law: `g^* ∘ f^* = (g^* ∘ f)^*`.
  ext_comp : ∀ {A B C : Type} (f : A → T B) (g : B → T C) (m : T A),
    ext g (ext f m) = ext (fun a => ext g (f a)) m

namespace KleisliTriple

/-- Monadic bind `m >>= f` defined as flipped Kleisli extension `K.ext f m`. -/
def bind (K : KleisliTriple) {A B : Type} (m : K.T A) (f : A → K.T B) : K.T B :=
  K.ext f m

/-- Functorial action `T f : T A → T B` induced by a Kleisli triple: `(η_B ∘ f)^*`. -/
def map (K : KleisliTriple) {A B : Type} (f : A → B) (m : K.T A) : K.T B :=
  K.ext (fun a => K.eta (f a)) m

/-- Monad multiplication `μ_A : T (T A) → T A` induced by a Kleisli triple: `(id_{T A})^*`. -/
def join (K : KleisliTriple) {A : Type} (mm : K.T (K.T A)) : K.T A :=
  K.ext id mm

/-- Left unit law for `KleisliTriple.bind`. -/
theorem bind_eta (K : KleisliTriple) {A B : Type} (a : A) (f : A → K.T B) :
    K.bind (K.eta a) f = f a :=
  K.ext_comp_eta f a

/-- Right unit law for `KleisliTriple.bind`. -/
theorem eta_bind (K : KleisliTriple) {A : Type} (m : K.T A) :
    K.bind m K.eta = m :=
  K.ext_eta m

/-- Associativity law for `KleisliTriple.bind`. -/
theorem bind_assoc (K : KleisliTriple) {A B C : Type}
    (m : K.T A) (f : A → K.T B) (g : B → K.T C) :
    K.bind (K.bind m f) g = K.bind m (fun a => K.bind (f a) g) :=
  K.ext_comp f g m

/-- Functor identity law for `KleisliTriple.map`. -/
theorem map_id (K : KleisliTriple) {A : Type} (m : K.T A) :
    K.map id m = m :=
  K.ext_eta m

/-- Functor composition law for `KleisliTriple.map`. -/
theorem map_comp (K : KleisliTriple) {A B C : Type}
    (g : B → C) (f : A → B) (m : K.T A) :
    K.map (g ∘ f) m = K.map g (K.map f m) := by
  unfold map
  rw [K.ext_comp]
  have h : (fun a => K.ext (fun b => K.eta (g b)) (K.eta (f a))) = (fun a => K.eta (g (f a))) := by
    funext a
    exact K.ext_comp_eta (fun b => K.eta (g b)) (f a)
  rw [h]
  rfl

/-- Naturality of `η` with respect to `KleisliTriple.map`. -/
theorem eta_nat (K : KleisliTriple) {A B : Type} (f : A → B) (a : A) :
    K.map f (K.eta a) = K.eta (f a) :=
  K.ext_comp_eta (fun x => K.eta (f x)) a

/-- Naturality of `μ = join` with respect to `KleisliTriple.map`. -/
theorem join_nat (K : KleisliTriple) {A B : Type} (f : A → B) (mm : K.T (K.T A)) :
    K.map f (K.join mm) = K.join (K.map (K.map f) mm) := by
  unfold join map
  rw [K.ext_comp, K.ext_comp]
  have h1 : (fun m => K.ext (fun a => K.eta (f a)) (id m)) =
      (fun m => K.ext (fun a => K.eta (f a)) m) := rfl
  have h2 : (fun m => K.ext id (K.eta (K.ext (fun a => K.eta (f a)) m))) =
      (fun m => K.ext (fun a => K.eta (f a)) m) := by
    funext m
    exact K.ext_comp_eta id (K.ext (fun a => K.eta (f a)) m)
  rw [h1, h2]

/-- Monad left unit law `μ ∘ η_{T A} = id_{T A}`. -/
theorem join_eta (K : KleisliTriple) {A : Type} (m : K.T A) :
    K.join (K.eta m) = m :=
  K.ext_comp_eta id m

/-- Monad right unit law `μ ∘ T η_A = id_{T A}`. -/
theorem join_map_eta (K : KleisliTriple) {A : Type} (m : K.T A) :
    K.join (K.map K.eta m) = m := by
  unfold join map
  rw [K.ext_comp]
  have h : (fun a : A => K.ext id (K.eta (K.eta a))) = K.eta := by
    funext a
    exact K.ext_comp_eta id (K.eta a)
  rw [h]
  exact K.ext_eta m

/-- Monad associativity law `μ ∘ μ_{T A} = μ ∘ T μ`. -/
theorem join_assoc (K : KleisliTriple) {A : Type} (mmm : K.T (K.T (K.T A))) :
    K.join (K.join mmm) = K.join (K.map K.join mmm) := by
  unfold join map
  rw [K.ext_comp, K.ext_comp]
  have h : (fun mm : K.T (K.T A) => K.ext id (K.eta (K.ext id mm))) =
      (fun mm : K.T (K.T A) => K.ext id (id mm)) := by
    funext mm
    exact K.ext_comp_eta id (K.ext id mm)
  rw [h]

/-- Recover a Lean 4 core `Monad` instance from any `KleisliTriple`. -/
@[instance_reducible]
def toMonad (K : KleisliTriple) : Monad K.T where
  pure := K.eta
  bind := K.bind

/-- Every `KleisliTriple` yields a Lean 4 core `LawfulMonad` instance. -/
theorem toLawfulMonad (K : KleisliTriple) : @LawfulMonad K.T K.toMonad := by
  letI : Monad K.T := K.toMonad
  refine
    { map_const := fun {_ _} => rfl
      id_map := fun {α} x => by
        change K.bind x (fun a => K.eta a) = x
        exact K.eta_bind x
      seqLeft_eq := fun {α β} x y => by
        change K.bind x (fun a => K.bind y (fun _ => K.eta a)) =
          K.bind (K.bind x (fun a => K.eta (Function.const β a))) (fun f => K.bind y (fun b => K.eta (f b)))
        rw [K.bind_assoc]
        congr 1
        funext a
        rw [K.bind_eta]
        rfl
      seqRight_eq := fun {α β} x y => by
        change K.bind x (fun _ => y) =
          K.bind (K.bind x (fun _ => K.eta (fun b : β => b))) (fun f => K.bind y (fun b => K.eta (f b)))
        rw [K.bind_assoc]
        congr 1
        funext _
        rw [K.bind_eta]
        exact (K.eta_bind y).symm
      pure_seq := fun {α β} g x => by
        change K.bind (K.eta g) (fun f => K.bind x (fun a => K.eta (f a))) =
          K.bind x (fun a => K.eta (g a))
        rw [K.bind_eta]
      bind_pure_comp := fun {α β} f x => rfl
      bind_map := fun {α β} f x => rfl
      pure_bind := fun {α β} x f => K.bind_eta x f
      bind_assoc := fun {α β γ} x f g => K.bind_assoc x f g }

/-- Construct a `KleisliTriple` from any Lean 4 core `LawfulMonad`. -/
def ofLawfulMonad (M : Type → Type) [Monad M] [LawfulMonad M] : KleisliTriple where
  T := M
  eta := pure
  ext f m := m >>= f
  ext_eta m := bind_pure m
  ext_comp_eta f a := pure_bind a f
  ext_comp f g m := LawfulMonad.bind_assoc m f g

end KleisliTriple

/-! ## Section 2: Concrete Monads, Strong Monads, and Equivalence (Flagship Theorem 1a) -/

/-- A concrete monad `(T, map, η, μ)` on `Type` in functor-multiplication presentation
(Mac Lane / Moggi 1991, Section 1). -/
structure TypeMonad where
  -- Underlying type constructor.
  T : Type → Type
  -- Functorial action on functions.
  map : {A B : Type} → (A → B) → T A → T B
  -- Unit natural transformation `η_A : A → T A`.
  eta : {A : Type} → A → T A
  -- Multiplication natural transformation `μ_A : T (T A) → T A`.
  mu : {A : Type} → T (T A) → T A
  -- Functor identity law: `T id = id`.
  map_id : ∀ {A : Type} (m : T A), map id m = m
  -- Functor composition law: `T (g ∘ f) = T g ∘ T f`.
  map_comp : ∀ {A B C : Type} (g : B → C) (f : A → B) (m : T A),
    map (g ∘ f) m = map g (map f m)
  -- Naturality of `η`: `T f ∘ η_A = η_B ∘ f`.
  eta_nat : ∀ {A B : Type} (f : A → B) (a : A), map f (eta a) = eta (f a)
  -- Naturality of `μ`: `T f ∘ μ_A = μ_B ∘ T (T f)`.
  mu_nat : ∀ {A B : Type} (f : A → B) (mm : T (T A)),
    map f (mu mm) = mu (map (map f) mm)
  -- Monad left unit law: `μ_A ∘ η_{T A} = id_{T A}`.
  mu_eta : ∀ {A : Type} (m : T A), mu (eta m) = m
  -- Monad right unit law: `μ_A ∘ T η_A = id_{T A}`.
  mu_map_eta : ∀ {A : Type} (m : T A), mu (map eta m) = m
  -- Monad associativity law: `μ_A ∘ μ_{T A} = μ_A ∘ T μ_A`.
  mu_assoc : ∀ {A : Type} (mmm : T (T (T A))), mu (mu mmm) = mu (map mu mmm)

/-- Kleisli extension derived from a `TypeMonad`: `f^* = μ_B ∘ T f`. -/
def TypeMonad.ext (M : TypeMonad) {A B : Type} (f : A → M.T B) (m : M.T A) : M.T B :=
  M.mu (M.map f m)

/-- Monadic bind derived from a `TypeMonad`: `bind m f = μ_B (T f m)`. -/
def TypeMonad.bind (M : TypeMonad) {A B : Type} (m : M.T A) (f : A → M.T B) : M.T B :=
  M.mu (M.map f m)

/-- Convert a `KleisliTriple` to a `TypeMonad` (Moggi 1991, Proposition 1.3). -/
def kleisliToMonad (K : KleisliTriple) : TypeMonad where
  T := K.T
  map := K.map
  eta := K.eta
  mu := K.join
  map_id := K.map_id
  map_comp := K.map_comp
  eta_nat := K.eta_nat
  mu_nat := K.join_nat
  mu_eta := K.join_eta
  mu_map_eta := K.join_map_eta
  mu_assoc := K.join_assoc

/-- Convert a `TypeMonad` to a `KleisliTriple` (Moggi 1991, Proposition 1.3). -/
def monadToKleisli (M : TypeMonad) : KleisliTriple where
  T := M.T
  eta := M.eta
  ext := M.ext
  ext_eta m := M.mu_map_eta m
  ext_comp_eta f a := by
    unfold TypeMonad.ext
    rw [M.eta_nat, M.mu_eta]
  ext_comp f g m := by
    unfold TypeMonad.ext
    rw [M.mu_nat, M.mu_assoc]
    have hcomp : M.map (fun a => M.mu (M.map g (f a))) m = M.map M.mu (M.map (M.map g) (M.map f m)) := by
      have h1 : (fun a => M.mu (M.map g (f a))) = M.mu ∘ (M.map g ∘ f) := rfl
      rw [h1, M.map_comp, M.map_comp]
    rw [hcomp]

/-- Round-trip identity 1: `monadToKleisli (kleisliToMonad K) = K` (Moggi 1991, Proposition 1.3). -/
theorem monadToKleisli_kleisliToMonad (K : KleisliTriple) :
    monadToKleisli (kleisliToMonad K) = K := by
  cases K with
  | mk T eta ext ext_eta ext_comp_eta ext_comp =>
    dsimp [monadToKleisli, kleisliToMonad]
    congr 1
    funext A B f m
    change ext id (ext (fun a => eta (f a)) m) = ext f m
    rw [ext_comp]
    have h : (fun a : A => ext id (eta (f a))) = f := by
      funext a
      exact ext_comp_eta id (f a)
    rw [h]

/-- Round-trip identity 2: `kleisliToMonad (monadToKleisli M) = M` (Moggi 1991, Proposition 1.3). -/
theorem kleisliToMonad_monadToKleisli (M : TypeMonad) :
    kleisliToMonad (monadToKleisli M) = M := by
  cases M with
  | mk T map eta mu map_id map_comp eta_nat mu_nat mu_eta mu_map_eta mu_assoc =>
    dsimp [kleisliToMonad, monadToKleisli]
    congr 1
    · funext A B f m
      change mu (map (fun a => eta (f a)) m) = map f m
      have h : (fun a : A => eta (f a)) = eta ∘ f := rfl
      rw [h, map_comp, mu_map_eta]
    · funext A mm
      change mu (map id mm) = mu mm
      rw [map_id]

/-- A strong monad `(T, map, η, μ, t)` on `Type` (Moggi 1991, Definition 3.2), extending
`TypeMonad` with a natural tensorial strength `t_{A,B} : A × T B → T (A × B)` satisfying Moggi's
four strength coherence axioms. -/
structure StrongMonad extends TypeMonad where
  -- Tensorial strength `t_{A,B} : A × T B → T (A × B)`.
  strength : {A B : Type} → A × T B → T (A × B)
  -- Naturality of tensorial strength in both arguments.
  strength_nat : ∀ {A A' B B' : Type} (f : A → A') (g : B → B') (a : A) (m : T B),
    map (Prod.map f g) (strength (a, m)) = strength (f a, map g m)
  -- Strength coherence law 1 (unit-object / projection): `T snd ∘ t_{1,B} = snd`.
  strength_unit : ∀ {B : Type} (m : T B),
    map Prod.snd (strength ((), m)) = m
  -- Strength coherence law 2 (associativity): `T α⁻¹ ∘ t_{A,B×C} ∘ (id × t_{B,C}) = t_{A×B,C} ∘ α⁻¹`.
  strength_assoc : ∀ {A B C : Type} (a : A) (b : B) (m : T C),
    map (fun p : A × B × C => ((p.1, p.2.1), p.2.2)) (strength (a, strength (b, m))) =
      strength ((a, b), m)
  -- Strength coherence law 3 (unit compatibility): `t_{A,B} ∘ (id × η_B) = η_{A×B}`.
  strength_eta : ∀ {A B : Type} (a : A) (b : B),
    strength (a, eta b) = eta (a, b)
  -- Strength coherence law 4 (multiplication compatibility):
  -- `t_{A,B} ∘ (id × μ_B) = μ_{A×B} ∘ T t_{A,B} ∘ t_{A,T B}`.
  strength_mu : ∀ {A B : Type} (a : A) (mm : T (T B)),
    strength (a, mu mm) = mu (map (fun p : A × T B => strength p) (strength (a, mm)))

namespace StrongMonad

/-- Left unit law for `StrongMonad.bind` (inherited from `TypeMonad`). -/
theorem bind_eta (M : StrongMonad) {A B : Type} (a : A) (f : A → M.T B) :
    M.bind (M.eta a) f = f a := by
  unfold TypeMonad.bind
  rw [M.eta_nat, M.mu_eta]

/-- Right unit law for `StrongMonad.bind` (inherited from `TypeMonad`). -/
theorem eta_bind (M : StrongMonad) {A : Type} (m : M.T A) :
    M.bind m M.eta = m :=
  M.mu_map_eta m

/-- Associativity law for `StrongMonad.bind` (inherited from `TypeMonad`). -/
theorem bind_assoc (M : StrongMonad) {A B C : Type}
    (m : M.T A) (f : A → M.T B) (g : B → M.T C) :
    M.bind (M.bind m f) g = M.bind m (fun a => M.bind (f a) g) :=
  (monadToKleisli M.toTypeMonad).ext_comp f g m

/-- Express `map` in terms of `bind` and `eta`. -/
theorem map_eq_bind (M : StrongMonad) {A B : Type} (f : A → B) (m : M.T A) :
    M.map f m = M.bind m (fun a => M.eta (f a)) := by
  unfold TypeMonad.bind
  have h : (fun a => M.eta (f a)) = M.eta ∘ f := rfl
  rw [h, M.map_comp, M.mu_map_eta]

/-- Express `mu` in terms of `bind`. -/
theorem mu_eq_bind (M : StrongMonad) {A : Type} (mm : M.T (M.T A)) :
    M.mu mm = M.bind mm id := by
  unfold TypeMonad.bind
  rw [M.map_id]

/-- General projection law `T snd ∘ t_{A,B} = snd` derived from `strength_unit` and naturality. -/
theorem strength_snd (M : StrongMonad) {A B : Type} (a : A) (m : M.T B) :
    M.map Prod.snd (M.strength (a, m)) = m := by
  have h1 : (Prod.snd : A × B → B) = Prod.snd ∘ Prod.map (fun _ : A => ()) id := rfl
  rw [h1, M.map_comp, M.strength_nat, M.map_id, M.strength_unit]

/-- Uniqueness of tensorial strength on `Type` (Moggi 1991, Proposition 3.4):
every strong monad on `Type` has `t (a, m) = map (fun b => (a, b)) m`. -/
theorem strength_unique (M : StrongMonad) {A B : Type} (a : A) (m : M.T B) :
    M.strength (a, m) = M.map (fun b => (a, b)) m := by
  have hnat := M.strength_nat (fun _ : Unit => a) id () m
  rw [M.map_id] at hnat
  rw [← hnat]
  have hcomp : Prod.map (fun _ : Unit => a) (id : B → B) = (fun b => (a, b)) ∘ Prod.snd := by
    funext p
    cases p
    rfl
  rw [hcomp, M.map_comp, M.strength_unit]

/-- Express tensorial strength in terms of `bind` and `eta`. -/
theorem strength_eq_bind (M : StrongMonad) {A B : Type} (a : A) (m : M.T B) :
    M.strength (a, m) = M.bind m (fun b => M.eta (a, b)) := by
  rw [M.strength_unique, M.map_eq_bind]

end StrongMonad

/-- Canonical tensorial strength on any `TypeMonad` (`t (a, m) = map (a, ·) m`). -/
def canonicalStrength (M : TypeMonad) {A B : Type} (p : A × M.T B) : M.T (A × B) :=
  M.map (fun b => (p.1, b)) p.2

/-- Equip any `TypeMonad` with its unique canonical tensorial strength, forming a `StrongMonad`. -/
def typeMonadToStrong (M : TypeMonad) : StrongMonad where
  toTypeMonad := M
  strength := canonicalStrength M
  strength_nat f g a m := by
    unfold canonicalStrength
    rw [← M.map_comp, ← M.map_comp]
    rfl
  strength_unit m := by
    unfold canonicalStrength
    rw [← M.map_comp]
    exact M.map_id m
  strength_assoc a b m := by
    unfold canonicalStrength
    rw [← M.map_comp, ← M.map_comp]
    rfl
  strength_eta a b := by
    unfold canonicalStrength
    exact M.eta_nat (fun x => (a, x)) b
  strength_mu a mm := by
    unfold canonicalStrength
    rw [M.mu_nat, ← M.map_comp]
    rfl

/-- Lift any `KleisliTriple` directly to a `StrongMonad`. -/
def kleisliToStrong (K : KleisliTriple) : StrongMonad :=
  typeMonadToStrong (kleisliToMonad K)

/-- Forget strength to extract the underlying `KleisliTriple` of a `StrongMonad`. -/
def strongToKleisli (M : StrongMonad) : KleisliTriple :=
  monadToKleisli M.toTypeMonad

/-- Round-trip identity: `typeMonadToStrong M.toTypeMonad = M` (by uniqueness of strength in `Type`). -/
theorem typeMonadToStrong_toTypeMonad (M : StrongMonad) :
    typeMonadToStrong M.toTypeMonad = M := by
  have huniq : ∀ {A B : Type} (a : A) (m : M.T B),
      canonicalStrength M.toTypeMonad (a, m) = M.strength (a, m) :=
    fun a m => (M.strength_unique a m).symm
  cases M with
  | mk base strength _ _ _ _ _ =>
    dsimp [typeMonadToStrong]
    congr 1
    funext A B p
    cases p with
    | mk a m => exact huniq a m

/-- Round-trip identity 1 between `KleisliTriple` and `StrongMonad`:
`strongToKleisli (kleisliToStrong K) = K`. -/
theorem strongToKleisli_kleisliToStrong (K : KleisliTriple) :
    strongToKleisli (kleisliToStrong K) = K :=
  monadToKleisli_kleisliToMonad K

/-- Round-trip identity 2 between `KleisliTriple` and `StrongMonad`:
`kleisliToStrong (strongToKleisli M) = M`. -/
theorem kleisliToStrong_strongToKleisli (M : StrongMonad) :
    kleisliToStrong (strongToKleisli M) = M := by
  unfold kleisliToStrong strongToKleisli
  rw [kleisliToMonad_monadToKleisli]
  exact typeMonadToStrong_toTypeMonad M

/-! ## Section 3: Kleisli Category and Canonical Kleisli Adjunction `F_T ⊣ U_T` -/

/-- Morphism type `A →_T B := A → T B` in the Kleisli category of a `KleisliTriple`. -/
abbrev KleisliHom (K : KleisliTriple) (A B : Type) : Type :=
  A → K.T B

/-- Identity morphism `id_A := η_A` in the Kleisli category of `K`. -/
def kleisliId (K : KleisliTriple) (A : Type) : KleisliHom K A A :=
  K.eta

/-- Kleisli composition `f >=> g := g^* ∘ f` (diagrammatic order: `f : A → T B`, `g : B → T C`). -/
def kleisliComp (K : KleisliTriple) {A B C : Type}
    (f : KleisliHom K A B) (g : KleisliHom K B C) : KleisliHom K A C :=
  fun a => K.ext g (f a)

/-- Packaged Kleisli category structure for a `KleisliTriple` `K`, witnessing identity,
composition, and all three category axioms. -/
structure KleisliCat (K : KleisliTriple) where
  -- Identity Kleisli morphism `η_A : A → T A`.
  id : (A : Type) → KleisliHom K A A
  -- Kleisli composition `>=>`.
  comp : {A B C : Type} → KleisliHom K A B → KleisliHom K B C → KleisliHom K A C
  -- Left identity law: `η_A >=> f = f`.
  id_comp : ∀ {A B : Type} (f : KleisliHom K A B), comp (id A) f = f
  -- Right identity law: `f >=> η_B = f`.
  comp_id : ∀ {A B : Type} (f : KleisliHom K A B), comp f (id B) = f
  -- Associativity law: `(f >=> g) >=> h = f >=> (g >=> h)`.
  comp_assoc : ∀ {A B C D : Type} (f : KleisliHom K A B) (g : KleisliHom K B C)
    (h : KleisliHom K C D), comp (comp f g) h = comp f (comp g h)

/-- Canonical `KleisliCat K` instance verified directly from the three Kleisli triple laws. -/
def mkKleisliCat (K : KleisliTriple) : KleisliCat K where
  id := kleisliId K
  comp := kleisliComp K
  id_comp f := by
    funext a
    exact K.ext_comp_eta f a
  comp_id f := by
    funext a
    exact K.ext_eta (f a)
  comp_assoc f g h := by
    funext a
    exact K.ext_comp g h (f a)

/-- Left functor `F_T : Type → KleisliCat K` on objects (the identity on types). -/
def kleisliFObj (_K : KleisliTriple) (A : Type) : Type := A

/-- Left functor `F_T : Type → KleisliCat K` on morphisms: `F_T(f) = η_B ∘ f`. -/
def kleisliFMap (K : KleisliTriple) {A B : Type} (f : A → B) : KleisliHom K A B :=
  fun a => K.eta (f a)

/-- Right functor `U_T : KleisliCat K → Type` on objects: `U_T(A) = T A`. -/
def kleisliUObj (K : KleisliTriple) (A : Type) : Type := K.T A

/-- Right functor `U_T : KleisliCat K → Type` on morphisms: `U_T(g) = g^* : T A → T B`. -/
def kleisliUMap (K : KleisliTriple) {A B : Type} (g : KleisliHom K A B) : K.T A → K.T B :=
  K.ext g

/-- Complete canonical Kleisli adjunction `F_T ⊣ U_T` between `Type` and `KleisliCat K`,
storing both functors, their laws, the unit/counit, both triangle identities, and the
natural hom-set bijection `(F_T A →_T B) ≃ (A → U_T B)`. -/
structure KleisliAdjunction (K : KleisliTriple) where
  -- Left functor `F_T` preserves identities.
  F_id : ∀ (A : Type), kleisliFMap K (id : A → A) = kleisliId K A
  -- Left functor `F_T` preserves composition.
  F_comp : ∀ {A B C : Type} (f : A → B) (g : B → C),
    kleisliFMap K (g ∘ f) = kleisliComp K (kleisliFMap K f) (kleisliFMap K g)
  -- Right functor `U_T` preserves identities.
  U_id : ∀ (A : Type), kleisliUMap K (kleisliId K A) = id
  -- Right functor `U_T` preserves composition.
  U_comp : ∀ {A B C : Type} (f : KleisliHom K A B) (g : KleisliHom K B C),
    kleisliUMap K (kleisliComp K f g) = kleisliUMap K g ∘ kleisliUMap K f
  -- Adjunction unit `η_A : A → U_T (F_T A)`.
  adjUnit : (A : Type) → A → kleisliUObj K (kleisliFObj K A)
  -- Adjunction counit `ε_B : F_T (U_T B) →_T B` (i.e., `id_{T B} : T B → T B`).
  adjCounit : (B : Type) → KleisliHom K (kleisliFObj K (kleisliUObj K B)) B
  -- Natural hom-set bijection forward map `Φ : (F_T A →_T B) → (A → U_T B)`.
  homEquivTo : {A B : Type} → KleisliHom K (kleisliFObj K A) B → (A → kleisliUObj K B)
  -- Natural hom-set bijection inverse map `Φ⁻¹ : (A → U_T B) → (F_T A →_T B)`.
  homEquivInv : {A B : Type} → (A → kleisliUObj K B) → KleisliHom K (kleisliFObj K A) B
  -- Left inverse of hom-set bijection: `Φ⁻¹ ∘ Φ = id`.
  homEquiv_left_inv : ∀ {A B : Type} (h : KleisliHom K (kleisliFObj K A) B),
    homEquivInv (homEquivTo h) = h
  -- Right inverse of hom-set bijection: `Φ ∘ Φ⁻¹ = id`.
  homEquiv_right_inv : ∀ {A B : Type} (k : A → kleisliUObj K B),
    homEquivTo (homEquivInv k) = k
  -- Naturality of `Φ` on the left (precomposition in `Type`).
  homEquiv_nat_left : ∀ {A' A B : Type} (f : A' → A) (h : KleisliHom K (kleisliFObj K A) B),
    homEquivTo (kleisliComp K (kleisliFMap K f) h) = homEquivTo h ∘ f
  -- Naturality of `Φ` on the right (postcomposition in `KleisliCat K`).
  homEquiv_nat_right : ∀ {A B B' : Type} (h : KleisliHom K (kleisliFObj K A) B)
    (g : KleisliHom K B B'),
    homEquivTo (kleisliComp K h g) = kleisliUMap K g ∘ homEquivTo h
  -- Left triangle identity: `ε_{F_T A} ∘_K F_T(η_A) = id_{F_T A}`.
  triangle_left : ∀ (A : Type),
    kleisliComp K (kleisliFMap K (adjUnit A)) (adjCounit (kleisliFObj K A)) = kleisliId K A
  -- Right triangle identity: `U_T(ε_B) ∘ η_{U_T B} = id_{U_T B}`.
  triangle_right : ∀ (B : Type),
    kleisliUMap K (adjCounit B) ∘ adjUnit (kleisliUObj K B) = id

/-- Construct the canonical Kleisli adjunction `F_T ⊣ U_T` for any `KleisliTriple` `K`. -/
def mkKleisliAdjunction (K : KleisliTriple) : KleisliAdjunction K where
  F_id _ := rfl
  F_comp f g := by
    funext a
    exact (K.ext_comp_eta (kleisliFMap K g) (f a)).symm
  U_id _ := by
    funext m
    exact K.ext_eta m
  U_comp f g := by
    funext m
    exact (K.ext_comp f g m).symm
  adjUnit _ := K.eta
  adjCounit _ := id
  homEquivTo h := h
  homEquivInv k := k
  homEquiv_left_inv _ := rfl
  homEquiv_right_inv _ := rfl
  homEquiv_nat_left f h := by
    funext a'
    exact K.ext_comp_eta h (f a')
  homEquiv_nat_right _ _ := rfl
  triangle_left A := by
    funext a
    exact K.ext_comp_eta id (K.eta a)
  triangle_right B := by
    funext m
    exact K.ext_comp_eta id m

/-- The composite functor `U_T ∘ F_T` with unit `adjUnit` and multiplication `U_T(adjCounit)`
from `mkKleisliAdjunction K` recovers `kleisliToMonad K` identically. -/
theorem kleisliAdj_induces_monad (K : KleisliTriple) :
    (∀ (A : Type), kleisliUObj K (kleisliFObj K A) = (kleisliToMonad K).T A) ∧
    (∀ {A B : Type} (f : A → B),
      kleisliUMap K (kleisliFMap K f) = (kleisliToMonad K).map f) ∧
    (∀ (A : Type), (mkKleisliAdjunction K).adjUnit A = (kleisliToMonad K).eta) ∧
    (∀ (A : Type),
      kleisliUMap K ((mkKleisliAdjunction K).adjCounit A) = (kleisliToMonad K).mu) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Section 4: Costrength, Double Strengths, and Commutative Monads -/

/-- Tensorial costrength `t'_{A,B} : T A × B → T (A × B)` defined by symmetry from `strength`. -/
def StrongMonad.costrength (M : StrongMonad) {A B : Type} (p : M.T A × B) : M.T (A × B) :=
  M.map Prod.swap (M.strength (p.2, p.1))

/-- Explicit map characterization of `costrength` on `Type`. -/
theorem StrongMonad.costrength_eq_map (M : StrongMonad) {A B : Type} (m : M.T A) (b : B) :
    M.costrength (m, b) = M.map (fun a => (a, b)) m := by
  unfold StrongMonad.costrength
  rw [M.strength_unique, ← M.map_comp]
  rfl

/-- Explicit bind characterization of `costrength`. -/
theorem StrongMonad.costrength_eq_bind (M : StrongMonad) {A B : Type} (m : M.T A) (b : B) :
    M.costrength (m, b) = M.bind m (fun a => M.eta (a, b)) := by
  rw [M.costrength_eq_map, M.map_eq_bind]

/-- Naturality of `costrength` in both arguments. -/
theorem StrongMonad.costrength_nat (M : StrongMonad) {A A' B B' : Type}
    (f : A → A') (g : B → B') (m : M.T A) (b : B) :
    M.map (Prod.map f g) (M.costrength (m, b)) = M.costrength (M.map f m, g b) := by
  rw [M.costrength_eq_map, M.costrength_eq_map, ← M.map_comp, ← M.map_comp]
  rfl

/-- Costrength projection law: `T fst ∘ t'_{A,B} = fst`. -/
theorem StrongMonad.costrength_fst (M : StrongMonad) {A B : Type} (m : M.T A) (b : B) :
    M.map Prod.fst (M.costrength (m, b)) = m := by
  rw [M.costrength_eq_map, ← M.map_comp]
  exact M.map_id m

/-- Costrength unit compatibility: `t'_{A,B} (η a, b) = η (a, b)`. -/
theorem StrongMonad.costrength_eta (M : StrongMonad) {A B : Type} (a : A) (b : B) :
    M.costrength (M.eta a, b) = M.eta (a, b) := by
  rw [M.costrength_eq_map, M.eta_nat]

/-- Costrength multiplication compatibility: `t'_{A,B} (μ mm, b) = μ (T t'_{A,B} (t'_{T A, B} (mm, b)))`. -/
theorem StrongMonad.costrength_mu (M : StrongMonad) {A B : Type} (mm : M.T (M.T A)) (b : B) :
    M.costrength (M.mu mm, b) =
      M.mu (M.map (fun p : M.T A × B => M.costrength p) (M.costrength (mm, b))) := by
  rw [M.costrength_eq_map, M.costrength_eq_map, M.mu_nat, ← M.map_comp]
  have h : (fun a : M.T A => M.costrength (a, b)) = (fun a => M.map (fun x => (x, b)) a) := by
    funext a
    exact M.costrength_eq_map a b
  rw [show (fun p : M.T A × B => M.costrength p) ∘ (fun m : M.T A => (m, b)) =
      (fun m : M.T A => M.costrength (m, b)) from rfl, h]

/-- Left double strength `dstL : T A × T B → T (A × B)` (evaluate left computation first, then
right): `μ ∘ T strength ∘ costrength`. -/
def StrongMonad.dstL (M : StrongMonad) {A B : Type} (p : M.T A × M.T B) : M.T (A × B) :=
  M.mu (M.map M.strength (M.costrength p))

/-- Right double strength `dstR : T A × T B → T (A × B)` (evaluate right computation first, then
left): `μ ∘ T costrength ∘ strength`. -/
def StrongMonad.dstR (M : StrongMonad) {A B : Type} (p : M.T A × M.T B) : M.T (A × B) :=
  M.mu (M.map M.costrength (M.strength p))

/-- Exact bind-form characterization of `dstL`:
`dstL (m₁, m₂) = bind m₁ (fun a => bind m₂ (fun b => eta (a, b)))`. -/
theorem StrongMonad.dstL_eq_bind (M : StrongMonad) {A B : Type} (m₁ : M.T A) (m₂ : M.T B) :
    M.dstL (m₁, m₂) = M.bind m₁ (fun a => M.bind m₂ (fun b => M.eta (a, b))) := by
  unfold StrongMonad.dstL TypeMonad.bind
  rw [M.costrength_eq_map, ← M.map_comp]
  congr 1
  have h : (M.strength ∘ fun a : A => (a, m₂)) =
      (fun a : A => M.mu (M.map (fun b : B => M.eta (a, b)) m₂)) := by
    funext a
    exact M.strength_eq_bind a m₂
  rw [h]

/-- Exact bind-form characterization of `dstR`:
`dstR (m₁, m₂) = bind m₂ (fun b => bind m₁ (fun a => eta (a, b)))`. -/
theorem StrongMonad.dstR_eq_bind (M : StrongMonad) {A B : Type} (m₁ : M.T A) (m₂ : M.T B) :
    M.dstR (m₁, m₂) = M.bind m₂ (fun b => M.bind m₁ (fun a => M.eta (a, b))) := by
  unfold StrongMonad.dstR TypeMonad.bind
  rw [M.strength_unique, ← M.map_comp]
  congr 1
  have h : (M.costrength ∘ fun b : B => (m₁, b)) =
      (fun b : B => M.mu (M.map (fun a : A => M.eta (a, b)) m₁)) := by
    funext b
    exact M.costrength_eq_bind m₁ b
  rw [h]

/-- Symmetry between `dstL` and `dstR` under `Prod.swap`:
`map Prod.swap (dstL (m₁, m₂)) = dstR (m₂, m₁)`. -/
theorem StrongMonad.map_swap_dstL (M : StrongMonad) {A B : Type} (m₁ : M.T A) (m₂ : M.T B) :
    M.map Prod.swap (M.dstL (m₁, m₂)) = M.dstR (m₂, m₁) := by
  rw [M.dstL_eq_bind, M.dstR_eq_bind, M.map_eq_bind, M.bind_assoc]
  congr 1
  funext a
  rw [M.bind_assoc]
  congr 1
  funext b
  rw [M.bind_eta]
  rfl

/-- A strong monad is **commutative** (Kock 1970 / Moggi 1991) iff its left and right double
strengths coincide: `dstL = dstR`. -/
def IsCommutative (M : StrongMonad) : Prop :=
  ∀ {A B : Type} (m₁ : M.T A) (m₂ : M.T B), M.dstL (m₁, m₂) = M.dstR (m₁, m₂)

/-- Exact characterization of commutative strong monads in `do`/bind form:
`IsCommutative M` iff for all `m₁ : T A`, `m₂ : T B`,
`(do a ← m₁; b ← m₂; return (a, b)) = (do b ← m₂; a ← m₁; return (a, b))`. -/
theorem isCommutative_iff_dst_bind (M : StrongMonad) :
    IsCommutative M ↔
      ∀ {A B : Type} (m₁ : M.T A) (m₂ : M.T B),
        M.bind m₁ (fun a => M.bind m₂ (fun b => M.eta (a, b))) =
          M.bind m₂ (fun b => M.bind m₁ (fun a => M.eta (a, b))) := by
  constructor
  · intro h A B m₁ m₂
    rw [← M.dstL_eq_bind, ← M.dstR_eq_bind]
    exact h m₁ m₂
  · intro h A B m₁ m₂
    rw [M.dstL_eq_bind, M.dstR_eq_bind]
    exact h m₁ m₂

/-- Full Fubini / `bind`-commutativity characterization of commutative strong monads:
`IsCommutative M` iff any two independent computations `m₁ : T A`, `m₂ : T B` can be sequenced
in either order before any continuation `f : A → B → T C`. -/
theorem isCommutative_iff_bind_comm (M : StrongMonad) :
    IsCommutative M ↔
      ∀ {A B C : Type} (m₁ : M.T A) (m₂ : M.T B) (f : A → B → M.T C),
        M.bind m₁ (fun a => M.bind m₂ (fun b => f a b)) =
          M.bind m₂ (fun b => M.bind m₁ (fun a => f a b)) := by
  constructor
  · intro h A B C m₁ m₂ f
    have hpair :
        M.bind (M.dstL (m₁, m₂)) (fun p => f p.1 p.2) =
          M.bind (M.dstR (m₁, m₂)) (fun p => f p.1 p.2) := by
      rw [h m₁ m₂]
    rw [M.dstL_eq_bind, M.dstR_eq_bind, M.bind_assoc, M.bind_assoc] at hpair
    have hlhs :
        (fun a => M.bind (M.bind m₂ (fun b => M.eta (a, b))) (fun p => f p.1 p.2)) =
          (fun a => M.bind m₂ (fun b => f a b)) := by
      funext a
      rw [M.bind_assoc]
      congr 1
      funext b
      exact M.bind_eta (a, b) (fun p => f p.1 p.2)
    have hrhs :
        (fun b => M.bind (M.bind m₁ (fun a => M.eta (a, b))) (fun p => f p.1 p.2)) =
          (fun b => M.bind m₁ (fun a => f a b)) := by
      funext b
      rw [M.bind_assoc]
      congr 1
      funext a
      exact M.bind_eta (a, b) (fun p => f p.1 p.2)
    rw [hlhs, hrhs] at hpair
    exact hpair
  · intro h A B m₁ m₂
    rw [M.dstL_eq_bind, M.dstR_eq_bind]
    exact h m₁ m₂ (fun a b => M.eta (a, b))

/-! ## Section 5: Monad Morphisms and Monad Transformers -/

/-- A monad morphism `σ : M₁ → M₂` between strong monads on `Type` (Moggi 1991, Section 4):
a polymorphic map `app : M₁.T A → M₂.T A` preserving unit `η` and Kleisli bind `bind`. -/
structure MonadMorphism (M₁ M₂ : StrongMonad) where
  -- Component function `σ_A : M₁.T A → M₂.T A`.
  app : {A : Type} → M₁.T A → M₂.T A
  -- Unit preservation: `σ (η₁ a) = η₂ a`.
  map_eta : ∀ {A : Type} (a : A), app (M₁.eta a) = M₂.eta a
  -- Bind preservation: `σ (bind₁ m f) = bind₂ (σ m) (σ ∘ f)`.
  map_bind : ∀ {A B : Type} (m : M₁.T A) (f : A → M₁.T B),
    app (M₁.bind m f) = M₂.bind (app m) (fun a => app (f a))

namespace MonadMorphism

/-- Every `MonadMorphism` is a natural transformation (preserves `map`). -/
theorem map_map {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂)
    {A B : Type} (f : A → B) (m : M₁.T A) :
    σ.app (M₁.map f m) = M₂.map f (σ.app m) := by
  rw [M₁.map_eq_bind, M₂.map_eq_bind, σ.map_bind]
  congr 1
  funext a
  exact σ.map_eta (f a)

/-- Every `MonadMorphism` preserves monad multiplication `μ`. -/
theorem map_mu {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂)
    {A : Type} (mm : M₁.T (M₁.T A)) :
    σ.app (M₁.mu mm) = M₂.mu (M₂.map σ.app (σ.app mm)) := by
  rw [M₁.mu_eq_bind, σ.map_bind]
  rfl

/-- Every `MonadMorphism` automatically preserves tensorial strength on `Type`. -/
theorem map_strength {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂)
    {A B : Type} (a : A) (m : M₁.T B) :
    σ.app (M₁.strength (a, m)) = M₂.strength (a, σ.app m) := by
  rw [M₁.strength_unique, M₂.strength_unique, σ.map_map]

/-- Every `MonadMorphism` preserves left double strength `dstL`. -/
theorem map_dstL {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂)
    {A B : Type} (m₁ : M₁.T A) (m₂ : M₁.T B) :
    σ.app (M₁.dstL (m₁, m₂)) = M₂.dstL (σ.app m₁, σ.app m₂) := by
  rw [M₁.dstL_eq_bind, M₂.dstL_eq_bind, σ.map_bind]
  congr 1
  funext a
  rw [σ.map_bind]
  congr 1
  funext b
  exact σ.map_eta (a, b)

/-- Every `MonadMorphism` preserves right double strength `dstR`. -/
theorem map_dstR {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂)
    {A B : Type} (m₁ : M₁.T A) (m₂ : M₁.T B) :
    σ.app (M₁.dstR (m₁, m₂)) = M₂.dstR (σ.app m₁, σ.app m₂) := by
  rw [M₁.dstR_eq_bind, M₂.dstR_eq_bind, σ.map_bind]
  congr 1
  funext b
  rw [σ.map_bind]
  congr 1
  funext a
  exact σ.map_eta (a, b)

/-- Identity monad morphism on a strong monad `M`. -/
def id (M : StrongMonad) : MonadMorphism M M where
  app m := m
  map_eta _ := rfl
  map_bind _ _ := rfl

/-- Composition of monad morphisms `τ ∘ σ : M₁ → M₃`. -/
def comp {M₁ M₂ M₃ : StrongMonad}
    (τ : MonadMorphism M₂ M₃) (σ : MonadMorphism M₁ M₂) : MonadMorphism M₁ M₃ where
  app m := τ.app (σ.app m)
  map_eta a := by rw [σ.map_eta, τ.map_eta]
  map_bind m f := by rw [σ.map_bind, τ.map_bind]

/-- Left identity law for `MonadMorphism.comp`. -/
theorem id_comp {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂) :
    comp (id M₂) σ = σ := by
  cases σ
  rfl

/-- Right identity law for `MonadMorphism.comp`. -/
theorem comp_id {M₁ M₂ : StrongMonad} (σ : MonadMorphism M₁ M₂) :
    comp σ (id M₁) = σ := by
  cases σ
  rfl

/-- Associativity law for `MonadMorphism.comp`. -/
theorem comp_assoc {M₁ M₂ M₃ M₄ : StrongMonad}
    (ρ : MonadMorphism M₃ M₄) (τ : MonadMorphism M₂ M₃) (σ : MonadMorphism M₁ M₂) :
    comp (comp ρ τ) σ = comp ρ (comp τ σ) := by
  cases ρ; cases τ; cases σ
  rfl

/-- A surjective monad morphism from a commutative strong monad forces the target monad
to be commutative as well. -/
theorem preserves_commutative_of_surjective {M₁ M₂ : StrongMonad}
    (σ : MonadMorphism M₁ M₂) (hcomm : IsCommutative M₁)
    (hsurj : ∀ {A : Type} (y : M₂.T A), ∃ x : M₁.T A, σ.app x = y) :
    IsCommutative M₂ := by
  intro A B y₁ y₂
  obtain ⟨x₁, rfl⟩ := hsurj y₁
  obtain ⟨x₂, rfl⟩ := hsurj y₂
  rw [← σ.map_dstL, ← σ.map_dstR, hcomm x₁ x₂]

end MonadMorphism

/-- A monad transformer (Moggi 1991, Section 4; Liang–Hudak–Jones): an endomap on strong monads
equipped with a lawful `lift` monad morphism `M → transform M` for every base monad `M`. -/
structure MonadTransformer where
  -- Action on strong monads.
  transform : StrongMonad → StrongMonad
  -- Canonical lifting monad morphism `M → transform M` preserving `η` and `bind`.
  lift : (M : StrongMonad) → MonadMorphism M (transform M)

/-- Identity monad transformer `IdT M = M`. -/
def MonadTransformer.id : MonadTransformer where
  transform M := M
  lift M := MonadMorphism.id M

/-- Composition of two monad transformers `(T₂ ∘ T₁) M = T₂ (T₁ M)`. -/
def MonadTransformer.comp (T₂ T₁ : MonadTransformer) : MonadTransformer where
  transform M := T₂.transform (T₁.transform M)
  lift M := MonadMorphism.comp (T₂.lift (T₁.transform M)) (T₁.lift M)

/-! ## Section 6: Flagship Theorem 1 Summary -/

/-- **Flagship Theorem 1 (Moggi 1991 Kleisli-Triple ↔ Strong-Monad Equivalence, Kleisli
Adjunction, and Commutativity Characterization):**
Collects the core categorical theorems of Moggi 1991 (§1 & §3) on `Type`:
1. Exact round-trip equivalence between `KleisliTriple` and `TypeMonad`.
2. Exact round-trip equivalence between `KleisliTriple` and `StrongMonad` (with unique tensorial
   strength on `Type`).
3. Every `KleisliTriple` induces a verified Kleisli category and canonical adjunction `F_T ⊣ U_T`
   recovering `kleisliToMonad K`.
4. Exact characterization of commutative strong monads (`dstL = dstR`) as unrestricted
   `bind`-commutativity. -/
theorem moggi91_kleisli_strong_monad_equivalence :
    (∀ K : KleisliTriple, monadToKleisli (kleisliToMonad K) = K) ∧
    (∀ M : TypeMonad, kleisliToMonad (monadToKleisli M) = M) ∧
    (∀ K : KleisliTriple, strongToKleisli (kleisliToStrong K) = K) ∧
    (∀ M : StrongMonad, kleisliToStrong (strongToKleisli M) = M) ∧
    (∀ (M : StrongMonad) {A B : Type} (a : A) (m : M.T B),
      M.strength (a, m) = M.map (fun b => (a, b)) m) ∧
    (∀ K : KleisliTriple, Nonempty (KleisliCat K) ∧ Nonempty (KleisliAdjunction K)) ∧
    (∀ M : StrongMonad,
      IsCommutative M ↔
        ∀ {A B C : Type} (m₁ : M.T A) (m₂ : M.T B) (f : A → B → M.T C),
          M.bind m₁ (fun a => M.bind m₂ (fun b => f a b)) =
            M.bind m₂ (fun b => M.bind m₁ (fun a => f a b))) :=
  ⟨monadToKleisli_kleisliToMonad,
   kleisliToMonad_monadToKleisli,
   strongToKleisli_kleisliToStrong,
   kleisliToStrong_strongToKleisli,
   fun M {_ _} a m => M.strength_unique a m,
   fun K => ⟨⟨mkKleisliCat K⟩, ⟨mkKleisliAdjunction K⟩⟩,
   isCommutative_iff_bind_comm⟩

end PNP.Moggi91
