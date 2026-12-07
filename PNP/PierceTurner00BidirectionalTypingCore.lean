/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Bidirectional Typing with `Top`/`Bot` Subtyping (Pierce & Turner 2000, §2)

This module formalizes the core bidirectional type system of Benjamin C. Pierce and
David N. Turner, *Local type inference* (*ACM Transactions on Programming Languages and
Systems* 22(1):1–44, January 2000, `doi:10.1145/345099.345100`), together with a concrete
impredicative polymorphic type language with `Top` and `Bot` subtyping, declarative typing,
and a verified executable bidirectional type checker.

## Main Components

1. **Types & `Top`/`Bot` Subtyping (`Ty`, `Sub`, `subDec`):**
   - `Ty` models `top`, `bot`, `nat`, `bool`, de Bruijn type variables `tvar`, function
     types `arr`, and impredicative universal quantification `all`.
   - `Sub S T` is proved reflexive (`Sub.refl`), transitive (`Sub.trans`), antisymmetric
     (`Sub.antisymm`), preserved under arbitrary type substitution (`Sub.subst`), and
     exactly decided by `subDec` (`subDec_iff`).
2. **Surface & Erased Expressions (`SExpr`, `Expr`, `erase`, `toSurface`):**
   - `SExpr` represents partially annotated surface terms: variables, literals,
     unannotated abstractions (`lamUnann`, checkable only), domain-annotated abstractions
     (`lamAnn`, synthesizable), function applications (`app`), type abstractions (`tlam`),
     explicit type applications (`tapp`), unannotated polymorphic applications (`polyApp`,
     wired to local type-argument synthesis in
     `PNP.PierceTurner00SoundnessCompletenessTheorem`), and type ascriptions (`ascr`).
   - `Expr` represents the erased target language for the declarative type system
     `DeclType`.
3. **Bidirectional Typing (`Synth`, `Check`) and Flagship Theorem 1 (`pt00_bidir_flagship`):**
   - **Soundness (`pt00_bidir_sound`):** every bidirectional synthesis or checking derivation
     validates declarative typing `DeclType Γ (erase e) T`.
   - **Completeness for Normal Forms (`pt00_bidir_complete_nf`):** every declarative typing
     of a β-normal term `e` is accepted by `Check Γ (toSurface e) T` with zero `λ`-binder
     annotations, and every neutral term synthesizes a principal subtype of `T`.
   - **Executable Decidability (`bidirSynth_iff_synth`, `bidirCheck_iff_check`):** the
     structurally terminating checkers `bidirSynth` and `bidirCheck` are proved sound and
     complete with respect to `Synth` and `Check`.

## Prior-Art Credit

Bidirectional type checking and local type inference were introduced by Pierce and Turner
(POPL 1998; TOPLAS 2000, `doi:10.1145/345099.345100`), extended by Odersky, Zenger, and
Zenger (2001, Colored Local Type Inference), and surveyed systematically by Dunfield and
Krishnaswami (2021, *Bidirectional Typing*). Prior interactive theorem prover mechanizations
of bidirectional typing and `F_<:` subtyping exist in Coq, Agda, and Lean.
-/

namespace PNP.PierceTurner00BidirectionalTypingCore

/-! ## Section 1: Types and `Top`/`Bot` Subtyping -/

/-- Types of the polymorphic language with `Top` and `Bot` subtyping, using de Bruijn
indices for type variables bound by `all`. -/
inductive Ty : Type where
  -- Top supertype `⊤`, supertype of every type.
  | top : Ty
  -- Bottom subtype `⊥`, subtype of every type.
  | bot : Ty
  -- Natural-number base type.
  | nat : Ty
  -- Boolean base type.
  | bool : Ty
  -- Type variable identified by a de Bruijn index.
  | tvar : Nat → Ty
  -- Function type `S → T` (contravariant in `S`, covariant in `T`).
  | arr : Ty → Ty → Ty
  -- Universal quantification `∀X. T` binding index `0` inside `T`.
  | all : Ty → Ty
  deriving DecidableEq, Repr

/-- Algorithmic structural subtyping `S <: T` with `Bot <: T <: Top`, contravariant
function domains, covariant codomains, and covariant universal bodies. -/
inductive Sub : Ty → Ty → Prop where
  -- `⊥ <: T` for every type `T`.
  | bot (T : Ty) : Sub .bot T
  -- `S <: ⊤` for every type `S`.
  | top (S : Ty) : Sub S .top
  -- Reflexivity on `Nat`.
  | nat : Sub .nat .nat
  -- Reflexivity on `Bool`.
  | bool : Sub .bool .bool
  -- Reflexivity on type variables.
  | tvar (n : Nat) : Sub (.tvar n) (.tvar n)
  -- Function subtyping: contravariant in domain, covariant in codomain.
  | arr {S₁ S₂ T₁ T₂ : Ty} : Sub T₁ S₁ → Sub S₂ T₂ → Sub (.arr S₁ S₂) (.arr T₁ T₂)
  -- Universal quantifier subtyping (covariant in the quantified body).
  | all {S T : Ty} : Sub S T → Sub (.all S) (.all T)

/-- Reflexivity of `Sub`. -/
theorem Sub.refl : ∀ T : Ty, Sub T T
  | .top => .top .top
  | .bot => .bot .bot
  | .nat => .nat
  | .bool => .bool
  | .tvar n => .tvar n
  | .arr A B => .arr (Sub.refl A) (Sub.refl B)
  | .all B => .all (Sub.refl B)

/-- Transitivity of `Sub`. -/
theorem Sub.trans : ∀ {S T U : Ty}, Sub S T → Sub T U → Sub S U
  | _, _, U, .bot _, _ => .bot U
  | _, _, _, .top _, h₂ => by
    cases h₂ with
    | top => exact .top _
  | _, _, _, .nat, h₂ => by
    cases h₂ with
    | top => exact .top .nat
    | nat => exact .nat
  | _, _, _, .bool, h₂ => by
    cases h₂ with
    | top => exact .top .bool
    | bool => exact .bool
  | _, _, _, .tvar n, h₂ => by
    cases h₂ with
    | top => exact .top (.tvar n)
    | tvar => exact .tvar n
  | .arr _ _, .arr _ _, _, .arr hdom₁ hcod₁, h₂ => by
    cases h₂ with
    | top => exact .top _
    | arr hdom₂ hcod₂ =>
      exact .arr (Sub.trans hdom₂ hdom₁) (Sub.trans hcod₁ hcod₂)
  | .all _, .all _, _, .all hbody₁, h₂ => by
    cases h₂ with
    | top => exact .top _
    | all hbody₂ => exact .all (Sub.trans hbody₁ hbody₂)
termination_by S T U _ _ => sizeOf S + sizeOf T + sizeOf U

/-- Antisymmetry of `Sub`: mutual subtyping implies syntactic equality of types. -/
theorem Sub.antisymm {S T : Ty} (h₁ : Sub S T) (h₂ : Sub T S) : S = T := by
  induction h₁ with
  | bot _ =>
    cases h₂ with
    | bot => rfl
  | top _ =>
    cases h₂ with
    | top => rfl
  | nat => rfl
  | bool => rfl
  | tvar _ => rfl
  | arr hdom hcod ihdom ihcod =>
    cases h₂ with
    | arr hdom₂ hcod₂ =>
      rw [ihdom hdom₂, ihcod hcod₂]
  | all hbody ih =>
    cases h₂ with
    | all hbody₂ =>
      rw [ih hbody₂]

/-- Structurally recursive directional subtyping decider: `dir = true` decides `Sub S T`,
and `dir = false` decides `Sub T S`. -/
def subDecDir (dir : Bool) : Ty → Ty → Bool
  | .bot, T => if dir then true else T == .bot
  | .top, T => if dir then T == .top else true
  | .nat, T =>
    match T with
    | .nat => true
    | .top => dir
    | .bot => !dir
    | _ => false
  | .bool, T =>
    match T with
    | .bool => true
    | .top => dir
    | .bot => !dir
    | _ => false
  | .tvar m, T =>
    match T with
    | .tvar n => m == n
    | .top => dir
    | .bot => !dir
    | _ => false
  | .arr S₁ S₂, T =>
    match T with
    | .arr T₁ T₂ => subDecDir (!dir) S₁ T₁ && subDecDir dir S₂ T₂
    | .top => dir
    | .bot => !dir
    | _ => false
  | .all S, T =>
    match T with
    | .all T' => subDecDir dir S T'
    | .top => dir
    | .bot => !dir
    | _ => false

/-- Executable, structurally recursive decision procedure for `Sub S T`. -/
def subDec (S T : Ty) : Bool :=
  subDecDir true S T

/-- Exact soundness and completeness of `subDecDir` in both directions. -/
private theorem subDecDir_iff :
    ∀ (S T : Ty),
      (subDecDir true S T = true ↔ Sub S T) ∧
      (subDecDir false S T = true ↔ Sub T S)
  | .bot, T => by
    constructor
    · simp [subDecDir, Sub.bot]
    · simp only [subDecDir, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      exact ⟨fun h => by subst h; exact .bot .bot, fun h => by cases h; rfl⟩
  | .top, T => by
    constructor
    · simp only [subDecDir, ↓reduceIte, beq_iff_eq]
      exact ⟨fun h => by subst h; exact .top .top, fun h => by cases h; rfl⟩
    · simp [subDecDir, Sub.top]
  | .nat, T => by
    cases T <;> simp only [subDecDir, Bool.not_true, Bool.not_false]
    all_goals constructor
    all_goals first
      | exact ⟨fun _ => .top _, fun _ => trivial⟩
      | exact ⟨fun _ => .bot _, fun _ => trivial⟩
      | exact ⟨fun _ => .nat, fun _ => trivial⟩
      | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .bool, T => by
    cases T <;> simp only [subDecDir, Bool.not_true, Bool.not_false]
    all_goals constructor
    all_goals first
      | exact ⟨fun _ => .top _, fun _ => trivial⟩
      | exact ⟨fun _ => .bot _, fun _ => trivial⟩
      | exact ⟨fun _ => .bool, fun _ => trivial⟩
      | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .tvar m, T => by
    cases T with
    | tvar n =>
      simp only [subDecDir, beq_iff_eq]
      exact ⟨⟨fun h => by subst h; exact .tvar m, fun h => by cases h; rfl⟩,
             ⟨fun h => by subst h; exact .tvar m, fun h => by cases h; rfl⟩⟩
    | top =>
      simp only [subDecDir]
      exact ⟨⟨fun _ => .top _, fun _ => trivial⟩,
             ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    | bot =>
      simp only [subDecDir, Bool.not_true, Bool.not_false]
      exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩,
             ⟨fun _ => .bot _, fun _ => trivial⟩⟩
    | nat | bool | arr _ _ | all _ =>
      simp only [subDecDir]
      exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩,
             ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  | .arr S₁ S₂, T => by
    have ih₁ := subDecDir_iff S₁
    have ih₂ := subDecDir_iff S₂
    cases T with
    | arr T₁ T₂ =>
      simp only [subDecDir, Bool.not_true, Bool.not_false, Bool.and_eq_true,
        (ih₁ T₁).1, (ih₁ T₁).2, (ih₂ T₂).1, (ih₂ T₂).2]
      exact ⟨⟨fun ⟨h₁, h₂⟩ => .arr h₁ h₂, fun h => by cases h with | arr h₁ h₂ => exact ⟨h₁, h₂⟩⟩,
             ⟨fun ⟨h₁, h₂⟩ => .arr h₁ h₂, fun h => by cases h with | arr h₁ h₂ => exact ⟨h₁, h₂⟩⟩⟩
    | top =>
      simp only [subDecDir]
      exact ⟨⟨fun _ => .top _, fun _ => trivial⟩,
             ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    | bot =>
      simp only [subDecDir, Bool.not_true, Bool.not_false]
      exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩,
             ⟨fun _ => .bot _, fun _ => trivial⟩⟩
    | nat | bool | tvar _ | all _ =>
      simp only [subDecDir]
      exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩,
             ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  | .all S, T => by
    have ih := subDecDir_iff S
    cases T with
    | all T' =>
      simp only [subDecDir, (ih T').1, (ih T').2]
      exact ⟨⟨fun h => .all h, fun h => by cases h with | all h => exact h⟩,
             ⟨fun h => .all h, fun h => by cases h with | all h => exact h⟩⟩
    | top =>
      simp only [subDecDir]
      exact ⟨⟨fun _ => .top _, fun _ => trivial⟩,
             ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    | bot =>
      simp only [subDecDir, Bool.not_true, Bool.not_false]
      exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩,
             ⟨fun _ => .bot _, fun _ => trivial⟩⟩
    | nat | bool | tvar _ | arr _ _ =>
      simp only [subDecDir]
      exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩,
             ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩

/-- Exact soundness and completeness of `subDec` with respect to `Sub`. -/
theorem subDec_iff (S T : Ty) : subDec S T = true ↔ Sub S T :=
  (subDecDir_iff S T).1

/-- Decidability instance for `Sub S T`, backed by `subDec`. -/
instance instDecidableSub (S T : Ty) : Decidable (Sub S T) :=
  decidable_of_iff (subDec S T = true) (subDec_iff S T)

/-- Inversion lemma for `Sub S (.arr A B)`: either `S = .bot` or `S = .arr A' B'`. -/
theorem sub_arr_inv {S A B : Ty} (h : Sub S (.arr A B)) :
    S = .bot ∨ ∃ A' B', S = .arr A' B' ∧ Sub A A' ∧ Sub B' B := by
  cases h with
  | bot => exact Or.inl rfl
  | arr h₁ h₂ => exact Or.inr ⟨_, _, rfl, h₁, h₂⟩

/-- Inversion lemma for `Sub S (.all B)`: either `S = .bot` or `S = .all B'`. -/
theorem sub_all_inv {S B : Ty} (h : Sub S (.all B)) :
    S = .bot ∨ ∃ B', S = .all B' ∧ Sub B' B := by
  cases h with
  | bot => exact Or.inl rfl
  | all h₁ => exact Or.inr ⟨_, rfl, h₁⟩

/-- Inversion lemma for `Sub S .bot`: only `.bot` is a subtype of `.bot`. -/
theorem sub_bot_inv {S : Ty} (h : Sub S .bot) : S = .bot := by
  cases h; rfl

/-- Inversion lemma for `Sub .top T`: only `.top` is a supertype of `.top`. -/
theorem top_sub_inv {T : Ty} (h : Sub .top T) : T = .top := by
  cases h; rfl

/-! ## Section 2: Type Renaming, Shifting, Unshifting, and Parallel Substitution -/

/-- Lifts a type-variable renaming under one `all` binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Applies a de Bruijn renaming `ρ` to every free type variable of `T`. -/
def renTy (ρ : Nat → Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .nat => .nat
  | .bool => .bool
  | .tvar n => .tvar (ρ n)
  | .arr A B => .arr (renTy ρ A) (renTy ρ B)
  | .all B => .all (renTy (liftRen ρ) B)

/-- Shifts de Bruijn type variables `≥ c` upward by `d`. -/
def shiftTy (d c : Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .nat => .nat
  | .bool => .bool
  | .tvar n => if n < c then .tvar n else .tvar (n + d)
  | .arr A B => .arr (shiftTy d c A) (shiftTy d c B)
  | .all B => .all (shiftTy d (c + 1) B)

/-- Shifts de Bruijn type variables `> c` downward by `1` (left inverse of `shiftTy 1 c`
on types avoiding index `c`). -/
def unshiftTy (c : Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .nat => .nat
  | .bool => .bool
  | .tvar n => if n ≤ c then .tvar n else .tvar (n - 1)
  | .arr A B => .arr (unshiftTy c A) (unshiftTy c B)
  | .all B => .all (unshiftTy (c + 1) B)

/-- Shifts de Bruijn type variables `≥ c + k` downward by `k` (left inverse of `shiftTy k c`
on types avoiding indices `[c, c + k)`). -/
def unshiftTyN (k c : Nat) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .nat => .nat
  | .bool => .bool
  | .tvar n => if n < c + k then .tvar n else .tvar (n - k)
  | .arr A B => .arr (unshiftTyN k c A) (unshiftTyN k c B)
  | .all B => .all (unshiftTyN k (c + 1) B)

/-- Lifts a parallel type substitution under one `all` binder. -/
def liftSubst (σ : Nat → Ty) : Nat → Ty
  | 0 => .tvar 0
  | n + 1 => shiftTy 1 0 (σ n)

/-- Applies a parallel type substitution `σ` to a type `T`. -/
def substTy (σ : Nat → Ty) : Ty → Ty
  | .top => .top
  | .bot => .bot
  | .nat => .nat
  | .bool => .bool
  | .tvar n => σ n
  | .arr A B => .arr (substTy σ A) (substTy σ B)
  | .all B => .all (substTy (liftSubst σ) B)

/-- Single-variable substitution map replacing index `0` with `U` and decrementing `n + 1`. -/
def instSubst (U : Ty) : Nat → Ty
  | 0 => U
  | n + 1 => .tvar n

/-- Instantiates the outermost `all`-bound type variable in `B` with type `U`. -/
def instTy (B U : Ty) : Ty :=
  substTy (instSubst U) B

/-- Builds `k` nested universal quantifiers `∀^k. T`. -/
def allN : Nat → Ty → Ty
  | 0, T => T
  | k + 1, T => .all (allN k T)

/-- Builds a curried multi-argument function type `S₁ → ... → Sₘ → R`. -/
def arrN : List Ty → Ty → Ty
  | [], R => R
  | S :: Ss, R => .arr S (arrN Ss R)

/-- Simultaneous instantiation map for `k = Us.length` outermost bound type variables:
index `i < Us.length` maps to `Us[i]`, and `i ≥ Us.length` shifts down by `Us.length`. -/
def instSubstN (Us : List Ty) : Nat → Ty :=
  fun n =>
    match Us[n]? with
    | some U => U
    | none => .tvar (n - Us.length)

/-- Instantiates the `Us.length` outermost `all`-bound type variables in `T` with `Us`. -/
def instTyN (Us : List Ty) (T : Ty) : Ty :=
  substTy (instSubstN Us) T

/-- Shifts all types in a term typing context `Γ` upward by `d` at cutoff `c`. -/
def shiftCtx (d c : Nat) (Γ : List Ty) : List Ty :=
  Γ.map (shiftTy d c)

/-- Extensionality for `renTy`. -/
theorem renTy_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ T : Ty, renTy ρ₁ T = renTy ρ₂ T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => by simp [renTy, h n]
  | .arr A B => by simp [renTy, renTy_ext h A, renTy_ext h B]
  | .all B => by
    simp only [renTy]
    congr 1
    apply renTy_ext
    intro n
    cases n with
    | zero => rfl
    | succ k => simp [liftRen, h k]

/-- Composition of renamings on `Ty`. -/
theorem renTy_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ T : Ty, renTy ρ₁ (renTy ρ₂ T) = renTy (fun n => ρ₁ (ρ₂ n)) T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar _ => rfl
  | .arr A B => by simp [renTy, renTy_comp ρ₁ ρ₂ A, renTy_comp ρ₁ ρ₂ B]
  | .all B => by
    simp only [renTy, renTy_comp (liftRen ρ₁) (liftRen ρ₂) B]
    congr 1
    apply renTy_ext
    intro n
    cases n with
    | zero => rfl
    | succ k => rfl

/-- Expressing `shiftTy d c` via `renTy`. -/
theorem shiftTy_eq_renTy (d c : Nat) :
    ∀ T : Ty, shiftTy d c T = renTy (fun n => if n < c then n else n + d) T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => by
    simp only [shiftTy, renTy]
    split <;> rfl
  | .arr A B => by simp [shiftTy, renTy, shiftTy_eq_renTy d c A, shiftTy_eq_renTy d c B]
  | .all B => by
    simp only [shiftTy, renTy, shiftTy_eq_renTy d (c + 1) B]
    congr 1
    apply renTy_ext
    intro n
    cases n with
    | zero => simp [liftRen]
    | succ k =>
      simp only [liftRen]
      by_cases h : k < c
      · have h' : k + 1 < c + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ (k + 1 < c + 1) := by omega
        simp [h, h', Nat.add_right_comm]

/-- Shifting by `0` is the identity on `Ty`. -/
theorem shiftTy_zero (c : Nat) : ∀ T : Ty, shiftTy 0 c T = T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => by
    simp only [shiftTy]
    split <;> simp
  | .arr A B => by simp [shiftTy, shiftTy_zero c A, shiftTy_zero c B]
  | .all B => by simp [shiftTy, shiftTy_zero (c + 1) B]

/-- Shifting by `d₁` then `d₂` at the same cutoff `c` equals shifting by `d₁ + d₂`. -/
theorem shiftTy_add (d₁ d₂ c : Nat) :
    ∀ T : Ty, shiftTy d₂ c (shiftTy d₁ c T) = shiftTy (d₁ + d₂) c T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => by
    by_cases h : n < c
    · simp [shiftTy, h]
    · have h' : ¬ (n + d₁ < c) := by omega
      simp [shiftTy, h, h', Nat.add_assoc]
  | .arr A B => by simp [shiftTy, shiftTy_add d₁ d₂ c A, shiftTy_add d₁ d₂ c B]
  | .all B => by simp [shiftTy, shiftTy_add d₁ d₂ (c + 1) B]

/-- `unshiftTy c` is a left inverse of `shiftTy 1 c`. -/
theorem unshiftTy_shiftTy (c : Nat) : ∀ T : Ty, unshiftTy c (shiftTy 1 c T) = T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => by
    by_cases h : n < c
    · have hle : n ≤ c := Nat.le_of_lt h
      simp [shiftTy, unshiftTy, h, hle]
    · have hgt : ¬ (n + 1 ≤ c) := by omega
      simp [shiftTy, unshiftTy, h, hgt]
  | .arr A B => by simp [shiftTy, unshiftTy, unshiftTy_shiftTy c A, unshiftTy_shiftTy c B]
  | .all B => by simp [shiftTy, unshiftTy, unshiftTy_shiftTy (c + 1) B]

/-- `unshiftTyN k c` is a left inverse of `shiftTy k c`. -/
theorem unshiftTyN_shiftTy (k c : Nat) : ∀ T : Ty, unshiftTyN k c (shiftTy k c T) = T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => by
    by_cases h : n < c
    · have hlt : n < c + k := by omega
      simp [shiftTy, unshiftTyN, h, hlt]
    · have hge : ¬ (n + k < c + k) := by omega
      simp [shiftTy, unshiftTyN, h, hge]
  | .arr A B => by simp [shiftTy, unshiftTyN, unshiftTyN_shiftTy k c A, unshiftTyN_shiftTy k c B]
  | .all B => by simp [shiftTy, unshiftTyN, unshiftTyN_shiftTy k (c + 1) B]

/-- Extensionality for `substTy`: pointwise equal substitutions yield equal types. -/
theorem substTy_ext {σ τ : Nat → Ty} (h : ∀ n, σ n = τ n) :
    ∀ T : Ty, substTy σ T = substTy τ T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar n => h n
  | .arr A B => by simp [substTy, substTy_ext h A, substTy_ext h B]
  | .all B => by
    simp only [substTy]
    congr 1
    apply substTy_ext
    intro n
    cases n with
    | zero => rfl
    | succ k => simp [liftSubst, h k]

/-- Lifting the identity substitution `Ty.tvar` yields `Ty.tvar`. -/
theorem liftSubst_tvar : ∀ n, liftSubst Ty.tvar n = Ty.tvar n
  | 0 => rfl
  | n + 1 => by simp [liftSubst, shiftTy]

/-- Substituting the identity map `Ty.tvar` leaves every type unchanged. -/
theorem substTy_id : ∀ T : Ty, substTy Ty.tvar T = T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar _ => rfl
  | .arr A B => by simp [substTy, substTy_id A, substTy_id B]
  | .all B => by
    simp only [substTy]
    rw [substTy_ext liftSubst_tvar B, substTy_id B]

/-- Substitution after renaming equals substitution composed with the renaming. -/
theorem substTy_renTy (σ : Nat → Ty) (ρ : Nat → Nat) :
    ∀ T : Ty, substTy σ (renTy ρ T) = substTy (fun n => σ (ρ n)) T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar _ => rfl
  | .arr A B => by simp [renTy, substTy, substTy_renTy σ ρ A, substTy_renTy σ ρ B]
  | .all B => by
    simp only [renTy, substTy, substTy_renTy (liftSubst σ) (liftRen ρ) B]
    congr 1
    apply substTy_ext
    intro n
    cases n with
    | zero => rfl
    | succ k => rfl

/-- Renaming after substitution pushes the renaming into the substitution image. -/
theorem renTy_substTy (ρ : Nat → Nat) (σ : Nat → Ty) :
    ∀ T : Ty, renTy ρ (substTy σ T) = substTy (fun n => renTy ρ (σ n)) T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar _ => rfl
  | .arr A B => by simp [renTy, substTy, renTy_substTy ρ σ A, renTy_substTy ρ σ B]
  | .all B => by
    simp only [renTy, substTy, renTy_substTy (liftRen ρ) (liftSubst σ) B]
    congr 1
    apply substTy_ext
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst, shiftTy_eq_renTy 1 0, renTy_comp]
      apply renTy_ext
      intro m
      simp [liftRen]

/-- Composition of two parallel type substitutions. -/
theorem substTy_comp (σ τ : Nat → Ty) :
    ∀ T : Ty, substTy σ (substTy τ T) = substTy (fun n => substTy σ (τ n)) T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar _ => rfl
  | .arr A B => by simp [substTy, substTy_comp σ τ A, substTy_comp σ τ B]
  | .all B => by
    simp only [substTy, substTy_comp (liftSubst σ) (liftSubst τ) B]
    congr 1
    apply substTy_ext
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst, shiftTy_eq_renTy 1 0, substTy_renTy, renTy_substTy]
      apply substTy_ext
      intro m
      rfl

/-- Substituting a lifted map into a shifted type commutes with `shiftTy 1 0`. -/
theorem substTy_lift_shift (σ : Nat → Ty) (T : Ty) :
    substTy (liftSubst σ) (shiftTy 1 0 T) = shiftTy 1 0 (substTy σ T) := by
  rw [shiftTy_eq_renTy 1 0, substTy_renTy, shiftTy_eq_renTy 1 0, renTy_substTy]
  apply substTy_ext
  intro n
  simp [liftSubst, shiftTy_eq_renTy 1 0]

/-- Substitution commutes with outermost type instantiation `instTy`. -/
theorem substTy_instTy (σ : Nat → Ty) (B U : Ty) :
    substTy σ (instTy B U) = instTy (substTy (liftSubst σ) B) (substTy σ U) := by
  unfold instTy
  rw [substTy_comp, substTy_comp]
  apply substTy_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, instSubst, shiftTy_eq_renTy 1 0, substTy_renTy]
    exact (substTy_id (σ k)).symm

/-- Subtyping is preserved unconditionally under arbitrary parallel type substitutions. -/
theorem Sub.subst {S T : Ty} (σ : Nat → Ty) (h : Sub S T) :
    Sub (substTy σ S) (substTy σ T) := by
  induction h generalizing σ with
  | bot _ => exact .bot _
  | top _ => exact .top _
  | nat => exact .nat
  | bool => exact .bool
  | tvar n => exact Sub.refl (σ n)
  | arr _ _ ih₁ ih₂ => exact .arr (ih₁ σ) (ih₂ σ)
  | all _ ih => exact .all (ih (liftSubst σ))

/-- Subtyping is preserved under arbitrary type-variable renamings. -/
theorem Sub.ren {S T : Ty} (ρ : Nat → Nat) (h : Sub S T) :
    Sub (renTy ρ S) (renTy ρ T) := by
  induction h generalizing ρ with
  | bot _ => exact .bot _
  | top _ => exact .top _
  | nat => exact .nat
  | bool => exact .bool
  | tvar n => exact .tvar (ρ n)
  | arr _ _ ih₁ ih₂ => exact .arr (ih₁ ρ) (ih₂ ρ)
  | all _ ih => exact .all (ih (liftRen ρ))

/-- Subtyping is preserved under shifting. -/
theorem Sub.shift {S T : Ty} (d c : Nat) (h : Sub S T) :
    Sub (shiftTy d c S) (shiftTy d c T) := by
  rw [shiftTy_eq_renTy, shiftTy_eq_renTy]
  exact h.ren _

/-- Inversion for `Sub (.tvar a) (.tvar b)`: equal indices. -/
private theorem sub_tvar_eq {a b : Nat} (h : Sub (.tvar a) (.tvar b)) : a = b := by
  cases h
  rfl

/-- Shifting is order-reflecting on `Sub`. -/
theorem Sub.of_shift {d c : Nat} :
    ∀ {S T : Ty}, Sub (shiftTy d c S) (shiftTy d c T) → Sub S T
  | .bot, _, _ => .bot _
  | _, .top, _ => .top _
  | .nat, .nat, _ => .nat
  | .bool, .bool, _ => .bool
  | .tvar m, .tvar n, h => by
    simp only [shiftTy] at h
    by_cases hm : m < c <;> by_cases hn : n < c
    · simp only [hm, hn, ↓reduceIte] at h
      have hmn := sub_tvar_eq h
      subst hmn
      exact .tvar m
    · simp only [hm, hn, ↓reduceIte] at h
      have hmn := sub_tvar_eq h
      omega
    · simp only [hm, hn, ↓reduceIte] at h
      have hmn := sub_tvar_eq h
      omega
    · simp only [hm, hn, ↓reduceIte] at h
      have hmn := sub_tvar_eq h
      have heq : m = n := by omega
      subst heq
      exact .tvar m
  | .arr S₁ S₂, .arr T₁ T₂, h => by
    cases h with
    | arr h₁ h₂ => exact .arr (Sub.of_shift h₁) (Sub.of_shift h₂)
  | .all S, .all T, h => by
    cases h with
    | all h₁ => exact .all (Sub.of_shift h₁)
  | .top, .bot, h | .top, .nat, h | .top, .bool, h | .top, .tvar _, h
  | .top, .arr _ _, h | .top, .all _, h
  | .nat, .bot, h | .nat, .bool, h | .nat, .tvar _, h
  | .nat, .arr _ _, h | .nat, .all _, h
  | .bool, .bot, h | .bool, .nat, h | .bool, .tvar _, h
  | .bool, .arr _ _, h | .bool, .all _, h
  | .tvar _, .bot, h | .tvar _, .nat, h | .tvar _, .bool, h
  | .tvar _, .arr _ _, h | .tvar _, .all _, h
  | .arr _ _, .bot, h | .arr _ _, .nat, h | .arr _ _, .bool, h
  | .arr _ _, .tvar _, h | .arr _ _, .all _, h
  | .all _, .bot, h | .all _, .nat, h | .all _, .bool, h
  | .all _, .tvar _, h | .all _, .arr _ _, h => by
    simp only [shiftTy] at h
    try split at h
    all_goals cases h
termination_by S T _ => sizeOf S + sizeOf T

/-- Shifting is an exact order embedding with respect to `Sub`. -/
theorem Sub.shift_iff {d c : Nat} {S T : Ty} :
    Sub (shiftTy d c S) (shiftTy d c T) ↔ Sub S T :=
  ⟨Sub.of_shift, Sub.shift d c⟩

/-! ## Section 3: Surface Partially-Annotated Expressions & Erased Target Expressions -/

/-- Partially annotated surface expressions (Pierce & Turner 2000 §2–§3), using de Bruijn
indices for term variables. -/
inductive SExpr : Type where
  -- Term variable (de Bruijn index).
  | var : Nat → SExpr
  -- Natural number literal.
  | natLit : Nat → SExpr
  -- Boolean literal.
  | boolLit : Bool → SExpr
  -- Unannotated abstraction `λx. e` (checkable only, never synthesizable).
  | lamUnann : SExpr → SExpr
  -- Domain-annotated abstraction `λ(x : T). e` (synthesizable).
  | lamAnn : Ty → SExpr → SExpr
  -- Ordinary function application `e₁ e₂`.
  | app : SExpr → SExpr → SExpr
  -- Polymorphic type abstraction `Λ. e`.
  | tlam : SExpr → SExpr
  -- Explicit type application `e [U]`.
  | tapp : SExpr → Ty → SExpr
  -- Unannotated polymorphic application `f(e₁, ..., eₘ)` triggering local type-argument
  -- synthesis in the integrated system.
  | polyApp : SExpr → List SExpr → SExpr
  -- Explicit type ascription `(e : T)` bridging checking back to synthesis.
  | ascr : SExpr → Ty → SExpr
  deriving Repr

/-- Erased target expressions for the declarative polymorphic `F_<:` type system and CBV
operational semantics. -/
inductive Expr : Type where
  -- Term variable (de Bruijn index).
  | var : Nat → Expr
  -- Natural number literal.
  | natLit : Nat → Expr
  -- Boolean literal.
  | boolLit : Bool → Expr
  -- Unannotated lambda abstraction `λx. e`.
  | lam : Expr → Expr
  -- Function application `e₁ e₂`.
  | app : Expr → Expr → Expr
  -- Type abstraction `Λ. e`.
  | tlam : Expr → Expr
  -- Explicit type application `e [U]`.
  | tapp : Expr → Ty → Expr
  deriving DecidableEq, Repr

mutual
  /-- Erases surface type annotations (`lamAnn`, `ascr`) to produce an erased target `Expr`. -/
  def erase : SExpr → Expr
    | .var x => .var x
    | .natLit n => .natLit n
    | .boolLit b => .boolLit b
    | .lamUnann body => .lam (erase body)
    | .lamAnn _ body => .lam (erase body)
    | .app f a => .app (erase f) (erase a)
    | .tlam body => .tlam (erase body)
    | .tapp f U => .tapp (erase f) U
    | .polyApp f args => eraseArgs (erase f) args
    | .ascr e _ => erase e

  /-- Left-folds erased arguments onto a function head. -/
  def eraseArgs (acc : Expr) : List SExpr → Expr
    | [] => acc
    | a :: as => eraseArgs (.app acc (erase a)) as
end

/-- Embeds an erased `Expr` into `SExpr` with ZERO `λ`-binder annotations (`lamUnann`). -/
def toSurface : Expr → SExpr
  | .var x => .var x
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .lam body => .lamUnann (toSurface body)
  | .app f a => .app (toSurface f) (toSurface a)
  | .tlam body => .tlam (toSurface body)
  | .tapp f U => .tapp (toSurface f) U

/-- `erase` is an exact left inverse of `toSurface`. -/
theorem erase_toSurface : ∀ e : Expr, erase (toSurface e) = e
  | .var _ => rfl
  | .natLit _ => rfl
  | .boolLit _ => rfl
  | .lam body => by simp [toSurface, erase, erase_toSurface body]
  | .app f a => by simp [toSurface, erase, erase_toSurface f, erase_toSurface a]
  | .tlam body => by simp [toSurface, erase, erase_toSurface body]
  | .tapp f U => by simp [toSurface, erase, erase_toSurface f]

/-! ## Section 4: Declarative Polymorphic Type System with Subsumption -/

/-- Declarative typing judgment `Γ ⊢ e : T` with subsumption `d_sub`. -/
inductive DeclType : List Ty → Expr → Ty → Prop where
  -- Variable lookup in context `Γ`.
  | d_var {Γ : List Ty} {x : Nat} {T : Ty} :
      Γ[x]? = some T → DeclType Γ (.var x) T
  -- Natural literal typing.
  | d_nat {Γ : List Ty} (n : Nat) :
      DeclType Γ (.natLit n) .nat
  -- Boolean literal typing.
  | d_bool {Γ : List Ty} (b : Bool) :
      DeclType Γ (.boolLit b) .bool
  -- Lambda abstraction typing.
  | d_lam {Γ : List Ty} {body : Expr} {S T : Ty} :
      DeclType (S :: Γ) body T → DeclType Γ (.lam body) (.arr S T)
  -- Application typing.
  | d_app {Γ : List Ty} {f a : Expr} {S T : Ty} :
      DeclType Γ f (.arr S T) → DeclType Γ a S → DeclType Γ (.app f a) T
  -- Type abstraction typing (shifting outer context `Γ` under `all`).
  | d_tlam {Γ : List Ty} {body : Expr} {B : Ty} :
      DeclType (shiftCtx 1 0 Γ) body B → DeclType Γ (.tlam body) (.all B)
  -- Explicit type application typing.
  | d_tapp {Γ : List Ty} {f : Expr} {B U : Ty} :
      DeclType Γ f (.all B) → DeclType Γ (.tapp f U) (instTy B U)
  -- Declarative subsumption rule.
  | d_sub {Γ : List Ty} {e : Expr} {S T : Ty} :
      DeclType Γ e S → Sub S T → DeclType Γ e T

/-- Pointwise context subtyping `Γ' <: Γ`: every binding in `Γ'` is a subtype of the
corresponding binding in `Γ`. -/
inductive CtxSub : List Ty → List Ty → Prop where
  -- Empty contexts are related.
  | nil : CtxSub [] []
  -- Cons preserves pointwise subtyping.
  | cons {S T : Ty} {Γ' Γ : List Ty} : Sub S T → CtxSub Γ' Γ → CtxSub (S :: Γ') (T :: Γ)

/-- Reflexivity of pointwise context subtyping. -/
theorem CtxSub.refl : ∀ Γ : List Ty, CtxSub Γ Γ
  | [] => .nil
  | T :: Γ => .cons (Sub.refl T) (CtxSub.refl Γ)

/-- Context subtyping is preserved by `shiftCtx`. -/
theorem CtxSub.shift {Γ' Γ : List Ty} (d c : Nat) (h : CtxSub Γ' Γ) :
    CtxSub (shiftCtx d c Γ') (shiftCtx d c Γ) := by
  induction h with
  | nil => exact .nil
  | cons hst _ ih => exact .cons (hst.shift d c) ih

/-- Lookup under context subtyping yields a subtype of the original binding. -/
theorem CtxSub.lookup {Γ' Γ : List Ty} (h : CtxSub Γ' Γ) :
    ∀ {x : Nat} {T : Ty}, Γ[x]? = some T → ∃ S, Γ'[x]? = some S ∧ Sub S T := by
  induction h with
  | nil =>
    intro x T hx
    simp at hx
  | cons hst _ ih =>
    intro x T hx
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨_, rfl, hst⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      exact ih hx

/-- Contravariant context narrowing for `DeclType`: replacing bindings in `Γ` with
subtypes preserves all typing derivations. -/
theorem DeclType.narrow {Γ' Γ : List Ty} {e : Expr} {T : Ty}
    (hsub : CtxSub Γ' Γ) (h : DeclType Γ e T) : DeclType Γ' e T := by
  induction h generalizing Γ' with
  | d_var hx =>
    obtain ⟨S, hx', hST⟩ := hsub.lookup hx
    exact .d_sub (.d_var hx') hST
  | d_nat n => exact .d_nat n
  | d_bool b => exact .d_bool b
  | d_lam _ ih => exact .d_lam (ih (.cons (Sub.refl _) hsub))
  | d_app _ _ ih₁ ih₂ => exact .d_app (ih₁ hsub) (ih₂ hsub)
  | d_tlam _ ih => exact .d_tlam (ih (hsub.shift 1 0))
  | d_tapp _ ih => exact .d_tapp (ih hsub)
  | d_sub _ hst ih => exact .d_sub (ih hsub) hst

/-- Inversion lemma for `DeclType` on variables. -/
theorem declType_var_inv {Γ : List Ty} {x : Nat} {T : Ty}
    (h : DeclType Γ (.var x) T) : ∃ S, Γ[x]? = some S ∧ Sub S T := by
  generalize he : Expr.var x = e at h
  induction h with
  | d_var hx =>
    cases he
    exact ⟨_, hx, Sub.refl _⟩
  | d_sub _ hst ih =>
    obtain ⟨S, hx, hS⟩ := ih he
    exact ⟨S, hx, hS.trans hst⟩
  | _ => cases he

/-- Inversion lemma for `DeclType` on natural literals. -/
theorem declType_nat_inv {Γ : List Ty} {n : Nat} {T : Ty}
    (h : DeclType Γ (.natLit n) T) : Sub .nat T := by
  generalize he : Expr.natLit n = e at h
  induction h with
  | d_nat => cases he; exact .nat
  | d_sub _ hst ih => exact (ih he).trans hst
  | _ => cases he

/-- Inversion lemma for `DeclType` on boolean literals. -/
theorem declType_bool_inv {Γ : List Ty} {b : Bool} {T : Ty}
    (h : DeclType Γ (.boolLit b) T) : Sub .bool T := by
  generalize he : Expr.boolLit b = e at h
  induction h with
  | d_bool => cases he; exact .bool
  | d_sub _ hst ih => exact (ih he).trans hst
  | _ => cases he

/-- Inversion lemma for `DeclType` on lambda abstractions. -/
theorem declType_lam_inv {Γ : List Ty} {body : Expr} {T : Ty}
    (h : DeclType Γ (.lam body) T) :
    ∃ A B, DeclType (A :: Γ) body B ∧ Sub (.arr A B) T := by
  generalize he : Expr.lam body = e at h
  induction h with
  | d_lam hbody =>
    cases he
    exact ⟨_, _, hbody, Sub.refl _⟩
  | d_sub _ hst ih =>
    obtain ⟨A, B, hbody, hsub⟩ := ih he
    exact ⟨A, B, hbody, hsub.trans hst⟩
  | _ => cases he

/-- Inversion lemma for `DeclType` on function applications. -/
theorem declType_app_inv {Γ : List Ty} {f a : Expr} {T : Ty}
    (h : DeclType Γ (.app f a) T) :
    ∃ A B, DeclType Γ f (.arr A B) ∧ DeclType Γ a A ∧ Sub B T := by
  generalize he : Expr.app f a = e at h
  induction h with
  | d_app hf ha =>
    cases he
    exact ⟨_, _, hf, ha, Sub.refl _⟩
  | d_sub _ hst ih =>
    obtain ⟨A, B, hf, ha, hsub⟩ := ih he
    exact ⟨A, B, hf, ha, hsub.trans hst⟩
  | _ => cases he

/-- Inversion lemma for `DeclType` on type abstractions. -/
theorem declType_tlam_inv {Γ : List Ty} {body : Expr} {T : Ty}
    (h : DeclType Γ (.tlam body) T) :
    ∃ B, DeclType (shiftCtx 1 0 Γ) body B ∧ Sub (.all B) T := by
  generalize he : Expr.tlam body = e at h
  induction h with
  | d_tlam hbody =>
    cases he
    exact ⟨_, hbody, Sub.refl _⟩
  | d_sub _ hst ih =>
    obtain ⟨B, hbody, hsub⟩ := ih he
    exact ⟨B, hbody, hsub.trans hst⟩
  | _ => cases he

/-- Inversion lemma for `DeclType` on explicit type applications. -/
theorem declType_tapp_inv {Γ : List Ty} {f : Expr} {U T : Ty}
    (h : DeclType Γ (.tapp f U) T) :
    ∃ B, DeclType Γ f (.all B) ∧ Sub (instTy B U) T := by
  generalize he : Expr.tapp f U = e at h
  induction h with
  | d_tapp hf =>
    cases he
    exact ⟨_, hf, Sub.refl _⟩
  | d_sub _ hst ih =>
    obtain ⟨B, hf, hsub⟩ := ih he
    exact ⟨B, hf, hsub.trans hst⟩
  | _ => cases he

/-! ## Section 5: Core Bidirectional Type System (`Synth` & `Check`) -/

mutual
  /-- Bidirectional type synthesis `Γ ⊢ e ⇒ T` (Pierce & Turner 2000 §2.2).
  Variables, literals, domain-annotated lambdas, applications, type abstractions,
  explicit type applications, and ascriptions synthesize; unannotated lambdas do not. -/
  inductive Synth : List Ty → SExpr → Ty → Prop where
    -- Synthesize a variable's type directly from `Γ`.
    | s_var {Γ : List Ty} {x : Nat} {T : Ty} :
        Γ[x]? = some T → Synth Γ (.var x) T
    -- Natural literals synthesize `Nat`.
    | s_nat {Γ : List Ty} (n : Nat) :
        Synth Γ (.natLit n) .nat
    -- Boolean literals synthesize `Bool`.
    | s_bool {Γ : List Ty} (b : Bool) :
        Synth Γ (.boolLit b) .bool
    -- Domain-annotated lambdas synthesize `S → T` when their body synthesizes `T`.
    | s_lamAnn {Γ : List Ty} {S T : Ty} {body : SExpr} :
        Synth (S :: Γ) body T → Synth Γ (.lamAnn S body) (.arr S T)
    -- Function application synthesizes `f ⇒ S → T` and checks `a ⇐ S`.
    | s_app {Γ : List Ty} {f a : SExpr} {S T : Ty} :
        Synth Γ f (.arr S T) → Check Γ a S → Synth Γ (.app f a) T
    -- Pierce–Turner `Bot` application rule: `f ⇒ ⊥` applied to `a ⇐ ⊤` synthesizes `⊥`.
    | s_app_bot {Γ : List Ty} {f a : SExpr} :
        Synth Γ f .bot → Check Γ a .top → Synth Γ (.app f a) .bot
    -- Type abstraction synthesizes `∀. B` when its body synthesizes `B`.
    | s_tlam {Γ : List Ty} {body : SExpr} {B : Ty} :
        Synth (shiftCtx 1 0 Γ) body B → Synth Γ (.tlam body) (.all B)
    -- Explicit type application instantiates `∀. B` with `U`.
    | s_tapp {Γ : List Ty} {f : SExpr} {B U : Ty} :
        Synth Γ f (.all B) → Synth Γ (.tapp f U) (instTy B U)
    -- Pierce–Turner `Bot` type-application rule: `f ⇒ ⊥` applied to `[U]` synthesizes `⊥`.
    | s_tapp_bot {Γ : List Ty} {f : SExpr} (U : Ty) :
        Synth Γ f .bot → Synth Γ (.tapp f U) .bot
    -- Type ascription checks `e ⇐ T` and synthesizes `T`.
    | s_ascr {Γ : List Ty} {e : SExpr} {T : Ty} :
        Check Γ e T → Synth Γ (.ascr e T) T

  /-- Bidirectional type checking `Γ ⊢ e ⇐ T` (Pierce & Turner 2000 §2.2).
  Propagates known arrow/universal/top expectations inward to unannotated introductions,
  and falls back to synthesis plus subsumption (`c_sub`). -/
  inductive Check : List Ty → SExpr → Ty → Prop where
    -- Check an unannotated lambda against `S → T` by pushing `S` into `Γ`.
    | c_lamUnann {Γ : List Ty} {body : SExpr} {S T : Ty} :
        Check (S :: Γ) body T → Check Γ (.lamUnann body) (.arr S T)
    -- Check an unannotated lambda against `⊤` using the most general parameter bound `⊥`.
    | c_lamUnann_top {Γ : List Ty} {body : SExpr} :
        Check (.bot :: Γ) body .top → Check Γ (.lamUnann body) .top
    -- Check a type abstraction against `∀. B`.
    | c_tlam {Γ : List Ty} {body : SExpr} {B : Ty} :
        Check (shiftCtx 1 0 Γ) body B → Check Γ (.tlam body) (.all B)
    -- Check a type abstraction against `⊤`.
    | c_tlam_top {Γ : List Ty} {body : SExpr} :
        Check (shiftCtx 1 0 Γ) body .top → Check Γ (.tlam body) .top
    -- Subsumption bridges checking to synthesis whenever `S <: T`.
    | c_sub {Γ : List Ty} {e : SExpr} {S T : Ty} :
        Synth Γ e S → Sub S T → Check Γ e T
end

/-- Uniqueness (determinism) of bidirectional synthesis: every expression synthesizes at
most one type in a given context. -/
theorem synth_unique {Γ : List Ty} {e : SExpr} {T₁ T₂ : Ty}
    (h₁ : Synth Γ e T₁) (h₂ : Synth Γ e T₂) : T₁ = T₂ := by
  exact Synth.rec
    (motive_1 := fun Γ e T₁ _ => ∀ {T₂}, Synth Γ e T₂ → T₁ = T₂)
    (motive_2 := fun _ _ _ _ => True)
    (fun hx _ h₂ => by
      cases h₂ with
      | s_var hx₂ => rw [hx] at hx₂; exact Option.some.inj hx₂)
    (fun _ _ h₂ => by cases h₂; rfl)
    (fun _ _ h₂ => by cases h₂; rfl)
    (fun _ ih _ h₂ => by cases h₂ with | s_lamAnn hb => rw [ih hb])
    (fun _ _ ih _ _ h₂ => by
      cases h₂ with
      | s_app hf₂ _ => cases ih hf₂; rfl
      | s_app_bot hf₂ _ => cases ih hf₂)
    (fun _ _ ih _ _ h₂ => by
      cases h₂ with
      | s_app hf₂ _ => cases ih hf₂
      | s_app_bot _ _ => rfl)
    (fun _ ih _ h₂ => by cases h₂ with | s_tlam hb => rw [ih hb])
    (fun _ ih _ h₂ => by
      cases h₂ with
      | s_tapp hf₂ => cases ih hf₂; rfl
      | s_tapp_bot _ hf₂ => cases ih hf₂)
    (fun _ _ ih _ h₂ => by
      cases h₂ with
      | s_tapp hf₂ => cases ih hf₂
      | s_tapp_bot _ _ => rfl)
    (fun _ _ _ h₂ => by cases h₂; rfl)
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ => trivial)
    h₁ h₂

/-! ## Section 6: Soundness and Normal-Form Completeness -/

/-- Mutual soundness helper connecting `Synth` and `Check` to `DeclType`. -/
theorem pt00_bidir_sound_mutual :
    (∀ {Γ : List Ty} {e : SExpr} {T : Ty}, Synth Γ e T → DeclType Γ (erase e) T) ∧
    (∀ {Γ : List Ty} {e : SExpr} {T : Ty}, Check Γ e T → DeclType Γ (erase e) T) := by
  refine ⟨?_, ?_⟩
  · intro Γ e T h
    exact Synth.rec (motive_1 := fun Γ e T _ => DeclType Γ (erase e) T)
      (motive_2 := fun Γ e T _ => DeclType Γ (erase e) T)
      (fun hx => .d_var hx)
      (fun n => .d_nat n)
      (fun b => .d_bool b)
      (fun _ ih => .d_lam ih)
      (fun _ _ ihf iha => .d_app ihf iha)
      (fun _ _ ihf iha => .d_app (.d_sub ihf (.bot (.arr .top .bot))) iha)
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_tapp ih)
      (fun U _ ih =>
        have h' : DeclType _ (.tapp (erase _) U) (instTy .bot U) :=
          .d_tapp (.d_sub ih (.bot (.all .bot)))
        h')
      (fun _ ih => ih)
      (fun _ ih => .d_lam ih)
      (fun _ ih => .d_sub (.d_lam ih) (.top _))
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_sub (.d_tlam ih) (.top _))
      (fun _ hsub ih => .d_sub ih hsub)
      h
  · intro Γ e T h
    exact Check.rec (motive_1 := fun Γ e T _ => DeclType Γ (erase e) T)
      (motive_2 := fun Γ e T _ => DeclType Γ (erase e) T)
      (fun hx => .d_var hx)
      (fun n => .d_nat n)
      (fun b => .d_bool b)
      (fun _ ih => .d_lam ih)
      (fun _ _ ihf iha => .d_app ihf iha)
      (fun _ _ ihf iha => .d_app (.d_sub ihf (.bot (.arr .top .bot))) iha)
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_tapp ih)
      (fun U _ ih =>
        have h' : DeclType _ (.tapp (erase _) U) (instTy .bot U) :=
          .d_tapp (.d_sub ih (.bot (.all .bot)))
        h')
      (fun _ ih => ih)
      (fun _ ih => .d_lam ih)
      (fun _ ih => .d_sub (.d_lam ih) (.top _))
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_sub (.d_tlam ih) (.top _))
      (fun _ hsub ih => .d_sub ih hsub)
      h

/-- **Bidirectional Soundness (`pt00_bidir_sound`):**
Every bidirectional synthesis or checking derivation validates declarative typing of the
erased expression. -/
theorem pt00_bidir_sound {Γ : List Ty} {e : SExpr} {T : Ty} :
    (Synth Γ e T → DeclType Γ (erase e) T) ∧
    (Check Γ e T → DeclType Γ (erase e) T) :=
  ⟨pt00_bidir_sound_mutual.1, pt00_bidir_sound_mutual.2⟩

mutual
  /-- Neutral (elimination-headed, β-redex-free) erased expressions. -/
  inductive Neutral : Expr → Prop where
    -- Variables are neutral.
    | var (x : Nat) : Neutral (.var x)
    -- Natural literals are neutral.
    | natLit (n : Nat) : Neutral (.natLit n)
    -- Boolean literals are neutral.
    | boolLit (b : Bool) : Neutral (.boolLit b)
    -- Application of a neutral head to a normal argument is neutral.
    | app {f a : Expr} : Neutral f → Normal a → Neutral (.app f a)
    -- Type application of a neutral head is neutral.
    | tapp {f : Expr} (U : Ty) : Neutral f → Neutral (.tapp f U)

  /-- β-normal (redex-free) erased expressions: neutrals and introductions of normal bodies. -/
  inductive Normal : Expr → Prop where
    -- Every neutral term is normal.
    | neut {e : Expr} : Neutral e → Normal e
    -- Lambda abstraction of a normal body is normal.
    | lam {body : Expr} : Normal body → Normal (.lam body)
    -- Type abstraction of a normal body is normal.
    | tlam {body : Expr} : Normal body → Normal (.tlam body)
end

/-- **Annotation-Preserving Completeness for β-Normal Forms (`pt00_bidir_complete_nf`):**
Every declarative typing of a β-normal term `e` is accepted by the bidirectional checker
`Check Γ (toSurface e) T` with **zero** `λ`-binder annotations, and every neutral term
synthesizes a subtype `S <: T`. -/
theorem pt00_bidir_complete_nf :
    (∀ {e : Expr}, Neutral e → ∀ {Γ : List Ty} {T : Ty},
      DeclType Γ e T → ∃ S, Synth Γ (toSurface e) S ∧ Sub S T) ∧
    (∀ {e : Expr}, Normal e → ∀ {Γ : List Ty} {T : Ty},
      DeclType Γ e T → Check Γ (toSurface e) T) := by
  refine ⟨?_, ?_⟩
  · intro e hne
    exact Neutral.rec
      (motive_1 := fun e _ => ∀ {Γ T}, DeclType Γ e T →
        ∃ S, Synth Γ (toSurface e) S ∧ Sub S T)
      (motive_2 := fun e _ => ∀ {Γ T}, DeclType Γ e T →
        Check Γ (toSurface e) T)
      (fun x Γ T hd => by
        obtain ⟨S, hx, hsub⟩ := declType_var_inv hd
        exact ⟨S, .s_var hx, hsub⟩)
      (fun n Γ T hd => ⟨.nat, .s_nat n, declType_nat_inv hd⟩)
      (fun b Γ T hd => ⟨.bool, .s_bool b, declType_bool_inv hd⟩)
      (fun _ _ ihf iha Γ T hd => by
        obtain ⟨A, B, hf, ha, hBT⟩ := declType_app_inv hd
        obtain ⟨Sf, hsf, hsubf⟩ := ihf hf
        rcases sub_arr_inv hsubf with rfl | ⟨A', B', rfl, hAA', hB'B⟩
        · have haTop : DeclType Γ _ .top := .d_sub ha (.top A)
          exact ⟨.bot, .s_app_bot hsf (iha haTop), .bot T⟩
        · have ha' : DeclType Γ _ A' := .d_sub ha hAA'
          exact ⟨B', .s_app hsf (iha ha'), hB'B.trans hBT⟩)
      (fun U _ ihf Γ T hd => by
        obtain ⟨B, hf, hBT⟩ := declType_tapp_inv hd
        obtain ⟨Sf, hsf, hsubf⟩ := ihf hf
        rcases sub_all_inv hsubf with rfl | ⟨B', rfl, hB'B⟩
        · exact ⟨.bot, .s_tapp_bot U hsf, .bot T⟩
        · exact ⟨instTy B' U, .s_tapp hsf, (hB'B.subst (instSubst U)).trans hBT⟩)
      (fun _ ih Γ T hd => by
        obtain ⟨S, hs, hsub⟩ := ih hd
        exact .c_sub hs hsub)
      (fun _ ih Γ T hd => by
        obtain ⟨A, B, hbody, hsub⟩ := declType_lam_inv hd
        cases hsub with
        | top =>
          have hnarrow : DeclType (.bot :: Γ) _ .top :=
            .d_sub (hbody.narrow (.cons (.bot A) (CtxSub.refl Γ))) (.top B)
          exact .c_lamUnann_top (ih hnarrow)
        | arr hdom hcod =>
          have hnarrow : DeclType (_ :: Γ) _ _ :=
            .d_sub (hbody.narrow (.cons hdom (CtxSub.refl Γ))) hcod
          exact .c_lamUnann (ih hnarrow))
      (fun _ ih Γ T hd => by
        obtain ⟨B, hbody, hsub⟩ := declType_tlam_inv hd
        cases hsub with
        | top =>
          exact .c_tlam_top (ih (.d_sub hbody (.top B)))
        | all hcod =>
          exact .c_tlam (ih (.d_sub hbody hcod)))
      hne
  · intro e hno
    exact Normal.rec
      (motive_1 := fun e _ => ∀ {Γ T}, DeclType Γ e T →
        ∃ S, Synth Γ (toSurface e) S ∧ Sub S T)
      (motive_2 := fun e _ => ∀ {Γ T}, DeclType Γ e T →
        Check Γ (toSurface e) T)
      (fun x Γ T hd => by
        obtain ⟨S, hx, hsub⟩ := declType_var_inv hd
        exact ⟨S, .s_var hx, hsub⟩)
      (fun n Γ T hd => ⟨.nat, .s_nat n, declType_nat_inv hd⟩)
      (fun b Γ T hd => ⟨.bool, .s_bool b, declType_bool_inv hd⟩)
      (fun _ _ ihf iha Γ T hd => by
        obtain ⟨A, B, hf, ha, hBT⟩ := declType_app_inv hd
        obtain ⟨Sf, hsf, hsubf⟩ := ihf hf
        rcases sub_arr_inv hsubf with rfl | ⟨A', B', rfl, hAA', hB'B⟩
        · have haTop : DeclType Γ _ .top := .d_sub ha (.top A)
          exact ⟨.bot, .s_app_bot hsf (iha haTop), .bot T⟩
        · have ha' : DeclType Γ _ A' := .d_sub ha hAA'
          exact ⟨B', .s_app hsf (iha ha'), hB'B.trans hBT⟩)
      (fun U _ ihf Γ T hd => by
        obtain ⟨B, hf, hBT⟩ := declType_tapp_inv hd
        obtain ⟨Sf, hsf, hsubf⟩ := ihf hf
        rcases sub_all_inv hsubf with rfl | ⟨B', rfl, hB'B⟩
        · exact ⟨.bot, .s_tapp_bot U hsf, .bot T⟩
        · exact ⟨instTy B' U, .s_tapp hsf, (hB'B.subst (instSubst U)).trans hBT⟩)
      (fun _ ih Γ T hd => by
        obtain ⟨S, hs, hsub⟩ := ih hd
        exact .c_sub hs hsub)
      (fun _ ih Γ T hd => by
        obtain ⟨A, B, hbody, hsub⟩ := declType_lam_inv hd
        cases hsub with
        | top =>
          have hnarrow : DeclType (.bot :: Γ) _ .top :=
            .d_sub (hbody.narrow (.cons (.bot A) (CtxSub.refl Γ))) (.top B)
          exact .c_lamUnann_top (ih hnarrow)
        | arr hdom hcod =>
          have hnarrow : DeclType (_ :: Γ) _ _ :=
            .d_sub (hbody.narrow (.cons hdom (CtxSub.refl Γ))) hcod
          exact .c_lamUnann (ih hnarrow))
      (fun _ ih Γ T hd => by
        obtain ⟨B, hbody, hsub⟩ := declType_tlam_inv hd
        cases hsub with
        | top =>
          exact .c_tlam_top (ih (.d_sub hbody (.top B)))
        | all hcod =>
          exact .c_tlam (ih (.d_sub hbody hcod)))
      hno

/-! ## Section 7: Executable Bidirectional Type Checker & Exact Decidability -/

/-- Structurally recursive combined bidirectional evaluator returning both the synthesis
result `Option Ty` and the checking predicate `Ty → Bool`. -/
def bidirEval (Γ : List Ty) : SExpr → Option Ty × (Ty → Bool)
  | .var x =>
    let s := Γ[x]?
    (s, fun T => match s with | some S => subDec S T | none => false)
  | .natLit _ => (some .nat, fun T => subDec .nat T)
  | .boolLit _ => (some .bool, fun T => subDec .bool T)
  | .lamUnann body =>
    (none, fun T => match T with
      | .arr dom cod => (bidirEval (dom :: Γ) body).2 cod
      | .top => (bidirEval (.bot :: Γ) body).2 .top
      | _ => false)
  | .lamAnn dom body =>
    let s := match (bidirEval (dom :: Γ) body).1 with
      | some cod => some (.arr dom cod)
      | none => none
    (s, fun T => match s with | some S => subDec S T | none => false)
  | .app f a =>
    let s := match (bidirEval Γ f).1 with
      | some (.arr dom cod) => if (bidirEval Γ a).2 dom then some cod else none
      | some .bot => if (bidirEval Γ a).2 .top then some .bot else none
      | _ => none
    (s, fun T => match s with | some S => subDec S T | none => false)
  | .tlam body =>
    let s := match (bidirEval (shiftCtx 1 0 Γ) body).1 with
      | some B => some (.all B)
      | none => none
    (s, fun T => match T with
      | .all B => (bidirEval (shiftCtx 1 0 Γ) body).2 B
      | .top => (bidirEval (shiftCtx 1 0 Γ) body).2 .top
      | _ => match s with | some S => subDec S T | none => false)
  | .tapp f U =>
    let s := match (bidirEval Γ f).1 with
      | some (.all B) => some (instTy B U)
      | some .bot => some .bot
      | _ => none
    (s, fun T => match s with | some S => subDec S T | none => false)
  | .polyApp _ _ => (none, fun _ => false)
  | .ascr e T₀ =>
    let s := if (bidirEval Γ e).2 T₀ then some T₀ else none
    (s, fun T => match s with | some S => subDec S T | none => false)

/-- Executable bidirectional type synthesizer corresponding to `Synth`. -/
def bidirSynth (Γ : List Ty) (e : SExpr) : Option Ty :=
  (bidirEval Γ e).1

/-- Executable bidirectional type checker corresponding to `Check`. -/
def bidirCheck (Γ : List Ty) (e : SExpr) (T : Ty) : Bool :=
  (bidirEval Γ e).2 T

/-- Helper connecting fallback subsumption checking to `bidirSynth`. -/
private theorem check_sub_fallback {Γ : List Ty} {e : SExpr} {T : Ty}
    (hsynth : ∀ S, bidirSynth Γ e = some S ↔ Synth Γ e S)
    (honly : Check Γ e T → ∃ S, Synth Γ e S ∧ Sub S T) :
    ((match bidirSynth Γ e with | some S => subDec S T | none => false) = true) ↔
      Check Γ e T := by
  constructor
  · intro h
    cases hbs : bidirSynth Γ e with
    | none => simp [hbs] at h
    | some S =>
      simp only [hbs] at h
      exact .c_sub ((hsynth S).1 hbs) ((subDec_iff S T).1 h)
  · intro hc
    obtain ⟨S, hs, hsub⟩ := honly hc
    rw [(hsynth S).2 hs]
    exact (subDec_iff S T).2 hsub

/-- Auxiliary induction proving simultaneous soundness and completeness of `bidirSynth` and
`bidirCheck` for all expressions of `sizeOf e ≤ n`. -/
private theorem bidir_iff_aux :
    ∀ n : Nat, ∀ (Γ : List Ty) (e : SExpr), sizeOf e ≤ n →
      (∀ T, bidirSynth Γ e = some T ↔ Synth Γ e T) ∧
      (∀ T, bidirCheck Γ e T = true ↔ Check Γ e T)
  | 0, _, e, hle => by
    cases e <;> simp at hle
  | n + 1, Γ, e, hle => by
    have hsynth : ∀ T, bidirSynth Γ e = some T ↔ Synth Γ e T := by
      cases e with
      | var x =>
        intro T
        simp only [bidirSynth, bidirEval]
        exact ⟨fun h => .s_var h, fun h => by cases h with | s_var hx => exact hx⟩
      | natLit k =>
        intro T
        simp only [bidirSynth, bidirEval]
        exact ⟨fun h => by cases h; exact .s_nat k, fun h => by cases h; rfl⟩
      | boolLit b =>
        intro T
        simp only [bidirSynth, bidirEval]
        exact ⟨fun h => by cases h; exact .s_bool b, fun h => by cases h; rfl⟩
      | lamUnann body =>
        intro T
        simp only [bidirSynth, bidirEval]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | lamAnn dom body =>
        have hbody_sz : sizeOf body ≤ n := by simp at hle; omega
        have ih := (bidir_iff_aux n (dom :: Γ) body hbody_sz).1
        intro T
        simp only [bidirSynth, bidirEval]
        constructor
        · intro h
          cases hbs : (bidirEval (dom :: Γ) body).1 with
          | none => simp [hbs] at h
          | some cod =>
            simp only [hbs, Option.some.injEq] at h
            subst h
            exact .s_lamAnn ((ih cod).1 hbs)
        · intro h
          cases h with
          | s_lamAnn hb =>
            have h' : (bidirEval (dom :: Γ) body).1 = some _ := (ih _).2 hb
            rw [h']
      | app f a =>
        have hf_sz : sizeOf f ≤ n := by simp at hle; omega
        have ha_sz : sizeOf a ≤ n := by simp at hle; omega
        have ihf := (bidir_iff_aux n Γ f hf_sz).1
        have iha := (bidir_iff_aux n Γ a ha_sz).2
        intro T
        simp only [bidirSynth, bidirEval]
        constructor
        · intro h
          cases hbf : (bidirEval Γ f).1 with
          | none => simp [hbf] at h
          | some Sf =>
            rw [hbf] at h
            cases Sf with
            | arr dom cod =>
              dsimp at h
              split at h
              · rename_i hca
                cases h
                exact .s_app ((ihf _).1 hbf) ((iha dom).1 hca)
              · cases h
            | bot =>
              dsimp at h
              split at h
              · rename_i hca
                cases h
                exact .s_app_bot ((ihf _).1 hbf) ((iha .top).1 hca)
              · cases h
            | top | nat | bool | tvar _ | all _ => cases h
        · intro h
          cases h with
          | s_app hf ha =>
            have hf' : (bidirEval Γ f).1 = some _ := (ihf _).2 hf
            have ha' : (bidirEval Γ a).2 _ = true := (iha _).2 ha
            rw [hf']
            simp [ha']
          | s_app_bot hf ha =>
            have hf' : (bidirEval Γ f).1 = some .bot := (ihf _).2 hf
            have ha' : (bidirEval Γ a).2 .top = true := (iha _).2 ha
            rw [hf']
            simp [ha']
      | tlam body =>
        have hbody_sz : sizeOf body ≤ n := by simp at hle; omega
        have ih := (bidir_iff_aux n (shiftCtx 1 0 Γ) body hbody_sz).1
        intro T
        simp only [bidirSynth, bidirEval]
        constructor
        · intro h
          cases hbb : (bidirEval (shiftCtx 1 0 Γ) body).1 with
          | none => simp [hbb] at h
          | some B =>
            simp only [hbb, Option.some.injEq] at h
            subst h
            exact .s_tlam ((ih B).1 hbb)
        · intro h
          cases h with
          | s_tlam hb =>
            have hb' : (bidirEval (shiftCtx 1 0 Γ) body).1 = some _ := (ih _).2 hb
            rw [hb']
      | tapp f U =>
        have hf_sz : sizeOf f ≤ n := by simp at hle; omega
        have ihf := (bidir_iff_aux n Γ f hf_sz).1
        intro T
        simp only [bidirSynth, bidirEval]
        constructor
        · intro h
          cases hbf : (bidirEval Γ f).1 with
          | none => simp [hbf] at h
          | some Sf =>
            rw [hbf] at h
            cases Sf with
            | all B =>
              simp only [Option.some.injEq] at h
              subst h
              exact .s_tapp ((ihf _).1 hbf)
            | bot =>
              simp only [Option.some.injEq] at h
              subst h
              exact .s_tapp_bot U ((ihf _).1 hbf)
            | top | nat | bool | tvar _ | arr _ _ => cases h
        · intro h
          cases h with
          | s_tapp hf =>
            have hf' : (bidirEval Γ f).1 = some _ := (ihf _).2 hf
            rw [hf']
          | s_tapp_bot _ hf =>
            have hf' : (bidirEval Γ f).1 = some .bot := (ihf _).2 hf
            rw [hf']
      | polyApp f args =>
        intro T
        simp only [bidirSynth, bidirEval]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | ascr e₀ A =>
        have he_sz : sizeOf e₀ ≤ n := by simp at hle; omega
        have ihe := (bidir_iff_aux n Γ e₀ he_sz).2
        intro T
        simp only [bidirSynth, bidirEval]
        constructor
        · intro h
          split at h
          · rename_i hc
            cases h
            exact .s_ascr ((ihe A).1 hc)
          · cases h
        · intro h
          cases h with
          | s_ascr hc =>
            have hc' : (bidirEval Γ e₀).2 A = true := (ihe A).2 hc
            simp [hc']
    refine ⟨hsynth, ?_⟩
    intro T
    cases e with
    | lamUnann body =>
      have hbody_sz : sizeOf body ≤ n := by simp at hle; omega
      cases T with
      | arr dom cod =>
        have ih := (bidir_iff_aux n (dom :: Γ) body hbody_sz).2 cod
        simp only [bidirCheck, bidirEval]
        constructor
        · intro h; exact .c_lamUnann (ih.1 h)
        · intro h
          cases h with
          | c_lamUnann hb => exact ih.2 hb
          | c_sub hs _ => cases hs
      | top =>
        have ih := (bidir_iff_aux n (.bot :: Γ) body hbody_sz).2 .top
        simp only [bidirCheck, bidirEval]
        constructor
        · intro h; exact .c_lamUnann_top (ih.1 h)
        · intro h
          cases h with
          | c_lamUnann_top hb => exact ih.2 hb
          | c_sub hs _ => cases hs
      | bot | nat | bool | tvar _ | all _ =>
        simp only [bidirCheck, bidirEval]
        constructor
        · intro h; cases h
        · intro h
          cases h with
          | c_sub hs _ => cases hs
    | tlam body =>
      have hbody_sz : sizeOf body ≤ n := by simp at hle; omega
      cases T with
      | all B =>
        have ih := (bidir_iff_aux n (shiftCtx 1 0 Γ) body hbody_sz).2 B
        simp only [bidirCheck, bidirEval]
        constructor
        · intro h; exact .c_tlam (ih.1 h)
        · intro h
          cases h with
          | c_tlam hb => exact ih.2 hb
          | c_sub hs hsub =>
            cases hs with
            | s_tlam hb =>
              cases hsub with
              | all hsubB => exact ih.2 (.c_sub hb hsubB)
      | top =>
        have ih := (bidir_iff_aux n (shiftCtx 1 0 Γ) body hbody_sz).2 .top
        simp only [bidirCheck, bidirEval]
        constructor
        · intro h; exact .c_tlam_top (ih.1 h)
        · intro h
          cases h with
          | c_tlam_top hb => exact ih.2 hb
          | c_sub hs _ =>
            cases hs with
            | s_tlam hb => exact ih.2 (.c_sub hb (.top _))
      | bot | nat | bool | tvar _ | arr _ _ =>
        exact check_sub_fallback hsynth (fun hc => by
          cases hc with
          | c_sub hs hsub => exact ⟨_, hs, hsub⟩)
    | var _ | natLit _ | boolLit _ | lamAnn _ _ | app _ _ | tapp _ _ | polyApp _ _ | ascr _ _ =>
      exact check_sub_fallback hsynth (fun hc => by
        cases hc with
        | c_sub hs hsub => exact ⟨_, hs, hsub⟩)

/-- **Exact Soundness and Completeness of `bidirSynth` (`bidirSynth_iff_synth`):**
`bidirSynth Γ e = some T` if and only if `Synth Γ e T`. -/
theorem bidirSynth_iff_synth (Γ : List Ty) (e : SExpr) (T : Ty) :
    bidirSynth Γ e = some T ↔ Synth Γ e T :=
  (bidir_iff_aux (sizeOf e) Γ e (Nat.le_refl _)).1 T

/-- **Exact Soundness and Completeness of `bidirCheck` (`bidirCheck_iff_check`):**
`bidirCheck Γ e T = true` if and only if `Check Γ e T`. -/
theorem bidirCheck_iff_check (Γ : List Ty) (e : SExpr) (T : Ty) :
    bidirCheck Γ e T = true ↔ Check Γ e T :=
  (bidir_iff_aux (sizeOf e) Γ e (Nat.le_refl _)).2 T

/-- Decidability instance for `Check Γ e T`, backed by `bidirCheck`. -/
instance instDecidableCheck (Γ : List Ty) (e : SExpr) (T : Ty) : Decidable (Check Γ e T) :=
  decidable_of_iff (bidirCheck Γ e T = true) (bidirCheck_iff_check Γ e T)

/-- Decidability instance for `Synth Γ e T`, backed by `bidirSynth`. -/
instance instDecidableSynth (Γ : List Ty) (e : SExpr) (T : Ty) : Decidable (Synth Γ e T) :=
  decidable_of_iff (bidirSynth Γ e = some T) (bidirSynth_iff_synth Γ e T)

/-- **Flagship Theorem 1 (Pierce & Turner 2000 §2 — Bidirectional Soundness, Normal-Form
Completeness, Determinism, & Executable Decidability):**
Unites soundness into declarative `F_<:` with `Top`/`Bot`, annotation-free completeness
for all β-normal forms, synthesis determinism, and exact decidability of `bidirSynth` and
`bidirCheck`. -/
theorem pt00_bidir_flagship :
    -- 1. Soundness into declarative typing
    (∀ {Γ : List Ty} {e : SExpr} {T : Ty},
      (Synth Γ e T → DeclType Γ (erase e) T) ∧
      (Check Γ e T → DeclType Γ (erase e) T)) ∧
    -- 2. Annotation-preserving completeness for β-normal and neutral terms
    ((∀ {e : Expr}, Neutral e → ∀ {Γ : List Ty} {T : Ty},
        DeclType Γ e T → ∃ S, Synth Γ (toSurface e) S ∧ Sub S T) ∧
     (∀ {e : Expr}, Normal e → ∀ {Γ : List Ty} {T : Ty},
        DeclType Γ e T → Check Γ (toSurface e) T)) ∧
    -- 3. Determinism of synthesis
    (∀ {Γ : List Ty} {e : SExpr} {T₁ T₂ : Ty},
      Synth Γ e T₁ → Synth Γ e T₂ → T₁ = T₂) ∧
    -- 4. Exact executable decider equivalences
    (∀ (Γ : List Ty) (e : SExpr) (T : Ty),
      (bidirSynth Γ e = some T ↔ Synth Γ e T) ∧
      (bidirCheck Γ e T = true ↔ Check Γ e T)) :=
  ⟨fun {_ _ _} => pt00_bidir_sound,
   pt00_bidir_complete_nf,
   fun h₁ h₂ => synth_unique h₁ h₂,
   fun Γ e T => ⟨bidirSynth_iff_synth Γ e T, bidirCheck_iff_check Γ e T⟩⟩

end PNP.PierceTurner00BidirectionalTypingCore
