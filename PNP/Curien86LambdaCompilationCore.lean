/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Curien86CatCombinatorCore

/-!
# Simply Typed λ-Calculus, Compilation to `CCL`, and Substitution-as-Composition (Curien 1986)

This module formalizes the Simply Typed λ-Calculus (`STLC`) with products, unit, and natural-number
literals in de Bruijn indices, its `β`/`η` equational theory (`LamEq`), explicit parallel
substitution, constructive compilation `compile : STLC Γ A → CCL (ctxTy Γ) A`, constructive
decompilation `decompile : CCL A B → STLC [A] B` (and `decompileInCtx`), type preservation,
semantic preservation, and Curien's fundamental **Substitution-as-Composition** theorem in weak
`CCL_β`.

## Main Definitions & Theorems

1. **Simply Typed λ-Calculus (`STLC`, `RawSTLC`, `STLCHasType`):**
   - Intrinsically typed de Bruijn terms `STLC Γ A` with variables, unit, natural-number literals,
     projections, pairs, λ-abstraction, and application.
   - Untyped syntax `RawSTLC`, explicit typing judgment `STLCHasType`, and type-erasure soundness
     (`STLC.erase_typed`).
2. **Renamings & Explicit Parallel Substitution (`Ren`, `ren`, `Subst`, `subst`, `subst1`):**
   - Complete Autosubst-style structural laws (`ren_id`, `ren_ren`, `subst_ren`, `ren_subst`,
     `subst_id`, `subst_subst`, `subst_ext`).
3. **`STLC_βη` Equational Theory (`LamEq`) & Semantics (`evalSTLC`):**
   - Full `β`/`η` equational theory for arrows, products, and unit, closed under renaming
     (`lamEq_ren`) and substitution (`lamEq_subst`, `lamEq_subst_right`, `lamEq_subst1`).
   - Sound `Set`-valued interpretation `evalSTLC` (`lamEq_sound`).
4. **Constructive Compilation & Decompilation (`compile`, `decompile`, `decompileInCtx`):**
   - Curien's compilation `compile : STLC Γ A → CCL (ctxTy Γ) A` sending `var v ↦ proj v`,
     `lam t ↦ .lam (compile t)`, `app t u ↦ .comp .app (.pair (compile t) (compile u))`,
     `pair t u ↦ .pair (compile t) (compile u)`.
   - Decompilation `decompile : CCL A B → STLC [A] B` and context-instantiated
     `decompileInCtx : CCL (ctxTy Γ) B → STLC Γ B`.
   - Type preservation (`compile_typed`, `decompile_typed`, `decompileInCtx_typed`) and exact
     semantic preservation (`evalCCL_compile`, `evalSTLC_decompile`).
5. **Exact Substitution-as-Composition in `CCL_β` (`compile_subst`):**
   - Proves `CCLBetaEq (compile (subst σ t)) (.comp (compile t) (compileSubst σ))` purely in
     Curien's weak `CCL_β` (without `SPair`, `SA`, or `UnitEta`), via prefix-shifting morphisms
     `shiftMorph` (`compile_weaken`).

## References

- P.-L. Curien, *Categorical combinators*, Information and Control 69(1–3):188–254, 1986,
  `doi:10.1016/s0019-9958(86)80047-x`.
- G. Cousineau, P.-L. Curien, and M. Mauny, *The Categorical Abstract Machine*, Science of
  Computer Programming 8(2):173–202, 1987.
-/

namespace PNP.Curien86LambdaCompilationCore

open PNP.Curien86CatCombinatorCore

/-! ## 1. Simply Typed λ-Calculus Syntax & Explicit Typing Judgments -/

/-- Intrinsically typed Simply Typed λ-Calculus (`STLC`) terms with products, unit, and
natural-number literals in de Bruijn indices. -/
inductive STLC : Ctx → Ty → Type where
  | var {Γ : Ctx} {A : Ty} : Member A Γ → STLC Γ A
  | unit {Γ : Ctx} : STLC Γ .unit
  | natLit {Γ : Ctx} : Nat → STLC Γ .nat
  | fst {Γ : Ctx} {A B : Ty} : STLC Γ (.prod A B) → STLC Γ A
  | snd {Γ : Ctx} {A B : Ty} : STLC Γ (.prod A B) → STLC Γ B
  | pair {Γ : Ctx} {A B : Ty} : STLC Γ A → STLC Γ B → STLC Γ (.prod A B)
  | lam {Γ : Ctx} {A B : Ty} : STLC (A :: Γ) B → STLC Γ (.arr A B)
  | app {Γ : Ctx} {A B : Ty} : STLC Γ (.arr A B) → STLC Γ A → STLC Γ B
  deriving DecidableEq, Repr

/-- Raw (untyped) de Bruijn `STLC` syntax for explicit typing judgments and erasure. -/
inductive RawSTLC : Type where
  | var : Nat → RawSTLC
  | unit : RawSTLC
  | natLit : Nat → RawSTLC
  | fst : RawSTLC → RawSTLC
  | snd : RawSTLC → RawSTLC
  | pair : RawSTLC → RawSTLC → RawSTLC
  | lam : RawSTLC → RawSTLC
  | app : RawSTLC → RawSTLC → RawSTLC
  deriving DecidableEq, Repr

/-- Explicit context-lookup relation `CtxLookup Γ n A` asserting that de Bruijn index `n` has
type `A` in context `Γ`. -/
inductive CtxLookup : Ctx → Nat → Ty → Prop where
  | zero {A : Ty} {Γ : Ctx} : CtxLookup (A :: Γ) 0 A
  | succ {A B : Ty} {Γ : Ctx} {n : Nat} : CtxLookup Γ n A → CtxLookup (B :: Γ) (n + 1) A

/-- Explicit typing judgment `STLCHasType Γ r A` (`Γ ⊢ r : A`) for raw `STLC` terms. -/
inductive STLCHasType : Ctx → RawSTLC → Ty → Prop where
  | var {Γ : Ctx} {n : Nat} {A : Ty} : CtxLookup Γ n A → STLCHasType Γ (.var n) A
  | unit {Γ : Ctx} : STLCHasType Γ .unit .unit
  | natLit {Γ : Ctx} (n : Nat) : STLCHasType Γ (.natLit n) .nat
  | fst {Γ : Ctx} {A B : Ty} {t : RawSTLC} :
      STLCHasType Γ t (.prod A B) → STLCHasType Γ (.fst t) A
  | snd {Γ : Ctx} {A B : Ty} {t : RawSTLC} :
      STLCHasType Γ t (.prod A B) → STLCHasType Γ (.snd t) B
  | pair {Γ : Ctx} {A B : Ty} {t u : RawSTLC} :
      STLCHasType Γ t A → STLCHasType Γ u B → STLCHasType Γ (.pair t u) (.prod A B)
  | lam {Γ : Ctx} {A B : Ty} {t : RawSTLC} :
      STLCHasType (A :: Γ) t B → STLCHasType Γ (.lam t) (.arr A B)
  | app {Γ : Ctx} {A B : Ty} {t u : RawSTLC} :
      STLCHasType Γ t (.arr A B) → STLCHasType Γ u A → STLCHasType Γ (.app t u) B

/-- Every typed de Bruijn index `Member A Γ` satisfies `CtxLookup Γ v.toNat A`. -/
theorem member_ctxLookup : ∀ {Γ : Ctx} {A : Ty} (v : Member A Γ), CtxLookup Γ v.toNat A
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (member_ctxLookup v)

/-- Erase type annotations from an intrinsically typed term `STLC Γ A`. -/
def STLC.erase {Γ : Ctx} {A : Ty} : STLC Γ A → RawSTLC
  | .var v => .var v.toNat
  | .unit => .unit
  | .natLit n => .natLit n
  | .fst t => .fst t.erase
  | .snd t => .snd t.erase
  | .pair t u => .pair t.erase u.erase
  | .lam t => .lam t.erase
  | .app t u => .app t.erase u.erase

/-- Every intrinsically typed `STLC` term erases to a well-typed raw term of the same type. -/
theorem STLC.erase_typed : ∀ {Γ : Ctx} {A : Ty} (t : STLC Γ A), STLCHasType Γ t.erase A
  | _, _, .var v => .var (member_ctxLookup v)
  | _, _, .unit => .unit
  | _, _, .natLit n => .natLit n
  | _, _, .fst t => .fst t.erase_typed
  | _, _, .snd t => .snd t.erase_typed
  | _, _, .pair t u => .pair t.erase_typed u.erase_typed
  | _, _, .lam t => .lam t.erase_typed
  | _, _, .app t u => .app t.erase_typed u.erase_typed

/-! ## 2. Renamings and Explicit Parallel Substitution -/

/-- Type-preserving context renaming from `Γ` to `Δ`. -/
abbrev Ren (Γ Δ : Ctx) : Type := ∀ {A : Ty}, Member A Γ → Member A Δ

/-- Identity renaming. -/
def idRen {Γ : Ctx} : Ren Γ Γ := fun v => v

/-- Lift a renaming under one binder of type `B`. -/
def liftRen {Γ Δ : Ctx} {B : Ty} (ρ : Ren Γ Δ) : Ren (B :: Γ) (B :: Δ)
  | _, .zero => .zero
  | _, .succ v => .succ (ρ v)

/-- Apply a context renaming to an `STLC` term. -/
def ren {Γ Δ : Ctx} (ρ : Ren Γ Δ) : {A : Ty} → STLC Γ A → STLC Δ A
  | _, .var v => .var (ρ v)
  | _, .unit => .unit
  | _, .natLit n => .natLit n
  | _, .fst t => .fst (ren ρ t)
  | _, .snd t => .snd (ren ρ t)
  | _, .pair t u => .pair (ren ρ t) (ren ρ u)
  | _, .lam t => .lam (ren (liftRen ρ) t)
  | _, .app t u => .app (ren ρ t) (ren ρ u)

/-- Weaken an `STLC` term by inserting a fresh binding of type `B` at index `0`. -/
def weaken {Γ : Ctx} {A B : Ty} (t : STLC Γ A) : STLC (B :: Γ) A :=
  ren (fun v => .succ v) t

/-- Extensionality for `ren`. -/
theorem ren_ext {Γ Δ : Ctx} {ρ1 ρ2 : Ren Γ Δ}
    (h : ∀ {C} (v : Member C Γ), ρ1 v = ρ2 v) :
    ∀ {A} (t : STLC Γ A), ren ρ1 t = ren ρ2 t
  | _, .var v => by simp [ren, h v]
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [ren, ren_ext h t]
  | _, .snd t => by simp [ren, ren_ext h t]
  | _, .pair t u => by simp [ren, ren_ext h t, ren_ext h u]
  | _, .lam t => by
      simp only [ren]
      congr 1
      apply ren_ext
      intro C v
      cases v with
      | zero => rfl
      | succ v' => simp [liftRen, h v']
  | _, .app t u => by simp [ren, ren_ext h t, ren_ext h u]

/-- Renaming by `idRen` is the identity on terms. -/
theorem ren_id {Γ : Ctx} : ∀ {A} (t : STLC Γ A), ren idRen t = t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [ren, ren_id t]
  | _, .snd t => by simp [ren, ren_id t]
  | _, .pair t u => by simp [ren, ren_id t, ren_id u]
  | _, .lam t => by
      simp only [ren]
      congr 1
      have h : ren (liftRen (idRen (Γ := Γ))) t = ren idRen t := by
        apply ren_ext
        intro C v
        cases v <;> rfl
      rw [h, ren_id t]
  | _, .app t u => by simp [ren, ren_id t, ren_id u]

/-- Composition of two renamings fuses into a single renaming. -/
theorem ren_ren {Γ Δ Θ : Ctx} (ρ2 : Ren Δ Θ) (ρ1 : Ren Γ Δ) :
    ∀ {A} (t : STLC Γ A), ren ρ2 (ren ρ1 t) = ren (fun v => ρ2 (ρ1 v)) t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [ren, ren_ren ρ2 ρ1 t]
  | _, .snd t => by simp [ren, ren_ren ρ2 ρ1 t]
  | _, .pair t u => by simp [ren, ren_ren ρ2 ρ1 t, ren_ren ρ2 ρ1 u]
  | _, .lam t => by
      simp only [ren]
      congr 1
      rw [ren_ren]
      apply ren_ext
      intro C v
      cases v <;> rfl
  | _, .app t u => by simp [ren, ren_ren ρ2 ρ1 t, ren_ren ρ2 ρ1 u]

/-- Type-preserving parallel substitution from context `Γ` into context `Δ`. -/
abbrev Subst (Γ Δ : Ctx) : Type := ∀ {A : Ty}, Member A Γ → STLC Δ A

/-- Identity substitution sending every variable to itself. -/
def idSubst {Γ : Ctx} : Subst Γ Γ := fun v => .var v

/-- Extend a substitution `σ : Subst Γ Δ` by mapping index `0` to `u : STLC Δ A`. -/
def consSubst {Γ Δ : Ctx} {A : Ty} (u : STLC Δ A) (σ : Subst Γ Δ) : Subst (A :: Γ) Δ
  | _, .zero => u
  | _, .succ v => σ v

/-- Singleton substitution `[A] → Δ` sending variable `0` to `u : STLC Δ A`. -/
def singleSubst {Δ : Ctx} {A : Ty} (u : STLC Δ A) : Subst [A] Δ
  | _, .zero => u

/-- Lift a substitution under one binder of type `B`. -/
def liftSubst {Γ Δ : Ctx} {B : Ty} (σ : Subst Γ Δ) : Subst (B :: Γ) (B :: Δ)
  | _, .zero => .var .zero
  | _, .succ v => weaken (σ v)

/-- Apply a parallel substitution `σ : Subst Γ Δ` to an `STLC` term. -/
def subst {Γ Δ : Ctx} (σ : Subst Γ Δ) : {A : Ty} → STLC Γ A → STLC Δ A
  | _, .var v => σ v
  | _, .unit => .unit
  | _, .natLit n => .natLit n
  | _, .fst t => .fst (subst σ t)
  | _, .snd t => .snd (subst σ t)
  | _, .pair t u => .pair (subst σ t) (subst σ u)
  | _, .lam t => .lam (subst (liftSubst σ) t)
  | _, .app t u => .app (subst σ t) (subst σ u)

/-- Substitute `u : STLC Γ A` for variable `0` in `t : STLC (A :: Γ) B`. -/
def subst1 {Γ : Ctx} {A B : Ty} (t : STLC (A :: Γ) B) (u : STLC Γ A) : STLC Γ B :=
  subst (consSubst u idSubst) t

/-- Extensionality for `subst`. -/
theorem subst_ext {Γ Δ : Ctx} {σ1 σ2 : Subst Γ Δ}
    (h : ∀ {C} (v : Member C Γ), σ1 v = σ2 v) :
    ∀ {A} (t : STLC Γ A), subst σ1 t = subst σ2 t
  | _, .var v => h v
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [subst, subst_ext h t]
  | _, .snd t => by simp [subst, subst_ext h t]
  | _, .pair t u => by simp [subst, subst_ext h t, subst_ext h u]
  | _, .lam t => by
      simp only [subst]
      congr 1
      apply subst_ext
      intro C v
      cases v with
      | zero => rfl
      | succ v' => simp [liftSubst, h v']
  | _, .app t u => by simp [subst, subst_ext h t, subst_ext h u]

/-- Applying `idSubst` leaves every term unchanged. -/
theorem subst_id {Γ : Ctx} : ∀ {A} (t : STLC Γ A), subst idSubst t = t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [subst, subst_id t]
  | _, .snd t => by simp [subst, subst_id t]
  | _, .pair t u => by simp [subst, subst_id t, subst_id u]
  | _, .lam t => by
      simp only [subst]
      congr 1
      have h : subst (liftSubst (idSubst (Γ := Γ))) t = subst idSubst t := by
        apply subst_ext
        intro C v
        cases v <;> rfl
      rw [h, subst_id t]
  | _, .app t u => by simp [subst, subst_id t, subst_id u]

/-- Substitution after renaming fuses into a single substitution. -/
theorem subst_ren {Γ Δ Θ : Ctx} (σ : Subst Δ Θ) (ρ : Ren Γ Δ) :
    ∀ {A} (t : STLC Γ A), subst σ (ren ρ t) = subst (fun v => σ (ρ v)) t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [ren, subst, subst_ren σ ρ t]
  | _, .snd t => by simp [ren, subst, subst_ren σ ρ t]
  | _, .pair t u => by simp [ren, subst, subst_ren σ ρ t, subst_ren σ ρ u]
  | _, .lam t => by
      simp only [ren, subst]
      congr 1
      rw [subst_ren]
      apply subst_ext
      intro C v
      cases v <;> rfl
  | _, .app t u => by simp [ren, subst, subst_ren σ ρ t, subst_ren σ ρ u]

/-- Renaming after substitution fuses into a single substitution. -/
theorem ren_subst {Γ Δ Θ : Ctx} (ρ : Ren Δ Θ) (σ : Subst Γ Δ) :
    ∀ {A} (t : STLC Γ A), ren ρ (subst σ t) = subst (fun v => ren ρ (σ v)) t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [ren, subst, ren_subst ρ σ t]
  | _, .snd t => by simp [ren, subst, ren_subst ρ σ t]
  | _, .pair t u => by simp [ren, subst, ren_subst ρ σ t, ren_subst ρ σ u]
  | _, .lam t => by
      simp only [ren, subst]
      congr 1
      rw [ren_subst]
      apply subst_ext
      intro C v
      cases v with
      | zero => rfl
      | succ v' =>
          simp only [liftSubst, weaken, ren_ren]
          rfl
  | _, .app t u => by simp [ren, subst, ren_subst ρ σ t, ren_subst ρ σ u]

/-- Composition of two parallel substitutions fuses into a single parallel substitution. -/
theorem subst_subst {Γ Δ Θ : Ctx} (σ2 : Subst Δ Θ) (σ1 : Subst Γ Δ) :
    ∀ {A} (t : STLC Γ A), subst σ2 (subst σ1 t) = subst (fun v => subst σ2 (σ1 v)) t
  | _, .var _ => rfl
  | _, .unit => rfl
  | _, .natLit _ => rfl
  | _, .fst t => by simp [subst, subst_subst σ2 σ1 t]
  | _, .snd t => by simp [subst, subst_subst σ2 σ1 t]
  | _, .pair t u => by simp [subst, subst_subst σ2 σ1 t, subst_subst σ2 σ1 u]
  | _, .lam t => by
      simp only [subst]
      congr 1
      rw [subst_subst]
      apply subst_ext
      intro C v
      cases v with
      | zero => rfl
      | succ v' =>
          simp only [liftSubst, weaken, subst_ren, ren_subst]
  | _, .app t u => by simp [subst, subst_subst σ2 σ1 t, subst_subst σ2 σ1 u]

/-- Weakening a term and then substituting for the freshly introduced index `0` is a no-op. -/
theorem subst1_weaken {Γ : Ctx} {A B : Ty} (t : STLC Γ B) (u : STLC Γ A) :
    subst1 (weaken t) u = t := by
  unfold subst1 weaken
  rw [subst_ren]
  exact (subst_ext (fun _ => rfl) t).trans (subst_id t)

/-- Substitution commutes with `subst1`: `subst σ (subst1 t u) = subst1 (subst (liftSubst σ) t) (subst σ u)`. -/
theorem subst_subst1 {Γ Δ : Ctx} {A B : Ty} (σ : Subst Γ Δ) (t : STLC (A :: Γ) B) (u : STLC Γ A) :
    subst σ (subst1 t u) = subst1 (subst (liftSubst σ) t) (subst σ u) := by
  unfold subst1
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro C v
  cases v with
  | zero => rfl
  | succ v' =>
      simp only [consSubst, idSubst, liftSubst, weaken, subst_ren, subst]
      exact (subst_id (σ v')).symm

/-- Renaming commutes with `subst1`. -/
theorem ren_subst1 {Γ Δ : Ctx} {A B : Ty} (ρ : Ren Γ Δ) (t : STLC (A :: Γ) B) (u : STLC Γ A) :
    ren ρ (subst1 t u) = subst1 (ren (liftRen ρ) t) (ren ρ u) := by
  unfold subst1
  rw [ren_subst, subst_ren]
  apply subst_ext
  intro C v
  cases v <;> rfl

/-! ## 3. `STLC_βη` Equational Theory (`LamEq`) and Semantics (`evalSTLC`) -/

/-- Full `β`/`η` equational theory `LamEq` for Simply Typed λ-Calculus with products and unit. -/
inductive LamEq : {Γ : Ctx} → {A : Ty} → STLC Γ A → STLC Γ A → Prop where
  | refl {Γ : Ctx} {A : Ty} (t : STLC Γ A) : LamEq t t
  | symm {Γ : Ctx} {A : Ty} {t u : STLC Γ A} : LamEq t u → LamEq u t
  | trans {Γ : Ctx} {A : Ty} {t u v : STLC Γ A} : LamEq t u → LamEq u v → LamEq t v
  | fstCong {Γ : Ctx} {A B : Ty} {t1 t2 : STLC Γ (.prod A B)} :
      LamEq t1 t2 → LamEq (.fst t1) (.fst t2)
  | sndCong {Γ : Ctx} {A B : Ty} {t1 t2 : STLC Γ (.prod A B)} :
      LamEq t1 t2 → LamEq (.snd t1) (.snd t2)
  | pairCong {Γ : Ctx} {A B : Ty} {t1 t2 : STLC Γ A} {u1 u2 : STLC Γ B} :
      LamEq t1 t2 → LamEq u1 u2 → LamEq (.pair t1 u1) (.pair t2 u2)
  | lamCong {Γ : Ctx} {A B : Ty} {t1 t2 : STLC (A :: Γ) B} :
      LamEq t1 t2 → LamEq (.lam t1) (.lam t2)
  | appCong {Γ : Ctx} {A B : Ty} {t1 t2 : STLC Γ (.arr A B)} {u1 u2 : STLC Γ A} :
      LamEq t1 t2 → LamEq u1 u2 → LamEq (.app t1 u1) (.app t2 u2)
  | beta {Γ : Ctx} {A B : Ty} (t : STLC (A :: Γ) B) (u : STLC Γ A) :
      LamEq (.app (.lam t) u) (subst1 t u)
  | eta {Γ : Ctx} {A B : Ty} (t : STLC Γ (.arr A B)) :
      LamEq (.lam (.app (weaken t) (.var .zero))) t
  | fstPair {Γ : Ctx} {A B : Ty} (t : STLC Γ A) (u : STLC Γ B) :
      LamEq (.fst (.pair t u)) t
  | sndPair {Γ : Ctx} {A B : Ty} (t : STLC Γ A) (u : STLC Γ B) :
      LamEq (.snd (.pair t u)) u
  | pairEta {Γ : Ctx} {A B : Ty} (t : STLC Γ (.prod A B)) :
      LamEq (.pair (.fst t) (.snd t)) t
  | unitEta {Γ : Ctx} (t : STLC Γ .unit) :
      LamEq t .unit

/-- `LamEq` is preserved by arbitrary context renamings. -/
theorem lamEq_ren {Γ Δ : Ctx} (ρ : Ren Γ Δ) {A : Ty} {t u : STLC Γ A}
    (h : LamEq t u) : LamEq (ren ρ t) (ren ρ u) := by
  induction h generalizing Δ with
  | refl t => exact .refl (ren ρ t)
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ ih1 ih2 => exact .trans (ih1 ρ) (ih2 ρ)
  | fstCong _ ih => exact .fstCong (ih ρ)
  | sndCong _ ih => exact .sndCong (ih ρ)
  | pairCong _ _ ih1 ih2 => exact .pairCong (ih1 ρ) (ih2 ρ)
  | lamCong _ ih => exact .lamCong (ih (liftRen ρ))
  | appCong _ _ ih1 ih2 => exact .appCong (ih1 ρ) (ih2 ρ)
  | beta t u =>
      simp only [ren, ren_subst1]
      exact .beta (ren (liftRen ρ) t) (ren ρ u)
  | @eta _ A' _ t =>
      simp only [ren, weaken, ren_ren]
      have hren : ren (fun v => liftRen (B := A') ρ (.succ v)) t = weaken (B := A') (ren ρ t) := by
        unfold weaken
        rw [ren_ren]
        rfl
      rw [hren]
      exact .eta (ren ρ t)
  | fstPair t u => exact .fstPair (ren ρ t) (ren ρ u)
  | sndPair t u => exact .sndPair (ren ρ t) (ren ρ u)
  | pairEta t => exact .pairEta (ren ρ t)
  | unitEta t => exact .unitEta (ren ρ t)

/-- `LamEq` is preserved by parallel substitution applied to equal terms. -/
theorem lamEq_subst {Γ Δ : Ctx} (σ : Subst Γ Δ) {A : Ty} {t u : STLC Γ A}
    (h : LamEq t u) : LamEq (subst σ t) (subst σ u) := by
  induction h generalizing Δ with
  | refl t => exact .refl (subst σ t)
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih1 ih2 => exact .trans (ih1 σ) (ih2 σ)
  | fstCong _ ih => exact .fstCong (ih σ)
  | sndCong _ ih => exact .sndCong (ih σ)
  | pairCong _ _ ih1 ih2 => exact .pairCong (ih1 σ) (ih2 σ)
  | lamCong _ ih => exact .lamCong (ih (liftSubst σ))
  | appCong _ _ ih1 ih2 => exact .appCong (ih1 σ) (ih2 σ)
  | beta t u =>
      simp only [subst, subst_subst1]
      exact .beta (subst (liftSubst σ) t) (subst σ u)
  | @eta _ A' _ t =>
      simp only [subst, weaken, subst_ren]
      have hsub : subst (fun v => liftSubst (B := A') σ (.succ v)) t =
          weaken (B := A') (subst σ t) := by
        unfold weaken
        rw [ren_subst]
        rfl
      rw [hsub]
      exact .eta (subst σ t)
  | fstPair t u => exact .fstPair (subst σ t) (subst σ u)
  | sndPair t u => exact .sndPair (subst σ t) (subst σ u)
  | pairEta t => exact .pairEta (subst σ t)
  | unitEta t => exact .unitEta (subst σ t)

/-- Pointwise `LamEq`-equivalent substitutions produce `LamEq`-equivalent terms. -/
theorem lamEq_subst_right {Γ Δ : Ctx} {σ1 σ2 : Subst Γ Δ}
    (hσ : ∀ {C} (v : Member C Γ), LamEq (σ1 v) (σ2 v)) :
    ∀ {A} (t : STLC Γ A), LamEq (subst σ1 t) (subst σ2 t)
  | _, .var v => hσ v
  | _, .unit => .refl .unit
  | _, .natLit n => .refl (.natLit n)
  | _, .fst t => .fstCong (lamEq_subst_right hσ t)
  | _, .snd t => .sndCong (lamEq_subst_right hσ t)
  | _, .pair t u => .pairCong (lamEq_subst_right hσ t) (lamEq_subst_right hσ u)
  | _, .lam t => by
      apply LamEq.lamCong
      apply lamEq_subst_right
      intro C v
      cases v with
      | zero => exact .refl (.var .zero)
      | succ v' => exact lamEq_ren (fun w => .succ w) (hσ v')
  | _, .app t u => .appCong (lamEq_subst_right hσ t) (lamEq_subst_right hσ u)

/-- Congruence of single-variable substitution `subst1` in both arguments. -/
theorem lamEq_subst1 {Γ : Ctx} {A B : Ty} {t1 t2 : STLC (A :: Γ) B} {u1 u2 : STLC Γ A}
    (ht : LamEq t1 t2) (hu : LamEq u1 u2) : LamEq (subst1 t1 u1) (subst1 t2 u2) := by
  apply LamEq.trans (lamEq_subst (consSubst u1 idSubst) ht)
  apply lamEq_subst_right
  intro C v
  cases v with
  | zero => exact hu
  | succ v' => exact .refl (.var v')

/-- Standard computable `Set`-valued denotational semantics of `STLC` terms. -/
def evalSTLC {Γ : Ctx} : {A : Ty} → STLC Γ A → tyDenote (ctxTy Γ) → tyDenote A
  | _, .var v, ρ => envLookup v ρ
  | _, .unit, _ => ()
  | _, .natLit n, _ => n
  | _, .fst t, ρ => (evalSTLC t ρ).1
  | _, .snd t, ρ => (evalSTLC t ρ).2
  | _, .pair t u, ρ => (evalSTLC t ρ, evalSTLC u ρ)
  | _, .lam t, ρ => fun a => evalSTLC t (ρ, a)
  | _, .app t u, ρ => evalSTLC t ρ (evalSTLC u ρ)

/-- Semantic action of a context renaming on `Set`-valued environments. -/
def evalRen {Γ Δ : Ctx} (ρ : Ren Γ Δ) : tyDenote (ctxTy Δ) → tyDenote (ctxTy Γ) :=
  match Γ with
  | [] => fun _ => ()
  | _ :: _ => fun env => (evalRen (fun v => ρ (.succ v)) env, envLookup (ρ .zero) env)

/-- `envLookup` commutes with `evalRen`. -/
theorem envLookup_evalRen :
    ∀ {Γ Δ : Ctx} (ρ : Ren Γ Δ) {A : Ty} (v : Member A Γ) (env : tyDenote (ctxTy Δ)),
      envLookup v (evalRen ρ env) = envLookup (ρ v) env
  | _ :: _, _, _, _, .zero, _ => rfl
  | _ :: _, _, ρ, _, .succ v', env => envLookup_evalRen (fun w => ρ (.succ w)) v' env

/-- `evalSTLC` commutes with renaming. -/
theorem evalSTLC_ren {Γ Δ : Ctx} (ρ : Ren Γ Δ) :
    ∀ {A : Ty} (t : STLC Γ A) (env : tyDenote (ctxTy Δ)),
      evalSTLC (ren ρ t) env = evalSTLC t (evalRen ρ env)
  | _, .var v, env => (envLookup_evalRen ρ v env).symm
  | _, .unit, _ => rfl
  | _, .natLit _, _ => rfl
  | _, .fst t, env => by simp [ren, evalSTLC, evalSTLC_ren ρ t env]
  | _, .snd t, env => by simp [ren, evalSTLC, evalSTLC_ren ρ t env]
  | _, .pair t u, env => Prod.ext (evalSTLC_ren ρ t env) (evalSTLC_ren ρ u env)
  | _, .lam t, env => by
      funext a
      simp only [ren, evalSTLC]
      rw [evalSTLC_ren (liftRen ρ) t (env, a)]
      have h : evalRen (liftRen ρ) (env, a) = (evalRen ρ env, a) := by
        have hsub : ∀ {Γ' : Ctx} (r : Ren Γ' Δ),
            evalRen (fun v => liftRen r (.succ v)) (env, a) = evalRen r env := by
          intro Γ'
          induction Γ' with
          | nil => intro _; rfl
          | cons _ _ ih =>
              intro r
              exact Prod.ext (ih (fun w => r (.succ w))) rfl
        exact Prod.ext (hsub ρ) rfl
      rw [h]
  | _, .app t u, env => by simp [ren, evalSTLC, evalSTLC_ren ρ t env, evalSTLC_ren ρ u env]

/-- Helper: `evalRen` composed with `.succ` ignores the newly extended head of the environment. -/
private theorem evalRen_succ_comp {Γ Δ : Ctx} {B : Ty} (r : Ren Γ Δ)
    (env : tyDenote (ctxTy Δ)) (b : tyDenote B) :
    evalRen (Δ := B :: Δ) (fun v => Member.succ (r v)) (env, b) = evalRen r env := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih (fun w => r (.succ w))) rfl

/-- Helper: `evalRen idRen` is the identity function on `Set`-valued environments. -/
private theorem evalRen_idRen {Γ : Ctx} (env : tyDenote (ctxTy Γ)) :
    evalRen idRen env = env := by
  induction Γ with
  | nil => cases env; rfl
  | cons _ _ ih =>
      rcases env with ⟨env', b⟩
      exact Prod.ext ((evalRen_succ_comp idRen env' b).trans (ih env')) rfl

/-- Evaluating a weakened term ignores the freshly bound value `b`. -/
theorem evalSTLC_weaken {Γ : Ctx} {A B : Ty} (t : STLC Γ A)
    (env : tyDenote (ctxTy Γ)) (b : tyDenote B) :
    evalSTLC (weaken (B := B) t) (env, b) = evalSTLC t env :=
  (evalSTLC_ren (Δ := B :: Γ) (fun v => Member.succ v) t (env, b)).trans
    (congrArg (evalSTLC t) ((evalRen_succ_comp idRen env b).trans (evalRen_idRen env)))

/-- Semantic action of a parallel substitution on `Set`-valued environments. -/
def evalSubst {Γ Δ : Ctx} (σ : Subst Γ Δ) : tyDenote (ctxTy Δ) → tyDenote (ctxTy Γ) :=
  match Γ with
  | [] => fun _ => ()
  | _ :: _ => fun env => (evalSubst (fun v => σ (.succ v)) env, evalSTLC (σ .zero) env)

/-- `envLookup` commutes with `evalSubst`. -/
theorem envLookup_evalSubst :
    ∀ {Γ Δ : Ctx} (σ : Subst Γ Δ) {A : Ty} (v : Member A Γ) (env : tyDenote (ctxTy Δ)),
      envLookup v (evalSubst σ env) = evalSTLC (σ v) env
  | _ :: _, _, _, _, .zero, _ => rfl
  | _ :: _, _, σ, _, .succ v', env => envLookup_evalSubst (fun w => σ (.succ w)) v' env

/-- Helper: `evalSubst` of a weakened substitution ignores the freshly bound head value. -/
private theorem evalSubst_weaken {Γ Δ : Ctx} {B : Ty} (σ : Subst Γ Δ)
    (env : tyDenote (ctxTy Δ)) (b : tyDenote B) :
    evalSubst (Δ := B :: Δ) (fun v => weaken (B := B) (σ v)) (env, b) = evalSubst σ env := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih (fun w => σ (.succ w))) (evalSTLC_weaken (σ .zero) env b)

/-- Helper: `evalSubst idSubst` is the identity on `Set`-valued environments. -/
private theorem evalSubst_idSubst {Γ : Ctx} (env : tyDenote (ctxTy Γ)) :
    evalSubst idSubst env = env := by
  induction Γ with
  | nil => cases env; rfl
  | cons B _ ih =>
      rcases env with ⟨env', b⟩
      exact Prod.ext ((evalSubst_weaken (B := B) idSubst env' b).trans (ih env')) rfl

/-- `evalSTLC` commutes with parallel substitution. -/
theorem evalSTLC_subst {Γ Δ : Ctx} (σ : Subst Γ Δ) :
    ∀ {A : Ty} (t : STLC Γ A) (env : tyDenote (ctxTy Δ)),
      evalSTLC (subst σ t) env = evalSTLC t (evalSubst σ env)
  | _, .var v, env => (envLookup_evalSubst σ v env).symm
  | _, .unit, _ => rfl
  | _, .natLit _, _ => rfl
  | _, .fst t, env => by simp [subst, evalSTLC, evalSTLC_subst σ t env]
  | _, .snd t, env => by simp [subst, evalSTLC, evalSTLC_subst σ t env]
  | _, .pair t u, env => Prod.ext (evalSTLC_subst σ t env) (evalSTLC_subst σ u env)
  | _, .lam (A := B) t, env => by
      funext a
      simp only [subst, evalSTLC]
      rw [evalSTLC_subst (Δ := B :: Δ) (liftSubst σ) t (env, a)]
      have h : evalSubst (Δ := B :: Δ) (liftSubst (B := B) σ) (env, a) = (evalSubst σ env, a) :=
        Prod.ext (evalSubst_weaken (B := B) σ env a) rfl
      rw [h]
  | _, .app t u, env => by simp [subst, evalSTLC, evalSTLC_subst σ t env, evalSTLC_subst σ u env]

/-- Soundness of `LamEq` with respect to `evalSTLC`. -/
theorem lamEq_sound {Γ : Ctx} {A : Ty} {t u : STLC Γ A} (h : LamEq t u) :
    evalSTLC t = evalSTLC u := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | fstCong _ ih => funext ρ; simp [evalSTLC, ih]
  | sndCong _ ih => funext ρ; simp [evalSTLC, ih]
  | pairCong _ _ ih1 ih2 => funext ρ; exact Prod.ext (congrFun ih1 ρ) (congrFun ih2 ρ)
  | lamCong _ ih => funext ρ a; exact congrFun ih (ρ, a)
  | appCong _ _ ih1 ih2 => funext ρ; simp [evalSTLC, ih1, ih2]
  | beta t u =>
      funext ρ
      simp only [evalSTLC, subst1, evalSTLC_subst]
      have hsub : evalSubst (consSubst u idSubst) ρ = (ρ, evalSTLC u ρ) :=
        Prod.ext (evalSubst_idSubst ρ) rfl
      rw [hsub]
  | @eta _ A' _ t =>
      funext ρ a
      change evalSTLC (weaken (B := A') t) (ρ, a) a = evalSTLC t ρ a
      rw [evalSTLC_weaken]
  | fstPair _ _ => rfl
  | sndPair _ _ => rfl
  | pairEta _ => rfl
  | unitEta _ => funext _; rfl

/-! ## 4. Constructive Compilation (`compile`) and Decompilation (`decompile`) -/

/-- Curien's constructive compilation from Simply Typed λ-Calculus (`STLC`) to Categorical
Combinatory Logic (`CCL`):
- `var v ↦ proj v` (`Snd ∘ Fst^n`),
- `lam t ↦ .lam (compile t)`,
- `app t u ↦ .comp .app (.pair (compile t) (compile u))`,
- `pair t u ↦ .pair (compile t) (compile u)`. -/
def compile {Γ : Ctx} : {A : Ty} → STLC Γ A → CCL (ctxTy Γ) A
  | _, .var v => proj v
  | _, .unit => .term
  | _, .natLit n => .quote n
  | _, .fst t => .comp .fst (compile t)
  | _, .snd t => .comp .snd (compile t)
  | _, .pair t u => .pair (compile t) (compile u)
  | _, .lam t => .lam (compile t)
  | _, .app t u => .comp .app (.pair (compile t) (compile u))

/-- Compilation of a parallel substitution `σ : Subst Γ Δ` into a context morphism
`compileSubst σ : CCL (ctxTy Δ) (ctxTy Γ)`. -/
def compileSubst {Γ Δ : Ctx} (σ : Subst Γ Δ) : CCL (ctxTy Δ) (ctxTy Γ) :=
  match Γ with
  | [] => .term
  | _ :: _ => .pair (compileSubst (fun v => σ (.succ v))) (compile (σ .zero))

/-- Constructive decompilation from a categorical combinator `c : CCL A B` to a single-variable
`STLC` term `decompile c : STLC [A] B`. -/
def decompile : {A B : Ty} → CCL A B → STLC [A] B
  | _, _, .id => .var .zero
  | _, _, .comp g f => subst (singleSubst (decompile f)) (decompile g)
  | _, _, .term => .unit
  | _, _, .fst => .fst (.var .zero)
  | _, _, .snd => .snd (.var .zero)
  | _, _, .pair f g => .pair (decompile f) (decompile g)
  | _, _, .app => .app (.fst (.var .zero)) (.snd (.var .zero))
  | _, _, .lam f =>
      .lam (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f))
  | _, _, .quote n => .natLit n

/-- Context-tuple term `envTuple Γ : STLC Γ (ctxTy Γ)` packaging all variables of `Γ` into the
left-nested product `ctxTy Γ`. -/
def envTuple : (Γ : Ctx) → STLC Γ (ctxTy Γ)
  | [] => .unit
  | _ :: Γ => .pair (weaken (envTuple Γ)) (.var .zero)

/-- Context-instantiated decompilation `decompileInCtx c : STLC Γ B` for `c : CCL (ctxTy Γ) B`. -/
def decompileInCtx {Γ : Ctx} {B : Ty} (c : CCL (ctxTy Γ) B) : STLC Γ B :=
  subst (singleSubst (envTuple Γ)) (decompile c)

/-- **Type Preservation of Compilation (`compile_typed`):** Erasing `compile t` satisfies the
explicit `CCLHasType` typing judgment at `(ctxTy Γ) → A`. -/
theorem compile_typed {Γ : Ctx} {A : Ty} (t : STLC Γ A) :
    CCLHasType (compile t).erase (ctxTy Γ) A :=
  (compile t).erase_typed

/-- **Type Preservation of Decompilation (`decompile_typed`):** Erasing `decompile c` satisfies
the explicit `STLCHasType` typing judgment `[A] ⊢ (decompile c).erase : B`. -/
theorem decompile_typed {A B : Ty} (c : CCL A B) :
    STLCHasType [A] (decompile c).erase B :=
  (decompile c).erase_typed

/-- **Type Preservation of Context-Instantiated Decompilation (`decompileInCtx_typed`):**
Erasing `decompileInCtx c` satisfies `Γ ⊢ (decompileInCtx c).erase : B`. -/
theorem decompileInCtx_typed {Γ : Ctx} {B : Ty} (c : CCL (ctxTy Γ) B) :
    STLCHasType Γ (decompileInCtx c).erase B :=
  (decompileInCtx c).erase_typed

/-! ## 5. Exact Semantic Preservation (`evalCCL (compile t) = evalSTLC t`) -/

/-- **Semantic Preservation of Compilation:** Interpreting `compile t` in `Set` coincides
identically with `evalSTLC t` on every environment `ρ`. -/
theorem evalCCL_compile {Γ : Ctx} :
    ∀ {A : Ty} (t : STLC Γ A) (ρ : tyDenote (ctxTy Γ)),
      evalCCL (compile t) ρ = evalSTLC t ρ
  | _, .var v, ρ => evalCCL_proj v ρ
  | _, .unit, _ => rfl
  | _, .natLit _, _ => rfl
  | _, .fst t, ρ => by simp [compile, evalCCL, evalSTLC, evalCCL_compile t ρ]
  | _, .snd t, ρ => by simp [compile, evalCCL, evalSTLC, evalCCL_compile t ρ]
  | _, .pair t u, ρ => Prod.ext (evalCCL_compile t ρ) (evalCCL_compile u ρ)
  | _, .lam t, ρ => by
      funext a
      exact evalCCL_compile t (ρ, a)
  | _, .app t u, ρ => by
      simp [compile, evalCCL, evalSTLC, evalCCL_compile t ρ, evalCCL_compile u ρ]

/-- Functional form of semantic preservation: `evalCCL (compile t) = evalSTLC t`. -/
theorem evalCCL_compile_eq {Γ : Ctx} {A : Ty} (t : STLC Γ A) :
    evalCCL (compile t) = evalSTLC t :=
  funext (evalCCL_compile t)

/-- Semantic preservation of `compileSubst`: `evalCCL (compileSubst σ) = evalSubst σ`. -/
theorem evalCCL_compileSubst {Γ Δ : Ctx} (σ : Subst Γ Δ) (ρ : tyDenote (ctxTy Δ)) :
    evalCCL (compileSubst σ) ρ = evalSubst σ ρ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
      exact Prod.ext (ih (fun v => σ (.succ v))) (evalCCL_compile (σ .zero) ρ)

/-- Semantic preservation of `decompile`: evaluating `decompile c` on `((), a)` equals `evalCCL c a`. -/
theorem evalSTLC_decompile :
    ∀ {A B : Ty} (c : CCL A B) (a : tyDenote A),
      evalSTLC (decompile c) ((), a) = evalCCL c a
  | _, _, .id, _ => rfl
  | A, _, .comp g f, a => by
      have h1 := evalSTLC_subst (Δ := [A]) (singleSubst (decompile f)) (decompile g) ((), a)
      have hs : evalSubst (Δ := [A]) (singleSubst (decompile f)) ((), a) = ((), evalCCL f a) :=
        Prod.ext rfl (evalSTLC_decompile f a)
      exact h1.trans (hs ▸ evalSTLC_decompile g (evalCCL f a))
  | _, _, .term, _ => rfl
  | _, _, .fst, _ => rfl
  | _, _, .snd, _ => rfl
  | _, _, .pair f g, a => Prod.ext (evalSTLC_decompile f a) (evalSTLC_decompile g a)
  | _, _, .app, _ => rfl
  | A, .arr B _, .lam f, a => by
      funext b
      have h1 := evalSTLC_subst (Δ := [B, A])
        (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f) (((), a), b)
      exact h1.trans (evalSTLC_decompile f (a, b))
  | _, _, .quote _, _ => rfl

/-! ## 6. Exact Substitution-as-Composition in `CCL_β` (`compile_subst`) -/

/-- Context-prefix shifting renaming `Δ ++ Γ → Δ ++ (B :: Γ)` inserting `B` after prefix `Δ`. -/
def shiftRen (Δ : Ctx) {Γ : Ctx} {B : Ty} : Ren (Δ ++ Γ) (Δ ++ B :: Γ) :=
  match Δ with
  | [] => fun v => .succ v
  | _ :: Δ' => liftRen (shiftRen Δ')

/-- Direct categorical combinator `shiftMorph Δ Γ B : CCL (ctxTy (Δ ++ B :: Γ)) (ctxTy (Δ ++ Γ))`
realizing `shiftRen Δ` purely in `CCL_β` (without `SPair` or `UnitEta`). -/
def shiftMorph (Δ Γ : Ctx) (B : Ty) : CCL (ctxTy (Δ ++ B :: Γ)) (ctxTy (Δ ++ Γ)) :=
  match Δ with
  | [] => .fst
  | _ :: Δ' => .pair (.comp (shiftMorph Δ' Γ B) .fst) .snd

/-- Variable projection lemma for `shiftRen` / `shiftMorph` in `CCL_β`. -/
theorem proj_shiftRen (Δ : Ctx) {Γ : Ctx} {B C : Ty} (v : Member C (Δ ++ Γ)) :
    CCLBetaEq (proj (shiftRen Δ (B := B) v)) (.comp (proj v) (shiftMorph Δ Γ B)) := by
  induction Δ with
  | nil => exact .refl _
  | cons D Δ' ih =>
      cases v with
      | zero =>
          exact .symm (.sndPair (.comp (shiftMorph Δ' Γ B) .fst) .snd)
      | succ v' =>
          have h1 : CCLBetaEq (.comp (proj (shiftRen Δ' (B := B) v')) (.fst (B := D)))
              (.comp (.comp (proj v') (shiftMorph Δ' Γ B)) (.fst (B := D))) :=
            .compCong (ih v') (.refl (.fst (B := D)))
          have h2 : CCLBetaEq (.comp (.comp (proj v') (shiftMorph Δ' Γ B)) (.fst (B := D)))
              (.comp (proj v') (.comp (shiftMorph Δ' Γ B) (.fst (B := D)))) :=
            .ass (proj v') (shiftMorph Δ' Γ B) (.fst (B := D))
          have h3 : CCLBetaEq (.comp (proj v') (.comp (shiftMorph Δ' Γ B) (.fst (B := D))))
              (.comp (proj v') (.comp .fst (.pair (.comp (shiftMorph Δ' Γ B) (.fst (B := D))) .snd))) :=
            .compCong (.refl (proj v')) (.symm (.fstPair _ .snd))
          have h4 : CCLBetaEq
              (.comp (proj v') (.comp .fst (.pair (.comp (shiftMorph Δ' Γ B) (.fst (B := D))) .snd)))
              (.comp (.comp (proj v') .fst) (.pair (.comp (shiftMorph Δ' Γ B) (.fst (B := D))) .snd)) :=
            .symm (.ass (proj v') .fst _)
          exact .trans h1 (.trans h2 (.trans h3 h4))

/-- Prefix-shift compilation lemma in `CCL_β`:
`compile (ren (shiftRen Δ) t) = compile t ∘ shiftMorph Δ Γ B`. -/
theorem compile_shiftRen {Γ : Ctx} {B : Ty} :
    ∀ (Δ : Ctx) {A : Ty} (t : STLC (Δ ++ Γ) A),
      CCLBetaEq (compile (ren (shiftRen Δ (B := B)) t))
        (.comp (compile t) (shiftMorph Δ Γ B))
  | Δ, _, .var v => proj_shiftRen Δ v
  | Δ, _, .unit => .symm (.termComp (shiftMorph Δ Γ B))
  | Δ, _, .natLit n => .symm (.quoteComp n (shiftMorph Δ Γ B))
  | Δ, _, .fst t =>
      .trans (.compCong (.refl .fst) (compile_shiftRen Δ t))
        (.symm (.ass .fst (compile t) (shiftMorph Δ Γ B)))
  | Δ, _, .snd t =>
      .trans (.compCong (.refl .snd) (compile_shiftRen Δ t))
        (.symm (.ass .snd (compile t) (shiftMorph Δ Γ B)))
  | Δ, _, .pair t u =>
      .trans (.pairCong (compile_shiftRen Δ t) (compile_shiftRen Δ u))
        (.symm (.dpair (compile t) (compile u) (shiftMorph Δ Γ B)))
  | Δ, _, .lam (A := C) t =>
      .trans (.lamCong (compile_shiftRen (C :: Δ) t))
        (.symm (.da (compile t) (shiftMorph Δ Γ B)))
  | Δ, _, .app t u =>
      .trans
        (.compCong (.refl .app)
          (.trans (.pairCong (compile_shiftRen Δ t) (compile_shiftRen Δ u))
            (.symm (.dpair (compile t) (compile u) (shiftMorph Δ Γ B)))))
        (.symm (.ass .app (.pair (compile t) (compile u)) (shiftMorph Δ Γ B)))

/-- **Weakening-as-First-Projection in `CCL_β`:**
`CCL_β ⊢ compile (weaken t) = compile t ∘ Fst`. -/
theorem compile_weaken {Γ : Ctx} {A B : Ty} (t : STLC Γ A) :
    CCLBetaEq (compile (weaken (B := B) t)) (.comp (compile t) .fst) :=
  compile_shiftRen [] t

/-- Compiling a variable lookup through `compileSubst` recovers `compile (σ v)` in `CCL_β`. -/
theorem proj_comp_compileSubst :
    ∀ {Γ Δ : Ctx} (σ : Subst Γ Δ) {A : Ty} (v : Member A Γ),
      CCLBetaEq (compile (σ v)) (.comp (proj v) (compileSubst σ))
  | _ :: _, _, σ, _, .zero =>
      .symm (.sndPair (compileSubst (fun w => σ (.succ w))) (compile (σ .zero)))
  | _ :: _, _, σ, _, .succ v' =>
      .trans (proj_comp_compileSubst (fun w => σ (.succ w)) v')
        (.trans
          (.compCong (.refl (proj v'))
            (.symm (.fstPair (compileSubst (fun w => σ (.succ w))) (compile (σ .zero)))))
          (.symm (.ass (proj v') .fst _)))

/-- Compiling a weakened substitution factors through `.fst` in `CCL_β`. -/
theorem compileSubst_weaken {Γ Δ : Ctx} {B : Ty} (σ : Subst Γ Δ) :
    CCLBetaEq (compileSubst (fun v => weaken (B := B) (σ v))) (.comp (compileSubst σ) .fst) := by
  induction Γ with
  | nil => exact .symm (.termComp .fst)
  | cons _ _ ih =>
      exact .trans
        (.pairCong (ih (fun v => σ (.succ v))) (compile_weaken (σ .zero)))
        (.symm (.dpair _ _ .fst))

/-- Compiling a lifted substitution `liftSubst σ` equals `⟨compileSubst σ ∘ Fst, Snd⟩` in `CCL_β`. -/
theorem compileSubst_lift {Γ Δ : Ctx} {B : Ty} (σ : Subst Γ Δ) :
    CCLBetaEq (compileSubst (liftSubst (B := B) σ)) (.pair (.comp (compileSubst σ) .fst) .snd) :=
  .pairCong (compileSubst_weaken σ) (.refl .snd)

/-- **Exact Substitution-as-Composition (`compile_subst`, Curien 1986):**
For every parallel substitution `σ : Subst Γ Δ` and every typed λ-term `t : STLC Γ A`,
`CCL_β ⊢ compile (subst σ t) = compile t ∘ compileSubst σ`. -/
theorem compile_subst {Γ Δ : Ctx} (σ : Subst Γ Δ) :
    ∀ {A : Ty} (t : STLC Γ A),
      CCLBetaEq (compile (subst σ t)) (.comp (compile t) (compileSubst σ))
  | _, .var v => proj_comp_compileSubst σ v
  | _, .unit => .symm (.termComp (compileSubst σ))
  | _, .natLit n => .symm (.quoteComp n (compileSubst σ))
  | _, .fst t =>
      .trans (.compCong (.refl .fst) (compile_subst σ t))
        (.symm (.ass .fst (compile t) (compileSubst σ)))
  | _, .snd t =>
      .trans (.compCong (.refl .snd) (compile_subst σ t))
        (.symm (.ass .snd (compile t) (compileSubst σ)))
  | _, .pair t u =>
      .trans (.pairCong (compile_subst σ t) (compile_subst σ u))
        (.symm (.dpair (compile t) (compile u) (compileSubst σ)))
  | _, .lam t =>
      .trans (.lamCong (compile_subst (liftSubst σ) t))
        (.trans (.lamCong (.compCong (.refl (compile t)) (compileSubst_lift σ)))
          (.symm (.da (compile t) (compileSubst σ))))
  | _, .app t u =>
      .trans
        (.compCong (.refl .app)
          (.trans (.pairCong (compile_subst σ t) (compile_subst σ u))
            (.symm (.dpair (compile t) (compile u) (compileSubst σ)))))
        (.symm (.ass .app (.pair (compile t) (compile u)) (compileSubst σ)))

/-- Compiling `idSubst` equals `.id` in strong `CCL_βη`. -/
theorem compileSubst_id_cclEq (Γ : Ctx) :
    CCLEq (compileSubst (idSubst (Γ := Γ))) .id := by
  induction Γ with
  | nil => exact .symm (.unitEta .id)
  | cons B Γ' ih =>
      have hwk : CCLEq (compileSubst (fun v => idSubst (Γ := B :: Γ') (.succ v)))
          (.comp (compileSubst (idSubst (Γ := Γ'))) (.fst (B := B))) :=
        cclBetaEq_to_cclEq (compileSubst_weaken (B := B) (idSubst (Γ := Γ')))
      have h1 : CCLEq (compileSubst (fun v => idSubst (Γ := B :: Γ') (.succ v)))
          (.fst (B := B)) :=
        .trans hwk (.trans (.compCong ih (.refl .fst)) (.idL .fst))
      exact .trans (.pairCong h1 (.refl .snd)) .spair

/-- Single-variable substitution corollary in `CCL_βη`:
`CCL_βη ⊢ compile (subst1 t u) = compile t ∘ ⟨Id, compile u⟩`. -/
theorem compile_subst1 {Γ : Ctx} {A B : Ty} (t : STLC (A :: Γ) B) (u : STLC Γ A) :
    CCLEq (compile (subst1 t u)) (.comp (compile t) (.pair .id (compile u))) := by
  have hsub : CCLEq (compile (subst1 t u))
      (.comp (compile t) (.pair (compileSubst (idSubst (Γ := Γ))) (compile u))) :=
    cclBetaEq_to_cclEq (compile_subst (consSubst u idSubst) t)
  exact .trans hsub (.compCong (.refl (compile t)) (.pairCong (compileSubst_id_cclEq Γ) (.refl _)))

/-- Singleton substitution corollary in `CCL_β`:
`CCL_β ⊢ compile (subst (singleSubst u) t) = compile t ∘ ⟨Term, compile u⟩`. -/
theorem compile_singleSubst {Δ : Ctx} {A B : Ty} (t : STLC [A] B) (u : STLC Δ A) :
    CCLBetaEq (compile (subst (singleSubst u) t)) (.comp (compile t) (.pair .term (compile u))) :=
  compile_subst (singleSubst u) t

end PNP.Curien86LambdaCompilationCore
