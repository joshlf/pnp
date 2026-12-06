/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WB89QualifiedTypesAndPredCore

/-!
# Target Core `λ`-Calculus & Dictionary-Passing Elaboration (Wadler & Blott 1989 Core)

This module formalizes the explicitly-typed polymorphic Core `λ`-calculus target and the
**Dictionary-Passing Elaboration** of Philip Wadler and Stephen Blott (*How to make ad-hoc
polymorphism less ad hoc*, POPL '89, pp. 60–76, `doi:10.1145/75277.75283`).

## Main Contents

1. **Target Polymorphic Core Types (`TargetTy`, `TargetTyScoped`, `renTargetTy`,
   `substTargetTy`, `instTargetTy`, `wrapForall`, `wrapArrows`, `dictTupleTy`):**
   - Explicitly-typed System F-style target types with de Bruijn bound type variables (`tBVar`),
     free type variables (`tTVar`), primitives, arrows, pairs (used to encode n-ary dictionary
     records via `dictTupleTy`), lists, and universal quantifiers (`tForall`).
   - Complete renaming, lifting, and simultaneous substitution algebra, including the exact
     multi-argument instantiation law for `wrapForall`.
2. **Target Expressions & Deterministic CBV Small-Step Semantics (`TargetExpr`, `IsVal`,
   `TStep`, `TStepN`, `TStepStar`, `evalStep`, `evalSteps`):**
   - Explicit term variables tagged as source variables (`.src x`) or dictionary variables
     (`.dict i`) to eliminate variable-name capture between user bindings and synthesized
     dictionary parameters.
   - Deterministic call-by-value small-step semantics (`tstep_det`, `tstep_val_not`), paired with
     a computable step function (`evalStep`, `evalSteps`) proved sound (`evalStep_sound`,
     `evalSteps_sound`) for kernel-verified execution witnesses.
3. **Target Typing, Progress, & Preservation (`TargetTyping`, `target_progress`,
   `target_preservation`, `target_type_safety`):**
   - Context-lookup equivalence, type-variable renaming/substitution, and closed value
     substitution (`targetTyping_substTerm`).
   - Complete Progress and Subject Reduction (Preservation) for closed target expressions.
4. **Dictionary-Passing Translation & Elaboration (`transTy`, `dictTy`, `transScheme`,
   `InstDictEnv`, `elabEntails`, `Elab`):**
   - Translates class predicates `C τ` into right-nested dictionary record types containing
     superclass dictionaries followed by instantiated method types, proven invariant under fuel
     beyond the superclass rank (`dictTy_unfold`) and commuting with lifting and instantiation.
   - Translates constraint derivations `EntailsDeriv` into dictionary projections (`dictProj`)
     and instance dictionary-transformer applications (`elabEntails`), and defines the full
     dictionary-passing elaboration judgment `Elab E instEnv P Γ k e τ t` in exact
     correspondence with declarative typing (`elab_to_srcHasType`, `srcHasType_to_elab`).

## Prior Art Credit

Dictionary-passing elaboration of type classes was introduced by Wadler and Blott (1989) and
refined in Jones (1994) and Hall–Hammond–Peyton Jones–Wadler (1996). Target type-safety
proofs follow standard Wright–Felleisen syntactic soundness.
-/

namespace PNP.WB89DictionaryElaborationCore

open PNP.WB89QualifiedTypesAndPredCore

/-! ### Section 1: Target Types and Substitution Algebra -/

/-- Explicitly-typed target Core `λ`-calculus types (System F + primitives + pairs + lists).
N-ary dictionary records are encoded via right-nested products (`dictTupleTy`). -/
inductive TargetTy : Type where
  | tBVar (idx : Nat) : TargetTy
  | tTVar (id : Nat) : TargetTy
  | tInt : TargetTy
  | tBool : TargetTy
  | tUnit : TargetTy
  | tArr (dom cod : TargetTy) : TargetTy
  | tPair (fst snd : TargetTy) : TargetTy
  | tList (elem : TargetTy) : TargetTy
  | tForall (body : TargetTy) : TargetTy
  deriving DecidableEq, Repr

/-- Target-type scoping: every bound type variable `tBVar i` satisfies `i < k`. -/
def TargetTyScoped (k : Nat) : TargetTy → Prop
  | .tBVar i => i < k
  | .tTVar _ => True
  | .tInt => True
  | .tBool => True
  | .tUnit => True
  | .tArr a b => TargetTyScoped k a ∧ TargetTyScoped k b
  | .tPair a b => TargetTyScoped k a ∧ TargetTyScoped k b
  | .tList a => TargetTyScoped k a
  | .tForall b => TargetTyScoped (k + 1) b

/-- Monotonicity of `TargetTyScoped`. -/
theorem targetTyScoped_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) {T : TargetTy}
    (hs : TargetTyScoped k₁ T) : TargetTyScoped k₂ T := by
  induction T generalizing k₁ k₂ with
  | tBVar _ => exact Nat.lt_of_lt_of_le hs h
  | tTVar _ | tInt | tBool | tUnit => trivial
  | tArr _ _ iha ihb => exact ⟨iha h hs.1, ihb h hs.2⟩
  | tPair _ _ iha ihb => exact ⟨iha h hs.1, ihb h hs.2⟩
  | tList _ iha => exact iha h hs
  | tForall _ ih => exact ih (Nat.add_le_add_right h 1) hs

/-- Lift a bound-variable renaming under one `tForall` binder. -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

/-- Simultaneous renaming of bound type variables in `TargetTy`. -/
def renTargetTy (r : Nat → Nat) : TargetTy → TargetTy
  | .tBVar i => .tBVar (r i)
  | .tTVar n => .tTVar n
  | .tInt => .tInt
  | .tBool => .tBool
  | .tUnit => .tUnit
  | .tArr a b => .tArr (renTargetTy r a) (renTargetTy r b)
  | .tPair a b => .tPair (renTargetTy r a) (renTargetTy r b)
  | .tList a => .tList (renTargetTy r a)
  | .tForall b => .tForall (renTargetTy (upRen r) b)

/-- Lift all bound type variables in a target type by `d`. -/
abbrev liftTargetTy (d : Nat) (T : TargetTy) : TargetTy :=
  renTargetTy (· + d) T

/-- Lift a bound-variable target-type substitution under one `tForall` binder. -/
def upTySubst (σ : Nat → TargetTy) : Nat → TargetTy
  | 0 => .tBVar 0
  | i + 1 => liftTargetTy 1 (σ i)

/-- Simultaneous substitution of bound type variables in `TargetTy`. -/
def substTargetTy (σ : Nat → TargetTy) : TargetTy → TargetTy
  | .tBVar i => σ i
  | .tTVar n => .tTVar n
  | .tInt => .tInt
  | .tBool => .tBool
  | .tUnit => .tUnit
  | .tArr a b => .tArr (substTargetTy σ a) (substTargetTy σ b)
  | .tPair a b => .tPair (substTargetTy σ a) (substTargetTy σ b)
  | .tList a => .tList (substTargetTy σ a)
  | .tForall b => .tForall (substTargetTy (upTySubst σ) b)

/-- Single-variable target-type substitution replacing `tBVar 0` with `A` and shifting down. -/
def substTargetTy0 (A : TargetTy) (T : TargetTy) : TargetTy :=
  substTargetTy (fun i => match i with | 0 => A | i + 1 => .tBVar i) T

/-- Multi-argument target-type instantiation substitution. -/
def instTargetSubst (args : List TargetTy) (i : Nat) : TargetTy :=
  if h : i < args.length then args[i] else .tBVar (i - args.length)

/-- Instantiate the leading bound type variables of `T` with `args`. -/
def instTargetTy (args : List TargetTy) (T : TargetTy) : TargetTy :=
  substTargetTy (instTargetSubst args) T

/-- Wrap a target type in `n` universal quantifiers `∀ ... ∀ T`. -/
def wrapForall : Nat → TargetTy → TargetTy
  | 0, T => T
  | n + 1, T => .tForall (wrapForall n T)

/-- Wrap a target type in right-associated arrows `A₀ → A₁ → ... → T`. -/
def wrapArrows : List TargetTy → TargetTy → TargetTy
  | [], T => T
  | a :: rest, T => .tArr a (wrapArrows rest T)

/-- Right-nested product encoding an n-ary dictionary tuple `[T₀, T₁, ..., T_{n-1}]`. -/
def dictTupleTy : List TargetTy → TargetTy
  | [] => .tUnit
  | T :: rest => .tPair T (dictTupleTy rest)

/-- Shifting `wrapForall`: `wrapForall (n + 1) T = wrapForall n (.tForall T)`. -/
theorem wrapForall_succ_right (n : Nat) (T : TargetTy) :
    wrapForall (n + 1) T = wrapForall n (.tForall T) := by
  induction n generalizing T with
  | zero => rfl
  | succ k ih =>
    change TargetTy.tForall (wrapForall (k + 1) T) = TargetTy.tForall (wrapForall k (.tForall T))
    rw [ih]

/-- `upRen id = id`. -/
theorem upRen_id : upRen id = id := by
  funext i
  cases i <;> rfl

/-- `upRen` preserves composition. -/
theorem upRen_comp (r₁ r₂ : Nat → Nat) :
    upRen (fun i => r₁ (r₂ i)) = fun i => upRen r₁ (upRen r₂ i) := by
  funext i
  cases i <;> rfl

/-- Extensionality for `renTargetTy`. -/
theorem renTargetTy_congr {r₁ r₂ : Nat → Nat} (heq : ∀ i, r₁ i = r₂ i) (T : TargetTy) :
    renTargetTy r₁ T = renTargetTy r₂ T := by
  induction T generalizing r₁ r₂ with
  | tBVar i => exact congrArg TargetTy.tBVar (heq i)
  | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [renTargetTy, iha heq, ihb heq]
  | tPair _ _ iha ihb => simp [renTargetTy, iha heq, ihb heq]
  | tList _ iha => simp [renTargetTy, iha heq]
  | tForall _ ih =>
    simp only [renTargetTy, TargetTy.tForall.injEq]
    exact ih (fun i => by cases i with | zero => rfl | succ j => simp [upRen, heq j])

/-- Identity renaming on `TargetTy`. -/
theorem renTargetTy_id (T : TargetTy) : renTargetTy id T = T := by
  induction T with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [renTargetTy, iha, ihb]
  | tPair _ _ iha ihb => simp [renTargetTy, iha, ihb]
  | tList _ iha => simp [renTargetTy, iha]
  | tForall _ ih => simp [renTargetTy, upRen_id, ih]

/-- Composition of renamings on `TargetTy`. -/
theorem renTargetTy_comp (r₁ r₂ : Nat → Nat) (T : TargetTy) :
    renTargetTy r₁ (renTargetTy r₂ T) = renTargetTy (fun i => r₁ (r₂ i)) T := by
  induction T generalizing r₁ r₂ with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [renTargetTy, iha, ihb]
  | tPair _ _ iha ihb => simp [renTargetTy, iha, ihb]
  | tList _ iha => simp [renTargetTy, iha]
  | tForall _ ih =>
    simp only [renTargetTy, TargetTy.tForall.injEq]
    rw [ih (upRen r₁) (upRen r₂), ← upRen_comp]

/-- Extensionality for `renTargetTy` on scoped target types. -/
theorem renTargetTy_congr_scoped {k : Nat} {r₁ r₂ : Nat → Nat} {T : TargetTy}
    (hs : TargetTyScoped k T) (heq : ∀ i, i < k → r₁ i = r₂ i) :
    renTargetTy r₁ T = renTargetTy r₂ T := by
  induction T generalizing k r₁ r₂ with
  | tBVar i => exact congrArg TargetTy.tBVar (heq i hs)
  | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [renTargetTy, iha hs.1 heq, ihb hs.2 heq]
  | tPair _ _ iha ihb => simp [renTargetTy, iha hs.1 heq, ihb hs.2 heq]
  | tList _ iha => simp [renTargetTy, iha hs heq]
  | tForall _ ih =>
    simp only [renTargetTy, TargetTy.tForall.injEq]
    apply ih hs
    intro i hi
    cases i with
    | zero => rfl
    | succ j => simp [upRen, heq j (by omega)]

/-- Scoping preservation under `renTargetTy`. -/
theorem targetTyScoped_ren {k₁ k₂ : Nat} {r : Nat → Nat} {T : TargetTy}
    (hr : ∀ i, i < k₁ → r i < k₂) (hs : TargetTyScoped k₁ T) :
    TargetTyScoped k₂ (renTargetTy r T) := by
  induction T generalizing k₁ k₂ r with
  | tBVar i => exact hr i hs
  | tTVar _ | tInt | tBool | tUnit => trivial
  | tArr _ _ iha ihb => exact ⟨iha hr hs.1, ihb hr hs.2⟩
  | tPair _ _ iha ihb => exact ⟨iha hr hs.1, ihb hr hs.2⟩
  | tList _ iha => exact iha hr hs
  | tForall _ ih =>
    apply ih _ hs
    intro i hi
    cases i with
    | zero => simp [upRen]
    | succ j => simp only [upRen]; have := hr j (by omega); omega

/-- `upTySubst TargetTy.tBVar = TargetTy.tBVar`. -/
theorem upTySubst_id : upTySubst TargetTy.tBVar = TargetTy.tBVar := by
  funext i
  cases i <;> rfl

/-- Extensionality for `substTargetTy`. -/
theorem substTargetTy_congr {σ₁ σ₂ : Nat → TargetTy} (heq : ∀ i, σ₁ i = σ₂ i) (T : TargetTy) :
    substTargetTy σ₁ T = substTargetTy σ₂ T := by
  induction T generalizing σ₁ σ₂ with
  | tBVar i => exact heq i
  | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [substTargetTy, iha heq, ihb heq]
  | tPair _ _ iha ihb => simp [substTargetTy, iha heq, ihb heq]
  | tList _ iha => simp [substTargetTy, iha heq]
  | tForall _ ih =>
    simp only [substTargetTy, TargetTy.tForall.injEq]
    exact ih (fun i => by cases i with | zero => rfl | succ j => simp [upTySubst, heq j])

/-- Identity substitution on `TargetTy`. -/
theorem substTargetTy_id (T : TargetTy) : substTargetTy TargetTy.tBVar T = T := by
  induction T with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [substTargetTy, iha, ihb]
  | tPair _ _ iha ihb => simp [substTargetTy, iha, ihb]
  | tList _ iha => simp [substTargetTy, iha]
  | tForall _ ih => simp [substTargetTy, upTySubst_id, ih]

/-- Fusion of renaming after substitution on `TargetTy`. -/
theorem renTargetTy_substTargetTy (r : Nat → Nat) (σ : Nat → TargetTy) (T : TargetTy) :
    renTargetTy r (substTargetTy σ T) = substTargetTy (fun i => renTargetTy r (σ i)) T := by
  induction T generalizing r σ with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [renTargetTy, substTargetTy, iha, ihb]
  | tPair _ _ iha ihb => simp [renTargetTy, substTargetTy, iha, ihb]
  | tList _ iha => simp [renTargetTy, substTargetTy, iha]
  | tForall _ ih =>
    simp only [renTargetTy, substTargetTy, TargetTy.tForall.injEq]
    rw [ih (upRen r) (upTySubst σ)]
    apply substTargetTy_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [upTySubst, liftTargetTy]
      rw [renTargetTy_comp, renTargetTy_comp]
      rfl

/-- Fusion of substitution after renaming on `TargetTy`. -/
theorem substTargetTy_renTargetTy (σ : Nat → TargetTy) (r : Nat → Nat) (T : TargetTy) :
    substTargetTy σ (renTargetTy r T) = substTargetTy (fun i => σ (r i)) T := by
  induction T generalizing σ r with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [renTargetTy, substTargetTy, iha, ihb]
  | tPair _ _ iha ihb => simp [renTargetTy, substTargetTy, iha, ihb]
  | tList _ iha => simp [renTargetTy, substTargetTy, iha]
  | tForall _ ih =>
    simp only [renTargetTy, substTargetTy, TargetTy.tForall.injEq]
    rw [ih (upTySubst σ) (upRen r)]
    apply substTargetTy_congr
    intro i
    cases i with
    | zero => rfl
    | succ j => rfl

/-- Composition of substitutions on `TargetTy`. -/
theorem substTargetTy_comp (σ₁ σ₂ : Nat → TargetTy) (T : TargetTy) :
    substTargetTy σ₁ (substTargetTy σ₂ T) =
      substTargetTy (fun i => substTargetTy σ₁ (σ₂ i)) T := by
  induction T generalizing σ₁ σ₂ with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [substTargetTy, iha, ihb]
  | tPair _ _ iha ihb => simp [substTargetTy, iha, ihb]
  | tList _ iha => simp [substTargetTy, iha]
  | tForall _ ih =>
    simp only [substTargetTy, TargetTy.tForall.injEq]
    rw [ih (upTySubst σ₁) (upTySubst σ₂)]
    apply substTargetTy_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [upTySubst, liftTargetTy]
      rw [substTargetTy_renTargetTy, renTargetTy_substTargetTy]
      rfl

/-- Scoping preservation under `substTargetTy`. -/
theorem targetTyScoped_subst {k₁ k₂ : Nat} {σ : Nat → TargetTy} {T : TargetTy}
    (hσ : ∀ i, i < k₁ → TargetTyScoped k₂ (σ i)) (hs : TargetTyScoped k₁ T) :
    TargetTyScoped k₂ (substTargetTy σ T) := by
  induction T generalizing k₁ k₂ σ with
  | tBVar i => exact hσ i hs
  | tTVar _ | tInt | tBool | tUnit => trivial
  | tArr _ _ iha ihb => exact ⟨iha hσ hs.1, ihb hσ hs.2⟩
  | tPair _ _ iha ihb => exact ⟨iha hσ hs.1, ihb hσ hs.2⟩
  | tList _ iha => exact iha hσ hs
  | tForall _ ih =>
    apply ih _ hs
    intro i hi
    cases i with
    | zero => simp [upTySubst, TargetTyScoped]
    | succ j =>
      simp only [upTySubst, liftTargetTy]
      exact targetTyScoped_ren (fun m hm => by omega) (hσ j (by omega))

/-- `substTargetTy0 A (liftTargetTy 1 T) = T`. -/
theorem substTargetTy0_liftTargetTy1 (A T : TargetTy) :
    substTargetTy0 A (liftTargetTy 1 T) = T := by
  unfold substTargetTy0 liftTargetTy
  rw [substTargetTy_renTargetTy]
  exact substTargetTy_id T

/-- Stepping single-variable substitution into `instTargetTy` for `A₀ :: rest`:
`substTargetTy0 A₀ (substTargetTy (upTySubst (instTargetSubst rest)) T) = instTargetTy (A₀ :: rest) T`. -/
theorem substTargetTy0_up_instTarget (A₀ : TargetTy) (rest : List TargetTy) (T : TargetTy) :
    substTargetTy0 A₀ (substTargetTy (upTySubst (instTargetSubst rest)) T) =
      instTargetTy (A₀ :: rest) T := by
  unfold substTargetTy0 instTargetTy
  rw [substTargetTy_comp]
  apply substTargetTy_congr
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [upTySubst]
    have h1 := substTargetTy0_liftTargetTy1 A₀ (instTargetSubst rest j)
    unfold substTargetTy0 at h1
    rw [h1]
    unfold instTargetSubst
    by_cases hj : j < rest.length
    · simp [hj]
    · simp [hj]

/-- `instTargetTy [] T = T`. -/
theorem instTargetTy_nil (T : TargetTy) : instTargetTy [] T = T := by
  unfold instTargetTy
  have h : instTargetSubst [] = TargetTy.tBVar := by
    funext i; simp [instTargetSubst]
  rw [h, substTargetTy_id]

/-- `substTargetTy` distributes over `wrapArrows`. -/
theorem substTargetTy_wrapArrows (σ : Nat → TargetTy) (as : List TargetTy) (T : TargetTy) :
    substTargetTy σ (wrapArrows as T) = wrapArrows (as.map (substTargetTy σ)) (substTargetTy σ T) := by
  induction as with
  | nil => rfl
  | cons a rest ih => simp [wrapArrows, substTargetTy, ih]

/-- `renTargetTy` distributes over `wrapArrows`. -/
theorem renTargetTy_wrapArrows (r : Nat → Nat) (as : List TargetTy) (T : TargetTy) :
    renTargetTy r (wrapArrows as T) = wrapArrows (as.map (renTargetTy r)) (renTargetTy r T) := by
  induction as with
  | nil => rfl
  | cons a rest ih => simp [wrapArrows, renTargetTy, ih]

/-- `renTargetTy` distributes over `dictTupleTy`. -/
theorem renTargetTy_dictTupleTy (r : Nat → Nat) (ts : List TargetTy) :
    renTargetTy r (dictTupleTy ts) = dictTupleTy (ts.map (renTargetTy r)) := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [dictTupleTy, renTargetTy, ih]

/-- `substTargetTy` distributes over `dictTupleTy`. -/
theorem substTargetTy_dictTupleTy (σ : Nat → TargetTy) (ts : List TargetTy) :
    substTargetTy σ (dictTupleTy ts) = dictTupleTy (ts.map (substTargetTy σ)) := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [dictTupleTy, substTargetTy, ih]

/-- Scoping preservation for `dictTupleTy`. -/
theorem targetTyScoped_dictTupleTy {k : Nat} {ts : List TargetTy}
    (hts : ∀ t, t ∈ ts → TargetTyScoped k t) : TargetTyScoped k (dictTupleTy ts) := by
  induction ts with
  | nil => trivial
  | cons t rest ih =>
    exact ⟨hts t (by simp), ih (fun u hu => hts u (by simp [hu]))⟩

/-- `TargetTyScoped k` for `wrapArrows`. -/
theorem targetTyScoped_wrapArrows {k : Nat} {as : List TargetTy} {T : TargetTy}
    (has : ∀ a, a ∈ as → TargetTyScoped k a) (hT : TargetTyScoped k T) :
    TargetTyScoped k (wrapArrows as T) := by
  induction as with
  | nil => exact hT
  | cons a rest ih =>
    exact ⟨has a (by simp), ih (fun b hb => has b (by simp [hb]))⟩

/-- `TargetTyScoped k` for `wrapForall n T`. -/
theorem targetTyScoped_wrapForall {k n : Nat} {T : TargetTy}
    (hT : TargetTyScoped (n + k) T) : TargetTyScoped k (wrapForall n T) := by
  induction n generalizing k with
  | zero => simpa [wrapForall] using hT
  | succ m ih =>
    simp only [wrapForall, TargetTyScoped]
    exact ih (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hT)

/-- Closed target types (`TargetTyScoped 0`) are invariant under every renaming. -/
theorem renTargetTy_of_closed {T : TargetTy} (hT : TargetTyScoped 0 T) (r : Nat → Nat) :
    renTargetTy r T = T := by
  rw [renTargetTy_congr_scoped (r₂ := id) hT (fun _ hi => absurd hi (Nat.not_lt_zero _)),
    renTargetTy_id]

/-- Helper: `substTargetTy σ T = T` when `σ` is the identity on all `i < k`. -/
theorem substTargetTy_id_scoped {k : Nat} {T : TargetTy} (hs : TargetTyScoped k T)
    {σ : Nat → TargetTy} (hσ : ∀ i, i < k → σ i = .tBVar i) :
    substTargetTy σ T = T := by
  induction T generalizing k σ with
  | tBVar i => exact hσ i hs
  | tTVar _ | tInt | tBool | tUnit => rfl
  | tArr _ _ iha ihb => simp [substTargetTy, iha hs.1 hσ, ihb hs.2 hσ]
  | tPair _ _ iha ihb => simp [substTargetTy, iha hs.1 hσ, ihb hs.2 hσ]
  | tList _ iha => simp [substTargetTy, iha hs hσ]
  | tForall _ ih =>
    simp only [substTargetTy, TargetTy.tForall.injEq]
    apply ih hs
    intro i hi
    cases i with
    | zero => rfl
    | succ j => simp [upTySubst, liftTargetTy, hσ j (by omega), renTargetTy]

/-- Closed target types (`TargetTyScoped 0`) are invariant under every substitution. -/
theorem substTargetTy_of_closed {T : TargetTy} (hT : TargetTyScoped 0 T) (σ : Nat → TargetTy) :
    substTargetTy σ T = T :=
  substTargetTy_id_scoped hT (fun _ hi => absurd hi (Nat.not_lt_zero _))

/-! ### Section 2: Target Expressions, Dictionary Records, Values, & CBV Semantics -/

/-- Tagged variable identifiers separating source variables from elaborated dictionary binders. -/
inductive TVar : Type where
  | src (x : VarId) : TVar
  | dict (idx : Nat) : TVar
  deriving DecidableEq, Repr

/-- Explicitly-typed target Core `λ`-calculus expressions. -/
inductive TargetExpr : Type where
  | litInt (n : Int) : TargetExpr
  | litBool (b : Bool) : TargetExpr
  | litUnit : TargetExpr
  | var (x : TVar) : TargetExpr
  | lam (x : TVar) (argTy : TargetTy) (body : TargetExpr) : TargetExpr
  | app (fn arg : TargetExpr) : TargetExpr
  | tLam (body : TargetExpr) : TargetExpr
  | tApp (fn : TargetExpr) (argTy : TargetTy) : TargetExpr
  | letE (x : TVar) (rhs body : TargetExpr) : TargetExpr
  | ifE (cond tBranch fBranch : TargetExpr) : TargetExpr
  | pair (fst snd : TargetExpr) : TargetExpr
  | fst (e : TargetExpr) : TargetExpr
  | snd (e : TargetExpr) : TargetExpr
  | nil (elemTy : TargetTy) : TargetExpr
  | cons (hd tl : TargetExpr) : TargetExpr
  | listRec (elemTy resTy : TargetTy) (scrut onNil onCons : TargetExpr) : TargetExpr
  | binOp (op : BinOp) (lhs rhs : TargetExpr) : TargetExpr
  | unOp (op : UnOp) (arg : TargetExpr) : TargetExpr
  deriving DecidableEq, Repr

/-- Encode an n-ary dictionary tuple `[e₀, e₁, ..., e_{n-1}]` as a right-nested pair terminated by
`litUnit`. -/
def dictTupleExpr : List TargetExpr → TargetExpr
  | [] => .litUnit
  | e :: rest => .pair e (dictTupleExpr rest)

/-- Project the `idx`-th component out of a right-nested dictionary record. -/
def dictProj : Nat → TargetExpr → TargetExpr
  | 0, e => .fst e
  | idx + 1, e => dictProj idx (.snd e)

/-- Apply a list of target arguments left-associatively: `applyArgs f [a₀, a₁] = (f a₀) a₁`. -/
def applyArgs (fn : TargetExpr) (args : List TargetExpr) : TargetExpr :=
  args.foldl TargetExpr.app fn

/-- Apply a list of type arguments in reverse order matching `wrapForall` de Bruijn indexing:
`applyTArgs e [A₀, A₁] = (e @A₁) @A₀`. -/
def applyTArgs (fn : TargetExpr) (tyArgs : List TargetTy) : TargetExpr :=
  tyArgs.foldr (fun A acc => .tApp acc A) fn

/-- Wrap an expression in `n` type abstractions `Λ ... Λ e`. -/
def wrapTLam : Nat → TargetExpr → TargetExpr
  | 0, e => e
  | n + 1, e => .tLam (wrapTLam n e)

/-- Wrap an expression in dictionary lambdas binding `.dict offset, .dict (offset + 1), ...`. -/
def wrapDictLams (offset : Nat) : List TargetTy → TargetExpr → TargetExpr
  | [], body => body
  | ty :: rest, body => .lam (.dict offset) ty (wrapDictLams (offset + 1) rest body)

/-- Computable call-by-value value predicate on target expressions. -/
def isValB : TargetExpr → Bool
  | .litInt _ => true
  | .litBool _ => true
  | .litUnit => true
  | .lam _ _ _ => true
  | .tLam _ => true
  | .pair a b => isValB a && isValB b
  | .nil _ => true
  | .cons h t => isValB h && isValB t
  | _ => false

/-- Propositional value predicate `IsVal e`. -/
abbrev IsVal (e : TargetExpr) : Prop := isValB e = true

/-- A right-nested dictionary tuple of values is a value. -/
theorem isVal_dictTupleExpr {es : List TargetExpr} (h : ∀ e, e ∈ es → IsVal e) :
    IsVal (dictTupleExpr es) := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    simp [dictTupleExpr, IsVal, isValB, h hd (by simp), ih (fun u hu => h u (by simp [hu]))]

/-- Rename bound type variables inside type annotations of a target expression. -/
def renExprTy (r : Nat → Nat) : TargetExpr → TargetExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litUnit => .litUnit
  | .var x => .var x
  | .lam x ty body => .lam x (renTargetTy r ty) (renExprTy r body)
  | .app f a => .app (renExprTy r f) (renExprTy r a)
  | .tLam body => .tLam (renExprTy (upRen r) body)
  | .tApp f ty => .tApp (renExprTy r f) (renTargetTy r ty)
  | .letE x rhs body => .letE x (renExprTy r rhs) (renExprTy r body)
  | .ifE c t f => .ifE (renExprTy r c) (renExprTy r t) (renExprTy r f)
  | .pair a b => .pair (renExprTy r a) (renExprTy r b)
  | .fst e => .fst (renExprTy r e)
  | .snd e => .snd (renExprTy r e)
  | .nil ty => .nil (renTargetTy r ty)
  | .cons h t => .cons (renExprTy r h) (renExprTy r t)
  | .listRec a rTy s n c =>
    .listRec (renTargetTy r a) (renTargetTy r rTy)
      (renExprTy r s) (renExprTy r n) (renExprTy r c)
  | .binOp op a b => .binOp op (renExprTy r a) (renExprTy r b)
  | .unOp op a => .unOp op (renExprTy r a)

/-- Lift all bound type variables inside a target expression by `d`. -/
abbrev liftExprTy (d : Nat) (e : TargetExpr) : TargetExpr :=
  renExprTy (· + d) e

/-- Substitute bound type variables inside type annotations of a target expression. -/
def substExprTy (σ : Nat → TargetTy) : TargetExpr → TargetExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litUnit => .litUnit
  | .var x => .var x
  | .lam x ty body => .lam x (substTargetTy σ ty) (substExprTy σ body)
  | .app f a => .app (substExprTy σ f) (substExprTy σ a)
  | .tLam body => .tLam (substExprTy (upTySubst σ) body)
  | .tApp f ty => .tApp (substExprTy σ f) (substTargetTy σ ty)
  | .letE x rhs body => .letE x (substExprTy σ rhs) (substExprTy σ body)
  | .ifE c t f => .ifE (substExprTy σ c) (substExprTy σ t) (substExprTy σ f)
  | .pair a b => .pair (substExprTy σ a) (substExprTy σ b)
  | .fst e => .fst (substExprTy σ e)
  | .snd e => .snd (substExprTy σ e)
  | .nil ty => .nil (substTargetTy σ ty)
  | .cons h t => .cons (substExprTy σ h) (substExprTy σ t)
  | .listRec a rTy s n c =>
    .listRec (substTargetTy σ a) (substTargetTy σ rTy)
      (substExprTy σ s) (substExprTy σ n) (substExprTy σ c)
  | .binOp op a b => .binOp op (substExprTy σ a) (substExprTy σ b)
  | .unOp op a => .unOp op (substExprTy σ a)

/-- Substitute `tBVar 0 ↦ A` inside a target expression. -/
def substExprTy0 (A : TargetTy) (e : TargetExpr) : TargetExpr :=
  substExprTy (fun i => match i with | 0 => A | i + 1 => .tBVar i) e

/-- Capture-avoiding substitution of a closed target term `v` for variable `x`. -/
def substTerm (x : TVar) (v : TargetExpr) : TargetExpr → TargetExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litUnit => .litUnit
  | .var y => if y == x then v else .var y
  | .lam y ty body =>
    if y == x then .lam y ty body else .lam y ty (substTerm x v body)
  | .app f a => .app (substTerm x v f) (substTerm x v a)
  | .tLam body => .tLam (substTerm x (liftExprTy 1 v) body)
  | .tApp f ty => .tApp (substTerm x v f) ty
  | .letE y rhs body =>
    .letE y (substTerm x v rhs) (if y == x then body else substTerm x v body)
  | .ifE c t f => .ifE (substTerm x v c) (substTerm x v t) (substTerm x v f)
  | .pair a b => .pair (substTerm x v a) (substTerm x v b)
  | .fst e => .fst (substTerm x v e)
  | .snd e => .snd (substTerm x v e)
  | .nil ty => .nil ty
  | .cons h t => .cons (substTerm x v h) (substTerm x v t)
  | .listRec a rTy s n c =>
    .listRec a rTy (substTerm x v s) (substTerm x v n) (substTerm x v c)
  | .binOp op a b => .binOp op (substTerm x v a) (substTerm x v b)
  | .unOp op a => .unOp op (substTerm x v a)

/-- Evaluate a primitive binary operator on literal values. -/
def evalBinOp : BinOp → TargetExpr → TargetExpr → Option TargetExpr
  | .intEq, .litInt a, .litInt b => some (.litBool (a == b))
  | .intLt, .litInt a, .litInt b => some (.litBool (decide (a < b)))
  | .intAdd, .litInt a, .litInt b => some (.litInt (a + b))
  | .boolEq, .litBool a, .litBool b => some (.litBool (a == b))
  | .boolAnd, .litBool a, .litBool b => some (.litBool (a && b))
  | _, _, _ => none

/-- Evaluate a primitive unary operator on a literal value. -/
def evalUnOp : UnOp → TargetExpr → Option TargetExpr
  | .intNeg, .litInt a => some (.litInt (-a))
  | .boolNot, .litBool b => some (.litBool (!b))
  | _, _ => none

/-- Deterministic call-by-value single-step operational semantics `TStep e e'`. -/
inductive TStep : TargetExpr → TargetExpr → Prop where
  | appL {f f' a} : TStep f f' → TStep (.app f a) (.app f' a)
  | appR {f a a'} : IsVal f → TStep a a' → TStep (.app f a) (.app f a')
  | appBeta {x ty body v} : IsVal v →
      TStep (.app (.lam x ty body) v) (substTerm x v body)
  | tAppL {f f' ty} : TStep f f' → TStep (.tApp f ty) (.tApp f' ty)
  | tAppBeta {body ty} : TStep (.tApp (.tLam body) ty) (substExprTy0 ty body)
  | letRhs {x r r' body} : TStep r r' → TStep (.letE x r body) (.letE x r' body)
  | letVal {x v body} : IsVal v → TStep (.letE x v body) (substTerm x v body)
  | ifCond {c c' t f} : TStep c c' → TStep (.ifE c t f) (.ifE c' t f)
  | ifTrue {t f} : TStep (.ifE (.litBool true) t f) t
  | ifFalse {t f} : TStep (.ifE (.litBool false) t f) f
  | pairL {a a' b} : TStep a a' → TStep (.pair a b) (.pair a' b)
  | pairR {a b b'} : IsVal a → TStep b b' → TStep (.pair a b) (.pair a b')
  | fstE {e e'} : TStep e e' → TStep (.fst e) (.fst e')
  | fstPair {a b} : IsVal a → IsVal b → TStep (.fst (.pair a b)) a
  | sndE {e e'} : TStep e e' → TStep (.snd e) (.snd e')
  | sndPair {a b} : IsVal a → IsVal b → TStep (.snd (.pair a b)) b
  | consL {h h' t} : TStep h h' → TStep (.cons h t) (.cons h' t)
  | consR {h t t'} : IsVal h → TStep t t' → TStep (.cons h t) (.cons h t')
  | listRecS {a r s s' n c} : TStep s s' →
      TStep (.listRec a r s n c) (.listRec a r s' n c)
  | listRecNil {a r ty n c} :
      TStep (.listRec a r (.nil ty) n c) n
  | listRecCons {a r h t n c} : IsVal h → IsVal t →
      TStep (.listRec a r (.cons h t) n c)
        (.app (.app (.app c h) t) (.listRec a r t n c))
  | binOpL {op a a' b} : TStep a a' → TStep (.binOp op a b) (.binOp op a' b)
  | binOpR {op a b b'} : IsVal a → TStep b b' → TStep (.binOp op a b) (.binOp op a b')
  | binOpVal {op a b v} : evalBinOp op a b = some v → TStep (.binOp op a b) v
  | unOpE {op a a'} : TStep a a' → TStep (.unOp op a) (.unOp op a')
  | unOpVal {op a v} : evalUnOp op a = some v → TStep (.unOp op a) v

/-- Exact `n`-step CBV reduction relation. -/
inductive TStepN : Nat → TargetExpr → TargetExpr → Prop where
  | zero (e : TargetExpr) : TStepN 0 e e
  | succ {n : Nat} {e₁ e₂ e₃ : TargetExpr} :
      TStep e₁ e₂ → TStepN n e₂ e₃ → TStepN (n + 1) e₁ e₃

/-- Reflexive-transitive closure of `TStep`. -/
inductive TStepStar : TargetExpr → TargetExpr → Prop where
  | refl (e : TargetExpr) : TStepStar e e
  | step {e₁ e₂ e₃ : TargetExpr} : TStep e₁ e₂ → TStepStar e₂ e₃ → TStepStar e₁ e₃

/-- Transitivity of `TStepStar`. -/
theorem tstepStar_trans {e₁ e₂ e₃ : TargetExpr}
    (h₁ : TStepStar e₁ e₂) (h₂ : TStepStar e₂ e₃) : TStepStar e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Single step embeds into `TStepStar`. -/
theorem tstepStar_single {e₁ e₂ : TargetExpr} (h : TStep e₁ e₂) : TStepStar e₁ e₂ :=
  .step h (.refl _)

/-- `TStepN` embeds into `TStepStar`. -/
theorem tstepN_to_star {n : Nat} {e₁ e₂ : TargetExpr} (h : TStepN n e₁ e₂) :
    TStepStar e₁ e₂ := by
  induction h with
  | zero _ => exact .refl _
  | succ hs _ ih => exact .step hs ih

/-- `TStepStar` implies existence of an exact step count `n`. -/
theorem tstepStar_to_n {e₁ e₂ : TargetExpr} (h : TStepStar e₁ e₂) :
    ∃ n, TStepN n e₁ e₂ := by
  induction h with
  | refl e => exact ⟨0, .zero e⟩
  | step hs _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .succ hs hn⟩

/-- Addition of step counts in `TStepN`. -/
theorem tstepN_add {n₁ n₂ : Nat} {e₁ e₂ e₃ : TargetExpr}
    (h₁ : TStepN n₁ e₁ e₂) (h₂ : TStepN n₂ e₂ e₃) : TStepN (n₁ + n₂) e₁ e₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hs _ ih =>
    have h := TStepN.succ hs (ih h₂)
    simpa [Nat.add_assoc, Nat.add_comm 1 n₂] using h

/-- Congruence of `TStepStar` under `.fst`. -/
theorem tstepStar_fst {e e' : TargetExpr} (h : TStepStar e e') :
    TStepStar (.fst e) (.fst e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.fstE hs) ih

/-- Congruence of `TStepStar` under `.snd`. -/
theorem tstepStar_snd {e e' : TargetExpr} (h : TStepStar e e') :
    TStepStar (.snd e) (.snd e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.sndE hs) ih

/-- Congruence of `TStepStar` under `dictProj idx`. -/
theorem tstepStar_dictProj (idx : Nat) {e e' : TargetExpr} (h : TStepStar e e') :
    TStepStar (dictProj idx e) (dictProj idx e') := by
  induction idx generalizing e e' with
  | zero => exact tstepStar_fst h
  | succ k ih => exact ih (tstepStar_snd h)

/-- Congruence of `TStepStar` under `.app` (function position). -/
theorem tstepStar_appL {f f' a : TargetExpr} (h : TStepStar f f') :
    TStepStar (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appL hs) ih

/-- Congruence of `TStepStar` under `.app` (argument position when function is a value). -/
theorem tstepStar_appR {f a a' : TargetExpr} (hvf : IsVal f) (h : TStepStar a a') :
    TStepStar (.app f a) (.app f a') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appR hvf hs) ih

/-- Congruence of `TStepStar` under `.tApp`. -/
theorem tstepStar_tApp {f f' : TargetExpr} {ty : TargetTy} (h : TStepStar f f') :
    TStepStar (.tApp f ty) (.tApp f' ty) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.tAppL hs) ih

/-- Projecting the `idx`-th element from a value dictionary tuple `dictTupleExpr vs` reduces in
CBV directly to `vs[idx]`. -/
theorem tstepStar_dictProj_tuple :
    ∀ (idx : Nat) {vs : List TargetExpr} {v : TargetExpr},
    (∀ u, u ∈ vs → IsVal u) → vs[idx]? = some v →
    TStepStar (dictProj idx (dictTupleExpr vs)) v
  | 0, [], _, _, hget => by simp at hget
  | 0, u :: rest, v, hvs, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact tstepStar_single (.fstPair (hvs u (by simp))
      (isVal_dictTupleExpr (fun w hw => hvs w (by simp [hw]))))
  | idx + 1, [], _, _, hget => by simp at hget
  | idx + 1, u :: rest, v, hvs, hget => by
    simp only [dictProj, dictTupleExpr]
    have hstep : TStep (.snd (.pair u (dictTupleExpr rest))) (dictTupleExpr rest) :=
      .sndPair (hvs u (by simp)) (isVal_dictTupleExpr (fun w hw => hvs w (by simp [hw])))
    exact tstepStar_trans (tstepStar_dictProj idx (tstepStar_single hstep))
      (tstepStar_dictProj_tuple idx (fun w hw => hvs w (by simp [hw])) (by simpa using hget))

/-- Values never take a `TStep`. -/
theorem tstep_val_not {e e' : TargetExpr} (hv : IsVal e) (hs : TStep e e') : False := by
  induction hs with
  | pairL _ ih =>
    simp only [IsVal, isValB, Bool.and_eq_true] at hv
    exact ih hv.1
  | pairR _ _ ih =>
    simp only [IsVal, isValB, Bool.and_eq_true] at hv
    exact ih hv.2
  | consL _ ih =>
    simp only [IsVal, isValB, Bool.and_eq_true] at hv
    exact ih hv.1
  | consR _ _ ih =>
    simp only [IsVal, isValB, Bool.and_eq_true] at hv
    exact ih hv.2
  | _ => simp [IsVal, isValB] at hv

/-- Helper: `evalBinOp` succeeds only on literal values. -/
theorem evalBinOp_vals {op : BinOp} {a b v : TargetExpr} (h : evalBinOp op a b = some v) :
    IsVal a ∧ IsVal b := by
  cases op <;> cases a <;> cases b <;> simp [evalBinOp, IsVal, isValB] at h ⊢

/-- Helper: `evalUnOp` succeeds only on a literal value. -/
theorem evalUnOp_val {op : UnOp} {a v : TargetExpr} (h : evalUnOp op a = some v) :
    IsVal a := by
  cases op <;> cases a <;> simp [evalUnOp, IsVal, isValB] at h ⊢

/-- Determinism of call-by-value small-step evaluation (`TStep`). -/
theorem tstep_det {e e₁ e₂ : TargetExpr} (h₁ : TStep e e₁) (h₂ : TStep e e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | appL hs ih =>
    cases h₂ with
    | appL hs' => exact congrArg (TargetExpr.app · _) (ih hs')
    | appR hv _ => exact False.elim (tstep_val_not hv hs)
    | appBeta _ => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs)
  | appR hv hs ih =>
    cases h₂ with
    | appL hs' => exact False.elim (tstep_val_not hv hs')
    | appR _ hs' => exact congrArg (TargetExpr.app _) (ih hs')
    | appBeta hv' => exact False.elim (tstep_val_not hv' hs)
  | appBeta hv =>
    cases h₂ with
    | appL hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs')
    | appR _ hs' => exact False.elim (tstep_val_not hv hs')
    | appBeta _ => rfl
  | tAppL hs ih =>
    cases h₂ with
    | tAppL hs' => exact congrArg (TargetExpr.tApp · _) (ih hs')
    | tAppBeta => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs)
  | tAppBeta =>
    cases h₂ with
    | tAppL hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs')
    | tAppBeta => rfl
  | letRhs hs ih =>
    cases h₂ with
    | letRhs hs' => exact congrArg (fun r => TargetExpr.letE _ r _) (ih hs')
    | letVal hv => exact False.elim (tstep_val_not hv hs)
  | letVal hv =>
    cases h₂ with
    | letRhs hs' => exact False.elim (tstep_val_not hv hs')
    | letVal _ => rfl
  | ifCond hs ih =>
    cases h₂ with
    | ifCond hs' => exact congrArg (fun c => TargetExpr.ifE c _ _) (ih hs')
    | ifTrue => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs)
    | ifFalse => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs)
  | ifTrue =>
    cases h₂ with
    | ifCond hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs')
    | ifTrue => rfl
  | ifFalse =>
    cases h₂ with
    | ifCond hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs')
    | ifFalse => rfl
  | pairL hs ih =>
    cases h₂ with
    | pairL hs' => exact congrArg (TargetExpr.pair · _) (ih hs')
    | pairR hv _ => exact False.elim (tstep_val_not hv hs)
  | pairR hv hs ih =>
    cases h₂ with
    | pairL hs' => exact False.elim (tstep_val_not hv hs')
    | pairR _ hs' => exact congrArg (TargetExpr.pair _) (ih hs')
  | fstE hs ih =>
    cases h₂ with
    | fstE hs' => exact congrArg TargetExpr.fst (ih hs')
    | fstPair hva hvb =>
      exact False.elim (tstep_val_not (by simp [IsVal, isValB, hva, hvb]) hs)
  | fstPair hva hvb =>
    cases h₂ with
    | fstE hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB, hva, hvb]) hs')
    | fstPair _ _ => rfl
  | sndE hs ih =>
    cases h₂ with
    | sndE hs' => exact congrArg TargetExpr.snd (ih hs')
    | sndPair hva hvb =>
      exact False.elim (tstep_val_not (by simp [IsVal, isValB, hva, hvb]) hs)
  | sndPair hva hvb =>
    cases h₂ with
    | sndE hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB, hva, hvb]) hs')
    | sndPair _ _ => rfl
  | consL hs ih =>
    cases h₂ with
    | consL hs' => exact congrArg (TargetExpr.cons · _) (ih hs')
    | consR hv _ => exact False.elim (tstep_val_not hv hs)
  | consR hv hs ih =>
    cases h₂ with
    | consL hs' => exact False.elim (tstep_val_not hv hs')
    | consR _ hs' => exact congrArg (TargetExpr.cons _) (ih hs')
  | listRecS hs ih =>
    cases h₂ with
    | listRecS hs' => exact congrArg (fun s => TargetExpr.listRec _ _ s _ _) (ih hs')
    | listRecNil => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs)
    | listRecCons hvh hvt =>
      exact False.elim (tstep_val_not (by simp [IsVal, isValB, hvh, hvt]) hs)
  | listRecNil =>
    cases h₂ with
    | listRecS hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs')
    | listRecNil => rfl
  | listRecCons hvh hvt =>
    cases h₂ with
    | listRecS hs' => exact False.elim (tstep_val_not (by simp [IsVal, isValB, hvh, hvt]) hs')
    | listRecCons _ _ => rfl
  | binOpL hs ih =>
    cases h₂ with
    | binOpL hs' => exact congrArg (fun a => TargetExpr.binOp _ a _) (ih hs')
    | binOpR hv _ => exact False.elim (tstep_val_not hv hs)
    | binOpVal hev => exact False.elim (tstep_val_not (evalBinOp_vals hev).1 hs)
  | binOpR hv hs ih =>
    cases h₂ with
    | binOpL hs' => exact False.elim (tstep_val_not hv hs')
    | binOpR _ hs' => exact congrArg (TargetExpr.binOp _ _) (ih hs')
    | binOpVal hev => exact False.elim (tstep_val_not (evalBinOp_vals hev).2 hs)
  | binOpVal hev =>
    cases h₂ with
    | binOpL hs' => exact False.elim (tstep_val_not (evalBinOp_vals hev).1 hs')
    | binOpR _ hs' => exact False.elim (tstep_val_not (evalBinOp_vals hev).2 hs')
    | binOpVal hev' => rw [hev] at hev'; exact Option.some.inj hev'
  | unOpE hs ih =>
    cases h₂ with
    | unOpE hs' => exact congrArg (TargetExpr.unOp _) (ih hs')
    | unOpVal hev => exact False.elim (tstep_val_not (evalUnOp_val hev) hs)
  | unOpVal hev =>
    cases h₂ with
    | unOpE hs' => exact False.elim (tstep_val_not (evalUnOp_val hev) hs')
    | unOpVal hev' => rw [hev] at hev'; exact Option.some.inj hev'

/-- Uniqueness of evaluated values under `TStepStar`. -/
theorem tstepStar_val_unique {e v₁ v₂ : TargetExpr}
    (h₁ : TStepStar e v₁) (hv₁ : IsVal v₁)
    (h₂ : TStepStar e v₂) (hv₂ : IsVal v₂) : v₁ = v₂ := by
  induction h₁ with
  | refl _ =>
    cases h₂ with
    | refl _ => rfl
    | step hs _ => exact False.elim (tstep_val_not hv₁ hs)
  | step hs₁ _ ih =>
    cases h₂ with
    | refl _ => exact False.elim (tstep_val_not hv₂ hs₁)
    | step hs₂ hrest =>
      have heq := tstep_det hs₁ hs₂
      subst heq
      exact ih hv₁ hrest

/-- Computable single-step evaluator for CBV `TStep`. -/
def evalStep : TargetExpr → Option TargetExpr
  | .app f a =>
    if isValB f then
      if isValB a then
        match f with
        | .lam x _ body => some (substTerm x a body)
        | _ => none
      else
        (evalStep a).map (TargetExpr.app f)
    else
      (evalStep f).map (TargetExpr.app · a)
  | .tApp f ty =>
    match f with
    | .tLam body => some (substExprTy0 ty body)
    | _ => (evalStep f).map (TargetExpr.tApp · ty)
  | .letE x r body =>
    if isValB r then some (substTerm x r body)
    else (evalStep r).map (fun r' => .letE x r' body)
  | .ifE c t f =>
    match c with
    | .litBool true => some t
    | .litBool false => some f
    | _ => (evalStep c).map (fun c' => .ifE c' t f)
  | .pair a b =>
    if isValB a then
      if isValB b then none
      else (evalStep b).map (TargetExpr.pair a)
    else
      (evalStep a).map (TargetExpr.pair · b)
  | .fst e =>
    if isValB e then
      match e with
      | .pair a _ => some a
      | _ => none
    else
      (evalStep e).map TargetExpr.fst
  | .snd e =>
    if isValB e then
      match e with
      | .pair _ b => some b
      | _ => none
    else
      (evalStep e).map TargetExpr.snd
  | .cons h t =>
    if isValB h then
      if isValB t then none
      else (evalStep t).map (TargetExpr.cons h)
    else
      (evalStep h).map (TargetExpr.cons · t)
  | .listRec a r s n c =>
    if isValB s then
      match s with
      | .nil _ => some n
      | .cons h t => some (.app (.app (.app c h) t) (.listRec a r t n c))
      | _ => none
    else
      (evalStep s).map (fun s' => .listRec a r s' n c)
  | .binOp op a b =>
    if isValB a then
      if isValB b then evalBinOp op a b
      else (evalStep b).map (TargetExpr.binOp op a)
    else
      (evalStep a).map (TargetExpr.binOp op · b)
  | .unOp op a =>
    if isValB a then evalUnOp op a
    else (evalStep a).map (TargetExpr.unOp op)
  | _ => none

/-- Computable multi-step CBV evaluator with fuel. -/
def evalSteps : Nat → TargetExpr → TargetExpr
  | 0, e => e
  | n + 1, e =>
    match evalStep e with
    | none => e
    | some e' => evalSteps n e'

/-- Soundness of computable `evalStep` with respect to `TStep`. -/
theorem evalStep_sound (e e' : TargetExpr) (h : evalStep e = some e') : TStep e e' := by
  induction e generalizing e' with
  | litInt _ | litBool _ | litUnit | var _ | lam _ _ _ | tLam _ | nil _ =>
    simp [evalStep] at h
  | app f a ihf iha =>
    simp only [evalStep] at h
    cases hvf : isValB f with
    | true =>
      simp only [hvf, ite_true] at h
      cases hva : isValB a with
      | true =>
        simp only [hva, ite_true] at h
        cases f with
        | lam x ty body =>
          simp only [Option.some.injEq] at h; subst h
          exact .appBeta hva
        | _ => simp at h
      | false =>
        simp only [hva, Bool.false_eq_true, ite_false] at h
        rcases Option.map_eq_some_iff.mp h with ⟨a', hs, rfl⟩
        exact .appR hvf (iha a' hs)
    | false =>
      simp only [hvf, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨f', hs, rfl⟩
      exact .appL (ihf f' hs)
  | tApp f ty ihf =>
    simp only [evalStep] at h
    cases f with
    | tLam body =>
      simp only [Option.some.injEq] at h; subst h
      exact .tAppBeta
    | _ =>
      rcases Option.map_eq_some_iff.mp h with ⟨f', hs, rfl⟩
      exact .tAppL (ihf f' hs)
  | letE x r body ihr _ =>
    simp only [evalStep] at h
    cases hvr : isValB r with
    | true =>
      simp only [hvr, ite_true, Option.some.injEq] at h; subst h
      exact .letVal hvr
    | false =>
      simp only [hvr, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨r', hs, rfl⟩
      exact .letRhs (ihr r' hs)
  | ifE c t f ihc _ _ =>
    simp only [evalStep] at h
    cases c with
    | litBool b =>
      cases b <;> (simp only [Option.some.injEq] at h; subst h)
      · exact .ifFalse
      · exact .ifTrue
    | _ =>
      rcases Option.map_eq_some_iff.mp h with ⟨c', hs, rfl⟩
      exact .ifCond (ihc c' hs)
  | pair a b iha ihb =>
    simp only [evalStep] at h
    cases hva : isValB a with
    | true =>
      simp only [hva, ite_true] at h
      cases hvb : isValB b with
      | true => simp [hvb] at h
      | false =>
        simp only [hvb, Bool.false_eq_true, ite_false] at h
        rcases Option.map_eq_some_iff.mp h with ⟨b', hs, rfl⟩
        exact .pairR hva (ihb b' hs)
    | false =>
      simp only [hva, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨a', hs, rfl⟩
      exact .pairL (iha a' hs)
  | fst e ih =>
    simp only [evalStep] at h
    cases hve : isValB e with
    | true =>
      simp only [hve, ite_true] at h
      cases e with
      | pair a b =>
        simp only [Option.some.injEq] at h; subst h
        simp only [isValB, Bool.and_eq_true] at hve
        exact .fstPair hve.1 hve.2
      | _ => simp at h
    | false =>
      simp only [hve, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨e1, hs, rfl⟩
      exact .fstE (ih e1 hs)
  | snd e ih =>
    simp only [evalStep] at h
    cases hve : isValB e with
    | true =>
      simp only [hve, ite_true] at h
      cases e with
      | pair a b =>
        simp only [Option.some.injEq] at h; subst h
        simp only [isValB, Bool.and_eq_true] at hve
        exact .sndPair hve.1 hve.2
      | _ => simp at h
    | false =>
      simp only [hve, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨e1, hs, rfl⟩
      exact .sndE (ih e1 hs)
  | cons hd tl ihh iht =>
    simp only [evalStep] at h
    cases hvh : isValB hd with
    | true =>
      simp only [hvh, ite_true] at h
      cases hvt : isValB tl with
      | true => simp [hvt] at h
      | false =>
        simp only [hvt, Bool.false_eq_true, ite_false] at h
        rcases Option.map_eq_some_iff.mp h with ⟨tl', hs, rfl⟩
        exact .consR hvh (iht tl' hs)
    | false =>
      simp only [hvh, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨hd', hs, rfl⟩
      exact .consL (ihh hd' hs)
  | listRec a r s n c ihs _ _ =>
    simp only [evalStep] at h
    cases hvs : isValB s with
    | true =>
      simp only [hvs, ite_true] at h
      cases s with
      | nil _ =>
        simp only [Option.some.injEq] at h; subst h
        exact .listRecNil
      | cons hd tl =>
        simp only [Option.some.injEq] at h; subst h
        simp only [isValB, Bool.and_eq_true] at hvs
        exact .listRecCons hvs.1 hvs.2
      | _ => simp at h
    | false =>
      simp only [hvs, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨s', hs, rfl⟩
      exact .listRecS (ihs s' hs)
  | binOp op a b iha ihb =>
    simp only [evalStep] at h
    cases hva : isValB a with
    | true =>
      simp only [hva, ite_true] at h
      cases hvb : isValB b with
      | true =>
        simp only [hvb, ite_true] at h
        exact .binOpVal h
      | false =>
        simp only [hvb, Bool.false_eq_true, ite_false] at h
        rcases Option.map_eq_some_iff.mp h with ⟨b', hs, rfl⟩
        exact .binOpR hva (ihb b' hs)
    | false =>
      simp only [hva, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨a', hs, rfl⟩
      exact .binOpL (iha a' hs)
  | unOp op a iha =>
    simp only [evalStep] at h
    cases hva : isValB a with
    | true =>
      simp only [hva, ite_true] at h
      exact .unOpVal h
    | false =>
      simp only [hva, Bool.false_eq_true, ite_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨a', hs, rfl⟩
      exact .unOpE (iha a' hs)

/-- Soundness of multi-step `evalSteps` with respect to `TStepStar`. -/
theorem evalSteps_sound (fuel : Nat) (e : TargetExpr) :
    TStepStar e (evalSteps fuel e) := by
  induction fuel generalizing e with
  | zero => exact .refl e
  | succ k ih =>
    simp only [evalSteps]
    cases hs : evalStep e with
    | none => exact .refl e
    | some e' => exact .step (evalStep_sound e e' hs) (ih e')

/-! ### Section 3: Target Typing, Substitution, Progress, & Preservation -/

/-- Translate a source monotype `Ty` into a target type `TargetTy`. -/
def transTy : Ty → TargetTy
  | .bvar i => .tBVar i
  | .tvar n => .tTVar n
  | .tInt => .tInt
  | .tBool => .tBool
  | .tUnit => .tUnit
  | .tArr a b => .tArr (transTy a) (transTy b)
  | .tPair a b => .tPair (transTy a) (transTy b)
  | .tList a => .tList (transTy a)

/-- `transTy` preserves bound-variable scoping. -/
theorem targetTyScoped_transTy {k : Nat} {τ : Ty} (hs : TyBVarScoped k τ) :
    TargetTyScoped k (transTy τ) := by
  induction τ with
  | bvar i => exact hs
  | tvar _ | tInt | tBool | tUnit => trivial
  | tArr a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tPair a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tList a iha => exact iha hs

/-- `transTy` commutes with `renBVar`. -/
theorem transTy_renBVar (r : Nat → Nat) (τ : Ty) :
    transTy (renBVar r τ) = renTargetTy r (transTy τ) := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [transTy, renBVar, renTargetTy, iha, ihb]
  | tPair a b iha ihb => simp [transTy, renBVar, renTargetTy, iha, ihb]
  | tList a iha => simp [transTy, renBVar, renTargetTy, iha]

/-- `transTy` commutes with `substBVar`. -/
theorem transTy_substBVar (σ : Nat → Ty) (τ : Ty) :
    transTy (substBVar σ τ) = substTargetTy (fun i => transTy (σ i)) (transTy τ) := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [transTy, substBVar, substTargetTy, iha, ihb]
  | tPair a b iha ihb => simp [transTy, substBVar, substTargetTy, iha, ihb]
  | tList a iha => simp [transTy, substBVar, substTargetTy, iha]

/-- `transTy` commutes with `instTy`. -/
theorem transTy_instTy (args : List Ty) (τ : Ty) :
    transTy (instTy args τ) = instTargetTy (args.map transTy) (transTy τ) := by
  unfold instTy instTargetTy
  rw [transTy_substBVar]
  apply substTargetTy_congr
  intro i
  unfold instSubst instTargetSubst
  by_cases hi : i < args.length
  · simp [hi]
  · simp [hi, transTy]

/-- Target term-variable typing context mapping `TVar` to `TargetTy`. -/
abbrev TargetCtx : Type := List (TVar × TargetTy)

/-- Look up the most recent binding for `x` in `Δ`. -/
def lookupTargetCtx : TargetCtx → TVar → Option TargetTy
  | [], _ => none
  | (y, T) :: rest, x => if y == x then some T else lookupTargetCtx rest x

/-- Rename bound type variables in every type stored in `Δ`. -/
def renTargetCtx (r : Nat → Nat) (Δ : TargetCtx) : TargetCtx :=
  Δ.map (fun (x, T) => (x, renTargetTy r T))

/-- Lift all bound type variables in `Δ` by `d`. -/
abbrev liftTargetCtx (d : Nat) (Δ : TargetCtx) : TargetCtx :=
  renTargetCtx (· + d) Δ

/-- Substitute bound type variables in every type stored in `Δ`. -/
def substTargetCtx (σ : Nat → TargetTy) (Δ : TargetCtx) : TargetCtx :=
  Δ.map (fun (x, T) => (x, substTargetTy σ T))

/-- Lookup commutes with `renTargetCtx`. -/
theorem lookupTargetCtx_ren (r : Nat → Nat) (Δ : TargetCtx) (x : TVar) :
    lookupTargetCtx (renTargetCtx r Δ) x = (lookupTargetCtx Δ x).map (renTargetTy r) := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, T⟩
    simp only [renTargetCtx, List.map_cons, lookupTargetCtx]
    split
    · rfl
    · exact ih

/-- Lookup commutes with `substTargetCtx`. -/
theorem lookupTargetCtx_subst (σ : Nat → TargetTy) (Δ : TargetCtx) (x : TVar) :
    lookupTargetCtx (substTargetCtx σ Δ) x = (lookupTargetCtx Δ x).map (substTargetTy σ) := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, T⟩
    simp only [substTargetCtx, List.map_cons, lookupTargetCtx]
    split
    · rfl
    · exact ih

/-- Explicitly-typed target Core `λ`-calculus typing judgment `Δ ; k ⊢ e : T`. -/
inductive TargetTyping : TargetCtx → Nat → TargetExpr → TargetTy → Prop where
  | litInt {Δ k} (n : Int) : TargetTyping Δ k (.litInt n) .tInt
  | litBool {Δ k} (b : Bool) : TargetTyping Δ k (.litBool b) .tBool
  | litUnit {Δ k} : TargetTyping Δ k .litUnit .tUnit
  | var {Δ k x T} (hlook : lookupTargetCtx Δ x = some T) :
      TargetTyping Δ k (.var x) T
  | lam {Δ k x argTy resTy body}
      (harg : TargetTyScoped k argTy)
      (hbody : TargetTyping ((x, argTy) :: Δ) k body resTy) :
      TargetTyping Δ k (.lam x argTy body) (.tArr argTy resTy)
  | app {Δ k f a dom cod}
      (hf : TargetTyping Δ k f (.tArr dom cod))
      (ha : TargetTyping Δ k a dom) :
      TargetTyping Δ k (.app f a) cod
  | tLam {Δ k body T}
      (hbody : TargetTyping (liftTargetCtx 1 Δ) (k + 1) body T) :
      TargetTyping Δ k (.tLam body) (.tForall T)
  | tApp {Δ k f body argTy}
      (hf : TargetTyping Δ k f (.tForall body))
      (harg : TargetTyScoped k argTy) :
      TargetTyping Δ k (.tApp f argTy) (substTargetTy0 argTy body)
  | letE {Δ k x rhs body T₁ T₂}
      (hrhs : TargetTyping Δ k rhs T₁)
      (hbody : TargetTyping ((x, T₁) :: Δ) k body T₂) :
      TargetTyping Δ k (.letE x rhs body) T₂
  | ifE {Δ k c t f T}
      (hc : TargetTyping Δ k c .tBool)
      (ht : TargetTyping Δ k t T)
      (hf : TargetTyping Δ k f T) :
      TargetTyping Δ k (.ifE c t f) T
  | pair {Δ k a b T₁ T₂}
      (ha : TargetTyping Δ k a T₁)
      (hb : TargetTyping Δ k b T₂) :
      TargetTyping Δ k (.pair a b) (.tPair T₁ T₂)
  | fst {Δ k e T₁ T₂}
      (he : TargetTyping Δ k e (.tPair T₁ T₂)) :
      TargetTyping Δ k (.fst e) T₁
  | snd {Δ k e T₁ T₂}
      (he : TargetTyping Δ k e (.tPair T₁ T₂)) :
      TargetTyping Δ k (.snd e) T₂
  | nil {Δ k T} (hT : TargetTyScoped k T) :
      TargetTyping Δ k (.nil T) (.tList T)
  | cons {Δ k h t T}
      (hh : TargetTyping Δ k h T)
      (ht : TargetTyping Δ k t (.tList T)) :
      TargetTyping Δ k (.cons h t) (.tList T)
  | listRec {Δ k a r s n c}
      (ha : TargetTyScoped k a)
      (hr : TargetTyScoped k r)
      (hs : TargetTyping Δ k s (.tList a))
      (hn : TargetTyping Δ k n r)
      (hc : TargetTyping Δ k c (.tArr a (.tArr (.tList a) (.tArr r r)))) :
      TargetTyping Δ k (.listRec a r s n c) r
  | binOp {Δ k op a b}
      (ha : TargetTyping Δ k a (transTy (binOpTypes op).1))
      (hb : TargetTyping Δ k b (transTy (binOpTypes op).2.1)) :
      TargetTyping Δ k (.binOp op a b) (transTy (binOpTypes op).2.2)
  | unOp {Δ k op a}
      (ha : TargetTyping Δ k a (transTy (unOpTypes op).1)) :
      TargetTyping Δ k (.unOp op a) (transTy (unOpTypes op).2)

/-- Typing derivation for right-nested dictionary record literals `dictTupleExpr`. -/
theorem targetTyping_dictTuple {Δ : TargetCtx} {k : Nat} :
    ∀ {es : List TargetExpr} {ts : List TargetTy},
    es.length = ts.length →
    (∀ (i : Nat) (e : TargetExpr) (T : TargetTy),
      es[i]? = some e → ts[i]? = some T → TargetTyping Δ k e T) →
    TargetTyping Δ k (dictTupleExpr es) (dictTupleTy ts)
  | [], [], _, _ => .litUnit
  | e :: es, T :: ts, hlen, helems =>
    .pair (helems 0 e T (by simp) (by simp))
      (targetTyping_dictTuple (by simpa using hlen)
        (fun i e' T' he' hT' => helems (i + 1) e' T' (by simpa using he') (by simpa using hT')))
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Typing derivation for projecting the `idx`-th field out of a `dictTupleTy ts` record. -/
theorem targetTyping_dictProj {Δ : TargetCtx} {k : Nat} :
    ∀ (idx : Nat) {e : TargetExpr} {ts : List TargetTy} {T : TargetTy},
    TargetTyping Δ k e (dictTupleTy ts) → ts[idx]? = some T →
    TargetTyping Δ k (dictProj idx e) T
  | 0, _, [], _, _, hget => by simp at hget
  | 0, _, T₀ :: _, _, he, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact .fst he
  | idx + 1, _, [], _, _, hget => by simp at hget
  | idx + 1, _, _ :: rest, _, he, hget =>
    targetTyping_dictProj idx (.snd he) (by simpa using hget)

/-- Context weakening / lookup-inclusion for `TargetTyping`. -/
theorem targetTyping_weaken {Δ₁ Δ₂ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy}
    (h : TargetTyping Δ₁ k e T)
    (hsub : ∀ x A, lookupTargetCtx Δ₁ x = some A → lookupTargetCtx Δ₂ x = some A) :
    TargetTyping Δ₂ k e T := by
  induction h generalizing Δ₂ with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook => exact .var (hsub _ _ hlook)
  | @lam Δ k x argTy resTy body harg _ ih =>
    refine .lam harg (ih ?_)
    intro y A hy
    simp only [lookupTargetCtx] at hy ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy, ite_true] at hy ⊢; exact hy
    · simp only [hxy, Bool.false_eq_true, ite_false] at hy ⊢; exact hsub y A hy
  | app _ _ ihf iha => exact .app (ihf hsub) (iha hsub)
  | @tLam Δ k body T _ ih =>
    refine .tLam (ih ?_)
    intro y A hy
    rw [lookupTargetCtx_ren] at hy ⊢
    cases hl : lookupTargetCtx Δ y with
    | none => simp [hl] at hy
    | some A₀ =>
      simp only [hl, Option.map_some, Option.some.injEq] at hy
      rw [hsub y A₀ hl]
      simp [hy]
  | tApp _ harg ihf => exact .tApp (ihf hsub) harg
  | @letE Δ k x rhs body T₁ T₂ _ _ ihr ihb =>
    refine .letE (ihr hsub) (ihb ?_)
    intro y A hy
    simp only [lookupTargetCtx] at hy ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy, ite_true] at hy ⊢; exact hy
    · simp only [hxy, Bool.false_eq_true, ite_false] at hy ⊢; exact hsub y A hy
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hsub) (iht hsub) (ihf hsub)
  | pair _ _ iha ihb => exact .pair (iha hsub) (ihb hsub)
  | fst _ ih => exact .fst (ih hsub)
  | snd _ ih => exact .snd (ih hsub)
  | nil hT => exact .nil hT
  | cons _ _ ihh iht => exact .cons (ihh hsub) (iht hsub)
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec ha hr (ihs hsub) (ihn hsub) (ihc hsub)
  | binOp _ _ iha ihb => exact .binOp (iha hsub) (ihb hsub)
  | unOp _ iha => exact .unOp (iha hsub)

/-- Helper: `binOpTypes` translated to `TargetTy` are invariant under `renTargetTy`. -/
theorem renTargetTy_binOpTypes (r : Nat → Nat) (op : BinOp) :
    renTargetTy r (transTy (binOpTypes op).1) = transTy (binOpTypes op).1 ∧
    renTargetTy r (transTy (binOpTypes op).2.1) = transTy (binOpTypes op).2.1 ∧
    renTargetTy r (transTy (binOpTypes op).2.2) = transTy (binOpTypes op).2.2 := by
  cases op <;> simp [binOpTypes, transTy, renTargetTy]

/-- Helper: `unOpTypes` translated to `TargetTy` are invariant under `renTargetTy`. -/
theorem renTargetTy_unOpTypes (r : Nat → Nat) (op : UnOp) :
    renTargetTy r (transTy (unOpTypes op).1) = transTy (unOpTypes op).1 ∧
    renTargetTy r (transTy (unOpTypes op).2) = transTy (unOpTypes op).2 := by
  cases op <;> simp [unOpTypes, transTy, renTargetTy]

/-- Helper: `binOpTypes` translated to `TargetTy` are invariant under `substTargetTy`. -/
theorem substTargetTy_binOpTypes (σ : Nat → TargetTy) (op : BinOp) :
    substTargetTy σ (transTy (binOpTypes op).1) = transTy (binOpTypes op).1 ∧
    substTargetTy σ (transTy (binOpTypes op).2.1) = transTy (binOpTypes op).2.1 ∧
    substTargetTy σ (transTy (binOpTypes op).2.2) = transTy (binOpTypes op).2.2 := by
  cases op <;> simp [binOpTypes, transTy, substTargetTy]

/-- Helper: `unOpTypes` translated to `TargetTy` are invariant under `substTargetTy`. -/
theorem substTargetTy_unOpTypes (σ : Nat → TargetTy) (op : UnOp) :
    substTargetTy σ (transTy (unOpTypes op).1) = transTy (unOpTypes op).1 ∧
    substTargetTy σ (transTy (unOpTypes op).2) = transTy (unOpTypes op).2 := by
  cases op <;> simp [unOpTypes, transTy, substTargetTy]

/-- Bound type-variable renaming preserves `TargetTyping`. -/
theorem targetTyping_renTy {Δ : TargetCtx} {k₁ k₂ : Nat} {r : Nat → Nat}
    {e : TargetExpr} {T : TargetTy}
    (h : TargetTyping Δ k₁ e T) (hr : ∀ i, i < k₁ → r i < k₂) :
    TargetTyping (renTargetCtx r Δ) k₂ (renExprTy r e) (renTargetTy r T) := by
  induction h generalizing k₂ r with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook => exact .var (by rw [lookupTargetCtx_ren, hlook]; rfl)
  | lam harg _ ih => exact .lam (targetTyScoped_ren hr harg) (ih hr)
  | app _ _ ihf iha => exact .app (ihf hr) (iha hr)
  | @tLam Δ k body T _ ih =>
    refine .tLam ?_
    have h1 := ih (k₂ := k₂ + 1) (r := upRen r) (fun i hi => by
      cases i with
      | zero => simp [upRen]
      | succ j => simp only [upRen]; have := hr j (by omega); omega)
    have hctx : renTargetCtx (upRen r) (liftTargetCtx 1 Δ) =
        liftTargetCtx 1 (renTargetCtx r Δ) := by
      simp only [renTargetCtx, liftTargetCtx, List.map_map]
      apply List.map_congr_left
      intro p _
      rcases p with ⟨x, A⟩
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      rw [renTargetTy_comp, renTargetTy_comp]
      rfl
    rwa [hctx] at h1
  | @tApp Δ k f body argTy _ harg ihf =>
    have h1 := TargetTyping.tApp (ihf hr) (targetTyScoped_ren hr harg)
    have heq : substTargetTy0 (renTargetTy r argTy) (renTargetTy (upRen r) body) =
        renTargetTy r (substTargetTy0 argTy body) := by
      unfold substTargetTy0
      rw [substTargetTy_renTargetTy, renTargetTy_substTargetTy]
      apply substTargetTy_congr
      intro i
      cases i <;> rfl
    rwa [heq] at h1
  | letE _ _ ihr ihb => exact .letE (ihr hr) (ihb hr)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hr) (iht hr) (ihf hr)
  | pair _ _ iha ihb => exact .pair (iha hr) (ihb hr)
  | fst _ ih => exact .fst (ih hr)
  | snd _ ih => exact .snd (ih hr)
  | nil hT => exact .nil (targetTyScoped_ren hr hT)
  | cons _ _ ihh iht => exact .cons (ihh hr) (iht hr)
  | listRec ha hr' _ _ _ ihs ihn ihc =>
    exact .listRec (targetTyScoped_ren hr ha) (targetTyScoped_ren hr hr')
      (ihs hr) (ihn hr) (ihc hr)
  | @binOp _ _ op _ _ _ _ iha ihb =>
    rcases renTargetTy_binOpTypes r op with ⟨h1, h2, h3⟩
    rw [h3]
    exact .binOp (h1 ▸ iha hr) (h2 ▸ ihb hr)
  | @unOp _ _ op _ _ iha =>
    rcases renTargetTy_unOpTypes r op with ⟨h1, h2⟩
    rw [h2]
    exact .unOp (h1 ▸ iha hr)

/-- Bound type-variable substitution preserves `TargetTyping`. -/
theorem targetTyping_substTy {Δ : TargetCtx} {k₁ k₂ : Nat} {σ : Nat → TargetTy}
    {e : TargetExpr} {T : TargetTy}
    (h : TargetTyping Δ k₁ e T) (hσ : ∀ i, i < k₁ → TargetTyScoped k₂ (σ i)) :
    TargetTyping (substTargetCtx σ Δ) k₂ (substExprTy σ e) (substTargetTy σ T) := by
  induction h generalizing k₂ σ with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook => exact .var (by rw [lookupTargetCtx_subst, hlook]; rfl)
  | lam harg _ ih => exact .lam (targetTyScoped_subst hσ harg) (ih hσ)
  | app _ _ ihf iha => exact .app (ihf hσ) (iha hσ)
  | @tLam Δ k body T _ ih =>
    refine .tLam ?_
    have h1 := ih (k₂ := k₂ + 1) (σ := upTySubst σ) (fun i hi => by
      cases i with
      | zero => simp [upTySubst, TargetTyScoped]
      | succ j =>
        simp only [upTySubst, liftTargetTy]
        exact targetTyScoped_ren (fun m hm => by omega) (hσ j (by omega)))
    have hctx : substTargetCtx (upTySubst σ) (liftTargetCtx 1 Δ) =
        liftTargetCtx 1 (substTargetCtx σ Δ) := by
      simp only [substTargetCtx, liftTargetCtx, renTargetCtx, List.map_map]
      apply List.map_congr_left
      intro p _
      rcases p with ⟨x, A⟩
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      rw [substTargetTy_renTargetTy, renTargetTy_substTargetTy]
      rfl
    rwa [hctx] at h1
  | @tApp Δ k f body argTy _ harg ihf =>
    have h1 := TargetTyping.tApp (ihf hσ) (targetTyScoped_subst hσ harg)
    have heq : substTargetTy0 (substTargetTy σ argTy) (substTargetTy (upTySubst σ) body) =
        substTargetTy σ (substTargetTy0 argTy body) := by
      unfold substTargetTy0
      rw [substTargetTy_comp, substTargetTy_comp]
      apply substTargetTy_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
        simp only [upTySubst, substTargetTy]
        have hlift := substTargetTy0_liftTargetTy1 (substTargetTy σ argTy) (σ j)
        simpa [substTargetTy0] using hlift
    rwa [heq] at h1
  | letE _ _ ihr ihb => exact .letE (ihr hσ) (ihb hσ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hσ) (iht hσ) (ihf hσ)
  | pair _ _ iha ihb => exact .pair (iha hσ) (ihb hσ)
  | fst _ ih => exact .fst (ih hσ)
  | snd _ ih => exact .snd (ih hσ)
  | nil hT => exact .nil (targetTyScoped_subst hσ hT)
  | cons _ _ ihh iht => exact .cons (ihh hσ) (iht hσ)
  | listRec ha hr' _ _ _ ihs ihn ihc =>
    exact .listRec (targetTyScoped_subst hσ ha) (targetTyScoped_subst hσ hr')
      (ihs hσ) (ihn hσ) (ihc hσ)
  | @binOp _ _ op _ _ _ _ iha ihb =>
    rcases substTargetTy_binOpTypes σ op with ⟨h1, h2, h3⟩
    rw [h3]
    exact .binOp (h1 ▸ iha hσ) (h2 ▸ ihb hσ)
  | @unOp _ _ op _ _ iha =>
    rcases substTargetTy_unOpTypes σ op with ⟨h1, h2⟩
    rw [h2]
    exact .unOp (h1 ▸ iha hσ)

/-- Closed value substitution preserves `TargetTyping`. -/
theorem targetTyping_substTerm_gen {Δ Δ' : TargetCtx} {k : Nat} {x : TVar} {Tₓ T : TargetTy}
    {e v : TargetExpr}
    (he : TargetTyping Δ k e T)
    (hv : TargetTyping [] k v Tₓ)
    (hctx : ∀ y A, lookupTargetCtx Δ y = some A →
      (y = x ∧ A = Tₓ) ∨ (y ≠ x ∧ lookupTargetCtx Δ' y = some A)) :
    TargetTyping Δ' k (substTerm x v e) T := by
  induction he generalizing Δ' v Tₓ with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | @var Δ k y A hlook =>
    simp only [substTerm]
    rcases hctx y A hlook with ⟨rfl, rfl⟩ | ⟨hne, hlook'⟩
    · simp only [beq_self_eq_true, ite_true]
      exact targetTyping_weaken hv (fun _ _ h => by simp [lookupTargetCtx] at h)
    · have hbeq : (y == x) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ite_false]
      exact .var hlook'
  | @lam Δ k y argTy resTy body harg hbody ih =>
    simp only [substTerm]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ite_true]
      have hy : y = x := beq_iff_eq.mp hyx
      subst hy
      refine .lam harg (targetTyping_weaken hbody ?_)
      intro z A hz
      simp only [lookupTargetCtx] at hz ⊢
      by_cases hzy : (y == z) = true
      · simp only [hzy, ite_true] at hz ⊢; exact hz
      · simp only [hzy, Bool.false_eq_true, ite_false] at hz ⊢
        rcases hctx z A hz with ⟨rfl, _⟩ | ⟨_, hz'⟩
        · simp at hzy
        · exact hz'
    · simp only [hyx]
      refine .lam harg (ih (Δ' := (y, argTy) :: Δ') hv ?_)
      intro z A hz
      simp only [lookupTargetCtx] at hz
      by_cases hyz : (y == z) = true
      · simp only [hyz, ite_true, Option.some.injEq] at hz
        have hzy : y = z := beq_iff_eq.mp hyz
        subst hzy; subst hz
        right
        refine ⟨fun h => hyx (beq_iff_eq.mpr h), ?_⟩
        simp [lookupTargetCtx]
      · simp only [hyz, Bool.false_eq_true, ite_false] at hz
        rcases hctx z A hz with ⟨rfl, rfl⟩ | ⟨hne, hz'⟩
        · left; exact ⟨rfl, rfl⟩
        · right
          refine ⟨hne, ?_⟩
          simp [lookupTargetCtx, hyz, hz']
  | app _ _ ihf iha => exact .app (ihf hv hctx) (iha hv hctx)
  | @tLam Δ k body T _ ih =>
    refine .tLam (ih (Δ' := liftTargetCtx 1 Δ')
      (targetTyping_renTy hv (fun i hi => by omega)) ?_)
    intro y A hy
    rw [lookupTargetCtx_ren] at hy
    cases hl : lookupTargetCtx Δ y with
    | none => simp [hl] at hy
    | some A₀ =>
      simp only [hl, Option.map_some, Option.some.injEq] at hy
      subst hy
      rcases hctx y A₀ hl with ⟨rfl, rfl⟩ | ⟨hne, hl'⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨hne, by rw [lookupTargetCtx_ren, hl']; rfl⟩
  | tApp _ harg ihf => exact .tApp (ihf hv hctx) harg
  | @letE Δ k y rhs body T₁ T₂ _ hbody ihr ihb =>
    simp only [substTerm]
    refine .letE (ihr hv hctx) ?_
    by_cases hyx : (y == x) = true
    · simp only [hyx, ite_true]
      have hy : y = x := beq_iff_eq.mp hyx
      subst hy
      refine targetTyping_weaken hbody ?_
      intro z A hz
      simp only [lookupTargetCtx] at hz ⊢
      by_cases hzy : (y == z) = true
      · simp only [hzy, ite_true] at hz ⊢; exact hz
      · simp only [hzy, Bool.false_eq_true, ite_false] at hz ⊢
        rcases hctx z A hz with ⟨rfl, _⟩ | ⟨_, hz'⟩
        · simp at hzy
        · exact hz'
    · simp only [hyx]
      refine ihb (Δ' := (y, T₁) :: Δ') hv ?_
      intro z A hz
      simp only [lookupTargetCtx] at hz
      by_cases hyz : (y == z) = true
      · simp only [hyz, ite_true, Option.some.injEq] at hz
        have hzy : y = z := beq_iff_eq.mp hyz
        subst hzy; subst hz
        right
        refine ⟨fun h => hyx (beq_iff_eq.mpr h), ?_⟩
        simp [lookupTargetCtx]
      · simp only [hyz, Bool.false_eq_true, ite_false] at hz
        rcases hctx z A hz with ⟨rfl, rfl⟩ | ⟨hne, hz'⟩
        · left; exact ⟨rfl, rfl⟩
        · right
          refine ⟨hne, ?_⟩
          simp [lookupTargetCtx, hyz, hz']
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hv hctx) (iht hv hctx) (ihf hv hctx)
  | pair _ _ iha ihb => exact .pair (iha hv hctx) (ihb hv hctx)
  | fst _ ih => exact .fst (ih hv hctx)
  | snd _ ih => exact .snd (ih hv hctx)
  | nil hT => exact .nil hT
  | cons _ _ ihh iht => exact .cons (ihh hv hctx) (iht hv hctx)
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec ha hr (ihs hv hctx) (ihn hv hctx) (ihc hv hctx)
  | binOp _ _ iha ihb => exact .binOp (iha hv hctx) (ihb hv hctx)
  | unOp _ iha => exact .unOp (iha hv hctx)

/-- Top-level single closed-value substitution lemma for `TargetTyping`. -/
theorem targetTyping_substTerm {Δ : TargetCtx} {k : Nat} {x : TVar} {Tₓ T : TargetTy}
    {e v : TargetExpr}
    (he : TargetTyping ((x, Tₓ) :: Δ) k e T)
    (hv : TargetTyping [] k v Tₓ) :
    TargetTyping Δ k (substTerm x v e) T := by
  refine targetTyping_substTerm_gen he hv ?_
  intro y A hy
  simp only [lookupTargetCtx] at hy
  by_cases hxy : (x == y) = true
  · simp only [hxy, ite_true, Option.some.injEq] at hy
    left
    exact ⟨(beq_iff_eq.mp hxy).symm, hy.symm⟩
  · simp only [hxy, Bool.false_eq_true, ite_false] at hy
    right
    exact ⟨fun h => hxy (beq_iff_eq.mpr h.symm), hy⟩

/-- Canonical-forms lemma for closed target values of function type. -/
theorem canonical_arr {v : TargetExpr} {A B : TargetTy}
    (ht : TargetTyping [] 0 v (.tArr A B)) (hv : IsVal v) :
    ∃ x body, v = .lam x A body := by
  cases v <;> try (simp [IsVal, isValB] at hv)
  all_goals cases ht
  exact ⟨_, _, rfl⟩

/-- Canonical-forms lemma for closed target values of universal type. -/
theorem canonical_forall {v : TargetExpr} {B : TargetTy}
    (ht : TargetTyping [] 0 v (.tForall B)) (hv : IsVal v) :
    ∃ body, v = .tLam body := by
  cases v <;> try (simp [IsVal, isValB] at hv)
  all_goals cases ht
  exact ⟨_, rfl⟩

/-- Canonical-forms lemma for closed target values of integer type. -/
theorem canonical_int {v : TargetExpr}
    (ht : TargetTyping [] 0 v .tInt) (hv : IsVal v) :
    ∃ n, v = .litInt n := by
  cases v <;> try (simp [IsVal, isValB] at hv)
  all_goals cases ht
  exact ⟨_, rfl⟩

/-- Canonical-forms lemma for closed target values of boolean type. -/
theorem canonical_bool {v : TargetExpr}
    (ht : TargetTyping [] 0 v .tBool) (hv : IsVal v) :
    ∃ b, v = .litBool b := by
  cases v <;> try (simp [IsVal, isValB] at hv)
  all_goals cases ht
  exact ⟨_, rfl⟩

/-- Canonical-forms lemma for closed target values of pair type. -/
theorem canonical_pair {v : TargetExpr} {A B : TargetTy}
    (ht : TargetTyping [] 0 v (.tPair A B)) (hv : IsVal v) :
    ∃ a b, v = .pair a b ∧ IsVal a ∧ IsVal b := by
  cases v <;> try (simp [IsVal, isValB] at hv)
  all_goals cases ht
  exact ⟨_, _, rfl, hv.1, hv.2⟩

/-- Canonical-forms lemma for closed target values of list type. -/
theorem canonical_list {v : TargetExpr} {A : TargetTy}
    (ht : TargetTyping [] 0 v (.tList A)) (hv : IsVal v) :
    v = .nil A ∨ ∃ h t, v = .cons h t ∧ IsVal h ∧ IsVal t := by
  cases v <;> try (simp [IsVal, isValB] at hv)
  all_goals cases ht
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, rfl, hv.1, hv.2⟩

/-- Progress for the explicitly-typed target Core `λ`-calculus:
every closed well-typed target expression is either a value or takes a CBV step. -/
theorem target_progress {e : TargetExpr} {T : TargetTy}
    (h : TargetTyping [] 0 e T) : IsVal e ∨ ∃ e', TStep e e' := by
  generalize hΔ : ([] : TargetCtx) = Δ at h
  generalize hk : (0 : Nat) = k at h
  induction h with
  | litInt _ => exact Or.inl rfl
  | litBool _ => exact Or.inl rfl
  | litUnit => exact Or.inl rfl
  | var hlook => subst hΔ; simp [lookupTargetCtx] at hlook
  | lam _ _ => exact Or.inl rfl
  | tLam _ => exact Or.inl rfl
  | nil _ => exact Or.inl rfl
  | @app _ _ f a dom cod hf ha ihf iha =>
    subst hΔ; subst hk
    rcases ihf rfl rfl with hvf | ⟨f', hf'⟩
    · rcases iha rfl rfl with hva | ⟨a', ha'⟩
      · rcases canonical_arr hf hvf with ⟨x, body, rfl⟩
        exact Or.inr ⟨_, .appBeta hva⟩
      · exact Or.inr ⟨_, .appR hvf ha'⟩
    · exact Or.inr ⟨_, .appL hf'⟩
  | @tApp _ _ f body argTy hf _ ihf =>
    subst hΔ; subst hk
    rcases ihf rfl rfl with hvf | ⟨f', hf'⟩
    · rcases canonical_forall hf hvf with ⟨b, rfl⟩
      exact Or.inr ⟨_, .tAppBeta⟩
    · exact Or.inr ⟨_, .tAppL hf'⟩
  | @letE _ _ x rhs body _ _ _ _ ihr _ =>
    subst hΔ; subst hk
    rcases ihr rfl rfl with hvr | ⟨r', hr'⟩
    · exact Or.inr ⟨_, .letVal hvr⟩
    · exact Or.inr ⟨_, .letRhs hr'⟩
  | @ifE _ _ c t f _ hc _ _ ihc _ _ =>
    subst hΔ; subst hk
    rcases ihc rfl rfl with hvc | ⟨c', hc'⟩
    · rcases canonical_bool hc hvc with ⟨b, rfl⟩
      cases b
      · exact Or.inr ⟨f, .ifFalse⟩
      · exact Or.inr ⟨t, .ifTrue⟩
    · exact Or.inr ⟨_, .ifCond hc'⟩
  | pair _ _ iha ihb =>
    subst hΔ; subst hk
    rcases iha rfl rfl with hva | ⟨a', ha'⟩
    · rcases ihb rfl rfl with hvb | ⟨b', hb'⟩
      · exact Or.inl (by simp [IsVal, isValB, hva, hvb])
      · exact Or.inr ⟨_, .pairR hva hb'⟩
    · exact Or.inr ⟨_, .pairL ha'⟩
  | @fst _ _ e _ _ he ih =>
    subst hΔ; subst hk
    rcases ih rfl rfl with hve | ⟨e', he'⟩
    · rcases canonical_pair he hve with ⟨a, b, rfl, hva, hvb⟩
      exact Or.inr ⟨a, .fstPair hva hvb⟩
    · exact Or.inr ⟨_, .fstE he'⟩
  | @snd _ _ e _ _ he ih =>
    subst hΔ; subst hk
    rcases ih rfl rfl with hve | ⟨e', he'⟩
    · rcases canonical_pair he hve with ⟨a, b, rfl, hva, hvb⟩
      exact Or.inr ⟨b, .sndPair hva hvb⟩
    · exact Or.inr ⟨_, .sndE he'⟩
  | cons _ _ ihh iht =>
    subst hΔ; subst hk
    rcases ihh rfl rfl with hvh | ⟨h', hh'⟩
    · rcases iht rfl rfl with hvt | ⟨t', ht'⟩
      · exact Or.inl (by simp [IsVal, isValB, hvh, hvt])
      · exact Or.inr ⟨_, .consR hvh ht'⟩
    · exact Or.inr ⟨_, .consL hh'⟩
  | @listRec _ _ a r s n c _ _ hs _ _ ihs _ _ =>
    subst hΔ; subst hk
    rcases ihs rfl rfl with hvs | ⟨s', hs'⟩
    · rcases canonical_list hs hvs with rfl | ⟨h, t, rfl, hvh, hvt⟩
      · exact Or.inr ⟨n, .listRecNil⟩
      · exact Or.inr ⟨_, .listRecCons hvh hvt⟩
    · exact Or.inr ⟨_, .listRecS hs'⟩
  | @binOp _ _ op a b ha hb iha ihb =>
    subst hΔ; subst hk
    rcases iha rfl rfl with hva | ⟨a', ha'⟩
    · rcases ihb rfl rfl with hvb | ⟨b', hb'⟩
      · cases op with
        | intEq | intLt | intAdd =>
          rcases canonical_int ha hva with ⟨na, rfl⟩
          rcases canonical_int hb hvb with ⟨nb, rfl⟩
          exact Or.inr ⟨_, .binOpVal rfl⟩
        | boolEq | boolAnd =>
          rcases canonical_bool ha hva with ⟨ba, rfl⟩
          rcases canonical_bool hb hvb with ⟨bb, rfl⟩
          exact Or.inr ⟨_, .binOpVal rfl⟩
      · exact Or.inr ⟨_, .binOpR hva hb'⟩
    · exact Or.inr ⟨_, .binOpL ha'⟩
  | @unOp _ _ op a ha iha =>
    subst hΔ; subst hk
    rcases iha rfl rfl with hva | ⟨a', ha'⟩
    · cases op with
      | intNeg =>
        rcases canonical_int ha hva with ⟨na, rfl⟩
        exact Or.inr ⟨_, .unOpVal rfl⟩
      | boolNot =>
        rcases canonical_bool ha hva with ⟨ba, rfl⟩
        exact Or.inr ⟨_, .unOpVal rfl⟩
    · exact Or.inr ⟨_, .unOpE ha'⟩

/-- Preservation (Subject Reduction) for the target Core `λ`-calculus. -/
theorem target_preservation {e e' : TargetExpr} {T : TargetTy}
    (ht : TargetTyping [] 0 e T) (hs : TStep e e') : TargetTyping [] 0 e' T := by
  generalize hΔ : ([] : TargetCtx) = Δ at ht
  generalize hk : (0 : Nat) = k at ht
  induction ht generalizing e' with
  | litInt _ | litBool _ | litUnit | lam _ _ | tLam _ | nil _ =>
    exact False.elim (tstep_val_not (by simp [IsVal, isValB]) hs)
  | var hlook => subst hΔ; simp [lookupTargetCtx] at hlook
  | @app _ _ f a dom cod hf ha ihf iha =>
    subst hΔ; subst hk
    cases hs with
    | appL hs' => exact .app (ihf hs' rfl rfl) ha
    | appR _ hs' => exact .app hf (iha hs' rfl rfl)
    | appBeta _ =>
      cases hf with
      | lam _ hbody => exact targetTyping_substTerm hbody ha
  | @tApp _ _ f body argTy hf harg ihf =>
    subst hΔ; subst hk
    cases hs with
    | tAppL hs' => exact .tApp (ihf hs' rfl rfl) harg
    | tAppBeta =>
      cases hf with
      | tLam hbody =>
        have hsub := targetTyping_substTy hbody (k₂ := 0)
          (σ := fun i => match i with | 0 => argTy | i + 1 => .tBVar i)
          (fun i hi => by
            cases i with
            | zero => exact harg
            | succ j => omega)
        simpa [substTargetCtx, liftTargetCtx, renTargetCtx, substExprTy0, substTargetTy0] using hsub
  | @letE _ _ x rhs body T₁ T₂ hrhs hbody ihr _ =>
    subst hΔ; subst hk
    cases hs with
    | letRhs hs' => exact .letE (ihr hs' rfl rfl) hbody
    | letVal _ => exact targetTyping_substTerm hbody hrhs
  | ifE hc ht hf ihc _ _ =>
    subst hΔ; subst hk
    cases hs with
    | ifCond hs' => exact .ifE (ihc hs' rfl rfl) ht hf
    | ifTrue => exact ht
    | ifFalse => exact hf
  | pair ha hb iha ihb =>
    subst hΔ; subst hk
    cases hs with
    | pairL hs' => exact .pair (iha hs' rfl rfl) hb
    | pairR _ hs' => exact .pair ha (ihb hs' rfl rfl)
  | fst he ih =>
    subst hΔ; subst hk
    cases hs with
    | fstE hs' => exact .fst (ih hs' rfl rfl)
    | fstPair _ _ => cases he with | pair ha _ => exact ha
  | snd he ih =>
    subst hΔ; subst hk
    cases hs with
    | sndE hs' => exact .snd (ih hs' rfl rfl)
    | sndPair _ _ => cases he with | pair _ hb => exact hb
  | cons hh ht ihh iht =>
    subst hΔ; subst hk
    cases hs with
    | consL hs' => exact .cons (ihh hs' rfl rfl) ht
    | consR _ hs' => exact .cons hh (iht hs' rfl rfl)
  | listRec ha hr hs' hn hc ihs _ _ =>
    subst hΔ; subst hk
    cases hs with
    | listRecS hstep => exact .listRec ha hr (ihs hstep rfl rfl) hn hc
    | listRecNil => exact hn
    | listRecCons _ _ =>
      cases hs' with
      | cons hh ht =>
        exact .app (.app (.app hc hh) ht) (.listRec ha hr ht hn hc)
  | @binOp _ _ op a b ha hb iha ihb =>
    subst hΔ; subst hk
    cases hs with
    | binOpL hs' => exact .binOp (iha hs' rfl rfl) hb
    | binOpR _ hs' => exact .binOp ha (ihb hs' rfl rfl)
    | binOpVal hev =>
      cases op <;> cases a <;> cases b <;> simp [evalBinOp, binOpTypes, transTy] at hev ⊢
      · subst hev; exact .litBool _
      · subst hev; exact .litBool _
      · subst hev; exact .litInt _
      · subst hev; exact .litBool _
      · subst hev; exact .litBool _
  | @unOp _ _ op a ha iha =>
    subst hΔ; subst hk
    cases hs with
    | unOpE hs' => exact .unOp (iha hs' rfl rfl)
    | unOpVal hev =>
      cases op <;> cases a <;> simp [evalUnOp, unOpTypes, transTy] at hev ⊢
      · subst hev; exact .litInt _
      · subst hev; exact .litBool _

/-- Multi-step Preservation for the target Core `λ`-calculus. -/
theorem target_preservation_star {e e' : TargetExpr} {T : TargetTy}
    (ht : TargetTyping [] 0 e T) (hstar : TStepStar e e') : TargetTyping [] 0 e' T := by
  induction hstar with
  | refl _ => exact ht
  | step hs _ ih => exact ih (target_preservation ht hs)

/-- Full Target Type Safety (Progress + Multi-Step Preservation):
no closed well-typed target expression can ever reach a stuck non-value state. -/
theorem target_type_safety {e e' : TargetExpr} {T : TargetTy}
    (ht : TargetTyping [] 0 e T) (hstar : TStepStar e e') :
    TargetTyping [] 0 e' T ∧ (IsVal e' ∨ ∃ e'', TStep e' e'') :=
  let ht' := target_preservation_star ht hstar
  ⟨ht', target_progress ht'⟩

/-! ### Section 4: Dictionary Types, Instance Implementations, & Elaboration (`Elab`) -/

/-- Fuel-bounded dictionary record type for class `c` at type `τ`:
a right-nested tuple (`dictTupleTy`) of direct superclass dictionaries followed by instantiated
method types. -/
def dictTyFuel : Nat → ClassEnv → ClassId → Ty → TargetTy
  | 0, _, _, _ => .tUnit
  | fuel + 1, E, c, τ =>
    match E.findClass c with
    | none => .tUnit
    | some cd =>
      dictTupleTy
        (cd.superclasses.map (fun s => dictTyFuel fuel E s τ) ++
         cd.methods.map (fun (_, mty) => transTy (instTy [τ] mty)))

/-- Dictionary target type `dictTy E ⟨c, τ⟩` using `E.classes.length` as superclass-depth fuel. -/
def dictTy (E : ClassEnv) (π : Pred) : TargetTy :=
  dictTyFuel E.classes.length E π.cls π.ty

/-- Under an acyclic superclass rank function `HasSuperRank E rank`, `dictTyFuel` stabilizes once
`rank c < fuel`. -/
theorem dictTyFuel_stable {E : ClassEnv} {rank : ClassId → Nat}
    (hr : HasSuperRank E rank) :
    ∀ (r : Nat) (c : ClassId) (τ : Ty) (cd : ClassDecl),
      E.findClass c = some cd → rank c ≤ r →
      ∀ (f₁ f₂ : Nat), rank c < f₁ → rank c < f₂ →
      dictTyFuel f₁ E c τ = dictTyFuel f₂ E c τ := by
  intro r
  induction r with
  | zero =>
    intro c τ cd hfc hle f₁ f₂ hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ k₁ =>
      cases f₂ with
      | zero => omega
      | succ k₂ =>
        simp only [dictTyFuel, hfc]
        congr 1
        congr 1
        apply List.map_congr_left
        intro s hs
        have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
        have hcls : cd.cls = c :=
          beq_iff_eq.mp (List.find?_some (p := fun d : ClassDecl => d.cls == c) hfc)
        have hsup := hr.2 cd hcd_mem s hs
        rw [hcls] at hsup
        omega
  | succ r' ih =>
    intro c τ cd hfc hle f₁ f₂ hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ k₁ =>
      cases f₂ with
      | zero => omega
      | succ k₂ =>
        simp only [dictTyFuel, hfc]
        congr 1
        congr 1
        apply List.map_congr_left
        intro s hs
        have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
        have hcls : cd.cls = c :=
          beq_iff_eq.mp (List.find?_some (p := fun d : ClassDecl => d.cls == c) hfc)
        rcases hr.2 cd hcd_mem s hs with ⟨⟨sd, hfs⟩, hlt⟩
        rw [hcls] at hlt
        exact ih s τ sd hfs (by omega) k₁ k₂ (by omega) (by omega)

/-- Exact unfolding of `dictTy E ⟨c, τ⟩` for any declared class `c` in an acyclic environment:
its components are the direct superclass `dictTy`s followed by the instantiated method types. -/
theorem dictTy_unfold {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {c : ClassId} {cd : ClassDecl} (hfc : E.findClass c = some cd) (τ : Ty) :
    dictTy E ⟨c, τ⟩ =
      dictTupleTy
        (cd.superclasses.map (fun s => dictTy E ⟨s, τ⟩) ++
         cd.methods.map (fun (_, mty) => transTy (instTy [τ] mty))) := by
  rcases hwf.acyclic with ⟨rank, hr⟩
  have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
  have hcls : cd.cls = c :=
    beq_iff_eq.mp (List.find?_some (p := fun d : ClassDecl => d.cls == c) hfc)
  have hrc : rank c < E.classes.length := by
    have := hr.1 cd hcd_mem; rwa [hcls] at this
  cases hlen : E.classes.length with
  | zero => omega
  | succ m =>
    unfold dictTy
    simp only [hlen, dictTyFuel, hfc]
    congr 1
    congr 1
    apply List.map_congr_left
    intro s hs
    rcases hr.2 cd hcd_mem s hs with ⟨⟨sd, hfs⟩, hlt⟩
    rw [hcls] at hlt
    exact dictTyFuel_stable hr (rank s) s τ sd hfs (Nat.le_refl _) m (m + 1) (by omega) (by omega)

/-- Scoping preservation for `dictTyFuel`. -/
theorem targetTyScoped_dictTyFuel {E : ClassEnv} (hwf : WellFormedClassEnv E) :
    ∀ (fuel k : Nat) (c : ClassId) {τ : Ty}, TyBVarScoped k τ →
    TargetTyScoped k (dictTyFuel fuel E c τ)
  | 0, _, _, _, _ => trivial
  | fuel + 1, k, c, τ, hτ => by
    simp only [dictTyFuel]
    cases hfc : E.findClass c with
    | none => trivial
    | some cd =>
      apply targetTyScoped_dictTupleTy
      intro t ht
      rcases List.mem_append.mp ht with hsup | hmeth
      · rcases List.mem_map.mp hsup with ⟨s, _, rfl⟩
        exact targetTyScoped_dictTyFuel hwf fuel k s hτ
      · rcases List.mem_map.mp hmeth with ⟨p, hp, rfl⟩
        have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
        have hmwf := (hwf.methods_wf cd hcd_mem p hp).1
        apply targetTyScoped_transTy
        apply tyBVarScoped_instTy (fun u hu => by simp at hu; subst hu; exact hτ)
        exact tyBVarScoped_mono (by simp) hmwf

/-- Scoping preservation for `dictTy`. -/
theorem targetTyScoped_dictTy {E : ClassEnv} (hwf : WellFormedClassEnv E) {k : Nat} {π : Pred}
    (hπ : PredScoped k π) : TargetTyScoped k (dictTy E π) :=
  targetTyScoped_dictTyFuel hwf E.classes.length k π.cls hπ

/-- `dictTyFuel` commutes with bound-variable renaming `renBVar`. -/
theorem dictTyFuel_ren {E : ClassEnv} (hwf : WellFormedClassEnv E) :
    ∀ (fuel : Nat) (r : Nat → Nat) (c : ClassId) (τ : Ty),
    dictTyFuel fuel E c (renBVar r τ) = renTargetTy r (dictTyFuel fuel E c τ)
  | 0, _, _, _ => rfl
  | fuel + 1, r, c, τ => by
    simp only [dictTyFuel]
    cases hfc : E.findClass c with
    | none => rfl
    | some cd =>
      simp only [renTargetTy_dictTupleTy, List.map_append, List.map_map]
      congr 1
      congr 1
      · apply List.map_congr_left
        intro s _
        exact dictTyFuel_ren hwf fuel r s τ
      · apply List.map_congr_left
        intro p hp
        have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
        have hmwf := (hwf.methods_wf cd hcd_mem p hp).1
        simp only [Function.comp_apply]
        rw [← transTy_renBVar]
        congr 1
        unfold instTy
        rw [renBVar_substBVar]
        symm
        apply substBVar_congr_scoped hmwf
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rfl

/-- `dictTy` commutes with bound-variable renaming. -/
theorem dictTy_ren {E : ClassEnv} (hwf : WellFormedClassEnv E) (r : Nat → Nat) (π : Pred) :
    dictTy E (renPred r π) = renTargetTy r (dictTy E π) :=
  dictTyFuel_ren hwf E.classes.length r π.cls π.ty

/-- `dictTyFuel` commutes with `substBVar`. -/
theorem dictTyFuel_substBVar {E : ClassEnv} (hwf : WellFormedClassEnv E) :
    ∀ (fuel : Nat) (σ : Nat → Ty) (c : ClassId) (τ : Ty),
    dictTyFuel fuel E c (substBVar σ τ) =
      substTargetTy (fun i => transTy (σ i)) (dictTyFuel fuel E c τ)
  | 0, _, _, _ => rfl
  | fuel + 1, σ, c, τ => by
    simp only [dictTyFuel]
    cases hfc : E.findClass c with
    | none => rfl
    | some cd =>
      simp only [substTargetTy_dictTupleTy, List.map_append, List.map_map]
      congr 1
      congr 1
      · apply List.map_congr_left
        intro s _
        exact dictTyFuel_substBVar hwf fuel σ s τ
      · apply List.map_congr_left
        intro p hp
        have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
        have hmwf := (hwf.methods_wf cd hcd_mem p hp).1
        simp only [Function.comp_apply]
        rw [← transTy_substBVar, substBVar_instTy_single hmwf]

/-- `dictTy` commutes with `instPred`. -/
theorem dictTy_inst {E : ClassEnv} (hwf : WellFormedClassEnv E) (args : List Ty) (π : Pred) :
    dictTy E (instPred args π) = instTargetTy (args.map transTy) (dictTy E π) := by
  unfold dictTy instPred instTargetTy
  rw [instTy, dictTyFuel_substBVar hwf]
  apply substTargetTy_congr
  intro i
  unfold instSubst instTargetSubst
  by_cases hi : i < args.length
  · simp [hi]
  · simp [hi, transTy]

/-- Translate a source polymorphic qualified `Scheme` into a target `TargetTy`:
`∀ α₀..α_{arity-1}. dictTy P₀ → ... → dictTy P_{m-1} → transTy τ`. -/
def transScheme (E : ClassEnv) (σ : Scheme) : TargetTy :=
  wrapForall σ.arity (wrapArrows (σ.qual.preds.map (dictTy E)) (transTy σ.qual.ty))

/-- `transScheme` on a monotype scheme `monoScheme τ` is simply `transTy τ`. -/
theorem transScheme_mono (E : ClassEnv) (τ : Ty) :
    transScheme E (monoScheme τ) = transTy τ := rfl

/-- Helper: `upRen` iterated `n` times on `(· + d)` equals `shiftRen n d`. -/
theorem upRen_iter_shift (n d : Nat) :
    Nat.repeat upRen n (· + d) = shiftRen n d := by
  induction n with
  | zero =>
    funext i; simp [Nat.repeat, shiftRen]
  | succ k ih =>
    funext i
    simp only [Nat.repeat, ih]
    cases i with
    | zero => simp [upRen, shiftRen]
    | succ j =>
      simp only [upRen, shiftRen]
      by_cases h : j < k
      · have h' : j + 1 < k + 1 := by omega
        simp [h, h']
      · have h' : ¬ j + 1 < k + 1 := by omega
        simp [h, h']
        omega

/-- Helper: `renTargetTy r (wrapForall n T) = wrapForall n (renTargetTy (Nat.repeat upRen n r) T)`. -/
theorem renTargetTy_wrapForall (n : Nat) (r : Nat → Nat) (T : TargetTy) :
    renTargetTy r (wrapForall n T) = wrapForall n (renTargetTy (Nat.repeat upRen n r) T) := by
  induction n generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [wrapForall, renTargetTy, TargetTy.tForall.injEq]
    rw [ih (upRen r)]
    have hrep : Nat.repeat upRen k (upRen r) = Nat.repeat upRen (k + 1) r := by
      clear ih
      induction k with
      | zero => rfl
      | succ m ihm => simp [Nat.repeat, ihm]
    rw [hrep]

/-- `transScheme` commutes with `liftScheme d`. -/
theorem transScheme_lift {E : ClassEnv} (hwf : WellFormedClassEnv E) (d : Nat) (σ : Scheme) :
    transScheme E (liftScheme d σ) = liftTargetTy d (transScheme E σ) := by
  unfold transScheme liftScheme liftTargetTy
  rw [renTargetTy_wrapForall, upRen_iter_shift, renTargetTy_wrapArrows]
  congr 1
  rw [List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    exact dictTy_ren hwf (shiftRen σ.arity d) p
  · exact transTy_renBVar (shiftRen σ.arity d) σ.qual.ty

/-- Target type of an instance dictionary transformer for `inst : InstDecl`. -/
def instDictTy (E : ClassEnv) (inst : InstDecl) : TargetTy :=
  wrapForall inst.arity
    (wrapArrows (inst.context.map (dictTy E)) (dictTy E ⟨inst.cls, inst.headTy⟩))

/-- Every instance dictionary type in a well-formed class environment is closed (`TargetTyScoped 0`). -/
theorem instDictTy_closed {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {inst : InstDecl} (hmem : inst ∈ E.instances) :
    TargetTyScoped 0 (instDictTy E inst) := by
  have hwf_i := hwf.insts_wf inst hmem
  unfold instDictTy
  apply targetTyScoped_wrapForall
  apply targetTyScoped_wrapArrows
  · intro a ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    exact targetTyScoped_dictTy hwf (by simpa [PredScoped] using (hwf_i.2.2 p hp).1)
  · exact targetTyScoped_dictTy hwf (by simpa [PredScoped] using hwf_i.1)

/-- Concrete instance-dictionary implementation environment mapping each instance to a target term. -/
structure InstDictEnv (E : ClassEnv) where
  -- Target dictionary-transformer term implementing each declared instance.
  impl : InstDecl → TargetExpr

/-- Well-typedness of an `InstDictEnv`: every declared instance in `E` is implemented by a closed
target term of type `instDictTy E inst`. -/
def WellTypedInstEnv (E : ClassEnv) (instEnv : InstDictEnv E) : Prop :=
  ∀ inst, inst ∈ E.instances → TargetTyping [] 0 (instEnv.impl inst) (instDictTy E inst)

/-- Target dictionary context encoding `P` starting at index `offset`. -/
def dictEnv (E : ClassEnv) (offset : Nat) : List Pred → TargetCtx
  | [] => []
  | π :: ps => (.dict offset, dictTy E π) :: dictEnv E (offset + 1) ps

/-- Target source-variable context encoding `Γ`. -/
def srcEnv (E : ClassEnv) (Γ : SrcCtx) : TargetCtx :=
  Γ.map (fun (x, σ) => (.src x, transScheme E σ))

/-- Combined target typing context `⟦P, Γ⟧` for source elaboration. -/
def transEnv (E : ClassEnv) (P : List Pred) (Γ : SrcCtx) : TargetCtx :=
  dictEnv E 0 P ++ srcEnv E Γ

/-- Lookup of `.dict i` in `dictEnv E offset P`. -/
theorem lookupTargetCtx_dictEnv (E : ClassEnv) (offset : Nat) (P : List Pred) (i : Nat) :
    lookupTargetCtx (dictEnv E offset P) (.dict i) =
      if offset ≤ i then (P[i - offset]?).map (dictTy E) else none := by
  induction P generalizing offset with
  | nil => simp [dictEnv, lookupTargetCtx]
  | cons π ps ih =>
    simp only [dictEnv, lookupTargetCtx]
    by_cases heq : (TVar.dict offset == TVar.dict i) = true
    · have hoi : offset = i := TVar.dict.inj (beq_iff_eq.mp heq)
      subst hoi
      simp
    · have hne : offset ≠ i := fun h => heq (by subst h; exact beq_self_eq_true _)
      simp only [heq, Bool.false_eq_true, ite_false, ih]
      by_cases hle : offset ≤ i
      · have hlt : offset + 1 ≤ i := by omega
        have hsub : i - offset = (i - (offset + 1)) + 1 := by omega
        simp [hle, hlt, hsub]
      · have hlt : ¬ offset + 1 ≤ i := by omega
        simp [hle, hlt]

/-- Lookup of `.src x` skips `dictEnv` completely. -/
theorem lookupTargetCtx_dictEnv_src (E : ClassEnv) (offset : Nat) (P : List Pred) (x : VarId) :
    lookupTargetCtx (dictEnv E offset P) (.src x) = none := by
  induction P generalizing offset with
  | nil => rfl
  | cons _ ps ih =>
    simp only [dictEnv, lookupTargetCtx]
    exact ih (offset + 1)

/-- Lookup in `Δ₁ ++ Δ₂`. -/
theorem lookupTargetCtx_append (Δ₁ Δ₂ : TargetCtx) (x : TVar) :
    lookupTargetCtx (Δ₁ ++ Δ₂) x =
      match lookupTargetCtx Δ₁ x with
      | some T => some T
      | none => lookupTargetCtx Δ₂ x := by
  induction Δ₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, T⟩
    simp only [List.cons_append, lookupTargetCtx]
    split
    · rfl
    · exact ih

/-- Lookup of `.dict i` in `transEnv E P Γ`. -/
theorem lookupTargetCtx_transEnv_dict (E : ClassEnv) (P : List Pred) (Γ : SrcCtx)
    {i : Nat} {π : Pred} (hi : P[i]? = some π) :
    lookupTargetCtx (transEnv E P Γ) (.dict i) = some (dictTy E π) := by
  unfold transEnv
  rw [lookupTargetCtx_append, lookupTargetCtx_dictEnv]
  simp [hi]

/-- Lookup of `.src x` in `transEnv E P Γ`. -/
theorem lookupTargetCtx_transEnv_src (E : ClassEnv) (P : List Pred) (Γ : SrcCtx) (x : VarId) :
    lookupTargetCtx (transEnv E P Γ) (.src x) = (lookupSrcCtx Γ x).map (transScheme E) := by
  unfold transEnv
  rw [lookupTargetCtx_append, lookupTargetCtx_dictEnv_src]
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [srcEnv, List.map_cons, lookupTargetCtx, lookupSrcCtx]
    by_cases hxy : (y == x) = true
    · have hyx : y = x := beq_iff_eq.mp hxy
      subst hyx
      simp
    · have hne : y ≠ x := fun h => hxy (beq_iff_eq.mpr h)
      have htv : (TVar.src y == TVar.src x) = false :=
        beq_false_of_ne (fun h => hne (TVar.src.inj h))
      simp [hxy, htv]
      exact ih

mutual

/-- Dictionary-passing elaboration of a single constraint entailment derivation `P ⊢_E π` into a
target dictionary expression. -/
def elabEntails {E : ClassEnv} (instEnv : InstDictEnv E) {P : List Pred} {π : Pred} :
    EntailsDeriv E P π → TargetExpr
  | .byAssump i _ _ => .var (.dict i)
  | .bySuper _ _ _ j _ d => dictProj j (elabEntails instEnv d)
  | .byInst inst _ args _ subs =>
    applyArgs (applyTArgs (instEnv.impl inst) (args.map transTy))
      (elabEntailsList instEnv subs)

/-- Dictionary-passing elaboration of a list of constraint derivations `P ⊢_E Q`. -/
def elabEntailsList {E : ClassEnv} (instEnv : InstDictEnv E) {P Q : List Pred} :
    EntailsListDeriv E P Q → List TargetExpr
  | .nil => []
  | .cons hd tl => elabEntails instEnv hd :: elabEntailsList instEnv tl

end

/-- Wadler–Blott dictionary-passing elaboration judgment `E ; P ; Γ ⊢_k e : τ ⇝ t`.
Every rule mirrors `SrcHasType` while explicitly synthesizing dictionary projections for
overloaded methods, dictionary arguments for polymorphic instantiations, and dictionary
abstractions for qualified `letPoly` bindings. -/
inductive Elab (E : ClassEnv) (instEnv : InstDictEnv E) :
    List Pred → SrcCtx → Nat → SrcExpr → Ty → TargetExpr → Prop where
  | litInt {P Γ k} (n : Int) :
      Elab E instEnv P Γ k (.litInt n) .tInt (.litInt n)
  | litBool {P Γ k} (b : Bool) :
      Elab E instEnv P Γ k (.litBool b) .tBool (.litBool b)
  | litUnit {P Γ k} :
      Elab E instEnv P Γ k .litUnit .tUnit .litUnit
  | var {P Γ k} {x : VarId} {σ : Scheme} {args : List Ty}
      (hlook : lookupSrcCtx Γ x = some σ)
      (hlen : args.length = σ.arity)
      (hargs : ∀ t, t ∈ args → TyBVarScoped k t)
      (ds : EntailsListDeriv E P (σ.qual.preds.map (instPred args))) :
      Elab E instEnv P Γ k (.var x args) (instTy args σ.qual.ty)
        (applyArgs (applyTArgs (.var (.src x)) (args.map transTy))
          (elabEntailsList instEnv ds))
  | method {P Γ k} {c : ClassId} {m : MethodId} {τ mty : Ty} {mIdx : Nat}
      (hmeth : E.findMethodWithIdx c m = some (mIdx, mty))
      (hτ : TyBVarScoped k τ)
      (d : EntailsDeriv E P ⟨c, τ⟩) :
      Elab E instEnv P Γ k (.method c m τ) (instTy [τ] mty)
        (dictProj ((E.superclassesOf c).length + mIdx) (elabEntails instEnv d))
  | lam {P Γ k} {x : VarId} {argTy resTy : Ty} {body : SrcExpr} {tbody : TargetExpr}
      (harg : TyBVarScoped k argTy)
      (hbody : Elab E instEnv P ((x, monoScheme argTy) :: Γ) k body resTy tbody) :
      Elab E instEnv P Γ k (.lam x argTy body) (.tArr argTy resTy)
        (.lam (.src x) (transTy argTy) tbody)
  | app {P Γ k} {fn arg : SrcExpr} {dom cod : Ty} {tfn targ : TargetExpr}
      (hfn : Elab E instEnv P Γ k fn (.tArr dom cod) tfn)
      (harg : Elab E instEnv P Γ k arg dom targ) :
      Elab E instEnv P Γ k (.app fn arg) cod (.app tfn targ)
  | letPoly {P Γ k} {x : VarId} {σ : Scheme} {rhs body : SrcExpr} {τ : Ty}
      {trhs tbody : TargetExpr}
      (hσ : SchemeScoped k σ)
      (hrhs : Elab E instEnv (P.map (liftPred σ.arity) ++ σ.qual.preds)
        (liftSrcCtx σ.arity Γ) (σ.arity + k) rhs σ.qual.ty trhs)
      (hbody : Elab E instEnv P ((x, σ) :: Γ) k body τ tbody) :
      Elab E instEnv P Γ k (.letPoly x σ rhs body) τ
        (.letE (.src x)
          (wrapTLam σ.arity (wrapDictLams P.length (σ.qual.preds.map (dictTy E)) trhs))
          tbody)
  | ifE {P Γ k} {c t f : SrcExpr} {τ : Ty} {tc tt tf : TargetExpr}
      (hc : Elab E instEnv P Γ k c .tBool tc)
      (ht : Elab E instEnv P Γ k t τ tt)
      (hf : Elab E instEnv P Γ k f τ tf) :
      Elab E instEnv P Γ k (.ifE c t f) τ (.ifE tc tt tf)
  | pair {P Γ k} {a b : SrcExpr} {τ₁ τ₂ : Ty} {ta tb : TargetExpr}
      (ha : Elab E instEnv P Γ k a τ₁ ta)
      (hb : Elab E instEnv P Γ k b τ₂ tb) :
      Elab E instEnv P Γ k (.pair a b) (.tPair τ₁ τ₂) (.pair ta tb)
  | fst {P Γ k} {e : SrcExpr} {τ₁ τ₂ : Ty} {te : TargetExpr}
      (he : Elab E instEnv P Γ k e (.tPair τ₁ τ₂) te) :
      Elab E instEnv P Γ k (.fst e) τ₁ (.fst te)
  | snd {P Γ k} {e : SrcExpr} {τ₁ τ₂ : Ty} {te : TargetExpr}
      (he : Elab E instEnv P Γ k e (.tPair τ₁ τ₂) te) :
      Elab E instEnv P Γ k (.snd e) τ₂ (.snd te)
  | nil {P Γ k} {τ : Ty} (hτ : TyBVarScoped k τ) :
      Elab E instEnv P Γ k (.nil τ) (.tList τ) (.nil (transTy τ))
  | cons {P Γ k} {hd tl : SrcExpr} {τ : Ty} {thd ttl : TargetExpr}
      (hhd : Elab E instEnv P Γ k hd τ thd)
      (htl : Elab E instEnv P Γ k tl (.tList τ) ttl) :
      Elab E instEnv P Γ k (.cons hd tl) (.tList τ) (.cons thd ttl)
  | listRec {P Γ k} {a r : Ty} {scrut onNil onCons : SrcExpr}
      {tscrut tonNil tonCons : TargetExpr}
      (ha : TyBVarScoped k a)
      (hr : TyBVarScoped k r)
      (hscrut : Elab E instEnv P Γ k scrut (.tList a) tscrut)
      (hnil : Elab E instEnv P Γ k onNil r tonNil)
      (hcons : Elab E instEnv P Γ k onCons (.tArr a (.tArr (.tList a) (.tArr r r))) tonCons) :
      Elab E instEnv P Γ k (.listRec a r scrut onNil onCons) r
        (.listRec (transTy a) (transTy r) tscrut tonNil tonCons)
  | binOp {P Γ k} {op : BinOp} {lhs rhs : SrcExpr} {tlhs trhs : TargetExpr}
      (hlhs : Elab E instEnv P Γ k lhs (binOpTypes op).1 tlhs)
      (hrhs : Elab E instEnv P Γ k rhs (binOpTypes op).2.1 trhs) :
      Elab E instEnv P Γ k (.binOp op lhs rhs) (binOpTypes op).2.2 (.binOp op tlhs trhs)
  | unOp {P Γ k} {op : UnOp} {arg : SrcExpr} {targ : TargetExpr}
      (harg : Elab E instEnv P Γ k arg (unOpTypes op).1 targ) :
      Elab E instEnv P Γ k (.unOp op arg) (unOpTypes op).2 (.unOp op targ)

/-- Erasure: every dictionary-passing elaboration `Elab E instEnv P Γ k e τ t` witnesses the
corresponding declarative typing judgment `SrcHasType E P Γ k e τ`. -/
theorem elab_to_srcHasType {E : ClassEnv} {instEnv : InstDictEnv E}
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty} {t : TargetExpr}
    (h : Elab E instEnv P Γ k e τ t) : SrcHasType E P Γ k e τ := by
  induction h with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook hlen hargs ds => exact .var hlook hlen hargs ⟨ds⟩
  | method hmeth hτ d =>
    exact .method (by simp [ClassEnv.methodTyOf, hmeth]) hτ ⟨d⟩
  | lam harg _ ih => exact .lam harg ih
  | app _ _ ihf iha => exact .app ihf iha
  | letPoly hσ _ _ ihr ihb => exact .letPoly hσ ihr ihb
  | ifE _ _ _ ihc iht ihf => exact .ifE ihc iht ihf
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | nil hτ => exact .nil hτ
  | cons _ _ ihh iht => exact .cons ihh iht
  | listRec ha hr _ _ _ ihs ihn ihc => exact .listRec ha hr ihs ihn ihc
  | binOp _ _ ihl ihr => exact .binOp ihl ihr
  | unOp _ ih => exact .unOp ih

/-- Existence of elaboration: every declarative source typing derivation `SrcHasType E P Γ k e τ`
admits at least one dictionary-passing elaboration `t`. -/
theorem srcHasType_to_elab {E : ClassEnv} (instEnv : InstDictEnv E)
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty}
    (h : SrcHasType E P Γ k e τ) : ∃ t, Elab E instEnv P Γ k e τ t := by
  induction h with
  | litInt n => exact ⟨_, .litInt n⟩
  | litBool b => exact ⟨_, .litBool b⟩
  | litUnit => exact ⟨_, .litUnit⟩
  | var hlook hlen hargs hent =>
    rcases hent with ⟨ds⟩
    exact ⟨_, .var hlook hlen hargs ds⟩
  | @method P Γ k c m τ mty hmeth hτ hent =>
    rcases hent with ⟨d⟩
    unfold ClassEnv.methodTyOf at hmeth
    cases hfm : E.findMethodWithIdx c m with
    | none => simp [hfm] at hmeth
    | some p =>
      simp only [hfm, Option.map_some, Option.some.injEq] at hmeth
      subst hmeth
      exact ⟨_, .method hfm hτ d⟩
  | lam harg _ ih =>
    rcases ih with ⟨tb, htb⟩
    exact ⟨_, .lam harg htb⟩
  | app _ _ ihf iha =>
    rcases ihf with ⟨tf, htf⟩
    rcases iha with ⟨ta, hta⟩
    exact ⟨_, .app htf hta⟩
  | letPoly hσ _ _ ihr ihb =>
    rcases ihr with ⟨tr, htr⟩
    rcases ihb with ⟨tb, htb⟩
    exact ⟨_, .letPoly hσ htr htb⟩
  | ifE _ _ _ ihc iht ihf =>
    rcases ihc with ⟨tc, htc⟩
    rcases iht with ⟨tt, htt⟩
    rcases ihf with ⟨tf, htf⟩
    exact ⟨_, .ifE htc htt htf⟩
  | pair _ _ iha ihb =>
    rcases iha with ⟨ta, hta⟩
    rcases ihb with ⟨tb, htb⟩
    exact ⟨_, .pair hta htb⟩
  | fst _ ih => rcases ih with ⟨te, hte⟩; exact ⟨_, .fst hte⟩
  | snd _ ih => rcases ih with ⟨te, hte⟩; exact ⟨_, .snd hte⟩
  | nil hτ => exact ⟨_, .nil hτ⟩
  | cons _ _ ihh iht =>
    rcases ihh with ⟨th, hth⟩
    rcases iht with ⟨tt, htt⟩
    exact ⟨_, .cons hth htt⟩
  | listRec ha hr _ _ _ ihs ihn ihc =>
    rcases ihs with ⟨ts, hts⟩
    rcases ihn with ⟨tn, htn⟩
    rcases ihc with ⟨tc, htc⟩
    exact ⟨_, .listRec ha hr hts htn htc⟩
  | binOp _ _ ihl ihr =>
    rcases ihl with ⟨tl, htl⟩
    rcases ihr with ⟨tr, htr⟩
    exact ⟨_, .binOp htl htr⟩
  | unOp _ ih =>
    rcases ih with ⟨ta, hta⟩
    exact ⟨_, .unOp hta⟩

/-- Exact uniqueness of declarative source types (`SrcHasType`) for every source expression. -/
theorem srcHasType_unique {E : ClassEnv} {P : List Pred} {Γ : SrcCtx} {k : Nat}
    {e : SrcExpr} {τ₁ τ₂ : Ty}
    (h₁ : SrcHasType E P Γ k e τ₁) (h₂ : SrcHasType E P Γ k e τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | litInt _ => cases h₂; rfl
  | litBool _ => cases h₂; rfl
  | litUnit => cases h₂; rfl
  | var hlook _ _ _ =>
    cases h₂ with
    | var hlook' _ _ _ =>
      rw [hlook] at hlook'
      have hσ := Option.some.inj hlook'
      subst hσ
      rfl
  | method hmeth _ _ =>
    cases h₂ with
    | method hmeth' _ _ =>
      rw [hmeth] at hmeth'
      have hm := Option.some.inj hmeth'
      subst hm
      rfl
  | lam _ _ ih =>
    cases h₂ with
    | lam _ hb => exact congrArg (Ty.tArr _) (ih hb)
  | app _ _ ihf _ =>
    cases h₂ with
    | app hf _ =>
      have heq := ihf hf
      exact (Ty.tArr.inj heq).2
  | letPoly _ _ _ _ ihb =>
    cases h₂ with
    | letPoly _ _ hb => exact ihb hb
  | ifE _ _ _ _ iht _ =>
    cases h₂ with
    | ifE _ ht _ => exact iht ht
  | pair _ _ iha ihb =>
    cases h₂ with
    | pair ha hb => rw [iha ha, ihb hb]
  | fst _ ih =>
    cases h₂ with
    | fst he => exact (Ty.tPair.inj (ih he)).1
  | snd _ ih =>
    cases h₂ with
    | snd he => exact (Ty.tPair.inj (ih he)).2
  | nil _ => cases h₂; rfl
  | cons _ _ ihh _ =>
    cases h₂ with
    | cons hh _ => exact congrArg Ty.tList (ihh hh)
  | listRec _ _ _ _ _ _ _ _ => cases h₂; rfl
  | binOp _ _ _ _ => cases h₂; rfl
  | unOp _ _ => cases h₂; rfl

/-! ### Section 5: Multi-Step Congruences, Target Typing Helpers, & Simultaneous Substitution -/

/-- Congruence of `TStepStar` under `letE` RHS evaluation. -/
theorem tstepStar_letRhs {x : TVar} {r r' body : TargetExpr} (h : TStepStar r r') :
    TStepStar (.letE x r body) (.letE x r' body) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.letRhs hs) ih

/-- Congruence of `TStepStar` under `ifE` condition evaluation. -/
theorem tstepStar_ifCond {c c' t f : TargetExpr} (h : TStepStar c c') :
    TStepStar (.ifE c t f) (.ifE c' t f) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.ifCond hs) ih

/-- Congruence of `TStepStar` under `pair` left evaluation. -/
theorem tstepStar_pairL {a a' b : TargetExpr} (h : TStepStar a a') :
    TStepStar (.pair a b) (.pair a' b) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.pairL hs) ih

/-- Congruence of `TStepStar` under `pair` right evaluation. -/
theorem tstepStar_pairR {a b b' : TargetExpr} (hva : IsVal a) (h : TStepStar b b') :
    TStepStar (.pair a b) (.pair a b') := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.pairR hva hs) ih

/-- Congruence of `TStepStar` under `cons` head evaluation. -/
theorem tstepStar_consL {h h' t : TargetExpr} (hs : TStepStar h h') :
    TStepStar (.cons h t) (.cons h' t) := by
  induction hs with | refl _ => exact .refl _ | step h1 _ ih => exact .step (.consL h1) ih

/-- Congruence of `TStepStar` under `cons` tail evaluation. -/
theorem tstepStar_consR {h t t' : TargetExpr} (hvh : IsVal h) (hs : TStepStar t t') :
    TStepStar (.cons h t) (.cons h t') := by
  induction hs with | refl _ => exact .refl _ | step h1 _ ih => exact .step (.consR hvh h1) ih

/-- Congruence of `TStepStar` under `listRec` scrutinee evaluation. -/
theorem tstepStar_listRecS {A R : TargetTy} {s s' n c : TargetExpr} (hs : TStepStar s s') :
    TStepStar (.listRec A R s n c) (.listRec A R s' n c) := by
  induction hs with | refl _ => exact .refl _ | step h1 _ ih => exact .step (.listRecS h1) ih

/-- Congruence of `TStepStar` under `binOp` left evaluation. -/
theorem tstepStar_binOpL {op : BinOp} {a a' b : TargetExpr} (h : TStepStar a a') :
    TStepStar (.binOp op a b) (.binOp op a' b) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.binOpL hs) ih

/-- Congruence of `TStepStar` under `binOp` right evaluation. -/
theorem tstepStar_binOpR {op : BinOp} {a b b' : TargetExpr} (hva : IsVal a) (h : TStepStar b b') :
    TStepStar (.binOp op a b) (.binOp op a b') := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.binOpR hva hs) ih

/-- Congruence of `TStepStar` under `unOp` argument evaluation. -/
theorem tstepStar_unOpE {op : UnOp} {a a' : TargetExpr} (h : TStepStar a a') :
    TStepStar (.unOp op a) (.unOp op a') := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.unOpE hs) ih

/-- Lookup of `.dict i` in `srcEnv E Γ` is always `none`. -/
theorem lookupTargetCtx_srcEnv_dict (E : ClassEnv) (Γ : SrcCtx) (i : Nat) :
    lookupTargetCtx (srcEnv E Γ) (.dict i) = none := by
  induction Γ with
  | nil => rfl
  | cons _ tl ih => simp only [srcEnv, List.map_cons, lookupTargetCtx]; exact ih

/-- Lookup of `.dict j` in `dictEnv E offset Q` is `none` when `j < offset`. -/
theorem lookupTargetCtx_dictEnv_lt (E : ClassEnv) (offset : Nat) (Q : List Pred) (j : Nat)
    (hlt : j < offset) :
    lookupTargetCtx (dictEnv E offset Q) (.dict j) = none := by
  rw [lookupTargetCtx_dictEnv]
  have hnot : ¬ offset ≤ j := by omega
  simp [hnot]

/-- Splitting `dictEnv E offset (P₁ ++ P₂)` across list append. -/
theorem dictEnv_append (E : ClassEnv) (offset : Nat) (P₁ P₂ : List Pred) :
    dictEnv E offset (P₁ ++ P₂) =
      dictEnv E offset P₁ ++ dictEnv E (offset + P₁.length) P₂ := by
  induction P₁ generalizing offset with
  | nil => simp [dictEnv]
  | cons p ps ih =>
    simp only [List.cons_append, dictEnv, List.length_cons]
    rw [ih (offset + 1)]
    have hadd : offset + 1 + ps.length = offset + (ps.length + 1) := by omega
    rw [hadd]

/-- Lookup inclusion linking `transEnv E P ((x, σ) :: Γ)` to `(.src x, transScheme E σ) :: transEnv E P Γ`. -/
theorem lookupTargetCtx_transEnv_cons_src (E : ClassEnv) (P : List Pred) (Γ : SrcCtx)
    (x : VarId) (σ : Scheme) (v : TVar) (A : TargetTy)
    (hv : lookupTargetCtx (transEnv E P ((x, σ) :: Γ)) v = some A) :
    lookupTargetCtx ((.src x, transScheme E σ) :: transEnv E P Γ) v = some A := by
  cases v with
  | dict i =>
    unfold transEnv at hv ⊢
    rw [lookupTargetCtx_append] at hv
    cases hd : lookupTargetCtx (dictEnv E 0 P) (.dict i) with
    | some T =>
      rw [hd] at hv; simp only [lookupTargetCtx]; rw [lookupTargetCtx_append, hd]; exact hv
    | none => rw [hd, lookupTargetCtx_srcEnv_dict] at hv; simp at hv
  | src y =>
    rw [lookupTargetCtx_transEnv_src] at hv
    simp only [lookupSrcCtx] at hv
    simp only [lookupTargetCtx]
    by_cases hxy : (x == y) = true
    · have htv : (TVar.src x == TVar.src y) = true := by
        have := beq_iff_eq.mp hxy; subst this; exact beq_self_eq_true _
      simp only [hxy, ite_true, Option.map_some, Option.some.injEq] at hv
      simp only [htv, ite_true]; exact congrArg some hv
    · have hne : x ≠ y := fun h => hxy (beq_iff_eq.mpr h)
      have htv : (TVar.src x == TVar.src y) = false :=
        beq_false_of_ne (fun h => hne (TVar.src.inj h))
      simp only [hxy, Bool.false_eq_true, ite_false] at hv
      simp only [htv, Bool.false_eq_true, ite_false]
      rw [lookupTargetCtx_transEnv_src]; exact hv

/-- Lookup inclusion linking `transEnv E (P.map (liftPred d) ++ Q) (liftSrcCtx d Γ)` to
`dictEnv E P.length Q ++ transEnv E (P.map (liftPred d)) (liftSrcCtx d Γ)`. -/
theorem lookupTargetCtx_transEnv_letRhs (E : ClassEnv) (d : Nat) (P Q : List Pred) (Γ : SrcCtx)
    (v : TVar) (A : TargetTy)
    (hv : lookupTargetCtx (transEnv E (P.map (liftPred d) ++ Q) (liftSrcCtx d Γ)) v = some A) :
    lookupTargetCtx (dictEnv E P.length Q ++ transEnv E (P.map (liftPred d)) (liftSrcCtx d Γ)) v =
      some A := by
  cases v with
  | dict i =>
    unfold transEnv at hv
    rw [lookupTargetCtx_append, dictEnv_append, lookupTargetCtx_append] at hv
    rw [lookupTargetCtx_append]
    cases h1 : lookupTargetCtx (dictEnv E 0 (P.map (liftPred d))) (.dict i) with
    | some T =>
      rw [h1] at hv
      have hlt : i < P.length := by
        rw [lookupTargetCtx_dictEnv] at h1
        simp only [Nat.zero_le, ite_true, Nat.sub_zero, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨p, hp, _⟩
        cases hdec : decide (i < (P.map (liftPred d)).length) with
        | true => simpa using of_decide_eq_true hdec
        | false =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hdec))] at hp
          simp at hp
      rw [lookupTargetCtx_dictEnv_lt E P.length Q i hlt]
      unfold transEnv; rw [lookupTargetCtx_append, h1]; exact hv
    | none =>
      rw [h1] at hv
      have hlen : 0 + (P.map (liftPred d)).length = P.length := by simp
      rw [hlen] at hv
      cases h2 : lookupTargetCtx (dictEnv E P.length Q) (.dict i) with
      | some T => simpa [h2] using hv
      | none => rw [h2, lookupTargetCtx_srcEnv_dict] at hv; simp at hv
  | src y =>
    rw [lookupTargetCtx_transEnv_src] at hv
    rw [lookupTargetCtx_append, lookupTargetCtx_dictEnv_src, lookupTargetCtx_transEnv_src]
    exact hv

/-- Lifting `transEnv` by `d` matches translating the lifted predicates and lifted source context. -/
theorem liftTargetCtx_transEnv {E : ClassEnv} (hwf : WellFormedClassEnv E)
    (d : Nat) (P : List Pred) (Γ : SrcCtx) :
    liftTargetCtx d (transEnv E P Γ) =
      transEnv E (P.map (liftPred d)) (liftSrcCtx d Γ) := by
  unfold liftTargetCtx renTargetCtx transEnv
  rw [List.map_append]
  congr 1
  · have hdict : ∀ (offset : Nat) (Q : List Pred),
        (dictEnv E offset Q).map (fun (x, T) => (x, liftTargetTy d T)) =
          dictEnv E offset (Q.map (liftPred d)) := by
      intro offset Q
      induction Q generalizing offset with
      | nil => rfl
      | cons q qs ih =>
        simp only [dictEnv, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
        exact ⟨(dictTy_ren hwf (· + d) q).symm, ih (offset + 1)⟩
    exact hdict 0 P
  · simp only [srcEnv, liftSrcCtx, List.map_map]
    apply List.map_congr_left
    intro p _
    rcases p with ⟨x, σ⟩
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    exact (transScheme_lift hwf d σ).symm

/-- Typing rule for multi-argument type application `applyTArgs` against `wrapForall`. -/
theorem targetTyping_applyTArgs {Δ : TargetCtx} {k : Nat} :
    ∀ {args : List TargetTy} {f : TargetExpr} {T : TargetTy},
    TargetTyping Δ k f (wrapForall args.length T) →
    (∀ A, A ∈ args → TargetTyScoped k A) →
    TargetTyping Δ k (applyTArgs f args) (instTargetTy args T)
  | [], _, T, hf, _ => by
    simpa [applyTArgs, wrapForall, instTargetTy_nil] using hf
  | A₀ :: rest, f, T, hf, hargs => by
    have hf' : TargetTyping Δ k f (wrapForall rest.length (.tForall T)) := by
      simpa [List.length_cons, wrapForall_succ_right] using hf
    have hrest := targetTyping_applyTArgs hf' (fun A hA => hargs A (by simp [hA]))
    have hinst : instTargetTy rest (.tForall T) =
        .tForall (substTargetTy (upTySubst (instTargetSubst rest)) T) := rfl
    rw [hinst] at hrest
    have happ := TargetTyping.tApp hrest (hargs A₀ (by simp))
    simpa [applyTArgs, substTargetTy0_up_instTarget] using happ

/-- Typing rule for left-associative value application `applyArgs` against `wrapArrows`. -/
theorem targetTyping_applyArgs {Δ : TargetCtx} {k : Nat} :
    ∀ {as : List TargetTy} {es : List TargetExpr} {f : TargetExpr} {T : TargetTy},
    TargetTyping Δ k f (wrapArrows as T) →
    es.length = as.length →
    (∀ (i : Nat) (e : TargetExpr) (A : TargetTy),
      es[i]? = some e → as[i]? = some A → TargetTyping Δ k e A) →
    TargetTyping Δ k (applyArgs f es) T
  | [], [], _, _, hf, _, _ => hf
  | A :: restA, e :: restE, f, T, hf, hlen, helems => by
    have he0 : TargetTyping Δ k e A := helems 0 e A (by simp) (by simp)
    exact targetTyping_applyArgs (as := restA) (es := restE) (.app hf he0) (by simpa using hlen)
      (fun i e' A' he' hA' => helems (i + 1) e' A' (by simpa using he') (by simpa using hA'))
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen

/-- Typing rule for `wrapTLam n`: introduces `n` universal binders and lifts `Δ` by `n`. -/
theorem targetTyping_wrapTLam :
    ∀ (n : Nat) {Δ : TargetCtx} {k : Nat} {body : TargetExpr} {T : TargetTy},
    TargetTyping (liftTargetCtx n Δ) (n + k) body T →
    TargetTyping Δ k (wrapTLam n body) (wrapForall n T)
  | 0, Δ, k, body, T, h => by
    have hctx : liftTargetCtx 0 Δ = Δ := by
      clear h
      unfold liftTargetCtx renTargetCtx
      induction Δ with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨x, A⟩
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
        exact ⟨by
          rw [renTargetTy_congr (r₁ := (· + 0)) (r₂ := id) (fun _ => rfl), renTargetTy_id], ih⟩
    simpa [wrapTLam, wrapForall, hctx] using h
  | n + 1, Δ, k, body, T, h => by
    apply TargetTyping.tLam
    apply targetTyping_wrapTLam n
    have hctx : liftTargetCtx n (liftTargetCtx 1 Δ) = liftTargetCtx (n + 1) Δ := by
      simp only [liftTargetCtx, renTargetCtx, List.map_map]
      apply List.map_congr_left
      intro p _
      rcases p with ⟨x, A⟩
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      rw [renTargetTy_comp]
      apply renTargetTy_congr; intro i; omega
    have hk : n + (k + 1) = n + 1 + k := by omega
    rw [hctx, hk]
    exact h

/-- Typing rule for wrapping dictionary lambdas `wrapDictLams` around a body typed under
`dictEnv E offset Q`. -/
theorem targetTyping_wrapDictLams {E : ClassEnv} (hwf : WellFormedClassEnv E) :
    ∀ (offset : Nat) (Q : List Pred) {Δ : TargetCtx} {k : Nat} {body : TargetExpr} {T : TargetTy},
    (∀ q, q ∈ Q → PredScoped k q) →
    (∀ j, offset ≤ j → lookupTargetCtx Δ (.dict j) = none) →
    TargetTyping (dictEnv E offset Q ++ Δ) k body T →
    TargetTyping Δ k (wrapDictLams offset (Q.map (dictTy E)) body)
      (wrapArrows (Q.map (dictTy E)) T)
  | _, [], _, _, _, _, _, _, hbody => hbody
  | offset, q :: qs, Δ, k, body, T, hQ, hfresh, hbody => by
    simp only [List.map_cons, wrapDictLams, wrapArrows]
    refine .lam (targetTyScoped_dictTy hwf (hQ q (by simp))) ?_
    apply targetTyping_wrapDictLams hwf (offset + 1) qs
      (fun p hp => hQ p (by simp [hp]))
      (fun j hj => by
        simp only [lookupTargetCtx]
        have hne : (TVar.dict offset == TVar.dict j) = false :=
          beq_false_of_ne (fun h => by have := TVar.dict.inj h; omega)
        simp only [hne, Bool.false_eq_true, ite_false]
        exact hfresh j (by omega))
    refine targetTyping_weaken hbody ?_
    intro x A hx
    simp only [dictEnv, List.cons_append, lookupTargetCtx] at hx
    rw [lookupTargetCtx_append]
    by_cases hxo : (TVar.dict offset == x) = true
    · simp only [hxo, ite_true, Option.some.injEq] at hx
      subst hx
      have hx_eq : x = .dict offset := (beq_iff_eq.mp hxo).symm
      subst hx_eq
      rw [lookupTargetCtx_dictEnv_lt E (offset + 1) qs offset (by omega)]
      simp [lookupTargetCtx]
    · simp only [hxo, Bool.false_eq_true, ite_false] at hx
      rw [lookupTargetCtx_append] at hx
      cases h1 : lookupTargetCtx (dictEnv E (offset + 1) qs) x with
      | some A₁ => rw [h1] at hx; exact hx
      | none => rw [h1] at hx; simp [lookupTargetCtx, hxo, hx]

/-- Closedness of a target expression with respect to both term and type substitutions. -/
def ExprClosed (v : TargetExpr) : Prop :=
  (∀ x u, substTerm x u v = v) ∧
  (∀ r, renExprTy r v = v) ∧
  (∀ σ, substExprTy σ v = v)

/-- Simultaneous substitution of bound type variables (`θ`) and closed term variables (`γ`) into a
target expression. -/
def substAll (θ : Nat → TargetTy) (γ : TVar → Option TargetExpr) : TargetExpr → TargetExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litUnit => .litUnit
  | .var x => match γ x with | some v => v | none => .var x
  | .lam x ty body =>
    .lam x (substTargetTy θ ty) (substAll θ (fun y => if y == x then none else γ y) body)
  | .app f a => .app (substAll θ γ f) (substAll θ γ a)
  | .tLam body =>
    .tLam (substAll (upTySubst θ) (fun y => (γ y).map (liftExprTy 1)) body)
  | .tApp f ty => .tApp (substAll θ γ f) (substTargetTy θ ty)
  | .letE x r body =>
    .letE x (substAll θ γ r) (substAll θ (fun y => if y == x then none else γ y) body)
  | .ifE c t f => .ifE (substAll θ γ c) (substAll θ γ t) (substAll θ γ f)
  | .pair a b => .pair (substAll θ γ a) (substAll θ γ b)
  | .fst e => .fst (substAll θ γ e)
  | .snd e => .snd (substAll θ γ e)
  | .nil ty => .nil (substTargetTy θ ty)
  | .cons h t => .cons (substAll θ γ h) (substAll θ γ t)
  | .listRec a r s n c =>
    .listRec (substTargetTy θ a) (substTargetTy θ r)
      (substAll θ γ s) (substAll θ γ n) (substAll θ γ c)
  | .binOp op a b => .binOp op (substAll θ γ a) (substAll θ γ b)
  | .unOp op a => .unOp op (substAll θ γ a)

/-- Update a term substitution environment at variable `x`. -/
def updateEnv (x : TVar) (v : TargetExpr) (γ : TVar → Option TargetExpr) :
    TVar → Option TargetExpr :=
  fun y => if y == x then some v else γ y

/-- Erase variable `x` from a term substitution environment. -/
def eraseEnv (x : TVar) (γ : TVar → Option TargetExpr) : TVar → Option TargetExpr :=
  fun y => if y == x then none else γ y

/-- Prepend a target type `A` onto a type substitution `θ`. -/
def consTySubst (A : TargetTy) (θ : Nat → TargetTy) : Nat → TargetTy
  | 0 => A
  | i + 1 => θ i

/-- Extensionality for `substAll`. -/
theorem substAll_congr {θ₁ θ₂ : Nat → TargetTy} {γ₁ γ₂ : TVar → Option TargetExpr}
    (hθ : ∀ i, θ₁ i = θ₂ i) (hγ : ∀ x, γ₁ x = γ₂ x) (e : TargetExpr) :
    substAll θ₁ γ₁ e = substAll θ₂ γ₂ e := by
  induction e generalizing θ₁ θ₂ γ₁ γ₂ with
  | litInt _ | litBool _ | litUnit => rfl
  | var x => simp [substAll, hγ x]
  | lam x ty body ih =>
    simp only [substAll, TargetExpr.lam.injEq, true_and]
    exact ⟨substTargetTy_congr hθ ty, ih hθ (fun y => by by_cases h : (y == x) = true <;> simp [h, hγ y])⟩
  | app _ _ ih1 ih2 => simp [substAll, ih1 hθ hγ, ih2 hθ hγ]
  | tLam body ih =>
    simp only [substAll, TargetExpr.tLam.injEq]
    exact ih (fun i => by cases i with | zero => rfl | succ j => simp [upTySubst, hθ j])
      (fun y => by simp [hγ y])
  | tApp f ty ih => simp [substAll, ih hθ hγ, substTargetTy_congr hθ ty]
  | letE x r body ihr ihb =>
    simp only [substAll, TargetExpr.letE.injEq, true_and]
    exact ⟨ihr hθ hγ, ihb hθ (fun y => by by_cases h : (y == x) = true <;> simp [h, hγ y])⟩
  | ifE _ _ _ ih1 ih2 ih3 => simp [substAll, ih1 hθ hγ, ih2 hθ hγ, ih3 hθ hγ]
  | pair _ _ ih1 ih2 => simp [substAll, ih1 hθ hγ, ih2 hθ hγ]
  | fst _ ih => simp [substAll, ih hθ hγ]
  | snd _ ih => simp [substAll, ih hθ hγ]
  | nil ty => simp [substAll, substTargetTy_congr hθ ty]
  | cons _ _ ih1 ih2 => simp [substAll, ih1 hθ hγ, ih2 hθ hγ]
  | listRec a r _ _ _ ih1 ih2 ih3 =>
    simp [substAll, substTargetTy_congr hθ a, substTargetTy_congr hθ r,
      ih1 hθ hγ, ih2 hθ hγ, ih3 hθ hγ]
  | binOp _ _ _ ih1 ih2 => simp [substAll, ih1 hθ hγ, ih2 hθ hγ]
  | unOp _ _ ih => simp [substAll, ih hθ hγ]

/-- `substAll TargetTy.tBVar (fun _ => none) e = e`. -/
theorem substAll_id (e : TargetExpr) :
    substAll TargetTy.tBVar (fun _ => none) e = e := by
  induction e with
  | litInt _ | litBool _ | litUnit | var _ => rfl
  | lam x ty body ih =>
    simp only [substAll, substTargetTy_id, TargetExpr.lam.injEq, true_and]
    rw [substAll_congr (θ₂ := TargetTy.tBVar) (γ₂ := fun _ => none)
      (fun _ => rfl) (fun y => by split <;> rfl), ih]
  | app _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | tLam body ih =>
    simp only [substAll, TargetExpr.tLam.injEq]
    rw [substAll_congr (θ₁ := upTySubst TargetTy.tBVar) (θ₂ := TargetTy.tBVar)
      (γ₁ := fun y => Option.map (liftExprTy 1) none) (γ₂ := fun _ => none)
      (fun i => by cases i <;> rfl) (fun _ => rfl), ih]
  | tApp _ _ ih => simp [substAll, ih, substTargetTy_id]
  | letE x _ _ ih1 ih2 =>
    simp only [substAll, ih1, TargetExpr.letE.injEq, true_and]
    rw [substAll_congr (θ₂ := TargetTy.tBVar) (γ₂ := fun _ => none)
      (fun _ => rfl) (fun y => by split <;> rfl), ih2]
  | ifE _ _ _ ih1 ih2 ih3 => simp [substAll, ih1, ih2, ih3]
  | pair _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | fst _ ih => simp [substAll, ih]
  | snd _ ih => simp [substAll, ih]
  | nil _ => simp [substAll, substTargetTy_id]
  | cons _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | listRec _ _ _ _ _ ih1 ih2 ih3 => simp [substAll, substTargetTy_id, ih1, ih2, ih3]
  | binOp _ _ _ ih1 ih2 => simp [substAll, ih1, ih2]
  | unOp _ _ ih => simp [substAll, ih]

/-- `substAll` distributes over `applyTArgs`. -/
theorem substAll_applyTArgs (θ : Nat → TargetTy) (γ : TVar → Option TargetExpr)
    (f : TargetExpr) (args : List TargetTy) :
    substAll θ γ (applyTArgs f args) = applyTArgs (substAll θ γ f) (args.map (substTargetTy θ)) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    change substAll θ γ (.tApp (applyTArgs f rest) a) =
      .tApp (applyTArgs (substAll θ γ f) (rest.map (substTargetTy θ))) (substTargetTy θ a)
    simp [substAll, ih]

/-- `substAll` distributes over `applyArgs`. -/
theorem substAll_applyArgs (θ : Nat → TargetTy) (γ : TVar → Option TargetExpr)
    (f : TargetExpr) (es : List TargetExpr) :
    substAll θ γ (applyArgs f es) = applyArgs (substAll θ γ f) (es.map (substAll θ γ)) := by
  induction es generalizing f with
  | nil => rfl
  | cons e rest ih =>
    change substAll θ γ (applyArgs (.app f e) rest) =
      applyArgs (.app (substAll θ γ f) (substAll θ γ e)) (rest.map (substAll θ γ))
    exact ih (.app f e)

/-- `substAll` distributes over `dictProj`. -/
theorem substAll_dictProj (θ : Nat → TargetTy) (γ : TVar → Option TargetExpr)
    (idx : Nat) (e : TargetExpr) :
    substAll θ γ (dictProj idx e) = dictProj idx (substAll θ γ e) := by
  induction idx generalizing e with
  | zero => rfl
  | succ k ih => simp [dictProj, ih, substAll]

/-- Single closed-term substitution commutes with `substAll` over closed environments. -/
theorem substTerm_substAll (x : TVar) {u : TargetExpr} (hu : ExprClosed u)
    (θ : Nat → TargetTy) (γ : TVar → Option TargetExpr)
    (hγ : ∀ y w, γ y = some w → ExprClosed w) (e : TargetExpr) :
    substTerm x u (substAll θ (eraseEnv x γ) e) = substAll θ (updateEnv x u γ) e := by
  induction e generalizing θ γ with
  | litInt _ | litBool _ | litUnit => rfl
  | var y =>
    simp only [substAll, eraseEnv, updateEnv]
    by_cases hyx : (y == x) = true
    · simp [hyx, substTerm]
    · simp only [hyx, Bool.false_eq_true, ite_false]
      cases hgy : γ y with
      | none => simp [substTerm, hyx]
      | some w => exact (hγ y w hgy).1 x u
  | lam y ty body ih =>
    simp only [substAll, substTerm]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ite_true, TargetExpr.lam.injEq, true_and]
      have hy : y = x := beq_iff_eq.mp hyx
      subst hy
      apply substAll_congr (fun _ => rfl)
      intro z
      by_cases hzy : (z == y) = true <;> simp [hzy, eraseEnv, updateEnv]
    · simp only [hyx, Bool.false_eq_true, ite_false, TargetExpr.lam.injEq, true_and]
      have h1 : (fun z => if (z == y) = true then none else eraseEnv x γ z) =
          eraseEnv x (eraseEnv y γ) := by
        funext z
        by_cases hzy : (z == y) = true <;> by_cases hzx : (z == x) = true <;>
          simp [hzy, hzx, eraseEnv]
      have h2 : (fun z => if (z == y) = true then none else updateEnv x u γ z) =
          updateEnv x u (eraseEnv y γ) := by
        funext z
        by_cases hzy : (z == y) = true
        · simp only [hzy, ite_true, updateEnv, eraseEnv]
          by_cases hzx : (z == x) = true
          · exfalso
            have h1 := beq_iff_eq.mp hzy
            have h2 := beq_iff_eq.mp hzx
            exact hyx (by rw [← h1, h2]; exact beq_self_eq_true _)
          · simp [hzx]
        · simp [hzy, updateEnv, eraseEnv]
      rw [h1, h2]
      exact ih θ (eraseEnv y γ) (fun z w hz => by
        unfold eraseEnv at hz; split at hz
        · simp at hz
        · exact hγ z w hz)
  | app _ _ ih1 ih2 => simp [substAll, substTerm, ih1 θ γ hγ, ih2 θ γ hγ]
  | tLam body ih =>
    simp only [substAll, substTerm, TargetExpr.tLam.injEq]
    have hl1 : (fun y => (eraseEnv x γ y).map (liftExprTy 1)) =
        eraseEnv x (fun y => (γ y).map (liftExprTy 1)) := by
      funext y; unfold eraseEnv; split <;> rfl
    have hl2 : (fun y => (updateEnv x u γ y).map (liftExprTy 1)) =
        updateEnv x (liftExprTy 1 u) (fun y => (γ y).map (liftExprTy 1)) := by
      funext y; unfold updateEnv; split <;> rfl
    rw [hl1, hl2]
    have hcl : ∀ y w, (γ y).map (liftExprTy 1) = some w → ExprClosed w := by
      intro y w hw
      cases hgy : γ y with
      | none => simp [hgy] at hw
      | some w₀ =>
        simp only [hgy, Option.map_some, Option.some.injEq] at hw
        have hlift : liftExprTy 1 w₀ = w₀ := (hγ y w₀ hgy).2.1 _
        rw [← hw, hlift]
        exact hγ y w₀ hgy
    have hu_lift : liftExprTy 1 u = u := hu.2.1 _
    rw [hu_lift]
    have hres := ih (upTySubst θ) (fun y => (γ y).map (liftExprTy 1)) hcl
    simpa [hu_lift] using hres
  | tApp _ _ ih => simp [substAll, substTerm, ih θ γ hγ]
  | letE y r body ihr ihb =>
    simp only [substAll, substTerm, TargetExpr.letE.injEq, true_and]
    refine ⟨ihr θ γ hγ, ?_⟩
    by_cases hyx : (y == x) = true
    · simp only [hyx, ite_true]
      have hy : y = x := beq_iff_eq.mp hyx
      subst hy
      apply substAll_congr (fun _ => rfl)
      intro z
      by_cases hzy : (z == y) = true <;> simp [hzy, eraseEnv, updateEnv]
    · simp only [hyx, Bool.false_eq_true, ite_false]
      have h1 : (fun z => if (z == y) = true then none else eraseEnv x γ z) =
          eraseEnv x (eraseEnv y γ) := by
        funext z
        by_cases hzy : (z == y) = true <;> by_cases hzx : (z == x) = true <;>
          simp [hzy, hzx, eraseEnv]
      have h2 : (fun z => if (z == y) = true then none else updateEnv x u γ z) =
          updateEnv x u (eraseEnv y γ) := by
        funext z
        by_cases hzy : (z == y) = true
        · simp only [hzy, ite_true, updateEnv, eraseEnv]
          by_cases hzx : (z == x) = true
          · exfalso
            have h1 := beq_iff_eq.mp hzy
            have h2 := beq_iff_eq.mp hzx
            exact hyx (by rw [← h1, h2]; exact beq_self_eq_true _)
          · simp [hzx]
        · simp [hzy, updateEnv, eraseEnv]
      rw [h1, h2]
      exact ihb θ (eraseEnv y γ) (fun z w hz => by
        unfold eraseEnv at hz; split at hz
        · simp at hz
        · exact hγ z w hz)
  | ifE _ _ _ ih1 ih2 ih3 => simp [substAll, substTerm, ih1 θ γ hγ, ih2 θ γ hγ, ih3 θ γ hγ]
  | pair _ _ ih1 ih2 => simp [substAll, substTerm, ih1 θ γ hγ, ih2 θ γ hγ]
  | fst _ ih => simp [substAll, substTerm, ih θ γ hγ]
  | snd _ ih => simp [substAll, substTerm, ih θ γ hγ]
  | nil _ => rfl
  | cons _ _ ih1 ih2 => simp [substAll, substTerm, ih1 θ γ hγ, ih2 θ γ hγ]
  | listRec _ _ _ _ _ ih1 ih2 ih3 =>
    simp [substAll, substTerm, ih1 θ γ hγ, ih2 θ γ hγ, ih3 θ γ hγ]
  | binOp _ _ _ ih1 ih2 => simp [substAll, substTerm, ih1 θ γ hγ, ih2 θ γ hγ]
  | unOp _ _ ih => simp [substAll, substTerm, ih θ γ hγ]

/-- Single type substitution `substExprTy0 A` commutes with `substAll` over closed environments. -/
theorem substExprTy0_substAll (A : TargetTy) (θ : Nat → TargetTy)
    (γ : TVar → Option TargetExpr)
    (hγ : ∀ y w, γ y = some w → ExprClosed w) (e : TargetExpr) :
    substExprTy0 A (substAll (upTySubst θ) (fun y => (γ y).map (liftExprTy 1)) e) =
      substAll (consTySubst A θ) γ e := by
  have hgen : ∀ (σ : Nat → TargetTy) (θ' : Nat → TargetTy) (γ' : TVar → Option TargetExpr),
      (∀ y w, γ' y = some w → ExprClosed w) →
      ∀ e : TargetExpr,
      substExprTy σ (substAll θ' γ' e) =
        substAll (fun i => substTargetTy σ (θ' i)) γ' e := by
    intro σ θ' γ' hγ' e
    induction e generalizing σ θ' γ' with
    | litInt _ | litBool _ | litUnit => rfl
    | var y =>
      simp only [substAll]
      cases hgy : γ' y with
      | none => rfl
      | some w => exact (hγ' y w hgy).2.2 σ
    | lam y ty body ih =>
      simp only [substAll, substExprTy, TargetExpr.lam.injEq, true_and]
      refine ⟨substTargetTy_comp σ θ' ty, ih σ θ' (eraseEnv y γ') (fun z w hz => by
        unfold eraseEnv at hz; split at hz
        · simp at hz
        · exact hγ' z w hz)⟩
    | app _ _ ih1 ih2 => simp [substAll, substExprTy, ih1 σ θ' γ' hγ', ih2 σ θ' γ' hγ']
    | tLam body ih =>
      simp only [substAll, substExprTy, TargetExpr.tLam.injEq]
      have hγ_lift : ∀ y w, (γ' y).map (liftExprTy 1) = some w → ExprClosed w := by
        intro y w hw
        cases hgy : γ' y with
        | none => simp [hgy] at hw
        | some w₀ =>
          simp only [hgy, Option.map_some, Option.some.injEq] at hw
          have hlift : liftExprTy 1 w₀ = w₀ := (hγ' y w₀ hgy).2.1 _
          rw [← hw, hlift]; exact hγ' y w₀ hgy
      rw [ih (upTySubst σ) (upTySubst θ') (fun y => (γ' y).map (liftExprTy 1)) hγ_lift]
      apply substAll_congr _ (fun _ => rfl)
      intro i
      cases i with
      | zero => rfl
      | succ j =>
        simp only [upTySubst, liftTargetTy]
        rw [substTargetTy_renTargetTy, renTargetTy_substTargetTy]; rfl
    | tApp f ty ih => simp [substAll, substExprTy, ih σ θ' γ' hγ', substTargetTy_comp]
    | letE y r body ihr ihb =>
      simp only [substAll, substExprTy, TargetExpr.letE.injEq, true_and]
      refine ⟨ihr σ θ' γ' hγ', ihb σ θ' (eraseEnv y γ') (fun z w hz => by
        unfold eraseEnv at hz; split at hz
        · simp at hz
        · exact hγ' z w hz)⟩
    | ifE _ _ _ ih1 ih2 ih3 =>
      simp [substAll, substExprTy, ih1 σ θ' γ' hγ', ih2 σ θ' γ' hγ', ih3 σ θ' γ' hγ']
    | pair _ _ ih1 ih2 => simp [substAll, substExprTy, ih1 σ θ' γ' hγ', ih2 σ θ' γ' hγ']
    | fst _ ih => simp [substAll, substExprTy, ih σ θ' γ' hγ']
    | snd _ ih => simp [substAll, substExprTy, ih σ θ' γ' hγ']
    | nil ty => simp [substAll, substExprTy, substTargetTy_comp]
    | cons _ _ ih1 ih2 => simp [substAll, substExprTy, ih1 σ θ' γ' hγ', ih2 σ θ' γ' hγ']
    | listRec _ _ _ _ _ ih1 ih2 ih3 =>
      simp [substAll, substExprTy, substTargetTy_comp,
        ih1 σ θ' γ' hγ', ih2 σ θ' γ' hγ', ih3 σ θ' γ' hγ']
    | binOp _ _ _ ih1 ih2 => simp [substAll, substExprTy, ih1 σ θ' γ' hγ', ih2 σ θ' γ' hγ']
    | unOp _ _ ih => simp [substAll, substExprTy, ih σ θ' γ' hγ']
  have hγ_lift : ∀ y w, (γ y).map (liftExprTy 1) = some w → ExprClosed w := by
    intro y w hw
    cases hgy : γ y with
    | none => simp [hgy] at hw
    | some w₀ =>
      simp only [hgy, Option.map_some, Option.some.injEq] at hw
      have hlift : liftExprTy 1 w₀ = w₀ := (hγ y w₀ hgy).2.1 _
      rw [← hw, hlift]; exact hγ y w₀ hgy
  unfold substExprTy0
  rw [hgen _ (upTySubst θ) (fun y => (γ y).map (liftExprTy 1)) hγ_lift e]
  apply substAll_congr
  · intro i
    cases i with
    | zero => rfl
    | succ j => simp only [upTySubst, consTySubst]; exact substTargetTy0_liftTargetTy1 A (θ j)
  · intro y
    cases hgy : γ y with
    | none => rfl
    | some w =>
      have hlift : liftExprTy 1 w = w := (hγ y w hgy).2.1 _
      simp [hlift]

/-- Helper: `substTerm z u` is the identity on `substAll θ γ e` whenever every variable in `Δ`
either lies in an allowed set `P` avoiding `z` or is mapped by `γ`, and every value stored in
`γ` is closed (`ExprClosed`). -/
theorem substTerm_substAll_inactive {Δ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping Δ k e T) :
    ∀ {z : TVar} {u : TargetExpr} {P : TVar → Prop}
      {θ : Nat → TargetTy} {γ : TVar → Option TargetExpr},
    ¬ P z →
    (∀ y w, γ y = some w → ExprClosed w) →
    (∀ y A, lookupTargetCtx Δ y = some A → P y ∨ ∃ w, γ y = some w) →
    substTerm z u (substAll θ γ e) = substAll θ γ e := by
  induction ht with
  | litInt _ | litBool _ | litUnit | nil _ => intros; rfl
  | @var Δ k y A hlook =>
    intro z u P θ γ hnz hγcl hcov
    simp only [substAll]
    cases hgy : γ y with
    | some w => exact (hγcl y w hgy).1 z u
    | none =>
      rcases hcov y A hlook with hPy | ⟨w, hw⟩
      · have hne : y ≠ z := fun h => hnz (h ▸ hPy)
        simp [substTerm, beq_false_of_ne hne]
      · simp [hgy] at hw
  | @lam Δ k x argTy resTy body _ _ ih =>
    intro z u P θ γ hnz hγcl hcov
    simp only [substAll, substTerm]
    by_cases hxz : (x == z) = true
    · simp [hxz]
    · simp only [hxz, Bool.false_eq_true, ite_false, TargetExpr.lam.injEq, true_and]
      have hnexz : z ≠ x := fun h => hxz (beq_iff_eq.mpr h.symm)
      refine ih (P := fun y => y = x ∨ P y) (fun h => h.elim hnexz hnz) ?_ ?_
      · intro y w hw
        by_cases hyx : (y == x) = true
        · simp [hyx] at hw
        · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hγcl y w hw
      · intro y A hy
        simp only [lookupTargetCtx] at hy
        by_cases hxy : (x == y) = true
        · left; left; exact (beq_iff_eq.mp hxy).symm
        · simp only [hxy, Bool.false_eq_true, ite_false] at hy
          rcases hcov y A hy with hPy | ⟨w, hw⟩
          · left; right; exact hPy
          · right
            have hyx : (y == x) = false := beq_false_of_ne (fun h => hxy (beq_iff_eq.mpr h.symm))
            exact ⟨w, by simp [hyx, hw]⟩
  | app _ _ ihf iha =>
    intro z u P θ γ hnz hγcl hcov
    simp [substAll, substTerm, ihf hnz hγcl hcov, iha hnz hγcl hcov]
  | @tLam Δ k body T _ ih =>
    intro z u P θ γ hnz hγcl hcov
    simp only [substAll, substTerm, TargetExpr.tLam.injEq]
    refine ih (P := P) hnz ?_ ?_
    · intro y w hw
      cases hgy : γ y with
      | none => simp [hgy] at hw
      | some w₀ =>
        simp only [hgy, Option.map_some, Option.some.injEq] at hw
        have hlift : liftExprTy 1 w₀ = w₀ := (hγcl y w₀ hgy).2.1 _
        rw [← hw, hlift]; exact hγcl y w₀ hgy
    · intro y A hy
      rw [lookupTargetCtx_ren] at hy
      cases hl : lookupTargetCtx Δ y with
      | none => simp [hl] at hy
      | some A₀ =>
        rcases hcov y A₀ hl with hPy | ⟨w, hw⟩
        · exact Or.inl hPy
        · exact Or.inr ⟨liftExprTy 1 w, by simp [hw]⟩
  | tApp _ _ ih =>
    intro z u P θ γ hnz hγcl hcov; simp [substAll, substTerm, ih hnz hγcl hcov]
  | @letE Δ k x rhs body T₁ T₂ _ _ ihr ihb =>
    intro z u P θ γ hnz hγcl hcov
    simp only [substAll, substTerm, TargetExpr.letE.injEq, true_and]
    refine ⟨ihr hnz hγcl hcov, ?_⟩
    by_cases hxz : (x == z) = true
    · simp [hxz]
    · simp only [hxz, Bool.false_eq_true, ite_false]
      have hnexz : z ≠ x := fun h => hxz (beq_iff_eq.mpr h.symm)
      refine ihb (P := fun y => y = x ∨ P y) (fun h => h.elim hnexz hnz) ?_ ?_
      · intro y w hw
        by_cases hyx : (y == x) = true
        · simp [hyx] at hw
        · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hγcl y w hw
      · intro y A hy
        simp only [lookupTargetCtx] at hy
        by_cases hxy : (x == y) = true
        · left; left; exact (beq_iff_eq.mp hxy).symm
        · simp only [hxy, Bool.false_eq_true, ite_false] at hy
          rcases hcov y A hy with hPy | ⟨w, hw⟩
          · left; right; exact hPy
          · right
            have hyx : (y == x) = false := beq_false_of_ne (fun h => hxy (beq_iff_eq.mpr h.symm))
            exact ⟨w, by simp [hyx, hw]⟩
  | ifE _ _ _ ihc iht ihf =>
    intro z u P θ γ hnz hγcl hcov
    simp [substAll, substTerm, ihc hnz hγcl hcov, iht hnz hγcl hcov, ihf hnz hγcl hcov]
  | pair _ _ iha ihb =>
    intro z u P θ γ hnz hγcl hcov
    simp [substAll, substTerm, iha hnz hγcl hcov, ihb hnz hγcl hcov]
  | fst _ ih => intro z u P θ γ hnz hγcl hcov; simp [substAll, substTerm, ih hnz hγcl hcov]
  | snd _ ih => intro z u P θ γ hnz hγcl hcov; simp [substAll, substTerm, ih hnz hγcl hcov]
  | cons _ _ ihh iht =>
    intro z u P θ γ hnz hγcl hcov
    simp [substAll, substTerm, ihh hnz hγcl hcov, iht hnz hγcl hcov]
  | listRec _ _ _ _ _ ihs ihn ihc =>
    intro z u P θ γ hnz hγcl hcov
    simp [substAll, substTerm, ihs hnz hγcl hcov, ihn hnz hγcl hcov, ihc hnz hγcl hcov]
  | binOp _ _ iha ihb =>
    intro z u P θ γ hnz hγcl hcov
    simp [substAll, substTerm, iha hnz hγcl hcov, ihb hnz hγcl hcov]
  | unOp _ iha => intro z u P θ γ hnz hγcl hcov; simp [substAll, substTerm, iha hnz hγcl hcov]

/-- Helper: `renExprTy r` is the identity on `substAll θ γ e` when `θ` maps `< k` into
`TargetTyScoped k'`, `r` fixes `< k'`, and every value in `γ` is `ExprClosed`. -/
theorem renExprTy_substAll_closed {Δ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping Δ k e T) :
    ∀ {k' : Nat} {r : Nat → Nat} {θ : Nat → TargetTy} {γ : TVar → Option TargetExpr},
    (∀ i, i < k' → r i = i) →
    (∀ i, i < k → TargetTyScoped k' (θ i)) →
    (∀ y w, γ y = some w → ExprClosed w) →
    renExprTy r (substAll θ γ e) = substAll θ γ e := by
  induction ht with
  | litInt _ | litBool _ | litUnit => intros; rfl
  | var _ =>
    intro k' r θ γ _ _ hγcl
    simp only [substAll]
    cases hgy : γ _ with
    | none => rfl
    | some w => exact (hγcl _ w hgy).2.1 r
  | @lam Δ k x argTy resTy body harg _ ih =>
    intro k' r θ γ hr hθ hγcl
    simp only [substAll, renExprTy, TargetExpr.lam.injEq, true_and]
    refine ⟨?_, ih hr hθ (fun y w hw => by
      by_cases hyx : (y == x) = true
      · simp [hyx] at hw
      · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hγcl y w hw)⟩
    rw [renTargetTy_congr_scoped (r₂ := id) (targetTyScoped_subst hθ harg) hr, renTargetTy_id]
  | app _ _ ihf iha =>
    intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, ihf hr hθ hγcl, iha hr hθ hγcl]
  | @tLam Δ k body T _ ih =>
    intro k' r θ γ hr hθ hγcl
    simp only [substAll, renExprTy, TargetExpr.tLam.injEq]
    refine ih (k' := k' + 1)
      (fun i hi => by cases i with | zero => rfl | succ j => simp [upRen, hr j (by omega)])
      (fun i hi => by
        cases i with
        | zero => simp [upTySubst, TargetTyScoped]
        | succ j =>
          simp only [upTySubst, liftTargetTy]
          exact targetTyScoped_ren (fun m hm => by omega) (hθ j (by omega)))
      (fun y w hw => by
        cases hgy : γ y with
        | none => simp [hgy] at hw
        | some w₀ =>
          simp only [hgy, Option.map_some, Option.some.injEq] at hw
          have hlift : liftExprTy 1 w₀ = w₀ := (hγcl y w₀ hgy).2.1 _
          rw [← hw, hlift]; exact hγcl y w₀ hgy)
  | @tApp Δ k f body argTy _ harg ih =>
    intro k' r θ γ hr hθ hγcl
    simp only [substAll, renExprTy, TargetExpr.tApp.injEq]
    refine ⟨ih hr hθ hγcl, ?_⟩
    rw [renTargetTy_congr_scoped (r₂ := id) (targetTyScoped_subst hθ harg) hr, renTargetTy_id]
  | @letE Δ k x rhs body T₁ T₂ _ _ ihr ihb =>
    intro k' r θ γ hr hθ hγcl
    simp only [substAll, renExprTy, TargetExpr.letE.injEq, true_and]
    exact ⟨ihr hr hθ hγcl, ihb hr hθ (fun y w hw => by
      by_cases hyx : (y == x) = true
      · simp [hyx] at hw
      · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hγcl y w hw)⟩
  | ifE _ _ _ ihc iht ihf =>
    intro k' r θ γ hr hθ hγcl
    simp [substAll, renExprTy, ihc hr hθ hγcl, iht hr hθ hγcl, ihf hr hθ hγcl]
  | pair _ _ iha ihb =>
    intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, iha hr hθ hγcl, ihb hr hθ hγcl]
  | fst _ ih => intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, ih hr hθ hγcl]
  | snd _ ih => intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, ih hr hθ hγcl]
  | nil hT =>
    intro k' r θ γ hr hθ _
    simp only [substAll, renExprTy, TargetExpr.nil.injEq]
    rw [renTargetTy_congr_scoped (r₂ := id) (targetTyScoped_subst hθ hT) hr, renTargetTy_id]
  | cons _ _ ihh iht =>
    intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, ihh hr hθ hγcl, iht hr hθ hγcl]
  | listRec ha hr' _ _ _ ihs ihn ihc =>
    intro k' r θ γ hr hθ hγcl
    simp only [substAll, renExprTy, TargetExpr.listRec.injEq]
    refine ⟨?_, ?_, ihs hr hθ hγcl, ihn hr hθ hγcl, ihc hr hθ hγcl⟩
    · rw [renTargetTy_congr_scoped (r₂ := id) (targetTyScoped_subst hθ ha) hr, renTargetTy_id]
    · rw [renTargetTy_congr_scoped (r₂ := id) (targetTyScoped_subst hθ hr') hr, renTargetTy_id]
  | binOp _ _ iha ihb =>
    intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, iha hr hθ hγcl, ihb hr hθ hγcl]
  | unOp _ iha => intro k' r θ γ hr hθ hγcl; simp [substAll, renExprTy, iha hr hθ hγcl]

/-- Helper: `substExprTy σ` is the identity on `substAll θ γ e` when `θ` maps `< k` into
`TargetTyScoped k'`, `σ` fixes `< k'`, and every value in `γ` is `ExprClosed`. -/
theorem substExprTy_substAll_closed {Δ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping Δ k e T) :
    ∀ {k' : Nat} {σ : Nat → TargetTy} {θ : Nat → TargetTy} {γ : TVar → Option TargetExpr},
    (∀ i, i < k' → σ i = .tBVar i) →
    (∀ i, i < k → TargetTyScoped k' (θ i)) →
    (∀ y w, γ y = some w → ExprClosed w) →
    substExprTy σ (substAll θ γ e) = substAll θ γ e := by
  induction ht with
  | litInt _ | litBool _ | litUnit => intros; rfl
  | var _ =>
    intro k' σ θ γ _ _ hγcl
    simp only [substAll]
    cases hgy : γ _ with
    | none => rfl
    | some w => exact (hγcl _ w hgy).2.2 σ
  | @lam Δ k x argTy resTy body harg _ ih =>
    intro k' σ θ γ hσ hθ hγcl
    simp only [substAll, substExprTy, TargetExpr.lam.injEq, true_and]
    exact ⟨substTargetTy_id_scoped (targetTyScoped_subst hθ harg) hσ,
      ih hσ hθ (fun y w hw => by
        by_cases hyx : (y == x) = true
        · simp [hyx] at hw
        · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hγcl y w hw)⟩
  | app _ _ ihf iha =>
    intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, ihf hσ hθ hγcl, iha hσ hθ hγcl]
  | @tLam Δ k body T _ ih =>
    intro k' σ θ γ hσ hθ hγcl
    simp only [substAll, substExprTy, TargetExpr.tLam.injEq]
    refine ih (k' := k' + 1)
      (fun i hi => by
        cases i with
        | zero => rfl
        | succ j => simp [upTySubst, liftTargetTy, hσ j (by omega), renTargetTy])
      (fun i hi => by
        cases i with
        | zero => simp [upTySubst, TargetTyScoped]
        | succ j =>
          simp only [upTySubst, liftTargetTy]
          exact targetTyScoped_ren (fun m hm => by omega) (hθ j (by omega)))
      (fun y w hw => by
        cases hgy : γ y with
        | none => simp [hgy] at hw
        | some w₀ =>
          simp only [hgy, Option.map_some, Option.some.injEq] at hw
          have hlift : liftExprTy 1 w₀ = w₀ := (hγcl y w₀ hgy).2.1 _
          rw [← hw, hlift]; exact hγcl y w₀ hgy)
  | @tApp Δ k f body argTy _ harg ih =>
    intro k' σ θ γ hσ hθ hγcl
    simp only [substAll, substExprTy, TargetExpr.tApp.injEq]
    exact ⟨ih hσ hθ hγcl, substTargetTy_id_scoped (targetTyScoped_subst hθ harg) hσ⟩
  | @letE Δ k x rhs body T₁ T₂ _ _ ihr ihb =>
    intro k' σ θ γ hσ hθ hγcl
    simp only [substAll, substExprTy, TargetExpr.letE.injEq, true_and]
    exact ⟨ihr hσ hθ hγcl, ihb hσ hθ (fun y w hw => by
      by_cases hyx : (y == x) = true
      · simp [hyx] at hw
      · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hγcl y w hw)⟩
  | ifE _ _ _ ihc iht ihf =>
    intro k' σ θ γ hσ hθ hγcl
    simp [substAll, substExprTy, ihc hσ hθ hγcl, iht hσ hθ hγcl, ihf hσ hθ hγcl]
  | pair _ _ iha ihb =>
    intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, iha hσ hθ hγcl, ihb hσ hθ hγcl]
  | fst _ ih => intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, ih hσ hθ hγcl]
  | snd _ ih => intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, ih hσ hθ hγcl]
  | nil hT =>
    intro k' σ θ γ hσ hθ _
    simp only [substAll, substExprTy, TargetExpr.nil.injEq]
    exact substTargetTy_id_scoped (targetTyScoped_subst hθ hT) hσ
  | cons _ _ ihh iht =>
    intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, ihh hσ hθ hγcl, iht hσ hθ hγcl]
  | listRec ha hr' _ _ _ ihs ihn ihc =>
    intro k' σ θ γ hσ hθ hγcl
    simp only [substAll, substExprTy, TargetExpr.listRec.injEq]
    exact ⟨substTargetTy_id_scoped (targetTyScoped_subst hθ ha) hσ,
      substTargetTy_id_scoped (targetTyScoped_subst hθ hr') hσ,
      ihs hσ hθ hγcl, ihn hσ hθ hγcl, ihc hσ hθ hγcl⟩
  | binOp _ _ iha ihb =>
    intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, iha hσ hθ hγcl, ihb hσ hθ hγcl]
  | unOp _ iha => intro k' σ θ γ hσ hθ hγcl; simp [substAll, substExprTy, iha hσ hθ hγcl]

/-- Closing substitution produces an `ExprClosed` expression whenever `TargetTyping Δ k e T`,
`θ` maps `< k` into `TargetTyScoped 0`, and `γ` maps every variable in `Δ` to an `ExprClosed`
expression. -/
theorem exprClosed_substAll {Δ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping Δ k e T)
    {θ : Nat → TargetTy} (hθ : ∀ i, i < k → TargetTyScoped 0 (θ i))
    {γ : TVar → Option TargetExpr}
    (hγcl : ∀ y w, γ y = some w → ExprClosed w)
    (hcov : ∀ y A, lookupTargetCtx Δ y = some A → ∃ w, γ y = some w) :
    ExprClosed (substAll θ γ e) :=
  ⟨fun _ _ => substTerm_substAll_inactive ht (P := fun _ => False) (fun h => h) hγcl
     (fun y A hy => Or.inr (hcov y A hy)),
   fun _ => renExprTy_substAll_closed ht (k' := 0) (fun _ hi => absurd hi (Nat.not_lt_zero _))
     hθ hγcl,
   fun _ => substExprTy_substAll_closed ht (k' := 0) (fun _ hi => absurd hi (Nat.not_lt_zero _))
     hθ hγcl⟩

end PNP.WB89DictionaryElaborationCore
