/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PierceTurner00LocalConstraintSynthCore

/-!
# Integrated Bidirectional + Local Synthesis Soundness, Type Safety & Sharpness (PT00 §2–§4)

This module connects the core bidirectional type system of
`PNP.PierceTurner00BidirectionalTypingCore` with the local type-argument constraint
synthesis engine of `PNP.PierceTurner00LocalConstraintSynthCore` to establish
**Flagship Theorem 3** for Benjamin C. Pierce and David N. Turner, *Local type inference*
(*ACM Transactions on Programming Languages and Systems* 22(1):1–44, January 2000,
`doi:10.1145/345099.345100`).

## Main Components

1. **Integrated Elaborating Bidirectional Type System (`FullSynth`, `FullCheck`,
   `fullBidirSynth`, `fullBidirCheck`):**
   - Wires `localSynthPoly` directly into the unannotated polymorphic application rule
     (`polyApp f [e₁, ..., eₘ]`): given `f ⇒ ∀^k. S₁ → ... → Sₘ → R` and synthesized
     argument types `e_i ⇒ A_i`, synthesizes the optimal type-argument vector `Us` of
     length `k`, elaborates to `appN (tappN f' Us.reverse) es'`, and returns the minimum
     possible result type `instTyN Us R`.
   - Proved sound into declarative polymorphic `F_<:` with `Top`/`Bot` (`pt00_full_bidir_sound`)
     and conservatively extending core `Synth`/`Check` (`core_to_full`).
2. **CBV Operational Semantics, Preservation, & Progress (`Step`, `Steps`,
   `pt00_progress`, `pt00_preservation`, `pt00_end_to_end_type_safety`):**
   - Formalizes call-by-value reduction (`beta`, `tbeta`, congruence rules) on `Expr`,
     proving full term/type renaming and substitution preservation, canonical forms
     (including emptiness of closed values at `Bot`), Progress, Preservation, and
     end-to-end multi-step type safety for every expression accepted by the integrated
     bidirectional + local-synthesis checker.
3. **Sharpness Boundaries (Pierce & Turner 2000 §2–§4):**
   - **Unannotated `λ`-Synthesis Failure (`pt00_sharp_unann_lam`):** `λx. x` cannot
     synthesize a type, yet checks against every `A → A`.
   - **Redex Annotation Necessity (`pt00_sharp_redex_ascription`):** `(λx. x) 5` fails
     synthesis, whereas `((λx. x) : Nat → Nat) 5` synthesizes `Nat`.
   - **Local Constraint Inconsistency & Invariant Ambiguity
     (`pt00_sharp_inconsistent_constraint`):** calling `apply : ∀X. (X → Nat) → X → Nat`
     on `(λ(x:Nat). x)` and `true` yields the unsatisfiable interval `Bool <: X <: Nat`
     and returns `none`; calling invariant `endo : ∀X. X → (X → X)` on `5` also returns
     `none`.
4. **Kernel-Verified `rfl`/`decide` Concrete Witnesses (`pt00_concrete_witnesses`):**
   - Concrete witnesses for `id 5 ⇒ Nat`, `const 5 true ⇒ Nat`, higher-order checking of
     unannotated `λx. x`, optimal `Top`/`Bot` join synthesis, contravariant upper-bound
     synthesis, and all rejection witnesses.
-/

namespace PNP.PierceTurner00SoundnessCompletenessTheorem

open PNP.PierceTurner00BidirectionalTypingCore
open PNP.PierceTurner00LocalConstraintSynthCore

/-! ## Section 1: Multi-Quantifier & Multi-Argument Elaboration Helpers -/

/-- Peels all outermost `all` quantifiers from a type, returning `(k, body)` with
`allN k body = T`. -/
def splitAll : Ty → Nat × Ty
  | .all B =>
    let (k, body) := splitAll B
    (k + 1, body)
  | T => (0, T)

/-- `splitAll` reconstructs the input type via `allN`. -/
theorem allN_splitAll : ∀ T : Ty, allN (splitAll T).1 (splitAll T).2 = T
  | .top => rfl
  | .bot => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar _ => rfl
  | .arr _ _ => rfl
  | .all B => by
    simp only [splitAll, allN]
    exact congrArg Ty.all (allN_splitAll B)

/-- Peels exactly `m` arrow domains from a type `T`, returning `(Ts, R)` with
`Ts.length = m` and `arrN Ts R = T`. -/
def splitArrN : Nat → Ty → Option (List Ty × Ty)
  | 0, R => some ([], R)
  | m + 1, .arr A B =>
    match splitArrN m B with
    | some (Ts, R) => some (A :: Ts, R)
    | none => none
  | _ + 1, _ => none

/-- Soundness of `splitArrN`: returned `(Ts, R)` satisfies `Ts.length = m` and `arrN Ts R = T`. -/
theorem splitArrN_sound :
    ∀ {m : Nat} {T : Ty} {Ts : List Ty} {R : Ty},
      splitArrN m T = some (Ts, R) → Ts.length = m ∧ arrN Ts R = T
  | 0, _, _, _, h => by
    simp only [splitArrN, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | m + 1, .arr A B, Ts, R, h => by
    simp only [splitArrN] at h
    cases hs : splitArrN m B with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ⟨hlen, harr⟩ := splitArrN_sound hs
      exact ⟨by simp [hlen], by simp [arrN, harr]⟩
  | _ + 1, .top, _, _, h | _ + 1, .bot, _, _, h | _ + 1, .nat, _, _, h
  | _ + 1, .bool, _, _, h | _ + 1, .tvar _, _, _, h | _ + 1, .all _, _, _, h => by
    simp [splitArrN] at h

/-- Applies a list of explicit type arguments left-to-right to an `Expr`. -/
def tappN : Expr → List Ty → Expr
  | f, [] => f
  | f, U :: Us => tappN (.tapp f U) Us

/-- Applies a list of term arguments left-to-right to an `Expr`. -/
def appN : Expr → List Expr → Expr
  | f, [] => f
  | f, a :: as => appN (.app f a) as

/-- `tappN` distributes over list append. -/
theorem tappN_append (f : Expr) :
    ∀ Us₁ Us₂ : List Ty, tappN f (Us₁ ++ Us₂) = tappN (tappN f Us₁) Us₂
  | [], _ => rfl
  | U :: Us₁, Us₂ => tappN_append (.tapp f U) Us₁ Us₂

/-- `allN (k + 1) B` equals `allN k (.all B)`. -/
theorem allN_succ_right : ∀ (k : Nat) (B : Ty), allN (k + 1) B = allN k (.all B)
  | 0, _ => rfl
  | k + 1, B => congrArg Ty.all (allN_succ_right k B)

/-- `instTyN Us` distributes over `arrN`. -/
theorem instTyN_arrN (Us : List Ty) (R : Ty) :
    ∀ Ts : List Ty, instTyN Us (arrN Ts R) = arrN (Ts.map (instTyN Us)) (instTyN Us R)
  | [] => rfl
  | S :: Ts => by
    simp only [arrN, List.map_cons]
    change Ty.arr (instTyN Us S) (instTyN Us (arrN Ts R)) =
      Ty.arr (instTyN Us S) (arrN (Ts.map (instTyN Us)) (instTyN Us R))
    rw [instTyN_arrN Us R Ts]

/-- Instantiating `instTyN Us' (.all B)` at `U₀` equals `instTyN (U₀ :: Us') B`. -/
theorem instTy_instTyN_cons (U₀ : Ty) (Us' : List Ty) (B : Ty) :
    instTy (substTy (liftSubst (instSubstN Us')) B) U₀ = instTyN (U₀ :: Us') B := by
  unfold instTy instTyN
  rw [substTy_comp]
  apply substTy_ext
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    simp only [liftSubst, shiftTy_eq_renTy 1 0, substTy_renTy, instSubstN,
      List.getElem?_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
    have hfn : (fun x => instSubst U₀ (if x < 0 then x else x + 1)) = Ty.tvar := by
      funext x
      simp [instSubst]
    rw [hfn]
    exact substTy_id _

/-- Declarative typing of iterated type application `tappN f Us.reverse`. -/
theorem declType_tappN_rev {Γ : List Ty} {f : Expr} :
    ∀ (Us : List Ty) (B : Ty),
      DeclType Γ f (allN Us.length B) →
      DeclType Γ (tappN f Us.reverse) (instTyN Us B)
  | [], B, hf => by
    have hid : instTyN [] B = B := by
      unfold instTyN
      have heq : instSubstN [] = Ty.tvar := by
        funext n
        simp [instSubstN]
      rw [heq, substTy_id]
    rw [hid]
    exact hf
  | U₀ :: Us', B, hf => by
    simp only [List.length_cons] at hf
    rw [allN_succ_right Us'.length B] at hf
    simp only [List.reverse_cons, tappN_append, tappN]
    have hprev := declType_tappN_rev Us' (.all B) hf
    have htapp : DeclType Γ (.tapp (tappN f Us'.reverse) U₀)
        (instTy (substTy (liftSubst (instSubstN Us')) B) U₀) := .d_tapp hprev
    rwa [instTy_instTyN_cons U₀ Us' B] at htapp

/-- Declarative typing of iterated curried term application `appN f args`. -/
theorem declType_appN {Γ : List Ty} {R : Ty} :
    ∀ (f : Expr) (args : List Expr) (Ts : List Ty),
      DeclType Γ f (arrN Ts R) →
      args.length = Ts.length →
      (∀ (i : Nat) (a : Expr) (T : Ty), args[i]? = some a → Ts[i]? = some T → DeclType Γ a T) →
      DeclType Γ (appN f args) R
  | f, [], [], hf, _, _ => hf
  | f, a :: as, T :: Ts, hf, hlen, hall => by
    have ha : DeclType Γ a T := hall 0 a T rfl rfl
    have hfa : DeclType Γ (.app f a) (arrN Ts R) := .d_app hf ha
    have hlen' : as.length = Ts.length := by simpa using hlen
    exact declType_appN (.app f a) as Ts hfa hlen'
      (fun i a' T' ha' hT' => hall (i + 1) a' T' ha' hT')
  | _, [], _ :: _, _, hlen, _ | _, _ :: _, [], _, hlen, _ => by simp at hlen

/-! ## Section 2: Integrated Bidirectional + Local Synthesis System (`FullSynth`, `FullCheck`) -/

mutual
  /-- Integrated elaborating synthesis judgment `Γ ⊢ se ⇒ T ⇝ e'` wiring Pierce & Turner's
  `localSynthPoly` directly into `polyApp`. -/
  inductive FullSynth : List Ty → SExpr → Ty → Expr → Prop where
    -- Variable lookup.
    | fs_var {Γ : List Ty} {x : Nat} {T : Ty} :
        Γ[x]? = some T → FullSynth Γ (.var x) T (.var x)
    -- Natural literal.
    | fs_nat {Γ : List Ty} (n : Nat) :
        FullSynth Γ (.natLit n) .nat (.natLit n)
    -- Boolean literal.
    | fs_bool {Γ : List Ty} (b : Bool) :
        FullSynth Γ (.boolLit b) .bool (.boolLit b)
    -- Annotated lambda abstraction.
    | fs_lamAnn {Γ : List Ty} {S T : Ty} {body : SExpr} {body' : Expr} :
        FullSynth (S :: Γ) body T body' →
        FullSynth Γ (.lamAnn S body) (.arr S T) (.lam body')
    -- Ordinary function application.
    | fs_app {Γ : List Ty} {f a : SExpr} {f' a' : Expr} {S T : Ty} :
        FullSynth Γ f (.arr S T) f' →
        FullCheck Γ a S a' →
        FullSynth Γ (.app f a) T (.app f' a')
    -- `Bot` function application.
    | fs_app_bot {Γ : List Ty} {f a : SExpr} {f' a' : Expr} :
        FullSynth Γ f .bot f' →
        FullCheck Γ a .top a' →
        FullSynth Γ (.app f a) .bot (.app f' a')
    -- Type abstraction.
    | fs_tlam {Γ : List Ty} {body : SExpr} {body' : Expr} {B : Ty} :
        FullSynth (shiftCtx 1 0 Γ) body B body' →
        FullSynth Γ (.tlam body) (.all B) (.tlam body')
    -- Explicit type application.
    | fs_tapp {Γ : List Ty} {f : SExpr} {f' : Expr} {B U : Ty} :
        FullSynth Γ f (.all B) f' →
        FullSynth Γ (.tapp f U) (instTy B U) (.tapp f' U)
    -- `Bot` type application.
    | fs_tapp_bot {Γ : List Ty} {f : SExpr} {f' : Expr} (U : Ty) :
        FullSynth Γ f .bot f' →
        FullSynth Γ (.tapp f U) .bot (.tapp f' U)
    -- Unannotated polymorphic application wired directly to `localSynthPoly` (PT00 §3).
    | fs_polyApp {Γ : List Ty} {f : SExpr} {args : List SExpr}
        {f' : Expr} {args' : List Expr}
        {k : Nat} {Ts Ss Us : List Ty} {R : Ty} :
        FullSynth Γ f (allN k (arrN Ts R)) f' →
        FullSynthList Γ args Ss args' →
        localSynthPoly k Ts R Ss = some Us →
        FullSynth Γ (.polyApp f args) (instTyN Us R) (appN (tappN f' Us.reverse) args')
    -- Type ascription.
    | fs_ascr {Γ : List Ty} {e : SExpr} {e' : Expr} {T : Ty} :
        FullCheck Γ e T e' → FullSynth Γ (.ascr e T) T e'

  /-- Integrated elaborating checking judgment `Γ ⊢ se ⇐ T ⇝ e'`. -/
  inductive FullCheck : List Ty → SExpr → Ty → Expr → Prop where
    -- Unannotated lambda checked against `S → T`.
    | fc_lamUnann {Γ : List Ty} {body : SExpr} {body' : Expr} {S T : Ty} :
        FullCheck (S :: Γ) body T body' →
        FullCheck Γ (.lamUnann body) (.arr S T) (.lam body')
    -- Unannotated lambda checked against `⊤`.
    | fc_lamUnann_top {Γ : List Ty} {body : SExpr} {body' : Expr} :
        FullCheck (.bot :: Γ) body .top body' →
        FullCheck Γ (.lamUnann body) .top (.lam body')
    -- Type abstraction checked against `∀. B`.
    | fc_tlam {Γ : List Ty} {body : SExpr} {body' : Expr} {B : Ty} :
        FullCheck (shiftCtx 1 0 Γ) body B body' →
        FullCheck Γ (.tlam body) (.all B) (.tlam body')
    -- Type abstraction checked against `⊤`.
    | fc_tlam_top {Γ : List Ty} {body : SExpr} {body' : Expr} :
        FullCheck (shiftCtx 1 0 Γ) body .top body' →
        FullCheck Γ (.tlam body) .top (.tlam body')
    -- Subsumption from synthesis to checking.
    | fc_sub {Γ : List Ty} {e : SExpr} {e' : Expr} {S T : Ty} :
        FullSynth Γ e S e' → Sub S T → FullCheck Γ e T e'

  /-- List synthesis helper for arguments of `polyApp`. -/
  inductive FullSynthList : List Ty → List SExpr → List Ty → List Expr → Prop where
    -- Empty argument list.
    | fsl_nil {Γ : List Ty} : FullSynthList Γ [] [] []
    -- Cons argument synthesis.
    | fsl_cons {Γ : List Ty} {a : SExpr} {as : List SExpr}
        {S : Ty} {Ss : List Ty} {a' : Expr} {as' : List Expr} :
        FullSynth Γ a S a' →
        FullSynthList Γ as Ss as' →
        FullSynthList Γ (a :: as) (S :: Ss) (a' :: as')
end

/-- Core bidirectional derivations embed directly into `FullSynth` / `FullCheck` with
`erase` as their elaborated target expression. -/
theorem core_to_full :
    (∀ {Γ : List Ty} {e : SExpr} {T : Ty}, Synth Γ e T → FullSynth Γ e T (erase e)) ∧
    (∀ {Γ : List Ty} {e : SExpr} {T : Ty}, Check Γ e T → FullCheck Γ e T (erase e)) := by
  refine ⟨?_, ?_⟩
  · intro Γ e T h
    exact Synth.rec
      (motive_1 := fun Γ e T _ => FullSynth Γ e T (erase e))
      (motive_2 := fun Γ e T _ => FullCheck Γ e T (erase e))
      (fun hx => .fs_var hx)
      (fun n => .fs_nat n)
      (fun b => .fs_bool b)
      (fun _ ih => .fs_lamAnn ih)
      (fun _ _ ihf iha => .fs_app ihf iha)
      (fun _ _ ihf iha => .fs_app_bot ihf iha)
      (fun _ ih => .fs_tlam ih)
      (fun _ ih => .fs_tapp ih)
      (fun U _ ih => .fs_tapp_bot U ih)
      (fun _ ih => .fs_ascr ih)
      (fun _ ih => .fc_lamUnann ih)
      (fun _ ih => .fc_lamUnann_top ih)
      (fun _ ih => .fc_tlam ih)
      (fun _ ih => .fc_tlam_top ih)
      (fun _ hsub ih => .fc_sub ih hsub)
      h
  · intro Γ e T h
    exact Check.rec
      (motive_1 := fun Γ e T _ => FullSynth Γ e T (erase e))
      (motive_2 := fun Γ e T _ => FullCheck Γ e T (erase e))
      (fun hx => .fs_var hx)
      (fun n => .fs_nat n)
      (fun b => .fs_bool b)
      (fun _ ih => .fs_lamAnn ih)
      (fun _ _ ihf iha => .fs_app ihf iha)
      (fun _ _ ihf iha => .fs_app_bot ihf iha)
      (fun _ ih => .fs_tlam ih)
      (fun _ ih => .fs_tapp ih)
      (fun U _ ih => .fs_tapp_bot U ih)
      (fun _ ih => .fs_ascr ih)
      (fun _ ih => .fc_lamUnann ih)
      (fun _ ih => .fc_lamUnann_top ih)
      (fun _ ih => .fc_tlam ih)
      (fun _ ih => .fc_tlam_top ih)
      (fun _ hsub ih => .fc_sub ih hsub)
      h

/-- Auxiliary soundness step for the `fs_polyApp` rule. -/
private theorem fs_polyApp_sound {Γ : List Ty} {f' : Expr} {args' : List Expr}
    {k : Nat} {Ts Ss Us : List Ty} {R : Ty}
    (hloc : localSynthPoly k Ts R Ss = some Us)
    (ihf : DeclType Γ f' (allN k (arrN Ts R)))
    (ihas : args'.length = Ss.length ∧
      ∀ (i : Nat) (a' : Expr) (S : Ty),
        args'[i]? = some a' → Ss[i]? = some S → DeclType Γ a' S) :
    DeclType Γ (appN (tappN f' Us.reverse) args') (instTyN Us R) := by
  obtain ⟨hlenUs, hlenSsTs, hargSub, _⟩ := localSynthPoly_optimal hloc
  rw [← hlenUs] at ihf
  have htapp := declType_tappN_rev Us (arrN Ts R) ihf
  rw [instTyN_arrN] at htapp
  refine declType_appN (tappN f' Us.reverse) args' (Ts.map (instTyN Us)) htapp
    (by simp [ihas.1, hlenSsTs]) ?_
  intro i a' Tinst ha' hTinst
  simp only [List.getElem?_map] at hTinst
  cases hTi : Ts[i]? with
  | none => simp [hTi] at hTinst
  | some T₀ =>
    simp only [hTi, Option.map_some, Option.some.injEq] at hTinst
    subst hTinst
    have haLt : i < args'.length := (List.getElem?_eq_some_iff.mp ha').1
    cases hSi : Ss[i]? with
    | none =>
      have hge := List.getElem?_eq_none_iff.mp hSi
      omega
    | some S₀ =>
      exact .d_sub (ihas.2 i a' S₀ ha' hSi) (hargSub i S₀ T₀ hSi hTi)

/-- **End-to-End Soundness of Integrated Bidirectional + Local Synthesis
(`pt00_full_bidir_sound`):**
Every derivation of `FullSynth Γ se T e'` or `FullCheck Γ se T e'` (including polymorphic
calls synthesized via `localSynthPoly`) validates declarative `DeclType Γ e' T`. -/
theorem pt00_full_bidir_sound :
    (∀ {Γ : List Ty} {se : SExpr} {T : Ty} {e' : Expr},
      FullSynth Γ se T e' → DeclType Γ e' T) ∧
    (∀ {Γ : List Ty} {se : SExpr} {T : Ty} {e' : Expr},
      FullCheck Γ se T e' → DeclType Γ e' T) := by
  refine ⟨?_, ?_⟩
  · intro Γ se T e' h
    exact FullSynth.rec
      (motive_1 := fun Γ _ T e' _ => DeclType Γ e' T)
      (motive_2 := fun Γ _ T e' _ => DeclType Γ e' T)
      (motive_3 := fun Γ _ Ss args' _ =>
        args'.length = Ss.length ∧
        ∀ (i : Nat) (a' : Expr) (S : Ty),
          args'[i]? = some a' → Ss[i]? = some S → DeclType Γ a' S)
      (fun hx => .d_var hx)
      (fun n => .d_nat n)
      (fun b => .d_bool b)
      (fun _ ih => .d_lam ih)
      (fun _ _ ihf iha => .d_app ihf iha)
      (fun _ _ ihf iha => .d_app (.d_sub ihf (.bot (.arr .top .bot))) iha)
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_tapp ih)
      (fun U _ ih =>
        have h' : DeclType _ (.tapp _ U) (instTy .bot U) :=
          .d_tapp (.d_sub ih (.bot (.all .bot)))
        h')
      (fun _ _ hloc ihf ihas => fs_polyApp_sound hloc ihf ihas)
      (fun _ ih => ih)
      (fun _ ih => .d_lam ih)
      (fun _ ih => .d_sub (.d_lam ih) (.top _))
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_sub (.d_tlam ih) (.top _))
      (fun _ hsub ih => .d_sub ih hsub)
      ⟨rfl, fun _ _ _ ha _ => by simp at ha⟩
      (fun _ _ iha ihas =>
        ⟨by simp [ihas.1], fun i a' S ha' hS => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hS
            subst ha'; subst hS
            exact iha
          | succ k => exact ihas.2 k a' S ha' hS⟩)
      h
  · intro Γ se T e' h
    exact FullCheck.rec
      (motive_1 := fun Γ _ T e' _ => DeclType Γ e' T)
      (motive_2 := fun Γ _ T e' _ => DeclType Γ e' T)
      (motive_3 := fun Γ _ Ss args' _ =>
        args'.length = Ss.length ∧
        ∀ (i : Nat) (a' : Expr) (S : Ty),
          args'[i]? = some a' → Ss[i]? = some S → DeclType Γ a' S)
      (fun hx => .d_var hx)
      (fun n => .d_nat n)
      (fun b => .d_bool b)
      (fun _ ih => .d_lam ih)
      (fun _ _ ihf iha => .d_app ihf iha)
      (fun _ _ ihf iha => .d_app (.d_sub ihf (.bot (.arr .top .bot))) iha)
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_tapp ih)
      (fun U _ ih =>
        have h' : DeclType _ (.tapp _ U) (instTy .bot U) :=
          .d_tapp (.d_sub ih (.bot (.all .bot)))
        h')
      (fun _ _ hloc ihf ihas => fs_polyApp_sound hloc ihf ihas)
      (fun _ ih => ih)
      (fun _ ih => .d_lam ih)
      (fun _ ih => .d_sub (.d_lam ih) (.top _))
      (fun _ ih => .d_tlam ih)
      (fun _ ih => .d_sub (.d_tlam ih) (.top _))
      (fun _ hsub ih => .d_sub ih hsub)
      ⟨rfl, fun _ _ _ ha _ => by simp at ha⟩
      (fun _ _ iha ihas =>
        ⟨by simp [ihas.1], fun i a' S ha' hS => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hS
            subst ha'; subst hS
            exact iha
          | succ k => exact ihas.2 k a' S ha' hS⟩)
      h

mutual
  /-- Structurally recursive integrated bidirectional + local-synthesis evaluator returning
  both the synthesis pair `(Ty × Expr)` and the checking function `Ty → Option Expr`. -/
  def fullBidirEval (Γ : List Ty) : SExpr → Option (Ty × Expr) × (Ty → Option Expr)
    | .var x =>
      let s := match Γ[x]? with | some T => some (T, .var x) | none => none
      (s, fun T => match s with
        | some (S, e') => if subDec S T then some e' else none
        | none => none)
    | .natLit n =>
      (some (.nat, .natLit n), fun T => if subDec .nat T then some (.natLit n) else none)
    | .boolLit b =>
      (some (.bool, .boolLit b), fun T => if subDec .bool T then some (.boolLit b) else none)
    | .lamUnann body =>
      (none, fun T => match T with
        | .arr dom cod =>
          match (fullBidirEval (dom :: Γ) body).2 cod with
          | some body' => some (.lam body')
          | none => none
        | .top =>
          match (fullBidirEval (.bot :: Γ) body).2 .top with
          | some body' => some (.lam body')
          | none => none
        | _ => none)
    | .lamAnn dom body =>
      let s := match (fullBidirEval (dom :: Γ) body).1 with
        | some (cod, body') => some (.arr dom cod, .lam body')
        | none => none
      (s, fun T => match s with
        | some (S, e') => if subDec S T then some e' else none
        | none => none)
    | .app f a =>
      let s := match (fullBidirEval Γ f).1 with
        | some (.arr dom cod, f') =>
          match (fullBidirEval Γ a).2 dom with
          | some a' => some (cod, .app f' a')
          | none => none
        | some (.bot, f') =>
          match (fullBidirEval Γ a).2 .top with
          | some a' => some (.bot, .app f' a')
          | none => none
        | _ => none
      (s, fun T => match s with
        | some (S, e') => if subDec S T then some e' else none
        | none => none)
    | .tlam body =>
      let s := match (fullBidirEval (shiftCtx 1 0 Γ) body).1 with
        | some (B, body') => some (.all B, .tlam body')
        | none => none
      (s, fun T => match T with
        | .all B =>
          match (fullBidirEval (shiftCtx 1 0 Γ) body).2 B with
          | some body' => some (.tlam body')
          | none => none
        | .top =>
          match (fullBidirEval (shiftCtx 1 0 Γ) body).2 .top with
          | some body' => some (.tlam body')
          | none => none
        | _ => match s with
          | some (S, e') => if subDec S T then some e' else none
          | none => none)
    | .tapp f U =>
      let s := match (fullBidirEval Γ f).1 with
        | some (.all B, f') => some (instTy B U, .tapp f' U)
        | some (.bot, f') => some (.bot, .tapp f' U)
        | _ => none
      (s, fun T => match s with
        | some (S, e') => if subDec S T then some e' else none
        | none => none)
    | .polyApp f args =>
      let s := match (fullBidirEval Γ f).1, fullBidirEvalList Γ args with
        | some (Tf, f'), some (Ss, args') =>
          let (k, bodyTy) := splitAll Tf
          match splitArrN Ss.length bodyTy with
          | some (Ts, R) =>
            match localSynthPoly k Ts R Ss with
            | some Us => some (instTyN Us R, appN (tappN f' Us.reverse) args')
            | none => none
          | none => none
        | _, _ => none
      (s, fun T => match s with
        | some (S, e') => if subDec S T then some e' else none
        | none => none)
    | .ascr e T₀ =>
      let s := match (fullBidirEval Γ e).2 T₀ with
        | some e' => some (T₀, e')
        | none => none
      (s, fun T => match s with
        | some (S, e') => if subDec S T then some e' else none
        | none => none)

  /-- Structurally recursive list synthesizer for arguments of `polyApp`. -/
  def fullBidirEvalList (Γ : List Ty) : List SExpr → Option (List Ty × List Expr)
    | [] => some ([], [])
    | a :: as =>
      match (fullBidirEval Γ a).1, fullBidirEvalList Γ as with
      | some (S, a'), some (Ss, as') => some (S :: Ss, a' :: as')
      | _, _ => none
end

/-- Executable integrated bidirectional + local-synthesis elaborator returning
`(synthesizedType, elaboratedExpr)`. -/
def fullBidirSynth (Γ : List Ty) (e : SExpr) : Option (Ty × Expr) :=
  (fullBidirEval Γ e).1

/-- Executable integrated bidirectional checker returning the elaborated `Expr`. -/
def fullBidirCheck (Γ : List Ty) (e : SExpr) (T : Ty) : Option Expr :=
  (fullBidirEval Γ e).2 T

/-- Executable list synthesizer for arguments of `polyApp`. -/
def fullBidirSynthList (Γ : List Ty) (args : List SExpr) : Option (List Ty × List Expr) :=
  fullBidirEvalList Γ args

/-- Helper proving fallback subsumption soundness for `fullBidirCheck`. -/
private theorem fullCheck_sub_fallback {Γ : List Ty} {e : SExpr} {T : Ty} {e' : Expr}
    (hS : ∀ S e₀, fullBidirSynth Γ e = some (S, e₀) → FullSynth Γ e S e₀)
    (h : (match fullBidirSynth Γ e with
      | some (S, e₀) => if subDec S T then some e₀ else none
      | none => none) = some e') :
    FullCheck Γ e T e' := by
  cases hs : fullBidirSynth Γ e with
  | none => simp [hs] at h
  | some p =>
    rw [hs] at h
    rcases p with ⟨S, e₀⟩
    dsimp at h
    split at h
    · rename_i hsub
      cases h
      exact .fc_sub (hS S e' hs) ((subDec_iff S T).1 hsub)
    · cases h

/-- Combined soundness induction for `fullBidirSynth`, `fullBidirCheck`, and
`fullBidirSynthList`. -/
private theorem fullBidir_sound_aux :
    ∀ n : Nat,
      (∀ (Γ : List Ty) (e : SExpr) (T : Ty) (e' : Expr),
        sizeOf e ≤ n → fullBidirSynth Γ e = some (T, e') → FullSynth Γ e T e') ∧
      (∀ (Γ : List Ty) (e : SExpr) (T : Ty) (e' : Expr),
        sizeOf e ≤ n → fullBidirCheck Γ e T = some e' → FullCheck Γ e T e') ∧
      (∀ (Γ : List Ty) (args : List SExpr) (Ss : List Ty) (args' : List Expr),
        sizeOf args ≤ n → fullBidirSynthList Γ args = some (Ss, args') →
        FullSynthList Γ args Ss args')
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro _ e _ _ hle _; cases e <;> simp at hle
    · intro _ e _ _ hle _; cases e <;> simp at hle
    · intro _ args _ _ hle _; cases args <;> simp at hle
  | n + 1 => by
    have ih := fullBidir_sound_aux n
    have hS : ∀ (Γ : List Ty) (e : SExpr) (T : Ty) (e' : Expr),
        sizeOf e ≤ n + 1 → fullBidirSynth Γ e = some (T, e') → FullSynth Γ e T e' := by
      intro Γ e T e' hle h
      cases e with
      | var x =>
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hx : Γ[x]? with
        | none => simp [hx] at h
        | some S =>
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .fs_var hx
      | natLit k =>
        simp only [fullBidirSynth, fullBidirEval, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .fs_nat k
      | boolLit b =>
        simp only [fullBidirSynth, fullBidirEval, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .fs_bool b
      | lamUnann _ => simp [fullBidirSynth, fullBidirEval] at h
      | lamAnn dom body =>
        have hsz : sizeOf body ≤ n := by simp at hle; omega
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hb : (fullBidirEval (dom :: Γ) body).1 with
        | none => simp [hb] at h
        | some p =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .fs_lamAnn (ih.1 (dom :: Γ) body p.1 p.2 hsz hb)
      | app f a =>
        have hfsz : sizeOf f ≤ n := by simp at hle; omega
        have hasz : sizeOf a ≤ n := by simp at hle; omega
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hf : (fullBidirEval Γ f).1 with
        | none => simp [hf] at h
        | some pf =>
          rw [hf] at h
          rcases pf with ⟨Sf, f'⟩
          cases Sf with
          | arr dom cod =>
            dsimp at h
            cases ha : (fullBidirEval Γ a).2 dom with
            | none => simp [ha] at h
            | some a' =>
              simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact .fs_app (ih.1 Γ f (.arr dom cod) f' hfsz hf)
                (ih.2.1 Γ a dom a' hasz ha)
          | bot =>
            dsimp at h
            cases ha : (fullBidirEval Γ a).2 .top with
            | none => simp [ha] at h
            | some a' =>
              simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact .fs_app_bot (ih.1 Γ f .bot f' hfsz hf)
                (ih.2.1 Γ a .top a' hasz ha)
          | top | nat | bool | tvar _ | all _ => cases h
      | tlam body =>
        have hsz : sizeOf body ≤ n := by simp at hle; omega
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hb : (fullBidirEval (shiftCtx 1 0 Γ) body).1 with
        | none => simp [hb] at h
        | some p =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .fs_tlam (ih.1 (shiftCtx 1 0 Γ) body p.1 p.2 hsz hb)
      | tapp f U =>
        have hfsz : sizeOf f ≤ n := by simp at hle; omega
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hf : (fullBidirEval Γ f).1 with
        | none => simp [hf] at h
        | some pf =>
          rw [hf] at h
          rcases pf with ⟨Sf, f'⟩
          cases Sf with
          | all B =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact .fs_tapp (ih.1 Γ f (.all B) f' hfsz hf)
          | bot =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact .fs_tapp_bot U (ih.1 Γ f .bot f' hfsz hf)
          | top | nat | bool | tvar _ | arr _ _ => cases h
      | polyApp f args =>
        have hfsz : sizeOf f ≤ n := by simp at hle; omega
        have hasz : sizeOf args ≤ n := by simp at hle; omega
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hf : (fullBidirEval Γ f).1 with
        | none => simp [hf] at h
        | some pf =>
          cases ha : fullBidirEvalList Γ args with
          | none => simp [hf, ha] at h
          | some pa =>
            simp only [hf, ha] at h
            rcases pf with ⟨Tf, f'⟩
            rcases pa with ⟨Ss, args'⟩
            dsimp at h
            cases hsp : splitArrN Ss.length (splitAll Tf).2 with
            | none => simp [hsp] at h
            | some psp =>
              rw [hsp] at h
              rcases psp with ⟨Ts, R⟩
              dsimp at h
              cases hloc : localSynthPoly (splitAll Tf).1 Ts R Ss with
              | none => simp [hloc] at h
              | some Us =>
                simp only [hloc, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ⟨_, harr⟩ := splitArrN_sound hsp
                have hfSyn := ih.1 Γ f Tf f' hfsz hf
                have hTfEq : allN (splitAll Tf).1 (arrN Ts R) = Tf := by
                  rw [harr, allN_splitAll]
                rw [← hTfEq] at hfSyn
                exact .fs_polyApp hfSyn (ih.2.2 Γ args Ss args' hasz ha) hloc
      | ascr e₀ A =>
        have hsz : sizeOf e₀ ≤ n := by simp at hle; omega
        simp only [fullBidirSynth, fullBidirEval] at h
        cases hc : (fullBidirEval Γ e₀).2 A with
        | none => simp [hc] at h
        | some e₀' =>
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .fs_ascr (ih.2.1 Γ e₀ A e₀' hsz hc)
    have hC : ∀ (Γ : List Ty) (e : SExpr) (T : Ty) (e' : Expr),
        sizeOf e ≤ n + 1 → fullBidirCheck Γ e T = some e' → FullCheck Γ e T e' := by
      intro Γ e T e' hle h
      cases e with
      | lamUnann body =>
        have hsz : sizeOf body ≤ n := by simp at hle; omega
        cases T with
        | arr dom cod =>
          simp only [fullBidirCheck, fullBidirEval] at h
          cases hb : (fullBidirEval (dom :: Γ) body).2 cod with
          | none => simp [hb] at h
          | some body' =>
            simp only [hb, Option.some.injEq] at h
            subst h
            exact .fc_lamUnann (ih.2.1 (dom :: Γ) body cod body' hsz hb)
        | top =>
          simp only [fullBidirCheck, fullBidirEval] at h
          cases hb : (fullBidirEval (.bot :: Γ) body).2 .top with
          | none => simp [hb] at h
          | some body' =>
            simp only [hb, Option.some.injEq] at h
            subst h
            exact .fc_lamUnann_top (ih.2.1 (.bot :: Γ) body .top body' hsz hb)
        | bot | nat | bool | tvar _ | all _ => simp [fullBidirCheck, fullBidirEval] at h
      | tlam body =>
        have hsz : sizeOf body ≤ n := by simp at hle; omega
        cases T with
        | all B =>
          simp only [fullBidirCheck, fullBidirEval] at h
          cases hb : (fullBidirEval (shiftCtx 1 0 Γ) body).2 B with
          | none => simp [hb] at h
          | some body' =>
            simp only [hb, Option.some.injEq] at h
            subst h
            exact .fc_tlam (ih.2.1 (shiftCtx 1 0 Γ) body B body' hsz hb)
        | top =>
          simp only [fullBidirCheck, fullBidirEval] at h
          cases hb : (fullBidirEval (shiftCtx 1 0 Γ) body).2 .top with
          | none => simp [hb] at h
          | some body' =>
            simp only [hb, Option.some.injEq] at h
            subst h
            exact .fc_tlam_top (ih.2.1 (shiftCtx 1 0 Γ) body .top body' hsz hb)
        | bot | nat | bool | tvar _ | arr _ _ =>
          exact fullCheck_sub_fallback (fun S e₀ hs => hS Γ (.tlam body) S e₀ hle hs) h
      | var _ | natLit _ | boolLit _ | lamAnn _ _ | app _ _ | tapp _ _ | polyApp _ _ | ascr _ _ =>
        exact fullCheck_sub_fallback (fun S e₀ hs => hS Γ _ S e₀ hle hs) h
    have hL : ∀ (Γ : List Ty) (args : List SExpr) (Ss : List Ty) (args' : List Expr),
        sizeOf args ≤ n + 1 → fullBidirSynthList Γ args = some (Ss, args') →
        FullSynthList Γ args Ss args' := by
      intro Γ args Ss args' hle h
      cases args with
      | nil =>
        simp only [fullBidirSynthList, fullBidirEvalList, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .fsl_nil
      | cons a as =>
        have hasz : sizeOf a ≤ n := by simp at hle; omega
        have hassz : sizeOf as ≤ n := by simp at hle; omega
        simp only [fullBidirSynthList, fullBidirEvalList] at h
        cases ha : (fullBidirEval Γ a).1 with
        | none => simp [ha] at h
        | some pa =>
          cases has : fullBidirEvalList Γ as with
          | none => simp [ha, has] at h
          | some pas =>
            simp only [ha, has, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact .fsl_cons (ih.1 Γ a pa.1 pa.2 hasz ha) (ih.2.2 Γ as pas.1 pas.2 hassz has)
    exact ⟨hS, hC, hL⟩

/-- Executable `fullBidirSynth` is sound with respect to `FullSynth` and `DeclType`. -/
theorem fullBidirSynth_sound {Γ : List Ty} {e : SExpr} {T : Ty} {e' : Expr}
    (h : fullBidirSynth Γ e = some (T, e')) : FullSynth Γ e T e' ∧ DeclType Γ e' T :=
  let hfs := (fullBidir_sound_aux (sizeOf e)).1 Γ e T e' (Nat.le_refl _) h
  ⟨hfs, pt00_full_bidir_sound.1 hfs⟩

/-- Executable `fullBidirCheck` is sound with respect to `FullCheck` and `DeclType`. -/
theorem fullBidirCheck_sound {Γ : List Ty} {e : SExpr} {T : Ty} {e' : Expr}
    (h : fullBidirCheck Γ e T = some e') : FullCheck Γ e T e' ∧ DeclType Γ e' T :=
  let hfc := (fullBidir_sound_aux (sizeOf e)).2.1 Γ e T e' (Nat.le_refl _) h
  ⟨hfc, pt00_full_bidir_sound.2 hfc⟩

/-! ## Section 3: CBV Operational Semantics, Preservation, & Progress for `Expr` -/

/-- Call-by-value values of the erased polymorphic language `Expr`. -/
inductive IsValue : Expr → Prop where
  -- Natural literals are values.
  | natLit (n : Nat) : IsValue (.natLit n)
  -- Boolean literals are values.
  | boolLit (b : Bool) : IsValue (.boolLit b)
  -- Lambda abstractions are values.
  | lam (body : Expr) : IsValue (.lam body)
  -- Type abstractions are values.
  | tlam (body : Expr) : IsValue (.tlam body)

/-- Renames term variables inside `Expr` according to `ρ : Nat → Nat`. -/
def renExpr (ρ : Nat → Nat) : Expr → Expr
  | .var x => .var (ρ x)
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .lam body => .lam (renExpr (liftRen ρ) body)
  | .app f a => .app (renExpr ρ f) (renExpr ρ a)
  | .tlam body => .tlam (renExpr ρ body)
  | .tapp f U => .tapp (renExpr ρ f) U

/-- Renames type variables inside `Expr` according to `ρ : Nat → Nat`. -/
def renTyInExpr (ρ : Nat → Nat) : Expr → Expr
  | .var x => .var x
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .lam body => .lam (renTyInExpr ρ body)
  | .app f a => .app (renTyInExpr ρ f) (renTyInExpr ρ a)
  | .tlam body => .tlam (renTyInExpr (liftRen ρ) body)
  | .tapp f U => .tapp (renTyInExpr ρ f) (renTy ρ U)

/-- Substitutes type variables inside `Expr` according to `σ : Nat → Ty`. -/
def substTyInExpr (σ : Nat → Ty) : Expr → Expr
  | .var x => .var x
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .lam body => .lam (substTyInExpr σ body)
  | .app f a => .app (substTyInExpr σ f) (substTyInExpr σ a)
  | .tlam body => .tlam (substTyInExpr (liftSubst σ) body)
  | .tapp f U => .tapp (substTyInExpr σ f) (substTy σ U)

/-- Instantiates the outermost bound type variable inside `body` with type `U`. -/
def instTyInExpr (body : Expr) (U : Ty) : Expr :=
  substTyInExpr (instSubst U) body

/-- Lifts a parallel term substitution under one `lam` binder. -/
def liftExprSubst (γ : Nat → Expr) : Nat → Expr
  | 0 => .var 0
  | x + 1 => renExpr (· + 1) (γ x)

/-- Lifts a parallel term substitution under one `tlam` binder by shifting type variables. -/
def shiftTyExprSubst (γ : Nat → Expr) : Nat → Expr :=
  fun x => renTyInExpr (· + 1) (γ x)

/-- Applies a parallel term substitution `γ : Nat → Expr` to an `Expr`. -/
def substExpr (γ : Nat → Expr) : Expr → Expr
  | .var x => γ x
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .lam body => .lam (substExpr (liftExprSubst γ) body)
  | .app f a => .app (substExpr γ f) (substExpr γ a)
  | .tlam body => .tlam (substExpr (shiftTyExprSubst γ) body)
  | .tapp f U => .tapp (substExpr γ f) U

/-- Single-variable term substitution replacing de Bruijn index `0` with `v`. -/
def instExprSubst (v : Expr) : Nat → Expr
  | 0 => v
  | x + 1 => .var x

/-- Instantiates term variable `0` in `body` with `v`. -/
def instExpr (body v : Expr) : Expr :=
  substExpr (instExprSubst v) body

/-- Term-variable renaming preserves `DeclType`. -/
theorem declType_renTerm {Γ Γ' : List Ty} {e : Expr} {T : Ty} {ρ : Nat → Nat}
    (hρ : ∀ x A, Γ[x]? = some A → Γ'[ρ x]? = some A)
    (hd : DeclType Γ e T) : DeclType Γ' (renExpr ρ e) T := by
  induction hd generalizing Γ' ρ with
  | d_var hx => exact .d_var (hρ _ _ hx)
  | d_nat n => exact .d_nat n
  | d_bool b => exact .d_bool b
  | d_lam _ ih =>
    apply DeclType.d_lam
    apply ih
    intro x A hx
    cases x with
    | zero => simpa [liftRen] using hx
    | succ k => simpa [liftRen] using hρ k A hx
  | d_app _ _ ihf iha => exact .d_app (ihf hρ) (iha hρ)
  | @d_tlam Γ₀ _ _ _ ih =>
    apply DeclType.d_tlam
    apply ih
    intro x A hx
    simp only [shiftCtx, List.getElem?_map] at hx ⊢
    cases hgx : Γ₀[x]? with
    | none => simp [hgx] at hx
    | some A₀ =>
      simp only [hgx, Option.map_some, Option.some.injEq] at hx
      subst hx
      simp [hρ x A₀ hgx]
  | d_tapp _ ih => exact .d_tapp (ih hρ)
  | d_sub _ hsub ih => exact .d_sub (ih hρ) hsub

/-- Type-variable renaming preserves `DeclType`. -/
theorem declType_renTy {Γ : List Ty} {e : Expr} {T : Ty} (ρ : Nat → Nat)
    (hd : DeclType Γ e T) : DeclType (Γ.map (renTy ρ)) (renTyInExpr ρ e) (renTy ρ T) := by
  induction hd generalizing ρ with
  | d_var hx => exact .d_var (by simp [List.getElem?_map, hx])
  | d_nat n => exact .d_nat n
  | d_bool b => exact .d_bool b
  | d_lam _ ih => exact .d_lam (ih ρ)
  | d_app _ _ ihf iha => exact .d_app (ihf ρ) (iha ρ)
  | @d_tlam Γ₀ _ _ _ ih =>
    apply DeclType.d_tlam
    have hctx : shiftCtx 1 0 (List.map (renTy ρ) Γ₀) =
        List.map (renTy (liftRen ρ)) (shiftCtx 1 0 Γ₀) := by
      simp only [shiftCtx, List.map_map]
      apply List.map_congr_left
      intro A _
      simp only [Function.comp_apply, shiftTy_eq_renTy 1 0, renTy_comp]
      apply renTy_ext
      intro n
      simp [liftRen]
    rw [hctx]
    exact ih (liftRen ρ)
  | @d_tapp _ _ B U _ ih =>
    have hinst : renTy ρ (instTy B U) = instTy (renTy (liftRen ρ) B) (renTy ρ U) := by
      unfold instTy
      rw [renTy_substTy, substTy_renTy]
      apply substTy_ext
      intro n
      cases n with
      | zero => rfl
      | succ k => rfl
    rw [hinst]
    exact .d_tapp (ih ρ)
  | d_sub _ hsub ih => exact .d_sub (ih ρ) (hsub.ren ρ)

/-- Parallel type substitution preserves `DeclType`. -/
theorem declType_substTy {Γ : List Ty} {e : Expr} {T : Ty} (σ : Nat → Ty)
    (hd : DeclType Γ e T) : DeclType (Γ.map (substTy σ)) (substTyInExpr σ e) (substTy σ T) := by
  induction hd generalizing σ with
  | d_var hx => exact .d_var (by simp [List.getElem?_map, hx])
  | d_nat n => exact .d_nat n
  | d_bool b => exact .d_bool b
  | d_lam _ ih => exact .d_lam (ih σ)
  | d_app _ _ ihf iha => exact .d_app (ihf σ) (iha σ)
  | @d_tlam Γ₀ _ _ _ ih =>
    apply DeclType.d_tlam
    have hctx : shiftCtx 1 0 (List.map (substTy σ) Γ₀) =
        List.map (substTy (liftSubst σ)) (shiftCtx 1 0 Γ₀) := by
      simp only [shiftCtx, List.map_map]
      apply List.map_congr_left
      intro A _
      simp only [Function.comp_apply]
      exact (substTy_lift_shift σ A).symm
    rw [hctx]
    exact ih (liftSubst σ)
  | d_tapp _ ih =>
    rw [substTy_instTy]
    exact .d_tapp (ih σ)
  | d_sub _ hsub ih => exact .d_sub (ih σ) (hsub.subst σ)

/-- Parallel term substitution preserves `DeclType`. -/
theorem declType_substTerm {Γ Γ' : List Ty} {e : Expr} {T : Ty} {γ : Nat → Expr}
    (hγ : ∀ x A, Γ[x]? = some A → DeclType Γ' (γ x) A)
    (hd : DeclType Γ e T) : DeclType Γ' (substExpr γ e) T := by
  induction hd generalizing Γ' γ with
  | d_var hx => exact hγ _ _ hx
  | d_nat n => exact .d_nat n
  | d_bool b => exact .d_bool b
  | d_lam _ ih =>
    apply DeclType.d_lam
    apply ih
    intro x A hx
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact .d_var rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      exact declType_renTerm (fun y B hy => by simpa using hy) (hγ k A hx)
  | d_app _ _ ihf iha => exact .d_app (ihf hγ) (iha hγ)
  | @d_tlam Γ₀ _ _ _ ih =>
    apply DeclType.d_tlam
    apply ih
    intro x A hx
    simp only [shiftCtx, List.getElem?_map] at hx
    cases hgx : Γ₀[x]? with
    | none => simp [hgx] at hx
    | some A₀ =>
      simp only [hgx, Option.map_some, Option.some.injEq] at hx
      subst hx
      have hshift : shiftTy 1 0 A₀ = renTy (· + 1) A₀ := by
        rw [shiftTy_eq_renTy 1 0]
        apply renTy_ext
        intro n
        simp
      have hctx : shiftCtx 1 0 Γ' = Γ'.map (renTy (· + 1)) := by
        simp only [shiftCtx]
        apply List.map_congr_left
        intro B _
        rw [shiftTy_eq_renTy 1 0]
        apply renTy_ext
        intro n
        simp
      rw [hshift, hctx]
      exact declType_renTy (· + 1) (hγ x A₀ hgx)
  | d_tapp _ ih => exact .d_tapp (ih hγ)
  | d_sub _ hsub ih => exact .d_sub (ih hγ) hsub

/-- Single-variable term substitution lemma for `β`-reduction. -/
theorem declType_instTerm {Γ : List Ty} {body v : Expr} {A B : Ty}
    (hbody : DeclType (A :: Γ) body B) (hv : DeclType Γ v A) :
    DeclType Γ (instExpr body v) B := by
  apply declType_substTerm _ hbody
  intro x T hx
  cases x with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    exact hv
  | succ k =>
    simp only [List.getElem?_cons_succ] at hx
    exact .d_var hx

/-- Call-by-value single-step reduction relation on `Expr`. -/
inductive Step : Expr → Expr → Prop where
  -- Reduce the function position of an application.
  | appL {f f' a : Expr} : Step f f' → Step (.app f a) (.app f' a)
  -- Reduce the argument position once the function is a value.
  | appR {f a a' : Expr} : IsValue f → Step a a' → Step (.app f a) (.app f a')
  -- Call-by-value `β`-reduction.
  | beta {body v : Expr} : IsValue v → Step (.app (.lam body) v) (instExpr body v)
  -- Reduce the polymorphic function position of a type application.
  | tappL {f f' : Expr} (U : Ty) : Step f f' → Step (.tapp f U) (.tapp f' U)
  -- Type-application `β`-reduction.
  | tbeta (body : Expr) (U : Ty) : Step (.tapp (.tlam body) U) (instTyInExpr body U)

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps : Expr → Expr → Prop where
  -- Zero steps.
  | refl (e : Expr) : Steps e e
  -- One step followed by zero or more steps.
  | tail {e₁ e₂ e₃ : Expr} : Step e₁ e₂ → Steps e₂ e₃ → Steps e₁ e₃

/-- Canonical form lemma: no closed value has type `Bot`. -/
theorem canonical_bot_empty {v : Expr} (hv : IsValue v) (hd : DeclType [] v .bot) : False := by
  cases hv with
  | natLit n => cases declType_nat_inv hd
  | boolLit b => cases declType_bool_inv hd
  | lam body =>
    obtain ⟨_, _, _, hsub⟩ := declType_lam_inv hd
    cases hsub
  | tlam body =>
    obtain ⟨_, _, hsub⟩ := declType_tlam_inv hd
    cases hsub

/-- Canonical form lemma for function types: every closed value of type `A → B` is a `lam`. -/
theorem canonical_arr {v : Expr} {A B : Ty} (hv : IsValue v) (hd : DeclType [] v (.arr A B)) :
    ∃ body, v = .lam body := by
  cases hv with
  | natLit n => cases declType_nat_inv hd
  | boolLit b => cases declType_bool_inv hd
  | lam body => exact ⟨body, rfl⟩
  | tlam body =>
    obtain ⟨_, _, hsub⟩ := declType_tlam_inv hd
    cases hsub

/-- Canonical form lemma for universal types: every closed value of type `∀. B` is a `tlam`. -/
theorem canonical_all {v : Expr} {B : Ty} (hv : IsValue v) (hd : DeclType [] v (.all B)) :
    ∃ body, v = .tlam body := by
  cases hv with
  | natLit n => cases declType_nat_inv hd
  | boolLit b => cases declType_bool_inv hd
  | lam body =>
    obtain ⟨_, _, _, hsub⟩ := declType_lam_inv hd
    cases hsub
  | tlam body => exact ⟨body, rfl⟩

/-- **CBV Progress (`pt00_progress`):**
Every closed well-typed `Expr` is either a value or can take a CBV step. -/
theorem pt00_progress {e : Expr} {T : Ty} (hd : DeclType [] e T) :
    IsValue e ∨ ∃ e', Step e e' := by
  generalize hΓ : ([] : List Ty) = Γ at hd
  induction hd with
  | d_var hx =>
    subst hΓ
    simp at hx
  | d_nat n => exact Or.inl (.natLit n)
  | d_bool b => exact Or.inl (.boolLit b)
  | d_lam _ => exact Or.inl (.lam _)
  | d_tlam _ => exact Or.inl (.tlam _)
  | d_app hf ha ihf iha =>
    subst hΓ
    rcases ihf rfl with hvf | ⟨f', hsf⟩
    · rcases iha rfl with hva | ⟨a', hsa⟩
      · obtain ⟨body, rfl⟩ := canonical_arr hvf hf
        exact Or.inr ⟨instExpr body _, .beta hva⟩
      · exact Or.inr ⟨_, .appR hvf hsa⟩
    · exact Or.inr ⟨_, .appL hsf⟩
  | d_tapp hf ihf =>
    subst hΓ
    rcases ihf rfl with hvf | ⟨f', hsf⟩
    · obtain ⟨body, rfl⟩ := canonical_all hvf hf
      exact Or.inr ⟨instTyInExpr body _, .tbeta body _⟩
    · exact Or.inr ⟨_, .tappL _ hsf⟩
  | d_sub _ _ ih => exact ih hΓ

/-- **CBV Preservation (`pt00_preservation`):**
Single-step CBV reduction preserves declarative typing in the empty context. -/
theorem pt00_preservation {e e' : Expr} {T : Ty}
    (hd : DeclType [] e T) (hs : Step e e') : DeclType [] e' T := by
  induction hs generalizing T with
  | appL hsf ih =>
    obtain ⟨A, B, hf, ha, hsub⟩ := declType_app_inv hd
    exact .d_sub (.d_app (ih hf) ha) hsub
  | appR _ hsa ih =>
    obtain ⟨A, B, hf, ha, hsub⟩ := declType_app_inv hd
    exact .d_sub (.d_app hf (ih ha)) hsub
  | beta _ =>
    obtain ⟨A, B, hf, ha, hsub⟩ := declType_app_inv hd
    obtain ⟨A', B', hbody, hsubLam⟩ := declType_lam_inv hf
    cases hsubLam with
    | arr hdom hcod =>
      have ha' : DeclType [] _ A' := .d_sub ha hdom
      exact .d_sub (declType_instTerm hbody ha') (hcod.trans hsub)
  | tappL U hsf ih =>
    obtain ⟨B, hf, hsub⟩ := declType_tapp_inv hd
    exact .d_sub (.d_tapp (ih hf)) hsub
  | tbeta body U =>
    obtain ⟨B, hf, hsub⟩ := declType_tapp_inv hd
    obtain ⟨B', hbody, hsubAll⟩ := declType_tlam_inv hf
    cases hsubAll with
    | all hB'B =>
      have hinst : DeclType [] (instTyInExpr body U) (instTy B' U) := by
        simpa [instTyInExpr, instTy, shiftCtx] using declType_substTy (instSubst U) hbody
      exact .d_sub hinst ((hB'B.subst (instSubst U)).trans hsub)

/-- Multi-step preservation along `Steps`. -/
theorem pt00_preservation_steps {e e' : Expr} {T : Ty}
    (hd : DeclType [] e T) (hs : Steps e e') : DeclType [] e' T := by
  induction hs with
  | refl => exact hd
  | tail hstep _ ih => exact ih (pt00_preservation hd hstep)

/-- **End-to-End Type Safety (`pt00_end_to_end_type_safety`):**
Every closed surface term accepted by `FullSynth`, `FullCheck`, `fullBidirSynth`, or
`fullBidirCheck` elaborates to a target term `e` that never gets stuck under arbitrary
multi-step CBV execution while preserving its inferred/checked type `T`. -/
theorem pt00_end_to_end_type_safety :
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      FullSynth [] se T e → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      FullCheck [] se T e → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      fullBidirSynth [] se = some (T, e) → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      fullBidirCheck [] se T = some e → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ hfs hsteps
    have hd := pt00_preservation_steps (pt00_full_bidir_sound.1 hfs) hsteps
    exact ⟨hd, pt00_progress hd⟩
  · intro _ _ _ _ hfc hsteps
    have hd := pt00_preservation_steps (pt00_full_bidir_sound.2 hfc) hsteps
    exact ⟨hd, pt00_progress hd⟩
  · intro _ _ _ _ hbs hsteps
    have hd := pt00_preservation_steps (fullBidirSynth_sound hbs).2 hsteps
    exact ⟨hd, pt00_progress hd⟩
  · intro _ _ _ _ hbc hsteps
    have hd := pt00_preservation_steps (fullBidirCheck_sound hbc).2 hsteps
    exact ⟨hd, pt00_progress hd⟩

/-! ## Section 4: Sharpness Boundaries & Kernel-Verified Concrete Witnesses -/

/-- Type of polymorphic identity `∀X. X → X`. -/
def tyId : Ty := .all (.arr (.tvar 0) (.tvar 0))

/-- Type of polymorphic `const : ∀X. ∀Y. X → Y → X` (inner index `0` is `Y`, outer index
`1` is `X`). -/
def tyConst : Ty := .all (.all (.arr (.tvar 1) (.arr (.tvar 0) (.tvar 1))))

/-- Type of polymorphic higher-order `apply : ∀X. (X → Nat) → X → Nat`. -/
def tyApply : Ty := .all (.arr (.arr (.tvar 0) .nat) (.arr (.tvar 0) .nat))

/-- Type of polymorphic `choose : ∀X. X → X → X` demonstrating `Top`-join synthesis. -/
def tyChoose : Ty := .all (.arr (.tvar 0) (.arr (.tvar 0) (.tvar 0)))

/-- Type of polymorphic `empty : ∀X. Nat → X` demonstrating `Bot` minimum synthesis. -/
def tyEmpty : Ty := .all (.arr .nat (.tvar 0))

/-- Type of polymorphic contravariant `mkSink : ∀X. (X → Nat) → (X → Bool)`. -/
def tyMkSink : Ty := .all (.arr (.arr (.tvar 0) .nat) (.arr (.tvar 0) .bool))

/-- Type of polymorphic invariant `endo : ∀X. X → (X → X)`. -/
def tyEndo : Ty := .all (.arr (.tvar 0) (.arr (.tvar 0) (.tvar 0)))

/-- **Sharpness Boundary 1 — Unannotated `λ`-Synthesis Failure (`pt00_sharp_unann_lam`):**
The unannotated identity `λx. x` CANNOT synthesize a type in either core `Synth` or
integrated `FullSynth`, yet cleanly checks against EVERY `A → A`. -/
theorem pt00_sharp_unann_lam :
    (¬ ∃ T, Synth [] (.lamUnann (.var 0)) T) ∧
    (¬ ∃ T e', FullSynth [] (.lamUnann (.var 0)) T e') ∧
    (∀ A : Ty,
      Check [] (.lamUnann (.var 0)) (.arr A A) ∧
      FullCheck [] (.lamUnann (.var 0)) (.arr A A) (.lam (.var 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, h⟩; cases h
  · rintro ⟨_, _, h⟩; cases h
  · intro A
    exact ⟨.c_lamUnann (.c_sub (.s_var rfl) (Sub.refl A)),
           .fc_lamUnann (.fc_sub (.fs_var rfl) (Sub.refl A))⟩

/-- **Sharpness Boundary 2 — Redex Annotation Necessity (`pt00_sharp_redex_ascription`):**
The unannotated β-redex `(λx. x) 5` fails synthesis in both `Synth` and `FullSynth`
(no expected type flows into the head `λ`), whereas a single ascription
`((λx. x) : Nat → Nat) 5` synthesizes `Nat`. -/
theorem pt00_sharp_redex_ascription :
    (¬ ∃ T, Synth [] (.app (.lamUnann (.var 0)) (.natLit 5)) T) ∧
    (¬ ∃ T e', FullSynth [] (.app (.lamUnann (.var 0)) (.natLit 5)) T e') ∧
    Synth [] (.app (.ascr (.lamUnann (.var 0)) (.arr .nat .nat)) (.natLit 5)) .nat ∧
    bidirSynth [] (.app (.ascr (.lamUnann (.var 0)) (.arr .nat .nat)) (.natLit 5)) = some .nat := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rintro ⟨_, h⟩
    cases h with
    | s_app hf _ => cases hf
    | s_app_bot hf _ => cases hf
  · rintro ⟨_, _, h⟩
    cases h with
    | fs_app hf _ => cases hf
    | fs_app_bot hf _ => cases hf
  · exact .s_app (.s_ascr (.c_lamUnann (.c_sub (.s_var rfl) .nat))) (.c_sub (.s_nat 5) .nat)

/-- **Sharpness Boundary 3 — Local Constraint Inconsistency & Invariant Ambiguity
(`pt00_sharp_inconsistent_constraint`):**
1. Calling `apply : ∀X. (X → Nat) → X → Nat` with incompatible argument types `Nat → Nat`
   and `Bool` yields the unsatisfiable constraint `Bool <: X <: Nat` (`¬ Sub .bool .nat`),
   so both `localSynthPoly` and `fullBidirSynth` cleanly return `none`.
2. Calling `endo : ∀X. X → (X → X)` with `5 : Nat` produces `Nat <: X <: Top` where `X` is
   invariant in `X → X`, so `localSynthPoly` and `fullBidirSynth` reject the ambiguous
   return type (`none`). -/
theorem pt00_sharp_inconsistent_constraint :
    (¬ Sub .bool .nat) ∧
    localSynthPoly 1 [.arr (.tvar 0) .nat, .tvar 0] .nat [.arr .nat .nat, .bool] = none ∧
    fullBidirSynth [tyApply] (.polyApp (.var 0) [.lamAnn .nat (.var 0), .boolLit true]) = none ∧
    localSynthPoly 1 [.tvar 0] (.arr (.tvar 0) (.tvar 0)) [.nat] = none ∧
    fullBidirSynth [tyEndo] (.polyApp (.var 0) [.natLit 5]) = none := by
  exact ⟨fun h => (by cases h), by decide, by decide, by decide, by decide⟩

/-- **Kernel-Verified Concrete Witnesses (`pt00_concrete_witnesses`):**
All witnesses are verified by kernel reduction (`rfl` / `decide`):
1. Polymorphic `id 5 ⇒ Nat` (synthesizes `X := Nat`, elaborates to `(id [Nat]) 5`).
2. Polymorphic `const 5 true ⇒ Nat` (synthesizes `[Bool, Nat]`, returns `Nat`).
3. Higher-order checking of unannotated `λx. x` passed to `applyToNat : (Nat → Nat) → Nat`.
4. Optimal `Top`-join synthesis (`choose 5 true ⇒ Top`, `X := Nat ∨ Bool = Top`).
5. Optimal `Bot` minimum synthesis (`empty 5 ⇒ Bot`, `X := Bot`).
6. Optimal contravariant upper-bound synthesis (`mkSink (λ(x:Nat). x) ⇒ Nat → Bool`).
7. Rejection witnesses for unannotated `λ`, unannotated redex `(λx. x) 5`, and
   incompatible `apply (λ(x:Nat). x) true`. -/
theorem pt00_concrete_witnesses :
    -- 1. Polymorphic `id 5 ⇒ Nat`
    fullBidirSynth [tyId] (.polyApp (.var 0) [.natLit 5]) =
      some (.nat, .app (.tapp (.var 0) .nat) (.natLit 5)) ∧
    -- 2. Polymorphic `const 5 true ⇒ Nat`
    fullBidirSynth [tyConst] (.polyApp (.var 0) [.natLit 5, .boolLit true]) =
      some (.nat, .app (.app (.tapp (.tapp (.var 0) .nat) .bool) (.natLit 5)) (.boolLit true)) ∧
    -- 3. Higher-order checking of unannotated `λx. x`
    bidirSynth [.arr (.arr .nat .nat) .nat] (.app (.var 0) (.lamUnann (.var 0))) = some .nat ∧
    -- 4. Optimal `Top` join synthesis (`Nat ∨ Bool = Top`)
    localSynthPoly 1 [.tvar 0, .tvar 0] (.tvar 0) [.nat, .bool] = some [.top] ∧
    fullBidirSynth [tyChoose] (.polyApp (.var 0) [.natLit 5, .boolLit true]) =
      some (.top, .app (.app (.tapp (.var 0) .top) (.natLit 5)) (.boolLit true)) ∧
    -- 5. Optimal `Bot` minimum synthesis
    localSynthPoly 1 [.nat] (.tvar 0) [.nat] = some [.bot] ∧
    fullBidirSynth [tyEmpty] (.polyApp (.var 0) [.natLit 5]) =
      some (.bot, .app (.tapp (.var 0) .bot) (.natLit 5)) ∧
    -- 6. Optimal contravariant upper-bound synthesis (`Nat → Bool <: Bot → Bool`)
    localSynthPoly 1 [.arr (.tvar 0) .nat] (.arr (.tvar 0) .bool) [.arr .nat .nat] =
      some [.nat] ∧
    fullBidirSynth [tyMkSink] (.polyApp (.var 0) [.lamAnn .nat (.var 0)]) =
      some (.arr .nat .bool, .app (.tapp (.var 0) .nat) (.lam (.var 0))) ∧
    -- 7. Rejected unannotated `λ`, unannotated redex, & inconsistent constraint
    bidirSynth [] (.lamUnann (.var 0)) = none ∧
    bidirCheck [] (.lamUnann (.var 0)) (.arr .nat .nat) = true ∧
    bidirSynth [] (.app (.lamUnann (.var 0)) (.natLit 5)) = none ∧
    fullBidirSynth [tyApply] (.polyApp (.var 0) [.lamAnn .nat (.var 0), .boolLit true]) = none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Flagship Theorem 3 (Pierce & Turner 2000 §2–§4 — End-to-End Soundness, CBV Type
Safety, Sharpness Boundaries, & Verified Concrete Witnesses):**
Packages integrated bidirectional + local constraint synthesis soundness, CBV progress and
preservation type safety, all three sharpness boundaries, and kernel-checked concrete
witnesses. -/
theorem pt00_end_to_end_flagship :
    -- 1. Integrated soundness into declarative `F_<:` with `Top`/`Bot`
    ((∀ {Γ : List Ty} {se : SExpr} {T : Ty} {e' : Expr},
        FullSynth Γ se T e' → DeclType Γ e' T) ∧
     (∀ {Γ : List Ty} {se : SExpr} {T : Ty} {e' : Expr},
        FullCheck Γ se T e' → DeclType Γ e' T)) ∧
    -- 2. End-to-end CBV multi-step type safety (Progress + Preservation)
    ((∀ {se : SExpr} {T : Ty} {e e' : Expr},
        FullSynth [] se T e → Steps e e' →
        DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
     (∀ {se : SExpr} {T : Ty} {e e' : Expr},
        fullBidirSynth [] se = some (T, e) → Steps e e' →
        DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e''))) ∧
    -- 3. Sharpness boundaries (unannotated `λ`, β-redex ascription, constraint failure)
    ((¬ ∃ T, Synth [] (.lamUnann (.var 0)) T) ∧
     (∀ A : Ty, Check [] (.lamUnann (.var 0)) (.arr A A)) ∧
     (¬ ∃ T, Synth [] (.app (.lamUnann (.var 0)) (.natLit 5)) T) ∧
     Synth [] (.app (.ascr (.lamUnann (.var 0)) (.arr .nat .nat)) (.natLit 5)) .nat ∧
     fullBidirSynth [tyApply] (.polyApp (.var 0) [.lamAnn .nat (.var 0), .boolLit true]) = none) ∧
    -- 4. Concrete `rfl`-verified polymorphic synthesis witnesses
    (fullBidirSynth [tyId] (.polyApp (.var 0) [.natLit 5]) =
       some (.nat, .app (.tapp (.var 0) .nat) (.natLit 5)) ∧
     fullBidirSynth [tyConst] (.polyApp (.var 0) [.natLit 5, .boolLit true]) =
       some (.nat, .app (.app (.tapp (.tapp (.var 0) .nat) .bool) (.natLit 5)) (.boolLit true)) ∧
     fullBidirSynth [tyChoose] (.polyApp (.var 0) [.natLit 5, .boolLit true]) =
       some (.top, .app (.app (.tapp (.var 0) .top) (.natLit 5)) (.boolLit true))) :=
  ⟨pt00_full_bidir_sound,
   ⟨pt00_end_to_end_type_safety.1, pt00_end_to_end_type_safety.2.2.1⟩,
   ⟨pt00_sharp_unann_lam.1,
    fun A => (pt00_sharp_unann_lam.2.2 A).1,
    pt00_sharp_redex_ascription.1,
    pt00_sharp_redex_ascription.2.2.1,
    pt00_sharp_inconsistent_constraint.2.2.1⟩,
   ⟨pt00_concrete_witnesses.1,
    pt00_concrete_witnesses.2.1,
    pt00_concrete_witnesses.2.2.2.2.1⟩⟩

end PNP.PierceTurner00SoundnessCompletenessTheorem
