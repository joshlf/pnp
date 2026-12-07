/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Felleisen91LanguageAndMacroCore

/-!
# Concrete Extensions (`L_abort`, `L_state`), Determinism, and Pure `L_v` Contextual Laws

This module develops the concrete call-by-value operational semantics and contextual-equivalence
laws needed to instantiate Felleisen's (1991) non-conservativity barrier
(`doi:10.1016/0167-6423(91)90036-w`):

1. **Evaluation-Splitting Lemmas for Pure `L_v`:**
   - Exact step-counted splitting lemmas (`lv_app_eval_split`, `lv_succ_eval_split`,
     `lv_eqNat_eval_split`, `lv_ite_eval_split`) decomposing multi-step `L_v` reductions into
     strictly smaller sub-evaluations.
2. **Non-Local Control Extension `L_abort = L_v + abort`:**
   - Adds Felleisen's abortive control operator `abort e` with evaluation-context semantics
     `E[abort v] ↦ v` discarding the entire enclosing evaluation context `E`.
   - Proves unique redex decomposition (`abort_decomp_unique`), strict determinism
     (`abortStep_det`, `abortStepStar_val_det`), a verified executable stepper (`abortStep?`,
     `abortEvalFuel`, `abortEvalFuel_sound`), and **exact conservative embedding** of pure `L_v`
     inside `L_abort` (`evalLv_iff_evalLabort_on_pure`, `abortExt : LangExt LvLang AbortLang`).
3. **Mutable-State Extension `L_state = L_v + cell` (`get` / `set`):**
   - Adds a global mutable natural-number cell with `get` and `set e` threading store `s : Nat`.
   - Proves strict determinism (`stateStep_det`, `stateStepStar_val_det`), a verified executable
     stepper (`stateStep?`, `stateEvalFuel`, `stateEvalFuel_sound`), and **exact conservative
     embedding** of pure `L_v` inside `L_state` (`evalLv_iff_evalLstate_on_pure`,
     `stateExt : LangExt LvLang StateLang`).
4. **Purity Law A (Strict Context-Discard Law for `L_v`):**
   - Proves `lv_lawA_strict_discard_obsEquiv : ObsEquiv LvLang e_seq e_bot`, where
     `e_seq := λf. (f () ; Ω)` and `e_bot := λf. Ω`: in pure `L_v`, no function `f` can escape
     an enclosing `(_ ; Ω)` evaluation frame.
5. **Purity Law B (Idempotent / Referential-Transparency Law for `L_v`):**
   - Proves `lv_lawB_idempotent_call_obsEquiv : ObsEquiv LvLang e_twice_eq e_once`, where
     `e_twice_eq := λf. let a = f () in let b = f () in if eqNat a b then () else Ω` and
     `e_once := λf. let a = f () in if eqNat a a then () else Ω`: in pure `L_v`, calling a thunk
     twice deterministically produces identical results.

## Prior Art Credit

These operational-equivalence laws and control/state language extensions formalize the central
separations of Matthias Felleisen, *"On the expressive power of programming languages"*, *Science
of Computer Programming* **17**(1–3):35–75 (1991), `doi:10.1016/0167-6423(91)90036-w`, alongside
standard contextual-equivalence proof techniques (Howe 1989; Pitts 2005; Riecke 1993; Mitchell
1993; Patrignani 2021) and prior formalizations in Coq, Agda, and Lean.
-/

namespace PNP.Felleisen91EliminabilityAndTerminationCore

open PNP.Felleisen91LanguageAndMacroCore

/-! ## Section 1: Pure `L_v` Step-Star Congruences and Evaluation Splitting -/

/-- Left congruence of `LvStepStar` under application. -/
theorem lvStepStar_appL {a a' b : LvExpr} (h : LvStepStar a a') :
    LvStepStar (.app a b) (.app a' b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appL hs) ih

/-- Right congruence of `LvStepStar` under application with a value function. -/
theorem lvStepStar_appR {v b b' : LvExpr} (hv : IsLvVal v) (h : LvStepStar b b') :
    LvStepStar (.app v b) (.app v b') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appR hv hs) ih

/-- Congruence of `LvStepStar` under `succ`. -/
theorem lvStepStar_succ {a a' : LvExpr} (h : LvStepStar a a') :
    LvStepStar (.succ a) (.succ a') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.succArg hs) ih

/-- Left congruence of `LvStepStar` under `eqNat`. -/
theorem lvStepStar_eqNatL {a a' b : LvExpr} (h : LvStepStar a a') :
    LvStepStar (.eqNat a b) (.eqNat a' b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.eqNatL hs) ih

/-- Right congruence of `LvStepStar` under `eqNat` with a value left operand. -/
theorem lvStepStar_eqNatR {v b b' : LvExpr} (hv : IsLvVal v) (h : LvStepStar b b') :
    LvStepStar (.eqNat v b) (.eqNat v b') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.eqNatR hv hs) ih

/-- Guard congruence of `LvStepStar` under `ite`. -/
theorem lvStepStar_iteC {c c' t f : LvExpr} (h : LvStepStar c c') :
    LvStepStar (.ite c t f) (.ite c' t f) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.iteCond hs) ih

/-- A non-value reaching a value takes at least one step. -/
theorem lvStepsN_pos_of_not_val {k : Nat} {e w : LvExpr}
    (h : LvStepsN k e w) (hne : ¬ IsLvVal e) (hw : IsLvVal w) : 1 ≤ k := by
  cases h with
  | zero _ => exact False.elim (hne hw)
  | succ _ _ => omega

/-- A value taking `k` steps to `w` must have `k = 0` and `w = v`. -/
theorem lvStepsN_of_val {k : Nat} {v w : LvExpr}
    (hv : IsLvVal v) (h : LvStepsN k v w) : k = 0 ∧ w = v := by
  cases h with
  | zero _ => exact ⟨rfl, rfl⟩
  | succ hs _ => exact False.elim (lvVal_no_step hv hs)

/-- Step-counted evaluation splitting for `LvExpr.app`. -/
theorem lv_app_eval_split {k : Nat} {a b w : LvExpr}
    (h : LvStepsN k (.app a b) w) (hw : IsLvVal w) :
    ∃ (k₁ k₂ k₃ : Nat) (v₁ v₂ : LvExpr),
      k₁ + k₂ + k₃ = k ∧ 1 ≤ k₃ ∧
      LvStepsN k₁ a v₁ ∧ IsLvVal v₁ ∧
      LvStepsN k₂ b v₂ ∧ IsLvVal v₂ ∧
      LvStepsN k₃ (.app v₁ v₂) w := by
  induction k generalizing a b with
  | zero =>
      cases h
      simp [IsLvVal] at hw
  | succ m ih =>
      cases h with
      | succ hs hrest =>
          cases hs with
          | appL hsa =>
              obtain ⟨k₁, k₂, k₃, v₁, v₂, hsum, hk₃, h1, hv₁, h2, hv₂, h3⟩ := ih hrest
              exact ⟨k₁ + 1, k₂, k₃, v₁, v₂, by omega, hk₃, .succ hsa h1, hv₁, h2, hv₂, h3⟩
          | appR hva hsb =>
              obtain ⟨k₁, k₂, k₃, v₁, v₂, hsum, hk₃, h1, _, h2, hv₂, h3⟩ := ih hrest
              obtain ⟨rfl, rfl⟩ := lvStepsN_of_val hva h1
              exact ⟨0, k₂ + 1, k₃, v₁, v₂, by omega, hk₃, .zero v₁, hva, .succ hsb h2, hv₂, h3⟩
          | beta hvb =>
              exact ⟨0, 0, m + 1, .lam _, b, by omega, by omega,
                .zero _, by simp [IsLvVal], .zero b, hvb, .succ (.beta hvb) hrest⟩

/-- Step-counted evaluation splitting for `LvExpr.succ`. -/
theorem lv_succ_eval_split {k : Nat} {a w : LvExpr}
    (h : LvStepsN k (.succ a) w) (hw : IsLvVal w) :
    ∃ (k₁ n : Nat), k₁ + 1 = k ∧ LvStepsN k₁ a (.nat n) ∧ w = .nat (n + 1) := by
  induction k generalizing a with
  | zero =>
      cases h
      simp [IsLvVal] at hw
  | succ m ih =>
      cases h with
      | succ hs hrest =>
          cases hs with
          | succArg hsa =>
              obtain ⟨k₁, n, hsum, h1, rw⟩ := ih hrest
              exact ⟨k₁ + 1, n, by omega, .succ hsa h1, rw⟩
          | succNat =>
              obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hrest
              exact ⟨0, _, rfl, .zero _, rfl⟩

/-- Step-counted evaluation splitting for `LvExpr.eqNat`. -/
theorem lv_eqNat_eval_split {k : Nat} {a b w : LvExpr}
    (h : LvStepsN k (.eqNat a b) w) (hw : IsLvVal w) :
    ∃ (k₁ k₂ n m : Nat), k₁ + k₂ + 1 = k ∧
      LvStepsN k₁ a (.nat n) ∧ LvStepsN k₂ b (.nat m) ∧ w = .bool (n == m) := by
  induction k generalizing a b with
  | zero =>
      cases h
      simp [IsLvVal] at hw
  | succ m ih =>
      cases h with
      | succ hs hrest =>
          cases hs with
          | eqNatL hsa =>
              obtain ⟨k₁, k₂, n₁, n₂, hsum, h1, h2, rw⟩ := ih hrest
              exact ⟨k₁ + 1, k₂, n₁, n₂, by omega, .succ hsa h1, h2, rw⟩
          | eqNatR hva hsb =>
              obtain ⟨k₁, k₂, n₁, n₂, hsum, h1, h2, rw⟩ := ih hrest
              obtain ⟨rfl, rfl⟩ := lvStepsN_of_val hva h1
              exact ⟨0, k₂ + 1, n₁, n₂, by omega, .zero _, .succ hsb h2, rw⟩
          | eqNatVal =>
              obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hrest
              exact ⟨0, 0, _, _, rfl, .zero _, .zero _, rfl⟩

/-- Step-counted evaluation splitting for `LvExpr.ite`. -/
theorem lv_ite_eval_split {k : Nat} {c t f w : LvExpr}
    (h : LvStepsN k (.ite c t f) w) (hw : IsLvVal w) :
    ∃ (k₁ k₂ : Nat) (b : Bool), k₁ + 1 + k₂ = k ∧
      LvStepsN k₁ c (.bool b) ∧ LvStepsN k₂ (if b then t else f) w := by
  induction k generalizing c with
  | zero =>
      cases h
      simp [IsLvVal] at hw
  | succ m ih =>
      cases h with
      | succ hs hrest =>
          cases hs with
          | iteCond hsc =>
              obtain ⟨k₁, k₂, b, hsum, h1, h2⟩ := ih hrest
              exact ⟨k₁ + 1, k₂, b, by omega, .succ hsc h1, h2⟩
          | iteTrue =>
              exact ⟨0, m, true, by omega, .zero _, hrest⟩
          | iteFalse =>
              exact ⟨0, m, false, by omega, .zero _, hrest⟩

/-! ## Section 2: Extended Language `L_abort` (`L_v + abort`) -/

/-- Expressions of `L_abort`, extending pure `L_v` with Felleisen's non-local abort operator
`abort e` (`E[abort v] ↦ v`). -/
inductive AbortExpr : Type where
  -- De Bruijn variable index.
  | var : Nat → AbortExpr
  -- Unit value `()`.
  | unit : AbortExpr
  -- Boolean literal.
  | bool : Bool → AbortExpr
  -- Natural-number literal.
  | nat : Nat → AbortExpr
  -- `λ`-abstraction.
  | lam : AbortExpr → AbortExpr
  -- Application.
  | app : AbortExpr → AbortExpr → AbortExpr
  -- Natural successor.
  | succ : AbortExpr → AbortExpr
  -- Natural equality test.
  | eqNat : AbortExpr → AbortExpr → AbortExpr
  -- Conditional expression.
  | ite : AbortExpr → AbortExpr → AbortExpr → AbortExpr
  -- First-class abort operator `abort e` discarding the entire enclosing evaluation context.
  | abort : AbortExpr → AbortExpr
  deriving DecidableEq, Repr

/-- Value predicate for `L_abort`. -/
def IsAbortVal : AbortExpr → Prop
  | .unit => True
  | .bool _ => True
  | .nat _ => True
  | .lam _ => True
  | _ => False

/-- Decidable Boolean value check for `L_abort`. -/
def isAbortVal : AbortExpr → Bool
  | .unit => true
  | .bool _ => true
  | .nat _ => true
  | .lam _ => true
  | _ => false

/-- Equivalence between `isAbortVal e = true` and `IsAbortVal e`. -/
theorem isAbortVal_iff (e : AbortExpr) : isAbortVal e = true ↔ IsAbortVal e := by
  cases e <;> simp [isAbortVal, IsAbortVal]

/-- Parallel variable renaming on `L_abort` expressions. -/
def AbortExpr.ren (r : Nat → Nat) : AbortExpr → AbortExpr
  | .var i => .var (r i)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.ren (upRen r))
  | .app e₁ e₂ => .app (e₁.ren r) (e₂.ren r)
  | .succ e => .succ (e.ren r)
  | .eqNat e₁ e₂ => .eqNat (e₁.ren r) (e₂.ren r)
  | .ite c t f => .ite (c.ren r) (t.ren r) (f.ren r)
  | .abort e => .abort (e.ren r)

/-- Lift a parallel `L_abort` substitution under one binder. -/
def upAbortSubst (σ : Nat → AbortExpr) : Nat → AbortExpr
  | 0 => .var 0
  | n + 1 => (σ n).ren (fun i => i + 1)

/-- Parallel substitution on `L_abort` expressions. -/
def AbortExpr.subst (σ : Nat → AbortExpr) : AbortExpr → AbortExpr
  | .var i => σ i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.subst (upAbortSubst σ))
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .succ e => .succ (e.subst σ)
  | .eqNat e₁ e₂ => .eqNat (e₁.subst σ) (e₂.subst σ)
  | .ite c t f => .ite (c.subst σ) (t.subst σ) (f.subst σ)
  | .abort e => .abort (e.subst σ)

/-- Single-variable substitution environment for `L_abort`. -/
def abortSubst0Env (v : AbortExpr) : Nat → AbortExpr
  | 0 => v
  | n + 1 => .var n

/-- Substitute `v` for de Bruijn index `0` in `e`. -/
def AbortExpr.subst0 (e : AbortExpr) (v : AbortExpr) : AbortExpr :=
  e.subst (abortSubst0Env v)

/-- Single-hole syntactic contexts for `L_abort`. -/
inductive AbortCtx : Type where
  -- Empty hole context.
  | hole : AbortCtx
  -- Under `λ`.
  | lam : AbortCtx → AbortCtx
  -- Left of application.
  | appL : AbortCtx → AbortExpr → AbortCtx
  -- Right of application.
  | appR : AbortExpr → AbortCtx → AbortCtx
  -- Inside `succ`.
  | succ : AbortCtx → AbortCtx
  -- Left of `eqNat`.
  | eqNatL : AbortCtx → AbortExpr → AbortCtx
  -- Right of `eqNat`.
  | eqNatR : AbortExpr → AbortCtx → AbortCtx
  -- Guard of `ite`.
  | iteC : AbortCtx → AbortExpr → AbortExpr → AbortCtx
  -- Then-branch of `ite`.
  | iteT : AbortExpr → AbortCtx → AbortExpr → AbortCtx
  -- Else-branch of `ite`.
  | iteF : AbortExpr → AbortExpr → AbortCtx → AbortCtx
  -- Inside `abort`.
  | abort : AbortCtx → AbortCtx

/-- Plug an `AbortExpr` into a single-hole `AbortCtx`. -/
def AbortCtx.plug : AbortCtx → AbortExpr → AbortExpr
  | .hole, e => e
  | .lam C, e => .lam (C.plug e)
  | .appL C e₂, e => .app (C.plug e) e₂
  | .appR e₁ C, e => .app e₁ (C.plug e)
  | .succ C, e => .succ (C.plug e)
  | .eqNatL C e₂, e => .eqNat (C.plug e) e₂
  | .eqNatR e₁ C, e => .eqNat e₁ (C.plug e)
  | .iteC C t f, e => .ite (C.plug e) t f
  | .iteT c C f, e => .ite c (C.plug e) f
  | .iteF c t C, e => .ite c t (C.plug e)
  | .abort C, e => .abort (C.plug e)

/-- Compose two single-hole `L_abort` contexts. -/
def AbortCtx.comp : AbortCtx → AbortCtx → AbortCtx
  | .hole, C₂ => C₂
  | .lam C₁, C₂ => .lam (C₁.comp C₂)
  | .appL C₁ e₂, C₂ => .appL (C₁.comp C₂) e₂
  | .appR e₁ C₁, C₂ => .appR e₁ (C₁.comp C₂)
  | .succ C₁, C₂ => .succ (C₁.comp C₂)
  | .eqNatL C₁ e₂, C₂ => .eqNatL (C₁.comp C₂) e₂
  | .eqNatR e₁ C₁, C₂ => .eqNatR e₁ (C₁.comp C₂)
  | .iteC C₁ t f, C₂ => .iteC (C₁.comp C₂) t f
  | .iteT c C₁ f, C₂ => .iteT c (C₁.comp C₂) f
  | .iteF c t C₁, C₂ => .iteF c t (C₁.comp C₂)
  | .abort C₁, C₂ => .abort (C₁.comp C₂)

/-- Plugging into a composed `L_abort` context equals nested plugging. -/
theorem AbortCtx.plug_comp (C₁ C₂ : AbortCtx) (e : AbortExpr) :
    (C₁.comp C₂).plug e = C₁.plug (C₂.plug e) := by
  induction C₁ with
  | hole => rfl
  | lam _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | appL _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | appR _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | succ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | eqNatL _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | eqNatR _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | iteC _ _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | iteT _ _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | iteF _ _ _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]
  | abort _ ih => simp [AbortCtx.comp, AbortCtx.plug, ih]

/-- Call-by-value evaluation contexts `E` for `L_abort` (Felleisen's evaluation-context calculus). -/
inductive AbortECtx : Type where
  -- Empty evaluation context `□`.
  | hole : AbortECtx
  -- Function position `E e₂`.
  | appL : AbortECtx → AbortExpr → AbortECtx
  -- Argument position `v₁ E` where `v₁` is a value.
  | appR : (v₁ : AbortExpr) → IsAbortVal v₁ → AbortECtx → AbortECtx
  -- Successor position `succ E`.
  | succ : AbortECtx → AbortECtx
  -- Left equality operand `eqNat E e₂`.
  | eqNatL : AbortECtx → AbortExpr → AbortECtx
  -- Right equality operand `eqNat v₁ E` where `v₁` is a value.
  | eqNatR : (v₁ : AbortExpr) → IsAbortVal v₁ → AbortECtx → AbortECtx
  -- Conditional guard `if E then t else f`.
  | iteC : AbortECtx → AbortExpr → AbortExpr → AbortECtx
  -- Strict abort argument `abort E`.
  | abort : AbortECtx → AbortECtx

/-- Plug an expression into an `L_abort` evaluation context `E[e]`. -/
def AbortECtx.plug : AbortECtx → AbortExpr → AbortExpr
  | .hole, e => e
  | .appL E e₂, e => .app (E.plug e) e₂
  | .appR v₁ _ E, e => .app v₁ (E.plug e)
  | .succ E, e => .succ (E.plug e)
  | .eqNatL E e₂, e => .eqNat (E.plug e) e₂
  | .eqNatR v₁ _ E, e => .eqNat v₁ (E.plug e)
  | .iteC E t f, e => .ite (E.plug e) t f
  | .abort E, e => .abort (E.plug e)

/-- Compose two `L_abort` evaluation contexts `E₁[E₂[·]]`. -/
def AbortECtx.comp : AbortECtx → AbortECtx → AbortECtx
  | .hole, E₂ => E₂
  | .appL E₁ e₂, E₂ => .appL (E₁.comp E₂) e₂
  | .appR v₁ hv₁ E₁, E₂ => .appR v₁ hv₁ (E₁.comp E₂)
  | .succ E₁, E₂ => .succ (E₁.comp E₂)
  | .eqNatL E₁ e₂, E₂ => .eqNatL (E₁.comp E₂) e₂
  | .eqNatR v₁ hv₁ E₁, E₂ => .eqNatR v₁ hv₁ (E₁.comp E₂)
  | .iteC E₁ t f, E₂ => .iteC (E₁.comp E₂) t f
  | .abort E₁, E₂ => .abort (E₁.comp E₂)

/-- Plugging into a composed evaluation context equals nested plugging. -/
theorem AbortECtx.plug_comp (E₁ E₂ : AbortECtx) (e : AbortExpr) :
    (E₁.comp E₂).plug e = E₁.plug (E₂.plug e) := by
  induction E₁ with
  | hole => rfl
  | appL _ _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]
  | appR _ _ _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]
  | succ _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]
  | eqNatL _ _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]
  | eqNatR _ _ _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]
  | iteC _ _ _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]
  | abort _ ih => simp [AbortECtx.comp, AbortECtx.plug, ih]

/-- Local (non-abort) head reduction rules of `L_abort`. -/
inductive AbortHeadStep : AbortExpr → AbortExpr → Prop where
  -- Call-by-value `β_v`-reduction.
  | beta {body v : AbortExpr} : IsAbortVal v → AbortHeadStep (.app (.lam body) v) (body.subst0 v)
  -- Natural successor reduction.
  | succNat {n : Nat} : AbortHeadStep (.succ (.nat n)) (.nat (n + 1))
  -- Natural equality reduction.
  | eqNatVal {n m : Nat} : AbortHeadStep (.eqNat (.nat n) (.nat m)) (.bool (n == m))
  -- Conditional true branch.
  | iteTrue {t f : AbortExpr} : AbortHeadStep (.ite (.bool true) t f) t
  -- Conditional false branch.
  | iteFalse {t f : AbortExpr} : AbortHeadStep (.ite (.bool false) t f) f

/-- Predicate identifying an `L_abort` redex (either a local head redex or `abort v` on a value). -/
def IsAbortRedex (r : AbortExpr) : Prop :=
  (∃ r', AbortHeadStep r r') ∨ (∃ v, r = .abort v ∧ IsAbortVal v)

/-- No `L_abort` redex is a value. -/
theorem abortRedex_not_val {r : AbortExpr} (hr : IsAbortRedex r) : ¬ IsAbortVal r := by
  rcases hr with ⟨r', hs⟩ | ⟨v, rfl, _⟩
  · cases hs <;> simp [IsAbortVal]
  · simp [IsAbortVal]

/-- Plugging a non-value into any evaluation context produces a non-value. -/
theorem abortECtx_plug_not_val (E : AbortECtx) {r : AbortExpr} (hnv : ¬ IsAbortVal r) :
    ¬ IsAbortVal (E.plug r) := by
  cases E with
  | hole => exact hnv
  | appL _ _ | appR _ _ _ | succ _ | eqNatL _ _ | eqNatR _ _ _ | iteC _ _ _ | abort _ =>
      simp [AbortECtx.plug, IsAbortVal]

/-- Local head reductions of `L_abort` are deterministic. -/
theorem abortHeadStep_det {r r₁ r₂ : AbortExpr}
    (h₁ : AbortHeadStep r r₁) (h₂ : AbortHeadStep r r₂) : r₁ = r₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- Helper: a redex cannot equal `E.plug r'` for a non-hole evaluation context `E`. -/
private theorem abort_redex_ne_nonhole {E : AbortECtx} {r r' : AbortExpr}
    (hr : IsAbortRedex r) (hr' : IsAbortRedex r') (heq : r = E.plug r') :
    E = .hole ∧ r = r' := by
  have hnv' := abortRedex_not_val hr'
  cases E with
  | hole => exact ⟨rfl, heq⟩
  | appL E₁ e₂ =>
      rcases hr with ⟨_, hs⟩ | ⟨_, h, _⟩
      · cases hs with
        | beta _ =>
            injection heq with h1 _
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h1]; simp [IsAbortVal]))
        | succNat | eqNatVal | iteTrue | iteFalse => simp [AbortECtx.plug] at heq
      · subst h; simp [AbortECtx.plug] at heq
  | appR v₁ _ E₁ =>
      rcases hr with ⟨_, hs⟩ | ⟨_, h, _⟩
      · cases hs with
        | beta hvb =>
            injection heq with _ h2
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h2]; exact hvb))
        | succNat | eqNatVal | iteTrue | iteFalse => simp [AbortECtx.plug] at heq
      · subst h; simp [AbortECtx.plug] at heq
  | succ E₁ =>
      rcases hr with ⟨_, hs⟩ | ⟨_, h, _⟩
      · cases hs with
        | succNat =>
            injection heq with h1
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h1]; simp [IsAbortVal]))
        | beta _ | eqNatVal | iteTrue | iteFalse => simp [AbortECtx.plug] at heq
      · subst h; simp [AbortECtx.plug] at heq
  | eqNatL E₁ e₂ =>
      rcases hr with ⟨_, hs⟩ | ⟨_, h, _⟩
      · cases hs with
        | eqNatVal =>
            injection heq with h1 _
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h1]; simp [IsAbortVal]))
        | beta _ | succNat | iteTrue | iteFalse => simp [AbortECtx.plug] at heq
      · subst h; simp [AbortECtx.plug] at heq
  | eqNatR v₁ _ E₁ =>
      rcases hr with ⟨_, hs⟩ | ⟨_, h, _⟩
      · cases hs with
        | eqNatVal =>
            injection heq with _ h2
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h2]; simp [IsAbortVal]))
        | beta _ | succNat | iteTrue | iteFalse => simp [AbortECtx.plug] at heq
      · subst h; simp [AbortECtx.plug] at heq
  | iteC E₁ t f =>
      rcases hr with ⟨_, hs⟩ | ⟨_, h, _⟩
      · cases hs with
        | iteTrue =>
            injection heq with h1 _ _
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h1]; simp [IsAbortVal]))
        | iteFalse =>
            injection heq with h1 _ _
            exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h1]; simp [IsAbortVal]))
        | beta _ | succNat | eqNatVal => simp [AbortECtx.plug] at heq
      · subst h; simp [AbortECtx.plug] at heq
  | abort E₁ =>
      rcases hr with ⟨_, hs⟩ | ⟨v, h, hv⟩
      · cases hs <;> simp [AbortECtx.plug] at heq
      · subst h
        injection heq with h1
        exact False.elim (abortECtx_plug_not_val E₁ hnv' (by rw [← h1]; exact hv))

/-- **Unique Decomposition Lemma for `L_abort`:** every reducible `L_abort` expression has a
unique decomposition `E[r]` into an evaluation context `E` and redex `r`. -/
theorem abort_decomp_unique {E₁ E₂ : AbortECtx} {r₁ r₂ : AbortExpr}
    (hr₁ : IsAbortRedex r₁) (hr₂ : IsAbortRedex r₂)
    (heq : E₁.plug r₁ = E₂.plug r₂) : E₁ = E₂ ∧ r₁ = r₂ := by
  have hnv₁ := abortRedex_not_val hr₁
  have hnv₂ := abortRedex_not_val hr₂
  induction E₁ generalizing E₂ with
  | hole =>
      obtain ⟨hE, hr⟩ := abort_redex_ne_nonhole hr₁ hr₂ heq
      exact ⟨hE.symm, hr⟩
  | appL E₁ e₂ ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | appL E₂ e₂' =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 h2
          subst h2
          obtain ⟨rfl, rfl⟩ := ih h1
          exact ⟨rfl, rfl⟩
      | appR v₁ hv₁ E₂ =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 _
          exact False.elim (abortECtx_plug_not_val E₁ hnv₁ (by rw [h1]; exact hv₁))
      | succ _ | eqNatL _ _ | eqNatR _ _ _ | iteC _ _ _ | abort _ =>
          simp [AbortECtx.plug] at heq
  | appR v₁ hv₁ E₁ ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | appL E₂ e₂' =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 _
          exact False.elim (abortECtx_plug_not_val E₂ hnv₂ (by rw [← h1]; exact hv₁))
      | appR v₂ hv₂ E₂ =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 h2
          subst h1
          obtain ⟨rfl, rfl⟩ := ih h2
          exact ⟨rfl, rfl⟩
      | succ _ | eqNatL _ _ | eqNatR _ _ _ | iteC _ _ _ | abort _ =>
          simp [AbortECtx.plug] at heq
  | succ E₁ ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | succ E₂ =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1
          obtain ⟨rfl, rfl⟩ := ih h1
          exact ⟨rfl, rfl⟩
      | appL _ _ | appR _ _ _ | eqNatL _ _ | eqNatR _ _ _ | iteC _ _ _ | abort _ =>
          simp [AbortECtx.plug] at heq
  | eqNatL E₁ e₂ ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | eqNatL E₂ e₂' =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 h2
          subst h2
          obtain ⟨rfl, rfl⟩ := ih h1
          exact ⟨rfl, rfl⟩
      | eqNatR v₁ hv₁ E₂ =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 _
          exact False.elim (abortECtx_plug_not_val E₁ hnv₁ (by rw [h1]; exact hv₁))
      | appL _ _ | appR _ _ _ | succ _ | iteC _ _ _ | abort _ =>
          simp [AbortECtx.plug] at heq
  | eqNatR v₁ hv₁ E₁ ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | eqNatL E₂ e₂' =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 _
          exact False.elim (abortECtx_plug_not_val E₂ hnv₂ (by rw [← h1]; exact hv₁))
      | eqNatR v₂ hv₂ E₂ =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 h2
          subst h1
          obtain ⟨rfl, rfl⟩ := ih h2
          exact ⟨rfl, rfl⟩
      | appL _ _ | appR _ _ _ | succ _ | iteC _ _ _ | abort _ =>
          simp [AbortECtx.plug] at heq
  | iteC E₁ t f ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | iteC E₂ t' f' =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1 h2 h3
          subst h2; subst h3
          obtain ⟨rfl, rfl⟩ := ih h1
          exact ⟨rfl, rfl⟩
      | appL _ _ | appR _ _ _ | succ _ | eqNatL _ _ | eqNatR _ _ _ | abort _ =>
          simp [AbortECtx.plug] at heq
  | abort E₁ ih =>
      cases E₂ with
      | hole =>
          obtain ⟨hE, _⟩ := abort_redex_ne_nonhole hr₂ hr₁ heq.symm
          cases hE
      | abort E₂ =>
          simp only [AbortECtx.plug] at heq
          injection heq with h1
          obtain ⟨rfl, rfl⟩ := ih h1
          exact ⟨rfl, rfl⟩
      | appL _ _ | appR _ _ _ | succ _ | eqNatL _ _ | eqNatR _ _ _ | iteC _ _ _ =>
          simp [AbortECtx.plug] at heq

/-- Small-step operational semantics of `L_abort`: local head reduction inside `E` or non-local
context-discarding `E[abort v] ↦ v`. -/
inductive AbortStep : AbortExpr → AbortExpr → Prop where
  -- Local head reduction `E[r] ↦ E[r']`.
  | head (E : AbortECtx) {r r' : AbortExpr} :
      AbortHeadStep r r' → AbortStep (E.plug r) (E.plug r')
  -- Non-local abort `E[abort v] ↦ v` discarding the entire enclosing evaluation context `E`.
  | abort (E : AbortECtx) {v : AbortExpr} :
      IsAbortVal v → AbortStep (E.plug (.abort v)) v

/-- Values in `L_abort` cannot step. -/
theorem abortVal_no_step {v e' : AbortExpr} (hv : IsAbortVal v) (hs : AbortStep v e') : False := by
  cases hs with
  | head E hr =>
      exact abortECtx_plug_not_val E (abortRedex_not_val (Or.inl ⟨_, hr⟩)) hv
  | abort E hvv =>
      exact abortECtx_plug_not_val E (abortRedex_not_val (Or.inr ⟨_, rfl, hvv⟩)) hv

/-- **Determinism of `L_abort` (`abortStep_det`):** every `L_abort` expression has at most one
next step. -/
theorem abortStep_det {e e₁ e₂ : AbortExpr}
    (h₁ : AbortStep e e₁) (h₂ : AbortStep e e₂) : e₁ = e₂ := by
  cases h₁ with
  | head E₁ hr₁ =>
      generalize he : E₁.plug _ = t at h₂
      cases h₂ with
      | head E₂ hr₂ =>
          obtain ⟨rfl, hr⟩ := abort_decomp_unique (Or.inl ⟨_, hr₁⟩) (Or.inl ⟨_, hr₂⟩) he
          subst hr
          rw [abortHeadStep_det hr₁ hr₂]
      | abort E₂ hv₂ =>
          obtain ⟨rfl, hr⟩ := abort_decomp_unique (Or.inl ⟨_, hr₁⟩) (Or.inr ⟨_, rfl, hv₂⟩) he
          rw [hr] at hr₁
          cases hr₁
  | abort E₁ hv₁ =>
      generalize he : E₁.plug (.abort _) = t at h₂
      cases h₂ with
      | head E₂ hr₂ =>
          obtain ⟨rfl, hr⟩ := abort_decomp_unique (Or.inr ⟨_, rfl, hv₁⟩) (Or.inl ⟨_, hr₂⟩) he
          rw [← hr] at hr₂
          cases hr₂
      | abort E₂ hv₂ =>
          obtain ⟨rfl, hr⟩ := abort_decomp_unique (Or.inr ⟨_, rfl, hv₁⟩) (Or.inr ⟨_, rfl, hv₂⟩) he
          injection hr

/-- Reflexive-transitive closure of `AbortStep`. -/
inductive AbortStepStar : AbortExpr → AbortExpr → Prop where
  -- Zero steps.
  | refl (e : AbortExpr) : AbortStepStar e e
  -- One step followed by zero or more steps.
  | step {e₁ e₂ e₃ : AbortExpr} : AbortStep e₁ e₂ → AbortStepStar e₂ e₃ → AbortStepStar e₁ e₃

/-- Exact `k`-step reduction relation for `L_abort`. -/
inductive AbortStepsN : Nat → AbortExpr → AbortExpr → Prop where
  -- Zero steps.
  | zero (e : AbortExpr) : AbortStepsN 0 e e
  -- One step followed by `k` steps.
  | succ {k : Nat} {e₁ e₂ e₃ : AbortExpr} :
      AbortStep e₁ e₂ → AbortStepsN k e₂ e₃ → AbortStepsN (k + 1) e₁ e₃

/-- Equivalence between `AbortStepStar` and existential `AbortStepsN`. -/
theorem abortStepStar_iff_exists_stepsN {e₁ e₂ : AbortExpr} :
    AbortStepStar e₁ e₂ ↔ ∃ k : Nat, AbortStepsN k e₁ e₂ := by
  constructor
  · intro h
    induction h with
    | refl e => exact ⟨0, .zero e⟩
    | step hs _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, .succ hs hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero e => exact .refl e
    | succ hs _ ih => exact .step hs ih

/-- Multi-step evaluation to a value in `L_abort` is deterministic. -/
theorem abortStepStar_val_det {e v₁ v₂ : AbortExpr}
    (h₁ : AbortStepStar e v₁) (hv₁ : IsAbortVal v₁)
    (h₂ : AbortStepStar e v₂) (hv₂ : IsAbortVal v₂) : v₁ = v₂ := by
  induction h₁ with
  | refl e =>
      cases h₂ with
      | refl _ => rfl
      | step hs _ => exact False.elim (abortVal_no_step hv₁ hs)
  | step hs _ ih =>
      cases h₂ with
      | refl _ => exact False.elim (abortVal_no_step hv₂ hs)
      | step hs' h₂' =>
          have heq := abortStep_det hs hs'
          subst heq
          exact ih hv₁ h₂'

/-- Termination predicate for `L_abort`. -/
def AbortHalts (e : AbortExpr) : Prop :=
  ∃ v : AbortExpr, AbortStepStar e v ∧ IsAbortVal v

/-- `AbortStep` preserves and reflects `AbortHalts`. -/
theorem abortHalts_of_step {e₁ e₂ : AbortExpr} (hs : AbortStep e₁ e₂) :
    AbortHalts e₁ ↔ AbortHalts e₂ := by
  constructor
  · rintro ⟨v, hstar, hv⟩
    cases hstar with
    | refl _ => exact False.elim (abortVal_no_step hv hs)
    | step hs' hrest =>
        have heq := abortStep_det hs hs'
        subst heq
        exact ⟨v, hrest, hv⟩
  · rintro ⟨v, hstar, hv⟩
    exact ⟨v, .step hs hstar, hv⟩

/-- `L_abort` packaged as a Felleisen `ProgLang`. -/
def AbortLang : ProgLang where
  Phrase := AbortExpr
  Ctx := AbortCtx
  plug := AbortCtx.plug
  idCtx := .hole
  compCtx := AbortCtx.comp
  plug_id _ := rfl
  plug_comp := AbortCtx.plug_comp
  Halts := AbortHalts

/-- Executable auxiliary stepper for `L_abort`: returns `some (.inl e')` for a local head step
propagating through frames, or `some (.inr v)` for a non-local abort discarding all frames. -/
def abortStepAux : AbortExpr → Option (AbortExpr ⊕ AbortExpr)
  | .app (.lam body) v =>
      if isAbortVal v then some (.inl (body.subst0 v))
      else match abortStepAux v with
        | some (.inl v') => some (.inl (.app (.lam body) v'))
        | some (.inr w) => some (.inr w)
        | none => none
  | .app e₁ e₂ =>
      if isAbortVal e₁ then
        match abortStepAux e₂ with
        | some (.inl e₂') => some (.inl (.app e₁ e₂'))
        | some (.inr w) => some (.inr w)
        | none => none
      else
        match abortStepAux e₁ with
        | some (.inl e₁') => some (.inl (.app e₁' e₂))
        | some (.inr w) => some (.inr w)
        | none => none
  | .succ (.nat n) => some (.inl (.nat (n + 1)))
  | .succ e =>
      match abortStepAux e with
      | some (.inl e') => some (.inl (.succ e'))
      | some (.inr w) => some (.inr w)
      | none => none
  | .eqNat (.nat n) (.nat m) => some (.inl (.bool (n == m)))
  | .eqNat e₁ e₂ =>
      if isAbortVal e₁ then
        match abortStepAux e₂ with
        | some (.inl e₂') => some (.inl (.eqNat e₁ e₂'))
        | some (.inr w) => some (.inr w)
        | none => none
      else
        match abortStepAux e₁ with
        | some (.inl e₁') => some (.inl (.eqNat e₁' e₂))
        | some (.inr w) => some (.inr w)
        | none => none
  | .ite (.bool true) t _ => some (.inl t)
  | .ite (.bool false) _ f => some (.inl f)
  | .ite c t f =>
      match abortStepAux c with
      | some (.inl c') => some (.inl (.ite c' t f))
      | some (.inr w) => some (.inr w)
      | none => none
  | .abort e =>
      if isAbortVal e then some (.inr e)
      else match abortStepAux e with
        | some (.inl e') => some (.inl (.abort e'))
        | some (.inr w) => some (.inr w)
        | none => none
  | _ => none

/-- Executable one-step evaluator for `L_abort`. -/
def abortStep? (e : AbortExpr) : Option AbortExpr :=
  match abortStepAux e with
  | some (.inl e') => some e'
  | some (.inr v) => some v
  | none => none

/-- Soundness of `abortStepAux`. -/
private theorem abortStepAux_sound {e : AbortExpr} {res : AbortExpr ⊕ AbortExpr}
    (h : abortStepAux e = some res) :
    match res with
    | .inl e' => ∃ (E : AbortECtx) (r r' : AbortExpr),
        e = E.plug r ∧ e' = E.plug r' ∧ AbortHeadStep r r'
    | .inr v => ∃ E : AbortECtx, e = E.plug (.abort v) ∧ IsAbortVal v := by
  induction e generalizing res with
  | var _ | unit | bool _ | nat _ | lam _ => simp [abortStepAux] at h
  | app a b iha ihb =>
      cases a with
      | lam body =>
          simp only [abortStepAux] at h
          split at h
          · rename_i hvb
            injection h with hres
            subst hres
            exact ⟨.hole, _, _, rfl, rfl, .beta ((isAbortVal_iff b).mp hvb)⟩
          · cases hb : abortStepAux b with
            | none => simp [hb] at h
            | some r =>
                cases r with
                | inl b' =>
                    simp [hb] at h; subst h
                    obtain ⟨E, r₁, r₂, hb1, hb2, hrs⟩ := ihb hb
                    exact ⟨.appR (.lam body) (by simp [IsAbortVal]) E, r₁, r₂,
                      by simp [AbortECtx.plug, hb1], by simp [AbortECtx.plug, hb2], hrs⟩
                | inr w =>
                    simp [hb] at h; subst h
                    obtain ⟨E, hb1, hvw⟩ := ihb hb
                    exact ⟨.appR (.lam body) (by simp [IsAbortVal]) E,
                      by simp [AbortECtx.plug, hb1], hvw⟩
      | var _ | unit | bool _ | nat _ =>
          simp only [abortStepAux] at h
          split at h
          · rename_i hva
            cases hb : abortStepAux b with
            | none => simp [hb] at h
            | some r =>
                cases r with
                | inl b' =>
                    simp [hb] at h; subst h
                    obtain ⟨E, r₁, r₂, hb1, hb2, hrs⟩ := ihb hb
                    exact ⟨.appR _ ((isAbortVal_iff _).mp hva) E, r₁, r₂,
                      by simp [AbortECtx.plug, hb1], by simp [AbortECtx.plug, hb2], hrs⟩
                | inr w =>
                    simp [hb] at h; subst h
                    obtain ⟨E, hb1, hvw⟩ := ihb hb
                    exact ⟨.appR _ ((isAbortVal_iff _).mp hva) E,
                      by simp [AbortECtx.plug, hb1], hvw⟩
          · simp at h
      | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
          simp only [abortStepAux, isAbortVal, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i a' ha
            injection h with hres; subst hres
            obtain ⟨E, r₁, r₂, ha1, ha2, hrs⟩ := iha ha
            exact ⟨.appL E b, r₁, r₂,
              by simp [AbortECtx.plug, ha1], by simp [AbortECtx.plug, ha2], hrs⟩
          · rename_i w ha
            injection h with hres; subst hres
            obtain ⟨E, ha1, hvw⟩ := iha ha
            exact ⟨.appL E b, by simp [AbortECtx.plug, ha1], hvw⟩
          · simp at h
  | succ a iha =>
      cases a with
      | nat n =>
          simp only [abortStepAux] at h
          injection h with hres; subst hres
          exact ⟨.hole, _, _, rfl, rfl, .succNat⟩
      | var _ | unit | bool _ | lam _ =>
          simp [abortStepAux] at h
      | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
          simp only [abortStepAux] at h
          split at h
          · rename_i a' ha
            injection h with hres; subst hres
            obtain ⟨E, r₁, r₂, ha1, ha2, hrs⟩ := iha ha
            exact ⟨.succ E, r₁, r₂,
              by simp [AbortECtx.plug, ha1], by simp [AbortECtx.plug, ha2], hrs⟩
          · rename_i w ha
            injection h with hres; subst hres
            obtain ⟨E, ha1, hvw⟩ := iha ha
            exact ⟨.succ E, by simp [AbortECtx.plug, ha1], hvw⟩
          · simp at h
  | eqNat a b iha ihb =>
      cases a with
      | nat n =>
          cases b with
          | nat m =>
              simp only [abortStepAux] at h
              injection h with hres; subst hres
              exact ⟨.hole, _, _, rfl, rfl, .eqNatVal⟩
          | var _ | unit | bool _ | lam _ =>
              simp [abortStepAux, isAbortVal] at h
          | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
              simp only [abortStepAux, isAbortVal, ↓reduceIte] at h
              split at h
              · rename_i b' hb
                injection h with hres; subst hres
                obtain ⟨E, r₁, r₂, hb1, hb2, hrs⟩ := ihb hb
                exact ⟨.eqNatR (.nat n) (by simp [IsAbortVal]) E, r₁, r₂,
                  by simp [AbortECtx.plug, hb1], by simp [AbortECtx.plug, hb2], hrs⟩
              · rename_i w hb
                injection h with hres; subst hres
                obtain ⟨E, hb1, hvw⟩ := ihb hb
                exact ⟨.eqNatR (.nat n) (by simp [IsAbortVal]) E,
                  by simp [AbortECtx.plug, hb1], hvw⟩
              · simp at h
      | var _ | unit | bool _ | lam _ =>
          simp only [abortStepAux] at h
          split at h
          · rename_i hva
            cases hb : abortStepAux b with
            | none => simp [hb] at h
            | some r =>
                cases r with
                | inl b' =>
                    simp [hb] at h; subst h
                    obtain ⟨E, r₁, r₂, hb1, hb2, hrs⟩ := ihb hb
                    exact ⟨.eqNatR _ ((isAbortVal_iff _).mp hva) E, r₁, r₂,
                      by simp [AbortECtx.plug, hb1], by simp [AbortECtx.plug, hb2], hrs⟩
                | inr w =>
                    simp [hb] at h; subst h
                    obtain ⟨E, hb1, hvw⟩ := ihb hb
                    exact ⟨.eqNatR _ ((isAbortVal_iff _).mp hva) E,
                      by simp [AbortECtx.plug, hb1], hvw⟩
          · simp at h
      | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
          simp only [abortStepAux, isAbortVal, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i a' ha
            injection h with hres; subst hres
            obtain ⟨E, r₁, r₂, ha1, ha2, hrs⟩ := iha ha
            exact ⟨.eqNatL E b, r₁, r₂,
              by simp [AbortECtx.plug, ha1], by simp [AbortECtx.plug, ha2], hrs⟩
          · rename_i w ha
            injection h with hres; subst hres
            obtain ⟨E, ha1, hvw⟩ := iha ha
            exact ⟨.eqNatL E b, by simp [AbortECtx.plug, ha1], hvw⟩
          · simp at h
  | ite c t f ihc _ _ =>
      cases c with
      | bool b =>
          cases b
          · simp only [abortStepAux] at h
            injection h with hres; subst hres
            exact ⟨.hole, _, _, rfl, rfl, .iteFalse⟩
          · simp only [abortStepAux] at h
            injection h with hres; subst hres
            exact ⟨.hole, _, _, rfl, rfl, .iteTrue⟩
      | var _ | unit | nat _ | lam _ =>
          simp [abortStepAux] at h
      | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
          simp only [abortStepAux] at h
          split at h
          · rename_i c' hc
            injection h with hres; subst hres
            obtain ⟨E, r₁, r₂, hc1, hc2, hrs⟩ := ihc hc
            exact ⟨.iteC E t f, r₁, r₂,
              by simp [AbortECtx.plug, hc1], by simp [AbortECtx.plug, hc2], hrs⟩
          · rename_i w hc
            injection h with hres; subst hres
            obtain ⟨E, hc1, hvw⟩ := ihc hc
            exact ⟨.iteC E t f, by simp [AbortECtx.plug, hc1], hvw⟩
          · simp at h
  | abort a iha =>
      simp only [abortStepAux] at h
      split at h
      · rename_i hva
        injection h with hres; subst hres
        exact ⟨.hole, rfl, (isAbortVal_iff a).mp hva⟩
      · cases ha : abortStepAux a with
        | none => simp [ha] at h
        | some r =>
            cases r with
            | inl a' =>
                simp [ha] at h; subst h
                obtain ⟨E, r₁, r₂, ha1, ha2, hrs⟩ := iha ha
                exact ⟨.abort E, r₁, r₂,
                  by simp [AbortECtx.plug, ha1], by simp [AbortECtx.plug, ha2], hrs⟩
            | inr w =>
                simp [ha] at h; subst h
                obtain ⟨E, ha1, hvw⟩ := iha ha
                exact ⟨.abort E, by simp [AbortECtx.plug, ha1], hvw⟩

/-- Soundness of `abortStep?`. -/
theorem abortStep?_sound {e e' : AbortExpr} (h : abortStep? e = some e') : AbortStep e e' := by
  simp only [abortStep?] at h
  cases haux : abortStepAux e with
  | none => simp [haux] at h
  | some r =>
      cases r with
      | inl e₁ =>
          simp [haux] at h; subst h
          obtain ⟨E, r₁, r₂, he1, he2, hrs⟩ := abortStepAux_sound haux
          rw [he1, he2]
          exact .head E hrs
      | inr v =>
          simp [haux] at h; subst h
          obtain ⟨E, he1, hvv⟩ := abortStepAux_sound haux
          rw [he1]
          exact .abort E hvv

/-- Fuel-bounded executable evaluator for `L_abort`. -/
def abortEvalFuel : Nat → AbortExpr → Option AbortExpr
  | 0, e => if isAbortVal e then some e else none
  | fuel + 1, e =>
      if isAbortVal e then some e
      else match abortStep? e with
        | some e' => abortEvalFuel fuel e'
        | none => none

/-- Soundness of `abortEvalFuel`. -/
theorem abortEvalFuel_sound {fuel : Nat} {e v : AbortExpr}
    (h : abortEvalFuel fuel e = some v) : AbortStepStar e v ∧ IsAbortVal v := by
  induction fuel generalizing e with
  | zero =>
      simp only [abortEvalFuel] at h
      split at h
      · rename_i hv
        injection h with heq; subst heq
        exact ⟨.refl e, (isAbortVal_iff e).mp hv⟩
      · simp at h
  | succ k ih =>
      simp only [abortEvalFuel] at h
      split at h
      · rename_i hv
        injection h with heq; subst heq
        exact ⟨.refl e, (isAbortVal_iff e).mp hv⟩
      · cases hs : abortStep? e with
        | none => simp [hs] at h
        | some e' =>
            simp [hs] at h
            obtain ⟨hstar, hv⟩ := ih h
            exact ⟨.step (abortStep?_sound hs) hstar, hv⟩

/-- Corollary: `abortEvalFuel fuel e = some v` certifies `AbortHalts e`. -/
theorem abortHalts_of_evalFuel {fuel : Nat} {e v : AbortExpr}
    (h : abortEvalFuel fuel e = some v) : AbortHalts e :=
  ⟨v, abortEvalFuel_sound h⟩

/-- Embed pure `L_v` expressions into `L_abort`. -/
def embedAbort : LvExpr → AbortExpr
  | .var i => .var i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (embedAbort body)
  | .app e₁ e₂ => .app (embedAbort e₁) (embedAbort e₂)
  | .succ e => .succ (embedAbort e)
  | .eqNat e₁ e₂ => .eqNat (embedAbort e₁) (embedAbort e₂)
  | .ite c t f => .ite (embedAbort c) (embedAbort t) (embedAbort f)

/-- Embed pure `L_v` contexts into `L_abort` contexts. -/
def embedAbortCtx : LvCtx → AbortCtx
  | .hole => .hole
  | .lam C => .lam (embedAbortCtx C)
  | .appL C e₂ => .appL (embedAbortCtx C) (embedAbort e₂)
  | .appR e₁ C => .appR (embedAbort e₁) (embedAbortCtx C)
  | .succ C => .succ (embedAbortCtx C)
  | .eqNatL C e₂ => .eqNatL (embedAbortCtx C) (embedAbort e₂)
  | .eqNatR e₁ C => .eqNatR (embedAbort e₁) (embedAbortCtx C)
  | .iteC C t f => .iteC (embedAbortCtx C) (embedAbort t) (embedAbort f)
  | .iteT c C f => .iteT (embedAbort c) (embedAbortCtx C) (embedAbort f)
  | .iteF c t C => .iteF (embedAbort c) (embedAbort t) (embedAbortCtx C)

/-- `embedAbort` commutes with hole plugging. -/
theorem embedAbort_plug (C : LvCtx) (e : LvExpr) :
    embedAbort (C.plug e) = (embedAbortCtx C).plug (embedAbort e) := by
  induction C with
  | hole => rfl
  | lam _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | appL _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | appR _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | succ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | eqNatL _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | eqNatR _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | iteC _ _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | iteT _ _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]
  | iteF _ _ _ ih => simp [LvCtx.plug, embedAbort, embedAbortCtx, AbortCtx.plug, ih]

/-- `embedAbort` preserves and reflects values. -/
theorem isAbortVal_embedAbort_iff (e : LvExpr) : IsAbortVal (embedAbort e) ↔ IsLvVal e := by
  cases e <;> simp [embedAbort, IsAbortVal, IsLvVal]

/-- `embedAbort` commutes with renaming. -/
theorem embedAbort_ren (r : Nat → Nat) (e : LvExpr) :
    embedAbort (e.ren r) = (embedAbort e).ren r := by
  induction e generalizing r with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih => simp [LvExpr.ren, embedAbort, AbortExpr.ren, ih]
  | app _ _ ih₁ ih₂ => simp [LvExpr.ren, embedAbort, AbortExpr.ren, ih₁, ih₂]
  | succ _ ih => simp [LvExpr.ren, embedAbort, AbortExpr.ren, ih]
  | eqNat _ _ ih₁ ih₂ => simp [LvExpr.ren, embedAbort, AbortExpr.ren, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [LvExpr.ren, embedAbort, AbortExpr.ren, ihc, iht, ihf]

/-- `embedAbort` commutes with lifted substitutions. -/
private theorem embedAbort_upLvSubst (σ : Nat → LvExpr) :
    (fun i => embedAbort (upLvSubst σ i)) = upAbortSubst (fun i => embedAbort (σ i)) := by
  funext n
  cases n with
  | zero => rfl
  | succ k => simp only [upLvSubst, upAbortSubst, LvExpr.shift, embedAbort_ren]

/-- `embedAbort` commutes with parallel substitution. -/
theorem embedAbort_subst (σ : Nat → LvExpr) (e : LvExpr) :
    embedAbort (e.subst σ) = (embedAbort e).subst (fun i => embedAbort (σ i)) := by
  induction e generalizing σ with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih => simp [LvExpr.subst, embedAbort, AbortExpr.subst, ih, embedAbort_upLvSubst]
  | app _ _ ih₁ ih₂ => simp [LvExpr.subst, embedAbort, AbortExpr.subst, ih₁, ih₂]
  | succ _ ih => simp [LvExpr.subst, embedAbort, AbortExpr.subst, ih]
  | eqNat _ _ ih₁ ih₂ => simp [LvExpr.subst, embedAbort, AbortExpr.subst, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [LvExpr.subst, embedAbort, AbortExpr.subst, ihc, iht, ihf]

/-- `embedAbort` commutes with `subst0`. -/
theorem embedAbort_subst0 (e v : LvExpr) :
    embedAbort (e.subst0 v) = (embedAbort e).subst0 (embedAbort v) := by
  simp only [LvExpr.subst0, AbortExpr.subst0, embedAbort_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- Helper: every `LvStep` embeds into `AbortStep` via an `AbortECtx` head step. -/
theorem lvStep_embedAbort_decomp {e e' : LvExpr} (hs : LvStep e e') :
    ∃ (E : AbortECtx) (r r' : AbortExpr),
      embedAbort e = E.plug r ∧ embedAbort e' = E.plug r' ∧ AbortHeadStep r r' := by
  induction hs with
  | @appL _ _ e₂ _ ih =>
      obtain ⟨E, r, r', h1, h2, hrs⟩ := ih
      exact ⟨.appL E (embedAbort e₂), r, r',
        by dsimp [embedAbort, AbortECtx.plug]; rw [h1],
        by dsimp [embedAbort, AbortECtx.plug]; rw [h2], hrs⟩
  | @appR v₁ _ _ hv _ ih =>
      obtain ⟨E, r, r', h1, h2, hrs⟩ := ih
      exact ⟨.appR (embedAbort v₁) ((isAbortVal_embedAbort_iff v₁).mpr hv) E, r, r',
        by dsimp [embedAbort, AbortECtx.plug]; rw [h1],
        by dsimp [embedAbort, AbortECtx.plug]; rw [h2], hrs⟩
  | beta hv =>
      exact ⟨.hole, _, _, rfl, embedAbort_subst0 _ _, .beta ((isAbortVal_embedAbort_iff _).mpr hv)⟩
  | succArg _ ih =>
      obtain ⟨E, r, r', h1, h2, hrs⟩ := ih
      exact ⟨.succ E, r, r',
        by dsimp [embedAbort, AbortECtx.plug]; rw [h1],
        by dsimp [embedAbort, AbortECtx.plug]; rw [h2], hrs⟩
  | succNat => exact ⟨.hole, _, _, rfl, rfl, .succNat⟩
  | @eqNatL _ _ e₂ _ ih =>
      obtain ⟨E, r, r', h1, h2, hrs⟩ := ih
      exact ⟨.eqNatL E (embedAbort e₂), r, r',
        by dsimp [embedAbort, AbortECtx.plug]; rw [h1],
        by dsimp [embedAbort, AbortECtx.plug]; rw [h2], hrs⟩
  | @eqNatR v₁ _ _ hv _ ih =>
      obtain ⟨E, r, r', h1, h2, hrs⟩ := ih
      exact ⟨.eqNatR (embedAbort v₁) ((isAbortVal_embedAbort_iff v₁).mpr hv) E, r, r',
        by dsimp [embedAbort, AbortECtx.plug]; rw [h1],
        by dsimp [embedAbort, AbortECtx.plug]; rw [h2], hrs⟩
  | eqNatVal => exact ⟨.hole, _, _, rfl, rfl, .eqNatVal⟩
  | @iteCond _ _ t f _ ih =>
      obtain ⟨E, r, r', h1, h2, hrs⟩ := ih
      exact ⟨.iteC E (embedAbort t) (embedAbort f), r, r',
        by dsimp [embedAbort, AbortECtx.plug]; rw [h1],
        by dsimp [embedAbort, AbortECtx.plug]; rw [h2], hrs⟩
  | iteTrue => exact ⟨.hole, _, _, rfl, rfl, .iteTrue⟩
  | iteFalse => exact ⟨.hole, _, _, rfl, rfl, .iteFalse⟩

/-- Forward step preservation from `L_v` into `L_abort`. -/
theorem lvStep_embedAbort {e e' : LvExpr} (hs : LvStep e e') :
    AbortStep (embedAbort e) (embedAbort e') := by
  obtain ⟨E, r, r', h1, h2, hrs⟩ := lvStep_embedAbort_decomp hs
  rw [h1, h2]
  exact .head E hrs

/-- No pure `L_v` expression can contain an `.abort` inside an evaluation context. -/
private theorem embedAbort_ne_abort_plug (E : AbortECtx) (e : LvExpr) (v : AbortExpr) :
    embedAbort e ≠ E.plug (.abort v) := by
  induction E generalizing e with
  | hole =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
  | appL E e₂ ih =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
      intro h1 _
      exact ih _ h1
  | appR v₁ _ E ih =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
      intro _ h2
      exact ih _ h2
  | succ E ih =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
      intro h1
      exact ih _ h1
  | eqNatL E e₂ ih =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
      intro h1 _
      exact ih _ h1
  | eqNatR v₁ _ E ih =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
      intro _ h2
      exact ih _ h2
  | iteC E t f ih =>
      cases e <;> simp [embedAbort, AbortECtx.plug]
      intro h1 _ _
      exact ih _ h1
  | abort E _ =>
      cases e <;> simp [embedAbort, AbortECtx.plug]

/-- Inversion of `embedAbort` on a local head redex. -/
private theorem lvStep_of_embedAbort_head {e : LvExpr} {r' : AbortExpr}
    (hs : AbortHeadStep (embedAbort e) r') :
    ∃ e' : LvExpr, LvStep e e' ∧ r' = embedAbort e' := by
  cases e with
  | var _ | unit | bool _ | nat _ | lam _ => cases hs
  | app a b =>
      cases a with
      | lam body =>
          cases hs with
          | beta hvb =>
              exact ⟨body.subst0 b, .beta ((isAbortVal_embedAbort_iff b).mp hvb),
                (embedAbort_subst0 body b).symm⟩
      | var _ | unit | bool _ | nat _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ => cases hs
  | succ a =>
      cases a with
      | nat n =>
          cases hs with
          | succNat => exact ⟨.nat (n + 1), .succNat, rfl⟩
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ => cases hs
  | eqNat a b =>
      cases a with
      | nat n =>
          cases b with
          | nat m =>
              cases hs with
              | eqNatVal => exact ⟨.bool (n == m), .eqNatVal, rfl⟩
          | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ => cases hs
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ => cases hs
  | ite c t f =>
      cases c with
      | bool b =>
          cases b
          · cases hs with
            | iteFalse => exact ⟨f, .iteFalse, rfl⟩
          · cases hs with
            | iteTrue => exact ⟨t, .iteTrue, rfl⟩
      | var _ | unit | nat _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ => cases hs

/-- Backward step reflection: every `L_abort` step from a pure `embedAbort e` comes from an
`L_v` step of `e`. -/
theorem abortStep_of_embedAbort {e : LvExpr} {u : AbortExpr}
    (hs : AbortStep (embedAbort e) u) :
    ∃ e' : LvExpr, LvStep e e' ∧ u = embedAbort e' := by
  generalize he : embedAbort e = ae at hs
  cases hs with
  | abort E hv =>
      exact False.elim (embedAbort_ne_abort_plug E e _ he)
  | head E hr =>
      induction E generalizing e with
      | hole =>
          simp only [AbortECtx.plug] at he
          subst he
          exact lvStep_of_embedAbort_head hr
      | appL E e₂ ih =>
          cases e with
          | app a b =>
              simp only [embedAbort, AbortECtx.plug] at he
              injection he with h1 h2
              subst h2
              obtain ⟨a', hsa', ha'⟩ := ih h1
              exact ⟨.app a' b, .appL hsa', by simp [embedAbort, AbortECtx.plug, ha']⟩
          | _ => simp [embedAbort, AbortECtx.plug] at he
      | appR v₁ hv₁ E ih =>
          cases e with
          | app a b =>
              simp only [embedAbort, AbortECtx.plug] at he
              injection he with h1 h2
              subst h1
              obtain ⟨b', hsb', hb'⟩ := ih h2
              exact ⟨.app a b', .appR ((isAbortVal_embedAbort_iff a).mp hv₁) hsb',
                by simp [embedAbort, AbortECtx.plug, hb']⟩
          | _ => simp [embedAbort, AbortECtx.plug] at he
      | succ E ih =>
          cases e with
          | succ a =>
              simp only [embedAbort, AbortECtx.plug] at he
              injection he with h1
              obtain ⟨a', hsa', ha'⟩ := ih h1
              exact ⟨.succ a', .succArg hsa', by simp [embedAbort, AbortECtx.plug, ha']⟩
          | _ => simp [embedAbort, AbortECtx.plug] at he
      | eqNatL E e₂ ih =>
          cases e with
          | eqNat a b =>
              simp only [embedAbort, AbortECtx.plug] at he
              injection he with h1 h2
              subst h2
              obtain ⟨a', hsa', ha'⟩ := ih h1
              exact ⟨.eqNat a' b, .eqNatL hsa', by simp [embedAbort, AbortECtx.plug, ha']⟩
          | _ => simp [embedAbort, AbortECtx.plug] at he
      | eqNatR v₁ hv₁ E ih =>
          cases e with
          | eqNat a b =>
              simp only [embedAbort, AbortECtx.plug] at he
              injection he with h1 h2
              subst h1
              obtain ⟨b', hsb', hb'⟩ := ih h2
              exact ⟨.eqNat a b', .eqNatR ((isAbortVal_embedAbort_iff a).mp hv₁) hsb',
                by simp [embedAbort, AbortECtx.plug, hb']⟩
          | _ => simp [embedAbort, AbortECtx.plug] at he
      | iteC E t f ih =>
          cases e with
          | ite c t₀ f₀ =>
              simp only [embedAbort, AbortECtx.plug] at he
              injection he with h1 h2 h3
              subst h2; subst h3
              obtain ⟨c', hsc', hc'⟩ := ih h1
              exact ⟨.ite c' t₀ f₀, .iteCond hsc', by simp [embedAbort, AbortECtx.plug, hc']⟩
          | _ => simp [embedAbort, AbortECtx.plug] at he
      | abort E _ =>
          cases e <;> simp [embedAbort, AbortECtx.plug] at he

/-- **Exact Conservative Embedding (`evalLv_iff_evalLabort_on_pure`):**
Pure `L_v` programs halt in `L_v` iff their embeddings halt in `L_abort`. -/
theorem evalLv_iff_evalLabort_on_pure (e : LvExpr) :
    LvHalts e ↔ AbortHalts (embedAbort e) := by
  constructor
  · rintro ⟨v, hstar, hv⟩
    refine ⟨embedAbort v, ?_, (isAbortVal_embedAbort_iff v).mpr hv⟩
    induction hstar with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (lvStep_embedAbort hs) (ih hv)
  · rintro ⟨w, hstar, hw⟩
    obtain ⟨k, hk⟩ := abortStepStar_iff_exists_stepsN.mp hstar
    have hlift : ∀ n : Nat, ∀ a : LvExpr, AbortStepsN n (embedAbort a) w → LvHalts a := by
      intro n
      induction n with
      | zero =>
          intro a h0
          cases h0
          exact ⟨a, .refl a, (isAbortVal_embedAbort_iff a).mp hw⟩
      | succ m ih =>
          intro a hm
          cases hm with
          | succ hs hrest =>
              obtain ⟨a', hsa', rfl⟩ := abortStep_of_embedAbort hs
              obtain ⟨v, hvs, hv⟩ := ih a' hrest
              exact ⟨v, .step hsa' hvs, hv⟩
    exact hlift k e hk

/-- Language extension witness `L_v ⊆ L_abort`. -/
def abortExt : LangExt LvLang AbortLang where
  embed := embedAbort
  embedCtx := embedAbortCtx
  embed_plug := embedAbort_plug
  embed_halts_iff := evalLv_iff_evalLabort_on_pure

/-! ## Section 3: Extended Language `L_state` (`L_v + cell`) -/

/-- Expressions of `L_state`, extending pure `L_v` with a single global mutable natural-number
cell (`get` reads the cell; `set e` evaluates `e` to a natural number and updates the cell). -/
inductive StateExpr : Type where
  -- De Bruijn variable index.
  | var : Nat → StateExpr
  -- Unit value `()`.
  | unit : StateExpr
  -- Boolean literal.
  | bool : Bool → StateExpr
  -- Natural-number literal.
  | nat : Nat → StateExpr
  -- `λ`-abstraction.
  | lam : StateExpr → StateExpr
  -- Application.
  | app : StateExpr → StateExpr → StateExpr
  -- Natural successor.
  | succ : StateExpr → StateExpr
  -- Natural equality test.
  | eqNat : StateExpr → StateExpr → StateExpr
  -- Conditional expression.
  | ite : StateExpr → StateExpr → StateExpr → StateExpr
  -- Read the global mutable natural cell (`get ↦ nat s`).
  | get : StateExpr
  -- Write the global mutable natural cell (`set (nat n) ↦ ()` updating store to `n`).
  | set : StateExpr → StateExpr
  deriving DecidableEq, Repr

/-- Value predicate for `L_state`. -/
def IsStateVal : StateExpr → Prop
  | .unit => True
  | .bool _ => True
  | .nat _ => True
  | .lam _ => True
  | _ => False

/-- Decidable Boolean value check for `L_state`. -/
def isStateVal : StateExpr → Bool
  | .unit => true
  | .bool _ => true
  | .nat _ => true
  | .lam _ => true
  | _ => false

/-- Equivalence between `isStateVal e = true` and `IsStateVal e`. -/
theorem isStateVal_iff (e : StateExpr) : isStateVal e = true ↔ IsStateVal e := by
  cases e <;> simp [isStateVal, IsStateVal]

/-- Parallel variable renaming on `L_state` expressions. -/
def StateExpr.ren (r : Nat → Nat) : StateExpr → StateExpr
  | .var i => .var (r i)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.ren (upRen r))
  | .app e₁ e₂ => .app (e₁.ren r) (e₂.ren r)
  | .succ e => .succ (e.ren r)
  | .eqNat e₁ e₂ => .eqNat (e₁.ren r) (e₂.ren r)
  | .ite c t f => .ite (c.ren r) (t.ren r) (f.ren r)
  | .get => .get
  | .set e => .set (e.ren r)

/-- Lift a parallel `L_state` substitution under one binder. -/
def upStateSubst (σ : Nat → StateExpr) : Nat → StateExpr
  | 0 => .var 0
  | n + 1 => (σ n).ren (fun i => i + 1)

/-- Parallel substitution on `L_state` expressions. -/
def StateExpr.subst (σ : Nat → StateExpr) : StateExpr → StateExpr
  | .var i => σ i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.subst (upStateSubst σ))
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .succ e => .succ (e.subst σ)
  | .eqNat e₁ e₂ => .eqNat (e₁.subst σ) (e₂.subst σ)
  | .ite c t f => .ite (c.subst σ) (t.subst σ) (f.subst σ)
  | .get => .get
  | .set e => .set (e.subst σ)

/-- Single-variable substitution environment for `L_state`. -/
def stateSubst0Env (v : StateExpr) : Nat → StateExpr
  | 0 => v
  | n + 1 => .var n

/-- Substitute `v` for de Bruijn index `0` in `e`. -/
def StateExpr.subst0 (e : StateExpr) (v : StateExpr) : StateExpr :=
  e.subst (stateSubst0Env v)

/-- Single-hole syntactic contexts for `L_state`. -/
inductive StateCtx : Type where
  -- Empty hole context.
  | hole : StateCtx
  -- Under `λ`.
  | lam : StateCtx → StateCtx
  -- Left of application.
  | appL : StateCtx → StateExpr → StateCtx
  -- Right of application.
  | appR : StateExpr → StateCtx → StateCtx
  -- Inside `succ`.
  | succ : StateCtx → StateCtx
  -- Left of `eqNat`.
  | eqNatL : StateCtx → StateExpr → StateCtx
  -- Right of `eqNat`.
  | eqNatR : StateExpr → StateCtx → StateCtx
  -- Guard of `ite`.
  | iteC : StateCtx → StateExpr → StateExpr → StateCtx
  -- Then-branch of `ite`.
  | iteT : StateExpr → StateCtx → StateExpr → StateCtx
  -- Else-branch of `ite`.
  | iteF : StateExpr → StateExpr → StateCtx → StateCtx
  -- Inside `set`.
  | set : StateCtx → StateCtx

/-- Plug a `StateExpr` into a single-hole `StateCtx`. -/
def StateCtx.plug : StateCtx → StateExpr → StateExpr
  | .hole, e => e
  | .lam C, e => .lam (C.plug e)
  | .appL C e₂, e => .app (C.plug e) e₂
  | .appR e₁ C, e => .app e₁ (C.plug e)
  | .succ C, e => .succ (C.plug e)
  | .eqNatL C e₂, e => .eqNat (C.plug e) e₂
  | .eqNatR e₁ C, e => .eqNat e₁ (C.plug e)
  | .iteC C t f, e => .ite (C.plug e) t f
  | .iteT c C f, e => .ite c (C.plug e) f
  | .iteF c t C, e => .ite c t (C.plug e)
  | .set C, e => .set (C.plug e)

/-- Compose two single-hole `L_state` contexts. -/
def StateCtx.comp : StateCtx → StateCtx → StateCtx
  | .hole, C₂ => C₂
  | .lam C₁, C₂ => .lam (C₁.comp C₂)
  | .appL C₁ e₂, C₂ => .appL (C₁.comp C₂) e₂
  | .appR e₁ C₁, C₂ => .appR e₁ (C₁.comp C₂)
  | .succ C₁, C₂ => .succ (C₁.comp C₂)
  | .eqNatL C₁ e₂, C₂ => .eqNatL (C₁.comp C₂) e₂
  | .eqNatR e₁ C₁, C₂ => .eqNatR e₁ (C₁.comp C₂)
  | .iteC C₁ t f, C₂ => .iteC (C₁.comp C₂) t f
  | .iteT c C₁ f, C₂ => .iteT c (C₁.comp C₂) f
  | .iteF c t C₁, C₂ => .iteF c t (C₁.comp C₂)
  | .set C₁, C₂ => .set (C₁.comp C₂)

/-- Plugging into a composed `L_state` context equals nested plugging. -/
theorem StateCtx.plug_comp (C₁ C₂ : StateCtx) (e : StateExpr) :
    (C₁.comp C₂).plug e = C₁.plug (C₂.plug e) := by
  induction C₁ with
  | hole => rfl
  | lam _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | appL _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | appR _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | succ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | eqNatL _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | eqNatR _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | iteC _ _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | iteT _ _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | iteF _ _ _ ih => simp [StateCtx.comp, StateCtx.plug, ih]
  | set _ ih => simp [StateCtx.comp, StateCtx.plug, ih]

/-- Left-to-right call-by-value small-step operational semantics for `L_state` threading a single
global natural-number cell `s : Nat`. -/
inductive StateStep : StateExpr → Nat → StateExpr → Nat → Prop where
  -- Reduce left of application.
  | appL {e₁ e₁' e₂ : StateExpr} {s s' : Nat} :
      StateStep e₁ s e₁' s' → StateStep (.app e₁ e₂) s (.app e₁' e₂) s'
  -- Reduce right of application.
  | appR {v₁ e₂ e₂' : StateExpr} {s s' : Nat} :
      IsStateVal v₁ → StateStep e₂ s e₂' s' → StateStep (.app v₁ e₂) s (.app v₁ e₂') s'
  -- Call-by-value `β_v`-reduction.
  | beta {body v : StateExpr} {s : Nat} :
      IsStateVal v → StateStep (.app (.lam body) v) s (body.subst0 v) s
  -- Reduce inside `succ`.
  | succArg {e e' : StateExpr} {s s' : Nat} :
      StateStep e s e' s' → StateStep (.succ e) s (.succ e') s'
  -- Evaluate `succ (nat n)`.
  | succNat {n s : Nat} : StateStep (.succ (.nat n)) s (.nat (n + 1)) s
  -- Reduce left of `eqNat`.
  | eqNatL {e₁ e₁' e₂ : StateExpr} {s s' : Nat} :
      StateStep e₁ s e₁' s' → StateStep (.eqNat e₁ e₂) s (.eqNat e₁' e₂) s'
  -- Reduce right of `eqNat`.
  | eqNatR {v₁ e₂ e₂' : StateExpr} {s s' : Nat} :
      IsStateVal v₁ → StateStep e₂ s e₂' s' → StateStep (.eqNat v₁ e₂) s (.eqNat v₁ e₂') s'
  -- Evaluate `eqNat (nat n) (nat m)`.
  | eqNatVal {n m s : Nat} : StateStep (.eqNat (.nat n) (.nat m)) s (.bool (n == m)) s
  -- Reduce guard of `ite`.
  | iteCond {c c' t f : StateExpr} {s s' : Nat} :
      StateStep c s c' s' → StateStep (.ite c t f) s (.ite c' t f) s'
  -- Branch on `true`.
  | iteTrue {t f : StateExpr} {s : Nat} : StateStep (.ite (.bool true) t f) s t s
  -- Branch on `false`.
  | iteFalse {t f : StateExpr} {s : Nat} : StateStep (.ite (.bool false) t f) s f s
  -- Read global cell: `(get, s) ↦ (nat s, s)`.
  | getCell {s : Nat} : StateStep .get s (.nat s) s
  -- Reduce argument of `set`.
  | setArg {e e' : StateExpr} {s s' : Nat} :
      StateStep e s e' s' → StateStep (.set e) s (.set e') s'
  -- Write global cell: `(set (nat n), s) ↦ ((), n)`.
  | setNat {n s : Nat} : StateStep (.set (.nat n)) s .unit n

/-- Values in `L_state` cannot step. -/
theorem stateVal_no_step {v e' : StateExpr} {s s' : Nat}
    (hv : IsStateVal v) (hs : StateStep v s e' s') : False := by
  cases hs <;> simp [IsStateVal] at hv

/-- **Determinism of `L_state` (`stateStep_det`):** every `(e, s)` configuration has at most
one successor `(e', s')`. -/
theorem stateStep_det {e e₁ e₂ : StateExpr} {s s₁ s₂ : Nat}
    (h₁ : StateStep e s e₁ s₁) (h₂ : StateStep e s e₂ s₂) : e₁ = e₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing e₂ s₂ with
  | appL hs ih =>
      cases h₂ with
      | appL hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | appR hv _ => exact False.elim (stateVal_no_step hv hs)
      | beta _ => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
  | appR hv hs ih =>
      cases h₂ with
      | appL hs' => exact False.elim (stateVal_no_step hv hs')
      | appR _ hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | beta hv₂ => exact False.elim (stateVal_no_step hv₂ hs)
  | beta hv =>
      cases h₂ with
      | appL hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | appR _ hs' => exact False.elim (stateVal_no_step hv hs')
      | beta _ => exact ⟨rfl, rfl⟩
  | succArg hs ih =>
      cases h₂ with
      | succArg hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | succNat => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
  | succNat =>
      cases h₂ with
      | succArg hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | succNat => exact ⟨rfl, rfl⟩
  | eqNatL hs ih =>
      cases h₂ with
      | eqNatL hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | eqNatR hv _ => exact False.elim (stateVal_no_step hv hs)
      | eqNatVal => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
  | eqNatR hv hs ih =>
      cases h₂ with
      | eqNatL hs' => exact False.elim (stateVal_no_step hv hs')
      | eqNatR _ hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | eqNatVal => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
  | eqNatVal =>
      cases h₂ with
      | eqNatL hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | eqNatR _ hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | eqNatVal => exact ⟨rfl, rfl⟩
  | iteCond hs ih =>
      cases h₂ with
      | iteCond hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | iteTrue => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
      | iteFalse => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
  | iteTrue =>
      cases h₂ with
      | iteCond hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | iteTrue => exact ⟨rfl, rfl⟩
  | iteFalse =>
      cases h₂ with
      | iteCond hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | iteFalse => exact ⟨rfl, rfl⟩
  | getCell =>
      cases h₂ with
      | getCell => exact ⟨rfl, rfl⟩
  | setArg hs ih =>
      cases h₂ with
      | setArg hs' =>
          obtain ⟨rfl, rfl⟩ := ih hs'
          exact ⟨rfl, rfl⟩
      | setNat => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs)
  | setNat =>
      cases h₂ with
      | setArg hs' => exact False.elim (stateVal_no_step (by simp [IsStateVal]) hs')
      | setNat => exact ⟨rfl, rfl⟩

/-- Reflexive-transitive closure of `StateStep`. -/
inductive StateStepStar : StateExpr → Nat → StateExpr → Nat → Prop where
  -- Zero steps.
  | refl (e : StateExpr) (s : Nat) : StateStepStar e s e s
  -- One step followed by zero or more steps.
  | step {e₁ e₂ e₃ : StateExpr} {s₁ s₂ s₃ : Nat} :
      StateStep e₁ s₁ e₂ s₂ → StateStepStar e₂ s₂ e₃ s₃ → StateStepStar e₁ s₁ e₃ s₃

/-- Exact `k`-step reduction relation for `L_state`. -/
inductive StateStepsN : Nat → StateExpr → Nat → StateExpr → Nat → Prop where
  -- Zero steps.
  | zero (e : StateExpr) (s : Nat) : StateStepsN 0 e s e s
  -- One step followed by `k` steps.
  | succ {k : Nat} {e₁ e₂ e₃ : StateExpr} {s₁ s₂ s₃ : Nat} :
      StateStep e₁ s₁ e₂ s₂ → StateStepsN k e₂ s₂ e₃ s₃ → StateStepsN (k + 1) e₁ s₁ e₃ s₃

/-- Transitivity of `StateStepStar`. -/
theorem StateStepStar.trans {e₁ e₂ e₃ : StateExpr} {s₁ s₂ s₃ : Nat}
    (h₁ : StateStepStar e₁ s₁ e₂ s₂) (h₂ : StateStepStar e₂ s₂ e₃ s₃) :
    StateStepStar e₁ s₁ e₃ s₃ := by
  induction h₁ with
  | refl _ _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Equivalence between `StateStepStar` and existential `StateStepsN`. -/
theorem stateStepStar_iff_exists_stepsN {e₁ e₂ : StateExpr} {s₁ s₂ : Nat} :
    StateStepStar e₁ s₁ e₂ s₂ ↔ ∃ k : Nat, StateStepsN k e₁ s₁ e₂ s₂ := by
  constructor
  · intro h
    induction h with
    | refl e s => exact ⟨0, .zero e s⟩
    | step hs _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, .succ hs hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero e s => exact .refl e s
    | succ hs _ ih => exact .step hs ih

/-- Multi-step evaluation to a value in `L_state` is deterministic (both value and final store). -/
theorem stateStepStar_val_det {e v₁ v₂ : StateExpr} {s s₁ s₂ : Nat}
    (h₁ : StateStepStar e s v₁ s₁) (hv₁ : IsStateVal v₁)
    (h₂ : StateStepStar e s v₂ s₂) (hv₂ : IsStateVal v₂) : v₁ = v₂ ∧ s₁ = s₂ := by
  induction h₁ with
  | refl e s =>
      cases h₂ with
      | refl _ _ => exact ⟨rfl, rfl⟩
      | step hs _ => exact False.elim (stateVal_no_step hv₁ hs)
  | step hs _ ih =>
      cases h₂ with
      | refl _ _ => exact False.elim (stateVal_no_step hv₂ hs)
      | step hs' h₂' =>
          obtain ⟨rfl, rfl⟩ := stateStep_det hs hs'
          exact ih hv₁ h₂'

/-- Termination predicate for `L_state` starting from initial cell value `0`. -/
def StateHalts (e : StateExpr) : Prop :=
  ∃ (v : StateExpr) (s : Nat), StateStepStar e 0 v s ∧ IsStateVal v

/-- Configuration halting predicate for `L_state` from an arbitrary store `s`. -/
def StateHaltsFrom (e : StateExpr) (s : Nat) : Prop :=
  ∃ (v : StateExpr) (s' : Nat), StateStepStar e s v s' ∧ IsStateVal v

/-- `StateStep` preserves and reflects `StateHaltsFrom`. -/
theorem stateHaltsFrom_of_step {e₁ e₂ : StateExpr} {s₁ s₂ : Nat}
    (hs : StateStep e₁ s₁ e₂ s₂) : StateHaltsFrom e₁ s₁ ↔ StateHaltsFrom e₂ s₂ := by
  constructor
  · rintro ⟨v, sf, hstar, hv⟩
    cases hstar with
    | refl _ _ => exact False.elim (stateVal_no_step hv hs)
    | step hs' hrest =>
        obtain ⟨rfl, rfl⟩ := stateStep_det hs hs'
        exact ⟨v, sf, hrest, hv⟩
  · rintro ⟨v, sf, hstar, hv⟩
    exact ⟨v, sf, .step hs hstar, hv⟩

/-- `StateStepStar` preserves and reflects `StateHaltsFrom`. -/
theorem stateHaltsFrom_of_stepStar {e₁ e₂ : StateExpr} {s₁ s₂ : Nat}
    (h : StateStepStar e₁ s₁ e₂ s₂) : StateHaltsFrom e₁ s₁ ↔ StateHaltsFrom e₂ s₂ := by
  induction h with
  | refl _ _ => exact Iff.rfl
  | step hs _ ih => exact (stateHaltsFrom_of_step hs).trans ih

/-- `L_state` packaged as a Felleisen `ProgLang`. -/
def StateLang : ProgLang where
  Phrase := StateExpr
  Ctx := StateCtx
  plug := StateCtx.plug
  idCtx := .hole
  compCtx := StateCtx.comp
  plug_id _ := rfl
  plug_comp := StateCtx.plug_comp
  Halts := StateHalts

/-- Executable one-step evaluator for `L_state`. -/
def stateStep? : StateExpr → Nat → Option (StateExpr × Nat)
  | .app (.lam body) v, s =>
      if isStateVal v then some (body.subst0 v, s)
      else (stateStep? v s).map (fun p => (.app (.lam body) p.1, p.2))
  | .app e₁ e₂, s =>
      if isStateVal e₁ then (stateStep? e₂ s).map (fun p => (.app e₁ p.1, p.2))
      else (stateStep? e₁ s).map (fun p => (.app p.1 e₂, p.2))
  | .succ (.nat n), s => some (.nat (n + 1), s)
  | .succ e, s => (stateStep? e s).map (fun p => (.succ p.1, p.2))
  | .eqNat (.nat n) (.nat m), s => some (.bool (n == m), s)
  | .eqNat e₁ e₂, s =>
      if isStateVal e₁ then (stateStep? e₂ s).map (fun p => (.eqNat e₁ p.1, p.2))
      else (stateStep? e₁ s).map (fun p => (.eqNat p.1 e₂, p.2))
  | .ite (.bool true) t _, s => some (t, s)
  | .ite (.bool false) _ f, s => some (f, s)
  | .ite c t f, s => (stateStep? c s).map (fun p => (.ite p.1 t f, p.2))
  | .get, s => some (.nat s, s)
  | .set (.nat n), _ => some (.unit, n)
  | .set e, s => (stateStep? e s).map (fun p => (.set p.1, p.2))
  | _, _ => none

/-- Soundness of `stateStep?`. -/
theorem stateStep?_sound {e e' : StateExpr} {s s' : Nat}
    (h : stateStep? e s = some (e', s')) : StateStep e s e' s' := by
  induction e generalizing e' s s' with
  | var _ | unit | bool _ | nat _ | lam _ => simp [stateStep?] at h
  | get =>
      simp only [stateStep?] at h
      injection h with hp
      cases hp
      exact .getCell
  | set a iha =>
      cases a with
      | nat n =>
          simp only [stateStep?] at h
          injection h with hp
          cases hp
          exact .setNat
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
          simp only [stateStep?] at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨a', sa'⟩, ha', hpair⟩ := h
          cases hpair
          exact .setArg (iha ha')
  | app a b iha ihb =>
      cases a with
      | lam body =>
          simp only [stateStep?] at h
          split at h
          · rename_i hvb
            injection h with hp; cases hp
            exact .beta ((isStateVal_iff b).mp hvb)
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨⟨b', sb'⟩, hb', hpair⟩ := h
            cases hpair
            exact .appR (by simp [IsStateVal]) (ihb hb')
      | var _ | unit | bool _ | nat _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
          simp only [stateStep?] at h
          split at h
          · rename_i hva
            rw [Option.map_eq_some_iff] at h
            obtain ⟨⟨b', sb'⟩, hb', hpair⟩ := h
            cases hpair
            exact .appR ((isStateVal_iff _).mp hva) (ihb hb')
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨⟨a', sa'⟩, ha', hpair⟩ := h
            cases hpair
            exact .appL (iha ha')
  | succ a iha =>
      cases a with
      | nat n =>
          simp only [stateStep?] at h
          injection h with hp; cases hp
          exact .succNat
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
          simp only [stateStep?] at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨a', sa'⟩, ha', hpair⟩ := h
          cases hpair
          exact .succArg (iha ha')
  | eqNat a b iha ihb =>
      cases a with
      | nat n =>
          cases b with
          | nat m =>
              simp only [stateStep?] at h
              injection h with hp; cases hp
              exact .eqNatVal
          | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
              simp only [stateStep?, isStateVal, ↓reduceIte] at h
              rw [Option.map_eq_some_iff] at h
              obtain ⟨⟨b', sb'⟩, hb', hpair⟩ := h
              cases hpair
              exact .eqNatR (by simp [IsStateVal]) (ihb hb')
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
          simp only [stateStep?] at h
          split at h
          · rename_i hva
            rw [Option.map_eq_some_iff] at h
            obtain ⟨⟨b', sb'⟩, hb', hpair⟩ := h
            cases hpair
            exact .eqNatR ((isStateVal_iff _).mp hva) (ihb hb')
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨⟨a', sa'⟩, ha', hpair⟩ := h
            cases hpair
            exact .eqNatL (iha ha')
  | ite c t f ihc _ _ =>
      cases c with
      | bool b =>
          cases b
          · simp only [stateStep?] at h
            injection h with hp; cases hp
            exact .iteFalse
          · simp only [stateStep?] at h
            injection h with hp; cases hp
            exact .iteTrue
      | var _ | unit | nat _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
          simp only [stateStep?] at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨c', sc'⟩, hc', hpair⟩ := h
          cases hpair
          exact .iteCond (ihc hc')

/-- Fuel-bounded executable evaluator for `L_state`. -/
def stateEvalFuel : Nat → StateExpr → Nat → Option (StateExpr × Nat)
  | 0, e, s => if isStateVal e then some (e, s) else none
  | fuel + 1, e, s =>
      if isStateVal e then some (e, s)
      else match stateStep? e s with
        | some (e', s') => stateEvalFuel fuel e' s'
        | none => none

/-- Soundness of `stateEvalFuel`. -/
theorem stateEvalFuel_sound {fuel : Nat} {e v : StateExpr} {s s' : Nat}
    (h : stateEvalFuel fuel e s = some (v, s')) : StateStepStar e s v s' ∧ IsStateVal v := by
  induction fuel generalizing e s with
  | zero =>
      simp only [stateEvalFuel] at h
      split at h
      · rename_i hv
        injection h with hp; cases hp
        exact ⟨.refl v s', (isStateVal_iff v).mp hv⟩
      · simp at h
  | succ k ih =>
      simp only [stateEvalFuel] at h
      split at h
      · rename_i hv
        injection h with hp; cases hp
        exact ⟨.refl v s', (isStateVal_iff v).mp hv⟩
      · cases hs : stateStep? e s with
        | none => simp [hs] at h
        | some p =>
            simp [hs] at h
            obtain ⟨hstar, hv⟩ := ih h
            exact ⟨.step (stateStep?_sound hs) hstar, hv⟩

/-- Corollary: `stateEvalFuel fuel e 0 = some (v, s')` certifies `StateHalts e`. -/
theorem stateHalts_of_evalFuel {fuel : Nat} {e v : StateExpr} {s' : Nat}
    (h : stateEvalFuel fuel e 0 = some (v, s')) : StateHalts e :=
  ⟨v, s', stateEvalFuel_sound h⟩

/-- Embed pure `L_v` expressions into `L_state`. -/
def embedState : LvExpr → StateExpr
  | .var i => .var i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (embedState body)
  | .app e₁ e₂ => .app (embedState e₁) (embedState e₂)
  | .succ e => .succ (embedState e)
  | .eqNat e₁ e₂ => .eqNat (embedState e₁) (embedState e₂)
  | .ite c t f => .ite (embedState c) (embedState t) (embedState f)

/-- Embed pure `L_v` contexts into `L_state` contexts. -/
def embedStateCtx : LvCtx → StateCtx
  | .hole => .hole
  | .lam C => .lam (embedStateCtx C)
  | .appL C e₂ => .appL (embedStateCtx C) (embedState e₂)
  | .appR e₁ C => .appR (embedState e₁) (embedStateCtx C)
  | .succ C => .succ (embedStateCtx C)
  | .eqNatL C e₂ => .eqNatL (embedStateCtx C) (embedState e₂)
  | .eqNatR e₁ C => .eqNatR (embedState e₁) (embedStateCtx C)
  | .iteC C t f => .iteC (embedStateCtx C) (embedState t) (embedState f)
  | .iteT c C f => .iteT (embedState c) (embedStateCtx C) (embedState f)
  | .iteF c t C => .iteF (embedState c) (embedState t) (embedStateCtx C)

/-- `embedState` commutes with hole plugging. -/
theorem embedState_plug (C : LvCtx) (e : LvExpr) :
    embedState (C.plug e) = (embedStateCtx C).plug (embedState e) := by
  induction C with
  | hole => rfl
  | lam _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | appL _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | appR _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | succ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | eqNatL _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | eqNatR _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | iteC _ _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | iteT _ _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]
  | iteF _ _ _ ih => simp [LvCtx.plug, embedState, embedStateCtx, StateCtx.plug, ih]

/-- `embedState` preserves and reflects values. -/
theorem isStateVal_embedState_iff (e : LvExpr) : IsStateVal (embedState e) ↔ IsLvVal e := by
  cases e <;> simp [embedState, IsStateVal, IsLvVal]

/-- `embedState` commutes with renaming. -/
theorem embedState_ren (r : Nat → Nat) (e : LvExpr) :
    embedState (e.ren r) = (embedState e).ren r := by
  induction e generalizing r with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih => simp [LvExpr.ren, embedState, StateExpr.ren, ih]
  | app _ _ ih₁ ih₂ => simp [LvExpr.ren, embedState, StateExpr.ren, ih₁, ih₂]
  | succ _ ih => simp [LvExpr.ren, embedState, StateExpr.ren, ih]
  | eqNat _ _ ih₁ ih₂ => simp [LvExpr.ren, embedState, StateExpr.ren, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [LvExpr.ren, embedState, StateExpr.ren, ihc, iht, ihf]

/-- `embedState` commutes with lifted substitutions. -/
private theorem embedState_upLvSubst (σ : Nat → LvExpr) :
    (fun i => embedState (upLvSubst σ i)) = upStateSubst (fun i => embedState (σ i)) := by
  funext n
  cases n with
  | zero => rfl
  | succ k => simp only [upLvSubst, upStateSubst, LvExpr.shift, embedState_ren]

/-- `embedState` commutes with parallel substitution. -/
theorem embedState_subst (σ : Nat → LvExpr) (e : LvExpr) :
    embedState (e.subst σ) = (embedState e).subst (fun i => embedState (σ i)) := by
  induction e generalizing σ with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih => simp [LvExpr.subst, embedState, StateExpr.subst, ih, embedState_upLvSubst]
  | app _ _ ih₁ ih₂ => simp [LvExpr.subst, embedState, StateExpr.subst, ih₁, ih₂]
  | succ _ ih => simp [LvExpr.subst, embedState, StateExpr.subst, ih]
  | eqNat _ _ ih₁ ih₂ => simp [LvExpr.subst, embedState, StateExpr.subst, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [LvExpr.subst, embedState, StateExpr.subst, ihc, iht, ihf]

/-- `embedState` commutes with `subst0`. -/
theorem embedState_subst0 (e v : LvExpr) :
    embedState (e.subst0 v) = (embedState e).subst0 (embedState v) := by
  simp only [LvExpr.subst0, StateExpr.subst0, embedState_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- Forward step preservation from `L_v` into `L_state` (preserving any store `s`). -/
theorem lvStep_embedState {e e' : LvExpr} (s : Nat) (hs : LvStep e e') :
    StateStep (embedState e) s (embedState e') s := by
  induction hs with
  | appL _ ih => exact .appL ih
  | appR hv _ ih => exact .appR ((isStateVal_embedState_iff _).mpr hv) ih
  | beta hv =>
      rw [embedState_subst0]
      exact .beta ((isStateVal_embedState_iff _).mpr hv)
  | succArg _ ih => exact .succArg ih
  | succNat => exact .succNat
  | eqNatL _ ih => exact .eqNatL ih
  | eqNatR hv _ ih => exact .eqNatR ((isStateVal_embedState_iff _).mpr hv) ih
  | eqNatVal => exact .eqNatVal
  | iteCond _ ih => exact .iteCond ih
  | iteTrue => exact .iteTrue
  | iteFalse => exact .iteFalse

/-- Inversion helpers for `embedState`. -/
private theorem embedState_eq_lam {e : LvExpr} {body : StateExpr} (h : embedState e = .lam body) :
    ∃ body₀ : LvExpr, e = .lam body₀ ∧ embedState body₀ = body := by
  cases e <;> simp [embedState] at h
  exact ⟨_, rfl, h⟩

private theorem embedState_eq_nat {e : LvExpr} {n : Nat} (h : embedState e = .nat n) :
    e = .nat n := by
  cases e <;> simp [embedState] at h
  exact congrArg LvExpr.nat h

private theorem embedState_eq_bool {e : LvExpr} {b : Bool} (h : embedState e = .bool b) :
    e = .bool b := by
  cases e <;> simp [embedState] at h
  exact congrArg LvExpr.bool h

/-- Backward step reflection: every `L_state` step from `embedState e` leaves the store unchanged
and lifts to an `L_v` step of `e`. -/
theorem stateStep_of_embedState {e : LvExpr} {u : StateExpr} {s s' : Nat}
    (hs : StateStep (embedState e) s u s') :
    ∃ e' : LvExpr, LvStep e e' ∧ u = embedState e' ∧ s' = s := by
  induction e generalizing u s s' with
  | var _ | unit | bool _ | nat _ | lam _ => cases hs
  | app a b iha ihb =>
      simp only [embedState] at hs
      generalize hea : embedState a = ea at hs
      cases hs with
      | appL hs' =>
          subst hea
          obtain ⟨a', hsa', rfl, rfl⟩ := iha hs'
          exact ⟨.app a' b, .appL hsa', rfl, rfl⟩
      | appR hva hs' =>
          subst hea
          obtain ⟨b', hsb', rfl, rfl⟩ := ihb hs'
          exact ⟨.app a b', .appR ((isStateVal_embedState_iff a).mp hva) hsb', rfl, rfl⟩
      | beta hvb =>
          obtain ⟨body₀, rfl, rfl⟩ := embedState_eq_lam hea
          exact ⟨body₀.subst0 b, .beta ((isStateVal_embedState_iff b).mp hvb),
            (embedState_subst0 body₀ b).symm, rfl⟩
  | succ a iha =>
      simp only [embedState] at hs
      generalize hea : embedState a = ea at hs
      cases hs with
      | succArg hs' =>
          subst hea
          obtain ⟨a', hsa', rfl, rfl⟩ := iha hs'
          exact ⟨.succ a', .succArg hsa', rfl, rfl⟩
      | succNat =>
          have ha := embedState_eq_nat hea
          subst ha
          exact ⟨.nat (_ + 1), .succNat, rfl, rfl⟩
  | eqNat a b iha ihb =>
      simp only [embedState] at hs
      generalize hea : embedState a = ea at hs
      generalize heb : embedState b = eb at hs
      cases hs with
      | eqNatL hs' =>
          subst hea; subst heb
          obtain ⟨a', hsa', rfl, rfl⟩ := iha hs'
          exact ⟨.eqNat a' b, .eqNatL hsa', rfl, rfl⟩
      | eqNatR hva hs' =>
          subst hea; subst heb
          obtain ⟨b', hsb', rfl, rfl⟩ := ihb hs'
          exact ⟨.eqNat a b', .eqNatR ((isStateVal_embedState_iff a).mp hva) hsb', rfl, rfl⟩
      | eqNatVal =>
          have ha := embedState_eq_nat hea
          have hb := embedState_eq_nat heb
          subst ha; subst hb
          exact ⟨.bool (_ == _), .eqNatVal, rfl, rfl⟩
  | ite c t f ihc _ _ =>
      simp only [embedState] at hs
      generalize hec : embedState c = ec at hs
      cases hs with
      | iteCond hs' =>
          subst hec
          obtain ⟨c', hsc', rfl, rfl⟩ := ihc hs'
          exact ⟨.ite c' t f, .iteCond hsc', rfl, rfl⟩
      | iteTrue =>
          have hc := embedState_eq_bool hec
          subst hc
          exact ⟨t, .iteTrue, rfl, rfl⟩
      | iteFalse =>
          have hc := embedState_eq_bool hec
          subst hc
          exact ⟨f, .iteFalse, rfl, rfl⟩

/-- **Exact Conservative Embedding (`evalLv_iff_evalLstate_on_pure`):**
Pure `L_v` programs halt in `L_v` iff their embeddings halt in `L_state`. -/
theorem evalLv_iff_evalLstate_on_pure (e : LvExpr) :
    LvHalts e ↔ StateHalts (embedState e) := by
  constructor
  · rintro ⟨v, hstar, hv⟩
    refine ⟨embedState v, 0, ?_, (isStateVal_embedState_iff v).mpr hv⟩
    induction hstar with
    | refl _ => exact .refl _ 0
    | step hs _ ih => exact .step (lvStep_embedState 0 hs) (ih hv)
  · rintro ⟨w, sf, hstar, hw⟩
    obtain ⟨k, hk⟩ := stateStepStar_iff_exists_stepsN.mp hstar
    have hlift : ∀ n : Nat, ∀ (a : LvExpr) (s : Nat),
        StateStepsN n (embedState a) s w sf → LvHalts a := by
      intro n
      induction n with
      | zero =>
          intro a s h0
          cases h0
          exact ⟨a, .refl a, (isStateVal_embedState_iff a).mp hw⟩
      | succ m ih =>
          intro a s hm
          cases hm with
          | succ hs hrest =>
              obtain ⟨a', hsa', rfl, rfl⟩ := stateStep_of_embedState hs
              obtain ⟨v, hvs, hv⟩ := ih a' _ hrest
              exact ⟨v, .step hsa' hvs, hv⟩
    exact hlift k e 0 hk

/-- Language extension witness `L_v ⊆ L_state`. -/
def stateExt : LangExt LvLang StateLang where
  embed := embedState
  embedCtx := embedStateCtx
  embed_plug := embedState_plug
  embed_halts_iff := evalLv_iff_evalLstate_on_pure

/-! ## Section 4: Purity Law A in Base `L_v` (`ObsEquiv LvLang e_seq e_bot`) -/

/-- Pure `L_v` expression `e_seq := λf. (f () ; Ω)`: evaluates `f ()` then diverges via `Ω`. -/
def e_seq : LvExpr :=
  .lam (lvSeq (.app (.var 0) .unit) lvOmega)

/-- Pure `L_v` expression `e_bot := λf. Ω`: ignores `f` and diverges immediately. -/
def e_bot : LvExpr :=
  .lam lvOmega

/-- `e_seq` is closed under arbitrary renaming. -/
theorem e_seq_ren (r : Nat → Nat) : e_seq.ren r = e_seq := rfl

/-- `e_bot` is closed under arbitrary renaming. -/
theorem e_bot_ren (r : Nat → Nat) : e_bot.ren r = e_bot := rfl

/-- `e_seq` is closed under arbitrary parallel substitution. -/
theorem e_seq_subst (σ : Nat → LvExpr) : e_seq.subst σ = e_seq := rfl

/-- `e_bot` is closed under arbitrary parallel substitution. -/
theorem e_bot_subst (σ : Nat → LvExpr) : e_bot.subst σ = e_bot := rfl

/-- Helper: substituting `subst0Env v` into `e.shift 1` recovers `e`. -/
private theorem lv_subst_subst0Env_shift1 (e v : LvExpr) :
    (e.shift 1).subst (subst0Env v) = e :=
  LvExpr.subst0_shift1 v e

/-- In pure `L_v`, applying `e_seq` to any value `v` never halts. -/
theorem lv_e_seq_app_not_halts {v : LvExpr} (hv : IsLvVal v) : ¬ LvHalts (.app e_seq v) := by
  intro hhalt
  have h1 : LvStep (.app e_seq v) (lvSeq (.app v .unit) lvOmega) := by
    have hb : LvStep (.app e_seq v) ((lvSeq (.app (.var 0) .unit) lvOmega).subst0 v) :=
      .beta hv
    have hshift : (lvOmega.shift 1).subst (upLvSubst (subst0Env v)) = lvOmega.shift 1 := by
      rw [LvExpr.shift, lvOmega_ren, lvOmega_subst]
    simpa [e_seq, lvSeq, LvExpr.subst0, LvExpr.subst, subst0Env, hshift] using hb
  have h2 : LvHalts (lvSeq (.app v .unit) lvOmega) := (lvHalts_of_step h1).mp hhalt
  obtain ⟨w, hstar, hw⟩ := h2
  obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
  obtain ⟨_, _, _, v₁, v₂, _, _, h1', _, _, hv₂, h3'⟩ := lv_app_eval_split hk hw
  obtain ⟨_, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) h1'
  have h3_halts : LvHalts (.app (.lam (lvOmega.shift 1)) v₂) :=
    ⟨w, lvStepStar_iff_exists_stepsN.mpr ⟨_, h3'⟩, hw⟩
  have hbeta : LvStep (.app (.lam (lvOmega.shift 1)) v₂) lvOmega := by
    have hb := LvStep.beta (body := lvOmega.shift 1) hv₂
    rwa [LvExpr.subst0_shift1] at hb
  exact lvOmega_not_halts ((lvHalts_of_step hbeta).mp h3_halts)

/-- In pure `L_v`, applying `e_bot` to any value `v` never halts. -/
theorem lv_e_bot_app_not_halts {v : LvExpr} (hv : IsLvVal v) : ¬ LvHalts (.app e_bot v) := by
  intro hhalt
  have h1 : LvStep (.app e_bot v) lvOmega := by
    have hb : LvStep (.app e_bot v) (lvOmega.subst0 v) := .beta hv
    simpa [e_bot, lvOmega_subst, LvExpr.subst0] using hb
  exact lvOmega_not_halts ((lvHalts_of_step h1).mp hhalt)

/-- Compatible syntactic relation relating occurrences of `e_seq` on the left to `e_bot` on the
right inside arbitrary `L_v` terms. -/
inductive RelA : LvExpr → LvExpr → Prop where
  -- Base pair `(e_seq, e_bot)`.
  | base : RelA e_seq e_bot
  -- Variable reflexivity.
  | var (i : Nat) : RelA (.var i) (.var i)
  -- Unit reflexivity.
  | unit : RelA .unit .unit
  -- Boolean reflexivity.
  | bool (b : Bool) : RelA (.bool b) (.bool b)
  -- Natural reflexivity.
  | nat (n : Nat) : RelA (.nat n) (.nat n)
  -- `λ`-congruence.
  | lam {b₁ b₂ : LvExpr} : RelA b₁ b₂ → RelA (.lam b₁) (.lam b₂)
  -- Application congruence.
  | app {a₁ a₂ b₁ b₂ : LvExpr} : RelA a₁ a₂ → RelA b₁ b₂ → RelA (.app a₁ b₁) (.app a₂ b₂)
  -- Successor congruence.
  | succ {a₁ a₂ : LvExpr} : RelA a₁ a₂ → RelA (.succ a₁) (.succ a₂)
  -- Equality congruence.
  | eqNat {a₁ a₂ b₁ b₂ : LvExpr} : RelA a₁ a₂ → RelA b₁ b₂ → RelA (.eqNat a₁ b₁) (.eqNat a₂ b₂)
  -- Conditional congruence.
  | ite {c₁ c₂ t₁ t₂ f₁ f₂ : LvExpr} :
      RelA c₁ c₂ → RelA t₁ t₂ → RelA f₁ f₂ → RelA (.ite c₁ t₁ f₁) (.ite c₂ t₂ f₂)

/-- `RelA` is reflexive on all `L_v` expressions. -/
theorem relA_refl (e : LvExpr) : RelA e e := by
  induction e with
  | var i => exact .var i
  | unit => exact .unit
  | bool b => exact .bool b
  | nat n => exact .nat n
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | succ _ ih => exact .succ ih
  | eqNat _ _ ih₁ ih₂ => exact .eqNat ih₁ ih₂
  | ite _ _ _ ihc iht ihf => exact .ite ihc iht ihf

/-- `RelA` is compatible with plugging into any single-hole `L_v` context. -/
theorem relA_plug (C : LvCtx) {e₁ e₂ : LvExpr} (h : RelA e₁ e₂) :
    RelA (C.plug e₁) (C.plug e₂) := by
  induction C with
  | hole => exact h
  | lam _ ih => exact .lam ih
  | appL _ e ih => exact .app ih (relA_refl e)
  | appR e _ ih => exact .app (relA_refl e) ih
  | succ _ ih => exact .succ ih
  | eqNatL _ e ih => exact .eqNat ih (relA_refl e)
  | eqNatR e _ ih => exact .eqNat (relA_refl e) ih
  | iteC _ t f ih => exact .ite ih (relA_refl t) (relA_refl f)
  | iteT c _ f ih => exact .ite (relA_refl c) ih (relA_refl f)
  | iteF c t _ ih => exact .ite (relA_refl c) (relA_refl t) ih

/-- `RelA` preserves and reflects values. -/
theorem relA_isVal_iff {e₁ e₂ : LvExpr} (h : RelA e₁ e₂) : IsLvVal e₁ ↔ IsLvVal e₂ := by
  cases h <;> simp [e_seq, e_bot, IsLvVal]

/-- `RelA` preserves natural literals in both directions. -/
theorem relA_nat_iff {e₁ e₂ : LvExpr} (h : RelA e₁ e₂) (n : Nat) :
    e₁ = .nat n ↔ e₂ = .nat n := by
  cases h <;> simp [e_seq, e_bot]

/-- `RelA` preserves Boolean literals in both directions. -/
theorem relA_bool_iff {e₁ e₂ : LvExpr} (h : RelA e₁ e₂) (b : Bool) :
    e₁ = .bool b ↔ e₂ = .bool b := by
  cases h <;> simp [e_seq, e_bot]

/-- `RelA` is closed under renaming. -/
theorem relA_ren (r : Nat → Nat) {e₁ e₂ : LvExpr} (h : RelA e₁ e₂) :
    RelA (e₁.ren r) (e₂.ren r) := by
  induction h generalizing r with
  | base =>
      rw [e_seq_ren, e_bot_ren]
      exact .base
  | var i => exact .var (r i)
  | unit => exact .unit
  | bool b => exact .bool b
  | nat n => exact .nat n
  | lam _ ih => exact .lam (ih (upRen r))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ r) (ih₂ r)
  | succ _ ih => exact .succ (ih r)
  | eqNat _ _ ih₁ ih₂ => exact .eqNat (ih₁ r) (ih₂ r)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc r) (iht r) (ihf r)

/-- `RelA` is closed under parallel substitution. -/
theorem relA_subst {σ₁ σ₂ : Nat → LvExpr} (hσ : ∀ i, RelA (σ₁ i) (σ₂ i))
    {e₁ e₂ : LvExpr} (h : RelA e₁ e₂) :
    RelA (e₁.subst σ₁) (e₂.subst σ₂) := by
  induction h generalizing σ₁ σ₂ with
  | base =>
      rw [e_seq_subst, e_bot_subst]
      exact .base
  | var i => exact hσ i
  | unit => exact .unit
  | bool b => exact .bool b
  | nat n => exact .nat n
  | lam _ ih =>
      refine .lam (ih (fun n => ?_))
      cases n with
      | zero => exact .var 0
      | succ k => exact relA_ren (fun i => i + 1) (hσ k)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hσ) (ih₂ hσ)
  | succ _ ih => exact .succ (ih hσ)
  | eqNat _ _ ih₁ ih₂ => exact .eqNat (ih₁ hσ) (ih₂ hσ)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc hσ) (iht hσ) (ihf hσ)

/-- `RelA` is closed under `subst0`. -/
theorem relA_subst0 {e₁ e₂ v₁ v₂ : LvExpr} (he : RelA e₁ e₂) (hv : RelA v₁ v₂) :
    RelA (e₁.subst0 v₁) (e₂.subst0 v₂) := by
  refine relA_subst (fun i => ?_) he
  cases i with
  | zero => exact hv
  | succ k => exact .var k

/-- Forward evaluation preservation for `RelA`: if `RelA e₁ e₂` and `e₁` evaluates in `k` steps
to value `w₁`, then `e₂` evaluates to some `RelA`-related value `w₂`. -/
private theorem relA_eval_fwd :
    ∀ k : Nat, ∀ {e₁ e₂ w₁ : LvExpr},
      RelA e₁ e₂ → LvStepsN k e₁ w₁ → IsLvVal w₁ →
      ∃ w₂ : LvExpr, LvStepStar e₂ w₂ ∧ IsLvVal w₂ ∧ RelA w₁ w₂ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro e₁ e₂ w₁ hrel hsteps hw₁
      cases hrel with
      | base =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [e_seq, IsLvVal]) hsteps
          exact ⟨e_bot, .refl _, by simp [e_bot, IsLvVal], .base⟩
      | var i =>
          cases hsteps with
          | zero _ => simp [IsLvVal] at hw₁
          | succ hs _ => cases hs
      | unit =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.unit, .refl _, by simp [IsLvVal], .unit⟩
      | bool b =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.bool b, .refl _, by simp [IsLvVal], .bool b⟩
      | nat n =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.nat n, .refl _, by simp [IsLvVal], .nat n⟩
      | lam hb =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.lam _, .refl _, by simp [IsLvVal], .lam hb⟩
      | app ha hb =>
          obtain ⟨k₁, k₂, k₃, v₁, u₁, hsum, hk₃, h1, hv₁, h2, hu₁, h3⟩ :=
            lv_app_eval_split hsteps hw₁
          obtain ⟨v₂, hv₂star, hv₂, hrelv⟩ := ih k₁ (by omega) ha h1 hv₁
          obtain ⟨u₂, hu₂star, hu₂, hrelu⟩ := ih k₂ (by omega) hb h2 hu₁
          cases h3 with
          | zero _ => simp [IsLvVal] at hw₁
          | succ hstep hrest =>
              cases hstep with
              | appL hs => exact False.elim (lvVal_no_step hv₁ hs)
              | appR _ hs => exact False.elim (lvVal_no_step hu₁ hs)
              | beta _ =>
                  cases hrelv with
                  | base =>
                      exact False.elim (lv_e_seq_app_not_halts hu₁
                        ⟨w₁, lvStepStar_iff_exists_stepsN.mpr ⟨_, .succ (.beta hu₁) hrest⟩, hw₁⟩)
                  | lam hbody =>
                      have hsub := relA_subst0 hbody hrelu
                      obtain ⟨w₂, hw₂star, hw₂, hrelw⟩ := ih _ (by omega) hsub hrest hw₁
                      refine ⟨w₂, ?_, hw₂, hrelw⟩
                      exact (lvStepStar_appL hv₂star).trans
                        ((lvStepStar_appR hv₂ hu₂star).trans
                          (.step (.beta hu₂) hw₂star))
      | succ ha =>
          obtain ⟨k₁, n, hsum, h1, rfl⟩ := lv_succ_eval_split hsteps hw₁
          obtain ⟨v₂, hv₂star, _, hrelv⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          have hvn : v₂ = .nat n := (relA_nat_iff hrelv n).mp rfl
          subst hvn
          exact ⟨.nat (n + 1), (lvStepStar_succ hv₂star).trans (.single .succNat),
            by simp [IsLvVal], .nat (n + 1)⟩
      | eqNat ha hb =>
          obtain ⟨k₁, k₂, n, m, hsum, h1, h2, rfl⟩ := lv_eqNat_eval_split hsteps hw₁
          obtain ⟨v₁, hv₁star, _, hrel1⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          obtain ⟨v₂, hv₂star, _, hrel2⟩ := ih k₂ (by omega) hb h2 (by simp [IsLvVal])
          have hvn : v₁ = .nat n := (relA_nat_iff hrel1 n).mp rfl
          have hvm : v₂ = .nat m := (relA_nat_iff hrel2 m).mp rfl
          subst hvn; subst hvm
          exact ⟨.bool (n == m),
            (lvStepStar_eqNatL hv₁star).trans
              ((lvStepStar_eqNatR (by simp [IsLvVal]) hv₂star).trans (.single .eqNatVal)),
            by simp [IsLvVal], .bool (n == m)⟩
      | ite hc ht hf =>
          obtain ⟨k₁, k₂, b, hsum, h1, h2⟩ := lv_ite_eval_split hsteps hw₁
          obtain ⟨v₂, hv₂star, _, hrelc⟩ := ih k₁ (by omega) hc h1 (by simp [IsLvVal])
          have hvb : v₂ = .bool b := (relA_bool_iff hrelc b).mp rfl
          subst hvb
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨w₂, hw₂star, hw₂, hrelw⟩ := ih k₂ (by omega) hf h2 hw₁
            exact ⟨w₂, (lvStepStar_iteC hv₂star).trans (.step .iteFalse hw₂star), hw₂, hrelw⟩
          · simp only [↓reduceIte] at h2
            obtain ⟨w₂, hw₂star, hw₂, hrelw⟩ := ih k₂ (by omega) ht h2 hw₁
            exact ⟨w₂, (lvStepStar_iteC hv₂star).trans (.step .iteTrue hw₂star), hw₂, hrelw⟩

/-- Backward evaluation preservation for `RelA`: if `RelA e₁ e₂` and `e₂` evaluates in `k` steps
to value `w₂`, then `e₁` evaluates to some `RelA`-related value `w₁`. -/
private theorem relA_eval_bwd :
    ∀ k : Nat, ∀ {e₁ e₂ w₂ : LvExpr},
      RelA e₁ e₂ → LvStepsN k e₂ w₂ → IsLvVal w₂ →
      ∃ w₁ : LvExpr, LvStepStar e₁ w₁ ∧ IsLvVal w₁ ∧ RelA w₁ w₂ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro e₁ e₂ w₂ hrel hsteps hw₂
      cases hrel with
      | base =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [e_bot, IsLvVal]) hsteps
          exact ⟨e_seq, .refl _, by simp [e_seq, IsLvVal], .base⟩
      | var i =>
          cases hsteps with
          | zero _ => simp [IsLvVal] at hw₂
          | succ hs _ => cases hs
      | unit =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.unit, .refl _, by simp [IsLvVal], .unit⟩
      | bool b =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.bool b, .refl _, by simp [IsLvVal], .bool b⟩
      | nat n =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.nat n, .refl _, by simp [IsLvVal], .nat n⟩
      | lam hb =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.lam _, .refl _, by simp [IsLvVal], .lam hb⟩
      | app ha hb =>
          obtain ⟨k₁, k₂, k₃, v₂, u₂, hsum, hk₃, h1, hv₂, h2, hu₂, h3⟩ :=
            lv_app_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, hv₁, hrelv⟩ := ih k₁ (by omega) ha h1 hv₂
          obtain ⟨u₁, hu₁star, hu₁, hrelu⟩ := ih k₂ (by omega) hb h2 hu₂
          cases h3 with
          | zero _ => simp [IsLvVal] at hw₂
          | succ hstep hrest =>
              cases hstep with
              | appL hs => exact False.elim (lvVal_no_step hv₂ hs)
              | appR _ hs => exact False.elim (lvVal_no_step hu₂ hs)
              | beta _ =>
                  cases hrelv with
                  | base =>
                      exact False.elim (lv_e_bot_app_not_halts hu₂
                        ⟨w₂, lvStepStar_iff_exists_stepsN.mpr ⟨_, .succ (.beta hu₂) hrest⟩, hw₂⟩)
                  | lam hbody =>
                      have hsub := relA_subst0 hbody hrelu
                      obtain ⟨w₁, hw₁star, hw₁, hrelw⟩ := ih _ (by omega) hsub hrest hw₂
                      refine ⟨w₁, ?_, hw₁, hrelw⟩
                      exact (lvStepStar_appL hv₁star).trans
                        ((lvStepStar_appR hv₁ hu₁star).trans
                          (.step (.beta hu₁) hw₁star))
      | succ ha =>
          obtain ⟨k₁, n, hsum, h1, rfl⟩ := lv_succ_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, _, hrelv⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          have hvn : v₁ = .nat n := (relA_nat_iff hrelv n).mpr rfl
          subst hvn
          exact ⟨.nat (n + 1), (lvStepStar_succ hv₁star).trans (.single .succNat),
            by simp [IsLvVal], .nat (n + 1)⟩
      | eqNat ha hb =>
          obtain ⟨k₁, k₂, n, m, hsum, h1, h2, rfl⟩ := lv_eqNat_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, _, hrel1⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          obtain ⟨v₂, hv₂star, _, hrel2⟩ := ih k₂ (by omega) hb h2 (by simp [IsLvVal])
          have hvn : v₁ = .nat n := (relA_nat_iff hrel1 n).mpr rfl
          have hvm : v₂ = .nat m := (relA_nat_iff hrel2 m).mpr rfl
          subst hvn; subst hvm
          exact ⟨.bool (n == m),
            (lvStepStar_eqNatL hv₁star).trans
              ((lvStepStar_eqNatR (by simp [IsLvVal]) hv₂star).trans (.single .eqNatVal)),
            by simp [IsLvVal], .bool (n == m)⟩
      | ite hc ht hf =>
          obtain ⟨k₁, k₂, b, hsum, h1, h2⟩ := lv_ite_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, _, hrelc⟩ := ih k₁ (by omega) hc h1 (by simp [IsLvVal])
          have hvb : v₁ = .bool b := (relA_bool_iff hrelc b).mpr rfl
          subst hvb
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨w₁, hw₁star, hw₁, hrelw⟩ := ih k₂ (by omega) hf h2 hw₂
            exact ⟨w₁, (lvStepStar_iteC hv₁star).trans (.step .iteFalse hw₁star), hw₁, hrelw⟩
          · simp only [↓reduceIte] at h2
            obtain ⟨w₁, hw₁star, hw₁, hrelw⟩ := ih k₂ (by omega) ht h2 hw₂
            exact ⟨w₁, (lvStepStar_iteC hv₁star).trans (.step .iteTrue hw₁star), hw₁, hrelw⟩

/-- **Purity Law A (`lv_lawA_strict_discard_obsEquiv`):**
In pure `L_v`, `e_seq := λf. (f () ; Ω)` and `e_bot := λf. Ω` are observationally equivalent
across all `L_v` contexts. -/
theorem lv_lawA_strict_discard_obsEquiv : ObsEquiv LvLang e_seq e_bot := by
  intro C
  have hrel : RelA (C.plug e_seq) (C.plug e_bot) := relA_plug C .base
  constructor
  · rintro ⟨w₁, hstar, hw₁⟩
    obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    obtain ⟨w₂, hw₂star, hw₂, _⟩ := relA_eval_fwd k hrel hk hw₁
    exact ⟨w₂, hw₂star, hw₂⟩
  · rintro ⟨w₂, hstar, hw₂⟩
    obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    obtain ⟨w₁, hw₁star, hw₁, _⟩ := relA_eval_bwd k hrel hk hw₂
    exact ⟨w₁, hw₁star, hw₁⟩

/-! ## Section 5: Purity Law B in Base `L_v` (`ObsEquiv LvLang e_twice_eq e_once`) -/

/-- Pure `L_v` expression `e_twice_eq := λf. let a = f () in let b = f () in if eqNat a b then () else Ω`. -/
def e_twice_eq : LvExpr :=
  .lam (lvLet (.app (.var 0) .unit)
    (lvLet (.app (.var 1) .unit)
      (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega)))

/-- Pure `L_v` expression `e_once := λf. let a = f () in if eqNat a a then () else Ω`. -/
def e_once : LvExpr :=
  .lam (lvLet (.app (.var 0) .unit)
    (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega))

/-- `e_twice_eq` is closed under arbitrary renaming. -/
theorem e_twice_eq_ren (r : Nat → Nat) : e_twice_eq.ren r = e_twice_eq := rfl

/-- `e_once` is closed under arbitrary renaming. -/
theorem e_once_ren (r : Nat → Nat) : e_once.ren r = e_once := rfl

/-- `e_twice_eq` is closed under arbitrary parallel substitution. -/
theorem e_twice_eq_subst (σ : Nat → LvExpr) : e_twice_eq.subst σ = e_twice_eq := rfl

/-- `e_once` is closed under arbitrary parallel substitution. -/
theorem e_once_subst (σ : Nat → LvExpr) : e_once.subst σ = e_once := rfl

/-- Exact evaluation characterization of `.app e_twice_eq v` in pure `L_v` (forward direction):
if `.app e_twice_eq v` halts in `k` steps to `w`, then `w = .unit` and `.app v .unit` evaluates
to some `.nat n` in strictly fewer than `k` steps. -/
private theorem lv_e_twice_eq_app_elim {k : Nat} {v w : LvExpr}
    (hv : IsLvVal v) (h : LvStepsN k (.app e_twice_eq v) w) (hw : IsLvVal w) :
    ∃ (k₁ n : Nat), k₁ < k ∧ LvStepsN k₁ (.app v .unit) (.nat n) ∧ w = .unit := by
  cases h with
  | zero _ => simp [IsLvVal] at hw
  | succ hs hrest =>
      have hbeta : LvStep (.app e_twice_eq v)
          (lvLet (.app v .unit)
            (lvLet (.app (v.shift 1) .unit)
              (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega))) := by
        have hb := LvStep.beta (body := lvLet (.app (.var 0) .unit)
          (lvLet (.app (.var 1) .unit)
            (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega))) hv
        have hup1 : upLvSubst (subst0Env v) 1 = v.shift 1 := rfl
        have hup2_1 : upLvSubst (upLvSubst (subst0Env v)) 1 = .var 1 := rfl
        have hup2_0 : upLvSubst (upLvSubst (subst0Env v)) 0 = .var 0 := rfl
        simpa [e_twice_eq, lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, hup1, hup2_1, hup2_0,
          lvOmega_subst] using hb
      have heq := lvStep_det hbeta hs
      rw [← heq] at hrest
      obtain ⟨_, k₁, k₃, _, a, hsum1, hk₃, hlam1, _, ha, hva, hlet1⟩ :=
        lv_app_eval_split hrest hw
      obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hlam1
      cases hlet1 with
      | zero _ => simp [IsLvVal] at hw
      | succ hs1 hrest1 =>
          have hbeta1 : LvStep
              (lvLet a (lvLet (.app (v.shift 1) .unit)
                (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega)))
              (lvLet (.app v .unit)
                (.ite (.eqNat (a.shift 1) (.var 0)) .unit lvOmega)) := by
            have hb := LvStep.beta (body := lvLet (.app (v.shift 1) .unit)
              (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega)) hva
            have hup1 : upLvSubst (subst0Env a) 1 = a.shift 1 := rfl
            have hup0 : upLvSubst (subst0Env a) 0 = .var 0 := rfl
            simpa [lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, hup1, hup0, lvOmega_subst,
              lv_subst_subst0Env_shift1] using hb
          have heq1 := lvStep_det hbeta1 hs1
          rw [← heq1] at hrest1
          obtain ⟨_, k₂, k₄, _, b, _, _, hlam2, _, hb2, hvb, hlet2⟩ :=
            lv_app_eval_split hrest1 hw
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hlam2
          cases hlet2 with
          | zero _ => simp [IsLvVal] at hw
          | succ hs2 hrest2 =>
              have hbeta2 : LvStep
                  (lvLet b (.ite (.eqNat (a.shift 1) (.var 0)) .unit lvOmega))
                  (.ite (.eqNat a b) .unit lvOmega) := by
                have hb := LvStep.beta (body := .ite (.eqNat (a.shift 1) (.var 0)) .unit lvOmega) hvb
                simpa [lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, lvOmega_subst,
                  lv_subst_subst0Env_shift1] using hb
              have heq2 := lvStep_det hbeta2 hs2
              rw [← heq2] at hrest2
              obtain ⟨_, _, condb, _, hcond, hbranch⟩ := lv_ite_eval_split hrest2 hw
              obtain ⟨_, _, n, m, _, han, hbm, hcondb⟩ :=
                lv_eqNat_eval_split hcond (by simp [IsLvVal])
              obtain ⟨_, rfl⟩ := lvStepsN_of_val hva han
              obtain ⟨_, rfl⟩ := lvStepsN_of_val hvb hbm
              have hnm : n = m := by
                have hdet := lvStepStar_val_det
                  (lvStepStar_iff_exists_stepsN.mpr ⟨_, ha⟩) (by simp [IsLvVal])
                  (lvStepStar_iff_exists_stepsN.mpr ⟨_, hb2⟩) (by simp [IsLvVal])
                injection hdet
              subst hnm
              simp only [beq_self_eq_true] at hcondb
              injection hcondb with hcb
              subst hcb
              simp only [↓reduceIte] at hbranch
              obtain ⟨_, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hbranch
              exact ⟨k₁, n, by omega, ha, rfl⟩

/-- Exact evaluation characterization of `.app e_once v` in pure `L_v` (forward direction):
if `.app e_once v` halts in `k` steps to `w`, then `w = .unit` and `.app v .unit` evaluates to
some `.nat n` in strictly fewer than `k` steps. -/
private theorem lv_e_once_app_elim {k : Nat} {v w : LvExpr}
    (hv : IsLvVal v) (h : LvStepsN k (.app e_once v) w) (hw : IsLvVal w) :
    ∃ (k₁ n : Nat), k₁ < k ∧ LvStepsN k₁ (.app v .unit) (.nat n) ∧ w = .unit := by
  cases h with
  | zero _ => simp [IsLvVal] at hw
  | succ hs hrest =>
      have hbeta : LvStep (.app e_once v)
          (lvLet (.app v .unit) (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega)) := by
        have hb := LvStep.beta (body := lvLet (.app (.var 0) .unit)
          (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega)) hv
        simpa [e_once, lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, upLvSubst,
          lvOmega_subst] using hb
      have heq := lvStep_det hbeta hs
      rw [← heq] at hrest
      obtain ⟨_, k₁, k₃, _, a, hsum1, hk₃, hlam1, _, ha, hva, hlet1⟩ :=
        lv_app_eval_split hrest hw
      obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hlam1
      cases hlet1 with
      | zero _ => simp [IsLvVal] at hw
      | succ hs1 hrest1 =>
          have hbeta1 : LvStep
              (lvLet a (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega))
              (.ite (.eqNat a a) .unit lvOmega) := by
            have hb := LvStep.beta (body := .ite (.eqNat (.var 0) (.var 0)) .unit lvOmega) hva
            simpa [lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, lvOmega_subst] using hb
          have heq1 := lvStep_det hbeta1 hs1
          rw [← heq1] at hrest1
          obtain ⟨_, _, condb, _, hcond, hbranch⟩ := lv_ite_eval_split hrest1 hw
          obtain ⟨_, _, n, m, _, han, ham, hcondb⟩ :=
            lv_eqNat_eval_split hcond (by simp [IsLvVal])
          obtain ⟨_, rfl⟩ := lvStepsN_of_val hva han
          obtain ⟨_, hnm⟩ := lvStepsN_of_val (by simp [IsLvVal]) ham
          injection hnm with hnm'
          subst hnm'
          simp only [beq_self_eq_true] at hcondb
          injection hcondb with hcb
          subst hcb
          simp only [↓reduceIte] at hbranch
          obtain ⟨_, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hbranch
          exact ⟨k₁, m, by omega, ha, rfl⟩

/-- Introduction rule for `.app e_once v`: if `.app v .unit ↦* .nat n`, then `.app e_once v ↦* .unit`. -/
private theorem lv_e_once_app_intro {v : LvExpr} {n : Nat}
    (hv : IsLvVal v) (h : LvStepStar (.app v .unit) (.nat n)) :
    LvStepStar (.app e_once v) .unit := by
  have hbeta : LvStep (.app e_once v)
      (lvLet (.app v .unit) (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega)) := by
    have hb := LvStep.beta (body := lvLet (.app (.var 0) .unit)
      (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega)) hv
    simpa [e_once, lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, upLvSubst,
      lvOmega_subst] using hb
  have hbeta1 : LvStep
      (lvLet (.nat n) (.ite (.eqNat (.var 0) (.var 0)) .unit lvOmega))
      (.ite (.eqNat (.nat n) (.nat n)) .unit lvOmega) := by
    have hb := LvStep.beta (body := .ite (.eqNat (.var 0) (.var 0)) .unit lvOmega)
      (v := .nat n) (by simp [IsLvVal])
    simpa [lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, lvOmega_subst] using hb
  have heq : LvStep (.ite (.eqNat (.nat n) (.nat n)) .unit lvOmega)
      (.ite (.bool true) .unit lvOmega) := by
    have hs := LvStep.iteCond (t := .unit) (f := lvOmega) (LvStep.eqNatVal (n := n) (m := n))
    simpa using hs
  exact .step hbeta
    ((lvStepStar_appR (by simp [IsLvVal]) h).trans
      (.step hbeta1 (.step heq (.single .iteTrue))))

/-- Introduction rule for `.app e_twice_eq v`: if `.app v .unit ↦* .nat n`, then
`.app e_twice_eq v ↦* .unit` (replaying the deterministic evaluation of `.app v .unit` twice). -/
private theorem lv_e_twice_eq_app_intro {v : LvExpr} {n : Nat}
    (hv : IsLvVal v) (h : LvStepStar (.app v .unit) (.nat n)) :
    LvStepStar (.app e_twice_eq v) .unit := by
  have hbeta : LvStep (.app e_twice_eq v)
      (lvLet (.app v .unit)
        (lvLet (.app (v.shift 1) .unit)
          (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega))) := by
    have hb := LvStep.beta (body := lvLet (.app (.var 0) .unit)
      (lvLet (.app (.var 1) .unit)
        (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega))) hv
    have hup1 : upLvSubst (subst0Env v) 1 = v.shift 1 := rfl
    have hup2_1 : upLvSubst (upLvSubst (subst0Env v)) 1 = .var 1 := rfl
    have hup2_0 : upLvSubst (upLvSubst (subst0Env v)) 0 = .var 0 := rfl
    simpa [e_twice_eq, lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, hup1, hup2_1, hup2_0,
      lvOmega_subst] using hb
  have hbeta1 : LvStep
      (lvLet (.nat n) (lvLet (.app (v.shift 1) .unit)
        (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega)))
      (lvLet (.app v .unit)
        (.ite (.eqNat ((LvExpr.nat n).shift 1) (.var 0)) .unit lvOmega)) := by
    have hb := LvStep.beta (body := lvLet (.app (v.shift 1) .unit)
      (.ite (.eqNat (.var 1) (.var 0)) .unit lvOmega)) (v := .nat n) (by simp [IsLvVal])
    have hup1 : upLvSubst (subst0Env (.nat n)) 1 = (LvExpr.nat n).shift 1 := rfl
    have hup0 : upLvSubst (subst0Env (.nat n)) 0 = .var 0 := rfl
    simpa [lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, hup1, hup0, lvOmega_subst,
      lv_subst_subst0Env_shift1] using hb
  have hbeta2 : LvStep
      (lvLet (.nat n) (.ite (.eqNat ((LvExpr.nat n).shift 1) (.var 0)) .unit lvOmega))
      (.ite (.eqNat (.nat n) (.nat n)) .unit lvOmega) := by
    have hb := LvStep.beta
      (body := .ite (.eqNat ((LvExpr.nat n).shift 1) (.var 0)) .unit lvOmega)
      (v := .nat n) (by simp [IsLvVal])
    simpa [lvLet, LvExpr.subst0, LvExpr.subst, subst0Env, lvOmega_subst,
      lv_subst_subst0Env_shift1] using hb
  have heq : LvStep (.ite (.eqNat (.nat n) (.nat n)) .unit lvOmega)
      (.ite (.bool true) .unit lvOmega) := by
    have hs := LvStep.iteCond (t := .unit) (f := lvOmega) (LvStep.eqNatVal (n := n) (m := n))
    simpa using hs
  exact .step hbeta
    ((lvStepStar_appR (by simp [IsLvVal]) h).trans
      (.step hbeta1
        ((lvStepStar_appR (by simp [IsLvVal]) h).trans
          (.step hbeta2 (.step heq (.single .iteTrue))))))

/-- Compatible syntactic relation relating occurrences of `e_twice_eq` on the left to `e_once` on
the right inside arbitrary `L_v` terms. -/
inductive RelB : LvExpr → LvExpr → Prop where
  -- Base pair `(e_twice_eq, e_once)`.
  | base : RelB e_twice_eq e_once
  -- Variable reflexivity.
  | var (i : Nat) : RelB (.var i) (.var i)
  -- Unit reflexivity.
  | unit : RelB .unit .unit
  -- Boolean reflexivity.
  | bool (b : Bool) : RelB (.bool b) (.bool b)
  -- Natural reflexivity.
  | nat (n : Nat) : RelB (.nat n) (.nat n)
  -- `λ`-congruence.
  | lam {b₁ b₂ : LvExpr} : RelB b₁ b₂ → RelB (.lam b₁) (.lam b₂)
  -- Application congruence.
  | app {a₁ a₂ b₁ b₂ : LvExpr} : RelB a₁ a₂ → RelB b₁ b₂ → RelB (.app a₁ b₁) (.app a₂ b₂)
  -- Successor congruence.
  | succ {a₁ a₂ : LvExpr} : RelB a₁ a₂ → RelB (.succ a₁) (.succ a₂)
  -- Equality congruence.
  | eqNat {a₁ a₂ b₁ b₂ : LvExpr} : RelB a₁ a₂ → RelB b₁ b₂ → RelB (.eqNat a₁ b₁) (.eqNat a₂ b₂)
  -- Conditional congruence.
  | ite {c₁ c₂ t₁ t₂ f₁ f₂ : LvExpr} :
      RelB c₁ c₂ → RelB t₁ t₂ → RelB f₁ f₂ → RelB (.ite c₁ t₁ f₁) (.ite c₂ t₂ f₂)

/-- `RelB` is reflexive on all `L_v` expressions. -/
theorem relB_refl (e : LvExpr) : RelB e e := by
  induction e with
  | var i => exact .var i
  | unit => exact .unit
  | bool b => exact .bool b
  | nat n => exact .nat n
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | succ _ ih => exact .succ ih
  | eqNat _ _ ih₁ ih₂ => exact .eqNat ih₁ ih₂
  | ite _ _ _ ihc iht ihf => exact .ite ihc iht ihf

/-- `RelB` is compatible with plugging into any single-hole `L_v` context. -/
theorem relB_plug (C : LvCtx) {e₁ e₂ : LvExpr} (h : RelB e₁ e₂) :
    RelB (C.plug e₁) (C.plug e₂) := by
  induction C with
  | hole => exact h
  | lam _ ih => exact .lam ih
  | appL _ e ih => exact .app ih (relB_refl e)
  | appR e _ ih => exact .app (relB_refl e) ih
  | succ _ ih => exact .succ ih
  | eqNatL _ e ih => exact .eqNat ih (relB_refl e)
  | eqNatR e _ ih => exact .eqNat (relB_refl e) ih
  | iteC _ t f ih => exact .ite ih (relB_refl t) (relB_refl f)
  | iteT c _ f ih => exact .ite (relB_refl c) ih (relB_refl f)
  | iteF c t _ ih => exact .ite (relB_refl c) (relB_refl t) ih

/-- `RelB` preserves natural literals in both directions. -/
theorem relB_nat_iff {e₁ e₂ : LvExpr} (h : RelB e₁ e₂) (n : Nat) :
    e₁ = .nat n ↔ e₂ = .nat n := by
  cases h <;> simp [e_twice_eq, e_once]

/-- `RelB` preserves Boolean literals in both directions. -/
theorem relB_bool_iff {e₁ e₂ : LvExpr} (h : RelB e₁ e₂) (b : Bool) :
    e₁ = .bool b ↔ e₂ = .bool b := by
  cases h <;> simp [e_twice_eq, e_once]

/-- `RelB` is closed under renaming. -/
theorem relB_ren (r : Nat → Nat) {e₁ e₂ : LvExpr} (h : RelB e₁ e₂) :
    RelB (e₁.ren r) (e₂.ren r) := by
  induction h generalizing r with
  | base =>
      rw [e_twice_eq_ren, e_once_ren]
      exact .base
  | var i => exact .var (r i)
  | unit => exact .unit
  | bool b => exact .bool b
  | nat n => exact .nat n
  | lam _ ih => exact .lam (ih (upRen r))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ r) (ih₂ r)
  | succ _ ih => exact .succ (ih r)
  | eqNat _ _ ih₁ ih₂ => exact .eqNat (ih₁ r) (ih₂ r)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc r) (iht r) (ihf r)

/-- `RelB` is closed under parallel substitution. -/
theorem relB_subst {σ₁ σ₂ : Nat → LvExpr} (hσ : ∀ i, RelB (σ₁ i) (σ₂ i))
    {e₁ e₂ : LvExpr} (h : RelB e₁ e₂) :
    RelB (e₁.subst σ₁) (e₂.subst σ₂) := by
  induction h generalizing σ₁ σ₂ with
  | base =>
      rw [e_twice_eq_subst, e_once_subst]
      exact .base
  | var i => exact hσ i
  | unit => exact .unit
  | bool b => exact .bool b
  | nat n => exact .nat n
  | lam _ ih =>
      refine .lam (ih (fun n => ?_))
      cases n with
      | zero => exact .var 0
      | succ k => exact relB_ren (fun i => i + 1) (hσ k)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hσ) (ih₂ hσ)
  | succ _ ih => exact .succ (ih hσ)
  | eqNat _ _ ih₁ ih₂ => exact .eqNat (ih₁ hσ) (ih₂ hσ)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc hσ) (iht hσ) (ihf hσ)

/-- `RelB` is closed under `subst0`. -/
theorem relB_subst0 {e₁ e₂ v₁ v₂ : LvExpr} (he : RelB e₁ e₂) (hv : RelB v₁ v₂) :
    RelB (e₁.subst0 v₁) (e₂.subst0 v₂) := by
  refine relB_subst (fun i => ?_) he
  cases i with
  | zero => exact hv
  | succ k => exact .var k

/-- Forward evaluation preservation for `RelB`. -/
private theorem relB_eval_fwd :
    ∀ k : Nat, ∀ {e₁ e₂ w₁ : LvExpr},
      RelB e₁ e₂ → LvStepsN k e₁ w₁ → IsLvVal w₁ →
      ∃ w₂ : LvExpr, LvStepStar e₂ w₂ ∧ IsLvVal w₂ ∧ RelB w₁ w₂ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro e₁ e₂ w₁ hrel hsteps hw₁
      cases hrel with
      | base =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [e_twice_eq, IsLvVal]) hsteps
          exact ⟨e_once, .refl _, by simp [e_once, IsLvVal], .base⟩
      | var i =>
          cases hsteps with
          | zero _ => simp [IsLvVal] at hw₁
          | succ hs _ => cases hs
      | unit =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.unit, .refl _, by simp [IsLvVal], .unit⟩
      | bool b =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.bool b, .refl _, by simp [IsLvVal], .bool b⟩
      | nat n =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.nat n, .refl _, by simp [IsLvVal], .nat n⟩
      | lam hb =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.lam _, .refl _, by simp [IsLvVal], .lam hb⟩
      | app ha hb =>
          obtain ⟨k₁, k₂, k₃, v₁, u₁, hsum, hk₃, h1, hv₁, h2, hu₁, h3⟩ :=
            lv_app_eval_split hsteps hw₁
          obtain ⟨v₂, hv₂star, hv₂, hrelv⟩ := ih k₁ (by omega) ha h1 hv₁
          obtain ⟨u₂, hu₂star, hu₂, hrelu⟩ := ih k₂ (by omega) hb h2 hu₁
          cases hrelv with
          | base =>
              obtain ⟨kcall, n, hkcall, hcall, rfl⟩ := lv_e_twice_eq_app_elim hu₁ h3 hw₁
              obtain ⟨r₂, hr₂star, _, hrelr⟩ :=
                ih kcall (by omega) (.app hrelu .unit) hcall (by simp [IsLvVal])
              have hrn : r₂ = .nat n := (relB_nat_iff hrelr n).mp rfl
              subst hrn
              refine ⟨.unit, ?_, by simp [IsLvVal], .unit⟩
              exact (lvStepStar_appL hv₂star).trans
                ((lvStepStar_appR hv₂ hu₂star).trans (lv_e_once_app_intro hu₂ hr₂star))
          | lam hbody =>
              cases h3 with
              | zero _ => simp [IsLvVal] at hw₁
              | succ hstep hrest =>
                  cases hstep with
                  | appL hs => exact False.elim (lvVal_no_step hv₁ hs)
                  | appR _ hs => exact False.elim (lvVal_no_step hu₁ hs)
                  | beta _ =>
                      have hsub := relB_subst0 hbody hrelu
                      obtain ⟨w₂, hw₂star, hw₂, hrelw⟩ := ih _ (by omega) hsub hrest hw₁
                      refine ⟨w₂, ?_, hw₂, hrelw⟩
                      exact (lvStepStar_appL hv₂star).trans
                        ((lvStepStar_appR hv₂ hu₂star).trans (.step (.beta hu₂) hw₂star))
          | var _ | unit | bool _ | nat _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
              cases h3 with
              | zero _ => simp [IsLvVal] at hw₁
              | succ hstep _ =>
                  cases hstep with
                  | appL hs => exact False.elim (lvVal_no_step hv₁ hs)
                  | appR _ hs => exact False.elim (lvVal_no_step hu₁ hs)
      | succ ha =>
          obtain ⟨k₁, n, hsum, h1, rfl⟩ := lv_succ_eval_split hsteps hw₁
          obtain ⟨v₂, hv₂star, _, hrelv⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          have hvn : v₂ = .nat n := (relB_nat_iff hrelv n).mp rfl
          subst hvn
          exact ⟨.nat (n + 1), (lvStepStar_succ hv₂star).trans (.single .succNat),
            by simp [IsLvVal], .nat (n + 1)⟩
      | eqNat ha hb =>
          obtain ⟨k₁, k₂, n, m, hsum, h1, h2, rfl⟩ := lv_eqNat_eval_split hsteps hw₁
          obtain ⟨v₁, hv₁star, _, hrel1⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          obtain ⟨v₂, hv₂star, _, hrel2⟩ := ih k₂ (by omega) hb h2 (by simp [IsLvVal])
          have hvn : v₁ = .nat n := (relB_nat_iff hrel1 n).mp rfl
          have hvm : v₂ = .nat m := (relB_nat_iff hrel2 m).mp rfl
          subst hvn; subst hvm
          exact ⟨.bool (n == m),
            (lvStepStar_eqNatL hv₁star).trans
              ((lvStepStar_eqNatR (by simp [IsLvVal]) hv₂star).trans (.single .eqNatVal)),
            by simp [IsLvVal], .bool (n == m)⟩
      | ite hc ht hf =>
          obtain ⟨k₁, k₂, b, hsum, h1, h2⟩ := lv_ite_eval_split hsteps hw₁
          obtain ⟨v₂, hv₂star, _, hrelc⟩ := ih k₁ (by omega) hc h1 (by simp [IsLvVal])
          have hvb : v₂ = .bool b := (relB_bool_iff hrelc b).mp rfl
          subst hvb
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨w₂, hw₂star, hw₂, hrelw⟩ := ih k₂ (by omega) hf h2 hw₁
            exact ⟨w₂, (lvStepStar_iteC hv₂star).trans (.step .iteFalse hw₂star), hw₂, hrelw⟩
          · simp only [↓reduceIte] at h2
            obtain ⟨w₂, hw₂star, hw₂, hrelw⟩ := ih k₂ (by omega) ht h2 hw₁
            exact ⟨w₂, (lvStepStar_iteC hv₂star).trans (.step .iteTrue hw₂star), hw₂, hrelw⟩

/-- Backward evaluation preservation for `RelB`. -/
private theorem relB_eval_bwd :
    ∀ k : Nat, ∀ {e₁ e₂ w₂ : LvExpr},
      RelB e₁ e₂ → LvStepsN k e₂ w₂ → IsLvVal w₂ →
      ∃ w₁ : LvExpr, LvStepStar e₁ w₁ ∧ IsLvVal w₁ ∧ RelB w₁ w₂ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro e₁ e₂ w₂ hrel hsteps hw₂
      cases hrel with
      | base =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [e_once, IsLvVal]) hsteps
          exact ⟨e_twice_eq, .refl _, by simp [e_twice_eq, IsLvVal], .base⟩
      | var i =>
          cases hsteps with
          | zero _ => simp [IsLvVal] at hw₂
          | succ hs _ => cases hs
      | unit =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.unit, .refl _, by simp [IsLvVal], .unit⟩
      | bool b =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.bool b, .refl _, by simp [IsLvVal], .bool b⟩
      | nat n =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.nat n, .refl _, by simp [IsLvVal], .nat n⟩
      | lam hb =>
          obtain ⟨rfl, rfl⟩ := lvStepsN_of_val (by simp [IsLvVal]) hsteps
          exact ⟨.lam _, .refl _, by simp [IsLvVal], .lam hb⟩
      | app ha hb =>
          obtain ⟨k₁, k₂, k₃, v₂, u₂, hsum, hk₃, h1, hv₂, h2, hu₂, h3⟩ :=
            lv_app_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, hv₁, hrelv⟩ := ih k₁ (by omega) ha h1 hv₂
          obtain ⟨u₁, hu₁star, hu₁, hrelu⟩ := ih k₂ (by omega) hb h2 hu₂
          cases hrelv with
          | base =>
              obtain ⟨kcall, n, hkcall, hcall, rfl⟩ := lv_e_once_app_elim hu₂ h3 hw₂
              obtain ⟨r₁, hr₁star, _, hrelr⟩ :=
                ih kcall (by omega) (.app hrelu .unit) hcall (by simp [IsLvVal])
              have hrn : r₁ = .nat n := (relB_nat_iff hrelr n).mpr rfl
              subst hrn
              refine ⟨.unit, ?_, by simp [IsLvVal], .unit⟩
              exact (lvStepStar_appL hv₁star).trans
                ((lvStepStar_appR hv₁ hu₁star).trans (lv_e_twice_eq_app_intro hu₁ hr₁star))
          | lam hbody =>
              cases h3 with
              | zero _ => simp [IsLvVal] at hw₂
              | succ hstep hrest =>
                  cases hstep with
                  | appL hs => exact False.elim (lvVal_no_step hv₂ hs)
                  | appR _ hs => exact False.elim (lvVal_no_step hu₂ hs)
                  | beta _ =>
                      have hsub := relB_subst0 hbody hrelu
                      obtain ⟨w₁, hw₁star, hw₁, hrelw⟩ := ih _ (by omega) hsub hrest hw₂
                      refine ⟨w₁, ?_, hw₁, hrelw⟩
                      exact (lvStepStar_appL hv₁star).trans
                        ((lvStepStar_appR hv₁ hu₁star).trans (.step (.beta hu₁) hw₁star))
          | var _ | unit | bool _ | nat _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
              cases h3 with
              | zero _ => simp [IsLvVal] at hw₂
              | succ hstep _ =>
                  cases hstep with
                  | appL hs => exact False.elim (lvVal_no_step hv₂ hs)
                  | appR _ hs => exact False.elim (lvVal_no_step hu₂ hs)
      | succ ha =>
          obtain ⟨k₁, n, hsum, h1, rfl⟩ := lv_succ_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, _, hrelv⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          have hvn : v₁ = .nat n := (relB_nat_iff hrelv n).mpr rfl
          subst hvn
          exact ⟨.nat (n + 1), (lvStepStar_succ hv₁star).trans (.single .succNat),
            by simp [IsLvVal], .nat (n + 1)⟩
      | eqNat ha hb =>
          obtain ⟨k₁, k₂, n, m, hsum, h1, h2, rfl⟩ := lv_eqNat_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, _, hrel1⟩ := ih k₁ (by omega) ha h1 (by simp [IsLvVal])
          obtain ⟨v₂, hv₂star, _, hrel2⟩ := ih k₂ (by omega) hb h2 (by simp [IsLvVal])
          have hvn : v₁ = .nat n := (relB_nat_iff hrel1 n).mpr rfl
          have hvm : v₂ = .nat m := (relB_nat_iff hrel2 m).mpr rfl
          subst hvn; subst hvm
          exact ⟨.bool (n == m),
            (lvStepStar_eqNatL hv₁star).trans
              ((lvStepStar_eqNatR (by simp [IsLvVal]) hv₂star).trans (.single .eqNatVal)),
            by simp [IsLvVal], .bool (n == m)⟩
      | ite hc ht hf =>
          obtain ⟨k₁, k₂, b, hsum, h1, h2⟩ := lv_ite_eval_split hsteps hw₂
          obtain ⟨v₁, hv₁star, _, hrelc⟩ := ih k₁ (by omega) hc h1 (by simp [IsLvVal])
          have hvb : v₁ = .bool b := (relB_bool_iff hrelc b).mpr rfl
          subst hvb
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨w₁, hw₁star, hw₁, hrelw⟩ := ih k₂ (by omega) hf h2 hw₂
            exact ⟨w₁, (lvStepStar_iteC hv₁star).trans (.step .iteFalse hw₁star), hw₁, hrelw⟩
          · simp only [↓reduceIte] at h2
            obtain ⟨w₁, hw₁star, hw₁, hrelw⟩ := ih k₂ (by omega) ht h2 hw₂
            exact ⟨w₁, (lvStepStar_iteC hv₁star).trans (.step .iteTrue hw₁star), hw₁, hrelw⟩

/-- **Purity Law B (`lv_lawB_idempotent_call_obsEquiv`):**
In pure `L_v`, `e_twice_eq := λf. let a = f () in let b = f () in if eqNat a b then () else Ω`
and `e_once := λf. let a = f () in if eqNat a a then () else Ω` are observationally equivalent
across all `L_v` contexts. -/
theorem lv_lawB_idempotent_call_obsEquiv : ObsEquiv LvLang e_twice_eq e_once := by
  intro C
  have hrel : RelB (C.plug e_twice_eq) (C.plug e_once) := relB_plug C .base
  constructor
  · rintro ⟨w₁, hstar, hw₁⟩
    obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    obtain ⟨w₂, hw₂star, hw₂, _⟩ := relB_eval_fwd k hrel hk hw₁
    exact ⟨w₂, hw₂star, hw₂⟩
  · rintro ⟨w₂, hstar, hw₂⟩
    obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    obtain ⟨w₁, hw₁star, hw₁, _⟩ := relB_eval_bwd k hrel hk hw₂
    exact ⟨w₁, hw₁star, hw₁⟩

end PNP.Felleisen91EliminabilityAndTerminationCore
