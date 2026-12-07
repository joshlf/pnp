/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Felleisen91LanguageAndMacroCore
import PNP.Felleisen91EliminabilityAndTerminationCore

/-!
# Felleisen (1991) Control & State Separations and Global CPS / State-Passing Compilation

This module proves the flagship expressiveness separations and sharpness contrast of Matthias
Felleisen, *"On the expressive power of programming languages"*, *Science of Computer
Programming* **17**(1–3):35–75 (December 1991), `doi:10.1016/0167-6423(91)90036-w`:

1. **Flagship Theorem 2 — Non-Local Control Separation (`felleisen91_abort_not_macro_expressible`):**
   - Exhibits the concrete `L_abort` separating context `C_abort := [·] (λ_. abort ())`.
   - Proves that `C_abort[e_seq]` halts (`AbortHalts`, certified by `rfl` via `abortEvalFuel`),
     while `C_abort[e_bot]` diverges (`¬ AbortHalts`, via `lvOmega_not_halts`).
   - Combined with Purity Law A (`lv_lawA_strict_discard_obsEquiv`) and Flagship Theorem 1
     (`felleisen91_non_conservative_implies_not_multi_macro`), proves that `L_abort` is NOT
     macro-expressible in pure `L_v` (neither strictly, weakly, nor via arbitrary multi-hole
     duplicating/erasing macro templates).
2. **Flagship Theorem 3 — Mutable-State Separation (`felleisen91_state_not_macro_expressible`):**
   - Exhibits the concrete `L_state` separating context
     `C_state := set 0 ; [·] (λ_. let x = get in set (succ x) ; x)`.
   - Proves that `C_state[e_once]` halts (`StateHalts`, certified by `rfl` via `stateEvalFuel`),
     while `C_state[e_twice_eq]` evaluates `a = 0`, `b = 1`, `0 ≠ 1`, stepping to `(Ω, 2)` and
     diverging (`¬ StateHalts`).
   - Combined with Purity Law B (`lv_lawB_idempotent_call_obsEquiv`) and Flagship Theorem 1,
     proves that `L_state` is NOT macro-expressible in pure `L_v`.
3. **Sharpness Contrast — Global CPS & State-Passing Compilation
   (`felleisen91_global_compilation_contrast`):**
   - Constructs a faithful global call-by-value **CPS translation** `cps : AbortExpr → LvExpr`
     with `runCPS e := cps e (λv. v)` and proves exact termination equivalence
     `cps_compilation_faithful : ∀ e, AbortHalts e ↔ LvHalts (runCPS e)`.
   - Constructs a faithful global **state-passing translation** `sp : StateExpr → LvExpr` with
     `runSP e := sp e 0 (λv. λ_. v)` and proves exact termination equivalence
     `sp_compilation_faithful : ∀ e, StateHalts e ↔ LvHalts (runSP e)`.
   - Explicitly demonstrates why global compilation escapes Felleisen's Theorem 3.14: `cps`
     globally transforms `λ`-abstractions so `cps (embedAbort e_seq)` and `cps (embedAbort e_bot)`
     become distinguishable in pure `L_v` (`cps_breaks_base_obsEquiv`).
4. **Kernel-Verified Concrete Witnesses (`felleisen91_kernel_witnesses`):**
   - Provides `rfl`-checked evaluations of `let`/`and`/`or` macro desugaring, the `C_abort`
     control separation trace, the `C_state` stateful counter trace, and live pure-`L_v`
     executions of `runCPS` and `runSP`.

## Prior Art Credit

These control and state non-macro-expressibility theorems and their contrast with global CPS and
state-passing compilation formalize Sections 3–5 of Matthias Felleisen (1990 ESOP / 1991 SCP,
`doi:10.1016/0167-6423(91)90036-w`), alongside Plotkin's (1975) call-by-value CPS translation,
Landin (1966), Riecke (1993), Mitchell (1993), Patrignani (2021), and prior mechanizations in
Coq, Agda, and Lean.
-/

namespace PNP.Felleisen91ControlAndStateSeparationTheorem

open PNP.Felleisen91LanguageAndMacroCore
open PNP.Felleisen91EliminabilityAndTerminationCore

/-! ## Section 1: Flagship Theorem 2 — Control Separation (`L_abort` vs. Pure `L_v`) -/

/-- Separating `L_abort` context `C_abort := [·] (λ_. abort ())` that passes an abortive thunk to
its hole expression. -/
def C_abort : AbortCtx :=
  .appL .hole (.lam (.abort .unit))

/-- Kernel-verified `rfl` witness: `C_abort[e_seq]` evaluates to `()` in `L_abort`. -/
theorem witness_abort_e_seq_eval :
    abortEvalFuel 10 (C_abort.plug (embedAbort e_seq)) = some .unit := rfl

/-- In `L_abort`, `C_abort[e_seq]` halts (escaping the enclosing `(_ ; Ω)` frame via `abort ()`). -/
theorem abort_sep_e_seq_halts : AbortHalts (C_abort.plug (embedAbort e_seq)) :=
  abortHalts_of_evalFuel witness_abort_e_seq_eval

/-- Kernel-verified `rfl` witness: `C_abort[e_bot]` steps directly to `embedAbort lvOmega`. -/
theorem witness_abort_e_bot_step :
    abortStep? (C_abort.plug (embedAbort e_bot)) = some (embedAbort lvOmega) := rfl

/-- In `L_abort`, `C_abort[e_bot]` diverges (stepping to `embedAbort lvOmega`). -/
theorem abort_sep_e_bot_not_halts : ¬ AbortHalts (C_abort.plug (embedAbort e_bot)) := by
  have hstep : AbortStep (C_abort.plug (embedAbort e_bot)) (embedAbort lvOmega) :=
    abortStep?_sound witness_abort_e_bot_step
  intro hhalt
  have hω : AbortHalts (embedAbort lvOmega) := (abortHalts_of_step hstep).mp hhalt
  exact lvOmega_not_halts ((evalLv_iff_evalLabort_on_pure lvOmega).mpr hω)

/-- `L_abort` is NOT a conservative extension of pure `L_v`: `e_seq` and `e_bot` are
`L_v`-equivalent (Law A) yet separated by `C_abort`. -/
theorem felleisen91_abort_non_conservative : ¬ ConservativeExt abortExt := by
  intro hcons
  have hiff := hcons e_seq e_bot lv_lawA_strict_discard_obsEquiv C_abort
  exact abort_sep_e_bot_not_halts (hiff.mp abort_sep_e_seq_halts)

/-- **Flagship Theorem 2 (Felleisen 1991 Control Separation — `abort` Not Macro-Expressible):**
First-class abortive control (`L_abort = L_v + abort`) CANNOT be macro-expressed in pure `L_v`
(neither strictly, weakly, nor via arbitrary multi-hole duplicating/erasing local macros). -/
theorem felleisen91_abort_not_macro_expressible :
    ¬ Nonempty (MacroEliminable abortExt) ∧
    ¬ Nonempty (WeakMacroEliminable abortExt) ∧
    ¬ Nonempty (MultiHoleMacroEliminable abortExt) := by
  have hmulti := felleisen91_non_conservative_implies_not_multi_macro
    (E := abortExt) lv_lawA_strict_discard_obsEquiv C_abort
    ⟨abort_sep_e_seq_halts, abort_sep_e_bot_not_halts⟩
  have hsw := felleisen91_non_conservative_implies_not_macro
    (E := abortExt) lv_lawA_strict_discard_obsEquiv C_abort
    ⟨abort_sep_e_seq_halts, abort_sep_e_bot_not_halts⟩
  exact ⟨hsw.1, hsw.2, hmulti⟩

/-! ## Section 2: Flagship Theorem 3 — Mutable-State Separation (`L_state` vs. Pure `L_v`) -/

/-- Sequencing combinator `e₁ ; e₂` in `L_state`. -/
def stateSeq (e₁ e₂ : StateExpr) : StateExpr :=
  .app (.lam (e₂.ren (fun i => i + 1))) e₁

/-- Let-binding combinator `let x = e₁ in e₂` in `L_state`. -/
def stateLet (e₁ e₂ : StateExpr) : StateExpr :=
  .app (.lam e₂) e₁

/-- Stateful counter thunk `λ_. let x = get in (set (succ x) ; x)` in `L_state`: returns the
current cell value and increments the cell by `1` on each invocation. -/
def counterThunk : StateExpr :=
  .lam (stateLet .get (stateSeq (.set (.succ (.var 0))) (.var 0)))

/-- Separating `L_state` context `C_state := set 0 ; ([·] counterThunk)` initializing the cell to
`0` and passing `counterThunk` to the hole expression. -/
def C_state : StateCtx :=
  .appL (.lam (.appL .hole (counterThunk.ren (fun i => i + 1)))) (.set (.nat 0))

/-- Iterated executable `L_state` stepper running `stateStep?` for `n` steps (stopping early if
stuck or value). -/
def stateStepsFuel : Nat → StateExpr → Nat → StateExpr × Nat
  | 0, e, s => (e, s)
  | n + 1, e, s =>
      match stateStep? e s with
      | some (e', s') => stateStepsFuel n e' s'
      | none => (e, s)

/-- Soundness of `stateStepsFuel`: the final configuration is reachable by `StateStepStar`. -/
theorem stateStepsFuel_sound (n : Nat) (e : StateExpr) (s : Nat) :
    StateStepStar e s (stateStepsFuel n e s).1 (stateStepsFuel n e s).2 := by
  induction n generalizing e s with
  | zero => exact .refl e s
  | succ k ih =>
      simp only [stateStepsFuel]
      cases hs : stateStep? e s with
      | none => exact .refl e s
      | some p => exact .step (stateStep?_sound hs) (ih p.1 p.2)

/-- Helper: `embedState lvOmega` diverges in `L_state` from any initial cell value `s`. -/
theorem state_embed_omega_not_halts (s : Nat) : ¬ StateHaltsFrom (embedState lvOmega) s := by
  rintro ⟨w, sf, hstar, hw⟩
  obtain ⟨k, hk⟩ := stateStepStar_iff_exists_stepsN.mp hstar
  have hlift : ∀ n : Nat, ∀ (a : LvExpr) (st : Nat),
      StateStepsN n (embedState a) st w sf → LvHalts a := by
    intro n
    induction n with
    | zero =>
        intro a st h0
        cases h0
        exact ⟨a, .refl a, (isStateVal_embedState_iff a).mp hw⟩
    | succ m ih =>
        intro a st hm
        cases hm with
        | succ hs hrest =>
            obtain ⟨a', hsa', rfl, rfl⟩ := stateStep_of_embedState hs
            obtain ⟨v, hvs, hv⟩ := ih a' _ hrest
            exact ⟨v, .step hsa' hvs, hv⟩
  exact lvOmega_not_halts (hlift k lvOmega s hk)

/-- Kernel-verified `rfl` witness: `C_state[e_once]` evaluates to `(.unit, 1)` in `L_state`. -/
theorem witness_state_e_once_eval :
    stateEvalFuel 30 (C_state.plug (embedState e_once)) 0 = some (.unit, 1) := rfl

/-- In `L_state`, `C_state[e_once]` halts with value `()` and final cell `1`. -/
theorem state_sep_e_once_halts : StateHalts (C_state.plug (embedState e_once)) :=
  stateHalts_of_evalFuel witness_state_e_once_eval

/-- Kernel-verified `rfl` witness: `C_state[e_twice_eq]` evaluates `a = 0`, `b = 1`, `eqNat 0 1 = false`,
reaching `(embedState lvOmega, 2)` in 27 steps. -/
theorem witness_state_e_twice_eq_steps :
    stateStepsFuel 27 (C_state.plug (embedState e_twice_eq)) 0 = (embedState lvOmega, 2) := rfl

/-- In `L_state`, `C_state[e_twice_eq]` diverges after observing `0 ≠ 1`. -/
theorem state_sep_e_twice_eq_not_halts : ¬ StateHalts (C_state.plug (embedState e_twice_eq)) := by
  have hstar : StateStepStar (C_state.plug (embedState e_twice_eq)) 0 (embedState lvOmega) 2 := by
    have h := stateStepsFuel_sound 27 (C_state.plug (embedState e_twice_eq)) 0
    rw [witness_state_e_twice_eq_steps] at h
    exact h
  intro hhalt
  exact state_embed_omega_not_halts 2 ((stateHaltsFrom_of_stepStar hstar).mp hhalt)

/-- `L_state` is NOT a conservative extension of pure `L_v`: `e_twice_eq` and `e_once` are
`L_v`-equivalent (Law B) yet separated by `C_state`. -/
theorem felleisen91_state_non_conservative : ¬ ConservativeExt stateExt := by
  intro hcons
  have hiff := hcons e_twice_eq e_once lv_lawB_idempotent_call_obsEquiv C_state
  exact state_sep_e_twice_eq_not_halts (hiff.mpr state_sep_e_once_halts)

/-- **Flagship Theorem 3 (Felleisen 1991 Mutable-State Separation — `cell` Not Macro-Expressible):**
Mutable state (`L_state = L_v + get/set`) CANNOT be macro-expressed in pure `L_v` (neither
strictly, weakly, nor via arbitrary multi-hole duplicating/erasing local macros). -/
theorem felleisen91_state_not_macro_expressible :
    ¬ Nonempty (MacroEliminable stateExt) ∧
    ¬ Nonempty (WeakMacroEliminable stateExt) ∧
    ¬ Nonempty (MultiHoleMacroEliminable stateExt) := by
  have hmulti := felleisen91_non_conservative_implies_not_multi_macro_symm
    (E := stateExt) lv_lawB_idempotent_call_obsEquiv C_state
    ⟨state_sep_e_twice_eq_not_halts, state_sep_e_once_halts⟩
  have hsw := felleisen91_non_conservative_implies_not_macro
    (E := stateExt) (obsEquiv_symm lv_lawB_idempotent_call_obsEquiv) C_state
    ⟨state_sep_e_once_halts, state_sep_e_twice_eq_not_halts⟩
  exact ⟨hsw.1, hsw.2, hmulti⟩

/-! ## Section 3: De Bruijn Shift/Substitution Helpers & Global CPS Compilation (`L_abort → L_v`) -/

/-- Helper: substituting `subst0Env v` into `e.shift 1` recovers `e`. -/
private theorem lv_subst_subst0_shift1 (v e : LvExpr) :
    (e.shift 1).subst (subst0Env v) = e :=
  LvExpr.subst0_shift1 v e

/-- Helper: substituting `subst0Env v` under `k` binders into a `(k + 1)`-shifted expression
reduces the shift to `k`. -/
private theorem lv_subst_upN_shift_succ (k : Nat) (v e : LvExpr) :
    (e.shift (k + 1)).subst (upLvSubstN k (subst0Env v)) = e.shift k := by
  have hsplit : e.shift (k + 1) = (e.shift 1).shift k := by
    rw [LvExpr.shift_add, Nat.add_comm]
  rw [hsplit, LvExpr.subst_shiftN, lv_subst_subst0_shift1]

/-- Helper: substituting `v₁` then `v₂` into a `(k + 2)`-shifted expression under `k` binders
reduces the shift to `k`. -/
private theorem lv_subst2_upN_shift (k : Nat) (v₁ v₂ e : LvExpr) :
    ((e.shift (k + 2)).subst (upLvSubstN (k + 1) (subst0Env v₁))).subst
      (upLvSubstN k (subst0Env v₂)) = e.shift k := by
  rw [lv_subst_upN_shift_succ (k + 1) v₁ e, lv_subst_upN_shift_succ k v₂ e]

/-- Helper: iterated lifting of a variable renaming across `k` binders. -/
private def upRenN : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, r => r
  | k + 1, r => upRen (upRenN k r)

/-- Pointwise formula for `upRenN k r (i + k)`. -/
private theorem upRenN_add (k : Nat) (r : Nat → Nat) (i : Nat) :
    upRenN k r (i + k) = r i + k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      show upRen (upRenN m r) (i + m + 1) = r i + m + 1
      simp only [upRen, ih]

/-- Renaming a `k`-shifted expression under `upRenN k r` equals shifting the renamed expression. -/
private theorem lv_ren_upRenN_shift (k : Nat) (r : Nat → Nat) (e : LvExpr) :
    (e.shift k).ren (upRenN k r) = (e.ren r).shift k := by
  simp only [LvExpr.shift, LvExpr.ren_comp]
  exact e.ren_ext (fun i => upRenN_add k r i)

/-- Global call-by-value CPS translation from `L_abort` into pure `L_v`: every `e : AbortExpr`
translates to a continuation-accepting term `λk. ...` with the same free variables as `e`, and
`abort e` discards `k` and runs `e` with the top-level identity continuation `λv. v`. -/
def cps : AbortExpr → LvExpr
  | .var i => .lam (.app (.var 0) (.var (i + 1)))
  | .unit => .lam (.app (.var 0) .unit)
  | .bool b => .lam (.app (.var 0) (.bool b))
  | .nat n => .lam (.app (.var 0) (.nat n))
  | .lam body => .lam (.app (.var 0) ((LvExpr.lam (cps body)).shift 1))
  | .app e₁ e₂ =>
      .lam (.app ((cps e₁).shift 1)
        (.lam (.app ((cps e₂).shift 2)
          (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))))
  | .succ e =>
      .lam (.app ((cps e).shift 1)
        (.lam (.app (.var 1) (.succ (.var 0)))))
  | .eqNat e₁ e₂ =>
      .lam (.app ((cps e₁).shift 1)
        (.lam (.app ((cps e₂).shift 2)
          (.lam (.app (.var 2) (.eqNat (.var 1) (.var 0)))))))
  | .ite c t f =>
      .lam (.app ((cps c).shift 1)
        (.lam (.ite (.var 0)
          (.app ((cps t).shift 2) (.var 1))
          (.app ((cps f).shift 2) (.var 1)))))
  | .abort e =>
      .lam (.app ((cps e).shift 1) (.lam (.var 0)))

/-- Value/variable projection of the CPS translation (`cpsValOrVar v` is the compiled CBV value
corresponding to an `L_abort` value or variable `v`). -/
def cpsValOrVar : AbortExpr → LvExpr
  | .var i => .var i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (cps body)
  | _ => .unit

/-- Top-level CPS runner executing `cps e` with the identity continuation `λv. v`. -/
def runCPS (e : AbortExpr) : LvExpr :=
  .app (cps e) (.lam (.var 0))

/-- Predicate identifying an `L_abort` value or variable (the class closed under CBV substitution). -/
def IsAbortValOrVar : AbortExpr → Prop
  | .var _ => True
  | .unit => True
  | .bool _ => True
  | .nat _ => True
  | .lam _ => True
  | _ => False

/-- Every `L_abort` value compiles to an `L_v` value under `cpsValOrVar`. -/
theorem isLvVal_cpsValOrVar {v : AbortExpr} (hv : IsAbortVal v) :
    IsLvVal (cpsValOrVar v) := by
  cases v <;> simp [IsAbortVal, cpsValOrVar, IsLvVal] at hv ⊢

/-- For any value or variable `v`, `cps v = λk. k (cpsValOrVar v)[+1]`. -/
theorem cps_eq_lam_valOrVar {v : AbortExpr} (hv : IsAbortValOrVar v) :
    cps v = .lam (.app (.var 0) ((cpsValOrVar v).shift 1)) := by
  cases v with
  | var _ | unit | bool _ | nat _ | lam _ => rfl
  | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ => simp [IsAbortValOrVar] at hv

/-- `cps` commutes with variable renaming. -/
theorem cps_ren (r : Nat → Nat) (e : AbortExpr) :
    (cps e).ren r = cps (e.ren r) := by
  induction e generalizing r with
  | var _ | unit | bool _ | nat _ => rfl
  | lam body ih =>
      simp only [cps, AbortExpr.ren, LvExpr.ren, upRen]
      have h1 : ((LvExpr.lam (cps body)).shift 1).ren (upRen r) =
          ((LvExpr.lam (cps body)).ren r).shift 1 := lv_ren_upRenN_shift 1 r _
      rw [h1]
      simp [LvExpr.ren, ih (upRen r)]
  | app a b iha ihb =>
      simp only [cps, AbortExpr.ren, LvExpr.ren, upRen]
      have h1 : ((cps a).shift 1).ren (upRen r) = ((cps a).ren r).shift 1 :=
        lv_ren_upRenN_shift 1 r _
      have h2 : ((cps b).shift 2).ren (upRen (upRen r)) = ((cps b).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      rw [h1, h2, iha r, ihb r]
  | succ a iha =>
      simp only [cps, AbortExpr.ren, LvExpr.ren, upRen]
      have h1 : ((cps a).shift 1).ren (upRen r) = ((cps a).ren r).shift 1 :=
        lv_ren_upRenN_shift 1 r _
      rw [h1, iha r]
  | eqNat a b iha ihb =>
      simp only [cps, AbortExpr.ren, LvExpr.ren, upRen]
      have h1 : ((cps a).shift 1).ren (upRen r) = ((cps a).ren r).shift 1 :=
        lv_ren_upRenN_shift 1 r _
      have h2 : ((cps b).shift 2).ren (upRen (upRen r)) = ((cps b).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      rw [h1, h2, iha r, ihb r]
  | ite c t f ihc iht ihf =>
      simp only [cps, AbortExpr.ren, LvExpr.ren, upRen]
      have h1 : ((cps c).shift 1).ren (upRen r) = ((cps c).ren r).shift 1 :=
        lv_ren_upRenN_shift 1 r _
      have h2 : ((cps t).shift 2).ren (upRen (upRen r)) = ((cps t).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      have h3 : ((cps f).shift 2).ren (upRen (upRen r)) = ((cps f).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      rw [h1, h2, h3, ihc r, iht r, ihf r]
  | abort a iha =>
      simp only [cps, AbortExpr.ren, LvExpr.ren, upRen]
      have h1 : ((cps a).shift 1).ren (upRen r) = ((cps a).ren r).shift 1 :=
        lv_ren_upRenN_shift 1 r _
      rw [h1, iha r]

/-- `cpsValOrVar` commutes with renaming on values and variables. -/
private theorem cpsValOrVar_ren (r : Nat → Nat) {v : AbortExpr} (hv : IsAbortValOrVar v) :
    (cpsValOrVar v).ren r = cpsValOrVar (v.ren r) := by
  cases v <;> simp [IsAbortValOrVar, cpsValOrVar, AbortExpr.ren, LvExpr.ren, cps_ren] at hv ⊢

/-- `cps` commutes with parallel CBV substitution (substituting values or variables). -/
theorem cps_subst {σ : Nat → AbortExpr} (hσ : ∀ i, IsAbortValOrVar (σ i)) (e : AbortExpr) :
    (cps e).subst (fun i => cpsValOrVar (σ i)) = cps (e.subst σ) := by
  induction e generalizing σ with
  | var i =>
      simp only [cps, AbortExpr.subst, LvExpr.subst, upLvSubst]
      exact (cps_eq_lam_valOrVar (hσ i)).symm
  | unit | bool _ | nat _ => rfl
  | lam body ih =>
      simp only [cps, AbortExpr.subst, LvExpr.subst, upLvSubst]
      have h1 : ((LvExpr.lam (cps body)).shift 1).subst
          (upLvSubst (fun i => cpsValOrVar (σ i))) =
          ((LvExpr.lam (cps body)).subst (fun i => cpsValOrVar (σ i))).shift 1 :=
        LvExpr.subst_shiftN 1 (fun i => cpsValOrVar (σ i)) _
      rw [h1]
      have hup : upLvSubst (fun i => cpsValOrVar (σ i)) =
          fun i => cpsValOrVar (upAbortSubst σ i) := by
        funext n
        cases n with
        | zero => rfl
        | succ k =>
            simp only [upLvSubst, upAbortSubst, LvExpr.shift]
            exact cpsValOrVar_ren (fun i => i + 1) (hσ k)
      have hσ' : ∀ i, IsAbortValOrVar (upAbortSubst σ i) := by
        intro i
        cases i with
        | zero => trivial
        | succ k =>
            have hk := hσ k
            cases hsk : σ k <;> simp [upAbortSubst, AbortExpr.ren, IsAbortValOrVar, hsk] at hk ⊢
      simp only [LvExpr.subst, hup, ih hσ']
  | app a b iha ihb =>
      simp only [cps, AbortExpr.subst, LvExpr.subst]
      have h1 : ((cps a).shift 1).subst (upLvSubst (fun i => cpsValOrVar (σ i))) =
          ((cps a).subst (fun i => cpsValOrVar (σ i))).shift 1 :=
        LvExpr.subst_shiftN 1 _ _
      have h2 : ((cps b).shift 2).subst (upLvSubst (upLvSubst (fun i => cpsValOrVar (σ i)))) =
          ((cps b).subst (fun i => cpsValOrVar (σ i))).shift 2 :=
        LvExpr.subst_shiftN 2 _ _
      rw [h1, h2, iha hσ, ihb hσ]
      rfl
  | succ a iha =>
      simp only [cps, AbortExpr.subst, LvExpr.subst]
      have h1 : ((cps a).shift 1).subst (upLvSubst (fun i => cpsValOrVar (σ i))) =
          ((cps a).subst (fun i => cpsValOrVar (σ i))).shift 1 :=
        LvExpr.subst_shiftN 1 _ _
      rw [h1, iha hσ]
      rfl
  | eqNat a b iha ihb =>
      simp only [cps, AbortExpr.subst, LvExpr.subst]
      have h1 : ((cps a).shift 1).subst (upLvSubst (fun i => cpsValOrVar (σ i))) =
          ((cps a).subst (fun i => cpsValOrVar (σ i))).shift 1 :=
        LvExpr.subst_shiftN 1 _ _
      have h2 : ((cps b).shift 2).subst (upLvSubst (upLvSubst (fun i => cpsValOrVar (σ i)))) =
          ((cps b).subst (fun i => cpsValOrVar (σ i))).shift 2 :=
        LvExpr.subst_shiftN 2 _ _
      rw [h1, h2, iha hσ, ihb hσ]
      rfl
  | ite c t f ihc iht ihf =>
      simp only [cps, AbortExpr.subst, LvExpr.subst]
      have h1 : ((cps c).shift 1).subst (upLvSubst (fun i => cpsValOrVar (σ i))) =
          ((cps c).subst (fun i => cpsValOrVar (σ i))).shift 1 :=
        LvExpr.subst_shiftN 1 _ _
      have h2 : ((cps t).shift 2).subst (upLvSubst (upLvSubst (fun i => cpsValOrVar (σ i)))) =
          ((cps t).subst (fun i => cpsValOrVar (σ i))).shift 2 :=
        LvExpr.subst_shiftN 2 _ _
      have h3 : ((cps f).shift 2).subst (upLvSubst (upLvSubst (fun i => cpsValOrVar (σ i)))) =
          ((cps f).subst (fun i => cpsValOrVar (σ i))).shift 2 :=
        LvExpr.subst_shiftN 2 _ _
      rw [h1, h2, h3, ihc hσ, iht hσ, ihf hσ]
      rfl
  | abort a iha =>
      simp only [cps, AbortExpr.subst, LvExpr.subst]
      have h1 : ((cps a).shift 1).subst (upLvSubst (fun i => cpsValOrVar (σ i))) =
          ((cps a).subst (fun i => cpsValOrVar (σ i))).shift 1 :=
        LvExpr.subst_shiftN 1 _ _
      rw [h1, iha hσ]
      rfl

/-- `cps` commutes with single-variable CBV substitution `subst0` on values. -/
theorem cps_subst0 {e v : AbortExpr} (hv : IsAbortVal v) :
    (cps e).subst0 (cpsValOrVar v) = cps (e.subst0 v) := by
  have hσ : ∀ i, IsAbortValOrVar (abortSubst0Env v i) := by
    intro i
    cases i with
    | zero => cases v <;> simp [abortSubst0Env, IsAbortVal, IsAbortValOrVar] at hv ⊢
    | succ k => trivial
  have hfn : subst0Env (cpsValOrVar v) = fun i => cpsValOrVar (abortSubst0Env v i) := by
    funext i
    cases i <;> rfl
  simp only [LvExpr.subst0, AbortExpr.subst0, hfn]
  exact cps_subst hσ e

/-- Compilation of an `L_abort` evaluation context `E` with outer continuation `k` into an `L_v`
continuation. -/
def cpsECtx : AbortECtx → LvExpr → LvExpr
  | .hole, k => k
  | .appL E e₂, k =>
      cpsECtx E (.lam (.app ((cps e₂).shift 1)
        (.lam (.app (.app (.var 1) (.var 0)) (k.shift 2)))))
  | .appR v₁ _ E, k =>
      cpsECtx E (.lam (.app (.app ((cpsValOrVar v₁).shift 1) (.var 0)) (k.shift 1)))
  | .succ E, k =>
      cpsECtx E (.lam (.app (k.shift 1) (.succ (.var 0))))
  | .eqNatL E e₂, k =>
      cpsECtx E (.lam (.app ((cps e₂).shift 1)
        (.lam (.app (k.shift 2) (.eqNat (.var 1) (.var 0))))))
  | .eqNatR v₁ _ E, k =>
      cpsECtx E (.lam (.app (k.shift 1) (.eqNat ((cpsValOrVar v₁).shift 1) (.var 0))))
  | .iteC E t f, k =>
      cpsECtx E (.lam (.ite (.var 0)
        (.app ((cps t).shift 1) (k.shift 1))
        (.app ((cps f).shift 1) (k.shift 1))))
  | .abort E, _ =>
      cpsECtx E (.lam (.var 0))

/-- `cpsECtx E k` is always an `L_v` value whenever `k` is an `L_v` value. -/
theorem isLvVal_cpsECtx (E : AbortECtx) {k : LvExpr} (hk : IsLvVal k) :
    IsLvVal (cpsECtx E k) := by
  induction E generalizing k with
  | hole => exact hk
  | appL _ _ ih => exact ih (by simp [IsLvVal])
  | appR _ _ _ ih => exact ih (by simp [IsLvVal])
  | succ _ ih => exact ih (by simp [IsLvVal])
  | eqNatL _ _ ih => exact ih (by simp [IsLvVal])
  | eqNatR _ _ _ ih => exact ih (by simp [IsLvVal])
  | iteC _ _ _ ih => exact ih (by simp [IsLvVal])
  | abort _ ih => exact ih (by simp [IsLvVal])

/-- One β-step evaluating `cps v` applied to a continuation value `k` for any `L_abort` value `v`. -/
private theorem cps_app_val_step {v : AbortExpr} (hv : IsAbortVal v) {k : LvExpr} (hk : IsLvVal k) :
    LvStep (.app (cps v) k) (.app k (cpsValOrVar v)) := by
  have hvov : IsAbortValOrVar v := by
    cases v <;> simp [IsAbortVal, IsAbortValOrVar] at hv ⊢
  rw [cps_eq_lam_valOrVar hvov]
  have hb := LvStep.beta (body := .app (.var 0) ((cpsValOrVar v).shift 1)) hk
  simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb

/-- One β-step unfolding `cps (.app a b) k`. -/
private theorem cps_step_app (a b : AbortExpr) {k : LvExpr} (hk : IsLvVal k) :
    LvStep (.app (cps (.app a b)) k)
      (.app (cps a) (.lam (.app ((cps b).shift 1)
        (.lam (.app (.app (.var 1) (.var 0)) (k.shift 2)))))) := by
  have hb := LvStep.beta (body := .app ((cps a).shift 1)
    (.lam (.app ((cps b).shift 2) (.lam (.app (.app (.var 1) (.var 0)) (.var 2)))))) hk
  have hs1 : ((cps a).shift 1).subst (subst0Env k) = cps a := lv_subst_subst0_shift1 k (cps a)
  have hs2 : ((cps b).shift 2).subst (upLvSubst (subst0Env k)) = (cps b).shift 1 :=
    lv_subst_upN_shift_succ 1 k (cps b)
  have hk2 : upLvSubst (upLvSubst (subst0Env k)) 2 = k.shift 2 := by
    simp [upLvSubst, subst0Env, LvExpr.shift_add]
  have h1 : upLvSubst (upLvSubst (subst0Env k)) 1 = .var 1 := rfl
  have h0 : upLvSubst (upLvSubst (subst0Env k)) 0 = .var 0 := rfl
  simpa [cps, LvExpr.subst0, LvExpr.subst, hs1, hs2, hk2, h1, h0] using hb

/-- One β-step unfolding `cps (.succ a) k`. -/
private theorem cps_step_succ (a : AbortExpr) {k : LvExpr} (hk : IsLvVal k) :
    LvStep (.app (cps (.succ a)) k)
      (.app (cps a) (.lam (.app (k.shift 1) (.succ (.var 0))))) := by
  have hb := LvStep.beta (body := .app ((cps a).shift 1)
    (.lam (.app (.var 1) (.succ (.var 0))))) hk
  have hs1 : ((cps a).shift 1).subst (subst0Env k) = cps a := lv_subst_subst0_shift1 k (cps a)
  have hk1 : upLvSubst (subst0Env k) 1 = k.shift 1 := rfl
  have h0 : upLvSubst (subst0Env k) 0 = .var 0 := rfl
  simpa [cps, LvExpr.subst0, LvExpr.subst, hs1, hk1, h0] using hb

/-- One β-step unfolding `cps (.eqNat a b) k`. -/
private theorem cps_step_eqNat (a b : AbortExpr) {k : LvExpr} (hk : IsLvVal k) :
    LvStep (.app (cps (.eqNat a b)) k)
      (.app (cps a) (.lam (.app ((cps b).shift 1)
        (.lam (.app (k.shift 2) (.eqNat (.var 1) (.var 0))))))) := by
  have hb := LvStep.beta (body := .app ((cps a).shift 1)
    (.lam (.app ((cps b).shift 2) (.lam (.app (.var 2) (.eqNat (.var 1) (.var 0))))))) hk
  have hs1 : ((cps a).shift 1).subst (subst0Env k) = cps a := lv_subst_subst0_shift1 k (cps a)
  have hs2 : ((cps b).shift 2).subst (upLvSubst (subst0Env k)) = (cps b).shift 1 :=
    lv_subst_upN_shift_succ 1 k (cps b)
  have hk2 : upLvSubst (upLvSubst (subst0Env k)) 2 = k.shift 2 := by
    simp [upLvSubst, subst0Env, LvExpr.shift_add]
  have h1 : upLvSubst (upLvSubst (subst0Env k)) 1 = .var 1 := rfl
  have h0 : upLvSubst (upLvSubst (subst0Env k)) 0 = .var 0 := rfl
  simpa [cps, LvExpr.subst0, LvExpr.subst, hs1, hs2, hk2, h1, h0] using hb

/-- One β-step unfolding `cps (.ite c t f) k`. -/
private theorem cps_step_ite (c t f : AbortExpr) {k : LvExpr} (hk : IsLvVal k) :
    LvStep (.app (cps (.ite c t f)) k)
      (.app (cps c) (.lam (.ite (.var 0)
        (.app ((cps t).shift 1) (k.shift 1))
        (.app ((cps f).shift 1) (k.shift 1))))) := by
  have hb := LvStep.beta (body := .app ((cps c).shift 1)
    (.lam (.ite (.var 0) (.app ((cps t).shift 2) (.var 1)) (.app ((cps f).shift 2) (.var 1))))) hk
  have hs1 : ((cps c).shift 1).subst (subst0Env k) = cps c := lv_subst_subst0_shift1 k (cps c)
  have hs2 : ((cps t).shift 2).subst (upLvSubst (subst0Env k)) = (cps t).shift 1 :=
    lv_subst_upN_shift_succ 1 k (cps t)
  have hs3 : ((cps f).shift 2).subst (upLvSubst (subst0Env k)) = (cps f).shift 1 :=
    lv_subst_upN_shift_succ 1 k (cps f)
  have hk1 : upLvSubst (subst0Env k) 1 = k.shift 1 := rfl
  have h0 : upLvSubst (subst0Env k) 0 = .var 0 := rfl
  simpa [cps, LvExpr.subst0, LvExpr.subst, hs1, hs2, hs3, hk1, h0] using hb

/-- One β-step unfolding `cps (.abort a) k` (discarding `k` and installing `λv. v`). -/
private theorem cps_step_abort (a : AbortExpr) {k : LvExpr} (hk : IsLvVal k) :
    LvStep (.app (cps (.abort a)) k) (.app (cps a) (.lam (.var 0))) := by
  have hb := LvStep.beta (body := .app ((cps a).shift 1) (.lam (.var 0))) hk
  have hs1 : ((cps a).shift 1).subst (subst0Env k) = cps a := lv_subst_subst0_shift1 k (cps a)
  have h0 : upLvSubst (subst0Env k) 0 = .var 0 := rfl
  simpa [cps, LvExpr.subst0, LvExpr.subst, hs1, h0] using hb

/-- Administrative β-step for the `appL` continuation applied to a compiled value `v`. -/
private theorem cps_kappL_step (e₂ : AbortExpr) {v k : LvExpr} (hv : IsLvVal v) :
    LvStep (.app (.lam (.app ((cps e₂).shift 1)
      (.lam (.app (.app (.var 1) (.var 0)) (k.shift 2))))) v)
      (.app (cps e₂) (.lam (.app (.app (v.shift 1) (.var 0)) (k.shift 1)))) := by
  have hb := LvStep.beta (body := .app ((cps e₂).shift 1)
    (.lam (.app (.app (.var 1) (.var 0)) (k.shift 2)))) hv
  have hs1 : ((cps e₂).shift 1).subst (subst0Env v) = cps e₂ := lv_subst_subst0_shift1 v (cps e₂)
  have hs2 : (k.shift 2).subst (upLvSubst (subst0Env v)) = k.shift 1 :=
    lv_subst_upN_shift_succ 1 v k
  have hv1 : upLvSubst (subst0Env v) 1 = v.shift 1 := rfl
  have h0 : upLvSubst (subst0Env v) 0 = .var 0 := rfl
  simpa [LvExpr.subst0, LvExpr.subst, hs1, hs2, hv1, h0] using hb

/-- Administrative β-step for the `appR` continuation applied to a compiled value `u`. -/
private theorem cps_kappR_step {v u k : LvExpr} (hu : IsLvVal u) :
    LvStep (.app (.lam (.app (.app (v.shift 1) (.var 0)) (k.shift 1))) u)
      (.app (.app v u) k) := by
  have hb := LvStep.beta (body := .app (.app (v.shift 1) (.var 0)) (k.shift 1)) hu
  have hsv : (v.shift 1).subst (subst0Env u) = v := lv_subst_subst0_shift1 u v
  have hsk : (k.shift 1).subst (subst0Env u) = k := lv_subst_subst0_shift1 u k
  simpa [LvExpr.subst0, LvExpr.subst, subst0Env, hsv, hsk] using hb

/-- Administrative β-step for the `eqNatL` continuation applied to a compiled value `v`. -/
private theorem cps_keqNatL_step (e₂ : AbortExpr) {v k : LvExpr} (hv : IsLvVal v) :
    LvStep (.app (.lam (.app ((cps e₂).shift 1)
      (.lam (.app (k.shift 2) (.eqNat (.var 1) (.var 0)))))) v)
      (.app (cps e₂) (.lam (.app (k.shift 1) (.eqNat (v.shift 1) (.var 0))))) := by
  have hb := LvStep.beta (body := .app ((cps e₂).shift 1)
    (.lam (.app (k.shift 2) (.eqNat (.var 1) (.var 0))))) hv
  have hs1 : ((cps e₂).shift 1).subst (subst0Env v) = cps e₂ := lv_subst_subst0_shift1 v (cps e₂)
  have hs2 : (k.shift 2).subst (upLvSubst (subst0Env v)) = k.shift 1 :=
    lv_subst_upN_shift_succ 1 v k
  have hv1 : upLvSubst (subst0Env v) 1 = v.shift 1 := rfl
  have h0 : upLvSubst (subst0Env v) 0 = .var 0 := rfl
  simpa [LvExpr.subst0, LvExpr.subst, hs1, hs2, hv1, h0] using hb

/-- Evaluation-context focus lemma for CPS: `cps (E[e]) k ↦* cps e (cpsECtx E k)`. -/
theorem cps_plug_steps (E : AbortECtx) (e : AbortExpr) {k : LvExpr} (hk : IsLvVal k) :
    LvStepStar (.app (cps (E.plug e)) k) (.app (cps e) (cpsECtx E k)) := by
  induction E generalizing e k with
  | hole => exact .refl _
  | appL E e₂ ih =>
      exact .step (cps_step_app (E.plug e) e₂ hk) (ih e (by simp [IsLvVal]))
  | appR v₁ hv₁ E ih =>
      exact .step (cps_step_app v₁ (E.plug e) hk)
        (.step (cps_app_val_step hv₁ (by simp [IsLvVal]))
          (.step (cps_kappL_step (E.plug e) (isLvVal_cpsValOrVar hv₁))
            (ih e (by simp [IsLvVal]))))
  | succ E ih =>
      exact .step (cps_step_succ (E.plug e) hk) (ih e (by simp [IsLvVal]))
  | eqNatL E e₂ ih =>
      exact .step (cps_step_eqNat (E.plug e) e₂ hk) (ih e (by simp [IsLvVal]))
  | eqNatR v₁ hv₁ E ih =>
      exact .step (cps_step_eqNat v₁ (E.plug e) hk)
        (.step (cps_app_val_step hv₁ (by simp [IsLvVal]))
          (.step (cps_keqNatL_step (E.plug e) (isLvVal_cpsValOrVar hv₁))
            (ih e (by simp [IsLvVal]))))
  | iteC E t f ih =>
      exact .step (cps_step_ite (E.plug e) t f hk) (ih e (by simp [IsLvVal]))
  | abort E ih =>
      exact .step (cps_step_abort (E.plug e) hk) (ih e (by simp [IsLvVal]))

/-- Head-redex CPS join lemma: every `AbortHeadStep r r'` preserves `LvHalts` under any
continuation value `k`. -/
private theorem cps_headStep_halts_iff {r r' : AbortExpr} (hr : AbortHeadStep r r')
    {k : LvExpr} (hk : IsLvVal k) :
    LvHalts (.app (cps r) k) ↔ LvHalts (.app (cps r') k) := by
  cases hr with
  | @beta body v hv =>
      have h1 : LvStepStar (.app (cps (.app (.lam body) v)) k)
          (.app (cps (body.subst0 v)) k) := by
        refine .step (cps_step_app (.lam body) v hk) ?_
        refine .step (cps_app_val_step (by simp [IsAbortVal]) (by simp [IsLvVal])) ?_
        refine .step (cps_kappL_step v (by simp [cpsValOrVar, IsLvVal])) ?_
        refine .step (cps_app_val_step hv (by simp [IsLvVal])) ?_
        refine .step (cps_kappR_step (isLvVal_cpsValOrVar hv)) ?_
        have hsub : LvStep (.app (.app (.lam (cps body)) (cpsValOrVar v)) k)
            (.app (cps (body.subst0 v)) k) := by
          rw [← cps_subst0 hv]
          exact .appL (.beta (isLvVal_cpsValOrVar hv))
        exact .single hsub
      exact lvHalts_of_stepStar h1
  | @succNat n =>
      have h1 : LvStepStar (.app (cps (.succ (.nat n))) k) (.app k (.nat (n + 1))) := by
        refine .step (cps_step_succ (.nat n) hk) ?_
        refine .step (cps_app_val_step (by simp [IsAbortVal]) (by simp [IsLvVal])) ?_
        have hβ : LvStep (.app (.lam (.app (k.shift 1) (.succ (.var 0)))) (.nat n))
            (.app k (.succ (.nat n))) := by
          have hb := LvStep.beta (body := .app (k.shift 1) (.succ (.var 0)))
            (v := .nat n) (by simp [IsLvVal])
          simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb
        exact .step hβ (.single (.appR hk .succNat))
      have h2 : LvStep (.app (cps (.nat (n + 1))) k) (.app k (.nat (n + 1))) :=
        cps_app_val_step (v := .nat (n + 1)) (by simp [IsAbortVal]) hk
      exact (lvHalts_of_stepStar h1).trans (lvHalts_of_step h2).symm
  | @eqNatVal n m =>
      have h1 : LvStepStar (.app (cps (.eqNat (.nat n) (.nat m))) k)
          (.app k (.bool (n == m))) := by
        refine .step (cps_step_eqNat (.nat n) (.nat m) hk) ?_
        refine .step (cps_app_val_step (by simp [IsAbortVal]) (by simp [IsLvVal])) ?_
        refine .step (cps_keqNatL_step (.nat m) (by simp [cpsValOrVar, IsLvVal])) ?_
        refine .step (cps_app_val_step (by simp [IsAbortVal]) (by simp [IsLvVal])) ?_
        have hβ : LvStep (.app (.lam (.app (k.shift 1) (.eqNat ((LvExpr.nat n).shift 1) (.var 0))))
            (.nat m)) (.app k (.eqNat (.nat n) (.nat m))) := by
          have hb := LvStep.beta
            (body := .app (k.shift 1) (.eqNat ((LvExpr.nat n).shift 1) (.var 0)))
            (v := .nat m) (by simp [IsLvVal])
          have hkn : ((LvExpr.nat n).shift 1).subst (subst0Env (.nat m)) = .nat n := rfl
          simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1, hkn] using hb
        exact .step hβ (.single (.appR hk .eqNatVal))
      have h2 : LvStep (.app (cps (.bool (n == m))) k) (.app k (.bool (n == m))) :=
        cps_app_val_step (v := .bool (n == m)) (by simp [IsAbortVal]) hk
      exact (lvHalts_of_stepStar h1).trans (lvHalts_of_step h2).symm
  | iteTrue =>
      rename_i f
      have h1 : LvStepStar (.app (cps (.ite (.bool true) r' f)) k) (.app (cps r') k) := by
        refine .step (cps_step_ite (.bool true) r' f hk) ?_
        refine .step (cps_app_val_step (by simp [IsAbortVal]) (by simp [IsLvVal])) ?_
        have hβ : LvStep (.app (.lam (.ite (.var 0)
            (.app ((cps r').shift 1) (k.shift 1)) (.app ((cps f).shift 1) (k.shift 1))))
            (.bool true))
            (.ite (.bool true) (.app (cps r') k) (.app (cps f) k)) := by
          have hb := LvStep.beta (body := .ite (.var 0)
            (.app ((cps r').shift 1) (k.shift 1)) (.app ((cps f).shift 1) (k.shift 1)))
            (v := .bool true) (by simp [IsLvVal])
          simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb
        exact .step hβ (.single .iteTrue)
      exact lvHalts_of_stepStar h1
  | iteFalse =>
      rename_i t
      have h1 : LvStepStar (.app (cps (.ite (.bool false) t r')) k) (.app (cps r') k) := by
        refine .step (cps_step_ite (.bool false) t r' hk) ?_
        refine .step (cps_app_val_step (by simp [IsAbortVal]) (by simp [IsLvVal])) ?_
        have hβ : LvStep (.app (.lam (.ite (.var 0)
            (.app ((cps t).shift 1) (k.shift 1)) (.app ((cps r').shift 1) (k.shift 1))))
            (.bool false))
            (.ite (.bool false) (.app (cps t) k) (.app (cps r') k)) := by
          have hb := LvStep.beta (body := .ite (.var 0)
            (.app ((cps t).shift 1) (k.shift 1)) (.app ((cps r').shift 1) (k.shift 1)))
            (v := .bool false) (by simp [IsLvVal])
          simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb
        exact .step hβ (.single .iteFalse)
      exact lvHalts_of_stepStar h1

/-- Every single `L_abort` step preserves `LvHalts (runCPS _)`. -/
theorem abortStep_runCPS_halts_iff {e₁ e₂ : AbortExpr} (hs : AbortStep e₁ e₂) :
    LvHalts (runCPS e₁) ↔ LvHalts (runCPS e₂) := by
  have hid : IsLvVal (.lam (.var 0)) := by simp [IsLvVal]
  cases hs with
  | @head E r r' hr =>
      have h1 := lvHalts_of_stepStar (cps_plug_steps E r hid)
      have h2 := lvHalts_of_stepStar (cps_plug_steps E r' hid)
      have h3 := cps_headStep_halts_iff hr (isLvVal_cpsECtx E hid)
      exact (h1.trans h3).trans h2.symm
  | abort E _ =>
      have h1 := cps_plug_steps E (.abort e₂) hid
      have h2 := cps_step_abort e₂ (isLvVal_cpsECtx E hid)
      exact lvHalts_of_stepStar (h1.trans (.single h2))

/-- Forward CPS adequacy: if `e` halts in `L_abort`, then `runCPS e` halts in pure `L_v`. -/
theorem abortHalts_implies_lvHalts_runCPS {e : AbortExpr} (h : AbortHalts e) :
    LvHalts (runCPS e) := by
  obtain ⟨v, hstar, hv⟩ := h
  induction hstar with
  | refl v =>
      have h1 : LvStep (runCPS v) (.app (.lam (.var 0)) (cpsValOrVar v)) :=
        cps_app_val_step hv (by simp [IsLvVal])
      have h2 : LvStep (.app (.lam (.var 0)) (cpsValOrVar v)) (cpsValOrVar v) := by
        simpa [LvExpr.subst0, LvExpr.subst, subst0Env] using
          LvStep.beta (body := .var 0) (isLvVal_cpsValOrVar hv)
      exact ⟨cpsValOrVar v, .step h1 (.single h2), isLvVal_cpsValOrVar hv⟩
  | step hs _ ih =>
      exact (abortStep_runCPS_halts_iff hs).mpr (ih hv)

/-- Inside-out evaluation frame for `L_abort` (for clean stack-pushing in backward CPS adequacy). -/
private inductive AbortFrame : Type where
  | appL : AbortExpr → AbortFrame
  | appR : (v₁ : AbortExpr) → IsAbortVal v₁ → AbortFrame
  | succ : AbortFrame
  | eqNatL : AbortExpr → AbortFrame
  | eqNatR : (v₁ : AbortExpr) → IsAbortVal v₁ → AbortFrame
  | iteC : AbortExpr → AbortExpr → AbortFrame
  | abort : AbortFrame

/-- Plug an expression into a single `AbortFrame`. -/
private def AbortFrame.plug : AbortFrame → AbortExpr → AbortExpr
  | .appL e₂, e => .app e e₂
  | .appR v₁ _, e => .app v₁ e
  | .succ, e => .succ e
  | .eqNatL e₂, e => .eqNat e e₂
  | .eqNatR v₁ _, e => .eqNat v₁ e
  | .iteC t f, e => .ite e t f
  | .abort, e => .abort e

/-- Convert an inside-out stack of `AbortFrame`s into an `AbortECtx`. -/
private def abortStackToECtx : List AbortFrame → AbortECtx
  | [] => .hole
  | .appL e₂ :: fs => (abortStackToECtx fs).comp (.appL .hole e₂)
  | .appR v₁ hv₁ :: fs => (abortStackToECtx fs).comp (.appR v₁ hv₁ .hole)
  | .succ :: fs => (abortStackToECtx fs).comp (.succ .hole)
  | .eqNatL e₂ :: fs => (abortStackToECtx fs).comp (.eqNatL .hole e₂)
  | .eqNatR v₁ hv₁ :: fs => (abortStackToECtx fs).comp (.eqNatR v₁ hv₁ .hole)
  | .iteC t f :: fs => (abortStackToECtx fs).comp (.iteC .hole t f)
  | .abort :: fs => (abortStackToECtx fs).comp (.abort .hole)

/-- Plugging into `abortStackToECtx (F :: fs)` plugs `F` inside `fs`. -/
private theorem abortStackToECtx_cons_plug (F : AbortFrame) (fs : List AbortFrame) (e : AbortExpr) :
    (abortStackToECtx (F :: fs)).plug e = (abortStackToECtx fs).plug (F.plug e) := by
  cases F <;> simp [abortStackToECtx, AbortECtx.plug_comp, AbortECtx.plug, AbortFrame.plug]

/-- Compile an inside-out stack of `AbortFrame`s into an `L_v` continuation. -/
private def cpsStack : List AbortFrame → LvExpr
  | [] => .lam (.var 0)
  | .appL e₂ :: fs =>
      .lam (.app ((cps e₂).shift 1)
        (.lam (.app (.app (.var 1) (.var 0)) ((cpsStack fs).shift 2))))
  | .appR v₁ _ :: fs =>
      .lam (.app (.app ((cpsValOrVar v₁).shift 1) (.var 0)) ((cpsStack fs).shift 1))
  | .succ :: fs =>
      .lam (.app ((cpsStack fs).shift 1) (.succ (.var 0)))
  | .eqNatL e₂ :: fs =>
      .lam (.app ((cps e₂).shift 1)
        (.lam (.app ((cpsStack fs).shift 2) (.eqNat (.var 1) (.var 0)))))
  | .eqNatR v₁ _ :: fs =>
      .lam (.app ((cpsStack fs).shift 1) (.eqNat ((cpsValOrVar v₁).shift 1) (.var 0)))
  | .iteC t f :: fs =>
      .lam (.ite (.var 0)
        (.app ((cps t).shift 1) ((cpsStack fs).shift 1))
        (.app ((cps f).shift 1) ((cpsStack fs).shift 1)))
  | .abort :: _ =>
      .lam (.var 0)

/-- `cpsStack fs` is always a `λ`-value in `L_v`. -/
private theorem isLvVal_cpsStack (fs : List AbortFrame) : IsLvVal (cpsStack fs) := by
  cases fs with
  | nil => simp [cpsStack, IsLvVal]
  | cons F _ => cases F <;> simp [cpsStack, IsLvVal]

/-- Helper: an application `k arg` where `k` is a value and `arg` is stuck cannot step. -/
private theorem lvStep_app_stuck_arg {k arg u : LvExpr}
    (hk : IsLvVal k) (hnv : ¬ IsLvVal arg) (hns : ∀ x, ¬ LvStep arg x)
    (hs : LvStep (.app k arg) u) : False := by
  cases hs with
  | appL hs' => exact lvVal_no_step hk hs'
  | appR _ hs' => exact hns _ hs'
  | beta hv => exact hnv hv

/-- Helper: inverting a single deterministic step out of `LvStepsN N`. -/
private theorem lvStepsN_inv_step {N : Nat} {a b w : LvExpr}
    (hs : LvStep a b) (h : LvStepsN N a w) (hw : IsLvVal w) :
    ∃ M : Nat, N = M + 1 ∧ LvStepsN M b w := by
  cases h with
  | zero _ => exact False.elim (lvVal_no_step hw hs)
  | succ hs' hrest =>
      have heq := lvStep_det hs hs'
      subst heq
      exact ⟨_, rfl, hrest⟩

/-- Backward CPS adequacy via two-state strong induction on `L_v` step count `N`:
both focused expression states `cps e (cpsStack fs)` and value-return states
`(cpsStack fs) (cpsValOrVar v)` reflect termination back to `AbortHalts`. -/
private theorem cps_eval_bwd :
    ∀ N : Nat,
      (∀ (fs : List AbortFrame) (e : AbortExpr) (w : LvExpr),
        IsLvVal w → LvStepsN N (.app (cps e) (cpsStack fs)) w →
        AbortHalts ((abortStackToECtx fs).plug e)) ∧
      (∀ (fs : List AbortFrame) (v : AbortExpr) (w : LvExpr),
        IsAbortVal v → IsLvVal w →
        LvStepsN N (.app (cpsStack fs) (cpsValOrVar v)) w →
        AbortHalts ((abortStackToECtx fs).plug v)) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
      constructor
      · intro fs e w hw hsteps
        have hk : IsLvVal (cpsStack fs) := isLvVal_cpsStack fs
        cases e with
        | var i =>
            have hstep : LvStep (.app (cps (.var i)) (cpsStack fs))
                (.app (cpsStack fs) (.var i)) := by
              have hb := LvStep.beta (body := .app (.var 0) (.var (i + 1))) hk
              simpa [cps, LvExpr.subst0, LvExpr.subst, subst0Env] using hb
            obtain ⟨_, _, hrest⟩ := lvStepsN_inv_step hstep hsteps hw
            cases hrest with
            | zero _ => simp [IsLvVal] at hw
            | succ hs _ =>
                exact False.elim (lvStep_app_stuck_arg hk (by simp [IsLvVal])
                  (fun _ h => by cases h) hs)
        | unit =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
              (cps_app_val_step (v := .unit) (by simp [IsAbortVal]) hk) hsteps hw
            exact (ih M (by omega)).2 fs .unit w (by simp [IsAbortVal]) hw hrest
        | bool b =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
              (cps_app_val_step (v := .bool b) (by simp [IsAbortVal]) hk) hsteps hw
            exact (ih M (by omega)).2 fs (.bool b) w (by simp [IsAbortVal]) hw hrest
        | nat n =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
              (cps_app_val_step (v := .nat n) (by simp [IsAbortVal]) hk) hsteps hw
            exact (ih M (by omega)).2 fs (.nat n) w (by simp [IsAbortVal]) hw hrest
        | lam body =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
              (cps_app_val_step (v := .lam body) (by simp [IsAbortVal]) hk) hsteps hw
            exact (ih M (by omega)).2 fs (.lam body) w (by simp [IsAbortVal]) hw hrest
        | app a b =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step (cps_step_app a b hk) hsteps hw
            have h := (ih M (by omega)).1 (.appL b :: fs) a w hw hrest
            rwa [abortStackToECtx_cons_plug] at h
        | succ a =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step (cps_step_succ a hk) hsteps hw
            have h := (ih M (by omega)).1 (.succ :: fs) a w hw hrest
            rwa [abortStackToECtx_cons_plug] at h
        | eqNat a b =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step (cps_step_eqNat a b hk) hsteps hw
            have h := (ih M (by omega)).1 (.eqNatL b :: fs) a w hw hrest
            rwa [abortStackToECtx_cons_plug] at h
        | ite c t f =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step (cps_step_ite c t f hk) hsteps hw
            have h := (ih M (by omega)).1 (.iteC t f :: fs) c w hw hrest
            rwa [abortStackToECtx_cons_plug] at h
        | abort a =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step (cps_step_abort a hk) hsteps hw
            have h := (ih M (by omega)).1 (.abort :: fs) a w hw hrest
            rwa [abortStackToECtx_cons_plug] at h
      · intro fs v w hv hw hsteps
        have hv' : IsLvVal (cpsValOrVar v) := isLvVal_cpsValOrVar hv
        cases fs with
        | nil => exact ⟨v, .refl v, hv⟩
        | cons F fs' =>
            cases F with
            | appL e₂ =>
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
                  (cps_kappL_step e₂ hv') hsteps hw
                have h := (ih M (by omega)).1 (.appR v hv :: fs') e₂ w hw hrest
                rw [abortStackToECtx_cons_plug] at h ⊢
                exact h
            | appR v₁ hv₁ =>
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
                  (cps_kappR_step hv') hsteps hw
                cases v₁ with
                | lam body =>
                    have hβ : LvStep (.app (.app (.lam (cps body)) (cpsValOrVar v)) (cpsStack fs'))
                        (.app (cps (body.subst0 v)) (cpsStack fs')) := by
                      rw [← cps_subst0 hv]
                      exact .appL (.beta hv')
                    obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step hβ hrest hw
                    have h := (ih M₂ (by omega)).1 fs' (body.subst0 v) w hw hrest2
                    rw [abortStackToECtx_cons_plug]
                    exact (abortHalts_of_step (.head (abortStackToECtx fs') (.beta hv))).mpr h
                | unit | bool _ | nat _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | appL hs' =>
                            cases hs' with
                            | appL hs'' =>
                                exact False.elim
                                  (lvVal_no_step (by simp [cpsValOrVar, IsLvVal]) hs'')
                            | appR _ hs'' => exact False.elim (lvVal_no_step hv' hs'')
                        | appR hvv _ => simp [IsLvVal] at hvv
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
                    simp [IsAbortVal] at hv₁
            | succ =>
                have hk' : IsLvVal (cpsStack fs') := isLvVal_cpsStack fs'
                have hβ : LvStep
                    (.app (.lam (.app ((cpsStack fs').shift 1) (.succ (.var 0)))) (cpsValOrVar v))
                    (.app (cpsStack fs') (.succ (cpsValOrVar v))) := by
                  have hb := LvStep.beta
                    (body := .app ((cpsStack fs').shift 1) (.succ (.var 0))) hv'
                  simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step hβ hsteps hw
                cases v with
                | nat n =>
                    have hsn : LvStep (.app (cpsStack fs') (.succ (.nat n)))
                        (.app (cpsStack fs') (.nat (n + 1))) :=
                      .appR hk' .succNat
                    obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step hsn hrest hw
                    have h := (ih M₂ (by omega)).2 fs' (.nat (n + 1)) w
                      (by simp [IsAbortVal]) hw hrest2
                    rw [abortStackToECtx_cons_plug]
                    exact (abortHalts_of_step (.head (abortStackToECtx fs') .succNat)).mpr h
                | unit | bool _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        exact False.elim (lvStep_app_stuck_arg hk' (by simp [IsLvVal])
                          (fun _ h => by cases h with | succArg hs'' => exact lvVal_no_step hv' hs'')
                          hs)
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
                    simp [IsAbortVal] at hv
            | eqNatL e₂ =>
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step
                  (cps_keqNatL_step e₂ hv') hsteps hw
                have h := (ih M (by omega)).1 (.eqNatR v hv :: fs') e₂ w hw hrest
                rw [abortStackToECtx_cons_plug] at h ⊢
                exact h
            | eqNatR v₁ hv₁ =>
                have hk' : IsLvVal (cpsStack fs') := isLvVal_cpsStack fs'
                have hβ : LvStep
                    (.app (.lam (.app ((cpsStack fs').shift 1)
                      (.eqNat ((cpsValOrVar v₁).shift 1) (.var 0)))) (cpsValOrVar v))
                    (.app (cpsStack fs') (.eqNat (cpsValOrVar v₁) (cpsValOrVar v))) := by
                  have hb := LvStep.beta (body := .app ((cpsStack fs').shift 1)
                    (.eqNat ((cpsValOrVar v₁).shift 1) (.var 0))) hv'
                  simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step hβ hsteps hw
                cases v₁ with
                | nat n =>
                    cases v with
                    | nat m =>
                        have heq : LvStep (.app (cpsStack fs') (.eqNat (.nat n) (.nat m)))
                            (.app (cpsStack fs') (.bool (n == m))) :=
                          .appR hk' .eqNatVal
                        obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step heq hrest hw
                        have h := (ih M₂ (by omega)).2 fs' (.bool (n == m)) w
                          (by simp [IsAbortVal]) hw hrest2
                        rw [abortStackToECtx_cons_plug]
                        exact (abortHalts_of_step (.head (abortStackToECtx fs') .eqNatVal)).mpr h
                    | unit | bool _ | lam _ =>
                        cases hrest with
                        | zero _ => simp [IsLvVal] at hw
                        | succ hs _ =>
                            exact False.elim (lvStep_app_stuck_arg hk' (by simp [IsLvVal])
                              (fun _ h => by
                                cases h with
                                | eqNatL hs'' => exact lvVal_no_step (by simp [cpsValOrVar, IsLvVal]) hs''
                                | eqNatR _ hs'' => exact lvVal_no_step hv' hs'')
                              hs)
                    | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
                        simp [IsAbortVal] at hv
                | unit | bool _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        exact False.elim (lvStep_app_stuck_arg hk' (by simp [IsLvVal])
                          (fun _ h => by
                            cases h with
                            | eqNatL hs'' => exact lvVal_no_step (isLvVal_cpsValOrVar hv₁) hs''
                            | eqNatR _ hs'' => exact lvVal_no_step hv' hs'')
                          hs)
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
                    simp [IsAbortVal] at hv₁
            | iteC t f =>
                have hβ : LvStep (.app (.lam (.ite (.var 0)
                    (.app ((cps t).shift 1) ((cpsStack fs').shift 1))
                    (.app ((cps f).shift 1) ((cpsStack fs').shift 1)))) (cpsValOrVar v))
                    (.ite (cpsValOrVar v)
                      (.app (cps t) (cpsStack fs'))
                      (.app (cps f) (cpsStack fs'))) := by
                  have hb := LvStep.beta (body := .ite (.var 0)
                    (.app ((cps t).shift 1) ((cpsStack fs').shift 1))
                    (.app ((cps f).shift 1) ((cpsStack fs').shift 1))) hv'
                  simpa [LvExpr.subst0, LvExpr.subst, subst0Env, lv_subst_subst0_shift1] using hb
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_step hβ hsteps hw
                cases v with
                | bool b =>
                    cases b
                    · obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step .iteFalse hrest hw
                      have h := (ih M₂ (by omega)).1 fs' f w hw hrest2
                      rw [abortStackToECtx_cons_plug]
                      exact (abortHalts_of_step (.head (abortStackToECtx fs') .iteFalse)).mpr h
                    · obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step .iteTrue hrest hw
                      have h := (ih M₂ (by omega)).1 fs' t w hw hrest2
                      rw [abortStackToECtx_cons_plug]
                      exact (abortHalts_of_step (.head (abortStackToECtx fs') .iteTrue)).mpr h
                | unit | nat _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | iteCond hs' => exact False.elim (lvVal_no_step hv' hs')
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | abort _ =>
                    simp [IsAbortVal] at hv
            | abort =>
                rw [abortStackToECtx_cons_plug]
                exact ⟨v, .step (.abort (abortStackToECtx fs') hv) (.refl v), hv⟩

/-- **Global CPS Compilation Faithfulness (`cps_compilation_faithful`):**
The non-local control language `L_abort` compiles faithfully into pure `L_v` via global CPS
translation `runCPS`: `∀ e, AbortHalts e ↔ LvHalts (runCPS e)`. -/
theorem cps_compilation_faithful (e : AbortExpr) :
    AbortHalts e ↔ LvHalts (runCPS e) := by
  constructor
  · exact abortHalts_implies_lvHalts_runCPS
  · rintro ⟨w, hstar, hw⟩
    obtain ⟨N, hN⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    exact (cps_eval_bwd N).1 [] e w hw hN

/-- Separating pure `L_v` context demonstrating why global CPS escapes Theorem 3.14:
`C_cps_sep := [·] (λf. f (λ_. λ_. ()) (λx. x))` distinguishes `cps (embedAbort e_seq)` from
`cps (embedAbort e_bot)` inside pure `L_v` itself! -/
def C_cps_sep : LvCtx :=
  .appL .hole (.lam (.app (.app (.var 0) (.lam (.lam .unit))) (.lam (.var 0))))

/-- Kernel-verified `rfl` witness: `C_cps_sep[cps (embedAbort e_seq)]` halts to `()` in pure `L_v`. -/
theorem witness_cps_sep_e_seq :
    lvEvalFuel 20 (C_cps_sep.plug (cps (embedAbort e_seq))) = some .unit := rfl

/-- Iterated executable `L_v` stepper running `lvStep?` for `n` steps. -/
def lvStepsFuel : Nat → LvExpr → LvExpr
  | 0, e => e
  | n + 1, e =>
      match lvStep? e with
      | some e' => lvStepsFuel n e'
      | none => e

/-- Soundness of `lvStepsFuel`. -/
theorem lvStepsFuel_sound (n : Nat) (e : LvExpr) : LvStepStar e (lvStepsFuel n e) := by
  induction n generalizing e with
  | zero => exact .refl e
  | succ k ih =>
      simp only [lvStepsFuel]
      cases hs : lvStep? e with
      | none => exact .refl e
      | some e' => exact .step (lvStep?_sound hs) (ih e')

/-- `cps` is NOT a macro translation: it breaks `L_v`-observational equivalence of `e_seq` and
`e_bot` because it globally transforms `λ`-abstractions into continuation-passing functions. -/
theorem cps_breaks_base_obsEquiv :
    ¬ ObsEquiv LvLang (cps (embedAbort e_seq)) (cps (embedAbort e_bot)) := by
  intro heq
  have h1 : LvHalts (C_cps_sep.plug (cps (embedAbort e_seq))) :=
    lvHalts_of_evalFuel witness_cps_sep_e_seq
  have h2 : LvHalts (C_cps_sep.plug (cps (embedAbort e_bot))) := (heq C_cps_sep).mp h1
  have hbot : LvHalts (runCPS (embedAbort lvOmega)) := by
    have hst : lvStepsFuel 3 (C_cps_sep.plug (cps (embedAbort e_bot))) =
        runCPS (embedAbort lvOmega) := rfl
    have hstar : LvStepStar (C_cps_sep.plug (cps (embedAbort e_bot)))
        (runCPS (embedAbort lvOmega)) := by
      have h := lvStepsFuel_sound 3 (C_cps_sep.plug (cps (embedAbort e_bot)))
      rw [hst] at h
      exact h
    exact (lvHalts_of_stepStar hstar).mp h2
  have hω : AbortHalts (embedAbort lvOmega) := (cps_compilation_faithful _).mpr hbot
  exact lvOmega_not_halts ((evalLv_iff_evalLabort_on_pure lvOmega).mpr hω)

/-! ## Section 4: Global State-Passing Compilation of `L_state` into Pure `L_v` -/

/-- Global continuation-style state-passing translation from `L_state` into pure `L_v`:
every `e : StateExpr` translates to `λs. λk. ...` threading the natural cell `s` purely
functionally into continuation `k v s'`. -/
def sp : StateExpr → LvExpr
  | .var i => .lam (.lam (.app (.app (.var 0) (.var (i + 2))) (.var 1)))
  | .unit => .lam (.lam (.app (.app (.var 0) .unit) (.var 1)))
  | .bool b => .lam (.lam (.app (.app (.var 0) (.bool b)) (.var 1)))
  | .nat n => .lam (.lam (.app (.app (.var 0) (.nat n)) (.var 1)))
  | .lam body => .lam (.lam (.app (.app (.var 0) ((LvExpr.lam (sp body)).shift 2)) (.var 1)))
  | .app e₁ e₂ =>
      .lam (.lam (.app (.app ((sp e₁).shift 2) (.var 1))
        (.lam (.lam (.app (.app ((sp e₂).shift 4) (.var 0))
          (.lam (.lam (.app (.app (.app (.var 3) (.var 1)) (.var 0)) (.var 4)))))))))
  | .succ e =>
      .lam (.lam (.app (.app ((sp e).shift 2) (.var 1))
        (.lam (.lam (.app (.app (.var 2) (.succ (.var 1))) (.var 0))))))
  | .eqNat e₁ e₂ =>
      .lam (.lam (.app (.app ((sp e₁).shift 2) (.var 1))
        (.lam (.lam (.app (.app ((sp e₂).shift 4) (.var 0))
          (.lam (.lam (.app (.app (.var 4) (.eqNat (.var 3) (.var 1))) (.var 0)))))))))
  | .ite c t f =>
      .lam (.lam (.app (.app ((sp c).shift 2) (.var 1))
        (.lam (.lam (.ite (.var 1)
          (.app (.app ((sp t).shift 4) (.var 0)) (.var 2))
          (.app (.app ((sp f).shift 4) (.var 0)) (.var 2)))))))
  | .get => .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))
  | .set e =>
      .lam (.lam (.app (.app ((sp e).shift 2) (.var 1))
        (.lam (.lam (.ite (.eqNat (.var 1) (.var 1))
          (.app (.app (.var 2) .unit) (.var 1)) lvOmega)))))

/-- Value/variable projection of the state-passing translation. -/
def spValOrVar : StateExpr → LvExpr
  | .var i => .var i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (sp body)
  | _ => .unit

/-- Top-level state-passing runner executing `sp e` from initial cell `0` with final continuation
`λv. λ_. v`. -/
def runSP (e : StateExpr) : LvExpr :=
  .app (.app (sp e) (.nat 0)) (.lam (.lam (.var 1)))

/-- Predicate identifying an `L_state` value or variable. -/
def IsStateValOrVar : StateExpr → Prop
  | .var _ => True
  | .unit => True
  | .bool _ => True
  | .nat _ => True
  | .lam _ => True
  | _ => False

/-- Every `L_state` value compiles to an `L_v` value under `spValOrVar`. -/
theorem isLvVal_spValOrVar {v : StateExpr} (hv : IsStateVal v) :
    IsLvVal (spValOrVar v) := by
  cases v <;> simp [IsStateVal, spValOrVar, IsLvVal] at hv ⊢

/-- For any value or variable `v`, `sp v = λs. λk. k (spValOrVar v)[+2] s`. -/
theorem sp_eq_lam_valOrVar {v : StateExpr} (hv : IsStateValOrVar v) :
    sp v = .lam (.lam (.app (.app (.var 0) ((spValOrVar v).shift 2)) (.var 1))) := by
  cases v with
  | var _ | unit | bool _ | nat _ | lam _ => rfl
  | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ => simp [IsStateValOrVar] at hv

/-- `sp` commutes with variable renaming. -/
theorem sp_ren (r : Nat → Nat) (e : StateExpr) :
    (sp e).ren r = sp (e.ren r) := by
  induction e generalizing r with
  | var _ | unit | bool _ | nat _ | get => rfl
  | lam body ih =>
      simp only [sp, StateExpr.ren, LvExpr.ren, upRen]
      have h1 : ((LvExpr.lam (sp body)).shift 2).ren (upRen (upRen r)) =
          ((LvExpr.lam (sp body)).ren r).shift 2 := lv_ren_upRenN_shift 2 r _
      rw [h1]
      simp [LvExpr.ren, ih (upRen r)]
  | app a b iha ihb =>
      simp only [sp, StateExpr.ren, LvExpr.ren, upRen]
      have h1 : ((sp a).shift 2).ren (upRen (upRen r)) = ((sp a).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      have h2 : ((sp b).shift 4).ren (upRen (upRen (upRen (upRen r)))) =
          ((sp b).ren r).shift 4 := lv_ren_upRenN_shift 4 r _
      rw [h1, h2, iha r, ihb r]
  | succ a iha =>
      simp only [sp, StateExpr.ren, LvExpr.ren, upRen]
      have h1 : ((sp a).shift 2).ren (upRen (upRen r)) = ((sp a).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      rw [h1, iha r]
  | eqNat a b iha ihb =>
      simp only [sp, StateExpr.ren, LvExpr.ren, upRen]
      have h1 : ((sp a).shift 2).ren (upRen (upRen r)) = ((sp a).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      have h2 : ((sp b).shift 4).ren (upRen (upRen (upRen (upRen r)))) =
          ((sp b).ren r).shift 4 := lv_ren_upRenN_shift 4 r _
      rw [h1, h2, iha r, ihb r]
  | ite c t f ihc iht ihf =>
      simp only [sp, StateExpr.ren, LvExpr.ren, upRen]
      have h1 : ((sp c).shift 2).ren (upRen (upRen r)) = ((sp c).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      have h2 : ((sp t).shift 4).ren (upRen (upRen (upRen (upRen r)))) =
          ((sp t).ren r).shift 4 := lv_ren_upRenN_shift 4 r _
      have h3 : ((sp f).shift 4).ren (upRen (upRen (upRen (upRen r)))) =
          ((sp f).ren r).shift 4 := lv_ren_upRenN_shift 4 r _
      rw [h1, h2, h3, ihc r, iht r, ihf r]
  | set a iha =>
      simp only [sp, StateExpr.ren, LvExpr.ren, upRen, lvOmega_ren]
      have h1 : ((sp a).shift 2).ren (upRen (upRen r)) = ((sp a).ren r).shift 2 :=
        lv_ren_upRenN_shift 2 r _
      rw [h1, iha r]

/-- `spValOrVar` commutes with renaming on values and variables. -/
private theorem spValOrVar_ren (r : Nat → Nat) {v : StateExpr} (hv : IsStateValOrVar v) :
    (spValOrVar v).ren r = spValOrVar (v.ren r) := by
  cases v <;> simp [IsStateValOrVar, spValOrVar, StateExpr.ren, LvExpr.ren, sp_ren] at hv ⊢

/-- `sp` commutes with parallel CBV substitution. -/
theorem sp_subst {σ : Nat → StateExpr} (hσ : ∀ i, IsStateValOrVar (σ i)) (e : StateExpr) :
    (sp e).subst (fun i => spValOrVar (σ i)) = sp (e.subst σ) := by
  induction e generalizing σ with
  | var i =>
      simp only [sp, StateExpr.subst, LvExpr.subst, upLvSubst, LvExpr.shift_add]
      exact (sp_eq_lam_valOrVar (hσ i)).symm
  | unit | bool _ | nat _ | get => rfl
  | lam body ih =>
      simp only [sp, StateExpr.subst, LvExpr.subst]
      have h1 : ((LvExpr.lam (sp body)).shift 2).subst
          (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))) =
          ((LvExpr.lam (sp body)).subst (fun i => spValOrVar (σ i))).shift 2 :=
        LvExpr.subst_shiftN 2 (fun i => spValOrVar (σ i)) _
      rw [h1]
      have hup : upLvSubst (fun i => spValOrVar (σ i)) =
          fun i => spValOrVar (upStateSubst σ i) := by
        funext n
        cases n with
        | zero => rfl
        | succ k =>
            simp only [upLvSubst, upStateSubst, LvExpr.shift]
            exact spValOrVar_ren (fun i => i + 1) (hσ k)
      have hσ' : ∀ i, IsStateValOrVar (upStateSubst σ i) := by
        intro i
        cases i with
        | zero => trivial
        | succ k =>
            have hk := hσ k
            cases hsk : σ k <;> simp [upStateSubst, StateExpr.ren, IsStateValOrVar, hsk] at hk ⊢
      simp only [LvExpr.subst, hup, ih hσ']
      rfl
  | app a b iha ihb =>
      simp only [sp, StateExpr.subst, LvExpr.subst]
      have h1 : ((sp a).shift 2).subst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))) =
          ((sp a).subst (fun i => spValOrVar (σ i))).shift 2 := LvExpr.subst_shiftN 2 _ _
      have h2 : ((sp b).shift 4).subst
          (upLvSubst (upLvSubst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))))) =
          ((sp b).subst (fun i => spValOrVar (σ i))).shift 4 := LvExpr.subst_shiftN 4 _ _
      rw [h1, h2, iha hσ, ihb hσ]
      rfl
  | succ a iha =>
      simp only [sp, StateExpr.subst, LvExpr.subst]
      have h1 : ((sp a).shift 2).subst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))) =
          ((sp a).subst (fun i => spValOrVar (σ i))).shift 2 := LvExpr.subst_shiftN 2 _ _
      rw [h1, iha hσ]
      rfl
  | eqNat a b iha ihb =>
      simp only [sp, StateExpr.subst, LvExpr.subst]
      have h1 : ((sp a).shift 2).subst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))) =
          ((sp a).subst (fun i => spValOrVar (σ i))).shift 2 := LvExpr.subst_shiftN 2 _ _
      have h2 : ((sp b).shift 4).subst
          (upLvSubst (upLvSubst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))))) =
          ((sp b).subst (fun i => spValOrVar (σ i))).shift 4 := LvExpr.subst_shiftN 4 _ _
      rw [h1, h2, iha hσ, ihb hσ]
      rfl
  | ite c t f ihc iht ihf =>
      simp only [sp, StateExpr.subst, LvExpr.subst]
      have h1 : ((sp c).shift 2).subst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))) =
          ((sp c).subst (fun i => spValOrVar (σ i))).shift 2 := LvExpr.subst_shiftN 2 _ _
      have h2 : ((sp t).shift 4).subst
          (upLvSubst (upLvSubst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))))) =
          ((sp t).subst (fun i => spValOrVar (σ i))).shift 4 := LvExpr.subst_shiftN 4 _ _
      have h3 : ((sp f).shift 4).subst
          (upLvSubst (upLvSubst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))))) =
          ((sp f).subst (fun i => spValOrVar (σ i))).shift 4 := LvExpr.subst_shiftN 4 _ _
      rw [h1, h2, h3, ihc hσ, iht hσ, ihf hσ]
      rfl
  | set a iha =>
      simp only [sp, StateExpr.subst, LvExpr.subst, lvOmega_subst]
      have h1 : ((sp a).shift 2).subst (upLvSubst (upLvSubst (fun i => spValOrVar (σ i)))) =
          ((sp a).subst (fun i => spValOrVar (σ i))).shift 2 := LvExpr.subst_shiftN 2 _ _
      rw [h1, iha hσ]
      rfl

/-- `sp` commutes with `subst0` on `L_state` values. -/
theorem sp_subst0 {e v : StateExpr} (hv : IsStateVal v) :
    (sp e).subst0 (spValOrVar v) = sp (e.subst0 v) := by
  have hσ : ∀ i, IsStateValOrVar (stateSubst0Env v i) := by
    intro i
    cases i with
    | zero => cases v <;> simp [stateSubst0Env, IsStateVal, IsStateValOrVar] at hv ⊢
    | succ k => trivial
  have hfn : subst0Env (spValOrVar v) = fun i => spValOrVar (stateSubst0Env v i) := by
    funext i
    cases i <;> rfl
  simp only [LvExpr.subst0, StateExpr.subst0, hfn]
  exact sp_subst hσ e

/-- Helper: applying a 2-argument `λs. λk. body` to values `v₁` and `v₂` takes 2 steps. -/
private theorem lv_two_beta {body v₁ v₂ res : LvExpr}
    (hv₁ : IsLvVal v₁) (hv₂ : IsLvVal v₂)
    (heq : (body.subst (upLvSubst (subst0Env v₁))).subst0 v₂ = res) :
    LvStepsN 2 (.app (.app (.lam (.lam body)) v₁) v₂) res := by
  have h1 : LvStep (.app (.app (.lam (.lam body)) v₁) v₂)
      (.app (.lam (body.subst (upLvSubst (subst0Env v₁)))) v₂) :=
    .appL (.beta hv₁)
  have h2 : LvStep (.app (.lam (body.subst (upLvSubst (subst0Env v₁)))) v₂) res := by
    rw [← heq]
    exact .beta hv₂
  exact .succ h1 (.succ h2 (.zero res))

/-- Helper: inverting 2 deterministic steps out of `LvStepsN N`. -/
private theorem lvStepsN_inv_two {N : Nat} {a b w : LvExpr}
    (hs : LvStepsN 2 a b) (h : LvStepsN N a w) (hw : IsLvVal w) :
    ∃ M : Nat, N = M + 2 ∧ LvStepsN M b w := by
  cases hs with
  | succ h1 hs1 =>
      cases hs1 with
      | succ h2 hs2 =>
          cases hs2
          obtain ⟨M₁, rfl, hm1⟩ := lvStepsN_inv_step h1 h hw
          obtain ⟨M₂, rfl, hm2⟩ := lvStepsN_inv_step h2 hm1 hw
          exact ⟨M₂, rfl, hm2⟩

/-- Helper: shifting `.var n` by `1` yields `.var (n + 1)`. -/
private theorem lv_shift1_var (n : Nat) : (LvExpr.var n).shift 1 = .var (n + 1) := rfl

/-- Helper: shifting `.nat n` by `1` yields `.nat n`. -/
private theorem lv_shift1_nat (n : Nat) : (LvExpr.nat n).shift 1 = .nat n := rfl

/-- Helper: substituting `v₁` then `v₂` into a 2-shifted expression recovers it unchanged. -/
private theorem lv_subst2_shift2 (v₁ v₂ e : LvExpr) :
    ((e.shift 2).subst (upLvSubst (subst0Env v₁))).subst (subst0Env v₂) = e := by
  simpa [upLvSubstN, LvExpr.shift_zero] using lv_subst2_upN_shift 0 v₁ v₂ e

/-- Helper: substituting `v₁` then `v₂` under 2 binders into a 4-shifted expression yields shift 2. -/
private theorem lv_subst2_up2_shift4 (v₁ v₂ e : LvExpr) :
    ((e.shift 4).subst (upLvSubst (upLvSubst (upLvSubst (subst0Env v₁))))).subst
      (upLvSubst (upLvSubst (subst0Env v₂))) = e.shift 2 :=
  lv_subst2_upN_shift 2 v₁ v₂ e

/-- Helper: `(upLvSubst (subst0Env v₁) 1).subst (subst0Env v₂) = v₁`. -/
private theorem lv_subst2_var1 (v₁ v₂ : LvExpr) :
    (upLvSubst (subst0Env v₁) 1).subst (subst0Env v₂) = v₁ :=
  lv_subst_subst0_shift1 v₂ v₁

/-- Helper: substituting `v` then `nat s` into `.var 3` under 2 binders yields `v.shift 2`. -/
private theorem lv_subst2_up2_var3 (v : LvExpr) (s : Nat) :
    ((upLvSubst (upLvSubst (upLvSubst (subst0Env v))) 3).subst
      (upLvSubst (upLvSubst (subst0Env (.nat s))))) = v.shift 2 := by
  have h3 : upLvSubst (upLvSubst (upLvSubst (subst0Env v))) 3 = v.shift 3 := by
    simp [upLvSubst, subst0Env, LvExpr.shift_add]
  rw [h3]
  exact lv_subst_upN_shift_succ 2 (.nat s) v

/-- Two-step β-reduction for `sp v (nat s) k` when `v` is an `L_state` value. -/
private theorem sp_val_steps {v : StateExpr} (hv : IsStateVal v) (s : Nat)
    {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp v) (.nat s)) k) (.app (.app k (spValOrVar v)) (.nat s)) := by
  have hvov : IsStateValOrVar v := by
    cases v <;> simp [IsStateVal, IsStateValOrVar] at hv ⊢
  rw [sp_eq_lam_valOrVar hvov]
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
  rfl

/-- Two-step β-reduction for `sp .get (nat s) k`. -/
private theorem sp_get_steps (s : Nat) {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp .get) (.nat s)) k) (.app (.app k (.nat s)) (.nat s)) := by
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_var1]
  rfl

/-- Two-step β-reduction for `sp (.app a b) (nat s) k`. -/
private theorem sp_app_steps (a b : StateExpr) (s : Nat) {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp (.app a b)) (.nat s)) k)
      (.app (.app (sp a) (.nat s))
        (.lam (.lam (.app (.app ((sp b).shift 2) (.var 0))
          (.lam (.lam (.app (.app (.app (.var 3) (.var 1)) (.var 0)) (k.shift 4)))))))) := by
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_up2_shift4, lv_subst2_var1]
  simp only [upLvSubst, lv_shift1_var, LvExpr.subst, subst0Env, LvExpr.shift_add]

/-- Two-step β-reduction for `sp (.succ a) (nat s) k`. -/
private theorem sp_succ_steps (a : StateExpr) (s : Nat) {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp (.succ a)) (.nat s)) k)
      (.app (.app (sp a) (.nat s))
        (.lam (.lam (.app (.app (k.shift 2) (.succ (.var 1))) (.var 0))))) := by
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
  simp only [upLvSubst, lv_shift1_var, LvExpr.subst, subst0Env, LvExpr.shift_add]

/-- Two-step β-reduction for `sp (.eqNat a b) (nat s) k`. -/
private theorem sp_eqNat_steps (a b : StateExpr) (s : Nat) {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp (.eqNat a b)) (.nat s)) k)
      (.app (.app (sp a) (.nat s))
        (.lam (.lam (.app (.app ((sp b).shift 2) (.var 0))
          (.lam (.lam (.app (.app (k.shift 4) (.eqNat (.var 3) (.var 1))) (.var 0)))))))) := by
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_up2_shift4, lv_subst2_var1]
  simp only [upLvSubst, lv_shift1_var, LvExpr.subst, subst0Env, LvExpr.shift_add]

/-- Two-step β-reduction for `sp (.ite c t f) (nat s) k`. -/
private theorem sp_ite_steps (c t f : StateExpr) (s : Nat) {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp (.ite c t f)) (.nat s)) k)
      (.app (.app (sp c) (.nat s))
        (.lam (.lam (.ite (.var 1)
          (.app (.app ((sp t).shift 2) (.var 0)) (k.shift 2))
          (.app (.app ((sp f).shift 2) (.var 0)) (k.shift 2)))))) := by
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_up2_shift4, lv_subst2_var1]
  simp only [upLvSubst, lv_shift1_var, LvExpr.subst, subst0Env, LvExpr.shift_add]

/-- Two-step β-reduction for `sp (.set a) (nat s) k`. -/
private theorem sp_set_steps (a : StateExpr) (s : Nat) {k : LvExpr} (hk : IsLvVal k) :
    LvStepsN 2 (.app (.app (sp (.set a)) (.nat s)) k)
      (.app (.app (sp a) (.nat s))
        (.lam (.lam (.ite (.eqNat (.var 1) (.var 1))
          (.app (.app (k.shift 2) .unit) (.var 1)) lvOmega)))) := by
  refine lv_two_beta (by simp [IsLvVal]) hk ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1, lvOmega_subst]
  simp only [upLvSubst, lv_shift1_var, LvExpr.subst, subst0Env, LvExpr.shift_add]

/-- Two-step β-reduction for the `appL` state-passing continuation. -/
private theorem sp_kappL_steps (e₂ : StateExpr) {v k : LvExpr} (hv : IsLvVal v) (s : Nat) :
    LvStepsN 2 (.app (.app (.lam (.lam (.app (.app ((sp e₂).shift 2) (.var 0))
      (.lam (.lam (.app (.app (.app (.var 3) (.var 1)) (.var 0)) (k.shift 4))))))) v) (.nat s))
      (.app (.app (sp e₂) (.nat s))
        (.lam (.lam (.app (.app (.app (v.shift 2) (.var 1)) (.var 0)) (k.shift 2))))) := by
  refine lv_two_beta hv (by simp [IsLvVal]) ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_up2_shift4,
    lv_subst2_up2_var3]
  rfl

/-- Two-step β-reduction for the `appR` state-passing continuation. -/
private theorem sp_kappR_steps {v u k : LvExpr} (hu : IsLvVal u) (s : Nat) :
    LvStepsN 2 (.app (.app (.lam (.lam (.app (.app (.app (v.shift 2) (.var 1)) (.var 0))
      (k.shift 2)))) u) (.nat s))
      (.app (.app (.app v u) (.nat s)) k) := by
  refine lv_two_beta hu (by simp [IsLvVal]) ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
  rfl

/-- Two-step β-reduction for the `eqNatL` state-passing continuation. -/
private theorem sp_keqNatL_steps (e₂ : StateExpr) {v k : LvExpr} (hv : IsLvVal v) (s : Nat) :
    LvStepsN 2 (.app (.app (.lam (.lam (.app (.app ((sp e₂).shift 2) (.var 0))
      (.lam (.lam (.app (.app (k.shift 4) (.eqNat (.var 3) (.var 1))) (.var 0))))))) v) (.nat s))
      (.app (.app (sp e₂) (.nat s))
        (.lam (.lam (.app (.app (k.shift 2) (.eqNat (v.shift 2) (.var 1))) (.var 0))))) := by
  refine lv_two_beta hv (by simp [IsLvVal]) ?_
  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_up2_shift4,
    lv_subst2_up2_var3]
  rfl

/-- Every single `L_state` step preserves `LvHalts (.app (.app (sp _) (.nat _)) k)` for any
continuation value `k`. -/
theorem stateStep_sp_halts_iff {e₁ e₂ : StateExpr} {s₁ s₂ : Nat}
    (hs : StateStep e₁ s₁ e₂ s₂) :
    ∀ {k : LvExpr}, IsLvVal k →
      (LvHalts (.app (.app (sp e₁) (.nat s₁)) k) ↔ LvHalts (.app (.app (sp e₂) (.nat s₂)) k)) := by
  induction hs with
  | @appL e₁ e₁' e₂ s s' _ ih =>
      intro k hk
      have h1 := lvHalts_of_stepStar
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_app_steps e₁ e₂ s hk⟩)
      have h2 := lvHalts_of_stepStar
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_app_steps e₁' e₂ s' hk⟩)
      exact (h1.trans (ih (by simp [IsLvVal]))).trans h2.symm
  | @appR v₁ e₂ e₂' s s' hv₁ _ ih =>
      intro k hk
      have hl : LvStepStar (.app (.app (sp (.app v₁ e₂)) (.nat s)) k)
          (.app (.app (sp e₂) (.nat s))
            (.lam (.lam (.app (.app (.app ((spValOrVar v₁).shift 2) (.var 1)) (.var 0))
              (k.shift 2))))) :=
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_app_steps v₁ e₂ s hk⟩).trans
          ((lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_val_steps hv₁ s (by simp [IsLvVal])⟩).trans
            (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_kappL_steps e₂ (isLvVal_spValOrVar hv₁) s⟩))
      have hr : LvStepStar (.app (.app (sp (.app v₁ e₂')) (.nat s')) k)
          (.app (.app (sp e₂') (.nat s'))
            (.lam (.lam (.app (.app (.app ((spValOrVar v₁).shift 2) (.var 1)) (.var 0))
              (k.shift 2))))) :=
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_app_steps v₁ e₂' s' hk⟩).trans
          ((lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_val_steps hv₁ s' (by simp [IsLvVal])⟩).trans
            (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_kappL_steps e₂' (isLvVal_spValOrVar hv₁) s'⟩))
      exact ((lvHalts_of_stepStar hl).trans (ih (by simp [IsLvVal]))).trans
        (lvHalts_of_stepStar hr).symm
  | @beta body v s hv =>
      intro k hk
      have h1 : LvStepStar (.app (.app (sp (.app (.lam body) v)) (.nat s)) k)
          (.app (.app (sp (body.subst0 v)) (.nat s)) k) := by
        refine (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_app_steps (.lam body) v s hk⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .lam body) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_kappL_steps v (by simp [spValOrVar, IsLvVal]) s⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps hv s (by simp [IsLvVal])⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_kappR_steps (v := .lam (sp body)) (k := k) (isLvVal_spValOrVar hv) s⟩).trans ?_
        have hF : LvStep (.app (.app (.app (.lam (sp body)) (spValOrVar v)) (.nat s)) k)
            (.app (.app (sp (body.subst0 v)) (.nat s)) k) := by
          rw [← sp_subst0 hv]
          exact .appL (.appL (.beta (isLvVal_spValOrVar hv)))
        exact .single hF
      exact lvHalts_of_stepStar h1
  | @succArg e e' s s' _ ih =>
      intro k hk
      have h1 := lvHalts_of_stepStar (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_succ_steps e s hk⟩)
      have h2 := lvHalts_of_stepStar (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_succ_steps e' s' hk⟩)
      exact (h1.trans (ih (by simp [IsLvVal]))).trans h2.symm
  | @succNat n s =>
      intro k hk
      have h1 : LvStepStar (.app (.app (sp (.succ (.nat n))) (.nat s)) k)
          (.app (.app k (.nat (n + 1))) (.nat s)) := by
        refine (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_succ_steps (.nat n) s hk⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .nat n) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        have hC : LvStepsN 2
            (.app (.app (.lam (.lam (.app (.app (k.shift 2) (.succ (.var 1))) (.var 0))))
              (.nat n)) (.nat s))
            (.app (.app k (.succ (.nat n))) (.nat s)) := by
          refine lv_two_beta (by simp [IsLvVal]) (by simp [IsLvVal]) ?_
          simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
          rfl
        exact (lvStepStar_iff_exists_stepsN.mpr ⟨2, hC⟩).trans (.single (.appL (.appR hk .succNat)))
      have h2 := lvStepStar_iff_exists_stepsN.mpr
        ⟨2, sp_val_steps (v := .nat (n + 1)) (by simp [IsStateVal]) s hk⟩
      exact (lvHalts_of_stepStar h1).trans (lvHalts_of_stepStar h2).symm
  | @eqNatL e₁ e₁' e₂ s s' _ ih =>
      intro k hk
      have h1 := lvHalts_of_stepStar
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_eqNat_steps e₁ e₂ s hk⟩)
      have h2 := lvHalts_of_stepStar
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_eqNat_steps e₁' e₂ s' hk⟩)
      exact (h1.trans (ih (by simp [IsLvVal]))).trans h2.symm
  | @eqNatR v₁ e₂ e₂' s s' hv₁ _ ih =>
      intro k hk
      have hl : LvStepStar (.app (.app (sp (.eqNat v₁ e₂)) (.nat s)) k)
          (.app (.app (sp e₂) (.nat s))
            (.lam (.lam (.app (.app (k.shift 2) (.eqNat ((spValOrVar v₁).shift 2) (.var 1)))
              (.var 0))))) :=
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_eqNat_steps v₁ e₂ s hk⟩).trans
          ((lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_val_steps hv₁ s (by simp [IsLvVal])⟩).trans
            (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_keqNatL_steps e₂ (isLvVal_spValOrVar hv₁) s⟩))
      have hr : LvStepStar (.app (.app (sp (.eqNat v₁ e₂')) (.nat s')) k)
          (.app (.app (sp e₂') (.nat s'))
            (.lam (.lam (.app (.app (k.shift 2) (.eqNat ((spValOrVar v₁).shift 2) (.var 1)))
              (.var 0))))) :=
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_eqNat_steps v₁ e₂' s' hk⟩).trans
          ((lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_val_steps hv₁ s' (by simp [IsLvVal])⟩).trans
            (lvStepStar_iff_exists_stepsN.mpr
              ⟨2, sp_keqNatL_steps e₂' (isLvVal_spValOrVar hv₁) s'⟩))
      exact ((lvHalts_of_stepStar hl).trans (ih (by simp [IsLvVal]))).trans
        (lvHalts_of_stepStar hr).symm
  | @eqNatVal n m s =>
      intro k hk
      have h1 : LvStepStar (.app (.app (sp (.eqNat (.nat n) (.nat m))) (.nat s)) k)
          (.app (.app k (.bool (n == m))) (.nat s)) := by
        refine (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_eqNat_steps (.nat n) (.nat m) s hk⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .nat n) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_keqNatL_steps (.nat m) (by simp [spValOrVar, IsLvVal]) s⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .nat m) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        have hE : LvStepsN 2
            (.app (.app (.lam (.lam (.app (.app (k.shift 2)
              (.eqNat ((LvExpr.nat n).shift 2) (.var 1))) (.var 0)))) (.nat m)) (.nat s))
            (.app (.app k (.eqNat (.nat n) (.nat m))) (.nat s)) := by
          refine lv_two_beta (by simp [IsLvVal]) (by simp [IsLvVal]) ?_
          simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
          rfl
        exact (lvStepStar_iff_exists_stepsN.mpr ⟨2, hE⟩).trans (.single (.appL (.appR hk .eqNatVal)))
      have h2 := lvStepStar_iff_exists_stepsN.mpr
        ⟨2, sp_val_steps (v := .bool (n == m)) (by simp [IsStateVal]) s hk⟩
      exact (lvHalts_of_stepStar h1).trans (lvHalts_of_stepStar h2).symm
  | @iteCond c c' t f s s' _ ih =>
      intro k hk
      have h1 := lvHalts_of_stepStar
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_ite_steps c t f s hk⟩)
      have h2 := lvHalts_of_stepStar
        (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_ite_steps c' t f s' hk⟩)
      exact (h1.trans (ih (by simp [IsLvVal]))).trans h2.symm
  | @iteTrue t f s =>
      intro k hk
      have h1 : LvStepStar (.app (.app (sp (.ite (.bool true) t f)) (.nat s)) k)
          (.app (.app (sp t) (.nat s)) k) := by
        refine (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_ite_steps (.bool true) t f s hk⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .bool true) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        have hC : LvStepsN 2
            (.app (.app (.lam (.lam (.ite (.var 1)
              (.app (.app ((sp t).shift 2) (.var 0)) (k.shift 2))
              (.app (.app ((sp f).shift 2) (.var 0)) (k.shift 2))))) (.bool true)) (.nat s))
            (.ite (.bool true) (.app (.app (sp t) (.nat s)) k)
              (.app (.app (sp f) (.nat s)) k)) := by
          refine lv_two_beta (by simp [IsLvVal]) (by simp [IsLvVal]) ?_
          simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
          rfl
        exact (lvStepStar_iff_exists_stepsN.mpr ⟨2, hC⟩).trans (.single .iteTrue)
      exact lvHalts_of_stepStar h1
  | @iteFalse t f s =>
      intro k hk
      have h1 : LvStepStar (.app (.app (sp (.ite (.bool false) t f)) (.nat s)) k)
          (.app (.app (sp f) (.nat s)) k) := by
        refine (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_ite_steps (.bool false) t f s hk⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .bool false) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        have hC : LvStepsN 2
            (.app (.app (.lam (.lam (.ite (.var 1)
              (.app (.app ((sp t).shift 2) (.var 0)) (k.shift 2))
              (.app (.app ((sp f).shift 2) (.var 0)) (k.shift 2))))) (.bool false)) (.nat s))
            (.ite (.bool false) (.app (.app (sp t) (.nat s)) k)
              (.app (.app (sp f) (.nat s)) k)) := by
          refine lv_two_beta (by simp [IsLvVal]) (by simp [IsLvVal]) ?_
          simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
          rfl
        exact (lvStepStar_iff_exists_stepsN.mpr ⟨2, hC⟩).trans (.single .iteFalse)
      exact lvHalts_of_stepStar h1
  | @getCell s =>
      intro k hk
      have h1 := lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_get_steps s hk⟩
      have h2 := lvStepStar_iff_exists_stepsN.mpr
        ⟨2, sp_val_steps (v := .nat s) (by simp [IsStateVal]) s hk⟩
      exact (lvHalts_of_stepStar h1).trans (lvHalts_of_stepStar h2).symm
  | @setArg e e' s s' _ ih =>
      intro k hk
      have h1 := lvHalts_of_stepStar (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_set_steps e s hk⟩)
      have h2 := lvHalts_of_stepStar (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_set_steps e' s' hk⟩)
      exact (h1.trans (ih (by simp [IsLvVal]))).trans h2.symm
  | @setNat n s =>
      intro k hk
      have h1 : LvStepStar (.app (.app (sp (.set (.nat n))) (.nat s)) k)
          (.app (.app k .unit) (.nat n)) := by
        refine (lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_set_steps (.nat n) s hk⟩).trans ?_
        refine (lvStepStar_iff_exists_stepsN.mpr
          ⟨2, sp_val_steps (v := .nat n) (by simp [IsStateVal]) s (by simp [IsLvVal])⟩).trans ?_
        have hC : LvStepsN 2
            (.app (.app (.lam (.lam (.ite (.eqNat (.var 1) (.var 1))
              (.app (.app (k.shift 2) .unit) (.var 1)) lvOmega))) (.nat n)) (.nat s))
            (.ite (.eqNat (.nat n) (.nat n)) (.app (.app k .unit) (.nat n)) lvOmega) := by
          refine lv_two_beta (by simp [IsLvVal]) (by simp [IsLvVal]) ?_
          simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1, lvOmega_subst]
        have heq : LvStep (.ite (.eqNat (.nat n) (.nat n)) (.app (.app k .unit) (.nat n)) lvOmega)
            (.ite (.bool true) (.app (.app k .unit) (.nat n)) lvOmega) := by
          have hs := LvStep.iteCond (t := .app (.app k .unit) (.nat n)) (f := lvOmega)
            (LvStep.eqNatVal (n := n) (m := n))
          simpa using hs
        exact (lvStepStar_iff_exists_stepsN.mpr ⟨2, hC⟩).trans (.step heq (.single .iteTrue))
      have h2 := lvStepStar_iff_exists_stepsN.mpr
        ⟨2, sp_val_steps (v := .unit) (by simp [IsStateVal]) n hk⟩
      exact (lvHalts_of_stepStar h1).trans (lvHalts_of_stepStar h2).symm

/-- Forward state-passing adequacy: if `e` halts in `L_state`, then `runSP e` halts in pure `L_v`. -/
theorem stateHalts_implies_lvHalts_runSP {e : StateExpr} (h : StateHalts e) :
    LvHalts (runSP e) := by
  obtain ⟨v, sf, hstar, hv⟩ := h
  have htop : IsLvVal (.lam (.lam (.var 1))) := by simp [IsLvVal]
  have hgen : ∀ {e₁ v₁ : StateExpr} {s₁ s₂ : Nat},
      StateStepStar e₁ s₁ v₁ s₂ → IsStateVal v₁ →
      LvHalts (.app (.app (sp e₁) (.nat s₁)) (.lam (.lam (.var 1)))) := by
    intro e₁ v₁ s₁ s₂ hst hv₁
    induction hst with
    | refl v₁ s₁ =>
        have h1 := lvStepStar_iff_exists_stepsN.mpr ⟨2, sp_val_steps hv₁ s₁ htop⟩
        have h2 : LvStepsN 2 (.app (.app (.lam (.lam (.var 1))) (spValOrVar v₁)) (.nat s₁))
            (spValOrVar v₁) := by
          refine lv_two_beta (isLvVal_spValOrVar hv₁) (by simp [IsLvVal]) ?_
          simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_var1]
        exact ⟨spValOrVar v₁, h1.trans (lvStepStar_iff_exists_stepsN.mpr ⟨2, h2⟩),
          isLvVal_spValOrVar hv₁⟩
    | step hs _ ih =>
        exact (stateStep_sp_halts_iff hs htop).mpr (ih hv₁)
  exact hgen hstar hv

/-- Inside-out evaluation frame for `L_state` (for clean stack-pushing in backward SP adequacy). -/
private inductive StateFrame : Type where
  | appL : StateExpr → StateFrame
  | appR : (v₁ : StateExpr) → IsStateVal v₁ → StateFrame
  | succ : StateFrame
  | eqNatL : StateExpr → StateFrame
  | eqNatR : (v₁ : StateExpr) → IsStateVal v₁ → StateFrame
  | iteC : StateExpr → StateExpr → StateFrame
  | set : StateFrame

/-- Plug an expression into a single `StateFrame`. -/
private def StateFrame.plug : StateFrame → StateExpr → StateExpr
  | .appL e₂, e => .app e e₂
  | .appR v₁ _, e => .app v₁ e
  | .succ, e => .succ e
  | .eqNatL e₂, e => .eqNat e e₂
  | .eqNatR v₁ _, e => .eqNat v₁ e
  | .iteC t f, e => .ite e t f
  | .set, e => .set e

/-- Plug an expression into an inside-out stack of `StateFrame`s. -/
private def plugStateStack : List StateFrame → StateExpr → StateExpr
  | [], e => e
  | F :: fs, e => plugStateStack fs (F.plug e)

/-- Congruence of `StateStep` inside any `StateFrame` stack. -/
private theorem stateStep_in_stack (fs : List StateFrame) {e e' : StateExpr} {s s' : Nat}
    (hs : StateStep e s e' s') :
    StateStep (plugStateStack fs e) s (plugStateStack fs e') s' := by
  induction fs generalizing e e' with
  | nil => exact hs
  | cons F fs ih =>
      apply ih
      cases F with
      | appL _ => exact .appL hs
      | appR _ hv => exact .appR hv hs
      | succ => exact .succArg hs
      | eqNatL _ => exact .eqNatL hs
      | eqNatR _ hv => exact .eqNatR hv hs
      | iteC _ _ => exact .iteCond hs
      | set => exact .setArg hs

/-- Compile an inside-out stack of `StateFrame`s into an `L_v` state-passing continuation. -/
private def spStack : List StateFrame → LvExpr
  | [] => .lam (.lam (.var 1))
  | .appL e₂ :: fs =>
      .lam (.lam (.app (.app ((sp e₂).shift 2) (.var 0))
        (.lam (.lam (.app (.app (.app (.var 3) (.var 1)) (.var 0)) ((spStack fs).shift 4))))))
  | .appR v₁ _ :: fs =>
      .lam (.lam (.app (.app (.app ((spValOrVar v₁).shift 2) (.var 1)) (.var 0))
        ((spStack fs).shift 2)))
  | .succ :: fs =>
      .lam (.lam (.app (.app ((spStack fs).shift 2) (.succ (.var 1))) (.var 0)))
  | .eqNatL e₂ :: fs =>
      .lam (.lam (.app (.app ((sp e₂).shift 2) (.var 0))
        (.lam (.lam (.app (.app ((spStack fs).shift 4) (.eqNat (.var 3) (.var 1))) (.var 0))))))
  | .eqNatR v₁ _ :: fs =>
      .lam (.lam (.app (.app ((spStack fs).shift 2) (.eqNat ((spValOrVar v₁).shift 2) (.var 1)))
        (.var 0)))
  | .iteC t f :: fs =>
      .lam (.lam (.ite (.var 1)
        (.app (.app ((sp t).shift 2) (.var 0)) ((spStack fs).shift 2))
        (.app (.app ((sp f).shift 2) (.var 0)) ((spStack fs).shift 2))))
  | .set :: fs =>
      .lam (.lam (.ite (.eqNat (.var 1) (.var 1))
        (.app (.app ((spStack fs).shift 2) .unit) (.var 1)) lvOmega))

/-- `spStack fs` is always a `λ`-value in `L_v`. -/
private theorem isLvVal_spStack (fs : List StateFrame) : IsLvVal (spStack fs) := by
  cases fs with
  | nil => simp [spStack, IsLvVal]
  | cons F _ => cases F <;> simp [spStack, IsLvVal]

/-- Backward state-passing adequacy via two-state strong induction on `L_v` step count `N`. -/
private theorem sp_eval_bwd :
    ∀ N : Nat,
      (∀ (fs : List StateFrame) (s : Nat) (e : StateExpr) (w : LvExpr),
        IsLvVal w →
        LvStepsN N (.app (.app (sp e) (.nat s)) (spStack fs)) w →
        StateHaltsFrom (plugStateStack fs e) s) ∧
      (∀ (fs : List StateFrame) (s : Nat) (v : StateExpr) (w : LvExpr),
        IsStateVal v → IsLvVal w →
        LvStepsN N (.app (.app (spStack fs) (spValOrVar v)) (.nat s)) w →
        StateHaltsFrom (plugStateStack fs v) s) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
      constructor
      · intro fs s e w hw hsteps
        have hk : IsLvVal (spStack fs) := isLvVal_spStack fs
        cases e with
        | var i =>
            have h2 : LvStepsN 2 (.app (.app (sp (.var i)) (.nat s)) (spStack fs))
                (.app (.app (spStack fs) (.var i)) (.nat s)) := by
              refine lv_two_beta (by simp [IsLvVal]) hk ?_
              simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_var1]
              rfl
            obtain ⟨_, _, hrest⟩ := lvStepsN_inv_two h2 hsteps hw
            cases hrest with
            | zero _ => simp [IsLvVal] at hw
            | succ hs _ =>
                cases hs with
                | appL hs' =>
                    exact False.elim (lvStep_app_stuck_arg hk (by simp [IsLvVal])
                      (fun _ h => by cases h) hs')
                | appR hvv _ => simp [IsLvVal] at hvv
        | unit =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
              (sp_val_steps (v := .unit) (by simp [IsStateVal]) s hk) hsteps hw
            exact (ih M (by omega)).2 fs s .unit w (by simp [IsStateVal]) hw hrest
        | bool b =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
              (sp_val_steps (v := .bool b) (by simp [IsStateVal]) s hk) hsteps hw
            exact (ih M (by omega)).2 fs s (.bool b) w (by simp [IsStateVal]) hw hrest
        | nat n =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
              (sp_val_steps (v := .nat n) (by simp [IsStateVal]) s hk) hsteps hw
            exact (ih M (by omega)).2 fs s (.nat n) w (by simp [IsStateVal]) hw hrest
        | lam body =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
              (sp_val_steps (v := .lam body) (by simp [IsStateVal]) s hk) hsteps hw
            exact (ih M (by omega)).2 fs s (.lam body) w (by simp [IsStateVal]) hw hrest
        | app a b =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two (sp_app_steps a b s hk) hsteps hw
            exact (ih M (by omega)).1 (.appL b :: fs) s a w hw hrest
        | succ a =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two (sp_succ_steps a s hk) hsteps hw
            exact (ih M (by omega)).1 (.succ :: fs) s a w hw hrest
        | eqNat a b =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two (sp_eqNat_steps a b s hk) hsteps hw
            exact (ih M (by omega)).1 (.eqNatL b :: fs) s a w hw hrest
        | ite c t f =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two (sp_ite_steps c t f s hk) hsteps hw
            exact (ih M (by omega)).1 (.iteC t f :: fs) s c w hw hrest
        | get =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two (sp_get_steps s hk) hsteps hw
            have h := (ih M (by omega)).2 fs s (.nat s) w (by simp [IsStateVal]) hw hrest
            exact (stateHaltsFrom_of_step (stateStep_in_stack fs .getCell)).mpr h
        | set a =>
            obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two (sp_set_steps a s hk) hsteps hw
            exact (ih M (by omega)).1 (.set :: fs) s a w hw hrest
      · intro fs s v w hv hw hsteps
        have hv' : IsLvVal (spValOrVar v) := isLvVal_spValOrVar hv
        cases fs with
        | nil => exact ⟨v, s, .refl v s, hv⟩
        | cons F fs' =>
            cases F with
            | appL e₂ =>
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
                  (sp_kappL_steps e₂ hv' s) hsteps hw
                exact (ih M (by omega)).1 (.appR v hv :: fs') s e₂ w hw hrest
            | appR v₁ hv₁ =>
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
                  (sp_kappR_steps hv' s) hsteps hw
                cases v₁ with
                | lam body =>
                    have hβ : LvStep
                        (.app (.app (.app (.lam (sp body)) (spValOrVar v)) (.nat s)) (spStack fs'))
                        (.app (.app (sp (body.subst0 v)) (.nat s)) (spStack fs')) := by
                      rw [← sp_subst0 hv]
                      exact .appL (.appL (.beta hv'))
                    obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step hβ hrest hw
                    have h := (ih M₂ (by omega)).1 fs' s (body.subst0 v) w hw hrest2
                    exact (stateHaltsFrom_of_step (stateStep_in_stack fs' (.beta hv))).mpr h
                | unit | bool _ | nat _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | appL hs' =>
                            cases hs' with
                            | appL hs'' =>
                                cases hs'' with
                                | appL hs''' =>
                                    exact False.elim
                                      (lvVal_no_step (by simp [spValOrVar, IsLvVal]) hs''')
                                | appR _ hs''' => exact False.elim (lvVal_no_step hv' hs''')
                            | appR hvv _ => simp [IsLvVal] at hvv
                        | appR hvv _ => simp [IsLvVal] at hvv
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
                    simp [IsStateVal] at hv₁
            | succ =>
                have hk1 := isLvVal_spStack fs'
                have h2 : LvStepsN 2
                    (.app (.app (.lam (.lam (.app (.app ((spStack fs').shift 2)
                      (.succ (.var 1))) (.var 0)))) (spValOrVar v)) (.nat s))
                    (.app (.app (spStack fs') (.succ (spValOrVar v))) (.nat s)) := by
                  refine lv_two_beta hv' (by simp [IsLvVal]) ?_
                  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
                  rfl
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two h2 hsteps hw
                cases v with
                | nat n =>
                    have hsn : LvStep (.app (.app (spStack fs') (.succ (.nat n))) (.nat s))
                        (.app (.app (spStack fs') (.nat (n + 1))) (.nat s)) :=
                      .appL (.appR hk1 .succNat)
                    obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step hsn hrest hw
                    have h := (ih M₂ (by omega)).2 fs' s (.nat (n + 1)) w
                      (by simp [IsStateVal]) hw hrest2
                    exact (stateHaltsFrom_of_step (stateStep_in_stack fs' .succNat)).mpr h
                | unit | bool _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | appL hs' =>
                            exact False.elim (lvStep_app_stuck_arg hk1 (by simp [IsLvVal])
                              (fun _ h => by
                                cases h with | succArg hs''' => exact lvVal_no_step hv' hs''')
                              hs')
                        | appR hvv _ => simp [IsLvVal] at hvv
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
                    simp [IsStateVal] at hv
            | eqNatL e₂ =>
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two
                  (sp_keqNatL_steps e₂ hv' s) hsteps hw
                exact (ih M (by omega)).1 (.eqNatR v hv :: fs') s e₂ w hw hrest
            | eqNatR v₁ hv₁ =>
                have hk1 := isLvVal_spStack fs'
                have h2 : LvStepsN 2
                    (.app (.app (.lam (.lam (.app (.app ((spStack fs').shift 2)
                      (.eqNat ((spValOrVar v₁).shift 2) (.var 1))) (.var 0))))
                      (spValOrVar v)) (.nat s))
                    (.app (.app (spStack fs') (.eqNat (spValOrVar v₁) (spValOrVar v))) (.nat s)) := by
                  refine lv_two_beta hv' (by simp [IsLvVal]) ?_
                  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
                  rfl
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two h2 hsteps hw
                cases v₁ with
                | nat n =>
                    cases v with
                    | nat m =>
                        have heq : LvStep
                            (.app (.app (spStack fs') (.eqNat (.nat n) (.nat m))) (.nat s))
                            (.app (.app (spStack fs') (.bool (n == m))) (.nat s)) :=
                          .appL (.appR hk1 .eqNatVal)
                        obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step heq hrest hw
                        have h := (ih M₂ (by omega)).2 fs' s (.bool (n == m)) w
                          (by simp [IsStateVal]) hw hrest2
                        exact (stateHaltsFrom_of_step (stateStep_in_stack fs' .eqNatVal)).mpr h
                    | unit | bool _ | lam _ =>
                        cases hrest with
                        | zero _ => simp [IsLvVal] at hw
                        | succ hs _ =>
                            cases hs with
                            | appL hs' =>
                                exact False.elim (lvStep_app_stuck_arg hk1 (by simp [IsLvVal])
                                  (fun _ h => by
                                    cases h with
                                    | eqNatL hs''' =>
                                        exact lvVal_no_step (by simp [spValOrVar, IsLvVal]) hs'''
                                    | eqNatR _ hs''' => exact lvVal_no_step hv' hs''')
                                  hs')
                            | appR hvv _ => simp [IsLvVal] at hvv
                    | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
                        simp [IsStateVal] at hv
                | unit | bool _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | appL hs' =>
                            exact False.elim (lvStep_app_stuck_arg hk1 (by simp [IsLvVal])
                              (fun _ h => by
                                cases h with
                                | eqNatL hs''' =>
                                    exact lvVal_no_step (isLvVal_spValOrVar hv₁) hs'''
                                | eqNatR _ hs''' => exact lvVal_no_step hv' hs''')
                              hs')
                        | appR hvv _ => simp [IsLvVal] at hvv
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
                    simp [IsStateVal] at hv₁
            | iteC t f =>
                have h2 : LvStepsN 2
                    (.app (.app (.lam (.lam (.ite (.var 1)
                      (.app (.app ((sp t).shift 2) (.var 0)) ((spStack fs').shift 2))
                      (.app (.app ((sp f).shift 2) (.var 0)) ((spStack fs').shift 2)))))
                      (spValOrVar v)) (.nat s))
                    (.ite (spValOrVar v)
                      (.app (.app (sp t) (.nat s)) (spStack fs'))
                      (.app (.app (sp f) (.nat s)) (spStack fs'))) := by
                  refine lv_two_beta hv' (by simp [IsLvVal]) ?_
                  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1]
                  rfl
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two h2 hsteps hw
                cases v with
                | bool b =>
                    cases b
                    · obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step .iteFalse hrest hw
                      have h := (ih M₂ (by omega)).1 fs' s f w hw hrest2
                      exact (stateHaltsFrom_of_step (stateStep_in_stack fs' .iteFalse)).mpr h
                    · obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step .iteTrue hrest hw
                      have h := (ih M₂ (by omega)).1 fs' s t w hw hrest2
                      exact (stateHaltsFrom_of_step (stateStep_in_stack fs' .iteTrue)).mpr h
                | unit | nat _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | iteCond hs' => exact False.elim (lvVal_no_step hv' hs')
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
                    simp [IsStateVal] at hv
            | set =>
                have h2 : LvStepsN 2
                    (.app (.app (.lam (.lam (.ite (.eqNat (.var 1) (.var 1))
                      (.app (.app ((spStack fs').shift 2) .unit) (.var 1)) lvOmega)))
                      (spValOrVar v)) (.nat s))
                    (.ite (.eqNat (spValOrVar v) (spValOrVar v))
                      (.app (.app (spStack fs') .unit) (spValOrVar v)) lvOmega) := by
                  refine lv_two_beta hv' (by simp [IsLvVal]) ?_
                  simp only [LvExpr.subst0, LvExpr.subst, lv_subst2_shift2, lv_subst2_var1,
                    lvOmega_subst]
                obtain ⟨M, rfl, hrest⟩ := lvStepsN_inv_two h2 hsteps hw
                cases v with
                | nat n =>
                    have heq : LvStep (.ite (.eqNat (.nat n) (.nat n))
                        (.app (.app (spStack fs') .unit) (.nat n)) lvOmega)
                        (.ite (.bool true)
                          (.app (.app (spStack fs') .unit) (.nat n)) lvOmega) := by
                      have hs := LvStep.iteCond
                        (t := .app (.app (spStack fs') .unit) (.nat n))
                        (f := lvOmega) (LvStep.eqNatVal (n := n) (m := n))
                      simpa using hs
                    obtain ⟨M₂, rfl, hrest2⟩ := lvStepsN_inv_step heq hrest hw
                    obtain ⟨M₃, rfl, hrest3⟩ := lvStepsN_inv_step .iteTrue hrest2 hw
                    have h := (ih M₃ (by omega)).2 fs' n .unit w (by simp [IsStateVal]) hw hrest3
                    exact (stateHaltsFrom_of_step (stateStep_in_stack fs' .setNat)).mpr h
                | unit | bool _ | lam _ =>
                    cases hrest with
                    | zero _ => simp [IsLvVal] at hw
                    | succ hs _ =>
                        cases hs with
                        | iteCond hs' =>
                            cases hs' with
                            | eqNatL hs'' => exact False.elim (lvVal_no_step hv' hs'')
                            | eqNatR _ hs'' => exact False.elim (lvVal_no_step hv' hs'')
                | var _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ | get | set _ =>
                    simp [IsStateVal] at hv

/-- **Global State-Passing Compilation Faithfulness (`sp_compilation_faithful`):**
The mutable-state language `L_state` compiles faithfully into pure `L_v` via global
state-passing translation `runSP`: `∀ e, StateHalts e ↔ LvHalts (runSP e)`. -/
theorem sp_compilation_faithful (e : StateExpr) :
    StateHalts e ↔ LvHalts (runSP e) := by
  constructor
  · exact stateHalts_implies_lvHalts_runSP
  · rintro ⟨w, hstar, hw⟩
    obtain ⟨N, hN⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    exact (sp_eval_bwd N).1 [] 0 e w hw hN

/-- **Sharpness Contrast (`felleisen91_global_compilation_contrast`):**
Pinpoints Felleisen's exact distinction between **local macro-expressibility** and **global
Turing-equivalent compilation**:
1. Syntactic sugar (`let`, `and`, `or`) IS strictly macro-expressible in pure `L_v`
   (`Nonempty (MacroEliminable sugarExt)`).
2. Non-local control (`L_abort`) is NOT macro-expressible in `L_v` (even with multi-hole macros),
   YET globally CPS-compiles into pure `L_v` (`∀ e, AbortHalts e ↔ LvHalts (runCPS e)`), escaping
   Theorem 3.14 by breaking base observational equivalence (`cps_breaks_base_obsEquiv`).
3. Mutable state (`L_state`) is NOT macro-expressible in `L_v` (even with multi-hole macros),
   YET globally state-passing compiles into pure `L_v` (`∀ e, StateHalts e ↔ LvHalts (runSP e)`). -/
theorem felleisen91_global_compilation_contrast :
    Nonempty (MacroEliminable sugarExt) ∧
    (¬ Nonempty (MultiHoleMacroEliminable abortExt) ∧
      (∀ e : AbortExpr, AbortHalts e ↔ LvHalts (runCPS e)) ∧
      ¬ ObsEquiv LvLang (cps (embedAbort e_seq)) (cps (embedAbort e_bot))) ∧
    (¬ Nonempty (MultiHoleMacroEliminable stateExt) ∧
      (∀ e : StateExpr, StateHalts e ↔ LvHalts (runSP e))) :=
  ⟨⟨sugar_macro_eliminable⟩,
   ⟨felleisen91_abort_not_macro_expressible.2.2,
    cps_compilation_faithful,
    cps_breaks_base_obsEquiv⟩,
   ⟨felleisen91_state_not_macro_expressible.2.2,
    sp_compilation_faithful⟩⟩

/-! ## Section 5: Kernel-Verified Concrete Witnesses (`rfl`) -/

/-- Sample `L_sugar` program exercising `let`, short-circuiting `and`, and short-circuiting `or`:
`let x = (false || true) in (x && (eqNat (succ 1) 2))`. -/
def sampleSugarProg : SugarExpr :=
  .slet (.sor (.bool false) (.bool true))
    (.sand (.var 0) (.eqNat (.succ (.nat 1)) (.nat 2)))

/-- Kernel-verified `rfl` witness: desugaring `sampleSugarProg` evaluates to `true` in `L_v`. -/
theorem witness_sugar_desugar_eval :
    lvEvalFuel 10 (desugar sampleSugarProg) = some (.bool true) := rfl

/-- Kernel-verified `rfl` witness: `runCPS (C_abort[e_seq])` evaluates to `()` in pure `L_v`. -/
theorem witness_runCPS_abort_sep :
    lvEvalFuel 40 (runCPS (C_abort.plug (embedAbort e_seq))) = some .unit := rfl

/-- Kernel-verified `rfl` witness: `runSP (set 5 ; get)` evaluates to `5` in pure `L_v`. -/
theorem witness_runSP_state_seq :
    lvEvalFuel 40 (runSP (stateSeq (.set (.nat 5)) .get)) = some (.nat 5) := rfl

/-- Combined bundle of kernel-verified `rfl` witnesses across sugar desugaring, `L_abort`
separation, `L_state` separation, and global CPS / state-passing compilation. -/
theorem felleisen91_kernel_witnesses :
    lvEvalFuel 10 (desugar sampleSugarProg) = some (.bool true) ∧
    abortEvalFuel 10 (C_abort.plug (embedAbort e_seq)) = some .unit ∧
    abortStep? (C_abort.plug (embedAbort e_bot)) = some (embedAbort lvOmega) ∧
    stateEvalFuel 30 (C_state.plug (embedState e_once)) 0 = some (.unit, 1) ∧
    stateStepsFuel 27 (C_state.plug (embedState e_twice_eq)) 0 = (embedState lvOmega, 2) ∧
    lvEvalFuel 40 (runCPS (C_abort.plug (embedAbort e_seq))) = some .unit ∧
    lvEvalFuel 40 (runSP (stateSeq (.set (.nat 5)) .get)) = some (.nat 5) :=
  ⟨witness_sugar_desugar_eval,
   witness_abort_e_seq_eval,
   witness_abort_e_bot_step,
   witness_state_e_once_eval,
   witness_state_e_twice_eq_steps,
   witness_runCPS_abort_sep,
   witness_runSP_state_seq⟩

end PNP.Felleisen91ControlAndStateSeparationTheorem
