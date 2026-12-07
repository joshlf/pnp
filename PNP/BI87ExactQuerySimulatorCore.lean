/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.BI87FiniteConditionsAndGenericForcingCore
import PNP.BI87OracleTermTableCombinators

/-!
# Blum & Impagliazzo (1987): Fuel-Threaded Fail-Closed Exact Query Simulator

This module compiles any syntactic `OracleTerm` into an oracle-free fuel-threaded exact simulator
`evalExactTerm` that evaluates the term against a finite binary query-answer table stored in `ctx`:

- **Exact Soundness and Completeness (`evalTerm_evalExactTerm`, `evalExactTerm_sound`):**
  For any table `s` matching an oracle `H` (`∀ p ∈ decodeTable s, H p.1 = p.2`), `evalExactTerm e`
  produces `.ok (encodeExactOut st (1^rem))` within polynomial fuel whenever every oracle query
  issued during `evalTerm H f userCtx env e` lies in `decodeTable s`, and never produces `.ok _`
  at any fuel (`NeverOk`) whenever any query misses `decodeTable s`.
-/

set_option autoImplicit false

namespace PNP.BI87ExactQuerySimulatorCore

open PNP.BI87FiniteConditionsAndGenericForcingCore PNP.BI87OracleTermTableCombinators

/-! ## Section 1: Fuel-Threaded Fail-Closed Exact Query Simulator (`evalExactTerm`) -/

/-- Encoding of an exact `(EvalOutcome, remFuel)` pair as a `Word`:
- `.ok w` with remaining fuel `rem` encodes as `encPair rem (true :: w)` (non-empty, non-empty `decSnd`),
- `.failed` with remaining fuel `rem` encodes as `encPair rem []` (non-empty, empty `decSnd`),
- `.timeout` encodes as `[]` (empty). -/
def encodeExactOut : EvalOutcome → Word → Word
  | .ok w, rem => encPair rem (true :: w)
  | .failed, rem => encPair rem []
  | .timeout, _ => []

/-- Wrap a remaining-fuel expression and value expression into `encPair rem (true :: val)`. -/
def exactWrapOk (remExpr valExpr : OracleTerm) : OracleTerm :=
  .call2 remExpr (.consBit true valExpr) encPairTerm

/-- Decrement `var 0` (`remFuel`) if non-empty, returning `[]` (`.timeout`) on empty `var 0`. -/
def withDecFuel (body : OracleTerm) : OracleTerm :=
  .ite (.var 0) (.letIn (.tailWord (.var 0)) body) (.constWord [])

/-- Monadic bind over `encodeExactOut`: propagates `.failed` (table miss), `.ok []` (timeout),
and `.ok (encPair r [])` (user-fail), and binds `var 0 = v₁`, `var 1 = r₁` on user `.ok v₁`. -/
def exactBind (e₁ k : OracleTerm) : OracleTerm :=
  .letIn e₁
    (.ite (.var 0)
      (.letIn (.call1 (.var 0) decSndTerm)
        (.ite (.var 0)
          (.letIn (.call1 (.var 1) decFstTerm)
            (.letIn (.tailWord (.var 1)) k))
          (.var 1)))
      (.constWord []))

private def idxDrop1 : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

private def idxUseRem1 : Nat → Nat
  | 0 => 1
  | n + 1 => n + 6

private def idxUseRem2 : Nat → Nat
  | 0 => 1
  | n + 1 => n + 10

private def idxLetIn : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 6

private def idxCatch : Nat → Nat
  | 0 => 0
  | n + 1 => n + 5

private def idxCall2 : Nat → Nat
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | n + 3 => n + 4

private def idxIterS1 : Nat → Nat
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | n + 3 => n + 22

private def idxIterS2 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | n + 3 => n + 26

/-- Single-step body of the simulated `iter2` loop inside `evalExactTerm`. -/
private def exactIterStep (ts₁ ts₂ : OracleTerm) : OracleTerm :=
  .ite (.var 1)
    (.letIn (.call1 (.var 1) decSndTerm)
      (.ite (.var 0)
        (.letIn (.call1 (.var 2) decFstTerm)
          (.ite (.var 0)
            (.letIn (.tailWord (.var 0))
              (.letIn (.tailWord (.var 2))
                (.letIn (.call1 (.var 0) decSndTerm)
                  (.letIn (.call1 (.var 1) decFstTerm)
                    (exactBind (reindexEnv idxIterS1 ts₁)
                      (exactBind (reindexEnv idxIterS2 ts₂)
                        (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm))))))))
            (.constWord [])))
        (.var 2)))
    (.constWord [])

/-- Fuel-threaded fail-closed oracle-free exact simulator of any `OracleTerm`:
given `ctx = encPair userCtx tableWord` and `env = remFuel :: origEnv`, evaluates `e` for
exactly `remFuel.length` steps using `decodeTable tableWord` as the oracle, returning
`.ok (encodeExactOut st outFuel)` if every queried word is in `decodeTable tableWord` and
aborting uncatchably with `.failed` on any missing query. -/
def evalExactTerm : OracleTerm → OracleTerm
  | .var i => withDecFuel (exactWrapOk (.var 0) (.var (i + 2)))
  | .ctx => withDecFuel (exactWrapOk (.var 0) (.call1 .ctx decFstTerm))
  | .constWord w => withDecFuel (exactWrapOk (.var 0) (.constWord w))
  | .fail => withDecFuel (.call2 (.var 0) (.constWord []) encPairTerm)
  | .consBit b e =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm e))
        (exactWrapOk (.var 1) (.consBit b (.var 0))))
  | .headBit e =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm e))
        (exactWrapOk (.var 1) (.headBit (.var 0))))
  | .tailWord e =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm e))
        (exactWrapOk (.var 1) (.tailWord (.var 0))))
  | .eqWord e₁ e₂ =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm e₁))
        (exactBind (reindexEnv idxUseRem1 (evalExactTerm e₂))
          (exactWrapOk (.var 1) (.eqWord (.var 4) (.var 0)))))
  | .ite c t e =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm c))
        (.ite (.var 0)
          (reindexEnv idxUseRem1 (evalExactTerm t))
          (reindexEnv idxUseRem1 (evalExactTerm e))))
  | .letIn v b =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm v))
        (reindexEnv idxLetIn (evalExactTerm b)))
  | .withCtx c b =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm c))
        (.withCtx (.call2 (.var 0) (.call1 .ctx decSndTerm) encPairTerm)
          (reindexEnv idxUseRem1 (evalExactTerm b))))
  | .query q =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm q))
        (.letIn (.withCtx (.call1 .ctx decSndTerm) (.call1 (.var 0) lookupTableRawTerm))
          (.ite (.var 0)
            (exactWrapOk (.var 2) (.eqWord (.var 0) (.constWord [true, true])))
            .fail)))
  | .call2 a b body =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm a))
        (exactBind (reindexEnv idxUseRem1 (evalExactTerm b))
          (.call2 (.var 1) (.call2 (.var 4) (.var 0) encPairTerm)
            (.letIn (.call1 (.var 1) decSndTerm)
              (.letIn (.call1 (.var 2) decFstTerm)
                (reindexEnv idxCall2 (evalExactTerm body)))))))
  | .iter2 cnt i₁ i₂ s₁ s₂ =>
      withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm cnt))
        (exactBind (reindexEnv idxUseRem1 (evalExactTerm i₁))
          (exactBind (reindexEnv idxUseRem2 (evalExactTerm i₂))
            (exactBind
              (.iter2 (.var 8) (.constWord [])
                (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm))
                (.constWord [])
                (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)))
              (exactWrapOk (.var 1) (.call1 (.var 0) decSndTerm))))))
  | .catchFail e₁ e₂ =>
      withDecFuel (.letIn (reindexEnv idxDrop1 (evalExactTerm e₁))
        (.ite (.var 0)
          (.letIn (.call1 (.var 0) decSndTerm)
            (.ite (.var 0) (.var 1)
              (.letIn (.call1 (.var 1) decFstTerm)
                (reindexEnv idxCatch (evalExactTerm e₂)))))
          (.constWord [])))

/-- `evalExactTerm e` is always oracle-free. -/
theorem isOracleFree_evalExactTerm (e : OracleTerm) : (evalExactTerm e).isOracleFree = true := by
  induction e with
  | var _ | constWord _ | fail =>
    simp [evalExactTerm, withDecFuel, exactWrapOk, OracleTerm.isOracleFree, isOracleFree_encPairTerm]
  | ctx =>
    simp [evalExactTerm, withDecFuel, exactWrapOk, OracleTerm.call1, OracleTerm.isOracleFree,
      isOracleFree_encPairTerm, isOracleFree_decFstTerm]
  | consBit _ e ih | headBit e ih | tailWord e ih =>
    simp [evalExactTerm, withDecFuel, exactBind, exactWrapOk, OracleTerm.call1,
      OracleTerm.isOracleFree, isOracleFree_reindexEnv, ih, isOracleFree_encPairTerm,
      isOracleFree_decFstTerm, isOracleFree_decSndTerm.2]
  | query q ih =>
    simp [evalExactTerm, withDecFuel, exactBind, exactWrapOk, OracleTerm.call1,
      OracleTerm.isOracleFree, isOracleFree_reindexEnv, ih, isOracleFree_encPairTerm,
      isOracleFree_decFstTerm, isOracleFree_decSndTerm.2, isOracleFree_lookupTableRawTerm]
  | eqWord e₁ e₂ ih₁ ih₂ | letIn e₁ e₂ ih₁ ih₂ | withCtx e₁ e₂ ih₁ ih₂ | catchFail e₁ e₂ ih₁ ih₂ =>
    simp [evalExactTerm, withDecFuel, exactBind, exactWrapOk, OracleTerm.call1,
      OracleTerm.isOracleFree, isOracleFree_reindexEnv, ih₁, ih₂, isOracleFree_encPairTerm,
      isOracleFree_decFstTerm, isOracleFree_decSndTerm.2]
  | ite c t e ihc iht ihe | call2 c t e ihc iht ihe =>
    simp [evalExactTerm, withDecFuel, exactBind, OracleTerm.call1,
      OracleTerm.isOracleFree, isOracleFree_reindexEnv, ihc, iht, ihe, isOracleFree_encPairTerm,
      isOracleFree_decFstTerm, isOracleFree_decSndTerm.2]
  | iter2 cnt i₁ i₂ s₁ s₂ ihc ih1 ih2 ihs1 ihs2 =>
    simp [evalExactTerm, withDecFuel, exactBind, exactWrapOk, exactIterStep, OracleTerm.call1,
      OracleTerm.isOracleFree, isOracleFree_reindexEnv, ihc, ih1, ih2, ihs1, ihs2,
      isOracleFree_encPairTerm, isOracleFree_decFstTerm, isOracleFree_decSndTerm.2]

/-- Determinism of `evalTerm` `.ok` outputs across different fuel bounds. -/
theorem evalTerm_ok_unique {A : Oracle} {f₁ f₂ : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {w₁ w₂ : Word} {r₁ r₂ : Nat} {qs₁ qs₂ : List Word}
    (h₁ : evalTerm A f₁ ctx env e = (.ok w₁, r₁, qs₁))
    (h₂ : evalTerm A f₂ ctx env e = (.ok w₂, r₂, qs₂)) :
    w₁ = w₂ ∧ qs₁ = qs₂ := by
  rcases le_total f₁ f₂ with hle | hle
  · have hm := evalTerm_fuel_mono (ok_ne_timeout w₁) hle h₁
    rw [h₂] at hm; simp only [Prod.mk.injEq, EvalOutcome.ok.injEq] at hm
    exact ⟨hm.1.symm, hm.2.2.symm⟩
  · have hm := evalTerm_fuel_mono (ok_ne_timeout w₂) hle h₂
    rw [h₁] at hm; simp only [Prod.mk.injEq, EvalOutcome.ok.injEq] at hm
    exact ⟨hm.1, hm.2.2⟩

/-- A `RunsWithin` `.ok` proof determines the output of `evalTerm` at any fuel where it succeeds. -/
theorem evalTerm_eq_of_runsWithin_ok {A : Oracle} {c f : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {w₁ w₂ : Word} {r : Nat} {qs₁ qs₂ : List Word}
    (h : RunsWithin A c ctx env e (.ok w₁) qs₁)
    (heq : evalTerm A f ctx env e = (.ok w₂, r, qs₂)) : w₂ = w₁ := by
  rcases h with ⟨_, r₁, h₁⟩
  exact (evalTerm_ok_unique h₁ heq).1.symm

/-- Predicate stating that an `OracleTerm` NEVER produces `.ok _` at any fuel bound. -/
def NeverOk (A : Oracle) (ctx : Word) (env : List Word) (e : OracleTerm) : Prop :=
  ∀ (f : Nat) (out : Word) (r : Nat) (qs : List Word), evalTerm A f ctx env e ≠ (.ok out, r, qs)

/-- `NeverOk` is invariant under `reindexEnv`. -/
theorem neverOk_reindexEnv {A : Oracle} {ctx : Word} {env env' : List Word}
    {f : Nat → Nat} {e : OracleTerm}
    (hagree : ∀ i, env'.getD (f i) [] = env.getD i [])
    (h : NeverOk A ctx env e) : NeverOk A ctx env' (reindexEnv f e) := by
  intro fuel out r qs heq
  rw [(evalTerm_and_iter_reindexEnv A fuel).1 ctx env env' f e hagree] at heq
  exact h fuel out r qs heq

/-- `.letIn` preserves `NeverOk` when the bound expression is `NeverOk`. -/
theorem neverOk_letIn_left {A : Oracle} {ctx : Word} {env : List Word} {v b : OracleTerm}
    (hv : NeverOk A ctx env v) : NeverOk A ctx env (.letIn v b) := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env v with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | ok w => exact hv f' w r₁ qs₁ h1
    | failed | timeout => simp at heq

/-- `.letIn` preserves `NeverOk` when `v` runs to `.ok vv` and `b` is `NeverOk` in `vv :: env`. -/
theorem neverOk_letIn_right {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {v b : OracleTerm} {vv : Word} {qsv : List Word}
    (hv : RunsWithin A c ctx env v (.ok vv) qsv)
    (hb : NeverOk A ctx (vv :: env) b) : NeverOk A ctx env (.letIn v b) := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env v with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w =>
      have hw : w = vv := evalTerm_eq_of_runsWithin_ok hv h1
      subst hw; dsimp only at heq
      rcases h2 : evalTerm A (min r₁ f') ctx (w :: env) b with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
      simp only [Prod.mk.injEq] at heq
      exact hb (min r₁ f') out r₂ qs₂ (by rw [h2, heq.1])

/-- `.ite` preserves `NeverOk` when `cond` runs to `.ok wc` and the selected branch is `NeverOk`. -/
theorem neverOk_ite_branch {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {cond t e : OracleTerm} {wc : Word} {qsc : List Word}
    (hc : RunsWithin A c ctx env cond (.ok wc) qsc)
    (hb : NeverOk A ctx env (if wc.isEmpty then e else t)) :
    NeverOk A ctx env (.ite cond t e) := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env cond with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w =>
      have hw : w = wc := evalTerm_eq_of_runsWithin_ok hc h1
      subst hw; dsimp only at heq
      cases hemp : w.isEmpty with
      | true =>
        simp only [hemp, ite_true] at heq hb
        rcases h2 : evalTerm A (min r₁ f') ctx env e with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
        simp only [Prod.mk.injEq] at heq
        exact hb (min r₁ f') out r₂ qs₂ (by rw [h2, heq.1])
      | false =>
        simp only [hemp, Bool.false_eq_true, ite_false] at heq hb
        rcases h2 : evalTerm A (min r₁ f') ctx env t with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
        simp only [Prod.mk.injEq] at heq
        exact hb (min r₁ f') out r₂ qs₂ (by rw [h2, heq.1])

/-- `.withCtx` preserves `NeverOk` when `ce` runs to `.ok vc` and `b` is `NeverOk` under `vc`. -/
theorem neverOk_withCtx_right {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {ce b : OracleTerm} {vc : Word} {qsc : List Word}
    (hc : RunsWithin A c ctx env ce (.ok vc) qsc)
    (hb : NeverOk A vc env b) : NeverOk A ctx env (.withCtx ce b) := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env ce with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w =>
      have hw : w = vc := evalTerm_eq_of_runsWithin_ok hc h1
      subst hw; dsimp only at heq
      rcases h2 : evalTerm A (min r₁ f') w env b with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
      simp only [Prod.mk.injEq] at heq
      exact hb (min r₁ f') out r₂ qs₂ (by rw [h2, heq.1])

/-- `.call2` preserves `NeverOk` when arguments run to `va, vb` and `body` is `NeverOk` on `[va, vb]`. -/
theorem neverOk_call2_body {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {a b body : OracleTerm} {va vb : Word} {qs₁ qs₂ : List Word}
    (ha : RunsWithin A c₁ ctx env a (.ok va) qs₁)
    (hb : RunsWithin A c₂ ctx env b (.ok vb) qs₂)
    (hbody : NeverOk A ctx [va, vb] body) : NeverOk A ctx env (.call2 a b body) := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases h1 : evalTerm A f' ctx env a with ⟨st₁, r₁, qsa⟩; rw [h1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok wa =>
      have hwa : wa = va := evalTerm_eq_of_runsWithin_ok ha h1; subst hwa; dsimp only at heq
      rcases h2 : evalTerm A (min r₁ f') ctx env b with ⟨st₂, r₂, qsb⟩; rw [h2] at heq
      cases st₂ with
      | failed | timeout => simp at heq
      | ok wb =>
        have hwb : wb = vb := evalTerm_eq_of_runsWithin_ok hb h2; subst hwb; dsimp only at heq
        rcases h3 : evalTerm A (min r₂ (min r₁ f')) ctx [wa, wb] body with ⟨st₃, r₃, qsc⟩
        rw [h3] at heq; simp only [Prod.mk.injEq] at heq
        exact hbody (min r₂ (min r₁ f')) out r₃ qsc (by rw [h3, heq.1])

/-- `exactBind` rules: timeout, user-fail, user-ok, and `NeverOk` propagation. -/
private theorem rw_exactBind_timeout {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e₁ k : OracleTerm} (h₁ : RunsWithin A c ctx env e₁ (.ok []) []) :
    RunsWithin A (c + 5) ctx env (exactBind e₁ k) (.ok []) [] := by
  have hv0 : RunsWithin A 1 ctx ([] :: env) (.var 0) (.ok []) [] := runsWithin_var A ctx _ 0
  have hite := runsWithin_ite (t := .letIn (.call1 (.var 0) decSndTerm)
    (.ite (.var 0) (.letIn (.call1 (.var 1) decFstTerm) (.letIn (.tailWord (.var 1)) k)) (.var 1)))
    hv0 (runsWithin_constWord A ctx _ [])
  simpa [exactBind] using (runsWithin_letIn h₁ hite).mono (by omega)

private theorem rw_exactBind_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e₁ k : OracleTerm} {r₁ : Word} (h₁ : RunsWithin A c ctx env e₁ (.ok (encPair r₁ [])) []) :
    RunsWithin A (c + 40 * (encPair r₁ []).length + 20) ctx env (exactBind e₁ k)
      (.ok (encPair r₁ [])) [] := by
  have hne : (encPair r₁ []).isEmpty = false := by
    cases h : encPair r₁ [] with
    | nil => have := congrArg List.length h; simp at this
    | cons _ _ => rfl
  have hv0 : RunsWithin A 1 ctx (encPair r₁ [] :: env) (.var 0) (.ok (encPair r₁ [])) [] :=
    runsWithin_var A ctx _ 0
  have hsnd := runsWithin_call1 hv0 (runsWithin_decSndTerm A ctx (encPair r₁ []) [[]])
  rw [decSnd_encPair] at hsnd
  have hv0' : RunsWithin A 1 ctx ([] :: encPair r₁ [] :: env) (.var 0) (.ok []) [] :=
    runsWithin_var A ctx _ 0
  have hv1' : RunsWithin A 1 ctx ([] :: encPair r₁ [] :: env) (.var 1) (.ok (encPair r₁ [])) [] :=
    runsWithin_var A ctx _ 1
  have hite2 := runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
    (.letIn (.tailWord (.var 1)) k)) hv0' hv1'
  have hlet2 := runsWithin_letIn hsnd hite2
  have hite1 := runsWithin_ite (e := .constWord []) hv0 (by simpa [hne] using hlet2)
  simpa [exactBind] using (runsWithin_letIn h₁ hite1).mono (by omega)

private theorem rw_exactBind_ok {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {e₁ k : OracleTerm} {r₁ v₁ : Word} {st : EvalOutcome}
    (h₁ : RunsWithin A c₁ ctx env e₁ (.ok (encPair r₁ (true :: v₁))) [])
    (h₂ : RunsWithin A c₂ ctx (v₁ :: r₁ :: (true :: v₁) :: encPair r₁ (true :: v₁) :: env) k st []) :
    RunsWithin A (c₁ + 110 * (encPair r₁ (true :: v₁)).length + c₂ + 45) ctx env
      (exactBind e₁ k) st [] := by
  have hne : (encPair r₁ (true :: v₁)).isEmpty = false := by
    cases h : encPair r₁ (true :: v₁) with
    | nil => have := congrArg List.length h; simp at this
    | cons _ _ => rfl
  have hv0 : RunsWithin A 1 ctx (encPair r₁ (true :: v₁) :: env) (.var 0)
      (.ok (encPair r₁ (true :: v₁))) [] := runsWithin_var A ctx _ 0
  have hsnd := runsWithin_call1 hv0 (runsWithin_decSndTerm A ctx (encPair r₁ (true :: v₁)) [[]])
  rw [decSnd_encPair] at hsnd
  have hv1' : RunsWithin A 1 ctx ((true :: v₁) :: encPair r₁ (true :: v₁) :: env) (.var 1)
      (.ok (encPair r₁ (true :: v₁))) [] := runsWithin_var A ctx _ 1
  have hfst := runsWithin_call1 hv1' (runsWithin_decFstTerm A ctx (encPair r₁ (true :: v₁)) [[]])
  rw [decFst_encPair] at hfst
  have htail := runsWithin_tailWord (runsWithin_var A ctx
    (r₁ :: (true :: v₁) :: encPair r₁ (true :: v₁) :: env) 1)
  have hlet4 := runsWithin_letIn htail h₂
  have hlet3 := runsWithin_letIn hfst hlet4
  have hite2 := runsWithin_ite (e := .var 1)
    (runsWithin_var A ctx ((true :: v₁) :: encPair r₁ (true :: v₁) :: env) 0) hlet3
  have hlet2 := runsWithin_letIn hsnd hite2
  have hite1 := runsWithin_ite (e := .constWord []) hv0 (by simpa [hne] using hlet2)
  simpa [exactBind] using (runsWithin_letIn h₁ hite1).mono (by omega)

private theorem neverOk_exactBind_left {A : Oracle} {ctx : Word} {env : List Word}
    {e₁ k : OracleTerm} (h₁ : NeverOk A ctx env e₁) : NeverOk A ctx env (exactBind e₁ k) :=
  neverOk_letIn_left h₁

private theorem neverOk_exactBind_right {A : Oracle} {c₁ : Nat} {ctx : Word} {env : List Word}
    {e₁ k : OracleTerm} {r₁ v₁ : Word}
    (h₁ : RunsWithin A c₁ ctx env e₁ (.ok (encPair r₁ (true :: v₁))) [])
    (h₂ : NeverOk A ctx (v₁ :: r₁ :: (true :: v₁) :: encPair r₁ (true :: v₁) :: env) k) :
    NeverOk A ctx env (exactBind e₁ k) := by
  have hne : (encPair r₁ (true :: v₁)).isEmpty = false := by
    cases h : encPair r₁ (true :: v₁) with
    | nil => have := congrArg List.length h; simp at this
    | cons _ _ => rfl
  have hv0 : RunsWithin A 1 ctx (encPair r₁ (true :: v₁) :: env) (.var 0)
      (.ok (encPair r₁ (true :: v₁))) [] := runsWithin_var A ctx _ 0
  apply neverOk_letIn_right h₁
  apply neverOk_ite_branch hv0
  simp only [hne, Bool.false_eq_true, ite_false]
  have hsnd := runsWithin_call1 hv0 (runsWithin_decSndTerm A ctx (encPair r₁ (true :: v₁)) [[]])
  rw [decSnd_encPair] at hsnd
  apply neverOk_letIn_right hsnd
  have hv0' : RunsWithin A 1 ctx ((true :: v₁) :: encPair r₁ (true :: v₁) :: env) (.var 0)
      (.ok (true :: v₁)) [] := runsWithin_var A ctx _ 0
  apply neverOk_ite_branch hv0'
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
  have hv1' : RunsWithin A 1 ctx ((true :: v₁) :: encPair r₁ (true :: v₁) :: env) (.var 1)
      (.ok (encPair r₁ (true :: v₁))) [] := runsWithin_var A ctx _ 1
  have hfst := runsWithin_call1 hv1' (runsWithin_decFstTerm A ctx (encPair r₁ (true :: v₁)) [[]])
  rw [decFst_encPair] at hfst
  apply neverOk_letIn_right hfst
  have htail : RunsWithin A 2 ctx (r₁ :: (true :: v₁) :: encPair r₁ (true :: v₁) :: env)
      (.tailWord (.var 1)) (.ok v₁) [] :=
    runsWithin_tailWord (runsWithin_var A ctx _ 1)
  exact neverOk_letIn_right htail h₂

private theorem neverOk_withDecFuel {A : Oracle} {ctx : Word} {env : List Word}
    {f : Nat} {body : OracleTerm}
    (hb : NeverOk A ctx (List.replicate f true :: List.replicate (f + 1) true :: env) body) :
    NeverOk A ctx (List.replicate (f + 1) true :: env) (withDecFuel body) := by
  have hv0 : RunsWithin A 1 ctx (List.replicate (f + 1) true :: env) (.var 0)
      (.ok (List.replicate (f + 1) true)) [] := runsWithin_var A ctx _ 0
  apply neverOk_ite_branch hv0
  simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ite_false]
  have htail : RunsWithin A 2 ctx (List.replicate (f + 1) true :: env) (.tailWord (.var 0))
      (.ok (List.replicate f true)) [] := runsWithin_tailWord hv0
  exact neverOk_letIn_right htail hb

private theorem rw_withDecFuel_zero {A : Oracle} {ctx : Word} {env : List Word}
    (body : OracleTerm) :
    RunsWithin A 4 ctx ([] :: env) (withDecFuel body) (.ok []) [] := by
  have hv0 : RunsWithin A 1 ctx ([] :: env) (.var 0) (.ok []) [] := runsWithin_var A ctx _ 0
  simpa [withDecFuel] using (runsWithin_ite (t := .letIn (.tailWord (.var 0)) body)
    hv0 (runsWithin_constWord A ctx _ [])).mono (by omega)

private theorem rw_withDecFuel_succ {A : Oracle} {c f : Nat} {ctx : Word} {env : List Word}
    {body : OracleTerm} {st : EvalOutcome}
    (hb : RunsWithin A c ctx (List.replicate f true :: List.replicate (f + 1) true :: env) body st []) :
    RunsWithin A (c + 5) ctx (List.replicate (f + 1) true :: env) (withDecFuel body) st [] := by
  have hv0 : RunsWithin A 1 ctx (List.replicate (f + 1) true :: env) (.var 0)
      (.ok (List.replicate (f + 1) true)) [] := runsWithin_var A ctx _ 0
  have htail : RunsWithin A 2 ctx (List.replicate (f + 1) true :: env) (.tailWord (.var 0))
      (.ok (List.replicate f true)) [] := runsWithin_tailWord hv0
  have hlet := runsWithin_letIn htail hb
  simpa [withDecFuel, List.replicate_succ] using
    (runsWithin_ite (e := .constWord []) hv0 (by simpa [List.replicate_succ] using hlet)).mono (by omega)

/-- `NeverOk` for `evalIter2`: no fuel bound yields `.ok _`. -/
def NeverOkIter (A : Oracle) (ctx : Word) (env : List Word)
    (s₁ s₂ : OracleTerm) (k : Nat) (a1 a2 : Word) : Prop :=
  ∀ (f : Nat) (out : Word) (r : Nat) (qs : List Word),
    evalIter2 A f ctx env s₁ s₂ k a1 a2 ≠ (.ok out, r, qs)

private theorem neverOkIter_step_fail2 {A : Oracle} {c₁ : Nat} {ctx : Word} {env : List Word}
    {s₁ s₂ : OracleTerm} {k : Nat} {a1 a2 v₁ : Word} {qs₁ : List Word}
    (h₁ : RunsWithin A c₁ ctx (a1 :: a2 :: env) s₁ (.ok v₁) qs₁)
    (h₂ : NeverOk A ctx (a1 :: a2 :: env) s₂) :
    NeverOkIter A ctx env s₁ s₂ (k + 1) a1 a2 := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalIter2] at heq
  | succ f' =>
    simp only [evalIter2, bindEval] at heq
    rcases e1 : evalTerm A f' ctx (a1 :: a2 :: env) s₁ with ⟨st₁, r₁, q1⟩; rw [e1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w₁ =>
      have hw₁ := evalTerm_eq_of_runsWithin_ok h₁ e1; subst hw₁; dsimp only at heq
      rcases e2 : evalTerm A (min r₁ f') ctx (a1 :: a2 :: env) s₂ with ⟨st₂, r₂, q2⟩; rw [e2] at heq
      cases st₂ with
      | ok w₂ => exact h₂ (min r₁ f') w₂ r₂ q2 e2
      | failed | timeout => simp at heq

private theorem neverOkIter_step_tail {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {s₁ s₂ : OracleTerm} {k : Nat} {a1 a2 v₁ v₂ : Word} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx (a1 :: a2 :: env) s₁ (.ok v₁) qs₁)
    (h₂ : RunsWithin A c₂ ctx (a1 :: a2 :: env) s₂ (.ok v₂) qs₂)
    (htail : NeverOkIter A ctx env s₁ s₂ k v₁ v₂) :
    NeverOkIter A ctx env s₁ s₂ (k + 1) a1 a2 := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalIter2] at heq
  | succ f' =>
    simp only [evalIter2, bindEval] at heq
    rcases e1 : evalTerm A f' ctx (a1 :: a2 :: env) s₁ with ⟨st₁, r₁, q1⟩; rw [e1] at heq
    cases st₁ with
    | failed | timeout => simp at heq
    | ok w₁ =>
      have hw₁ := evalTerm_eq_of_runsWithin_ok h₁ e1; subst hw₁; dsimp only at heq
      rcases e2 : evalTerm A (min r₁ f') ctx (a1 :: a2 :: env) s₂ with ⟨st₂, r₂, q2⟩; rw [e2] at heq
      cases st₂ with
      | failed | timeout => simp at heq
      | ok w₂ =>
        have hw₂ := evalTerm_eq_of_runsWithin_ok h₂ e2; subst hw₂; dsimp only at heq
        rcases e3 : evalIter2 A (min r₂ (min r₁ f')) ctx env s₁ s₂ k w₁ w₂ with ⟨st₃, r₃, q3⟩
        rw [e3] at heq; simp only [Prod.mk.injEq] at heq
        exact htail (min r₂ (min r₁ f')) out r₃ q3 (by rw [e3, heq.1])

private theorem neverOk_iter2_loop {A : Oracle} {cc c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {cnt i₁ i₂ s₁ s₂ : OracleTerm} {wc w₁ w₂ : Word} {qsc qs₁ qs₂ : List Word}
    (hc : RunsWithin A cc ctx env cnt (.ok wc) qsc)
    (hi₁ : RunsWithin A c₁ ctx env i₁ (.ok w₁) qs₁)
    (hi₂ : RunsWithin A c₂ ctx env i₂ (.ok w₂) qs₂)
    (hloop : NeverOkIter A ctx env s₁ s₂ wc.length w₁ w₂) :
    NeverOk A ctx env (.iter2 cnt i₁ i₂ s₁ s₂) := by
  intro f out r qs heq
  cases f with
  | zero => simp [evalTerm] at heq
  | succ f' =>
    simp only [evalTerm, bindEval] at heq
    rcases ec : evalTerm A f' ctx env cnt with ⟨stc, rc, qc⟩; rw [ec] at heq
    cases stc with
    | failed | timeout => simp at heq
    | ok wc' =>
      have hwc := evalTerm_eq_of_runsWithin_ok hc ec; subst hwc; dsimp only at heq
      rcases e1 : evalTerm A (min rc f') ctx env i₁ with ⟨st1, r1, q1⟩; rw [e1] at heq
      cases st1 with
      | failed | timeout => simp at heq
      | ok w1' =>
        have hw1 := evalTerm_eq_of_runsWithin_ok hi₁ e1; subst hw1; dsimp only at heq
        rcases e2 : evalTerm A (min r1 (min rc f')) ctx env i₂ with ⟨st2, r2, q2⟩; rw [e2] at heq
        cases st2 with
        | failed | timeout => simp at heq
        | ok w2' =>
          have hw2 := evalTerm_eq_of_runsWithin_ok hi₂ e2; subst hw2; dsimp only at heq
          rcases e3 : evalIter2 A (min r2 (min r1 (min rc f'))) ctx env s₁ s₂ wc'.length w1' w2' with
            ⟨st3, r3, q3⟩
          rw [e3] at heq; simp only [Prod.mk.injEq] at heq
          exact hloop (min r2 (min r1 (min rc f'))) out r3 q3 (by rw [e3, heq.1])

private theorem neverOk_fail (A : Oracle) (ctx : Word) (env : List Word) :
    NeverOk A ctx env .fail := by
  intro f out r qs heq
  cases f <;> simp [evalTerm] at heq

/-- Dead-iteration lemma for `exactIterStep`: once `a2 = []` (`.timeout`), `k` iterations stay `[]`. -/
private theorem exactIter_dead_timeout (A : Oracle) (ctx : Word) (env : List Word)
    (ts₁ ts₂ : OracleTerm) (k : Nat) (a1 : Word) :
    ∃ r, evalIter2 A (k * 6) ctx env (.constWord []) (exactIterStep ts₁ ts₂) k a1 [] =
      (.ok [], r, []) := by
  have h := evalIter2_runsWithin (A := A) (ctx := ctx) (env := env)
    (s₁ := .constWord []) (s₂ := exactIterStep ts₁ ts₂) 6
    (fun _ _ a2 => a2 = [])
    (fun _ acc1 acc2 hnil => by
      subst hnil
      refine ⟨[], [], 1, 4, by omega, runsWithin_constWord A ctx _ [], ?_, rfl⟩
      have hv1 : RunsWithin A 1 ctx (acc1 :: [] :: env) (.var 1) (.ok []) [] :=
        runsWithin_var A ctx _ 1
      simpa [exactIterStep] using (runsWithin_ite
        (t := .letIn (.call1 (.var 1) decSndTerm)
          (.ite (.var 0) (.letIn (.call1 (.var 2) decFstTerm)
            (.ite (.var 0) (.letIn (.tailWord (.var 0)) (.letIn (.tailWord (.var 2))
              (.letIn (.call1 (.var 0) decSndTerm) (.letIn (.call1 (.var 1) decFstTerm)
                (exactBind (reindexEnv idxIterS1 ts₁) (exactBind (reindexEnv idxIterS2 ts₂)
                  (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm))))))))
              (.constWord []))) (.var 2)))
        hv1 (runsWithin_constWord A ctx _ [])).mono (by omega))
    k a1 [] rfl
  rcases h with ⟨_, fin2, r, rfl, heq⟩; exact ⟨r, heq⟩

/-- Dead-iteration lemma for `exactIterStep`: once `a2 = encPair rem []` (`.failed`), `k`
iterations stay `encPair rem []`. -/
private theorem exactIter_dead_failed (A : Oracle) (ctx : Word) (env : List Word)
    (ts₁ ts₂ : OracleTerm) (k : Nat) (a1 rem : Word) :
    ∃ r, evalIter2 A (k * (85 * rem.length + 110)) ctx env (.constWord [])
      (exactIterStep ts₁ ts₂) k a1 (encPair rem []) = (.ok (encPair rem []), r, []) := by
  have hne : (encPair rem []).isEmpty = false := by
    cases h : encPair rem [] with
    | nil => have := congrArg List.length h; simp at this
    | cons _ _ => rfl
  have hlen : (encPair rem []).length = 2 * rem.length + 2 := by simp
  have h := evalIter2_runsWithin (A := A) (ctx := ctx) (env := env)
    (s₁ := .constWord []) (s₂ := exactIterStep ts₁ ts₂) (85 * rem.length + 110)
    (fun _ _ a2 => a2 = encPair rem [])
    (fun _ acc1 acc2 heq2 => by
      subst heq2
      refine ⟨[], encPair rem [], 1, 85 * rem.length + 105, by omega,
        runsWithin_constWord A ctx _ [], ?_, rfl⟩
      have hv1 : RunsWithin A 1 ctx (acc1 :: encPair rem [] :: env) (.var 1)
          (.ok (encPair rem [])) [] := runsWithin_var A ctx _ 1
      have hsnd := runsWithin_call1 hv1 (runsWithin_decSndTerm A ctx (encPair rem []) [[]])
      rw [decSnd_encPair] at hsnd
      have hv0' : RunsWithin A 1 ctx ([] :: acc1 :: encPair rem [] :: env) (.var 0) (.ok []) [] :=
        runsWithin_var A ctx _ 0
      have hv2' : RunsWithin A 1 ctx ([] :: acc1 :: encPair rem [] :: env) (.var 2)
          (.ok (encPair rem [])) [] := runsWithin_var A ctx _ 2
      have hite2 := runsWithin_ite
        (t := .letIn (.call1 (.var 2) decFstTerm) (.ite (.var 0)
          (.letIn (.tailWord (.var 0)) (.letIn (.tailWord (.var 2))
            (.letIn (.call1 (.var 0) decSndTerm) (.letIn (.call1 (.var 1) decFstTerm)
              (exactBind (reindexEnv idxIterS1 ts₁) (exactBind (reindexEnv idxIterS2 ts₂)
                (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm))))))))
          (.constWord []))) hv0' hv2'
      have hlet := runsWithin_letIn hsnd hite2
      have hite1 := runsWithin_ite (e := .constWord []) hv1 (by simpa [hne] using hlet)
      simpa [exactIterStep] using hite1.mono (by omega))
    k a1 (encPair rem []) rfl
  rcases h with ⟨_, fin2, r, rfl, heq⟩; exact ⟨r, heq⟩

/-- Per-step fuel overhead constant for `evalExactTerm` on word bound `W` and table length `S`. -/
def exactStepK (W S : Nat) : Nat :=
  S * (180 * S + 90) + 300 * W * W + 3000 * W + 300 * S + 2500

private theorem exactStepK_mono {W₁ W₂ S : Nat} (h : W₁ ≤ W₂) :
    exactStepK W₁ S ≤ exactStepK W₂ S := by
  unfold exactStepK; nlinarith

/-- Arithmetic telescoping helper for `evalExactTerm` (`1` subcall). -/
private theorem exact_telesc_1 {f r₁ K₁ K ov : Nat}
    (hr₁ : r₁ ≤ f) (hK₁ : K₁ ≤ K) (hov : ov ≤ K) :
    (6 * (f - r₁) + 1) * K₁ + ov ≤ (6 * (f + 1 - r₁) + 1) * K := by
  have hm := Nat.mul_le_mul_left (6 * (f - r₁) + 1) hK₁
  have hsub : f + 1 - r₁ = (f - r₁) + 1 := by omega
  rw [hsub]; nlinarith

/-- Arithmetic telescoping helper for `evalExactTerm` (`2` subcalls). -/
private theorem exact_telesc_2 {f r₁ r₂ K₁ K₂ K ov : Nat}
    (hr₂ : r₂ ≤ r₁) (hr₁ : r₁ ≤ f) (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K) (hov : ov ≤ K) :
    (6 * (f - r₁) + 1) * K₁ + (6 * (r₁ - r₂) + 1) * K₂ + ov ≤ (6 * (f + 1 - r₂) + 1) * K := by
  have hm1 := Nat.mul_le_mul_left (6 * (f - r₁) + 1) hK₁
  have hm2 := Nat.mul_le_mul_left (6 * (r₁ - r₂) + 1) hK₂
  have hsub : f + 1 - r₂ = (f - r₁) + (r₁ - r₂) + 1 := by omega
  rw [hsub]; nlinarith

/-- Arithmetic telescoping helper for `evalExactTerm` (`3` subcalls). -/
private theorem exact_telesc_3 {f r₁ r₂ r₃ K₁ K₂ K₃ K ov : Nat}
    (hr₃ : r₃ ≤ r₂) (hr₂ : r₂ ≤ r₁) (hr₁ : r₁ ≤ f)
    (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K) (hK₃ : K₃ ≤ K) (hov : ov ≤ 2 * K) :
    (6 * (f - r₁) + 1) * K₁ + (6 * (r₁ - r₂) + 1) * K₂ + (6 * (r₂ - r₃) + 1) * K₃ + ov ≤
      (6 * (f + 1 - r₃) + 1) * K := by
  have hm1 := Nat.mul_le_mul_left (6 * (f - r₁) + 1) hK₁
  have hm2 := Nat.mul_le_mul_left (6 * (r₁ - r₂) + 1) hK₂
  have hm3 := Nat.mul_le_mul_left (6 * (r₂ - r₃) + 1) hK₃
  have hsub : f + 1 - r₃ = (f - r₁) + (r₁ - r₂) + (r₂ - r₃) + 1 := by omega
  rw [hsub]; nlinarith

/-- Arithmetic telescoping helper for `evalExactTerm` (`iter2` with `3` setup calls + loop). -/
private theorem exact_telesc_iter2 {f rc r₁ r₂ r₃ Kc K₁ K₂ K₃ K ov : Nat}
    (hr₃ : r₃ ≤ r₂) (hr₂ : r₂ ≤ r₁) (hr₁ : r₁ ≤ rc) (hrc : rc ≤ f)
    (hKc : Kc ≤ K) (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K) (hK₃ : K₃ ≤ K) (hov : ov ≤ 2 * K) :
    (6 * (f - rc) + 1) * Kc + (6 * (rc - r₁) + 1) * K₁ + (6 * (r₁ - r₂) + 1) * K₂ +
      (6 * (r₂ - r₃) + 2) * K₃ + ov ≤ (6 * (f + 1 - r₃) + 1) * K := by
  have m0 := Nat.mul_le_mul_left (6 * (f - rc) + 1) hKc
  have m1 := Nat.mul_le_mul_left (6 * (rc - r₁) + 1) hK₁
  have m2 := Nat.mul_le_mul_left (6 * (r₁ - r₂) + 1) hK₂
  have m3 := Nat.mul_le_mul_left (6 * (r₂ - r₃) + 2) hK₃
  have hsub : f + 1 - r₃ = (f - rc) + (rc - r₁) + (r₁ - r₂) + (r₂ - r₃) + 1 := by omega
  rw [hsub]; nlinarith

/-- Arithmetic telescoping helper for `exactIterStep` (`2` body calls + tail loop). -/
private theorem exact_telesc_loop {f r₁ r₂ r₃ K₁ K₂ K₃ K ov : Nat}
    (hr₃ : r₃ ≤ r₂) (hr₂ : r₂ ≤ r₁) (hr₁ : r₁ ≤ f)
    (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K) (hK₃ : K₃ ≤ K) (hov : ov ≤ 2 * K) :
    (6 * (f - r₁) + 1) * K₁ + (6 * (r₁ - r₂) + 1) * K₂ + (6 * (r₂ - r₃) + 2) * K₃ + ov ≤
      (6 * (f + 1 - r₃) + 2) * K := by
  have m1 := Nat.mul_le_mul_left (6 * (f - r₁) + 1) hK₁
  have m2 := Nat.mul_le_mul_left (6 * (r₁ - r₂) + 1) hK₂
  have m3 := Nat.mul_le_mul_left (6 * (r₂ - r₃) + 2) hK₃
  have hsub : f + 1 - r₃ = (f - r₁) + (r₁ - r₂) + (r₂ - r₃) + 1 := by omega
  rw [hsub]; nlinarith

/-- Expected output shape for the `evalIter2` loop inside `evalExactTerm`. -/
def exactIterFinalMatch (st : EvalOutcome) (rem W : Nat) (out : Word) : Prop :=
  match st with
  | .ok v₂ => ∃ v₁ : Word, v₁.length ≤ W ∧
      out = encPair (List.replicate rem true) (true :: encPair v₁ v₂)
  | .failed => out = encPair (List.replicate rem true) []
  | .timeout => out = []

/-- Helper computing `exactWrapOk` with `RunsWithin`. -/
private theorem rw_exactWrapOk {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {remE valE : OracleTerm} {r v : Word}
    (hr : RunsWithin A c₁ ctx env remE (.ok r) [])
    (hv : RunsWithin A c₂ ctx env valE (.ok v) []) :
    RunsWithin A (c₁ + (c₂ + 1) + (26 * r.length + 18) + 1) ctx env
      (exactWrapOk remE valE) (.ok (encPair r (true :: v))) [] :=
  runsWithin_call2 hr (runsWithin_consBit true hv) (runsWithin_encPairTerm A ctx r (true :: v) [])

private theorem rw_var_eq {A : Oracle} {ctx : Word} {env : List Word} (i : Nat) {w : Word}
    (h : env.getD i [] = w) : RunsWithin A 1 ctx env (.var i) (.ok w) [] :=
  h ▸ runsWithin_var A ctx env i


/-- Coverage splits across list concatenation. -/
private theorem exact_cov_app {s : Word} {qs₁ qs₂ : List Word}
    (h : ∀ q ∈ qs₁ ++ qs₂, (tableLookup (decodeTable s) q).isSome) :
    (∀ q ∈ qs₁, (tableLookup (decodeTable s) q).isSome) ∧
    (∀ q ∈ qs₂, (tableLookup (decodeTable s) q).isSome) :=
  ⟨fun q hq => h q (List.mem_append_left _ hq), fun q hq => h q (List.mem_append_right _ hq)⟩

/-- Missing-query witness splits into first-part miss or first-part covered plus second-part miss. -/
private theorem exact_miss_split {s : Word} {qs₁ qs₂ : List Word}
    (h : ∃ q ∈ qs₁ ++ qs₂, tableLookup (decodeTable s) q = none) :
    (∃ q ∈ qs₁, tableLookup (decodeTable s) q = none) ∨
    ((∀ q ∈ qs₁, (tableLookup (decodeTable s) q).isSome) ∧
      ∃ q ∈ qs₂, tableLookup (decodeTable s) q = none) := by
  rcases h with ⟨q, hq, hnone⟩
  by_cases hall : ∀ q' ∈ qs₁, (tableLookup (decodeTable s) q').isSome
  · rcases List.mem_append.mp hq with h1 | h2
    · have hs := hall q h1; rw [hnone] at hs; simp at hs
    · exact Or.inr ⟨hall, q, h2, hnone⟩
  · push Not at hall
    rcases hall with ⟨q', hq', hns⟩
    exact Or.inl ⟨q', hq', by cases h : tableLookup (decodeTable s) q' <;> simp_all⟩

/-- Induction hypothesis predicate for `evalTerm` in `evalTerm_evalExactTerm`. -/
private abbrev ExactTermSpec (A H : Oracle) (s : Word) (f : Nat) : Prop :=
  ∀ (B : Nat) (userCtx : Word) (env : List Word) (e : OracleTerm)
      (st : EvalOutcome) (rem : Nat) (qs : List Word),
    userCtx.length ≤ B → maxEnvLen env ≤ B → maxConstLen e ≤ B →
    evalTerm H f userCtx env e = (st, rem, qs) →
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f - rem) + 1) * exactStepK (B + f) s.length)
        (encPair userCtx s) (List.replicate f true :: env) (evalExactTerm e)
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate f true :: env) (evalExactTerm e))

/-- Induction hypothesis predicate for `evalIter2` in `evalTerm_evalExactTerm`. -/
private abbrev ExactIterSpec (A H : Oracle) (s : Word) (f : Nat) : Prop :=
  ∀ (B : Nat) (userCtx : Word) (env outerEnv : List Word) (s₁ s₂ : OracleTerm)
      (k : Nat) (a1Dummy a1 a2 : Word) (st : EvalOutcome) (rem : Nat) (qs : List Word),
    (∀ i, outerEnv.getD (i + 14) [] = env.getD i []) →
    userCtx.length ≤ B → maxEnvLen env ≤ B → a1.length ≤ B → a2.length ≤ B →
    maxConstLen s₁ ≤ B → maxConstLen s₂ ≤ B → k ≤ B + f →
    evalIter2 H f userCtx env s₁ s₂ k a1 a2 = (st, rem, qs) →
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      ∃ out r, exactIterFinalMatch st rem (B + (f - rem)) out ∧
        evalIter2 A ((6 * (f - rem) + 2) * exactStepK (B + f) s.length)
          (encPair userCtx s) outerEnv (.constWord [])
          (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k
          a1Dummy (encPair (List.replicate f true) (true :: encPair a1 a2)) = (.ok out, r, [])) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOkIter A (encPair userCtx s) outerEnv (.constWord [])
        (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k
        a1Dummy (encPair (List.replicate f true) (true :: encPair a1 a2)))

private theorem idxDrop1_agree (f : Nat) (env : List Word) :
    ∀ i, (List.replicate f true :: List.replicate (f + 1) true :: env).getD (idxDrop1 i) [] =
      (List.replicate f true :: env).getD i [] := by
  intro i; cases i <;> rfl

private theorem idxUseRem1_agree (f r₁ : Nat) (v₁ : Word) (env : List Word) :
    ∀ i, (v₁ :: List.replicate r₁ true :: (true :: v₁) ::
      encPair (List.replicate r₁ true) (true :: v₁) ::
      List.replicate f true :: List.replicate (f + 1) true :: env).getD (idxUseRem1 i) [] =
      (List.replicate r₁ true :: env).getD i [] := by
  intro i; cases i <;> rfl

private theorem idxUseRem2_agree (f rc r₁ : Nat) (wc w₁ : Word) (env : List Word) :
    ∀ i, (w₁ :: List.replicate r₁ true :: (true :: w₁) ::
      encPair (List.replicate r₁ true) (true :: w₁) ::
      wc :: List.replicate rc true :: (true :: wc) ::
      encPair (List.replicate rc true) (true :: wc) ::
      List.replicate f true :: List.replicate (f + 1) true :: env).getD (idxUseRem2 i) [] =
      (List.replicate r₁ true :: env).getD i [] := by
  intro i; cases i <;> rfl

private theorem exact_case_zero_iter (A H : Oracle) (s : Word) : ExactIterSpec A H s 0 := by
  intro B userCtx env outerEnv s₁ s₂ k a1Dummy a1 a2 st rem qs _ _ _ ha1 ha2 _ _ hk heq
  cases k with
  | zero =>
    simp only [evalIter2, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun _ => ⟨_, (6 * (0 - 0) + 2) * exactStepK (B + 0) s.length,
      ⟨a1, by omega, rfl⟩, by simp [evalIter2]⟩, fun ⟨_, hq, _⟩ => by cases hq⟩
  | succ k' =>
    simp only [evalIter2, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun _ => ?_, fun ⟨_, hq, _⟩ => by cases hq⟩
    let acc2 := encPair ([] : Word) (true :: encPair a1 a2)
    have hne : acc2.isEmpty = false := by
      cases h : acc2 with
      | nil => have := congrArg List.length h; simp [acc2] at this
      | cons _ _ => rfl
    have hlen_acc : acc2.length = 2 * a1.length + a2.length + 5 := by simp [acc2]; omega
    have hstep2 : RunsWithin A (110 * acc2.length + 40) (encPair userCtx s)
        (a1Dummy :: acc2 :: outerEnv) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂))
        (.ok []) [] := by
      have hv1 : RunsWithin A 1 (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv)
          (.var 1) (.ok acc2) [] := runsWithin_var A (encPair userCtx s) _ 1
      have hsnd := runsWithin_call1 hv1 (runsWithin_decSndTerm A (encPair userCtx s) acc2 [[]])
      have hsnd_eq : decSnd acc2 = true :: encPair a1 a2 := decSnd_encPair [] _
      rw [hsnd_eq] at hsnd
      have hv2 : RunsWithin A 1 (encPair userCtx s)
          ((true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) (.var 2) (.ok acc2) [] :=
        runsWithin_var A (encPair userCtx s) _ 2
      have hfst := runsWithin_call1 hv2 (runsWithin_decFstTerm A (encPair userCtx s) acc2 [[]])
      have hfst_eq : decFst acc2 = [] := decFst_encPair [] _
      rw [hfst_eq] at hfst
      have hv0_nil : RunsWithin A 1 (encPair userCtx s)
          ([] :: (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) (.var 0) (.ok []) [] :=
        runsWithin_var A (encPair userCtx s) _ 0
      have hite3 := runsWithin_ite
        (t := .letIn (.tailWord (.var 0)) (.letIn (.tailWord (.var 2))
          (.letIn (.call1 (.var 0) decSndTerm) (.letIn (.call1 (.var 1) decFstTerm)
            (exactBind (reindexEnv idxIterS1 (evalExactTerm s₁))
              (exactBind (reindexEnv idxIterS2 (evalExactTerm s₂))
                (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm))))))))
        hv0_nil (runsWithin_constWord A (encPair userCtx s) _ [])
      have hlet2 := runsWithin_letIn hfst hite3
      have hv0_c : RunsWithin A 1 (encPair userCtx s)
          ((true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv)
          (.var 0) (.ok (true :: encPair a1 a2)) [] := runsWithin_var A (encPair userCtx s) _ 0
      have hite2 := runsWithin_ite (e := .var 2) hv0_c hlet2
      have hlet1 := runsWithin_letIn hsnd hite2
      have hite1 := runsWithin_ite (e := .constWord []) hv1 (by simpa [hne] using hlet1)
      simpa [exactIterStep] using hite1.mono (by omega)
    let K := exactStepK (B + 0) s.length
    have hK_step : 1 + (110 * acc2.length + 40) + k' * 6 + 1 ≤ 2 * K := by
      rw [hlen_acc]; dsimp only [K, exactStepK]; omega
    obtain ⟨r1, hr1ge, hr1le, heq1⟩ :=
      (runsWithin_constWord A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) []).eval_ge
        (by omega : 1 ≤ 2 * K - 1)
    obtain ⟨r2, hr2ge, hr2le, heq2⟩ := hstep2.eval_ge (by omega : 110 * acc2.length + 40 ≤ r1)
    obtain ⟨r3, heq3⟩ := exactIter_dead_timeout A (encPair userCtx s) outerEnv
      (evalExactTerm s₁) (evalExactTerm s₂) k' []
    have hadd := (evalTerm_and_iter_fuel_add A (r2 - k' * 6) (k' * 6)).2
      (encPair userCtx s) outerEnv (.constWord [])
      (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k' [] [] (.ok []) r3 []
      (ok_ne_timeout _) heq3
    rw [show k' * 6 + (r2 - k' * 6) = r2 by omega] at hadd
    refine ⟨[], r3 + (r2 - k' * 6), rfl, ?_⟩
    have hfuel : (6 * (0 - 0) + 2) * exactStepK (B + 0) s.length = (2 * K - 1) + 1 := by
      dsimp only [K, exactStepK]; omega
    change evalIter2 A ((6 * (0 - 0) + 2) * exactStepK (B + 0) s.length) (encPair userCtx s)
      outerEnv (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂))
      (k' + 1) a1Dummy acc2 = _
    rw [hfuel, evalIter2]
    simp only [bindEval, heq1, Nat.min_eq_left hr1le, heq2, Nat.min_eq_left hr2le, hadd,
      List.nil_append]

private theorem exact_case_unary {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {e opE : OracleTerm}
    {op : Word → Word} {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ExactTermSpec A H s f)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B) (hconst : maxConstLen e ≤ B)
    (hop : ∀ (v₁ : Word) (r₁ : Nat),
      RunsWithin A 2 (encPair userCtx s)
        (v₁ :: List.replicate r₁ true :: (true :: v₁) ::
          encPair (List.replicate r₁ true) (true :: v₁) ::
          List.replicate f true :: List.replicate (f + 1) true :: env) opE (.ok (op v₁)) [])
    (heq : bindEval (evalTerm H f userCtx env e) f (fun w r _ => (.ok (op w), r, [])) =
      (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm e)) (exactWrapOk (.var 1) opE)))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (withDecFuel (exactBind (reindexEnv idxDrop1 (evalExactTerm e)) (exactWrapOk (.var 1) opE)))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  rcases h1 : evalTerm H f userCtx env e with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env e; rw [h1] at this; exact this
  have ih1 := ihT B userCtx env e st₁ r₁ qs₁ hctx henv hconst h1
  cases st₁ with
  | timeout =>
    simp only [bindEval, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [bindEval, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok v₁ =>
    simp only [bindEval, Nat.min_eq_left hr1, Prod.mk.injEq, List.append_nil] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hv1len : v₁.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env e B henv hctx hconst
      rw [h1] at hb; exact hb.1 v₁ rfl
    have hbody := rw_exactWrapOk (rw_var_eq 1 (w := List.replicate r₁ true) rfl) (hop v₁ r₁)
    have htot := rw_withDecFuel_succ
      (rw_exactBind_ok (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)) hbody)
    have hov : 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
        (1 + (2 + 1) + (26 * (List.replicate r₁ true).length + 18) + 1) + 45 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_cons]
      dsimp only [K, exactStepK]; omega
    simpa [encodeExactOut] using htot.mono (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)

private theorem exact_case_eqWord {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {e₁ e₂ : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.eqWord e₁ e₂) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.eqWord e₁ e₂) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.eqWord e₁ e₂))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.eqWord e₁ e₂))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
  rcases h1 : evalTerm H f userCtx env e₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env e₁; rw [h1] at this; exact this
  have ih1 := ihT f le_rfl B userCtx env e₁ st₁ r₁ qs₁ hctx henv hconst.1 h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok v₁ =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    rcases h2 : evalTerm H r₁ userCtx env e₂ with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
    have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx env e₂; rw [h2] at this; exact this
    have ih2 := ihT r₁ hr1 B userCtx env e₂ st₂ r₂ qs₂ hctx henv hconst.2 h2
    have hK2 : exactStepK (B + r₁) s.length ≤ K := exactStepK_mono (by omega)
    have hv1len : v₁.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env e₁ B henv hctx hconst.1
      rw [h1] at hb; exact hb.1 v₁ rfl
    have huse1 := idxUseRem1_agree f r₁ v₁ env
    cases st₂ with
    | timeout =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length + 5 + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact (rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (rw_exactBind_timeout (runsWithin_reindexEnv huse1 (ih2.1 hc2))))).mono
            (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih2.2 hm2))))
    | failed =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
            (40 * (encPair (List.replicate r₂ true) []).length + 20) + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons, List.length_nil]
          dsimp only [K, exactStepK]; omega
        exact (rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (rw_exactBind_fail (runsWithin_reindexEnv huse1 (ih2.1 hc2))))).mono
            (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih2.2 hm2))))
    | ok v₂ =>
      dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
      simp only [Prod.mk.injEq, List.append_nil] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hv2len : v₂.length ≤ B + (r₁ - r₂) := by
          have hb := (evalTerm_and_iter_word_len_bound H r₁).1 userCtx env e₂ B henv hctx hconst.2
          rw [h2] at hb; exact hb.1 v₂ rfl
        have htot := rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (rw_exactBind_ok (runsWithin_reindexEnv huse1 (ih2.1 hc2))
            (rw_exactWrapOk (rw_var_eq 1 (w := List.replicate r₂ true) rfl)
              (runsWithin_eqWord (rw_var_eq 4 (w := v₁) rfl) (rw_var_eq 0 (w := v₂) rfl)))))
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
            (110 * (encPair (List.replicate r₂ true) (true :: v₂)).length +
              (1 + (1 + 1 + 1 + 1) + (26 * (List.replicate r₂ true).length + 18) + 1) + 45) +
            45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        simpa [evalExactTerm, encodeExactOut] using
          htot.mono (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih2.2 hm2))))

private theorem exact_case_ite {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {c t e : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.ite c t e) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.ite c t e) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.ite c t e))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.ite c t e))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
  rcases h1 : evalTerm H f userCtx env c with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env c; rw [h1] at this; exact this
  have ih1 := ihT f le_rfl B userCtx env c st₁ r₁ qs₁ hctx henv hconst.1 h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok vc =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    have hvclen : vc.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env c B henv hctx hconst.1
      rw [h1] at hb; exact hb.1 vc rfl
    have hK2 : exactStepK (B + r₁) s.length ≤ K := exactStepK_mono (by omega)
    have huse1 := idxUseRem1_agree f r₁ vc env
    by_cases hemp : vc.isEmpty = true
    · simp only [hemp, ite_true] at heq
      rcases h2 : evalTerm H r₁ userCtx env e with ⟨st₂, r₂, qs₂⟩
      rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx env e; rw [h2] at this; exact this
      have ih2 := ihT r₁ hr1 B userCtx env e st₂ r₂ qs₂ hctx henv hconst.2.2 h2
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hv0 : RunsWithin A 1 (encPair userCtx s)
            (vc :: List.replicate r₁ true :: (true :: vc) ::
              encPair (List.replicate r₁ true) (true :: vc) ::
              List.replicate f true :: List.replicate (f + 1) true :: env) (.var 0) (.ok vc) [] :=
          runsWithin_var A (encPair userCtx s) _ 0
        have hite := runsWithin_ite (t := reindexEnv idxUseRem1 (evalExactTerm t))
          (e := reindexEnv idxUseRem1 (evalExactTerm e)) hv0
          (by simpa [hemp] using runsWithin_reindexEnv huse1 (ih2.1 hc2))
        have htot := rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1)) (by simpa using hite))
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: vc)).length + 1 + 1 + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact htot.mono (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_ite_branch (runsWithin_var A (encPair userCtx s) _ 0)
              (by simpa [hemp] using neverOk_reindexEnv huse1 (ih2.2 hm2))))
    · have hempF : vc.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempF, Bool.false_eq_true, ite_false] at heq
      rcases h2 : evalTerm H r₁ userCtx env t with ⟨st₂, r₂, qs₂⟩
      rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx env t; rw [h2] at this; exact this
      have ih2 := ihT r₁ hr1 B userCtx env t st₂ r₂ qs₂ hctx henv hconst.2.1 h2
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hv0 : RunsWithin A 1 (encPair userCtx s)
            (vc :: List.replicate r₁ true :: (true :: vc) ::
              encPair (List.replicate r₁ true) (true :: vc) ::
              List.replicate f true :: List.replicate (f + 1) true :: env) (.var 0) (.ok vc) [] :=
          runsWithin_var A (encPair userCtx s) _ 0
        have hite := runsWithin_ite (t := reindexEnv idxUseRem1 (evalExactTerm t))
          (e := reindexEnv idxUseRem1 (evalExactTerm e)) hv0
          (by simpa [hemp] using runsWithin_reindexEnv huse1 (ih2.1 hc2))
        have htot := rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1)) (by simpa using hite))
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: vc)).length + 1 + 1 + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact htot.mono (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_ite_branch (runsWithin_var A (encPair userCtx s) _ 0)
              (by simpa [hemp] using neverOk_reindexEnv huse1 (ih2.2 hm2))))

private theorem exact_case_letIn {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {v b : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.letIn v b) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.letIn v b) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.letIn v b))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.letIn v b))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
  rcases h1 : evalTerm H f userCtx env v with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env v; rw [h1] at this; exact this
  have ih1 := ihT f le_rfl B userCtx env v st₁ r₁ qs₁ hctx henv hconst.1 h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok vv =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    rcases h2 : evalTerm H r₁ userCtx (vv :: env) b with ⟨st₂, r₂, qs₂⟩
    rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx (vv :: env) b; rw [h2] at this; exact this
    have hvvlen : vv.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env v B henv hctx hconst.1
      rw [h1] at hb; exact hb.1 vv rfl
    let B₁ := B + (f - r₁)
    have henv₁ : maxEnvLen (vv :: env) ≤ B₁ := by simp only [maxEnvLen, Nat.max_le]; exact ⟨hvvlen, by omega⟩
    have ih2 := ihT r₁ hr1 B₁ userCtx (vv :: env) b st₂ r₂ qs₂ (by omega) henv₁ (by omega) h2
    have hK2 : exactStepK (B₁ + r₁) s.length ≤ K := exactStepK_mono (by omega)
    have hletIdx : ∀ i, (vv :: List.replicate r₁ true :: (true :: vv) ::
        encPair (List.replicate r₁ true) (true :: vv) ::
        List.replicate f true :: List.replicate (f + 1) true :: env).getD (idxLetIn i) [] =
        (List.replicate r₁ true :: vv :: env).getD i [] := by
      intro i; cases i with | zero => rfl | succ j => cases j <;> rfl
    refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
    · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
      have htot := rw_withDecFuel_succ (rw_exactBind_ok
        (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
        (runsWithin_reindexEnv hletIdx (ih2.1 hc2)))
      have hov : 110 * (encPair (List.replicate r₁ true) (true :: vv)).length + 45 + 5 ≤ K := by
        simp only [encPair_length, List.length_replicate, List.length_cons]
        dsimp only [K, exactStepK]; omega
      exact htot.mono (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
    · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
      · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
      · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (neverOk_reindexEnv hletIdx (ih2.2 hm2)))

private theorem exact_case_withCtx {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {c b : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.withCtx c b) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.withCtx c b) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.withCtx c b))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.withCtx c b))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
  rcases h1 : evalTerm H f userCtx env c with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env c; rw [h1] at this; exact this
  have ih1 := ihT f le_rfl B userCtx env c st₁ r₁ qs₁ hctx henv hconst.1 h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok vc =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    rcases h2 : evalTerm H r₁ vc env b with ⟨st₂, r₂, qs₂⟩
    rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ vc env b; rw [h2] at this; exact this
    have hvclen : vc.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env c B henv hctx hconst.1
      rw [h1] at hb; exact hb.1 vc rfl
    let B₁ := B + (f - r₁)
    have ih2 := ihT r₁ hr1 B₁ vc env b st₂ r₂ qs₂ hvclen (by omega) (by omega) h2
    have hK2 : exactStepK (B₁ + r₁) s.length ≤ K := exactStepK_mono (by omega)
    have huse1 := idxUseRem1_agree f r₁ vc env
    have hsnd := runsWithin_call1
      (runsWithin_ctx A (encPair userCtx s)
        (vc :: List.replicate r₁ true :: (true :: vc) ::
          encPair (List.replicate r₁ true) (true :: vc) ::
          List.replicate f true :: List.replicate (f + 1) true :: env))
      (runsWithin_decSndTerm A (encPair userCtx s) (encPair userCtx s) [[]])
    rw [decSnd_encPair] at hsnd
    have hnewCtx := runsWithin_call2 (rw_var_eq 0 (w := vc) rfl) hsnd
      (runsWithin_encPairTerm A (encPair userCtx s) vc s [])
    refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
    · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
      have htot := rw_withDecFuel_succ (rw_exactBind_ok
        (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
        (runsWithin_withCtx hnewCtx (runsWithin_reindexEnv huse1 (ih2.1 hc2))))
      have hov : 110 * (encPair (List.replicate r₁ true) (true :: vc)).length +
          (1 + (1 + 1 + (40 * (encPair userCtx s).length + 6) + 1) + (26 * vc.length + 18) + 1) +
          1 + 45 + 5 ≤ K := by
        simp only [encPair_length, List.length_replicate, List.length_cons]
        dsimp only [K, exactStepK]; omega
      exact htot.mono (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
    · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
      · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
      · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (neverOk_withCtx_right hnewCtx (neverOk_reindexEnv huse1 (ih2.2 hm2))))

private theorem exact_case_query {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {q : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (hH : ∀ p ∈ decodeTable s, H p.1 = p.2)
    (ihT : ExactTermSpec A H s f)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B) (hconst : maxConstLen q ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.query q) = (st, rem, qs)) :
    ((∀ q' ∈ qs, (tableLookup (decodeTable s) q').isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.query q))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q' ∈ qs, tableLookup (decodeTable s) q' = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.query q))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [evalTerm, bindEval] at heq
  rcases h1 : evalTerm H f userCtx env q with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env q; rw [h1] at this; exact this
  have ih1 := ihT B userCtx env q st₁ r₁ qs₁ hctx henv hconst h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok vq =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    have hvqlen : vq.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env q B henv hctx hconst
      rw [h1] at hb; exact hb.1 vq rfl
    let envQ := vq :: List.replicate r₁ true :: (true :: vq) ::
      encPair (List.replicate r₁ true) (true :: vq) ::
      List.replicate f true :: List.replicate (f + 1) true :: env
    have hsnd := runsWithin_call1 (runsWithin_ctx A (encPair userCtx s) envQ)
      (runsWithin_decSndTerm A (encPair userCtx s) (encPair userCtx s) [[]])
    rw [decSnd_encPair] at hsnd
    have hlu := runsWithin_withCtx hsnd (runsWithin_call1
      (runsWithin_var A s envQ 0) (runsWithin_lookupTableRawTerm A s vq [[]]))
    refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
    · obtain ⟨hc1, hcvq⟩ := exact_cov_app hcov
      have hsome : (tableLookup (decodeTable s) vq).isSome := hcvq vq (by simp)
      cases htab : tableLookup (decodeTable s) vq with
      | none => rw [htab] at hsome; simp at hsome
      | some b =>
        rw [htab] at hlu
        have hHb : H vq = b := by
          have hmem : (vq, b) ∈ decodeTable s := by
            generalize decodeTable s = T at htab ⊢
            induction T with
            | nil => simp [tableLookup] at htab
            | cons hd tl ihL =>
              rcases hd with ⟨q', b'⟩
              simp only [tableLookup] at htab
              split_ifs at htab with hq'
              · simp only [Option.some.injEq] at htab
                rw [beq_iff_eq.mp hq', htab]; simp
              · exact List.mem_cons_of_mem _ (ihL htab)
          exact hH (vq, b) hmem
        have heqw := runsWithin_eqWord
          (rw_var_eq (A := A) (ctx := encPair userCtx s) (env := [true, b] :: envQ) 0 (w := [true, b]) rfl)
          (runsWithin_constWord A (encPair userCtx s) ([true, b] :: envQ) [true, true])
        have hbeq_b : ([true, b] == [true, true]) = H vq := by rw [hHb]; cases b <;> rfl
        rw [hbeq_b] at heqw
        have hwrap := rw_exactWrapOk
          (rw_var_eq (env := [true, b] :: envQ) 2 (w := List.replicate r₁ true) rfl) heqw
        have hite := runsWithin_ite (e := .fail)
          (rw_var_eq (env := [true, b] :: envQ) 0 (w := [true, b]) rfl) hwrap
        have htot := rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (runsWithin_letIn hlu hite))
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: vq)).length +
            ((1 + 1 + (40 * (encPair userCtx s).length + 6) + 1) +
              (1 + 1 + (s.length * (180 * s.length + 90) + 10) + 1) + 1 +
              (1 + (1 + (1 + 1 + 1 + 1) + (26 * (List.replicate r₁ true).length + 18) + 1) + 1) + 1) +
            45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact htot.mono
          (by
            have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this
            simp only [List.length_replicate] at this ⊢; omega)
    · rcases exact_miss_split hmiss with hm1 | ⟨hc1, qm, hqm, hnone⟩
      · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
      · simp only [List.mem_singleton] at hqm; subst hqm
        rw [hnone] at hlu
        exact neverOk_withDecFuel (neverOk_exactBind_right
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (neverOk_letIn_right hlu
            (neverOk_ite_branch (rw_var_eq (env := [] :: envQ) 0 (w := []) rfl)
              (neverOk_fail A (encPair userCtx s) ([] :: envQ)))))

private theorem exact_case_call2 {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {a b body : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.call2 a b body) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.call2 a b body) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.call2 a b body))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.call2 a b body))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
  rcases h1 : evalTerm H f userCtx env a with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env a; rw [h1] at this; exact this
  have ih1 := ihT f le_rfl B userCtx env a st₁ r₁ qs₁ hctx henv hconst.1 h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate r₁ true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)))).mono
      (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok va =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    rcases h2 : evalTerm H r₁ userCtx env b with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
    have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx env b; rw [h2] at this; exact this
    have ih2 := ihT r₁ hr1 B userCtx env b st₂ r₂ qs₂ hctx henv hconst.2.1 h2
    have hK2 : exactStepK (B + r₁) s.length ≤ K := exactStepK_mono (by omega)
    have hvalen : va.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env a B henv hctx hconst.1
      rw [h1] at hb; exact hb.1 va rfl
    have huse1 := idxUseRem1_agree f r₁ va env
    cases st₂ with
    | timeout =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: va)).length + 5 + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact (rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (rw_exactBind_timeout (runsWithin_reindexEnv huse1 (ih2.1 hc2))))).mono
            (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih2.2 hm2))))
    | failed =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: va)).length +
            (40 * (encPair (List.replicate r₂ true) []).length + 20) + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons, List.length_nil]
          dsimp only [K, exactStepK]; omega
        exact (rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (rw_exactBind_fail (runsWithin_reindexEnv huse1 (ih2.1 hc2))))).mono
            (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih2.2 hm2))))
    | ok vb =>
      dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
      rcases h3 : evalTerm H r₂ userCtx [va, vb] body with ⟨st₃, r₃, qs₃⟩
      rw [h3] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      have hr3 : r₃ ≤ r₂ := by
        have := evalTerm_rem_le H r₂ userCtx [va, vb] body; rw [h3] at this; exact this
      have hvblen : vb.length ≤ B + (r₁ - r₂) := by
        have hb := (evalTerm_and_iter_word_len_bound H r₁).1 userCtx env b B henv hctx hconst.2.1
        rw [h2] at hb; exact hb.1 vb rfl
      let B₂ := B + (f - r₂)
      have henv2 : maxEnvLen [va, vb] ≤ B₂ := by
        simp only [maxEnvLen, Nat.max_le]; exact ⟨by omega, by omega, Nat.zero_le _⟩
      have ih3 := ihT r₂ (le_trans hr2 hr1) B₂ userCtx [va, vb] body st₃ r₃ qs₃
        (by omega) henv2 (by omega) h3
      have hK3 : exactStepK (B₂ + r₂) s.length ≤ K := exactStepK_mono (by omega)
      have hcallIdx : ∀ i,
          ([va, vb, List.replicate r₂ true, encPair va vb]).getD (idxCall2 i) [] =
            ([List.replicate r₂ true, va, vb]).getD i [] := by
        intro i; cases i with
        | zero => rfl
        | succ i => cases i with
          | zero => rfl
          | succ i => cases i with | zero => rfl | succ j => simp [idxCall2, List.getD]
      let envCall := vb :: List.replicate r₂ true :: (true :: vb) ::
        encPair (List.replicate r₂ true) (true :: vb) ::
        va :: List.replicate r₁ true :: (true :: va) ::
        encPair (List.replicate r₁ true) (true :: va) ::
        List.replicate f true :: List.replicate (f + 1) true :: env
      have hpair := runsWithin_call2
        (rw_var_eq (env := envCall) 4 (w := va) rfl)
        (rw_var_eq (env := envCall) 0 (w := vb) rfl)
        (runsWithin_encPairTerm A (encPair userCtx s) va vb [])
      have hdecS := runsWithin_call1
        (runsWithin_var A (encPair userCtx s) [List.replicate r₂ true, encPair va vb] 1)
        (runsWithin_decSndTerm A (encPair userCtx s) (encPair va vb) [[]])
      rw [decSnd_encPair] at hdecS
      have hdecF := runsWithin_call1
        (runsWithin_var A (encPair userCtx s) [vb, List.replicate r₂ true, encPair va vb] 2)
        (runsWithin_decFstTerm A (encPair userCtx s) (encPair va vb) [[]])
      rw [decFst_encPair] at hdecF
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hc1, hc23⟩ := exact_cov_app hcov; obtain ⟨hc2, hc3⟩ := exact_cov_app hc23
        have hbody := runsWithin_letIn hdecS
          (runsWithin_letIn hdecF (runsWithin_reindexEnv hcallIdx (ih3.1 hc3)))
        have hcall := runsWithin_call2 (runsWithin_var A (encPair userCtx s) _ 1) hpair hbody
        have htot := rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (rw_exactBind_ok (runsWithin_reindexEnv huse1 (ih2.1 hc2)) hcall))
        have hov : 110 * (encPair (List.replicate r₁ true) (true :: va)).length +
            (110 * (encPair (List.replicate r₂ true) (true :: vb)).length +
              (1 + (1 + 1 + (26 * va.length + 18) + 1) +
                ((1 + 1 + (40 * (encPair va vb).length + 6) + 1) +
                  ((1 + 1 + (70 * (encPair va vb).length + 16) + 1) + 1) + 1) + 1) + 45) +
            45 + 5 ≤ 2 * K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact htot.mono (by have := exact_telesc_3 hr3 hr2 hr1 hKge hK2 hK3 hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm23⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
        · rcases exact_miss_split hm23 with hm2 | ⟨hc2, hm3⟩
          · exact neverOk_withDecFuel (neverOk_exactBind_right
              (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
              (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih2.2 hm2))))
          · exact neverOk_withDecFuel (neverOk_exactBind_right
              (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
              (neverOk_exactBind_right (runsWithin_reindexEnv huse1 (ih2.1 hc2))
                (neverOk_call2_body (runsWithin_var A (encPair userCtx s) _ 1) hpair
                  (neverOk_letIn_right hdecS (neverOk_letIn_right hdecF
                    (neverOk_reindexEnv hcallIdx (ih3.2 hm3)))))))

private theorem exact_case_iter2 {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {cnt i₁ i₂ s₁ s₂ : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m) (ihI : ∀ m ≤ f, ExactIterSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.iter2 cnt i₁ i₂ s₁ s₂) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.iter2 cnt i₁ i₂ s₁ s₂) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.iter2 cnt i₁ i₂ s₁ s₂))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.iter2 cnt i₁ i₂ s₁ s₂))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
  rcases hc : evalTerm H f userCtx env cnt with ⟨stc, rc, qsc⟩; rw [hc] at heq
  have hrc : rc ≤ f := by have := evalTerm_rem_le H f userCtx env cnt; rw [hc] at this; exact this
  have ihc := ihT f le_rfl B userCtx env cnt stc rc qsc hctx henv hconst.1 hc
  cases stc with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmiss)))⟩
    have hov : 5 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_timeout (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcov)))).mono
      (by have := exact_telesc_1 hrc hKge hov; dsimp only [K] at this; omega)
  | failed =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmiss)))⟩
    have hov : 40 * (encPair (List.replicate rc true) []).length + 20 + 5 ≤ K := by
      simp only [encPair_length, List.length_replicate, List.length_nil]
      dsimp only [K, exactStepK]; omega
    exact (rw_withDecFuel_succ (rw_exactBind_fail (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcov)))).mono
      (by have := exact_telesc_1 hrc hKge hov; dsimp only [K] at this; omega)
  | ok wc =>
    dsimp only at heq; rw [Nat.min_eq_left hrc] at heq
    rcases h1 : evalTerm H rc userCtx env i₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    have hr1 : r₁ ≤ rc := by have := evalTerm_rem_le H rc userCtx env i₁; rw [h1] at this; exact this
    have ih1 := ihT rc hrc B userCtx env i₁ st₁ r₁ qs₁ hctx henv hconst.2.1.1 h1
    have hKc : exactStepK (B + rc) s.length ≤ K := exactStepK_mono (by omega)
    have hwclen : wc.length ≤ B + (f - rc) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env cnt B henv hctx hconst.1
      rw [hc] at hb; exact hb.1 wc rfl
    have huse1 := idxUseRem1_agree f rc wc env
    cases st₁ with
    | timeout =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hcc, hc1⟩ := exact_cov_app hcov
        have hov : 110 * (encPair (List.replicate rc true) (true :: wc)).length + 5 + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons]
          dsimp only [K, exactStepK]; omega
        exact (rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
          (rw_exactBind_timeout (runsWithin_reindexEnv huse1 (ih1.1 hc1))))).mono
            (by have := exact_telesc_2 hr1 hrc hKge hKc hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hmc | ⟨hcc, hm1⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmc)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih1.2 hm1))))
    | failed =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
      · obtain ⟨hcc, hc1⟩ := exact_cov_app hcov
        have hov : 110 * (encPair (List.replicate rc true) (true :: wc)).length +
            (40 * (encPair (List.replicate r₁ true) []).length + 20) + 45 + 5 ≤ K := by
          simp only [encPair_length, List.length_replicate, List.length_cons, List.length_nil]
          dsimp only [K, exactStepK]; omega
        exact (rw_withDecFuel_succ (rw_exactBind_ok
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
          (rw_exactBind_fail (runsWithin_reindexEnv huse1 (ih1.1 hc1))))).mono
            (by have := exact_telesc_2 hr1 hrc hKge hKc hov; dsimp only [K] at this; omega)
      · rcases exact_miss_split hmiss with hmc | ⟨hcc, hm1⟩
        · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmc)))
        · exact neverOk_withDecFuel (neverOk_exactBind_right (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
            (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih1.2 hm1))))
    | ok w₁ =>
      dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
      rcases h2 : evalTerm H r₁ userCtx env i₂ with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
      have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx env i₂; rw [h2] at this; exact this
      have ih2 := ihT r₁ (le_trans hr1 hrc) B userCtx env i₂ st₂ r₂ qs₂ hctx henv hconst.2.1.2 h2
      have hK1 : exactStepK (B + r₁) s.length ≤ K := exactStepK_mono (by omega)
      have hw1len : w₁.length ≤ B + (rc - r₁) := by
        have hb := (evalTerm_and_iter_word_len_bound H rc).1 userCtx env i₁ B henv hctx hconst.2.1.1
        rw [h1] at hb; exact hb.1 w₁ rfl
      have huse2 := idxUseRem2_agree f rc r₁ wc w₁ env
      cases st₂ with
      | timeout =>
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
        · obtain ⟨hcc, hc12⟩ := exact_cov_app hcov; obtain ⟨hc1, hc2⟩ := exact_cov_app hc12
          have hov : 110 * (encPair (List.replicate rc true) (true :: wc)).length +
              (110 * (encPair (List.replicate r₁ true) (true :: w₁)).length + 5 + 45) + 45 + 5 ≤ 2 * K := by
            simp only [encPair_length, List.length_replicate, List.length_cons]
            dsimp only [K, exactStepK]; omega
          exact (rw_withDecFuel_succ (rw_exactBind_ok
            (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
            (rw_exactBind_ok (runsWithin_reindexEnv huse1 (ih1.1 hc1))
              (rw_exactBind_timeout (runsWithin_reindexEnv huse2 (ih2.1 hc2)))))).mono
                (by have := exact_telesc_3 hr2 hr1 hrc hKge hKc hK1 hov; dsimp only [K] at this; omega)
        · rcases exact_miss_split hmiss with hmc | ⟨hcc, hm12⟩
          · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmc)))
          · rcases exact_miss_split hm12 with hm1 | ⟨hc1, hm2⟩
            · exact neverOk_withDecFuel (neverOk_exactBind_right
                (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih1.2 hm1))))
            · exact neverOk_withDecFuel (neverOk_exactBind_right
                (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                (neverOk_exactBind_right (runsWithin_reindexEnv huse1 (ih1.1 hc1))
                  (neverOk_exactBind_left (neverOk_reindexEnv huse2 (ih2.2 hm2)))))
      | failed =>
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
        · obtain ⟨hcc, hc12⟩ := exact_cov_app hcov; obtain ⟨hc1, hc2⟩ := exact_cov_app hc12
          have hov : 110 * (encPair (List.replicate rc true) (true :: wc)).length +
              (110 * (encPair (List.replicate r₁ true) (true :: w₁)).length +
                (40 * (encPair (List.replicate r₂ true) []).length + 20) + 45) + 45 + 5 ≤ 2 * K := by
            simp only [encPair_length, List.length_replicate, List.length_cons, List.length_nil]
            dsimp only [K, exactStepK]; omega
          exact (rw_withDecFuel_succ (rw_exactBind_ok
            (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
            (rw_exactBind_ok (runsWithin_reindexEnv huse1 (ih1.1 hc1))
              (rw_exactBind_fail (runsWithin_reindexEnv huse2 (ih2.1 hc2)))))).mono
                (by have := exact_telesc_3 hr2 hr1 hrc hKge hKc hK1 hov; dsimp only [K] at this; omega)
        · rcases exact_miss_split hmiss with hmc | ⟨hcc, hm12⟩
          · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmc)))
          · rcases exact_miss_split hm12 with hm1 | ⟨hc1, hm2⟩
            · exact neverOk_withDecFuel (neverOk_exactBind_right
                (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih1.2 hm1))))
            · exact neverOk_withDecFuel (neverOk_exactBind_right
                (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                (neverOk_exactBind_right (runsWithin_reindexEnv huse1 (ih1.1 hc1))
                  (neverOk_exactBind_left (neverOk_reindexEnv huse2 (ih2.2 hm2)))))
      | ok w₂ =>
        dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
        rcases h3 : evalIter2 H r₂ userCtx env s₁ s₂ wc.length w₁ w₂ with ⟨st₃, r₃, qs₃⟩
        rw [h3] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        have hr3 : r₃ ≤ r₂ := by
          have := evalIter2_rem_le H r₂ userCtx env s₁ s₂ wc.length w₁ w₂; rw [h3] at this; exact this
        have hw2len : w₂.length ≤ B + (r₁ - r₂) := by
          have hb := (evalTerm_and_iter_word_len_bound H r₁).1 userCtx env i₂ B henv hctx hconst.2.1.2
          rw [h2] at hb; exact hb.1 w₂ rfl
        let B₂ := B + (f - r₂)
        let envLoop := w₂ :: List.replicate r₂ true :: (true :: w₂) ::
          encPair (List.replicate r₂ true) (true :: w₂) ::
          w₁ :: List.replicate r₁ true :: (true :: w₁) ::
          encPair (List.replicate r₁ true) (true :: w₁) ::
          wc :: List.replicate rc true :: (true :: wc) ::
          encPair (List.replicate rc true) (true :: wc) ::
          List.replicate f true :: List.replicate (f + 1) true :: env
        have houter : ∀ i, envLoop.getD (i + 14) [] = env.getD i [] := fun _ => rfl
        have ih3 := ihI r₂ (le_trans hr2 (le_trans hr1 hrc)) B₂ userCtx env envLoop s₁ s₂
          wc.length [] w₁ w₂ st₃ r₃ qs₃ houter (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h3
        have hK2 : exactStepK (B₂ + r₂) s.length ≤ K := exactStepK_mono (by omega)
        have hinit2 := rw_exactWrapOk
          (rw_var_eq (env := envLoop) 1 (w := List.replicate r₂ true) rfl)
          (runsWithin_call2 (rw_var_eq (env := envLoop) 4 (w := w₁) rfl)
            (rw_var_eq (env := envLoop) 0 (w := w₂) rfl)
            (runsWithin_encPairTerm A (encPair userCtx s) w₁ w₂ []))
        refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
        · obtain ⟨hcc, hc123⟩ := exact_cov_app hcov; obtain ⟨hc1, hc23⟩ := exact_cov_app hc123
          obtain ⟨hc2, hc3⟩ := exact_cov_app hc23
          obtain ⟨outL, rl, hmatchL, heqL⟩ := ih3.1 hc3
          have hiterRW := runsWithin_iter2_oracleFree
            (runsWithin_var A (encPair userCtx s) envLoop 8)
            (runsWithin_constWord A (encPair userCtx s) envLoop []) hinit2 ⟨rl, heqL⟩
          have hfin_k : RunsWithin A ((6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length +
              (800 * (B + (f + 1)) + 400)) (encPair userCtx s) envLoop
              (exactBind (.iter2 (.var 8) (.constWord [])
                (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm))
                (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)))
                (exactWrapOk (.var 1) (.call1 (.var 0) decSndTerm)))
              (.ok (encodeExactOut st₃ (List.replicate r₃ true))) [] := by
            cases st₃ with
            | timeout =>
              dsimp only [exactIterFinalMatch] at hmatchL; subst hmatchL
              have hb := rw_exactBind_timeout (k := exactWrapOk (.var 1) (.call1 (.var 0) decSndTerm)) hiterRW
              exact hb.mono (by simp only [List.length_replicate]; omega)
            | failed =>
              dsimp only [exactIterFinalMatch] at hmatchL; subst hmatchL
              have hb := rw_exactBind_fail (k := exactWrapOk (.var 1) (.call1 (.var 0) decSndTerm)) hiterRW
              exact hb.mono (by simp only [encPair_length, List.length_replicate, List.length_nil]; omega)
            | ok v₂ =>
              rcases hmatchL with ⟨v₁, hv1l, rfl⟩
              have hv2l : v₂.length ≤ B₂ + (r₂ - r₃) := by
                have hbd := (evalTerm_and_iter_word_len_bound H r₂).2 userCtx env s₁ s₂
                  wc.length w₁ w₂ B₂ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                rw [h3] at hbd; exact hbd.1 v₂ rfl
              let envDone := encPair v₁ v₂ :: List.replicate r₃ true ::
                (true :: encPair v₁ v₂) ::
                encPair (List.replicate r₃ true) (true :: encPair v₁ v₂) :: envLoop
              have hds := runsWithin_call1
                (rw_var_eq (env := envDone) 0 (w := encPair v₁ v₂) rfl)
                (runsWithin_decSndTerm A (encPair userCtx s) (encPair v₁ v₂) [[]])
              rw [decSnd_encPair] at hds
              have hwrap := rw_exactWrapOk
                (rw_var_eq (env := envDone) 1 (w := List.replicate r₃ true) rfl) hds
              have hb := rw_exactBind_ok hiterRW hwrap
              have hlen_p : (encPair (List.replicate r₃ true) (true :: encPair v₁ v₂)).length =
                  2 * r₃ + 2 * v₁.length + v₂.length + 5 := by simp; omega
              have hlen_p2 : (encPair v₁ v₂).length = 2 * v₁.length + 2 + v₂.length :=
                encPair_length v₁ v₂
              exact hb.mono (by rw [hlen_p, hlen_p2]; simp only [List.length_replicate]; omega)
          have htot := rw_withDecFuel_succ (rw_exactBind_ok
            (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
            (rw_exactBind_ok (runsWithin_reindexEnv huse1 (ih1.1 hc1))
              (rw_exactBind_ok (runsWithin_reindexEnv huse2 (ih2.1 hc2)) hfin_k)))
          have hov : 110 * (encPair (List.replicate rc true) (true :: wc)).length +
              (110 * (encPair (List.replicate r₁ true) (true :: w₁)).length +
                (110 * (encPair (List.replicate r₂ true) (true :: w₂)).length +
                  (800 * (B + (f + 1)) + 400) + 45) + 45) + 45 + 5 ≤ 2 * K := by
            simp only [encPair_length, List.length_replicate, List.length_cons]
            dsimp only [K, exactStepK]; omega
          exact htot.mono
            (by have := exact_telesc_iter2 hr3 hr2 hr1 hrc hKge hKc hK1 hK2 hov; dsimp only [K] at this; linarith)
        · rcases exact_miss_split hmiss with hmc | ⟨hcc, hm123⟩
          · exact neverOk_withDecFuel (neverOk_exactBind_left (neverOk_reindexEnv (idxDrop1_agree f env) (ihc.2 hmc)))
          · rcases exact_miss_split hm123 with hm1 | ⟨hc1, hm23⟩
            · exact neverOk_withDecFuel (neverOk_exactBind_right
                (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                (neverOk_exactBind_left (neverOk_reindexEnv huse1 (ih1.2 hm1))))
            · rcases exact_miss_split hm23 with hm2 | ⟨hc2, hm3⟩
              · exact neverOk_withDecFuel (neverOk_exactBind_right
                  (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                  (neverOk_exactBind_right (runsWithin_reindexEnv huse1 (ih1.1 hc1))
                    (neverOk_exactBind_left (neverOk_reindexEnv huse2 (ih2.2 hm2)))))
              · exact neverOk_withDecFuel (neverOk_exactBind_right
                  (runsWithin_reindexEnv (idxDrop1_agree f env) (ihc.1 hcc))
                  (neverOk_exactBind_right (runsWithin_reindexEnv huse1 (ih1.1 hc1))
                    (neverOk_exactBind_right (runsWithin_reindexEnv huse2 (ih2.1 hc2))
                      (neverOk_exactBind_left (neverOk_iter2_loop
                        (runsWithin_var A (encPair userCtx s) envLoop 8)
                        (runsWithin_constWord A (encPair userCtx s) envLoop [])
                        hinit2 (ih3.2 hm3))))))

private theorem exact_case_catchFail {A H : Oracle} {s : Word} {f B : Nat}
    {userCtx : Word} {env : List Word} {e₁ e₂ : OracleTerm}
    {st : EvalOutcome} {rem : Nat} {qs : List Word}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m)
    (hctx : userCtx.length ≤ B) (henv : maxEnvLen env ≤ B)
    (hconst : maxConstLen (.catchFail e₁ e₂) ≤ B)
    (heq : evalTerm H (f + 1) userCtx env (.catchFail e₁ e₂) = (st, rem, qs)) :
    ((∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome) →
      RunsWithin A ((6 * (f + 1 - rem) + 1) * exactStepK (B + (f + 1)) s.length)
        (encPair userCtx s) (List.replicate (f + 1) true :: env) (evalExactTerm (.catchFail e₁ e₂))
        (.ok (encodeExactOut st (List.replicate rem true))) []) ∧
    ((∃ q ∈ qs, tableLookup (decodeTable s) q = none) →
      NeverOk A (encPair userCtx s) (List.replicate (f + 1) true :: env)
        (evalExactTerm (.catchFail e₁ e₂))) := by
  let K := exactStepK (B + (f + 1)) s.length
  have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
  simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm] at heq
  rcases h1 : evalTerm H f userCtx env e₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
  have hr1 : r₁ ≤ f := by have := evalTerm_rem_le H f userCtx env e₁; rw [h1] at this; exact this
  have ih1 := ihT f le_rfl B userCtx env e₁ st₁ r₁ qs₁ hctx henv hconst.1 h1
  cases st₁ with
  | timeout =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_letIn_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hite := runsWithin_ite (t := .letIn (.call1 (.var 0) decSndTerm)
      (.ite (.var 0) (.var 1) (.letIn (.call1 (.var 1) decFstTerm)
        (reindexEnv idxCatch (evalExactTerm e₂)))))
      (rw_var_eq (env := [] :: List.replicate f true :: List.replicate (f + 1) true :: env) 0 (w := []) rfl)
      (runsWithin_constWord A (encPair userCtx s) _ [])
    have htot := rw_withDecFuel_succ (runsWithin_letIn
      (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)) hite)
    have hov : 1 + 1 + 1 + 1 + 5 ≤ K := by dsimp only [K, exactStepK]; omega
    exact htot.mono (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | ok v₁ =>
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun hcov => ?_, fun hmiss =>
      neverOk_withDecFuel (neverOk_letIn_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hmiss)))⟩
    have hv1len : v₁.length ≤ B + (f - r₁) := by
      have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx env e₁ B henv hctx hconst.1
      rw [h1] at hb; exact hb.1 v₁ rfl
    let enc1 := encPair (List.replicate r₁ true) (true :: v₁)
    have hne : enc1.isEmpty = false := by
      cases h : enc1 with
      | nil => have := congrArg List.length h; simp [enc1] at this
      | cons _ _ => rfl
    have hsnd := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
      (enc1 :: List.replicate f true :: List.replicate (f + 1) true :: env) 0)
      (runsWithin_decSndTerm A (encPair userCtx s) enc1 [[]])
    have hsnd_eq : decSnd enc1 = true :: v₁ := decSnd_encPair _ _
    rw [hsnd_eq] at hsnd
    let envC1 := enc1 :: List.replicate f true :: List.replicate (f + 1) true :: env
    have hite2 := runsWithin_ite (e := .letIn (.call1 (.var 1) decFstTerm)
      (reindexEnv idxCatch (evalExactTerm e₂)))
      (rw_var_eq (A := A) (ctx := encPair userCtx s) (env := (true :: v₁) :: envC1) 0 (w := true :: v₁) rfl)
      (rw_var_eq (A := A) (ctx := encPair userCtx s) (env := (true :: v₁) :: envC1) 1 (w := enc1) rfl)
    have hlet2 := runsWithin_letIn hsnd hite2
    have hite1 := runsWithin_ite (e := .constWord [])
      (rw_var_eq (A := A) (ctx := encPair userCtx s) (env := envC1) 0 (w := enc1) rfl)
      (by simpa [hne] using hlet2)
    have htot := rw_withDecFuel_succ (runsWithin_letIn
      (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hcov)) hite1)
    have hov : 1 + ((1 + 1 + (40 * enc1.length + 6) + 1) + (1 + 1 + 1) + 1) + 1 + 1 + 5 ≤ K := by
      simp only [enc1, encPair_length, List.length_replicate, List.length_cons]
      dsimp only [K, exactStepK]; omega
    exact htot.mono (by have := exact_telesc_1 hr1 hKge hov; dsimp only [K] at this; omega)
  | failed =>
    dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
    rcases h2 : evalTerm H r₁ userCtx env e₂ with ⟨st₂, r₂, qs₂⟩
    rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le H r₁ userCtx env e₂; rw [h2] at this; exact this
    have ih2 := ihT r₁ hr1 B userCtx env e₂ st₂ r₂ qs₂ hctx henv hconst.2 h2
    have hK2 : exactStepK (B + r₁) s.length ≤ K := exactStepK_mono (by omega)
    let enc1 := encPair (List.replicate r₁ true) []
    have hne : enc1.isEmpty = false := by
      cases h : enc1 with
      | nil => have := congrArg List.length h; simp [enc1] at this
      | cons _ _ => rfl
    have hsnd := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
      (enc1 :: List.replicate f true :: List.replicate (f + 1) true :: env) 0)
      (runsWithin_decSndTerm A (encPair userCtx s) enc1 [[]])
    have hsnd_eq : decSnd enc1 = [] := decSnd_encPair _ _
    rw [hsnd_eq] at hsnd
    have hfst := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
      ([] :: enc1 :: List.replicate f true :: List.replicate (f + 1) true :: env) 1)
      (runsWithin_decFstTerm A (encPair userCtx s) enc1 [[]])
    have hfst_eq : decFst enc1 = List.replicate r₁ true := decFst_encPair _ _
    rw [hfst_eq] at hfst
    have hcat : ∀ i, (List.replicate r₁ true :: [] :: enc1 ::
        List.replicate f true :: List.replicate (f + 1) true :: env).getD (idxCatch i) [] =
        (List.replicate r₁ true :: env).getD i [] := by intro i; cases i <;> rfl
    refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
    · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
      have hlet3 := runsWithin_letIn hfst (runsWithin_reindexEnv hcat (ih2.1 hc2))
      have hite2 := runsWithin_ite (t := .var 1)
        (rw_var_eq 0 (w := []) rfl) hlet3
      have hlet2 := runsWithin_letIn hsnd hite2
      have hite1 := runsWithin_ite (e := .constWord [])
        (rw_var_eq 0 (w := enc1) rfl) (by simpa [hne] using hlet2)
      have htot := rw_withDecFuel_succ (runsWithin_letIn
        (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1)) hite1)
      have hov : 1 + ((1 + 1 + (40 * enc1.length + 6) + 1) +
          (1 + ((1 + 1 + (70 * enc1.length + 16) + 1) + 1) + 1) + 1) + 1 + 1 + 5 ≤ K := by
        simp only [enc1, encPair_length, List.length_replicate, List.length_nil]
        dsimp only [K, exactStepK]; omega
      exact htot.mono (by have := exact_telesc_2 hr2 hr1 hKge hK2 hov; dsimp only [K] at this; omega)
    · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
      · exact neverOk_withDecFuel (neverOk_letIn_left (neverOk_reindexEnv (idxDrop1_agree f env) (ih1.2 hm1)))
      · exact neverOk_withDecFuel (neverOk_letIn_right
          (runsWithin_reindexEnv (idxDrop1_agree f env) (ih1.1 hc1))
          (neverOk_ite_branch (rw_var_eq 0 (w := enc1) rfl) (by
            simp only [hne, Bool.false_eq_true, ite_false]
            exact neverOk_letIn_right hsnd (neverOk_ite_branch
              (rw_var_eq 0 (w := []) rfl)
              (neverOk_letIn_right hfst (neverOk_reindexEnv hcat (ih2.2 hm2)))))))

private theorem exact_case_iterStep {A H : Oracle} {s : Word} {f : Nat}
    (ihT : ∀ m ≤ f, ExactTermSpec A H s m) (ihI : ∀ m ≤ f, ExactIterSpec A H s m) :
    ExactIterSpec A H s (f + 1) := by
  intro B userCtx env outerEnv s₁ s₂ k a1Dummy a1 a2 st rem qs
    houter hctx henv ha1 ha2 hcs1 hcs2 hk heq
  cases k with
  | zero =>
    simp only [evalIter2, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨fun _ => ⟨_, (6 * (f + 1 - (f + 1)) + 2) * exactStepK (B + (f + 1)) s.length,
      ⟨a1, by omega, rfl⟩, by simp [evalIter2]⟩, fun ⟨_, hq, _⟩ => by cases hq⟩
  | succ k' =>
    simp only [evalIter2, bindEval] at heq
    let K := exactStepK (B + (f + 1)) s.length
    have hKge : exactStepK (B + f) s.length ≤ K := exactStepK_mono (by omega)
    have henv0 : maxEnvLen (a1 :: a2 :: env) ≤ B := by
      simp only [maxEnvLen, Nat.max_le]; exact ⟨ha1, ha2, henv⟩
    rcases h1 : evalTerm H f userCtx (a1 :: a2 :: env) s₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
    have hr1 : r₁ ≤ f := by
      have := evalTerm_rem_le H f userCtx (a1 :: a2 :: env) s₁; rw [h1] at this; exact this
    have ih1 := ihT f le_rfl B userCtx (a1 :: a2 :: env) s₁ st₁ r₁ qs₁ hctx henv0 hcs1 h1
    let acc2 := encPair (List.replicate (f + 1) true) (true :: encPair a1 a2)
    have hne_acc : acc2.isEmpty = false := by
      cases h : acc2 with
      | nil => have := congrArg List.length h; simp [acc2] at this
      | cons _ _ => rfl
    have hlen_acc : acc2.length = 2 * (f + 1) + 2 * a1.length + a2.length + 5 := by
      simp [acc2]; omega
    let envStep := a1 :: a2 :: encPair a1 a2 :: List.replicate f true ::
      List.replicate (f + 1) true :: (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv
    have hs1Idx : ∀ i, envStep.getD (idxIterS1 i) [] =
        (List.replicate f true :: a1 :: a2 :: env).getD i [] := by
      intro i; cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i with | zero => rfl | succ j => exact houter j
    have hwrapStep : ∀ {cB : Nat} {outB : Word},
        RunsWithin A cB (encPair userCtx s) envStep
          (exactBind (reindexEnv idxIterS1 (evalExactTerm s₁))
            (exactBind (reindexEnv idxIterS2 (evalExactTerm s₂))
              (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm)))) (.ok outB) [] →
        RunsWithin A (cB + 110 * acc2.length + 110 * (encPair a1 a2).length + 100)
          (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv)
          (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) (.ok outB) [] := by
      intro cB outB hB
      have hv1 := runsWithin_var A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) 1
      have hsnd := runsWithin_call1 hv1 (runsWithin_decSndTerm A (encPair userCtx s) acc2 [[]])
      have hsnd_eq : decSnd acc2 = true :: encPair a1 a2 := decSnd_encPair _ _
      rw [hsnd_eq] at hsnd
      have hfst := runsWithin_call1
        (runsWithin_var A (encPair userCtx s)
          ((true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 2)
        (runsWithin_decFstTerm A (encPair userCtx s) acc2 [[]])
      have hfst_eq : decFst acc2 = List.replicate (f + 1) true := decFst_encPair _ _
      rw [hfst_eq] at hfst
      have htailF := runsWithin_tailWord (runsWithin_var A (encPair userCtx s)
        (List.replicate (f + 1) true :: (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 0)
      have htailP := runsWithin_tailWord (runsWithin_var A (encPair userCtx s)
        (List.replicate f true :: List.replicate (f + 1) true ::
          (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 2)
      have hdecS2 := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
        (encPair a1 a2 :: List.replicate f true :: List.replicate (f + 1) true ::
          (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 0)
        (runsWithin_decSndTerm A (encPair userCtx s) (encPair a1 a2) [[]])
      rw [decSnd_encPair] at hdecS2
      have hdecF2 := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
        (a2 :: encPair a1 a2 :: List.replicate f true :: List.replicate (f + 1) true ::
          (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 1)
        (runsWithin_decFstTerm A (encPair userCtx s) (encPair a1 a2) [[]])
      rw [decFst_encPair] at hdecF2
      have h6 := runsWithin_letIn hdecF2 hB
      have h5 := runsWithin_letIn hdecS2 h6
      have h4 := runsWithin_letIn htailP h5
      have h3 := runsWithin_letIn htailF h4
      have hite3 := runsWithin_ite (e := .constWord [])
        (runsWithin_var A (encPair userCtx s)
          (List.replicate (f + 1) true :: (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 0)
        (by simpa [List.replicate_succ] using h3)
      have h2 := runsWithin_letIn hfst (by simpa [List.replicate_succ] using hite3)
      have hite2 := runsWithin_ite (e := .var 2)
        (runsWithin_var A (encPair userCtx s)
          ((true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 0) h2
      have h1' := runsWithin_letIn hsnd hite2
      have hite1 := runsWithin_ite (e := .constWord []) hv1 (by simpa [hne_acc] using h1')
      simpa [exactIterStep] using hite1.mono (by omega)
    have hneverStep :
        NeverOk A (encPair userCtx s) envStep
          (exactBind (reindexEnv idxIterS1 (evalExactTerm s₁))
            (exactBind (reindexEnv idxIterS2 (evalExactTerm s₂))
              (exactWrapOk (.var 1) (.call2 (.var 4) (.var 0) encPairTerm)))) →
        NeverOk A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv)
          (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) := by
      intro hNB
      have hv1 := rw_var_eq (A := A) (ctx := encPair userCtx s)
        (env := a1Dummy :: acc2 :: outerEnv) 1 (w := acc2) rfl
      apply neverOk_ite_branch hv1; simp only [hne_acc, Bool.false_eq_true, ite_false]
      have hsnd := runsWithin_call1 hv1 (runsWithin_decSndTerm A (encPair userCtx s) acc2 [[]])
      have hsnd_eq : decSnd acc2 = true :: encPair a1 a2 := decSnd_encPair _ _
      rw [hsnd_eq] at hsnd
      apply neverOk_letIn_right hsnd
      apply neverOk_ite_branch (rw_var_eq (env := (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv)
        0 (w := true :: encPair a1 a2) rfl)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      have hfst := runsWithin_call1
        (rw_var_eq (env := (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 2 (w := acc2) rfl)
        (runsWithin_decFstTerm A (encPair userCtx s) acc2 [[]])
      have hfst_eq : decFst acc2 = List.replicate (f + 1) true := decFst_encPair _ _
      rw [hfst_eq] at hfst
      apply neverOk_letIn_right hfst
      apply neverOk_ite_branch (rw_var_eq
        (env := List.replicate (f + 1) true :: (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv)
        0 (w := List.replicate (f + 1) true) rfl)
      simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      have htailF : RunsWithin A 2 (encPair userCtx s)
          (List.replicate (f + 1) true :: (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv)
          (.tailWord (.var 0)) (.ok (List.replicate f true)) [] :=
        runsWithin_tailWord (runsWithin_var A (encPair userCtx s) _ 0)
      apply neverOk_letIn_right htailF
      have htailP : RunsWithin A 2 (encPair userCtx s)
          (List.replicate f true :: List.replicate (f + 1) true ::
            (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv)
          (.tailWord (.var 2)) (.ok (encPair a1 a2)) [] :=
        runsWithin_tailWord (runsWithin_var A (encPair userCtx s) _ 2)
      apply neverOk_letIn_right htailP
      have hdecS2 := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
        (encPair a1 a2 :: List.replicate f true :: List.replicate (f + 1) true ::
          (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 0)
        (runsWithin_decSndTerm A (encPair userCtx s) (encPair a1 a2) [[]])
      rw [decSnd_encPair] at hdecS2
      apply neverOk_letIn_right hdecS2
      have hdecF2 := runsWithin_call1 (runsWithin_var A (encPair userCtx s)
        (a2 :: encPair a1 a2 :: List.replicate f true :: List.replicate (f + 1) true ::
          (true :: encPair a1 a2) :: a1Dummy :: acc2 :: outerEnv) 1)
        (runsWithin_decFstTerm A (encPair userCtx s) (encPair a1 a2) [[]])
      rw [decFst_encPair] at hdecF2
      exact neverOk_letIn_right hdecF2 hNB
    cases st₁ with
    | timeout =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => neverOkIter_step_fail2
        (runsWithin_constWord A (encPair userCtx s) _ [])
        (hneverStep (neverOk_exactBind_left (neverOk_reindexEnv hs1Idx (ih1.2 hmiss))))⟩
      have hs := hwrapStep (rw_exactBind_timeout (runsWithin_reindexEnv hs1Idx (ih1.1 hcov)))
      let cS := (6 * (f - r₁) + 1) * exactStepK (B + f) s.length + 5 +
        110 * acc2.length + 110 * (encPair a1 a2).length + 100
      have hbd : 1 + cS + k' * 6 + 1 ≤ (6 * (f + 1 - r₁) + 2) * K := by
        have hov : 1 + 5 + 110 * acc2.length + 110 * (encPair a1 a2).length + 100 + k' * 6 + 1 ≤ K := by
          rw [hlen_acc, encPair_length]; dsimp only [K, exactStepK]; omega
        have ht := exact_telesc_1 hr1 hKge hov
        have hKp : 0 ≤ K := Nat.zero_le _; dsimp only [cS]; linarith
      obtain ⟨ra, hra_ge, hra_le, heqa⟩ :=
        (runsWithin_constWord A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) []).eval_ge
          (by omega : 1 ≤ (6 * (f + 1 - r₁) + 2) * K - 1)
      obtain ⟨rb, hrb_ge, hrb_le, heqb⟩ := hs.eval_ge (by omega : cS ≤ ra)
      obtain ⟨rc, heqc⟩ := exactIter_dead_timeout A (encPair userCtx s) outerEnv
        (evalExactTerm s₁) (evalExactTerm s₂) k' []
      have hadd := (evalTerm_and_iter_fuel_add A (rb - k' * 6) (k' * 6)).2
        (encPair userCtx s) outerEnv (.constWord [])
        (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k' [] [] (.ok []) rc []
        (ok_ne_timeout _) heqc
      rw [show k' * 6 + (rb - k' * 6) = rb by omega] at hadd
      refine ⟨[], rc + (rb - k' * 6), rfl, ?_⟩
      change evalIter2 A ((6 * (f + 1 - r₁) + 2) * K) (encPair userCtx s) outerEnv
        (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) (k' + 1) a1Dummy acc2 = _
      rw [show (6 * (f + 1 - r₁) + 2) * K = ((6 * (f + 1 - r₁) + 2) * K - 1) + 1 by
        have hKp : 1 ≤ K := by dsimp only [K, exactStepK]; omega
        have := Nat.mul_pos (by omega : 0 < 6 * (f + 1 - r₁) + 2) hKp; omega, evalIter2]
      simp only [bindEval, heqa, Nat.min_eq_left hra_le, heqb, Nat.min_eq_left hrb_le, hadd,
        List.nil_append]
    | failed =>
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun hcov => ?_, fun hmiss => neverOkIter_step_fail2
        (runsWithin_constWord A (encPair userCtx s) _ [])
        (hneverStep (neverOk_exactBind_left (neverOk_reindexEnv hs1Idx (ih1.2 hmiss))))⟩
      have hs := hwrapStep (rw_exactBind_fail (runsWithin_reindexEnv hs1Idx (ih1.1 hcov)))
      let cS := (6 * (f - r₁) + 1) * exactStepK (B + f) s.length +
        40 * (encPair (List.replicate r₁ true) []).length + 20 +
        110 * acc2.length + 110 * (encPair a1 a2).length + 100
      have hdead : k' * (85 * (List.replicate r₁ true).length + 110) ≤ K := by
        simp only [List.length_replicate]
        have hmul : k' * (85 * r₁ + 110) ≤ (B + (f + 1)) * (85 * (B + (f + 1)) + 110) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hexp : (B + (f + 1)) * (85 * (B + (f + 1)) + 110) =
            85 * ((B + (f + 1)) * (B + (f + 1))) + 110 * (B + (f + 1)) := by ring
        have hW : 85 * ((B + (f + 1)) * (B + (f + 1))) + 110 * (B + (f + 1)) ≤ K := by
          dsimp only [K, exactStepK]
          have hassoc : 300 * (B + (f + 1)) * (B + (f + 1)) = 300 * ((B + (f + 1)) * (B + (f + 1))) := by ring
          rw [hassoc]; omega
        omega
      have hbd : 1 + cS + k' * (85 * (List.replicate r₁ true).length + 110) + 1 ≤
          (6 * (f + 1 - r₁) + 2) * K := by
        have hov1 : 1 + 40 * (encPair (List.replicate r₁ true) []).length + 20 +
            110 * acc2.length + 110 * (encPair a1 a2).length + 100 + 1 ≤ K := by
          rw [hlen_acc, encPair_length, encPair_length]; simp only [List.length_replicate, List.length_nil]
          dsimp only [K, exactStepK]; omega
        have hm := Nat.mul_le_mul_left (6 * (f - r₁) + 1) hKge
        have hex : (6 * (f + 1 - r₁) + 2) * K = (6 * (f - r₁) + 1) * K + 7 * K := by
          rw [show 6 * (f + 1 - r₁) + 2 = (6 * (f - r₁) + 1) + 7 by omega, Nat.add_mul]
        dsimp only [cS]; omega
      obtain ⟨ra, hra_ge, hra_le, heqa⟩ :=
        (runsWithin_constWord A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) []).eval_ge
          (by omega : 1 ≤ (6 * (f + 1 - r₁) + 2) * K - 1)
      obtain ⟨rb, hrb_ge, hrb_le, heqb⟩ := hs.eval_ge (by omega : cS ≤ ra)
      obtain ⟨rc, heqc⟩ := exactIter_dead_failed A (encPair userCtx s) outerEnv
        (evalExactTerm s₁) (evalExactTerm s₂) k' [] (List.replicate r₁ true)
      have hadd := (evalTerm_and_iter_fuel_add A
        (rb - k' * (85 * (List.replicate r₁ true).length + 110))
        (k' * (85 * (List.replicate r₁ true).length + 110))).2
        (encPair userCtx s) outerEnv (.constWord [])
        (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k' []
        (encPair (List.replicate r₁ true) []) (.ok (encPair (List.replicate r₁ true) [])) rc []
        (ok_ne_timeout _) heqc
      rw [show k' * (85 * (List.replicate r₁ true).length + 110) +
        (rb - k' * (85 * (List.replicate r₁ true).length + 110)) = rb by omega] at hadd
      refine ⟨encPair (List.replicate r₁ true) [],
        rc + (rb - k' * (85 * (List.replicate r₁ true).length + 110)), rfl, ?_⟩
      change evalIter2 A ((6 * (f + 1 - r₁) + 2) * K) (encPair userCtx s) outerEnv
        (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) (k' + 1) a1Dummy acc2 = _
      rw [show (6 * (f + 1 - r₁) + 2) * K = ((6 * (f + 1 - r₁) + 2) * K - 1) + 1 by
        have hKp : 1 ≤ K := by dsimp only [K, exactStepK]; omega
        have := Nat.mul_pos (by omega : 0 < 6 * (f + 1 - r₁) + 2) hKp; omega, evalIter2]
      simp only [bindEval, heqa, Nat.min_eq_left hra_le, heqb, Nat.min_eq_left hrb_le, hadd,
        List.nil_append]
    | ok v₁ =>
      dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
      rcases h2 : evalTerm H r₁ userCtx (a1 :: a2 :: env) s₂ with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
      have hr2 : r₂ ≤ r₁ := by
        have := evalTerm_rem_le H r₁ userCtx (a1 :: a2 :: env) s₂; rw [h2] at this; exact this
      have ih2 := ihT r₁ hr1 B userCtx (a1 :: a2 :: env) s₂ st₂ r₂ qs₂ hctx henv0 hcs2 h2
      have hK2 : exactStepK (B + r₁) s.length ≤ K := exactStepK_mono (by omega)
      have hv1len : v₁.length ≤ B + (f - r₁) := by
        have hb := (evalTerm_and_iter_word_len_bound H f).1 userCtx (a1 :: a2 :: env) s₁ B henv0 hctx hcs1
        rw [h1] at hb; exact hb.1 v₁ rfl
      have hs2Idx : ∀ i, (v₁ :: List.replicate r₁ true :: (true :: v₁) ::
          encPair (List.replicate r₁ true) (true :: v₁) :: envStep).getD (idxIterS2 i) [] =
          (List.replicate r₁ true :: a1 :: a2 :: env).getD i [] := by
        intro i; cases i with
        | zero => rfl
        | succ i => cases i with
          | zero => rfl
          | succ i => cases i with | zero => rfl | succ j => exact houter j
      cases st₂ with
      | timeout =>
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
        · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
          have hs := hwrapStep (rw_exactBind_ok (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
            (rw_exactBind_timeout (runsWithin_reindexEnv hs2Idx (ih2.1 hc2))))
          let cS := (6 * (f - r₁) + 1) * exactStepK (B + f) s.length +
            110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
            ((6 * (r₁ - r₂) + 1) * exactStepK (B + r₁) s.length + 5) + 45 +
            110 * acc2.length + 110 * (encPair a1 a2).length + 100
          have hbd : 1 + cS + k' * 6 + 1 ≤ (6 * (f + 1 - r₂) + 2) * K := by
            have hov : 1 + 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length + 5 + 45 +
                110 * acc2.length + 110 * (encPair a1 a2).length + 100 + k' * 6 + 1 ≤ K := by
              rw [hlen_acc, encPair_length, encPair_length]; simp only [List.length_replicate, List.length_cons]
              dsimp only [K, exactStepK]; omega
            have ht := exact_telesc_2 hr2 hr1 hKge hK2 hov
            have hKp : 0 ≤ K := Nat.zero_le _; dsimp only [cS]; linarith
          obtain ⟨ra, hra_ge, hra_le, heqa⟩ :=
            (runsWithin_constWord A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) []).eval_ge
              (by omega : 1 ≤ (6 * (f + 1 - r₂) + 2) * K - 1)
          obtain ⟨rb, hrb_ge, hrb_le, heqb⟩ := hs.eval_ge (by omega : cS ≤ ra)
          obtain ⟨rc, heqc⟩ := exactIter_dead_timeout A (encPair userCtx s) outerEnv
            (evalExactTerm s₁) (evalExactTerm s₂) k' []
          have hadd := (evalTerm_and_iter_fuel_add A (rb - k' * 6) (k' * 6)).2
            (encPair userCtx s) outerEnv (.constWord [])
            (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k' [] [] (.ok []) rc []
            (ok_ne_timeout _) heqc
          rw [show k' * 6 + (rb - k' * 6) = rb by omega] at hadd
          refine ⟨[], rc + (rb - k' * 6), rfl, ?_⟩
          change evalIter2 A ((6 * (f + 1 - r₂) + 2) * K) (encPair userCtx s) outerEnv
            (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) (k' + 1) a1Dummy acc2 = _
          rw [show (6 * (f + 1 - r₂) + 2) * K = ((6 * (f + 1 - r₂) + 2) * K - 1) + 1 by
        have hKp : 1 ≤ K := by dsimp only [K, exactStepK]; omega
        have := Nat.mul_pos (by omega : 0 < 6 * (f + 1 - r₂) + 2) hKp; omega, evalIter2]
          simp only [bindEval, heqa, Nat.min_eq_left hra_le, heqb, Nat.min_eq_left hrb_le, hadd,
            List.nil_append]
        · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
          · exact neverOkIter_step_fail2 (runsWithin_constWord A (encPair userCtx s) _ [])
              (hneverStep (neverOk_exactBind_left (neverOk_reindexEnv hs1Idx (ih1.2 hm1))))
          · exact neverOkIter_step_fail2 (runsWithin_constWord A (encPair userCtx s) _ [])
              (hneverStep (neverOk_exactBind_right (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
                (neverOk_exactBind_left (neverOk_reindexEnv hs2Idx (ih2.2 hm2)))))
      | failed =>
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
        · obtain ⟨hc1, hc2⟩ := exact_cov_app hcov
          have hs := hwrapStep (rw_exactBind_ok (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
            (rw_exactBind_fail (runsWithin_reindexEnv hs2Idx (ih2.1 hc2))))
          let cS := (6 * (f - r₁) + 1) * exactStepK (B + f) s.length +
            110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
            ((6 * (r₁ - r₂) + 1) * exactStepK (B + r₁) s.length +
              40 * (encPair (List.replicate r₂ true) []).length + 20) + 45 +
            110 * acc2.length + 110 * (encPair a1 a2).length + 100
          have hdead : k' * (85 * (List.replicate r₂ true).length + 110) ≤ K := by
            simp only [List.length_replicate]
            have hmul : k' * (85 * r₂ + 110) ≤ (B + (f + 1)) * (85 * (B + (f + 1)) + 110) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hexp : (B + (f + 1)) * (85 * (B + (f + 1)) + 110) =
                85 * ((B + (f + 1)) * (B + (f + 1))) + 110 * (B + (f + 1)) := by ring
            have hW : 85 * ((B + (f + 1)) * (B + (f + 1))) + 110 * (B + (f + 1)) ≤ K := by
              dsimp only [K, exactStepK]
              have hassoc : 300 * (B + (f + 1)) * (B + (f + 1)) = 300 * ((B + (f + 1)) * (B + (f + 1))) := by ring
              rw [hassoc]; omega
            omega
          have hbd : 1 + cS + k' * (85 * (List.replicate r₂ true).length + 110) + 1 ≤
              (6 * (f + 1 - r₂) + 2) * K := by
            have hov1 : 1 + 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
                40 * (encPair (List.replicate r₂ true) []).length + 20 + 45 +
                110 * acc2.length + 110 * (encPair a1 a2).length + 100 + 1 ≤ K := by
              rw [hlen_acc, encPair_length, encPair_length, encPair_length]
              simp only [List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [K, exactStepK]; omega
            have hm1 := Nat.mul_le_mul_left (6 * (f - r₁) + 1) hKge
            have hm2 := Nat.mul_le_mul_left (6 * (r₁ - r₂) + 1) hK2
            have hex : (6 * (f + 1 - r₂) + 2) * K =
                (6 * (f - r₁) + 1) * K + (6 * (r₁ - r₂) + 1) * K + 6 * K := by
              rw [show 6 * (f + 1 - r₂) + 2 = (6 * (f - r₁) + 1) + (6 * (r₁ - r₂) + 1) + 6 by omega,
                Nat.add_mul, Nat.add_mul]
            dsimp only [cS]; omega
          obtain ⟨ra, hra_ge, hra_le, heqa⟩ :=
            (runsWithin_constWord A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) []).eval_ge
              (by omega : 1 ≤ (6 * (f + 1 - r₂) + 2) * K - 1)
          obtain ⟨rb, hrb_ge, hrb_le, heqb⟩ := hs.eval_ge (by omega : cS ≤ ra)
          obtain ⟨rc, heqc⟩ := exactIter_dead_failed A (encPair userCtx s) outerEnv
            (evalExactTerm s₁) (evalExactTerm s₂) k' [] (List.replicate r₂ true)
          have hadd := (evalTerm_and_iter_fuel_add A
            (rb - k' * (85 * (List.replicate r₂ true).length + 110))
            (k' * (85 * (List.replicate r₂ true).length + 110))).2
            (encPair userCtx s) outerEnv (.constWord [])
            (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k' []
            (encPair (List.replicate r₂ true) []) (.ok (encPair (List.replicate r₂ true) [])) rc []
            (ok_ne_timeout _) heqc
          rw [show k' * (85 * (List.replicate r₂ true).length + 110) +
            (rb - k' * (85 * (List.replicate r₂ true).length + 110)) = rb by omega] at hadd
          refine ⟨encPair (List.replicate r₂ true) [],
            rc + (rb - k' * (85 * (List.replicate r₂ true).length + 110)), rfl, ?_⟩
          change evalIter2 A ((6 * (f + 1 - r₂) + 2) * K) (encPair userCtx s) outerEnv
            (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) (k' + 1) a1Dummy acc2 = _
          rw [show (6 * (f + 1 - r₂) + 2) * K = ((6 * (f + 1 - r₂) + 2) * K - 1) + 1 by
        have hKp : 1 ≤ K := by dsimp only [K, exactStepK]; omega
        have := Nat.mul_pos (by omega : 0 < 6 * (f + 1 - r₂) + 2) hKp; omega, evalIter2]
          simp only [bindEval, heqa, Nat.min_eq_left hra_le, heqb, Nat.min_eq_left hrb_le, hadd,
            List.nil_append]
        · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm2⟩
          · exact neverOkIter_step_fail2 (runsWithin_constWord A (encPair userCtx s) _ [])
              (hneverStep (neverOk_exactBind_left (neverOk_reindexEnv hs1Idx (ih1.2 hm1))))
          · exact neverOkIter_step_fail2 (runsWithin_constWord A (encPair userCtx s) _ [])
              (hneverStep (neverOk_exactBind_right (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
                (neverOk_exactBind_left (neverOk_reindexEnv hs2Idx (ih2.2 hm2)))))
      | ok v₂ =>
        dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
        rcases h3 : evalIter2 H r₂ userCtx env s₁ s₂ k' v₁ v₂ with ⟨st₃, r₃, qs₃⟩
        rw [h3] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        have hr3 : r₃ ≤ r₂ := by
          have := evalIter2_rem_le H r₂ userCtx env s₁ s₂ k' v₁ v₂; rw [h3] at this; exact this
        have hv2len : v₂.length ≤ B + (r₁ - r₂) := by
          have hb := (evalTerm_and_iter_word_len_bound H r₁).1 userCtx (a1 :: a2 :: env) s₂ B henv0 hctx hcs2
          rw [h2] at hb; exact hb.1 v₂ rfl
        let B₂ := B + (f - r₂)
        have ih3 := ihI r₂ (le_trans hr2 hr1) B₂ userCtx env outerEnv s₁ s₂ k' [] v₁ v₂
          st₃ r₃ qs₃ houter (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) h3
        have hK3 : exactStepK (B₂ + r₂) s.length ≤ K := exactStepK_mono (by omega)
        refine ⟨fun hcov => ?_, fun hmiss => ?_⟩
        · obtain ⟨hc1, hc23⟩ := exact_cov_app hcov; obtain ⟨hc2, hc3⟩ := exact_cov_app hc23
          have hs := hwrapStep (rw_exactBind_ok (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
            (rw_exactBind_ok (runsWithin_reindexEnv hs2Idx (ih2.1 hc2))
              (rw_exactWrapOk (rw_var_eq 1 (w := List.replicate r₂ true) rfl)
                (runsWithin_call2 (rw_var_eq 4 (w := v₁) rfl) (rw_var_eq 0 (w := v₂) rfl)
                  (runsWithin_encPairTerm A (encPair userCtx s) v₁ v₂ [])))))
          obtain ⟨outL, rl, hmatchL, heqL⟩ := ih3.1 hc3
          let cS := (6 * (f - r₁) + 1) * exactStepK (B + f) s.length +
            110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
            ((6 * (r₁ - r₂) + 1) * exactStepK (B + r₁) s.length +
              110 * (encPair (List.replicate r₂ true) (true :: v₂)).length +
              (1 + ((1 + 1 + (26 * v₁.length + 18) + 1) + 1) +
                (26 * (List.replicate r₂ true).length + 18) + 1) + 45) + 45 +
            110 * acc2.length + 110 * (encPair a1 a2).length + 100
          have hbd : 1 + cS + (6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length + 1 ≤
              (6 * (f + 1 - r₃) + 2) * K := by
            have hov : 1 + 110 * (encPair (List.replicate r₁ true) (true :: v₁)).length +
                110 * (encPair (List.replicate r₂ true) (true :: v₂)).length +
                (1 + ((1 + 1 + (26 * v₁.length + 18) + 1) + 1) +
                  (26 * (List.replicate r₂ true).length + 18) + 1) + 45 + 45 +
                110 * acc2.length + 110 * (encPair a1 a2).length + 100 + 1 ≤ 2 * K := by
              rw [hlen_acc, encPair_length, encPair_length, encPair_length]
              simp only [List.length_replicate, List.length_cons]
              dsimp only [K, exactStepK]; omega
            have ht := exact_telesc_loop hr3 hr2 hr1 hKge hK2 hK3 hov
            dsimp only [cS]; omega
          obtain ⟨ra, hra_ge, hra_le, heqa⟩ :=
            (runsWithin_constWord A (encPair userCtx s) (a1Dummy :: acc2 :: outerEnv) []).eval_ge
              (by omega : 1 ≤ (6 * (f + 1 - r₃) + 2) * K - 1)
          obtain ⟨rb, hrb_ge, hrb_le, heqb⟩ := hs.eval_ge (by omega : cS ≤ ra)
          have hadd := (evalTerm_and_iter_fuel_add A
            (rb - (6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length)
            ((6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length)).2
            (encPair userCtx s) outerEnv (.constWord [])
            (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) k' []
            (encPair (List.replicate r₂ true) (true :: encPair v₁ v₂))
            (.ok outL) rl [] (ok_ne_timeout _) heqL
          rw [show (6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length +
            (rb - (6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length) = rb by omega] at hadd
          have hmatch' : exactIterFinalMatch st₃ r₃ (B + (f + 1 - r₃)) outL := by
            cases st₃ with
            | timeout | failed => exact hmatchL
            | ok vout =>
              rcases hmatchL with ⟨vf, hvl, hEq⟩
              exact ⟨vf, by dsimp only [B₂] at hvl; omega, hEq⟩
          refine ⟨outL, rl + (rb - (6 * (r₂ - r₃) + 2) * exactStepK (B₂ + r₂) s.length), hmatch', ?_⟩
          change evalIter2 A ((6 * (f + 1 - r₃) + 2) * K) (encPair userCtx s) outerEnv
            (.constWord []) (exactIterStep (evalExactTerm s₁) (evalExactTerm s₂)) (k' + 1) a1Dummy acc2 = _
          rw [show (6 * (f + 1 - r₃) + 2) * K = ((6 * (f + 1 - r₃) + 2) * K - 1) + 1 by
        have hKp : 1 ≤ K := by dsimp only [K, exactStepK]; omega
        have := Nat.mul_pos (by omega : 0 < 6 * (f + 1 - r₃) + 2) hKp; omega, evalIter2]
          simp only [bindEval, heqa, Nat.min_eq_left hra_le, heqb, Nat.min_eq_left hrb_le, hadd,
            List.nil_append]
        · rcases exact_miss_split hmiss with hm1 | ⟨hc1, hm23⟩
          · exact neverOkIter_step_fail2 (runsWithin_constWord A (encPair userCtx s) _ [])
              (hneverStep (neverOk_exactBind_left (neverOk_reindexEnv hs1Idx (ih1.2 hm1))))
          · rcases exact_miss_split hm23 with hm2 | ⟨hc2, hm3⟩
            · exact neverOkIter_step_fail2 (runsWithin_constWord A (encPair userCtx s) _ [])
                (hneverStep (neverOk_exactBind_right (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
                  (neverOk_exactBind_left (neverOk_reindexEnv hs2Idx (ih2.2 hm2)))))
            · exact neverOkIter_step_tail (runsWithin_constWord A (encPair userCtx s) _ [])
                (hwrapStep (rw_exactBind_ok (runsWithin_reindexEnv hs1Idx (ih1.1 hc1))
                  (rw_exactBind_ok (runsWithin_reindexEnv hs2Idx (ih2.1 hc2))
                    (rw_exactWrapOk (rw_var_eq 1 (w := List.replicate r₂ true) rfl)
                      (runsWithin_call2 (rw_var_eq 4 (w := v₁) rfl) (rw_var_eq 0 (w := v₂) rfl)
                        (runsWithin_encPairTerm A (encPair userCtx s) v₁ v₂ []))))))
                (ih3.2 hm3)

/-- **Exact Mutual Soundness & Completeness Theorem (`evalTerm_evalExactTerm`)**:
For any consistent table `s` (`T := decodeTable s`) and oracle `H` agreeing with `T`
(`∀ p ∈ T, H p.1 = p.2`), evaluating `evalExactTerm e` with `ctx = encPair userCtx s` and
`env = List.replicate f true :: origEnv` satisfies BOTH:
- **Covered trace (`∀ q ∈ qs, (tableLookup T q).isSome`):** halts with
  `.ok (encodeExactOut st (List.replicate rem true))` in fuel
  `(6 * (f - rem) + 1) * exactStepK (B + f) s.length`.
- **Uncovered trace (`∃ q ∈ qs, tableLookup T q = none`):** never produces `.ok _` at ANY fuel
  (`NeverOk`). -/
theorem evalTerm_evalExactTerm (A H : Oracle) (s : Word)
    (hH : ∀ p ∈ decodeTable s, H p.1 = p.2) :
    ∀ (f : Nat), ExactTermSpec A H s f ∧ ExactIterSpec A H s f := by
  intro f
  induction f using Nat.strong_induction_on with
  | h fuel ih =>
    cases fuel with
    | zero =>
      refine ⟨fun B userCtx env e st rem qs _ _ _ heq => ?_, exact_case_zero_iter A H s⟩
      simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun _ => ?_, fun ⟨_, hq, _⟩ => by cases hq⟩
      have hK : 4 ≤ exactStepK (B + 0) s.length := by unfold exactStepK; omega
      cases e <;>
        simpa [evalExactTerm, encodeExactOut] using
          (rw_withDecFuel_zero (A := A) (ctx := encPair userCtx s) (env := env) _).mono (by omega)
    | succ f =>
      have ihT : ∀ m ≤ f, ExactTermSpec A H s m := fun m hm => (ih m (Nat.lt_succ_of_le hm)).1
      have ihI : ∀ m ≤ f, ExactIterSpec A H s m := fun m hm => (ih m (Nat.lt_succ_of_le hm)).2
      refine ⟨fun B userCtx env e st rem qs hctx henv hconst heq => ?_,
        exact_case_iterStep ihT ihI⟩
      let K := exactStepK (B + (f + 1)) s.length
      cases e with
      | var i =>
        simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun _ => ?_, fun ⟨_, hq, _⟩ => by cases hq⟩
        have hw := rw_exactWrapOk
          (rw_var_eq (env := List.replicate f true :: List.replicate (f + 1) true :: env)
            0 (w := List.replicate f true) rfl)
          (runsWithin_var A (encPair userCtx s)
            (List.replicate f true :: List.replicate (f + 1) true :: env) (i + 2))
        have htot := rw_withDecFuel_succ hw
        have hbd : (1 + (1 + 1) + (26 * (List.replicate f true).length + 18) + 1) + 5 ≤
            (6 * (f + 1 - f) + 1) * K := by
          simp only [List.length_replicate, show f + 1 - f = 1 by omega]
          dsimp only [K, exactStepK]; omega
        simpa [evalExactTerm, encodeExactOut] using htot.mono hbd
      | ctx =>
        simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun _ => ?_, fun ⟨_, hq, _⟩ => by cases hq⟩
        have hfst := runsWithin_call1
          (runsWithin_ctx A (encPair userCtx s)
            (List.replicate f true :: List.replicate (f + 1) true :: env))
          (runsWithin_decFstTerm A (encPair userCtx s) (encPair userCtx s) [[]])
        rw [decFst_encPair] at hfst
        have hw := rw_exactWrapOk (rw_var_eq 0 (w := List.replicate f true) rfl) hfst
        have htot := rw_withDecFuel_succ hw
        have hbd : (1 + ((1 + 1 + (70 * (encPair userCtx s).length + 16) + 1) + 1) +
            (26 * (List.replicate f true).length + 18) + 1) + 5 ≤ (6 * (f + 1 - f) + 1) * K := by
          simp only [List.length_replicate, encPair_length, show f + 1 - f = 1 by omega]
          dsimp only [K, exactStepK]; omega
        simpa [evalExactTerm, encodeExactOut] using htot.mono hbd
      | constWord w =>
        simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun _ => ?_, fun ⟨_, hq, _⟩ => by cases hq⟩
        have hw := rw_exactWrapOk
          (rw_var_eq (env := List.replicate f true :: List.replicate (f + 1) true :: env)
            0 (w := List.replicate f true) rfl)
          (runsWithin_constWord A (encPair userCtx s) _ w)
        have htot := rw_withDecFuel_succ hw
        have hbd : (1 + (1 + 1) + (26 * (List.replicate f true).length + 18) + 1) + 5 ≤
            (6 * (f + 1 - f) + 1) * K := by
          simp only [List.length_replicate, show f + 1 - f = 1 by omega]
          dsimp only [K, exactStepK]; omega
        simpa [evalExactTerm, encodeExactOut] using htot.mono hbd
      | fail =>
        simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨fun _ => ?_, fun ⟨_, hq, _⟩ => by cases hq⟩
        have he := runsWithin_call2
          (rw_var_eq (env := List.replicate f true :: List.replicate (f + 1) true :: env)
            0 (w := List.replicate f true) rfl)
          (runsWithin_constWord A (encPair userCtx s) _ [])
          (runsWithin_encPairTerm A (encPair userCtx s) (List.replicate f true) [] [])
        have htot := rw_withDecFuel_succ he
        have hbd : (1 + 1 + (26 * (List.replicate f true).length + 18) + 1) + 5 ≤
            (6 * (f + 1 - f) + 1) * K := by
          simp only [List.length_replicate, show f + 1 - f = 1 by omega]
          dsimp only [K, exactStepK]; omega
        simpa [evalExactTerm, encodeExactOut] using htot.mono hbd
      | consBit b e =>
        simp only [evalTerm] at heq
        exact exact_case_unary (ihT f le_rfl) hctx henv hconst
          (fun v₁ _ => runsWithin_consBit b (runsWithin_var A (encPair userCtx s) _ 0)) heq
      | headBit e =>
        simp only [evalTerm] at heq
        exact exact_case_unary (op := fun w => match w with | [] => [] | b :: _ => [b])
          (ihT f le_rfl) hctx henv hconst
          (fun v₁ r₁ => by
            have hv0 : RunsWithin A 1 (encPair userCtx s)
                (v₁ :: List.replicate r₁ true :: (true :: v₁) ::
                  encPair (List.replicate r₁ true) (true :: v₁) ::
                  List.replicate f true :: List.replicate (f + 1) true :: env)
                (.var 0) (.ok v₁) [] := runsWithin_var A (encPair userCtx s) _ 0
            cases v₁ <;> exact runsWithin_headBit hv0) heq
      | tailWord e =>
        simp only [evalTerm] at heq
        exact exact_case_unary (ihT f le_rfl) hctx henv hconst
          (fun v₁ _ => runsWithin_tailWord (runsWithin_var A (encPair userCtx s) _ 0)) heq
      | eqWord e₁ e₂ => exact exact_case_eqWord ihT hctx henv hconst heq
      | ite c t e => exact exact_case_ite ihT hctx henv hconst heq
      | letIn v b => exact exact_case_letIn ihT hctx henv hconst heq
      | withCtx c b => exact exact_case_withCtx ihT hctx henv hconst heq
      | query q => exact exact_case_query hH (ihT f le_rfl) hctx henv hconst heq
      | call2 a b body => exact exact_case_call2 ihT hctx henv hconst heq
      | iter2 cnt i₁ i₂ s₁ s₂ => exact exact_case_iter2 ihT ihI hctx henv hconst heq
      | catchFail e₁ e₂ => exact exact_case_catchFail ihT hctx henv hconst heq

/-- **Soundness Corollary of `evalExactTerm`**: if `evalExactTerm e` returns `.ok out` on a table
`s` matching oracle `H` (`∀ p ∈ decodeTable s, H p.1 = p.2`) and `decSnd out = true :: v`, then
`evalTerm H f userCtx env e` returns `.ok v` with EVERY queried word present in `decodeTable s`! -/
theorem evalExactTerm_sound {A H : Oracle} {s userCtx : Word} {env : List Word}
    {e : OracleTerm} {f simFuel r_sim : Nat} {out v : Word} {qs_sim : List Word}
    (hH : ∀ p ∈ decodeTable s, H p.1 = p.2)
    (heq : evalTerm A simFuel (encPair userCtx s) (List.replicate f true :: env)
      (evalExactTerm e) = (.ok out, r_sim, qs_sim))
    (hv : decSnd out = true :: v) :
    ∃ rem qs, evalTerm H f userCtx env e = (.ok v, rem, qs) ∧
      ∀ q ∈ qs, ∃ b, (q, b) ∈ decodeTable s := by
  let B := max userCtx.length (max (maxEnvLen env) (maxConstLen e))
  rcases hr : evalTerm H f userCtx env e with ⟨st, rem, qs⟩
  have hspec := (evalTerm_evalExactTerm A H s hH f).1 B userCtx env e st rem qs
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hcov : ∀ q ∈ qs, (tableLookup (decodeTable s) q).isSome := by
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨q, hq, hns⟩
    have hnone : tableLookup (decodeTable s) q = none := by
      cases h : tableLookup (decodeTable s) q <;> simp_all
    exact hspec.2 ⟨q, hq, hnone⟩ simFuel out r_sim qs_sim heq
  have hout : out = encodeExactOut st (List.replicate rem true) :=
    evalTerm_eq_of_runsWithin_ok (hspec.1 hcov) heq
  subst hout
  cases st with
  | timeout => simp [encodeExactOut, decSnd, decSndRaw] at hv
  | failed => simp [encodeExactOut] at hv
  | ok w =>
    simp only [encodeExactOut, decSnd_encPair, List.cons.injEq, true_and] at hv
    subst hv
    refine ⟨rem, qs, rfl, fun q hq => ?_⟩
    have hsome := hcov q hq
    cases htab : tableLookup (decodeTable s) q with
    | none => rw [htab] at hsome; simp at hsome
    | some b =>
      refine ⟨b, ?_⟩
      generalize decodeTable s = T at htab ⊢
      induction T with
      | nil => simp [tableLookup] at htab
      | cons hd tl ihL =>
        rcases hd with ⟨q', b'⟩; simp only [tableLookup] at htab
        split_ifs at htab with hq'
        · simp only [Option.some.injEq] at htab; rw [beq_iff_eq.mp hq', htab]; simp
        · exact List.mem_cons_of_mem _ (ihL htab)


end PNP.BI87ExactQuerySimulatorCore
