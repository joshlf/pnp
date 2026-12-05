/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR36UntypedLambdaCore

/-!
# Parallel Reduction, Takahashi's Complete Development, and `β`/`β-η` Diamond Properties

This module formalizes the Tait–Martin-Löf parallel-reduction method and Masako Takahashi's
complete-development triangle property (*"Parallel reductions in `λ`-calculus"*, *Information and
Computation* **118**(1):120–127, 1995) for both `β`-reduction and combined `β-η`-reduction, as
well as the Hindley–Rosen commutation theorem for `β` and `η`.

## Contents

1. **Tait–Martin-Löf Parallel `β`-Reduction (`ParBeta`) and Substitution Congruence:**
   - Inductive definition `ParBeta`, reflexivity `parBeta_refl`, sandwich inclusions
     `betaStep_to_parBeta` and `parBeta_to_betaStar`, renaming preservation `parBeta_ren`, and
     full simultaneous **Parallel Substitution Congruence (`parBeta_subst`, `parBeta_subst0`)**.
2. **Flagship Lemma 1 — Takahashi's Complete Development & `ParBeta` Diamond (`completeDev`):**
   - Computable complete `β`-development function `completeDev : LTerm → LTerm`.
   - **Takahashi's Triangle Property (`parBeta_completeDev`):**
     `ParBeta t u → ParBeta u (completeDev t)`.
   - Instant corollaries: **`parBeta_diamond : Diamond ParBeta`** and
     **`betaStep_confluent : Confluent BetaStep`**.
3. **Parallel `β-η` Reduction (`ParBetaEta`) and Takahashi's `β-η` Diamond:**
   - Inductive parallel `β-η`-reduction `ParBetaEta`, sandwich inclusions
     `betaEtaStep_to_parBetaEta` and `parBetaEta_to_betaEtaStar`, free-variable preservation
     `parBetaEta_freeIn_false`, renaming inversion lemmas `parBetaEta_ren_succ_inv` and
     `parBetaEta_ren_upRen_succ_inv`, and parallel substitution congruence `parBetaEta_subst`.
   - Computable complete `β-η`-development function `completeDevBetaEta : LTerm → LTerm`
     (structurally terminating on `termSize`), renaming equivariance `completeDevBetaEta_ren`,
     **Takahashi's `β-η` Triangle Property (`parBetaEta_completeDevBetaEta`)**,
     **`parBetaEta_diamond : Diamond ParBetaEta`**, and **`betaEtaStep_confluent`**.
4. **Hindley–Rosen Lemma and `β`/`η` Commutation (`beta_eta_commute`):**
   - Confluence of pure `η`-reduction (`etaStep_confluent`) via reflexive-diamond
     `etaStep_diamond_refl`.
   - Exact one-step `β`/`η` commutation (`betaStep_etaStep_commute_one`), lifted to
     **`beta_eta_commute : Commutes BetaStar EtaStar`**.
   - Abstract **Hindley–Rosen Lemma (`hindley_rosen_lemma`)**, yielding an independent
     commutation proof of `β-η` confluence (`betaEtaStep_confluent_via_hindley_rosen`).
-/

namespace PNP.CR36ParallelReductionDiamondCore

open PNP.CR36UntypedLambdaCore

/-! ## Section 1: Tait–Martin-Löf Parallel `β`-Reduction (`ParBeta`) -/

/-- Tait–Martin-Löf parallel `β`-reduction (`⇒_β`), contracting an arbitrary subset of
simultaneously visible `β`-redexes in one parallel step. -/
inductive ParBeta : LTerm → LTerm → Prop where
  -- Reflexivity on variables.
  | var (n : Nat) : ParBeta (.var n) (.var n)
  -- Parallel reduction under a `λ`-abstraction.
  | lam {t t' : LTerm} : ParBeta t t' → ParBeta (.lam t) (.lam t')
  -- Parallel reduction of both components of an application.
  | app {t t' u u' : LTerm} :
      ParBeta t t' → ParBeta u u' → ParBeta (.app t u) (.app t' u')
  -- Simultaneous contraction of a root `β`-redex together with parallel reductions of its body
  -- and argument.
  | beta {t t' u u' : LTerm} :
      ParBeta t t' → ParBeta u u' → ParBeta (.app (.lam t) u) (subst0 t' u')

/-- `ParBeta` is reflexive on every `λ`-term. -/
theorem parBeta_refl (t : LTerm) : ParBeta t t := by
  induction t with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | app _ _ iht ihu => exact .app iht ihu

/-- Every single `BetaStep` embeds into `ParBeta`. -/
theorem betaStep_to_parBeta {t u : LTerm} (h : BetaStep t u) : ParBeta t u := by
  induction h with
  | beta a b => exact .beta (parBeta_refl a) (parBeta_refl b)
  | lam _ ih => exact .lam ih
  | appL v _ ih => exact .app ih (parBeta_refl v)
  | appR a _ ih => exact .app (parBeta_refl a) ih

/-- Every `ParBeta` step decomposes into zero or more `BetaStep` reductions (`BetaStar`). -/
theorem parBeta_to_betaStar {t u : LTerm} (h : ParBeta t u) : BetaStar t u := by
  induction h with
  | var n => exact ReflTrans.refl (LTerm.var n)
  | lam _ ih => exact betaStar_lam ih
  | app _ _ iht ihu => exact betaStar_app iht ihu
  | beta _ _ iht ihu =>
    exact (betaStar_app (betaStar_lam iht) ihu).trans (.single (.beta _ _))

/-- `ParBeta` is preserved by arbitrary parallel variable renamings. -/
theorem parBeta_ren (ξ : Nat → Nat) {t t' : LTerm} (h : ParBeta t t') :
    ParBeta (ren ξ t) (ren ξ t') := by
  induction h generalizing ξ with
  | var n => exact .var (ξ n)
  | lam _ ih => exact .lam (ih (upRen ξ))
  | app _ _ iht ihu => exact .app (iht ξ) (ihu ξ)
  | beta _ _ iht ihu =>
    simp only [ren]
    rw [ren_subst0]
    exact .beta (iht (upRen ξ)) (ihu ξ)

/-- Lifting preserves pointwise `ParBeta` across substitution environments. -/
theorem parBeta_up {σ τ : Nat → LTerm} (h : ∀ n, ParBeta (σ n) (τ n)) :
    ∀ n, ParBeta (up σ n) (up τ n)
  | 0 => .var 0
  | n + 1 => parBeta_ren Nat.succ (h n)

/-- **Parallel Substitution Congruence (`parBeta_subst`):**
If `t ⇒_β t'` and `σ n ⇒_β τ n` for every index `n`, then `subst σ t ⇒_β subst τ t'`. -/
theorem parBeta_subst {σ τ : Nat → LTerm} {t t' : LTerm}
    (ht : ParBeta t t') (hσ : ∀ n, ParBeta (σ n) (τ n)) :
    ParBeta (subst σ t) (subst τ t') := by
  induction ht generalizing σ τ with
  | var n => exact hσ n
  | lam _ ih => exact .lam (ih (parBeta_up hσ))
  | app _ _ iht ihu => exact .app (iht hσ) (ihu hσ)
  | beta _ _ iht ihu =>
    simp only [subst]
    rw [subst_subst0]
    exact .beta (iht (parBeta_up hσ)) (ihu hσ)

/-- Parallel congruence for single `β`-substitution `subst0`. -/
theorem parBeta_subst0 {t t' u u' : LTerm} (ht : ParBeta t t') (hu : ParBeta u u') :
    ParBeta (subst0 t u) (subst0 t' u') := by
  unfold subst0
  apply parBeta_subst ht
  intro n
  cases n with
  | zero => exact hu
  | succ m => exact .var m

/-! ## Section 2: Flagship Lemma 1 — Takahashi's Complete Development & `ParBeta` Diamond -/

/-- Takahashi's complete `β`-development function (`t*`): simultaneously contracts every
`β`-redex present in `t` from the inside out. -/
def completeDev : LTerm → LTerm
  | .var n => .var n
  | .lam t => .lam (completeDev t)
  | .app (.lam t) u => subst0 (completeDev t) (completeDev u)
  | .app t u => .app (completeDev t) (completeDev u)

/-- **Flagship Lemma 1 (Takahashi's Triangle Property, 1995):**
Every parallel `β`-reduct `u` of `t` reduces in one parallel `β`-step to `completeDev t`. -/
theorem parBeta_completeDev {t u : LTerm} (h : ParBeta t u) : ParBeta u (completeDev t) := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | beta _ _ iht ihu => exact parBeta_subst0 iht ihu
  | @app t1 t1' t2 t2' ht1 _ iht1 iht2 =>
    cases t1 with
    | var n => exact .app iht1 iht2
    | app a b => exact .app iht1 iht2
    | lam body =>
      cases ht1 with
      | lam hbody =>
        cases iht1 with
        | lam hbody' => exact .beta hbody' iht2

/-- Every term reduces in one parallel `β`-step to its own complete development. -/
theorem parBeta_self_completeDev (t : LTerm) : ParBeta t (completeDev t) :=
  parBeta_completeDev (parBeta_refl t)

/-- **Diamond Property for Parallel `β`-Reduction (`parBeta_diamond`):**
Any parallel `β`-peak `u₁ ⇐_β t ⇒_β u₂` closes in one parallel step at `completeDev t`. -/
theorem parBeta_diamond : Diamond ParBeta := by
  intro t u1 u2 h1 h2
  exact ⟨completeDev t, parBeta_completeDev h1, parBeta_completeDev h2⟩

/-- `ParBeta` is confluent. -/
theorem parBeta_confluent : Confluent ParBeta :=
  diamond_implies_confluent parBeta_diamond

/-- Confluence of one-step `β`-reduction `BetaStep` via the Tait–Martin-Löf sandwich. -/
theorem betaStep_confluent : Confluent BetaStep :=
  confluent_of_sandwich (fun _ _ => betaStep_to_parBeta) (fun _ _ => parBeta_to_betaStar)
    parBeta_diamond

/-! ## Section 3: Parallel `β-η` Reduction (`ParBetaEta`) and Takahashi's `β-η` Diamond -/

/-- Parallel `β-η`-reduction (`⇒_{βη}`), extending `ParBeta` with simultaneous `η`-contraction. -/
inductive ParBetaEta : LTerm → LTerm → Prop where
  -- Reflexivity on variables.
  | var (n : Nat) : ParBetaEta (.var n) (.var n)
  -- Parallel `β-η`-reduction under a `λ`-abstraction.
  | lam {t t' : LTerm} : ParBetaEta t t' → ParBetaEta (.lam t) (.lam t')
  -- Parallel `β-η`-reduction of both components of an application.
  | app {t t' u u' : LTerm} :
      ParBetaEta t t' → ParBetaEta u u' → ParBetaEta (.app t u) (.app t' u')
  -- Simultaneous root `β`-contraction with parallel `β-η`-reduction of body and argument.
  | beta {t t' u u' : LTerm} :
      ParBetaEta t t' → ParBetaEta u u' → ParBetaEta (.app (.lam t) u) (subst0 t' u')
  -- Simultaneous root `η`-contraction `λ (t↑ · 0) ⇒_{βη} t'`.
  | eta {t t' : LTerm} :
      ParBetaEta t t' → ParBetaEta (.lam (.app (ren Nat.succ t) (.var 0))) t'

/-- `ParBetaEta` is reflexive on every `λ`-term. -/
theorem parBetaEta_refl (t : LTerm) : ParBetaEta t t := by
  induction t with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | app _ _ iht ihu => exact .app iht ihu

/-- Every `ParBeta` step embeds into `ParBetaEta`. -/
theorem parBeta_to_parBetaEta {t u : LTerm} (h : ParBeta t u) : ParBetaEta t u := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | app _ _ iht ihu => exact .app iht ihu
  | beta _ _ iht ihu => exact .beta iht ihu

/-- Every `EtaStep` embeds into `ParBetaEta`. -/
theorem etaStep_to_parBetaEta {t u : LTerm} (h : EtaStep t u) : ParBetaEta t u := by
  induction h with
  | eta a => exact .eta (parBetaEta_refl a)
  | lam _ ih => exact .lam ih
  | appL v _ ih => exact .app ih (parBetaEta_refl v)
  | appR a _ ih => exact .app (parBetaEta_refl a) ih

/-- Every one-step `BetaEtaStep` embeds into `ParBetaEta`. -/
theorem betaEtaStep_to_parBetaEta {t u : LTerm} (h : BetaEtaStep t u) : ParBetaEta t u := by
  cases h with
  | beta hb => exact parBeta_to_parBetaEta (betaStep_to_parBeta hb)
  | eta he => exact etaStep_to_parBetaEta he

/-- Every `ParBetaEta` step decomposes into zero or more `BetaEtaStep` steps (`BetaEtaStar`). -/
theorem parBetaEta_to_betaEtaStar {t u : LTerm} (h : ParBetaEta t u) : BetaEtaStar t u := by
  induction h with
  | var n => exact ReflTrans.refl (LTerm.var n)
  | lam _ ih => exact betaEtaStar_lam ih
  | app _ _ iht ihu => exact betaEtaStar_app iht ihu
  | beta _ _ iht ihu =>
    exact (betaEtaStar_app (betaEtaStar_lam iht) ihu).trans (.single (.beta (.beta _ _)))
  | eta _ ih =>
    exact (ReflTrans.single (BetaEtaStep.eta (.eta _))).trans ih

/-- `ParBetaEta` is preserved by EVERY variable renaming `ξ : Nat → Nat` (not merely injective
ones). -/
theorem parBetaEta_ren (ξ : Nat → Nat) {t t' : LTerm} (h : ParBetaEta t t') :
    ParBetaEta (ren ξ t) (ren ξ t') := by
  induction h generalizing ξ with
  | var n => exact .var (ξ n)
  | lam _ ih => exact .lam (ih (upRen ξ))
  | app _ _ iht ihu => exact .app (iht ξ) (ihu ξ)
  | beta _ _ iht ihu =>
    simp only [ren]
    rw [ren_subst0]
    exact .beta (iht (upRen ξ)) (ihu ξ)
  | @eta a _ _ ih =>
    simp only [ren]
    have heq : ren (upRen ξ) (ren Nat.succ a) = ren Nat.succ (ren ξ a) := by
      rw [ren_comp, ren_comp]
      exact ren_ext (fun _ => rfl) a
    rw [heq]
    exact .eta (ih ξ)

/-- Lifting preserves pointwise `ParBetaEta` across substitution environments. -/
theorem parBetaEta_up {σ τ : Nat → LTerm} (h : ∀ n, ParBetaEta (σ n) (τ n)) :
    ∀ n, ParBetaEta (up σ n) (up τ n)
  | 0 => .var 0
  | n + 1 => parBetaEta_ren Nat.succ (h n)

/-- Parallel substitution congruence for `ParBetaEta`. -/
theorem parBetaEta_subst {σ τ : Nat → LTerm} {t t' : LTerm}
    (ht : ParBetaEta t t') (hσ : ∀ n, ParBetaEta (σ n) (τ n)) :
    ParBetaEta (subst σ t) (subst τ t') := by
  induction ht generalizing σ τ with
  | var n => exact hσ n
  | lam _ ih => exact .lam (ih (parBetaEta_up hσ))
  | app _ _ iht ihu => exact .app (iht hσ) (ihu hσ)
  | beta _ _ iht ihu =>
    simp only [subst]
    rw [subst_subst0]
    exact .beta (iht (parBetaEta_up hσ)) (ihu hσ)
  | @eta a _ _ ih =>
    simp only [subst]
    have heq : subst (up σ) (ren Nat.succ a) = ren Nat.succ (subst σ a) := by
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) a
    rw [heq]
    exact .eta (ih hσ)

/-- Parallel congruence of `ParBetaEta` under single `β`-substitution `subst0`. -/
theorem parBetaEta_subst0 {t t' u u' : LTerm}
    (ht : ParBetaEta t t') (hu : ParBetaEta u u') :
    ParBetaEta (subst0 t u) (subst0 t' u') := by
  unfold subst0
  apply parBetaEta_subst ht
  intro n
  cases n with
  | zero => exact hu
  | succ m => exact .var m

/-- Free variable `k` is absent from `subst0 t u` whenever `k + 1` is absent from `t` and `k` is
absent from `u`. -/
theorem freeIn_subst0_false {k : Nat} {t u : LTerm}
    (ht : freeIn (k + 1) t = false) (hu : freeIn k u = false) :
    freeIn k (subst0 t u) = false := by
  have aux : ∀ (σ : Nat → LTerm) (k : Nat) (t : LTerm),
      (∀ n, freeIn n t = true → freeIn k (σ n) = false) →
      freeIn k (subst σ t) = false := by
    intro σ k t
    induction t generalizing σ k with
    | var n =>
      intro h
      exact h n (by simp [freeIn])
    | lam a ih =>
      intro h
      simp only [subst, freeIn]
      apply ih
      intro n hn
      cases n with
      | zero => simp [up, freeIn]
      | succ m =>
        simp only [up]
        cases hfk : freeIn (k + 1) (ren Nat.succ (σ m)) with
        | false => rfl
        | true =>
          obtain ⟨j, hj, hjeq⟩ := (freeIn_ren (k + 1) Nat.succ (σ m)).mp hfk
          have hjk : j = k := Nat.succ.inj hjeq
          subst hjk
          have hm := h m hn
          rw [hm] at hj
          exact Bool.noConfusion hj
    | app a b iha ihb =>
      intro h
      simp only [subst, freeIn, Bool.or_eq_false_iff]
      exact ⟨iha σ k (fun n hn => h n (by simp [freeIn, hn])),
             ihb σ k (fun n hn => h n (by simp [freeIn, hn]))⟩
  unfold subst0
  apply aux
  intro n hn
  cases n with
  | zero => exact hu
  | succ m =>
    simp only [consSubst, freeIn, decide_eq_false_iff_not]
    intro heq
    subst heq
    rw [ht] at hn
    exact Bool.noConfusion hn

/-- Absence of a free variable `k` is invariant under `ParBetaEta`. -/
theorem parBetaEta_freeIn_false {k : Nat} {t t' : LTerm}
    (h : ParBetaEta t t') (hf : freeIn k t = false) : freeIn k t' = false := by
  induction h generalizing k with
  | var _ => exact hf
  | lam _ ih => exact ih hf
  | app _ _ iht ihu =>
    simp only [freeIn, Bool.or_eq_false_iff] at hf ⊢
    exact ⟨iht hf.1, ihu hf.2⟩
  | beta _ _ iht ihu =>
    simp only [freeIn, Bool.or_eq_false_iff] at hf
    exact freeIn_subst0_false (iht hf.1) (ihu hf.2)
  | eta _ ih =>
    simp only [freeIn, Bool.or_eq_false_iff] at hf
    apply ih
    cases hfk : freeIn k _ with
    | false => rfl
    | true =>
      have hren : freeIn (k + 1) (ren Nat.succ _) = true :=
        (freeIn_ren (k + 1) Nat.succ _).mpr ⟨k, hfk, rfl⟩
      rw [hf.1] at hren
      exact Bool.noConfusion hren

/-- Inversion of `ParBetaEta` on a `ren Nat.succ`-shifted term: every reduct is itself shifted
from a `ParBetaEta`-reduct of `s`. -/
theorem parBetaEta_ren_succ_inv {s t' : LTerm} (h : ParBetaEta (ren Nat.succ s) t') :
    ∃ s', t' = ren Nat.succ s' ∧ ParBetaEta s s' := by
  have hf : freeIn 0 t' = false := parBetaEta_freeIn_false h (freeIn_zero_ren_succ s)
  refine ⟨unshift0 t', (ren_succ_unshift0_of_not_freeIn hf).symm, ?_⟩
  have hr := parBetaEta_ren unshift0Fn h
  have hcancel : ren unshift0Fn (ren Nat.succ s) = s := unshift0_ren_succ s
  rw [hcancel] at hr
  exact hr

/-- Renaming that collapses index `1` down by `1` while keeping index `0` fixed. -/
def unshift1Fn : Nat → Nat
  | 0 => 0
  | n + 1 => n

/-- `upRen Nat.succ` is a right-inverse to `unshift1Fn` on every index. -/
theorem unshift1Fn_upRen_succ : ∀ n, unshift1Fn (upRen Nat.succ n) = n
  | 0 => rfl
  | _ + 1 => rfl

/-- Index `1` never occurs free in `ren (upRen Nat.succ) s`. -/
theorem freeIn_one_ren_upRen_succ (s : LTerm) :
    freeIn 1 (ren (upRen Nat.succ) s) = false := by
  cases h : freeIn 1 (ren (upRen Nat.succ) s) with
  | false => rfl
  | true =>
    obtain ⟨n, _, hn⟩ := (freeIn_ren 1 (upRen Nat.succ) s).mp h
    cases n with
    | zero => simp [upRen] at hn
    | succ m =>
      simp only [upRen] at hn
      omega

/-- Substituting `.var 0` into `ren (upRen Nat.succ) s` recovers `s` identically. -/
theorem subst0_ren_upRen_succ_var0 (s : LTerm) :
    subst0 (ren (upRen Nat.succ) s) (.var 0) = s := by
  have heq : ren (upRen Nat.succ) s = ren (shiftFn 1 1) s := by
    apply ren_ext
    intro n
    cases n with
    | zero => rfl
    | succ m => simp [upRen, shiftFn]
  rw [heq]
  exact subst0_ren_shift1_var0 s

/-- Inversion of `ParBetaEta` on a `ren (upRen Nat.succ)`-shifted term. -/
theorem parBetaEta_ren_upRen_succ_inv {s t' : LTerm}
    (h : ParBetaEta (ren (upRen Nat.succ) s) t') :
    ∃ s', t' = ren (upRen Nat.succ) s' ∧ ParBetaEta s s' := by
  have hf : freeIn 1 t' = false := parBetaEta_freeIn_false h (freeIn_one_ren_upRen_succ s)
  refine ⟨ren unshift1Fn t', ?_, ?_⟩
  · rw [ren_comp]
    have heq : ren (fun n => upRen Nat.succ (unshift1Fn n)) t' = ren id t' := by
      apply ren_eq_of_freeIn
      intro n hn
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero =>
          rw [hf] at hn
          exact Bool.noConfusion hn
        | succ k => rfl
    rw [heq, ren_id]
  · have hr := parBetaEta_ren unshift1Fn h
    rw [ren_comp] at hr
    have hid : ren (fun n => unshift1Fn (upRen Nat.succ n)) s = s := by
      rw [ren_ext (ζ := id) unshift1Fn_upRen_succ, ren_id]
    rw [hid] at hr
    exact hr

/-- Helper characterizing `freeIn 0` after lifting any renaming `ξ` under a binder:
`freeIn 0 (ren (upRen ξ) t) = freeIn 0 t` unconditionally. -/
theorem freeIn_zero_ren_upRen (ξ : Nat → Nat) (t : LTerm) :
    freeIn 0 (ren (upRen ξ) t) = freeIn 0 t := by
  cases h : freeIn 0 t with
  | false =>
    cases h2 : freeIn 0 (ren (upRen ξ) t) with
    | false => rfl
    | true =>
      obtain ⟨n, hn, hξ⟩ := (freeIn_ren 0 (upRen ξ) t).mp h2
      cases n with
      | zero =>
        rw [h] at hn
        exact Bool.noConfusion hn
      | succ m => simp [upRen] at hξ
  | true =>
    exact (freeIn_ren 0 (upRen ξ) t).mpr ⟨0, h, rfl⟩

/-- Helper: `unshift0` commutes with `ren (upRen ξ)` whenever `0` is not free in `t`. -/
theorem unshift0_ren_upRen_of_not_freeIn (ξ : Nat → Nat) {t : LTerm} (hf : freeIn 0 t = false) :
    unshift0 (ren (upRen ξ) t) = ren ξ (unshift0 t) := by
  have ht : t = ren Nat.succ (unshift0 t) := (ren_succ_unshift0_of_not_freeIn hf).symm
  conv => lhs; rw [ht]
  have h1 : ren (upRen ξ) (ren Nat.succ (unshift0 t)) = ren Nat.succ (ren ξ (unshift0 t)) := by
    rw [ren_comp, ren_comp]
    exact ren_ext (fun _ => rfl) (unshift0 t)
  rw [h1, unshift0_ren_succ]

/-- Helper: checking whether a term is a `λ`-abstraction. -/
def isLam : LTerm → Bool
  | .lam _ => true
  | _ => false

/-- `ren ξ` preserves `isLam`. -/
theorem isLam_ren (ξ : Nat → Nat) (t : LTerm) : isLam (ren ξ t) = isLam t := by
  cases t <;> rfl

/-- Takahashi's complete `β-η`-development function (`t^{*βη}`), simultaneously contracting every
visible `β`-redex and `η`-redex; terminates structurally on `termSize`. -/
def completeDevBetaEta : LTerm → LTerm
  | .var n => .var n
  | .lam t =>
    match t with
    | .app a (.var 0) =>
      if freeIn 0 a = false then
        completeDevBetaEta (unshift0 a)
      else
        .lam (completeDevBetaEta (.app a (.var 0)))
    | x => .lam (completeDevBetaEta x)
  | .app (.lam t) u => subst0 (completeDevBetaEta t) (completeDevBetaEta u)
  | .app t u => .app (completeDevBetaEta t) (completeDevBetaEta u)
termination_by t => termSize t
decreasing_by
  all_goals simp only [termSize, unshift0, termSize_ren]; omega

/-- Unfolding equation of `completeDevBetaEta` on an `η`-redex `λ (s↑ · 0)`. -/
theorem completeDevBetaEta_eta (s : LTerm) :
    completeDevBetaEta (.lam (.app (ren Nat.succ s) (.var 0))) = completeDevBetaEta s := by
  conv => lhs; unfold completeDevBetaEta
  simp [freeIn_zero_ren_succ, unshift0_ren_succ]

/-- Unfolding equation of `completeDevBetaEta` on a `λ`-abstraction whose body is NOT an `η`-redex. -/
theorem completeDevBetaEta_lam_nonEta {t : LTerm}
    (hnon : ∀ s, t ≠ .app (ren Nat.succ s) (.var 0)) :
    completeDevBetaEta (.lam t) = .lam (completeDevBetaEta t) := by
  conv => lhs; unfold completeDevBetaEta
  cases t with
  | var _ => rfl
  | lam _ => rfl
  | app a b =>
    cases b with
    | lam _ => rfl
    | app _ _ => rfl
    | var k =>
      cases k with
      | succ _ => rfl
      | zero =>
        simp only []
        cases hf : freeIn 0 a with
        | true => simp
        | false =>
          exfalso
          exact hnon (unshift0 a) (by rw [ren_succ_unshift0_of_not_freeIn hf])

/-- Unfolding equation of `completeDevBetaEta` on a root `β`-redex `(λ t) u`. -/
theorem completeDevBetaEta_beta (t u : LTerm) :
    completeDevBetaEta (.app (.lam t) u) =
      subst0 (completeDevBetaEta t) (completeDevBetaEta u) := by
  conv => lhs; unfold completeDevBetaEta

/-- Unfolding equation of `completeDevBetaEta` on a non-`β`-redex application `t u`. -/
theorem completeDevBetaEta_app_nonLam {t : LTerm} (h : isLam t = false) (u : LTerm) :
    completeDevBetaEta (.app t u) = .app (completeDevBetaEta t) (completeDevBetaEta u) := by
  cases t with
  | lam _ => simp [isLam] at h
  | var _ => conv => lhs; unfold completeDevBetaEta
  | app _ _ => conv => lhs; unfold completeDevBetaEta

/-- `completeDevBetaEta` commutes with arbitrary parallel variable renamings `ren ξ`. -/
theorem completeDevBetaEta_ren :
    ∀ n (t : LTerm) (ξ : Nat → Nat), termSize t ≤ n →
      completeDevBetaEta (ren ξ t) = ren ξ (completeDevBetaEta t) := by
  intro n
  induction n with
  | zero =>
    intro t _ hle
    have hpos := termSize_pos t
    omega
  | succ k ih =>
    intro t ξ hle
    cases t with
    | var m =>
      simp only [ren]
      unfold completeDevBetaEta
      rfl
    | lam body =>
      by_cases heta : ∃ s, body = .app (ren Nat.succ s) (.var 0)
      · obtain ⟨s, rfl⟩ := heta
        have hsz : termSize s ≤ k := by
          simp only [termSize, termSize_ren] at hle
          omega
        have hren : ren ξ (.lam (.app (ren Nat.succ s) (.var 0))) =
            .lam (.app (ren Nat.succ (ren ξ s)) (.var 0)) := by
          simp only [ren, upRen]
          rw [ren_comp, ren_comp]
          rfl
        rw [hren, completeDevBetaEta_eta, completeDevBetaEta_eta]
        exact ih s ξ hsz
      · have hnon1 : ∀ s, body ≠ .app (ren Nat.succ s) (.var 0) :=
          fun s heq => heta ⟨s, heq⟩
        have hnon2 : ∀ s, ren (upRen ξ) body ≠ .app (ren Nat.succ s) (.var 0) := by
          intro s heq
          cases body with
          | var _ => simp [ren] at heq
          | lam _ => simp [ren] at heq
          | app a b =>
            cases b with
            | lam _ => simp [ren] at heq
            | app _ _ => simp [ren] at heq
            | var m =>
              cases m with
              | succ m' =>
                simp only [ren, upRen, LTerm.app.injEq, LTerm.var.injEq] at heq
                omega
              | zero =>
                simp only [ren, upRen, LTerm.app.injEq] at heq
                have hf : freeIn 0 a = false := by
                  rw [← freeIn_zero_ren_upRen ξ a, heq.1, freeIn_zero_ren_succ]
                exact hnon1 (unshift0 a) (by rw [ren_succ_unshift0_of_not_freeIn hf])
        have hren : ren ξ (.lam body) = .lam (ren (upRen ξ) body) := rfl
        rw [hren, completeDevBetaEta_lam_nonEta hnon2, completeDevBetaEta_lam_nonEta hnon1]
        have hsz : termSize body ≤ k := by simp only [termSize] at hle; omega
        exact congrArg LTerm.lam (ih body (upRen ξ) hsz)
    | app a b =>
      cases a with
      | lam body =>
        simp only [ren]
        rw [completeDevBetaEta_beta, completeDevBetaEta_beta, ren_subst0]
        have hsz1 : termSize body ≤ k := by simp only [termSize] at hle ⊢; omega
        have hsz2 : termSize b ≤ k := by simp only [termSize] at hle ⊢; omega
        rw [ih body (upRen ξ) hsz1, ih b ξ hsz2]
      | var m =>
        simp only [ren]
        rw [completeDevBetaEta_app_nonLam rfl, completeDevBetaEta_app_nonLam rfl]
        simp only [ren]
        have hv1 : completeDevBetaEta (.var (ξ m)) = .var (ξ m) := by unfold completeDevBetaEta; rfl
        have hv2 : completeDevBetaEta (.var m) = .var m := by unfold completeDevBetaEta; rfl
        have hsz2 : termSize b ≤ k := by simp only [termSize] at hle ⊢; omega
        rw [hv1, hv2, ih b ξ hsz2]
        rfl
      | app a1 a2 =>
        have hren : ren ξ (.app (.app a1 a2) b) = .app (ren ξ (.app a1 a2)) (ren ξ b) := rfl
        rw [hren]
        have hnl : isLam (ren ξ (.app a1 a2)) = false := rfl
        rw [completeDevBetaEta_app_nonLam hnl, completeDevBetaEta_app_nonLam rfl]
        have hsz1 : termSize (.app a1 a2) ≤ k := by simp only [termSize] at hle ⊢; omega
        have hsz2 : termSize b ≤ k := by simp only [termSize] at hle ⊢; omega
        rw [ih (.app a1 a2) ξ hsz1, ih b ξ hsz2]
        rfl

/-- Direct form of renaming equivariance for `completeDevBetaEta`. -/
theorem completeDevBetaEta_ren_eq (ξ : Nat → Nat) (t : LTerm) :
    completeDevBetaEta (ren ξ t) = ren ξ (completeDevBetaEta t) :=
  completeDevBetaEta_ren (termSize t) t ξ (Nat.le_refl _)

/-- Key `β`/`η` cancellation identity for Takahashi's complete `β-η`-development:
developing `(λ (f↑ · 0)) u` at the `β`-root yields identically `completeDevBetaEta (f u)`. -/
theorem completeDevBetaEta_app_eta_cancel (f u : LTerm) :
    subst0 (completeDevBetaEta (.app (ren Nat.succ f) (.var 0))) (completeDevBetaEta u) =
      completeDevBetaEta (.app f u) := by
  cases f with
  | lam body =>
    simp only [ren]
    rw [completeDevBetaEta_beta, completeDevBetaEta_beta]
    have hv0 : completeDevBetaEta (.var 0) = .var 0 := by unfold completeDevBetaEta; rfl
    rw [hv0, completeDevBetaEta_ren_eq, subst0_ren_upRen_succ_var0]
  | var m =>
    simp only [ren]
    rw [completeDevBetaEta_app_nonLam rfl, completeDevBetaEta_app_nonLam rfl]
    have hv0 : completeDevBetaEta (.var 0) = .var 0 := by unfold completeDevBetaEta; rfl
    have hvm : completeDevBetaEta (.var (m + 1)) = .var (m + 1) := by unfold completeDevBetaEta; rfl
    have hvm0 : completeDevBetaEta (.var m) = .var m := by unfold completeDevBetaEta; rfl
    rw [hv0, hvm, hvm0]
    rfl
  | app a b =>
    have hnl1 : isLam (ren Nat.succ (.app a b)) = false := rfl
    rw [completeDevBetaEta_app_nonLam hnl1, completeDevBetaEta_app_nonLam rfl]
    have hv0 : completeDevBetaEta (.var 0) = .var 0 := by unfold completeDevBetaEta; rfl
    rw [hv0, completeDevBetaEta_ren_eq]
    simp only [subst0, subst]
    have hcancel : subst (consSubst (completeDevBetaEta u) LTerm.var)
        (ren Nat.succ (completeDevBetaEta (.app a b))) = completeDevBetaEta (.app a b) :=
      subst0_ren_succ _ _
    rw [hcancel]
    rfl

/-- Inversion lemma for `ParBetaEta` starting from a `λ`-abstraction. -/
private theorem parBetaEta_lam_inv {body u : LTerm} (h : ParBetaEta (.lam body) u) :
    (∃ b', u = .lam b' ∧ ParBetaEta body b') ∨
    (∃ s, body = .app (ren Nat.succ s) (.var 0) ∧ ParBetaEta s u) := by
  cases h with
  | lam h1 => exact Or.inl ⟨_, rfl, h1⟩
  | eta h1 => exact Or.inr ⟨_, rfl, h1⟩

/-- Inversion lemma for `ParBetaEta` starting from an application. -/
private theorem parBetaEta_app_inv {a b u : LTerm} (h : ParBetaEta (.app a b) u) :
    (∃ a' b', u = .app a' b' ∧ ParBetaEta a a' ∧ ParBetaEta b b') ∨
    (∃ c c' b', a = .lam c ∧ u = subst0 c' b' ∧ ParBetaEta c c' ∧ ParBetaEta b b') := by
  cases h with
  | app ha hb => exact Or.inl ⟨_, _, rfl, ha, hb⟩
  | beta hc hb => exact Or.inr ⟨_, _, _, rfl, rfl, hc, hb⟩

/-- **Takahashi's Triangle Property for Parallel `β-η`-Reduction (`parBetaEta_completeDevBetaEta`):**
Every parallel `β-η`-reduct `u` of `t` reduces in one parallel `β-η`-step to
`completeDevBetaEta t`. -/
theorem parBetaEta_completeDevBetaEta_aux :
    ∀ n t u, termSize t ≤ n → ParBetaEta t u → ParBetaEta u (completeDevBetaEta t) := by
  intro n
  induction n with
  | zero =>
    intro t _ hle _
    have hpos := termSize_pos t
    omega
  | succ k ih =>
    intro t u hle h
    cases t with
    | var m =>
      cases h with
      | var _ =>
        unfold completeDevBetaEta
        exact .var m
    | lam body =>
      by_cases heta : ∃ s, body = .app (ren Nat.succ s) (.var 0)
      · obtain ⟨s, rfl⟩ := heta
        rw [completeDevBetaEta_eta]
        have hsz : termSize s ≤ k := by
          simp only [termSize, termSize_ren] at hle
          omega
        rcases parBetaEta_lam_inv h with ⟨u0, rfl, hbody⟩ | ⟨s0, hbodyEq, hs0⟩
        · rcases parBetaEta_app_inv hbody with
              ⟨b', v', rfl, hb, hv⟩ | ⟨c, c', v', hlamEq, rfl, hc, hv⟩
          · cases hv with
            | var _ =>
              obtain ⟨s', rfl, hs'⟩ := parBetaEta_ren_succ_inv hb
              exact .eta (ih s s' hsz hs')
          · cases hv with
            | var _ =>
              cases s with
              | var _ => simp [ren] at hlamEq
              | app _ _ => simp [ren] at hlamEq
              | lam s0 =>
                simp only [ren, LTerm.lam.injEq] at hlamEq
                subst hlamEq
                obtain ⟨s0', rfl, hs0'⟩ := parBetaEta_ren_upRen_succ_inv hc
                rw [subst0_ren_upRen_succ_var0]
                exact ih (.lam s0) (.lam s0') hsz (.lam hs0')
        · injection hbodyEq with hrenEq _
          have hseq : s = s0 := ren_injective (fun _ _ => Nat.succ.inj) s s0 hrenEq
          subst hseq
          exact ih s u hsz hs0
      · have hnon : ∀ s, body ≠ .app (ren Nat.succ s) (.var 0) :=
          fun s heq => heta ⟨s, heq⟩
        rw [completeDevBetaEta_lam_nonEta hnon]
        rcases parBetaEta_lam_inv h with ⟨b', rfl, hbody⟩ | ⟨s, hbodyEq, _⟩
        · have hsz : termSize body ≤ k := by simp only [termSize] at hle; omega
          exact .lam (ih body b' hsz hbody)
        · exact False.elim (hnon s hbodyEq)
    | app a b =>
      cases a with
      | lam body =>
        rw [completeDevBetaEta_beta]
        have hszBody : termSize body ≤ k := by simp only [termSize] at hle; omega
        have hszB : termSize b ≤ k := by simp only [termSize] at hle; omega
        cases h with
        | beta hbody hb =>
          exact parBetaEta_subst0 (ih body _ hszBody hbody) (ih b _ hszB hb)
        | @app _ a' _ b' ha hb =>
          cases ha with
          | lam hbody =>
            exact .beta (ih body _ hszBody hbody) (ih b _ hszB hb)
          | @eta f _ hf =>
            rw [completeDevBetaEta_app_eta_cancel f b]
            have hszFB : termSize (.app f b) ≤ k := by
              simp only [termSize, termSize_ren] at hle ⊢
              omega
            exact ih (.app f b) (.app a' b') hszFB (.app hf hb)
      | var m =>
        rw [completeDevBetaEta_app_nonLam rfl]
        have hszA : termSize (.var m) ≤ k := by simp only [termSize] at hle ⊢; omega
        have hszB : termSize b ≤ k := by simp only [termSize] at hle ⊢; omega
        cases h with
        | app ha hb =>
          exact .app (ih (.var m) _ hszA ha) (ih b _ hszB hb)
      | app a1 a2 =>
        rw [completeDevBetaEta_app_nonLam rfl]
        have hszA : termSize (.app a1 a2) ≤ k := by simp only [termSize] at hle ⊢; omega
        have hszB : termSize b ≤ k := by simp only [termSize] at hle ⊢; omega
        cases h with
        | app ha hb =>
          exact .app (ih (.app a1 a2) _ hszA ha) (ih b _ hszB hb)

/-- Direct form of Takahashi's Triangle Property for `ParBetaEta`. -/
theorem parBetaEta_completeDevBetaEta {t u : LTerm} (h : ParBetaEta t u) :
    ParBetaEta u (completeDevBetaEta t) :=
  parBetaEta_completeDevBetaEta_aux (termSize t) t u (Nat.le_refl _) h

/-- **Diamond Property for Parallel `β-η`-Reduction (`parBetaEta_diamond`):**
Any parallel `β-η`-peak closes in one parallel step at `completeDevBetaEta t`. -/
theorem parBetaEta_diamond : Diamond ParBetaEta := by
  intro t u1 u2 h1 h2
  exact ⟨completeDevBetaEta t, parBetaEta_completeDevBetaEta h1, parBetaEta_completeDevBetaEta h2⟩

/-- Confluence of combined `β-η`-reduction `BetaEtaStep` via Takahashi's `β-η` triangle. -/
theorem betaEtaStep_confluent : Confluent BetaEtaStep :=
  confluent_of_sandwich (fun _ _ => betaEtaStep_to_parBetaEta)
    (fun _ _ => parBetaEta_to_betaEtaStar) parBetaEta_diamond

/-! ## Section 4: `β`/`η` Commutation (`beta_eta_commute`) and the Hindley–Rosen Lemma -/

/-- Absence of a free variable `k` is preserved by `BetaStep`. -/
theorem betaStep_freeIn_false {k : Nat} {t t' : LTerm}
    (h : BetaStep t t') (hf : freeIn k t = false) : freeIn k t' = false :=
  parBetaEta_freeIn_false (betaEtaStep_to_parBetaEta (.beta h)) hf

/-- Absence of a free variable `k` is preserved by `EtaStep`. -/
theorem etaStep_freeIn_false {k : Nat} {t t' : LTerm}
    (h : EtaStep t t') (hf : freeIn k t = false) : freeIn k t' = false :=
  parBetaEta_freeIn_false (betaEtaStep_to_parBetaEta (.eta h)) hf

/-- Inversion of `BetaStep` on a `ren Nat.succ`-shifted term. -/
theorem betaStep_ren_succ_inv {s t' : LTerm} (h : BetaStep (ren Nat.succ s) t') :
    ∃ s', t' = ren Nat.succ s' ∧ BetaStep s s' := by
  have hf : freeIn 0 t' = false := betaStep_freeIn_false h (freeIn_zero_ren_succ s)
  refine ⟨unshift0 t', (ren_succ_unshift0_of_not_freeIn hf).symm, ?_⟩
  have hr := betaStep_ren unshift0Fn h
  have hcancel : ren unshift0Fn (ren Nat.succ s) = s := unshift0_ren_succ s
  rw [hcancel] at hr
  exact hr

/-- Inversion of `EtaStep` on a `ren Nat.succ`-shifted term. -/
theorem etaStep_ren_succ_inv {s t' : LTerm} (h : EtaStep (ren Nat.succ s) t') :
    ∃ s', t' = ren Nat.succ s' ∧ EtaStep s s' := by
  have hf : freeIn 0 t' = false := etaStep_freeIn_false h (freeIn_zero_ren_succ s)
  refine ⟨unshift0 t', (ren_succ_unshift0_of_not_freeIn hf).symm, ?_⟩
  have hr := etaStep_ren unshift0Fn h
  have hcancel : ren unshift0Fn (ren Nat.succ s) = s := unshift0_ren_succ s
  rw [hcancel] at hr
  exact hr

/-- `EtaStep` is preserved by simultaneous substitutions in the term position. -/
theorem etaStep_subst_left (σ : Nat → LTerm) {t t' : LTerm} (h : EtaStep t t') :
    EtaStep (subst σ t) (subst σ t') := by
  induction h generalizing σ with
  | eta a =>
    simp only [subst]
    have heq : subst (up σ) (ren Nat.succ a) = ren Nat.succ (subst σ a) := by
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) a
    rw [heq]
    exact .eta (subst σ a)
  | lam _ ih => exact .lam (ih (up σ))
  | appL _ _ ih => exact .appL _ (ih σ)
  | appR _ _ ih => exact .appR _ (ih σ)

/-- `EtaStep` is preserved by single `β`-substitution in the body position. -/
theorem etaStep_subst0_left {t t' : LTerm} (u : LTerm) (h : EtaStep t t') :
    EtaStep (subst0 t u) (subst0 t' u) :=
  etaStep_subst_left (consSubst u LTerm.var) h

/-- `EtaStar` is preserved by parallel renamings. -/
theorem etaStar_ren (ξ : Nat → Nat) {t t' : LTerm} (h : EtaStar t t') :
    EtaStar (ren ξ t) (ren ξ t') :=
  h.map (ren ξ) (fun _ _ => etaStep_ren ξ)

/-- Pointwise `EtaStar` on substitution environments lifts to `subst`. -/
theorem etaStar_subst_right {σ τ : Nat → LTerm} (hσ : ∀ n, EtaStar (σ n) (τ n)) (t : LTerm) :
    EtaStar (subst σ t) (subst τ t) := by
  induction t generalizing σ τ with
  | var n => exact hσ n
  | lam t ih =>
    apply etaStar_lam
    apply ih
    intro n
    cases n with
    | zero => exact ReflTrans.refl (LTerm.var 0)
    | succ m => exact etaStar_ren Nat.succ (hσ m)
  | app t u iht ihu => exact etaStar_app (iht hσ) (ihu hσ)

/-- `EtaStar` is preserved by single `β`-substitution in the argument position. -/
theorem etaStar_subst0_right (t : LTerm) {u u' : LTerm} (hu : EtaStar u u') :
    EtaStar (subst0 t u) (subst0 t u') := by
  unfold subst0
  apply etaStar_subst_right
  intro n
  cases n with
  | zero => exact hu
  | succ m => exact ReflTrans.refl (LTerm.var m)

/-- Reflexive closure of a binary relation `R`. -/
def ReflClos {α : Type} (R : α → α → Prop) (a b : α) : Prop :=
  a = b ∨ R a b

/-- Inversion lemma for `EtaStep` starting from a `λ`-abstraction. -/
private theorem etaStep_lam_inv {body u : LTerm} (h : EtaStep (.lam body) u) :
    (∃ b', u = .lam b' ∧ EtaStep body b') ∨
    (body = .app (ren Nat.succ u) (.var 0)) := by
  cases h with
  | lam h1 => exact Or.inl ⟨_, rfl, h1⟩
  | eta _ => exact Or.inr rfl

/-- Inversion lemma for `BetaStep` starting from an application. -/
private theorem betaStep_app_inv {a b u : LTerm} (h : BetaStep (.app a b) u) :
    (∃ c, a = .lam c ∧ u = subst0 c b) ∨
    (∃ a', u = .app a' b ∧ BetaStep a a') ∨
    (∃ b', u = .app a b' ∧ BetaStep b b') := by
  cases h with
  | beta c _ => exact Or.inl ⟨c, rfl, rfl⟩
  | appL _ h1 => exact Or.inr (Or.inl ⟨_, rfl, h1⟩)
  | appR _ h2 => exact Or.inr (Or.inr ⟨_, rfl, h2⟩)

/-- `EtaStep` satisfies the reflexive Diamond Property (`Diamond (ReflClos EtaStep)`). -/
theorem etaStep_diamond_refl {t a b : LTerm} (ha : EtaStep t a) (hb : EtaStep t b) :
    ∃ d, ReflClos EtaStep a d ∧ ReflClos EtaStep b d := by
  induction ha generalizing b with
  | eta f =>
    rcases etaStep_lam_inv hb with ⟨c, rfl, hc⟩ | hbodyEq
    · cases hc with
      | appL _ h1 =>
        obtain ⟨f', rfl, hf'⟩ := etaStep_ren_succ_inv h1
        exact ⟨f', Or.inr hf', Or.inr (.eta f')⟩
      | appR _ h2 => cases h2
    · injection hbodyEq with hrenEq _
      have hfb : f = b := ren_injective (fun _ _ => Nat.succ.inj) f b hrenEq
      subst hfb
      exact ⟨f, Or.inl rfl, Or.inl rfl⟩
  | lam ha' ih =>
    rcases etaStep_lam_inv hb with ⟨b', rfl, hb'⟩ | hbodyEq
    · obtain ⟨d, hd1, hd2⟩ := ih hb'
      refine ⟨.lam d, ?_, ?_⟩
      · cases hd1 with
        | inl h => subst h; exact Or.inl rfl
        | inr h => exact Or.inr (.lam h)
      · cases hd2 with
        | inl h => subst h; exact Or.inl rfl
        | inr h => exact Or.inr (.lam h)
    · subst hbodyEq
      cases ha' with
      | appL _ h1 =>
        obtain ⟨b', rfl, hb'⟩ := etaStep_ren_succ_inv h1
        exact ⟨b', Or.inr (.eta b'), Or.inr hb'⟩
      | appR _ h2 => cases h2
  | appL u ha' ih =>
    cases hb with
    | appL _ hb' =>
      obtain ⟨d, hd1, hd2⟩ := ih hb'
      refine ⟨.app d u, ?_, ?_⟩
      · cases hd1 with
        | inl h => subst h; exact Or.inl rfl
        | inr h => exact Or.inr (.appL u h)
      · cases hd2 with
        | inl h => subst h; exact Or.inl rfl
        | inr h => exact Or.inr (.appL u h)
    | appR _ hb' =>
      exact ⟨.app _ _, Or.inr (.appR _ hb'), Or.inr (.appL _ ha')⟩
  | appR s ha' ih =>
    cases hb with
    | appL _ hb' =>
      exact ⟨.app _ _, Or.inr (.appL _ hb'), Or.inr (.appR _ ha')⟩
    | appR _ hb' =>
      obtain ⟨d, hd1, hd2⟩ := ih hb'
      refine ⟨.app s d, ?_, ?_⟩
      · cases hd1 with
        | inl h => subst h; exact Or.inl rfl
        | inr h => exact Or.inr (.appR s h)
      · cases hd2 with
        | inl h => subst h; exact Or.inl rfl
        | inr h => exact Or.inr (.appR s h)

/-- Pure `η`-reduction `EtaStep` is confluent. -/
theorem etaStep_confluent : Confluent EtaStep := by
  apply confluent_of_sandwich (P := ReflClos EtaStep)
  · intro _ _ h; exact Or.inr h
  · intro x y h
    cases h with
    | inl heq => subst heq; exact .refl x
    | inr hstep => exact .single hstep
  · intro t a b ha hb
    cases ha with
    | inl haeq => subst haeq; exact ⟨b, hb, Or.inl rfl⟩
    | inr hastep =>
      cases hb with
      | inl hbeq => subst hbeq; exact ⟨a, Or.inl rfl, Or.inr hastep⟩
      | inr hbstep => exact etaStep_diamond_refl hastep hbstep

/-- One-step `β`/`η` commutation diagram: every peak `a ←_β t →_η b` closes via `a →*_η d` and
`b →^=_β d` (at most one `β`-step). -/
theorem betaStep_etaStep_commute_one {t a b : LTerm} (hb : BetaStep t a) (he : EtaStep t b) :
    ∃ d, EtaStar a d ∧ ReflClos BetaStep b d := by
  induction hb generalizing b with
  | beta body u =>
    cases he with
    | appL _ h1 =>
      rcases etaStep_lam_inv h1 with ⟨body', rfl, hbody⟩ | hbodyEq
      · exact ⟨subst0 body' u, .single (etaStep_subst0_left u hbody), Or.inr (.beta body' u)⟩
      · subst hbodyEq
        rename_i f
        have heq : subst0 (.app (ren Nat.succ f) (.var 0)) u = .app f u := by
          simp only [subst0, subst]
          have hcancel : subst (consSubst u LTerm.var) (ren Nat.succ f) = f := subst0_ren_succ f u
          rw [hcancel]
          rfl
        rw [heq]
        exact ⟨.app f u, .refl _, Or.inl rfl⟩
    | appR _ hu =>
      exact ⟨subst0 body _, etaStar_subst0_right body (.single hu), Or.inr (.beta body _)⟩
  | lam hb' ih =>
    rcases etaStep_lam_inv he with ⟨b', rfl, he'⟩ | hbodyEq
    · obtain ⟨d, hdE, hdB⟩ := ih he'
      refine ⟨.lam d, etaStar_lam hdE, ?_⟩
      cases hdB with
      | inl h => subst h; exact Or.inl rfl
      | inr h => exact Or.inr (.lam h)
    · subst hbodyEq
      rcases betaStep_app_inv hb' with ⟨c, hlamEq, rfl⟩ | ⟨a', rfl, h1⟩ | ⟨v', _, h2⟩
      · cases b with
        | var _ => simp [ren] at hlamEq
        | app _ _ => simp [ren] at hlamEq
        | lam f0 =>
          simp only [ren, LTerm.lam.injEq] at hlamEq
          subst hlamEq
          rw [subst0_ren_upRen_succ_var0]
          exact ⟨.lam f0, .refl _, Or.inl rfl⟩
      · obtain ⟨f', rfl, hf'⟩ := betaStep_ren_succ_inv h1
        exact ⟨f', .single (.eta f'), Or.inr hf'⟩
      · cases h2
  | appL u hb' ih =>
    cases he with
    | appL _ he' =>
      obtain ⟨d, hdE, hdB⟩ := ih he'
      refine ⟨.app d u, etaStar_app hdE (.refl u), ?_⟩
      cases hdB with
      | inl h => subst h; exact Or.inl rfl
      | inr h => exact Or.inr (.appL u h)
    | appR _ he' =>
      exact ⟨.app _ _, .single (.appR _ he'), Or.inr (.appL _ hb')⟩
  | appR s hb' ih =>
    cases he with
    | appL _ he' =>
      exact ⟨.app _ _, .single (.appL _ he'), Or.inr (.appR _ hb')⟩
    | appR _ he' =>
      obtain ⟨d, hdE, hdB⟩ := ih he'
      refine ⟨.app s d, etaStar_app (.refl s) hdE, ?_⟩
      cases hdB with
      | inl h => subst h; exact Or.inl rfl
      | inr h => exact Or.inr (.appR s h)

/-- Strip lemma lifting `betaStep_etaStep_commute_one` across `EtaStar`. -/
theorem betaStep_etaStar_commute {t a b : LTerm} (hb : BetaStep t a) (he : EtaStar t b) :
    ∃ d, EtaStar a d ∧ ReflClos BetaStep b d := by
  induction he generalizing a with
  | refl x => exact ⟨a, .refl a, Or.inr hb⟩
  | head hstep hrest ih =>
    obtain ⟨e, hae, hbe⟩ := betaStep_etaStep_commute_one hb hstep
    cases hbe with
    | inl heq =>
      subst heq
      exact ⟨_, hae.trans hrest, Or.inl rfl⟩
    | inr hb' =>
      obtain ⟨d, hed, hbd⟩ := ih hb'
      exact ⟨d, hae.trans hed, hbd⟩

/-- **Commutation of `β` and `η` Reduction (`beta_eta_commute`):**
Multi-step `β`-reduction `BetaStar` and multi-step `η`-reduction `EtaStar` commute:
every peak `a ←*_β t →*_η b` closes via `a →*_η d ←*_β b`. -/
theorem beta_eta_commute : Commutes BetaStar EtaStar := by
  intro t a b hb he
  induction hb generalizing b with
  | refl x => exact ⟨b, he, .refl b⟩
  | head hstep _ ih =>
    obtain ⟨e, hxe, hbe⟩ := betaStep_etaStar_commute hstep he
    have hbStar : BetaStar b e := by
      cases hbe with
      | inl h => subst h; exact .refl b
      | inr h => exact .single h
    obtain ⟨d, had, hed⟩ := ih e hxe
    exact ⟨d, had, hbStar.trans hed⟩

/-- Union of two abstract binary relations `R ∪ S`. -/
def RelUnion {α : Type} (R S : α → α → Prop) (a b : α) : Prop :=
  R a b ∨ S a b

/-- **Hindley–Rosen Lemma (`hindley_rosen_lemma`):**
If `R` and `S` are individually confluent and their multi-step closures `ReflTrans R` and
`ReflTrans S` commute, then their union `R ∪ S` is confluent. -/
theorem hindley_rosen_lemma {α : Type} {R S : α → α → Prop}
    (hR : Confluent R) (hS : Confluent S)
    (hcomm : Commutes (ReflTrans R) (ReflTrans S)) :
    Confluent (RelUnion R S) := by
  let P : α → α → Prop := fun x y => ReflTrans R x y ∨ ReflTrans S x y
  have hDiamondP : Diamond P := by
    intro a b c hab hac
    cases hab with
    | inl hRb =>
      cases hac with
      | inl hRc =>
        obtain ⟨d, hbd, hcd⟩ := hR a b c hRb hRc
        exact ⟨d, Or.inl hbd, Or.inl hcd⟩
      | inr hSc =>
        obtain ⟨d, hbd, hcd⟩ := hcomm a b c hRb hSc
        exact ⟨d, Or.inr hbd, Or.inl hcd⟩
    | inr hSb =>
      cases hac with
      | inl hRc =>
        obtain ⟨d, hcd, hbd⟩ := hcomm a c b hRc hSb
        exact ⟨d, Or.inl hbd, Or.inr hcd⟩
      | inr hSc =>
        obtain ⟨d, hbd, hcd⟩ := hS a b c hSb hSc
        exact ⟨d, Or.inr hbd, Or.inr hcd⟩
  apply confluent_of_sandwich (P := P)
  · intro x y h
    cases h with
    | inl hRx => exact Or.inl (.single hRx)
    | inr hSx => exact Or.inr (.single hSx)
  · intro x y h
    cases h with
    | inl hRstar => exact hRstar.mono (fun _ _ => Or.inl)
    | inr hSstar => exact hSstar.mono (fun _ _ => Or.inr)
  · exact hDiamondP

/-- Independent second proof of `β-η` confluence via the Hindley–Rosen Lemma applied to
`betaStep_confluent`, `etaStep_confluent`, and `beta_eta_commute`. -/
theorem betaEtaStep_confluent_via_hindley_rosen : Confluent BetaEtaStep := by
  have hUnion : Confluent (RelUnion BetaStep EtaStep) :=
    hindley_rosen_lemma betaStep_confluent etaStep_confluent beta_eta_commute
  have toUnion : ∀ t u, BetaEtaStep t u → RelUnion BetaStep EtaStep t u := by
    intro t u h
    cases h with
    | beta hb => exact Or.inl hb
    | eta he => exact Or.inr he
  have fromUnion : ∀ t u, RelUnion BetaStep EtaStep t u → BetaEtaStep t u := by
    intro t u h
    cases h with
    | inl hb => exact .beta hb
    | inr he => exact .eta he
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := hUnion a b c (hab.mono toUnion) (hac.mono toUnion)
  exact ⟨d, hbd.mono fromUnion, hcd.mono fromUnion⟩

end PNP.CR36ParallelReductionDiamondCore
