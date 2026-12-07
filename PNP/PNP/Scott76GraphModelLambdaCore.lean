/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Scott76PomegaLatticeCore

/-!
# Scott (1976) Graph Model `Pω` of the Untyped `λ`-Calculus and `η`-Failure Sharpness

This module constructs the untyped `λ`-calculus (`LamTerm` with de Bruijn indices, parallel
capture-avoiding substitution, and full `β`-reduction / `β`-conversion) and interprets it
directly in Dana S. Scott's graph model `Pω`, following *Data Types as Lattices*, *SIAM Journal
on Computing* 5(3):522–587 (September 1976), `doi:10.1137/0205037`, Section 2.

## Prior-Art Credit and Context

The graph model `Pω` was introduced by Dana Scott (1976, `doi:10.1137/0205037`) as an
elementary, purely lattice-theoretic alternative to his 1972 inverse-limit model `D_∞`,
alongside Gordon Plotkin's `T^ω` (1972/1978). De Bruijn parallel-substitution techniques follow
the standard Autosubst-style formulation widely used across Coq, Isabelle/HOL, and Lean
mechanizations of the untyped `λ`-calculus.

## Contents

1. **Untyped `λ`-calculus syntax (`LamTerm`):** de Bruijn variables `var`, abstraction `lam`,
   application `app`, parallel renaming `ren`, capture-avoiding parallel substitution `psubst`,
   single-variable substitution `subst0`, syntactic `Closed` scope predicate, one-step `β`
   reduction `BetaStep`, and full `β`-conversion `BetaConv`.
2. **Graph-model denotational semantics (`denote`):** environment operations (`emptyEnv`,
   `consEnv`, `updateEnv`, `envOfList`), coordinatewise Scott continuity
   (`denote_scottCont_coord`, `denote_scottCont_head`), exact semantic substitution
   (`denote_ren`, `denote_psubst`, `denote_subst0`), and closed-term environment independence
   (`denote_closed_indep`).
3. **Soundness, consistency, and standard combinators:** full `β`-soundness (`denote_betaConv`),
   Rule `ξ` (`denote_xi`), SKI combinators (`lamI`, `lamK`, `lamKI`, `lamS`), unsolvable term
   `Ω = (λx. x x)(λx. x x)` denoting exact `⊥ = ∅` (`denote_lamOmega`), semantic consistency
   (`denote_K_ne_KI`, `betaConv_not_K_KI`), and injectivity on Church numerals
   (`denote_churchNum_injective`, `betaConv_not_churchNum_of_ne`).
4. **Failure of unrestricted `η` in `Pω` (sharpness):** explicit finite witness
   `etaCounterexample = {pair 0 0}` satisfying `pApp u = pApp (graph (pApp u))` yet
   `u ≠ graph (pApp u)` and `denote ρ (etaExpand (var 0)) ≠ denote ρ (var 0)`, contrasted with
   restricted `η`-soundness on every `λ`-abstraction (`denote_etaExpand_lam`) and the exact
   extensionality criterion (`denote_etaExpand_var0_iff`).
-/

namespace PNP.Scott76GraphModelLambdaCore

open PNP.Scott76PomegaLatticeCore

/-! ## Section 1: Untyped `λ`-Calculus Syntax, Substitution, and `β`-Conversion -/

/-- Untyped `λ`-calculus terms in de Bruijn index representation. -/
inductive LamTerm : Type
  -- De Bruijn variable index.
  | var (idx : ℕ) : LamTerm
  -- Lambda abstraction binding index `0` in `body`.
  | lam (body : LamTerm) : LamTerm
  -- Function application `fn arg`.
  | app (fn arg : LamTerm) : LamTerm
  deriving DecidableEq, Repr

/-- Lift a variable renaming under one `λ`-binder. -/
def upRen (ξ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ξ i + 1

/-- Parallel variable renaming on `LamTerm`. -/
def ren (ξ : ℕ → ℕ) : LamTerm → LamTerm
  | .var i => .var (ξ i)
  | .lam t => .lam (ren (upRen ξ) t)
  | .app t₁ t₂ => .app (ren ξ t₁) (ren ξ t₂)

/-- Lift a parallel substitution under one `λ`-binder (capture-avoiding). -/
def upSubst (σ : ℕ → LamTerm) : ℕ → LamTerm
  | 0 => .var 0
  | i + 1 => ren Nat.succ (σ i)

/-- Capture-avoiding parallel substitution on `LamTerm`. -/
def psubst (σ : ℕ → LamTerm) : LamTerm → LamTerm
  | .var i => σ i
  | .lam t => .lam (psubst (upSubst σ) t)
  | .app t₁ t₂ => .app (psubst σ t₁) (psubst σ t₂)

/-- Single-variable substitution `t[0 := s]` shifting all remaining free variables down by `1`. -/
def subst0 (t s : LamTerm) : LamTerm :=
  psubst (fun i => match i with | 0 => s | j + 1 => .var j) t

/-- Syntactic `η`-expansion `λ. (↑t) 0` of a term `t`. -/
def etaExpand (t : LamTerm) : LamTerm :=
  .lam (.app (ren Nat.succ t) (.var 0))

/-- Scope predicate: all free de Bruijn indices in `t` are strictly less than `n`. -/
def Closed (n : ℕ) : LamTerm → Prop
  | .var i => i < n
  | .lam t => Closed (n + 1) t
  | .app t₁ t₂ => Closed n t₁ ∧ Closed n t₂

/-- One-step full `β`-reduction relation (closed under all term contexts). -/
inductive BetaStep : LamTerm → LamTerm → Prop
  -- Top-level `β`-contraction `(λ. t) s →_β t[0 := s]`.
  | beta (t s : LamTerm) : BetaStep (.app (.lam t) s) (subst0 t s)
  -- Congruence in the function position of an application.
  | appL {t₁ t₁' t₂ : LamTerm} : BetaStep t₁ t₁' → BetaStep (.app t₁ t₂) (.app t₁' t₂)
  -- Congruence in the argument position of an application.
  | appR {t₁ t₂ t₂' : LamTerm} : BetaStep t₂ t₂' → BetaStep (.app t₁ t₂) (.app t₁ t₂')
  -- Congruence under a `λ`-abstraction.
  | lam {t t' : LamTerm} : BetaStep t t' → BetaStep (.lam t) (.lam t')

/-- Full `β`-conversion: reflexive, symmetric, transitive closure of `BetaStep`. -/
inductive BetaConv : LamTerm → LamTerm → Prop
  -- Single `β`-reduction step.
  | step {t₁ t₂ : LamTerm} : BetaStep t₁ t₂ → BetaConv t₁ t₂
  -- Reflexivity.
  | refl (t : LamTerm) : BetaConv t t
  -- Symmetry.
  | symm {t₁ t₂ : LamTerm} : BetaConv t₁ t₂ → BetaConv t₂ t₁
  -- Transitivity.
  | trans {t₁ t₂ t₃ : LamTerm} : BetaConv t₁ t₂ → BetaConv t₂ t₃ → BetaConv t₁ t₃

/-- Left application congruence for `BetaConv`. -/
theorem betaConv_appL {t₁ t₁' t₂ : LamTerm} (h : BetaConv t₁ t₁') :
    BetaConv (.app t₁ t₂) (.app t₁' t₂) := by
  induction h with
  | step hs => exact .step (.appL hs)
  | refl t => exact .refl (.app t t₂)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Right application congruence for `BetaConv`. -/
theorem betaConv_appR {t₁ t₂ t₂' : LamTerm} (h : BetaConv t₂ t₂') :
    BetaConv (.app t₁ t₂) (.app t₁ t₂') := by
  induction h with
  | step hs => exact .step (.appR hs)
  | refl t => exact .refl (.app t₁ t)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Simultaneous application congruence for `BetaConv`. -/
theorem betaConv_app {t₁ t₁' t₂ t₂' : LamTerm} (h₁ : BetaConv t₁ t₁') (h₂ : BetaConv t₂ t₂') :
    BetaConv (.app t₁ t₂) (.app t₁' t₂') :=
  .trans (betaConv_appL h₁) (betaConv_appR h₂)

/-- Abstraction congruence for `BetaConv`. -/
theorem betaConv_lam {t t' : LamTerm} (h : BetaConv t t') :
    BetaConv (.lam t) (.lam t') := by
  induction h with
  | step hs => exact .step (.lam hs)
  | refl t => exact .refl (.lam t)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Section 2: Environments, Denotation in `Pω`, Continuity, and Substitution -/

/-- Variable environments mapping de Bruijn indices to elements of `Pω`. -/
abbrev Env : Type := ℕ → Pomega

/-- The bottom environment mapping every de Bruijn index to `∅`. -/
def emptyEnv : Env := fun _ => ∅

/-- Extend an environment `ρ` by binding index `0` to `d` and shifting existing indices. -/
def consEnv (d : Pomega) (ρ : Env) : Env
  | 0 => d
  | i + 1 => ρ i

/-- Update coordinate `k` of an environment `ρ` to `d`, leaving all other coordinates fixed. -/
def updateEnv (ρ : Env) (k : ℕ) (d : Pomega) : Env :=
  fun i => if i = k then d else ρ i

/-- Convert a finite list of `Pω` values into an environment (defaulting to `∅`). -/
def envOfList (xs : List Pomega) : Env :=
  fun i => xs.getD i ∅

/-- Consing onto a list environment agrees with `consEnv`. -/
theorem envOfList_cons (d : Pomega) (xs : List Pomega) :
    envOfList (d :: xs) = consEnv d (envOfList xs) := by
  funext i
  cases i <;> rfl

/-- Updating index `0` of `consEnv a ρ` replaces `a` with `d`. -/
theorem updateEnv_consEnv_zero (a d : Pomega) (ρ : Env) :
    updateEnv (consEnv a ρ) 0 d = consEnv d ρ := by
  funext i
  cases i <;> simp [updateEnv, consEnv]

/-- Consing `a` onto `updateEnv ρ k d` equals updating index `k + 1` of `consEnv a ρ`. -/
theorem consEnv_updateEnv (a d : Pomega) (ρ : Env) (k : ℕ) :
    consEnv a (updateEnv ρ k d) = updateEnv (consEnv a ρ) (k + 1) d := by
  funext i
  cases i <;> simp [updateEnv, consEnv]

/-- Scott's graph-model denotation of an untyped `λ`-term in `Pω` (Scott 1976 §2). -/
def denote (ρ : Env) : LamTerm → Pomega
  | .var i => ρ i
  | .lam t => graph (fun d => denote (consEnv d ρ) t)
  | .app t₁ t₂ => pApp (denote ρ t₁) (denote ρ t₂)

/-- List-environment convenience wrapper `denoteList xs t = denote (envOfList xs) t`. -/
def denoteList (xs : List Pomega) (t : LamTerm) : Pomega :=
  denote (envOfList xs) t

/-- Denotation is monotone with respect to pointwise environment inclusion. -/
theorem denote_mono_env (t : LamTerm) {ρ₁ ρ₂ : Env} (h : ∀ i, ρ₁ i ⊆ ρ₂ i) :
    denote ρ₁ t ⊆ denote ρ₂ t := by
  induction t generalizing ρ₁ ρ₂ with
  | var i => exact h i
  | lam t ih =>
    apply graph_mono
    intro d
    apply ih
    intro i
    cases i with
    | zero => exact le_rfl
    | succ j => exact h j
  | app t₁ t₂ ih₁ ih₂ =>
    exact (pApp_mono_left (ih₁ h) (denote ρ₁ t₂)).trans (pApp_mono_right (denote ρ₂ t₁) (ih₂ h))

/-- **Coordinatewise Continuity of Denotation:** for every term `t`, environment `ρ`, and
coordinate `k`, the map `d ↦ denote (updateEnv ρ k d) t` is Scott-continuous on `Pω`. -/
theorem denote_scottCont_coord (t : LamTerm) (ρ : Env) (k : ℕ) :
    ScottCont (fun d => denote (updateEnv ρ k d) t) := by
  induction t generalizing ρ k with
  | var i =>
    by_cases hik : i = k
    · simpa [denote, updateEnv, hik] using scottCont_id
    · simpa [denote, updateEnv, hik] using scottCont_const (ρ i)
  | app t₁ t₂ ih₁ ih₂ =>
    exact scottCont_comp2 scottCont2_pApp (ih₁ ρ k) (ih₂ ρ k)
  | lam t ih =>
    have hfun : (fun d => denote (updateEnv ρ k d) (.lam t)) =
        (fun d => graph (fun a => denote (updateEnv (consEnv a ρ) (k + 1) d) t)) := by
      funext d
      simp only [denote]
      congr 1
      funext a
      rw [consEnv_updateEnv]
    rw [hfun]
    exact scottCont_graph_param (fun a => ih (consEnv a ρ) (k + 1))

/-- **Head-Variable Continuity of Denotation:** for every term `t` and environment `ρ`,
`d ↦ denote (consEnv d ρ) t` is Scott-continuous on `Pω`. -/
theorem denote_scottCont_head (t : LamTerm) (ρ : Env) :
    ScottCont (fun d => denote (consEnv d ρ) t) := by
  have hfun : (fun d => denote (consEnv d ρ) t) =
      (fun d => denote (updateEnv (consEnv ∅ ρ) 0 d) t) := by
    funext d
    rw [updateEnv_consEnv_zero]
  rw [hfun]
  exact denote_scottCont_coord t (consEnv ∅ ρ) 0

/-- Semantic renaming lemma: `denote ρ (ren ξ t) = denote (ρ ∘ ξ) t`. -/
theorem denote_ren (t : LamTerm) (ρ : Env) (ξ : ℕ → ℕ) :
    denote ρ (ren ξ t) = denote (fun i => ρ (ξ i)) t := by
  induction t generalizing ρ ξ with
  | var i => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp [denote, ren, ih₁, ih₂]
  | lam t ih =>
    simp only [denote, ren]
    congr 1
    funext d
    rw [ih]
    congr 1
    funext i
    cases i <;> rfl

/-- Exact semantic parallel-substitution lemma:
`denote ρ (psubst σ t) = denote (fun i => denote ρ (σ i)) t`. -/
theorem denote_psubst (t : LamTerm) (ρ : Env) (σ : ℕ → LamTerm) :
    denote ρ (psubst σ t) = denote (fun i => denote ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | var i => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp [denote, psubst, ih₁, ih₂]
  | lam t ih =>
    simp only [denote, psubst]
    congr 1
    funext d
    rw [ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [consEnv, upSubst]
      rw [denote_ren]
      rfl

/-- Exact semantic single-substitution lemma:
`denote ρ (subst0 t s) = denote (consEnv (denote ρ s) ρ) t`. -/
theorem denote_subst0 (t s : LamTerm) (ρ : Env) :
    denote ρ (subst0 t s) = denote (consEnv (denote ρ s) ρ) t := by
  unfold subst0
  rw [denote_psubst]
  congr 1
  funext i
  cases i <;> rfl

/-- Closed-scope environment independence: if `Closed n t` and `ρ₁`, `ρ₂` agree below `n`,
then `denote ρ₁ t = denote ρ₂ t`. -/
theorem denote_closed_indep {n : ℕ} {t : LamTerm} (hc : Closed n t)
    {ρ₁ ρ₂ : Env} (heq : ∀ i < n, ρ₁ i = ρ₂ i) :
    denote ρ₁ t = denote ρ₂ t := by
  induction t generalizing n ρ₁ ρ₂ with
  | var i => exact heq i hc
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [denote, ih₁ hc.1 heq, ih₂ hc.2 heq]
  | lam t ih =>
    simp only [denote]
    congr 1
    funext d
    apply ih hc
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact heq j (Nat.lt_of_succ_lt_succ hi)

/-- Closed terms (`Closed 0 t`) have environment-independent denotations in `Pω`. -/
theorem denote_closed_eq {t : LamTerm} (hc : Closed 0 t) (ρ₁ ρ₂ : Env) :
    denote ρ₁ t = denote ρ₂ t :=
  denote_closed_indep hc (fun _ hi => (Nat.not_lt_zero _ hi).elim)

/-! ## Section 3: Full `β`-Soundness, Rule `ξ`, Combinators, and Consistency -/

/-- One-step `β`-soundness: every `β`-reduction step preserves denotation in `Pω`. -/
theorem denote_betaStep {t₁ t₂ : LamTerm} (h : BetaStep t₁ t₂) (ρ : Env) :
    denote ρ t₁ = denote ρ t₂ := by
  induction h generalizing ρ with
  | beta t s =>
    simp only [denote]
    rw [pApp_graph (denote_scottCont_head t ρ), denote_subst0]
  | appL _ ih =>
    simp only [denote, ih ρ]
  | appR _ ih =>
    simp only [denote, ih ρ]
  | lam _ ih =>
    simp only [denote]
    congr 1
    funext d
    exact ih (consEnv d ρ)

/-- **Full `β`-Soundness in `Pω`:** `β`-convertible terms have identical denotations under
every environment `ρ`. -/
theorem denote_betaConv {t₁ t₂ : LamTerm} (h : BetaConv t₁ t₂) (ρ : Env) :
    denote ρ t₁ = denote ρ t₂ := by
  induction h with
  | step hs => exact denote_betaStep hs ρ
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Rule `ξ` in `Pω`:** extensional agreement of abstraction bodies across all `d : Pω`
implies equality of their `λ`-abstraction denotations. -/
theorem denote_xi {t₁ t₂ : LamTerm} {ρ : Env}
    (h : ∀ d : Pomega, denote (consEnv d ρ) t₁ = denote (consEnv d ρ) t₂) :
    denote ρ (.lam t₁) = denote ρ (.lam t₂) := by
  simp only [denote]
  congr 1
  exact funext h

/-- Identity combinator `I = λx. x`. -/
def lamI : LamTerm := .lam (.var 0)

/-- Constant combinator `K = λx. λy. x`. -/
def lamK : LamTerm := .lam (.lam (.var 1))

/-- Second-projection combinator `KI = λx. λy. y`. -/
def lamKI : LamTerm := .lam (.lam (.var 0))

/-- Substitution combinator `S = λx. λy. λz. (x z) (y z)`. -/
def lamS : LamTerm :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Self-application term `Δ = λx. x x`. -/
def lamDelta : LamTerm := .lam (.app (.var 0) (.var 0))

/-- Divergent / unsolvable term `Ω = (λx. x x) (λx. x x)`. -/
def lamOmega : LamTerm := .app lamDelta lamDelta

/-- Iterated application `f^n x` in `LamTerm`. -/
def iterApp (f x : LamTerm) : ℕ → LamTerm
  | 0 => x
  | n + 1 => .app f (iterApp f x n)

/-- Church numeral `c_n = λf. λx. f^n x`. -/
def churchNum (n : ℕ) : LamTerm :=
  .lam (.lam (iterApp (.var 1) (.var 0) n))

/-- Semantic action of `I`: `pApp (denote ρ lamI) x = x`. -/
theorem denote_lamI_app (ρ : Env) (x : Pomega) :
    pApp (denote ρ lamI) x = x := by
  unfold lamI
  change pApp (graph (fun d => denote (consEnv d ρ) (.var 0))) x = x
  rw [pApp_graph (denote_scottCont_head (.var 0) ρ)]
  rfl

/-- Semantic action of `K`: `pApp (pApp (denote ρ lamK) x) y = x`. -/
theorem denote_lamK_app (ρ : Env) (x y : Pomega) :
    pApp (pApp (denote ρ lamK) x) y = x := by
  unfold lamK
  change pApp (pApp (graph (fun d => denote (consEnv d ρ) (.lam (.var 1)))) x) y = x
  rw [pApp_graph (denote_scottCont_head (.lam (.var 1)) ρ)]
  change pApp (graph (fun d => denote (consEnv d (consEnv x ρ)) (.var 1))) y = x
  rw [pApp_graph (denote_scottCont_head (.var 1) (consEnv x ρ))]
  rfl

/-- Semantic action of `KI`: `pApp (pApp (denote ρ lamKI) x) y = y`. -/
theorem denote_lamKI_app (ρ : Env) (x y : Pomega) :
    pApp (pApp (denote ρ lamKI) x) y = y := by
  unfold lamKI
  change pApp (pApp (graph (fun d => denote (consEnv d ρ) (.lam (.var 0)))) x) y = y
  rw [pApp_graph (denote_scottCont_head (.lam (.var 0)) ρ)]
  change pApp (graph (fun d => denote (consEnv d (consEnv x ρ)) (.var 0))) y = y
  rw [pApp_graph (denote_scottCont_head (.var 0) (consEnv x ρ))]
  rfl

/-- Semantic action of `S`: `pApp (pApp (pApp (denote ρ lamS) x) y) z = pApp (pApp x z) (pApp y z)`. -/
theorem denote_lamS_app (ρ : Env) (x y z : Pomega) :
    pApp (pApp (pApp (denote ρ lamS) x) y) z = pApp (pApp x z) (pApp y z) := by
  unfold lamS
  let body := LamTerm.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))
  change pApp (pApp (pApp (graph (fun d => denote (consEnv d ρ) (.lam (.lam body)))) x) y) z =
    pApp (pApp x z) (pApp y z)
  rw [pApp_graph (denote_scottCont_head (.lam (.lam body)) ρ)]
  change pApp (pApp (graph (fun d => denote (consEnv d (consEnv x ρ)) (.lam body))) y) z =
    pApp (pApp x z) (pApp y z)
  rw [pApp_graph (denote_scottCont_head (.lam body) (consEnv x ρ))]
  change pApp (graph (fun d => denote (consEnv d (consEnv y (consEnv x ρ))) body)) z =
    pApp (pApp x z) (pApp y z)
  rw [pApp_graph (denote_scottCont_head body (consEnv y (consEnv x ρ)))]
  rfl

/-- Finite-rank induction showing `pApp (finSet k) (finSet k) = ∅` whenever
`finSet k ⊆ graph (fun x => pApp x x)`. -/
theorem pApp_self_finSet_empty_of_subset_delta (k : ℕ)
    (hk : finSet k ⊆ graph (fun x => pApp x x)) :
    pApp (finSet k) (finSet k) = ∅ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    ext m
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, hnm, hnk⟩
    have hlt : n < k := lt_code_of_pair_mem_finSet hnm
    have hmem : pair n m ∈ graph (fun x => pApp x x) := hk hnm
    rw [pair_mem_graph_iff] at hmem
    have hempty := ih n hlt (hnk.trans hk)
    rw [hempty] at hmem
    exact hmem

/-- **Bottom Denotation of `Ω`:** the unsolvable self-application term
`Ω = (λx. x x) (λx. x x)` denotes exact `⊥ = ∅` in `Pω`. -/
theorem denote_lamOmega (ρ : Env) : denote ρ lamOmega = ∅ := by
  have hdelta : denote ρ lamDelta = graph (fun x => pApp x x) := by
    simp [lamDelta, denote, consEnv]
  change pApp (denote ρ lamDelta) (denote ρ lamDelta) = ∅
  rw [hdelta]
  ext m
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨n, hnm, hnsub⟩
  classical
  let k := codeOfFinset (insert (pair n m) (finSetOf n))
  have hk_sub : finSet k ⊆ graph (fun x => pApp x x) := by
    intro a ha
    rw [finSet_codeOfFinset] at ha
    simp only [Finset.coe_insert, Set.mem_insert_iff] at ha
    rcases ha with rfl | han
    · exact hnm
    · exact hnsub han
  have hm_k : m ∈ pApp (finSet k) (finSet k) := by
    refine ⟨n, ?_, ?_⟩
    · rw [finSet_codeOfFinset]
      simp
    · intro a ha
      rw [finSet_codeOfFinset]
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      exact Or.inr ha
  rw [pApp_self_finSet_empty_of_subset_delta k hk_sub] at hm_k
  exact hm_k

/-- **Model Non-Triviality:** `K` and `KI` have distinct denotations in `Pω`. -/
theorem denote_K_ne_KI (ρ : Env) : denote ρ lamK ≠ denote ρ lamKI := by
  intro heq
  have h1 := congrArg (fun u => pApp (pApp u {0}) ∅) heq
  rw [denote_lamK_app, denote_lamKI_app] at h1
  have hmem : (0 : ℕ) ∈ (∅ : Pomega) := h1 ▸ (Set.mem_singleton 0)
  exact hmem

/-- **Consistency of the Untyped `λ`-Calculus (`β`-Theory):** `K` and `KI` are not
`β`-convertible. -/
theorem betaConv_not_K_KI : ¬ BetaConv lamK lamKI := fun h =>
  denote_K_ne_KI emptyEnv (denote_betaConv h emptyEnv)

/-- Semantic evaluation of `iterApp`: applying `iterApp (var 1) (var 0) n` under `f, x` yields
the `n`-fold iterate `(pApp f)^[n] x`. -/
theorem denote_iterApp (f x : Pomega) (ρ : Env) (n : ℕ) :
    denote (consEnv x (consEnv f ρ)) (iterApp (.var 1) (.var 0) n) = (pApp f)^[n] x := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    simp only [iterApp, denote, consEnv, ih, Function.iterate_succ_apply']

/-- Semantic evaluation of Church numerals: `pApp (pApp (denote ρ (churchNum n)) f) x = (pApp f)^[n] x`. -/
theorem denote_churchNum_app (ρ : Env) (n : ℕ) (f x : Pomega) :
    pApp (pApp (denote ρ (churchNum n)) f) x = (pApp f)^[n] x := by
  unfold churchNum
  let body := iterApp (.var 1) (.var 0) n
  change pApp (pApp (graph (fun d => denote (consEnv d ρ) (.lam body))) f) x = (pApp f)^[n] x
  rw [pApp_graph (denote_scottCont_head (.lam body) ρ)]
  change pApp (graph (fun d => denote (consEnv d (consEnv f ρ)) body)) x = (pApp f)^[n] x
  rw [pApp_graph (denote_scottCont_head body (consEnv f ρ))]
  exact denote_iterApp f x ρ n

/-- Successor shift on `Pω`: `shiftSucc x = { k + 1 | k ∈ x }`. -/
def shiftSucc (x : Pomega) : Pomega := (fun k => k + 1) '' x

/-- `shiftSucc` is Scott-continuous on `Pω`. -/
theorem scottCont_shiftSucc : ScottCont shiftSucc := by
  apply scottCont_of_mono_finWitness
  · intro x y hxy m hm
    rcases hm with ⟨k, hk, rfl⟩
    exact ⟨k, hxy hk, rfl⟩
  · intro x m hm
    rcases hm with ⟨k, hk, rfl⟩
    refine ⟨codeOfFinset {k}, ?_, ?_⟩
    · rw [finSet_singleton]
      exact Set.singleton_subset_iff.mpr hk
    · rw [finSet_singleton]
      exact ⟨k, rfl, rfl⟩

/-- Iterating `shiftSucc` `n` times on `{0}` yields the exact singleton `{n}`. -/
theorem shiftSucc_iterate_singleton (n : ℕ) : shiftSucc^[n] ({0} : Pomega) = {n} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext m
    simp [shiftSucc]

/-- **Injectivity on Church Numerals:** distinct Church numerals have distinct denotations in
`Pω`. -/
theorem denote_churchNum_injective (ρ : Env) {m n : ℕ}
    (h : denote ρ (churchNum m) = denote ρ (churchNum n)) : m = n := by
  have happ := congrArg (fun u => pApp (pApp u (graph shiftSucc)) {0}) h
  rw [denote_churchNum_app, denote_churchNum_app,
    pApp_graph_fun scottCont_shiftSucc,
    shiftSucc_iterate_singleton m, shiftSucc_iterate_singleton n] at happ
  have hm : m ∈ ({n} : Pomega) := happ ▸ (Set.mem_singleton m)
  exact Set.mem_singleton_iff.mp hm

/-- Distinct Church numerals are never `β`-convertible. -/
theorem betaConv_not_churchNum_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ BetaConv (churchNum m) (churchNum n) := fun h =>
  hne (denote_churchNum_injective emptyEnv (denote_betaConv h emptyEnv))

/-! ## Section 4: Failure of Unrestricted `η` in `Pω` (Sharpness — Scott 1976 §2) -/

/-- Explicit finite witness separating `Pω` from extensional `λ`-models: `u = {pair 0 0}`. -/
def etaCounterexample : Pomega := {pair 0 0}

/-- `pApp etaCounterexample` is the constant function returning `{0}`. -/
theorem pApp_etaCounterexample (x : Pomega) : pApp etaCounterexample x = {0} := by
  ext m
  simp only [pApp, etaCounterexample, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hpair, _⟩
    exact (pair_injective hpair).2
  · rintro rfl
    exact ⟨0, rfl, by simp⟩

/-- `etaCounterexample` and `graph (pApp etaCounterexample)` induce the exact same function. -/
theorem pApp_graph_pApp_etaCounterexample :
    pApp (graph (pApp etaCounterexample)) = pApp etaCounterexample :=
  pApp_graph_fun (scottCont_pApp etaCounterexample)

/-- The pair `(1, 0)` belongs to `graph (pApp etaCounterexample)` because `e_0 = ∅ ⊆ e_1`. -/
theorem pair_one_zero_mem_graph_pApp_etaCounterexample :
    pair 1 0 ∈ graph (pApp etaCounterexample) := by
  rw [pair_mem_graph_iff, pApp_etaCounterexample]
  exact Set.mem_singleton 0

/-- The pair `(1, 0)` does NOT belong to `etaCounterexample = {pair 0 0}`. -/
theorem pair_one_zero_not_mem_etaCounterexample :
    pair 1 0 ∉ etaCounterexample := by
  intro hmem
  have h := (pair_injective (Set.mem_singleton_iff.mp hmem)).1
  exact Nat.one_ne_zero h

/-- **Non-Extensionality Witness in `Pω`:** `etaCounterexample ≠ graph (pApp etaCounterexample)`
even though `pApp etaCounterexample = pApp (graph (pApp etaCounterexample))`. -/
theorem etaCounterexample_ne_graph_pApp :
    etaCounterexample ≠ graph (pApp etaCounterexample) := by
  intro heq
  exact pair_one_zero_not_mem_etaCounterexample
    (heq ▸ pair_one_zero_mem_graph_pApp_etaCounterexample)

/-- Denotation of syntactic `η`-expansion: `denote ρ (etaExpand t) = graph (pApp (denote ρ t))`. -/
theorem denote_etaExpand (ρ : Env) (t : LamTerm) :
    denote ρ (etaExpand t) = graph (pApp (denote ρ t)) := by
  simp only [etaExpand, denote]
  congr 1
  funext d
  rw [denote_ren]
  rfl

/-- **Failure of Unrestricted `η`-Conversion in `Pω`:** under `ρ = consEnv etaCounterexample emptyEnv`,
`etaExpand (var 0)` (`λy. x y`) and `var 0` (`x`) have strictly distinct denotations. -/
theorem denote_eta_fails_in_pomega :
    denote (consEnv etaCounterexample emptyEnv) (etaExpand (.var 0)) ≠
      denote (consEnv etaCounterexample emptyEnv) (.var 0) := by
  rw [denote_etaExpand]
  exact etaCounterexample_ne_graph_pApp.symm

/-- **Exact Characterization of `η`-Agreement at a Variable:** `etaExpand (var 0)` and `var 0`
denote the same element under `ρ` iff `ρ 0` is upward-closed in the first pair coordinate. -/
theorem denote_etaExpand_var0_iff (ρ : Env) :
    denote ρ (etaExpand (.var 0)) = denote ρ (.var 0) ↔
      ∀ n n' m : ℕ, pair n m ∈ ρ 0 → finSet n ⊆ finSet n' → pair n' m ∈ ρ 0 := by
  rw [denote_etaExpand]
  exact graph_pApp_eq_self_iff_upward_closed (ρ 0)

/-- **Restricted `η`-Soundness on `λ`-Abstractions:** every abstraction `lam t` already denotes
an exact graph element, so `etaExpand (lam t)` and `lam t` always agree in `Pω`. -/
theorem denote_etaExpand_lam (ρ : Env) (t : LamTerm) :
    denote ρ (etaExpand (.lam t)) = denote ρ (.lam t) := by
  rw [denote_etaExpand]
  simp only [denote]
  rw [pApp_graph_fun (denote_scottCont_head t ρ)]

/-- **Flagship Theorem 2 (Scott 1976 Untyped `λ`-Calculus Soundness, Consistency, and
`η`-Sharpness, `doi:10.1137/0205037` §2):**
In `Pω`, denotation is coordinatewise Scott-continuous and commutes with capture-avoiding
substitution, full `β`-conversion and Rule `ξ` are sound, the model is non-trivial (`K ≠ KI`,
distinct Church numerals are distinct, `Ω = ∅`), and unrestricted `η` fails cleanly on
`etaCounterexample = {pair 0 0}` while restricted `η` holds on all `λ`-abstractions. -/
theorem scott76_lambda_soundness_and_eta_sharpness :
    (∀ (t : LamTerm) (ρ : Env) (k : ℕ), ScottCont (fun d => denote (updateEnv ρ k d) t)) ∧
    (∀ (t s : LamTerm) (ρ : Env), denote ρ (subst0 t s) = denote (consEnv (denote ρ s) ρ) t) ∧
    (∀ {t₁ t₂ : LamTerm}, BetaConv t₁ t₂ → ∀ ρ : Env, denote ρ t₁ = denote ρ t₂) ∧
    (∀ {t₁ t₂ : LamTerm} {ρ : Env},
      (∀ d : Pomega, denote (consEnv d ρ) t₁ = denote (consEnv d ρ) t₂) →
        denote ρ (.lam t₁) = denote ρ (.lam t₂)) ∧
    (∀ ρ : Env, denote ρ lamK ≠ denote ρ lamKI) ∧
    (∀ (ρ : Env) {m n : ℕ}, denote ρ (churchNum m) = denote ρ (churchNum n) → m = n) ∧
    (∀ ρ : Env, denote ρ lamOmega = ∅) ∧
    (pApp etaCounterexample = pApp (graph (pApp etaCounterexample)) ∧
      etaCounterexample ≠ graph (pApp etaCounterexample) ∧
      denote (consEnv etaCounterexample emptyEnv) (etaExpand (.var 0)) ≠
        denote (consEnv etaCounterexample emptyEnv) (.var 0)) ∧
    (∀ (ρ : Env) (t : LamTerm), denote ρ (etaExpand (.lam t)) = denote ρ (.lam t)) :=
  ⟨denote_scottCont_coord,
   denote_subst0,
   fun h ρ => denote_betaConv h ρ,
   fun h => denote_xi h,
   denote_K_ne_KI,
   fun ρ _ _ h => denote_churchNum_injective ρ h,
   denote_lamOmega,
   ⟨pApp_graph_pApp_etaCounterexample.symm,
    etaCounterexample_ne_graph_pApp,
    denote_eta_fails_in_pomega⟩,
   denote_etaExpand_lam⟩

end PNP.Scott76GraphModelLambdaCore
