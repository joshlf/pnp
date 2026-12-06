/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AM01StepIndexedModelCore

/-!
# Fundamental Lemma, Semantic Type Safety, Negative Recursion, and Sharpness

This module proves the three flagship theorems of the step-indexed semantic model of
iso-recursive types from Andrew W. Appel and David McAllester, *"An indexed model of recursive
types for foundational proof-carrying code"*, *ACM Transactions on Programming Languages and
Systems* **23**(5):657–683 (September 2001), `doi:10.1145/504709.504712`.

## Context and Prior Art

Building on the operational calculus (`PNP.AM01RecursiveTypesSyntaxCore`) and the contractive
Banach fixpoint model (`PNP.AM01StepIndexedModelCore`), this module follows the semantic
soundness methodology of Appel and McAllester (2001), later developed further by Ahmed
(2004, 2006), Dreyer–Ahmed–Birkedal (2011), and Iris (Jung et al., 2018), alongside prior
Coq, Agda, and Lean mechanizations of step-indexed logical relations.

## Contents

1. **Flagship Theorem 1 — Fundamental Lemma (`fundamental_lemma`).** Every syntactic typing
   rule (`var`, `natLit`, `binop`, `natCase`, `lam`, `app`, `pair`, `fst`, `snd`, `inl`, `inr`,
   `caseSum`, `fold`, `unfold`) is proved as a semantic compatibility lemma via `EvalFrame`
   and `exprRel_bind`, yielding `HasType Γ e τ → SemHasType Γ e τ` for arbitrary (including
   negative/contravariant) iso-recursive types.
2. **Flagship Theorem 2 — Semantic Type Safety (`semantic_type_safety`) and Semantic-Only
   Escape Hatches.** Every semantically well-typed closed program is safe for all step counts
   (`∀ k e', RStepN k e e' → IsVal e' ∨ ∃ e'', RStep e' e''`), with two concrete semantic-only
   escape hatches (`deadBranchExpr` and `polyIdExpr`) proved semantically well-typed and safe
   yet rejected by syntactic `HasType` at every type.
3. **Flagship Theorem 3 — Negative-Recursion Witnesses (`omega`, `fixComb`), Non-Contractive
   Sharpness, and Executable `rfl`/`decide` Traces.** Constructs the self-application loop
   `omega` and CBV fixed-point combinator `fixComb` inside `μX. X → τ`, proves `omega` is
   well-typed at every type and safe while diverging forever, proves five sharpness theorems
   showing why omitting the `▷` (`k - 1`) step decrement breaks uniqueness/existence/contractiveness
   (including unguarded `μX. X`, unguarded `X → Nat`, Cantor's theorem on `α → (α → Bool)`, and
   unguarded vs guarded Heyting negation), and certifies concrete `rfl` traces for `fold`/`unfold`,
   recursive factorial (`fact 0 = 1`, `fact 3 = 6`, `fact 4 = 24`), and recursive list summation
   (`listSum [1, 2, 3] = 6`).
-/

namespace PNP.AM01FundamentalLemmaSoundnessTheorem

open PNP.AM01RecursiveTypesSyntaxCore
open PNP.AM01StepIndexedModelCore

/-! ## Section 1: CBV Evaluation Frames and Semantic Typing Compatibility Lemmas -/

/-- Left-operand evaluation frame for binary arithmetic `e₁ ⊕ e₂`. -/
theorem evalFrame_binopL (op : NatOp) (e₂ : RExpr) :
    EvalFrame (fun x => .binop op x e₂) where
  cong h := .binopL h
  inv {a b} hnv hs := by
    cases hs with
    | binopL h' => exact ⟨_, h', rfl⟩
    | binopR hv _ => exact False.elim (hnv hv)
    | binopBeta _ m _ => exact False.elim (hnv (.natLit m))

/-- Right-operand evaluation frame for binary arithmetic `v₁ ⊕ e₂` once `v₁` is a value. -/
theorem evalFrame_binopR (op : NatOp) {v₁ : RExpr} (hv₁ : IsVal v₁) :
    EvalFrame (fun x => .binop op v₁ x) where
  cong h := .binopR hv₁ h
  inv {a b} hnv hs := by
    cases hs with
    | binopL h' => exact False.elim (isVal_irreducible hv₁ _ h')
    | binopR _ h' => exact ⟨_, h', rfl⟩
    | binopBeta _ _ n => exact False.elim (hnv (.natLit n))

/-- Scrutinee evaluation frame for `natCase`. -/
theorem evalFrame_natCase (e₀ e₁ : RExpr) :
    EvalFrame (fun x => .natCase x e₀ e₁) where
  cong h := .natCaseS h
  inv {a b} hnv hs := by
    cases hs with
    | natCaseS h' => exact ⟨_, h', rfl⟩
    | natCaseZero _ _ => exact False.elim (hnv (.natLit 0))
    | natCaseSucc n _ _ => exact False.elim (hnv (.natLit (n + 1)))

/-- Function-position evaluation frame for application `e₁ e₂`. -/
theorem evalFrame_appL (e₂ : RExpr) :
    EvalFrame (fun x => .app x e₂) where
  cong h := .appL h
  inv {a b} hnv hs := by
    cases hs with
    | appL h' => exact ⟨_, h', rfl⟩
    | appR hv _ => exact False.elim (hnv hv)
    | appBeta _ => exact False.elim (hnv (.lam _))

/-- Argument-position evaluation frame for application `v₁ e₂` once `v₁` is a value. -/
theorem evalFrame_appR {v₁ : RExpr} (hv₁ : IsVal v₁) :
    EvalFrame (fun x => .app v₁ x) where
  cong h := .appR hv₁ h
  inv {a b} hnv hs := by
    cases hs with
    | appL h' => exact False.elim (isVal_irreducible hv₁ _ h')
    | appR _ h' => exact ⟨_, h', rfl⟩
    | appBeta hv₂ => exact False.elim (hnv hv₂)

/-- First-component evaluation frame for pairs `⟨e₁, e₂⟩`. -/
theorem evalFrame_pairL (e₂ : RExpr) :
    EvalFrame (fun x => .pair x e₂) where
  cong h := .pairL h
  inv {a b} hnv hs := by
    cases hs with
    | pairL h' => exact ⟨_, h', rfl⟩
    | pairR hv _ => exact False.elim (hnv hv)

/-- Second-component evaluation frame for pairs `⟨v₁, e₂⟩` once `v₁` is a value. -/
theorem evalFrame_pairR {v₁ : RExpr} (hv₁ : IsVal v₁) :
    EvalFrame (fun x => .pair v₁ x) where
  cong h := .pairR hv₁ h
  inv {a b} _ hs := by
    cases hs with
    | pairL h' => exact False.elim (isVal_irreducible hv₁ _ h')
    | pairR _ h' => exact ⟨_, h', rfl⟩

/-- Evaluation frame for first projection `π₁ e`. -/
theorem evalFrame_fst : EvalFrame RExpr.fst where
  cong h := .fstS h
  inv {a b} hnv hs := by
    cases hs with
    | fstS h' => exact ⟨_, h', rfl⟩
    | fstBeta hv₁ hv₂ => exact False.elim (hnv (.pair hv₁ hv₂))

/-- Evaluation frame for second projection `π₂ e`. -/
theorem evalFrame_snd : EvalFrame RExpr.snd where
  cong h := .sndS h
  inv {a b} hnv hs := by
    cases hs with
    | sndS h' => exact ⟨_, h', rfl⟩
    | sndBeta hv₁ hv₂ => exact False.elim (hnv (.pair hv₁ hv₂))

/-- Evaluation frame for left sum injection `inl e`. -/
theorem evalFrame_inl : EvalFrame RExpr.inl where
  cong h := .inlS h
  inv {a b} _ hs := by
    cases hs with
    | inlS h' => exact ⟨_, h', rfl⟩

/-- Evaluation frame for right sum injection `inr e`. -/
theorem evalFrame_inr : EvalFrame RExpr.inr where
  cong h := .inrS h
  inv {a b} _ hs := by
    cases hs with
    | inrS h' => exact ⟨_, h', rfl⟩

/-- Scrutinee evaluation frame for sum elimination `caseSum`. -/
theorem evalFrame_caseSum (e₁ e₂ : RExpr) :
    EvalFrame (fun x => .caseSum x e₁ e₂) where
  cong h := .caseSumS h
  inv {a b} hnv hs := by
    cases hs with
    | caseSumS h' => exact ⟨_, h', rfl⟩
    | caseSumInl hv => exact False.elim (hnv (.inl hv))
    | caseSumInr hv => exact False.elim (hnv (.inr hv))

/-- Evaluation frame for iso-recursive `fold e`. -/
theorem evalFrame_fold : EvalFrame RExpr.fold where
  cong h := .foldS h
  inv {a b} _ hs := by
    cases hs with
    | foldS h' => exact ⟨_, h', rfl⟩

/-- Evaluation frame for iso-recursive `unfold e`. -/
theorem evalFrame_unfold : EvalFrame RExpr.unfold where
  cong h := .unfoldS h
  inv {a b} hnv hs := by
    cases hs with
    | unfoldS h' => exact ⟨_, h', rfl⟩
    | unfoldBeta hv => exact False.elim (hnv (.fold hv))

/-- Semantic compatibility lemma for variables. -/
theorem semType_var {Γ : TyCtx} {i : Nat} {τ : RTy} (h : Γ[i]? = some τ) :
    SemHasType Γ (.var i) τ := by
  intro ρ k γ hγ
  exact exprRel_val (hγ i τ h)

/-- Semantic compatibility lemma for natural-number literals. -/
theorem semType_natLit (Γ : TyCtx) (n : Nat) :
    SemHasType Γ (.natLit n) .nat := by
  intro ρ k γ _
  exact exprRel_val ⟨n, rfl⟩

/-- Semantic compatibility lemma for binary arithmetic operations. -/
theorem semType_binop {Γ : TyCtx} {op : NatOp} {e₁ e₂ : RExpr}
    (h₁ : SemHasType Γ e₁ .nat) (h₂ : SemHasType Γ e₂ .nat) :
    SemHasType Γ (.binop op e₁ e₂) .nat := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind (K := fun x => .binop op x (exprSubst γ e₂))
    (evalFrame_binopL op (exprSubst γ e₂)) (h₁ ρ k γ hγ) ?_
  intro j₁ hj₁ v₁ hv₁
  rcases hv₁ with ⟨m, rfl⟩
  have he₂ : ExprRel (valSem .nat ρ) (k - j₁) (exprSubst γ e₂) :=
    h₂ ρ (k - j₁) γ (ctxRel_down (Nat.sub_le k j₁) hγ)
  refine exprRel_bind (K := fun x => .binop op (.natLit m) x)
    (evalFrame_binopR op (IsVal.natLit m)) he₂ ?_
  intro j₂ _ v₂ hv₂
  rcases hv₂ with ⟨n, rfl⟩
  exact exprRel_anti_step (RStep.binopBeta op m n)
    (fun _ _ => exprRel_val ⟨evalNatOp op m n, rfl⟩)

/-- Semantic compatibility lemma for `natCase`. -/
theorem semType_natCase {Γ : TyCtx} {e e₀ e₁ : RExpr} {τ : RTy}
    (he : SemHasType Γ e .nat) (h₀ : SemHasType Γ e₀ τ) (h₁ : SemHasType (.nat :: Γ) e₁ τ) :
    SemHasType Γ (.natCase e e₀ e₁) τ := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind (K := fun x => .natCase x (exprSubst γ e₀) (exprSubst (upSubst γ) e₁))
    (evalFrame_natCase (exprSubst γ e₀) (exprSubst (upSubst γ) e₁))
    (he ρ k γ hγ) ?_
  intro j hj v hv
  rcases hv with ⟨n, rfl⟩
  cases n with
  | zero =>
    refine exprRel_anti_step (RStep.natCaseZero _ _) ?_
    intro k' hk'
    have hle : k' ≤ k := Nat.le_trans (Nat.le_of_lt hk') (Nat.sub_le k j)
    exact h₀ ρ k' γ (ctxRel_down hle hγ)
  | succ m =>
    refine exprRel_anti_step (RStep.natCaseSucc m _ _) ?_
    intro k' hk'
    rw [subst0_exprSubst_upSubst]
    have hle : k' ≤ k := Nat.le_trans (Nat.le_of_lt hk') (Nat.sub_le k j)
    exact h₁ ρ k' (substCons (.natLit m) γ)
      (ctxRel_cons (v := .natLit m) ⟨m, rfl⟩ (ctxRel_down hle hγ))

/-- Semantic compatibility lemma for lambda abstractions. -/
theorem semType_lam {Γ : TyCtx} {body : RExpr} {τ₁ τ₂ : RTy}
    (h : SemHasType (τ₁ :: Γ) body τ₂) :
    SemHasType Γ (.lam body) (.arr τ₁ τ₂) := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_val (T := valSem (.arr τ₁ τ₂) ρ) ?_
  refine ⟨exprSubst (upSubst γ) body, rfl, fun j hj arg harg => ?_⟩
  rw [subst0_exprSubst_upSubst]
  exact h ρ j (substCons arg γ) (ctxRel_cons harg (ctxRel_down hj hγ))

/-- Semantic compatibility lemma for function application. -/
theorem semType_app {Γ : TyCtx} {e₁ e₂ : RExpr} {τ₁ τ₂ : RTy}
    (h₁ : SemHasType Γ e₁ (.arr τ₁ τ₂)) (h₂ : SemHasType Γ e₂ τ₁) :
    SemHasType Γ (.app e₁ e₂) τ₂ := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind (K := fun x => .app x (exprSubst γ e₂))
    (evalFrame_appL (exprSubst γ e₂)) (h₁ ρ k γ hγ) ?_
  intro j₁ _ v₁ hv₁
  rcases hv₁ with ⟨body, rfl, hfn⟩
  have he₂ : ExprRel (valSem τ₁ ρ) (k - j₁) (exprSubst γ e₂) :=
    h₂ ρ (k - j₁) γ (ctxRel_down (Nat.sub_le k j₁) hγ)
  refine exprRel_bind (K := fun x => .app (.lam body) x)
    (evalFrame_appR (IsVal.lam body)) he₂ ?_
  intro j₂ _ v₂ hv₂
  refine exprRel_anti_step (RStep.appBeta ((valSem τ₁ ρ).isVal hv₂)) ?_
  intro k' hk'
  have hle : k' ≤ k - j₁ := Nat.le_trans (Nat.le_of_lt hk') (Nat.sub_le (k - j₁) j₂)
  exact hfn k' hle v₂ ((valSem τ₁ ρ).down (Nat.le_of_lt hk') hv₂)

/-- Semantic compatibility lemma for pairs. -/
theorem semType_pair {Γ : TyCtx} {e₁ e₂ : RExpr} {τ₁ τ₂ : RTy}
    (h₁ : SemHasType Γ e₁ τ₁) (h₂ : SemHasType Γ e₂ τ₂) :
    SemHasType Γ (.pair e₁ e₂) (.prod τ₁ τ₂) := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind (K := fun x => .pair x (exprSubst γ e₂))
    (evalFrame_pairL (exprSubst γ e₂)) (h₁ ρ k γ hγ) ?_
  intro j₁ _ v₁ hv₁
  have he₂ : ExprRel (valSem τ₂ ρ) (k - j₁) (exprSubst γ e₂) :=
    h₂ ρ (k - j₁) γ (ctxRel_down (Nat.sub_le k j₁) hγ)
  refine exprRel_bind (K := fun x => .pair v₁ x)
    (evalFrame_pairR ((valSem τ₁ ρ).isVal hv₁)) he₂ ?_
  intro j₂ _ v₂ hv₂
  exact exprRel_val ⟨v₁, v₂, rfl, (valSem τ₁ ρ).down (Nat.sub_le _ _) hv₁, hv₂⟩

/-- Semantic compatibility lemma for first projection. -/
theorem semType_fst {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy}
    (h : SemHasType Γ e (.prod τ₁ τ₂)) :
    SemHasType Γ (.fst e) τ₁ := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind evalFrame_fst (h ρ k γ hγ) ?_
  intro _ _ v hv
  rcases hv with ⟨v₁, v₂, rfl, hv₁, hv₂⟩
  refine exprRel_anti_step (RStep.fstBeta ((valSem τ₁ ρ).isVal hv₁) ((valSem τ₂ ρ).isVal hv₂)) ?_
  intro k' hk'
  exact exprRel_val ((valSem τ₁ ρ).down (Nat.le_of_lt hk') hv₁)

/-- Semantic compatibility lemma for second projection. -/
theorem semType_snd {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy}
    (h : SemHasType Γ e (.prod τ₁ τ₂)) :
    SemHasType Γ (.snd e) τ₂ := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind evalFrame_snd (h ρ k γ hγ) ?_
  intro _ _ v hv
  rcases hv with ⟨v₁, v₂, rfl, hv₁, hv₂⟩
  refine exprRel_anti_step (RStep.sndBeta ((valSem τ₁ ρ).isVal hv₁) ((valSem τ₂ ρ).isVal hv₂)) ?_
  intro k' hk'
  exact exprRel_val ((valSem τ₂ ρ).down (Nat.le_of_lt hk') hv₂)

/-- Semantic compatibility lemma for left sum injection. -/
theorem semType_inl {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy}
    (h : SemHasType Γ e τ₁) :
    SemHasType Γ (.inl e) (.sum τ₁ τ₂) := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind evalFrame_inl (h ρ k γ hγ) ?_
  intro _ _ v hv
  exact exprRel_val (Or.inl ⟨v, rfl, hv⟩)

/-- Semantic compatibility lemma for right sum injection. -/
theorem semType_inr {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy}
    (h : SemHasType Γ e τ₂) :
    SemHasType Γ (.inr e) (.sum τ₁ τ₂) := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind evalFrame_inr (h ρ k γ hγ) ?_
  intro _ _ v hv
  exact exprRel_val (Or.inr ⟨v, rfl, hv⟩)

/-- Semantic compatibility lemma for sum elimination. -/
theorem semType_caseSum {Γ : TyCtx} {e e₁ e₂ : RExpr} {τ₁ τ₂ τ : RTy}
    (he : SemHasType Γ e (.sum τ₁ τ₂))
    (h₁ : SemHasType (τ₁ :: Γ) e₁ τ) (h₂ : SemHasType (τ₂ :: Γ) e₂ τ) :
    SemHasType Γ (.caseSum e e₁ e₂) τ := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind
    (K := fun x => .caseSum x (exprSubst (upSubst γ) e₁) (exprSubst (upSubst γ) e₂))
    (evalFrame_caseSum (exprSubst (upSubst γ) e₁) (exprSubst (upSubst γ) e₂))
    (he ρ k γ hγ) ?_
  intro j _ v hv
  cases hv with
  | inl h =>
    rcases h with ⟨v₁, rfl, hv₁⟩
    refine exprRel_anti_step (RStep.caseSumInl ((valSem τ₁ ρ).isVal hv₁)) ?_
    intro k' hk'
    rw [subst0_exprSubst_upSubst]
    have hle : k' ≤ k := Nat.le_trans (Nat.le_of_lt hk') (Nat.sub_le k j)
    exact h₁ ρ k' (substCons v₁ γ)
      (ctxRel_cons ((valSem τ₁ ρ).down (Nat.le_of_lt hk') hv₁) (ctxRel_down hle hγ))
  | inr h =>
    rcases h with ⟨v₂, rfl, hv₂⟩
    refine exprRel_anti_step (RStep.caseSumInr ((valSem τ₂ ρ).isVal hv₂)) ?_
    intro k' hk'
    rw [subst0_exprSubst_upSubst]
    have hle : k' ≤ k := Nat.le_trans (Nat.le_of_lt hk') (Nat.sub_le k j)
    exact h₂ ρ k' (substCons v₂ γ)
      (ctxRel_cons ((valSem τ₂ ρ).down (Nat.le_of_lt hk') hv₂) (ctxRel_down hle hγ))

/-- Semantic compatibility lemma for iso-recursive `fold`: holds for arbitrary recursive
types `μX. τ` (including contravariant occurrences) by downward closure into `▷`. -/
theorem semType_fold {Γ : TyCtx} {e : RExpr} {τ : RTy}
    (h : SemHasType Γ e (tySubst0 (.mu τ) τ)) :
    SemHasType Γ (.fold e) (.mu τ) := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind evalFrame_fold (h ρ k γ hγ) ?_
  intro j _ v hv
  refine exprRel_val (T := valSem (.mu τ) ρ) ?_
  rw [valSem_mu_eq_subst0 τ ρ]
  exact ⟨v, rfl, (valSem (tySubst0 (.mu τ) τ) ρ).isVal hv,
    fun m hm => (valSem (tySubst0 (.mu τ) τ) ρ).down (Nat.le_of_lt hm) hv⟩

/-- Semantic compatibility lemma for iso-recursive `unfold`: the single operational beta step
`unfold (fold v) ↦ v` pays for eliminating the `▷` (later) step decrement. -/
theorem semType_unfold {Γ : TyCtx} {e : RExpr} {τ : RTy}
    (h : SemHasType Γ e (.mu τ)) :
    SemHasType Γ (.unfold e) (tySubst0 (.mu τ) τ) := by
  intro ρ k γ hγ
  simp only [exprSubst]
  refine exprRel_bind evalFrame_unfold (h ρ k γ hγ) ?_
  intro _ _ v hv
  rw [valSem_mu_eq_subst0 τ ρ] at hv
  rcases hv with ⟨v', rfl, hv', hbody⟩
  refine exprRel_anti_step (RStep.unfoldBeta hv') ?_
  intro k' hk'
  exact exprRel_val (hbody k' hk')

/-- **Flagship Theorem 1 — Fundamental Lemma of Step-Indexed Logical Relations:**
Every syntactically well-typed term `Γ ⊢ e : τ` (including terms using negative/contravariant
iso-recursive types) satisfies the step-indexed semantic typing judgment `Γ ⊨ e : τ`. -/
theorem fundamental_lemma {Γ : TyCtx} {e : RExpr} {τ : RTy} (h : HasType Γ e τ) :
    SemHasType Γ e τ := by
  induction h with
  | tVar hget => exact semType_var hget
  | tNatLit Γ n => exact semType_natLit Γ n
  | tBinop _ _ ih₁ ih₂ => exact semType_binop ih₁ ih₂
  | tNatCase _ _ _ ihe ih₀ ih₁ => exact semType_natCase ihe ih₀ ih₁
  | tLam _ ih => exact semType_lam ih
  | tApp _ _ ih₁ ih₂ => exact semType_app ih₁ ih₂
  | tPair _ _ ih₁ ih₂ => exact semType_pair ih₁ ih₂
  | tFst _ ih => exact semType_fst ih
  | tSnd _ ih => exact semType_snd ih
  | tInl _ ih => exact semType_inl ih
  | tInr _ ih => exact semType_inr ih
  | tCaseSum _ _ _ ihe ih₁ ih₂ => exact semType_caseSum ihe ih₁ ih₂
  | tFold _ ih => exact semType_fold ih
  | tUnfold _ ih => exact semType_unfold ih

/-! ## Section 2: Semantic Type Safety and Semantic-Only Escape Hatches -/

/-- **Flagship Theorem 2 — Semantic Type Safety (Zero Stuck States):**
Every semantically well-typed closed program `[] ⊨ e : τ` is unconditionally safe for all
step counts `k`: no finite reduction sequence ever reaches a stuck state. -/
theorem semantic_type_safety {e : RExpr} {τ : RTy} (h : SemHasType [] e τ) : Safe e := by
  intro k e' hrun
  cases hs : stepFn e' with
  | some e'' =>
    exact Or.inr ⟨e'', rstep_of_stepFn hs⟩
  | none =>
    have hirr : Irreducible e' := (irreducible_iff_stepFn_none e').mpr hs
    have hclosed := semHasType_closed h emptyTyEnv k
    exact Or.inl (exprRel_irreducible_isVal hclosed (Nat.le_refl k) hrun hirr)

/-- Corollary: every syntactically well-typed closed program is operationally safe. -/
theorem syntactic_type_safety {e : RExpr} {τ : RTy} (h : HasType [] e τ) : Safe e :=
  semantic_type_safety (fundamental_lemma h)

/-- Semantic value preservation: if a semantically well-typed closed program `[] ⊨ e : τ`
reduces in `k` steps to a value `v`, then `v` belongs to `V⟦τ⟧ ρ` at every step budget `m`. -/
theorem semantic_value_preservation {e v : RExpr} {τ : RTy} {k : Nat}
    (h : SemHasType [] e τ) (hrun : RStepN k e v) (hv : IsVal v) :
    ∀ (ρ : TyEnv) (m : Nat), (valSem τ ρ).pred m v := by
  intro ρ m
  have hclosed := semHasType_closed h ρ (k + m)
  have hpred := hclosed k (Nat.le_add_right k m) v hrun (isVal_irreducible hv)
  have hsub : k + m - k = m := by omega
  rw [hsub] at hpred
  exact hpred

/-- Specialization of semantic value preservation to type `nat`: any value reached from
`[] ⊨ e : nat` is a natural-number literal `.natLit n`. -/
theorem semantic_nat_result {e v : RExpr} {k : Nat}
    (h : SemHasType [] e .nat) (hrun : RStepN k e v) (hv : IsVal v) :
    ∃ n : Nat, v = .natLit n :=
  semantic_value_preservation h hrun hv emptyTyEnv 0

/-- **Semantic-Only Escape Hatch 1 (Dead Ill-Typed Branch):**
`natCase 0 42 (0 0)` contains an unreachable ill-typed application `0 0` in the nonzero
branch. Syntactic typing rejects it at every type, whereas Appel–McAllester semantic typing
accepts it at type `nat` and certifies its safety. -/
def deadBranchExpr : RExpr :=
  .natCase (.natLit 0) (.natLit 42) (.app (.natLit 0) (.natLit 0))

/-- `deadBranchExpr` is semantically well-typed at `.nat`. -/
theorem deadBranchExpr_semHasType : SemHasType [] deadBranchExpr .nat := by
  intro ρ k γ _
  simp only [deadBranchExpr, exprSubst]
  exact exprRel_anti_step (RStep.natCaseZero _ _) (fun _ _ => exprRel_val ⟨42, rfl⟩)

/-- `deadBranchExpr` is operationally safe (never gets stuck). -/
theorem deadBranchExpr_safe : Safe deadBranchExpr :=
  semantic_type_safety deadBranchExpr_semHasType

/-- `deadBranchExpr` is rejected by syntactic `HasType` at every type `τ`. -/
theorem deadBranchExpr_not_hasType : ¬ ∃ τ : RTy, HasType [] deadBranchExpr τ := by
  rintro ⟨τ, h⟩
  cases h with
  | tNatCase _ _ hbranch =>
    cases hbranch with
    | tApp hf _ =>
      cases hf

/-- **Semantic-Only Escape Hatch 2 (Monomorphic Let-Polymorphic Identity):**
`(λid. ⟨id 7, id (λx. x)⟩) (λx. x)` applies the same bound variable `id` to both a natural
number and a function. The monomorphic syntactic type system `HasType` rejects it at every
type, yet semantic typing accepts it at `nat × (nat → nat)` and guarantees safety. -/
def polyIdExpr : RExpr :=
  .app (.lam (.pair (.app (.var 0) (.natLit 7)) (.app (.var 0) (.lam (.var 0))))) (.lam (.var 0))

/-- `polyIdExpr` is semantically well-typed at `nat × (nat → nat)`. -/
theorem polyIdExpr_semHasType : SemHasType [] polyIdExpr (.prod .nat (.arr .nat .nat)) := by
  intro ρ k γ _
  simp only [polyIdExpr, exprSubst]
  refine exprRel_anti_step (RStep.appBeta (IsVal.lam _)) ?_
  intro k₁ _
  change ExprRel (valSem (.prod .nat (.arr .nat .nat)) ρ) k₁
    (.pair (.app (.lam (.var 0)) (.natLit 7)) (.app (.lam (.var 0)) (.lam (.var 0))))
  refine exprRel_anti_step (RStep.pairL (RStep.appBeta (IsVal.natLit 7))) ?_
  intro k₂ _
  change ExprRel (valSem (.prod .nat (.arr .nat .nat)) ρ) k₂
    (.pair (.natLit 7) (.app (.lam (.var 0)) (.lam (.var 0))))
  refine exprRel_anti_step (RStep.pairR (IsVal.natLit 7) (RStep.appBeta (IsVal.lam _))) ?_
  intro k₃ _
  change ExprRel (valSem (.prod .nat (.arr .nat .nat)) ρ) k₃ (.pair (.natLit 7) (.lam (.var 0)))
  refine exprRel_val (T := valSem (.prod .nat (.arr .nat .nat)) ρ) ?_
  refine ⟨.natLit 7, .lam (.var 0), rfl, ⟨7, rfl⟩, ?_⟩
  refine ⟨.var 0, rfl, fun j _ arg harg => ?_⟩
  exact exprRel_val harg

/-- `polyIdExpr` is operationally safe. -/
theorem polyIdExpr_safe : Safe polyIdExpr :=
  semantic_type_safety polyIdExpr_semHasType

/-- `polyIdExpr` is rejected by monomorphic syntactic `HasType` at every type `τ`. -/
theorem polyIdExpr_not_hasType : ¬ ∃ τ : RTy, HasType [] polyIdExpr τ := by
  rintro ⟨τ, h⟩
  cases h with
  | tApp hfun _ =>
    cases hfun with
    | tLam hbody =>
      cases hbody with
      | tPair h₁ h₂ =>
        cases h₁ with
        | tApp hv₁ ha₁ =>
          cases hv₁ with
          | tVar hg₁ =>
            cases ha₁
            cases h₂ with
            | tApp hv₂ ha₂ =>
              cases hv₂ with
              | tVar hg₂ =>
                cases ha₂ with
                | tLam _ =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hg₁ hg₂
                  rw [hg₁] at hg₂
                  cases hg₂

/-- Bundled semantic-vs-syntactic separation: `SemHasType` strictly subsumes `HasType`
while preserving full operational safety (`Safe`). -/
theorem semantic_strictly_stronger_than_syntactic :
    (∀ {Γ e τ}, HasType Γ e τ → SemHasType Γ e τ) ∧
    (∀ {e τ}, SemHasType [] e τ → Safe e) ∧
    (SemHasType [] deadBranchExpr .nat ∧ ¬ ∃ τ, HasType [] deadBranchExpr τ) ∧
    (SemHasType [] polyIdExpr (.prod .nat (.arr .nat .nat)) ∧ ¬ ∃ τ, HasType [] polyIdExpr τ) :=
  ⟨fun h => fundamental_lemma h, fun h => semantic_type_safety h,
    ⟨deadBranchExpr_semHasType, deadBranchExpr_not_hasType⟩,
    ⟨polyIdExpr_semHasType, polyIdExpr_not_hasType⟩⟩

/-! ## Section 3: Negative-Recursion Witnesses (`omega` and `fixComb`) -/

/-- Self-application term `λx. (unfold x) x` typed via the negative recursive type
`negRecTy τ = μX. X → τ`. -/
def selfApp : RExpr :=
  .lam (.app (.unfold (.var 0)) (.var 0))

/-- Diverging closed term `Ω = (λx. (unfold x) x) (fold (λx. (unfold x) x))`. -/
def omega : RExpr :=
  .app selfApp (.fold selfApp)

/-- Intermediate state reached after one step of `omega`. -/
def omegaMid : RExpr :=
  .app (.unfold (.fold selfApp)) (.fold selfApp)

/-- `selfApp` has syntactic type `negRecTy τ → τ` for every type `τ`. -/
theorem hasType_selfApp (τ : RTy) : HasType [] selfApp (.arr (negRecTy τ) τ) := by
  apply HasType.tLam
  have hvar : HasType [negRecTy τ] (.var 0) (negRecTy τ) := HasType.tVar rfl
  have hunf : HasType [negRecTy τ] (.unfold (.var 0)) (.arr (negRecTy τ) τ) := by
    have hu := HasType.tUnfold hvar
    change HasType [negRecTy τ] (.unfold (.var 0))
      (tySubst0 (negRecTy τ) (.arr (.tvar 0) (tyRen Nat.succ τ))) at hu
    rw [tySubst0_negRecTy τ] at hu
    exact hu
  exact HasType.tApp hunf hvar

/-- `omega` is syntactically well-typed at EVERY type `τ` via negative recursion `μX. X → τ`. -/
theorem hasType_omega (τ : RTy) : HasType [] omega τ := by
  have hsa := hasType_selfApp τ
  have hfold : HasType [] (.fold selfApp) (negRecTy τ) := by
    apply HasType.tFold
    change HasType [] selfApp (tySubst0 (negRecTy τ) (.arr (.tvar 0) (tyRen Nat.succ τ)))
    rw [tySubst0_negRecTy τ]
    exact hsa
  exact HasType.tApp hsa hfold

/-- `omega` is semantically safe for all step counts despite diverging forever. -/
theorem omega_safe : Safe omega :=
  syntactic_type_safety (hasType_omega .nat)

/-- First reduction step of `omega`: `omega ↦ omegaMid`. -/
theorem omega_step1 : RStep omega omegaMid := by
  have hval : IsVal (.fold selfApp) := IsVal.fold (IsVal.lam _)
  exact RStep.appBeta hval

/-- Second reduction step of `omega`: `omegaMid ↦ omega`. -/
theorem omega_step2 : RStep omegaMid omega :=
  RStep.appL (RStep.unfoldBeta (IsVal.lam _))

/-- `omega` cycles back to itself in exactly 2 small steps. -/
theorem omega_loop_two_steps : RStepN 2 omega omega :=
  RStepN.step omega_step1 (RStepN.step omega_step2 (RStepN.refl omega))

/-- Exact 2-periodic orbit of `omega`: even steps land at `omega`, odd steps at `omegaMid`. -/
theorem omega_orbit : ∀ k : Nat,
    (k % 2 = 0 → RStepN k omega omega) ∧ (k % 2 = 1 → RStepN k omega omegaMid)
  | 0 => ⟨fun _ => RStepN.refl omega, fun h => (by cases h)⟩
  | 1 => ⟨fun h => (by cases h), fun _ => RStepN.step omega_step1 (RStepN.refl omegaMid)⟩
  | k + 2 =>
    let ⟨heven, hodd⟩ := omega_orbit k
    ⟨fun h => by
      have hk : k % 2 = 0 := by simpa [Nat.add_mod] using h
      have hr := rstepN_trans omega_loop_two_steps (heven hk)
      rw [Nat.add_comm] at hr
      exact hr,
     fun h => by
      have hk : k % 2 = 1 := by simpa [Nat.add_mod] using h
      have hr := rstepN_trans omega_loop_two_steps (hodd hk)
      rw [Nat.add_comm] at hr
      exact hr⟩

/-- `omega` never terminates at a canonical value for any step count `k`. -/
theorem omega_never_terminates : ∀ k v, RStepN k omega v → ¬ IsVal v := by
  intro k v hrun hv
  have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
  cases hmod : k % 2 with
  | zero =>
    have heq := rstepN_det hrun ((omega_orbit k).1 hmod)
    subst heq
    cases hv
  | succ m =>
    cases m with
    | zero =>
      have heq := rstepN_det hrun ((omega_orbit k).2 hmod)
      subst heq
      cases hv
    | succ m' =>
      rw [hmod] at hlt
      exact False.elim (Nat.not_lt_zero m' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

/-- Inner self-application kernel for the CBV fixed-point combinator (Z-combinator):
under `f : (τ₁ → τ₂) → (τ₁ → τ₂)` at index `0`, defines `λx. f (λy. ((unfold x) x) y)`. -/
def fixBody : RExpr :=
  .lam (.app (.var 1) (.lam (.app (.app (.unfold (.var 1)) (.var 1)) (.var 0))))

/-- Call-by-value fixed-point combinator `fixComb : ((τ₁ → τ₂) → (τ₁ → τ₂)) → (τ₁ → τ₂)`
constructed purely via the negative recursive type `negRecTy (τ₁ → τ₂)`. -/
def fixComb : RExpr :=
  .lam (.app fixBody (.fold fixBody))

/-- `fixComb` is syntactically well-typed at `((τ₁ → τ₂) → (τ₁ → τ₂)) → (τ₁ → τ₂)` for all
types `τ₁, τ₂`. -/
theorem hasType_fixComb (τ₁ τ₂ : RTy) :
    HasType [] fixComb (.arr (.arr (.arr τ₁ τ₂) (.arr τ₁ τ₂)) (.arr τ₁ τ₂)) := by
  let F := RTy.arr τ₁ τ₂
  let D := negRecTy F
  apply HasType.tLam
  have hfixBody : HasType [.arr F F] fixBody (.arr D F) := by
    apply HasType.tLam
    have hf : HasType [D, .arr F F] (.var 1) (.arr F F) := HasType.tVar rfl
    apply HasType.tApp hf
    apply HasType.tLam
    have hx : HasType [τ₁, D, .arr F F] (.var 1) D := HasType.tVar rfl
    have hy : HasType [τ₁, D, .arr F F] (.var 0) τ₁ := HasType.tVar rfl
    have hunf : HasType [τ₁, D, .arr F F] (.unfold (.var 1)) (.arr D F) := by
      have hu := HasType.tUnfold hx
      change HasType [τ₁, D, .arr F F] (.unfold (.var 1))
        (tySubst0 D (.arr (.tvar 0) (tyRen Nat.succ F))) at hu
      rw [tySubst0_negRecTy F] at hu
      exact hu
    exact HasType.tApp (HasType.tApp hunf hx) hy
  have hfold : HasType [.arr F F] (.fold fixBody) D := by
    apply HasType.tFold
    change HasType [.arr F F] fixBody (tySubst0 D (.arr (.tvar 0) (tyRen Nat.succ F)))
    rw [tySubst0_negRecTy F]
    exact hfixBody
  exact HasType.tApp hfixBody hfold

/-- `fixComb` is semantically well-typed and operationally safe. -/
theorem fixComb_safe (τ₁ τ₂ : RTy) : Safe fixComb :=
  syntactic_type_safety (hasType_fixComb τ₁ τ₂)

/-! ## Section 4: Non-Contractive Sharpness Theorems -/

/-- **Sharpness Theorem 1 (Unguarded `μX. X`):**
Dropping the `▷` step decrement leaves the identity operator `id : SemTy → SemTy`, which is
NOT contractive and has distinct fixed points `botSemTy ≠ topSemTy`. -/
theorem unguarded_id_not_contractive : ¬ Contractive (fun T : SemTy => T) := by
  intro hC
  have happrox : SemTyApprox 1 botSemTy topSemTy := hC 0 botSemTy topSemTy (semTyApprox_zero _ _)
  have hiff := happrox 0 (Nat.lt_succ_self 0) (.natLit 0)
  exact hiff.mpr (IsVal.natLit 0)

/-- `botSemTy` and `topSemTy` are two distinct fixed points of the unguarded identity operator. -/
theorem unguarded_mu_x_x_nonunique :
    (id botSemTy = botSemTy) ∧ (id topSemTy = topSemTy) ∧ botSemTy ≠ topSemTy := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have hmem : botSemTy.pred 0 (.natLit 0) ↔ topSemTy.pred 0 (.natLit 0) := by
    rw [h]
  exact hmem.mpr (IsVal.natLit 0)

/-- **Sharpness Theorem 2 (Guarded `▷ X` Restores Unique Fixed Point):**
With the `▷` (`k - 1`) step decrement, `laterSemTy` IS contractive and its unique fixed point
is `topSemTy`. -/
theorem later_fix_unique_eq_top :
    fixSemTy laterSemTy laterSemTy_contractive = topSemTy := by
  symm
  apply fixSemTy_unique laterSemTy laterSemTy_contractive
  apply SemTy.ext
  intro k v
  simp only [laterSemTy, topSemTy]
  exact ⟨fun h => h.1, fun hv => ⟨hv, fun _ _ => hv⟩⟩

/-- **Sharpness Theorem 3 (Unguarded Contravariant Arrow `X → Nat` Fails Contractiveness):**
Without `laterSemTy` (the `k - 1` decrement), the contravariant operator `T ↦ arrSemTy T natSemTy`
is NOT contractive: `botSemTy` and `topSemTy` agree below `0`, yet their images already disagree
at step `0` on the identity lambda `λx. x`. -/
theorem unguarded_arr_not_contractive : ¬ Contractive (fun T => arrSemTy T natSemTy) := by
  intro hC
  have happrox := hC 0 botSemTy topSemTy (semTyApprox_zero _ _)
  have hiff := happrox 0 (Nat.lt_succ_self 0) (.lam (.var 0))
  have hinBot : (arrSemTy botSemTy natSemTy).pred 0 (.lam (.var 0)) :=
    ⟨.var 0, rfl, fun _ _ _ hbot => False.elim hbot⟩
  have hinTop := hiff.mp hinBot
  rcases hinTop with ⟨body, hlam, hfn⟩
  cases hlam
  have hrel : ExprRel natSemTy 0 (subst0 (.lam (.var 0)) (.var 0)) :=
    hfn 0 (Nat.le_refl 0) (.lam (.var 0)) (IsVal.lam (.var 0))
  have hnat := hrel 0 (Nat.le_refl 0) (.lam (.var 0))
    (RStepN.refl _) (isVal_irreducible (IsVal.lam _))
  rcases hnat with ⟨n, heq⟩
  cases heq

/-- **Sharpness Theorem 4 (Cantor Diagonal Obstruction to Set-Theoretic `X ≅ X → Bool`):**
No type `α` admits a surjection `α → (α → Bool)`, proving why naive set-theoretic semantics
cannot interpret contravariant recursive types such as `μX. X → Bool`. -/
theorem cantor_no_surjection_bool {α : Type _} :
    ¬ ∃ f : α → (α → Bool), ∀ g : α → Bool, ∃ x : α, f x = g := by
  rintro ⟨f, hsurj⟩
  rcases hsurj (fun x => !(f x x)) with ⟨d, hd⟩
  have hdd : f d d = !(f d d) := congrFun hd d
  cases hb : f d d <;> rw [hb] at hdd <;> cases hdd

/-- **Sharpness Theorem 5 (Unguarded vs Guarded Contravariant Negation on `SemTy`):**
Without the `k - 1` step decrement, `heytingNegSemTy` admits NO fixed point at all
(`T = heytingNegSemTy T` is refutable at `k = 0`). Wrapping it with `laterSemTy` makes it
strictly contractive and produces a unique Banach fixed point! -/
theorem heytingNeg_no_fixpoint : ¬ ∃ T : SemTy, heytingNegSemTy T = T := by
  rintro ⟨T, hfix⟩
  have h0 : (heytingNegSemTy T).pred 0 (.natLit 0) ↔ T.pred 0 (.natLit 0) := by
    rw [hfix]
  have hnot : ¬ T.pred 0 (.natLit 0) := by
    intro ht
    have hneg := h0.mpr ht
    exact hneg.2 0 (Nat.le_refl 0) ht
  have hin : (heytingNegSemTy T).pred 0 (.natLit 0) := by
    refine ⟨IsVal.natLit 0, fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    exact hnot
  exact hnot (h0.mp hin)

/-- Guarded Heyting negation `▷ ∘ heytingNegSemTy` IS strictly contractive. -/
theorem guardedNeg_contractive : Contractive (fun T => laterSemTy (heytingNegSemTy T)) :=
  contractive_comp_nonExpansive laterSemTy_contractive heytingNegSemTy_nonExpansive

/-- The unique Banach fixed point of `▷ ∘ heytingNegSemTy` exists, satisfies the exact
fixed-point equation, accepts every value at step `0`, and rejects every value at step `k + 1`. -/
theorem guardedNeg_unique_fixpoint :
    let Tfix := fixSemTy (fun T => laterSemTy (heytingNegSemTy T)) guardedNeg_contractive
    laterSemTy (heytingNegSemTy Tfix) = Tfix ∧
    (∀ v, Tfix.pred 0 v ↔ IsVal v) ∧
    (∀ k v, ¬ Tfix.pred (k + 1) v) := by
  intro Tfix
  have hfix : laterSemTy (heytingNegSemTy Tfix) = Tfix :=
    fixSemTy_eq (fun T => laterSemTy (heytingNegSemTy T)) guardedNeg_contractive
  have h0 : ∀ v, Tfix.pred 0 v ↔ IsVal v := by
    intro v
    rw [← hfix, laterSemTy_zero_iff]
  refine ⟨hfix, h0, ?_⟩
  intro k v hsucc
  rw [← hfix, laterSemTy_succ_iff] at hsucc
  exact hsucc.2 0 (Nat.zero_le k) ((h0 v).mpr hsucc.1)

/-! ## Section 5: Executable `rfl`/`decide` Traces (Fold/Unfold, Factorial, and Recursive Lists) -/

/-- Direct `unfold (fold 99)` witness expression. -/
def foldUnfoldDemo : RExpr :=
  .unfold (.fold (.natLit 99))

/-- `unfold (fold 99)` reduces to `99` in exactly `1` step by `rfl`. -/
theorem foldUnfoldDemo_stepExact : stepExact 1 foldUnfoldDemo = some (.natLit 99) := rfl

/-- Lifted relational 1-step reduction for `foldUnfoldDemo`. -/
theorem foldUnfoldDemo_rstepN : RStepN 1 foldUnfoldDemo (.natLit 99) :=
  (stepExact_some_iff_rstepN 1 foldUnfoldDemo (.natLit 99)).mp foldUnfoldDemo_stepExact

/-- Factorial functional `λrec. λn. natCase n 1 (n * rec pred(n))` for `fixComb`. -/
def factStep : RExpr :=
  .lam (.lam (.natCase (.var 0) (.natLit 1)
    (.binop .mul (.var 1) (.app (.var 2) (.var 0)))))

/-- Recursive factorial function `factTerm = fixComb factStep : nat → nat`. -/
def factTerm : RExpr :=
  .app fixComb factStep

/-- `factTerm` is syntactically well-typed at `nat → nat`. -/
theorem hasType_factTerm : HasType [] factTerm (.arr .nat .nat) := by
  apply HasType.tApp (hasType_fixComb .nat .nat)
  apply HasType.tLam
  apply HasType.tLam
  apply HasType.tNatCase (HasType.tVar rfl) (HasType.tNatLit _ 1)
  exact HasType.tBinop (HasType.tVar rfl) (HasType.tApp (HasType.tVar rfl) (HasType.tVar rfl))

/-- Executable `rfl` trace: `factTerm 0` evaluates to `1` within `30` steps. -/
theorem fact_trace_0 : stepN 30 (.app factTerm (.natLit 0)) = .natLit 1 := rfl

/-- Executable `rfl` trace: `factTerm 3` evaluates to `6` within `100` steps. -/
theorem fact_trace_3 : stepN 100 (.app factTerm (.natLit 3)) = .natLit 6 := rfl

/-- Executable `rfl` trace: `factTerm 4` evaluates to `24` within `150` steps. -/
theorem fact_trace_4 : stepN 150 (.app factTerm (.natLit 4)) = .natLit 24 := rfl

/-- Lifted `RStepN` evaluation certificate for `factTerm 4 ↦* 24`. -/
theorem fact_eval_4 : ∃ k ≤ 150, RStepN k (.app factTerm (.natLit 4)) (.natLit 24) := by
  rcases rstepN_of_stepN_val fact_trace_4 rfl with ⟨k, hk, hrun, _⟩
  exact ⟨k, hk, hrun⟩

/-- Iso-recursive natural-number list type `μX. nat + (nat × X)` (using `inl 0` as nil and
`inr ⟨h, t⟩` as cons). -/
def natListTy : RTy :=
  .mu (.sum .nat (.prod .nat (.tvar 0)))

/-- Unfolding `natListTy` yields `nat + (nat × natListTy)`. -/
theorem tySubst0_natListTy :
    tySubst0 natListTy (.sum .nat (.prod .nat (.tvar 0))) =
      .sum .nat (.prod .nat natListTy) := rfl

/-- Empty iso-recursive list `fold (inl 0)`. -/
def nilList : RExpr :=
  .fold (.inl (.natLit 0))

/-- Cons constructor `fold (inr ⟨h, t⟩)` for iso-recursive lists. -/
def consList (h t : RExpr) : RExpr :=
  .fold (.inr (.pair h t))

/-- Encode a Lean `List Nat` as a closed canonical value of type `natListTy`. -/
def encodeNatList : List Nat → RExpr
  | [] => nilList
  | n :: ns => consList (.natLit n) (encodeNatList ns)

/-- Every encoded `List Nat` is a canonical CBV value. -/
theorem isVal_encodeNatList : ∀ ns : List Nat, IsVal (encodeNatList ns)
  | [] => IsVal.fold (IsVal.inl (IsVal.natLit 0))
  | n :: ns => IsVal.fold (IsVal.inr (IsVal.pair (IsVal.natLit n) (isVal_encodeNatList ns)))

/-- Every encoded `List Nat` has syntactic type `natListTy`. -/
theorem hasType_encodeNatList : ∀ ns : List Nat, HasType [] (encodeNatList ns) natListTy
  | [] => HasType.tFold (HasType.tInl (HasType.tNatLit [] 0))
  | n :: ns =>
    HasType.tFold (HasType.tInr (HasType.tPair (HasType.tNatLit [] n) (hasType_encodeNatList ns)))

/-- Recursive list-summation functional for `fixComb`. -/
def listSumStep : RExpr :=
  .lam (.lam (.caseSum (.unfold (.var 0)) (.natLit 0)
    (.binop .add (.fst (.var 0)) (.app (.var 2) (.snd (.var 0))))))

/-- Recursive list summation `listSumTerm = fixComb listSumStep : natListTy → nat`. -/
def listSumTerm : RExpr :=
  .app fixComb listSumStep

/-- `listSumTerm` is syntactically well-typed at `natListTy → nat`. -/
theorem hasType_listSumTerm : HasType [] listSumTerm (.arr natListTy .nat) := by
  apply HasType.tApp (hasType_fixComb natListTy .nat)
  apply HasType.tLam
  apply HasType.tLam
  have hunf : HasType [natListTy, .arr natListTy .nat] (.unfold (.var 0))
      (.sum .nat (.prod .nat natListTy)) := by
    have hvar : HasType [natListTy, .arr natListTy .nat] (.var 0) natListTy := HasType.tVar rfl
    have hu := HasType.tUnfold hvar
    exact hu
  apply HasType.tCaseSum hunf (HasType.tNatLit _ 0)
  exact HasType.tBinop
    (HasType.tFst (HasType.tVar rfl))
    (HasType.tApp (HasType.tVar rfl) (HasType.tSnd (HasType.tVar rfl)))

/-- Executable `rfl` trace: `listSumTerm []` evaluates to `0` within `40` steps. -/
theorem listSum_trace_empty :
    stepN 40 (.app listSumTerm (encodeNatList [])) = .natLit 0 := rfl

/-- Executable `rfl` trace: `listSumTerm [1, 2, 3]` evaluates to `6` within `150` steps. -/
theorem listSum_trace_123 :
    stepN 150 (.app listSumTerm (encodeNatList [1, 2, 3])) = .natLit 6 := rfl

/-- Lifted `RStepN` evaluation certificate for `listSumTerm [1, 2, 3] ↦* 6`. -/
theorem listSum_eval_123 :
    ∃ k ≤ 150, RStepN k (.app listSumTerm (encodeNatList [1, 2, 3])) (.natLit 6) := by
  rcases rstepN_of_stepN_val listSum_trace_123 rfl with ⟨k, hk, hrun, _⟩
  exact ⟨k, hk, hrun⟩

/-- Executable `decide` check confirming `omega` is neither a value nor stuck at `0` steps. -/
theorem omega_not_stuck_decide : isStuckB omega = false := by
  decide

end PNP.AM01FundamentalLemmaSoundnessTheorem
