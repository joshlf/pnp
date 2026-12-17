/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannMoser24ConfluenceUpperTheorem
import PNP.CR36ChurchRosserAndNormalFormTheorem

/-!
# Beckmann–Moser (2024): Lower Bounds for Confluence, Church–Rosser, and Untyped `λ`-Calculus

This module formalizes the lower-bound theorems of Arnold Beckmann and Georg Moser,
*"On Complexity of Confluence and Church-Rosser Proofs"*, *MFCS 2024*, LIPIcs Vol. 306, Art. 21,
pp. 21:1–21:16 (`doi:10.4230/LIPIcs.MFCS.2024.21`), Sections 3, 5, 6, and 7:

- **Lemma 8:** Pure-`Nat` linear and polynomial asymptotic transfer lemmas.
- **Proposition 9 (`R₁`):** Linear join-length lower bound `‖Pₙ‖ ≤ 13 · L_join` for all `n ≥ 1`.
- **Proposition 10 (Fixed 2-Rule Orthogonal `R₂*`):** Linear join-size lower bound
  `|Uₙ| · |Vₙ| ≤ 3 · |d|` for every common reduct `d` and all `n ≥ 0`.
- **Theorem 19 & Corollary 20 (Fixed 2-Rule Orthogonal `R₃*`):** Exponential Church–Rosser lower
  bound (`2 · ‖Dₖ‖ + 2 = 5k² + 3k ≤ 8k²`, unique normal form `|Uᵏ| = 2^(k+1) - 1`).
- **Repaired Proposition 21 (Indexed `4k`-Rule Family `R^{(k)}`) & Fixed-`R₃*` Falsification:**
  For the indexed orthogonal family `R^{(k)}`, `∏ |aᵢ| = 4 · 72^(k-1) ≤ |b|⁷` (`|b| = 2^(k+1)`),
  while for fixed `R₃*` every polynomial bound `|Uᵏ|ᵐ` is violated by `∏ |aᵢ|` at `k = 4ᵐ`.
- **Proposition 23 (Untyped `λ`-Calculus over `CR36`):** Anchored on
  `CR36ChurchRosserAndNormalFormTheorem` (`ml=0, R=0`), proving that every common `β`-reduct `d`
  of `Uᵏ` and `Vᵏ` equals `Wᵏ` with `termSize (Wᵏ) + 7 = 8 · 2ᵏ`, `‖Dₖ‖ = 22k² + 12k + 1`, and
  `|Uᵏ| · |Vᵏ| = 99k² + 20k + 1`.
-/

namespace PNP.BeckmannMoser24CRAndLambdaLBTheorem

/-! ## Section 1: Pure-`Nat` Lemma 8 & Generic Orthogonal/Invariant Helpers -/

/-- **Lemma 8(1) (Beckmann–Moser 2024, Pure-`Nat` Form):** Linear asymptotic transfer: if
`e₁ n ≤ c₁ * e n` and `e n ≤ c₂ * e₂ n`, then `e₁ n ≤ (c₁ * c₂) * e₂ n`. -/
theorem lemma8_linear_transfer {e e₁ e₂ : Nat → Nat} {c₁ c₂ : Nat}
    (h1 : ∀ n, e₁ n ≤ c₁ * e n) (h2 : ∀ n, e n ≤ c₂ * e₂ n) :
    ∀ n, e₁ n ≤ (c₁ * c₂) * e₂ n := fun n => by
  rw [Nat.mul_assoc]; exact Nat.le_trans (h1 n) (Nat.mul_le_mul_left c₁ (h2 n))

/-- **Lemma 8(2) (Beckmann–Moser 2024, Pure-`Nat` Form):** Polynomial asymptotic transfer: if
`e₁ n ≤ (e n) ^ c₁` and `e n ≤ (e₂ n) ^ c₂`, then `e₁ n ≤ (e₂ n) ^ (c₁ * c₂)`. -/
theorem lemma8_poly_transfer {e e₁ e₂ : Nat → Nat} {c₁ c₂ : Nat}
    (h1 : ∀ n, e₁ n ≤ (e n) ^ c₁) (h2 : ∀ n, e n ≤ (e₂ n) ^ c₂) :
    ∀ n, e₁ n ≤ (e₂ n) ^ (c₁ * c₂) := fun n => by
  rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.le_trans (h1 n) (Nat.pow_le_pow_left (h2 n) c₁)

section TRSLowerBounds

open PNP.Huet80AbstractRewritingCore
open PNP.Huet80TermUnificationCriticalPairCore
open PNP.Huet80KnuthBendixConfluenceTheorem
open PNP.BeckmannMoser24DisjointParAndGACore
open PNP.BeckmannMoser24ConfluenceUpperTheorem

private def mkDupRule {F : Type} (f g : F) : Rule F Nat where
  lhs := .app f [.var 0]; rhs := .app g [.var 0, .var 0]; lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv ⊢; exact hv
private def IsShallowRule {F : Type} (ρ : Rule F Nat) : Prop :=
  ∃ f, ρ.lhs = .app f [] ∨ ρ.lhs = .app f [.var 0]
private def ruleHead {F : Type} (ρ : Rule F Nat) : Option F :=
  match ρ.lhs with | .app f _ => some f | .var _ => none
private theorem isOrthogonal_of_shallow_distinct {F : Type} {R : TRS F Nat}
    (hsh : ∀ ρ ∈ R, IsShallowRule ρ)
    (hhead : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ruleHead ρ₁ = ruleHead ρ₂ → ρ₁ = ρ₂) : IsOrthogonal R := by
  refine ⟨fun ρ hρ => ?_, fun ρ₁ hρ₁ ρ₂ hρ₂ p hp u hu hcond ⟨σ₁, σ₂, heq⟩ => ?_⟩
  · rcases hsh ρ hρ with ⟨f, h | h⟩ <;> rw [h] <;> simp [Term.IsLinear, Term.varList, Term.varListList]
  · have hstep : ∀ {f₁ : F} {args₁ : List (Term F Nat)},
        ρ₁.lhs = .app f₁ args₁ → p = [] → False := fun {f₁ args₁} hl₁ hp0 => by
      subst hp0; simp only [Term.atPos, Option.some.injEq] at hu; subst hu
      have hne : ρ₁ ≠ ρ₂ := hcond.elim id (fun h => False.elim (h rfl))
      rcases hsh ρ₂ hρ₂ with ⟨f₂, hl₂ | hl₂⟩ <;>
        (rw [hl₁, hl₂] at heq; simp only [applySubst_app, List.map, Term.app.injEq] at heq;
         exact hne (hhead ρ₁ hρ₁ ρ₂ hρ₂ (by simp [ruleHead, hl₁, hl₂, heq.1])))
    rcases hsh ρ₁ hρ₁ with ⟨f₁, hl₁ | hl₁⟩ <;> exact hstep hl₁ (by
      rw [hl₁] at hp; simpa [Term.nonVarPositions, Term.nonVarPositionsList, Term.nonVarPositions] using hp)

/-- Predicate asserting that no function symbol satisfying `bad` occurs anywhere in `t`. -/
def NoSymbol {F V : Type} (bad : F → Prop) : Term F V → Prop
  | .var _ => True
  | .app f args => ¬ bad f ∧ ∀ u ∈ args, NoSymbol bad u
termination_by t => t.size
decreasing_by exact Term.size_lt_app_of_mem (by assumption)

private theorem noSymbol_var {F : Type} {bad : F → Prop} (v : Nat) : NoSymbol bad (.var v) := by
  rw [NoSymbol]; trivial
private theorem noSymbol_app0 {F : Type} {bad : F → Prop} {f : F} (h : ¬ bad f) :
    NoSymbol bad (.app f ([] : List (Term F Nat))) := by rw [NoSymbol]; exact ⟨h, fun _ hw => by cases hw⟩
private theorem noSymbol_app1 {F : Type} {bad : F → Prop} {f : F} {u : Term F Nat}
    (hf : ¬ bad f) (hu : NoSymbol bad u) : NoSymbol bad (.app f [u]) := by
  rw [NoSymbol]; exact ⟨hf, fun w hw => by simp at hw; exact hw ▸ hu⟩
private theorem noSymbol_app2 {F : Type} {bad : F → Prop} {f : F} {u v : Term F Nat}
    (hf : ¬ bad f) (hu : NoSymbol bad u) (hv : NoSymbol bad v) : NoSymbol bad (.app f [u, v]) := by
  rw [NoSymbol]; exact ⟨hf, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hu; exact hv⟩
private theorem noSymbol_of_atPos {F V : Type} {bad : F → Prop} :
    ∀ {t u : Term F V} {p : Pos}, NoSymbol bad t → t.atPos p = some u → NoSymbol bad u
  | _, _, [], ht, hat => by simp only [Term.atPos, Option.some.injEq] at hat; exact hat ▸ ht
  | .var _, _, _ :: _, _, hat => by simp [Term.atPos] at hat
  | .app _ args, _, i :: q, ht, hat => by
    rw [NoSymbol] at ht; simp only [Term.atPos] at hat
    cases hget : args[i]? with
    | none => simp [hget] at hat
    | some a => rw [hget] at hat; exact noSymbol_of_atPos (ht.2 a (List.mem_of_getElem? hget)) hat
private theorem noSymbol_applySubst {F V : Type} [DecidableEq V] {bad : F → Prop}
    {σ : Subst F V} {t : Term F V} (ht : NoSymbol bad t) (hσ : ∀ v ∈ t.vars, NoSymbol bad (σ v)) :
    NoSymbol bad (applySubst σ t) := by
  induction t using Term.ind with
  | hvar v => exact hσ v (by simp [Term.vars_var])
  | happ sym args ih =>
    rw [NoSymbol] at ht; rw [applySubst_app, NoSymbol]
    exact ⟨ht.1, fun w hw => by
      rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
      exact ih a ha (ht.2 a ha) (fun v hv => hσ v (Term.mem_vars_app_iff.mpr ⟨a, ha, hv⟩))⟩
private theorem noSymbol_of_applySubst_lhs {F V : Type} {bad : F → Prop} {σ : Subst F V} :
    ∀ (l : Term F V), NoSymbol bad (applySubst σ l) → NoSymbol bad l := fun l => by
  induction l using Term.ind with
  | hvar _ => intro _; rw [NoSymbol]; trivial
  | happ sym args ih =>
    intro h; rw [applySubst_app, NoSymbol] at h; rw [NoSymbol]
    exact ⟨h.1, fun a ha => ih a ha (h.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩))⟩
private theorem noSymbol_of_applySubst_var {F V : Type} [DecidableEq V] {bad : F → Prop}
    {σ : Subst F V} {t : Term F V} (h : NoSymbol bad (applySubst σ t)) {v : V} (hv : v ∈ t.vars) :
    NoSymbol bad (σ v) := by
  rcases exists_atPos_var_of_mem_vars hv with ⟨p, hp⟩
  exact noSymbol_of_atPos h (by rw [Term.atPos_applySubst_of_atPos hp, applySubst_var])
private theorem noSymbol_replaceAt {F V : Type} {bad : F → Prop} :
    ∀ {t r : Term F V} {p : Pos}, NoSymbol bad t → NoSymbol bad r → NoSymbol bad (t.replaceAt p r)
  | _, _, [], _, hr => by simpa using hr
  | .var _, _, _ :: _, ht, _ => ht
  | .app sym args, r, i :: q, ht, hr => by
    rw [NoSymbol] at ht; simp only [Term.replaceAt_app_cons]; rw [NoSymbol]
    refine ⟨ht.1, fun w hw => ?_⟩
    have hlist : ∀ (l : List (Term F V)) (k : Nat), (∀ a ∈ l, NoSymbol bad a) →
        ∀ w ∈ Term.replaceAtList l k q r, NoSymbol bad w := fun l => by
      induction l with
      | nil => intro _ _ w hw; simp [Term.replaceAtList] at hw
      | cons a as ih =>
        intro k hall w hw; cases k with
        | zero =>
          simp only [Term.replaceAtList, List.mem_cons] at hw
          exact hw.elim (fun h => h ▸ noSymbol_replaceAt (hall a (by simp)) hr) (fun h => hall w (by simp [h]))
        | succ k' =>
          simp only [Term.replaceAtList, List.mem_cons] at hw
          exact hw.elim (fun h => hall w (by simp [h])) (ih k' (fun x hx => hall x (by simp [hx])) w)
    exact hlist args i ht.2 w hw
private theorem noSymbol_or {F V : Type} {p₁ p₂ : F → Prop} :
    ∀ {t : Term F V}, NoSymbol p₁ t → NoSymbol p₂ t → NoSymbol (fun s => p₁ s ∨ p₂ s) t := fun {t} => by
  induction t using Term.ind with
  | hvar _ => intro _ _; rw [NoSymbol]; trivial
  | happ sym args ih =>
    intro h1 h2; rw [NoSymbol] at h1 h2; rw [NoSymbol]
    exact ⟨fun h => h.elim h1.1 h2.1, fun u hu => ih u hu (h1.2 u hu) (h2.2 u hu)⟩
/-- `NoSymbol bad` is preserved by `RedStar (TRSStep R)` whenever no `bad`-free rule LHS
introduces a `bad` symbol on its RHS. -/
theorem noSymbol_preserved_star {F V : Type} [DecidableEq V] {R : TRS F V} {bad : F → Prop}
    (hrules : ∀ ρ ∈ R, NoSymbol bad ρ.lhs → NoSymbol bad ρ.rhs) {s t : Term F V}
    (h : RedStar (TRSStep R) s t) (hs : NoSymbol bad s) : NoSymbol bad t := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih =>
    cases hstep with | mk ρ hρ _ _ _ hat =>
      have hsub := noSymbol_of_atPos ih hat
      exact noSymbol_replaceAt ih (noSymbol_applySubst (hrules ρ hρ (noSymbol_of_applySubst_lhs ρ.lhs hsub))
        (fun v hv => noSymbol_of_applySubst_var hsub (ρ.vars_subset hv)))
/-- If every rule LHS in `R` contains a `bad` symbol, then every `bad`-free term is a normal form. -/
theorem isNormalForm_of_noSymbol {F V : Type} [DecidableEq V] {R : TRS F V} {bad : F → Prop}
    (hrules : ∀ ρ ∈ R, ¬ NoSymbol bad ρ.lhs) {t : Term F V} (ht : NoSymbol bad t) :
    IsNormalForm (TRSStep R) t := fun _ hstep => by
  cases hstep with | mk ρ hρ _ _ _ hat =>
    exact hrules ρ hρ (noSymbol_of_applySubst_lhs ρ.lhs (noSymbol_of_atPos ht hat))
private theorem pow2_ge_id : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by omega
  | k + 1 => by have := pow2_ge_id k; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); simp [Nat.pow_succ]; omega
private def castStartEq {F : Type} {R : TRS F Nat} {s₁ s₂ t : Term F Nat}
    (h : s₁ = s₂) (d : EqDeriv R s₁ t) : EqDeriv R s₂ t := h ▸ d
private theorem castStartEq_size {F : Type} {R : TRS F Nat} {s₁ s₂ t : Term F Nat}
    (h : s₁ = s₂) (d : EqDeriv R s₁ t) : (castStartEq h d).size = d.size := by subst h; rfl
private theorem castStartEq_prodSize {F : Type} {R : TRS F Nat} {s₁ s₂ t : Term F Nat}
    (h : s₁ = s₂) (d : EqDeriv R s₁ t) : (castStartEq h d).prodSize = d.prodSize := by subst h; rfl
private theorem redStar_app1 {F : Type} {R : TRS F Nat} (f : F) {u v : Term F Nat}
    (h : RedStar (TRSStep R) u v) : RedStar (TRSStep R) (.app f [u]) (.app f [v]) :=
  redStar_trsStep_app_args f _ _ rfl (fun j hj _ => by
    match j with | 0 => exact h | _ + 1 => exact False.elim (by simp at hj))
private theorem redStar_app2 {F : Type} {R : TRS F Nat} (f : F) {u v : Term F Nat}
    (h : RedStar (TRSStep R) u v) : RedStar (TRSStep R) (.app f [u, u]) (.app f [v, v]) :=
  redStar_trsStep_app_args f _ _ rfl (fun j hj _ => by
    match j with | 0 => exact h | 1 => exact h | _ + 2 => exact False.elim (by simp at hj; omega))

/-- Iterated unary constructor `fⁿ(t)`. -/
def iterUnary {F : Type} (f : F) : Nat → Term F Nat → Term F Nat
  | 0, t => t | n + 1, t => .app f [iterUnary f n t]
/-- Full binary tree of depth `n` with internal symbol `g` and leaf term `t`. -/
def iterBin {F : Type} (g : F) : Nat → Term F Nat → Term F Nat
  | 0, t => t | n + 1, t => .app g [iterBin g n t, iterBin g n t]

private theorem iterUnary_zero {F : Type} (f : F) (t : Term F Nat) : t = iterUnary f 0 t := rfl
private theorem iterUnary_succ {F : Type} (f : F) (k : Nat) (t : Term F Nat) :
    .app f [iterUnary f k t] = iterUnary f (k + 1) t := rfl
private theorem iterBin_zero {F : Type} (g : F) (t : Term F Nat) : t = iterBin g 0 t := rfl
private theorem iterBin_succ {F : Type} (g : F) (k : Nat) (t : Term F Nat) :
    .app g [iterBin g k t, iterBin g k t] = iterBin g (k + 1) t := rfl
private theorem iterUnary_succ_inner {F : Type} (f : F) :
    ∀ (n : Nat) (t : Term F Nat), iterUnary f (n + 1) t = iterUnary f n (.app f [t])
  | 0, _ => rfl | k + 1, t => congrArg (fun x => Term.app f [x]) (iterUnary_succ_inner f k t)
private theorem iterUnary_size {F : Type} (f : F) (n : Nat) (t : Term F Nat) :
    (iterUnary f n t).size = n + t.size := by
  induction n with | zero => simp [iterUnary] | succ k ih => simp [iterUnary, Term.size, Term.sizeList, ih]; omega
private theorem iterBin_size {F : Type} (g : F) (n : Nat) (t : Term F Nat) :
    (iterBin g n t).size + 1 = 2 ^ n * (t.size + 1) := by
  induction n with
  | zero => simp [iterBin]
  | succ k ih =>
    simp only [iterBin, Term.size, Term.sizeList]
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← ih]; omega
private theorem noSymbol_iterUnary {F : Type} {bad : F → Prop} {f : F} (hf : ¬ bad f)
    (n : Nat) {t : Term F Nat} (ht : NoSymbol bad t) : NoSymbol bad (iterUnary f n t) := by
  induction n with | zero => exact ht | succ _ ih => exact noSymbol_app1 hf ih
private theorem noSymbol_iterBin {F : Type} {bad : F → Prop} {g : F} (hg : ¬ bad g)
    (n : Nat) {t : Term F Nat} (ht : NoSymbol bad t) : NoSymbol bad (iterBin g n t) := by
  induction n with | zero => exact ht | succ _ ih => exact noSymbol_app2 hg ih ih
private def mapAppUnary {F : Type} {R : TRS F Nat} (f : F) :
    {s t : Term F Nat} → SeqDeriv R s t → SeqDeriv R (.app f [s]) (.app f [t])
  | _, _, .refl _ => .refl _
  | s, _, .cons (u := u) h rest =>
    .cons (by simpa [Term.replaceAt_app_cons, Term.replaceAtList, Term.replaceAt] using
      trsStep_context (p := [0]) (s := .app f [s]) rfl h) (mapAppUnary f rest)
private theorem mapAppUnary_steps_size {F : Type} {R : TRS F Nat} (f : F) :
    ∀ {s t : Term F Nat} (d : SeqDeriv R s t),
      (mapAppUnary f d).steps = d.steps ∧ (mapAppUnary f d).size = d.size + d.steps + 1
  | _, _, .refl _ => by simp [mapAppUnary, SeqDeriv.steps, SeqDeriv.size, Term.size, Term.sizeList]; omega
  | _, _, .cons _ rest => by
    rcases mapAppUnary_steps_size f rest with ⟨hs, hsz⟩
    exact ⟨by simp [mapAppUnary, SeqDeriv.steps, hs],
      by simp only [mapAppUnary, SeqDeriv.size, SeqDeriv.steps, Term.size, Term.sizeList, hsz]; omega⟩
private theorem seqDeriv_append_size {F : Type} {R : TRS F Nat} :
    ∀ {a b c : Term F Nat} (d₁ : SeqDeriv R a b) (d₂ : SeqDeriv R b c),
      (d₁.append d₂).size = d₁.size + d₂.tailSize
  | _, _, _, .refl _, d₂ => d₂.size_eq_start_add_tailSize
  | _, _, _, .cons _ rest, d₂ => by
    simp only [SeqDeriv.append, SeqDeriv.size, seqDeriv_append_size rest d₂, Nat.add_assoc]
private theorem seqDeriv_size_cast {F : Type} {R : TRS F Nat} {s₁ s₂ t₁ t₂ : Term F Nat}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (d : SeqDeriv R s₁ t₁) : (d.cast hs ht).size = d.size := by
  subst hs; subst ht; rfl

/-- Innermost-first sequential derivation `iterUnary f n t →* iterBin g n t` via `f(x) → g(x, x)`. -/
def derivDup {F : Type} {R : TRS F Nat} {f g : F}
    (hrule : ∀ u : Term F Nat, TRSStep R (.app f [u]) (.app g [u, u])) :
    (n : Nat) → (t : Term F Nat) → SeqDeriv R (iterUnary f n t) (iterBin g n t)
  | 0, t => SeqDeriv.cast (iterUnary_zero f t) (iterBin_zero g t) (.refl t)
  | k + 1, t => SeqDeriv.cast (iterUnary_succ f k t) (iterBin_succ g k t)
      ((mapAppUnary f (derivDup hrule k t)).append (.cons (hrule (iterBin g k t)) (.refl _)))
private theorem derivDup_steps_size {F : Type} {R : TRS F Nat} {f g : F}
    (hrule : ∀ u : Term F Nat, TRSStep R (.app f [u]) (.app g [u, u])) :
    ∀ (n : Nat) (t : Term F Nat),
      (derivDup hrule n t).steps = n ∧ (derivDup hrule n t).size ≤ 2 ^ (n + 1) * (t.size + 1) + n * n := by
  intro n t; induction n with
  | zero =>
    unfold derivDup; rw [SeqDeriv.steps_cast, seqDeriv_size_cast]; simp [SeqDeriv.steps, SeqDeriv.size]; omega
  | succ k ih =>
    rcases ih with ⟨hs, hsz⟩; have hm := mapAppUnary_steps_size f (derivDup hrule k t)
    unfold derivDup; rw [SeqDeriv.steps_cast, seqDeriv_size_cast, SeqDeriv.steps_append, seqDeriv_append_size]
    refine ⟨by simp [hm.1, SeqDeriv.steps, hs], ?_⟩
    rw [hm.2, hs]; simp only [SeqDeriv.tailSize, SeqDeriv.size]
    have hb := iterBin_size g (k + 1) t; simp only [iterBin] at hb
    have hpow : 2 ^ (k + 1 + 1) * (t.size + 1) = 2 ^ (k + 1) * (t.size + 1) + 2 ^ (k + 1) * (t.size + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.two_mul, Nat.add_mul]
    have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
private def mapIterUnary {F : Type} {R : TRS F Nat} (f : F) :
    (n : Nat) → {s t : Term F Nat} → SeqDeriv R s t → SeqDeriv R (iterUnary f n s) (iterUnary f n t)
  | 0, s, t, d => SeqDeriv.cast (iterUnary_zero f s) (iterUnary_zero f t) d
  | k + 1, s, t, d => SeqDeriv.cast (iterUnary_succ f k s) (iterUnary_succ f k t) (mapAppUnary f (mapIterUnary f k d))
private theorem mapIterUnary_steps_size {F : Type} {R : TRS F Nat} (f : F) :
    ∀ (n : Nat) {s t : Term F Nat} (d : SeqDeriv R s t),
      (mapIterUnary f n d).steps = d.steps ∧ (mapIterUnary f n d).size = d.size + n * (d.steps + 1)
  | 0, _, _, d => by unfold mapIterUnary; rw [SeqDeriv.steps_cast, seqDeriv_size_cast]; simp
  | k + 1, _, _, d => by
    rcases mapIterUnary_steps_size f k d with ⟨hs, hsz⟩
    have hm := mapAppUnary_steps_size f (mapIterUnary f k d)
    unfold mapIterUnary; rw [SeqDeriv.steps_cast, seqDeriv_size_cast]
    exact ⟨by rw [hm.1, hs], by rw [hm.2, hs, hsz, Nat.succ_mul]; omega⟩

/-! ## Section 2: Proposition 9 — Linear Join-Length Lower Bound (`R₁`) -/

/-- Signature for `R₁`: `f(x) → g(x, x)` and `a(x) → b(x, x)`. -/
inductive Sym1 : Type where | f | g | a | b | c0 deriving DecidableEq
/-- Rule `f(x) → g(x, x)` in `R₁`. -/
def r1RuleF : Rule Sym1 Nat := mkDupRule .f .g
/-- Rule `a(x) → b(x, x)` in `R₁`. -/
def r1RuleA : Rule Sym1 Nat := mkDupRule .a .b
/-- Orthogonal TRS `R₁ = { f(x) → g(x, x), a(x) → b(x, x) }` (Beckmann–Moser Eq. (1)). -/
def trsR1 : TRS Sym1 Nat := [r1RuleF, r1RuleA]

/-- `R₁` is orthogonal. -/
theorem trsR1_orthogonal : IsOrthogonal trsR1 :=
  isOrthogonal_of_shallow_distinct
    (fun ρ hρ => by
      simp only [trsR1, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;> exact ⟨_, Or.inr rfl⟩)
    (fun ρ₁ h₁ ρ₂ h₂ hh => by
      simp only [trsR1, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        simp [ruleHead, r1RuleF, r1RuleA, mkDupRule] at hh ⊢)
mutual
/-- Count occurrences of function symbol `.a` in a `Sym1` term. -/
def countA : Term Sym1 Nat → Nat
  | .var _ => 0 | .app .a args => 1 + countAList args | .app _ args => countAList args
/-- Sum of `countA` across an argument list. -/
def countAList : List (Term Sym1 Nat) → Nat
  | [] => 0 | t :: ts => countA t + countAList ts
end
private theorem countA_zero_of_noA {t : Term Sym1 Nat} (h : NoSymbol (· = .a) t) : countA t = 0 := by
  induction t using Term.ind with
  | hvar _ => rfl
  | happ sym args ih =>
    rw [NoSymbol] at h
    have hsum : ∀ l : List (Term Sym1 Nat), (∀ u ∈ l, countA u = 0) → countAList l = 0 := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons x xs ihl => intro hall; simp only [countAList, hall x (by simp), ihl (fun y hy => hall y (by simp [hy]))]
    have hs0 := hsum args (fun u hu => ih u hu (h.2 u hu)); cases sym <;> simp [countA, hs0] at h ⊢
private theorem countAList_replaceAtList_le :
    ∀ (l : List (Term Sym1 Nat)) (i : Nat) (q : Pos) (a r : Term Sym1 Nat),
      l[i]? = some a → countA a ≤ countA (a.replaceAt q r) + 1 →
      countAList l ≤ countAList (Term.replaceAtList l i q r) + 1
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, _, h, hle => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [Term.replaceAtList, countAList]; omega
  | _ :: xs, k + 1, q, a, r, h, hle => by
    simp only [List.getElem?_cons_succ] at h
    have := countAList_replaceAtList_le xs k q a r h hle; simp only [Term.replaceAtList, countAList]; omega
private theorem countA_step_le {s t : Term Sym1 Nat} (h : TRSStep trsR1 s t) : countA s ≤ countA t + 1 := by
  cases h with
  | mk ρ hρ p σ s hat =>
    have hroot : countA (applySubst σ ρ.lhs) ≤ countA (applySubst σ ρ.rhs) + 1 := by
      simp only [trsR1, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;>
        (simp [r1RuleF, r1RuleA, mkDupRule, applySubst_app, applySubst_var, countA, countAList]; omega)
    have hctx : ∀ (p : Pos) (s u r : Term Sym1 Nat),
        s.atPos p = some u → countA u ≤ countA r + 1 → countA s ≤ countA (s.replaceAt p r) + 1 := fun p => by
      induction p with
      | nil => intro s u r hat hle; simp only [Term.atPos, Option.some.injEq] at hat; subst hat; simpa using hle
      | cons i q ih =>
        intro s u r hat hle; cases s with | var _ => simp [Term.atPos] at hat | app sym args =>
        simp only [Term.atPos] at hat
        cases hget : args[i]? with
        | none => rw [hget] at hat; simp at hat
        | some a =>
          rw [hget] at hat; have hl := countAList_replaceAtList_le args i q a r hget (ih a u r hat hle)
          cases sym <;> simp only [Term.replaceAt_app_cons, countA] <;> omega
    exact hctx p s _ _ hat hroot
private theorem countA_seqDeriv_le {s t : Term Sym1 Nat} (d : SeqDeriv trsR1 s t) :
    countA s ≤ countA t + d.steps := by
  induction d with
  | refl _ => simp [SeqDeriv.steps]
  | cons h _ ih => have := countA_step_le h; simp only [SeqDeriv.steps]; omega
private theorem countA_iterA (n : Nat) : countA (iterUnary Sym1.a n (.app .c0 [])) = n := by
  induction n with | zero => rfl | succ k ih => simp [iterUnary, countA, countAList, ih]; omega
private theorem countA_iterG (n : Nat) (t : Term Sym1 Nat) : countA (iterBin Sym1.g n t) = 2 ^ n * countA t := by
  induction n with
  | zero => simp [iterBin]
  | succ k ih => simp only [iterBin, countA, countAList, ih]; rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]; omega

/-- Left peak endpoint `Uₙ = Fⁿ(Bⁿ(0))` for Proposition 9. -/
def prop9U (n : Nat) : Term Sym1 Nat := iterUnary .f n (iterBin .b n (.app .c0 []))
/-- Right peak endpoint `Vₙ = Gⁿ(Aⁿ(0))` for Proposition 9. -/
def prop9V (n : Nat) : Term Sym1 Nat := iterBin .g n (iterUnary .a n (.app .c0 []))

/-- **Proposition 9 (Beckmann–Moser 2024 — Linear Join-Length Lower Bound):** For the orthogonal
TRS `R₁` and every `n ≥ 1`, there is a peak `Pₙ : Uₙ ←* Sₙ →* Vₙ` of size `‖Pₙ‖ ≤ 13 · n · 2ⁿ`
such that EVERY joining valley `J : Uₙ →* d ←* Vₙ` executes at least `n · 2ⁿ` steps, hence
`‖Pₙ‖ ≤ 13 · J.steps`. -/
theorem prop9_linear_join_steps_lb (n : Nat) (hn : 1 ≤ n) :
    IsOrthogonal trsR1 ∧
    ∃ P : Peak trsR1 (prop9U n) (prop9V n),
      P.size ≤ 13 * (n * 2 ^ n) ∧
      ∀ J : JoinDeriv trsR1 (prop9U n) (prop9V n), n * 2 ^ n ≤ J.steps ∧ P.size ≤ 13 * J.steps := by
  have hrF : ∀ u : Term Sym1 Nat, TRSStep trsR1 (.app .f [u]) (.app .g [u, u]) :=
    fun u => TRSStep.root (ρ := r1RuleF) (by simp [trsR1]) (fun _ => u)
  have hrA : ∀ u : Term Sym1 Nat, TRSStep trsR1 (.app .a [u]) (.app .b [u, u]) :=
    fun u => TRSStep.root (ρ := r1RuleA) (by simp [trsR1]) (fun _ => u)
  let d1 : SeqDeriv trsR1 (iterUnary .f n (iterUnary .a n (.app .c0 []))) (prop9U n) :=
    mapIterUnary .f n (derivDup hrA n (.app .c0 []))
  let d2 : SeqDeriv trsR1 (iterUnary .f n (iterUnary .a n (.app .c0 []))) (prop9V n) :=
    derivDup hrF n (iterUnary .a n (.app .c0 []))
  let P : Peak trsR1 (prop9U n) (prop9V n) := ⟨_, d1, d2⟩
  rcases derivDup_steps_size hrA n (.app .c0 []) with ⟨h1_st, h1_sz⟩
  rcases mapIterUnary_steps_size .f n (derivDup hrA n (.app .c0 [])) with ⟨_, h1m_sz⟩
  rcases derivDup_steps_size hrF n (iterUnary .a n (.app .c0 [])) with ⟨_, h2_sz⟩
  have hnn : n * n ≤ n * 2 ^ n := Nat.mul_le_mul_left n (pow2_ge_id n)
  have h4n : 4 * 2 ^ n ≤ 4 * (n * 2 ^ n) := by
    have := Nat.mul_le_mul_right (2 ^ n) hn; simp only [Nat.one_mul] at this; omega
  have hP : P.size ≤ 13 * (n * 2 ^ n) := by
    have hszA : (iterUnary Sym1.a n (.app .c0 [])).size = n + 1 := by simp [iterUnary_size, Term.size, Term.sizeList]
    have hsz0 : (Term.app Sym1.c0 ([] : List (Term Sym1 Nat))).size = 1 := rfl
    have ht2 : d2.tailSize + (2 * n + 1) = d2.size := by
      have := d2.size_eq_start_add_tailSize; rw [iterUnary_size, hszA] at this; omega
    have h12 : 2 ^ (n + 1) * (1 + 1) = 4 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hd1 : d1.size ≤ 4 * 2 ^ n + 2 * (n * n) + n := by
      have : n * (n + 1) = n * n + n := Nat.mul_succ n n
      have heq : d1.size = (derivDup hrA n (.app .c0 [])).size + n * (n + 1) := by
        change (mapIterUnary .f n (derivDup hrA n (.app .c0 []))).size = _; rw [h1m_sz, h1_st]
      rw [hsz0, h12] at h1_sz; omega
    have hd2 : d2.size ≤ 2 * (n * 2 ^ n) + 4 * 2 ^ n + n * n := by
      rw [hszA] at h2_sz
      have hmul : 2 ^ (n + 1) * (n + 1 + 1) = 2 * (n * 2 ^ n) + 4 * 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ n) 2,
          Nat.mul_assoc 2 (2 ^ n) n, Nat.mul_comm (2 ^ n) n]; omega
      change (derivDup hrF n (iterUnary .a n (.app .c0 []))).size ≤ _; omega
    dsimp only [P, Peak.size]; omega
  refine ⟨trsR1_orthogonal, P, hP, fun J => ?_⟩
  have hnoA_j : NoSymbol (· = .a) J.join := noSymbol_preserved_star
    (fun ρ hρ hlhs => by
      simp only [trsR1, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact noSymbol_app2 (by decide) (noSymbol_var 0) (noSymbol_var 0)
      · rw [r1RuleA, mkDupRule, NoSymbol] at hlhs; exact False.elim (hlhs.1 rfl)) J.left.toRedStar
    (noSymbol_iterUnary (by decide) n (noSymbol_iterBin (by decide) n (noSymbol_app0 (by decide))))
  have hstep : n * 2 ^ n ≤ J.steps := by
    have hc := countA_seqDeriv_le J.right
    rw [countA_zero_of_noA hnoA_j, show countA (prop9V n) = 2 ^ n * n by unfold prop9V; rw [countA_iterG, countA_iterA],
      Nat.zero_add, Nat.mul_comm] at hc
    simp only [JoinDeriv.steps]; omega
  exact ⟨hstep, Nat.le_trans hP (Nat.mul_le_mul_left 13 hstep)⟩

/-! ## Section 3: Proposition 10 — Linear Join-Size Lower Bound (Fixed 2-Rule `R₂*`) -/

/-- Signature for fixed 2-rule orthogonal TRS `R₂*`: `f(x) → g(x, x)`, `h → b(h, h)`. -/
inductive Sym2 : Type where | f | g | h | b deriving DecidableEq
/-- Rule `f(x) → g(x, x)` in `R₂*`. -/
def r2RuleF : Rule Sym2 Nat := mkDupRule .f .g
/-- Rule `h → b(h, h)` in `R₂*`. -/
def r2RuleH : Rule Sym2 Nat where
  lhs := .app .h []; rhs := .app .b [.app .h [], .app .h []]; lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv
/-- Fixed 2-rule orthogonal TRS `R₂* = { f(x) → g(x, x), h → b(h, h) }`. -/
def trsR2 : TRS Sym2 Nat := [r2RuleF, r2RuleH]

/-- `R₂*` is orthogonal. -/
theorem trsR2_orthogonal : IsOrthogonal trsR2 :=
  isOrthogonal_of_shallow_distinct
    (fun ρ hρ => by
      simp only [trsR2, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl; exact ⟨.f, Or.inr rfl⟩; exact ⟨.h, Or.inl rfl⟩)
    (fun ρ₁ h₁ ρ₂ h₂ hh => by
      simp only [trsR2, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        simp [ruleHead, r2RuleF, r2RuleH, mkDupRule] at hh ⊢)
/-- Count of maximal non-`f`/non-`g` subterms in a `Sym2` term. -/
def fgLeaves : Term Sym2 Nat → Nat
  | .app .f [u] => fgLeaves u | .app .g [u, v] => fgLeaves u + fgLeaves v | _ => 1
/-- Minimum syntactic size of any maximal non-`f`/non-`g` subterm in a `Sym2` term. -/
def minNonFG : Term Sym2 Nat → Nat
  | .app .f [u] => minNonFG u | .app .g [u, v] => min (minNonFG u) (minNonFG v) | t => t.size
private theorem fgLeaves_mul_minNonFG_le : ∀ t : Term Sym2 Nat, fgLeaves t * minNonFG t ≤ t.size
  | .var _ => by simp [fgLeaves, minNonFG, Term.size]
  | .app .f [u] => by
    have := fgLeaves_mul_minNonFG_le u; simp only [fgLeaves, minNonFG, Term.size, Term.sizeList]; omega
  | .app .g [u, v] => by
    have hu := fgLeaves_mul_minNonFG_le u; have hv := fgLeaves_mul_minNonFG_le v
    simp only [fgLeaves, minNonFG, Term.size, Term.sizeList, Nat.add_mul]
    have := Nat.mul_le_mul_left (fgLeaves u) (Nat.min_le_left (minNonFG u) (minNonFG v))
    have := Nat.mul_le_mul_left (fgLeaves v) (Nat.min_le_right (minNonFG u) (minNonFG v)); omega
  | .app .f [] | .app .f (_ :: _ :: _) | .app .g [] | .app .g [_]
  | .app .g (_ :: _ :: _ :: _) | .app .h _ | .app .b _ => by simp [fgLeaves, minNonFG]
private theorem sizeList_replaceAtList_le {F V : Type} :
    ∀ (l : List (Term F V)) (i : Nat) (q : Pos) (a r : Term F V),
      l[i]? = some a → a.size ≤ (a.replaceAt q r).size →
      Term.sizeList l ≤ Term.sizeList (Term.replaceAtList l i q r)
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, _, h, hle => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [Term.replaceAtList, Term.sizeList]; omega
  | _ :: xs, k + 1, q, a, r, h, hle => by
    simp only [List.getElem?_cons_succ] at h
    have := sizeList_replaceAtList_le xs k q a r h hle; simp only [Term.replaceAtList, Term.sizeList]; omega
private theorem trsR2_step_size_le {s t : Term Sym2 Nat} (h : TRSStep trsR2 s t) : s.size ≤ t.size := by
  cases h with
  | mk ρ hρ p σ s hat =>
    have hroot : (applySubst σ ρ.lhs).size ≤ (applySubst σ ρ.rhs).size := by
      simp only [trsR2, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;>
        simp [r2RuleF, r2RuleH, mkDupRule, applySubst_app, applySubst_var, Term.size, Term.sizeList]
    have hctx : ∀ (p : Pos) (s u r : Term Sym2 Nat),
        s.atPos p = some u → u.size ≤ r.size → s.size ≤ (s.replaceAt p r).size := fun p => by
      induction p with
      | nil => intro s u r hat hle; simp only [Term.atPos, Option.some.injEq] at hat; subst hat; simpa using hle
      | cons i q ih =>
        intro s u r hat hle; cases s with | var _ => simp [Term.atPos] at hat | app sym args =>
        simp only [Term.atPos] at hat; simp only [Term.replaceAt_app_cons, Term.size]
        cases hget : args[i]? with
        | none => rw [hget] at hat; simp at hat
        | some a => rw [hget] at hat; have := sizeList_replaceAtList_le args i q a r hget (ih a u r hat hle); omega
    exact hctx p s _ _ hat hroot
private theorem fgLeaves_minNonFG_other (sym : Sym2) (args : List (Term Sym2 Nat))
    (hf : sym = .f → args.length ≠ 1) (hg : sym = .g → args.length ≠ 2) :
    fgLeaves (.app sym args) = 1 ∧ minNonFG (.app sym args) = (Term.app sym args).size := by
  cases sym with
  | f => match args with | [] | _ :: _ :: _ => exact ⟨rfl, rfl⟩ | [_] => exact False.elim (hf rfl rfl)
  | g => match args with | [] | [_] | _ :: _ :: _ :: _ => exact ⟨rfl, rfl⟩ | [_, _] => exact False.elim (hg rfl rfl)
  | h | b => exact ⟨rfl, rfl⟩
private theorem replaceAtList_length {F V : Type} :
    ∀ (l : List (Term F V)) (i : Nat) (q : Pos) (r : Term F V), (Term.replaceAtList l i q r).length = l.length
  | [], _, _, _ => rfl | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, q, r => by simp [Term.replaceAtList, replaceAtList_length xs k q r]
private theorem trsR2_step_monotone {s t : Term Sym2 Nat} (h : TRSStep trsR2 s t) :
    fgLeaves s ≤ fgLeaves t ∧ minNonFG s ≤ minNonFG t := by
  cases h with
  | mk ρ hρ p σ s hat =>
    have hroot : fgLeaves (applySubst σ ρ.lhs) ≤ fgLeaves (applySubst σ ρ.rhs) ∧
        minNonFG (applySubst σ ρ.lhs) ≤ minNonFG (applySubst σ ρ.rhs) := by
      simp only [trsR2, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · simp [r2RuleF, mkDupRule, applySubst_app, applySubst_var, fgLeaves, minNonFG]
      · simp [r2RuleH, applySubst_app, fgLeaves, minNonFG, Term.size, Term.sizeList]
    have hctx : ∀ (p : Pos) (s : Term Sym2 Nat), s.atPos p = some (applySubst σ ρ.lhs) →
        fgLeaves s ≤ fgLeaves (s.replaceAt p (applySubst σ ρ.rhs)) ∧
        minNonFG s ≤ minNonFG (s.replaceAt p (applySubst σ ρ.rhs)) := fun p => by
      induction p with
      | nil => intro s hat; simp only [Term.atPos, Option.some.injEq] at hat; subst hat; simpa using hroot
      | cons i q ih =>
        intro s hat; have hsz := trsR2_step_size_le (TRSStep.mk ρ hρ (i :: q) σ s hat)
        cases s with
        | var _ => simp [Term.atPos] at hat
        | app sym args =>
          have hclose : (sym = .f → args.length ≠ 1) → (sym = .g → args.length ≠ 2) →
              fgLeaves (.app sym args) ≤ fgLeaves ((Term.app sym args).replaceAt (i :: q) (applySubst σ ρ.rhs)) ∧
              minNonFG (.app sym args) ≤ minNonFG ((Term.app sym args).replaceAt (i :: q) (applySubst σ ρ.rhs)) := by
            intro hf hg
            have h1 := fgLeaves_minNonFG_other sym args hf hg
            have h2 := fgLeaves_minNonFG_other sym (Term.replaceAtList args i q (applySubst σ ρ.rhs))
              (by rw [replaceAtList_length]; exact hf) (by rw [replaceAtList_length]; exact hg)
            simp only [Term.replaceAt_app_cons] at hsz ⊢; rw [h1.1, h1.2, h2.1, h2.2]; exact ⟨Nat.le_refl 1, hsz⟩
          cases sym with
          | f => match args with
            | [] | _ :: _ :: _ => exact hclose (fun _ h => by simp at h) (fun h => by cases h)
            | [u] => match i with
              | 0 =>
                simp only [Term.atPos, List.getElem?_cons_zero] at hat
                simpa [Term.replaceAt_app_cons, Term.replaceAtList, fgLeaves, minNonFG] using ih u hat
              | _ + 1 => simp [Term.atPos] at hat
          | g => match args with
            | [] | [_] | _ :: _ :: _ :: _ => exact hclose (fun h => by cases h) (fun _ h => by simp at h)
            | [u, v] => match i with
              | 0 =>
                simp only [Term.atPos, List.getElem?_cons_zero] at hat; rcases ih u hat with ⟨h1, h2⟩
                simp only [Term.replaceAt_app_cons, Term.replaceAtList, fgLeaves, minNonFG]; exact ⟨by omega, by omega⟩
              | 1 =>
                simp only [Term.atPos, List.getElem?_cons_succ, List.getElem?_cons_zero] at hat
                rcases ih v hat with ⟨h1, h2⟩
                simp only [Term.replaceAt_app_cons, Term.replaceAtList, fgLeaves, minNonFG]; exact ⟨by omega, by omega⟩
              | _ + 2 => simp [Term.atPos] at hat
          | h | b => exact hclose (fun h => by cases h) (fun h => by cases h)
    exact hctx p s hat
private theorem trsR2_star_monotone {s t : Term Sym2 Nat} (h : RedStar (TRSStep trsR2) s t) :
    fgLeaves s ≤ fgLeaves t ∧ minNonFG s ≤ minNonFG t := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | tail _ hstep ih =>
    rcases trsR2_step_monotone hstep with ⟨h1, h2⟩; exact ⟨Nat.le_trans ih.1 h1, Nat.le_trans ih.2 h2⟩
/-- Left endpoint `Uₙ = Fⁿ(Bⁿ(h))` for Proposition 10 over fixed `R₂*`. -/
def prop10U (n : Nat) : Term Sym2 Nat := iterUnary .f n (iterBin .b n (.app .h []))
/-- Right endpoint `Vₙ = Gⁿ(h)` for Proposition 10 over fixed `R₂*`. -/
def prop10V (n : Nat) : Term Sym2 Nat := iterBin .g n (.app .h [])
private def derivR2H : (n : Nat) → SeqDeriv trsR2 (.app .h []) (iterBin .b n (.app .h []))
  | 0 => .refl _
  | k + 1 =>
    .cons (u := .app .b [.app .h [], .app .h []]) (TRSStep.root (ρ := r2RuleH) (by simp [trsR2]) (fun _ => .app .h []))
      (((derivR2H k).mapAppChild .b [] [.app .h []]).append
        ((derivR2H k).mapAppChild .b [iterBin .b k (.app .h [])] []))

/-- **Proposition 10 (Beckmann–Moser 2024 — Linear Join-Size Lower Bound on Fixed `R₂*`):**
For the fixed 2-rule orthogonal TRS `R₂*` and every `n : Nat`, there is a peak
`Pₙ : Uₙ ←* Fⁿ(h) →* Vₙ` such that EVERY common reduct `d` of `Uₙ` and `Vₙ` satisfies
`2ⁿ · (2^(n+1) - 1) ≤ |d|` and `|Uₙ| · |Vₙ| ≤ 3 · |d|`. -/
theorem prop10_linear_join_size_lb (n : Nat) :
    IsOrthogonal trsR2 ∧ Nonempty (Peak trsR2 (prop10U n) (prop10V n)) ∧
    ∀ d, RedStar (TRSStep trsR2) (prop10U n) d → RedStar (TRSStep trsR2) (prop10V n) d →
      2 ^ n * (2 ^ (n + 1) - 1) ≤ d.size ∧ (prop10U n).size * (prop10V n).size ≤ 3 * d.size := by
  have hrF : ∀ u : Term Sym2 Nat, TRSStep trsR2 (.app .f [u]) (.app .g [u, u]) :=
    fun u => TRSStep.root (ρ := r2RuleF) (by simp [trsR2]) (fun _ => u)
  let P : Peak trsR2 (prop10U n) (prop10V n) :=
    ⟨iterUnary .f n (.app .h []), mapIterUnary .f n (derivR2H n), derivDup hrF n (.app .h [])⟩
  have h1h : (Term.app Sym2.h ([] : List (Term Sym2 Nat))).size = 1 := rfl
  have hminU : minNonFG (prop10U n) = 2 ^ (n + 1) - 1 := by
    have hF : ∀ k u, minNonFG (iterUnary Sym2.f k u) = minNonFG u := fun k u => by
      induction k with | zero => rfl | succ _ ih => simp [iterUnary, minNonFG, ih]
    have hsz := iterBin_size Sym2.b n (.app .h []); rw [h1h] at hsz
    rw [prop10U, hF, show minNonFG (iterBin Sym2.b n (.app .h [])) = (iterBin Sym2.b n (.app .h [])).size by
      cases n <;> rfl, Nat.pow_succ]; omega
  have hfgV : ∀ m, fgLeaves (prop10V m) = 2 ^ m := fun m => by
    induction m with
    | zero => rfl
    | succ _ ih => simp only [prop10V, iterBin, fgLeaves] at ih ⊢; rw [ih, Nat.pow_succ]; omega
  refine ⟨trsR2_orthogonal, ⟨P⟩, fun d hu hv => ?_⟩
  have hm1 := (trsR2_star_monotone hu).2; rw [hminU] at hm1
  have hm2 := (trsR2_star_monotone hv).1; rw [hfgV n] at hm2
  have hlb : 2 ^ n * (2 ^ (n + 1) - 1) ≤ d.size := Nat.le_trans (Nat.mul_le_mul hm2 hm1) (fgLeaves_mul_minNonFG_le d)
  have hU : (prop10U n).size ≤ 3 * 2 ^ n := by
    have h2 := iterBin_size Sym2.b n (.app .h []); have := pow2_ge_id n
    rw [prop10U, iterUnary_size]; rw [h1h] at h2; omega
  have hV : (prop10V n).size = 2 ^ (n + 1) - 1 := by
    have h2 := iterBin_size Sym2.g n (.app .h []); rw [prop10V]; rw [h1h] at h2; rw [Nat.pow_succ]; omega
  refine ⟨hlb, ?_⟩
  rw [hV]; have hmul := Nat.mul_le_mul_right (2 ^ (n + 1) - 1) hU
  rw [Nat.mul_assoc] at hmul; exact Nat.le_trans hmul (Nat.mul_le_mul_left 3 hlb)

/-! ## Section 4: Theorem 19 & Corollary 20 — Exponential Church–Rosser Lower Bound (`R₃*`) -/

/-- Signature for fixed 2-rule orthogonal TRS `R₃*`: `f(x) → a(x, x)`, `g(x) → a(x, x)`. -/
inductive Sym3 : Type where | f | g | a | c0 deriving DecidableEq
/-- Rule `f(x) → a(x, x)` in `R₃*`. -/
def r3RuleF : Rule Sym3 Nat := mkDupRule .f .a
/-- Rule `g(x) → a(x, x)` in `R₃*`. -/
def r3RuleG : Rule Sym3 Nat := mkDupRule .g .a
/-- Fixed 2-rule orthogonal TRS `R₃* = { f(x) → a(x, x), g(x) → a(x, x) }`. -/
def trsR3 : TRS Sym3 Nat := [r3RuleF, r3RuleG]

/-- `R₃*` is orthogonal. -/
theorem trsR3_orthogonal : IsOrthogonal trsR3 :=
  isOrthogonal_of_shallow_distinct
    (fun ρ hρ => by
      simp only [trsR3, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;> exact ⟨_, Or.inr rfl⟩)
    (fun ρ₁ h₁ ρ₂ h₂ hh => by
      simp only [trsR3, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        simp [ruleHead, r3RuleF, r3RuleG, mkDupRule] at hh ⊢)
/-- Intermediate peak term `Sᵢ = Gⁱ(F^(k-i)(0))` for Theorem 19. -/
def thm19S (k i : Nat) : Term Sym3 Nat := iterUnary .g i (iterUnary .f (k - i) (.app .c0 []))
/-- Valley endpoint `Tᵢ = G^(i-1)(a(F^(k-i)(0), F^(k-i)(0)))` for Theorem 19 (`1 ≤ i ≤ k`). -/
def thm19T (k i : Nat) : Term Sym3 Nat :=
  iterUnary .g (i - 1) (.app .a [iterUnary .f (k - i) (.app .c0 []), iterUnary .f (k - i) (.app .c0 [])])
/-- Unique normal form `Uᵏ = Aᵏ(0)` of size `2^(k+1) - 1` for Theorem 19. -/
def thm19U (k : Nat) : Term Sym3 Nat := iterBin .a k (.app .c0 [])
private theorem thm19S_size {k i : Nat} (hi : i ≤ k) : (thm19S k i).size = k + 1 := by
  simp only [thm19S, iterUnary_size]; have : (Term.app Sym3.c0 ([] : List (Term Sym3 Nat))).size = 1 := rfl; omega
private theorem thm19T_size {k i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ k) : (thm19T k i).size = 2 * k - i + 2 := by
  simp only [thm19T, iterUnary_size, Term.size, Term.sizeList]
  have : (Term.app Sym3.c0 ([] : List (Term Sym3 Nat))).size = 1 := rfl; omega
/-- Exact size `|Uᵏ| + 1 = 2^(k+1)` of the unique normal form in Theorem 19. -/
theorem thm19U_size (k : Nat) : (thm19U k).size + 1 = 2 ^ (k + 1) := by
  have h := iterBin_size Sym3.a k (.app .c0 [])
  have h0 : (Term.app Sym3.c0 ([] : List (Term Sym3 Nat))).size = 1 := rfl
  rw [thm19U]; rw [h0] at h; rw [Nat.pow_succ]; omega
private theorem trsStep_iterUnary {F : Type} {R : TRS F Nat} (f : F) :
    ∀ (n : Nat) {s t : Term F Nat}, TRSStep R s t → TRSStep R (iterUnary f n s) (iterUnary f n t)
  | 0, _, _, h => h
  | k + 1, s, _, h => by
    simpa [iterUnary, Term.replaceAt_app_cons, Term.replaceAtList, Term.replaceAt] using
      trsStep_context (p := [0]) (s := .app f [iterUnary f k s]) rfl (trsStep_iterUnary f k h)
/-- Concrete quadratic-size equational proof `Dₖ : T_{k-rem} ↔* Tₖ` over `R₃*`. -/
def thm19EqDerivFrom (k : Nat) : (rem : Nat) → (hrem : rem < k) →
    EqDeriv trsR3 (thm19T k (k - rem)) (thm19T k k)
  | 0, _ => .refl _
  | r + 1, hr =>
    let m := k - (r + 1)
    have hstepL : TRSStep trsR3 (thm19S k m) (thm19T k m) := by
      rw [show thm19S k m = iterUnary .g (m - 1) (.app .g [iterUnary .f (k - m) (.app .c0 [])]) by
        unfold thm19S; conv_lhs => arg 2; rw [show m = (m - 1) + 1 by dsimp [m]; omega]
        exact iterUnary_succ_inner Sym3.g (m - 1) _]; unfold thm19T
      exact trsStep_iterUnary (R := trsR3) .g (m - 1)
        (TRSStep.root (ρ := r3RuleG) (by simp [trsR3]) (fun _ => iterUnary .f (k - m) (.app .c0 [])))
    have hstepR : TRSStep trsR3 (thm19S k m) (thm19T k (k - r)) := by
      rw [show thm19S k m = iterUnary .g m (.app .f [iterUnary .f (k - (k - r)) (.app .c0 [])]) by
            unfold thm19S; rw [show k - m = (k - (k - r)) + 1 by dsimp [m]; omega]; rfl,
          show thm19T k (k - r) = iterUnary .g m
            (.app .a [iterUnary .f (k - (k - r)) (.app .c0 []), iterUnary .f (k - (k - r)) (.app .c0 [])]) by
            unfold thm19T; rw [show k - r - 1 = m by dsimp [m]; omega]]
      exact trsStep_iterUnary (R := trsR3) .g m
        (TRSStep.root (ρ := r3RuleF) (by simp [trsR3]) (fun _ => iterUnary .f (k - (k - r)) (.app .c0 [])))
    .bwd hstepL (.fwd hstepR (thm19EqDerivFrom k r (by omega)))
/-- Full equational derivation `Dₖ : T₁ ↔* Tₖ` over `R₃*` (`1 ≤ k`). -/
def thm19EqDeriv (k : Nat) (hk : 1 ≤ k) : EqDeriv trsR3 (thm19T k 1) (thm19T k k) :=
  castStartEq (by congr 1; omega) (thm19EqDerivFrom k (k - 1) (by omega))
private theorem thm19EqDerivFrom_size_prod (k : Nat) :
    ∀ (rem : Nat) (hr : rem < k),
      2 * (thm19EqDerivFrom k rem hr).size = 2 * k + 4 + rem * (4 * k + rem + 7) ∧
      (k + 1) ^ (2 * rem + 1) ≤ (thm19EqDerivFrom k rem hr).prodSize
  | 0, hr => by
    have := thm19T_size (k := k) (i := k) (by omega) (Nat.le_refl k)
    simp only [thm19EqDerivFrom, EqDeriv.size, EqDeriv.prodSize, Nat.sub_zero, Nat.zero_mul,
      Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.pow_one]; exact ⟨by omega, by omega⟩
  | r + 1, hr => by
    rcases thm19EqDerivFrom_size_prod k r (by omega) with ⟨hsz, hpr⟩
    have := thm19T_size (k := k) (i := k - (r + 1)) (by omega) (by omega)
    have := thm19S_size (k := k) (i := k - (r + 1)) (by omega)
    simp only [thm19EqDerivFrom, EqDeriv.size, EqDeriv.prodSize]
    refine ⟨?_, ?_⟩
    · have : (r + 1) * (4 * k + (r + 1) + 7) = r * (4 * k + r + 7) + 4 * k + 2 * r + 8 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    · have hpow : (k + 1) ^ (2 * (r + 1) + 1) = (k + 1) * ((k + 1) * (k + 1) ^ (2 * r + 1)) := by
        have : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
        rw [this, Nat.pow_succ, Nat.pow_succ]; simp only [Nat.mul_comm]
      rw [hpow]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hpr)

/-- **Theorem 19 & Corollary 20 (Beckmann–Moser 2024 — Exponential Church–Rosser Lower Bound):**
For the fixed 2-rule orthogonal TRS `R₃*` and every `k ≥ 1`, the concrete conversion
`Dₖ : T₁ ↔* Tₖ` has exact size `2 · ‖Dₖ‖ + 2 = 5k² + 3k` (so `‖Dₖ‖ ≤ 4k²`), yet EVERY common
reduct `c` of `T₁` and `Tₖ` equals `Uᵏ = Aᵏ(0)` with `|c| + 1 = 2^(k+1)`. -/
theorem thm19_cor20_cr_exp_lb (k : Nat) (hk : 1 ≤ k) :
    IsOrthogonal trsR3 ∧ 2 * (thm19EqDeriv k hk).size + 2 = 5 * k * k + 3 * k ∧
    (thm19EqDeriv k hk).size ≤ 4 * k * k ∧
    ∀ c, RedStar (TRSStep trsR3) (thm19T k 1) c → RedStar (TRSStep trsR3) (thm19T k k) c →
      c = thm19U k ∧ c.size + 1 = 2 ^ (k + 1) := by
  have hsp := (thm19EqDerivFrom_size_prod k (k - 1) (by omega)).1
  have hexact : 2 * (thm19EqDeriv k hk).size + 2 = 5 * k * k + 3 * k := by
    rw [thm19EqDeriv, castStartEq_size, hsp]; rcases (⟨k - 1, by omega⟩ : ∃ m, k = m + 1) with ⟨m, rfl⟩
    have hm4 : m * (4 * m) = 4 * (m * m) := by rw [Nat.mul_left_comm]
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hm4 ⊢; omega
  have hle4 : (thm19EqDeriv k hk).size ≤ 4 * k * k := by
    have := Nat.le_mul_of_pos_left k hk; have := Nat.mul_assoc 5 k k; have := Nat.mul_assoc 4 k k; omega
  have hno_rules : ∀ ρ ∈ trsR3, ¬ NoSymbol (fun s => s = Sym3.f ∨ s = Sym3.g) ρ.lhs := fun ρ hρ h => by
    simp only [trsR3, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · rw [r3RuleF, mkDupRule, NoSymbol] at h; exact h.1 (Or.inl rfl)
    · rw [r3RuleG, mkDupRule, NoSymbol] at h; exact h.1 (Or.inr rfl)
  have hnfU : IsNormalForm (TRSStep trsR3) (thm19U k) :=
    isNormalForm_of_noSymbol hno_rules (noSymbol_iterBin (by decide) k (noSymbol_app0 (by decide)))
  have hT1_U : RedStar (TRSStep trsR3) (thm19T k 1) (thm19U k) := by
    have hU : thm19U k = .app .a [iterBin .a (k - 1) (.app .c0 []), iterBin .a (k - 1) (.app .c0 [])] := by
      unfold thm19U; conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rfl
    rw [thm19T, Nat.sub_self, iterUnary, hU]
    exact redStar_app2 Sym3.a (derivDup (fun u => TRSStep.root (ρ := r3RuleF) (by simp [trsR3]) (fun _ => u))
      (k - 1) (.app .c0 [])).toRedStar
  have hnoG_T1 : NoSymbol (· = .g) (thm19T k 1) := by
    rw [thm19T, Nat.sub_self, iterUnary]
    have hF := noSymbol_iterUnary (f := Sym3.f) (bad := (· = .g)) (by decide) (k - 1)
      (noSymbol_app0 (f := Sym3.c0) (by decide))
    exact noSymbol_app2 (by decide) hF hF
  have hnoF_Tk : NoSymbol (· = .f) (thm19T k k) := by
    rw [thm19T, Nat.sub_self, iterUnary]
    exact noSymbol_iterUnary (by decide) (k - 1)
      (noSymbol_app2 (by decide) (noSymbol_app0 (by decide)) (noSymbol_app0 (by decide)))
  refine ⟨trsR3_orthogonal, hexact, hle4, fun c hc1 hck => ?_⟩
  have hnoG_c : NoSymbol (· = .g) c := noSymbol_preserved_star (fun ρ hρ hlhs => by
    simp only [trsR3, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact noSymbol_app2 (by decide) (noSymbol_var 0) (noSymbol_var 0)
    · rw [r3RuleG, mkDupRule, NoSymbol] at hlhs; exact False.elim (hlhs.1 rfl)) hc1 hnoG_T1
  have hnoF_c : NoSymbol (· = .f) c := noSymbol_preserved_star (fun ρ hρ hlhs => by
    simp only [trsR3, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · rw [r3RuleF, mkDupRule, NoSymbol] at hlhs; exact False.elim (hlhs.1 rfl)
    · exact noSymbol_app2 (by decide) (noSymbol_var 0) (noSymbol_var 0)) hck hnoF_Tk
  have heq : c = thm19U k := confluent_implies_un (huet80_orthogonal_confluent trsR3_orthogonal)
    c (thm19U k) (isNormalForm_of_noSymbol hno_rules (noSymbol_or hnoF_c hnoG_c)) hnfU
    (Conv.trans (Conv.symm (Conv.of_redStar hc1)) (Conv.of_redStar hT1_U))
  exact ⟨heq, heq ▸ thm19U_size k⟩

/-! ## Section 5: Repaired Proposition 21 (`R^{(k)}`) & Fixed-`R₃*` Falsification -/

/-- **Negative Control (Fixed-`R₃*` Falsification of Uniform Proposition 21):** On the fixed
2-rule TRS `R₃*`, for EVERY fixed polynomial exponent `m : Nat`, the conversion `Dₖ` at `k = 4ᵐ`
satisfies `|Uᵏ|ᵐ < ∏ |aᵢ|`, demonstrating why Proposition 21 requires the `k`-dependent indexed
family `R^{(k)}` rather than a single fixed uniform TRS. -/
theorem prop21_fixed_r3_falsification (m : Nat) :
    ∃ (k : Nat) (hk : 1 ≤ k), (thm19U k).size ^ m < (thm19EqDeriv k hk).prodSize := by
  let k := 4 ^ m; have hk : 1 ≤ k := Nat.one_le_pow m 4 (by omega); refine ⟨k, hk, ?_⟩
  have hpr : (k + 1) ^ (2 * (k - 1) + 1) ≤ (thm19EqDeriv k hk).prodSize := by
    rw [thm19EqDeriv, castStartEq_prodSize]; exact (thm19EqDerivFrom_size_prod k (k - 1) (by omega)).2
  have hkk : (k + 1) ^ k ≤ (thm19EqDeriv k hk).prodSize :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 2 * (k - 1) + 1)) hpr
  have hU_lt : (thm19U k).size < 4 ^ k := by
    have := thm19U_size k
    have : 2 ^ (k + 1) ≤ 4 ^ k := by
      rw [show 4 ^ k = 2 ^ (2 * k) from (Nat.pow_mul 2 2 k).symm]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hUm : (thm19U k).size ^ m ≤ k ^ k := by
    have h1 := Nat.pow_le_pow_left (Nat.le_of_lt hU_lt) m
    rwa [← Nat.pow_mul, Nat.mul_comm k m, Nat.pow_mul] at h1
  exact Nat.lt_of_le_of_lt hUm (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by omega)) hkk)

/-- Indexed signature for the `k`-dependent `4k`-rule orthogonal family `R^{(k)}` (Eq. (5)). -/
inductive Sym4 : Type where
  | f : Nat → Sym4 | g : Nat → Sym4 | a : Nat → Sym4 | fBar : Nat → Sym4 | gBar : Nat → Sym4
  deriving DecidableEq
/-- Rule `fᵢ(x) → aᵢ(x, x)` in `R^{(k)}`. -/
def r4RuleF (i : Nat) : Rule Sym4 Nat := mkDupRule (.f i) (.a i)
/-- Rule `gᵢ(x) → aᵢ(x, x)` in `R^{(k)}`. -/
def r4RuleG (i : Nat) : Rule Sym4 Nat := mkDupRule (.g i) (.a i)
/-- Rule `f̄ᵢ → fᵢ(f̄ᵢ₊₁)` in `R^{(k)}`. -/
def r4RuleFBar (i : Nat) : Rule Sym4 Nat where
  lhs := .app (.fBar i) []; rhs := .app (.f i) [.app (.fBar (i + 1)) []]; lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv
/-- Rule `ḡᵢ(x) → ḡᵢ₋₁(gᵢ(x))` in `R^{(k)}`. -/
def r4RuleGBar (i : Nat) : Rule Sym4 Nat where
  lhs := .app (.gBar i) [.var 0]; rhs := .app (.gBar (i - 1)) [.app (.g i) [.var 0]]; lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv ⊢; exact hv
/-- Indexed `4k`-rule orthogonal TRS `R^{(k)}` (Beckmann–Moser Eq. (5)). -/
def trsR4 (k : Nat) : TRS Sym4 Nat :=
  (List.range k).flatMap (fun j => [r4RuleF (j + 1), r4RuleG (j + 1), r4RuleFBar (j + 1), r4RuleGBar (j + 1)])
/-- Exact rule-membership characterization for `trsR4 k`. -/
theorem mem_trsR4_iff {k : Nat} {ρ : Rule Sym4 Nat} :
    ρ ∈ trsR4 k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧
      (ρ = r4RuleF i ∨ ρ = r4RuleG i ∨ ρ = r4RuleFBar i ∨ ρ = r4RuleGBar i) := by
  simp only [trsR4, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j + 1, by omega, by omega, h⟩,
    fun ⟨i, h1, h2, h⟩ => ⟨i - 1, by omega, by simpa [Nat.sub_add_cancel h1] using h⟩⟩
/-- Every `trsR4 k` has exactly `4 * k` rules and is orthogonal. -/
theorem trsR4_orthogonal (k : Nat) : (trsR4 k).length = 4 * k ∧ IsOrthogonal (trsR4 k) := by
  have hlen : (trsR4 k).length = 4 * k := by
    have : ∀ l : List Nat,
        (l.flatMap (fun j => [r4RuleF (j + 1), r4RuleG (j + 1), r4RuleFBar (j + 1), r4RuleGBar (j + 1)])).length =
        4 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
    rw [trsR4, this, List.length_range]
  refine ⟨hlen, isOrthogonal_of_shallow_distinct (fun ρ hρ => ?_) (fun ρ₁ h₁ ρ₂ h₂ hh => ?_)⟩
  · rcases mem_trsR4_iff.mp hρ with ⟨i, _, _, rfl | rfl | rfl | rfl⟩
    · exact ⟨.f i, Or.inr rfl⟩
    · exact ⟨.g i, Or.inr rfl⟩
    · exact ⟨.fBar i, Or.inl rfl⟩
    · exact ⟨.gBar i, Or.inr rfl⟩
  · rcases mem_trsR4_iff.mp h₁ with ⟨i, _, _, rfl | rfl | rfl | rfl⟩ <;>
    rcases mem_trsR4_iff.mp h₂ with ⟨j, _, _, rfl | rfl | rfl | rfl⟩ <;>
    simp [ruleHead, r4RuleF, r4RuleG, r4RuleFBar, r4RuleGBar, mkDupRule] at hh ⊢ <;> subst hh <;> rfl

/-- Peak term `S̄ᵢ = ḡᵢ(f̄ᵢ₊₁)` of size `2` for Proposition 21. -/
def prop21SBar (i : Nat) : Term Sym4 Nat := .app (.gBar i) [.app (.fBar (i + 1)) []]
/-- Left intermediate term `ḡᵢ₋₁(gᵢ(f̄ᵢ₊₁))` of size `3`. -/
def prop21ML (i : Nat) : Term Sym4 Nat := .app (.gBar (i - 1)) [.app (.g i) [.app (.fBar (i + 1)) []]]
/-- Right intermediate term `ḡᵢ(fᵢ₊₁(f̄ᵢ₊₂))` of size `3`. -/
def prop21MR (i : Nat) : Term Sym4 Nat := .app (.gBar i) [.app (.f (i + 1)) [.app (.fBar (i + 2)) []]]
/-- Valley term `T̄ᵢ = ḡᵢ₋₁(aᵢ(f̄ᵢ₊₁, f̄ᵢ₊₁))` of size `4`. -/
def prop21TBar (i : Nat) : Term Sym4 Nat :=
  .app (.gBar (i - 1)) [.app (.a i) [.app (.fBar (i + 1)) [], .app (.fBar (i + 1)) []]]
/-- Binary `aᵢ`-tree `a_i(a_{i+1}(…a_{i+d-1}(base)…))` for Proposition 21's normal form. -/
def buildA4 (base : Term Sym4 Nat) : Nat → Nat → Term Sym4 Nat
  | _, 0 => base | i, d + 1 => .app (.a i) [buildA4 base (i + 1) d, buildA4 base (i + 1) d]
/-- Unique normal form `rₖ = ḡ₀(a₁(a₂(…aₖ(f̄ₖ₊₁)…)))` of size `2^(k+1)` in `trsR4 k`. -/
def prop21NF (k : Nat) : Term Sym4 Nat := .app (.gBar 0) [buildA4 (.app (.fBar (k + 1)) []) 1 k]
/-- Exact size `|rₖ| = 2^(k+1)` of `prop21NF k`. -/
theorem prop21NF_size (k : Nat) : (prop21NF k).size = 2 ^ (k + 1) := by
  have hb : ∀ d i, (buildA4 (.app (.fBar (k + 1)) []) i d).size + 1 = 2 ^ (d + 1) := fun d => by
    induction d with
    | zero => intro _; rfl
    | succ m ih => intro i; have := ih (i + 1); simp only [buildA4, Term.size, Term.sizeList, Nat.pow_succ]; omega
  simp only [prop21NF, Term.size, Term.sizeList]; have := hb k 1; omega
/-- Concrete conversion `D̄ₖ : T̄_{k-rem} ↔* T̄ₖ` over `trsR4 k` (`rem < k`). -/
def prop21EqDerivFrom (k : Nat) : (rem : Nat) → (hr : rem < k) →
    EqDeriv (trsR4 k) (prop21TBar (k - rem)) (prop21TBar k)
  | 0, _ => .refl _
  | r + 1, hr =>
    let i := k - (r + 1)
    have hi : 1 ≤ i ∧ i + 1 ≤ k := by dsimp [i]; omega
    have h1 : TRSStep (trsR4 k) (prop21ML i) (prop21TBar i) :=
      trsStep_context (p := [0]) rfl (TRSStep.root (ρ := r4RuleG i)
        (mem_trsR4_iff.mpr ⟨i, hi.1, by omega, Or.inr (Or.inl rfl)⟩) (fun _ => .app (.fBar (i + 1)) []))
    have h2 : TRSStep (trsR4 k) (prop21SBar i) (prop21ML i) :=
      TRSStep.root (ρ := r4RuleGBar i)
        (mem_trsR4_iff.mpr ⟨i, hi.1, by omega, Or.inr (Or.inr (Or.inr rfl))⟩) (fun _ => .app (.fBar (i + 1)) [])
    have h3 : TRSStep (trsR4 k) (prop21SBar i) (prop21MR i) :=
      trsStep_context (p := [0]) rfl (TRSStep.root (ρ := r4RuleFBar (i + 1))
        (mem_trsR4_iff.mpr ⟨i + 1, by omega, hi.2, Or.inr (Or.inr (Or.inl rfl))⟩) (fun _ => .app (.fBar 0) []))
    have h4 : TRSStep (trsR4 k) (prop21MR i) (prop21TBar (k - r)) := by
      rw [show k - r = i + 1 by dsimp [i]; omega]; unfold prop21MR prop21TBar; rw [show i + 1 - 1 = i by omega]
      exact trsStep_context (p := [0]) rfl (TRSStep.root (ρ := r4RuleF (i + 1))
        (mem_trsR4_iff.mpr ⟨i + 1, by omega, hi.2, Or.inl rfl⟩) (fun _ => .app (.fBar (i + 2)) []))
    .bwd h1 (.bwd h2 (.fwd h3 (.fwd h4 (prop21EqDerivFrom k r (by omega)))))
/-- Full equational derivation `D̄ₖ : T̄₁ ↔* T̄ₖ` over `trsR4 k` (`1 ≤ k`). -/
def prop21EqDeriv (k : Nat) (hk : 1 ≤ k) : EqDeriv (trsR4 k) (prop21TBar 1) (prop21TBar k) :=
  castStartEq (by congr 1; omega) (prop21EqDerivFrom k (k - 1) (by omega))
private theorem prop21EqDerivFrom_prodSize (k : Nat) :
    ∀ (rem : Nat) (hr : rem < k), (prop21EqDerivFrom k rem hr).prodSize = 4 * 72 ^ rem
  | 0, _ => by simp [prop21EqDerivFrom, EqDeriv.prodSize, prop21TBar, Term.size, Term.sizeList]
  | r + 1, hr => by
    have ih := prop21EqDerivFrom_prodSize k r (by omega)
    have hT : (prop21TBar (k - (r + 1))).size = 4 := rfl; have hL : (prop21ML (k - (r + 1))).size = 3 := rfl
    have hS : (prop21SBar (k - (r + 1))).size = 2 := rfl; have hR : (prop21MR (k - (r + 1))).size = 3 := rfl
    simp only [prop21EqDerivFrom, EqDeriv.prodSize, hT, hL, hS, hR, ih, Nat.pow_succ]; omega

/-- **Repaired Proposition 21 (Beckmann–Moser 2024 — Sharpness of Theorem 22 on Indexed `R^{(k)}`):**
For every `k ≥ 1`, the `4k`-rule orthogonal TRS `R^{(k)}` admits a conversion `D̄ₖ : T̄₁ ↔* T̄ₖ`
with exact product size `∏ |aᵢ| = 4 · 72^(k-1)` whose every common reduct `b` equals `rₖ` of size
`|b| = 2^(k+1)`, yielding `∏ |aᵢ| ≤ |b|⁷` (matching Theorem 22 up to a fixed polynomial power). -/
theorem prop21_indexed_r4_sharp_product_lb (k : Nat) (hk : 1 ≤ k) :
    (trsR4 k).length = 4 * k ∧ IsOrthogonal (trsR4 k) ∧
    (prop21EqDeriv k hk).prodSize = 4 * 72 ^ (k - 1) ∧
    ∀ b, RedStar (TRSStep (trsR4 k)) (prop21TBar 1) b → RedStar (TRSStep (trsR4 k)) (prop21TBar k) b →
      b = prop21NF k ∧ b.size = 2 ^ (k + 1) ∧ (prop21EqDeriv k hk).prodSize ≤ b.size ^ 7 := by
  have hpr : (prop21EqDeriv k hk).prodSize = 4 * 72 ^ (k - 1) := by
    rw [prop21EqDeriv, castStartEq_prodSize]; exact prop21EqDerivFrom_prodSize k (k - 1) (by omega)
  let badG : Sym4 → Prop := fun s => match s with | .g i | .gBar i => 1 ≤ i ∧ i ≤ k | _ => False
  let badF : Sym4 → Prop := fun s => match s with | .f i | .fBar i => 1 ≤ i ∧ i ≤ k | _ => False
  have hbuild : ∀ (d i : Nat), 1 ≤ i → i + d = k + 1 →
      RedStar (TRSStep (trsR4 k)) (.app (.fBar i) []) (buildA4 (.app (.fBar (k + 1)) []) i d) := fun d => by
    induction d with
    | zero => intro i _ hi; have hEq : i = k + 1 := by omega
              subst hEq; exact RedStar.refl _
    | succ m ih =>
      intro i hi him
      exact RedStar.head (TRSStep.root (ρ := r4RuleFBar i)
          (mem_trsR4_iff.mpr ⟨i, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩) (fun _ => .app (.fBar 0) []))
        (RedStar.head (TRSStep.root (ρ := r4RuleF i)
          (mem_trsR4_iff.mpr ⟨i, by omega, by omega, Or.inl rfl⟩) (fun _ => .app (.fBar (i + 1)) []))
          (redStar_app2 (Sym4.a i) (ih (i + 1) (by omega) (by omega))))
  have hT1_NF : RedStar (TRSStep (trsR4 k)) (prop21TBar 1) (prop21NF k) := by
    rw [prop21TBar, show prop21NF k = .app (.gBar 0) [.app (.a 1) [buildA4 (.app (.fBar (k + 1)) []) 2 (k - 1),
        buildA4 (.app (.fBar (k + 1)) []) 2 (k - 1)]] by
      unfold prop21NF; conv_lhs => arg 2; arg 1; arg 3; rw [show k = (k - 1) + 1 by omega]
      rfl]
    exact redStar_app1 (Sym4.gBar 0) (redStar_app2 (Sym4.a 1) (hbuild (k - 1) 2 (by omega) (by omega)))
  have hno_rules : ∀ ρ ∈ trsR4 k, ¬ NoSymbol (fun s => badF s ∨ badG s) ρ.lhs := fun ρ hρ h => by
    rcases mem_trsR4_iff.mp hρ with ⟨i, h1, h2, rfl | rfl | rfl | rfl⟩ <;>
      (simp only [r4RuleF, r4RuleG, r4RuleFBar, r4RuleGBar, mkDupRule, NoSymbol] at h;
       exact h.1 (by simp [badF, badG, h1, h2]))
  have hno_NF : NoSymbol (fun s => badF s ∨ badG s) (prop21NF k) := by
    have hba : ∀ d i, NoSymbol (fun s => badF s ∨ badG s) (buildA4 (.app (.fBar (k + 1)) []) i d) := fun d => by
      induction d with
      | zero => intro _; exact noSymbol_app0 (by simp [badF, badG])
      | succ _ ih => intro i; exact noSymbol_app2 (by simp [badF, badG]) (ih (i + 1)) (ih (i + 1))
    exact noSymbol_app1 (by simp [badF, badG]) (hba k 1)
  refine ⟨(trsR4_orthogonal k).1, (trsR4_orthogonal k).2, hpr, fun b hb1 hbk => ?_⟩
  have hnoG_b : NoSymbol badG b := noSymbol_preserved_star (fun ρ hρ hlhs => by
    rcases mem_trsR4_iff.mp hρ with ⟨i, h1, h2, rfl | rfl | rfl | rfl⟩
    · exact noSymbol_app2 (by simp [badG]) (noSymbol_var 0) (noSymbol_var 0)
    · simp only [r4RuleG, mkDupRule, NoSymbol] at hlhs; exact False.elim (hlhs.1 ⟨h1, h2⟩)
    · exact noSymbol_app1 (by simp [badG]) (noSymbol_app0 (by simp [badG]))
    · simp only [r4RuleGBar, NoSymbol] at hlhs; exact False.elim (hlhs.1 ⟨h1, h2⟩)) hb1
    (noSymbol_app1 (by simp [badG]) (noSymbol_app2 (by simp [badG]) (noSymbol_app0 (by simp [badG]))
      (noSymbol_app0 (by simp [badG]))))
  have hnoF_b : NoSymbol badF b := noSymbol_preserved_star (fun ρ hρ hlhs => by
    rcases mem_trsR4_iff.mp hρ with ⟨i, h1, h2, rfl | rfl | rfl | rfl⟩
    · simp only [r4RuleF, mkDupRule, NoSymbol] at hlhs; exact False.elim (hlhs.1 ⟨h1, h2⟩)
    · exact noSymbol_app2 (by simp [badF]) (noSymbol_var 0) (noSymbol_var 0)
    · simp only [r4RuleFBar, NoSymbol] at hlhs; exact False.elim (hlhs.1 ⟨h1, h2⟩)
    · exact noSymbol_app1 (by simp [badF]) (noSymbol_app1 (by simp [badF]) (noSymbol_var 0))) hbk
    (noSymbol_app1 (by simp [badF]) (noSymbol_app2 (by simp [badF]) (noSymbol_app0 (by simp [badF]))
      (noSymbol_app0 (by simp [badF]))))
  have heq : b = prop21NF k := confluent_implies_un (huet80_orthogonal_confluent (trsR4_orthogonal k).2)
    b (prop21NF k) (isNormalForm_of_noSymbol hno_rules (noSymbol_or hnoF_b hnoG_b))
    (isNormalForm_of_noSymbol hno_rules hno_NF)
    (Conv.trans (Conv.symm (Conv.of_redStar hb1)) (Conv.of_redStar hT1_NF))
  have hsz : b.size = 2 ^ (k + 1) := heq ▸ prop21NF_size k
  have hbound : (prop21EqDeriv k hk).prodSize ≤ b.size ^ 7 := by
    rw [hpr, hsz, ← Nat.pow_mul]
    have h72 : 72 ^ (k - 1) ≤ 2 ^ (7 * (k - 1)) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by omega : 72 ≤ 2 ^ 7) (k - 1)
    have h4 : 4 * 2 ^ (7 * (k - 1)) ≤ 2 ^ ((k + 1) * 7) := by
      rw [show 4 * 2 ^ (7 * (k - 1)) = 2 ^ (2 + 7 * (k - 1)) by rw [Nat.pow_add]]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left 4 h72) h4
  exact ⟨heq, hsz, hbound⟩

end TRSLowerBounds

/-! ## Section 6: Proposition 23 — Exponential Confluence Lower Bound in Untyped `λ`-Calculus (`CR36`) -/

section LambdaLowerBound

open PNP.CR36UntypedLambdaCore
open PNP.CR36ChurchRosserAndNormalFormTheorem

/-- Body of `termB = λ x. h (g x) (g x)` (free variables `f = 0, g = 1, h = 2` at depth `0`). -/
def lamBodyB : LTerm := .app (.app (.var 3) (.app (.var 2) (.var 0))) (.app (.var 2) (.var 0))
/-- Body of `termC = λ y. h y y`. -/
def lamBodyC : LTerm := .app (.app (.var 3) (.var 0)) (.var 0)
/-- `termA = λ x. (λ y. h y y) (g x)` (size `11`). -/
def lamTermA : LTerm := .lam (.app (.lam (.app (.app (.var 4) (.var 0)) (.var 0))) (.app (.var 2) (.var 0)))
/-- `termB = λ x. h (g x) (g x)` (size `10`). -/
def lamTermB : LTerm := .lam lamBodyB
/-- `termC = λ y. h y y` (size `6`). -/
def lamTermC : LTerm := .lam lamBodyC
/-- Family `Tᵏ = A(A(…(A f)…))` of size `12k + 1`. -/
def lamT : Nat → LTerm | 0 => .var 0 | k + 1 => .app lamTermA (lamT k)
/-- Family `Uᵏ = B(B(…(B f)…))` of size `11k + 1`. -/
def lamU : Nat → LTerm | 0 => .var 0 | k + 1 => .app lamTermB (lamU k)
/-- Family `Vᵏ = C(g(C(g(…f…))))` of size `9k + 1`. -/
def lamV : Nat → LTerm | 0 => .var 0 | k + 1 => .app lamTermC (.app (.var 1) (lamV k))
/-- Unique normal form `Wᵏ` with `W⁰ = f`, `Wᵏ⁺¹ = h (g Wᵏ) (g Wᵏ)` and `|Wᵏ| + 7 = 8 · 2ᵏ`. -/
def lamW : Nat → LTerm
  | 0 => .var 0 | k + 1 => .app (.app (.var 2) (.app (.var 1) (lamW k))) (.app (.var 1) (lamW k))
/-- Exact size formulas for `lamT`, `lamU`, `lamV`, and `lamW`. -/
theorem lam_family_sizes (k : Nat) :
    termSize (lamT k) = 12 * k + 1 ∧ termSize (lamU k) = 11 * k + 1 ∧
    termSize (lamV k) = 9 * k + 1 ∧ termSize (lamW k) + 7 = 8 * 2 ^ k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    rcases ih with ⟨hT, hU, hV, hW⟩
    have hA : termSize lamTermA = 11 := rfl; have hB : termSize lamTermB = 10 := rfl
    have hC : termSize lamTermC = 6 := rfl
    exact ⟨by simp only [lamT, termSize, hT, hA]; omega, by simp only [lamU, termSize, hU, hB]; omega,
      by simp only [lamV, termSize, hV, hC]; omega, by simp only [lamW, termSize, Nat.pow_succ]; omega⟩

/-- Concrete sequential `β`-derivation tracking proof size `∑ termSize`. -/
inductive BetaSeqDeriv : LTerm → LTerm → Type where
  -- Zero-step `β`-derivation `t →⁰ t`.
  | refl (t : LTerm) : BetaSeqDeriv t t
  -- One `β`-step followed by a sequential `β`-derivation.
  | cons {s u t : LTerm} (h : BetaStep s u) (rest : BetaSeqDeriv u t) : BetaSeqDeriv s t
/-- Total syntactic size `∑ |tᵢ|` of a concrete `β`-derivation. -/
def BetaSeqDeriv.size : {s t : LTerm} → BetaSeqDeriv s t → Nat
  | _, _, .refl s => termSize s | s, _, .cons _ rest => termSize s + rest.size
/-- Tail syntactic size (excluding the starting term) of a concrete `β`-derivation. -/
def BetaSeqDeriv.tailSize : {s t : LTerm} → BetaSeqDeriv s t → Nat
  | _, _, .refl _ => 0 | _, _, .cons _ rest => rest.size
/-- Step count of a concrete `β`-derivation. -/
def BetaSeqDeriv.steps : {s t : LTerm} → BetaSeqDeriv s t → Nat
  | _, _, .refl _ => 0 | _, _, .cons _ rest => rest.steps + 1
/-- Embed a `BetaSeqDeriv` into `CR36UntypedLambdaCore.BetaStar`. -/
theorem BetaSeqDeriv.toBetaStar : {s t : LTerm} → BetaSeqDeriv s t → BetaStar s t
  | _, _, .refl t => .refl t | _, _, .cons h rest => .head h rest.toBetaStar

private def BetaSeqDeriv.cast {s₁ s₂ t₁ t₂ : LTerm} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (d : BetaSeqDeriv s₁ t₁) : BetaSeqDeriv s₂ t₂ := hs ▸ ht ▸ d
private theorem BetaSeqDeriv.cast_steps_size {s₁ s₂ t₁ t₂ : LTerm} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (d : BetaSeqDeriv s₁ t₁) : (d.cast hs ht).steps = d.steps ∧ (d.cast hs ht).size = d.size := by
  subst hs; subst ht; exact ⟨rfl, rfl⟩
private def BetaSeqDeriv.mapAppR (f : LTerm) :
    {s t : LTerm} → BetaSeqDeriv s t → BetaSeqDeriv (.app f s) (.app f t)
  | _, _, .refl _ => .refl _ | _, _, .cons h rest => .cons (.appR f h) (rest.mapAppR f)
private theorem BetaSeqDeriv.mapAppR_steps_size (f : LTerm) :
    ∀ {s t : LTerm} (d : BetaSeqDeriv s t),
      (d.mapAppR f).steps = d.steps ∧ (d.mapAppR f).size = d.size + (termSize f + 1) * (d.steps + 1)
  | _, _, .refl _ => by simp [BetaSeqDeriv.mapAppR, BetaSeqDeriv.steps, BetaSeqDeriv.size, termSize]; omega
  | _, _, .cons _ rest => by
    rcases rest.mapAppR_steps_size f with ⟨hs, hsz⟩
    exact ⟨by simp [BetaSeqDeriv.mapAppR, BetaSeqDeriv.steps, hs],
      by simp only [BetaSeqDeriv.mapAppR, BetaSeqDeriv.steps, BetaSeqDeriv.size, termSize, hsz, Nat.mul_succ]; omega⟩
private theorem betaStep_termA_termB : BetaStep lamTermA lamTermB := BetaStep.lam (BetaStep.beta _ _)
private theorem betaStep_app_termA (t : LTerm) :
    BetaStep (.app lamTermA t) (.app lamTermC (.app (.var 1) t)) :=
  (show subst0 (.app (.lam (.app (.app (.var 4) (.var 0)) (.var 0))) (.app (.var 2) (.var 0))) t =
    .app lamTermC (.app (.var 1) t) by simp [lamTermC, lamBodyC, subst0, subst, up, consSubst, ren]) ▸
    BetaStep.beta _ t
private theorem betaStep_app_termB (t : LTerm) :
    BetaStep (.app lamTermB t) (.app (.app (.var 2) (.app (.var 1) t)) (.app (.var 1) t)) :=
  (show subst0 lamBodyB t = .app (.app (.var 2) (.app (.var 1) t)) (.app (.var 1) t) by
    simp [lamBodyB, subst0, subst, consSubst]) ▸ BetaStep.beta _ t

/-- Concrete `k`-step `β`-derivation `Tᵏ →* Uᵏ`. -/
def lamDerivTU : (k : Nat) → BetaSeqDeriv (lamT k) (lamU k)
  | 0 => .refl _
  | k + 1 => (BetaSeqDeriv.cons (.appL (lamT k) betaStep_termA_termB)
      ((lamDerivTU k).mapAppR lamTermB)).cast (by simp [lamT]) (by simp [lamU])
/-- Concrete `k`-step `β`-derivation `Tᵏ →* Vᵏ`. -/
def lamDerivTV : (k : Nat) → BetaSeqDeriv (lamT k) (lamV k)
  | 0 => .refl _
  | k + 1 => (BetaSeqDeriv.cons (betaStep_app_termA (lamT k))
      (((lamDerivTV k).mapAppR (.var 1)).mapAppR lamTermC)).cast (by simp [lamT]) (by simp [lamV])
private theorem lamDeriv_exact_sizes (k : Nat) :
    (lamDerivTU k).steps = k ∧ 2 * (lamDerivTU k).size = 23 * k * k + 25 * k + 2 ∧
    (lamDerivTV k).steps = k ∧ 2 * (lamDerivTV k).size = 21 * k * k + 23 * k + 2 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    rcases ih with ⟨hsU, hszU, hsV, hszV⟩
    have hU := (lamDerivTU j).mapAppR_steps_size lamTermB
    have hV1 := (lamDerivTV j).mapAppR_steps_size (.var 1)
    have hV2 := ((lamDerivTV j).mapAppR (.var 1)).mapAppR_steps_size lamTermC
    have hB : termSize lamTermB = 10 := rfl; have hC : termSize lamTermC = 6 := rfl
    have hv1 : termSize (.var 1) = 1 := rfl
    have hcU := BetaSeqDeriv.cast_steps_size (s₂ := lamT (j + 1)) (t₂ := lamU (j + 1))
      (by simp [lamT]) (by simp [lamU])
      (BetaSeqDeriv.cons (.appL (lamT j) betaStep_termA_termB) ((lamDerivTU j).mapAppR lamTermB))
    have hcV := BetaSeqDeriv.cast_steps_size (s₂ := lamT (j + 1)) (t₂ := lamV (j + 1))
      (by simp [lamT]) (by simp [lamV])
      (BetaSeqDeriv.cons (betaStep_app_termA (lamT j)) (((lamDerivTV j).mapAppR (.var 1)).mapAppR lamTermC))
    simp only [lamDerivTU, lamDerivTV, hcU.1, hcU.2, hcV.1, hcV.2, BetaSeqDeriv.steps,
      BetaSeqDeriv.size, hU.1, hU.2, hV1.1, hV1.2, hV2.1, hV2.2, hsU, hsV, hB, hC, hv1]
    have hTa : termSize (.app lamTermA (lamT j)) = 12 * (j + 1) + 1 := (lam_family_sizes (j + 1)).1
    rw [hTa]; rw [Nat.mul_assoc 23 j j] at hszU; rw [Nat.mul_assoc 21 j j] at hszV
    refine ⟨trivial, ?_, trivial, ?_⟩ <;>
      (simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]; omega)
/-- Predicate stating that `t` contains no `λ`-abstraction anywhere. -/
def LamFree : LTerm → Prop | .var _ => True | .lam _ => False | .app t u => LamFree t ∧ LamFree u
/-- Predicate stating that every `λ`-abstraction in `t` has body syntactically equal to `body`. -/
def OnlyLam (body : LTerm) : LTerm → Prop
  | .var _ => True | .lam t => t = body | .app t u => OnlyLam body t ∧ OnlyLam body u
private theorem lamFree_isBetaNF : ∀ {t : LTerm}, LamFree t → IsBetaNF t
  | .var _, _, _, h => by cases h
  | .lam _, hf, _, _ => False.elim hf
  | .app _ _, ⟨ht, hu⟩, _, h => by
    cases h with
    | beta _ _ => exact False.elim ht
    | appL _ h1 => exact lamFree_isBetaNF ht _ h1
    | appR _ h2 => exact lamFree_isBetaNF hu _ h2
private theorem onlyLam_subst_of_lamFree {body : LTerm} :
    ∀ {t : LTerm}, LamFree t → ∀ {σ : Nat → LTerm}, (∀ n, OnlyLam body (σ n)) → OnlyLam body (subst σ t)
  | .var n, _, _, hσ => hσ n | .lam _, hf, _, _ => False.elim hf
  | .app _ _, ⟨h1, h2⟩, _, hσ => ⟨onlyLam_subst_of_lamFree h1 hσ, onlyLam_subst_of_lamFree h2 hσ⟩
private theorem onlyLam_preserved_step {body : LTerm} (hbf : LamFree body) :
    ∀ {s t : LTerm}, BetaStep s t → OnlyLam body s → OnlyLam body t
  | _, _, .beta _ _, ⟨hb, hu⟩ => by
    subst hb; exact onlyLam_subst_of_lamFree hbf (fun n => by cases n with | zero => exact hu | succ _ => trivial)
  | _, _, .lam h, hb => False.elim (lamFree_isBetaNF (hb ▸ hbf) _ h)
  | _, _, .appL _ h, ⟨h1, h2⟩ => ⟨onlyLam_preserved_step hbf h h1, h2⟩
  | _, _, .appR _ h, ⟨h1, h2⟩ => ⟨h1, onlyLam_preserved_step hbf h h2⟩
private theorem onlyLam_preserved_star {body : LTerm} (hbf : LamFree body) {s t : LTerm}
    (h : BetaStar s t) (hs : OnlyLam body s) : OnlyLam body t := by
  induction h with | refl => exact hs | head hstep _ ih => exact ih (onlyLam_preserved_step hbf hstep hs)
private theorem lamFree_of_onlyLam_ne {b₁ b₂ : LTerm} (hne : b₁ ≠ b₂) :
    ∀ {t : LTerm}, OnlyLam b₁ t → OnlyLam b₂ t → LamFree t
  | .var _, _, _ => trivial | .lam _, h1, h2 => hne (h1.symm.trans h2)
  | .app _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨lamFree_of_onlyLam_ne hne h1 h3, lamFree_of_onlyLam_ne hne h2 h4⟩

/-- **Proposition 23 (Beckmann–Moser 2024 — Exponential Confluence Lower Bound in Untyped
`λ`-Calculus):** Anchored on `CR36ChurchRosserAndNormalFormTheorem`, for every `k : Nat` the peak
`Uᵏ ←ᵏ Tᵏ →ᵏ Vᵏ` has exact peak size `‖Dₖ‖ = 22k² + 12k + 1` and endpoint product
`|Uᵏ| · |Vᵏ| = 99k² + 20k + 1`, yet EVERY common `β`-reduct `d` of `Uᵏ` and `Vᵏ` equals `Wᵏ`
with exact exponential size `termSize d + 7 = 8 · 2ᵏ`. -/
theorem prop23_lambda_exp_confluence_lb (k : Nat) :
    (lamDerivTU k).size + (lamDerivTV k).tailSize = 22 * k * k + 12 * k + 1 ∧
    termSize (lamU k) * termSize (lamV k) = 99 * k * k + 20 * k + 1 ∧
    BetaStar (lamT k) (lamU k) ∧ BetaStar (lamT k) (lamV k) ∧
    ∀ d, BetaStar (lamU k) d → BetaStar (lamV k) d → d = lamW k ∧ termSize d + 7 = 8 * 2 ^ k := by
  have hd := lamDeriv_exact_sizes k; have hsz := lam_family_sizes k
  have hpeak : (lamDerivTU k).size + (lamDerivTV k).tailSize = 22 * k * k + 12 * k + 1 := by
    have htail : ∀ {s t : LTerm} (d : BetaSeqDeriv s t), d.size = termSize s + d.tailSize := by
      intro s t d; cases d with | refl _ => simp [BetaSeqDeriv.size, BetaSeqDeriv.tailSize] | cons _ _ => rfl
    have := htail (lamDerivTV k); have := Nat.mul_assoc 23 k k
    have := Nat.mul_assoc 21 k k; have := Nat.mul_assoc 22 k k; omega
  have hprod : termSize (lamU k) * termSize (lamV k) = 99 * k * k + 20 * k + 1 := by
    rw [hsz.2.1, hsz.2.2.1]
    have h99 : (11 * k) * (9 * k) = 99 * k * k := by
      rw [Nat.mul_assoc 11, ← Nat.mul_assoc k 9 k, Nat.mul_comm k 9, Nat.mul_assoc 9, ← Nat.mul_assoc 11,
        ← Nat.mul_assoc 99]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hbfB : LamFree lamBodyB := by simp [lamBodyB, LamFree]
  have hbfC : LamFree lamBodyC := by simp [lamBodyC, LamFree]
  have hinv : ∀ m, OnlyLam lamBodyB (lamU m) ∧ OnlyLam lamBodyC (lamV m) ∧ LamFree (lamW m) := fun m => by
    induction m with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ _ ih => exact ⟨⟨rfl, ih.1⟩, ⟨rfl, trivial, ih.2.1⟩, ⟨⟨trivial, trivial, ih.2.2⟩, trivial, ih.2.2⟩⟩
  have hU_W : ∀ m, BetaStar (lamU m) (lamW m) := fun m => by
    induction m with
    | zero => exact .refl _
    | succ j ih =>
      exact .head (betaStep_app_termB (lamU j))
        (betaStar_app (betaStar_appR (.var 2) (betaStar_appR (.var 1) ih)) (betaStar_appR (.var 1) ih))
  refine ⟨hpeak, hprod, (lamDerivTU k).toBetaStar, (lamDerivTV k).toBetaStar, fun d hUd hVd => ?_⟩
  have hd_nf : IsBetaNF d := lamFree_isBetaNF (lamFree_of_onlyLam_ne (by decide : lamBodyB ≠ lamBodyC)
    (onlyLam_preserved_star hbfB hUd (hinv k).1) (onlyLam_preserved_star hbfC hVd (hinv k).2.1))
  have heq : d = lamW k := cr36_unique_normal_form_of_star hUd (hU_W k) hd_nf (lamFree_isBetaNF (hinv k).2.2)
  exact ⟨heq, heq ▸ hsz.2.2.2⟩

end LambdaLowerBound

end PNP.BeckmannMoser24CRAndLambdaLBTheorem
