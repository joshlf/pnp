/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AM01RecursiveTypesSyntaxCore

/-!
# Step-Indexed Semantic Model and Banach Fixpoint for Recursive Types

This module builds the step-indexed semantic model of iso-recursive types following
Andrew W. Appel and David McAllester, *"An indexed model of recursive types for foundational
proof-carrying code"*, *ACM Transactions on Programming Languages and Systems* **23**(5):657–683
(September 2001), `doi:10.1145/504709.504712`.

## Context and Prior Art

Appel and McAllester (2001) model types as downward-closed sets of `(k, v)` step-indexed value
approximations so that recursive type definitions `μX. τ`—including contravariant / negative
occurrences `μX. X → τ`—correspond to contractive operators on a complete ultrametric space of
semantic types and therefore possess unique fixed points by elementary strong induction on the
step index `k : ℕ`. Subsequent extensions include step-indexed logical relations for System F
and mutable references (Ahmed 2004, 2006; Dreyer–Ahmed–Birkedal 2011) and higher-order guarded
separation logics such as Iris (Jung et al., 2018), alongside Coq, Agda, and Lean mechanizations
of step-indexed semantic soundness.

## Contents

1. **Step-indexed semantic types (`SemTy`), approximation (`SemTyApprox`), and the later
   modality (`laterSemTy`, `▷`).** Downward-closed value predicates equipped with the step-indexed
   approximation equivalence `SemTyApprox n`, non-expansive and contractive operators, Heyting
   negation (`heytingNegSemTy`), and iso-recursive fold wrapping (`foldSemTy`).
2. **Banach step-indexed fixpoint (`fixSemTy`).** Unconditional existence (`fixSemTy_eq`),
   uniqueness (`fixSemTy_unique`), extensional congruence (`fixSemTy_congr`), and parametric
   non-expansiveness (`fixSemTy_nonExpansive_param`) proved directly by induction on the step
   index `k` with zero positivity assumptions.
3. **Expression closure (`ExprRel`) and evaluation frames (`EvalFrame`).** Step-indexed
   expression typing (`ExprRel T k e`), value/anti-step introduction lemmas, the general
   evaluation-frame bind lemma (`exprRel_bind`), and non-expansive semantic constructors for
   functions (`arrSemTy`), products (`prodSemTy`), and sums (`sumSemTy`).
4. **Semantic value interpretation (`valSem`) and semantic typing (`SemHasType`).** Structural
   interpretation `valSem τ ρ` handling `μX. τ` via `fixSemTy` with zero positivity restriction,
   full type renaming and substitution laws (`valSem_tyRen`, `valSem_tySubst`), the exact
   iso-recursive unfolding equation `valSem_mu_eq_subst0`, and semantic typing `SemHasType Γ e τ`.
-/

namespace PNP.AM01StepIndexedModelCore

open PNP.AM01RecursiveTypesSyntaxCore

/-! ## Section 1: Step-Indexed Semantic Types, Metric Approximation, and Later Modality -/

/-- A step-indexed semantic type: a family of predicates `pred k v` over step budgets `k : ℕ`
and expressions `v : RExpr` containing only canonical values (`isVal`) and closed downward in
the step index (`down`). -/
structure SemTy : Type where
  -- Membership of expression `v` at step-index approximation `k`.
  pred : Nat → RExpr → Prop
  -- Every semantic inhabitant at any step index is a canonical CBV value.
  isVal : ∀ {k v}, pred k v → IsVal v
  -- Downward closure in the step index: fewer remaining steps require less approximation.
  down : ∀ {k k' v}, k' ≤ k → pred k v → pred k' v

/-- Extensional equality of step-indexed semantic types. -/
theorem SemTy.ext {T₁ T₂ : SemTy} (h : ∀ k v, T₁.pred k v ↔ T₂.pred k v) : T₁ = T₂ := by
  cases T₁ with
  | mk p₁ _ _ =>
    cases T₂ with
    | mk p₂ _ _ =>
      have hp : p₁ = p₂ := funext fun k => funext fun v => propext (h k v)
      cases hp
      rfl

/-- `n`-step approximation equivalence between semantic types: `T₁` and `T₂` agree on all
step indices strictly below `n`. -/
def SemTyApprox (n : Nat) (T₁ T₂ : SemTy) : Prop :=
  ∀ j < n, ∀ v, T₁.pred j v ↔ T₂.pred j v

/-- Every two semantic types agree at approximation depth `0`. -/
theorem semTyApprox_zero (T₁ T₂ : SemTy) : SemTyApprox 0 T₁ T₂ :=
  fun _ hj _ => False.elim (Nat.not_lt_zero _ hj)

/-- Reflexivity of `SemTyApprox n`. -/
theorem semTyApprox_refl (n : Nat) (T : SemTy) : SemTyApprox n T T :=
  fun _ _ _ => Iff.rfl

/-- Symmetry of `SemTyApprox n`. -/
theorem semTyApprox_symm {n : Nat} {T₁ T₂ : SemTy} (h : SemTyApprox n T₁ T₂) :
    SemTyApprox n T₂ T₁ :=
  fun j hj v => (h j hj v).symm

/-- Transitivity of `SemTyApprox n`. -/
theorem semTyApprox_trans {n : Nat} {T₁ T₂ T₃ : SemTy}
    (h₁₂ : SemTyApprox n T₁ T₂) (h₂₃ : SemTyApprox n T₂ T₃) :
    SemTyApprox n T₁ T₃ :=
  fun j hj v => (h₁₂ j hj v).trans (h₂₃ j hj v)

/-- Monotonicity of `SemTyApprox` in the approximation depth. -/
theorem semTyApprox_mono {m n : Nat} {T₁ T₂ : SemTy}
    (hmn : m ≤ n) (h : SemTyApprox n T₁ T₂) : SemTyApprox m T₁ T₂ :=
  fun j hj v => h j (Nat.lt_of_lt_of_le hj hmn) v

/-- Two semantic types that agree at every finite approximation depth `n` are equal. -/
theorem semTy_eq_of_approx_all {T₁ T₂ : SemTy} (h : ∀ n, SemTyApprox n T₁ T₂) : T₁ = T₂ :=
  SemTy.ext fun k v => h (k + 1) k (Nat.lt_succ_self k) v

/-- Non-expansiveness of a unary operator on semantic types: agreement below `n` is preserved. -/
def NonExpansive (F : SemTy → SemTy) : Prop :=
  ∀ n T₁ T₂, SemTyApprox n T₁ T₂ → SemTyApprox n (F T₁) (F T₂)

/-- Strict contractiveness of a unary operator on semantic types (Appel–McAllester metric
contraction): agreement below `n` implies agreement below `n + 1`. -/
def Contractive (F : SemTy → SemTy) : Prop :=
  ∀ n T₁ T₂, SemTyApprox n T₁ T₂ → SemTyApprox (n + 1) (F T₁) (F T₂)

/-- Every contractive operator is non-expansive. -/
theorem nonExpansive_of_contractive {F : SemTy → SemTy} (hF : Contractive F) : NonExpansive F :=
  fun n T₁ T₂ h => semTyApprox_mono (Nat.le_succ n) (hF n T₁ T₂ h)

/-- Composing a contractive operator after a non-expansive operator is contractive. -/
theorem contractive_comp_nonExpansive {F G : SemTy → SemTy}
    (hF : Contractive F) (hG : NonExpansive G) : Contractive (fun T => F (G T)) :=
  fun n T₁ T₂ h => hF n (G T₁) (G T₂) (hG n T₁ T₂ h)

/-- Composing a non-expansive operator after a contractive operator is contractive. -/
theorem nonExpansive_comp_contractive {F G : SemTy → SemTy}
    (hF : NonExpansive F) (hG : Contractive G) : Contractive (fun T => F (G T)) :=
  fun n T₁ T₂ h => hF (n + 1) (G T₁) (G T₂) (hG n T₁ T₂ h)

/-- The empty semantic type `⊥`. -/
def botSemTy : SemTy where
  pred _ _ := False
  isVal h := False.elim h
  down _ h := False.elim h

/-- The universal value semantic type `⊤` containing every canonical value at every step. -/
def topSemTy : SemTy where
  pred _ v := IsVal v
  isVal h := h
  down _ h := h

/-- The semantic natural-number type containing natural-number literals at every step. -/
def natSemTy : SemTy where
  pred _ v := ∃ n : Nat, v = .natLit n
  isVal := fun ⟨n, hv⟩ => hv ▸ IsVal.natLit n
  down _ h := h

/-- The step-indexed later modality `▷ T` (`laterSemTy T`): at step `0` every canonical value
is admitted; at step `k + 1` membership requires `T` at every strictly smaller step `j < k + 1`
(equivalently, at step `k`). -/
def laterSemTy (T : SemTy) : SemTy where
  pred k v := IsVal v ∧ ∀ j < k, T.pred j v
  isVal h := h.1
  down hk h := ⟨h.1, fun j hj => h.2 j (Nat.lt_of_lt_of_le hj hk)⟩

/-- At step `0`, `laterSemTy T` accepts every canonical value. -/
theorem laterSemTy_zero_iff (T : SemTy) (v : RExpr) :
    (laterSemTy T).pred 0 v ↔ IsVal v :=
  ⟨fun h => h.1, fun hv => ⟨hv, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩⟩

/-- At step `k + 1`, `laterSemTy T` is equivalent to `T` at step `k`. -/
theorem laterSemTy_succ_iff (T : SemTy) (k : Nat) (v : RExpr) :
    (laterSemTy T).pred (k + 1) v ↔ T.pred k v := by
  constructor
  · intro h
    exact h.2 k (Nat.lt_succ_self k)
  · intro ht
    exact ⟨T.isVal ht, fun j hj => T.down (Nat.le_of_lt_succ hj) ht⟩

/-- The later modality `laterSemTy` is strictly contractive. -/
theorem laterSemTy_contractive : Contractive laterSemTy := by
  intro n T₁ T₂ happrox j hj v
  simp only [laterSemTy]
  constructor
  · intro ⟨hv, hbody⟩
    exact ⟨hv, fun m hm => (happrox m (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hj)) v).mp (hbody m hm)⟩
  · intro ⟨hv, hbody⟩
    exact ⟨hv, fun m hm => (happrox m (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hj)) v).mpr (hbody m hm)⟩

/-- Step-indexed intuitionistic (Heyting) negation on semantic types: downward-closed negation
used to exhibit the sharpness of contractiveness versus unguarded contravariant definitions. -/
def heytingNegSemTy (T : SemTy) : SemTy where
  pred k v := IsVal v ∧ ∀ j ≤ k, ¬ T.pred j v
  isVal h := h.1
  down hk h := ⟨h.1, fun j hj => h.2 j (Nat.le_trans hj hk)⟩

/-- Heyting negation is non-expansive. -/
theorem heytingNegSemTy_nonExpansive : NonExpansive heytingNegSemTy := by
  intro n T₁ T₂ happrox j hj v
  simp only [heytingNegSemTy]
  constructor
  · intro ⟨hv, hneg⟩
    refine ⟨hv, fun m hm h2 => hneg m hm ?_⟩
    exact (happrox m (Nat.lt_of_le_of_lt hm hj) v).mpr h2
  · intro ⟨hv, hneg⟩
    refine ⟨hv, fun m hm h1 => hneg m hm ?_⟩
    exact (happrox m (Nat.lt_of_le_of_lt hm hj) v).mp h1

/-- Iso-recursive fold wrapper on semantic types: `foldSemTy T` accepts `fold v'` whenever
`v'` belongs to `T` at the same step index. -/
def foldSemTy (T : SemTy) : SemTy where
  pred k v := ∃ v', v = .fold v' ∧ T.pred k v'
  isVal := fun ⟨_, hv, ht⟩ => hv ▸ IsVal.fold (T.isVal ht)
  down hk := fun ⟨v', hv, ht⟩ => ⟨v', hv, T.down hk ht⟩

/-- `foldSemTy` is non-expansive. -/
theorem foldSemTy_nonExpansive : NonExpansive foldSemTy := by
  intro n T₁ T₂ happrox j hj v
  simp only [foldSemTy]
  constructor
  · intro ⟨v', hv, ht⟩
    exact ⟨v', hv, (happrox j hj v').mp ht⟩
  · intro ⟨v', hv, ht⟩
    exact ⟨v', hv, (happrox j hj v').mpr ht⟩

/-! ## Section 2: Banach Step-Indexed Fixpoint (`fixSemTy`) -/

/-- `n`-fold iteration of an operator `F : SemTy → SemTy` starting from `botSemTy`. -/
def iterSemTy (F : SemTy → SemTy) : Nat → SemTy
  | 0 => botSemTy
  | n + 1 => F (iterSemTy F n)

/-- Cauchy stabilization for contractive operators: for `n ≤ m`, `F^n(⊥)` and `F^m(⊥)` agree
on all step indices `< n`. Proved unconditionally by induction on `n`. -/
theorem iterSemTy_approx_of_contractive {F : SemTy → SemTy} (hF : Contractive F) :
    ∀ n m, n ≤ m → SemTyApprox n (iterSemTy F n) (iterSemTy F m)
  | 0, _, _ => semTyApprox_zero _ _
  | n + 1, m, hnm => by
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero n hnm)
    | succ m' =>
      exact hF n (iterSemTy F n) (iterSemTy F m')
        (iterSemTy_approx_of_contractive hF n m' (Nat.le_of_succ_le_succ hnm))

/-- The Banach step-indexed fixed point `fixSemTy F hF` of any contractive operator `F`:
at step `k`, membership is read off from the `(k + 1)`-th approximant `iterSemTy F (k + 1)`. -/
def fixSemTy (F : SemTy → SemTy) (hF : Contractive F) : SemTy where
  pred k v := (iterSemTy F (k + 1)).pred k v
  isVal h := (iterSemTy F _).isVal h
  down {k k' v} hk h := by
    have hdown : (iterSemTy F (k + 1)).pred k' v := (iterSemTy F (k + 1)).down hk h
    have happrox := iterSemTy_approx_of_contractive hF (k' + 1) (k + 1) (Nat.succ_le_succ hk)
    exact (happrox k' (Nat.lt_succ_self k') v).mpr hdown

/-- For every `n`, `fixSemTy F hF` agrees with `iterSemTy F n` on all step indices `< n`. -/
theorem fixSemTy_approx_iter (F : SemTy → SemTy) (hF : Contractive F) (n : Nat) :
    SemTyApprox n (fixSemTy F hF) (iterSemTy F n) := by
  intro j hj v
  exact iterSemTy_approx_of_contractive hF (j + 1) n hj j (Nat.lt_succ_self j) v

/-- **Banach Fixed-Point Existence:** Every contractive operator `F : SemTy → SemTy` satisfies
`F (fixSemTy F hF) = fixSemTy F hF`. -/
theorem fixSemTy_eq (F : SemTy → SemTy) (hF : Contractive F) :
    F (fixSemTy F hF) = fixSemTy F hF := by
  apply SemTy.ext
  intro k v
  have hstep : SemTyApprox (k + 1) (F (fixSemTy F hF)) (iterSemTy F (k + 1)) :=
    hF k (fixSemTy F hF) (iterSemTy F k) (fixSemTy_approx_iter F hF k)
  exact hstep k (Nat.lt_succ_self k) v

/-- **Banach Fixed-Point Uniqueness:** Every fixed point `T` of a contractive operator `F`
equals `fixSemTy F hF`. -/
theorem fixSemTy_unique (F : SemTy → SemTy) (hF : Contractive F) {T : SemTy}
    (hfix : F T = T) : T = fixSemTy F hF := by
  apply semTy_eq_of_approx_all
  intro n
  induction n with
  | zero => exact semTyApprox_zero _ _
  | succ n ih =>
    have hstep := hF n T (fixSemTy F hF) ih
    rw [hfix, fixSemTy_eq F hF] at hstep
    exact hstep

/-- Pointwise equal contractive operators have identical Banach fixed points. -/
theorem fixSemTy_congr {F₁ F₂ : SemTy → SemTy}
    (hF₁ : Contractive F₁) (hF₂ : Contractive F₂)
    (heq : ∀ T, F₁ T = F₂ T) :
    fixSemTy F₁ hF₁ = fixSemTy F₂ hF₂ := by
  apply fixSemTy_unique F₂ hF₂
  rw [← heq (fixSemTy F₁ hF₁)]
  exact fixSemTy_eq F₁ hF₁

/-- Parametric non-expansiveness of `fixSemTy`: if a family of contractive operators `F x`
depends non-expansively on parameter `x` (with respect to an approximation family `Approx`),
then `x ↦ fixSemTy (F x) (hC x)` is also non-expansive. -/
theorem fixSemTy_nonExpansive_param {ι : Type _} (Approx : Nat → ι → ι → Prop)
    (hMono : ∀ {m n x y}, m ≤ n → Approx n x y → Approx m x y)
    (F : ι → SemTy → SemTy) (hC : ∀ x, Contractive (F x))
    (hStep : ∀ n x y T₁ T₂, Approx n x y → SemTyApprox n T₁ T₂ →
      SemTyApprox (n + 1) (F x T₁) (F y T₂))
    {n : Nat} {x y : ι} (hxy : Approx n x y) :
    SemTyApprox n (fixSemTy (F x) (hC x)) (fixSemTy (F y) (hC y)) := by
  have hIter : ∀ m ≤ n, SemTyApprox m (iterSemTy (F x) m) (iterSemTy (F y) m) := by
    intro m
    induction m with
    | zero => intro _; exact semTyApprox_zero _ _
    | succ m ih =>
      intro hm
      have hmle : m ≤ n := Nat.le_of_succ_le hm
      exact hStep m x y (iterSemTy (F x) m) (iterSemTy (F y) m) (hMono hmle hxy) (ih hmle)
  intro j hj v
  exact hIter (j + 1) hj j (Nat.lt_succ_self j) v

/-! ## Section 3: Step-Indexed Expression Closure, Frames, and Semantic Constructors -/

/-- Step-indexed expression closure `E⟦T⟧ k e`: for every step count `j ≤ k` and every
irreducible expression `e'` reached in `j` steps (`e ↦^j e'`), `e'` must be a canonical value
belonging to `T` at remaining budget `k - j`. -/
def ExprRel (T : SemTy) (k : Nat) (e : RExpr) : Prop :=
  ∀ j ≤ k, ∀ e', RStepN j e e' → Irreducible e' → T.pred (k - j) e'

/-- Any irreducible expression reached within budget `k` from `ExprRel T k e` is a value. -/
theorem exprRel_irreducible_isVal {T : SemTy} {k j : Nat} {e e' : RExpr}
    (he : ExprRel T k e) (hj : j ≤ k) (hrun : RStepN j e e') (hirr : Irreducible e') :
    IsVal e' :=
  T.isVal (he j hj e' hrun hirr)

/-- Downward closure of `ExprRel` in the step budget `k`. -/
theorem exprRel_down {T : SemTy} {k k' : Nat} {e : RExpr}
    (hk : k' ≤ k) (he : ExprRel T k e) : ExprRel T k' e := by
  intro j hj e' hrun hirr
  have ht := he j (Nat.le_trans hj hk) e' hrun hirr
  exact T.down (Nat.sub_le_sub_right hk j) ht

/-- `ExprRel` depends on `T` only up to step index `k` (i.e. `SemTyApprox (k + 1)`). -/
theorem exprRel_approx {T₁ T₂ : SemTy} {k : Nat} {e : RExpr}
    (happrox : SemTyApprox (k + 1) T₁ T₂) :
    ExprRel T₁ k e ↔ ExprRel T₂ k e := by
  constructor
  · intro h j hj e' hrun hirr
    exact (happrox (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j)) e').mp (h j hj e' hrun hirr)
  · intro h j hj e' hrun hirr
    exact (happrox (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j)) e').mpr (h j hj e' hrun hirr)

/-- Any canonical value in `T.pred k` satisfies `ExprRel T k`. -/
theorem exprRel_val {T : SemTy} {k : Nat} {v : RExpr} (ht : T.pred k v) : ExprRel T k v := by
  intro j _ e' hrun _
  rcases rstepN_val_inv (T.isVal ht) hrun with ⟨rfl, rfl⟩
  simpa using ht

/-- Forward preservation of `ExprRel` across one operational step, decrementing budget `k`. -/
theorem exprRel_step_forward {T : SemTy} {k : Nat} {e e₁ : RExpr}
    (hstep : RStep e e₁) (he : ExprRel T k e) :
    ∀ k' < k, ExprRel T k' e₁ := by
  intro k' hk' j hj e' hrun hirr
  have hle : j + 1 ≤ k := by omega
  have ht := he (j + 1) hle e' (RStepN.step hstep hrun) hirr
  have hsub : k' - j ≤ k - (j + 1) := by omega
  exact T.down hsub ht

/-- Backward preservation (anti-reduction) of `ExprRel` across one operational step:
if `e ↦ e₁` and `e₁` is semantically safe at every strictly smaller budget `k' < k`, then
`e` is semantically safe at budget `k`. -/
theorem exprRel_anti_step {T : SemTy} {k : Nat} {e e₁ : RExpr}
    (hstep : RStep e e₁) (hnext : ∀ k' < k, ExprRel T k' e₁) :
    ExprRel T k e := by
  intro j hj e' hrun hirr
  cases hrun with
  | refl _ =>
    exact False.elim (hirr e₁ hstep)
  | step hs hr =>
    cases rstep_det hstep hs
    rename_i j'
    have hkpos : k - 1 < k := by omega
    have hj' : j' ≤ k - 1 := by omega
    have ht := hnext (k - 1) hkpos j' hj' e' hr hirr
    have hsub : k - (j' + 1) = (k - 1) - j' := by omega
    rw [hsub]
    exact ht

/-- A one-hole CBV evaluation frame `K : RExpr → RExpr` that steps inside its hole whenever
the hole is not yet a value, and can only step inside the hole while the hole is non-value. -/
structure EvalFrame (K : RExpr → RExpr) : Prop where
  -- Congruence: stepping the hole steps the frame.
  cong : ∀ {a a'}, RStep a a' → RStep (K a) (K a')
  -- Inversion: while the hole is not a value, any step of `K a` comes from stepping `a`.
  inv : ∀ {a b}, ¬ IsVal a → RStep (K a) b → ∃ a', RStep a a' ∧ b = K a'

/-- General monadic bind / frame lemma for `ExprRel`: if `e ∈ E⟦T₁⟧ k` and plugging any
value `v ∈ T₁ (k - j)` into evaluation frame `K` yields `K v ∈ E⟦T₂⟧ (k - j)`, then
`K e ∈ E⟦T₂⟧ k`. Proved constructively using decidability of `IsVal`. -/
theorem exprRel_bind {K : RExpr → RExpr} {T₁ T₂ : SemTy} {k : Nat} {e : RExpr}
    (hK : EvalFrame K) (he : ExprRel T₁ k e)
    (hcont : ∀ j ≤ k, ∀ v, T₁.pred (k - j) v → ExprRel T₂ (k - j) (K v)) :
    ExprRel T₂ k (K e) := by
  intro j hj e' hrun hirr
  induction j generalizing k e with
  | zero =>
    cases hrun
    by_cases hv : IsVal e
    · have ht₁ : T₁.pred k e := by
        simpa using he 0 (Nat.zero_le k) e (RStepN.refl e) (isVal_irreducible hv)
      have hKv : ExprRel T₂ k (K e) := by
        simpa using hcont 0 (Nat.zero_le k) e (by simpa using ht₁)
      exact hKv 0 (Nat.zero_le k) (K e) (RStepN.refl (K e)) hirr
    · have hirr_e : Irreducible e := fun a' hstep => hirr (K a') (hK.cong hstep)
      have hv' : IsVal e := T₁.isVal (he 0 (Nat.zero_le k) e (RStepN.refl e) hirr_e)
      exact False.elim (hv hv')
  | succ j' ih =>
    by_cases hv : IsVal e
    · have ht₁ : T₁.pred k e := by
        simpa using he 0 (Nat.zero_le k) e (RStepN.refl e) (isVal_irreducible hv)
      have hKv : ExprRel T₂ k (K e) := by
        simpa using hcont 0 (Nat.zero_le k) e (by simpa using ht₁)
      exact hKv (j' + 1) hj e' hrun hirr
    · cases hrun with
      | step hs hr =>
        rcases hK.inv hv hs with ⟨a', hstep, rfl⟩
        have hklt : k - 1 < k := by omega
        have hj' : j' ≤ k - 1 := by omega
        have ha' : ExprRel T₁ (k - 1) a' := exprRel_step_forward hstep he (k - 1) hklt
        have hcont' : ∀ m ≤ k - 1, ∀ v, T₁.pred ((k - 1) - m) v →
            ExprRel T₂ ((k - 1) - m) (K v) := by
          intro m hm v htv
          have hm1 : m + 1 ≤ k := by omega
          have hsub : k - (m + 1) = (k - 1) - m := by omega
          rw [← hsub] at htv ⊢
          exact hcont (m + 1) hm1 v htv
        have hres := ih ha' hcont' hj' hr
        have hsub : k - (j' + 1) = (k - 1) - j' := by omega
        rw [hsub]
        exact hres

/-- Step-indexed semantic function space `T₁ → T₂`: canonical lambdas that map every
`j`-valid argument (`j ≤ k`) to a `j`-valid result expression under `ExprRel T₂ j`. -/
def arrSemTy (T₁ T₂ : SemTy) : SemTy where
  pred k v :=
    ∃ body, v = .lam body ∧ ∀ j ≤ k, ∀ arg, T₁.pred j arg → ExprRel T₂ j (subst0 arg body)
  isVal := fun ⟨body, hv, _⟩ => hv ▸ IsVal.lam body
  down hk := fun ⟨body, hv, hfn⟩ =>
    ⟨body, hv, fun j hj arg harg => hfn j (Nat.le_trans hj hk) arg harg⟩

/-- `arrSemTy` is non-expansive in both its contravariant domain and covariant codomain. -/
theorem arrSemTy_nonExpansive {n : Nat} {T₁ T₁' T₂ T₂' : SemTy}
    (h₁ : SemTyApprox n T₁ T₁') (h₂ : SemTyApprox n T₂ T₂') :
    SemTyApprox n (arrSemTy T₁ T₂) (arrSemTy T₁' T₂') := by
  intro k hk v
  simp only [arrSemTy]
  constructor
  · intro ⟨body, hv, hfn⟩
    refine ⟨body, hv, fun j hj arg harg' => ?_⟩
    have hjn : j < n := Nat.lt_of_le_of_lt hj hk
    have harg : T₁.pred j arg := (h₁ j hjn arg).mpr harg'
    have happrox₂ : SemTyApprox (j + 1) T₂ T₂' := semTyApprox_mono hjn h₂
    exact (exprRel_approx happrox₂).mp (hfn j hj arg harg)
  · intro ⟨body, hv, hfn⟩
    refine ⟨body, hv, fun j hj arg harg => ?_⟩
    have hjn : j < n := Nat.lt_of_le_of_lt hj hk
    have harg' : T₁'.pred j arg := (h₁ j hjn arg).mp harg
    have happrox₂ : SemTyApprox (j + 1) T₂ T₂' := semTyApprox_mono hjn h₂
    exact (exprRel_approx happrox₂).mpr (hfn j hj arg harg')

/-- Step-indexed semantic product type `T₁ × T₂`. -/
def prodSemTy (T₁ T₂ : SemTy) : SemTy where
  pred k v := ∃ v₁ v₂, v = .pair v₁ v₂ ∧ T₁.pred k v₁ ∧ T₂.pred k v₂
  isVal := fun ⟨_, _, hv, h₁, h₂⟩ => hv ▸ IsVal.pair (T₁.isVal h₁) (T₂.isVal h₂)
  down hk := fun ⟨v₁, v₂, hv, h₁, h₂⟩ => ⟨v₁, v₂, hv, T₁.down hk h₁, T₂.down hk h₂⟩

/-- `prodSemTy` is non-expansive in both components. -/
theorem prodSemTy_nonExpansive {n : Nat} {T₁ T₁' T₂ T₂' : SemTy}
    (h₁ : SemTyApprox n T₁ T₁') (h₂ : SemTyApprox n T₂ T₂') :
    SemTyApprox n (prodSemTy T₁ T₂) (prodSemTy T₁' T₂') := by
  intro k hk v
  simp only [prodSemTy]
  constructor
  · intro ⟨v₁, v₂, hv, ht₁, ht₂⟩
    exact ⟨v₁, v₂, hv, (h₁ k hk v₁).mp ht₁, (h₂ k hk v₂).mp ht₂⟩
  · intro ⟨v₁, v₂, hv, ht₁, ht₂⟩
    exact ⟨v₁, v₂, hv, (h₁ k hk v₁).mpr ht₁, (h₂ k hk v₂).mpr ht₂⟩

/-- Step-indexed semantic sum type `T₁ + T₂`. -/
def sumSemTy (T₁ T₂ : SemTy) : SemTy where
  pred k v :=
    (∃ v₁, v = .inl v₁ ∧ T₁.pred k v₁) ∨ (∃ v₂, v = .inr v₂ ∧ T₂.pred k v₂)
  isVal
    | Or.inl ⟨_, hv, h₁⟩ => hv ▸ IsVal.inl (T₁.isVal h₁)
    | Or.inr ⟨_, hv, h₂⟩ => hv ▸ IsVal.inr (T₂.isVal h₂)
  down hk
    | Or.inl ⟨v₁, hv, h₁⟩ => Or.inl ⟨v₁, hv, T₁.down hk h₁⟩
    | Or.inr ⟨v₂, hv, h₂⟩ => Or.inr ⟨v₂, hv, T₂.down hk h₂⟩

/-- `sumSemTy` is non-expansive in both summands. -/
theorem sumSemTy_nonExpansive {n : Nat} {T₁ T₁' T₂ T₂' : SemTy}
    (h₁ : SemTyApprox n T₁ T₁') (h₂ : SemTyApprox n T₂ T₂') :
    SemTyApprox n (sumSemTy T₁ T₂) (sumSemTy T₁' T₂') := by
  intro k hk v
  simp only [sumSemTy]
  constructor
  · intro h
    cases h with
    | inl h =>
      rcases h with ⟨v₁, hv, ht₁⟩
      exact Or.inl ⟨v₁, hv, (h₁ k hk v₁).mp ht₁⟩
    | inr h =>
      rcases h with ⟨v₂, hv, ht₂⟩
      exact Or.inr ⟨v₂, hv, (h₂ k hk v₂).mp ht₂⟩
  · intro h
    cases h with
    | inl h =>
      rcases h with ⟨v₁, hv, ht₁⟩
      exact Or.inl ⟨v₁, hv, (h₁ k hk v₁).mpr ht₁⟩
    | inr h =>
      rcases h with ⟨v₂, hv, ht₂⟩
      exact Or.inr ⟨v₂, hv, (h₂ k hk v₂).mpr ht₂⟩

/-! ## Section 4: Semantic Value Interpretation `V⟦τ⟧ ρ` and Semantic Typing -/

/-- Type-variable environment assigning a step-indexed `SemTy` to each de Bruijn type variable. -/
abbrev TyEnv := Nat → SemTy

/-- Default empty type-variable environment mapping every type variable to `botSemTy`. -/
def emptyTyEnv : TyEnv :=
  fun _ => botSemTy

/-- Pointwise `n`-step approximation between type-variable environments. -/
def EnvApprox (n : Nat) (ρ₁ ρ₂ : TyEnv) : Prop :=
  ∀ i, SemTyApprox n (ρ₁ i) (ρ₂ i)

/-- Monotonicity of `EnvApprox` in the approximation depth. -/
theorem envApprox_mono {m n : Nat} {ρ₁ ρ₂ : TyEnv} (hmn : m ≤ n) (h : EnvApprox n ρ₁ ρ₂) :
    EnvApprox m ρ₁ ρ₂ :=
  fun i => semTyApprox_mono hmn (h i)

/-- Extend a type-variable environment with `T` at de Bruijn type variable `0`. -/
def extendEnv (T : SemTy) (ρ : TyEnv) : TyEnv :=
  substCons T ρ

/-- `extendEnv` preserves `n`-step approximation. -/
theorem envApprox_extendEnv {n : Nat} {T₁ T₂ : SemTy} {ρ₁ ρ₂ : TyEnv}
    (hT : SemTyApprox n T₁ T₂) (hρ : EnvApprox n ρ₁ ρ₂) :
    EnvApprox n (extendEnv T₁ ρ₁) (extendEnv T₂ ρ₂) := by
  intro i
  cases i with
  | zero => exact hT
  | succ m => exact hρ m

/-- Bundled structural interpretation of `RTy` together with its non-expansiveness proof.
Every recursive type `μX. τ` is interpreted by the Banach fixed point of the contractive
operator `T ↦ foldSemTy (laterSemTy (V⟦τ⟧ (extendEnv T ρ)))`, requiring zero syntactic
positivity conditions on `X` inside `τ`. -/
def semTyInterp : RTy → { f : TyEnv → SemTy // ∀ n ρ₁ ρ₂, EnvApprox n ρ₁ ρ₂ → SemTyApprox n (f ρ₁) (f ρ₂) }
  | .tvar i =>
    ⟨fun ρ => ρ i, fun _ _ _ hρ => hρ i⟩
  | .nat =>
    ⟨fun _ => natSemTy, fun n _ _ _ => semTyApprox_refl n natSemTy⟩
  | .arr τ₁ τ₂ =>
    let ⟨f₁, hf₁⟩ := semTyInterp τ₁
    let ⟨f₂, hf₂⟩ := semTyInterp τ₂
    ⟨fun ρ => arrSemTy (f₁ ρ) (f₂ ρ),
      fun n ρ₁ ρ₂ hρ => arrSemTy_nonExpansive (hf₁ n ρ₁ ρ₂ hρ) (hf₂ n ρ₁ ρ₂ hρ)⟩
  | .prod τ₁ τ₂ =>
    let ⟨f₁, hf₁⟩ := semTyInterp τ₁
    let ⟨f₂, hf₂⟩ := semTyInterp τ₂
    ⟨fun ρ => prodSemTy (f₁ ρ) (f₂ ρ),
      fun n ρ₁ ρ₂ hρ => prodSemTy_nonExpansive (hf₁ n ρ₁ ρ₂ hρ) (hf₂ n ρ₁ ρ₂ hρ)⟩
  | .sum τ₁ τ₂ =>
    let ⟨f₁, hf₁⟩ := semTyInterp τ₁
    let ⟨f₂, hf₂⟩ := semTyInterp τ₂
    ⟨fun ρ => sumSemTy (f₁ ρ) (f₂ ρ),
      fun n ρ₁ ρ₂ hρ => sumSemTy_nonExpansive (hf₁ n ρ₁ ρ₂ hρ) (hf₂ n ρ₁ ρ₂ hρ)⟩
  | .mu τ =>
    let ⟨fBody, hfBody⟩ := semTyInterp τ
    let F : TyEnv → SemTy → SemTy := fun ρ T => foldSemTy (laterSemTy (fBody (extendEnv T ρ)))
    let hC : ∀ ρ, Contractive (F ρ) := fun ρ n _ _ hT =>
      foldSemTy_nonExpansive (n + 1) _ _
        (laterSemTy_contractive n _ _
          (hfBody n _ _ (envApprox_extendEnv hT (fun i => semTyApprox_refl n (ρ i)))))
    let hStep : ∀ n ρ₁ ρ₂ T₁ T₂, EnvApprox n ρ₁ ρ₂ → SemTyApprox n T₁ T₂ →
        SemTyApprox (n + 1) (F ρ₁ T₁) (F ρ₂ T₂) := fun n _ _ _ _ hρ hT =>
      foldSemTy_nonExpansive (n + 1) _ _
        (laterSemTy_contractive n _ _ (hfBody n _ _ (envApprox_extendEnv hT hρ)))
    ⟨fun ρ => fixSemTy (F ρ) (hC ρ),
      fun _ _ _ hρ => fixSemTy_nonExpansive_param EnvApprox envApprox_mono F hC hStep hρ⟩

/-- The step-indexed semantic value interpretation `V⟦τ⟧ ρ : SemTy` of syntactic type `τ`. -/
def valSem (τ : RTy) (ρ : TyEnv) : SemTy :=
  (semTyInterp τ).val ρ

/-- `valSem τ` is non-expansive in the type-variable environment `ρ`. -/
theorem valSem_nonExpansive (τ : RTy) {n : Nat} {ρ₁ ρ₂ : TyEnv} (hρ : EnvApprox n ρ₁ ρ₂) :
    SemTyApprox n (valSem τ ρ₁) (valSem τ ρ₂) :=
  (semTyInterp τ).property n ρ₁ ρ₂ hρ

/-- Value interpretation of a type variable. -/
@[simp] theorem valSem_tvar (i : Nat) (ρ : TyEnv) : valSem (.tvar i) ρ = ρ i := rfl

/-- Value interpretation of `nat`. -/
@[simp] theorem valSem_nat (ρ : TyEnv) : valSem .nat ρ = natSemTy := rfl

/-- Value interpretation of a function type. -/
@[simp] theorem valSem_arr (τ₁ τ₂ : RTy) (ρ : TyEnv) :
    valSem (.arr τ₁ τ₂) ρ = arrSemTy (valSem τ₁ ρ) (valSem τ₂ ρ) := rfl

/-- Value interpretation of a product type. -/
@[simp] theorem valSem_prod (τ₁ τ₂ : RTy) (ρ : TyEnv) :
    valSem (.prod τ₁ τ₂) ρ = prodSemTy (valSem τ₁ ρ) (valSem τ₂ ρ) := rfl

/-- Value interpretation of a sum type. -/
@[simp] theorem valSem_sum (τ₁ τ₂ : RTy) (ρ : TyEnv) :
    valSem (.sum τ₁ τ₂) ρ = sumSemTy (valSem τ₁ ρ) (valSem τ₂ ρ) := rfl

/-- Contractive operator underlying the recursive type `μX. τ` in environment `ρ`. -/
def muOp (τ : RTy) (ρ : TyEnv) (T : SemTy) : SemTy :=
  foldSemTy (laterSemTy (valSem τ (extendEnv T ρ)))

/-- `muOp τ ρ` is strictly contractive for every type `τ` (including contravariant `τ`). -/
theorem muOp_contractive (τ : RTy) (ρ : TyEnv) : Contractive (muOp τ ρ) := by
  intro n T₁ T₂ hT
  exact foldSemTy_nonExpansive (n + 1) _ _
    (laterSemTy_contractive n _ _
      (valSem_nonExpansive τ (envApprox_extendEnv hT (fun i => semTyApprox_refl n (ρ i)))))

/-- `valSem (.mu τ) ρ` equals the Banach fixed point of `muOp τ ρ`. -/
theorem valSem_mu_eq_fix (τ : RTy) (ρ : TyEnv) :
    valSem (.mu τ) ρ = fixSemTy (muOp τ ρ) (muOp_contractive τ ρ) :=
  fixSemTy_congr (muOp_contractive τ ρ) (muOp_contractive τ ρ) (fun _ => rfl)

/-- Fixed-point unfolding law for `valSem (.mu τ) ρ`. -/
theorem valSem_mu_unfold (τ : RTy) (ρ : TyEnv) :
    valSem (.mu τ) ρ = foldSemTy (laterSemTy (valSem τ (extendEnv (valSem (.mu τ) ρ) ρ))) := by
  rw [valSem_mu_eq_fix τ ρ]
  exact (fixSemTy_eq (muOp τ ρ) (muOp_contractive τ ρ)).symm

/-- Semantic type renaming lemma: `V⟦tyRen ξ τ⟧ ρ = V⟦τ⟧ (ρ ∘ ξ)`. -/
theorem valSem_tyRen : ∀ (τ : RTy) (ξ : Nat → Nat) (ρ : TyEnv),
    valSem (tyRen ξ τ) ρ = valSem τ (fun i => ρ (ξ i))
  | .tvar _, _, _ => rfl
  | .nat, _, _ => rfl
  | .arr τ₁ τ₂, ξ, ρ => by
    simp only [tyRen, valSem_arr]
    rw [valSem_tyRen τ₁ ξ ρ, valSem_tyRen τ₂ ξ ρ]
  | .prod τ₁ τ₂, ξ, ρ => by
    simp only [tyRen, valSem_prod]
    rw [valSem_tyRen τ₁ ξ ρ, valSem_tyRen τ₂ ξ ρ]
  | .sum τ₁ τ₂, ξ, ρ => by
    simp only [tyRen, valSem_sum]
    rw [valSem_tyRen τ₁ ξ ρ, valSem_tyRen τ₂ ξ ρ]
  | .mu τ, ξ, ρ => by
    simp only [tyRen]
    rw [valSem_mu_eq_fix, valSem_mu_eq_fix]
    apply fixSemTy_congr
    intro T
    unfold muOp
    rw [valSem_tyRen τ (upRen ξ) (extendEnv T ρ)]
    have henv : (fun i => extendEnv T ρ (upRen ξ i)) = extendEnv T (fun i => ρ (ξ i)) := by
      funext i
      cases i <;> rfl
    rw [henv]

/-- Semantic type substitution lemma: `V⟦tySubst σ τ⟧ ρ = V⟦τ⟧ (fun i => V⟦σ i⟧ ρ)`. -/
theorem valSem_tySubst : ∀ (τ : RTy) (σ : Nat → RTy) (ρ : TyEnv),
    valSem (tySubst σ τ) ρ = valSem τ (fun i => valSem (σ i) ρ)
  | .tvar _, _, _ => rfl
  | .nat, _, _ => rfl
  | .arr τ₁ τ₂, σ, ρ => by
    simp only [tySubst, valSem_arr]
    rw [valSem_tySubst τ₁ σ ρ, valSem_tySubst τ₂ σ ρ]
  | .prod τ₁ τ₂, σ, ρ => by
    simp only [tySubst, valSem_prod]
    rw [valSem_tySubst τ₁ σ ρ, valSem_tySubst τ₂ σ ρ]
  | .sum τ₁ τ₂, σ, ρ => by
    simp only [tySubst, valSem_sum]
    rw [valSem_tySubst τ₁ σ ρ, valSem_tySubst τ₂ σ ρ]
  | .mu τ, σ, ρ => by
    simp only [tySubst]
    rw [valSem_mu_eq_fix, valSem_mu_eq_fix]
    apply fixSemTy_congr
    intro T
    unfold muOp
    rw [valSem_tySubst τ (upTySubst σ) (extendEnv T ρ)]
    have henv : (fun i => valSem (upTySubst σ i) (extendEnv T ρ)) =
        extendEnv T (fun i => valSem (σ i) ρ) := by
      funext i
      cases i with
      | zero => rfl
      | succ n =>
        simp only [upTySubst, extendEnv, substCons]
        rw [valSem_tyRen]
        rfl
    rw [henv]

/-- **Iso-Recursive Semantic Unfolding Equation:**
`V⟦μX. τ⟧ ρ = foldSemTy (laterSemTy (V⟦τ[X := μX. τ]⟧ ρ))`.
Every folded value in `V⟦μX. τ⟧ ρ` at step `k` unwraps to a value in `V⟦τ[X := μX. τ]⟧ ρ`
at every strictly smaller step `j < k`. -/
theorem valSem_mu_eq_subst0 (τ : RTy) (ρ : TyEnv) :
    valSem (.mu τ) ρ = foldSemTy (laterSemTy (valSem (tySubst0 (.mu τ) τ) ρ)) := by
  rw [valSem_mu_unfold τ ρ]
  unfold tySubst0
  rw [valSem_tySubst τ (substCons (.mu τ) .tvar) ρ]
  have henv : (fun i => valSem (substCons (.mu τ) .tvar i) ρ) =
      extendEnv (valSem (.mu τ) ρ) ρ := by
    funext i
    cases i <;> rfl
  rw [henv]

/-- Step-indexed semantic context satisfaction `G⟦Γ⟧ ρ k γ`: every variable `i` bound to `τ`
in `Γ` is mapped by substitution `γ` to a value in `V⟦τ⟧ ρ` at step `k`. -/
def CtxRel (Γ : TyCtx) (ρ : TyEnv) (k : Nat) (γ : Nat → RExpr) : Prop :=
  ∀ i τ, Γ[i]? = some τ → (valSem τ ρ).pred k (γ i)

/-- Every substitution satisfies the empty typing context. -/
theorem ctxRel_nil (ρ : TyEnv) (k : Nat) (γ : Nat → RExpr) : CtxRel [] ρ k γ := by
  intro i τ h
  cases h

/-- Downward closure of `CtxRel` in the step index `k`. -/
theorem ctxRel_down {Γ : TyCtx} {ρ : TyEnv} {k k' : Nat} {γ : Nat → RExpr}
    (hk : k' ≤ k) (hγ : CtxRel Γ ρ k γ) : CtxRel Γ ρ k' γ :=
  fun i τ hget => (valSem τ ρ).down hk (hγ i τ hget)

/-- Extending a valid substitution with a `k`-valid value satisfies the extended context. -/
theorem ctxRel_cons {Γ : TyCtx} {ρ : TyEnv} {k : Nat} {γ : Nat → RExpr} {τ : RTy} {v : RExpr}
    (hv : (valSem τ ρ).pred k v) (hγ : CtxRel Γ ρ k γ) :
    CtxRel (τ :: Γ) ρ k (substCons v γ) := by
  intro i τ' hget
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact hv
  | succ n =>
    simp only [List.getElem?_cons_succ] at hget
    exact hγ n τ' hget

/-- **Step-Indexed Semantic Typing (`SemHasType Γ e τ`, written `Γ ⊨ e : τ`):**
For every type-variable environment `ρ`, step budget `k`, and closing substitution `γ`
satisfying `Γ` at step `k`, the closed expression `exprSubst γ e` belongs to `E⟦V⟦τ⟧ ρ⟧ k`. -/
def SemHasType (Γ : TyCtx) (e : RExpr) (τ : RTy) : Prop :=
  ∀ (ρ : TyEnv) (k : Nat) (γ : Nat → RExpr),
    CtxRel Γ ρ k γ → ExprRel (valSem τ ρ) k (exprSubst γ e)

/-- Specialization of `SemHasType` to closed terms (`Γ = []`): `e` satisfies `E⟦V⟦τ⟧ ρ⟧ k`
for every environment `ρ` and every step budget `k : ℕ`. -/
theorem semHasType_closed {e : RExpr} {τ : RTy} (h : SemHasType [] e τ) :
    ∀ (ρ : TyEnv) (k : Nat), ExprRel (valSem τ ρ) k e := by
  intro ρ k
  have hsub := h ρ k RExpr.var (ctxRel_nil ρ k RExpr.var)
  rw [exprSubst_var] at hsub
  exact hsub

end PNP.AM01StepIndexedModelCore
