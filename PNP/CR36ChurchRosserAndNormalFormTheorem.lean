/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR36ParallelReductionDiamondCore

/-!
# Church–Rosser Theorem (1936), Unique Normal Forms, Consistency, and Normal-Order Normalization

This module proves the flagship theorems of Alonzo Church and J. Barkley Rosser, *"Some properties
of conversion"*, *Transactions of the American Mathematical Society* **39**(3):472–482 (May 1936),
`doi:10.1090/s0002-9947-1936-1501858-0`, together with the Curry–Feys–Takahashi Standardization
and Leftmost-Outermost Normalization Theorem, the Weak vs. Strong Normalization Separation, and
kernel-verified concrete witnesses.

## Contents

1. **Flagship Theorem 1 — Church–Rosser Theorem for `β` and `β-η` (1936):**
   - `cr36_church_rosser_beta`: `BetaConv s t → ∃ u, BetaStar s u ∧ BetaStar t u` (plus
     `Confluent BetaStep` and `ChurchRosser BetaStep`).
   - `cr36_church_rosser_beta_eta`: `BetaEtaConv s t → ∃ u, BetaEtaStar s u ∧ BetaEtaStar t u`
     (plus `Confluent BetaEtaStep` and `ChurchRosser BetaEtaStep`).
2. **Flagship Theorem 2 — Uniqueness of Normal Forms & Consistency of Untyped `λ`-Calculus:**
   - `cr36_unique_normal_form` and `cr36_unique_normal_form_of_star`: every `λ`-term has at most
     one `β`-normal form.
   - `cr36_unique_beta_eta_normal_form`: every `λ`-term has at most one `β-η`-normal form.
   - `cr36_lambda_consistency`: non-triviality / equational consistency of the untyped
     `λ`-calculus: `¬ BetaConv churchTrue churchFalse` (`K ≠_β KI`),
     `¬ BetaEtaConv churchTrue churchFalse` (`K ≠_{βη} KI`), pairwise `β`-distinctness of all
     Church numerals (`m ≠ n → ¬ BetaConv (churchNum m) (churchNum n)`), and pairwise
     `β-η`-distinctness of all Church numerals (`m ≠ n → ¬ BetaEtaConv (churchNum m) (churchNum n)`).
3. **Flagship Theorem 3 — Church–Rosser Second Theorem (Leftmost-Outermost / Normal-Order
   Standardization & Normalization) and Weak vs. Strong Normalization Separation:**
   - `WeakHeadStep`, `HeadStep`, `NormOrderStep` (leftmost-outermost reduction), `StdStar`
     (standard reduction sequences), Takahashi's postponement & standardization proof
     (`betaStar_to_stdStar`), and **`cr36_normal_order_normalization`**: if a term `t` converts
     to a `β`-normal form `n`, then deterministic normal-order reduction reaches `n`
     (`NormOrderStar t n`).
   - **Weak vs. Strong Normalization Separation (`weak_vs_strong_normalization_separation`):**
     `(λ x. y) Ω` (`constOmega`) reduces in one leftmost-outermost step to normal form `y`, while
     rightmost / call-by-value reduction `RightmostStep` loops forever on `constOmega` and never
     reaches a normal form.
4. **Kernel-Verified Concrete Witnesses (`cr36_concrete_witnesses`):**
   - Executable deterministic normal-order reducer `normOrderStepFn` / `evalNormOrder` with
     soundness proof (`evalNormOrder_sound`).
   - Kernel-checked `rfl`/`decide` witnesses for `completeDev`, `completeDevBetaEta`, Church
     addition `2 + 3 = 5`, Church multiplication `2 * 3 = 6`, `K` vs. `KI` normal forms, and
     one-step leftmost-outermost evaluation of `(λ x. y) Ω`.
-/

namespace PNP.CR36ChurchRosserAndNormalFormTheorem

open PNP.CR36UntypedLambdaCore
open PNP.CR36ParallelReductionDiamondCore

/-! ## Section 1: Flagship Theorem 1 — Church–Rosser Theorem for `β` and `β-η` (1936) -/

/-- **Flagship Theorem 1a (Church–Rosser Theorem for `β`-Conversion, 1936):**
If two untyped `λ`-terms `s` and `t` are `β`-convertible (`BetaConv s t`), then they possess a
common multi-step `β`-reduct `u` (`BetaStar s u ∧ BetaStar t u`). -/
theorem cr36_church_rosser_beta {s t : LTerm} (h : BetaConv s t) :
    ∃ u, BetaStar s u ∧ BetaStar t u :=
  (confluent_iff_churchRosser.mp betaStep_confluent) s t h

/-- Full Church–Rosser and confluence package for `β`-reduction. -/
theorem cr36_beta_confluence_and_cr :
    Confluent BetaStep ∧ ChurchRosser BetaStep :=
  ⟨betaStep_confluent, confluent_iff_churchRosser.mp betaStep_confluent⟩

/-- **Flagship Theorem 1b (Church–Rosser Theorem for `β-η`-Conversion):**
If two untyped `λ`-terms `s` and `t` are `β-η`-convertible (`BetaEtaConv s t`), then they possess
a common multi-step `β-η`-reduct `u` (`BetaEtaStar s u ∧ BetaEtaStar t u`). -/
theorem cr36_church_rosser_beta_eta {s t : LTerm} (h : BetaEtaConv s t) :
    ∃ u, BetaEtaStar s u ∧ BetaEtaStar t u :=
  (confluent_iff_churchRosser.mp betaEtaStep_confluent) s t h

/-- Full Church–Rosser and confluence package for combined `β-η`-reduction. -/
theorem cr36_beta_eta_confluence_and_cr :
    Confluent BetaEtaStep ∧ ChurchRosser BetaEtaStep :=
  ⟨betaEtaStep_confluent, confluent_iff_churchRosser.mp betaEtaStep_confluent⟩

/-! ## Section 2: Flagship Theorem 2 — Unique Normal Forms & Consistency of `λ`-Calculus -/

/-- **Flagship Theorem 2a (Uniqueness of `β`-Normal Forms):**
Any two `β`-convertible `β`-normal forms are syntactically identical. -/
theorem cr36_unique_normal_form {n₁ n₂ : LTerm}
    (hconv : BetaConv n₁ n₂) (hn1 : IsBetaNF n₁) (hn2 : IsBetaNF n₂) : n₁ = n₂ :=
  normalForm_unique_of_confluent betaStep_confluent hconv hn1 hn2

/-- Every `λ`-term reduces under `BetaStar` to at most one `β`-normal form. -/
theorem cr36_unique_normal_form_of_star {t n₁ n₂ : LTerm}
    (h1 : BetaStar t n₁) (h2 : BetaStar t n₂) (hn1 : IsBetaNF n₁) (hn2 : IsBetaNF n₂) :
    n₁ = n₂ :=
  cr36_unique_normal_form (.trans (.symm h1.toEquivClos) h2.toEquivClos) hn1 hn2

/-- **Uniqueness of `β-η`-Normal Forms (`cr36_unique_beta_eta_normal_form`):**
Any two `β-η`-convertible `β-η`-normal forms are syntactically identical. -/
theorem cr36_unique_beta_eta_normal_form {n₁ n₂ : LTerm}
    (hconv : BetaEtaConv n₁ n₂) (hn1 : IsBetaEtaNF n₁) (hn2 : IsBetaEtaNF n₂) : n₁ = n₂ :=
  normalForm_unique_of_confluent betaEtaStep_confluent hconv hn1 hn2

/-- Every `λ`-term reduces under `BetaEtaStar` to at most one `β-η`-normal form. -/
theorem cr36_unique_beta_eta_normal_form_of_star {t n₁ n₂ : LTerm}
    (h1 : BetaEtaStar t n₁) (h2 : BetaEtaStar t n₂)
    (hn1 : IsBetaEtaNF n₁) (hn2 : IsBetaEtaNF n₂) : n₁ = n₂ :=
  cr36_unique_beta_eta_normal_form (.trans (.symm h1.toEquivClos) h2.toEquivClos) hn1 hn2

/-- Canonical `β-η`-normal form of the Church numeral `churchNum n`: `combI` for `n = 1`
(since `λ f. λ x. f x →_η λ f. f`), and `churchNum n` itself for all `n ≠ 1`. -/
def churchNumBetaEtaNF : Nat → LTerm
  | 1 => combI
  | n => churchNum n

/-- Every Church numeral `churchNum n` reduces under `BetaEtaStar` to `churchNumBetaEtaNF n`. -/
theorem churchNum_betaEtaStar_nf (n : Nat) :
    BetaEtaStar (churchNum n) (churchNumBetaEtaNF n) := by
  cases n with
  | zero => exact .refl (churchNum 0)
  | succ k =>
    cases k with
    | zero => exact .single (.eta churchNum_one_etaStep_combI)
    | succ m => exact .refl (churchNum (m + 2))

/-- `churchNumBetaEtaNF n` is a `β-η`-normal form for every natural number `n`. -/
theorem churchNumBetaEtaNF_isBetaEtaNF (n : Nat) : IsBetaEtaNF (churchNumBetaEtaNF n) := by
  cases n with
  | zero => exact churchNum_zero_isBetaEtaNF
  | succ k =>
    cases k with
    | zero => exact combI_isBetaEtaNF
    | succ m => exact churchNum_succ_succ_isBetaEtaNF m

/-- `churchNumBetaEtaNF` is injective on `Nat`. -/
theorem churchNumBetaEtaNF_inj {m n : Nat}
    (h : churchNumBetaEtaNF m = churchNumBetaEtaNF n) : m = n := by
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => simp [churchNumBetaEtaNF, churchNum, combI] at h
      | succ j => exact churchNum_inj h
  | succ k =>
    cases k with
    | zero =>
      cases n with
      | zero => simp [churchNumBetaEtaNF, churchNum, combI] at h
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ j => simp [churchNumBetaEtaNF, churchNum, combI] at h
    | succ i =>
      cases n with
      | zero => exact churchNum_inj h
      | succ k' =>
        cases k' with
        | zero => simp [churchNumBetaEtaNF, churchNum, combI] at h
        | succ j => exact churchNum_inj h

/-- `K` (`churchTrue`) and `KI` (`churchFalse`) are not `β`-convertible. -/
theorem churchTrue_not_betaConv_churchFalse : ¬ BetaConv churchTrue churchFalse := by
  intro h
  exact churchTrue_ne_churchFalse
    (cr36_unique_normal_form h churchTrue_isBetaNF churchFalse_isBetaNF)

/-- `K` (`churchTrue`) and `KI` (`churchFalse`) are not `β-η`-convertible. -/
theorem churchTrue_not_betaEtaConv_churchFalse : ¬ BetaEtaConv churchTrue churchFalse := by
  intro h
  exact churchTrue_ne_churchFalse
    (cr36_unique_beta_eta_normal_form h churchTrue_isBetaEtaNF churchFalse_isBetaEtaNF)

/-- Distinct Church numerals are never `β`-convertible. -/
theorem churchNum_not_betaConv_of_ne {m n : Nat} (hne : m ≠ n) :
    ¬ BetaConv (churchNum m) (churchNum n) := by
  intro h
  exact hne (churchNum_inj (cr36_unique_normal_form h (churchNum_isBetaNF m) (churchNum_isBetaNF n)))

/-- Distinct Church numerals are never `β-η`-convertible. -/
theorem churchNum_not_betaEtaConv_of_ne {m n : Nat} (hne : m ≠ n) :
    ¬ BetaEtaConv (churchNum m) (churchNum n) := by
  intro h
  have hconv : BetaEtaConv (churchNumBetaEtaNF m) (churchNumBetaEtaNF n) :=
    .trans (.symm (churchNum_betaEtaStar_nf m).toEquivClos)
      (.trans h (churchNum_betaEtaStar_nf n).toEquivClos)
  have heq := cr36_unique_beta_eta_normal_form hconv
    (churchNumBetaEtaNF_isBetaEtaNF m) (churchNumBetaEtaNF_isBetaEtaNF n)
  exact hne (churchNumBetaEtaNF_inj heq)

/-- **Flagship Theorem 2b (Consistency of Untyped `λ`-Calculus, 1936):**
The equational theories of `β`-conversion and `β-η`-conversion are consistent (non-trivial):
`K ≠_β KI`, `K ≠_{βη} KI`, and Church numerals are pairwise distinct under both `β`-conversion
and `β-η`-conversion. -/
theorem cr36_lambda_consistency :
    ¬ BetaConv churchTrue churchFalse ∧
    ¬ BetaEtaConv churchTrue churchFalse ∧
    (∀ m n : Nat, m ≠ n → ¬ BetaConv (churchNum m) (churchNum n)) ∧
    (∀ m n : Nat, m ≠ n → ¬ BetaEtaConv (churchNum m) (churchNum n)) :=
  ⟨churchTrue_not_betaConv_churchFalse,
   churchTrue_not_betaEtaConv_churchFalse,
   fun _ _ => churchNum_not_betaConv_of_ne,
   fun _ _ => churchNum_not_betaEtaConv_of_ne⟩

/-! ## Section 3: Church–Rosser Second Theorem (Normal-Order Normalization) & Weak vs. Strong
Normalization Separation -/

/-- Weak head `β`-reduction (`→_wh`): contracts the leftmost-outermost `β`-redex outside all
`λ`-abstractions. -/
inductive WeakHeadStep : LTerm → LTerm → Prop where
  -- Root `β`-contraction.
  | beta (t u : LTerm) : WeakHeadStep (.app (.lam t) u) (subst0 t u)
  -- Weak head reduction in the function position of an application.
  | appL {t t' : LTerm} (u : LTerm) : WeakHeadStep t t' → WeakHeadStep (.app t u) (.app t' u)

/-- Multi-step weak head reduction (`→*_wh`). -/
abbrev WeakHeadStar : LTerm → LTerm → Prop := ReflTrans WeakHeadStep

/-- Full head `β`-reduction (`→_h`): contracts the unique head redex of a term (also under
outer `λ`-abstractions). -/
inductive HeadStep : LTerm → LTerm → Prop where
  -- Root `β`-contraction.
  | beta (t u : LTerm) : HeadStep (.app (.lam t) u) (subst0 t u)
  -- Head reduction under a `λ`-abstraction.
  | lam {t t' : LTerm} : HeadStep t t' → HeadStep (.lam t) (.lam t')
  -- Head reduction in the function position of an application when the function is not a `λ`.
  | appL {t t' : LTerm} (u : LTerm) :
      isLam t = false → HeadStep t t' → HeadStep (.app t u) (.app t' u)

/-- Multi-step head reduction (`→*_h`). -/
abbrev HeadStar : LTerm → LTerm → Prop := ReflTrans HeadStep

/-- Deterministic leftmost-outermost (normal-order) one-step `β`-reduction (`→_no`). -/
inductive NormOrderStep : LTerm → LTerm → Prop where
  -- Contract a root `β`-redex immediately.
  | beta (t u : LTerm) : NormOrderStep (.app (.lam t) u) (subst0 t u)
  -- Reduce inside a `λ`-abstraction body.
  | lam {t t' : LTerm} : NormOrderStep t t' → NormOrderStep (.lam t) (.lam t')
  -- Reduce the function position of a non-redex application first.
  | appL {t t' : LTerm} (u : LTerm) :
      isLam t = false → NormOrderStep t t' → NormOrderStep (.app t u) (.app t' u)
  -- Once the function position is a non-`λ` `β`-normal form, reduce the argument position.
  | appR {t u u' : LTerm} :
      isLam t = false → IsBetaNF t → NormOrderStep u u' → NormOrderStep (.app t u) (.app t u')

/-- Multi-step normal-order (leftmost-outermost) reduction (`→*_no`). -/
abbrev NormOrderStar : LTerm → LTerm → Prop := ReflTrans NormOrderStep

/-- Standard reduction sequences (`StdStar`, Takahashi 1995, §2.3): head reductions followed by
structural recursion inside subterms. -/
inductive StdStar : LTerm → LTerm → Prop where
  -- Reflexivity on variables.
  | var (n : Nat) : StdStar (.var n) (.var n)
  -- Standard reduction inside a `λ`-abstraction.
  | lam {t t' : LTerm} : StdStar t t' → StdStar (.lam t) (.lam t')
  -- Standard reduction of both components of an application.
  | app {t t' u u' : LTerm} : StdStar t t' → StdStar u u' → StdStar (.app t u) (.app t' u')
  -- Prepend a single head reduction step to a standard reduction sequence.
  | head {t u v : LTerm} : HeadStep t u → StdStar u v → StdStar t v

/-- `WeakHeadStep` never starts from a `λ`-abstraction. -/
theorem weakHeadStep_isLam_false {t t' : LTerm} (h : WeakHeadStep t t') : isLam t = false := by
  cases h <;> rfl

/-- `WeakHeadStep` is preserved by arbitrary simultaneous substitutions. -/
theorem weakHeadStep_subst (σ : Nat → LTerm) {t t' : LTerm} (h : WeakHeadStep t t') :
    WeakHeadStep (subst σ t) (subst σ t') := by
  induction h generalizing σ with
  | beta a b =>
    simp only [subst]
    rw [subst_subst0]
    exact .beta _ _
  | appL u _ ih => exact .appL _ (ih σ)

/-- `WeakHeadStar` is preserved by arbitrary simultaneous substitutions. -/
theorem weakHeadStar_subst (σ : Nat → LTerm) {t t' : LTerm} (h : WeakHeadStar t t') :
    WeakHeadStar (subst σ t) (subst σ t') :=
  h.map (subst σ) (fun _ _ => weakHeadStep_subst σ)

/-- `WeakHeadStar` is preserved by single `β`-substitution in the body position. -/
theorem weakHeadStar_subst0_left {t t' : LTerm} (u : LTerm) (h : WeakHeadStar t t') :
    WeakHeadStar (subst0 t u) (subst0 t' u) :=
  weakHeadStar_subst (consSubst u LTerm.var) h

/-- `WeakHeadStar` lifts to the left argument of `app` unconditionally. -/
theorem weakHeadStar_appL (u : LTerm) {t t' : LTerm} (h : WeakHeadStar t t') :
    WeakHeadStar (.app t u) (.app t' u) :=
  h.map (fun x => LTerm.app x u) (fun _ _ => WeakHeadStep.appL u)

/-- Every `WeakHeadStep` is a `HeadStep`. -/
theorem weakHeadStep_to_headStep {t t' : LTerm} (h : WeakHeadStep t t') : HeadStep t t' := by
  induction h with
  | beta a b => exact .beta a b
  | appL u h1 ih => exact .appL u (weakHeadStep_isLam_false h1) ih

/-- Every `WeakHeadStar` is a `HeadStar`. -/
theorem weakHeadStar_to_headStar {t t' : LTerm} (h : WeakHeadStar t t') : HeadStar t t' :=
  h.mono (fun _ _ => weakHeadStep_to_headStep)

/-- Any `HeadStep` starting from a non-`λ` term is in fact a `WeakHeadStep`. -/
theorem headStep_to_weakHeadStep_of_nonLam {t t' : LTerm}
    (hnl : isLam t = false) (h : HeadStep t t') : WeakHeadStep t t' := by
  induction h with
  | beta a b => exact .beta a b
  | lam _ => simp [isLam] at hnl
  | appL u hnl' _ ih => exact .appL u (ih hnl')

/-- Congruence of `HeadStar` under `lam`. -/
theorem headStar_lam {t t' : LTerm} (h : HeadStar t t') : HeadStar (.lam t) (.lam t') :=
  h.map LTerm.lam (fun _ _ => HeadStep.lam)

/-- Every `HeadStep` is a `NormOrderStep`. -/
theorem headStep_to_normOrderStep {t t' : LTerm} (h : HeadStep t t') : NormOrderStep t t' := by
  induction h with
  | beta a b => exact .beta a b
  | lam _ ih => exact .lam ih
  | appL u hnl _ ih => exact .appL u hnl ih

/-- Every `NormOrderStep` is a `BetaStep`. -/
theorem normOrderStep_to_betaStep {t t' : LTerm} (h : NormOrderStep t t') : BetaStep t t' := by
  induction h with
  | beta a b => exact .beta a b
  | lam _ ih => exact .lam ih
  | appL u _ _ ih => exact .appL u ih
  | appR _ _ _ ih => exact .appR _ ih

/-- Every `NormOrderStar` is a `BetaStar`. -/
theorem normOrderStar_to_betaStar {t t' : LTerm} (h : NormOrderStar t t') : BetaStar t t' :=
  h.mono (fun _ _ => normOrderStep_to_betaStep)

/-- `NormOrderStep` is strictly deterministic (functional): every term has at most one
normal-order reduct. -/
theorem normOrderStep_deterministic {t u₁ u₂ : LTerm}
    (h1 : NormOrderStep t u₁) (h2 : NormOrderStep t u₂) : u₁ = u₂ := by
  induction h1 generalizing u₂ with
  | beta a b =>
    cases h2 with
    | beta _ _ => rfl
    | appL _ hnl _ => simp [isLam] at hnl
    | appR hnl _ _ => simp [isLam] at hnl
  | lam _ ih =>
    cases h2 with
    | lam h2' => exact congrArg LTerm.lam (ih h2')
  | appL u _ h1' ih =>
    cases h2 with
    | beta _ _ => simp [isLam] at *
    | appL _ _ h2' => exact congrArg (fun x => LTerm.app x u) (ih h2')
    | appR _ hnf _ => exact False.elim (hnf _ (normOrderStep_to_betaStep h1'))
  | appR _ hnf h1' ih =>
    cases h2 with
    | beta _ _ => simp [isLam] at *
    | appL _ _ h2' => exact False.elim (hnf _ (normOrderStep_to_betaStep h2'))
    | appR _ _ h2' => exact congrArg (LTerm.app _) (ih h2')

/-- Congruence of `NormOrderStar` under `lam`. -/
theorem normOrderStar_lam {t t' : LTerm} (h : NormOrderStar t t') :
    NormOrderStar (.lam t) (.lam t') :=
  h.map LTerm.lam (fun _ _ => NormOrderStep.lam)

/-- `NormOrderStep` never turns a `λ`-abstraction into a non-`λ` term. -/
theorem normOrderStep_nonLam_back {t t' : LTerm}
    (h : NormOrderStep t t') (hnl : isLam t' = false) : isLam t = false := by
  cases h with
  | lam _ => simp [isLam] at hnl
  | beta _ _ => rfl
  | appL _ _ _ => rfl
  | appR _ _ _ => rfl

/-- `NormOrderStar` never turns a `λ`-abstraction into a non-`λ` term. -/
theorem normOrderStar_nonLam_back {t t' : LTerm}
    (h : NormOrderStar t t') (hnl : isLam t' = false) : isLam t = false := by
  induction h with
  | refl _ => exact hnl
  | head hs _ ih => exact normOrderStep_nonLam_back hs (ih hnl)

/-- `NormOrderStar` lifts to the left argument of `app` whenever the target is not a `λ`. -/
theorem normOrderStar_appL (u : LTerm) {t t' : LTerm}
    (h : NormOrderStar t t') (hnl : isLam t' = false) :
    NormOrderStar (.app t u) (.app t' u) := by
  induction h with
  | refl x => exact ReflTrans.refl (LTerm.app x u)
  | @head a b c hstep hrest ih =>
    have hnl_a : isLam a = false :=
      normOrderStep_nonLam_back hstep (normOrderStar_nonLam_back hrest hnl)
    exact .head (.appL u hnl_a hstep) (ih hnl)

/-- `NormOrderStar` lifts to the right argument of `app` when the function is a non-`λ` normal
form. -/
theorem normOrderStar_appR {t u u' : LTerm}
    (hnl : isLam t = false) (hnf : IsBetaNF t) (h : NormOrderStar u u') :
    NormOrderStar (.app t u) (.app t u') :=
  h.map (LTerm.app t) (fun _ _ hs => NormOrderStep.appR hnl hnf hs)

/-- `StdStar` is reflexive on every `λ`-term. -/
theorem stdStar_refl (t : LTerm) : StdStar t t := by
  induction t with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | app _ _ iht ihu => exact .app iht ihu

/-- Prepending a multi-step `HeadStar` preserves `StdStar`. -/
theorem headStar_stdStar_trans {s t u : LTerm} (h1 : HeadStar s t) (h2 : StdStar t u) :
    StdStar s u := by
  induction h1 with
  | refl _ => exact h2
  | head hstep _ ih => exact .head hstep (ih h2)

/-- Parallel reduction to a variable `.var k` can always be realized by pure weak head steps. -/
theorem parBeta_var_inv {s w : LTerm} (h : ParBeta s w) :
    ∀ k, w = .var k → WeakHeadStar s (.var k) := by
  induction h with
  | var n =>
    intro k heq
    injection heq with hnk
    subst hnk
    exact ReflTrans.refl (LTerm.var n)
  | lam _ => intro _ heq; cases heq
  | app _ _ => intro _ heq; cases heq
  | @beta a a' b b' ha hb iha ihb =>
    intro k heq
    cases a' with
    | lam _ => simp [subst0, subst] at heq
    | app _ _ => simp [subst0, subst] at heq
    | var m =>
      cases m with
      | zero =>
        simp only [subst0, subst, consSubst] at heq
        have haStar : WeakHeadStar a (.var 0) := iha 0 rfl
        have hbStar : WeakHeadStar b (.var k) := ihb k heq
        have hsub : WeakHeadStar (subst0 a b) b := weakHeadStar_subst0_left b haStar
        exact .head (.beta a b) (hsub.trans hbStar)
      | succ m' =>
        simp only [subst0, subst, consSubst, LTerm.var.injEq] at heq
        subst heq
        have haStar : WeakHeadStar a (.var (m' + 1)) := iha (m' + 1) rfl
        have hsub : WeakHeadStar (subst0 a b) (.var m') := weakHeadStar_subst0_left b haStar
        exact .head (.beta a b) hsub

/-- Parallel reduction to a `λ`-abstraction factors into weak head steps to a `λ` followed by a
parallel reduction of its body. -/
theorem parBeta_lam_inv {s w : LTerm} (h : ParBeta s w) :
    ∀ t0, w = .lam t0 → ∃ s0, WeakHeadStar s (.lam s0) ∧ ParBeta s0 t0 := by
  induction h with
  | var _ => intro _ heq; cases heq
  | lam hbody =>
    intro t0 heq
    injection heq with hEq
    subst hEq
    exact ⟨_, .refl _, hbody⟩
  | app _ _ => intro _ heq; cases heq
  | @beta a a' b b' ha hb iha ihb =>
    intro t0 heq
    cases a' with
    | app _ _ => simp [subst0, subst] at heq
    | var m =>
      cases m with
      | zero =>
        simp only [subst0, subst, consSubst] at heq
        have haStar : WeakHeadStar a (.var 0) := parBeta_var_inv ha 0 rfl
        have hsub : WeakHeadStar (subst0 a b) b := weakHeadStar_subst0_left b haStar
        obtain ⟨s0, hbStar, hs0⟩ := ihb t0 heq
        exact ⟨s0, .head (.beta a b) (hsub.trans hbStar), hs0⟩
      | succ _ => simp [subst0, subst, consSubst] at heq
    | lam c' =>
      simp only [subst0, subst, LTerm.lam.injEq] at heq
      obtain ⟨a0, haStar, ha0⟩ := iha c' rfl
      have hsub : WeakHeadStar (subst0 a b) (.lam (subst (up (consSubst b LTerm.var)) a0)) :=
        weakHeadStar_subst0_left b haStar
      refine ⟨subst (up (consSubst b LTerm.var)) a0, .head (.beta a b) hsub, ?_⟩
      rw [← heq]
      apply parBeta_subst ha0
      apply parBeta_up
      intro n
      cases n with
      | zero => exact hb
      | succ m => exact .var m

/-- Parallel reduction to an application factors into weak head steps to an application followed
by parallel reductions of both components. -/
theorem parBeta_app_inv {s w : LTerm} (h : ParBeta s w) :
    ∀ t1 t2, w = .app t1 t2 →
      ∃ s1 s2, WeakHeadStar s (.app s1 s2) ∧ ParBeta s1 t1 ∧ ParBeta s2 t2 := by
  induction h with
  | var _ => intro _ _ heq; cases heq
  | lam _ => intro _ _ heq; cases heq
  | app h1 h2 =>
    intro t1 t2 heq
    injection heq with h1eq h2eq
    subst h1eq; subst h2eq
    exact ⟨_, _, .refl _, h1, h2⟩
  | @beta a a' b b' ha hb iha ihb =>
    intro t1 t2 heq
    cases a' with
    | lam _ => simp [subst0, subst] at heq
    | var m =>
      cases m with
      | zero =>
        simp only [subst0, subst, consSubst] at heq
        have haStar : WeakHeadStar a (.var 0) := parBeta_var_inv ha 0 rfl
        have hsub : WeakHeadStar (subst0 a b) b := weakHeadStar_subst0_left b haStar
        obtain ⟨s1, s2, hbStar, hs1, hs2⟩ := ihb t1 t2 heq
        exact ⟨s1, s2, .head (.beta a b) (hsub.trans hbStar), hs1, hs2⟩
      | succ _ => simp [subst0, subst, consSubst] at heq
    | app c1' c2' =>
      simp only [subst0, subst, LTerm.app.injEq] at heq
      obtain ⟨c1, c2, haStar, hc1, hc2⟩ := iha c1' c2' rfl
      have hsub : WeakHeadStar (subst0 a b) (.app (subst0 c1 b) (subst0 c2 b)) :=
        weakHeadStar_subst0_left b haStar
      refine ⟨subst0 c1 b, subst0 c2 b, .head (.beta a b) hsub, ?_, ?_⟩
      · rw [← heq.1]; exact parBeta_subst0 hc1 hb
      · rw [← heq.2]; exact parBeta_subst0 hc2 hb

/-- Postponement of `ParBeta` past a `WeakHeadStep`: every sequence `s ⇒_β t →_wh t₁` reorders
to `s →*_wh v ⇒_β t₁`. -/
theorem parBeta_weakHeadStep_postpone {s t t₁ : LTerm}
    (hp : ParBeta s t) (hwh : WeakHeadStep t t₁) :
    ∃ v, WeakHeadStar s v ∧ ParBeta v t₁ := by
  induction hwh generalizing s with
  | beta a b =>
    obtain ⟨s1, s2, hsApp, hs1, hs2⟩ := parBeta_app_inv hp (.lam a) b rfl
    obtain ⟨s10, hsLam, hs10⟩ := parBeta_lam_inv hs1 a rfl
    have hwh1 : WeakHeadStar s (.app (.lam s10) s2) :=
      hsApp.trans (weakHeadStar_appL s2 hsLam)
    exact ⟨subst0 s10 s2, hwh1.tail (.beta s10 s2), parBeta_subst0 hs10 hs2⟩
  | appL u _ ih =>
    obtain ⟨s1, s2, hsApp, hs1, hs2⟩ := parBeta_app_inv hp _ u rfl
    obtain ⟨v1, hv1Star, hv1Par⟩ := ih hs1
    exact ⟨.app v1 s2, hsApp.trans (weakHeadStar_appL s2 hv1Star), .app hv1Par hs2⟩

/-- Postponement of `ParBeta` past a full `HeadStep`: every sequence `s ⇒_β t →_h t₁` reorders
to `s →*_h v ⇒_β t₁`. -/
theorem parBeta_headStep_postpone {s t t₁ : LTerm}
    (hp : ParBeta s t) (hh : HeadStep t t₁) :
    ∃ v, HeadStar s v ∧ ParBeta v t₁ := by
  induction hh generalizing s with
  | beta a b =>
    obtain ⟨v, hwh, hpv⟩ := parBeta_weakHeadStep_postpone hp (.beta a b)
    exact ⟨v, weakHeadStar_to_headStar hwh, hpv⟩
  | lam _ ih =>
    obtain ⟨s0, hsLam, hs0⟩ := parBeta_lam_inv hp _ rfl
    obtain ⟨v0, hv0Head, hv0Par⟩ := ih hs0
    exact ⟨.lam v0, (weakHeadStar_to_headStar hsLam).trans (headStar_lam hv0Head), .lam hv0Par⟩
  | appL u hnl hh' =>
    have hwh : WeakHeadStep (.app _ u) (.app _ u) :=
      .appL u (headStep_to_weakHeadStep_of_nonLam hnl hh')
    obtain ⟨v, hvStar, hvPar⟩ := parBeta_weakHeadStep_postpone hp hwh
    exact ⟨v, weakHeadStar_to_headStar hvStar, hvPar⟩

/-- **Takahashi's Standardization Lemma (`parBeta_stdStar_trans`):**
Prepending a parallel `β`-step to any standard reduction sequence yields a standard reduction
sequence. -/
theorem parBeta_stdStar_trans {s t u : LTerm} (hp : ParBeta s t) (hstd : StdStar t u) :
    StdStar s u := by
  induction hstd generalizing s with
  | var n =>
    exact headStar_stdStar_trans (weakHeadStar_to_headStar (parBeta_var_inv hp n rfl)) (.var n)
  | lam _ ih =>
    obtain ⟨s0, hsLam, hs0⟩ := parBeta_lam_inv hp _ rfl
    exact headStar_stdStar_trans (weakHeadStar_to_headStar hsLam) (.lam (ih hs0))
  | app _ _ ih1 ih2 =>
    obtain ⟨s1, s2, hsApp, hs1, hs2⟩ := parBeta_app_inv hp _ _ rfl
    exact headStar_stdStar_trans (weakHeadStar_to_headStar hsApp) (.app (ih1 hs1) (ih2 hs2))
  | head hstep _ ih =>
    obtain ⟨v, hvHead, hvPar⟩ := parBeta_headStep_postpone hp hstep
    exact headStar_stdStar_trans hvHead (ih hvPar)

/-- **Standardization Theorem (`betaStar_to_stdStar`):**
Every multi-step `β`-reduction `BetaStar s u` admits an equivalent standard reduction sequence
`StdStar s u`. -/
theorem betaStar_to_stdStar {s u : LTerm} (h : BetaStar s u) : StdStar s u := by
  induction h with
  | refl x => exact stdStar_refl x
  | head hstep _ ih => exact parBeta_stdStar_trans (betaStep_to_parBeta hstep) ih

/-- Every standard reduction ending in a `β`-normal form executes purely via deterministic
leftmost-outermost (normal-order) steps (`NormOrderStar`). -/
theorem stdStar_to_normOrderStar_of_isBetaNF {t n : LTerm}
    (hstd : StdStar t n) (hnf : IsBetaNF n) : NormOrderStar t n := by
  induction hstd with
  | var k => exact ReflTrans.refl (LTerm.var k)
  | lam _ ih =>
    have hnf' : IsBetaNF _ := fun w hw => hnf (.lam w) (.lam hw)
    exact normOrderStar_lam (ih hnf')
  | head hstep _ ih =>
    exact .head (headStep_to_normOrderStep hstep) (ih hnf)
  | @app t1 t1' t2 t2' _ _ ih1 ih2 =>
    have hnl : isLam t1' = false := by
      cases t1' with
      | lam a => exact False.elim (hnf (subst0 a t2') (.beta a t2'))
      | var _ => rfl
      | app _ _ => rfl
    have hnf1 : IsBetaNF t1' := fun w hw => hnf (.app w t2') (.appL t2' hw)
    have hnf2 : IsBetaNF t2' := fun w hw => hnf (.app t1' w) (.appR t1' hw)
    exact (normOrderStar_appL t2 (ih1 hnf1) hnl).trans (normOrderStar_appR hnl hnf1 (ih2 hnf2))

/-- **Flagship Theorem 3a (Church–Rosser Second Theorem / Normal-Order Normalization Guarantee):**
If a `λ`-term `t` reduces under arbitrary `β`-reduction to a `β`-normal form `n`, then
deterministic leftmost-outermost (normal-order) reduction is guaranteed to reach `n`. -/
theorem cr36_normal_order_normalization {t n : LTerm}
    (h : BetaStar t n) (hnf : IsBetaNF n) : NormOrderStar t n :=
  stdStar_to_normOrderStar_of_isBetaNF (betaStar_to_stdStar h) hnf

/-- Conversion-form corollary of the Normal-Order Normalization Theorem: any term `β`-convertible
to a `β`-normal form `n` reaches `n` via deterministic leftmost-outermost reduction. -/
theorem cr36_normal_order_normalization_of_conv {t n : LTerm}
    (h : BetaConv t n) (hnf : IsBetaNF n) : NormOrderStar t n := by
  obtain ⟨u, htu, hnu⟩ := cr36_church_rosser_beta h
  have heq : u = n := reflTrans_eq_of_isNormalForm hnf hnu
  subst heq
  exact cr36_normal_order_normalization htu hnf

/-- Call-by-value / rightmost-innermost one-step `β`-reduction (`→_r`): reduces the argument
before contracting a root `β`-redex. -/
inductive RightmostStep : LTerm → LTerm → Prop where
  -- Reduce the argument of an application first whenever the argument is not in normal form.
  | appR (t : LTerm) {u u' : LTerm} :
      RightmostStep u u' → RightmostStep (.app t u) (.app t u')
  -- Once the argument is in `β`-normal form, reduce the function position if not a `λ`.
  | appL {t t' : LTerm} (u : LTerm) :
      IsBetaNF u → RightmostStep t t' → RightmostStep (.app t u) (.app t' u)
  -- Contract a root `β`-redex only once the argument is in `β`-normal form.
  | beta (t u : LTerm) : IsBetaNF u → RightmostStep (.app (.lam t) u) (subst0 t u)
  -- Reduce inside a `λ`-abstraction body.
  | lam {t t' : LTerm} : RightmostStep t t' → RightmostStep (.lam t) (.lam t')

/-- Canonical term `(λ x. y) Ω` separating weak from strong normalization (here free variable
`y` is de Bruijn index `0` outside the binder, hence index `1` inside `λ x. y`). -/
def constOmega : LTerm :=
  .app (.lam (.var 1)) Omega

/-- `Ω` reduces to itself in one `RightmostStep` (since `omegaHalf` is already in `β`-NF). -/
theorem omega_rightmostStep_self : RightmostStep Omega Omega :=
  .beta (.app (.var 0) (.var 0)) omegaHalf ((isBetaNF_iff omegaHalf).mp rfl)

/-- Every `RightmostStep` from `Ω` leads back to `Ω`. -/
theorem omega_rightmostStep_unique {u : LTerm} (h : RightmostStep Omega u) : u = Omega := by
  cases h with
  | beta _ _ _ => rfl
  | appR _ h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appR _ h3 => cases h3
      | appL _ _ h3 => cases h3
  | appL _ _ h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appR _ h3 => cases h3
      | appL _ _ h3 => cases h3

/-- `constOmega` reduces to itself in one `RightmostStep` (evaluating the discarded argument `Ω`). -/
theorem constOmega_rightmostStep_self : RightmostStep constOmega constOmega :=
  .appR (.lam (.var 1)) omega_rightmostStep_self

/-- Every `RightmostStep` from `constOmega` leads back to `constOmega`. -/
theorem constOmega_rightmostStep_unique {u : LTerm} (h : RightmostStep constOmega u) :
    u = constOmega := by
  cases h with
  | appR _ h1 => exact congrArg (LTerm.app (.lam (.var 1))) (omega_rightmostStep_unique h1)
  | appL _ hnf _ => exact False.elim (hnf Omega omega_betaStep_self)
  | beta _ _ hnf => exact False.elim (hnf Omega omega_betaStep_self)

/-- Every multi-step `RightmostStep` derivation from `constOmega` stays trapped at `constOmega`. -/
theorem constOmega_rightmostStar_eq {u : LTerm} (h : ReflTrans RightmostStep constOmega u) :
    u = constOmega := by
  have aux : ∀ s t, ReflTrans RightmostStep s t → s = constOmega → t = constOmega := by
    intro s t hst hs
    induction hst with
    | refl _ => exact hs
    | head hab _ ih =>
      subst hs
      exact ih (constOmega_rightmostStep_unique hab)
  exact aux constOmega u h rfl

/-- **Flagship Theorem 3b (Weak vs. Strong Normalization Separation):**
The term `(λ x. y) Ω` (`constOmega`) is weakly normalizing — deterministic normal-order
reduction reaches its unique `β`-normal form `y` (`.var 0`) in a single step — yet NOT strongly
normalizing, because rightmost / call-by-value reduction loops forever on `constOmega` and never
reaches any `β`-normal form. -/
theorem weak_vs_strong_normalization_separation :
    NormOrderStep constOmega (.var 0) ∧
    IsBetaNF (.var 0) ∧
    RightmostStep constOmega constOmega ∧
    (¬ ∃ n, ReflTrans RightmostStep constOmega n ∧ IsBetaNF n) := by
  refine ⟨?_, ?_, constOmega_rightmostStep_self, ?_⟩
  · exact .beta (.var 1) Omega
  · exact (isBetaNF_iff (.var 0)).mp rfl
  · rintro ⟨n, hstar, hnf⟩
    have heq := constOmega_rightmostStar_eq hstar
    subst heq
    exact hnf (.var 0) (.beta (.var 1) Omega)

/-! ## Section 4: Executable Normal-Order Reducer & Kernel-Verified Concrete Witnesses -/

/-- Executable one-step deterministic normal-order (leftmost-outermost) reducer. -/
def normOrderStepFn : LTerm → Option LTerm
  | .var _ => none
  | .lam t => (normOrderStepFn t).map LTerm.lam
  | .app (.lam t) u => some (subst0 t u)
  | .app t u =>
    match normOrderStepFn t with
    | some t' => some (.app t' u)
    | none => (normOrderStepFn u).map (LTerm.app t)

/-- If `normOrderStepFn t = none`, then `t` is in `β`-normal form. -/
theorem normOrderStepFn_none_isBetaNF {t : LTerm} (h : normOrderStepFn t = none) : IsBetaNF t := by
  induction t with
  | var n => exact (isBetaNF_iff (.var n)).mp rfl
  | lam a ih =>
    simp only [normOrderStepFn] at h
    cases hstep : normOrderStepFn a with
    | some a' => simp [hstep] at h
    | none =>
      have ha := ih hstep
      intro w hw
      cases hw with
      | lam hw' => exact ha _ hw'
  | app a b iha ihb =>
    cases a with
    | lam _ => simp [normOrderStepFn] at h
    | var n =>
      simp only [normOrderStepFn] at h
      cases hb : normOrderStepFn b with
      | some b' => simp [hb] at h
      | none =>
        have hbnf := ihb hb
        intro w hw
        cases hw with
        | appL _ h1 => cases h1
        | appR _ h2 => exact hbnf _ h2
    | app a1 a2 =>
      simp only [normOrderStepFn] at h
      cases ha : normOrderStepFn (.app a1 a2) with
      | some a' => simp [ha] at h
      | none =>
        simp only [ha] at h
        cases hb : normOrderStepFn b with
        | some b' => simp [hb] at h
        | none =>
          have hanf := iha ha
          have hbnf := ihb hb
          intro w hw
          cases hw with
          | appL _ h1 => exact hanf _ h1
          | appR _ h2 => exact hbnf _ h2

/-- Soundness of `normOrderStepFn`: every returned reduct is a valid `NormOrderStep`. -/
theorem normOrderStepFn_sound {t u : LTerm} (h : normOrderStepFn t = some u) :
    NormOrderStep t u := by
  induction t generalizing u with
  | var _ => simp [normOrderStepFn] at h
  | lam a ih =>
    simp only [normOrderStepFn] at h
    cases hstep : normOrderStepFn a with
    | none => simp [hstep] at h
    | some a' =>
      simp only [hstep, Option.map_some, Option.some.injEq] at h
      subst h
      exact .lam (ih hstep)
  | app a b iha ihb =>
    cases a with
    | lam body =>
      simp only [normOrderStepFn, Option.some.injEq] at h
      subst h
      exact .beta body b
    | var n =>
      simp only [normOrderStepFn] at h
      cases hb : normOrderStepFn b with
      | none => simp [hb] at h
      | some b' =>
        simp only [hb, Option.map_some, Option.some.injEq] at h
        subst h
        exact .appR rfl ((isBetaNF_iff (.var n)).mp rfl) (ihb hb)
    | app a1 a2 =>
      simp only [normOrderStepFn] at h
      cases ha : normOrderStepFn (.app a1 a2) with
      | some a' =>
        simp only [ha, Option.some.injEq] at h
        subst h
        exact .appL b rfl (iha ha)
      | none =>
        simp only [ha] at h
        cases hb : normOrderStepFn b with
        | none => simp [hb] at h
        | some b' =>
          simp only [hb, Option.map_some, Option.some.injEq] at h
          subst h
          exact .appR rfl (normOrderStepFn_none_isBetaNF ha) (ihb hb)

/-- Fuel-bounded normal-order evaluator running `normOrderStepFn` up to `fuel` steps. -/
def evalNormOrder : Nat → LTerm → LTerm
  | 0, t => t
  | fuel + 1, t =>
    match normOrderStepFn t with
    | none => t
    | some t' => evalNormOrder fuel t'

/-- Every run of `evalNormOrder` produces a valid `NormOrderStar` derivation. -/
theorem evalNormOrder_sound (fuel : Nat) (t : LTerm) :
    NormOrderStar t (evalNormOrder fuel t) := by
  induction fuel generalizing t with
  | zero => exact .refl t
  | succ k ih =>
    simp only [evalNormOrder]
    cases h : normOrderStepFn t with
    | none => exact .refl t
    | some t' => exact .head (normOrderStepFn_sound h) (ih t')

/-- Complete `β-η` development of `λ x. y x` equals `y` (`.var 0`). -/
theorem completeDevBetaEta_eta_var0 :
    completeDevBetaEta (.lam (.app (.var 1) (.var 0))) = .var 0 := by
  have h1 : completeDevBetaEta (.lam (.app (ren Nat.succ (.var 0)) (.var 0))) =
      completeDevBetaEta (.var 0) := completeDevBetaEta_eta (.var 0)
  have h2 : completeDevBetaEta (.var 0) = .var 0 := by unfold completeDevBetaEta; rfl
  exact h1.trans h2

/-- Complete `β-η` development of `churchNum 1` (`λ f. λ x. f x`) equals `combI` (`λ f. f`). -/
theorem completeDevBetaEta_churchNum_one :
    completeDevBetaEta (churchNum 1) = combI := by
  have hnon : ∀ s, LTerm.lam (.app (.var 1) (.var 0)) ≠ LTerm.app (ren Nat.succ s) (.var 0) :=
    fun _ h => by cases h
  change completeDevBetaEta (.lam (.lam (.app (.var 1) (.var 0)))) = .lam (.var 0)
  rw [completeDevBetaEta_lam_nonEta hnon, completeDevBetaEta_eta_var0]

/-- **Kernel-Verified Concrete Witnesses (`cr36_concrete_witnesses`):**
Kernel-checked `rfl`/`decide` evaluations for Takahashi's `completeDev` and `completeDevBetaEta`,
Church numeral arithmetic `2 + 3 = 5` and `2 * 3 = 6`, `K` vs. `KI` normal forms, and one-step
leftmost-outermost evaluation of `(λ x. y) Ω`. -/
theorem cr36_concrete_witnesses :
    completeDev diamondCounterTerm = .app (.var 0) (.var 0) ∧
    completeDevBetaEta (.lam (.app (.var 1) (.var 0))) = .var 0 ∧
    completeDevBetaEta (churchNum 1) = combI ∧
    evalNormOrder 20 (.app (.app churchAdd (churchNum 2)) (churchNum 3)) = churchNum 5 ∧
    evalNormOrder 30 (.app (.app churchMul (churchNum 2)) (churchNum 3)) = churchNum 6 ∧
    evalNormOrder 1 constOmega = .var 0 ∧
    isBetaNF churchTrue = true ∧
    isBetaNF churchFalse = true ∧
    isBetaEtaNF churchTrue = true ∧
    isBetaEtaNF churchFalse = true ∧
    churchTrue ≠ churchFalse ∧
    BetaStar (.app (.app churchAdd (churchNum 2)) (churchNum 3)) (churchNum 5) :=
  ⟨rfl, completeDevBetaEta_eta_var0, completeDevBetaEta_churchNum_one,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide,
   normOrderStar_to_betaStar
     (evalNormOrder_sound 20 (.app (.app churchAdd (churchNum 2)) (churchNum 3)))⟩

end PNP.CR36ChurchRosserAndNormalFormTheorem
