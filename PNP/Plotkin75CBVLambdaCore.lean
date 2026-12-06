/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Call-by-Value Lambda Calculus Core: `λ_v`, Evaluators, and Church–Rosser Confluence

This module formalizes the syntactic, operational, and confluence foundations of Gordon D. Plotkin's
call-by-value `λ_v`-calculus from *"Call-by-name, call-by-value and the `λ`-calculus"*, *Theoretical
Computer Science* **1**(2):125–159 (December 1975), `doi:10.1016/0304-3975(75)90017-1`.

## Contents

1. **Abstract Rewriting Closures (`ReflTrans`, `EquivClos`, `Diamond`, `Confluent`, `ChurchRosser`):**
   - Self-contained reflexive-transitive closure `ReflTrans`, symmetric-reflexive-transitive
     conversion closure `EquivClos`, joinability `Joinable`, diamond property `Diamond`,
     confluence `Confluent`, Church–Rosser property `ChurchRosser`, and unique normal forms.
2. **De Bruijn `λ`-Terms, Values, Renaming, and Capture-Avoiding Substitution (`Term`, `IsVal`):**
   - Concrete de Bruijn syntax `Term` (`var`, `lam`, `app`), decidable value predicate `IsVal`
     (variables and abstractions, matching Plotkin 1975 §4), closedness `ClosedAt` / `Closed`,
     parallel renaming `ren`, simultaneous substitution `subst`, and single substitution `subst0`.
   - Complete algebraic substitution laws: `ren_id`, `ren_comp`, `ren_subst`, `subst_ren`,
     `subst_comp`, `subst_subst0`, `ren_subst0`, `subst0_ren_succ`, and preservation of `IsVal`
     under renaming and value-substitutions (`IsVal.ren`, `IsVal.subst`, `IsVal.subst0`).
3. **Full `λ_β` and `λ_v` Reduction, Deterministic Weak Evaluators (`EvalV`, `EvalN`):**
   - Full non-deterministic `β`-reduction `BetaStep` / `BetaStar` / `BetaConv`.
   - Full call-by-value `λ_v`-reduction `BetaVStep` / `BetaVStar` / `BetaVConv`, contracting
     `(λ. M) V ↦_v M[V/0]` only when `IsVal V`, allowed inside arbitrary contexts.
   - Deterministic weak left-to-right call-by-value evaluator (`evalVStep`, `EvalVStep`,
     `EvalVStar`, `EvalV`) and deterministic weak call-by-name evaluator (`evalNStep`, `EvalNStep`,
     `EvalNStar`, `EvalN`), together with determinism, value stability, and soundness into `BetaVStar`
     and `BetaStar`.
4. **Flagship Theorem 1 (Plotkin 1975 Theorem 1 — Church–Rosser Confluence of `λ_v`):**
   - Parallel `β_v`-reduction `ParBetaV` preserving `IsVal` (`ParBetaV.preserves_isVal`),
     parallel renaming (`parBetaV_ren`) and parallel value-substitution (`parBetaV_subst`,
     `parBetaV_subst0`), Takahashi-style complete `β_v`-development `completeDevV`, triangle lemma
     (`parBetaV_completeDevV`), `parBetaV_diamond`, `plotkin75_lambda_v_confluent`,
     `plotkin75_lambda_v_church_rosser`, unique `β_v`-normal forms (`plotkin75_lambda_v_unique_nf`),
     and equational consistency of `λ_v` (`plotkin75_lambda_v_consistent`).

## Prior Art

Call-by-value `λ`-calculus (`λ_v`) and its Church–Rosser proof were introduced by G. D. Plotkin
(1975) via parallel reduction following Tait and Martin-Löf, streamlined by M. Takahashi's complete
development method (1995), and mechanized across Coq, Agda, Isabelle/HOL, and Lean.
-/

namespace PNP.Plotkin75CBVLambdaCore

/-! ## Section 1: Abstract Reduction Closures and Confluence Preliminaries -/

/-- Reflexive-transitive closure of a binary relation `R : α → α → Prop`. -/
inductive ReflTrans {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Zero reduction steps.
  | refl (a : α) : ReflTrans R a a
  -- Prepend one `R`-step to a multi-step reduction.
  | head {a b c : α} : R a b → ReflTrans R b c → ReflTrans R a c

/-- A single `R`-step embeds into `ReflTrans R`. -/
theorem ReflTrans.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) :
    ReflTrans R a b :=
  .head h (.refl b)

/-- Transitivity of `ReflTrans R`. -/
theorem ReflTrans.trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTrans R a b) (h2 : ReflTrans R b c) : ReflTrans R a c := by
  induction h1 with
  | refl _ => exact h2
  | head hab _ ih => exact .head hab (ih h2)

/-- Append one `R`-step to the right end of a `ReflTrans R` derivation. -/
theorem ReflTrans.tail {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTrans R a b) (h2 : R b c) : ReflTrans R a c :=
  h1.trans (.single h2)

/-- Monotonicity of `ReflTrans` under subrelation inclusion. -/
theorem ReflTrans.mono {α : Type} {R S : α → α → Prop}
    (hsub : ∀ x y, R x y → S x y) {a b : α} (h : ReflTrans R a b) :
    ReflTrans S a b := by
  induction h with
  | refl x => exact .refl x
  | head hxy _ ih => exact .head (hsub _ _ hxy) ih

/-- Lift a `ReflTrans` derivation when every `R`-step maps to a `ReflTrans S` sequence. -/
theorem ReflTrans.lift {α : Type} {R S : α → α → Prop}
    (hsub : ∀ x y, R x y → ReflTrans S x y) {a b : α} (h : ReflTrans R a b) :
    ReflTrans S a b := by
  induction h with
  | refl x => exact .refl x
  | head hxy _ ih => exact (hsub _ _ hxy).trans ih

/-- Lift a `ReflTrans` derivation through any function preserving one-step reductions. -/
theorem ReflTrans.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ x y, R x y → S (f x) (f y)) {a b : α} (h : ReflTrans R a b) :
    ReflTrans S (f a) (f b) := by
  induction h with
  | refl x => exact .refl (f x)
  | head hxy _ ih => exact .head (hf _ _ hxy) ih

/-- Symmetric, reflexive, transitive (conversion) closure of a binary relation `R`. -/
inductive EquivClos {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Forward one-step reduction.
  | step {a b : α} : R a b → EquivClos R a b
  -- Reflexivity.
  | refl (a : α) : EquivClos R a a
  -- Symmetry (backward conversion).
  | symm {a b : α} : EquivClos R a b → EquivClos R b a
  -- Transitivity of conversion.
  | trans {a b c : α} : EquivClos R a b → EquivClos R b c → EquivClos R a c

/-- Every multi-step reduction `ReflTrans R` embeds into conversion `EquivClos R`. -/
theorem ReflTrans.toEquivClos {α : Type} {R : α → α → Prop} {a b : α}
    (h : ReflTrans R a b) : EquivClos R a b := by
  induction h with
  | refl x => exact .refl x
  | head hxy _ ih => exact .trans (.step hxy) ih

/-- Monotonicity of `EquivClos` under subrelation inclusion. -/
theorem EquivClos.mono {α : Type} {R S : α → α → Prop}
    (hsub : ∀ x y, R x y → S x y) {a b : α} (h : EquivClos R a b) :
    EquivClos S a b := by
  induction h with
  | step hxy => exact .step (hsub _ _ hxy)
  | refl x => exact .refl x
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Lift an `EquivClos` derivation when every `R`-step maps to an `EquivClos S` conversion. -/
theorem EquivClos.lift {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ x y, R x y → EquivClos S (f x) (f y)) {a b : α} (h : EquivClos R a b) :
    EquivClos S (f a) (f b) := by
  induction h with
  | step hxy => exact hf _ _ hxy
  | refl x => exact .refl (f x)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Two elements are `R`-joinable if they have a common `ReflTrans R`-reduct. -/
def Joinable {α : Type} (R : α → α → Prop) (a b : α) : Prop :=
  ∃ c, ReflTrans R a c ∧ ReflTrans R b c

/-- One-step diamond property for a binary relation `R`. -/
def Diamond {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d

/-- Confluence (diamond property of `ReflTrans R`). -/
def Confluent {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a b c, ReflTrans R a b → ReflTrans R a c → Joinable R b c

/-- Church–Rosser property: every `EquivClos R`-conversion is `R`-joinable. -/
def ChurchRosser {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a b, EquivClos R a b → Joinable R a b

/-- Normal form predicate: no `R`-step leaves `a`. -/
def IsNormalForm {α : Type} (R : α → α → Prop) (a : α) : Prop :=
  ∀ b, ¬ R a b

/-- A normal form reduces only to itself under `ReflTrans R`. -/
theorem ReflTrans.eq_of_isNormalForm {α : Type} {R : α → α → Prop} {a b : α}
    (hnf : IsNormalForm R a) (h : ReflTrans R a b) : a = b := by
  cases h with
  | refl _ => rfl
  | head hab _ => exact False.elim (hnf _ hab)

/-- Strip lemma: one step of a diamond relation commutes with `ReflTrans R`. -/
theorem diamond_strip {α : Type} {R : α → α → Prop} (hd : Diamond R)
    {a b c : α} (hab : R a b) (hac : ReflTrans R a c) :
    ∃ d, ReflTrans R b d ∧ R c d := by
  induction hac generalizing b with
  | refl _ => exact ⟨b, .refl b, hab⟩
  | head hax _ ih =>
    obtain ⟨e, hbe, hxe⟩ := hd _ _ _ hab hax
    obtain ⟨d, hed, hcd⟩ := ih hxe
    exact ⟨d, .head hbe hed, hcd⟩

/-- Every diamond relation is confluent. -/
theorem diamond_implies_confluent {α : Type} {R : α → α → Prop} (hd : Diamond R) :
    Confluent R := by
  intro a b c hab hac
  induction hab generalizing c with
  | refl _ => exact ⟨c, hac, .refl c⟩
  | head hax _ ih =>
    obtain ⟨e, hxe, hce⟩ := diamond_strip hd hax hac
    obtain ⟨d, hbd, hed⟩ := ih e hxe
    exact ⟨d, hbd, .head hce hed⟩

/-- Confluence implies the Church–Rosser property. -/
theorem confluent_implies_churchRosser {α : Type} {R : α → α → Prop} (hc : Confluent R) :
    ChurchRosser R := by
  intro a b h
  induction h with
  | step hab => exact ⟨_, .single hab, .refl _⟩
  | refl a => exact ⟨a, .refl a, .refl a⟩
  | symm _ ih =>
    obtain ⟨c, hac, hbc⟩ := ih
    exact ⟨c, hbc, hac⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨d1, ha1, hb1⟩ := ih1
    obtain ⟨d2, hb2, hc2⟩ := ih2
    obtain ⟨e, h1e, h2e⟩ := hc _ _ _ hb1 hb2
    exact ⟨e, ha1.trans h1e, hc2.trans h2e⟩

/-- If `R` is confluent, any two `R`-convertible normal forms are identical. -/
theorem unique_normal_form_of_confluent {α : Type} {R : α → α → Prop} (hc : Confluent R)
    {a b : α} (hconv : EquivClos R a b) (ha : IsNormalForm R a) (hb : IsNormalForm R b) :
    a = b := by
  obtain ⟨c, hac, hbc⟩ := confluent_implies_churchRosser hc a b hconv
  rw [hac.eq_of_isNormalForm ha, hbc.eq_of_isNormalForm hb]

/-- Confluence transfers between relations sharing the same reflexive-transitive closure. -/
theorem confluent_of_sandwich {α : Type} {R P : α → α → Prop}
    (hRP : ∀ x y, R x y → P x y)
    (hPR : ∀ x y, P x y → ReflTrans R x y)
    (hP : Diamond P) : Confluent R := by
  have hPconf : Confluent P := diamond_implies_confluent hP
  intro a b c hab hac
  have habP : ReflTrans P a b := hab.mono hRP
  have hacP : ReflTrans P a c := hac.mono hRP
  obtain ⟨d, hbdP, hcdP⟩ := hPconf a b c habP hacP
  exact ⟨d, hbdP.lift hPR, hcdP.lift hPR⟩

/-! ## Section 2: De Bruijn `λ`-Terms, Values, Renaming, and Substitution -/

/-- Untyped de Bruijn `λ`-calculus terms. -/
inductive Term : Type where
  -- De Bruijn index `n` (0 is the innermost bound variable).
  | var (n : Nat) : Term
  -- Abstraction `λ. body` binding index 0 in `body`.
  | lam (body : Term) : Term
  -- Function application `fn arg`.
  | app (fn arg : Term) : Term
  deriving DecidableEq, Repr

/-- Value predicate for Plotkin's `λ_v`-calculus: variables and `λ`-abstractions are values,
while applications are non-values (Plotkin 1975 §4). -/
def IsVal : Term → Prop
  | .var _ => True
  | .lam _ => True
  | .app _ _ => False

/-- Decidable Boolean test for `IsVal`. -/
def isValBool : Term → Bool
  | .var _ => true
  | .lam _ => true
  | .app _ _ => false

/-- Equivalence between `isValBool t = true` and `IsVal t`. -/
theorem isValBool_eq_true_iff (t : Term) : isValBool t = true ↔ IsVal t := by
  cases t <;> simp [isValBool, IsVal]

/-- Decidability instance for `IsVal`. -/
instance instDecidableIsVal (t : Term) : Decidable (IsVal t) :=
  decidable_of_iff (isValBool t = true) (isValBool_eq_true_iff t)

/-- Every variable is a value. -/
theorem isVal_var (n : Nat) : IsVal (.var n) := trivial

/-- Every abstraction is a value. -/
theorem isVal_lam (M : Term) : IsVal (.lam M) := trivial

/-- No application is a value. -/
theorem not_isVal_app (M N : Term) : ¬ IsVal (.app M N) := id

/-- Scopedness predicate: all free de Bruijn indices of `t` are strictly below `k`. -/
def ClosedAt (k : Nat) : Term → Prop
  | .var n => n < k
  | .lam M => ClosedAt (k + 1) M
  | .app M N => ClosedAt k M ∧ ClosedAt k N

/-- Closed term predicate: no free variables (`ClosedAt 0`). -/
def Closed (t : Term) : Prop := ClosedAt 0 t

/-- Lift a variable renaming `ρ : Nat → Nat` under one `λ`-binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Parallel variable renaming `ren ρ t`. -/
def ren (ρ : Nat → Nat) : Term → Term
  | .var n => .var (ρ n)
  | .lam M => .lam (ren (liftRen ρ) M)
  | .app M N => .app (ren ρ M) (ren ρ N)

/-- Shift all free variables upward by 1 (`ren Nat.succ`). -/
abbrev shift1 (t : Term) : Term := ren Nat.succ t

/-- Lift a simultaneous substitution `σ : Nat → Term` under one `λ`-binder. -/
def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift1 (σ n)

/-- Simultaneous capture-avoiding substitution `subst σ t`. -/
def subst (σ : Nat → Term) : Term → Term
  | .var n => σ n
  | .lam M => .lam (subst (liftSubst σ) M)
  | .app M N => .app (subst σ M) (subst σ N)

/-- Substitution environment mapping index `0` to `s` and decrementing `n + 1 ↦ var n`. -/
def consSubst (s : Term) : Nat → Term
  | 0 => s
  | n + 1 => .var n

/-- Single capture-avoiding substitution `subst0 s M` = `M[s / 0]`. -/
def subst0 (s : Term) (M : Term) : Term :=
  subst (consSubst s) M

/-- Pointwise value-substitution predicate: every index is mapped to a value. -/
def IsValSubst (σ : Nat → Term) : Prop :=
  ∀ n, IsVal (σ n)

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

/-- Lifting distributes over composition of renamings. -/
theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n
  cases n <;> rfl

/-- Pointwise congruence for `liftRen`. -/
theorem liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, liftRen ρ₁ n = liftRen ρ₂ n := by
  intro n
  cases n with
  | zero => rfl
  | succ k => simp [liftRen, h k]

/-- Pointwise congruence for `ren`. -/
theorem ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) (t : Term) :
    ren ρ₁ t = ren ρ₂ t := by
  induction t generalizing ρ₁ ρ₂ with
  | var n => simp [ren, h n]
  | lam M ih => simp [ren, ih (liftRen_ext h)]
  | app M N ihM ihN => simp [ren, ihM h, ihN h]

/-- Identity law for renaming. -/
theorem ren_id (t : Term) : ren id t = t := by
  induction t with
  | var n => rfl
  | lam M ih => simp [ren, liftRen_id, ih]
  | app M N ihM ihN => simp [ren, ihM, ihN]

/-- Composition law for renaming. -/
theorem ren_comp (ρ₁ ρ₂ : Nat → Nat) (t : Term) :
    ren ρ₁ (ren ρ₂ t) = ren (ρ₁ ∘ ρ₂) t := by
  induction t generalizing ρ₁ ρ₂ with
  | var n => rfl
  | lam M ih => simp [ren, ih, liftRen_comp]
  | app M N ihM ihN => simp [ren, ihM, ihN]

/-- Renaming preserves `IsVal`. -/
theorem IsVal.ren {t : Term} (ht : IsVal t) (ρ : Nat → Nat) : IsVal (ren ρ t) := by
  cases t with
  | var _ => trivial
  | lam _ => trivial
  | app _ _ => exact ht

/-- Renaming reflects `IsVal`. -/
theorem isVal_ren_iff (ρ : Nat → Nat) (t : Term) : IsVal (ren ρ t) ↔ IsVal t := by
  cases t <;> simp [ren, IsVal]

/-- Lifting the variable substitution `Term.var` yields `Term.var`. -/
theorem liftSubst_var : liftSubst Term.var = Term.var := by
  funext n
  cases n <;> rfl

/-- Pointwise congruence for `liftSubst`. -/
theorem liftSubst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ n, liftSubst σ₁ n = liftSubst σ₂ n := by
  intro n
  cases n with
  | zero => rfl
  | succ k => simp [liftSubst, h k]

/-- Pointwise congruence for `subst`. -/
theorem subst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ n, σ₁ n = σ₂ n) (t : Term) :
    subst σ₁ t = subst σ₂ t := by
  induction t generalizing σ₁ σ₂ with
  | var n => exact h n
  | lam M ih => simp [subst, ih (liftSubst_ext h)]
  | app M N ihM ihN => simp [subst, ihM h, ihN h]

/-- Identity law for simultaneous substitution. -/
theorem subst_var (t : Term) : subst Term.var t = t := by
  induction t with
  | var n => rfl
  | lam M ih => simp [subst, liftSubst_var, ih]
  | app M N ihM ihN => simp [subst, ihM, ihN]

/-- Renaming is a special case of simultaneous substitution. -/
theorem ren_eq_subst (ρ : Nat → Nat) (t : Term) :
    ren ρ t = subst (fun n => .var (ρ n)) t := by
  induction t generalizing ρ with
  | var n => rfl
  | lam M ih =>
    simp only [ren, subst]
    congr 1
    rw [ih (liftRen ρ)]
    apply subst_ext
    intro n
    cases n <;> rfl
  | app M N ihM ihN => simp [ren, subst, ihM, ihN]

/-- Lifting a value-substitution produces a value-substitution. -/
theorem IsValSubst.lift {σ : Nat → Term} (hσ : IsValSubst σ) : IsValSubst (liftSubst σ) := by
  intro n
  cases n with
  | zero => trivial
  | succ k => exact (hσ k).ren Nat.succ

/-- Extending by a value gives a value-substitution. -/
theorem isValSubst_cons {V : Term} (hV : IsVal V) : IsValSubst (consSubst V) := by
  intro n
  cases n with
  | zero => exact hV
  | succ _ => trivial

/-- Value-substitutions preserve `IsVal`. -/
theorem IsVal.subst {t : Term} (ht : IsVal t) {σ : Nat → Term} (hσ : IsValSubst σ) :
    IsVal (subst σ t) := by
  cases t with
  | var n => exact hσ n
  | lam _ => trivial
  | app _ _ => exact ht

/-- Substituting a value into a value yields a value. -/
theorem IsVal.subst0 {t V : Term} (ht : IsVal t) (hV : IsVal V) : IsVal (subst0 V t) :=
  ht.subst (isValSubst_cons hV)

/-- Interaction of `subst` after `ren`: `subst σ (ren ρ t) = subst (σ ∘ ρ) t`. -/
theorem subst_ren (σ : Nat → Term) (ρ : Nat → Nat) (t : Term) :
    subst σ (ren ρ t) = subst (fun n => σ (ρ n)) t := by
  induction t generalizing σ ρ with
  | var n => rfl
  | lam M ih =>
    simp only [ren, subst]
    congr 1
    rw [ih]
    apply subst_ext
    intro n
    cases n <;> rfl
  | app M N ihM ihN => simp [ren, subst, ihM, ihN]

/-- Interaction of `ren` after `subst`: `ren ρ (subst σ t) = subst (ren ρ ∘ σ) t`. -/
theorem ren_subst (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    ren ρ (subst σ t) = subst (fun n => ren ρ (σ n)) t := by
  induction t generalizing ρ σ with
  | var n => rfl
  | lam M ih =>
    simp only [subst, ren]
    congr 1
    rw [ih]
    apply subst_ext
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst, shift1, ren_comp]
      apply ren_ext
      intro m
      rfl
  | app M N ihM ihN => simp [subst, ren, ihM, ihN]

/-- Composition law for simultaneous substitution. -/
theorem subst_comp (σ₁ σ₂ : Nat → Term) (t : Term) :
    subst σ₁ (subst σ₂ t) = subst (fun n => subst σ₁ (σ₂ n)) t := by
  induction t generalizing σ₁ σ₂ with
  | var n => rfl
  | lam M ih =>
    simp only [subst]
    congr 1
    rw [ih]
    apply subst_ext
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst, shift1, subst_ren, ren_subst]
  | app M N ihM ihN => simp [subst, ihM, ihN]

/-- Commutation of simultaneous substitution with `subst0`. -/
theorem subst_subst0 (σ : Nat → Term) (s M : Term) :
    subst σ (subst0 s M) = subst0 (subst σ s) (subst (liftSubst σ) M) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  apply subst_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [consSubst, liftSubst, shift1, subst_ren]
    exact (subst_var (σ k)).symm

/-- Commutation of renaming with `subst0`. -/
theorem ren_subst0 (ρ : Nat → Nat) (s M : Term) :
    ren ρ (subst0 s M) = subst0 (ren ρ s) (ren (liftRen ρ) M) := by
  unfold subst0
  rw [ren_subst, subst_ren]
  apply subst_ext
  intro n
  cases n <;> rfl

/-- Substituting into a shifted term cancels the shift: `subst0 s (shift1 M) = M`. -/
theorem subst0_shift1 (s M : Term) : subst0 s (shift1 M) = M := by
  unfold subst0 shift1
  rw [subst_ren]
  exact subst_var M

/-- `subst0` interaction with `liftSubst`: substituting `s` into `subst (liftSubst σ) M`. -/
theorem subst0_liftSubst (σ : Nat → Term) (s M : Term) :
    subst0 s (subst (liftSubst σ) M) =
      subst (fun n => match n with | 0 => s | k + 1 => σ k) M := by
  unfold subst0
  rw [subst_comp]
  apply subst_ext
  intro n
  cases n with
  | zero => rfl
  | succ k => exact subst0_shift1 s (σ k)

/-- Renaming a term closed at `k` by functions agreeing below `k` yields the same term. -/
theorem ren_eq_of_closedAt {k : Nat} {t : Term} (hc : ClosedAt k t)
    {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, n < k → ρ₁ n = ρ₂ n) :
    ren ρ₁ t = ren ρ₂ t := by
  induction t generalizing k ρ₁ ρ₂ with
  | var n => simp [ren, h n hc]
  | lam M ih =>
    simp only [ren]
    congr 1
    apply ih hc
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      simp only [liftRen]
      have hm : m < k := Nat.lt_of_succ_lt_succ hn
      rw [h m hm]
  | app M N ihM ihN =>
    simp only [ren]
    rw [ihM hc.1 h, ihN hc.2 h]

/-- Substituting a term closed at `k` by environments agreeing below `k` yields the same term. -/
theorem subst_eq_of_closedAt {k : Nat} {t : Term} (hc : ClosedAt k t)
    {σ₁ σ₂ : Nat → Term} (h : ∀ n, n < k → σ₁ n = σ₂ n) :
    subst σ₁ t = subst σ₂ t := by
  induction t generalizing k σ₁ σ₂ with
  | var n => exact h n hc
  | lam M ih =>
    simp only [subst]
    congr 1
    apply ih hc
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      simp only [liftSubst]
      have hm : m < k := Nat.lt_of_succ_lt_succ hn
      rw [h m hm]
  | app M N ihM ihN =>
    simp only [subst]
    rw [ihM hc.1 h, ihN hc.2 h]

/-- A closed term is invariant under every renaming. -/
theorem ren_of_closed {t : Term} (hc : Closed t) (ρ : Nat → Nat) : ren ρ t = t := by
  calc
    ren ρ t = ren id t := ren_eq_of_closedAt hc (fun n hn => False.elim (Nat.not_lt_zero n hn))
    _ = t := ren_id t

/-- A closed term is invariant under every simultaneous substitution. -/
theorem subst_of_closed {t : Term} (hc : Closed t) (σ : Nat → Term) : subst σ t = t := by
  calc
    subst σ t = subst Term.var t :=
      subst_eq_of_closedAt hc (fun n hn => False.elim (Nat.not_lt_zero n hn))
    _ = t := subst_var t

/-- Monotonicity of `ClosedAt` in the scope bound. -/
theorem ClosedAt.mono {k k' : Nat} {t : Term} (hc : ClosedAt k t) (hle : k ≤ k') :
    ClosedAt k' t := by
  induction t generalizing k k' with
  | var n => exact Nat.lt_of_lt_of_le hc hle
  | lam M ih => exact ih hc (Nat.add_le_add_right hle 1)
  | app M N ihM ihN => exact ⟨ihM hc.1 hle, ihN hc.2 hle⟩

/-- `ren` preserves scopedness when `ρ` maps `< k` into `< k'`. -/
theorem ClosedAt.ren {k k' : Nat} {t : Term} (hc : ClosedAt k t)
    {ρ : Nat → Nat} (hρ : ∀ n, n < k → ρ n < k') :
    ClosedAt k' (ren ρ t) := by
  induction t generalizing k k' ρ with
  | var n => exact hρ n hc
  | lam M ih =>
    apply ih hc
    intro n hn
    cases n with
    | zero => exact Nat.zero_lt_succ k'
    | succ m => exact Nat.succ_lt_succ (hρ m (Nat.lt_of_succ_lt_succ hn))
  | app M N ihM ihN => exact ⟨ihM hc.1 hρ, ihN hc.2 hρ⟩

/-- `subst` preserves scopedness when `σ` maps `< k` into terms closed at `k'`. -/
theorem ClosedAt.subst {k k' : Nat} {t : Term} (hc : ClosedAt k t)
    {σ : Nat → Term} (hσ : ∀ n, n < k → ClosedAt k' (σ n)) :
    ClosedAt k' (subst σ t) := by
  induction t generalizing k k' σ with
  | var n => exact hσ n hc
  | lam M ih =>
    apply ih hc
    intro n hn
    cases n with
    | zero => exact Nat.zero_lt_succ k'
    | succ m =>
      exact (hσ m (Nat.lt_of_succ_lt_succ hn)).ren (fun j hj => Nat.succ_lt_succ hj)
  | app M N ihM ihN => exact ⟨ihM hc.1 hσ, ihN hc.2 hσ⟩

/-- Substituting a closed term into a term closed at `1` produces a closed term. -/
theorem ClosedAt.subst0_closed {M s : Term} (hM : ClosedAt 1 M) (hs : Closed s) :
    Closed (subst0 s M) := by
  apply hM.subst
  intro n hn
  cases n with
  | zero => exact hs
  | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hn))

/-- Every closed value is an abstraction (no closed variable exists). -/
theorem closed_isVal_is_lam {V : Term} (hc : Closed V) (hV : IsVal V) :
    ∃ M, V = .lam M := by
  cases V with
  | var n => exact False.elim (Nat.not_lt_zero n hc)
  | lam M => exact ⟨M, rfl⟩
  | app _ _ => exact False.elim hV

/-! ## Section 3: Full `λ_β`, Full `λ_v`, and Deterministic Evaluators `EvalV` / `EvalN` -/

/-- Full non-deterministic one-step `β`-reduction `M ↦_β N`. -/
inductive BetaStep : Term → Term → Prop where
  -- Standard call-by-name `β`-contraction `(λ. M) N ↦_β M[N/0]`.
  | beta (M N : Term) : BetaStep (.app (.lam M) N) (subst0 N M)
  -- Congruence under abstraction.
  | lam {M M' : Term} : BetaStep M M' → BetaStep (.lam M) (.lam M')
  -- Congruence in the function position of an application.
  | appL {M M' N : Term} : BetaStep M M' → BetaStep (.app M N) (.app M' N)
  -- Congruence in the argument position of an application.
  | appR {M N N' : Term} : BetaStep N N' → BetaStep (.app M N) (.app M N')

/-- Multi-step full `β`-reduction `↦*_β`. -/
abbrev BetaStar : Term → Term → Prop := ReflTrans BetaStep

/-- Full `β`-conversion `=_β`. -/
abbrev BetaConv : Term → Term → Prop := EquivClos BetaStep

/-- Full call-by-value one-step `β_v`-reduction `M ↦_v N` (Plotkin 1975 §4):
redex contraction `(λ. M) V ↦_v M[V/0]` requires `IsVal V`, while reduction is allowed
inside arbitrary subterms (including under `λ`). -/
inductive BetaVStep : Term → Term → Prop where
  -- Call-by-value `β_v`-contraction `(λ. M) V ↦_v M[V/0]` when `V` is a value.
  | betaV (M V : Term) (hV : IsVal V) : BetaVStep (.app (.lam M) V) (subst0 V M)
  -- Congruence under abstraction.
  | lam {M M' : Term} : BetaVStep M M' → BetaVStep (.lam M) (.lam M')
  -- Congruence in the function position of an application.
  | appL {M M' N : Term} : BetaVStep M M' → BetaVStep (.app M N) (.app M' N)
  -- Congruence in the argument position of an application.
  | appR {M N N' : Term} : BetaVStep N N' → BetaVStep (.app M N) (.app M N')

/-- Multi-step full `λ_v` reduction `↦*_v`. -/
abbrev BetaVStar : Term → Term → Prop := ReflTrans BetaVStep

/-- Full `λ_v` conversion `=_v`. -/
abbrev BetaVConv : Term → Term → Prop := EquivClos BetaVStep

/-- Every `β_v`-step is a `β`-step. -/
theorem BetaVStep.toBetaStep {M N : Term} (h : BetaVStep M N) : BetaStep M N := by
  induction h with
  | betaV M V _ => exact .beta M V
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- Every `β_v`-reduction sequence is a `β`-reduction sequence. -/
theorem BetaVStar.toBetaStar {M N : Term} (h : BetaVStar M N) : BetaStar M N :=
  h.mono (fun _ _ => BetaVStep.toBetaStep)

/-- Every `β_v`-conversion is a `β`-conversion. -/
theorem BetaVConv.toBetaConv {M N : Term} (h : BetaVConv M N) : BetaConv M N :=
  h.mono (fun _ _ => BetaVStep.toBetaStep)

/-- Congruence of `BetaStar` under `lam`. -/
theorem BetaStar.lam {M M' : Term} (h : BetaStar M M') : BetaStar (.lam M) (.lam M') :=
  h.map Term.lam (fun _ _ => BetaStep.lam)

/-- Congruence of `BetaStar` in the left argument of `app`. -/
theorem BetaStar.appL {M M' N : Term} (h : BetaStar M M') : BetaStar (.app M N) (.app M' N) :=
  h.map (fun t => Term.app t N) (fun _ _ => BetaStep.appL)

/-- Congruence of `BetaStar` in the right argument of `app`. -/
theorem BetaStar.appR {M N N' : Term} (h : BetaStar N N') : BetaStar (.app M N) (.app M N') :=
  h.map (fun t => Term.app M t) (fun _ _ => BetaStep.appR)

/-- Congruence of `BetaStar` in both arguments of `app`. -/
theorem BetaStar.app {M M' N N' : Term} (hM : BetaStar M M') (hN : BetaStar N N') :
    BetaStar (.app M N) (.app M' N') :=
  (hM.appL).trans (hN.appR)

/-- Congruence of `BetaConv` under `lam`. -/
theorem BetaConv.lam {M M' : Term} (h : BetaConv M M') : BetaConv (.lam M) (.lam M') :=
  h.lift Term.lam (fun _ _ hs => EquivClos.step (BetaStep.lam hs))

/-- Congruence of `BetaConv` in the left argument of `app`. -/
theorem BetaConv.appL {M M' N : Term} (h : BetaConv M M') : BetaConv (.app M N) (.app M' N) :=
  h.lift (fun t => Term.app t N) (fun _ _ hs => EquivClos.step (BetaStep.appL hs))

/-- Congruence of `BetaConv` in the right argument of `app`. -/
theorem BetaConv.appR {M N N' : Term} (h : BetaConv N N') : BetaConv (.app M N) (.app M N') :=
  h.lift (fun t => Term.app M t) (fun _ _ hs => EquivClos.step (BetaStep.appR hs))

/-- Congruence of `BetaConv` in both arguments of `app`. -/
theorem BetaConv.app {M M' N N' : Term} (hM : BetaConv M M') (hN : BetaConv N N') :
    BetaConv (.app M N) (.app M' N') :=
  (hM.appL).trans (hN.appR)

/-- Congruence of `BetaVStar` under `lam`. -/
theorem BetaVStar.lam {M M' : Term} (h : BetaVStar M M') : BetaVStar (.lam M) (.lam M') :=
  h.map Term.lam (fun _ _ => BetaVStep.lam)

/-- Congruence of `BetaVStar` in the left argument of `app`. -/
theorem BetaVStar.appL {M M' N : Term} (h : BetaVStar M M') : BetaVStar (.app M N) (.app M' N) :=
  h.map (fun t => Term.app t N) (fun _ _ => BetaVStep.appL)

/-- Congruence of `BetaVStar` in the right argument of `app`. -/
theorem BetaVStar.appR {M N N' : Term} (h : BetaVStar N N') : BetaVStar (.app M N) (.app M N') :=
  h.map (fun t => Term.app M t) (fun _ _ => BetaVStep.appR)

/-- Congruence of `BetaVStar` in both arguments of `app`. -/
theorem BetaVStar.app {M M' N N' : Term} (hM : BetaVStar M M') (hN : BetaVStar N N') :
    BetaVStar (.app M N) (.app M' N') :=
  (hM.appL).trans (hN.appR)

/-- Congruence of `BetaVConv` under `lam`. -/
theorem BetaVConv.lam {M M' : Term} (h : BetaVConv M M') : BetaVConv (.lam M) (.lam M') :=
  h.lift Term.lam (fun _ _ hs => EquivClos.step (BetaVStep.lam hs))

/-- Congruence of `BetaVConv` in the left argument of `app`. -/
theorem BetaVConv.appL {M M' N : Term} (h : BetaVConv M M') : BetaVConv (.app M N) (.app M' N) :=
  h.lift (fun t => Term.app t N) (fun _ _ hs => EquivClos.step (BetaVStep.appL hs))

/-- Congruence of `BetaVConv` in the right argument of `app`. -/
theorem BetaVConv.appR {M N N' : Term} (h : BetaVConv N N') : BetaVConv (.app M N) (.app M N') :=
  h.lift (fun t => Term.app M t) (fun _ _ hs => EquivClos.step (BetaVStep.appR hs))

/-- Congruence of `BetaVConv` in both arguments of `app`. -/
theorem BetaVConv.app {M M' N N' : Term} (hM : BetaVConv M M') (hN : BetaVConv N N') :
    BetaVConv (.app M N) (.app M' N') :=
  (hM.appL).trans (hN.appR)

/-- `BetaStep` is stable under variable renaming. -/
theorem BetaStep.ren {M N : Term} (h : BetaStep M N) (ρ : Nat → Nat) :
    BetaStep (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | beta M N =>
    simp only [PNP.Plotkin75CBVLambdaCore.ren, ren_subst0]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)

/-- `BetaStar` is stable under variable renaming. -/
theorem BetaStar.ren {M N : Term} (h : BetaStar M N) (ρ : Nat → Nat) :
    BetaStar (ren ρ M) (ren ρ N) :=
  h.map (PNP.Plotkin75CBVLambdaCore.ren ρ) (fun _ _ hs => hs.ren ρ)

/-- `BetaVStep` is stable under variable renaming. -/
theorem BetaVStep.ren {M N : Term} (h : BetaVStep M N) (ρ : Nat → Nat) :
    BetaVStep (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | betaV M V hV =>
    simp only [PNP.Plotkin75CBVLambdaCore.ren, ren_subst0]
    exact .betaV _ _ (hV.ren ρ)
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)

/-- `BetaVStar` is stable under variable renaming. -/
theorem BetaVStar.ren {M N : Term} (h : BetaVStar M N) (ρ : Nat → Nat) :
    BetaVStar (ren ρ M) (ren ρ N) :=
  h.map (PNP.Plotkin75CBVLambdaCore.ren ρ) (fun _ _ hs => hs.ren ρ)

/-- `BetaVStep` preserves `IsVal`. -/
theorem BetaVStep.preserves_isVal {M N : Term} (h : BetaVStep M N) (hM : IsVal M) : IsVal N := by
  cases h with
  | betaV _ _ _ => exact False.elim hM
  | lam _ => trivial
  | appL _ => exact False.elim hM
  | appR _ => exact False.elim hM

/-- `BetaVStar` preserves `IsVal`. -/
theorem BetaVStar.preserves_isVal {M N : Term} (h : BetaVStar M N) (hM : IsVal M) : IsVal N := by
  induction h with
  | refl _ => exact hM
  | head hs _ ih => exact ih (hs.preserves_isVal hM)

/-- `BetaStep` is stable under arbitrary simultaneous substitution. -/
theorem BetaStep.subst {M N : Term} (h : BetaStep M N) (σ : Nat → Term) :
    BetaStep (subst σ M) (subst σ N) := by
  induction h generalizing σ with
  | beta M N =>
    simp only [PNP.Plotkin75CBVLambdaCore.subst, subst_subst0]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (liftSubst σ))
  | appL _ ih => exact .appL (ih σ)
  | appR _ ih => exact .appR (ih σ)

/-- `BetaStar` is stable under arbitrary simultaneous substitution. -/
theorem BetaStar.subst {M N : Term} (h : BetaStar M N) (σ : Nat → Term) :
    BetaStar (subst σ M) (subst σ N) :=
  h.map (PNP.Plotkin75CBVLambdaCore.subst σ) (fun _ _ hs => hs.subst σ)

/-- `BetaVStep` is stable under value-substitutions (`IsValSubst σ`). -/
theorem BetaVStep.subst {M N : Term} (h : BetaVStep M N) {σ : Nat → Term} (hσ : IsValSubst σ) :
    BetaVStep (subst σ M) (subst σ N) := by
  induction h generalizing σ with
  | betaV M V hV =>
    simp only [PNP.Plotkin75CBVLambdaCore.subst, subst_subst0]
    exact .betaV _ _ (hV.subst hσ)
  | lam _ ih => exact .lam (ih hσ.lift)
  | appL _ ih => exact .appL (ih hσ)
  | appR _ ih => exact .appR (ih hσ)

/-- `BetaVStar` is stable under value-substitutions (`IsValSubst σ`). -/
theorem BetaVStar.subst {M N : Term} (h : BetaVStar M N) {σ : Nat → Term} (hσ : IsValSubst σ) :
    BetaVStar (subst σ M) (subst σ N) :=
  h.map (PNP.Plotkin75CBVLambdaCore.subst σ) (fun _ _ hs => hs.subst hσ)

/-- Congruence of `BetaStar` in the substituted terms of `subst`. -/
theorem BetaStar.subst_pointwise {σ₁ σ₂ : Nat → Term}
    (hσ : ∀ n, BetaStar (σ₁ n) (σ₂ n)) (M : Term) :
    BetaStar (PNP.Plotkin75CBVLambdaCore.subst σ₁ M) (PNP.Plotkin75CBVLambdaCore.subst σ₂ M) := by
  induction M generalizing σ₁ σ₂ with
  | var n => exact hσ n
  | lam M ih =>
    apply BetaStar.lam
    apply ih
    intro n
    cases n with
    | zero => exact .refl _
    | succ k => exact (hσ k).ren Nat.succ
  | app M N ihM ihN => exact (ihM hσ).app (ihN hσ)

/-- Congruence of `BetaVStar` in the substituted terms of `subst`. -/
theorem BetaVStar.subst_pointwise {σ₁ σ₂ : Nat → Term}
    (hσ : ∀ n, BetaVStar (σ₁ n) (σ₂ n)) (M : Term) :
    BetaVStar (PNP.Plotkin75CBVLambdaCore.subst σ₁ M) (PNP.Plotkin75CBVLambdaCore.subst σ₂ M) := by
  induction M generalizing σ₁ σ₂ with
  | var n => exact hσ n
  | lam M ih =>
    apply BetaVStar.lam
    apply ih
    intro n
    cases n with
    | zero => exact .refl _
    | succ k => exact (hσ k).ren Nat.succ
  | app M N ihM ihN => exact (ihM hσ).app (ihN hσ)

/-- Congruence of `BetaStar` in the argument of `subst0`. -/
theorem BetaStar.subst0_arg {s s' : Term} (hs : BetaStar s s') (M : Term) :
    BetaStar (subst0 s M) (subst0 s' M) := by
  apply BetaStar.subst_pointwise
  intro n
  cases n with
  | zero => exact hs
  | succ k => exact .refl _

/-- Congruence of `BetaVStar` in the argument of `subst0`. -/
theorem BetaVStar.subst0_arg {s s' : Term} (hs : BetaVStar s s') (M : Term) :
    BetaVStar (subst0 s M) (subst0 s' M) := by
  apply BetaVStar.subst_pointwise
  intro n
  cases n with
  | zero => exact hs
  | succ k => exact .refl _

/-- `BetaStep` preserves `ClosedAt k`. -/
theorem BetaStep.closedAt {k : Nat} {M N : Term} (h : BetaStep M N) (hc : ClosedAt k M) :
    ClosedAt k N := by
  induction h generalizing k with
  | beta M N =>
    have hM : ClosedAt (k + 1) M := hc.1
    apply hM.subst
    intro n hn
    cases n with
    | zero => exact hc.2
    | succ m => exact Nat.lt_of_succ_lt_succ hn
  | lam _ ih => exact ih hc
  | appL _ ih => exact ⟨ih hc.1, hc.2⟩
  | appR _ ih => exact ⟨hc.1, ih hc.2⟩

/-- `BetaStar` preserves `ClosedAt k`. -/
theorem BetaStar.closedAt {k : Nat} {M N : Term} (h : BetaStar M N) (hc : ClosedAt k M) :
    ClosedAt k N := by
  induction h with
  | refl _ => exact hc
  | head hs _ ih => exact ih (hs.closedAt hc)

/-- `BetaVStep` preserves `ClosedAt k`. -/
theorem BetaVStep.closedAt {k : Nat} {M N : Term} (h : BetaVStep M N) (hc : ClosedAt k M) :
    ClosedAt k N :=
  h.toBetaStep.closedAt hc

/-- `BetaVStar` preserves `ClosedAt k`. -/
theorem BetaVStar.closedAt {k : Nat} {M N : Term} (h : BetaVStar M N) (hc : ClosedAt k M) :
    ClosedAt k N :=
  h.toBetaStar.closedAt hc

/-! ### Deterministic Weak Call-by-Value and Call-by-Name Evaluators -/

/-- Deterministic weak left-to-right call-by-value one-step transition (Plotkin 1975 §4):
reduces the function position to a value, then the argument position to a value, then contracts
`(λ. M) V ↦_v M[V/0]`. Never reduces under `λ`. -/
inductive EvalVStep : Term → Term → Prop where
  -- Contract a call-by-value redex when the argument is a value.
  | betaV (M V : Term) (hV : IsVal V) : EvalVStep (.app (.lam M) V) (subst0 V M)
  -- Reduce the function subterm first.
  | appL {M M' N : Term} : EvalVStep M M' → EvalVStep (.app M N) (.app M' N)
  -- Once the function is a value, reduce the argument subterm.
  | appR {V N N' : Term} (hV : IsVal V) : EvalVStep N N' → EvalVStep (.app V N) (.app V N')

/-- Multi-step weak left-to-right call-by-value reduction. -/
abbrev EvalVStar : Term → Term → Prop := ReflTrans EvalVStep

/-- Weak left-to-right call-by-value evaluation relation `EvalV M V`: `M` evaluates to value `V`. -/
def EvalV (M V : Term) : Prop :=
  EvalVStar M V ∧ IsVal V

/-- Computable single step of the deterministic weak left-to-right CBV evaluator. -/
def evalVStep : Term → Option Term
  | .var _ => none
  | .lam _ => none
  | .app M N =>
    match evalVStep M with
    | some M' => some (.app M' N)
    | none =>
      if isValBool M then
        match evalVStep N with
        | some N' => some (.app M N')
        | none =>
          match M with
          | .lam body => if isValBool N then some (subst0 N body) else none
          | _ => none
      else
        none

/-- Fuel-bounded computable weak left-to-right CBV evaluator. -/
def evalVFuel : Nat → Term → Term
  | 0, t => t
  | k + 1, t =>
    match evalVStep t with
    | some t' => evalVFuel k t'
    | none => t

/-- Values cannot take an `EvalVStep`. -/
theorem EvalVStep.not_of_isVal {V N : Term} (hV : IsVal V) (h : EvalVStep V N) : False := by
  cases h <;> exact hV

/-- Values have `evalVStep V = none`. -/
theorem evalVStep_of_isVal {V : Term} (hV : IsVal V) : evalVStep V = none := by
  cases V with
  | var _ => rfl
  | lam _ => rfl
  | app _ _ => exact False.elim hV

/-- Determinism of `EvalVStep`. -/
theorem EvalVStep.det {M N₁ N₂ : Term} (h1 : EvalVStep M N₁) (h2 : EvalVStep M N₂) : N₁ = N₂ := by
  induction h1 generalizing N₂ with
  | betaV M V hV =>
    cases h2 with
    | betaV _ _ _ => rfl
    | appL hM => exact False.elim (hM.not_of_isVal (isVal_lam _))
    | appR _ hN => exact False.elim (hN.not_of_isVal hV)
  | appL hM ih =>
    cases h2 with
    | betaV _ _ _ => exact False.elim (hM.not_of_isVal (isVal_lam _))
    | appL hM' => rw [ih hM']
    | appR hV _ => exact False.elim (hM.not_of_isVal hV)
  | appR hV hN ih =>
    cases h2 with
    | betaV _ _ hV' => exact False.elim (hN.not_of_isVal hV')
    | appL hM => exact False.elim (hM.not_of_isVal hV)
    | appR _ hN' => rw [ih hN']

/-- Exact equivalence between the computable function `evalVStep` and the inductive `EvalVStep`. -/
theorem evalVStep_eq_some_iff (M N : Term) : evalVStep M = some N ↔ EvalVStep M N := by
  constructor
  · intro h
    induction M generalizing N with
    | var _ => simp [evalVStep] at h
    | lam _ => simp [evalVStep] at h
    | app A B ihA ihB =>
      simp only [evalVStep] at h
      cases hA : evalVStep A with
      | some A' =>
        rw [hA] at h
        injection h with hEq
        rw [← hEq]
        exact .appL (ihA A' hA)
      | none =>
        rw [hA] at h
        cases hAv : isValBool A with
        | false => simp [hAv] at h
        | true =>
          have hAVal : IsVal A := (isValBool_eq_true_iff A).mp hAv
          simp only [hAv, ↓reduceIte] at h
          cases hB : evalVStep B with
          | some B' =>
            rw [hB] at h
            injection h with hEq
            rw [← hEq]
            exact .appR hAVal (ihB B' hB)
          | none =>
            rw [hB] at h
            cases A with
            | var _ => simp at h
            | app _ _ => simp at h
            | lam body =>
              cases hBv : isValBool B with
              | false => simp [hBv] at h
              | true =>
                simp only [hBv, ↓reduceIte, Option.some.injEq] at h
                rw [← h]
                exact .betaV body B ((isValBool_eq_true_iff B).mp hBv)
  · intro h
    induction h with
    | betaV body V hV =>
      have hVv : isValBool V = true := (isValBool_eq_true_iff V).mpr hV
      have hLam : isValBool (.lam body) = true := rfl
      simp [evalVStep, evalVStep_of_isVal hV, hLam, hVv]
    | appL _ ih =>
      simp [evalVStep, ih]
    | appR hV _ ih =>
      have hVv : isValBool _ = true := (isValBool_eq_true_iff _).mpr hV
      simp [evalVStep, evalVStep_of_isVal hV, hVv, ih]

/-- Every `EvalVStep` is a `BetaVStep`. -/
theorem EvalVStep.toBetaVStep {M N : Term} (h : EvalVStep M N) : BetaVStep M N := by
  induction h with
  | betaV M V hV => exact .betaV M V hV
  | appL _ ih => exact .appL ih
  | appR _ _ ih => exact .appR ih

/-- Every `EvalVStar` embeds into `BetaVStar`. -/
theorem EvalVStar.toBetaVStar {M N : Term} (h : EvalVStar M N) : BetaVStar M N :=
  h.mono (fun _ _ => EvalVStep.toBetaVStep)

/-- `EvalVStar` congruence in the left argument of `app`. -/
theorem EvalVStar.appL {M M' N : Term} (h : EvalVStar M M') : EvalVStar (.app M N) (.app M' N) :=
  h.map (fun t => Term.app t N) (fun _ _ => EvalVStep.appL)

/-- `EvalVStar` congruence in the right argument of `app` once the function is a value. -/
theorem EvalVStar.appR {V N N' : Term} (hV : IsVal V) (h : EvalVStar N N') :
    EvalVStar (.app V N) (.app V N') :=
  h.map (fun t => Term.app V t) (fun _ _ => EvalVStep.appR hV)

/-- Determinism of `EvalV`: a term evaluates to at most one call-by-value result. -/
theorem EvalV.det {M V₁ V₂ : Term} (h1 : EvalV M V₁) (h2 : EvalV M V₂) : V₁ = V₂ := by
  rcases h1 with ⟨hs1, hv1⟩
  rcases h2 with ⟨hs2, hv2⟩
  induction hs1 with
  | refl _ =>
    cases hs2 with
    | refl _ => rfl
    | head hstep _ => exact False.elim (hstep.not_of_isVal hv1)
  | head hstep1 _ ih =>
    cases hs2 with
    | refl _ => exact False.elim (hstep1.not_of_isVal hv2)
    | head hstep2 hs2' =>
      rw [hstep1.det hstep2] at ih
      exact ih hv1 hs2'

/-- Soundness of fuel-bounded computable CBV evaluation into `EvalVStar`. -/
theorem evalVFuel_to_evalVStar (k : Nat) (M : Term) : EvalVStar M (evalVFuel k M) := by
  induction k generalizing M with
  | zero => exact .refl M
  | succ k ih =>
    simp only [evalVFuel]
    cases h : evalVStep M with
    | none => exact .refl M
    | some M' => exact .head ((evalVStep_eq_some_iff M M').mp h) (ih M')

/-- Soundness of fuel-bounded computable CBV evaluation into `EvalV` when a value is reached. -/
theorem evalVFuel_to_evalV {k : Nat} {M V : Term}
    (heq : evalVFuel k M = V) (hV : isValBool V = true) : EvalV M V := by
  refine ⟨?_, (isValBool_eq_true_iff V).mp hV⟩
  rw [← heq]
  exact evalVFuel_to_evalVStar k M

/-- Deterministic weak call-by-name one-step transition (Plotkin 1975 §5):
contracts `(λ. M) N ↦_n M[N/0]` without evaluating `N`, reducing only the function position. -/
inductive EvalNStep : Term → Term → Prop where
  -- Standard call-by-name contraction `(λ. M) N ↦_n M[N/0]`.
  | betaN (M N : Term) : EvalNStep (.app (.lam M) N) (subst0 N M)
  -- Reduce the function position of an application.
  | appL {M M' N : Term} : EvalNStep M M' → EvalNStep (.app M N) (.app M' N)

/-- Multi-step weak call-by-name reduction. -/
abbrev EvalNStar : Term → Term → Prop := ReflTrans EvalNStep

/-- Weak call-by-name evaluation relation `EvalN M V`: `M` evaluates to value `V`. -/
def EvalN (M V : Term) : Prop :=
  EvalNStar M V ∧ IsVal V

/-- Computable single step of the deterministic weak CBN evaluator. -/
def evalNStep : Term → Option Term
  | .var _ => none
  | .lam _ => none
  | .app (.lam body) arg => some (subst0 arg body)
  | .app M N =>
    match evalNStep M with
    | some M' => some (.app M' N)
    | none => none

/-- Fuel-bounded computable weak CBN evaluator. -/
def evalNFuel : Nat → Term → Term
  | 0, t => t
  | k + 1, t =>
    match evalNStep t with
    | some t' => evalNFuel k t'
    | none => t

/-- Values cannot take an `EvalNStep`. -/
theorem EvalNStep.not_of_isVal {V N : Term} (hV : IsVal V) (h : EvalNStep V N) : False := by
  cases h <;> exact hV

/-- Determinism of `EvalNStep`. -/
theorem EvalNStep.det {M N₁ N₂ : Term} (h1 : EvalNStep M N₁) (h2 : EvalNStep M N₂) : N₁ = N₂ := by
  induction h1 generalizing N₂ with
  | betaN M N =>
    cases h2 with
    | betaN _ _ => rfl
    | appL hM => exact False.elim (hM.not_of_isVal (isVal_lam _))
  | appL hM ih =>
    cases h2 with
    | betaN _ _ => exact False.elim (hM.not_of_isVal (isVal_lam _))
    | appL hM' => rw [ih hM']

/-- Exact equivalence between the computable function `evalNStep` and the inductive `EvalNStep`. -/
theorem evalNStep_eq_some_iff (M N : Term) : evalNStep M = some N ↔ EvalNStep M N := by
  constructor
  · intro h
    induction M generalizing N with
    | var _ => simp [evalNStep] at h
    | lam _ => simp [evalNStep] at h
    | app A B ihA _ =>
      cases A with
      | lam body =>
        simp only [evalNStep, Option.some.injEq] at h
        rw [← h]
        exact .betaN body B
      | var _ => simp [evalNStep] at h
      | app A₁ A₂ =>
        simp only [evalNStep] at h
        cases hA : evalNStep (.app A₁ A₂) with
        | none => simp [hA] at h
        | some A' =>
          rw [hA] at h
          injection h with hEq
          rw [← hEq]
          exact .appL (ihA A' hA)
  · intro h
    induction h with
    | betaN _ _ => rfl
    | appL hM ih =>
      cases hM with
      | betaN _ _ => simp [evalNStep]
      | appL _ => simp only [evalNStep]; rw [ih]

/-- Every `EvalNStep` is a `BetaStep`. -/
theorem EvalNStep.toBetaStep {M N : Term} (h : EvalNStep M N) : BetaStep M N := by
  induction h with
  | betaN M N => exact .beta M N
  | appL _ ih => exact .appL ih

/-- Every `EvalNStar` embeds into `BetaStar`. -/
theorem EvalNStar.toBetaStar {M N : Term} (h : EvalNStar M N) : BetaStar M N :=
  h.mono (fun _ _ => EvalNStep.toBetaStep)

/-- `EvalNStar` congruence in the left argument of `app`. -/
theorem EvalNStar.appL {M M' N : Term} (h : EvalNStar M M') : EvalNStar (.app M N) (.app M' N) :=
  h.map (fun t => Term.app t N) (fun _ _ => EvalNStep.appL)

/-- Determinism of `EvalN`: a term evaluates to at most one call-by-name result. -/
theorem EvalN.det {M V₁ V₂ : Term} (h1 : EvalN M V₁) (h2 : EvalN M V₂) : V₁ = V₂ := by
  rcases h1 with ⟨hs1, hv1⟩
  rcases h2 with ⟨hs2, hv2⟩
  induction hs1 with
  | refl _ =>
    cases hs2 with
    | refl _ => rfl
    | head hstep _ => exact False.elim (hstep.not_of_isVal hv1)
  | head hstep1 _ ih =>
    cases hs2 with
    | refl _ => exact False.elim (hstep1.not_of_isVal hv2)
    | head hstep2 hs2' =>
      rw [hstep1.det hstep2] at ih
      exact ih hv1 hs2'

/-- Soundness of fuel-bounded computable CBN evaluation into `EvalNStar`. -/
theorem evalNFuel_to_evalNStar (k : Nat) (M : Term) : EvalNStar M (evalNFuel k M) := by
  induction k generalizing M with
  | zero => exact .refl M
  | succ k ih =>
    simp only [evalNFuel]
    cases h : evalNStep M with
    | none => exact .refl M
    | some M' => exact .head ((evalNStep_eq_some_iff M M').mp h) (ih M')

/-- Soundness of fuel-bounded computable CBN evaluation into `EvalN` when a value is reached. -/
theorem evalNFuel_to_evalN {k : Nat} {M V : Term}
    (heq : evalNFuel k M = V) (hV : isValBool V = true) : EvalN M V := by
  refine ⟨?_, (isValBool_eq_true_iff V).mp hV⟩
  rw [← heq]
  exact evalNFuel_to_evalNStar k M

/-! ## Section 4: Flagship Theorem 1 — Church–Rosser Confluence of `λ_v` (Plotkin 1975 Theorem 1) -/

/-- Parallel `β_v`-reduction `ParBetaV M N`: simultaneously contracts any subset of existing
call-by-value `β_v`-redexes `(λ. M) V` (with `IsVal V`). -/
inductive ParBetaV : Term → Term → Prop where
  -- Variables reduce to themselves.
  | var (n : Nat) : ParBetaV (.var n) (.var n)
  -- Parallel reduction under `λ`.
  | lam {M M' : Term} : ParBetaV M M' → ParBetaV (.lam M) (.lam M')
  -- Structural application congruence.
  | app {M M' N N' : Term} : ParBetaV M M' → ParBetaV N N' → ParBetaV (.app M N) (.app M' N')
  -- Simultaneous contraction of a `β_v`-redex whose argument `V` is a value.
  | betaV {M M' V V' : Term} (hV : IsVal V) :
      ParBetaV M M' → ParBetaV V V' → ParBetaV (.app (.lam M) V) (subst0 V' M')

/-- Reflexivity of `ParBetaV`. -/
theorem ParBetaV.refl (M : Term) : ParBetaV M M := by
  induction M with
  | var n => exact .var n
  | lam M ih => exact .lam ih
  | app M N ihM ihN => exact .app ihM ihN

/-- `ParBetaV` preserves `IsVal` (Plotkin 1975 Lemma 2): values only parallel-reduce to values. -/
theorem ParBetaV.preserves_isVal {M N : Term} (h : ParBetaV M N) (hM : IsVal M) : IsVal N := by
  cases h with
  | var _ => trivial
  | lam _ => trivial
  | app _ _ => exact False.elim hM
  | betaV _ _ _ => exact False.elim hM

/-- Every one-step `BetaVStep` is a `ParBetaV` step. -/
theorem BetaVStep.toParBetaV {M N : Term} (h : BetaVStep M N) : ParBetaV M N := by
  induction h with
  | betaV M V hV => exact .betaV hV (.refl M) (.refl V)
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih

/-- Every `ParBetaV` step simulates in `BetaVStar`. -/
theorem ParBetaV.toBetaVStar {M N : Term} (h : ParBetaV M N) : BetaVStar M N := by
  induction h with
  | var n => exact .refl (Term.var n)
  | lam _ ih => exact ih.lam
  | app _ _ ihM ihN => exact ihM.app ihN
  | betaV hV _ hVV' ihM ihV =>
    have hV' : IsVal _ := hVV'.preserves_isVal hV
    exact ((ihM.lam).app ihV).trans (.single (.betaV _ _ hV'))

/-- `ParBetaV` is stable under variable renaming. -/
theorem parBetaV_ren {M N : Term} (h : ParBetaV M N) (ρ : Nat → Nat) :
    ParBetaV (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | var n => exact .var (ρ n)
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | betaV hV _ _ ihM ihV =>
    simp only [ren, ren_subst0]
    exact .betaV (hV.ren ρ) (ihM (liftRen ρ)) (ihV ρ)

/-- Parallel value-substitution lemma for `ParBetaV` (Plotkin 1975 Lemma 3):
if `M ⇒_v M'`, `σ` maps every variable to a value, and `∀ n, σ n ⇒_v σ' n`,
then `subst σ M ⇒_v subst σ' M'`. -/
theorem parBetaV_subst {M M' : Term} (hM : ParBetaV M M')
    {σ σ' : Nat → Term} (hσVal : IsValSubst σ) (hσ : ∀ n, ParBetaV (σ n) (σ' n)) :
    ParBetaV (subst σ M) (subst σ' M') := by
  induction hM generalizing σ σ' with
  | var n => exact hσ n
  | lam _ ih =>
    apply ParBetaV.lam
    apply ih hσVal.lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parBetaV_ren (hσ k) Nat.succ
  | app _ _ ihM ihN => exact .app (ihM hσVal hσ) (ihN hσVal hσ)
  | betaV hV _ _ ihM ihV =>
    simp only [subst, subst_subst0]
    refine .betaV (hV.subst hσVal) ?_ (ihV hσVal hσ)
    apply ihM hσVal.lift
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parBetaV_ren (hσ k) Nat.succ

/-- Single parallel value-substitution lemma: if `M ⇒_v M'`, `V ⇒_v V'`, and `IsVal V`,
then `subst0 V M ⇒_v subst0 V' M'`. -/
theorem parBetaV_subst0 {M M' V V' : Term} (hV : IsVal V)
    (hM : ParBetaV M M') (hVV' : ParBetaV V V') :
    ParBetaV (subst0 V M) (subst0 V' M') := by
  apply parBetaV_subst hM (isValSubst_cons hV)
  intro n
  cases n with
  | zero => exact hVV'
  | succ k => exact .var k

/-- Takahashi-style complete `β_v`-development `completeDevV t`: simultaneously contracts
every `β_v`-redex `(λ. M) V` (with `IsVal V`) currently visible in `t`. -/
def completeDevV : Term → Term
  | .var n => .var n
  | .lam M => .lam (completeDevV M)
  | .app (.lam M) N =>
    if isValBool N then subst0 (completeDevV N) (completeDevV M)
    else .app (.lam (completeDevV M)) (completeDevV N)
  | .app M N => .app (completeDevV M) (completeDevV N)

/-- `completeDevV` preserves `IsVal`. -/
theorem IsVal.completeDevV {t : Term} (ht : IsVal t) : IsVal (completeDevV t) := by
  cases t with
  | var _ => trivial
  | lam _ => trivial
  | app _ _ => exact False.elim ht

/-- Inversion of `ParBetaV (.lam M) N`: `N` must be `.lam M'` with `ParBetaV M M'`. -/
theorem parBetaV_lam_inv {M N : Term} (h : ParBetaV (.lam M) N) :
    ∃ M', N = .lam M' ∧ ParBetaV M M' := by
  cases h with
  | lam hM => exact ⟨_, rfl, hM⟩

/-- Takahashi triangle lemma for `ParBetaV`: every parallel `β_v`-reduct `N` of `M`
parallel-reduces in one step to `completeDevV M`. -/
theorem parBetaV_completeDevV {M N : Term} (h : ParBetaV M N) :
    ParBetaV N (completeDevV M) := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | @app A A' B B' hA hB ihA ihB =>
    cases A with
    | var n => exact .app ihA ihB
    | app A₁ A₂ => exact .app ihA ihB
    | lam M =>
      obtain ⟨M', rfl, hMM'⟩ := parBetaV_lam_inv hA
      have ihM : ParBetaV M' (completeDevV M) := by
        cases ihA with
        | lam hM' => exact hM'
      cases hBv : isValBool B with
      | false =>
        simp only [completeDevV, hBv, Bool.false_eq_true, ↓reduceIte]
        exact .app (.lam ihM) ihB
      | true =>
        have hBVal : IsVal B := (isValBool_eq_true_iff B).mp hBv
        have hB'Val : IsVal B' := hB.preserves_isVal hBVal
        simp only [completeDevV, hBv, ↓reduceIte]
        exact .betaV hB'Val ihM ihB
  | @betaV M M' V V' hV _ hVV' ihM ihV =>
    have hVv : isValBool V = true := (isValBool_eq_true_iff V).mpr hV
    have hV'Val : IsVal V' := hVV'.preserves_isVal hV
    simp only [completeDevV, hVv, ↓reduceIte]
    exact parBetaV_subst0 hV'Val ihM ihV

/-- One-step diamond property for `ParBetaV`. -/
theorem parBetaV_diamond : Diamond ParBetaV := by
  intro a b c hab hac
  exact ⟨completeDevV a, parBetaV_completeDevV hab, parBetaV_completeDevV hac⟩

/-- **Flagship Theorem 1a (Plotkin 1975 Theorem 1 — Confluence of `λ_v`):**
Full call-by-value `λ_v`-reduction (`BetaVStep`) is confluent. -/
theorem plotkin75_lambda_v_confluent : Confluent BetaVStep :=
  confluent_of_sandwich
    (fun _ _ => BetaVStep.toParBetaV)
    (fun _ _ => ParBetaV.toBetaVStar)
    parBetaV_diamond

/-- **Flagship Theorem 1b (Plotkin 1975 Theorem 1 — Church–Rosser Theorem for `λ_v`):**
Every `λ_v`-conversion `BetaVConv M N` is joinable by `BetaVStar`. -/
theorem plotkin75_lambda_v_church_rosser : ChurchRosser BetaVStep :=
  confluent_implies_churchRosser plotkin75_lambda_v_confluent

/-- **Unique `β_v`-Normal Forms:** Any two `λ_v`-convertible `β_v`-normal forms are identical. -/
theorem plotkin75_lambda_v_unique_nf {M N : Term}
    (hconv : BetaVConv M N)
    (hM : IsNormalForm BetaVStep M) (hN : IsNormalForm BetaVStep N) :
    M = N :=
  unique_normal_form_of_confluent plotkin75_lambda_v_confluent hconv hM hN

/-- Every variable is a `β_v`-normal form. -/
theorem isNormalForm_betaV_var (n : Nat) : IsNormalForm BetaVStep (.var n) := by
  intro t h
  cases h

/-- Canonical identity combinator `I = λ. 0`. -/
def idTerm : Term := .lam (.var 0)

/-- Canonical Church true combinator `K = λ. λ. 1`. -/
def trueTerm : Term := .lam (.lam (.var 1))

/-- Canonical Church false combinator `K I = λ. λ. 0`. -/
def falseTerm : Term := .lam (.lam (.var 0))

/-- `idTerm` is a `β_v`-normal form. -/
theorem isNormalForm_betaV_idTerm : IsNormalForm BetaVStep idTerm := by
  intro t h
  cases h with
  | lam h' => cases h'

/-- `trueTerm` is a `β_v`-normal form. -/
theorem isNormalForm_betaV_trueTerm : IsNormalForm BetaVStep trueTerm := by
  intro t h
  cases h with
  | lam h1 =>
    cases h1 with
    | lam h2 => cases h2

/-- `falseTerm` is a `β_v`-normal form. -/
theorem isNormalForm_betaV_falseTerm : IsNormalForm BetaVStep falseTerm := by
  intro t h
  cases h with
  | lam h1 =>
    cases h1 with
    | lam h2 => cases h2

/-- **Consistency of `λ_v`:** `K = λx. λy. x` and `K I = λx. λy. y` are not `λ_v`-convertible. -/
theorem plotkin75_lambda_v_consistent : ¬ BetaVConv trueTerm falseTerm := by
  intro h
  have heq := plotkin75_lambda_v_unique_nf h isNormalForm_betaV_trueTerm isNormalForm_betaV_falseTerm
  cases heq

/-- Standard parallel `β`-reduction `ParBeta` (for full `λ_β` confluence). -/
inductive ParBeta : Term → Term → Prop where
  -- Variables reduce to themselves.
  | var (n : Nat) : ParBeta (.var n) (.var n)
  -- Parallel reduction under `λ`.
  | lam {M M' : Term} : ParBeta M M' → ParBeta (.lam M) (.lam M')
  -- Structural application congruence.
  | app {M M' N N' : Term} : ParBeta M M' → ParBeta N N' → ParBeta (.app M N) (.app M' N')
  -- Simultaneous contraction of an arbitrary `β`-redex.
  | beta {M M' N N' : Term} : ParBeta M M' → ParBeta N N' → ParBeta (.app (.lam M) N) (subst0 N' M')

/-- Reflexivity of `ParBeta`. -/
theorem ParBeta.refl (M : Term) : ParBeta M M := by
  induction M with
  | var n => exact .var n
  | lam M ih => exact .lam ih
  | app M N ihM ihN => exact .app ihM ihN

/-- Every one-step `BetaStep` is a `ParBeta` step. -/
theorem BetaStep.toParBeta {M N : Term} (h : BetaStep M N) : ParBeta M N := by
  induction h with
  | beta M N => exact .beta (.refl M) (.refl N)
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih

/-- Every `ParBeta` step simulates in `BetaStar`. -/
theorem ParBeta.toBetaStar {M N : Term} (h : ParBeta M N) : BetaStar M N := by
  induction h with
  | var n => exact .refl (Term.var n)
  | lam _ ih => exact ih.lam
  | app _ _ ihM ihN => exact ihM.app ihN
  | beta _ _ ihM ihN => exact ((ihM.lam).app ihN).trans (.single (.beta _ _))

/-- `ParBeta` is stable under variable renaming. -/
theorem parBeta_ren {M N : Term} (h : ParBeta M N) (ρ : Nat → Nat) :
    ParBeta (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | var n => exact .var (ρ n)
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | beta _ _ ihM ihN =>
    simp only [ren, ren_subst0]
    exact .beta (ihM (liftRen ρ)) (ihN ρ)

/-- Parallel substitution lemma for `ParBeta`. -/
theorem parBeta_subst {M M' : Term} (hM : ParBeta M M')
    {σ σ' : Nat → Term} (hσ : ∀ n, ParBeta (σ n) (σ' n)) :
    ParBeta (subst σ M) (subst σ' M') := by
  induction hM generalizing σ σ' with
  | var n => exact hσ n
  | lam _ ih =>
    apply ParBeta.lam
    apply ih
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parBeta_ren (hσ k) Nat.succ
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)
  | beta _ _ ihM ihN =>
    simp only [subst, subst_subst0]
    refine .beta ?_ (ihN hσ)
    apply ihM
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parBeta_ren (hσ k) Nat.succ

/-- Single parallel substitution lemma for `ParBeta`. -/
theorem parBeta_subst0 {M M' N N' : Term} (hM : ParBeta M M') (hN : ParBeta N N') :
    ParBeta (subst0 N M) (subst0 N' M') := by
  apply parBeta_subst hM
  intro n
  cases n with
  | zero => exact hN
  | succ k => exact .var k

/-- Takahashi complete `β`-development for full `λ_β`. -/
def completeDevBeta : Term → Term
  | .var n => .var n
  | .lam M => .lam (completeDevBeta M)
  | .app (.lam M) N => subst0 (completeDevBeta N) (completeDevBeta M)
  | .app M N => .app (completeDevBeta M) (completeDevBeta N)

/-- Inversion of `ParBeta (.lam M) N`. -/
theorem parBeta_lam_inv {M N : Term} (h : ParBeta (.lam M) N) :
    ∃ M', N = .lam M' ∧ ParBeta M M' := by
  cases h with
  | lam hM => exact ⟨_, rfl, hM⟩

/-- Triangle lemma for `ParBeta`. -/
theorem parBeta_completeDevBeta {M N : Term} (h : ParBeta M N) :
    ParBeta N (completeDevBeta M) := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | @app A A' B B' hA _ ihA ihB =>
    cases A with
    | var _ => exact .app ihA ihB
    | app _ _ => exact .app ihA ihB
    | lam M =>
      obtain ⟨M', rfl, _⟩ := parBeta_lam_inv hA
      have ihM : ParBeta M' (completeDevBeta M) := by
        cases ihA with
        | lam hM' => exact hM'
      exact .beta ihM ihB
  | beta _ _ ihM ihN => exact parBeta_subst0 ihM ihN

/-- Confluence of full `λ_β` (`BetaStep`), used alongside `λ_v` confluence for equational comparisons. -/
theorem lambda_beta_confluent : Confluent BetaStep :=
  confluent_of_sandwich
    (fun _ _ => BetaStep.toParBeta)
    (fun _ _ => ParBeta.toBetaStar)
    (fun a _ _ hab hac => ⟨completeDevBeta a, parBeta_completeDevBeta hab, parBeta_completeDevBeta hac⟩)

/-- Church–Rosser property for full `λ_β`. -/
theorem lambda_beta_church_rosser : ChurchRosser BetaStep :=
  confluent_implies_churchRosser lambda_beta_confluent

end PNP.Plotkin75CBVLambdaCore
