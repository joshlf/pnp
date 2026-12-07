/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ACCL91LambdaSigmaSyntaxCore

set_option autoImplicit false

/-!
# Abadi–Cardelli–Curien–Lévy (1991) `σ`-Calculus Strong Normalization & Confluence

This module establishes the two core metatheorems of the substitution subcalculus `σ` of
Martín Abadi, Luca Cardelli, Pierre-Louis Curien, and Jean-Jacques Lévy,
*"Explicit substitutions"*, *Journal of Functional Programming* **1**(4):375–416 (October 1991),
`doi:10.1017/s0956796800000186` (Section 3, Propositions 3.1–3.2):

## Main Definitions and Results

1. **Abstract Rewriting & Newman's Lemma (`RedStar`, `SN`, `WCR`, `Confluent`, `newman_lemma`):**
   - Self-contained constructive proof of Newman's Lemma: every strongly normalizing, locally
     confluent abstract reduction system is confluent with unique normal forms.
2. **`λ`-Depth Quasi-Model & Closed-Form Exponential Measure for `σ \ {Abs}`:**
   - `lamDepthT` / `lamDepthS`: weakly decreasing quasi-model on all 10 `σ`-rules that strictly
     drops on the recursive closure created by `Abs`.
   - `expWeightT` / `expWeightS`: closed-form exponential measure (`clos a s ↦ s ^ a`,
     `comp s t ↦ t ^ s`) strictly decreasing on all 9 non-`Abs` rules of `σ \ {Abs}`.
3. **Flagship Theorem 1 — Unconditional Strong Normalization of `σ` (`SN_sigma`):**
   - Stratified `λ`-depth + combined subterm/reduction accessibility (`acc_comb_of_sn`,
     `clos_comp_sn_at_level`, `sn_sigma_by_lamDepth`) proving unconditional strong normalization
     for every `LTerm` (`SN_sigmaT`) and every `LSubst` (`SN_sigmaS`).
   - Complete computable 1-step reduct enumerators (`sigmaReductsT`, `sigmaReductsS`) yielding
     constructive `ℕ`-valued strict Lyapunov measures `sigmaRankT : LTerm → Nat` and
     `sigmaRankS : LSubst → Nat` with `SigmaStepT a a' → sigmaRankT a' < sigmaRankT a` and
     `SigmaStepS s s' → sigmaRankS s' < sigmaRankS s`.
4. **Flagship Theorem 2 — Confluence of `σ` (`Confluent_sigma`) & Unique Pure `σ`-Normal Forms:**
   - Explicit joinability proofs for all 10 critical pairs (`Clos` × `{VarId, VarCons, App, Abs,
     Clos}` and `Ass` × `{IdL, ShiftId, ShiftCons, Map, Ass}`), yielding local confluence
     `WCR_sigmaT` / `WCR_sigmaS`.
   - Newman's Lemma + `SN_sigma` yields global confluence `Confluent_sigmaT` / `Confluent_sigmaS`,
     unique normal forms, `sigmaStarT_to_embedPure_nfSigma : SigmaStarT a (embedPure (nfSigma a))`,
     exact pure-term normal-form characterization `sigma_unique_pure_nf`, and decidable
     `σ`-convertibility `sigmaConvT_iff_nfSigma_eq`.

## Prior Art Credit

Strong normalization and confluence of `σ` originate in Hardin & Laville (1986), Abadi, Cardelli,
Curien, & Lévy (POPL 1990 / *JFP* 1991, `doi:10.1017/s0956796800000186`), Zantema (1995,
semantic labelling), and Curien, Hardin, & Lévy (*JACM* 1996).
-/

namespace PNP.ACCL91SigmaConfluenceSNCore

open PNP.ACCL91LambdaSigmaSyntaxCore

/-! ## Section 1: Abstract Reduction Systems & Newman's Lemma -/

/-- Reflexive-transitive closure of an arbitrary binary relation `R`. -/
inductive RedStar {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : RedStar R x x
  | head {x y z : α} : R x y → RedStar R y z → RedStar R x z

/-- Single-step embedding into `RedStar`. -/
theorem RedStar.single {α : Type} {R : α → α → Prop} {x y : α} (h : R x y) : RedStar R x y :=
  .head h (.refl y)

/-- Transitivity of `RedStar`. -/
theorem RedStar.trans {α : Type} {R : α → α → Prop} {x y z : α}
    (h₁ : RedStar R x y) (h₂ : RedStar R y z) : RedStar R x z := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

/-- Strong normalization (well-foundedness of reverse reduction) at element `x`. -/
def SN {α : Type} (R : α → α → Prop) (x : α) : Prop :=
  Acc (fun y z => R z y) x

/-- Joinability of `y` and `z` under `RedStar R`. -/
def Joinable {α : Type} (R : α → α → Prop) (y z : α) : Prop :=
  ∃ w, RedStar R y w ∧ RedStar R z w

/-- Local confluence (weak Church–Rosser property, WCR). -/
def WCR {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y → R x z → Joinable R y z

/-- Global confluence (Church–Rosser property). -/
def Confluent {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y z, RedStar R x y → RedStar R x z → Joinable R y z

/-- Normal form predicate for an abstract reduction relation `R`. -/
def NormalForm {α : Type} (R : α → α → Prop) (x : α) : Prop :=
  ∀ y, ¬ R x y

/-- A normal form has no multi-step reducts other than itself. -/
theorem redStar_of_normalForm {α : Type} {R : α → α → Prop} {x y : α}
    (hn : NormalForm R x) (h : RedStar R x y) : y = x := by
  cases h with
  | refl => rfl
  | head step _ => exact False.elim (hn _ step)

/-- **Newman's Lemma (`newman_lemma`):**
Every strongly normalizing and locally confluent abstract reduction relation is confluent. -/
theorem newman_lemma {α : Type} {R : α → α → Prop}
    (hsn : ∀ x, SN R x) (hwcr : WCR R) : Confluent R := by
  intro x
  have hacc := hsn x
  induction hacc with
  | intro x _ ih =>
      intro y z hxy hxz
      cases hxy with
      | refl => exact ⟨z, hxz, .refl z⟩
      | head hxy₁ hxy₂ =>
          rename_i x₁
          cases hxz with
          | refl => exact ⟨y, .refl y, .head hxy₁ hxy₂⟩
          | head hxz₁ hxz₂ =>
              rename_i x₂
              obtain ⟨u, hx₁u, hx₂u⟩ := hwcr x x₁ x₂ hxy₁ hxz₁
              obtain ⟨v, hyv, huv⟩ := ih x₁ hxy₁ y u hxy₂ hx₁u
              obtain ⟨w, hzw, hvw⟩ := ih x₂ hxz₁ z v hxz₂ (hx₂u.trans huv)
              exact ⟨w, hyv.trans hvw, hzw⟩

/-- In a confluent reduction relation, any two normal forms reachable from `x` are identical. -/
theorem confluent_normalForm_unique {α : Type} {R : α → α → Prop}
    (hconf : Confluent R) {x y z : α}
    (hxy : RedStar R x y) (hxz : RedStar R x z)
    (hny : NormalForm R y) (hnz : NormalForm R z) : y = z := by
  obtain ⟨w, hyw, hzw⟩ := hconf x y z hxy hxz
  have hy : w = y := redStar_of_normalForm hny hyw
  have hz : w = z := redStar_of_normalForm hnz hzw
  exact hy.symm.trans hz

/-! ## Section 2: `λ`-Depth Quasi-Model & Exponential Measure for `σ \ {Abs}` -/

mutual
  /-- Maximum `λ`-nesting depth of a `λσ`-term (summing across closures). -/
  def lamDepthT : LTerm → Nat
    | .one => 0
    | .app a b => max (lamDepthT a) (lamDepthT b)
    | .lam a => lamDepthT a + 1
    | .clos a s => lamDepthT a + lamDepthS s

  /-- Maximum `λ`-nesting depth of an explicit substitution (summing across compositions). -/
  def lamDepthS : LSubst → Nat
    | .id => 0
    | .shift => 0
    | .cons a s => max (lamDepthT a) (lamDepthS s)
    | .comp s t => lamDepthS s + lamDepthS t
end

mutual
  /-- Every `σ`-step on terms weakly decreases `lamDepthT`. -/
  theorem lamDepthT_mono {a b : LTerm} (h : SigmaStepT a b) : lamDepthT b ≤ lamDepthT a := by
    cases h with
    | varId => simp [lamDepthT, lamDepthS]
    | varCons _ s => simp only [lamDepthT, lamDepthS, Nat.zero_add]; exact Nat.le_max_left _ _
    | appDist a b s =>
        simp only [lamDepthT]
        omega
    | absDist a s =>
        simp only [lamDepthT, lamDepthS]
        omega
    | closComp a s t =>
        simp only [lamDepthT, lamDepthS]
        omega
    | appL b h =>
        have ih := lamDepthT_mono h
        simp only [lamDepthT]
        omega
    | appR a h =>
        have ih := lamDepthT_mono h
        simp only [lamDepthT]
        omega
    | lam h =>
        have ih := lamDepthT_mono h
        simp only [lamDepthT]
        omega
    | closL s h =>
        have ih := lamDepthT_mono h
        simp only [lamDepthT]
        omega
    | closR a h =>
        have ih := lamDepthS_mono h
        simp only [lamDepthT]
        omega

  /-- Every `σ`-step on substitutions weakly decreases `lamDepthS`. -/
  theorem lamDepthS_mono {s t : LSubst} (h : SigmaStepS s t) : lamDepthS t ≤ lamDepthS s := by
    cases h with
    | idL _ => simp [lamDepthS]
    | shiftId => simp [lamDepthS]
    | shiftCons a _ => simp only [lamDepthS, Nat.zero_add]; exact Nat.le_max_right _ _
    | mapCons a s t =>
        simp only [lamDepthT, lamDepthS]
        omega
    | assComp s t u =>
        simp only [lamDepthS]
        omega
    | consL s h =>
        have ih := lamDepthT_mono h
        simp only [lamDepthS]
        omega
    | consR a h =>
        have ih := lamDepthS_mono h
        simp only [lamDepthS]
        omega
    | compL t h =>
        have ih := lamDepthS_mono h
        simp only [lamDepthS]
        omega
    | compR s h =>
        have ih := lamDepthS_mono h
        simp only [lamDepthS]
        omega
end

mutual
  /-- One-step reduction in the 9-rule subcalculus `σ \ {Abs}` on terms. -/
  inductive SigmaNoAbsStepT : LTerm → LTerm → Prop
    | varId : SigmaNoAbsStepT (.clos .one .id) .one
    | varCons (a : LTerm) (s : LSubst) : SigmaNoAbsStepT (.clos .one (.cons a s)) a
    | appDist (a b : LTerm) (s : LSubst) :
        SigmaNoAbsStepT (.clos (.app a b) s) (.app (.clos a s) (.clos b s))
    | closComp (a : LTerm) (s t : LSubst) :
        SigmaNoAbsStepT (.clos (.clos a s) t) (.clos a (.comp s t))
    | appL {a a' : LTerm} (b : LTerm) :
        SigmaNoAbsStepT a a' → SigmaNoAbsStepT (.app a b) (.app a' b)
    | appR (a : LTerm) {b b' : LTerm} :
        SigmaNoAbsStepT b b' → SigmaNoAbsStepT (.app a b) (.app a b')
    | lam {a a' : LTerm} : SigmaNoAbsStepT a a' → SigmaNoAbsStepT (.lam a) (.lam a')
    | closL {a a' : LTerm} (s : LSubst) :
        SigmaNoAbsStepT a a' → SigmaNoAbsStepT (.clos a s) (.clos a' s)
    | closR (a : LTerm) {s s' : LSubst} :
        SigmaNoAbsStepS s s' → SigmaNoAbsStepT (.clos a s) (.clos a s')

  /-- One-step reduction in the 9-rule subcalculus `σ \ {Abs}` on substitutions. -/
  inductive SigmaNoAbsStepS : LSubst → LSubst → Prop
    | idL (s : LSubst) : SigmaNoAbsStepS (.comp .id s) s
    | shiftId : SigmaNoAbsStepS (.comp .shift .id) .shift
    | shiftCons (a : LTerm) (s : LSubst) : SigmaNoAbsStepS (.comp .shift (.cons a s)) s
    | mapCons (a : LTerm) (s t : LSubst) :
        SigmaNoAbsStepS (.comp (.cons a s) t) (.cons (.clos a t) (.comp s t))
    | assComp (s t u : LSubst) :
        SigmaNoAbsStepS (.comp (.comp s t) u) (.comp s (.comp t u))
    | consL {a a' : LTerm} (s : LSubst) :
        SigmaNoAbsStepT a a' → SigmaNoAbsStepS (.cons a s) (.cons a' s)
    | consR (a : LTerm) {s s' : LSubst} :
        SigmaNoAbsStepS s s' → SigmaNoAbsStepS (.cons a s) (.cons a s')
    | compL {s s' : LSubst} (t : LSubst) :
        SigmaNoAbsStepS s s' → SigmaNoAbsStepS (.comp s t) (.comp s' t)
    | compR (s : LSubst) {t t' : LSubst} :
        SigmaNoAbsStepS t t' → SigmaNoAbsStepS (.comp s t) (.comp s t')
end

mutual
  /-- Closed-form exponential polynomial measure on `LTerm` (always `≥ 2`),
  strictly decreasing on all 9 rules of `σ \ {Abs}`. -/
  def expWeightT : LTerm → Nat
    | .one => 2
    | .app a b => expWeightT a + expWeightT b + 1
    | .lam a => expWeightT a + 1
    | .clos a s => expWeightS s ^ expWeightT a

  /-- Closed-form exponential polynomial measure on `LSubst` (always `≥ 3`),
  strictly decreasing on all 9 rules of `σ \ {Abs}`. -/
  def expWeightS : LSubst → Nat
    | .id => 3
    | .shift => 3
    | .cons a s => expWeightT a + expWeightS s + 1
    | .comp s t => expWeightS t ^ expWeightS s
end

private theorem nat_pow_ge_base {b e : Nat} (hb : 1 ≤ b) (he : 1 ≤ e) : b ≤ b ^ e := by
  cases e with
  | zero => omega
  | succ k =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
      calc b = 1 * b := (Nat.one_mul b).symm
        _ ≤ b ^ k * b := Nat.mul_le_mul_right b hpos

private theorem nat_pow_gt_mul {s a : Nat} (hs : 3 ≤ s) (ha : 2 ≤ a) : s * a < s ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 1
      · subst hk
        rw [Nat.pow_succ, Nat.pow_one]
        have h1 : s * 2 < s * 3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have h2 : s * 3 ≤ s * s := Nat.mul_le_mul_left s hs
        omega
      · have hk2 : 2 ≤ k := by omega
        have hih := ih hk2
        rw [Nat.pow_succ]
        have h1 : s * (k + 1) ≤ s * k * s := by
          have h1a : s * (k + 1) ≤ s * (3 * k) := Nat.mul_le_mul_left s (by omega)
          have h1b : s * (3 * k) = s * k * 3 := by
            rw [Nat.mul_comm 3 k, ← Nat.mul_assoc]
          have h1c : s * k * 3 ≤ s * k * s := Nat.mul_le_mul_left (s * k) hs
          omega
        have h2 : s * k * s < s ^ k * s := Nat.mul_lt_mul_of_pos_right hih (by omega)
        omega

private theorem nat_pow_lt_pow_right {b e₁ e₂ : Nat} (hb : 2 ≤ b) (he : e₁ < e₂) :
    b ^ e₁ < b ^ e₂ :=
  Nat.pow_lt_pow_right (by omega) he

private theorem nat_pow_lt_pow_left {b₁ b₂ e : Nat} (hb : b₁ < b₂) (he : 1 ≤ e) :
    b₁ ^ e < b₂ ^ e := by
  induction e with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simpa using hb
      · have hih := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have h1 : b₁ ^ k * b₁ ≤ b₁ ^ k * b₂ := Nat.mul_le_mul_left _ (Nat.le_of_lt hb)
        have h2 : b₁ ^ k * b₂ < b₂ ^ k * b₂ := Nat.mul_lt_mul_of_pos_right hih (by omega)
        omega

mutual
  /-- Every term has `expWeightT a ≥ 2`. -/
  theorem expWeightT_ge_two (a : LTerm) : 2 ≤ expWeightT a := by
    cases a with
    | one => simp [expWeightT]
    | app a b =>
        have ha := expWeightT_ge_two a
        have hb := expWeightT_ge_two b
        simp [expWeightT]; omega
    | lam a =>
        have ha := expWeightT_ge_two a
        simp [expWeightT]; omega
    | clos a s =>
        have ha := expWeightT_ge_two a
        have hs := expWeightS_ge_three s
        have h1 := nat_pow_ge_base (b := expWeightS s) (e := expWeightT a) (by omega) (by omega)
        simp only [expWeightT]; omega

  /-- Every substitution has `expWeightS s ≥ 3`. -/
  theorem expWeightS_ge_three (s : LSubst) : 3 ≤ expWeightS s := by
    cases s with
    | id => simp [expWeightS]
    | shift => simp [expWeightS]
    | cons a s =>
        have ha := expWeightT_ge_two a
        have hs := expWeightS_ge_three s
        simp [expWeightS]; omega
    | comp s t =>
        have hs := expWeightS_ge_three s
        have ht := expWeightS_ge_three t
        have h1 := nat_pow_ge_base (b := expWeightS t) (e := expWeightS s) (by omega) (by omega)
        simp only [expWeightS]; omega
end

private theorem nat_pow_add_one_gt {s x y : Nat} (hs : 3 ≤ s) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    s ^ x + s ^ y + 1 < s ^ (x + y + 1) := by
  have hx1 : 3 ≤ s ^ x :=
    Nat.le_trans hs (nat_pow_ge_base (by omega) (by omega))
  have hy1 : 3 ≤ s ^ y :=
    Nat.le_trans hs (nat_pow_ge_base (by omega) (by omega))
  rw [Nat.pow_succ, Nat.pow_add]
  have h1 : s ^ x + s ^ y + 1 < s ^ x * s ^ y := by
    have ha : 3 * s ^ y ≤ s ^ x * s ^ y := Nat.mul_le_mul_right (s ^ y) hx1
    have hb : 3 * s ^ x ≤ s ^ x * s ^ y := by
      rw [Nat.mul_comm 3 (s ^ x)]
      exact Nat.mul_le_mul_left (s ^ x) hy1
    omega
  have h2 : s ^ x * s ^ y ≤ s ^ x * s ^ y * s := by
    calc s ^ x * s ^ y = s ^ x * s ^ y * 1 := (Nat.mul_one _).symm
      _ ≤ s ^ x * s ^ y * s := Nat.mul_le_mul_left _ (by omega)
  omega

mutual
  /-- Every single step in `σ \ {Abs}` strictly decreases the closed-form exponential measure
  `expWeightT`. -/
  theorem expWeightT_strict_decrease {a b : LTerm} (h : SigmaNoAbsStepT a b) :
      expWeightT b < expWeightT a := by
    cases h with
    | varId => decide
    | varCons _ s =>
        have ha := expWeightT_ge_two b
        have hs := expWeightS_ge_three s
        simp only [expWeightT, expWeightS]
        have h1 := nat_pow_ge_base (b := expWeightT b + expWeightS s + 1) (e := 2)
          (by omega) (by omega)
        omega
    | appDist a b s =>
        simp only [expWeightT]
        exact nat_pow_add_one_gt (expWeightS_ge_three s)
          (expWeightT_ge_two a) (expWeightT_ge_two b)
    | closComp a s t =>
        simp only [expWeightT, expWeightS]
        rw [← Nat.pow_mul]
        have hmul : expWeightS s * expWeightT a < expWeightS s ^ expWeightT a :=
          nat_pow_gt_mul (expWeightS_ge_three s) (expWeightT_ge_two a)
        exact nat_pow_lt_pow_right (by have := expWeightS_ge_three t; omega) hmul
    | appL b h =>
        have ih := expWeightT_strict_decrease h
        simp only [expWeightT]; omega
    | appR a h =>
        have ih := expWeightT_strict_decrease h
        simp only [expWeightT]; omega
    | lam h =>
        have ih := expWeightT_strict_decrease h
        simp only [expWeightT]; omega
    | closL s h =>
        have ih := expWeightT_strict_decrease h
        simp only [expWeightT]
        exact nat_pow_lt_pow_right (by have := expWeightS_ge_three s; omega) ih
    | closR a h =>
        have ih := expWeightS_strict_decrease h
        simp only [expWeightT]
        exact nat_pow_lt_pow_left ih (by have := expWeightT_ge_two a; omega)

  /-- Every single step in `σ \ {Abs}` strictly decreases the closed-form exponential measure
  `expWeightS`. -/
  theorem expWeightS_strict_decrease {s t : LSubst} (h : SigmaNoAbsStepS s t) :
      expWeightS t < expWeightS s := by
    cases h with
    | idL _ =>
        have ht := expWeightS_ge_three t
        simp only [expWeightS]
        have h1 : expWeightS t * 3 < expWeightS t ^ 3 := nat_pow_gt_mul ht (by omega)
        omega
    | shiftId => decide
    | shiftCons a _ =>
        have ha := expWeightT_ge_two a
        have ht := expWeightS_ge_three t
        simp only [expWeightS]
        have h1 := nat_pow_ge_base (b := expWeightT a + expWeightS t + 1) (e := 3)
          (by omega) (by omega)
        omega
    | mapCons a s t =>
        simp only [expWeightT, expWeightS]
        exact nat_pow_add_one_gt (expWeightS_ge_three t)
          (expWeightT_ge_two a) (by have := expWeightS_ge_three s; omega)
    | assComp s t u =>
        simp only [expWeightS]
        rw [← Nat.pow_mul]
        have hmul : expWeightS t * expWeightS s < expWeightS t ^ expWeightS s :=
          nat_pow_gt_mul (expWeightS_ge_three t) (by have := expWeightS_ge_three s; omega)
        exact nat_pow_lt_pow_right (by have := expWeightS_ge_three u; omega) hmul
    | consL s h =>
        have ih := expWeightT_strict_decrease h
        simp only [expWeightS]; omega
    | consR a h =>
        have ih := expWeightS_strict_decrease h
        simp only [expWeightS]; omega
    | compL t h =>
        have ih := expWeightS_strict_decrease h
        simp only [expWeightS]
        exact nat_pow_lt_pow_right (by have := expWeightS_ge_three t; omega) ih
    | compR s h =>
        have ih := expWeightS_strict_decrease h
        simp only [expWeightS]
        exact nat_pow_lt_pow_left ih (by have := expWeightS_ge_three s; omega)
end

/-! ## Section 3: Flagship Theorem 1 — Strong Normalization of `σ` (`SN_sigma`) -/

/-- Unified sum sort `LTerm ⊕ LSubst` for joint accessibility and subterm induction. -/
abbrev TermOrSubst := LTerm ⊕ LSubst

/-- Unified one-step `σ`-reduction on `TermOrSubst`. -/
def SigmaStepOS : TermOrSubst → TermOrSubst → Prop
  | .inl a, .inl a' => SigmaStepT a a'
  | .inr s, .inr s' => SigmaStepS s s'
  | _, _ => False

/-- Immediate strict subterm relation on `TermOrSubst` (`StrictSub child parent`). -/
inductive StrictSub : TermOrSubst → TermOrSubst → Prop
  | appL (a b : LTerm) : StrictSub (.inl a) (.inl (.app a b))
  | appR (a b : LTerm) : StrictSub (.inl b) (.inl (.app a b))
  | lam (a : LTerm) : StrictSub (.inl a) (.inl (.lam a))
  | closL (a : LTerm) (s : LSubst) : StrictSub (.inl a) (.inl (.clos a s))
  | closR (a : LTerm) (s : LSubst) : StrictSub (.inr s) (.inl (.clos a s))
  | consL (a : LTerm) (s : LSubst) : StrictSub (.inl a) (.inr (.cons a s))
  | consR (a : LTerm) (s : LSubst) : StrictSub (.inr s) (.inr (.cons a s))
  | compL (s t : LSubst) : StrictSub (.inr s) (.inr (.comp s t))
  | compR (s t : LSubst) : StrictSub (.inr t) (.inr (.comp s t))

/-- Combined reduction-or-subterm descending relation on `TermOrSubst`:
`CombRel x y` iff `y →_σ x` or `x` is an immediate strict subterm of `y`. -/
def CombRel (x y : TermOrSubst) : Prop :=
  SigmaStepOS y x ∨ StrictSub x y

/-- `lamDepthOS` lifts `lamDepthT` and `lamDepthS` to `TermOrSubst`. -/
def lamDepthOS : TermOrSubst → Nat
  | .inl a => lamDepthT a
  | .inr s => lamDepthS s

/-- `SN` on `LTerm` for `SigmaStepT`. -/
abbrev SNT (a : LTerm) : Prop := SN SigmaStepT a

/-- `SN` on `LSubst` for `SigmaStepS`. -/
abbrev SNS (s : LSubst) : Prop := SN SigmaStepS s

/-- `SN` on `TermOrSubst` for `SigmaStepOS`. -/
abbrev SNOS (x : TermOrSubst) : Prop := SN SigmaStepOS x

/-- Equivalence between `SNT a` and `SNOS (.inl a)`. -/
theorem snT_iff_snOS (a : LTerm) : SNT a ↔ SNOS (.inl a) := by
  constructor
  · intro h
    induction h with
    | intro a _ ih =>
        apply Acc.intro
        intro y hy
        cases y with
        | inl a' => exact ih a' hy
        | inr _ => exact False.elim hy
  · intro h
    generalize hx : (Sum.inl a : TermOrSubst) = x at h
    induction h generalizing a with
    | intro x _ ih =>
        subst hx
        apply Acc.intro
        intro a' ha'
        exact ih (.inl a') ha' a' rfl

/-- Equivalence between `SNS s` and `SNOS (.inr s)`. -/
theorem snS_iff_snOS (s : LSubst) : SNS s ↔ SNOS (.inr s) := by
  constructor
  · intro h
    induction h with
    | intro s _ ih =>
        apply Acc.intro
        intro y hy
        cases y with
        | inl _ => exact False.elim hy
        | inr s' => exact ih s' hy
  · intro h
    generalize hx : (Sum.inr s : TermOrSubst) = x at h
    induction h generalizing s with
    | intro x _ ih =>
        subst hx
        apply Acc.intro
        intro s' hs'
        exact ih (.inr s') hs' s' rfl

/-- `LTerm.one` is strongly normalizing under `σ`. -/
theorem snT_one : SNT .one :=
  Acc.intro LTerm.one (fun _ h => by cases h)

/-- `LSubst.id` is strongly normalizing under `σ`. -/
theorem snS_id : SNS .id :=
  Acc.intro LSubst.id (fun _ h => by cases h)

/-- `LSubst.shift` is strongly normalizing under `σ`. -/
theorem snS_shift : SNS .shift :=
  Acc.intro LSubst.shift (fun _ h => by cases h)

/-- Application preserves `SNT` (since `app` has no root `σ`-rules). -/
theorem snT_app {a b : LTerm} (ha : SNT a) (hb : SNT b) : SNT (.app a b) := by
  induction ha generalizing b with
  | intro a _ iha =>
      induction hb with
      | intro b hbs ihb =>
          apply Acc.intro
          intro r hr
          cases hr with
          | appL _ h => exact iha _ h (Acc.intro b hbs)
          | appR _ h => exact ihb _ h

/-- Abstraction preserves `SNT` (since `lam` has no root `σ`-rules). -/
theorem snT_lam {a : LTerm} (ha : SNT a) : SNT (.lam a) := by
  induction ha with
  | intro a _ ih =>
      apply Acc.intro
      intro r hr
      cases hr with
      | lam h => exact ih _ h

/-- Substitution `cons` preserves `SNS` (since `cons` has no root `σ`-rules). -/
theorem snS_cons {a : LTerm} {s : LSubst} (ha : SNT a) (hs : SNS s) : SNS (.cons a s) := by
  induction ha generalizing s with
  | intro a _ iha =>
      induction hs with
      | intro s hs ihs =>
          apply Acc.intro
          intro r hr
          cases hr with
          | consL _ h => exact iha _ h (Acc.intro s hs)
          | consR _ h => exact ihs _ h

/-- Any `σ`-step on an immediate strict subterm `x` of `y` lifts to a `σ`-step on `y` preserving
the immediate strict subterm relation. -/
theorem strictSub_lift_step {x x' y : TermOrSubst} (hsub : StrictSub x y)
    (hstep : SigmaStepOS x x') : ∃ y', SigmaStepOS y y' ∧ StrictSub x' y' := by
  cases hsub with
  | appL a b =>
      cases x' with
      | inl a' => exact ⟨.inl (.app a' b), .appL b hstep, .appL a' b⟩
      | inr _ => exact False.elim hstep
  | appR a b =>
      cases x' with
      | inl b' => exact ⟨.inl (.app a b'), .appR a hstep, .appR a b'⟩
      | inr _ => exact False.elim hstep
  | lam a =>
      cases x' with
      | inl a' => exact ⟨.inl (.lam a'), .lam hstep, .lam a'⟩
      | inr _ => exact False.elim hstep
  | closL a s =>
      cases x' with
      | inl a' => exact ⟨.inl (.clos a' s), .closL s hstep, .closL a' s⟩
      | inr _ => exact False.elim hstep
  | closR a s =>
      cases x' with
      | inl _ => exact False.elim hstep
      | inr s' => exact ⟨.inl (.clos a s'), .closR a hstep, .closR a s'⟩
  | consL a s =>
      cases x' with
      | inl a' => exact ⟨.inr (.cons a' s), .consL s hstep, .consL a' s⟩
      | inr _ => exact False.elim hstep
  | consR a s =>
      cases x' with
      | inl _ => exact False.elim hstep
      | inr s' => exact ⟨.inr (.cons a s'), .consR a hstep, .consR a s'⟩
  | compL s t =>
      cases x' with
      | inl _ => exact False.elim hstep
      | inr s' => exact ⟨.inr (.comp s' t), .compL t hstep, .compL s' t⟩
  | compR s t =>
      cases x' with
      | inl _ => exact False.elim hstep
      | inr t' => exact ⟨.inr (.comp s t'), .compR s hstep, .compR s t'⟩

/-- Every immediate strict subterm of a strongly normalizing term/substitution is strongly
normalizing. -/
theorem snOS_of_strictSub {x y : TermOrSubst} (hsub : StrictSub x y) (hy : SNOS y) : SNOS x := by
  induction hy generalizing x with
  | intro y _ ih =>
      apply Acc.intro
      intro x' hx'
      obtain ⟨y', hy', hsub'⟩ := strictSub_lift_step hsub hx'
      exact ih y' hy' hsub'

/-- Structural size on `TermOrSubst`. -/
def sizeOS : TermOrSubst → Nat
  | .inl a => termSize a
  | .inr s => substSize s

/-- Immediate strict subterms have strictly smaller structural size. -/
theorem sizeOS_lt_of_strictSub {x y : TermOrSubst} (hsub : StrictSub x y) :
    sizeOS x < sizeOS y := by
  cases hsub <;> simp [sizeOS, termSize, substSize] <;> omega

/-- **Combined Accessibility Theorem (`acc_comb_of_sn`):**
Every strongly normalizing term or substitution is accessible under `CombRel` (`→_σ ∪ StrictSub`). -/
theorem acc_comb_of_sn {y : TermOrSubst} (hy : SNOS y) : Acc CombRel y := by
  induction hy with
  | intro y hy ih_step =>
      -- Inner strong induction on `sizeOS y` for the strict subterm component
      have hsub_rec : ∀ k (z : TermOrSubst), sizeOS z ≤ k →
          (∀ z', SigmaStepOS z z' → Acc CombRel z') → Acc CombRel z := by
        intro k
        induction k with
        | zero =>
            intro z hz _
            cases z with
            | inl a => have := termSize_pos a; simp [sizeOS] at hz; omega
            | inr s => have := substSize_pos s; simp [sizeOS] at hz; omega
        | succ k ihk =>
            intro z hz hstep_acc
            apply Acc.intro
            intro x hxz
            rcases hxz with hst | hsub
            · exact hstep_acc x hst
            · have hsz : sizeOS x ≤ k := by
                have := sizeOS_lt_of_strictSub hsub; omega
              apply ihk x hsz
              intro x' hx'
              obtain ⟨z', hz', hsub'⟩ := strictSub_lift_step hsub hx'
              exact Acc.inv (hstep_acc z' hz') (Or.inr hsub')
      exact hsub_rec (sizeOS y) y (Nat.le_refl _) ih_step

/-- Key level-stratified closure/composition lemma:
assuming every term and substitution with `lamDepth < n` is `σ`-strongly normalizing,
`clos a s` (with `lamDepthT a + lamDepthS s ≤ n`) and `comp s t`
(with `lamDepthS s + lamDepthS t ≤ n`) preserve strong normalization. -/
theorem clos_comp_sn_at_level (n : Nat)
    (hbelowT : ∀ a : LTerm, lamDepthT a < n → SNT a) :
    ∀ x : TermOrSubst, Acc CombRel x →
      match x with
      | .inl a => ∀ s : LSubst, SNS s → lamDepthT a + lamDepthS s ≤ n → SNT (.clos a s)
      | .inr s => ∀ t : LSubst, SNS t → lamDepthS s + lamDepthS t ≤ n → SNS (.comp s t) := by
  intro x hacc
  induction hacc with
  | intro x _ ihx =>
      cases x with
      | inl a =>
          intro s hs hdepth
          induction hs with
          | intro s hss ihs =>
              apply Acc.intro
              intro r hr
              cases hr with
              | varId => exact snT_one
              | varCons _ s' =>
                  have hsub : StrictSub (.inl r) (.inr (.cons r s')) := .consL r s'
                  exact (snT_iff_snOS r).mpr
                    (snOS_of_strictSub hsub ((snS_iff_snOS (.cons r s')).mp (Acc.intro _ hss)))
              | appDist a₁ a₂ _ =>
                  have ha₁ : SNT (.clos a₁ s) :=
                    ihx (.inl a₁) (Or.inr (.appL a₁ a₂)) s (Acc.intro s hss)
                      (by simp only [lamDepthT] at hdepth; omega)
                  have ha₂ : SNT (.clos a₂ s) :=
                    ihx (.inl a₂) (Or.inr (.appR a₁ a₂)) s (Acc.intro s hss)
                      (by simp only [lamDepthT] at hdepth; omega)
                  exact snT_app ha₁ ha₂
              | absDist a₁ _ =>
                  have hlt : lamDepthT (.clos a₁ (.cons .one (.comp s .shift))) < n := by
                    simp only [lamDepthT, lamDepthS] at hdepth ⊢
                    omega
                  exact snT_lam (hbelowT _ hlt)
              | closComp a₁ s₁ _ =>
                  have hs₁s : SNS (.comp s₁ s) :=
                    ihx (.inr s₁) (Or.inr (.closR a₁ s₁)) s (Acc.intro s hss)
                      (by simp only [lamDepthT] at hdepth; omega)
                  exact ihx (.inl a₁) (Or.inr (.closL a₁ s₁)) (.comp s₁ s) hs₁s
                    (by simp only [lamDepthT, lamDepthS] at hdepth ⊢; omega)
              | closL _ ha' =>
                  rename_i a'
                  have hd' : lamDepthT a' + lamDepthS s ≤ n := by
                    have := lamDepthT_mono ha'; omega
                  exact ihx (.inl a') (Or.inl ha') s (Acc.intro s hss) hd'
              | closR _ hs' =>
                  rename_i s'
                  have hd' : lamDepthT a + lamDepthS s' ≤ n := by
                    have := lamDepthS_mono hs'; omega
                  exact ihs s' hs' hd'
      | inr s =>
          intro t ht hdepth
          induction ht with
          | intro t htt iht =>
              apply Acc.intro
              intro r hr
              cases hr with
              | idL _ => exact Acc.intro t htt
              | shiftId => exact snS_shift
              | shiftCons b _ =>
                  have hsub : StrictSub (.inr r) (.inr (.cons b r)) := .consR b r
                  exact (snS_iff_snOS r).mpr
                    (snOS_of_strictSub hsub ((snS_iff_snOS (.cons b r)).mp (Acc.intro _ htt)))
              | mapCons a s₁ _ =>
                  have hat : SNT (.clos a t) :=
                    ihx (.inl a) (Or.inr (.consL a s₁)) t (Acc.intro t htt)
                      (by simp only [lamDepthS] at hdepth; omega)
                  have hs₁t : SNS (.comp s₁ t) :=
                    ihx (.inr s₁) (Or.inr (.consR a s₁)) t (Acc.intro t htt)
                      (by simp only [lamDepthS] at hdepth; omega)
                  exact snS_cons hat hs₁t
              | assComp s₁ s₂ _ =>
                  have hs₂t : SNS (.comp s₂ t) :=
                    ihx (.inr s₂) (Or.inr (.compR s₁ s₂)) t (Acc.intro t htt)
                      (by simp only [lamDepthS] at hdepth; omega)
                  exact ihx (.inr s₁) (Or.inr (.compL s₁ s₂)) (.comp s₂ t) hs₂t
                    (by simp only [lamDepthS] at hdepth ⊢; omega)
              | compL _ hs' =>
                  rename_i s'
                  have hd' : lamDepthS s' + lamDepthS t ≤ n := by
                    have := lamDepthS_mono hs'; omega
                  exact ihx (.inr s') (Or.inl hs') t (Acc.intro t htt) hd'
              | compR _ ht' =>
                  rename_i t'
                  have hd' : lamDepthS s + lamDepthS t' ≤ n := by
                    have := lamDepthS_mono ht'; omega
                  exact iht t' ht' hd'

/-- Stratified strong normalization of `σ` by strong induction on `lamDepth ≤ n`. -/
theorem sn_sigma_by_lamDepth (n : Nat) :
    (∀ a : LTerm, lamDepthT a ≤ n → SNT a) ∧ (∀ s : LSubst, lamDepthS s ≤ n → SNS s) := by
  induction n using Nat.strongRecOn with
  | ind n ihn =>
      have hbelowT : ∀ a : LTerm, lamDepthT a < n → SNT a :=
        fun a ha => (ihn (lamDepthT a) ha).1 a (Nat.le_refl _)
      have hstep := clos_comp_sn_at_level n hbelowT
      -- Structural recursion on `sizeOS` for fixed level `n`
      have hbySize : ∀ k (x : TermOrSubst), sizeOS x ≤ k → lamDepthOS x ≤ n → SNOS x := by
        intro k
        induction k with
        | zero =>
            intro x hx _
            cases x with
            | inl a => have := termSize_pos a; simp [sizeOS] at hx; omega
            | inr s => have := substSize_pos s; simp [sizeOS] at hx; omega
        | succ k ihk =>
            intro x hx hd
            cases x with
            | inl a =>
                cases a with
                | one => exact (snT_iff_snOS .one).mp snT_one
                | app a₁ a₂ =>
                    have h1 : SNT a₁ := (snT_iff_snOS a₁).mpr (ihk (.inl a₁)
                      (by simp [sizeOS, termSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthT] at hd ⊢; omega))
                    have h2 : SNT a₂ := (snT_iff_snOS a₂).mpr (ihk (.inl a₂)
                      (by simp [sizeOS, termSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthT] at hd ⊢; omega))
                    exact (snT_iff_snOS _).mp (snT_app h1 h2)
                | lam a₁ =>
                    have h1 : SNT a₁ := hbelowT a₁ (by simp [lamDepthOS, lamDepthT] at hd; omega)
                    exact (snT_iff_snOS _).mp (snT_lam h1)
                | clos a₁ s₁ =>
                    have h1 : SNOS (.inl a₁) := ihk (.inl a₁)
                      (by simp [sizeOS, termSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthT] at hd ⊢; omega)
                    have h2 : SNS s₁ := (snS_iff_snOS s₁).mpr (ihk (.inr s₁)
                      (by simp [sizeOS, termSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthT] at hd ⊢; omega))
                    exact (snT_iff_snOS _).mp
                      (hstep (.inl a₁) (acc_comb_of_sn h1) s₁ h2 hd)
            | inr s =>
                cases s with
                | id => exact (snS_iff_snOS .id).mp snS_id
                | shift => exact (snS_iff_snOS .shift).mp snS_shift
                | cons a₁ s₁ =>
                    have h1 : SNT a₁ := (snT_iff_snOS a₁).mpr (ihk (.inl a₁)
                      (by simp [sizeOS, substSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthS] at hd ⊢; omega))
                    have h2 : SNS s₁ := (snS_iff_snOS s₁).mpr (ihk (.inr s₁)
                      (by simp [sizeOS, substSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthS] at hd ⊢; omega))
                    exact (snS_iff_snOS _).mp (snS_cons h1 h2)
                | comp s₁ s₂ =>
                    have h1 : SNOS (.inr s₁) := ihk (.inr s₁)
                      (by simp [sizeOS, substSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthS] at hd ⊢; omega)
                    have h2 : SNS s₂ := (snS_iff_snOS s₂).mpr (ihk (.inr s₂)
                      (by simp [sizeOS, substSize] at hx ⊢; omega)
                      (by simp [lamDepthOS, lamDepthS] at hd ⊢; omega))
                    exact (snS_iff_snOS _).mp
                      (hstep (.inr s₁) (acc_comb_of_sn h1) s₂ h2 hd)
      exact ⟨fun a ha => (snT_iff_snOS a).mpr (hbySize (sizeOS (.inl a)) (.inl a) (Nat.le_refl _) ha),
             fun s hs => (snS_iff_snOS s).mpr (hbySize (sizeOS (.inr s)) (.inr s) (Nat.le_refl _) hs)⟩

/-- **Flagship Theorem 1A (`SN_sigmaT`):**
Every ground `λσ`-term is unconditionally strongly normalizing under the 10-rule `σ`-calculus. -/
theorem SN_sigmaT (a : LTerm) : SNT a :=
  (sn_sigma_by_lamDepth (lamDepthT a)).1 a (Nat.le_refl _)

/-- **Flagship Theorem 1B (`SN_sigmaS`):**
Every ground `λσ`-substitution is unconditionally strongly normalizing under the 10-rule
`σ`-calculus. -/
theorem SN_sigmaS (s : LSubst) : SNS s :=
  (sn_sigma_by_lamDepth (lamDepthS s)).2 s (Nat.le_refl _)

/-- Joint strong normalization of `σ` on `TermOrSubst`. -/
theorem SN_sigmaOS (x : TermOrSubst) : SNOS x := by
  cases x with
  | inl a => exact (snT_iff_snOS a).mp (SN_sigmaT a)
  | inr s => exact (snS_iff_snOS s).mp (SN_sigmaS s)

/-! ### Constructive 1-Step `σ`-Reduct Enumerator & Strict `ℕ`-Valued Lyapunov Measure -/

mutual
  /-- Complete computable list of all one-step `σ`-reducts of a `λσ`-term. -/
  def sigmaReductsT : LTerm → List LTerm
    | .one => []
    | .app a b =>
        (sigmaReductsT a).map (fun a' => .app a' b) ++
        (sigmaReductsT b).map (fun b' => .app a b')
    | .lam a =>
        (sigmaReductsT a).map LTerm.lam
    | .clos a s =>
        let root := match a, s with
          | .one, .id => [.one]
          | .one, .cons b _ => [b]
          | .app a₁ a₂, s => [.app (.clos a₁ s) (.clos a₂ s)]
          | .lam a₁, s => [.lam (.clos a₁ (.cons .one (.comp s .shift)))]
          | .clos a₁ s₁, t => [.clos a₁ (.comp s₁ t)]
          | _, _ => []
        root ++
        (sigmaReductsT a).map (fun a' => .clos a' s) ++
        (sigmaReductsS s).map (fun s' => .clos a s')

  /-- Complete computable list of all one-step `σ`-reducts of an explicit substitution. -/
  def sigmaReductsS : LSubst → List LSubst
    | .id => []
    | .shift => []
    | .cons a s =>
        (sigmaReductsT a).map (fun a' => .cons a' s) ++
        (sigmaReductsS s).map (fun s' => .cons a s')
    | .comp s t =>
        let root := match s, t with
          | .id, t => [t]
          | .shift, .id => [.shift]
          | .shift, .cons _ t' => [t']
          | .cons a s₁, t => [.cons (.clos a t) (.comp s₁ t)]
          | .comp s₁ s₂, u => [.comp s₁ (.comp s₂ u)]
          | _, _ => []
        root ++
        (sigmaReductsS s).map (fun s' => .comp s' t) ++
        (sigmaReductsS t).map (fun t' => .comp s t')
end

mutual
  /-- Soundness and completeness of `sigmaReductsT`: `b ∈ sigmaReductsT a ↔ SigmaStepT a b`. -/
  theorem mem_sigmaReductsT_iff (a b : LTerm) : b ∈ sigmaReductsT a ↔ SigmaStepT a b := by
    cases a with
    | one =>
        constructor
        · intro h; simp [sigmaReductsT] at h
        · intro h; cases h
    | app a₁ a₂ =>
        simp only [sigmaReductsT, List.mem_append, List.mem_map]
        constructor
        · rintro (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩)
          · exact .appL a₂ ((mem_sigmaReductsT_iff a₁ a').mp ha')
          · exact .appR a₁ ((mem_sigmaReductsT_iff a₂ b').mp hb')
        · intro h
          cases h with
          | appL _ hL => exact Or.inl ⟨_, (mem_sigmaReductsT_iff a₁ _).mpr hL, rfl⟩
          | appR _ hR => exact Or.inr ⟨_, (mem_sigmaReductsT_iff a₂ _).mpr hR, rfl⟩
    | lam a₁ =>
        simp only [sigmaReductsT, List.mem_map]
        constructor
        · rintro ⟨a', ha', rfl⟩
          exact .lam ((mem_sigmaReductsT_iff a₁ a').mp ha')
        · intro h
          cases h with
          | lam hM => exact ⟨_, (mem_sigmaReductsT_iff a₁ _).mpr hM, rfl⟩
    | clos a₁ s₁ =>
        simp only [sigmaReductsT, List.mem_append, List.mem_map]
        constructor
        · intro h
          rcases h with (hroot | ⟨a', ha', rfl⟩) | ⟨s', hs', rfl⟩
          · cases a₁ with
            | one =>
                cases s₁ with
                | id => simp at hroot; subst hroot; exact .varId
                | shift => simp at hroot
                | cons _ _ => simp at hroot; subst hroot; exact .varCons _ _
                | comp _ _ => simp at hroot
            | app x y => simp at hroot; subst hroot; exact .appDist x y s₁
            | lam x => simp at hroot; subst hroot; exact .absDist x s₁
            | clos x s₀ => simp at hroot; subst hroot; exact .closComp x s₀ s₁
          · exact .closL s₁ ((mem_sigmaReductsT_iff a₁ a').mp ha')
          · exact .closR a₁ ((mem_sigmaReductsS_iff s₁ s').mp hs')
        · intro h
          cases h with
          | varId => exact Or.inl (Or.inl (by simp))
          | varCons _ _ => exact Or.inl (Or.inl (by simp))
          | appDist _ _ _ => exact Or.inl (Or.inl (by simp))
          | absDist _ _ => exact Or.inl (Or.inl (by simp))
          | closComp _ _ _ => exact Or.inl (Or.inl (by simp))
          | closL _ hL =>
              exact Or.inl (Or.inr ⟨_, (mem_sigmaReductsT_iff a₁ _).mpr hL, rfl⟩)
          | closR _ hR =>
              exact Or.inr ⟨_, (mem_sigmaReductsS_iff s₁ _).mpr hR, rfl⟩

  /-- Soundness and completeness of `sigmaReductsS`: `t ∈ sigmaReductsS s ↔ SigmaStepS s t`. -/
  theorem mem_sigmaReductsS_iff (s t : LSubst) : t ∈ sigmaReductsS s ↔ SigmaStepS s t := by
    cases s with
    | id =>
        constructor
        · intro h; simp [sigmaReductsS] at h
        · intro h; cases h
    | shift =>
        constructor
        · intro h; simp [sigmaReductsS] at h
        · intro h; cases h
    | cons a₁ s₁ =>
        simp only [sigmaReductsS, List.mem_append, List.mem_map]
        constructor
        · rintro (⟨a', ha', rfl⟩ | ⟨s', hs', rfl⟩)
          · exact .consL s₁ ((mem_sigmaReductsT_iff a₁ a').mp ha')
          · exact .consR a₁ ((mem_sigmaReductsS_iff s₁ s').mp hs')
        · intro h
          cases h with
          | consL _ hL => exact Or.inl ⟨_, (mem_sigmaReductsT_iff a₁ _).mpr hL, rfl⟩
          | consR _ hR => exact Or.inr ⟨_, (mem_sigmaReductsS_iff s₁ _).mpr hR, rfl⟩
    | comp s₁ s₂ =>
        simp only [sigmaReductsS, List.mem_append, List.mem_map]
        constructor
        · intro h
          rcases h with (hroot | ⟨s', hs', rfl⟩) | ⟨t', ht', rfl⟩
          · cases s₁ with
            | id => simp at hroot; subst hroot; exact .idL _
            | shift =>
                cases s₂ with
                | id => simp at hroot; subst hroot; exact .shiftId
                | shift => simp at hroot
                | cons _ _ => simp at hroot; subst hroot; exact .shiftCons _ _
                | comp _ _ => simp at hroot
            | cons c s₀ => simp at hroot; subst hroot; exact .mapCons c s₀ s₂
            | comp u v => simp at hroot; subst hroot; exact .assComp u v s₂
          · exact .compL s₂ ((mem_sigmaReductsS_iff s₁ s').mp hs')
          · exact .compR s₁ ((mem_sigmaReductsS_iff s₂ t').mp ht')
        · intro h
          cases h with
          | idL _ => exact Or.inl (Or.inl (by simp))
          | shiftId => exact Or.inl (Or.inl (by simp))
          | shiftCons _ _ => exact Or.inl (Or.inl (by simp))
          | mapCons _ _ _ => exact Or.inl (Or.inl (by simp))
          | assComp _ _ _ => exact Or.inl (Or.inl (by simp))
          | compL _ hL =>
              exact Or.inl (Or.inr ⟨_, (mem_sigmaReductsS_iff s₁ _).mpr hL, rfl⟩)
          | compR _ hR =>
              exact Or.inr ⟨_, (mem_sigmaReductsS_iff s₂ _).mpr hR, rfl⟩
end

/-- Maximum of a list of natural numbers (defaulting to `0` on the empty list). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Every element of a list is bounded above by `listMaxNat`. -/
theorem le_listMaxNat {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listMaxNat xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [listMaxNat]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Exact computable `σ`-reduction height (maximum reduction length) on `LTerm`, defined by
well-founded recursion over `SN_sigmaT`. -/
def sigmaRankT (a : LTerm) : Nat :=
  WellFounded.fix (r := fun y x => SigmaStepT x y)
    (WellFounded.intro SN_sigmaT)
    (fun x rec =>
      listMaxNat ((sigmaReductsT x).attach.map fun ⟨y, hy⟩ =>
        rec y ((mem_sigmaReductsT_iff x y).mp hy) + 1))
    a

/-- Exact computable `σ`-reduction height (maximum reduction length) on `LSubst`, defined by
well-founded recursion over `SN_sigmaS`. -/
def sigmaRankS (s : LSubst) : Nat :=
  WellFounded.fix (r := fun y x => SigmaStepS x y)
    (WellFounded.intro SN_sigmaS)
    (fun x rec =>
      listMaxNat ((sigmaReductsS x).attach.map fun ⟨y, hy⟩ =>
        rec y ((mem_sigmaReductsS_iff x y).mp hy) + 1))
    s

/-- **Strict `ℕ`-Measure Decrease on Terms (`sigmaRankT_strict_decrease`):**
Every single `σ`-step `a →_σ a'` strictly decreases `sigmaRankT : LTerm → Nat`. -/
theorem sigmaRankT_strict_decrease {a a' : LTerm} (h : SigmaStepT a a') :
    sigmaRankT a' < sigmaRankT a := by
  have hunf : sigmaRankT a =
      listMaxNat ((sigmaReductsT a).attach.map fun ⟨y, hy⟩ =>
        sigmaRankT y + 1) := by
    unfold sigmaRankT
    rw [WellFounded.fix_eq]
  rw [hunf]
  have hmem : a' ∈ sigmaReductsT a := (mem_sigmaReductsT_iff a a').mpr h
  have hmem_map : sigmaRankT a' + 1 ∈
      (sigmaReductsT a).attach.map (fun ⟨y, _⟩ => sigmaRankT y + 1) := by
    refine List.mem_map.mpr ⟨⟨a', hmem⟩, List.mem_attach _ _, rfl⟩
  have hle := le_listMaxNat hmem_map
  omega

/-- **Strict `ℕ`-Measure Decrease on Substitutions (`sigmaRankS_strict_decrease`):**
Every single `σ`-step `s →_σ s'` strictly decreases `sigmaRankS : LSubst → Nat`. -/
theorem sigmaRankS_strict_decrease {s s' : LSubst} (h : SigmaStepS s s') :
    sigmaRankS s' < sigmaRankS s := by
  have hunf : sigmaRankS s =
      listMaxNat ((sigmaReductsS s).attach.map fun ⟨y, hy⟩ =>
        sigmaRankS y + 1) := by
    unfold sigmaRankS
    rw [WellFounded.fix_eq]
  rw [hunf]
  have hmem : s' ∈ sigmaReductsS s := (mem_sigmaReductsS_iff s s').mpr h
  have hmem_map : sigmaRankS s' + 1 ∈
      (sigmaReductsS s).attach.map (fun ⟨y, _⟩ => sigmaRankS y + 1) := by
    refine List.mem_map.mpr ⟨⟨s', hmem⟩, List.mem_attach _ _, rfl⟩
  have hle := le_listMaxNat hmem_map
  omega

/-- Every `LTerm` reaches a `σ`-normal form in finitely many `σ`-steps. -/
theorem sigma_exists_normalT (a : LTerm) : ∃ b, SigmaStarT a b ∧ SigmaNormalT b := by
  have h := SN_sigmaT a
  induction h with
  | intro a _ ih =>
      cases hred : sigmaReductsT a with
      | nil =>
          refine ⟨a, .refl a, ?_⟩
          intro b hb
          have hm := (mem_sigmaReductsT_iff a b).mpr hb
          rw [hred] at hm
          cases hm
      | cons b _ =>
          have hb : SigmaStepT a b :=
            (mem_sigmaReductsT_iff a b).mp (by rw [hred]; exact List.mem_cons_self)
          obtain ⟨nf, hstar, hnf⟩ := ih b hb
          exact ⟨nf, .head hb hstar, hnf⟩

/-- Every `LSubst` reaches a `σ`-normal form in finitely many `σ`-steps. -/
theorem sigma_exists_normalS (s : LSubst) : ∃ t, SigmaStarS s t ∧ SigmaNormalS t := by
  have h := SN_sigmaS s
  induction h with
  | intro s _ ih =>
      cases hred : sigmaReductsS s with
      | nil =>
          refine ⟨s, .refl s, ?_⟩
          intro t ht
          have hm := (mem_sigmaReductsS_iff s t).mpr ht
          rw [hred] at hm
          cases hm
      | cons t _ =>
          have ht : SigmaStepS s t :=
            (mem_sigmaReductsS_iff s t).mp (by rw [hred]; exact List.mem_cons_self)
          obtain ⟨nf, hstar, hnf⟩ := ih t ht
          exact ⟨nf, .head ht hstar, hnf⟩

/-! ## Section 4: Flagship Theorem 2 — All 10 Critical Pairs, `Confluent_sigma`, & Pure `nfSigma` -/

/-- Joinability under `SigmaStarT`. -/
def SigmaJoinableT (a b : LTerm) : Prop :=
  ∃ c, SigmaStarT a c ∧ SigmaStarT b c

/-- Joinability under `SigmaStarS`. -/
def SigmaJoinableS (s t : LSubst) : Prop :=
  ∃ u, SigmaStarS s u ∧ SigmaStarS t u

/-- Symmetry of `SigmaJoinableT`. -/
theorem sigmaJoinableT_symm {a b : LTerm} (h : SigmaJoinableT a b) : SigmaJoinableT b a :=
  let ⟨c, h₁, h₂⟩ := h; ⟨c, h₂, h₁⟩

/-- Symmetry of `SigmaJoinableS`. -/
theorem sigmaJoinableS_symm {s t : LSubst} (h : SigmaJoinableS s t) : SigmaJoinableS t s :=
  let ⟨u, h₁, h₂⟩ := h; ⟨u, h₂, h₁⟩

/-- Critical Pair 1 (`Clos` × `VarId`): `(1[id])[t]` joins at `1[t]`. -/
theorem cp_clos_varId (t : LSubst) :
    SigmaJoinableT (.clos .one (.comp .id t)) (.clos .one t) :=
  ⟨.clos .one t, .single (.closR .one (.idL t)), .refl _⟩

/-- Critical Pair 2 (`Clos` × `VarCons`): `(1[a · s])[t]` joins at `a[t]`. -/
theorem cp_clos_varCons (a : LTerm) (s t : LSubst) :
    SigmaJoinableT (.clos .one (.comp (.cons a s) t)) (.clos a t) :=
  ⟨.clos a t,
   .head (.closR .one (.mapCons a s t)) (.single (.varCons (.clos a t) (.comp s t))),
   .refl _⟩

/-- Critical Pair 3 (`Clos` × `App`): `((a b)[s])[t]` joins at `(a[s ∘ t]) (b[s ∘ t])`. -/
theorem cp_clos_app (a b : LTerm) (s t : LSubst) :
    SigmaJoinableT (.clos (.app a b) (.comp s t)) (.clos (.app (.clos a s) (.clos b s)) t) :=
  ⟨.app (.clos a (.comp s t)) (.clos b (.comp s t)),
   .single (.appDist a b (.comp s t)),
   .head (.appDist (.clos a s) (.clos b s) t)
     (.head (.appL (.clos (.clos b s) t) (.closComp a s t))
       (.single (.appR (.clos a (.comp s t)) (.closComp b s t))))⟩

/-- Critical Pair 4 (`Clos` × `Abs`): `((λ a)[s])[t]` joins at `λ (a[1 · (s ∘ (t ∘ ↑))])`. -/
theorem cp_clos_abs (a : LTerm) (s t : LSubst) :
    SigmaJoinableT (.clos (.lam a) (.comp s t))
      (.clos (.lam (.clos a (.cons .one (.comp s .shift)))) t) := by
  refine ⟨.lam (.clos a (.cons .one (.comp s (.comp t .shift)))), ?_, ?_⟩
  · exact .head (.absDist a (.comp s t))
      (.single (.lam (.closR a (.consR .one (.assComp s t .shift)))))
  · refine .head (.absDist (.clos a (.cons .one (.comp s .shift))) t) ?_
    refine sigmaStarT_lam ?_
    refine .head (.closComp a (.cons .one (.comp s .shift)) (.cons .one (.comp t .shift))) ?_
    refine sigmaStarT_closR a ?_
    refine .head (.mapCons .one (.comp s .shift) (.cons .one (.comp t .shift))) ?_
    refine .head (.consL _ (.varCons .one (.comp t .shift))) ?_
    refine sigmaStarS_consR .one ?_
    refine .head (.assComp s .shift (.cons .one (.comp t .shift))) ?_
    exact .single (.compR s (.shiftCons .one (.comp t .shift)))

/-- Critical Pair 5 (`Clos` × `Clos`): `((a[s])[t])[u]` joins at `a[s ∘ (t ∘ u)]` via `Ass`. -/
theorem cp_clos_clos (a : LTerm) (s t u : LSubst) :
    SigmaJoinableT (.clos (.clos a s) (.comp t u)) (.clos (.clos a (.comp s t)) u) :=
  ⟨.clos a (.comp s (.comp t u)),
   .single (.closComp a s (.comp t u)),
   .head (.closComp a (.comp s t) u) (.single (.closR a (.assComp s t u)))⟩

/-- Critical Pair 6 (`Ass` × `IdL`): `(id ∘ t) ∘ u` joins at `t ∘ u`. -/
theorem cp_ass_idL (t u : LSubst) :
    SigmaJoinableS (.comp .id (.comp t u)) (.comp t u) :=
  ⟨.comp t u, .single (.idL (.comp t u)), .refl _⟩

/-- Critical Pair 7 (`Ass` × `ShiftId`): `(↑ ∘ id) ∘ u` joins at `↑ ∘ u`. -/
theorem cp_ass_shiftId (u : LSubst) :
    SigmaJoinableS (.comp .shift (.comp .id u)) (.comp .shift u) :=
  ⟨.comp .shift u, .single (.compR .shift (.idL u)), .refl _⟩

/-- Critical Pair 8 (`Ass` × `ShiftCons`): `(↑ ∘ (a · s)) ∘ u` joins at `s ∘ u`. -/
theorem cp_ass_shiftCons (a : LTerm) (s u : LSubst) :
    SigmaJoinableS (.comp .shift (.comp (.cons a s) u)) (.comp s u) :=
  ⟨.comp s u,
   .head (.compR .shift (.mapCons a s u)) (.single (.shiftCons (.clos a u) (.comp s u))),
   .refl _⟩

/-- Critical Pair 9 (`Ass` × `Map`): `((a · s) ∘ t) ∘ u` joins at `(a[t ∘ u]) · (s ∘ (t ∘ u))`. -/
theorem cp_ass_map (a : LTerm) (s t u : LSubst) :
    SigmaJoinableS (.comp (.cons a s) (.comp t u)) (.comp (.cons (.clos a t) (.comp s t)) u) :=
  ⟨.cons (.clos a (.comp t u)) (.comp s (.comp t u)),
   .single (.mapCons a s (.comp t u)),
   .head (.mapCons (.clos a t) (.comp s t) u)
     (.head (.consL _ (.closComp a t u))
       (.single (.consR _ (.assComp s t u))))⟩

/-- Critical Pair 10 (`Ass` × `Ass`): `((s ∘ t) ∘ u) ∘ v` joins at `s ∘ (t ∘ (u ∘ v))`. -/
theorem cp_ass_ass (s t u v : LSubst) :
    SigmaJoinableS (.comp (.comp s t) (.comp u v)) (.comp (.comp s (.comp t u)) v) :=
  ⟨.comp s (.comp t (.comp u v)),
   .single (.assComp s t (.comp u v)),
   .head (.assComp s (.comp t u) v) (.single (.compR s (.assComp t u v)))⟩

mutual
  /-- Local confluence (`WCR`) of the 10-rule `σ`-calculus on `LTerm`. -/
  theorem WCR_sigmaT (a b c : LTerm) (hb : SigmaStepT a b) (hc : SigmaStepT a c) :
      SigmaJoinableT b c := by
    cases hb with
    | varId =>
        cases hc with
        | varId => exact ⟨.one, .refl _, .refl _⟩
        | closL _ hL => cases hL
        | closR _ hR => cases hR
    | varCons _ s₀ =>
        cases hc with
        | varCons => exact ⟨b, .refl _, .refl _⟩
        | closL _ hL => cases hL
        | closR _ hR =>
            cases hR with
            | consL _ h => exact ⟨_, .single h, .single (.varCons _ s₀)⟩
            | consR _ h => exact ⟨b, .refl _, .single (.varCons b _)⟩
    | appDist a₁ a₂ s₀ =>
        cases hc with
        | appDist => exact ⟨_, .refl _, .refl _⟩
        | closL _ hL =>
            cases hL with
            | appL _ h =>
                exact ⟨.app (.clos _ s₀) (.clos a₂ s₀),
                  .single (.appL _ (.closL s₀ h)),
                  .single (.appDist _ a₂ s₀)⟩
            | appR _ h =>
                exact ⟨.app (.clos a₁ s₀) (.clos _ s₀),
                  .single (.appR _ (.closL s₀ h)),
                  .single (.appDist a₁ _ s₀)⟩
        | closR _ hR =>
            exact ⟨.app (.clos a₁ _) (.clos a₂ _),
              sigmaStarT_app (.single (.closR a₁ hR)) (.single (.closR a₂ hR)),
              .single (.appDist a₁ a₂ _)⟩
    | absDist a₁ s₀ =>
        cases hc with
        | absDist => exact ⟨_, .refl _, .refl _⟩
        | closL _ hL =>
            cases hL with
            | lam h =>
                exact ⟨.lam (.clos _ (.cons .one (.comp s₀ .shift))),
                  .single (.lam (.closL _ h)),
                  .single (.absDist _ s₀)⟩
        | closR _ hR =>
            exact ⟨.lam (.clos a₁ (.cons .one (.comp _ .shift))),
              .single (.lam (.closR a₁ (.consR .one (.compL .shift hR)))),
              .single (.absDist a₁ _)⟩
    | closComp a₁ s₁ t₁ =>
        cases hc with
        | closComp => exact ⟨_, .refl _, .refl _⟩
        | closL _ hL =>
            cases hL with
            | varId => exact cp_clos_varId t₁
            | varCons _ _ => exact cp_clos_varCons _ _ t₁
            | appDist _ _ _ => exact cp_clos_app _ _ _ t₁
            | absDist _ _ => exact cp_clos_abs _ _ t₁
            | closComp _ _ _ => exact cp_clos_clos _ _ _ t₁
            | closL _ h =>
                exact ⟨.clos _ (.comp s₁ t₁),
                  .single (.closL _ h),
                  .single (.closComp _ s₁ t₁)⟩
            | closR _ h =>
                exact ⟨.clos a₁ (.comp _ t₁),
                  .single (.closR a₁ (.compL t₁ h)),
                  .single (.closComp a₁ _ t₁)⟩
        | closR _ hR =>
            exact ⟨.clos a₁ (.comp s₁ _),
              .single (.closR a₁ (.compR s₁ hR)),
              .single (.closComp a₁ s₁ _)⟩
    | appL b₀ hbL =>
        cases hc with
        | appL _ hcL =>
            obtain ⟨d, h₁, h₂⟩ := WCR_sigmaT _ _ _ hbL hcL
            exact ⟨.app d b₀, sigmaStarT_appL b₀ h₁, sigmaStarT_appL b₀ h₂⟩
        | appR _ hcR =>
            exact ⟨.app _ _, .single (.appR _ hcR), .single (.appL _ hbL)⟩
    | appR a₀ hbR =>
        cases hc with
        | appL _ hcL =>
            exact ⟨.app _ _, .single (.appL _ hcL), .single (.appR _ hbR)⟩
        | appR _ hcR =>
            obtain ⟨d, h₁, h₂⟩ := WCR_sigmaT _ _ _ hbR hcR
            exact ⟨.app a₀ d, sigmaStarT_appR a₀ h₁, sigmaStarT_appR a₀ h₂⟩
    | lam hbM =>
        cases hc with
        | lam hcM =>
            obtain ⟨d, h₁, h₂⟩ := WCR_sigmaT _ _ _ hbM hcM
            exact ⟨.lam d, sigmaStarT_lam h₁, sigmaStarT_lam h₂⟩
    | closL s₀ hbL =>
        cases hc with
        | varId => cases hbL
        | varCons _ _ => cases hbL
        | appDist a₁ a₂ _ =>
            cases hbL with
            | appL _ h =>
                exact ⟨.app (.clos _ s₀) (.clos a₂ s₀),
                  .single (.appDist _ a₂ s₀),
                  .single (.appL _ (.closL s₀ h))⟩
            | appR _ h =>
                exact ⟨.app (.clos a₁ s₀) (.clos _ s₀),
                  .single (.appDist a₁ _ s₀),
                  .single (.appR _ (.closL s₀ h))⟩
        | absDist a₁ _ =>
            cases hbL with
            | lam h =>
                exact ⟨.lam (.clos _ (.cons .one (.comp s₀ .shift))),
                  .single (.absDist _ s₀),
                  .single (.lam (.closL _ h))⟩
        | closComp a₁ s₁ _ =>
            cases hbL with
            | varId => exact sigmaJoinableT_symm (cp_clos_varId s₀)
            | varCons _ _ => exact sigmaJoinableT_symm (cp_clos_varCons _ _ s₀)
            | appDist _ _ _ => exact sigmaJoinableT_symm (cp_clos_app _ _ _ s₀)
            | absDist _ _ => exact sigmaJoinableT_symm (cp_clos_abs _ _ s₀)
            | closComp _ _ _ => exact sigmaJoinableT_symm (cp_clos_clos _ _ _ s₀)
            | closL _ h =>
                exact ⟨.clos _ (.comp s₁ s₀),
                  .single (.closComp _ s₁ s₀),
                  .single (.closL _ h)⟩
            | closR _ h =>
                exact ⟨.clos a₁ (.comp _ s₀),
                  .single (.closComp a₁ _ s₀),
                  .single (.closR a₁ (.compL s₀ h))⟩
        | closL _ hcL =>
            obtain ⟨d, h₁, h₂⟩ := WCR_sigmaT _ _ _ hbL hcL
            exact ⟨.clos d s₀, sigmaStarT_closL s₀ h₁, sigmaStarT_closL s₀ h₂⟩
        | closR _ hcR =>
            exact ⟨.clos _ _, .single (.closR _ hcR), .single (.closL _ hbL)⟩
    | closR a₀ hbR =>
        cases hc with
        | varId => cases hbR
        | varCons _ s' =>
            cases hbR with
            | consL _ h => exact ⟨_, .single (.varCons _ s'), .single h⟩
            | consR _ h => exact ⟨c, .single (.varCons c _), .refl _⟩
        | appDist a₁ a₂ _ =>
            exact ⟨.app (.clos a₁ _) (.clos a₂ _),
              .single (.appDist a₁ a₂ _),
              sigmaStarT_app (.single (.closR a₁ hbR)) (.single (.closR a₂ hbR))⟩
        | absDist a₁ _ =>
            exact ⟨.lam (.clos a₁ (.cons .one (.comp _ .shift))),
              .single (.absDist a₁ _),
              .single (.lam (.closR a₁ (.consR .one (.compL .shift hbR))))⟩
        | closComp a₁ s₁ _ =>
            exact ⟨.clos a₁ (.comp s₁ _),
              .single (.closComp a₁ s₁ _),
              .single (.closR a₁ (.compR s₁ hbR))⟩
        | closL _ hcL =>
            exact ⟨.clos _ _, .single (.closL _ hcL), .single (.closR _ hbR)⟩
        | closR _ hcR =>
            obtain ⟨u, h₁, h₂⟩ := WCR_sigmaS _ _ _ hbR hcR
            exact ⟨.clos a₀ u, sigmaStarT_closR a₀ h₁, sigmaStarT_closR a₀ h₂⟩

  /-- Local confluence (`WCR`) of the 10-rule `σ`-calculus on `LSubst`. -/
  theorem WCR_sigmaS (s t u : LSubst) (ht : SigmaStepS s t) (hu : SigmaStepS s u) :
      SigmaJoinableS t u := by
    cases ht with
    | idL _ =>
        cases hu with
        | idL => exact ⟨t, .refl _, .refl _⟩
        | compL _ hL => cases hL
        | compR _ hR => exact ⟨_, .single hR, .single (.idL _)⟩
    | shiftId =>
        cases hu with
        | shiftId => exact ⟨.shift, .refl _, .refl _⟩
        | compL _ hL => cases hL
        | compR _ hR => cases hR
    | shiftCons a₀ _ =>
        cases hu with
        | shiftCons => exact ⟨t, .refl _, .refl _⟩
        | compL _ hL => cases hL
        | compR _ hR =>
            cases hR with
            | consL _ _ => exact ⟨t, .refl _, .single (.shiftCons _ t)⟩
            | consR _ h => exact ⟨_, .single h, .single (.shiftCons a₀ _)⟩
    | mapCons a₀ s₀ t₀ =>
        cases hu with
        | mapCons => exact ⟨_, .refl _, .refl _⟩
        | compL _ hL =>
            cases hL with
            | consL _ h =>
                exact ⟨.cons (.clos _ t₀) (.comp s₀ t₀),
                  .single (.consL _ (.closL t₀ h)),
                  .single (.mapCons _ s₀ t₀)⟩
            | consR _ h =>
                exact ⟨.cons (.clos a₀ t₀) (.comp _ t₀),
                  .single (.consR _ (.compL t₀ h)),
                  .single (.mapCons a₀ _ t₀)⟩
        | compR _ hR =>
            exact ⟨.cons (.clos a₀ _) (.comp s₀ _),
              sigmaStarS_cons (.single (.closR a₀ hR)) (.single (.compR s₀ hR)),
              .single (.mapCons a₀ s₀ _)⟩
    | assComp s₁ s₂ u₀ =>
        cases hu with
        | assComp => exact ⟨_, .refl _, .refl _⟩
        | compL _ hL =>
            cases hL with
            | idL _ => exact cp_ass_idL s₂ u₀
            | shiftId => exact cp_ass_shiftId u₀
            | shiftCons _ _ => exact cp_ass_shiftCons _ _ u₀
            | mapCons _ _ _ => exact cp_ass_map _ _ _ u₀
            | assComp _ _ _ => exact cp_ass_ass _ _ _ u₀
            | compL _ h =>
                exact ⟨.comp _ (.comp s₂ u₀),
                  .single (.compL _ h),
                  .single (.assComp _ s₂ u₀)⟩
            | compR _ h =>
                exact ⟨.comp s₁ (.comp _ u₀),
                  .single (.compR s₁ (.compL u₀ h)),
                  .single (.assComp s₁ _ u₀)⟩
        | compR _ hR =>
            exact ⟨.comp s₁ (.comp s₂ _),
              .single (.compR s₁ (.compR s₂ hR)),
              .single (.assComp s₁ s₂ _)⟩
    | consL s₀ htL =>
        cases hu with
        | consL _ huL =>
            obtain ⟨d, h₁, h₂⟩ := WCR_sigmaT _ _ _ htL huL
            exact ⟨.cons d s₀, sigmaStarS_consL s₀ h₁, sigmaStarS_consL s₀ h₂⟩
        | consR _ huR =>
            exact ⟨.cons _ _, .single (.consR _ huR), .single (.consL _ htL)⟩
    | consR a₀ htR =>
        cases hu with
        | consL _ huL =>
            exact ⟨.cons _ _, .single (.consL _ huL), .single (.consR _ htR)⟩
        | consR _ huR =>
            obtain ⟨v, h₁, h₂⟩ := WCR_sigmaS _ _ _ htR huR
            exact ⟨.cons a₀ v, sigmaStarS_consR a₀ h₁, sigmaStarS_consR a₀ h₂⟩
    | compL t₀ htL =>
        cases hu with
        | idL _ => cases htL
        | shiftId => cases htL
        | shiftCons _ _ => cases htL
        | mapCons a₀ s₀ _ =>
            cases htL with
            | consL _ h =>
                exact ⟨.cons (.clos _ t₀) (.comp s₀ t₀),
                  .single (.mapCons _ s₀ t₀),
                  .single (.consL _ (.closL t₀ h))⟩
            | consR _ h =>
                exact ⟨.cons (.clos a₀ t₀) (.comp _ t₀),
                  .single (.mapCons a₀ _ t₀),
                  .single (.consR _ (.compL t₀ h))⟩
        | assComp s₁ s₂ _ =>
            cases htL with
            | idL _ => exact sigmaJoinableS_symm (cp_ass_idL _ t₀)
            | shiftId => exact sigmaJoinableS_symm (cp_ass_shiftId t₀)
            | shiftCons _ _ => exact sigmaJoinableS_symm (cp_ass_shiftCons _ _ t₀)
            | mapCons _ _ _ => exact sigmaJoinableS_symm (cp_ass_map _ _ _ t₀)
            | assComp _ _ _ => exact sigmaJoinableS_symm (cp_ass_ass _ _ _ t₀)
            | compL _ h =>
                exact ⟨.comp _ (.comp s₂ t₀),
                  .single (.assComp _ s₂ t₀),
                  .single (.compL _ h)⟩
            | compR _ h =>
                exact ⟨.comp s₁ (.comp _ t₀),
                  .single (.assComp s₁ _ t₀),
                  .single (.compR s₁ (.compL t₀ h))⟩
        | compL _ huL =>
            obtain ⟨v, h₁, h₂⟩ := WCR_sigmaS _ _ _ htL huL
            exact ⟨.comp v t₀, sigmaStarS_compL t₀ h₁, sigmaStarS_compL t₀ h₂⟩
        | compR _ huR =>
            exact ⟨.comp _ _, .single (.compR _ huR), .single (.compL _ htL)⟩
    | compR s₀ htR =>
        cases hu with
        | idL _ => exact ⟨_, .single (.idL _), .single htR⟩
        | shiftId => cases htR
        | shiftCons a₀ _ =>
            cases htR with
            | consL _ _ => exact ⟨u, .single (.shiftCons _ u), .refl _⟩
            | consR _ h => exact ⟨_, .single (.shiftCons a₀ _), .single h⟩
        | mapCons a₀ s' _ =>
            exact ⟨.cons (.clos a₀ _) (.comp s' _),
              .single (.mapCons a₀ s' _),
              sigmaStarS_cons (.single (.closR a₀ htR)) (.single (.compR s' htR))⟩
        | assComp s₁ s₂ _ =>
            exact ⟨.comp s₁ (.comp s₂ _),
              .single (.assComp s₁ s₂ _),
              .single (.compR s₁ (.compR s₂ htR))⟩
        | compL _ huL =>
            exact ⟨.comp _ _, .single (.compL _ huL), .single (.compR _ htR)⟩
        | compR _ huR =>
            obtain ⟨v, h₁, h₂⟩ := WCR_sigmaS _ _ _ htR huR
            exact ⟨.comp s₀ v, sigmaStarS_compR s₀ h₁, sigmaStarS_compR s₀ h₂⟩
end

/-- Equivalence between `SigmaStarT` and `RedStar SigmaStepT`. -/
theorem sigmaStarT_iff_redStar (a b : LTerm) : SigmaStarT a b ↔ RedStar SigmaStepT a b := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | head s _ ih => exact .head s ih
  · intro h; induction h with
    | refl => exact .refl _
    | head s _ ih => exact .head s ih

/-- Equivalence between `SigmaStarS` and `RedStar SigmaStepS`. -/
theorem sigmaStarS_iff_redStar (s t : LSubst) : SigmaStarS s t ↔ RedStar SigmaStepS s t := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | head s _ ih => exact .head s ih
  · intro h; induction h with
    | refl => exact .refl _
    | head s _ ih => exact .head s ih

/-- **Flagship Theorem 2A (`Confluent_sigmaT`):**
The 10-rule `σ`-calculus is globally confluent on all `λσ`-terms (via Newman's Lemma +
`SN_sigmaT` + `WCR_sigmaT`). -/
theorem Confluent_sigmaT : Confluent SigmaStepT := by
  apply newman_lemma SN_sigmaT
  intro a b c hb hc
  obtain ⟨d, h₁, h₂⟩ := WCR_sigmaT a b c hb hc
  exact ⟨d, (sigmaStarT_iff_redStar _ _).mp h₁, (sigmaStarT_iff_redStar _ _).mp h₂⟩

/-- **Flagship Theorem 2B (`Confluent_sigmaS`):**
The 10-rule `σ`-calculus is globally confluent on all explicit substitutions (via Newman's Lemma +
`SN_sigmaS` + `WCR_sigmaS`). -/
theorem Confluent_sigmaS : Confluent SigmaStepS := by
  apply newman_lemma SN_sigmaS
  intro s t u ht hu
  obtain ⟨v, h₁, h₂⟩ := WCR_sigmaS s t u ht hu
  exact ⟨v, (sigmaStarS_iff_redStar _ _).mp h₁, (sigmaStarS_iff_redStar _ _).mp h₂⟩

/-- Direct `SigmaStarT` formulation of `Confluent_sigmaT`. -/
theorem confluent_sigmaStarT {a b c : LTerm} (hb : SigmaStarT a b) (hc : SigmaStarT a c) :
    SigmaJoinableT b c := by
  obtain ⟨d, h₁, h₂⟩ := Confluent_sigmaT a b c
    ((sigmaStarT_iff_redStar _ _).mp hb) ((sigmaStarT_iff_redStar _ _).mp hc)
  exact ⟨d, (sigmaStarT_iff_redStar _ _).mpr h₁, (sigmaStarT_iff_redStar _ _).mpr h₂⟩

/-- Direct `SigmaStarS` formulation of `Confluent_sigmaS`. -/
theorem confluent_sigmaStarS {s t u : LSubst} (ht : SigmaStarS s t) (hu : SigmaStarS s u) :
    SigmaJoinableS t u := by
  obtain ⟨v, h₁, h₂⟩ := Confluent_sigmaS s t u
    ((sigmaStarS_iff_redStar _ _).mp ht) ((sigmaStarS_iff_redStar _ _).mp hu)
  exact ⟨v, (sigmaStarS_iff_redStar _ _).mpr h₁, (sigmaStarS_iff_redStar _ _).mpr h₂⟩

/-- Every `λσ`-term reduces under `σ` to the embedded pure de Bruijn `λ`-term
`embedPure (nfSigma a)`. -/
theorem sigmaStarT_to_embedPure_nfSigma (a : LTerm) :
    SigmaStarT a (embedPure (nfSigma a)) := by
  obtain ⟨b, hstar, hnorm⟩ := sigma_exists_normalT a
  obtain ⟨M, rfl⟩ := (sigmaNormalT_iff_isPureTerm b).mp hnorm
  have hnf : nfSigma a = M := by
    have h1 := nfSigma_invariant_sigmaStar hstar
    rw [nfSigma_embedPure] at h1
    exact h1
  rw [hnf]
  exact hstar

/-- **Flagship Theorem 2C (`sigma_unique_pure_nf`):**
Every ground `λσ`-term `a` has a unique `σ`-normal form, which is pure (`IsPureTerm`) and equals
the embedded meta-level capture-avoiding evaluation `embedPure (nfSigma a)`. -/
theorem sigma_unique_pure_nf (a : LTerm) :
    SigmaStarT a (embedPure (nfSigma a)) ∧
    IsPureTerm (embedPure (nfSigma a)) ∧
    SigmaNormalT (embedPure (nfSigma a)) ∧
    (∀ b, SigmaStarT a b → SigmaNormalT b → b = embedPure (nfSigma a)) := by
  refine ⟨sigmaStarT_to_embedPure_nfSigma a,
          isPureTerm_embedPure (nfSigma a),
          embedPure_normalT (nfSigma a), ?_⟩
  intro b hab hnb
  exact confluent_normalForm_unique Confluent_sigmaT
    ((sigmaStarT_iff_redStar _ _).mp hab)
    ((sigmaStarT_iff_redStar _ _).mp (sigmaStarT_to_embedPure_nfSigma a))
    hnb
    (embedPure_normalT (nfSigma a))

/-- Symmetric-reflexive-transitive `σ`-convertibility on `LTerm`. -/
inductive SigmaConvT : LTerm → LTerm → Prop
  | refl (a : LTerm) : SigmaConvT a a
  | step {a b : LTerm} : SigmaStepT a b → SigmaConvT a b
  | symm {a b : LTerm} : SigmaConvT a b → SigmaConvT b a
  | trans {a b c : LTerm} : SigmaConvT a b → SigmaConvT b c → SigmaConvT a c

/-- **Church–Rosser Equivalence & Decidable `σ`-Equality (`sigmaConvT_iff_nfSigma_eq`):**
Two `λσ`-terms are `σ`-convertible if and only if they have identical pure `σ`-normal forms
`nfSigma a = nfSigma b` (and equivalently are `σ`-joinable). -/
theorem sigmaConvT_iff_nfSigma_eq (a b : LTerm) :
    SigmaConvT a b ↔ nfSigma a = nfSigma b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | step s => exact evalSigma_invariant_sigma s envId
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have toConv : ∀ {x y : LTerm}, SigmaStarT x y → SigmaConvT x y := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl _
      | head s _ ih => exact .trans (.step s) ih
    have ha := toConv (sigmaStarT_to_embedPure_nfSigma a)
    have hb := toConv (sigmaStarT_to_embedPure_nfSigma b)
    rw [h] at ha
    exact .trans ha (.symm hb)

end PNP.ACCL91SigmaConfluenceSNCore
