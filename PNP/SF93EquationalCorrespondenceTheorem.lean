/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SF93LambdaCAndCPSCore
import PNP.SF93InverseUnCPSTransCore
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

/-!
# Sabry–Felleisen (1993) Equational Correspondence, Setoid Isomorphism, and `λ_v` Incompleteness

This module establishes the two flagship theorems of Amr Sabry and Matthias Felleisen,
*"Reasoning about programs in continuation-passing style"*, *LISP and Symbolic Computation*
**6**(3–4):289–360 (November 1993), `doi:10.1007/bf01019462`:

1. **Flagship Theorem 2 (Equational Correspondence and Quotient Setoid Isomorphism):**
   - `sf93_equational_correspondence_source`:
     `LambdaCEq M N ↔ CPSEq (cpsTerm M) (cpsTerm N)`.
   - `sf93_equational_correspondence_target`:
     `CPSEq P Q ↔ LambdaCEq (unCPS P) (unCPS Q)`.
   - `sf93_quotient_iso`:
     Explicit `Equiv` isomorphism `Quotient srcSetoid ≃ Quotient cpsSetoid` induced by
     `cpsTerm` and `unCPS`.

2. **Flagship Theorem 3 (Sharpness — Strict Failure of Plotkin's `λ_v` Without `β_lift` / `β_flat`):**
   - Formalizes Plotkin's pure CBV calculus `LambdaVEq` (`β_v` + `η_v`).
   - Proves full **Church–Rosser confluence of `LambdaVEq`** (`lambdaVEq_iff_joinable`) via
     parallel `β_v + η_v` reduction (`ParV`) and Takahashi's complete development (`cd`).
   - Exhibits four concrete Sabry–Felleisen incompleteness witnesses (`β_liftL`, `β_liftR`,
     `β_flat`, `β_id`), proving for each pair `(M₁, M₂)` simultaneously that:
     (a) `CPSEq (cpsTerm M₁) (cpsTerm M₂)`,
     (b) `LambdaCEq M₁ M₂`, and
     (c) `¬ LambdaVEq M₁ M₂`.

3. **Concrete Kernel-Verified (`rfl` / `decide`) Computational Witnesses:**
   Explicit round-trip evaluations of `cpsTerm` and `unCPS` on identity, value application,
   nested `let`-lifting, and A-Normal Form (ANF) normalization (Flanagan–Sabry–Duba–Felleisen
   1993).
-/

namespace PNP.SF93EquationalCorrespondenceTheorem

open PNP.SF93LambdaCAndCPSCore
open PNP.SF93InverseUnCPSTransCore

/-! ## Section 1: Flagship Theorem 2 — Equational Correspondence and Quotient Isomorphism -/

/-- **Sabry–Felleisen (1993) Equational Correspondence (Source Reflection):**
Two source CBV terms are provably equal in the computational `λ_c`-calculus if and only if
their administrative-free CPS translations are `β_η`-equal in the stratified CPS calculus
(`doi:10.1007/bf01019462`, Theorem 5.3). -/
theorem sf93_equational_correspondence_source (M N : SrcTerm) :
    LambdaCEq M N ↔ CPSEq (cpsTerm M) (cpsTerm N) := by
  constructor
  · exact sf93_cps_sound
  · intro h
    exact .trans (.symm (sf93_uncps_cps_eq M))
      (.trans (sf93_uncps_sound h) (sf93_uncps_cps_eq N))

/-- **Sabry–Felleisen (1993) Equational Correspondence (Target Reflection):**
Two well-formed stratified CPS terms are `β_η`-equal if and only if their direct-style
inverses under `unCPS` are provably equal in `λ_c`. -/
theorem sf93_equational_correspondence_target (P Q : CPSTerm) :
    CPSEq P Q ↔ LambdaCEq (unCPS P) (unCPS Q) := by
  constructor
  · exact sf93_uncps_sound
  · intro h
    exact .trans (.symm (sf93_cps_uncps_eq P))
      (.trans (sf93_cps_sound h) (sf93_cps_uncps_eq Q))

/-- Setoid on `SrcTerm` induced by the Sabry–Felleisen computational `λ_c` theory. -/
def srcSetoid : Setoid SrcTerm where
  r := LambdaCEq
  iseqv := ⟨LambdaCEq.refl, fun h => LambdaCEq.symm h, fun h₁ h₂ => LambdaCEq.trans h₁ h₂⟩

/-- Setoid on `CPSTerm` induced by the stratified CPS `β_η` theory. -/
def cpsSetoid : Setoid CPSTerm where
  r := CPSEq
  iseqv := ⟨CPSEq.refl, fun h => CPSEq.symm h, fun h₁ h₂ => CPSEq.trans h₁ h₂⟩

/-- Quotient of source terms modulo `λ_c` equivalence (`SrcTerm / LambdaCEq`). -/
abbrev SrcQuot : Type := Quotient srcSetoid

/-- Quotient of stratified CPS terms modulo CPS `β_η` equivalence (`CPSTerm / CPSEq`). -/
abbrev CPSQuot : Type := Quotient cpsSetoid

/-- Induced CPS map on equivalence classes `SrcQuot → CPSQuot`. -/
def cpsQuot : SrcQuot → CPSQuot :=
  Quotient.lift (fun M => Quotient.mk cpsSetoid (cpsTerm M))
    (fun _ _ h => Quotient.sound (sf93_cps_sound h))

/-- Induced direct-style inverse map on equivalence classes `CPSQuot → SrcQuot`. -/
def unCPSQuot : CPSQuot → SrcQuot :=
  Quotient.lift (fun P => Quotient.mk srcSetoid (unCPS P))
    (fun _ _ h => Quotient.sound (sf93_uncps_sound h))

/-- Left inverse identity on quotients: `unCPSQuot (cpsQuot q) = q`. -/
theorem unCPSQuot_cpsQuot (q : SrcQuot) : unCPSQuot (cpsQuot q) = q := by
  refine Quotient.inductionOn q (fun M => ?_)
  exact Quotient.sound (sf93_uncps_cps_eq M)

/-- Right inverse identity on quotients: `cpsQuot (unCPSQuot q) = q`. -/
theorem cpsQuot_unCPSQuot (q : CPSQuot) : cpsQuot (unCPSQuot q) = q := by
  refine Quotient.inductionOn q (fun P => ?_)
  exact Quotient.sound (sf93_cps_uncps_eq P)

/-- **Sabry–Felleisen (1993) Quotient Setoid Isomorphism (`SrcTerm / λ_c ≃ CPSTerm / β_η`):**
`cpsTerm` and `unCPS` induce mutually inverse bijections between source `λ_c` equivalence
classes and stratified CPS `β_η` equivalence classes. -/
def sf93_quotient_iso : SrcQuot ≃ CPSQuot where
  toFun := cpsQuot
  invFun := unCPSQuot
  left_inv := unCPSQuot_cpsQuot
  right_inv := cpsQuot_unCPSQuot

/-- Evaluating `sf93_quotient_iso` on a source class computes the class of `cpsTerm`. -/
theorem sf93_quotient_iso_mk (M : SrcTerm) :
    sf93_quotient_iso (Quotient.mk srcSetoid M) = Quotient.mk cpsSetoid (cpsTerm M) := rfl

/-- Evaluating `sf93_quotient_iso.symm` on a CPS class computes the class of `unCPS`. -/
theorem sf93_quotient_iso_symm_mk (P : CPSTerm) :
    sf93_quotient_iso.symm (Quotient.mk cpsSetoid P) = Quotient.mk srcSetoid (unCPS P) := rfl

/-- Bundled Flagship Theorem 2: source reflection, target reflection, and quotient bijection. -/
theorem sf93_main_equational_correspondence :
    (∀ M N : SrcTerm, LambdaCEq M N ↔ CPSEq (cpsTerm M) (cpsTerm N)) ∧
    (∀ P Q : CPSTerm, CPSEq P Q ↔ LambdaCEq (unCPS P) (unCPS Q)) ∧
    Function.Bijective cpsQuot ∧
    Function.Bijective unCPSQuot :=
  ⟨sf93_equational_correspondence_source,
   sf93_equational_correspondence_target,
   sf93_quotient_iso.bijective,
   sf93_quotient_iso.symm.bijective⟩

/-! ## Section 2: Plotkin's `λ_v`-Calculus and Full Church–Rosser Confluence -/

/-- Pure Plotkin (1975) Call-by-Value `λ_v`-calculus: equivalence and congruence closure of
`β_v` and `η_v` ONLY (dropping `β_lift`, `β_flat`, and `β_id`). -/
inductive LambdaVEq : SrcTerm → SrcTerm → Prop
  | refl (M : SrcTerm) : LambdaVEq M M
  | symm {M N : SrcTerm} : LambdaVEq M N → LambdaVEq N M
  | trans {M N P : SrcTerm} : LambdaVEq M N → LambdaVEq N P → LambdaVEq M P
  | lam_cong {M M' : SrcTerm} : LambdaVEq M M' → LambdaVEq (.lam M) (.lam M')
  | app_cong {M M' N N' : SrcTerm} :
      LambdaVEq M M' → LambdaVEq N N' → LambdaVEq (.app M N) (.app M' N')
  | betaV (M V : SrcTerm) (hV : IsVal V) :
      LambdaVEq (.app (.lam M) V) (subst0 M V)
  | etaV (V : SrcTerm) (hV : IsVal V) :
      LambdaVEq (.lam (.app (shift1 V) (.var 0))) V

/-- Every Plotkin `λ_v` equation is also valid in Sabry–Felleisen `λ_c`. -/
theorem lambdaVEq_imp_lambdaCEq {M N : SrcTerm} (h : LambdaVEq M N) : LambdaCEq M N := by
  induction h with
  | refl M => exact .refl M
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lam_cong _ ih => exact .lam_cong ih
  | app_cong _ _ ih₁ ih₂ => exact .app_cong ih₁ ih₂
  | betaV M V hV => exact .betaV M V hV
  | etaV V hV => exact .etaV V hV

/-- Parallel `β_v + η_v` reduction on `SrcTerm` (Takahashi's parallel reduction method for
Plotkin's `λ_v`-calculus). -/
inductive ParV : SrcTerm → SrcTerm → Prop
  | var (n : Nat) : ParV (.var n) (.var n)
  | lam {M M' : SrcTerm} : ParV M M' → ParV (.lam M) (.lam M')
  | app {M M' N N' : SrcTerm} : ParV M M' → ParV N N' → ParV (.app M N) (.app M' N')
  | betaV {M M' V V' : SrcTerm} :
      ParV M M' → ParV V V' → IsVal V → ParV (.app (.lam M) V) (subst0 M' V')
  | etaV {V V' : SrcTerm} :
      ParV V V' → IsVal V → ParV (.lam (.app (shift1 V) (.var 0))) V'

/-- Reflexivity of `ParV`. -/
theorem parV_refl (M : SrcTerm) : ParV M M := by
  induction M with
  | var n => exact .var n
  | lam M ih => exact .lam ih
  | app M N ihM ihN => exact .app ihM ihN

/-- `ParV` preserves syntactic valuehood. -/
theorem parV_preserves_isVal {V V' : SrcTerm} (h : ParV V V') (hV : IsVal V) : IsVal V' := by
  induction h with
  | var n => exact .var n
  | lam _ _ => exact .lam _
  | app _ _ _ _ => cases hV
  | betaV _ _ _ _ _ => cases hV
  | etaV _ hU ih => exact ih hU

/-- Every single `ParV` step is valid in `LambdaVEq`. -/
theorem parV_imp_lambdaVEq {M N : SrcTerm} (h : ParV M N) : LambdaVEq M N := by
  induction h with
  | var n => exact .refl (.var n)
  | lam _ ih => exact .lam_cong ih
  | app _ _ ih₁ ih₂ => exact .app_cong ih₁ ih₂
  | betaV _ hV hVal ihM ihV =>
    exact .trans (.app_cong (.lam_cong ihM) ihV)
      (.betaV _ _ (parV_preserves_isVal hV hVal))
  | etaV _ hVal ih =>
    exact .trans (.etaV _ hVal) ih

/-- Variable renaming preserves `ParV`. -/
theorem parV_ren (ρ : Nat → Nat) {M N : SrcTerm} (h : ParV M N) :
    ParV (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | var n => exact .var (ρ n)
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ ρ) (ih₂ ρ)
  | betaV _ _ hVal ihM ihV =>
    simp only [ren]
    rw [ren_subst0]
    exact .betaV (ihM (liftRen ρ)) (ihV ρ) (isVal_ren hVal)
  | etaV _ hVal ih =>
    simp only [ren, liftRen]
    rw [ren_liftRen_shift1]
    exact .etaV (ih ρ) (isVal_ren hVal)

/-- Value parallel substitution preserves `ParV`. -/
theorem parV_subst {σ τ : Nat → SrcTerm}
    (hσ : IsValSubst σ) (hστ : ∀ n, ParV (σ n) (τ n))
    {M N : SrcTerm} (h : ParV M N) :
    ParV (subst σ M) (subst τ N) := by
  induction h generalizing σ τ with
  | var n => exact hστ n
  | lam _ ih =>
    refine .lam (ih (isValSubst_liftSubst hσ) ?_)
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parV_ren Nat.succ (hστ k)
  | app _ _ ih₁ ih₂ =>
    exact .app (ih₁ hσ hστ) (ih₂ hσ hστ)
  | betaV _ _ hVal ihM ihV =>
    simp only [subst]
    rw [subst_subst0]
    refine .betaV (ihM (isValSubst_liftSubst hσ) ?_) (ihV hσ hστ) (isVal_subst hσ hVal)
    intro n
    cases n with
    | zero => exact .var 0
    | succ k => exact parV_ren Nat.succ (hστ k)
  | @etaV V _ _ hVal ih =>
    simp only [subst, liftSubst]
    have hsh : subst (liftSubst σ) (shift1 V) = shift1 (subst σ V) := by
      simp only [shift1]
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) V
    rw [hsh]
    exact .etaV (ih hσ hστ) (isVal_subst hσ hVal)

/-- Single value substitution preserves `ParV`. -/
theorem parV_subst0 {M M' V V' : SrcTerm}
    (hM : ParV M M') (hV : ParV V V') (hVal : IsVal V) :
    ParV (subst0 M V) (subst0 M' V') := by
  refine parV_subst (isValSubst_consSubst hVal (fun n => .var n)) ?_ hM
  intro n
  cases n with
  | zero => exact hV
  | succ k => exact .var k

/-! ### Injective Renaming Inversion and `unShift1?` -/

/-- Lift a renaming under `d` binders (`liftRen^d ρ`). -/
def liftRenN : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, ρ => ρ
  | d + 1, ρ => liftRen (liftRenN d ρ)

/-- Explicit closed form for `liftRenN d ρ x`. -/
theorem liftRenN_eq (d : Nat) (ρ : Nat → Nat) (x : Nat) :
    liftRenN d ρ x = if x < d then x else d + ρ (x - d) := by
  induction d generalizing x with
  | zero =>
    simp [liftRenN]
  | succ d ih =>
    cases x with
    | zero =>
      simp [liftRenN, liftRen]
    | succ k =>
      simp only [liftRenN, liftRen, ih k]
      by_cases hk : k < d
      · have h1 : k + 1 < d + 1 := by omega
        simp [hk, h1]
      · have h1 : ¬ (k + 1 < d + 1) := by omega
        have hsub : k + 1 - (d + 1) = k - d := by omega
        simp [hk, h1, hsub]
        omega

/-- `Nat.succ` is injective. -/
theorem succ_injective : Function.Injective Nat.succ :=
  fun _ _ h => Nat.succ.inj h

/-- Lifting an injective renaming stays injective. -/
theorem liftRen_injective {ρ : Nat → Nat} (hρ : Function.Injective ρ) :
    Function.Injective (liftRen ρ) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · simp [liftRen] at hab
  · simp [liftRen] at hab
  · simp only [liftRen, Nat.succ.injEq] at hab
    exact congrArg Nat.succ (hρ hab)

/-- Lifting an injective renaming `d` times stays injective. -/
theorem liftRenN_injective (d : Nat) {ρ : Nat → Nat} (hρ : Function.Injective ρ) :
    Function.Injective (liftRenN d ρ) := by
  induction d with
  | zero => exact hρ
  | succ d ih => exact liftRen_injective ih

/-- Renaming by an injective function is injective on `SrcTerm`. -/
theorem ren_injective {ρ : Nat → Nat} (hρ : Function.Injective ρ) :
    Function.Injective (ren ρ) := by
  intro M N h
  induction M generalizing N ρ with
  | var m =>
    cases N with
    | var n =>
      simp only [ren, SrcTerm.var.injEq] at h
      exact congrArg SrcTerm.var (hρ h)
    | lam _ => cases h
    | app _ _ => cases h
  | lam M ih =>
    cases N with
    | var _ => cases h
    | lam N =>
      simp only [ren, SrcTerm.lam.injEq] at h
      exact congrArg SrcTerm.lam (ih (liftRen_injective hρ) h)
    | app _ _ => cases h
  | app M₁ M₂ ih₁ ih₂ =>
    cases N with
    | var _ => cases h
    | lam _ => cases h
    | app N₁ N₂ =>
      simp only [ren, SrcTerm.app.injEq] at h
      rw [ih₁ hρ h.1, ih₂ hρ h.2]

/-- Pullback of `ren (liftRenN d (liftRen ρ)) M = ren (liftRenN d Nat.succ) U`:
when `ρ` is injective, both sides factor through a common preimage `U₀`. -/
theorem ren_liftRenN_eq_shift (d : Nat) {ρ : Nat → Nat} (_hρ : Function.Injective ρ)
    (M U : SrcTerm)
    (h : ren (liftRenN d (liftRen ρ)) M = ren (liftRenN d Nat.succ) U) :
    ∃ U₀ : SrcTerm, M = ren (liftRenN d Nat.succ) U₀ ∧ U = ren (liftRenN d ρ) U₀ := by
  induction M generalizing U d with
  | var x =>
    cases U with
    | var y =>
      simp only [ren, SrcTerm.var.injEq, liftRenN_eq] at h
      by_cases hx : x < d
      · have hy : y < d := by
          by_contra hy
          simp only [hx, ↓reduceIte, hy] at h
          omega
        simp only [hx, hy, ↓reduceIte] at h
        refine ⟨.var x, ?_, ?_⟩
        · simp [ren, liftRenN_eq, hx]
        · simp [ren, liftRenN_eq, hx, h.symm]
      · by_cases hxeq : x = d
        · rcases hxeq with rfl
          have h0 : liftRen ρ (x - x) = 0 := by simp [liftRen]
          simp only [hx, ↓reduceIte, h0, Nat.add_zero] at h
          by_cases hy : y < x
          · simp only [hy, ↓reduceIte] at h
            omega
          · simp only [hy, ↓reduceIte] at h
            omega
        · have hxgt : d < x := by omega
          have hxd : x - d = (x - d - 1) + 1 := by omega
          have hlift : liftRen ρ (x - d) = ρ (x - d - 1) + 1 := by
            rw [hxd]
            rfl
          simp only [hx, ↓reduceIte, hlift] at h
          have hy : ¬ (y < d) := by
            intro hy
            simp only [hy, ↓reduceIte] at h
            omega
          simp only [hy, ↓reduceIte] at h
          refine ⟨.var (x - 1), ?_, ?_⟩
          · have h1 : ¬ (x - 1 < d) := by omega
            simp only [ren, liftRenN_eq, h1, ↓reduceIte, SrcTerm.var.injEq]
            omega
          · have h1 : ¬ (x - 1 < d) := by omega
            have h2 : x - 1 - d = x - d - 1 := by omega
            simp only [ren, liftRenN_eq, h1, ↓reduceIte, h2, SrcTerm.var.injEq]
            omega
    | lam _ => cases h
    | app _ _ => cases h
  | lam M ih =>
    cases U with
    | var _ => cases h
    | lam U =>
      simp only [ren, SrcTerm.lam.injEq] at h
      rcases ih (d + 1) U h with ⟨U₀, hM, hU⟩
      exact ⟨.lam U₀, by simp [ren, liftRenN, hM], by simp [ren, liftRenN, hU]⟩
    | app _ _ => cases h
  | app M₁ M₂ ih₁ ih₂ =>
    cases U with
    | var _ => cases h
    | lam _ => cases h
    | app U₁ U₂ =>
      simp only [ren, SrcTerm.app.injEq] at h
      rcases ih₁ d U₁ h.1 with ⟨V₁, hM₁, hU₁⟩
      rcases ih₂ d U₂ h.2 with ⟨V₂, hM₂, hU₂⟩
      exact ⟨.app V₁ V₂, by simp [ren, hM₁, hM₂], by simp [ren, hU₁, hU₂]⟩

/-- Special case `d = 0` of `ren_liftRenN_eq_shift`: if `ren (liftRen ρ) M = shift1 U`
for injective `ρ`, then `M = shift1 U₀` and `U = ren ρ U₀`. -/
theorem ren_liftRen_eq_shift1 {ρ : Nat → Nat} (hρ : Function.Injective ρ)
    {M U : SrcTerm} (h : ren (liftRen ρ) M = shift1 U) :
    ∃ U₀ : SrcTerm, M = shift1 U₀ ∧ U = ren ρ U₀ :=
  ren_liftRenN_eq_shift 0 hρ M U h

/-- Inversion of `ParV` along any injective renaming: if `ParV (ren ρ M) N`, then `N` is
itself of the form `ren ρ M'` with `ParV M M'`. -/
theorem parV_ren_inv {ρ : Nat → Nat} (hρ : Function.Injective ρ)
    {M N : SrcTerm} (h : ParV (ren ρ M) N) :
    ∃ M' : SrcTerm, N = ren ρ M' ∧ ParV M M' := by
  generalize hEq : ren ρ M = T at h
  induction h generalizing M ρ with
  | var n =>
    cases M with
    | var m =>
      simp only [ren, SrcTerm.var.injEq] at hEq
      exact ⟨.var m, by simp [ren, hEq], .var m⟩
    | lam _ => cases hEq
    | app _ _ => cases hEq
  | lam h1 ih =>
    cases M with
    | var _ => cases hEq
    | lam M₀ =>
      simp only [ren, SrcTerm.lam.injEq] at hEq
      rcases ih (liftRen_injective hρ) hEq with ⟨M₀', rfl, hM₀⟩
      exact ⟨.lam M₀', rfl, .lam hM₀⟩
    | app _ _ => cases hEq
  | app h1 h2 ih₁ ih₂ =>
    cases M with
    | var _ => cases hEq
    | lam _ => cases hEq
    | app M₁ M₂ =>
      simp only [ren, SrcTerm.app.injEq] at hEq
      rcases ih₁ hρ hEq.1 with ⟨M₁', rfl, hM₁⟩
      rcases ih₂ hρ hEq.2 with ⟨M₂', rfl, hM₂⟩
      exact ⟨.app M₁' M₂', rfl, .app hM₁ hM₂⟩
  | betaV h1 h2 hVal ih₁ ih₂ =>
    cases M with
    | var _ => cases hEq
    | lam _ => cases hEq
    | app M₁ M₂ =>
      cases M₁ with
      | var _ => cases hEq
      | app _ _ => cases hEq
      | lam M₀ =>
        simp only [ren, SrcTerm.app.injEq, SrcTerm.lam.injEq] at hEq
        rcases ih₁ (liftRen_injective hρ) hEq.1 with ⟨M₀', rfl, hM₀⟩
        rcases ih₂ hρ hEq.2 with ⟨M₂', rfl, hM₂⟩
        have hValM₂ : IsVal M₂ := by
          rw [← hEq.2] at hVal
          exact (isVal_ren_iff ρ M₂).1 hVal
        exact ⟨subst0 M₀' M₂', (ren_subst0 ρ M₀' M₂').symm, .betaV hM₀ hM₂ hValM₂⟩
  | etaV h1 hVal ih =>
    cases M with
    | var _ => cases hEq
    | app _ _ => cases hEq
    | lam M₀ =>
      simp only [ren, SrcTerm.lam.injEq] at hEq
      cases M₀ with
      | var _ => cases hEq
      | lam _ => cases hEq
      | app M₁ M₂ =>
        simp only [ren, SrcTerm.app.injEq] at hEq
        cases M₂ with
        | lam _ => cases hEq.2
        | app _ _ => cases hEq.2
        | var k =>
          simp only [ren, SrcTerm.var.injEq] at hEq
          have hk : k = 0 := by
            cases k with
            | zero => rfl
            | succ j => simp [liftRen] at hEq
          subst hk
          rcases ren_liftRen_eq_shift1 hρ hEq.1 with ⟨U₀, rfl, hU⟩
          have hValU₀ : IsVal U₀ := by
            rw [hU] at hVal
            exact (isVal_ren_iff ρ U₀).1 hVal
          rcases ih hρ hU.symm with ⟨U₀', rfl, hU₀⟩
          exact ⟨U₀', rfl, .etaV hU₀ hValU₀⟩

/-- Decidable syntactic unshifting at binder depth `d`: checks whether variable `d` does not
occur free and decrements all indices `> d` by `1`. -/
def unShiftAt? (d : Nat) : SrcTerm → Option SrcTerm
  | .var n =>
    if n < d then some (.var n)
    else if n == d then none
    else some (.var (n - 1))
  | .lam M => (unShiftAt? (d + 1) M).map SrcTerm.lam
  | .app M N =>
    match unShiftAt? d M, unShiftAt? d N with
    | some M', some N' => some (.app M' N')
    | _, _ => none

/-- Exact specification of `unShiftAt?`: `unShiftAt? d M = some V ↔ M = ren (liftRenN d Nat.succ) V`. -/
theorem unShiftAt?_eq_some_iff (d : Nat) (M V : SrcTerm) :
    unShiftAt? d M = some V ↔ M = ren (liftRenN d Nat.succ) V := by
  induction M generalizing d V with
  | var n =>
    constructor
    · intro h
      unfold unShiftAt? at h
      by_cases hlt : n < d
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [ren, liftRenN_eq, hlt]
      · by_cases heq : n = d
        · simp [heq] at h
        · have hbeq : (n == d) = false := beq_false_of_ne heq
          simp only [hlt, hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have h1 : ¬ (n - 1 < d) := by omega
          simp only [ren, liftRenN_eq, h1, ↓reduceIte, SrcTerm.var.injEq]
          omega
    · intro h
      cases V with
      | var k =>
        simp only [ren, liftRenN_eq, SrcTerm.var.injEq] at h
        subst h
        unfold unShiftAt?
        by_cases hk : k < d
        · simp [hk]
        · have h1 : ¬ (d + (k - d).succ < d) := by omega
          have h2 : (d + (k - d).succ == d) = false := beq_false_of_ne (by omega)
          have h3 : d + (k - d).succ - 1 = k := by omega
          simp [hk, h1, h2, h3]
      | lam _ => cases h
      | app _ _ => cases h
  | lam M ih =>
    constructor
    · intro h
      unfold unShiftAt? at h
      cases hM : unShiftAt? (d + 1) M with
      | none => simp [hM] at h
      | some M' =>
        simp only [hM, Option.map_some, Option.some.injEq] at h
        subst h
        have := (ih (d + 1) M').1 hM
        simp [ren, liftRenN, this]
    · intro h
      cases V with
      | var _ => cases h
      | app _ _ => cases h
      | lam V₀ =>
        simp only [ren, SrcTerm.lam.injEq] at h
        have hM := (ih (d + 1) V₀).2 h
        simp [unShiftAt?, hM]
  | app M₁ M₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold unShiftAt? at h
      cases h1 : unShiftAt? d M₁ with
      | none => simp [h1] at h
      | some V₁ =>
        cases h2 : unShiftAt? d M₂ with
        | none => simp [h1, h2] at h
        | some V₂ =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h
          simp [ren, (ih₁ d V₁).1 h1, (ih₂ d V₂).1 h2]
    · intro h
      cases V with
      | var _ => cases h
      | lam _ => cases h
      | app V₁ V₂ =>
        simp only [ren, SrcTerm.app.injEq] at h
        simp [unShiftAt?, (ih₁ d V₁).2 h.1, (ih₂ d V₂).2 h.2]

/-- Top-level unshift test: `unShift1? M = some V ↔ M = shift1 V`. -/
def unShift1? (M : SrcTerm) : Option SrcTerm :=
  unShiftAt? 0 M

/-- Exact specification of `unShift1?`. -/
theorem unShift1?_eq_some_iff (M V : SrcTerm) :
    unShift1? M = some V ↔ M = shift1 V :=
  unShiftAt?_eq_some_iff 0 M V

/-- Structural size of a `SrcTerm` (invariant under renaming). -/
def termSize : SrcTerm → Nat
  | .var _ => 1
  | .lam M => termSize M + 1
  | .app M N => termSize M + termSize N + 1

/-- Renaming preserves `termSize`. -/
theorem termSize_ren (ρ : Nat → Nat) (M : SrcTerm) : termSize (ren ρ M) = termSize M := by
  induction M generalizing ρ with
  | var _ => rfl
  | lam M ih => simp [ren, termSize, ih]
  | app M N ihM ihN => simp [ren, termSize, ihM, ihN]

/-- `termSize` of a shifted term equals the original `termSize`. -/
theorem termSize_shift1 (M : SrcTerm) : termSize (shift1 M) = termSize M :=
  termSize_ren Nat.succ M

/-- Every `SrcTerm` has strictly positive `termSize`. -/
theorem termSize_pos (M : SrcTerm) : 1 ≤ termSize M := by
  cases M with
  | var _ => exact Nat.le_refl 1
  | lam _ => simp [termSize]
  | app _ _ => simp [termSize]

/-- Fuel-bounded complete development `cdFuel k M` for `ParV` (`β_v + η_v`), contracting every
visible `β_v` and `η_v` redex simultaneously via pure structural recursion on `k`. -/
def cdFuel : Nat → SrcTerm → SrcTerm
  | 0, M => M
  | _ + 1, .var n => .var n
  | k + 1, .app (.lam M₀) V =>
    if isValB V then subst0 (cdFuel k M₀) (cdFuel k V)
    else .app (cdFuel k (.lam M₀)) (cdFuel k V)
  | k + 1, .app M₁ M₂ => .app (cdFuel k M₁) (cdFuel k M₂)
  | k + 1, .lam (.app M₀ (.var 0)) =>
    match unShift1? M₀ with
    | some V =>
      if isValB V then cdFuel k V
      else .lam (cdFuel k (.app M₀ (.var 0)))
    | none => .lam (cdFuel k (.app M₀ (.var 0)))
  | k + 1, .lam M₀ => .lam (cdFuel k M₀)

/-- Once fuel `k ≥ termSize M`, adding one unit of fuel does not change `cdFuel k M`. -/
theorem cdFuel_succ (k : Nat) : ∀ M : SrcTerm, termSize M ≤ k → cdFuel (k + 1) M = cdFuel k M := by
  induction k with
  | zero =>
    intro M h
    have := termSize_pos M
    omega
  | succ k ih =>
    intro M h
    cases M with
    | var n => rfl
    | app M₁ M₂ =>
      cases M₁ with
      | var m =>
        simp only [cdFuel]
        have hkm : cdFuel k (.var m) = .var m := by
          cases k with
          | zero =>
            simp [termSize] at h
          | succ _ => rfl
        rw [hkm, ih M₂ (by simp [termSize] at h ⊢; omega)]
      | app A B =>
        simp only [cdFuel]
        rw [ih (.app A B) (by simp [termSize] at h ⊢; omega),
            ih M₂ (by simp [termSize] at h ⊢; omega)]
      | lam M₀ =>
        simp only [cdFuel]
        cases hvb : isValB M₂
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih (.lam M₀) (by simp [termSize] at h ⊢; omega),
              ih M₂ (by simp [termSize] at h ⊢; omega)]
        · simp only [↓reduceIte]
          rw [ih M₀ (by simp [termSize] at h ⊢; omega), ih M₂ (by simp [termSize] at h ⊢; omega)]
    | lam M₀ =>
      cases M₀ with
      | var m =>
        simp only [cdFuel]
        have hkm : cdFuel k (.var m) = .var m := by
          cases k with
          | zero => simp [termSize] at h
          | succ _ => rfl
        rw [hkm]
      | lam M₁ =>
        simp only [cdFuel]
        rw [ih (.lam M₁) (by simp [termSize] at h ⊢; omega)]
      | app A B =>
        cases B with
        | lam B₀ =>
          simp only [cdFuel]
          rw [ih (.app A (.lam B₀)) (by simp [termSize] at h ⊢; omega)]
        | app B₁ B₂ =>
          simp only [cdFuel]
          rw [ih (.app A (.app B₁ B₂)) (by simp [termSize] at h ⊢; omega)]
        | var b =>
          cases b with
          | succ b' =>
            simp only [cdFuel]
            rw [ih (.app A (.var (b' + 1))) (by simp [termSize] at h ⊢; omega)]
          | zero =>
            simp only [cdFuel]
            cases hun : unShift1? A with
            | none =>
              simp only []
              rw [ih (.app A (.var 0)) (by simp [termSize] at h ⊢; omega)]
            | some V =>
              have hA := (unShift1?_eq_some_iff A V).1 hun
              have hSz : termSize V = termSize A := by rw [hA, termSize_shift1]
              cases hvb : isValB V
              · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
                rw [ih (.app A (.var 0)) (by simp [termSize] at h ⊢; omega)]
              · simp only [hvb, ↓reduceIte]
                exact ih V (by simp [termSize] at h; omega)

/-- `cdFuel k` commutes with every injective renaming `ρ`. -/
theorem cdFuel_ren (k : Nat) :
    ∀ {ρ : Nat → Nat}, Function.Injective ρ →
      ∀ M : SrcTerm, cdFuel k (ren ρ M) = ren ρ (cdFuel k M) := by
  induction k with
  | zero =>
    intro ρ _ M
    rfl
  | succ k ih =>
    intro ρ hρ M
    cases M with
    | var n => rfl
    | app M₁ M₂ =>
      cases M₁ with
      | var m =>
        simp only [ren, cdFuel]
        have h1 : cdFuel k (.var (ρ m)) = ren ρ (cdFuel k (.var m)) := ih hρ (.var m)
        rw [h1, ih hρ M₂]
      | app A B =>
        simp only [ren, cdFuel]
        have h1 : cdFuel k (.app (ren ρ A) (ren ρ B)) = ren ρ (cdFuel k (.app A B)) :=
          ih hρ (.app A B)
        rw [h1, ih hρ M₂]
      | lam M₀ =>
        simp only [ren, cdFuel]
        have hvb : isValB (ren ρ M₂) = isValB M₂ := by
          cases M₂ <;> rfl
        rw [hvb]
        cases hvb2 : isValB M₂
        · simp only [Bool.false_eq_true, ↓reduceIte, ren]
          have h1 : cdFuel k (.lam (ren (liftRen ρ) M₀)) = ren ρ (cdFuel k (.lam M₀)) :=
            ih hρ (.lam M₀)
          rw [h1, ih hρ M₂]
        · simp only [↓reduceIte]
          rw [ih (liftRen_injective hρ) M₀, ih hρ M₂, ren_subst0]
    | lam M₀ =>
      cases M₀ with
      | var m =>
        simp only [ren, cdFuel]
        have h1 : cdFuel k (.var (liftRen ρ m)) = ren (liftRen ρ) (cdFuel k (.var m)) :=
          ih (liftRen_injective hρ) (.var m)
        rw [h1]
      | lam M₁ =>
        simp only [ren, cdFuel]
        have h1 : cdFuel k (.lam (ren (liftRen (liftRen ρ)) M₁)) =
            ren (liftRen ρ) (cdFuel k (.lam M₁)) := ih (liftRen_injective hρ) (.lam M₁)
        rw [h1]
      | app A B =>
        cases B with
        | lam B₀ =>
          simp only [ren, cdFuel]
          have h1 : cdFuel k (.app (ren (liftRen ρ) A) (.lam (ren (liftRen (liftRen ρ)) B₀))) =
              ren (liftRen ρ) (cdFuel k (.app A (.lam B₀))) :=
            ih (liftRen_injective hρ) (.app A (.lam B₀))
          rw [h1]
        | app B₁ B₂ =>
          simp only [ren, cdFuel]
          have h1 : cdFuel k (.app (ren (liftRen ρ) A) (.app (ren (liftRen ρ) B₁) (ren (liftRen ρ) B₂))) =
              ren (liftRen ρ) (cdFuel k (.app A (.app B₁ B₂))) :=
            ih (liftRen_injective hρ) (.app A (.app B₁ B₂))
          rw [h1]
        | var b =>
          cases b with
          | succ b' =>
            simp only [ren, liftRen, cdFuel]
            have h1 := ih (liftRen_injective hρ) (.app A (.var (b' + 1)))
            simpa [ren, liftRen] using h1
          | zero =>
            simp only [ren, liftRen, cdFuel]
            cases hun : unShift1? A with
            | some V =>
              have hA : A = shift1 V := (unShift1?_eq_some_iff A V).1 hun
              have hshift : ren (liftRen ρ) A = shift1 (ren ρ V) := by
                rw [hA]
                exact ren_liftRen_shift1 ρ V
              have hun2 : unShift1? (ren (liftRen ρ) A) = some (ren ρ V) :=
                (unShift1?_eq_some_iff _ _).2 hshift
              rw [hun2]
              dsimp only
              have hvb : isValB (ren ρ V) = isValB V := by
                cases V <;> rfl
              rw [hvb]
              cases hvb2 : isValB V
              · simp only [Bool.false_eq_true, ↓reduceIte, ren]
                have h1 := ih (liftRen_injective hρ) (.app A (.var 0))
                simpa [ren, liftRen] using h1
              · simp only [↓reduceIte]
                exact ih hρ V
            | none =>
              have hun2 : unShift1? (ren (liftRen ρ) A) = none := by
                cases h2 : unShift1? (ren (liftRen ρ) A) with
                | none => rfl
                | some W =>
                  have hEq := (unShift1?_eq_some_iff _ W).1 h2
                  rcases ren_liftRen_eq_shift1 hρ hEq with ⟨U₀, hA, _⟩
                  have hsome := (unShift1?_eq_some_iff A U₀).2 hA
                  rw [hun] at hsome
                  cases hsome
              rw [hun2]
              simp only [ren]
              have h1 := ih (liftRen_injective hρ) (.app A (.var 0))
              simpa [ren, liftRen] using h1

/-- Key `β_v`/`η_v` overlap identity for `cdFuel`: substituting `cdFuel (k + 1) V` into
`cdFuel (k + 1) ((shift1 U) 0)` equals `cdFuel (k + 1) (U V)`. -/
theorem subst0_cdFuel_etaV_body (k : Nat) {U V : SrcTerm}
    (hU : IsVal U) (hV : IsVal V) (hk : termSize U + termSize V + 1 ≤ k) :
    subst0 (cdFuel (k + 1) (.app (shift1 U) (.var 0))) (cdFuel (k + 1) V) =
      cdFuel (k + 1) (.app U V) := by
  have hkpos : 1 ≤ k := by have := termSize_pos U; omega
  have hVeq : cdFuel (k + 1) V = cdFuel k V := cdFuel_succ k V (by omega)
  cases k with
  | zero => omega
  | succ k' =>
    cases hU with
    | var m =>
      simp only [shift1, ren, cdFuel, hVeq]
      simp [subst0, subst, consSubst]
    | lam U₀ =>
      have hbV : isValB V = true := (isValB_eq_true_iff V).2 hV
      have hb0 : isValB (.var 0) = true := rfl
      simp only [shift1, ren, cdFuel, hb0, hbV, ↓reduceIte, hVeq]
      rw [cdFuel_ren (k' + 1) (liftRen_injective succ_injective) U₀, subst0_ren_lift_var0]

/-- **Takahashi's Triangle Property (Fuel-Bounded):**
For every `k ≥ termSize M` and parallel step `ParV M N`, `ParV N (cdFuel k M)`. -/
theorem parV_triangle_fuel (k : Nat) :
    ∀ (M : SrcTerm), termSize M ≤ k → ∀ (N : SrcTerm), ParV M N → ParV N (cdFuel k M) := by
  induction k with
  | zero =>
    intro M h
    have := termSize_pos M
    omega
  | succ k ih =>
    intro M hk N hMN
    cases M with
    | var n =>
      cases hMN
      exact .var n
    | app M₁ M₂ =>
      cases M₁ with
      | var m =>
        simp only [cdFuel]
        cases hMN with
        | app h1 h2 =>
          cases h1
          have hcdm : cdFuel k (.var m) = .var m := by
            cases k with
            | zero => simp [termSize] at hk
            | succ _ => rfl
          rw [hcdm]
          exact .app (.var m) (ih M₂ (by simp [termSize] at hk; omega) _ h2)
      | app A B =>
        simp only [cdFuel]
        cases hMN with
        | app h1 h2 =>
          exact .app
            (ih (.app A B) (by simp [termSize] at hk ⊢; omega) _ h1)
            (ih M₂ (by simp [termSize] at hk; omega) _ h2)
      | lam M₀ =>
        by_cases hV : IsVal M₂
        · have hb : isValB M₂ = true := (isValB_eq_true_iff M₂).2 hV
          simp only [cdFuel, hb, ↓reduceIte]
          cases hMN with
          | betaV hM₀ hM₂ _ =>
            exact parV_subst0
              (ih M₀ (by simp [termSize] at hk; omega) _ hM₀)
              (ih M₂ (by simp [termSize] at hk; omega) _ hM₂)
              (parV_preserves_isVal hM₂ hV)
          | app hL hR =>
            cases hL with
            | lam hM₀ =>
              exact .betaV
                (ih M₀ (by simp [termSize] at hk; omega) _ hM₀)
                (ih M₂ (by simp [termSize] at hk; omega) _ hR)
                (parV_preserves_isVal hR hV)
            | @etaV U U' hU hValU =>
              have hSz : termSize (.app U M₂) + 3 ≤ k + 1 := by
                simp only [termSize, termSize_shift1] at hk ⊢
                omega
              cases k with
              | zero => omega
              | succ k' =>
                rw [subst0_cdFuel_etaV_body k' hValU hV (by simp [termSize] at hSz; omega)]
                exact ih (.app U M₂) (by simp [termSize] at hSz ⊢; omega) _ (.app hU hR)
        · have hb : isValB M₂ = false := by
            cases hbm : isValB M₂ with
            | false => rfl
            | true => exact absurd ((isValB_eq_true_iff M₂).1 hbm) hV
          simp only [cdFuel, hb, Bool.false_eq_true, ↓reduceIte]
          cases hMN with
          | betaV _ _ hVal => exact absurd hVal hV
          | app h1 h2 =>
            exact .app
              (ih (.lam M₀) (by simp [termSize] at hk ⊢; omega) _ h1)
              (ih M₂ (by simp [termSize] at hk ⊢; omega) _ h2)
    | lam M₀ =>
      cases M₀ with
      | var m =>
        simp only [cdFuel]
        cases hMN with
        | lam h1 => exact .lam (ih (.var m) (by simp [termSize] at hk ⊢; omega) _ h1)
      | lam M₁ =>
        simp only [cdFuel]
        cases hMN with
        | lam h1 => exact .lam (ih (.lam M₁) (by simp [termSize] at hk ⊢; omega) _ h1)
      | app A B =>
        cases B with
        | lam B₀ =>
          simp only [cdFuel]
          cases hMN with
          | lam h1 =>
            exact .lam (ih (.app A (.lam B₀)) (by simp [termSize] at hk ⊢; omega) _ h1)
        | app B₁ B₂ =>
          simp only [cdFuel]
          cases hMN with
          | lam h1 =>
            exact .lam (ih (.app A (.app B₁ B₂)) (by simp [termSize] at hk ⊢; omega) _ h1)
        | var b =>
          cases b with
          | succ b' =>
            simp only [cdFuel]
            cases hMN with
            | lam h1 =>
              exact .lam (ih (.app A (.var (b' + 1))) (by simp [termSize] at hk ⊢; omega) _ h1)
          | zero =>
            simp only [cdFuel]
            cases hun : unShift1? A with
            | none =>
              simp only []
              generalize hEqT : SrcTerm.lam (.app A (.var 0)) = T at hMN
              cases hMN with
              | var _ => cases hEqT
              | app _ _ => cases hEqT
              | betaV _ _ _ => cases hEqT
              | lam h1 =>
                injection hEqT with hEqB
                subst hEqB
                exact .lam (ih (.app A (.var 0)) (by simp [termSize] at hk ⊢; omega) _ h1)
              | @etaV U _ _ _ =>
                injection hEqT with hEqB
                injection hEqB with hEqA _
                have hsome := (unShift1?_eq_some_iff (shift1 U) U).2 rfl
                rw [← hEqA, hun] at hsome
                cases hsome
            | some U =>
              have hA : A = shift1 U := (unShift1?_eq_some_iff A U).1 hun
              subst hA
              by_cases hValU : IsVal U
              · have hb : isValB U = true := (isValB_eq_true_iff U).2 hValU
                simp only [hb, ↓reduceIte]
                generalize hEqT : SrcTerm.lam (.app (shift1 U) (.var 0)) = T at hMN
                cases hMN with
                | var _ => cases hEqT
                | app _ _ => cases hEqT
                | betaV _ _ _ => cases hEqT
                | @etaV U₀ _ hU₀ _ =>
                  injection hEqT with hEqB
                  injection hEqB with hEqA _
                  have hEqU : U₀ = U := ren_injective succ_injective hEqA.symm
                  subst hEqU
                  exact ih U₀ (by simp [termSize, termSize_shift1] at hk ⊢; omega) _ hU₀
                | lam hBody =>
                  injection hEqT with hEqB
                  cases hBody with
                  | var _ => cases hEqB
                  | lam _ => cases hEqB
                  | etaV _ _ => cases hEqB
                  | app h1 h2 =>
                    injection hEqB with hEq1 hEq2
                    subst hEq1; subst hEq2
                    cases h2
                    rcases parV_ren_inv succ_injective h1 with ⟨U', rfl, hUU'⟩
                    have hIH := ih U (by simp [termSize, termSize_shift1] at hk ⊢; omega) U' hUU'
                    exact .etaV hIH (parV_preserves_isVal hUU' hValU)
                  | @betaV B₀ B₀' _ _ hB₀ h0 _ =>
                    injection hEqB with hEq1 hEq2
                    subst hEq2
                    cases h0
                    cases U with
                    | var _ => simp [shift1, ren] at hEq1
                    | app _ _ => cases hValU
                    | lam U₀ =>
                      simp only [shift1, ren, SrcTerm.lam.injEq] at hEq1
                      subst hEq1
                      rcases parV_ren_inv (liftRen_injective succ_injective) hB₀ with
                        ⟨U₀', rfl, hU₀⟩
                      rw [subst0_ren_lift_var0]
                      exact ih (.lam U₀) (by simp [termSize, termSize_shift1] at hk ⊢; omega)
                        (.lam U₀') (.lam hU₀)
              · have hb : isValB U = false := by
                  cases hbm : isValB U with
                  | false => rfl
                  | true => exact absurd ((isValB_eq_true_iff U).1 hbm) hValU
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                generalize hEqT : SrcTerm.lam (.app (shift1 U) (.var 0)) = T at hMN
                cases hMN with
                | var _ => cases hEqT
                | app _ _ => cases hEqT
                | betaV _ _ _ => cases hEqT
                | lam h1 =>
                  injection hEqT with hEqB
                  subst hEqB
                  exact .lam (ih (.app (shift1 U) (.var 0))
                    (by simp [termSize] at hk ⊢; omega) _ h1)
                | @etaV U₀ _ _ hValU₀ =>
                  injection hEqT with hEqB
                  injection hEqB with hEqA _
                  have hEqU : U₀ = U := ren_injective succ_injective hEqA.symm
                  subst hEqU
                  exact absurd hValU₀ hValU

/-- Takahashi's complete development function `cd : SrcTerm → SrcTerm` for `ParV`. -/
def cd (M : SrcTerm) : SrcTerm :=
  cdFuel (termSize M) M

/-- **Takahashi's Triangle Property for Plotkin's `λ_v` (`β_v + η_v`):**
For every parallel step `ParV M N`, `N` reduces in one parallel step to `cd M`. -/
theorem parV_triangle (M N : SrcTerm) (h : ParV M N) : ParV N (cd M) :=
  parV_triangle_fuel (termSize M) M (Nat.le_refl _) N h

/-- Diamond property of `ParV`. -/
theorem parV_diamond {M N₁ N₂ : SrcTerm} (h₁ : ParV M N₁) (h₂ : ParV M N₂) :
    ∃ P : SrcTerm, ParV N₁ P ∧ ParV N₂ P :=
  ⟨cd M, parV_triangle M N₁ h₁, parV_triangle M N₂ h₂⟩

/-- Reflexive-transitive closure of parallel `β_v + η_v` reduction. -/
inductive ParVStar : SrcTerm → SrcTerm → Prop
  | refl (M : SrcTerm) : ParVStar M M
  | step {M N P : SrcTerm} : ParV M N → ParVStar N P → ParVStar M P

/-- Transitivity of `ParVStar`. -/
theorem parVStar_trans {M N P : SrcTerm} (h₁ : ParVStar M N) (h₂ : ParVStar N P) :
    ParVStar M P := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Lift a single `ParV` step into `ParVStar`. -/
theorem parV_to_star {M N : SrcTerm} (h : ParV M N) : ParVStar M N :=
  .step h (.refl N)

/-- Strip lemma for `ParV` and `ParVStar`. -/
theorem parV_strip {M N₁ N₂ : SrcTerm} (h₁ : ParV M N₁) (h₂ : ParVStar M N₂) :
    ∃ P : SrcTerm, ParVStar N₁ P ∧ ParV N₂ P := by
  induction h₂ generalizing N₁ with
  | refl _ => exact ⟨N₁, .refl N₁, h₁⟩
  | step hs _ ih =>
    rcases parV_diamond h₁ hs with ⟨Q, hN₁Q, hMQ⟩
    rcases ih hMQ with ⟨P, hQP, hN₂P⟩
    exact ⟨P, .step hN₁Q hQP, hN₂P⟩

/-- **Church–Rosser / Confluence of `ParVStar`:**
If `M ↠* N₁` and `M ↠* N₂`, then `N₁` and `N₂` have a common reduct `P`. -/
theorem parVStar_confluence {M N₁ N₂ : SrcTerm}
    (h₁ : ParVStar M N₁) (h₂ : ParVStar M N₂) :
    ∃ P : SrcTerm, ParVStar N₁ P ∧ ParVStar N₂ P := by
  induction h₁ generalizing N₂ with
  | refl _ => exact ⟨N₂, h₂, .refl N₂⟩
  | step hs _ ih =>
    rcases parV_strip hs h₂ with ⟨Q, hQ1, hQ2⟩
    rcases ih hQ1 with ⟨P, hP1, hP2⟩
    exact ⟨P, hP1, parVStar_trans (parV_to_star hQ2) hP2⟩

/-- Congruence of `ParVStar` under `lam`. -/
theorem parVStar_lam {M M' : SrcTerm} (h : ParVStar M M') :
    ParVStar (.lam M) (.lam M') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.lam hs) ih

/-- Congruence of `ParVStar` under `app`. -/
theorem parVStar_app {M M' N N' : SrcTerm} (hM : ParVStar M M') (hN : ParVStar N N') :
    ParVStar (.app M N) (.app M' N') := by
  have h1 : ParVStar (.app M N) (.app M' N) := by
    clear hN
    induction hM with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (ParV.app hs (parV_refl N)) ih
  have h2 : ParVStar (.app M' N) (.app M' N') := by
    clear h1 hM
    induction hN with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (ParV.app (parV_refl M') hs) ih
  exact parVStar_trans h1 h2

/-- Every `ParVStar` sequence is valid in `LambdaVEq`. -/
theorem parVStar_imp_lambdaVEq {M N : SrcTerm} (h : ParVStar M N) : LambdaVEq M N := by
  induction h with
  | refl M => exact .refl M
  | step hs _ ih => exact .trans (parV_imp_lambdaVEq hs) ih

/-- **Plotkin (1975) Church–Rosser Theorem for `λ_v` (`β_v + η_v`):**
Two source terms are provably equal in Plotkin's `λ_v`-calculus if and only if they have a
common `ParVStar` reduct. -/
theorem lambdaVEq_iff_joinable (M N : SrcTerm) :
    LambdaVEq M N ↔ ∃ P : SrcTerm, ParVStar M P ∧ ParVStar N P := by
  constructor
  · intro h
    induction h with
    | refl M => exact ⟨M, .refl M, .refl M⟩
    | symm _ ih =>
      rcases ih with ⟨P, h1, h2⟩
      exact ⟨P, h2, h1⟩
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨P₁, hMP₁, hNP₁⟩
      rcases ih₂ with ⟨P₂, hNP₂, hQP₂⟩
      rcases parVStar_confluence hNP₁ hNP₂ with ⟨R, hP₁R, hP₂R⟩
      exact ⟨R, parVStar_trans hMP₁ hP₁R, parVStar_trans hQP₂ hP₂R⟩
    | lam_cong _ ih =>
      rcases ih with ⟨P, h1, h2⟩
      exact ⟨.lam P, parVStar_lam h1, parVStar_lam h2⟩
    | app_cong _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨P₁, hM₁, hM₂⟩
      rcases ih₂ with ⟨P₂, hN₁, hN₂⟩
      exact ⟨.app P₁ P₂, parVStar_app hM₁ hN₁, parVStar_app hM₂ hN₂⟩
    | betaV M V hV =>
      exact ⟨subst0 M V, parV_to_star (.betaV (parV_refl M) (parV_refl V) hV), .refl _⟩
    | etaV V hV =>
      exact ⟨V, parV_to_star (.etaV (parV_refl V) hV), .refl _⟩
  · rintro ⟨P, hM, hN⟩
    exact .trans (parVStar_imp_lambdaVEq hM) (.symm (parVStar_imp_lambdaVEq hN))

/-- A term is `ParV`-normal if every `ParV` step from it is reflexive. -/
def IsParVNormal (M : SrcTerm) : Prop :=
  ∀ N : SrcTerm, ParV M N → N = M

/-- A `ParV`-normal term reduces only to itself under `ParVStar`. -/
theorem parVStar_of_normal {M P : SrcTerm} (hNorm : IsParVNormal M) (h : ParVStar M P) :
    P = M := by
  induction h with
  | refl _ => rfl
  | step hs _ ih =>
    have hEq := hNorm _ hs
    subst hEq
    exact ih hNorm

/-- Distinct `ParV`-normal terms are provably unequal in Plotkin's `λ_v`-calculus. -/
theorem not_lambdaVEq_of_distinct_normals {M₁ M₂ : SrcTerm}
    (h₁ : IsParVNormal M₁) (h₂ : IsParVNormal M₂) (hne : M₁ ≠ M₂) :
    ¬ LambdaVEq M₁ M₂ := by
  intro hEq
  rcases (lambdaVEq_iff_joinable M₁ M₂).1 hEq with ⟨P, hM₁P, hM₂P⟩
  have e1 := parVStar_of_normal h₁ hM₁P
  have e2 := parVStar_of_normal h₂ hM₂P
  exact hne (e1.symm.trans e2)

/-! ## Section 3: Flagship Theorem 3 — Strict Failure of Plotkin's `λ_v` Completeness -/

/-- Canonical Sabry–Felleisen `β_lift` (left) witness LHS: `((λx. x x) (y z)) w`. -/
def witnessLiftL₁ : SrcTerm :=
  .app (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 1))) (.var 2)

/-- Canonical Sabry–Felleisen `β_lift` (left) witness RHS: `(λx. (x x) w) (y z)`. -/
def witnessLiftL₂ : SrcTerm :=
  .app (.lam (.app (.app (.var 0) (.var 0)) (.var 3))) (.app (.var 0) (.var 1))

/-- Canonical `β_lift` (right) witness LHS: `w ((λx. x x) (y z))`. -/
def witnessLiftR₁ : SrcTerm :=
  .app (.var 2) (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 1)))

/-- Canonical `β_lift` (right) witness RHS: `(λx. w (x x)) (y z)`. -/
def witnessLiftR₂ : SrcTerm :=
  .app (.lam (.app (.var 3) (.app (.var 0) (.var 0)))) (.app (.var 0) (.var 1))

/-- Canonical `β_flat` witness LHS: `(λu. u u) ((λx. x x) (y z))`. -/
def witnessFlat₁ : SrcTerm :=
  .app (.lam (.app (.var 0) (.var 0)))
    (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 1)))

/-- Canonical `β_flat` witness RHS: `(λx. (λu. u u) (x x)) (y z)`. -/
def witnessFlat₂ : SrcTerm :=
  .app (.lam (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 0))))
    (.app (.var 0) (.var 1))

/-- Canonical `β_id` witness LHS: `(λx. x) (y z)`. -/
def witnessId₁ : SrcTerm :=
  .app (.lam (.var 0)) (.app (.var 0) (.var 1))

/-- Canonical `β_id` witness RHS: `y z`. -/
def witnessId₂ : SrcTerm :=
  .app (.var 0) (.var 1)

/-- Helper: `.app (.var a) (.var b)` is `ParV`-normal. -/
theorem isParVNormal_app_var_var (a b : Nat) : IsParVNormal (.app (.var a) (.var b)) := by
  intro N h
  cases h with
  | app h1 h2 => cases h1; cases h2; rfl

/-- Helper: a `λ`-abstraction whose body is `ParV`-normal and not of the form
`shift1 U 0` is `ParV`-normal. -/
theorem isParVNormal_lam_of_no_eta {B : SrcTerm} (hB : IsParVNormal B)
    (hNoEta : ∀ U : SrcTerm, B ≠ .app (shift1 U) (.var 0)) :
    IsParVNormal (.lam B) := by
  intro N h
  generalize hEq : SrcTerm.lam B = T at h
  cases h with
  | var _ => cases hEq
  | app _ _ => cases hEq
  | betaV _ _ _ => cases hEq
  | lam hbody =>
    injection hEq with hEqB
    subst hEqB
    exact congrArg SrcTerm.lam (hB _ hbody)
  | @etaV U _ _ _ =>
    injection hEq with hEqB
    exact absurd hEqB (hNoEta U)

/-- Helper: `.lam (.app (.var 0) (.var 0))` is `ParV`-normal (since `.var 0 ≠ shift1 U`). -/
theorem isParVNormal_lam_self_app : IsParVNormal (.lam (.app (.var 0) (.var 0))) :=
  isParVNormal_lam_of_no_eta (isParVNormal_app_var_var 0 0) (fun U h => by
    injection h with h1 _
    cases U <;> simp [shift1, ren] at h1)

/-- `witnessLiftL₁` is `ParV`-normal. -/
theorem isParVNormal_witnessLiftL₁ : IsParVNormal witnessLiftL₁ := by
  intro N h
  cases h with
  | app h1 h2 =>
    cases h2
    cases h1 with
    | betaV _ _ hVal => cases hVal
    | app h11 h12 =>
      rw [isParVNormal_lam_self_app _ h11, isParVNormal_app_var_var 0 1 _ h12]
      rfl

/-- `witnessLiftL₂` is `ParV`-normal. -/
theorem isParVNormal_witnessLiftL₂ : IsParVNormal witnessLiftL₂ := by
  have hBody : IsParVNormal (.app (.app (.var 0) (.var 0)) (.var 3)) := by
    intro N h
    cases h with
    | app ha hb =>
      cases hb
      rw [isParVNormal_app_var_var 0 0 _ ha]
  have hLam : IsParVNormal (.lam (.app (.app (.var 0) (.var 0)) (.var 3))) :=
    isParVNormal_lam_of_no_eta hBody (fun _ h => by injection h with _ h2; cases h2)
  intro N h
  cases h with
  | betaV _ _ hVal => cases hVal
  | app h1 h2 =>
    rw [hLam _ h1, isParVNormal_app_var_var 0 1 _ h2]
    rfl

/-- `witnessLiftR₁` is `ParV`-normal. -/
theorem isParVNormal_witnessLiftR₁ : IsParVNormal witnessLiftR₁ := by
  intro N h
  cases h with
  | app h1 h2 =>
    cases h1
    cases h2 with
    | betaV _ _ hVal => cases hVal
    | app h21 h22 =>
      rw [isParVNormal_lam_self_app _ h21, isParVNormal_app_var_var 0 1 _ h22]
      rfl

/-- `witnessLiftR₂` is `ParV`-normal. -/
theorem isParVNormal_witnessLiftR₂ : IsParVNormal witnessLiftR₂ := by
  have hBody : IsParVNormal (.app (.var 3) (.app (.var 0) (.var 0))) := by
    intro N h
    cases h with
    | app ha hb =>
      cases ha
      rw [isParVNormal_app_var_var 0 0 _ hb]
  have hLam : IsParVNormal (.lam (.app (.var 3) (.app (.var 0) (.var 0)))) :=
    isParVNormal_lam_of_no_eta hBody (fun _ h => by injection h with _ h2; cases h2)
  intro N h
  cases h with
  | betaV _ _ hVal => cases hVal
  | app h1 h2 =>
    rw [hLam _ h1, isParVNormal_app_var_var 0 1 _ h2]
    rfl

/-- `witnessFlat₁` is `ParV`-normal. -/
theorem isParVNormal_witnessFlat₁ : IsParVNormal witnessFlat₁ := by
  intro N h
  cases h with
  | betaV _ _ hVal => cases hVal
  | app h1 h2 =>
    rw [isParVNormal_lam_self_app _ h1]
    cases h2 with
    | betaV _ _ hVal => cases hVal
    | app h21 h22 =>
      rw [isParVNormal_lam_self_app _ h21, isParVNormal_app_var_var 0 1 _ h22]
      rfl

/-- `witnessFlat₂` is `ParV`-normal. -/
theorem isParVNormal_witnessFlat₂ : IsParVNormal witnessFlat₂ := by
  have hBody : IsParVNormal (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 0))) := by
    intro N h
    cases h with
    | betaV _ _ hVal => cases hVal
    | app ha hb =>
      rw [isParVNormal_lam_self_app _ ha, isParVNormal_app_var_var 0 0 _ hb]
  have hLam : IsParVNormal
      (.lam (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 0) (.var 0)))) :=
    isParVNormal_lam_of_no_eta hBody (fun _ h => by injection h with _ h2; cases h2)
  intro N h
  cases h with
  | betaV _ _ hVal => cases hVal
  | app h1 h2 =>
    rw [hLam _ h1, isParVNormal_app_var_var 0 1 _ h2]
    rfl

/-- `witnessId₁` is `ParV`-normal. -/
theorem isParVNormal_witnessId₁ : IsParVNormal witnessId₁ := by
  have hLam : IsParVNormal (.lam (.var 0)) :=
    isParVNormal_lam_of_no_eta (fun _ h => by cases h; rfl) (fun _ h => by cases h)
  intro N h
  cases h with
  | betaV _ _ hVal => cases hVal
  | app h1 h2 =>
    rw [hLam _ h1, isParVNormal_app_var_var 0 1 _ h2]
    rfl

/-- `witnessId₂` is `ParV`-normal. -/
theorem isParVNormal_witnessId₂ : IsParVNormal witnessId₂ :=
  isParVNormal_app_var_var 0 1

/-- **Sharpness Theorem (`β_lift` Left Witness):**
`witnessLiftL₁ = ((λx. x x) (y z)) w` and `witnessLiftL₂ = (λx. (x x) w) (y z)` are
equivalent in `λ_c` and have `β_η`-equal CPS translations, yet are provably NOT equal in
Plotkin's `λ_v`-calculus. -/
theorem sf93_sharpness_betaLiftL :
    LambdaCEq witnessLiftL₁ witnessLiftL₂ ∧
    CPSEq (cpsTerm witnessLiftL₁) (cpsTerm witnessLiftL₂) ∧
    ¬ LambdaVEq witnessLiftL₁ witnessLiftL₂ := by
  have hC : LambdaCEq witnessLiftL₁ witnessLiftL₂ :=
    .betaLiftL (.app (.var 0) (.var 0)) (.app (.var 0) (.var 1)) (.var 2)
  refine ⟨hC, sf93_cps_sound hC, ?_⟩
  exact not_lambdaVEq_of_distinct_normals isParVNormal_witnessLiftL₁ isParVNormal_witnessLiftL₂
    (by decide)

/-- **Sharpness Theorem (`β_lift` Right Witness):**
`w ((λx. x x) (y z))` and `(λx. w (x x)) (y z)` are equal in `λ_c` and under CPS, yet
unequal in Plotkin's `λ_v`. -/
theorem sf93_sharpness_betaLiftR :
    LambdaCEq witnessLiftR₁ witnessLiftR₂ ∧
    CPSEq (cpsTerm witnessLiftR₁) (cpsTerm witnessLiftR₂) ∧
    ¬ LambdaVEq witnessLiftR₁ witnessLiftR₂ := by
  have hC : LambdaCEq witnessLiftR₁ witnessLiftR₂ :=
    .betaLiftR (.var 2) (.app (.var 0) (.var 0)) (.app (.var 0) (.var 1)) (.var 2)
  refine ⟨hC, sf93_cps_sound hC, ?_⟩
  exact not_lambdaVEq_of_distinct_normals isParVNormal_witnessLiftR₁ isParVNormal_witnessLiftR₂
    (by decide)

/-- **Sharpness Theorem (`β_flat` Witness):**
`(λu. u u) ((λx. x x) (y z))` and `(λx. (λu. u u) (x x)) (y z)` are equal in `λ_c` and
under CPS, yet unequal in Plotkin's `λ_v`. -/
theorem sf93_sharpness_betaFlat :
    LambdaCEq witnessFlat₁ witnessFlat₂ ∧
    CPSEq (cpsTerm witnessFlat₁) (cpsTerm witnessFlat₂) ∧
    ¬ LambdaVEq witnessFlat₁ witnessFlat₂ := by
  have hC : LambdaCEq witnessFlat₁ witnessFlat₂ :=
    .betaFlat (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0)) (.app (.var 0) (.var 1))
  refine ⟨hC, sf93_cps_sound hC, ?_⟩
  exact not_lambdaVEq_of_distinct_normals isParVNormal_witnessFlat₁ isParVNormal_witnessFlat₂
    (by decide)

/-- **Sharpness Theorem (`β_id` Witness):**
`(λx. x) (y z)` and `y z` are equal in `λ_c` and under CPS, yet unequal in Plotkin's `λ_v`. -/
theorem sf93_sharpness_betaId :
    LambdaCEq witnessId₁ witnessId₂ ∧
    CPSEq (cpsTerm witnessId₁) (cpsTerm witnessId₂) ∧
    ¬ LambdaVEq witnessId₁ witnessId₂ := by
  have hC : LambdaCEq witnessId₁ witnessId₂ := .betaId (.app (.var 0) (.var 1))
  refine ⟨hC, sf93_cps_sound hC, ?_⟩
  exact not_lambdaVEq_of_distinct_normals isParVNormal_witnessId₁ isParVNormal_witnessId₂
    (by decide)

/-- **Flagship Theorem 3 (`sf93_plotkin_lambdaV_strictly_incomplete`):**
Plotkin's `λ_v` is strictly weaker than `λ_c` and strictly incomplete for CPS equational
reasoning: `LambdaVEq M N → LambdaCEq M N`, yet there exist `M₁, M₂` with
`CPSEq (cpsTerm M₁) (cpsTerm M₂)` and `LambdaCEq M₁ M₂` such that `¬ LambdaVEq M₁ M₂`. -/
theorem sf93_plotkin_lambdaV_strictly_incomplete :
    (∀ {M N : SrcTerm}, LambdaVEq M N → LambdaCEq M N) ∧
    (∃ M₁ M₂ : SrcTerm,
      CPSEq (cpsTerm M₁) (cpsTerm M₂) ∧ LambdaCEq M₁ M₂ ∧ ¬ LambdaVEq M₁ M₂) :=
  ⟨fun h => lambdaVEq_imp_lambdaCEq h,
   ⟨witnessLiftL₁, witnessLiftL₂,
    sf93_sharpness_betaLiftL.2.1, sf93_sharpness_betaLiftL.1, sf93_sharpness_betaLiftL.2.2⟩⟩

/-! ## Section 4: Kernel-Verified Concrete Computational Witnesses (`rfl` / `decide`) -/

/-- Concrete Witness 1 (Identity): `cpsTerm (λx. x)` has zero administrative redexes and
round-trips identically under `unCPS`. -/
theorem witness_identity_roundtrip :
    cpsTerm (.lam (.var 0)) = .ret .halt (.lam (.ret .halt (.var 0))) ∧
    unCPS (cpsTerm (.lam (.var 0))) = .lam (.var 0) :=
  ⟨rfl, rfl⟩

/-- Concrete Witness 2 (Value Application): `cpsTerm (x y)` emits a single direct CPS jump
and round-trips identically under `unCPS`. -/
theorem witness_val_app_roundtrip :
    cpsTerm (.app (.var 0) (.var 1)) = .app (.var 0) (.var 1) .halt ∧
    unCPS (cpsTerm (.app (.var 0) (.var 1))) = .app (.var 0) (.var 1) :=
  ⟨rfl, rfl⟩

/-- Concrete Witness 3 (ANF Normalization via `unCPS ∘ cpsTerm`):
Translating `(y z) w` to administrative-free CPS and inverting via `unCPS` produces the
exact Flanagan–Sabry–Duba–Felleisen (1993) A-Normal Form `let t = y z in t w`. -/
theorem witness_anf_normalization :
    cpsTerm (.app (.app (.var 0) (.var 1)) (.var 2)) =
      .app (.var 0) (.var 1) (.cont (.app (.var 0) (.var 3) .halt)) ∧
    unCPS (cpsTerm (.app (.app (.var 0) (.var 1)) (.var 2))) =
      srcLet (.app (.var 0) (.var 1)) (.app (.var 0) (.var 3)) :=
  ⟨rfl, rfl⟩

/-- Concrete Witness 4 (Nested Left-to-Right ANF Normalization):
Translating `(f x) (g y)` produces the exact left-to-right ANF sequence
`let t₀ = f x in let t₁ = g y in t₀ t₁`. -/
theorem witness_nested_anf_normalization :
    unCPS (cpsTerm (.app (.app (.var 0) (.var 1)) (.app (.var 2) (.var 3)))) =
      srcLet (.app (.var 0) (.var 1))
        (srcLet (.app (.var 3) (.var 4)) (.app (.var 1) (.var 0))) :=
  rfl

/-- Concrete Witness 5 (`decide`-verified syntactic distinctness of all four `λ_v`
incompleteness witness pairs). -/
theorem witness_sharpness_pairs_distinct :
    witnessLiftL₁ ≠ witnessLiftL₂ ∧
    witnessLiftR₁ ≠ witnessLiftR₂ ∧
    witnessFlat₁ ≠ witnessFlat₂ ∧
    witnessId₁ ≠ witnessId₂ := by
  decide

end PNP.SF93EquationalCorrespondenceTheorem
