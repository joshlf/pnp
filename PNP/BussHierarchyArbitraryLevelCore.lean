/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.RelativizedBoundedArithmeticCore
import PNP.RelativizedS22AndT22Calculi
import PNP.BoundedArithHierarchyCore

/-!
# Arbitrary-Level Relativized Buss Bounded Arithmetic Calculi (`S^i_2(α)`, `T^i_2(α)`) & Hierarchy Inclusions

This module establishes the arbitrary-level single-sorted relativized Buss bounded arithmetic
hierarchy `S^i_2(α)` (`Σ^b_i(α)-PIND`) and `T^i_2(α)` (`Σ^b_i(α)-IND`) over `RelBussForm` for
every level `i : Nat`, together with standard-model soundness and the fundamental syntactic
inclusions across all levels:

1. **Relativized Syntactic Formula Hierarchy (`IsRelSigmaKb`, `IsRelPiKb`, `IsRelLowerKb`):**
   - Defines inductive quantifier-alternation classes `Σ^b_i(α)`, `Π^b_i(α)`, and lower class
     `IsRelLowerKb i` over `RelBussForm ctx` for all `i : Nat`.
   - Proves rank monotonicity (`i ≤ j`), negation duality (`relDualNegK`), variable renaming and
     term substitution invariance, and exact correspondence at levels `i = 0, 1, 2` with
     `IsRelSigma0b`, `IsRelSigma1b`, `IsRelPi1b`, and `IsRelSigma2b`.
2. **Arbitrary-Level Relativized Sequent Calculi (`S2iProof i`, `T2iProof i`, `Ti2ConservProof i`):**
   - Lifts pure `HierBasicAx` identities cleanly into `RelHierBasicAx` and defines `RelHierAx`
     combining `RelBasicAx`, `RelArithAx`, and `RelHierBasicAx`, proving `IsRelSigma0b` and
     standard-model soundness over every oracle `α : Oracle`.
   - Formalizes the free-cut-free Gentzen calculus `RelLKBProof mode fLvl indLvl Γ Δ` (`S2iProof i`,
     `T2iProof i`, `Ti2ConservProof i`, `S2AlphaProof`), proves unconditional soundness
     (`s2i_sound`, `t2i_sound`, `ti2Conserv_sound`, `s2Alpha_sound`), substitution and renaming
     closure, and syntactic inclusions `S^i_2(α) ⊆ T^i_2(α)` (`s2i_le_t2i`) and
     `T^i_2(α) ⊆ S^{i+1}_2(α)` (`t2i_le_s2i_succ`, `s2Alpha_eq_union_ti2`).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussHierarchyArbitraryLevel

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedS22AndT22Calculi

/-! ## Section 1: Relativized Syntactic Classes `Σ^b_i(α)`, `Π^b_i(α)`, & `IsRelLowerKb i` -/

/-- Structural single-level step for `Σ^b_{k+2}(α)` parameterized by the previous level
`(prevSig, prevPi)` predicates. -/
def relSigmaStep (prevSig prevPi : ∀ {ctx : Nat}, RelBussForm ctx → Bool) :
    {ctx : Nat} → RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => prevSig φ || prevPi φ
  | _, .conj φ ψ | _, .disj φ ψ =>
      relSigmaStep prevSig prevPi φ && relSigmaStep prevSig prevPi ψ
  | _, .impl φ ψ => (prevSig φ || prevPi φ) && relSigmaStep prevSig prevPi ψ
  | _, .exB _ φ => relSigmaStep prevSig prevPi φ
  | _, .allB _ φ => prevPi φ
  | _, .exSharp _ φ | _, .allSharp _ φ => relSigmaStep prevSig prevPi φ

/-- Structural single-level step for `Π^b_{k+2}(α)` parameterized by the previous level
`(prevSig, prevPi)` predicates. -/
def relPiStep (prevSig prevPi : ∀ {ctx : Nat}, RelBussForm ctx → Bool) :
    {ctx : Nat} → RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => prevSig φ || prevPi φ
  | _, .conj φ ψ | _, .disj φ ψ =>
      relPiStep prevSig prevPi φ && relPiStep prevSig prevPi ψ
  | _, .impl φ ψ => (prevSig φ || prevPi φ) && relPiStep prevSig prevPi ψ
  | _, .exB _ φ => prevSig φ
  | _, .allB _ φ => relPiStep prevSig prevPi φ
  | _, .exSharp _ φ | _, .allSharp _ φ => relPiStep prevSig prevPi φ

/-- Pair `(IsRelSigmaKb k, IsRelPiKb k)` defined by pure structural recursion on `k : Nat`. -/
def relSigmaPiPair : Nat →
    (∀ {ctx : Nat}, RelBussForm ctx → Bool) × (∀ {ctx : Nat}, RelBussForm ctx → Bool)
  | 0 => (fun φ => IsRelSigma0b φ, fun φ => IsRelSigma0b φ)
  | 1 => (fun φ => IsRelSigma1b φ, fun φ => IsRelPi1b φ)
  | k + 2 =>
      let prev := relSigmaPiPair (k + 1)
      (relSigmaStep prev.1 prev.2, relPiStep prev.1 prev.2)

/-- Inductive syntactic class `Σ^b_k(α)` over `RelBussForm ctx`: coincides with `IsRelSigma0b`
at `k = 0`, `IsRelSigma1b` at `k = 1`, and closes `Σ^b_{k-1}(α) ∪ Π^b_{k-1}(α)` under `∧, ∨`,
sharply bounded quantifiers, bounded existential `exB`, and bounded universal `allB` on
`Π^b_{k-1}(α)` for `k ≥ 2`. -/
def IsRelSigmaKb (k : Nat) {ctx : Nat} (φ : RelBussForm ctx) : Bool :=
  (relSigmaPiPair k).1 φ

/-- Inductive syntactic class `Π^b_k(α)` over `RelBussForm ctx`: dual of `IsRelSigmaKb k`. -/
def IsRelPiKb (k : Nat) {ctx : Nat} (φ : RelBussForm ctx) : Bool :=
  (relSigmaPiPair k).2 φ

/-- Lower formula class permitted on negated/implication positions inside `Σ^b_k(α)` and
`Π^b_k(α)`: `Σ^b_0(α)` at `k = 0, 1`, and `Σ^b_{k-1}(α) ∪ Π^b_{k-1}(α)` for `k ≥ 2`. -/
def IsRelLowerKb : Nat → {ctx : Nat} → RelBussForm ctx → Bool
  | 0, _, φ => IsRelSigma0b φ
  | 1, _, φ => IsRelSigma0b φ
  | k + 2, _, φ => IsRelSigmaKb (k + 1) φ || IsRelPiKb (k + 1) φ

/-- `IsRelSigmaKb 0` coincides definitionally with `IsRelSigma0b`. -/
@[simp] theorem isRelSigmaKb_zero {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelSigmaKb 0 φ = IsRelSigma0b φ := rfl

/-- `IsRelPiKb 0` coincides definitionally with `IsRelSigma0b`. -/
@[simp] theorem isRelPiKb_zero {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelPiKb 0 φ = IsRelSigma0b φ := rfl

/-- `IsRelSigmaKb 1` coincides definitionally with `IsRelSigma1b`. -/
@[simp] theorem isRelSigmaKb_one {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelSigmaKb 1 φ = IsRelSigma1b φ := rfl

/-- `IsRelPiKb 1` coincides definitionally with `IsRelPi1b`. -/
@[simp] theorem isRelPiKb_one {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelPiKb 1 φ = IsRelPi1b φ := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `neg`. -/
@[simp] theorem isRelSigmaKb_neg_succ2 {k ctx : Nat} (φ : RelBussForm ctx) :
    IsRelSigmaKb (k + 2) (.neg φ) = IsRelLowerKb (k + 2) φ := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `conj`. -/
@[simp] theorem isRelSigmaKb_conj_succ2 {k ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelSigmaKb (k + 2) (.conj φ ψ) = (IsRelSigmaKb (k + 2) φ && IsRelSigmaKb (k + 2) ψ) := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `disj`. -/
@[simp] theorem isRelSigmaKb_disj_succ2 {k ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelSigmaKb (k + 2) (.disj φ ψ) = (IsRelSigmaKb (k + 2) φ && IsRelSigmaKb (k + 2) ψ) := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `impl`. -/
@[simp] theorem isRelSigmaKb_impl_succ2 {k ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelSigmaKb (k + 2) (.impl φ ψ) = (IsRelLowerKb (k + 2) φ && IsRelSigmaKb (k + 2) ψ) := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `exB`. -/
@[simp] theorem isRelSigmaKb_exB_succ2 {k ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb (k + 2) (.exB t φ) = IsRelSigmaKb (k + 2) φ := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `allB`. -/
@[simp] theorem isRelSigmaKb_allB_succ2 {k ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb (k + 2) (.allB t φ) = IsRelPiKb (k + 1) φ := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `exSharp`. -/
@[simp] theorem isRelSigmaKb_exSharp_succ2 {k ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb (k + 2) (.exSharp t φ) = IsRelSigmaKb (k + 2) φ := rfl

/-- Simplification of `IsRelSigmaKb (k + 2)` on `allSharp`. -/
@[simp] theorem isRelSigmaKb_allSharp_succ2 {k ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb (k + 2) (.allSharp t φ) = IsRelSigmaKb (k + 2) φ := rfl

/-- `IsRelSigmaKb k (.exSharp t φ) = IsRelSigmaKb k φ` for every `k : Nat`. -/
theorem isRelSigmaKb_exSharp_eq (k : Nat) {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb k (.exSharp t φ) = IsRelSigmaKb k φ := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelSigmaKb k (.allSharp t φ) = IsRelSigmaKb k φ` for every `k : Nat`. -/
theorem isRelSigmaKb_allSharp_eq (k : Nat) {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb k (.allSharp t φ) = IsRelSigmaKb k φ := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelSigmaKb k (.conj φ ψ) = (IsRelSigmaKb k φ && IsRelSigmaKb k ψ)` for every `k : Nat`. -/
theorem isRelSigmaKb_conj_eq (k : Nat) {ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelSigmaKb k (.conj φ ψ) = (IsRelSigmaKb k φ && IsRelSigmaKb k ψ) := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelSigmaKb k (.disj φ ψ) = (IsRelSigmaKb k φ && IsRelSigmaKb k ψ)` for every `k : Nat`. -/
theorem isRelSigmaKb_disj_eq (k : Nat) {ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelSigmaKb k (.disj φ ψ) = (IsRelSigmaKb k φ && IsRelSigmaKb k ψ) := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelSigmaKb k (.impl φ ψ) = (IsRelLowerKb k φ && IsRelSigmaKb k ψ)` for every `k : Nat`. -/
theorem isRelSigmaKb_impl_eq (k : Nat) {ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelSigmaKb k (.impl φ ψ) = (IsRelLowerKb k φ && IsRelSigmaKb k ψ) := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelSigmaKb k (.neg φ) = IsRelLowerKb k φ` for every `k : Nat`. -/
theorem isRelSigmaKb_neg_eq (k : Nat) {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelSigmaKb k (.neg φ) = IsRelLowerKb k φ := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- Simplification of `IsRelPiKb (k + 2)` on `neg`. -/
@[simp] theorem isRelPiKb_neg_succ2 {k ctx : Nat} (φ : RelBussForm ctx) :
    IsRelPiKb (k + 2) (.neg φ) = IsRelLowerKb (k + 2) φ := rfl

/-- `IsRelPiKb k (.conj φ ψ) = (IsRelPiKb k φ && IsRelPiKb k ψ)` for every `k : Nat`. -/
theorem isRelPiKb_conj_eq (k : Nat) {ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelPiKb k (.conj φ ψ) = (IsRelPiKb k φ && IsRelPiKb k ψ) := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelPiKb k (.disj φ ψ) = (IsRelPiKb k φ && IsRelPiKb k ψ)` for every `k : Nat`. -/
theorem isRelPiKb_disj_eq (k : Nat) {ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelPiKb k (.disj φ ψ) = (IsRelPiKb k φ && IsRelPiKb k ψ) := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- Simplification of `IsRelPiKb (k + 2)` on `impl`. -/
@[simp] theorem isRelPiKb_impl_succ2 {k ctx : Nat} (φ ψ : RelBussForm ctx) :
    IsRelPiKb (k + 2) (.impl φ ψ) = (IsRelLowerKb (k + 2) φ && IsRelPiKb (k + 2) ψ) := rfl

/-- `IsRelPiKb (k + 1) (.allB t φ) = IsRelPiKb (k + 1) φ` for every `k : Nat`. -/
theorem isRelPiKb_allB_succ_eq (k : Nat) {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelPiKb (k + 1) (.allB t φ) = IsRelPiKb (k + 1) φ := by
  match k with | 0 | _ + 1 => rfl

/-- `IsRelSigmaKb (k + 1) (.exB t φ) = IsRelSigmaKb (k + 1) φ` for every `k : Nat`. -/
theorem isRelSigmaKb_exB_succ_eq (k : Nat) {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelSigmaKb (k + 1) (.exB t φ) = IsRelSigmaKb (k + 1) φ := by
  match k with | 0 | _ + 1 => rfl

/-- `IsRelPiKb k (.exSharp t φ) = IsRelPiKb k φ` for every `k : Nat`. -/
theorem isRelPiKb_exSharp_eq (k : Nat) {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelPiKb k (.exSharp t φ) = IsRelPiKb k φ := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- `IsRelPiKb k (.allSharp t φ) = IsRelPiKb k φ` for every `k : Nat`. -/
theorem isRelPiKb_allSharp_eq (k : Nat) {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    IsRelPiKb k (.allSharp t φ) = IsRelPiKb k φ := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- Generic closure of `relSigmaStep` whenever every `Σ₀ᵇ` subformula lies in `prevSig || prevPi`. -/
private theorem relSigmaStep_of_s0 (prevSig prevPi : ∀ {ctx : Nat}, RelBussForm ctx → Bool)
    (h0 : ∀ {ctx : Nat} (φ : RelBussForm ctx), IsRelSigma0b φ = true → prevSig φ = true) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), IsRelSigma0b φ = true → relSigmaStep prevSig prevPi φ = true := by
  intro ctx φ
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg ψ => intro h; simp only [relSigmaStep, Bool.or_eq_true]; exact Or.inl (h0 ψ h)
  | conj ψ χ ih1 ih2 =>
      intro h; simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relSigmaStep, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | disj ψ χ ih1 ih2 =>
      intro h; simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relSigmaStep, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | impl ψ χ _ ih2 =>
      intro h; simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relSigmaStep, Bool.and_eq_true, Bool.or_eq_true]; exact ⟨Or.inl (h0 ψ h.1), ih2 h.2⟩
  | exB _ _ | allB _ _ => intro h; cases h
  | exSharp _ ψ ih => exact ih
  | allSharp _ ψ ih => exact ih

/-- Generic closure of `relPiStep` whenever every `Σ₀ᵇ` subformula lies in `prevSig || prevPi`. -/
private theorem relPiStep_of_s0 (prevSig prevPi : ∀ {ctx : Nat}, RelBussForm ctx → Bool)
    (h0 : ∀ {ctx : Nat} (φ : RelBussForm ctx), IsRelSigma0b φ = true → prevSig φ = true) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), IsRelSigma0b φ = true → relPiStep prevSig prevPi φ = true := by
  intro ctx φ
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg ψ => intro h; simp only [relPiStep, Bool.or_eq_true]; exact Or.inl (h0 ψ h)
  | conj ψ χ ih1 ih2 =>
      intro h; simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relPiStep, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | disj ψ χ ih1 ih2 =>
      intro h; simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relPiStep, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | impl ψ χ _ ih2 =>
      intro h; simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relPiStep, Bool.and_eq_true, Bool.or_eq_true]; exact ⟨Or.inl (h0 ψ h.1), ih2 h.2⟩
  | exB _ _ | allB _ _ => intro h; cases h
  | exSharp _ ψ ih => exact ih
  | allSharp _ ψ ih => exact ih

/-- Every sharply bounded formula (`IsRelSigma0b`) satisfies `IsRelLowerKb k`, `IsRelSigmaKb k`,
and `IsRelPiKb k` for all `k : Nat`. -/
theorem isRelLower_sigma_pi_of_isRelSigma0b :
    ∀ (k : Nat) {ctx : Nat} {φ : RelBussForm ctx}, IsRelSigma0b φ = true →
      IsRelLowerKb k φ = true ∧ IsRelSigmaKb k φ = true ∧ IsRelPiKb k φ = true
  | 0, _, _, h => ⟨h, h, h⟩
  | 1, _, _, h => ⟨h, isRelSigma1b_of_isRelSigma0b h, isRelPi1b_of_isRelSigma0b h⟩
  | k + 2, _, φ, h => by
      have ih := isRelLower_sigma_pi_of_isRelSigma0b (k + 1) h
      have h0 : ∀ {c : Nat} (ψ : RelBussForm c),
          IsRelSigma0b ψ = true → IsRelSigmaKb (k + 1) ψ = true :=
        fun _ hψ => (isRelLower_sigma_pi_of_isRelSigma0b (k + 1) hψ).2.1
      refine ⟨by dsimp only [IsRelLowerKb]; rw [ih.2.1]; rfl,
        relSigmaStep_of_s0 _ _ h0 φ h, relPiStep_of_s0 _ _ h0 φ h⟩

/-- `IsRelSigmaKb k` contains every `Σ₀ᵇ(α)` formula. -/
theorem isRelSigmaKb_of_isRelSigma0b (k : Nat) {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : IsRelSigmaKb k φ = true :=
  (isRelLower_sigma_pi_of_isRelSigma0b k h).2.1

/-- `IsRelPiKb k` contains every `Σ₀ᵇ(α)` formula. -/
theorem isRelPiKb_of_isRelSigma0b (k : Nat) {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : IsRelPiKb k φ = true :=
  (isRelLower_sigma_pi_of_isRelSigma0b k h).2.2

/-- `IsRelLowerKb k` contains every `Σ₀ᵇ(α)` formula. -/
theorem isRelLowerKb_of_isRelSigma0b (k : Nat) {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : IsRelLowerKb k φ = true :=
  (isRelLower_sigma_pi_of_isRelSigma0b k h).1

mutual
  /-- One-step inclusion `Σ^b_k(α) ⊆ Σ^b_{k+1}(α)`. -/
  theorem isRelSigmaKb_succ : ∀ (k : Nat) {ctx : Nat} {φ : RelBussForm ctx},
      IsRelSigmaKb k φ = true → IsRelSigmaKb (k + 1) φ = true
    | 0, _, _, h => isRelSigma1b_of_isRelSigma0b h
    | 1, _, φ, h => by
        induction φ with
        | bot | top | eq _ _ | le _ _ => rfl
        | neg ψ => exact isRelLowerKb_of_isRelSigma0b 2 h
        | conj ψ χ ih1 ih2 =>
            simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
            simp only [isRelSigmaKb_conj_succ2, Bool.and_eq_true]
            exact ⟨ih1 h.1, ih2 h.2⟩
        | disj ψ χ ih1 ih2 =>
            simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
            simp only [isRelSigmaKb_disj_succ2, Bool.and_eq_true]
            exact ⟨ih1 h.1, ih2 h.2⟩
        | impl ψ χ _ ih2 =>
            simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
            simp only [isRelSigmaKb_impl_succ2, Bool.and_eq_true]
            exact ⟨isRelLowerKb_of_isRelSigma0b 2 h.1, ih2 h.2⟩
        | exB _ ψ ih => exact ih h
        | allB _ _ => cases h
        | exSharp _ ψ ih => exact ih h
        | allSharp _ ψ ih => exact ih h
    | k + 2, _, φ, h => by
        induction φ with
        | bot | top | eq _ _ | le _ _ => rfl
        | neg ψ =>
            rw [isRelSigmaKb_neg_succ2] at h ⊢
            exact isRelLowerKb_succ (k + 2) h
        | conj ψ χ ih1 ih2 =>
            simp only [isRelSigmaKb_conj_succ2, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 h.1, ih2 h.2⟩
        | disj ψ χ ih1 ih2 =>
            simp only [isRelSigmaKb_disj_succ2, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 h.1, ih2 h.2⟩
        | impl ψ χ _ ih2 =>
            simp only [isRelSigmaKb_impl_succ2, Bool.and_eq_true] at h ⊢
            exact ⟨isRelLowerKb_succ (k + 2) h.1, ih2 h.2⟩
        | exB _ ψ ih => exact ih h
        | allB _ ψ => exact isRelPiKb_succ (k + 1) h
        | exSharp _ ψ ih => exact ih h
        | allSharp _ ψ ih => exact ih h

  /-- One-step inclusion `Π^b_k(α) ⊆ Π^b_{k+1}(α)`. -/
  theorem isRelPiKb_succ : ∀ (k : Nat) {ctx : Nat} {φ : RelBussForm ctx},
      IsRelPiKb k φ = true → IsRelPiKb (k + 1) φ = true
    | 0, _, _, h => isRelPi1b_of_isRelSigma0b h
    | 1, _, φ, h => by
        induction φ with
        | bot | top | eq _ _ | le _ _ => rfl
        | neg ψ =>
            change IsRelSigma1b ψ = true at h
            rw [isRelPiKb_neg_succ2, IsRelLowerKb, Bool.or_eq_true]
            exact Or.inl h
        | conj ψ χ ih1 ih2 =>
            simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
            simp only [isRelPiKb_conj_eq, Bool.and_eq_true]
            exact ⟨ih1 h.1, ih2 h.2⟩
        | disj ψ χ ih1 ih2 =>
            simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
            simp only [isRelPiKb_disj_eq, Bool.and_eq_true]
            exact ⟨ih1 h.1, ih2 h.2⟩
        | impl ψ χ _ ih2 =>
            simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
            simp only [isRelPiKb_impl_succ2, IsRelLowerKb, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨Or.inl h.1, ih2 h.2⟩
        | exB _ _ => cases h
        | allB _ ψ ih => exact ih h
        | exSharp _ ψ ih => exact ih h
        | allSharp _ ψ ih => exact ih h
    | k + 2, _, φ, h => by
        induction φ with
        | bot | top | eq _ _ | le _ _ => rfl
        | neg ψ =>
            rw [isRelPiKb_neg_succ2] at h ⊢
            exact isRelLowerKb_succ (k + 2) h
        | conj ψ χ ih1 ih2 =>
            simp only [isRelPiKb_conj_eq, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 h.1, ih2 h.2⟩
        | disj ψ χ ih1 ih2 =>
            simp only [isRelPiKb_disj_eq, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 h.1, ih2 h.2⟩
        | impl ψ χ _ ih2 =>
            simp only [isRelPiKb_impl_succ2, Bool.and_eq_true] at h ⊢
            exact ⟨isRelLowerKb_succ (k + 2) h.1, ih2 h.2⟩
        | exB _ ψ => exact isRelSigmaKb_succ (k + 1) h
        | allB _ ψ ih => exact ih h
        | exSharp _ ψ ih => exact ih h
        | allSharp _ ψ ih => exact ih h

  /-- One-step inclusion `IsRelLowerKb k ⊆ IsRelLowerKb (k + 1)`. -/
  theorem isRelLowerKb_succ : ∀ (k : Nat) {ctx : Nat} {φ : RelBussForm ctx},
      IsRelLowerKb k φ = true → IsRelLowerKb (k + 1) φ = true
    | 0, _, _, h => h
    | 1, _, φ, h => by
        rw [IsRelLowerKb, Bool.or_eq_true]
        exact Or.inl (isRelSigma1b_of_isRelSigma0b h)
    | k + 2, _, φ, h => by
        simp only [IsRelLowerKb, Bool.or_eq_true] at h ⊢
        exact h.elim (fun hs => Or.inl (isRelSigmaKb_succ (k + 1) hs))
          (fun hp => Or.inr (isRelPiKb_succ (k + 1) hp))
end

/-- Cross-inclusion `Π^b_k(α) ⊆ Σ^b_{k+1}(α)` for all `k : Nat`. -/
theorem isRelSigmaKb_succ_of_isRelPiKb :
    ∀ (k : Nat) {ctx : Nat} {φ : RelBussForm ctx},
      IsRelPiKb k φ = true → IsRelSigmaKb (k + 1) φ = true
  | 0, _, _, h => isRelSigma1b_of_isRelSigma0b h
  | 1, _, φ, h => by
      induction φ with
      | bot | top | eq _ _ | le _ _ => rfl
      | neg ψ =>
          change IsRelSigma1b ψ = true at h
          rw [isRelSigmaKb_neg_succ2, IsRelLowerKb, Bool.or_eq_true]
          exact Or.inl h
      | conj ψ χ ih1 ih2 =>
          simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
          simp only [isRelSigmaKb_conj_succ2, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | disj ψ χ ih1 ih2 =>
          simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
          simp only [isRelSigmaKb_disj_succ2, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | impl ψ χ _ ih2 =>
          simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
          simp only [isRelSigmaKb_impl_succ2, IsRelLowerKb, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨Or.inl h.1, ih2 h.2⟩
      | exB _ _ => cases h
      | allB _ ψ => exact h
      | exSharp _ ψ ih => exact ih h
      | allSharp _ ψ ih => exact ih h
  | k + 2, _, φ, h => by
      induction φ with
      | bot | top | eq _ _ | le _ _ => rfl
      | neg ψ =>
          rw [isRelPiKb_neg_succ2] at h
          rw [isRelSigmaKb_neg_succ2]
          exact isRelLowerKb_succ (k + 2) h
      | conj ψ χ ih1 ih2 =>
          simp only [isRelPiKb_conj_eq, Bool.and_eq_true] at h
          simp only [isRelSigmaKb_conj_succ2, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | disj ψ χ ih1 ih2 =>
          simp only [isRelPiKb_disj_eq, Bool.and_eq_true] at h
          simp only [isRelSigmaKb_disj_succ2, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | impl ψ χ _ ih2 =>
          simp only [isRelPiKb_impl_succ2, Bool.and_eq_true] at h
          simp only [isRelSigmaKb_impl_succ2, Bool.and_eq_true]
          exact ⟨isRelLowerKb_succ (k + 2) h.1, ih2 h.2⟩
      | exB _ ψ =>
          change IsRelSigmaKb (k + 1) ψ = true at h
          change IsRelSigmaKb (k + 3) ψ = true
          exact isRelSigmaKb_succ (k + 2) (isRelSigmaKb_succ (k + 1) h)
      | allB _ ψ => exact h
      | exSharp _ ψ ih => exact ih h
      | allSharp _ ψ ih => exact ih h

/-- Cross-inclusion `Σ^b_k(α) ⊆ Π^b_{k+1}(α)` for all `k : Nat`. -/
theorem isRelPiKb_succ_of_isRelSigmaKb :
    ∀ (k : Nat) {ctx : Nat} {φ : RelBussForm ctx},
      IsRelSigmaKb k φ = true → IsRelPiKb (k + 1) φ = true
  | 0, _, _, h => isRelPi1b_of_isRelSigma0b h
  | 1, _, φ, h => by
      induction φ with
      | bot | top | eq _ _ | le _ _ => rfl
      | neg ψ => exact isRelLowerKb_of_isRelSigma0b 2 h
      | conj ψ χ ih1 ih2 =>
          simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
          simp only [isRelPiKb_conj_eq, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | disj ψ χ ih1 ih2 =>
          simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
          simp only [isRelPiKb_disj_eq, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | impl ψ χ _ ih2 =>
          simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
          simp only [isRelPiKb_impl_succ2, Bool.and_eq_true]
          exact ⟨isRelLowerKb_of_isRelSigma0b 2 h.1, ih2 h.2⟩
      | exB _ ψ => exact h
      | allB _ _ => cases h
      | exSharp _ ψ ih => exact ih h
      | allSharp _ ψ ih => exact ih h
  | k + 2, _, φ, h => by
      induction φ with
      | bot | top | eq _ _ | le _ _ => rfl
      | neg ψ =>
          rw [isRelSigmaKb_neg_eq] at h
          rw [isRelPiKb_neg_succ2]
          exact isRelLowerKb_succ (k + 2) h
      | conj ψ χ ih1 ih2 =>
          simp only [isRelSigmaKb_conj_eq, Bool.and_eq_true] at h
          simp only [isRelPiKb_conj_eq, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | disj ψ χ ih1 ih2 =>
          simp only [isRelSigmaKb_disj_eq, Bool.and_eq_true] at h
          simp only [isRelPiKb_disj_eq, Bool.and_eq_true]
          exact ⟨ih1 h.1, ih2 h.2⟩
      | impl ψ χ _ ih2 =>
          simp only [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
          simp only [isRelPiKb_impl_succ2, Bool.and_eq_true]
          exact ⟨isRelLowerKb_succ (k + 2) h.1, ih2 h.2⟩
      | exB _ ψ => exact h
      | allB _ ψ =>
          change IsRelPiKb (k + 1) ψ = true at h
          change IsRelPiKb (k + 3) ψ = true
          exact isRelPiKb_succ (k + 2) (isRelPiKb_succ (k + 1) h)
      | exSharp _ ψ ih => exact ih h
      | allSharp _ ψ ih => exact ih h

/-- `IsRelLowerKb k φ = true` implies `IsRelSigmaKb k φ = true`. -/
theorem isRelSigmaKb_of_isRelLowerKb :
    ∀ {k ctx : Nat} {φ : RelBussForm ctx}, IsRelLowerKb k φ = true → IsRelSigmaKb k φ = true
  | 0, _, _, h => h
  | 1, _, _, h => isRelSigma1b_of_isRelSigma0b h
  | k + 2, _, _, h => by
      simp only [IsRelLowerKb, Bool.or_eq_true] at h
      exact h.elim (isRelSigmaKb_succ (k + 1)) (isRelSigmaKb_succ_of_isRelPiKb (k + 1))

/-- `IsRelLowerKb k φ = true` implies `IsRelPiKb k φ = true`. -/
theorem isRelPiKb_of_isRelLowerKb :
    ∀ {k ctx : Nat} {φ : RelBussForm ctx}, IsRelLowerKb k φ = true → IsRelPiKb k φ = true
  | 0, _, _, h => h
  | 1, _, _, h => isRelPi1b_of_isRelSigma0b h
  | k + 2, _, _, h => by
      simp only [IsRelLowerKb, Bool.or_eq_true] at h
      exact h.elim (isRelPiKb_succ_of_isRelSigmaKb (k + 1)) (isRelPiKb_succ (k + 1))

/-- `IsRelSigmaKb k` is monotone in `k ≤ j`. -/
theorem isRelSigmaKb_mono {i j ctx : Nat} (hij : i ≤ j) {φ : RelBussForm ctx}
    (h : IsRelSigmaKb i φ = true) : IsRelSigmaKb j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact isRelSigmaKb_succ _ ih

/-- `IsRelPiKb k` is monotone in `k ≤ j`. -/
theorem isRelPiKb_mono {i j ctx : Nat} (hij : i ≤ j) {φ : RelBussForm ctx}
    (h : IsRelPiKb i φ = true) : IsRelPiKb j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact isRelPiKb_succ _ ih

/-- `IsRelLowerKb k` is monotone in `k ≤ j`. -/
theorem isRelLowerKb_mono {i j ctx : Nat} (hij : i ≤ j) {φ : RelBussForm ctx}
    (h : IsRelLowerKb i φ = true) : IsRelLowerKb j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact isRelLowerKb_succ _ ih

/-- Every `IsRelSigma2b` formula belongs to `IsRelSigmaKb 2`. -/
theorem isRelSigmaKb_two_of_isRelSigma2b {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma2b φ = true) : IsRelSigmaKb 2 φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => rfl
  | neg ψ =>
      have h' : IsRelPi1b ψ = true := h
      rw [isRelSigmaKb_neg_succ2, IsRelLowerKb, Bool.or_eq_true]
      exact Or.inr h'
  | conj ψ χ ih1 ih2 =>
      simp only [IsRelSigma2b, Bool.and_eq_true] at h
      simp only [isRelSigmaKb_conj_succ2, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | disj ψ χ ih1 ih2 =>
      simp only [IsRelSigma2b, Bool.and_eq_true] at h
      simp only [isRelSigmaKb_disj_succ2, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl ψ χ _ ih2 =>
      simp only [IsRelSigma2b, Bool.and_eq_true] at h
      simp only [isRelSigmaKb_impl_succ2, Bool.and_eq_true]
      refine ⟨?_, ih2 h.2⟩
      rw [IsRelLowerKb, Bool.or_eq_true]
      exact Or.inr h.1
  | exB _ ψ ih => exact ih h
  | allB _ ψ => exact h
  | exSharp _ ψ ih => exact ih h
  | allSharp _ ψ ih => exact ih h

/-- `IsRelSigmaKb` and `IsRelPiKb` are invariant under variable renaming. -/
theorem isRelSigmaKb_piKb_rename : ∀ (k : Nat) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (φ : RelBussForm c₁),
    IsRelSigmaKb k (φ.rename r) = IsRelSigmaKb k φ ∧
    IsRelPiKb k (φ.rename r) = IsRelPiKb k φ
  | 0, _, _, r, φ => ⟨isRelSigma0b_rename r φ, isRelSigma0b_rename r φ⟩
  | 1, _, _, r, φ => ⟨isRelSigma1b_rename r φ, isRelPi1b_rename r φ⟩
  | k + 2, c₁, c₂, r, φ => by
      have ihk : ∀ {a b : Nat} (r' : Fin a → Fin b) (ψ : RelBussForm a),
          IsRelSigmaKb (k + 1) (ψ.rename r') = IsRelSigmaKb (k + 1) ψ ∧
          IsRelPiKb (k + 1) (ψ.rename r') = IsRelPiKb (k + 1) ψ :=
        fun r' ψ => isRelSigmaKb_piKb_rename (k + 1) r' ψ
      have ihlo : ∀ {a b : Nat} (r' : Fin a → Fin b) (ψ : RelBussForm a),
          IsRelLowerKb (k + 2) (ψ.rename r') = IsRelLowerKb (k + 2) ψ := fun r' ψ => by
        dsimp only [IsRelLowerKb]; rw [(ihk r' ψ).1, (ihk r' ψ).2]
      induction φ generalizing c₂ with
      | bot | top | eq _ _ | le _ _ => exact ⟨rfl, rfl⟩
      | neg ψ =>
          simp only [RelBussForm.rename, isRelSigmaKb_neg_eq, isRelPiKb_neg_succ2, ihlo, and_self]
      | conj ψ χ ih1 ih2 =>
          have h1 := ih1 c₂ r; have h2 := ih2 c₂ r
          simp only [RelBussForm.rename, isRelSigmaKb_conj_eq, isRelPiKb_conj_eq,
            h1.1, h1.2, h2.1, h2.2, and_self]
      | disj ψ χ ih1 ih2 =>
          have h1 := ih1 c₂ r; have h2 := ih2 c₂ r
          simp only [RelBussForm.rename, isRelSigmaKb_disj_eq, isRelPiKb_disj_eq,
            h1.1, h1.2, h2.1, h2.2, and_self]
      | impl ψ χ _ ih2 =>
          have h2 := ih2 c₂ r
          simp only [RelBussForm.rename, isRelSigmaKb_impl_eq, isRelPiKb_impl_succ2,
            ihlo r ψ, h2.1, h2.2, and_self]
      | exB _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRen r)
          exact ⟨h1.1, (ihk (liftRen r) ψ).1⟩
      | allB _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRen r)
          exact ⟨(ihk (liftRen r) ψ).2, h1.2⟩
      | exSharp _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRen r)
          exact ⟨h1.1, h1.2⟩
      | allSharp _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRen r)
          exact ⟨h1.1, h1.2⟩

/-- `IsRelSigmaKb` is invariant under variable renaming. -/
@[simp] theorem isRelSigmaKb_rename (k : Nat) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (φ : RelBussForm c₁) : IsRelSigmaKb k (φ.rename r) = IsRelSigmaKb k φ :=
  (isRelSigmaKb_piKb_rename k r φ).1

/-- `IsRelPiKb` is invariant under variable renaming. -/
@[simp] theorem isRelPiKb_rename (k : Nat) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (φ : RelBussForm c₁) : IsRelPiKb k (φ.rename r) = IsRelPiKb k φ :=
  (isRelSigmaKb_piKb_rename k r φ).2

/-- `IsRelLowerKb` is invariant under variable renaming. -/
@[simp] theorem isRelLowerKb_rename (k : Nat) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (φ : RelBussForm c₁) : IsRelLowerKb k (φ.rename r) = IsRelLowerKb k φ := by
  cases k with
  | zero => exact isRelSigma0b_rename r φ
  | succ j =>
      cases j with
      | zero => exact isRelSigma0b_rename r φ
      | succ m => simp only [IsRelLowerKb, isRelSigmaKb_rename, isRelPiKb_rename]

/-- `IsRelSigmaKb` and `IsRelPiKb` are invariant under term substitution. -/
theorem isRelSigmaKb_piKb_subst : ∀ (k : Nat) {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁),
    IsRelSigmaKb k (φ.subst σ) = IsRelSigmaKb k φ ∧
    IsRelPiKb k (φ.subst σ) = IsRelPiKb k φ
  | 0, _, _, σ, φ => ⟨isRelSigma0b_subst σ φ, isRelSigma0b_subst σ φ⟩
  | 1, _, _, σ, φ => ⟨isRelSigma1b_subst σ φ, isRelPi1b_subst σ φ⟩
  | k + 2, c₁, c₂, σ, φ => by
      have ihk : ∀ {a b : Nat} (τ : Fin a → RelPV1Term b) (ψ : RelBussForm a),
          IsRelSigmaKb (k + 1) (ψ.subst τ) = IsRelSigmaKb (k + 1) ψ ∧
          IsRelPiKb (k + 1) (ψ.subst τ) = IsRelPiKb (k + 1) ψ :=
        fun τ ψ => isRelSigmaKb_piKb_subst (k + 1) τ ψ
      have ihlo : ∀ {a b : Nat} (τ : Fin a → RelPV1Term b) (ψ : RelBussForm a),
          IsRelLowerKb (k + 2) (ψ.subst τ) = IsRelLowerKb (k + 2) ψ := fun τ ψ => by
        dsimp only [IsRelLowerKb]; rw [(ihk τ ψ).1, (ihk τ ψ).2]
      induction φ generalizing c₂ with
      | bot | top | eq _ _ | le _ _ => exact ⟨rfl, rfl⟩
      | neg ψ =>
          simp only [RelBussForm.subst, isRelSigmaKb_neg_eq, isRelPiKb_neg_succ2, ihlo, and_self]
      | conj ψ χ ih1 ih2 =>
          have h1 := ih1 c₂ σ; have h2 := ih2 c₂ σ
          simp only [RelBussForm.subst, isRelSigmaKb_conj_eq, isRelPiKb_conj_eq,
            h1.1, h1.2, h2.1, h2.2, and_self]
      | disj ψ χ ih1 ih2 =>
          have h1 := ih1 c₂ σ; have h2 := ih2 c₂ σ
          simp only [RelBussForm.subst, isRelSigmaKb_disj_eq, isRelPiKb_disj_eq,
            h1.1, h1.2, h2.1, h2.2, and_self]
      | impl ψ χ _ ih2 =>
          have h2 := ih2 c₂ σ
          simp only [RelBussForm.subst, isRelSigmaKb_impl_eq, isRelPiKb_impl_succ2,
            ihlo σ ψ, h2.1, h2.2, and_self]
      | exB _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRelSubst σ)
          exact ⟨h1.1, (ihk (liftRelSubst σ) ψ).1⟩
      | allB _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRelSubst σ)
          exact ⟨(ihk (liftRelSubst σ) ψ).2, h1.2⟩
      | exSharp _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRelSubst σ)
          exact ⟨h1.1, h1.2⟩
      | allSharp _ ψ ih =>
          have h1 := ih (c₂ + 1) (liftRelSubst σ)
          exact ⟨h1.1, h1.2⟩

/-- `IsRelSigmaKb` is invariant under term substitution. -/
@[simp] theorem isRelSigmaKb_subst (k : Nat) {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁) :
    IsRelSigmaKb k (φ.subst σ) = IsRelSigmaKb k φ :=
  (isRelSigmaKb_piKb_subst k σ φ).1

/-- `IsRelPiKb` is invariant under term substitution. -/
@[simp] theorem isRelPiKb_subst (k : Nat) {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁) :
    IsRelPiKb k (φ.subst σ) = IsRelPiKb k φ :=
  (isRelSigmaKb_piKb_subst k σ φ).2

/-- `IsRelLowerKb` is invariant under term substitution. -/
@[simp] theorem isRelLowerKb_subst (k : Nat) {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁) :
    IsRelLowerKb k (φ.subst σ) = IsRelLowerKb k φ := by
  cases k with
  | zero => exact isRelSigma0b_subst σ φ
  | succ j =>
      cases j with
      | zero => exact isRelSigma0b_subst σ φ
      | succ m => simp only [IsRelLowerKb, isRelSigmaKb_subst, isRelPiKb_subst]

/-- Every formula in a sequent list `Δ` satisfies `IsRelSigmaKb i`. -/
def AllRelSigmaKb (i : Nat) {ctx : Nat} (Δ : List (RelBussForm ctx)) : Prop :=
  ∀ φ ∈ Δ, IsRelSigmaKb i φ = true

/-- Lifting `AllRelSigmaKb` along `i ≤ j`. -/
theorem allRelSigmaKb_mono {i j ctx : Nat} (hij : i ≤ j) {Δ : List (RelBussForm ctx)}
    (h : AllRelSigmaKb i Δ) : AllRelSigmaKb j Δ :=
  fun φ hm => isRelSigmaKb_mono hij (h φ hm)

/-- `AllRelSigmaKb` is preserved under `List.map weakenRelForm`. -/
theorem allRelSigmaKb_map_weaken {i ctx : Nat} {Δ : List (RelBussForm ctx)}
    (h : AllRelSigmaKb i Δ) : AllRelSigmaKb i (Δ.map weakenRelForm) := by
  intro ψ hm; obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hm
  rw [weakenRelForm, isRelSigmaKb_rename]; exact h φ hφ

/-- `AllRelSigmaKb` is preserved under arbitrary variable renaming. -/
theorem allRelSigmaKb_map_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) {Δ : List (RelBussForm c₁)}
    (h : AllRelSigmaKb i Δ) : AllRelSigmaKb i (Δ.map (·.rename r)) := by
  intro ψ hm; obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hm
  rw [isRelSigmaKb_rename]; exact h φ hφ

/-- Implicit-level one-step inclusion `Σ^b_k(α) ⊆ Σ^b_{k+1}(α)`. -/
theorem isRelSigmaKb_step {k ctx : Nat} {φ : RelBussForm ctx} (h : IsRelSigmaKb k φ = true) :
    IsRelSigmaKb (k + 1) φ = true :=
  isRelSigmaKb_succ k h

/-- Every `Σ^b_k(α)` formula belongs to `IsRelLowerKb (k + 1)`. -/
theorem isRelLowerKb_succ_of_isRelSigmaKb {k ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigmaKb k φ = true) : IsRelLowerKb (k + 1) φ = true := by
  cases k with
  | zero => exact h
  | succ m => rw [IsRelLowerKb, Bool.or_eq_true]; exact Or.inl h

/-- Negating an `IsRelLowerKb k` formula produces a `Σ^b_k(α)` formula. -/
theorem isRelSigmaKb_neg_of_isRelLowerKb : ∀ {k ctx : Nat} {φ : RelBussForm ctx},
    IsRelLowerKb k φ = true → IsRelSigmaKb k (.neg φ) = true
  | 0, _, _, h => h
  | 1, _, _, h => h
  | _ + 2, _, _, h => by rw [isRelSigmaKb_neg_succ2]; exact h

/-- De Morgan classical dual `relDualNegK φ` over `RelBussForm ctx`. -/
def relDualNegK : ∀ {ctx : Nat}, RelBussForm ctx → RelBussForm ctx
  | _, .bot => .top
  | _, .top => .bot
  | _, .eq t₁ t₂ => .neg (.eq t₁ t₂)
  | _, .le t₁ t₂ => .neg (.le t₁ t₂)
  | _, .neg φ => φ
  | _, .conj φ ψ => .disj (relDualNegK φ) (relDualNegK ψ)
  | _, .disj φ ψ => .conj (relDualNegK φ) (relDualNegK ψ)
  | _, .impl φ ψ => .conj φ (relDualNegK ψ)
  | _, .exB t φ => .allB t (relDualNegK φ)
  | _, .allB t φ => .exB t (relDualNegK φ)
  | _, .exSharp t φ => .allSharp t (relDualNegK φ)
  | _, .allSharp t φ => .exSharp t (relDualNegK φ)

/-- `relDualNegK` commutes with variable renaming. -/
theorem relDualNegK_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁),
    (relDualNegK φ).rename r = relDualNegK (φ.rename r)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ => rfl
  | _, _, r, .conj φ ψ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename r]
  | _, _, r, .disj φ ψ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename r]
  | _, _, r, .impl φ ψ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename r]
  | _, _, r, .exB _ _ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename (liftRen r)]
  | _, _, r, .allB _ _ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename (liftRen r)]
  | _, _, r, .exSharp _ _ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename (liftRen r)]
  | _, _, r, .allSharp _ _ => by simp only [relDualNegK, RelBussForm.rename, relDualNegK_rename (liftRen r)]

/-- `relDualNegK` commutes with term substitution. -/
theorem relDualNegK_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁),
    (relDualNegK φ).subst σ = relDualNegK (φ.subst σ)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ => rfl
  | _, _, σ, .conj φ ψ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst σ]
  | _, _, σ, .disj φ ψ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst σ]
  | _, _, σ, .impl φ ψ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst σ]
  | _, _, σ, .exB _ _ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst (liftRelSubst σ)]
  | _, _, σ, .allB _ _ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst (liftRelSubst σ)]
  | _, _, σ, .exSharp _ _ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst (liftRelSubst σ)]
  | _, _, σ, .allSharp _ _ => by simp only [relDualNegK, RelBussForm.subst, relDualNegK_subst (liftRelSubst σ)]

/-- Syntactic duality: `relDualNegK` maps `Σ^b_k(α)` into `Π^b_k(α)` and `Π^b_k(α)` into `Σ^b_k(α)`
for every `k : Nat`. -/
theorem isRelDualNegK_class :
    ∀ (k : Nat) {ctx : Nat} (φ : RelBussForm ctx),
      (IsRelSigmaKb k φ = true → IsRelPiKb k (relDualNegK φ) = true) ∧
      (IsRelPiKb k φ = true → IsRelSigmaKb k (relDualNegK φ) = true)
  | 0, _, φ => by
      have h0 : ∀ {ctx : Nat} (ψ : RelBussForm ctx),
          IsRelSigma0b ψ = true → IsRelSigma0b (relDualNegK ψ) = true := by
        intro ctx ψ; induction ψ with
        | bot | top | eq _ _ | le _ _ => intro _; rfl
        | neg χ => exact id
        | conj _ _ ih1 ih2 =>
            intro h; simp only [relDualNegK, IsRelSigma0b, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 h.1, ih2 h.2⟩
        | disj _ _ ih1 ih2 =>
            intro h; simp only [relDualNegK, IsRelSigma0b, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 h.1, ih2 h.2⟩
        | impl _ _ _ ih2 =>
            intro h; simp only [relDualNegK, IsRelSigma0b, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, ih2 h.2⟩
        | exB _ _ | allB _ _ => intro h; cases h
        | exSharp _ _ ih | allSharp _ _ ih => exact ih
      exact ⟨h0 φ, h0 φ⟩
  | 1, _, φ => by
      induction φ with
      | bot | top => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq _ _ | le _ _ =>
          exact ⟨fun _ => isRelPiKb_of_isRelSigma0b _ rfl,
            fun _ => isRelSigmaKb_of_isRelSigma0b _ rfl⟩
      | neg ψ =>
          exact ⟨fun h => isRelPi1b_of_isRelSigma0b h, fun h => h⟩
      | conj ψ χ ih1 ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelPiKb_one, IsRelPi1b, Bool.and_eq_true]
            exact ⟨ih1.1 h.1, ih2.1 h.2⟩
          · simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true]
            exact ⟨ih1.2 h.1, ih2.2 h.2⟩
      | disj ψ χ ih1 ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelPiKb_one, IsRelPi1b, Bool.and_eq_true]
            exact ⟨ih1.1 h.1, ih2.1 h.2⟩
          · simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true]
            exact ⟨ih1.2 h.1, ih2.2 h.2⟩
      | impl ψ χ _ ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelPiKb_one, IsRelPi1b, Bool.and_eq_true]
            exact ⟨isRelPi1b_of_isRelSigma0b h.1, ih2.1 h.2⟩
          · simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelSigmaKb_one, IsRelSigma1b, Bool.and_eq_true]
            exact ⟨h.1, ih2.2 h.2⟩
      | exB t ψ ih => exact ⟨fun h => ih.1 h, fun h => (by cases h)⟩
      | allB t ψ ih => exact ⟨fun h => (by cases h), fun h => ih.2 h⟩
      | exSharp t ψ ih => exact ⟨fun h => ih.1 h, fun h => ih.2 h⟩
      | allSharp t ψ ih => exact ⟨fun h => ih.1 h, fun h => ih.2 h⟩
  | k + 2, _, φ => by
      have ihk : ∀ {c : Nat} (ψ : RelBussForm c),
          (IsRelSigmaKb (k + 1) ψ = true → IsRelPiKb (k + 1) (relDualNegK ψ) = true) ∧
          (IsRelPiKb (k + 1) ψ = true → IsRelSigmaKb (k + 1) (relDualNegK ψ) = true) :=
        fun ψ => isRelDualNegK_class (k + 1) ψ
      induction φ with
      | bot | top => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq _ _ | le _ _ =>
          exact ⟨fun _ => isRelPiKb_of_isRelSigma0b _ rfl,
            fun _ => isRelSigmaKb_of_isRelSigma0b _ rfl⟩
      | neg ψ =>
          exact ⟨fun h => isRelPiKb_of_isRelLowerKb h, fun h => isRelSigmaKb_of_isRelLowerKb h⟩
      | conj ψ χ ih1 ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isRelSigmaKb_conj_eq, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelPiKb_disj_eq, Bool.and_eq_true]
            exact ⟨ih1.1 h.1, ih2.1 h.2⟩
          · simp only [isRelPiKb_conj_eq, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelSigmaKb_disj_eq, Bool.and_eq_true]
            exact ⟨ih1.2 h.1, ih2.2 h.2⟩
      | disj ψ χ ih1 ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isRelSigmaKb_disj_eq, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelPiKb_conj_eq, Bool.and_eq_true]
            exact ⟨ih1.1 h.1, ih2.1 h.2⟩
          · simp only [isRelPiKb_disj_eq, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelSigmaKb_conj_eq, Bool.and_eq_true]
            exact ⟨ih1.2 h.1, ih2.2 h.2⟩
      | impl ψ χ _ ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelPiKb_conj_eq, Bool.and_eq_true]
            exact ⟨isRelPiKb_of_isRelLowerKb h.1, ih2.1 h.2⟩
          · simp only [isRelPiKb_impl_succ2, Bool.and_eq_true] at h
            simp only [relDualNegK, isRelSigmaKb_conj_eq, Bool.and_eq_true]
            exact ⟨isRelSigmaKb_of_isRelLowerKb h.1, ih2.2 h.2⟩
      | exB t ψ ih => exact ⟨fun h => ih.1 h, fun h => (ihk ψ).1 h⟩
      | allB t ψ ih => exact ⟨fun h => (ihk ψ).2 h, fun h => ih.2 h⟩
      | exSharp t ψ ih => exact ⟨fun h => ih.1 h, fun h => ih.2 h⟩
      | allSharp t ψ ih => exact ⟨fun h => ih.1 h, fun h => ih.2 h⟩

/-- `relDualNegK` maps `Σ^b_k(α)` into `Π^b_k(α)`. -/
theorem isRelPiKb_relDualNegK {k ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigmaKb k φ = true) : IsRelPiKb k (relDualNegK φ) = true :=
  (isRelDualNegK_class k φ).1 h

/-- `relDualNegK` maps `Π^b_k(α)` into `Σ^b_k(α)`. -/
theorem isRelSigmaKb_relDualNegK {k ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelPiKb k φ = true) : IsRelSigmaKb k (relDualNegK φ) = true :=
  (isRelDualNegK_class k φ).2 h

/-- Choice-free semantic equivalence `RelSat α ρ (relDualNegK φ) ↔ ¬ RelSat α ρ φ` across every
oracle `α : Oracle`. -/
theorem relSat_relDualNegK_iff (α : Oracle) : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx),
    RelSat α ρ (relDualNegK φ) ↔ ¬ RelSat α ρ φ
  | _, _, .bot => ⟨fun _ h => h, fun _ => trivial⟩
  | _, _, .top => ⟨fun h _ => h, fun h => h trivial⟩
  | _, _, .eq _ _ | _, _, .le _ _ => Iff.rfl
  | _, ρ, .neg φ => by
      simp only [relDualNegK, RelSat]
      exact ⟨fun h hn => hn h, fun hnn =>
        (@Decidable.em (RelSat α ρ φ) (decidableRelSat α ρ φ)).elim id (fun hn => absurd hn hnn)⟩
  | _, ρ, .conj φ ψ => by
      simp only [relDualNegK, RelSat, relSat_relDualNegK_iff α ρ φ, relSat_relDualNegK_iff α ρ ψ]
      refine ⟨fun hd ⟨h1, h2⟩ => hd.elim (fun hn => hn h1) (fun hn => hn h2), fun h => ?_⟩
      rcases @Decidable.em (RelSat α ρ φ) (decidableRelSat α ρ φ) with h1 | h1
      · exact Or.inr fun h2 => h ⟨h1, h2⟩
      · exact Or.inl h1
  | _, ρ, .disj φ ψ => by
      simp only [relDualNegK, RelSat, relSat_relDualNegK_iff α ρ φ, relSat_relDualNegK_iff α ρ ψ]
      exact ⟨fun ⟨h1, h2⟩ hd => hd.elim h1 h2, fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩⟩
  | _, ρ, .impl φ ψ => by
      simp only [relDualNegK, RelSat, relSat_relDualNegK_iff α ρ ψ]
      refine ⟨fun ⟨h1, h2⟩ himp => h2 (himp h1), fun h => ?_⟩
      rcases @Decidable.em (RelSat α ρ φ) (decidableRelSat α ρ φ) with h1 | h1
      · exact ⟨h1, fun h2 => h fun _ => h2⟩
      · exact False.elim (h fun hφ => absurd hφ h1)
  | _, ρ, .exB t φ => by
      simp only [relDualNegK, RelSat]
      exact ⟨fun hall ⟨y, hy, hφ⟩ => (relSat_relDualNegK_iff α (consEnv y ρ) φ).mp (hall y hy) hφ,
        fun hnot y hy => (relSat_relDualNegK_iff α (consEnv y ρ) φ).mpr fun hφ => hnot ⟨y, hy, hφ⟩⟩
  | _, ρ, .allB t φ => by
      simp only [relDualNegK, RelSat]
      refine ⟨fun ⟨y, hy, hdy⟩ hall => (relSat_relDualNegK_iff α (consEnv y ρ) φ).mp hdy (hall y hy),
        fun hnot => ?_⟩
      have hf : relEvalFormBool α ρ (.allB t φ) = false := by
        cases hb : relEvalFormBool α ρ (.allB t φ) with
        | false => rfl
        | true => exact False.elim (hnot ((relEvalFormBool_iff_relSat α ρ (.allB t φ)).mp hb))
      simp only [relEvalFormBool, List.all_eq_false, List.mem_range] at hf
      rcases hf with ⟨y, hy, hfy⟩
      refine ⟨y, Nat.lt_succ_iff.mp hy, (relSat_relDualNegK_iff α (consEnv y ρ) φ).mpr ?_⟩
      intro hs
      exact hfy ((relEvalFormBool_iff_relSat α (consEnv y ρ) φ).mpr hs)
  | _, ρ, .exSharp t φ => by
      simp only [relDualNegK, RelSat]
      exact ⟨fun hall ⟨y, hy, hφ⟩ => (relSat_relDualNegK_iff α (consEnv y ρ) φ).mp (hall y hy) hφ,
        fun hnot y hy => (relSat_relDualNegK_iff α (consEnv y ρ) φ).mpr fun hφ => hnot ⟨y, hy, hφ⟩⟩
  | _, ρ, .allSharp t φ => by
      simp only [relDualNegK, RelSat]
      refine ⟨fun ⟨y, hy, hdy⟩ hall => (relSat_relDualNegK_iff α (consEnv y ρ) φ).mp hdy (hall y hy),
        fun hnot => ?_⟩
      have hf : relEvalFormBool α ρ (.allSharp t φ) = false := by
        cases hb : relEvalFormBool α ρ (.allSharp t φ) with
        | false => rfl
        | true => exact False.elim (hnot ((relEvalFormBool_iff_relSat α ρ (.allSharp t φ)).mp hb))
      simp only [relEvalFormBool, List.all_eq_false, List.mem_range] at hf
      rcases hf with ⟨y, hy, hfy⟩
      refine ⟨y, Nat.lt_succ_iff.mp hy, (relSat_relDualNegK_iff α (consEnv y ρ) φ).mpr ?_⟩
      intro hs
      exact hfy ((relEvalFormBool_iff_relSat α (consEnv y ρ) φ).mpr hs)

/-! ## Section 2: `RelHierAx`, `RelLKBProof`, Soundness, & Arbitrary-Level Inclusions (`Sⁱ₂ ⊆ Tⁱ₂ ⊆ Sⁱ⁺¹₂`) -/

/-! ### Term and Formula Substitution Algebra & Pure Lifting -/

private theorem liftRen_comp {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    liftRen (fun i => r₂ (r₁ i)) = fun i => liftRen r₂ (liftRen r₁ i) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem relPV1Term_rename_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_id (args j)

private theorem relPV1Term_rename_rename {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i))
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_rename r₁ r₂ (args j)

private theorem liftRelSubst_rename {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    liftRelSubst (fun i => (σ i).rename r) = fun i => (liftRelSubst σ i).rename (liftRen r) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ k => simp only [liftRelSubst, Fin.cases_succ, liftRen, relPV1Term_rename_rename]

private theorem liftRelSubst_comp_ren {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    liftRelSubst (fun i => σ (r i)) = fun i => liftRelSubst σ (liftRen r i) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem relPV1Term_rename_subst {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.subst, RelPV1Term.rename]; congr 1; funext j
      exact relPV1Term_rename_subst σ r (args j)

private theorem relPV1Term_subst_rename {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]; congr 1; funext j
      exact relPV1Term_subst_rename r σ (args j)

private theorem liftRelSubst_subst {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (τ : Fin b → RelPV1Term c) :
    liftRelSubst (fun i => (σ i).subst τ) = fun i => (liftRelSubst σ i).subst (liftRelSubst τ) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ k =>
      simp only [liftRelSubst, Fin.cases_succ, relPV1Term_rename_subst, relPV1Term_subst_rename]

private theorem relPV1Term_subst_subst {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (τ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ)
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_subst σ τ (args j)

private theorem relPV1Term_subst_var {a b : Nat} (r : Fin a → Fin b) :
    ∀ t : RelPV1Term a, t.subst (fun i => .var (r i)) = t.rename r
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.subst, RelPV1Term.rename]; congr 1; funext j
      exact relPV1Term_subst_var r (args j)

private theorem relPV1Term_subst_id {ctx : Nat} (t : RelPV1Term ctx) :
    t.subst RelPV1Term.var = t := by
  have h : (RelPV1Term.var : Fin ctx → RelPV1Term ctx) = fun i => .var (id i) := rfl
  rw [h, relPV1Term_subst_var, relPV1Term_rename_id]

private theorem relBussForm_rename_id {ctx : Nat} : ∀ φ : RelBussForm ctx, φ.rename id = φ
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp [RelBussForm.rename, relPV1Term_rename_id]
  | .le t₁ t₂ => by simp [RelBussForm.rename, relPV1Term_rename_id]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_id φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_rename_id φ) (relBussForm_rename_id ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_rename_id φ) (relBussForm_rename_id ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_rename_id φ) (relBussForm_rename_id ψ)
  | .exB t φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id, hL, relBussForm_rename_id]
  | .allB t φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id, hL, relBussForm_rename_id]
  | .exSharp t φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id, hL, relBussForm_rename_id]
  | .allSharp t φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id, hL, relBussForm_rename_id]

private theorem relBussForm_rename_subst {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ φ : RelBussForm a, (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst]
  | .le t₁ t₂ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_subst σ r φ)
  | .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_rename_subst σ r φ) (relBussForm_rename_subst σ r ψ)
  | .disj φ ψ =>
      congrArg₂ RelBussForm.disj (relBussForm_rename_subst σ r φ) (relBussForm_rename_subst σ r ψ)
  | .impl φ ψ =>
      congrArg₂ RelBussForm.impl (relBussForm_rename_subst σ r φ) (relBussForm_rename_subst σ r ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst,
        liftRelSubst_rename]
      exact congrArg (RelBussForm.exB _) (relBussForm_rename_subst _ _ φ)
  | .allB t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst,
        liftRelSubst_rename]
      exact congrArg (RelBussForm.allB _) (relBussForm_rename_subst _ _ φ)
  | .exSharp t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst,
        liftRelSubst_rename]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_rename_subst _ _ φ)
  | .allSharp t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst,
        liftRelSubst_rename]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_rename_subst _ _ φ)

private theorem relBussForm_subst_rename {a b c : Nat}
    (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename]
  | .le t₁ t₂ => by simp [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_rename r σ φ)
  | .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_subst_rename r σ φ) (relBussForm_subst_rename r σ ψ)
  | .disj φ ψ =>
      congrArg₂ RelBussForm.disj (relBussForm_subst_rename r σ φ) (relBussForm_subst_rename r σ ψ)
  | .impl φ ψ =>
      congrArg₂ RelBussForm.impl (relBussForm_subst_rename r σ φ) (relBussForm_subst_rename r σ ψ)
  | .exB t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename,
        liftRelSubst_comp_ren]
      exact congrArg (RelBussForm.exB _) (relBussForm_subst_rename _ _ φ)
  | .allB t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename,
        liftRelSubst_comp_ren]
      exact congrArg (RelBussForm.allB _) (relBussForm_subst_rename _ _ φ)
  | .exSharp t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename,
        liftRelSubst_comp_ren]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_subst_rename _ _ φ)
  | .allSharp t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename,
        liftRelSubst_comp_ren]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_subst_rename _ _ φ)

private theorem relBussForm_subst_subst {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (τ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.subst σ).subst τ = φ.subst (fun i => (σ i).subst τ)
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp [RelBussForm.subst, relPV1Term_subst_subst]
  | .le t₁ t₂ => by simp [RelBussForm.subst, relPV1Term_subst_subst]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_subst σ τ φ)
  | .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_subst_subst σ τ φ) (relBussForm_subst_subst σ τ ψ)
  | .disj φ ψ =>
      congrArg₂ RelBussForm.disj (relBussForm_subst_subst σ τ φ) (relBussForm_subst_subst σ τ ψ)
  | .impl φ ψ =>
      congrArg₂ RelBussForm.impl (relBussForm_subst_subst σ τ φ) (relBussForm_subst_subst σ τ ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst, liftRelSubst_subst]
      exact congrArg (RelBussForm.exB _) (relBussForm_subst_subst _ _ φ)
  | .allB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst, liftRelSubst_subst]
      exact congrArg (RelBussForm.allB _) (relBussForm_subst_subst _ _ φ)
  | .exSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst, liftRelSubst_subst]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_subst_subst _ _ φ)
  | .allSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst, liftRelSubst_subst]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_subst_subst _ _ φ)

private theorem relBussForm_subst_var {a b : Nat} (r : Fin a → Fin b) :
    ∀ φ : RelBussForm a, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var]
  | .le t₁ t₂ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_var r φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_var r φ) (relBussForm_subst_var r ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_var r φ) (relBussForm_subst_var r ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_var r φ) (relBussForm_subst_var r ψ)
  | .exB t φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var, hL]
      exact congrArg (RelBussForm.exB _) (relBussForm_subst_var _ φ)
  | .allB t φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var, hL]
      exact congrArg (RelBussForm.allB _) (relBussForm_subst_var _ φ)
  | .exSharp t φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var, hL]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_subst_var _ φ)
  | .allSharp t φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var, hL]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_subst_var _ φ)

private theorem relBussForm_subst_id {ctx : Nat} (φ : RelBussForm ctx) :
    φ.subst RelPV1Term.var = φ := by
  have h : (RelPV1Term.var : Fin ctx → RelPV1Term ctx) = fun i => .var (id i) := rfl
  rw [h, relBussForm_subst_var, relBussForm_rename_id]

/-- Lift a pure Cobham `PV1Term false ctx` into a relativized `RelPV1Term ctx`. -/
def liftPureTerm {ctx : Nat} : PV1Term false ctx → RelPV1Term ctx
  | .var i => .var i
  | .app f args => .app (liftPureToRel f) (fun j => liftPureTerm (args j))

/-- Evaluating `liftPureTerm t` agrees with `BussS12Witnessing.evalTermPure` under every oracle `α`. -/
@[simp] theorem evalRelTerm_liftPureTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx, evalRelTerm α ρ (liftPureTerm t) = BussS12Witnessing.evalTermPure ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [liftPureTerm, evalRelTerm, evalRelPV1_liftPure, BussS12Witnessing.evalTermPure,
        evalTerm]
      congr 1; funext j; exact evalRelTerm_liftPureTerm α ρ (args j)

/-- Lift a pure `BussForm ctx` into a relativized `RelBussForm ctx`. -/
def liftPureForm : ∀ {ctx : Nat}, BussForm ctx → RelBussForm ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq (liftPureTerm t₁) (liftPureTerm t₂)
  | _, .le t₁ t₂ => .le (liftPureTerm t₁) (liftPureTerm t₂)
  | _, .neg φ => .neg (liftPureForm φ)
  | _, .conj φ ψ => .conj (liftPureForm φ) (liftPureForm ψ)
  | _, .disj φ ψ => .disj (liftPureForm φ) (liftPureForm ψ)
  | _, .impl φ ψ => .impl (liftPureForm φ) (liftPureForm ψ)
  | _, .exB t φ => .exB (liftPureTerm t) (liftPureForm φ)
  | _, .allB t φ => .allB (liftPureTerm t) (liftPureForm φ)
  | _, .exSharp t φ => .exSharp (liftPureTerm t) (liftPureForm φ)
  | _, .allSharp t φ => .allSharp (liftPureTerm t) (liftPureForm φ)

/-- `IsRelSigma0b` on `liftPureForm φ` equals `IsSigma0b φ`. -/
@[simp] theorem isRelSigma0b_liftPureForm : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsRelSigma0b (liftPureForm φ) = IsSigma0b φ
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .exB _ _ | _, .allB _ _ => rfl
  | _, .neg φ => isRelSigma0b_liftPureForm φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_liftPureForm φ) (isRelSigma0b_liftPureForm ψ)
  | _, .exSharp _ φ | _, .allSharp _ φ => isRelSigma0b_liftPureForm φ

/-- `RelSat α ρ (liftPureForm φ)` coincides with pure satisfaction `Sat ρ φ` across all `α`. -/
theorem relSat_liftPureForm (α : Oracle) : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    RelSat α ρ (liftPureForm φ) ↔ Sat ρ φ
  | _, _, .bot => Iff.rfl
  | _, _, .top => Iff.rfl
  | _, ρ, .eq t₁ t₂ => by simp [liftPureForm, RelSat, Sat, evalRelTerm_liftPureTerm]
  | _, ρ, .le t₁ t₂ => by simp [liftPureForm, RelSat, Sat, evalRelTerm_liftPureTerm]
  | _, ρ, .neg φ => not_congr (relSat_liftPureForm α ρ φ)
  | _, ρ, .conj φ ψ => and_congr (relSat_liftPureForm α ρ φ) (relSat_liftPureForm α ρ ψ)
  | _, ρ, .disj φ ψ => or_congr (relSat_liftPureForm α ρ φ) (relSat_liftPureForm α ρ ψ)
  | _, ρ, .impl φ ψ => imp_congr (relSat_liftPureForm α ρ φ) (relSat_liftPureForm α ρ ψ)
  | _, ρ, .exB t φ => by
      simp only [liftPureForm, RelSat, Sat, evalRelTerm_liftPureTerm]
      exact exists_congr fun y => and_congr Iff.rfl (relSat_liftPureForm α (consEnv y ρ) φ)
  | _, ρ, .allB t φ => by
      simp only [liftPureForm, RelSat, Sat, evalRelTerm_liftPureTerm]
      exact forall_congr' fun y => imp_congr Iff.rfl (relSat_liftPureForm α (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ => by
      simp only [liftPureForm, RelSat, Sat, evalRelTerm_liftPureTerm]
      exact exists_congr fun y => and_congr Iff.rfl (relSat_liftPureForm α (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ => by
      simp only [liftPureForm, RelSat, Sat, evalRelTerm_liftPureTerm]
      exact forall_congr' fun y => imp_congr Iff.rfl (relSat_liftPureForm α (consEnv y ρ) φ)

/-- Relativized binary-prefix term `relPrefixBitsTerm t k = t / 2 ^ (|t| - k)`. -/
def relPrefixBitsTerm {ctx : Nat} (t k : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel prefixBitsFunc) (relVec2 t k)

/-- Relativized all-ones mask term `relAllOnesTerm t = 2 ^ (|t| + 1) - 1`. -/
def relAllOnesTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel allOnesFunc) (fun _ => t)

/-- Relativized MSB-indexed bit term `relMsbBitTerm t a j`. -/
def relMsbBitTerm {ctx : Nat} (t a j : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel msbBitFunc) (relVec3 t a j)

/-- Relativized MSB-prefix term `relMsbPrefixTerm t a j`. -/
def relMsbPrefixTerm {ctx : Nat} (t a j : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel msbPrefixFunc) (relVec3 t a j)

/-- Relativized MSB zero-tail flip term `relFlipMsbZeroTailTerm t a j`. -/
def relFlipMsbZeroTailTerm {ctx : Nat} (t a j : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel flipMsbZeroTailFunc) (relVec3 t a j)

/-- Standard-model evaluation of `relPrefixBitsTerm t k`. -/
@[simp] theorem evalRelTerm_relPrefixBits (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t k : RelPV1Term ctx) :
    evalRelTerm α ρ (relPrefixBitsTerm t k) =
      evalRelTerm α ρ t / 2 ^ (bitLen (evalRelTerm α ρ t) - evalRelTerm α ρ k) := by
  simp only [relPrefixBitsTerm, evalRelTerm, evalRelPV1_liftPure]
  have harg : (fun j => evalRelTerm α ρ (relVec2 t k j)) =
      vec2 (evalRelTerm α ρ t) (evalRelTerm α ρ k) := funext fun j => by
    dsimp only [relVec2, vec2]; split_ifs <;> rfl
  rw [harg, evalPV1Pure_prefixBitsFunc]; rfl

/-- Standard-model evaluation of `relAllOnesTerm t`. -/
@[simp] theorem evalRelTerm_relAllOnes (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relAllOnesTerm t) = 2 ^ (bitLen (evalRelTerm α ρ t) + 1) - 1 := by
  simp only [relAllOnesTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_allOnesFunc]

/-- Standard-model evaluation of `relMsbBitTerm t a j`. -/
@[simp] theorem evalRelTerm_relMsbBit (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t a j : RelPV1Term ctx) :
    evalRelTerm α ρ (relMsbBitTerm t a j) =
      (evalRelTerm α ρ a / 2 ^ (bitLen (evalRelTerm α ρ t) - evalRelTerm α ρ j)) % 2 := by
  simp only [relMsbBitTerm, evalRelTerm, evalRelPV1_liftPure]
  have harg : (fun q => evalRelTerm α ρ (relVec3 t a j q)) =
      vec3 (evalRelTerm α ρ t) (evalRelTerm α ρ a) (evalRelTerm α ρ j) := funext fun q => by
    dsimp only [relVec3, vec3]; split_ifs <;> rfl
  rw [harg, evalPV1Pure_msbBitFunc]; rfl

/-- Standard-model evaluation of `relMsbPrefixTerm t a j`. -/
@[simp] theorem evalRelTerm_relMsbPrefix (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t a j : RelPV1Term ctx) :
    evalRelTerm α ρ (relMsbPrefixTerm t a j) =
      evalRelTerm α ρ a / 2 ^ (bitLen (evalRelTerm α ρ t) - evalRelTerm α ρ j + 1) := by
  simp only [relMsbPrefixTerm, evalRelTerm, evalRelPV1_liftPure]
  have harg : (fun q => evalRelTerm α ρ (relVec3 t a j q)) =
      vec3 (evalRelTerm α ρ t) (evalRelTerm α ρ a) (evalRelTerm α ρ j) := funext fun q => by
    dsimp only [relVec3, vec3]; split_ifs <;> rfl
  rw [harg, evalPV1Pure_msbPrefixFunc]; rfl

/-- Standard-model evaluation of `relFlipMsbZeroTailTerm t a j`. -/
@[simp] theorem evalRelTerm_relFlipMsbZeroTail (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t a j : RelPV1Term ctx) :
    evalRelTerm α ρ (relFlipMsbZeroTailTerm t a j) =
      (2 * (evalRelTerm α ρ a / 2 ^ (bitLen (evalRelTerm α ρ t) - evalRelTerm α ρ j + 1)) + 1) *
        2 ^ (bitLen (evalRelTerm α ρ t) - evalRelTerm α ρ j) := by
  simp only [relFlipMsbZeroTailTerm, evalRelTerm, evalRelPV1_liftPure]
  have harg : (fun q => evalRelTerm α ρ (relVec3 t a j q)) =
      vec3 (evalRelTerm α ρ t) (evalRelTerm α ρ a) (evalRelTerm α ρ j) := funext fun q => by
    dsimp only [relVec3, vec3]; split_ifs <;> rfl
  rw [harg, evalPV1Pure_flipMsbZeroTailFunc]; rfl

/-- Lifted `HierBasicAx` binary-prefix and MSB-transcript identities over `RelPV1Term`, obtained by
substituting relativized terms into pure `HierBasicAx` axioms. -/
inductive RelHierBasicAx : (ctx : Nat) → RelBussForm ctx → Prop
  | ofPure {ctx₀ ctx : Nat} (σ : Fin ctx₀ → RelPV1Term ctx) {φ : BussForm ctx₀} :
      HierBasicAx ctx₀ φ → RelHierBasicAx ctx ((liftPureForm φ).subst σ)

/-- Unified quantifier-free (`Σ₀ᵇ(α)`) axiom bundle for arbitrary-level `RelLKBProof`, combining
`RelBasicAx`, `RelArithAx`, and `RelHierBasicAx`. -/
inductive RelHierAx : (ctx : Nat) → RelBussForm ctx → Prop
  | basic {ctx : Nat} {φ : RelBussForm ctx} : RelBasicAx ctx φ → RelHierAx ctx φ
  | arith {ctx : Nat} {φ : RelBussForm ctx} : RelArithAx ctx φ → RelHierAx ctx φ
  | hier {ctx : Nat} {φ : RelBussForm ctx} : RelHierBasicAx ctx φ → RelHierAx ctx φ

/-- Every `RelHierBasicAx` formula is sharply bounded (`IsRelSigma0b = true`). -/
theorem relHierBasicAx_isRelSigma0b {ctx : Nat} {φ : RelBussForm ctx}
    (h : RelHierBasicAx ctx φ) : IsRelSigma0b φ = true := by
  cases h with
  | ofPure σ hp =>
      rw [isRelSigma0b_subst, isRelSigma0b_liftPureForm]
      exact hierBasicAx_isSigma0b hp

/-- Every `RelHierAx` formula is sharply bounded (`IsRelSigma0b = true`). -/
theorem relHierAx_isRelSigma0b {ctx : Nat} {φ : RelBussForm ctx} (h : RelHierAx ctx φ) :
    IsRelSigma0b φ = true := by
  cases h with
  | basic h => exact relBasicAx_isRelSigma0b h
  | arith h => exact isRelSigma0b_of_isRelOpen (relArithAx_isRelOpen h)
  | hier h => exact relHierBasicAx_isRelSigma0b h

/-- Standard-model soundness of `RelHierBasicAx` across all oracles `α : Oracle`. -/
theorem relHierBasicAx_sound (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx}
    (h : RelHierBasicAx ctx φ) : RelSat α ρ φ := by
  cases h with
  | ofPure σ hp =>
      rw [relSat_subst, relSat_liftPureForm]
      exact hierBasicAx_sound _ hp

/-- Standard-model soundness of `RelHierAx` across all oracles `α : Oracle`. -/
theorem relHierAx_sound (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx}
    (h : RelHierAx ctx φ) : RelSat α ρ φ := by
  cases h with
  | basic h => exact (relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b h)).mp (relBasicAx_sound α ρ h)
  | arith h => exact relArithAx_sound α ρ h
  | hier h => exact relHierBasicAx_sound α ρ h

/-- Substitution stability of `RelHierBasicAx`. -/
theorem relHierBasicAx_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) {φ : RelBussForm c₁}
    (h : RelHierBasicAx c₁ φ) : RelHierBasicAx c₂ (φ.subst σ) := by
  cases h with
  | ofPure τ hp =>
      rw [relBussForm_subst_subst]
      exact .ofPure _ hp

/-- Substitution stability of `RelHierAx`. -/
theorem relHierAx_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) {φ : RelBussForm c₁}
    (h : RelHierAx c₁ φ) : RelHierAx c₂ (φ.subst σ) := by
  cases h with
  | basic h => exact .basic (.subst σ h)
  | arith h => exact .arith (.subst σ h)
  | hier h => exact .hier (relHierBasicAx_subst σ h)

/-- Renaming stability of `RelHierAx`. -/
theorem relHierAx_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) {φ : RelBussForm c₁}
    (h : RelHierAx c₁ φ) : RelHierAx c₂ (φ.rename r) := by
  rw [← relBussForm_subst_var r φ]
  exact relHierAx_subst _ h

/-- Helper lifting a pure `2`-variable `HierBasicAx` to arbitrary relativized terms. -/
private theorem relHier_ofPure2 {ctx : Nat} {φ : BussForm 2} (h : HierBasicAx 2 φ)
    (t₁ t₂ : RelPV1Term ctx) :
    RelHierAx ctx ((liftPureForm φ).subst (Fin.cases t₁ (fun _ => t₂))) :=
  .hier (.ofPure (Fin.cases t₁ (fun _ => t₂)) h)

/-- Lifted `prefixBits(t, 0) = 0` axiom in `RelHierAx`. -/
theorem relHier_prefixBitsZero {ctx : Nat} (t : RelPV1Term ctx) :
    RelHierAx ctx (.eq (relPrefixBitsTerm t relZeroTerm) relZeroTerm) := by
  let σ : Fin 1 → RelPV1Term ctx := Fin.cases t Fin.elim0
  have h := RelHierBasicAx.ofPure σ (.prefixBitsZero (.var 0))
  have heq : (liftPureForm (.eq (prefixBitsTerm (.var 0) zeroTerm) zeroTerm)).subst σ =
      .eq (relPrefixBitsTerm t relZeroTerm) relZeroTerm := by
    simp only [liftPureForm, RelBussForm.subst, relPrefixBitsTerm,
      prefixBitsTerm, zeroTerm, relZeroTerm, relVec2, vec2]
    refine congrArg₂ RelBussForm.eq ?_ (congrArg (RelPV1Term.app (RelPV1Func.zero 0))
      (funext fun i => Fin.elim0 i))
    refine congrArg (RelPV1Term.app (liftPureToRel prefixBitsFunc)) (funext fun j => ?_)
    cases j using Fin.cases with
    | zero => rfl
    | succ q =>
        rw [Subsingleton.elim q 0]
        change RelPV1Term.subst σ (liftPureTerm zeroTerm) = relZeroTerm
        simp only [zeroTerm, liftPureTerm, liftPureToRel, RelPV1Term.subst, relZeroTerm]
        exact congrArg (RelPV1Term.app (RelPV1Func.zero 0)) (funext fun i => Fin.elim0 i)
  rw [← heq]; exact .hier h

/-- Lifted `k + 1 ≤ |t| → prefixBits(t, k + 1) / 2 = prefixBits(t, k)` axiom in `RelHierAx`. -/
theorem relHier_prefixBitsStep {ctx : Nat} (t k : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.le (relSuccTerm k) (relBitLenTerm t))
      (.eq (relHalfTerm (relPrefixBitsTerm t (relSuccTerm k))) (relPrefixBitsTerm t k))) := by
  let σ : Fin 2 → RelPV1Term ctx := Fin.cases t (fun _ => k)
  have h := RelHierBasicAx.ofPure σ (.prefixBitsStep (.var 0) (.var 1))
  have heq : (liftPureForm (.impl (.le (BoundedArithmeticCollapseCore.succTerm (.var 1)) (bitLenTerm (.var 0)))
      (.eq (halfTerm (prefixBitsTerm (.var 0) (BoundedArithmeticCollapseCore.succTerm (.var 1))))
        (prefixBitsTerm (.var 0) (.var 1))))).subst σ =
      .impl (.le (relSuccTerm k) (relBitLenTerm t))
        (.eq (relHalfTerm (relPrefixBitsTerm t (relSuccTerm k))) (relPrefixBitsTerm t k)) := by
    simp only [liftPureForm, RelBussForm.subst, relSuccTerm, BoundedArithmeticCollapseCore.succTerm,
      relBitLenTerm, bitLenTerm, relHalfTerm, halfTerm, relPrefixBitsTerm, prefixBitsTerm,
      relVec2, vec2]
    refine congrArg₂ RelBussForm.impl
      (congrArg₂ RelBussForm.le ?_ ?_) (congrArg₂ RelBussForm.eq ?_ ?_)
    · refine congrArg (RelPV1Term.app (liftPureToRel succFunc)) (funext fun q => ?_)
      rw [Subsingleton.elim q 0]; rfl
    · refine congrArg (RelPV1Term.app (liftPureToRel bitLenFunc)) (funext fun q => ?_)
      rw [Subsingleton.elim q 0]; rfl
    · refine congrArg (RelPV1Term.app RelPV1Func.half) (funext fun q => ?_)
      rw [Subsingleton.elim q 0]
      refine congrArg (RelPV1Term.app (liftPureToRel prefixBitsFunc)) (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => rfl
      | succ r =>
          rw [Subsingleton.elim r 0]
          refine congrArg (RelPV1Term.app (liftPureToRel succFunc)) (funext fun q => ?_)
          rw [Subsingleton.elim q 0]; rfl
    · refine congrArg (RelPV1Term.app (liftPureToRel prefixBitsFunc)) (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => rfl
      | succ r => rw [Subsingleton.elim r 0]; rfl
  rw [← heq]; exact .hier h

/-- Lifted `prefixBits(t, |t|) = t` axiom in `RelHierAx`. -/
theorem relHier_prefixBitsSelf {ctx : Nat} (t : RelPV1Term ctx) :
    RelHierAx ctx (.eq (relPrefixBitsTerm t (relBitLenTerm t)) t) := by
  let σ : Fin 1 → RelPV1Term ctx := Fin.cases t Fin.elim0
  have h := RelHierBasicAx.ofPure σ (.prefixBitsSelf (.var 0))
  have heq : (liftPureForm (.eq (prefixBitsTerm (.var 0) (bitLenTerm (.var 0))) (.var 0))).subst σ =
      .eq (relPrefixBitsTerm t (relBitLenTerm t)) t := by
    simp only [liftPureForm, RelBussForm.subst, relPrefixBitsTerm,
      prefixBitsTerm, relBitLenTerm, bitLenTerm, relVec2, vec2]
    refine congrArg₂ RelBussForm.eq ?_ rfl
    refine congrArg (RelPV1Term.app (liftPureToRel prefixBitsFunc)) (funext fun j => ?_)
    cases j using Fin.cases with
    | zero => rfl
    | succ q =>
        rw [Subsingleton.elim q 0]
        refine congrArg (RelPV1Term.app (liftPureToRel bitLenFunc)) (funext fun r => ?_)
        rw [Subsingleton.elim r 0]; rfl
  rw [← heq]; exact .hier h

/-- Lifted `relPrefixBitsTerm` substitution rewrite. -/
@[simp] theorem relPrefixBitsTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t k : RelPV1Term ctx₁) :
    (relPrefixBitsTerm t k).subst σ = relPrefixBitsTerm (t.subst σ) (k.subst σ) := by
  simp only [relPrefixBitsTerm, RelPV1Term.subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Lifted `relAddTerm` substitution rewrite. -/
@[simp] theorem relAddTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relAddTerm a b).subst σ = relAddTerm (a.subst σ) (b.subst σ) := by
  simp only [relAddTerm, RelPV1Term.subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Lifted `relMinTerm` substitution rewrite. -/
@[simp] theorem relMinTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relMinTerm a b).subst σ = relMinTerm (a.subst σ) (b.subst σ) := by
  simp only [relMinTerm, RelPV1Term.subst]
  congr 1; funext j; cases j using Fin.cases with
  | zero =>
      dsimp only [relVec3, vec3, RelPV1Term.subst]
      refine congrArg (RelPV1Term.app RelPV1Func.leB) (funext fun q => ?_)
      dsimp only [relVec2, vec2]; split_ifs <;> rfl
  | succ j' => cases j' using Fin.cases <;> rfl

/-- Lifted `relHalvePowTerm` substitution rewrite. -/
@[simp] theorem relHalvePowTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t d : RelPV1Term ctx₁) :
    (relHalvePowTerm t d).subst σ = relHalvePowTerm (t.subst σ) (d.subst σ) := by
  simp only [relHalvePowTerm, RelPV1Term.subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Substitution rewrite for `relSuccTerm`. -/
@[simp] theorem relSuccTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) : (relSuccTerm t).subst σ = relSuccTerm (t.subst σ) := rfl

/-- Substitution rewrite for `relHalfTerm`. -/
@[simp] theorem relHalfTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) : (relHalfTerm t).subst σ = relHalfTerm (t.subst σ) := rfl

/-- Renaming rewrite for `relSuccTerm`. -/
@[simp] theorem relSuccTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) : (relSuccTerm t).rename r = relSuccTerm (t.rename r) := rfl

/-- Renaming rewrite for `relHalfTerm`. -/
@[simp] theorem relHalfTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) : (relHalfTerm t).rename r = relHalfTerm (t.rename r) := rfl

/-! ### Arbitrary-Level Free-Cut-Free Gentzen Sequent Calculus `RelLKBProof` -/

/-- Constructive (`Type`-valued) free-cut-free Gentzen sequent calculus `RelLKBProof mode fLvl indLvl Γ Δ`
for relativized Buss bounded arithmetic: `fLvl` bounds the syntactic complexity (`IsRelSigmaKb fLvl`)
of cut, axiom, and structural sequent formulas, `indLvl` bounds induction formulas (`IsRelSigmaKb indLvl`),
and `mode` selects `PIND` (`Sⁱ₂(α)`) vs. linear `IND` (`Tⁱ₂(α)`). -/
inductive RelLKBProof (mode : IndMode) (fLvl indLvl : Nat) :
    ∀ {ctx : Nat}, List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → IsRelSigmaKb fLvl φ = true → RelLKBProof mode fLvl indLvl Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      RelHierAx ctx φ → φ ∈ Δ → RelLKBProof mode fLvl indLvl Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} :
      .bot ∈ Γ → RelLKBProof mode fLvl indLvl Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} :
      .top ∈ Δ → RelLKBProof mode fLvl indLvl Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (RelBussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllRelSigmaKb fLvl Δ₁ →
      RelLKBProof mode fLvl indLvl Γ₁ Δ₁ → RelLKBProof mode fLvl indLvl Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (t : RelPV1Term ctx) :
      .eq t t ∈ Δ → RelLKBProof mode fLvl indLvl Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
      (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      IsRelSigmaKb fLvl φ = true →
      RelLKBProof mode fLvl indLvl
        (.eq t₁ t₂ :: φ.subst (relSubstOne t₁) :: Γ) (φ.subst (relSubstOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      IsRelLowerKb fLvl φ = true →
      RelLKBProof mode fLvl indLvl Γ (φ :: Δ) → RelLKBProof mode fLvl indLvl (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      IsRelLowerKb fLvl φ = true →
      RelLKBProof mode fLvl indLvl (φ :: Γ) Δ → RelLKBProof mode fLvl indLvl Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      RelLKBProof mode fLvl indLvl (φ :: ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      IsRelSigmaKb fLvl φ = true → IsRelSigmaKb fLvl ψ = true →
      RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      RelLKBProof mode fLvl indLvl Γ (φ :: ψ :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      IsRelLowerKb fLvl φ = true →
      RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
      RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      IsRelLowerKb fLvl φ = true →
      RelLKBProof mode fLvl indLvl (φ :: Γ) (ψ :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (A : RelBussForm ctx) :
      IsRelSigmaKb fLvl A = true →
      RelLKBProof mode fLvl indLvl Γ (A :: Δ) →
      RelLKBProof mode fLvl indLvl (A :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      1 ≤ fLvl →
      RelLKBProof mode fLvl indLvl
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      RelLKBProof mode fLvl indLvl (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      1 ≤ fLvl → AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.le u t :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne u) :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      2 ≤ fLvl → IsRelPiKb (fLvl - 1) φ = true → AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.le u t :: Δ) →
      RelLKBProof mode fLvl indLvl (φ.subst (relSubstOne u) :: Γ) Δ →
      RelLKBProof mode fLvl indLvl (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      2 ≤ fLvl → IsRelPiKb (fLvl - 1) φ = true → AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl
        (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      RelLKBProof mode fLvl indLvl Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      RelLKBProof mode fLvl indLvl
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      RelLKBProof mode fLvl indLvl (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.le u (relBitLenTerm t) :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne u) :: Δ) →
      RelLKBProof mode fLvl indLvl Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.le u (relBitLenTerm t) :: Δ) →
      RelLKBProof mode fLvl indLvl (φ.subst (relSubstOne u) :: Γ) Δ →
      RelLKBProof mode fLvl indLvl (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      IsRelSigmaKb fLvl φ = true → AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      RelLKBProof mode fLvl indLvl Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1))
      (t : RelPV1Term ctx) :
      mode = .pind → IsRelSigmaKb indLvl φ = true → AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelLKBProof mode fLvl indLvl
        (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne t) :: Δ)
  | ind {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1))
      (t : RelPV1Term ctx) :
      mode = .ind → IsRelSigmaKb indLvl φ = true → AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelLKBProof mode fLvl indLvl
        (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) →
      RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne t) :: Δ)

/-- Relativized Buss bounded arithmetic `Sⁱ₂(α)` at arbitrary level `i : Nat` (`Σⁱ_b(α)-PIND`). -/
abbrev S2iProof (i : Nat) {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Type :=
  RelLKBProof .pind i i Γ Δ

/-- Relativized Buss bounded arithmetic `Tⁱ₂(α)` at arbitrary level `i : Nat` (`Σⁱ_b(α)-IND`). -/
abbrev T2iProof (i : Nat) {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Type :=
  RelLKBProof .ind i i Γ Δ

/-- `Tⁱ₂(α)` over `Σ^{b}_{i+1}(α)` sequents (`Ti2ConservProof i`): permits `Σ^{b}_{i+1}(α)`
formulas in the sequent while restricting induction strictly to linear `Σ^b_i(α)-IND`. -/
abbrev Ti2ConservProof (i : Nat) {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Type :=
  RelLKBProof .ind (i + 1) i Γ Δ

/-- Full relativized Buss bounded arithmetic `S₂(α) = ⋃ᵢ Sⁱ₂(α)`. -/
def S2AlphaProof {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Type :=
  Σ i : Nat, S2iProof i Γ Δ

/-- Complexity monotonicity of `RelLKBProof` in both formula rank `f₁ ≤ f₂` and induction rank
`i₁ ≤ i₂`. -/
def relLKB_mono {mode : IndMode} {f₁ f₂ i₁ i₂ ctx : Nat} (hf : f₁ ≤ f₂) (hi : i₁ ≤ i₂) :
    {Γ Δ : List (RelBussForm ctx)} → RelLKBProof mode f₁ i₁ Γ Δ → RelLKBProof mode f₂ i₂ Γ Δ
  | _, _, .ax hΓ hΔ hs => .ax hΓ hΔ (isRelSigmaKb_mono hf hs)
  | _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, .botL h => .botL h
  | _, _, .topR h => .topR h
  | _, _, .weaken hΓ hΔ hΔ1 d =>
      .weaken hΓ hΔ (allRelSigmaKb_mono hf hΔ1) (relLKB_mono hf hi d)
  | _, _, .eqRefl t h => .eqRefl t h
  | _, _, .eqSubst t₁ t₂ φ hφ => .eqSubst t₁ t₂ φ (isRelSigmaKb_mono hf hφ)
  | _, _, .negL hφ d => .negL (isRelLowerKb_mono hf hφ) (relLKB_mono hf hi d)
  | _, _, .negR hφ d => .negR (isRelLowerKb_mono hf hφ) (relLKB_mono hf hi d)
  | _, _, .conjL d => .conjL (relLKB_mono hf hi d)
  | _, _, .conjR hΔ d₁ d₂ =>
      .conjR (allRelSigmaKb_mono hf hΔ) (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .disjL hφ hψ d₁ d₂ =>
      .disjL (isRelSigmaKb_mono hf hφ) (isRelSigmaKb_mono hf hψ)
        (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .disjR d => .disjR (relLKB_mono hf hi d)
  | _, _, .implL hφ d₁ d₂ =>
      .implL (isRelLowerKb_mono hf hφ) (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .implR hφ d => .implR (isRelLowerKb_mono hf hφ) (relLKB_mono hf hi d)
  | _, _, .cut A hA d₁ d₂ =>
      .cut A (isRelSigmaKb_mono hf hA) (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .exBL h1 d => .exBL (Nat.le_trans h1 hf) (relLKB_mono hf hi d)
  | _, _, .exBR u h1 hΔ d₁ d₂ =>
      .exBR u (Nat.le_trans h1 hf) (allRelSigmaKb_mono hf hΔ)
        (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .allBL u h2 hπ hΔ d₁ d₂ =>
      .allBL u (Nat.le_trans h2 hf) (isRelPiKb_mono (Nat.sub_le_sub_right hf 1) hπ)
        (allRelSigmaKb_mono hf hΔ) (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .allBR h2 hπ hΔ d =>
      .allBR (Nat.le_trans h2 hf) (isRelPiKb_mono (Nat.sub_le_sub_right hf 1) hπ)
        (allRelSigmaKb_mono hf hΔ) (relLKB_mono hf hi d)
  | _, _, .exSharpL d => .exSharpL (relLKB_mono hf hi d)
  | _, _, .exSharpR u hΔ d₁ d₂ =>
      .exSharpR u (allRelSigmaKb_mono hf hΔ) (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .allSharpL u hΔ d₁ d₂ =>
      .allSharpL u (allRelSigmaKb_mono hf hΔ) (relLKB_mono hf hi d₁) (relLKB_mono hf hi d₂)
  | _, _, .allSharpR hφ hΔ d =>
      .allSharpR (isRelSigmaKb_mono hf hφ) (allRelSigmaKb_mono hf hΔ) (relLKB_mono hf hi d)
  | _, _, .pind φ t hm hφ hΔ d₀ ds =>
      .pind φ t hm (isRelSigmaKb_mono hi hφ) (allRelSigmaKb_mono hf hΔ)
        (relLKB_mono hf hi d₀) (relLKB_mono hf hi ds)
  | _, _, .ind φ t hm hφ hΔ d₀ ds =>
      .ind φ t hm (isRelSigmaKb_mono hi hφ) (allRelSigmaKb_mono hf hΔ)
        (relLKB_mono hf hi d₀) (relLKB_mono hf hi ds)

/-- Lifting a `Tⁱ₂(α)` proof to `Ti2ConservProof i`. -/
def t2i_to_ti2Conserv {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : T2iProof i Γ Δ) :
    Ti2ConservProof i Γ Δ :=
  relLKB_mono (Nat.le_succ i) (Nat.le_refl i) π

private theorem allSat_map_rename_succ (α : Oracle) {ctx : Nat} (y : Nat) {ρ : Fin ctx → Nat}
    {Γ : List (RelBussForm ctx)} (h : AllSat α ρ Γ) :
    AllSat α (consEnv y ρ) (Γ.map (·.rename Fin.succ)) := by
  intro ψ hm
  rcases List.mem_map.mp hm with ⟨φ, hφ, rfl⟩
  exact (relSat_rename α Fin.succ (consEnv y ρ) φ).mpr (h φ hφ)

private theorem anySat_map_rename_succ (α : Oracle) {ctx : Nat} (y : Nat) {ρ : Fin ctx → Nat}
    {Δ : List (RelBussForm ctx)} (h : AnySat α (consEnv y ρ) (Δ.map (·.rename Fin.succ))) :
    AnySat α ρ Δ := by
  rcases h with ⟨ψ, hm, hs⟩
  rcases List.mem_map.mp hm with ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ, (relSat_rename α Fin.succ (consEnv y ρ) φ).mp hs⟩

private theorem relSat_em (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx) :
    RelSat α ρ φ ∨ ¬ RelSat α ρ φ :=
  @Decidable.em (RelSat α ρ φ) (decidableRelSat α ρ φ)

/-- Choice-free standard-model soundness of `RelLKBProof` across every oracle `α : Oracle`. -/
theorem relLKB_sound (α : Oracle) {mode : IndMode} {fLvl indLvl : Nat}
    {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : RelLKBProof mode fLvl indLvl Γ Δ) :
    ∀ (ρ : Fin ctx → Nat), AllSat α ρ Γ → AnySat α ρ Δ := by
  induction π with
  | ax hΓ hΔ _ => exact fun ρ hA => ⟨_, hΔ, hA _ hΓ⟩
  | basicAx hax hm => exact fun ρ _ => ⟨_, hm, relHierAx_sound α ρ hax⟩
  | botL hbot => exact fun ρ hA => False.elim (hA .bot hbot)
  | topR htop => exact fun _ _ => ⟨.top, htop, trivial⟩
  | weaken hΓ hΔ _ _ ih => exact fun ρ hA =>
      let ⟨δ, hδ, hs⟩ := ih ρ (fun γ hm => hA γ (hΓ γ hm))
      ⟨δ, hΔ δ hδ, hs⟩
  | eqRefl t hm => exact fun _ _ => ⟨.eq t t, hm, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hA
      have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ := hA (.eq t₁ t₂) List.mem_cons_self
      have h1 : RelSat α ρ (φ.subst (relSubstOne t₁)) :=
        hA _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨φ.subst (relSubstOne t₂), List.mem_cons_self, ?_⟩
      rw [relSat_substOne] at h1 ⊢
      rwa [← heq]
  | negL _ _ ih => exact fun ρ hA =>
      let hneg : ¬ RelSat α ρ _ := hA (.neg _) List.mem_cons_self
      let ⟨δ, hδ, hs⟩ := ih ρ (fun γ hm => hA γ (.tail _ hm))
      (List.mem_cons.mp hδ).elim (fun heq => False.elim (hneg (heq ▸ hs))) (fun h' => ⟨δ, h', hs⟩)
  | negR _ _ ih =>
      intro ρ hA
      rcases relSat_em α ρ _ with hp | hn
      · let ⟨δ, hδ, hs⟩ := ih ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (fun h => h ▸ hp) (fun h => hA γ h))
        exact ⟨δ, .tail _ hδ, hs⟩
      · exact ⟨.neg _, List.mem_cons_self, hn⟩
  | conjL _ ih =>
      intro ρ hA
      have hc : RelSat α ρ (.conj _ _) := hA (.conj _ _) List.mem_cons_self
      exact ih ρ (fun γ hm =>
        (List.mem_cons.mp hm).elim (fun h => h ▸ hc.1) (fun hm1 =>
          (List.mem_cons.mp hm1).elim (fun h => h ▸ hc.2) (fun h => hA γ (.tail _ h))))
  | conjR _ _ _ ih1 ih2 =>
      intro ρ hA
      rcases ih1 ρ hA with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁'
      · rcases ih2 ρ hA with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂'
        · exact ⟨_, List.mem_cons_self, hs₁, hs₂⟩
        · exact ⟨δ₂, .tail _ hδ₂', hs₂⟩
      · exact ⟨δ₁, .tail _ hδ₁', hs₁⟩
  | disjL _ _ _ _ ih1 ih2 =>
      intro ρ hA
      rcases hA (.disj _ _) List.mem_cons_self with h1 | h2
      · exact ih1 ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (fun h => h ▸ h1) (fun h => hA γ (.tail _ h)))
      · exact ih2 ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (fun h => h ▸ h2) (fun h => hA γ (.tail _ h)))
  | disjR _ ih =>
      intro ρ hA
      rcases ih ρ hA with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ1
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hδ1 with rfl | hδ2
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, .tail _ hδ2, hs⟩
  | implL _ _ _ ih1 ih2 =>
      intro ρ hA
      have himp := hA (.impl _ _) List.mem_cons_self
      rcases ih1 ρ (fun γ hm => hA γ (.tail _ hm)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ih2 ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (fun h => h ▸ himp hs) (fun h => hA γ (.tail _ h)))
      · exact ⟨δ, hδ', hs⟩
  | implR _ _ ih =>
      intro ρ hA
      rcases relSat_em α ρ _ with hp | hn
      · rcases ih ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (fun h => h ▸ hp) (fun h => hA γ h)) with ⟨δ, hδ, hs⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact ⟨_, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨δ, .tail _ hδ', hs⟩
      · exact ⟨_, List.mem_cons_self, fun h => False.elim (hn h)⟩
  | cut A _ _ _ ih1 ih2 =>
      intro ρ hA
      rcases ih1 ρ hA with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ih2 ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (fun h => h ▸ hs) (fun h => hA γ h))
      · exact ⟨δ, hδ', hs⟩
  | @exBL _ _ _ t φ _ _ ih =>
      intro ρ hA
      rcases hA (.exB t φ) List.mem_cons_self with ⟨y, hy, hφ⟩
      have hsub := ih (consEnv y ρ) (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · change y ≤ evalRelTerm α (consEnv y ρ) (t.rename Fin.succ)
          rw [evalRelTerm_weaken]; exact hy
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hφ
          · exact allSat_map_rename_succ α y (fun g hg => hA g (.tail _ hg)) γ hm2)
      exact anySat_map_rename_succ α y hsub
  | exBR u _ _ _ _ ih1 ih2 =>
      intro ρ hA
      rcases ih1 ρ hA with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁'
      · rcases ih2 ρ hA with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂'
        · exact ⟨_, List.mem_cons_self, evalRelTerm α ρ u, hs₁, (relSat_substOne α ρ u _).mp hs₂⟩
        · exact ⟨δ₂, .tail _ hδ₂', hs₂⟩
      · exact ⟨δ₁, .tail _ hδ₁', hs₁⟩
  | allBL u _ _ _ _ _ ih1 ih2 =>
      intro ρ hA
      have hall := hA (.allB _ _) List.mem_cons_self
      rcases ih1 ρ (fun γ hm => hA γ (.tail _ hm)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim
          (fun h => h ▸ (relSat_substOne α ρ u _).mpr (hall (evalRelTerm α ρ u) hs))
          (fun h => hA γ (.tail _ h)))
      · exact ⟨δ, hδ', hs⟩
  | @allBR _ _ _ t φ _ _ _ _ ih =>
      intro ρ hA
      rcases relSat_em α ρ (.allB t φ) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · have hf : relEvalFormBool α ρ (.allB t φ) = false := by
          cases hb : relEvalFormBool α ρ (.allB t φ) with
          | false => rfl
          | true => exact False.elim (hnot ((relEvalFormBool_iff_relSat α ρ (.allB t φ)).mp hb))
        simp only [relEvalFormBool, List.all_eq_false, List.mem_range] at hf
        rcases hf with ⟨y, hy, hfy⟩
        have hy_le : y ≤ evalRelTerm α ρ t := Nat.lt_succ_iff.mp hy
        have hny : ¬ RelSat α (consEnv y ρ) φ := fun hs =>
          hfy ((relEvalFormBool_iff_relSat α (consEnv y ρ) φ).mpr hs)
        have hsub := ih (consEnv y ρ) (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalRelTerm α (consEnv y ρ) (t.rename Fin.succ)
            rw [evalRelTerm_weaken]; exact hy_le
          · exact allSat_map_rename_succ α y hA γ hm')
        rcases hsub with ⟨δ, hδ, hs⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact False.elim (hny hs)
        · rcases anySat_map_rename_succ α y ⟨δ, hδ', hs⟩ with ⟨d', hd', hsd'⟩
          exact ⟨d', .tail _ hd', hsd'⟩
  | @exSharpL _ _ _ t φ _ ih =>
      intro ρ hA
      rcases hA (.exSharp t φ) List.mem_cons_self with ⟨y, hy, hφ⟩
      have hsub := ih (consEnv y ρ) (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (t.rename Fin.succ))
          rw [evalRelTerm_bitLen, evalRelTerm_weaken]; exact hy
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hφ
          · exact allSat_map_rename_succ α y (fun g hg => hA g (.tail _ hg)) γ hm2)
      exact anySat_map_rename_succ α y hsub
  | @exSharpR _ _ _ t _ u _ _ _ ih1 ih2 =>
      intro ρ hA
      rcases ih1 ρ hA with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁'
      · rcases ih2 ρ hA with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂'
        · have hs₁' : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
            change evalRelTerm α ρ u ≤ evalRelTerm α ρ (relBitLenTerm t) at hs₁
            rwa [evalRelTerm_bitLen] at hs₁
          exact ⟨_, List.mem_cons_self, evalRelTerm α ρ u, hs₁', (relSat_substOne α ρ u _).mp hs₂⟩
        · exact ⟨δ₂, .tail _ hδ₂', hs₂⟩
      · exact ⟨δ₁, .tail _ hδ₁', hs₁⟩
  | @allSharpL _ _ _ t _ u _ _ _ ih1 ih2 =>
      intro ρ hA
      have hall := hA (.allSharp _ _) List.mem_cons_self
      rcases ih1 ρ (fun γ hm => hA γ (.tail _ hm)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · have hs' : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
          change evalRelTerm α ρ u ≤ evalRelTerm α ρ (relBitLenTerm t) at hs
          rwa [evalRelTerm_bitLen] at hs
        exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim
          (fun h => h ▸ (relSat_substOne α ρ u _).mpr (hall (evalRelTerm α ρ u) hs'))
          (fun h => hA γ (.tail _ h)))
      · exact ⟨δ, hδ', hs⟩
  | @allSharpR _ _ _ t φ _ _ _ ih =>
      intro ρ hA
      rcases relSat_em α ρ (.allSharp t φ) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · have hf : relEvalFormBool α ρ (.allSharp t φ) = false := by
          cases hb : relEvalFormBool α ρ (.allSharp t φ) with
          | false => rfl
          | true => exact False.elim (hnot ((relEvalFormBool_iff_relSat α ρ (.allSharp t φ)).mp hb))
        simp only [relEvalFormBool, List.all_eq_false, List.mem_range] at hf
        rcases hf with ⟨y, hy, hfy⟩
        have hy_le : y ≤ bitLen (evalRelTerm α ρ t) := Nat.lt_succ_iff.mp hy
        have hny : ¬ RelSat α (consEnv y ρ) φ := fun hs =>
          hfy ((relEvalFormBool_iff_relSat α (consEnv y ρ) φ).mpr hs)
        have hsub := ih (consEnv y ρ) (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (t.rename Fin.succ))
            rw [evalRelTerm_bitLen, evalRelTerm_weaken]; exact hy_le
          · exact allSat_map_rename_succ α y hA γ hm')
        rcases hsub with ⟨δ, hδ, hs⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact False.elim (hny hs)
        · rcases anySat_map_rename_succ α y ⟨δ, hδ', hs⟩ with ⟨d', hd', hsd'⟩
          exact ⟨d', .tail _ hd', hsd'⟩
  | @pind _ Γ Δ φ t _ _ _ _ _ ih0 ihs =>
      intro ρ hA
      have hind : ∀ n : Nat,
          RelSat α (consEnv n ρ) φ ∨ ∃ δ ∈ Δ, RelSat α ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                rcases ih0 ρ hA with ⟨δ, hδ, hs⟩
                rcases List.mem_cons.mp hδ with rfl | hδ'
                · exact Or.inl ((relSat_substOne α ρ relZeroTerm φ).mp hs)
                · exact Or.inr ⟨δ, hδ', hs⟩
            | succ m =>
                rcases ih ((m + 1) / 2) (by omega) with hm | hex
                · have hsub := ihs (consEnv (m + 1) ρ) (fun γ hm' => by
                    rcases List.mem_cons.mp hm' with rfl | hm1
                    · exact (relSat_substZeroInPlace α (m + 1) ρ (relHalfTerm (.var 0)) φ).mpr hm
                    · exact allSat_map_rename_succ α (m + 1) hA γ hm1)
                  rcases hsub with ⟨δ, hδ, hs⟩
                  rcases List.mem_cons.mp hδ with rfl | hδ'
                  · exact Or.inl hs
                  · exact Or.inr (anySat_map_rename_succ α (m + 1) ⟨δ, hδ', hs⟩)
                · exact Or.inr hex
      rcases hind (evalRelTerm α ρ t) with hp | ⟨δ, hδ, hs⟩
      · exact ⟨_, List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hp⟩
      · exact ⟨δ, .tail _ hδ, hs⟩
  | @ind _ Γ Δ φ t _ _ _ _ _ ih0 ihs =>
      intro ρ hA
      have hind : ∀ n : Nat, n ≤ evalRelTerm α ρ t →
          RelSat α (consEnv n ρ) φ ∨ ∃ δ ∈ Δ, RelSat α ρ δ := by
        intro n hn
        induction n with
        | zero =>
            rcases ih0 ρ hA with ⟨δ, hδ, hs⟩
            rcases List.mem_cons.mp hδ with rfl | hδ'
            · exact Or.inl ((relSat_substOne α ρ relZeroTerm φ).mp hs)
            · exact Or.inr ⟨δ, hδ', hs⟩
        | succ m ih =>
            rcases ih (Nat.le_of_succ_le hn) with hm | hex
            · have hsub := ihs (consEnv m ρ) (fun γ hm' => by
                rcases List.mem_cons.mp hm' with rfl | hm1
                · exact hm
                · rcases List.mem_cons.mp hm1 with rfl | hm2
                  · change evalRelTerm α (consEnv m ρ) (relSuccTerm (.var 0)) ≤
                      evalRelTerm α (consEnv m ρ) (t.rename Fin.succ)
                    rw [evalRelTerm_succ, evalRelTerm_weaken]; exact hn
                  · exact allSat_map_rename_succ α m hA γ hm2)
              rcases hsub with ⟨δ, hδ, hs⟩
              rcases List.mem_cons.mp hδ with rfl | hδ'
              · have hs' := (relSat_substZeroInPlace α m ρ (relSuccTerm (.var 0)) φ).mp hs
                rw [evalRelTerm_succ] at hs'; exact Or.inl hs'
              · exact Or.inr (anySat_map_rename_succ α m ⟨δ, hδ', hs⟩)
            · exact Or.inr hex
      rcases hind (evalRelTerm α ρ t) (Nat.le_refl _) with hp | ⟨δ, hδ, hs⟩
      · exact ⟨_, List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hp⟩
      · exact ⟨δ, .tail _ hδ, hs⟩

/-- Standard-model soundness of `Sⁱ₂(α)` across all oracles `α`. -/
theorem s2i_sound (α : Oracle) {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : S2iProof i Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat α ρ Γ) : AnySat α ρ Δ :=
  relLKB_sound α π ρ hΓ

/-- Standard-model soundness of `Tⁱ₂(α)` across all oracles `α`. -/
theorem t2i_sound (α : Oracle) {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : T2iProof i Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat α ρ Γ) : AnySat α ρ Δ :=
  relLKB_sound α π ρ hΓ

/-- Standard-model soundness of `Ti2ConservProof i` across all oracles `α`. -/
theorem ti2Conserv_sound (α : Oracle) {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : Ti2ConservProof i Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat α ρ Γ) : AnySat α ρ Δ :=
  relLKB_sound α π ρ hΓ

/-- Standard-model soundness of `S₂(α)` across all oracles `α`. -/
theorem s2Alpha_sound (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : S2AlphaProof Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat α ρ Γ) : AnySat α ρ Δ :=
  s2i_sound α π.2 ρ hΓ

private theorem allRelSigmaKb_map_subst {i c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    {Δ : List (RelBussForm c₁)} (h : AllRelSigmaKb i Δ) :
    AllRelSigmaKb i (Δ.map (·.subst σ)) := by
  intro ψ hm; rcases List.mem_map.mp hm with ⟨φ, hφ, rfl⟩
  rw [isRelSigmaKb_subst]; exact h φ hφ

private theorem map_weaken_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (L : List (RelBussForm c₁)) :
    (L.map (·.rename Fin.succ)).map (·.subst (liftRelSubst σ)) =
      (L.map (·.subst σ)).map (·.rename Fin.succ) := by
  induction L with
  | nil => rfl
  | cons φ L' ih =>
      simp only [List.map_cons, ih]
      congr 1
      rw [relBussForm_subst_rename, relBussForm_rename_subst]; rfl

/-- Simultaneous term substitution admissibility on `RelLKBProof`. -/
def relLKB_subst {mode : IndMode} {fLvl indLvl : Nat} :
    ∀ {c₁ c₂ : Nat} {Γ Δ : List (RelBussForm c₁)},
      RelLKBProof mode fLvl indLvl Γ Δ → (σ : Fin c₁ → RelPV1Term c₂) →
      RelLKBProof mode fLvl indLvl (Γ.map (·.subst σ)) (Δ.map (·.subst σ))
  | _, _, _, _, .ax hΓ hΔ hs, σ =>
      .ax (List.mem_map_of_mem hΓ) (List.mem_map_of_mem hΔ) (by rw [isRelSigmaKb_subst]; exact hs)
  | _, _, _, _, .basicAx hax hm, σ =>
      .basicAx (relHierAx_subst σ hax) (List.mem_map_of_mem hm)
  | _, _, _, _, .botL h, σ => .botL (List.mem_map_of_mem h)
  | _, _, _, _, .topR h, σ => .topR (List.mem_map_of_mem h)
  | _, _, _, _, .weaken hΓ hΔ hΔ1 d, σ =>
      .weaken
        (fun γ hm => by
          rcases List.mem_map.mp hm with ⟨γ₀, hγ₀, rfl⟩; exact List.mem_map_of_mem (hΓ _ hγ₀))
        (fun δ hm => by
          rcases List.mem_map.mp hm with ⟨δ₀, hδ₀, rfl⟩; exact List.mem_map_of_mem (hΔ _ hδ₀))
        (allRelSigmaKb_map_subst σ hΔ1) (relLKB_subst d σ)
  | _, _, _, _, .eqRefl t hm, σ => .eqRefl (t.subst σ) (List.mem_map_of_mem hm)
  | _, _, _, _, .eqSubst t₁ t₂ φ hφ, σ => by
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst]
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftRelSubst σ))
        (by rw [isRelSigmaKb_subst]; exact hφ)
  | _, _, _, _, .negL hφ d, σ =>
      .negL (by rw [isRelLowerKb_subst]; exact hφ) (relLKB_subst d σ)
  | _, _, _, _, .negR hφ d, σ =>
      .negR (by rw [isRelLowerKb_subst]; exact hφ) (relLKB_subst d σ)
  | _, _, _, _, .conjL d, σ => .conjL (relLKB_subst d σ)
  | _, _, _, _, .conjR hΔ d₁ d₂, σ =>
      .conjR (allRelSigmaKb_map_subst σ hΔ) (relLKB_subst d₁ σ) (relLKB_subst d₂ σ)
  | _, _, _, _, .disjL hφ hψ d₁ d₂, σ =>
      .disjL (by rw [isRelSigmaKb_subst]; exact hφ) (by rw [isRelSigmaKb_subst]; exact hψ)
        (relLKB_subst d₁ σ) (relLKB_subst d₂ σ)
  | _, _, _, _, .disjR d, σ => .disjR (relLKB_subst d σ)
  | _, _, _, _, .implL hφ d₁ d₂, σ =>
      .implL (by rw [isRelLowerKb_subst]; exact hφ) (relLKB_subst d₁ σ) (relLKB_subst d₂ σ)
  | _, _, _, _, .implR hφ d, σ =>
      .implR (by rw [isRelLowerKb_subst]; exact hφ) (relLKB_subst d σ)
  | _, _, _, _, .cut A hA d₁ d₂, σ =>
      .cut (A.subst σ) (by rw [isRelSigmaKb_subst]; exact hA) (relLKB_subst d₁ σ) (relLKB_subst d₂ σ)
  | _, _, _, _, @RelLKBProof.exBL _ _ _ _ Γ Δ t φ h1 d, σ => by
      have ds := relLKB_subst d (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename, relPV1Term_rename_subst]; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_weaken_subst] at ds
      exact .exBL h1 ds
  | _, _, _, _, .exBR u h1 hΔ d₁ d₂, σ => by
      have ds₁ := relLKB_subst d₁ σ
      have ds₂ := relLKB_subst d₂ σ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst] at ds₁ ds₂
      exact .exBR (u.subst σ) h1 (allRelSigmaKb_map_subst σ hΔ) ds₁ ds₂
  | _, _, _, _, .allBL u h2 hπ hΔ d₁ d₂, σ => by
      have ds₁ := relLKB_subst d₁ σ
      have ds₂ := relLKB_subst d₂ σ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst] at ds₁ ds₂
      exact .allBL (u.subst σ) h2 (by rw [isRelPiKb_subst]; exact hπ)
        (allRelSigmaKb_map_subst σ hΔ) ds₁ ds₂
  | _, _, _, _, @RelLKBProof.allBR _ _ _ _ Γ Δ t φ h2 hπ hΔ d, σ => by
      have ds := relLKB_subst d (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename, relPV1Term_rename_subst]; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_weaken_subst] at ds
      exact .allBR h2 (by rw [isRelPiKb_subst]; exact hπ) (allRelSigmaKb_map_subst σ hΔ) ds
  | _, _, _, _, @RelLKBProof.exSharpL _ _ _ _ Γ Δ t φ d, σ => by
      have ds := relLKB_subst d (liftRelSubst σ)
      have ht : (relBitLenTerm (t.rename Fin.succ)).subst (liftRelSubst σ) =
          relBitLenTerm ((t.subst σ).rename Fin.succ) := by
        rw [relBitLenTerm_subst, relPV1Term_subst_rename, relPV1Term_rename_subst]; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_weaken_subst] at ds
      exact .exSharpL ds
  | _, _, _, _, .exSharpR u hΔ d₁ d₂, σ => by
      have ds₁ := relLKB_subst d₁ σ
      have ds₂ := relLKB_subst d₂ σ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst] at ds₁ ds₂
      exact .exSharpR (u.subst σ) (allRelSigmaKb_map_subst σ hΔ) ds₁ ds₂
  | _, _, _, _, .allSharpL u hΔ d₁ d₂, σ => by
      have ds₁ := relLKB_subst d₁ σ
      have ds₂ := relLKB_subst d₂ σ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst] at ds₁ ds₂
      exact .allSharpL (u.subst σ) (allRelSigmaKb_map_subst σ hΔ) ds₁ ds₂
  | _, _, _, _, @RelLKBProof.allSharpR _ _ _ _ Γ Δ t φ hφ hΔ d, σ => by
      have ds := relLKB_subst d (liftRelSubst σ)
      have ht : (relBitLenTerm (t.rename Fin.succ)).subst (liftRelSubst σ) =
          relBitLenTerm ((t.subst σ).rename Fin.succ) := by
        rw [relBitLenTerm_subst, relPV1Term_subst_rename, relPV1Term_rename_subst]; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_weaken_subst] at ds
      exact .allSharpR (by rw [isRelSigmaKb_subst]; exact hφ) (allRelSigmaKb_map_subst σ hΔ) ds
  | _, _, _, _, @RelLKBProof.pind _ _ _ _ Γ Δ φ t hm hφ hΔ d₀ ds, σ => by
      have d₀' := relLKB_subst d₀ σ
      have ds' := relLKB_subst ds (liftRelSubst σ)
      simp only [List.map_cons, relBussForm_substOne_subst, relZeroTerm_subst,
        relBussForm_substZeroInPlace_subst, relHalfTerm_subst, map_weaken_subst] at d₀' ds'
      rw [List.map_cons, relBussForm_substOne_subst]
      exact .pind (φ.subst (liftRelSubst σ)) (t.subst σ) hm
        (by rw [isRelSigmaKb_subst]; exact hφ) (allRelSigmaKb_map_subst σ hΔ) d₀' ds'
  | _, _, _, _, @RelLKBProof.ind _ _ _ _ Γ Δ φ t hm hφ hΔ d₀ ds, σ => by
      have d₀' := relLKB_subst d₀ σ
      have ds' := relLKB_subst ds (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename, relPV1Term_rename_subst]; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBussForm_substOne_subst, relZeroTerm_subst, relSuccTerm_subst, ht,
        relBussForm_substZeroInPlace_subst, map_weaken_subst] at d₀' ds'
      rw [List.map_cons, relBussForm_substOne_subst]
      exact .ind (φ.subst (liftRelSubst σ)) (t.subst σ) hm
        (by rw [isRelSigmaKb_subst]; exact hφ) (allRelSigmaKb_map_subst σ hΔ) d₀' ds'

/-- Variable renaming admissibility on `RelLKBProof`. -/
def relLKB_rename {mode : IndMode} {fLvl indLvl c₁ c₂ : Nat}
    {Γ Δ : List (RelBussForm c₁)} (π : RelLKBProof mode fLvl indLvl Γ Δ) (r : Fin c₁ → Fin c₂) :
    RelLKBProof mode fLvl indLvl (Γ.map (·.rename r)) (Δ.map (·.rename r)) := by
  have hL : ∀ L : List (RelBussForm c₁),
      L.map (·.rename r) = L.map (·.subst (fun i => .var (r i))) := fun L => by
    induction L with
    | nil => rfl
    | cons φ L' ih => simp [List.map_cons, ih, relBussForm_subst_var]
  rw [hL Γ, hL Δ]; exact relLKB_subst π _

/-! ### Derived Structural, Congruence, & Implication Rules on `RelLKBProof` -/

/-- Structural left weakening helper on `RelLKBProof`. -/
def relLKB_weakenL {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm ctx) (hΔ : AllRelSigmaKb fLvl Δ) (π : RelLKBProof mode fLvl indLvl Γ Δ) :
    RelLKBProof mode fLvl indLvl (φ :: Γ) Δ :=
  .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) hΔ π

/-- Structural right weakening helper on `RelLKBProof`. -/
def relLKB_weakenR {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm ctx) (hΔ : AllRelSigmaKb fLvl Δ) (π : RelLKBProof mode fLvl indLvl Γ Δ) :
    RelLKBProof mode fLvl indLvl Γ (φ :: Δ) :=
  .weaken (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hΔ π

/-- Helper: `AllRelSigmaKb fLvl (φ :: Δ)` from components. -/
private theorem allRelSigmaKb_cons {i ctx : Nat} {φ : RelBussForm ctx} {Δ : List (RelBussForm ctx)}
    (hφ : IsRelSigmaKb i φ = true) (hΔ : AllRelSigmaKb i Δ) : AllRelSigmaKb i (φ :: Δ) :=
  fun _ hm => (List.mem_cons.mp hm).elim (· ▸ hφ) (hΔ _)

/-- Helper: `AllRelSigmaKb fLvl` for singleton/cons from `IsRelSigma0b`. -/
private theorem isRelSigmaKb_substOne {i ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (hφ : IsRelSigmaKb i φ = true) : IsRelSigmaKb i (φ.subst (relSubstOne t)) = true := by
  rw [isRelSigmaKb_subst]; exact hφ

/-- Derived right-hand equality substitution rule using `cut` and `eqSubst`. -/
def relLKB_cutEqSubstR {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1))
    (hφ : IsRelSigmaKb fLvl φ = true)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq t₁ t₂ :: Δ))
    (hφ1 : RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne t₁) :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (φ.subst (relSubstOne t₂) :: Δ) := by
  have h1 : IsRelSigmaKb fLvl (φ.subst (relSubstOne t₁)) = true := isRelSigmaKb_substOne hφ
  have h2 : IsRelSigmaKb fLvl (φ.subst (relSubstOne t₂)) = true := isRelSigmaKb_substOne hφ
  apply RelLKBProof.cut (.eq t₁ t₂) (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
  · exact .weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (allRelSigmaKb_cons (isRelSigmaKb_of_isRelSigma0b fLvl rfl) hΔ) heq
  · apply RelLKBProof.cut (φ.subst (relSubstOne t₁)) h1
    · exact .weaken (fun _ h => List.mem_cons_of_mem _ h)
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (allRelSigmaKb_cons h1 hΔ) hφ1
    · exact .weaken
        (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          (fun h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
            (fun h' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))))
        (fun _ h => h)
        (allRelSigmaKb_cons h2 hΔ) (.eqSubst t₁ t₂ φ hφ)

/-- Derived symmetry of equality on `RelLKBProof`. -/
def relLKB_eqSymm {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (t₁ t₂ : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq t₁ t₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq t₂ t₁ :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (.var 0) (t₁.rename Fin.succ)
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .eq u t₁ := fun u => by
    simp only [ψ, RelBussForm.subst, relSubstOne, Fin.cases_zero]
    congr 1; rw [relPV1Term_subst_rename]; exact relPV1Term_subst_id t₁
  have hres := relLKB_cutEqSubstR hΔ t₁ t₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub t₁]; exact .eqRefl t₁ List.mem_cons_self)
  rwa [hsub t₂] at hres

/-- Derived transitivity of equality on `RelLKBProof`. -/
def relLKB_eqTrans {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (t₁ t₂ t₃ : RelPV1Term ctx)
    (h12 : RelLKBProof mode fLvl indLvl Γ (.eq t₁ t₂ :: Δ))
    (h23 : RelLKBProof mode fLvl indLvl Γ (.eq t₂ t₃ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq t₁ t₃ :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (t₁.rename Fin.succ) (.var 0)
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .eq t₁ u := fun u => by
    simp only [ψ, RelBussForm.subst, relSubstOne, Fin.cases_zero]
    congr 1; rw [relPV1Term_subst_rename]; exact relPV1Term_subst_id t₁
  have hres := relLKB_cutEqSubstR hΔ t₂ t₃ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) h23
    (by rw [hsub t₂]; exact h12)
  rwa [hsub t₃] at hres

/-- Modus ponens against an axiom implication `A → B` where `A, B ∈ Σ₀ᵇ(α)`. -/
def relLKB_mpSigma0b {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) {A B : RelBussForm ctx}
    (hA0 : IsRelSigma0b A = true) (hB0 : IsRelSigma0b B = true)
    (hImp : RelLKBProof mode fLvl indLvl Γ (.impl A B :: Δ))
    (hA : RelLKBProof mode fLvl indLvl Γ (A :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (B :: Δ) := by
  have hAk : IsRelSigmaKb fLvl A = true := isRelSigmaKb_of_isRelSigma0b fLvl hA0
  have hBk : IsRelSigmaKb fLvl B = true := isRelSigmaKb_of_isRelSigma0b fLvl hB0
  have hI0 : IsRelSigma0b (.impl A B) = true := Bool.and_eq_true _ _ |>.mpr ⟨hA0, hB0⟩
  have hIk : IsRelSigmaKb fLvl (.impl A B) = true := isRelSigmaKb_of_isRelSigma0b fLvl hI0
  apply RelLKBProof.cut (.impl A B) hIk
  · exact .weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (allRelSigmaKb_cons hIk hΔ) hImp
  · apply RelLKBProof.implL (isRelLowerKb_of_isRelSigma0b fLvl hA0)
    · exact .weaken (fun _ h => h)
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (allRelSigmaKb_cons hAk hΔ) hA
    · exact .ax List.mem_cons_self List.mem_cons_self hBk

/-- Modus ponens from a `RelHierAx` implication `A → B`. -/
def relLKB_hierImpl {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) {A B : RelBussForm ctx}
    (hax : RelHierAx ctx (.impl A B))
    (hA : RelLKBProof mode fLvl indLvl Γ (A :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (B :: Δ) := by
  have h0 := relHierAx_isRelSigma0b hax
  simp only [IsRelSigma0b, Bool.and_eq_true] at h0
  exact relLKB_mpSigma0b hΔ h0.1 h0.2 (.basicAx hax List.mem_cons_self) hA

/-- Derived `a ≤ b ∧ b ≤ c ⇒ a ≤ c` from `RelBasicAx.leTrans`. -/
def relLKB_leTrans {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b c : RelPV1Term ctx)
    (h1 : RelLKBProof mode fLvl indLvl Γ (.le a b :: Δ))
    (h2 : RelLKBProof mode fLvl indLvl Γ (.le b c :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.le a c :: Δ) :=
  relLKB_hierImpl hΔ (.basic (.leTrans a b c)) (.conjR hΔ h1 h2)

/-- Derived `a ≤ b ∧ b ≤ a ⇒ a = b` from `RelBasicAx.leAntisym`. -/
def relLKB_leAntisym {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b : RelPV1Term ctx)
    (h1 : RelLKBProof mode fLvl indLvl Γ (.le a b :: Δ))
    (h2 : RelLKBProof mode fLvl indLvl Γ (.le b a :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq a b :: Δ) :=
  relLKB_hierImpl hΔ (.basic (.leAntisym a b)) (.conjR hΔ h1 h2)

@[simp] private theorem relPV1Term_substOne_rename {ctx : Nat} (t u : RelPV1Term ctx) :
    (t.rename Fin.succ).subst (relSubstOne u) = t := by
  rw [relPV1Term_subst_rename]
  have h : (fun i => relSubstOne u (Fin.succ i)) = RelPV1Term.var := rfl
  rw [h, relPV1Term_subst_id]

@[simp] private theorem relPV1Term_substZeroInPlace_weaken {ctx : Nat}
    (t : RelPV1Term ctx) (u : RelPV1Term (ctx + 1)) :
    (t.rename Fin.succ).subst (relSubstZeroInPlace u) = t.rename Fin.succ := by
  rw [relPV1Term_subst_rename]
  have h : (fun i => relSubstZeroInPlace u (Fin.succ i)) = fun i => .var (Fin.succ i) := rfl
  rw [h, relPV1Term_subst_var]

@[simp] private theorem relBussForm_substZeroInPlace_weaken {ctx : Nat}
    (φ : RelBussForm ctx) (u : RelPV1Term (ctx + 1)) :
    (φ.rename Fin.succ).subst (relSubstZeroInPlace u) = φ.rename Fin.succ := by
  rw [relBussForm_subst_rename]
  have h : (fun i => relSubstZeroInPlace u (Fin.succ i)) = fun i => .var (Fin.succ i) := rfl
  rw [h, relBussForm_subst_var]

private theorem relPV1Term_subst_rename_eq {a b c : Nat} (r : Fin a → Fin b)
    (σ : Fin b → RelPV1Term c) (r' : Fin a → Fin c)
    (h : ∀ i, σ (r i) = .var (r' i)) (t : RelPV1Term a) :
    (t.rename r).subst σ = t.rename r' := by
  rw [relPV1Term_subst_rename,
    show (fun i => σ (r i)) = fun i => .var (r' i) from funext h,
    relPV1Term_subst_var]

private theorem relBussForm_subst_rename_eq {a b c : Nat} (r : Fin a → Fin b)
    (σ : Fin b → RelPV1Term c) (r' : Fin a → Fin c)
    (h : ∀ i, σ (r i) = .var (r' i)) (φ : RelBussForm a) :
    (φ.rename r).subst σ = φ.rename r' := by
  rw [relBussForm_subst_rename,
    show (fun i => σ (r i)) = fun i => .var (r' i) from funext h,
    relBussForm_subst_var]

@[simp] private theorem relZeroTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relZeroTerm : RelPV1Term c₁).rename r = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.rename]
  exact congrArg (RelPV1Term.app (RelPV1Func.zero 0)) (funext fun i => Fin.elim0 i)

private theorem allRelSigmaKb_nil (i ctx : Nat) :
    AllRelSigmaKb i ([] : List (RelBussForm ctx)) :=
  fun _ h => by cases h

/-- Derived contradiction from `Γ ⇒ φ :: Δ` and `.neg φ ∈ Γ` whenever `φ` lies in both `Σ_{fLvl}` and `Lower_{fLvl}`. -/
def relLKB_contradict {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm ctx) (hφ : IsRelSigmaKb fLvl φ = true) (hLow : IsRelLowerKb fLvl φ = true)
    (hPos : RelLKBProof mode fLvl indLvl Γ (φ :: Δ)) (hNeg : .neg φ ∈ Γ) :
    RelLKBProof mode fLvl indLvl Γ Δ := by
  apply RelLKBProof.cut φ hφ hPos
  exact .weaken (Γ₁ := [.neg φ, φ]) (Δ₁ := []) (Δ₂ := Δ)
    (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_of_mem _ hNeg)
      (fun hm' => (List.mem_cons.mp hm').elim (· ▸ List.mem_cons_self) (fun hm'' => absurd hm'' (by simp))))
    (fun _ hh => absurd hh (by simp)) (allRelSigmaKb_nil fLvl ctx)
    (RelLKBProof.negL hLow (.ax (Γ := [φ]) (Δ := [φ]) List.mem_cons_self List.mem_cons_self hφ))

/-- Contradiction specialization at `fLvl = i + 1` from `IsRelSigmaKb i φ = true`. -/
def relLKB_contradict_succ {mode : IndMode} {i indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm ctx) (hφ : IsRelSigmaKb i φ = true)
    (hPos : RelLKBProof mode (i + 1) indLvl Γ (φ :: Δ)) (hNeg : .neg φ ∈ Γ) :
    RelLKBProof mode (i + 1) indLvl Γ Δ :=
  relLKB_contradict φ (isRelSigmaKb_step hφ) (isRelLowerKb_succ_of_isRelSigmaKb hφ) hPos hNeg

/-- Congruence in the right argument of `relAddTerm`. -/
private def relLKB_addCongrR {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a b₁ b₂ : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq b₁ b₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relAddTerm a b₁) (relAddTerm a b₂) :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (relAddTerm (a.rename Fin.succ) (b₁.rename Fin.succ))
    (relAddTerm (a.rename Fin.succ) (.var 0))
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .eq (relAddTerm a b₁) (relAddTerm a u) :=
    fun u => by
      simp only [ψ, RelBussForm.subst, relAddTerm_subst, relPV1Term_substOne_rename]; rfl
  have hres := relLKB_cutEqSubstR hΔ b₁ b₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub b₁]; exact .eqRefl _ List.mem_cons_self)
  rwa [hsub b₂] at hres

/-- Congruence in the left argument of `relAddTerm`. -/
private def relLKB_addCongrL {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a₁ a₂ b : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq a₁ a₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relAddTerm a₁ b) (relAddTerm a₂ b) :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (relAddTerm (a₁.rename Fin.succ) (b.rename Fin.succ))
    (relAddTerm (.var 0) (b.rename Fin.succ))
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .eq (relAddTerm a₁ b) (relAddTerm u b) :=
    fun u => by
      simp only [ψ, RelBussForm.subst, relAddTerm_subst, relPV1Term_substOne_rename]; rfl
  have hres := relLKB_cutEqSubstR hΔ a₁ a₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub a₁]; exact .eqRefl _ List.mem_cons_self)
  rwa [hsub a₂] at hres

/-- Congruence in the right argument of `relMinTerm`. -/
private def relLKB_minCongrR {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a b₁ b₂ : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq b₁ b₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relMinTerm a b₁) (relMinTerm a b₂) :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (relMinTerm (a.rename Fin.succ) (b₁.rename Fin.succ))
    (relMinTerm (a.rename Fin.succ) (.var 0))
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .eq (relMinTerm a b₁) (relMinTerm a u) :=
    fun u => by
      simp only [ψ, RelBussForm.subst, relMinTerm_subst, relPV1Term_substOne_rename]; rfl
  have hres := relLKB_cutEqSubstR hΔ b₁ b₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub b₁]; exact .eqRefl _ List.mem_cons_self)
  rwa [hsub b₂] at hres

/-- Congruence of unary `relHalfTerm` on `RelLKBProof`. -/
private def relLKB_halfCongr {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a₁ a₂ : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq a₁ a₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relHalfTerm a₁) (relHalfTerm a₂) :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (relHalfTerm (a₁.rename Fin.succ)) (relHalfTerm (.var 0))
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .eq (relHalfTerm a₁) (relHalfTerm u) :=
    fun u => by
      simp only [ψ, RelBussForm.subst, relHalfTerm_subst, relPV1Term_substOne_rename]; rfl
  have hres := relLKB_cutEqSubstR hΔ a₁ a₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub a₁]; exact .eqRefl _ List.mem_cons_self)
  rwa [hsub a₂] at hres

/-- Congruence in the right argument of `relHalvePowTerm`. -/
private def relLKB_halvePowCongrR {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (t d₁ d₂ : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq d₁ d₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relHalvePowTerm t d₁) (relHalvePowTerm t d₂) :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (relHalvePowTerm (t.rename Fin.succ) (d₁.rename Fin.succ))
    (relHalvePowTerm (t.rename Fin.succ) (.var 0))
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) =
      .eq (relHalvePowTerm t d₁) (relHalvePowTerm t u) := fun u => by
    simp only [ψ, RelBussForm.subst, relHalvePowTerm_subst, relPV1Term_substOne_rename]; rfl
  have hres := relLKB_cutEqSubstR hΔ d₁ d₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub d₁]; exact .eqRefl _ List.mem_cons_self)
  rwa [hsub d₂] at hres

/-- Derived `t ≤ relSuccTerm t` in `RelLKBProof`. -/
private def relLKB_leSuccSelf {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) (t : RelPV1Term ctx) :
    RelLKBProof mode fLvl indLvl Γ (.le t (relSuccTerm t) :: Δ) :=
  relLKB_hierImpl hΔ (.basic (.leOfLePredSucc t t)) (.basicAx (.basic (.leRefl t)) List.mem_cons_self)

/-- Derived `relHalfTerm relZeroTerm = relZeroTerm` in `RelLKBProof`. -/
private def relLKB_halfZero {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relHalfTerm relZeroTerm) relZeroTerm :: Δ) :=
  relLKB_leAntisym hΔ (relHalfTerm relZeroTerm) relZeroTerm
    (.basicAx (.basic (.halfLe relZeroTerm)) List.mem_cons_self)
    (.basicAx (.basic (.leZero (relHalfTerm relZeroTerm))) List.mem_cons_self)

/-- Derived `.neg (.eq d relZeroTerm) ∈ Γ ⊢ .le relOneTerm d :: Δ` in `RelLKBProof`. -/
private def relLKB_neZeroToOneLe {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) (d : RelPV1Term ctx)
    (hne : .neg (.eq d relZeroTerm) ∈ Γ) :
    RelLKBProof mode fLvl indLvl Γ (.le relOneTerm d :: Δ) := by
  have hneg0 : RelLKBProof mode fLvl indLvl Γ (.neg (.eq relZeroTerm d) :: Δ) := by
    apply RelLKBProof.negR (isRelLowerKb_of_isRelSigma0b fLvl rfl)
    have hsym : RelLKBProof mode fLvl indLvl (.eq relZeroTerm d :: Γ) (.eq d relZeroTerm :: Δ) :=
      relLKB_eqSymm hΔ relZeroTerm d
        (.ax (Γ := .eq relZeroTerm d :: Γ) (Δ := .eq relZeroTerm d :: Δ)
          List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
    exact relLKB_contradict (.eq d relZeroTerm) (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
      (isRelLowerKb_of_isRelSigma0b fLvl rfl) hsym (List.mem_cons_of_mem _ hne)
  have hsuccLe : RelLKBProof mode fLvl indLvl Γ (.le (relSuccTerm relZeroTerm) d :: Δ) :=
    relLKB_hierImpl hΔ (.basic (.ltToSuccLe relZeroTerm d))
      (.conjR hΔ (.basicAx (.basic (.leZero d)) List.mem_cons_self) hneg0)
  let ψ : RelBussForm (ctx + 1) := .le (.var 0) (d.rename Fin.succ)
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .le u d := fun u => by
    simp only [ψ, RelBussForm.subst, relPV1Term_substOne_rename]; rfl
  have hres := relLKB_cutEqSubstR hΔ (relSuccTerm relZeroTerm) relOneTerm ψ
    (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
    (.basicAx (.basic (.succZeroEqOne)) List.mem_cons_self)
    (by rw [hsub (relSuccTerm relZeroTerm)]; exact hsuccLe)
  rwa [hsub relOneTerm] at hres

/-! ### Theorem 1A (`s2i_le_t2i`: `Sⁱ₂(α) ⊆ Tⁱ₂(α)` for All `i : Nat`) -/

/-- Derived `Σᵢᵇ(α)-PIND` rule inside `T2iProof i`, proved via linear `Σᵢᵇ(α)-IND` on the
binary-prefix formula `ψ(k) := φ(relPrefixBitsTerm t k)` up to `|t|`. -/
def relT2i_pind_derived {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hφ : IsRelSigmaKb i φ = true) (hΔ : AllRelSigmaKb i Δ)
    (hBase : T2iProof i Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (hStep : T2iProof i
      (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    T2iProof i Γ (φ.subst (relSubstOne t) :: Δ) := by
  let t1 : RelPV1Term (ctx + 1) := t.rename Fin.succ
  let ψ : RelBussForm (ctx + 1) := φ.subst (relSubstZeroInPlace (relPrefixBitsTerm t1 (.var 0)))
  have hψ : IsRelSigmaKb i ψ = true := by simp only [ψ, isRelSigmaKb_subst, hφ]
  have hψ_substOne : ∀ u : RelPV1Term ctx,
      ψ.subst (relSubstOne u) = φ.subst (relSubstOne (relPrefixBitsTerm t u)) := fun u => by
    simp only [ψ, relBussForm_subst_subst]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [relSubstZeroInPlace, Fin.cases_zero, relPrefixBitsTerm_subst, relSubstOne]
        congr 1; simp only [t1, relPV1Term_subst_rename]; exact relPV1Term_subst_id t
    | succ _ => rfl
  have hψ_succ : ψ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
      φ.subst (relSubstZeroInPlace (relPrefixBitsTerm t1 (relSuccTerm (.var 0)))) := by
    simp only [ψ, relBussForm_subst_subst]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [relSubstZeroInPlace, Fin.cases_zero, relPrefixBitsTerm_subst]
        exact congrArg (relPrefixBitsTerm · _) (relPV1Term_substZeroInPlace_weaken t (relSuccTerm (.var 0)))
    | succ _ => rfl
  have hInd : T2iProof i Γ (ψ.subst (relSubstOne (relBitLenTerm t)) :: Δ) := by
    apply RelLKBProof.ind ψ (relBitLenTerm t) rfl hψ hΔ
    · rw [hψ_substOne relZeroTerm]
      exact relLKB_cutEqSubstR hΔ relZeroTerm (relPrefixBitsTerm t relZeroTerm) φ hφ
        (relLKB_eqSymm hΔ _ _ (.basicAx (relHier_prefixBitsZero t) List.mem_cons_self)) hBase
    · rw [hψ_succ]
      let xNext : RelPV1Term (ctx + 1) := relPrefixBitsTerm t1 (relSuccTerm (.var 0))
      let Γ1 : List (RelBussForm (ctx + 1)) :=
        ψ :: .le (relSuccTerm (.var 0)) ((relBitLenTerm t).rename Fin.succ) :: Γ.map (·.rename Fin.succ)
      let Δ1 : List (RelBussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllRelSigmaKb i Δ1 := allRelSigmaKb_map_rename Fin.succ hΔ
      have hstepEq : T2iProof i Γ1 (.eq (relPrefixBitsTerm t1 (.var 0)) (relHalfTerm xNext) :: Δ1) := by
        apply relLKB_eqSymm hΔ1
        refine relLKB_hierImpl hΔ1 (relHier_prefixBitsStep t1 (.var 0)) ?_
        have hle_eq : (relBitLenTerm t).rename Fin.succ = relBitLenTerm t1 := rfl
        exact .ax (List.mem_cons_of_mem _ (by rw [← hle_eq]; exact List.mem_cons_self))
          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl)
      have hφHalf : T2iProof i Γ1 (φ.subst (relSubstZeroInPlace (relHalfTerm xNext)) :: Δ1) := by
        let φL : RelBussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
        have hφL : IsRelSigmaKb i φL = true := by simp only [φL, isRelSigmaKb_subst, hφ]
        have hφLu : ∀ u : RelPV1Term (ctx + 1),
            φL.subst (relSubstOne u) = φ.subst (relSubstZeroInPlace u) := fun u => by
          simp only [φL, relBussForm_subst_subst]; congr 1; funext j; cases j using Fin.cases <;> rfl
        have hsub := relLKB_cutEqSubstR hΔ1 (relPrefixBitsTerm t1 (.var 0)) (relHalfTerm xNext) φL hφL
          hstepEq (by rw [hφLu]; exact .ax List.mem_cons_self List.mem_cons_self hψ)
        rwa [hφLu] at hsub
      have hInst := relLKB_subst hStep (relSubstZeroInPlace xNext)
      have hHalf_sub : (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))).subst
          (relSubstZeroInPlace xNext) = φ.subst (relSubstZeroInPlace (relHalfTerm xNext)) := by
        rw [relBussForm_subst_subst]; congr 1; funext j; cases j using Fin.cases <;> rfl
      have hL_sub : ∀ L : List (RelBussForm ctx),
          (L.map (·.rename Fin.succ)).map (·.subst (relSubstZeroInPlace xNext)) =
            L.map (·.rename Fin.succ) := fun L => by
        induction L with
        | nil => rfl
        | cons γ L' ih => simp only [List.map_cons, ih, relBussForm_substZeroInPlace_weaken]
      simp only [List.map_cons, hHalf_sub, hL_sub] at hInst
      apply RelLKBProof.cut (φ.subst (relSubstZeroInPlace (relHalfTerm xNext)))
        (by rw [isRelSigmaKb_subst]; exact hφ)
      · exact .weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (allRelSigmaKb_cons (by rw [isRelSigmaKb_subst]; exact hφ) hΔ1) hφHalf
      · exact .weaken
          (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
          (fun _ h => h) (allRelSigmaKb_cons (by rw [isRelSigmaKb_subst]; exact hφ) hΔ1) hInst
  rw [hψ_substOne (relBitLenTerm t)] at hInd
  exact relLKB_cutEqSubstR hΔ (relPrefixBitsTerm t (relBitLenTerm t)) t φ hφ
    (.basicAx (relHier_prefixBitsSelf t) List.mem_cons_self) hInd

/-- **Theorem 1A (`s2i_le_t2i` / Buss 1986 `Sⁱ₂(α) ⊆ Tⁱ₂(α)` for ALL `i : Nat`):**
Every `Sⁱ₂(α)` proof embeds constructively into `Tⁱ₂(α)` at the exact same level `i`. -/
def s2i_le_t2i {i : Nat} : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    S2iProof i Γ Δ → T2iProof i Γ Δ
  | _, _, _, .ax h1 h2 hs => .ax h1 h2 hs
  | _, _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, _, .botL h => .botL h
  | _, _, _, .topR h => .topR h
  | _, _, _, .weaken h1 h2 hΔ d => .weaken h1 h2 hΔ (s2i_le_t2i d)
  | _, _, _, .eqRefl t h => .eqRefl t h
  | _, _, _, .eqSubst t₁ t₂ φ hφ => .eqSubst t₁ t₂ φ hφ
  | _, _, _, .negL hφ d => .negL hφ (s2i_le_t2i d)
  | _, _, _, .negR hφ d => .negR hφ (s2i_le_t2i d)
  | _, _, _, .conjL d => .conjL (s2i_le_t2i d)
  | _, _, _, .conjR hΔ d₁ d₂ => .conjR hΔ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .disjL hφ hψ d₁ d₂ => .disjL hφ hψ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .disjR d => .disjR (s2i_le_t2i d)
  | _, _, _, .implL hφ d₁ d₂ => .implL hφ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .implR hφ d => .implR hφ (s2i_le_t2i d)
  | _, _, _, .cut A hA d₁ d₂ => .cut A hA (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .exBL h1 d => .exBL h1 (s2i_le_t2i d)
  | _, _, _, .exBR u h1 hΔ d₁ d₂ => .exBR u h1 hΔ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .allBL u h2 hπ hΔ d₁ d₂ => .allBL u h2 hπ hΔ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .allBR h2 hπ hΔ d => .allBR h2 hπ hΔ (s2i_le_t2i d)
  | _, _, _, .exSharpL d => .exSharpL (s2i_le_t2i d)
  | _, _, _, .exSharpR u hΔ d₁ d₂ => .exSharpR u hΔ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .allSharpL u hΔ d₁ d₂ => .allSharpL u hΔ (s2i_le_t2i d₁) (s2i_le_t2i d₂)
  | _, _, _, .allSharpR hφ hΔ d => .allSharpR hφ hΔ (s2i_le_t2i d)
  | _, _, _, .pind φ t _ hφ hΔ d₀ ds => relT2i_pind_derived φ t hφ hΔ (s2i_le_t2i d₀) (s2i_le_t2i ds)
  | _, _, _, .ind _ _ h _ _ _ _ => absurd h (by decide)

/-! ### Theorem 1B (`ti2Conserv_to_s2i_succ` & `t2i_le_s2i_succ`: `Tⁱ₂(α) ⊆ Sⁱ⁺¹₂(α)` for All `i : Nat`) -/

private def relHalvingNextH {ctx : Nat} (φ : RelBussForm (ctx + 1)) (u : RelPV1Term (ctx + 2)) :
    RelBussForm (ctx + 2) :=
  (φ.rename (liftRen Fin.succ)).subst (relSubstZeroInPlace u)

private def relHalvingPredH {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelBussForm (ctx + 1) :=
  .exB (t.rename Fin.succ)
    (.conj (φ.rename (liftRen Fin.succ))
      (.neg (relHalvingNextH φ (relMinTerm ((t.rename Fin.succ).rename Fin.succ)
        (relAddTerm (.var 0) (relHalvePowTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1)))))))

private theorem isRelSigmaKb_relHalvingPredH {i ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (hφ : IsRelSigmaKb i φ = true) :
    IsRelSigmaKb (i + 1) (relHalvingPredH t φ) = true := by
  dsimp only [relHalvingPredH, relHalvingNextH]
  rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, Bool.and_eq_true,
    isRelSigmaKb_rename, isRelSigmaKb_neg_eq, isRelLowerKb_subst, isRelLowerKb_rename]
  exact ⟨isRelSigmaKb_step hφ, isRelLowerKb_succ_of_isRelSigmaKb hφ⟩

private theorem relHalvingPredH_substOne {ctx : Nat} (t u : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    (relHalvingPredH t φ).subst (relSubstOne u) =
      .exB t (.conj φ (.neg (φ.subst (relSubstZeroInPlace
        (relMinTerm (t.rename Fin.succ)
          (relAddTerm (.var 0) (relHalvePowTerm (t.rename Fin.succ) (u.rename Fin.succ)))))))) := by
  simp only [relHalvingPredH, relHalvingNextH, RelBussForm.subst]
  have ht : (t.rename Fin.succ).subst (relSubstOne u) = t := relPV1Term_substOne_rename t u
  have hφ0 : (φ.rename (liftRen Fin.succ)).subst (liftRelSubst (relSubstOne u)) = φ := by
    rw [relBussForm_subst_rename_eq _ _ id (fun j => by cases j using Fin.cases <;> rfl),
      relBussForm_rename_id]
  have ht2 : ((t.rename Fin.succ).rename Fin.succ).subst (liftRelSubst (relSubstOne u)) =
      t.rename Fin.succ := by
    rw [relPV1Term_rename_rename]
    exact relPV1Term_subst_rename_eq (fun i => i.succ.succ) _ Fin.succ (fun _ => rfl) t
  have hnext : ((φ.rename (liftRen Fin.succ)).subst (relSubstZeroInPlace (relMinTerm
      ((t.rename Fin.succ).rename Fin.succ) (relAddTerm (.var 0)
        (relHalvePowTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1)))))).subst
        (liftRelSubst (relSubstOne u)) =
      φ.subst (relSubstZeroInPlace (relMinTerm (t.rename Fin.succ)
        (relAddTerm (.var 0) (relHalvePowTerm (t.rename Fin.succ) (u.rename Fin.succ))))) := by
    rw [relBussForm_subst_subst, relBussForm_subst_rename]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [liftRen, Fin.cases_zero, relSubstZeroInPlace, relMinTerm_subst, relAddTerm_subst,
          relHalvePowTerm_subst, RelPV1Term.subst]
        rw [ht2]
        rfl
    | succ k => rfl
  change RelBussForm.exB _ (RelBussForm.conj _ (RelBussForm.neg _)) = _
  rw [ht, hφ0, hnext]

private theorem relHalvingPredH_substZeroInPlace {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) (d : RelPV1Term (ctx + 1)) :
    (relHalvingPredH t φ).subst (relSubstZeroInPlace d) =
      .exB (t.rename Fin.succ) (.conj (φ.rename (liftRen Fin.succ))
        (.neg (relHalvingNextH φ (relMinTerm ((t.rename Fin.succ).rename Fin.succ)
          (relAddTerm (.var 0)
            (relHalvePowTerm ((t.rename Fin.succ).rename Fin.succ) (d.rename Fin.succ))))))) := by
  simp only [relHalvingPredH, relHalvingNextH, RelBussForm.subst]
  have ht : (t.rename Fin.succ).subst (relSubstZeroInPlace d) = t.rename Fin.succ :=
    relPV1Term_substZeroInPlace_weaken t d
  have hφ0 : (φ.rename (liftRen Fin.succ)).subst (liftRelSubst (relSubstZeroInPlace d)) =
      φ.rename (liftRen Fin.succ) :=
    relBussForm_subst_rename_eq _ _ (liftRen Fin.succ) (fun j => by cases j using Fin.cases <;> rfl) φ
  have ht2 : ((t.rename Fin.succ).rename Fin.succ).subst (liftRelSubst (relSubstZeroInPlace d)) =
      (t.rename Fin.succ).rename Fin.succ := by
    rw [relPV1Term_rename_rename]
    exact relPV1Term_subst_rename_eq (fun i => i.succ.succ) (liftRelSubst (relSubstZeroInPlace d))
      (fun i => i.succ.succ) (fun _ => rfl) t
  have hnext : ((φ.rename (liftRen Fin.succ)).subst (relSubstZeroInPlace (relMinTerm
      ((t.rename Fin.succ).rename Fin.succ) (relAddTerm (.var 0)
        (relHalvePowTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1)))))).subst
        (liftRelSubst (relSubstZeroInPlace d)) =
      (φ.rename (liftRen Fin.succ)).subst (relSubstZeroInPlace (relMinTerm
        ((t.rename Fin.succ).rename Fin.succ) (relAddTerm (.var 0)
          (relHalvePowTerm ((t.rename Fin.succ).rename Fin.succ) (d.rename Fin.succ))))) := by
    rw [relBussForm_subst_subst, relBussForm_subst_rename, relBussForm_subst_rename]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [liftRen, Fin.cases_zero, relSubstZeroInPlace, relMinTerm_subst, relAddTerm_subst,
          relHalvePowTerm_subst, RelPV1Term.subst]
        rw [ht2]
        rfl
    | succ k => rfl
  change RelBussForm.exB _ (RelBussForm.conj _ (RelBussForm.neg _)) = _
  rw [ht, hφ0, hnext]

private def relHalvingNextH_eqSubstR {i ctx : Nat} {Γ Δ : List (RelBussForm (ctx + 2))}
    (hΔ : AllRelSigmaKb (i + 1) Δ) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigmaKb i φ = true)
    (u v : RelPV1Term (ctx + 2))
    (heq : S2iProof (i + 1) Γ (.eq u v :: Δ))
    (h : S2iProof (i + 1) Γ (relHalvingNextH φ u :: Δ)) :
    S2iProof (i + 1) Γ (relHalvingNextH φ v :: Δ) := by
  let ψ : RelBussForm (ctx + 3) := (φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)
  have hψ : IsRelSigmaKb (i + 1) ψ = true := isRelSigmaKb_step (by simp [ψ, isRelSigmaKb_rename, hφ])
  have hsub : ∀ w : RelPV1Term (ctx + 2), ψ.subst (relSubstOne w) = relHalvingNextH φ w := fun w => by
    simp only [ψ, relHalvingNextH, relBussForm_subst_rename]
    congr 1; funext j; cases j using Fin.cases <;> rfl
  have hres := relLKB_cutEqSubstR hΔ u v ψ hψ heq (by rw [hsub u]; exact h)
  rwa [hsub v] at hres

private def relHalvingNextH_neg_eqSubstR {i ctx : Nat} {Γ Δ : List (RelBussForm (ctx + 2))}
    (hΔ : AllRelSigmaKb (i + 1) Δ) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigmaKb i φ = true)
    (u v : RelPV1Term (ctx + 2))
    (heq : S2iProof (i + 1) Γ (.eq u v :: Δ))
    (hneg : .neg (relHalvingNextH φ v) ∈ Γ) :
    S2iProof (i + 1) Γ (.neg (relHalvingNextH φ u) :: Δ) := by
  have hu_i : IsRelSigmaKb i (relHalvingNextH φ u) = true := by
    simp [relHalvingNextH, isRelSigmaKb_subst, isRelSigmaKb_rename, hφ]
  have hv_i : IsRelSigmaKb i (relHalvingNextH φ v) = true := by
    simp [relHalvingNextH, isRelSigmaKb_subst, isRelSigmaKb_rename, hφ]
  apply RelLKBProof.negR (isRelLowerKb_succ_of_isRelSigmaKb hu_i)
  have hsub := relHalvingNextH_eqSubstR hΔ φ hφ u v
    (relLKB_weakenL (relHalvingNextH φ u) (allRelSigmaKb_cons (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl) hΔ) heq)
    (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_step hu_i))
  exact relLKB_contradict_succ (relHalvingNextH φ v) hv_i hsub (List.mem_cons_of_mem _ hneg)

private theorem relHalvingPredH_rename_succ {ctx : Nat} (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    (relHalvingPredH t φ).rename Fin.succ =
      .exB ((t.rename Fin.succ).rename Fin.succ) (.conj ((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))
        (.neg (((relHalvingNextH φ (relMinTerm ((t.rename Fin.succ).rename Fin.succ)
          (relAddTerm (.var 0) (relHalvePowTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1))))).rename
            (liftRen Fin.succ))))) := rfl

private theorem substOne_relHalvingNextH {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (u v : RelPV1Term (ctx + 2)) :
    ((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst (relSubstOne v) =
      relHalvingNextH φ v ∧
    ((relHalvingNextH φ u).rename (liftRen Fin.succ)).subst (relSubstOne v) =
      relHalvingNextH φ (u.subst (relSubstZeroInPlace v)) := by
  refine ⟨?_, ?_⟩
  · simp only [relHalvingNextH, relBussForm_subst_rename]
    congr 1; funext j; cases j using Fin.cases <;> rfl
  · simp only [relHalvingNextH, relBussForm_rename_subst, relBussForm_subst_subst]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [relSubstZeroInPlace, Fin.cases_zero]
        rw [relPV1Term_subst_rename]
        congr 1; funext q; cases q using Fin.cases <;> rfl
    | succ k => cases k using Fin.cases <;> rfl

/-- Single-step derivation of linear `Σᵢᵇ(α)-IND` inside `S^{i+1}_2(α)` via `Σ^{b}_{i+1}(α)-PIND`
on Buss's binary-search interval-halving predicate `relHalvingPredH t φ`. -/
def relS2i_succ_ind_step {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hφ : IsRelSigmaKb i φ = true) (hΔ : AllRelSigmaKb (i + 1) Δ)
    (hBase : S2iProof (i + 1) Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (hStep : S2iProof (i + 1)
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    S2iProof (i + 1) Γ (φ.subst (relSubstOne t) :: Δ) := by
  let θ : RelBussForm (ctx + 1) := relHalvingPredH t φ
  have hθ : IsRelSigmaKb (i + 1) θ = true := isRelSigmaKb_relHalvingPredH hφ
  let φt : RelBussForm ctx := φ.subst (relSubstOne t)
  have hφt_i : IsRelSigmaKb i φt = true := by simp [φt, isRelSigmaKb_subst, hφ]
  have hφt_s : IsRelSigmaKb (i + 1) φt = true := isRelSigmaKb_step hφt_i
  let Γ' : List (RelBussForm ctx) := .neg φt :: Γ
  have hPind : S2iProof (i + 1) Γ' (θ.subst (relSubstOne t) :: Δ) := by
    apply RelLKBProof.pind θ t rfl hθ hΔ
    · rw [relHalvingPredH_substOne]
      apply RelLKBProof.exBR relZeroTerm (Nat.succ_le_succ (Nat.zero_le i)) hΔ
      · exact .basicAx (.basic (.leZero t)) List.mem_cons_self
      · apply RelLKBProof.conjR hΔ
        · exact relLKB_weakenL (.neg φt)
            (allRelSigmaKb_cons (isRelSigmaKb_step (by simp [isRelSigmaKb_subst, hφ])) hΔ) hBase
        · apply RelLKBProof.negR (isRelLowerKb_succ_of_isRelSigmaKb (by
            simp only [isRelSigmaKb_subst, hφ]))
          let t1 : RelPV1Term (ctx + 1) := t.rename Fin.succ
          let m0 : RelPV1Term ctx := relMinTerm t (relAddTerm relZeroTerm (relHalvePowTerm t relZeroTerm))
          have hm0_eq : (relMinTerm t1 (relAddTerm (.var 0)
              (relHalvePowTerm t1 (relZeroTerm.rename Fin.succ)))).subst (relSubstOne relZeroTerm) = m0 := by
            simp only [m0, t1, relMinTerm_subst, relAddTerm_subst, relHalvePowTerm_subst,
              relZeroTerm_subst, relZeroTerm_rename]
            rw [relPV1Term_substOne_rename]; rfl
          have hsub0 : (φ.subst (relSubstZeroInPlace (relMinTerm t1
              (relAddTerm (.var 0) (relHalvePowTerm t1 (relZeroTerm.rename Fin.succ)))))).subst
                (relSubstOne relZeroTerm) = φ.subst (relSubstOne m0) := by
            rw [relBussForm_subst_subst]; congr 1; funext j; cases j using Fin.cases with
            | zero => simp only [relSubstZeroInPlace, Fin.cases_zero, relSubstOne]; exact hm0_eq
            | succ _ => rfl
          let Γ0 : List (RelBussForm ctx) := (φ.subst (relSubstZeroInPlace (relMinTerm t1
              (relAddTerm (.var 0) (relHalvePowTerm t1 (relZeroTerm.rename Fin.succ)))))).subst
                (relSubstOne relZeroTerm) :: Γ'
          have hadd_zero : S2iProof (i + 1) Γ0
              (.eq (relAddTerm relZeroTerm (relHalvePowTerm t relZeroTerm)) (relHalvePowTerm t relZeroTerm) ::
                φt :: Δ) :=
            .basicAx (.arith (.addZeroLeft _)) List.mem_cons_self
          have hm0_le : S2iProof (i + 1) Γ0
              (.le (relSuccTerm t) (relAddTerm relZeroTerm (relHalvePowTerm t relZeroTerm)) :: φt :: Δ) := by
            have hhp : S2iProof (i + 1) Γ0
                (.le (relSuccTerm t) (relHalvePowTerm t relZeroTerm) :: φt :: Δ) :=
              .basicAx (.arith (.halvePowZero t)) List.mem_cons_self
            let ψ' : RelBussForm (ctx + 1) := .le (relSuccTerm (t.rename Fin.succ)) (.var 0)
            have hsubψ : ∀ u : RelPV1Term ctx, ψ'.subst (relSubstOne u) = .le (relSuccTerm t) u := by
              intro u
              simp only [ψ', RelBussForm.subst, relSuccTerm_subst, relPV1Term_substOne_rename]
              rfl
            have hsub' := relLKB_cutEqSubstR (allRelSigmaKb_cons hφt_s hΔ)
              (relHalvePowTerm t relZeroTerm) (relAddTerm relZeroTerm (relHalvePowTerm t relZeroTerm))
              ψ' (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
              (relLKB_eqSymm (allRelSigmaKb_cons hφt_s hΔ) _ _ hadd_zero)
              (by rw [hsubψ]; exact hhp)
            rwa [hsubψ] at hsub'
          have ht_le_add : S2iProof (i + 1) Γ0
              (.le t (relAddTerm relZeroTerm (relHalvePowTerm t relZeroTerm)) :: φt :: Δ) :=
            relLKB_leTrans (allRelSigmaKb_cons hφt_s hΔ) t (relSuccTerm t) _
              (relLKB_leSuccSelf (allRelSigmaKb_cons hφt_s hΔ) t) hm0_le
          have hm0_is_t : S2iProof (i + 1) Γ0 (.eq m0 t :: φt :: Δ) :=
            relLKB_hierImpl (allRelSigmaKb_cons hφt_s hΔ)
              (.arith (.minEqLeft t (relAddTerm relZeroTerm (relHalvePowTerm t relZeroTerm)))) ht_le_add
          have hm0_φ : S2iProof (i + 1) Γ0 (φt :: Δ) := by
            have hsub : S2iProof (i + 1) Γ0 (φt :: φt :: Δ) :=
              relLKB_cutEqSubstR (allRelSigmaKb_cons hφt_s hΔ) m0 t φ
                (isRelSigmaKb_step hφ) hm0_is_t
                (by
                  apply RelLKBProof.ax _ List.mem_cons_self
                    (isRelSigmaKb_step (by simp [isRelSigmaKb_subst, hφ]))
                  rw [← hsub0]; exact List.mem_cons_self)
            exact relLKB_contradict_succ φt hφt_i hsub
              (List.mem_cons_of_mem _ List.mem_cons_self)
          exact relLKB_contradict_succ φt hφt_i hm0_φ
            (List.mem_cons_of_mem _ List.mem_cons_self)
    · -- Step case of PIND: `θ(d/2) :: Γ'↑ ⇒ θ(d) :: Δ↑`
      rw [relHalvingPredH_substZeroInPlace]
      let t2 : RelPV1Term (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
      let d2 : RelPV1Term (ctx + 2) := .var 1
      let b2 : RelPV1Term (ctx + 2) := .var 0
      let H_half : RelPV1Term (ctx + 2) := relHalvePowTerm t2 (relHalfTerm d2)
      let H : RelPV1Term (ctx + 2) := relHalvePowTerm t2 d2
      let nextHalf : RelPV1Term (ctx + 2) := relMinTerm t2 (relAddTerm b2 H_half)
      let nextCur : RelPV1Term (ctx + 2) := relMinTerm t2 (relAddTerm b2 H)
      let φt2 : RelBussForm (ctx + 2) := (φt.rename Fin.succ).rename Fin.succ
      have hφt2_i : IsRelSigmaKb i φt2 = true := by simp [φt2, isRelSigmaKb_rename, hφt_i]
      let Δ2 : List (RelBussForm (ctx + 2)) := (Δ.map (·.rename Fin.succ)).map (·.rename Fin.succ)
      have hΔ2 : AllRelSigmaKb (i + 1) Δ2 :=
        allRelSigmaKb_map_rename Fin.succ (allRelSigmaKb_map_rename Fin.succ hΔ)
      have hΔ2θ : AllRelSigmaKb (i + 1) (θ.rename Fin.succ :: Δ2) :=
        allRelSigmaKb_cons (by rw [isRelSigmaKb_rename]; exact hθ) hΔ2
      apply RelLKBProof.exBL (Nat.succ_le_succ (Nat.zero_le i))
      apply RelLKBProof.weaken
        (Γ₁ := .conj (relHalvingNextH φ b2) (.neg (relHalvingNextH φ nextHalf)) :: .le b2 t2 ::
          (Γ'.map (·.rename Fin.succ)).map (·.rename Fin.succ))
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ (by
              have heq : relHalvingNextH φ b2 = φ.rename (liftRen Fin.succ) := by
                simp only [relHalvingNextH, b2]
                exact relBussForm_subst_rename_eq _ _ (liftRen Fin.succ)
                  (fun j => by cases j using Fin.cases <;> rfl) φ
              rw [heq]; exact List.mem_cons_self)
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun _ h => h) hΔ2θ
      apply RelLKBProof.conjL
      let Γ2 := relHalvingNextH φ b2 :: .neg (relHalvingNextH φ nextHalf) :: .le b2 t2 ::
        (Γ'.map (·.rename Fin.succ)).map (·.rename Fin.succ)
      have hφb2_mem : relHalvingNextH φ b2 ∈ Γ2 := List.mem_cons_self
      have hnegHalf_mem : .neg (relHalvingNextH φ nextHalf) ∈ Γ2 :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have hb2_le : .le b2 t2 ∈ Γ2 :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnegφt2_mem : .neg φt2 ∈ Γ2 :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self))))
      have hnextId : nextCur.subst (relSubstZeroInPlace b2) = nextCur := by
        have hid : relSubstZeroInPlace b2 = RelPV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hid, relPV1Term_subst_id]
      let sameWitness : ∀ {Γ0 : List (RelBussForm (ctx + 2))}, (∀ γ ∈ Γ2, γ ∈ Γ0) →
          S2iProof (i + 1) Γ0 (.eq H H_half :: Δ2) →
          S2iProof (i + 1) Γ0 (θ.rename Fin.succ :: Δ2) := fun {Γ0} hΓ2 hH => by
        have hNextEq := relLKB_minCongrR hΔ2 t2 (relAddTerm b2 H) (relAddTerm b2 H_half)
          (relLKB_addCongrR hΔ2 b2 H H_half hH)
        rw [relHalvingPredH_rename_succ t φ]
        apply RelLKBProof.exBR b2 (Nat.succ_le_succ (Nat.zero_le i)) hΔ2
        · exact .ax (hΓ2 _ hb2_le) List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
        · apply RelLKBProof.conjR hΔ2
          · change S2iProof (i + 1) Γ0
              (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst (relSubstOne b2) :: Δ2)
            rw [(substOne_relHalvingNextH φ nextCur b2).1]
            exact .ax (hΓ2 _ hφb2_mem) List.mem_cons_self
              (isRelSigmaKb_step (by simp [relHalvingNextH, isRelSigmaKb_subst, isRelSigmaKb_rename, hφ]))
          · change S2iProof (i + 1) Γ0
              (.neg (((relHalvingNextH φ nextCur).rename (liftRen Fin.succ)).subst (relSubstOne b2)) :: Δ2)
            rw [(substOne_relHalvingNextH φ nextCur b2).2, hnextId]
            exact relHalvingNextH_neg_eqSubstR hΔ2 φ hφ nextCur nextHalf hNextEq (hΓ2 _ hnegHalf_mem)
      apply RelLKBProof.cut (.disj (.eq d2 relZeroTerm) (.neg (.eq d2 relZeroTerm)))
        (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
      · exact .basicAx (.basic (.eqDec d2 relZeroTerm)) List.mem_cons_self
      · apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
        · -- `d2 = 0`: `half d2 = d2`, so `H = H_half`
          have hd_half : S2iProof (i + 1) (.eq d2 relZeroTerm :: Γ2) (.eq d2 (relHalfTerm d2) :: Δ2) := by
            have h1 : S2iProof (i + 1) (.eq d2 relZeroTerm :: Γ2)
                (.eq (relHalfTerm d2) (relHalfTerm relZeroTerm) :: Δ2) :=
              relLKB_halfCongr hΔ2 d2 relZeroTerm
                (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
            have h2 : S2iProof (i + 1) (.eq d2 relZeroTerm :: Γ2)
                (.eq (relHalfTerm relZeroTerm) relZeroTerm :: Δ2) :=
              relLKB_halfZero hΔ2
            have h3 : S2iProof (i + 1) (.eq d2 relZeroTerm :: Γ2) (.eq relZeroTerm d2 :: Δ2) :=
              relLKB_eqSymm hΔ2 d2 relZeroTerm
                (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
            exact relLKB_eqSymm hΔ2 _ _ (relLKB_eqTrans hΔ2 _ _ _ h1 (relLKB_eqTrans hΔ2 _ _ _ h2 h3))
          exact sameWitness (fun _ hm => List.mem_cons_of_mem _ hm)
            (relLKB_halvePowCongrR hΔ2 t2 d2 (relHalfTerm d2) hd_half)
        · -- `d2 ≠ 0`: split via `RelArithAx.halvePowStep`
          let stepDisj := RelBussForm.disj
            (.conj (.eq H_half relOneTerm) (.eq H relOneTerm)) (.eq H_half (relS0Term H))
          apply RelLKBProof.cut stepDisj (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          · exact relLKB_hierImpl hΔ2θ (.arith (.halvePowStep t2 d2))
              (relLKB_neZeroToOneLe hΔ2θ d2 List.mem_cons_self)
          · apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
              (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
            · apply RelLKBProof.conjL
              have hH_eq : S2iProof (i + 1)
                  (.eq H_half relOneTerm :: .eq H relOneTerm :: .neg (.eq d2 relZeroTerm) :: Γ2)
                  (.eq H H_half :: Δ2) :=
                relLKB_eqTrans hΔ2 H relOneTerm H_half
                  (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                    (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                  (relLKB_eqSymm hΔ2 H_half relOneTerm
                    (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
              exact sameWitness (fun _ hm => List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hH_eq
            · let Γ3 := .eq H_half (relS0Term H) :: .neg (.eq d2 relZeroTerm) :: Γ2
              have hΓ3 : ∀ γ ∈ Γ2, γ ∈ Γ3 := fun _ hm =>
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
              let φm := relHalvingNextH φ nextCur
              have hφm_i : IsRelSigmaKb i φm = true := by
                simp [φm, relHalvingNextH, isRelSigmaKb_subst, isRelSigmaKb_rename, hφ]
              have hφm_s : IsRelSigmaKb (i + 1) φm = true := isRelSigmaKb_step hφm_i
              have hΔ2m : AllRelSigmaKb (i + 1) (φm :: Δ2) := allRelSigmaKb_cons hφm_s hΔ2
              apply RelLKBProof.cut φm hφm_s
              · have hwk : S2iProof (i + 1) Γ3 (θ.rename Fin.succ :: φm :: Δ2) := by
                  rw [relHalvingPredH_rename_succ t φ]
                  apply RelLKBProof.exBR b2 (Nat.succ_le_succ (Nat.zero_le i)) hΔ2m
                  · exact .ax (hΓ3 _ hb2_le) List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
                  · apply RelLKBProof.conjR hΔ2m
                    · change S2iProof (i + 1) Γ3
                        (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                          (relSubstOne b2) :: φm :: Δ2)
                      rw [(substOne_relHalvingNextH φ nextCur b2).1]
                      exact .ax (hΓ3 _ hφb2_mem) List.mem_cons_self
                        (isRelSigmaKb_step (by simp [relHalvingNextH, isRelSigmaKb_subst, isRelSigmaKb_rename, hφ]))
                    · change S2iProof (i + 1) Γ3
                        (.neg (((relHalvingNextH φ nextCur).rename (liftRen Fin.succ)).subst
                          (relSubstOne b2)) :: φm :: Δ2)
                      rw [(substOne_relHalvingNextH φ nextCur b2).2, hnextId]
                      exact RelLKBProof.negR (isRelLowerKb_succ_of_isRelSigmaKb hφm_i)
                        (.ax List.mem_cons_self List.mem_cons_self hφm_s)
                exact .weaken (fun _ h => h)
                  (fun δ hm => by
                    rcases List.mem_cons.mp hm with rfl | hm1
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rcases List.mem_cons.mp hm1 with rfl | hm2
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
                  (allRelSigmaKb_cons (by rw [isRelSigmaKb_rename]; exact hθ) hΔ2m) hwk
              · let Γ4 := φm :: Γ3
                have hΓ4 : ∀ γ ∈ Γ2, γ ∈ Γ4 := fun _ hm => List.mem_cons_of_mem _ (hΓ3 _ hm)
                apply RelLKBProof.cut (.disj (.le t2 (relAddTerm b2 H)) (.le (relAddTerm b2 H) t2))
                  (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
                · exact .basicAx (.basic (.leTotal t2 (relAddTerm b2 H))) List.mem_cons_self
                · apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
                    (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
                  · -- `t2 ≤ b2 + H`: `nextCur = t2`, so `φm = φt2`, contradicting `¬φt2`
                    have hmt : S2iProof (i + 1) (.le t2 (relAddTerm b2 H) :: Γ4) (.eq nextCur t2 :: Δ2) :=
                      relLKB_hierImpl hΔ2 (.arith (.minEqLeft t2 (relAddTerm b2 H)))
                        (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                    have hφt2_r : S2iProof (i + 1) (.le t2 (relAddTerm b2 H) :: Γ4) (φt2 :: Δ2) := by
                      have hsub := relHalvingNextH_eqSubstR hΔ2 φ hφ nextCur t2 hmt
                        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hφm_s)
                      have heq_φt2 : relHalvingNextH φ t2 = φt2 := by
                        dsimp only [relHalvingNextH, φt2, φt]
                        rw [relBussForm_subst_rename, relBussForm_rename_subst, relBussForm_rename_subst]
                        congr 1; funext j; cases j using Fin.cases <;> rfl
                      rwa [heq_φt2] at hsub
                    exact .weaken (fun _ h => h) (fun _ hm => List.mem_cons_of_mem _ hm) hΔ2
                      (relLKB_contradict_succ φt2 hφt2_i hφt2_r (List.mem_cons_of_mem _ (hΓ4 _ hnegφt2_mem)))
                  · -- `b2 + H ≤ t2`: witness `b' := nextCur` using `nextCur + H = b2 + H_half`
                    let Γ5 := .le (relAddTerm b2 H) t2 :: Γ4
                    have hΓ5 : ∀ γ ∈ Γ2, γ ∈ Γ5 := fun _ hm => List.mem_cons_of_mem _ (hΓ4 _ hm)
                    have hm_eq : S2iProof (i + 1) Γ5 (.eq nextCur (relAddTerm b2 H) :: Δ2) :=
                      relLKB_hierImpl hΔ2 (.arith (.minEqRight t2 (relAddTerm b2 H)))
                        (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                    have hm_le : S2iProof (i + 1) Γ5 (.le nextCur t2 :: Δ2) := by
                      let ψle : RelBussForm (ctx + 3) := .le (.var 0) (t2.rename Fin.succ)
                      have hsuble : ∀ u : RelPV1Term (ctx + 2), ψle.subst (relSubstOne u) = .le u t2 :=
                        fun u => by
                          simp only [ψle, RelBussForm.subst, relPV1Term_substOne_rename]; rfl
                      have hres := relLKB_cutEqSubstR hΔ2 (relAddTerm b2 H) nextCur ψle
                        (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
                        (relLKB_eqSymm hΔ2 _ _ hm_eq)
                        (by
                          rw [hsuble]
                          exact .ax List.mem_cons_self List.mem_cons_self
                            (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                      rwa [hsuble] at hres
                    have hm_plus_H : S2iProof (i + 1) Γ5
                        (.eq (relAddTerm nextCur H) (relAddTerm b2 H_half) :: Δ2) := by
                      have h1 := relLKB_addCongrL hΔ2 nextCur (relAddTerm b2 H) H hm_eq
                      have h2 : S2iProof (i + 1) Γ5
                          (.eq (relAddTerm (relAddTerm b2 H) H) (relAddTerm b2 (relAddTerm H H)) :: Δ2) :=
                        .basicAx (.arith (.addAssoc b2 H H)) List.mem_cons_self
                      have h3 : S2iProof (i + 1) Γ5
                          (.eq (relAddTerm b2 (relAddTerm H H)) (relAddTerm b2 (relS0Term H)) :: Δ2) :=
                        relLKB_addCongrR hΔ2 b2 (relAddTerm H H) (relS0Term H)
                          (.basicAx (.arith (.addS0Self H)) List.mem_cons_self)
                      have h4 : S2iProof (i + 1) Γ5
                          (.eq (relAddTerm b2 (relS0Term H)) (relAddTerm b2 H_half) :: Δ2) :=
                        relLKB_addCongrR hΔ2 b2 (relS0Term H) H_half
                          (relLKB_eqSymm hΔ2 H_half (relS0Term H)
                            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                              List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
                      exact relLKB_eqTrans hΔ2 _ _ _ h1
                        (relLKB_eqTrans hΔ2 _ _ _ h2 (relLKB_eqTrans hΔ2 _ _ _ h3 h4))
                    have hmin_eq := relLKB_minCongrR hΔ2 t2 (relAddTerm nextCur H) (relAddTerm b2 H_half) hm_plus_H
                    rw [relHalvingPredH_rename_succ t φ]
                    apply RelLKBProof.exBR nextCur (Nat.succ_le_succ (Nat.zero_le i)) hΔ2
                    · exact hm_le
                    · apply RelLKBProof.conjR hΔ2
                      · change S2iProof (i + 1) Γ5
                          (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                            (relSubstOne nextCur) :: Δ2)
                        rw [(substOne_relHalvingNextH φ nextCur nextCur).1]
                        exact .ax (List.mem_cons_of_mem _ List.mem_cons_self)
                          List.mem_cons_self hφm_s
                      · change S2iProof (i + 1) Γ5
                          (.neg (((relHalvingNextH φ nextCur).rename (liftRen Fin.succ)).subst
                            (relSubstOne nextCur)) :: Δ2)
                        rw [(substOne_relHalvingNextH φ nextCur nextCur).2]
                        have hsubN : nextCur.subst (relSubstZeroInPlace nextCur) =
                            relMinTerm t2 (relAddTerm nextCur H) := by
                          dsimp only [nextCur, b2, H]
                          simp only [relMinTerm_subst, relAddTerm_subst, relHalvePowTerm_subst]
                          have ht2 : t2.subst (relSubstZeroInPlace nextCur) = t2 :=
                            relPV1Term_substZeroInPlace_weaken (t.rename Fin.succ) nextCur
                          have hd2 : d2.subst (relSubstZeroInPlace nextCur) = d2 := rfl
                          rw [ht2, hd2]; rfl
                        rw [hsubN]
                        exact relHalvingNextH_neg_eqSubstR hΔ2 φ hφ
                          (relMinTerm t2 (relAddTerm nextCur H)) nextHalf hmin_eq (hΓ5 _ hnegHalf_mem)
  -- Eliminate `θ(t)` against `hStep` (`b2 + H(t, t) = min(t, b2 + 1) = succ b2` unless `b2 = t`):
  have hFinal : S2iProof (i + 1) Γ' (φt :: Δ) := by
    apply RelLKBProof.cut (θ.subst (relSubstOne t)) (by rw [isRelSigmaKb_subst]; exact hθ)
    · exact .weaken (fun _ h => h) (fun _ h => (List.mem_cons.mp h).elim
        (· ▸ List.mem_cons_self) (fun hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        (allRelSigmaKb_cons (by rw [isRelSigmaKb_subst]; exact hθ) hΔ) hPind
    · rw [relHalvingPredH_substOne]
      apply RelLKBProof.exBL (Nat.succ_le_succ (Nat.zero_le i))
      let t1 : RelPV1Term (ctx + 1) := t.rename Fin.succ
      let u1 : RelPV1Term (ctx + 1) := relMinTerm t1 (relAddTerm (.var 0) (relHalvePowTerm t1 t1))
      let Δ1 : List (RelBussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
      let φt1 : RelBussForm (ctx + 1) := φt.rename Fin.succ
      have hΔ1 : AllRelSigmaKb (i + 1) Δ1 := allRelSigmaKb_map_rename Fin.succ hΔ
      have hΔ1φ : AllRelSigmaKb (i + 1) (φt1 :: Δ1) :=
        allRelSigmaKb_cons (by rw [isRelSigmaKb_rename]; exact hφt_s) hΔ1
      apply RelLKBProof.weaken
        (Γ₁ := .conj φ (.neg (φ.subst (relSubstZeroInPlace u1))) :: .le (.var 0) t1 ::
          Γ'.map (·.rename Fin.succ))
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun _ h => h) hΔ1φ
      apply RelLKBProof.conjL
      let Γb := φ :: .neg (φ.subst (relSubstZeroInPlace u1)) :: .le (.var 0) t1 ::
        Γ'.map (·.rename Fin.succ)
      have hnegφt1_mem : .neg φt1 ∈ Γb :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      apply RelLKBProof.cut (.disj (.le t1 (.var 0)) (.le (relSuccTerm (.var 0)) t1))
        (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
      · exact .basicAx (.arith (.ltSucc t1 (.var 0))) List.mem_cons_self
      · apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
        · have heq_bt : S2iProof (i + 1) (.le t1 (.var 0) :: Γb) (.eq (.var 0) t1 :: Δ1) :=
            relLKB_leAntisym hΔ1 (.var 0) t1
              (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self))) List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
              (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
          let σL : Fin (ctx + 1) → RelPV1Term (ctx + 2) :=
            Fin.cases (.var 0) (fun j => .var j.succ.succ)
          let φL : RelBussForm (ctx + 2) := φ.subst σL
          have hφL_s : IsRelSigmaKb (i + 1) φL = true :=
            isRelSigmaKb_step (by simp [φL, isRelSigmaKb_subst, hφ])
          have hφL0 : φL.subst (relSubstOne (.var 0)) = φ := by
            simp only [φL, relBussForm_subst_subst]
            have hvar : (fun j : Fin (ctx + 1) => (σL j).subst (relSubstOne (.var 0))) =
                RelPV1Term.var := by
              funext j; cases j using Fin.cases <;> rfl
            rw [hvar]; exact relBussForm_subst_id φ
          have hφLt : φL.subst (relSubstOne t1) = φt1 := by
            simp only [φL, φt1, φt, relBussForm_subst_subst, relBussForm_rename_subst]
            congr 1; funext j; cases j using Fin.cases <;> rfl
          have hφ_t1 : S2iProof (i + 1) (.le t1 (.var 0) :: Γb) (φt1 :: Δ1) := by
            have hsub := relLKB_cutEqSubstR hΔ1 (.var 0) t1 φL hφL_s heq_bt
              (by
                rw [hφL0]
                exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isRelSigmaKb_step hφ))
            rwa [hφLt] at hsub
          exact .weaken (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hΔ1
            (relLKB_contradict_succ φt1 (by rw [isRelSigmaKb_rename]; exact hφt_i) hφ_t1
              (List.mem_cons_of_mem _ hnegφt1_mem))
        · let Γc := .le (relSuccTerm (.var 0)) t1 :: Γb
          have hu1_eq : S2iProof (i + 1) Γc (.eq u1 (relSuccTerm (.var 0)) :: Δ1) := by
            have hhp : S2iProof (i + 1) Γc (.eq (relHalvePowTerm t1 t1) relOneTerm :: Δ1) :=
              .basicAx (.arith (.halvePowSelf t1)) List.mem_cons_self
            have hadd1 := relLKB_addCongrR hΔ1 (.var 0) (relHalvePowTerm t1 t1) relOneTerm hhp
            have hadd2 : S2iProof (i + 1) Γc
                (.eq (relAddTerm (.var 0) relOneTerm) (relSuccTerm (.var 0)) :: Δ1) :=
              .basicAx (.arith (.addOneSucc (.var 0))) List.mem_cons_self
            have haddS := relLKB_eqTrans hΔ1 _ _ _ hadd1 hadd2
            have hleS : S2iProof (i + 1) Γc (.le (relAddTerm (.var 0) (relHalvePowTerm t1 t1)) t1 :: Δ1) := by
              let ψle : RelBussForm (ctx + 2) := .le (.var 0) (t1.rename Fin.succ)
              have hsuble : ∀ u : RelPV1Term (ctx + 1), ψle.subst (relSubstOne u) = .le u t1 :=
                fun u => by simp only [ψle, RelBussForm.subst, relPV1Term_substOne_rename]; rfl
              have hax_le : S2iProof (i + 1) Γc (ψle.subst (relSubstOne (relSuccTerm (.var 0))) :: Δ1) := by
                rw [hsuble]
                exact .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
              have hres := relLKB_cutEqSubstR hΔ1 (relSuccTerm (.var 0))
                (relAddTerm (.var 0) (relHalvePowTerm t1 t1)) ψle
                (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl) (relLKB_eqSymm hΔ1 _ _ haddS) hax_le
              rwa [hsuble] at hres
            have hminR := relLKB_hierImpl hΔ1
              (.arith (.minEqRight t1 (relAddTerm (.var 0) (relHalvePowTerm t1 t1)))) hleS
            exact relLKB_eqTrans hΔ1 _ _ _ hminR haddS
          have hφ_succ : S2iProof (i + 1) Γc
              (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ1) :=
            .weaken
              (fun γ hm => by
                rcases List.mem_cons.mp hm with rfl | hm1
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp hm1 with rfl | hm2
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)))))
              (fun _ h => h) (allRelSigmaKb_cons (isRelSigmaKb_step (by simp [isRelSigmaKb_subst, hφ])) hΔ1) hStep
          let ψ : RelBussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
          have hψ_s : IsRelSigmaKb (i + 1) ψ = true :=
            isRelSigmaKb_step (by simp [ψ, isRelSigmaKb_subst, hφ])
          have hψu : ∀ u : RelPV1Term (ctx + 1),
              ψ.subst (relSubstOne u) = φ.subst (relSubstZeroInPlace u) := fun u => by
            simp only [ψ, relBussForm_subst_subst]; congr 1; funext j; cases j using Fin.cases <;> rfl
          have hφ_u1 : S2iProof (i + 1) Γc (φ.subst (relSubstZeroInPlace u1) :: Δ1) := by
            have hsub := relLKB_cutEqSubstR hΔ1 (relSuccTerm (.var 0)) u1 ψ hψ_s
              (relLKB_eqSymm hΔ1 _ _ hu1_eq) (by rw [hψu]; exact hφ_succ)
            rwa [hψu] at hsub
          exact .weaken (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hΔ1
            (relLKB_contradict_succ (φ.subst (relSubstZeroInPlace u1))
              (by simp [isRelSigmaKb_subst, hφ]) hφ_u1
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- Eliminate `¬ φt` via LEM
  apply RelLKBProof.cut (.neg φt)
    (isRelSigmaKb_neg_of_isRelLowerKb (isRelLowerKb_succ_of_isRelSigmaKb hφt_i))
  · apply RelLKBProof.negR (isRelLowerKb_succ_of_isRelSigmaKb hφt_i)
    exact .ax List.mem_cons_self List.mem_cons_self hφt_s
  · exact .weaken (fun _ h => h) (fun _ h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
      (fun hm => List.mem_cons_of_mem _ hm)) (allRelSigmaKb_cons hφt_s hΔ) hFinal

/-- **Theorem 1B (`ti2Conserv_to_s2i_succ` / Buss 1986 `Tⁱ₂(α) ⊆ Sⁱ⁺¹₂(α)` on `Σⁱ⁺¹_b(α)` sequents):**
Every `Ti2ConservProof i Γ Δ` embeds constructively into `S2iProof (i + 1) Γ Δ` for every `i : Nat`. -/
def ti2Conserv_to_s2i_succ {i : Nat} : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    Ti2ConservProof i Γ Δ → S2iProof (i + 1) Γ Δ
  | _, _, _, .ax h1 h2 hs => .ax h1 h2 hs
  | _, _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, _, .botL h => .botL h
  | _, _, _, .topR h => .topR h
  | _, _, _, .weaken h1 h2 hΔ d => .weaken h1 h2 hΔ (ti2Conserv_to_s2i_succ d)
  | _, _, _, .eqRefl t h => .eqRefl t h
  | _, _, _, .eqSubst t₁ t₂ φ hs => .eqSubst t₁ t₂ φ hs
  | _, _, _, .negL h d => .negL h (ti2Conserv_to_s2i_succ d)
  | _, _, _, .negR h d => .negR h (ti2Conserv_to_s2i_succ d)
  | _, _, _, .conjL d => .conjL (ti2Conserv_to_s2i_succ d)
  | _, _, _, .conjR hΔ d₁ d₂ => .conjR hΔ (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .disjL h1 h2 d₁ d₂ => .disjL h1 h2 (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .disjR d => .disjR (ti2Conserv_to_s2i_succ d)
  | _, _, _, .implL h d₁ d₂ => .implL h (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .implR h d => .implR h (ti2Conserv_to_s2i_succ d)
  | _, _, _, .cut A hs d₁ d₂ => .cut A hs (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .exBL h1 d => .exBL h1 (ti2Conserv_to_s2i_succ d)
  | _, _, _, .exBR u h1 hΔ d₁ d₂ => .exBR u h1 hΔ (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .allBL u h2 hp hΔ d₁ d₂ =>
      .allBL u h2 hp hΔ (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .allBR h2 hp hΔ d => .allBR h2 hp hΔ (ti2Conserv_to_s2i_succ d)
  | _, _, _, .exSharpL d => .exSharpL (ti2Conserv_to_s2i_succ d)
  | _, _, _, .exSharpR u hΔ d₁ d₂ => .exSharpR u hΔ (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .allSharpL u hΔ d₁ d₂ => .allSharpL u hΔ (ti2Conserv_to_s2i_succ d₁) (ti2Conserv_to_s2i_succ d₂)
  | _, _, _, .allSharpR hs hΔ d => .allSharpR hs hΔ (ti2Conserv_to_s2i_succ d)
  | _, _, _, .pind _ _ hm _ _ _ _ => absurd hm (by decide)
  | _, _, _, .ind φ t _ hφ hΔ d₀ ds =>
      relS2i_succ_ind_step φ t hφ hΔ (ti2Conserv_to_s2i_succ d₀) (ti2Conserv_to_s2i_succ ds)

/-- **Theorem 1B (`t2i_le_s2i_succ` / Buss 1986 `Tⁱ₂(α) ⊆ Sⁱ⁺¹₂(α)` for ALL `i : Nat`):**
Every `Tⁱ₂(α)` proof embeds constructively into `Sⁱ⁺¹₂(α)`. -/
def t2i_le_s2i_succ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : T2iProof i Γ Δ) :
    S2iProof (i + 1) Γ Δ :=
  ti2Conserv_to_s2i_succ (t2i_to_ti2Conserv π)

/-- Level monotonicity of `Sⁱ₂(α)` along `i ≤ j`. -/
def s2i_mono {i j ctx : Nat} (hij : i ≤ j) {Γ Δ : List (RelBussForm ctx)}
    (π : S2iProof i Γ Δ) : S2iProof j Γ Δ :=
  relLKB_mono hij hij π

/-- Level monotonicity of `Tⁱ₂(α)` along `i ≤ j`. -/
def t2i_mono {i j ctx : Nat} (hij : i ≤ j) {Γ Δ : List (RelBussForm ctx)}
    (π : T2iProof i Γ Δ) : T2iProof j Γ Δ :=
  relLKB_mono hij hij π

/-- **Buss (1986) Full Hierarchy Union (`s2Alpha_eq_union_ti2`):**
`S₂(α) = ⋃ᵢ Sⁱ₂(α)` proves the exact same sequents as `⋃ᵢ Tⁱ₂(α)`. -/
theorem s2Alpha_eq_union_ti2 {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) :
    Nonempty (S2AlphaProof Γ Δ) ↔ Nonempty (Σ i : Nat, T2iProof i Γ Δ) :=
  ⟨fun ⟨⟨i, π⟩⟩ => ⟨⟨i, s2i_le_t2i π⟩⟩, fun ⟨⟨i, π⟩⟩ => ⟨⟨i + 1, t2i_le_s2i_succ π⟩⟩⟩

/-! ### Guarded PIND Helper for Level-1 and Level-2 Embeddings -/

/-- Helper deriving unrestricted `RelLKBProof.pind` from a step premise guarded by `1 ≤ .var 0`. -/
def relLKB_pind_from_pos {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hφ : IsRelSigmaKb indLvl φ = true) (hif : indLvl ≤ fLvl) (hΔ : AllRelSigmaKb fLvl Δ)
    (d₀ : RelLKBProof .pind fLvl indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : RelLKBProof .pind fLvl indLvl
      (.le relOneTerm (.var 0) :: φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) ::
        Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    RelLKBProof .pind fLvl indLvl Γ (φ.subst (relSubstOne t) :: Δ) := by
  have hφf : IsRelSigmaKb fLvl φ = true := isRelSigmaKb_mono hif hφ
  have hΔ1 : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) := allRelSigmaKb_map_rename Fin.succ hΔ
  have hΔ1φ : AllRelSigmaKb fLvl (φ :: Δ.map (·.rename Fin.succ)) := allRelSigmaKb_cons hφf hΔ1
  apply RelLKBProof.pind φ t rfl hφ hΔ d₀
  let Γs := φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)
  apply RelLKBProof.cut (.disj (.eq (.var 0) relZeroTerm) (.neg (.eq (.var 0) relZeroTerm)))
    (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
  · exact .basicAx (.basic (.eqDec (.var 0) relZeroTerm)) List.mem_cons_self
  · apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
      (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
    · let φL : RelBussForm (ctx + 2) := φ.rename (liftRen Fin.succ)
      have hφL : IsRelSigmaKb fLvl φL = true := by rw [isRelSigmaKb_rename]; exact hφf
      have hφLx : φL.subst (relSubstOne (.var 0)) = φ :=
        relBussForm_subst_rename_eq _ _ id (fun j => by cases j using Fin.cases <;> rfl) φ |>.trans
          (relBussForm_rename_id φ)
      have hsub0 : (φ.subst (relSubstOne relZeroTerm)).rename Fin.succ =
          φL.subst (relSubstOne relZeroTerm) := by
        rw [relBussForm_rename_subst, relBussForm_subst_rename]
        congr 1; funext j; cases j using Fin.cases with
        | zero => exact relZeroTerm_rename Fin.succ
        | succ _ => rfl
      have d0w : RelLKBProof .pind fLvl indLvl (.eq (.var 0) relZeroTerm :: Γs)
          (φL.subst (relSubstOne relZeroTerm) :: Δ.map (·.rename Fin.succ)) := by
        have dr := relLKB_rename d₀ Fin.succ
        rw [List.map_cons] at dr
        exact .weaken (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · rw [hsub0]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h')
          (allRelSigmaKb_cons (by rw [isRelSigmaKb_rename, isRelSigmaKb_subst]; exact hφf) hΔ1) dr
      have hsub := relLKB_cutEqSubstR hΔ1 relZeroTerm (.var 0) φL hφL
        (relLKB_eqSymm hΔ1 (.var 0) relZeroTerm
          (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl)))
        d0w
      rwa [hφLx] at hsub
    · apply RelLKBProof.cut (.le relOneTerm (.var 0)) (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
      · exact relLKB_neZeroToOneLe hΔ1φ (.var 0) List.mem_cons_self
      · exact .weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (fun _ h => h) hΔ1φ ds


end PNP.BussHierarchyArbitraryLevel
