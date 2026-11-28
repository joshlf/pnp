/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithmeticCollapseCore

/-!
# Arbitrary-Level Bounded Arithmetic Hierarchy Core (`Sⁱ₂`, `Tⁱ₂`, `S₂`, `FP^{Σᵖᵢ}`, `PLS^{Σᵖᵢ}`)

This module generalizes Samuel Buss's (1986) bounded-arithmetic hierarchy and Jan Krajíček's (1995)
oracle-complexity correspondence from fixed low levels (`S¹₂`, `T¹₂`, `S²₂`) to **every level
`i : Nat` simultaneously**, completely constructively (zero `Classical.choice`):

1. **Section 1 — Arbitrary-Level Bounded Quantifier Hierarchy (`IsSigmaKb`, `IsPiKb`, `IsLowerKb`),
   Constructive Decidability (`evalBussFormBool`), and Universal De Morgan Dualization (`dualNegK`):**
   - Extends `PNP.BoundedArithmeticCollapseCore`'s `IsSigmaKb` / `IsPiKb` with the uniform lower
     class `IsLowerKb i` (`Σ₀ᵇ` at `i = 0`, `Σᵢ₋₁ᵇ ∪ Πᵢ₋₁ᵇ` at `i ≥ 1`), renaming/substitution
     invariance, monotonicity across all levels `i ≤ j`, and `IsSigmaKb (i + 1) (halvingPred t φ)`.
   - Provides a choice-free computable evaluator `evalBussFormBool` matching `Sat` for every
     `BussForm ctx`, and a level-uniform De Morgan dual `dualNegK` mapping `Πₖᵇ` into `Σₖᵇ`
     for every `k ≥ 1`.
2. **Section 2 — Pure `PV₁` Binary-Prefix & MSB-Transcript Primitives (`HierBasicAx`):**
   - Constructs pure Cobham `PV₁` functions `subBitLenFunc`, `prefixBitsFunc` (`t / 2^(|t| - k)`),
     `allOnesFunc` (`2^(|t| + 1) - 1`), `msbBitFunc`, `msbPrefixFunc`, and `flipMsbZeroTailFunc`,
     together with quantifier-free (`Σ₀ᵇ`) sound identities `HierBasicAx`.
3. **Section 3 — Parametric Sequent Calculi `Si2Proof i` (`Sⁱ₂`), `Ti2Proof i` (`Tⁱ₂`),
   `Ti2ConservProof i`, `S2Proof` (`S₂`), Universal Soundness, and Theorem 1 (`Sⁱ₂ ⊆ Tⁱ₂ ⊆ Sⁱ⁺¹₂`):**
   - Defines free-cut-free Gentzen `LKB` calculi `Si2Proof i` (`Σᵢᵇ-PIND`), `Ti2Proof i` (linear
     `Σᵢᵇ-IND` only), `Ti2ConservProof i` (`Σᵢ₊₁ᵇ` sequents with linear `Σᵢᵇ-IND` only), and
     `S2Proof` (`⋃ᵢ Sⁱ₂`).
   - Proves embeddings from `S12Proof`, `T12Proof`, and `S22Proof`, universal standard-model
     soundness (`si2_sound`, `ti2_sound`, `ti2Conserv_sound`, `s2_sound`), term-substitution
     admissibility (`ti2_subst`), **Theorem 1A (`si2_to_ti2`)** deriving `Σᵢᵇ-PIND` from linear
     `Σᵢᵇ-IND` via `prefixBitsTerm`, **Theorem 1B (`ti2_to_si2_succ`, `ti2Conserv_to_si2_succ`)**
     deriving linear `Σᵢᵇ-IND` from `Σᵢ₊₁ᵇ-PIND` on `halvingPred`, and **`s2_eq_union_ti2`**
     (`S₂ = ⋃ᵢ Sⁱ₂ = ⋃ᵢ Tⁱ₂`).
4. **Section 4 — Parametric Level-`i` Oracle Classes (`SigmaPOrc`, `OraclePV1Func_i`,
   `binSearchMax_i`, `binSearchLog_i`, `OraclePLSInstance`, `SyntacticPLSInstance`):**
   - Formalizes alternating-quantifier `Σᵖᵢ` predicates (`SigmaPOrcPred`, `SigmaPOrc`),
     adaptive oracle Cobham functions `OraclePV1Func_i lvl` (`FP^{Σᵖ_lvl}` with polynomial output
     bit-length and polynomial oracle query bounds, exact `lvl = 0` compilation to clocked
     `BinaryMachine` `BMPolyTimeFn`, and `O(|bd|)` / `O(log |t|)` binary search), and both
     semantic `OraclePLSInstance` (`PLS^{Σᵖ_lvl}`) and syntactic `SyntacticPLSInstance i`
     (`PLS^{Σᵖ_{i-1}}`) local-search classes.

## Scope Notes

- `Si2Proof i`, `Ti2Proof i`, and `Ti2ConservProof i` formalize free-cut-free Gentzen sequent
  calculi directly (with `Σᵢᵇ`-cut or `Σᵢ₊₁ᵇ`-cut as normal form); Gentzen free-cut elimination
  from arbitrary unbounded-formula cuts is assumed as the normal-form presentation.
- `HierBasicAx` extends `ArithBasicAx` solely with sound quantifier-free (`Σ₀ᵇ`) identities for
  pure `PV₁` binary-prefix and MSB-bit-manipulation terms.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithHierarchyCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Arbitrary-Level Bounded Hierarchy, Decidability, and Dualization -/

/-- Decidable syntactic membership predicate for the lower level `Σᵢ₋₁ᵇ ∪ Πᵢ₋₁ᵇ` permitted under
negation and implication antecedents in `Σᵢᵇ` (`Σ₀ᵇ` when `i = 0`). -/
def IsLowerKb : Nat → {ctx : Nat} → BussForm ctx → Bool
  | 0, _, φ => IsSigma0b φ
  | k + 1, _, φ => IsSigmaKb k φ || IsPiKb k φ

/-- Every formula in a sequent list belongs to `Σᵢᵇ` (`IsSigmaKb i = true`). -/
def AllSigmaKb (i : Nat) {ctx : Nat} (Γ : List (BussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsSigmaKb i φ = true

/-- Base characterization `IsLowerKb 0 = IsSigma0b`. -/
@[simp] theorem isLowerKb_zero {ctx : Nat} (φ : BussForm ctx) :
    IsLowerKb 0 φ = IsSigma0b φ := rfl

/-- Level-1 characterization `IsLowerKb 1 φ = IsSigma0b φ`. -/
@[simp] theorem isLowerKb_one {ctx : Nat} (φ : BussForm ctx) :
    IsLowerKb 1 φ = IsSigma0b φ := by
  simp only [IsLowerKb, isSigmaKb_zero, isPiKb_zero, Bool.or_self]

/-- Level-2 characterization `IsLowerKb 2 φ = IsSigma1bOrPi1b φ`. -/
@[simp] theorem isLowerKb_two {ctx : Nat} (φ : BussForm ctx) :
    IsLowerKb 2 φ = IsSigma1bOrPi1b φ := by
  simp only [IsLowerKb, isSigmaKb_one, isPiKb_one, IsSigma1bOrPi1b]

/-- Every `Σₖᵇ` formula belongs to `Σₖ₊₁ᵇ`. -/
theorem isSigmaKb_succ {k ctx : Nat} {φ : BussForm ctx} (h : IsSigmaKb k φ = true) :
    IsSigmaKb (k + 1) φ = true :=
  ((isSigmaKb_piKb_mono k φ).1 h).1

/-- Every `Πₖᵇ` formula belongs to `Πₖ₊₁ᵇ`. -/
theorem isPiKb_succ {k ctx : Nat} {φ : BussForm ctx} (h : IsPiKb k φ = true) :
    IsPiKb (k + 1) φ = true :=
  ((isSigmaKb_piKb_mono k φ).2 h).2

/-- Every `Πₖᵇ` formula belongs to `Σₖ₊₁ᵇ`. -/
theorem isSigmaKb_succ_of_isPiKb {k ctx : Nat} {φ : BussForm ctx} (h : IsPiKb k φ = true) :
    IsSigmaKb (k + 1) φ = true :=
  ((isSigmaKb_piKb_mono k φ).2 h).1

/-- Every `Σₖᵇ` formula belongs to `Πₖ₊₁ᵇ`. -/
theorem isPiKb_succ_of_isSigmaKb {k ctx : Nat} {φ : BussForm ctx} (h : IsSigmaKb k φ = true) :
    IsPiKb (k + 1) φ = true :=
  ((isSigmaKb_piKb_mono k φ).1 h).2

/-- Monotonicity of `IsSigmaKb` along arbitrary `i ≤ j`. -/
theorem isSigmaKb_mono {i j ctx : Nat} (hij : i ≤ j) {φ : BussForm ctx}
    (h : IsSigmaKb i φ = true) : IsSigmaKb j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact isSigmaKb_succ ih

/-- Monotonicity of `IsPiKb` along arbitrary `i ≤ j`. -/
theorem isPiKb_mono {i j ctx : Nat} (hij : i ≤ j) {φ : BussForm ctx}
    (h : IsPiKb i φ = true) : IsPiKb j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact isPiKb_succ ih

/-- Every `Σ₀ᵇ` formula belongs to `Σᵢᵇ` for every `i : Nat`. -/
theorem isSigmaKb_of_isSigma0b (i : Nat) {ctx : Nat} {φ : BussForm ctx}
    (h : IsSigma0b φ = true) : IsSigmaKb i φ = true :=
  isSigmaKb_mono (Nat.zero_le i) (by rwa [isSigmaKb_zero])

/-- Every `Σ₀ᵇ` formula belongs to `Πᵢᵇ` for every `i : Nat`. -/
theorem isPiKb_of_isSigma0b (i : Nat) {ctx : Nat} {φ : BussForm ctx}
    (h : IsSigma0b φ = true) : IsPiKb i φ = true :=
  isPiKb_mono (Nat.zero_le i) (by rwa [isPiKb_zero])

/-- Every `Σ₀ᵇ` formula belongs to `IsLowerKb i` for every `i : Nat`. -/
theorem isLowerKb_of_isSigma0b (i : Nat) {ctx : Nat} {φ : BussForm ctx}
    (h : IsSigma0b φ = true) : IsLowerKb i φ = true := by
  cases i with
  | zero => exact h
  | succ k =>
      simp only [IsLowerKb, Bool.or_eq_true]
      exact Or.inl (isSigmaKb_of_isSigma0b k h)

/-- Every `Σᵢᵇ` formula belongs to `IsLowerKb (i + 1)`. -/
theorem isLowerKb_succ_of_isSigmaKb {i ctx : Nat} {φ : BussForm ctx}
    (h : IsSigmaKb i φ = true) : IsLowerKb (i + 1) φ = true := by
  simp only [IsLowerKb, Bool.or_eq_true]; exact Or.inl h

/-- Every `Πᵢᵇ` formula belongs to `IsLowerKb (i + 1)`. -/
theorem isLowerKb_succ_of_isPiKb {i ctx : Nat} {φ : BussForm ctx}
    (h : IsPiKb i φ = true) : IsLowerKb (i + 1) φ = true := by
  simp only [IsLowerKb, Bool.or_eq_true]; exact Or.inr h

/-- Monotonicity of `IsLowerKb` along `i ↦ i + 1`. -/
theorem isLowerKb_succ {i ctx : Nat} {φ : BussForm ctx}
    (h : IsLowerKb i φ = true) : IsLowerKb (i + 1) φ = true := by
  cases i with
  | zero => exact isLowerKb_of_isSigma0b 1 h
  | succ k =>
      simp only [IsLowerKb, Bool.or_eq_true] at h ⊢
      rcases h with hs | hp
      · exact Or.inl (isSigmaKb_succ hs)
      · exact Or.inr (isPiKb_succ hp)

/-- Monotonicity of `IsLowerKb` along arbitrary `i ≤ j`. -/
theorem isLowerKb_mono {i j ctx : Nat} (hij : i ≤ j) {φ : BussForm ctx}
    (h : IsLowerKb i φ = true) : IsLowerKb j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact isLowerKb_succ ih

/-- Every `IsLowerKb i` formula belongs to `Σᵢᵇ`. -/
theorem isSigmaKb_of_isLowerKb {i ctx : Nat} {φ : BussForm ctx}
    (h : IsLowerKb i φ = true) : IsSigmaKb i φ = true := by
  cases i with
  | zero => rwa [isSigmaKb_zero]
  | succ k =>
      simp only [IsLowerKb, Bool.or_eq_true] at h
      rcases h with hs | hp
      · exact isSigmaKb_succ hs
      · exact isSigmaKb_succ_of_isPiKb hp

/-- Negation of any `IsLowerKb i` formula lies in `Σᵢᵇ`. -/
theorem isSigmaKb_neg_of_isLowerKb {i ctx : Nat} {φ : BussForm ctx}
    (h : IsLowerKb i φ = true) : IsSigmaKb i (.neg φ) = true := by
  match i with
  | 0 => exact h
  | 1 => simpa only [isLowerKb_one, isSigmaKb_one, IsSigma1b] using h
  | 2 => simpa only [isLowerKb_two, IsSigma1bOrPi1b, isSigmaKb_two, IsSigma2b] using h
  | k + 3 => simpa only [IsLowerKb, IsSigmaKb] using h

/-- Uniform unfolding of `IsSigmaKb i (.neg φ) = IsLowerKb i φ`. -/
theorem isSigmaKb_neg_eq {i ctx : Nat} (φ : BussForm ctx) :
    IsSigmaKb i (.neg φ) = IsLowerKb i φ := by
  match i with
  | 0 | _ + 3 => rfl
  | 1 => simp only [isSigmaKb_one, IsSigma1b, isLowerKb_one]
  | 2 => simp only [isSigmaKb_two, IsSigma2b, isLowerKb_two, IsSigma1bOrPi1b]

/-- Uniform unfolding of `IsSigmaKb i (.conj φ ψ)`. -/
theorem isSigmaKb_conj_eq {i ctx : Nat} (φ ψ : BussForm ctx) :
    IsSigmaKb i (.conj φ ψ) = (IsSigmaKb i φ && IsSigmaKb i ψ) := by
  match i with
  | 0 => simp only [isSigmaKb_zero, IsSigma0b]
  | 1 => simp only [isSigmaKb_one, IsSigma1b]
  | 2 => simp only [isSigmaKb_two, IsSigma2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsSigmaKb i (.disj φ ψ)`. -/
theorem isSigmaKb_disj_eq {i ctx : Nat} (φ ψ : BussForm ctx) :
    IsSigmaKb i (.disj φ ψ) = (IsSigmaKb i φ && IsSigmaKb i ψ) := by
  match i with
  | 0 => simp only [isSigmaKb_zero, IsSigma0b]
  | 1 => simp only [isSigmaKb_one, IsSigma1b]
  | 2 => simp only [isSigmaKb_two, IsSigma2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsSigmaKb i (.impl φ ψ)`. -/
theorem isSigmaKb_impl_eq {i ctx : Nat} (φ ψ : BussForm ctx) :
    IsSigmaKb i (.impl φ ψ) = (IsLowerKb i φ && IsSigmaKb i ψ) := by
  match i with
  | 0 => simp only [isSigmaKb_zero, IsSigma0b, IsLowerKb]
  | 1 => simp only [isSigmaKb_one, IsSigma1b, isLowerKb_one]
  | 2 => simp only [isSigmaKb_two, IsSigma2b, isLowerKb_two, IsSigma1bOrPi1b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsSigmaKb (i + 1) (.exB t φ)`. -/
theorem isSigmaKb_exB_succ_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsSigmaKb (i + 1) (.exB t φ) = IsSigmaKb (i + 1) φ := by
  match i with
  | 0 => change IsSigmaKb 1 (.exB t φ) = IsSigmaKb 1 φ; simp only [isSigmaKb_one, IsSigma1b]
  | 1 => change IsSigmaKb 2 (.exB t φ) = IsSigmaKb 2 φ; simp only [isSigmaKb_two, IsSigma2b]
  | _ + 2 => rfl

/-- Uniform unfolding of `IsSigmaKb (i + 2) (.allB t φ)`. -/
theorem isSigmaKb_allB_succ2_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsSigmaKb (i + 2) (.allB t φ) = IsPiKb (i + 1) φ := by
  match i with
  | 0 => change IsSigmaKb 2 (.allB t φ) = IsPiKb 1 φ; simp only [isSigmaKb_two, IsSigma2b, isPiKb_one]
  | _ + 1 => rfl

/-- Uniform unfolding of `IsSigmaKb i (.exSharp t φ)`. -/
theorem isSigmaKb_exSharp_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsSigmaKb i (.exSharp t φ) = IsSigmaKb i φ := by
  match i with
  | 0 => simp only [isSigmaKb_zero, IsSigma0b]
  | 1 => simp only [isSigmaKb_one, IsSigma1b]
  | 2 => simp only [isSigmaKb_two, IsSigma2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsSigmaKb i (.allSharp t φ)`. -/
theorem isSigmaKb_allSharp_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsSigmaKb i (.allSharp t φ) = IsSigmaKb i φ := by
  match i with
  | 0 => simp only [isSigmaKb_zero, IsSigma0b]
  | 1 => simp only [isSigmaKb_one, IsSigma1b]
  | 2 => simp only [isSigmaKb_two, IsSigma2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsPiKb i (.conj φ ψ)`. -/
theorem isPiKb_conj_eq {i ctx : Nat} (φ ψ : BussForm ctx) :
    IsPiKb i (.conj φ ψ) = (IsPiKb i φ && IsPiKb i ψ) := by
  match i with
  | 0 => simp only [isPiKb_zero, IsSigma0b]
  | 1 => simp only [isPiKb_one, IsPi1b]
  | 2 => simp only [isPiKb_two, IsPi2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsPiKb i (.disj φ ψ)`. -/
theorem isPiKb_disj_eq {i ctx : Nat} (φ ψ : BussForm ctx) :
    IsPiKb i (.disj φ ψ) = (IsPiKb i φ && IsPiKb i ψ) := by
  match i with
  | 0 => simp only [isPiKb_zero, IsSigma0b]
  | 1 => simp only [isPiKb_one, IsPi1b]
  | 2 => simp only [isPiKb_two, IsPi2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsPiKb (i + 1) (.allB t φ)`. -/
theorem isPiKb_allB_succ_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsPiKb (i + 1) (.allB t φ) = IsPiKb (i + 1) φ := by
  match i with
  | 0 => change IsPiKb 1 (.allB t φ) = IsPiKb 1 φ; simp only [isPiKb_one, IsPi1b]
  | 1 => change IsPiKb 2 (.allB t φ) = IsPiKb 2 φ; simp only [isPiKb_two, IsPi2b]
  | _ + 2 => rfl

/-- Uniform unfolding of `IsPiKb i (.exSharp t φ)`. -/
theorem isPiKb_exSharp_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsPiKb i (.exSharp t φ) = IsPiKb i φ := by
  match i with
  | 0 => simp only [isPiKb_zero, IsSigma0b]
  | 1 => simp only [isPiKb_one, IsPi1b]
  | 2 => simp only [isPiKb_two, IsPi2b]
  | _ + 3 => rfl

/-- Uniform unfolding of `IsPiKb i (.allSharp t φ)`. -/
theorem isPiKb_allSharp_eq {i ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    IsPiKb i (.allSharp t φ) = IsPiKb i φ := by
  match i with
  | 0 => simp only [isPiKb_zero, IsSigma0b]
  | 1 => simp only [isPiKb_one, IsPi1b]
  | 2 => simp only [isPiKb_two, IsPi2b]
  | _ + 3 => rfl

/-- `IsPi2b` is invariant under variable renaming. -/
@[simp] theorem isPi2b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsPi2b (φ.rename r) = IsPi2b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, r, .neg φ => isSigma2b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isPi2b_rename r φ) (isPi2b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma2b_rename r φ) (isPi2b_rename r ψ)
  | _, _, r, .exB _ φ => isSigma1b_rename (liftRen r) φ
  | _, _, r, .allB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isPi2b_rename (liftRen r) φ

/-- `IsPi2b` is invariant under term substitution. -/
@[simp] theorem isPi2b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsPi2b (φ.subst σ) = IsPi2b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => isSigma2b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isPi2b_subst σ φ) (isPi2b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma2b_subst σ φ) (isPi2b_subst σ ψ)
  | _, _, σ, .exB _ φ => isSigma1b_subst (liftSubst σ) φ
  | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isPi2b_subst (liftSubst σ) φ

/-- Simultaneous renaming invariance of `IsSigmaKb` and `IsPiKb` for every level `k : Nat`. -/
theorem isSigmaKb_piKb_rename : ∀ (k : Nat) {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsSigmaKb k (φ.rename r) = IsSigmaKb k φ ∧ IsPiKb k (φ.rename r) = IsPiKb k φ
  | 0, _, _, r, φ => by simp only [isSigmaKb_zero, isPiKb_zero, isSigma0b_rename, and_self]
  | 1, _, _, r, φ => by
      simp only [isSigmaKb_one, isPiKb_one, isSigma1b_rename, isPi1b_rename, and_self]
  | 2, _, _, r, φ => by
      simp only [isSigmaKb_two, isPiKb_two, isSigma2b_rename, isPi2b_rename, and_self]
  | k + 3, _, ctx₂, r, φ => by
      have ihk := fun {c₁ c₂ : Nat} (r' : Fin c₁ → Fin c₂) (ψ : BussForm c₁) =>
        isSigmaKb_piKb_rename (k + 2) r' ψ
      induction φ generalizing ctx₂ with
      | bot | top | eq _ _ | le _ _ => exact ⟨rfl, rfl⟩
      | neg ψ _ =>
          have h := ihk r ψ
          simp only [BussForm.rename, IsSigmaKb, IsPiKb, h.1, h.2, and_self]
      | conj ψ χ ih1 ih2 | disj ψ χ ih1 ih2 =>
          have h1 := ih1 ctx₂ r; have h2 := ih2 ctx₂ r
          simp only [BussForm.rename, IsSigmaKb, IsPiKb, h1.1, h1.2, h2.1, h2.2, and_self]
      | impl ψ χ _ ih2 =>
          have h1 := ihk r ψ; have h2 := ih2 ctx₂ r
          simp only [BussForm.rename, IsSigmaKb, IsPiKb, h1.1, h1.2, h2.1, h2.2, and_self]
      | exB _ ψ ih =>
          have h1 := ih (ctx₂ + 1) (liftRen r); have h2 := ihk (liftRen r) ψ
          simp only [BussForm.rename, IsSigmaKb, IsPiKb, h1.1, h2.1, and_self]
      | allB _ ψ ih =>
          have h1 := ih (ctx₂ + 1) (liftRen r); have h2 := ihk (liftRen r) ψ
          simp only [BussForm.rename, IsSigmaKb, IsPiKb, h1.2, h2.2, and_self]
      | exSharp _ ψ ih | allSharp _ ψ ih =>
          have h1 := ih (ctx₂ + 1) (liftRen r)
          simp only [BussForm.rename, IsSigmaKb, IsPiKb, h1.1, h1.2, and_self]

/-- `IsSigmaKb` is invariant under variable renaming. -/
@[simp] theorem isSigmaKb_rename (k : Nat) {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁) :
    IsSigmaKb k (φ.rename r) = IsSigmaKb k φ :=
  (isSigmaKb_piKb_rename k r φ).1

/-- `IsPiKb` is invariant under variable renaming. -/
@[simp] theorem isPiKb_rename (k : Nat) {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁) :
    IsPiKb k (φ.rename r) = IsPiKb k φ :=
  (isSigmaKb_piKb_rename k r φ).2

/-- `IsLowerKb` is invariant under variable renaming. -/
@[simp] theorem isLowerKb_rename (k : Nat) {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁) :
    IsLowerKb k (φ.rename r) = IsLowerKb k φ := by
  cases k with
  | zero => exact isSigma0b_rename r φ
  | succ j => simp only [IsLowerKb, isSigmaKb_rename, isPiKb_rename]

/-- Simultaneous substitution invariance of `IsSigmaKb` and `IsPiKb` for every level `k : Nat`. -/
theorem isSigmaKb_piKb_subst : ∀ (k : Nat) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (φ : BussForm ctx₁),
    IsSigmaKb k (φ.subst σ) = IsSigmaKb k φ ∧ IsPiKb k (φ.subst σ) = IsPiKb k φ
  | 0, _, _, σ, φ => by simp only [isSigmaKb_zero, isPiKb_zero, isSigma0b_subst, and_self]
  | 1, _, _, σ, φ => by
      simp only [isSigmaKb_one, isPiKb_one, isSigma1b_subst, isPi1b_subst, and_self]
  | 2, _, _, σ, φ => by
      simp only [isSigmaKb_two, isPiKb_two, isSigma2b_subst, isPi2b_subst, and_self]
  | k + 3, _, ctx₂, σ, φ => by
      have ihk := fun {c₁ c₂ : Nat} (σ' : Fin c₁ → PV1Term false c₂) (ψ : BussForm c₁) =>
        isSigmaKb_piKb_subst (k + 2) σ' ψ
      induction φ generalizing ctx₂ with
      | bot | top | eq _ _ | le _ _ => exact ⟨rfl, rfl⟩
      | neg ψ _ =>
          have h := ihk σ ψ
          simp only [BussForm.subst, IsSigmaKb, IsPiKb, h.1, h.2, and_self]
      | conj ψ χ ih1 ih2 | disj ψ χ ih1 ih2 =>
          have h1 := ih1 ctx₂ σ; have h2 := ih2 ctx₂ σ
          simp only [BussForm.subst, IsSigmaKb, IsPiKb, h1.1, h1.2, h2.1, h2.2, and_self]
      | impl ψ χ _ ih2 =>
          have h1 := ihk σ ψ; have h2 := ih2 ctx₂ σ
          simp only [BussForm.subst, IsSigmaKb, IsPiKb, h1.1, h1.2, h2.1, h2.2, and_self]
      | exB _ ψ ih =>
          have h1 := ih (ctx₂ + 1) (liftSubst σ); have h2 := ihk (liftSubst σ) ψ
          simp only [BussForm.subst, IsSigmaKb, IsPiKb, h1.1, h2.1, and_self]
      | allB _ ψ ih =>
          have h1 := ih (ctx₂ + 1) (liftSubst σ); have h2 := ihk (liftSubst σ) ψ
          simp only [BussForm.subst, IsSigmaKb, IsPiKb, h1.2, h2.2, and_self]
      | exSharp _ ψ ih | allSharp _ ψ ih =>
          have h1 := ih (ctx₂ + 1) (liftSubst σ)
          simp only [BussForm.subst, IsSigmaKb, IsPiKb, h1.1, h1.2, and_self]

/-- `IsSigmaKb` is invariant under term substitution. -/
@[simp] theorem isSigmaKb_subst (k : Nat) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (φ : BussForm ctx₁) :
    IsSigmaKb k (φ.subst σ) = IsSigmaKb k φ :=
  (isSigmaKb_piKb_subst k σ φ).1

/-- `IsPiKb` is invariant under term substitution. -/
@[simp] theorem isPiKb_subst (k : Nat) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (φ : BussForm ctx₁) :
    IsPiKb k (φ.subst σ) = IsPiKb k φ :=
  (isSigmaKb_piKb_subst k σ φ).2

/-- `IsLowerKb` is invariant under term substitution. -/
@[simp] theorem isLowerKb_subst (k : Nat) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (φ : BussForm ctx₁) :
    IsLowerKb k (φ.subst σ) = IsLowerKb k φ := by
  cases k with
  | zero => exact isSigma0b_subst σ φ
  | succ j => simp only [IsLowerKb, isSigmaKb_subst, isPiKb_subst]

/-- Empty sequent list trivially satisfies `AllSigmaKb i`. -/
theorem allSigmaKb_nil (i ctx : Nat) : AllSigmaKb i (ctx := ctx) [] :=
  fun _ h => absurd h (List.not_mem_nil)

/-- Cons closure for `AllSigmaKb i`. -/
theorem allSigmaKb_cons {i ctx : Nat} {φ : BussForm ctx} {Δ : List (BussForm ctx)}
    (hφ : IsSigmaKb i φ = true) (hΔ : AllSigmaKb i Δ) : AllSigmaKb i (φ :: Δ) :=
  fun ψ hmem => (List.mem_cons.mp hmem).elim (fun h => h ▸ hφ) (hΔ ψ)

/-- Lifting `AllSigmaKb i Δ` along `i ≤ j`. -/
theorem allSigmaKb_mono {i j ctx : Nat} (hij : i ≤ j) {Δ : List (BussForm ctx)}
    (h : AllSigmaKb i Δ) : AllSigmaKb j Δ :=
  fun φ hmem => isSigmaKb_mono hij (h φ hmem)

/-- `AllSigmaKb i` is preserved under `List.map (·.rename r)`. -/
theorem allSigmaKb_map_rename {i ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    {Δ : List (BussForm ctx₁)} (h : AllSigmaKb i Δ) :
    AllSigmaKb i (Δ.map (·.rename r)) := by
  intro ψ hmem
  rcases List.mem_map.mp hmem with ⟨φ, hφ, rfl⟩
  rw [isSigmaKb_rename]; exact h φ hφ

/-- `AllSigmaKb i` is preserved under `List.map (·.subst σ)`. -/
theorem allSigmaKb_map_subst {i ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    {Δ : List (BussForm ctx₁)} (h : AllSigmaKb i Δ) :
    AllSigmaKb i (Δ.map (·.subst σ)) := by
  intro ψ hmem
  rcases List.mem_map.mp hmem with ⟨φ, hφ, rfl⟩
  rw [isSigmaKb_subst]; exact h φ hφ

/-- General level-`(i + 1)` syntactic membership of Buss's binary-search interval-halving
predicate `halvingPred t φ` whenever `φ ∈ Σᵢᵇ` (for every `i : Nat`, including `i = 0`). -/
theorem isSigmaKb_halvingPred {i ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigmaKb i φ = true) : IsSigmaKb (i + 1) (halvingPred t φ) = true := by
  dsimp only [halvingPred]
  rw [isSigmaKb_exB_succ_eq, isSigmaKb_conj_eq, Bool.and_eq_true,
    isSigmaKb_rename, isSigmaKb_neg_eq, isLowerKb_subst]
  exact ⟨isSigmaKb_succ hφ, isLowerKb_succ_of_isSigmaKb hφ⟩

/-! ### Choice-Free Computable Evaluator (`evalBussFormBool`) and Universal Dualization (`dualNegK`) -/

/-- Choice-free computable Boolean evaluator for every bounded-arithmetic formula `BussForm ctx`
in the standard model `Nat`. -/
def evalBussFormBool : ∀ {ctx : Nat}, (Fin ctx → Nat) → BussForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, .neg φ => !(evalBussFormBool ρ φ)
  | _, ρ, .conj φ ψ => evalBussFormBool ρ φ && evalBussFormBool ρ ψ
  | _, ρ, .disj φ ψ => evalBussFormBool ρ φ || evalBussFormBool ρ ψ
  | _, ρ, .impl φ ψ => !(evalBussFormBool ρ φ) || evalBussFormBool ρ ψ
  | _, ρ, .exB t φ =>
      (List.range (evalTermPure ρ t + 1)).any (fun y => evalBussFormBool (consEnv y ρ) φ)
  | _, ρ, .allB t φ =>
      (List.range (evalTermPure ρ t + 1)).all (fun y => evalBussFormBool (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun y => evalBussFormBool (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun y => evalBussFormBool (consEnv y ρ) φ)

/-- Exact correspondence between computable `evalBussFormBool` and standard-model satisfaction `Sat`
for every `BussForm ctx` (completely constructive, zero `Classical.choice`). -/
theorem evalBussFormBool_iff_sat : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    evalBussFormBool ρ φ = true ↔ Sat ρ φ
  | _, _, .bot => by simp [evalBussFormBool, Sat]
  | _, _, .top => by simp [evalBussFormBool, Sat]
  | _, ρ, .eq t₁ t₂ => by simp only [evalBussFormBool, Sat, evalTermPure]; exact decide_eq_true_iff
  | _, ρ, .le t₁ t₂ => by simp only [evalBussFormBool, Sat, evalTermPure]; exact decide_eq_true_iff
  | _, ρ, .neg φ => by
      simp only [evalBussFormBool, Sat, Bool.not_eq_true']
      have ih := evalBussFormBool_iff_sat ρ φ
      cases h : evalBussFormBool ρ φ with
      | true => simp [ih.mp h]
      | false =>
          constructor
          · intro _ hsat; have ht := ih.mpr hsat; rw [h] at ht; cases ht
          · intro _; rfl
  | _, ρ, .conj φ ψ => by
      simp only [evalBussFormBool, Sat, Bool.and_eq_true,
        evalBussFormBool_iff_sat ρ φ, evalBussFormBool_iff_sat ρ ψ]
  | _, ρ, .disj φ ψ => by
      simp only [evalBussFormBool, Sat, Bool.or_eq_true,
        evalBussFormBool_iff_sat ρ φ, evalBussFormBool_iff_sat ρ ψ]
  | _, ρ, .impl φ ψ => by
      simp only [evalBussFormBool, Sat, Bool.or_eq_true, Bool.not_eq_true']
      have ih1 := evalBussFormBool_iff_sat ρ φ
      have ih2 := evalBussFormBool_iff_sat ρ ψ
      cases h1 : evalBussFormBool ρ φ with
      | false =>
          constructor
          · intro _ hsat; have ht := ih1.mpr hsat; rw [h1] at ht; cases ht
          · intro _; exact Or.inl rfl
      | true =>
          simp only [Bool.true_eq_false, false_or, ih2]
          exact ⟨fun h _ => h, fun h => h (ih1.mp h1)⟩
  | _, ρ, .exB t φ => by
      simp only [evalBussFormBool, Sat, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨y, hy, hsat⟩
        exact ⟨y, by omega, (evalBussFormBool_iff_sat (consEnv y ρ) φ).mp hsat⟩
      · rintro ⟨y, hy, hsat⟩
        exact ⟨y, by omega, (evalBussFormBool_iff_sat (consEnv y ρ) φ).mpr hsat⟩
  | _, ρ, .allB t φ => by
      simp only [evalBussFormBool, Sat, List.all_eq_true, List.mem_range]
      constructor
      · intro h y hy
        exact (evalBussFormBool_iff_sat (consEnv y ρ) φ).mp (h y (by omega))
      · intro h y hy
        exact (evalBussFormBool_iff_sat (consEnv y ρ) φ).mpr (h y (by omega))
  | _, ρ, .exSharp t φ => by
      simp only [evalBussFormBool, Sat, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨y, hy, hsat⟩
        exact ⟨y, by omega, (evalBussFormBool_iff_sat (consEnv y ρ) φ).mp hsat⟩
      · rintro ⟨y, hy, hsat⟩
        exact ⟨y, by omega, (evalBussFormBool_iff_sat (consEnv y ρ) φ).mpr hsat⟩
  | _, ρ, .allSharp t φ => by
      simp only [evalBussFormBool, Sat, List.all_eq_true, List.mem_range]
      constructor
      · intro h y hy
        exact (evalBussFormBool_iff_sat (consEnv y ρ) φ).mp (h y (by omega))
      · intro h y hy
        exact (evalBussFormBool_iff_sat (consEnv y ρ) φ).mpr (h y (by omega))

/-- Choice-free excluded middle for standard-model satisfaction `Sat ρ φ`. -/
theorem sat_em {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) :
    Sat ρ φ ∨ ¬ Sat ρ φ := by
  cases h : evalBussFormBool ρ φ with
  | true => exact Or.inl ((evalBussFormBool_iff_sat ρ φ).mp h)
  | false =>
      exact Or.inr fun hsat => by
        have ht := (evalBussFormBool_iff_sat ρ φ).mpr hsat
        rw [h] at ht; cases ht

/-- `evalBussFormBool ρ φ = false` iff `¬ Sat ρ φ`. -/
theorem evalBussFormBool_eq_false_iff_not_sat {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) :
    evalBussFormBool ρ φ = false ↔ ¬ Sat ρ φ := by
  rw [← evalBussFormBool_iff_sat ρ φ]
  cases evalBussFormBool ρ φ <;> simp

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (by decide)
  · exact absurd (h.mp rfl) (by decide)
  · rfl

/-- `evalBussFormBool` coincides with `evalSigma0b` on sharply bounded formulas. -/
theorem evalBussFormBool_eq_evalSigma0b {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h0 : IsSigma0b φ = true) : evalBussFormBool ρ φ = evalSigma0b ρ φ :=
  bool_eq_of_iff (by rw [evalBussFormBool_iff_sat, evalSigma0b_iff_sat ρ h0])

/-- `evalBussFormBool` commutes with variable renaming. -/
theorem evalBussFormBool_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (φ : BussForm ctx₁) :
    evalBussFormBool ρ (φ.rename r) = evalBussFormBool (fun i => ρ (r i)) φ :=
  bool_eq_of_iff (by rw [evalBussFormBool_iff_sat, evalBussFormBool_iff_sat, sat_rename])

/-- `evalBussFormBool` commutes with term substitution. -/
theorem evalBussFormBool_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (φ : BussForm ctx₁) :
    evalBussFormBool ρ (φ.subst σ) = evalBussFormBool (fun i => evalTermPure ρ (σ i)) φ :=
  bool_eq_of_iff (by rw [evalBussFormBool_iff_sat, evalBussFormBool_iff_sat, sat_subst])

/-- Level-uniform De Morgan syntactic dual negation `dualNegK` mapping every `Πₖᵇ` formula
(`k ≥ 1`) to an equivalent `Σₖᵇ` negation. -/
def dualNegK : ∀ {ctx : Nat}, BussForm ctx → BussForm ctx
  | _, .bot => .top
  | _, .top => .bot
  | _, .eq t₁ t₂ => .neg (.eq t₁ t₂)
  | _, .le t₁ t₂ => .neg (.le t₁ t₂)
  | _, .neg φ => φ
  | _, .conj φ ψ => .disj (dualNegK φ) (dualNegK ψ)
  | _, .disj φ ψ => .conj (dualNegK φ) (dualNegK ψ)
  | _, .impl φ ψ => .conj φ (dualNegK ψ)
  | _, .exB t φ => .neg (.exB t φ)
  | _, .allB t φ => .exB t (dualNegK φ)
  | _, .exSharp t φ => .allSharp t (dualNegK φ)
  | _, .allSharp t φ => .exSharp t (dualNegK φ)

/-- For every level `k ≥ 1` and every `Πₖᵇ` formula `φ`, `dualNegK φ` belongs to `Σₖᵇ`. -/
theorem isSigmaKb_dualNegK : ∀ (k : Nat) {ctx : Nat} (φ : BussForm ctx),
    IsPiKb (k + 1) φ = true → IsSigmaKb (k + 1) (dualNegK φ) = true
  | k, _, .bot, _ => isSigmaKb_of_isSigma0b (k + 1) rfl
  | k, _, .top, _ => isSigmaKb_of_isSigma0b (k + 1) rfl
  | k, _, .eq _ _, _ => isSigmaKb_of_isSigma0b (k + 1) rfl
  | k, _, .le _ _, _ => isSigmaKb_of_isSigma0b (k + 1) rfl
  | k, _, .neg φ, h => by
      match k with
      | 0 =>
          change IsPiKb 1 (.neg φ) = true at h
          change IsSigmaKb 1 φ = true
          simpa only [isSigmaKb_one, isPiKb_one, IsPi1b] using h
      | 1 =>
          change IsPiKb 2 (.neg φ) = true at h
          change IsSigmaKb 2 φ = true
          simpa only [isSigmaKb_two, isPiKb_two, IsPi2b] using h
      | j + 2 =>
          simp only [IsPiKb, Bool.or_eq_true] at h
          rcases h with hs | hp
          · exact isSigmaKb_succ hs
          · exact isSigmaKb_succ_of_isPiKb hp
  | k, _, .conj φ ψ, h => by
      rw [isPiKb_conj_eq, Bool.and_eq_true] at h
      rw [dualNegK, isSigmaKb_disj_eq, Bool.and_eq_true]
      exact ⟨isSigmaKb_dualNegK k φ h.1, isSigmaKb_dualNegK k ψ h.2⟩
  | k, _, .disj φ ψ, h => by
      rw [isPiKb_disj_eq, Bool.and_eq_true] at h
      rw [dualNegK, isSigmaKb_conj_eq, Bool.and_eq_true]
      exact ⟨isSigmaKb_dualNegK k φ h.1, isSigmaKb_dualNegK k ψ h.2⟩
  | k, _, .impl φ ψ, h => by
      rw [dualNegK, isSigmaKb_conj_eq, Bool.and_eq_true]
      match k with
      | 0 =>
          rw [isPiKb_one] at h; simp only [IsPi1b, Bool.and_eq_true] at h
          exact ⟨by rw [isSigmaKb_one]; exact h.1, isSigmaKb_dualNegK 0 ψ (by rw [isPiKb_one]; exact h.2)⟩
      | 1 =>
          rw [isPiKb_two] at h; simp only [IsPi2b, Bool.and_eq_true] at h
          exact ⟨by rw [isSigmaKb_two]; exact h.1, isSigmaKb_dualNegK 1 ψ (by rw [isPiKb_two]; exact h.2)⟩
      | j + 2 =>
          simp only [IsPiKb, Bool.and_eq_true, Bool.or_eq_true] at h
          have hφ : IsSigmaKb (j + 3) φ = true :=
            h.1.elim isSigmaKb_succ isSigmaKb_succ_of_isPiKb
          exact ⟨hφ, isSigmaKb_dualNegK (j + 2) ψ h.2⟩
  | k, _, .exB t φ, h => by
      match k with
      | 0 => rw [isPiKb_one] at h; cases h
      | 1 =>
          change IsPiKb 2 (.exB t φ) = true at h
          change IsSigmaKb 2 (.neg (.exB t φ)) = true
          rw [isPiKb_two] at h
          have h1 : IsSigma1b φ = true := h
          simp only [isSigmaKb_two, IsSigma2b, IsSigma1bOrPi1b, IsSigma1b, h1, Bool.true_or]
      | j + 2 =>
          have hlo : IsSigmaKb (j + 2) φ = true := h
          have hex : IsSigmaKb (j + 2) (.exB t φ) = true := by
            rw [isSigmaKb_exB_succ_eq]; exact hlo
          rw [dualNegK, isSigmaKb_neg_eq]
          exact isLowerKb_succ_of_isSigmaKb hex
  | k, _, .allB t φ, h => by
      rw [isPiKb_allB_succ_eq] at h
      rw [dualNegK, isSigmaKb_exB_succ_eq]
      exact isSigmaKb_dualNegK k φ h
  | k, _, .exSharp t φ, h => by
      rw [isPiKb_exSharp_eq] at h
      rw [dualNegK, isSigmaKb_allSharp_eq]
      exact isSigmaKb_dualNegK k φ h
  | k, _, .allSharp t φ, h => by
      rw [isPiKb_allSharp_eq] at h
      rw [dualNegK, isSigmaKb_exSharp_eq]
      exact isSigmaKb_dualNegK k φ h

/-- Exact semantic equivalence `Sat ρ (dualNegK φ) ↔ ¬ Sat ρ φ` for every `BussForm ctx`
(100% constructive via `sat_em`). -/
theorem sat_dualNegK_iff : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    Sat ρ (dualNegK φ) ↔ ¬ Sat ρ φ
  | _, _, .bot => ⟨fun _ h => h, fun _ => trivial⟩
  | _, _, .top => ⟨fun h _ => h, fun h => h trivial⟩
  | _, _, .eq _ _ => Iff.rfl
  | _, _, .le _ _ => Iff.rfl
  | _, ρ, .neg φ => by
      simp only [dualNegK, Sat]
      exact ⟨fun h hn => hn h, fun hnn => (sat_em ρ φ).elim id (fun hn => absurd hn hnn)⟩
  | _, ρ, .conj φ ψ => by
      simp only [dualNegK, Sat, sat_dualNegK_iff ρ φ, sat_dualNegK_iff ρ ψ]
      constructor
      · rintro (h | h) ⟨h1, h2⟩
        · exact h h1
        · exact h h2
      · intro h
        rcases sat_em ρ φ with h1 | h1
        · exact Or.inr fun h2 => h ⟨h1, h2⟩
        · exact Or.inl h1
  | _, ρ, .disj φ ψ => by
      simp only [dualNegK, Sat, sat_dualNegK_iff ρ φ, sat_dualNegK_iff ρ ψ]
      exact ⟨fun ⟨h1, h2⟩ hd => hd.elim h1 h2, fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩⟩
  | _, ρ, .impl φ ψ => by
      simp only [dualNegK, Sat, sat_dualNegK_iff ρ ψ]
      constructor
      · rintro ⟨h1, h2⟩ himp; exact h2 (himp h1)
      · intro h
        rcases sat_em ρ φ with h1 | h1
        · exact ⟨h1, fun h2 => h (fun _ => h2)⟩
        · exact False.elim (h fun hφ => absurd hφ h1)
  | _, _, .exB _ _ => Iff.rfl
  | _, ρ, .allB t φ => by
      simp only [dualNegK, Sat]
      constructor
      · rintro ⟨y, hy, hdy⟩ hall
        exact (sat_dualNegK_iff (consEnv y ρ) φ).mp hdy (hall y hy)
      · intro hnot
        have hf : evalBussFormBool ρ (.allB t φ) = false :=
          (evalBussFormBool_eq_false_iff_not_sat ρ (.allB t φ)).mpr hnot
        simp only [evalBussFormBool, List.all_eq_false, List.mem_range] at hf
        rcases hf with ⟨y, hy, hfy⟩
        refine ⟨y, by omega, (sat_dualNegK_iff (consEnv y ρ) φ).mpr ?_⟩
        exact (evalBussFormBool_eq_false_iff_not_sat (consEnv y ρ) φ).mp (by
          cases hv : evalBussFormBool (consEnv y ρ) φ with
          | false => rfl
          | true => exact False.elim (hfy hv))
  | _, ρ, .exSharp t φ => by
      simp only [dualNegK, Sat]
      constructor
      · rintro hall ⟨y, hy, hφ⟩
        exact (sat_dualNegK_iff (consEnv y ρ) φ).mp (hall y hy) hφ
      · intro hnot y hy
        exact (sat_dualNegK_iff (consEnv y ρ) φ).mpr (fun hφ => hnot ⟨y, hy, hφ⟩)
  | _, ρ, .allSharp t φ => by
      simp only [dualNegK, Sat]
      constructor
      · rintro ⟨y, hy, hdy⟩ hall
        exact (sat_dualNegK_iff (consEnv y ρ) φ).mp hdy (hall y hy)
      · intro hnot
        have hf : evalBussFormBool ρ (.allSharp t φ) = false :=
          (evalBussFormBool_eq_false_iff_not_sat ρ (.allSharp t φ)).mpr hnot
        simp only [evalBussFormBool, List.all_eq_false, List.mem_range] at hf
        rcases hf with ⟨y, hy, hfy⟩
        refine ⟨y, by omega, (sat_dualNegK_iff (consEnv y ρ) φ).mpr ?_⟩
        exact (evalBussFormBool_eq_false_iff_not_sat (consEnv y ρ) φ).mp (by
          cases hv : evalBussFormBool (consEnv y ρ) φ with
          | false => rfl
          | true => exact False.elim (hfy hv))

/-! ## Section 2: Pure `PV₁` Binary-Prefix & MSB-Transcript Primitives (`HierBasicAx`) -/

/-- Pure Cobham `PV₁` function computing `(t, k) ↦ bitLen t - k` via `lrn`. -/
def subBitLenFunc : PV1Func false 2 :=
  let step : PV1Func false 3 :=
    iteFn (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 2)))
      (.proj 1)
      (.comp succFunc (fun _ => .proj 1))
  .lrn (.zero 1) step step (.proj 0)

/-- `subBitLenFunc` computes `bitLen (xs 0) - xs 1` on every pair of natural numbers. -/
theorem evalPV1Pure_subBitLenFunc (xs : Fin 2 → Nat) :
    evalPV1Pure subBitLenFunc xs = bitLen (xs 0) - xs 1 := by
  rw [subBitLenFunc, evalPV1Pure_lrn]
  have hbase : evalPV1Pure (.zero 1) (tailEnv xs) = 0 := rfl
  have hstep : (fun c p => evalPV1Pure
      (iteFn (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 2)))
        (.proj 1) (.comp succFunc (fun _ => .proj 1)))
      (consEnv c (consEnv p (tailEnv xs)))) =
      (fun c p => if bitLen c ≤ xs 1 then p else p + 1) := by
    funext c p
    simp only [evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_leB, evalPV1Pure_bitLenFunc,
      evalPV1Pure_succFunc, evalPV1Pure_proj, vec2_zero, vec2_one, consEnv_zero, consEnv_succ]
    change (if (if bitLen c ≤ xs 1 then 1 else 0) = 0 then p + 1 else p) = _
    by_cases h : bitLen c ≤ xs 1 <;> simp [h]
  have hbd : (fun c => evalPV1Pure (.proj 0) (consEnv c (tailEnv xs))) = (fun c => c) := rfl
  rw [hbase, hstep, hbd]
  have hgen : ∀ c : Nat,
      evalLRN 0 (fun c p => if bitLen c ≤ xs 1 then p else p + 1)
        (fun c p => if bitLen c ≤ xs 1 then p else p + 1) (fun c => c) c =
        bitLen c - xs 1 := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero => rw [evalLRN, bitLen_zero, Nat.zero_sub]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            rw [evalLRN]; simp only [ite_self, hih]
            have hle_self : bitLen (m + 1) ≤ m + 1 := bitLen_le_self (m + 1)
            by_cases hle : bitLen (m + 1) ≤ xs 1
            · simp only [hle, ↓reduceIte]
              have h1 : bitLen ((m + 1) / 2) - xs 1 = 0 := by omega
              have h2 : bitLen (m + 1) - xs 1 = 0 := by omega
              rw [h1, h2]; exact Nat.min_eq_left (Nat.zero_le _)
            · simp only [hle, ↓reduceIte]
              have heq : bitLen ((m + 1) / 2) - xs 1 + 1 = bitLen (m + 1) - xs 1 := by omega
              rw [heq]; exact Nat.min_eq_left (by omega)
  exact hgen (xs 0)

/-- Pure Cobham `PV₁` binary-prefix function `(t, k) ↦ t / 2 ^ (bitLen t - k)`. -/
def prefixBitsFunc : PV1Func false 2 :=
  .comp shrFunc (vec2 (.proj 0) subBitLenFunc)

/-- Syntactic `PV₁` binary-prefix term `prefixBits(t, k) = t / 2 ^ (|t| - k)`. -/
def prefixBitsTerm {ctx : Nat} (t k : PV1Term false ctx) : PV1Term false ctx :=
  .app prefixBitsFunc (vec2 t k)

/-- `prefixBitsFunc` computes `xs 0 / 2 ^ (bitLen (xs 0) - xs 1)`. -/
theorem evalPV1Pure_prefixBitsFunc (xs : Fin 2 → Nat) :
    evalPV1Pure prefixBitsFunc xs = xs 0 / 2 ^ (bitLen (xs 0) - xs 1) := by
  simp only [prefixBitsFunc, evalPV1Pure_comp, evalPV1Pure_shrFunc, evalPV1Pure_proj,
    evalPV1Pure_subBitLenFunc, vec2_zero, vec2_one]

/-- Evaluating `prefixBitsTerm t k` yields `evalTermPure ρ t / 2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ k)`. -/
@[simp] theorem evalTermPure_prefixBitsTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t k : PV1Term false ctx) :
    evalTermPure ρ (prefixBitsTerm t k) =
      evalTermPure ρ t / 2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ k) :=
  evalPV1Pure_prefixBitsFunc _

/-- Pure Cobham `PV₁` function computing the `(bitLen t + 1)`-bit all-ones mask `2 ^ (|t| + 1) - 1`. -/
def allOnesFunc : PV1Func false 1 :=
  .comp predFunc (fun _ => .comp .s0 (fun _ => .comp halvePowFunc (vec2 (.proj 0) (.zero 1))))

/-- Syntactic all-ones mask term `allOnes(t) = 2 ^ (|t| + 1) - 1`. -/
def allOnesTerm {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app allOnesFunc (fun _ => t)

/-- `allOnesFunc` computes `2 ^ (bitLen (xs 0) + 1) - 1`. -/
theorem evalPV1Pure_allOnesFunc (xs : Fin 1 → Nat) :
    evalPV1Pure allOnesFunc xs = 2 ^ (bitLen (xs 0) + 1) - 1 := by
  simp only [allOnesFunc, evalPV1Pure_comp, evalPV1Pure_predFunc, evalPV1Pure_s0,
    evalPV1Pure_halvePowFunc, evalPV1Pure_proj, evalPV1Pure_zero, vec2_zero, vec2_one,
    bitLen_zero, Nat.sub_zero, Nat.pow_succ, Nat.mul_comm]

/-- Evaluating `allOnesTerm t` yields `2 ^ (bitLen (evalTermPure ρ t) + 1) - 1`. -/
@[simp] theorem evalTermPure_allOnesTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (allOnesTerm t) = 2 ^ (bitLen (evalTermPure ρ t) + 1) - 1 :=
  evalPV1Pure_allOnesFunc _

/-- Pure Cobham `PV₁` MSB-indexed bit extraction `(t, a, j) ↦ (a / 2 ^ (|t| - j)) % 2`. -/
def msbBitFunc : PV1Func false 3 :=
  .comp bitAtFunc (vec2 (.proj 1) (.comp subBitLenFunc (vec2 (.proj 0) (.proj 2))))

/-- Syntactic MSB-indexed bit term `msbBit(t, a, j) = (a / 2 ^ (|t| - j)) % 2`. -/
def msbBitTerm {ctx : Nat} (t a j : PV1Term false ctx) : PV1Term false ctx :=
  .app msbBitFunc (vec3 t a j)

/-- `msbBitFunc` computes `(xs 1 / 2 ^ (bitLen (xs 0) - xs 2)) % 2`. -/
theorem evalPV1Pure_msbBitFunc (xs : Fin 3 → Nat) :
    evalPV1Pure msbBitFunc xs = (xs 1 / 2 ^ (bitLen (xs 0) - xs 2)) % 2 := by
  simp only [msbBitFunc, evalPV1Pure_comp, evalPV1Pure_bitAtFunc, evalPV1Pure_subBitLenFunc,
    evalPV1Pure_proj, vec2_zero, vec2_one]

/-- Pure Cobham `PV₁` MSB-prefix extraction `(t, a, j) ↦ a / 2 ^ (|t| - j + 1)`. -/
def msbPrefixFunc : PV1Func false 3 :=
  .comp shrFunc (vec2 (.proj 1) (.comp succFunc (fun _ =>
    .comp subBitLenFunc (vec2 (.proj 0) (.proj 2)))))

/-- Syntactic MSB-prefix term `msbPrefix(t, a, j) = a / 2 ^ (|t| - j + 1)`. -/
def msbPrefixTerm {ctx : Nat} (t a j : PV1Term false ctx) : PV1Term false ctx :=
  .app msbPrefixFunc (vec3 t a j)

/-- `msbPrefixFunc` computes `xs 1 / 2 ^ (bitLen (xs 0) - xs 2 + 1)`. -/
theorem evalPV1Pure_msbPrefixFunc (xs : Fin 3 → Nat) :
    evalPV1Pure msbPrefixFunc xs = xs 1 / 2 ^ (bitLen (xs 0) - xs 2 + 1) := by
  simp only [msbPrefixFunc, evalPV1Pure_comp, evalPV1Pure_shrFunc, evalPV1Pure_succFunc,
    evalPV1Pure_subBitLenFunc, evalPV1Pure_proj, vec2_zero, vec2_one]

/-- Pure Cobham `PV₁` lexicographic bit-flip-and-zero-tail function
`(t, a, j) ↦ (2 * (a / 2 ^ (|t| - j + 1)) + 1) * 2 ^ (|t| - j)`. -/
def flipMsbZeroTailFunc : PV1Func false 3 :=
  .comp shlBoundedFunc (vec3 (.proj 0)
    (.comp .s1 (fun _ => msbPrefixFunc))
    (.comp subBitLenFunc (vec2 (.proj 0) (.proj 2))))

/-- Syntactic lexicographic bit-flip term `flipMsbZeroTail(t, a, j)`. -/
def flipMsbZeroTailTerm {ctx : Nat} (t a j : PV1Term false ctx) : PV1Term false ctx :=
  .app flipMsbZeroTailFunc (vec3 t a j)

/-- `flipMsbZeroTailFunc` computes `(2 * (a / 2 ^ (|t| - j + 1)) + 1) * 2 ^ (|t| - j)`. -/
theorem evalPV1Pure_flipMsbZeroTailFunc (xs : Fin 3 → Nat) :
    evalPV1Pure flipMsbZeroTailFunc xs =
      (2 * (xs 1 / 2 ^ (bitLen (xs 0) - xs 2 + 1)) + 1) *
        2 ^ (bitLen (xs 0) - xs 2) := by
  simp only [flipMsbZeroTailFunc, evalPV1Pure_comp, evalPV1Pure_shlBoundedFunc, evalPV1Pure_s1,
    evalPV1Pure_msbPrefixFunc, evalPV1Pure_subBitLenFunc, evalPV1Pure_proj,
    vec3_zero, vec3_one, vec3_two, vec2_zero, vec2_one]
  rw [Nat.min_eq_left (Nat.sub_le _ _)]

/-- Evaluating `zeroTerm` yields `0`. -/
@[simp] theorem evalTermPure_zeroTerm_pub {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (zeroTerm : PV1Term false ctx) = 0 := rfl

/-- Evaluating `oneTerm` yields `1`. -/
@[simp] theorem evalTermPure_oneTerm_pub {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (oneTerm : PV1Term false ctx) = 1 := rfl

/-- Evaluating `halfTerm t` yields `evalTermPure ρ t / 2`. -/
@[simp] theorem evalTermPure_halfTerm_pub {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (halfTerm t) = evalTermPure ρ t / 2 := rfl

/-- Evaluating `msbBitTerm t a j` yields `(a / 2 ^ (|t| - j)) % 2`. -/
@[simp] theorem evalTermPure_msbBitTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t a j : PV1Term false ctx) :
    evalTermPure ρ (msbBitTerm t a j) =
      (evalTermPure ρ a / 2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ j)) % 2 := by
  change evalPV1Pure msbBitFunc (fun q => evalTermPure ρ (vec3 t a j q)) = _
  rw [evalPV1Pure_msbBitFunc]; rfl

/-- Evaluating `msbPrefixTerm t a j` yields `a / 2 ^ (|t| - j + 1)`. -/
@[simp] theorem evalTermPure_msbPrefixTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t a j : PV1Term false ctx) :
    evalTermPure ρ (msbPrefixTerm t a j) =
      evalTermPure ρ a / 2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ j + 1) := by
  change evalPV1Pure msbPrefixFunc (fun q => evalTermPure ρ (vec3 t a j q)) = _
  rw [evalPV1Pure_msbPrefixFunc]; rfl

/-- Evaluating `flipMsbZeroTailTerm t a j` yields the flipped lexicographic successor. -/
@[simp] theorem evalTermPure_flipMsbZeroTailTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t a j : PV1Term false ctx) :
    evalTermPure ρ (flipMsbZeroTailTerm t a j) =
      (2 * (evalTermPure ρ a / 2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ j + 1)) + 1) *
        2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ j) := by
  change evalPV1Pure flipMsbZeroTailFunc (fun q => evalTermPure ρ (vec3 t a j q)) = _
  rw [evalPV1Pure_flipMsbZeroTailFunc]; rfl

/-- Quantifier-free (`Σ₀ᵇ`) valid identities for binary-prefix shifting and MSB-transcript
manipulation used by the arbitrary-level hierarchy embeddings (`Sⁱ₂ ⊆ Tⁱ₂`) and Buss's (1990)
lexicographic-maximum oracle-transcript theorem in `Tⁱ₂`. -/
inductive HierBasicAx (ctx : Nat) : BussForm ctx → Prop
  | prefixBitsZero (t : PV1Term false ctx) :
      HierBasicAx ctx (.eq (prefixBitsTerm t zeroTerm) zeroTerm)
  | prefixBitsStep (t k : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.le (succTerm k) (bitLenTerm t))
        (.eq (halfTerm (prefixBitsTerm t (succTerm k))) (prefixBitsTerm t k)))
  | prefixBitsSelf (t : PV1Term false ctx) :
      HierBasicAx ctx (.eq (prefixBitsTerm t (bitLenTerm t)) t)
  | msbBitZero (t j : PV1Term false ctx) :
      HierBasicAx ctx (.neg (.eq (msbBitTerm t zeroTerm j) oneTerm))
  | msbBitBool (t a j : PV1Term false ctx) :
      HierBasicAx ctx (.disj (.eq (msbBitTerm t a j) zeroTerm)
        (.eq (msbBitTerm t a j) oneTerm))
  | flipMsbLeAllOnes (t a j : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.conj (.le a (allOnesTerm t)) (.le j (bitLenTerm t)))
        (.le (flipMsbZeroTailTerm t a j) (allOnesTerm t)))
  | flipMsbGt (t a j : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.conj (.le j (bitLenTerm t)) (.eq (msbBitTerm t a j) zeroTerm))
        (.le (succTerm a) (flipMsbZeroTailTerm t a j)))
  | flipMsbBitSelf (t a j : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.le j (bitLenTerm t))
        (.eq (msbBitTerm t (flipMsbZeroTailTerm t a j) j) oneTerm))
  | flipMsbPrefixSelf (t a j : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.le j (bitLenTerm t))
        (.eq (msbPrefixTerm t (flipMsbZeroTailTerm t a j) j) (msbPrefixTerm t a j)))
  | flipMsbBitLt (t a j k : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.conj (.le j (bitLenTerm t)) (.le (succTerm k) j))
        (.eq (msbBitTerm t (flipMsbZeroTailTerm t a j) k) (msbBitTerm t a k)))
  | flipMsbPrefixLt (t a j k : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.conj (.le j (bitLenTerm t)) (.le (succTerm k) j))
        (.eq (msbPrefixTerm t (flipMsbZeroTailTerm t a j) k) (msbPrefixTerm t a k)))
  | flipMsbBitGt (t a j k : PV1Term false ctx) :
      HierBasicAx ctx (.impl (.conj (.le k (bitLenTerm t)) (.le (succTerm j) k))
        (.neg (.eq (msbBitTerm t (flipMsbZeroTailTerm t a j) k) oneTerm)))

/-- Every `HierBasicAx` formula is sharply bounded (`IsSigma0b = true`). -/
theorem hierBasicAx_isSigma0b {ctx : Nat} {φ : BussForm ctx} (h : HierBasicAx ctx φ) :
    IsSigma0b φ = true := by
  cases h <;> rfl

private theorem div_two_pow_mul_two_pow_add {q e d : Nat} :
    ((2 * q + 1) * 2 ^ e) / 2 ^ (e + d + 1) = q / 2 ^ d := by
  have hexp : 2 ^ (e + d + 1) = 2 ^ e * (2 * 2 ^ d) := by
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2]
  rw [hexp, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos e),
    ← Nat.div_div_eq_div_mul]
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h2]

/-- Standard-model soundness of every `HierBasicAx` axiom in `Nat`. -/
theorem hierBasicAx_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h : HierBasicAx ctx φ) : Sat ρ φ := by
  cases h with
  | prefixBitsZero t =>
      simp only [Sat, evalTermPure_prefixBitsTerm, evalTermPure_zeroTerm_pub, Nat.sub_zero]
      exact Nat.div_eq_of_lt (lt_two_pow_bitLen _)
  | prefixBitsStep t k =>
      simp only [Sat, evalTermPure_succTerm, evalTermPure_bitLenTerm, evalTermPure_halfTerm_pub,
        evalTermPure_prefixBitsTerm]
      intro hle
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 1; congr 1; omega
  | prefixBitsSelf t =>
      simp only [Sat, evalTermPure_prefixBitsTerm, evalTermPure_bitLenTerm, Nat.sub_self,
        Nat.pow_zero, Nat.div_one]
  | msbBitZero t j =>
      simp only [Sat, evalTermPure_msbBitTerm, evalTermPure_zeroTerm_pub, evalTermPure_oneTerm_pub,
        Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one, not_false_eq_true]
  | msbBitBool t a j =>
      simp only [Sat, evalTermPure_msbBitTerm, evalTermPure_zeroTerm_pub, evalTermPure_oneTerm_pub]
      omega
  | flipMsbLeAllOnes t a j =>
      simp only [Sat, evalTermPure_allOnesTerm, evalTermPure_bitLenTerm,
        evalTermPure_flipMsbZeroTailTerm]
      rintro ⟨ha, hj⟩
      set L := bitLen (evalTermPure ρ t)
      set e := L - evalTermPure ρ j
      set aV := evalTermPure ρ a
      have he : e ≤ L := Nat.sub_le _ _
      have ha_lt : aV < 2 ^ (L + 1) := by
        have hpos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos _
        omega
      have hpow_split : 2 ^ (L + 1) = 2 ^ (L - e) * 2 ^ (e + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv_lt : aV / 2 ^ (e + 1) < 2 ^ (L - e) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        rwa [← hpow_split]
      have hmul_le : (2 * (aV / 2 ^ (e + 1)) + 1) * 2 ^ e < 2 ^ (L + 1) := by
        have h2 : (2 * (aV / 2 ^ (e + 1)) + 1) * 2 ^ e < (2 * 2 ^ (L - e)) * 2 ^ e :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos e)
        have h3 : (2 * 2 ^ (L - e)) * 2 ^ e = 2 ^ (L + 1) := by
          rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
        omega
      omega
  | flipMsbGt t a j =>
      simp only [Sat, evalTermPure_bitLenTerm, evalTermPure_succTerm,
        evalTermPure_msbBitTerm, evalTermPure_zeroTerm_pub, evalTermPure_flipMsbZeroTailTerm]
      rintro ⟨hj, hbit0⟩
      set e := bitLen (evalTermPure ρ t) - evalTermPure ρ j
      set aV := evalTermPure ρ a
      have hdiv_eq : aV / 2 ^ e = 2 * (aV / 2 ^ (e + 1)) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
      have hrem : aV % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
      have hdecomp : aV = (aV / 2 ^ e) * 2 ^ e + aV % 2 ^ e := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod aV (2 ^ e)).symm
      rw [hdiv_eq] at hdecomp
      have hadd : (2 * (aV / 2 ^ (e + 1)) + 1) * 2 ^ e =
          2 * (aV / 2 ^ (e + 1)) * 2 ^ e + 2 ^ e := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  | flipMsbBitSelf t a j =>
      simp only [Sat, evalTermPure_bitLenTerm, evalTermPure_msbBitTerm,
        evalTermPure_flipMsbZeroTailTerm, evalTermPure_oneTerm_pub]
      intro _
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; omega
  | flipMsbPrefixSelf t a j =>
      simp only [Sat, evalTermPure_bitLenTerm, evalTermPure_msbPrefixTerm,
        evalTermPure_flipMsbZeroTailTerm]
      intro _
      have h := div_two_pow_mul_two_pow_add
        (q := evalTermPure ρ a / 2 ^ (bitLen (evalTermPure ρ t) - evalTermPure ρ j + 1))
        (e := bitLen (evalTermPure ρ t) - evalTermPure ρ j) (d := 0)
      simpa only [Nat.add_zero, Nat.pow_zero, Nat.div_one] using h
  | flipMsbBitLt t a j k =>
      simp only [Sat, evalTermPure_bitLenTerm, evalTermPure_succTerm, evalTermPure_msbBitTerm,
        evalTermPure_flipMsbZeroTailTerm]
      rintro ⟨hj, hkj⟩
      set L := bitLen (evalTermPure ρ t)
      set ej := L - evalTermPure ρ j
      set ek := L - evalTermPure ρ k
      set d := ek - ej - 1
      have hek_eq : ek = ej + d + 1 := by omega
      rw [hek_eq, div_two_pow_mul_two_pow_add, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2; congr 1; omega
  | flipMsbPrefixLt t a j k =>
      simp only [Sat, evalTermPure_bitLenTerm, evalTermPure_succTerm, evalTermPure_msbPrefixTerm,
        evalTermPure_flipMsbZeroTailTerm]
      rintro ⟨hj, hkj⟩
      set L := bitLen (evalTermPure ρ t)
      set ej := L - evalTermPure ρ j
      set ek := L - evalTermPure ρ k
      set d := ek - ej
      have hek_eq : ek + 1 = ej + d + 1 := by omega
      rw [hek_eq, div_two_pow_mul_two_pow_add, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2; omega
  | flipMsbBitGt t a j k =>
      simp only [Sat, evalTermPure_bitLenTerm, evalTermPure_succTerm, evalTermPure_msbBitTerm,
        evalTermPure_flipMsbZeroTailTerm, evalTermPure_oneTerm_pub]
      rintro ⟨hk, hjk⟩
      set L := bitLen (evalTermPure ρ t)
      set ej := L - evalTermPure ρ j
      set ek := L - evalTermPure ρ k
      set d := ej - ek - 1
      have hej_eq : ej = ek + (d + 1) := by omega
      have hpow : 2 ^ (ek + (d + 1)) = 2 ^ (d + 1) * 2 ^ ek := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hej_eq, hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos ek), hpow2,
        Nat.mul_mod]
      simp

/-! ### Public Substitution Algebra for `PV1Term` and `BussForm` -/

/-- Renaming with `id` leaves any `PV1Term` unchanged. -/
theorem pv1Term_rename_id_pub {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => congrArg (PV1Term.app f) (funext fun j => pv1Term_rename_id_pub (args j))

/-- Renaming composition law for `PV1Term`. -/
theorem pv1Term_rename_rename_pub {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_rename_rename_pub r₁ r₂ (args j))

/-- Substitution after renaming for `PV1Term`. -/
theorem pv1Term_subst_rename_pub {b : Bool} {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term b c₃) :
    ∀ t : PV1Term b c₁, (t.rename r).subst σ = t.subst (σ ∘ r)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_rename_pub r σ (args j))

/-- Renaming after substitution for `PV1Term`. -/
theorem pv1Term_rename_subst_pub {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (r : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_rename_subst_pub σ r (args j))

/-- Substitution composition law for `PV1Term`. -/
theorem pv1Term_subst_subst_pub {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term b c₂) (σ₂ : Fin c₂ → PV1Term b c₃) :
    ∀ t : PV1Term b c₁, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_subst_pub σ₁ σ₂ (args j))

/-- Identity substitution leaves any `PV1Term` unchanged. -/
theorem pv1Term_subst_id_pub {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_id_pub (args j))

/-- Variable-only substitution coincides with renaming on `PV1Term`. -/
theorem pv1Term_subst_var_pub {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ t : PV1Term b c₁, t.subst (fun i => .var (r i)) = t.rename r
  | .var _ => rfl
  | .app f args => congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_var_pub r (args j))

/-- Substituting into a `Fin.succ`-shifted term cancels the shift. -/
theorem pv1Term_substOne_rename_pub {b : Bool} {ctx : Nat} (u a : PV1Term b ctx) :
    (u.rename Fin.succ).subst (substOne a) = u := by
  rw [pv1Term_subst_rename_pub]
  have h : (substOne a ∘ Fin.succ) = PV1Term.var := funext fun _ => rfl
  rw [h, pv1Term_subst_id_pub]

/-- Composition of `liftRen`. -/
theorem liftRen_comp_pub {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Composition of `liftSubst` with `liftRen`. -/
theorem liftSubst_liftRen_pub {b : Bool} {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂)
    (σ : Fin c₂ → PV1Term b c₃) :
    liftSubst σ ∘ liftRen r = liftSubst (σ ∘ r) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Renaming commutes with `liftSubst`. -/
theorem liftSubst_rename_pub {b : Bool} {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (r : Fin c₂ → Fin c₃) :
    (fun i => (liftSubst σ i).rename (liftRen r)) = liftSubst (fun i => (σ i).rename r) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      dsimp only [liftSubst, Fin.cases_succ]
      rw [pv1Term_rename_rename_pub, pv1Term_rename_rename_pub]; rfl

/-- Substitution commutes with `liftSubst`. -/
theorem liftSubst_subst_pub {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term b c₂) (σ₂ : Fin c₂ → PV1Term b c₃) :
    (fun i => (liftSubst σ₁ i).subst (liftSubst σ₂)) =
      liftSubst (fun i => (σ₁ i).subst σ₂) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      dsimp only [liftSubst, Fin.cases_succ]
      rw [pv1Term_subst_rename_pub, pv1Term_rename_subst_pub]; rfl

/-- Renaming composition law for `BussForm`. -/
theorem bussForm_rename_rename_pub {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ φ : BussForm c₁, (φ.rename r₁).rename r₂ = φ.rename (r₂ ∘ r₁)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_rename_rename_pub r₁ r₂ t₁) (pv1Term_rename_rename_pub r₁ r₂ t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_rename_rename_pub r₁ r₂ t₁) (pv1Term_rename_rename_pub r₁ r₂ t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_rename_rename_pub r₁ r₂ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_rename_rename_pub r₁ r₂ φ) (bussForm_rename_rename_pub r₁ r₂ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_rename_rename_pub r₁ r₂ φ) (bussForm_rename_rename_pub r₁ r₂ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_rename_rename_pub r₁ r₂ φ) (bussForm_rename_rename_pub r₁ r₂ ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_rename_rename_pub r₁ r₂ t) (by rw [bussForm_rename_rename_pub, liftRen_comp_pub])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_rename_rename_pub r₁ r₂ t) (by rw [bussForm_rename_rename_pub, liftRen_comp_pub])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_rename_rename_pub r₁ r₂ t) (by rw [bussForm_rename_rename_pub, liftRen_comp_pub])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_rename_rename_pub r₁ r₂ t) (by rw [bussForm_rename_rename_pub, liftRen_comp_pub])

/-- Substitution after renaming for `BussForm`. -/
theorem bussForm_subst_rename_pub {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : BussForm c₁, (φ.rename r).subst σ = φ.subst (σ ∘ r)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_rename_pub r σ t₁) (pv1Term_subst_rename_pub r σ t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_rename_pub r σ t₁) (pv1Term_subst_rename_pub r σ t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_rename_pub r σ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_rename_pub r σ φ) (bussForm_subst_rename_pub r σ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_rename_pub r σ φ) (bussForm_subst_rename_pub r σ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_rename_pub r σ φ) (bussForm_subst_rename_pub r σ ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_rename_pub r σ t) (by rw [bussForm_subst_rename_pub, liftSubst_liftRen_pub])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_rename_pub r σ t) (by rw [bussForm_subst_rename_pub, liftSubst_liftRen_pub])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_rename_pub r σ t) (by rw [bussForm_subst_rename_pub, liftSubst_liftRen_pub])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_rename_pub r σ t) (by rw [bussForm_subst_rename_pub, liftSubst_liftRen_pub])

/-- Renaming after substitution for `BussForm`. -/
theorem bussForm_rename_subst_pub {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂) (r : Fin c₂ → Fin c₃) :
    ∀ φ : BussForm c₁, (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_rename_subst_pub σ r t₁) (pv1Term_rename_subst_pub σ r t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_rename_subst_pub σ r t₁) (pv1Term_rename_subst_pub σ r t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_rename_subst_pub σ r φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_rename_subst_pub σ r φ) (bussForm_rename_subst_pub σ r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_rename_subst_pub σ r φ) (bussForm_rename_subst_pub σ r ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_rename_subst_pub σ r φ) (bussForm_rename_subst_pub σ r ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_rename_subst_pub σ r t) (by rw [bussForm_rename_subst_pub, liftSubst_rename_pub])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_rename_subst_pub σ r t) (by rw [bussForm_rename_subst_pub, liftSubst_rename_pub])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_rename_subst_pub σ r t) (by rw [bussForm_rename_subst_pub, liftSubst_rename_pub])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_rename_subst_pub σ r t) (by rw [bussForm_rename_subst_pub, liftSubst_rename_pub])

/-- Substitution composition law for `BussForm`. -/
theorem bussForm_subst_subst_pub {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term false c₂) (σ₂ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : BussForm c₁, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_subst_pub σ₁ σ₂ t₁) (pv1Term_subst_subst_pub σ₁ σ₂ t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_subst_pub σ₁ σ₂ t₁) (pv1Term_subst_subst_pub σ₁ σ₂ t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_subst_pub σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_subst_pub σ₁ σ₂ φ) (bussForm_subst_subst_pub σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_subst_pub σ₁ σ₂ φ) (bussForm_subst_subst_pub σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_subst_pub σ₁ σ₂ φ) (bussForm_subst_subst_pub σ₁ σ₂ ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_subst_pub σ₁ σ₂ t) (by rw [bussForm_subst_subst_pub, liftSubst_subst_pub])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_subst_pub σ₁ σ₂ t) (by rw [bussForm_subst_subst_pub, liftSubst_subst_pub])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_subst_pub σ₁ σ₂ t) (by rw [bussForm_subst_subst_pub, liftSubst_subst_pub])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_subst_pub σ₁ σ₂ t) (by rw [bussForm_subst_subst_pub, liftSubst_subst_pub])

private theorem liftSubst_var_id {ctx : Nat} :
    liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
  funext i; cases i using Fin.cases <;> rfl

private theorem liftSubst_var_ren {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    liftSubst (fun i => PV1Term.var (b := false) (r i)) =
      fun i => PV1Term.var (b := false) (liftRen r i) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Identity substitution leaves any `BussForm` unchanged. -/
theorem bussForm_subst_id_pub {ctx : Nat} :
    ∀ φ : BussForm ctx, φ.subst PV1Term.var = φ
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_id_pub t₁) (pv1Term_subst_id_pub t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_id_pub t₁) (pv1Term_subst_id_pub t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_id_pub φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_id_pub φ) (bussForm_subst_id_pub ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_id_pub φ) (bussForm_subst_id_pub ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_id_pub φ) (bussForm_subst_id_pub ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_id_pub t) (by rw [liftSubst_var_id, bussForm_subst_id_pub])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_id_pub t) (by rw [liftSubst_var_id, bussForm_subst_id_pub])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_id_pub t) (by rw [liftSubst_var_id, bussForm_subst_id_pub])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_id_pub t) (by rw [liftSubst_var_id, bussForm_subst_id_pub])

/-- Variable-only substitution coincides with renaming on `BussForm`. -/
theorem bussForm_subst_var_pub {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : BussForm c₁, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_var_pub r t₁) (pv1Term_subst_var_pub r t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_var_pub r t₁) (pv1Term_subst_var_pub r t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_var_pub r φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_var_pub r φ) (bussForm_subst_var_pub r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_var_pub r φ) (bussForm_subst_var_pub r ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_var_pub r φ) (bussForm_subst_var_pub r ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_var_pub r t) (by rw [liftSubst_var_ren, bussForm_subst_var_pub])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_var_pub r t) (by rw [liftSubst_var_ren, bussForm_subst_var_pub])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_var_pub r t) (by rw [liftSubst_var_ren, bussForm_subst_var_pub])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_var_pub r t) (by rw [liftSubst_var_ren, bussForm_subst_var_pub])


/-! ## Section 3: Unified Gentzen Calculi (`LKBProof`, `Si2Proof`, `Ti2Proof`, `S2Proof`) & Theorem 1 -/

/-- Induction schema selector for the parametric Gentzen bounded-arithmetic calculus `LKBProof`:
`pind` permits polynomial induction (`Σᵢᵇ-PIND`, giving `Sⁱ₂`), whereas `ind` permits linear
bounded induction (`Σᵢᵇ-IND`, giving `Tⁱ₂` and `Ti2ConservProof`). -/
inductive IndMode where
  -- Polynomial (halving) induction `Σᵇ-PIND`.
  | pind
  -- Linear (successor) induction `Σᵇ-IND`.
  | ind
  deriving DecidableEq

/-- Unified Gentzen sequent calculus `LKBProof mode fLvl indLvl Γ Δ` for Buss's bounded-arithmetic
hierarchy: `fLvl` bounds the syntactic complexity (`Σ_{fLvl}ᵇ`) of cut, axiom, and structural
formulas in the sequent, while `indLvl` bounds the complexity (`Σ_{indLvl}ᵇ`) of the induction
predicate and `mode` selects `PIND` vs. linear `IND`. -/
inductive LKBProof (mode : IndMode) (fLvl indLvl : Nat) :
    ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → IsSigmaKb fLvl φ = true → LKBProof mode fLvl indLvl Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → φ ∈ Δ → LKBProof mode fLvl indLvl Γ Δ
  | arithAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      ArithBasicAx ctx φ → φ ∈ Δ → LKBProof mode fLvl indLvl Γ Δ
  | hierAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      HierBasicAx ctx φ → φ ∈ Δ → LKBProof mode fLvl indLvl Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → LKBProof mode fLvl indLvl Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → LKBProof mode fLvl indLvl Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigmaKb fLvl Δ₁ →
      LKBProof mode fLvl indLvl Γ₁ Δ₁ → LKBProof mode fLvl indLvl Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → LKBProof mode fLvl indLvl Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigmaKb fLvl φ = true →
      LKBProof mode fLvl indLvl
        (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsLowerKb fLvl φ = true →
      LKBProof mode fLvl indLvl Γ (φ :: Δ) → LKBProof mode fLvl indLvl (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsLowerKb fLvl φ = true →
      LKBProof mode fLvl indLvl (φ :: Γ) Δ → LKBProof mode fLvl indLvl Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      LKBProof mode fLvl indLvl (φ :: ψ :: Γ) Δ → LKBProof mode fLvl indLvl (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (φ :: Δ) → LKBProof mode fLvl indLvl Γ (ψ :: Δ) →
      LKBProof mode fLvl indLvl Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigmaKb fLvl φ = true → IsSigmaKb fLvl ψ = true →
      LKBProof mode fLvl indLvl (φ :: Γ) Δ → LKBProof mode fLvl indLvl (ψ :: Γ) Δ →
      LKBProof mode fLvl indLvl (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      LKBProof mode fLvl indLvl Γ (φ :: ψ :: Δ) → LKBProof mode fLvl indLvl Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsLowerKb fLvl φ = true →
      LKBProof mode fLvl indLvl Γ (φ :: Δ) → LKBProof mode fLvl indLvl (ψ :: Γ) Δ →
      LKBProof mode fLvl indLvl (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsLowerKb fLvl φ = true →
      LKBProof mode fLvl indLvl (φ :: Γ) (ψ :: Δ) → LKBProof mode fLvl indLvl Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigmaKb fLvl A = true →
      LKBProof mode fLvl indLvl Γ (A :: Δ) → LKBProof mode fLvl indLvl (A :: Γ) Δ →
      LKBProof mode fLvl indLvl Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      1 ≤ fLvl →
      LKBProof mode fLvl indLvl
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      LKBProof mode fLvl indLvl (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      1 ≤ fLvl → AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (.le u t :: Δ) →
      LKBProof mode fLvl indLvl Γ (φ.subst (substOne u) :: Δ) →
      LKBProof mode fLvl indLvl Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      2 ≤ fLvl → IsPiKb (fLvl - 1) φ = true → AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (.le u t :: Δ) →
      LKBProof mode fLvl indLvl (φ.subst (substOne u) :: Γ) Δ →
      LKBProof mode fLvl indLvl (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      2 ≤ fLvl → IsPiKb (fLvl - 1) φ = true → AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl
        (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      LKBProof mode fLvl indLvl Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      LKBProof mode fLvl indLvl
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      LKBProof mode fLvl indLvl (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (.le u (bitLenTerm t) :: Δ) →
      LKBProof mode fLvl indLvl Γ (φ.subst (substOne u) :: Δ) →
      LKBProof mode fLvl indLvl Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (.le u (bitLenTerm t) :: Δ) →
      LKBProof mode fLvl indLvl (φ.subst (substOne u) :: Γ) Δ →
      LKBProof mode fLvl indLvl (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigmaKb fLvl φ = true → AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      LKBProof mode fLvl indLvl Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      mode = .pind → IsSigmaKb indLvl φ = true → AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (φ.subst (substOne zeroTerm) :: Δ) →
      LKBProof mode fLvl indLvl
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      LKBProof mode fLvl indLvl Γ (φ.subst (substOne t) :: Δ)
  | ind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      mode = .ind → IsSigmaKb indLvl φ = true → AllSigmaKb fLvl Δ →
      LKBProof mode fLvl indLvl Γ (φ.subst (substOne zeroTerm) :: Δ) →
      LKBProof mode fLvl indLvl
        (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) →
      LKBProof mode fLvl indLvl Γ (φ.subst (substOne t) :: Δ)

/-- Buss's bounded arithmetic theory `Sⁱ₂` at arbitrary level `i : Nat` (`Σᵢᵇ-PIND`). -/
abbrev Si2Proof (i : Nat) {ctx : Nat} (Γ Δ : List (BussForm ctx)) : Prop :=
  LKBProof .pind i i Γ Δ

/-- Buss's bounded arithmetic theory `Tⁱ₂` at arbitrary level `i : Nat` (linear `Σᵢᵇ-IND`). -/
abbrev Ti2Proof (i : Nat) {ctx : Nat} (Γ Δ : List (BussForm ctx)) : Prop :=
  LKBProof .ind i i Γ Δ

/-- `Tⁱ₂` over `Σᵢ₊₁ᵇ` sequents (`Ti2ConservProof i`): permits `Σᵢ₊₁ᵇ` formulas in the sequent so
`∀Σᵢ₊₁ᵇ` sentences (`Σᵢᵇ-MAX`, oracle-transcript existence) can be stated and proved while
restricting induction strictly to linear `Σᵢᵇ-IND`. -/
abbrev Ti2ConservProof (i : Nat) {ctx : Nat} (Γ Δ : List (BussForm ctx)) : Prop :=
  LKBProof .ind (i + 1) i Γ Δ

/-- Full Buss bounded arithmetic `S₂ = ⋃ᵢ Sⁱ₂`. -/
def S2Proof {ctx : Nat} (Γ Δ : List (BussForm ctx)) : Prop :=
  ∃ i : Nat, Si2Proof i Γ Δ

/-- Monotonicity of `LKBProof` in both formula complexity `fLvl ≤ fLvl'` and induction complexity
`indLvl ≤ indLvl'`. -/
theorem lkb_mono {mode : IndMode} {f₁ f₂ i₁ i₂ ctx : Nat} (hf : f₁ ≤ f₂) (hi : i₁ ≤ i₂)
    {Γ Δ : List (BussForm ctx)} (π : LKBProof mode f₁ i₁ Γ Δ) :
    LKBProof mode f₂ i₂ Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact .ax h1 h2 (isSigmaKb_mono hf hs)
  | basicAx hax hm => exact .basicAx hax hm
  | arithAx hax hm => exact .arithAx hax hm
  | hierAx hax hm => exact .hierAx hax hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken h1 h2 hΔ _ ih => exact .weaken h1 h2 (allSigmaKb_mono hf hΔ) ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hs => exact .eqSubst t₁ t₂ φ (isSigmaKb_mono hf hs)
  | negL h _ ih => exact .negL (isLowerKb_mono hf h) ih
  | negR h _ ih => exact .negR (isLowerKb_mono hf h) ih
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih1 ih2 => exact .conjR (allSigmaKb_mono hf hΔ) ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 =>
      exact .disjL (isSigmaKb_mono hf h1) (isSigmaKb_mono hf h2) ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL h _ _ ih1 ih2 => exact .implL (isLowerKb_mono hf h) ih1 ih2
  | implR h _ ih => exact .implR (isLowerKb_mono hf h) ih
  | cut A hs _ _ ih1 ih2 => exact .cut A (isSigmaKb_mono hf hs) ih1 ih2
  | exBL h1 _ ih => exact .exBL (Nat.le_trans h1 hf) ih
  | exBR u h1 hΔ _ _ ih1 ih2 =>
      exact .exBR u (Nat.le_trans h1 hf) (allSigmaKb_mono hf hΔ) ih1 ih2
  | allBL u h2 hp hΔ _ _ ih1 ih2 =>
      exact .allBL u (Nat.le_trans h2 hf) (isPiKb_mono (Nat.sub_le_sub_right hf 1) hp)
        (allSigmaKb_mono hf hΔ) ih1 ih2
  | allBR h2 hp hΔ _ ih =>
      exact .allBR (Nat.le_trans h2 hf) (isPiKb_mono (Nat.sub_le_sub_right hf 1) hp)
        (allSigmaKb_mono hf hΔ) ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u hΔ _ _ ih1 ih2 => exact .exSharpR u (allSigmaKb_mono hf hΔ) ih1 ih2
  | allSharpL u hΔ _ _ ih1 ih2 => exact .allSharpL u (allSigmaKb_mono hf hΔ) ih1 ih2
  | allSharpR hs hΔ _ ih => exact .allSharpR (isSigmaKb_mono hf hs) (allSigmaKb_mono hf hΔ) ih
  | pind φ t hm hs hΔ _ _ ih1 ih2 =>
      exact .pind φ t hm (isSigmaKb_mono hi hs) (allSigmaKb_mono hf hΔ) ih1 ih2
  | ind φ t hm hs hΔ _ _ ih1 ih2 =>
      exact .ind φ t hm (isSigmaKb_mono hi hs) (allSigmaKb_mono hf hΔ) ih1 ih2

/-- Direct embedding `Si2Proof i Γ Δ → Si2Proof j Γ Δ` for all `i ≤ j`. -/
theorem si2_mono {i j ctx : Nat} (hij : i ≤ j) {Γ Δ : List (BussForm ctx)} (π : Si2Proof i Γ Δ) :
    Si2Proof j Γ Δ :=
  lkb_mono hij hij π

/-- One-step inclusion `Si2Proof i Γ Δ → Si2Proof (i + 1) Γ Δ`. -/
theorem si2_to_si2_succ {i ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Si2Proof i Γ Δ) :
    Si2Proof (i + 1) Γ Δ :=
  si2_mono (Nat.le_succ i) π

/-- Inclusion `Ti2Proof i Γ Δ → Ti2ConservProof i Γ Δ`. -/
theorem ti2_to_ti2Conserv {i ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Ti2Proof i Γ Δ) :
    Ti2ConservProof i Γ Δ :=
  lkb_mono (Nat.le_succ i) (Nat.le_refl i) π

/-! ### Universal Standard-Model Soundness (`lkb_sound`, `si2_sound`, `ti2_sound`, `s2_sound`) -/

/-- Satisfaction under `substOne u` equals satisfaction in the extended environment `consEnv`. -/
theorem sat_substOne_pub {ctx : Nat} (ρ : Fin ctx → Nat) (u : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    Sat ρ (φ.subst (substOne u)) ↔ Sat (consEnv (evalTermPure ρ u) ρ) φ := by
  rw [sat_subst]
  have h : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h]

/-- Satisfaction under `substZeroInPlace u` replaces coordinate `0` of `consEnv x ρ` with `u`. -/
theorem sat_substZeroInPlace_pub {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat)
    (u : PV1Term false (ctx + 1)) (φ : BussForm (ctx + 1)) :
    Sat (consEnv x ρ) (φ.subst (substZeroInPlace u)) ↔
      Sat (consEnv (evalTermPure (consEnv x ρ) u) ρ) φ := by
  rw [sat_subst]
  have h : (fun i => evalTermPure (consEnv x ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv x ρ) u) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h]

private theorem allSat_map_rename_succ_pub {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    {Γ : List (BussForm ctx)} (h : AllSat ρ Γ) :
    AllSat (consEnv y ρ) (Γ.map (·.rename Fin.succ)) := by
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨γ, hγ, rfl⟩
  rw [sat_rename]; exact h γ hγ

private theorem anySat_map_rename_succ_pub {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    {Δ : List (BussForm ctx)} (h : AnySat (consEnv y ρ) (Δ.map (·.rename Fin.succ))) :
    AnySat ρ Δ := by
  rcases h with ⟨ψ, hψ, hsat⟩
  rcases List.mem_map.mp hψ with ⟨δ, hδ, rfl⟩
  rw [sat_rename] at hsat; exact ⟨δ, hδ, hsat⟩

/-- Universal standard-model soundness of `LKBProof` for every mode and every level pair. -/
theorem lkb_sound {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : LKBProof mode fLvl indLvl Γ Δ) :
    ∀ ρ : Fin ctx → Nat, AllSat ρ Γ → AnySat ρ Δ := by
  induction π with
  | ax h1 h2 _ => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hΔ =>
      intro ρ _
      exact ⟨_, hΔ, (evalSigma0b_iff_sat ρ (bussBasicAx_isSigma0b hax)).mp (bussBasicAx_sound ρ hax)⟩
  | arithAx hax hΔ =>
      intro ρ _
      exact ⟨_, hΔ, (evalSigma0b_iff_sat ρ (arithBasicAx_isSigma0b hax)).mp (arithBasicAx_sound ρ hax)⟩
  | hierAx hax hΔ => intro ρ _; exact ⟨_, hΔ, hierBasicAx_sound ρ hax⟩
  | botL h => intro ρ hΓ; exact False.elim (hΓ _ h)
  | topR h => intro _ _; exact ⟨.top, h, trivial⟩
  | weaken h1 h2 _ _ ih =>
      intro ρ hΓ
      rcases ih ρ (fun γ hγ => hΓ γ (h1 γ hγ)) with ⟨δ, hδ, hsat⟩
      exact ⟨δ, h2 δ hδ, hsat⟩
  | eqRefl t hΔ => intro ρ _; exact ⟨.eq t t, hΔ, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ (.eq t₁ t₂) List.mem_cons_self
      have hφ1 : Sat ρ (φ.subst (substOne t₁)) :=
        hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨φ.subst (substOne t₂), List.mem_cons_self, ?_⟩
      rw [sat_substOne_pub] at hφ1 ⊢; rwa [← heq]
  | negL _ _ ih =>
      intro ρ hΓ
      have hneg : ¬ Sat ρ _ := hΓ _ List.mem_cons_self
      rcases ih ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) with ⟨δ, hδ, hsat⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hδ', hsat⟩
  | negR _ _ ih =>
      intro ρ hΓ
      rcases sat_em ρ _ with hpos | hneg
      · rcases ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hpos) (hΓ γ)) with ⟨δ, hδ, hsat⟩
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
      · exact ⟨_, List.mem_cons_self, hneg⟩
  | conjL _ ih =>
      intro ρ hΓ
      have hc : Sat ρ _ ∧ Sat ρ _ := hΓ _ List.mem_cons_self
      exact ih ρ (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hc.1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hc.2
          · exact hΓ γ (List.mem_cons_of_mem _ h2))
  | conjR _ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases ih1 ρ hΓ with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁'
      · rcases ih2 ρ hΓ with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂'
        · exact ⟨_, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂', hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁', hs₁⟩
  | disjL _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hd : Sat ρ _ ∨ Sat ρ _ := hΓ _ List.mem_cons_self
      rcases hd with h1 | h2
      · exact ih1 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h1)
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h2)
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
  | disjR _ ih =>
      intro ρ hΓ
      rcases ih ρ hΓ with ⟨δ, hδ, hsat⟩
      rcases List.mem_cons.mp hδ with rfl | h1
      · exact ⟨_, List.mem_cons_self, Or.inl hsat⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨_, List.mem_cons_self, Or.inr hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ h2, hsat⟩
  | implL _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp : Sat ρ _ → Sat ρ _ := hΓ _ List.mem_cons_self
      rcases ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) with ⟨δ, hδ, hsat⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ himp hsat)
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ⟨δ, hδ', hsat⟩
  | implR _ _ ih =>
      intro ρ hΓ
      rcases sat_em ρ _ with hpos | hneg
      · rcases ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hpos) (hΓ γ)) with ⟨δ, hδ, hsat⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact ⟨_, List.mem_cons_self, fun _ => hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hδ', hsat⟩
      · exact ⟨_, List.mem_cons_self, fun h => False.elim (hneg h)⟩
  | cut A _ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases ih1 ρ hΓ with ⟨δ, hδ, hsat⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hsat) (hΓ γ))
      · exact ⟨δ, hδ', hsat⟩
  | exBL _ _ ih =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with ⟨y, hy, hφ⟩
      have hsub := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · simpa only [Sat, evalTermPure, evalTerm, evalTerm_rename, consEnv_zero,
            consEnv_succ] using hy
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hφ
          · exact allSat_map_rename_succ_pub y ρ
              (fun g hg => hΓ g (List.mem_cons_of_mem _ hg)) γ h2)
      exact anySat_map_rename_succ_pub y ρ hsub
  | exBR u _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases ih1 ρ hΓ with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁'
      · rcases ih2 ρ hΓ with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂'
        · exact ⟨_, List.mem_cons_self, ⟨evalTermPure ρ u, hs₁, (sat_substOne_pub ρ u _).mp hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂', hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁', hs₁⟩
  | allBL u _ _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      rcases ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun h => h ▸ (sat_substOne_pub ρ u _).mpr (hall (evalTermPure ρ u) hs))
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ⟨δ, hδ', hs⟩
  | @allBR _ _ _ t φ _ _ _ _ ih =>
      intro ρ hΓ
      rcases sat_em ρ (.allB t φ) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · have hfalse : evalBussFormBool ρ (.allB t φ) = false :=
          (evalBussFormBool_eq_false_iff_not_sat ρ (.allB t φ)).mpr hnot
        simp only [evalBussFormBool, List.all_eq_false] at hfalse
        rcases hfalse with ⟨y, hy, hyf⟩
        have hy_le : y ≤ evalTermPure ρ t := by
          have hmem := List.mem_range.mp hy; omega
        have hny : ¬ Sat (consEnv y ρ) φ :=
          (evalBussFormBool_eq_false_iff_not_sat (consEnv y ρ) φ).mp (by
            cases hb : evalBussFormBool (consEnv y ρ) φ <;> simp_all)
        have hsub := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · simpa only [Sat, evalTermPure, evalTerm, evalTerm_rename, consEnv_zero,
              consEnv_succ] using hy_le
          · exact allSat_map_rename_succ_pub y ρ hΓ γ h1)
        rcases hsub with ⟨δ, hδ, hsat⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact False.elim (hny hsat)
        · rcases anySat_map_rename_succ_pub y ρ ⟨δ, hδ', hsat⟩ with ⟨d, hd, hsd⟩
          exact ⟨d, List.mem_cons_of_mem _ hd, hsd⟩
  | @exSharpL _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with ⟨y, hy, hφ⟩
      have hsub := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
          rw [evalTermPure_bitLenTerm]
          simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hy
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hφ
          · exact allSat_map_rename_succ_pub y ρ
              (fun g hg => hΓ g (List.mem_cons_of_mem _ hg)) γ h2)
      exact anySat_map_rename_succ_pub y ρ hsub
  | @exSharpR _ _ _ t φ u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases ih1 ρ hΓ with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁'
      · rcases ih2 ρ hΓ with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂'
        · have hle : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
            simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
          exact ⟨_, List.mem_cons_self, ⟨evalTermPure ρ u, hle, (sat_substOne_pub ρ u φ).mp hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂', hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁', hs₁⟩
  | @allSharpL _ _ _ t φ u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      rcases ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · have hle : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
          simpa only [Sat, evalTermPure_bitLenTerm] using hs
        exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun h => h ▸ (sat_substOne_pub ρ u φ).mpr (hall (evalTermPure ρ u) hle))
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ⟨δ, hδ', hs⟩
  | @allSharpR _ _ _ t φ _ _ _ ih =>
      intro ρ hΓ
      rcases sat_em ρ (.allSharp t φ) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · have hfalse : evalBussFormBool ρ (.allSharp t φ) = false :=
          (evalBussFormBool_eq_false_iff_not_sat ρ (.allSharp t φ)).mpr hnot
        simp only [evalBussFormBool, List.all_eq_false] at hfalse
        rcases hfalse with ⟨y, hy, hyf⟩
        have hy_le : y ≤ bitLen (evalTermPure ρ t) := by
          have hmem := List.mem_range.mp hy; omega
        have hny : ¬ Sat (consEnv y ρ) φ :=
          (evalBussFormBool_eq_false_iff_not_sat (consEnv y ρ) φ).mp (by
            cases hb : evalBussFormBool (consEnv y ρ) φ <;> simp_all)
        have hsub := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
            rw [evalTermPure_bitLenTerm]
            simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hy_le
          · exact allSat_map_rename_succ_pub y ρ hΓ γ h1)
        rcases hsub with ⟨δ, hδ, hsat⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact False.elim (hny hsat)
        · rcases anySat_map_rename_succ_pub y ρ ⟨δ, hδ', hsat⟩ with ⟨d, hd, hsd⟩
          exact ⟨d, List.mem_cons_of_mem _ hd, hsd⟩
  | @pind _ _ Δ' φ t _ _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hgen : ∀ n : Nat, Sat (consEnv n ρ) φ ∨ AnySat ρ Δ' := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                rcases ih1 ρ hΓ with ⟨δ, hδ, hsat⟩
                rcases List.mem_cons.mp hδ with rfl | hδ'
                · exact Or.inl ((sat_substOne_pub ρ zeroTerm φ).mp hsat)
                · exact Or.inr ⟨δ, hδ', hsat⟩
            | succ m =>
                rcases ih ((m + 1) / 2) (by omega) with hprev | hΔ
                · have hsub := ih2 (consEnv (m + 1) ρ) (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | h1
                    · exact (sat_substZeroInPlace_pub (m + 1) ρ (halfTerm (.var 0)) φ).mpr hprev
                    · exact allSat_map_rename_succ_pub (m + 1) ρ hΓ γ h1)
                  rcases hsub with ⟨δ, hδ, hsat⟩
                  rcases List.mem_cons.mp hδ with rfl | hδ'
                  · exact Or.inl hsat
                  · exact Or.inr (anySat_map_rename_succ_pub (m + 1) ρ ⟨δ, hδ', hsat⟩)
                · exact Or.inr hΔ
      rcases hgen (evalTermPure ρ t) with hsat | ⟨δ, hδ, hsat⟩
      · exact ⟨_, List.mem_cons_self, (sat_substOne_pub ρ t φ).mpr hsat⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
  | @ind _ _ Δ' φ t _ _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hgen : ∀ n : Nat, n ≤ evalTermPure ρ t → Sat (consEnv n ρ) φ ∨ AnySat ρ Δ' := by
        intro n
        induction n with
        | zero =>
            intro _
            rcases ih1 ρ hΓ with ⟨δ, hδ, hsat⟩
            rcases List.mem_cons.mp hδ with rfl | hδ'
            · exact Or.inl ((sat_substOne_pub ρ zeroTerm φ).mp hsat)
            · exact Or.inr ⟨δ, hδ', hsat⟩
        | succ m ih =>
            intro hle
            rcases ih (by omega) with hprev | hΔ
            · have hsub := ih2 (consEnv m ρ) (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h1
                · exact hprev
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · change evalTermPure (consEnv m ρ) (succTerm (.var 0)) ≤
                      evalTermPure (consEnv m ρ) (t.rename Fin.succ)
                    rw [evalTermPure_succTerm]
                    simpa only [evalTermPure, evalTerm, evalTerm_rename, consEnv_zero,
                      consEnv_succ] using hle
                  · exact allSat_map_rename_succ_pub m ρ hΓ γ h2)
              rcases hsub with ⟨δ, hδ, hsat⟩
              rcases List.mem_cons.mp hδ with rfl | hδ'
              · have hsat' := (sat_substZeroInPlace_pub m ρ (succTerm (.var 0)) φ).mp hsat
                rw [evalTermPure_succTerm] at hsat'
                exact Or.inl hsat'
              · exact Or.inr (anySat_map_rename_succ_pub m ρ ⟨δ, hδ', hsat⟩)
            · exact Or.inr hΔ
      rcases hgen (evalTermPure ρ t) (Nat.le_refl _) with hsat | ⟨δ, hδ, hsat⟩
      · exact ⟨_, List.mem_cons_self, (sat_substOne_pub ρ t φ).mpr hsat⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- Universal standard-model soundness of `Si2Proof i` for every level `i : Nat`. -/
theorem si2_sound (i : Nat) {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Si2Proof i Γ Δ) :
    ∀ ρ : Fin ctx → Nat, AllSat ρ Γ → AnySat ρ Δ :=
  lkb_sound π

/-- Universal standard-model soundness of `Ti2Proof i` for every level `i : Nat`. -/
theorem ti2_sound (i : Nat) {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Ti2Proof i Γ Δ) :
    ∀ ρ : Fin ctx → Nat, AllSat ρ Γ → AnySat ρ Δ :=
  lkb_sound π

/-- Universal standard-model soundness of `Ti2ConservProof i` for every level `i : Nat`. -/
theorem ti2Conserv_sound (i : Nat) {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : Ti2ConservProof i Γ Δ) :
    ∀ ρ : Fin ctx → Nat, AllSat ρ Γ → AnySat ρ Δ :=
  lkb_sound π

/-- Universal standard-model soundness of full Buss `S₂`. -/
theorem s2_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S2Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, AllSat ρ Γ → AnySat ρ Δ := by
  rcases π with ⟨i, hπ⟩
  exact si2_sound i hπ

/-! ### Substitution Admissibility & Derived Equality/Axiom Rules for `LKBProof` -/

private theorem vec2_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (a b : PV1Term false c₁) :
    (fun j => (vec2 a b j).subst σ) = vec2 (a.subst σ) (b.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ i => rw [Subsingleton.elim i 0]; rfl

private theorem vec3_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (a b c : PV1Term false c₁) :
    (fun j => (vec3 a b c j).subst σ) = vec3 (a.subst σ) (b.subst σ) (c.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ k => rw [Subsingleton.elim k 0]; rfl

private theorem zeroTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (zeroTerm : PV1Term false c₁).subst σ = zeroTerm := by
  simp only [zeroTerm, PV1Term.subst]; congr 1; funext j; exact Fin.elim0 j

private theorem s0Term_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (s0Term t).subst σ = s0Term (t.subst σ) := rfl

private theorem s1Term_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (s1Term t).subst σ = s1Term (t.subst σ) := rfl

private theorem oneTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (oneTerm : PV1Term false c₁).subst σ = oneTerm := by
  simp only [oneTerm, PV1Term.subst]; congr 1; funext _; exact zeroTerm_subst_h σ

private theorem halfTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (halfTerm t).subst σ = halfTerm (t.subst σ) := rfl

private theorem succTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (succTerm t).subst σ = succTerm (t.subst σ) := rfl

private theorem addTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (a b : PV1Term false c₁) : (addTerm a b).subst σ = addTerm (a.subst σ) (b.subst σ) := by
  simp only [addTerm, PV1Term.subst, vec2_subst_h]

private theorem minTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (a b : PV1Term false c₁) : (minTerm a b).subst σ = minTerm (a.subst σ) (b.subst σ) := by
  simp only [minTerm, condTerm, PV1Term.subst, vec3_subst_h, vec2_subst_h]

private theorem halvePowTerm_subst_h {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t d : PV1Term false c₁) :
    (halvePowTerm t d).subst σ = halvePowTerm (t.subst σ) (d.subst σ) := by
  simp only [halvePowTerm, PV1Term.subst, vec2_subst_h]

private theorem finCases_subst_h {c₁ c₂ k : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (a : PV1Term false c₁) (ys : Fin k → PV1Term false c₁) :
    (fun (j : Fin (k + 1)) => (Fin.cases (motive := fun _ => PV1Term false c₁) a ys j).subst σ) =
      Fin.cases (a.subst σ) (fun j => (ys j).subst σ) := by
  funext j; cases j using Fin.cases <;> rfl

private theorem pv1EqAx_subst_pure {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    {φ : PV1QFFormula false c₁} (h : PV1EqAx false c₁ φ) :
    PV1EqAx false c₂ (φ.subst σ) := by
  cases h with
  | zeroAx args => simpa only [PV1QFFormula.subst, PV1Term.subst, zeroTerm_subst_h] using
      PV1EqAx.zeroAx (fun j => (args j).subst σ)
  | projAx i args => exact .projAx i (fun j => (args j).subst σ)
  | halfS0 t => exact .halfS0 (t.subst σ)
  | halfS1 t => exact .halfS1 (t.subst σ)
  | condZero t e => simpa only [PV1QFFormula.subst, condTerm, PV1Term.subst, vec3_subst_h,
      zeroTerm_subst_h] using PV1EqAx.condZero (t.subst σ) (e.subst σ)
  | condNz c t e => simpa only [PV1QFFormula.subst, condTerm, PV1Term.subst, vec3_subst_h,
      zeroTerm_subst_h] using PV1EqAx.condNz (c.subst σ) (t.subst σ) (e.subst σ)
  | eqBTrue t₁ t₂ => simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst_h,
      oneTerm_subst_h] using PV1EqAx.eqBTrue (t₁.subst σ) (t₂.subst σ)
  | eqBFalse t₁ t₂ => simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst_h,
      zeroTerm_subst_h] using PV1EqAx.eqBFalse (t₁.subst σ) (t₂.subst σ)
  | leBTrue t₁ t₂ => simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst_h,
      oneTerm_subst_h] using PV1EqAx.leBTrue (t₁.subst σ) (t₂.subst σ)
  | leBFalse t₁ t₂ => simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst_h,
      zeroTerm_subst_h] using PV1EqAx.leBFalse (t₁.subst σ) (t₂.subst σ)
  | compAx g hs args => exact .compAx g hs (fun j => (args j).subst σ)
  | lrnBase base h0 h1 bd ys =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, finCases_subst_h, zeroTerm_subst_h] using
        PV1EqAx.lrnBase base h0 h1 bd (fun j => (ys j).subst σ)
  | lrnStepEven base h0 h1 bd x ys =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, finCases_subst_h, minTerm_subst_h,
        s0Term_subst_h, halfTerm_subst_h, zeroTerm_subst_h] using
        PV1EqAx.lrnStepEven base h0 h1 bd (x.subst σ) (fun j => (ys j).subst σ)
  | lrnStepOdd base h0 h1 bd x ys =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, finCases_subst_h, minTerm_subst_h,
        s0Term_subst_h, s1Term_subst_h, halfTerm_subst_h, zeroTerm_subst_h] using
        PV1EqAx.lrnStepOdd base h0 h1 bd (x.subst σ) (fun j => (ys j).subst σ)
  | oracleFDom hb _ _ | oracleGDom hb _ _ => cases hb

private theorem bussBasicAx_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    {φ : BussForm c₁} (h : BussBasicAx c₁ φ) : BussBasicAx c₂ (φ.subst σ) := by
  cases h with
  | pv1Eq hq => rw [← ofPV1QF_subst]; exact .pv1Eq (pv1EqAx_subst_pure σ hq)
  | leZero t => simpa only [BussForm.subst, zeroTerm_subst_h] using BussBasicAx.leZero (t.subst σ)
  | leRefl t => exact .leRefl (t.subst σ)
  | leTrans t₁ t₂ t₃ => exact .leTrans (t₁.subst σ) (t₂.subst σ) (t₃.subst σ)
  | leAntisym t₁ t₂ => exact .leAntisym (t₁.subst σ) (t₂.subst σ)
  | leTotal t₁ t₂ => exact .leTotal (t₁.subst σ) (t₂.subst σ)
  | eqDec t₁ t₂ => exact .eqDec (t₁.subst σ) (t₂.subst σ)
  | leDec t₁ t₂ => exact .leDec (t₁.subst σ) (t₂.subst σ)
  | halfLe t => exact .halfLe (t.subst σ)
  | leS0 t => exact .leS0 (t.subst σ)
  | s0LeS1 t => exact .s0LeS1 (t.subst σ)
  | bitLenLeSelf t => exact .bitLenLeSelf (t.subst σ)
  | bitLenZero =>
      simpa only [BussForm.subst, bitLenTerm_subst, zeroTerm_subst_h] using
        BussBasicAx.bitLenZero (ctx := c₂)
  | bitLenMono t₁ t₂ => exact .bitLenMono (t₁.subst σ) (t₂.subst σ)
  | binaryCases t =>
      simpa only [BussForm.subst, zeroTerm_subst_h, s0Term_subst_h, s1Term_subst_h,
        halfTerm_subst_h] using BussBasicAx.binaryCases (t.subst σ)

private theorem arithBasicAx_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    {φ : BussForm c₁} (h : ArithBasicAx c₁ φ) : ArithBasicAx c₂ (φ.subst σ) := by
  cases h <;>
    simp only [BussForm.subst, zeroTerm_subst_h, oneTerm_subst_h, s0Term_subst_h,
      halfTerm_subst_h, succTerm_subst_h, addTerm_subst_h, minTerm_subst_h, halvePowTerm_subst_h]
  · exact .addZeroRight _
  · exact .addZeroLeft _
  · exact .addOneSucc _
  · exact .addComm _ _
  · exact .addAssoc _ _ _
  · exact .addS0Self _
  · exact .addMonoLeft _ _ _
  · exact .addLeLeft _ _
  · exact .addPosGt _ _
  · exact .succLe _
  · exact .succGtSelf _
  · exact .succNotLeZero _
  · exact .ltSucc _ _
  · exact .halfZero
  · exact .minEqLeft _ _
  · exact .minEqRight _ _
  · exact .halvePowZero _
  · exact .halvePowSelf _
  · exact .halvePowStep _ _

private theorem hierBasicAx_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    {φ : BussForm c₁} (h : HierBasicAx c₁ φ) : HierBasicAx c₂ (φ.subst σ) := by
  cases h <;>
    simp only [BussForm.subst, prefixBitsTerm, allOnesTerm, msbBitTerm, msbPrefixTerm,
      flipMsbZeroTailTerm, zeroTerm_subst_h, oneTerm_subst_h, halfTerm_subst_h, succTerm_subst_h,
      bitLenTerm_subst, PV1Term.subst, vec2_subst_h, vec3_subst_h]
  · exact .prefixBitsZero _
  · exact .prefixBitsStep _ _
  · exact .prefixBitsSelf _
  · exact .msbBitZero _ _
  · exact .msbBitBool _ _ _
  · exact .flipMsbLeAllOnes _ _ _
  · exact .flipMsbGt _ _ _
  · exact .flipMsbBitSelf _ _ _
  · exact .flipMsbPrefixSelf _ _ _
  · exact .flipMsbBitLt _ _ _ _
  · exact .flipMsbPrefixLt _ _ _ _
  · exact .flipMsbBitGt _ _ _ _

private theorem subst_substOne_comm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u : PV1Term false c₁) (φ : BussForm (c₁ + 1)) :
    (φ.subst (substOne u)).subst σ = (φ.subst (liftSubst σ)).subst (substOne (u.subst σ)) := by
  rw [bussForm_subst_subst_pub, bussForm_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => simp only [substOne, liftSubst, Fin.cases_succ, pv1Term_substOne_rename_pub]; rfl

private theorem subst_substZeroInPlace_comm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u : PV1Term false (c₁ + 1)) (φ : BussForm (c₁ + 1)) :
    (φ.subst (substZeroInPlace u)).subst (liftSubst σ) =
      (φ.subst (liftSubst σ)).subst (substZeroInPlace (u.subst (liftSubst σ))) := by
  rw [bussForm_subst_subst_pub, bussForm_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k =>
      simp only [substZeroInPlace, liftSubst, Fin.cases_succ, pv1Term_subst_rename_pub]
      exact (pv1Term_subst_var_pub Fin.succ (σ k)).symm

private theorem rename_succ_subst_lift {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) :
    (t.rename Fin.succ).subst (liftSubst σ) = (t.subst σ).rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_rename_subst_pub]; rfl

private theorem map_rename_succ_subst_lift {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (L : List (BussForm c₁)) :
    (L.map (·.rename Fin.succ)).map (·.subst (liftSubst σ)) =
      (L.map (·.subst σ)).map (·.rename Fin.succ) := by
  induction L with
  | nil => rfl
  | cons φ L ih =>
      simp only [List.map_cons, ih, bussForm_subst_rename_pub, bussForm_rename_subst_pub]; rfl

/-- Simultaneous term-substitution admissibility for `LKBProof` (covers `Sⁱ₂`, `Tⁱ₂`, and
`Ti2ConservProof` uniformly at all levels). -/
theorem lkb_subst {mode : IndMode} {fLvl indLvl c₁ c₂ : Nat}
    {Γ Δ : List (BussForm c₁)} (π : LKBProof mode fLvl indLvl Γ Δ)
    (σ : Fin c₁ → PV1Term false c₂) :
    LKBProof mode fLvl indLvl (Γ.map (·.subst σ)) (Δ.map (·.subst σ)) := by
  induction π generalizing c₂ with
  | ax h1 h2 hs =>
      exact .ax (List.mem_map.mpr ⟨_, h1, rfl⟩) (List.mem_map.mpr ⟨_, h2, rfl⟩)
        (by rw [isSigmaKb_subst]; exact hs)
  | basicAx hax hm => exact .basicAx (bussBasicAx_subst σ hax) (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | arithAx hax hm => exact .arithAx (arithBasicAx_subst σ hax) (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | hierAx hax hm => exact .hierAx (hierBasicAx_subst σ hax) (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | botL h => exact .botL (List.mem_map.mpr ⟨.bot, h, rfl⟩)
  | topR h => exact .topR (List.mem_map.mpr ⟨.top, h, rfl⟩)
  | weaken h1 h2 hΔ _ ih =>
      exact .weaken
        (fun _ hm => by rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩; exact List.mem_map.mpr ⟨g, h1 g hg, rfl⟩)
        (fun _ hm => by rcases List.mem_map.mp hm with ⟨d, hd, rfl⟩; exact List.mem_map.mpr ⟨d, h2 d hd, rfl⟩)
        (allSigmaKb_map_subst σ hΔ) (ih σ)
  | eqRefl t hm => exact .eqRefl (t.subst σ) (List.mem_map.mpr ⟨.eq t t, hm, rfl⟩)
  | eqSubst t₁ t₂ φ hs =>
      simp only [List.map_cons, BussForm.subst, subst_substOne_comm]
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftSubst σ))
        (by rw [isSigmaKb_subst]; exact hs)
  | negL h _ ih => exact .negL (by rw [isLowerKb_subst]; exact h) (ih σ)
  | negR h _ ih => exact .negR (by rw [isLowerKb_subst]; exact h) (ih σ)
  | conjL _ ih => exact .conjL (ih σ)
  | conjR hΔ _ _ ih1 ih2 => exact .conjR (allSigmaKb_map_subst σ hΔ) (ih1 σ) (ih2 σ)
  | disjL h1 h2 _ _ ih1 ih2 =>
      exact .disjL (by rw [isSigmaKb_subst]; exact h1) (by rw [isSigmaKb_subst]; exact h2)
        (ih1 σ) (ih2 σ)
  | disjR _ ih => exact .disjR (ih σ)
  | implL h _ _ ih1 ih2 => exact .implL (by rw [isLowerKb_subst]; exact h) (ih1 σ) (ih2 σ)
  | implR h _ ih => exact .implR (by rw [isLowerKb_subst]; exact h) (ih σ)
  | cut A hs _ _ ih1 ih2 =>
      exact .cut (A.subst σ) (by rw [isSigmaKb_subst]; exact hs) (ih1 σ) (ih2 σ)
  | @exBL _ _ _ t φ h1 _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, map_rename_succ_subst_lift, rename_succ_subst_lift] at hsub
      exact .exBL h1 hsub
  | exBR u h1 hΔ _ _ ih1 ih2 =>
      have h2 := ih2 σ
      simp only [List.map_cons, subst_substOne_comm] at h2
      exact .exBR (u.subst σ) h1 (allSigmaKb_map_subst σ hΔ) (ih1 σ) h2
  | allBL u h2 hp hΔ _ _ ih1 ih2 =>
      have h2' := ih2 σ
      simp only [List.map_cons, subst_substOne_comm] at h2'
      exact .allBL (u.subst σ) h2 (by rw [isPiKb_subst]; exact hp)
        (allSigmaKb_map_subst σ hΔ) (ih1 σ) h2'
  | @allBR _ _ _ t φ h2 hp hΔ _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, map_rename_succ_subst_lift, rename_succ_subst_lift] at hsub
      exact .allBR h2 (by rw [isPiKb_subst]; exact hp) (allSigmaKb_map_subst σ hΔ) hsub
  | @exSharpL _ _ _ t φ _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, map_rename_succ_subst_lift,
        rename_succ_subst_lift] at hsub
      exact .exSharpL hsub
  | exSharpR u hΔ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, subst_substOne_comm] at h1 h2
      exact .exSharpR (u.subst σ) (allSigmaKb_map_subst σ hΔ) h1 h2
  | allSharpL u hΔ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, subst_substOne_comm] at h1 h2
      exact .allSharpL (u.subst σ) (allSigmaKb_map_subst σ hΔ) h1 h2
  | @allSharpR _ _ _ t φ hs hΔ _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, map_rename_succ_subst_lift,
        rename_succ_subst_lift] at hsub
      exact .allSharpR (by rw [isSigmaKb_subst]; exact hs) (allSigmaKb_map_subst σ hΔ) hsub
  | pind φ t hm hs hΔ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 (liftSubst σ)
      simp only [List.map_cons, subst_substOne_comm, subst_substZeroInPlace_comm,
        map_rename_succ_subst_lift, zeroTerm_subst_h, halfTerm_subst_h] at h1 h2
      simp only [List.map_cons, subst_substOne_comm]
      exact .pind (φ.subst (liftSubst σ)) (t.subst σ) hm (by rw [isSigmaKb_subst]; exact hs)
        (allSigmaKb_map_subst σ hΔ) h1 h2
  | ind φ t hm hs hΔ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, subst_substOne_comm, subst_substZeroInPlace_comm,
        map_rename_succ_subst_lift, rename_succ_subst_lift, zeroTerm_subst_h, succTerm_subst_h] at h1 h2
      simp only [List.map_cons, subst_substOne_comm]
      exact .ind (φ.subst (liftSubst σ)) (t.subst σ) hm (by rw [isSigmaKb_subst]; exact hs)
        (allSigmaKb_map_subst σ hΔ) h1 h2

/-- Derived right-hand equality substitution rule in `LKBProof`. -/
theorem lkb_cutEqSubstR {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (hφ : IsSigmaKb fLvl φ = true)
    (heq : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ))
    (h1 : LKBProof mode fLvl indLvl Γ (φ.subst (substOne a) :: Δ)) :
    LKBProof mode fLvl indLvl Γ (φ.subst (substOne b) :: Δ) := by
  have hΔ' : AllSigmaKb fLvl (φ.subst (substOne b) :: Δ) :=
    allSigmaKb_cons (by rw [isSigmaKb_subst]; exact hφ) hΔ
  apply LKBProof.cut (.eq a b) (isSigmaKb_of_isSigma0b fLvl rfl)
  · exact .weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl rfl) hΔ) heq
  · apply LKBProof.cut (φ.subst (substOne a)) (by rw [isSigmaKb_subst]; exact hφ)
    · exact .weaken (fun _ h => List.mem_cons_of_mem _ h)
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (allSigmaKb_cons (by rw [isSigmaKb_subst]; exact hφ) hΔ) h1
    · exact .weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun _ h => h) hΔ' (LKBProof.eqSubst a b φ hφ)

/-- Derived symmetry of equality in `LKBProof`. -/
theorem lkb_eqSymm {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx)
    (h : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq b a :: Δ) := by
  have hsub := lkb_cutEqSubstR hΔ a b (.eq (.var 0) (a.rename Fin.succ))
    (isSigmaKb_of_isSigma0b fLvl rfl) h
    (by
      change LKBProof mode fLvl indLvl Γ (.eq a ((a.rename Fin.succ).subst (substOne a)) :: Δ)
      rw [pv1Term_substOne_rename_pub]; exact .eqRefl a List.mem_cons_self)
  change LKBProof mode fLvl indLvl Γ (.eq b ((a.rename Fin.succ).subst (substOne b)) :: Δ) at hsub
  rwa [pv1Term_substOne_rename_pub] at hsub

/-- Derived transitivity of equality in `LKBProof`. -/
theorem lkb_eqTrans {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b c : PV1Term false ctx)
    (h1 : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ))
    (h2 : LKBProof mode fLvl indLvl Γ (.eq b c :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq a c :: Δ) := by
  have hsub := lkb_cutEqSubstR hΔ b c (.eq (a.rename Fin.succ) (.var 0))
    (isSigmaKb_of_isSigma0b fLvl rfl) h2
    (by
      change LKBProof mode fLvl indLvl Γ (.eq ((a.rename Fin.succ).subst (substOne b)) b :: Δ)
      rw [pv1Term_substOne_rename_pub]; exact h1)
  change LKBProof mode fLvl indLvl Γ (.eq ((a.rename Fin.succ).subst (substOne c)) c :: Δ) at hsub
  rwa [pv1Term_substOne_rename_pub] at hsub

/-- Derived term congruence for equality in `LKBProof`. -/
theorem lkb_eqCongr {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx) (f : PV1Term false (ctx + 1))
    (h : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq (f.subst (substOne a)) (f.subst (substOne b)) :: Δ) := by
  have hsub := lkb_cutEqSubstR hΔ a b (.eq ((f.subst (substOne a)).rename Fin.succ) f)
    (isSigmaKb_of_isSigma0b fLvl rfl) h
    (by
      change LKBProof mode fLvl indLvl Γ
        (.eq (((f.subst (substOne a)).rename Fin.succ).subst (substOne a))
          (f.subst (substOne a)) :: Δ)
      rw [pv1Term_substOne_rename_pub]; exact .eqRefl _ List.mem_cons_self)
  change LKBProof mode fLvl indLvl Γ
    (.eq (((f.subst (substOne a)).rename Fin.succ).subst (substOne b))
      (f.subst (substOne b)) :: Δ) at hsub
  rwa [pv1Term_substOne_rename_pub] at hsub

/-- Modus ponens for any `Σ₀ᵇ` implication in `LKBProof`. -/
theorem lkb_mpSigma0b {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) {A B : BussForm ctx}
    (hA0 : IsSigma0b A = true) (hB0 : IsSigma0b B = true)
    (hImp : LKBProof mode fLvl indLvl Γ (.impl A B :: B :: Δ))
    (hA : LKBProof mode fLvl indLvl Γ (A :: Δ)) :
    LKBProof mode fLvl indLvl Γ (B :: Δ) := by
  apply LKBProof.cut (.impl A B) (isSigmaKb_of_isSigma0b fLvl (by simp [IsSigma0b, hA0, hB0])) hImp
  apply LKBProof.implL (isLowerKb_of_isSigma0b fLvl hA0)
  · exact .weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b fLvl hA0) hΔ) hA
  · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b fLvl hB0)

/-- Modus ponens from a `BussBasicAx` implication in `LKBProof`. -/
theorem lkb_basicImpl {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) {A B : BussForm ctx}
    (hA0 : IsSigma0b A = true) (hB0 : IsSigma0b B = true)
    (hax : BussBasicAx ctx (.impl A B)) (hA : LKBProof mode fLvl indLvl Γ (A :: Δ)) :
    LKBProof mode fLvl indLvl Γ (B :: Δ) :=
  lkb_mpSigma0b hΔ hA0 hB0 (.basicAx hax List.mem_cons_self) hA

/-- Modus ponens from an `ArithBasicAx` implication in `LKBProof`. -/
theorem lkb_arithImpl {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) {A B : BussForm ctx}
    (hA0 : IsSigma0b A = true) (hB0 : IsSigma0b B = true)
    (hax : ArithBasicAx ctx (.impl A B)) (hA : LKBProof mode fLvl indLvl Γ (A :: Δ)) :
    LKBProof mode fLvl indLvl Γ (B :: Δ) :=
  lkb_mpSigma0b hΔ hA0 hB0 (.arithAx hax List.mem_cons_self) hA

/-- Modus ponens from a `HierBasicAx` implication in `LKBProof`. -/
theorem lkb_hierImpl {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) {A B : BussForm ctx}
    (hA0 : IsSigma0b A = true) (hB0 : IsSigma0b B = true)
    (hax : HierBasicAx ctx (.impl A B)) (hA : LKBProof mode fLvl indLvl Γ (A :: Δ)) :
    LKBProof mode fLvl indLvl Γ (B :: Δ) :=
  lkb_mpSigma0b hΔ hA0 hB0 (.hierAx hax List.mem_cons_self) hA

/-- Derived transitivity of `≤` in `LKBProof`. -/
theorem lkb_leTrans {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b c : PV1Term false ctx)
    (h1 : LKBProof mode fLvl indLvl Γ (.le a b :: Δ))
    (h2 : LKBProof mode fLvl indLvl Γ (.le b c :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le a c :: Δ) :=
  lkb_basicImpl hΔ rfl rfl (.leTrans a b c) (.conjR hΔ h1 h2)

/-- Derived antisymmetry of `≤` in `LKBProof`. -/
theorem lkb_leAntisym {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx)
    (h1 : LKBProof mode fLvl indLvl Γ (.le a b :: Δ))
    (h2 : LKBProof mode fLvl indLvl Γ (.le b a :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq a b :: Δ) :=
  lkb_basicImpl hΔ rfl rfl (.leAntisym a b) (.conjR hΔ h1 h2)

/-- Contradiction rule in `LKBProof` when `A ∈ Σ_{fLvl-1}ᵇ` is proved on the right and `¬A ∈ Γ`. -/
theorem lkb_contradict {mode : IndMode} {i indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (A : BussForm ctx) (hAi : IsSigmaKb i A = true)
    (hPos : LKBProof mode (i + 1) indLvl Γ (A :: Δ)) (hNeg : .neg A ∈ Γ) :
    LKBProof mode (i + 1) indLvl Γ Δ := by
  have hAs : IsSigmaKb (i + 1) A = true := isSigmaKb_succ hAi
  apply LKBProof.cut A hAs hPos
  exact .weaken (Γ₁ := [.neg A, A]) (Δ₁ := []) (Δ₂ := Δ)
    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ List.mem_cons_of_mem _ hNeg)
      (fun hm' => (List.mem_cons.mp hm').elim (fun h => h ▸ List.mem_cons_self)
        (fun hm'' => absurd hm'' (by simp))))
    (fun _ hh => absurd hh (by simp))
    (allSigmaKb_nil (i + 1) ctx)
    (LKBProof.negL (isLowerKb_succ_of_isSigmaKb hAi)
      (LKBProof.ax (Γ := [A]) (Δ := [A]) List.mem_cons_self List.mem_cons_self hAs))

/-! ### Theorem 1A (`si2_to_ti2`: Buss 1986 `Sⁱ₂ ⊆ Tⁱ₂` for ALL `i : Nat`) -/

/-- Derived `Σᵢᵇ-PIND` rule inside `Ti2Proof i`, proved via linear `Σᵢᵇ-IND` on the binary-prefix
formula `ψ(k) := φ(prefixBits(t, k))` up to `|t|`. -/
theorem ti2_pind_derived {i ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (hφ : IsSigmaKb i φ = true) (hΔ : AllSigmaKb i Δ)
    (hBase : Ti2Proof i Γ (φ.subst (substOne zeroTerm) :: Δ))
    (hStep : Ti2Proof i (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    Ti2Proof i Γ (φ.subst (substOne t) :: Δ) := by
  let t1 : PV1Term false (ctx + 1) := t.rename Fin.succ
  let ψ : BussForm (ctx + 1) := φ.subst (substZeroInPlace (prefixBitsTerm t1 (.var 0)))
  have hψ : IsSigmaKb i ψ = true := by simp only [ψ, isSigmaKb_subst, hφ]
  have hψ_substOne : ∀ u : PV1Term false ctx,
      ψ.subst (substOne u) = φ.subst (substOne (prefixBitsTerm t u)) := by
    intro u; simp only [ψ, bussForm_subst_subst_pub]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [substZeroInPlace, Fin.cases_zero, prefixBitsTerm, PV1Term.subst, vec2_subst_h]
        congr 1; funext q; cases q using Fin.cases with
        | zero => exact pv1Term_substOne_rename_pub t u
        | succ k => rw [Subsingleton.elim k 0]; rfl
    | succ _ => rfl
  have hψ_succ : ψ.subst (substZeroInPlace (succTerm (.var 0))) =
      φ.subst (substZeroInPlace (prefixBitsTerm t1 (succTerm (.var 0)))) := by
    simp only [ψ, bussForm_subst_subst_pub]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [substZeroInPlace, Fin.cases_zero, prefixBitsTerm, PV1Term.subst, vec2_subst_h]
        congr 1; funext q; cases q using Fin.cases with
        | zero =>
            dsimp only [t1]; rw [pv1Term_subst_rename_pub]
            exact pv1Term_subst_var_pub Fin.succ t
        | succ k => rw [Subsingleton.elim k 0]; rfl
    | succ _ => rfl
  have hInd : Ti2Proof i Γ (ψ.subst (substOne (bitLenTerm t)) :: Δ) := by
    apply LKBProof.ind ψ (bitLenTerm t) rfl hψ hΔ
    · rw [hψ_substOne zeroTerm]
      exact lkb_cutEqSubstR hΔ zeroTerm (prefixBitsTerm t zeroTerm) φ hφ
        (lkb_eqSymm hΔ _ _ (.hierAx (.prefixBitsZero t) List.mem_cons_self)) hBase
    · rw [hψ_succ]
      let xNext : PV1Term false (ctx + 1) := prefixBitsTerm t1 (succTerm (.var 0))
      let Γ1 : List (BussForm (ctx + 1)) :=
        ψ :: .le (succTerm (.var 0)) ((bitLenTerm t).rename Fin.succ) :: Γ.map (·.rename Fin.succ)
      let Δ1 : List (BussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllSigmaKb i Δ1 := allSigmaKb_map_rename Fin.succ hΔ
      have hstepEq : Ti2Proof i Γ1 (.eq (prefixBitsTerm t1 (.var 0)) (halfTerm xNext) :: Δ1) := by
        apply lkb_eqSymm hΔ1
        refine lkb_hierImpl hΔ1 rfl rfl (.prefixBitsStep t1 (.var 0)) ?_
        have hle_eq : (bitLenTerm t).rename Fin.succ = bitLenTerm t1 := by
          simp only [bitLenTerm_rename, t1]
        exact .ax (List.mem_cons_of_mem _ (by rw [← hle_eq]; exact List.mem_cons_self))
          List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl)
      have hφHalf : Ti2Proof i Γ1 (φ.subst (substZeroInPlace (halfTerm xNext)) :: Δ1) := by
        let φL : BussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
        have hφL : IsSigmaKb i φL = true := by simp only [φL, isSigmaKb_subst, hφ]
        have hφLu : ∀ u : PV1Term false (ctx + 1),
            φL.subst (substOne u) = φ.subst (substZeroInPlace u) := by
          intro u; simp only [φL, bussForm_subst_subst_pub]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        have hsub := lkb_cutEqSubstR hΔ1 (prefixBitsTerm t1 (.var 0)) (halfTerm xNext) φL hφL
          hstepEq (by rw [hφLu]; exact .ax List.mem_cons_self List.mem_cons_self hψ)
        rwa [hφLu] at hsub
      have hInst := lkb_subst hStep (substZeroInPlace xNext)
      have hHalf_sub : (φ.subst (substZeroInPlace (halfTerm (.var 0)))).subst
          (substZeroInPlace xNext) = φ.subst (substZeroInPlace (halfTerm xNext)) := by
        rw [bussForm_subst_subst_pub]; congr 1; funext j; cases j using Fin.cases <;> rfl
      have hL_sub : ∀ L : List (BussForm ctx),
          (L.map (·.rename Fin.succ)).map (·.subst (substZeroInPlace xNext)) =
            L.map (·.rename Fin.succ) := fun L => by
        induction L with
        | nil => rfl
        | cons γ L' ih =>
            simp only [List.map_cons, ih, bussForm_subst_rename_pub]
            congr 1; exact bussForm_subst_var_pub Fin.succ γ
      simp only [List.map_cons, hHalf_sub, hL_sub] at hInst
      apply LKBProof.cut (φ.subst (substZeroInPlace (halfTerm xNext)))
        (by rw [isSigmaKb_subst]; exact hφ)
      · exact .weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (allSigmaKb_cons (by rw [isSigmaKb_subst]; exact hφ) hΔ1) hφHalf
      · exact .weaken
          (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
          (fun _ h => h) (allSigmaKb_cons (by rw [isSigmaKb_subst]; exact hφ) hΔ1) hInst
  rw [hψ_substOne (bitLenTerm t)] at hInd
  exact lkb_cutEqSubstR hΔ (prefixBitsTerm t (bitLenTerm t)) t φ hφ
    (.hierAx (.prefixBitsSelf t) List.mem_cons_self) hInd

/-- **Theorem 1A (`si2_to_ti2` / Buss 1986 `Sⁱ₂ ⊆ Tⁱ₂` for ALL `i : Nat`):**
Every `Sⁱ₂` proof embeds constructively into `Tⁱ₂` at the exact same level `i` by simulating
`Σᵢᵇ-PIND` with linear `Σᵢᵇ-IND` along the binary-prefix sequence `prefixBits(t, 0..|t|)`. -/
theorem si2_to_ti2 {i ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Si2Proof i Γ Δ) :
    Ti2Proof i Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact .ax h1 h2 hs
  | basicAx hax hm => exact .basicAx hax hm
  | arithAx hax hm => exact .arithAx hax hm
  | hierAx hax hm => exact .hierAx hax hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken h1 h2 hΔ _ ih => exact .weaken h1 h2 hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hs => exact .eqSubst t₁ t₂ φ hs
  | negL h _ ih => exact .negL h ih
  | negR h _ ih => exact .negR h ih
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih1 ih2 => exact .conjR hΔ ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 => exact .disjL h1 h2 ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL h _ _ ih1 ih2 => exact .implL h ih1 ih2
  | implR h _ ih => exact .implR h ih
  | cut A hs _ _ ih1 ih2 => exact .cut A hs ih1 ih2
  | exBL h1 _ ih => exact .exBL h1 ih
  | exBR u h1 hΔ _ _ ih1 ih2 => exact .exBR u h1 hΔ ih1 ih2
  | allBL u h2 hp hΔ _ _ ih1 ih2 => exact .allBL u h2 hp hΔ ih1 ih2
  | allBR h2 hp hΔ _ ih => exact .allBR h2 hp hΔ ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u hΔ _ _ ih1 ih2 => exact .exSharpR u hΔ ih1 ih2
  | allSharpL u hΔ _ _ ih1 ih2 => exact .allSharpL u hΔ ih1 ih2
  | allSharpR hs hΔ _ ih => exact .allSharpR hs hΔ ih
  | pind φ t _ hφ hΔ _ _ ih1 ih2 => exact ti2_pind_derived φ t hφ hΔ ih1 ih2
  | ind _ _ hm => cases hm

/-- Alias for Theorem 1A (`si2_to_ti2`): `Sⁱ₂ ⊆ Tⁱ₂` for every `i : Nat`. -/
theorem si2_embeds_into_ti2 {i ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Si2Proof i Γ Δ) :
    Ti2Proof i Γ Δ :=
  si2_to_ti2 π

/-! ### Theorem 1B (`ti2_to_si2_succ`: Buss 1986 `Tⁱ₂ ⊆ Sⁱ⁺¹₂` for ALL `i : Nat`) -/

private theorem lkb_addCongrR {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (c a b : PV1Term false ctx)
    (h : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq (addTerm c a) (addTerm c b) :: Δ) := by
  have hcg := lkb_eqCongr hΔ a b (addTerm (c.rename Fin.succ) (.var 0)) h
  have hsub : ∀ u : PV1Term false ctx,
      (addTerm (c.rename Fin.succ) (.var 0)).subst (substOne u) = addTerm c u := fun u => by
    rw [addTerm_subst_h, pv1Term_substOne_rename_pub]; rfl
  rwa [hsub a, hsub b] at hcg

private theorem lkb_addCongrL {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (a b c : PV1Term false ctx)
    (h : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq (addTerm a c) (addTerm b c) :: Δ) := by
  have hcg := lkb_eqCongr hΔ a b (addTerm (.var 0) (c.rename Fin.succ)) h
  have hsub : ∀ u : PV1Term false ctx,
      (addTerm (.var 0) (c.rename Fin.succ)).subst (substOne u) = addTerm u c := fun u => by
    rw [addTerm_subst_h, pv1Term_substOne_rename_pub]; rfl
  rwa [hsub a, hsub b] at hcg

private theorem lkb_minCongrR {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigmaKb fLvl Δ) (c a b : PV1Term false ctx)
    (h : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq (minTerm c a) (minTerm c b) :: Δ) := by
  have hcg := lkb_eqCongr hΔ a b (minTerm (c.rename Fin.succ) (.var 0)) h
  have hsub : ∀ u : PV1Term false ctx,
      (minTerm (c.rename Fin.succ) (.var 0)).subst (substOne u) = minTerm c u := fun u => by
    rw [minTerm_subst_h, pv1Term_substOne_rename_pub]; rfl
  rwa [hsub a, hsub b] at hcg

private theorem lkb_halvePowCongrR {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) (t a b : PV1Term false ctx)
    (h : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.eq (halvePowTerm t a) (halvePowTerm t b) :: Δ) := by
  have hcg := lkb_eqCongr hΔ a b (halvePowTerm (t.rename Fin.succ) (.var 0)) h
  have hsub : ∀ u : PV1Term false ctx,
      (halvePowTerm (t.rename Fin.succ) (.var 0)).subst (substOne u) = halvePowTerm t u := fun u => by
    rw [halvePowTerm_subst_h, pv1Term_substOne_rename_pub]; rfl
  rwa [hsub a, hsub b] at hcg

private def halvingNextH {ctx : Nat} (φ : BussForm (ctx + 1)) (u : PV1Term false (ctx + 2)) :
    BussForm (ctx + 2) :=
  φ.subst (Fin.cases u (fun j => .var j.succ.succ))

private theorem halvingPred_substOne_h {ctx : Nat} (t u : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    (halvingPred t φ).subst (substOne u) =
      .exB t (.conj φ (.neg (φ.subst (substZeroInPlace
        (minTerm (t.rename Fin.succ) (addTerm (.var 0)
          (halvePowTerm (t.rename Fin.succ) (u.rename Fin.succ)))))))) := by
  simp only [halvingPred, BussForm.subst, pv1Term_subst_rename_pub]
  have ht : t.subst (substOne u ∘ Fin.succ) = t := pv1Term_subst_id_pub t
  rw [ht, bussForm_subst_rename_pub, bussForm_subst_subst_pub]
  congr 1; congr 1
  · have heq : liftSubst (substOne u) ∘ liftRen Fin.succ = PV1Term.var := by
      funext j; cases j using Fin.cases <;> rfl
    rw [heq, bussForm_subst_id_pub]
  · congr 1; congr 1
    funext j; cases j using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, minTerm_subst_h, addTerm_subst_h, halvePowTerm_subst_h,
          pv1Term_subst_rename_pub]
        have ht1 : t.subst ((liftSubst (substOne u) ∘ Fin.succ) ∘ Fin.succ) = t.rename Fin.succ :=
          pv1Term_subst_var_pub Fin.succ t
        simp only [Function.comp_apply, ht1]; rfl
    | succ _ => rfl

private theorem halvingPred_substZeroInPlace_h {ctx : Nat} (t : PV1Term false ctx)
    (d : PV1Term false (ctx + 1)) (φ : BussForm (ctx + 1)) :
    (halvingPred t φ).subst (substZeroInPlace d) =
      .exB (t.rename Fin.succ) (.conj (φ.rename (liftRen Fin.succ)) (.neg (halvingNextH φ
        (minTerm ((t.rename Fin.succ).rename Fin.succ)
          (addTerm (.var 0) (halvePowTerm ((t.rename Fin.succ).rename Fin.succ)
            (d.rename Fin.succ))))))) := by
  simp only [halvingPred, BussForm.subst, pv1Term_subst_rename_pub, bussForm_subst_rename_pub,
    bussForm_subst_subst_pub, halvingNextH]
  have ht : t.subst (substZeroInPlace d ∘ Fin.succ) = t.rename Fin.succ :=
    pv1Term_subst_var_pub Fin.succ t
  rw [ht]; congr 1; congr 1
  · have heq : liftSubst (substZeroInPlace d) ∘ liftRen Fin.succ =
        fun j => PV1Term.var (liftRen Fin.succ j) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [heq, bussForm_subst_var_pub]
  · congr 1; congr 1
    funext j; cases j using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, minTerm_subst_h, addTerm_subst_h, halvePowTerm_subst_h,
          pv1Term_subst_rename_pub]
        have ht2 : t.subst ((liftSubst (substZeroInPlace d) ∘ Fin.succ) ∘ Fin.succ) =
            (t.rename Fin.succ).rename Fin.succ := by
          rw [pv1Term_rename_rename_pub]
          exact pv1Term_subst_var_pub (Fin.succ ∘ Fin.succ) t
        simp only [Function.comp_apply, ht2]; rfl
    | succ _ => rfl

private theorem substOne_halving_body_h {ctx : Nat} (φ : BussForm (ctx + 1))
    (u v : PV1Term false (ctx + 2)) :
    ((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst (substOne v) =
      halvingNextH φ v ∧
    ((halvingNextH φ u).rename (liftRen Fin.succ)).subst (substOne v) =
      halvingNextH φ (u.subst (substZeroInPlace v)) := by
  constructor
  · rw [bussForm_subst_rename_pub, bussForm_subst_rename_pub]
    have heq : (substOne v ∘ liftRen Fin.succ) ∘ liftRen Fin.succ =
        Fin.cases v (fun j => .var j.succ.succ) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [heq]; rfl
  · simp only [halvingNextH, bussForm_rename_subst_pub, bussForm_subst_subst_pub]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        dsimp only [Fin.cases_zero]
        rw [pv1Term_subst_rename_pub]
        have hcomp : substOne v ∘ liftRen Fin.succ = substZeroInPlace v := by
          funext q; cases q using Fin.cases <;> rfl
        rw [hcomp]
    | succ _ => rfl

private theorem halvingNextH_eqSubstR {i ctx : Nat} {Γ Δ : List (BussForm (ctx + 2))}
    (hΔ : AllSigmaKb (i + 1) Δ) (φ : BussForm (ctx + 1)) (hφ : IsSigmaKb i φ = true)
    (u v : PV1Term false (ctx + 2))
    (heq : Si2Proof (i + 1) Γ (.eq u v :: Δ))
    (h : Si2Proof (i + 1) Γ (halvingNextH φ u :: Δ)) :
    Si2Proof (i + 1) Γ (halvingNextH φ v :: Δ) := by
  let ψ : BussForm (ctx + 3) := φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ.succ))
  have hψ : IsSigmaKb (i + 1) ψ = true := isSigmaKb_succ (by simp [ψ, isSigmaKb_subst, hφ])
  have hsub : ∀ w : PV1Term false (ctx + 2), ψ.subst (substOne w) = halvingNextH φ w := by
    intro w; simp only [ψ, halvingNextH, bussForm_subst_subst_pub]
    congr 1; funext j; cases j using Fin.cases <;> rfl
  have hres := lkb_cutEqSubstR hΔ u v ψ hψ heq (by rw [hsub]; exact h)
  rwa [hsub] at hres

private theorem halvingPred_rename_succ_h {ctx : Nat} (t : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    (halvingPred t φ).rename Fin.succ =
      .exB ((t.rename Fin.succ).rename Fin.succ)
        (.conj ((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))
          (.neg ((halvingNextH φ (minTerm ((t.rename Fin.succ).rename Fin.succ)
            (addTerm (.var 0) (halvePowTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1))))).rename
              (liftRen Fin.succ)))) := rfl

private theorem halvingNextH_neg_eqSubstR {i ctx : Nat} {Γ Δ : List (BussForm (ctx + 2))}
    (hΔ : AllSigmaKb (i + 1) Δ) (φ : BussForm (ctx + 1)) (hφ : IsSigmaKb i φ = true)
    (u v : PV1Term false (ctx + 2))
    (heq : Si2Proof (i + 1) Γ (.eq u v :: Δ))
    (hneg : .neg (halvingNextH φ v) ∈ Γ) :
    Si2Proof (i + 1) Γ (.neg (halvingNextH φ u) :: Δ) := by
  have hu_i : IsSigmaKb i (halvingNextH φ u) = true := by simp [halvingNextH, isSigmaKb_subst, hφ]
  have hv_i : IsSigmaKb i (halvingNextH φ v) = true := by simp [halvingNextH, isSigmaKb_subst, hφ]
  apply LKBProof.negR (isLowerKb_succ_of_isSigmaKb hu_i)
  have hsub := halvingNextH_eqSubstR hΔ φ hφ u v
    (.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
      (allSigmaKb_cons (isSigmaKb_of_isSigma0b (i + 1) rfl) hΔ) heq)
    (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_succ hu_i))
  exact lkb_contradict (halvingNextH φ v) hv_i hsub (List.mem_cons_of_mem _ hneg)

/-- Single-step derivation of linear `Σᵢᵇ-IND` inside `Sⁱ⁺¹₂` via `Σᵢ₊₁ᵇ-PIND` on `halvingPred t φ`
for EVERY level `i : Nat`. -/
theorem ti2_ind_in_si2_succ {i ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (hφ : IsSigmaKb i φ = true) (hΔ : AllSigmaKb (i + 1) Δ)
    (ihBase : Si2Proof (i + 1) Γ (φ.subst (substOne zeroTerm) :: Δ))
    (ihStep : Si2Proof (i + 1)
      (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    Si2Proof (i + 1) Γ (φ.subst (substOne t) :: Δ) := by
  let φt : BussForm ctx := φ.subst (substOne t)
  have hφt_i : IsSigmaKb i φt = true := by simp [φt, isSigmaKb_subst, hφ]
  have hφt_s : IsSigmaKb (i + 1) φt = true := isSigmaKb_succ hφt_i
  let θ := halvingPred t φ
  have hθ_s : IsSigmaKb (i + 1) θ = true := isSigmaKb_halvingPred hφ
  let Γ' : List (BussForm ctx) := .neg φt :: Γ
  have hPind : Si2Proof (i + 1) Γ' (θ.subst (substOne t) :: Δ) := by
    apply LKBProof.pind θ t rfl hθ_s hΔ
    · -- Base `d = 0`: witness `b = 0`, using `0 + halvePow(t, 0) ≥ t + 1 ≥ t` so `min(t, 0 + H0) = t`
      rw [halvingPred_substOne_h]
      apply LKBProof.exBR zeroTerm (Nat.succ_le_succ (Nat.zero_le i)) hΔ
      · exact .basicAx (.leZero t) List.mem_cons_self
      · apply LKBProof.conjR hΔ
        · exact .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
            (allSigmaKb_cons (isSigmaKb_succ (by simp [isSigmaKb_subst, hφ])) hΔ) ihBase
        · let H0 := halvePowTerm t zeroTerm
          let u0 := minTerm t (addTerm zeroTerm H0)
          have hsub0 : (φ.subst (substZeroInPlace (minTerm (t.rename Fin.succ)
              (addTerm (.var 0) (halvePowTerm (t.rename Fin.succ)
                (zeroTerm.rename Fin.succ)))))).subst (substOne zeroTerm) =
              φ.subst (substOne u0) := by
            rw [bussForm_subst_subst_pub]; congr 1; funext j; cases j using Fin.cases with
            | zero =>
                simp only [substZeroInPlace, Fin.cases_zero, minTerm_subst_h, addTerm_subst_h,
                  halvePowTerm_subst_h, zeroTerm_subst_h, pv1Term_subst_rename_pub]
                have ht : t.subst (substOne zeroTerm ∘ Fin.succ) = t := pv1Term_subst_id_pub t
                rw [ht]; rfl
            | succ _ => rfl
          have h0eq : Si2Proof (i + 1) Γ' (.eq (addTerm zeroTerm H0) H0 :: Δ) :=
            .arithAx (.addZeroLeft H0) List.mem_cons_self
          have hle3 : Si2Proof (i + 1) Γ' (.le t H0 :: Δ) :=
            lkb_leTrans hΔ t (succTerm t) H0 (.arithAx (.succLe t) List.mem_cons_self)
              (.arithAx (.halvePowZero t) List.mem_cons_self)
          have hle4 : Si2Proof (i + 1) Γ' (.le t (addTerm zeroTerm H0) :: Δ) := by
            have hsub := lkb_cutEqSubstR hΔ H0 (addTerm zeroTerm H0)
              (.le (t.rename Fin.succ) (.var 0)) (isSigmaKb_of_isSigma0b (i + 1) rfl)
              (lkb_eqSymm hΔ _ _ h0eq)
              (by rw [BussForm.subst, pv1Term_substOne_rename_pub]; exact hle3)
            rwa [BussForm.subst, pv1Term_substOne_rename_pub] at hsub
          have hu0_eq_t : Si2Proof (i + 1) Γ' (.eq u0 t :: Δ) :=
            lkb_arithImpl hΔ rfl rfl (.minEqLeft t (addTerm zeroTerm H0)) hle4
          rw [BussForm.subst, hsub0]
          apply LKBProof.negR (isLowerKb_succ_of_isSigmaKb (by simp [isSigmaKb_subst, hφ]))
          have hφt_der : Si2Proof (i + 1) (φ.subst (substOne u0) :: Γ') (φt :: Δ) :=
            lkb_cutEqSubstR hΔ u0 t φ (isSigmaKb_succ hφ)
              (.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
                (allSigmaKb_cons (isSigmaKb_of_isSigma0b (i + 1) rfl) hΔ) hu0_eq_t)
              (.ax List.mem_cons_self List.mem_cons_self
                (isSigmaKb_succ (by simp [isSigmaKb_subst, hφ])))
          exact lkb_contradict φt hφt_i hφt_der (List.mem_cons_of_mem _ List.mem_cons_self)
    · -- Inductive step `θ(⌊d/2⌋) ⊢ θ(d)`: split on `d = 0`, `H_half = H = 1`, or `H_half = 2 * H`
      rw [halvingPred_substZeroInPlace_h]
      let t2 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
      let d2 : PV1Term false (ctx + 2) := .var 1
      let b2 : PV1Term false (ctx + 2) := .var 0
      let H_half : PV1Term false (ctx + 2) := halvePowTerm t2 (halfTerm d2)
      let H : PV1Term false (ctx + 2) := halvePowTerm t2 d2
      let nextHalf := minTerm t2 (addTerm b2 H_half)
      let nextCur := minTerm t2 (addTerm b2 H)
      let φt2 : BussForm (ctx + 2) := (φt.rename Fin.succ).rename Fin.succ
      have hφt2_i : IsSigmaKb i φt2 = true := by simp [φt2, hφt_i]
      let Δ2 : List (BussForm (ctx + 2)) := (Δ.map (·.rename Fin.succ)).map (·.rename Fin.succ)
      have hΔ2 : AllSigmaKb (i + 1) Δ2 := allSigmaKb_map_rename Fin.succ (allSigmaKb_map_rename Fin.succ hΔ)
      have hΔ2θ : AllSigmaKb (i + 1) (θ.rename Fin.succ :: Δ2) :=
        allSigmaKb_cons (by rw [isSigmaKb_rename]; exact hθ_s) hΔ2
      apply LKBProof.exBL (Nat.succ_le_succ (Nat.zero_le i))
      apply LKBProof.weaken
        (Γ₁ := .conj (halvingNextH φ b2) (.neg (halvingNextH φ nextHalf)) :: .le b2 t2 ::
          (Γ'.map (·.rename Fin.succ)).map (·.rename Fin.succ))
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ (by
              have heq : halvingNextH φ b2 = φ.rename (liftRen Fin.succ) := by
                simp only [halvingNextH, b2, ← bussForm_subst_var_pub]
                congr 1; funext j; cases j using Fin.cases <;> rfl
              rw [heq]; exact List.mem_cons_self)
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun _ h => h) hΔ2θ
      apply LKBProof.conjL
      let Γ2 := halvingNextH φ b2 :: .neg (halvingNextH φ nextHalf) :: .le b2 t2 ::
        (Γ'.map (·.rename Fin.succ)).map (·.rename Fin.succ)
      have hφb2_mem : halvingNextH φ b2 ∈ Γ2 := List.mem_cons_self
      have hnegHalf_mem : .neg (halvingNextH φ nextHalf) ∈ Γ2 :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have hb2_le : .le b2 t2 ∈ Γ2 :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnegφt2_mem : .neg φt2 ∈ Γ2 :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self))))
      have hnextId : nextCur.subst (substZeroInPlace b2) = nextCur := by
        have hid : substZeroInPlace b2 = PV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hid, pv1Term_subst_id_pub]
      let sameWitness {Γ0 : List (BussForm (ctx + 2))} (hΓ2 : ∀ γ ∈ Γ2, γ ∈ Γ0)
          (hH : Si2Proof (i + 1) Γ0 (.eq H H_half :: Δ2)) :
          Si2Proof (i + 1) Γ0 (θ.rename Fin.succ :: Δ2) := by
        have hNextEq := lkb_minCongrR hΔ2 t2 (addTerm b2 H) (addTerm b2 H_half)
          (lkb_addCongrR hΔ2 b2 H H_half hH)
        rw [halvingPred_rename_succ_h]
        apply LKBProof.exBR b2 (Nat.succ_le_succ (Nat.zero_le i)) hΔ2
        · exact .ax (hΓ2 _ hb2_le) List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)
        · apply LKBProof.conjR hΔ2
          · change Si2Proof (i + 1) Γ0
              (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst (substOne b2) :: Δ2)
            rw [(substOne_halving_body_h φ nextCur b2).1]
            exact .ax (hΓ2 _ hφb2_mem) List.mem_cons_self
              (isSigmaKb_succ (by simp [halvingNextH, isSigmaKb_subst, hφ]))
          · change Si2Proof (i + 1) Γ0
              (.neg (((halvingNextH φ nextCur).rename (liftRen Fin.succ)).subst (substOne b2)) :: Δ2)
            rw [(substOne_halving_body_h φ nextCur b2).2, hnextId]
            exact halvingNextH_neg_eqSubstR hΔ2 φ hφ nextCur nextHalf hNextEq (hΓ2 _ hnegHalf_mem)
      apply LKBProof.cut (.disj (.eq d2 zeroTerm) (.neg (.eq d2 zeroTerm)))
        (isSigmaKb_of_isSigma0b (i + 1) rfl)
      · exact .basicAx (.eqDec d2 zeroTerm) List.mem_cons_self
      · apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl)
          (isSigmaKb_of_isSigma0b (i + 1) rfl)
        · -- Case `d2 = 0`: `halfTerm d2 = d2`, so `H = H_half`
          have hd_half : Si2Proof (i + 1) (.eq d2 zeroTerm :: Γ2) (.eq d2 (halfTerm d2) :: Δ2) := by
            have h1 : Si2Proof (i + 1) (.eq d2 zeroTerm :: Γ2)
                (.eq (halfTerm d2) (halfTerm zeroTerm) :: Δ2) :=
              lkb_eqCongr hΔ2 d2 zeroTerm (halfTerm (.var 0))
                (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            have h2 : Si2Proof (i + 1) (.eq d2 zeroTerm :: Γ2)
                (.eq (halfTerm zeroTerm) zeroTerm :: Δ2) :=
              .arithAx .halfZero List.mem_cons_self
            have h3 : Si2Proof (i + 1) (.eq d2 zeroTerm :: Γ2) (.eq zeroTerm d2 :: Δ2) :=
              lkb_eqSymm hΔ2 d2 zeroTerm
                (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            exact lkb_eqSymm hΔ2 _ _ (lkb_eqTrans hΔ2 _ _ _ h1 (lkb_eqTrans hΔ2 _ _ _ h2 h3))
          exact sameWitness (fun _ hm => List.mem_cons_of_mem _ hm)
            (lkb_halvePowCongrR hΔ2 t2 d2 (halfTerm d2) hd_half)
        · -- Case `d2 ≠ 0`: split via `halvePowStep t2 d2`
          let stepDisj := BussForm.disj
            (.conj (.eq H_half oneTerm) (.eq H oneTerm)) (.eq H_half (s0Term H))
          apply LKBProof.cut stepDisj (isSigmaKb_of_isSigma0b (i + 1) rfl)
          · exact lkb_arithImpl hΔ2θ rfl rfl (.halvePowStep t2 d2)
              (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
          · apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl)
              (isSigmaKb_of_isSigma0b (i + 1) rfl)
            · apply LKBProof.conjL
              have hH_eq : Si2Proof (i + 1)
                  (.eq H_half oneTerm :: .eq H oneTerm :: .neg (.eq d2 zeroTerm) :: Γ2)
                  (.eq H H_half :: Δ2) :=
                lkb_eqTrans hΔ2 H oneTerm H_half
                  (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                    (isSigmaKb_of_isSigma0b (i + 1) rfl))
                  (lkb_eqSymm hΔ2 H_half oneTerm
                    (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
              exact sameWitness (fun _ hm => List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hH_eq
            · let Γ3 := .eq H_half (s0Term H) :: .neg (.eq d2 zeroTerm) :: Γ2
              have hΓ3 : ∀ γ ∈ Γ2, γ ∈ Γ3 := fun _ hm =>
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
              let φm := halvingNextH φ nextCur
              have hφm_i : IsSigmaKb i φm = true := by simp [φm, halvingNextH, isSigmaKb_subst, hφ]
              have hφm_s : IsSigmaKb (i + 1) φm = true := isSigmaKb_succ hφm_i
              have hΔ2m : AllSigmaKb (i + 1) (φm :: Δ2) := allSigmaKb_cons hφm_s hΔ2
              apply LKBProof.cut φm hφm_s
              · have hwk : Si2Proof (i + 1) Γ3 (θ.rename Fin.succ :: φm :: Δ2) := by
                  rw [halvingPred_rename_succ_h]
                  apply LKBProof.exBR b2 (Nat.succ_le_succ (Nat.zero_le i)) hΔ2m
                  · exact .ax (hΓ3 _ hb2_le) List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)
                  · apply LKBProof.conjR hΔ2m
                    · change Si2Proof (i + 1) Γ3
                        (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                          (substOne b2) :: φm :: Δ2)
                      rw [(substOne_halving_body_h φ nextCur b2).1]
                      exact .ax (hΓ3 _ hφb2_mem) List.mem_cons_self
                        (isSigmaKb_succ (by simp [halvingNextH, isSigmaKb_subst, hφ]))
                    · change Si2Proof (i + 1) Γ3
                        (.neg (((halvingNextH φ nextCur).rename (liftRen Fin.succ)).subst
                          (substOne b2)) :: φm :: Δ2)
                      rw [(substOne_halving_body_h φ nextCur b2).2, hnextId]
                      exact LKBProof.negR (isLowerKb_succ_of_isSigmaKb hφm_i)
                        (.ax List.mem_cons_self List.mem_cons_self hφm_s)
                exact .weaken (fun _ h => h)
                  (fun δ hm => by
                    rcases List.mem_cons.mp hm with rfl | hm1
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rcases List.mem_cons.mp hm1 with rfl | hm2
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
                  (allSigmaKb_cons (by rw [isSigmaKb_rename]; exact hθ_s) hΔ2m) hwk
              · let Γ4 := φm :: Γ3
                have hΓ4 : ∀ γ ∈ Γ2, γ ∈ Γ4 := fun _ hm => List.mem_cons_of_mem _ (hΓ3 _ hm)
                apply LKBProof.cut (.disj (.le t2 (addTerm b2 H)) (.le (addTerm b2 H) t2))
                  (isSigmaKb_of_isSigma0b (i + 1) rfl)
                · exact .basicAx (.leTotal t2 (addTerm b2 H)) List.mem_cons_self
                · apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl)
                    (isSigmaKb_of_isSigma0b (i + 1) rfl)
                  · -- `t2 ≤ b2 + H`: `nextCur = t2`, so `φm = φt2`, contradicting `¬φt2`
                    have hmt : Si2Proof (i + 1) (.le t2 (addTerm b2 H) :: Γ4) (.eq nextCur t2 :: Δ2) :=
                      lkb_arithImpl hΔ2 rfl rfl (.minEqLeft t2 (addTerm b2 H))
                        (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
                    have hφt2_r : Si2Proof (i + 1) (.le t2 (addTerm b2 H) :: Γ4) (φt2 :: Δ2) := by
                      have hsub := halvingNextH_eqSubstR hΔ2 φ hφ nextCur t2 hmt
                        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hφm_s)
                      have heq_φt2 : halvingNextH φ t2 = φt2 := by
                        dsimp only [halvingNextH, φt2, φt]
                        rw [bussForm_rename_subst_pub, bussForm_rename_subst_pub]
                        congr 1; funext j; cases j using Fin.cases <;> rfl
                      rwa [heq_φt2] at hsub
                    exact .weaken (fun _ h => h) (fun _ hm => List.mem_cons_of_mem _ hm) hΔ2
                      (lkb_contradict φt2 hφt2_i hφt2_r
                        (List.mem_cons_of_mem _ (hΓ4 _ hnegφt2_mem)))
                  · -- `b2 + H ≤ t2`: witness `b' := nextCur`, using `nextCur + H = b2 + H_half`
                    let Γ5 := .le (addTerm b2 H) t2 :: Γ4
                    have hΓ5 : ∀ γ ∈ Γ2, γ ∈ Γ5 := fun _ hm => List.mem_cons_of_mem _ (hΓ4 _ hm)
                    have hm_eq : Si2Proof (i + 1) Γ5 (.eq nextCur (addTerm b2 H) :: Δ2) :=
                      lkb_arithImpl hΔ2 rfl rfl (.minEqRight t2 (addTerm b2 H))
                        (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
                    have hm_le : Si2Proof (i + 1) Γ5 (.le nextCur t2 :: Δ2) := by
                      have h := lkb_cutEqSubstR hΔ2 (addTerm b2 H) nextCur
                        (.le (.var 0) (t2.rename Fin.succ)) (isSigmaKb_of_isSigma0b (i + 1) rfl)
                        (lkb_eqSymm hΔ2 _ _ hm_eq)
                        (by
                          rw [BussForm.subst, pv1Term_substOne_rename_pub]
                          exact .ax List.mem_cons_self List.mem_cons_self
                            (isSigmaKb_of_isSigma0b (i + 1) rfl))
                      rwa [BussForm.subst, pv1Term_substOne_rename_pub] at h
                    have hm_plus_H : Si2Proof (i + 1) Γ5
                        (.eq (addTerm nextCur H) (addTerm b2 H_half) :: Δ2) := by
                      have h1 := lkb_addCongrL hΔ2 nextCur (addTerm b2 H) H hm_eq
                      have h2 : Si2Proof (i + 1) Γ5
                          (.eq (addTerm (addTerm b2 H) H) (addTerm b2 (addTerm H H)) :: Δ2) :=
                        .arithAx (.addAssoc b2 H H) List.mem_cons_self
                      have h3 : Si2Proof (i + 1) Γ5
                          (.eq (addTerm b2 (addTerm H H)) (addTerm b2 (s0Term H)) :: Δ2) :=
                        lkb_addCongrR hΔ2 b2 (addTerm H H) (s0Term H)
                          (.arithAx (.addS0Self H) List.mem_cons_self)
                      have h4 : Si2Proof (i + 1) Γ5
                          (.eq (addTerm b2 (s0Term H)) (addTerm b2 H_half) :: Δ2) :=
                        lkb_addCongrR hΔ2 b2 (s0Term H) H_half
                          (lkb_eqSymm hΔ2 H_half (s0Term H)
                            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                              List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl)))
                      exact lkb_eqTrans hΔ2 _ _ _ h1
                        (lkb_eqTrans hΔ2 _ _ _ h2 (lkb_eqTrans hΔ2 _ _ _ h3 h4))
                    have hmin_eq := lkb_minCongrR hΔ2 t2 (addTerm nextCur H) (addTerm b2 H_half) hm_plus_H
                    rw [halvingPred_rename_succ_h]
                    apply LKBProof.exBR nextCur (Nat.succ_le_succ (Nat.zero_le i)) hΔ2
                    · exact hm_le
                    · apply LKBProof.conjR hΔ2
                      · change Si2Proof (i + 1) Γ5
                          (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                            (substOne nextCur) :: Δ2)
                        rw [(substOne_halving_body_h φ nextCur nextCur).1]
                        exact .ax (List.mem_cons_of_mem _ List.mem_cons_self)
                          List.mem_cons_self hφm_s
                      · change Si2Proof (i + 1) Γ5
                          (.neg (((halvingNextH φ nextCur).rename (liftRen Fin.succ)).subst
                            (substOne nextCur)) :: Δ2)
                        rw [(substOne_halving_body_h φ nextCur nextCur).2]
                        have hsubN : nextCur.subst (substZeroInPlace nextCur) =
                            minTerm t2 (addTerm nextCur H) := by
                          dsimp only [nextCur, b2, H]
                          simp only [minTerm_subst_h, addTerm_subst_h, halvePowTerm_subst_h]
                          have ht2 : t2.subst (substZeroInPlace nextCur) = t2 := by
                            dsimp only [t2]; rw [pv1Term_subst_rename_pub]
                            exact pv1Term_subst_var_pub Fin.succ (t.rename Fin.succ)
                          have hd2 : d2.subst (substZeroInPlace nextCur) = d2 := rfl
                          rw [ht2, hd2]; rfl
                        rw [hsubN]
                        exact halvingNextH_neg_eqSubstR hΔ2 φ hφ
                          (minTerm t2 (addTerm nextCur H)) nextHalf hmin_eq (hΓ5 _ hnegHalf_mem)
  -- Eliminate `θ(t)` against `ihStep`:
  have hMain : Si2Proof (i + 1) Γ' Δ := by
    apply LKBProof.cut (θ.subst (substOne t)) (by rw [isSigmaKb_subst]; exact hθ_s) hPind
    rw [halvingPred_substOne_h]
    apply LKBProof.exBL (Nat.succ_le_succ (Nat.zero_le i))
    let t1 : PV1Term false (ctx + 1) := t.rename Fin.succ
    let u1 : PV1Term false (ctx + 1) := minTerm t1 (addTerm (.var 0) (halvePowTerm t1 t1))
    let Δ1 : List (BussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
    have hΔ1 : AllSigmaKb (i + 1) Δ1 := allSigmaKb_map_rename Fin.succ hΔ
    apply LKBProof.weaken
      (Γ₁ := .conj φ (.neg (φ.subst (substZeroInPlace u1))) :: .le (.var 0) t1 ::
        Γ'.map (·.rename Fin.succ))
      (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
      (fun _ h => h) hΔ1
    apply LKBProof.conjL
    let Γb := φ :: .neg (φ.subst (substZeroInPlace u1)) :: .le (.var 0) t1 ::
      Γ'.map (·.rename Fin.succ)
    have hnegφt1_mem : .neg (φt.rename Fin.succ) ∈ Γb :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    apply LKBProof.cut (.disj (.le t1 (.var 0)) (.le (succTerm (.var 0)) t1))
      (isSigmaKb_of_isSigma0b (i + 1) rfl)
    · exact .arithAx (.ltSucc t1 (.var 0)) List.mem_cons_self
    · apply LKBProof.disjL (isSigmaKb_of_isSigma0b (i + 1) rfl) (isSigmaKb_of_isSigma0b (i + 1) rfl)
      · -- Case `t1 ≤ b`: combined with `b ≤ t1` gives `b = t1`, contradicting `¬φt↑`
        have heq_bt : Si2Proof (i + 1) (.le t1 (.var 0) :: Γb) (.eq (.var 0) t1 :: Δ1) :=
          lkb_leAntisym hΔ1 (.var 0) t1
            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self))) List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
        let φL : BussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
        have hφL_s : IsSigmaKb (i + 1) φL = true := isSigmaKb_succ (by simp [φL, isSigmaKb_subst, hφ])
        have hφL0 : φL.subst (substOne (.var 0)) = φ := by
          simp only [φL, bussForm_subst_subst_pub]
          conv_rhs => rw [← bussForm_subst_id_pub φ]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        have hφLt : φL.subst (substOne t1) = φt.rename Fin.succ := by
          simp only [φL, φt, bussForm_subst_subst_pub, bussForm_rename_subst_pub]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        have hφ_t1 : Si2Proof (i + 1) (.le t1 (.var 0) :: Γb) (φt.rename Fin.succ :: Δ1) := by
          have hsub := lkb_cutEqSubstR hΔ1 (.var 0) t1 φL hφL_s heq_bt
            (by
              rw [hφL0]
              exact .ax (List.mem_cons_of_mem _ List.mem_cons_self)
                List.mem_cons_self (isSigmaKb_succ hφ))
          rwa [hφLt] at hsub
        exact lkb_contradict (φt.rename Fin.succ) (by rw [isSigmaKb_rename]; exact hφt_i)
          hφ_t1 (List.mem_cons_of_mem _ hnegφt1_mem)
      · -- Case `b + 1 ≤ t1`: `u1 = b + 1`, contradicting `¬φ(u1)` via `ihStep`
        let Γc := .le (succTerm (.var 0)) t1 :: Γb
        have hu1_eq : Si2Proof (i + 1) Γc (.eq u1 (succTerm (.var 0)) :: Δ1) := by
          have hhp : Si2Proof (i + 1) Γc (.eq (halvePowTerm t1 t1) oneTerm :: Δ1) :=
            .arithAx (.halvePowSelf t1) List.mem_cons_self
          have hadd1 := lkb_addCongrR hΔ1 (.var 0) (halvePowTerm t1 t1) oneTerm hhp
          have hadd2 : Si2Proof (i + 1) Γc
              (.eq (addTerm (.var 0) oneTerm) (succTerm (.var 0)) :: Δ1) :=
            .arithAx (.addOneSucc (.var 0)) List.mem_cons_self
          have haddS := lkb_eqTrans hΔ1 _ _ _ hadd1 hadd2
          have hleS : Si2Proof (i + 1) Γc (.le (addTerm (.var 0) (halvePowTerm t1 t1)) t1 :: Δ1) := by
            have h := lkb_cutEqSubstR hΔ1 (succTerm (.var 0)) (addTerm (.var 0) (halvePowTerm t1 t1))
              (.le (.var 0) (t1.rename Fin.succ)) (isSigmaKb_of_isSigma0b (i + 1) rfl)
              (lkb_eqSymm hΔ1 _ _ haddS)
              (by
                rw [BussForm.subst, pv1Term_substOne_rename_pub]
                exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b (i + 1) rfl))
            rwa [BussForm.subst, pv1Term_substOne_rename_pub] at h
          have hminR := lkb_arithImpl hΔ1 rfl rfl
            (.minEqRight t1 (addTerm (.var 0) (halvePowTerm t1 t1))) hleS
          exact lkb_eqTrans hΔ1 _ _ _ hminR haddS
        have hφ_succ : Si2Proof (i + 1) Γc (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ1) :=
          .weaken
            (fun γ hm => by
              rcases List.mem_cons.mp hm with rfl | hm1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hm1 with rfl | hm2
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)))))
            (fun _ h => h)
            (allSigmaKb_cons (isSigmaKb_succ (by simp [isSigmaKb_subst, hφ])) hΔ1) ihStep
        let ψ : BussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
        have hψ_s : IsSigmaKb (i + 1) ψ = true := isSigmaKb_succ (by simp [ψ, isSigmaKb_subst, hφ])
        have hψu : ∀ u : PV1Term false (ctx + 1),
            ψ.subst (substOne u) = φ.subst (substZeroInPlace u) := by
          intro u; simp only [ψ, bussForm_subst_subst_pub]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        have hφ_u1 : Si2Proof (i + 1) Γc (φ.subst (substZeroInPlace u1) :: Δ1) := by
          have hsub := lkb_cutEqSubstR hΔ1 (succTerm (.var 0)) u1 ψ hψ_s
            (lkb_eqSymm hΔ1 _ _ hu1_eq) (by rw [hψu]; exact hφ_succ)
          rwa [hψu] at hsub
        exact lkb_contradict (φ.subst (substZeroInPlace u1)) (by simp [isSigmaKb_subst, hφ])
          hφ_u1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply LKBProof.cut (.neg φt) (isSigmaKb_neg_of_isLowerKb (isLowerKb_succ_of_isSigmaKb hφt_i))
  · apply LKBProof.negR (isLowerKb_succ_of_isSigmaKb hφt_i)
    exact .ax List.mem_cons_self List.mem_cons_self hφt_s
  · exact .weaken (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hΔ hMain

/-- **Theorem 1B (`ti2Conserv_to_si2_succ` / Buss 1986 `Tⁱ₂ ⊆ Sⁱ⁺¹₂` on full `Σᵢ₊₁ᵇ` sequents):**
Every `Ti2ConservProof i Γ Δ` embeds into `Si2Proof (i + 1) Γ Δ` for every `i : Nat`. -/
theorem ti2Conserv_to_si2_succ {i ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : Ti2ConservProof i Γ Δ) : Si2Proof (i + 1) Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact .ax h1 h2 hs
  | basicAx hax hm => exact .basicAx hax hm
  | arithAx hax hm => exact .arithAx hax hm
  | hierAx hax hm => exact .hierAx hax hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken h1 h2 hΔ _ ih => exact .weaken h1 h2 hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hs => exact .eqSubst t₁ t₂ φ hs
  | negL h _ ih => exact .negL h ih
  | negR h _ ih => exact .negR h ih
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih1 ih2 => exact .conjR hΔ ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 => exact .disjL h1 h2 ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL h _ _ ih1 ih2 => exact .implL h ih1 ih2
  | implR h _ ih => exact .implR h ih
  | cut A hs _ _ ih1 ih2 => exact .cut A hs ih1 ih2
  | exBL h1 _ ih => exact .exBL h1 ih
  | exBR u h1 hΔ _ _ ih1 ih2 => exact .exBR u h1 hΔ ih1 ih2
  | allBL u h2 hp hΔ _ _ ih1 ih2 => exact .allBL u h2 hp hΔ ih1 ih2
  | allBR h2 hp hΔ _ ih => exact .allBR h2 hp hΔ ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u hΔ _ _ ih1 ih2 => exact .exSharpR u hΔ ih1 ih2
  | allSharpL u hΔ _ _ ih1 ih2 => exact .allSharpL u hΔ ih1 ih2
  | allSharpR hs hΔ _ ih => exact .allSharpR hs hΔ ih
  | pind _ _ hm => cases hm
  | ind φ t _ hφ hΔ _ _ ih1 ih2 => exact ti2_ind_in_si2_succ φ t hφ hΔ ih1 ih2

/-- **Theorem 1B (`ti2_to_si2_succ` / Buss 1986 `Tⁱ₂ ⊆ Sⁱ⁺¹₂` for ALL `i : Nat`):**
Every `Ti2Proof i Γ Δ` embeds into `Si2Proof (i + 1) Γ Δ`. -/
theorem ti2_to_si2_succ {i ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Ti2Proof i Γ Δ) :
    Si2Proof (i + 1) Γ Δ :=
  ti2Conserv_to_si2_succ (ti2_to_ti2Conserv π)

/-- Alias for Theorem 1B (`ti2_to_si2_succ`): `Tⁱ₂ ⊆ Sⁱ⁺¹₂` for every `i : Nat`. -/
theorem ti2_embeds_into_si2_succ {i ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : Ti2Proof i Γ Δ) :
    Si2Proof (i + 1) Γ Δ :=
  ti2_to_si2_succ π

/-- Level monotonicity `Ti2Proof i Γ Δ → Ti2Proof j Γ Δ` for all `i ≤ j`. -/
theorem ti2_mono {i j ctx : Nat} (hij : i ≤ j) {Γ Δ : List (BussForm ctx)} (π : Ti2Proof i Γ Δ) :
    Ti2Proof j Γ Δ :=
  lkb_mono hij hij π

/-- **Buss (1986) Full Hierarchy Union (`s2_eq_union_ti2`):**
`S₂ = ⋃ᵢ Sⁱ₂` proves the exact same sequents as `⋃ᵢ Tⁱ₂`. -/
theorem s2_eq_union_ti2 {ctx : Nat} (Γ Δ : List (BussForm ctx)) :
    S2Proof Γ Δ ↔ ∃ i : Nat, Ti2Proof i Γ Δ :=
  ⟨fun ⟨i, π⟩ => ⟨i, si2_to_ti2 π⟩, fun ⟨i, π⟩ => ⟨i + 1, ti2_to_si2_succ π⟩⟩

/-! ## Section 4: Parametric Level-`i` Oracle Classes (`SigmaPOrc`, `FP^{Σᵖᵢ}`, `PLS^{Σᵖᵢ}`) -/

/-- Canonical level-`i` bounded-quantifier polynomial-hierarchy predicate syntax:
level `0` is quantifier-free `PV₁`, and level `i + 1` adds an outer polynomially bounded
existential quantifier over the negation of a level-`i` predicate. -/
inductive SigmaPOrcPred : Nat → Nat → Type
  | base {k : Nat} (f : PV1Func false k) : SigmaPOrcPred 0 k
  | exNot {i k : Nat} (bound : PV1Func false k) (inner : SigmaPOrcPred i (k + 1)) :
      SigmaPOrcPred (i + 1) k

/-- Standard-model truth predicate `SigmaPOrc p xs` for the level-`i` polynomial hierarchy:
`i = 0` is `PV₁` non-zero evaluation; `i + 1` is `∃ y ≤ bound(xs), ¬ SigmaPOrc inner (y, xs)`. -/
def SigmaPOrc : ∀ {i k : Nat}, SigmaPOrcPred i k → (Fin k → Nat) → Prop
  | 0, _, .base f, xs => evalPV1Pure f xs ≠ 0
  | _ + 1, _, .exNot bd inner, xs =>
      ∃ y : Nat, y ≤ evalPV1Pure bd xs ∧ ¬ SigmaPOrc inner (consEnv y xs)

/-- Choice-free computable Boolean evaluator for `SigmaPOrc`. -/
def evalSigmaPOrcBool : ∀ {i k : Nat}, SigmaPOrcPred i k → (Fin k → Nat) → Bool
  | 0, _, .base f, xs => decide (evalPV1Pure f xs ≠ 0)
  | _ + 1, _, .exNot bd inner, xs =>
      (List.range (evalPV1Pure bd xs + 1)).any (fun y => !(evalSigmaPOrcBool inner (consEnv y xs)))

/-- Exact constructive correspondence `evalSigmaPOrcBool p xs = true ↔ SigmaPOrc p xs`. -/
theorem evalSigmaPOrcBool_iff : ∀ {i k : Nat} (p : SigmaPOrcPred i k) (xs : Fin k → Nat),
    evalSigmaPOrcBool p xs = true ↔ SigmaPOrc p xs
  | 0, _, .base f, xs => by simp only [evalSigmaPOrcBool, SigmaPOrc, decide_eq_true_eq]
  | _ + 1, _, .exNot bd inner, xs => by
      simp only [evalSigmaPOrcBool, SigmaPOrc, List.any_eq_true, List.mem_range, Bool.not_eq_true']
      constructor
      · rintro ⟨y, hy, hf⟩
        exact ⟨y, by omega, fun hsat => by
          have ht := (evalSigmaPOrcBool_iff inner (consEnv y xs)).mpr hsat
          rw [hf] at ht; cases ht⟩
      · rintro ⟨y, hy, hnot⟩
        refine ⟨y, by omega, ?_⟩
        cases hb : evalSigmaPOrcBool inner (consEnv y xs) with
        | false => rfl
        | true => exact False.elim (hnot ((evalSigmaPOrcBool_iff inner (consEnv y xs)).mp hb))

/-- Parametric level-`lvl` polynomial-time oracle function algebra `OraclePV1Func_i lvl k`
(`FP^{Σᵖ_{lvl}}`): Cobham `PV₁` augmented at every successor level `lvl + 1` with a one-query
existential bounded-quantifier oracle gate `sigmaOracle` over any level-`lvl` predicate.
At `lvl = 0`, no oracle constructor is inhabited, so `OraclePV1Func_i 0` is strictly pure `PV₁`. -/
inductive OraclePV1Func_i : Nat → Nat → Type
  | zero {lvl : Nat} (k : Nat) : OraclePV1Func_i lvl k
  | proj {lvl k : Nat} (i : Fin k) : OraclePV1Func_i lvl k
  | s0 {lvl : Nat} : OraclePV1Func_i lvl 1
  | s1 {lvl : Nat} : OraclePV1Func_i lvl 1
  | half {lvl : Nat} : OraclePV1Func_i lvl 1
  | smash {lvl : Nat} : OraclePV1Func_i lvl 2
  | cond {lvl : Nat} : OraclePV1Func_i lvl 3
  | eqB {lvl : Nat} : OraclePV1Func_i lvl 2
  | leB {lvl : Nat} : OraclePV1Func_i lvl 2
  | comp {lvl m k : Nat} (g : OraclePV1Func_i lvl m) (hs : Fin m → OraclePV1Func_i lvl k) :
      OraclePV1Func_i lvl k
  | lrn {lvl k : Nat} (base : OraclePV1Func_i lvl k)
      (step0 step1 : OraclePV1Func_i lvl (k + 2)) (bound : OraclePV1Func_i lvl (k + 1)) :
      OraclePV1Func_i lvl (k + 1)
  | sigmaOracle {lvl k : Nat} (bound : OraclePV1Func_i (lvl + 1) k)
      (pred : OraclePV1Func_i lvl (k + 1)) : OraclePV1Func_i (lvl + 1) k

/-- Unary `FP^{Σᵖ_{lvl}}` function alias (`OraclePV1Func_i lvl 1`). -/
abbrev FPSigmaPFunc (lvl : Nat) := OraclePV1Func_i lvl 1

/-- Standard-model evaluation of `OraclePV1Func_i lvl k` over `Fin k → Nat`. -/
def evalOPV1_i : ∀ {lvl k : Nat}, OraclePV1Func_i lvl k → (Fin k → Nat) → Nat
  | _, _, .zero _, _ => 0
  | _, _, .proj i, xs => xs i
  | _, _, .s0, xs => 2 * xs 0
  | _, _, .s1, xs => 2 * xs 0 + 1
  | _, _, .half, xs => xs 0 / 2
  | _, _, .smash, xs => smash (xs 0) (xs 1)
  | _, _, .cond, xs => if xs 0 = 0 then xs 2 else xs 1
  | _, _, .eqB, xs => if xs 0 = xs 1 then 1 else 0
  | _, _, .leB, xs => if xs 0 ≤ xs 1 then 1 else 0
  | _, _, .comp g hs, xs => evalOPV1_i g (fun j => evalOPV1_i (hs j) xs)
  | _, _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      evalLRN
        (evalOPV1_i base rest)
        (fun cur prev => evalOPV1_i step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalOPV1_i step1 (consEnv cur (consEnv prev rest)))
        (fun cur => evalOPV1_i bound (consEnv cur rest))
        (xs 0)
  | _, _, .sigmaOracle bound pred, xs =>
      if (List.range (evalOPV1_i bound xs + 1)).any
          (fun w => decide (evalOPV1_i pred (consEnv w xs) ≠ 0))
      then 1 else 0

/-- Exact specification of the level-`(lvl + 1)` oracle gate `sigmaOracle`. -/
theorem evalOPV1_i_sigmaOracle_iff {lvl k : Nat} (bound : OraclePV1Func_i (lvl + 1) k)
    (pred : OraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat) :
    evalOPV1_i (.sigmaOracle bound pred) xs ≠ 0 ↔
      ∃ w : Nat, w ≤ evalOPV1_i bound xs ∧ evalOPV1_i pred (consEnv w xs) ≠ 0 := by
  simp only [evalOPV1_i]
  split
  · rename_i h
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    rcases h with ⟨w, hw, hne⟩
    exact ⟨fun _ => ⟨w, by omega, hne⟩, fun _ => Nat.one_ne_zero⟩
  · rename_i h
    constructor
    · intro h0; exact False.elim (h0 rfl)
    · rintro ⟨w, hw, hne⟩
      exact False.elim (h (List.any_eq_true.mpr
        ⟨w, List.mem_range.mpr (by omega), decide_eq_true hne⟩))

/-- `sigmaOracle` returns strictly `0` or `1`. -/
theorem evalOPV1_i_sigmaOracle_le_one {lvl k : Nat} (bound : OraclePV1Func_i (lvl + 1) k)
    (pred : OraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat) :
    evalOPV1_i (.sigmaOracle bound pred) xs ≤ 1 := by
  simp only [evalOPV1_i]; split <;> omega

/-- Embed any pure Cobham `PV₁` function `PV1Func false k` into `OraclePV1Func_i lvl k`. -/
def OraclePV1Func_i.ofPV1 (lvl : Nat) : ∀ {k : Nat}, PV1Func false k → OraclePV1Func_i lvl k
  | _, .zero k => .zero k
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .half => .half
  | _, .smash => .smash
  | _, .cond => .cond
  | _, .eqB => .eqB
  | _, .leB => .leB
  | _, .comp g hs => .comp (.ofPV1 lvl g) (fun j => .ofPV1 lvl (hs j))
  | _, .lrn b h0 h1 bd =>
      .lrn (.ofPV1 lvl b) (.ofPV1 lvl h0) (.ofPV1 lvl h1) (.ofPV1 lvl bd)
  | _, .oracleF hb => by cases hb
  | _, .oracleG hb => by cases hb

/-- Embedding a pure `PV₁` function preserves standard-model evaluation at every level `lvl`. -/
@[simp] theorem evalOPV1_i_ofPV1 (lvl : Nat) : ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
    evalOPV1_i (.ofPV1 lvl f) xs = evalPV1Pure f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [OraclePV1Func_i.ofPV1, evalOPV1_i, evalPV1Pure, evalPV1]
      rw [show (fun j => evalOPV1_i (.ofPV1 lvl (hs j)) xs) =
        (fun j => evalPV1 defaultOracleFamily (hs j) xs) from
        funext fun j => evalOPV1_i_ofPV1 lvl (hs j) xs]
      exact evalOPV1_i_ofPV1 lvl g _
  | _, .lrn b h0 h1 bd, xs => by
      simp only [OraclePV1Func_i.ofPV1, evalOPV1_i, evalPV1Pure, evalPV1]
      congr 1
      · exact evalOPV1_i_ofPV1 lvl b _
      · funext c p; exact evalOPV1_i_ofPV1 lvl h0 _
      · funext c p; exact evalOPV1_i_ofPV1 lvl h1 _
      · funext c; exact evalOPV1_i_ofPV1 lvl bd _
  | _, .oracleF hb, _ | _, .oracleG hb, _ => by cases hb

/-- Structural extraction helper `OraclePV1Func_i lvl k → lvl = 0 → PV1Func false k`. -/
def OraclePV1Func_i.toPV1OfZero : ∀ {lvl k : Nat}, OraclePV1Func_i lvl k → lvl = 0 → PV1Func false k
  | _, _, .zero k, _ => .zero k
  | _, _, .proj i, _ => .proj i
  | _, _, .s0, _ => .s0
  | _, _, .s1, _ => .s1
  | _, _, .half, _ => .half
  | _, _, .smash, _ => .smash
  | _, _, .cond, _ => .cond
  | _, _, .eqB, _ => .eqB
  | _, _, .leB, _ => .leB
  | _, _, .comp g hs, hl => .comp (g.toPV1OfZero hl) (fun j => (hs j).toPV1OfZero hl)
  | _, _, .lrn b h0 h1 bd, hl =>
      .lrn (b.toPV1OfZero hl) (h0.toPV1OfZero hl) (h1.toPV1OfZero hl) (bd.toPV1OfZero hl)
  | _, _, .sigmaOracle _ _, hl => by cases hl

/-- Exact level-`0` extraction `OraclePV1Func_i 0 k → PV1Func false k`. -/
def OraclePV1Func_i.toPV1Zero {k : Nat} (f : OraclePV1Func_i 0 k) : PV1Func false k :=
  f.toPV1OfZero rfl

private theorem evalPV1Pure_toPV1OfZero : ∀ {lvl k : Nat} (f : OraclePV1Func_i lvl k)
    (hl : lvl = 0) (xs : Fin k → Nat),
    evalPV1Pure (f.toPV1OfZero hl) xs = evalOPV1_i f xs
  | _, _, .zero _, _, _ | _, _, .proj _, _, _ | _, _, .s0, _, _ | _, _, .s1, _, _
  | _, _, .half, _, _ | _, _, .smash, _, _ | _, _, .cond, _, _ | _, _, .eqB, _, _
  | _, _, .leB, _, _ => rfl
  | _, _, .comp g hs, hl, xs => by
      simp only [OraclePV1Func_i.toPV1OfZero, evalOPV1_i, evalPV1Pure, evalPV1]
      rw [show (fun j => evalPV1 defaultOracleFamily ((hs j).toPV1OfZero hl) xs) =
        (fun j => evalOPV1_i (hs j) xs) from funext fun j => evalPV1Pure_toPV1OfZero (hs j) hl xs]
      exact evalPV1Pure_toPV1OfZero g hl _
  | _, _, .lrn b h0 h1 bd, hl, xs => by
      simp only [OraclePV1Func_i.toPV1OfZero, evalOPV1_i, evalPV1Pure, evalPV1]
      congr 1
      · exact evalPV1Pure_toPV1OfZero b hl _
      · funext c p; exact evalPV1Pure_toPV1OfZero h0 hl _
      · funext c p; exact evalPV1Pure_toPV1OfZero h1 hl _
      · funext c; exact evalPV1Pure_toPV1OfZero bd hl _
  | _, _, .sigmaOracle _ _, hl, _ => by cases hl

/-- Level-`0` extraction `toPV1Zero` preserves standard-model evaluation identically. -/
@[simp] theorem evalPV1Pure_toPV1Zero {k : Nat} (f : OraclePV1Func_i 0 k) (xs : Fin k → Nat) :
    evalPV1Pure f.toPV1Zero xs = evalOPV1_i f xs :=
  evalPV1Pure_toPV1OfZero f rfl xs

/-- Physical clocked `BinaryMachine` compilation of every unary level-`0` oracle function
`FPSigmaPFunc 0` (`OraclePV1Func_i 0 1`) into `BMPolyTimeFn` (`FP`). -/
theorem oracleZero_to_bmPolyTimeFn (f : FPSigmaPFunc 0) :
    BMPolyTimeFn (fun w =>
      WindowCollapseAndMetaComplexity.natToBits (evalOPV1_i f (fun _ => bitsToNat w))) := by
  have heq :
      (fun w => WindowCollapseAndMetaComplexity.natToBits
        (evalPV1Pure f.toPV1Zero (fun _ => bitsToNat w))) =
      (fun w => WindowCollapseAndMetaComplexity.natToBits
        (evalOPV1_i f (fun _ => bitsToNat w))) :=
    funext fun w => congrArg WindowCollapseAndMetaComplexity.natToBits (evalPV1Pure_toPV1Zero f _)
  rw [← heq]
  exact pv1_unary_to_bmPolyTimeFn f.toPV1Zero

/-- One-step hierarchy lifting `OraclePV1Func_i lvl k → OraclePV1Func_i (lvl + 1) k`. -/
def OraclePV1Func_i.lift : ∀ {lvl k : Nat}, OraclePV1Func_i lvl k → OraclePV1Func_i (lvl + 1) k
  | _, _, .zero k => .zero k
  | _, _, .proj i => .proj i
  | _, _, .s0 => .s0
  | _, _, .s1 => .s1
  | _, _, .half => .half
  | _, _, .smash => .smash
  | _, _, .cond => .cond
  | _, _, .eqB => .eqB
  | _, _, .leB => .leB
  | _, _, .comp g hs => .comp g.lift (fun j => (hs j).lift)
  | _, _, .lrn b h0 h1 bd => .lrn b.lift h0.lift h1.lift bd.lift
  | _, _, .sigmaOracle bd p => .sigmaOracle bd.lift p.lift

/-- Hierarchy lifting preserves standard-model evaluation at all levels. -/
@[simp] theorem evalOPV1_i_lift : ∀ {lvl k : Nat} (f : OraclePV1Func_i lvl k) (xs : Fin k → Nat),
    evalOPV1_i f.lift xs = evalOPV1_i f xs
  | _, _, .zero _, _ | _, _, .proj _, _ | _, _, .s0, _ | _, _, .s1, _ | _, _, .half, _
  | _, _, .smash, _ | _, _, .cond, _ | _, _, .eqB, _ | _, _, .leB, _ => rfl
  | _, _, .comp g hs, xs => by
      simp only [OraclePV1Func_i.lift, evalOPV1_i]
      rw [show (fun j => evalOPV1_i (hs j).lift xs) = (fun j => evalOPV1_i (hs j) xs) from
        funext fun j => evalOPV1_i_lift (hs j) xs]
      exact evalOPV1_i_lift g _
  | _, _, .lrn b h0 h1 bd, xs => by
      simp only [OraclePV1Func_i.lift, evalOPV1_i]
      congr 1
      · exact evalOPV1_i_lift b _
      · funext c p; exact evalOPV1_i_lift h0 _
      · funext c p; exact evalOPV1_i_lift h1 _
      · funext c; exact evalOPV1_i_lift bd _
  | _, _, .sigmaOracle bd p, xs => by
      simp only [OraclePV1Func_i.lift, evalOPV1_i, evalOPV1_i_lift]

/-- Constant `1` function in `OraclePV1Func_i lvl k`. -/
def oneOPV1_i {lvl : Nat} (k : Nat) : OraclePV1Func_i lvl k :=
  .comp .s1 (fun _ => .zero k)

/-- Conditional `if c = 0 then e else t` in `OraclePV1Func_i lvl k`. -/
def iteOPV1_i {lvl k : Nat} (c t e : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  .comp .cond (vec3 c t e)

/-- Boolean negation `if a = 0 then 1 else 0` in `OraclePV1Func_i lvl k`. -/
def notBoolOPV1_i {lvl k : Nat} (a : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  iteOPV1_i a (.zero k) (oneOPV1_i k)

/-- Boolean conjunction in `OraclePV1Func_i lvl k`. -/
def andBoolOPV1_i {lvl k : Nat} (a b : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  iteOPV1_i a (iteOPV1_i b (oneOPV1_i k) (.zero k)) (.zero k)

/-- Boolean disjunction in `OraclePV1Func_i lvl k`. -/
def orBoolOPV1_i {lvl k : Nat} (a b : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  iteOPV1_i a (oneOPV1_i k) (iteOPV1_i b (oneOPV1_i k) (.zero k))

/-- Self-delimiting pairing in `OraclePV1Func_i lvl k`. -/
def pairOPV1_i {lvl k : Nat} (a b : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl pairPV1Func) (vec2 a b)

/-- First projection in `OraclePV1Func_i lvl k`. -/
def fstOPV1_i {lvl k : Nat} (p : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl fstPV1Func) (fun _ => p)

/-- Second projection in `OraclePV1Func_i lvl k`. -/
def sndOPV1_i {lvl k : Nat} (p : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl sndPV1Func) (fun _ => p)

/-- Evaluation of `oneOPV1_i`. -/
@[simp] theorem evalOPV1_i_one {lvl k : Nat} (xs : Fin k → Nat) :
    evalOPV1_i (oneOPV1_i (lvl := lvl) k) xs = 1 := rfl

/-- Evaluation of `iteOPV1_i`. -/
@[simp] theorem evalOPV1_i_ite {lvl k : Nat} (c t e : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (iteOPV1_i c t e) xs =
      if evalOPV1_i c xs = 0 then evalOPV1_i e xs else evalOPV1_i t xs := rfl

/-- Evaluation of `notBoolOPV1_i`. -/
@[simp] theorem evalOPV1_i_notBool {lvl k : Nat} (a : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (notBoolOPV1_i a) xs = if evalOPV1_i a xs = 0 then 1 else 0 := rfl

/-- Evaluation of `andBoolOPV1_i`. -/
@[simp] theorem evalOPV1_i_andBool {lvl k : Nat} (a b : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (andBoolOPV1_i a b) xs =
      if evalOPV1_i a xs ≠ 0 ∧ evalOPV1_i b xs ≠ 0 then 1 else 0 := by
  simp only [andBoolOPV1_i, evalOPV1_i_ite, evalOPV1_i_one, evalOPV1_i]
  by_cases ha : evalOPV1_i a xs = 0 <;> by_cases hb : evalOPV1_i b xs = 0 <;> simp [ha, hb]

/-- Evaluation of `orBoolOPV1_i`. -/
@[simp] theorem evalOPV1_i_orBool {lvl k : Nat} (a b : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (orBoolOPV1_i a b) xs =
      if evalOPV1_i a xs ≠ 0 ∨ evalOPV1_i b xs ≠ 0 then 1 else 0 := by
  simp only [orBoolOPV1_i, evalOPV1_i_ite, evalOPV1_i_one, evalOPV1_i]
  by_cases ha : evalOPV1_i a xs = 0 <;> by_cases hb : evalOPV1_i b xs = 0 <;> simp [ha, hb]

/-- Evaluation of `pairOPV1_i`. -/
@[simp] theorem evalOPV1_i_pair {lvl k : Nat} (a b : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (pairOPV1_i a b) xs = pairNat (evalOPV1_i a xs) (evalOPV1_i b xs) := by
  simp only [pairOPV1_i, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_pairPV1Func, vec2_zero, vec2_one]

/-- Evaluation of `fstOPV1_i`. -/
@[simp] theorem evalOPV1_i_fst {lvl k : Nat} (p : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (fstOPV1_i p) xs = fstNat (evalOPV1_i p xs) := by
  simp only [fstOPV1_i, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_fstPV1Func]

/-- Evaluation of `sndOPV1_i`. -/
@[simp] theorem evalOPV1_i_snd {lvl k : Nat} (p : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (sndOPV1_i p) xs = sndNat (evalOPV1_i p xs) := by
  simp only [sndOPV1_i, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_sndPV1Func]

/-- Every canonical level-`i` polynomial-hierarchy predicate `SigmaPOrcPred i k` compiles
constructively into an `OraclePV1Func_i i k` characteristic function. -/
def sigmaPOrcToOPV1 : ∀ {i k : Nat}, SigmaPOrcPred i k → OraclePV1Func_i i k
  | 0, _, .base f => .ofPV1 0 f
  | i + 1, _, .exNot bd inner =>
      .sigmaOracle (.ofPV1 (i + 1) bd) (notBoolOPV1_i (sigmaPOrcToOPV1 inner))

/-- Exact correctness of `sigmaPOrcToOPV1`: `evalOPV1_i (sigmaPOrcToOPV1 p) xs ≠ 0 ↔ SigmaPOrc p xs`. -/
theorem evalOPV1_i_sigmaPOrcToOPV1_iff : ∀ {i k : Nat} (p : SigmaPOrcPred i k) (xs : Fin k → Nat),
    evalOPV1_i (sigmaPOrcToOPV1 p) xs ≠ 0 ↔ SigmaPOrc p xs
  | 0, _, .base f, xs => by simp only [sigmaPOrcToOPV1, evalOPV1_i_ofPV1, SigmaPOrc]
  | _ + 1, _, .exNot bd inner, xs => by
      simp only [sigmaPOrcToOPV1, evalOPV1_i_sigmaOracle_iff, evalOPV1_i_ofPV1,
        evalOPV1_i_notBool, SigmaPOrc]
      constructor
      · rintro ⟨w, hw, hne⟩
        refine ⟨w, hw, fun hsat => ?_⟩
        have hnz := (evalOPV1_i_sigmaPOrcToOPV1_iff inner (consEnv w xs)).mpr hsat
        simp [hnz] at hne
      · rintro ⟨w, hw, hnot⟩
        refine ⟨w, hw, ?_⟩
        have hz : evalOPV1_i (sigmaPOrcToOPV1 inner) (consEnv w xs) = 0 := by
          cases hv : evalOPV1_i (sigmaPOrcToOPV1 inner) (consEnv w xs) with
          | zero => rfl
          | succ _ =>
              exact False.elim (hnot ((evalOPV1_i_sigmaPOrcToOPV1_iff inner (consEnv w xs)).mp
                (by omega)))
        simp [hz]

/-- Query-count recursion matching `evalLRN` along binary halving. -/
def evalLRNQueries (fBase qBase : Nat) (f0 f1 q0 q1 : Nat → Nat → Nat)
    (fBd qBd : Nat → Nat) : Nat → Nat
  | 0 => qBase
  | m + 1 =>
      let prev := evalLRN fBase f0 f1 fBd ((m + 1) / 2)
      let qStep := if (m + 1) % 2 = 0 then q0 (m + 1) prev else q1 (m + 1) prev
      evalLRNQueries fBase qBase f0 f1 q0 q1 fBd qBd ((m + 1) / 2) + qStep + qBd (m + 1)

/-- Top-level `sigmaOracle` query counter `oracleQueriesOPV1_i f xs` for `OraclePV1Func_i lvl k`. -/
def oracleQueriesOPV1_i : ∀ {lvl k : Nat}, OraclePV1Func_i lvl k → (Fin k → Nat) → Nat
  | _, _, .zero _, _ | _, _, .proj _, _ | _, _, .s0, _ | _, _, .s1, _ | _, _, .half, _
  | _, _, .smash, _ | _, _, .cond, _ | _, _, .eqB, _ | _, _, .leB, _ => 0
  | _, _, .comp g hs, xs =>
      (Finset.univ.sum fun j => oracleQueriesOPV1_i (hs j) xs) +
        oracleQueriesOPV1_i g (fun j => evalOPV1_i (hs j) xs)
  | _, _, .lrn base h0 h1 bound, xs =>
      let rest := tailEnv xs
      evalLRNQueries
        (evalOPV1_i base rest) (oracleQueriesOPV1_i base rest)
        (fun c p => evalOPV1_i h0 (consEnv c (consEnv p rest)))
        (fun c p => evalOPV1_i h1 (consEnv c (consEnv p rest)))
        (fun c p => oracleQueriesOPV1_i h0 (consEnv c (consEnv p rest)))
        (fun c p => oracleQueriesOPV1_i h1 (consEnv c (consEnv p rest)))
        (fun c => evalOPV1_i bound (consEnv c rest))
        (fun c => oracleQueriesOPV1_i bound (consEnv c rest)) (xs 0)
  | _, _, .sigmaOracle bound _, xs => oracleQueriesOPV1_i bound xs + 1

/-- Pure `PV₁` functions embedded via `ofPV1` make `0` oracle queries at every level. -/
@[simp] theorem oracleQueriesOPV1_i_ofPV1 (lvl : Nat) :
    ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
      oracleQueriesOPV1_i (.ofPV1 lvl f) xs = 0
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [OraclePV1Func_i.ofPV1, oracleQueriesOPV1_i,
        oracleQueriesOPV1_i_ofPV1 lvl g, oracleQueriesOPV1_i_ofPV1 lvl (hs _),
        Finset.sum_const_zero, Nat.add_zero]
  | _, .lrn b h0 h1 bd, xs => by
      simp only [OraclePV1Func_i.ofPV1, oracleQueriesOPV1_i]
      have hzero : ∀ (fb : Nat) (f0 f1 : Nat → Nat → Nat) (fbd : Nat → Nat) (c : Nat),
          evalLRNQueries fb 0 f0 f1 (fun _ _ => 0) (fun _ _ => 0) fbd (fun _ => 0) c = 0 := by
        intro fb f0 f1 fbd c
        induction c using Nat.strongRecOn with
        | ind c ih =>
            cases c with
            | zero => rw [evalLRNQueries]
            | succ m => simp only [evalLRNQueries, ih ((m + 1) / 2) (by omega), ite_self]
      simpa only [oracleQueriesOPV1_i_ofPV1 lvl b, oracleQueriesOPV1_i_ofPV1 lvl h0,
        oracleQueriesOPV1_i_ofPV1 lvl h1, oracleQueriesOPV1_i_ofPV1 lvl bd] using
        hzero _ _ _ _ (xs 0)
  | _, .oracleF hb, _ | _, .oracleG hb, _ => by cases hb

/-- Level-`(lvl + 1)` binary-search maximization `binSearchMaxVar_i pred` over `(B, xs)`:
computes the largest `w ≤ B` with `evalOPV1_i pred (consEnv w xs) ≠ 0` using at most
`bitLen B` calls to `sigmaOracle` (`O(|B|)` oracle queries). -/
def binSearchMaxVar_i {lvl k : Nat} (pred : OraclePV1Func_i lvl (k + 1)) :
    OraclePV1Func_i (lvl + 1) (k + 1) :=
  let s4 : OraclePV1Func_i lvl (k + 4) :=
    .comp (.ofPV1 lvl halvePowFunc) (vec2 (.proj 3) (.proj 1))
  let cand4 : OraclePV1Func_i lvl (k + 4) := .comp (.ofPV1 lvl addFunc) (vec2 (.proj 2) s4)
  let inRange : OraclePV1Func_i lvl (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
  let pred4 : OraclePV1Func_i lvl (k + 4) :=
    .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
  let qOracle : OraclePV1Func_i (lvl + 1) (k + 3) :=
    .sigmaOracle (.proj 2) (andBoolOPV1_i inRange pred4)
  let s3 : OraclePV1Func_i (lvl + 1) (k + 3) :=
    .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 2) (.proj 0))
  let cand3 : OraclePV1Func_i (lvl + 1) (k + 3) :=
    .comp (.ofPV1 (lvl + 1) addFunc) (vec2 (.proj 1) s3)
  let step : OraclePV1Func_i (lvl + 1) (k + 3) := iteOPV1_i qOracle cand3 (.proj 1)
  let loop : OraclePV1Func_i (lvl + 1) (k + 2) := .lrn (.zero (k + 1)) step step (.proj 1)
  let topPow : OraclePV1Func_i (lvl + 1) (k + 1) :=
    .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 0) (oneOPV1_i (k + 1)))
  iteOPV1_i (.proj 0) (.comp loop (Fin.cases topPow (fun i => .proj i))) (.zero (k + 1))

/-- Level-`(lvl + 1)` binary-search maximization `binSearchMax_i bd pred` (`O(|bd|)` queries). -/
def binSearchMax_i {lvl k : Nat} (bd : OraclePV1Func_i (lvl + 1) k)
    (pred : OraclePV1Func_i lvl (k + 1)) : OraclePV1Func_i (lvl + 1) k :=
  .comp (binSearchMaxVar_i pred) (Fin.cases bd (fun i => .proj i))

/-- Level-`(lvl + 1)` `O(log |t|)`-query binary search `binSearchLog_i t pred` over sharp indices
`0..|t|` (representing `FP^{Σᵖ_{lvl+1}}[wit, O(log)]`). -/
def binSearchLog_i {lvl k : Nat} (t : OraclePV1Func_i (lvl + 1) k)
    (pred : OraclePV1Func_i lvl (k + 1)) : OraclePV1Func_i (lvl + 1) k :=
  binSearchMax_i (.comp (.ofPV1 (lvl + 1) bitLenFunc) (fun _ => t)) pred

/-- Parametric level-`lvl` Polynomial Local Search instance `OraclePLSInstance lvl ctx`
(`PLS^{Σᵖ_{lvl}}`): all cost, feasibility, neighborhood, and projection maps lie in
`OraclePV1Func_i lvl` (`FP^{Σᵖ_{lvl}}`), with solutions capped by `solBound` and costs by
`costBound`. -/
structure OraclePLSInstance (lvl ctx : Nat) where
  solBound : OraclePV1Func_i lvl ctx
  costBound : OraclePV1Func_i lvl ctx
  init : OraclePV1Func_i lvl ctx
  cost : OraclePV1Func_i lvl (ctx + 1)
  next : OraclePV1Func_i lvl (ctx + 1)
  proj : OraclePV1Func_i lvl (ctx + 1)

/-- Capped cost `min(cost(s, x), costBound(x))` of an `OraclePLSInstance`. -/
def OraclePLSInstance.evalCost {lvl ctx : Nat} (P : OraclePLSInstance lvl ctx)
    (ρ : Fin ctx → Nat) (s : Nat) : Nat :=
  min (evalOPV1_i P.cost (consEnv s ρ)) (evalOPV1_i P.costBound ρ)

/-- Capped neighbor `min(next(s, x), solBound(x))` of an `OraclePLSInstance`. -/
def OraclePLSInstance.evalNext {lvl ctx : Nat} (P : OraclePLSInstance lvl ctx)
    (ρ : Fin ctx → Nat) (s : Nat) : Nat :=
  min (evalOPV1_i P.next (consEnv s ρ)) (evalOPV1_i P.solBound ρ)

/-- Local optimality predicate for `OraclePLSInstance`: `s ≤ solBound(x)` and `next(s, x)` has no
strictly smaller cost. -/
def OraclePLSInstance.IsLocalOpt {lvl ctx : Nat} (P : OraclePLSInstance lvl ctx)
    (ρ : Fin ctx → Nat) (s : Nat) : Prop :=
  s ≤ evalOPV1_i P.solBound ρ ∧ P.evalCost ρ s ≤ P.evalCost ρ (P.evalNext ρ s)

/-- Constructive totality of every `OraclePLSInstance lvl ctx` (`PLS^{Σᵖ_{lvl}}`) by strong
descent on capped cost from `min(init(x), solBound(x))`. -/
theorem oraclePLS_has_local_opt {lvl ctx : Nat} (P : OraclePLSInstance lvl ctx)
    (ρ : Fin ctx → Nat) : ∃ s : Nat, P.IsLocalOpt ρ s := by
  have hgen : ∀ c : Nat, ∀ s : Nat, s ≤ evalOPV1_i P.solBound ρ → P.evalCost ρ s ≤ c →
      ∃ s' : Nat, P.IsLocalOpt ρ s' := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        intro s hs hle
        by_cases hopt : P.evalCost ρ s ≤ P.evalCost ρ (P.evalNext ρ s)
        · exact ⟨s, hs, hopt⟩
        · exact ih (P.evalCost ρ (P.evalNext ρ s)) (by omega) (P.evalNext ρ s)
            (Nat.min_le_right _ _) (Nat.le_refl _)
  exact hgen (evalOPV1_i P.costBound ρ) (min (evalOPV1_i P.init ρ) (evalOPV1_i P.solBound ρ))
    (Nat.min_le_right _ _) (Nat.min_le_right _ _)

/-- Syntactic level-`i` `PLS^{Σᵖ_{i-1}}` instance (`SyntacticPLSInstance i ctx`) whose feasibility
predicate `feasible` lies in `IsLowerKb i` (`Σᵢ₋₁ᵇ ∪ Πᵢ₋₁ᵇ`), with `Sⁱ₂`-provable initial
feasibility and bounds, whose totality is provable in `Tⁱ₂` via linear `Σᵢᵇ-IND`. -/
structure SyntacticPLSInstance (i ctx : Nat) where
  solBound : PV1Term false ctx
  costBound : PV1Term false ctx
  initTerm : PV1Term false ctx
  costTerm : PV1Term false (ctx + 1)
  nextTerm : PV1Term false (ctx + 1)
  feasible : BussForm (ctx + 1)
  hFeas : IsLowerKb i feasible = true
  hInitBound : Ti2Proof i [] [.le initTerm solBound]
  hInitCost : Ti2Proof i [] [.le (costTerm.subst (substOne initTerm)) costBound]
  hInitFeas : Ti2Proof i [] [feasible.subst (substOne initTerm)]

/-- Syntactic local-optimality formula `localOpt(s)` for a `SyntacticPLSInstance i ctx`:
`feasible(s) ∧ (feasible(next(s)) → (next(s) ≤ B → cost(s) ≤ cost(next(s))))`. -/
def SyntacticPLSInstance.localOpt {i ctx : Nat} (inst : SyntacticPLSInstance i ctx) :
    BussForm (ctx + 1) :=
  .conj inst.feasible
    (.impl (inst.feasible.subst (substZeroInPlace inst.nextTerm))
      (.impl (.le inst.nextTerm (inst.solBound.rename Fin.succ))
        (.le inst.costTerm (inst.costTerm.subst (substZeroInPlace inst.nextTerm)))))

/-- `inst.localOpt` belongs to `Σᵢᵇ` (`IsSigmaKb i = true`) for every `i : Nat`. -/
theorem SyntacticPLSInstance.isSigmaKb_localOpt {i ctx : Nat} (inst : SyntacticPLSInstance i ctx) :
    IsSigmaKb i inst.localOpt = true := by
  dsimp only [SyntacticPLSInstance.localOpt]
  rw [isSigmaKb_conj_eq, isSigmaKb_impl_eq, isSigmaKb_impl_eq, isLowerKb_subst,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨isSigmaKb_of_isLowerKb inst.hFeas, inst.hFeas, isLowerKb_of_isSigma0b i rfl,
    isSigmaKb_of_isSigma0b i rfl⟩

/-- Semantic local-optimality predicate for a `SyntacticPLSInstance i ctx`. -/
def SyntacticPLSInstance.IsLocalOptimum {i ctx : Nat} (inst : SyntacticPLSInstance i ctx)
    (ρ : Fin ctx → Nat) (s : Nat) : Prop :=
  s ≤ evalTermPure ρ inst.solBound ∧ Sat (consEnv s ρ) inst.localOpt

end PNP.BoundedArithHierarchyCore
