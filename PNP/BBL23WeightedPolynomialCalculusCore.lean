/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AlgebraicProofCore
import PNP.MaxSATResolutionCore
import PNP.MaxResWeakeningAndCompleteness

/-!
# Weighted Polynomial Calculus (`wPC_{F_q, N}` & `wPC_{F_q, Z}`) for MaxSAT: Core Rules & Soundness

This module formalizes the foundational Weighted Polynomial Calculus proof systems `wPC_{F_q, Z}`
(signed integer weights `w ∈ ℤ`) and `wPC_{F_q, N}` (non-negative weights `w ∈ ℕ`) over arbitrary
finite fields `F_q`, following Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy,
*"Polynomial Calculus for MaxSAT"*, *SAT 2023* (LIPIcs Vol. 271, Art. 5, pp. 5:1–5:17,
`https://doi.org/10.4230/LIPIcs.SAT.2023.5`) and *Artificial Intelligence* Vol. 334
(2024, Art. 104208, `https://doi.org/10.1016/j.artint.2024.104208`):

1. **Weighted Polynomials (`WPoly`), Hard Constraints (`HCompat`), & `WithTop Nat` MaxSAT Cost
   (`costH`, `[BBL23-E2]`):**
   - Models weighted polynomials `[f, w]` over any commutative ring / finite field `Fq` and variable
     type `σ`, `H`-compatible assignments `HCompat H α`, semantic `H`-equivalence `HEquiv H f g`,
     signed assignment cost `costAssignInt`, and natural assignment cost `costAssignNat`.
   - Values `costH H F` in `WithTop Nat` via `Finset.inf`, returning `⊤` when `H` has no compatible
     assignments (`1 ∈ H`, `[BBL23-E2]`) and a finite `Nat` attained by an explicit minimizing
     `H`-compatible assignment whenever `∃ α, HCompat H α`.
2. **Inference Rules with `zeroPolyFold` (`[BBL23-E0]`), Context Monotonicity (`addContext`,
   `[BBL23-E4]`), & All-`F_q` Soundness (`Theorem 3.5` & `Theorem 6.1`):**
   - Defines `FoldUnfoldStep` including `zeroPolyFold` and `zeroPolyUnfold` (`[0, w] ≈ ∅` for all
     `w ∈ ℤ`), `WPCZStep`, `WPCZDeriv`, `WPCZProofOf`, `WPCNStep`, `WPCNDeriv`, and `WPCNProofOf`.
   - Proves exact pointwise cost invariance across every step and unconditional MaxSAT lower-bound
     soundness (`wpcZ_sound_costH`, `wpcN_sound_costH`) over every finite field `Fq`.
   - Proves the `[BBL23-E0]` invariance theorem (`literalStructDeriv_preserves_zeroEquivWeight`,
     `bbl23_e0_zeroPolyFold_indispensable`) certifying that literal `≈ & ≡` without `zeroPolyFold`
     cannot step `[0, -2w]` (`w > 0`) to `∅` or to any non-negative-weight terminal multiset, plus
     the `[BBL23-E2]` vacuous `H = {1}` witness (`bbl23_e2_unsat_hard_vacuous_derivation`).
3. **Mutual `split ↔ sum` Redundancy in `wPC_{F_q, Z}` over Every Finite Field `F_q`:**
   - Compiles every `sum` step into `3` `split` steps (`wpcZ_splitOnly_simulates_full`) and every
     `split` step into `5` `sum` steps (`wpcZ_sumOnly_simulates_full`) uniformly over all finite
     fields `Fq`.
4. **`Example 3.4` / `Figure 2` (`K_4` Max-Cut `[1, 2]` Derivation in `wPC_{F_2, N}`):**
   - Constructs an explicit `wPC_{F_2, N}` derivation of `[1, 2]` from the 6 edge polynomials of
     `K_4` and proves `costH ∅ k4MaxCutInstance = 2` (maximum cut = `4` edges).
5. **Twin-Variable CNF Encoding & Polynomial Simulation of `MaxRes` and `MaxResW` in `wPC_{F_q, N}`:**
   - Formalizes `H_bool`, `TwinVar n`, `H_twin`, and `twinEncodeCNF`, proving exact `violCount`
     agreement and step-by-step polynomial simulations of `MaxResDeriv`, `MaxResRefutation`,
     `MaxResWDeriv`, and `MaxResWRefutation` in `wPC_{F_q, N}` over every finite field `Fq`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.BBL23WeightedPolynomialCalculusCore

noncomputable section

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.MaxSATResolutionCore
open PNP.MaxResWeakeningAndCompleteness

/-! ## Section 1: Weighted Polynomials, `H`-Compatibility, & `WithTop Nat` MaxSAT Cost -/

/-- A weighted multivariate polynomial `[f, w]` with `f ∈ Fq[σ]` and integer weight `w ∈ ℤ`. -/
structure WPoly (Fq : Type) [CommRing Fq] (σ : Type) where
  -- Underlying multivariate polynomial over `Fq` and variable index type `σ`.
  poly : MvPolynomial σ Fq
  -- Signed integer weight (restricted to `0 ≤ weight` in `wPC_{F_q, N}`).
  weight : Int

/-- Predicate asserting that every weighted polynomial in `L` has non-negative weight (`w ∈ ℕ`). -/
def AllNonnegWeights {Fq σ : Type} [CommRing Fq] (L : List (WPoly Fq σ)) : Prop :=
  ∀ p ∈ L, 0 ≤ p.weight

/-- Predicate asserting that every weighted polynomial in `L` has strictly positive weight (`w > 0`). -/
def AllPosWeights {Fq σ : Type} [CommRing Fq] (L : List (WPoly Fq σ)) : Prop :=
  ∀ p ∈ L, 0 < p.weight

/-- Strict weight positivity implies non-negative weights. -/
theorem AllPosWeights.toNonneg {Fq σ : Type} [CommRing Fq] {L : List (WPoly Fq σ)}
    (h : AllPosWeights L) : AllNonnegWeights L :=
  fun p hp => le_of_lt (h p hp)

/-- `AllNonnegWeights` holds on the empty multiset. -/
@[simp] theorem allNonnegWeights_nil {Fq σ : Type} [CommRing Fq] :
    AllNonnegWeights ([] : List (WPoly Fq σ)) :=
  fun _ h => nomatch h

/-- `AllNonnegWeights` decomposes across list cons. -/
@[simp] theorem allNonnegWeights_cons {Fq σ : Type} [CommRing Fq]
    (p : WPoly Fq σ) (L : List (WPoly Fq σ)) :
    AllNonnegWeights (p :: L) ↔ 0 ≤ p.weight ∧ AllNonnegWeights L := by
  constructor
  · intro h
    exact ⟨h p List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hL⟩ q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp
    · exact hL q hq'

/-- `AllNonnegWeights` decomposes across list concatenation. -/
theorem allNonnegWeights_append {Fq σ : Type} [CommRing Fq]
    (L₁ L₂ : List (WPoly Fq σ)) :
    AllNonnegWeights (L₁ ++ L₂) ↔ AllNonnegWeights L₁ ∧ AllNonnegWeights L₂ := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left L₂ hp),
      fun p hp => h p (List.mem_append_right L₁ hp)⟩
  · rintro ⟨h₁, h₂⟩ p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact h₁ p hp₁
    · exact h₂ p hp₂

/-- `AllNonnegWeights` is invariant under multiset permutations (`List.Perm`). -/
theorem AllNonnegWeights.perm {Fq σ : Type} [CommRing Fq]
    {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) (h : AllNonnegWeights L₁) :
    AllNonnegWeights L₂ :=
  fun p hm => h p (hp.symm.subset hm)

/-- Definition 2.1: An assignment `α : σ → Fq` is `H`-compatible if every hard constraint `h ∈ H`
evaluates to `0` at `α`. -/
def HCompat {Fq σ : Type} [CommRing Fq] (H : Set (MvPolynomial σ Fq)) (α : σ → Fq) : Prop :=
  ∀ h ∈ H, MvPolynomial.eval α h = 0

/-- Under empty hard constraints `H = ∅`, every assignment `α : σ → Fq` is `H`-compatible. -/
@[simp] theorem hCompat_empty {Fq σ : Type} [CommRing Fq] (α : σ → Fq) :
    HCompat (∅ : Set (MvPolynomial σ Fq)) α :=
  fun _ hh => nomatch hh

/-- Semantic `H`-equivalence `f ≡_H g`: `f` and `g` evaluate identically on every `H`-compatible
assignment `α : σ → Fq`. -/
def HEquiv {Fq σ : Type} [CommRing Fq] (H : Set (MvPolynomial σ Fq))
    (f g : MvPolynomial σ Fq) : Prop :=
  ∀ α : σ → Fq, HCompat H α → MvPolynomial.eval α f = MvPolynomial.eval α g

/-- Reflexivity of `HEquiv`. -/
@[refl] theorem HEquiv.refl {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) (f : MvPolynomial σ Fq) : HEquiv H f f :=
  fun _ _ => rfl

/-- Symmetry of `HEquiv`. -/
theorem HEquiv.symm {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {f g : MvPolynomial σ Fq} (h : HEquiv H f g) : HEquiv H g f :=
  fun α hα => (h α hα).symm

/-- Transitivity of `HEquiv`. -/
theorem HEquiv.trans {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {f g k : MvPolynomial σ Fq} (h₁ : HEquiv H f g) (h₂ : HEquiv H g k) : HEquiv H f k :=
  fun α hα => (h₁ α hα).trans (h₂ α hα)

/-- Addition congruence for `HEquiv`. -/
theorem HEquiv.add {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {f₁ f₂ g₁ g₂ : MvPolynomial σ Fq} (hf : HEquiv H f₁ f₂) (hg : HEquiv H g₁ g₂) :
    HEquiv H (f₁ + g₁) (f₂ + g₂) := by
  intro α hα
  simp only [map_add, hf α hα, hg α hα]

/-- Multiplication congruence for `HEquiv`. -/
theorem HEquiv.mul {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {f₁ f₂ g₁ g₂ : MvPolynomial σ Fq} (hf : HEquiv H f₁ f₂) (hg : HEquiv H g₁ g₂) :
    HEquiv H (f₁ * g₁) (f₂ * g₂) := by
  intro α hα
  simp only [map_mul, hf α hα, hg α hα]

/-- Negation congruence for `HEquiv`. -/
theorem HEquiv.neg {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {f g : MvPolynomial σ Fq} (h : HEquiv H f g) : HEquiv H (-f) (-g) := by
  intro α hα
  simp only [map_neg, h α hα]

/-- Subtraction congruence for `HEquiv`. -/
theorem HEquiv.sub {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {f₁ f₂ g₁ g₂ : MvPolynomial σ Fq} (hf : HEquiv H f₁ f₂) (hg : HEquiv H g₁ g₂) :
    HEquiv H (f₁ - g₁) (f₂ - g₂) := by
  intro α hα
  simp only [map_sub, hf α hα, hg α hα]

/-- Every finite field has at least `2` elements (`0` and `1` are distinct). -/
theorem two_le_card_field (Fq : Type) [Field Fq] [Fintype Fq] : 2 ≤ Fintype.card Fq :=
  Fintype.one_lt_card

/-- In any finite field `Fq`, `0 ^ (|Fq| - 1) = 0`. -/
theorem zero_pow_card_sub_one (Fq : Type) [Field Fq] [Fintype Fq] :
    (0 : Fq) ^ (Fintype.card Fq - 1) = 0 := by
  have h2 := two_le_card_field Fq
  exact zero_pow (by omega)

/-- Fermat's Little Theorem indicator in any finite field `Fq`: `a ^ (|Fq| - 1)` is `0` when `a = 0`
and `1` when `a ≠ 0`. -/
theorem pow_card_sub_one_indicator {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (a : Fq) : a ^ (Fintype.card Fq - 1) = if a = 0 then 0 else 1 := by
  split_ifs with ha
  · subst ha
    exact zero_pow_card_sub_one Fq
  · exact FiniteField.pow_card_sub_one_eq_one a ha

/-- In any finite field `Fq`, `a * (a ^ (|Fq| - 1) - 1) = 0` for every element `a : Fq`. -/
theorem mul_pow_card_sub_one_sub_one {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (a : Fq) : a * (a ^ (Fintype.card Fq - 1) - 1) = 0 := by
  rw [pow_card_sub_one_indicator]
  split_ifs with ha
  · simp [ha]
  · simp

/-- Polynomial Frobenius-Fermat identity `f ^ |Fq| ≡_H f` over any finite field `Fq` and hard set `H`. -/
theorem hEquiv_pow_card {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (f : MvPolynomial σ Fq) :
    HEquiv H (f ^ Fintype.card Fq) f := by
  intro α _
  rw [map_pow, FiniteField.pow_card]

/-- Polynomial Fermat absorption `f * (f ^ (|Fq| - 1) - 1) ≡_H 0` over any finite field `Fq`. -/
theorem hEquiv_mul_pow_card_sub_one_sub_one {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (f : MvPolynomial σ Fq) :
    HEquiv H (f * (f ^ (Fintype.card Fq - 1) - 1)) 0 := by
  intro α _
  simp only [map_mul, map_sub, map_pow, map_one, map_zero]
  exact mul_pow_card_sub_one_sub_one (MvPolynomial.eval α f)

/-- Signed integer penalty contributed by a single weighted polynomial `[f, w]` at assignment `α`:
`0` if `f(α) = 0`, and `w` if `f(α) ≠ 0`. -/
def itemCostInt {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) (p : WPoly Fq σ) : Int :=
  if MvPolynomial.eval α p.poly = 0 then 0 else p.weight

/-- Total signed integer cost `cost(α, L)` of assignment `α` on a multiset `L` of weighted
polynomials (Equation (1) of Bonacina–Bonet–Levy). -/
def costAssignInt {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) : List (WPoly Fq σ) → Int
  | [] => 0
  | p :: ps => itemCostInt α p + costAssignInt α ps

/-- Natural-number penalty contributed by a single weighted polynomial `[f, w]` at assignment `α`
(using `w.toNat`, matching `itemCostInt` whenever `0 ≤ w`). -/
def itemCostNat {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) (p : WPoly Fq σ) : Nat :=
  if MvPolynomial.eval α p.poly = 0 then 0 else p.weight.toNat

/-- Total `Nat`-valued cost of assignment `α` on a non-negatively weighted multiset `L`. -/
def costAssignNat {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) : List (WPoly Fq σ) → Nat
  | [] => 0
  | p :: ps => itemCostNat α p + costAssignNat α ps

/-- Signed cost on the empty multiset is `0`. -/
@[simp] theorem costAssignInt_nil {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) : costAssignInt α ([] : List (WPoly Fq σ)) = 0 := rfl

/-- Signed cost on `p :: ps`. -/
@[simp] theorem costAssignInt_cons {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) (p : WPoly Fq σ) (ps : List (WPoly Fq σ)) :
    costAssignInt α (p :: ps) = itemCostInt α p + costAssignInt α ps := rfl

/-- Natural cost on the empty multiset is `0`. -/
@[simp] theorem costAssignNat_nil {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) : costAssignNat α ([] : List (WPoly Fq σ)) = 0 := rfl

/-- Natural cost on `p :: ps`. -/
@[simp] theorem costAssignNat_cons {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) (p : WPoly Fq σ) (ps : List (WPoly Fq σ)) :
    costAssignNat α (p :: ps) = itemCostNat α p + costAssignNat α ps := rfl

/-- Signed cost distributes additively across list concatenation. -/
theorem costAssignInt_append {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) (L₁ L₂ : List (WPoly Fq σ)) :
    costAssignInt α (L₁ ++ L₂) = costAssignInt α L₁ + costAssignInt α L₂ := by
  induction L₁ with
  | nil => simp
  | cons p ps ih => simp only [List.cons_append, costAssignInt_cons, ih]; omega

/-- Natural cost distributes additively across list concatenation. -/
theorem costAssignNat_append {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) (L₁ L₂ : List (WPoly Fq σ)) :
    costAssignNat α (L₁ ++ L₂) = costAssignNat α L₁ + costAssignNat α L₂ := by
  induction L₁ with
  | nil => simp
  | cons p ps ih => simp only [List.cons_append, costAssignNat_cons, ih]; omega

/-- Signed cost is invariant under multiset permutations (`List.Perm`). -/
theorem costAssignInt_perm {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    costAssignInt α L₁ = costAssignInt α L₂ := by
  induction hp with
  | nil => rfl
  | cons p _ ih => simp only [costAssignInt_cons, ih]
  | swap p q rs => simp only [costAssignInt_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Natural cost is invariant under multiset permutations (`List.Perm`). -/
theorem costAssignNat_perm {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    costAssignNat α L₁ = costAssignNat α L₂ := by
  induction hp with
  | nil => rfl
  | cons p _ ih => simp only [costAssignNat_cons, ih]
  | swap p q rs => simp only [costAssignNat_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On any non-negatively weighted multiset `L`, `costAssignInt α L` is non-negative. -/
theorem costAssignInt_nonneg {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) {L : List (WPoly Fq σ)} (hL : AllNonnegWeights L) :
    0 ≤ costAssignInt α L := by
  induction L with
  | nil => exact le_refl 0
  | cons p ps ih =>
      rw [allNonnegWeights_cons] at hL
      rw [costAssignInt_cons]
      have hp : 0 ≤ itemCostInt α p := by
        dsimp only [itemCostInt]
        split_ifs
        · exact le_refl 0
        · exact hL.1
      have hps := ih hL.2
      omega

/-- On any non-negatively weighted multiset `L`, `costAssignInt α L = (costAssignNat α L : Int)`. -/
theorem costAssignInt_eq_natCast {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    (α : σ → Fq) {L : List (WPoly Fq σ)} (hL : AllNonnegWeights L) :
    costAssignInt α L = (costAssignNat α L : Int) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
      rw [allNonnegWeights_cons] at hL
      rw [costAssignInt_cons, costAssignNat_cons, Int.natCast_add, ih hL.2]
      dsimp only [itemCostInt, itemCostNat]
      split_ifs
      · rfl
      · rw [Int.toNat_of_nonneg hL.1]

/-- Finite set of all `H`-compatible assignments `α : σ → Fq` (using classical decidability of
`HCompat H α`). -/
def hCompatFinset {Fq σ : Type} [CommRing Fq] [Fintype Fq] [Fintype σ]
    (H : Set (MvPolynomial σ Fq)) : Finset (σ → Fq) := by
  classical
  exact Finset.univ.filter (fun α : σ → Fq => HCompat H α)

/-- Membership in `hCompatFinset H` is equivalent to `HCompat H α`. -/
theorem mem_hCompatFinset_iff {Fq σ : Type} [CommRing Fq] [Fintype Fq] [Fintype σ]
    (H : Set (MvPolynomial σ Fq)) (α : σ → Fq) :
    α ∈ hCompatFinset H ↔ HCompat H α := by
  classical
  change α ∈ Finset.univ.filter (fun β : σ → Fq => HCompat H β) ↔ HCompat H α
  simp

/-- **`[BBL23-E2]` Repaired Partial Weighted MaxSAT Cost (`costH : WithTop Nat`):**
Minimum of `costAssignNat α F` over all `H`-compatible assignments `α : σ → Fq`, valued in
`WithTop Nat` so that unsatisfiable hard constraint sets (`HCompat H = ∅`, e.g., `1 ∈ H`) evaluate
cleanly to `⊤` rather than `Nat.sInf ∅ = 0`. -/
noncomputable def costH {Fq σ : Type} [CommRing Fq] [DecidableEq Fq] [Fintype Fq] [Fintype σ]
    (H : Set (MvPolynomial σ Fq)) (F : List (WPoly Fq σ)) : WithTop Nat :=
  (hCompatFinset H).inf (fun α => (costAssignNat α F : WithTop Nat))

/-- `costH H F` is bounded above by `(costAssignNat α F : WithTop Nat)` for every `H`-compatible `α`. -/
theorem costH_le_costAssignNat {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    [Fintype Fq] [Fintype σ] {H : Set (MvPolynomial σ Fq)} (F : List (WPoly Fq σ))
    {α : σ → Fq} (hα : HCompat H α) :
    costH H F ≤ (costAssignNat α F : WithTop Nat) :=
  Finset.inf_le ((mem_hCompatFinset_iff H α).mpr hα)

/-- `(w : WithTop Nat) ≤ costH H F` iff `w ≤ costAssignNat α F` for every `H`-compatible `α`. -/
theorem coe_le_costH_iff {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    [Fintype Fq] [Fintype σ] (H : Set (MvPolynomial σ Fq)) (F : List (WPoly Fq σ)) (w : Nat) :
    (w : WithTop Nat) ≤ costH H F ↔ ∀ α : σ → Fq, HCompat H α → w ≤ costAssignNat α F := by
  dsimp only [costH]
  rw [Finset.le_inf_iff]
  constructor
  · intro h α hα
    exact WithTop.coe_le_coe.mp (h α ((mem_hCompatFinset_iff H α).mpr hα))
  · intro h α hα
    exact WithTop.coe_le_coe.mpr (h α ((mem_hCompatFinset_iff H α).mp hα))

/-- `costH H F = ⊤` iff `H` admits no compatible assignments (`¬ ∃ α, HCompat H α`). -/
theorem costH_eq_top_iff {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    [Fintype Fq] [Fintype σ] (H : Set (MvPolynomial σ Fq)) (F : List (WPoly Fq σ)) :
    costH H F = ⊤ ↔ ¬ ∃ α : σ → Fq, HCompat H α := by
  dsimp only [costH]
  rw [Finset.inf_eq_top_iff]
  constructor
  · intro h ⟨α, hα⟩
    exact WithTop.coe_ne_top (h α ((mem_hCompatFinset_iff H α).mpr hα))
  · intro h α hα
    exact False.elim (h ⟨α, (mem_hCompatFinset_iff H α).mp hα⟩)

/-- Whenever `∃ α, HCompat H α`, there exists an explicit `H`-compatible assignment `α*` achieving
the minimum cost: `costH H F = (costAssignNat α* F : WithTop Nat)`. -/
theorem exists_min_hCompat {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    [Fintype Fq] [Fintype σ] {H : Set (MvPolynomial σ Fq)} (F : List (WPoly Fq σ))
    (hsat : ∃ α : σ → Fq, HCompat H α) :
    ∃ α_min : σ → Fq, HCompat H α_min ∧
      costH H F = (costAssignNat α_min F : WithTop Nat) ∧
      ∀ α : σ → Fq, HCompat H α → costAssignNat α_min F ≤ costAssignNat α F := by
  rcases hsat with ⟨α₀, hα₀⟩
  have hne : (hCompatFinset H).Nonempty := ⟨α₀, (mem_hCompatFinset_iff H α₀).mpr hα₀⟩
  obtain ⟨α_min, hmem, hmin⟩ :=
    Finset.exists_min_image (hCompatFinset H) (fun α => costAssignNat α F) hne
  have hcompat_min : HCompat H α_min := (mem_hCompatFinset_iff H α_min).mp hmem
  have hall : ∀ α : σ → Fq, HCompat H α → costAssignNat α_min F ≤ costAssignNat α F :=
    fun α hα => hmin α ((mem_hCompatFinset_iff H α).mpr hα)
  have heq : costH H F = (costAssignNat α_min F : WithTop Nat) :=
    le_antisymm (costH_le_costAssignNat F hcompat_min) ((coe_le_costH_iff H F _).mpr hall)
  exact ⟨α_min, hcompat_min, heq, hall⟩

/-! ## Section 2: `wPC_{F_q, Z}` & `wPC_{F_q, N}` Rules, `zeroPolyFold` (`[BBL23-E0]`), & Soundness -/

/-- Structural fold-unfold substitution step (`≈`) on multisets of weighted polynomials,
incorporating the `[BBL23-E0]` `zeroPolyFold` and `zeroPolyUnfold` rules (`[0, w] ≈ ∅` for all
`w ∈ ℤ`) alongside `(fold)`, `(unfold)`, `(0-fold)`, `(0-unfold)`, and multiset permutation. -/
inductive FoldUnfoldStep {Fq σ : Type} [CommRing Fq] :
    List (WPoly Fq σ) → List (WPoly Fq σ) → Type where
  | fold (f : MvPolynomial σ Fq) (u w : Int) (rest : List (WPoly Fq σ)) :
      FoldUnfoldStep (⟨f, u⟩ :: ⟨f, w⟩ :: rest) (⟨f, u + w⟩ :: rest)
  | unfold (f : MvPolynomial σ Fq) (u w : Int) (rest : List (WPoly Fq σ)) :
      FoldUnfoldStep (⟨f, u + w⟩ :: rest) (⟨f, u⟩ :: ⟨f, w⟩ :: rest)
  | zeroWeightFold (f : MvPolynomial σ Fq) (rest : List (WPoly Fq σ)) :
      FoldUnfoldStep (⟨f, 0⟩ :: rest) rest
  | zeroWeightUnfold (f : MvPolynomial σ Fq) (rest : List (WPoly Fq σ)) :
      FoldUnfoldStep rest (⟨f, 0⟩ :: rest)
  | zeroPolyFold (w : Int) (rest : List (WPoly Fq σ)) :
      FoldUnfoldStep (⟨0, w⟩ :: rest) rest
  | zeroPolyUnfold (w : Int) (rest : List (WPoly Fq σ)) :
      FoldUnfoldStep rest (⟨0, w⟩ :: rest)
  | perm {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
      FoldUnfoldStep L₁ L₂

/-- Lift a `FoldUnfoldStep` across a passive right context `E` (`[BBL23-E4]`). -/
def FoldUnfoldStep.addContext {Fq σ : Type} [CommRing Fq]
    {L₁ L₂ : List (WPoly Fq σ)} (st : FoldUnfoldStep L₁ L₂) (E : List (WPoly Fq σ)) :
    FoldUnfoldStep (L₁ ++ E) (L₂ ++ E) :=
  match st with
  | .fold f u w rest => .fold f u w (rest ++ E)
  | .unfold f u w rest => .unfold f u w (rest ++ E)
  | .zeroWeightFold f rest => .zeroWeightFold f (rest ++ E)
  | .zeroWeightUnfold f rest => .zeroWeightUnfold f (rest ++ E)
  | .zeroPolyFold w rest => .zeroPolyFold w (rest ++ E)
  | .zeroPolyUnfold w rest => .zeroPolyUnfold w (rest ++ E)
  | .perm hp => .perm (hp.append_right E)

/-- Exact pointwise signed-cost invariance of every `FoldUnfoldStep` (including `zeroPolyFold` for
arbitrary negative, zero, or positive integer weights `w ∈ ℤ`). -/
theorem foldUnfoldStep_costAssignInt {Fq σ : Type} [CommRing Fq] [DecidableEq Fq]
    {L₁ L₂ : List (WPoly Fq σ)} (st : FoldUnfoldStep L₁ L₂) (α : σ → Fq) :
    costAssignInt α L₂ = costAssignInt α L₁ := by
  cases st with
  | fold f u w rest =>
      simp only [costAssignInt_cons, itemCostInt]
      split_ifs <;> omega
  | unfold f u w rest =>
      simp only [costAssignInt_cons, itemCostInt]
      split_ifs <;> omega
  | zeroWeightFold f rest =>
      simp only [costAssignInt_cons, itemCostInt, ite_self, zero_add]
  | zeroWeightUnfold f rest =>
      simp only [costAssignInt_cons, itemCostInt, ite_self, zero_add]
  | zeroPolyFold w rest =>
      simp only [costAssignInt_cons, itemCostInt, map_zero, ↓reduceIte, zero_add]
  | zeroPolyUnfold w rest =>
      simp only [costAssignInt_cons, itemCostInt, map_zero, ↓reduceIte, zero_add]
  | perm hp =>
      exact (costAssignInt_perm α hp).symm

/-- Single substitution inference step of `wPC_{F_q, Z}` over finite field `Fq` and hard constraints
`H` (Section 6 general rules, reducing at `|Fq| = 2` to Section 3 rules). -/
inductive WPCZStep {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → List (WPoly Fq σ) → Type where
  | foldUnfold {L₁ L₂ : List (WPoly Fq σ)} (st : FoldUnfoldStep L₁ L₂) :
      WPCZStep H L₁ L₂
  | hEquiv (f g : MvPolynomial σ Fq) (w : Int) (rest : List (WPoly Fq σ))
      (heq : HEquiv H f g) :
      WPCZStep H (⟨f, w⟩ :: rest) (⟨g, w⟩ :: rest)
  | split (f g : MvPolynomial σ Fq) (w : Int) (rest : List (WPoly Fq σ)) :
      WPCZStep H (⟨f, w⟩ :: rest)
        (⟨f * g, w⟩ :: ⟨f * (g ^ (Fintype.card Fq - 1) - 1), w⟩ :: rest)
  | sum (f g : MvPolynomial σ Fq) (w : Int) (rest : List (WPoly Fq σ)) :
      WPCZStep H (⟨f, w⟩ :: ⟨g, w⟩ :: rest)
        (⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨f * ((f + g) ^ (Fintype.card Fq - 1) - 1), w⟩ :: rest)

/-- Predicate classifying `split`-free (`sum`-only + structural) `wPC` steps. -/
def WPCZStep.IsSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)} :
    WPCZStep H L₁ L₂ → Prop
  | .foldUnfold _ => True
  | .hEquiv _ _ _ _ _ => True
  | .split _ _ _ _ => False
  | .sum _ _ _ _ => True

/-- Predicate classifying `sum`-free (`split`-only + structural) `wPC` steps. -/
def WPCZStep.IsSplitOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)} :
    WPCZStep H L₁ L₂ → Prop
  | .foldUnfold _ => True
  | .hEquiv _ _ _ _ _ => True
  | .split _ _ _ _ => True
  | .sum _ _ _ _ => False

/-- Context monotonicity (`[BBL23-E4]`) for a single `WPCZStep`. -/
def WPCZStep.addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (st : WPCZStep H L₁ L₂) (E : List (WPoly Fq σ)) :
    WPCZStep H (L₁ ++ E) (L₂ ++ E) :=
  match st with
  | .foldUnfold fu => .foldUnfold (fu.addContext E)
  | .hEquiv f g w rest heq => .hEquiv f g w (rest ++ E) heq
  | .split f g w rest => .split f g w (rest ++ E)
  | .sum f g w rest => .sum f g w (rest ++ E)

/-- Context lifting preserves `IsSumOnly`. -/
theorem WPCZStep.isSumOnly_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (st : WPCZStep H L₁ L₂) (E : List (WPoly Fq σ)) (h : st.IsSumOnly) :
    (st.addContext E).IsSumOnly := by
  cases st <;> exact h

/-- Context lifting preserves `IsSplitOnly`. -/
theorem WPCZStep.isSplitOnly_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (st : WPCZStep H L₁ L₂) (E : List (WPoly Fq σ)) (h : st.IsSplitOnly) :
    (st.addContext E).IsSplitOnly := by
  cases st <;> exact h

/-- Pointwise cost preservation across any single `WPCZStep` on every `H`-compatible assignment
`α : σ → Fq` (over arbitrary finite fields `Fq`). -/
theorem wpcZStep_costAssignInt {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (st : WPCZStep H L₁ L₂) {α : σ → Fq} (hα : HCompat H α) :
    costAssignInt α L₂ = costAssignInt α L₁ := by
  cases st with
  | foldUnfold fu =>
      exact foldUnfoldStep_costAssignInt fu α
  | hEquiv f g w rest heq =>
      simp only [costAssignInt_cons, itemCostInt, heq α hα]
  | split f g w rest =>
      simp only [costAssignInt_cons, itemCostInt, map_mul, map_sub, map_pow, map_one]
      generalize MvPolynomial.eval α f = fv
      generalize MvPolynomial.eval α g = gv
      by_cases hf : fv = 0
      · simp [hf]
      · by_cases hg : gv = 0
        · subst hg
          rw [zero_pow_card_sub_one Fq, zero_sub, mul_neg, mul_one, mul_zero]
          have hneg : -fv ≠ 0 := neg_ne_zero.mpr hf
          simp [hf, hneg]
        · rw [FiniteField.pow_card_sub_one_eq_one gv hg, sub_self, mul_zero]
          have hprod : fv * gv ≠ 0 := mul_ne_zero hf hg
          simp [hf, hprod]
  | sum f g w rest =>
      simp only [costAssignInt_cons, itemCostInt, map_add, map_mul, map_sub, map_pow, map_one]
      generalize MvPolynomial.eval α f = fv
      generalize MvPolynomial.eval α g = gv
      by_cases hf : fv = 0
      · simp [hf]
      · by_cases hg : gv = 0
        · subst hg
          rw [add_zero, mul_zero, FiniteField.pow_card_sub_one_eq_one fv hf, sub_self, mul_zero]
          simp [hf]
        · have hprod : fv * gv ≠ 0 := mul_ne_zero hf hg
          by_cases hsum : fv + gv = 0
          · rw [hsum, zero_pow_card_sub_one Fq, zero_sub, mul_neg, mul_one]
            have hneg : -fv ≠ 0 := neg_ne_zero.mpr hf
            simp [hf, hg, hprod, hneg]
          · rw [FiniteField.pow_card_sub_one_eq_one (fv + gv) hsum, sub_self, mul_zero]
            simp [hf, hg, hsum, hprod]

/-- Multi-step `wPC_{F_q, Z}` derivation from multiset `L₀` to multiset `L₁`. -/
inductive WPCZDeriv {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → List (WPoly Fq σ) → Type where
  | refl (L : List (WPoly Fq σ)) : WPCZDeriv H L L
  | step {L₀ L₁ L₂ : List (WPoly Fq σ)} (st : WPCZStep H L₀ L₁) (rest : WPCZDeriv H L₁ L₂) :
      WPCZDeriv H L₀ L₂

/-- Step count of a `WPCZDeriv`. -/
def WPCZDeriv.size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} :
    WPCZDeriv H L₀ L₁ → Nat
  | .refl _ => 0
  | .step _ rest => 1 + rest.size

/-- Transitive composition of two `WPCZDeriv` derivations. -/
def WPCZDeriv.append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)} :
    WPCZDeriv H L₀ L₁ → WPCZDeriv H L₁ L₂ → WPCZDeriv H L₀ L₂
  | .refl _, d₂ => d₂
  | .step st rest, d₂ => .step st (rest.append d₂)

/-- Step count is additive across `WPCZDeriv.append`. -/
@[simp] theorem WPCZDeriv.size_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    (d₁ : WPCZDeriv H L₀ L₁) (d₂ : WPCZDeriv H L₁ L₂) :
    (d₁.append d₂).size = d₁.size + d₂.size := by
  induction d₁ with
  | refl _ => simp [append, size]
  | step _ _ ih => simp only [append, size, ih]; omega

/-- Context monotonicity (`[BBL23-E4]`) for `WPCZDeriv`. -/
def WPCZDeriv.addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCZDeriv H L₀ L₁) (E : List (WPoly Fq σ)) :
    WPCZDeriv H (L₀ ++ E) (L₁ ++ E) :=
  match d with
  | .refl L => .refl (L ++ E)
  | .step st rest => .step (st.addContext E) (rest.addContext E)

/-- Context lifting preserves `WPCZDeriv.size`. -/
@[simp] theorem WPCZDeriv.size_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCZDeriv H L₀ L₁) (E : List (WPoly Fq σ)) :
    (d.addContext E).size = d.size := by
  induction d with
  | refl _ => rfl
  | step _ _ ih => simp only [addContext, size, ih]

/-- `IsSumOnly` predicate on `WPCZDeriv`. -/
def WPCZDeriv.IsSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} :
    WPCZDeriv H L₀ L₁ → Prop
  | .refl _ => True
  | .step st rest => st.IsSumOnly ∧ rest.IsSumOnly

/-- `IsSplitOnly` predicate on `WPCZDeriv`. -/
def WPCZDeriv.IsSplitOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} :
    WPCZDeriv H L₀ L₁ → Prop
  | .refl _ => True
  | .step st rest => st.IsSplitOnly ∧ rest.IsSplitOnly

/-- `IsSumOnly` is preserved under `WPCZDeriv.append`. -/
theorem WPCZDeriv.isSumOnly_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    {d₁ : WPCZDeriv H L₀ L₁} {d₂ : WPCZDeriv H L₁ L₂}
    (h₁ : d₁.IsSumOnly) (h₂ : d₂.IsSumOnly) : (d₁.append d₂).IsSumOnly := by
  induction d₁ with
  | refl _ => exact h₂
  | step _ _ ih => exact ⟨h₁.1, @ih d₂ h₁.2 h₂⟩

/-- `IsSplitOnly` is preserved under `WPCZDeriv.append`. -/
theorem WPCZDeriv.isSplitOnly_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    {d₁ : WPCZDeriv H L₀ L₁} {d₂ : WPCZDeriv H L₁ L₂}
    (h₁ : d₁.IsSplitOnly) (h₂ : d₂.IsSplitOnly) : (d₁.append d₂).IsSplitOnly := by
  induction d₁ with
  | refl _ => exact h₂
  | step _ _ ih => exact ⟨h₁.1, @ih d₂ h₁.2 h₂⟩

/-- `IsSumOnly` is preserved under `WPCZDeriv.addContext`. -/
theorem WPCZDeriv.isSumOnly_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    {d : WPCZDeriv H L₀ L₁} (E : List (WPoly Fq σ)) (h : d.IsSumOnly) :
    (d.addContext E).IsSumOnly := by
  induction d with
  | refl _ => trivial
  | step st _ ih => exact ⟨st.isSumOnly_addContext E h.1, ih h.2⟩

/-- `IsSplitOnly` is preserved under `WPCZDeriv.addContext`. -/
theorem WPCZDeriv.isSplitOnly_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    {d : WPCZDeriv H L₀ L₁} (E : List (WPoly Fq σ)) (h : d.IsSplitOnly) :
    (d.addContext E).IsSplitOnly := by
  induction d with
  | refl _ => trivial
  | step st _ ih => exact ⟨st.isSplitOnly_addContext E h.1, ih h.2⟩

/-- Exact multi-step pointwise signed-cost invariance for `WPCZDeriv` on every `H`-compatible `α`. -/
theorem wpcZDeriv_costAssignInt {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCZDeriv H L₀ L₁) {α : σ → Fq} (hα : HCompat H α) :
    costAssignInt α L₁ = costAssignInt α L₀ := by
  induction d with
  | refl _ => rfl
  | step st _ ih => rw [ih, wpcZStep_costAssignInt st hα]

/-- Definition 3.3 (`wPC_{F_q, Z}` derivation of a target weighted polynomial `target = [f, w]`):
a derivation from `F` to `target :: rest` where every residual weighted polynomial in `rest` has
non-negative weight (`w' ∈ ℕ`). -/
structure WPCZProofOf {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (F : List (WPoly Fq σ)) (target : WPoly Fq σ) where
  -- Residual terminal multiset accompanying `target`.
  rest : List (WPoly Fq σ)
  -- Derivation from initial multiset `F` to `target :: rest`.
  deriv : WPCZDeriv H F (target :: rest)
  -- Definition 3.3(2): all other weighted polynomials in the terminal multiset have `0 ≤ weight`.
  rest_nonneg : AllNonnegWeights rest

/-- Step count of a `WPCZProofOf`. -/
def WPCZProofOf.size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {target : WPoly Fq σ}
    (π : WPCZProofOf H F target) : Nat :=
  π.deriv.size

/-- Single inference step in `wPC_{F_q, N}`: a `WPCZStep` whose premise and conclusion multisets
both carry strictly non-negative weights (`AllNonnegWeights`). -/
structure WPCNStep {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (L₁ L₂ : List (WPoly Fq σ)) where
  -- Underlying `wPC_{F_q, Z}` inference step.
  step : WPCZStep H L₁ L₂
  -- Non-negativity of all premise weights (`ℕ`).
  lhs_nonneg : AllNonnegWeights L₁
  -- Non-negativity of all conclusion weights (`ℕ`).
  rhs_nonneg : AllNonnegWeights L₂

/-- Lift a `WPCNStep` across a non-negatively weighted context `E` (`[BBL23-E4]`). -/
def WPCNStep.addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (st : WPCNStep H L₁ L₂) (E : List (WPoly Fq σ)) (hE : AllNonnegWeights E) :
    WPCNStep H (L₁ ++ E) (L₂ ++ E) where
  step := st.step.addContext E
  lhs_nonneg := (allNonnegWeights_append L₁ E).mpr ⟨st.lhs_nonneg, hE⟩
  rhs_nonneg := (allNonnegWeights_append L₂ E).mpr ⟨st.rhs_nonneg, hE⟩

/-- Multi-step `wPC_{F_q, N}` derivation maintaining `AllNonnegWeights` at every intermediate line. -/
inductive WPCNDeriv {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → List (WPoly Fq σ) → Type where
  | refl (L : List (WPoly Fq σ)) (hL : AllNonnegWeights L) : WPCNDeriv H L L
  | step {L₀ L₁ L₂ : List (WPoly Fq σ)} (st : WPCNStep H L₀ L₁) (rest : WPCNDeriv H L₁ L₂) :
      WPCNDeriv H L₀ L₂

/-- Step count of a `WPCNDeriv`. -/
def WPCNDeriv.size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} :
    WPCNDeriv H L₀ L₁ → Nat
  | .refl _ _ => 0
  | .step _ rest => 1 + rest.size

/-- Initial multiset of any `WPCNDeriv` has non-negative weights. -/
theorem WPCNDeriv.lhs_nonneg {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) : AllNonnegWeights L₀ := by
  cases d with
  | refl _ hL => exact hL
  | step st _ => exact st.lhs_nonneg

/-- Terminal multiset of any `WPCNDeriv` has non-negative weights. -/
theorem WPCNDeriv.rhs_nonneg {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) : AllNonnegWeights L₁ := by
  induction d with
  | refl _ hL => exact hL
  | step _ _ ih => exact ih

/-- Transitive composition of two `WPCNDeriv` derivations. -/
def WPCNDeriv.append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)} :
    WPCNDeriv H L₀ L₁ → WPCNDeriv H L₁ L₂ → WPCNDeriv H L₀ L₂
  | .refl _ _, d₂ => d₂
  | .step st rest, d₂ => .step st (rest.append d₂)

/-- Step count is additive under `WPCNDeriv.append`. -/
@[simp] theorem WPCNDeriv.size_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    (d₁ : WPCNDeriv H L₀ L₁) (d₂ : WPCNDeriv H L₁ L₂) :
    (d₁.append d₂).size = d₁.size + d₂.size := by
  induction d₁ with
  | refl _ _ => simp [append, size]
  | step _ _ ih => simp only [append, size, ih]; omega

/-- Context monotonicity (`[BBL23-E4]`) for `WPCNDeriv`. -/
def WPCNDeriv.addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) (E : List (WPoly Fq σ)) (hE : AllNonnegWeights E) :
    WPCNDeriv H (L₀ ++ E) (L₁ ++ E) :=
  match d with
  | .refl L hL => .refl (L ++ E) ((allNonnegWeights_append L E).mpr ⟨hL, hE⟩)
  | .step st rest => .step (st.addContext E hE) (rest.addContext E hE)

/-- Context lifting preserves `WPCNDeriv.size`. -/
@[simp] theorem WPCNDeriv.size_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) (E : List (WPoly Fq σ)) (hE : AllNonnegWeights E) :
    (d.addContext E hE).size = d.size := by
  induction d with
  | refl _ _ => rfl
  | step _ _ ih => simp only [addContext, size, ih]

/-- Forgetful embedding from `WPCNDeriv` into `WPCZDeriv` preserving exact step count. -/
def WPCNDeriv.toWPCZDeriv {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} :
    WPCNDeriv H L₀ L₁ → WPCZDeriv H L₀ L₁
  | .refl L _ => .refl L
  | .step st rest => .step st.step rest.toWPCZDeriv

/-- Embedding `WPCNDeriv` into `WPCZDeriv` preserves `.size`. -/
@[simp] theorem WPCNDeriv.size_toWPCZDeriv {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) : d.toWPCZDeriv.size = d.size := by
  induction d with
  | refl _ _ => rfl
  | step _ _ ih => simp only [toWPCZDeriv, WPCZDeriv.size, WPCNDeriv.size, ih]

/-- `IsSumOnly` predicate on `WPCNDeriv`. -/
def WPCNDeriv.IsSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} (d : WPCNDeriv H L₀ L₁) : Prop :=
  d.toWPCZDeriv.IsSumOnly

/-- `IsSplitOnly` predicate on `WPCNDeriv`. -/
def WPCNDeriv.IsSplitOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)} (d : WPCNDeriv H L₀ L₁) : Prop :=
  d.toWPCZDeriv.IsSplitOnly

/-- `toWPCZDeriv` commutes with `append`. -/
theorem WPCNDeriv.toWPCZDeriv_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    (d₁ : WPCNDeriv H L₀ L₁) (d₂ : WPCNDeriv H L₁ L₂) :
    (d₁.append d₂).toWPCZDeriv = d₁.toWPCZDeriv.append d₂.toWPCZDeriv := by
  induction d₁ with
  | refl _ _ => rfl
  | step _ _ ih => simp only [append, toWPCZDeriv, WPCZDeriv.append, ih]

/-- `toWPCZDeriv` commutes with `addContext`. -/
theorem WPCNDeriv.toWPCZDeriv_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) (E : List (WPoly Fq σ)) (hE : AllNonnegWeights E) :
    (d.addContext E hE).toWPCZDeriv = d.toWPCZDeriv.addContext E := by
  induction d with
  | refl _ _ => rfl
  | step _ _ ih => simp only [addContext, toWPCZDeriv, WPCZDeriv.addContext, WPCNStep.addContext, ih]

/-- `IsSumOnly` is preserved under `WPCNDeriv.append`. -/
theorem WPCNDeriv.isSumOnly_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    {d₁ : WPCNDeriv H L₀ L₁} {d₂ : WPCNDeriv H L₁ L₂}
    (h₁ : d₁.IsSumOnly) (h₂ : d₂.IsSumOnly) : (d₁.append d₂).IsSumOnly := by
  dsimp only [IsSumOnly] at h₁ h₂ ⊢
  rw [toWPCZDeriv_append]
  exact WPCZDeriv.isSumOnly_append h₁ h₂

/-- `IsSplitOnly` is preserved under `WPCNDeriv.append`. -/
theorem WPCNDeriv.isSplitOnly_append {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₂ : List (WPoly Fq σ)}
    {d₁ : WPCNDeriv H L₀ L₁} {d₂ : WPCNDeriv H L₁ L₂}
    (h₁ : d₁.IsSplitOnly) (h₂ : d₂.IsSplitOnly) : (d₁.append d₂).IsSplitOnly := by
  dsimp only [IsSplitOnly] at h₁ h₂ ⊢
  rw [toWPCZDeriv_append]
  exact WPCZDeriv.isSplitOnly_append h₁ h₂

/-- `IsSumOnly` is preserved under `WPCNDeriv.addContext`. -/
theorem WPCNDeriv.isSumOnly_addContext {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    {d : WPCNDeriv H L₀ L₁} (E : List (WPoly Fq σ)) (hE : AllNonnegWeights E)
    (h : d.IsSumOnly) : (d.addContext E hE).IsSumOnly := by
  dsimp only [IsSumOnly] at h ⊢
  rw [toWPCZDeriv_addContext]
  exact WPCZDeriv.isSumOnly_addContext E h

/-- Exact pointwise `Nat`-cost invariance for `WPCNDeriv` on every `H`-compatible assignment `α`. -/
theorem wpcNDeriv_costAssignNat {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCNDeriv H L₀ L₁) {α : σ → Fq} (hα : HCompat H α) :
    costAssignNat α L₁ = costAssignNat α L₀ := by
  have hint := wpcZDeriv_costAssignInt d.toWPCZDeriv hα
  rw [costAssignInt_eq_natCast α d.rhs_nonneg, costAssignInt_eq_natCast α d.lhs_nonneg] at hint
  exact Int.ofNat.inj hint

/-- A `wPC_{F_q, N}` proof deriving target weighted polynomial `target` from `F`. -/
structure WPCNProofOf {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (F : List (WPoly Fq σ)) (target : WPoly Fq σ) where
  -- Residual terminal multiset accompanying `target` (all weights `≥ 0` automatically via `deriv`).
  rest : List (WPoly Fq σ)
  -- `wPC_{F_q, N}` derivation from `F` to `target :: rest`.
  deriv : WPCNDeriv H F (target :: rest)

/-- Step count of a `WPCNProofOf`. -/
def WPCNProofOf.size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {target : WPoly Fq σ}
    (π : WPCNProofOf H F target) : Nat :=
  π.deriv.size

/-- Forgetful embedding of any `WPCNProofOf` into `WPCZProofOf`. -/
def WPCNProofOf.toWPCZProofOf {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {target : WPoly Fq σ}
    (π : WPCNProofOf H F target) : WPCZProofOf H F target where
  rest := π.rest
  deriv := π.deriv.toWPCZDeriv
  rest_nonneg := ((allNonnegWeights_cons target π.rest).mp π.deriv.rhs_nonneg).2

/-- **Theorem 3.5 & Theorem 6.1 (Pointwise Signed MaxSAT Soundness of `wPC_{F_q, Z}`):**
If `wPC_{F_q, Z}` derives `[1, w]` from `F` under hard constraints `H`, then `w ≤ costAssignInt α F`
for every `H`-compatible assignment `α : σ → Fq`. -/
theorem wpcZ_sound_costAssignInt {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {w : Int}
    (π : WPCZProofOf H F ⟨1, w⟩) {α : σ → Fq} (hα : HCompat H α) :
    w ≤ costAssignInt α F := by
  rw [← wpcZDeriv_costAssignInt π.deriv hα, costAssignInt_cons]
  have h1 : itemCostInt α (⟨1, w⟩ : WPoly Fq σ) = w := by
    simp [itemCostInt]
  have hrest : 0 ≤ costAssignInt α π.rest := costAssignInt_nonneg α π.rest_nonneg
  omega

/-- **Theorem 3.5 & Theorem 6.1 (`WithTop Nat` MaxSAT Soundness over Arbitrary Finite Fields `Fq`,
`[BBL23-E2]`):**
For any non-negatively weighted soft multiset `F` and ANY hard constraint set `H` (satisfiable or
unsatisfiable!), if `wPC_{F_q, Z}` derives `[1, w]` (`w : Nat`), then `(w : WithTop Nat) ≤ costH H F`. -/
theorem wpcZ_sound_costH {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Fintype σ]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} (hF : AllNonnegWeights F)
    {w : Nat} (π : WPCZProofOf H F ⟨1, (w : Int)⟩) :
    (w : WithTop Nat) ≤ costH H F := by
  rw [coe_le_costH_iff]
  intro α hα
  have hle := wpcZ_sound_costAssignInt π hα
  rw [costAssignInt_eq_natCast α hF] at hle
  exact Int.ofNat_le.mp hle

/-- **Theorem 3.5 & Theorem 6.1 (`wPC_{F_q, N}` MaxSAT Soundness over Arbitrary Finite Fields `Fq`):**
If `wPC_{F_q, N}` derives `[1, w]` from `F` under `H`, then `(w : WithTop Nat) ≤ costH H F`. -/
theorem wpcN_sound_costH {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Fintype σ]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {w : Nat}
    (π : WPCNProofOf H F ⟨1, (w : Int)⟩) :
    (w : WithTop Nat) ≤ costH H F :=
  wpcZ_sound_costH π.deriv.lhs_nonneg π.toWPCZProofOf

/-- **`[BBL23-E2]` Unsatisfiable Hard-Constraint Vacuous Derivation Witness:**
Under `H = {1}` (`1 ∈ H`), `HCompat {1}` is empty, so `0 ≡_{H={1}} 1` holds vacuously and
`wPC_{F_q, N}` derives `[1, w]` for EVERY `w : Nat` from `[0, w]` in `1` step (while `costH {1} = ⊤`,
whereas a naive `Nat.sInf ∅ = 0` definition would yield `0 < w`, refuting Theorem 3.5). -/
theorem bbl23_e2_unsat_hard_vacuous_derivation {Fq σ : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Fintype σ] (w : Nat) :
    let H1 : Set (MvPolynomial σ Fq) := {(1 : MvPolynomial σ Fq)}
    let F0 : List (WPoly Fq σ) := [⟨0, (w : Int)⟩]
    (¬ ∃ α : σ → Fq, HCompat H1 α) ∧
    costH H1 F0 = ⊤ ∧
    Nonempty (WPCNProofOf H1 F0 ⟨1, (w : Int)⟩) := by
  intro H1 F0
  have hno : ¬ ∃ α : σ → Fq, HCompat H1 α := by
    rintro ⟨α, hα⟩
    have h10 := hα 1 (Set.mem_singleton 1)
    simp at h10
  have htop : costH H1 F0 = ⊤ := (costH_eq_top_iff H1 F0).mpr hno
  have heq : HEquiv H1 0 1 := fun α hα => False.elim (hno ⟨α, hα⟩)
  have hw0 : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
  let st : WPCNStep H1 F0 [⟨1, (w : Int)⟩] :=
    { step := .hEquiv 0 1 (w : Int) [] heq
      lhs_nonneg := (allNonnegWeights_cons _ []).mpr ⟨hw0, allNonnegWeights_nil⟩
      rhs_nonneg := (allNonnegWeights_cons _ []).mpr ⟨hw0, allNonnegWeights_nil⟩ }
  refine ⟨hno, htop, ⟨⟨[], .step st (.refl _ ((allNonnegWeights_cons _ []).mpr ⟨hw0, allNonnegWeights_nil⟩))⟩⟩⟩

/-- Literal structural rules `≈ & ≡` from Bonacina–Bonet–Levy Section 3 (lines 301–326) **without**
`zeroPolyFold` / `zeroPolyUnfold`, used to prove the `[BBL23-E0]` indispensability witness. -/
inductive LiteralStructStep {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → List (WPoly Fq σ) → Prop where
  | fold (f : MvPolynomial σ Fq) (u w : Int) (rest : List (WPoly Fq σ)) :
      LiteralStructStep H (⟨f, u⟩ :: ⟨f, w⟩ :: rest) (⟨f, u + w⟩ :: rest)
  | unfold (f : MvPolynomial σ Fq) (u w : Int) (rest : List (WPoly Fq σ)) :
      LiteralStructStep H (⟨f, u + w⟩ :: rest) (⟨f, u⟩ :: ⟨f, w⟩ :: rest)
  | zeroWeightFold (f : MvPolynomial σ Fq) (rest : List (WPoly Fq σ)) :
      LiteralStructStep H (⟨f, 0⟩ :: rest) rest
  | zeroWeightUnfold (f : MvPolynomial σ Fq) (rest : List (WPoly Fq σ)) :
      LiteralStructStep H rest (⟨f, 0⟩ :: rest)
  | hEquiv (f g : MvPolynomial σ Fq) (w : Int) (rest : List (WPoly Fq σ))
      (heq : HEquiv H f g) :
      LiteralStructStep H (⟨f, w⟩ :: rest) (⟨g, w⟩ :: rest)
  | perm {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
      LiteralStructStep H L₁ L₂

/-- Reflexive-transitive closure of `LiteralStructStep H` (`≈ & ≡` without `zeroPolyFold`). -/
inductive LiteralStructDeriv {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → List (WPoly Fq σ) → Prop where
  | refl (L : List (WPoly Fq σ)) : LiteralStructDeriv H L L
  | step {L₀ L₁ L₂ : List (WPoly Fq σ)} :
      LiteralStructStep H L₀ L₁ → LiteralStructDeriv H L₁ L₂ → LiteralStructDeriv H L₀ L₂

/-- Total signed weight `W_0(L)` carried by `0`-equivalent polynomials (`p.poly ≡_H 0`) in `L`. -/
noncomputable def zeroEquivWeight {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) : List (WPoly Fq σ) → Int
  | [] => 0
  | p :: ps =>
      open Classical in
      (if HEquiv H p.poly 0 then p.weight else 0) + zeroEquivWeight H ps

/-- `zeroEquivWeight` is invariant under list permutations. -/
theorem zeroEquivWeight_perm {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    zeroEquivWeight H L₁ = zeroEquivWeight H L₂ := by
  induction hp with
  | nil => rfl
  | cons p _ ih => simp only [zeroEquivWeight, ih]
  | swap p q rs => simp only [zeroEquivWeight]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On any non-negatively weighted multiset `L`, `0 ≤ zeroEquivWeight H L`. -/
theorem zeroEquivWeight_nonneg {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) {L : List (WPoly Fq σ)} (hL : AllNonnegWeights L) :
    0 ≤ zeroEquivWeight H L := by
  classical
  induction L with
  | nil => exact le_refl 0
  | cons p ps ih =>
      rw [allNonnegWeights_cons] at hL
      dsimp only [zeroEquivWeight]
      have hp : 0 ≤ (if HEquiv H p.poly 0 then p.weight else 0) := by
        split_ifs
        · exact hL.1
        · exact le_refl 0
      have hps := ih hL.2
      omega

/-- Every literal structural step (`≈ & ≡` without `zeroPolyFold`) strictly preserves
`zeroEquivWeight H`. -/
theorem literalStructStep_preserves_zeroEquivWeight {Fq σ : Type} [CommRing Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (st : LiteralStructStep H L₁ L₂) :
    zeroEquivWeight H L₂ = zeroEquivWeight H L₁ := by
  classical
  cases st with
  | fold f u w rest =>
      dsimp only [zeroEquivWeight]
      split_ifs <;> omega
  | unfold f u w rest =>
      dsimp only [zeroEquivWeight]
      split_ifs <;> omega
  | zeroWeightFold f rest =>
      dsimp only [zeroEquivWeight]
      simp
  | zeroWeightUnfold f rest =>
      dsimp only [zeroEquivWeight]
      simp
  | hEquiv f g w rest heq =>
      dsimp only [zeroEquivWeight]
      have hiff : HEquiv H g 0 ↔ HEquiv H f 0 :=
        ⟨fun hg => heq.trans hg, fun hf => heq.symm.trans hf⟩
      by_cases hf0 : HEquiv H f 0
      · have hg0 : HEquiv H g 0 := hiff.mpr hf0
        simp [hf0, hg0]
      · have hg0 : ¬ HEquiv H g 0 := fun hg => hf0 (hiff.mp hg)
        simp [hf0, hg0]
  | perm hp =>
      exact (zeroEquivWeight_perm H hp).symm

/-- Every multi-step derivation under literal `≈ & ≡` (without `zeroPolyFold`) strictly preserves
`zeroEquivWeight H`. -/
theorem literalStructDeriv_preserves_zeroEquivWeight {Fq σ : Type} [CommRing Fq]
    {H : Set (MvPolynomial σ Fq)} {L₁ L₂ : List (WPoly Fq σ)}
    (d : LiteralStructDeriv H L₁ L₂) :
    zeroEquivWeight H L₂ = zeroEquivWeight H L₁ := by
  induction d with
  | refl _ => rfl
  | step st _ ih => rw [ih, literalStructStep_preserves_zeroEquivWeight st]

/-- **`[BBL23-E0]` Indispensability Witness for `zeroPolyFold`:**
For every `w > 0` (such as `w = 1` in BBL23 Section 3 lines 427–429 where `[f^2 g(g+1), -2w] ≡_H
[0, -2w]`), `[0, -2w]` has `zeroEquivWeight = -2w < 0` and therefore **cannot** step via literal
`≈ & ≡` (without `zeroPolyFold`) to `[]` or to *any* valid `AllNonnegWeights` terminal multiset `L'`,
whereas `FoldUnfoldStep.zeroPolyFold` eliminates `[0, -2w]` in `1` sound step. -/
theorem bbl23_e0_zeroPolyFold_indispensable {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) {w : Int} (hw : 0 < w) :
    (¬ LiteralStructDeriv H [⟨0, -2 * w⟩] []) ∧
    (∀ L' : List (WPoly Fq σ), AllNonnegWeights L' →
      ¬ LiteralStructDeriv H [⟨0, -2 * w⟩] L') ∧
    Nonempty (FoldUnfoldStep ([⟨0, -2 * w⟩] : List (WPoly Fq σ)) []) := by
  classical
  have hinit : zeroEquivWeight H ([⟨0, -2 * w⟩] : List (WPoly Fq σ)) = -2 * w := by
    have h0 : HEquiv H (0 : MvPolynomial σ Fq) 0 := HEquiv.refl H 0
    simp [zeroEquivWeight, h0]
  have hnot_nonneg : ∀ L' : List (WPoly Fq σ), AllNonnegWeights L' →
      ¬ LiteralStructDeriv H [⟨0, -2 * w⟩] L' := by
    intro L' hL' hd
    have heq := literalStructDeriv_preserves_zeroEquivWeight hd
    have hge := zeroEquivWeight_nonneg H hL'
    rw [hinit] at heq
    omega
  exact ⟨hnot_nonneg [] allNonnegWeights_nil, hnot_nonneg, ⟨.zeroPolyFold (-2 * w) []⟩⟩

/-! ## Section 3: Mutual `split ↔ sum` Redundancy in `wPC_{F_q, Z}` over Every Finite Field `F_q` -/

private theorem perm_by_count {α : Type} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (x : α), l₁.count x = l₂.count x) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-- Introduce a zero-cost opposite-weight pair `[p, w], [p, -w]` at the head of `rest` in `2`
structural (`IsSumOnly` and `IsSplitOnly`) steps. -/
def wpcZ_intro_cancel_pair {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    WPCZDeriv H rest (⟨p, w⟩ :: ⟨p, -w⟩ :: rest) :=
  have h0 : w + (-w) = 0 := add_neg_cancel w
  .step (.foldUnfold (.zeroWeightUnfold p rest))
    (.step (.foldUnfold (h0 ▸ FoldUnfoldStep.unfold p w (-w) rest))
      (.refl _))

/-- `wpcZ_intro_cancel_pair` uses neither `split` nor `sum`. -/
theorem wpcZ_intro_cancel_pair_flags {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_intro_cancel_pair H p w rest).IsSumOnly ∧
      (wpcZ_intro_cancel_pair H p w rest).IsSplitOnly := by
  dsimp only [wpcZ_intro_cancel_pair, WPCZDeriv.IsSumOnly, WPCZDeriv.IsSplitOnly,
    WPCZStep.IsSumOnly, WPCZStep.IsSplitOnly]
  exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩

/-- Cancel an adjacent opposite-weight pair `[p, w], [p, -w]` at the head of `rest` in `2`
structural steps. -/
def wpcZ_elim_cancel_pair {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨p, w⟩ :: ⟨p, -w⟩ :: rest) rest :=
  have h0 : w + (-w) = 0 := add_neg_cancel w
  .step (.foldUnfold (.fold p w (-w) rest))
    (.step (.foldUnfold (h0 ▸ FoldUnfoldStep.zeroWeightFold p rest))
      (.refl _))

/-- `wpcZ_elim_cancel_pair` uses neither `split` nor `sum`. -/
theorem wpcZ_elim_cancel_pair_flags {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_elim_cancel_pair H p w rest).IsSumOnly ∧
      (wpcZ_elim_cancel_pair H p w rest).IsSplitOnly := by
  dsimp only [wpcZ_elim_cancel_pair, WPCZDeriv.IsSumOnly, WPCZDeriv.IsSplitOnly,
    WPCZStep.IsSumOnly, WPCZStep.IsSplitOnly]
  exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩

/-- Delete a head item `[p, w]` with `p ≡_H 0` in `2` steps (`hEquiv` to `0` + `zeroPolyFold`). -/
def wpcZ_elim_zeroEquiv {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {p : MvPolynomial σ Fq} (hp : HEquiv H p 0)
    (w : Int) (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨p, w⟩ :: rest) rest :=
  .step (.hEquiv p 0 w rest hp)
    (.step (.foldUnfold (.zeroPolyFold w rest))
      (.refl rest))

/-- `wpcZ_elim_zeroEquiv` uses neither `split` nor `sum`. -/
theorem wpcZ_elim_zeroEquiv_flags {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {p : MvPolynomial σ Fq} (hp : HEquiv H p 0)
    (w : Int) (rest : List (WPoly Fq σ)) :
    (wpcZ_elim_zeroEquiv hp w rest).IsSumOnly ∧
      (wpcZ_elim_zeroEquiv hp w rest).IsSplitOnly :=
  ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩

/-- Whenever `P * Q ≡_H 0` over a finite field `Fq`, the third `sum` output
`P * ((P + Q) ^ (|Fq| - 1) - 1)` also vanishes on every `H`-compatible assignment. -/
theorem hEquiv_third_zero_of_disjoint {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {P Q : MvPolynomial σ Fq} (hdisj : HEquiv H (P * Q) 0) :
    HEquiv H (P * ((P + Q) ^ (Fintype.card Fq - 1) - 1)) 0 := by
  intro α hα
  have hpq : MvPolynomial.eval α P * MvPolynomial.eval α Q = 0 := by
    simpa [map_mul, map_zero] using hdisj α hα
  simp only [map_mul, map_sub, map_pow, map_add, map_one, map_zero]
  by_cases hP : MvPolynomial.eval α P = 0
  · simp [hP]
  · have hQ : MvPolynomial.eval α Q = 0 := (mul_eq_zero.mp hpq).resolve_left hP
    rw [hQ, add_zero, FiniteField.pow_card_sub_one_eq_one _ hP, sub_self, mul_zero]

/-- **Disjoint-Support `sum` Macro (`wpcZ_disjoint_sum`):**
Over EVERY finite field `Fq`, whenever `P * Q ≡_H 0`, a single `sum` step plus `zeroPolyFold`
merges `[P, w], [Q, w]` cleanly into `[P + Q, w]` (`IsSumOnly`). -/
def wpcZ_disjoint_sum {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {P Q : MvPolynomial σ Fq} (hdisj : HEquiv H (P * Q) 0)
    (w : Int) (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨P, w⟩ :: ⟨Q, w⟩ :: rest) (⟨P + Q, w⟩ :: rest) :=
  let T := P * ((P + Q) ^ (Fintype.card Fq - 1) - 1)
  have hT0 : HEquiv H T 0 := hEquiv_third_zero_of_disjoint hdisj
  have hp1 : (⟨P + Q, w⟩ :: ⟨P * Q, w⟩ :: ⟨T, w⟩ :: rest).Perm
      (⟨P * Q, w⟩ :: ⟨T, w⟩ :: ⟨P + Q, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  (.step (.sum P Q w rest)
    (.step (.foldUnfold (.perm hp1))
      ((wpcZ_elim_zeroEquiv hdisj w (⟨T, w⟩ :: ⟨P + Q, w⟩ :: rest)).append
        (wpcZ_elim_zeroEquiv hT0 w (⟨P + Q, w⟩ :: rest)))))

/-- `wpcZ_disjoint_sum` is strictly `IsSumOnly` (`0` `split` steps). -/
theorem wpcZ_disjoint_sum_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {P Q : MvPolynomial σ Fq} (hdisj : HEquiv H (P * Q) 0)
    (w : Int) (rest : List (WPoly Fq σ)) :
    (wpcZ_disjoint_sum hdisj w rest).IsSumOnly :=
  ⟨trivial, trivial, WPCZDeriv.isSumOnly_append (wpcZ_elim_zeroEquiv_flags hdisj w _).1
    (wpcZ_elim_zeroEquiv_flags _ w _).1⟩

/-- **Disjoint-Support `sum` Macro in `wPC_{F_q, N}` (`wpcN_disjoint_sum`):**
When `0 ≤ w` and `AllNonnegWeights rest`, `wpcZ_disjoint_sum` executes entirely inside
non-negative weights `wPC_{F_q, N}` (`6` steps, `IsSumOnly`). -/
def wpcN_disjoint_sum {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {P Q : MvPolynomial σ Fq} (hdisj : HEquiv H (P * Q) 0)
    {w : Int} (hw : 0 ≤ w) {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv H (⟨P, w⟩ :: ⟨Q, w⟩ :: rest) (⟨P + Q, w⟩ :: rest) :=
  let T := P * ((P + Q) ^ (Fintype.card Fq - 1) - 1)
  have hT0 : HEquiv H T 0 := hEquiv_third_zero_of_disjoint hdisj
  have hL0 : AllNonnegWeights (⟨P, w⟩ :: ⟨Q, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hL1 : AllNonnegWeights (⟨P + Q, w⟩ :: ⟨P * Q, w⟩ :: ⟨T, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw,
      (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩⟩
  have hp1 : (⟨P + Q, w⟩ :: ⟨P * Q, w⟩ :: ⟨T, w⟩ :: rest).Perm
      (⟨P * Q, w⟩ :: ⟨T, w⟩ :: ⟨P + Q, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  have hL2 : AllNonnegWeights (⟨P * Q, w⟩ :: ⟨T, w⟩ :: ⟨P + Q, w⟩ :: rest) := hL1.perm hp1
  have hL3 : AllNonnegWeights (⟨0, w⟩ :: ⟨T, w⟩ :: ⟨P + Q, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw,
      (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩⟩
  have hL4 : AllNonnegWeights (⟨T, w⟩ :: ⟨P + Q, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hL5 : AllNonnegWeights (⟨0, w⟩ :: ⟨P + Q, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hL6 : AllNonnegWeights (⟨P + Q, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩
  .step ⟨.sum P Q w rest, hL0, hL1⟩
    (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
      (.step ⟨.hEquiv (P * Q) 0 w _ hdisj, hL2, hL3⟩
        (.step ⟨.foldUnfold (.zeroPolyFold w _), hL3, hL4⟩
          (.step ⟨.hEquiv T 0 w _ hT0, hL4, hL5⟩
            (.step ⟨.foldUnfold (.zeroPolyFold w _), hL5, hL6⟩
              (.refl _ hL6))))))

/-- Step count of `wpcN_disjoint_sum` is `6`. -/
@[simp] theorem wpcN_disjoint_sum_size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {P Q : MvPolynomial σ Fq} (hdisj : HEquiv H (P * Q) 0)
    {w : Int} (hw : 0 ≤ w) {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    (wpcN_disjoint_sum hdisj hw hrest).size = 6 := by
  dsimp [wpcN_disjoint_sum, WPCNDeriv.size]

/-- Helper permutation moving the head of a list past `k` elements or rearranging small prefixes:
any `L₁.Perm L₂` lifts immediately to a 1-step `WPCZDeriv` that is both `IsSumOnly` and `IsSplitOnly`. -/
def wpcZ_perm {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    WPCZDeriv H L₁ L₂ :=
  .step (.foldUnfold (.perm hp)) (.refl L₂)

/-- `wpcZ_perm` is both `IsSumOnly` and `IsSplitOnly`. -/
theorem wpcZ_perm_flags {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) {L₁ L₂ : List (WPoly Fq σ)} (hp : L₁.Perm L₂) :
    (wpcZ_perm H hp).IsSumOnly ∧ (wpcZ_perm H hp).IsSplitOnly :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- **All-`F_q` Simulation of `sum` by `split` (`wpcZ_split_simulates_sum_step`):**
Over EVERY finite field `Fq`, `[f, w], [g, w] ⊢ [f+g, w], [fg, w], [f((f+g)^{q-1}-1), w]` is
derived using **only `3` `split` steps** (`IsSplitOnly`) via the Fermat cancellation identity
`(f + g)(f^{q-1} - 1) = (f^q - f) + g(f^{q-1} - 1) ≡_H g(f^{q-1} - 1)`. -/
def wpcZ_split_simulates_sum_step {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (f g : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨f, w⟩ :: ⟨g, w⟩ :: rest)
      (⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨f * ((f + g) ^ (Fintype.card Fq - 1) - 1), w⟩ :: rest) := by
  let q1 := Fintype.card Fq - 1
  let T3 := f * ((f + g) ^ q1 - 1)
  let Gf := g * (f ^ q1 - 1)
  have hcomm1 : HEquiv H ((f + g) * f) (f * (f + g)) := fun α _ => by simp [mul_comm]
  have hcomm2 : HEquiv H (g * f) (f * g) := fun α _ => by simp [mul_comm]
  have hferm : HEquiv H ((f + g) * (f ^ q1 - 1)) Gf := by
    intro α hα
    have h0 := hEquiv_mul_pow_card_sub_one_sub_one H f α hα
    have hexp : (f + g) * (f ^ q1 - 1) = f * (f ^ q1 - 1) + g * (f ^ q1 - 1) := add_mul f g _
    rw [hexp, map_add, h0, map_zero, zero_add]
  -- Step 1: split [f, w] on (f + g) -> [f*(f+g), w], [T3, w], [g, w] :: rest
  let d1 : WPCZDeriv H (⟨f, w⟩ :: ⟨g, w⟩ :: rest)
      (⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: ⟨g, w⟩ :: rest) :=
    .step (.split f (f + g) w (⟨g, w⟩ :: rest)) (.refl _)
  -- Step 2: bring [g, w] to front and split [g, w] on f -> [g*f, w], [Gf, w], [f*(f+g), w], [T3, w] :: rest
  have hp2a : (⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: ⟨g, w⟩ :: rest).Perm
      (⟨g, w⟩ :: ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest) := by
    refine (List.Perm.cons _ (List.Perm.swap _ _ rest)).trans (List.Perm.swap _ _ _)
  let d2 : WPCZDeriv H (⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: ⟨g, w⟩ :: rest)
      (⟨f * g, w⟩ :: ⟨Gf, w⟩ :: ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest) :=
    (wpcZ_perm H hp2a).append
      (.step (.split g f w _)
        (.step (.hEquiv (g * f) (f * g) w _ hcomm2) (.refl _)))
  -- Step 3: introduce [f+g, w], [f+g, -w] and split [f+g, -w] on f
  let d3a := wpcZ_intro_cancel_pair H (f + g) w
      (⟨f * g, w⟩ :: ⟨Gf, w⟩ :: ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest)
  have hp3 : (⟨f + g, w⟩ :: ⟨f + g, -w⟩ :: ⟨f * g, w⟩ :: ⟨Gf, w⟩ ::
      ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest).Perm
      (⟨f + g, -w⟩ :: ⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨Gf, w⟩ ::
        ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest) :=
    List.Perm.swap _ _ _
  let d3b : WPCZDeriv H
      (⟨f + g, -w⟩ :: ⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨Gf, w⟩ ::
        ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest)
      (⟨f * (f + g), -w⟩ :: ⟨Gf, -w⟩ :: ⟨f + g, w⟩ :: ⟨f * g, w⟩ ::
        ⟨Gf, w⟩ :: ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest) :=
    .step (.split (f + g) f (-w) _)
      (.step (.hEquiv ((f + g) * f) (f * (f + g)) (-w) _ hcomm1)
        (.step (.foldUnfold (.perm (List.Perm.swap _ _ _)))
          (.step (.hEquiv ((f + g) * (f ^ q1 - 1)) Gf (-w) _ hferm)
            (.step (.foldUnfold (.perm (List.Perm.swap _ _ _))) (.refl _)))))
  -- Step 4: permute cancelling pairs together and eliminate both opposite-weight pairs!
  have hp4 : (⟨f * (f + g), -w⟩ :: ⟨Gf, -w⟩ :: ⟨f + g, w⟩ :: ⟨f * g, w⟩ ::
      ⟨Gf, w⟩ :: ⟨f * (f + g), w⟩ :: ⟨T3, w⟩ :: rest).Perm
      (⟨f * (f + g), w⟩ :: ⟨f * (f + g), -w⟩ :: ⟨Gf, w⟩ :: ⟨Gf, -w⟩ ::
        ⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨T3, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d4 : WPCZDeriv H
      (⟨f * (f + g), w⟩ :: ⟨f * (f + g), -w⟩ :: ⟨Gf, w⟩ :: ⟨Gf, -w⟩ ::
        ⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨T3, w⟩ :: rest)
      (⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨T3, w⟩ :: rest) :=
    (wpcZ_elim_cancel_pair H (f * (f + g)) w _).append
      (wpcZ_elim_cancel_pair H Gf w _)
  exact d1.append (d2.append (d3a.append ((wpcZ_perm H hp3).append (d3b.append ((wpcZ_perm H hp4).append d4)))))

/-- `wpcZ_split_simulates_sum_step` uses zero `sum` steps (`IsSplitOnly`). -/
theorem wpcZ_split_simulates_sum_step_isSplitOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (H : Set (MvPolynomial σ Fq)) (f g : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_split_simulates_sum_step H f g w rest).IsSplitOnly := by
  dsimp only [wpcZ_split_simulates_sum_step]
  refine WPCZDeriv.isSplitOnly_append ⟨trivial, trivial⟩ ?_
  refine WPCZDeriv.isSplitOnly_append ?_ ?_
  · exact WPCZDeriv.isSplitOnly_append (wpcZ_perm_flags H _).2 ⟨trivial, trivial, trivial⟩
  · refine WPCZDeriv.isSplitOnly_append (wpcZ_intro_cancel_pair_flags H _ _ _).2 ?_
    refine WPCZDeriv.isSplitOnly_append (wpcZ_perm_flags H _).2 ?_
    refine WPCZDeriv.isSplitOnly_append ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine WPCZDeriv.isSplitOnly_append (wpcZ_perm_flags H _).2 ?_
    exact WPCZDeriv.isSplitOnly_append (wpcZ_elim_cancel_pair_flags H _ _ _).2
      (wpcZ_elim_cancel_pair_flags H _ _ _).2

/-- **Redundancy of `sum` in `wPC_{F_q, Z}` (`wpcZ_splitOnly_simulates_full`):**
Over EVERY finite field `Fq`, every `wPC_{F_q, Z}` derivation compiles to a `sum`-free
(`IsSplitOnly`) `wPC_{F_q, Z}` derivation with the exact same initial and final multisets. -/
def wpcZ_splitOnly_simulates_full {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCZDeriv H L₀ L₁) :
    { d' : WPCZDeriv H L₀ L₁ // d'.IsSplitOnly } := by
  induction d with
  | refl L => exact ⟨.refl L, trivial⟩
  | step st _ ih =>
      rcases ih with ⟨d_rest, h_rest⟩
      cases st with
      | foldUnfold fu => exact ⟨.step (.foldUnfold fu) d_rest, ⟨trivial, h_rest⟩⟩
      | hEquiv f g w r heq => exact ⟨.step (.hEquiv f g w r heq) d_rest, ⟨trivial, h_rest⟩⟩
      | split f g w r => exact ⟨.step (.split f g w r) d_rest, ⟨trivial, h_rest⟩⟩
      | sum f g w r =>
          exact ⟨(wpcZ_split_simulates_sum_step H f g w r).append d_rest,
            WPCZDeriv.isSplitOnly_append (wpcZ_split_simulates_sum_step_isSplitOnly H f g w r) h_rest⟩

/-- Fundamental `sum`-only Fermat normalization identity: for EVERY `p ∈ Fq[σ]`,
`p^{q-1} * (p - p^{q-1}) ≡_H p - p^{q-1}` and `p^{q-1} * (p^{q-1} - 1) ≡_H 0`. -/
theorem hEquiv_pow_q1_mul_sub {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) :
    HEquiv H (p ^ (Fintype.card Fq - 1) * (p - p ^ (Fintype.card Fq - 1)))
      (p - p ^ (Fintype.card Fq - 1)) ∧
    HEquiv H (p ^ (Fintype.card Fq - 1) * (p ^ (Fintype.card Fq - 1) - 1)) 0 := by
  refine ⟨fun α _ => ?_, fun α _ => ?_⟩
  · simp only [map_mul, map_sub, map_pow]
    rw [pow_card_sub_one_indicator (MvPolynomial.eval α p)]
    split_ifs with hp <;> simp [hp]
  · simp only [map_mul, map_sub, map_pow, map_one, map_zero]
    rw [pow_card_sub_one_indicator (MvPolynomial.eval α p)]
    split_ifs <;> simp

/-- **1-`sum` Fermat Indicator Normalization (`wpcZ_sum_pow_q1_to_self`):**
Over EVERY finite field `Fq`, `[p^{q-1}, w] ⊢_{sum} [p, w]` using `1` `sum` step on
`[p^{q-1}, w]` and `[p - p^{q-1}, w]`. -/
def wpcZ_sum_pow_q1_to_self {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨p ^ (Fintype.card Fq - 1), w⟩ :: rest) (⟨p, w⟩ :: rest) := by
  let pq := p ^ (Fintype.card Fq - 1)
  let d := p - pq
  have hsum_eq : HEquiv H (pq + d) p := fun α _ => by dsimp only [pq, d]; simp
  have hprod_eq := (hEquiv_pow_q1_mul_sub H p).1
  have hthird_eq := (hEquiv_pow_q1_mul_sub H p).2
  have hthird_full : HEquiv H (pq * ((pq + d) ^ (Fintype.card Fq - 1) - 1)) 0 := by
    intro α hα
    have hs : MvPolynomial.eval α (pq + d) = MvPolynomial.eval α p := hsum_eq α hα
    simp only [map_mul, map_sub, map_pow, map_one]
    rw [hs]
    simpa [pq, map_mul, map_sub, map_pow, map_one] using hthird_eq α hα
  let d_intro := wpcZ_intro_cancel_pair H d w (⟨pq, w⟩ :: rest)
  have hp1 : (⟨d, w⟩ :: ⟨d, -w⟩ :: ⟨pq, w⟩ :: rest).Perm
      (⟨pq, w⟩ :: ⟨d, w⟩ :: ⟨d, -w⟩ :: rest) := by
    refine (List.Perm.cons _ (List.Perm.swap _ _ rest)).trans (List.Perm.swap _ _ _)
  let T3 := pq * ((pq + d) ^ (Fintype.card Fq - 1) - 1)
  have hp_mid : (⟨d, w⟩ :: ⟨p, w⟩ :: ⟨T3, w⟩ :: ⟨d, -w⟩ :: rest).Perm
      (⟨T3, w⟩ :: ⟨d, w⟩ :: ⟨d, -w⟩ :: ⟨p, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d_sum : WPCZDeriv H (⟨pq, w⟩ :: ⟨d, w⟩ :: ⟨d, -w⟩ :: rest)
      (⟨0, w⟩ :: ⟨d, w⟩ :: ⟨d, -w⟩ :: ⟨p, w⟩ :: rest) :=
    .step (.sum pq d w (⟨d, -w⟩ :: rest))
      (.step (.hEquiv (pq + d) p w _ hsum_eq)
        (.step (.foldUnfold (.perm (List.Perm.swap _ _ _)))
          (.step (.hEquiv (pq * d) d w _ hprod_eq)
            (.step (.foldUnfold (.perm hp_mid))
              (.step (.hEquiv T3 0 w _ hthird_full)
                (.refl _))))))
  let d_clean : WPCZDeriv H (⟨0, w⟩ :: ⟨d, w⟩ :: ⟨d, -w⟩ :: ⟨p, w⟩ :: rest)
      (⟨p, w⟩ :: rest) :=
    .step (.foldUnfold (.zeroPolyFold w _))
      (wpcZ_elim_cancel_pair H d w (⟨p, w⟩ :: rest))
  exact d_intro.append ((wpcZ_perm H hp1).append (d_sum.append d_clean))

/-- `wpcZ_sum_pow_q1_to_self` is strictly `IsSumOnly`. -/
theorem wpcZ_sum_pow_q1_to_self_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_sum_pow_q1_to_self H p w rest).IsSumOnly := by
  dsimp only [wpcZ_sum_pow_q1_to_self]
  refine WPCZDeriv.isSumOnly_append (wpcZ_intro_cancel_pair_flags H _ _ _).1 ?_
  refine WPCZDeriv.isSumOnly_append (wpcZ_perm_flags H _).1 ?_
  refine WPCZDeriv.isSumOnly_append
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  exact ⟨trivial, (wpcZ_elim_cancel_pair_flags H _ _ _).1⟩

/-- Reverse 1-`sum` Fermat Indicator Normalization: `[p, w] ⊢_{sum} [p^{q-1}, w]` by running
`wpcZ_sum_pow_q1_to_self` at weight `-w`. -/
def wpcZ_sum_self_to_pow_q1 {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨p, w⟩ :: rest) (⟨p ^ (Fintype.card Fq - 1), w⟩ :: rest) := by
  let pq := p ^ (Fintype.card Fq - 1)
  let d_in := wpcZ_intro_cancel_pair H pq w (⟨p, w⟩ :: rest)
  have hp1 : (⟨pq, w⟩ :: ⟨pq, -w⟩ :: ⟨p, w⟩ :: rest).Perm
      (⟨pq, -w⟩ :: ⟨p, w⟩ :: ⟨pq, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d_mid := wpcZ_sum_pow_q1_to_self H p (-w) (⟨p, w⟩ :: ⟨pq, w⟩ :: rest)
  have hp2 : (⟨p, -w⟩ :: ⟨p, w⟩ :: ⟨pq, w⟩ :: rest).Perm
      (⟨p, w⟩ :: ⟨p, -w⟩ :: ⟨pq, w⟩ :: rest) := List.Perm.swap _ _ _
  let d_out := wpcZ_elim_cancel_pair H p w (⟨pq, w⟩ :: rest)
  exact d_in.append ((wpcZ_perm H hp1).append (d_mid.append ((wpcZ_perm H hp2).append d_out)))

/-- `wpcZ_sum_self_to_pow_q1` is strictly `IsSumOnly`. -/
theorem wpcZ_sum_self_to_pow_q1_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_sum_self_to_pow_q1 H p w rest).IsSumOnly := by
  dsimp only [wpcZ_sum_self_to_pow_q1]
  refine WPCZDeriv.isSumOnly_append (wpcZ_intro_cancel_pair_flags H _ _ _).1 ?_
  refine WPCZDeriv.isSumOnly_append (wpcZ_perm_flags H _).1 ?_
  refine WPCZDeriv.isSumOnly_append (wpcZ_sum_pow_q1_to_self_isSumOnly H p (-w) _) ?_
  refine WPCZDeriv.isSumOnly_append (wpcZ_perm_flags H _).1 ?_
  exact (wpcZ_elim_cancel_pair_flags H _ _ _).1

/-- **2-`sum` Support-Preserving Conversion (`wpcZ_sum_same_support`):**
Whenever `A^{q-1} ≡_H B^{q-1}` over a finite field `Fq` (i.e. `A` and `B` have the exact same
zeros on `HCompat H`), `[A, w] ⊢_{sum} [B, w]` in `2` `sum` steps (`IsSumOnly`). -/
def wpcZ_sum_same_support {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {A B : MvPolynomial σ Fq}
    (hsupp : HEquiv H (A ^ (Fintype.card Fq - 1)) (B ^ (Fintype.card Fq - 1)))
    (w : Int) (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨A, w⟩ :: rest) (⟨B, w⟩ :: rest) :=
  (wpcZ_sum_self_to_pow_q1 H A w rest).append
    ((WPCZDeriv.step (.hEquiv _ _ w rest hsupp) (.refl _)).append
      (wpcZ_sum_pow_q1_to_self H B w rest))

/-- `wpcZ_sum_same_support` is strictly `IsSumOnly`. -/
theorem wpcZ_sum_same_support_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {A B : MvPolynomial σ Fq}
    (hsupp : HEquiv H (A ^ (Fintype.card Fq - 1)) (B ^ (Fintype.card Fq - 1)))
    (w : Int) (rest : List (WPoly Fq σ)) :
    (wpcZ_sum_same_support hsupp w rest).IsSumOnly := by
  dsimp only [wpcZ_sum_same_support]
  refine WPCZDeriv.isSumOnly_append (wpcZ_sum_self_to_pow_q1_isSumOnly H A w rest) ?_
  exact WPCZDeriv.isSumOnly_append ⟨trivial, trivial⟩ (wpcZ_sum_pow_q1_to_self_isSumOnly H B w rest)

/-- **All-`F_q` Simulation of `split` by `sum` (`wpcZ_sum_simulates_split_step`):**
Over EVERY finite field `Fq`, `[f, w] ⊢ [fg, w], [f(g^{q-1} - 1), w]` is derived using **only
`5` `sum` steps** (`IsSumOnly`): `1` disjoint `sum` splitting `[f, w]` into `[f g^{q-1}, w]` and
`[f(1 - g^{q-1}), w]`, plus two 2-`sum` support-preserving conversions! -/
def wpcZ_sum_simulates_split_step {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (H : Set (MvPolynomial σ Fq)) (f g : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨f, w⟩ :: rest)
      (⟨f * g, w⟩ :: ⟨f * (g ^ (Fintype.card Fq - 1) - 1), w⟩ :: rest) := by
  let q1 := Fintype.card Fq - 1
  let P := f * g ^ q1
  let Q := f * (1 - g ^ q1)
  let B1 := f * g
  let B2 := f * (g ^ q1 - 1)
  have hdisj : HEquiv H (P * Q) 0 := by
    intro α _
    dsimp only [P, Q, q1]
    simp only [map_mul, map_sub, map_one, map_pow, map_zero]
    rw [pow_card_sub_one_indicator (MvPolynomial.eval α g)]
    split_ifs <;> ring
  have hPQ_add : HEquiv H (P + Q) f := fun α _ => by
    dsimp only [P, Q]; simp only [map_add, map_mul, map_sub, map_one]; ring
  have hsupp1 : HEquiv H (P ^ q1) (B1 ^ q1) := by
    intro α _
    dsimp only [P, B1, q1]
    rw [map_pow, map_pow,
      pow_card_sub_one_indicator (MvPolynomial.eval α (f * g ^ (Fintype.card Fq - 1))),
      pow_card_sub_one_indicator (MvPolynomial.eval α (f * g))]
    simp only [map_mul, map_pow, pow_card_sub_one_indicator (MvPolynomial.eval α g)]
    by_cases hf : MvPolynomial.eval α f = 0 <;> by_cases hg : MvPolynomial.eval α g = 0
    · simp [hf, hg]
    · simp [hf]
    · simp [hg]
    · simp [hf, hg, mul_ne_zero hf hg]
  have hsupp2 : HEquiv H (Q ^ q1) (B2 ^ q1) := by
    intro α _
    dsimp only [Q, B2, q1]
    rw [map_pow, map_pow,
      pow_card_sub_one_indicator (MvPolynomial.eval α (f * (1 - g ^ (Fintype.card Fq - 1)))),
      pow_card_sub_one_indicator (MvPolynomial.eval α (f * (g ^ (Fintype.card Fq - 1) - 1)))]
    simp only [map_mul, map_sub, map_one, map_pow, pow_card_sub_one_indicator (MvPolynomial.eval α g)]
    by_cases hf : MvPolynomial.eval α f = 0 <;> by_cases hg : MvPolynomial.eval α g = 0
    · simp [hf, hg]
    · simp [hf]
    · simp [hf, hg]
    · simp [hg]
  -- Introduce [P, w], [P, -w] and [Q, w], [Q, -w], then merge [P, -w], [Q, -w] -> [f, -w]
  let d_in := (wpcZ_intro_cancel_pair H P w (⟨f, w⟩ :: rest)).append
      (wpcZ_intro_cancel_pair H Q w (⟨P, w⟩ :: ⟨P, -w⟩ :: ⟨f, w⟩ :: rest))
  have hp1 : (⟨Q, w⟩ :: ⟨Q, -w⟩ :: ⟨P, w⟩ :: ⟨P, -w⟩ :: ⟨f, w⟩ :: rest).Perm
      (⟨P, -w⟩ :: ⟨Q, -w⟩ :: ⟨f, w⟩ :: ⟨P, w⟩ :: ⟨Q, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d_merge : WPCZDeriv H
      (⟨P, -w⟩ :: ⟨Q, -w⟩ :: ⟨f, w⟩ :: ⟨P, w⟩ :: ⟨Q, w⟩ :: rest)
      (⟨P, w⟩ :: ⟨Q, w⟩ :: rest) :=
    (wpcZ_disjoint_sum hdisj (-w) _).append
      ((WPCZDeriv.step (.hEquiv (P + Q) f (-w) _ hPQ_add) (.refl _)).append
        ((wpcZ_perm H (List.Perm.swap _ _ _)).append
          (wpcZ_elim_cancel_pair H f w (⟨P, w⟩ :: ⟨Q, w⟩ :: rest))))
  let d_conv1 := wpcZ_sum_same_support hsupp1 w (⟨Q, w⟩ :: rest)
  have hp2 : (⟨B1, w⟩ :: ⟨Q, w⟩ :: rest).Perm (⟨Q, w⟩ :: ⟨B1, w⟩ :: rest) :=
    List.Perm.swap _ _ rest
  let d_conv2 := wpcZ_sum_same_support hsupp2 w (⟨B1, w⟩ :: rest)
  have hp3 : (⟨B2, w⟩ :: ⟨B1, w⟩ :: rest).Perm (⟨B1, w⟩ :: ⟨B2, w⟩ :: rest) :=
    List.Perm.swap _ _ rest
  exact d_in.append ((wpcZ_perm H hp1).append (d_merge.append
    (d_conv1.append ((wpcZ_perm H hp2).append (d_conv2.append (wpcZ_perm H hp3))))))

/-- `wpcZ_sum_simulates_split_step` uses zero `split` steps (`IsSumOnly`). -/
theorem wpcZ_sum_simulates_split_step_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (H : Set (MvPolynomial σ Fq)) (f g : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_sum_simulates_split_step H f g w rest).IsSumOnly := by
  dsimp only [wpcZ_sum_simulates_split_step]
  refine WPCZDeriv.isSumOnly_append
    (WPCZDeriv.isSumOnly_append (wpcZ_intro_cancel_pair_flags H _ _ _).1
      (wpcZ_intro_cancel_pair_flags H _ _ _).1) ?_
  refine WPCZDeriv.isSumOnly_append (wpcZ_perm_flags H _).1 ?_
  refine WPCZDeriv.isSumOnly_append ?_ ?_
  · refine WPCZDeriv.isSumOnly_append (wpcZ_disjoint_sum_isSumOnly _ (-w) _) ?_
    refine WPCZDeriv.isSumOnly_append ⟨trivial, trivial⟩ ?_
    exact WPCZDeriv.isSumOnly_append (wpcZ_perm_flags H _).1
      (wpcZ_elim_cancel_pair_flags H _ _ _).1
  · refine WPCZDeriv.isSumOnly_append (wpcZ_sum_same_support_isSumOnly _ w _) ?_
    refine WPCZDeriv.isSumOnly_append (wpcZ_perm_flags H _).1 ?_
    exact WPCZDeriv.isSumOnly_append (wpcZ_sum_same_support_isSumOnly _ w _)
      (wpcZ_perm_flags H _).1

/-- **Redundancy of `split` in `wPC_{F_q, Z}` (`wpcZ_sumOnly_simulates_full`):**
Over EVERY finite field `Fq`, every `wPC_{F_q, Z}` derivation compiles to a `split`-free
(`IsSumOnly`) `wPC_{F_q, Z}` derivation with the exact same initial and final multisets. -/
def wpcZ_sumOnly_simulates_full {Fq σ : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)}
    (d : WPCZDeriv H L₀ L₁) :
    { d' : WPCZDeriv H L₀ L₁ // d'.IsSumOnly } := by
  induction d with
  | refl L => exact ⟨.refl L, trivial⟩
  | step st _ ih =>
      rcases ih with ⟨d_rest, h_rest⟩
      cases st with
      | foldUnfold fu => exact ⟨.step (.foldUnfold fu) d_rest, ⟨trivial, h_rest⟩⟩
      | hEquiv f g w r heq => exact ⟨.step (.hEquiv f g w r heq) d_rest, ⟨trivial, h_rest⟩⟩
      | sum f g w r => exact ⟨.step (.sum f g w r) d_rest, ⟨trivial, h_rest⟩⟩
      | split f g w r =>
          exact ⟨(wpcZ_sum_simulates_split_step H f g w r).append d_rest,
            WPCZDeriv.isSumOnly_append (wpcZ_sum_simulates_split_step_isSumOnly H f g w r) h_rest⟩

/-! ## Section 4: `Example 3.4` / `Figure 2` (`K_4` Max-Cut `[1, 2]` Derivation in `wPC_{F_2, N}`) -/

/-- Over `ZMod 2`, the third output `f * ((f + g) ^ 1 - 1)` of `sum` is `H`-equivalent to `f * g`
for every hard set `H`, so `sum` + `hEquiv` + `fold` yields the 2-output Section 3 rule
`[f, w], [g, w] ⊢ [f + g, w], [f * g, 2 * w]` in `wPC_{ZMod 2, N}`. -/
def wpcN_f2_sum2 {σ : Type} (H : Set (MvPolynomial σ (ZMod 2)))
    (f g : MvPolynomial σ (ZMod 2)) {w : Int} (hw : 0 ≤ w)
    {rest : List (WPoly (ZMod 2) σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv H (⟨f, w⟩ :: ⟨g, w⟩ :: rest) (⟨f + g, w⟩ :: ⟨f * g, 2 * w⟩ :: rest) := by
  have hcard : Fintype.card (ZMod 2) - 1 = 1 := by decide
  have heq_third : HEquiv H (f * ((f + g) ^ (Fintype.card (ZMod 2) - 1) - 1)) (f * g) := by
    intro α _
    rw [hcard, pow_one]
    simp only [map_mul, map_sub, map_add, map_one]
    generalize MvPolynomial.eval α f = a
    generalize MvPolynomial.eval α g = b
    revert a b
    decide
  have h2w : 0 ≤ w + w := by omega
  have h2w_eq : w + w = 2 * w := by omega
  have hL0 : AllNonnegWeights (⟨f, w⟩ :: ⟨g, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  let T := f * ((f + g) ^ (Fintype.card (ZMod 2) - 1) - 1)
  have hL1 : AllNonnegWeights (⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨T, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw,
      (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩⟩
  have hp1 : (⟨f + g, w⟩ :: ⟨f * g, w⟩ :: ⟨T, w⟩ :: rest).Perm
      (⟨T, w⟩ :: ⟨f * g, w⟩ :: ⟨f + g, w⟩ :: rest) :=
    perm_by_count fun _ => by simp only [List.count_cons]; omega
  have hL2 : AllNonnegWeights (⟨T, w⟩ :: ⟨f * g, w⟩ :: ⟨f + g, w⟩ :: rest) := hL1.perm hp1
  have hL3 : AllNonnegWeights (⟨f * g, w⟩ :: ⟨f * g, w⟩ :: ⟨f + g, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw,
      (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩⟩
  have hL4 : AllNonnegWeights (⟨f * g, 2 * w⟩ :: ⟨f + g, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h2w_eq ▸ h2w, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hp2 : (⟨f * g, 2 * w⟩ :: ⟨f + g, w⟩ :: rest).Perm
      (⟨f + g, w⟩ :: ⟨f * g, 2 * w⟩ :: rest) := List.Perm.swap _ _ rest
  have hL5 : AllNonnegWeights (⟨f + g, w⟩ :: ⟨f * g, 2 * w⟩ :: rest) := hL4.perm hp2
  exact .step ⟨.sum f g w rest, hL0, hL1⟩
    (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
      (.step ⟨.hEquiv T (f * g) w _ heq_third, hL2, hL3⟩
        (.step ⟨.foldUnfold (h2w_eq ▸ FoldUnfoldStep.fold (f * g) w w _), hL3, hL4⟩
          (.step ⟨.foldUnfold (.perm hp2), hL4, hL5⟩
            (.refl _ hL5)))))

/-- Edge-uncut penalty polynomial `x_u + x_v + 1` over `ZMod 2` for `Example 2.3` / `Example 3.4`. -/
noncomputable def maxCutEdgePoly (u v : Fin 4) : MvPolynomial (Fin 4) (ZMod 2) :=
  MvPolynomial.X u + MvPolynomial.X v + 1

/-- The `6`-edge `K_4` Max-Cut weighted polynomial instance from `Example 3.4` (`Figure 2`):
`[x+y+1, 1], [x+z+1, 1], [x+t+1, 1], [y+z+1, 1], [y+t+1, 1], [z+t+1, 1]`. -/
noncomputable def k4MaxCutInstance : List (WPoly (ZMod 2) (Fin 4)) :=
  [⟨maxCutEdgePoly 0 1, 1⟩, ⟨maxCutEdgePoly 0 2, 1⟩, ⟨maxCutEdgePoly 0 3, 1⟩,
   ⟨maxCutEdgePoly 1 2, 1⟩, ⟨maxCutEdgePoly 1 3, 1⟩, ⟨maxCutEdgePoly 2 3, 1⟩]

/-- All weights in `k4MaxCutInstance` are non-negative (`= 1`). -/
theorem k4MaxCutInstance_nonneg : AllNonnegWeights k4MaxCutInstance := by
  dsimp only [k4MaxCutInstance]
  repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
  exact allNonnegWeights_nil

/-- **Explicit `Figure 2` `wPC_{F_2, N}` Derivation of `[1, 2]` for `K_4` Max-Cut (`Example 3.4`):**
Executes every line of `Figure 2` (`BBL23` p. 5:8) inside `wPC_{ZMod 2, N}` with `H = ∅`. -/
noncomputable def k4MaxCutWPCNProof :
    WPCNProofOf (∅ : Set (MvPolynomial (Fin 4) (ZMod 2))) k4MaxCutInstance ⟨1, 2⟩ := by
  let H0 : Set (MvPolynomial (Fin 4) (ZMod 2)) := ∅
  let A1 := maxCutEdgePoly 0 1
  let A2 := maxCutEdgePoly 0 2
  let A3 := maxCutEdgePoly 0 3
  let A4 := maxCutEdgePoly 1 2
  let A5 := maxCutEdgePoly 1 3
  let A6 := maxCutEdgePoly 2 3
  let ZT : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 2 + MvPolynomial.X 3
  let P_mid : MvPolynomial (Fin 4) (ZMod 2) :=
    MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3
  have heq_split2 : HEquiv H0 (A1 * (ZT ^ (Fintype.card (ZMod 2) - 1) - 1)) (A1 * A6) := by
    intro α _
    have hc : Fintype.card (ZMod 2) - 1 = 1 := by decide
    rw [hc, pow_one]
    dsimp only [A1, A6, ZT, maxCutEdgePoly]
    simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.eval_X]
    generalize α 0 = a0; generalize α 1 = a1; generalize α 2 = a2; generalize α 3 = a3
    revert a0 a1 a2 a3; decide
  have heq_A23 : HEquiv H0 (A2 + A3) ZT := by
    intro α _
    dsimp only [A2, A3, ZT, maxCutEdgePoly]
    simp only [map_add, map_one, MvPolynomial.eval_X]
    generalize α 0 = a0; generalize α 2 = a2; generalize α 3 = a3
    revert a0 a2 a3; decide
  have heq_A45 : HEquiv H0 (A4 + A5) ZT := by
    intro α _
    dsimp only [A4, A5, ZT, maxCutEdgePoly]
    simp only [map_add, map_one, MvPolynomial.eval_X]
    generalize α 1 = a1; generalize α 2 = a2; generalize α 3 = a3
    revert a1 a2 a3; decide
  have heq_ZT6_disj : HEquiv H0 (ZT * A6) 0 := by
    intro α _
    dsimp only [ZT, A6, maxCutEdgePoly]
    simp only [map_mul, map_add, map_one, map_zero, MvPolynomial.eval_X]
    generalize α 2 = a2; generalize α 3 = a3
    revert a2 a3; decide
  have heq_ZT6_add : HEquiv H0 (ZT + A6) 1 := by
    intro α _
    dsimp only [ZT, A6, maxCutEdgePoly]
    simp only [map_add, map_one, MvPolynomial.eval_X]
    generalize α 2 = a2; generalize α 3 = a3
    revert a2 a3; decide
  have heq_mid : HEquiv H0 (A1 * A6 + A2 * A3) P_mid := by
    intro α _
    dsimp only [A1, A2, A3, A6, P_mid, maxCutEdgePoly]
    simp only [map_add, map_mul, map_one, MvPolynomial.eval_X]
    generalize α 0 = a0; generalize α 1 = a1; generalize α 2 = a2; generalize α 3 = a3
    revert a0 a1 a2 a3; decide
  have heq_mid_disj : HEquiv H0 (P_mid * (A4 * A5)) 0 := by
    intro α _
    dsimp only [P_mid, A4, A5, maxCutEdgePoly]
    simp only [map_mul, map_add, map_one, map_zero, MvPolynomial.eval_X]
    generalize α 1 = a1; generalize α 2 = a2; generalize α 3 = a3
    revert a1 a2 a3; decide
  have heq_mid_add : HEquiv H0 (P_mid + A4 * A5) A6 := by
    intro α _
    dsimp only [P_mid, A4, A5, A6, maxCutEdgePoly]
    simp only [map_add, map_mul, map_one, MvPolynomial.eval_X]
    generalize α 1 = a1; generalize α 2 = a2; generalize α 3 = a3
    revert a1 a2 a3; decide
  -- Helper to lift a WPCNDeriv via front/back permutation
  let liftPerm {L₁ L₁' L₂ : List (WPoly (ZMod 2) (Fin 4))}
      (hp : L₁.Perm L₁') (h1 : AllNonnegWeights L₁)
      (d : WPCNDeriv H0 L₁' L₂) : WPCNDeriv H0 L₁ L₂ :=
    .step ⟨.foldUnfold (.perm hp), h1, h1.perm hp⟩ d
  -- Row 1 -> Row 2: split A1 on ZT, sum (A2, A3), sum (A4, A5)
  let R1 : List (WPoly (ZMod 2) (Fin 4)) := [⟨A2, 1⟩, ⟨A3, 1⟩, ⟨A4, 1⟩, ⟨A5, 1⟩, ⟨A6, 1⟩]
  have hR1 : AllNonnegWeights R1 := by
    dsimp only [R1]; repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
    exact allNonnegWeights_nil
  let d_splitA1 : WPCNDeriv H0 k4MaxCutInstance
      (⟨A1 * ZT, 1⟩ :: ⟨A1 * A6, 1⟩ :: R1) := by
    let T1 := A1 * (ZT ^ (Fintype.card (ZMod 2) - 1) - 1)
    have h1 : AllNonnegWeights (⟨A1 * ZT, 1⟩ :: ⟨T1, 1⟩ :: R1) :=
      (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hR1⟩⟩
    have hp : (⟨A1 * ZT, 1⟩ :: ⟨T1, 1⟩ :: R1).Perm (⟨T1, 1⟩ :: ⟨A1 * ZT, 1⟩ :: R1) :=
      List.Perm.swap _ _ R1
    have h2 := h1.perm hp
    have h3 : AllNonnegWeights (⟨A1 * A6, 1⟩ :: ⟨A1 * ZT, 1⟩ :: R1) :=
      (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hR1⟩⟩
    have hp' : (⟨A1 * A6, 1⟩ :: ⟨A1 * ZT, 1⟩ :: R1).Perm (⟨A1 * ZT, 1⟩ :: ⟨A1 * A6, 1⟩ :: R1) :=
      List.Perm.swap _ _ R1
    exact .step ⟨.split A1 ZT 1 R1, k4MaxCutInstance_nonneg, h1⟩
      (.step ⟨.foldUnfold (.perm hp), h1, h2⟩
        (.step ⟨.hEquiv T1 (A1 * A6) 1 _ heq_split2, h2, h3⟩
          (.step ⟨.foldUnfold (.perm hp'), h3, h3.perm hp'⟩
            (.refl _ (h3.perm hp')))))
  -- Sum (A2, A3) -> [ZT, 1], [A2*A3, 1], [A2*A3, 1]
  let C_after_A23 : List (WPoly (ZMod 2) (Fin 4)) :=
    [⟨A4, 1⟩, ⟨A5, 1⟩, ⟨A6, 1⟩, ⟨A1 * ZT, 1⟩, ⟨A1 * A6, 1⟩]
  have hC23 : AllNonnegWeights C_after_A23 := by
    dsimp only [C_after_A23]; repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
    exact allNonnegWeights_nil
  have hp_to_A23 : (⟨A1 * ZT, 1⟩ :: ⟨A1 * A6, 1⟩ :: R1).Perm
      (⟨A2, 1⟩ :: ⟨A3, 1⟩ :: C_after_A23) := by
    dsimp only [R1, C_after_A23]
    exact perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d_sum23 : WPCNDeriv H0 (⟨A2, 1⟩ :: ⟨A3, 1⟩ :: C_after_A23)
      (⟨ZT, 1⟩ :: ⟨A2 * A3, 1⟩ :: ⟨A2 * A3, 1⟩ :: C_after_A23) := by
    let ds := wpcN_f2_sum2 H0 A2 A3 (w := 1) (by decide) hC23
    have hmid := ds.rhs_nonneg
    have hmid' : AllNonnegWeights (⟨ZT, 1⟩ :: ⟨A2 * A3, 2 * 1⟩ :: C_after_A23) :=
      (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hC23⟩⟩
    have hp_unf : (⟨ZT, 1⟩ :: ⟨A2 * A3, 2 * 1⟩ :: C_after_A23).Perm
        (⟨A2 * A3, 1 + 1⟩ :: ⟨ZT, 1⟩ :: C_after_A23) := List.Perm.swap _ _ _
    have h_unf : AllNonnegWeights (⟨A2 * A3, 1⟩ :: ⟨A2 * A3, 1⟩ :: ⟨ZT, 1⟩ :: C_after_A23) :=
      (allNonnegWeights_cons _ _).mpr ⟨by decide,
        (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hC23⟩⟩⟩
    have hp_back : (⟨A2 * A3, 1⟩ :: ⟨A2 * A3, 1⟩ :: ⟨ZT, 1⟩ :: C_after_A23).Perm
        (⟨ZT, 1⟩ :: ⟨A2 * A3, 1⟩ :: ⟨A2 * A3, 1⟩ :: C_after_A23) :=
      perm_by_count fun _ => by simp only [List.count_cons]; omega
    exact ds.append (.step ⟨.hEquiv (A2 + A3) ZT 1 _ heq_A23, hmid, hmid'⟩
      (.step ⟨.foldUnfold (.perm hp_unf), hmid', hmid'.perm hp_unf⟩
        (.step ⟨.foldUnfold (.unfold (A2 * A3) 1 1 _), hmid'.perm hp_unf, h_unf⟩
          (.step ⟨.foldUnfold (.perm hp_back), h_unf, h_unf.perm hp_back⟩
            (.refl _ (h_unf.perm hp_back))))))
  -- Sum (A4, A5) -> [ZT, 1], [A4*A5, 1], [A4*A5, 1]
  let C_after_A45 : List (WPoly (ZMod 2) (Fin 4)) :=
    [⟨A6, 1⟩, ⟨ZT, 1⟩, ⟨A2 * A3, 1⟩, ⟨A2 * A3, 1⟩, ⟨A1 * ZT, 1⟩, ⟨A1 * A6, 1⟩]
  have hC45 : AllNonnegWeights C_after_A45 := by
    dsimp only [C_after_A45]; repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
    exact allNonnegWeights_nil
  have hp_to_A45 : (⟨ZT, 1⟩ :: ⟨A2 * A3, 1⟩ :: ⟨A2 * A3, 1⟩ :: C_after_A23).Perm
      (⟨A4, 1⟩ :: ⟨A5, 1⟩ :: C_after_A45) := by
    dsimp only [C_after_A23, C_after_A45]
    exact perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d_sum45 : WPCNDeriv H0 (⟨A4, 1⟩ :: ⟨A5, 1⟩ :: C_after_A45)
      (⟨ZT, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨A4 * A5, 1⟩ :: C_after_A45) := by
    let ds := wpcN_f2_sum2 H0 A4 A5 (w := 1) (by decide) hC45
    have hmid := ds.rhs_nonneg
    have hmid' : AllNonnegWeights (⟨ZT, 1⟩ :: ⟨A4 * A5, 2 * 1⟩ :: C_after_A45) :=
      (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hC45⟩⟩
    have hp_unf : (⟨ZT, 1⟩ :: ⟨A4 * A5, 2 * 1⟩ :: C_after_A45).Perm
        (⟨A4 * A5, 1 + 1⟩ :: ⟨ZT, 1⟩ :: C_after_A45) := List.Perm.swap _ _ _
    have h_unf : AllNonnegWeights (⟨A4 * A5, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨ZT, 1⟩ :: C_after_A45) :=
      (allNonnegWeights_cons _ _).mpr ⟨by decide,
        (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hC45⟩⟩⟩
    have hp_back : (⟨A4 * A5, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨ZT, 1⟩ :: C_after_A45).Perm
        (⟨ZT, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨A4 * A5, 1⟩ :: C_after_A45) :=
      perm_by_count fun _ => by simp only [List.count_cons]; omega
    exact ds.append (.step ⟨.hEquiv (A4 + A5) ZT 1 _ heq_A45, hmid, hmid'⟩
      (.step ⟨.foldUnfold (.perm hp_unf), hmid', hmid'.perm hp_unf⟩
        (.step ⟨.foldUnfold (.unfold (A4 * A5) 1 1 _), hmid'.perm hp_unf, h_unf⟩
          (.step ⟨.foldUnfold (.perm hp_back), h_unf, h_unf.perm hp_back⟩
            (.refl _ (h_unf.perm hp_back))))))
  -- Disjoint sum of [ZT, 1] and [A6, 1] -> [1, 1]
  let C_mid1 : List (WPoly (ZMod 2) (Fin 4)) :=
    [⟨A1 * A6, 1⟩, ⟨A2 * A3, 1⟩, ⟨A4 * A5, 1⟩, ⟨ZT, 1⟩,
     ⟨A1 * ZT, 1⟩, ⟨A2 * A3, 1⟩, ⟨A4 * A5, 1⟩]
  have hCmid1 : AllNonnegWeights C_mid1 := by
    dsimp only [C_mid1]; repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
    exact allNonnegWeights_nil
  have hp_to_ZT6 : (⟨ZT, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨A4 * A5, 1⟩ :: C_after_A45).Perm
      (⟨ZT, 1⟩ :: ⟨A6, 1⟩ :: C_mid1) := by
    dsimp only [C_after_A45, C_mid1]
    exact perm_by_count fun _ => by simp only [List.count_cons]; omega
  let d_zt6_raw := wpcN_disjoint_sum heq_ZT6_disj (w := 1) (by decide) hCmid1
  have h1_c1 : AllNonnegWeights (⟨1, 1⟩ :: C_mid1) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, hCmid1⟩
  let d_zt6 : WPCNDeriv H0 (⟨ZT, 1⟩ :: ⟨A6, 1⟩ :: C_mid1) (⟨1, 1⟩ :: C_mid1) :=
    d_zt6_raw.append (.step ⟨.hEquiv (ZT + A6) 1 1 C_mid1 heq_ZT6_add, d_zt6_raw.rhs_nonneg, h1_c1⟩
      (.refl _ h1_c1))
  -- Row 3 -> Row 4: sum [A1*A6, 1] and [A2*A3, 1] -> [P_mid, 1], [A1*A6*(A2*A3), 2]
  let C_mid2 : List (WPoly (ZMod 2) (Fin 4)) :=
    [⟨A4 * A5, 1⟩, ⟨ZT, 1⟩, ⟨1, 1⟩, ⟨A1 * ZT, 1⟩, ⟨A2 * A3, 1⟩, ⟨A4 * A5, 1⟩]
  have hCmid2 : AllNonnegWeights C_mid2 := by
    dsimp only [C_mid2]; repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
    exact allNonnegWeights_nil
  have hp_to_mid2 : (⟨1, 1⟩ :: C_mid1).Perm (⟨A1 * A6, 1⟩ :: ⟨A2 * A3, 1⟩ :: C_mid2) := by
    dsimp only [C_mid1, C_mid2]
    exact perm_by_count fun _ => by simp only [List.count_cons]; omega
  let ds_mid := wpcN_f2_sum2 H0 (A1 * A6) (A2 * A3) (w := 1) (by decide) hCmid2
  have hPmid_nn : AllNonnegWeights (⟨P_mid, 1⟩ :: ⟨(A1 * A6) * (A2 * A3), 2 * 1⟩ :: C_mid2) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hCmid2⟩⟩
  let d_mid : WPCNDeriv H0 (⟨A1 * A6, 1⟩ :: ⟨A2 * A3, 1⟩ :: C_mid2)
      (⟨P_mid, 1⟩ :: ⟨(A1 * A6) * (A2 * A3), 2 * 1⟩ :: C_mid2) :=
    ds_mid.append (.step ⟨.hEquiv _ P_mid 1 _ heq_mid, ds_mid.rhs_nonneg, hPmid_nn⟩
      (.refl _ hPmid_nn))
  -- Row 4 -> Row 5 -> Row 6: disjoint sum [P_mid, 1] and [A4*A5, 1] -> [A6, 1],
  -- then disjoint sum with [ZT, 1] -> [1, 1], fold [1, 2]!
  let C_fin : List (WPoly (ZMod 2) (Fin 4)) :=
    [⟨A1 * ZT, 1⟩, ⟨(A1 * A6) * (A2 * A3), 2⟩, ⟨A2 * A3, 1⟩, ⟨A4 * A5, 1⟩]
  have hCfin : AllNonnegWeights C_fin := by
    dsimp only [C_fin]; repeat' (rw [allNonnegWeights_cons]; refine ⟨by decide, ?_⟩)
    exact allNonnegWeights_nil
  have hp_to_mid3 : (⟨P_mid, 1⟩ :: ⟨(A1 * A6) * (A2 * A3), 2 * 1⟩ :: C_mid2).Perm
      (⟨P_mid, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨ZT, 1⟩ :: ⟨1, 1⟩ :: C_fin) := by
    have h21 : (2 : Int) * 1 = 2 := rfl
    rw [h21]
    dsimp only [C_mid2, C_fin]
    exact perm_by_count fun _ => by simp only [List.count_cons]; omega
  have htail3 : AllNonnegWeights (⟨ZT, 1⟩ :: ⟨1, 1⟩ :: C_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, (allNonnegWeights_cons _ _).mpr ⟨by decide, hCfin⟩⟩
  let ds_p45 := wpcN_disjoint_sum heq_mid_disj (w := 1) (by decide) htail3
  have hA6_nn : AllNonnegWeights (⟨A6, 1⟩ :: ⟨ZT, 1⟩ :: ⟨1, 1⟩ :: C_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, htail3⟩
  have hp_zt_first : (⟨A6, 1⟩ :: ⟨ZT, 1⟩ :: ⟨1, 1⟩ :: C_fin).Perm
      (⟨ZT, 1⟩ :: ⟨A6, 1⟩ :: ⟨1, 1⟩ :: C_fin) := List.Perm.swap _ _ _
  have htail4 : AllNonnegWeights (⟨1, 1⟩ :: C_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, hCfin⟩
  let ds_last := wpcN_disjoint_sum heq_ZT6_disj (w := 1) (by decide) htail4
  have h11_nn : AllNonnegWeights (⟨1, 1⟩ :: ⟨1, 1⟩ :: C_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, htail4⟩
  have h12_nn : AllNonnegWeights (⟨1, 2⟩ :: C_fin) :=
    (allNonnegWeights_cons _ _).mpr ⟨by decide, hCfin⟩
  let d_end : WPCNDeriv H0 (⟨P_mid, 1⟩ :: ⟨A4 * A5, 1⟩ :: ⟨ZT, 1⟩ :: ⟨1, 1⟩ :: C_fin)
      (⟨1, 2⟩ :: C_fin) :=
    ds_p45.append
      (.step ⟨.hEquiv _ A6 1 _ heq_mid_add, ds_p45.rhs_nonneg, hA6_nn⟩
        (.step ⟨.foldUnfold (.perm hp_zt_first), hA6_nn, hA6_nn.perm hp_zt_first⟩
          (ds_last.append
            (.step ⟨.hEquiv (ZT + A6) 1 1 _ heq_ZT6_add, ds_last.rhs_nonneg, h11_nn⟩
              (.step ⟨.foldUnfold (.fold 1 1 1 C_fin), h11_nn, h12_nn⟩
                (.refl _ h12_nn))))))
  let fullDeriv :=
    d_splitA1.append
      ((liftPerm hp_to_A23 d_splitA1.rhs_nonneg d_sum23).append
        ((liftPerm hp_to_A45 d_sum23.rhs_nonneg d_sum45).append
          ((liftPerm hp_to_ZT6 d_sum45.rhs_nonneg d_zt6).append
            ((liftPerm hp_to_mid2 h1_c1 d_mid).append
              (liftPerm hp_to_mid3 hPmid_nn d_end)))))
  exact ⟨C_fin, fullDeriv⟩

/-- **Exact `K_4` Max-Cut Certification (`k4MaxCut_costH_eq_two`):**
Combines `wpcN_sound_costH` applied to `k4MaxCutWPCNProof` (`2 ≤ costH`) with the explicit balanced
cut `α = (0, 0, 1, 1)` (`costAssignNat α = 2`, cutting `4` of the `6` edges) to prove
`costH ∅ k4MaxCutInstance = 2`. -/
theorem k4MaxCut_costH_eq_two :
    costH (∅ : Set (MvPolynomial (Fin 4) (ZMod 2))) k4MaxCutInstance = (2 : WithTop Nat) := by
  have hlb : (2 : WithTop Nat) ≤ costH ∅ k4MaxCutInstance :=
    wpcN_sound_costH (w := 2) k4MaxCutWPCNProof
  let α_cut : Fin 4 → ZMod 2 := fun i => if i.val < 2 then 0 else 1
  have hub_val : costAssignNat α_cut k4MaxCutInstance = 2 := by
    dsimp only [k4MaxCutInstance, costAssignNat, itemCostNat, maxCutEdgePoly, α_cut]
    simp only [map_add, map_one, MvPolynomial.eval_X]
    decide
  have hub : costH (∅ : Set (MvPolynomial (Fin 4) (ZMod 2))) k4MaxCutInstance ≤ (2 : WithTop Nat) := by
    calc costH (∅ : Set (MvPolynomial (Fin 4) (ZMod 2))) k4MaxCutInstance
        ≤ (costAssignNat α_cut k4MaxCutInstance : WithTop Nat) :=
          costH_le_costAssignNat k4MaxCutInstance (hCompat_empty α_cut)
      _ = (2 : WithTop Nat) := by rw [hub_val]; rfl
  exact le_antisymm hub hlb

/-! ## Section 5: Twin-Variable Boolean Encoding & Polynomial Simulation of `MaxRes` / `MaxResW` -/

/-- Standard Boolean hard constraints `H_bool = {x_i^2 - x_i : i ∈ σ}` over any ring `Fq`. -/
def H_bool (Fq : Type) [CommRing Fq] (σ : Type) : Set (MvPolynomial σ Fq) :=
  { p | ∃ i : σ, p = MvPolynomial.X i ^ 2 - MvPolynomial.X i }

/-- Over any field `Fq`, an assignment `α : σ → Fq` is `H_bool`-compatible iff `α i ∈ {0, 1}` for
every variable `i : σ`. -/
theorem hCompat_hBool_iff {Fq σ : Type} [Field Fq] (α : σ → Fq) :
    HCompat (H_bool Fq σ) α ↔ ∀ i : σ, α i = 0 ∨ α i = 1 := by
  constructor
  · intro h i
    have hi := h (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ⟨i, rfl⟩
    simp only [map_sub, map_pow, MvPolynomial.eval_X] at hi
    have hfac : α i * (α i - 1) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro h _ ⟨i, rfl⟩
    simp only [map_sub, map_pow, MvPolynomial.eval_X]
    rcases h i with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Twin variable space `TwinVar n := Fin n × Bool` (`(i, true)` = `x_i`, `(i, false)` = `x̄_i`). -/
abbrev TwinVar (n : Nat) : Type := Fin n × Bool

/-- Twin-variable Boolean hard constraints `H_twin = {v^2 - v} ∪ {x_i + x̄_i - 1 : i ∈ Fin n}`. -/
def H_twin (Fq : Type) [CommRing Fq] (n : Nat) : Set (MvPolynomial (TwinVar n) Fq) :=
  H_bool Fq (TwinVar n) ∪
    { p | ∃ i : Fin n, p = MvPolynomial.X (i, true) + MvPolynomial.X (i, false) - 1 }

/-- Canonical twin-variable assignment `twinAssign a : TwinVar n → Fq` induced by a Boolean
assignment `a : Assignment n` (`x_i ↦ a(i)`, `x̄_i ↦ 1 - a(i)`). -/
def twinAssign {Fq : Type} [CommRing Fq] {n : Nat} (a : Assignment n) : TwinVar n → Fq
  | (i, true) => if a i then 1 else 0
  | (i, false) => if a i then 0 else 1

/-- Every `twinAssign a` is `H_twin`-compatible. -/
theorem hCompat_twinAssign {Fq : Type} [CommRing Fq] {n : Nat} (a : Assignment n) :
    HCompat (H_twin Fq n) (twinAssign a) := by
  intro h hh
  rcases hh with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · rcases v with ⟨i, (_ | _)⟩ <;> simp only [map_sub, map_pow, MvPolynomial.eval_X, twinAssign] <;>
      cases a i <;> simp
  · simp only [map_sub, map_add, map_one, MvPolynomial.eval_X, twinAssign]
    cases a i <;> simp

/-- Over any field `Fq`, an assignment `α : TwinVar n → Fq` is `H_twin`-compatible iff `α = twinAssign a`
for a unique Boolean assignment `a : Assignment n`. -/
theorem hCompat_hTwin_iff {Fq : Type} [Field Fq] {n : Nat} (α : TwinVar n → Fq) :
    HCompat (H_twin Fq n) α ↔ ∃ a : Assignment n, α = twinAssign a := by
  constructor
  · intro h
    have hbool : HCompat (H_bool Fq (TwinVar n)) α := fun p hp => h p (Or.inl hp)
    have h01 := (hCompat_hBool_iff α).mp hbool
    classical
    let a : Assignment n := fun i => decide (α (i, true) = 1)
    refine ⟨a, funext fun ⟨i, b⟩ => ?_⟩
    have hsum := h (MvPolynomial.X (i, true) + MvPolynomial.X (i, false) - 1) (Or.inr ⟨i, rfl⟩)
    simp only [map_sub, map_add, map_one, MvPolynomial.eval_X] at hsum
    rcases h01 (i, true) with hx0 | hx1
    · have hne : (0 : Fq) ≠ 1 := zero_ne_one
      have hbar : α (i, false) = 1 := by linear_combination hsum - hx0
      cases b
      · simp [twinAssign, a, hx0, hne, hbar]
      · simp [twinAssign, a, hx0, hne]
    · have hbar : α (i, false) = 0 := by linear_combination hsum - hx1
      cases b
      · simp [twinAssign, a, hx1, hbar]
      · simp [twinAssign, a, hx1]
  · rintro ⟨a, rfl⟩
    exact hCompat_twinAssign a

/-- Twin-variable falsification monomial of a literal `l : Lit n` (`x̄_i` for positive `x_i`, `x_i`
for negative `¬x_i`, Section 2.2 of Bonacina–Bonet–Levy). -/
noncomputable def twinLitPoly {Fq : Type} [CommRing Fq] {n : Nat} (l : Lit n) :
    MvPolynomial (TwinVar n) Fq :=
  MvPolynomial.X (l.var, !l.sign)

/-- Twin-variable falsification monomial `M(C) = ∏_{l ∈ C} twinLitPoly l` of a clause `C : Clause n`. -/
noncomputable def twinClausePoly {Fq : Type} [CommRing Fq] {n : Nat} (c : Clause n) :
    MvPolynomial (TwinVar n) Fq :=
  (c.map (twinLitPoly (Fq := Fq))).prod

/-- Twin-variable weighted polynomial encoding of a `CNF n` formula (each clause given weight `1`). -/
noncomputable def twinEncodeCNF (Fq : Type) [CommRing Fq] {n : Nat} (F : CNF n) :
    List (WPoly Fq (TwinVar n)) :=
  F.map (fun c => ⟨twinClausePoly (Fq := Fq) c, 1⟩)

/-- Every clause in `twinEncodeCNF Fq F` has non-negative weight (`= 1`). -/
theorem twinEncodeCNF_nonneg (Fq : Type) [CommRing Fq] {n : Nat} (F : CNF n) :
    AllNonnegWeights (twinEncodeCNF Fq F) := by
  dsimp only [twinEncodeCNF, AllNonnegWeights]
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact Int.zero_le_ofNat 1

/-- Evaluating `twinLitPoly l` at `twinAssign a` gives `0` if `l` is satisfied and `1` if `l` is
falsified. -/
@[simp] theorem eval_twinLitPoly {Fq : Type} [CommRing Fq] {n : Nat}
    (l : Lit n) (a : Assignment n) :
    MvPolynomial.eval (twinAssign (Fq := Fq) a) (twinLitPoly l) =
      if l.eval a then 0 else 1 := by
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp only [twinLitPoly, MvPolynomial.eval_X, twinAssign, Lit.eval, Bool.not_false, Bool.not_true] <;>
    (rcases Bool.eq_false_or_eq_true (a v) with hav | hav <;> simp [hav])

/-- `twinClausePoly` of the empty clause is `1`. -/
@[simp] theorem twinClausePoly_nil {Fq : Type} [CommRing Fq] {n : Nat} :
    twinClausePoly (Fq := Fq) ([] : Clause n) = 1 := rfl

/-- `twinClausePoly` of `l :: c` factors as `twinLitPoly l * twinClausePoly c`. -/
@[simp] theorem twinClausePoly_cons {Fq : Type} [CommRing Fq] {n : Nat}
    (l : Lit n) (c : Clause n) :
    twinClausePoly (Fq := Fq) (l :: c) = twinLitPoly l * twinClausePoly c := by
  simp [twinClausePoly]

/-- `twinClausePoly` maps clause concatenation to polynomial multiplication. -/
theorem twinClausePoly_append {Fq : Type} [CommRing Fq] {n : Nat} (c₁ c₂ : Clause n) :
    twinClausePoly (Fq := Fq) (c₁ ++ c₂) = twinClausePoly c₁ * twinClausePoly c₂ := by
  simp [twinClausePoly, List.map_append, List.prod_append]

/-- Evaluating `twinClausePoly c` at `twinAssign a` gives `0` if `c` is satisfied and `1` if `c` is
falsified (`(violClause c a : Fq)`). -/
@[simp] theorem eval_twinClausePoly {Fq : Type} [CommRing Fq] {n : Nat}
    (c : Clause n) (a : Assignment n) :
    MvPolynomial.eval (twinAssign (Fq := Fq) a) (twinClausePoly c) =
      if c.eval a then 0 else 1 := by
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      rw [twinClausePoly_cons, map_mul, eval_twinLitPoly, ih, Clause.eval_cons]
      cases Lit.eval l a <;> cases Clause.eval ls a <;> simp

/-- Exact agreement between `costAssignNat` on `twinEncodeCNF Fq F` and `MaxSATResolutionCore.violCount`:
`costAssignNat (twinAssign a) (twinEncodeCNF Fq F) = violCount F a` on every assignment `a`. -/
theorem costAssignNat_twinEncodeCNF {Fq : Type} [Field Fq] [DecidableEq Fq] {n : Nat}
    (F : CNF n) (a : Assignment n) :
    costAssignNat (twinAssign (Fq := Fq) a) (twinEncodeCNF Fq F) = violCount F a := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [twinEncodeCNF, List.map_cons] at ih ⊢
      rw [costAssignNat_cons, violCount_cons, ih]
      dsimp only [itemCostNat, violClause]
      rw [eval_twinClausePoly]
      cases Clause.eval c a <;> simp

/-- Two clauses with the same literal membership have `H_twin`-equivalent `twinClausePoly`s. -/
theorem hEquiv_twinClausePoly_of_mem_iff {Fq : Type} [Field Fq] {n : Nat}
    {c₁ c₂ : Clause n} (hmem : ∀ l : Lit n, l ∈ c₁ ↔ l ∈ c₂) :
    HEquiv (H_twin Fq n) (twinClausePoly c₁) (twinClausePoly c₂) := by
  intro α hα
  obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
  have hv := violClause_congr_mem hmem a
  dsimp only [violClause] at hv
  rw [eval_twinClausePoly, eval_twinClausePoly]
  cases hc1 : Clause.eval c₁ a <;> cases hc2 : Clause.eval c₂ a <;> simp_all

/-- Any tautologous clause `c` (`IsTautClause c = true`) has `twinClausePoly c ≡_{H_twin} 0`. -/
theorem hEquiv_twinClausePoly_zero_of_taut {Fq : Type} [Field Fq] {n : Nat}
    {c : Clause n} (ht : IsTautClause c = true) :
    HEquiv (H_twin Fq n) (twinClausePoly c) 0 := by
  intro α hα
  obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
  obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff c).mp ht
  have hev : Clause.eval c a = true := by
    cases hle : Lit.eval l a
    · refine (Clause.eval_eq_true_iff c a).mpr ⟨negLit l, hnl, ?_⟩
      rw [lit_eval_negLit, hle]; rfl
    · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩
  simp [eval_twinClausePoly, hev]

/-- Over any finite field `Fq`, scaling `[c • f, w]` by any nonzero scalar `c⁻¹` (`c ≠ 0`) via
`1` `split` step + `zeroPolyFold` yields `[f, w]` inside `wPC_{F_q, N}` (`2` steps). -/
def wpcN_unscale_nonzero {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) {c : Fq} (hc : c ≠ 0)
    (f : MvPolynomial σ Fq) {w : Int} (hw : 0 ≤ w)
    {rest : List (WPoly Fq σ)} (hrest : AllNonnegWeights rest) :
    WPCNDeriv H (⟨MvPolynomial.C c * f, w⟩ :: rest) (⟨f, w⟩ :: rest) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hpow1 : (c⁻¹) ^ (Fintype.card Fq - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one c⁻¹ hcinv
  have hmul_eq : (MvPolynomial.C c * f) * MvPolynomial.C c⁻¹ = f := by
    calc (MvPolynomial.C c * f) * MvPolynomial.C c⁻¹
        = MvPolynomial.C (c * c⁻¹) * f := by rw [map_mul]; ring
      _ = f := by rw [mul_inv_cancel₀ hc, map_one, one_mul]
  have hcomp_eq : (MvPolynomial.C c * f) *
      (MvPolynomial.C c⁻¹ ^ (Fintype.card Fq - 1) - 1) = 0 := by
    rw [← map_pow, hpow1, map_one, sub_self, mul_zero]
  have hL0 : AllNonnegWeights (⟨MvPolynomial.C c * f, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩
  have hL1 : AllNonnegWeights (⟨f, w⟩ :: ⟨0, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩⟩
  have hp : (⟨f, w⟩ :: ⟨0, w⟩ :: rest).Perm (⟨0, w⟩ :: ⟨f, w⟩ :: rest) :=
    List.Perm.swap _ _ rest
  have hL2 := hL1.perm hp
  have hL3 : AllNonnegWeights (⟨f, w⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨hw, hrest⟩
  have hrhs_eq : (⟨(MvPolynomial.C c * f) * MvPolynomial.C c⁻¹, w⟩ ::
      ⟨(MvPolynomial.C c * f) * (MvPolynomial.C c⁻¹ ^ (Fintype.card Fq - 1) - 1), w⟩ :: rest) =
      (⟨f, w⟩ :: ⟨0, w⟩ :: rest) := by
    rw [hmul_eq, hcomp_eq]
  have hst : WPCZStep H (⟨MvPolynomial.C c * f, w⟩ :: rest) (⟨f, w⟩ :: ⟨0, w⟩ :: rest) :=
    hrhs_eq ▸ WPCZStep.split (H := H) (MvPolynomial.C c * f) (MvPolynomial.C c⁻¹) w rest
  exact .step ⟨hst, hL0, hL1⟩
    (.step ⟨.foldUnfold (.perm hp), hL1, hL2⟩
      (.step ⟨.foldUnfold (.zeroPolyFold w _), hL2, hL3⟩
        (.refl _ hL3)))

/-- **Single-Literal `wPC_{F_q, N}` Twin Split (`wpcN_split_twinLit`):**
Splits `[M(base), 1]` along literal `l : Lit n` into `[M(base ++ [negLit l]), 1]` and
`[M(base ++ [l]), 1]` in `6` steps of `wPC_{F_q, N}` over ANY finite field `Fq`. -/
def wpcN_split_twinLit {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : Clause n) (l : Lit n)
    {rest : List (WPoly Fq (TwinVar n))} (hrest : AllNonnegWeights rest) :
    WPCNDeriv (H_twin Fq n)
      (⟨twinClausePoly base, 1⟩ :: rest)
      (⟨twinClausePoly (base ++ [negLit l]), 1⟩ :: ⟨twinClausePoly (base ++ [l]), 1⟩ :: rest) := by
  let H := H_twin Fq n
  let P := twinClausePoly (Fq := Fq) base
  let zl := twinLitPoly (Fq := Fq) l
  let znl := twinLitPoly (Fq := Fq) (negLit l)
  have h1 : (0 : Int) ≤ 1 := by decide
  have hP_l : twinClausePoly (Fq := Fq) (base ++ [l]) = P * zl := by
    simp [P, zl, twinClausePoly_append, twinClausePoly]
  have hP_nl : twinClausePoly (Fq := Fq) (base ++ [negLit l]) = P * znl := by
    simp [P, znl, twinClausePoly_append, twinClausePoly]
  have heq_comp : HEquiv H (P * (zl ^ (Fintype.card Fq - 1) - 1))
      (MvPolynomial.C (-1 : Fq) * (P * znl)) := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    dsimp only [P, zl, znl]
    simp only [map_mul, map_sub, map_pow, map_one, map_neg, eval_twinClausePoly,
      eval_twinLitPoly, lit_eval_negLit]
    cases Clause.eval base a <;> cases Lit.eval l a
    · simp [FiniteField.pow_card_sub_one_eq_one (1 : Fq) one_ne_zero]
    · simp [zero_pow_card_sub_one Fq]
    · simp
    · simp
  have heq_nl : HEquiv H (P * znl) (twinClausePoly (base ++ [negLit l])) :=
    hP_nl ▸ HEquiv.refl H _
  have heq_l : HEquiv H (P * zl) (twinClausePoly (base ++ [l])) :=
    hP_l ▸ HEquiv.refl H _
  have hL0 : AllNonnegWeights (⟨P, 1⟩ :: rest) := (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩
  let T := P * (zl ^ (Fintype.card Fq - 1) - 1)
  have hL1 : AllNonnegWeights (⟨P * zl, 1⟩ :: ⟨T, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hp1 : (⟨P * zl, 1⟩ :: ⟨T, 1⟩ :: rest).Perm (⟨T, 1⟩ :: ⟨P * zl, 1⟩ :: rest) :=
    List.Perm.swap _ _ rest
  have hL2 := hL1.perm hp1
  have hL3 : AllNonnegWeights (⟨MvPolynomial.C (-1 : Fq) * (P * znl), 1⟩ :: ⟨P * zl, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hneg1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let d_unsc := wpcN_unscale_nonzero H hneg1 (P * znl) h1
      ((allNonnegWeights_cons (⟨P * zl, 1⟩ : WPoly Fq (TwinVar n)) rest).mpr ⟨h1, hrest⟩)
  have hL4 : AllNonnegWeights (⟨twinClausePoly (base ++ [negLit l]), 1⟩ :: ⟨P * zl, 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hp2 : (⟨twinClausePoly (base ++ [negLit l]), 1⟩ :: ⟨P * zl, 1⟩ :: rest).Perm
      (⟨P * zl, 1⟩ :: ⟨twinClausePoly (base ++ [negLit l]), 1⟩ :: rest) :=
    List.Perm.swap _ _ rest
  have hL5 := hL4.perm hp2
  have hL6 : AllNonnegWeights
      (⟨twinClausePoly (base ++ [l]), 1⟩ :: ⟨twinClausePoly (base ++ [negLit l]), 1⟩ :: rest) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, hrest⟩⟩
  have hp3 : (⟨twinClausePoly (base ++ [l]), 1⟩ ::
      ⟨twinClausePoly (base ++ [negLit l]), 1⟩ :: rest).Perm
      (⟨twinClausePoly (base ++ [negLit l]), 1⟩ ::
        ⟨twinClausePoly (base ++ [l]), 1⟩ :: rest) := List.Perm.swap _ _ rest
  have hL7 := hL6.perm hp3
  exact (WPCNDeriv.step ⟨.split P zl 1 rest, hL0, hL1⟩
    (.step ⟨.foldUnfold (.perm hp1), hL1, hL2⟩
      (.step ⟨.hEquiv T _ 1 _ heq_comp, hL2, hL3⟩ d_unsc))).append
    (WPCNDeriv.step ⟨.hEquiv _ _ 1 _ heq_nl, d_unsc.rhs_nonneg, hL4⟩
      (.step ⟨.foldUnfold (.perm hp2), hL4, hL5⟩
        (.step ⟨.hEquiv _ _ 1 _ heq_l, hL5, hL6⟩
          (.step ⟨.foldUnfold (.perm hp3), hL6, hL7⟩ (.refl _ hL7)))))

/-- Step count of `wpcN_split_twinLit` is `10`. -/
@[simp] theorem wpcN_split_twinLit_size {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : Clause n) (l : Lit n)
    {rest : List (WPoly Fq (TwinVar n))} (hrest : AllNonnegWeights rest) :
    (wpcN_split_twinLit base l hrest).size = 10 := by
  dsimp [wpcN_split_twinLit, wpcN_unscale_nonzero, WPCNDeriv.append, WPCNDeriv.size]

/-- Transport the initial multiset of a `WPCNDeriv` along a definitional or propositional equality. -/
def WPCNDeriv.castLeft {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) (d : WPCNDeriv H L₀ L₁) : WPCNDeriv H L₀' L₁ :=
  h ▸ d

/-- `WPCNDeriv.castLeft` preserves step count identically. -/
@[simp] theorem WPCNDeriv.size_castLeft {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) (d : WPCNDeriv H L₀ L₁) : (d.castLeft h).size = d.size := by
  cases h; rfl

/-- Transport the final multiset of a `WPCNDeriv` along a definitional or propositional equality. -/
def WPCNDeriv.castRight {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') (d : WPCNDeriv H L₀ L₁) : WPCNDeriv H L₀ L₁' :=
  h ▸ d

/-- `WPCNDeriv.castRight` preserves step count identically. -/
@[simp] theorem WPCNDeriv.size_castRight {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') (d : WPCNDeriv H L₀ L₁) : (d.castRight h).size = d.size := by
  cases h; rfl

/-- **Telescoping `weakenChain` Simulation in `wPC_{F_q, N}` (`wpcN_weakenChain_deriv`):**
Derives `twinEncodeCNF Fq (weakenChain base ls) ++ [⟨twinClausePoly (base ++ ls), 1⟩]` from
`[⟨twinClausePoly base, 1⟩]` in `≤ 12 * ls.length` steps of `wPC_{F_q, N}`. -/
def wpcN_weakenChain_deriv {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : Clause n) (ls : List (Lit n)) :
    { d : WPCNDeriv (H_twin Fq n)
        [⟨twinClausePoly base, 1⟩]
        (twinEncodeCNF Fq (weakenChain base ls) ++ [⟨twinClausePoly (base ++ ls), 1⟩]) //
      d.size ≤ 12 * ls.length } := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction ls generalizing base with
  | nil =>
      have hnn : AllNonnegWeights ([⟨twinClausePoly (Fq := Fq) base, 1⟩] : List (WPoly Fq (TwinVar n))) :=
        (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
      have heq_rhs : (twinEncodeCNF Fq (weakenChain base []) ++
          ([⟨twinClausePoly (Fq := Fq) (base ++ []), 1⟩] : List (WPoly Fq (TwinVar n)))) =
          [⟨twinClausePoly (Fq := Fq) base, 1⟩] := by
        simp [weakenChain, twinEncodeCNF]
      refine ⟨(WPCNDeriv.refl (H := H_twin Fq n) [⟨twinClausePoly base, 1⟩] hnn).castRight
        heq_rhs.symm, ?_⟩
      rw [WPCNDeriv.size_castRight]
      simp [WPCNDeriv.size]
  | cons l rest ih =>
      obtain ⟨d_sub, hsz_sub⟩ := ih (base ++ [l])
      let d1 := wpcN_split_twinLit (Fq := Fq) base l allNonnegWeights_nil
      let headItem : WPoly Fq (TwinVar n) := ⟨twinClausePoly (base ++ [negLit l]), 1⟩
      let posItem : WPoly Fq (TwinVar n) := ⟨twinClausePoly (base ++ [l]), 1⟩
      have hhead_nn : AllNonnegWeights [headItem] :=
        (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
      have hp1 : [headItem, posItem].Perm ([posItem] ++ [headItem]) :=
        List.Perm.swap _ _ []
      let d_ctx := d_sub.addContext [headItem] hhead_nn
      have hassoc : base ++ l :: rest = (base ++ [l]) ++ rest := by simp [List.append_assoc]
      let endSub : WPoly Fq (TwinVar n) := ⟨twinClausePoly ((base ++ [l]) ++ rest), 1⟩
      let endFull : WPoly Fq (TwinVar n) := ⟨twinClausePoly (base ++ l :: rest), 1⟩
      have hend_eq : endFull = endSub := by dsimp only [endFull, endSub]; rw [hassoc]
      have hp2 : (twinEncodeCNF Fq (weakenChain (base ++ [l]) rest) ++ [endSub] ++ [headItem]).Perm
          (twinEncodeCNF Fq (weakenChain base (l :: rest)) ++ [endFull]) := by
        rw [hend_eq]
        simp only [weakenChain, twinEncodeCNF, List.map_cons, headItem]
        exact perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hnn1 := d1.rhs_nonneg
      have hnn2 := d_ctx.rhs_nonneg
      let d_tot : WPCNDeriv (H_twin Fq n) [⟨twinClausePoly base, 1⟩]
          (twinEncodeCNF Fq (weakenChain base (l :: rest)) ++ [endFull]) :=
        d1.append
          ((WPCNDeriv.step ⟨.foldUnfold (.perm hp1), hnn1, hnn1.perm hp1⟩
              (.refl _ (hnn1.perm hp1))).append
            (d_ctx.append
              (WPCNDeriv.step ⟨.foldUnfold (.perm hp2), hnn2, hnn2.perm hp2⟩
                (.refl _ (hnn2.perm hp2)))))
      refine ⟨d_tot, ?_⟩
      dsimp only [d_tot, d_ctx, d1]
      simp only [WPCNDeriv.size_append, wpcN_split_twinLit_size, WPCNDeriv.size,
        WPCNDeriv.size_addContext, List.length_cons]
      omega

/-- Deduplicating literals and dropping tautologies on a list of clauses `cs` compiles to a
`wPC_{F_q, N}` derivation of size `≤ 4 * cs.length`. -/
def wpcN_dropTauts_dedup_deriv {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (cs : CNF n) :
    { d : WPCNDeriv (H_twin Fq n)
        (twinEncodeCNF Fq cs)
        (twinEncodeCNF Fq (dropTauts (cs.map dedupLits))) //
      d.size ≤ 4 * cs.length } := by
  have h1 : (0 : Int) ≤ 1 := Int.zero_le_ofNat 1
  induction cs with
  | nil =>
      exact ⟨WPCNDeriv.refl (H := H_twin Fq n) [] allNonnegWeights_nil, Nat.le_refl 0⟩
  | cons c rest ih =>
      obtain ⟨d_rest, hsz_rest⟩ := ih
      let p_c : WPoly Fq (TwinVar n) := ⟨twinClausePoly c, 1⟩
      have hp_c : AllNonnegWeights [p_c] :=
        (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
      have hrest_nn := twinEncodeCNF_nonneg Fq rest
      have hout_nn := twinEncodeCNF_nonneg Fq (dropTauts (rest.map dedupLits))
      have hp_f : (p_c :: twinEncodeCNF Fq rest).Perm (twinEncodeCNF Fq rest ++ [p_c]) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_tail := d_rest.addContext [p_c] hp_c
      have hp_b : (twinEncodeCNF Fq (dropTauts (rest.map dedupLits)) ++ [p_c]).Perm
          (p_c :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hnn0 : AllNonnegWeights (p_c :: twinEncodeCNF Fq rest) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, hrest_nn⟩
      have hnn_mid : AllNonnegWeights (p_c :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
        (allNonnegWeights_cons _ _).mpr ⟨h1, hout_nn⟩
      let d_pre : WPCNDeriv (H_twin Fq n) (p_c :: twinEncodeCNF Fq rest)
          (p_c :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
        (WPCNDeriv.step ⟨.foldUnfold (.perm hp_f), hnn0, hnn0.perm hp_f⟩ d_tail).append
          (WPCNDeriv.step ⟨.foldUnfold (.perm hp_b), d_tail.rhs_nonneg, hnn_mid⟩
            (WPCNDeriv.refl (H := H_twin Fq n) _ hnn_mid))
      have hcons_eq : twinEncodeCNF Fq (c :: rest) = p_c :: twinEncodeCNF Fq rest := by
        simp [twinEncodeCNF, p_c]
      cases ht : IsTautClause (dedupLits c) with
      | false =>
          let p_ded : WPoly Fq (TwinVar n) := ⟨twinClausePoly (dedupLits c), 1⟩
          have hdrop_eq : p_ded :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits)) =
              twinEncodeCNF Fq (dropTauts ((c :: rest).map dedupLits)) := by
            simp [dropTauts, twinEncodeCNF, ht, p_ded]
          have heq_ded : HEquiv (H_twin Fq n) (twinClausePoly c) (twinClausePoly (dedupLits c)) :=
            hEquiv_twinClausePoly_of_mem_iff fun _ => mem_dedupLits.symm
          have hnn_ded : AllNonnegWeights
              (p_ded :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, hout_nn⟩
          let d_keep : WPCNDeriv (H_twin Fq n)
              (p_c :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits)))
              (p_ded :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
            WPCNDeriv.step ⟨WPCZStep.hEquiv (H := H_twin Fq n) _ _ 1 _ heq_ded, hnn_mid, hnn_ded⟩
              (WPCNDeriv.refl (H := H_twin Fq n) _ hnn_ded)
          refine ⟨((d_pre.append d_keep).castLeft hcons_eq).castRight hdrop_eq, ?_⟩
          rw [WPCNDeriv.size_castRight, WPCNDeriv.size_castLeft]
          dsimp only [d_pre, d_keep, d_tail]
          simp only [WPCNDeriv.size_append, WPCNDeriv.size,
            WPCNDeriv.size_addContext, List.length_cons]
          omega
      | true =>
          have hdrop_eq : twinEncodeCNF Fq (dropTauts (rest.map dedupLits)) =
              twinEncodeCNF Fq (dropTauts ((c :: rest).map dedupLits)) := by
            simp [dropTauts, twinEncodeCNF, ht]
          have ht_c : IsTautClause c = true := by
            rw [← isTautClause_dedupLits]; exact ht
          have heq0 : HEquiv (H_twin Fq n) (twinClausePoly c) 0 :=
            hEquiv_twinClausePoly_zero_of_taut ht_c
          have hnn_z : AllNonnegWeights
              (⟨0, 1⟩ :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, hout_nn⟩
          let d_drop : WPCNDeriv (H_twin Fq n)
              (p_c :: twinEncodeCNF Fq (dropTauts (rest.map dedupLits)))
              (twinEncodeCNF Fq (dropTauts (rest.map dedupLits))) :=
            .step ⟨WPCZStep.hEquiv (H := H_twin Fq n) _ 0 1 _ heq0, hnn_mid, hnn_z⟩
              (.step ⟨.foldUnfold (.zeroPolyFold 1 _), hnn_z, hout_nn⟩
                (WPCNDeriv.refl (H := H_twin Fq n) _ hout_nn))
          refine ⟨((d_pre.append d_drop).castLeft hcons_eq).castRight hdrop_eq, ?_⟩
          rw [WPCNDeriv.size_castRight, WPCNDeriv.size_castLeft]
          dsimp only [d_pre, d_drop, d_tail]
          simp only [WPCNDeriv.size_append, WPCNDeriv.size,
            WPCNDeriv.size_addContext, List.length_cons]
          omega

/-- **Single-Step `MaxResStep` Polynomial Simulation in `wPC_{F_q, N}` (`wpcN_simulates_maxResStep`):**
Simulates any `st : MaxResStep F F'` in `≤ 32 * n + 32` steps of `wPC_{F_q, N}` over EVERY finite
field `Fq`. -/
def wpcN_simulates_maxResStep {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {F F' : CNF n} (st : MaxResStep F F') :
    { d : WPCNDeriv (H_twin Fq n) (twinEncodeCNF Fq F) (twinEncodeCNF Fq F') //
      d.size ≤ 32 * n + 32 } := by
  let H := H_twin Fq n
  let A := clauseWithoutVar st.pivot st.c₁
  let B := clauseWithoutVar st.pivot st.c₂
  let R := removeFirst st.c₂ (removeFirst st.c₁ F)
  have h1 : (0 : Int) ≤ 1 := by decide
  have hpF : F.Perm (st.c₁ :: st.c₂ :: R) :=
    (perm_cons_removeFirst st.c₁_mem).trans (List.Perm.cons st.c₁ (perm_cons_removeFirst st.c₂_mem))
  have hpF_enc : (twinEncodeCNF Fq F).Perm
      ([⟨twinClausePoly st.c₁, 1⟩, ⟨twinClausePoly st.c₂, 1⟩] ++ twinEncodeCNF Fq R) := by
    simpa [twinEncodeCNF] using hpF.map (fun c => (⟨twinClausePoly (Fq := Fq) c, 1⟩ : WPoly Fq (TwinVar n)))
  -- Clause literal-set equivalences c₁ ≡ v :: A and c₂ ≡ ¬v :: B
  have heq_c1 : HEquiv H (twinClausePoly st.c₁) (twinClausePoly (⟨st.pivot, true⟩ :: A)) := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    have hv := violClause_eq_pivot_cons st.nontaut₁ st.pos_mem a
    dsimp only [violClause] at hv
    rw [eval_twinClausePoly, eval_twinClausePoly]
    cases hc1 : Clause.eval st.c₁ a <;> cases hc2 : Clause.eval (⟨st.pivot, true⟩ :: A) a
    · rfl
    · rw [hc1, hc2] at hv; cases hv
    · rw [hc1, hc2] at hv; cases hv
    · rfl
  have heq_c2 : HEquiv H (twinClausePoly st.c₂) (twinClausePoly (⟨st.pivot, false⟩ :: B)) := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    have hv := violClause_eq_pivot_cons st.nontaut₂ st.neg_mem a
    dsimp only [violClause] at hv
    rw [eval_twinClausePoly, eval_twinClausePoly]
    cases hc1 : Clause.eval st.c₂ a <;> cases hc2 : Clause.eval (⟨st.pivot, false⟩ :: B) a
    · rfl
    · rw [hc1, hc2] at hv; cases hv
    · rw [hc1, hc2] at hv; cases hv
    · rfl
  -- Length bounds |A| ≤ n and |B| ≤ n (since A, B are Nodup on variables!)
  have hA_len : A.length ≤ n := by
    have hA_nt : IsTautClause A = false := by
      cases h : IsTautClause A with
      | false => rfl
      | true =>
          obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff A).mp h
          have ht : IsTautClause st.c₁ = true :=
            (isTautClause_eq_true_iff st.c₁).mpr ⟨u, ((mem_clauseWithoutVar_iff _ _ _).mp hu).1,
              ((mem_clauseWithoutVar_iff _ _ _).mp hnu).1⟩
          rw [st.nontaut₁] at ht; cases ht
    have hnd : (A.map Lit.var).Nodup := by
      -- Every variable appears at most once because A is Nodup and non-tautologous
      have hndA := nodup_clauseWithoutVar st.pivot st.c₁
      rw [List.nodup_map_iff_inj_on hndA]
      intro x hx y hy hxy
      rcases x with ⟨vx, sx⟩; rcases y with ⟨vy, sy⟩
      dsimp only at hxy; subst hxy
      cases sx <;> cases sy
      · rfl
      · exfalso
        have ht : IsTautClause A = true :=
          (isTautClause_eq_true_iff A).mpr ⟨⟨vx, false⟩, hx, by simpa [negLit] using hy⟩
        rw [hA_nt] at ht; cases ht
      · exfalso
        have ht : IsTautClause A = true :=
          (isTautClause_eq_true_iff A).mpr ⟨⟨vx, true⟩, hx, by simpa [negLit] using hy⟩
        rw [hA_nt] at ht; cases ht
      · rfl
    have hle := nodup_length_le_of_subset (A.map Lit.var) (List.finRange n) hnd
      (fun v _ => List.mem_finRange v)
    simpa using hle
  have hB_len : B.length ≤ n := by
    have hB_nt : IsTautClause B = false := by
      cases h : IsTautClause B with
      | false => rfl
      | true =>
          obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff B).mp h
          have ht : IsTautClause st.c₂ = true :=
            (isTautClause_eq_true_iff st.c₂).mpr ⟨u, ((mem_clauseWithoutVar_iff _ _ _).mp hu).1,
              ((mem_clauseWithoutVar_iff _ _ _).mp hnu).1⟩
          rw [st.nontaut₂] at ht; cases ht
    have hnd : (B.map Lit.var).Nodup := by
      have hndB := nodup_clauseWithoutVar st.pivot st.c₂
      rw [List.nodup_map_iff_inj_on hndB]
      intro x hx y hy hxy
      rcases x with ⟨vx, sx⟩; rcases y with ⟨vy, sy⟩
      dsimp only at hxy; subst hxy
      cases sx <;> cases sy
      · rfl
      · exfalso
        have ht : IsTautClause B = true :=
          (isTautClause_eq_true_iff B).mpr ⟨⟨vx, false⟩, hx, by simpa [negLit] using hy⟩
        rw [hB_nt] at ht; cases ht
      · exfalso
        have ht : IsTautClause B = true :=
          (isTautClause_eq_true_iff B).mpr ⟨⟨vx, true⟩, hx, by simpa [negLit] using hy⟩
        rw [hB_nt] at ht; cases ht
      · rfl
    have hle := nodup_length_le_of_subset (B.map Lit.var) (List.finRange n) hnd
      (fun v _ => List.mem_finRange v)
    simpa using hle
  -- Local two-clause core derivation [c₁, c₂] ⊢ twinEncodeCNF (maxResOutputs pivot A B)
  obtain ⟨d_wB, hsz_wB⟩ := wpcN_weakenChain_deriv (Fq := Fq) (⟨st.pivot, true⟩ :: A) B
  obtain ⟨d_wA, hsz_wA⟩ := wpcN_weakenChain_deriv (Fq := Fq) (⟨st.pivot, false⟩ :: B) A
  let W_B := weakenChain (⟨st.pivot, true⟩ :: A) B
  let W_A := weakenChain (⟨st.pivot, false⟩ :: B) A
  let P1 := twinClausePoly (Fq := Fq) ((⟨st.pivot, true⟩ :: A) ++ B)
  let P2 := twinClausePoly (Fq := Fq) ((⟨st.pivot, false⟩ :: B) ++ A)
  have hdisj_res : HEquiv H (P1 * P2) 0 := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    dsimp only [P1, P2]
    simp only [map_mul, map_zero, eval_twinClausePoly, List.cons_append, Clause.eval_cons,
      clause_eval_append, Lit.eval]
    cases a st.pivot <;> cases Clause.eval A a <;> cases Clause.eval B a <;> simp
  have hadd_res : HEquiv H (P1 + P2) (twinClausePoly (A ++ B)) := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    dsimp only [P1, P2]
    simp only [map_add, eval_twinClausePoly, List.cons_append, Clause.eval_cons,
      clause_eval_append, Lit.eval]
    cases a st.pivot <;> cases Clause.eval A a <;> cases Clause.eval B a <;> simp
  -- Assemble core derivation on [c₁, c₂]
  let w_c1 : WPoly Fq (TwinVar n) := ⟨twinClausePoly st.c₁, 1⟩
  let w_c2 : WPoly Fq (TwinVar n) := ⟨twinClausePoly st.c₂, 1⟩
  let w_pA : WPoly Fq (TwinVar n) := ⟨twinClausePoly (⟨st.pivot, true⟩ :: A), 1⟩
  let w_nB : WPoly Fq (TwinVar n) := ⟨twinClausePoly (⟨st.pivot, false⟩ :: B), 1⟩
  let w_P1 : WPoly Fq (TwinVar n) := ⟨P1, 1⟩
  let w_P2 : WPoly Fq (TwinVar n) := ⟨P2, 1⟩
  have hc12_nn : AllNonnegWeights [w_c1, w_c2] :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
  have hpiv1_nn : AllNonnegWeights [w_pA, w_c2] :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
  have hpiv12_nn : AllNonnegWeights [w_nB, w_pA] :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
  let d_norm12 : WPCNDeriv H [w_c1, w_c2] ([w_pA] ++ [w_nB]) :=
    .step ⟨.hEquiv _ _ 1 _ heq_c1, hc12_nn, hpiv1_nn⟩
      (.step ⟨.foldUnfold (.perm (List.Perm.swap _ _ [])), hpiv1_nn,
          hpiv1_nn.perm (List.Perm.swap _ _ [])⟩
        (.step ⟨.hEquiv _ _ 1 _ heq_c2, hpiv1_nn.perm (List.Perm.swap _ _ []), hpiv12_nn⟩
          (.step ⟨.foldUnfold (.perm (List.Perm.swap _ _ [])), hpiv12_nn,
              hpiv12_nn.perm (List.Perm.swap _ _ [])⟩
            (.refl _ (hpiv12_nn.perm (List.Perm.swap _ _ []))))))
  let d_runB := d_wB.addContext [w_nB]
      ((allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩)
  have hp_swapA : ((twinEncodeCNF Fq W_B ++ [w_P1]) ++ [w_nB]).Perm
      ([w_nB] ++ (twinEncodeCNF Fq W_B ++ [w_P1])) :=
    perm_by_count fun x => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  let d_runA := d_wA.addContext (twinEncodeCNF Fq W_B ++ [w_P1]) d_wB.rhs_nonneg
  have hp_gather : ((twinEncodeCNF Fq W_A ++ [w_P2]) ++
      (twinEncodeCNF Fq W_B ++ [w_P1])).Perm
      (w_P1 :: w_P2 :: (twinEncodeCNF Fq W_B ++ twinEncodeCNF Fq W_A)) :=
    perm_by_count fun x => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hWB_WA_nn : AllNonnegWeights (twinEncodeCNF Fq W_B ++ twinEncodeCNF Fq W_A) :=
    (allNonnegWeights_append _ _).mpr ⟨twinEncodeCNF_nonneg Fq W_B, twinEncodeCNF_nonneg Fq W_A⟩
  let d_res_sum := wpcN_disjoint_sum hdisj_res h1 hWB_WA_nn
  let rawList : CNF n := (A ++ B) :: W_B ++ W_A
  have hraw_eq : (⟨twinClausePoly (A ++ B), 1⟩ ::
      (twinEncodeCNF Fq W_B ++ twinEncodeCNF Fq W_A)) = twinEncodeCNF Fq rawList := by
    simp [rawList, twinEncodeCNF, List.map_append]
  have hraw_nn : AllNonnegWeights (twinEncodeCNF Fq rawList) := twinEncodeCNF_nonneg Fq rawList
  obtain ⟨d_clean, hsz_clean⟩ := wpcN_dropTauts_dedup_deriv (Fq := Fq) rawList
  let d_clean' : WPCNDeriv H (twinEncodeCNF Fq rawList)
      (twinEncodeCNF Fq (maxResOutputs st.pivot A B)) := d_clean
  have hclean'_sz : d_clean'.size ≤ 4 * rawList.length := hsz_clean
  have hraw_len : rawList.length = 1 + B.length + A.length := by
    have hlenChain : ∀ (bs : Clause n) (ls : List (Lit n)), (weakenChain bs ls).length = ls.length := by
      intro bs ls; induction ls generalizing bs with
      | nil => rfl
      | cons l rs ih => simp [weakenChain, ih]
    simp only [rawList, W_B, W_A, List.cons_append, List.length_cons, List.length_append, hlenChain]
    omega
  let d_core : WPCNDeriv H
      [⟨twinClausePoly st.c₁, 1⟩, ⟨twinClausePoly st.c₂, 1⟩]
      (twinEncodeCNF Fq (maxResOutputs st.pivot A B)) :=
    d_norm12.append
      (d_runB.append
        ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_swapA), d_runB.rhs_nonneg,
            d_runB.rhs_nonneg.perm hp_swapA⟩ (.refl _ (d_runB.rhs_nonneg.perm hp_swapA))).append
          (d_runA.append
            ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_gather), d_runA.rhs_nonneg,
                d_runA.rhs_nonneg.perm hp_gather⟩ (.refl _ (d_runA.rhs_nonneg.perm hp_gather))).append
              (d_res_sum.append
                ((WPCNDeriv.step ⟨.hEquiv _ _ 1 _ hadd_res, d_res_sum.rhs_nonneg,
                    hraw_eq ▸ hraw_nn⟩ (.refl _ (hraw_eq ▸ hraw_nn))).append
                  (d_clean'.castLeft hraw_eq)))))))
  -- Lift d_core across context twinEncodeCNF Fq R and apply initial/final permutations!
  let d_lifted := d_core.addContext (twinEncodeCNF Fq R) (twinEncodeCNF_nonneg Fq R)
  have hpF'_enc : (twinEncodeCNF Fq (maxResOutputs st.pivot A B) ++ twinEncodeCNF Fq R).Perm
      (twinEncodeCNF Fq F') := by
    have hmap := st.next_perm.symm.map (fun c => (⟨twinClausePoly (Fq := Fq) c, 1⟩ : WPoly Fq (TwinVar n)))
    simpa [twinEncodeCNF, List.map_append, A, B, R] using hmap
  have hF_nn := twinEncodeCNF_nonneg Fq F
  have hF'_nn := twinEncodeCNF_nonneg Fq F'
  let d_full : WPCNDeriv H (twinEncodeCNF Fq F) (twinEncodeCNF Fq F') :=
    (WPCNDeriv.step ⟨.foldUnfold (.perm hpF_enc), hF_nn, d_lifted.lhs_nonneg⟩ d_lifted).append
      (WPCNDeriv.step ⟨.foldUnfold (.perm hpF'_enc), d_lifted.rhs_nonneg, hF'_nn⟩ (.refl _ hF'_nn))
  refine ⟨d_full, ?_⟩
  have hcore_sz : d_core.size ≤ 32 * n + 30 := by
    dsimp only [d_core, d_norm12, d_runB, d_runA, d_res_sum]
    simp only [WPCNDeriv.size_append, WPCNDeriv.size_addContext, WPCNDeriv.size_castLeft,
      wpcN_disjoint_sum_size, WPCNDeriv.size]
    omega
  dsimp only [d_full, d_lifted]
  simp only [WPCNDeriv.size_append, WPCNDeriv.size_addContext, WPCNDeriv.size]
  omega

/-- **Multi-Step Polynomial Simulation of `MaxResDeriv` by `wPC_{F_q, N}`
(`wpcN_simulates_maxResDeriv`):**
Compiles any `s`-step `MaxResDeriv F₀ F₁` into a `WPCNDeriv` of size `≤ (32 * n + 32) * s` over
every finite field `Fq`. -/
def wpcN_simulates_maxResDeriv {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {F₀ F₁ : CNF n} (d : MaxResDeriv F₀ F₁) :
    { d' : WPCNDeriv (H_twin Fq n) (twinEncodeCNF Fq F₀) (twinEncodeCNF Fq F₁) //
      d'.size ≤ (32 * n + 32) * d.size } := by
  induction d with
  | refl F =>
      exact ⟨.refl _ (twinEncodeCNF_nonneg Fq F), by simp [WPCNDeriv.size, MaxResDeriv.size]⟩
  | step st rest ih =>
      obtain ⟨d_st, hsz_st⟩ := wpcN_simulates_maxResStep (Fq := Fq) st
      obtain ⟨d_rest, hsz_rest⟩ := ih
      refine ⟨d_st.append d_rest, ?_⟩
      simp only [WPCNDeriv.size_append, MaxResDeriv.size, Nat.mul_add, Nat.mul_one]
      omega

/-- **Polynomial Simulation of `MaxResRefutation` by `wPC_{F_q, N}`
(`wpcN_simulates_maxResRefutation`):**
Compiles any `π : MaxResRefutation F` into a `WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩`
of size `≤ (32 * n + 32) * π.size + 1` over every finite field `Fq`. -/
def wpcN_simulates_maxResRefutation {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {F : CNF n} (π : MaxResRefutation F) :
    { π' : WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩ //
      π'.size ≤ (32 * n + 32) * π.size + 1 } := by
  obtain ⟨d_main, hsz_main⟩ := wpcN_simulates_maxResDeriv (Fq := Fq) π.deriv
  have hp : π.final.Perm (([] : Clause n) :: removeFirst ([] : Clause n) π.final) :=
    perm_cons_removeFirst π.has_empty
  have hp_enc : (twinEncodeCNF Fq π.final).Perm
      ((⟨1, 1⟩ : WPoly Fq (TwinVar n)) ::
        twinEncodeCNF Fq (removeFirst ([] : Clause n) π.final)) := by
    simpa [twinEncodeCNF] using
      hp.map (fun c => (⟨twinClausePoly (Fq := Fq) c, 1⟩ : WPoly Fq (TwinVar n)))
  have hfin_nn := d_main.rhs_nonneg
  let d_tot : WPCNDeriv (H_twin Fq n) (twinEncodeCNF Fq F)
      (⟨1, 1⟩ :: twinEncodeCNF Fq (removeFirst ([] : Clause n) π.final)) :=
    d_main.append
      (WPCNDeriv.step ⟨.foldUnfold (.perm hp_enc), hfin_nn, hfin_nn.perm hp_enc⟩
        (.refl _ (hfin_nn.perm hp_enc)))
  refine ⟨⟨twinEncodeCNF Fq (removeFirst ([] : Clause n) π.final), d_tot⟩, ?_⟩
  simp only [WPCNProofOf.size, d_tot, WPCNDeriv.size_append, WPCNDeriv.size, MaxResRefutation.size]
  omega

/-- **Single-Step `SplitWeakenStep` Simulation in `wPC_{F_q, N}` (`wpcN_simulates_splitWeakenStep`):**
Simulates any `st : SplitWeakenStep F F'` in `≤ 24` steps of `wPC_{F_q, N}`. -/
def wpcN_simulates_splitWeakenStep {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {F F' : CNF n} (st : SplitWeakenStep F F') :
    { d : WPCNDeriv (H_twin Fq n) (twinEncodeCNF Fq F) (twinEncodeCNF Fq F') //
      d.size ≤ 24 } := by
  let H := H_twin Fq n
  let R := removeFirst st.clause F
  have h1 : (0 : Int) ≤ 1 := by decide
  have hpF : (twinEncodeCNF Fq F).Perm
      ((⟨twinClausePoly st.clause, 1⟩ : WPoly Fq (TwinVar n)) :: twinEncodeCNF Fq R) := by
    simpa [twinEncodeCNF] using
      (perm_cons_removeFirst st.clause_mem).map
        (fun c => (⟨twinClausePoly (Fq := Fq) c, 1⟩ : WPoly Fq (TwinVar n)))
  let d_sp := wpcN_split_twinLit (Fq := Fq) st.clause ⟨st.pivot, true⟩ allNonnegWeights_nil
  have heq_pos : HEquiv H (twinClausePoly (st.clause ++ [⟨st.pivot, true⟩]))
      (twinClausePoly (⟨st.pivot, true⟩ :: st.clause)) :=
    hEquiv_twinClausePoly_of_mem_iff fun l => by simp [List.mem_append, or_comm]
  have heq_neg : HEquiv H (twinClausePoly (st.clause ++ [negLit ⟨st.pivot, true⟩]))
      (twinClausePoly (⟨st.pivot, false⟩ :: st.clause)) :=
    hEquiv_twinClausePoly_of_mem_iff fun l => by simp [negLit, List.mem_append, or_comm]
  let rawPair : CNF n := [⟨st.pivot, true⟩ :: st.clause, ⟨st.pivot, false⟩ :: st.clause]
  obtain ⟨d_clean, hsz_clean⟩ := wpcN_dropTauts_dedup_deriv (Fq := Fq) rawPair
  let d_clean' : WPCNDeriv H (twinEncodeCNF Fq rawPair)
      (twinEncodeCNF Fq (splitWeakenOutputs st.pivot st.clause)) := d_clean
  have hclean'_sz : d_clean'.size ≤ 8 := by
    have hraw_len : rawPair.length = 2 := rfl
    rw [hraw_len] at hsz_clean
    exact hsz_clean
  have hsp_nn := d_sp.rhs_nonneg
  have hmid1_nn : AllNonnegWeights
      ([⟨twinClausePoly (⟨st.pivot, false⟩ :: st.clause), 1⟩,
        ⟨twinClausePoly (st.clause ++ [⟨st.pivot, true⟩]), 1⟩] : List (WPoly Fq (TwinVar n))) :=
    (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
  have hraw_nn : AllNonnegWeights (twinEncodeCNF Fq rawPair) := twinEncodeCNF_nonneg Fq rawPair
  have hraw_pair_eq : ([⟨twinClausePoly (⟨st.pivot, true⟩ :: st.clause), 1⟩,
      ⟨twinClausePoly (⟨st.pivot, false⟩ :: st.clause), 1⟩] : List (WPoly Fq (TwinVar n))) =
      twinEncodeCNF Fq rawPair := by
    simp [rawPair, twinEncodeCNF]
  let d_core : WPCNDeriv H [⟨twinClausePoly st.clause, 1⟩]
      (twinEncodeCNF Fq (splitWeakenOutputs st.pivot st.clause)) :=
    d_sp.append
      (WPCNDeriv.step ⟨.hEquiv _ _ 1 _ heq_neg, hsp_nn, hmid1_nn⟩
        (.step ⟨.foldUnfold (.perm (List.Perm.swap _ _ [])), hmid1_nn,
            hmid1_nn.perm (List.Perm.swap _ _ [])⟩
          (.step ⟨.hEquiv _ _ 1 _ heq_pos, hmid1_nn.perm (List.Perm.swap _ _ []),
              hraw_pair_eq ▸ hraw_nn⟩
            (d_clean'.castLeft hraw_pair_eq))))
  let d_lifted := d_core.addContext (twinEncodeCNF Fq R) (twinEncodeCNF_nonneg Fq R)
  have hpF' : (twinEncodeCNF Fq (splitWeakenOutputs st.pivot st.clause) ++ twinEncodeCNF Fq R).Perm
      (twinEncodeCNF Fq F') := by
    simpa [twinEncodeCNF, List.map_append, R] using
      st.next_perm.symm.map (fun c => (⟨twinClausePoly (Fq := Fq) c, 1⟩ : WPoly Fq (TwinVar n)))
  let d_full : WPCNDeriv H (twinEncodeCNF Fq F) (twinEncodeCNF Fq F') :=
    (WPCNDeriv.step ⟨.foldUnfold (.perm hpF), twinEncodeCNF_nonneg Fq F, d_lifted.lhs_nonneg⟩ d_lifted).append
      (WPCNDeriv.step ⟨.foldUnfold (.perm hpF'), d_lifted.rhs_nonneg, twinEncodeCNF_nonneg Fq F'⟩
        (.refl _ (twinEncodeCNF_nonneg Fq F')))
  refine ⟨d_full, ?_⟩
  dsimp only [d_full, d_lifted, d_core, d_sp]
  simp only [WPCNDeriv.size_append, WPCNDeriv.size_addContext, WPCNDeriv.size_castLeft,
    wpcN_split_twinLit_size, WPCNDeriv.size]
  omega

/-- **Multi-Step Polynomial Simulation of `MaxResWDeriv` by `wPC_{F_q, N}`
(`wpcN_simulates_maxResWDeriv`):**
Compiles any `s`-step `MaxResWDeriv F₀ F₁` into a `WPCNDeriv` of size `≤ (32 * n + 32) * s` over
every finite field `Fq`. -/
def wpcN_simulates_maxResWDeriv {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {F₀ F₁ : CNF n} (d : MaxResWDeriv F₀ F₁) :
    { d' : WPCNDeriv (H_twin Fq n) (twinEncodeCNF Fq F₀) (twinEncodeCNF Fq F₁) //
      d'.size ≤ (32 * n + 32) * d.size } := by
  induction d with
  | refl F =>
      exact ⟨.refl _ (twinEncodeCNF_nonneg Fq F), by simp [WPCNDeriv.size, MaxResWDeriv.size]⟩
  | step st rest ih =>
      obtain ⟨d_rest, hsz_rest⟩ := ih
      cases st with
      | res rst =>
          obtain ⟨d_st, hsz_st⟩ := wpcN_simulates_maxResStep (Fq := Fq) rst
          refine ⟨d_st.append d_rest, ?_⟩
          simp only [WPCNDeriv.size_append, MaxResWDeriv.size, Nat.mul_add, Nat.mul_one]
          omega
      | weaken wst =>
          obtain ⟨d_st, hsz_st⟩ := wpcN_simulates_splitWeakenStep (Fq := Fq) wst
          refine ⟨d_st.append d_rest, ?_⟩
          simp only [WPCNDeriv.size_append, MaxResWDeriv.size, Nat.mul_add, Nat.mul_one]
          omega

/-- **Polynomial Simulation of `MaxResWRefutation` by `wPC_{F_q, N}`
(`wpcN_simulates_maxResWRefutation`):**
Compiles any `π : MaxResWRefutation F` into a `WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩`
of size `≤ (32 * n + 32) * π.size + 1` over every finite field `Fq`. -/
def wpcN_simulates_maxResWRefutation {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {F : CNF n} (π : MaxResWRefutation F) :
    { π' : WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩ //
      π'.size ≤ (32 * n + 32) * π.size + 1 } := by
  obtain ⟨d_main, hsz_main⟩ := wpcN_simulates_maxResWDeriv (Fq := Fq) π.deriv
  have hp : π.final.Perm (([] : Clause n) :: removeFirst ([] : Clause n) π.final) :=
    perm_cons_removeFirst π.has_empty
  have hp_enc : (twinEncodeCNF Fq π.final).Perm
      ((⟨1, 1⟩ : WPoly Fq (TwinVar n)) ::
        twinEncodeCNF Fq (removeFirst ([] : Clause n) π.final)) := by
    simpa [twinEncodeCNF] using
      hp.map (fun c => (⟨twinClausePoly (Fq := Fq) c, 1⟩ : WPoly Fq (TwinVar n)))
  have hfin_nn := d_main.rhs_nonneg
  let d_tot : WPCNDeriv (H_twin Fq n) (twinEncodeCNF Fq F)
      (⟨1, 1⟩ :: twinEncodeCNF Fq (removeFirst ([] : Clause n) π.final)) :=
    d_main.append
      (WPCNDeriv.step ⟨.foldUnfold (.perm hp_enc), hfin_nn, hfin_nn.perm hp_enc⟩
        (.refl _ (hfin_nn.perm hp_enc)))
  refine ⟨⟨twinEncodeCNF Fq (removeFirst ([] : Clause n) π.final), d_tot⟩, ?_⟩
  dsimp only [WPCNProofOf.size, d_tot, MaxResWRefutation.size]
  simp only [WPCNDeriv.size_append, WPCNDeriv.size]
  omega

/-- For any CNF formula `F : CNF n` and finite field `Fq`, `(c : WithTop Nat) ≤ costH (H_twin Fq n)`
on `twinEncodeCNF Fq F` iff `c ≤ violCount F a` on every Boolean assignment `a : Assignment n`. -/
theorem coe_le_costH_twinEncodeCNF_iff {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : Nat} (F : CNF n) (c : Nat) :
    (c : WithTop Nat) ≤ costH (H_twin Fq n) (twinEncodeCNF Fq F) ↔
      ∀ a : Assignment n, c ≤ violCount F a := by
  rw [coe_le_costH_iff]
  constructor
  · intro h a
    rw [← costAssignNat_twinEncodeCNF (Fq := Fq) F a]
    exact h (twinAssign a) (hCompat_twinAssign a)
  · intro h α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    rw [costAssignNat_twinEncodeCNF]
    exact h a

end

end PNP.BBL23WeightedPolynomialCalculusCore
