/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicCore

/-!
# Bounded Linear Logic Core Calculus (`PNP.BoundedLinearLogicCore`)

This module mechanizes the syntax, resource-polynomial-indexed linear type system, and
cut-elimination relation of second-order Bounded Linear Logic (`BLL2`), following Jean-Yves
Girard, Andre Scedrov, and Philip J. Scott (1992, *Bounded linear logic: a modular approach to
polynomial-time computability*, Theoretical Computer Science 97(1), 1–66). Weighted subject
reduction lives in `PNP.BoundedLinearLogicSubjectReduction`, polynomial strong normalization in
`PNP.BoundedLinearLogicNorm`, and the exact equivalence with polynomial-time `BinaryMachine`
functions in `PNP.BoundedLinearLogicFPEquiv`.

## Main Components

1. **Resource Polynomials (`ResPoly`):**
   Polynomials with natural-number coefficients over resource variables, closed under constants,
   variables, sums, products, and composition (`ResPoly.subst`), with evaluation (`ResPoly.eval`),
   monotonicity, the explicit monomial bound `ResPoly.eval_le_coeffSum_mul_pow`, prefix summation
   (`ResPoly.prefixSum`) with its dominating product polynomial, and pointwise dominance
   (`ResPolyLe`).
2. **Second-Order Bounded Linear Types (`BLLTy`):**
   Multiplicative (`1`, `⊸`, `⊗`), additive (`⊕`), second-order polymorphic (`∀α`), and
   resource-indexed exponential (`!_{x < p} A`, written `bang p A`) formulas, with de Bruijn
   type-variable shifting and substitution and resource instantiation (`tyResSubst`).
3. **Proof Terms (`BLLTerm`):**
   `BLL2` proof terms reuse the raw exponential proof-term syntax of
   `PNP.SoftLinearLogicCore` (`promote args body`, `letBang r scrut body`), extended by two
   structural exponential operators written with otherwise ill-typed constructor stacks:
   digging `bllDig z` and contraction `bllContr z`.
4. **Weighted Typing (`HasBLLType Γ t A w`):**
   Option-masked linear typing indexed by an explicit Girard–Scedrov–Scott weight polynomial
   `w : ResPoly` that bounds the cost of normalizing the derivation, with resource-indexed
   functorial promotion, multiplexing (weakening at rank `0`, dereliction at rank `1`),
   contraction `!_{p + q} A ⊸ !_p A ⊗ !_q A`, and digging `!_{p * q} A ⊸ !_p !_q A`.
5. **Cut-Elimination (`BLLStep`):**
   The congruence closure of the nine soft root contractions shared with `SLLStep` and four
   structural root contractions (closed-box contraction and digging, and head merging of a
   promoted argument into the box being contracted or dug).

## Formalized Fragment

The formalized fragment of `BLL2` has resource polynomials with non-negative integer
coefficients, types `{α, 1, ⊸, ⊗, ⊕, !_{x < p}, ∀α}`, and binary Church-word computability.
The bound variable `x` of `!_{x < p} A` does not occur in `A` (the non-dependent fragment), so
digging takes the product form `!_{p * q} A ⊸ !_p !_q A`, and free resource variables are
implicitly universally quantified exactly as in Girard–Scedrov–Scott (there is no first-order
quantifier connective). Storage boxes are non-empty: promotion, contraction, and digging carry
the side conditions `1 ≤ p`.

## Prior Art

Related mechanized linear-logic developments are `FormalizedFormalLogic/LinearLogic`
(`ELL/Propositional.lean`, propositional `ELL⁰`, `MELL`, and `LL` in Lean 4), Olivier Laurent's
Coq library `Yalla`, Forster and Larchey-Wendling's Coq undecidability proof for `eILL`
(*CPP* 2019), and Smola and Fleuriot's Isabelle AFP entry on intuitionistic linear logic (`ILL`).

Every declaration in this module is constructive and `Classical.choice`-free.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic

/-! ## Section 1: Resource Polynomials (`ResPoly`) -/

/-- Resource polynomials: polynomials with natural-number coefficients over resource
variables `var i`, closed under constants, sums, and products. -/
inductive ResPoly : Type
  | const (k : Nat) : ResPoly
  | var (i : Nat) : ResPoly
  | add (p q : ResPoly) : ResPoly
  | mul (p q : ResPoly) : ResPoly
  deriving DecidableEq, Repr

namespace ResPoly

/-- Sum of resource polynomials. -/
instance instAdd : Add ResPoly := ⟨ResPoly.add⟩

/-- Product of resource polynomials. -/
instance instMul : Mul ResPoly := ⟨ResPoly.mul⟩

/-- Numeric literals denote constant resource polynomials. -/
instance instOfNat (n : Nat) : OfNat ResPoly n := ⟨ResPoly.const n⟩

/-- Evaluate a resource polynomial under a valuation `ρ` of its resource variables. -/
def eval (ρ : Nat → Nat) : ResPoly → Nat
  | .const k => k
  | .var i => ρ i
  | .add p q => eval ρ p + eval ρ q
  | .mul p q => eval ρ p * eval ρ q

/-- Evaluation of a constant polynomial. -/
@[simp] theorem eval_const (ρ : Nat → Nat) (k : Nat) : eval ρ (.const k) = k := rfl

/-- Evaluation of a resource variable. -/
@[simp] theorem eval_var (ρ : Nat → Nat) (i : Nat) : eval ρ (.var i) = ρ i := rfl

/-- Evaluation commutes with sums. -/
@[simp] theorem eval_add (ρ : Nat → Nat) (p q : ResPoly) :
    eval ρ (p + q) = eval ρ p + eval ρ q := rfl

/-- Evaluation commutes with products. -/
@[simp] theorem eval_mul (ρ : Nat → Nat) (p q : ResPoly) :
    eval ρ (p * q) = eval ρ p * eval ρ q := rfl

/-- Evaluation of a numeric literal. -/
theorem eval_ofNat (ρ : Nat → Nat) (n : Nat) :
    eval ρ (OfNat.ofNat n : ResPoly) = n := rfl

/-- Evaluation of the literal `0`. -/
@[simp] theorem eval_zero (ρ : Nat → Nat) : eval ρ (0 : ResPoly) = 0 := rfl

/-- Evaluation of the literal `1`. -/
@[simp] theorem eval_one (ρ : Nat → Nat) : eval ρ (1 : ResPoly) = 1 := rfl

/-- Evaluation of the literal `2`. -/
@[simp] theorem eval_two (ρ : Nat → Nat) : eval ρ (2 : ResPoly) = 2 := rfl

/-- Evaluation of the literal `3`. -/
@[simp] theorem eval_three (ρ : Nat → Nat) : eval ρ (3 : ResPoly) = 3 := rfl

/-- Evaluation of the literal `4`. -/
@[simp] theorem eval_four (ρ : Nat → Nat) : eval ρ (4 : ResPoly) = 4 := rfl

/-- Resource polynomials are monotone in every resource variable. -/
theorem eval_mono {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i ≤ ρ₂ i) :
    ∀ p : ResPoly, eval ρ₁ p ≤ eval ρ₂ p
  | .const _ => Nat.le_refl _
  | .var i => h i
  | .add p q => Nat.add_le_add (eval_mono h p) (eval_mono h q)
  | .mul p q => Nat.mul_le_mul (eval_mono h p) (eval_mono h q)

/-- Composition `p[σ]`: substitute the resource polynomial `σ i` for every variable `var i`. -/
def subst (σ : Nat → ResPoly) : ResPoly → ResPoly
  | .const k => .const k
  | .var i => σ i
  | .add p q => .add (subst σ p) (subst σ q)
  | .mul p q => .mul (subst σ p) (subst σ q)

/-- Evaluating a composition evaluates the outer polynomial at the evaluated substitution. -/
theorem eval_subst (ρ : Nat → Nat) (σ : Nat → ResPoly) :
    ∀ p : ResPoly, eval ρ (subst σ p) = eval (fun i => eval ρ (σ i)) p
  | .const _ => rfl
  | .var _ => rfl
  | .add p q => by
      simp only [subst, eval, eval_subst ρ σ p, eval_subst ρ σ q]
  | .mul p q => by
      simp only [subst, eval, eval_subst ρ σ p, eval_subst ρ σ q]

/-- Substituting variables for themselves is the identity. -/
theorem subst_var : ∀ p : ResPoly, subst ResPoly.var p = p
  | .const _ => rfl
  | .var _ => rfl
  | .add p q => by
      simp only [subst, subst_var p, subst_var q]
  | .mul p q => by
      simp only [subst, subst_var p, subst_var q]

/-- Total degree of a resource polynomial. -/
def degree : ResPoly → Nat
  | .const _ => 0
  | .var _ => 1
  | .add p q => Nat.max (degree p) (degree q)
  | .mul p q => degree p + degree q

/-- Sum of all coefficients of a resource polynomial (its value at the all-ones valuation). -/
def coeffSum : ResPoly → Nat
  | .const k => k
  | .var _ => 1
  | .add p q => coeffSum p + coeffSum q
  | .mul p q => coeffSum p * coeffSum q

/-- The degree of a product is the sum of the degrees. -/
theorem degree_mul (p q : ResPoly) : degree (p * q) = degree p + degree q := rfl

/-- The degree of a sum is the maximum of the degrees. -/
theorem degree_add (p q : ResPoly) : degree (p + q) = Nat.max (degree p) (degree q) := rfl

/-- **Explicit Monomial Bound:** under any valuation bounded by `B ≥ 1`, a resource polynomial
is bounded by its coefficient sum times `B ^ degree p`. -/
theorem eval_le_coeffSum_mul_pow {ρ : Nat → Nat} {B : Nat} (hB : 1 ≤ B) (hρ : ∀ i, ρ i ≤ B) :
    ∀ p : ResPoly, eval ρ p ≤ coeffSum p * B ^ degree p
  | .const k => by
      simp [eval, coeffSum, degree]
  | .var i => by
      simpa [eval, coeffSum, degree] using hρ i
  | .add p q => by
      have hp := eval_le_coeffSum_mul_pow hB hρ p
      have hq := eval_le_coeffSum_mul_pow hB hρ q
      have hp' : B ^ degree p ≤ B ^ Nat.max (degree p) (degree q) :=
        Nat.pow_le_pow_right hB (Nat.le_max_left _ _)
      have hq' : B ^ degree q ≤ B ^ Nat.max (degree p) (degree q) :=
        Nat.pow_le_pow_right hB (Nat.le_max_right _ _)
      simp only [eval, coeffSum, degree, Nat.add_mul]
      exact Nat.add_le_add (Nat.le_trans hp (Nat.mul_le_mul_left _ hp'))
        (Nat.le_trans hq (Nat.mul_le_mul_left _ hq'))
  | .mul p q => by
      have hp := eval_le_coeffSum_mul_pow hB hρ p
      have hq := eval_le_coeffSum_mul_pow hB hρ q
      simp only [eval, coeffSum, degree, Nat.pow_add]
      rw [Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul hp hq

/-- Composition multiplies degrees: if every substituted polynomial has degree at most `D`,
then `p[σ]` has degree at most `degree p * D`. -/
theorem degree_subst_le {σ : Nat → ResPoly} {D : Nat} (hσ : ∀ i, degree (σ i) ≤ D) :
    ∀ p : ResPoly, degree (subst σ p) ≤ degree p * D
  | .const _ => Nat.zero_le _
  | .var i => by
      simpa [subst, degree] using hσ i
  | .add p q => by
      have hp := degree_subst_le hσ p
      have hq := degree_subst_le hσ q
      simp only [subst, degree]
      refine Nat.max_le.mpr ⟨Nat.le_trans hp ?_, Nat.le_trans hq ?_⟩
      · exact Nat.mul_le_mul_right D (Nat.le_max_left _ _)
      · exact Nat.mul_le_mul_right D (Nat.le_max_right _ _)
  | .mul p q => by
      have hp := degree_subst_le hσ p
      have hq := degree_subst_le hσ q
      simp only [subst, degree, Nat.add_mul]
      exact Nat.add_le_add hp hq

/-- Finite prefix summation `∑_{k < n} f k`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- A prefix sum of a function bounded by `M` on `[0, n)` is bounded by `n * M`. -/
theorem sumBelow_le_mul (f : Nat → Nat) (M : Nat) :
    ∀ n : Nat, (∀ k, k < n → f k ≤ M) → sumBelow f n ≤ n * M
  | 0, _ => by
      simp [sumBelow]
  | n + 1, h => by
      have ih := sumBelow_le_mul f M n (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have hn := h n (Nat.lt_succ_self n)
      simp only [sumBelow, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih hn

/-- A prefix sum of a constant function is a product. -/
theorem sumBelow_const (M : Nat) : ∀ n : Nat, sumBelow (fun _ => M) n = n * M
  | 0 => by
      simp [sumBelow]
  | n + 1 => by
      simp only [sumBelow, sumBelow_const M n, Nat.add_mul, Nat.one_mul]

/-- Valuation update `ρ[x := v]`. -/
def updateVal (ρ : Nat → Nat) (x v : Nat) : Nat → Nat :=
  fun i => if i = x then v else ρ i

/-- Semantic prefix summation `∑_{k < p} q[x := k]` of resource polynomials under `ρ`. -/
def prefixSum (ρ : Nat → Nat) (x : Nat) (p q : ResPoly) : Nat :=
  sumBelow (fun k => eval (updateVal ρ x k) q) (eval ρ p)

/-- Dominating product polynomial `p * q[x := p]` for the prefix sum `∑_{k < p} q[x := k]`. -/
def prefixSumBound (x : Nat) (p q : ResPoly) : ResPoly :=
  p * subst (fun i => if i = x then p else .var i) q

/-- **Prefix Summation Closure:** the prefix sum `∑_{k < p} q[x := k]` is dominated by the
resource polynomial `p * q[x := p]`. -/
theorem prefixSum_le_bound (ρ : Nat → Nat) (x : Nat) (p q : ResPoly) :
    prefixSum ρ x p q ≤ eval ρ (prefixSumBound x p q) := by
  unfold prefixSum prefixSumBound
  rw [eval_mul, eval_subst]
  refine sumBelow_le_mul _ _ _ (fun k hk => eval_mono (fun i => ?_) q)
  by_cases hi : i = x
  · simp only [updateVal, hi, ↓reduceIte]
    exact Nat.le_of_lt hk
  · simp only [updateVal, hi, ↓reduceIte, eval_var]
    exact Nat.le_refl _

/-- **Constant-Family Prefix Summation:** when `q` does not depend on the summation variable,
the prefix sum `∑_{k < p} q` is exactly the product polynomial `p * q`, whose degree is
`degree p + degree q`. -/
theorem prefixSum_const (ρ : Nat → Nat) (x : Nat) (p q : ResPoly)
    (hq : ∀ k, eval (updateVal ρ x k) q = eval ρ q) :
    prefixSum ρ x p q = eval ρ (p * q) ∧ degree (p * q) = degree p + degree q := by
  refine ⟨?_, rfl⟩
  unfold prefixSum
  rw [show (fun k => eval (updateVal ρ x k) q) = fun _ => eval ρ q from funext hq]
  exact sumBelow_const _ _

end ResPoly

/-- Pointwise dominance `p ≤ q` of resource polynomials under every valuation. -/
def ResPolyLe (p q : ResPoly) : Prop :=
  ∀ ρ : Nat → Nat, p.eval ρ ≤ q.eval ρ

/-- Reflexivity of `ResPolyLe`. -/
theorem ResPolyLe.refl (p : ResPoly) : ResPolyLe p p :=
  fun _ => Nat.le_refl _

/-- Transitivity of `ResPolyLe`. -/
theorem ResPolyLe.trans {p q r : ResPoly} (h₁ : ResPolyLe p q) (h₂ : ResPolyLe q r) :
    ResPolyLe p r :=
  fun ρ => Nat.le_trans (h₁ ρ) (h₂ ρ)

/-- `ResPolyLe` is stable under composition with any resource substitution. -/
theorem ResPolyLe.subst {p q : ResPoly} (h : ResPolyLe p q) (σ : Nat → ResPoly) :
    ResPolyLe (p.subst σ) (q.subst σ) := by
  intro ρ
  rw [ResPoly.eval_subst, ResPoly.eval_subst]
  exact h _

/-- Sums are monotone for `ResPolyLe`. -/
theorem ResPolyLe.add {p₁ q₁ p₂ q₂ : ResPoly} (h₁ : ResPolyLe p₁ q₁) (h₂ : ResPolyLe p₂ q₂) :
    ResPolyLe (p₁ + p₂) (q₁ + q₂) :=
  fun ρ => Nat.add_le_add (h₁ ρ) (h₂ ρ)

/-- Products are monotone for `ResPolyLe`. -/
theorem ResPolyLe.mul {p₁ q₁ p₂ q₂ : ResPoly} (h₁ : ResPolyLe p₁ q₁) (h₂ : ResPolyLe p₂ q₂) :
    ResPolyLe (p₁ * p₂) (q₁ * q₂) :=
  fun ρ => Nat.mul_le_mul (h₁ ρ) (h₂ ρ)

/-- Close a `ResPolyLe` goal by specializing every `ResPolyLe` hypothesis at the goal valuation
and running linear arithmetic over the evaluated polynomials (products are treated as atoms). -/
macro "respoly" : tactic =>
  `(tactic| (intro ρ
             repeat (specialize ‹ResPolyLe _ _› ρ)
             try simp only [ResPoly.eval_const, ResPoly.eval_var, ResPoly.eval_add,
               ResPoly.eval_mul, ResPoly.eval_zero, ResPoly.eval_one, ResPoly.eval_two,
               ResPoly.eval_three, ResPoly.eval_four, List.length_append, List.length_cons,
               List.length_nil] at *
             omega))

/-! ## Section 2: Second-Order Bounded Linear Types (`BLLTy`) -/

/-- Formulas of second-order Intuitionistic Bounded Linear Logic (`BLL2`), using de Bruijn
indices for universally quantified type variables (`forallTy`). The resource-indexed
exponential `bang p A` is the bounded storage `!_{x < p} A` of capacity `p`. -/
inductive BLLTy : Type
  | tvar (idx : Nat) : BLLTy
  | one : BLLTy
  | lolli (dom cod : BLLTy) : BLLTy
  | tensor (lhs rhs : BLLTy) : BLLTy
  | oplus (lhs rhs : BLLTy) : BLLTy
  | bang (bound : ResPoly) (inner : BLLTy) : BLLTy
  | forallTy (body : BLLTy) : BLLTy
  deriving DecidableEq, Repr

/-- Iterated bounded exponential `!_p^d A` (`0` bangs is `A`, `d + 1` bangs is `!_p (!_p^d A)`). -/
def iterBang (p : ResPoly) : Nat → BLLTy → BLLTy
  | 0, A => A
  | d + 1, A => .bang p (iterBang p d A)

/-- Shift de Bruijn type variables `≥ cutoff` up by `delta` inside an `BLLTy`. -/
def tyShift (delta cutoff : Nat) : BLLTy → BLLTy
  | .tvar i => if cutoff ≤ i then .tvar (i + delta) else .tvar i
  | .one => .one
  | .lolli A B => .lolli (tyShift delta cutoff A) (tyShift delta cutoff B)
  | .tensor A B => .tensor (tyShift delta cutoff A) (tyShift delta cutoff B)
  | .oplus A B => .oplus (tyShift delta cutoff A) (tyShift delta cutoff B)
  | .bang p A => .bang p (tyShift delta cutoff A)
  | .forallTy A => .forallTy (tyShift delta (cutoff + 1) A)

/-- Shift all free type variables in `A` up by `1` when entering a `forallTy` binder. -/
abbrev tyShift0 (A : BLLTy) : BLLTy := tyShift 1 0 A

/-- Substitute `S` for type variable `target` in `A`, shifting free variables above `target`
down by `1` to close the eliminated binder. -/
def tySubst (target : Nat) (S : BLLTy) : BLLTy → BLLTy
  | .tvar i =>
      if i < target then .tvar i
      else if i = target then tyShift target 0 S
      else .tvar (i - 1)
  | .one => .one
  | .lolli A B => .lolli (tySubst target S A) (tySubst target S B)
  | .tensor A B => .tensor (tySubst target S A) (tySubst target S B)
  | .oplus A B => .oplus (tySubst target S A) (tySubst target S B)
  | .bang p A => .bang p (tySubst target S A)
  | .forallTy A => .forallTy (tySubst (target + 1) S A)

/-- Instantiate the outermost `forallTy` binder (`tvar 0`) with type `S`. -/
abbrev tySubst0 (S A : BLLTy) : BLLTy := tySubst 0 S A

/-- Shifting by `0` leaves every `BLLTy` unchanged. -/
@[simp] theorem tyShift_zero (cutoff : Nat) : ∀ A : BLLTy, tyShift 0 cutoff A = A
  | .tvar i => by
      simp only [tyShift]
      split <;> simp
  | .one => rfl
  | .lolli A B => by simp [tyShift, tyShift_zero cutoff A, tyShift_zero cutoff B]
  | .tensor A B => by simp [tyShift, tyShift_zero cutoff A, tyShift_zero cutoff B]
  | .oplus A B => by simp [tyShift, tyShift_zero cutoff A, tyShift_zero cutoff B]
  | .bang p A => by simp [tyShift, tyShift_zero cutoff A]
  | .forallTy A => by simp [tyShift, tyShift_zero (cutoff + 1) A]

/-- Merging two consecutive upward shifts on nested cutoffs `c₁ ≤ c₂ ≤ c₁ + d₁`. -/
theorem tyShift_tyShift_merge (d₁ d₂ c₁ c₂ : Nat) (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₁ + d₁) :
    ∀ A : BLLTy, tyShift d₂ c₂ (tyShift d₁ c₁ A) = tyShift (d₁ + d₂) c₁ A
  | .tvar i => by
      by_cases hi : c₁ ≤ i
      · have hi2 : c₂ ≤ i + d₁ := by omega
        simp [tyShift, hi, hi2, Nat.add_assoc]
      · have hi2 : ¬ c₂ ≤ i := by omega
        simp [tyShift, hi, hi2]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A,
        tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ B]
  | .tensor A B => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A,
        tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ B]
  | .oplus A B => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A,
        tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ B]
  | .bang p A => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A]
  | .forallTy A => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega) (by omega) A]

/-- Commutation of two upward type shifts at ordered cutoffs `c₁ ≤ c₂`. -/
theorem tyShift_tyShift_comm (d₁ d₂ c₁ c₂ : Nat) (hc : c₁ ≤ c₂) :
    ∀ A : BLLTy, tyShift d₁ c₁ (tyShift d₂ c₂ A) = tyShift d₂ (c₂ + d₁) (tyShift d₁ c₁ A)
  | .tvar i => by
      by_cases h2 : c₂ ≤ i
      · have h1 : c₁ ≤ i := by omega
        have h1' : c₁ ≤ i + d₂ := by omega
        have h3 : c₂ + d₁ ≤ i + d₁ := by omega
        have hsum : i + d₂ + d₁ = i + d₁ + d₂ := by omega
        simp [tyShift, h1, h1', h2, h3, hsum]
      · by_cases h1 : c₁ ≤ i
        · have h3 : ¬ c₂ + d₁ ≤ i + d₁ := by omega
          simp [tyShift, h1, h2, h3]
        · have h3 : ¬ c₂ + d₁ ≤ i := by omega
          simp [tyShift, h1, h2, h3]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc B]
  | .tensor A B => by
      simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc B]
  | .oplus A B => by
      simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc B]
  | .bang p A => by simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A]
  | .forallTy A => by
      have ih := tyShift_tyShift_comm d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega) A
      rw [show c₂ + 1 + d₁ = c₂ + d₁ + 1 by omega] at ih
      simp [tyShift, ih]

/-- Substituting at `cutoff` right after shifting by `1` at `cutoff` cancels identically. -/
theorem tySubst_tyShift_cancel (cutoff : Nat) (S : BLLTy) :
    ∀ A : BLLTy, tySubst cutoff S (tyShift 1 cutoff A) = A
  | .tvar i => by
      by_cases hi : cutoff ≤ i
      · have hlt : ¬ i + 1 < cutoff := by omega
        have heq : i + 1 ≠ cutoff := by omega
        simp [tyShift, tySubst, hi, hlt, heq]
      · have hlt : i < cutoff := by omega
        simp [tyShift, tySubst, hi, hlt]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A, tySubst_tyShift_cancel cutoff S B]
  | .tensor A B => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A, tySubst_tyShift_cancel cutoff S B]
  | .oplus A B => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A, tySubst_tyShift_cancel cutoff S B]
  | .bang p A => by simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A]
  | .forallTy A => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel (cutoff + 1) S A]

/-- `tySubst0 S (tyShift0 A) = A` for all `S, A : BLLTy`. -/
@[simp] theorem tySubst0_tyShift0 (S A : BLLTy) : tySubst0 S (tyShift0 A) = A :=
  tySubst_tyShift_cancel 0 S A

/-- Commutation of upward shift `tyShift d c` (`c ≤ target`) with `tySubst target S`. -/
theorem tyShift_tySubst_le (d c target : Nat) (hc : c ≤ target) (S : BLLTy) :
    ∀ A : BLLTy,
      tyShift d c (tySubst target S A) = tySubst (target + d) S (tyShift d c A)
  | .tvar i => by
      by_cases hlt : i < target
      · by_cases hci : c ≤ i
        · have hlt' : i + d < target + d := by omega
          simp [tySubst, tyShift, hlt, hci, hlt']
        · have hlt' : i < target + d := by omega
          simp [tySubst, tyShift, hlt, hci, hlt']
      · by_cases heq : i = target
        · subst heq
          have hlt' : ¬ i + d < i + d := by omega
          simp only [tySubst, tyShift, hlt, ↓reduceIte, hc, hlt']
          exact tyShift_tyShift_merge i d 0 c (Nat.zero_le c) (by omega) S
        · have hgt : target < i := by omega
          have hci : c ≤ i := by omega
          have hci' : c ≤ i - 1 := by omega
          have hlt' : ¬ i + d < target + d := by omega
          have heq' : i + d ≠ target + d := by omega
          have hsub : i - 1 + d = i + d - 1 := by omega
          simp [tySubst, tyShift, hlt, heq, hci, hci', hlt', heq', hsub]
  | .one => rfl
  | .lolli A B => by
      simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A,
        tyShift_tySubst_le d c target hc S B]
  | .tensor A B => by
      simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A,
        tyShift_tySubst_le d c target hc S B]
  | .oplus A B => by
      simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A,
        tyShift_tySubst_le d c target hc S B]
  | .bang p A => by simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A]
  | .forallTy A => by
      have ih := tyShift_tySubst_le d (c + 1) (target + 1) (by omega) S A
      rw [show target + 1 + d = target + d + 1 by omega] at ih
      simp [tySubst, tyShift, ih]

/-- Commutation of upward shift `tyShift d (target + c)` with `tySubst target S`. -/
theorem tyShift_tySubst_ge (d target c : Nat) (S : BLLTy) :
    ∀ A : BLLTy,
      tyShift d (target + c) (tySubst target S A) =
        tySubst target (tyShift d c S) (tyShift d (target + c + 1) A)
  | .tvar i => by
      by_cases hlt : i < target
      · have h1 : ¬ target + c + 1 ≤ i := by omega
        have h2 : ¬ target + c ≤ i := by omega
        simp [tySubst, tyShift, hlt, h1, h2]
      · by_cases heq : i = target
        · subst heq
          have h1 : ¬ i + c + 1 ≤ i := by omega
          simp only [tySubst, tyShift, hlt, ↓reduceIte, h1]
          have hcomm := tyShift_tyShift_comm i d 0 c (Nat.zero_le c) S
          rw [Nat.add_comm c i] at hcomm
          exact hcomm.symm
        · have hgt : target < i := by omega
          by_cases hge : target + c + 1 ≤ i
          · have hge' : target + c ≤ i - 1 := by omega
            have hlt' : ¬ i + d < target := by omega
            have heq' : i + d ≠ target := by omega
            have hsub : i - 1 + d = i + d - 1 := by omega
            simp [tySubst, tyShift, hlt, heq, hge, hge', hlt', heq', hsub]
          · have hge' : ¬ target + c ≤ i - 1 := by omega
            simp [tySubst, tyShift, hlt, heq, hge, hge']
  | .one => rfl
  | .lolli A B => by
      simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A,
        tyShift_tySubst_ge d target c S B]
  | .tensor A B => by
      simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A,
        tyShift_tySubst_ge d target c S B]
  | .oplus A B => by
      simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A,
        tyShift_tySubst_ge d target c S B]
  | .bang p A => by simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A]
  | .forallTy A => by
      have ih := tyShift_tySubst_ge d (target + 1) c S A
      rw [show target + 1 + c = target + c + 1 by omega] at ih
      simp [tySubst, tyShift, ih]

/-- Standard type-substitution distribution law (`tySubst` over `tySubst0`) used when
substituting a type inside a `forallE` typing rule. -/
theorem tySubst_tySubst0 (target : Nat) (S R : BLLTy) (A : BLLTy) :
    tySubst target S (tySubst0 R A) =
      tySubst0 (tySubst target S R) (tySubst (target + 1) S A) := by
  suffices hgen : ∀ (k : Nat) (B : BLLTy),
      tySubst (target + k) S (tySubst k R B) =
        tySubst k (tySubst target S R) (tySubst (target + k + 1) S B) by
    simpa using hgen 0 A
  intro k B
  induction B generalizing k with
  | tvar i =>
      by_cases hik : i < k
      · have h1 : i < target + k + 1 := by omega
        have h2 : i < target + k := by omega
        simp [tySubst, hik, h1, h2]
      · by_cases heqk : i = k
        · subst heqk
          have h1 : i < target + i + 1 := by omega
          simp only [tySubst, hik, ↓reduceIte, h1]
          exact (tyShift_tySubst_le i 0 target (Nat.zero_le target) S R).symm
        · have hgtk : k < i := by omega
          by_cases hlt2 : i < target + k + 1
          · have hlt3 : i - 1 < target + k := by omega
            simp [tySubst, hik, heqk, hlt2, hlt3]
          · by_cases heq2 : i = target + k + 1
            · subst heq2
              have heq3 : target + k + 1 - 1 = target + k := by omega
              have hnotlt3 : ¬ target + k < target + k := by omega
              have hm := tyShift_tyShift_merge (target + k) 1 0 k (Nat.zero_le k) (by omega) S
              have hc := tySubst_tyShift_cancel k (tySubst target S R) (tyShift (target + k) 0 S)
              simp [tySubst, hik, heqk, hlt2, heq3, hnotlt3, ← hm, hc]
            · have hgt2 : target + k + 1 < i := by omega
              have hnotlt3 : ¬ i - 1 < target + k := by omega
              have hne3 : i - 1 ≠ target + k := by omega
              have hik3 : ¬ i - 1 < k := by omega
              have hnek3 : i - 1 ≠ k := by omega
              simp [tySubst, hik, heqk, hlt2, heq2, hnotlt3, hne3, hik3, hnek3]
  | one => rfl
  | lolli B₁ B₂ ih₁ ih₂ => simp [tySubst, ih₁ k, ih₂ k]
  | tensor B₁ B₂ ih₁ ih₂ => simp [tySubst, ih₁ k, ih₂ k]
  | oplus B₁ B₂ ih₁ ih₂ => simp [tySubst, ih₁ k, ih₂ k]
  | bang p B₁ ih₁ => simp [tySubst, ih₁ k]
  | forallTy B₁ ih₁ =>
      have h := ih₁ (k + 1)
      rw [show target + (k + 1) = target + k + 1 by omega] at h
      simp [tySubst, h]


/-- Resource instantiation `A[σ]`: apply the resource substitution `σ` to every storage bound
occurring in `A`. -/
def tyResSubst (σ : Nat → ResPoly) : BLLTy → BLLTy
  | .tvar i => .tvar i
  | .one => .one
  | .lolli A B => .lolli (tyResSubst σ A) (tyResSubst σ B)
  | .tensor A B => .tensor (tyResSubst σ A) (tyResSubst σ B)
  | .oplus A B => .oplus (tyResSubst σ A) (tyResSubst σ B)
  | .bang p A => .bang (p.subst σ) (tyResSubst σ A)
  | .forallTy A => .forallTy (tyResSubst σ A)

/-- Resource instantiation commutes with type-variable shifting. -/
theorem tyResSubst_tyShift (σ : Nat → ResPoly) (delta cutoff : Nat) :
    ∀ A : BLLTy, tyResSubst σ (tyShift delta cutoff A) = tyShift delta cutoff (tyResSubst σ A)
  | .tvar i => by
      by_cases h : cutoff ≤ i <;> simp [tyShift, tyResSubst, h]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tyResSubst, tyResSubst_tyShift σ delta cutoff A,
        tyResSubst_tyShift σ delta cutoff B]
  | .tensor A B => by
      simp [tyShift, tyResSubst, tyResSubst_tyShift σ delta cutoff A,
        tyResSubst_tyShift σ delta cutoff B]
  | .oplus A B => by
      simp [tyShift, tyResSubst, tyResSubst_tyShift σ delta cutoff A,
        tyResSubst_tyShift σ delta cutoff B]
  | .bang p A => by
      simp [tyShift, tyResSubst, tyResSubst_tyShift σ delta cutoff A]
  | .forallTy A => by
      simp [tyShift, tyResSubst, tyResSubst_tyShift σ delta (cutoff + 1) A]

/-- Resource instantiation commutes with type substitution. -/
theorem tyResSubst_tySubst (σ : Nat → ResPoly) :
    ∀ (target : Nat) (S A : BLLTy),
      tyResSubst σ (tySubst target S A) = tySubst target (tyResSubst σ S) (tyResSubst σ A)
  | target, S, .tvar i => by
      by_cases h₁ : i < target
      · simp [tySubst, tyResSubst, h₁]
      · by_cases h₂ : i = target
        · simp [tySubst, tyResSubst, h₁, h₂, tyResSubst_tyShift]
        · simp [tySubst, tyResSubst, h₁, h₂]
  | _, _, .one => rfl
  | target, S, .lolli A B => by
      simp [tySubst, tyResSubst, tyResSubst_tySubst σ target S A, tyResSubst_tySubst σ target S B]
  | target, S, .tensor A B => by
      simp [tySubst, tyResSubst, tyResSubst_tySubst σ target S A, tyResSubst_tySubst σ target S B]
  | target, S, .oplus A B => by
      simp [tySubst, tyResSubst, tyResSubst_tySubst σ target S A, tyResSubst_tySubst σ target S B]
  | target, S, .bang p A => by
      simp [tySubst, tyResSubst, tyResSubst_tySubst σ target S A]
  | target, S, .forallTy A => by
      simp [tySubst, tyResSubst, tyResSubst_tySubst σ (target + 1) S A]

/-- Resource instantiation commutes with iterated storage. -/
theorem tyResSubst_iterBang (σ : Nat → ResPoly) (p : ResPoly) :
    ∀ (d : Nat) (A : BLLTy),
      tyResSubst σ (iterBang p d A) = iterBang (p.subst σ) d (tyResSubst σ A)
  | 0, _ => rfl
  | d + 1, A => by
      simp [iterBang, tyResSubst, tyResSubst_iterBang σ p d A]

/-! ## Section 3: Option-Masked Linear Contexts -/

/-- Option-masked de Bruijn linear context: `some A` at position `i` provides linear variable `i`
of type `A` (which must be consumed exactly once), while `none` marks an in-scope variable slot
owned by a disjoint subderivation. -/
abbrev BLLCtx := List (Option BLLTy)

/--Shift all active types in a `BLLCtx` up by `1` when entering a `forallTy` binder. -/
def ctxTyShift0 (Γ : BLLCtx) : BLLCtx :=
  Γ.map (Option.map tyShift0)

/-- Predicate asserting that a `BLLCtx` contains zero active linear assumptions (`none` everywhere). -/
def AllNone : BLLCtx → Prop
  | [] => True
  | none :: Γ => AllNone Γ
  | some _ :: _ => False

/-- Predicate asserting that `Γ` has `some A` at position `i` and `none` at every other position. -/
inductive IsSingletonCtx : BLLCtx → Nat → BLLTy → Prop
  | head {Γ : BLLCtx} {A : BLLTy} :
      AllNone Γ → IsSingletonCtx (some A :: Γ) 0 A
  | tail {Γ : BLLCtx} {i : Nat} {A : BLLTy} :
      IsSingletonCtx Γ i A → IsSingletonCtx (none :: Γ) (i + 1) A

/-- Exact partition of a single `Option BLLTy` slot into left and right linear sub-slots
(no duplication, no dropping). -/
inductive EntrySplit : Option BLLTy → Option BLLTy → Option BLLTy → Prop
  | none : EntrySplit none none none
  | left (A : BLLTy) : EntrySplit (some A) none (some A)
  | right (A : BLLTy) : EntrySplit none (some A) (some A)

/-- Pointwise disjoint partition `Γ = Γ₁ ⋈ Γ₂` of an option-masked linear context. -/
inductive CtxSplit : BLLCtx → BLLCtx → BLLCtx → Prop
  | nil : CtxSplit [] [] []
  | cons {o₁ o₂ o : Option BLLTy} {Γ₁ Γ₂ Γ : BLLCtx} :
      EntrySplit o₁ o₂ o → CtxSplit Γ₁ Γ₂ Γ →
      CtxSplit (o₁ :: Γ₁) (o₂ :: Γ₂) (o :: Γ)

/-- `List.replicate n none` satisfies `AllNone`. -/
theorem allNone_replicate (n : Nat) : AllNone (List.replicate n none) := by
  induction n with
  | zero => trivial
  | succ k ih => exact ih

/-- Appending two `AllNone` contexts preserves `AllNone`. -/
theorem allNone_append {Γ₁ Γ₂ : BLLCtx} (h₁ : AllNone Γ₁) (h₂ : AllNone Γ₂) :
    AllNone (Γ₁ ++ Γ₂) := by
  induction Γ₁ with
  | nil => exact h₂
  | cons o Γ₁ ih =>
      cases o with
      | none => exact ih h₁
      | some _ => cases h₁

/-- Every context splits trivially with `List.replicate Γ.length none` on the left. -/
theorem ctxSplit_none_left : ∀ Γ : BLLCtx, CtxSplit (List.replicate Γ.length none) Γ Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_left Γ)
  | some A :: Γ => .cons (.right A) (ctxSplit_none_left Γ)

/-- Every context splits trivially with `List.replicate Γ.length none` on the right. -/
theorem ctxSplit_none_right : ∀ Γ : BLLCtx, CtxSplit Γ (List.replicate Γ.length none) Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_right Γ)
  | some A :: Γ => .cons (.left A) (ctxSplit_none_right Γ)

/-- Symmetry of `CtxSplit`. -/
theorem CtxSplit.symm {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ) : CtxSplit Γ₂ Γ₁ Γ := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.right A) ih
      | right A => exact .cons (.left A) ih

/-- Length equality across `CtxSplit`. -/
theorem CtxSplit.length_eq {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- Splitting with an `AllNone` left context forces `Γ₂ = Γ`. -/
theorem CtxSplit.eq_of_allNone_left {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ₁) : Γ₂ = Γ := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
      cases he with
      | none => exact congrArg (none :: ·) (ih hn)
      | left _ => cases hn
      | right A => exact congrArg (some A :: ·) (ih hn)

/-- Splitting with an `AllNone` right context forces `Γ₁ = Γ`. -/
theorem CtxSplit.eq_of_allNone_right {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ₂) : Γ₁ = Γ :=
  h.symm.eq_of_allNone_left hn

/-- Combining two `AllNone` contexts via `CtxSplit` yields an `AllNone` context. -/
theorem CtxSplit.allNone {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (h₁ : AllNone Γ₁) (h₂ : AllNone Γ₂) : AllNone Γ := by
  rw [← h.eq_of_allNone_left h₁]
  exact h₂

/-- Splitting an `AllNone` context yields two `AllNone` sub-contexts. -/
theorem CtxSplit.of_allNone {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ) : AllNone Γ₁ ∧ AllNone Γ₂ := by
  induction h with
  | nil => exact ⟨trivial, trivial⟩
  | cons he _ ih =>
      cases he with
      | none => exact ih hn
      | left _ => cases hn
      | right _ => cases hn
/-- Slot-usage weight (`1` for `some _`, `0` for `none`) of entry `x` in `Γ`. -/
def ctxSlotWeight (Γ : BLLCtx) (x : Nat) : Nat :=
  match Γ[x]? with
  | some (some _) => 1
  | _ => 0

/-- `CtxSplit` partitions `ctxSlotWeight` additively at every variable index `x`. -/
theorem CtxSplit.slotWeight_add {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    ∀ x : Nat, ctxSlotWeight Γ₁ x + ctxSlotWeight Γ₂ x = ctxSlotWeight Γ x := by
  induction h with
  | nil => intro x; simp [ctxSlotWeight]
  | cons he _ ih =>
      intro x
      cases x with
      | zero =>
          cases he <;> rfl
      | succ y =>
          exact ih y

/-- `AllNone Γ` implies `ctxSlotWeight Γ x = 0` for all `x`. -/
theorem AllNone.slotWeight_zero {Γ : BLLCtx} (h : AllNone Γ) :
    ∀ x : Nat, ctxSlotWeight Γ x = 0 := by
  induction Γ with
  | nil => intro _; rfl
  | cons o Γ ih =>
      intro x
      cases o with
      | none =>
          cases x with
          | zero => rfl
          | succ y => exact ih h y
      | some _ => cases h

/-- `IsSingletonCtx Γ i A` has slot weight `1` at `i` and `0` everywhere else. -/
theorem IsSingletonCtx.slotWeight_eq {Γ : BLLCtx} {i : Nat} {A : BLLTy}
    (h : IsSingletonCtx Γ i A) (x : Nat) :
    ctxSlotWeight Γ x = (if x == i then 1 else 0) := by
  induction h generalizing x with
  | head hn =>
      cases x with
      | zero => rfl
      | succ y => exact hn.slotWeight_zero y
  | tail _ ih =>
      cases x with
      | zero => rfl
      | succ y =>
          simpa [ctxSlotWeight] using ih y

private theorem replicate_append_getElem (r x : Nat) (A : BLLTy) (Γ₂ : BLLCtx) :
    (List.replicate r (some A) ++ Γ₂)[x + r]? = Γ₂[x]? := by
  induction r with
  | zero => simp
  | succ k ihk =>
      rw [List.replicate_succ, List.cons_append, show x + (k + 1) = (x + k) + 1 by omega]
      exact ihk


/-- Apply a resource substitution to every active type in a `BLLCtx`. -/
def ctxResSubst (σ : Nat → ResPoly) (Γ : BLLCtx) : BLLCtx :=
  Γ.map (Option.map (tyResSubst σ))

/-! ## Section 4: Proof Terms and Weighted `BLL2` Typing (`HasBLLType`) -/

/-- `BLL2` proof terms share the raw proof-term syntax of `PNP.SoftLinearLogicCore`:
`promote args body` is resource-indexed functorial promotion and `letBang r scrut body` is
rank-`r` multiplexing (weakening at `r = 0`, dereliction at `r = 1`). -/
abbrev BLLTerm : Type := SLLTerm

/-- Digging operator `dig z : !_p !_q A` for `z : !_P A` with `p * q ≤ P`, written with the
otherwise ill-typed constructor stack `tApp ∘ inl`. -/
abbrev bllDig (z : BLLTerm) : BLLTerm := .tApp (.inl z)

/-- Contraction operator `contr z : !_p A ⊗ !_q A` for `z : !_P A` with `p + q ≤ P`, written
with the otherwise ill-typed constructor stack `tApp ∘ inr`. -/
abbrev bllContr (z : BLLTerm) : BLLTerm := .tApp (.inr z)

mutual
/-- Weighted typing judgment `HasBLLType Γ t A w` for second-order Bounded Linear Logic: the
proof term `t` proves `A` from the linear context `Γ` with Girard–Scedrov–Scott weight bound
`w`. Every rule carries slack `... ≤ w`, so weights may always be increased. -/
inductive HasBLLType : BLLCtx → BLLTerm → BLLTy → ResPoly → Prop
  | var {Γ : BLLCtx} {i : Nat} {A : BLLTy} {w : ResPoly} :
      IsSingletonCtx Γ i A → HasBLLType Γ (.var i) A w
  | unitI {Γ : BLLCtx} {w : ResPoly} :
      AllNone Γ → ResPolyLe 1 w → HasBLLType Γ .unitVal .one w
  | unitE {Γ₁ Γ₂ Γ : BLLCtx} {t u : BLLTerm} {C : BLLTy} {w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ t .one w₁ → HasBLLType Γ₂ u C w₂ →
      ResPolyLe (w₁ + w₂ + 1) w →
      HasBLLType Γ (.letUnit t u) C w
  | lolliI {Γ : BLLCtx} {A B : BLLTy} {u : BLLTerm} {w₁ w : ResPoly} :
      HasBLLType (some A :: Γ) u B w₁ → ResPolyLe (w₁ + 1) w →
      HasBLLType Γ (.lam u) (.lolli A B) w
  | lolliE {Γ₁ Γ₂ Γ : BLLCtx} {A B : BLLTy} {u v : BLLTerm} {w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ u (.lolli A B) w₁ → HasBLLType Γ₂ v A w₂ →
      ResPolyLe (w₁ + w₂ + 1) w →
      HasBLLType Γ (.app u v) B w
  | tensorI {Γ₁ Γ₂ Γ : BLLCtx} {A B : BLLTy} {u v : BLLTerm} {w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ u A w₁ → HasBLLType Γ₂ v B w₂ →
      ResPolyLe (w₁ + w₂ + 1) w →
      HasBLLType Γ (.pair u v) (.tensor A B) w
  | tensorE {Γ₁ Γ₂ Γ : BLLCtx} {A B C : BLLTy} {t u : BLLTerm} {w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ t (.tensor A B) w₁ →
      HasBLLType (some A :: some B :: Γ₂) u C w₂ →
      ResPolyLe (w₁ + w₂ + 1) w →
      HasBLLType Γ (.letPair t u) C w
  | oplusIL {Γ : BLLCtx} {A B : BLLTy} {t : BLLTerm} {w₁ w : ResPoly} :
      HasBLLType Γ t A w₁ → ResPolyLe (w₁ + 1) w →
      HasBLLType Γ (.inl t) (.oplus A B) w
  | oplusIR {Γ : BLLCtx} {A B : BLLTy} {t : BLLTerm} {w₁ w : ResPoly} :
      HasBLLType Γ t B w₁ → ResPolyLe (w₁ + 1) w →
      HasBLLType Γ (.inr t) (.oplus A B) w
  | oplusE {Γ₁ Γ₂ Γ : BLLCtx} {As : List BLLTy} {A B C : BLLTy}
      {env : List BLLTerm} {t u₁ u₂ : BLLTerm} {w₀ wₑ w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ t (.oplus A B) w₀ →
      HasBLLTypeList Γ₂ env As wₑ →
      HasBLLType (some A :: As.map some) u₁ C w₁ →
      HasBLLType (some B :: As.map some) u₂ C w₂ →
      ResPolyLe (wₑ + ResPoly.const env.length + w₀ + w₁ + w₂ + 1) w →
      HasBLLType Γ (.caseSum env t u₁ u₂) C w
  | forallI {Γ : BLLCtx} {A : BLLTy} {u : BLLTerm} {w₁ w : ResPoly} :
      HasBLLType (ctxTyShift0 Γ) u A w₁ → ResPolyLe (w₁ + 1) w →
      HasBLLType Γ (.tLam u) (.forallTy A) w
  | forallE {Γ : BLLCtx} {A : BLLTy} (S : BLLTy) {u : BLLTerm} {w₁ w : ResPoly} :
      HasBLLType Γ u (.forallTy A) w₁ → ResPolyLe (w₁ + 1) w →
      HasBLLType Γ (.tApp u) (tySubst0 S A) w
  | promote {Γ : BLLCtx} {As : List BLLTy} {B : BLLTy} {p : ResPoly}
      {args : List BLLTerm} {v : BLLTerm} {wₐ wᵥ w : ResPoly} :
      ResPolyLe 1 p →
      HasBLLTypeList Γ args (As.map (BLLTy.bang p)) wₐ →
      HasBLLType (As.map some) v B wᵥ →
      ResPolyLe (wₐ + ResPoly.const args.length + p * wᵥ + 1) w →
      HasBLLType Γ (.promote args v) (.bang p B) w
  | multiplex {Γ₁ Γ₂ Γ : BLLCtx} {A C : BLLTy} {p : ResPoly} (r : Nat) {z u : BLLTerm}
      {w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ z (.bang p A) w₁ →
      ResPolyLe (ResPoly.const r) p →
      HasBLLType (List.replicate r (some A) ++ Γ₂) u C w₂ →
      ResPolyLe (w₁ + w₂ + 1) w →
      HasBLLType Γ (.letBang r z u) C w
  | contr {Γ : BLLCtx} {A : BLLTy} {P : ResPoly} (p q : ResPoly) {z : BLLTerm}
      {w₁ w : ResPoly} :
      HasBLLType Γ z (.bang P A) w₁ →
      ResPolyLe 1 p → ResPolyLe 1 q → ResPolyLe (p + q) P →
      ResPolyLe (w₁ + 3) w →
      HasBLLType Γ (bllContr z) (.tensor (.bang p A) (.bang q A)) w
  | dig {Γ : BLLCtx} {A : BLLTy} {P : ResPoly} (p q : ResPoly) {z : BLLTerm}
      {w₁ w : ResPoly} :
      HasBLLType Γ z (.bang P A) w₁ →
      ResPolyLe 1 p → ResPolyLe 1 q → ResPolyLe (p * q) P →
      ResPolyLe (w₁ + p + 1) w →
      HasBLLType Γ (bllDig z) (.bang p (.bang q A)) w

/-- Linearly partitioned weighted list typing
`HasBLLTypeList Γ [t_0, ..., t_{m-1}] [A_0, ..., A_{m-1}] w` with total weight bound `w`. -/
inductive HasBLLTypeList : BLLCtx → List BLLTerm → List BLLTy → ResPoly → Prop
  | nil {Γ : BLLCtx} {w : ResPoly} :
      AllNone Γ → HasBLLTypeList Γ [] [] w
  | cons {Γ₁ Γ₂ Γ : BLLCtx} {t : BLLTerm} {ts : List BLLTerm} {A : BLLTy} {As : List BLLTy}
      {w₁ w₂ w : ResPoly} :
      CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ t A w₁ →
      HasBLLTypeList Γ₂ ts As w₂ →
      ResPolyLe (w₁ + w₂) w →
      HasBLLTypeList Γ (t :: ts) (A :: As) w
end

/-- Equal lengths of `ts` and `As` in `HasBLLTypeList Γ ts As w`. -/
theorem HasBLLTypeList.length_eq {Γ : BLLCtx} {ts : List BLLTerm} {As : List BLLTy}
    {w : ResPoly} (h : HasBLLTypeList Γ ts As w) : ts.length = As.length := by
  cases h with
  | nil _ => rfl
  | cons _ _ hts _ => exact congrArg Nat.succ hts.length_eq

/-- Simultaneous structural induction principle over `HasBLLType` and `HasBLLTypeList`. -/
theorem HasBLLType.inductWithList
    {P : BLLCtx → BLLTerm → BLLTy → ResPoly → Prop}
    {Q : BLLCtx → List BLLTerm → List BLLTy → ResPoly → Prop}
    (hVar : ∀ {Γ i A w}, IsSingletonCtx Γ i A → P Γ (.var i) A w)
    (hUnitI : ∀ {Γ w}, AllNone Γ → ResPolyLe 1 w → P Γ .unitVal .one w)
    (hUnitE : ∀ {Γ₁ Γ₂ Γ t u C w₁ w₂ w}, CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ t .one w₁ →
      HasBLLType Γ₂ u C w₂ → ResPolyLe (w₁ + w₂ + 1) w →
      P Γ₁ t .one w₁ → P Γ₂ u C w₂ → P Γ (.letUnit t u) C w)
    (hLolliI : ∀ {Γ A B u w₁ w}, HasBLLType (some A :: Γ) u B w₁ → ResPolyLe (w₁ + 1) w →
      P (some A :: Γ) u B w₁ → P Γ (.lam u) (.lolli A B) w)
    (hLolliE : ∀ {Γ₁ Γ₂ Γ A B u v w₁ w₂ w}, CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ u (.lolli A B) w₁ → HasBLLType Γ₂ v A w₂ → ResPolyLe (w₁ + w₂ + 1) w →
      P Γ₁ u (.lolli A B) w₁ → P Γ₂ v A w₂ → P Γ (.app u v) B w)
    (hTensorI : ∀ {Γ₁ Γ₂ Γ A B u v w₁ w₂ w}, CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ u A w₁ → HasBLLType Γ₂ v B w₂ → ResPolyLe (w₁ + w₂ + 1) w →
      P Γ₁ u A w₁ → P Γ₂ v B w₂ → P Γ (.pair u v) (.tensor A B) w)
    (hTensorE : ∀ {Γ₁ Γ₂ Γ A B C t u w₁ w₂ w}, CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ t (.tensor A B) w₁ → HasBLLType (some A :: some B :: Γ₂) u C w₂ →
      ResPolyLe (w₁ + w₂ + 1) w →
      P Γ₁ t (.tensor A B) w₁ → P (some A :: some B :: Γ₂) u C w₂ → P Γ (.letPair t u) C w)
    (hOplusIL : ∀ {Γ A B t w₁ w}, HasBLLType Γ t A w₁ → ResPolyLe (w₁ + 1) w →
      P Γ t A w₁ → P Γ (.inl t) (.oplus A B) w)
    (hOplusIR : ∀ {Γ A B t w₁ w}, HasBLLType Γ t B w₁ → ResPolyLe (w₁ + 1) w →
      P Γ t B w₁ → P Γ (.inr t) (.oplus A B) w)
    (hOplusE : ∀ {Γ₁ Γ₂ Γ : BLLCtx} {As : List BLLTy} {A B C : BLLTy}
      {env : List BLLTerm} {t u₁ u₂ : BLLTerm} {w₀ wₑ w₁ w₂ w : ResPoly},
      CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ t (.oplus A B) w₀ → HasBLLTypeList Γ₂ env As wₑ →
      HasBLLType (some A :: As.map some) u₁ C w₁ → HasBLLType (some B :: As.map some) u₂ C w₂ →
      ResPolyLe (wₑ + ResPoly.const env.length + w₀ + w₁ + w₂ + 1) w →
      P Γ₁ t (.oplus A B) w₀ → Q Γ₂ env As wₑ →
      P (some A :: As.map some) u₁ C w₁ → P (some B :: As.map some) u₂ C w₂ →
      P Γ (.caseSum env t u₁ u₂) C w)
    (hForallI : ∀ {Γ A u w₁ w}, HasBLLType (ctxTyShift0 Γ) u A w₁ → ResPolyLe (w₁ + 1) w →
      P (ctxTyShift0 Γ) u A w₁ → P Γ (.tLam u) (.forallTy A) w)
    (hForallE : ∀ {Γ A} (S : BLLTy) {u w₁ w}, HasBLLType Γ u (.forallTy A) w₁ →
      ResPolyLe (w₁ + 1) w → P Γ u (.forallTy A) w₁ → P Γ (.tApp u) (tySubst0 S A) w)
    (hProm : ∀ {Γ : BLLCtx} {As : List BLLTy} {B : BLLTy} {p : ResPoly}
      {args : List BLLTerm} {v : BLLTerm} {wₐ wᵥ w : ResPoly},
      ResPolyLe 1 p → HasBLLTypeList Γ args (As.map (BLLTy.bang p)) wₐ →
      HasBLLType (As.map some) v B wᵥ →
      ResPolyLe (wₐ + ResPoly.const args.length + p * wᵥ + 1) w →
      Q Γ args (As.map (BLLTy.bang p)) wₐ → P (As.map some) v B wᵥ →
      P Γ (.promote args v) (.bang p B) w)
    (hMux : ∀ {Γ₁ Γ₂ Γ A C p} (r : Nat) {z u w₁ w₂ w}, CtxSplit Γ₁ Γ₂ Γ →
      HasBLLType Γ₁ z (.bang p A) w₁ → ResPolyLe (ResPoly.const r) p →
      HasBLLType (List.replicate r (some A) ++ Γ₂) u C w₂ → ResPolyLe (w₁ + w₂ + 1) w →
      P Γ₁ z (.bang p A) w₁ → P (List.replicate r (some A) ++ Γ₂) u C w₂ →
      P Γ (.letBang r z u) C w)
    (hContr : ∀ {Γ A P'} (p q : ResPoly) {z w₁ w}, HasBLLType Γ z (.bang P' A) w₁ →
      ResPolyLe 1 p → ResPolyLe 1 q → ResPolyLe (p + q) P' → ResPolyLe (w₁ + 3) w →
      P Γ z (.bang P' A) w₁ → P Γ (bllContr z) (.tensor (.bang p A) (.bang q A)) w)
    (hDig : ∀ {Γ A P'} (p q : ResPoly) {z w₁ w}, HasBLLType Γ z (.bang P' A) w₁ →
      ResPolyLe 1 p → ResPolyLe 1 q → ResPolyLe (p * q) P' → ResPolyLe (w₁ + p + 1) w →
      P Γ z (.bang P' A) w₁ → P Γ (bllDig z) (.bang p (.bang q A)) w)
    (hNil : ∀ {Γ w}, AllNone Γ → Q Γ [] [] w)
    (hCons : ∀ {Γ₁ Γ₂ Γ t ts A As w₁ w₂ w}, CtxSplit Γ₁ Γ₂ Γ → HasBLLType Γ₁ t A w₁ →
      HasBLLTypeList Γ₂ ts As w₂ → ResPolyLe (w₁ + w₂) w →
      P Γ₁ t A w₁ → Q Γ₂ ts As w₂ → Q Γ (t :: ts) (A :: As) w) :
    (∀ {Γ t A w}, HasBLLType Γ t A w → P Γ t A w) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w → Q Γ ts As w) := by
  refine ⟨?_, ?_⟩
  · intro Γ t A w h
    exact @HasBLLType.rec (fun Γ t A w _ => P Γ t A w) (fun Γ ts As w _ => Q Γ ts As w)
      hVar hUnitI hUnitE hLolliI hLolliE hTensorI hTensorE hOplusIL hOplusIR hOplusE
      hForallI hForallE hProm hMux hContr hDig hNil hCons Γ t A w h
  · intro Γ ts As w h
    exact @HasBLLTypeList.rec (fun Γ t A w _ => P Γ t A w) (fun Γ ts As w _ => Q Γ ts As w)
      hVar hUnitI hUnitE hLolliI hLolliE hTensorI hTensorE hOplusIL hOplusIR hOplusE
      hForallI hForallE hProm hMux hContr hDig hNil hCons Γ ts As w h

/-- Weights are upper bounds: any `HasBLLType` derivation can be re-indexed at a larger
weight polynomial. -/
theorem HasBLLType.weaken {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w w' : ResPoly}
    (h : HasBLLType Γ t A w) (hle : ResPolyLe w w') : HasBLLType Γ t A w' := by
  cases h with
  | var hs => exact .var hs
  | unitI hn hw => exact .unitI hn (hw.trans hle)
  | unitE hsp ht hu hw => exact .unitE hsp ht hu (hw.trans hle)
  | lolliI hu hw => exact .lolliI hu (hw.trans hle)
  | lolliE hsp hu hv hw => exact .lolliE hsp hu hv (hw.trans hle)
  | tensorI hsp hu hv hw => exact .tensorI hsp hu hv (hw.trans hle)
  | tensorE hsp ht hu hw => exact .tensorE hsp ht hu (hw.trans hle)
  | oplusIL ht hw => exact .oplusIL ht (hw.trans hle)
  | oplusIR ht hw => exact .oplusIR ht (hw.trans hle)
  | oplusE hsp ht henv hu₁ hu₂ hw => exact .oplusE hsp ht henv hu₁ hu₂ (hw.trans hle)
  | forallI hu hw => exact .forallI hu (hw.trans hle)
  | forallE S hu hw => exact .forallE S hu (hw.trans hle)
  | promote hp hargs hv hw => exact .promote hp hargs hv (hw.trans hle)
  | multiplex r hsp hz hr hu hw => exact .multiplex r hsp hz hr hu (hw.trans hle)
  | contr p q hz hp hq hpq hw => exact .contr p q hz hp hq hpq (hw.trans hle)
  | dig p q hz hp hq hpq hw => exact .dig p q hz hp hq hpq (hw.trans hle)

/-- Weights of list typings are upper bounds as well. -/
theorem HasBLLTypeList.weaken {Γ : BLLCtx} {ts : List BLLTerm} {As : List BLLTy}
    {w w' : ResPoly} (h : HasBLLTypeList Γ ts As w) (hle : ResPolyLe w w') :
    HasBLLTypeList Γ ts As w' := by
  cases h with
  | nil hn => exact .nil hn
  | cons hsp ht hts hw => exact .cons hsp ht hts (hw.trans hle)

/-- Every well-typed `BLL2` term uses each free variable `x` exactly `ctxSlotWeight Γ x` times
(`1` time if `Γ[x]? = some (some A)` and `0` times otherwise), and satisfies
`closedAt Γ.length`. -/
theorem hasBLLType_occCount_and_closed :
    (∀ {Γ t A w}, HasBLLType Γ t A w →
      (∀ x, occCount x t = ctxSlotWeight Γ x) ∧ closedAt Γ.length t = true) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w →
      (∀ x, occCountList x ts = ctxSlotWeight Γ x) ∧ closedAtList Γ.length ts = true) := by
  apply HasBLLType.inductWithList
  · intro Γ i A _ hs
    refine ⟨fun x => ?_, ?_⟩
    · simp [occCount, hs.slotWeight_eq x]
    · simp only [closedAt, decide_eq_true_eq]
      induction hs with
      | head _ => exact Nat.zero_lt_succ _
      | tail _ ih => exact Nat.succ_lt_succ ih
  · intro Γ _ hn _
    exact ⟨fun x => (hn.slotWeight_zero x).symm, rfl⟩
  · intro Γ₁ Γ₂ Γ t u C _ _ _ hsp _ _ _ iht ihu
    have hlen := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · simp only [occCount, iht.1 x, ihu.1 x, hsp.slotWeight_add x]
    · simp [closedAt, hlen.1 ▸ iht.2, hlen.2 ▸ ihu.2]
  · intro Γ A B u _ _ _ _ ihu
    refine ⟨fun x => ?_, ?_⟩
    · simpa [occCount, ctxSlotWeight] using ihu.1 (x + 1)
    · simpa [closedAt] using ihu.2
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ _ ihu ihv
    have hlen := hsp.length_eq
    refine ⟨fun x => by simp [occCount, ihu.1 x, ihv.1 x, hsp.slotWeight_add x], ?_⟩
    · simp [closedAt, hlen.1 ▸ ihu.2, hlen.2 ▸ ihv.2]
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ _ ihu ihv
    have hlen := hsp.length_eq
    refine ⟨fun x => by simp [occCount, ihu.1 x, ihv.1 x, hsp.slotWeight_add x], ?_⟩
    · simp [closedAt, hlen.1 ▸ ihu.2, hlen.2 ▸ ihv.2]
  · intro Γ₁ Γ₂ Γ A B C t u _ _ _ hsp _ _ _ iht ihu
    have hlen := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have hu := ihu.1 (x + 2)
      simp only [ctxSlotWeight] at hu
      simp [occCount, iht.1 x, hu, ← hsp.slotWeight_add x]
      rfl
    · have hu2 : closedAt (Γ₂.length + 2) u = true := ihu.2
      simp [closedAt, hlen.1 ▸ iht.2, hlen.2 ▸ hu2]
  · intro Γ A B t _ _ _ _ iht
    exact ⟨fun x => iht.1 x, iht.2⟩
  · intro Γ A B t _ _ _ _ iht
    exact ⟨fun x => iht.1 x, iht.2⟩
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ _ _ _ _ _ hsp _ henv _ _ _ iht ihenv ihu₁ ihu₂
    have hlen := hsp.length_eq
    have henvLen : env.length = As.length := henv.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · rw [occCount, ihenv.1 x, iht.1 x, Nat.add_comm, hsp.slotWeight_add x]
    · have hc1 : closedAt (env.length + 1) u₁ = true := by
        simpa [henvLen] using ihu₁.2
      have hc2 : closedAt (env.length + 1) u₂ = true := by
        simpa [henvLen] using ihu₂.2
      simp [closedAt, hlen.2 ▸ ihenv.2, hlen.1 ▸ iht.2, hc1, hc2]
  · intro Γ A u _ _ _ _ ihu
    refine ⟨fun x => ?_, ?_⟩
    · rw [occCount, ihu.1 x]
      simp only [ctxSlotWeight, ctxTyShift0, List.getElem?_map]
      cases Γ[x]? with
      | none => rfl
      | some o => cases o <;> rfl
    · simpa [closedAt, ctxTyShift0] using ihu.2
  · intro Γ A S u _ _ _ _ ihu
    exact ⟨fun x => ihu.1 x, ihu.2⟩
  · intro Γ As B p args v _ _ _ _ hargs _ _ ihargs ihv
    have hlen : args.length = As.length := by
      simpa using hargs.length_eq
    refine ⟨fun x => ihargs.1 x, ?_⟩
    · have hv : closedAt args.length v = true := by simpa [hlen] using ihv.2
      simp [closedAt, ihargs.2, hv]
  · intro Γ₁ Γ₂ Γ A C p r z u _ _ _ hsp _ _ _ _ ihz ihu
    have hlen := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have hu := ihu.1 (x + r)
      have hslot : ctxSlotWeight (List.replicate r (some A) ++ Γ₂) (x + r) =
          ctxSlotWeight Γ₂ x := by
        simp [ctxSlotWeight, replicate_append_getElem]
      rw [occCount, ihz.1 x, hu, hslot, hsp.slotWeight_add x]
    · have hu2 : closedAt (Γ₂.length + r) u = true := by
        simpa [Nat.add_comm] using ihu.2
      simp [closedAt, hlen.1 ▸ ihz.2, hlen.2 ▸ hu2]
  · intro Γ A P' p q z _ _ _ _ _ _ _ ihz
    exact ⟨fun x => ihz.1 x, ihz.2⟩
  · intro Γ A P' p q z _ _ _ _ _ _ _ ihz
    exact ⟨fun x => ihz.1 x, ihz.2⟩
  · intro Γ _ hn
    exact ⟨fun x => (hn.slotWeight_zero x).symm, rfl⟩
  · intro Γ₁ Γ₂ Γ t ts A As _ _ _ hsp _ _ _ iht ihts
    have hlen := hsp.length_eq
    refine ⟨fun x => by simp [occCountList, iht.1 x, ihts.1 x, hsp.slotWeight_add x], ?_⟩
    · simp [closedAtList, hlen.1 ▸ iht.2, hlen.2 ▸ ihts.2]

/-- Every free variable of a well-typed `BLL2` term occurs at most once. -/
theorem hasBLLType_occCount_le_one {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (x : Nat) : occCount x t ≤ 1 := by
  rw [(hasBLLType_occCount_and_closed.1 ht).1 x]
  unfold ctxSlotWeight
  cases Γ[x]? with
  | none => exact Nat.zero_le 1
  | some o =>
      cases o with
      | none => exact Nat.zero_le 1
      | some _ => exact Nat.le_refl 1

/-! ## Section 5: Cut-Elimination (`BLLStep`) -/

/-- Substitution map merging a promoted head argument with body `w` over `k` arguments into
the enclosing box body: variable `0` receives `w` (whose variables `0 .. k - 1` now address the
spliced arguments), and every other variable `i + 1` is shifted to `i + k`. -/
def mergeSubstMap (k : Nat) (w : BLLTerm) : Nat → BLLTerm
  | 0 => w
  | i + 1 => .var (i + k)

/-- Head merging: compose the promoted head argument `promote bs w` into the enclosing box
`promote (promote bs w :: rest) v`, yielding `promote (bs ++ rest) v[w / 0]`. -/
def mergeHead (bs : List BLLTerm) (w : BLLTerm) (rest : List BLLTerm) (v : BLLTerm) : BLLTerm :=
  .promote (bs ++ rest) (subst (mergeSubstMap bs.length w) v)

/-- The nine soft root contractions shared with `SLLStep`: linear β-contractions, rank-`r`
multiplexing against a promoted box, and the two commuting conversions. -/
inductive BLLSoftRoot : BLLTerm → BLLTerm → Prop
  | betaUnit {u : BLLTerm} :
      BLLSoftRoot (.letUnit .unitVal u) u
  | betaLam {u v : BLLTerm} :
      occCount 0 u ≤ 1 →
      BLLSoftRoot (.app (.lam u) v) (subst1 v u)
  | betaPair {v₁ v₂ u : BLLTerm} :
      occCount 0 u ≤ 1 → occCount 1 u ≤ 1 →
      BLLSoftRoot (.letPair (.pair v₁ v₂) u) (subst2 v₁ v₂ u)
  | betaInl {env : List BLLTerm} {v u₁ u₂ : BLLTerm} :
      occCount 0 u₁ ≤ 1 →
      (∀ i < env.length, occCount (i + 1) u₁ ≤ 1) →
      closedAt (env.length + 1) u₁ = true →
      BLLSoftRoot (.caseSum env (.inl v) u₁ u₂) (substCase v env u₁)
  | betaInr {env : List BLLTerm} {v u₁ u₂ : BLLTerm} :
      occCount 0 u₂ ≤ 1 →
      (∀ i < env.length, occCount (i + 1) u₂ ≤ 1) →
      closedAt (env.length + 1) u₂ = true →
      BLLSoftRoot (.caseSum env (.inr v) u₁ u₂) (substCase v env u₂)
  | betaTy {u : BLLTerm} :
      BLLSoftRoot (.tApp (.tLam u)) u
  | betaBang {r : Nat} {args : List BLLTerm} {v u : BLLTerm} :
      (∀ j < r, occCount j u ≤ 1) →
      closedAt args.length v = true →
      BLLSoftRoot (.letBang r (.promote args v) u) (reduceBang r args v u)
  | commBangApp {r : Nat} {z u v : BLLTerm} :
      BLLSoftRoot (.app (.letBang r z u) v) (.letBang r z (.app u (rename (· + r) v)))
  | commBangPair {r : Nat} {z u w : BLLTerm} :
      BLLSoftRoot (.letPair (.letBang r z u) w)
        (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w)))

/-- The four structural root contractions of `BLL2`: contraction and digging of a closed box,
and head merging of a promoted argument into a box that is being contracted or dug. -/
inductive BLLStructRoot : BLLTerm → BLLTerm → Prop
  | contrBox {v : BLLTerm} :
      closedAt 0 v = true →
      BLLStructRoot (bllContr (.promote [] v)) (.pair (.promote [] v) (.promote [] v))
  | digBox {v : BLLTerm} :
      closedAt 0 v = true →
      BLLStructRoot (bllDig (.promote [] v)) (.promote [] (.promote [] v))
  | mergeContr {bs rest : List BLLTerm} {w v : BLLTerm} :
      closedAt bs.length w = true →
      closedAt (rest.length + 1) v = true →
      occCount 0 v ≤ 1 →
      BLLStructRoot (bllContr (.promote (.promote bs w :: rest) v))
        (bllContr (mergeHead bs w rest v))
  | mergeDig {bs rest : List BLLTerm} {w v : BLLTerm} :
      closedAt bs.length w = true →
      closedAt (rest.length + 1) v = true →
      occCount 0 v ≤ 1 →
      BLLStructRoot (bllDig (.promote (.promote bs w :: rest) v))
        (bllDig (mergeHead bs w rest v))

/-- All thirteen `BLL2` root contractions. -/
def BLLRoot (t t' : BLLTerm) : Prop :=
  BLLSoftRoot t t' ∨ BLLStructRoot t t'

/-- Congruence closure `CongStep R` of a root contraction relation `R` under every proof-term
constructor (list positions are addressed by an explicit prefix and suffix). -/
inductive CongStep (R : BLLTerm → BLLTerm → Prop) : BLLTerm → BLLTerm → Prop
  | root {t t' : BLLTerm} :
      R t t' → CongStep R t t'
  | stepLetUnitL {t t' u : BLLTerm} :
      CongStep R t t' → CongStep R (.letUnit t u) (.letUnit t' u)
  | stepLetUnitR {t u u' : BLLTerm} :
      CongStep R u u' → CongStep R (.letUnit t u) (.letUnit t u')
  | stepLam {u u' : BLLTerm} :
      CongStep R u u' → CongStep R (.lam u) (.lam u')
  | stepAppL {u u' v : BLLTerm} :
      CongStep R u u' → CongStep R (.app u v) (.app u' v)
  | stepAppR {u v v' : BLLTerm} :
      CongStep R v v' → CongStep R (.app u v) (.app u v')
  | stepPairL {u u' v : BLLTerm} :
      CongStep R u u' → CongStep R (.pair u v) (.pair u' v)
  | stepPairR {u v v' : BLLTerm} :
      CongStep R v v' → CongStep R (.pair u v) (.pair u v')
  | stepLetPairL {t t' u : BLLTerm} :
      CongStep R t t' → CongStep R (.letPair t u) (.letPair t' u)
  | stepLetPairR {t u u' : BLLTerm} :
      CongStep R u u' → CongStep R (.letPair t u) (.letPair t u')
  | stepInl {t t' : BLLTerm} :
      CongStep R t t' → CongStep R (.inl t) (.inl t')
  | stepInr {t t' : BLLTerm} :
      CongStep R t t' → CongStep R (.inr t) (.inr t')
  | stepCaseEnv {pre post : List BLLTerm} {e e' t u₁ u₂ : BLLTerm} :
      CongStep R e e' →
      CongStep R (.caseSum (pre ++ e :: post) t u₁ u₂) (.caseSum (pre ++ e' :: post) t u₁ u₂)
  | stepCaseScrut {env : List BLLTerm} {t t' u₁ u₂ : BLLTerm} :
      CongStep R t t' → CongStep R (.caseSum env t u₁ u₂) (.caseSum env t' u₁ u₂)
  | stepCaseL {env : List BLLTerm} {t u₁ u₁' u₂ : BLLTerm} :
      CongStep R u₁ u₁' → CongStep R (.caseSum env t u₁ u₂) (.caseSum env t u₁' u₂)
  | stepCaseR {env : List BLLTerm} {t u₁ u₂ u₂' : BLLTerm} :
      CongStep R u₂ u₂' → CongStep R (.caseSum env t u₁ u₂) (.caseSum env t u₁ u₂')
  | stepTLam {u u' : BLLTerm} :
      CongStep R u u' → CongStep R (.tLam u) (.tLam u')
  | stepTApp {u u' : BLLTerm} :
      CongStep R u u' → CongStep R (.tApp u) (.tApp u')
  | stepPromoteArgs {pre post : List BLLTerm} {a a' v : BLLTerm} :
      CongStep R a a' →
      CongStep R (.promote (pre ++ a :: post) v) (.promote (pre ++ a' :: post) v)
  | stepPromoteBody {args : List BLLTerm} {v v' : BLLTerm} :
      CongStep R v v' → CongStep R (.promote args v) (.promote args v')
  | stepBangScrut {r : Nat} {z z' u : BLLTerm} :
      CongStep R z z' → CongStep R (.letBang r z u) (.letBang r z' u)
  | stepBangBody {r : Nat} {z u u' : BLLTerm} :
      CongStep R u u' → CongStep R (.letBang r z u) (.letBang r z u')

/-- One-step cut-elimination `BLLStep t t'` for `BLL2` proof terms: the congruence closure of
all thirteen root contractions. -/
abbrev BLLStep : BLLTerm → BLLTerm → Prop := CongStep BLLRoot

/-- One-step soft reduction: the congruence closure of the nine soft root contractions. -/
abbrev BLLSoftStep : BLLTerm → BLLTerm → Prop := CongStep BLLSoftRoot

/-- One-step structural reduction: the congruence closure of the four structural root
contractions (contraction, digging, and head merging). -/
abbrev BLLStructStep : BLLTerm → BLLTerm → Prop := CongStep BLLStructRoot

/-- `CongStep` is monotone in its root relation. -/
theorem CongStep.mono {R S : BLLTerm → BLLTerm → Prop} (hRS : ∀ {a b}, R a b → S a b)
    {t t' : BLLTerm} (h : CongStep R t t') : CongStep S t t' := by
  induction h with
  | root hr => exact .root (hRS hr)
  | stepLetUnitL _ ih => exact .stepLetUnitL ih
  | stepLetUnitR _ ih => exact .stepLetUnitR ih
  | stepLam _ ih => exact .stepLam ih
  | stepAppL _ ih => exact .stepAppL ih
  | stepAppR _ ih => exact .stepAppR ih
  | stepPairL _ ih => exact .stepPairL ih
  | stepPairR _ ih => exact .stepPairR ih
  | stepLetPairL _ ih => exact .stepLetPairL ih
  | stepLetPairR _ ih => exact .stepLetPairR ih
  | stepInl _ ih => exact .stepInl ih
  | stepInr _ ih => exact .stepInr ih
  | stepCaseEnv _ ih => exact .stepCaseEnv ih
  | stepCaseScrut _ ih => exact .stepCaseScrut ih
  | stepCaseL _ ih => exact .stepCaseL ih
  | stepCaseR _ ih => exact .stepCaseR ih
  | stepTLam _ ih => exact .stepTLam ih
  | stepTApp _ ih => exact .stepTApp ih
  | stepPromoteArgs _ ih => exact .stepPromoteArgs ih
  | stepPromoteBody _ ih => exact .stepPromoteBody ih
  | stepBangScrut _ ih => exact .stepBangScrut ih
  | stepBangBody _ ih => exact .stepBangBody ih

/-- Every soft step is a `BLLStep`. -/
theorem BLLSoftStep.toBLLStep {t t' : BLLTerm} (h : BLLSoftStep t t') : BLLStep t t' :=
  h.mono Or.inl

/-- Every structural step is a `BLLStep`. -/
theorem BLLStructStep.toBLLStep {t t' : BLLTerm} (h : BLLStructStep t t') : BLLStep t t' :=
  h.mono Or.inr

/-- Every `BLLStep` is either a soft step or a structural step. -/
theorem BLLStep.soft_or_struct {t t' : BLLTerm} (h : BLLStep t t') :
    BLLSoftStep t t' ∨ BLLStructStep t t' := by
  induction h with
  | root hr => exact hr.elim (fun h => .inl (.root h)) (fun h => .inr (.root h))
  | stepLetUnitL _ ih => exact ih.elim (fun h => .inl (.stepLetUnitL h)) (fun h => .inr (.stepLetUnitL h))
  | stepLetUnitR _ ih => exact ih.elim (fun h => .inl (.stepLetUnitR h)) (fun h => .inr (.stepLetUnitR h))
  | stepLam _ ih => exact ih.elim (fun h => .inl (.stepLam h)) (fun h => .inr (.stepLam h))
  | stepAppL _ ih => exact ih.elim (fun h => .inl (.stepAppL h)) (fun h => .inr (.stepAppL h))
  | stepAppR _ ih => exact ih.elim (fun h => .inl (.stepAppR h)) (fun h => .inr (.stepAppR h))
  | stepPairL _ ih => exact ih.elim (fun h => .inl (.stepPairL h)) (fun h => .inr (.stepPairL h))
  | stepPairR _ ih => exact ih.elim (fun h => .inl (.stepPairR h)) (fun h => .inr (.stepPairR h))
  | stepLetPairL _ ih => exact ih.elim (fun h => .inl (.stepLetPairL h)) (fun h => .inr (.stepLetPairL h))
  | stepLetPairR _ ih => exact ih.elim (fun h => .inl (.stepLetPairR h)) (fun h => .inr (.stepLetPairR h))
  | stepInl _ ih => exact ih.elim (fun h => .inl (.stepInl h)) (fun h => .inr (.stepInl h))
  | stepInr _ ih => exact ih.elim (fun h => .inl (.stepInr h)) (fun h => .inr (.stepInr h))
  | stepCaseEnv _ ih => exact ih.elim (fun h => .inl (.stepCaseEnv h)) (fun h => .inr (.stepCaseEnv h))
  | stepCaseScrut _ ih => exact ih.elim (fun h => .inl (.stepCaseScrut h)) (fun h => .inr (.stepCaseScrut h))
  | stepCaseL _ ih => exact ih.elim (fun h => .inl (.stepCaseL h)) (fun h => .inr (.stepCaseL h))
  | stepCaseR _ ih => exact ih.elim (fun h => .inl (.stepCaseR h)) (fun h => .inr (.stepCaseR h))
  | stepTLam _ ih => exact ih.elim (fun h => .inl (.stepTLam h)) (fun h => .inr (.stepTLam h))
  | stepTApp _ ih => exact ih.elim (fun h => .inl (.stepTApp h)) (fun h => .inr (.stepTApp h))
  | stepPromoteArgs _ ih =>
      exact ih.elim (fun h => .inl (.stepPromoteArgs h)) (fun h => .inr (.stepPromoteArgs h))
  | stepPromoteBody _ ih =>
      exact ih.elim (fun h => .inl (.stepPromoteBody h)) (fun h => .inr (.stepPromoteBody h))
  | stepBangScrut _ ih => exact ih.elim (fun h => .inl (.stepBangScrut h)) (fun h => .inr (.stepBangScrut h))
  | stepBangBody _ ih => exact ih.elim (fun h => .inl (.stepBangBody h)) (fun h => .inr (.stepBangBody h))

/-- Every soft root contraction is an `SLLStep`. -/
theorem BLLSoftRoot.toSLLStep {t t' : BLLTerm} (h : BLLSoftRoot t t') : SLLStep t t' := by
  cases h with
  | betaUnit => exact .betaUnit
  | betaLam h0 => exact .betaLam h0
  | betaPair h0 h1 => exact .betaPair h0 h1
  | betaInl h0 he hc => exact .betaInl h0 he hc
  | betaInr h0 he hc => exact .betaInr h0 he hc
  | betaTy => exact .betaTy
  | betaBang ho hc => exact .betaBang ho hc
  | commBangApp => exact .commBangApp
  | commBangPair => exact .commBangPair

/-- Replacing one element of a list by an `SLLStep` reduct is an `SLLStepList` step. -/
theorem sllStepList_of_position {e e' : BLLTerm} (h : SLLStep e e') (post : List BLLTerm) :
    ∀ pre : List BLLTerm, SLLStepList (pre ++ e :: post) (pre ++ e' :: post)
  | [] => .head h
  | _ :: pre => .tail (sllStepList_of_position h post pre)

/-- Every soft step is an `SLLStep`: the soft fragment of `BLLStep` is exactly Lafont's soft
cut-elimination. -/
theorem BLLSoftStep.toSLLStep {t t' : BLLTerm} (h : BLLSoftStep t t') : SLLStep t t' := by
  induction h with
  | root hr => exact hr.toSLLStep
  | stepLetUnitL _ ih => exact .stepLetUnitL ih
  | stepLetUnitR _ ih => exact .stepLetUnitR ih
  | stepLam _ ih => exact .stepLam ih
  | stepAppL _ ih => exact .stepAppL ih
  | stepAppR _ ih => exact .stepAppR ih
  | stepPairL _ ih => exact .stepPairL ih
  | stepPairR _ ih => exact .stepPairR ih
  | stepLetPairL _ ih => exact .stepLetPairL ih
  | stepLetPairR _ ih => exact .stepLetPairR ih
  | stepInl _ ih => exact .stepInl ih
  | stepInr _ ih => exact .stepInr ih
  | stepCaseEnv _ ih => exact .stepCaseEnv (sllStepList_of_position ih _ _)
  | stepCaseScrut _ ih => exact .stepCaseScrut ih
  | stepCaseL _ ih => exact .stepCaseL ih
  | stepCaseR _ ih => exact .stepCaseR ih
  | stepTLam _ ih => exact .stepTLam ih
  | stepTApp _ ih => exact .stepTApp ih
  | stepPromoteArgs _ ih => exact .stepPromoteArgs (sllStepList_of_position ih _ _)
  | stepPromoteBody _ ih => exact .stepPromoteBody ih
  | stepBangScrut _ ih => exact .stepBangScrut ih
  | stepBangBody _ ih => exact .stepBangBody ih

/-- Every `SLLStep` is a soft step, and every `SLLStepList` step rewrites exactly one list
position by a soft step. -/
theorem sllStep_toBLLSoftStep :
    (∀ {t t' : BLLTerm}, SLLStep t t' → BLLSoftStep t t') ∧
    (∀ {ts ts' : List BLLTerm}, SLLStepList ts ts' →
      ∃ pre e e' post, ts = pre ++ e :: post ∧ ts' = pre ++ e' :: post ∧ BLLSoftStep e e') := by
  apply SLLStep.inductWithList
    (P := fun t t' _ => BLLSoftStep t t')
    (Q := fun ts ts' _ =>
      ∃ pre e e' post, ts = pre ++ e :: post ∧ ts' = pre ++ e' :: post ∧ BLLSoftStep e e')
  · intro _
    exact .root .betaUnit
  · intro _ _ h0
    exact .root (.betaLam h0)
  · intro _ _ _ h0 h1
    exact .root (.betaPair h0 h1)
  · intro _ _ _ _ h0 he hc
    exact .root (.betaInl h0 he hc)
  · intro _ _ _ _ h0 he hc
    exact .root (.betaInr h0 he hc)
  · intro _
    exact .root .betaTy
  · intro _ _ _ _ ho hc
    exact .root (.betaBang ho hc)
  · intro _ _ _ _
    exact .root .commBangApp
  · intro _ _ _ _
    exact .root .commBangPair
  · intro _ _ _ _ ih
    exact .stepLetUnitL ih
  · intro _ _ _ _ ih
    exact .stepLetUnitR ih
  · intro _ _ _ ih
    exact .stepLam ih
  · intro _ _ _ _ ih
    exact .stepAppL ih
  · intro _ _ _ _ ih
    exact .stepAppR ih
  · intro _ _ _ _ ih
    exact .stepPairL ih
  · intro _ _ _ _ ih
    exact .stepPairR ih
  · intro _ _ _ _ ih
    exact .stepLetPairL ih
  · intro _ _ _ _ ih
    exact .stepLetPairR ih
  · intro _ _ _ ih
    exact .stepInl ih
  · intro _ _ _ ih
    exact .stepInr ih
  · intro _ _ _ _ _ _ ih
    obtain ⟨pre, e, e', post, rfl, rfl, he⟩ := ih
    exact .stepCaseEnv he
  · intro _ _ _ _ _ _ ih
    exact .stepCaseScrut ih
  · intro _ _ _ _ _ _ ih
    exact .stepCaseL ih
  · intro _ _ _ _ _ _ ih
    exact .stepCaseR ih
  · intro _ _ _ ih
    exact .stepTLam ih
  · intro _ _ _ ih
    exact .stepTApp ih
  · intro _ _ _ _ ih
    obtain ⟨pre, e, e', post, rfl, rfl, he⟩ := ih
    exact .stepPromoteArgs he
  · intro _ _ _ _ ih
    exact .stepPromoteBody ih
  · intro _ _ _ _ _ ih
    exact .stepBangScrut ih
  · intro _ _ _ _ _ ih
    exact .stepBangBody ih
  · intro t t' ts _ ih
    exact ⟨[], t, t', ts, rfl, rfl, ih⟩
  · intro t ts ts' _ ih
    obtain ⟨pre, e, e', post, rfl, rfl, he⟩ := ih
    exact ⟨t :: pre, e, e', post, rfl, rfl, he⟩

/-- Every `SLLStep` is a `BLLStep`. -/
theorem sllStep_toBLLStep {t t' : BLLTerm} (h : SLLStep t t') : BLLStep t t' :=
  (sllStep_toBLLSoftStep.1 h).toBLLStep

/-- Counted multi-step reduction `BLLSteps t n t'` (`t` reduces to `t'` in exactly `n` steps). -/
inductive BLLSteps : BLLTerm → Nat → BLLTerm → Prop
  | refl (t : BLLTerm) : BLLSteps t 0 t
  | step {t₁ t₂ t₃ : BLLTerm} {n : Nat} :
      BLLStep t₁ t₂ → BLLSteps t₂ n t₃ → BLLSteps t₁ (n + 1) t₃

/-- Existential multi-step reduction `t →* t'`. -/
def BLLReducesTo (t t' : BLLTerm) : Prop :=
  ∃ n, BLLSteps t n t'

/-- A `BLL2` proof term is normal when no `BLLStep` applies to it. -/
def BLLNormal (t : BLLTerm) : Prop :=
  ∀ t', ¬ BLLStep t t'

/-- Transitivity of counted multi-step reduction. -/
theorem bllSteps_trans {t₁ t₂ t₃ : BLLTerm} {m n : Nat}
    (h₁ : BLLSteps t₁ m t₂) (h₂ : BLLSteps t₂ n t₃) : BLLSteps t₁ (m + n) t₃ := by
  induction h₁ with
  | refl _ =>
      simpa using h₂
  | step hs _ ih =>
      have h := BLLSteps.step hs (ih h₂)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- A single `BLLStep` is a one-step reduction. -/
theorem bllSteps_single {t t' : BLLTerm} (h : BLLStep t t') : BLLSteps t 1 t' :=
  .step h (.refl t')

/-- Every counted `SLLSteps` reduction is a counted `BLLSteps` reduction. -/
theorem sllSteps_toBLLSteps {t t' : BLLTerm} {n : Nat} (h : SLLSteps t n t') :
    BLLSteps t n t' := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (sllStep_toBLLStep hs) ih

/-! ## Section 6: Deterministic Structural Reduction Strategy -/

/-- Unchecked root-level structural contraction matching the four `BLLStructRoot` rules
without runtime closedness or linearity checks. -/
def bllStructContract? : BLLTerm → Option BLLTerm
  | .tApp (.inr (.promote [] v)) => some (.pair (.promote [] v) (.promote [] v))
  | .tApp (.inl (.promote [] v)) => some (.promote [] (.promote [] v))
  | .tApp (.inr (.promote (.promote bs w :: rest) v)) => some (bllContr (mergeHead bs w rest v))
  | .tApp (.inl (.promote (.promote bs w :: rest) v)) => some (bllDig (mergeHead bs w rest v))
  | _ => none

/-- Combine two optional single-step results, preferring the left one. -/
def bllStepOr2 {α β γ : Type} (f : α → γ) (g : β → γ) (oa : Option α) (ob : Option β) :
    Option γ :=
  match oa with
  | some a => some (f a)
  | none => ob.map g

mutual
/-- Unchecked leftmost-outermost structural single-step reducer in preorder traversal order
(visiting the scrutinee of `caseSum` before its shared environment). -/
def bllStructNext (t : BLLTerm) : Option BLLTerm :=
  match bllStructContract? t with
  | some t' => some t'
  | none =>
      match t with
      | .var _ | .unitVal => none
      | .letUnit a b =>
          bllStepOr2 (fun a' => .letUnit a' b) (fun b' => .letUnit a b')
            (bllStructNext a) (bllStructNext b)
      | .lam u => (bllStructNext u).map .lam
      | .app u v =>
          bllStepOr2 (fun u' => .app u' v) (fun v' => .app u v')
            (bllStructNext u) (bllStructNext v)
      | .pair u v =>
          bllStepOr2 (fun u' => .pair u' v) (fun v' => .pair u v')
            (bllStructNext u) (bllStructNext v)
      | .letPair a b =>
          bllStepOr2 (fun a' => .letPair a' b) (fun b' => .letPair a b')
            (bllStructNext a) (bllStructNext b)
      | .inl u => (bllStructNext u).map .inl
      | .inr u => (bllStructNext u).map .inr
      | .caseSum env s u₁ u₂ =>
          match bllStructNext s with
          | some s' => some (.caseSum env s' u₁ u₂)
          | none =>
              match bllStructNextList env with
              | some env' => some (.caseSum env' s u₁ u₂)
              | none =>
                  bllStepOr2 (fun u₁' => .caseSum env s u₁' u₂) (fun u₂' => .caseSum env s u₁ u₂')
                    (bllStructNext u₁) (bllStructNext u₂)
      | .tLam u => (bllStructNext u).map .tLam
      | .tApp u => (bllStructNext u).map .tApp
      | .promote args v =>
          bllStepOr2 (fun args' => .promote args' v) (fun v' => .promote args v')
            (bllStructNextList args) (bllStructNext v)
      | .letBang r z u =>
          bllStepOr2 (fun z' => .letBang r z' u) (fun u' => .letBang r z u')
            (bllStructNext z) (bllStructNext u)

/-- Unchecked leftmost structural single-step reducer on a list of proof terms. -/
def bllStructNextList : List BLLTerm → Option (List BLLTerm)
  | [] => none
  | t :: ts =>
      bllStepOr2 (fun t' => t' :: ts) (fun ts' => t :: ts') (bllStructNext t)
        (bllStructNextList ts)
end

end PNP.BoundedLinearLogic
