/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Read-Once Monotone Formulas and Their Amplification Polynomials

This module sets up the objects studied in Ravi B. Boppana, *Amplification of probabilistic
boolean formulas*, 26th IEEE Symposium on Foundations of Computer Science (FOCS 1985),
pp. 20–29 (`doi:10.1109/sfcs.1985.5`), following the amplification method of
Moore–Shannon (1956) and Leslie Valiant, *Short monotone formulae for the majority function*,
J. Algorithms 5(3):363–366, 1984 (`doi:10.1016/0196-6774(84)90016-6`).

## Main Components

1. **Read-once monotone formula shapes (`ROFormula`).** Binary trees with `leaf`, `and`, `or`
   nodes. Every leaf is a distinct variable, so a shape with `size` leaves is a read-once
   monotone formula on `size` variables. We define the exact leaf count `size`, the depth,
   the De Morgan dual `dual`, substitution `compose`, and iterated self-substitution
   `iterCompose`.
2. **Amplification polynomial (`probPoly`, `probPolyQ`).** When every leaf is an independent
   `Bernoulli(p)` bit, the formula accepts with probability `probPoly φ p`. This is proved,
   not just defined: `Labeling.sum_weight_eval` shows that for an arbitrary finite label
   distribution the total weight of accepting leaf labelings is `probPoly φ p`, and
   `sum_bernoulli_eval` and `card_accepting_labelings` are the Bernoulli and uniform
   (counting) special cases.
3. **Exact derivative (`probPolyDeriv`).** A syntactic derivative, proved equal to
   `deriv (probPoly φ)` through `HasDerivAt`, with `0 < probPoly φ p < 1` and
   `0 < probPolyDeriv φ p` on `(0, 1)` and strict monotonicity on `[0, 1]`.
4. **Concrete monotone formulas (`LFormula`).** Formulas whose leaves carry labels, with
   evaluation, monotonicity, relabeling, conversion from a labeling of a shape
   (`Labeling.toFormula`), and elimination of constant-true leaves (`LFormula.elimTop`).
5. **Valiant's gadget (`valiant4`).** The four-leaf formula `(x₁ ∧ x₂) ∨ (x₃ ∧ x₄)` with
   polynomial `1 - (1 - p²)²`, golden-ratio fixed point `τ = (√5 - 1)/2`, and slope
   `4 τ² = 4 (1 - τ)` there, compared with three-input majority `3p² - 2p³` (not read-once),
   whose slope at its fixed point `1/2` is `3/2`.

## Scope

Everything here is elementary and self-contained. Read-once formula shapes were also
defined in the `open-goat/pequalnp-proofs` development (`Defs/ReadOnceFormula.lean`); the
definitions below are independent and tailored to the amplification analysis.
-/

set_option autoImplicit false

namespace PNP.Bopp85ReadOnceAmpCore

open Finset

/-! ## Section 1: Read-once formula shapes -/

/-- Shapes of read-once monotone Boolean formulas: binary trees of `and` / `or` gates.
Every `leaf` stands for its own variable, so no variable is read twice. -/
inductive ROFormula where
  | leaf : ROFormula
  | and (a b : ROFormula) : ROFormula
  | or (a b : ROFormula) : ROFormula
  deriving DecidableEq, Repr, Inhabited

namespace ROFormula

/-- Number of leaves (equivalently, number of variables) of a read-once formula. -/
def size : ROFormula → ℕ
  | leaf => 1
  | and a b => a.size + b.size
  | or a b => a.size + b.size

/-- Every read-once formula has at least one leaf. -/
theorem size_pos : ∀ φ : ROFormula, 1 ≤ φ.size
  | leaf => le_refl 1
  | and a _ => le_trans (size_pos a) (Nat.le_add_right _ _)
  | or a _ => le_trans (size_pos a) (Nat.le_add_right _ _)

/-- Gate depth of a read-once formula (`0` for a single leaf). -/
def depth : ROFormula → ℕ
  | leaf => 0
  | and a b => max a.depth b.depth + 1
  | or a b => max a.depth b.depth + 1

/-- Acceptance probability of the formula when each leaf is independently true with
probability `p`. Justified by `Labeling.sum_weight_eval` and `sum_bernoulli_eval`. -/
def probPoly : ROFormula → ℝ → ℝ
  | leaf, p => p
  | and a b, p => probPoly a p * probPoly b p
  | or a b, p => 1 - (1 - probPoly a p) * (1 - probPoly b p)

/-- The amplification polynomial evaluated in exact rational arithmetic. -/
def probPolyQ : ROFormula → ℚ → ℚ
  | leaf, p => p
  | and a b, p => probPolyQ a p * probPolyQ b p
  | or a b, p => 1 - (1 - probPolyQ a p) * (1 - probPolyQ b p)

/-- The rational and real amplification polynomials agree on rational inputs. -/
theorem probPolyQ_cast (φ : ROFormula) (q : ℚ) : ((probPolyQ φ q : ℚ) : ℝ) = probPoly φ (q : ℝ) := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [probPolyQ, probPoly, Rat.cast_mul, iha, ihb]
  | or a b iha ihb =>
    simp only [probPolyQ, probPoly, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, iha, ihb]

/-- With all leaves false the formula rejects. -/
theorem probPoly_zero (φ : ROFormula) : probPoly φ 0 = 0 := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [probPoly, iha, ihb, mul_zero]
  | or a b iha ihb => simp only [probPoly, iha, ihb, sub_zero, mul_one, sub_self]

/-- With all leaves true the formula accepts. -/
theorem probPoly_one (φ : ROFormula) : probPoly φ 1 = 1 := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [probPoly, iha, ihb, mul_one]
  | or a b iha ihb => simp only [probPoly, iha, ihb, sub_self, mul_zero, sub_zero]

/-- On the open unit interval the acceptance probability is strictly between `0` and `1`. -/
theorem probPoly_mem_Ioo (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < probPoly φ p ∧ probPoly φ p < 1 := by
  induction φ with
  | leaf => exact ⟨h0, h1⟩
  | and a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := iha
    obtain ⟨hb0, hb1⟩ := ihb
    refine ⟨mul_pos ha0 hb0, ?_⟩
    show probPoly a p * probPoly b p < 1
    nlinarith [mul_pos ha0 (sub_pos.2 hb1)]
  | or a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := iha
    obtain ⟨hb0, hb1⟩ := ihb
    have h := mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1)
    constructor
    · show 0 < 1 - (1 - probPoly a p) * (1 - probPoly b p)
      nlinarith [mul_pos ha0 (sub_pos.2 hb1)]
    · show 1 - (1 - probPoly a p) * (1 - probPoly b p) < 1
      linarith

/-- Positivity of the acceptance probability on `(0, 1)`. -/
theorem probPoly_pos (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < probPoly φ p :=
  (probPoly_mem_Ioo φ h0 h1).1

/-- The acceptance probability is below `1` on `(0, 1)`. -/
theorem probPoly_lt_one (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : probPoly φ p < 1 :=
  (probPoly_mem_Ioo φ h0 h1).2

/-- On the closed unit interval the acceptance probability stays in `[0, 1]`. -/
theorem probPoly_mem_Icc (φ : ROFormula) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ probPoly φ p ∧ probPoly φ p ≤ 1 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, probPoly_zero]; exact ⟨le_refl 0, zero_le_one⟩
  rcases h1.eq_or_lt with h' | h'
  · rw [h', probPoly_one]; exact ⟨zero_le_one, le_refl 1⟩
  exact ⟨(probPoly_pos φ h h').le, (probPoly_lt_one φ h h').le⟩

/-! ### De Morgan duality -/

/-- De Morgan dual: exchange `and` and `or`. -/
def dual : ROFormula → ROFormula
  | leaf => leaf
  | and a b => or (dual a) (dual b)
  | or a b => and (dual a) (dual b)

/-- Dualizing twice is the identity. -/
theorem dual_dual (φ : ROFormula) : dual (dual φ) = φ := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [dual, iha, ihb]
  | or a b iha ihb => simp only [dual, iha, ihb]

/-- Dualizing preserves the number of leaves. -/
theorem size_dual (φ : ROFormula) : (dual φ).size = φ.size := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [dual, size, iha, ihb]
  | or a b iha ihb => simp only [dual, size, iha, ihb]

/-- De Morgan duality for the amplification polynomial: the dual accepts `p` exactly when
the original rejects `1 - p`. -/
theorem probPoly_dual (φ : ROFormula) (p : ℝ) : probPoly (dual φ) p = 1 - probPoly φ (1 - p) := by
  induction φ with
  | leaf => simp only [dual, probPoly, sub_sub_cancel]
  | and a b iha ihb => simp only [dual, probPoly, iha, ihb]; ring
  | or a b iha ihb => simp only [dual, probPoly, iha, ihb]; ring

/-! ### Composition -/

/-- Substitute a copy of `ψ` (on fresh variables) for every leaf of `φ`. -/
def compose : ROFormula → ROFormula → ROFormula
  | leaf, ψ => ψ
  | and a b, ψ => and (compose a ψ) (compose b ψ)
  | or a b, ψ => or (compose a ψ) (compose b ψ)

/-- Leaf counts multiply under composition. -/
theorem size_compose (φ ψ : ROFormula) : (compose φ ψ).size = φ.size * ψ.size := by
  induction φ with
  | leaf => simp only [compose, size, one_mul]
  | and a b iha ihb => simp only [compose, size, iha, ihb, add_mul]
  | or a b iha ihb => simp only [compose, size, iha, ihb, add_mul]

/-- Depths add under composition. -/
theorem depth_compose (φ ψ : ROFormula) : (compose φ ψ).depth = φ.depth + ψ.depth := by
  induction φ with
  | leaf => simp only [compose, depth, zero_add]
  | and a b iha ihb => simp only [compose, depth, iha, ihb]; omega
  | or a b iha ihb => simp only [compose, depth, iha, ihb]; omega

/-- Amplification polynomials compose: independent sub-formulas act as independent leaves. -/
theorem probPoly_compose (φ ψ : ROFormula) (p : ℝ) :
    probPoly (compose φ ψ) p = probPoly φ (probPoly ψ p) := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [compose, probPoly, iha, ihb]
  | or a b iha ihb => simp only [compose, probPoly, iha, ihb]

/-- Rational version of `probPoly_compose`. -/
theorem probPolyQ_compose (φ ψ : ROFormula) (p : ℚ) :
    probPolyQ (compose φ ψ) p = probPolyQ φ (probPolyQ ψ p) := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [compose, probPolyQ, iha, ihb]
  | or a b iha ihb => simp only [compose, probPolyQ, iha, ihb]

/-- `k`-fold self-composition: `iterCompose 0 φ` is a leaf and `iterCompose (k + 1) φ`
substitutes `iterCompose k φ` into every leaf of `φ`. -/
def iterCompose : ℕ → ROFormula → ROFormula
  | 0, _ => leaf
  | k + 1, φ => compose φ (iterCompose k φ)

/-- The `k`-fold self-composition has `φ.size ^ k` leaves. -/
theorem size_iterCompose (k : ℕ) (φ : ROFormula) : (iterCompose k φ).size = φ.size ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterCompose, size_compose, ih, pow_succ, mul_comm]

/-- The `k`-fold self-composition has depth `k * φ.depth`. -/
theorem depth_iterCompose (k : ℕ) (φ : ROFormula) : (iterCompose k φ).depth = k * φ.depth := by
  induction k with
  | zero => simp only [iterCompose, depth, zero_mul]
  | succ k ih => rw [iterCompose, depth_compose, ih]; ring

/-- The polynomial of the `k`-fold self-composition is the `k`-fold iterate. -/
theorem probPoly_iterCompose (k : ℕ) (φ : ROFormula) (p : ℝ) :
    probPoly (iterCompose k φ) p = (probPoly φ)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterCompose, probPoly_compose, ih, Function.iterate_succ_apply']

/-- Iterated self-composition splits additively in the iteration count. -/
theorem probPoly_iterCompose_add (j k : ℕ) (φ : ROFormula) (p : ℝ) :
    probPoly (iterCompose (j + k) φ) p = probPoly (iterCompose j φ) (probPoly (iterCompose k φ) p) := by
  simp only [probPoly_iterCompose, Function.iterate_add_apply]

/-! ## Section 2: The exact derivative -/

/-- Syntactic derivative of the amplification polynomial (product rule at each gate). -/
def probPolyDeriv : ROFormula → ℝ → ℝ
  | leaf, _ => 1
  | and a b, p => probPolyDeriv a p * probPoly b p + probPoly a p * probPolyDeriv b p
  | or a b, p => probPolyDeriv a p * (1 - probPoly b p) + (1 - probPoly a p) * probPolyDeriv b p

/-- `probPolyDeriv φ` is the derivative of `probPoly φ` at every real point. -/
theorem hasDerivAt_probPoly (φ : ROFormula) (p : ℝ) :
    HasDerivAt (probPoly φ) (probPolyDeriv φ p) p := by
  induction φ with
  | leaf => exact hasDerivAt_id p
  | and a b iha ihb =>
    have h : probPoly (and a b) = fun y => probPoly a y * probPoly b y := funext fun _ => rfl
    rw [h]
    exact iha.mul ihb
  | or a b iha ihb =>
    have h : probPoly (or a b) = fun y => 1 - (1 - probPoly a y) * (1 - probPoly b y) :=
      funext fun _ => rfl
    rw [h]
    have h2 := ((iha.const_sub 1).mul (ihb.const_sub 1)).const_sub 1
    convert h2 using 1
    simp only [probPolyDeriv]
    ring

/-- The syntactic derivative agrees with the analytic derivative. -/
theorem deriv_probPoly (φ : ROFormula) : deriv (probPoly φ) = probPolyDeriv φ :=
  funext fun p => (hasDerivAt_probPoly φ p).deriv

/-- Amplification polynomials are differentiable. -/
theorem differentiable_probPoly (φ : ROFormula) : Differentiable ℝ (probPoly φ) :=
  fun p => (hasDerivAt_probPoly φ p).differentiableAt

/-- Amplification polynomials are continuous. -/
theorem continuous_probPoly (φ : ROFormula) : Continuous (probPoly φ) :=
  (differentiable_probPoly φ).continuous

/-- The derivative is strictly positive on the open unit interval. -/
theorem probPolyDeriv_pos (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < probPolyDeriv φ p := by
  induction φ with
  | leaf => exact one_pos
  | and a b iha ihb =>
    have ha := probPoly_pos a h0 h1
    have hb := probPoly_pos b h0 h1
    show 0 < probPolyDeriv a p * probPoly b p + probPoly a p * probPolyDeriv b p
    positivity
  | or a b iha ihb =>
    have ha := sub_pos.2 (probPoly_lt_one a h0 h1)
    have hb := sub_pos.2 (probPoly_lt_one b h0 h1)
    show 0 < probPolyDeriv a p * (1 - probPoly b p) + (1 - probPoly a p) * probPolyDeriv b p
    positivity

/-- The derivative of a composition obeys the chain rule. -/
theorem probPolyDeriv_compose (φ ψ : ROFormula) (p : ℝ) :
    probPolyDeriv (compose φ ψ) p = probPolyDeriv φ (probPoly ψ p) * probPolyDeriv ψ p := by
  induction φ with
  | leaf => simp only [compose, probPolyDeriv, one_mul]
  | and a b iha ihb => simp only [compose, probPolyDeriv, probPoly_compose, iha, ihb]; ring
  | or a b iha ihb => simp only [compose, probPolyDeriv, probPoly_compose, iha, ihb]; ring

/-- The acceptance probability is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_probPoly (φ : ROFormula) : StrictMonoOn (probPoly φ) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_probPoly φ).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_probPoly]
  exact probPolyDeriv_pos φ hx.1 hx.2

/-- The acceptance probability is monotone on `[0, 1]`. -/
theorem probPoly_le_of_le (φ : ROFormula) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    probPoly φ p ≤ probPoly φ q :=
  (strictMonoOn_probPoly φ).monotoneOn ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq

end ROFormula

/-! ## Section 3: Probabilistic semantics through leaf labelings -/

/-- A labeling of the leaves of the shape `φ` by labels in `L`: a tree of labels of the same
shape. Think of `L` as a pool of literals from which each leaf independently draws one. -/
def Labeling (L : Type) : ROFormula → Type
  | .leaf => L
  | .and a b => Labeling L a × Labeling L b
  | .or a b => Labeling L a × Labeling L b

namespace Labeling

variable {L : Type}

/-- A finite label pool has finitely many labelings of each shape. -/
instance instFintype [Fintype L] : (φ : ROFormula) → Fintype (Labeling L φ)
  | .leaf => (inferInstance : Fintype L)
  | .and a b => @instFintypeProd _ _ (instFintype a) (instFintype b)
  | .or a b => @instFintypeProd _ _ (instFintype a) (instFintype b)

/-- Truth value of a labeled formula when label `l` has truth value `v l`. -/
def eval (v : L → Bool) : (φ : ROFormula) → Labeling L φ → Bool
  | .leaf, l => v l
  | .and a b, x => eval v a (Prod.fst x) && eval v b (Prod.snd x)
  | .or a b, x => eval v a (Prod.fst x) || eval v b (Prod.snd x)

/-- Probability weight of a labeling when each leaf independently draws label `l` with
weight `w l`: the product of the weights of the drawn labels. -/
def weight (w : L → ℝ) : (φ : ROFormula) → Labeling L φ → ℝ
  | .leaf, l => w l
  | .and a b, x => weight w a (Prod.fst x) * weight w b (Prod.snd x)
  | .or a b, x => weight w a (Prod.fst x) * weight w b (Prod.snd x)

/-- With a constant per-leaf weight `c`, every labeling has weight `c ^ size`. -/
theorem weight_const (c : ℝ) : ∀ (φ : ROFormula) (x : Labeling L φ),
    weight (fun _ => c) φ x = c ^ φ.size
  | .leaf, _ => (pow_one c).symm
  | .and a b, x => by
    show weight (fun _ => c) a x.1 * weight (fun _ => c) b x.2 = c ^ (a.size + b.size)
    rw [weight_const c a, weight_const c b, pow_add]
  | .or a b, x => by
    show weight (fun _ => c) a x.1 * weight (fun _ => c) b x.2 = c ^ (a.size + b.size)
    rw [weight_const c a, weight_const c b, pow_add]

/-- The labeling weights sum to the `size`-th power of the total label weight. -/
theorem sum_weight [Fintype L] (w : L → ℝ) (φ : ROFormula) :
    ∑ x : Labeling L φ, weight w φ x = (∑ l, w l) ^ φ.size := by
  induction φ with
  | leaf => exact (pow_one _).symm
  | and a b iha ihb =>
    show ∑ x : Labeling L a × Labeling L b, weight w a x.1 * weight w b x.2 = _
    simp only [Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum, iha, ihb, ROFormula.size, pow_add]
  | or a b iha ihb =>
    show ∑ x : Labeling L a × Labeling L b, weight w a x.1 * weight w b x.2 = _
    simp only [Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum, iha, ihb, ROFormula.size, pow_add]

/-- **Random leaf sampling.** If each leaf independently draws a label with probability
weights `w` (summing to `1`) and `v` says which labels are true, then the total weight of
accepting labelings is the amplification polynomial at the probability
`∑ l, if v l then w l else 0` that a single leaf is true. -/
theorem sum_weight_eval [Fintype L] (w : L → ℝ) (v : L → Bool) (hw : ∑ l, w l = 1)
    (φ : ROFormula) :
    ∑ x : Labeling L φ, (if eval v φ x then weight w φ x else 0)
      = ROFormula.probPoly φ (∑ l, if v l then w l else 0) := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb =>
    have key : ∀ (x : Labeling L a) (y : Labeling L b),
        (if (eval v a x && eval v b y) then weight w a x * weight w b y else 0)
          = (if eval v a x then weight w a x else 0) * (if eval v b y then weight w b y else 0) := by
      intro x y
      cases eval v a x <;> cases eval v b y <;> simp
    show ∑ x : Labeling L a × Labeling L b,
        (if (eval v a x.1 && eval v b x.2) then weight w a x.1 * weight w b x.2 else 0) = _
    simp only [Fintype.sum_prod_type, key]
    rw [← Finset.sum_mul_sum, iha, ihb]
    rfl
  | or a b iha ihb =>
    have key : ∀ (x : Labeling L a) (y : Labeling L b),
        (if (eval v a x || eval v b y) then weight w a x * weight w b y else 0)
          = weight w a x * weight w b y
            - (weight w a x - (if eval v a x then weight w a x else 0))
              * (weight w b y - (if eval v b y then weight w b y else 0)) := by
      intro x y
      cases eval v a x <;> cases eval v b y <;> simp
    show ∑ x : Labeling L a × Labeling L b,
        (if (eval v a x.1 || eval v b x.2) then weight w a x.1 * weight w b x.2 else 0) = _
    simp only [Fintype.sum_prod_type, key, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    simp only [Finset.sum_sub_distrib, iha, ihb, sum_weight, hw, one_pow, mul_one]
    rfl

/-- **Counting form of random leaf sampling.** If each leaf draws a label uniformly from a
pool of `N` labels of which `m` are true, exactly `N ^ size * probPoly φ (m / N)` of the
`N ^ size` labelings accept. -/
theorem card_accepting_labelings [Fintype L] [Nonempty L] (v : L → Bool) (φ : ROFormula) :
    ((univ.filter fun x : Labeling L φ => eval v φ x = true).card : ℝ)
      = (Fintype.card L : ℝ) ^ φ.size
        * ROFormula.probPoly φ ((univ.filter fun l : L => v l = true).card / (Fintype.card L : ℝ)) := by
  have hN : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _l : L, ((Fintype.card L : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have h := sum_weight_eval (fun _ : L => ((Fintype.card L : ℝ))⁻¹) v hw φ
  simp only [weight_const, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul] at h
  rw [div_eq_mul_inv, ← h, inv_pow]
  field_simp

/-- The number of all labelings of a shape by a pool of `N` labels is `N ^ size`. -/
theorem card_labelings [Fintype L] (φ : ROFormula) :
    Fintype.card (Labeling L φ) = Fintype.card L ^ φ.size := by
  induction φ with
  | leaf => exact (pow_one _).symm
  | and a b iha ihb =>
    show Fintype.card (Labeling L a × Labeling L b) = _
    rw [Fintype.card_prod, iha, ihb, ROFormula.size, pow_add]
  | or a b iha ihb =>
    show Fintype.card (Labeling L a × Labeling L b) = _
    rw [Fintype.card_prod, iha, ihb, ROFormula.size, pow_add]

end Labeling

/-- Weight of a single `Bernoulli(p)` bit: `p` for `true`, `1 - p` for `false`. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- **Independent Bernoulli leaves.** Summing the product weights of all accepting leaf
assignments gives exactly `probPoly φ p`: the amplification polynomial is the acceptance
probability under independent `Bernoulli(p)` inputs. -/
theorem sum_bernoulli_eval (φ : ROFormula) (p : ℝ) :
    ∑ x : Labeling Bool φ,
        (if Labeling.eval id φ x then Labeling.weight (bernoulliWeight p) φ x else 0)
      = ROFormula.probPoly φ p := by
  have hw : ∑ b : Bool, bernoulliWeight p b = 1 := by
    simp [bernoulliWeight]
  have h := Labeling.sum_weight_eval (bernoulliWeight p) id hw φ
  have hp : (∑ b : Bool, if id b = true then bernoulliWeight p b else 0) = p := by
    simp [bernoulliWeight]
  rw [hp] at h
  exact h

/-! ## Section 4: Concrete monotone formulas with labeled leaves -/

/-- Monotone Boolean formulas whose leaves carry labels from `α` (for example input
variables). Unlike `ROFormula`, a label may occur at many leaves. -/
inductive LFormula (α : Type) where
  | leaf (a : α) : LFormula α
  | and (f g : LFormula α) : LFormula α
  | or (f g : LFormula α) : LFormula α

namespace LFormula

variable {α β : Type}

/-- Number of leaves of a labeled monotone formula. -/
def size : LFormula α → ℕ
  | leaf _ => 1
  | and f g => f.size + g.size
  | or f g => f.size + g.size

/-- Gate depth of a labeled monotone formula. -/
def depth : LFormula α → ℕ
  | leaf _ => 0
  | and f g => max f.depth g.depth + 1
  | or f g => max f.depth g.depth + 1

/-- Evaluate a labeled monotone formula under a truth assignment to the labels. -/
def eval (v : α → Bool) : LFormula α → Bool
  | leaf a => v a
  | and f g => f.eval v && g.eval v
  | or f g => f.eval v || g.eval v

/-- Forget the labels, keeping the read-once shape. -/
def shape : LFormula α → ROFormula
  | leaf _ => .leaf
  | and f g => .and f.shape g.shape
  | or f g => .or f.shape g.shape

/-- Relabel the leaves along a map of labels. -/
def map (f : α → β) : LFormula α → LFormula β
  | leaf a => leaf (f a)
  | and g h => and (g.map f) (h.map f)
  | or g h => or (g.map f) (h.map f)

/-- A labeled formula has at least one leaf. -/
theorem size_pos : ∀ F : LFormula α, 1 ≤ F.size
  | leaf _ => le_refl 1
  | and f _ => le_trans (size_pos f) (Nat.le_add_right _ _)
  | or f _ => le_trans (size_pos f) (Nat.le_add_right _ _)

/-- The shape has as many leaves as the formula. -/
theorem size_shape (F : LFormula α) : F.shape.size = F.size := by
  induction F with
  | leaf a => rfl
  | and f g ihf ihg => simp only [shape, ROFormula.size, size, ihf, ihg]
  | or f g ihf ihg => simp only [shape, ROFormula.size, size, ihf, ihg]

/-- Relabeling preserves the number of leaves. -/
theorem size_map (f : α → β) (F : LFormula α) : (F.map f).size = F.size := by
  induction F with
  | leaf a => rfl
  | and g h ihg ihh => simp only [map, size, ihg, ihh]
  | or g h ihg ihh => simp only [map, size, ihg, ihh]

/-- Relabeling preserves the depth. -/
theorem depth_map (f : α → β) (F : LFormula α) : (F.map f).depth = F.depth := by
  induction F with
  | leaf a => rfl
  | and g h ihg ihh => simp only [map, depth, ihg, ihh]
  | or g h ihg ihh => simp only [map, depth, ihg, ihh]

/-- Evaluating a relabeled formula is evaluating the original under the pulled-back
assignment. -/
theorem eval_map (f : α → β) (v : β → Bool) (F : LFormula α) :
    (F.map f).eval v = F.eval (fun a => v (f a)) := by
  induction F with
  | leaf a => rfl
  | and g h ihg ihh => simp only [map, eval, ihg, ihh]
  | or g h ihg ihh => simp only [map, eval, ihg, ihh]

/-- Labeled formulas compute monotone functions: making more labels true cannot turn an
accepting evaluation into a rejecting one. -/
theorem eval_mono {v v' : α → Bool} (h : ∀ a, v a = true → v' a = true) (F : LFormula α) :
    F.eval v = true → F.eval v' = true := by
  induction F with
  | leaf a => exact h a
  | and f g ihf ihg =>
    simp only [eval, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨ihf h1, ihg h2⟩
  | or f g ihf ihg =>
    simp only [eval, Bool.or_eq_true]
    exact fun h' => h'.imp ihf ihg

/-- Remove constant-true leaves (`none`) from a formula over `Option α`. The result is
`none` when the formula is constantly true, and otherwise a formula over `α` alone. -/
def elimTop : LFormula (Option α) → Option (LFormula α)
  | leaf none => none
  | leaf (some a) => some (leaf a)
  | and f g =>
    match elimTop f, elimTop g with
    | none, r => r
    | some l, none => some l
    | some l, some r => some (and l r)
  | or f g =>
    match elimTop f, elimTop g with
    | some l, some r => some (or l r)
    | _, _ => none

/-- Constant elimination preserves the computed function. -/
theorem eval_elimTop (v : α → Bool) (F : LFormula (Option α)) :
    (elimTop F).elim true (eval v) = F.eval (fun o => o.elim true v) := by
  induction F with
  | leaf a => cases a <;> rfl
  | and f g ihf ihg =>
    simp only [elimTop, eval]
    rw [← ihf, ← ihg]
    cases elimTop f <;> cases elimTop g <;> simp [eval]
  | or f g ihf ihg =>
    simp only [elimTop, eval]
    rw [← ihf, ← ihg]
    cases elimTop f <;> cases elimTop g <;> simp [eval]

/-- Constant elimination does not increase the number of leaves. -/
theorem size_elimTop_le (F : LFormula (Option α)) :
    ∀ G, elimTop F = some G → G.size ≤ F.size := by
  induction F with
  | leaf a =>
    intro G hG
    cases a with
    | none => simp [elimTop] at hG
    | some a =>
      simp only [elimTop, Option.some.injEq] at hG
      rw [← hG]
      exact le_refl 1
  | and f g ihf ihg =>
    intro G hG
    simp only [elimTop] at hG
    cases hf : elimTop f with
    | none =>
      rw [hf] at hG
      have := ihg G hG
      simp only [size]; omega
    | some l =>
      cases hg : elimTop g with
      | none =>
        rw [hf, hg] at hG
        simp only [Option.some.injEq] at hG
        have := ihf l hf
        rw [← hG]; simp only [size]; omega
      | some r =>
        rw [hf, hg] at hG
        simp only [Option.some.injEq] at hG
        have h1 := ihf l hf
        have h2 := ihg r hg
        rw [← hG]; simp only [size]; omega
  | or f g ihf ihg =>
    intro G hG
    simp only [elimTop] at hG
    cases hf : elimTop f with
    | none => rw [hf] at hG; simp at hG
    | some l =>
      cases hg : elimTop g with
      | none => rw [hf, hg] at hG; simp at hG
      | some r =>
        rw [hf, hg] at hG
        simp only [Option.some.injEq] at hG
        have h1 := ihf l hf
        have h2 := ihg r hg
        rw [← hG]; simp only [size]; omega

/-- Constant elimination does not increase the depth. -/
theorem depth_elimTop_le (F : LFormula (Option α)) :
    ∀ G, elimTop F = some G → G.depth ≤ F.depth := by
  induction F with
  | leaf a =>
    intro G hG
    cases a with
    | none => simp [elimTop] at hG
    | some a =>
      simp only [elimTop, Option.some.injEq] at hG
      rw [← hG]
      exact le_refl 0
  | and f g ihf ihg =>
    intro G hG
    simp only [elimTop] at hG
    cases hf : elimTop f with
    | none =>
      rw [hf] at hG
      have := ihg G hG
      simp only [depth]; omega
    | some l =>
      cases hg : elimTop g with
      | none =>
        rw [hf, hg] at hG
        simp only [Option.some.injEq] at hG
        have := ihf l hf
        rw [← hG]; simp only [depth]; omega
      | some r =>
        rw [hf, hg] at hG
        simp only [Option.some.injEq] at hG
        have h1 := ihf l hf
        have h2 := ihg r hg
        rw [← hG]; simp only [depth]; omega
  | or f g ihf ihg =>
    intro G hG
    simp only [elimTop] at hG
    cases hf : elimTop f with
    | none => rw [hf] at hG; simp at hG
    | some l =>
      cases hg : elimTop g with
      | none => rw [hf, hg] at hG; simp at hG
      | some r =>
        rw [hf, hg] at hG
        simp only [Option.some.injEq] at hG
        have h1 := ihf l hf
        have h2 := ihg r hg
        rw [← hG]; simp only [depth]; omega

end LFormula

namespace Labeling

variable {L : Type}

/-- Turn a labeling of a shape into a concrete labeled formula. -/
def toFormula : (φ : ROFormula) → Labeling L φ → LFormula L
  | .leaf, l => .leaf l
  | .and a b, x => .and (toFormula a (Prod.fst x)) (toFormula b (Prod.snd x))
  | .or a b, x => .or (toFormula a (Prod.fst x)) (toFormula b (Prod.snd x))

/-- The concrete formula evaluates like the labeling. -/
theorem eval_toFormula (v : L → Bool) : ∀ (φ : ROFormula) (x : Labeling L φ),
    (toFormula φ x).eval v = eval v φ x
  | .leaf, _ => rfl
  | .and a b, x => by
    show ((toFormula a x.1).eval v && (toFormula b x.2).eval v) = (eval v a x.1 && eval v b x.2)
    rw [eval_toFormula v a, eval_toFormula v b]
  | .or a b, x => by
    show ((toFormula a x.1).eval v || (toFormula b x.2).eval v) = (eval v a x.1 || eval v b x.2)
    rw [eval_toFormula v a, eval_toFormula v b]

/-- The concrete formula has exactly the leaves of the shape. -/
theorem size_toFormula : ∀ (φ : ROFormula) (x : Labeling L φ), (toFormula φ x).size = φ.size
  | .leaf, _ => rfl
  | .and a b, x => by
    show (toFormula a x.1).size + (toFormula b x.2).size = a.size + b.size
    rw [size_toFormula a, size_toFormula b]
  | .or a b, x => by
    show (toFormula a x.1).size + (toFormula b x.2).size = a.size + b.size
    rw [size_toFormula a, size_toFormula b]

/-- The concrete formula has the depth of the shape. -/
theorem depth_toFormula : ∀ (φ : ROFormula) (x : Labeling L φ), (toFormula φ x).depth = φ.depth
  | .leaf, _ => rfl
  | .and a b, x => by
    show max (toFormula a x.1).depth (toFormula b x.2).depth + 1 = max a.depth b.depth + 1
    rw [depth_toFormula a, depth_toFormula b]
  | .or a b, x => by
    show max (toFormula a x.1).depth (toFormula b x.2).depth + 1 = max a.depth b.depth + 1
    rw [depth_toFormula a, depth_toFormula b]

/-- The concrete formula has the given shape. -/
theorem shape_toFormula : ∀ (φ : ROFormula) (x : Labeling L φ), (toFormula φ x).shape = φ
  | .leaf, _ => rfl
  | .and a b, x => by
    show ROFormula.and (toFormula a x.1).shape (toFormula b x.2).shape = ROFormula.and a b
    rw [shape_toFormula a, shape_toFormula b]
  | .or a b, x => by
    show ROFormula.or (toFormula a x.1).shape (toFormula b x.2).shape = ROFormula.or a b
    rw [shape_toFormula a, shape_toFormula b]

end Labeling

/-! ## Section 5: Valiant's four-leaf gadget and the golden-ratio fixed point -/

/-- Valiant's amplification gadget `(x₁ ∧ x₂) ∨ (x₃ ∧ x₄)`. -/
def valiant4 : ROFormula := .or (.and .leaf .leaf) (.and .leaf .leaf)

/-- The amplification map `p ↦ 1 - (1 - p²)²` of Valiant's gadget. -/
def valiantStep (p : ℝ) : ℝ := 1 - (1 - p ^ 2) ^ 2

/-- Valiant's gadget has four leaves. -/
theorem size_valiant4 : valiant4.size = 4 := rfl

/-- Valiant's gadget has depth two. -/
theorem depth_valiant4 : valiant4.depth = 2 := rfl

/-- The amplification polynomial of Valiant's gadget is `1 - (1 - p²)²`. -/
theorem probPoly_valiant4 (p : ℝ) : valiant4.probPoly p = valiantStep p := by
  simp only [valiant4, ROFormula.probPoly, valiantStep]
  ring

/-- The derivative of Valiant's polynomial is `4 p (1 - p²)`. -/
theorem probPolyDeriv_valiant4 (p : ℝ) : valiant4.probPolyDeriv p = 4 * p * (1 - p ^ 2) := by
  simp only [valiant4, ROFormula.probPolyDeriv, ROFormula.probPoly]
  ring

/-- The `k`-fold iterated gadget has `4 ^ k` leaves. -/
theorem size_iterCompose_valiant4 (k : ℕ) : (ROFormula.iterCompose k valiant4).size = 4 ^ k := by
  rw [ROFormula.size_iterCompose, size_valiant4]

/-- The `k`-fold iterated gadget has depth `2 k`, logarithmic in its `4 ^ k` leaves. -/
theorem depth_iterCompose_valiant4 (k : ℕ) : (ROFormula.iterCompose k valiant4).depth = 2 * k := by
  rw [ROFormula.depth_iterCompose, depth_valiant4, mul_comm]

/-- The polynomial of the iterated gadget is the iterated map `valiantStep`. -/
theorem probPoly_iterCompose_valiant4 (k : ℕ) (p : ℝ) :
    (ROFormula.iterCompose k valiant4).probPoly p = valiantStep^[k] p := by
  rw [ROFormula.probPoly_iterCompose]
  have h : valiant4.probPoly = valiantStep := funext probPoly_valiant4
  rw [h]

/-- The golden-ratio conjugate `τ = (√5 - 1) / 2 ≈ 0.618`. -/
noncomputable def goldenTau : ℝ := (Real.sqrt 5 - 1) / 2

/-- `τ` satisfies `τ² = 1 - τ`. -/
theorem goldenTau_sq : goldenTau ^ 2 = 1 - goldenTau := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold goldenTau
  nlinarith [h5]

/-- Rational bounds `0.61803 < τ < 0.61804`. -/
theorem goldenTau_bounds : (61803 : ℝ) / 100000 < goldenTau ∧ goldenTau < 61804 / 100000 := by
  have h1 : (223606 : ℝ) / 100000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < (223608 : ℝ) / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold goldenTau
  constructor <;> linarith

/-- `τ` lies strictly inside the unit interval. -/
theorem goldenTau_mem_Ioo : 0 < goldenTau ∧ goldenTau < 1 := by
  obtain ⟨h1, h2⟩ := goldenTau_bounds
  constructor <;> linarith

/-- `τ` is a fixed point of Valiant's amplification map. -/
theorem valiantStep_goldenTau : valiantStep goldenTau = goldenTau := by
  have h := goldenTau_sq
  unfold valiantStep
  linear_combination (-(goldenTau ^ 2) + goldenTau) * h

/-- `τ` is a fixed point of the amplification polynomial of Valiant's gadget. -/
theorem probPoly_valiant4_goldenTau : valiant4.probPoly goldenTau = goldenTau := by
  rw [probPoly_valiant4, valiantStep_goldenTau]

/-- The slope of Valiant's polynomial at its fixed point is `4 τ² = 4 (1 - τ) ≈ 1.528`. -/
theorem probPolyDeriv_valiant4_goldenTau :
    valiant4.probPolyDeriv goldenTau = 4 * goldenTau ^ 2
      ∧ valiant4.probPolyDeriv goldenTau = 4 * (1 - goldenTau) := by
  have h := goldenTau_sq
  rw [probPolyDeriv_valiant4]
  constructor
  · linear_combination (-4 * goldenTau) * h
  · linear_combination (-4 * goldenTau + 4) * h

/-- The slope `4 (1 - τ)` equals `6 - 2 √5`. -/
theorem valiant_slope_eq : 4 * (1 - goldenTau) = 6 - 2 * Real.sqrt 5 := by
  unfold goldenTau; ring

/-! ### Three-input majority: a non-read-once comparison -/

/-- Majority of three bits. -/
def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Acceptance probability `3p² - 2p³` of three-input majority on independent
`Bernoulli(p)` bits. -/
def maj3Poly (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3

/-- `maj3Poly p` is the probability that three independent `Bernoulli(p)` bits have a
true majority. -/
theorem sum_bernoulli_maj3 (p : ℝ) :
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        (if maj3 a b c then bernoulliWeight p a * bernoulliWeight p b * bernoulliWeight p c else 0)
      = maj3Poly p := by
  simp only [Fintype.sum_bool, maj3, bernoulliWeight, maj3Poly]
  simp
  ring

/-- The derivative of the three-input majority polynomial is `6 p (1 - p)`. -/
theorem hasDerivAt_maj3Poly (p : ℝ) : HasDerivAt maj3Poly (6 * p * (1 - p)) p := by
  have h := ((hasDerivAt_pow 2 p).const_mul 3).sub ((hasDerivAt_pow 3 p).const_mul 2)
  exact h.congr_deriv (by norm_num; ring)

/-- Three-input majority fixes `1/2`, with slope exactly `3/2` there. -/
theorem maj3Poly_half : maj3Poly (1 / 2) = 1 / 2 ∧ 6 * (1 / 2 : ℝ) * (1 - 1 / 2) = 3 / 2 := by
  constructor <;> norm_num [maj3Poly]

/-- **Four read-once leaves beat three-input majority.** The slope `4 (1 - τ) = 6 - 2√5` of
Valiant's four-leaf gadget at its fixed point strictly exceeds the slope `3/2` of
three-input majority at its fixed point. -/
theorem valiant_slope_gt_maj3_slope : (3 : ℝ) / 2 < valiant4.probPolyDeriv goldenTau := by
  rw [probPolyDeriv_valiant4_goldenTau.2]
  obtain ⟨_, h2⟩ := goldenTau_bounds
  linarith

end PNP.Bopp85ReadOnceAmpCore
