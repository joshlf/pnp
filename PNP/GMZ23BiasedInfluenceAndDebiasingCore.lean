/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import PNP.Boppana97AC0AvgSensTheorem

/-!
# Biased Influence, Depth-1 Debiasing, and Sharp-Threshold `AC⁰` Lower Bounds (GMZ23)

This module formalizes the core sharp-threshold circuit lower bound of David Gamarnik,
Elchanan Mossel, and Ilias Zadik, *Sharp Thresholds Imply Circuit Lower Bounds: from random
2-SAT to Planted Clique*, `arXiv:2311.04204v3` (`10.48550/arXiv.2311.04204`), Section 2 and
Section 5 (Theorem 2.2 and Lemmas 5.1–5.4), completely self-contained from Boppana's uniform
`AC⁰` average-sensitivity infrastructure (`PNP.Boppana97AverageSensitivityCore`,
`PNP.Boppana97DNFInfluenceBoundCore`, `PNP.Boppana97AC0AvgSensTheorem`).

## Main Results and Mathematical Corrections

1. **Biased Product Measure and One-Sided Russo–Margulis (`Section 1`–`Section 2`):**
   - Defines `muPMF p x`, `expectP p f`, `sensP p f i`, `totalSensP p f`, and `totalInfP p f`.
   - Proves the exact polynomial derivative `hasDerivAt_expectP` and GMZ23 Lemma 5.3
     (`russo_margulis_one_sided_abs`): `|deriv (expectP · f) p| ≤ totalSensP p f` for `p ∈ [0, 1]`.
2. **Self-Contained Biased `AC⁰` Sensitivity Bound via `R_{p, q} = Pre ∘ R_{p'}` (`Section 3`–`4`):**
   - Factors the biased random restriction `R_{p, q}` (`q ∈ [1/4, 3/4]`) as an independent
     pre-restriction followed by an unbiased `p'`-random restriction `R_{p'}`.
   - Reuses `hastad_switching_lemma_rp`, `TopAC0.collapse_spec`, `dmAC0_untrimmed_prob_le`, and
     `DeMorganAC0.toTopAC0_spec` directly to prove `gmz23_biased_ac0_totalSens_le` without
     external Fourier-tail citations.
3. **Depth-1 Debiasing Layer `Φ` and Corrections (`Section 5`):**
   - Formalizes GMZ23 Lemma 5.2 (`composeDebias` of depth `+1` and size `s + 2 N L`), correcting
     two issues in the paper:
     - Widens Eq. (5.13)'s interval `[1/3, 2/3]` to `[1/3, 3/4]`, since `p₀ = 49 / 100` gives
       `L = 2` and `p₁ = 7 / 10 > 2 / 3` (`gmz23_debias_counterexample_49_100`).
     - Uses the exact perturbation scaling `γ / (2 L) ≤ r ≤ (3 / 2) * (γ / L)` (`r = Θ(γ / L)`)
       from `(p₁ - r)^L = p₀ (1 - γ)`, rather than the misprinted `Θ(γ L)` in Lemma 5.2.
4. **GMZ23 Theorem 2.2 (`Section 6`):**
   - Combines input-negation symmetry (`DeMorganAC0.negateInputs`), depth-1 debiasing, Russo–
     Margulis, and biased `AC⁰` sensitivity to prove both a non-asymptotic master inequality
     (`gmz23_thm22_nonasymp`) and the exact depth-or-size dichotomy
     (`gmz23_sharp_threshold_ac0_lb`).
-/

set_option autoImplicit false

namespace PNP.GMZ23BiasedInfluenceAndDebiasingCore

open Finset
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem

/-! ## Section 1: Biased Product Measure, Expectation, Sensitivity, and Influence -/

/-- The `p`-biased product Bernoulli probability mass of `x : Fin n → Bool`. -/
def muPMF {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p else 1 - p

/-- `muPMF p x` is nonnegative whenever `0 ≤ p ≤ 1`. -/
theorem muPMF_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    0 ≤ muPMF p x := by
  unfold muPMF
  refine Finset.prod_nonneg fun i _ => ?_
  cases x i <;> simp [hp0, hp1]

/-- Sum of `muPMF p` over `{0, 1}^n` equals `1`. -/
theorem sum_muPMF_eq_one {n : ℕ} (p : ℝ) : ∑ x : Fin n → Bool, muPMF p x = 1 := by
  unfold muPMF
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- At `p = 1 / 2`, `muPMF (1 / 2) x = (2 : ℝ)⁻¹ ^ n`. -/
theorem muPMF_half {n : ℕ} (x : Fin n → Bool) :
    muPMF (1 / 2 : ℝ) x = (2 : ℝ)⁻¹ ^ n := by
  unfold muPMF
  have h : ∀ i : Fin n, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := by
    intro i; cases x i <;> norm_num
  simp_rw [h]
  simp

/-- Expectation `𝔼_p[f]` of a Boolean function `f : (Fin n → Bool) → Bool` under `μ_p`. -/
noncomputable def expectP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if f x then muPMF p x else 0

/-- `expectP p f` is nonnegative for `p ∈ [0, 1]`. -/
theorem expectP_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) : 0 ≤ expectP p f := by
  unfold expectP
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact muPMF_nonneg hp0 hp1 x
  · exact le_rfl

/-- `expectP p f ≤ 1` for `p ∈ [0, 1]`. -/
theorem expectP_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) : expectP p f ≤ 1 := by
  unfold expectP
  calc
    ∑ x : Fin n → Bool, (if f x then muPMF p x else 0)
        ≤ ∑ x : Fin n → Bool, muPMF p x := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact le_rfl
          · exact muPMF_nonneg hp0 hp1 x
    _ = 1 := sum_muPMF_eq_one p

/-- Congruence for `expectP`. -/
theorem expectP_congr {n : ℕ} (p : ℝ) {f g : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = g x) : expectP p f = expectP p g := by
  unfold expectP
  refine Finset.sum_congr rfl fun x _ => by rw [h x]

/-- Complement rule for `expectP`: `𝔼_p[!f] = 1 - 𝔼_p[f]`. -/
theorem expectP_neg {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    expectP p (fun x => !f x) = 1 - expectP p f := by
  have hsum : expectP p f + expectP p (fun x => !f x) = 1 := by
    unfold expectP
    rw [← Finset.sum_add_distrib, ← sum_muPMF_eq_one (n := n) p]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hf : f x <;> simp [hf]
  linarith

/-- Disagreement probability `Pr_{x ~ μ_p}[f x ≠ g x]`. -/
noncomputable def disagreeProbP {n : ℕ} (p : ℝ) (f g : (Fin n → Bool) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if f x ≠ g x then muPMF p x else 0

/-- Expectation difference is bounded by disagreement probability:
`|𝔼_p[f] - 𝔼_p[g]| ≤ Pr_p[f ≠ g]`. -/
theorem abs_expectP_sub_le_disagreeProbP {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : (Fin n → Bool) → Bool) :
    |expectP p f - expectP p g| ≤ disagreeProbP p f g := by
  unfold expectP disagreeProbP
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hm := muPMF_nonneg hp0 hp1 x
  cases hf : f x <;> cases hg : g x <;> simp [abs_of_nonneg hm]

/-- Pointwise bitwise negation on `{0, 1}^n`. -/
def negInput {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !x i

/-- Involution property of `negInput`. -/
theorem negInput_invol {n : ℕ} (x : Fin n → Bool) : negInput (negInput x) = x := by
  funext i; simp [negInput]

/-- `negInput` as an equivalence on `Fin n → Bool`. -/
def negInputEquiv (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun := negInput
  invFun := negInput
  left_inv := negInput_invol
  right_inv := negInput_invol

/-- Negating every input bit maps `μ_{1 - p}` to `μ_p`. -/
theorem muPMF_negInput {n : ℕ} (p : ℝ) (x : Fin n → Bool) :
    muPMF (1 - p) (negInput x) = muPMF p x := by
  unfold muPMF negInput
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- Exact symmetry under input negation: `𝔼_{1 - p}[f ∘ negInput] = 𝔼_p[f]`. -/
theorem expectP_comp_negInput {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    expectP (1 - p) (fun x => f (negInput x)) = expectP p f := by
  unfold expectP
  refine Fintype.sum_equiv (negInputEquiv n) _ _ fun x => ?_
  have hm : muPMF (1 - p) x = muPMF p (negInput x) := by
    have h1 := muPMF_negInput (1 - p) x
    have h2 : (1 : ℝ) - (1 - p) = p := by ring
    rw [h2] at h1
    exact h1.symm
  change (if f (negInput x) = true then muPMF (1 - p) x else 0) =
    if f (negInput x) = true then muPMF p (negInput x) else 0
  rw [hm]

/-- Coordinate `i` sensitivity under `μ_p`: `Pr_{x ~ μ_p}[f (flipBit x i) ≠ f x]`. -/
noncomputable def sensP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ∑ x : Fin n → Bool, if f (flipBit x i) ≠ f x then muPMF p x else 0

/-- Total sensitivity under `μ_p`: `∑ i, sensP p f i`. -/
noncomputable def totalSensP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, sensP p f i

/-- Biased coordinate influence `(I_i)_p(f) = p (1 - p) sensP p f i` (GMZ23 Section 1.5). -/
noncomputable def coordInfP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  p * (1 - p) * sensP p f i

/-- Biased total influence `I_p(f) = ∑ i, (I_i)_p(f) = p (1 - p) totalSensP p f`. -/
noncomputable def totalInfP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, coordInfP p f i

/-- Relation between `totalInfP` and `totalSensP`: `I_p(f) = p (1 - p) totalSensP p f`. -/
theorem totalInfP_eq_mul_totalSensP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    totalInfP p f = p * (1 - p) * totalSensP p f := by
  unfold totalInfP coordInfP totalSensP
  rw [Finset.mul_sum]

/-- `sensP` agrees with `𝔼_p[(f(x^{-i}, 1) - f(x^{-i}, 0))²]`. -/
theorem sensP_eq_expect_sq_diff {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) (i : Fin n) :
    sensP p f i =
      ∑ x : Fin n → Bool,
        muPMF p x *
          ((if f (Function.update x i true) then (1 : ℝ) else 0) -
            (if f (Function.update x i false) then (1 : ℝ) else 0)) ^ 2 := by
  unfold sensP
  refine Finset.sum_congr rfl fun x _ => ?_
  have hupd_self : Function.update x i (x i) = x := Function.update_eq_self i x
  have hupd_flip : Function.update x i (!x i) = flipBit x i := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [flipBit]
    · simp [flipBit, hj]
  cases hxi : x i
  · rw [hxi] at hupd_self hupd_flip
    simp only [Bool.not_false] at hupd_flip
    rw [hupd_self, hupd_flip]
    cases f (flipBit x i) <;> cases f x <;> norm_num
  · rw [hxi] at hupd_self hupd_flip
    simp only [Bool.not_true] at hupd_flip
    rw [hupd_self, hupd_flip]
    cases f (flipBit x i) <;> cases f x <;> norm_num

/-- `sensP p f i` is nonnegative for `p ∈ [0, 1]`. -/
theorem sensP_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) (i : Fin n) : 0 ≤ sensP p f i := by
  unfold sensP
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact muPMF_nonneg hp0 hp1 x
  · exact le_rfl

/-- `totalSensP p f` is nonnegative for `p ∈ [0, 1]`. -/
theorem totalSensP_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) : 0 ≤ totalSensP p f :=
  Finset.sum_nonneg fun i _ => sensP_nonneg hp0 hp1 f i

/-- Congruence for `sensP`. -/
theorem sensP_congr {n : ℕ} (p : ℝ) {f g : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = g x) (i : Fin n) : sensP p f i = sensP p g i := by
  unfold sensP
  refine Finset.sum_congr rfl fun x _ => by rw [h, h]

/-- Congruence for `totalSensP`. -/
theorem totalSensP_congr {n : ℕ} (p : ℝ) {f g : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = g x) : totalSensP p f = totalSensP p g :=
  Finset.sum_congr rfl fun i _ => sensP_congr p h i

/-- Negating the output leaves `totalSensP` unchanged. -/
theorem totalSensP_neg {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    totalSensP p (fun x => !f x) = totalSensP p f := by
  unfold totalSensP sensP
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  cases h1 : f (flipBit x i) <;> cases h2 : f x <;> simp [h1, h2]

/-- At `p = 1 / 2`, `totalSensP (1 / 2) f` coincides with Boppana's uniform `avgSens f`. -/
theorem totalSensP_half_eq_avgSens {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalSensP (1 / 2 : ℝ) f = avgSens f := by
  rw [avgSens_eq_sum_inf]
  unfold totalSensP sensP coordInf
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [muPMF_half]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-! ## Section 2: Exact Margulis–Russo Derivative and One-Sided Inequality (Lemma 5.3) -/

/-- Derivative of `t ↦ muPMF t x` at `p`. -/
private theorem hasDerivAt_muPMF {n : ℕ} (x : Fin n → Bool) (p : ℝ) :
    HasDerivAt (fun t => muPMF t x)
      (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1)) p := by
  unfold muPMF
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t : ℝ => if x i then t else 1 - t) (if x i then (1 : ℝ) else -1) p := by
    intro i _
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) p :=
        (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      simpa using hsub
    · simp only [↓reduceIte]
      exact hasDerivAt_id p
  simpa [mul_comm] using HasDerivAt.fun_finsetProd hcoord

/-- Exact signed-influence derivative of `t ↦ expectP t f` at any `p : ℝ`. -/
theorem hasDerivAt_expectP {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) :
    HasDerivAt (fun t => expectP t f)
      (∑ i : Fin n, ∑ x : Fin n → Bool,
        muPMF p x *
          ((if f (Function.update x i true) then (1 : ℝ) else 0) -
            (if f (Function.update x i false) then (1 : ℝ) else 0))) p := by
  have hexp : (fun t => expectP t f) =
      fun t => ∑ x : Fin n → Bool, (if f x then (1 : ℝ) else 0) * muPMF t x := by
    funext t
    unfold expectP
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hexp]
  have hsum :
      HasDerivAt (fun t => ∑ x : Fin n → Bool, (if f x then (1 : ℝ) else 0) * muPMF t x)
        (∑ x : Fin n → Bool,
          (if f x then (1 : ℝ) else 0) *
            ∑ i : Fin n,
              (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
                (if x i then (1 : ℝ) else -1)) p := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    exact (hasDerivAt_muPMF x p).const_mul (if f x then (1 : ℝ) else 0)
  convert hsum using 1
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Split both sums over `{x | x i = true}` and `{x | x i = false}` via `flipBitEquiv i`.
  have hsplit_lhs :
      ∑ x : Fin n → Bool,
          muPMF p x *
            ((if f (Function.update x i true) then (1 : ℝ) else 0) -
              (if f (Function.update x i false) then (1 : ℝ) else 0)) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
          (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
            ((if f x then (1 : ℝ) else 0) - (if f (flipBit x i) then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true)]
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬x i = true),
            muPMF p x *
              ((if f (Function.update x i true) then (1 : ℝ) else 0) -
                (if f (Function.update x i false) then (1 : ℝ) else 0)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            muPMF p (flipBit x i) *
              ((if f x then (1 : ℝ) else 0) - (if f (flipBit x i) then (1 : ℝ) else 0)) := by
      refine Finset.sum_bij (fun x _ => flipBit x i) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [flipBit_self]
        cases hxi : x i <;> simp_all
      · intro x₁ _ x₂ _ h
        simpa [flipBit_invol] using congrArg (fun y => flipBit y i) h
      · intro y hy
        refine ⟨flipBit y i, ?_, flipBit_invol y i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [flipBit_self, hy]; decide
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxf : x i = false := Bool.eq_false_iff.mpr hx
        have h1 : Function.update x i true = flipBit x i := by
          funext j; by_cases hj : j = i
          · subst hj; simp [flipBit, hxf]
          · simp [flipBit, hj]
        have h2 : Function.update x i false = x := by
          rw [← hxf]; exact Function.update_eq_self i x
        rw [h1, h2, flipBit_invol]
    rw [hbij]
    have htrue :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            muPMF p x *
              ((if f (Function.update x i true) then (1 : ℝ) else 0) -
                (if f (Function.update x i false) then (1 : ℝ) else 0)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            muPMF p x *
              ((if f x then (1 : ℝ) else 0) - (if f (flipBit x i) then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxt : x i = true := (Finset.mem_filter.mp hx).2
      have h1 : Function.update x i true = x := by
        rw [← hxt]; exact Function.update_eq_self i x
      have h2 : Function.update x i false = flipBit x i := by
        funext j; by_cases hj : j = i
        · subst hj; simp [flipBit, hxt]
        · simp [flipBit, hj]
      rw [h1, h2]
    rw [htrue, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxt : x i = true := (Finset.mem_filter.mp hx).2
    have hm1 : muPMF p x = p * ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p := by
      unfold muPMF
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hxt]
      simp
    have hm2 : muPMF p (flipBit x i) =
        (1 - p) * ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p := by
      unfold muPMF
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), flipBit_self, hxt]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [flipBit_ne x (Finset.ne_of_mem_erase hj)]
    rw [hm1, hm2]
    ring
  have hsplit_rhs :
      ∑ x : Fin n → Bool,
          (if f x then (1 : ℝ) else 0) *
            ((∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
              (if x i then (1 : ℝ) else -1)) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
          (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
            ((if f x then (1 : ℝ) else 0) - (if f (flipBit x i) then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true)]
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬x i = true),
            (if f x then (1 : ℝ) else 0) *
              ((∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
                (if x i then (1 : ℝ) else -1)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            -(if f (flipBit x i) then (1 : ℝ) else 0) *
              (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) := by
      refine Finset.sum_bij (fun x _ => flipBit x i) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [flipBit_self]
        cases hxi : x i <;> simp_all
      · intro x₁ _ x₂ _ h
        simpa [flipBit_invol] using congrArg (fun y => flipBit y i) h
      · intro y hy
        refine ⟨flipBit y i, ?_, flipBit_invol y i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [flipBit_self, hy]; decide
      · intro x hx
        have hxf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
        rw [flipBit_invol, hxf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hprod :
            ∏ j ∈ Finset.univ.erase i, (if flipBit x i j then p else 1 - p) =
              ∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p) :=
          Finset.prod_congr rfl fun j hj => by rw [flipBit_ne x (Finset.ne_of_mem_erase hj)]
        rw [hprod]
        ring
    rw [hbij]
    have htrue :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            (if f x then (1 : ℝ) else 0) *
              ((∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
                (if x i then (1 : ℝ) else -1)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            (if f x then (1 : ℝ) else 0) *
              (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxt : x i = true := (Finset.mem_filter.mp hx).2
      simp [hxt]
    rw [htrue, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit_lhs, hsplit_rhs]

/-- **GMZ23 Lemma 5.3 (One-Sided Russo–Margulis Inequality):**
For any Boolean function `f : (Fin n → Bool) → Bool` and any `p ∈ [0, 1]`,
`|d/dp 𝔼_p[f]| ≤ totalSensP p f`. -/
theorem russo_margulis_one_sided_abs {n : ℕ} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |deriv (fun t => expectP t f) p| ≤ totalSensP p f := by
  rw [(hasDerivAt_expectP f p).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold totalSensP
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sensP_eq_expect_sq_diff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hm := muPMF_nonneg hp0 hp1 x
  rw [abs_mul, abs_of_nonneg hm]
  refine mul_le_mul_of_nonneg_left ?_ hm
  cases f (Function.update x i true) <;> cases f (Function.update x i false) <;> norm_num

/-- **GMZ23 Lemma 5.3 (`totalInfP` form):**
For `0 < p < 1`, `|d/dp 𝔼_p[f]| ≤ (p * (1 - p))⁻¹ * totalInfP p f`. -/
theorem russo_margulis_one_sided_inf {n : ℕ} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    |deriv (fun t => expectP t f) p| ≤ (p * (1 - p))⁻¹ * totalInfP p f := by
  rw [totalInfP_eq_mul_totalSensP, inv_mul_cancel_left₀ (by nlinarith)]
  exact russo_margulis_one_sided_abs f hp0.le hp1.le

/-- Mean-value corollary of Lemma 5.3: if `totalSensP q f ≤ B` for every `q ∈ [a, b] ⊆ [0, 1]`,
then `|expectP b f - expectP a f| ≤ B * (b - a)`. -/
theorem abs_expectP_sub_le_of_totalSensP_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    {a b B : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hB : ∀ q ∈ Set.Icc a b, totalSensP q f ≤ B) :
    |expectP b f - expectP a f| ≤ B * (b - a) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t => expectP t f) (deriv (fun t => expectP t f) x) (Set.Icc a b) x :=
    fun x _ => ((hasDerivAt_expectP f x).hasDerivWithinAt).congr_deriv
      (by rw [(hasDerivAt_expectP f x).deriv])
  have hbound : ∀ x ∈ Set.Ico a b, ‖deriv (fun t => expectP t f) x‖ ≤ B := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hx_icc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    exact (russo_margulis_one_sided_abs f (ha0.trans hx_icc.1) (hx_icc.2.trans hb1)).trans
      (hB x hx_icc)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b ⟨hab, le_rfl⟩
  simpa [Real.norm_eq_abs] using hseg

/-! ## Section 3: Biased Random Restrictions `R_{p, q}` and Two-Step Composition `Pre ∘ R_{p'}` -/

/-- Single-coordinate `(p, q)`-biased random restriction PMF: leaves `*` (`none`) with probability
`p`, sets `true` with probability `(1 - p) * q`, and sets `false` with probability
`(1 - p) * (1 - q)`. -/
def biasedCoordPMF (p q : ℝ) : Option Bool → ℝ
  | none => p
  | some true => (1 - p) * q
  | some false => (1 - p) * (1 - q)

/-- Sum of `biasedCoordPMF p q` over `Option Bool` equals `1`. -/
theorem sum_biasedCoordPMF (p q : ℝ) : ∑ o : Option Bool, biasedCoordPMF p q o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  unfold biasedCoordPMF
  ring

/-- `biasedCoordPMF p q o` is nonnegative for `p, q ∈ [0, 1]`. -/
theorem biasedCoordPMF_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (o : Option Bool) : 0 ≤ biasedCoordPMF p q o := by
  cases o with
  | none => exact hp0
  | some b =>
      cases b
      · unfold biasedCoordPMF; nlinarith
      · unfold biasedCoordPMF; nlinarith

/-- Product PMF of an independent `(p, q)`-biased random restriction `ρ ~ R_{p, q}`. -/
def biasedRestrictPMF {n : ℕ} (p q : ℝ) (ρ : Restriction n) : ℝ :=
  ∏ i : Fin n, biasedCoordPMF p q (ρ i)

/-- `biasedRestrictPMF p q ρ` is nonnegative for `p, q ∈ [0, 1]`. -/
theorem biasedRestrictPMF_nonneg {n : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ρ : Restriction n) : 0 ≤ biasedRestrictPMF p q ρ :=
  Finset.prod_nonneg fun i _ => biasedCoordPMF_nonneg hp0 hp1 hq0 hq1 (ρ i)

/-- Total mass of `biasedRestrictPMF p q` over all restrictions equals `1`. -/
theorem biasedRestrictPMF_sum_eq_one {n : ℕ} (p q : ℝ) :
    ∑ ρ : Restriction n, biasedRestrictPMF p q ρ = 1 := by
  unfold biasedRestrictPMF
  rw [← Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => biasedCoordPMF p q o)]
  exact Finset.prod_eq_one fun _ _ => sum_biasedCoordPMF p q

/-- Single-coordinate marginal preservation for `R_{p, q}` completed by `μ_q`. -/
private theorem biased_single_coord_marginal (p q : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1.getD ob.2 = c then
          biasedCoordPMF p q ob.1 * (if ob.2 then q else 1 - q)
        else 0) = if c then q else 1 - q := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  cases c <;> simp [biasedCoordPMF] <;> ring

/-- Single-coordinate marginal when forced to stay free (`none`). -/
private theorem biased_single_coord_marginal_free (p q : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1 = none ∧ ob.1.getD ob.2 = c then
          biasedCoordPMF p q ob.1 * (if ob.2 then q else 1 - q)
        else 0) = p * (if c then q else 1 - q) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  cases c <;> simp [biasedCoordPMF]

/-- **Exact Biased Random-Restriction Coordinate-Sensitivity Identity:**
`𝔼_{ρ ~ R_{p, q}}[sensP q (f|_ρ) i] = p · sensP q f i`. -/
theorem sensP_biased_random_restriction {n : ℕ} (p q : ℝ)
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ∑ ρ : Restriction n, biasedRestrictPMF p q ρ * sensP q (restrictBool f ρ) i =
      p * sensP q f i := by
  have hterm : ∀ ρ : Restriction n,
      biasedRestrictPMF p q ρ * sensP q (restrictBool f ρ) i =
        ∑ y : Fin n → Bool,
          if ρ i = none ∧ f (flipBit (completeAssign ρ y) i) ≠ f (completeAssign ρ y) then
            biasedRestrictPMF p q ρ * muPMF q y
          else 0 := by
    intro ρ
    unfold sensP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases hρi : ρ i with
    | none =>
        have hcomp : completeAssign ρ (flipBit y i) = flipBit (completeAssign ρ y) i := by
          funext j
          by_cases h : j = i
          · subst h; simp [completeAssign, hρi, flipBit]
          · simp [completeAssign, flipBit, h]
        simp only [restrictBool, hcomp, true_and]
        split_ifs <;> simp
    | some b =>
        have hcomp : completeAssign ρ (flipBit y i) = completeAssign ρ y := by
          funext j
          by_cases h : j = i
          · subst h; simp [completeAssign, hρi]
          · simp [completeAssign, flipBit, h]
        simp [restrictBool, hcomp]
  simp_rw [hterm]
  have hgroup :
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
          (if ρ i = none ∧ f (flipBit (completeAssign ρ y) i) ≠ f (completeAssign ρ y) then
            biasedRestrictPMF p q ρ * muPMF q y else 0) =
        ∑ x : Fin n → Bool,
          (if f (flipBit x i) ≠ f x then
            ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
              (if ρ i = none ∧ completeAssign ρ y = x then
                biasedRestrictPMF p q ρ * muPMF q y else 0)
          else 0) := by
    trans (∑ ρ : Restriction n, ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
      if x = completeAssign ρ y ∧ ρ i = none ∧ f (flipBit x i) ≠ f x then
        biasedRestrictPMF p q ρ * muPMF q y else 0)
    · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (completeAssign ρ y)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · trans (∑ x : Fin n → Bool, ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
        if x = completeAssign ρ y ∧ ρ i = none ∧ f (flipBit x i) ≠ f x then
          biasedRestrictPMF p q ρ * muPMF q y else 0)
      · trans (∑ ρ : Restriction n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if x = completeAssign ρ y ∧ ρ i = none ∧ f (flipBit x i) ≠ f x then
            biasedRestrictPMF p q ρ * muPMF q y else 0)
        · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hfx
        · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : ρ i = none <;> by_cases h2 : completeAssign ρ y = x
          · simp [h1, h2, hfx]
          · simp [h1, h2, Ne.symm h2]
          · simp [h1]
          · simp [h1]
        · refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun y _ => ?_
          simp [hfx]
  rw [hgroup]
  have hfiber : ∀ x : Fin n → Bool,
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
          (if ρ i = none ∧ completeAssign ρ y = x then
            biasedRestrictPMF p q ρ * muPMF q y else 0) =
        p * muPMF q x := by
    intro x
    let e : (Restriction n × (Fin n → Bool)) ≃ (Fin n → Option Bool × Bool) :=
      { toFun := fun pair j => (pair.1 j, pair.2 j)
        invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hsum1 :
        ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
            (if ρ i = none ∧ completeAssign ρ y = x then
              biasedRestrictPMF p q ρ * muPMF q y else 0) =
          ∑ z : Fin n → Option Bool × Bool,
            ∏ j : Fin n,
              if (j = i → (z j).1 = none) ∧ (z j).1.getD (z j).2 = x j then
                biasedCoordPMF p q (z j).1 * (if (z j).2 then q else 1 - q) else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨ρ, y⟩ => ?_
      have hcond :
          (ρ i = none ∧ completeAssign ρ y = x) ↔
            ∀ j : Fin n, (j = i → ρ j = none) ∧ (ρ j).getD (y j) = x j := by
        constructor
        · rintro ⟨h1, h2⟩ j
          exact ⟨fun hj => hj ▸ h1, congrFun h2 j⟩
        · intro h
          exact ⟨(h i).1 rfl, funext fun j => (h j).2⟩
      by_cases hc : ρ i = none ∧ completeAssign ρ y = x
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have hprod :
            ∏ j : Fin n,
                (if (j = i → (e (ρ, y) j).1 = none) ∧ (e (ρ, y) j).1.getD (e (ρ, y) j).2 = x j
                  then biasedCoordPMF p q (e (ρ, y) j).1 * (if (e (ρ, y) j).2 then q else 1 - q)
                  else 0) =
              ∏ j : Fin n,
                (biasedCoordPMF p q (ρ j) * (if y j then q else 1 - q)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [e, Equiv.coe_fn_mk]
          rw [ite_eq_left (hall j)]
        rw [hprod, Finset.prod_mul_distrib]
        rfl
      · rw [ite_eq_right hc]
        have hnot : ¬∀ j : Fin n, (j = i → ρ j = none) ∧ (ρ j).getD (y j) = x j :=
          fun hall => hc (hcond.mpr hall)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [e, Equiv.coe_fn_mk]
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hj h1 h2
    rw [hsum1]
    rw [← Fintype.prod_sum (fun (j : Fin n) (ob : Option Bool × Bool) =>
      if (j = i → ob.1 = none) ∧ ob.1.getD ob.2 = x j then
        biasedCoordPMF p q ob.1 * (if ob.2 then q else 1 - q) else 0)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_term :
        ∑ ob : Option Bool × Bool,
            (if (i = i → ob.1 = none) ∧ ob.1.getD ob.2 = x i then
              biasedCoordPMF p q ob.1 * (if ob.2 then q else 1 - q) else 0) =
          p * (if x i then q else 1 - q) := by
      simpa using biased_single_coord_marginal_free p q (x i)
    have hrest :
        ∏ j ∈ Finset.univ.erase i,
            ∑ ob : Option Bool × Bool,
              (if (j = i → ob.1 = none) ∧ ob.1.getD ob.2 = x j then
                biasedCoordPMF p q ob.1 * (if ob.2 then q else 1 - q) else 0) =
          ∏ j ∈ Finset.univ.erase i, (if x j then q else 1 - q) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simpa [hne] using biased_single_coord_marginal p q (x j)
    rw [hi_term, hrest, mul_assoc]
    congr 1
    unfold muPMF
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp_rw [hfiber]
  unfold sensP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- **Exact Biased Random-Restriction Total-Sensitivity Identity:**
`𝔼_{ρ ~ R_{p, q}}[totalSensP q (f|_ρ)] = p · totalSensP q f`. -/
theorem totalSensP_biased_random_restriction {n : ℕ} (p q : ℝ)
    (f : (Fin n → Bool) → Bool) :
    ∑ ρ : Restriction n, biasedRestrictPMF p q ρ * totalSensP q (restrictBool f ρ) =
      p * totalSensP q f := by
  unfold totalSensP
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => sensP_biased_random_restriction p q f i

/-- Composition of two partial restrictions: `ρ₁` fixes coordinates first, then `ρ₂` acts on
coordinates left live (`none`) by `ρ₁`. -/
def composeRestrict {n : ℕ} (ρ₁ ρ₂ : Restriction n) : Restriction n :=
  fun i => match ρ₁ i with
    | some b => some b
    | none => ρ₂ i

/-- Completing `composeRestrict ρ₁ ρ₂` with `y` equals completing `ρ₁` with `completeAssign ρ₂ y`.
-/
theorem completeAssign_composeRestrict {n : ℕ} (ρ₁ ρ₂ : Restriction n) (y : Fin n → Bool) :
    completeAssign (composeRestrict ρ₁ ρ₂) y = completeAssign ρ₁ (completeAssign ρ₂ y) := by
  funext i
  unfold completeAssign composeRestrict
  cases ρ₁ i <;> rfl

/-- Restricting by `composeRestrict ρ₁ ρ₂` equals restricting sequentially by `ρ₁` then `ρ₂`. -/
theorem restrictBool_composeRestrict {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ρ₁ ρ₂ : Restriction n) :
    restrictBool f (composeRestrict ρ₁ ρ₂) = restrictBool (restrictBool f ρ₁) ρ₂ := by
  funext y
  simp [restrictBool, completeAssign_composeRestrict]

/-- Single-coordinate PMF for an asymmetric pre-restriction `(r, a, b)` leaving `*` with weight `r`,
`some true` with weight `a`, and `some false` with weight `b`. -/
def preCoordPMF (r a b : ℝ) : Option Bool → ℝ
  | none => r
  | some true => a
  | some false => b

/-- Product PMF of an independent pre-restriction `Pre(r, a, b)`. -/
def preRestrictPMF {n : ℕ} (r a b : ℝ) (ρ : Restriction n) : ℝ :=
  ∏ i : Fin n, preCoordPMF r a b (ρ i)

/-- `preRestrictPMF r a b ρ` is nonnegative when `r, a, b ≥ 0`. -/
theorem preRestrictPMF_nonneg {n : ℕ} {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ρ : Restriction n) : 0 ≤ preRestrictPMF r a b ρ := by
  unfold preRestrictPMF
  refine Finset.prod_nonneg fun i _ => ?_
  cases h : ρ i with
  | none => exact hr
  | some v => cases v <;> simpa [preCoordPMF] using (by first | exact ha | exact hb)

/-- Total mass of `preRestrictPMF r a b` equals `1` when `r + a + b = 1`. -/
theorem preRestrictPMF_sum_eq_one {n : ℕ} {r a b : ℝ} (hsum : r + a + b = 1) :
    ∑ ρ : Restriction n, preRestrictPMF r a b ρ = 1 := by
  unfold preRestrictPMF
  rw [← Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => preCoordPMF r a b o)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  unfold preCoordPMF
  linarith

/-- Single-coordinate composition marginal of `Pre(r, a, b)` followed by unbiased `R_{p'}`. -/
private theorem pre_compose_coord_marginal {r a b p' p q : ℝ}
    (hnone : r * p' = p) (htrue : a + r * ((1 - p') / 2) = (1 - p) * q)
    (hfalse : b + r * ((1 - p') / 2) = (1 - p) * (1 - q)) (o : Option Bool) :
    ∑ pair : Option Bool × Option Bool,
        (if (match pair.1 with | some v => some v | none => pair.2) = o then
          preCoordPMF r a b pair.1 * coordPMF p' pair.2
        else 0) = biasedCoordPMF p q o := by
  rw [Fintype.sum_prod_type]
  cases o with
  | none =>
      simp only [Fintype.sum_option, Fintype.sum_bool, preCoordPMF, coordPMF, biasedCoordPMF]
      simpa using hnone
  | some v =>
      cases v
      · simp only [Fintype.sum_option, Fintype.sum_bool, preCoordPMF, coordPMF, biasedCoordPMF]
        simp only [↓reduceIte, Option.some.injEq, Bool.true_eq_false, reduceCtorEq,
          add_zero, zero_add]
        linarith
      · simp only [Fintype.sum_option, Fintype.sum_bool, preCoordPMF, coordPMF, biasedCoordPMF]
        simp only [↓reduceIte, Option.some.injEq, reduceCtorEq,
          Bool.false_eq_true, add_zero, zero_add]
        linarith

/-- **Exact Two-Step Factoring of Biased Restrictions (`R_{p, q} = Pre(r, a, b) ∘ R_{p'}`):**
Whenever `r * p' = p`, `a + r * (1 - p') / 2 = (1 - p) * q`, and
`b + r * (1 - p') / 2 = (1 - p) * (1 - q)`, the composition `composeRestrict ρ₁ ρ₂` of
independent `ρ₁ ~ Pre(r, a, b)` and `ρ₂ ~ R_{p'}` has exact law `R_{p, q}`. -/
theorem sum_composeRestrict_eq_biasedRestrictPMF {n : ℕ} {r a b p' p q : ℝ}
    (hnone : r * p' = p) (htrue : a + r * ((1 - p') / 2) = (1 - p) * q)
    (hfalse : b + r * ((1 - p') / 2) = (1 - p) * (1 - q))
    (g : Restriction n → ℝ) :
    ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
        preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ * g (composeRestrict ρ₁ ρ₂) =
      ∑ ρ : Restriction n, biasedRestrictPMF p q ρ * g ρ := by
  have hfiber : ∀ ρ : Restriction n,
      ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
          (if composeRestrict ρ₁ ρ₂ = ρ then preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ else 0) =
        biasedRestrictPMF p q ρ := by
    intro ρ
    let e : (Restriction n × Restriction n) ≃ (Fin n → Option Bool × Option Bool) :=
      { toFun := fun pair i => (pair.1 i, pair.2 i)
        invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hrew :
        ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
            (if composeRestrict ρ₁ ρ₂ = ρ then
              preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ else 0) =
          ∑ z : Fin n → Option Bool × Option Bool,
            ∏ i : Fin n,
              if (match (z i).1 with | some v => some v | none => (z i).2) = ρ i then
                preCoordPMF r a b (z i).1 * coordPMF p' (z i).2 else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨ρ₁, ρ₂⟩ => ?_
      have hcond : composeRestrict ρ₁ ρ₂ = ρ ↔
          ∀ i : Fin n, (match ρ₁ i with | some v => some v | none => ρ₂ i) = ρ i := by
        constructor
        · intro h i; exact congrFun h i
        · intro h; funext i; exact h i
      by_cases hc : composeRestrict ρ₁ ρ₂ = ρ
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have hprod :
            ∏ i : Fin n,
                (if (match (e (ρ₁, ρ₂) i).1 with | some v => some v | none => (e (ρ₁, ρ₂) i).2) =
                    ρ i
                  then preCoordPMF r a b (e (ρ₁, ρ₂) i).1 * coordPMF p' (e (ρ₁, ρ₂) i).2
                  else 0) =
              ∏ i : Fin n, (preCoordPMF r a b (ρ₁ i) * coordPMF p' (ρ₂ i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [e, Equiv.coe_fn_mk]
          rw [ite_eq_left (hall i)]
        rw [hprod, Finset.prod_mul_distrib]
        rfl
      · rw [ite_eq_right hc]
        have hnot : ¬∀ i : Fin n, (match ρ₁ i with | some v => some v | none => ρ₂ i) = ρ i :=
          fun hall => hc (hcond.mpr hall)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [e, Equiv.coe_fn_mk]
        rw [ite_eq_right hi]
    rw [hrew]
    rw [← Fintype.prod_sum (fun (i : Fin n) (pair : Option Bool × Option Bool) =>
      if (match pair.1 with | some v => some v | none => pair.2) = ρ i then
        preCoordPMF r a b pair.1 * coordPMF p' pair.2 else 0)]
    unfold biasedRestrictPMF
    refine Finset.prod_congr rfl fun i _ =>
      pre_compose_coord_marginal hnone htrue hfalse (ρ i)
  calc
    ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
        preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ * g (composeRestrict ρ₁ ρ₂)
        = ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n, ∑ ρ : Restriction n,
            if composeRestrict ρ₁ ρ₂ = ρ then
              preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ * g ρ else 0 := by
          refine Finset.sum_congr rfl fun ρ₁ _ => Finset.sum_congr rfl fun ρ₂ _ => ?_
          rw [Finset.sum_eq_single (composeRestrict ρ₁ ρ₂)]
          · simp
          · intro ρ _ hρ; simp [Ne.symm hρ]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ ρ : Restriction n, ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
          if composeRestrict ρ₁ ρ₂ = ρ then
            preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ * g ρ else 0 := by
          trans (∑ ρ₁ : Restriction n, ∑ ρ : Restriction n, ∑ ρ₂ : Restriction n,
            if composeRestrict ρ₁ ρ₂ = ρ then
              preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ * g ρ else 0)
          · refine Finset.sum_congr rfl fun ρ₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ ρ : Restriction n,
          (∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
            if composeRestrict ρ₁ ρ₂ = ρ then
              preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ else 0) * g ρ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ₂ _ => by split_ifs <;> ring
    _ = ∑ ρ : Restriction n, biasedRestrictPMF p q ρ * g ρ := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [hfiber ρ]

/-- Given `q ∈ [1/4, 3/4]` and `p' ∈ (0, 1]`, constructs parameters `(p, r, a, b)` factoring
`R_{p, q} = Pre(r, a, b) ∘ R_{p'}` with `p ≥ p' / 2`, `p ≤ 1`, and `r + a + b = 1`. -/
private theorem biased_factor_params {q p' : ℝ} (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4)
    (hp'_pos : 0 < p') (hp'_le : p' ≤ 1) :
    ∃ p r a b : ℝ,
      p' / 2 ≤ p ∧ p ≤ 1 ∧ 0 ≤ r ∧ 0 ≤ a ∧ 0 ≤ b ∧ r + a + b = 1 ∧
      r * p' = p ∧ a + r * ((1 - p') / 2) = (1 - p) * q ∧
      b + r * ((1 - p') / 2) = (1 - p) * (1 - q) := by
  let m : ℝ := min q (1 - q)
  have hm_lo : 1 / 4 ≤ m := le_min hq_lo (by linarith)
  have hm_hi : m ≤ 1 / 2 := by
    by_cases h : q ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  let D : ℝ := 1 - p' + 2 * m * p'
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith
  have hD_le : D ≤ 1 := by dsimp only [D]; nlinarith
  let p : ℝ := 2 * m * p' / D
  let r : ℝ := 2 * m / D
  let a : ℝ := (1 - p) * (q - m)
  let b : ℝ := (1 - p) * ((1 - q) - m)
  have hp_ge : p' / 2 ≤ p := by
    dsimp only [p]
    rw [le_div_iff₀ hD_pos]
    nlinarith
  have hp_le : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hD_pos]
    dsimp only [D]
    nlinarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hD_pos.le
  have ha_nn : 0 ≤ a := mul_nonneg (by linarith) (sub_nonneg.mpr (min_le_left _ _))
  have hb_nn : 0 ≤ b := mul_nonneg (by linarith) (sub_nonneg.mpr (min_le_right _ _))
  have hrp : r * p' = p := by dsimp only [r, p]; ring
  have h1p : 1 - p = (1 - p') / D := by
    dsimp only [p]
    field_simp [hD_pos.ne']
    dsimp only [D]
    ring
  have hhalf : r * ((1 - p') / 2) = (1 - p) * m := by
    rw [h1p]
    dsimp only [r]
    field_simp [hD_pos.ne']
  have htrue : a + r * ((1 - p') / 2) = (1 - p) * q := by
    rw [hhalf]; dsimp only [a]; ring
  have hfalse : b + r * ((1 - p') / 2) = (1 - p) * (1 - q) := by
    rw [hhalf]; dsimp only [b]; ring
  have hsum : r + a + b = 1 := by
    have h1 : a + b = (1 - p) * (1 - 2 * m) := by dsimp only [a, b]; ring
    have h2 : r = p + 2 * (1 - p) * m := by
      rw [h1p]; dsimp only [r, p]
      field_simp [hD_pos.ne']
      ring
    linarith
  exact ⟨p, r, a, b, hp_ge, hp_le, hr_nn, ha_nn, hb_nn, hsum, hrp, htrue, hfalse⟩

/-! ## Section 4: Biased `AC⁰` Sensitivity Bound on `[1/4, 3/4]` (Self-Contained Lemma 5.4) -/

/-- For any Boolean function `f` and `q ∈ [1/4, 3/4]`, at least `1/4` of `sensP q f i` comes from
inputs where `f x = true` and `f (flipBit x i) = false`. -/
private theorem sensP_le_four_mul_true_sens {n : ℕ} {q : ℝ} (hq_lo : 1 / 4 ≤ q)
    (hq_hi : q ≤ 3 / 4) (f : (Fin n → Bool) → Bool) (i : Fin n) :
    sensP q f i ≤
      4 * ∑ x : Fin n → Bool,
        if f x = true ∧ f (flipBit x i) = false then muPMF q x else 0 := by
  have hpart :
      sensP q f i =
        (∑ x : Fin n → Bool, if f x = true ∧ f (flipBit x i) = false then muPMF q x else 0) +
        (∑ x : Fin n → Bool, if f x = false ∧ f (flipBit x i) = true then muPMF q x else 0) := by
    unfold sensP
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f x <;> cases f (flipBit x i) <;> simp
  have hbij :
      (∑ x : Fin n → Bool, if f x = false ∧ f (flipBit x i) = true then muPMF q x else 0) =
        ∑ x : Fin n → Bool,
          if f x = true ∧ f (flipBit x i) = false then muPMF q (flipBit x i) else 0 := by
    refine Fintype.sum_equiv (flipBitEquiv i) _ _ fun x => ?_
    simp only [flipBitEquiv, Equiv.coe_fn_mk, flipBit_invol]
    cases f x <;> cases f (flipBit x i) <;> simp
  rw [hpart, hbij, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, (if x j then q else 1 - q) :=
      Finset.prod_nonneg fun j _ => by cases x j <;> simp <;> linarith
    have hm1 : muPMF q x =
        (if x i then q else 1 - q) * ∏ j ∈ Finset.univ.erase i, (if x j then q else 1 - q) := by
      unfold muPMF
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hm2 : muPMF q (flipBit x i) =
        (if !x i then q else 1 - q) * ∏ j ∈ Finset.univ.erase i, (if x j then q else 1 - q) := by
      unfold muPMF
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), flipBit_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by rw [flipBit_ne x (Finset.ne_of_mem_erase hj)]
    rw [hm1, hm2]
    cases x i <;> simp <;> nlinarith
  · linarith

/-- **Width-`w` DNF Biased Sensitivity Bound (`q ∈ [1/4, 3/4]`):**
Every `w`-DNF `F` satisfies `totalSensP q F.eval ≤ 4 * w`. -/
theorem width_w_dnf_totalSensP_le {n w : ℕ} (F : DNF n) (hw : F.hasWidth w)
    {q : ℝ} (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4) :
    totalSensP q F.eval ≤ 4 * (w : ℝ) := by
  have h1 :
      totalSensP q F.eval ≤
        4 * ∑ x : Fin n → Bool,
          muPMF q x *
            ((Finset.univ.filter (fun i : Fin n =>
              F.eval x = true ∧ F.eval (flipBit x i) = false)).card : ℝ) := by
    calc
      totalSensP q F.eval
          ≤ ∑ i : Fin n, 4 * ∑ x : Fin n → Bool,
              if F.eval x = true ∧ F.eval (flipBit x i) = false then muPMF q x else 0 :=
            Finset.sum_le_sum fun i _ => sensP_le_four_mul_true_sens hq_lo hq_hi F.eval i
      _ = 4 * ∑ i : Fin n, ∑ x : Fin n → Bool,
            if F.eval x = true ∧ F.eval (flipBit x i) = false then muPMF q x else 0 := by
          rw [← Finset.mul_sum]
      _ = 4 * ∑ x : Fin n → Bool, ∑ i : Fin n,
            if F.eval x = true ∧ F.eval (flipBit x i) = false then muPMF q x else 0 := by
          rw [Finset.sum_comm]
      _ = 4 * ∑ x : Fin n → Bool,
            muPMF q x *
              ((Finset.univ.filter (fun i : Fin n =>
                F.eval x = true ∧ F.eval (flipBit x i) = false)).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hpt : ∀ x : Fin n → Bool,
      ((Finset.univ.filter (fun i : Fin n =>
        F.eval x = true ∧ F.eval (flipBit x i) = false)).card : ℝ) ≤ (w : ℝ) := by
    intro x
    by_cases hFx : F.eval x = true
    · obtain ⟨T, hTF, hTx⟩ := List.any_eq_true.mp hFx
      have hsub :
          Finset.univ.filter (fun i : Fin n =>
              F.eval x = true ∧ F.eval (flipBit x i) = false) ⊆
            (T.map Lit.var).toFinset := by
        intro i hi
        have hfl : F.eval (flipBit x i) = false := (Finset.mem_filter.mp hi).2.2
        by_contra hnot
        have hTflip : Term.eval (flipBit x i) T = true := by
          apply List.all_eq_true.mpr
          intro l hl
          have hne : l.var ≠ i := by
            intro heq
            apply hnot
            rw [List.mem_toFinset, List.mem_map]
            exact ⟨l, hl, heq⟩
          have hlit : l.eval x = true := List.all_eq_true.mp hTx l hl
          simpa [Lit.eval, flipBit_ne x hne] using hlit
        have hFtrue : F.eval (flipBit x i) = true :=
          List.any_eq_true.mpr ⟨T, hTF, hTflip⟩
        rw [hFtrue] at hfl
        exact Bool.noConfusion hfl
      have hcard :
          (Finset.univ.filter (fun i : Fin n =>
              F.eval x = true ∧ F.eval (flipBit x i) = false)).card ≤ w :=
        (Finset.card_le_card hsub).trans
          ((List.toFinset_card_le _).trans (by rw [List.length_map]; exact hw T hTF))
      exact_mod_cast hcard
    · have hempty :
          Finset.univ.filter (fun i : Fin n =>
              F.eval x = true ∧ F.eval (flipBit x i) = false) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        exact hFx (Finset.mem_filter.mp hi).2.1
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg w
  have h2 :
      ∑ x : Fin n → Bool,
          muPMF q x *
            ((Finset.univ.filter (fun i : Fin n =>
              F.eval x = true ∧ F.eval (flipBit x i) = false)).card : ℝ) ≤ (w : ℝ) := by
    calc
      _ ≤ ∑ x : Fin n → Bool, muPMF q x * (w : ℝ) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hpt x) (muPMF_nonneg (by linarith) (by linarith) x)
      _ = (∑ x : Fin n → Bool, muPMF q x) * (w : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (w : ℝ) := by rw [sum_muPMF_eq_one, one_mul]
  linarith

/-- **Width-`w` CNF Biased Sensitivity Bound (`q ∈ [1/4, 3/4]`):**
Every `w`-CNF `F` satisfies `totalSensP q F.eval ≤ 4 * w`. -/
theorem width_w_cnf_totalSensP_le {n w : ℕ} (F : CNF n) (hw : F.hasWidth w)
    {q : ℝ} (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4) :
    totalSensP q F.eval ≤ 4 * (w : ℝ) := by
  have hw_dnf : F.negToDNF.hasWidth w := by
    intro T hT
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hT
    rw [List.length_map]
    exact hw C hC
  have heq : F.eval = fun x => !(F.negToDNF.eval x) := by
    funext x
    rw [CNF.eval_negToDNF, Bool.not_not]
  rw [heq, totalSensP_neg]
  exact width_w_dnf_totalSensP_le F.negToDNF hw_dnf hq_lo hq_hi

/-- Union bound over all `.base` gates of a `TopAC0 n` under `R_{p'}`:
`Pr_{ρ ~ R_{p'}}[¬C.IsGoodRestrict w ρ] ≤ C.gates.length * (16 * w * p')^w`. -/
private theorem topAC0_bad_prob_rp_le {n w : ℕ} (C : TopAC0 n) (hbw : C.baseWidthLe w)
    {p' : ℝ} (hp0 : 0 ≤ p') (hp1 : p' ≤ 1 / 2) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ¬C.IsGoodRestrict w ρ),
        restrictPMF p' ρ ≤ (C.gates.length : ℝ) * (16 * (w : ℝ) * p') ^ w := by
  have hgen : ∀ (gs : List (TopGate n)),
      (∀ g ∈ gs, match g with | .base b => b.hasWidth w | _ => True) →
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
          ¬gs.all (TopGate.isGood w ρ) = true),
          restrictPMF p' ρ ≤ (gs.length : ℝ) * (16 * (w : ℝ) * p') ^ w := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons g gs ih =>
        intro hgs
        have htail := ih fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
        have hhd := hgs g List.mem_cons_self
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        cases g with
        | base b =>
            let S₁ := Finset.univ.filter (fun ρ : Restriction n => w ≤ (b.cdt ρ).depth)
            let S₂ := Finset.univ.filter (fun ρ : Restriction n =>
              ¬gs.all (TopGate.isGood w ρ) = true)
            have hsub :
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.base b :: gs).all (TopGate.isGood w ρ) = true) ⊆ S₁ ∪ S₂ := by
              intro ρ hρ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                List.all_cons, Bool.and_eq_true, TopGate.isGood, decide_eq_true_eq,
                not_and, S₁, S₂] at hρ ⊢
              by_cases h1 : (b.cdt ρ).depth ≤ w
              · right; exact hρ h1
              · left; omega
            have hle_u :
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.base b :: gs).all (TopGate.isGood w ρ) = true),
                  restrictPMF p' ρ ≤
                  (∑ ρ ∈ S₁, restrictPMF p' ρ) + (∑ ρ ∈ S₂, restrictPMF p' ρ) := by
              calc
                _ ≤ ∑ ρ ∈ S₁ ∪ S₂, restrictPMF p' ρ :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub
                        (fun ρ _ _ => restrictPMF_nonneg hp0 (by linarith) ρ)
                _ ≤ (∑ ρ ∈ S₁, restrictPMF p' ρ) + (∑ ρ ∈ S₂, restrictPMF p' ρ) := by
                      have hu := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
                        (f := fun ρ => restrictPMF p' ρ)
                      have hi_nn : 0 ≤ ∑ ρ ∈ S₁ ∩ S₂, restrictPMF p' ρ :=
                        Finset.sum_nonneg fun ρ _ => restrictPMF_nonneg hp0 (by linarith) ρ
                      linarith
            have hb_sw := widthBase_switching_rp (t := w) b hhd hp0 hp1
            have hpow_nn : 0 ≤ (16 * (w : ℝ) * p') ^ w := by positivity
            linarith
        | andGate cs =>
            have heq :
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.andGate cs :: gs).all (TopGate.isGood w ρ) = true) =
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬gs.all (TopGate.isGood w ρ) = true) := by
              ext ρ; simp [TopGate.isGood]
            rw [heq]
            have hpow_nn : 0 ≤ (16 * (w : ℝ) * p') ^ w := by positivity
            linarith
        | orGate cs =>
            have heq :
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.orGate cs :: gs).all (TopGate.isGood w ρ) = true) =
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬gs.all (TopGate.isGood w ρ) = true) := by
              ext ρ; simp [TopGate.isGood]
            rw [heq]
            have hpow_nn : 0 ≤ (16 * (w : ℝ) * p') ^ w := by positivity
            linarith
  exact hgen C.gates hbw

/-- Helper: `foldl max` bounded by `0` implies all list entries are `0`. -/
private theorem list_foldl_max_eq_zero {l : List ℕ} {a : ℕ}
    (h : l.foldl max a = 0) : a = 0 ∧ ∀ x ∈ l, x = 0 := by
  induction l generalizing a with
  | nil => exact ⟨h, fun _ hx => by cases hx⟩
  | cons x xs ih =>
      simp only [List.foldl_cons] at h
      obtain ⟨hmax, hxs⟩ := ih h
      have ha : a = 0 := by omega
      have hx : x = 0 := by omega
      exact ⟨ha, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hxs y hy'⟩

/-- Helper: if a `TopAC0` gate at index `k` has `topDepth = 0`, it must be a `.base` gate. -/
private theorem topGate_is_base_of_depth_zero {n : ℕ} (C : TopAC0 n)
    (hwf : C.WellFormed) (hdep : C.topDepth = 0) :
    ∃ b : WidthBase n, C.gates[C.output]'hwf.1 = .base b := by
  have hk_len : C.output < (topDepths C.gates).length := by
    rw [topDepths_length]; exact hwf.1
  have hmem : (topDepths C.gates)[C.output]'hk_len ∈ topDepths C.gates := List.getElem_mem hk_len
  have h0 : (topDepths C.gates)[C.output]'hk_len = 0 :=
    (list_foldl_max_eq_zero hdep).2 _ hmem
  have hget : (topDepths C.gates).getD C.output 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len, h0]
  -- Evaluate `topDepths` at index `C.output`.
  have htd_eq : (topDepths C.gates).getD C.output 0 =
      topGateDepth (topDepths (C.gates.take C.output)) (C.gates[C.output]'hwf.1) := by
    have hsplit : C.gates =
        C.gates.take C.output ++ [C.gates[C.output]'hwf.1] ++ C.gates.drop (C.output + 1) := by
      rw [List.append_assoc]
      have h1 : C.gates.take (C.output + 1) =
          C.gates.take C.output ++ [C.gates[C.output]'hwf.1] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hwf.1]; simp
      rw [← List.append_assoc, ← h1, List.take_append_drop]
    have hlen : (topDepths (C.gates.take C.output)).length = C.output := by
      rw [topDepths_length, List.length_take, Nat.min_eq_left hwf.1.le]
    have hlt : C.output <
        (topDepths (C.gates.take C.output) ++
          [topGateDepth (topDepths (C.gates.take C.output)) (C.gates[C.output]'hwf.1)]).length := by
      rw [List.length_append, List.length_singleton, hlen]; omega
    calc
      (topDepths C.gates).getD C.output 0
          = (topDepths (C.gates.take C.output ++ [C.gates[C.output]'hwf.1] ++
              C.gates.drop (C.output + 1))).getD C.output 0 := by rw [← hsplit]
      _ = ((C.gates.drop (C.output + 1)).foldl (fun ds g => ds ++ [topGateDepth ds g])
            (topDepths (C.gates.take C.output) ++
              [topGateDepth (topDepths (C.gates.take C.output))
                (C.gates[C.output]'hwf.1)])).getD C.output 0 := by
            unfold topDepths
            rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      _ = (topDepths (C.gates.take C.output) ++
            [topGateDepth (topDepths (C.gates.take C.output))
              (C.gates[C.output]'hwf.1)]).getD C.output 0 :=
            topDepths_foldl_getD_prev _ _ hlt
      _ = topGateDepth (topDepths (C.gates.take C.output)) (C.gates[C.output]'hwf.1) := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
  rw [htd_eq] at hget
  cases hg : C.gates[C.output]'hwf.1 with
  | base b => exact ⟨b, rfl⟩
  | andGate cs => simp [hg, topGateDepth] at hget
  | orGate cs => simp [hg, topGateDepth] at hget

/-- **Biased `TopAC0` Total-Sensitivity Bound (`q ∈ [1/4, 3/4]`, Zero `n`-Dependence):**
Whenever `1 ≤ w` and `128 * w * s ≤ 2 ^ w`, every well-formed `TopAC0 n` with
`C.gates.length ≤ s`, `C.topDepth ≤ k`, and `C.baseWidthLe w` satisfies
`totalSensP q C.eval ≤ (128 * w) ^ k * (4 * w)`. -/
theorem topAC0_totalSensP_le {n s w : ℕ} {q : ℝ} (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4)
    (hw : 1 ≤ w) (hws : 128 * w * s ≤ 2 ^ w) :
    ∀ k : ℕ, ∀ C : TopAC0 n,
      C.WellFormed → C.gates.length ≤ s → C.topDepth ≤ k → C.baseWidthLe w →
      totalSensP q C.eval ≤ (128 * (w : ℝ)) ^ k * (4 * (w : ℝ)) := by
  intro k
  induction k with
  | zero =>
      intro C hwf _ hdep hbw
      obtain ⟨b, hb⟩ := topGate_is_base_of_depth_zero C hwf (Nat.eq_zero_of_le_zero hdep)
      have heval : C.eval = b.eval := by
        funext x
        unfold TopAC0.eval
        have hsplit : C.gates =
            C.gates.take C.output ++ [C.gates[C.output]'hwf.1] ++ C.gates.drop (C.output + 1) := by
          rw [List.append_assoc]
          have h1 : C.gates.take (C.output + 1) =
              C.gates.take C.output ++ [C.gates[C.output]'hwf.1] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hwf.1]; simp
          rw [← List.append_assoc, ← h1, List.take_append_drop]
        have hlen : (topEvalGates x (C.gates.take C.output) []).length = C.output := by
          rw [topEvalGates_length, List.length_nil, zero_add, List.length_take,
            Nat.min_eq_left hwf.1.le]
        have hlt : C.output <
            (topEvalGates x (C.gates.take C.output) [] ++
              [(C.gates[C.output]'hwf.1).eval x
                (topEvalGates x (C.gates.take C.output) [])]).length := by
          rw [List.length_append, List.length_singleton, hlen]; omega
        calc
          (topEvalGates x C.gates []).getD C.output false
              = (topEvalGates x (C.gates.take C.output ++ [C.gates[C.output]'hwf.1] ++
                  C.gates.drop (C.output + 1)) []).getD C.output false := by rw [← hsplit]
          _ = (topEvalGates x (C.gates.drop (C.output + 1))
                (topEvalGates x (C.gates.take C.output) [] ++
                  [(C.gates[C.output]'hwf.1).eval x
                    (topEvalGates x (C.gates.take C.output) [])])).getD C.output false := by
                unfold topEvalGates
                rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
          _ = (topEvalGates x (C.gates.take C.output) [] ++
                [(C.gates[C.output]'hwf.1).eval x
                  (topEvalGates x (C.gates.take C.output) [])]).getD C.output false :=
                topEvalGates_getD_prev x _ _ hlt
          _ = (C.gates[C.output]'hwf.1).eval x
                (topEvalGates x (C.gates.take C.output) []) := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
          _ = b.eval x := by rw [hb]; rfl
      have hbw_b : b.hasWidth w := hbw (.base b) (hb ▸ List.getElem_mem hwf.1)
      rw [heval, pow_zero, one_mul]
      cases b with
      | dnf F => exact width_w_dnf_totalSensP_le F hbw_b hq_lo hq_hi
      | cnf F => exact width_w_cnf_totalSensP_le F hbw_b hq_lo hq_hi
  | succ k ih =>
      classical
      let S_fn : Finset ((Fin n → Bool) → Bool) :=
        Finset.univ.filter (fun f =>
          ∃ C : TopAC0 n, C.WellFormed ∧ C.gates.length ≤ s ∧ C.topDepth ≤ k + 1 ∧
            C.baseWidthLe w ∧ C.eval = f)
      intro C₀ hwf₀ hlen₀ hdep₀ hbw₀
      have hne : S_fn.Nonempty := ⟨C₀.eval, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, C₀, hwf₀, hlen₀, hdep₀, hbw₀, rfl⟩⟩
      obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image S_fn (totalSensP q) hne
      obtain ⟨C, hwf, hlen, hdep, hbw, hfeq⟩ := (Finset.mem_filter.mp hf_mem).2
      have hC0_le : totalSensP q C₀.eval ≤ totalSensP q f_max :=
        hf_max C₀.eval (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₀, hwf₀, hlen₀, hdep₀, hbw₀, rfl⟩)
      -- Choose `p' = 1 / (32 * w)` and factor `R_{p, q} = Pre(r, a, b) ∘ R_{p'}`.
      let p' : ℝ := (32 * (w : ℝ))⁻¹
      have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      have hp'_pos : 0 < p' := by dsimp only [p']; positivity
      have hp'_le_half : p' ≤ 1 / 2 := by
        dsimp only [p']
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      obtain ⟨p, r, a, b, hp_ge, hp_le, hr_nn, ha_nn, hb_nn, hrab, hnone, htrue, hfalse⟩ :=
        biased_factor_params hq_lo hq_hi hp'_pos (hp'_le_half.trans (by norm_num))
      have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
      have hrr := totalSensP_biased_random_restriction p q f_max
      have hfac := sum_composeRestrict_eq_biasedRestrictPMF hnone htrue hfalse
        (fun ρ => totalSensP q (restrictBool f_max ρ))
      -- Bound the inner `R_{p'}` expectation for every fixed pre-restriction `ρ₁`.
      let B : ℝ := (128 * (w : ℝ)) ^ k * (4 * (w : ℝ))
      have hB_nn : 0 ≤ B := by positivity
      have hM_nn : 0 ≤ totalSensP q f_max := totalSensP_nonneg (by linarith) (by linarith) f_max
      have hbad_cap : (s : ℝ) * (16 * (w : ℝ) * p') ^ w ≤ p / 2 := by
        have h16 : 16 * (w : ℝ) * p' = (2 : ℝ)⁻¹ := by
          dsimp only [p']
          field_simp [show (w : ℝ) ≠ 0 by linarith]
          norm_num
        rw [h16, inv_pow]
        have hwsR : 128 * (w : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hws
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
        have h1 : (s : ℝ) * ((2 : ℝ) ^ w)⁻¹ ≤ (128 * (w : ℝ))⁻¹ := by
          rw [mul_inv_le_iff₀ h2pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        have h2 : (128 * (w : ℝ))⁻¹ ≤ p / 2 := by
          have : (128 * (w : ℝ))⁻¹ = (p' / 2) / 2 := by dsimp only [p']; ring
          linarith
        exact h1.trans h2
      have hinner : ∀ ρ₁ : Restriction n,
          ∑ ρ₂ : Restriction n,
              restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤
            B + (p / 2) * totalSensP q f_max := by
        intro ρ₁
        let C₁ : TopAC0 n := C.restrict ρ₁
        have hwf₁ : C₁.WellFormed := TopAC0.wellFormed_restrict ρ₁ hwf
        have hlen₁ : C₁.gates.length ≤ s := by rw [TopAC0.gates_length_restrict]; exact hlen
        have hdep₁ : C₁.topDepth ≤ k + 1 := by rw [TopAC0.topDepth_restrict]; exact hdep
        have hbw₁ : C₁.baseWidthLe w := TopAC0.baseWidthLe_restrict ρ₁ hbw
        let Good := Finset.univ.filter (fun ρ₂ : Restriction n => C₁.IsGoodRestrict w ρ₂)
        let Bad := Finset.univ.filter (fun ρ₂ : Restriction n => ¬C₁.IsGoodRestrict w ρ₂)
        have hpart :
            ∑ ρ₂ : Restriction n,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) =
              (∑ ρ₂ ∈ Good,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))) +
              (∑ ρ₂ ∈ Bad,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun ρ₂ => C₁.IsGoodRestrict w ρ₂) _).symm
        have hgood_sum :
            ∑ ρ₂ ∈ Good,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤ B := by
          have hpt : ∀ ρ₂ ∈ Good,
              totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤ B := by
            intro ρ₂ hρ₂
            have hg : C₁.IsGoodRestrict w ρ₂ := (Finset.mem_filter.mp hρ₂).2
            obtain ⟨hclen, hcwf, hcbw, hcdep, hceval⟩ := C₁.collapse_spec ρ₂ hwf₁ hg
            have heq : restrictBool f_max (composeRestrict ρ₁ ρ₂) = (C₁.collapse ρ₂).eval := by
              funext y
              rw [hceval y, TopAC0.eval_restrict, restrictBool, ← hfeq,
                completeAssign_composeRestrict]
            rw [heq]
            exact ih (C₁.collapse ρ₂) hcwf (hclen ▸ hlen₁) (by omega) hcbw
          calc
            ∑ ρ₂ ∈ Good,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))
                ≤ ∑ ρ₂ ∈ Good, restrictPMF p' ρ₂ * B :=
                  Finset.sum_le_sum fun ρ₂ hρ₂ =>
                    mul_le_mul_of_nonneg_left (hpt ρ₂ hρ₂)
                      (restrictPMF_nonneg hp'_pos.le (by linarith) ρ₂)
            _ = (∑ ρ₂ ∈ Good, restrictPMF p' ρ₂) * B := (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * B := by
                  refine mul_le_mul_of_nonneg_right ?_ hB_nn
                  calc
                    ∑ ρ₂ ∈ Good, restrictPMF p' ρ₂ ≤ ∑ ρ₂ : Restriction n, restrictPMF p' ρ₂ :=
                      Finset.sum_le_univ_sum_of_nonneg fun ρ₂ =>
                        restrictPMF_nonneg hp'_pos.le (by linarith) ρ₂
                    _ = 1 := restrictPMF_sum_eq_one p'
            _ = B := one_mul B
        have hbad_sum :
            ∑ ρ₂ ∈ Bad,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤
              (p / 2) * totalSensP q f_max := by
          have hpt : ∀ ρ₂ ∈ Bad,
              totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤ totalSensP q f_max := by
            intro ρ₂ _
            have heq : restrictBool f_max (composeRestrict ρ₁ ρ₂) = (C₁.restrict ρ₂).eval := by
              funext y
              rw [TopAC0.eval_restrict, TopAC0.eval_restrict, restrictBool, ← hfeq,
                completeAssign_composeRestrict]
            have hmem : restrictBool f_max (composeRestrict ρ₁ ρ₂) ∈ S_fn :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₁.restrict ρ₂,
                TopAC0.wellFormed_restrict ρ₂ hwf₁,
                by rw [TopAC0.gates_length_restrict]; exact hlen₁,
                by rw [TopAC0.topDepth_restrict]; exact hdep₁,
                TopAC0.baseWidthLe_restrict ρ₂ hbw₁, heq.symm⟩
            exact hf_max _ hmem
          have hbp : ∑ ρ₂ ∈ Bad, restrictPMF p' ρ₂ ≤ p / 2 := by
            have h1 := topAC0_bad_prob_rp_le C₁ hbw₁ hp'_pos.le hp'_le_half
            have hlenR : (C₁.gates.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlen₁
            have h2 : (C₁.gates.length : ℝ) * (16 * (w : ℝ) * p') ^ w ≤
                (s : ℝ) * (16 * (w : ℝ) * p') ^ w :=
              mul_le_mul_of_nonneg_right hlenR (by positivity)
            exact h1.trans (h2.trans hbad_cap)
          calc
            ∑ ρ₂ ∈ Bad,
                restrictPMF p' ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))
                ≤ ∑ ρ₂ ∈ Bad, restrictPMF p' ρ₂ * totalSensP q f_max :=
                  Finset.sum_le_sum fun ρ₂ hρ₂ =>
                    mul_le_mul_of_nonneg_left (hpt ρ₂ hρ₂)
                      (restrictPMF_nonneg hp'_pos.le (by linarith) ρ₂)
            _ = (∑ ρ₂ ∈ Bad, restrictPMF p' ρ₂) * totalSensP q f_max := (Finset.sum_mul _ _ _).symm
            _ ≤ (p / 2) * totalSensP q f_max := mul_le_mul_of_nonneg_right hbp hM_nn
        linarith
      -- Average `hinner` over `ρ₁ ~ Pre(r, a, b)`.
      have havg : p * totalSensP q f_max ≤ B + (p / 2) * totalSensP q f_max := by
        rw [← hrr, ← hfac]
        calc
          ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
              preRestrictPMF r a b ρ₁ * restrictPMF p' ρ₂ *
                totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))
              = ∑ ρ₁ : Restriction n, preRestrictPMF r a b ρ₁ *
                  ∑ ρ₂ : Restriction n, restrictPMF p' ρ₂ *
                    totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) := by
                refine Finset.sum_congr rfl fun ρ₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ρ₂ _ => by ring
          _ ≤ ∑ ρ₁ : Restriction n, preRestrictPMF r a b ρ₁ * (B + (p / 2) * totalSensP q f_max) :=
                Finset.sum_le_sum fun ρ₁ _ =>
                  mul_le_mul_of_nonneg_left (hinner ρ₁) (preRestrictPMF_nonneg hr_nn ha_nn hb_nn ρ₁)
          _ = (∑ ρ₁ : Restriction n, preRestrictPMF r a b ρ₁) *
                (B + (p / 2) * totalSensP q f_max) := (Finset.sum_mul _ _ _).symm
          _ = B + (p / 2) * totalSensP q f_max := by rw [preRestrictPMF_sum_eq_one hrab, one_mul]
      have hhalf_le : (p / 2) * totalSensP q f_max ≤ B := by linarith
      have hp_inv : 2 / p ≤ 128 * (w : ℝ) := by
        rw [div_le_iff₀ hp_pos]
        have : p' / 2 = (64 * (w : ℝ))⁻¹ := by dsimp only [p']; ring
        have h1 : 128 * (w : ℝ) * (64 * (w : ℝ))⁻¹ = 2 := by
          field_simp [show (w : ℝ) ≠ 0 by linarith]
          norm_num
        nlinarith
      have hfin : totalSensP q f_max ≤ 128 * (w : ℝ) * B := by
        have hstep : totalSensP q f_max ≤ (2 / p) * B := by
          have : totalSensP q f_max = (2 / p) * ((p / 2) * totalSensP q f_max) := by
            field_simp [hp_pos.ne']
          rw [this]
          exact mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        exact hstep.trans (mul_le_mul_of_nonneg_right hp_inv hB_nn)
      have hpow : 128 * (w : ℝ) * B = (128 * (w : ℝ)) ^ (k + 1) * (4 * (w : ℝ)) := by
        dsimp only [B]; rw [pow_succ]; ring
      exact hC0_le.trans (hfin.trans_eq hpow)

/-- Width parameter arithmetic for biased `DeMorganAC0` trimming (`w = 3 * Nat.log 2 (s + 1) + 12`).
-/
private theorem gmz23_width_params (s : ℕ) :
    let w := 3 * Nat.log 2 (s + 1) + 12
    1 ≤ w ∧ 128 * w * s ≤ 2 ^ w ∧ (s : ℝ) * (3 / 4 : ℝ) ^ w ≤ 1 / 8 := by
  intro w
  let k := Nat.log 2 (s + 1)
  have hlt : s + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (s + 1)
  have h1 : 1 ≤ w := by omega
  have hlin : ∀ m : ℕ, 128 * (3 * m + 12) ≤ 2 ^ (2 * m + 11) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hpow : 2 ^ (2 * (m + 1) + 11) = 4 * 2 ^ (2 * m + 11) := by
          have : 2 * (m + 1) + 11 = (2 * m + 11) + 2 := by omega
          rw [this, pow_add]; ring
        omega
  have h2 : 128 * w * s ≤ 2 ^ w := by
    calc
      128 * w * s ≤ 2 ^ (2 * k + 11) * 2 ^ (k + 1) := Nat.mul_le_mul (hlin k) (by omega)
      _ = 2 ^ (2 * k + 11 + (k + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ w := by congr 1; omega
  have h3 : (s : ℝ) * (3 / 4 : ℝ) ^ w ≤ 1 / 8 := by
    have hpow3 : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2 := by norm_num
    have hle_w : 3 * (k + 4) ≤ w := by omega
    have hpow_le : (3 / 4 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ (k + 4) := by
      calc
        (3 / 4 : ℝ) ^ w ≤ (3 / 4 : ℝ) ^ (3 * (k + 4)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_w
        _ = ((3 / 4 : ℝ) ^ 3) ^ (k + 4) := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (k + 4) := pow_le_pow_left₀ (by positivity) hpow3 (k + 4)
    have hsR : (s : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast (by omega : s ≤ 2 ^ (k + 1))
    calc
      (s : ℝ) * (3 / 4 : ℝ) ^ w ≤ (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 4) :=
        mul_le_mul hsR hpow_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ 3) := by rw [← pow_add]
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k + 1) * (1 / 8 : ℝ) := by rw [mul_pow]; ring
      _ = 1 / 8 := by norm_num
  exact ⟨h1, h2, h3⟩

/-- **Self-Contained Biased `AC⁰` Total-Sensitivity Bound (`Nat.log` form, `q ∈ [1/4, 3/4]`):**
For every depth `d ≥ 2`, size `s`, and `q ∈ [1/4, 3/4]`, every well-formed `DeMorganAC0 n` with
`C.depth ≤ d` and `C.gates.length ≤ s` satisfies
`totalSensP q C.eval ≤ (128 * (3 * Nat.log 2 (s + 1) + 12)) ^ (d - 1)`. -/
theorem dmAC0_totalSensP_bound_natLog {n d s : ℕ} {q : ℝ} (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4)
    (hd : 2 ≤ d) (C₀ : DeMorganAC0 n) (hwf₀ : C₀.WellFormed) (hdep₀ : C₀.depth ≤ d)
    (hlen₀ : C₀.gates.length ≤ s) :
    totalSensP q C₀.eval ≤ (128 * ((3 * Nat.log 2 (s + 1) + 12 : ℕ) : ℝ)) ^ (d - 1) := by
  classical
  let w := 3 * Nat.log 2 (s + 1) + 12
  obtain ⟨hw1, hws, htrim_prob⟩ := gmz23_width_params s
  let S_fn : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.filter (fun f =>
      ∃ C : DeMorganAC0 n, C.WellFormed ∧ C.depth ≤ d ∧ C.gates.length ≤ s ∧ C.eval = f)
  have hne : S_fn.Nonempty := ⟨C₀.eval, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, C₀, hwf₀, hdep₀, hlen₀, rfl⟩⟩
  obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image S_fn (totalSensP q) hne
  obtain ⟨C, hwf, hdep, hlen, hfeq⟩ := (Finset.mem_filter.mp hf_mem).2
  have hC0_le : totalSensP q C₀.eval ≤ totalSensP q f_max :=
    hf_max C₀.eval (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₀, hwf₀, hdep₀, hlen₀, rfl⟩)
  -- Factor `R_{p, q} = Pre(r, a, b) ∘ R_{1/2}` (`p ≥ 1/4`, so `p / 2 ≥ 1/8 ≥ s * (3/4)^w`).
  obtain ⟨p, r, a, b, hp_ge, hp_le, hr_nn, ha_nn, hb_nn, hrab, hnone, htrue, hfalse⟩ :=
    biased_factor_params hq_lo hq_hi (p' := 1 / 2) (by norm_num) (by norm_num)
  have hrr := totalSensP_biased_random_restriction p q f_max
  have hfac := sum_composeRestrict_eq_biasedRestrictPMF hnone htrue hfalse
    (fun ρ => totalSensP q (restrictBool f_max ρ))
  let B : ℝ := (128 * (w : ℝ)) ^ (d - 2) * (4 * (w : ℝ))
  have hB_nn : 0 ≤ B :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg w)) _)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg w))
  have hM_nn : 0 ≤ totalSensP q f_max := totalSensP_nonneg (by linarith) (by linarith) f_max
  have hinner : ∀ ρ₁ : Restriction n,
      ∑ ρ₂ : Restriction n,
          restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤
        B + (1 / 8 : ℝ) * totalSensP q f_max := by
    intro ρ₁
    obtain ⟨hrlen₁, hrwf₁, hrdep₁, hreval₁⟩ := C.restrict_spec ρ₁ hwf
    let C₁ : DeMorganAC0 n := C.restrict ρ₁
    let Good := Finset.univ.filter (fun ρ₂ : Restriction n => C₁.IsTrimmed w ρ₂)
    let Bad := Finset.univ.filter (fun ρ₂ : Restriction n => ¬C₁.IsTrimmed w ρ₂)
    have hpart :
        ∑ ρ₂ : Restriction n,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) =
          (∑ ρ₂ ∈ Good,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))) +
          (∑ ρ₂ ∈ Bad,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ρ₂ => C₁.IsTrimmed w ρ₂) _).symm
    have hgood_sum :
        ∑ ρ₂ ∈ Good,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤
          B := by
      have hpt : ∀ ρ₂ ∈ Good,
          totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤ B := by
        intro ρ₂ hρ₂
        have htr : C₁.IsTrimmed w ρ₂ := (Finset.mem_filter.mp hρ₂).2
        obtain ⟨htlen, htwf, htbw, htdep, hteval⟩ := C₁.toTopAC0_spec hw1 hrwf₁ ρ₂ htr
        have heq : restrictBool f_max (composeRestrict ρ₁ ρ₂) = (C₁.toTopAC0 ρ₂).eval := by
          funext y
          rw [hteval y, hreval₁, restrictBool, ← hfeq, completeAssign_composeRestrict]
        rw [heq]
        have hlen₁ : (C₁.toTopAC0 ρ₂).gates.length ≤ s := by
          rw [htlen]; dsimp only [C₁]; rw [hrlen₁]; exact hlen
        have hdep₁ : (C₁.toTopAC0 ρ₂).topDepth ≤ d - 2 := by
          have : C₁.depth ≤ d := by dsimp only [C₁]; rw [hrdep₁]; exact hdep
          omega
        exact topAC0_totalSensP_le hq_lo hq_hi hw1 hws (d - 2) (C₁.toTopAC0 ρ₂)
          htwf hlen₁ hdep₁ htbw
      calc
        ∑ ρ₂ ∈ Good,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))
            ≤ ∑ ρ₂ ∈ Good, restrictPMF (1 / 2) ρ₂ * B :=
              Finset.sum_le_sum fun ρ₂ hρ₂ =>
                mul_le_mul_of_nonneg_left (hpt ρ₂ hρ₂)
                  (restrictPMF_nonneg (by norm_num) (by norm_num) ρ₂)
        _ = (∑ ρ₂ ∈ Good, restrictPMF (1 / 2) ρ₂) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * B := by
              refine mul_le_mul_of_nonneg_right ?_ hB_nn
              calc
                ∑ ρ₂ ∈ Good, restrictPMF (1 / 2) ρ₂ ≤ ∑ ρ₂ : Restriction n, restrictPMF (1 / 2) ρ₂ :=
                  Finset.sum_le_univ_sum_of_nonneg fun ρ₂ =>
                    restrictPMF_nonneg (by norm_num) (by norm_num) ρ₂
                _ = 1 := restrictPMF_sum_eq_one (1 / 2)
        _ = B := one_mul B
    have hbad_sum :
        ∑ ρ₂ ∈ Bad,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤
          (1 / 8 : ℝ) * totalSensP q f_max := by
      have hpt : ∀ ρ₂ ∈ Bad,
          totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) ≤ totalSensP q f_max := by
        intro ρ₂ _
        obtain ⟨hrlen₂, hrwf₂, hrdep₂, hreval₂⟩ := C₁.restrict_spec ρ₂ hrwf₁
        have heq : restrictBool f_max (composeRestrict ρ₁ ρ₂) = (C₁.restrict ρ₂).eval := by
          funext y
          rw [hreval₂, hreval₁, restrictBool, ← hfeq, completeAssign_composeRestrict]
        have hmem : restrictBool f_max (composeRestrict ρ₁ ρ₂) ∈ S_fn :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₁.restrict ρ₂, hrwf₂,
            by rw [hrdep₂, hrdep₁]; exact hdep,
            by rw [hrlen₂, hrlen₁]; exact hlen, heq.symm⟩
        exact hf_max _ hmem
      have hbp : ∑ ρ₂ ∈ Bad, restrictPMF (1 / 2) ρ₂ ≤ 1 / 8 := by
        have h1 := dmAC0_untrimmed_prob_le (w := w) C₁
        have hlen_le : C₁.gates.length ≤ s := by dsimp only [C₁]; rw [hrlen₁]; exact hlen
        have hlenR : (C₁.gates.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlen_le
        exact h1.trans ((mul_le_mul_of_nonneg_right hlenR (pow_nonneg (by norm_num) w)).trans htrim_prob)
      calc
        ∑ ρ₂ ∈ Bad,
            restrictPMF (1 / 2) ρ₂ * totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))
            ≤ ∑ ρ₂ ∈ Bad, restrictPMF (1 / 2) ρ₂ * totalSensP q f_max :=
              Finset.sum_le_sum fun ρ₂ hρ₂ =>
                mul_le_mul_of_nonneg_left (hpt ρ₂ hρ₂)
                  (restrictPMF_nonneg (by norm_num) (by norm_num) ρ₂)
        _ = (∑ ρ₂ ∈ Bad, restrictPMF (1 / 2) ρ₂) * totalSensP q f_max := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 8 : ℝ) * totalSensP q f_max := mul_le_mul_of_nonneg_right hbp hM_nn
    linarith
  have havg : p * totalSensP q f_max ≤ B + (1 / 8 : ℝ) * totalSensP q f_max := by
    rw [← hrr, ← hfac]
    calc
      ∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
          preRestrictPMF r a b ρ₁ * restrictPMF (1 / 2) ρ₂ *
            totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂))
          = ∑ ρ₁ : Restriction n, preRestrictPMF r a b ρ₁ *
              ∑ ρ₂ : Restriction n, restrictPMF (1 / 2) ρ₂ *
                totalSensP q (restrictBool f_max (composeRestrict ρ₁ ρ₂)) := by
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₂ _ => by ring
      _ ≤ ∑ ρ₁ : Restriction n,
            preRestrictPMF r a b ρ₁ * (B + (1 / 8 : ℝ) * totalSensP q f_max) :=
            Finset.sum_le_sum fun ρ₁ _ =>
              mul_le_mul_of_nonneg_left (hinner ρ₁) (preRestrictPMF_nonneg hr_nn ha_nn hb_nn ρ₁)
      _ = (∑ ρ₁ : Restriction n, preRestrictPMF r a b ρ₁) *
            (B + (1 / 8 : ℝ) * totalSensP q f_max) := (Finset.sum_mul _ _ _).symm
      _ = B + (1 / 8 : ℝ) * totalSensP q f_max := by rw [preRestrictPMF_sum_eq_one hrab, one_mul]
  have hboot : totalSensP q f_max ≤ 8 * B := by
    have hp14 : (1 / 4 : ℝ) ≤ p := by linarith
    have hmul : (1 / 4 : ℝ) * totalSensP q f_max ≤ p * totalSensP q f_max :=
      mul_le_mul_of_nonneg_right hp14 hM_nn
    linarith
  have hfin : 8 * B ≤ (128 * (w : ℝ)) ^ (d - 1) := by
    have hd_eq : d - 1 = (d - 2) + 1 := by omega
    rw [hd_eq, pow_succ]
    dsimp only [B]
    have hpow_nn : (0 : ℝ) ≤ (128 * (w : ℝ)) ^ (d - 2) :=
      pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg w)) _
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hstep : 8 * ((128 * (w : ℝ)) ^ (d - 2) * (4 * (w : ℝ))) =
        (128 * (w : ℝ)) ^ (d - 2) * (32 * (w : ℝ)) := by ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_left (by linarith) hpow_nn
  exact hC0_le.trans (hboot.trans hfin)

/-- Elementary `Nat.log 2 (s + 1) ≤ Real.logb 2 s + 1` for `1 ≤ s`. -/
private theorem natLog_succ_le_logb_add_one {s : ℕ} (hs : 1 ≤ s) :
    (Nat.log 2 (s + 1) : ℝ) ≤ Real.logb 2 (s : ℝ) + 1 := by
  have h2pow : 2 ^ Nat.log 2 (s + 1) ≤ s + 1 := Nat.pow_log_le_self 2 (by omega)
  have hle : (2 : ℝ) ^ Nat.log 2 (s + 1) ≤ 2 * (s : ℝ) := by
    have : (s + 1 : ℕ) ≤ 2 * s := by omega
    exact_mod_cast h2pow.trans this
  have hlog : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (s + 1)) ≤ Real.logb 2 (2 * (s : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hlog
  linarith

/-- **Self-Contained Biased `AC⁰` Total-Sensitivity Bound (GMZ23 Lemma 5.4 Replacement):**
For EVERY depth `d : ℕ` (including `d = 0, 1`), size `s ≥ 1`, and bias `q ∈ [1/4, 3/4]`, every
well-formed `DeMorganAC0 n` with `C.depth ≤ d` and `C.gates.length ≤ s` satisfies
`totalSensP q C.eval ≤ (1920 * (Real.logb 2 s + 1)) ^ (d + 1)`. -/
theorem gmz23_biased_ac0_totalSens_le {n d s : ℕ} {q : ℝ}
    (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4) (hs : 1 ≤ s)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d)
    (hlen : C.gates.length ≤ s) :
    totalSensP q C.eval ≤ (1920 * (Real.logb 2 (s : ℝ) + 1)) ^ (d + 1) := by
  have hnat := dmAC0_totalSensP_bound_natLog hq_lo hq_hi (d := d + 2) (by omega)
    C hwf (by omega) hlen
  have hlog := natLog_succ_le_logb_add_one hs
  have hlog_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
  have hbase :
      128 * ((3 * Nat.log 2 (s + 1) + 12 : ℕ) : ℝ) ≤ 1920 * (Real.logb 2 (s : ℝ) + 1) := by
    push_cast; linarith
  have hsub : d + 2 - 1 = d + 1 := by omega
  rw [hsub] at hnat
  exact hnat.trans (pow_le_pow_left₀ (by positivity) hbase (d + 1))

/-! ## Section 5: Input-Negation Symmetry (§5.1) and Depth-1 Debiasing Layer (Lemma 5.2) -/

/-- Negate every input literal of a `DeMorganAC0 n` circuit (`C_tilde(X) = C(¬X)`). -/
def negateInputsCircuit {n : ℕ} (C : DeMorganAC0 n) : DeMorganAC0 n where
  gates := C.gates.map fun g => match g with
    | .lit l => .lit ⟨l.var, !l.pos⟩
    | .const b => .const b
    | .andGate cs => .andGate cs
    | .orGate cs => .orGate cs
  output := C.output

/-- Specification of `negateInputsCircuit`: exact same size, depth, well-formedness, and
`(negateInputsCircuit C).eval x = C.eval (negInput x)`. -/
theorem negateInputsCircuit_spec {n : ℕ} (C : DeMorganAC0 n) (hwf : C.WellFormed) :
    (negateInputsCircuit C).gates.length = C.gates.length ∧
    (negateInputsCircuit C).WellFormed ∧
    (negateInputsCircuit C).depth = C.depth ∧
    ∀ x : Fin n → Bool, (negateInputsCircuit C).eval x = C.eval (negInput x) := by
  have hlen : (negateInputsCircuit C).gates.length = C.gates.length := by
    simp [negateInputsCircuit]
  have hwf' : (negateInputsCircuit C).WellFormed := by
    refine ⟨by simpa [negateInputsCircuit] using hwf.1, fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < C.gates.length := by simpa [negateInputsCircuit] using hi
    have hvi := hwf.2 ⟨i, hi'⟩
    simp only [negateInputsCircuit, List.getElem_map]
    cases hg : C.gates[i]'hi' with
    | lit l => simp [DMGate.valid]
    | const b => simp [DMGate.valid]
    | andGate cs => simpa [hg, DMGate.valid] using hvi
    | orGate cs => simpa [hg, DMGate.valid] using hvi
  have hdepths : dmDepths (negateInputsCircuit C).gates = dmDepths C.gates := by
    have hgen : ∀ (gs : List (DMGate n)) (acc : List ℕ),
        (gs.map (fun g => match g with
          | .lit l => DMGate.lit ⟨l.var, !l.pos⟩
          | .const b => .const b
          | .andGate cs => .andGate cs
          | .orGate cs => .orGate cs)).foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc =
        gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          have hd : dmGateDepth acc (match g with
            | .lit l => DMGate.lit ⟨l.var, !l.pos⟩
            | .const b => .const b
            | .andGate cs => .andGate cs
            | .orGate cs => .orGate cs) = dmGateDepth acc g := by
            cases g <;> rfl
          rw [hd]
          exact ih _
    exact hgen C.gates []
  have hdep : (negateInputsCircuit C).depth = C.depth := by simp [DeMorganAC0.depth, hdepths]
  have heval : ∀ x : Fin n → Bool, (negateInputsCircuit C).eval x = C.eval (negInput x) := by
    intro x
    have hgen : ∀ (gs : List (DMGate n)) (prev : List Bool),
        dmEvalGates x (gs.map fun g => match g with
          | .lit l => DMGate.lit ⟨l.var, !l.pos⟩
          | .const b => .const b
          | .andGate cs => .andGate cs
          | .orGate cs => .orGate cs) prev =
        dmEvalGates (negInput x) gs prev := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro prev
          simp only [dmEvalGates, List.map_cons, List.foldl_cons] at ih ⊢
          have hg : (match g with
            | .lit l => DMGate.lit ⟨l.var, !l.pos⟩
            | .const b => .const b
            | .andGate cs => .andGate cs
            | .orGate cs => .orGate cs).eval x prev = g.eval (negInput x) prev := by
            cases g with
            | lit l =>
                cases hl : l.pos <;> cases hx : x l.var <;>
                  simp [DMGate.eval, Lit.eval, negInput, hl, hx]
            | const b => rfl
            | andGate cs => rfl
            | orGate cs => rfl
          rw [hg]
          exact ih _
    unfold DeMorganAC0.eval
    rw [negateInputsCircuit, hgen C.gates []]
  exact ⟨hlen, hwf', hdep, heval⟩

/-- Block-AND debiasing map `Φ : {0, 1}^{N * L} → {0, 1}^N`: output bit `i` is the conjunction of
block `i` of length `L`. -/
def debiasMap (N L : ℕ) (x : Fin (N * L) → Bool) : Fin N → Bool :=
  fun i => (List.finRange L).all fun j => x (finProdFinEquiv (i, j))

/-- Exact distribution identity for `debiasMap` (GMZ23 Eq. (9.1)):
`𝔼_p[f ∘ Φ] = 𝔼_{p^L}[f]`. -/
theorem expectP_comp_debiasMap {N L : ℕ} (p : ℝ) (f : (Fin N → Bool) → Bool) :
    expectP p (fun x : Fin (N * L) → Bool => f (debiasMap N L x)) = expectP (p ^ L) f := by
  let e : (Fin (N * L) → Bool) ≃ (Fin N → Fin L → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry (Fin N) (Fin L) Bool)
  have hblock : ∀ (u : Fin L → Bool),
      (List.finRange L).all u = true ↔ ∀ j : Fin L, u j = true := by
    intro u
    rw [List.all_eq_true]
    exact ⟨fun h j => h j (List.mem_finRange j), fun h j _ => h j⟩
  have hfiber : ∀ y : Fin N → Bool,
      ∑ x : Fin (N * L) → Bool, (if debiasMap N L x = y then muPMF p x else 0) =
        muPMF (p ^ L) y := by
    intro y
    have hrew :
        ∑ x : Fin (N * L) → Bool, (if debiasMap N L x = y then muPMF p x else 0) =
          ∑ z : Fin N → Fin L → Bool,
            ∏ i : Fin N,
              if ((List.finRange L).all (z i) = y i) then
                ∏ j : Fin L, (if z i j then p else 1 - p) else 0 := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have he_fun : ∀ i, e x i = fun j => x (finProdFinEquiv (i, j)) := fun i =>
        funext fun j => by simp [e, Equiv.arrowCongr, Equiv.curry]
      have hcond : debiasMap N L x = y ↔ ∀ i : Fin N, (List.finRange L).all (e x i) = y i := by
        constructor
        · intro h i
          have hi := congrFun h i
          rw [he_fun i]
          exact hi
        · intro h
          funext i
          have hi := h i
          rw [he_fun i] at hi
          exact hi
      by_cases hc : debiasMap N L x = y
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have hprod1 :
            ∏ i : Fin N,
                (if (List.finRange L).all (e x i) = y i then
                  ∏ j : Fin L, (if e x i j then p else 1 - p) else 0) =
              ∏ i : Fin N, ∏ j : Fin L, (if x (finProdFinEquiv (i, j)) then p else 1 - p) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [ite_eq_left (hall i)]
          exact Finset.prod_congr rfl fun j _ => by rw [he_fun i]
        rw [hprod1]
        unfold muPMF
        rw [← Fintype.prod_prod_type']
        exact (Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl).symm
      · rw [ite_eq_right hc]
        have hnot : ¬∀ i : Fin N, (List.finRange L).all (e x i) = y i :=
          fun hall => hc (hcond.mpr hall)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [ite_eq_right hi]
    rw [hrew]
    rw [← Fintype.prod_sum (fun (i : Fin N) (u : Fin L → Bool) =>
      if (List.finRange L).all u = y i then ∏ j : Fin L, (if u j then p else 1 - p) else 0)]
    unfold muPMF
    refine Finset.prod_congr rfl fun i _ => ?_
    have htrue_sum :
        ∑ u : Fin L → Bool,
            (if (List.finRange L).all u = true then
              ∏ j : Fin L, (if u j then p else 1 - p) else 0) = p ^ L := by
      rw [Finset.sum_eq_single (fun _ : Fin L => true)]
      · have hall : (List.finRange L).all (fun _ : Fin L => true) = true :=
          (hblock _).mpr fun _ => rfl
        rw [ite_eq_left hall]
        simp
      · intro u _ hne
        rw [ite_eq_right]
        intro hall
        apply hne
        funext j
        exact (hblock u).mp hall j
      · intro h; exact absurd (Finset.mem_univ _) h
    cases hyi : y i
    · have htot_eq : ∑ u : Fin L → Bool, ∏ j : Fin L, (if u j then p else 1 - p) = 1 :=
        sum_muPMF_eq_one (n := L) p
      have htot :
          (∑ u : Fin L → Bool,
              if (List.finRange L).all u = true then
                ∏ j : Fin L, (if u j then p else 1 - p) else 0) +
          (∑ u : Fin L → Bool,
              if (List.finRange L).all u = false then
                ∏ j : Fin L, (if u j then p else 1 - p) else 0) = 1 := by
        calc
          _ = ∑ u : Fin L → Bool, ∏ j : Fin L, (if u j then p else 1 - p) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun u _ => ?_
                cases hu : (List.finRange L).all u <;> simp
          _ = 1 := htot_eq
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simpa using htrue_sum
  unfold expectP
  calc
    ∑ x : Fin (N * L) → Bool, (if f (debiasMap N L x) then muPMF p x else 0)
        = ∑ x : Fin (N * L) → Bool, ∑ y : Fin N → Bool,
            if debiasMap N L x = y then (if f y then muPMF p x else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (debiasMap N L x)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ y : Fin N → Bool, ∑ x : Fin (N * L) → Bool,
          if debiasMap N L x = y then (if f y then muPMF p x else 0) else 0 := Finset.sum_comm
    _ = ∑ y : Fin N → Bool, if f y then muPMF (p ^ L) y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with hfy
          · exact hfiber y
          · simp

/-- Composes a `DeMorganAC0 N` circuit `C` with the depth-1 block-AND debiasing layer
`debiasMap N L`, producing a `DeMorganAC0 (N * L)` circuit of size `2 * N * L + C.gates.length`
and depth at most `C.depth + 1`. -/
def composeDebias {N : ℕ} (C : DeMorganAC0 N) (L : ℕ) : DeMorganAC0 (N * L) :=
  let M := N * L
  let posLits : List (DMGate (N * L)) :=
    (List.finRange M).map fun k => DMGate.lit ⟨k, true⟩
  let negLits : List (DMGate (N * L)) :=
    (List.finRange M).map fun k => DMGate.lit ⟨k, false⟩
  let body : List (DMGate (N * L)) :=
    C.gates.map fun g => match g with
      | .lit l =>
          if l.pos then
            DMGate.andGate ((List.finRange L).map fun j => (finProdFinEquiv (l.var, j)).val)
          else
            DMGate.orGate ((List.finRange L).map fun j => M + (finProdFinEquiv (l.var, j)).val)
      | .const b => DMGate.const b
      | .andGate cs => DMGate.andGate (cs.map (· + 2 * M))
      | .orGate cs => DMGate.orGate (cs.map (· + 2 * M))
  { gates := posLits ++ negLits ++ body
    output := 2 * M + C.output }

/-- Helper: length of `dmEvalGates`. -/
private theorem gmz_dmEvalGates_length {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    (prev : List Bool) : (dmEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [dmEvalGates]
  | cons g gs ih =>
      simp only [dmEvalGates, List.foldl_cons] at ih ⊢
      rw [ih]; simp; omega

/-- Helper: prefix stability of `dmEvalGates`. -/
private theorem gmz_dmEvalGates_getD_prev {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    (prev : List Bool) {i : ℕ} (hi : i < prev.length) :
    (dmEvalGates x gs prev).getD i false = prev.getD i false := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [dmEvalGates, List.foldl_cons] at ih ⊢
      have h1 : i < (prev ++ [g.eval x prev]).length := by simp; omega
      rw [ih (prev ++ [g.eval x prev]) h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: evaluating literal prefix gates in `dmEvalGates`. -/
private theorem gmz_dmEvalGates_lits {n : ℕ} (x : Fin n → Bool) (pos : Bool)
    (ks : List (Fin n)) (prev : List Bool) :
    dmEvalGates x (ks.map fun k => DMGate.lit ⟨k, pos⟩) prev =
      prev ++ ks.map (fun k => if pos then x k else !x k) := by
  induction ks generalizing prev with
  | nil => simp [dmEvalGates]
  | cons k ks ih =>
      simp only [List.map_cons, dmEvalGates, List.foldl_cons] at ih ⊢
      have hg : (DMGate.lit ⟨k, pos⟩).eval x prev = (if pos then x k else !x k) := by
        simp [DMGate.eval, Lit.eval]
      rw [hg, ih]
      simp [List.append_assoc]

/-- Helper: `dmDepths` foldl length. -/
private theorem gmz_dmDepths_foldl_length {n : ℕ} (gs : List (DMGate n)) (ds : List ℕ) :
    (gs.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih]; simp; omega

/-- Helper: `dmDepths` on pure literal gates appends zeros. -/
private theorem gmz_dmDepths_lits {n : ℕ} (gs : List (DMGate n)) (ds : List ℕ)
    (hlit : ∀ g ∈ gs, dmGateDepth [] g = 0 ∧ ∀ acc, dmGateDepth acc g = 0) :
    gs.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds = ds ++ List.replicate gs.length 0 := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [(hlit g List.mem_cons_self).2 ds]
      rw [ih (ds ++ [0]) (fun g' hg' => hlit g' (List.mem_cons_of_mem g hg'))]
      simp [List.replicate_succ, List.append_assoc]

/-- Specification of `composeDebias`: exact size `2 * N * L + C.gates.length`, well-formedness,
depth at most `C.depth + 1`, and semantics `(composeDebias C L).eval x = C.eval (debiasMap N L x)`.
-/
theorem composeDebias_spec {N : ℕ} (C : DeMorganAC0 N) (L : ℕ) (hwf : C.WellFormed) :
    (composeDebias C L).gates.length = 2 * N * L + C.gates.length ∧
    (composeDebias C L).WellFormed ∧
    (composeDebias C L).depth ≤ C.depth + 1 ∧
    ∀ x : Fin (N * L) → Bool, (composeDebias C L).eval x = C.eval (debiasMap N L x) := by
  let M := N * L
  let posLits : List (DMGate (N * L)) := (List.finRange M).map fun k => DMGate.lit ⟨k, true⟩
  let negLits : List (DMGate (N * L)) := (List.finRange M).map fun k => DMGate.lit ⟨k, false⟩
  let shiftGate : DMGate N → DMGate (N * L) := fun g => match g with
    | .lit l =>
        if l.pos then
          DMGate.andGate ((List.finRange L).map fun j => (finProdFinEquiv (l.var, j)).val)
        else
          DMGate.orGate ((List.finRange L).map fun j => M + (finProdFinEquiv (l.var, j)).val)
    | .const b => DMGate.const b
    | .andGate cs => DMGate.andGate (cs.map (· + 2 * M))
    | .orGate cs => DMGate.orGate (cs.map (· + 2 * M))
  have hpos_len : posLits.length = M := by simp [posLits]
  have hneg_len : negLits.length = M := by simp [negLits]
  have hpref_len : (posLits ++ negLits).length = 2 * M := by
    rw [List.length_append, hpos_len, hneg_len]; omega
  have hlen : (composeDebias C L).gates.length = 2 * N * L + C.gates.length := by
    change (posLits ++ negLits ++ C.gates.map shiftGate).length = 2 * N * L + C.gates.length
    rw [List.length_append, hpref_len, List.length_map]
    dsimp only [M]; ring
  have hwf' : (composeDebias C L).WellFormed := by
    refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
    · rw [hlen]
      change 2 * (N * L) + C.output < 2 * N * L + C.gates.length
      have hmul : 2 * (N * L) = 2 * N * L := (Nat.mul_assoc 2 N L).symm
      have := hwf.1
      omega
    · have hi' : i < (posLits ++ negLits ++ C.gates.map shiftGate).length := hi
      change ((posLits ++ negLits ++ C.gates.map shiftGate)[i]'hi').valid i = true
      by_cases h1 : i < (posLits ++ negLits).length
      · rw [List.getElem_append_left h1]
        by_cases h0 : i < posLits.length
        · rw [List.getElem_append_left h0]
          simp [posLits, DMGate.valid]
        · rw [List.getElem_append_right (Nat.le_of_not_lt h0)]
          simp [negLits, DMGate.valid]
      · have hge : 2 * M ≤ i := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        have hidx : i - (posLits ++ negLits).length < C.gates.length := by
          have := hi'; rw [List.length_append, List.length_map] at this; omega
        have hsub_eq : i - (posLits ++ negLits).length = i - 2 * M := by rw [hpref_len]
        rw [List.getElem_map]
        have hvi := hwf.2 ⟨i - (posLits ++ negLits).length, hidx⟩
        cases hg : C.gates[i - (posLits ++ negLits).length]'hidx with
        | lit l =>
            cases hl : l.pos <;> simp only [shiftGate, hl, ↓reduceIte, Bool.false_eq_true,
              DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
            · intro j _; have := (finProdFinEquiv (l.var, j)).isLt; dsimp only [M] at hge ⊢; omega
            · intro j _; have := (finProdFinEquiv (l.var, j)).isLt; dsimp only [M] at hge ⊢; omega
        | const b => simp [shiftGate, DMGate.valid]
        | andGate cs =>
            simp only [hg, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hvi
            simp only [shiftGate, DMGate.valid, List.all_map, List.all_eq_true,
              Function.comp_apply, decide_eq_true_eq]
            intro c hc
            have := hvi c hc
            omega
        | orGate cs =>
            simp only [hg, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hvi
            simp only [shiftGate, DMGate.valid, List.all_map, List.all_eq_true,
              Function.comp_apply, decide_eq_true_eq]
            intro c hc
            have := hvi c hc
            omega
  -- Depth bound: `dmDepths` on prefix is `2 * M` zeros, then each body gate has depth `≤ d + 1`.
  have hdep : (composeDebias C L).depth ≤ C.depth + 1 := by
    have hpref_depths : dmDepths (posLits ++ negLits) = List.replicate (2 * M) 0 := by
      unfold dmDepths
      have h0 : ∀ g ∈ posLits ++ negLits,
          dmGateDepth [] g = 0 ∧ ∀ acc, dmGateDepth acc g = 0 := by
        intro g hg
        rcases List.mem_append.mp hg with h | h
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, fun _ => rfl⟩
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, fun _ => rfl⟩
      simpa [hpref_len] using gmz_dmDepths_lits (posLits ++ negLits) [] h0
    have hstep : ∀ (gs : List (DMGate N)) (ds₁ ds₂ : List ℕ),
        ds₁.length = 2 * M + ds₂.length →
        (∀ i (h₁ : i < 2 * M), ds₁.getD i 0 = 0) →
        (∀ i (h₂ : i < ds₂.length), ds₁.getD (2 * M + i) 0 ≤ ds₂.getD i 0 + 1) →
        let res₁ := (gs.map shiftGate).foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds₁
        let res₂ := gs.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds₂
        res₁.length = 2 * M + res₂.length ∧
        (∀ i, i < 2 * M → res₁.getD i 0 = 0) ∧
        (∀ i, i < res₂.length → res₁.getD (2 * M + i) 0 ≤ res₂.getD i 0 + 1) := by
      intro gs
      induction gs with
      | nil => intro ds₁ ds₂ h1 h2 h3; exact ⟨h1, h2, h3⟩
      | cons g gs ih =>
          intro ds₁ ds₂ hlen_ds hzero hle_ds
          simp only [List.map_cons, List.foldl_cons]
          have hcur : dmGateDepth ds₁ (shiftGate g) ≤ dmGateDepth ds₂ g + 1 := by
            cases g with
            | lit l =>
                cases hl : l.pos
                · simp only [shiftGate, hl, Bool.false_eq_true, ↓reduceIte, dmGateDepth]
                  have hfold0 :
                      ∀ (xs : List ℕ) (a : ℕ), a = 0 → (∀ k ∈ xs, k < 2 * M) →
                        xs.foldl (fun acc k => max acc (ds₁.getD k 0)) a = 0 := by
                    intro xs
                    induction xs with
                    | nil => intro a ha _; exact ha
                    | cons x xs ihx =>
                        intro a ha hlt
                        simp only [List.foldl_cons]
                        apply ihx _ _ (fun k hk => hlt k (List.mem_cons_of_mem x hk))
                        rw [ha, hzero x (hlt x List.mem_cons_self)]; rfl
                  rw [hfold0 _ 0 rfl (fun k hk => by
                    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
                    have := (finProdFinEquiv (l.var, j)).isLt; dsimp only [M]; omega)]
                · simp only [shiftGate, hl, ↓reduceIte, dmGateDepth]
                  have hfold0 :
                      ∀ (xs : List ℕ) (a : ℕ), a = 0 → (∀ k ∈ xs, k < 2 * M) →
                        xs.foldl (fun acc k => max acc (ds₁.getD k 0)) a = 0 := by
                    intro xs
                    induction xs with
                    | nil => intro a ha _; exact ha
                    | cons x xs ihx =>
                        intro a ha hlt
                        simp only [List.foldl_cons]
                        apply ihx _ _ (fun k hk => hlt k (List.mem_cons_of_mem x hk))
                        rw [ha, hzero x (hlt x List.mem_cons_self)]; rfl
                  rw [hfold0 _ 0 rfl (fun k hk => by
                    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
                    have := (finProdFinEquiv (l.var, j)).isLt; dsimp only [M]; omega)]
            | const b => simp [shiftGate, dmGateDepth]
            | andGate cs =>
                simp only [shiftGate, dmGateDepth, List.foldl_map]
                have hfold : ∀ (xs : List ℕ) (a₁ a₂ : ℕ), a₁ ≤ a₂ + 1 →
                    xs.foldl (fun acc k => max acc (ds₁.getD (k + 2 * M) 0)) a₁ ≤
                      xs.foldl (fun acc k => max acc (ds₂.getD k 0)) a₂ + 1 := by
                  intro xs
                  induction xs with
                  | nil => intro a₁ a₂ ha; exact ha
                  | cons x xs ihx =>
                      intro a₁ a₂ ha
                      simp only [List.foldl_cons]
                      apply ihx
                      have hx : ds₁.getD (x + 2 * M) 0 ≤ ds₂.getD x 0 + 1 := by
                        by_cases hlt : x < ds₂.length
                        · rw [Nat.add_comm]; exact hle_ds x hlt
                        · have h1 : ds₁.length ≤ x + 2 * M := by omega
                          simp only [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_none h1, Option.getD_none]
                          omega
                      omega
                have := hfold cs 0 0 (by omega)
                omega
            | orGate cs =>
                simp only [shiftGate, dmGateDepth, List.foldl_map]
                have hfold : ∀ (xs : List ℕ) (a₁ a₂ : ℕ), a₁ ≤ a₂ + 1 →
                    xs.foldl (fun acc k => max acc (ds₁.getD (k + 2 * M) 0)) a₁ ≤
                      xs.foldl (fun acc k => max acc (ds₂.getD k 0)) a₂ + 1 := by
                  intro xs
                  induction xs with
                  | nil => intro a₁ a₂ ha; exact ha
                  | cons x xs ihx =>
                      intro a₁ a₂ ha
                      simp only [List.foldl_cons]
                      apply ihx
                      have hx : ds₁.getD (x + 2 * M) 0 ≤ ds₂.getD x 0 + 1 := by
                        by_cases hlt : x < ds₂.length
                        · rw [Nat.add_comm]; exact hle_ds x hlt
                        · have h1 : ds₁.length ≤ x + 2 * M := by omega
                          simp only [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_none h1, Option.getD_none]
                          omega
                      omega
                have := hfold cs 0 0 (by omega)
                omega
          apply ih (ds₁ ++ [dmGateDepth ds₁ (shiftGate g)]) (ds₂ ++ [dmGateDepth ds₂ g])
          · simp; omega
          · intro i hi
            have hlt1 : i < ds₁.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
            exact hzero i hi
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < ds₂.length
            · have hlt1 : 2 * M + i < ds₁.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
                List.getElem?_append_left hlt]
              exact hle_ds i hlt
            · have heq : i = ds₂.length := by omega
              subst heq
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), hlen_ds, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
              exact hcur
    have hmain := hstep C.gates (List.replicate (2 * M) 0) []
      (by simp)
      (fun i hi => by simp [List.getD_eq_getElem?_getD, hi])
      (fun i hi => by simp at hi)
    have hfull : dmDepths (composeDebias C L).gates =
        (C.gates.map shiftGate).foldl (fun acc g => acc ++ [dmGateDepth acc g])
          (List.replicate (2 * M) 0) := by
      change dmDepths ((posLits ++ negLits) ++ C.gates.map shiftGate) = _
      unfold dmDepths
      rw [List.foldl_append]
      exact congrArg (fun d => (C.gates.map shiftGate).foldl _ d) hpref_depths
    unfold DeMorganAC0.depth
    rw [hfull]
    have hfold_le : ∀ (l : List ℕ) (a B : ℕ), a ≤ B → (∀ i (hi : i < l.length), l[i]'hi ≤ B) →
        l.foldl max a ≤ B := by
      intro l
      induction l with
      | nil => intro a B ha _; exact ha
      | cons x xs ih =>
          intro a B ha hall
          simp only [List.foldl_cons]
          exact ih _ B (Nat.max_le.mpr ⟨ha, hall 0 (by simp)⟩)
            fun i hi => hall (i + 1) (by simp; omega)
    apply hfold_le _ 0 (C.depth + 1) (Nat.zero_le _)
    intro i hi
    have hget_eq : ((C.gates.map shiftGate).foldl (fun acc g => acc ++ [dmGateDepth acc g])
        (List.replicate (2 * M) 0))[i]'hi =
        ((C.gates.map shiftGate).foldl (fun acc g => acc ++ [dmGateDepth acc g])
        (List.replicate (2 * M) 0)).getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget_eq]
    by_cases hlt : i < 2 * M
    · rw [hmain.2.1 i hlt]; exact Nat.zero_le _
    · have hj : i - 2 * M < (dmDepths C.gates).length := by
        have := hmain.1; unfold dmDepths; omega
      have hi_eq : i = 2 * M + (i - 2 * M) := by omega
      have h1 := hmain.2.2 (i - 2 * M) hj
      rw [← hi_eq] at h1
      have h2 : (dmDepths C.gates).getD (i - 2 * M) 0 ≤ C.depth := by
        have hmem : (dmDepths C.gates)[i - 2 * M]'hj ∈ dmDepths C.gates := List.getElem_mem hj
        have hget : (dmDepths C.gates).getD (i - 2 * M) 0 = (dmDepths C.gates)[i - 2 * M]'hj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [hget]
        have hmem_le : ∀ (l : List ℕ) (a y : ℕ), y ∈ l → y ≤ l.foldl max a := by
          intro l
          induction l with
          | nil => intro _ _ hy; cases hy
          | cons z zs ihz =>
              intro a y hy
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp hy with rfl | hy'
              · have hacc : ∀ (ls : List ℕ) (b : ℕ), b ≤ ls.foldl max b := by
                  intro ls; induction ls with
                  | nil => intro _; exact le_rfl
                  | cons u us ihu =>
                      intro b; simp only [List.foldl_cons]
                      exact (Nat.le_max_left b u).trans (ihu _)
                exact (Nat.le_max_right a y).trans (hacc zs _)
              · exact ihz _ _ hy'
        exact hmem_le (dmDepths C.gates) 0 _ hmem
      unfold dmDepths at h2
      omega
  -- Evaluation equivalence.
  have heval : ∀ x : Fin (N * L) → Bool, (composeDebias C L).eval x = C.eval (debiasMap N L x) := by
    intro x
    let prefVals : List Bool :=
      (List.finRange M).map (fun k => x k) ++ (List.finRange M).map (fun k => !x k)
    have hpref_eval : dmEvalGates x (posLits ++ negLits) [] = prefVals := by
      unfold dmEvalGates
      rw [List.foldl_append]
      change dmEvalGates x negLits (dmEvalGates x posLits []) = prefVals
      rw [gmz_dmEvalGates_lits x true (List.finRange M) [],
        gmz_dmEvalGates_lits x false (List.finRange M)]
      simp [prefVals]
    have hpref_vals_len : prefVals.length = 2 * M := by simp [prefVals]; omega
    have hpref_pos : ∀ k : Fin (N * L), prefVals.getD k.val false = x k := by
      intro k
      have hk : k.val < ((List.finRange M).map fun j => x j).length := by simp [M]
      simp only [prefVals, List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
        List.getElem?_eq_getElem hk, List.getElem_map, List.getElem_finRange, Option.getD_some]
      congr 1
    have hpref_neg : ∀ k : Fin (N * L), prefVals.getD (M + k.val) false = !x k := by
      intro k
      have hlen1 : ((List.finRange M).map fun j => x j).length = M := by simp
      have hk : k.val < ((List.finRange M).map fun j => !x j).length := by simp [M]
      simp only [prefVals, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hk, List.getElem_map, List.getElem_finRange, Option.getD_some]
      congr 1
    have hstep : ∀ (gs : List (DMGate N)) (v₁ v₂ : List Bool),
        v₁.length = 2 * M + v₂.length →
        (∀ k : Fin (N * L), v₁.getD k.val false = x k) →
        (∀ k : Fin (N * L), v₁.getD (M + k.val) false = !x k) →
        (∀ i, i < v₂.length → v₁.getD (2 * M + i) false = v₂.getD i false) →
        let r₁ := dmEvalGates x (gs.map shiftGate) v₁
        let r₂ := dmEvalGates (debiasMap N L x) gs v₂
        r₁.length = 2 * M + r₂.length ∧
        (∀ i, i < r₂.length → r₁.getD (2 * M + i) false = r₂.getD i false) := by
      intro gs
      induction gs with
      | nil => intro v₁ v₂ h1 _ _ h4; exact ⟨h1, h4⟩
      | cons g gs ih =>
          intro v₁ v₂ hlen_v hvp hvn hv_eq
          simp only [dmEvalGates, List.map_cons, List.foldl_cons] at ih ⊢
          have hg_eq : (shiftGate g).eval x v₁ = g.eval (debiasMap N L x) v₂ := by
            cases g with
            | lit l =>
                cases hl : l.pos
                · simp only [shiftGate, hl, Bool.false_eq_true, ↓reduceIte, DMGate.eval,
                    Lit.eval, debiasMap, List.any_map]
                  have hnot :
                      ((List.finRange L).any (fun j => v₁.getD (M + (finProdFinEquiv (l.var, j)).val) false)) =
                        !((List.finRange L).all (fun j => x (finProdFinEquiv (l.var, j)))) := by
                    have h1 : (List.finRange L).any
                        (fun j => v₁.getD (M + (finProdFinEquiv (l.var, j)).val) false) =
                        (List.finRange L).any (fun j => !x (finProdFinEquiv (l.var, j))) := by
                      clear hl; induction (List.finRange L) with
                      | nil => rfl
                      | cons j js ihj =>
                          simp only [List.any_cons, hvn (finProdFinEquiv (l.var, j)), ihj]
                    rw [h1]
                    clear h1 hl
                    induction (List.finRange L) with
                    | nil => rfl
                    | cons j js ihj =>
                        simp only [List.any_cons, List.all_cons, Bool.not_and, ihj]
                  exact hnot
                · simp only [shiftGate, hl, ↓reduceIte, DMGate.eval, Lit.eval, debiasMap,
                    List.all_map]
                  clear hl
                  induction (List.finRange L) with
                  | nil => rfl
                  | cons j js ihj =>
                      simp only [List.all_cons, Function.comp_apply,
                        hvp (finProdFinEquiv (l.var, j)), ihj]
            | const b => rfl
            | andGate cs =>
                simp only [shiftGate, DMGate.eval, List.all_map]
                induction cs with
                | nil => rfl
                | cons c cs ihc =>
                    simp only [List.all_cons, Function.comp_apply, ihc]
                    congr 1
                    by_cases hc : c < v₂.length
                    · rw [Nat.add_comm]; exact hv_eq c hc
                    · have h1 : v₁.length ≤ c + 2 * M := by omega
                      have h2 : v₂.length ≤ c := by omega
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
                        List.getElem?_eq_none h2]
            | orGate cs =>
                simp only [shiftGate, DMGate.eval, List.any_map]
                induction cs with
                | nil => rfl
                | cons c cs ihc =>
                    simp only [List.any_cons, Function.comp_apply, ihc]
                    congr 1
                    by_cases hc : c < v₂.length
                    · rw [Nat.add_comm]; exact hv_eq c hc
                    · have h1 : v₁.length ≤ c + 2 * M := by omega
                      have h2 : v₂.length ≤ c := by omega
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
                        List.getElem?_eq_none h2]
          apply ih (v₁ ++ [(shiftGate g).eval x v₁]) (v₂ ++ [g.eval (debiasMap N L x) v₂])
          · simp; omega
          · intro k
            have hk : k.val < v₁.length := by have := k.isLt; dsimp only [M] at hlen_v; omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
            exact hvp k
          · intro k
            have hk : M + k.val < v₁.length := by have := k.isLt; dsimp only [M] at hlen_v; omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
            exact hvn k
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < v₂.length
            · have hlt1 : 2 * M + i < v₁.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
                List.getElem?_append_left hlt]
              exact hv_eq i hlt
            · have heq : i = v₂.length := by omega
              subst heq
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), hlen_v, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
              exact hg_eq
    have hmain := hstep C.gates prefVals [] (by simpa using hpref_vals_len)
      hpref_pos hpref_neg (fun i hi => by simp at hi)
    have hfull : dmEvalGates x (composeDebias C L).gates [] =
        dmEvalGates x (C.gates.map shiftGate) prefVals := by
      change dmEvalGates x ((posLits ++ negLits) ++ C.gates.map shiftGate) [] = _
      unfold dmEvalGates
      rw [List.foldl_append]
      exact congrArg (fun prev => (C.gates.map shiftGate).foldl _ prev) hpref_eval
    unfold DeMorganAC0.eval
    rw [hfull]
    have hout : C.output < (dmEvalGates (debiasMap N L x) C.gates []).length := by
      rw [gmz_dmEvalGates_length, List.length_nil, zero_add]; exact hwf.1
    exact hmain.2 C.output hout
  exact ⟨hlen, hwf', hdep, heval⟩

/-- **Debiasing Interval Counterexample (`[GMZ23-E1]`):**
At `p₀ = 49 / 100`, `L = ⌈log₂(1 / p₀)⌉ = 2` and `p₁ = p₀^{1/2} = 7 / 10`, which strictly
exceeds `2 / 3` (refuting Eq. (5.13)'s printed `[1/3, 2/3]`) while lying cleanly inside
`[1/2, 3/4] ⊆ [1/3, 3/4]`. -/
theorem gmz23_debias_counterexample_49_100 :
    Nat.ceil (Real.logb 2 (1 / (49 / 100 : ℝ))) = 2 ∧
    ((49 / 100 : ℝ) ^ ((2 : ℝ)⁻¹)) = 7 / 10 ∧
    (2 / 3 : ℝ) < 7 / 10 ∧ (7 / 10 : ℝ) < 3 / 4 := by
  have hceil : Nat.ceil (Real.logb 2 (1 / (49 / 100 : ℝ))) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · have h1 : (1 : ℝ) < Real.logb 2 (100 / 49 : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
        norm_num
      norm_num at h1 ⊢
      linarith
    · have h2 : Real.logb 2 (100 / 49 : ℝ) ≤ 2 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      norm_num at h2 ⊢
      linarith
  have hrpow : (49 / 100 : ℝ) ^ ((2 : ℝ)⁻¹) = 7 / 10 := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hceil, hrpow, by norm_num, by norm_num⟩

/-- **GMZ23 Lemma 5.2 (Corrected Debiasing Parameters — `[GMZ23-E1]` + `[GMZ23-P1-1]`):**
For any `0 < p₀ ≤ 1 / 2` and `0 < γ ≤ 1 / 3`, setting `L := ⌈log₂(1 / p₀)⌉ ≥ 1`,
`p₁ := p₀^{1 / L}`, and `p_lo := (p₀ * (1 - γ))^{1 / L}` gives:
1. `p₁ ^ L = p₀` and `p_lo ^ L = p₀ * (1 - γ)`;
2. `1 / 3 ≤ p_lo < p₁ < 3 / 4` (widened interval `[1/3, 3/4]` covering `[1/2, 1/√2)`);
3. Exact `[GMZ23-P1-1]` scaling `γ / (2 * L) ≤ p₁ - p_lo ≤ (3 / 2) * (γ / L)` (`Θ(γ / L)`,
   NOT misprinted `Θ(γ * L)`). -/
theorem gmz23_lemma5_2_debias_params {p₀ γ : ℝ} (hp₀_pos : 0 < p₀) (hp₀_le : p₀ ≤ 1 / 2)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 3) :
    let L : ℕ := Nat.ceil (Real.logb 2 (1 / p₀))
    let p₁ : ℝ := p₀ ^ ((L : ℝ)⁻¹)
    let p_lo : ℝ := (p₀ * (1 - γ)) ^ ((L : ℝ)⁻¹)
    1 ≤ L ∧ (L : ℝ) < Real.logb 2 (1 / p₀) + 1 ∧
    p₁ ^ L = p₀ ∧ p_lo ^ L = p₀ * (1 - γ) ∧
    1 / 2 ≤ p₁ ∧ p₁ < 3 / 4 ∧ 1 / 3 ≤ p_lo ∧ p_lo < p₁ ∧
    γ / (2 * (L : ℝ)) ≤ p₁ - p_lo ∧ p₁ - p_lo ≤ (3 / 2 : ℝ) * (γ / (L : ℝ)) := by
  intro L p₁ p_lo
  have hlog_ge_one : 1 ≤ Real.logb 2 (1 / p₀) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_one, le_div_iff₀ hp₀_pos]
    linarith
  have hL_ge : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := hlog_ge_one.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge
  have hL_lt : (L : ℝ) < Real.logb 2 (1 / p₀) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hpow1 : p₁ ^ L = p₀ := by
    dsimp only [p₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀_pos.le, inv_mul_cancel₀ hL_pos.ne', Real.rpow_one]
  have hpow_lo : p_lo ^ L = p₀ * (1 - γ) := by
    dsimp only [p_lo]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith), inv_mul_cancel₀ hL_pos.ne',
      Real.rpow_one]
  have hp₁_ge : 1 / 2 ≤ p₁ := by
    have h2L : 1 / p₀ ≤ (2 : ℝ) ^ L := by
      have h1 : Real.logb 2 (1 / p₀) ≤ (L : ℝ) := Nat.le_ceil _
      have h2 := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h1
      simpa [Real.rpow_natCast] using h2
    have hinv : (1 / 2 : ℝ) ^ L ≤ p₀ := by
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hp₀_pos] at h2L
      linarith
    have h1 : ((1 / 2 : ℝ) ^ L) ^ ((L : ℝ)⁻¹) ≤ p₀ ^ ((L : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hinv (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ hL_pos.ne', Real.rpow_one] at h1
  have hp₁_lt : p₁ < 3 / 4 := by
    by_cases hL1 : L = 1
    · have : p₁ = p₀ := by dsimp only [p₁]; rw [hL1]; simp
      linarith
    · have hL2 : 2 ≤ L := by omega
      have hLm1 : ((L - 1 : ℕ) : ℝ) < Real.logb 2 (1 / p₀) := by
        have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub hL_ge, Nat.cast_one]
        rw [hsub]; linarith
      have h2Lm1 : (2 : ℝ) ^ (L - 1) < 1 / p₀ := by
        have h2 := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp hLm1
        simpa [Real.rpow_natCast] using h2
      have hp₀_lt : p₀ < (1 / 2 : ℝ) ^ (L - 1) := by
        rw [one_div_pow, lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ hp₀_pos] at h2Lm1
        linarith
      have hpow_lt : p₁ ^ L < (3 / 4 : ℝ) ^ L := by
        rw [hpow1]
        have hcmp : (1 / 2 : ℝ) ^ (L - 1) ≤ (3 / 4 : ℝ) ^ L := by
          have h2L : (L : ℕ) = (L - 2) + 2 := by omega
          have h1L : L - 1 = (L - 2) + 1 := by omega
          conv_lhs => rw [h1L]
          conv_rhs => rw [h2L]
          rw [pow_add, pow_add]
          have hbase : (1 / 2 : ℝ) ^ (L - 2) ≤ (3 / 4 : ℝ) ^ (L - 2) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have htail : (1 / 2 : ℝ) ^ 1 ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
          exact mul_le_mul hbase htail (by positivity) (by positivity)
        exact lt_of_lt_of_le hp₀_lt hcmp
      by_contra hge
      push Not at hge
      have : (3 / 4 : ℝ) ^ L ≤ p₁ ^ L := pow_le_pow_left₀ (by norm_num) hge L
      linarith
  let u : ℝ := (1 - γ) ^ ((L : ℝ)⁻¹)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hu_lt_one : u < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  have hp_lo_eq : p_lo = p₁ * u := by
    dsimp only [p_lo, p₁, u]
    exact Real.mul_rpow hp₀_pos.le (by linarith)
  have hu_ge : 1 - γ ≤ u := by
    have h1 : (1 - γ) ^ (1 : ℝ) ≤ (1 - γ) ^ ((L : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hL_ge))
    simpa [u] using h1
  have hp_lo_ge : 1 / 3 ≤ p_lo := by
    rw [hp_lo_eq]
    nlinarith
  have hp_lo_lt : p_lo < p₁ := by
    rw [hp_lo_eq]
    have hp₁_pos : 0 < p₁ := by linarith
    nlinarith
  -- Lower bound `1 - u ≥ γ / L` via Bernoulli `u^L = (1 - (1 - u))^L ≥ 1 - L * (1 - u)`.
  have h1mu_ge : γ / (L : ℝ) ≤ 1 - u := by
    have hbern : 1 - (L : ℝ) * (1 - u) ≤ u ^ L := by
      have h := one_add_mul_le_pow (a := -(1 - u)) (by linarith) L
      have heq : 1 + -(1 - u) = u := by ring
      rw [heq] at h
      linarith
    have huL : u ^ L = 1 - γ := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hL_pos.ne',
        Real.rpow_one]
    rw [div_le_iff₀ hL_pos]
    linarith
  -- Upper bound `1 - u ≤ 2 * γ / L` via `u = exp((1/L) * log(1 - γ)) ≥ 1 + (1/L) * log(1 - γ)`.
  have h1mu_le : 1 - u ≤ 2 * γ / (L : ℝ) := by
    have hu_exp : u = Real.exp ((L : ℝ)⁻¹ * Real.log (1 - γ)) := by
      dsimp only [u]
      rw [Real.rpow_def_of_pos (by linarith)]
      ring_nf
    have hexp_ge : 1 + (L : ℝ)⁻¹ * Real.log (1 - γ) ≤ u := by
      rw [hu_exp]; linarith [Real.add_one_le_exp ((L : ℝ)⁻¹ * Real.log (1 - γ))]
    have hlog_neg : -Real.log (1 - γ) ≤ 2 * γ := by
      rw [← Real.log_inv]
      have h1 : Real.log (1 - γ)⁻¹ ≤ (1 - γ)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by
        have : 0 < 1 - γ := by linarith
        positivity)
      have h2 : (1 - γ)⁻¹ - 1 ≤ 2 * γ := by
        have hpos : 0 < 1 - γ := by linarith
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      exact h1.trans h2
    have h3 : 1 - u ≤ (L : ℝ)⁻¹ * (-Real.log (1 - γ)) := by linarith
    have h4 : (L : ℝ)⁻¹ * (-Real.log (1 - γ)) ≤ (L : ℝ)⁻¹ * (2 * γ) :=
      mul_le_mul_of_nonneg_left hlog_neg (by positivity)
    calc
      1 - u ≤ (L : ℝ)⁻¹ * (2 * γ) := h3.trans h4
      _ = 2 * γ / (L : ℝ) := by ring
  have hr_eq : p₁ - p_lo = p₁ * (1 - u) := by rw [hp_lo_eq]; ring
  have hr_lo : γ / (2 * (L : ℝ)) ≤ p₁ - p_lo := by
    rw [hr_eq]
    calc
      γ / (2 * (L : ℝ)) = (1 / 2 : ℝ) * (γ / (L : ℝ)) := by ring
      _ ≤ p₁ * (1 - u) := mul_le_mul hp₁_ge h1mu_ge (by positivity) (by linarith)
  have hr_hi : p₁ - p_lo ≤ (3 / 2 : ℝ) * (γ / (L : ℝ)) := by
    rw [hr_eq]
    calc
      p₁ * (1 - u) ≤ (3 / 4 : ℝ) * (2 * γ / (L : ℝ)) :=
        mul_le_mul hp₁_lt.le h1mu_le (by linarith) (by norm_num)
      _ = (3 / 2 : ℝ) * (γ / (L : ℝ)) := by ring
  exact ⟨hL_ge, hL_lt, hpow1, hpow_lo, hp₁_ge, hp₁_lt, hp_lo_ge, hp_lo_lt, hr_lo, hr_hi⟩

/-! ## Section 6: GMZ23 Lemma 5.1 and Theorem 2.2 (Sharp Thresholds Imply `AC⁰` Lower Bounds) -/

/-- **GMZ23 Lemma 5.1 (Non-Asymptotic Master Form for `p_c ≤ 1 / 2`):**
If a well-formed `DeMorganAC0 N` circuit `C` of depth `≤ d` and size `≤ s` (`1 ≤ s`) satisfies
`|𝔼_{(1 + ε) p_c}[C] - 𝔼_{(1 - ε) p_c}[C]| ≥ δ` with `0 < p_c ≤ 1 / 2` and `0 < ε ≤ 1 / 6`,
then setting `L := Nat.ceil (Real.logb 2 (1 / p_c))`,
`δ / (3 * ε) ≤ (1920 * (Real.logb 2 (s + 2 * N * L) + 1)) ^ (d + 2)`. -/
theorem gmz23_lemma5_1_nonasymp {N d s : ℕ} (hs : 1 ≤ s)
    (C : DeMorganAC0 N) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    {p_c ε δ : ℝ} (hpc_pos : 0 < p_c) (hpc_le : p_c ≤ 1 / 2)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 6)
    (hjump : δ ≤ |expectP ((1 + ε) * p_c) C.eval - expectP ((1 - ε) * p_c) C.eval|) :
    let L := Nat.ceil (Real.logb 2 (1 / p_c))
    δ / (3 * ε) ≤ (1920 * (Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) + 1)) ^ (d + 2) := by
  intro L
  have hlog_ge : 1 ≤ Real.logb 2 (1 / p_c) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_one, le_div_iff₀ hpc_pos]; linarith
  have hL_ge : 1 ≤ L := by exact_mod_cast hlog_ge.trans (Nat.le_ceil _)
  have hS_ge : 1 ≤ s + 2 * N * L := by omega
  let p₀ : ℝ := (1 + ε) * p_c
  by_cases hp₀_le : p₀ ≤ 1 / 2
  · -- Debiasing case: `p₀ = (1 + ε) * p_c ≤ 1 / 2`.
    let γ : ℝ := 2 * ε / (1 + ε)
    have hp₀_pos : 0 < p₀ := by dsimp only [p₀]; nlinarith
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    have hγ_le : γ ≤ 1 / 3 := by
      dsimp only [γ]
      rw [div_le_iff₀ (by linarith)]
      linarith
    let L₀ := Nat.ceil (Real.logb 2 (1 / p₀))
    have hL₀_le_L : L₀ ≤ L := by
      apply Nat.ceil_mono
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [one_div_le_one_div hp₀_pos hpc_pos]
      dsimp only [p₀]; nlinarith
    obtain ⟨hL₀_ge, _, hpow1, hpow_lo, _, hp₁_lt, hp_lo_ge, hp_lo_lt, _, hr_hi⟩ :=
      gmz23_lemma5_2_debias_params hp₀_pos hp₀_le hγ_pos hγ_le
    let p₁ : ℝ := p₀ ^ ((L₀ : ℝ)⁻¹)
    let p_lo : ℝ := (p₀ * (1 - γ)) ^ ((L₀ : ℝ)⁻¹)
    have hprod_lo : p₀ * (1 - γ) = (1 - ε) * p_c := by
      dsimp only [p₀, γ]
      field_simp [show (1 : ℝ) + ε ≠ 0 by linarith]
      ring
    -- Compose `C` with the depth-1 debiasing layer of block length `L₀`.
    let C' := composeDebias C L₀
    obtain ⟨hlen', hwf', hdep', heval'⟩ := composeDebias_spec C L₀ hwf
    have hS' : C'.gates.length ≤ s + 2 * N * L := by
      dsimp only [C']
      have : 2 * N * L₀ ≤ 2 * N * L := Nat.mul_le_mul_left (2 * N) hL₀_le_L
      omega
    have hjump' : δ ≤ |expectP p₁ C'.eval - expectP p_lo C'.eval| := by
      have he1 : expectP p₁ C'.eval = expectP ((1 + ε) * p_c) C.eval := by
        rw [expectP_congr p₁ heval', expectP_comp_debiasMap, hpow1]
      have he2 : expectP p_lo C'.eval = expectP ((1 - ε) * p_c) C.eval := by
        rw [expectP_congr p_lo heval', expectP_comp_debiasMap, hpow_lo, hprod_lo]
      rw [he1, he2]; exact hjump
    let B : ℝ := (1920 * (Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) + 1)) ^ (d + 2)
    have hB : ∀ q ∈ Set.Icc p_lo p₁, totalSensP q C'.eval ≤ B := by
      intro q hq
      have hq_lo : 1 / 4 ≤ q := by linarith [hq.1]
      have hq_hi : q ≤ 3 / 4 := by linarith [hq.2]
      have hdep_C' : C'.depth ≤ d + 1 := by dsimp only [C']; omega
      exact gmz23_biased_ac0_totalSens_le hq_lo hq_hi hS_ge C' hwf' hdep_C' hS'
    have hmvt := abs_expectP_sub_le_of_totalSensP_le C'.eval
      (by linarith) hp_lo_lt.le (by linarith) hB
    have hr_pos : 0 < p₁ - p_lo := by linarith
    have hr_bound : p₁ - p_lo ≤ 3 * ε := by
      have hL₀R : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge
      have hγ_le_2ε : γ ≤ 2 * ε := by
        dsimp only [γ]; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hdiv : γ / (L₀ : ℝ) ≤ 2 * ε := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hS_ge)
      dsimp only [B]; positivity
    rw [div_le_iff₀ (by positivity)]
    calc
      δ ≤ |expectP p₁ C'.eval - expectP p_lo C'.eval| := hjump'
      _ ≤ B * (p₁ - p_lo) := hmvt
      _ ≤ B * (3 * ε) := mul_le_mul_of_nonneg_left hr_bound hB_nn
  · -- Already-constant case: `1 / 2 < (1 + ε) * p_c`, so `[(1 - ε) p_c, (1 + ε) p_c] ⊆ [1/4, 3/4]`.
    push Not at hp₀_le
    let a : ℝ := (1 - ε) * p_c
    let b : ℝ := (1 + ε) * p_c
    have ha_lo : 1 / 4 ≤ a := by dsimp only [a, p₀] at hp₀_le ⊢; nlinarith
    have hb_hi : b ≤ 3 / 4 := by dsimp only [b]; nlinarith
    have hab : a ≤ b := by dsimp only [a, b]; nlinarith
    let B : ℝ := (1920 * (Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) + 1)) ^ (d + 2)
    have hlog_nn : 0 ≤ Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hS_ge)
    have hB_ge1 : 1 ≤ 1920 * (Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) + 1) := by linarith
    have hB : ∀ q ∈ Set.Icc a b, totalSensP q C.eval ≤ B := by
      intro q hq
      have hq_lo : 1 / 4 ≤ q := ha_lo.trans hq.1
      have hq_hi : q ≤ 3 / 4 := hq.2.trans hb_hi
      have hlen_S : C.gates.length ≤ s + 2 * N * L := hlen.trans (Nat.le_add_right s _)
      have h1 := gmz23_biased_ac0_totalSens_le hq_lo hq_hi hS_ge C hwf hdep hlen_S
      exact h1.trans (pow_le_pow_right₀ hB_ge1 (by omega))
    have hmvt := abs_expectP_sub_le_of_totalSensP_le C.eval
      (by linarith) hab (by linarith) hB
    have hba : b - a ≤ 3 * ε := by dsimp only [a, b]; nlinarith
    have hB_nn : 0 ≤ B := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc
      δ ≤ |expectP b C.eval - expectP a C.eval| := hjump
      _ ≤ B * (b - a) := hmvt
      _ ≤ B * (3 * ε) := mul_le_mul_of_nonneg_left hba hB_nn

/-- **GMZ23 Theorem 2.2 (Non-Asymptotic Master Inequality for Arbitrary `p_c ∈ (0, 1)`):**
For any `0 < p_c < 1`, `β := min p_c (1 - p_c)`, and `0 < ε` with `ε * p_c ≤ (1 - p_c) / 6` and
`ε ≤ 1 / 6`, any well-formed `DeMorganAC0 N` circuit of depth `≤ d` and size `≤ s` (`1 ≤ s`)
with `|𝔼_{(1 + ε) p_c}[C] - 𝔼_{(1 - ε) p_c}[C]| ≥ δ` satisfies
`δ * (1 - p_c) / (3 * ε) ≤ (1920 * (Real.logb 2 (s + 2 * N * L) + 1)) ^ (d + 2)`,
where `L = ⌈log₂(1 / β)⌉`. -/
theorem gmz23_thm22_nonasymp {N d s : ℕ} (hs : 1 ≤ s)
    (C : DeMorganAC0 N) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    {p_c ε δ : ℝ} (hpc_pos : 0 < p_c) (hpc_lt : p_c < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 6) (hε_sym : ε * p_c ≤ (1 - p_c) / 6)
    (hδ_pos : 0 < δ)
    (hjump : δ ≤ |expectP ((1 + ε) * p_c) C.eval - expectP ((1 - ε) * p_c) C.eval|) :
    let β := min p_c (1 - p_c)
    let L := Nat.ceil (Real.logb 2 (1 / β))
    δ * (1 - p_c) / (3 * ε) ≤
      (1920 * (Real.logb 2 ((s + 2 * N * L : ℕ) : ℝ) + 1)) ^ (d + 2) := by
  intro β L
  by_cases hpc : p_c ≤ 1 / 2
  · have hβ : β = p_c := min_eq_left (by linarith)
    have hlem := gmz23_lemma5_1_nonasymp hs C hwf hdep hlen hpc_pos hpc hε_pos hε_le hjump
    have hL_eq : L = Nat.ceil (Real.logb 2 (1 / p_c)) := by dsimp only [L]; rw [hβ]
    rw [hL_eq]
    have h1 : δ * (1 - p_c) / (3 * ε) ≤ δ / (3 * ε) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    exact h1.trans hlem
  · push Not at hpc
    have hβ : β = 1 - p_c := min_eq_right (by linarith)
    let p_c' : ℝ := 1 - p_c
    let ε' : ℝ := ε * p_c / (1 - p_c)
    have hpc'_pos : 0 < p_c' := by dsimp only [p_c']; linarith
    have hpc'_le : p_c' ≤ 1 / 2 := by dsimp only [p_c']; linarith
    have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
    have hε'_le : ε' ≤ 1 / 6 := by
      dsimp only [ε']; rw [div_le_iff₀ (by linarith)]; linarith
    obtain ⟨hlen', hwf', hdep', heval'⟩ := negateInputsCircuit_spec C hwf
    have h1 : (1 + ε') * p_c' = 1 - (1 - ε) * p_c := by
      dsimp only [ε', p_c']; field_simp [show (1 : ℝ) - p_c ≠ 0 by linarith]; ring
    have h2 : (1 - ε') * p_c' = 1 - (1 + ε) * p_c := by
      dsimp only [ε', p_c']; field_simp [show (1 : ℝ) - p_c ≠ 0 by linarith]; ring
    have hjump' :
        δ ≤ |expectP ((1 + ε') * p_c') (negateInputsCircuit C).eval -
              expectP ((1 - ε') * p_c') (negateInputsCircuit C).eval| := by
      rw [h1, h2, expectP_congr _ heval', expectP_congr _ heval',
        expectP_comp_negInput, expectP_comp_negInput, abs_sub_comm]
      exact hjump
    have hlem := gmz23_lemma5_1_nonasymp hs (negateInputsCircuit C) hwf' (hdep'.symm ▸ hdep)
      (hlen'.symm ▸ hlen) hpc'_pos hpc'_le hε'_pos hε'_le hjump'
    have hL_eq : L = Nat.ceil (Real.logb 2 (1 / p_c')) := by dsimp only [L, p_c']; rw [hβ]
    rw [hL_eq]
    have hratio : δ * (1 - p_c) / (3 * ε) ≤ δ / (3 * ε') := by
      dsimp only [ε']
      have heq : δ / (3 * (ε * p_c / (1 - p_c))) = δ * (1 - p_c) / (3 * ε * p_c) := by
        field_simp [show (1 : ℝ) - p_c ≠ 0 by linarith, hε_pos.ne', hpc_pos.ne']
      rw [heq]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos_num : 0 ≤ δ * (1 - p_c) * (3 * ε) := by
        have h1 : 0 ≤ 1 - p_c := by linarith
        positivity
      nlinarith
    exact hratio.trans hlem

/-- Algebraic dichotomy helper converting `Q ≤ (C₀ * (log₂(s + A) + 1)) ^ m` into either
`A ≥ (1 / 4) * exp(c * Q^(1/m))` or `s ≥ (1 / 4) * exp(c * Q^(1/m))`. -/
private theorem gmz23_exp_dichotomy {Q C₀ s A : ℝ} {m : ℕ}
    (hQ : 0 < Q) (hC₀ : 0 < C₀) (hs : 1 ≤ s) (hA : 0 ≤ A) (hm : 1 ≤ m)
    (hle : Q ≤ (C₀ * (Real.logb 2 (s + A) + 1)) ^ m) :
    (1 / 4 : ℝ) * Real.exp ((Real.log 2 / C₀) * Q ^ ((m : ℝ)⁻¹)) ≤ A ∨
    (1 / 4 : ℝ) * Real.exp ((Real.log 2 / C₀) * Q ^ ((m : ℝ)⁻¹)) ≤ s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.logb 2 (s + A) := Real.logb_nonneg (by norm_num) (by linarith)
  have hbase_nn : 0 ≤ C₀ * (Real.logb 2 (s + A) + 1) := by positivity
  have hrpow : Q ^ ((m : ℝ)⁻¹) ≤ C₀ * (Real.logb 2 (s + A) + 1) := by
    have h1 := Real.rpow_le_rpow hQ.le hle (inv_nonneg.mpr hm_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_inv_cancel₀ hm_pos.ne',
      Real.rpow_one] at h1
  have hlog_ge : Q ^ ((m : ℝ)⁻¹) / C₀ - 1 ≤ Real.logb 2 (s + A) := by
    have : Q ^ ((m : ℝ)⁻¹) / C₀ ≤ Real.logb 2 (s + A) + 1 := (div_le_iff₀ hC₀).mpr (by linarith)
    linarith
  have hexp_ge : Real.exp ((Real.log 2 / C₀) * Q ^ ((m : ℝ)⁻¹)) / 2 ≤ s + A := by
    have hmul : Real.log 2 * (Q ^ ((m : ℝ)⁻¹) / C₀ - 1) ≤ Real.log (s + A) := by
      have h2 := mul_le_mul_of_nonneg_left hlog_ge (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      have hlogb : Real.log 2 * Real.logb 2 (s + A) = Real.log (s + A) := by
        rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      rwa [hlogb] at h2
    have h3 := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by linarith)] at h3
    have h4 : Real.exp (Real.log 2 * (Q ^ ((m : ℝ)⁻¹) / C₀ - 1)) =
        Real.exp ((Real.log 2 / C₀) * Q ^ ((m : ℝ)⁻¹)) / 2 := by
      rw [show Real.log 2 * (Q ^ ((m : ℝ)⁻¹) / C₀ - 1) =
          (Real.log 2 / C₀) * Q ^ ((m : ℝ)⁻¹) - Real.log 2 by ring,
        Real.exp_sub, Real.exp_log (by norm_num)]
    rwa [h4] at h3
  by_cases hcmp : s ≤ A
  · left; linarith
  · right; linarith

/-- **GMZ23 Theorem 2.2 (Main Sharp-Threshold `AC⁰` Lower Bound — Depth or Size Dichotomy):**
For any polynomial-bias threshold `β = min p_c (1 - p_c) ≥ (N : ℝ) ^ (-K)` (`K ≥ 1`, `N ≥ N₀(K)`)
with window `ε ≤ min (1 / 6) ((1 - p_c) / (6 * p_c))`, if a well-formed `DeMorganAC0 N` circuit
`C` of depth `≤ d` and size `≤ s` (`1 ≤ s`) exhibits a jump `δ` between `(1 - ε) p_c` and
`(1 + ε) p_c`, then setting `Q := δ * (1 - p_c) / (ε * Real.logb 2 (1 / β))` (`Q ≥ 1`), either:
1. **Depth is large (Eq. (2.2)):**
   `Real.logb 2 Q / (2 * Real.logb 2 (Real.logb 2 N)) - 3 ≤ d`, OR
2. **Size is large (Eq. (2.3)):**
   `(1 / 4 : ℝ) * Real.exp (c₂ * Q ^ ((d + 3 : ℝ)⁻¹)) ≤ s`
with explicit universal constant `c₂ = Real.log 2 / 5760 > 0`. -/
theorem gmz23_sharp_threshold_ac0_lb {N d s : ℕ} (hs : 1 ≤ s)
    (C : DeMorganAC0 N) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    {p_c ε δ K : ℝ} (hpc_pos : 0 < p_c) (hpc_lt : p_c < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 6) (hε_sym : ε * p_c ≤ (1 - p_c) / 6)
    (hδ_pos : 0 < δ)
    (hjump : δ ≤ |expectP ((1 + ε) * p_c) C.eval - expectP ((1 - ε) * p_c) C.eval|)
    (hN_large : 16 ≤ N ∧
      (4 : ℝ) * (2 * (N : ℝ) * (K * Real.logb 2 (N : ℝ) + 1)) ≤
        Real.exp ((Real.log 2 / 5760) * (Real.logb 2 (N : ℝ)) ^ (2 : ℝ)))
    (hβ_poly : (N : ℝ) ^ (-K) ≤ min p_c (1 - p_c))
    (hQ_ge : 1 ≤ δ * (1 - p_c) / (ε * Real.logb 2 (1 / min p_c (1 - p_c)))) :
    let β := min p_c (1 - p_c)
    let Q := δ * (1 - p_c) / (ε * Real.logb 2 (1 / β))
    Real.logb 2 Q / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 3 ≤ (d : ℝ) ∨
    (1 / 4 : ℝ) * Real.exp ((Real.log 2 / 5760) * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ) := by
  intro β Q
  have hβ_pos : 0 < β := lt_min hpc_pos (by linarith)
  have hβ_le_half : β ≤ 1 / 2 := by
    by_cases h : p_c ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hlogβ_ge : 1 ≤ Real.logb 2 (1 / β) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_one, le_div_iff₀ hβ_pos]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by have := hN_large.1; omega
    exact_mod_cast this
  have hlogN_ge4 : 4 ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hN_pos]
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_large.1
    have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    linarith
  have hloglogN_pos : 0 < Real.logb 2 (Real.logb 2 (N : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  let L := Nat.ceil (Real.logb 2 (1 / β))
  have hmain := gmz23_thm22_nonasymp hs C hwf hdep hlen hpc_pos hpc_lt
    hε_pos hε_le hε_sym hδ_pos hjump
  -- Relate `Q` to `δ * (1 - p_c) / (3 * ε)` and increase exponent from `d + 2` to `d + 3`.
  have hQ_le : Q ≤ (5760 * (Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) + 1)) ^ (d + 3) := by
    have hS_ge : 1 ≤ (s : ℝ) + ((2 * N * L : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h2 : (0 : ℝ) ≤ ((2 * N * L : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hlogS_nn : 0 ≤ Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) :=
      Real.logb_nonneg (by norm_num) hS_ge
    have hQ_div : Q / 3 ≤ δ * (1 - p_c) / (3 * ε) := by
      dsimp only [Q]
      have heq : δ * (1 - p_c) / (ε * Real.logb 2 (1 / β)) / 3 =
          δ * (1 - p_c) / (3 * ε * Real.logb 2 (1 / β)) := by ring
      rw [heq]
      apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    have hstep1 : Q ≤ 3 * (1920 * (Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) + 1)) ^ (d + 2) := by
      dsimp only at hmain
      have hcast : ((s + 2 * N * L : ℕ) : ℝ) = (s : ℝ) + ((2 * N * L : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast] at hmain
      linarith
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (d + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ d + 2)
      simpa using this
    have hstep2 : Q ≤ (5760 * (Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) + 1)) ^ (d + 2) := by
      calc
        Q ≤ 3 * (1920 * (Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) + 1)) ^ (d + 2) := hstep1
        _ ≤ (3 : ℝ) ^ (d + 2) *
              (1920 * (Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) + 1)) ^ (d + 2) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (5760 * (Real.logb 2 ((s : ℝ) + ((2 * N * L : ℕ) : ℝ)) + 1)) ^ (d + 2) := by
            rw [← mul_pow]; ring_nf
    exact hstep2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ_ge
  rcases gmz23_exp_dichotomy hQ_pos (by norm_num) (by exact_mod_cast hs) (Nat.cast_nonneg _)
    (by omega) hQ_le with hA_case | hs_case
  · -- `2 * N * L` absorbs the exponential lower bound, forcing large depth `d`.
    left
    have hlogβ_le : Real.logb 2 (1 / β) ≤ K * Real.logb 2 (N : ℝ) := by
      have h1 : 1 / β ≤ (N : ℝ) ^ K := by
        rw [div_le_iff₀ hβ_pos]
        have hmul : (N : ℝ) ^ K * (N : ℝ) ^ (-K) = 1 := by
          rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        nlinarith [mul_le_mul_of_nonneg_left hβ_poly (Real.rpow_pos_of_pos hN_pos K).le]
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hN_pos] at h2
    have hL_le : (L : ℝ) ≤ K * Real.logb 2 (N : ℝ) + 1 := by
      have h1 : (L : ℝ) < Real.logb 2 (1 / β) + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hA_le : ((2 * N * L : ℕ) : ℝ) ≤ 2 * (N : ℝ) * (K * Real.logb 2 (N : ℝ) + 1) := by
      push_cast
      nlinarith
    have hexp_le :
        Real.exp ((Real.log 2 / 5760) * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹)) ≤
          Real.exp ((Real.log 2 / 5760) * (Real.logb 2 (N : ℝ)) ^ (2 : ℝ)) := by
      have h4A : Real.exp ((Real.log 2 / 5760) * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹)) ≤
          4 * ((2 * N * L : ℕ) : ℝ) := by linarith
      exact h4A.trans (by linarith [hN_large.2])
    have hrpow_le : Q ^ (((d + 3 : ℕ) : ℝ)⁻¹) ≤ (Real.logb 2 (N : ℝ)) ^ (2 : ℝ) := by
      have h1 := Real.exp_le_exp.mp hexp_le
      have hc_pos : 0 < Real.log 2 / 5760 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
      exact le_of_mul_le_mul_left h1 hc_pos
    have hlog_step :
        (((d + 3 : ℕ) : ℝ)⁻¹) * Real.logb 2 Q ≤ 2 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hQ_pos _) hrpow_le
      rw [Real.logb_rpow_eq_mul_logb_of_pos hQ_pos,
        Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at h1
      exact h1
    have hd3_pos : (0 : ℝ) < ((d + 3 : ℕ) : ℝ) := by positivity
    have hdiv : Real.logb 2 Q / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) ≤ ((d + 3 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_step hd3_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hd3_pos.ne', one_mul] at hmul
      linarith
    push_cast at hdiv
    linarith
  · right; exact hs_case

/-- Explicit threshold verifying the `hN_large` side condition of `gmz23_sharp_threshold_ac0_lb`:
for every polynomial exponent `K ≥ 1`, any `N` with `Real.logb 2 N ≥ 120000 * K` satisfies both
`16 ≤ N` and `4 * (2 * N * (K * log₂ N + 1)) ≤ exp((log 2 / 5760) * (log₂ N)^2)`. -/
theorem gmz23_N_large_of_logb_ge {N : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hlog : 120000 * K ≤ Real.logb 2 (N : ℝ)) :
    16 ≤ N ∧
      (4 : ℝ) * (2 * (N : ℝ) * (K * Real.logb 2 (N : ℝ) + 1)) ≤
        Real.exp ((Real.log 2 / 5760) * (Real.logb 2 (N : ℝ)) ^ (2 : ℝ)) := by
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp only [Nat.cast_zero, Real.logb_zero] at hlog
    linarith
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have h16 : 16 ≤ N := by
    have h4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hpow := (Real.le_logb_iff_rpow_le (by norm_num) hNR).mp h4
    have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    have h16R : (16 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h16R
  refine ⟨h16, ?_⟩
  let x : ℝ := Real.logb 2 (N : ℝ)
  have hx_ge : 120000 * K ≤ x := hlog
  have hx_pos : 0 < x := by linarith
  have hN_eq : (N : ℝ) = Real.exp (Real.log 2 * x) := by
    dsimp only [x]
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      Real.exp_log hNR]
  have hlin : (8 : ℝ) * (K * x + 1) ≤ Real.exp (8 * (K * x + 1)) := by
    linarith [Real.add_one_le_exp (8 * (K * x + 1))]
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hquad : 8 * (K * x + 1) + Real.log 2 * x ≤ (Real.log 2 / 5760) * x ^ (2 : ℝ) := by
    rw [show x ^ (2 : ℝ) = x * x by rw [Real.rpow_two, sq]]
    have h1 : (1 / 12000 : ℝ) * (x * x) ≤ (Real.log 2 / 5760) * (x * x) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hx_pos.le hx_pos.le)
    have h2 : 8 * (K * x + 1) + Real.log 2 * x ≤ (10 * K) * x := by nlinarith
    have h3 : (10 * K) * x ≤ (1 / 12000 : ℝ) * (x * x) := by nlinarith
    linarith
  calc
    (4 : ℝ) * (2 * (N : ℝ) * (K * x + 1))
        = (8 * (K * x + 1)) * Real.exp (Real.log 2 * x) := by rw [hN_eq]; ring
    _ ≤ Real.exp (8 * (K * x + 1)) * Real.exp (Real.log 2 * x) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = Real.exp (8 * (K * x + 1) + Real.log 2 * x) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((Real.log 2 / 5760) * x ^ (2 : ℝ)) := Real.exp_le_exp.mpr hquad

end PNP.GMZ23BiasedInfluenceAndDebiasingCore
