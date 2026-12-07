/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore

/-!
# Regular Polynomial Threshold Functions & Bounded-Independence Lindeberg Invariance (`MZ13RegularPTFAndInvarianceCore`)

This module builds the analytic and Fourier-theoretic foundations for Raghu Meka and David
Zuckerman (*Pseudorandom Generators for Polynomial Threshold Functions*, *SIAM J. Comput.*
42(3):1275–1301, 2013, `doi:10.1137/100811623`; preliminary *STOC 2010*,
`doi:10.1145/1806689.1806749`), completely self-contained over exact finite distributions
(`PNP.NisanZuckermanExtractorCore.Dist`) without measure theory or external axioms:

1. **Hypercube Walsh–Fourier Basis & Real Expectations (`Section 1`):**
   - `expectR` (`ℝ`-valued expectation over `Dist α`), `probEventR`, `pm : Bool → ℝ` (`±1` signs),
     and Walsh characters `chi S x = ∏_{i ∈ S} pm (x i)` with exact orthonormality
     (`expectR_unif_chi`, `expectR_unif_chi_mul`).
2. **Multilinear Polynomials, PTFs, Halfspaces, & Bonami `(2, 4)`-Hypercontractivity (`Section 2`):**
   - `MultilinearPoly n d`, `PTF n d`, `Halfspace n`, variable influences `influence`, total
     influence `totalInfluence`, variance `variance`, and `τ`-regularity (`IsRegularPoly`,
     `IsRegularHalfspace`).
   - Exact Parseval identity (`expectR_unif_variance`), `totalInfluence_le_deg_mul_variance`,
     exact 4th-moment bound for linear forms (`expectR_unif_linForm_pow_four_le`), and an
     unconditional inductive proof of **Bonami's `(2, 4)`-hypercontractivity lemma**
     (`bonami_fourth_moment_le`: `𝔼[p^4] ≤ 9^d · (𝔼[p^2])^2`).
3. **`k`-Wise Independence, Moment Matching, & Independent Bucket Partitions (`Section 3`):**
   - `KWiseIndep` on `Fin n → Bool`, character vanishing (`kWiseIndep_expectR_chi`), exact `r`-th
     moment matching for degree-`d` polynomials under `(r * d)`-wise independence
     (`kWiseIndep_poly_moment_eq`), and independent bucket-product distributions `piDist` /
     `blockDist`.
4. **Explicit `C^4` Septic Hermite Splines & 4th-Order Taylor Bound (`Section 4`):**
   - General 4th-order Taylor remainder inequality (`taylor3_bound_of_deriv3_lipschitz`) proved via
     three applications of Cauchy's mean-value theorem.
   - Explicit degree-`7` smoothstep ramp `septicRamp`, shifted/scaled `smoothStep`, and smooth
     interval bump `smoothBump` with sharp 4th-order remainder constants (`35 / δ^4` and `70 / δ^4`).
5. **Bounded-Independence Lindeberg Swapping & Regular Halfspace Anti-Concentration (`Section 5`):**
   - Blockwise Lindeberg swapping for linear forms (`lindeberg_block_linForm`, using `4`-wise
     independent buckets) and arbitrary degree-`d` multilinear polynomials
     (`lindeberg_block_poly_degree_d`, using `(4 * d)`-wise independent buckets + Bonami's lemma).
   - Elementary binomial anti-concentration (`central_binom_div_two_pow_le`,
     `binomial_interval_prob_le`), unconditional anti-concentration for every `τ`-regular linear
     form (`regular_linForm_anticonc`), and the smooth-sandwich fooling principle
     (`smooth_sandwich_ptf_fooling`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MZ13RegularPTFAndInvarianceCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Real-Valued Expectations & Hypercube Walsh–Fourier Basis -/

section RealExpectation

/-- Alias for finite rational distributions from `PNP.NisanZuckermanExtractorCore`. -/
abbrev FinDist := PNP.NisanZuckermanExtractorCore.Dist

/-- Real-valued expectation of `f : α → ℝ` under a finite rational distribution `D : Dist α`. -/
def expectR {α : Type} [Fintype α] (D : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (D.p x : ℝ) * f x

/-- Real-cast probability of a Boolean event `E : α → Bool` under `D : FinDist α`. -/
def probEventR {α : Type} [Fintype α] (D : FinDist α) (E : α → Bool) : ℝ :=
  (probEvent D E : ℝ)

/-- `probEventR D E` equals the expectation of the `{0, 1}` indicator of `E`. -/
theorem probEventR_eq_expectR {α : Type} [Fintype α] (D : FinDist α) (E : α → Bool) :
    probEventR D E = expectR D (fun x => if E x = true then (1 : ℝ) else 0) := by
  unfold probEventR probEvent expectR
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : E x = true <;> simp [h]

/-- `probEventR` is nonnegative. -/
theorem probEventR_nonneg {α : Type} [Fintype α] (D : FinDist α) (E : α → Bool) :
    0 ≤ probEventR D E := by
  unfold probEventR; exact_mod_cast probEvent_nonneg D E

/-- `probEventR` is at most `1`. -/
theorem probEventR_le_one {α : Type} [Fintype α] (D : FinDist α) (E : α → Bool) :
    probEventR D E ≤ 1 := by
  unfold probEventR; exact_mod_cast probEvent_le_one D E

/-- Nonnegativity of point masses cast to `ℝ`. -/
theorem dist_p_nonneg_real {α : Type} [Fintype α] (D : FinDist α) (x : α) :
    (0 : ℝ) ≤ (D.p x : ℝ) := by
  exact_mod_cast D.nonneg x

/-- Sum of point masses cast to `ℝ` equals `1`. -/
theorem dist_sum_one_real {α : Type} [Fintype α] (D : FinDist α) :
    ∑ x : α, (D.p x : ℝ) = 1 := by
  exact_mod_cast D.sum_one

/-- Expectation of a constant function `c` is `c`. -/
@[simp] theorem expectR_const {α : Type} [Fintype α] (D : FinDist α) (c : ℝ) :
    expectR D (fun _ => c) = c := by
  unfold expectR
  rw [← Finset.sum_mul, dist_sum_one_real, one_mul]

/-- Additivity of `expectR`. -/
theorem expectR_add {α : Type} [Fintype α] (D : FinDist α) (f g : α → ℝ) :
    expectR D (fun x => f x + g x) = expectR D f + expectR D g := by
  unfold expectR
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Subtraction law for `expectR`. -/
theorem expectR_sub {α : Type} [Fintype α] (D : FinDist α) (f g : α → ℝ) :
    expectR D (fun x => f x - g x) = expectR D f - expectR D g := by
  unfold expectR
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Negation law for `expectR`. -/
theorem expectR_neg {α : Type} [Fintype α] (D : FinDist α) (f : α → ℝ) :
    expectR D (fun x => -f x) = -expectR D f := by
  unfold expectR
  simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- Left scalar multiplication pulls out of `expectR`. -/
theorem expectR_const_mul {α : Type} [Fintype α] (D : FinDist α) (c : ℝ) (f : α → ℝ) :
    expectR D (fun x => c * f x) = c * expectR D f := by
  unfold expectR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Right scalar multiplication pulls out of `expectR`. -/
theorem expectR_mul_const {α : Type} [Fintype α] (D : FinDist α) (f : α → ℝ) (c : ℝ) :
    expectR D (fun x => f x * c) = expectR D f * c := by
  unfold expectR
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Finite-sum linearity of `expectR`. -/
theorem expectR_sum {α ι : Type} [Fintype α] (D : FinDist α) (s : Finset ι) (f : ι → α → ℝ) :
    expectR D (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectR D (f i) := by
  unfold expectR
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Pointwise monotonicity of `expectR`. -/
theorem expectR_mono {α : Type} [Fintype α] (D : FinDist α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    expectR D f ≤ expectR D g := by
  unfold expectR
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (dist_p_nonneg_real D x)

/-- Nonnegativity of `expectR` for nonnegative functions. -/
theorem expectR_nonneg {α : Type} [Fintype α] (D : FinDist α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ expectR D f := by
  simpa using expectR_mono D h

/-- Triangle inequality `|expectR D f| ≤ expectR D (|f ·|)`. -/
theorem abs_expectR_le {α : Type} [Fintype α] (D : FinDist α) (f : α → ℝ) :
    |expectR D f| ≤ expectR D (fun x => |f x|) := by
  unfold expectR
  calc
    |∑ x : α, (D.p x : ℝ) * f x| ≤ ∑ x : α, |(D.p x : ℝ) * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, (D.p x : ℝ) * |f x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (dist_p_nonneg_real D x)]

/-- Pushforward expectation identity for `mapDist`. -/
theorem expectR_mapDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : FinDist α) (g : β → ℝ) :
    expectR (mapDist f D) g = expectR D (fun x => g (f x)) := by
  unfold expectR mapDist
  dsimp only
  simp_rw [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsingle :
      (∑ y : β, (if f x = y then (D.p x : ℝ) else 0) * g y) = (D.p x : ℝ) * g (f x) := by
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hmem
      exact absurd (Finset.mem_univ (f x)) hmem
  calc
    (∑ y : β, ((if f x = y then D.p x else 0 : ℚ) : ℝ) * g y)
        = ∑ y : β, (if f x = y then (D.p x : ℝ) else 0) * g y := by
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    _ = (D.p x : ℝ) * g (f x) := hsingle

/-- Product-distribution expectation law (`Fubini`). -/
theorem expectR_prodDist {α β : Type} [Fintype α] [Fintype β]
    (P : FinDist α) (Q : FinDist β) (f : α × β → ℝ) :
    expectR (prodDist P Q) f = expectR P (fun a => expectR Q (fun b => f (a, b))) := by
  unfold expectR prodDist
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- Factorization of expectations for separable functions under `prodDist`. -/
theorem expectR_prodDist_mul {α β : Type} [Fintype α] [Fintype β]
    (P : FinDist α) (Q : FinDist β) (f : α → ℝ) (g : β → ℝ) :
    expectR (prodDist P Q) (fun ab => f ab.1 * g ab.2) = expectR P f * expectR Q g := by
  rw [expectR_prodDist]
  simp_rw [expectR_const_mul, expectR_mul_const]

/-- Expectation under `unifDist` equals the normalized finite average. -/
theorem expectR_unifDist {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectR (unifDist α) f = (∑ x : α, f x) / (Fintype.card α : ℝ) := by
  unfold expectR unifDist
  dsimp only
  rw [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- Markov's inequality for nonnegative real random variables under `D : FinDist α`. -/
theorem markov_expectR {α : Type} [Fintype α] (D : FinDist α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    letI := Classical.decPred (fun x : α => t ≤ f x)
    probEventR D (fun x => decide (t ≤ f x)) ≤ expectR D f / t := by
  classical
  rw [probEventR_eq_expectR, le_div_iff₀ ht, ← expectR_mul_const]
  refine expectR_mono D fun x => ?_
  by_cases hx : t ≤ f x
  · simp [hx]
  · simp [hx, hf x]

/-- Chebyshev's inequality for mean-zero / arbitrary-centered real random variables. -/
theorem chebyshev_expectR {α : Type} [Fintype α] (D : FinDist α) (f : α → ℝ) {t : ℝ} (ht : 0 < t) :
    letI := Classical.decPred (fun x : α => t ≤ |f x|)
    probEventR D (fun x => decide (t ≤ |f x|)) ≤ expectR D (fun x => (f x) ^ 2) / t ^ 2 := by
  classical
  have ht2 : 0 < t ^ 2 := by positivity
  have hmk := markov_expectR D (f := fun x => (f x) ^ 2) (fun x => sq_nonneg (f x)) ht2
  have hle : probEventR D (fun x => decide (t ≤ |f x|)) ≤
      probEventR D (fun x => decide (t ^ 2 ≤ (f x) ^ 2)) := by
    rw [probEventR_eq_expectR, probEventR_eq_expectR]
    refine expectR_mono D fun x => ?_
    by_cases hx : t ≤ |f x|
    · have hsq : t ^ 2 ≤ (f x) ^ 2 := by
        have h1 : t ^ 2 ≤ |f x| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (f x)]) hx
        simpa [sq_abs] using h1
      simp [hx, hsq]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  exact le_trans hle hmk

/-- Cauchy–Schwarz inequality for `expectR`. -/
theorem expectR_mul_sq_le {α : Type} [Fintype α] (D : FinDist α) (f g : α → ℝ) :
    (expectR D (fun x => f x * g x)) ^ 2 ≤
      expectR D (fun x => (f x) ^ 2) * expectR D (fun x => (g x) ^ 2) := by
  unfold expectR
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset α))
    (f := fun x => Real.sqrt (D.p x : ℝ) * f x)
    (g := fun x => Real.sqrt (D.p x : ℝ) * g x)
  have hl : (∑ x : α, (Real.sqrt (D.p x : ℝ) * f x) * (Real.sqrt (D.p x : ℝ) * g x)) =
      ∑ x : α, (D.p x : ℝ) * (f x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq := Real.mul_self_sqrt (dist_p_nonneg_real D x)
    calc
      (Real.sqrt (D.p x : ℝ) * f x) * (Real.sqrt (D.p x : ℝ) * g x)
          = (Real.sqrt (D.p x : ℝ) * Real.sqrt (D.p x : ℝ)) * (f x * g x) := by ring
      _ = (D.p x : ℝ) * (f x * g x) := by rw [hsq]
  have hr1 : (∑ x : α, (Real.sqrt (D.p x : ℝ) * f x) ^ 2) =
      ∑ x : α, (D.p x : ℝ) * (f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (dist_p_nonneg_real D x)]
  have hr2 : (∑ x : α, (Real.sqrt (D.p x : ℝ) * g x) ^ 2) =
      ∑ x : α, (D.p x : ℝ) * (g x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (dist_p_nonneg_real D x)]
  rw [hl, hr1, hr2] at hcs
  exact hcs

/-- Maps `Bool` to the Boolean hypercube sign `{-1, +1} ⊂ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def pm (b : Bool) : ℝ := if b then 1 else -1

/-- Every sign `pm b` squares to `1`. -/
@[simp] theorem pm_sq (b : Bool) : (pm b) ^ 2 = 1 := by
  cases b <;> norm_num [pm]

/-- Every sign `pm b` satisfies `pm b * pm b = 1`. -/
@[simp] theorem pm_mul_self (b : Bool) : pm b * pm b = 1 := by
  cases b <;> norm_num [pm]

/-- Absolute value of `pm b` is `1`. -/
@[simp] theorem abs_pm (b : Bool) : |pm b| = 1 := by
  cases b <;> norm_num [pm]

/-- Sum of `pm b` over `b : Bool` is `0`. -/
@[simp] theorem sum_pm_bool : ∑ b : Bool, pm b = 0 := by
  simp [pm]

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} pm (x i)` on `{-1, +1}^n`. -/
def chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, pm (x i)

/-- The empty character is identically `1`. -/
@[simp] theorem chi_empty {n : Nat} (x : Fin n → Bool) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

/-- Singleton character `χ_{ {i} }(x) = pm (x i)`. -/
@[simp] theorem chi_singleton {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    chi ({i} : Finset (Fin n)) x = pm (x i) := by
  simp [chi]

/-- Characters square to `1`. -/
@[simp] theorem chi_sq {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (chi S x) ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  simp

/-- Absolute value of `chi S x` is `1`. -/
@[simp] theorem abs_chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |chi S x| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  simp

/-- Product of two Walsh characters is the character of their symmetric difference. -/
theorem chi_mul_chi {n : Nat} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  rw [hsd, Finset.prod_union hd3]
  have hprodS : ∏ i ∈ S, pm (x i) = (∏ i ∈ S \ T, pm (x i)) * ∏ i ∈ S ∩ T, pm (x i) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union hd1
  have hprodT : ∏ i ∈ T, pm (x i) = (∏ i ∈ T \ S, pm (x i)) * ∏ i ∈ S ∩ T, pm (x i) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hd2
  rw [hprodS, hprodT]
  have hinter : (∏ i ∈ S ∩ T, pm (x i)) * (∏ i ∈ S ∩ T, pm (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp
  calc
    (∏ i ∈ S \ T, pm (x i)) * (∏ i ∈ S ∩ T, pm (x i)) *
        ((∏ i ∈ T \ S, pm (x i)) * (∏ i ∈ S ∩ T, pm (x i)))
        = (∏ i ∈ S \ T, pm (x i)) * (∏ i ∈ T \ S, pm (x i)) *
            ((∏ i ∈ S ∩ T, pm (x i)) * (∏ i ∈ S ∩ T, pm (x i))) := by ring
    _ = (∏ i ∈ S \ T, pm (x i)) * (∏ i ∈ T \ S, pm (x i)) := by rw [hinter, mul_one]

/-- Flipping coordinate `i` negates `chi S x` iff `i ∈ S`. -/
theorem chi_update_not {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    chi S (Function.update x i !(x i)) = if i ∈ S then -chi S x else chi S x := by
  unfold chi
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest :
        ∏ j ∈ S.erase i, pm (Function.update x i (!(x i)) j) = ∏ j ∈ S.erase i, pm (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    cases x i <;> norm_num [pm]
  · simp only [hi, ↓reduceIte]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hne]

/-- Expectation of a Walsh character under `unifDist (Fin n → Bool)`. -/
theorem expectR_unif_chi {n : Nat} (S : Finset (Fin n)) :
    expectR (unifDist (Fin n → Bool)) (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := funext chi_empty
    rw [h1, expectR_const]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i (!(x i))
        invFun := fun x => Function.update x i (!(x i))
        left_inv := fun x => by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        right_inv := fun x => by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji] }
    have hsum : ∑ x : Fin n → Bool, chi S x = -(∑ x : Fin n → Bool, chi S x) := by
      calc
        ∑ x : Fin n → Bool, chi S x = ∑ x : Fin n → Bool, chi S (flip x) :=
          (Equiv.sum_comp flip (chi S)).symm
        _ = ∑ x : Fin n → Bool, -chi S x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [flip, chi_update_not, hi]
        _ = -(∑ x : Fin n → Bool, chi S x) := Finset.sum_neg_distrib (f := chi S)
    have hzero : ∑ x : Fin n → Bool, chi S x = 0 := by linarith
    rw [expectR_unifDist, hzero, zero_div]

/-- Exact Walsh–Fourier orthonormality on `{-1, +1}^n`. -/
theorem expectR_unif_chi_mul {n : Nat} (S T : Finset (Fin n)) :
    expectR (unifDist (Fin n → Bool)) (fun x => chi S x * chi T x) =
      if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi]
  rw [expectR_unif_chi]
  by_cases h : S = T
  · subst h; simp
  · have hne : symmDiff S T ≠ ∅ := by
      intro hempty
      exact h (symmDiff_eq_bot.mp hempty)
    simp [h, hne]

end RealExpectation

/-! ## Section 2: Multilinear Polynomials, PTFs, Halfspaces, & Bonami `(2, 4)`-Hypercontractivity -/

section MultilinearPolynomials

/-- A real multilinear polynomial on `{-1, +1}^n` of degree at most `d`, represented by its
Walsh–Fourier coefficients `coeff S` (`S ⊆ Fin n`). -/
structure MultilinearPoly (n d : Nat) where
  -- Fourier / monomial coefficient `c_S` of `χ_S(x) = ∏_{i ∈ S} pm (x i)`.
  coeff : Finset (Fin n) → ℝ
  -- Degree bound: all coefficients on subsets of cardinality strictly exceeding `d` vanish.
  deg_le : ∀ S : Finset (Fin n), d < S.card → coeff S = 0

/-- Evaluates a multilinear polynomial `p` at `x : Fin n → Bool` (interpreted in `{-1, +1}^n`). -/
def MultilinearPoly.eval {n d : Nat} (p : MultilinearPoly n d) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), p.coeff S * chi S x

/-- Constant term (uniform mean) `c_∅` of `p`. -/
def MultilinearPoly.mean {n d : Nat} (p : MultilinearPoly n d) : ℝ :=
  p.coeff ∅

/-- Total variance `Var(p) = ∑_{S ≠ ∅} c_S^2` of `p` under the uniform distribution. -/
def MultilinearPoly.variance {n d : Nat} (p : MultilinearPoly n d) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (p.coeff S) ^ 2

/-- Influence of coordinate `i` on `p`: `Inf_i(p) = ∑_{S ∋ i} c_S^2`. -/
def MultilinearPoly.influence {n d : Nat} (p : MultilinearPoly n d) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if i ∈ S then (p.coeff S) ^ 2 else 0

/-- Total influence `Inf(p) = ∑_{i} Inf_i(p)`. -/
def MultilinearPoly.totalInfluence {n d : Nat} (p : MultilinearPoly n d) : ℝ :=
  ∑ i : Fin n, p.influence i

/-- A multilinear polynomial `p` is `τ`-regular if every coordinate has influence at most
`τ^2 * Var(p)`. -/
def IsRegularPoly {n d : Nat} (p : MultilinearPoly n d) (τ : ℝ) : Prop :=
  ∀ i : Fin n, p.influence i ≤ τ ^ 2 * p.variance

/-- Variance is nonnegative. -/
theorem MultilinearPoly.variance_nonneg {n d : Nat} (p : MultilinearPoly n d) :
    0 ≤ p.variance :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every variable influence is nonnegative. -/
theorem MultilinearPoly.influence_nonneg {n d : Nat} (p : MultilinearPoly n d) (i : Fin n) :
    0 ≤ p.influence i :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Total influence is nonnegative. -/
theorem MultilinearPoly.totalInfluence_nonneg {n d : Nat} (p : MultilinearPoly n d) :
    0 ≤ p.totalInfluence :=
  Finset.sum_nonneg fun i _ => p.influence_nonneg i

/-- Uniform expectation of `p.eval` equals `p.mean`. -/
theorem MultilinearPoly.expectR_unif_eval {n d : Nat} (p : MultilinearPoly n d) :
    expectR (unifDist (Fin n → Bool)) p.eval = p.mean := by
  unfold MultilinearPoly.eval MultilinearPoly.mean
  rw [expectR_sum]
  simp_rw [expectR_const_mul, expectR_unif_chi]
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Parseval identity for `𝔼_U[p(x)^2] = ∑_S c_S^2`. -/
theorem MultilinearPoly.expectR_unif_sq {n d : Nat} (p : MultilinearPoly n d) :
    expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 2) =
      ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
  have hexp : ∀ x : Fin n → Bool,
      (p.eval x) ^ 2 =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          (p.coeff S * p.coeff T) * (chi S x * chi T x) := by
    intro x
    unfold MultilinearPoly.eval
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hexp]
  rw [expectR_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expectR_sum]
  simp_rw [expectR_const_mul, expectR_unif_chi_mul]
  rw [Finset.sum_eq_single S]
  · simp [sq]
  · intro T _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- Exact uniform variance identity `𝔼_U[(p(x) - mean)^2] = p.variance`. -/
theorem MultilinearPoly.expectR_unif_variance {n d : Nat} (p : MultilinearPoly n d) :
    expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x - p.mean) ^ 2) = p.variance := by
  have hsq : ∀ x, (p.eval x - p.mean) ^ 2 = (p.eval x) ^ 2 - 2 * p.mean * p.eval x + p.mean ^ 2 :=
    fun x => by ring
  simp_rw [hsq]
  rw [expectR_add, expectR_sub, expectR_const_mul, expectR_const,
    p.expectR_unif_sq, p.expectR_unif_eval]
  unfold MultilinearPoly.variance MultilinearPoly.mean
  rw [← Finset.add_sum_erase Finset.univ (fun S => (p.coeff S) ^ 2) (Finset.mem_univ ∅)]
  ring

/-- Total influence equals the degree-weighted Fourier energy `∑_S |S| · c_S^2`. -/
theorem MultilinearPoly.totalInfluence_eq_weighted_sum {n d : Nat} (p : MultilinearPoly n d) :
    p.totalInfluence = ∑ S : Finset (Fin n), (S.card : ℝ) * (p.coeff S) ^ 2 := by
  unfold MultilinearPoly.totalInfluence MultilinearPoly.influence
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Variance is bounded above by total influence: `Var(p) ≤ Inf(p)`. -/
theorem MultilinearPoly.variance_le_totalInfluence {n d : Nat} (p : MultilinearPoly n d) :
    p.variance ≤ p.totalInfluence := by
  rw [p.totalInfluence_eq_weighted_sum]
  unfold MultilinearPoly.variance
  rw [← Finset.add_sum_erase Finset.univ (fun S : Finset (Fin n) => (S.card : ℝ) * (p.coeff S) ^ 2)
    (Finset.mem_univ ∅)]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  have hpos : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  nlinarith [sq_nonneg (p.coeff S)]

/-- Total influence of a degree-`≤ d` multilinear polynomial is at most `d * Var(p)`. -/
theorem MultilinearPoly.totalInfluence_le_deg_mul_variance {n d : Nat}
    (p : MultilinearPoly n d) : p.totalInfluence ≤ (d : ℝ) * p.variance := by
  rw [p.totalInfluence_eq_weighted_sum]
  unfold MultilinearPoly.variance
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
    (fun S : Finset (Fin n) => (S.card : ℝ) * (p.coeff S) ^ 2) (Finset.mem_univ ∅)]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hd : d < S.card
  · rw [p.deg_le S hd]; simp
  · have hle : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_not_lt hd
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- For a `τ`-regular degree-`d` polynomial, `∑_i Inf_i(p)^2 ≤ τ^2 * d * Var(p)^2`. -/
theorem sum_influence_sq_le_of_regular {n d : Nat} {p : MultilinearPoly n d} {τ : ℝ}
    (hreg : IsRegularPoly p τ) :
    ∑ i : Fin n, (p.influence i) ^ 2 ≤ τ ^ 2 * (d : ℝ) * p.variance ^ 2 := by
  calc
    ∑ i : Fin n, (p.influence i) ^ 2
        ≤ ∑ i : Fin n, (τ ^ 2 * p.variance) * p.influence i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hreg i) (p.influence_nonneg i)
    _ = (τ ^ 2 * p.variance) * p.totalInfluence := by
          rw [← Finset.mul_sum]; rfl
    _ ≤ (τ ^ 2 * p.variance) * ((d : ℝ) * p.variance) := by
          refine mul_le_mul_of_nonneg_left p.totalInfluence_le_deg_mul_variance ?_
          exact mul_nonneg (sq_nonneg τ) p.variance_nonneg
    _ = τ ^ 2 * (d : ℝ) * p.variance ^ 2 := by ring

private theorem expectR_unif_split_head {n : Nat} (f : (Fin (n + 1) → Bool) → ℝ) :
    expectR (unifDist (Fin (n + 1) → Bool)) f =
      (expectR (unifDist (Fin n → Bool)) (fun x => f (Fin.cons true x)) +
        expectR (unifDist (Fin n → Bool)) (fun x => f (Fin.cons false x))) / 2 := by
  rw [expectR_unifDist, expectR_unifDist, expectR_unifDist]
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun bx => Fin.cons bx.1 bx.2
      invFun := fun y => (y 0, Fin.tail y)
      left_inv := fun ⟨b, x⟩ => by ext <;> simp
      right_inv := fun y => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.tail] }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  push_cast
  ring

private def liftSubset {n : Nat} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map ⟨Fin.succ, Fin.succ_injective n⟩

private theorem chi_liftSubset_cons {n : Nat} (S : Finset (Fin n)) (b : Bool) (x : Fin n → Bool) :
    chi (liftSubset S) (Fin.cons b x) = chi S x := by
  unfold chi liftSubset
  rw [Finset.prod_map]
  simp

private theorem chi_insert_zero_liftSubset_cons {n : Nat} (S : Finset (Fin n))
    (b : Bool) (x : Fin n → Bool) :
    chi (insert 0 (liftSubset S)) (Fin.cons b x) = pm b * chi S x := by
  unfold chi
  have hnin : (0 : Fin (n + 1)) ∉ liftSubset S := by
    simp [liftSubset]
  rw [Finset.prod_insert hnin]
  simp only [Fin.cons_zero]
  congr 1
  exact chi_liftSubset_cons S b x

private theorem multilinearPoly_split_head {n d : Nat} (p : MultilinearPoly (n + 1) d) :
    ∃ (A : MultilinearPoly n d) (B : MultilinearPoly n (d - 1)),
      (d = 0 → ∀ x, B.eval x = 0) ∧
      ∀ (b : Bool) (x : Fin n → Bool),
        p.eval (Fin.cons b x) = A.eval x + pm b * B.eval x := by
  let A : MultilinearPoly n d :=
    { coeff := fun S => p.coeff (liftSubset S)
      deg_le := fun S hS => p.deg_le _ (by simpa [liftSubset] using hS) }
  let B : MultilinearPoly n (d - 1) :=
    { coeff := fun S => if d = 0 then 0 else p.coeff (insert 0 (liftSubset S))
      deg_le := fun S hS => by
        split_ifs with hd
        · rfl
        · apply p.deg_le
          have hnin : (0 : Fin (n + 1)) ∉ liftSubset S := by simp [liftSubset]
          rw [Finset.card_insert_of_notMem hnin]
          simp only [liftSubset, Finset.card_map]
          omega }
  refine ⟨A, B, fun hd x => by simp [MultilinearPoly.eval, B, hd], fun b x => ?_⟩
  have hpart : ∀ T : Finset (Fin (n + 1)),
      T = liftSubset (T.preimage Fin.succ (Fin.succ_injective n).injOn) ∨
      T = insert 0 (liftSubset (T.preimage Fin.succ (Fin.succ_injective n).injOn)) := by
    intro T
    by_cases h0 : (0 : Fin (n + 1)) ∈ T
    · right
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; simp [liftSubset]
    · left
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h0, liftSubset]
      · intro j; simp [liftSubset]
  let U0 := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun T => (0 : Fin (n + 1)) ∉ T)
  let U1 := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun T => (0 : Fin (n + 1)) ∈ T)
  have hunion : (Finset.univ : Finset (Finset (Fin (n + 1)))) = U0 ∪ U1 := by
    ext T; simp only [U0, U1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]; exact (em ((0 : Fin (n + 1)) ∈ T)).symm
  have hdisj : Disjoint U0 U1 := by
    rw [Finset.disjoint_left]
    intro T h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  unfold MultilinearPoly.eval
  rw [hunion, Finset.sum_union hdisj]
  have hsum0 : ∑ T ∈ U0, p.coeff T * chi T (Fin.cons b x) =
      ∑ S : Finset (Fin n), A.coeff S * chi S x := by
    refine Finset.sum_bij (fun T _ => T.preimage Fin.succ (Fin.succ_injective n).injOn)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : (0 : Fin (n + 1)) ∉ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : (0 : Fin (n + 1)) ∉ T₂ := (Finset.mem_filter.mp hT₂).2
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h1, h2]
      · intro j
        have := Finset.ext_iff.mp heq j
        simpa using this
    · intro S _
      refine ⟨liftSubset S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [liftSubset]⟩, ?_⟩
      ext j; simp [liftSubset]
    · intro T hT
      have h0 : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.mp hT).2
      have hTeq : T = liftSubset (T.preimage Fin.succ (Fin.succ_injective n).injOn) := by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [h0, liftSubset]
        · intro j; simp [liftSubset]
      dsimp only [A]
      conv_lhs => rw [hTeq]
      rw [chi_liftSubset_cons]
  have hsum1 : ∑ T ∈ U1, p.coeff T * chi T (Fin.cons b x) =
      pm b * ∑ S : Finset (Fin n), B.coeff S * chi S x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun T _ => T.preimage Fin.succ (Fin.succ_injective n).injOn)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : (0 : Fin (n + 1)) ∈ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : (0 : Fin (n + 1)) ∈ T₂ := (Finset.mem_filter.mp hT₂).2
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h1, h2]
      · intro j
        have := Finset.ext_iff.mp heq j
        simpa using this
    · intro S _
      refine ⟨insert 0 (liftSubset S),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      ext j; simp [liftSubset]
    · intro T hT
      have h0 : (0 : Fin (n + 1)) ∈ T := (Finset.mem_filter.mp hT).2
      have hTeq : T = insert 0 (liftSubset (T.preimage Fin.succ (Fin.succ_injective n).injOn)) := by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; simp [liftSubset]
      dsimp only [B]
      by_cases hd : d = 0
      · subst hd
        have hgt : 0 < T.card := Finset.card_pos.mpr ⟨0, h0⟩
        rw [p.deg_le T hgt]; simp
      · simp only [hd, ↓reduceIte]
        conv_lhs => rw [hTeq]
        rw [chi_insert_zero_liftSubset_cons]
        ring
  rw [hsum0, hsum1]

/-- **Bonami's `(2, 4)`-Hypercontractivity Lemma for Degree-`d` Multilinear Polynomials:**
For every `p : MultilinearPoly n d`, `𝔼_U[p(x)^4] ≤ 9^d · (𝔼_U[p(x)^2])^2`. -/
theorem bonami_fourth_moment_le {n d : Nat} (p : MultilinearPoly n d) :
    expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 4) ≤
      (9 : ℝ) ^ d * (expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 2)) ^ 2 := by
  induction n generalizing d with
  | zero =>
      have hconst : ∀ x : Fin 0 → Bool, p.eval x = p.coeff ∅ := by
        intro x
        unfold MultilinearPoly.eval
        rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
        · simp
        · intro S _ hne
          exfalso
          obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact Fin.elim0 i
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hconst, expectR_const]
      have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hc : (p.coeff ∅) ^ 4 = ((p.coeff ∅) ^ 2) ^ 2 := by ring
      rw [hc]
      nlinarith [sq_nonneg ((p.coeff ∅) ^ 2)]
  | succ n ih =>
      obtain ⟨A, B, hB0, hsplit⟩ := multilinearPoly_split_head p
      have h2 : expectR (unifDist (Fin (n + 1) → Bool)) (fun x => (p.eval x) ^ 2) =
          expectR (unifDist (Fin n → Bool)) (fun x => (A.eval x) ^ 2) +
            expectR (unifDist (Fin n → Bool)) (fun x => (B.eval x) ^ 2) := by
        rw [expectR_unif_split_head]
        simp_rw [hsplit]
        have hpos : ∀ x, (A.eval x + pm true * B.eval x) ^ 2 =
            (A.eval x) ^ 2 + 2 * A.eval x * B.eval x + (B.eval x) ^ 2 := fun x => by
          norm_num [pm]; ring
        have hneg : ∀ x, (A.eval x + pm false * B.eval x) ^ 2 =
            (A.eval x) ^ 2 - 2 * A.eval x * B.eval x + (B.eval x) ^ 2 := fun x => by
          norm_num [pm]; ring
        simp_rw [hpos, hneg, expectR_add, expectR_sub]
        ring
      have h4 : expectR (unifDist (Fin (n + 1) → Bool)) (fun x => (p.eval x) ^ 4) =
          expectR (unifDist (Fin n → Bool)) (fun x => (A.eval x) ^ 4) +
            6 * expectR (unifDist (Fin n → Bool)) (fun x => (A.eval x) ^ 2 * (B.eval x) ^ 2) +
            expectR (unifDist (Fin n → Bool)) (fun x => (B.eval x) ^ 4) := by
        rw [expectR_unif_split_head, ← expectR_add, div_eq_inv_mul, ← expectR_const_mul]
        have hcomb : ∀ x, (2 : ℝ)⁻¹ * ((p.eval (Fin.cons true x)) ^ 4 +
            (p.eval (Fin.cons false x)) ^ 4) =
            (A.eval x) ^ 4 + 6 * ((A.eval x) ^ 2 * (B.eval x) ^ 2) + (B.eval x) ^ 4 := fun x => by
          rw [hsplit true x, hsplit false x]
          norm_num [pm]; ring
        simp_rw [hcomb, expectR_add, expectR_const_mul]
      rw [h2, h4]
      set a2 := expectR (unifDist (Fin n → Bool)) (fun x => (A.eval x) ^ 2)
      set b2 := expectR (unifDist (Fin n → Bool)) (fun x => (B.eval x) ^ 2)
      set a4 := expectR (unifDist (Fin n → Bool)) (fun x => (A.eval x) ^ 4)
      set b4 := expectR (unifDist (Fin n → Bool)) (fun x => (B.eval x) ^ 4)
      set ab := expectR (unifDist (Fin n → Bool)) (fun x => (A.eval x) ^ 2 * (B.eval x) ^ 2)
      have ha2 : 0 ≤ a2 := expectR_nonneg _ fun _ => sq_nonneg _
      have hb2 : 0 ≤ b2 := expectR_nonneg _ fun _ => sq_nonneg _
      have hab : 0 ≤ ab := expectR_nonneg _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hA : a4 ≤ (9 : ℝ) ^ d * a2 ^ 2 := ih A
      by_cases hd : d = 0
      · have hBz : ∀ x, B.eval x = 0 := hB0 hd
        have hb2z : b2 = 0 := by simp [b2, hBz]
        have hb4z : b4 = 0 := by simp [b4, hBz]
        have habz : ab = 0 := by simp [ab, hBz]
        rw [hb2z, hb4z, habz]
        linarith
      · have hB : b4 ≤ (9 : ℝ) ^ (d - 1) * b2 ^ 2 := ih B
        have hcs : ab ^ 2 ≤ a4 * b4 := by
          have h := expectR_mul_sq_le (unifDist (Fin n → Bool))
            (fun x => (A.eval x) ^ 2) (fun x => (B.eval x) ^ 2)
          have h4a : (fun x => ((A.eval x) ^ 2) ^ 2) = (fun x => (A.eval x) ^ 4) := by
            funext x; ring
          have h4b : (fun x => ((B.eval x) ^ 2) ^ 2) = (fun x => (B.eval x) ^ 4) := by
            funext x; ring
          rw [h4a, h4b] at h
          exact h
        have h9d : (9 : ℝ) ^ d = 9 * (9 : ℝ) ^ (d - 1) := by
          cases d with
          | zero => exact absurd rfl hd
          | succ d' => simp [pow_succ, mul_comm]
        have hprod : a4 * b4 ≤ (3 * (9 : ℝ) ^ (d - 1) * a2 * b2) ^ 2 := by
          have ha4_nn : 0 ≤ a4 := expectR_nonneg _ fun x => by positivity
          have hb4_nn : 0 ≤ b4 := expectR_nonneg _ fun x => by positivity
          calc
            a4 * b4 ≤ ((9 : ℝ) ^ d * a2 ^ 2) * ((9 : ℝ) ^ (d - 1) * b2 ^ 2) :=
              mul_le_mul hA hB hb4_nn (by positivity)
            _ = (3 * (9 : ℝ) ^ (d - 1) * a2 * b2) ^ 2 := by rw [h9d]; ring
        have hab_le : ab ≤ 3 * (9 : ℝ) ^ (d - 1) * a2 * b2 := by
          have hsq : ab ^ 2 ≤ (3 * (9 : ℝ) ^ (d - 1) * a2 * b2) ^ 2 := le_trans hcs hprod
          have hrhs_nn : 0 ≤ 3 * (9 : ℝ) ^ (d - 1) * a2 * b2 := by positivity
          nlinarith
        have h9_pos : (0 : ℝ) ≤ (9 : ℝ) ^ (d - 1) := by positivity
        nlinarith [hA, hB, hab_le, h9d, sq_nonneg b2]

/-- A degree-`d` polynomial threshold function `f(x) = [p(x) ≥ θ]` on `{-1, +1}^n`. -/
structure PTF (n d : Nat) where
  -- Underlying multilinear polynomial of degree at most `d`.
  p : MultilinearPoly n d
  -- Real threshold `θ`.
  θ : ℝ

/-- Evaluates a `PTF n d` on `x : Fin n → Bool` (`true` iff `θ ≤ p.eval x`). -/
noncomputable def PTF.eval {n d : Nat} (f : PTF n d) (x : Fin n → Bool) : Bool :=
  letI := Classical.dec (f.θ ≤ f.p.eval x)
  decide (f.θ ≤ f.p.eval x)

/-- A linear threshold function (halfspace) `h(x) = [∑_i w_i x_i ≥ θ]` on `{-1, +1}^n`. -/
structure Halfspace (n : Nat) where
  -- Real coordinate weights `w_i`.
  w : Fin n → ℝ
  -- Real threshold `θ`.
  θ : ℝ

/-- Linear form `L_w(x) = ∑_{i : Fin n} w_i * pm (x i)` of a halfspace. -/
def Halfspace.linForm {n : Nat} (h : Halfspace n) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, h.w i * pm (x i)

/-- Squared `L2` norm `∑_i w_i^2` of a halfspace's weight vector. -/
def Halfspace.sqNorm {n : Nat} (h : Halfspace n) : ℝ :=
  ∑ i : Fin n, (h.w i) ^ 2

/-- Evaluates a halfspace on `x : Fin n → Bool` (`true` iff `θ ≤ ∑ w_i pm(x_i)`). -/
noncomputable def Halfspace.eval {n : Nat} (h : Halfspace n) (x : Fin n → Bool) : Bool :=
  letI := Classical.dec (h.θ ≤ h.linForm x)
  decide (h.θ ≤ h.linForm x)

/-- A halfspace is `τ`-regular if every squared weight satisfies `w_i^2 ≤ τ^2 * ∑_j w_j^2`. -/
def IsRegularHalfspace {n : Nat} (h : Halfspace n) (τ : ℝ) : Prop :=
  ∀ i : Fin n, (h.w i) ^ 2 ≤ τ ^ 2 * h.sqNorm

/-- Canonical embedding of a `Halfspace n` into a degree-`1` `PTF n 1`. -/
noncomputable def Halfspace.toPTF {n : Nat} (h : Halfspace n) : PTF n 1 where
  p :=
    { coeff := fun S =>
        if hcard : S.card = 1 then
          h.w (Finset.card_eq_one.mp hcard).choose
        else 0
      deg_le := fun S hS => by
        have hne : S.card ≠ 1 := by omega
        simp [hne] }
  θ := h.θ

/-- The degree-`1` polynomial of `h.toPTF` evaluates identically to `h.linForm`. -/
theorem Halfspace.toPTF_eval {n : Nat} (h : Halfspace n) (x : Fin n → Bool) :
    h.toPTF.p.eval x = h.linForm x := by
  unfold MultilinearPoly.eval Halfspace.toPTF Halfspace.linForm
  dsimp only
  have hsingle : ∀ i : Fin n,
      (if hcard : ({i} : Finset (Fin n)).card = 1 then
        h.w (Finset.card_eq_one.mp hcard).choose else 0) = h.w i := by
    intro i
    have hc : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    simp only [hc, ↓reduceDIte]
    have hspec := (Finset.card_eq_one.mp hc).choose_spec
    exact congrArg h.w (Finset.singleton_injective hspec).symm
  have hfilter :
      ∑ S : Finset (Fin n),
          (if hcard : S.card = 1 then h.w (Finset.card_eq_one.mp hcard).choose else 0) * chi S x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
          (if hcard : S.card = 1 then h.w (Finset.card_eq_one.mp hcard).choose else 0) * chi S x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
    have hne : S.card ≠ 1 := by simpa using hnot
    simp [hne]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin n)))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩)
    (fun _ _ _ _ heq => Finset.singleton_injective heq)
    (fun S hS => by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, rfl⟩)
    (fun i _ => by rw [hsingle i, chi_singleton])

/-- `h.toPTF` computes the exact same Boolean function as `h`. -/
theorem Halfspace.toPTF_eval_bool {n : Nat} (h : Halfspace n) (x : Fin n → Bool) :
    h.toPTF.eval x = h.eval x := by
  unfold PTF.eval Halfspace.eval
  rw [h.toPTF_eval]
  rfl

/-- Variance of `h.toPTF.p` equals `h.sqNorm = ∑_i w_i^2`. -/
theorem Halfspace.toPTF_variance {n : Nat} (h : Halfspace n) :
    h.toPTF.p.variance = h.sqNorm := by
  rw [← h.toPTF.p.expectR_unif_variance]
  have hmean : h.toPTF.p.mean = 0 := by
    unfold MultilinearPoly.mean Halfspace.toPTF
    simp
  rw [hmean]
  simp_rw [sub_zero, h.toPTF_eval]
  unfold Halfspace.linForm Halfspace.sqNorm
  have hexp : ∀ x : Fin n → Bool,
      (∑ i : Fin n, h.w i * pm (x i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (h.w i * h.w j) * (chi {i} x * chi {j} x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [chi_singleton]; ring
  simp_rw [hexp]
  rw [expectR_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expectR_sum]
  simp_rw [expectR_const_mul, expectR_unif_chi_mul]
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hne
    have hs : ({i} : Finset (Fin n)) ≠ {j} := fun h => hne (Finset.singleton_injective h).symm
    simp [hs]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Influence of coordinate `i` on `h.toPTF.p` equals `(h.w i)^2`. -/
theorem Halfspace.toPTF_influence {n : Nat} (h : Halfspace n) (i : Fin n) :
    h.toPTF.p.influence i = (h.w i) ^ 2 := by
  unfold MultilinearPoly.influence Halfspace.toPTF
  dsimp only
  rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
  · have hc : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    simp only [Finset.mem_singleton_self, ↓reduceIte, hc, ↓reduceDIte]
    have hi : i = (Finset.card_eq_one.mp hc).choose :=
      Finset.singleton_injective (Finset.card_eq_one.mp hc).choose_spec
    rw [← hi]
  · intro S _ hne
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      by_cases hc : S.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc
        have hji : i = j := Finset.mem_singleton.mp hiS
        exact absurd (by rw [hji]) hne
      · simp [hc]
    · simp [hiS]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `IsRegularHalfspace h τ` coincides with `IsRegularPoly h.toPTF.p τ`. -/
theorem isRegularHalfspace_iff {n : Nat} (h : Halfspace n) (τ : ℝ) :
    IsRegularHalfspace h τ ↔ IsRegularPoly h.toPTF.p τ := by
  unfold IsRegularHalfspace IsRegularPoly
  simp_rw [h.toPTF_influence, h.toPTF_variance]

/-- Exact second moment of a linear form `∑ w_i pm(x_i)` under `unifDist`. -/
theorem expectR_unif_linForm_sq {n : Nat} (w : Fin n → ℝ) :
    expectR (unifDist (Fin n → Bool)) (fun x => (∑ i : Fin n, w i * pm (x i)) ^ 2) =
      ∑ i : Fin n, (w i) ^ 2 := by
  let h : Halfspace n := ⟨w, 0⟩
  have hv := h.toPTF_variance
  rw [← h.toPTF.p.expectR_unif_variance] at hv
  have hm : h.toPTF.p.mean = 0 := by simp [MultilinearPoly.mean, Halfspace.toPTF]
  rw [hm] at hv
  simpa [Halfspace.linForm, Halfspace.sqNorm, h.toPTF_eval, h] using hv

/-- Exact 4th-moment bound for any linear form under `unifDist`:
`𝔼_U[(∑ w_i x_i)^4] ≤ 3 · (∑ w_i^2)^2`. -/
theorem expectR_unif_linForm_pow_four_le {n : Nat} (w : Fin n → ℝ) :
    expectR (unifDist (Fin n → Bool)) (fun x => (∑ i : Fin n, w i * pm (x i)) ^ 4) ≤
      3 * (∑ i : Fin n, (w i) ^ 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [expectR_unif_split_head, ← expectR_add, div_eq_inv_mul, ← expectR_const_mul]
      let w' : Fin n → ℝ := fun i => w i.succ
      have hsplit : ∀ (b : Bool) (x : Fin n → Bool),
          (∑ i : Fin (n + 1), w i * pm ((Fin.cons b x : Fin (n + 1) → Bool) i)) =
            w 0 * pm b + ∑ i : Fin n, w' i * pm (x i) := by
        intro b x
        rw [Fin.sum_univ_succ]
        rfl
      set L : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, w' i * pm (x i)
      have hcomb : ∀ x : Fin n → Bool,
          (2 : ℝ)⁻¹ * ((∑ i : Fin (n + 1), w i * pm ((Fin.cons true x : Fin (n + 1) → Bool) i)) ^ 4 +
            (∑ i : Fin (n + 1), w i * pm ((Fin.cons false x : Fin (n + 1) → Bool) i)) ^ 4) =
          (w 0) ^ 4 + 6 * (w 0) ^ 2 * (L x) ^ 2 + (L x) ^ 4 := fun x => by
        have hpmT : pm true = 1 := rfl
        have hpmF : pm false = -1 := rfl
        rw [hsplit true x, hsplit false x, hpmT, hpmF]
        dsimp only [L]
        ring
      simp_rw [hcomb, expectR_add, expectR_const, expectR_const_mul]
      have h2 : expectR (unifDist (Fin n → Bool)) (fun x => (L x) ^ 2) =
          ∑ i : Fin n, (w' i) ^ 2 := expectR_unif_linForm_sq w'
      have h4 : expectR (unifDist (Fin n → Bool)) (fun x => (L x) ^ 4) ≤
          3 * (∑ i : Fin n, (w' i) ^ 2) ^ 2 := ih w'
      have hsum : (∑ i : Fin (n + 1), (w i) ^ 2) = (w 0) ^ 2 + ∑ i : Fin n, (w' i) ^ 2 :=
        Fin.sum_univ_succ _
      rw [hsum, h2]
      have h0 : 0 ≤ (w 0) ^ 4 := by positivity
      linarith

end MultilinearPolynomials

/-! ## Section 3: `k`-Wise Independence, Moment Matching, & Independent Bucket Products -/

section KWiseIndependence

/-- A distribution `D` on `Fin n → Bool` is `k`-wise independent if every subset `S` of size
at most `k` has the exact uniform marginal distribution. -/
def KWiseIndep {n : Nat} (D : FinDist (Fin n → Bool)) (k : Nat) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ k → ∀ (a : Fin n → Bool),
    probEvent D (fun x => decide (∀ i ∈ S, x i = a i)) = (1 : ℚ) / (2 : ℚ) ^ S.card

/-- The uniform distribution on `Fin n → Bool` is `k`-wise independent for every `k`. -/
theorem kWiseIndep_unif (n k : Nat) : KWiseIndep (unifDist (Fin n → Bool)) k := by
  intro S _ a
  unfold probEvent unifDist
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let rest := Finset.univ \ S
  let e : (rest → Bool) ≃ {x : Fin n → Bool // ∀ i ∈ S, x i = a i} :=
    { toFun := fun g =>
        ⟨fun i => if hi : i ∈ S then a i else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩,
         fun i hi => by simp [hi]⟩
      invFun := fun x j => x.1 j.1
      left_inv := fun g => by
        funext j
        have hj : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [hj]
      right_inv := fun x => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi, x.2 i hi]
        · simp [hi] }
  have hcard_filt :
      (Finset.univ.filter (fun x : Fin n → Bool => decide (∀ i ∈ S, x i = a i) = true)).card =
        2 ^ (n - S.card) := by
    have h1 :
        (Finset.univ.filter (fun x : Fin n → Bool => decide (∀ i ∈ S, x i = a i) = true)).card =
          Fintype.card {x : Fin n → Bool // ∀ i ∈ S, x i = a i} := by
      rw [Fintype.card_subtype]
      congr 1
      ext x; simp
    rw [h1, ← Fintype.card_congr e, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hs : rest.card = n - S.card := by
      simp [rest, Finset.card_sdiff, Finset.subset_univ]
    rw [hs]
  rw [hcard_filt, Fintype.card_pi]
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - S.card) * (2 : ℚ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have h2ne : (2 : ℚ) ^ S.card ≠ 0 := by positivity
  have h2n_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
  push_cast
  rw [hpow]
  field_simp

/-- Monotonicity of `k`-wise independence in `k`. -/
theorem kWiseIndep_mono {n k₁ k₂ : Nat} {D : FinDist (Fin n → Bool)}
    (h : KWiseIndep D k₂) (hle : k₁ ≤ k₂) : KWiseIndep D k₁ :=
  fun S hS a => h S (le_trans hS hle) a

/-- Any function depending only on coordinates in `S` (`|S| ≤ k`) has the exact same expectation
under any `k`-wise independent distribution `D` as under `unifDist (Fin n → Bool)`. -/
theorem kWiseIndep_expectR_of_depends_on {n k : Nat} {D : FinDist (Fin n → Bool)}
    (hD : KWiseIndep D k) {S : Finset (Fin n)} (hS : S.card ≤ k)
    (f : (Fin n → Bool) → ℝ)
    (hdep : ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y) :
    expectR D f = expectR (unifDist (Fin n → Bool)) f := by
  let extA : (S → Bool) → (Fin n → Bool) := fun a i => if hi : i ∈ S then a ⟨i, hi⟩ else false
  have hpart : ∀ (Q : FinDist (Fin n → Bool)), KWiseIndep Q k →
      expectR Q f = ((2 : ℝ) ^ S.card)⁻¹ * ∑ a : S → Bool, f (extA a) := by
    intro Q hQ
    unfold expectR
    have hfib : ∑ x : Fin n → Bool, (Q.p x : ℝ) * f x =
        ∑ a : S → Bool, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
          ∀ i ∈ S, x i = extA a i), (Q.p x : ℝ) * f x := by
      have hmap : ∀ x : Fin n → Bool, ∃! a : S → Bool, ∀ i ∈ S, x i = extA a i := by
        intro x
        refine ⟨fun i => x i.1, fun i hi => by simp [extA, hi], fun a ha => ?_⟩
        funext ⟨i, hi⟩
        have := ha i hi
        simpa [extA, hi] using this.symm
      rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n → Bool)))
        (g := fun x (i : S) => x i.1)]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx i hi
        have := congrFun hx ⟨i, hi⟩
        simpa [extA, hi] using this
      · intro hx
        funext ⟨i, hi⟩
        simpa [extA, hi] using hx i hi
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = extA a i),
        (Q.p x : ℝ) * f x = (Q.p x : ℝ) * f (extA a) := by
      intro x hx
      rw [hdep x (extA a) (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    have hprob : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = extA a i),
        (Q.p x : ℝ)) = ((2 : ℝ) ^ S.card)⁻¹ := by
      have hq := hQ S hS (extA a)
      have hqr : (probEvent Q (fun x => decide (∀ i ∈ S, x i = extA a i)) : ℝ) =
          ((2 : ℝ) ^ S.card)⁻¹ := by
        rw [hq]
        push_cast
        ring
      rw [← hqr]
      unfold probEvent
      push_cast
      have hite : ∀ x : Fin n → Bool,
          ((if decide (∀ i ∈ S, x i = extA a i) = true then Q.p x else 0 : ℚ) : ℝ) =
            if (∀ i ∈ S, x i = extA a i) then (Q.p x : ℝ) else 0 := fun x => by
        by_cases hx : ∀ i ∈ S, x i = extA a i
        · rw [decide_eq_true hx, ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd hx h)]
        · rw [decide_eq_false hx, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true),
            ite_eq_right_iff.mpr (fun h => absurd h hx), Rat.cast_zero]
      simp_rw [hite, ← Finset.sum_filter]
    rw [hprob]
  rw [hpart D hD, hpart (unifDist (Fin n → Bool)) (kWiseIndep_unif n k)]

/-- Under any `k`-wise independent distribution `D`, every Walsh character `χ_S` with `|S| ≤ k`
has exact uniform expectation (`1` if `S = ∅`, else `0`). -/
theorem kWiseIndep_expectR_chi {n k : Nat} {D : FinDist (Fin n → Bool)}
    (hD : KWiseIndep D k) {S : Finset (Fin n)} (hS : S.card ≤ k) :
    expectR D (chi S) = if S = ∅ then 1 else 0 := by
  rw [kWiseIndep_expectR_of_depends_on hD hS (chi S) (fun x y hxy => by
    unfold chi
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i hi])]
  exact expectR_unif_chi S

/-- Exact `r`-th moment matching for any degree-`≤ d` multilinear polynomial under `(r * d)`-wise
independence. -/
theorem kWiseIndep_poly_moment_eq {n d r k : Nat} {D : FinDist (Fin n → Bool)}
    (hD : KWiseIndep D k) (hrd : r * d ≤ k) (p : MultilinearPoly n d) :
    expectR D (fun x => (p.eval x) ^ r) =
      expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ r) := by
  have hpow : ∀ x : Fin n → Bool,
      (p.eval x) ^ r =
        ∑ τ : Fin r → Finset (Fin n),
          (∏ j : Fin r, p.coeff (τ j)) * (∏ j : Fin r, chi (τ j) x) := by
    intro x
    unfold MultilinearPoly.eval
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hpow]
  rw [expectR_sum, expectR_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [expectR_const_mul, expectR_const_mul]
  by_cases hall : ∀ j : Fin r, (τ j).card ≤ d
  · congr 1
    let U : Finset (Fin n) := Finset.univ.biUnion τ
    have hU : U.card ≤ k := by
      calc
        U.card ≤ ∑ j : Fin r, (τ j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin r, d := Finset.sum_le_sum fun j _ => hall j
        _ = r * d := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ k := hrd
    exact kWiseIndep_expectR_of_depends_on hD hU (fun x => ∏ j : Fin r, chi (τ j) x)
      (fun x y hxy => Finset.prod_congr rfl fun j _ =>
        Finset.prod_congr rfl fun i hi => by
          rw [hxy i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)])
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hz : (∏ j : Fin r, p.coeff (τ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (p.deg_le (τ j₀) hj₀)
    simp [hz]

/-- Exact `r`-th moment matching for linear forms under `r`-wise independence. -/
theorem kWiseIndep_linForm_moment_eq {n r k : Nat} {D : FinDist (Fin n → Bool)}
    (hD : KWiseIndep D k) (hr : r ≤ k) (w : Fin n → ℝ) :
    expectR D (fun x => (∑ i : Fin n, w i * pm (x i)) ^ r) =
      expectR (unifDist (Fin n → Bool)) (fun x => (∑ i : Fin n, w i * pm (x i)) ^ r) := by
  let h : Halfspace n := ⟨w, 0⟩
  have h1 := kWiseIndep_poly_moment_eq (r := r) hD (by simpa using hr) h.toPTF.p
  simpa [h.toPTF_eval, Halfspace.linForm, h] using h1

/-- Independent finite product distribution `∏_{b : Fin L} D b` on `Fin L → α`. -/
def piDist {L : Nat} {α : Type} [Fintype α] (D : Fin L → FinDist α) : FinDist (Fin L → α) where
  p xs := ∏ b : Fin L, (D b).p (xs b)
  nonneg xs := Finset.prod_nonneg fun b _ => (D b).nonneg (xs b)
  sum_one := by
    have h := (Fintype.prod_sum (fun b (x : α) => (D b).p x)).symm
    simpa [fun b => (D b).sum_one] using h

/-- `piDist` of identical `unifDist α` copies equals `unifDist (Fin L → α)`. -/
theorem piDist_unif (L : Nat) (α : Type) [Fintype α] [Nonempty α] :
    piDist (fun _ : Fin L => unifDist α) = unifDist (Fin L → α) := by
  ext xs
  simp [piDist, unifDist, Fintype.card_pi, Finset.prod_const]

/-- Isolating coordinate `b₀ : Fin L` in `expectR (piDist D)` via Fubini factorization. -/
theorem expectR_piDist_split_coord {L : Nat} {α : Type} [Fintype α]
    (D : Fin L → FinDist α) (b₀ : Fin L) (f : (Fin L → α) → ℝ) :
    expectR (piDist D) f =
      expectR (piDist D) (fun xs => expectR (D b₀) (fun y => f (Function.update xs b₀ y))) := by
  unfold expectR piDist
  dsimp only
  let e : (α × ({b : Fin L // b ≠ b₀} → α)) ≃ (Fin L → α) :=
    { toFun := fun ⟨y, rest⟩ b => if hb : b = b₀ then y else rest ⟨b, hb⟩
      invFun := fun xs => (xs b₀, fun b => xs b.1)
      left_inv := fun ⟨y, rest⟩ => by
        ext
        · simp
        · rename_i b; simp [b.2]
      right_inv := fun xs => by
        funext b
        by_cases hb : b = b₀
        · subst hb; simp
        · simp [hb] }
  have hprod_split : ∀ (y : α) (rest : {b : Fin L // b ≠ b₀} → α),
      (∏ b : Fin L, ((D b).p (e (y, rest) b) : ℝ)) =
        ((D b₀).p y : ℝ) * ∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (y, rest) b) : ℝ) := by
    intro y rest
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
    simp [e]
  have hrest_indep : ∀ (y₁ y₂ : α) (rest : {b : Fin L // b ≠ b₀} → α),
      (∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (y₁, rest) b) : ℝ)) =
        ∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (y₂, rest) b) : ℝ) := by
    intro y₁ y₂ rest
    refine Finset.prod_congr rfl fun b hb => ?_
    simp [e, Finset.ne_of_mem_erase hb]
  have hupd_e : ∀ (y₁ y₂ : α) (rest : {b : Fin L // b ≠ b₀} → α),
      Function.update (e (y₁, rest)) b₀ y₂ = e (y₂, rest) := by
    intro y₁ y₂ rest
    funext b
    by_cases hb : b = b₀
    · subst hb; simp [e]
    · simp [e, hb]
  have hcast : ∀ xs : Fin L → α,
      ((∏ b : Fin L, (D b).p (xs b) : ℚ) : ℝ) = ∏ b : Fin L, ((D b).p (xs b) : ℝ) := by
    intro xs; push_cast; rfl
  simp_rw [hcast]
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rest _ => ?_
  calc
    ∑ y : α, (∏ b : Fin L, ((D b).p (e (y, rest) b) : ℝ)) * f (e (y, rest))
        = (∑ y₁ : α, ((D b₀).p y₁ : ℝ)) *
            ∑ y₂ : α, ((D b₀).p y₂ : ℝ) *
              (∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (y₂, rest) b) : ℝ)) * f (e (y₂, rest)) := by
          rw [dist_sum_one_real, one_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hprod_split y rest]
    _ = ∑ y₁ : α, (∏ b : Fin L, ((D b).p (e (y₁, rest) b) : ℝ)) *
          ∑ y₂ : α, ((D b₀).p y₂ : ℝ) * f (Function.update (e (y₁, rest)) b₀ y₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [hprod_split y₁ rest, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [hupd_e y₁ y₂ rest, hrest_indep y₂ y₁ rest]
          ring

/-- Combines `L` bucket assignments `xs : Fin L → Fin n → Bool` along a bucket hash
`h : Fin n → Fin L`. -/
def combineBuckets {n L : Nat} (h : Fin n → Fin L)
    (xs : Fin L → Fin n → Bool) : Fin n → Bool :=
  fun i => xs (h i) i

/-- Distribution on `Fin n → Bool` produced by sampling `L` independent bucket distributions
`buckets b` and reading coordinate `i` from bucket `h i`. -/
def blockDist {n L : Nat} (h : Fin n → Fin L)
    (buckets : Fin L → FinDist (Fin n → Bool)) : FinDist (Fin n → Bool) :=
  mapDist (combineBuckets h) (piDist buckets)

/-- When every bucket is `unifDist (Fin n → Bool)`, `blockDist h` is exact `unifDist`. -/
theorem blockDist_unif {n L : Nat} (h : Fin n → Fin L) :
    blockDist h (fun _ => unifDist (Fin n → Bool)) = unifDist (Fin n → Bool) := by
  ext y
  unfold blockDist mapDist
  rw [piDist_unif]
  dsimp only [unifDist]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let fiber := Finset.univ.filter (fun xs : Fin L → Fin n → Bool => combineBuckets h xs = y)
  let nonDiag := {p : Fin L × Fin n // h p.2 ≠ p.1}
  let e : (nonDiag → Bool) ≃ {xs : Fin L → Fin n → Bool // combineBuckets h xs = y} :=
    { toFun := fun g =>
        ⟨fun b i => if hb : h i = b then y i else g ⟨(b, i), hb⟩,
         by funext i; simp [combineBuckets]⟩
      invFun := fun xs p => xs.1 p.1.1 p.1.2
      left_inv := fun g => by
        funext p
        simp [p.2]
      right_inv := fun xs => by
        ext b i
        by_cases hb : h i = b
        · subst hb
          simpa [combineBuckets] using (congrFun xs.2 i).symm
        · simp [hb] }
  have hcard_fiber : fiber.card = 2 ^ (Fintype.card nonDiag) := by
    have h1 : fiber.card = Fintype.card {xs : Fin L → Fin n → Bool // combineBuckets h xs = y} :=
      (Fintype.card_subtype _).symm
    rw [h1, ← Fintype.card_congr e, Fintype.card_pi]
    simp
  have hcard_total : Fintype.card nonDiag + n = L * n := by
    have hsum := Fintype.card_subtype_compl (p := fun p : Fin L × Fin n => h p.2 = p.1)
    have hdiag : Fintype.card {p : Fin L × Fin n // h p.2 = p.1} = n := by
      let ed : Fin n ≃ {p : Fin L × Fin n // h p.2 = p.1} :=
        { toFun := fun i => ⟨(h i, i), rfl⟩
          invFun := fun p => p.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨b, i⟩, hb⟩ => by
            apply Subtype.ext; dsimp only at hb ⊢; exact Prod.ext hb rfl }
      rw [← Fintype.card_congr ed, Fintype.card_fin]
    have htot : Fintype.card (Fin L × Fin n) = L * n := by simp
    have hsum2 : Fintype.card nonDiag = Fintype.card (Fin L × Fin n) -
        Fintype.card {p : Fin L × Fin n // h p.2 = p.1} := hsum
    have hle : Fintype.card {p : Fin L × Fin n // h p.2 = p.1} ≤ Fintype.card (Fin L × Fin n) :=
      Fintype.card_subtype_le _
    omega
  rw [hcard_fiber]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  have hpow : (2 : ℚ) ^ (L * n) = (2 : ℚ) ^ (Fintype.card nonDiag) * (2 : ℚ) ^ n := by
    rw [← pow_add, hcard_total]
  have hne1 : (2 : ℚ) ^ (Fintype.card nonDiag) ≠ 0 := by positivity
  have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  push_cast
  rw [Nat.mul_comm n L, hpow]
  field_simp

/-- If every bucket distribution `buckets b` is `k`-wise independent, then `blockDist h buckets`
is `k`-wise independent. -/
theorem kWiseIndep_blockDist {n L k : Nat} (h : Fin n → Fin L)
    (buckets : Fin L → FinDist (Fin n → Bool))
    (hb : ∀ b : Fin L, KWiseIndep (buckets b) k) :
    KWiseIndep (blockDist h buckets) k := by
  intro S hS a
  have hprob : probEvent (blockDist h buckets) (fun x => decide (∀ i ∈ S, x i = a i)) =
      ∏ b : Fin L, probEvent (buckets b)
        (fun x => decide (∀ i ∈ S.filter (fun i => h i = b), x i = a i)) := by
    have hr : (probEvent (blockDist h buckets) (fun x => decide (∀ i ∈ S, x i = a i)) : ℝ) =
        (∏ b : Fin L, probEvent (buckets b)
          (fun x => decide (∀ i ∈ S.filter (fun i => h i = b), x i = a i)) : ℝ) := by
      rw [← probEventR, probEventR_eq_expectR]
      unfold blockDist
      rw [expectR_mapDist]
      have hind : ∀ xs : Fin L → Fin n → Bool,
          (if decide (∀ i ∈ S, combineBuckets h xs i = a i) = true then (1 : ℝ) else 0) =
            ∏ b : Fin L,
              if decide (∀ i ∈ S.filter (fun i => h i = b), xs b i = a i) = true
              then (1 : ℝ) else 0 := by
        intro xs
        by_cases hall : ∀ i ∈ S, combineBuckets h xs i = a i
        · have hall_b : ∀ b : Fin L, ∀ i ∈ S.filter (fun i => h i = b), xs b i = a i := by
            intro b i hi
            have ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
            have h := hall i hiS
            unfold combineBuckets at h
            rwa [hib] at h
          simp only [decide_eq_true hall, ↓reduceIte]
          symm
          refine Finset.prod_eq_one fun b _ => ?_
          simp only [decide_eq_true (hall_b b), ↓reduceIte]
        · have hex : ∃ b : Fin L, ¬ ∀ i ∈ S.filter (fun i => h i = b), xs b i = a i := by
            push Not at hall
            obtain ⟨i, hiS, hne⟩ := hall
            refine ⟨h i, ?_⟩
            intro hall_b
            exact hne (hall_b i (Finset.mem_filter.mpr ⟨hiS, rfl⟩))
          obtain ⟨b₀, hb₀⟩ := hex
          simp only [decide_eq_false hall, Bool.false_eq_true, ↓reduceIte]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
          simp only [decide_eq_false hb₀, Bool.false_eq_true, ↓reduceIte]
      simp_rw [hind]
      unfold expectR piDist
      dsimp only
      have hprod_mul : ∀ xs : Fin L → Fin n → Bool,
          ((∏ b : Fin L, (buckets b).p (xs b) : ℚ) : ℝ) *
              (∏ b : Fin L, if decide (∀ i ∈ S.filter (fun i => h i = b), xs b i = a i) = true
                then (1 : ℝ) else 0) =
            ∏ b : Fin L,
              ((buckets b).p (xs b) : ℝ) *
                (if decide (∀ i ∈ S.filter (fun i => h i = b), xs b i = a i) = true
                  then (1 : ℝ) else 0) := by
        intro xs
        push_cast
        rw [Finset.prod_mul_distrib]
      simp_rw [hprod_mul]
      rw [← Fintype.prod_sum (fun b (x : Fin n → Bool) =>
        ((buckets b).p x : ℝ) *
          if decide (∀ i ∈ S.filter (fun i => h i = b), x i = a i) = true then (1 : ℝ) else 0)]
      refine Finset.prod_congr rfl fun b _ => ?_
      exact (probEventR_eq_expectR (buckets b) _).symm
    exact_mod_cast hr
  rw [hprob]
  have hfac : ∀ b : Fin L,
      probEvent (buckets b) (fun x => decide (∀ i ∈ S.filter (fun i => h i = b), x i = a i)) =
        (1 : ℚ) / (2 : ℚ) ^ (S.filter (fun i => h i = b)).card := by
    intro b
    exact hb b _ (le_trans (Finset.card_filter_le _ _) hS) a
  simp_rw [hfac, one_div]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_card : ∑ b : Fin L, (S.filter (fun i => h i = b)).card = S.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := h) (s := S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  rw [hsum_card]

end KWiseIndependence

/-! ## Section 4: Explicit `C^4` Septic Hermite Splines & 4th-Order Taylor Remainder Bound -/

section SmoothSplines

/-- **4th-Order Taylor Remainder Bound via Iterated Cauchy Mean-Value Theorem:**
If `f` has three successive everywhere-defined derivatives `f₁, f₂, f₃` and `f₃` is globally
`M`-Lipschitz (`|f₃ b - f₃ a| ≤ M * |b - a|`), then for all `x, h : ℝ`,
`|f(x + h) - (f x + f₁ x * h + f₂ x * h^2 / 2 + f₃ x * h^3 / 6)| ≤ M / 24 * h^4`. -/
theorem taylor3_bound_of_deriv3_lipschitz {f f₁ f₂ f₃ : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ t, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (hlip : ∀ a b, |f₃ b - f₃ a| ≤ M * |b - a|) (x h : ℝ) :
    |f (x + h) - (f x + f₁ x * h + f₂ x * h ^ 2 / 2 + f₃ x * h ^ 3 / 6)| ≤ M / 24 * h ^ 4 := by
  by_cases hh : h = 0
  · subst hh; simp
  have hcase : ∀ (u : ℝ), 0 < u →
      ∀ (g g₁ g₂ g₃ : ℝ → ℝ),
        (∀ t, HasDerivAt g (g₁ t) t) →
        (∀ t, HasDerivAt g₁ (g₂ t) t) →
        (∀ t, HasDerivAt g₂ (g₃ t) t) →
        (∀ a b, |g₃ b - g₃ a| ≤ M * |b - a|) →
        |g u - (g 0 + g₁ 0 * u + g₂ 0 * u ^ 2 / 2 + g₃ 0 * u ^ 3 / 6)| ≤ M / 24 * u ^ 4 := by
    intro u hu g g₁ g₂ g₃ hg hg₁ hg₂ hglip
    let R0 : ℝ → ℝ := fun t => g t - (g 0 + g₁ 0 * t + g₂ 0 * t ^ 2 / 2 + g₃ 0 * t ^ 3 / 6)
    let R1 : ℝ → ℝ := fun t => g₁ t - (g₁ 0 + g₂ 0 * t + g₃ 0 * t ^ 2 / 2)
    let R2 : ℝ → ℝ := fun t => g₂ t - (g₂ 0 + g₃ 0 * t)
    let R3 : ℝ → ℝ := fun t => g₃ t - g₃ 0
    have hR0 : ∀ t, HasDerivAt R0 (R1 t) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => g 0 + g₁ 0 * t + g₂ 0 * t ^ 2 / 2 + g₃ 0 * t ^ 3 / 6)
          (0 + g₁ 0 * 1 + g₂ 0 * (2 * t ^ (2 - 1)) / 2 + g₃ 0 * (3 * t ^ (3 - 1)) / 6) t := by
        refine ((((hasDerivAt_const t (g 0)).add ((hasDerivAt_id t).const_mul (g₁ 0))).add
          (((hasDerivAt_pow 2 t).const_mul (g₂ 0)).div_const 2)).add
          (((hasDerivAt_pow 3 t).const_mul (g₃ 0)).div_const 6))
      convert (hg t).sub h1 using 1
      dsimp only [R1]; ring
    have hR1 : ∀ t, HasDerivAt R1 (R2 t) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => g₁ 0 + g₂ 0 * t + g₃ 0 * t ^ 2 / 2)
          (0 + g₂ 0 * 1 + g₃ 0 * (2 * t ^ (2 - 1)) / 2) t := by
        refine (((hasDerivAt_const t (g₁ 0)).add ((hasDerivAt_id t).const_mul (g₂ 0))).add
          (((hasDerivAt_pow 2 t).const_mul (g₃ 0)).div_const 2))
      convert (hg₁ t).sub h1 using 1
      dsimp only [R2]; ring
    have hR2 : ∀ t, HasDerivAt R2 (R3 t) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => g₂ 0 + g₃ 0 * t) (0 + g₃ 0 * 1) t :=
        (hasDerivAt_const t (g₂ 0)).add ((hasDerivAt_id t).const_mul (g₃ 0))
      convert (hg₂ t).sub h1 using 1
      dsimp only [R3]; ring
    have hP4 : ∀ t, HasDerivAt (fun t : ℝ => t ^ 4 / 24) (t ^ 3 / 6) t := fun t => by
      convert ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
    have hP3 : ∀ t, HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := fun t => by
      convert ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
    have hP2 : ∀ t, HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := fun t => by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    obtain ⟨t₁, ht₁, heq₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R0 R1 hu
      (fun t _ => (hR0 t).continuousAt.continuousWithinAt)
      (fun t _ => hR0 t)
      (fun t : ℝ => t ^ 4 / 24) (fun t : ℝ => t ^ 3 / 6)
      (fun t _ => (hP4 t).continuousAt.continuousWithinAt)
      (fun t _ => hP4 t)
    have ht₁_pos : 0 < t₁ := ht₁.1
    obtain ⟨t₂, ht₂, heq₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R1 R2 ht₁_pos
      (fun t _ => (hR1 t).continuousAt.continuousWithinAt)
      (fun t _ => hR1 t)
      (fun t : ℝ => t ^ 3 / 6) (fun t : ℝ => t ^ 2 / 2)
      (fun t _ => (hP3 t).continuousAt.continuousWithinAt)
      (fun t _ => hP3 t)
    have ht₂_pos : 0 < t₂ := ht₂.1
    obtain ⟨t₃, ht₃, heq₃⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R2 R3 ht₂_pos
      (fun t _ => (hR2 t).continuousAt.continuousWithinAt)
      (fun t _ => hR2 t)
      (fun t : ℝ => t ^ 2 / 2) (fun t : ℝ => t)
      (fun t _ => (hP2 t).continuousAt.continuousWithinAt)
      (fun t _ => hP2 t)
    have ht₃_pos : 0 < t₃ := ht₃.1
    have hR0z : R0 0 = 0 := by simp [R0]
    have hR1z : R1 0 = 0 := by simp [R1]
    have hR2z : R2 0 = 0 := by simp [R2]
    simp only [hR0z, hR1z, hR2z, sub_zero, zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_div] at heq₁ heq₂ heq₃
    have hr3 : |R2 t₂| ≤ M * (t₂ ^ 2 / 2) := by
      have hlip3 : |R3 t₃| ≤ M * t₃ := by
        simpa [R3, sub_zero, abs_of_pos ht₃_pos] using hglip 0 t₃
      have hmul : |t₃ * R2 t₂| = |(t₂ ^ 2 / 2) * R3 t₃| := by
        rw [mul_comm t₃ (R2 t₂), ← heq₃]
      rw [abs_mul, abs_mul, abs_of_pos ht₃_pos, abs_of_pos (by positivity : 0 < t₂ ^ 2 / 2)] at hmul
      nlinarith
    have hr2 : |R1 t₁| ≤ M * (t₁ ^ 3 / 6) := by
      have hmul : |(t₂ ^ 2 / 2) * R1 t₁| = |(t₁ ^ 3 / 6) * R2 t₂| := by
        rw [mul_comm (t₂ ^ 2 / 2) (R1 t₁), ← heq₂]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t₂ ^ 2 / 2),
        abs_of_pos (by positivity : 0 < t₁ ^ 3 / 6)] at hmul
      have hbound : (t₂ ^ 2 / 2) * |R1 t₁| ≤ (t₂ ^ 2 / 2) * (M * (t₁ ^ 3 / 6)) := by
        rw [hmul]
        nlinarith [hr3, show (0 : ℝ) < t₁ ^ 3 / 6 by positivity]
      exact le_of_mul_le_mul_left hbound (by positivity : 0 < t₂ ^ 2 / 2)
    have hr1 : |R0 u| ≤ M * (u ^ 4 / 24) := by
      have hmul : |(t₁ ^ 3 / 6) * R0 u| = |(u ^ 4 / 24) * R1 t₁| := by
        rw [mul_comm (t₁ ^ 3 / 6) (R0 u), ← heq₁]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t₁ ^ 3 / 6),
        abs_of_pos (by positivity : 0 < u ^ 4 / 24)] at hmul
      have hbound : (t₁ ^ 3 / 6) * |R0 u| ≤ (t₁ ^ 3 / 6) * (M * (u ^ 4 / 24)) := by
        rw [hmul]
        nlinarith [hr2, show (0 : ℝ) < u ^ 4 / 24 by positivity]
      exact le_of_mul_le_mul_left hbound (by positivity : 0 < t₁ ^ 3 / 6)
    simpa [R0, mul_div_assoc', div_mul_eq_mul_div] using hr1
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · have hu : 0 < -h := neg_pos.mpr hlt
    have hsub_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x - s) (-1) t := fun t => by
      convert (hasDerivAt_const t x).sub (hasDerivAt_id' t) using 1; ring
    have hres := hcase (-h) hu
      (fun t => f (x - t)) (fun t => -f₁ (x - t)) (fun t => f₂ (x - t)) (fun t => -f₃ (x - t))
      (fun t => ((hf (x - t)).comp t (hsub_d t)).congr_deriv (by ring))
      (fun t => (((hf₁ (x - t)).comp t (hsub_d t)).neg).congr_deriv (by ring))
      (fun t => ((hf₂ (x - t)).comp t (hsub_d t)).congr_deriv (by ring))
      (fun a b => by
        have h1 := hlip (x - a) (x - b)
        have heq1 : |-f₃ (x - b) - -f₃ (x - a)| = |f₃ (x - b) - f₃ (x - a)| := by
          rw [show -f₃ (x - b) - -f₃ (x - a) = -(f₃ (x - b) - f₃ (x - a)) by ring, abs_neg]
        have heq2 : |(x - b) - (x - a)| = |b - a| := by
          rw [show (x - b) - (x - a) = -(b - a) by ring, abs_neg]
        rw [heq1, ← heq2]
        exact h1)
    convert hres using 1 <;> ring_nf
  · have hadd_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s) 1 t := fun t => by
      convert (hasDerivAt_const t x).add (hasDerivAt_id' t) using 1; ring
    have hres := hcase h hgt
      (fun t => f (x + t)) (fun t => f₁ (x + t)) (fun t => f₂ (x + t)) (fun t => f₃ (x + t))
      (fun t => ((hf (x + t)).comp t (hadd_d t)).congr_deriv (by ring))
      (fun t => ((hf₁ (x + t)).comp t (hadd_d t)).congr_deriv (by ring))
      (fun t => ((hf₂ (x + t)).comp t (hadd_d t)).congr_deriv (by ring))
      (fun a b => by
        have h1 := hlip (x + a) (x + b)
        have heq : (x + b) - (x + a) = b - a := by ring
        rwa [heq] at h1)
    simpa using hres

/-- Septic (`C^3`, piecewise degree-`7`, globally Lipschitz 3rd derivative) Hermite smoothstep
ramp on `[0, 1]`: `0` on `(-∞, 0]`, `35 t^4 - 84 t^5 + 70 t^6 - 20 t^7` on `(0, 1)`, `1` on
`[1, ∞)`. -/
noncomputable def septicRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7
  else 1

/-- First derivative `140 t^3 (1 - t)^3` of `septicRamp` on `[0, 1]` (`0` outside). -/
noncomputable def septicRamp1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then 140 * t ^ 3 * (1 - t) ^ 3
  else 0

/-- Second derivative `420 t^2 (1 - t)^2 (1 - 2t)` of `septicRamp` on `[0, 1]` (`0` outside). -/
noncomputable def septicRamp2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)
  else 0

/-- Third derivative `840 t (1 - t) (1 - 5t + 5t^2)` of `septicRamp` on `[0, 1]` (`0` outside). -/
noncomputable def septicRamp3 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)
  else 0

private theorem piecewise_hasDerivAt {p p' : ℝ → ℝ} {c0 c1 : ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (h0 : p 0 = c0) (h1 : p 1 = c1) (hd0 : p' 0 = 0) (hd1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (fun s => if s ≤ 0 then c0 else if s ≤ 1 then p s else c1)
      (if t ≤ 0 then 0 else if t ≤ 1 then p' t else 0) t := by
  let F : ℝ → ℝ := fun s => if s ≤ 0 then c0 else if s ≤ 1 then p s else c1
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · simp only [le_of_lt ht0, ↓reduceIte]
    have hev : F =ᶠ[nhds t] fun _ => c0 := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      simp [F, le_of_lt (Set.mem_Iio.mp hs)]
    exact (hasDerivAt_const t c0).congr_of_eventuallyEq hev
  · simp only [le_refl, ↓reduceIte]
    have hL : HasDerivWithinAt F 0 (Set.Iic 0) 0 := by
      have hev : F =ᶠ[nhdsWithin 0 (Set.Iic 0)] fun _ => c0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [F, Set.mem_Iic.mp hs]
      exact (hasDerivAt_const (0 : ℝ) c0).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp [F])
    have hR : HasDerivWithinAt F 0 (Set.Ici 0) 0 := by
      have hev : F =ᶠ[nhdsWithin 0 (Set.Ici 0)] p := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs0 hs1
        by_cases hsz : s ≤ 0
        · have hs_eq : s = 0 := le_antisymm hsz (Set.mem_Ici.mp hs0)
          subst hs_eq; simp [F, h0]
        · simp [F, hsz, le_of_lt (Set.mem_Iio.mp hs1)]
      have h0d := (hp 0).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [F, h0])
      rwa [hd0] at h0d
    exact hasDerivWithinAt_univ.mp ((Set.Iic_union_Ici (a := (0 : ℝ))) ▸ hL.union hR)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · simp only [not_le.mpr ht0, ↓reduceIte, le_of_lt ht1]
      have hev : F =ᶠ[nhds t] p := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        simp [F, not_le.mpr hs.1, le_of_lt hs.2]
      exact (hp t).congr_of_eventuallyEq hev
    · simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, le_refl]
      have hL : HasDerivWithinAt F (p' 1) (Set.Iic 1) 1 := by
        have hev : F =ᶠ[nhdsWithin 1 (Set.Iic 1)] p := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs1 hs0
          simp [F, not_le.mpr (Set.mem_Ioi.mp hs0), Set.mem_Iic.mp hs1]
        exact (hp 1).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [F])
      have hR : HasDerivWithinAt F (p' 1) (Set.Ici 1) 1 := by
        have hev : F =ᶠ[nhdsWithin 1 (Set.Ici 1)] fun _ => c1 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hs1 : s ≤ 1
          · have heq : s = 1 := le_antisymm hs1 (Set.mem_Ici.mp hs)
            subst heq; simp [F, h1]
          · simp [F, show ¬ s ≤ 0 by linarith [Set.mem_Ici.mp hs], hs1]
        rw [hd1]
        exact (hasDerivAt_const (1 : ℝ) c1).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [F, h1])
      exact hasDerivWithinAt_univ.mp ((Set.Iic_union_Ici (a := (1 : ℝ))) ▸ hL.union hR)
    · simp only [show ¬ t ≤ 0 by linarith, show ¬ t ≤ 1 by linarith, ↓reduceIte]
      have hev : F =ᶠ[nhds t] fun _ => c1 := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        simp [F, show ¬ s ≤ 0 by linarith [Set.mem_Ioi.mp hs], not_le.mpr (Set.mem_Ioi.mp hs)]
      exact (hasDerivAt_const t c1).congr_of_eventuallyEq hev

/-- `septicRamp` has derivative `septicRamp1` everywhere on `ℝ`. -/
theorem septicRamp_hasDerivAt (t : ℝ) : HasDerivAt septicRamp (septicRamp1 t) t := by
  refine piecewise_hasDerivAt (p := fun s => 35 * s ^ 4 - 84 * s ^ 5 + 70 * s ^ 6 - 20 * s ^ 7)
    (p' := fun s => 140 * s ^ 3 * (1 - s) ^ 3) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) t
  intro s
  have h := ((((hasDerivAt_pow 4 s).const_mul 35).sub ((hasDerivAt_pow 5 s).const_mul 84)).add
    ((hasDerivAt_pow 6 s).const_mul 70)).sub ((hasDerivAt_pow 7 s).const_mul 20)
  convert h using 1; ring

/-- `septicRamp1` has derivative `septicRamp2` everywhere on `ℝ`. -/
theorem septicRamp1_hasDerivAt (t : ℝ) : HasDerivAt septicRamp1 (septicRamp2 t) t := by
  refine piecewise_hasDerivAt (p := fun s => 140 * s ^ 3 * (1 - s) ^ 3)
    (p' := fun s => 420 * s ^ 2 * (1 - s) ^ 2 * (1 - 2 * s)) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t
  intro s
  have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have h := ((hasDerivAt_pow 3 s).const_mul 140).mul ((hasDerivAt_pow 3 (1 - s)).comp s hc)
  exact h.congr_deriv (by simp only [Function.comp_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]; ring)

/-- `septicRamp2` has derivative `septicRamp3` everywhere on `ℝ`. -/
theorem septicRamp2_hasDerivAt (t : ℝ) : HasDerivAt septicRamp2 (septicRamp3 t) t := by
  refine piecewise_hasDerivAt (p := fun s => 420 * s ^ 2 * (1 - s) ^ 2 * (1 - 2 * s))
    (p' := fun s => 840 * s * (1 - s) * (1 - 5 * s + 5 * s ^ 2)) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t
  intro s
  have hc1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hc2 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)
  have h := (((hasDerivAt_pow 2 s).const_mul 420).mul ((hasDerivAt_pow 2 (1 - s)).comp s hc1)).mul hc2
  exact h.congr_deriv (by simp only [Function.comp_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]; ring)

/-- `septicRamp` is monotone nondecreasing on `ℝ`. -/
theorem septicRamp_mono : Monotone septicRamp := by
  refine monotone_of_deriv_nonneg (fun t => (septicRamp_hasDerivAt t).differentiableAt) ?_
  intro t
  rw [(septicRamp_hasDerivAt t).deriv]
  unfold septicRamp1
  split_ifs with h0 h1
  · exact le_rfl
  · have ht0 : 0 ≤ t := le_of_not_ge h0
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr h1
    positivity
  · exact le_rfl

/-- `septicRamp` satisfies `0 ≤ septicRamp t ≤ 1` for all `t : ℝ`. -/
theorem septicRamp_bounds (t : ℝ) : 0 ≤ septicRamp t ∧ septicRamp t ≤ 1 := by
  have h0 : septicRamp 0 = 0 := by simp [septicRamp]
  have h1 : septicRamp 1 = 1 := by norm_num [septicRamp]
  rcases le_total t 0 with ht0 | ht0
  · simp [septicRamp, ht0]
  · rcases le_total t 1 with ht1 | ht1
    · exact ⟨h0 ▸ septicRamp_mono ht0, h1 ▸ septicRamp_mono ht1⟩
    · have hle : ¬ t ≤ 0 := by linarith
      by_cases heq : t = 1
      · subst heq; rw [h1]; norm_num
      · have hgt : ¬ t ≤ 1 := fun h => heq (le_antisymm h ht1)
        simp [septicRamp, hle, hgt]

/-- `septicRamp3` is globally `840`-Lipschitz on `ℝ`. -/
theorem septicRamp3_lipschitz (a b : ℝ) :
    |septicRamp3 b - septicRamp3 a| ≤ 840 * |b - a| := by
  let q : ℝ → ℝ := fun t => 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)
  let q' : ℝ → ℝ := fun t => 840 * (1 - 12 * t + 30 * t ^ 2 - 20 * t ^ 3)
  have hq_deriv : ∀ t, HasDerivAt q (q' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 840 * s * (1 - s)) (840 * (1 - 2 * t)) t := by
      have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
      convert ((hasDerivAt_id' t).const_mul 840).mul hc using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => 1 - 5 * s + 5 * s ^ 2) (-5 + 10 * t) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 5)).add
        ((hasDerivAt_pow 2 t).const_mul 5)) using 1; ring
    convert h1.mul h2 using 1
    dsimp only [q']; ring
  have hq'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |q' t| ≤ 840 := by
    intro t ⟨ht0, ht1⟩
    dsimp only [q']
    rw [abs_le]
    constructor
    · have h : 0 ≤ (1 - t) * (20 * (t - 1 / 4) ^ 2 + 3 / 4) := by positivity
      nlinarith
    · have h : 0 ≤ t * (20 * (t - 3 / 4) ^ 2 + 3 / 4) := by positivity
      nlinarith
  have hq_lip : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |q v - q u| ≤ 840 * |v - u| := by
    intro u v hu hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q q' huv
        (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hq_deriv t)
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hu.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩
      have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
      have heq : q v - q u = q' c * (v - u) := by
        rw [hslope]; field_simp
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hq'_bound c hc_mem) (abs_nonneg _)
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q q' hvu
        (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hq_deriv t)
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hv.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hu.2⟩
      have hne : u - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hvu)
      have heq : q v - q u = -(q' c * (u - v)) := by
        have : q u - q v = q' c * (u - v) := by rw [hslope]; field_simp
        linarith
      rw [heq, abs_neg, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hq'_bound c hc_mem) (abs_nonneg _)
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp_eq : ∀ t, septicRamp3 t = q (clamp t) := by
    intro t
    unfold septicRamp3
    dsimp only [q, clamp]
    by_cases h0 : t ≤ 0
    · have hmin : min 1 t = t := min_eq_right (le_trans h0 (by norm_num))
      have hmax : max 0 t = 0 := max_eq_left h0
      simp [h0, hmin, hmax]
    · by_cases h1 : t ≤ 1
      · simp [h0, h1, min_eq_right h1, max_eq_right (le_of_not_ge h0)]
      · have h1' : 1 ≤ t := le_of_not_ge h1
        simp [h0, h1, min_eq_left h1']
  have hclamp_mem : ∀ t, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_lip : |clamp b - clamp a| ≤ |b - a| := by
    dsimp only [clamp]
    have hmin_lip : |min b 1 - min a 1| ≤ |b - a| := by
      have hm : ∀ x : ℝ, min x 1 = -max (-x) (-1) := fun x => by rw [← min_neg_neg, neg_neg, neg_neg]
      rw [hm b, hm a, show -max (-b) (-1) - -max (-a) (-1) = -(max (-b) (-1) - max (-a) (-1)) by ring,
        abs_neg]
      have h1 := abs_max_sub_max_le_abs (-b) (-a) (-1)
      have h2 : |-b - -a| = |b - a| := by rw [show -b - -a = -(b - a) by ring, abs_neg]
      rwa [h2] at h1
    calc
      |max 0 (min 1 b) - max 0 (min 1 a)|
          = |max (min 1 b) 0 - max (min 1 a) 0| := by rw [max_comm 0, max_comm 0]
      _ ≤ |min 1 b - min 1 a| := abs_max_sub_max_le_abs _ _ 0
      _ = |min b 1 - min a 1| := by rw [min_comm 1, min_comm 1]
      _ ≤ |b - a| := hmin_lip
  rw [hclamp_eq a, hclamp_eq b]
  exact le_trans (hq_lip _ _ (hclamp_mem a) (hclamp_mem b))
    (mul_le_mul_of_nonneg_left hclamp_lip (by norm_num))

/-- Sharp 4th-order Taylor remainder bound for `septicRamp`: constant `35 = 840 / 24`. -/
theorem septicRamp_taylor3_bound (x h : ℝ) :
    |septicRamp (x + h) -
      (septicRamp x + septicRamp1 x * h + septicRamp2 x * h ^ 2 / 2 +
        septicRamp3 x * h ^ 3 / 6)| ≤ 35 * h ^ 4 := by
  have hb := taylor3_bound_of_deriv3_lipschitz (M := 840) (by norm_num)
    septicRamp_hasDerivAt septicRamp1_hasDerivAt septicRamp2_hasDerivAt septicRamp3_lipschitz x h
  norm_num at hb
  exact hb

/-- Shifted and scaled `C^4` smooth step transition from `0` (at `t ≤ a`) to `1` (at `t ≥ a + δ`). -/
noncomputable def smoothStep (a δ t : ℝ) : ℝ :=
  septicRamp ((t - a) / δ)

/-- First derivative of `smoothStep a δ`. -/
noncomputable def smoothStep1 (a δ t : ℝ) : ℝ :=
  septicRamp1 ((t - a) / δ) / δ

/-- Second derivative of `smoothStep a δ`. -/
noncomputable def smoothStep2 (a δ t : ℝ) : ℝ :=
  septicRamp2 ((t - a) / δ) / δ ^ 2

/-- Third derivative of `smoothStep a δ`. -/
noncomputable def smoothStep3 (a δ t : ℝ) : ℝ :=
  septicRamp3 ((t - a) / δ) / δ ^ 3

/-- Bounds `0 ≤ smoothStep a δ t ≤ 1`. -/
theorem smoothStep_bounds (a δ t : ℝ) : 0 ≤ smoothStep a δ t ∧ smoothStep a δ t ≤ 1 :=
  septicRamp_bounds _

/-- `smoothStep a δ` vanishes for `t ≤ a` (when `0 < δ`). -/
theorem smoothStep_eq_zero_of_le {a δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    smoothStep a δ t = 0 := by
  unfold smoothStep septicRamp
  have hle : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (le_of_lt hδ)
  simp [hle]

/-- `smoothStep a δ` equals `1` for `a + δ ≤ t` (when `0 < δ`). -/
theorem smoothStep_eq_one_of_ge {a δ t : ℝ} (hδ : 0 < δ) (ht : a + δ ≤ t) :
    smoothStep a δ t = 1 := by
  unfold smoothStep
  have hge : 1 ≤ (t - a) / δ := (one_le_div hδ).mpr (by linarith)
  have h1 : septicRamp 1 = 1 := by norm_num [septicRamp]
  exact le_antisymm (septicRamp_bounds _).2 (h1 ▸ septicRamp_mono hge)

/-- 4th-order Taylor remainder bound for `smoothStep a δ`: constant `35 / δ^4`. -/
theorem smoothStep_taylor3_bound {a δ : ℝ} (hδ : 0 < δ) (x h : ℝ) :
    |smoothStep a δ (x + h) -
      (smoothStep a δ x + smoothStep1 a δ x * h + smoothStep2 a δ x * h ^ 2 / 2 +
        smoothStep3 a δ x * h ^ 3 / 6)| ≤ (35 / δ ^ 4) * h ^ 4 := by
  have hb := septicRamp_taylor3_bound ((x - a) / δ) (h / δ)
  have harg : (x - a) / δ + h / δ = (x + h - a) / δ := by ring
  rw [harg] at hb
  have hne : δ ≠ 0 := ne_of_gt hδ
  have hlhs :
      smoothStep a δ (x + h) -
        (smoothStep a δ x + smoothStep1 a δ x * h + smoothStep2 a δ x * h ^ 2 / 2 +
          smoothStep3 a δ x * h ^ 3 / 6) =
      septicRamp ((x + h - a) / δ) -
        (septicRamp ((x - a) / δ) + septicRamp1 ((x - a) / δ) * (h / δ) +
          septicRamp2 ((x - a) / δ) * (h / δ) ^ 2 / 2 +
          septicRamp3 ((x - a) / δ) * (h / δ) ^ 3 / 6) := by
    unfold smoothStep smoothStep1 smoothStep2 smoothStep3
    field_simp
  rw [hlhs]
  calc
    _ ≤ 35 * (h / δ) ^ 4 := hb
    _ = (35 / δ ^ 4) * h ^ 4 := by ring

/-- Smooth `C^4` interval bump `ϕ_{a,δ}(t)` that equals `1` on `[a, a + δ]`, vanishes outside
`(a - δ, a + 2δ)`, and lies in `[0, 1]` everywhere. -/
noncomputable def smoothBump (a δ t : ℝ) : ℝ :=
  smoothStep (a - δ) δ t - smoothStep (a + δ) δ t

/-- First derivative of `smoothBump a δ`. -/
noncomputable def smoothBump1 (a δ t : ℝ) : ℝ :=
  smoothStep1 (a - δ) δ t - smoothStep1 (a + δ) δ t

/-- Second derivative of `smoothBump a δ`. -/
noncomputable def smoothBump2 (a δ t : ℝ) : ℝ :=
  smoothStep2 (a - δ) δ t - smoothStep2 (a + δ) δ t

/-- Third derivative of `smoothBump a δ`. -/
noncomputable def smoothBump3 (a δ t : ℝ) : ℝ :=
  smoothStep3 (a - δ) δ t - smoothStep3 (a + δ) δ t

/-- `0 ≤ smoothBump a δ t ≤ 1` for all `t : ℝ` when `0 < δ`. -/
theorem smoothBump_bounds {a δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ smoothBump a δ t ∧ smoothBump a δ t ≤ 1 := by
  unfold smoothBump smoothStep
  have hle : (t - (a + δ)) / δ ≤ (t - (a - δ)) / δ :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)
  have hm := septicRamp_mono hle
  have hb1 := septicRamp_bounds ((t - (a - δ)) / δ)
  have hb2 := septicRamp_bounds ((t - (a + δ)) / δ)
  exact ⟨by linarith, by linarith⟩

/-- `smoothBump a δ t = 1` for all `t ∈ [a, a + δ]`. -/
theorem smoothBump_eq_one_on {a δ t : ℝ} (hδ : 0 < δ) (hlo : a ≤ t) (hhi : t ≤ a + δ) :
    smoothBump a δ t = 1 := by
  unfold smoothBump
  rw [smoothStep_eq_one_of_ge hδ (by linarith), smoothStep_eq_zero_of_le hδ hhi]
  ring

/-- `smoothBump a δ t = 0` outside `(a - δ, a + 2δ)`. -/
theorem smoothBump_eq_zero_outside {a δ t : ℝ} (hδ : 0 < δ)
    (hout : t ≤ a - δ ∨ a + 2 * δ ≤ t) : smoothBump a δ t = 0 := by
  unfold smoothBump
  rcases hout with hlo | hhi
  · rw [smoothStep_eq_zero_of_le hδ hlo, smoothStep_eq_zero_of_le hδ (by linarith)]
    ring
  · rw [smoothStep_eq_one_of_ge hδ (by linarith), smoothStep_eq_one_of_ge hδ (by linarith)]
    ring

/-- 4th-order Taylor remainder bound for `smoothBump a δ`: constant `70 / δ^4`. -/
theorem smoothBump_taylor3_bound {a δ : ℝ} (hδ : 0 < δ) (x h : ℝ) :
    |smoothBump a δ (x + h) -
      (smoothBump a δ x + smoothBump1 a δ x * h + smoothBump2 a δ x * h ^ 2 / 2 +
        smoothBump3 a δ x * h ^ 3 / 6)| ≤ (70 / δ ^ 4) * h ^ 4 := by
  have h1 := smoothStep_taylor3_bound (a := a - δ) hδ x h
  have h2 := smoothStep_taylor3_bound (a := a + δ) hδ x h
  have heq :
      smoothBump a δ (x + h) -
        (smoothBump a δ x + smoothBump1 a δ x * h + smoothBump2 a δ x * h ^ 2 / 2 +
          smoothBump3 a δ x * h ^ 3 / 6) =
      (smoothStep (a - δ) δ (x + h) -
        (smoothStep (a - δ) δ x + smoothStep1 (a - δ) δ x * h +
          smoothStep2 (a - δ) δ x * h ^ 2 / 2 + smoothStep3 (a - δ) δ x * h ^ 3 / 6)) -
      (smoothStep (a + δ) δ (x + h) -
        (smoothStep (a + δ) δ x + smoothStep1 (a + δ) δ x * h +
          smoothStep2 (a + δ) δ x * h ^ 2 / 2 + smoothStep3 (a + δ) δ x * h ^ 3 / 6)) := by
    unfold smoothBump smoothBump1 smoothBump2 smoothBump3
    ring
  rw [heq]
  calc
    _ ≤ |smoothStep (a - δ) δ (x + h) - _| + |smoothStep (a + δ) δ (x + h) - _| :=
      abs_sub _ _
    _ ≤ (35 / δ ^ 4) * h ^ 4 + (35 / δ ^ 4) * h ^ 4 := add_le_add h1 h2
    _ = (70 / δ ^ 4) * h ^ 4 := by ring

/-- Abstract `C^4`-Taylor-bounded test function package (`M_4`-bounded 4th remainder). -/
structure SmoothTestFn where
  -- Test function `ψ : ℝ → ℝ`.
  f : ℝ → ℝ
  -- First derivative proxy `ψ₁`.
  f₁ : ℝ → ℝ
  -- Second derivative proxy `ψ₂`.
  f₂ : ℝ → ℝ
  -- Third derivative proxy `ψ₃`.
  f₃ : ℝ → ℝ
  -- 4th-order Taylor remainder constant `C₄` (equals `M₄ / 24` for `C^4` functions).
  C₄ : ℝ
  -- Nonnegativity of `C₄`.
  C₄_nonneg : 0 ≤ C₄
  -- Global 4th-order Taylor remainder inequality.
  taylor_bound : ∀ x h : ℝ,
    |f (x + h) - (f x + f₁ x * h + f₂ x * h ^ 2 / 2 + f₃ x * h ^ 3 / 6)| ≤ C₄ * h ^ 4

/-- Packages `smoothStep a δ` as a `SmoothTestFn` with `C₄ = 35 / δ^4`. -/
noncomputable def smoothStepTest {a δ : ℝ} (hδ : 0 < δ) : SmoothTestFn where
  f := smoothStep a δ
  f₁ := smoothStep1 a δ
  f₂ := smoothStep2 a δ
  f₃ := smoothStep3 a δ
  C₄ := 35 / δ ^ 4
  C₄_nonneg := by positivity
  taylor_bound := smoothStep_taylor3_bound hδ

/-- Packages `smoothBump a δ` as a `SmoothTestFn` with `C₄ = 70 / δ^4`. -/
noncomputable def smoothBumpTest {a δ : ℝ} (hδ : 0 < δ) : SmoothTestFn where
  f := smoothBump a δ
  f₁ := smoothBump1 a δ
  f₂ := smoothBump2 a δ
  f₃ := smoothBump3 a δ
  C₄ := 70 / δ ^ 4
  C₄_nonneg := by positivity
  taylor_bound := smoothBump_taylor3_bound hδ

end SmoothSplines

/-! ## Section 5: Bounded-Independence Lindeberg Swapping & Regular Halfspace Anti-Concentration -/

section LindebergAndAntiConc

/-- **Single-Step 4th-Order Lindeberg Swapping Lemma:**
For any base distribution `P`, two perturbation distributions `Q_X, Q_Y` matching moments `1, 2, 3`
for a real perturbation `Δ`, and any `SmoothTestFn ψ`:
`|𝔼_{P × Q_X}[ψ(A + Δ)] - 𝔼_{P × Q_Y}[ψ(A + Δ)]| ≤ ψ.C₄ · (𝔼_{Q_X}[Δ^4] + 𝔼_{Q_Y}[Δ^4])`. -/
theorem lindeberg_single_step_4th {α β : Type} [Fintype α] [Fintype β]
    (P : FinDist α) (QX QY : FinDist β) (A : α → ℝ) (Δ : α → β → ℝ) (ψ : SmoothTestFn)
    (hm1 : ∀ a, expectR QX (fun b => Δ a b) = expectR QY (fun b => Δ a b))
    (hm2 : ∀ a, expectR QX (fun b => (Δ a b) ^ 2) = expectR QY (fun b => (Δ a b) ^ 2))
    (hm3 : ∀ a, expectR QX (fun b => (Δ a b) ^ 3) = expectR QY (fun b => (Δ a b) ^ 3)) :
    |expectR (prodDist P QX) (fun ab => ψ.f (A ab.1 + Δ ab.1 ab.2)) -
      expectR (prodDist P QY) (fun ab => ψ.f (A ab.1 + Δ ab.1 ab.2))| ≤
      ψ.C₄ * (expectR (prodDist P QX) (fun ab => (Δ ab.1 ab.2) ^ 4) +
        expectR (prodDist P QY) (fun ab => (Δ ab.1 ab.2) ^ 4)) := by
  rw [expectR_prodDist, expectR_prodDist, ← expectR_sub]
  refine le_trans (abs_expectR_le P _) ?_
  rw [expectR_prodDist, expectR_prodDist, ← expectR_add, ← expectR_const_mul]
  refine expectR_mono P fun a => ?_
  let T : β → ℝ := fun b =>
    ψ.f (A a) + ψ.f₁ (A a) * Δ a b + ψ.f₂ (A a) * (Δ a b) ^ 2 / 2 + ψ.f₃ (A a) * (Δ a b) ^ 3 / 6
  have hTeq : expectR QX T = expectR QY T := by
    dsimp only [T]
    have hsplit : ∀ Q : FinDist β,
        expectR Q (fun b => ψ.f (A a) + ψ.f₁ (A a) * Δ a b +
          ψ.f₂ (A a) * (Δ a b) ^ 2 / 2 + ψ.f₃ (A a) * (Δ a b) ^ 3 / 6) =
        ψ.f (A a) + ψ.f₁ (A a) * expectR Q (fun b => Δ a b) +
          (ψ.f₂ (A a) / 2) * expectR Q (fun b => (Δ a b) ^ 2) +
          (ψ.f₃ (A a) / 6) * expectR Q (fun b => (Δ a b) ^ 3) := by
      intro Q
      have hrw : ∀ b, ψ.f (A a) + ψ.f₁ (A a) * Δ a b +
          ψ.f₂ (A a) * (Δ a b) ^ 2 / 2 + ψ.f₃ (A a) * (Δ a b) ^ 3 / 6 =
          ψ.f (A a) + ψ.f₁ (A a) * Δ a b +
          (ψ.f₂ (A a) / 2) * (Δ a b) ^ 2 + (ψ.f₃ (A a) / 6) * (Δ a b) ^ 3 := fun b => by ring
      simp_rw [hrw, expectR_add, expectR_const, expectR_const_mul]
    rw [hsplit QX, hsplit QY, hm1 a, hm2 a, hm3 a]
  have hdiff : expectR QX (fun b => ψ.f (A a + Δ a b)) - expectR QY (fun b => ψ.f (A a + Δ a b)) =
      expectR QX (fun b => ψ.f (A a + Δ a b) - T b) -
        expectR QY (fun b => ψ.f (A a + Δ a b) - T b) := by
    rw [expectR_sub, expectR_sub, hTeq]
    ring
  rw [hdiff]
  have hX : |expectR QX (fun b => ψ.f (A a + Δ a b) - T b)| ≤
      ψ.C₄ * expectR QX (fun b => (Δ a b) ^ 4) := by
    refine le_trans (abs_expectR_le QX _) ?_
    rw [← expectR_const_mul]
    exact expectR_mono QX fun b => ψ.taylor_bound (A a) (Δ a b)
  have hY : |expectR QY (fun b => ψ.f (A a + Δ a b) - T b)| ≤
      ψ.C₄ * expectR QY (fun b => (Δ a b) ^ 4) := by
    refine le_trans (abs_expectR_le QY _) ?_
    rw [← expectR_const_mul]
    exact expectR_mono QY fun b => ψ.taylor_bound (A a) (Δ a b)
  calc
    |expectR QX (fun b => ψ.f (A a + Δ a b) - T b) -
        expectR QY (fun b => ψ.f (A a + Δ a b) - T b)|
        ≤ |expectR QX (fun b => ψ.f (A a + Δ a b) - T b)| +
          |expectR QY (fun b => ψ.f (A a + Δ a b) - T b)| := abs_sub _ _
    _ ≤ ψ.C₄ * expectR QX (fun b => (Δ a b) ^ 4) + ψ.C₄ * expectR QY (fun b => (Δ a b) ^ 4) :=
        add_le_add hX hY
    _ = ψ.C₄ * (expectR QX (fun b => (Δ a b) ^ 4) + expectR QY (fun b => (Δ a b) ^ 4)) := by ring

/-- **Hybrid Step on `piDist`:** swapping a single coordinate `b₀` from `D₁` to `D₂` when `F`
decomposes as `A(xs_{≠ b₀}) + Δ(xs_{≠ b₀}, xs b₀)` and `D₁, D₂` match moments `1, 2, 3` of `Δ`. -/
theorem lindeberg_piDist_step {L : Nat} {α : Type} [Fintype α]
    (D₁ D₂ : Fin L → FinDist α) (b₀ : Fin L)
    (hother : ∀ b : Fin L, b ≠ b₀ → D₁ b = D₂ b)
    (A : (Fin L → α) → ℝ) (Δ : (Fin L → α) → α → ℝ) (ψ : SmoothTestFn)
    (hA_indep : ∀ xs y, A (Function.update xs b₀ y) = A xs)
    (hΔ_indep : ∀ xs y₁ y₂, Δ (Function.update xs b₀ y₁) y₂ = Δ xs y₂)
    (hm1 : ∀ xs, expectR (D₁ b₀) (fun y => Δ xs y) = expectR (D₂ b₀) (fun y => Δ xs y))
    (hm2 : ∀ xs, expectR (D₁ b₀) (fun y => (Δ xs y) ^ 2) = expectR (D₂ b₀) (fun y => (Δ xs y) ^ 2))
    (hm3 : ∀ xs, expectR (D₁ b₀) (fun y => (Δ xs y) ^ 3) = expectR (D₂ b₀) (fun y => (Δ xs y) ^ 3)) :
    |expectR (piDist D₁) (fun xs => ψ.f (A xs + Δ xs (xs b₀))) -
      expectR (piDist D₂) (fun xs => ψ.f (A xs + Δ xs (xs b₀)))| ≤
      ψ.C₄ * (expectR (piDist D₁) (fun xs => (Δ xs (xs b₀)) ^ 4) +
        expectR (piDist D₂) (fun xs => (Δ xs (xs b₀)) ^ 4)) := by
  have hindep_eq : ∀ g : (Fin L → α) → ℝ,
      (∀ xs y, g (Function.update xs b₀ y) = g xs) →
      expectR (piDist D₁) g = expectR (piDist D₂) g := by
    intro g hg
    unfold expectR piDist
    dsimp only
    let e : (α × ({b : Fin L // b ≠ b₀} → α)) ≃ (Fin L → α) :=
      { toFun := fun ⟨y, rest⟩ b => if hb : b = b₀ then y else rest ⟨b, hb⟩
        invFun := fun xs => (xs b₀, fun b => xs b.1)
        left_inv := fun ⟨y, rest⟩ => by
          apply Prod.ext
          · simp
          · funext b; simp [b.2]
        right_inv := fun xs => by funext b; by_cases hb : b = b₀ <;> simp [hb] }
    have hcast : ∀ (D : Fin L → FinDist α) (xs : Fin L → α),
        ((∏ b : Fin L, (D b).p (xs b) : ℚ) : ℝ) = ∏ b : Fin L, ((D b).p (xs b) : ℝ) := by
      intro D xs; push_cast; rfl
    simp_rw [hcast]
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ => ?_
    have hge : ∀ (y₁ y₂ : α), g (e (y₁, rest)) = g (e (y₂, rest)) := by
      intro y₁ y₂
      have hu : Function.update (e (y₂, rest)) b₀ y₁ = e (y₁, rest) := by
        funext b
        by_cases hb : b = b₀
        · subst hb; simp [e]
        · simp [e, hb]
      rw [← hu, hg]
    have hne_a : Nonempty α := by
      by_contra hne
      have : ∀ x : α, False := fun x => hne ⟨x⟩
      have h1 := (D₁ b₀).sum_one
      have h0 : ∑ x : α, (D₁ b₀).p x = 0 := Finset.sum_eq_zero fun x _ => (this x).elim
      linarith
    obtain ⟨a₀⟩ := hne_a
    have hsplit : ∀ (D : Fin L → FinDist α),
        ∑ y : α, (∏ b : Fin L, ((D b).p (e (y, rest) b) : ℝ)) * g (e (y, rest)) =
          (∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (a₀, rest) b) : ℝ)) *
            g (e (a₀, rest)) := by
      intro D
      have hterm : ∀ y : α,
          (∏ b : Fin L, ((D b).p (e (y, rest) b) : ℝ)) * g (e (y, rest)) =
            ((D b₀).p y : ℝ) *
              ((∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (a₀, rest) b) : ℝ)) *
                g (e (a₀, rest))) := by
        intro y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
        have hp : ∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (y, rest) b) : ℝ) =
            ∏ b ∈ Finset.univ.erase b₀, ((D b).p (e (a₀, rest) b) : ℝ) :=
          Finset.prod_congr rfl fun b hb => by simp [e, Finset.ne_of_mem_erase hb]
        have he0 : e (y, rest) b₀ = y := by simp [e]
        rw [he0, hp, hge y a₀]
        ring
      simp_rw [hterm, ← Finset.sum_mul, dist_sum_one_real, one_mul]
    rw [hsplit D₁, hsplit D₂]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [hother b (Finset.ne_of_mem_erase hb)]
  have hE1 : expectR (piDist D₁) (fun xs => ψ.f (A xs + Δ xs (xs b₀))) =
      expectR (prodDist (piDist D₁) (D₁ b₀)) (fun p => ψ.f (A p.1 + Δ p.1 p.2)) := by
    rw [expectR_prodDist, expectR_piDist_split_coord D₁ b₀]
    refine congrArg (expectR (piDist D₁)) (funext fun xs =>
      congrArg (expectR (D₁ b₀)) (funext fun y => by
        rw [hA_indep, hΔ_indep, Function.update_self]))
  have hE2 : expectR (piDist D₂) (fun xs => ψ.f (A xs + Δ xs (xs b₀))) =
      expectR (prodDist (piDist D₁) (D₂ b₀)) (fun p => ψ.f (A p.1 + Δ p.1 p.2)) := by
    rw [expectR_prodDist, expectR_piDist_split_coord D₂ b₀]
    have hstep := hindep_eq (fun xs => expectR (D₂ b₀) (fun y => ψ.f (A xs + Δ xs y))) (fun xs y =>
      congrArg (expectR (D₂ b₀)) (funext fun y' => by rw [hA_indep, hΔ_indep]))
    rw [hstep]
    refine congrArg (expectR (piDist D₂)) (funext fun xs =>
      congrArg (expectR (D₂ b₀)) (funext fun y => by
        rw [hA_indep, hΔ_indep, Function.update_self]))
  have h41 : expectR (piDist D₁) (fun xs => (Δ xs (xs b₀)) ^ 4) =
      expectR (prodDist (piDist D₁) (D₁ b₀)) (fun p => (Δ p.1 p.2) ^ 4) := by
    rw [expectR_prodDist, expectR_piDist_split_coord D₁ b₀]
    refine congrArg (expectR (piDist D₁)) (funext fun xs =>
      congrArg (expectR (D₁ b₀)) (funext fun y => by rw [hΔ_indep, Function.update_self]))
  have h42 : expectR (piDist D₂) (fun xs => (Δ xs (xs b₀)) ^ 4) =
      expectR (prodDist (piDist D₁) (D₂ b₀)) (fun p => (Δ p.1 p.2) ^ 4) := by
    rw [expectR_prodDist, expectR_piDist_split_coord D₂ b₀]
    have hstep := hindep_eq (fun xs => expectR (D₂ b₀) (fun y => (Δ xs y) ^ 4)) (fun xs y =>
      congrArg (expectR (D₂ b₀)) (funext fun y' => by rw [hΔ_indep]))
    rw [hstep]
    refine congrArg (expectR (piDist D₂)) (funext fun xs =>
      congrArg (expectR (D₂ b₀)) (funext fun y => by rw [hΔ_indep, Function.update_self]))
  rw [hE1, hE2, h41, h42]
  exact lindeberg_single_step_4th (piDist D₁) (D₁ b₀) (D₂ b₀) A Δ ψ hm1 hm2 hm3

/-- **Blockwise Bounded-Independence Lindeberg Invariance for Linear Forms (`d = 1`):**
For any hash partition `h : Fin n → Fin L`, any `L` independent `4`-wise independent bucket
distributions `buckets b`, any weight vector `w : Fin n → ℝ`, and any `SmoothTestFn ψ`:
`|𝔼_{blockDist}[ψ(∑ w_i x_i)] - 𝔼_U[ψ(∑ w_i x_i)]| ≤ 6 · ψ.C₄ · ∑_b (∑_{i : h i = b} w_i^2)^2`. -/
theorem lindeberg_block_linForm {n L : Nat} (h : Fin n → Fin L)
    (buckets : Fin L → FinDist (Fin n → Bool))
    (h4 : ∀ b : Fin L, KWiseIndep (buckets b) 4)
    (w : Fin n → ℝ) (ψ : SmoothTestFn) :
    |expectR (blockDist h buckets) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))) -
      expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i)))| ≤
      6 * ψ.C₄ * ∑ b : Fin L, (∑ i ∈ Finset.univ.filter (fun i => h i = b), (w i) ^ 2) ^ 2 := by
  let hyb : Nat → Fin L → FinDist (Fin n → Bool) := fun t b =>
    if b.1 < t then unifDist (Fin n → Bool) else buckets b
  have hhyb0 : blockDist h (hyb 0) = blockDist h buckets := by
    have heq : hyb 0 = buckets := funext fun b => by simp [hyb]
    rw [heq]
  have hhybL : blockDist h (hyb L) = unifDist (Fin n → Bool) := by
    have heq : hyb L = fun _ => unifDist (Fin n → Bool) := by
      funext b; simp [hyb, b.isLt]
    rw [heq, blockDist_unif]
  have hstep : ∀ t (ht : t < L),
      |expectR (blockDist h (hyb t)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))) -
        expectR (blockDist h (hyb (t + 1))) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i)))| ≤
        6 * ψ.C₄ * (∑ i ∈ Finset.univ.filter (fun i => h i = ⟨t, ht⟩), (w i) ^ 2) ^ 2 := by
    intro t ht
    let b₀ : Fin L := ⟨t, ht⟩
    let wB : Fin n → ℝ := fun i => if h i = b₀ then w i else 0
    let A : (Fin L → Fin n → Bool) → ℝ := fun xs =>
      ∑ i ∈ Finset.univ.filter (fun i => h i ≠ b₀), w i * pm (xs (h i) i)
    let Δ : (Fin L → Fin n → Bool) → (Fin n → Bool) → ℝ := fun _ y =>
      ∑ i : Fin n, wB i * pm (y i)
    have hdecomp : ∀ xs : Fin L → Fin n → Bool,
        (∑ i : Fin n, w i * pm (combineBuckets h xs i)) = A xs + Δ xs (xs b₀) := by
      intro xs
      dsimp only [A, Δ, wB, combineBuckets]
      have h1 : (∑ i : Fin n, (if h i = b₀ then w i else 0) * pm (xs b₀ i)) =
          ∑ i ∈ Finset.univ.filter (fun i => h i = b₀), w i * pm (xs (h i) i) := by
        have hite : ∀ i : Fin n,
            (if h i = b₀ then w i else 0) * pm (xs b₀ i) =
              if h i = b₀ then w i * pm (xs (h i) i) else 0 := fun i => by
          by_cases hib : h i = b₀ <;> simp [hib]
        simp_rw [hite, ← Finset.sum_filter]
      rw [h1, add_comm]
      have hunion : (Finset.univ : Finset (Fin n)) =
          Finset.univ.filter (fun i => h i = b₀) ∪ Finset.univ.filter (fun i => h i ≠ b₀) := by
        ext i; simp [em]
      have hdisj : Disjoint (Finset.univ.filter (fun i => h i = b₀))
          (Finset.univ.filter (fun i => h i ≠ b₀)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have hother : ∀ b : Fin L, b ≠ b₀ → hyb t b = hyb (t + 1) b := by
      intro b hne
      dsimp only [hyb]
      have hval : b.1 ≠ t := fun hv => hne (Fin.ext hv)
      by_cases hlt : b.1 < t
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬ b.1 < t + 1 by omega]
    have hD1 : hyb t b₀ = buckets b₀ := by simp [hyb, b₀]
    have hD2 : hyb (t + 1) b₀ = unifDist (Fin n → Bool) := by simp [hyb, b₀]
    have hA_indep : ∀ xs y, A (Function.update xs b₀ y) = A xs := by
      intro xs y
      dsimp only [A]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_filter.mp hi).2]
    have hm : ∀ r ≤ 4, ∀ xs,
        expectR (hyb t b₀) (fun y => (Δ xs y) ^ r) =
          expectR (hyb (t + 1) b₀) (fun y => (Δ xs y) ^ r) := by
      intro r hr xs
      rw [hD1, hD2]
      exact kWiseIndep_linForm_moment_eq (h4 b₀) hr wB
    unfold blockDist
    rw [expectR_mapDist, expectR_mapDist]
    simp_rw [hdecomp]
    have hstep_le := lindeberg_piDist_step (hyb t) (hyb (t + 1)) b₀ hother A Δ ψ hA_indep
      (fun _ _ _ => rfl) (by simpa using hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide))
    have h4_eq : ∀ D : Fin L → FinDist (Fin n → Bool), KWiseIndep (D b₀) 4 →
        expectR (piDist D) (fun xs => (Δ xs (xs b₀)) ^ 4) ≤
          3 * (∑ i ∈ Finset.univ.filter (fun i => h i = b₀), (w i) ^ 2) ^ 2 := by
      intro D hDb
      rw [expectR_piDist_split_coord D b₀]
      have hinner : ∀ xs, expectR (D b₀) (fun y => (Δ (Function.update xs b₀ y)
          (Function.update xs b₀ y b₀)) ^ 4) =
          expectR (unifDist (Fin n → Bool)) (fun y => (∑ i : Fin n, wB i * pm (y i)) ^ 4) := by
        intro xs
        simp only [Δ, Function.update_self]
        exact kWiseIndep_linForm_moment_eq hDb le_rfl wB
      simp_rw [hinner, expectR_const]
      have hsq : ∑ i : Fin n, (wB i) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i => h i = b₀), (w i) ^ 2 := by
        have hite : ∀ i : Fin n, (wB i) ^ 2 = if h i = b₀ then (w i) ^ 2 else 0 := fun i => by
          dsimp only [wB]; by_cases hib : h i = b₀ <;> simp [hib]
        simp_rw [hite, ← Finset.sum_filter]
      rw [← hsq]
      exact expectR_unif_linForm_pow_four_le wB
    have h4a := h4_eq (hyb t) (by rw [hD1]; exact h4 b₀)
    have h4b := h4_eq (hyb (t + 1)) (by rw [hD2]; exact kWiseIndep_unif n 4)
    calc
      _ ≤ ψ.C₄ * (expectR (piDist (hyb t)) (fun xs => (Δ xs (xs b₀)) ^ 4) +
            expectR (piDist (hyb (t + 1))) (fun xs => (Δ xs (xs b₀)) ^ 4)) := hstep_le
      _ ≤ ψ.C₄ * (3 * (∑ i ∈ Finset.univ.filter (fun i => h i = b₀), (w i) ^ 2) ^ 2 +
            3 * (∑ i ∈ Finset.univ.filter (fun i => h i = b₀), (w i) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h4a h4b) ψ.C₄_nonneg
      _ = 6 * ψ.C₄ * (∑ i ∈ Finset.univ.filter (fun i => h i = b₀), (w i) ^ 2) ^ 2 := by ring
  have htele : ∀ m (hm : m ≤ L),
      |expectR (blockDist h (hyb 0)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))) -
        expectR (blockDist h (hyb m)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i)))| ≤
        6 * ψ.C₄ * ∑ b ∈ Finset.univ.filter (fun b : Fin L => b.1 < m),
          (∑ i ∈ Finset.univ.filter (fun i => h i = b), (w i) ^ 2) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hlt : m < L := Nat.lt_of_succ_le hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hstep m hlt
        have hsplit_set : Finset.univ.filter (fun b : Fin L => b.1 < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter (fun b : Fin L => b.1 < m)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnin : (⟨m, hlt⟩ : Fin L) ∉ Finset.univ.filter (fun b : Fin L => b.1 < m) := by simp
        rw [hsplit_set, Finset.sum_insert hnin, mul_add]
        have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c => by
          simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)
        linarith [htri (expectR (blockDist h (hyb 0)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))))
          (expectR (blockDist h (hyb m)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))))
          (expectR (blockDist h (hyb (m + 1))) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))))]
  have hfinal := htele L le_rfl
  rw [hhyb0, hhybL] at hfinal
  have hall : Finset.univ.filter (fun b : Fin L => b.1 < L) = Finset.univ := by
    ext b; simp [b.isLt]
  rw [hall] at hfinal
  exact hfinal

/-- **Blockwise Bounded-Independence Lindeberg Invariance for Degree-`d` Polynomials:**
For any hash partition `h : Fin n → Fin L`, any `L` independent `(4 * d)`-wise independent bucket
distributions `buckets b`, any `p : MultilinearPoly n d`, and any `SmoothTestFn ψ`:
`|𝔼_{blockDist}[ψ(p(x))] - 𝔼_U[ψ(p(x))]| ≤ 2 · ψ.C₄ · 9^d · ∑_b (∑_{i : h i = b} Inf_i(p))^2`. -/
theorem lindeberg_block_poly_degree_d {n d L : Nat} (h : Fin n → Fin L)
    (buckets : Fin L → FinDist (Fin n → Bool))
    (h4d : ∀ b : Fin L, KWiseIndep (buckets b) (4 * d))
    (p : MultilinearPoly n d) (ψ : SmoothTestFn) :
    |expectR (blockDist h buckets) (fun x => ψ.f (p.eval x)) -
      expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))| ≤
      2 * ψ.C₄ * (9 : ℝ) ^ d *
        ∑ b : Fin L, (∑ i ∈ Finset.univ.filter (fun i => h i = b), p.influence i) ^ 2 := by
  let hyb : Nat → Fin L → FinDist (Fin n → Bool) := fun t b =>
    if b.1 < t then unifDist (Fin n → Bool) else buckets b
  have hhyb0 : blockDist h (hyb 0) = blockDist h buckets := by
    have heq : hyb 0 = buckets := funext fun b => by simp [hyb]
    rw [heq]
  have hhybL : blockDist h (hyb L) = unifDist (Fin n → Bool) := by
    have heq : hyb L = fun _ => unifDist (Fin n → Bool) := by
      funext b; simp [hyb, b.isLt]
    rw [heq, blockDist_unif]
  have hstep : ∀ t (ht : t < L),
      |expectR (blockDist h (hyb t)) (fun x => ψ.f (p.eval x)) -
        expectR (blockDist h (hyb (t + 1))) (fun x => ψ.f (p.eval x))| ≤
        2 * ψ.C₄ * (9 : ℝ) ^ d *
          (∑ i ∈ Finset.univ.filter (fun i => h i = ⟨t, ht⟩), p.influence i) ^ 2 := by
    intro t ht
    let b₀ : Fin L := ⟨t, ht⟩
    let B₀ : Finset (Fin n) := Finset.univ.filter (fun i => h i = b₀)
    let pA : MultilinearPoly n d :=
      { coeff := fun S => if Disjoint S B₀ then p.coeff S else 0
        deg_le := fun S hS => by split_ifs <;> [exact p.deg_le S hS; rfl] }
    let pΔ : MultilinearPoly n d :=
      { coeff := fun S => if Disjoint S B₀ then 0 else p.coeff S
        deg_le := fun S hS => by split_ifs <;> [rfl; exact p.deg_le S hS] }
    let A : (Fin L → Fin n → Bool) → ℝ := fun xs => pA.eval (combineBuckets h xs)
    let Δ : (Fin L → Fin n → Bool) → (Fin n → Bool) → ℝ := fun xs y =>
      pΔ.eval (combineBuckets h (Function.update xs b₀ y))
    have hdecomp : ∀ xs : Fin L → Fin n → Bool,
        p.eval (combineBuckets h xs) = A xs + Δ xs (xs b₀) := by
      intro xs
      dsimp only [A, Δ]
      rw [Function.update_eq_self]
      unfold MultilinearPoly.eval
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [pA, pΔ]
      split_ifs <;> ring
    have hA_indep : ∀ xs y, A (Function.update xs b₀ y) = A xs := by
      intro xs y
      dsimp only [A, MultilinearPoly.eval, pA]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hd : Disjoint S B₀
      · simp only [hd, ↓reduceIte]
        congr 1
        unfold chi combineBuckets
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : h i ≠ b₀ := by
          intro heq
          exact Finset.disjoint_left.mp hd hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        rw [Function.update_of_ne hne]
      · simp [hd]
    have hΔ_indep : ∀ xs y₁ y₂, Δ (Function.update xs b₀ y₁) y₂ = Δ xs y₂ := by
      intro xs y₁ y₂
      dsimp only [Δ]
      rw [Function.update_idem]
    have hΔ_poly : ∀ xs : Fin L → Fin n → Bool, ∃ q : MultilinearPoly n d,
        ∀ y : Fin n → Bool, Δ xs y = q.eval y := by
      intro xs
      let q : MultilinearPoly n d :=
        { coeff := fun T =>
            if T ⊆ B₀ then
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∩ B₀ = T),
                pΔ.coeff S * ∏ i ∈ S \ B₀, pm (xs (h i) i)
            else 0
          deg_le := fun T hT => by
            split_ifs with hsub
            · refine Finset.sum_eq_zero fun S hS => ?_
              have hST : S ∩ B₀ = T := (Finset.mem_filter.mp hS).2
              have hcard : d < S.card := by
                have hle : T.card ≤ S.card := by
                  rw [← hST]; exact Finset.card_le_card Finset.inter_subset_left
                omega
              rw [pΔ.deg_le S hcard, zero_mul]
            · rfl }
      refine ⟨q, fun y => ?_⟩
      dsimp only [Δ, MultilinearPoly.eval, q]
      have hterm : ∀ S : Finset (Fin n),
          pΔ.coeff S * chi S (combineBuckets h (Function.update xs b₀ y)) =
            (pΔ.coeff S * ∏ i ∈ S \ B₀, pm (xs (h i) i)) * chi (S ∩ B₀) y := by
        intro S
        unfold chi
        have hpart : S = (S \ B₀) ∪ (S ∩ B₀) := (Finset.sdiff_union_inter S B₀).symm
        have hprod : ∏ i ∈ S, pm (combineBuckets h (Function.update xs b₀ y) i) =
            (∏ i ∈ S \ B₀, pm (combineBuckets h (Function.update xs b₀ y) i)) *
              ∏ i ∈ S ∩ B₀, pm (combineBuckets h (Function.update xs b₀ y) i) := by
          conv_lhs => rw [hpart]
          exact Finset.prod_union (Finset.disjoint_sdiff_inter S B₀)
        rw [hprod]
        have h1 : ∏ i ∈ S \ B₀, pm (combineBuckets h (Function.update xs b₀ y) i) =
            ∏ i ∈ S \ B₀, pm (xs (h i) i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : h i ≠ b₀ := by
            intro heq
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          simp [combineBuckets, Function.update_of_ne hne]
        have h2 : ∏ i ∈ S ∩ B₀, pm (combineBuckets h (Function.update xs b₀ y) i) =
            ∏ i ∈ S ∩ B₀, pm (y i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have heq : h i = b₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
          simp [combineBuckets, heq]
        rw [h1, h2]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Finset (Fin n))))
        (g := fun S : Finset (Fin n) => S ∩ B₀)]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hsub : T ⊆ B₀
      · simp only [hsub, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2]
      · simp only [hsub, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun S hS => ?_
        exfalso
        apply hsub
        rw [← (Finset.mem_filter.mp hS).2]
        exact Finset.inter_subset_right
    have hother : ∀ b : Fin L, b ≠ b₀ → hyb t b = hyb (t + 1) b := by
      intro b hne
      dsimp only [hyb]
      have hval : b.1 ≠ t := fun hv => hne (Fin.ext hv)
      by_cases hlt : b.1 < t
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬ b.1 < t + 1 by omega]
    have hD1 : hyb t b₀ = buckets b₀ := by simp [hyb, b₀]
    have hD2 : hyb (t + 1) b₀ = unifDist (Fin n → Bool) := by simp [hyb, b₀]
    have hm : ∀ r ≤ 4, ∀ xs,
        expectR (hyb t b₀) (fun y => (Δ xs y) ^ r) =
          expectR (hyb (t + 1) b₀) (fun y => (Δ xs y) ^ r) := by
      intro r hr xs
      obtain ⟨q, hq⟩ := hΔ_poly xs
      simp_rw [hq]
      rw [hD1, hD2]
      exact kWiseIndep_poly_moment_eq (h4d b₀) (Nat.mul_le_mul_right d hr) q
    unfold blockDist
    rw [expectR_mapDist, expectR_mapDist]
    simp_rw [hdecomp]
    have hstep_le := lindeberg_piDist_step (hyb t) (hyb (t + 1)) b₀ hother A Δ ψ hA_indep
      hΔ_indep (by simpa using hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide))
    have h4_bound : ∀ D : Fin L → FinDist (Fin n → Bool),
        (∀ b : Fin L, KWiseIndep (D b) (4 * d)) →
        expectR (piDist D) (fun xs => (Δ xs (xs b₀)) ^ 4) ≤
          (9 : ℝ) ^ d * (∑ i ∈ B₀, p.influence i) ^ 2 := by
      intro D hD
      have hΔ_eq : ∀ xs, Δ xs (xs b₀) = pΔ.eval (combineBuckets h xs) := fun xs => by
        dsimp only [Δ]; rw [Function.update_eq_self]
      simp_rw [hΔ_eq]
      rw [← expectR_mapDist (combineBuckets h) (piDist D) (fun x => (pΔ.eval x) ^ 4)]
      change expectR (blockDist h D) (fun x => (pΔ.eval x) ^ 4) ≤ _
      rw [kWiseIndep_poly_moment_eq (kWiseIndep_blockDist h D hD) le_rfl pΔ]
      refine le_trans (bonami_fourth_moment_le pΔ) ?_
      rw [pΔ.expectR_unif_sq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum_le : ∑ S : Finset (Fin n), (pΔ.coeff S) ^ 2 ≤ ∑ i ∈ B₀, p.influence i := by
        unfold MultilinearPoly.influence
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun S _ => ?_
        dsimp only [pΔ]
        by_cases hd : Disjoint S B₀
        · simp only [hd, ↓reduceIte, sq, mul_zero]
          exact Finset.sum_nonneg fun i _ => by
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]; exact mul_self_nonneg (p.coeff S)
            · simp only [hi, ↓reduceIte]; exact le_refl (0 : ℝ)
        · simp only [hd, ↓reduceIte]
          have hne : (S ∩ B₀).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            exact hd (Finset.disjoint_iff_inter_eq_empty.mpr hempty)
          obtain ⟨i₀, hi₀⟩ := hne
          have hiS : i₀ ∈ S := (Finset.mem_inter.mp hi₀).1
          have hiB : i₀ ∈ B₀ := (Finset.mem_inter.mp hi₀).2
          calc
            (p.coeff S) ^ 2 = (if i₀ ∈ S then (p.coeff S) ^ 2 else 0) := by simp [hiS]
            _ ≤ ∑ i ∈ B₀, if i ∈ S then (p.coeff S) ^ 2 else 0 :=
                Finset.single_le_sum (f := fun i => if i ∈ S then (p.coeff S) ^ 2 else 0)
                  (fun i _ => by
                    by_cases hi : i ∈ S
                    · simp only [hi, ↓reduceIte]; exact sq_nonneg (p.coeff S)
                    · simp only [hi, ↓reduceIte]; exact le_refl (0 : ℝ)) hiB
      have hnn : 0 ≤ ∑ S : Finset (Fin n), (pΔ.coeff S) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have h4a := h4_bound (hyb t) (fun b => by
      dsimp only [hyb]; split_ifs; exact kWiseIndep_unif n (4 * d); exact h4d b)
    have h4b := h4_bound (hyb (t + 1)) (fun b => by
      dsimp only [hyb]; split_ifs; exact kWiseIndep_unif n (4 * d); exact h4d b)
    calc
      _ ≤ ψ.C₄ * (expectR (piDist (hyb t)) (fun xs => (Δ xs (xs b₀)) ^ 4) +
            expectR (piDist (hyb (t + 1))) (fun xs => (Δ xs (xs b₀)) ^ 4)) := hstep_le
      _ ≤ ψ.C₄ * ((9 : ℝ) ^ d * (∑ i ∈ B₀, p.influence i) ^ 2 +
            (9 : ℝ) ^ d * (∑ i ∈ B₀, p.influence i) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h4a h4b) ψ.C₄_nonneg
      _ = 2 * ψ.C₄ * (9 : ℝ) ^ d * (∑ i ∈ B₀, p.influence i) ^ 2 := by ring
  have htele : ∀ m (hm : m ≤ L),
      |expectR (blockDist h (hyb 0)) (fun x => ψ.f (p.eval x)) -
        expectR (blockDist h (hyb m)) (fun x => ψ.f (p.eval x))| ≤
        2 * ψ.C₄ * (9 : ℝ) ^ d * ∑ b ∈ Finset.univ.filter (fun b : Fin L => b.1 < m),
          (∑ i ∈ Finset.univ.filter (fun i => h i = b), p.influence i) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hlt : m < L := Nat.lt_of_succ_le hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hstep m hlt
        have hsplit_set : Finset.univ.filter (fun b : Fin L => b.1 < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter (fun b : Fin L => b.1 < m)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnin : (⟨m, hlt⟩ : Fin L) ∉ Finset.univ.filter (fun b : Fin L => b.1 < m) := by simp
        rw [hsplit_set, Finset.sum_insert hnin, mul_add]
        have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c => by
          simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)
        linarith [htri (expectR (blockDist h (hyb 0)) (fun x => ψ.f (p.eval x)))
          (expectR (blockDist h (hyb m)) (fun x => ψ.f (p.eval x)))
          (expectR (blockDist h (hyb (m + 1))) (fun x => ψ.f (p.eval x)))]
  have hfinal := htele L le_rfl
  rw [hhyb0, hhybL] at hfinal
  have hall : Finset.univ.filter (fun b : Fin L => b.1 < L) = Finset.univ := by
    ext b; simp [b.isLt]
  rw [hall] at hfinal
  exact hfinal

/-- Central binomial bound `(C(2m, m) / 2^(2m))^2 ≤ 1 / (2m + 1)` by elementary induction. -/
theorem central_binom_sq_le (m : Nat) :
    ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hrec : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * (2 * (m : ℝ) + 2) =
          (Nat.choose (2 * m) m : ℝ) * 4 * (2 * (m : ℝ) + 1) := by
        have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
            Nat.choose (2 * m + 1) m * (2 * m + 2) := by
          have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
          rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, Nat.mul_comm] at h
          exact h.symm
        have h2 : Nat.choose (2 * m + 1) m * (m + 1) =
            Nat.choose (2 * m) m * (2 * m + 1) := by
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            simpa [show 2 * m + 1 - m = m + 1 by omega] using this
          have h3 := Nat.add_one_mul_choose_eq (2 * m) m
          rw [hsym, Nat.mul_comm (2 * m + 1)] at h3
          exact h3.symm
        have hnat : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
            Nat.choose (2 * m) m * 2 * (2 * m + 1) := by
          have hmul : Nat.choose (2 * m + 2) (m + 1) * (m + 1) * (m + 1) =
              Nat.choose (2 * m) m * 2 * (2 * m + 1) * (m + 1) := by
            calc
              Nat.choose (2 * m + 2) (m + 1) * (m + 1) * (m + 1)
                  = Nat.choose (2 * m + 1) m * (2 * m + 2) * (m + 1) := by rw [h1]
              _ = Nat.choose (2 * m + 1) m * (m + 1) * (2 * m + 2) := by ring
              _ = Nat.choose (2 * m) m * (2 * m + 1) * (2 * m + 2) := by rw [h2]
              _ = Nat.choose (2 * m) m * 2 * (2 * m + 1) * (m + 1) := by ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul
        have hcast : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m : ℝ) + 1) =
            (Nat.choose (2 * m) m : ℝ) * 2 * (2 * (m : ℝ) + 1) := by exact_mod_cast hnat
        linarith
      have hratio : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) =
          ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) *
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
        have hpow : (2 : ℝ) ^ (2 * (m + 1)) = (2 : ℝ) ^ (2 * m) * 4 := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num
        have hne1 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
        have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
        rw [hpow]
        field_simp
        linarith
      rw [hratio, mul_pow]
      have hpos1 : 0 < 2 * (m : ℝ) + 1 := by positivity
      have hpos2 : 0 < 2 * (m : ℝ) + 2 := by positivity
      have hpos3 : 0 < 2 * ((m : ℝ) + 1) + 1 := by positivity
      calc
        ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 *
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2
            ≤ (1 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right ih (sq_nonneg _)
        _ = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ^ 2 := by field_simp
        _ ≤ 1 / (2 * ((m : ℝ) + 1) + 1) := by
              rw [div_le_div_iff₀ (by positivity) hpos3]
              nlinarith
        _ = 1 / (2 * ((m + 1 : Nat) : ℝ) + 1) := by push_cast; ring

/-- Every binomial probability `C(M, k) / 2^M` is at most `1 / √M` for every `M ≥ 1`. -/
theorem binom_div_two_pow_le_inv_sqrt {M : Nat} (hM : 1 ≤ M) (k : Nat) :
    (Nat.choose M k : ℝ) / (2 : ℝ) ^ M ≤ 1 / Real.sqrt M := by
  have hle_mid : Nat.choose M k ≤ Nat.choose M (M / 2) := Nat.choose_le_middle k M
  have hsq : ((Nat.choose M (M / 2) : ℝ) / (2 : ℝ) ^ M) ^ 2 ≤ 1 / (M : ℝ) := by
    rcases Nat.even_or_odd M with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hM2 : M = 2 * m := by omega
      subst hM2
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv]
      refine le_trans (central_binom_sq_le m) ?_
      refine div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hM) ?_
      push_cast; linarith
    · subst hm
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hpas : Nat.choose (2 * m + 1) m ≤ 2 * Nat.choose (2 * m) m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · norm_num
        · cases m with
          | zero => exact absurd rfl hm0
          | succ m' =>
              have h1 : Nat.choose (2 * (m' + 1) + 1) (m' + 1) =
                  Nat.choose (2 * (m' + 1)) m' + Nat.choose (2 * (m' + 1)) (m' + 1) :=
                Nat.choose_succ_succ (2 * (m' + 1)) m'
              have h2 : Nat.choose (2 * (m' + 1)) m' ≤ Nat.choose (2 * (m' + 1)) (m' + 1) := by
                have := Nat.choose_le_middle m' (2 * (m' + 1))
                simpa [show 2 * (m' + 1) / 2 = m' + 1 by omega] using this
              omega
      have hle_r : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) ≤
          (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) := by
        rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : (Nat.choose (2 * m + 1) m : ℝ) ≤ 2 * (Nat.choose (2 * m) m : ℝ) := by
          exact_mod_cast hpas
        have hp : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
        nlinarith
      have hnn : 0 ≤ (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by positivity
      calc
        ((Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1)) ^ 2
            ≤ ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 := by nlinarith
        _ ≤ 1 / (2 * (m : ℝ) + 1) := central_binom_sq_le m
        _ = 1 / ((2 * m + 1 : Nat) : ℝ) := by push_cast; rfl
  have h1 : (Nat.choose M k : ℝ) / (2 : ℝ) ^ M ≤ (Nat.choose M (M / 2) : ℝ) / (2 : ℝ) ^ M :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle_mid) (by positivity)
  have h2 : (Nat.choose M (M / 2) : ℝ) / (2 : ℝ) ^ M ≤ 1 / Real.sqrt M := by
    have hsq_rhs : (1 / Real.sqrt M) ^ 2 = 1 / (M : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    rw [← hsq_rhs] at hsq
    have hnn1 : 0 ≤ (Nat.choose M (M / 2) : ℝ) / (2 : ℝ) ^ M := by positivity
    have hnn2 : 0 ≤ 1 / Real.sqrt M := by positivity
    nlinarith
  exact le_trans h1 h2

/-- **Binomial Interval Anti-Concentration:**
For `K ≥ 1` i.i.d. uniform `±1` signs and any real interval `[lo, hi]` with `lo ≤ hi`,
`Pr_U[∑_{j : Fin K} pm (z j) ∈ [lo, hi]] ≤ ((hi - lo) / 2 + 1) / √K`. -/
theorem binomial_interval_prob_le {K : Nat} (hK : 1 ≤ K) {lo hi : ℝ} (hlo : lo ≤ hi) :
    letI := Classical.decPred (fun z : Fin K → Bool =>
      lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi)
    probEventR (unifDist (Fin K → Bool))
      (fun z => decide (lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi)) ≤
      ((hi - lo) / 2 + 1) / Real.sqrt K := by
  classical
  let countTrue : (Fin K → Bool) → Nat := fun z => (Finset.univ.filter (fun j => z j = true)).card
  have hsum_pm : ∀ z : Fin K → Bool,
      (∑ j : Fin K, pm (z j)) = 2 * (countTrue z : ℝ) - (K : ℝ) := by
    intro z
    have h1 : ∑ j : Fin K, pm (z j) =
        ∑ j : Fin K, ((if z j = true then (2 : ℝ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases z j <;> norm_num [pm]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    dsimp only [countTrue]
    ring
  let goodK : Finset (Fin (K + 1)) :=
    Finset.univ.filter (fun k : Fin (K + 1) =>
      lo ≤ 2 * (k.1 : ℝ) - (K : ℝ) ∧ 2 * (k.1 : ℝ) - (K : ℝ) ≤ hi)
  have hcard_goodK : (goodK.card : ℝ) ≤ (hi - lo) / 2 + 1 := by
    by_cases hempty : goodK = ∅
    · rw [hempty]; simp; linarith
    · have hne : goodK.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      let kmin := goodK.min' hne
      let kmax := goodK.max' hne
      have hmin_mem : kmin ∈ goodK := Finset.min'_mem goodK hne
      have hmax_mem : kmax ∈ goodK := Finset.max'_mem goodK hne
      have hlo_min : lo ≤ 2 * (kmin.1 : ℝ) - (K : ℝ) := (Finset.mem_filter.mp hmin_mem).2.1
      have hhi_max : 2 * (kmax.1 : ℝ) - (K : ℝ) ≤ hi := (Finset.mem_filter.mp hmax_mem).2.2
      have hsub : goodK.image Fin.val ⊆ Finset.Icc kmin.1 kmax.1 := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le goodK k hk, Finset.le_max' goodK k hk⟩
      have hmin_le_max : kmin.1 ≤ kmax.1 := Finset.min'_le goodK kmax hmax_mem
      have hcard_le : goodK.card ≤ kmax.1 - kmin.1 + 1 := by
        have h1 : goodK.card = (goodK.image Fin.val).card :=
          (Finset.card_image_of_injective goodK Fin.val_injective).symm
        rw [h1]
        have h2 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h2
        omega
      have hcard_r : (goodK.card : ℝ) ≤ (kmax.1 : ℝ) - (kmin.1 : ℝ) + 1 := by
        have hcast : (goodK.card : ℝ) ≤ ((kmax.1 - kmin.1 + 1 : Nat) : ℝ) := by
          exact_mod_cast hcard_le
        rw [Nat.cast_add, Nat.cast_sub hmin_le_max, Nat.cast_one] at hcast
        exact hcast
      linarith
  have hfiber : ∀ k : Fin (K + 1),
      (Finset.univ.filter (fun z : Fin K → Bool => countTrue z = k.1)).card = Nat.choose K k.1 := by
    intro k
    let e : {z : Fin K → Bool // countTrue z = k.1} ≃
        {S : Finset (Fin K) // S.card = k.1} :=
      { toFun := fun z => ⟨Finset.univ.filter (fun j => z.1 j = true), z.2⟩
        invFun := fun S => ⟨fun j => decide (j ∈ S.1), by
          dsimp only [countTrue]
          have h : Finset.univ.filter (fun j : Fin K => decide (j ∈ S.1) = true) = S.1 := by
            ext j; simp
          rw [h, S.2]⟩
        left_inv := fun z => by ext j; simp
        right_inv := fun S => by ext j; simp }
    have h1 : (Finset.univ.filter (fun z : Fin K → Bool => countTrue z = k.1)).card =
        Fintype.card {z : Fin K → Bool // countTrue z = k.1} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e]
    have h2 : Fintype.card {S : Finset (Fin K) // S.card = k.1} =
        (Finset.powersetCard k.1 (Finset.univ : Finset (Fin K))).card := by
      rw [Fintype.card_subtype]
      congr 1; ext S; simp [Finset.mem_powersetCard]
    rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [probEventR_eq_expectR, expectR_unifDist]
  have hcard_cube : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by
    simp [Fintype.card_pi]
  rw [hcard_cube]
  have hsplit_sum :
      (∑ z : Fin K → Bool,
          if decide (lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi) = true
          then (1 : ℝ) else 0) =
        ∑ k ∈ goodK, (Nat.choose K k.1 : ℝ) := by
    have hlt : ∀ z : Fin K → Bool, countTrue z < K + 1 := fun z => by
      have : countTrue z ≤ K := by
        calc
          countTrue z ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
          _ = K := by simp
      omega
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin K → Bool)))
      (g := fun z => (⟨countTrue z, hlt z⟩ : Fin (K + 1)))]
    have hsub_eq :
        (∑ k : Fin (K + 1), ∑ z ∈ Finset.univ.filter (fun z : Fin K → Bool =>
            (⟨countTrue z, hlt z⟩ : Fin (K + 1)) = k),
            if decide (lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi) = true
            then (1 : ℝ) else 0) =
          ∑ k ∈ goodK, ∑ z ∈ Finset.univ.filter (fun z : Fin K → Bool =>
            (⟨countTrue z, hlt z⟩ : Fin (K + 1)) = k),
            if decide (lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi) = true
            then (1 : ℝ) else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ goodK) fun k _ hnot => ?_
      refine Finset.sum_eq_zero fun z hz => ?_
      have hcz : countTrue z = k.1 := congrArg Fin.val (Finset.mem_filter.mp hz).2
      have hbad : ¬ (lo ≤ 2 * (k.1 : ℝ) - (K : ℝ) ∧ 2 * (k.1 : ℝ) - (K : ℝ) ≤ hi) := by
        simpa [goodK] using hnot
      rw [hsum_pm z, hcz]
      simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsub_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_cond : lo ≤ 2 * (k.1 : ℝ) - (K : ℝ) ∧ 2 * (k.1 : ℝ) - (K : ℝ) ≤ hi :=
      (Finset.mem_filter.mp hk).2
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : Fin K → Bool => (⟨countTrue z, hlt z⟩ : Fin (K + 1)) = k),
        (if decide (lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi) = true
          then (1 : ℝ) else 0) = 1 := by
      intro z hz
      have hcz : countTrue z = k.1 := congrArg Fin.val (Finset.mem_filter.mp hz).2
      rw [hsum_pm z, hcz]
      simp only [hk_cond, and_self, decide_true, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfeq : Finset.univ.filter (fun z : Fin K → Bool => (⟨countTrue z, hlt z⟩ : Fin (K + 1)) = k) =
        Finset.univ.filter (fun z : Fin K → Bool => countTrue z = k.1) := by
      ext z; simp [Fin.ext_iff]
    rw [hfeq, hfiber k]
  have hgoal :
      (∑ k ∈ goodK, (Nat.choose K k.1 : ℝ)) / (2 : ℝ) ^ K ≤ ((hi - lo) / 2 + 1) / Real.sqrt K := by
    rw [Finset.sum_div]
    calc
      ∑ k ∈ goodK, (Nat.choose K k.1 : ℝ) / (2 : ℝ) ^ K
          ≤ ∑ _k ∈ goodK, 1 / Real.sqrt K :=
            Finset.sum_le_sum fun k _ => binom_div_two_pow_le_inv_sqrt hK k.1
      _ = (goodK.card : ℝ) / Real.sqrt K := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ((hi - lo) / 2 + 1) / Real.sqrt K :=
            div_le_div_of_nonneg_right hcard_goodK (Real.sqrt_nonneg _)
  let P : (Fin K → Bool) → Prop := fun z => lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi
  have hlhs_eq :
      (∑ x : Fin K → Bool,
          if @decide (P x) (Classical.decPred P x) = true then (1 : ℝ) else 0) =
        ∑ k ∈ goodK, (Nat.choose K k.1 : ℝ) := by
    rw [← hsplit_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hd : @decide (P z) (Classical.decPred P z) = decide (P z) := by congr 1
    rw [hd]
  change (∑ x : Fin K → Bool,
      if @decide (P x) (Classical.decPred P x) = true then (1 : ℝ) else 0) / (2 : ℝ) ^ K ≤ _
  rw [hlhs_eq]
  exact hgoal

private theorem binom_smoothBump_bound {M K : Nat} (hM_pos : (0 : ℝ) < (M : ℝ)) (hK_pos : 1 ≤ K)
    {a δ : ℝ} (hδ : 0 < δ) (hK_ge : 9 / 10 * (M : ℝ) ≤ (K : ℝ)) (hM_gt2 : 8 / δ ^ 2 < (M : ℝ)) :
    expectR (unifDist (Fin K → Bool))
      (fun z => (smoothBumpTest (a := a - δ / 2) (δ := 2 * δ) (by linarith)).f
        ((1 / Real.sqrt M) * ∑ j : Fin K, pm (z j))) ≤ 4 * δ := by
  let ψ := smoothBumpTest (a := a - δ / 2) (δ := 2 * δ) (by linarith)
  let lo : ℝ := (a - 5 / 2 * δ) * Real.sqrt M
  let hi : ℝ := (a + 7 / 2 * δ) * Real.sqrt M
  have hlo_le : lo ≤ hi := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  let P : (Fin K → Bool) → Prop := fun z => lo ≤ ∑ j : Fin K, pm (z j) ∧ ∑ j : Fin K, pm (z j) ≤ hi
  let _ : DecidablePred P := Classical.decPred P
  have hdom :
      expectR (unifDist (Fin K → Bool)) (fun z => ψ.f ((1 / Real.sqrt M) * ∑ j : Fin K, pm (z j))) ≤
        probEventR (unifDist (Fin K → Bool)) (fun z => decide (P z)) := by
    rw [probEventR_eq_expectR]
    refine expectR_mono (unifDist (Fin K → Bool)) fun z => ?_
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    by_cases hin : P z
    · rw [decide_eq_true hin, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      exact (smoothBump_bounds (by linarith) _).2
    · rw [decide_eq_false hin, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true)]
      have hout : (1 / Real.sqrt M) * ∑ j : Fin K, pm (z j) ≤ (a - δ / 2) - 2 * δ ∨
          (a - δ / 2) + 2 * (2 * δ) ≤ (1 / Real.sqrt M) * ∑ j : Fin K, pm (z j) := by
        have hnot : ¬ lo ≤ ∑ j : Fin K, pm (z j) ∨ ¬ ∑ j : Fin K, pm (z j) ≤ hi := by
          dsimp only [P] at hin; tauto
        rcases hnot with h1 | h2
        · left
          have hlt : ∑ j : Fin K, pm (z j) < lo := lt_of_not_ge h1
          dsimp only [lo] at hlt
          rw [one_div_mul_eq_div, div_le_iff₀ hsqrt_pos]; linarith
        · right
          have hgt : hi < ∑ j : Fin K, pm (z j) := lt_of_not_ge h2
          dsimp only [hi] at hgt
          rw [one_div_mul_eq_div, le_div_iff₀ hsqrt_pos]; linarith
      rw [show ψ.f ((1 / Real.sqrt M) * ∑ j : Fin K, pm (z j)) = 0 from
        smoothBump_eq_zero_outside (by linarith) hout]
  have hbin := binomial_interval_prob_le hK_pos hlo_le
  refine le_trans hdom (le_trans hbin ?_)
  have hhi_sub : (hi - lo) / 2 = 3 * δ * Real.sqrt M := by dsimp only [lo, hi]; ring
  rw [hhi_sub]
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK_pos)
  have hratio : Real.sqrt M / Real.sqrt K ≤ 11 / 10 := by
    rw [div_le_iff₀ hsqrtK_pos]
    have hsq : (Real.sqrt M) ^ 2 ≤ (11 / 10 * Real.sqrt K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hM_pos), Real.sq_sqrt (Nat.cast_nonneg K)]; linarith
    nlinarith [Real.sqrt_nonneg (M : ℝ), Real.sqrt_nonneg (K : ℝ)]
  have hinvK : 1 / Real.sqrt K ≤ δ / 2 := by
    rw [div_le_iff₀ hsqrtK_pos]
    have h1 : 8 < (M : ℝ) * δ ^ 2 := (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hM_gt2
    have h2 : (9 / 10 : ℝ) * ((M : ℝ) * δ ^ 2) ≤ (K : ℝ) * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hK_ge (sq_nonneg δ)
      linarith
    have hsq : (1 : ℝ) ^ 2 ≤ (δ / 2 * Real.sqrt K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; nlinarith
    have hnn : 0 ≤ δ / 2 * Real.sqrt K := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith
  have hsplit_div : (3 * δ * Real.sqrt M + 1) / Real.sqrt K =
      3 * δ * (Real.sqrt M / Real.sqrt K) + 1 / Real.sqrt K := by ring
  rw [hsplit_div]; nlinarith

private theorem lindeberg_quantized_to_binom {n M K : Nat} (hM_pos : (0 : ℝ) < (M : ℝ))
    (v : Fin n → ℝ) (blockOf : Fin n → Finset (Fin K))
    (hblock_disj : Pairwise fun i₁ i₂ : Fin n => Disjoint (blockOf i₁) (blockOf i₂))
    (hblock_cover : Finset.univ.biUnion blockOf = (Finset.univ : Finset (Fin K)))
    (hv_sq : ∀ i : Fin n, (v i) ^ 2 = ((blockOf i).card : ℝ) / (M : ℝ)) (ψ : SmoothTestFn) :
    |expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (∑ i : Fin n, v i * pm (x i))) -
      expectR (unifDist (Fin K → Bool))
        (fun z => ψ.f ((1 / Real.sqrt M) * ∑ j : Fin K, pm (z j)))| ≤
      4 * ψ.C₄ * ∑ i : Fin n, (v i) ^ 4 := by
  let Z : Fin n → (Fin K → Bool) → ℝ := fun i z =>
    ∑ j ∈ blockOf i, (1 / Real.sqrt M) * pm (z j)
  have hsumZ : ∀ z : Fin K → Bool,
      (∑ i : Fin n, Z i z) = (1 / Real.sqrt M) * ∑ j : Fin K, pm (z j) := fun z => by
    dsimp only [Z]
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hblock_disj hne), hblock_cover, Finset.mul_sum]
  let U := prodDist (unifDist (Fin n → Bool)) (unifDist (Fin K → Bool))
  let hyb : Nat → ((Fin n → Bool) × (Fin K → Bool)) → ℝ := fun t xz =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < t), Z i xz.2) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => t ≤ i.1), v i * pm (xz.1 i))
  have hhyb0 : expectR U (fun xz => ψ.f (hyb 0 xz)) =
      expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (∑ i : Fin n, v i * pm (x i))) := by
    rw [expectR_prodDist]
    refine congrArg (expectR (unifDist (Fin n → Bool))) (funext fun x => ?_)
    have hconst : ∀ z : Fin K → Bool, hyb 0 (x, z) = ∑ i : Fin n, v i * pm (x i) := fun z => by
      dsimp only [hyb]
      rw [show Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ by ext i; simp,
        show Finset.univ.filter (fun i : Fin n => 0 ≤ i.1) = Finset.univ by ext i; simp,
        Finset.sum_empty, zero_add]
    simp_rw [hconst, expectR_const]
  have hhybn : expectR U (fun xz => ψ.f (hyb n xz)) =
      expectR (unifDist (Fin K → Bool)) (fun z => ψ.f ((1 / Real.sqrt M) * ∑ j : Fin K, pm (z j))) := by
    rw [expectR_prodDist]
    have hconst : ∀ x z, hyb n (x, z) = (1 / Real.sqrt M) * ∑ j : Fin K, pm (z j) := fun x z => by
      dsimp only [hyb]
      rw [show Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ by ext i; simp [i.isLt],
        show Finset.univ.filter (fun i : Fin n => n ≤ i.1) = ∅ by ext i; simp [Nat.not_le.mpr i.isLt],
        Finset.sum_empty, add_zero, hsumZ]
    simp_rw [hconst, expectR_const]
  have hlind_step : ∀ t (ht : t < n),
      |expectR U (fun xz => ψ.f (hyb t xz)) - expectR U (fun xz => ψ.f (hyb (t + 1) xz))| ≤
        4 * ψ.C₄ * (v ⟨t, ht⟩) ^ 4 := by
    intro t ht
    let i₀ : Fin n := ⟨t, ht⟩
    let A : ((Fin n → Bool) × (Fin K → Bool)) → ℝ := fun xz =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < t), Z i xz.2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => t + 1 ≤ i.1), v i * pm (xz.1 i))
    have hht : ∀ xz, hyb t xz = A xz + v i₀ * pm (xz.1 i₀) := fun xz => by
      dsimp only [hyb, A]
      have hs : Finset.univ.filter (fun i : Fin n => t ≤ i.1) =
          insert i₀ (Finset.univ.filter (fun i : Fin n => t + 1 ≤ i.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; dsimp [i₀]; omega
      rw [hs, Finset.sum_insert (by simp [i₀])]; ring
    have hht1 : ∀ xz, hyb (t + 1) xz = A xz + Z i₀ xz.2 := fun xz => by
      dsimp only [hyb, A]
      have hs : Finset.univ.filter (fun i : Fin n => i.1 < t + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin n => i.1 < t)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; dsimp [i₀]; omega
      rw [hs, Finset.sum_insert (by simp [i₀])]; ring
    let T : ((Fin n → Bool) × (Fin K → Bool)) → ℝ → ℝ := fun xz Δ =>
      ψ.f (A xz) + ψ.f₁ (A xz) * Δ + ψ.f₂ (A xz) * Δ ^ 2 / 2 + ψ.f₃ (A xz) * Δ ^ 3 / 6
    have hfacX : ∀ (g : ℝ → ℝ) (r : Nat),
        expectR U (fun xz => g (A xz) * (v i₀ * pm (xz.1 i₀)) ^ r) =
          expectR U (fun xz => g (A xz)) *
            expectR (unifDist Bool) (fun b => (v i₀ * pm b) ^ r) := by
      intro g r
      rw [expectR_prodDist, expectR_prodDist]
      have hswap : ∀ (h : (Fin n → Bool) → (Fin K → Bool) → ℝ),
          expectR (unifDist (Fin n → Bool)) (fun x => expectR (unifDist (Fin K → Bool)) (h x)) =
            expectR (unifDist (Fin K → Bool)) (fun z => expectR (unifDist (Fin n → Bool)) (fun x => h x z)) := by
        intro h; unfold expectR; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hswap, hswap, ← expectR_mul_const]
      refine congrArg (expectR (unifDist (Fin K → Bool))) (funext fun z => ?_)
      have hA_x : ∀ x b, A (Function.update x i₀ b, z) = A (x, z) := fun x b => by
        dsimp only [A]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := by
          intro heq; have := (Finset.mem_filter.mp hi).2; subst heq; dsimp [i₀] at this; omega
        rw [Function.update_of_ne hne]
      have hsplit := expectR_piDist_split_coord (fun _ : Fin n => unifDist Bool) i₀
        (fun x => g (A (x, z)) * (v i₀ * pm (x i₀)) ^ r)
      rw [piDist_unif] at hsplit; rw [hsplit]
      simp_rw [hA_x, Function.update_self, expectR_const_mul, expectR_mul_const]
    have hfacZ : ∀ (g : ℝ → ℝ) (r : Nat),
        expectR U (fun xz => g (A xz) * (Z i₀ xz.2) ^ r) =
          expectR U (fun xz => g (A xz)) *
            expectR (unifDist (Fin K → Bool)) (fun z => (Z i₀ z) ^ r) := by
      intro g r
      rw [expectR_prodDist, expectR_prodDist, ← expectR_mul_const]
      refine congrArg (expectR (unifDist (Fin n → Bool))) (funext fun x => ?_)
      let eZ : ((blockOf i₀ → Bool) × ({j : Fin K // j ∉ blockOf i₀} → Bool)) ≃ (Fin K → Bool) :=
        { toFun := fun ⟨y1, y2⟩ j => if hj : j ∈ blockOf i₀ then y1 ⟨j, hj⟩ else y2 ⟨j, hj⟩
          invFun := fun z => (fun j => z j.1, fun j => z j.1)
          left_inv := fun ⟨y1, y2⟩ => by ext j <;> simp [j.2]
          right_inv := fun z => by funext j; by_cases hj : j ∈ blockOf i₀ <;> simp [hj] }
      have hA_z : ∀ y1 y2, A (x, eZ (y1, y2)) = A (x, eZ (fun _ => false, y2)) := fun y1 y2 => by
        dsimp only [A]; congr 1
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ i₀ := by
          intro heq; have := (Finset.mem_filter.mp hi).2; subst heq; dsimp [i₀] at this; omega
        simp [eZ, Finset.disjoint_left.mp (hblock_disj hne) hj]
      have hZ_z : ∀ y1 y2, Z i₀ (eZ (y1, y2)) = Z i₀ (eZ (y1, fun _ => false)) := fun y1 y2 => by
        dsimp only [Z]; exact Finset.sum_congr rfl fun j hj => by simp [eZ, hj]
      have hprod_unif : ∀ (F : (Fin K → Bool) → ℝ),
          expectR (unifDist (Fin K → Bool)) F =
            expectR (prodDist (unifDist (blockOf i₀ → Bool))
              (unifDist ({j : Fin K // j ∉ blockOf i₀} → Bool))) (fun p => F (eZ p)) := by
        intro F; rw [expectR_unifDist]
        have hcard := (Fintype.card_congr eZ).symm
        rw [← Equiv.sum_comp eZ F, hcard]; unfold expectR prodDist unifDist; dsimp only
        rw [Fintype.card_prod]; push_cast; rw [div_eq_inv_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hprod_unif, hprod_unif, hprod_unif]; simp_rw [hA_z, hZ_z]
      let P1 := prodDist (unifDist (blockOf i₀ → Bool))
        (unifDist ({j : Fin K // j ∉ blockOf i₀} → Bool))
      have h1 := expectR_prodDist_mul (unifDist (blockOf i₀ → Bool))
        (unifDist ({j : Fin K // j ∉ blockOf i₀} → Bool))
        (fun y1 => (Z i₀ (eZ (y1, fun _ => false))) ^ r)
        (fun y2 => g (A (x, eZ (fun _ => false, y2))))
      have h2 : expectR P1 (fun p => g (A (x, eZ (fun _ => false, p.2)))) =
          expectR (unifDist ({j : Fin K // j ∉ blockOf i₀} → Bool))
            (fun y2 => g (A (x, eZ (fun _ => false, y2)))) := by
        dsimp only [P1]; rw [expectR_prodDist]; simp only [expectR_const]
      have h3 : expectR P1 (fun p => (Z i₀ (eZ (p.1, fun _ => false))) ^ r) =
          expectR (unifDist (blockOf i₀ → Bool))
            (fun y1 => (Z i₀ (eZ (y1, fun _ => false))) ^ r) := by
        dsimp only [P1]; rw [expectR_prodDist]; simp only [expectR_const]
      change expectR P1 (fun p => g (A (x, eZ (fun _ => false, p.2))) *
          (Z i₀ (eZ (p.1, fun _ => false))) ^ r) =
        expectR P1 (fun p => g (A (x, eZ (fun _ => false, p.2)))) *
          expectR P1 (fun p => (Z i₀ (eZ (p.1, fun _ => false))) ^ r)
      rw [h2, h3]
      calc
        expectR P1 (fun p => g (A (x, eZ (fun _ => false, p.2))) *
            (Z i₀ (eZ (p.1, fun _ => false))) ^ r)
            = expectR P1 (fun p => (Z i₀ (eZ (p.1, fun _ => false))) ^ r *
                g (A (x, eZ (fun _ => false, p.2)))) :=
              congrArg (expectR P1) (funext fun p => mul_comm _ _)
        _ = _ := by rw [h1, mul_comm]
    have hm1X : expectR (unifDist Bool) (fun b => (v i₀ * pm b) ^ 1) = 0 := by
      rw [expectR_unifDist]; simp [pm]
    have hm2X : expectR (unifDist Bool) (fun b => (v i₀ * pm b) ^ 2) = (v i₀) ^ 2 := by
      rw [expectR_unifDist]; simp [pm]
    have hm3X : expectR (unifDist Bool) (fun b => (v i₀ * pm b) ^ 3) = 0 := by
      rw [expectR_unifDist]; simp [pm]; ring
    have hm4X : expectR (unifDist Bool) (fun b => (v i₀ * pm b) ^ 4) = (v i₀) ^ 4 := by
      rw [expectR_unifDist]; simp [pm]; ring
    let wZ : Fin K → ℝ := fun j => if j ∈ blockOf i₀ then 1 / Real.sqrt M else 0
    have hZ_eq : ∀ z : Fin K → Bool, Z i₀ z = ∑ j : Fin K, wZ j * pm (z j) := fun z => by
      dsimp only [Z, wZ]
      have hite : ∀ j : Fin K, (if j ∈ blockOf i₀ then 1 / Real.sqrt M else 0) * pm (z j) =
          if j ∈ blockOf i₀ then (1 / Real.sqrt M) * pm (z j) else 0 := fun j => by
        by_cases hj : j ∈ blockOf i₀ <;> simp [hj]
      simp_rw [hite, ← Finset.sum_filter]
      rw [show Finset.univ.filter (fun j : Fin K => j ∈ blockOf i₀) = blockOf i₀ by ext j; simp]
    have hZ_neg : ∀ z : Fin K → Bool, Z i₀ (fun j => !(z j)) = -Z i₀ z := fun z => by
      dsimp only [Z]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by cases z j <;> norm_num [pm]
    have hZ_odd : ∀ m : Nat, Odd m → expectR (unifDist (Fin K → Bool)) (fun z => (Z i₀ z) ^ m) = 0 := by
      intro m hm
      let flipAll : (Fin K → Bool) ≃ (Fin K → Bool) :=
        { toFun := fun z j => !(z j), invFun := fun z j => !(z j),
          left_inv := fun z => by funext j; simp, right_inv := fun z => by funext j; simp }
      have hsum : ∑ z : Fin K → Bool, (Z i₀ z) ^ m = -(∑ z : Fin K → Bool, (Z i₀ z) ^ m) := by
        calc
          ∑ z : Fin K → Bool, (Z i₀ z) ^ m = ∑ z : Fin K → Bool, (Z i₀ (flipAll z)) ^ m :=
            (Equiv.sum_comp flipAll _).symm
          _ = ∑ z : Fin K → Bool, -(Z i₀ z) ^ m := Finset.sum_congr rfl fun z _ => by
              rw [show Z i₀ (flipAll z) = -Z i₀ z from hZ_neg z, hm.neg_pow]
          _ = -(∑ z : Fin K → Bool, (Z i₀ z) ^ m) :=
              Finset.sum_neg_distrib (f := fun z : Fin K → Bool => (Z i₀ z) ^ m)
      rw [expectR_unifDist, show ∑ z : Fin K → Bool, (Z i₀ z) ^ m = 0 by linarith, zero_div]
    have hwZ_sq : ∑ j : Fin K, (wZ j) ^ 2 = (v i₀) ^ 2 := by
      dsimp only [wZ]; rw [hv_sq i₀]
      have hite : ∀ j : Fin K, (if j ∈ blockOf i₀ then (1 / Real.sqrt M) else 0) ^ 2 =
          if j ∈ blockOf i₀ then (1 / (M : ℝ)) else 0 := fun j => by
        by_cases hj : j ∈ blockOf i₀
        · simp only [hj, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt (le_of_lt hM_pos)]
        · simp [hj]
      simp_rw [hite, ← Finset.sum_filter]
      rw [show Finset.univ.filter (fun j : Fin K => j ∈ blockOf i₀) = blockOf i₀ by ext j; simp,
        Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hm1Z := hZ_odd 1 ⟨0, by omega⟩
    have hm3Z := hZ_odd 3 ⟨1, by omega⟩
    have hm2Z : expectR (unifDist (Fin K → Bool)) (fun z => (Z i₀ z) ^ 2) = (v i₀) ^ 2 := by
      simp_rw [hZ_eq]; rw [expectR_unif_linForm_sq, hwZ_sq]
    have hm4Z : expectR (unifDist (Fin K → Bool)) (fun z => (Z i₀ z) ^ 4) ≤ 3 * (v i₀) ^ 4 := by
      simp_rw [hZ_eq]
      have h := expectR_unif_linForm_pow_four_le wZ
      rw [hwZ_sq] at h
      rwa [show ((v i₀) ^ 2) ^ 2 = (v i₀) ^ 4 by ring] at h
    have hTeq : expectR U (fun xz => T xz (v i₀ * pm (xz.1 i₀))) =
        expectR U (fun xz => T xz (Z i₀ xz.2)) := by
      dsimp only [T]; simp_rw [expectR_add, div_eq_mul_inv, expectR_mul_const]
      have h1x := hfacX ψ.f₁ 1; have h1z := hfacZ ψ.f₁ 1
      have h2x := hfacX ψ.f₂ 2; have h2z := hfacZ ψ.f₂ 2
      have h3x := hfacX ψ.f₃ 3; have h3z := hfacZ ψ.f₃ 3
      simp only [pow_one] at h1x h1z hm1X hm1Z
      rw [h1x, h1z, h2x, h2z, h3x, h3z, hm1X, hm1Z, hm2X, hm2Z, hm3X, hm3Z]
    have hdiff : expectR U (fun xz => ψ.f (hyb t xz)) - expectR U (fun xz => ψ.f (hyb (t + 1) xz)) =
        expectR U (fun xz => ψ.f (A xz + v i₀ * pm (xz.1 i₀)) - T xz (v i₀ * pm (xz.1 i₀))) -
          expectR U (fun xz => ψ.f (A xz + Z i₀ xz.2) - T xz (Z i₀ xz.2)) := by
      simp_rw [hht, hht1, expectR_sub]; linarith [hTeq]
    rw [hdiff]
    have hX4 : expectR U (fun xz => (v i₀ * pm (xz.1 i₀)) ^ 4) = (v i₀) ^ 4 := by
      have h := hfacX (fun _ => 1) 4; simp only [one_mul, expectR_const] at h; rw [h, hm4X]
    have hZ4 : expectR U (fun xz => (Z i₀ xz.2) ^ 4) ≤ 3 * (v i₀) ^ 4 := by
      have h := hfacZ (fun _ => 1) 4; simp only [one_mul, expectR_const] at h; rw [h]; exact hm4Z
    have hremX : |expectR U (fun xz => ψ.f (A xz + v i₀ * pm (xz.1 i₀)) - T xz (v i₀ * pm (xz.1 i₀)))| ≤
        ψ.C₄ * (v i₀) ^ 4 := by
      refine le_trans (abs_expectR_le U _) ?_
      rw [← hX4, ← expectR_const_mul]
      exact expectR_mono U fun xz => ψ.taylor_bound (A xz) (v i₀ * pm (xz.1 i₀))
    have hremZ : |expectR U (fun xz => ψ.f (A xz + Z i₀ xz.2) - T xz (Z i₀ xz.2))| ≤
        ψ.C₄ * (3 * (v i₀) ^ 4) := by
      refine le_trans (abs_expectR_le U _) ?_
      refine le_trans (expectR_mono U fun xz => ψ.taylor_bound (A xz) (Z i₀ xz.2)) ?_
      rw [expectR_const_mul]; exact mul_le_mul_of_nonneg_left hZ4 ψ.C₄_nonneg
    calc
      |expectR U _ - expectR U _| ≤ |expectR U _| + |expectR U _| := abs_sub _ _
      _ ≤ ψ.C₄ * (v i₀) ^ 4 + ψ.C₄ * (3 * (v i₀) ^ 4) := add_le_add hremX hremZ
      _ = 4 * ψ.C₄ * (v i₀) ^ 4 := by ring
  have htele : ∀ m (hm : m ≤ n),
      |expectR U (fun xz => ψ.f (hyb 0 xz)) - expectR U (fun xz => ψ.f (hyb m xz))| ≤
        4 * ψ.C₄ * ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), (v i) ^ 4 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hlt : m < n := Nat.lt_of_succ_le hm
        have h1 := ih (Nat.le_of_succ_le hm); have h2 := hlind_step m hlt
        have hset : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hset, Finset.sum_insert (by simp), mul_add]
        have htri : ∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| := fun x y z => by
          simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - z)
        linarith [htri (expectR U (fun xz => ψ.f (hyb 0 xz)))
          (expectR U (fun xz => ψ.f (hyb m xz))) (expectR U (fun xz => ψ.f (hyb (m + 1) xz)))]
  have hfinal := htele n le_rfl
  rw [hhyb0, hhybn, show Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ by
    ext i; simp [i.isLt]] at hfinal
  exact hfinal

/-- **Unconditional Anti-Concentration for `τ`-Regular Linear Forms (`d = 1`):**
For every `w : Fin n → ℝ` with unit variance (`∑ w_i^2 = 1`) and `τ`-regularity
(`∀ i, w_i^2 ≤ τ^2`), every threshold `a : ℝ`, and every window width `δ > 0`:
`Pr_U[∑ w_i x_i ∈ [a, a + δ]] ≤ 5 · δ + (280 / δ^4) · τ^2`. -/
theorem regular_linForm_anticonc {n : Nat} (w : Fin n → ℝ)
    (hnorm : ∑ i : Fin n, (w i) ^ 2 = 1) {τ : ℝ} (hreg : ∀ i : Fin n, (w i) ^ 2 ≤ τ ^ 2)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    letI := Classical.decPred (fun x : Fin n → Bool =>
      a ≤ ∑ i : Fin n, w i * pm (x i) ∧ ∑ i : Fin n, w i * pm (x i) ≤ a + δ)
    probEventR (unifDist (Fin n → Bool))
      (fun x => decide (a ≤ ∑ i : Fin n, w i * pm (x i) ∧ ∑ i : Fin n, w i * pm (x i) ≤ a + δ)) ≤
      5 * δ + (280 / δ ^ 4) * τ ^ 2 := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (4 * (n : ℝ) / δ ^ 3) (max (8 / δ ^ 2) (10 * (n : ℝ))))
  let M : Nat := max 2 M₀
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt1 : 4 * (n : ℝ) / δ ^ 3 < (M : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right 2 M₀))
  have hM_gt2 : 8 / δ ^ 2 < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
      (lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right 2 M₀))
  have hM_gt3 : 10 * (n : ℝ) < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
      (lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right 2 M₀))
  let k : Fin n → Nat := fun i => Nat.floor ((M : ℝ) * (w i) ^ 2)
  let v : Fin n → ℝ := fun i =>
    (if 0 ≤ w i then (1 : ℝ) else -1) * Real.sqrt ((k i : ℝ) / (M : ℝ))
  have hk_le : ∀ i : Fin n, (k i : ℝ) ≤ (M : ℝ) * (w i) ^ 2 := fun i =>
    Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (sq_nonneg _))
  have hk_gt : ∀ i : Fin n, (M : ℝ) * (w i) ^ 2 - 1 < (k i : ℝ) := fun i => by
    have := Nat.lt_floor_add_one ((M : ℝ) * (w i) ^ 2); linarith
  have hv_sq : ∀ i : Fin n, (v i) ^ 2 = (k i : ℝ) / (M : ℝ) := fun i => by
    dsimp only [v]; rw [mul_pow, Real.sq_sqrt (by positivity)]; split_ifs <;> ring
  have hv_sq_le : ∀ i : Fin n, (v i) ^ 2 ≤ (w i) ^ 2 := fun i => by
    rw [hv_sq i, div_le_iff₀ hM_pos]; linarith [hk_le i]
  have hdiff_sq : ∀ i : Fin n, (w i - v i) ^ 2 ≤ 1 / (M : ℝ) := fun i => by
    have hsame : 0 ≤ w i * v i := by
      dsimp only [v]; split_ifs with hw
      · positivity
      · nlinarith [le_of_not_ge hw, Real.sqrt_nonneg ((k i : ℝ) / (M : ℝ))]
    have habs_le : |v i| ≤ |w i| := by
      have h := hv_sq_le i; rw [← sq_abs (v i), ← sq_abs (w i)] at h
      nlinarith [abs_nonneg (v i), abs_nonneg (w i)]
    have hsub_le : (w i - v i) ^ 2 ≤ (w i) ^ 2 - (v i) ^ 2 := by
      have hprod : |w i| * |v i| = w i * v i := by rw [← abs_mul, abs_of_nonneg hsame]
      have h1 : (v i) ^ 2 ≤ w i * v i := by
        rw [← hprod, ← sq_abs (v i), sq]; exact mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
      nlinarith
    have hgap : (w i) ^ 2 - (v i) ^ 2 < 1 / (M : ℝ) := by
      rw [hv_sq i, lt_div_iff₀ hM_pos]
      have hmul : ((w i) ^ 2 - (k i : ℝ) / (M : ℝ)) * (M : ℝ) = (M : ℝ) * (w i) ^ 2 - (k i : ℝ) := by
        field_simp
      linarith [hk_gt i]
    linarith
  let LW : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, w i * pm (x i)
  let LV : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, v i * pm (x i)
  have hdisc_prob :
      probEventR (unifDist (Fin n → Bool)) (fun x => decide (δ / 2 ≤ |LW x - LV x|)) ≤ δ := by
    have hcheb := chebyshev_expectR (unifDist (Fin n → Bool)) (fun x => LW x - LV x)
      (t := δ / 2) (by linarith)
    have hcheb' : probEventR (unifDist (Fin n → Bool)) (fun x => decide (δ / 2 ≤ |LW x - LV x|)) ≤
        expectR (unifDist (Fin n → Bool)) (fun x => (LW x - LV x) ^ 2) / (δ / 2) ^ 2 := by
      convert hcheb using 1
    have hrhs_eq : expectR (unifDist (Fin n → Bool)) (fun x => (LW x - LV x) ^ 2) =
        ∑ i : Fin n, (w i - v i) ^ 2 := by
      have hsub_eq : ∀ x, LW x - LV x = ∑ i : Fin n, (w i - v i) * pm (x i) := fun x => by
        dsimp only [LW, LV]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hsub_eq]; exact expectR_unif_linForm_sq (fun i => w i - v i)
    rw [hrhs_eq] at hcheb'
    have hsum_le : ∑ i : Fin n, (w i - v i) ^ 2 ≤ (n : ℝ) / (M : ℝ) :=
      le_trans (Finset.sum_le_sum fun i _ => hdiff_sq i)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div])
    have hbound : ((n : ℝ) / (M : ℝ)) / (δ / 2) ^ 2 ≤ δ := by
      have hM_mul : 4 * (n : ℝ) ≤ (M : ℝ) * δ ^ 3 := by
        linarith [(div_lt_iff₀ (by positivity : 0 < δ ^ 3)).mp hM_gt1]
      rw [div_le_iff₀ (by positivity : 0 < (δ / 2) ^ 2), div_le_iff₀ hM_pos]; nlinarith
    exact le_trans hcheb' (le_trans (div_le_div_of_nonneg_right hsum_le (by positivity)) hbound)
  let ψ : SmoothTestFn := smoothBumpTest (a := a - δ / 2) (δ := 2 * δ) (by linarith)
  have hred_bump :
      probEventR (unifDist (Fin n → Bool)) (fun x => decide (a ≤ LW x ∧ LW x ≤ a + δ)) ≤
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (LV x)) + δ := by
    have hstep : probEventR (unifDist (Fin n → Bool)) (fun x => decide (a ≤ LW x ∧ LW x ≤ a + δ)) ≤
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (LV x)) +
          probEventR (unifDist (Fin n → Bool)) (fun x => decide (δ / 2 ≤ |LW x - LV x|)) := by
      rw [probEventR_eq_expectR, probEventR_eq_expectR, ← expectR_add]
      refine expectR_mono (unifDist (Fin n → Bool)) fun x => ?_
      have hψ_nn : 0 ≤ ψ.f (LV x) := (smoothBump_bounds (by linarith) (LV x)).1
      by_cases hhit : a ≤ LW x ∧ LW x ≤ a + δ
      · by_cases hbig : δ / 2 ≤ |LW x - LV x|
        · simp [hhit, hbig, hψ_nn]
        · have habs := abs_lt.mp (lt_of_not_ge hbig)
          have h1 : ψ.f (LV x) = 1 :=
            smoothBump_eq_one_on (by linarith) (by linarith [hhit.1, habs.2])
              (by linarith [hhit.2, habs.1])
          simp [hhit, hbig, h1]
      · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> linarith
    linarith [hdisc_prob]
  let off : Nat → Nat := fun m => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < m), k j
  let K : Nat := off n
  have hoff_step : ∀ (i : Fin n), off (i.1 + 1) = off i.1 + k i := fun i => by
    dsimp only [off]
    have hset : Finset.univ.filter (fun j : Fin n => j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin n => j.1 < i.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hK_eq : K = ∑ i : Fin n, k i := by
    dsimp only [K, off]
    rw [show Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ by ext j; simp [j.isLt]]
  have hK_ge : 9 / 10 * (M : ℝ) ≤ (K : ℝ) := by
    have hsum_k : (M : ℝ) - (n : ℝ) ≤ (K : ℝ) := by
      rw [hK_eq, Nat.cast_sum]
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => le_of_lt (hk_gt i)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      exact h1
    linarith
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge2]
    exact_mod_cast this
  let blockOf : Fin n → Finset (Fin K) := fun i =>
    Finset.univ.filter (fun j : Fin K => off i.1 ≤ j.1 ∧ j.1 < off (i.1 + 1))
  have hblock_card : ∀ i : Fin n, (blockOf i).card = k i := fun i => by
    have hoff_le : off (i.1 + 1) ≤ K :=
      Finset.sum_le_sum_of_subset fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩
    have hst := hoff_step i
    let e : Fin (k i) ≃ {j : Fin K // off i.1 ≤ j.1 ∧ j.1 < off (i.1 + 1)} :=
      { toFun := fun r => ⟨⟨off i.1 + r.1, by omega⟩, by dsimp; omega⟩
        invFun := fun j => ⟨j.1.1 - off i.1, by have := j.2; omega⟩
        left_inv := fun r => by ext; simp
        right_inv := fun j => by ext; dsimp; have := j.2.1; omega }
    rw [show (blockOf i).card = Fintype.card {j : Fin K // off i.1 ≤ j.1 ∧ j.1 < off (i.1 + 1)} from
      (Fintype.card_subtype _).symm, ← Fintype.card_congr e, Fintype.card_fin]
  have hblock_disj : Pairwise fun i₁ i₂ : Fin n => Disjoint (blockOf i₁) (blockOf i₂) := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
    have hoff_mono : ∀ a b, a ≤ b → off a ≤ off b := fun a b hab =>
      Finset.sum_le_sum_of_subset fun r hr =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hab⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hoff_mono (i₁.1 + 1) i₂.1 hlt; omega
    · have := hoff_mono (i₂.1 + 1) i₁.1 hgt; omega
  have hblock_cover : Finset.univ.biUnion blockOf = (Finset.univ : Finset (Fin K)) := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hex : ∀ m ≤ n, j.1 < off m → ∃ i : Fin n, off i.1 ≤ j.1 ∧ j.1 < off (i.1 + 1) := by
      intro m; induction m with
      | zero => intro _ h; simp [off] at h
      | succ m ih =>
          intro hm hj
          by_cases hlt : j.1 < off m
          · exact ih (Nat.le_of_succ_le hm) hlt
          · exact ⟨⟨m, hm⟩, Nat.le_of_not_lt hlt, hj⟩
    obtain ⟨i, hi⟩ := hex n le_rfl j.isLt
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hlind_total := lindeberg_quantized_to_binom hM_pos v blockOf hblock_disj hblock_cover
    (fun i => by rw [hblock_card i, hv_sq i]) ψ
  have hbinom_bound := binom_smoothBump_bound (a := a) hM_pos hK_pos hδ hK_ge hM_gt2
  have hv4_le_w4 : ∑ i : Fin n, (v i) ^ 4 ≤ τ ^ 2 := by
    calc
      ∑ i : Fin n, (v i) ^ 4 ≤ ∑ i : Fin n, (w i) ^ 4 := Finset.sum_le_sum fun i _ => by
        have h := hv_sq_le i
        have h1 : ((v i) ^ 2) ^ 2 ≤ ((w i) ^ 2) ^ 2 := by nlinarith [sq_nonneg (v i), sq_nonneg (w i)]
        linarith [show ((v i) ^ 2) ^ 2 = (v i) ^ 4 by ring, show ((w i) ^ 2) ^ 2 = (w i) ^ 4 by ring]
      _ ≤ ∑ i : Fin n, τ ^ 2 * (w i) ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [show (w i) ^ 4 = (w i) ^ 2 * (w i) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hreg i) (sq_nonneg _)
      _ = τ ^ 2 * ∑ i : Fin n, (w i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = τ ^ 2 := by rw [hnorm, mul_one]
  have hC4_le : 4 * ψ.C₄ ≤ 280 / δ ^ 4 := by
    change 4 * (70 / (2 * δ) ^ 4) ≤ 280 / δ ^ 4
    rw [show (2 * δ) ^ 4 = 16 * δ ^ 4 by ring, show 4 * (70 / (16 * δ ^ 4)) = (70 / 4) / δ ^ 4 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hEV_le : expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (LV x)) ≤
      4 * δ + (280 / δ ^ 4) * τ ^ 2 := by
    have h1 := (abs_sub_le_iff.mp hlind_total).1
    have h2 : 4 * ψ.C₄ * ∑ i : Fin n, (v i) ^ 4 ≤ (280 / δ ^ 4) * τ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hv4_le_w4 (by linarith [ψ.C₄_nonneg]))
        (mul_le_mul_of_nonneg_right hC4_le (sq_nonneg τ))
    linarith [hbinom_bound]
  have hred_eq : probEventR (unifDist (Fin n → Bool))
      (fun x => @decide (a ≤ LW x ∧ LW x ≤ a + δ)
        (Classical.decPred (fun x : Fin n → Bool => a ≤ LW x ∧ LW x ≤ a + δ) x)) =
      probEventR (unifDist (Fin n → Bool)) (fun x => decide (a ≤ LW x ∧ LW x ≤ a + δ)) := by
    congr 1; funext x; congr 1
  change probEventR (unifDist (Fin n → Bool))
      (fun x => @decide (a ≤ LW x ∧ LW x ≤ a + δ)
        (Classical.decPred (fun x : Fin n → Bool => a ≤ LW x ∧ LW x ≤ a + δ) x)) ≤ _
  rw [hred_eq]
  linarith

/-- **Smooth-Sandwich Fooling Principle for Polynomial Threshold Functions:**
For any distribution `X` on `Fin n → Bool`, any `f : PTF n d`, and any smoothing width `δ > 0`,
the sharp PTF fooling error `|Pr_X[f] - Pr_U[f]|` is bounded by the smooth-step error on
`smoothStepTest (f.θ - δ) δ` and `smoothStepTest f.θ δ` plus the uniform anti-concentration of
`f.p` on `[f.θ - δ, f.θ]` and `[f.θ, f.θ + δ]`. -/
theorem smooth_sandwich_ptf_fooling {n d : Nat} (X : FinDist (Fin n → Bool)) (f : PTF n d)
    {δ errS errA : ℝ} (hδ : 0 < δ)
    (hs1 : |expectR X (fun x => (smoothStepTest (a := f.θ - δ) hδ).f (f.p.eval x)) -
      expectR (unifDist (Fin n → Bool))
        (fun x => (smoothStepTest (a := f.θ - δ) hδ).f (f.p.eval x))| ≤ errS)
    (hs2 : |expectR X (fun x => (smoothStepTest (a := f.θ) hδ).f (f.p.eval x)) -
      expectR (unifDist (Fin n → Bool))
        (fun x => (smoothStepTest (a := f.θ) hδ).f (f.p.eval x))| ≤ errS)
    (ha1 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) ≤ errA)
    (ha2 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) ≤ errA) :
    |probEventR X f.eval - probEventR (unifDist (Fin n → Bool)) f.eval| ≤ errS + errA := by
  classical
  let U := unifDist (Fin n → Bool)
  let ψP := smoothStepTest (a := f.θ - δ) hδ
  let ψM := smoothStepTest (a := f.θ) hδ
  have hupper_X : probEventR X f.eval ≤ expectR X (fun x => ψP.f (f.p.eval x)) := by
    rw [probEventR_eq_expectR]
    refine expectR_mono X fun x => ?_
    unfold PTF.eval
    by_cases h : f.θ ≤ f.p.eval x
    · simp only [h, decide_true, ↓reduceIte]
      have h1 : ψP.f (f.p.eval x) = 1 := smoothStep_eq_one_of_ge hδ (by linarith)
      rw [h1]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (smoothStep_bounds _ _ _).1
  have hupper_U : expectR U (fun x => ψP.f (f.p.eval x)) ≤
      probEventR U f.eval +
        probEventR U (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) := by
    rw [probEventR_eq_expectR, probEventR_eq_expectR, ← expectR_add]
    refine expectR_mono U fun x => ?_
    unfold PTF.eval
    by_cases h1 : f.θ ≤ f.p.eval x
    · simp only [h1, decide_true, ↓reduceIte]
      have hb : ψP.f (f.p.eval x) ≤ 1 := (smoothStep_bounds (f.θ - δ) δ (f.p.eval x)).2
      split_ifs <;> linarith
    · by_cases h2 : f.θ - δ ≤ f.p.eval x
      · have hle : f.p.eval x ≤ f.θ := le_of_not_ge h1
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, h2, hle, and_self,
          decide_true, zero_add]
        exact (smoothStep_bounds _ _ _).2
      · have hzero : ψP.f (f.p.eval x) = 0 := smoothStep_eq_zero_of_le hδ (le_of_not_ge h2)
        rw [hzero]
        split_ifs <;> norm_num
  have hlower_X : expectR X (fun x => ψM.f (f.p.eval x)) ≤ probEventR X f.eval := by
    rw [probEventR_eq_expectR]
    refine expectR_mono X fun x => ?_
    unfold PTF.eval
    by_cases h : f.θ ≤ f.p.eval x
    · simp only [h, decide_true, ↓reduceIte]
      exact (smoothStep_bounds _ _ _).2
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hzero : ψM.f (f.p.eval x) = 0 := smoothStep_eq_zero_of_le hδ (le_of_not_ge h)
      rw [hzero]
  have hlower_U : probEventR U f.eval ≤
      expectR U (fun x => ψM.f (f.p.eval x)) +
        probEventR U (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) := by
    rw [probEventR_eq_expectR, probEventR_eq_expectR, ← expectR_add]
    refine expectR_mono U fun x => ?_
    unfold PTF.eval
    by_cases h1 : f.θ ≤ f.p.eval x
    · by_cases h2 : f.p.eval x ≤ f.θ + δ
      · simp only [h1, h2, and_self, decide_true, ↓reduceIte]
        have hnn : 0 ≤ ψM.f (f.p.eval x) := (smoothStep_bounds f.θ δ (f.p.eval x)).1
        linarith
      · have hone : ψM.f (f.p.eval x) = 1 := smoothStep_eq_one_of_ge hδ (le_of_not_ge h2)
        simp only [h1, decide_true, ↓reduceIte, h2, and_false, decide_false, Bool.false_eq_true,
          add_zero, hone, le_refl]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, add_zero]
      exact (smoothStep_bounds _ _ _).1
  rw [abs_le]
  have hs1' : -errS ≤ expectR X (fun x => ψP.f (f.p.eval x)) - expectR U (fun x => ψP.f (f.p.eval x)) ∧
      expectR X (fun x => ψP.f (f.p.eval x)) - expectR U (fun x => ψP.f (f.p.eval x)) ≤ errS :=
    abs_le.mp hs1
  have hs2' : -errS ≤ expectR X (fun x => ψM.f (f.p.eval x)) - expectR U (fun x => ψM.f (f.p.eval x)) ∧
      expectR X (fun x => ψM.f (f.p.eval x)) - expectR U (fun x => ψM.f (f.p.eval x)) ≤ errS :=
    abs_le.mp hs2
  have ha1' : probEventR U (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) ≤ errA := by
    have heq : probEventR U (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) =
        letI := Classical.decPred (fun x : Fin n → Bool => f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)
        probEventR U (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) := by
      congr 1; funext x; congr 1
    rw [heq]; exact ha1
  have ha2' : probEventR U (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) ≤ errA := by
    have heq : probEventR U (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) =
        letI := Classical.decPred (fun x : Fin n → Bool => f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)
        probEventR U (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) := by
      congr 1; funext x; congr 1
    rw [heq]; exact ha2
  constructor <;> linarith

end LindebergAndAntiConc

end PNP.MZ13RegularPTFAndInvarianceCore
