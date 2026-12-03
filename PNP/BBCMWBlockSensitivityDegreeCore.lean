/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Data.Fintype.Fin
import PNP.BBCMWQuantumQueryPolyCore
import PNP.CriticalBlockSensitivityCore

/-!
# Block Sensitivity versus Polynomial Degree (Nisan–Szegedy, Beals–Buhrman–Cleve–Mosca–de Wolf)

This module proves, from scratch, the block-sensitivity/degree inequalities used by Beals, Buhrman,
Cleve, Mosca, and de Wolf (*J. ACM* 48(4):778–797, 2001) to turn the polynomial method into
concrete quantum query lower bounds.

## Method

1. **Product-distribution symmetrization.**  For a multilinear `q : {0, 1}^k → ℝ` we form the
   univariate polynomial `Q(t) = E_{y ∼ Bernoulli(t)^k}[q(y)] = ∑_S c_S t^{|S|}` (`symPoly`).  It
   has degree at most `deg q`, takes values in `[min q, max q]` on `[0, 1]`, and satisfies
   `Q'(0) = ∑_i (q(e_i) - q(0))`.
2. **Markov's inequality at an endpoint.**  If a real polynomial of degree `≤ d` maps `[0, 1]` into
   `[a, b]`, then `|P'(0)| ≤ d² (b - a)` (`markov_endpoint_zero`), derived from Mathlib's
   Chebyshev extremal theorem `eval_iterate_derivative_le_of_forall_abs_le_one`.
3. **Block substitution.**  Given `k` disjoint blocks at `x`, substituting `y ↦ x ⊕ ⋃_{y_i = 1} B_i`
   into a degree-`d` polynomial gives a degree-`≤ d` polynomial in `y` (`blockMap`).

Combining the three gives the **block Markov inequality** `abs_sum_block_diff_le`:
`|∑_i (p(x^{B_i}) - p(x))| ≤ d² (b - a)` for every degree-`d` polynomial `p` with values in
`[a, b]`.

## Main results

* `bs_le_exactDeg_sq`: `bs(f) ≤ deg(f)²` (this sharpens the Nisan–Szegedy bound `bs ≤ 2 deg²`
  quoted as BBCMW Lemma 3.7).
* `bs_le_five_approxDeg_sq` and `bs_le_six_approxDeg_sq`: `bs(f) ≤ 5 deg_{1/3}(f)² ≤ 6 deg_{1/3}(f)²`
  (BBCMW Lemma 3.8 / Nisan–Szegedy).
* `bs_le_twenty_mul_sq_of_q2Le` and `bs_le_four_mul_sq_of_qELe`: `bs(f) ≤ 20 Q_2(f)²` and
  `bs(f) ≤ 4 Q_E(f)²`.
* Signed subcube sums (`altSum`) detect top-degree coefficients and give exact-degree lower bounds.
* Concrete lower bounds: Grover optimality `n ≤ 20 Q_2(OR_n)²` and `n ≤ 2 Q_E(OR_n)`, the same for
  `AND_n`, parity `n ≤ 2 Q_2(PARITY_n)` (via `approxDeg (parityFn n) = n`), thresholds
  `max(k, n - k + 1) ≤ 20 Q_2(Th^n_k)²`, and the composed function
  `max(m, k) ≤ 20 Q_2(AND_m ∘ OR_k)²`.

## Scope

The threshold and `AND_m ∘ OR_k` results are block-sensitivity bounds, `Ω(√max(k, n - k + 1))` and
`Ω(√max(m, k))`.  The sharper `Θ(√(k (n - k + 1)))` and `Q_2(MAJ_n) = Ω(n)` bounds of BBCMW rely on
Paturi's approximate-degree theorem for symmetric functions, and the tight `Θ(√(mk))` bound for
`AND_m ∘ OR_k` needs techniques beyond block sensitivity; neither is formalized here.
-/

set_option linter.unusedSectionVars false

namespace PNP.BBCMWBlockSensitivityDegreeCore

open Finset Polynomial
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem
  flipBlock_empty BlocksDisjoint HasSensitiveBlocks blocksDisjoint_singleton)

/-! ## Section 1: Product-distribution symmetrization -/

section Symmetrization

variable {k : ℕ}

/-- The Bernoulli weight polynomial `W_y(t) = ∏_i (t if y_i = 1 else 1 - t)`: the probability of
`y` under the product distribution `Bernoulli(t)^k`. -/
noncomputable def bernWeight (y : Assignment k) : ℝ[X] :=
  ∏ i, (if y i then X else 1 - X)

/-- The `i`-th unit vector `e_i ∈ {0, 1}^k`. -/
def unitVec (i : Fin k) : Assignment k := fun j => decide (j = i)

/-- The expectation of a monomial under `Bernoulli(t)^k` is `t^{|S|}`. -/
theorem sum_mono_mul_bernWeight (S : Finset (Fin k)) :
    ∑ y : Assignment k, C (mono ℝ S y) * bernWeight y = X ^ S.card := by
  classical
  let g : Fin k → Bool → ℝ[X] := fun i b =>
    (if i ∈ S then C (bitVal ℝ b) else 1) * (if b then X else 1 - X)
  have hfac : ∀ y : Assignment k, C (mono ℝ S y) * bernWeight y = ∏ i, g i (y i) := by
    intro y
    simp only [g]
    rw [Finset.prod_mul_distrib, bernWeight, Finset.prod_ite_mem, Finset.univ_inter, mono,
      map_prod]
  have hsum : ∀ i, ∑ b : Bool, g i b = if i ∈ S then X else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases h : i ∈ S <;> simp [g, h]
  rw [Finset.sum_congr rfl (fun y _ => hfac y), ← Fintype.prod_sum g]
  simp only [hsum]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The symmetrized polynomial `Q(t) = ∑_y q(y) W_y(t)` of `q : {0, 1}^k → ℝ`. -/
noncomputable def symPoly (q : Assignment k → ℝ) : ℝ[X] :=
  ∑ y, C (q y) * bernWeight y

/-- In terms of a multilinear representation, `Q(t) = ∑_S c_S t^{|S|}`. -/
theorem symPoly_eq_of_rep {q : Assignment k → ℝ} {c : Finset (Fin k) → ℝ}
    (hrep : ∀ y, q y = ∑ S, c S * mono ℝ S y) :
    symPoly q = ∑ S, C (c S) * X ^ S.card := by
  unfold symPoly
  simp_rw [hrep, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← sum_mono_mul_bernWeight S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Symmetrization does not increase degree. -/
theorem natDegree_symPoly_le {q : Assignment k → ℝ} {d : ℕ} (hq : DegLe ℝ q d) :
    (symPoly q).natDegree ≤ d := by
  obtain ⟨c, hc, hrep⟩ := hq
  rw [symPoly_eq_of_rep hrep]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
  by_cases hS : d < S.card
  · simp [hc S hS]
  · exact (natDegree_C_mul_X_pow_le (c S) S.card).trans (by omega)

/-- Bernoulli weights are nonnegative on `[0, 1]`. -/
theorem bernWeight_eval_nonneg (y : Assignment k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (bernWeight y).eval t := by
  rw [bernWeight, eval_prod]
  refine Finset.prod_nonneg fun i _ => ?_
  by_cases h : y i <;> simp [h] <;> linarith

/-- Bernoulli weights sum to one. -/
theorem sum_bernWeight_eval (t : ℝ) : ∑ y : Assignment k, (bernWeight y).eval t = 1 := by
  have h := congrArg (eval t) (sum_mono_mul_bernWeight (k := k) ∅)
  simpa [eval_finsetSum] using h

/-- Evaluation of the symmetrized polynomial is an average of the values of `q`. -/
theorem symPoly_eval (q : Assignment k → ℝ) (t : ℝ) :
    (symPoly q).eval t = ∑ y, q y * (bernWeight y).eval t := by
  simp [symPoly, eval_finsetSum]

/-- On `[0, 1]` the symmetrized polynomial stays between the bounds of `q`. -/
theorem symPoly_eval_mem {q : Assignment k → ℝ} {a b : ℝ} (hq : ∀ y, a ≤ q y ∧ q y ≤ b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ≤ (symPoly q).eval t ∧ (symPoly q).eval t ≤ b := by
  rw [symPoly_eval]
  have hw : ∀ y : Assignment k, 0 ≤ (bernWeight y).eval t := fun y => bernWeight_eval_nonneg y ht0 ht1
  constructor
  · calc a = ∑ y : Assignment k, a * (bernWeight y).eval t := by
          rw [← Finset.mul_sum, sum_bernWeight_eval, mul_one]
      _ ≤ ∑ y, q y * (bernWeight y).eval t :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hq y).1 (hw y)
  · calc ∑ y, q y * (bernWeight y).eval t ≤ ∑ y : Assignment k, b * (bernWeight y).eval t :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hq y).2 (hw y)
      _ = b := by rw [← Finset.mul_sum, sum_bernWeight_eval, mul_one]

/-- The derivative at `0` of a real polynomial is its linear coefficient. -/
theorem derivative_eval_zero_eq_coeff_one (P : ℝ[X]) : (derivative P).eval 0 = P.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp

/-- The linear coefficient of `Q` is the total weight of the singleton monomials. -/
theorem coeff_one_symPoly {q : Assignment k → ℝ} {c : Finset (Fin k) → ℝ}
    (hrep : ∀ y, q y = ∑ S, c S * mono ℝ S y) :
    (symPoly q).coeff 1 = ∑ S, if S.card = 1 then c S else 0 := by
  rw [symPoly_eq_of_rep hrep, finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : S.card = 1
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]

/-- A monomial evaluated at a unit vector. -/
theorem mono_unitVec (S : Finset (Fin k)) (i : Fin k) :
    mono ℝ S (unitVec i) = if S ⊆ {i} then 1 else 0 := by
  have hiff : (∀ j ∈ S, unitVec i j = true) ↔ S ⊆ {i} := by
    simp [unitVec, Finset.subset_iff]
  rw [mono_eq_ite]
  by_cases h : S ⊆ {i}
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- A monomial evaluated at the all-zero input. -/
theorem mono_zero (S : Finset (Fin k)) :
    mono ℝ S (fun _ => false) = if S = ∅ then 1 else 0 := by
  have hiff : (∀ j ∈ S, (fun _ : Fin k => false) j = true) ↔ S = ∅ := by
    simp [Finset.eq_empty_iff_forall_notMem]
  rw [mono_eq_ite]
  by_cases h : S = ∅
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- `∑_i (q(e_i) - q(0))` is the total weight of the singleton monomials. -/
theorem sum_unitVec_sub {q : Assignment k → ℝ} {c : Finset (Fin k) → ℝ}
    (hrep : ∀ y, q y = ∑ S, c S * mono ℝ S y) :
    ∑ i, (q (unitVec i) - q (fun _ => false)) = ∑ S, if S.card = 1 then c S else 0 := by
  classical
  simp_rw [hrep, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]
  have hterm : ∀ i, mono ℝ S (unitVec i) - mono ℝ S (fun _ => false) =
      if S = {i} then 1 else 0 := by
    intro i
    rw [mono_unitVec, mono_zero]
    by_cases h0 : S = ∅
    · subst h0
      simp
    · by_cases h1 : S = {i}
      · subst h1
        simp
      · have hsub : ¬ S ⊆ {i} := fun h => (Finset.subset_singleton_iff.mp h).elim h0 h1
        rw [ite_eq_right hsub, ite_eq_right h0, ite_eq_right h1, sub_zero]
  simp_rw [hterm]
  by_cases hc : S.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simp [Finset.singleton_inj, hc]
  · have hne : ∀ i, S ≠ {i} := fun i h => hc (by simp [h])
    simp [hne, hc]

/-- `Q'(0) = ∑_i (q(e_i) - q(0))`. -/
theorem derivative_symPoly_eval_zero (q : Assignment k → ℝ) :
    (derivative (symPoly q)).eval 0 = ∑ i, (q (unitVec i) - q (fun _ => false)) := by
  obtain ⟨c, -, hrep⟩ := degLe_univ (R := ℝ) q
  rw [derivative_eval_zero_eq_coeff_one, coeff_one_symPoly hrep, sum_unitVec_sub hrep]

end Symmetrization

/-! ## Section 2: Markov's inequality at an endpoint -/

section Markov

/-- **Markov's inequality at the endpoint `1`** (from Mathlib's Chebyshev extremal theorem): if
`deg P ≤ d` and `|P| ≤ 1` on `[-1, 1]`, then `|P'(1)| ≤ d²`. -/
theorem markov_endpoint_unit {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d)
    (hbnd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |P.eval s| ≤ 1) :
    |(derivative P).eval 1| ≤ (d : ℝ) ^ 2 := by
  have hdeg' : P.degree ≤ d := degree_le_of_natDegree_le hdeg
  have h1 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl hdeg' hbnd
  have hdegn : (-P).degree ≤ d := by rwa [degree_neg]
  have h2 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl hdegn (fun s hs => by rw [eval_neg, abs_neg]; exact hbnd s hs)
  simp only [Function.iterate_one, derivative_neg, eval_neg,
    Polynomial.Chebyshev.derivative_T_eval_one] at h1 h2
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **Markov's inequality at the endpoint `0` of `[0, 1]`:** if `deg P ≤ d` and
`a ≤ P ≤ b` on `[0, 1]` with `a < b`, then `|P'(0)| ≤ d² (b - a)`. -/
theorem markov_endpoint_zero {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d) {a b : ℝ} (hab : a < b)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ P.eval t ∧ P.eval t ≤ b) :
    |(derivative P).eval 0| ≤ (d : ℝ) ^ 2 * (b - a) := by
  have hba : 0 < b - a := by linarith
  set L : ℝ[X] := C (1 / 2) - C (1 / 2) * X with hLdef
  set Q : ℝ[X] := C (2 / (b - a)) * (P.comp L - C ((a + b) / 2)) with hQdef
  have hL : ∀ s, L.eval s = (1 - s) / 2 := by
    intro s
    simp only [hLdef, eval_sub, eval_C, eval_mul, eval_X]
    ring
  have hQ : ∀ s, Q.eval s = 2 / (b - a) * (P.eval ((1 - s) / 2) - (a + b) / 2) := by
    intro s
    simp only [hQdef, eval_mul, eval_C, eval_sub, eval_comp, hL]
  have hLdeg : L.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hQdeg : Q.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
    refine natDegree_comp_le.trans ?_
    calc P.natDegree * L.natDegree ≤ d * 1 := Nat.mul_le_mul hdeg hLdeg
      _ = d := mul_one d
  have hQbnd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |Q.eval s| ≤ 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hbnd ((1 - s) / 2) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hQ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (b - a))]
    have hw : |P.eval ((1 - s) / 2) - (a + b) / 2| ≤ (b - a) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc 2 / (b - a) * |P.eval ((1 - s) / 2) - (a + b) / 2| ≤ 2 / (b - a) * ((b - a) / 2) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = 1 := by field_simp
  have hM := markov_endpoint_unit hQdeg hQbnd
  have hQ' : (derivative Q).eval 1 = -(1 / (b - a)) * (derivative P).eval 0 := by
    simp only [hQdef, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_comp, sub_zero, eval_mul, eval_C, eval_comp, hLdef, derivative_X,
      eval_sub, mul_one, eval_X, eval_zero]
    field_simp
    ring_nf
  rw [hQ', abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (b - a))] at hM
  have h := mul_le_mul_of_nonneg_left hM hba.le
  calc |(derivative P).eval 0| = (b - a) * (1 / (b - a) * |(derivative P).eval 0|) := by
        field_simp
    _ ≤ (b - a) * (d : ℝ) ^ 2 := h
    _ = (d : ℝ) ^ 2 * (b - a) := by ring

end Markov

/-! ## Section 3: Block substitution and the block Markov inequality -/

section BlockMarkov

variable {n k : ℕ}

/-- The block substitution `y ↦ x ⊕ ⋃_{y_i = 1} B_i`. -/
def blockMap (x : Assignment n) (B : Fin k → Finset (Fin n)) (y : Assignment k) :
    Assignment n :=
  flipBlock x ((Finset.univ.filter fun i => y i = true).biUnion B)

/-- The all-zero input is mapped to `x`. -/
theorem blockMap_zero (x : Assignment n) (B : Fin k → Finset (Fin n)) :
    blockMap x B (fun _ => false) = x := by
  simp [blockMap]

/-- The unit vector `e_i` is mapped to `x^{B_i}`. -/
theorem blockMap_unitVec (x : Assignment n) (B : Fin k → Finset (Fin n)) (i : Fin k) :
    blockMap x B (unitVec i) = flipBlock x (B i) := by
  classical
  have : (Finset.univ.filter fun j => unitVec i j = true) = {i} := by
    ext j
    simp [unitVec]
  rw [blockMap, this, Finset.singleton_biUnion]

/-- For disjoint blocks, each coordinate of the block substitution is a degree-`≤ 1` function. -/
theorem blockMap_coord_degLe (x : Assignment n) {B : Fin k → Finset (Fin n)}
    (hB : BlocksDisjoint B) (j : Fin n) :
    DegLe ℝ (fun y => bitVal ℝ (blockMap x B y j)) 1 := by
  classical
  by_cases hj : ∃ i, j ∈ B i
  · obtain ⟨i, hi⟩ := hj
    have hmem : ∀ y : Assignment k,
        j ∈ (Finset.univ.filter fun i' => y i' = true).biUnion B ↔ y i = true := by
      intro y
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i', hy, hj'⟩
        by_cases h : i' = i
        · subst h
          exact hy
        · exact absurd hi (Finset.disjoint_left.mp (hB i' i h) hj')
      · intro hy
        exact ⟨i, hy, hi⟩
    have hval : ∀ y : Assignment k, blockMap x B y j = if y i then !x j else x j := by
      intro y
      unfold blockMap flipBlock
      by_cases hy : y i = true
      · rw [ite_eq_left ((hmem y).mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (fun h => hy ((hmem y).mp h)), ite_eq_right hy]
    cases hx : x j
    · exact (degLe_bit i).congr (fun y => by rw [hval y, hx]; cases y i <;> rfl)
    · exact (degLe_not_bit i).congr (fun y => by rw [hval y, hx]; cases y i <;> rfl)
  · push Not at hj
    have hval : ∀ y : Assignment k, blockMap x B y j = x j := by
      intro y
      unfold blockMap
      refine flipBlock_of_not_mem ?_
      simp only [Finset.mem_biUnion, not_exists, not_and]
      exact fun i _ => hj i
    exact ((degLe_const (bitVal ℝ (x j))).mono_deg (Nat.zero_le 1)).congr
      (fun y => by rw [hval y])

/-- **Block Markov inequality.** If `p` has degree at most `d` and takes values in `[a, b]`
(`a < b`), then for disjoint blocks `B_1, …, B_k` at any `x`,
`|∑_i (p(x^{B_i}) - p(x))| ≤ d² (b - a)`. -/
theorem abs_sum_block_diff_le {p : Assignment n → ℝ} {d : ℕ} (hp : DegLe ℝ p d) {a b : ℝ}
    (hab : a < b) (hbnd : ∀ z, a ≤ p z ∧ p z ≤ b) (x : Assignment n)
    {B : Fin k → Finset (Fin n)} (hB : BlocksDisjoint B) :
    |∑ i, (p (flipBlock x (B i)) - p x)| ≤ (d : ℝ) ^ 2 * (b - a) := by
  let q : Assignment k → ℝ := fun y => p (blockMap x B y)
  have hq : DegLe ℝ q d := hp.comp _ (blockMap_coord_degLe x hB)
  have hP := markov_endpoint_zero (natDegree_symPoly_le hq) hab
    (fun t ht => symPoly_eval_mem (fun y => hbnd _) ht.1 ht.2)
  rw [derivative_symPoly_eval_zero q] at hP
  simpa [q, blockMap_unitVec, blockMap_zero] using hP

end BlockMarkov

/-! ## Section 4: Block sensitivity versus exact and approximate degree -/

section BlockSensitivity

variable {n : ℕ}

/-- The block sensitivity `bs(f, x)` of `f` at `x`: the largest number of disjoint sensitive
blocks. -/
noncomputable def bsAt (f : Assignment n → Bool) (x : Assignment n) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => HasSensitiveBlocks f x k) n

/-- The block sensitivity `bs(f) = max_x bs(f, x)`. -/
noncomputable def bs (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup (bsAt f)

/-- Zero blocks are always available. -/
theorem hasSensitiveBlocks_zero (f : Assignment n → Bool) (x : Assignment n) :
    HasSensitiveBlocks f x 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- `bs(f, x)` is attained. -/
theorem hasSensitiveBlocks_bsAt (f : Assignment n → Bool) (x : Assignment n) :
    HasSensitiveBlocks f x (bsAt f x) := by
  classical
  unfold bsAt
  exact Nat.findGreatest_spec (Nat.zero_le n) (hasSensitiveBlocks_zero f x)

/-- Every family of disjoint sensitive blocks at `x` has size at most `bs(f, x)`. -/
theorem le_bsAt {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasSensitiveBlocks f x k) : k ≤ bsAt f x := by
  classical
  unfold bsAt
  exact Nat.le_findGreatest h.le h

/-- `bs(f, x) ≤ bs(f)`. -/
theorem bsAt_le_bs (f : Assignment n → Bool) (x : Assignment n) : bsAt f x ≤ bs f :=
  Finset.le_sup (Finset.mem_univ x)

/-- Every family of disjoint sensitive blocks has size at most `bs(f)`. -/
theorem le_bs {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasSensitiveBlocks f x k) : k ≤ bs f :=
  (le_bsAt h).trans (bsAt_le_bs f x)

/-- `bs(f)` is attained at some input. -/
theorem exists_bsAt_eq_bs (f : Assignment n → Bool) : ∃ x, bsAt f x = bs f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Assignment n))
    ⟨fun _ => false, Finset.mem_univ _⟩ (bsAt f)
  exact ⟨x, hx.symm⟩

/-- `bs(f)` is witnessed by a family of disjoint sensitive blocks. -/
theorem hasSensitiveBlocks_bs (f : Assignment n → Bool) : ∃ x, HasSensitiveBlocks f x (bs f) := by
  obtain ⟨x, hx⟩ := exists_bsAt_eq_bs f
  exact ⟨x, hx ▸ hasSensitiveBlocks_bsAt f x⟩

/-- Block sensitivity is at most the number of variables. -/
theorem bs_le_n (f : Assignment n → Bool) : bs f ≤ n := by
  obtain ⟨x, hx⟩ := hasSensitiveBlocks_bs f
  exact hx.le

/-- A sensitive block changes the `0/1` value of `f` by `±1`, with sign fixed by `f x`. -/
theorem bitVal_sensitive_diff {f : Assignment n → Bool} {x y : Assignment n} (h : f y ≠ f x) :
    bitVal ℝ (f y) - bitVal ℝ (f x) = if f x then -1 else 1 := by
  cases hx : f x <;> cases hy : f y <;> simp_all

/-- **Sensitive blocks versus exact degree:** `k` disjoint sensitive blocks force `k ≤ d²`
whenever `f` has an exact representation of degree `d`. -/
theorem sensitiveBlocks_le_sq_of_exactDegLe {f : Assignment n → Bool} {d : ℕ}
    (hf : ExactDegLe f d) {x : Assignment n} {k : ℕ} (h : HasSensitiveBlocks f x k) :
    k ≤ d ^ 2 := by
  obtain ⟨B, hB, hsens⟩ := h
  have hM := abs_sum_block_diff_le hf (by norm_num : (0 : ℝ) < 1)
    (fun z => by cases f z <;> simp) x hB
  simp only [bitVal_sensitive_diff (hsens _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_zero, mul_one] at hM
  have hk : (k : ℝ) ≤ (d : ℝ) ^ 2 := by
    cases hfx : f x <;> simp [hfx] at hM <;> linarith [abs_nonneg (k : ℝ)]
  exact_mod_cast hk

/-- **Sensitive blocks versus approximate degree:** `k` disjoint sensitive blocks force
`k ≤ 5 d²` whenever `f` has a `1/3`-approximating polynomial of degree `d`. -/
theorem sensitiveBlocks_le_five_sq_of_approxDegLe {f : Assignment n → Bool} {d : ℕ}
    (hf : ApproxDegLe f (1 / 3) d) {x : Assignment n} {k : ℕ} (h : HasSensitiveBlocks f x k) :
    k ≤ 5 * d ^ 2 := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨B, hB, hsens⟩ := h
  have hbnd : ∀ z, -(1 / 3 : ℝ) ≤ p z ∧ p z ≤ 4 / 3 := by
    intro z
    have := abs_le.mp (hpf z)
    cases hz : f z <;> simp [hz] at this <;> constructor <;> linarith
  have hM := abs_sum_block_diff_le hp (by norm_num : -(1 / 3 : ℝ) < 4 / 3) hbnd x hB
  have hterm : ∀ i, (if f x then (1 : ℝ) else -1) * (p (flipBlock x (B i)) - p x) ≤ -(1 / 3) := by
    intro i
    have h1 := abs_le.mp (hpf (flipBlock x (B i)))
    have h2 := abs_le.mp (hpf x)
    have hne := hsens i
    cases hfx : f x <;> cases hfy : f (flipBlock x (B i)) <;> simp_all <;> linarith
  have hsum : (k : ℝ) * (1 / 3) ≤ |∑ i, (p (flipBlock x (B i)) - p x)| := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    cases hfx : f x <;> simp only [hfx] at hs
    · have := le_abs_self (∑ i, (p (flipBlock x (B i)) - p x))
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hs
      linarith
    · have := neg_abs_le (∑ i, (p (flipBlock x (B i)) - p x))
      simp only [↓reduceIte, one_mul] at hs
      linarith
  have hk : (k : ℝ) ≤ 5 * (d : ℝ) ^ 2 := by nlinarith
  exact_mod_cast hk

/-- **`bs(f) ≤ deg(f)²`** (sharpening Nisan–Szegedy's `bs(f) ≤ 2 deg(f)²`, BBCMW Lemma 3.7). -/
theorem bs_le_exactDeg_sq (f : Assignment n → Bool) : bs f ≤ exactDeg f ^ 2 := by
  obtain ⟨x, hx⟩ := hasSensitiveBlocks_bs f
  exact sensitiveBlocks_le_sq_of_exactDegLe (exactDegLe_exactDeg f) hx

/-- **`bs(f) ≤ 5 deg_{1/3}(f)²`** (BBCMW Lemma 3.8 / Nisan–Szegedy, with constant `5`). -/
theorem bs_le_five_approxDeg_sq (f : Assignment n → Bool) : bs f ≤ 5 * approxDeg f ^ 2 := by
  obtain ⟨x, hx⟩ := hasSensitiveBlocks_bs f
  exact sensitiveBlocks_le_five_sq_of_approxDegLe (approxDegLe_approxDeg f) hx

/-- **`bs(f) ≤ 6 deg_{1/3}(f)²`** (the constant stated in BBCMW Lemma 3.8). -/
theorem bs_le_six_approxDeg_sq (f : Assignment n → Bool) : bs f ≤ 6 * approxDeg f ^ 2 :=
  (bs_le_five_approxDeg_sq f).trans (Nat.mul_le_mul_right _ (by norm_num))

/-- **Quantum block-sensitivity bound (bounded error):** `bs(f) ≤ 20 Q_2(f)²`. -/
theorem bs_le_twenty_mul_sq_of_q2Le {f : Assignment n → Bool} {T : ℕ} (h : Q2Le f T) :
    bs f ≤ 20 * T ^ 2 := by
  have h1 := bs_le_five_approxDeg_sq f
  have h2 := approxDeg_le_two_mul_of_boundedError h
  have h3 : approxDeg f ^ 2 ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left h2 2
  calc bs f ≤ 5 * approxDeg f ^ 2 := h1
    _ ≤ 5 * (2 * T) ^ 2 := Nat.mul_le_mul_left 5 h3
    _ = 20 * T ^ 2 := by ring

/-- **Quantum block-sensitivity bound (exact):** `bs(f) ≤ 4 Q_E(f)²`. -/
theorem bs_le_four_mul_sq_of_qELe {f : Assignment n → Bool} {T : ℕ} (h : QELe f T) :
    bs f ≤ 4 * T ^ 2 := by
  have h1 := bs_le_exactDeg_sq f
  have h2 := exactDeg_le_two_mul_of_exact h
  have h3 : exactDeg f ^ 2 ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left h2 2
  calc bs f ≤ exactDeg f ^ 2 := h1
    _ ≤ (2 * T) ^ 2 := h3
    _ = 4 * T ^ 2 := by ring

end BlockSensitivity

/-! ## Section 5: Signed subcube sums and exact-degree lower bounds -/

section SignedSums

variable {n : ℕ}

/-- The Fourier sign `(-1)^b` of a bit. -/
def chi (b : Bool) : ℝ := if b then -1 else 1

/-- Overwrite the coordinates of `ρ` indexed by `M` with those of `y`. -/
def overwrite (ρ : Assignment n) (M : Finset (Fin n)) (y : Assignment n) : Assignment n :=
  fun i => if i ∈ M then y i else ρ i

/-- Overwriting every coordinate returns `y`. -/
@[simp] theorem overwrite_univ (ρ y : Assignment n) : overwrite ρ Finset.univ y = y := by
  funext i
  simp [overwrite]

/-- Overwriting `ρ` by itself returns `ρ`. -/
@[simp] theorem overwrite_self (ρ : Assignment n) (M : Finset (Fin n)) : overwrite ρ M ρ = ρ := by
  funext i
  simp [overwrite]

/-- The signed subcube sum `∑_y (∏_{i ∈ M} (-1)^{y_i}) p(ρ ← y on M)`: up to the factor
`2^{n - |M|}`, the Fourier coefficient of `M` of the restriction of `p` that fixes the coordinates
outside `M` to `ρ`. -/
noncomputable def altSum (M : Finset (Fin n)) (ρ : Assignment n) (p : Assignment n → ℝ) : ℝ :=
  ∑ y, (∏ i ∈ M, chi (y i)) * p (overwrite ρ M y)

/-- The per-coordinate factor in the product formula for the signed sum of a monomial. -/
def altFactor (M S : Finset (Fin n)) (ρ : Assignment n) (i : Fin n) : ℝ :=
  if i ∈ M then (if i ∈ S then -1 else 0) else (if i ∈ S then 2 * bitVal ℝ (ρ i) else 2)

/-- Product formula for the signed subcube sum of a monomial. -/
theorem altSum_mono (M S : Finset (Fin n)) (ρ : Assignment n) :
    altSum M ρ (mono ℝ S) = ∏ i, altFactor M S ρ i := by
  classical
  let g : Fin n → Bool → ℝ := fun i b =>
    (if i ∈ M then chi b else 1) * (if i ∈ S then bitVal ℝ (if i ∈ M then b else ρ i) else 1)
  have hfac : ∀ y : Assignment n,
      (∏ i ∈ M, chi (y i)) * mono ℝ S (overwrite ρ M y) = ∏ i, g i (y i) := by
    intro y
    simp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_mem,
      Finset.univ_inter]
    rfl
  have hsum : ∀ i, ∑ b : Bool, g i b = altFactor M S ρ i := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hM : i ∈ M <;> by_cases hS : i ∈ S <;> simp [g, altFactor, hM, hS, chi] <;> ring
  unfold altSum
  rw [Finset.sum_congr rfl (fun y _ => hfac y), ← Fintype.prod_sum g]
  simp only [hsum]

/-- If `M ⊄ S`, the signed subcube sum over `M` kills the monomial `χ_S`. -/
theorem altSum_mono_eq_zero {M S : Finset (Fin n)} (ρ : Assignment n) (h : ¬ M ⊆ S) :
    altSum M ρ (mono ℝ S) = 0 := by
  rw [altSum_mono]
  obtain ⟨i, hiM, hiS⟩ := Finset.not_subset.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [altFactor, hiM, hiS])

/-- The signed subcube sum over `M` does not vanish on `χ_M`. -/
theorem altSum_mono_self_ne_zero (M : Finset (Fin n)) (ρ : Assignment n) :
    altSum M ρ (mono ℝ M) ≠ 0 := by
  rw [altSum_mono]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases h : i ∈ M <;> simp [altFactor, h]

/-- The signed subcube sum only depends on the values on the subcube. -/
theorem altSum_congr {M : Finset (Fin n)} {ρ : Assignment n} {p q : Assignment n → ℝ}
    (h : ∀ y, p (overwrite ρ M y) = q (overwrite ρ M y)) : altSum M ρ p = altSum M ρ q := by
  unfold altSum
  exact Finset.sum_congr rfl fun y _ => by rw [h y]

/-- The signed subcube sum is linear in a multilinear representation. -/
theorem altSum_rep {M : Finset (Fin n)} {ρ : Assignment n} {p : Assignment n → ℝ}
    {c : Finset (Fin n) → ℝ} (hrep : ∀ x, p x = ∑ S, c S * mono ℝ S x) :
    altSum M ρ p = ∑ S, c S * altSum M ρ (mono ℝ S) := by
  unfold altSum
  calc ∑ y, (∏ i ∈ M, chi (y i)) * p (overwrite ρ M y)
      = ∑ y, ∑ S, c S * ((∏ i ∈ M, chi (y i)) * mono ℝ S (overwrite ρ M y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hrep, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ S, ∑ y, c S * ((∏ i ∈ M, chi (y i)) * mono ℝ S (overwrite ρ M y)) :=
        Finset.sum_comm
    _ = ∑ S, c S * ∑ y, (∏ i ∈ M, chi (y i)) * mono ℝ S (overwrite ρ M y) :=
        Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm

/-- Polynomials of degree `< |M|` have vanishing signed subcube sum over `M`. -/
theorem altSum_eq_zero_of_degLe {M : Finset (Fin n)} (ρ : Assignment n) {p : Assignment n → ℝ}
    {d : ℕ} (hp : DegLe ℝ p d) (hd : d < M.card) : altSum M ρ p = 0 := by
  obtain ⟨c, hc, hrep⟩ := hp
  rw [altSum_rep hrep]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : d < S.card
  · simp [hc S hS]
  · have hsub : ¬ M ⊆ S := fun h => by
      have := Finset.card_le_card h
      omega
    simp [altSum_mono_eq_zero ρ hsub]

/-- For a degree-`≤ |M|` representation, the signed subcube sum over `M` isolates `c_M`. -/
theorem altSum_eq_of_rep {M : Finset (Fin n)} {ρ : Assignment n} {p : Assignment n → ℝ}
    {d : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ S, d < S.card → c S = 0)
    (hrep : ∀ x, p x = ∑ S, c S * mono ℝ S x) (hM : M.card = d) :
    altSum M ρ p = c M * altSum M ρ (mono ℝ M) := by
  rw [altSum_rep hrep, Finset.sum_eq_single M]
  · intro S _ hSM
    by_cases hsub : M ⊆ S
    · have hlt : M.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hSM h.symm⟩)
      simp [hc S (by omega)]
    · simp [altSum_mono_eq_zero ρ hsub]
  · intro h
    exact absurd (Finset.mem_univ M) h

/-- A function that is constant on a nonempty subcube has vanishing signed sum over it. -/
theorem altSum_eq_zero_of_const {M : Finset (Fin n)} {ρ : Assignment n} {p : Assignment n → ℝ}
    (hM : M.Nonempty) {v : ℝ} (h : ∀ y, p (overwrite ρ M y) = v) : altSum M ρ p = 0 := by
  rw [altSum_congr (q := fun _ => v) (fun y => h y)]
  exact altSum_eq_zero_of_degLe ρ (degLe_const v) (Finset.card_pos.mpr hM)

/-- **Top-degree monomials are visible on every subcube.**  If `p = ∑ c_S χ_S` has degree at most
`d = |M|` and `c_M ≠ 0` with `M` nonempty, then for every `ρ` the restriction of `p` to the
subcube `{ρ ← y on M}` is non-constant: some `y` changes the value `p(ρ)`. -/
theorem exists_ne_on_subcube_of_rep {p : Assignment n → ℝ} {d : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ S, d < S.card → c S = 0) (hrep : ∀ x, p x = ∑ S, c S * mono ℝ S x)
    {M : Finset (Fin n)} (hM : M.card = d) (hcM : c M ≠ 0) (hMne : M.Nonempty)
    (ρ : Assignment n) : ∃ y, p (overwrite ρ M y) ≠ p ρ := by
  by_contra hcon
  push Not at hcon
  have h0 := altSum_eq_zero_of_const hMne hcon
  rw [altSum_eq_of_rep hc hrep hM] at h0
  exact mul_ne_zero hcM (altSum_mono_self_ne_zero M ρ) h0

/-- **Exact-degree lower bound:** a non-vanishing signed sum over `M` forces `|M| ≤ deg(f)`. -/
theorem card_le_exactDeg_of_altSum_ne_zero {f : Assignment n → Bool} {M : Finset (Fin n)}
    {ρ : Assignment n} (h : altSum M ρ (fun x => bitVal ℝ (f x)) ≠ 0) : M.card ≤ exactDeg f := by
  by_contra hlt
  push Not at hlt
  exact h (altSum_eq_zero_of_degLe ρ (exactDegLe_exactDeg f) hlt)

/-- The full character `∏_i (-1)^{y_i}` equals `(-1)^{|y|}`. -/
theorem prod_chi_eq (y : Assignment n) :
    ∏ i, chi (y i) = (-1) ^ (Finset.univ.filter fun i => y i = true).card := by
  unfold chi
  rw [Finset.prod_ite]
  simp

end SignedSums

/-! ## Section 6: Concrete quantum lower bounds -/

section Concrete

variable {n : ℕ}

/-- The Hamming weight `|x|` of `x ∈ {0, 1}^n`. -/
def weight (x : Assignment n) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- `OR_n`. -/
def orFn (n : ℕ) (x : Assignment n) : Bool := decide (∃ i, x i = true)

/-- `AND_n`. -/
def andFn (n : ℕ) (x : Assignment n) : Bool := decide (∀ i, x i = true)

/-- `PARITY_n`: whether `|x|` is odd. -/
def parityFn (n : ℕ) (x : Assignment n) : Bool := decide (weight x % 2 = 1)

/-- The threshold function `Th^n_k`: whether `|x| ≥ k`. -/
def thresholdFn (n k : ℕ) (x : Assignment n) : Bool := decide (k ≤ weight x)

/-- Flipping a single coordinate changes `f` exactly when the bit is sensitive. -/
theorem flipBlock_singleton_apply (x : Assignment n) (j i : Fin n) :
    flipBlock x {j} i = if i = j then !x i else x i := by
  simp [flipBlock]

/-- `OR_n` has `n` disjoint sensitive blocks at the all-zero input. -/
theorem hasSensitiveBlocks_or : HasSensitiveBlocks (orFn n) (fun _ => false) n := by
  refine ⟨fun i => {i}, blocksDisjoint_singleton (fun i => i) (fun _ _ h => h), fun i => ?_⟩
  have h1 : orFn n (flipBlock (fun _ => false) {i}) = true :=
    decide_eq_true ⟨i, by simp [flipBlock]⟩
  have h2 : orFn n (fun _ => false) = false := decide_eq_false (by simp)
  rw [h1, h2]
  decide

/-- `AND_n` has `n` disjoint sensitive blocks at the all-one input. -/
theorem hasSensitiveBlocks_and : HasSensitiveBlocks (andFn n) (fun _ => true) n := by
  refine ⟨fun i => {i}, blocksDisjoint_singleton (fun i => i) (fun _ _ h => h), fun i => ?_⟩
  have h1 : andFn n (flipBlock (fun _ => true) {i}) = false :=
    decide_eq_false (fun h => by simpa [flipBlock] using h i)
  have h2 : andFn n (fun _ => true) = true := decide_eq_true (by simp)
  rw [h1, h2]
  decide

/-- `bs(OR_n) = n`. -/
theorem bs_or : bs (orFn n) = n :=
  le_antisymm (bs_le_n _) (le_bs hasSensitiveBlocks_or)

/-- `bs(AND_n) = n`. -/
theorem bs_and : bs (andFn n) = n :=
  le_antisymm (bs_le_n _) (le_bs hasSensitiveBlocks_and)

/-- `n ≤ 5 deg_{1/3}(OR_n)²`, i.e. `deg_{1/3}(OR_n) = Ω(√n)`. -/
theorem n_le_five_approxDeg_or_sq : n ≤ 5 * approxDeg (orFn n) ^ 2 := by
  have h := bs_le_five_approxDeg_sq (orFn n)
  rwa [bs_or] at h

/-- **Optimality of Grover search:** every bounded-error quantum algorithm for `OR_n` makes
`T` queries with `n ≤ 20 T²`, i.e. `Q_2(OR_n) ≥ √(n / 20)`. -/
theorem grover_lower_bound {T : ℕ} (h : Q2Le (orFn n) T) : n ≤ 20 * T ^ 2 :=
  bs_or (n := n) ▸ bs_le_twenty_mul_sq_of_q2Le h

/-- The same `Ω(√n)` lower bound for `AND_n`. -/
theorem and_lower_bound {T : ℕ} (h : Q2Le (andFn n) T) : n ≤ 20 * T ^ 2 :=
  bs_and (n := n) ▸ bs_le_twenty_mul_sq_of_q2Le h

/-- The signed sum of `OR_n` over the full cube equals `-1` (for `n ≥ 1`). -/
theorem altSum_univ_or (hn : 0 < n) (ρ : Assignment n) :
    altSum Finset.univ ρ (fun x => bitVal ℝ (orFn n x)) = -1 := by
  have hind : ∀ y : Assignment n,
      bitVal ℝ (orFn n y) = 1 - (if y = (fun _ => false) then 1 else 0) := by
    intro y
    by_cases hy : y = fun _ => false
    · subst hy
      simp [orFn]
    · have hex : ∃ i, y i = true := by
        by_contra h
        push Not at h
        exact hy (funext fun i => by simpa using h i)
      simp [orFn, hex, hy]
  have h0 : altSum Finset.univ ρ (fun _ => (1 : ℝ)) = 0 :=
    altSum_eq_zero_of_degLe ρ (degLe_const 1) (by simpa using hn)
  unfold altSum at h0 ⊢
  simp only [overwrite_univ, mul_one] at h0 ⊢
  simp only [hind, mul_sub, mul_one, Finset.sum_sub_distrib, h0, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub, neg_inj]
  simp [chi]

/-- `deg(OR_n) = n` for `n ≥ 1`. -/
theorem exactDeg_or (hn : 0 < n) : exactDeg (orFn n) = n := by
  refine le_antisymm (exactDeg_le_n _) ?_
  have h := card_le_exactDeg_of_altSum_ne_zero (f := orFn n) (M := Finset.univ)
    (ρ := fun _ => false) (by rw [altSum_univ_or hn]; norm_num)
  simpa using h

/-- **Exact quantum lower bound for `OR_n`:** `n ≤ 2 Q_E(OR_n)`. -/
theorem exact_or_lower_bound (hn : 0 < n) {T : ℕ} (h : QELe (orFn n) T) : n ≤ 2 * T := by
  have := exactDeg_le_two_mul_of_exact h
  rwa [exactDeg_or hn] at this

/-- `AND_n` is the top monomial. -/
theorem bitVal_andFn (x : Assignment n) : bitVal ℝ (andFn n x) = mono ℝ Finset.univ x := by
  rw [mono_eq_ite]
  by_cases h : ∀ i, x i = true
  · simp [andFn, h]
  · simp [andFn, h]

/-- `deg(AND_n) = n`. -/
theorem exactDeg_and : exactDeg (andFn n) = n := by
  refine le_antisymm (exactDeg_le_n _) ?_
  have hne : altSum Finset.univ (fun _ => false) (fun x => bitVal ℝ (andFn n x)) ≠ 0 := by
    rw [altSum_congr (q := mono ℝ Finset.univ) (fun y => bitVal_andFn _)]
    exact altSum_mono_self_ne_zero _ _
  simpa using card_le_exactDeg_of_altSum_ne_zero hne

/-- **Parity has full approximate degree:** any `1/3`-approximation of `PARITY_n` has degree `n`.
The proof correlates with the character `(-1)^{|y|}`, which is orthogonal to every polynomial of
degree `< n`. -/
theorem n_le_of_approxDegLe_parity {d : ℕ} (h : ApproxDegLe (parityFn n) (1 / 3) d) : n ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, hpf⟩ := h
  have hq : DegLe ℝ (fun x => p x - 1 / 2) d :=
    hp.sub ((degLe_const _).mono_deg (Nat.zero_le d))
  have h0 := altSum_eq_zero_of_degLe (M := Finset.univ) (fun _ => false) hq (by simpa using hlt)
  unfold altSum at h0
  simp only [overwrite_univ] at h0
  have hneg : ∀ y : Assignment n, (∏ i, chi (y i)) * (p y - 1 / 2) < 0 := by
    intro y
    rw [prod_chi_eq]
    have hb := abs_le.mp (hpf y)
    rcases Nat.even_or_odd (Finset.univ.filter fun i => y i = true).card with he | ho
    · have hpar : parityFn n y = false := by
        simp [parityFn, weight, Nat.even_iff.mp he]
      rw [he.neg_one_pow]
      simp only [hpar, bitVal_false, sub_zero] at hb
      linarith
    · have hpar : parityFn n y = true := by
        simp [parityFn, weight, Nat.odd_iff.mp ho]
      rw [ho.neg_one_pow]
      simp only [hpar, bitVal_true] at hb
      linarith
  have hlt0 : ∑ y : Assignment n, (∏ i, chi (y i)) * (p y - 1 / 2) < 0 :=
    Finset.sum_neg (fun y _ => hneg y) ⟨fun _ => false, Finset.mem_univ _⟩
  linarith

/-- `deg_{1/3}(PARITY_n) = n`. -/
theorem approxDeg_parity : approxDeg (parityFn n) = n :=
  le_antisymm ((approxDeg_le_exactDeg _).trans (exactDeg_le_n _))
    (n_le_of_approxDegLe_parity (approxDegLe_approxDeg _))

/-- `deg(PARITY_n) = n`. -/
theorem exactDeg_parity : exactDeg (parityFn n) = n := by
  have h := approxDeg_le_exactDeg (parityFn n)
  rw [approxDeg_parity] at h
  exact le_antisymm (exactDeg_le_n _) h

/-- **No quantum speedup for parity:** `n ≤ 2 Q_2(PARITY_n)`, i.e. `Q_2(PARITY_n) ≥ n / 2`. -/
theorem parity_lower_bound {T : ℕ} (h : Q2Le (parityFn n) T) : n ≤ 2 * T := by
  have := approxDeg_le_two_mul_of_boundedError h
  rwa [approxDeg_parity] at this

/-- **Exact parity lower bound:** `n ≤ 2 Q_E(PARITY_n)`. -/
theorem exact_parity_lower_bound {T : ℕ} (h : QELe (parityFn n) T) : n ≤ 2 * T :=
  parity_lower_bound (q2Le_of_qELe h)

/-- Flipping a set bit decreases the weight by one. -/
theorem weight_flip_of_true {x : Assignment n} {j : Fin n} (hj : x j = true) :
    weight (flipBlock x {j}) + 1 = weight x := by
  classical
  have hset : (Finset.univ.filter fun i => flipBlock x {j} i = true) =
      (Finset.univ.filter fun i => x i = true).erase j := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [flipBlock_singleton_apply, hj]
    · simp [flipBlock_singleton_apply, hij]
  unfold weight
  rw [hset, Finset.card_erase_of_mem (by simp [hj])]
  have : 0 < (Finset.univ.filter fun i => x i = true).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  omega

/-- Flipping a clear bit increases the weight by one. -/
theorem weight_flip_of_false {x : Assignment n} {j : Fin n} (hj : x j = false) :
    weight (flipBlock x {j}) = weight x + 1 := by
  classical
  have hset : (Finset.univ.filter fun i => flipBlock x {j} i = true) =
      insert j (Finset.univ.filter fun i => x i = true) := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [flipBlock_singleton_apply, hj]
    · simp [flipBlock_singleton_apply, hij]
  unfold weight
  rw [hset, Finset.card_insert_of_notMem (by simp [hj])]

/-- The input whose first `m` bits are set. -/
def prefixInput (m : ℕ) : Assignment n := fun i => decide (i.val < m)

/-- The prefix input `1^m 0^{n-m}` has weight `m` when `m ≤ n`. -/
theorem weight_prefixInput {m : ℕ} (hm : m ≤ n) : weight (prefixInput (n := n) m) = m := by
  unfold weight prefixInput
  simp only [decide_eq_true_eq]
  rw [Fin.card_filter_val_lt, min_eq_right hm]

/-- `Th^n_k` has `k` disjoint sensitive blocks at an input of weight `k`. -/
theorem hasSensitiveBlocks_threshold_ones {k : ℕ} (hkn : k ≤ n) :
    HasSensitiveBlocks (thresholdFn n k) (prefixInput k) k := by
  refine ⟨fun i => {Fin.castLE hkn i},
    blocksDisjoint_singleton (Fin.castLE hkn) (Fin.castLE_injective hkn), fun i => ?_⟩
  have hbit : prefixInput (n := n) k (Fin.castLE hkn i) = true := by
    simp [prefixInput]
  have hw := weight_flip_of_true hbit
  rw [weight_prefixInput hkn] at hw
  have h1 : thresholdFn n k (flipBlock (prefixInput k) {Fin.castLE hkn i}) = false :=
    decide_eq_false (by omega)
  have h2 : thresholdFn n k (prefixInput k) = true :=
    decide_eq_true (by rw [weight_prefixInput hkn])
  rw [h1, h2]
  decide

/-- `Th^n_k` has `n - k + 1` disjoint sensitive blocks at an input of weight `k - 1`. -/
theorem hasSensitiveBlocks_threshold_zeros {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    HasSensitiveBlocks (thresholdFn n k) (prefixInput (k - 1)) (n - k + 1) := by
  let g : Fin (n - k + 1) → Fin n := fun i => ⟨k - 1 + i.val, by omega⟩
  have hg : Function.Injective g := by
    intro i j h
    have := congrArg Fin.val h
    simp only [g] at this
    exact Fin.ext (by omega)
  refine ⟨fun i => {g i}, blocksDisjoint_singleton g hg, fun i => ?_⟩
  have hbit : prefixInput (n := n) (k - 1) (g i) = false := by
    simp [prefixInput, g]
  have hw := weight_flip_of_false hbit
  rw [weight_prefixInput (by omega)] at hw
  have h1 : thresholdFn n k (flipBlock (prefixInput (k - 1)) {g i}) = true :=
    decide_eq_true (by omega)
  have h2 : thresholdFn n k (prefixInput (k - 1)) = false :=
    decide_eq_false (by rw [weight_prefixInput (by omega)]; omega)
  rw [h1, h2]
  decide

/-- `bs(Th^n_k) ≥ max(k, n - k + 1)` for `1 ≤ k ≤ n`. -/
theorem max_le_bs_threshold {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    max k (n - k + 1) ≤ bs (thresholdFn n k) :=
  max_le (le_bs (hasSensitiveBlocks_threshold_ones hkn))
    (le_bs (hasSensitiveBlocks_threshold_zeros hk1 hkn))

/-- **Threshold lower bound:** `max(k, n - k + 1) ≤ 20 Q_2(Th^n_k)²`. -/
theorem threshold_lower_bound {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {T : ℕ}
    (h : Q2Le (thresholdFn n k) T) : max k (n - k + 1) ≤ 20 * T ^ 2 :=
  (max_le_bs_threshold hk1 hkn).trans (bs_le_twenty_mul_sq_of_q2Le h)

/-- **Majority lower bound (block-sensitivity form):** `⌈n/2⌉ ≤ 20 Q_2(MAJ_n)²` for `n ≥ 1`, where
`MAJ_n = Th^n_{⌈n/2⌉}`. -/
theorem majority_lower_bound (hn : 1 ≤ n) {T : ℕ} (h : Q2Le (thresholdFn n ((n + 1) / 2)) T) :
    (n + 1) / 2 ≤ 20 * T ^ 2 :=
  (le_max_left _ _).trans (threshold_lower_bound (by omega) (by omega) h)

end Concrete

/-! ### Composed functions: `AND_m ∘ OR_k` -/

section AndOr

/-- `AND_m ∘ OR_k` on `m` blocks of `k` bits, with bit `(a, b)` stored at `finProdFinEquiv (a, b)`:
the value is `1` iff every block contains a set bit. -/
def andOrFn (m k : ℕ) (x : Assignment (m * k)) : Bool :=
  decide (∀ a : Fin m, ∃ b : Fin k, x (finProdFinEquiv (a, b)) = true)

/-- `AND_m ∘ OR_k` has `m` disjoint sensitive blocks at an input with exactly one set bit per block. -/
theorem hasSensitiveBlocks_andOr_blocks {m k : ℕ} (hk : 0 < k) :
    HasSensitiveBlocks (andOrFn m k)
      (fun i => decide ((finProdFinEquiv.symm i).2 = ⟨0, hk⟩)) m := by
  let b0 : Fin k := ⟨0, hk⟩
  let z : Assignment (m * k) := fun i => decide ((finProdFinEquiv.symm i).2 = b0)
  let g : Fin m → Fin (m * k) := fun a => finProdFinEquiv (a, b0)
  have hg : Function.Injective g := fun a a' h => by
    simpa [g] using congrArg (fun i => (finProdFinEquiv.symm i).1) h
  have hz : ∀ a b, z (finProdFinEquiv (a, b)) = decide (b = b0) := fun a b => by
    simp only [z, Equiv.symm_apply_apply]
  refine ⟨fun a => {g a}, blocksDisjoint_singleton g hg, fun a => ?_⟩
  have h1 : andOrFn m k (flipBlock z {g a}) = false := by
    refine decide_eq_false fun hall => ?_
    obtain ⟨b, hb⟩ := hall a
    rw [flipBlock_singleton_apply] at hb
    by_cases hbb : b = b0
    · subst hbb
      rw [ite_eq_left rfl, hz] at hb
      simp at hb
    · have hne : finProdFinEquiv (a, b) ≠ g a := fun h => hbb (by
        simpa [g] using congrArg (fun i => (finProdFinEquiv.symm i).2) h)
      rw [ite_eq_right hne, hz] at hb
      simp [hbb] at hb
  have h2 : andOrFn m k z = true := decide_eq_true fun a => ⟨b0, by rw [hz]; simp⟩
  show andOrFn m k (flipBlock z {g a}) ≠ andOrFn m k z
  rw [h1, h2]
  decide

/-- `AND_m ∘ OR_k` has `k` disjoint sensitive blocks at an input with one empty block and all
other blocks full. -/
theorem hasSensitiveBlocks_andOr_bits {m k : ℕ} (hm : 0 < m) :
    HasSensitiveBlocks (andOrFn m k)
      (fun i => decide ((finProdFinEquiv.symm i).1 ≠ ⟨0, hm⟩)) k := by
  let a0 : Fin m := ⟨0, hm⟩
  let z : Assignment (m * k) := fun i => decide ((finProdFinEquiv.symm i).1 ≠ a0)
  let g : Fin k → Fin (m * k) := fun b => finProdFinEquiv (a0, b)
  have hg : Function.Injective g := fun b b' h => by
    simpa [g] using congrArg (fun i => (finProdFinEquiv.symm i).2) h
  have hz : ∀ a b, z (finProdFinEquiv (a, b)) = decide (a ≠ a0) := fun a b => by
    simp only [z, Equiv.symm_apply_apply]
  refine ⟨fun b => {g b}, blocksDisjoint_singleton g hg, fun b => ?_⟩
  have h1 : andOrFn m k (flipBlock z {g b}) = true := by
    refine decide_eq_true fun a => ⟨b, ?_⟩
    rw [flipBlock_singleton_apply]
    by_cases ha : a = a0
    · subst ha
      rw [ite_eq_left rfl, hz]
      simp
    · have hne : finProdFinEquiv (a, b) ≠ g b := fun h => ha (by
        simpa [g] using congrArg (fun i => (finProdFinEquiv.symm i).1) h)
      rw [ite_eq_right hne, hz]
      simp [ha]
  have h2 : andOrFn m k z = false := decide_eq_false fun hall => by
    obtain ⟨b', hb'⟩ := hall a0
    rw [hz] at hb'
    simp at hb'
  show andOrFn m k (flipBlock z {g b}) ≠ andOrFn m k z
  rw [h1, h2]
  decide

/-- `bs(AND_m ∘ OR_k) ≥ max(m, k)` for `m, k ≥ 1`. -/
theorem max_le_bs_andOr {m k : ℕ} (hm : 0 < m) (hk : 0 < k) : max m k ≤ bs (andOrFn m k) :=
  max_le (le_bs (hasSensitiveBlocks_andOr_blocks hk)) (le_bs (hasSensitiveBlocks_andOr_bits hm))

/-- **`AND_m ∘ OR_k` lower bound (block-sensitivity form):** `max(m, k) ≤ 20 Q_2(AND_m ∘ OR_k)²`. -/
theorem andOr_lower_bound {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {T : ℕ}
    (h : Q2Le (andOrFn m k) T) : max m k ≤ 20 * T ^ 2 :=
  (max_le_bs_andOr hm hk).trans (bs_le_twenty_mul_sq_of_q2Le h)

end AndOr

end PNP.BBCMWBlockSensitivityDegreeCore
